/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.PhaseSpaceFactor
public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylBumps

import PaperLib.Analysis.Pseudodifferential.WeylCommutator
import PaperLib.Analysis.PseudodifferentialHyperbolic.LocalBounds

/-!
# Weyl Coordinate-Slice Integrability and Quadratic-Factor Lower Bounds

This module establishes general Weyl-calculus and phase-space slicing bounds on
`CoordinateSpace ((m + 1) + (m + 1))`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Frequency-zero projection & directional derivatives**: `sndZeroCLM`, `sndZeroCLM_apply`,
   `norm_sndZeroCLM_le`, `iteratedFDeriv_sndZeroCLM_eq_zero`, and
   `norm_iteratedFDeriv_fderiv_apply_le`.
2. **Coordinate-slice integrability & lower bounds**: `integrable_quadHalf_sliceZero`, the
   order-free slicewise lower bound `slicedQuadHalf_lowerBound`, and its arbitrary-order
   semiclassical specialization `slicedQuadHalf_lowerBound_of_order`.
3. **Localized quadratic-factor bounds**: uniform derivative bounds (`quadFactor_deriv_bounds`),
   exact 4-term Weyl calculus expansion (`quadFactor_weyl_expansion`), uniform `S⁰₀,₀` remainder
   bounds (`quadFactor_weylRemainder_S00_bounds`), and the `L²` lower bound
   (`quadFactor_lowerBound`) for `(ζ₀ - Re Θ(z))² E(z)` parameterized over arbitrary cutoff radius
   `R_cut > 0`, exterior constant `cE : ℝ`, and ellipticity constant `c_ell > 0`.

## Main definitions

* `PaperLib.Analysis.Pseudodifferential.sndZeroCLM`: continuous linear projection onto the `0`-th
  frequency coordinate `z ↦ phaseSnd z 0`.

## Main results

* `PaperLib.Analysis.Pseudodifferential.sndZeroCLM_apply`,
  `PaperLib.Analysis.Pseudodifferential.norm_sndZeroCLM_le`,
  `PaperLib.Analysis.Pseudodifferential.iteratedFDeriv_sndZeroCLM_eq_zero`,
  `PaperLib.Analysis.Pseudodifferential.norm_iteratedFDeriv_fderiv_apply_le`: norm and
  higher-derivative estimates for `sndZeroCLM` and directional derivatives.
* `PaperLib.Analysis.Pseudodifferential.integrable_quadHalf_sliceZero`: Lebesgue integrability of
  the sliced Weyl quadratic form `x₀ ↦ quadTau (1 / 2) (g x₀) (u_{x₀}) (v_{x₀})`.
* `PaperLib.Analysis.Pseudodifferential.slicedQuadHalf_lowerBound`,
  `PaperLib.Analysis.Pseudodifferential.slicedQuadHalf_lowerBound_of_order`: slice-by-slice lower
  bounds for `ζ₀`-independent symbols and arbitrary semiclassical symbol orders `d : ℤ`.
* `PaperLib.Analysis.Pseudodifferential.quadFactor_deriv_bounds`: uniform interior derivative
  bounds and exterior vanishing of order `≥ 3` derivatives for `(ζ₀ - Re Θ)² E`.
* `PaperLib.Analysis.Pseudodifferential.quadFactor_weylRemainder_S00_bounds`: uniform `S⁰₀,₀`
  derivative bounds on the four Weyl remainder symbols for arbitrary cutoff radius `R_cut > 0`
  and exterior constant `cE`.
* `PaperLib.Analysis.Pseudodifferential.quadFactor_weyl_expansion`: exact 4-term Weyl calculus
  expansion of `Q_{1/2}(E; (D₀ - Θ^w) u, (D₀ - Θ^w) u)` for any real-valued Schwartz `Θ`.
* `PaperLib.Analysis.Pseudodifferential.quadFactor_lowerBound`: `L²` lower bound for localized
  elliptic quadratic-factor symbols `(ζ₀ - Re Θ)² E` at arbitrary cutoff radius `R_cut > 0` and
  ellipticity constant `c_ell > 0`.

## References

* C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*, Proc. Nat. Acad.
  Sci. U.S.A. 75(10) (1978), 4673--4674, doi:10.1073/pnas.75.10.4673.
* C. Fefferman and D. H. Phong, *The uncertainty principle and sharp Gårding inequalities*, Comm.
  Pure Appl. Math. 34(3) (1981), 285--331, doi:10.1002/cpa.3160340302.
* N. Lerner, *Metrics on the Phase Space and Non-Selfadjoint Pseudo-Differential Operators*,
  Birkhäuser Basel (2010), doi:10.1007/978-3-7643-8510-1.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical
  Society (2012), doi:10.1090/gsm/138.
-/

open MeasureTheory SchwartzMap FourierTransform Real Metric
open scoped ContDiff FourierTransform InnerProductSpace

public section

noncomputable section

namespace PaperLib.Analysis.Pseudodifferential

open TauCeti TauCeti.Symbol

/-! ### Section 1: Frequency-Zero Projection and Coordinate-Slice Bounds -/

section SliceBounds

/-- Projection onto the `0`-th frequency coordinate `z ↦ phaseSnd z 0` as a continuous linear
map. -/
def sndZeroCLM (m : ℕ) : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × CoordinateSpace (m + m))).comp
    (splitSndZero m).toContinuousLinearMap

/-- Pointwise evaluation of `sndZeroCLM`. -/
@[simp]
theorem sndZeroCLM_apply (m : ℕ) (z : CoordinateSpace ((m + 1) + (m + 1))) :
    sndZeroCLM m z = phaseSnd z 0 :=
  congrArg Prod.fst (splitSndZero_apply m z)

/-- The operator norm of `sndZeroCLM m` is at most `1`. -/
theorem norm_sndZeroCLM_le (m : ℕ) : ‖sndZeroCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [sndZeroCLM_apply, one_mul]
    exact (PiLp.norm_apply_le (phaseSnd z) 0).trans (norm_phaseSnd_le z)

/-- All Fréchet derivatives of `sndZeroCLM m` of order `k ≥ 2` vanish identically. -/
theorem iteratedFDeriv_sndZeroCLM_eq_zero {m k : ℕ} (hk : 2 ≤ k)
    (z : CoordinateSpace ((m + 1) + (m + 1))) :
    iteratedFDeriv ℝ k (sndZeroCLM m) z = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + r = (r + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hf : fderiv ℝ (sndZeroCLM m) = fun _ ↦ sndZeroCLM m :=
    funext fun _ ↦ (sndZeroCLM m).fderiv
  rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, map_zero]

/-- Higher Fréchet derivatives of a directional derivative `w ↦ fderiv ℝ f w v` with `‖v‖ ≤ 1`
are bounded by `‖iteratedFDeriv ℝ (k + 1) f z‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {v : E} (hv : ‖v‖ ≤ 1) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w v) z‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg L)
      _ = 1 * ‖L‖ := by ring
  have hcd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h1 : ‖iteratedFDeriv ℝ k (ev ∘ fderiv ℝ f) z‖ ≤
      ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ :=
    ev.norm_iteratedFDeriv_comp_left hcd.contDiffAt (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (by nlinarith [norm_nonneg (iteratedFDeriv ℝ (k + 1) f z)])

/-- Integrability of the sliced Weyl quadratic form
`x₀ ↦ Q_{1/2}(g x₀; u_{x₀}, v_{x₀})` for any continuous polynomially bounded symbol family
`g : ℝ → CoordinateSpace (m + m) → ℂ`. -/
theorem integrable_quadHalf_sliceZero {m : ℕ}
    {g : ℝ → CoordinateSpace (m + m) → ℂ}
    (hg_cont : Continuous (Function.uncurry g))
    {C : ℝ} {M : ℕ} (hg_bd : ∀ x₀ z', ‖g x₀ z'‖ ≤ C * (1 + |x₀| + ‖z'‖) ^ M)
    (u v : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    Integrable (fun x₀ : ℝ ↦
      quadTau (1 / 2) (g x₀) (schwartzSliceZero x₀ u) (schwartzSliceZero x₀ v)) volume := by
  let proj : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ] ℝ × CoordinateSpace (m + m) :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × CoordinateSpace (m + m))).comp
      (splitSndZero m).toContinuousLinearMap
  have hproj_apply : ∀ z, proj z = (phaseFst z 0, phaseTail z) := fun z ↦
    congrArg Prod.snd (splitSndZero_apply m z)
  have hf_cont : Continuous (fun z : CoordinateSpace ((m + 1) + (m + 1)) ↦
      g (phaseFst z 0) (phaseTail z)) := by
    have heq : (fun z ↦ g (phaseFst z 0) (phaseTail z)) = Function.uncurry g ∘ proj :=
      funext fun z ↦ by rw [Function.comp_apply, hproj_apply]; rfl
    rw [heq]
    exact hg_cont.comp proj.continuous
  have htail_le : ∀ z : CoordinateSpace ((m + 1) + (m + 1)),
      |phaseFst z 0| + ‖phaseTail z‖ ≤ 2 * ‖z‖ := fun z ↦ by
    have hsp := norm_splitSndZero_le m z
    rw [splitSndZero_apply, Prod.norm_def, Prod.norm_def] at hsp
    have h0 : |phaseFst z 0| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans hsp
    have ht : ‖phaseTail z‖ ≤ ‖z‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hsp
    linarith
  have hf_bd : ∀ z : CoordinateSpace ((m + 1) + (m + 1)),
      ‖g (phaseFst z 0) (phaseTail z)‖ ≤ (max C 0 * 2 ^ M) * (1 + ‖z‖) ^ M := fun z ↦ by
    have h1 : 1 + |phaseFst z 0| + ‖phaseTail z‖ ≤ 2 * (1 + ‖z‖) := by
      linarith [htail_le z]
    calc ‖g (phaseFst z 0) (phaseTail z)‖
        ≤ C * (1 + |phaseFst z 0| + ‖phaseTail z‖) ^ M := hg_bd _ _
      _ ≤ max C 0 * (2 * (1 + ‖z‖)) ^ M := by gcongr; exact le_max_left _ _
      _ = (max C 0 * 2 ^ M) * (1 + ‖z‖) ^ M := by rw [mul_pow]; ring
  have hint : Integrable (fun z ↦ g (phaseFst z 0) (phaseTail z) * wignerTau (1 / 2) u v z)
      volume :=
    integrable_mul_wignerTau_of_poly (1 / 2) u v hf_cont.aestronglyMeasurable hf_bd
  let e : ((ℝ × CoordinateSpace (m + m)) × ℝ) ≃L[ℝ] CoordinateSpace ((m + 1) + (m + 1)) :=
    (ContinuousLinearEquiv.prodComm ℝ (ℝ × CoordinateSpace (m + m)) ℝ).trans
      (splitSndZero m).symm
  have he_apply : ∀ (x₀ : ℝ) (z' : CoordinateSpace (m + m)) (ζ₀ : ℝ),
      e ((x₀, z'), ζ₀) = phaseJoin (m + 1)
        (EuclideanSpace.consEquivL ℝ m (x₀, phaseFst z'),
         EuclideanSpace.consEquivL ℝ m (ζ₀, phaseSnd z')) := fun x₀ z' ζ₀ ↦
    splitSndZero_symm_apply m ζ₀ x₀ z'
  have he_mp : MeasurePreserving e volume volume := by
    let φ₁ : (ℝ × CoordinateSpace (m + m)) × ℝ ≃ᵐ
        (ℝ × (CoordinateSpace m × CoordinateSpace m)) × ℝ :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (phaseJoin m).symm.toHomeomorph.toMeasurableEquiv).prodCongr (MeasurableEquiv.refl ℝ)
    let φ₂ : (ℝ × (CoordinateSpace m × CoordinateSpace m)) × ℝ ≃ᵐ
        (ℝ × CoordinateSpace m) × (ℝ × CoordinateSpace m) :=
      { toFun := fun q ↦ ((q.1.1, q.1.2.1), (q.2, q.1.2.2))
        invFun := fun r ↦ ((r.1.1, (r.1.2, r.2.2)), r.2.1)
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        measurable_toFun := by dsimp; fun_prop
        measurable_invFun := by dsimp; fun_prop }
    have hφ₁ : MeasurePreserving φ₁ volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod,
        Measure.volume_eq_prod]
      exact ((MeasurePreserving.id _).prod (measurePreserving_phaseJoin_symm m)).prod
        (MeasurePreserving.id _)
    have hφ₂ : MeasurePreserving φ₂ volume volume := by
      let μR : Measure ℝ := volume
      let μC : Measure (CoordinateSpace m) := volume
      have hs1 : MeasurePreserving
          (Prod.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := CoordinateSpace m)
            (γ := CoordinateSpace m)).symm id)
          ((μR.prod (μC.prod μC)).prod μR) (((μR.prod μC).prod μC).prod μR) :=
        ((MeasureTheory.measurePreserving_prodAssoc μR μC μC).symm).prod (MeasurePreserving.id _)
      have hs2 : MeasurePreserving
          (MeasurableEquiv.prodAssoc (α := ℝ × CoordinateSpace m)
            (β := CoordinateSpace m) (γ := ℝ))
          (((μR.prod μC).prod μC).prod μR) ((μR.prod μC).prod (μC.prod μR)) :=
        MeasureTheory.measurePreserving_prodAssoc _ _ _
      have hs3 : MeasurePreserving
          (Prod.map id (Prod.swap : CoordinateSpace m × ℝ → ℝ × CoordinateSpace m))
          ((μR.prod μC).prod (μC.prod μR)) ((μR.prod μC).prod (μR.prod μC)) :=
        (MeasurePreserving.id _).prod Measure.measurePreserving_swap
      have hfn : (⇑φ₂ : (ℝ × CoordinateSpace m × CoordinateSpace m) × ℝ →
          (ℝ × CoordinateSpace m) × ℝ × CoordinateSpace m) =
          Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc ∘
            Prod.map (⇑MeasurableEquiv.prodAssoc.symm) id := by
        funext ⟨⟨_, ⟨_, _⟩⟩, _⟩; rfl
      rw [hfn]
      simpa only [μR, μC, Measure.volume_eq_prod] using hs3.comp (hs2.comp hs1)
    have h1 : MeasurePreserving (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
        ((p.1.1, phaseFst p.1.2), (p.2, phaseSnd p.1.2))) volume volume := by
      have hcomp_eq : (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
          ((p.1.1, phaseFst p.1.2), (p.2, phaseSnd p.1.2))) = ⇑φ₂ ∘ ⇑φ₁ := by
        funext ⟨⟨x₀, z'⟩, ζ₀⟩
        have hfst : ((phaseJoin m).symm z').1 = phaseFst z' := by
          have h := congrArg phaseFst ((phaseJoin m).apply_symm_apply z')
          rw [phaseFst_phaseJoin] at h
          exact h
        have hsnd : ((phaseJoin m).symm z').2 = phaseSnd z' := by
          have h := congrArg phaseSnd ((phaseJoin m).apply_symm_apply z')
          rw [phaseSnd_phaseJoin] at h
          exact h
        change ((x₀, phaseFst z'), (ζ₀, phaseSnd z')) =
          ((x₀, ((phaseJoin m).symm z').1), (ζ₀, ((phaseJoin m).symm z').2))
        rw [hfst, hsnd]
      rw [hcomp_eq]
      exact hφ₂.comp hφ₁
    have h2 : MeasurePreserving
        (fun p : (ℝ × CoordinateSpace m) × (ℝ × CoordinateSpace m) ↦
          (EuclideanSpace.consEquivL ℝ m p.1, EuclideanSpace.consEquivL ℝ m p.2))
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (EuclideanSpace.measurePreserving_consEquivL m).prod
        (EuclideanSpace.measurePreserving_consEquivL m)
    have he_eq : (e : (ℝ × CoordinateSpace (m + m)) × ℝ →
          CoordinateSpace ((m + 1) + (m + 1))) =
        ⇑(phaseJoin (m + 1)) ∘
        (fun p : (ℝ × CoordinateSpace m) × (ℝ × CoordinateSpace m) ↦
          (EuclideanSpace.consEquivL ℝ m p.1, EuclideanSpace.consEquivL ℝ m p.2)) ∘
        (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
          ((p.1.1, phaseFst p.1.2), (p.2, phaseSnd p.1.2))) :=
      funext fun ⟨⟨x₀, z'⟩, ζ₀⟩ ↦ he_apply x₀ z' ζ₀
    rw [he_eq]
    exact (measurePreserving_phaseJoin (m + 1)).comp (h2.comp h1)
  have hint_e : Integrable (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
      g (phaseFst (e p) 0) (phaseTail (e p)) * wignerTau (1 / 2) u v (e p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he_mp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hint
  have hint_x0 : Integrable (fun x₀ : ℝ ↦ ∫ z' : CoordinateSpace (m + m),
      ∫ ζ₀ : ℝ, g (phaseFst (e ((x₀, z'), ζ₀)) 0) (phaseTail (e ((x₀, z'), ζ₀))) *
        wignerTau (1 / 2) u v (e ((x₀, z'), ζ₀))) volume :=
    hint_e.integral_prod_left.integral_prod_left
  refine hint_x0.congr (.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [quadTau_def]
  refine integral_congr_ae (.of_forall fun z' ↦ ?_)
  dsimp only
  have hval : ∀ ζ₀ : ℝ,
      g (phaseFst (e ((x₀, z'), ζ₀)) 0) (phaseTail (e ((x₀, z'), ζ₀))) = g x₀ z' :=
    fun ζ₀ ↦ by
      rw [he_apply, phaseFst_phaseJoin, phaseTail_phaseJoin_cons, phaseJoin_phaseFst_phaseSnd]
      simp
  simp_rw [hval, integral_const_mul]
  congr 1
  have hw := integral_wignerHalf_snd_zero u v x₀ (phaseFst z') (phaseSnd z')
  simpa only [he_apply, phaseJoin_phaseFst_phaseSnd] using hw

/-- Abstract slice-by-slice lower bound for any continuous polynomially bounded `ζ₀`-independent
real symbol `z ↦ g (phaseFst z 0) (phaseTail z)` whose `x₀`-slices satisfy a uniform lower bound
with constant `C_slice`. -/
theorem slicedQuadHalf_lowerBound {m : ℕ}
    {g : ℝ → CoordinateSpace (m + m) → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    {C_bd : ℝ} {M_bd : ℕ}
    (hg_bd : ∀ x₀ z', ‖g x₀ z'‖ ≤ C_bd * (1 + |x₀| + ‖z'‖) ^ M_bd)
    {C_slice : ℝ}
    (hslice_lb : ∀ x₀ : ℝ, ∀ v : 𝓢(CoordinateSpace m, ℂ),
      -(quadTau (1 / 2) (fun z' ↦ (g x₀ z' : ℂ)) v v).re ≤
        C_slice * ‖v.toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2)
    (u : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    -(quadTau (1 / 2) (fun z ↦ (g (phaseFst z 0) (phaseTail z) : ℂ)) u u).re ≤
      C_slice * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
  have hg_c_poly : ∀ x₀ z',
      ‖(g x₀ z' : ℂ)‖ ≤ C_bd * (1 + |x₀| + ‖z'‖) ^ M_bd := fun x₀ z' ↦ by
    simpa [Complex.norm_real] using hg_bd x₀ z'
  have hg_c_cont : Continuous (Function.uncurry fun x₀ z' ↦ (g x₀ z' : ℂ)) :=
    Complex.continuous_ofReal.comp hg_cont
  have hquad := quadHalf_of_indep_snd_zero (g := fun x₀ z' ↦ (g x₀ z' : ℂ))
    hg_c_cont hg_c_poly u u
  have hint_g := integrable_quadHalf_sliceZero (g := fun x₀ z' ↦ (g x₀ z' : ℂ))
    hg_c_cont hg_c_poly u u
  have hint_one := integrable_quadHalf_sliceZero (m := m) (g := fun _ _ ↦ (1 : ℂ))
    continuous_const (C := 1) (M := 0) (fun _ _ ↦ by simp) u u
  have hre_eq : (quadTau (1 / 2) (fun z ↦ (g (phaseFst z 0) (phaseTail z) : ℂ)) u u).re =
      ∫ x₀ : ℝ, (quadTau (1 / 2) (fun z' ↦ (g x₀ z' : ℂ))
        (schwartzSliceZero x₀ u) (schwartzSliceZero x₀ u)).re := by
    rw [hquad]
    exact (Complex.reCLM.integral_comp_comm hint_g).symm
  have hint_norm : Integrable (fun x₀ : ℝ ↦
      ‖(schwartzSliceZero x₀ u).toLp 2
        (volume : Measure (CoordinateSpace m))‖ ^ 2) volume := by
    refine (Complex.reCLM.integrable_comp hint_one).congr (.of_forall fun x₀ ↦ ?_)
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [quadTau_half_one_self, ← Complex.ofReal_pow, Complex.ofReal_re]
  calc -(quadTau (1 / 2) (fun z ↦ (g (phaseFst z 0) (phaseTail z) : ℂ)) u u).re
      = ∫ x₀ : ℝ, -(quadTau (1 / 2) (fun z' ↦ (g x₀ z' : ℂ))
          (schwartzSliceZero x₀ u) (schwartzSliceZero x₀ u)).re := by
        rw [hre_eq, ← integral_neg]
    _ ≤ ∫ x₀ : ℝ, C_slice *
          ‖(schwartzSliceZero x₀ u).toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2 := by
        refine integral_mono (Complex.reCLM.integrable_comp hint_g).neg
          (hint_norm.const_mul C_slice) fun x₀ ↦ ?_
        exact hslice_lb x₀ (schwartzSliceZero x₀ u)
    _ = C_slice * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
        rw [integral_const_mul, norm_toLp_sq_eq_integral_sliceZero]

/-- Slice-by-slice lower bound for a dimension-reduced symbol family of arbitrary semiclassical
order `d : ℤ`, lifting a dimension-`m` lower bound for `S(R^d, R⁻² |dz|²)` to dimension `m + 1`. -/
theorem slicedQuadHalf_lowerBound_of_order {m : ℕ} (d : ℤ)
    {M_slice : ℕ → ℝ} {C_slice : ℝ}
    (hIH : ∀ (R : ℝ), 1 ≤ R →
      ∀ (b : CoordinateSpace (m + m) → ℝ), ContDiff ℝ ∞ b → (∀ z', 0 ≤ b z') →
      (∀ k z', ‖iteratedFDeriv ℝ k b z'‖ ≤ M_slice k * R ^ (d - (k : ℤ))) →
      ∀ v : 𝓢(CoordinateSpace m, ℂ),
        -(quadTau (1 / 2) (fun z' ↦ (b z' : ℂ)) v v).re ≤
          C_slice * ‖v.toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2)
    {ρ₀ : ℝ} (hρ1 : 1 ≤ ρ₀)
    {R_slice : ℝ → CoordinateSpace (m + m) → ℝ}
    (hR_cd : ContDiff ℝ ∞ (Function.uncurry R_slice))
    (hR_nn : ∀ x₀ z', 0 ≤ R_slice x₀ z')
    (hR_slice_bd : ∀ x₀ k z', ‖iteratedFDeriv ℝ k (R_slice x₀) z'‖ ≤
      M_slice k * ρ₀ ^ (d - (k : ℤ)))
    (u : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    -(quadTau (1 / 2) (fun z ↦ (R_slice (phaseFst z 0) (phaseTail z) : ℂ)) u u).re ≤
      C_slice * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
  refine slicedQuadHalf_lowerBound hR_cd.continuous
    (C_bd := M_slice 0 * ρ₀ ^ d) (M_bd := 0)
    (fun x₀ z' ↦ by
      have h0 := hR_slice_bd x₀ 0 z'
      simpa [norm_iteratedFDeriv_zero] using h0)
    (fun x₀ v ↦ hIH ρ₀ hρ1 (R_slice x₀) (hR_cd.comp (contDiff_const.prodMk contDiff_id))
      (hR_nn x₀) (hR_slice_bd x₀) v) u

end SliceBounds

/-! ### Section 2: Derivative Bounds for Localized Quadratic-Factor Symbols -/

section QuadraticFactorDerivBounds

/-- Uniform derivative bounds for a localized quadratic-factor symbol
`Q_sym z = (phaseSnd z 0 - (Θ z).re)² * E z`, parameterized by an arbitrary cutoff radius
`R_cut > 0`, arbitrary scale `ρ₀ > 0`, and arbitrary exterior constant `cE : ℝ`:
gives `ρ₀^{4 - k}` bounds on `‖z‖ ≤ R_cut * ρ₀` and exact vanishing of `D^k Q_sym` for `k ≥ 3`
on the exterior `R_cut * ρ₀ < ‖z‖`. -/
theorem quadFactor_deriv_bounds (m : ℕ) {R_cut : ℝ} (hRcut : 0 < R_cut)
    (B_Θ M_E : ℕ → ℝ) (hBΘ0 : ∀ k, 0 ≤ B_Θ k) (hME0 : ∀ k, 0 ≤ M_E k) :
    ∃ C_Q : ℕ → ℝ, (∀ k, 0 ≤ C_Q k) ∧
      ∀ (ρ₀ cE : ℝ) (hρ : 0 < ρ₀)
        (φ_Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ))
        (E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
        (∀ w, R_cut < ‖w‖ → φ_Θ w = 0) →
        (∀ k w, ‖iteratedFDeriv ℝ k φ_Θ w‖ ≤ B_Θ k) →
        ContDiff ℝ ∞ E →
        (∀ z, R_cut * ρ₀ ≤ ‖z‖ → E z = cE) →
        (∀ k z, ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ))) →
        let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
          (ρ₀ : ℂ) • schwartzRescaleBump 0 hρ φ_Θ
        let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
          fun z ↦ (phaseSnd z 0 - (Θ z).re) ^ 2 * E z
        ContDiff ℝ ∞ Q_sym ∧
        (∀ k z, ‖z‖ ≤ R_cut * ρ₀ →
          ‖iteratedFDeriv ℝ k Q_sym z‖ ≤ C_Q k * ρ₀ ^ (4 - (k : ℤ))) ∧
        (∀ k, 3 ≤ k → ∀ z, R_cut * ρ₀ < ‖z‖ →
          iteratedFDeriv ℝ k Q_sym z = 0) := by
  let C_v : ℕ → ℝ := fun k ↦
    if k = 0 then R_cut + B_Θ 0 else if k = 1 then 1 + B_Θ 1 else B_Θ k
  have hCv0 : ∀ k, 0 ≤ C_v k := fun k ↦ by
    dsimp only [C_v]; split_ifs
    · linarith [hBΘ0 0]
    · linarith [hBΘ0 1]
    · exact hBΘ0 k
  let C_v2 : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_v i * C_v (k - i)
  have hCv20 : ∀ k, 0 ≤ C_v2 k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCv0 i)) (hCv0 (k - i))
  let C_Q : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_v2 i * M_E (k - i)
  have hCQ0 : ∀ k, 0 ≤ C_Q k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCv20 i)) (hME0 (k - i))
  refine ⟨C_Q, hCQ0,
    fun ρ₀ cE hρ φ_Θ E hφ_supp hφ_bd hE_cd hE_const hE_bd ↦ ?_⟩
  let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
    (ρ₀ : ℂ) • schwartzRescaleBump 0 hρ φ_Θ
  let θ : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ (Θ z).re
  let v : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ phaseSnd z 0 - θ z
  let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ v z ^ 2 * E z
  have hθ_cd : ContDiff ℝ ∞ θ := Complex.reCLM.contDiff.comp (Θ.smooth ⊤)
  have hv_eq : v = ⇑(sndZeroCLM m) - θ :=
    funext fun z ↦ by dsimp only [v, Pi.sub_apply]; rw [sndZeroCLM_apply]
  have hv_cd : ContDiff ℝ ∞ v := by
    rw [hv_eq]; exact (sndZeroCLM m).contDiff.sub hθ_cd
  have hQ_cd : ContDiff ℝ ∞ Q_sym := (hv_cd.pow 2).mul hE_cd
  -- Rescaled derivative bound on `θ`.
  have hθ_bd : ∀ k z, ‖iteratedFDeriv ℝ k θ z‖ ≤ B_Θ k * ρ₀ ^ (1 - (k : ℤ)) := by
    intro k z
    let S : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ] CoordinateSpace ((m + 1) + (m + 1)) :=
      ρ₀⁻¹ • ContinuousLinearMap.id ℝ _
    have hS_le : ‖S‖ ≤ ρ₀⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hθ_eq : θ = fun w ↦ ρ₀ • (Complex.reCLM ∘ (φ_Θ : _ → ℂ) ∘ S) w := by
      funext w
      simp [θ, Θ, S, schwartzRescaleBump_apply, smul_eq_mul]
    have hcd_comp : ContDiff ℝ ∞ ((φ_Θ : _ → ℂ) ∘ S) :=
      (φ_Θ.smooth ⊤).comp S.contDiff
    have hcd_re : ContDiff ℝ ∞ (Complex.reCLM ∘ (φ_Θ : _ → ℂ) ∘ S) :=
      Complex.reCLM.contDiff.comp hcd_comp
    rw [hθ_eq, iteratedFDeriv_const_smul_apply' (hcd_re.of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg hρ.le]
    have h1 : ‖iteratedFDeriv ℝ k (Complex.reCLM ∘ ((φ_Θ : _ → ℂ) ∘ S)) z‖ ≤
        ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ k ((φ_Θ : _ → ℂ) ∘ S) z‖ :=
      Complex.reCLM.norm_iteratedFDeriv_comp_left hcd_comp.contDiffAt (by simp)
    have hre_le : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
        simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm c
    rw [S.iteratedFDeriv_comp_right (φ_Θ.smooth ⊤) z (by simp)] at h1
    have hn := (iteratedFDeriv ℝ k (φ_Θ : _ → ℂ) (S z)).norm_compContinuousLinearMap_le
      (fun _ ↦ S)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hpow : ρ₀ * (ρ₀⁻¹) ^ k = ρ₀ ^ (1 - (k : ℤ)) := by
      rw [zpow_sub₀ hρ.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    calc ρ₀ * ‖iteratedFDeriv ℝ k (Complex.reCLM ∘ (φ_Θ : _ → ℂ) ∘ S) z‖
        ≤ ρ₀ * (1 * (B_Θ k * (ρ₀⁻¹) ^ k)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hρ.le
          exact mul_le_mul hre_le (hn.trans (mul_le_mul (hφ_bd k _)
            (pow_le_pow_left₀ (norm_nonneg _) hS_le k) (by positivity) (hBΘ0 k)))
            (norm_nonneg _) zero_le_one
      _ = B_Θ k * (ρ₀ * (ρ₀⁻¹) ^ k) := by ring
      _ = B_Θ k * ρ₀ ^ (1 - (k : ℤ)) := by rw [hpow]
  -- Derivative bound on `v` on `‖z‖ ≤ R_cut * ρ₀`.
  have hv_bd : ∀ k z, ‖z‖ ≤ R_cut * ρ₀ →
      ‖iteratedFDeriv ℝ k v z‖ ≤ C_v k * ρ₀ ^ (1 - (k : ℤ)) := fun k z hz ↦ by
    rw [hv_eq, iteratedFDeriv_sub_apply (sndZeroCLM m).contDiff.contDiffAt
      (hθ_cd.of_le (by simp)).contDiffAt]
    have hsub := norm_sub_le (iteratedFDeriv ℝ k (sndZeroCLM m) z) (iteratedFDeriv ℝ k θ z)
    refine hsub.trans ?_
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, sndZeroCLM_apply]
      have hζ : ‖phaseSnd z 0‖ ≤ R_cut * ρ₀ :=
        ((PiLp.norm_apply_le (phaseSnd z) 0).trans (norm_phaseSnd_le z)).trans hz
      have hθ0 := hθ_bd 0 z
      simp only [Nat.cast_zero, sub_zero, zpow_one, C_v, ↓reduceIte] at hθ0 ⊢
      linarith
    | succ k =>
      cases k with
      | zero =>
        change ‖iteratedFDeriv ℝ 1 (sndZeroCLM m) z‖ + ‖iteratedFDeriv ℝ 1 θ z‖ ≤
          C_v 1 * ρ₀ ^ (1 - ((1 : ℕ) : ℤ))
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        have hθ1 := hθ_bd 1 z
        simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, C_v, one_ne_zero,
          ↓reduceIte] at hθ1 ⊢
        linarith [norm_sndZeroCLM_le m]
      | succ k =>
        rw [iteratedFDeriv_sndZeroCLM_eq_zero (by omega), norm_zero, zero_add]
        have hθk := hθ_bd (k + 2) z
        dsimp only [C_v]
        simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
        exact hθk
  -- Leibniz bound on `v²` on `‖z‖ ≤ R_cut * ρ₀`.
  have hv2_bd : ∀ k z, ‖z‖ ≤ R_cut * ρ₀ →
      ‖iteratedFDeriv ℝ k (fun w ↦ v w ^ 2) z‖ ≤ C_v2 k * ρ₀ ^ (2 - (k : ℤ)) := by
    intro k z hz
    have hsq : (fun w ↦ v w ^ 2) = fun w ↦ v w * v w := funext fun w ↦ sq (v w)
    rw [hsq]
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
      hv_cd hv_cd z (n := k) (by simp)).trans ?_
    dsimp only [C_v2]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hv_bd i z hz
    have h2 := hv_bd (k - i) z hz
    have hCv_i : 0 ≤ C_v i := hCv0 i
    have hpow : ρ₀ ^ (1 - (i : ℤ)) * ρ₀ ^ (1 - ((k - i : ℕ) : ℤ)) =
        ρ₀ ^ (2 - (k : ℤ)) := by
      rw [← zpow_add₀ hρ.ne']
      congr 1; omega
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i v z‖ * ‖iteratedFDeriv ℝ (k - i) v z‖
        ≤ (k.choose i : ℝ) * (C_v i * ρ₀ ^ (1 - (i : ℤ))) *
            (C_v (k - i) * ρ₀ ^ (1 - ((k - i : ℕ) : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCv_i (by positivity)))
      _ = (k.choose i : ℝ) * C_v i * C_v (k - i) *
            (ρ₀ ^ (1 - (i : ℤ)) * ρ₀ ^ (1 - ((k - i : ℕ) : ℤ))) := by ring
      _ = (k.choose i : ℝ) * C_v i * C_v (k - i) * ρ₀ ^ (2 - (k : ℤ)) := by rw [hpow]
  -- Leibniz bound on `Q_sym = v² * E` on `‖z‖ ≤ R_cut * ρ₀`.
  have hQ_in : ∀ k z, ‖z‖ ≤ R_cut * ρ₀ →
      ‖iteratedFDeriv ℝ k Q_sym z‖ ≤ C_Q k * ρ₀ ^ (4 - (k : ℤ)) := fun k z hz ↦ by
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
      (hv_cd.pow 2) hE_cd z (n := k) (by simp)).trans ?_
    dsimp only [C_Q]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hv2_bd i z hz
    have h2 := hE_bd (k - i) z
    have hCv2_i : 0 ≤ C_v2 i := hCv20 i
    have hpow : ρ₀ ^ (2 - (i : ℤ)) * ρ₀ ^ (2 - ((k - i : ℕ) : ℤ)) =
        ρ₀ ^ (4 - (k : ℤ)) := by
      rw [← zpow_add₀ hρ.ne']
      congr 1; omega
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w ↦ v w ^ 2) z‖ *
            ‖iteratedFDeriv ℝ (k - i) E z‖
        ≤ (k.choose i : ℝ) * (C_v2 i * ρ₀ ^ (2 - (i : ℤ))) *
            (M_E (k - i) * ρ₀ ^ (2 - ((k - i : ℕ) : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCv2_i (by positivity)))
      _ = (k.choose i : ℝ) * C_v2 i * M_E (k - i) *
            (ρ₀ ^ (2 - (i : ℤ)) * ρ₀ ^ (2 - ((k - i : ℕ) : ℤ))) := by ring
      _ = (k.choose i : ℝ) * C_v2 i * M_E (k - i) * ρ₀ ^ (4 - (k : ℤ)) := by rw [hpow]
  -- Vanishing of `D^k Q_sym` for `k ≥ 3` on the exterior `R_cut * ρ₀ < ‖z‖`.
  have hQ_out : ∀ k, 3 ≤ k → ∀ z, R_cut * ρ₀ < ‖z‖ →
      iteratedFDeriv ℝ k Q_sym z = 0 := by
    intro k hk z hz
    let U : Set (CoordinateSpace ((m + 1) + (m + 1))) := {w | R_cut * ρ₀ < ‖w‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hfeq : Q_sym =ᶠ[nhds z] fun w ↦ cE • (sndZeroCLM m w * sndZeroCLM m w) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU_open.mem_nhds hz, fun w hw ↦ by
        have hgt : R_cut < ‖ρ₀⁻¹ • w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
            lt_inv_mul_iff₀ hρ, mul_comm]
          exact hw
        have hθ0 : θ w = 0 := by
          dsimp only [θ, Θ]
          rw [smul_apply, schwartzRescaleBump_apply, sub_zero, hφ_supp _ hgt, smul_zero,
            Complex.zero_re]
        dsimp only [Q_sym, v]
        rw [hθ0, sub_zero, hE_const w hw.le, sndZeroCLM_apply, smul_eq_mul, sq, mul_comm]⟩
    rw [(hfeq.iteratedFDeriv ℝ k).eq_of_nhds]
    have hsq_cd : ContDiff ℝ ∞ (fun w ↦ sndZeroCLM m w * sndZeroCLM m w) :=
      (sndZeroCLM m).contDiff.mul (sndZeroCLM m).contDiff
    rw [iteratedFDeriv_const_smul_apply' (hsq_cd.of_le (by simp)).contDiffAt]
    have hsq0 : iteratedFDeriv ℝ k (fun w ↦ sndZeroCLM m w * sndZeroCLM m w) z = 0 := by
      rw [← norm_le_zero_iff]
      refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
        (sndZeroCLM m).contDiff (sndZeroCLM m).contDiff z (n := k) (by simp)).trans ?_
      have hsum0 : ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (sndZeroCLM m) z‖ *
            ‖iteratedFDeriv ℝ (k - i) (sndZeroCLM m) z‖ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi2 : 2 ≤ i
        · rw [iteratedFDeriv_sndZeroCLM_eq_zero hi2 z, norm_zero, mul_zero, zero_mul]
        · rw [iteratedFDeriv_sndZeroCLM_eq_zero (k := k - i) (by omega) z, norm_zero, mul_zero]
      exact hsum0.le
    rw [hsq0, smul_zero]
  exact ⟨hQ_cd, hQ_in, hQ_out⟩

end QuadraticFactorDerivBounds

/-! ### Section 3: Weyl Expansion, Remainder Bounds, and Lower Bound for `(ζ₀ - θ)² E` -/

section QuadraticFactorLowerBound

/-- Uniform `S⁰₀,₀` bounds on the four Weyl-calculus remainder symbols `R_e2, R_ac, R_cm, R_sw`
arising from expanding `Q_{1/2}(E; (D₀ - Θ^w) u, (D₀ - Θ^w) u)`, parameterized over an arbitrary
cutoff radius `R_cut > 0` and arbitrary exterior constant `cE : ℝ`. -/
theorem quadFactor_weylRemainder_S00_bounds (m : ℕ) {R_cut : ℝ} (hRcut : 0 < R_cut)
    (B_Θ M_E : ℕ → ℝ) (hBΘ0 : ∀ k, 0 ≤ B_Θ k) (hME0 : ∀ k, 0 ≤ M_E k) :
    ∃ B_rem : ℝ, 0 ≤ B_rem ∧
      ∀ (ρ₀ cE : ℝ) (hρ1 : 1 ≤ ρ₀)
        (φ_Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ))
        (E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
        (∀ w, R_cut < ‖w‖ → φ_Θ w = 0) →
        (∀ k w, ‖iteratedFDeriv ℝ k φ_Θ w‖ ≤ B_Θ k) →
        ContDiff ℝ ∞ E →
        (∀ z, R_cut * ρ₀ ≤ ‖z‖ → E z = cE) →
        (∀ k z, ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ))) →
        let N : ℕ := 2 * (m + 1) + 1
        let v₀ : CoordinateSpace ((m + 1) + (m + 1)) :=
          EuclideanSpace.single (Fin.castAdd (m + 1) (0 : Fin (m + 1))) (1 : ℝ)
        let e_c : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (E z : ℂ)
        let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
          (ρ₀ : ℂ) • schwartzRescaleBump 0 (lt_of_lt_of_le zero_lt_one hρ1) φ_Θ
        let h : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
          fun z ↦ (phaseSnd z 0 : ℂ) * e_c z
        let q : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ fderiv ℝ e_c z v₀
        let R_e2 : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦
          ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e_c w v₀) z v₀
        let R_ac : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
          fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
        let R_cm : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
          fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
        let R_sw : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
          fun z ↦ weylSandwich Θ e_c Θ z - Θ z * Θ z * e_c z
        (ContDiff ℝ N R_e2 ∧
          ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R_e2 z‖ ≤ B_rem) ∧
        (ContDiff ℝ N R_ac ∧
          ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R_ac z‖ ≤ B_rem) ∧
        (ContDiff ℝ N R_cm ∧
          ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R_cm z‖ ≤ B_rem) ∧
        (ContDiff ℝ N R_sw ∧
          ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k R_sw z‖ ≤ B_rem) := by
  let N : ℕ := 2 * (m + 1) + 1
  obtain ⟨K_ac, C_ac, hCac0, hAC⟩ := exists_weylAnticomm_sub_two_mul_bounds (m + 1) hRcut N
  obtain ⟨K_cm, C_cm, hCcm0, hCM⟩ := exists_weylComm_bounds (m + 1) hRcut N
  obtain ⟨K_sw, C_sw, hCsw0, hSW⟩ := exists_weylSandwich_sub_mul_sq_global_S00 (m + 1) hRcut N
  let K_max : ℕ := max K_ac (max K_cm K_sw)
  let B_φ : ℝ := ∑ k ∈ Finset.range (K_max + 1), B_Θ k
  have hBφ0 : 0 ≤ B_φ := Finset.sum_nonneg fun k _ ↦ hBΘ0 k
  let M_e : ℝ := ∑ k ∈ Finset.range (N + 3), M_E k
  have hMe0 : 0 ≤ M_e := Finset.sum_nonneg fun k _ ↦ hME0 k
  let M_h : ℝ := ((N + 2 : ℕ) : ℝ) * M_e + R_cut * M_e
  have hMh0 : 0 ≤ M_h := by positivity
  let B_rem : ℝ :=
    max M_e (max (C_ac * M_h * B_φ) (max (C_cm * M_e * B_φ) (C_sw * M_e * B_φ ^ 2)))
  have hBrem0 : 0 ≤ B_rem := le_trans hMe0 (le_max_left _ _)
  refine ⟨B_rem, hBrem0,
    fun ρ₀ cE hρ1 φ_Θ E hφ_supp hφ_bd hE_cd hE_const hE_bd ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one hρ1
  let v₀ : CoordinateSpace ((m + 1) + (m + 1)) :=
    EuclideanSpace.single (Fin.castAdd (m + 1) (0 : Fin (m + 1))) (1 : ℝ)
  have hv₀_le : ‖v₀‖ ≤ 1 := by simp [v₀]
  let e_c : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (E z : ℂ)
  have hec_cd : ContDiff ℝ ∞ e_c := Complex.ofRealCLM.contDiff.comp hE_cd
  have hec_bd : ∀ k z,
      ‖iteratedFDeriv ℝ k e_c z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ)) := fun k z ↦ by
    have hcomp : e_c = Complex.ofRealLI ∘ E := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hE_cd.contDiffAt (by simp)]
    exact hE_bd k z
  have hME_le : ∀ k ≤ N + 2, M_E k ≤ M_e := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hME0 i) (Finset.mem_range.2 (by omega))
  have hBΘ_le : ∀ k ≤ K_max, B_Θ k ≤ B_φ := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hBΘ0 i) (Finset.mem_range.2 (by omega))
  have hec_hi : ∀ k, 2 ≤ k → k ≤ N + 2 → ∀ z,
      ‖iteratedFDeriv ℝ k e_c z‖ ≤ M_e := fun k hk1 hk2 z ↦ by
    have h1 := hec_bd k z
    have hpow : ρ₀ ^ (2 - (k : ℤ)) ≤ 1 := by
      have : (2 : ℤ) - (k : ℤ) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ hρ1 this
    calc ‖iteratedFDeriv ℝ k e_c z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ)) := h1
      _ ≤ M_E k * 1 := mul_le_mul_of_nonneg_left hpow (hME0 k)
      _ = M_E k := mul_one _
      _ ≤ M_e := hME_le k hk2
  -- 1. Bound `R_e2`.
  let q : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ fderiv ℝ e_c z v₀
  have hq_cd : ContDiff ℝ ∞ q := (hec_cd.fderiv_right (by simp)).clm_apply contDiff_const
  let R_e2 : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
    fun z ↦ ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ * fderiv ℝ q z v₀
  have hRe2_cd : ContDiff ℝ N R_e2 :=
    (contDiff_const.mul ((hq_cd.fderiv_right (by simp)).clm_apply contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hRe2_bd : ∀ k ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ k R_e2 z‖ ≤ B_rem := fun k hk z ↦ by
    have hcd2 : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ q z v₀) :=
      (hq_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hRe2_eq : R_e2 = fun z ↦ (((16 * π ^ 2 : ℝ) : ℂ)⁻¹) • fderiv ℝ q z v₀ :=
      funext fun z ↦ by simp [R_e2, smul_eq_mul]
    rw [hRe2_eq, iteratedFDeriv_const_smul_apply' (hcd2.of_le (by simp)).contDiffAt, norm_smul]
    have hpi : (1 : ℝ) ≤ 16 * π ^ 2 := by nlinarith [Real.two_le_pi]
    have hc_le : ‖(((16 * π ^ 2 : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hpi
    have h1 := norm_iteratedFDeriv_fderiv_apply_le hq_cd hv₀_le k z
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hec_cd hv₀_le (k + 1) z
    have h3 := hec_hi (k + 2) (by omega) (by omega) z
    have h4 : ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ q w v₀) z‖ ≤ M_e :=
      h1.trans (h2.trans h3)
    calc ‖(((16 * π ^ 2 : ℝ) : ℂ)⁻¹)‖ *
          ‖iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ q w v₀) z‖
        ≤ 1 * M_e := mul_le_mul hc_le h4 (norm_nonneg _) zero_le_one
      _ = M_e := one_mul _
      _ ≤ B_rem := le_max_left _ _
  -- 2. Bound `R_ac`.
  let h : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (phaseSnd z 0 : ℂ) * e_c z
  let h_re : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ sndZeroCLM m z * E z
  have hh_eq : h = Complex.ofRealLI ∘ h_re :=
    funext fun z ↦ by simp [h, h_re, e_c, sndZeroCLM_apply]
  have hhre_cd : ContDiff ℝ ∞ h_re := (sndZeroCLM m).contDiff.mul hE_cd
  have hh_cd : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) h := by
    rw [hh_eq]
    exact (Complex.ofRealLI.contDiff.comp hhre_cd).of_le (WithTop.coe_le_coe.2 le_top)
  have hh_poly : ∃ (Ch : ℝ) (Mh : ℕ), ∀ y, ‖h y‖ ≤ Ch * (1 + ‖y‖) ^ Mh := by
    refine ⟨M_E 0 * ρ₀ ^ 2, 1, fun y ↦ ?_⟩
    rw [pow_one, norm_mul, Complex.norm_real]
    have hζ : ‖phaseSnd y 0‖ ≤ 1 + ‖y‖ := by
      have h1 : ‖phaseSnd y 0‖ ≤ ‖y‖ :=
        (PiLp.norm_apply_le (phaseSnd y) 0).trans (norm_phaseSnd_le y)
      linarith
    have he0 : ‖e_c y‖ ≤ M_E 0 * ρ₀ ^ 2 := by
      have := hec_bd 0 y
      simpa [norm_iteratedFDeriv_zero] using this
    calc ‖phaseSnd y 0‖ * ‖e_c y‖ ≤ (1 + ‖y‖) * (M_E 0 * ρ₀ ^ 2) :=
          mul_le_mul hζ he0 (norm_nonneg _) (by positivity)
      _ = M_E 0 * ρ₀ ^ 2 * (1 + ‖y‖) := by ring
  have hh_deriv : ∀ k, 2 ≤ k → k ≤ N + 2 → ∀ y,
      ‖iteratedFDeriv ℝ k h y‖ ≤ M_h * ρ₀ ^ (3 - (k : ℤ)) := fun k hk1 hk2 y ↦ by
    rw [hh_eq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hhre_cd.contDiffAt (by simp)]
    by_cases hy : ‖y‖ ≤ R_cut * ρ₀
    · refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
        (sndZeroCLM m).contDiff hE_cd y (n := k) (by simp)).trans ?_
      have hsplit : ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (sndZeroCLM m) y‖ *
              ‖iteratedFDeriv ℝ (k - i) E y‖ =
          ‖sndZeroCLM m y‖ * ‖iteratedFDeriv ℝ k E y‖ +
            (k : ℝ) * ‖fderiv ℝ (sndZeroCLM m) y‖ *
              ‖iteratedFDeriv ℝ (k - 1) E y‖ := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk1
        rw [show 2 + r + 1 = (r + 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range (r + 1),
            (((2 + r).choose (x + 1 + 1) : ℝ) *
              ‖iteratedFDeriv ℝ (x + 1 + 1) (sndZeroCLM m) y‖ *
              ‖iteratedFDeriv ℝ (2 + r - (x + 1 + 1)) E y‖) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [iteratedFDeriv_sndZeroCLM_eq_zero (by omega), norm_zero, mul_zero, zero_mul]
        rw [htail, zero_add]
        simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          norm_iteratedFDeriv_zero, Nat.choose_one_right]
        rw [norm_iteratedFDeriv_one]; ring
      rw [hsplit, ContinuousLinearMap.fderiv]
      have hζ_le : ‖sndZeroCLM m y‖ ≤ R_cut * ρ₀ := by
        rw [sndZeroCLM_apply]
        exact ((PiLp.norm_apply_le (phaseSnd y) 0).trans (norm_phaseSnd_le y)).trans hy
      have hE1 := hE_bd k y
      have hE2 := hE_bd (k - 1) y
      have hp1 : ρ₀ * ρ₀ ^ (2 - (k : ℤ)) = ρ₀ ^ (3 - (k : ℤ)) := by
        rw [← zpow_one_add₀ hρ_pos.ne']; congr 1; omega
      have hp2 : ρ₀ ^ (2 - ((k - 1 : ℕ) : ℤ)) = ρ₀ ^ (3 - (k : ℤ)) := by congr 1; omega
      rw [hp2] at hE2
      have hMe_k : M_E k ≤ M_e := hME_le k hk2
      have hMe_k1 : M_E (k - 1) ≤ M_e := hME_le (k - 1) (by omega)
      have hk_le : (k : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      calc ‖sndZeroCLM m y‖ * ‖iteratedFDeriv ℝ k E y‖ +
              (k : ℝ) * ‖sndZeroCLM m‖ * ‖iteratedFDeriv ℝ (k - 1) E y‖
          ≤ (R_cut * ρ₀) * (M_e * ρ₀ ^ (2 - (k : ℤ))) +
              ((N + 2 : ℕ) : ℝ) * 1 * (M_e * ρ₀ ^ (3 - (k : ℤ))) := by
            have hA : ‖sndZeroCLM m y‖ * ‖iteratedFDeriv ℝ k E y‖ ≤
                (R_cut * ρ₀) * (M_e * ρ₀ ^ (2 - (k : ℤ))) :=
              mul_le_mul hζ_le (hE1.trans (mul_le_mul_of_nonneg_right hMe_k (by positivity)))
                (norm_nonneg _) (by positivity)
            have hB : (k : ℝ) * ‖sndZeroCLM m‖ * ‖iteratedFDeriv ℝ (k - 1) E y‖ ≤
                ((N + 2 : ℕ) : ℝ) * 1 * (M_e * ρ₀ ^ (3 - (k : ℤ))) :=
              mul_le_mul (mul_le_mul hk_le (norm_sndZeroCLM_le m) (norm_nonneg _) (by positivity))
                (hE2.trans (mul_le_mul_of_nonneg_right hMe_k1 (by positivity)))
                (norm_nonneg _) (by positivity)
            linarith
        _ = R_cut * M_e * (ρ₀ * ρ₀ ^ (2 - (k : ℤ))) +
              ((N + 2 : ℕ) : ℝ) * M_e * ρ₀ ^ (3 - (k : ℤ)) := by ring
        _ = M_h * ρ₀ ^ (3 - (k : ℤ)) := by rw [hp1]; dsimp only [M_h]; ring
    · push Not at hy
      let U : Set (CoordinateSpace ((m + 1) + (m + 1))) := {w | R_cut * ρ₀ < ‖w‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
      have hfeq : h_re =ᶠ[nhds y] fun w ↦ cE • sndZeroCLM m w :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU_open.mem_nhds hy, fun w hw ↦ by
          dsimp only [h_re]
          rw [hE_const w hw.le, smul_eq_mul, mul_comm]⟩
      rw [(hfeq.iteratedFDeriv ℝ k).eq_of_nhds,
        iteratedFDeriv_const_smul_apply' (sndZeroCLM m).contDiff.contDiffAt,
        iteratedFDeriv_sndZeroCLM_eq_zero hk1 y, smul_zero, norm_zero]
      positivity
  have hAC_res := hAC h 0 ρ₀ M_h B_φ hρ1 φ_Θ hMh0 hBφ0 hh_cd hh_poly
    (fun y ↦ by simpa using hh_deriv 2 le_rfl (by omega) y)
    (fun j hj1 hj2 y ↦ by
      have h1 := hh_deriv (j + 2) (by omega) (by omega) y
      have hpow : ρ₀ ^ (3 - ((j + 2 : ℕ) : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hρ1 (by omega)
      calc ‖iteratedFDeriv ℝ (j + 2) h y‖ ≤ M_h * ρ₀ ^ (3 - ((j + 2 : ℕ) : ℤ)) := h1
        _ ≤ M_h * 1 := mul_le_mul_of_nonneg_left hpow hMh0
        _ = M_h := mul_one _)
    hφ_supp
    (fun k hk w ↦ (hφ_bd k w).trans (hBΘ_le k (hk.trans (le_max_left _ _))))
  -- 3. Bound `R_cm`.
  have hq_poly : ∃ (Cq : ℝ) (Mq : ℕ), ∀ y, ‖q y‖ ≤ Cq * (1 + ‖y‖) ^ Mq := by
    refine ⟨M_E 1 * ρ₀, 0, fun y ↦ ?_⟩
    rw [pow_zero, mul_one]
    have h1 := norm_iteratedFDeriv_fderiv_apply_le hec_cd hv₀_le 0 y
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 := hec_bd 1 y
    simp only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at h2
    exact h1.trans h2
  have hCM_res := hCM q 0 ρ₀ M_e B_φ hρ1 φ_Θ hMe0 hBφ0
    (hq_cd.of_le (WithTop.coe_le_coe.2 le_top)) hq_poly
    (fun j hj y ↦ (norm_iteratedFDeriv_fderiv_apply_le hec_cd hv₀_le (j + 1) y).trans
      (hec_hi (j + 2) (by omega) (by omega) y))
    hφ_supp
    (fun k hk w ↦ (hφ_bd k w).trans
      (hBΘ_le k (hk.trans ((le_max_left _ _).trans (le_max_right _ _)))))
  -- 4. Bound `R_sw`.
  have hSW_res := hSW e_c 0 ρ₀ M_e B_φ hρ1 φ_Θ hMe0 hBφ0
    (hec_cd.of_le (WithTop.coe_le_coe.2 le_top))
    (fun y ↦ by
      have h0 := hec_bd 0 y
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, zpow_two, ← sq] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (hME_le 0 (by omega)) (by positivity)))
    (fun y ↦ by
      have h1 := hec_bd 1 y
      rw [norm_iteratedFDeriv_one] at h1
      simp only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hME_le 1 (by omega)) hρ_pos.le))
    (fun j hj y ↦ hec_hi (j + 2) (by omega) (by omega) y)
    hφ_supp
    (fun k hk w ↦ (hφ_bd k w).trans
      (hBΘ_le k (hk.trans ((le_max_right _ _).trans (le_max_right _ _)))))
  refine ⟨⟨hRe2_cd, hRe2_bd⟩,
    ⟨hAC_res.1, fun k hk z ↦ (hAC_res.2 k hk z).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩,
    ⟨hCM_res.1, fun k hk z ↦ (hCM_res.2 k hk z).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩,
    ⟨hSW_res.1, fun k hk z ↦ (hSW_res.2 k hk z).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩⟩

/-- Exact 4-term Weyl calculus expansion of `Q_{1/2}(e_c; (D₀ - Θ^w) u, (D₀ - Θ^w) u)` for any
real-valued Schwartz symbol `Θ` and smooth bounded-`C²` symbol `E`. -/
theorem quadFactor_weyl_expansion {m : ℕ}
    (Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ))
    (hΘ_real : ∀ w, (Θ w).im = 0)
    {E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ}
    (hE_cd : ContDiff ℝ ∞ E)
    {M0 M1 M2 : ℝ} (hE0 : ∀ z, ‖E z‖ ≤ M0)
    (hE1 : ∀ z, ‖iteratedFDeriv ℝ 1 E z‖ ≤ M1)
    (hE2 : ∀ z, ‖iteratedFDeriv ℝ 2 E z‖ ≤ M2)
    (u : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    let v₀ : CoordinateSpace ((m + 1) + (m + 1)) :=
      EuclideanSpace.single (Fin.castAdd (m + 1) (0 : Fin (m + 1))) (1 : ℝ)
    let e_c : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (E z : ℂ)
    let h : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (phaseSnd z 0 : ℂ) * e_c z
    let q : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ fderiv ℝ e_c z v₀
    let c₀ : ℂ := (4 * (π : ℂ) * Complex.I)⁻¹
    let R_e2 : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦
      ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e_c w v₀) z v₀
    let R_ac : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
      fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
    let R_cm : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
      fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
    let R_sw : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
      fun z ↦ weylSandwich Θ e_c Θ z - Θ z * Θ z * e_c z
    let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
      fun z ↦ (phaseSnd z 0 - (Θ z).re) ^ 2 * E z
    let w₁ : 𝓢(CoordinateSpace (m + 1), ℂ) := PaperLib.schwartzCoordDiff 0 u - weylOp Θ u
    quadTau (1 / 2) e_c w₁ w₁ =
      quadTau (1 / 2) (fun z ↦ (Q_sym z : ℂ)) u u +
      quadTau (1 / 2) R_e2 u u - quadTau (1 / 2) R_ac u u -
      c₀ * quadTau (1 / 2) R_cm u u + quadTau (1 / 2) R_sw u u := by
  let v₀ : CoordinateSpace ((m + 1) + (m + 1)) :=
    EuclideanSpace.single (Fin.castAdd (m + 1) (0 : Fin (m + 1))) (1 : ℝ)
  have hv₀_le : ‖v₀‖ ≤ 1 := by simp [v₀]
  let e_c : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (E z : ℂ)
  let h : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (phaseSnd z 0 : ℂ) * e_c z
  let q : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ fderiv ℝ e_c z v₀
  let c₀ : ℂ := (4 * (π : ℂ) * Complex.I)⁻¹
  let R_e2 : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
    fun z ↦ ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e_c w v₀) z v₀
  let R_ac : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
    fun z ↦ weylProdLeft Θ h z + weylProdRight h Θ z - 2 * Θ z * h z
  let R_cm : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
    fun z ↦ weylProdRight q Θ z - weylProdLeft Θ q z
  let R_sw : CoordinateSpace ((m + 1) + (m + 1)) → ℂ :=
    fun z ↦ weylSandwich Θ e_c Θ z - Θ z * Θ z * e_c z
  let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
    fun z ↦ (phaseSnd z 0 - (Θ z).re) ^ 2 * E z
  let w₁ : 𝓢(CoordinateSpace (m + 1), ℂ) := PaperLib.schwartzCoordDiff 0 u - weylOp Θ u
  have hec_cd : ContDiff ℝ ∞ e_c := Complex.ofRealCLM.contDiff.comp hE_cd
  have hq_cd : ContDiff ℝ ∞ q := (hec_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (E 0)).trans (hE0 0)
  have hM1_nn : 0 ≤ M1 := (norm_nonneg _).trans (hE1 0)
  have hM2_nn : 0 ≤ M2 := (norm_nonneg _).trans (hE2 0)
  let C_e : ℝ := max M0 (max M1 M2)
  have hCe0 : 0 ≤ C_e := le_trans hM0_nn (le_max_left _ _)
  have he_bd : ∀ z, ‖e_c z‖ ≤ C_e * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [pow_zero, mul_one, Complex.norm_real]
    exact (hE0 z).trans (le_max_left _ _)
  have he'_bd : ∀ z, ‖q z‖ ≤ C_e * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [pow_zero, mul_one]
    have h1 := norm_iteratedFDeriv_fderiv_apply_le hec_cd hv₀_le 0 z
    rw [norm_iteratedFDeriv_zero] at h1
    have hcomp : e_c = Complex.ofRealLI ∘ E := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hE_cd.contDiffAt (by simp)] at h1
    exact h1.trans ((hE1 z).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have he''_bd : ∀ z, ‖fderiv ℝ q z v₀‖ ≤ C_e * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [pow_zero, mul_one]
    have h1 := norm_iteratedFDeriv_fderiv_apply_le hq_cd hv₀_le 0 z
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hec_cd hv₀_le 1 z
    rw [norm_iteratedFDeriv_zero] at h1
    have hcomp : e_c = Complex.ofRealLI ∘ E := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hE_cd.contDiffAt (by simp)] at h2
    exact (h1.trans h2).trans ((hE2 z).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΘ_conj : schwartzConj Θ = Θ := by
    ext z
    rw [schwartzConj_apply]
    exact Complex.conj_eq_iff_im.2 (hΘ_real z)
  have hΘ_eq_re : ∀ z, Θ z = ((Θ z).re : ℂ) := fun z ↦ by
    apply Complex.ext
    · simp
    · simp [hΘ_real z]
  -- Expand `Q(e_c; D₀ u - Θ^w u, D₀ u - Θ^w u)` into 4 terms.
  have h4 : quadTau (1 / 2) e_c w₁ w₁ =
      quadTau (1 / 2) e_c (PaperLib.schwartzCoordDiff 0 u) (PaperLib.schwartzCoordDiff 0 u) -
      quadTau (1 / 2) e_c (PaperLib.schwartzCoordDiff 0 u) (weylOp Θ u) -
      quadTau (1 / 2) e_c (weylOp Θ u) (PaperLib.schwartzCoordDiff 0 u) +
      quadTau (1 / 2) e_c (weylOp Θ u) (weylOp Θ u) := by
    dsimp only [w₁]
    rw [quadTau_sub_left (1 / 2) hec_cd.continuous.aestronglyMeasurable he_bd,
      quadTau_sub_right (1 / 2) hec_cd.continuous.aestronglyMeasurable he_bd,
      quadTau_sub_right (1 / 2) hec_cd.continuous.aestronglyMeasurable he_bd]
    ring
  -- Term 1: `Q(e_c; D₀ u, D₀ u)`.
  have hT1 : quadTau (1 / 2) e_c
      (PaperLib.schwartzCoordDiff 0 u) (PaperLib.schwartzCoordDiff 0 u) =
      quadTau (1 / 2) (fun z ↦ ((phaseSnd z 0 : ℂ) ^ 2) * e_c z + R_e2 z) u u :=
    PaperLib.quadHalf_schwartzCoordDiff_both 0
      (hec_cd.of_le (by simp)) he_bd he'_bd he''_bd u u
  -- Term 2: `Q(e_c; D₀ u, Θ^w u)`.
  have hh_cont : Continuous h :=
    (Complex.continuous_ofReal.comp ((sndZeroCLM m).continuous.congr fun z ↦
      sndZeroCLM_apply m z)).mul hec_cd.continuous
  have hh_bd : ∀ z, ‖h z‖ ≤ C_e * (1 + ‖z‖) ^ 1 := fun z ↦ by
    rw [pow_one, norm_mul, Complex.norm_real]
    have hζ : ‖phaseSnd z 0‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z 0‖ ≤ ‖z‖ :=
        (PiLp.norm_apply_le (phaseSnd z) 0).trans (norm_phaseSnd_le z)
      linarith
    have he0 := he_bd z; rw [pow_zero, mul_one] at he0
    calc ‖phaseSnd z 0‖ * ‖e_c z‖ ≤ (1 + ‖z‖) * C_e :=
          mul_le_mul hζ he0 (norm_nonneg _) (by positivity)
      _ = C_e * (1 + ‖z‖) := mul_comm _ _
  have hhmq_bd : ∀ z, ‖h z - c₀ * q z‖ ≤
      (C_e + ‖c₀‖ * C_e) * (1 + ‖z‖) ^ 1 := fun z ↦ by
    have h1 := hh_bd z
    have h2 := he'_bd z; rw [pow_zero, mul_one] at h2
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖h z - c₀ * q z‖ ≤ ‖h z‖ + ‖c₀‖ * ‖q z‖ := by
          simpa [norm_mul] using norm_sub_le (h z) (c₀ * q z)
      _ ≤ C_e * (1 + ‖z‖) ^ 1 + ‖c₀‖ * C_e * (1 + ‖z‖) ^ 1 := by
          have hq1 : ‖c₀‖ * ‖q z‖ ≤ ‖c₀‖ * C_e * (1 + ‖z‖) ^ 1 := by
            rw [pow_one]
            calc ‖c₀‖ * ‖q z‖ ≤ ‖c₀‖ * C_e :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ ≤ ‖c₀‖ * C_e * (1 + ‖z‖) := le_mul_of_one_le_right (by positivity) h1z
          linarith
      _ = (C_e + ‖c₀‖ * C_e) * (1 + ‖z‖) ^ 1 := by ring
  have hhpq_bd : ∀ z, ‖h z + c₀ * q z‖ ≤
      (C_e + ‖c₀‖ * C_e) * (1 + ‖z‖) ^ 1 := fun z ↦ by
    have h1 := hh_bd z
    have h2 := he'_bd z; rw [pow_zero, mul_one] at h2
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖h z + c₀ * q z‖ ≤ ‖h z‖ + ‖c₀‖ * ‖q z‖ := by
          simpa [norm_mul] using norm_add_le (h z) (c₀ * q z)
      _ ≤ C_e * (1 + ‖z‖) ^ 1 + ‖c₀‖ * C_e * (1 + ‖z‖) ^ 1 := by
          have hq1 : ‖c₀‖ * ‖q z‖ ≤ ‖c₀‖ * C_e * (1 + ‖z‖) ^ 1 := by
            rw [pow_one]
            calc ‖c₀‖ * ‖q z‖ ≤ ‖c₀‖ * C_e :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ ≤ ‖c₀‖ * C_e * (1 + ‖z‖) := le_mul_of_one_le_right (by positivity) h1z
          linarith
      _ = (C_e + ‖c₀‖ * C_e) * (1 + ‖z‖) ^ 1 := by ring
  have hT2 : quadTau (1 / 2) e_c (PaperLib.schwartzCoordDiff 0 u) (weylOp Θ u) =
      quadTau (1 / 2) (fun z ↦ weylProdLeft Θ h z - c₀ * weylProdLeft Θ q z) u u := by
    rw [PaperLib.quadHalf_schwartzCoordDiff_left 0
      (hec_cd.of_le (by simp)) he_bd he'_bd u (weylOp Θ u)]
    have hmeas : AEStronglyMeasurable (fun z ↦ h z - c₀ * q z) volume :=
      (hh_cont.sub (continuous_const.mul hq_cd.continuous)).aestronglyMeasurable
    change quadTau (1 / 2) (fun z ↦ h z - c₀ * q z) u (weylOp Θ u) = _
    rw [quadHalf_weylOp_right hmeas hhmq_bd Θ u u, hΘ_conj]
    congr 1
    exact funext fun z ↦
      weylProdLeft_sub_const_mul Θ hh_cont hq_cd.continuous hh_bd he'_bd c₀ z
  -- Term 3: `Q(e_c; Θ^w u, D₀ u)`.
  have hT3 : quadTau (1 / 2) e_c (weylOp Θ u) (PaperLib.schwartzCoordDiff 0 u) =
      quadTau (1 / 2) (fun z ↦ weylProdRight h Θ z + c₀ * weylProdRight q Θ z) u u := by
    rw [PaperLib.quadHalf_schwartzCoordDiff_right 0
      (hec_cd.of_le (by simp)) he_bd he'_bd (weylOp Θ u) u]
    have hmeas : AEStronglyMeasurable (fun z ↦ h z + c₀ * q z) volume :=
      (hh_cont.add (continuous_const.mul hq_cd.continuous)).aestronglyMeasurable
    change quadTau (1 / 2) (fun z ↦ h z + c₀ * q z) (weylOp Θ u) u = _
    rw [quadHalf_weylOp_left hmeas hhpq_bd Θ u u]
    congr 1
    exact funext fun z ↦
      weylProdRight_add_const_mul Θ hh_cont hq_cd.continuous hh_bd he'_bd c₀ z
  -- Term 4: `Q(e_c; Θ^w u, Θ^w u)`.
  have hT4 : quadTau (1 / 2) e_c (weylOp Θ u) (weylOp Θ u) =
      quadTau (1 / 2) (weylSandwich Θ e_c Θ) u u := by
    rw [quadHalf_weylOp_both hec_cd.continuous.aestronglyMeasurable he_bd Θ Θ u u, hΘ_conj]
  -- Combine all 4 terms using linearity of `quadTau (1 / 2)` on polynomially bounded symbols.
  have hRe2_cd : ContDiff ℝ ∞ R_e2 :=
    contDiff_const.mul ((hq_cd.fderiv_right (by simp)).clm_apply contDiff_const)
  have hRe2_meas : AEStronglyMeasurable R_e2 volume :=
    hRe2_cd.continuous.aestronglyMeasurable
  have hRe2_poly : ∀ z, ‖R_e2 z‖ ≤
      (‖(((16 * π ^ 2 : ℝ) : ℂ)⁻¹)‖ * C_e) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [pow_zero, mul_one, norm_mul]
    have h1 := he''_bd z; rw [pow_zero, mul_one] at h1
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hΘ_bd : ∃ BΘ : ℝ, 0 ≤ BΘ ∧ ∀ z, ‖Θ z‖ ≤ BΘ := by
    obtain ⟨C, hC⟩ := Θ.decay' 0 0
    refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
    have hz := hC z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hz
    exact hz.trans (le_max_left _ _)
  obtain ⟨BΘ, hBΘ_nn, hBΘ_le⟩ := hΘ_bd
  obtain ⟨C_lh, hClh0, hClh⟩ := exists_poly_bound_weylProdLeft hh_bd Θ
  obtain ⟨C_rh, hCrh0, hCrh⟩ := exists_poly_bound_weylProdRight hh_bd Θ
  obtain ⟨C_lq, hClq0, hClq⟩ := exists_poly_bound_weylProdLeft he'_bd Θ
  obtain ⟨C_rq, hCrq0, hCrq⟩ := exists_poly_bound_weylProdRight he'_bd Θ
  obtain ⟨C_re, hCre0, hCre⟩ := exists_poly_bound_weylProdRight he_bd Θ
  obtain ⟨C_sw, hCsw0, hCsw⟩ := exists_poly_bound_weylProdLeft hCre Θ
  have hsw_meas : AEStronglyMeasurable (weylSandwich Θ e_c Θ) volume := by
    have heq : weylSandwich Θ e_c Θ = weylProdLeft Θ (weylProdRight e_c Θ) :=
      funext fun z ↦ (weylProdLeft_weylProdRight e_c Θ Θ z).symm
    rw [heq]
    exact aestronglyMeasurable_weylProdLeft
      (aestronglyMeasurable_weylProdRight hec_cd.continuous.aestronglyMeasurable Θ) Θ
  have hsw_poly : ∀ z, ‖weylSandwich Θ e_c Θ z‖ ≤ C_sw * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [← weylProdLeft_weylProdRight]; exact hCsw z
  have hΘh_meas : AEStronglyMeasurable (fun z ↦ 2 * Θ z * h z) volume :=
    ((continuous_const.mul Θ.continuous).mul hh_cont).aestronglyMeasurable
  have hΘh_poly : ∀ z, ‖2 * Θ z * h z‖ ≤
      (2 * BΘ * C_e) * (1 + ‖z‖) ^ 1 := fun z ↦ by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖Θ z‖ * ‖h z‖ ≤ 2 * BΘ * (C_e * (1 + ‖z‖) ^ 1) := by
          gcongr
          · exact hBΘ_le z
          · exact hh_bd z
      _ = 2 * BΘ * C_e * (1 + ‖z‖) ^ 1 := by ring
  have hΘ2e_meas : AEStronglyMeasurable (fun z ↦ Θ z * Θ z * e_c z) volume :=
    ((Θ.continuous.mul Θ.continuous).mul hec_cd.continuous).aestronglyMeasurable
  have hΘ2e_poly : ∀ z, ‖Θ z * Θ z * e_c z‖ ≤
      (BΘ ^ 2 * C_e) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [pow_zero, mul_one, norm_mul, norm_mul]
    have he0 := he_bd z; rw [pow_zero, mul_one] at he0
    calc ‖Θ z‖ * ‖Θ z‖ * ‖e_c z‖ ≤ BΘ * BΘ * C_e := by
          gcongr
          · exact hBΘ_le z
          · exact hBΘ_le z
      _ = BΘ ^ 2 * C_e := by ring
  have hζ2e_meas : AEStronglyMeasurable (fun z ↦ ((phaseSnd z 0 : ℂ) ^ 2) * e_c z) volume :=
    (((Complex.continuous_ofReal.comp ((sndZeroCLM m).continuous.congr fun z ↦
      sndZeroCLM_apply m z)).pow 2).mul hec_cd.continuous).aestronglyMeasurable
  have hζ2e_poly : ∀ z, ‖((phaseSnd z 0 : ℂ) ^ 2) * e_c z‖ ≤
      C_e * (1 + ‖z‖) ^ 2 := fun z ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real]
    have hζ : ‖phaseSnd z 0‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z 0‖ ≤ ‖z‖ :=
        (PiLp.norm_apply_le (phaseSnd z) 0).trans (norm_phaseSnd_le z)
      linarith
    have he0 := he_bd z; rw [pow_zero, mul_one] at he0
    calc ‖phaseSnd z 0‖ ^ 2 * ‖e_c z‖ ≤ (1 + ‖z‖) ^ 2 * C_e :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ 2) he0 (norm_nonneg _) (by positivity)
      _ = C_e * (1 + ‖z‖) ^ 2 := mul_comm _ _
  have hRac_meas : AEStronglyMeasurable R_ac volume :=
    ((aestronglyMeasurable_weylProdLeft hh_cont.aestronglyMeasurable Θ).add
      (aestronglyMeasurable_weylProdRight hh_cont.aestronglyMeasurable Θ)).sub hΘh_meas
  have hRac_poly : ∀ z, ‖R_ac z‖ ≤
      (C_lh + C_rh + 2 * BΘ * C_e) * (1 + ‖z‖) ^ 1 := fun z ↦ by
    dsimp only [R_ac]
    have h1 := norm_sub_le (weylProdLeft Θ h z + weylProdRight h Θ z) (2 * Θ z * h z)
    have h2 := norm_add_le (weylProdLeft Θ h z) (weylProdRight h Θ z)
    linarith [hClh z, hCrh z, hΘh_poly z]
  have hRcm_meas : AEStronglyMeasurable R_cm volume :=
    (aestronglyMeasurable_weylProdRight hq_cd.continuous.aestronglyMeasurable Θ).sub
      (aestronglyMeasurable_weylProdLeft hq_cd.continuous.aestronglyMeasurable Θ)
  have hRcm_poly : ∀ z, ‖R_cm z‖ ≤ (C_rq + C_lq) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    dsimp only [R_cm]
    have h1 := norm_sub_le (weylProdRight q Θ z) (weylProdLeft Θ q z)
    linarith [hCrq z, hClq z]
  have hRsw_meas : AEStronglyMeasurable R_sw volume := hsw_meas.sub hΘ2e_meas
  have hRsw_poly : ∀ z, ‖R_sw z‖ ≤
      (C_sw + BΘ ^ 2 * C_e) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    dsimp only [R_sw]
    have h1 := norm_sub_le (weylSandwich Θ e_c Θ z) (Θ z * Θ z * e_c z)
    linarith [hsw_poly z, hΘ2e_poly z]
  have hQsym_eq : (fun z ↦ (Q_sym z : ℂ)) = fun z ↦
      ((phaseSnd z 0 : ℂ) ^ 2) * e_c z - 2 * Θ z * h z + Θ z * Θ z * e_c z :=
    funext fun z ↦ by
      dsimp only [Q_sym, h, e_c]
      push_cast
      rw [← hΘ_eq_re z]; ring
  change quadTau (1 / 2) e_c w₁ w₁ =
    quadTau (1 / 2) (fun z ↦ (Q_sym z : ℂ)) u u +
    quadTau (1 / 2) R_e2 u u - quadTau (1 / 2) R_ac u u -
    c₀ * quadTau (1 / 2) R_cm u u + quadTau (1 / 2) R_sw u u
  rw [h4, hT1, hT2, hT3, hT4]
  rw [quadTau_add_symbol (1 / 2) hζ2e_meas hRe2_meas hζ2e_poly hRe2_poly u u]
  have hclq_poly : ∀ z, ‖c₀ * weylProdLeft Θ q z‖ ≤
      (‖c₀‖ * C_lq) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hClq z) (norm_nonneg _)).trans_eq (by ring)
  have hcrq_poly : ∀ z, ‖c₀ * weylProdRight q Θ z‖ ≤
      (‖c₀‖ * C_rq) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hCrq z) (norm_nonneg _)).trans_eq (by ring)
  rw [quadTau_sub_symbol (1 / 2)
    (aestronglyMeasurable_weylProdLeft hh_cont.aestronglyMeasurable Θ)
    ((aestronglyMeasurable_weylProdLeft hq_cd.continuous.aestronglyMeasurable Θ).const_mul c₀)
    hClh hclq_poly u u]
  rw [quadTau_add_symbol (1 / 2)
    (aestronglyMeasurable_weylProdRight hh_cont.aestronglyMeasurable Θ)
    ((aestronglyMeasurable_weylProdRight hq_cd.continuous.aestronglyMeasurable Θ).const_mul c₀)
    hCrh hcrq_poly u u]
  rw [quadTau_const_mul_symbol (1 / 2) c₀, quadTau_const_mul_symbol (1 / 2) c₀]
  have hsum_ac : quadTau (1 / 2) (weylProdLeft Θ h) u u +
        quadTau (1 / 2) (weylProdRight h Θ) u u =
      quadTau (1 / 2) (fun z ↦ 2 * Θ z * h z) u u + quadTau (1 / 2) R_ac u u := by
    rw [← quadTau_add_symbol (1 / 2)
      (aestronglyMeasurable_weylProdLeft hh_cont.aestronglyMeasurable Θ)
      (aestronglyMeasurable_weylProdRight hh_cont.aestronglyMeasurable Θ) hClh hCrh u u,
      ← quadTau_add_symbol (1 / 2) hΘh_meas hRac_meas hΘh_poly hRac_poly u u]
    congr 1; funext z; dsimp only [R_ac]; ring
  have hdiff_cm : quadTau (1 / 2) (weylProdRight q Θ) u u -
      quadTau (1 / 2) (weylProdLeft Θ q) u u = quadTau (1 / 2) R_cm u u := by
    rw [← quadTau_sub_symbol (1 / 2)
      (aestronglyMeasurable_weylProdRight hq_cd.continuous.aestronglyMeasurable Θ)
      (aestronglyMeasurable_weylProdLeft hq_cd.continuous.aestronglyMeasurable Θ) hCrq hClq u u]
  have hsum_sw : quadTau (1 / 2) (weylSandwich Θ e_c Θ) u u =
      quadTau (1 / 2) (fun z ↦ Θ z * Θ z * e_c z) u u + quadTau (1 / 2) R_sw u u := by
    rw [← quadTau_add_symbol (1 / 2) hΘ2e_meas hRsw_meas hΘ2e_poly hRsw_poly u u]
    congr 1; funext z; dsimp only [R_sw]; ring
  have hQ_split : quadTau (1 / 2) (fun z ↦ (Q_sym z : ℂ)) u u =
      quadTau (1 / 2) (fun z ↦ ((phaseSnd z 0 : ℂ) ^ 2) * e_c z) u u -
      quadTau (1 / 2) (fun z ↦ 2 * Θ z * h z) u u +
      quadTau (1 / 2) (fun z ↦ Θ z * Θ z * e_c z) u u := by
    have hdiff_meas : AEStronglyMeasurable
        (fun z ↦ ((phaseSnd z 0 : ℂ) ^ 2) * e_c z - 2 * Θ z * h z) volume :=
      hζ2e_meas.sub hΘh_meas
    rw [hQsym_eq, quadTau_add_symbol (1 / 2) hdiff_meas hΘ2e_meas
      (fun z ↦ by
        have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
        have h1 : (1 + ‖z‖) ^ 1 ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_right₀ h1z (by omega)
        calc ‖((phaseSnd z 0 : ℂ) ^ 2) * e_c z - 2 * Θ z * h z‖
            ≤ ‖((phaseSnd z 0 : ℂ) ^ 2) * e_c z‖ + ‖2 * Θ z * h z‖ := norm_sub_le _ _
          _ ≤ C_e * (1 + ‖z‖) ^ 2 + 2 * BΘ * C_e * (1 + ‖z‖) ^ 2 := by
              have hb := hΘh_poly z
              have hb2 : 2 * BΘ * C_e * (1 + ‖z‖) ^ 1 ≤ 2 * BΘ * C_e * (1 + ‖z‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
              linarith [hζ2e_poly z]
          _ = (C_e + 2 * BΘ * C_e) * (1 + ‖z‖) ^ 2 := by ring)
      hΘ2e_poly u u,
      quadTau_sub_symbol (1 / 2) hζ2e_meas hΘh_meas hζ2e_poly hΘh_poly u u]
  rw [hsum_sw, hQ_split]
  linear_combination -hsum_ac - c₀ * hdiff_cm

/-- `L²` lower bound for a localized elliptic quadratic-factor symbol
`Q_sym z = (phaseSnd z 0 - (Θ z).re)² * E z` when `ρ₀ ≥ R₂`, parameterized over an arbitrary
cutoff radius `R_cut > 0` and ellipticity constant `c_ell > 0`. Combines order-2 Anti-Wick
positivity of `E` on `w₁ = (D₀ - Θ^w) u` with `quadFactor_weyl_expansion` and
`quadFactor_weylRemainder_S00_bounds`. -/
theorem quadFactor_lowerBound (m : ℕ) {R_cut c_ell : ℝ}
    (hRcut : 0 < R_cut) (hcell : 0 < c_ell)
    (B_Θ M_E : ℕ → ℝ) (hBΘ0 : ∀ k, 0 ≤ B_Θ k) (hME0 : ∀ k, 0 ≤ M_E k) :
    ∃ (R₂ C_quad : ℝ), 1 ≤ R₂ ∧ 0 ≤ C_quad ∧
      ∀ (ρ₀ : ℝ) (hρ1 : 1 ≤ ρ₀), R₂ ≤ ρ₀ →
      ∀ (φ_Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ))
        (E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
        (∀ w, (φ_Θ w).im = 0) →
        (∀ w, R_cut < ‖w‖ → φ_Θ w = 0) →
        (∀ k w, ‖iteratedFDeriv ℝ k φ_Θ w‖ ≤ B_Θ k) →
        ContDiff ℝ ∞ E →
        (∀ z, c_ell * ρ₀ ^ 2 ≤ E z) →
        (∀ z, R_cut * ρ₀ ≤ ‖z‖ → E z = c_ell * ρ₀ ^ 2) →
        (∀ k z, ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ))) →
        ∀ u : 𝓢(CoordinateSpace (m + 1), ℂ),
          let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
            (ρ₀ : ℂ) • schwartzRescaleBump 0 (lt_of_lt_of_le zero_lt_one hρ1) φ_Θ
          let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
            fun z ↦ (phaseSnd z 0 - (Θ z).re) ^ 2 * E z;
          -(quadTau (1 / 2) (fun z ↦ (Q_sym z : ℂ)) u u).re ≤
            C_quad * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
  obtain ⟨C_aw2, hCaw20, hCaw2⟩ := exists_antiWick_order2_lowerBound (m + 1)
  obtain ⟨C_cv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 (m + 1)
  obtain ⟨B_rem, hBrem0, hBrem⟩ :=
    quadFactor_weylRemainder_S00_bounds m hRcut B_Θ M_E hBΘ0 hME0
  let B_E : ℝ := ∑ k ∈ Finset.range (2 * (m + 1) + 4), M_E k
  have hBE0 : 0 ≤ B_E := Finset.sum_nonneg fun k _ ↦ hME0 k
  let R₂ : ℝ := max 1 (1 + C_aw2 * B_E / c_ell)
  have hR₂1 : 1 ≤ R₂ := le_max_left _ _
  let C_quad : ℝ := 4 * C_cv * B_rem
  refine ⟨R₂, C_quad, hR₂1, by positivity,
    fun ρ₀ hρ1 hρ₂ φ_Θ E hφ_real hφ_supp hφ_bd hE_cd hE_lo hE_const hE_bd u ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one hρ1
  let e_c : CoordinateSpace ((m + 1) + (m + 1)) → ℂ := fun z ↦ (E z : ℂ)
  let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
    (ρ₀ : ℂ) • schwartzRescaleBump 0 hρ_pos φ_Θ
  let w₁ : 𝓢(CoordinateSpace (m + 1), ℂ) := PaperLib.schwartzCoordDiff 0 u - weylOp Θ u
  -- Step 1: Nonnegativity `0 ≤ (Q(e_c; w₁, w₁)).re` by order-2 Anti-Wick on `E - cE`.
  have hpos : 0 ≤ (quadTau (1 / 2) e_c w₁ w₁).re := by
    let cE : ℝ := c_ell * ρ₀ ^ 2
    let E_sh : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ E z - cE
    have hEsh_cd : ContDiff ℝ ∞ E_sh := hE_cd.sub contDiff_const
    have hEsh_nn : ∀ z, 0 ≤ E_sh z := fun z ↦ sub_nonneg.2 (hE_lo z)
    have hEsh_bd : ∀ k, 2 ≤ k → k ≤ 2 * (m + 1) + 3 → ∀ z,
        ‖iteratedFDeriv ℝ k E_sh z‖ ≤ B_E := fun k hk1 hk2 z ↦ by
      have hsub : iteratedFDeriv ℝ k E_sh z = iteratedFDeriv ℝ k E z := by
        change iteratedFDeriv ℝ k (E - fun _ ↦ cE) z = iteratedFDeriv ℝ k E z
        rw [iteratedFDeriv_sub_apply (hE_cd.of_le (by simp)).contDiffAt contDiffAt_const,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
      rw [hsub]
      have h1 := hE_bd k z
      have hpow : ρ₀ ^ (2 - (k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hρ1 (by omega)
      calc ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ)) := h1
        _ ≤ M_E k * 1 := mul_le_mul_of_nonneg_left hpow (hME0 k)
        _ = M_E k := mul_one _
        _ ≤ B_E := Finset.single_le_sum (fun i _ ↦ hME0 i) (Finset.mem_range.2 (by omega))
    have haw := hCaw2 E_sh (hEsh_cd.of_le (WithTop.coe_le_coe.2 le_top))
      hEsh_nn B_E hBE0 hEsh_bd w₁
    have hsplit : quadTau (1 / 2) e_c w₁ w₁ =
        quadTau (1 / 2) (fun z ↦ (E_sh z : ℂ)) w₁ w₁ +
          (cE : ℂ) * quadTau (1 / 2) (fun _ ↦ (1 : ℂ)) w₁ w₁ := by
      have hEsh_meas : AEStronglyMeasurable (fun z ↦ (E_sh z : ℂ)) volume :=
        (Complex.continuous_ofReal.comp hEsh_cd.continuous).aestronglyMeasurable
      have hcE_meas : AEStronglyMeasurable
          (fun _ : CoordinateSpace ((m + 1) + (m + 1)) ↦ (cE : ℂ) * 1) volume :=
        continuous_const.aestronglyMeasurable
      have hEsh_poly : ∀ z, ‖(E_sh z : ℂ)‖ ≤
          (M_E 0 * ρ₀ ^ 2 + cE) * (1 + ‖z‖) ^ 0 := fun z ↦ by
        rw [pow_zero, mul_one, Complex.norm_real]
        have h0 := hE_bd 0 z
        simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, zpow_two, ← sq] at h0
        have hcE0 : 0 ≤ cE := by positivity
        calc ‖E z - cE‖ ≤ ‖E z‖ + ‖cE‖ := norm_sub_le _ _
          _ ≤ M_E 0 * ρ₀ ^ 2 + cE := by rw [Real.norm_of_nonneg hcE0]; linarith
      have hcE_poly : ∀ z : CoordinateSpace ((m + 1) + (m + 1)),
          ‖(cE : ℂ) * 1‖ ≤ |cE| * (1 + ‖z‖) ^ 0 := fun _ ↦ by
        simp [Complex.norm_real]
      rw [← quadTau_const_mul_symbol (1 / 2) (cE : ℂ),
        ← quadTau_add_symbol (1 / 2) hEsh_meas hcE_meas hEsh_poly hcE_poly w₁ w₁]
      congr 1; funext z; dsimp only [e_c, E_sh]; push_cast; ring
    have hre : (quadTau (1 / 2) e_c w₁ w₁).re =
        (quadTau (1 / 2) (fun z ↦ (E_sh z : ℂ)) w₁ w₁).re +
          cE * ‖w₁.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
      rw [hsplit, Complex.add_re, quadTau_half_one_self, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR₂_le : C_aw2 * B_E ≤ cE := by
      have h1 : C_aw2 * B_E / c_ell ≤ ρ₀ := by
        have hmax : 1 + C_aw2 * B_E / c_ell ≤ R₂ := le_max_right _ _
        linarith
      have h2 : C_aw2 * B_E / c_ell ≤ ρ₀ ^ 2 := h1.trans (by nlinarith)
      have h3 := (div_le_iff₀ hcell).1 h2
      dsimp only [cE]; linarith
    have hnorm_sq_nn : 0 ≤ ‖w₁.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 :=
      sq_nonneg _
    nlinarith
  -- Step 2: Apply the exact 4-term Weyl expansion and `S⁰₀,₀` bounds to the 4 remainders.
  have hE0_bd : ∀ z, ‖E z‖ ≤ M_E 0 * ρ₀ ^ 2 := fun z ↦ by
    have h0 := hE_bd 0 z
    simpa [norm_iteratedFDeriv_zero] using h0
  have hE1_bd : ∀ z, ‖iteratedFDeriv ℝ 1 E z‖ ≤ M_E 1 * ρ₀ := fun z ↦ by
    have h1 := hE_bd 1 z
    simpa only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] using h1
  have hE2_bd : ∀ z, ‖iteratedFDeriv ℝ 2 E z‖ ≤ M_E 2 := fun z ↦ by
    have h2 := hE_bd 2 z
    simpa only [Nat.cast_ofNat, sub_self, zpow_zero, mul_one] using h2
  have hΘ_real : ∀ z, (Θ z).im = 0 := fun z ↦ by
    dsimp only [Θ]
    rw [smul_apply, schwartzRescaleBump_apply, smul_eq_mul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hφ_real, mul_zero, zero_mul, add_zero]
  have hexp := quadFactor_weyl_expansion Θ hΘ_real hE_cd hE0_bd hE1_bd hE2_bd u
  obtain ⟨hRe2, hRac, hRcm, hRsw⟩ :=
    hBrem ρ₀ (c_ell * ρ₀ ^ 2) hρ1 φ_Θ E hφ_supp hφ_bd hE_cd hE_const hE_bd
  have hS00 : ∀ f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ,
      ContDiff ℝ (2 * (m + 1) + 1 : ℕ) f →
      (∀ k ≤ 2 * (m + 1) + 1, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B_rem) →
      ‖quadTau (1 / 2) f u u‖ ≤
        C_cv * B_rem * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 := by
    intro f hf hfb
    have hcast :
        (2 * (m + 1) + 1 : WithTop ℕ∞) = ((2 * (m + 1) + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast; rfl
    have hq := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ f (hcast ▸ hf) B_rem hBrem0 hfb u u
    linarith [show C_cv * B_rem *
        ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ *
        ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ =
      C_cv * B_rem * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 by ring]
  have hq_e2 := hS00 _ hRe2.1 hRe2.2
  have hq_ac := hS00 _ hRac.1 hRac.2
  have hq_cm := hS00 _ hRcm.1 hRcm.2
  have hq_sw := hS00 _ hRsw.1 hRsw.2
  have hc0_le : ‖((4 * (π : ℂ) * Complex.I)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, show ‖(4 : ℂ)‖ = 4 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hre_exp := congrArg Complex.re hexp
  dsimp only at hre_exp hq_e2 hq_ac hq_cm hq_sw hpos
  simp only [Complex.add_re, Complex.sub_re] at hre_exp
  have hb1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hq_e2)
  have hb2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hq_ac)
  have hcm_norm :=
    (mul_le_mul hc0_le hq_cm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← norm_mul] at hcm_norm
  have hb3 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hcm_norm)
  have hb4 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hq_sw)
  dsimp only
  linarith

end QuadraticFactorLowerBound

end PaperLib.Analysis.Pseudodifferential

end

end
