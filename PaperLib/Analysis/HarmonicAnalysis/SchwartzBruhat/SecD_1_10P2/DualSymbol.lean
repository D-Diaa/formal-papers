/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.InvariantDiffOp
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Adjoin.Basic
import TauCeti.Topology.Algebra.PontryaginDual
import TauCeti.Topology.Circle.Degree

/-!
# Smooth Dual Symbols of Invariant Differential Operators

This module constructs the infinitesimal frequency pairing `charFrequency` for one-parameter
subgroups of the additive Pontryagin dual `DualAddGroup G`, proves its `ℝ`-linearity along
one-parameter subgroups of `G` via compact-open convergence, defines the smooth evaluation
characters `evalCharSmooth g` in `smoothSubalgebra (DualAddGroup G)`, and constructs the
`ℂ`-algebra homomorphism
`dualSymbolAlgHom : InvariantDiffOp (DualAddGroup G) →ₐ[ℂ] smoothSubalgebra G` (`D' ↦ p(D')`)
together with explicit product formulas on basis differential operators.

## Main declarations

* Pontryagin dual abbreviation and frequency pairing: `SchwartzBruhat.DualAddGroup`,
  `SchwartzBruhat.charFrequency`, `SchwartzBruhat.exp_charFrequency_mul`,
  `SchwartzBruhat.charFrequency_comp_lieAlgebra`.
* Evaluation characters and dual symbols: `SchwartzBruhat.evalCharSmooth`,
  `SchwartzBruhat.lieDerivEnd_evalCharSmooth_zero`, `SchwartzBruhat.dualSymbol`,
  `SchwartzBruhat.invariantDiffOp_evalCharSmooth_eq_dualSymbol_mul`,
  `SchwartzBruhat.groupSmooth_dualSymbol_lieDerivOp`, `SchwartzBruhat.dualSymbol_mul`,
  `SchwartzBruhat.dualSymbolAlgHom`, `SchwartzBruhat.dualSymbol_lieDerivOp`,
  `SchwartzBruhat.dualSymbol_basisDiffOp`.
* Concrete non-vacuity witness: `SchwartzBruhat.nonvacuity_modelGroup_invariantDiffOp`.

## Source correspondence

* Smooth dual symbol homomorphism $D' \mapsto p(D') \in C^\infty(G)$ for translation-invariant
  differential operators $D' \in \mathrm{Diff}(\widehat{G})$ on the Pontryagin dual of an additive
  topological abelian group $G$.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ContDiff

namespace SchwartzBruhat

/-! ### 1. Smooth dual symbols `dualSymbolAlgHom` (`p(D') ∈ C^\infty(G)`) -/

/-- Abbreviation for the additive Pontryagin dual `Additive (PontryaginDual (Multiplicative G))`. -/
abbrev DualAddGroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] :=
  Additive (PontryaginDual (Multiplicative G))

section DualSymbol

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Infinitesimal real frequency pairing `charFrequency X' : G →+ ℝ` for a one-parameter subgroup
`X'` of the Pontryagin dual `DualAddGroup G`, uniquely characterized by
`(Additive.toMul (X' t)) (Multiplicative.ofAdd g) = Circle.exp (charFrequency X' g * t)`. -/
noncomputable def charFrequency (X' : ElemLieAlgebra (DualAddGroup G)) : G →+ ℝ where
  toFun g :=
    (existsUnique_freq_of_real_circle_hom
      ⟨{ toFun := fun t ↦ (Additive.toMul (X' (Multiplicative.toAdd t))) (Multiplicative.ofAdd g)
         map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
         map_mul' := fun s t ↦ by
           change (Additive.toMul (X' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
           rw [map_add]; rfl },
       (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd g)).comp
         ((map_continuous X').comp continuous_toAdd)⟩).choose
  map_zero' := by
    let φ0 : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun t ↦ (Additive.toMul (X' (Multiplicative.toAdd t))) (Multiplicative.ofAdd 0)
         map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
         map_mul' := fun s t ↦ by
           change (Additive.toMul (X' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
           rw [map_add]; rfl },
       (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd 0)).comp
         ((map_continuous X').comp continuous_toAdd)⟩
    refine (existsUnique_freq_of_real_circle_hom φ0).unique
      (existsUnique_freq_of_real_circle_hom φ0).choose_spec.1 (fun t ↦ ?_)
    rw [zero_mul, Circle.exp_zero]; exact map_one (Additive.toMul (X' t))
  map_add' g₁ g₂ := by
    let ray (g : G) : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun t ↦ (Additive.toMul (X' (Multiplicative.toAdd t))) (Multiplicative.ofAdd g)
         map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
         map_mul' := fun s t ↦ by
           change (Additive.toMul (X' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
           rw [map_add]; rfl },
       (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd g)).comp
         ((map_continuous X').comp continuous_toAdd)⟩
    have h₁ := (existsUnique_freq_of_real_circle_hom (ray g₁)).choose_spec.1
    have h₂ := (existsUnique_freq_of_real_circle_hom (ray g₂)).choose_spec.1
    refine (existsUnique_freq_of_real_circle_hom (ray (g₁ + g₂))).unique
      (existsUnique_freq_of_real_circle_hom (ray (g₁ + g₂))).choose_spec.1 (fun t ↦ ?_)
    change (Additive.toMul (X' t)) (Multiplicative.ofAdd (g₁ + g₂)) = _
    rw [ofAdd_add, map_mul]
    exact (congrArg₂ (· * ·) (h₁ t) (h₂ t)).trans
      ((Circle.exp_add _ _).symm.trans (congrArg Circle.exp (add_mul _ _ t).symm))

/-- Characterizing exponential identity for `charFrequency`. -/
theorem exp_charFrequency_mul (X' : ElemLieAlgebra (DualAddGroup G)) (g : G) (t : ℝ) :
    (Additive.toMul (X' t)) (Multiplicative.ofAdd g) = Circle.exp (charFrequency X' g * t) := by
  let ray : Multiplicative ℝ →ₜ* Circle :=
    ⟨{ toFun := fun s ↦ (Additive.toMul (X' (Multiplicative.toAdd s))) (Multiplicative.ofAdd g)
       map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
       map_mul' := fun s₁ s₂ ↦ by
         change (Additive.toMul (X' (Multiplicative.toAdd s₁ + Multiplicative.toAdd s₂))) _ = _
         rw [map_add]; rfl },
     (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd g)).comp
       ((map_continuous X').comp continuous_toAdd)⟩
  exact (existsUnique_freq_of_real_circle_hom ray).choose_spec.1 t

/-- Along any one-parameter subgroup `X : ElemLieAlgebra G`, `s ↦ charFrequency X' (X s)` is
`ℝ`-linear (`s * charFrequency X' (X 1)`), proved via compact-open convergence of `X' t` on the
compact arc `X '' [-1, 1]`. -/
theorem charFrequency_comp_lieAlgebra (X' : ElemLieAlgebra (DualAddGroup G))
    (X : ElemLieAlgebra G) (s : ℝ) :
    charFrequency X' (X s) = s * charFrequency X' (X 1) := by
  let K : Set (Multiplicative G) :=
    (fun r : ℝ ↦ Multiplicative.ofAdd (X r)) '' Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_ofAdd.comp (map_continuous X))
  let U : Set (PontryaginDual (Multiplicative G)) :=
    {ψ | Set.MapsTo ψ K (Circle.centeredArc (Real.pi / 2))}
  have hUopen : IsOpen U :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK (Circle.isOpen_centeredArc _))
  have h0U : Additive.toMul (X' 0) ∈ U := by
    rw [map_zero]
    intro x _
    change (1 : PontryaginDual (Multiplicative G)) x ∈ Circle.centeredArc (Real.pi / 2)
    rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hcontX' : Continuous (fun t : ℝ ↦ Additive.toMul (X' t)) := map_continuous X'
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (hcontX'.continuousAt.preimage_mem_nhds
    (hUopen.mem_nhds h0U))
  let t₀ : ℝ := δ / 2
  have ht₀pos : 0 < t₀ := half_pos hδpos
  have ht₀_arc : ∀ r ∈ Set.Icc (-1 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) t₀,
      |Complex.arg (Circle.exp (charFrequency X' (X r) * τ))| < Real.pi / 2 := by
    intro r hr τ hτ
    have hball : τ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt (half_lt_self hδpos)
    have hmem : (Additive.toMul (X' τ)) (Multiplicative.ofAdd (X r)) ∈
        Circle.centeredArc (Real.pi / 2) := hδsub hball ⟨r, hr, rfl⟩
    rw [exp_charFrequency_mul] at hmem
    exact (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp hmem
  have hbound : ∀ r ∈ Set.Icc (-1 : ℝ) 1, |charFrequency X' (X r) * t₀| < Real.pi / 2 := by
    intro r hr
    by_contra hge
    push Not at hge
    let w : ℝ := charFrequency X' (X r)
    have hw_ne : w ≠ 0 := by intro hw0; simp [w, hw0] at hge; linarith [Real.pi_pos]
    let τ : ℝ := (Real.pi / 2) / |w|
    have hτle : τ ≤ t₀ := by
      rw [abs_mul, abs_of_pos ht₀pos] at hge
      exact (div_le_iff₀ (abs_pos.mpr hw_ne)).mpr (by simpa [mul_comm] using hge)
    have hbad := ht₀_arc r hr τ ⟨by positivity, hτle⟩
    have hval : |w * τ| = Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ)]
      exact mul_div_cancel₀ (Real.pi / 2) (abs_ne_zero.mpr hw_ne)
    have hexp_arg : |Complex.arg (Circle.exp (w * τ))| = Real.pi / 2 := by
      rw [Circle.arg_exp (by linarith [neg_abs_le (w * τ), Real.pi_pos])
        (by linarith [le_abs_self (w * τ), Real.pi_pos]), hval]
    exact lt_irrefl _ (hexp_arg ▸ hbad)
  let φhom : ℝ →+ ℝ := (charFrequency X').comp X.toContinuousAddMonoidHom.toAddMonoidHom
  have hcont0 : ContinuousAt φhom 0 := by
    have hloc : (fun r : ℝ ↦ Complex.arg
        (((Additive.toMul (X' t₀)) (Multiplicative.ofAdd (X r)) : Circle) : ℂ) / t₀) =ᶠ[𝓝 0]
        φhom := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with r hr
      have hb := hbound r hr
      rw [exp_charFrequency_mul, Circle.arg_exp
        (by linarith [neg_abs_le (charFrequency X' (X r) * t₀), Real.pi_pos])
        (by linarith [le_abs_self (charFrequency X' (X r) * t₀), Real.pi_pos]),
        mul_div_cancel_right₀ _ ht₀pos.ne']
      rfl
    refine ContinuousAt.congr ?_ hloc
    let zfun : ℝ → ℂ :=
      fun r ↦ (((Additive.toMul (X' t₀)) (Multiplicative.ofAdd (X r)) : Circle) : ℂ)
    have hzcont : Continuous zfun :=
      continuous_subtype_val.comp
        ((Additive.toMul (X' t₀)).continuous.comp (continuous_ofAdd.comp (map_continuous X)))
    have hz0 : zfun 0 ∈ Complex.slitPlane := by simp [zfun, map_zero, Complex.one_mem_slitPlane]
    exact ((Complex.continuousAt_arg hz0).comp hzcont.continuousAt).div_const t₀
  have hcont : Continuous φhom := continuous_of_continuousAt_zero φhom hcont0
  simpa [φhom, smul_eq_mul] using map_real_smul φhom hcont s 1

/-- Smooth evaluation character `χ ↦ χ(g)` on `DualAddGroup G` attached to `g : G`. -/
noncomputable def evalCharSmooth (g : G) : smoothSubalgebra (DualAddGroup G) where
  val χ := (((Additive.toMul χ) (Multiplicative.ofAdd g) : Circle) : ℂ)
  property χ₀ k X' := by
    let w : Fin k → ℝ := fun i ↦ charFrequency (X' i) g
    let L : (Fin k → ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin k, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (w i)
    let Lc : (Fin k → ℝ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp L
    have hexp_sm : ContDiff ℝ (∞ : ℕ∞ω) Complex.exp :=
      (Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
    have hsm : ContDiff ℝ (∞ : ℕ∞ω)
        (fun u : Fin k → ℝ ↦ (((Additive.toMul χ₀) (Multiplicative.ofAdd g) : Circle) : ℂ) *
          Complex.exp (Lc u)) :=
      contDiff_const.mul (hexp_sm.comp Lc.contDiff)
    have heq : (fun u : Fin k → ℝ ↦
          (((Additive.toMul (χ₀ + ∑ i : Fin k, X' i (u i)))
            (Multiplicative.ofAdd g) : Circle) : ℂ)) =
        fun u : Fin k → ℝ ↦ (((Additive.toMul χ₀) (Multiplicative.ofAdd g) : Circle) : ℂ) *
          Complex.exp (Lc u) := by
      funext u
      rw [toMul_add, PontryaginDual.mul_apply, Circle.coe_mul]
      congr 1
      have hprod : ∀ (s : Finset (Fin k)),
          (((Additive.toMul (∑ i ∈ s, X' i (u i))) (Multiplicative.ofAdd g) : Circle) : ℂ) =
            Complex.exp (((∑ i ∈ s, u i * w i : ℝ) : ℂ) * Complex.I) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, toMul_add, PontryaginDual.mul_apply, Circle.coe_mul,
            exp_charFrequency_mul, Circle.coe_exp, ih, ← Complex.exp_add, Finset.sum_insert hi]
          congr 1; push_cast; simp only [w]; ring
      rw [hprod Finset.univ]
      congr 1
      have hL : L u = ∑ i : Fin k, u i * w i := by simp [L, sum_apply, smul_eq_mul]
      simp only [Lc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, hL, Complex.real_smul]
    rwa [heq]

@[simp, grind =]
theorem evalCharSmooth_apply (g : G) (χ : DualAddGroup G) :
    (evalCharSmooth g : DualAddGroup G → ℂ) χ =
      (((Additive.toMul χ) (Multiplicative.ofAdd g) : Circle) : ℂ) := rfl

@[simp]
theorem evalCharSmooth_apply_zero (g : G) :
    (evalCharSmooth g : DualAddGroup G → ℂ) 0 = 1 := rfl

/-- Derivative of `evalCharSmooth g` along `X' : ElemLieAlgebra (DualAddGroup G)` at `0`. -/
theorem lieDerivEnd_evalCharSmooth_zero (X' : ElemLieAlgebra (DualAddGroup G)) (g : G) :
    (lieDerivEnd X' (evalCharSmooth g) : DualAddGroup G → ℂ) 0 =
      Complex.I * (charFrequency X' g : ℂ) := by
  change deriv (fun t : ℝ ↦ (evalCharSmooth g : DualAddGroup G → ℂ) (0 + X' t)) 0 = _
  have hfun : (fun t : ℝ ↦ (evalCharSmooth g : DualAddGroup G → ℂ) (0 + X' t)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((charFrequency X' g : ℂ) * Complex.I)) := by
    funext t
    rw [zero_add, evalCharSmooth_apply, exp_charFrequency_mul, Circle.coe_exp]
    congr 1; push_cast; ring
  rw [hfun]
  have hinner : HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) * ((charFrequency X' g : ℂ) * Complex.I))
      ((1 : ℂ) * ((charFrequency X' g : ℂ) * Complex.I)) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((charFrequency X' g : ℂ) * Complex.I)
  have hexp := (Complex.hasDerivAt_exp
    (((0 : ℝ) : ℂ) * ((charFrequency X' g : ℂ) * Complex.I))).comp 0 hinner
  change deriv (Complex.exp ∘ fun t : ℝ ↦ (t : ℂ) * ((charFrequency X' g : ℂ) * Complex.I)) 0 = _
  rw [hexp.deriv]
  simp [mul_comm]

/-- The dual symbol `p(D') : G → ℂ` of an invariant differential operator `D'` on
`DualAddGroup G`, defined by evaluating `D' (evalCharSmooth g)` at the trivial character `0`. -/
noncomputable def dualSymbol (D' : InvariantDiffOp (DualAddGroup G)) (g : G) : ℂ :=
  (D'.1 (evalCharSmooth g) : DualAddGroup G → ℂ) 0

/-- Definitional unfolding of `dualSymbol`. -/
theorem dualSymbol_def (D' : InvariantDiffOp (DualAddGroup G)) (g : G) :
    dualSymbol D' g = (D'.1 (evalCharSmooth g) : DualAddGroup G → ℂ) 0 := rfl

/-- Every evaluation character `evalCharSmooth g` is an eigenfunction of every invariant
differential operator `D'` on `DualAddGroup G` with eigenvalue `dualSymbol D' g`. -/
theorem invariantDiffOp_evalCharSmooth_eq_dualSymbol_mul
    (D' : InvariantDiffOp (DualAddGroup G)) (g : G) (χ : DualAddGroup G) :
    (D'.1 (evalCharSmooth g) : DualAddGroup G → ℂ) χ =
      dualSymbol D' g * (evalCharSmooth g : DualAddGroup G → ℂ) χ := by
  have htrans : translateSmooth χ (evalCharSmooth g) =
      (evalCharSmooth g : DualAddGroup G → ℂ) χ • evalCharSmooth g := by
    ext ψ
    change (((Additive.toMul (χ + ψ)) (Multiplicative.ofAdd g) : Circle) : ℂ) = _
    rw [toMul_add, PontryaginDual.mul_apply, Circle.coe_mul]; rfl
  have hcomm := congrArg (fun h : smoothSubalgebra (DualAddGroup G) ↦ (h : DualAddGroup G → ℂ) 0)
    (translateSmooth_invariantDiffOp χ D' (evalCharSmooth g))
  rw [translateSmooth_apply, add_zero, htrans, map_smul, Subalgebra.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm] at hcomm
  exact hcomm

/-- For every generator `X' : ElemLieAlgebra (DualAddGroup G)`, the dual symbol
`dualSymbol (lieDerivOp X')` lies in `smoothSubalgebra G`. -/
theorem groupSmooth_dualSymbol_lieDerivOp (X' : ElemLieAlgebra (DualAddGroup G)) :
    GroupSmooth (dualSymbol (lieDerivOp X')) := by
  intro g₀ k X
  let L : (Fin k → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin k, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (charFrequency X' (X i 1))
  have hsm : ContDiff ℝ (∞ : ℕ∞ω)
      (fun u : Fin k → ℝ ↦ Complex.I * ((charFrequency X' g₀ + L u : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.add L.contDiff))
  have heq : (fun u : Fin k → ℝ ↦ dualSymbol (lieDerivOp X') (g₀ + ∑ i : Fin k, X i (u i))) =
      fun u : Fin k → ℝ ↦ Complex.I * ((charFrequency X' g₀ + L u : ℝ) : ℂ) := by
    funext u
    rw [dualSymbol_def, coe_lieDerivOp, lieDerivEnd_evalCharSmooth_zero, map_add, map_sum]
    congr 3
    have hL : L u = ∑ i : Fin k, u i * charFrequency X' (X i 1) := by
      simp [L, sum_apply, smul_eq_mul]
    rw [hL]
    exact Finset.sum_congr rfl fun i _ ↦ charFrequency_comp_lieAlgebra X' (X i) (u i)
  rwa [heq]

/-- Multiplicativity of `dualSymbol` under composition of invariant differential operators. -/
theorem dualSymbol_mul (D₁' D₂' : InvariantDiffOp (DualAddGroup G)) :
    dualSymbol (D₁' * D₂') = dualSymbol D₁' * dualSymbol D₂' := by
  funext g
  have heig : D₂'.1 (evalCharSmooth g) = dualSymbol D₂' g • evalCharSmooth g := by
    ext χ; exact invariantDiffOp_evalCharSmooth_eq_dualSymbol_mul D₂' g χ
  change (D₁'.1 (D₂'.1 (evalCharSmooth g)) : DualAddGroup G → ℂ) 0 =
    dualSymbol D₁' g * dualSymbol D₂' g
  rw [heig, map_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- Smooth dual symbol `D' ↦ p(D')` as a `ℂ`-algebra homomorphism
`InvariantDiffOp (DualAddGroup G) →ₐ[ℂ] smoothSubalgebra G`. -/
noncomputable def dualSymbolAlgHom :
    InvariantDiffOp (DualAddGroup G) →ₐ[ℂ] smoothSubalgebra G where
  toFun D' :=
    ⟨dualSymbol D',
      Algebra.adjoin_induction
        (R := ℂ) (A := Module.End ℂ (smoothSubalgebra (DualAddGroup G)))
        (s := Set.range (lieDerivEnd (G := DualAddGroup G)))
        (p := fun E hE ↦ GroupSmooth (dualSymbol (G := G) ⟨E, hE⟩))
        (by rintro _ ⟨X', rfl⟩; exact groupSmooth_dualSymbol_lieDerivOp X')
        (fun c ↦ by
          have hconst : dualSymbol (G := G)
              ⟨algebraMap ℂ (Module.End ℂ (smoothSubalgebra (DualAddGroup G))) c,
                (InvariantDiffOp (DualAddGroup G)).algebraMap_mem c⟩ = fun _ : G ↦ c := by
            funext g; simp [dualSymbol, Algebra.algebraMap_eq_smul_one]
          rw [hconst]; exact groupSmooth_const c)
        (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.add ih₂)
        (fun E₁ E₂ h₁ h₂ ih₁ ih₂ ↦ (dualSymbol_mul ⟨E₁, h₁⟩ ⟨E₂, h₂⟩).symm ▸ ih₁.mul ih₂)
        D'.2⟩
  map_one' := by ext g; simp [dualSymbol]
  map_mul' D₁' D₂' := Subtype.ext (dualSymbol_mul D₁' D₂')
  map_zero' := by ext g; simp [dualSymbol]
  map_add' _ _ := by ext; rfl
  commutes' c := by ext g; simp [dualSymbol, Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem dualSymbolAlgHom_apply (D' : InvariantDiffOp (DualAddGroup G)) (g : G) :
    (dualSymbolAlgHom D' : G → ℂ) g = dualSymbol D' g := rfl

@[simp, grind =]
theorem dualSymbol_lieDerivOp (X' : ElemLieAlgebra (DualAddGroup G)) (g : G) :
    dualSymbol (lieDerivOp X') g = Complex.I * (charFrequency X' g : ℂ) :=
  lieDerivEnd_evalCharSmooth_zero X' g

@[simp, grind =]
theorem dualSymbol_basisDiffOp {ι : Type*} [Fintype ι]
    (X' : ι → ElemLieAlgebra (DualAddGroup G)) (β : ι → ℕ) (g : G) :
    dualSymbol (basisDiffOp X' β) g =
      ∏ i : ι, (Complex.I * (charFrequency (X' i) g : ℂ)) ^ β i := by
  classical
  change (dualSymbolAlgHom (basisDiffOp X' β) : G → ℂ) g = _
  rw [basisDiffOp_def, map_prod]
  have hprod : ∀ (s : Finset ι) (F : ι → smoothSubalgebra G),
      ((∏ i ∈ s, F i : smoothSubalgebra G) : G → ℂ) g = ∏ i ∈ s, (F i : G → ℂ) g := by
    intro s F
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Subalgebra.coe_mul, Pi.mul_apply, ih, Finset.prod_insert hi]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, Subalgebra.coe_pow, Pi.pow_apply, dualSymbolAlgHom_apply, dualSymbol_lieDerivOp]

end DualSymbol

/-! ### 2. Concrete non-vacuity witness on `ModelGroup 1 1 1 Unit` -/

section NonVacuity

/-- Concrete non-vacuity witness on `ModelGroup 1 1 1 Unit`: its Lie algebra has dimension `2`, and
its invariant differential operators act non-trivially on `smoothSubalgebra`. -/
theorem nonvacuity_modelGroup_invariantDiffOp :
    Module.finrank ℝ (ElemLieAlgebra (ModelGroup 1 1 1 Unit)) = 2 ∧
      ∃ (D : InvariantDiffOp (ModelGroup 1 1 1 Unit))
        (f : smoothSubalgebra (ModelGroup 1 1 1 Unit)),
        D.1 f ≠ 0 := by
  refine ⟨finrank_modelLieAlgebra 1 1 1 Unit, ?_⟩
  let f₀ : ModelGroup 1 1 1 Unit → ℂ := fun p ↦ (p.1 0 : ℂ)
  have hf₀ : GroupSmooth f₀ := groupSmooth_iff_elemSmooth.mpr fun _ _ ↦ by
    let proj0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    exact proj0.contDiff
  let f : smoothSubalgebra (ModelGroup 1 1 1 Unit) := ⟨f₀, hf₀⟩
  refine ⟨lieDerivOp (modelLieBasis 1 1 1 Unit (Sum.inl 0)), f, fun hzero ↦ ?_⟩
  have hval := congrArg (fun h : smoothSubalgebra (ModelGroup 1 1 1 Unit) ↦
    (h : ModelGroup 1 1 1 Unit → ℂ) 0) hzero
  have hderiv : (lieDerivEnd (modelLieBasis 1 1 1 Unit (Sum.inl 0)) f :
      ModelGroup 1 1 1 Unit → ℂ) 0 = 1 := by
    have hfun : (fun t : ℝ ↦ (f : ModelGroup 1 1 1 Unit → ℂ)
        (0 + modelLieBasis 1 1 1 Unit (Sum.inl 0) t)) = fun t : ℝ ↦ (t : ℂ) := by
      funext t
      simp [f, f₀]
    change deriv (fun t : ℝ ↦ (f : ModelGroup 1 1 1 Unit → ℂ)
      (0 + modelLieBasis 1 1 1 Unit (Sum.inl 0) t)) 0 = 1
    rw [hfun]
    exact (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).deriv
  exact one_ne_zero (hderiv.symm.trans hval)

end NonVacuity

end SchwartzBruhat
