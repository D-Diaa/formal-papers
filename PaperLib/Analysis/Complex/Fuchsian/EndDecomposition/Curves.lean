/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.LevelSet
public import Mathlib.Algebra.Group.Torsion
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Analysis.Complex.Fuchsian.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Orbit Decomposition, Flow Boxes, and Cyclic Stabilizers on Regular Level Sets

Building on the smooth `Γ`-invariant function `F : ℂ → ℝ`, regular value `c ∈ (0, 1)`, and global
`Γ`-equivariant tangent flow `flow : {z : ℍ // F z = c} → ℝ → ℍ` constructed in
`PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.LevelSet`, this module establishes the
local and global orbit structure of the regular level set `L := {z : ℍ | F z = c}` for a discrete,
torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`:

1. **Torsion-free discrete Fuchsian group helpers**: `Γ` acts freely on `ℍ`, and every nontrivial
   element of `Γ` is either parabolic (conjugate, up to inversion, to a positive real translation)
   or hyperbolic (conjugate to a positive dilation).
2. **Two-sided flow-box charts**: around every `p ∈ L`, the map
   `(t, s) ↦ (flow p t : ℂ) + s • (-I * levelFlowField F p)` is a local homeomorphism onto an open
   neighborhood `V ⊆ ℍ` of `p` such that `V ∩ L = flow p '' (-δ, δ)`, while `V ∩ {c < F}` and
   `V ∩ {F < c}` are the two connected open normal half-boxes `s > 0` and `s < 0`.
3. **Closedness and finite `Γ`-orbits of flow lines**: every flow orbit `Set.range (flow p)` is
   closed in `ℍ` and open in `L`, distinct flow orbits are disjoint, and `L` is covered by
   finitely many `Γ`-orbits of flow curves.
4. **Minimal positive return time and cyclic stabilizer**: every flow curve `flow p` admits a
   minimal positive return time `T > 0` and unique `g ∈ Γ` with `flow p T = g • p`, satisfying
   `flow p t₁ = h • flow p t₂ ↔ ∃ n : ℤ, t₁ - t₂ = n * T ∧ h = g ^ n` and
   `{h : Γ | h • range (flow p) = range (flow p)} = Subgroup.zpowers g`.

## Main declarations

* `Fuchsian.eq_one_of_smul_eq_self` — discrete torsion-free Fuchsian groups act freely on `ℍ`.
* `Fuchsian.isParabolic_or_exists_conj_dilation` — every nontrivial element of a discrete
  torsion-free Fuchsian group is either parabolic or conjugate to a positive dilation.
* `Fuchsian.exists_conj_upperRightHom_pos_of_isParabolic` — every parabolic element of `Γ`, up to
  inversion, is conjugate in `PSL(2, ℝ)` to a positive real translation `upperRightHom w` (`w > 0`).
* `Fuchsian.fderiv_apply_neg_I_mul_levelFlowField_pos` — the Euclidean normal vector
  `-I * levelFlowField F w` points strictly in the ascending direction of `F`.
* `Fuchsian.exists_levelSet_flowBox` — two-sided local flow-box homeomorphism around any regular
  point `p ∈ {z : ℍ | F z = c}`.
* `Fuchsian.isClosed_range_levelFlow` and `Fuchsian.range_levelFlow_eq_or_disjoint` — closedness
  and pairwise disjointness of flow orbits.
* `Fuchsian.exists_finset_levelFlow_orbits` — finiteness of `Γ`-orbits of flow curves in
  `{z : ℍ | F z = c}`.
* `Fuchsian.exists_minimal_returnTime` — minimal positive return time `T > 0`, deck element
  `g ∈ Γ`, full `Γ`-periodicity equivalence, injectivity on `[0, T)` modulo `Γ`, and cyclic
  setwise stabilizer `Subgroup.zpowers g`.

## Source correspondence

* Local flow-box charts, finite orbit decomposition, minimal return periods, and cyclic
  stabilizers of regular level curves: supports the geometric end decomposition of finitely
  generated torsion-free Fuchsian groups in
  `PaperLib.Analysis.Complex.Fuchsian.EndDecomposition`.
-/

public section

noncomputable section

open Complex Filter Matrix.ProjectiveSpecialLinearGroup Metric MulAction Set Topology UpperHalfPlane
open scoped ContDiff MatrixGroups NNReal Pointwise

namespace Fuchsian

/-! ### 1. Free Action and Element Classification for Torsion-Free Fuchsian Groups -/

/-- A discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` acts freely on `ℍ`. -/
theorem eq_one_of_smul_eq_self {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsMulTorsionFree Γ] {g : Γ} {z : ℍ} (hz : g • z = z) : g = 1 := by
  have hmem : g ∈ stabilizer Γ z := mem_stabilizer_iff.mpr hz
  have hfin : IsOfFinOrder (⟨g, hmem⟩ : stabilizer Γ z) := isOfFinOrder_of_finite _
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  have hpow' : g ^ n = 1 := congrArg Subtype.val hpow
  exact (pow_eq_one_iff_left hn.ne').mp hpow'

/-- Every nontrivial element of a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` is either
parabolic or hyperbolic (conjugate in `PSL(2, ℝ)` to a positive dilation `dilation ℓ`, `ℓ > 0`). -/
theorem isParabolic_or_exists_conj_dilation {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsMulTorsionFree Γ] {g : Γ} (hg : g ≠ 1) :
    IsParabolic (g : PSL(2, ℝ)) ∨
      ∃ (s : PSL(2, ℝ)) (ℓ : ℝ), 0 < ℓ ∧
        s * (g : PSL(2, ℝ)) * s⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exfalso
    have hell : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).mpr hlt
    have hfix : g • UpperHalfPlane.fixedPt _ hell = UpperHalfPlane.fixedPt _ hell := by
      rw [Subgroup.smul_def, ← hA, UpperHalfPlane.pslMk_smul]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).mpr rfl
    exact hg (eq_one_of_smul_eq_self hfix)
  · left
    have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      rw [← sq_abs, heq]; norm_num
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four htr with h1 | hpar
    · exfalso
      exact hg (Subtype.ext (hA.symm.trans h1))
    · rwa [hA] at hpar
  · right
    obtain ⟨s₀, ℓ, hℓ_ne, hconj⟩ :=
      TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace hgt
    have hconj' : s₀⁻¹ * (g : PSL(2, ℝ)) * s₀ =
        (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) := by
      rw [← hA, hconj]; group
    rcases lt_or_gt_of_ne hℓ_ne with hneg | hpos
    · refine ⟨TauCeti.pslS * s₀⁻¹, -ℓ, neg_pos.mpr hneg, ?_⟩
      calc (TauCeti.pslS * s₀⁻¹) * (g : PSL(2, ℝ)) * (TauCeti.pslS * s₀⁻¹)⁻¹
          = TauCeti.pslS * (s₀⁻¹ * (g : PSL(2, ℝ)) * s₀) * TauCeti.pslS := by
            rw [mul_inv_rev, inv_inv, TauCeti.pslS_inv]; group
        _ = TauCeti.pslS * (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) *
              TauCeti.pslS := by rw [hconj']
        _ = (Matrix.SpecialLinearGroup.dilation (-ℓ) : PSL(2, ℝ)) :=
              TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS ℓ
    · exact ⟨s₀⁻¹, ℓ, hpos, by simpa using hconj'⟩

/-- Every parabolic element `g ∈ Γ` (up to replacing `g` with `g⁻¹`, preserving `zpowers g`) is
conjugate in `PSL(2, ℝ)` to a positive real translation `upperRightHom w` with `0 < w`. -/
theorem exists_conj_upperRightHom_pos_of_isParabolic {Γ : Subgroup PSL(2, ℝ)} {g : Γ}
    (hg : IsParabolic (g : PSL(2, ℝ))) :
    ∃ (g₀ : Γ) (s : PSL(2, ℝ)) (w : ℝ),
      (g₀ = g ∨ g₀ = g⁻¹) ∧ 0 < w ∧
      s * (g₀ : PSL(2, ℝ)) * s⁻¹ = upperRightHom w := by
  obtain ⟨σ, x, hx, hgx⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hg
  have hconj : σ⁻¹ * (g : PSL(2, ℝ)) * σ = upperRightHom x := by
    rw [hgx]; group
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ⟨g⁻¹, σ⁻¹, -x, Or.inr rfl, neg_pos.mpr hneg, ?_⟩
    have hinv : σ⁻¹ * ((g⁻¹ : Γ) : PSL(2, ℝ)) * σ = (σ⁻¹ * (g : PSL(2, ℝ)) * σ)⁻¹ := by
      rw [Subgroup.coe_inv]; group
    rw [inv_inv, hinv, hconj]
    exact (AddChar.map_neg_eq_inv upperRightHom x).symm
  · exact ⟨g, σ⁻¹, x, Or.inl rfl, hpos, by simpa using hconj⟩

/-! ### 2. Normal Derivative and Two-Sided Local Flow-Box Chart -/

/-- At any regular point `w` with `0 < w.im`, the Euclidean normal vector
`-I * levelFlowField F w` has strictly positive directional derivative along `F`, equal to
`w.im * ‖rawRotGrad F w‖`. -/
theorem fderiv_apply_neg_I_mul_levelFlowField_eq {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hreg : fderiv ℝ F w ≠ 0) :
    fderiv ℝ F w (-Complex.I * levelFlowField F w) = w.im * ‖rawRotGrad F w‖ := by
  have hraw_ne : rawRotGrad F w ≠ 0 := (rawRotGrad_ne_zero_iff F w).mpr hreg
  have hnorm_ne : ‖rawRotGrad F w‖ ≠ 0 := norm_ne_zero_iff.mpr hraw_ne
  have hrot : -Complex.I * rawRotGrad F w =
      ((fderiv ℝ F w 1 : ℝ) : ℂ) + ((fderiv ℝ F w Complex.I : ℝ) : ℂ) * Complex.I := by
    rw [rawRotGrad_def]
    apply Complex.ext <;> simp
  have hfd_rot : fderiv ℝ F w (-Complex.I * rawRotGrad F w) = ‖rawRotGrad F w‖ ^ 2 := by
    rw [hrot, apply_eq_re_mul_add_im_mul, norm_sq_rawRotGrad]
    simp; ring
  have hvec : -Complex.I * levelFlowField F w =
      (w.im / ‖rawRotGrad F w‖) • (-Complex.I * rawRotGrad F w) := by
    rw [levelFlowField_def, Complex.real_smul]; ring
  rw [hvec, map_smul, smul_eq_mul, hfd_rot]
  field_simp [hnorm_ne]

/-- At any regular point `w` with `0 < w.im`, `0 < fderiv ℝ F w (-I * levelFlowField F w)`. -/
theorem fderiv_apply_neg_I_mul_levelFlowField_pos {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hreg : fderiv ℝ F w ≠ 0) :
    0 < fderiv ℝ F w (-Complex.I * levelFlowField F w) := by
  rw [fderiv_apply_neg_I_mul_levelFlowField_eq hw hreg]
  exact mul_pos hw (norm_pos_iff.mpr ((rawRotGrad_ne_zero_iff F w).mpr hreg))

/-- Continuity of `levelFlowField F` at any regular point in `{z : ℂ | 0 < z.im}`. -/
private lemma continuousAt_levelFlowField {F : ℂ → ℝ} {w : ℂ} (hw : 0 < w.im)
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) (hreg : fderiv ℝ F w ≠ 0) :
    ContinuousAt (levelFlowField F) w := by
  have hU : {z : ℂ | 0 < z.im} ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw
  have hfd_cont : ContinuousAt (fderiv ℝ F) w :=
    ((hF.contDiffAt hU).fderiv_right (m := 1) (by simp)).continuousAt
  have h1 : ContinuousAt (fun ζ : ℂ ↦ fderiv ℝ F ζ 1) w := hfd_cont.clm_apply continuousAt_const
  have hI : ContinuousAt (fun ζ : ℂ ↦ fderiv ℝ F ζ Complex.I) w :=
    hfd_cont.clm_apply continuousAt_const
  have hraw_cont : ContinuousAt (rawRotGrad F) w := by
    have hfun : rawRotGrad F = fun ζ ↦
        -((fderiv ℝ F ζ Complex.I : ℝ) : ℂ) + ((fderiv ℝ F ζ 1 : ℝ) : ℂ) * Complex.I := by
      ext ζ; exact rawRotGrad_def F ζ
    rw [hfun]
    exact (Complex.continuous_ofReal.continuousAt.comp hI).neg.add
      ((Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_const)
  have hnorm_ne : ‖rawRotGrad F w‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((rawRotGrad_ne_zero_iff F w).mpr hreg)
  have hdiv_cont : ContinuousAt (fun ζ : ℂ ↦ ζ.im / ‖rawRotGrad F ζ‖) w :=
    Complex.continuous_im.continuousAt.div hraw_cont.norm hnorm_ne
  have hfun : levelFlowField F = fun ζ ↦ ((ζ.im / ‖rawRotGrad F ζ‖ : ℝ) : ℂ) * rawRotGrad F ζ := by
    ext ζ; exact levelFlowField_def F ζ
  rw [hfun]
  exact (Complex.continuous_ofReal.continuousAt.comp hdiv_cont).mul hraw_cont

/-- Real-linear isomorphism `ℝ × ℝ ≃L[ℝ] ℂ` sending `(dt, ds) ↦ dt • v + ds • (-I * v)` for any
nonzero complex vector `v ≠ 0`. -/
private def tangentNormalEquiv {v : ℂ} (hv : v ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  let fwd : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Complex.I * v)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let mulInv : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ v⁻¹).restrictScalars ℝ
  let inv : ℂ →L[ℝ] (ℝ × ℝ) := (Complex.reCLM.comp mulInv).prod (-(Complex.imCLM.comp mulInv))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨dt, ds⟩ ↦ by
      have hmul : ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹ =
          (dt : ℂ) - (ds : ℂ) * Complex.I := by
        field_simp [hv]; ring
      have hre : (mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).re = dt := by
        change (((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹).re = dt
        rw [hmul]; simp
      have him : -(mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).im = ds := by
        change -(((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v)) * v⁻¹).im = ds
        rw [hmul]; simp
      apply Prod.ext
      · change (mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).re = dt
        exact hre
      · change -(mulInv ((dt : ℂ) * v + (ds : ℂ) * (-Complex.I * v))).im = ds
        exact him)
    (fun w ↦ by
      have h2 : (((w * v⁻¹).re : ℝ) : ℂ) + (((w * v⁻¹).im : ℝ) : ℂ) * Complex.I = w * v⁻¹ :=
        Complex.re_add_im (w * v⁻¹)
      change (((w * v⁻¹).re : ℝ) : ℂ) * v + (((-(w * v⁻¹).im : ℝ) : ℂ) * (-Complex.I * v)) = w
      calc (((w * v⁻¹).re : ℝ) : ℂ) * v + (((-(w * v⁻¹).im : ℝ) : ℂ) * (-Complex.I * v))
          = ((((w * v⁻¹).re : ℝ) : ℂ) + (((w * v⁻¹).im : ℝ) : ℂ) * Complex.I) * v := by
            push_cast; ring
        _ = (w * v⁻¹) * v := by rw [h2]
        _ = w := by field_simp [hv])

/-- **Two-sided local flow-box chart on a regular level set.**
At every `p ∈ {z : ℍ | F z = c}`, the normal-box map
`Ψ (t, s) = (flow p t : ℂ) + (s : ℂ) * (-I * levelFlowField F p)` restricts to a homeomorphism from
`(-δ, δ) × (-δ, δ)` onto an open neighborhood `V ⊆ ℍ` of `p` such that:
- `V ∩ {z : ℍ | F z = c} = flow p '' (-δ, δ)`,
- `V ∩ {z : ℍ | c < F z}` is the connected nonempty upper half-box `s ∈ (0, δ)`,
- `V ∩ {z : ℍ | F z < c}` is the connected nonempty lower half-box `s ∈ (-δ, 0)`,
- `flow p` is injective on `(-δ, δ)`. -/
theorem exists_levelSet_flowBox {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (p : {z : ℍ // F z = c}) :
    let n₀ : ℂ := -Complex.I * levelFlowField F (p.1 : ℂ)
    let Ψ : ℝ × ℝ → ℂ := fun q ↦ (flow p q.1 : ℂ) + (q.2 : ℂ) * n₀
    ∃ (δ : ℝ) (V : Set ℍ), 0 < δ ∧ IsOpen V ∧ p.1 ∈ V ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ, 0 < (Ψ (t, s)).im) ∧
      Set.InjOn Ψ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∧
      V = UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∧
      V ∩ {z : ℍ | F z = c} = flow p '' Ioo (-δ) δ ∧
      V ∩ {z : ℍ | c < F z} = UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)) ∧
      V ∩ {z : ℍ | F z < c} = UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)) ∧
      IsConnected (V ∩ {z : ℍ | c < F z}) ∧
      IsConnected (V ∩ {z : ℍ | F z < c}) ∧
      Set.InjOn (flow p) (Ioo (-δ) δ) := by
  intro n₀ Ψ
  set v₀ : ℂ := levelFlowField F (p.1 : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    have hnorm : ‖v₀‖ = p.1.im := norm_levelFlowField p.1.im_pos (hreg p.1 p.2)
    intro h0; rw [h0, norm_zero] at hnorm; linarith [p.1.im_pos]
  have hflow_cont : Continuous fun t : ℝ ↦ (flow p t : ℂ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt
  have hvel_cont : ContinuousAt (fun t : ℝ ↦ levelFlowField F (flow p t)) 0 := by
    have h1 : ContinuousAt (levelFlowField F) (flow p 0 : ℂ) := by
      rw [hflow0]; exact continuousAt_levelFlowField p.1.im_pos hF (hreg p.1 p.2)
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (flow p t : ℂ)) (g := levelFlowField F)
      h1 hflow_cont.continuousAt
  have hflow_strict : HasStrictDerivAt (fun t : ℝ ↦ (flow p t : ℂ)) v₀ 0 := by
    have hvel0 : ContinuousAt (fun t : ℝ ↦ levelFlowField F (flow p t)) 0 := hvel_cont
    have hd := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall fun t ↦ hflowD p t) hvel0
    rwa [hflow0] at hd
  have hΨ_strict : HasStrictFDerivAt Ψ
      ((tangentNormalEquiv hv₀_ne : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) ((0 : ℝ), (0 : ℝ)) := by
    have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ (flow p q.1 : ℂ))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) :=
      hflow_strict.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ))
        (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ))))
    have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * n₀)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) n₀).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) := by
      have hlin : (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * n₀) =
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) n₀).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
        ext ⟨t, s⟩; simp [Complex.real_smul]
      rw [hlin]
      exact ContinuousLinearMap.hasStrictFDerivAt _
    exact h1.add h2
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have he_src : ((0 : ℝ), (0 : ℝ)) ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  have hΨ_cont : Continuous Ψ :=
    (hflow_cont.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hΨ0 : Ψ (0, 0) = (p.1 : ℂ) := by simp [Ψ, hflow0]
  have hU_im_nhds : {w : ℂ | 0 < w.im} ∈ 𝓝 (p.1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds p.1.im_pos
  have hfd_pos0 : 0 < fderiv ℝ F (Ψ (0, 0)) n₀ := by
    rw [hΨ0]; exact fderiv_apply_neg_I_mul_levelFlowField_pos p.1.im_pos (hreg p.1 p.2)
  have hfd_cont : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ F (Ψ q) n₀) (0, 0) := by
    have hfdC : ContinuousAt (fderiv ℝ F) (Ψ (0, 0)) := by
      rw [hΨ0]
      exact ((hF.contDiffAt hU_im_nhds).fderiv_right (m := 1) (by simp)).continuousAt
    exact (hfdC.clm_apply continuousAt_const).comp hΨ_cont.continuousAt
  have hgood_nhds : {q : ℝ × ℝ | q ∈ e.source ∧ 0 < (Ψ q).im ∧ 0 < fderiv ℝ F (Ψ q) n₀} ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hset : {q : ℝ × ℝ | q ∈ e.source ∧ 0 < (Ψ q).im ∧ 0 < fderiv ℝ F (Ψ q) n₀} =
        e.source ∩ ({q : ℝ × ℝ | 0 < (Ψ q).im} ∩ {q : ℝ × ℝ | 0 < fderiv ℝ F (Ψ q) n₀}) := rfl
    rw [hset]
    refine Filter.inter_mem (e.open_source.mem_nhds he_src) (Filter.inter_mem ?_ ?_)
    · exact hΨ_cont.continuousAt.eventually (by rwa [hΨ0])
    · exact hfd_cont.eventually (lt_mem_nhds hfd_pos0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let B : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hB_sub : B ⊆ {q : ℝ × ℝ | q ∈ e.source ∧ 0 < (Ψ q).im ∧ 0 < fderiv ℝ F (Ψ q) n₀} := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine hδ_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq, abs_lt] using ht)
      (by simpa [Real.dist_eq, abs_lt] using hs)
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_src : B ⊆ e.source := fun q hq ↦ (hB_sub hq).1
  have hΨ_open : IsOpen (Ψ '' B) := by
    have heq : Ψ '' B = e '' B := Set.image_congr fun q _ ↦ rfl
    rw [heq]
    exact e.isOpen_image_of_subset_source hB_open hB_src
  have hΨ_inj : Set.InjOn Ψ B := e.injOn.mono hB_src
  let V : Set ℍ := UpperHalfPlane.coe ⁻¹' (Ψ '' B)
  have hV_open : IsOpen V := hΨ_open.preimage UpperHalfPlane.continuous_coe
  have h0B : ((0 : ℝ), (0 : ℝ)) ∈ B := ⟨⟨by linarith, hδ_pos⟩, ⟨by linarith, hδ_pos⟩⟩
  have hp_V : p.1 ∈ V := ⟨(0, 0), h0B, hΨ0⟩
  -- Along each vertical fiber `s ↦ F (Ψ (t, s))`, the derivative is strictly positive on `(-δ, δ)`.
  have hstrict : ∀ t ∈ Ioo (-δ) δ, StrictMonoOn (fun s : ℝ ↦ F (Ψ (t, s))) (Ioo (-δ) δ) := by
    intro t ht
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) ?_ ?_
    · exact hF.continuousOn.comp
        (hΨ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun s hs ↦ (hB_sub ⟨ht, hs⟩).2.1)
    · intro s hs
      rw [interior_Ioo] at hs
      have hq : (t, s) ∈ B := ⟨ht, hs⟩
      have hU_q : {w : ℂ | 0 < w.im} ∈ 𝓝 (Ψ (t, s)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hB_sub hq).2.1
      have hFdiff : DifferentiableAt ℝ F (Ψ (t, s)) :=
        (hF.contDiffAt hU_q).differentiableAt (by simp)
      have hline : HasDerivAt (fun u : ℝ ↦ Ψ (t, u)) n₀ s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * n₀) n₀ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const n₀
        exact h1.const_add (flow p t : ℂ)
      have hcomp : HasDerivAt (fun u : ℝ ↦ F (Ψ (t, u))) (fderiv ℝ F (Ψ (t, s)) n₀) s :=
        hFdiff.hasFDerivAt.comp_hasDerivAt s hline
      rw [hcomp.deriv]
      exact (hB_sub hq).2.2
  have hF_sign : ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-δ) δ,
      (0 < s → c < F (Ψ (t, s))) ∧ (s = 0 → F (Ψ (t, s)) = c) ∧ (s < 0 → F (Ψ (t, s)) < c) := by
    intro t ht s hs
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hFc0 : F (Ψ (t, 0)) = c := by simp [Ψ, hflowF]
    exact ⟨fun hs0 ↦ hFc0 ▸ hstrict t ht h0 hs hs0, fun hs0 ↦ by rw [hs0, hFc0],
      fun hs0 ↦ hFc0 ▸ hstrict t ht hs h0 hs0⟩
  have hV_eq : V ∩ {z : ℍ | F z = c} = flow p '' Ioo (-δ) δ := by
    ext z
    constructor
    · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩, hzF⟩
      change F (z : ℂ) = c at hzF
      have hs0 : s = 0 := by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · exfalso; have := (hF_sign t ht s hs).2.2 hlt; rw [hts] at this; linarith
        · rfl
        · exfalso; have := (hF_sign t ht s hs).1 hgt; rw [hts] at this; linarith
      refine ⟨t, ht, UpperHalfPlane.ext ?_⟩
      simpa [Ψ, hs0] using hts
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨(t, 0), ⟨ht, by linarith, hδ_pos⟩, by simp [Ψ]⟩, hflowF p t⟩
  have hV_gt : V ∩ {z : ℍ | c < F z} =
      UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo 0 δ)) := by
    ext z
    constructor
    · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩, hzF⟩
      change c < F (z : ℂ) at hzF
      have hs0 : 0 < s := by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · exfalso; have := (hF_sign t ht s hs).2.2 hlt; rw [hts] at this; linarith
        · exfalso; have := (hF_sign t ht 0 hs).2.1 rfl; rw [hts] at this; linarith
        · exact hgt
      exact ⟨(t, s), ⟨ht, hs0, hs.2⟩, hts⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs0, hsδ⟩, hts⟩
      have hs : s ∈ Ioo (-δ) δ := ⟨by linarith, hsδ⟩
      refine ⟨⟨(t, s), ⟨ht, hs⟩, hts⟩, ?_⟩
      change c < F (z : ℂ)
      rw [← hts]; exact (hF_sign t ht s hs).1 hs0
  have hV_lt : V ∩ {z : ℍ | F z < c} =
      UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo (-δ) 0)) := by
    ext z
    constructor
    · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩, hzF⟩
      change F (z : ℂ) < c at hzF
      have hs0 : s < 0 := by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · exact hlt
        · exfalso; have := (hF_sign t ht 0 hs).2.1 rfl; rw [hts] at this; linarith
        · exfalso; have := (hF_sign t ht s hs).1 hgt; rw [hts] at this; linarith
      exact ⟨(t, s), ⟨ht, hs.1, hs0⟩, hts⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hsδ, hs0⟩, hts⟩
      have hs : s ∈ Ioo (-δ) δ := ⟨hsδ, by linarith⟩
      refine ⟨⟨(t, s), ⟨ht, hs⟩, hts⟩, ?_⟩
      change F (z : ℂ) < c
      rw [← hts]; exact (hF_sign t ht s hs).2.2 hs0
  have hconn_half : ∀ {a b : ℝ}, -δ ≤ a → a < b → b ≤ δ →
      IsConnected (UpperHalfPlane.coe ⁻¹' (Ψ '' (Ioo (-δ) δ ×ˢ Ioo a b))) := by
    intro a b ha hab hb
    let S : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo a b
    have hS_sub : S ⊆ B := fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ ⟨ht, ha.trans_lt hs.1, hs.2.trans_le hb⟩
    have hS_conn : IsConnected S :=
      (isConnected_Ioo (by linarith)).prod (isConnected_Ioo hab)
    let g : ℝ × ℝ → ℍ := fun q ↦ UpperHalfPlane.ofComplex (Ψ q)
    have hg_cont : ContinuousOn g S := fun q hq ↦
      ((UpperHalfPlane.contMDiffAt_ofComplex (n := ∞)
        (hB_sub (hS_sub hq)).2.1).continuousAt.comp hΨ_cont.continuousAt).continuousWithinAt
    have himg : UpperHalfPlane.coe ⁻¹' (Ψ '' S) = g '' S := by
      ext z
      constructor
      · rintro ⟨q, hq, hqz⟩
        exact ⟨q, hq, by simp [g, hqz]⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        change Ψ q = (UpperHalfPlane.ofComplex (Ψ q) : ℂ)
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hB_sub (hS_sub hq)).2.1]
    rw [himg]
    exact hS_conn.image g hg_cont
  have hflow_inj : Set.InjOn (flow p) (Ioo (-δ) δ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : (t₁, (0 : ℝ)) ∈ B := ⟨ht₁, by linarith, hδ_pos⟩
    have h2 : (t₂, (0 : ℝ)) ∈ B := ⟨ht₂, by linarith, hδ_pos⟩
    have hΨeq : Ψ (t₁, 0) = Ψ (t₂, 0) := by simp [Ψ, heq]
    exact congrArg Prod.fst (hΨ_inj h1 h2 hΨeq)
  refine ⟨δ, V, hδ_pos, hV_open, hp_V, fun t ht s hs ↦ (hB_sub ⟨ht, hs⟩).2.1, hΨ_inj, rfl,
    hV_eq, hV_gt, hV_lt, hV_gt ▸ hconn_half (by linarith) hδ_pos le_rfl,
    hV_lt ▸ hconn_half le_rfl (by linarith) (by linarith), hflow_inj⟩

/-! ### 3. Closedness, Disjointness, and Finite `Γ`-Orbits of Flow Lines -/

/-- Two flow orbits of `levelFlowField F` are either equal or disjoint. -/
theorem range_levelFlow_eq_or_disjoint {F : ℂ → ℝ} {c : ℝ}
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p q : {z : ℍ // F z = c}) :
    Set.range (flow p) = Set.range (flow q) ∨
      Disjoint (Set.range (flow p)) (Set.range (flow q)) := by
  by_cases h : (Set.range (flow p) ∩ Set.range (flow q)).Nonempty
  · left
    obtain ⟨w, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := h
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t₂ + (t - t₁), ?_⟩
      calc flow q (t₂ + (t - t₁))
          = flow ⟨flow q t₂, hflowF q t₂⟩ (t - t₁) := (hflow_add q t₂ (t - t₁) _).symm
        _ = flow ⟨flow p t₁, hflowF p t₁⟩ (t - t₁) := by
            congr 1; exact Subtype.ext (ht₂.trans ht₁.symm)
        _ = flow p (t₁ + (t - t₁)) := hflow_add p t₁ (t - t₁) _
        _ = flow p t := by ring_nf
    · rintro ⟨t, rfl⟩
      refine ⟨t₁ + (t - t₂), ?_⟩
      calc flow p (t₁ + (t - t₂))
          = flow ⟨flow p t₁, hflowF p t₁⟩ (t - t₂) := (hflow_add p t₁ (t - t₂) _).symm
        _ = flow ⟨flow q t₂, hflowF q t₂⟩ (t - t₂) := by
            congr 1; exact Subtype.ext (ht₁.trans ht₂.symm)
        _ = flow q (t₂ + (t - t₂)) := hflow_add q t₂ (t - t₂) _
        _ = flow q t := by ring_nf
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h |> Set.disjoint_iff_inter_eq_empty.mpr)

/-- Every flow orbit `Set.range (flow p)` on a regular level set is closed in `ℍ`. -/
theorem isClosed_range_levelFlow {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (p : {z : ℍ // F z = c}) :
    IsClosed (Set.range (flow p)) := by
  have hF_cont : Continuous fun z : ℍ ↦ F z :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((hF.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        z.im_pos)).continuousAt).comp UpperHalfPlane.continuous_coe.continuousAt
  have hL_cl : IsClosed {z : ℍ | F z = c} := isClosed_eq hF_cont continuous_const
  rw [← closure_subset_iff_isClosed]
  intro q hq_cl
  have hqL : F q = c :=
    hL_cl.closure_subset (closure_mono (by rintro _ ⟨t, rfl⟩; exact hflowF p t) hq_cl)
  let q' : {z : ℍ // F z = c} := ⟨q, hqL⟩
  obtain ⟨δ, V, _, hV_open, hq_V, -, -, -, hV_eq, -, -, -, -, -⟩ :=
    exists_levelSet_flowBox hF hreg hflow0 hflowF hflowD q'
  obtain ⟨w, hw_V, hw_p⟩ := mem_closure_iff.mp hq_cl V hV_open hq_V
  have hw_q : w ∈ Set.range (flow q') := by
    obtain ⟨t, rfl⟩ := hw_p
    have hmem : flow p t ∈ V ∩ {z : ℍ | F z = c} := ⟨hw_V, hflowF p t⟩
    rw [hV_eq] at hmem
    obtain ⟨s, -, hs⟩ := hmem
    exact ⟨s, hs⟩
  rcases range_levelFlow_eq_or_disjoint hflowF hflow_add p q' with heq | hdisj
  · rw [heq]; exact ⟨0, hflow0 q'⟩
  · exact absurd hw_q (Set.disjoint_left.mp hdisj hw_p)

/-- **Finiteness of `Γ`-orbits of level-set flow curves.**
If `F` vanishes outside `Γ • K_supp` (`K_supp` compact) and `c > 0` is a regular value, then
`{z : ℍ | F z = c}` is covered by finitely many `Γ`-orbits of flow curves `range (flow p)`. -/
theorem exists_finset_levelFlow_orbits {Γ : Subgroup PSL(2, ℝ)}
    {K_supp : Set ℍ} (hKs_cpt : IsCompact K_supp) {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hsupp : ∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp)
    (hc_pos : 0 < c)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t) :
    ∃ S : Finset {z : ℍ // F z = c},
      ∀ z : ℍ, F z = c → ∃ p ∈ S, ∃ g : Γ, z ∈ g • Set.range (flow p) := by
  classical
  have hF_cont : Continuous fun z : ℍ ↦ F z :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((hF.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        z.im_pos)).continuousAt).comp UpperHalfPlane.continuous_coe.continuousAt
  let L_K : Set ℍ := K_supp ∩ {z : ℍ | F z = c}
  have hLK_cpt : IsCompact L_K :=
    hKs_cpt.inter_right (isClosed_eq hF_cont continuous_const)
  have hbox : ∀ p : {z : ℍ // F z = c},
      ∃ V : Set ℍ, IsOpen V ∧ p.1 ∈ V ∧ V ∩ {z : ℍ | F z = c} ⊆ Set.range (flow p) := by
    intro p
    obtain ⟨δ, V, _, hV_open, hp_V, -, -, -, hV_eq, -, -, -, -, -⟩ :=
      exists_levelSet_flowBox hF hreg hflow0 hflowF hflowD p
    refine ⟨V, hV_open, hp_V, ?_⟩
    rw [hV_eq]
    rintro _ ⟨t, -, rfl⟩
    exact ⟨t, rfl⟩
  choose V hV_open hV_mem hV_sub using hbox
  obtain ⟨S, hS_cov⟩ := hLK_cpt.elim_finite_subcover V hV_open
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz.2⟩, hV_mem ⟨z, hz.2⟩⟩
  refine ⟨S, fun z hzF ↦ ?_⟩
  obtain ⟨g, hgz_K⟩ := hsupp z (by linarith)
  have hgz_F : F ((g • z : ℍ) : ℂ) = c := by rw [hinv g z, hzF]
  obtain ⟨p, hp_S, hgz_V⟩ := mem_iUnion₂.mp (hS_cov ⟨hgz_K, hgz_F⟩)
  have hgz_orb : g • z ∈ Set.range (flow p) := hV_sub p ⟨hgz_V, hgz_F⟩
  refine ⟨p, hp_S, g⁻¹, ?_⟩
  exact ⟨g • z, hgz_orb, inv_smul_smul g z⟩

/-! ### 4. Minimal Positive Return Time and Cyclic Stabilizer -/

/-- **Minimal positive return time and cyclic stabilizer of a regular level curve.**
Let `Γ ≤ PSL(2, ℝ)` be discrete and torsion-free, and let `flow` be the global `Γ`-equivariant
additive flow on `{z : ℍ | F z = c}` (`c > 0`, `F = 0` outside `Γ • K_supp`). For every
`p : {z : ℍ // F z = c}`, there exist a minimal positive return time `T > 0` and a unique
`g : Γ` with `flow p T = g • p.1` such that:
1. `flow p (t + n * T) = (g ^ n) • flow p t` for all `t : ℝ` and `n : ℤ`;
2. `flow p t₁ = h • flow p t₂ ↔ ∃ n : ℤ, t₁ - t₂ = n * T ∧ h = g ^ n`;
3. `flow p` is injective on `Ico 0 T` modulo `Γ`;
4. `{h : Γ | h • Set.range (flow p) = Set.range (flow p)} = (Subgroup.zpowers g : Set Γ)`. -/
theorem exists_minimal_returnTime {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsMulTorsionFree Γ] {K_supp : Set ℍ} (hKs_cpt : IsCompact K_supp) {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : Γ) (z : ℍ), F ((g • z : ℍ) : ℂ) = F z)
    (hsupp : ∀ z : ℍ, F z ≠ 0 → ∃ g : Γ, g • z ∈ K_supp)
    (hc_pos : 0 < c)
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    (hflow_smul : ∀ (g : Γ) (p : {z : ℍ // F z = c}) (t : ℝ) (hFc : F ((g • p.1 : ℍ) : ℂ) = c),
      flow ⟨g • p.1, hFc⟩ t = g • flow p t)
    (p : {z : ℍ // F z = c}) :
    ∃ (T : ℝ) (g : Γ), 0 < T ∧ flow p T = g • p.1 ∧
      (∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = (g ^ n) • flow p t) ∧
      (∀ (t₁ t₂ : ℝ) (h : Γ), flow p t₁ = h • flow p t₂ ↔
        ∃ n : ℤ, t₁ - t₂ = (n : ℝ) * T ∧ h = g ^ n) ∧
      (∀ t₁ ∈ Ico (0 : ℝ) T, ∀ t₂ ∈ Ico (0 : ℝ) T, ∀ h : Γ,
        flow p t₁ = h • flow p t₂ → t₁ = t₂ ∧ h = 1) ∧
      {h : Γ | h • Set.range (flow p) = Set.range (flow p)} = (Subgroup.zpowers g : Set Γ) := by
  classical
  have hF_cont : Continuous fun z : ℍ ↦ F z :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((hF.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        z.im_pos)).continuousAt).comp UpperHalfPlane.continuous_coe.continuousAt
  let L_K : Set ℍ := K_supp ∩ {z : ℍ | F z = c}
  have hLK_cpt : IsCompact L_K :=
    hKs_cpt.inter_right (isClosed_eq hF_cont continuous_const)
  -- Helper: shifting both sides of an equality `flow p t = h • flow q s` by flow time `u`.
  have hshift : ∀ (q₁ q₂ : {z : ℍ // F z = c}) (h : Γ) (t₁ t₂ u : ℝ),
      flow q₁ t₁ = h • flow q₂ t₂ → flow q₁ (t₁ + u) = h • flow q₂ (t₂ + u) := by
    intro q₁ q₂ h t₁ t₂ u heq
    have hFc : F ((h • flow q₂ t₂ : ℍ) : ℂ) = c := by rw [hinv h, hflowF]
    calc flow q₁ (t₁ + u)
        = flow ⟨flow q₁ t₁, hflowF q₁ t₁⟩ u := (hflow_add q₁ t₁ u _).symm
      _ = flow ⟨h • flow q₂ t₂, hFc⟩ u := by congr 1; exact Subtype.ext heq
      _ = h • flow ⟨flow q₂ t₂, hflowF q₂ t₂⟩ u := hflow_smul h ⟨flow q₂ t₂, hflowF q₂ t₂⟩ u hFc
      _ = h • flow q₂ (t₂ + u) := by rw [hflow_add]
  -- Define the return-time set `P := {t : ℝ | ∃ g : Γ, flow p t = g • p.1}` and show it is a
  -- discrete nontrivial additive subgroup of `ℝ`.
  let P : Set ℝ := {t : ℝ | ∃ g : Γ, flow p t = g • p.1}
  have hP_add : ∀ {t₁ t₂ : ℝ}, t₁ ∈ P → t₂ ∈ P → t₁ + t₂ ∈ P := by
    rintro t₁ t₂ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    refine ⟨g₁ * g₂, ?_⟩
    have h1' : flow p t₁ = g₁ • flow p 0 := by simpa [hflow0] using h₁
    have hs := hshift p p g₁ t₁ 0 t₂ h1'
    simpa [zero_add, h₂, mul_smul] using hs
  have hP_neg : ∀ {t : ℝ}, t ∈ P → -t ∈ P := by
    rintro t ⟨g, ht⟩
    refine ⟨g⁻¹, ?_⟩
    have ht' : flow p t = g • flow p 0 := by simpa [hflow0] using ht
    have hs := hshift p p g t 0 (-t) ht'
    simp only [add_neg_cancel, hflow0, zero_add] at hs
    exact (inv_smul_eq_iff.mpr hs).symm
  -- Step 1: Existence of a positive return time `T₀ > 0` via compactness of `L_K`.
  have hP_pos_nonempty : (P ∩ Ioi (0 : ℝ)).Nonempty := by
    have hmem : ∀ n : ℕ, ∃ h : Γ, h • flow p (n : ℝ) ∈ L_K := fun n ↦ by
      obtain ⟨h, hh⟩ := hsupp (flow p (n : ℝ)) (by rw [hflowF]; linarith)
      refine ⟨h, hh, ?_⟩
      change F ((h • flow p (n : ℝ) : ℍ) : ℂ) = c
      rw [hinv h, hflowF]
    choose seq hseq using hmem
    obtain ⟨q, hq_LK, φ, hφ_mono, hφ_tend⟩ := hLK_cpt.tendsto_subseq hseq
    let q' : {z : ℍ // F z = c} := ⟨q, hq_LK.2⟩
    obtain ⟨δ, V, hδ_pos, hV_open, hq_V, -, -, -, hV_eq, -, -, -, -, -⟩ :=
      exists_levelSet_flowBox hF hreg hflow0 hflowF hflowD q'
    have hev : ∀ᶠ k in atTop, seq (φ k) • flow p (φ k : ℝ) ∈ V :=
      hφ_tend.eventually (hV_open.mem_nhds hq_V)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * δ)
    let k₁ : ℕ := N
    let k₂ : ℕ := N + M
    have hk₁_V : seq (φ k₁) • flow p (φ k₁ : ℝ) ∈ V := hN k₁ le_rfl
    have hk₂_V : seq (φ k₂) • flow p (φ k₂ : ℝ) ∈ V := hN k₂ (Nat.le_add_right N M)
    have hmem₁ : seq (φ k₁) • flow p (φ k₁ : ℝ) ∈ V ∩ {z : ℍ | F z = c} :=
      ⟨hk₁_V, (hseq (φ k₁)).2⟩
    have hmem₂ : seq (φ k₂) • flow p (φ k₂ : ℝ) ∈ V ∩ {z : ℍ | F z = c} :=
      ⟨hk₂_V, (hseq (φ k₂)).2⟩
    rw [hV_eq] at hmem₁ hmem₂
    obtain ⟨s₁, hs₁, hfs₁⟩ := hmem₁
    obtain ⟨s₂, hs₂, hfs₂⟩ := hmem₂
    have hq₁ : flow q' (s₁ + (-s₁)) = seq (φ k₁) • flow p ((φ k₁ : ℝ) + (-s₁)) :=
      hshift q' p (seq (φ k₁)) s₁ (φ k₁ : ℝ) (-s₁) hfs₁
    have hq₂ : flow q' (s₂ + (-s₂)) = seq (φ k₂) • flow p ((φ k₂ : ℝ) + (-s₂)) :=
      hshift q' p (seq (φ k₂)) s₂ (φ k₂ : ℝ) (-s₂) hfs₂
    simp only [add_neg_cancel, hflow0] at hq₁ hq₂
    have hpeq : flow p ((φ k₂ : ℝ) + (-s₂)) =
        ((seq (φ k₂))⁻¹ * seq (φ k₁)) • flow p ((φ k₁ : ℝ) + (-s₁)) := by
      rw [mul_smul, eq_inv_smul_iff, ← hq₂, hq₁]
    have hret := hshift p p ((seq (φ k₂))⁻¹ * seq (φ k₁))
      ((φ k₂ : ℝ) + (-s₂)) ((φ k₁ : ℝ) + (-s₁)) (-((φ k₁ : ℝ) + (-s₁))) hpeq
    simp only [add_neg_cancel, hflow0] at hret
    have hφ_gap : (M : ℝ) ≤ (φ k₂ : ℝ) - (φ k₁ : ℝ) := by
      have hnat : k₂ - k₁ ≤ φ k₂ - φ k₁ := by
        have hle : ∀ a b : ℕ, a ≤ b → b - a ≤ φ b - φ a := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ih =>
            have hstep : φ (a + d) < φ (a + d + 1) := hφ_mono (Nat.lt_succ_self _)
            have hmono : φ a ≤ φ (a + d) := hφ_mono.monotone (Nat.le_add_right a d)
            rw [← Nat.add_assoc]
            omega
        exact hle k₁ k₂ (Nat.le_add_right N M)
      have hsub : k₂ - k₁ = M := Nat.add_sub_cancel_left N M
      have hle_φ : φ k₁ ≤ φ k₂ := hφ_mono.monotone (Nat.le_add_right N M)
      have hnat' : M ≤ φ k₂ - φ k₁ := hsub ▸ hnat
      have hcast : ((M : ℕ) : ℝ) ≤ ((φ k₂ - φ k₁ : ℕ) : ℝ) := by exact_mod_cast hnat'
      rwa [Nat.cast_sub hle_φ] at hcast
    refine ⟨((φ k₂ : ℝ) + (-s₂)) + -((φ k₁ : ℝ) + (-s₁)), ⟨_, hret⟩, ?_⟩
    change 0 < ((φ k₂ : ℝ) + (-s₂)) + -((φ k₁ : ℝ) + (-s₁))
    linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hM, hφ_gap]
  -- Step 2: Positive lower bound `ε > 0` on `P ∩ Ioi 0` using proper discontinuity and flow-box
  -- injectivity at `p`.
  obtain ⟨ε, hε_pos, hε_lb⟩ : ∃ ε > (0 : ℝ), ∀ t ∈ P, 0 < |t| → ε ≤ |t| := by
    obtain ⟨δ, -, hδ_pos, -, -, -, -, -, -, -, -, -, -, hflow_inj⟩ :=
      exists_levelSet_flowBox hF hreg hflow0 hflowF hflowD p
    -- Isolate `p.1` from all nontrivial `Γ`-translates `g • p.1` (`g ≠ 1`).
    have hfin : {g : Γ | (g • ({p.1} : Set ℍ) ∩ Metric.closedBall p.1 1).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) isCompact_singleton
        (isCompact_closedBall p.1 1)
    let bad : Finset Γ := hfin.toFinset.filter (fun g : Γ ↦ g ≠ 1)
    obtain ⟨r, hr_pos, hr_lt1, hr_sep⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ g ∈ bad, r ≤ dist (g • p.1) p.1 := by
      rcases bad.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1 / 2, by norm_num, by norm_num, fun _ hg ↦ absurd hg (by simp [hempty])⟩
      · refine ⟨min (1 / 2) (bad.inf' hne fun g ↦ dist (g • p.1) p.1), lt_min (by norm_num) ?_,
          (min_le_left _ _).trans_lt (by norm_num),
          fun g hg ↦ (min_le_right _ _).trans (Finset.inf'_le _ hg)⟩
        rw [Finset.lt_inf'_iff hne]
        intro g hg
        have hg1 : g ≠ 1 := (Finset.mem_filter.mp hg).2
        exact dist_pos.mpr fun heq ↦ hg1 (eq_one_of_smul_eq_self heq)
    have hball_free : ∀ g : Γ, g • p.1 ∈ Metric.ball p.1 r → g = 1 := by
      intro g hg
      by_contra hg1
      have hg_cb : g • p.1 ∈ Metric.closedBall p.1 1 :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hg).le.trans hr_lt1.le)
      have hg_bad : g ∈ bad := Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr ⟨g • p.1, ⟨p.1, rfl, rfl⟩, hg_cb⟩, hg1⟩
      exact not_lt_of_ge (hr_sep g hg_bad) (Metric.mem_ball.mp hg)
    have hflow_cont : Continuous (flow p) :=
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (continuous_iff_continuousAt.mpr fun t ↦ (hflowD p t).continuousAt)
    have h0_nhds : flow p ⁻¹' Metric.ball p.1 r ∈ 𝓝 (0 : ℝ) :=
      (Metric.isOpen_ball.preimage hflow_cont).mem_nhds (by simp [hflow0, hr_pos])
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp h0_nhds
    refine ⟨min δ η, lt_min hδ_pos hη_pos, fun t ⟨g, hgt⟩ ht_pos ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have ht_η : t ∈ Metric.ball (0 : ℝ) η := by
      simpa [Metric.mem_ball, Real.dist_eq] using hlt.trans_le (min_le_right _ _)
    have ht_δ : t ∈ Ioo (-δ) δ := by
      simpa [abs_lt] using hlt.trans_le (min_le_left _ _)
    have hg1 : g = 1 := hball_free g (hgt ▸ hη_sub ht_η)
    have hfeq : flow p t = flow p 0 := by rw [hgt, hg1, one_smul, hflow0]
    have ht0 : t = 0 := hflow_inj ht_δ ⟨by linarith, hδ_pos⟩ hfeq
    simp [ht0] at ht_pos
  -- Step 3: Minimal positive return time `T := sInf (P ∩ Ioi 0)`.
  set T : ℝ := sInf (P ∩ Ioi (0 : ℝ))
  have hP_bdd : BddBelow (P ∩ Ioi (0 : ℝ)) := ⟨ε, fun t ht ↦ by
    have htpos : 0 < t := ht.2
    have h := hε_lb t ht.1 (by rwa [abs_of_pos htpos])
    rwa [abs_of_pos htpos] at h⟩
  have hε_le_T : ε ≤ T := le_csInf hP_pos_nonempty fun t ht ↦ by
    have htpos : 0 < t := ht.2
    have h := hε_lb t ht.1 (by rwa [abs_of_pos htpos])
    rwa [abs_of_pos htpos] at h
  have hT_pos : 0 < T := lt_of_lt_of_le hε_pos hε_le_T
  have hT_mem : T ∈ P := by
    by_contra hT_not
    obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hP_pos_nonempty (by linarith : T < T + ε / 2)
    have hT_lt_t₁ : T < t₁ := lt_of_le_of_ne (csInf_le hP_bdd ht₁) fun heq ↦ hT_not (heq ▸ ht₁.1)
    obtain ⟨t₂, ht₂, ht₂_lt⟩ := exists_lt_of_csInf_lt hP_pos_nonempty hT_lt_t₁
    have hdiff_mem : t₁ - t₂ ∈ P := by
      simpa [sub_eq_add_neg] using hP_add ht₁.1 (hP_neg ht₂.1)
    have hdiff_pos : 0 < t₁ - t₂ := sub_pos.mpr ht₂_lt
    have hdiff_lt : t₁ - t₂ < ε := by
      have hT_le_t₂ : T ≤ t₂ := csInf_le hP_bdd ht₂
      linarith
    have := hε_lb (t₁ - t₂) hdiff_mem (by rwa [abs_of_pos hdiff_pos])
    rw [abs_of_pos hdiff_pos] at this
    linarith
  obtain ⟨g, hg_T⟩ := hT_mem
  have hflow_zpow : ∀ (t : ℝ) (n : ℤ), flow p (t + (n : ℝ) * T) = (g ^ n) • flow p t := by
    intro t n
    induction n using Int.induction_on generalizing t with
    | zero => simp
    | succ k ih =>
      have hstep : flow p (t + ((k : ℤ) : ℝ) * T + T) = g • flow p (t + ((k : ℤ) : ℝ) * T) := by
        have hT' : flow p T = g • flow p 0 := by simpa [hflow0] using hg_T
        have hs := hshift p p g T 0 (t + ((k : ℤ) : ℝ) * T) hT'
        simpa [add_comm, zero_add] using hs
      have hcast : t + ((k + 1 : ℤ) : ℝ) * T = t + ((k : ℤ) : ℝ) * T + T := by push_cast; ring
      rw [hcast, hstep, ih t, ← mul_smul, ← zpow_one_add, add_comm (1 : ℤ)]
    | pred k ih =>
      have hnegT : flow p (-T) = g⁻¹ • p.1 := by
        have hT' : flow p T = g • flow p 0 := by simpa [hflow0] using hg_T
        have hs := hshift p p g T 0 (-T) hT'
        simp only [add_neg_cancel, hflow0, zero_add] at hs
        exact (inv_smul_eq_iff.mpr hs).symm
      have hstep : flow p (t + ((-(k : ℤ) : ℤ) : ℝ) * T + (-T)) =
          g⁻¹ • flow p (t + ((-(k : ℤ) : ℤ) : ℝ) * T) := by
        have hT' : flow p (-T) = g⁻¹ • flow p 0 := by simpa [hflow0] using hnegT
        have hs := hshift p p g⁻¹ (-T) 0 (t + ((-(k : ℤ) : ℤ) : ℝ) * T) hT'
        simpa [add_comm, zero_add] using hs
      have hcast : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T = t + ((-(k : ℤ) : ℤ) : ℝ) * T + (-T) := by
        push_cast; ring
      rw [hcast, hstep, ih t, ← mul_smul, sub_eq_add_neg, add_comm (-(k : ℤ)), zpow_add,
        zpow_neg_one]
  have hP_eq : ∀ t ∈ P, ∃ n : ℤ, t = (n : ℝ) * T := by
    intro t ht
    set n : ℤ := ⌊t / T⌋
    have hr_mem : t - (n : ℝ) * T ∈ P := by
      have hnT : (n : ℝ) * T ∈ P := ⟨g ^ n, by simpa [zero_add, hflow0] using hflow_zpow 0 n⟩
      simpa [sub_eq_add_neg] using hP_add ht (hP_neg hnT)
    have hr_nonneg : 0 ≤ t - (n : ℝ) * T := by
      have := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T)); linarith
    have hr_lt : t - (n : ℝ) * T < T := by
      have := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T)); linarith
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · exact ⟨n, by linarith⟩
    · exfalso
      exact not_lt_of_ge (csInf_le hP_bdd ⟨hr_mem, hr_pos⟩) hr_lt
  have hperiod_iff : ∀ (t₁ t₂ : ℝ) (h : Γ), flow p t₁ = h • flow p t₂ ↔
      ∃ n : ℤ, t₁ - t₂ = (n : ℝ) * T ∧ h = g ^ n := by
    intro t₁ t₂ h
    constructor
    · intro heq
      have hs := hshift p p h t₁ t₂ (-t₂) heq
      simp only [add_neg_cancel, hflow0] at hs
      have hmem : t₁ - t₂ ∈ P := ⟨h, by simpa [sub_eq_add_neg] using hs⟩
      obtain ⟨n, hn⟩ := hP_eq (t₁ - t₂) hmem
      have hgn : flow p (t₁ - t₂) = (g ^ n) • p.1 := by
        simpa [hn, zero_add, hflow0] using hflow_zpow 0 n
      have hheq : h • p.1 = (g ^ n) • p.1 := by
        rw [← hgn, sub_eq_add_neg, hs]
      have hg_eq : h = g ^ n := by
        have hfix : ((g ^ n)⁻¹ * h) • p.1 = p.1 := by rw [mul_smul, inv_smul_eq_iff, hheq]
        have h1 := eq_one_of_smul_eq_self hfix
        exact (inv_mul_eq_one.mp h1).symm
      exact ⟨n, hn, hg_eq⟩
    · rintro ⟨n, hn, rfl⟩
      have ht₁ : t₁ = t₂ + (n : ℝ) * T := by linarith
      rw [ht₁, hflow_zpow]
  refine ⟨T, g, hT_pos, hg_T, hflow_zpow, hperiod_iff, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ h heq
    obtain ⟨n, hn, rfl⟩ := (hperiod_iff t₁ t₂ h).mp heq
    have hlt1 : (n : ℝ) < 1 := by
      have : (n : ℝ) * T < 1 * T := by linarith [ht₁.2, ht₂.1]
      exact lt_of_mul_lt_mul_right this hT_pos.le
    have hgt1 : (-1 : ℝ) < (n : ℝ) := by
      have : (-1 : ℝ) * T < (n : ℝ) * T := by linarith [ht₁.1, ht₂.2]
      exact lt_of_mul_lt_mul_right this hT_pos.le
    have hn_lt : n < 1 := by exact_mod_cast hlt1
    have hn_gt : -1 < n := by exact_mod_cast hgt1
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Int.cast_zero, zero_mul] at hn
    exact ⟨by linarith, by simp⟩
  · ext h
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · intro hstab
      have hmem : h • p.1 ∈ Set.range (flow p) := by
        rw [← hstab]
        exact ⟨p.1, ⟨0, hflow0 p⟩, rfl⟩
      obtain ⟨t, ht⟩ := hmem
      have ht' : flow p t = h • flow p 0 := by simpa [hflow0] using ht
      obtain ⟨n, -, rfl⟩ := (hperiod_iff t 0 h).mp ht'
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      ext z
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t + (n : ℝ) * T, hflow_zpow t n⟩
      · rintro ⟨t, rfl⟩
        refine ⟨flow p (t + (-n : ℤ) * T), ⟨t + (-n : ℤ) * T, rfl⟩, ?_⟩
        dsimp only
        rw [hflow_zpow, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

/-- Equivalence between `Subgroup.zpowers g`-orbit membership along `flow p` and integer multiples
of the minimal return time `T`. -/
theorem mem_zpowers_smul_levelFlow_iff {Γ : Subgroup PSL(2, ℝ)} {F : ℂ → ℝ} {c : ℝ}
    {flow : {z : ℍ // F z = c} → ℝ → ℍ} {p : {z : ℍ // F z = c}} {T : ℝ} {g : Γ}
    (hperiod : ∀ (t₁ t₂ : ℝ) (h : Γ), flow p t₁ = h • flow p t₂ ↔
      ∃ n : ℤ, t₁ - t₂ = (n : ℝ) * T ∧ h = g ^ n)
    (t₁ t₂ : ℝ) :
    flow p t₁ ∈ (Subgroup.zpowers g : Set Γ) • ({flow p t₂} : Set ℍ) ↔
      ∃ n : ℤ, t₁ - t₂ = (n : ℝ) * T := by
  constructor
  · rintro ⟨h, hh, _, rfl, heq⟩
    obtain ⟨n, hn, -⟩ := (hperiod t₁ t₂ h).mp heq.symm
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨g ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, flow p t₂, rfl, ?_⟩
    exact ((hperiod t₁ t₂ (g ^ n)).mpr ⟨n, hn, rfl⟩).symm

end Fuchsian

end
