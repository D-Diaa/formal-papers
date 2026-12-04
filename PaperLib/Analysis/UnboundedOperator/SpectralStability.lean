/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum

/-!
# Right-Half-Plane Spectral Stability and Instability for Unbounded Operators

This module develops right-half-plane spectral stability and instability predicates for partial
linear operators `T : H →ₗ.[ℂ] H` on complex inner product and Hilbert spaces under standard
Lean axioms.

Under the decay/dissipative modal ansatz `u(t) = e^{-λ t} ψ` for the linear evolution equation
`∂_t u = -T u` (corresponding to the eigenvalue equation `T ψ = λ ψ`), exponential growth is
excluded when every spectral point `z ∈ T.spectrum` lies in the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`, while any spectral point in the open left half-plane `z.re < 0` produces an
exponentially growing mode. In contrast to real-line spectral stability (`T.spectrum ⊆ [0, ∞)`),
the closed right half-plane criterion accommodates skew-adjoint oscillatory operators whose
spectrum lies on `iℝ` as well as non-self-adjoint dissipative operators with complex spectrum, and
captures complex unstable eigenvalues with `z.re < 0` and `z.im ≠ 0`. For self-adjoint operators
on a complex Hilbert space, both predicates reduce to their real-line counterparts.

## Main definitions

* `PaperLib.LinearPMap.IsRightHalfPlaneSpectrallyStable`: every point `z ∈ T.spectrum` satisfies
  `0 ≤ z.re`.
* `PaperLib.LinearPMap.IsRightHalfPlaneSpectrallyUnstable`: there exists `z ∈ T.spectrum` with
  `z.re < 0`.

## Main results

* `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyStable_iff`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyUnstable_iff`: `@[grind =]` characterizations.
* `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyUnstable_iff_not_stable`,
  `PaperLib.LinearPMap.IsRightHalfPlaneSpectrallyStable.not_unstable`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyStable_iff_not_unstable`: dichotomy and mutual
  exclusivity.
* `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyStable_unitaryConj_iff`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyUnstable_unitaryConj_iff`: invariance under
  unitary conjugation.
* `PaperLib.LinearPMap.mem_spectrum_neg_iff`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyStable_neg_iff`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyUnstable_neg_iff`: sign-flip correspondence
  between generators `∂_t u = A u` and `∂_t u = -T u`.
* `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyStable_iff_spectrum_subset_ofReal_Ici`,
  `PaperLib.LinearPMap.isRightHalfPlaneSpectrallyUnstable_iff_exists_neg_ofReal`: equivalence with
  real-line spectral stability and negative-real-eigenvalue instability for self-adjoint operators.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer (2000), DOI `10.1007/b97696`.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser (1993),
  DOI `10.1007/978-3-0348-8570-6`.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012),
  DOI `10.1007/978-94-007-4753-1`.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980),
  DOI `10.1007/978-1-4612-6027-1`.
* M. Sh. Birman and M. Z. Solomjak, *Spectral Theory of Self-Adjoint Operators in Hilbert Space*,
  Springer (1987), DOI `10.1007/978-94-009-4586-9`.
-/

public section

noncomputable section

open scoped LinearPMap

namespace PaperLib.LinearPMap

/-! ### Definitions, characterizations, and dichotomy -/

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Under the decay/dissipative sign convention `u(t) = e^{-λ t} ψ` (evolution `∂_t u = -T u`,
eigenvalue equation `T ψ = λ ψ`), a partial linear operator `T : H →ₗ.[ℂ] H` is
*right-half-plane spectrally stable* if every spectral point `z ∈ T.spectrum` lies in the closed
right half-plane `{z : ℂ | 0 ≤ z.re}`, so no exponentially growing modes exist. This accepts
skew-adjoint/oscillatory operators whose spectrum lies on `iℝ`, and reduces to
`T.spectrum ⊆ [0, ∞)` when `T` is self-adjoint on a complete Hilbert space. -/
def IsRightHalfPlaneSpectrallyStable (T : H →ₗ.[ℂ] H) : Prop :=
  ∀ z ∈ T.spectrum, 0 ≤ z.re

/-- Under the decay/dissipative sign convention `u(t) = e^{-λ t} ψ` (evolution `∂_t u = -T u`,
eigenvalue equation `T ψ = λ ψ`), a partial linear operator `T : H →ₗ.[ℂ] H` is
*right-half-plane spectrally unstable* if there exists a spectral point `z ∈ T.spectrum` in the
open left half-plane `z.re < 0` (including complex spectral points with `z.re < 0`, not only
negative real ones). -/
def IsRightHalfPlaneSpectrallyUnstable (T : H →ₗ.[ℂ] H) : Prop :=
  ∃ z ∈ T.spectrum, z.re < 0

/-- Characterization of `IsRightHalfPlaneSpectrallyStable`. -/
@[grind =]
theorem isRightHalfPlaneSpectrallyStable_iff (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyStable T ↔ ∀ z ∈ T.spectrum, 0 ≤ z.re := Iff.rfl

/-- Characterization of `IsRightHalfPlaneSpectrallyUnstable`. -/
@[grind =]
theorem isRightHalfPlaneSpectrallyUnstable_iff (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyUnstable T ↔ ∃ z ∈ T.spectrum, z.re < 0 := Iff.rfl

/-- Right-half-plane spectral instability is the negation of right-half-plane spectral stability. -/
theorem isRightHalfPlaneSpectrallyUnstable_iff_not_stable (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyUnstable T ↔ ¬ IsRightHalfPlaneSpectrallyStable T := by
  simp only [isRightHalfPlaneSpectrallyUnstable_iff, isRightHalfPlaneSpectrallyStable_iff]
  push Not
  rfl

/-- Right-half-plane spectral stability and instability are mutually exclusive. -/
theorem IsRightHalfPlaneSpectrallyStable.not_unstable {T : H →ₗ.[ℂ] H}
    (hstab : IsRightHalfPlaneSpectrallyStable T) :
    ¬ IsRightHalfPlaneSpectrallyUnstable T :=
  fun hunst ↦ ((isRightHalfPlaneSpectrallyUnstable_iff_not_stable T).mp hunst) hstab

/-- Right-half-plane spectral stability is the negation of right-half-plane spectral instability. -/
theorem isRightHalfPlaneSpectrallyStable_iff_not_unstable (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyStable T ↔ ¬ IsRightHalfPlaneSpectrallyUnstable T := by
  rw [isRightHalfPlaneSpectrallyUnstable_iff_not_stable, not_not]

/-! ### Unitary conjugation invariance -/

section Unitary

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Right-half-plane spectral stability is invariant under unitary conjugation. -/
theorem isRightHalfPlaneSpectrallyStable_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H')
    (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyStable (_root_.LinearPMap.unitaryConj U T) ↔
      IsRightHalfPlaneSpectrallyStable T := by
  simp only [isRightHalfPlaneSpectrallyStable_iff, _root_.LinearPMap.spectrum_unitaryConj]

/-- Right-half-plane spectral instability is invariant under unitary conjugation. -/
theorem isRightHalfPlaneSpectrallyUnstable_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H')
    (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyUnstable (_root_.LinearPMap.unitaryConj U T) ↔
      IsRightHalfPlaneSpectrallyUnstable T := by
  simp only [isRightHalfPlaneSpectrallyUnstable_iff, _root_.LinearPMap.spectrum_unitaryConj]

end Unitary

/-! ### Sign-flip and generator correspondence -/

private lemma isResolventAt_neg_of {T : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (h : (-T).IsResolventAt z R) : T.IsResolventAt (-z) (-R) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hy : R y ∈ (-T).domain := h.mem_domain y
    rw [_root_.LinearPMap.neg_domain] at hy
    simp only [_root_.neg_apply, Submodule.neg_mem_iff]
    exact hy
  · have hdom : R y ∈ (-T).domain := h.mem_domain y
    have hdom' : R y ∈ T.domain := by rwa [_root_.LinearPMap.neg_domain] at hdom
    have hy := h.smul_sub_apply y
    rw [_root_.LinearPMap.neg_apply, sub_neg_eq_add] at hy
    let u : T.domain := ⟨R y, hdom'⟩
    have hmap : T (-u) = -T u := T.map_neg u
    simp only [_root_.neg_apply, neg_smul, smul_neg]
    have hsub : (⟨-R y, (Submodule.neg_mem_iff T.domain).mpr hdom'⟩ : T.domain) = -u := rfl
    rw [hsub, hmap]
    calc -(-(z • R y)) - -T u = z • R y + T u := by module
      _ = y := hy
  · have hdomx : (x : H) ∈ (-T).domain := by rw [_root_.LinearPMap.neg_domain]; exact x.2
    have hx := h.apply_smul_sub ⟨(x : H), hdomx⟩
    rw [_root_.LinearPMap.neg_apply, sub_neg_eq_add] at hx
    simp only [_root_.neg_apply, neg_smul]
    rw [show -(z • (x : H)) - T x = -(z • (x : H) + T x) by module, map_neg]
    have hx' : R (z • (x : H) + T x) = (x : H) := by simpa only [Subtype.coe_eta] using hx
    rw [hx', neg_neg]

private lemma neg_neg_linearPMap (T : H →ₗ.[ℂ] H) : -(-T) = T := by
  ext x
  · simp only [_root_.LinearPMap.neg_domain]
  · simp only [_root_.LinearPMap.neg_apply, neg_neg]

/-- Spectral negation correspondence: `z ∈ (-T).spectrum` if and only if `-z ∈ T.spectrum`. -/
theorem mem_spectrum_neg_iff (T : H →ₗ.[ℂ] H) (z : ℂ) : z ∈ (-T).spectrum ↔ -z ∈ T.spectrum := by
  simp only [_root_.LinearPMap.mem_spectrum_iff, _root_.LinearPMap.mem_resolventSet_iff]
  refine not_congr ⟨fun ⟨R, hR⟩ ↦ ⟨-R, isResolventAt_neg_of hR⟩, fun ⟨R, hR⟩ ↦ ⟨-R, ?_⟩⟩
  have h1 := @isResolventAt_neg_of H _ _ (-T) (-z) R
  rw [neg_neg_linearPMap, neg_neg] at h1
  exact h1 hR

/-- Sign-flip generator correspondence for stability: `-T` is right-half-plane spectrally stable
(corresponding to `∂_t u = T u` with `u(t) = e^{μ t} ψ`) if and only if every `z ∈ T.spectrum`
satisfies `z.re ≤ 0`. -/
theorem isRightHalfPlaneSpectrallyStable_neg_iff (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyStable (-T) ↔ ∀ z ∈ T.spectrum, z.re ≤ 0 := by
  simp only [isRightHalfPlaneSpectrallyStable_iff, mem_spectrum_neg_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h' := h (-z) (by simpa only [neg_neg] using hz)
    simp only [Complex.neg_re] at h'
    linarith
  · have h' := h (-z) hz
    simp only [Complex.neg_re] at h'
    linarith

/-- Sign-flip generator correspondence for instability: `-T` is right-half-plane spectrally unstable
(corresponding to `∂_t u = T u` with `u(t) = e^{μ t} ψ`) if and only if there exists
`z ∈ T.spectrum` with `0 < z.re`. -/
theorem isRightHalfPlaneSpectrallyUnstable_neg_iff (T : H →ₗ.[ℂ] H) :
    IsRightHalfPlaneSpectrallyUnstable (-T) ↔ ∃ z ∈ T.spectrum, 0 < z.re := by
  simp only [isRightHalfPlaneSpectrallyUnstable_iff, mem_spectrum_neg_iff]
  refine ⟨fun ⟨z, hz, hre⟩ ↦ ⟨-z, hz, ?_⟩, fun ⟨z, hz, hre⟩ ↦ ⟨-z, ?_, ?_⟩⟩
  · simp only [Complex.neg_re]; linarith
  · simpa only [neg_neg] using hz
  · simp only [Complex.neg_re]; linarith

/-! ### Self-adjoint specialization -/

/-- On a complete complex Hilbert space, a self-adjoint operator `T` is right-half-plane spectrally
stable if and only if `T.spectrum ⊆ [0, ∞)` in `ℂ`. -/
theorem isRightHalfPlaneSpectrallyStable_iff_spectrum_subset_ofReal_Ici [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    IsRightHalfPlaneSpectrallyStable T ↔ T.spectrum ⊆ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  refine ⟨fun hstab z hz ↦ ?_, fun hsub z hz ↦ ?_⟩
  · have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz
    exact ⟨z.re, hstab z hz, Complex.ext rfl him.symm⟩
  · obtain ⟨r, hr, rfl⟩ := hsub hz
    exact hr

/-- On a complete complex Hilbert space, a self-adjoint operator `T` is right-half-plane spectrally
unstable if and only if `T.spectrum` contains a strictly negative real scalar `r < 0`. -/
theorem isRightHalfPlaneSpectrallyUnstable_iff_exists_neg_ofReal [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    IsRightHalfPlaneSpectrallyUnstable T ↔ ∃ r : ℝ, r < 0 ∧ (r : ℂ) ∈ T.spectrum := by
  refine ⟨fun ⟨z, hz, hre⟩ ↦ ?_, fun ⟨r, hr, hmem⟩ ↦ ?_⟩
  · have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz
    have hxeq : (z.re : ℂ) = z := Complex.ext rfl him.symm
    exact ⟨z.re, hre, by rwa [hxeq]⟩
  · exact ⟨(r : ℂ), hmem, by simpa only [Complex.ofReal_re] using hr⟩

end Core

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem spectrum_smul_id_toPMap (c : ℂ) :
    ((c • LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤).spectrum = {c} := by
  let T : ℂ →ₗ.[ℂ] ℂ := (c • LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
  ext z
  simp only [Set.mem_singleton_iff, _root_.LinearPMap.mem_spectrum_iff,
    _root_.LinearPMap.mem_resolventSet_iff]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    refine ⟨(z - c)⁻¹ • (1 : ℂ →L[ℂ] ℂ), ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩⟩
    · have hzc : z - c ≠ 0 := sub_ne_zero.mpr hne
      change z * ((z - c)⁻¹ * y) - c * ((z - c)⁻¹ * y) = y
      calc z * ((z - c)⁻¹ * y) - c * ((z - c)⁻¹ * y)
          = ((z - c) * (z - c)⁻¹) * y := by ring
        _ = y := by rw [mul_inv_cancel₀ hzc, one_mul]
    · have hzc : z - c ≠ 0 := sub_ne_zero.mpr hne
      change (z - c)⁻¹ * (z * (x : ℂ) - c * (x : ℂ)) = (x : ℂ)
      calc (z - c)⁻¹ * (z * (x : ℂ) - c * (x : ℂ))
          = ((z - c)⁻¹ * (z - c)) * (x : ℂ) := by ring
        _ = (x : ℂ) := by rw [inv_mul_cancel₀ hzc, one_mul]
  · rintro hzc ⟨R, hR⟩
    rw [hzc] at hR
    have hx := hR.apply_smul_sub ⟨(1 : ℂ), Submodule.mem_top⟩
    have hzero : c • (1 : ℂ) - T ⟨(1 : ℂ), Submodule.mem_top⟩ = 0 := by
      change c • (1 : ℂ) - c • (1 : ℂ) = 0
      exact sub_self _
    rw [hzero, map_zero] at hx
    exact one_ne_zero hx.symm

private theorem isRightHalfPlaneSpectrallyStable_I_smul_id_and_not_subset_ofReal_Ici :
    let T : ℂ →ₗ.[ℂ] ℂ := (Complex.I • LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
    IsRightHalfPlaneSpectrallyStable T ∧
      ¬ (T.spectrum ⊆ Complex.ofReal '' Set.Ici (0 : ℝ)) := by
  intro T
  have hspec : T.spectrum = {Complex.I} := spectrum_smul_id_toPMap Complex.I
  refine ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [hspec, Set.mem_singleton_iff] at hz
    subst hz
    simp only [Complex.I_re, le_refl]
  · obtain ⟨r, _, hr⟩ := hsub (by rw [hspec, Set.mem_singleton_iff] : Complex.I ∈ T.spectrum)
    have him := congr_arg Complex.im hr
    simp only [Complex.ofReal_im, Complex.I_im, zero_ne_one] at him

private theorem
    isRightHalfPlaneSpectrallyUnstable_neg_one_add_I_smul_id_and_not_exists_neg_ofReal :
    let T : ℂ →ₗ.[ℂ] ℂ := ((-1 + Complex.I) • LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
    IsRightHalfPlaneSpectrallyUnstable T ∧ ¬ (∃ r : ℝ, r < 0 ∧ (r : ℂ) ∈ T.spectrum) := by
  intro T
  have hspec : T.spectrum = {-1 + Complex.I} := spectrum_smul_id_toPMap (-1 + Complex.I)
  refine ⟨⟨-1 + Complex.I, by rw [hspec, Set.mem_singleton_iff], ?_⟩, ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, add_zero]
    norm_num
  · rintro ⟨r, _, hmem⟩
    rw [hspec, Set.mem_singleton_iff] at hmem
    have him := congr_arg Complex.im hmem
    simp only [Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.I_im, zero_add, zero_ne_one] at him

end Witnesses

end PaperLib.LinearPMap

end
