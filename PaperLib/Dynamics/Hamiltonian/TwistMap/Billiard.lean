module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Planar Billiard Chord-Length Generating Function and Geometric Twist Law

This module develops the chord-length generating function for planar unit-speed billiards on
`EuclideanSpace ℝ (Fin 2)`:

- The chord-length generating function `Dynamics.billiardChordGen`, unit chord vector
  `Dynamics.billiardUnitChord`, and canonical `+π/2`-rotated normal `Dynamics.billiardNormalChord`,
  together with diagonal `L`-periodicity.
- First partial derivatives in both bounce coordinates and the variational specular-reflection
  characterization (`Dynamics.deriv_billiardChordGen_sum_eq_zero_iff`).
- Second mixed partial derivative formulas via orthogonal projection, expanded inner-product
  quotient, and the negative geometric twist law `-(sin ϑ · sin ϑ') / ‖γ s' - γ s‖ < 0` on
  `(0, π)` in both differentiation orders, illustrated on the planar unit circle.

## Main declarations

- `Dynamics.billiardChordGen`, `Dynamics.billiardUnitChord`, `Dynamics.billiardNormalChord`:
  billiard chord-length generating function, unit chord vector, and canonical `+π/2` normal.
- `Dynamics.hasDerivAt_fst_billiardChordGen`, `Dynamics.hasDerivAt_snd_billiardChordGen`,
  `Dynamics.deriv_billiardChordGen_sum_eq_zero_iff`: first partials and specular reflection `iff`.
- `Dynamics.deriv_deriv_billiardChordGen_eq_orthProj`,
  `Dynamics.deriv_deriv_billiardChordGen_eq_div`,
  `Dynamics.deriv_deriv_billiardChordGen_eq_neg_sin_mul_sin_div`,
  `Dynamics.deriv_deriv_billiardChordGen_lt_zero`,
  `Dynamics.deriv_deriv_symm_billiardChordGen_eq_neg_sin_mul_sin_div`: orthogonal-projection,
  quotient, and geometric twist formulas for the mixed second partial.
- `Dynamics.exists_unitCircle_billiard_twist_witness`: explicit unit-circle twist witness.
-/

@[expose] public section

namespace Dynamics

open Filter
open scoped RealInnerProductSpace Topology

/-! ### Planar billiard chord-length generating function and geometric twist law -/

section PlanarBilliard

/-- Derivative of `t ↦ ‖f t‖` at `t` in a real inner product space when `f t ≠ 0`. -/
private lemma hasDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun u ↦ ‖f u‖) (⟪‖f t‖⁻¹ • f t, f'⟫) t := by
  have hn : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hcomp := (Real.hasStrictDerivAt_sqrt (pow_pos hn 2).ne').hasDerivAt.comp t hf.norm_sq
  have heq : ((fun x : ℝ ↦ √x) ∘ fun u ↦ ‖f u‖ ^ 2) = fun u ↦ ‖f u‖ := by
    ext u
    exact Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [Real.sqrt_sq hn.le, inner_smul_left, RCLike.conj_to_real]
  field_simp [hn.ne']

/-- The **billiard chord-length generating function** `h (s, s') = -‖γ s' - γ s‖` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def billiardChordGen (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) : ℝ :=
  -‖γ s' - γ s‖

/-- Definitional equality for `billiardChordGen`. -/
lemma billiardChordGen_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    billiardChordGen γ = fun s s' ↦ -‖γ s' - γ s‖ :=
  rfl

/-- Pointwise evaluation of `Dynamics.billiardChordGen`. -/
@[simp, grind =]
lemma billiardChordGen_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) :
    billiardChordGen γ s s' = -‖γ s' - γ s‖ :=
  rfl

/-- The **unit chord vector** `e (s, s') = ‖γ s' - γ s‖⁻¹ • (γ s' - γ s)` from `γ s` to `γ s'`. -/
noncomputable def billiardUnitChord (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖γ s' - γ s‖⁻¹ • (γ s' - γ s)

/-- Definitional equality for `billiardUnitChord`. -/
lemma billiardUnitChord_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    billiardUnitChord γ = fun s s' ↦ ‖γ s' - γ s‖⁻¹ • (γ s' - γ s) :=
  rfl

/-- Pointwise evaluation of `Dynamics.billiardUnitChord`. -/
@[simp, grind =]
lemma billiardUnitChord_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) :
    billiardUnitChord γ s s' = ‖γ s' - γ s‖⁻¹ • (γ s' - γ s) :=
  rfl

/-- Canonical `+π/2`-rotated normal `WithLp.toLp 2 ![-e₁, e₀]` to `billiardUnitChord γ s s'` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def billiardNormalChord (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(billiardUnitChord γ s s').ofLp 1, (billiardUnitChord γ s s').ofLp 0]

/-- Definitional equality for `billiardNormalChord`. -/
lemma billiardNormalChord_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s s' : ℝ) :
    billiardNormalChord γ s s' =
      WithLp.toLp 2 ![-(billiardUnitChord γ s s').ofLp 1, (billiardUnitChord γ s s').ofLp 0] :=
  rfl

/-- When `γ s ≠ γ s'`, `billiardUnitChord γ s s'` has unit Euclidean norm. -/
theorem norm_billiardUnitChord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ} (hne : γ s ≠ γ s') :
    ‖billiardUnitChord γ s s'‖ = 1 := by
  have hsub : ‖γ s' - γ s‖ ≠ 0 := (norm_sub_pos_iff.mpr hne.symm).ne'
  rw [billiardUnitChord_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hsub]

/-- **Diagonal `L`-periodicity of `billiardChordGen`.** -/
theorem billiardChordGen_add_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hper : Function.Periodic γ L) (s s' : ℝ) :
    billiardChordGen γ (s + L) (s' + L) = billiardChordGen γ s s' := by
  simp [hper s, hper s']

/-- **Diagonal `L`-periodicity of `billiardUnitChord`.** -/
theorem billiardUnitChord_add_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hper : Function.Periodic γ L) (s s' : ℝ) :
    billiardUnitChord γ (s + L) (s' + L) = billiardUnitChord γ s s' := by
  simp [hper s, hper s']

/-- **First partial derivative of `billiardChordGen` in `s`.** For `γ s ≠ γ s'` and `γ`
differentiable at `s`, `HasDerivAt (fun u ↦ billiardChordGen γ u s') ⟪deriv γ s, e (s, s')⟫ s`. -/
theorem hasDerivAt_fst_billiardChordGen {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hne : γ s ≠ γ s') :
    HasDerivAt (fun u ↦ billiardChordGen γ u s')
      (⟪deriv γ s, billiardUnitChord γ s s'⟫) s := by
  have hsub : HasDerivAt (fun u ↦ γ s' - γ u) (-deriv γ s) s :=
    hγ.hasDerivAt.const_sub (γ s')
  have hn := (hasDerivAt_norm_of_ne_zero hsub (sub_ne_zero.mpr hne.symm)).neg
  refine hn.congr_deriv ?_
  rw [inner_neg_right, neg_neg, real_inner_comm]
  rfl

/-- Generating relation `-∂_s h (s, s') = -⟪deriv γ s, billiardUnitChord γ s s'⟫`. -/
theorem neg_deriv_fst_billiardChordGen {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hne : γ s ≠ γ s') :
    -deriv (fun u ↦ billiardChordGen γ u s') s =
      -⟪deriv γ s, billiardUnitChord γ s s'⟫ := by
  rw [(hasDerivAt_fst_billiardChordGen hγ hne).deriv]

/-- **First partial derivative of `billiardChordGen` in `s'`.** For `γ s ≠ γ s'` and `γ`
differentiable at `s'`,
`HasDerivAt (fun u' ↦ billiardChordGen γ s u') (-⟪deriv γ s', e (s, s')⟫) s'`. -/
theorem hasDerivAt_snd_billiardChordGen {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ' : DifferentiableAt ℝ γ s') (hne : γ s ≠ γ s') :
    HasDerivAt (fun u' ↦ billiardChordGen γ s u')
      (-⟪deriv γ s', billiardUnitChord γ s s'⟫) s' := by
  have hsub : HasDerivAt (fun u' ↦ γ u' - γ s) (deriv γ s') s' :=
    hγ'.hasDerivAt.sub_const (γ s)
  have hn := (hasDerivAt_norm_of_ne_zero hsub (sub_ne_zero.mpr hne.symm)).neg
  refine hn.congr_deriv ?_
  rw [real_inner_comm]
  rfl

/-- Generating relation `∂_{s'} h (s, s') = -⟪deriv γ s', billiardUnitChord γ s s'⟫`. -/
theorem deriv_snd_billiardChordGen {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ' : DifferentiableAt ℝ γ s') (hne : γ s ≠ γ s') :
    deriv (fun u' ↦ billiardChordGen γ s u') s' =
      -⟪deriv γ s', billiardUnitChord γ s s'⟫ :=
  (hasDerivAt_snd_billiardChordGen hγ' hne).deriv

/-- **Variational specular reflection law.** For distinct consecutive impact points `γ s₁ ≠ γ s`
and `γ s ≠ γ s₂` with `γ` differentiable at `s`, criticality of the two-chord generating sum
`u ↦ billiardChordGen γ s₁ u + billiardChordGen γ u s₂` at `u = s` holds if and only if the
incoming and outgoing unit chords make equal tangential inner products with `deriv γ s`. -/
theorem deriv_billiardChordGen_sum_eq_zero_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₁ s s₂ : ℝ} (hγ : DifferentiableAt ℝ γ s) (hne₁ : γ s₁ ≠ γ s) (hne₂ : γ s ≠ γ s₂) :
    deriv (fun u ↦ billiardChordGen γ s₁ u + billiardChordGen γ u s₂) s = 0 ↔
      ⟪deriv γ s, billiardUnitChord γ s₁ s⟫ = ⟪deriv γ s, billiardUnitChord γ s s₂⟫ := by
  have hsum : HasDerivAt (fun u ↦ billiardChordGen γ s₁ u + billiardChordGen γ u s₂)
      (-⟪deriv γ s, billiardUnitChord γ s₁ s⟫ + ⟪deriv γ s, billiardUnitChord γ s s₂⟫) s := by
    simpa only [Pi.add_def] using
      (hasDerivAt_snd_billiardChordGen hγ hne₁).add (hasDerivAt_fst_billiardChordGen hγ hne₂)
  rw [hsum.deriv]
  constructor <;> intro h <;> linarith

/-- Derivative of `u' ↦ billiardUnitChord γ s u'` at `u' = s'` is the orthogonal projection of
`‖γ s' - γ s‖⁻¹ • deriv γ s'` perpendicular to `billiardUnitChord γ s s'`. -/
theorem hasDerivAt_snd_billiardUnitChord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ' : DifferentiableAt ℝ γ s') (hne : γ s ≠ γ s') :
    HasDerivAt (fun u' ↦ billiardUnitChord γ s u')
      (‖γ s' - γ s‖⁻¹ •
        (deriv γ s' - ⟪deriv γ s', billiardUnitChord γ s s'⟫ • billiardUnitChord γ s s')) s' := by
  set ℓ : ℝ := ‖γ s' - γ s‖
  set e : EuclideanSpace ℝ (Fin 2) := billiardUnitChord γ s s'
  have hℓ_pos : 0 < ℓ := norm_sub_pos_iff.mpr hne.symm
  have hsub : HasDerivAt (fun u' ↦ γ u' - γ s) (deriv γ s') s' :=
    hγ'.hasDerivAt.sub_const (γ s)
  have hnorm : HasDerivAt (fun u' ↦ ‖γ u' - γ s‖) (⟪e, deriv γ s'⟫) s' :=
    hasDerivAt_norm_of_ne_zero hsub (sub_ne_zero.mpr hne.symm)
  have hinv : HasDerivAt (fun u' ↦ ‖γ u' - γ s‖⁻¹) (-(⟪e, deriv γ s'⟫) / ℓ ^ 2) s' :=
    hnorm.inv hℓ_pos.ne'
  have hsmul : HasDerivAt (fun u' ↦ ‖γ u' - γ s‖⁻¹ • (γ u' - γ s))
      (ℓ⁻¹ • deriv γ s' + (-(⟪e, deriv γ s'⟫) / ℓ ^ 2) • (γ s' - γ s)) s' :=
    (hinv.smul hsub).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hsmul.congr_deriv ?_
  have hvec : γ s' - γ s = ℓ • e := by
    dsimp only [e]
    rw [billiardUnitChord_apply, smul_smul, mul_inv_cancel₀ hℓ_pos.ne', one_smul]
  rw [hvec, smul_smul]
  have hcoeff : -(⟪e, deriv γ s'⟫) / ℓ ^ 2 * ℓ = -(ℓ⁻¹ * ⟪deriv γ s', e⟫) := by
    rw [real_inner_comm e (deriv γ s')]
    field_simp [hℓ_pos.ne']
  rw [hcoeff, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]

/-- **Orthogonal-projection formula for the billiard mixed partial.** For `γ s ≠ γ s'` with `γ`
differentiable at `s` and `s'`,
`∂_{s'} ∂_s h (s, s') = ‖γ s' - γ s‖⁻¹ · ⟪γ' s - ⟪γ' s, e⟫ e, γ' s' - ⟪γ' s', e⟫ e⟫`. -/
theorem deriv_deriv_billiardChordGen_eq_orthProj {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hγ' : DifferentiableAt ℝ γ s') (hne : γ s ≠ γ s') :
    deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) s' =
      ‖γ s' - γ s‖⁻¹ *
        ⟪deriv γ s - ⟪deriv γ s, billiardUnitChord γ s s'⟫ • billiardUnitChord γ s s',
          deriv γ s' - ⟪deriv γ s', billiardUnitChord γ s s'⟫ • billiardUnitChord γ s s'⟫ := by
  set e : EuclideanSpace ℝ (Fin 2) := billiardUnitChord γ s s'
  have hev_ne : ∀ᶠ u' : ℝ in 𝓝 s', γ s ≠ γ u' := by
    have hc : Tendsto γ (𝓝 s') (𝓝 (γ s')) := hγ'.continuousAt.tendsto
    exact hc.eventually (isOpen_ne.mem_nhds hne.symm) |>.mono fun _ hu' ↦ hu'.symm
  have hev_eq : (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) =ᶠ[𝓝 s']
      fun u' ↦ ⟪deriv γ s, billiardUnitChord γ s u'⟫ :=
    hev_ne.mono fun u' hu' ↦ (hasDerivAt_fst_billiardChordGen hγ hu').deriv
  have hd_inner : HasDerivAt (fun u' ↦ ⟪deriv γ s, billiardUnitChord γ s u'⟫)
      (⟪deriv γ s, ‖γ s' - γ s‖⁻¹ • (deriv γ s' - ⟪deriv γ s', e⟫ • e)⟫) s' := by
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const s' (deriv γ s)).inner ℝ (hasDerivAt_snd_billiardUnitChord hγ' hne)
  rw [(hd_inner.congr_of_eventuallyEq hev_eq).deriv, inner_smul_right]
  congr 1
  have hee : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_billiardUnitChord hne, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, RCLike.conj_to_real, hee, real_inner_comm e (deriv γ s')]
  ring

/-- **Expanded quotient formula for the billiard mixed partial.** For `γ s ≠ γ s'` with `γ`
differentiable at `s` and `s'`,
`∂₂ (∂₁ h) (s, s') = (⟪γ' s, γ' s'⟫ - ⟪γ' s, e⟫ · ⟪γ' s', e⟫) / ‖γ s' - γ s‖`. -/
theorem deriv_deriv_billiardChordGen_eq_div {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hγ' : DifferentiableAt ℝ γ s') (hne : γ s ≠ γ s') :
    deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) s' =
      (⟪deriv γ s, deriv γ s'⟫ -
        ⟪deriv γ s, billiardUnitChord γ s s'⟫ * ⟪deriv γ s', billiardUnitChord γ s s'⟫) /
        ‖γ s' - γ s‖ := by
  set e : EuclideanSpace ℝ (Fin 2) := billiardUnitChord γ s s'
  have hee : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_billiardUnitChord hne, one_pow]
  rw [deriv_deriv_billiardChordGen_eq_orthProj hγ hγ' hne, div_eq_inv_mul]
  congr 1
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, RCLike.conj_to_real, hee, real_inner_comm e (deriv γ s')]
  ring

/-- **Planar billiard chord twist formula.** Let `γ : ℝ → EuclideanSpace ℝ (Fin 2)` have unit speed
at `s, s'` (`γ s ≠ γ s'`), and let `ϑ, ϑ' ∈ (0, π)` satisfy `⟪deriv γ s, e⟫ = cos ϑ` and
`⟪deriv γ s', e⟫ = cos ϑ'` with `deriv γ s` and `deriv γ s'` on opposite sides of the chord `e`
(`⟪deriv γ s, billiardNormalChord γ s s'⟫ * ⟪deriv γ s', billiardNormalChord γ s s'⟫ ≤ 0`). Then
`deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) s'` equals
`-(sin ϑ · sin ϑ') / ‖γ s' - γ s‖`. -/
theorem deriv_deriv_billiardChordGen_eq_neg_sin_mul_sin_div
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' ϑ ϑ' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hγ' : DifferentiableAt ℝ γ s')
    (hunit_s : ‖deriv γ s‖ = 1) (hunit_s' : ‖deriv γ s'‖ = 1)
    (hne : γ s ≠ γ s')
    (hϑ : ϑ ∈ Set.Ioo 0 Real.pi) (hϑ' : ϑ' ∈ Set.Ioo 0 Real.pi)
    (hcos : ⟪deriv γ s, billiardUnitChord γ s s'⟫ = Real.cos ϑ)
    (hcos' : ⟪deriv γ s', billiardUnitChord γ s s'⟫ = Real.cos ϑ')
    (hside : ⟪deriv γ s, billiardNormalChord γ s s'⟫ *
      ⟪deriv γ s', billiardNormalChord γ s s'⟫ ≤ 0) :
    deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) s' =
      -(Real.sin ϑ * Real.sin ϑ') / ‖γ s' - γ s‖ := by
  set e : EuclideanSpace ℝ (Fin 2) := billiardUnitChord γ s s'
  set n : EuclideanSpace ℝ (Fin 2) := billiardNormalChord γ s s'
  have he : ‖e‖ = 1 := norm_billiardUnitChord hne
  have he_sq : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    exact h1
  have hn_sq : ⟪n, n⟫ = 1 := by
    simp only [n, billiardNormalChord_def, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    linear_combination he_sq
  have hparseval : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
      ⟪v, e⟫ ^ 2 + ⟪v, n⟫ ^ 2 = 1 := by
    intro v hv
    have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
      exact h1
    simp only [n, billiardNormalChord_def, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    linear_combination (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * he_sq + hv_sq
  have hproj : ∀ v : EuclideanSpace ℝ (Fin 2), v - ⟪v, e⟫ • e = ⟪v, n⟫ • n := by
    intro v
    ext i
    fin_cases i
    · change (v - ⟪v, e⟫ • e).ofLp 0 = (⟪v, n⟫ • n).ofLp 0
      simp only [n, e, billiardNormalChord_def, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      dsimp only [e] at he_sq
      linear_combination -(v.ofLp 0) * he_sq
    · change (v - ⟪v, e⟫ • e).ofLp 1 = (⟪v, n⟫ • n).ofLp 1
      simp only [n, e, billiardNormalChord_def, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      dsimp only [e] at he_sq
      linear_combination -(v.ofLp 1) * he_sq
  have habs_s : |⟪deriv γ s, n⟫| = Real.sin ϑ := by
    have hsq : ⟪deriv γ s, n⟫ ^ 2 = Real.sin ϑ ^ 2 := by
      have hp := hparseval (deriv γ s) hunit_s
      have hsc := Real.sin_sq_add_cos_sq ϑ
      rw [hcos] at hp
      linarith
    rw [← sq_abs] at hsq
    have habs_eq := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
    rwa [abs_abs, abs_of_pos (Real.sin_pos_of_mem_Ioo hϑ)] at habs_eq
  have habs_s' : |⟪deriv γ s', n⟫| = Real.sin ϑ' := by
    have hsq : ⟪deriv γ s', n⟫ ^ 2 = Real.sin ϑ' ^ 2 := by
      have hp := hparseval (deriv γ s') hunit_s'
      have hsc := Real.sin_sq_add_cos_sq ϑ'
      rw [hcos'] at hp
      linarith
    rw [← sq_abs] at hsq
    have habs_eq := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
    rwa [abs_abs, abs_of_pos (Real.sin_pos_of_mem_Ioo hϑ')] at habs_eq
  have hprod : ⟪deriv γ s, n⟫ * ⟪deriv γ s', n⟫ = -(Real.sin ϑ * Real.sin ϑ') := by
    have hneg_abs : |⟪deriv γ s, n⟫ * ⟪deriv γ s', n⟫| =
        -(⟪deriv γ s, n⟫ * ⟪deriv γ s', n⟫) := abs_of_nonpos hside
    rw [abs_mul, habs_s, habs_s'] at hneg_abs
    linarith
  rw [deriv_deriv_billiardChordGen_eq_orthProj hγ hγ' hne, hproj (deriv γ s),
    hproj (deriv γ s'), inner_smul_left, inner_smul_right, RCLike.conj_to_real, hn_sq, mul_one,
    div_eq_mul_inv, ← hprod]
  ring

/-- **Strict negativity of the planar billiard mixed partial**
(`-(sin ϑ · sin ϑ') / ‖γ s' - γ s‖ < 0`) for interior chord angles `ϑ, ϑ' ∈ (0, π)` and
`γ s ≠ γ s'`. -/
theorem deriv_deriv_billiardChordGen_lt_zero
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' ϑ ϑ' : ℝ}
    (hne : γ s ≠ γ s') (hϑ : ϑ ∈ Set.Ioo 0 Real.pi) (hϑ' : ϑ' ∈ Set.Ioo 0 Real.pi) :
    -(Real.sin ϑ * Real.sin ϑ') / ‖γ s' - γ s‖ < 0 := by
  have h1 : 0 < Real.sin ϑ := Real.sin_pos_of_mem_Ioo hϑ
  have h2 : 0 < Real.sin ϑ' := Real.sin_pos_of_mem_Ioo hϑ'
  have h3 : 0 < ‖γ s' - γ s‖ := norm_sub_pos_iff.mpr hne.symm
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h1 h2)) h3

/-- For a `C²` unit-speed curve `γ`, the opposite-order mixed partial `∂_s ∂_{s'} h (s, s')`
also equals `-(sin ϑ · sin ϑ') / ‖γ s' - γ s‖`. -/
theorem deriv_deriv_symm_billiardChordGen_eq_neg_sin_mul_sin_div
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s s' ϑ ϑ' : ℝ}
    (hγ2 : ContDiff ℝ 2 γ)
    (hunit_s : ‖deriv γ s‖ = 1) (hunit_s' : ‖deriv γ s'‖ = 1)
    (hne : γ s ≠ γ s')
    (hϑ : ϑ ∈ Set.Ioo 0 Real.pi) (hϑ' : ϑ' ∈ Set.Ioo 0 Real.pi)
    (hcos : ⟪deriv γ s, billiardUnitChord γ s s'⟫ = Real.cos ϑ)
    (hcos' : ⟪deriv γ s', billiardUnitChord γ s s'⟫ = Real.cos ϑ')
    (hside : ⟪deriv γ s, billiardNormalChord γ s s'⟫ *
      ⟪deriv γ s', billiardNormalChord γ s s'⟫ ≤ 0) :
    deriv (fun u ↦ deriv (fun u' ↦ billiardChordGen γ u u') s') s =
      -(Real.sin ϑ * Real.sin ϑ') / ‖γ s' - γ s‖ := by
  set H : ℝ × ℝ → ℝ := Function.uncurry (billiardChordGen γ)
  have hγ_diff : Differentiable ℝ γ := hγ2.differentiable two_ne_zero
  have hdiff_sub : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ γ p.2 - γ p.1) (s, s') :=
    (hγ2.contDiffAt.comp (s, s') contDiffAt_snd).sub
      (hγ2.contDiffAt.comp (s, s') contDiffAt_fst)
  have hH2_at : ContDiffAt ℝ 2 H (s, s') :=
    (hdiff_sub.norm ℝ (sub_ne_zero.mpr hne.symm)).neg
  have hopen : IsOpen {p : ℝ × ℝ | γ p.1 ≠ γ p.2} :=
    isOpen_ne_fun (hγ_diff.continuous.comp continuous_fst)
      (hγ_diff.continuous.comp continuous_snd)
  have hev_Hdiff : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, s'), DifferentiableAt ℝ H p := by
    filter_upwards [hopen.mem_nhds hne] with p hp
    have hsub_p : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ γ q.2 - γ q.1) p :=
      (hγ2.contDiffAt.comp p contDiffAt_snd).sub (hγ2.contDiffAt.comp p contDiffAt_fst)
    exact ((hsub_p.norm ℝ (sub_ne_zero.mpr hp.symm)).neg).differentiableAt two_ne_zero
  have hdH : DifferentiableAt ℝ (fderiv ℝ H) (s, s') :=
    (hH2_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev_u : (fun u ↦ deriv (fun u' ↦ billiardChordGen γ u u') s') =ᶠ[𝓝 s]
      fun u ↦ fderiv ℝ H (u, s') (0, 1) := by
    have ht : Tendsto (fun u : ℝ ↦ (u, s')) (𝓝 s) (𝓝 (s, s')) :=
      (continuous_id.prodMk continuous_const).tendsto s
    filter_upwards [ht.eventually hev_Hdiff] with u hu
    exact (TauCeti.hasDerivAt_slice_right hu).deriv
  have hev_u' : (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) =ᶠ[𝓝 s']
      fun u' ↦ fderiv ℝ H (s, u') (1, 0) := by
    have ht : Tendsto (fun u' : ℝ ↦ (s, u')) (𝓝 s') (𝓝 (s, s')) :=
      (continuous_const.prodMk continuous_id).tendsto s'
    filter_upwards [ht.eventually hev_Hdiff] with u' hu'
    exact (TauCeti.hasDerivAt_slice_left hu').deriv
  have hd_left : deriv (fun u ↦ deriv (fun u' ↦ billiardChordGen γ u u') s') s =
      fderiv ℝ (fderiv ℝ H) (s, s') (1, 0) (0, 1) := by
    rw [hev_u.deriv_eq]
    exact (TauCeti.hasDerivAt_fderiv_apply_fst hdH (0, 1)).deriv
  have hd_right : deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') s) s' =
      fderiv ℝ (fderiv ℝ H) (s, s') (0, 1) (1, 0) := by
    rw [hev_u'.deriv_eq]
    exact (TauCeti.hasDerivAt_fderiv_apply_snd hdH (1, 0)).deriv
  have hsym : fderiv ℝ (fderiv ℝ H) (s, s') (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ H) (s, s') (0, 1) (1, 0) :=
    (hH2_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  rw [hd_left, hsym, ← hd_right,
    deriv_deriv_billiardChordGen_eq_neg_sin_mul_sin_div (hγ_diff s) (hγ_diff s')
      hunit_s hunit_s' hne hϑ hϑ' hcos hcos' hside]

/-- **Non-vacuity witness on the planar unit circle.** The `2π`-periodic `C²` unit-speed circle
`γ (s) = (cos s, sin s)` satisfies all hypotheses of the planar billiard twist theorem along the
antipodal diameter `(s, s') = (0, π)` with `ϑ = ϑ' = π / 2 ∈ (0, π)` and mixed partial
`-1 / 2 < 0`. -/
theorem exists_unitCircle_billiard_twist_witness :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ),
      0 < L ∧ ContDiff ℝ 2 γ ∧ Function.Periodic γ L ∧ (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
        γ 0 ≠ γ Real.pi ∧
        deriv (fun u' ↦ deriv (fun u ↦ billiardChordGen γ u u') 0) Real.pi = -1 / 2 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [γ] using Real.contDiff_cos
    · simpa [γ] using Real.contDiff_sin
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun s ↦ by
    ext i
    fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hγ_deriv : ∀ s : ℝ, deriv γ s = WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
    intro s
    have hd : HasStrictFDerivAt γ
        (ContinuousLinearMap.toSpanSingleton ℝ
          (WithLp.toLp 2 ![-Real.sin s, Real.cos s])) s := by
      rw [hasStrictFDerivAt_euclidean]
      intro i
      fin_cases i
      · refine (Real.hasStrictDerivAt_cos s).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
      · refine (Real.hasStrictDerivAt_sin s).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext_ring
        simp
    simpa using hd.hasFDerivAt.hasDerivAt.deriv
  have hγ_unit : ∀ s : ℝ, ‖deriv γ s‖ = 1 := fun s ↦ by
    rw [hγ_deriv s, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hsub : γ Real.pi - γ 0 = WithLp.toLp 2 ![-2, 0] := by
    ext i
    (fin_cases i <;> simp [γ]); norm_num
  have hnorm_sub : ‖γ Real.pi - γ 0‖ = 2 := by
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    rw [show |-2| ^ 2 + |(0 : ℝ)| ^ 2 = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hne : γ 0 ≠ γ Real.pi := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_sub
    norm_num at hnorm_sub
  have he : billiardUnitChord γ 0 Real.pi = WithLp.toLp 2 ![-1, 0] := by
    rw [billiardUnitChord_apply, hnorm_sub, hsub]
    ext i
    fin_cases i <;> simp
  have hn : billiardNormalChord γ 0 Real.pi = WithLp.toLp 2 ![0, -1] := by
    rw [billiardNormalChord_def, he]
    ext i
    fin_cases i <;> simp
  have hpi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos0 : ⟪deriv γ 0, billiardUnitChord γ 0 Real.pi⟫ = Real.cos (Real.pi / 2) := by
    rw [hγ_deriv 0, he, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Real.cos_pi_div_two]
  have hcos_pi : ⟪deriv γ Real.pi, billiardUnitChord γ 0 Real.pi⟫ = Real.cos (Real.pi / 2) := by
    rw [hγ_deriv Real.pi, he, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Real.cos_pi_div_two]
  have hside : ⟪deriv γ 0, billiardNormalChord γ 0 Real.pi⟫ *
      ⟪deriv γ Real.pi, billiardNormalChord γ 0 Real.pi⟫ ≤ 0 := by
    rw [hγ_deriv 0, hγ_deriv Real.pi, hn, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hdiff : Differentiable ℝ γ := hγ_cd.differentiable two_ne_zero
  have hval := deriv_deriv_billiardChordGen_eq_neg_sin_mul_sin_div (hdiff 0) (hdiff Real.pi)
    (hγ_unit 0) (hγ_unit Real.pi) hne hpi2 hpi2 hcos0 hcos_pi hside
  rw [Real.sin_pi_div_two, hnorm_sub] at hval
  refine ⟨γ, 2 * Real.pi, Real.two_pi_pos, hγ_cd, hγ_per, hγ_unit, hne, ?_⟩
  linarith

end PlanarBilliard

end Dynamics
