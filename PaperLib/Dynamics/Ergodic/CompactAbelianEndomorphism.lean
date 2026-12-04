/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Complex Character Hilbert Bases and Ergodicity of Compact Abelian Group Endomorphisms

This module constructs the complex character Hilbert basis of `L²(G, μ; ℂ)` for an arbitrary
compact topological abelian group `G` (without second countability) and proves Walters'
characterization of ergodicity for continuous surjective endomorphisms of compact abelian groups
under standard Lean axioms.

1. **Complex character Hilbert basis of `L²(G, μ; ℂ)`**:
   - Multiplicative: `PaperLib.PontryaginDual.charToLp`,
     `PaperLib.PontryaginDual.orthonormal_charToLp`, and `PaperLib.PontryaginDual.charHilbertBasis`
     indexed by `PontryaginDual G`, proved complete via `TauCeti.stdPeterWeylBasis ℂ G` and
     Schur's lemma (`ContRepresentation.exists_eq_smul_one_of_isIrreducible`).
   - Additive: `PaperLib.PontryaginDual.addCharToLp`,
     `PaperLib.PontryaginDual.orthonormal_addCharToLp`, and
     `PaperLib.PontryaginDual.addCharHilbertBasis` indexed by `PontryaginDual (Multiplicative G)`.
2. **Automatic Haar-measure preservation**:
   Continuous surjective endomorphisms `τ : G →* G` (`τ : G →+ G`) on compact topological groups
   automatically preserve every Haar probability measure via `MonoidHom.measurePreserving` and
   `AddMonoidHom.measurePreserving`.
3. **Walters' ergodicity criterion**:
   - `PaperLib.MonoidHom.ergodic_iff_no_periodic_character` and
     `PaperLib.ContinuousMonoidHom.ergodic_iff_no_periodic_character`: a continuous surjective
     endomorphism `τ` of a compact abelian group is ergodic with respect to Haar probability
     measure `μ` if and only if no nontrivial character `χ` has a periodic orbit under `τ`
     (equivalently, under the dual map `PontryaginDual.map τ`).
   - `PaperLib.AddMonoidHom.ergodic_iff_no_periodic_character` and
     `PaperLib.ContinuousAddMonoidHom.ergodic_iff_no_periodic_character`: the additive
     counterparts.
   - `PaperLib.MonoidHom.ergodic_iterate_iff` and `PaperLib.AddMonoidHom.ergodic_iterate_iff`:
     every ergodic compact abelian group endomorphism is totally ergodic.
4. **`[Nontrivial]` non-vacuity and separation witnesses**:
   - `PaperLib.AddMonoidHom.ergodic_nsmul_addCircle`: multiplication by `q ≥ 2` on `AddCircle T`
     is ergodic (in particular, doubling `x ↦ 2 • x` on `AddCircle (1 : ℝ)`).
   - `PaperLib.AddMonoidHom.not_ergodic_id_addCircle`,
     `PaperLib.AddMonoidHom.not_ergodic_neg_addCircle`: the identity and negation on
     `AddCircle (1 : ℝ)` are not ergodic.
   - `PaperLib.AddMonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not`,
     `PaperLib.MonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not`: bundled `[Nontrivial]`
     additive and multiplicative witnesses.

## Main definitions

- `PaperLib.PontryaginDual.charToLp`, `PaperLib.PontryaginDual.charHilbertBasis`: multiplicative
  complex character embedding into `L²(G, μ; ℂ)` and the resulting Hilbert basis.
- `PaperLib.PontryaginDual.addCharToLp`, `PaperLib.PontryaginDual.addCharHilbertBasis`: additive
  complex character embedding into `L²(G, μ; ℂ)` and the resulting Hilbert basis.

## Main results

- `PaperLib.PontryaginDual.integral_coe_char_eq_ite`,
  `PaperLib.PontryaginDual.orthonormal_charToLp`,
  `PaperLib.PontryaginDual.orthogonal_span_charToLp_eq_bot`,
  `PaperLib.PontryaginDual.hasSum_charHilbertBasis`,
  `PaperLib.PontryaginDual.tsum_norm_sq_inner_charToLp`: Haar orthogonality, completeness,
  Fourier expansion, and Parseval's identity (plus additive counterparts).
- `PaperLib.MonoidHom.ergodic_iff_no_periodic_character`,
  `PaperLib.ContinuousMonoidHom.ergodic_iff_no_periodic_character`,
  `PaperLib.MonoidHom.ergodic_iterate_iff`,
  `PaperLib.AddMonoidHom.ergodic_iff_no_periodic_character`,
  `PaperLib.ContinuousAddMonoidHom.ergodic_iff_no_periodic_character`,
  `PaperLib.AddMonoidHom.ergodic_iterate_iff`: Walters' ergodicity criterion and total
  ergodicity.
- `PaperLib.AddMonoidHom.ergodic_nsmul_addCircle`,
  `PaperLib.AddMonoidHom.not_ergodic_id_addCircle`,
  `PaperLib.AddMonoidHom.not_ergodic_neg_addCircle`,
  `PaperLib.AddMonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not`,
  `PaperLib.MonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not`: circle endomorphism
  examples and `[Nontrivial]` non-vacuity witnesses.

## References

- P. Walters (1982), *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, §1.7 (Theorem 1.10), doi:10.1007/978-1-4612-5775-2, ISBN 0-387-90599-5.
- P. R. Halmos (1943), *On automorphisms of compact groups*, Bull. Amer. Math. Soc. 49, 619–624,
  doi:10.1090/S0002-9904-1943-07978-5.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib

/-! ### 1. Complex Character Hilbert Basis of `L²(G, μ; ℂ)` -/

namespace PontryaginDual

section MultiplicativeCharToLp

variable {G : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Embed a continuous circle-valued character `χ : PontryaginDual G` into `Lp ℂ 2 μ`. -/
@[expose] def charToLp (μ : Measure G) [IsFiniteMeasure μ] (χ : PontryaginDual G) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ
    ⟨fun x ↦ (χ x : ℂ), continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩

/-- Definitional unfolding of `PaperLib.PontryaginDual.charToLp`. -/
theorem charToLp_def (μ : Measure G) [IsFiniteMeasure μ] (χ : PontryaginDual G) :
    charToLp μ χ = ContinuousMap.toLp 2 μ ℂ
      ⟨fun x ↦ (χ x : ℂ), continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩ :=
  rfl

/-- Almost-everywhere evaluation of `PaperLib.PontryaginDual.charToLp`. -/
theorem coeFn_charToLp (μ : Measure G) [IsFiniteMeasure μ] (χ : PontryaginDual G) :
    (charToLp μ χ : G → ℂ) =ᵐ[μ] fun x ↦ (χ x : ℂ) :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
    ⟨fun x ↦ (χ x : ℂ), continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩

/-- Injectivity of `PaperLib.PontryaginDual.charToLp` for open-positive finite measures. -/
theorem charToLp_injective (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Function.Injective (charToLp μ) := by
  intro χ ψ h
  let f₁ : C(G, ℂ) :=
    ⟨fun x ↦ (χ x : ℂ), continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩
  let f₂ : C(G, ℂ) :=
    ⟨fun x ↦ (ψ x : ℂ), continuous_subtype_val.comp (ContinuousMapClass.map_continuous ψ)⟩
  have hcm : f₁ = f₂ := ContinuousMap.toLp_injective μ h
  exact PontryaginDual.ext fun x ↦ Circle.ext (DFunLike.congr_fun hcm x)

/-- Two characters determine equal `L²` classes under an open-positive finite measure if and only if
they are equal. -/
@[simp, grind =]
theorem charToLp_inj (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {χ ψ : PontryaginDual G} : charToLp μ χ = charToLp μ ψ ↔ χ = ψ :=
  (charToLp_injective μ).eq_iff

/-- The `L²` inner product against `PaperLib.PontryaginDual.charToLp` is the integral against the
complex conjugate of the character. -/
theorem inner_charToLp_eq_integral (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual G) (f : Lp ℂ 2 μ) :
    ⟪charToLp μ χ, f⟫_ℂ = ∫ x : G, star (χ x : ℂ) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_charToLp μ χ] with x hx
  rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]

end MultiplicativeCharToLp

section MultiplicativeBasis

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Haar orthogonality on a topological abelian group: the Haar probability integral of a
continuous character is `1` for the trivial character and `0` otherwise. -/
theorem integral_coe_char_eq_ite (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual G) :
    ∫ x : G, (χ x : ℂ) ∂μ = by classical exact if χ = 1 then 1 else 0 := by
  classical
  split_ifs with hχ
  · subst hχ
    simp
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ g₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hχ (PontryaginDual.ext hall)
    have hinv := MeasureTheory.integral_mul_left_eq_self (fun x ↦ (χ x : ℂ)) (μ := μ) g₀
    have hmul : ∫ x, (χ (g₀ * x) : ℂ) ∂μ = (χ g₀ : ℂ) * ∫ x, (χ x : ℂ) ∂μ := by
      simp_rw [_root_.map_mul, Circle.coe_mul, integral_const_mul]
    have heq : (1 - (χ g₀ : ℂ)) * ∫ x, (χ x : ℂ) ∂μ = 0 := by
      calc (1 - (χ g₀ : ℂ)) * ∫ x, (χ x : ℂ) ∂μ
          = ∫ x, (χ x : ℂ) ∂μ - (χ g₀ : ℂ) * ∫ x, (χ x : ℂ) ∂μ := by ring
        _ = 0 := by rw [← hmul, hinv, sub_self]
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ (Circle.ext h.symm))

/-- The Haar probability integral of a nontrivial continuous character vanishes. -/
theorem integral_coe_char_of_ne_one (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {χ : PontryaginDual G} (hχ : χ ≠ 1) :
    ∫ x : G, (χ x : ℂ) ∂μ = 0 := by
  classical
  simpa [hχ] using integral_coe_char_eq_ite μ χ

variable [CompactSpace G]

/-- The `L²` inner product of two continuous characters with respect to a Haar probability
measure is `1` when they coincide and `0` otherwise. -/
theorem inner_charToLp_eq_ite (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (χ ψ : PontryaginDual G) :
    ⟪charToLp μ χ, charToLp μ ψ⟫_ℂ = by classical exact if χ = ψ then 1 else 0 := by
  classical
  rw [inner_charToLp_eq_integral]
  have hint : ∫ x : G, star (χ x : ℂ) * (charToLp μ ψ : G → ℂ) x ∂μ =
      ∫ x : G, ((χ⁻¹ * ψ) x : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_charToLp μ ψ] with x hx
    rw [hx]
    change star ((χ x : Circle) : ℂ) * ((ψ x : Circle) : ℂ) = (((χ x)⁻¹ * ψ x : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl
  rw [hint, integral_coe_char_eq_ite]
  simp [inv_mul_eq_one]

/-- Every continuous character has unit `L²` norm with respect to Haar probability measure. -/
@[grind =]
theorem inner_charToLp_self (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual G) : ⟪charToLp μ χ, charToLp μ χ⟫_ℂ = 1 := by
  classical
  simpa using inner_charToLp_eq_ite μ χ χ

/-- Distinct continuous characters are orthogonal in `L²` with respect to Haar probability
measure. -/
@[simp]
theorem inner_charToLp_of_ne (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {χ ψ : PontryaginDual G} (h : χ ≠ ψ) : ⟪charToLp μ χ, charToLp μ ψ⟫_ℂ = 0 := by
  classical
  simpa [h] using inner_charToLp_eq_ite μ χ ψ

/-- Every continuous character has `L²` norm `1` with respect to Haar probability measure. -/
@[simp, grind =]
theorem norm_charToLp (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual G) : ‖charToLp μ χ‖ = 1 := by
  have hsq : ‖charToLp μ χ‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_charToLp_self]
    norm_num
  nlinarith [norm_nonneg (charToLp μ χ)]

/-- The family `PaperLib.PontryaginDual.charToLp μ` of continuous characters is orthonormal in
`L²(G, μ; ℂ)` for any Haar probability measure `μ`. -/
theorem orthonormal_charToLp (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    Orthonormal ℂ (charToLp μ) := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_charToLp_eq_ite μ

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma irrepModel_matrixCoeff_eq_smul_char
    (m : TauCeti.IrrepModel ℂ G) (v w : EuclideanSpace ℂ (Fin m.dim)) :
    ∃ χ : PontryaginDual G,
      ContRepresentation.matrixCoeff m.rep m.continuous_rep v w =
        ⟪v, w⟫_ℂ •
          (⟨fun g ↦ (χ⁻¹ g : ℂ),
            continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ⁻¹)⟩ : C(G, ℂ)) := by
  have hscalar (g : G) : ∃ c : ℂ, ∀ u, m.rep g u = c • u := by
    let T : ContIntertwiningMap m.rep m.rep :=
      { toContinuousLinearMap := m.rep g
        isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun u ↦ by
          change m.rep g (m.rep h u) = m.rep h (m.rep g u)
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← _root_.map_mul,
            mul_comm g h, _root_.map_mul, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply] }
    obtain ⟨c, hc⟩ := m.rep.exists_eq_smul_one_of_isIrreducible m.isIrreducible T
    exact ⟨c, fun u ↦ by
      simpa [T] using congrArg (fun S : ContIntertwiningMap m.rep m.rep ↦ S.toContinuousLinearMap u)
        hc⟩
  choose c hc using hscalar
  let v₀ : EuclideanSpace ℂ (Fin m.dim) := m.basis ⟨0, m.dim_pos⟩
  have hv₀ : ‖v₀‖ = 1 := m.basis.orthonormal.1 ⟨0, m.dim_pos⟩
  have hv₀_in : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; norm_num
  have hc_inner (g : G) : c g = ⟪v₀, m.rep g v₀⟫_ℂ := by
    rw [hc g v₀, inner_smul_right, hv₀_in, mul_one]
  have hc_cont : Continuous c := by
    rw [show c = fun g ↦ ⟪v₀, m.rep g v₀⟫_ℂ from funext hc_inner]
    exact continuous_const.inner
      ((ContinuousLinearMap.apply ℂ _ v₀).continuous.comp m.continuous_rep)
  have hc_norm (g : G) : ‖c g‖ = 1 := by
    have h1 := congrArg norm (hc g v₀)
    rw [norm_smul, hv₀, mul_one] at h1
    rw [← h1, m.isUnitary.norm_map g v₀, hv₀]
  have hc_one : c 1 = 1 := by rw [hc_inner 1, _root_.map_one]; exact hv₀_in
  have hc_mul (g h : G) : c (g * h) = c g * c h := by
    rw [hc_inner, _root_.map_mul]
    change ⟪v₀, m.rep g (m.rep h v₀)⟫_ℂ = _
    rw [hc h v₀, hc g (c h • v₀), smul_smul, inner_smul_right, hv₀_in, mul_one]
  let χ : PontryaginDual G :=
    { toFun := fun g ↦ ⟨c g, mem_sphere_zero_iff_norm.mpr (hc_norm g)⟩
      map_one' := Circle.ext hc_one
      map_mul' := fun g h ↦ Circle.ext (hc_mul g h)
      continuous_toFun := hc_cont.subtype_mk _ }
  refine ⟨χ, ContinuousMap.ext fun g ↦ ?_⟩
  rw [ContRepresentation.matrixCoeff_apply, hc g v, inner_smul_left, ContinuousMap.smul_apply,
    smul_eq_mul]
  change (starRingEnd ℂ) (c g) * ⟪v, w⟫_ℂ = ⟪v, w⟫_ℂ * (((χ g)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, mul_comm]
  rfl

/-- Completeness of continuous characters in `L²(G, μ; ℂ)` for any compact topological abelian
group `G` and Haar probability measure `μ`, proved via `TauCeti.stdPeterWeylBasis` and Schur's
lemma without assuming second countability. -/
theorem orthogonal_span_charToLp_eq_bot (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    (Submodule.span ℂ (Set.range (charToLp μ)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  let ν : Measure G := TauCeti.haarProb G
  have hμ : μ = ν := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ ν
  let idME : G ≃ᵐ G := MeasurableEquiv.refl G
  have hmp : MeasurePreserving idME ν μ :=
    ⟨measurable_id, by change Measure.map id ν = μ; rw [Measure.map_id, ← hμ]⟩
  let f' : Lp ℂ 2 ν := ((Lp.memLp f).comp_measurePreserving hmp).toLp (f ∘ idME)
  have hchar_orth' (χ : PontryaginDual G) : ⟪charToLp ν χ, f'⟫_ℂ = 0 := by
    have hzero : ⟪charToLp μ χ, f⟫_ℂ = 0 := hf _ (Submodule.subset_span ⟨χ, rfl⟩)
    rw [← hzero, L2.inner_def, L2.inner_def]
    have h_ae : (fun g : G ↦ ⟪(charToLp ν χ : G → ℂ) g, f' g⟫_ℂ) =ᵐ[ν]
        fun g : G ↦ ⟪(charToLp μ χ : G → ℂ) (idME g), f (idME g)⟫_ℂ := by
      filter_upwards [coeFn_charToLp ν χ,
        hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_charToLp μ χ),
        ((Lp.memLp f).comp_measurePreserving hmp).coeFn_toLp] with g h1 h2 h3
      dsimp only [Function.comp_apply] at h2 ⊢
      rw [h1, h3, h2]
      rfl
    rw [integral_congr_ae h_ae]
    exact hmp.integral_comp' fun x : G ↦ ⟪(charToLp μ χ : G → ℂ) x, f x⟫_ℂ
  have hpw_orth (x) : ⟪TauCeti.stdPeterWeylBasis ℂ G x, f'⟫_ℂ = 0 := by
    rw [TauCeti.coe_stdPeterWeylBasis, TauCeti.peterWeylFamily_eq_toLp]
    obtain ⟨χ, hχ⟩ := irrepModel_matrixCoeff_eq_smul_char x.1.model
      (x.1.model.basis x.2.1) (x.1.model.basis x.2.2)
    change ⟪ContinuousMap.toLp 2 ν ℂ
        ((Real.sqrt x.1.model.dim : ℂ) •
          ContRepresentation.matrixCoeff x.1.model.rep x.1.model.continuous_rep
            (x.1.model.basis x.2.1) (x.1.model.basis x.2.2)), f'⟫_ℂ = 0
    have hmem : ContinuousMap.toLp 2 ν ℂ
        ((Real.sqrt x.1.model.dim : ℂ) •
          ContRepresentation.matrixCoeff x.1.model.rep x.1.model.continuous_rep
            (x.1.model.basis x.2.1) (x.1.model.basis x.2.2)) =
        ((Real.sqrt x.1.model.dim : ℂ) *
          ⟪x.1.model.basis x.2.1, x.1.model.basis x.2.2⟫_ℂ) • charToLp ν χ⁻¹ := by
      rw [hχ, smul_smul, map_smul, charToLp_def]
    rw [hmem, inner_smul_left, hchar_orth' χ⁻¹, mul_zero]
  have hf'_zero : f' = 0 := by
    apply (TauCeti.stdPeterWeylBasis ℂ G).repr.injective
    ext x
    rw [(TauCeti.stdPeterWeylBasis ℂ G).repr_apply_apply, hpw_orth x, map_zero, lp.coeFn_zero,
      Pi.zero_apply]
  have hnorm_f : ‖f‖ = 0 := by
    have h0 : ‖f'‖ = 0 := by rw [hf'_zero, norm_zero]
    rw [Lp.norm_def] at h0 ⊢
    convert h0 using 2
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp]
    exact (eLpNorm_congr_ae (((Lp.memLp f).comp_measurePreserving hmp).coeFn_toLp)).symm
  exact (Submodule.mem_bot ℂ).2 (norm_eq_zero.mp hnorm_f)

/-- **Complex character Hilbert basis of `L²(G, μ; ℂ)`** for an arbitrary compact topological
abelian group `G` and Haar probability measure `μ`. -/
@[expose] def charHilbertBasis (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    HilbertBasis (PontryaginDual G) ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_charToLp μ) (orthogonal_span_charToLp_eq_bot μ)

/-- Definitional unfolding of `PaperLib.PontryaginDual.charHilbertBasis`. -/
theorem charHilbertBasis_def (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    charHilbertBasis μ =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_charToLp μ)
        (orthogonal_span_charToLp_eq_bot μ) :=
  rfl

/-- Every basis vector of `PaperLib.PontryaginDual.charHilbertBasis` equals
`PaperLib.PontryaginDual.charToLp`. -/
@[simp, grind =]
theorem coe_charHilbertBasis (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ⇑(charHilbertBasis μ) = charToLp μ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The `χ`-th coordinate of `f` in `PaperLib.PontryaginDual.charHilbertBasis` is
`⟪charToLp μ χ, f⟫_ℂ`. -/
@[simp, grind =]
theorem charHilbertBasis_repr_apply (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) (χ : PontryaginDual G) :
    (charHilbertBasis μ).repr f χ = ⟪charToLp μ χ, f⟫_ℂ := by
  rw [(charHilbertBasis μ).repr_apply_apply, coe_charHilbertBasis]

/-- Fourier expansion of any `L²` function in the complex character Hilbert basis. -/
theorem hasSum_charHilbertBasis (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) :
    HasSum (fun χ : PontryaginDual G ↦ ⟪charToLp μ χ, f⟫_ℂ • charToLp μ χ) f := by
  simpa only [charHilbertBasis_repr_apply, coe_charHilbertBasis, Function.comp_apply] using
    (charHilbertBasis μ).hasSum_repr f

/-- Parseval identity for the complex character Hilbert basis. -/
theorem tsum_norm_sq_inner_charToLp (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) :
    ∑' χ : PontryaginDual G, ‖⟪charToLp μ χ, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [coe_charHilbertBasis] using ((charHilbertBasis μ).hasSum_norm_sq_inner f).tsum_eq

end MultiplicativeBasis

section AdditiveCharToLp

variable {G : Type*} [AddMonoid G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Embed a continuous circle-valued character `χ : PontryaginDual (Multiplicative G)` into
`Lp ℂ 2 μ` on an additive compact topological group `G`. -/
@[expose] def addCharToLp (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ
    ⟨fun x ↦ (χ (.ofAdd x) : ℂ),
      continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩

/-- Definitional unfolding of `PaperLib.PontryaginDual.addCharToLp`. -/
theorem addCharToLp_def (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    addCharToLp μ χ = ContinuousMap.toLp 2 μ ℂ
      ⟨fun x ↦ (χ (.ofAdd x) : ℂ),
        continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩ :=
  rfl

/-- Almost-everywhere evaluation of `PaperLib.PontryaginDual.addCharToLp`. -/
theorem coeFn_addCharToLp (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    (addCharToLp μ χ : G → ℂ) =ᵐ[μ] fun x ↦ (χ (.ofAdd x) : ℂ) :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
    ⟨fun x ↦ (χ (.ofAdd x) : ℂ),
      continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩

/-- Injectivity of `PaperLib.PontryaginDual.addCharToLp` for open-positive finite measures. -/
theorem addCharToLp_injective (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Function.Injective (addCharToLp μ) := by
  intro χ ψ h
  let f₁ : C(G, ℂ) :=
    ⟨fun x ↦ (χ (.ofAdd x) : ℂ),
      continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ)⟩
  let f₂ : C(G, ℂ) :=
    ⟨fun x ↦ (ψ (.ofAdd x) : ℂ),
      continuous_subtype_val.comp (ContinuousMapClass.map_continuous ψ)⟩
  have hcm : f₁ = f₂ := ContinuousMap.toLp_injective μ h
  exact PontryaginDual.ext fun g ↦ Circle.ext (DFunLike.congr_fun hcm g.toAdd)

/-- Two characters on `Multiplicative G` determine equal `L²` classes under an open-positive
finite measure on `G` if and only if they are equal. -/
@[simp, grind =]
theorem addCharToLp_inj (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {χ ψ : PontryaginDual (Multiplicative G)} :
    addCharToLp μ χ = addCharToLp μ ψ ↔ χ = ψ :=
  (addCharToLp_injective μ).eq_iff

/-- The `L²` inner product against `PaperLib.PontryaginDual.addCharToLp` is the integral against
the complex conjugate of the character. -/
theorem inner_addCharToLp_eq_integral (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) (f : Lp ℂ 2 μ) :
    ⟪addCharToLp μ χ, f⟫_ℂ = ∫ x : G, star (χ (.ofAdd x) : ℂ) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_addCharToLp μ χ] with x hx
  rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]

end AdditiveCharToLp

section AdditiveBasis

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Additive Haar orthogonality: the additive Haar probability integral of a continuous character
`χ : PontryaginDual (Multiplicative G)` is `1` for `χ = 1` and `0` otherwise. -/
theorem integral_coe_addChar_eq_ite (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    ∫ x : G, (χ (.ofAdd x) : ℂ) ∂μ = by classical exact if χ = 1 then 1 else 0 := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  exact integral_coe_char_eq_ite μ' χ

/-- The additive Haar probability integral of a nontrivial continuous character vanishes. -/
theorem integral_coe_addChar_of_ne_one (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {χ : PontryaginDual (Multiplicative G)} (hχ : χ ≠ 1) :
    ∫ x : G, (χ (.ofAdd x) : ℂ) ∂μ = 0 := by
  classical
  simpa [hχ] using integral_coe_addChar_eq_ite μ χ

variable [CompactSpace G]

/-- The `L²` inner product of two additive characters with respect to an additive Haar
probability measure is `1` when they coincide and `0` otherwise. -/
theorem inner_addCharToLp_eq_ite (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ ψ : PontryaginDual (Multiplicative G)) :
    ⟪addCharToLp μ χ, addCharToLp μ ψ⟫_ℂ = by classical exact if χ = ψ then 1 else 0 := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  exact inner_charToLp_eq_ite μ' χ ψ

/-- Every continuous additive character has unit `L²` norm with respect to additive Haar
probability measure. -/
@[grind =]
theorem inner_addCharToLp_self (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    ⟪addCharToLp μ χ, addCharToLp μ χ⟫_ℂ = 1 := by
  classical
  simpa using inner_addCharToLp_eq_ite μ χ χ

/-- Distinct continuous additive characters are orthogonal in `L²` with respect to additive Haar
probability measure. -/
@[simp]
theorem inner_addCharToLp_of_ne (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {χ ψ : PontryaginDual (Multiplicative G)} (h : χ ≠ ψ) :
    ⟪addCharToLp μ χ, addCharToLp μ ψ⟫_ℂ = 0 := by
  classical
  simpa [h] using inner_addCharToLp_eq_ite μ χ ψ

/-- Every continuous additive character has `L²` norm `1` with respect to additive Haar
probability measure. -/
@[simp, grind =]
theorem norm_addCharToLp (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) : ‖addCharToLp μ χ‖ = 1 := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  exact norm_charToLp μ' χ

/-- The family `PaperLib.PontryaginDual.addCharToLp μ` of continuous characters is orthonormal in
`L²(G, μ; ℂ)` for any additive Haar probability measure `μ`. -/
theorem orthonormal_addCharToLp (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    Orthonormal ℂ (addCharToLp μ) := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_addCharToLp_eq_ite μ

/-- Completeness of continuous additive characters in `L²(G, μ; ℂ)` for any compact topological
additive abelian group `G` and additive Haar probability measure `μ`. -/
theorem orthogonal_span_addCharToLp_eq_bot (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] :
    (Submodule.span ℂ (Set.range (addCharToLp μ)))ᗮ = ⊥ := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  exact orthogonal_span_charToLp_eq_bot μ'

/-- **Complex character Hilbert basis of `L²(G, μ; ℂ)`** for an arbitrary compact topological
additive abelian group `G` and additive Haar probability measure `μ`. -/
@[expose] def addCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    HilbertBasis (PontryaginDual (Multiplicative G)) ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_addCharToLp μ)
    (orthogonal_span_addCharToLp_eq_bot μ)

/-- Definitional unfolding of `PaperLib.PontryaginDual.addCharHilbertBasis`. -/
theorem addCharHilbertBasis_def (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    addCharHilbertBasis μ =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_addCharToLp μ)
        (orthogonal_span_addCharToLp_eq_bot μ) :=
  rfl

/-- Every basis vector of `PaperLib.PontryaginDual.addCharHilbertBasis` equals
`PaperLib.PontryaginDual.addCharToLp`. -/
@[simp, grind =]
theorem coe_addCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    ⇑(addCharHilbertBasis μ) = addCharToLp μ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The `χ`-th coordinate of `f` in `PaperLib.PontryaginDual.addCharHilbertBasis` is
`⟪addCharToLp μ χ, f⟫_ℂ`. -/
@[simp, grind =]
theorem addCharHilbertBasis_repr_apply (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) (χ : PontryaginDual (Multiplicative G)) :
    (addCharHilbertBasis μ).repr f χ = ⟪addCharToLp μ χ, f⟫_ℂ := by
  rw [(addCharHilbertBasis μ).repr_apply_apply, coe_addCharHilbertBasis]

/-- Fourier expansion of any `L²` function in the additive complex character Hilbert basis. -/
theorem hasSum_addCharHilbertBasis (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) :
    HasSum (fun χ : PontryaginDual (Multiplicative G) ↦ ⟪addCharToLp μ χ, f⟫_ℂ • addCharToLp μ χ)
      f := by
  simpa only [addCharHilbertBasis_repr_apply, coe_addCharHilbertBasis, Function.comp_apply] using
    (addCharHilbertBasis μ).hasSum_repr f

/-- Parseval identity for the additive complex character Hilbert basis. -/
theorem tsum_norm_sq_inner_addCharToLp (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    ∑' χ : PontryaginDual (Multiplicative G), ‖⟪addCharToLp μ χ, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [coe_addCharHilbertBasis] using
    ((addCharHilbertBasis μ).hasSum_norm_sq_inner f).tsum_eq

end AdditiveBasis

section DualIterate

/-- Iterated action of `PontryaginDual.map τ` on a character evaluates on iterates of `τ`. -/
theorem iterate_map_apply {G : Type*} [Monoid G] [TopologicalSpace G]
    (τ : G →ₜ* G) (k : ℕ) (χ : PontryaginDual G) (x : G) :
    ((PontryaginDual.map τ)^[k] χ) x = χ (τ^[k] x) := by
  induction k generalizing χ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih,
      _root_.PontryaginDual.map_apply]

end DualIterate

end PontryaginDual

/-! ### 2. Walters' Ergodicity Characterization for Compact Abelian Group Endomorphisms -/

section MultiplicativeErgodic

open PaperLib.PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma ergodic_of_no_periodic_character
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →* G} (hcont : Continuous τ) (hsurj : Function.Surjective τ)
    (hno : ∀ (χ : PontryaginDual G) (k : ℕ), 0 < k → (∀ x : G, χ (τ^[k] x) = χ x) → χ = 1) :
    Ergodic τ μ := by
  classical
  -- Step 1: Establish Haar-measure preservation and reduce to `τ⁻¹' s = s` Borel sets.
  have hmp : MeasurePreserving τ μ μ := MonoidHom.measurePreserving hcont hsurj rfl
  refine Ergodic.of_preimage_eq hmp fun s hs hpre ↦ ?_
  let g : G → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
  have hg_mem : MemLp g 2 μ :=
    MemLp.indicator hs.nullMeasurableSet ((memLp_const (1 : ℂ)).mono_measure le_rfl)
  let f : Lp ℂ 2 μ := hg_mem.toLp g
  have hfg : (f : G → ℂ) =ᵐ[μ] g := hg_mem.coeFn_toLp
  have hg_comp : ∀ x : G, g (τ x) = g x := fun x ↦ by
    change s.indicator (fun _ ↦ (1 : ℂ)) (τ x) = s.indicator (fun _ ↦ (1 : ℂ)) x
    rw [Set.indicator_apply, Set.indicator_apply, ← Set.mem_preimage, hpre]
  -- Step 2: Show Fourier coefficients of `f = 1_s` are invariant along dual-map orbits.
  let τc : G →ₜ* G := ⟨τ, hcont⟩
  have hτc : (τc : G → G) = τ := rfl
  let τDual : PontryaginDual G →* PontryaginDual G := (PontryaginDual.map τc).toMonoidHom
  have hτDual_iter (m : ℕ) (η : PontryaginDual G) (x : G) :
      (τDual^[m] η) x = η (τ^[m] x) := by
    change ((PontryaginDual.map τc)^[m] η) x = η (τ^[m] x)
    rw [iterate_map_apply, hτc]
  have hinner_step (χ : PontryaginDual G) :
      ⟪charToLp μ (τDual χ), f⟫_ℂ = ⟪charToLp μ χ, f⟫_ℂ := by
    rw [inner_charToLp_eq_integral, inner_charToLp_eq_integral]
    have h1 : (fun x : G ↦ star ((τDual χ x : Circle) : ℂ) * (f : G → ℂ) x) =ᵐ[μ]
        fun x : G ↦ star ((χ (τ x) : Circle) : ℂ) * g (τ x) := by
      filter_upwards [hfg] with x hx
      rw [hx, hg_comp x]
      rfl
    have h2 : (fun x : G ↦ star (χ x : ℂ) * (f : G → ℂ) x) =ᵐ[μ]
        fun x : G ↦ star (χ x : ℂ) * g x := by
      filter_upwards [hfg] with x hx
      rw [hx]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    have hsm : AEStronglyMeasurable (fun y : G ↦ star (χ y : ℂ) * g y) μ :=
      (continuous_star.comp (continuous_subtype_val.comp
        (ContinuousMapClass.map_continuous χ))).aestronglyMeasurable.mul
        hg_mem.aestronglyMeasurable
    have hmap := MeasureTheory.integral_map hcont.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hsm)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hinner_iter (χ : PontryaginDual G) (m : ℕ) :
      ⟪charToLp μ (τDual^[m] χ), f⟫_ℂ = ⟪charToLp μ χ, f⟫_ℂ := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hinner_step, ih]
  -- Step 3: Injectivity of nontrivial dual orbits plus Parseval forces non-trivial modes to vanish.
  have horth_ne_one {χ : PontryaginDual G} (hχ : χ ≠ 1) : ⟪charToLp μ χ, f⟫_ℂ = 0 := by
    have hlt_absurd (a b : ℕ) (hlt : a < b) (heq : τDual^[a] χ = τDual^[b] χ) : False := by
      have hk : 0 < b - a := Nat.sub_pos_of_lt hlt
      let ψ : PontryaginDual G := τDual^[a] χ
      have hψ : ψ = 1 := hno ψ (b - a) hk fun x ↦ by
        have hcomp : τDual^[b - a] ψ = ψ := by
          dsimp [ψ]
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
        have hx : (τDual^[b - a] ψ) x = ψ x := DFunLike.congr_fun hcomp x
        rwa [hτDual_iter] at hx
      apply hχ
      refine PontryaginDual.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := (hsurj.iterate a) y
      have hx : ψ x = (1 : PontryaginDual G) x := DFunLike.congr_fun hψ x
      dsimp only [ψ] at hx
      rwa [hτDual_iter] at hx
    have hinj : Function.Injective (fun m : ℕ ↦ τDual^[m] χ) := by
      intro m₁ m₂ heq
      dsimp only at heq
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact (hlt_absurd m₁ m₂ hlt heq).elim
      · rfl
      · exact (hlt_absurd m₂ m₁ hgt heq.symm).elim
    have hsum : Summable (fun m : ℕ ↦ ‖⟪charToLp μ (τDual^[m] χ), f⟫_ℂ‖ ^ 2) := by
      have hb : Summable (fun ψ : PontryaginDual G ↦ ‖⟪charToLp μ ψ, f⟫_ℂ‖ ^ 2) := by
        simpa only [coe_charHilbertBasis] using
          ((charHilbertBasis μ).hasSum_norm_sq_inner f).summable
      exact hb.comp_injective hinj
    have hconst : Summable (fun _ : ℕ ↦ ‖⟪charToLp μ χ, f⟫_ℂ‖ ^ 2) := by
      simpa [hinner_iter] using hsum
    have hzero : ‖⟪charToLp μ χ, f⟫_ℂ‖ ^ 2 = 0 :=
      (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds).symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  -- Step 4: Conclude `f` is constant a.e., hence `s` is `μ`-null or `μ`-conull.
  let c : ℂ := ⟪charToLp μ 1, f⟫_ℂ
  have hf_eq : f = c • charToLp μ 1 := by
    apply (charHilbertBasis μ).repr.injective
    ext χ
    rw [charHilbertBasis_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      charHilbertBasis_repr_apply, smul_eq_mul]
    by_cases hχ : χ = 1
    · subst hχ
      simp [c]
    · simp [horth_ne_one hχ, hχ]
  have hg_const : g =ᵐ[μ] Function.const G c := by
    filter_upwards [hfg, Lp.coeFn_smul c (charToLp μ 1), coeFn_charToLp μ 1] with x h1 h2 h3
    have hfx : (f : G → ℂ) x = ((c • charToLp μ 1 : Lp ℂ 2 μ) : G → ℂ) x := by rw [hf_eq]
    rw [← h1, hfx, h2, Pi.smul_apply, h3, PontryaginDual.one_apply, Circle.coe_one, smul_eq_mul,
      mul_one]
    rfl
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hc : c = 0
  · refine Or.inr (hg_const.mono fun x hx hxs ↦ ?_)
    simp [g, hxs, hc] at hx
  · refine Or.inl (hg_const.mono fun x hx ↦ ?_)
    by_contra hxs
    have h0 : (0 : ℂ) = c := by simpa [g, hxs] using hx
    exact hc h0.symm

private lemma no_periodic_character_of_ergodic
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →* G} (hcont : Continuous τ) (hsurj : Function.Surjective τ)
    (herg : Ergodic τ μ) :
    ∀ (χ : PontryaginDual G) (k : ℕ), 0 < k → (∀ x : G, χ (τ^[k] x) = χ x) → χ = 1 := by
  intro χ k hk hper
  by_contra hχ
  -- Step 1: Average the periodic orbit of `χ` into a continuous `τ`-invariant function `f`.
  let τc : G →ₜ* G := ⟨τ, hcont⟩
  have hτc : (τc : G → G) = τ := rfl
  let χj : ℕ → PontryaginDual G := fun j ↦ (PontryaginDual.map τc)^[j] χ
  have hχj_apply (j : ℕ) (x : G) : χj j x = χ (τ^[j] x) := by
    dsimp [χj]
    rw [iterate_map_apply, hτc]
  have hχj_ne : ∀ j : ℕ, χj j ≠ 1 := fun j h1 ↦ hχ <| PontryaginDual.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := (hsurj.iterate j) y
    have hx : χj j x = (1 : PontryaginDual G) x := DFunLike.congr_fun h1 x
    rwa [hχj_apply] at hx
  let f : G → ℂ := fun x ↦ ∑ j ∈ Finset.range k, (χj j x : ℂ)
  have hf_cont : Continuous f := continuous_finsetSum _ fun j _ ↦
    continuous_subtype_val.comp (ContinuousMapClass.map_continuous (χj j))
  have hf_inv : f ∘ τ = f := funext fun x ↦ by
    dsimp [f]
    have hsucc : (∑ j ∈ Finset.range k, (χj j (τ x) : ℂ)) + (χj 0 x : ℂ) =
        (∑ j ∈ Finset.range k, (χj j x : ℂ)) + (χj k x : ℂ) := by
      have hl : (∑ j ∈ Finset.range k, (χj j (τ x) : ℂ)) + (χj 0 x : ℂ) =
          ∑ j ∈ Finset.range (k + 1), (χj j x : ℂ) := by
        rw [Finset.sum_range_succ']
        refine congrArg (· + (χj 0 x : ℂ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [hχj_apply, hχj_apply, Function.iterate_succ_apply]
      rw [hl, Finset.sum_range_succ]
    have h0k : (χj 0 x : ℂ) = (χj k x : ℂ) := by
      rw [hχj_apply, hχj_apply, Function.iterate_zero_apply, hper x]
    exact add_right_cancel (h0k ▸ hsucc)
  -- Step 2: Ergodicity and character orthogonality force `f = 0`, contradicting `f 1 = k`.
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hf_cont.aestronglyMeasurable
    (EventuallyEq.of_eq hf_inv)
  have hint_c : ∫ x : G, f x ∂μ = c := by
    rw [integral_congr_ae hc]
    change ∫ _ : G, c ∂μ = c
    rw [integral_const]
    simp
  have hint_zero : ∫ x : G, f x ∂μ = 0 := by
    have hint_term : ∀ j ∈ Finset.range k, Integrable (fun x : G ↦ (χj j x : ℂ)) μ :=
      fun j _ ↦
        (continuous_subtype_val.comp
          (ContinuousMapClass.map_continuous (χj j))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [integral_finsetSum _ hint_term]
    exact Finset.sum_eq_zero fun j _ ↦ integral_coe_char_of_ne_one μ (hχj_ne j)
  have hc0 : c = 0 := hint_c.symm.trans hint_zero
  have hf_ae0 : f =ᵐ[μ] 0 := by simpa [hc0] using hc
  have hf_zero : f = 0 := MeasureTheory.Measure.eq_of_ae_eq hf_ae0 hf_cont continuous_zero
  have hf1 : f 1 = (k : ℂ) := by
    have hterm : ∀ j : ℕ, (χj j (1 : G) : ℂ) = 1 := fun j ↦ by
      rw [hχj_apply]
      have h1 : τ^[j] (1 : G) = 1 := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, _root_.map_one]
      rw [h1, _root_.map_one, Circle.coe_one]
    simp only [f, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hk0 : (k : ℂ) = 0 := hf1.symm.trans (congrFun hf_zero 1)
  exact (Nat.cast_ne_zero.mpr hk.ne') hk0

/-- **Walters' ergodicity criterion for compact abelian group endomorphisms** (multiplicative
form): a continuous surjective endomorphism `τ : G →* G` of a compact topological abelian group
is ergodic with respect to Haar probability measure `μ` if and only if no nontrivial continuous
character has a periodic orbit under `τ`. -/
theorem MonoidHom.ergodic_iff_no_periodic_character
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →* G} (hcont : Continuous τ) (hsurj : Function.Surjective τ) :
    Ergodic τ μ ↔
      ∀ (χ : PontryaginDual G) (k : ℕ), 0 < k → (∀ x : G, χ (τ^[k] x) = χ x) → χ = 1 :=
  ⟨no_periodic_character_of_ergodic hcont hsurj, ergodic_of_no_periodic_character hcont hsurj⟩

/-- **Walters' ergodicity criterion in dual-map form**: a continuous surjective endomorphism
`τ : G →ₜ* G` is ergodic with respect to Haar probability measure `μ` if and only if the dual
endomorphism `PontryaginDual.map τ` has no nontrivial periodic point. -/
theorem ContinuousMonoidHom.ergodic_iff_no_periodic_character
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →ₜ* G} (hsurj : Function.Surjective τ) :
    Ergodic τ μ ↔
      ∀ (χ : PontryaginDual G) (k : ℕ), 0 < k → (PontryaginDual.map τ)^[k] χ = χ → χ = 1 := by
  have heq : Ergodic τ μ ↔ Ergodic τ.toMonoidHom μ := Iff.rfl
  rw [heq, MonoidHom.ergodic_iff_no_periodic_character (map_continuous τ) hsurj]
  refine forall₃_congr fun χ k _ ↦ ?_
  simp only [PontryaginDual.ext_iff, iterate_map_apply]
  rfl

/-- Every positive iterate of an ergodic continuous surjective endomorphism of a compact
topological abelian group is again ergodic (total ergodicity). -/
theorem MonoidHom.ergodic_iterate_iff
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →* G} (hcont : Continuous τ) (hsurj : Function.Surjective τ)
    {m : ℕ} (hm : 0 < m) :
    Ergodic (τ^[m]) μ ↔ Ergodic τ μ := by
  have h1 : τ^[m] 1 = 1 := by
    clear hm
    induction m with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, _root_.map_one]
  have hmul_iter (x y : G) : τ^[m] (x * y) = τ^[m] x * τ^[m] y := by
    clear hm h1
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, _root_.map_mul]
  let τm : G →* G :=
    { toFun := τ^[m]
      map_one' := h1
      map_mul' := hmul_iter }
  have hcontm : Continuous τm := hcont.iterate m
  have hsurjm : Function.Surjective τm := hsurj.iterate m
  change Ergodic τm μ ↔ Ergodic τ μ
  rw [MonoidHom.ergodic_iff_no_periodic_character hcontm hsurjm,
    MonoidHom.ergodic_iff_no_periodic_character hcont hsurj]
  refine ⟨fun h χ k hk hper ↦ h χ k hk fun x ↦ ?_,
    fun h χ k hk hper ↦ h χ (m * k) (Nat.mul_pos hm hk) fun x ↦ ?_⟩
  · have hmul : ∀ j : ℕ, χ (τ^[j * k] x) = χ x := fun j ↦ by
      induction j with
      | zero => simp only [Nat.zero_mul, Function.iterate_zero_apply]
      | succ j ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, hper (τ^[j * k] x), ih]
    have hiter : τm^[k] x = τ^[m * k] x := by
      change (τ^[m])^[k] x = τ^[m * k] x
      rw [← Function.iterate_mul, mul_comm]
    rw [hiter]
    exact hmul m
  · simpa only [τm, MonoidHom.coe_mk, OneHom.coe_mk, ← Function.iterate_mul] using hper x

end MultiplicativeErgodic

section AdditiveErgodic

open PaperLib.PontryaginDual

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Walters' ergodicity criterion for compact abelian group endomorphisms** (additive form): a
continuous surjective endomorphism `τ : G →+ G` of a compact topological additive abelian group is
ergodic with respect to additive Haar probability measure `μ` if and only if no nontrivial
continuous character `χ : PontryaginDual (Multiplicative G)` has a periodic orbit under `τ`. -/
theorem AddMonoidHom.ergodic_iff_no_periodic_character
    {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →+ G} (hcont : Continuous τ) (hsurj : Function.Surjective τ) :
    Ergodic τ μ ↔
      ∀ (χ : PontryaginDual (Multiplicative G)) (k : ℕ), 0 < k →
        (∀ x : G, χ (.ofAdd (τ^[k] x)) = χ (.ofAdd x)) → χ = 1 := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  let τ' : Multiplicative G →* Multiplicative G := τ.toMultiplicative
  have hcont' : Continuous τ' := hcont
  have hsurj' : Function.Surjective τ' := hsurj
  have heq : Ergodic τ μ ↔ Ergodic τ' μ' := Iff.rfl
  rw [heq, MonoidHom.ergodic_iff_no_periodic_character hcont' hsurj']
  refine forall₃_congr fun χ k _ ↦ ?_
  have hiter : ∀ (j : ℕ) (x : G), τ'^[j] (.ofAdd x) = .ofAdd (τ^[j] x) := fun j x ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  constructor
  · intro h hper
    refine h fun x ↦ ?_
    rw [← ofAdd_toAdd x, hiter k x.toAdd]
    exact hper x.toAdd
  · intro h hper
    refine h fun x ↦ ?_
    rw [← hiter k x]
    exact hper (.ofAdd x)

/-- **Walters' ergodicity criterion for bundled continuous additive endomorphisms**: a surjective
`τ : G →ₜ+ G` is ergodic with respect to additive Haar probability measure `μ` if and only if no
nontrivial continuous character has a periodic orbit under `τ`. -/
theorem ContinuousAddMonoidHom.ergodic_iff_no_periodic_character
    {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →ₜ+ G} (hsurj : Function.Surjective τ) :
    Ergodic τ μ ↔
      ∀ (χ : PontryaginDual (Multiplicative G)) (k : ℕ), 0 < k →
        (∀ x : G, χ (.ofAdd (τ^[k] x)) = χ (.ofAdd x)) → χ = 1 :=
  AddMonoidHom.ergodic_iff_no_periodic_character (map_continuous τ) hsurj

/-- Every positive iterate of an ergodic continuous surjective additive endomorphism of a compact
topological abelian group is again ergodic. -/
theorem AddMonoidHom.ergodic_iterate_iff
    {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {τ : G →+ G} (hcont : Continuous τ) (hsurj : Function.Surjective τ)
    {m : ℕ} (hm : 0 < m) :
    Ergodic (τ^[m]) μ ↔ Ergodic τ μ := by
  let μ' : Measure (Multiplicative G) := μ
  have : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ
  have : IsProbabilityMeasure μ' := TauCeti.instIsProbabilityMeasureMultiplicative μ
  let τ' : Multiplicative G →* Multiplicative G := τ.toMultiplicative
  exact MonoidHom.ergodic_iterate_iff (G := Multiplicative G) (μ := μ') (τ := τ') hcont hsurj hm

end AdditiveErgodic

/-! ### 3. `[Nontrivial]` Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma addCircle_nsmul_iter_apply {T : ℝ} {q k : ℕ} (x : AddCircle T) :
    ((nsmulAddMonoidHom q : AddCircle T →+ AddCircle T)^[k] x) = q ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nsmulAddMonoidHom_apply, pow_succ', mul_smul]

/-- **Positive ergodic endomorphism witness on `AddCircle T`**: for any `T > 0` and integer
`q ≥ 2`, multiplication by `q` (`x ↦ q • x`) is continuous, surjective, and ergodic with respect to
any additive Haar probability measure `μ` on `AddCircle T` (in particular, doubling `x ↦ 2 • x` on
`AddCircle (1 : ℝ)`). -/
theorem AddMonoidHom.ergodic_nsmul_addCircle {T : ℝ} [Fact (0 < T)] {q : ℕ} (hq : 2 ≤ q)
    (μ : Measure (AddCircle T)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    Ergodic (fun x : AddCircle T ↦ q • x) μ := by
  let τ : AddCircle T →+ AddCircle T := nsmulAddMonoidHom q
  have hcont : Continuous τ := continuous_nsmul q
  have hsurj : Function.Surjective τ := fun y ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨((r / (q : ℝ) : ℝ) : AddCircle T), ?_⟩
    change q • ((r / (q : ℝ) : ℝ) : AddCircle T) = (r : AddCircle T)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ r hq0]
  change Ergodic τ μ
  rw [AddMonoidHom.ergodic_iff_no_periodic_character hcont hsurj]
  intro χ k hk hper
  refine PontryaginDual.ext fun y ↦ Circle.ext ?_
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective y.toAdd
  have hqk : 2 ≤ q ^ k := by
    have : 2 ^ 1 ≤ q ^ k := (Nat.pow_le_pow_iff_left (by omega)).mpr (by omega) |>.trans
      (Nat.pow_le_pow_right (by omega) hk)
    simpa using this
  have hden : (q ^ k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q ^ k := by exact_mod_cast hqk
    linarith
  let x : AddCircle T := ((r / ((q ^ k : ℝ) - 1) : ℝ) : AddCircle T)
  have hdiff : τ^[k] x - x = y.toAdd := by
    rw [addCircle_nsmul_iter_apply, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, nsmul_eq_mul,
      ← hr]
    congr 1
    push_cast
    field_simp [hden]
  have hmap : χ (.ofAdd (τ^[k] x - x)) = 1 := by
    rw [sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv, hper x, mul_inv_cancel]
  rw [hdiff, ofAdd_toAdd] at hmap
  simpa using congrArg (fun z : Circle ↦ (z : ℂ)) hmap

private lemma nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

private noncomputable def unitAddCircleIdChar :
    PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) where
  toFun g := AddCircle.toCircle g.toAdd
  map_one' := by simp [AddCircle.toCircle_zero]
  map_mul' g h := by simp [AddCircle.toCircle_add]
  continuous_toFun := AddCircle.continuous_toCircle.comp continuous_toAdd

private lemma unitAddCircleIdChar_ne_one : unitAddCircleIdChar ≠ 1 := by
  intro h
  have hhalf := DFunLike.congr_fun h (.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  have hval : (unitAddCircleIdChar (.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : ℂ) = -1 := by
    change (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -1
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  have hone : (unitAddCircleIdChar (.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : ℂ) = 1 := by
    rw [hhalf, PontryaginDual.one_apply, Circle.coe_one]
  have hneg : (-1 : ℂ) = 1 := hval.symm.trans hone
  norm_num at hneg

/-- **Negative witness on `AddCircle (1 : ℝ)`**: the identity map is continuous and surjective, yet
not ergodic with respect to any additive Haar probability measure. -/
theorem AddMonoidHom.not_ergodic_id_addCircle
    (μ : Measure (AddCircle (1 : ℝ))) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    ¬ Ergodic (_root_.id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) μ := by
  change ¬ Ergodic (AddMonoidHom.id (AddCircle (1 : ℝ))) μ
  rw [AddMonoidHom.ergodic_iff_no_periodic_character continuous_id Function.surjective_id]
  push Not
  exact ⟨unitAddCircleIdChar, 1, zero_lt_one, fun _ ↦ rfl, unitAddCircleIdChar_ne_one⟩

/-- **Negative periodic-character witness on `AddCircle (1 : ℝ)`**: negation `x ↦ -x` is a
continuous surjective automorphism of period `2`, hence not ergodic with respect to any additive
Haar probability measure. -/
theorem AddMonoidHom.not_ergodic_neg_addCircle
    (μ : Measure (AddCircle (1 : ℝ))) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    ¬ Ergodic (fun x : AddCircle (1 : ℝ) ↦ -x) μ := by
  let τ : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ) :=
    { toFun := Neg.neg, map_zero' := neg_zero, map_add' := neg_add }
  change ¬ Ergodic τ μ
  rw [AddMonoidHom.ergodic_iff_no_periodic_character continuous_neg neg_surjective]
  push Not
  refine ⟨unitAddCircleIdChar, 2, by norm_num, fun x ↦ ?_, unitAddCircleIdChar_ne_one⟩
  simp [τ, Function.iterate_succ_apply']

/-- **Bundled `[Nontrivial]` additive non-vacuity and separation witness**: on `AddCircle (1 : ℝ)`
with `AddCircle.haarAddCircle`, doubling `x ↦ 2 • x` is continuous, surjective, and ergodic,
whereas the identity is continuous, surjective, and not ergodic. -/
theorem AddMonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalAddGroup G)
      (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : Nontrivial G)
      (μ : Measure G) (_ : μ.IsAddHaarMeasure) (_ : IsProbabilityMeasure μ)
      (τ₁ τ₂ : G →+ G),
      Continuous τ₁ ∧ Function.Surjective τ₁ ∧ Ergodic τ₁ μ ∧
      Continuous τ₂ ∧ Function.Surjective τ₂ ∧ ¬ Ergodic τ₂ μ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Nontrivial (AddCircle (1 : ℝ)) := nontrivial_addCircle_one
  refine ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ‹Nontrivial (AddCircle (1 : ℝ))›,
    @AddCircle.haarAddCircle 1 _, inferInstance, inferInstance,
    nsmulAddMonoidHom 2, AddMonoidHom.id (AddCircle (1 : ℝ)),
    continuous_nsmul 2, ?_, AddMonoidHom.ergodic_nsmul_addCircle (T := 1) le_rfl _,
    continuous_id, Function.surjective_id, AddMonoidHom.not_ergodic_id_addCircle _⟩
  intro y
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((r / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  change 2 • ((r / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show ((2 : ℕ) : ℝ) * (r / 2) = r by norm_num; ring]

/-- **Bundled `[Nontrivial]` multiplicative non-vacuity and separation witness**: on `Circle` with
Haar probability measure `TauCeti.haarProb Circle`, squaring `z ↦ z ^ 2` is continuous, surjective,
and ergodic, whereas `id` is continuous, surjective, and not ergodic. -/
theorem MonoidHom.exists_nontrivial_compactAbelian_ergodic_and_not :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : Nontrivial G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : IsProbabilityMeasure μ)
      (τ₁ τ₂ : G →* G),
      Continuous τ₁ ∧ Function.Surjective τ₁ ∧ Ergodic τ₁ μ ∧
      Continuous τ₂ ∧ Function.Surjective τ₂ ∧ ¬ Ergodic τ₂ μ := by
  let μ : Measure Circle := TauCeti.haarProb Circle
  let τ₁ : Circle →* Circle := powMonoidHom 2
  have hcont₁ : Continuous τ₁ := continuous_pow 2
  have hsurj₁ : Function.Surjective τ₁ := fun z ↦ by
    refine ⟨Circle.exp (Complex.arg z / 2), ?_⟩
    change (Circle.exp (Complex.arg z / 2)) ^ 2 = z
    rw [← Circle.exp_nsmul, nsmul_eq_mul,
      show ((2 : ℕ) : ℝ) * (Complex.arg z / 2) = Complex.arg z by norm_num; ring,
      Circle.exp_arg]
  have herg₁ : Ergodic τ₁ μ := by
    rw [MonoidHom.ergodic_iff_no_periodic_character hcont₁ hsurj₁]
    intro χ k hk hper
    refine PontryaginDual.ext fun z ↦ Circle.ext ?_
    have hpow : (2 : ℕ) ^ k ≥ 2 := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    have hden : ((2 ^ k : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast hpow
      linarith
    let w : Circle := Circle.exp (Complex.arg z / (((2 ^ k : ℕ) : ℝ) - 1))
    have hiter : ∀ j : ℕ, τ₁^[j] w = w ^ (2 ^ j) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        change (w ^ (2 ^ j)) ^ 2 = w ^ (2 ^ (j + 1))
        rw [← pow_mul, pow_succ]
    have hdiff : τ₁^[k] w * w⁻¹ = z := by
      rw [hiter k, ← Circle.exp_nsmul, ← Circle.exp_neg, ← Circle.exp_add, nsmul_eq_mul]
      have harg : ((2 ^ k : ℕ) : ℝ) * (Complex.arg z / (((2 ^ k : ℕ) : ℝ) - 1)) +
          -(Complex.arg z / (((2 ^ k : ℕ) : ℝ) - 1)) = Complex.arg z := by
        field_simp [hden]
        ring
      rw [harg, Circle.exp_arg]
    have hmap : χ (τ₁^[k] w * w⁻¹) = 1 := by
      rw [map_mul, map_inv, hper w, mul_inv_cancel]
    rw [hdiff] at hmap
    exact congrArg (fun u : Circle ↦ (u : ℂ)) hmap
  have hnot₂ : ¬ Ergodic (MonoidHom.id Circle) μ := by
    rw [MonoidHom.ergodic_iff_no_periodic_character continuous_id Function.surjective_id]
    push Not
    refine ⟨ContinuousMonoidHom.id Circle, 1, zero_lt_one, fun _ ↦ rfl, fun h ↦ ?_⟩
    have hneg := DFunLike.congr_fun h (-1)
    have h1 := congrArg (fun u : Circle ↦ (u : ℂ)) hneg
    change ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) at h1
    norm_num at h1
  let _ : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h1 := congrArg (fun u : Circle ↦ (u : ℂ)) h
    norm_num at h1⟩⟩
  exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance,
    τ₁, MonoidHom.id Circle, hcont₁, hsurj₁, herg₁, continuous_id, Function.surjective_id, hnot₂⟩

end Witnesses

end PaperLib
