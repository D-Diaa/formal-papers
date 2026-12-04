/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.LeftDefinite.Spaces
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

/-!
# Real Left-Definite Spaces and Fractional Powers via Hilbert Complexification

This module bridges the Littlejohn–Wellman theory
(`PaperLib.Analysis.UnboundedOperator.LeftDefinite.Spaces`) to an arbitrary strictly positive
lower-semibounded self-adjoint operator `A : H →ₗ.[ℝ] H` (`IsSelfAdjoint A`, `A.HasLowerBound c`,
`0 < c`) on a real Hilbert space `H`.

Using the `L²` Hilbert complexification `H_ℂ = WithLp 2 (TauCeti.Complexification H)` and
`A_ℂ = A.complexifyL2`, we prove that canonical coordinate conjugation commutes with resolvents,
the spectral projection-valued measure, bounded inverse fractional powers `A_ℂ^(-p)`, and positive
fractional powers `A_ℂ^p`, so that all real spectral integrals preserve the real subspace `H ⊂ H_ℂ`.
This yields genuine real bounded inverse powers `PaperLib.LinearPMap.realInvRpow`, real unbounded
fractional powers `PaperLib.LinearPMap.realRpow`, and the real left-definite Hilbert spaces
`PaperLib.LinearPMap.RealLeftDefiniteSpace A hA hc hA_lb r hr` together with all five
Littlejohn–Wellman properties over `ℝ`.

## Main declarations

* `PaperLib.LinearPMap.complexificationConjL2`: antiunitary coordinate conjugation on
  `WithLp 2 (Complexification H)`.
* `PaperLib.LinearPMap.hasLowerBound_complexifyL2_iff`,
  `PaperLib.LinearPMap.isNonnegative_complexifyL2_iff`: equivalence of lower bounds and
  nonnegativity under `complexifyL2`.
* `PaperLib.LinearPMap.complexificationConjL2_spectralPVM_proj`,
  `PaperLib.LinearPMap.complexificationConjL2_invRpow`,
  `PaperLib.LinearPMap.complexificationConjL2_rpow`: conjugation symmetry of the spectral PVM,
  inverse fractional powers, and fractional powers.
* `PaperLib.LinearPMap.realInvRpow`, `PaperLib.LinearPMap.realRpow`: real bounded inverse
  fractional powers `A^(-p)` (`p ≥ 0`) and real unbounded fractional powers `A^p` (`p : ℝ`) on `H`.
* `PaperLib.LinearPMap.RealLeftDefiniteSpace`: real left-definite Hilbert space
  `H_r = dom(A^(r/2))` (`r > 0`) with its `InnerProductSpace ℝ`, `CompleteSpace`, unitary
  equivalence `toHilbertEquiv`, continuous dense-range ambient and scale embeddings
  (`toAmbientCLM`, `inclusionCLM`), domain density (`domainToRealLeftDefiniteOfLeTwo`,
  `denseRange_domainToRealLeftDefiniteOfLeTwo`), inner-product identity `⟪x, y⟫_1 = ⟪A x, y⟫_ℝ`,
  and inverse-operator lift `realInvRpowToLeftDefinite`.

## References

* L. L. Littlejohn and R. Wellman, *A General Left-Definite Theory for Certain Self-Adjoint
  Operators with Applications to Differential Equations*, J. Differential Equations **181**
  (2002), 280–339.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapters 2 and 5, Springer, 1980.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Submodule Topology TauCeti WithLp LinearPMap
open scoped InnerProductSpace LinearPMap ENNReal

namespace PaperLib.LinearPMap

/-! ### Section 1: Conjugation Involution and Lower Bounds under `complexifyL2` -/

section ConjugationAndLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smul_toLp_ofReal (r : ℝ) (x : H) :
    toLp 2 (Complexification.ofReal (r • x)) = (r : ℂ) • toLp 2 (Complexification.ofReal x) := by
  apply ofLp_injective 2
  apply Complexification.ext <;> simp

omit [InnerProductSpace ℝ H] in
private lemma add_toLp_ofReal (x y : H) :
    toLp 2 (Complexification.ofReal (x + y)) =
      toLp 2 (Complexification.ofReal x) + toLp 2 (Complexification.ofReal y) := by
  apply ofLp_injective 2
  apply Complexification.ext <;> simp

variable (H) in
/-- Coordinatewise complex conjugation `x + i y ↦ x - i y` on the Hilbert `L²` complexification
`WithLp 2 (TauCeti.Complexification H)` as an antiunitary isometric equivalence. -/
@[expose] def complexificationConjL2 :
    WithLp 2 (Complexification H) ≃ₗᵢ⋆[ℂ] WithLp 2 (Complexification H) where
  toFun z := toLp 2 (Complexification.conj H z.ofLp)
  invFun z := toLp 2 (Complexification.conj H z.ofLp)
  left_inv z := by
    apply ofLp_injective 2
    exact Complexification.conj_conj z.ofLp
  right_inv z := by
    apply ofLp_injective 2
    exact Complexification.conj_conj z.ofLp
  map_add' z w := by
    apply ofLp_injective 2
    exact (Complexification.conj H).map_add z.ofLp w.ofLp
  map_smul' c z := by
    apply ofLp_injective 2
    exact (Complexification.conj H).map_smulₛₗ c z.ofLp
  norm_map' z := by
    change ‖toLp 2 (Complexification.conj H z.ofLp)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
      complexification_norm_sq_eq]
    simp [Complexification.conj_re, Complexification.conj_im]

theorem complexificationConjL2_apply (z : WithLp 2 (Complexification H)) :
    complexificationConjL2 H z = toLp 2 (Complexification.conj H z.ofLp) := rfl

@[simp]
theorem complexificationConjL2_symm :
    (complexificationConjL2 H).symm = complexificationConjL2 H :=
  LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.ext fun _ ↦ rfl)

@[simp]
theorem complexificationConjL2_apply_apply (z : WithLp 2 (Complexification H)) :
    complexificationConjL2 H (complexificationConjL2 H z) = z := by
  apply ofLp_injective 2
  simp [complexificationConjL2_apply, Complexification.conj_conj]

@[simp]
theorem complexificationConjL2_toLp_ofReal (x : H) :
    complexificationConjL2 H (toLp 2 (Complexification.ofReal x)) =
      toLp 2 (Complexification.ofReal x) := by
  apply ofLp_injective 2
  simp [complexificationConjL2_apply, Complexification.conj_ofReal]

theorem complexificationConjL2_eq_self_iff (z : WithLp 2 (Complexification H)) :
    complexificationConjL2 H z = z ↔ z.ofLp.im = 0 := by
  constructor
  · intro h
    have him := congrArg (fun w : WithLp 2 (Complexification H) ↦ w.ofLp.im) h
    simp only [complexificationConjL2_apply, ofLp_toLp, Complexification.conj_im] at him
    have h2 : (2 : ℝ) • z.ofLp.im = 0 := by
      rw [two_smul]
      nth_rw 1 [← him]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro h
    apply ofLp_injective 2
    apply Complexification.ext
    · simp [complexificationConjL2_apply, Complexification.conj_re]
    · simp [complexificationConjL2_apply, Complexification.conj_im, h]

end ConjugationAndLowerBound

section RealComplexificationInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_complexificationConjL2 (z w : WithLp 2 (Complexification H)) :
    ⟪complexificationConjL2 H z, complexificationConjL2 H w⟫_ℂ = ⟪w, z⟫_ℂ := by
  apply Complex.ext
  · simp [complexificationConjL2_apply, complexification_re_inner, Complexification.conj_re,
      Complexification.conj_im, real_inner_comm]
  · simp only [complexification_im_inner, complexificationConjL2_apply, Complexification.conj_re,
      Complexification.conj_im, inner_neg_right, inner_neg_left, real_inner_comm]
    ring

private lemma real_decomp_complexification (z : WithLp 2 (Complexification H)) :
    (2 : ℂ) • toLp 2 (Complexification.ofReal z.ofLp.re) = z + complexificationConjL2 H z := by
  apply ofLp_injective 2
  apply Complexification.ext
  · simp [complexificationConjL2_apply, Complexification.conj_re, two_smul]
  · simp [complexificationConjL2_apply, Complexification.smul_im, Complexification.conj_im]

private lemma imag_decomp_complexification (z : WithLp 2 (Complexification H)) :
    ((2 : ℂ) * Complex.I) • toLp 2 (Complexification.ofReal z.ofLp.im) =
      z - complexificationConjL2 H z := by
  apply ofLp_injective 2
  apply Complexification.ext
  · simp [complexificationConjL2_apply, Complexification.smul_re, Complexification.conj_re]
  · simp [complexificationConjL2_apply, Complexification.smul_im, Complexification.conj_im,
      two_smul]

/-- Complexification preserves lower bounds: `A.HasLowerBound c → A.complexifyL2.HasLowerBound c`.
-/
theorem HasLowerBound.complexifyL2 {A : H →ₗ.[ℝ] H} {c : ℝ} (hA_lb : A.HasLowerBound c) :
    A.complexifyL2.HasLowerBound c := fun z ↦ by
  have hre := hA_lb.le_inner_real
    ⟨z.val.ofLp.re, ((A.mem_complexifyL2_domain _).mp z.2).1⟩
  have him := hA_lb.le_inner_real
    ⟨z.val.ofLp.im, ((A.mem_complexifyL2_domain _).mp z.2).2⟩
  dsimp only [Submodule.coe_mk] at hre him
  rw [RCLike.re_to_complex, complexification_re_inner, complexifyL2_apply_re,
    complexifyL2_apply_im, complexification_norm_sq_eq]
  linarith

/-- A real operator has lower bound `c` if and only if its Hilbert complexification does. -/
@[simp]
theorem hasLowerBound_complexifyL2_iff {A : H →ₗ.[ℝ] H} {c : ℝ} :
    A.complexifyL2.HasLowerBound c ↔ A.HasLowerBound c := by
  refine ⟨fun h x ↦ ?_, HasLowerBound.complexifyL2⟩
  have hz := h ⟨toLp 2 (Complexification.ofReal (x : H)), by simp [x.2]⟩
  rw [RCLike.re_to_complex, complexification_norm_toLp_ofReal,
    complexifyL2_ofReal A x, complexification_re_inner] at hz
  simpa using hz

/-- A real operator is nonnegative if and only if its Hilbert complexification is nonnegative. -/
@[simp]
theorem isNonnegative_complexifyL2_iff {A : H →ₗ.[ℝ] H} :
    A.complexifyL2.IsNonnegative ↔ A.IsNonnegative := by
  simp [isNonnegative_def]

end RealComplexificationInner

/-! ### Section 2: Conjugation Symmetry of Spectral PVM and Fractional Powers -/

section SpectralConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mem_complexifyL2_domain_conj_iff (A : H →ₗ.[ℝ] H)
    (z : WithLp 2 (Complexification H)) :
    complexificationConjL2 H z ∈ A.complexifyL2.domain ↔ z ∈ A.complexifyL2.domain := by
  simp [complexificationConjL2_apply, Complexification.conj_re, Complexification.conj_im]

omit [CompleteSpace H] in
private lemma complexifyL2_conj_apply (A : H →ₗ.[ℝ] H) (z : A.complexifyL2.domain) :
    A.complexifyL2 ⟨complexificationConjL2 H (z : WithLp 2 (Complexification H)),
      (mem_complexifyL2_domain_conj_iff A _).mpr z.2⟩ =
      complexificationConjL2 H (A.complexifyL2 z) := by
  apply ofLp_injective 2
  apply Complexification.ext
  · simp [complexificationConjL2_apply, Complexification.conj_re, complexifyL2_apply_re]
  · simp only [complexifyL2_apply_im, complexificationConjL2_apply, ofLp_toLp,
      Complexification.conj_im]
    rw [← LinearPMap.map_neg]
    congr 1

/-- Conjugation intertwines the resolvent of `A.complexifyL2` via `z ↦ star z`. -/
theorem complexificationConjL2_resolvent {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {z : ℂ}
    (hz : z ∈ A.complexifyL2.resolventSet) (w : WithLp 2 (Complexification H)) :
    complexificationConjL2 H (A.complexifyL2.resolvent z w) =
      A.complexifyL2.resolvent (star z) (complexificationConjL2 H w) := by
  have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
  have hz' : star z ∈ A.complexifyL2.resolventSet := hA_ℂ.conj_mem_resolventSet hz
  set u := A.complexifyL2.resolvent z w
  have hu_dom : u ∈ A.complexifyL2.domain := resolvent_mem_domain hz w
  have hu_eq : z • u - A.complexifyL2 ⟨u, hu_dom⟩ = w := smul_sub_apply_resolvent hz w
  have hcu_dom : complexificationConjL2 H u ∈ A.complexifyL2.domain :=
    (mem_complexifyL2_domain_conj_iff A u).mpr hu_dom
  have hres := resolvent_smul_sub_apply hz' ⟨complexificationConjL2 H u, hcu_dom⟩
  have hsmul : (complexificationConjL2 H) (z • u) = star z • complexificationConjL2 H u :=
    (complexificationConjL2 H).map_smulₛₗ z u
  have hconj : star z • complexificationConjL2 H u -
      A.complexifyL2 ⟨complexificationConjL2 H u, hcu_dom⟩ = complexificationConjL2 H w := by
    rw [← hsmul, complexifyL2_conj_apply A ⟨u, hu_dom⟩,
      ← (complexificationConjL2 H).map_sub, hu_eq]
  rw [hconj] at hres
  exact hres.symm

private def conjCLM
    (T : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) :
    WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ complexificationConjL2 H (T (complexificationConjL2 H x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, (complexificationConjL2 H).map_smulₛₗ,
          T.map_smul, Complex.conj_conj] }
    ‖T‖ fun x ↦ by
      change ‖complexificationConjL2 H (T (complexificationConjL2 H x))‖ ≤ ‖T‖ * ‖x‖
      rw [(complexificationConjL2 H).norm_map]
      exact (T.le_opNorm _).trans_eq (by rw [(complexificationConjL2 H).norm_map])

omit [CompleteSpace H] in
private lemma conjCLM_apply
    (T : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H))
    (x : WithLp 2 (Complexification H)) :
    conjCLM T x = complexificationConjL2 H (T (complexificationConjL2 H x)) := rfl

omit [CompleteSpace H] in
private lemma continuous_conjCLM :
    Continuous
      (conjCLM : (WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) →
        (WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H))) := by
  let f : (WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) →+
      (WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) :=
    { toFun := conjCLM
      map_zero' := by ext x; simp [conjCLM_apply]
      map_add' := fun T₁ T₂ ↦ by ext x; simp [conjCLM_apply] }
  exact AddMonoidHomClass.continuous_of_bound f 1 fun T ↦ by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖complexificationConjL2 H (T (complexificationConjL2 H x))‖ ≤ ‖T‖ * ‖x‖
    rw [(complexificationConjL2 H).norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [(complexificationConjL2 H).norm_map])

private def conjPVM (P : ProjValMeasure ℝ (WithLp 2 (Complexification H))) :
    ProjValMeasure ℝ (WithLp 2 (Complexification H)) where
  proj B hB := conjCLM (P.proj B hB)
  diag ξ := P.diag (complexificationConjL2 H ξ)
  diag_finite ξ := P.diag_finite _
  inner_proj B hB ξ := by
    rw [conjCLM_apply]
    nth_rw 1 [← complexificationConjL2_apply_apply ξ]
    rw [inner_complexificationConjL2, P.inner_proj_apply_left]
  proj_univ := by
    ext x
    simp [conjCLM_apply, P.proj_univ]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext x
    simp only [mul_apply_eq_comp, conjCLM_apply, complexificationConjL2_apply_apply]
    change complexificationConjL2 H
      ((P.proj B₁ hB₁ * P.proj B₂ hB₂) (complexificationConjL2 H x)) = _
    rw [P.proj_inter]

private lemma simpleFunc_eq_sum_indicator {X : Type*} [MeasurableSpace X]
    (s : SimpleFunc X ℂ) :
    BoundedBorelFunction.ofSimpleFunc s =
      ∑ c ∈ s.range,
        c • BoundedBorelFunction.indicator (s ⁻¹' {c}) (s.measurableSet_fiber c) 1 := by
  ext x
  have hsum : ∀ (S : Finset ℂ) (f : ℂ → BoundedBorelFunction X),
      (∑ c ∈ S, f c) x = ∑ c ∈ S, f c x := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [BoundedBorelFunction.zero_apply]
    | insert a S ha ih => simp [Finset.sum_insert ha, BoundedBorelFunction.add_apply, ih]
  rw [BoundedBorelFunction.ofSimpleFunc_apply, hsum, Finset.sum_eq_single (s x)]
  · simp [BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply]
  · intro c _ hne
    have hnot : x ∉ s ⁻¹' {c} := by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne.symm
    simp [BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply, hnot]
  · intro hx
    exact False.elim (hx (s.mem_range_self x))

private lemma indicator_one_star {X : Type*} [MeasurableSpace X]
    (B : Set X) (hB : MeasurableSet B) :
    star (BoundedBorelFunction.indicator B hB (1 : BoundedBorelFunction X)) =
      BoundedBorelFunction.indicator B hB 1 := by
  ext x
  by_cases hx : x ∈ B <;> simp [BoundedBorelFunction.star_apply, hx]

private lemma star_simpleFunc_eq_sum_indicator {X : Type*} [MeasurableSpace X]
    (s : SimpleFunc X ℂ) :
    star (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, (star c) •
        BoundedBorelFunction.indicator (s ⁻¹' {c}) (s.measurableSet_fiber c) 1 := by
  rw [simpleFunc_eq_sum_indicator, star_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [star_smul, indicator_one_star]

private lemma conjPVM_integral (P : ProjValMeasure ℝ (WithLp 2 (Complexification H)))
    (f : BoundedBorelFunction ℝ) :
    (conjPVM P).integral f = conjCLM (P.integral (star f)) := by
  let Φ : BoundedBorelFunction ℝ →
      (WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) :=
    fun g ↦ conjCLM (P.integral (star g))
  have hΦ_cont : Continuous Φ :=
    continuous_conjCLM.comp (P.continuous_integral.comp continuous_star)
  have hΦ_eq := (conjPVM P).eq_integral_of_continuous hΦ_cont fun s ↦ by
    dsimp [Φ]
    rw [star_simpleFunc_eq_sum_indicator, (conjPVM P).integral_ofSimpleFunc, map_sum]
    ext x
    rw [conjCLM_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [_root_.map_sum (complexificationConjL2 H)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [_root_.map_smul, FunLike.coe_smul, Pi.smul_apply,
      (complexificationConjL2 H).map_smulₛₗ, Complex.star_def, Complex.conj_conj,
      P.integral_indicator]
    rfl
  exact (congrFun hΦ_eq f).symm

/-- Conjugation commutes with every spectral projection of `A.complexifyL2`. -/
theorem complexificationConjL2_spectralPVM_proj {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (B : Set ℝ) (hB : MeasurableSet B) (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    complexificationConjL2 H ((A.complexifyL2.spectralPVM hA_ℂ).proj B hB z) =
      (A.complexifyL2.spectralPVM hA_ℂ).proj B hB (complexificationConjL2 H z) := by
  have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
  set P := A.complexifyL2.spectralPVM hA_ℂ
  have hnegI : (-Complex.I).im ≠ 0 := by simp
  have hI : (Complex.I).im ≠ 0 := by simp
  have hres_sym_eq : ∀ {w : ℂ} (hw : w.im ≠ 0),
      ProjValMeasure.resolventSymbol w hw = resolventSymbol w hw := fun hw ↦ by
    ext r
    simp [ProjValMeasure.resolventSymbol_apply, resolventSymbol_apply]
  have hstar_res : star (resolventSymbol (-Complex.I) hnegI) = resolventSymbol Complex.I hI := by
    ext r
    simp [BoundedBorelFunction.star_apply, resolventSymbol_apply]
  have hQ_res : (conjPVM P).integral (ProjValMeasure.resolventSymbol (-Complex.I) hnegI) =
      A.complexifyL2.resolvent (-Complex.I) := by
    rw [hres_sym_eq hnegI, conjPVM_integral, hstar_res, spectralPVM_resolvent hA_ℂ hI]
    ext x
    rw [conjCLM_apply, complexificationConjL2_resolvent hA (hA_ℂ.I_mem_resolventSet)]
    simp
  have hP_res : P.integral (ProjValMeasure.resolventSymbol (-Complex.I) hnegI) =
      A.complexifyL2.resolvent (-Complex.I) := by
    rw [hres_sym_eq hnegI]
    exact spectralPVM_resolvent hA_ℂ hnegI
  have hP_eq_real : P = A.complexifyL2.realSpectralPVM hA_ℂ :=
    eq_realSpectralPVM_of_integral_resolvent hA_ℂ hP_res
  have hQ_eq_real : conjPVM P = A.complexifyL2.realSpectralPVM hA_ℂ :=
    eq_realSpectralPVM_of_integral_resolvent hA_ℂ hQ_res
  have hQP : conjPVM P = P := hQ_eq_real.trans hP_eq_real.symm
  have hproj := congrArg (fun M : ProjValMeasure ℝ _ ↦ M.proj B hB (complexificationConjL2 H z)) hQP
  simp only [conjPVM, conjCLM_apply, complexificationConjL2_apply_apply] at hproj
  exact hproj

/-- Conjugation preserves the diagonal spectral measure of `A.complexifyL2`. -/
theorem spectralPVM_diag_complexificationConjL2 {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    (A.complexifyL2.spectralPVM hA_ℂ).diag (complexificationConjL2 H z) =
      (A.complexifyL2.spectralPVM hA_ℂ).diag z := by
  have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
  refine Measure.ext fun B hB ↦ ?_
  have h1 := ((A.complexifyL2.spectralPVM hA_ℂ).norm_sq_proj_apply B hB
    (complexificationConjL2 H z))
  have h2 := ((A.complexifyL2.spectralPVM hA_ℂ).norm_sq_proj_apply B hB z)
  rw [← complexificationConjL2_spectralPVM_proj hA B hB z,
    (complexificationConjL2 H).norm_map] at h1
  have hreal : ((A.complexifyL2.spectralPVM hA_ℂ).diag (complexificationConjL2 H z) B).toReal =
      ((A.complexifyL2.spectralPVM hA_ℂ).diag z B).toReal := h1.symm.trans h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ B) (measure_ne_top _ B)).mp hreal

/-- Conjugation commutes with spectral integrals of real-valued bounded Borel symbols. -/
theorem complexificationConjL2_spectralPVM_integral_ofReal {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {f : BoundedBorelFunction ℝ} (hf : star f = f) (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    complexificationConjL2 H ((A.complexifyL2.spectralPVM hA_ℂ).integral f z) =
      (A.complexifyL2.spectralPVM hA_ℂ).integral f (complexificationConjL2 H z) := by
  have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
  set P := A.complexifyL2.spectralPVM hA_ℂ
  have hQP : conjPVM P = P := by
    refine ProjValMeasure.ext fun B hB ↦ ?_
    ext x
    simp only [conjPVM, conjCLM_apply]
    rw [complexificationConjL2_spectralPVM_proj hA B hB (complexificationConjL2 H x),
      complexificationConjL2_apply_apply]
  have hint : (conjPVM P).integral f (complexificationConjL2 H z) =
      P.integral f (complexificationConjL2 H z) := by rw [hQP]
  rw [conjPVM_integral, conjCLM_apply, hf, complexificationConjL2_apply_apply] at hint
  exact hint

/-- Conjugation commutes with bounded inverse fractional powers `invRpow A_ℂ`. -/
theorem complexificationConjL2_invRpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p) (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    complexificationConjL2 H (invRpow A.complexifyL2 hA_ℂ c hc p hp z) =
      invRpow A.complexifyL2 hA_ℂ c hc p hp (complexificationConjL2 H z) := by
  dsimp only
  rw [invRpow_def]
  apply complexificationConjL2_spectralPVM_integral_ofReal hA
  ext r
  simp [invRpowSymbol_apply]

/-- Inverse fractional powers `A_ℂ^(-p)` preserve the real subspace `H ⊂ H_ℂ`. -/
theorem invRpow_complexifyL2_ofReal_im {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p) (x : H) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    (invRpow A.complexifyL2 hA_ℂ c hc p hp (toLp 2 (Complexification.ofReal x))).ofLp.im = 0 := by
  rw [← complexificationConjL2_eq_self_iff, complexificationConjL2_invRpow hA hc hp,
    complexificationConjL2_toLp_ofReal]

/-- Conjugation preserves the domain of `A_ℂ^p`. -/
theorem mem_rpow_complexifyL2_domain_conj_iff {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (p : ℝ) (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    have hA_ℂ_nn : A.complexifyL2.IsNonnegative := isNonnegative_complexifyL2_iff.mpr hA_nn
    complexificationConjL2 H z ∈ (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain ↔
      z ∈ (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain := by
  simp only [mem_rpow_domain_iff, spectralPVM_diag_complexificationConjL2 hA]

/-- Conjugation commutes with unbounded fractional powers `A_ℂ^p`. -/
theorem complexificationConjL2_rpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (p : ℝ)
    (z : (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
      (isNonnegative_complexifyL2_iff.mpr hA_nn) p).domain) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    have hA_ℂ_nn : A.complexifyL2.IsNonnegative := isNonnegative_complexifyL2_iff.mpr hA_nn
    complexificationConjL2 H (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p z) =
      A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p
        ⟨complexificationConjL2 H (z : WithLp 2 (Complexification H)),
          (mem_rpow_complexifyL2_domain_conj_iff hA hA_nn p _).mpr z.2⟩ := by
  have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
  have hA_ℂ_nn : A.complexifyL2.IsNonnegative := isNonnegative_complexifyL2_iff.mpr hA_nn
  set z' : (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain :=
    ⟨complexificationConjL2 H (z : WithLp 2 (Complexification H)),
      (mem_rpow_complexifyL2_domain_conj_iff hA hA_nn p _).mpr z.2⟩
  have h1 := ((complexificationConjL2 H).continuous.tendsto _).comp
    (tendsto_rpow_apply hA_ℂ hA_ℂ_nn p z)
  have h2 := tendsto_rpow_apply hA_ℂ hA_ℂ_nn p z'
  have hcut : ∀ n : ℕ,
      complexificationConjL2 H ((A.complexifyL2.spectralPVM hA_ℂ).integral
        (borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p) n) (z : _)) =
      (A.complexifyL2.spectralPVM hA_ℂ).integral
        (borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p) n) (z' : _) := by
    intro n
    apply complexificationConjL2_spectralPVM_integral_ofReal hA
    ext r
    simp only [BoundedBorelFunction.star_apply, borelCutSymbol_apply]
    split_ifs <;> simp
  exact tendsto_nhds_unique (h1.congr fun n ↦ (hcut n)) h2

/-- Unbounded fractional powers `A_ℂ^p` preserve real vectors `H ⊂ H_ℂ`. -/
theorem rpow_complexifyL2_ofReal_im {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (p : ℝ) {x : H}
    (hx : toLp 2 (Complexification.ofReal x) ∈
      (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        (isNonnegative_complexifyL2_iff.mpr hA_nn) p).domain) :
    (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
      (isNonnegative_complexifyL2_iff.mpr hA_nn) p
      ⟨toLp 2 (Complexification.ofReal x), hx⟩).ofLp.im = 0 := by
  rw [← complexificationConjL2_eq_self_iff, complexificationConjL2_rpow hA hA_nn p]
  congr 1
  exact Subtype.ext (complexificationConjL2_toLp_ofReal x)

/-- Coordinate characterization of membership in `dom(A_ℂ^p)`: a complexified vector lies in
`dom(A_ℂ^p)` if and only if both its real and imaginary parts do. -/
theorem mem_rpow_complexifyL2_domain_iff_re_im {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (p : ℝ) (z : WithLp 2 (Complexification H)) :
    have hA_ℂ : IsSelfAdjoint A.complexifyL2 := (isSelfAdjoint_complexifyL2_iff A).mpr hA
    have hA_ℂ_nn : A.complexifyL2.IsNonnegative := isNonnegative_complexifyL2_iff.mpr hA_nn
    z ∈ (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain ↔
      toLp 2 (Complexification.ofReal z.ofLp.re) ∈ (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain ∧
      toLp 2 (Complexification.ofReal z.ofLp.im) ∈
        (A.complexifyL2.rpow hA_ℂ hA_ℂ_nn p).domain := by
  set D := (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
    (isNonnegative_complexifyL2_iff.mpr hA_nn) p).domain
  constructor
  · intro hz
    have hcz : complexificationConjL2 H z ∈ D :=
      (mem_rpow_complexifyL2_domain_conj_iff hA hA_nn p z).mpr hz
    have h2re : (2 : ℂ) • toLp 2 (Complexification.ofReal z.ofLp.re) ∈ D := by
      rw [real_decomp_complexification]
      exact D.add_mem hz hcz
    have h2im : ((2 : ℂ) * Complex.I) • toLp 2 (Complexification.ofReal z.ofLp.im) ∈ D := by
      rw [imag_decomp_complexification]
      exact D.sub_mem hz hcz
    have hre : toLp 2 (Complexification.ofReal z.ofLp.re) ∈ D := by
      have h := D.smul_mem (2 : ℂ)⁻¹ h2re
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using h
    have him : toLp 2 (Complexification.ofReal z.ofLp.im) ∈ D := by
      have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      have h := D.smul_mem ((2 : ℂ) * Complex.I)⁻¹ h2im
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using h
    exact ⟨hre, him⟩
  · rintro ⟨hre, him⟩
    have hz : z = toLp 2 (Complexification.ofReal z.ofLp.re) +
        Complex.I • toLp 2 (Complexification.ofReal z.ofLp.im) := by
      apply ofLp_injective 2
      apply Complexification.ext <;> simp [Complexification.smul_re, Complexification.smul_im]
    rw [hz]
    exact D.add_mem hre (D.smul_mem Complex.I him)

end SpectralConjugation

/-! ### Section 3: Real Fractional Powers and `RealLeftDefiniteSpace` -/

section RealLeftDefinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma real_eq_re_of_im_zero {z : WithLp 2 (Complexification H)}
    (him : z.ofLp.im = 0) :
    toLp 2 (Complexification.ofReal z.ofLp.re) = z := by
  apply ofLp_injective 2
  apply Complexification.ext <;> simp [him]

/-- The bounded **real inverse fractional power** `A ^ (-p) : H →L[ℝ] H` (`p ≥ 0`) of a
strictly positive self-adjoint real operator `A : H →ₗ.[ℝ] H` with `A.HasLowerBound c`
(`0 < c`), obtained by restricting `invRpow A.complexifyL2` to `H ⊂ H_ℂ`. -/
def realInvRpow (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (_hA_lb : A.HasLowerBound c) (p : ℝ) (hp : 0 ≤ p) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
          (toLp 2 (Complexification.ofReal x))).ofLp.re
      map_add' := fun x y ↦ by
        rw [add_toLp_ofReal, ContinuousLinearMap.map_add, ofLp_add, Complexification.add_re]
      map_smul' := fun r x ↦ by
        rw [smul_toLp_ofReal, ContinuousLinearMap.map_smul, ofLp_smul, Complexification.smul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, RingHom.id_apply] }
    (c ^ (-p)) fun x ↦ by
      have hre_le :
          ‖(invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
            (toLp 2 (Complexification.ofReal x))).ofLp.re‖ ≤
          ‖invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
            (toLp 2 (Complexification.ofReal x))‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
        nlinarith [sq_nonneg
          ‖(invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
            (toLp 2 (Complexification.ofReal x))).ofLp.im‖]
      refine hre_le.trans ?_
      have hnorm := ContinuousLinearMap.le_opNorm
        (invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp)
        (toLp 2 (Complexification.ofReal x))
      rw [complexification_norm_toLp_ofReal] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (norm_invRpow_le ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc hp) (norm_nonneg x))

theorem realInvRpow_def (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) (hp : 0 ≤ p) (x : H) :
    realInvRpow A hA hc hA_lb p hp x =
      (invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
        (toLp 2 (Complexification.ofReal x))).ofLp.re := by
  unfold realInvRpow; rfl

@[simp]
theorem toLp_ofReal_realInvRpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p) (x : H) :
    toLp 2 (Complexification.ofReal (realInvRpow A hA hc hA_lb p hp x)) =
      invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
        (toLp 2 (Complexification.ofReal x)) := by
  rw [realInvRpow_def]
  exact real_eq_re_of_im_zero (invRpow_complexifyL2_ofReal_im hA hc hp x)

theorem norm_realInvRpow_le {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p) :
    ‖realInvRpow A hA hc hA_lb p hp‖ ≤ c ^ (-p) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hc.le (-p)) _

@[simp]
theorem realInvRpow_zero {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) :
    realInvRpow A hA hc hA_lb 0 le_rfl = ContinuousLinearMap.id ℝ H := by
  ext x
  rw [realInvRpow_def, invRpow_zero, one_apply_eq_self]
  simp

theorem realInvRpow_comp_realInvRpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (realInvRpow A hA hc hA_lb p hp).comp (realInvRpow A hA hc hA_lb q hq) =
      realInvRpow A hA hc hA_lb (p + q) (add_nonneg hp hq) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, realInvRpow_def, toLp_ofReal_realInvRpow,
    realInvRpow_def, ← invRpow_mul_invRpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc hp hq]
  rfl

theorem isSymmetric_realInvRpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p) (x y : H) :
    ⟪realInvRpow A hA hc hA_lb p hp x, y⟫_ℝ = ⟪x, realInvRpow A hA hc hA_lb p hp y⟫_ℝ := by
  have hsa :=
    (isSelfAdjoint_invRpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc hp).isSymmetric
  have h := congrArg Complex.re
    (hsa (toLp 2 (Complexification.ofReal x)) (toLp 2 (Complexification.ofReal y)))
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← toLp_ofReal_realInvRpow hA hc hA_lb hp x,
    ← toLp_ofReal_realInvRpow hA hc hA_lb hp y,
    complexification_re_inner, complexification_re_inner] at h
  simp only [Complexification.ofReal_re, Complexification.ofReal_im, inner_zero_right,
    add_zero] at h
  exact h

/-- Domain of the real unbounded fractional power `A ^ p` on `H`. -/
def realRpowDomain (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) : Submodule ℝ H where
  carrier :=
    {x : H | toLp 2 (Complexification.ofReal x) ∈
      (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p).domain}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, add_toLp_ofReal]
    exact Submodule.add_mem _ hx hy
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq, smul_toLp_ofReal]
    exact Submodule.smul_mem _ (r : ℂ) hx

@[simp]
theorem mem_realRpowDomain_iff {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) (x : H) :
    x ∈ realRpowDomain A hA hc hA_lb p ↔
      toLp 2 (Complexification.ofReal x) ∈
        (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p).domain :=
  Iff.rfl

/-- Real unbounded fractional power `A ^ p : H →ₗ.[ℝ] H` of a strictly positive self-adjoint
operator `A : H →ₗ.[ℝ] H`. -/
def realRpow (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) : H →ₗ.[ℝ] H where
  domain := realRpowDomain A hA hc hA_lb p
  toFun :=
    { toFun := fun x ↦
        (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p
          ⟨toLp 2 (Complexification.ofReal (x : H)),
            (mem_realRpowDomain_iff hA hc hA_lb p (x : H)).mp x.2⟩).ofLp.re
      map_add' := fun x y ↦ by
        set B := A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p
        have heq : (⟨toLp 2 (Complexification.ofReal
            ((x + y : realRpowDomain A hA hc hA_lb p) : H)),
            (mem_realRpowDomain_iff hA hc hA_lb p _).mp (x + y).2⟩ : B.domain) =
            ⟨toLp 2 (Complexification.ofReal (x : H)),
              (mem_realRpowDomain_iff hA hc hA_lb p (x : H)).mp x.2⟩ +
            ⟨toLp 2 (Complexification.ofReal (y : H)),
              (mem_realRpowDomain_iff hA hc hA_lb p (y : H)).mp y.2⟩ := by
          apply Subtype.ext
          exact add_toLp_ofReal (x : H) (y : H)
        rw [heq, LinearPMap.map_add]
        rfl
      map_smul' := fun r x ↦ by
        set B := A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p
        have heq : (⟨toLp 2 (Complexification.ofReal
            ((r • x : realRpowDomain A hA hc hA_lb p) : H)),
            (mem_realRpowDomain_iff hA hc hA_lb p _).mp (r • x).2⟩ : B.domain) =
            (r : ℂ) • ⟨toLp 2 (Complexification.ofReal (x : H)),
              (mem_realRpowDomain_iff hA hc hA_lb p (x : H)).mp x.2⟩ :=
          Subtype.ext (smul_toLp_ofReal r (x : H))
        rw [heq, LinearPMap.map_smul, ofLp_smul, Complexification.smul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_smul, sub_zero, RingHom.id_apply] }

@[simp]
theorem realRpow_domain (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) :
    (realRpow A hA hc hA_lb p).domain = realRpowDomain A hA hc hA_lb p := by
  unfold realRpow; rfl

theorem realRpow_apply_eq (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) (x : (realRpow A hA hc hA_lb p).domain) :
    realRpow A hA hc hA_lb p x =
      (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p
        ⟨toLp 2 (Complexification.ofReal (x : H)),
          (mem_realRpowDomain_iff hA hc hA_lb p (x : H)).mp
            (realRpow_domain A hA hc hA_lb p ▸ x.2)⟩).ofLp.re := by
  unfold realRpow; rfl

theorem toLp_ofReal_realRpow {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (p : ℝ) (x : (realRpow A hA hc hA_lb p).domain) :
    toLp 2 (Complexification.ofReal (realRpow A hA hc hA_lb p x)) =
      A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p
        ⟨toLp 2 (Complexification.ofReal (x : H)),
          (mem_realRpowDomain_iff hA hc hA_lb p (x : H)).mp
            (realRpow_domain A hA hc hA_lb p ▸ x.2)⟩ := by
  rw [realRpow_apply_eq]
  exact real_eq_re_of_im_zero
    (rpow_complexifyL2_ofReal_im hA (hA_lb.isNonnegative hc.le) p _)

@[simp]
theorem realRpow_one {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) :
    realRpow A hA hc hA_lb 1 = A := by
  have h1 : A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
      ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1 = A.complexifyL2 :=
    rpow_one _ _
  apply LinearPMap.ext
  · ext x
    simp [mem_realRpowDomain_iff, h1]
  · intro x hx1 hxA
    have hx_dom : toLp 2 (Complexification.ofReal x) ∈
        (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1).domain :=
      (mem_realRpowDomain_iff hA hc hA_lb 1 x).mp (realRpow_domain A hA hc hA_lb 1 ▸ hx1)
    have hre := congrArg (fun z : WithLp 2 (Complexification H) ↦ z.ofLp.re)
      (toLp_ofReal_realRpow hA hc hA_lb 1 ⟨x, hx1⟩)
    rw [ofLp_toLp, Complexification.ofReal_re] at hre
    rw [hre]
    have hdom1 : toLp 2 (Complexification.ofReal x) ∈ A.complexifyL2.domain := by
      rw [mem_complexifyL2_domain]; simp [hxA]
    have happly : A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1
        ⟨toLp 2 (Complexification.ofReal x), hx_dom⟩ =
        A.complexifyL2 ⟨toLp 2 (Complexification.ofReal x), hdom1⟩ :=
      (LinearPMap.dExt_iff.mp h1).2 rfl
    rw [happly]
    simp

theorem realInvRpow_mem_realRpow_domain {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p) (x : H) :
    realInvRpow A hA hc hA_lb p hp x ∈ (realRpow A hA hc hA_lb p).domain := by
  rw [realRpow_domain, mem_realRpowDomain_iff, toLp_ofReal_realInvRpow]
  exact invRpow_mem_rpow_domain ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
    (hasLowerBound_complexifyL2_iff.mpr hA_lb) hp _

@[simp]
theorem realRpow_realInvRpow_apply {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p) (x : H) :
    realRpow A hA hc hA_lb p
      ⟨realInvRpow A hA hc hA_lb p hp x, realInvRpow_mem_realRpow_domain hA hc hA_lb hp x⟩ = x := by
  have heq : toLp 2 (Complexification.ofReal (realRpow A hA hc hA_lb p
      ⟨realInvRpow A hA hc hA_lb p hp x, realInvRpow_mem_realRpow_domain hA hc hA_lb hp x⟩)) =
      toLp 2 (Complexification.ofReal x) := by
    rw [toLp_ofReal_realRpow]
    have hsub : (⟨toLp 2 (Complexification.ofReal (realInvRpow A hA hc hA_lb p hp x)),
        (mem_realRpowDomain_iff hA hc hA_lb p _).mp
          (realRpow_domain A hA hc hA_lb p ▸ realInvRpow_mem_realRpow_domain hA hc hA_lb hp x)⟩ :
        (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) p).domain) =
        ⟨invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc p hp
          (toLp 2 (Complexification.ofReal x)),
          invRpow_mem_rpow_domain _ hc (hasLowerBound_complexifyL2_iff.mpr hA_lb) hp _⟩ :=
      Subtype.ext (toLp_ofReal_realInvRpow hA hc hA_lb hp x)
    rw [hsub, rpow_invRpow_apply ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
      (hasLowerBound_complexifyL2_iff.mpr hA_lb) hp]
  have hre := congrArg (fun z : WithLp 2 (Complexification H) ↦ z.ofLp.re) heq
  simpa using hre

@[simp]
theorem realInvRpow_realRpow_apply {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) {p : ℝ} (hp : 0 ≤ p)
    (x : (realRpow A hA hc hA_lb p).domain) :
    realInvRpow A hA hc hA_lb p hp (realRpow A hA hc hA_lb p x) = (x : H) := by
  have heq : toLp 2 (Complexification.ofReal
      (realInvRpow A hA hc hA_lb p hp (realRpow A hA hc hA_lb p x))) =
      toLp 2 (Complexification.ofReal (x : H)) := by
    rw [toLp_ofReal_realInvRpow, toLp_ofReal_realRpow,
      invRpow_rpow_apply ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
        (hasLowerBound_complexifyL2_iff.mpr hA_lb) hp]
  have hre := congrArg (fun z : WithLp 2 (Complexification H) ↦ z.ofLp.re) heq
  simpa using hre

theorem realInvRpow_one_mem_domain {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (x : H) :
    realInvRpow A hA hc hA_lb 1 zero_le_one x ∈ A.domain := by
  have hmem := realInvRpow_mem_realRpow_domain hA hc hA_lb zero_le_one x
  rwa [realRpow_one hA hc hA_lb] at hmem

@[simp]
theorem apply_realInvRpow_one {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (x : H) :
    A ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x,
      realInvRpow_one_mem_domain hA hc hA_lb x⟩ = x := by
  have h1 := realRpow_realInvRpow_apply hA hc hA_lb zero_le_one x
  have hdom : realRpow A hA hc hA_lb 1
      ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x,
        realInvRpow_mem_realRpow_domain hA hc hA_lb zero_le_one x⟩ =
      A ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x,
        realInvRpow_one_mem_domain hA hc hA_lb x⟩ :=
    (LinearPMap.dExt_iff.mp (realRpow_one hA hc hA_lb)).2 rfl
  exact hdom.symm.trans h1

/-- The `r`-th **real left-definite space** `H_r = (dom(A^(r/2)), ⟪·, ·⟫_r)` (`r > 0`) associated
with a strictly positive self-adjoint operator `A : H →ₗ.[ℝ] H` (`A.HasLowerBound c`, `0 < c`)
on a real Hilbert space `H`. -/
@[ext]
structure RealLeftDefiniteSpace (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hA_lb : A.HasLowerBound c) (r : ℝ) (_hr : 0 < r) where
  /-- Underlying vector in the real ambient Hilbert space `H`. -/
  val : H
  /-- Membership of the underlying vector in `dom(A^(r / 2))`. -/
  mem : val ∈ realRpowDomain A hA hc hA_lb (r / 2)

namespace RealLeftDefiniteSpace

section Instances

variable {A : H →ₗ.[ℝ] H} {hA : IsSelfAdjoint A} {c : ℝ} {hc : 0 < c}
  {hA_lb : A.HasLowerBound c} {r : ℝ} {hr : 0 < r}

instance instCoeOut : CoeOut (RealLeftDefiniteSpace A hA hc hA_lb r hr) H where
  coe x := x.val

@[simp]
theorem coe_mk (v : H) (hv : v ∈ realRpowDomain A hA hc hA_lb (r / 2)) :
    ((⟨v, hv⟩ : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = v := rfl

theorem coe_injective :
    Function.Injective (fun x : RealLeftDefiniteSpace A hA hc hA_lb r hr ↦ (x : H)) := by
  intro x y hxy
  exact RealLeftDefiniteSpace.ext hxy

instance instZero : Zero (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨⟨0, Submodule.zero_mem _⟩⟩

instance instAdd : Add (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.mem y.mem⟩⟩

instance instNeg : Neg (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.mem⟩⟩

instance instSub : Sub (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.mem y.mem⟩⟩

instance instSMulNat : SMul ℕ (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun n x ↦ ⟨n • x.val, by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact Submodule.smul_mem _ (n : ℝ) x.mem⟩⟩

instance instSMulInt : SMul ℤ (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun n x ↦ ⟨n • x.val, by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ (n : ℝ) x.mem⟩⟩

instance instSMulReal : SMul ℝ (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun a x ↦ ⟨a • x.val, Submodule.smul_mem _ a x.mem⟩⟩

@[simp]
theorem coe_zero : ((0 : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = 0 := rfl

@[simp]
theorem coe_add (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ((x + y : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = (x : H) + (y : H) := rfl

@[simp]
theorem coe_neg (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ((-x : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = -(x : H) := rfl

@[simp]
theorem coe_sub (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ((x - y : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = (x : H) - (y : H) := rfl

@[simp]
theorem coe_smul (a : ℝ) (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ((a • x : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = a • (x : H) := rfl

instance instAddCommGroup :
    AddCommGroup (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  Function.Injective.addCommGroup RealLeftDefiniteSpace.val coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' RealLeftDefiniteSpace.val fun _ _ ↦ rfl)
    coe_injective (fun _ _ ↦ rfl)

/-- Action `A^(r / 2) x` in the real ambient Hilbert space `H`. -/
def halfRpowApply (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) : H :=
  realRpow A hA hc hA_lb (r / 2) ⟨x.val, (realRpow_domain A hA hc hA_lb (r / 2)).symm ▸ x.mem⟩

theorem halfRpowApply_def (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    x.halfRpowApply = realRpow A hA hc hA_lb (r / 2)
      ⟨x.val, (realRpow_domain A hA hc hA_lb (r / 2)).symm ▸ x.mem⟩ := by
  unfold halfRpowApply; rfl

@[simp]
theorem halfRpowApply_zero : (0 : RealLeftDefiniteSpace A hA hc hA_lb r hr).halfRpowApply = 0 :=
  LinearPMap.map_zero _

@[simp]
theorem halfRpowApply_add (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    (x + y).halfRpowApply = x.halfRpowApply + y.halfRpowApply :=
  LinearPMap.map_add (realRpow A hA hc hA_lb (r / 2))
    ⟨x.val, (realRpow_domain A hA hc hA_lb (r / 2)).symm ▸ x.mem⟩
    ⟨y.val, (realRpow_domain A hA hc hA_lb (r / 2)).symm ▸ y.mem⟩

@[simp]
theorem halfRpowApply_smul (a : ℝ) (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    (a • x).halfRpowApply = a • x.halfRpowApply :=
  LinearPMap.map_smul (realRpow A hA hc hA_lb (r / 2)) a
    ⟨x.val, (realRpow_domain A hA hc hA_lb (r / 2)).symm ▸ x.mem⟩

theorem halfRpowApply_injective :
    Function.Injective (halfRpowApply (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb)
      (r := r) (hr := hr)) := by
  intro x y hxy
  apply coe_injective
  have h := congrArg (realInvRpow A hA hc hA_lb (r / 2) (half_pos hr).le) hxy
  simpa only [halfRpowApply_def, realInvRpow_realRpow_apply] using h

/-- Canonical real-linear isometric embedding into the complex left-definite space
`LeftDefiniteSpace A.complexifyL2 ... r hr`. -/
def toComplex (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    LeftDefiniteSpace A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
      (hasLowerBound_complexifyL2_iff.mpr hA_lb) r hr :=
  ⟨⟨toLp 2 (Complexification.ofReal x.val),
    (mem_realRpowDomain_iff hA hc hA_lb (r / 2) x.val).mp x.mem⟩⟩

@[simp]
theorem coe_toComplex (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    (x.toComplex : WithLp 2 (Complexification H)) = toLp 2 (Complexification.ofReal x.val) := by
  unfold toComplex; rfl

instance instNormedAddCommGroup :
    NormedAddCommGroup (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  NormedAddCommGroup.induced (RealLeftDefiniteSpace A hA hc hA_lb r hr) H
    (AddMonoidHom.mk' halfRpowApply halfRpowApply_add) halfRpowApply_injective

instance instNormedSpace : NormedSpace ℝ (RealLeftDefiniteSpace A hA hc hA_lb r hr) where
  norm_smul_le a x := by
    change ‖(a • x).halfRpowApply‖ ≤ ‖a‖ * ‖x.halfRpowApply‖
    rw [halfRpowApply_smul, norm_smul]

instance instInner : Inner ℝ (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  ⟨fun x y ↦ ⟪x.halfRpowApply, y.halfRpowApply⟫_ℝ⟩

instance instInnerProductSpace :
    InnerProductSpace ℝ (RealLeftDefiniteSpace A hA hc hA_lb r hr) where
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.halfRpowApply
  conj_inner_symm x y :=
    InnerProductSpace.conj_inner_symm (𝕜 := ℝ) x.halfRpowApply y.halfRpowApply
  add_left x y z := by
    change ⟪(x + y).halfRpowApply, z.halfRpowApply⟫_ℝ = _
    rw [halfRpowApply_add, inner_add_left]; rfl
  smul_left x y a := by
    change ⟪(a • x).halfRpowApply, y.halfRpowApply⟫_ℝ = _
    rw [halfRpowApply_smul, real_inner_smul_left]; rfl

/-- Explicit formula `⟪x, y⟫_r = ⟪A^(r/2) x, A^(r/2) y⟫_H` on `RealLeftDefiniteSpace`. -/
theorem inner_def (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ⟪x, y⟫_ℝ = ⟪x.halfRpowApply, y.halfRpowApply⟫_ℝ := rfl

private lemma halfRpowApply_toComplex (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    LeftDefiniteSpace.halfRpowApply x.toComplex =
      toLp 2 (Complexification.ofReal x.halfRpowApply) := by
  rw [LeftDefiniteSpace.halfRpowApply_def, halfRpowApply_def, toLp_ofReal_realRpow]
  congr 1

theorem inner_eq_re_inner_toComplex (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ⟪x, y⟫_ℝ = (⟪x.toComplex, y.toComplex⟫_ℂ).re := by
  rw [inner_def, LeftDefiniteSpace.inner_def, ← LeftDefiniteSpace.halfRpowApply_def,
    ← LeftDefiniteSpace.halfRpowApply_def, halfRpowApply_toComplex, halfRpowApply_toComplex,
    complexification_re_inner]
  simp

theorem inner_toComplex_eq_ofReal (x y : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ⟪x.toComplex, y.toComplex⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  apply Complex.ext
  · rw [inner_eq_re_inner_toComplex]
    simp
  · rw [LeftDefiniteSpace.inner_def, ← LeftDefiniteSpace.halfRpowApply_def,
      ← LeftDefiniteSpace.halfRpowApply_def, halfRpowApply_toComplex, halfRpowApply_toComplex,
      complexification_im_inner]
    simp

theorem norm_toComplex (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ‖x.toComplex‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), LeftDefiniteSpace.norm_sq_eq,
    ← LeftDefiniteSpace.halfRpowApply_def, halfRpowApply_toComplex,
    complexification_norm_toLp_ofReal, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_def]

/-- Real-linear isometric embedding `RealLeftDefiniteSpace →ₗᵢ[ℝ] LeftDefiniteSpace`. -/
def toComplexₗᵢ :
    RealLeftDefiniteSpace A hA hc hA_lb r hr →ₗᵢ[ℝ]
      LeftDefiniteSpace A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
        (hasLowerBound_complexifyL2_iff.mpr hA_lb) r hr where
  toFun := toComplex
  map_add' x y := by
    apply LeftDefiniteSpace.coe_injective
    exact add_toLp_ofReal x.val y.val
  map_smul' a x := by
    apply LeftDefiniteSpace.coe_injective
    change toLp 2 (Complexification.ofReal (a • x.val)) =
      (a : ℂ) • toLp 2 (Complexification.ofReal x.val)
    exact smul_toLp_ofReal a x.val
  norm_map' := norm_toComplex

@[simp]
theorem toComplexₗᵢ_apply (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    toComplexₗᵢ x = x.toComplex := by
  unfold toComplexₗᵢ; rfl

/-- Real unitary equivalence `U_r : H_r ≃ₗᵢ[ℝ] H` sending `x ↦ A^(r / 2) x` with inverse
`z ↦ A^(-r / 2) z`. -/
def toHilbertEquiv : RealLeftDefiniteSpace A hA hc hA_lb r hr ≃ₗᵢ[ℝ] H where
  toFun := halfRpowApply
  invFun z := ⟨realInvRpow A hA hc hA_lb (r / 2) (half_pos hr).le z,
    (realRpow_domain A hA hc hA_lb (r / 2)) ▸
      realInvRpow_mem_realRpow_domain hA hc hA_lb (half_pos hr).le z⟩
  left_inv x := coe_injective (by
    dsimp only
    exact realInvRpow_realRpow_apply hA hc hA_lb (half_pos hr).le _)
  right_inv z := by
    dsimp only [halfRpowApply]
    exact realRpow_realInvRpow_apply hA hc hA_lb (half_pos hr).le z
  map_add' := halfRpowApply_add
  map_smul' := halfRpowApply_smul
  norm_map' _ := rfl

@[simp]
theorem toHilbertEquiv_apply (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    toHilbertEquiv x = x.halfRpowApply := by
  unfold toHilbertEquiv; rfl

@[simp]
theorem coe_toHilbertEquiv_symm_apply (z : H) :
    ((toHilbertEquiv (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb)
      (r := r) (hr := hr)).symm z : H) =
      realInvRpow A hA hc hA_lb (r / 2) (half_pos hr).le z := by
  unfold toHilbertEquiv; rfl

/-- **Real Littlejohn–Wellman Property 1:** `RealLeftDefiniteSpace` is a complete real
Hilbert space. -/
instance completeSpace : CompleteSpace (RealLeftDefiniteSpace A hA hc hA_lb r hr) :=
  (toHilbertEquiv (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb)
    (r := r) (hr := hr)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- **Real Littlejohn–Wellman Property 4 (Ambient lower bound):**
`c ^ r * ‖(x : H)‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem pow_norm_sq_le_norm_sq (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    c ^ r * ‖(x : H)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := LeftDefiniteSpace.pow_norm_sq_le_leftDefinite_norm_sq x.toComplex
  rw [coe_toComplex, complexification_norm_toLp_ofReal, norm_toComplex] at h
  exact h

/-- Ambient norm bound `‖(x : H)‖ ≤ c ^ (-(r / 2)) * ‖x‖`. -/
theorem norm_coe_le (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    ‖(x : H)‖ ≤ c ^ (-(r / 2)) * ‖x‖ := by
  have h := LeftDefiniteSpace.norm_coe_le x.toComplex
  rw [coe_toComplex, complexification_norm_toLp_ofReal, norm_toComplex] at h
  exact h

/-- Continuous ambient inclusion `H_r →L[ℝ] H`. -/
def toAmbientCLM : RealLeftDefiniteSpace A hA hc hA_lb r hr →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.val
      map_add' := coe_add
      map_smul' := coe_smul }
    (c ^ (-(r / 2))) norm_coe_le

@[simp]
theorem toAmbientCLM_apply (x : RealLeftDefiniteSpace A hA hc hA_lb r hr) :
    toAmbientCLM x = x.val := by
  unfold toAmbientCLM; rfl

theorem toAmbientCLM_injective :
    Function.Injective (toAmbientCLM : RealLeftDefiniteSpace A hA hc hA_lb r hr →L[ℝ] H) :=
  coe_injective

theorem denseRange_toAmbientCLM :
    DenseRange (toAmbientCLM : RealLeftDefiniteSpace A hA hc hA_lb r hr →L[ℝ] H) := by
  have h_ℂ := LeftDefiniteSpace.denseRange_toAmbientCLM
    (A := A.complexifyL2) (hA := (isSelfAdjoint_complexifyL2_iff A).mpr hA) (hk := hc)
    (hA_lb := hasLowerBound_complexifyL2_iff.mpr hA_lb) (r := r) (hr := hr)
  rw [denseRange_iff_closure_range] at h_ℂ ⊢
  rw [Set.eq_univ_iff_forall]
  intro y
  have hy_cl : toLp 2 (Complexification.ofReal y) ∈
      _root_.closure (Set.range (LeftDefiniteSpace.toAmbientCLM :
        LeftDefiniteSpace A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
          (hasLowerBound_complexifyL2_iff.mpr hA_lb) r hr →L[ℂ] _)) := by
    rw [h_ℂ]; trivial
  rw [Metric.mem_closure_iff] at hy_cl ⊢
  intro ε hε
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hy_cl ε hε
  have hz_re : z.toSubspace.1.ofLp.re ∈
      realRpowDomain A hA hc hA_lb (r / 2) :=
    (mem_realRpowDomain_iff hA hc hA_lb (r / 2) _).mpr
      ((mem_rpow_complexifyL2_domain_iff_re_im hA (hA_lb.isNonnegative hc.le) (r / 2)
        (z : WithLp 2 (Complexification H))).mp z.toSubspace.2).1
  refine ⟨z.toSubspace.1.ofLp.re, ⟨⟨z.toSubspace.1.ofLp.re, hz_re⟩, ?_⟩, ?_⟩
  · rw [toAmbientCLM_apply]
  · rw [LeftDefiniteSpace.toAmbientCLM_apply, dist_eq_norm] at hz
    rw [dist_eq_norm]
    have hsub : y - z.toSubspace.1.ofLp.re =
        (toLp 2 (Complexification.ofReal y) - (z : WithLp 2 (Complexification H))).ofLp.re := by
      simp
    rw [hsub]
    refine lt_of_le_of_lt ?_ hz
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
    nlinarith
      [sq_nonneg
        ‖(toLp 2 (Complexification.ofReal y) - (z : WithLp 2 (Complexification H))).ofLp.im‖]

end Instances

section NestingAndProperties

variable {A : H →ₗ.[ℝ] H} {hA : IsSelfAdjoint A} {c : ℝ} {hc : 0 < c}
  {hA_lb : A.HasLowerBound c}

/-- Continuous scale inclusion `H_t →L[ℝ] H_s` between real left-definite spaces (`0 < s ≤ t`). -/
def inclusionCLM {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    RealLeftDefiniteSpace A hA hc hA_lb t ht →L[ℝ]
      RealLeftDefiniteSpace A hA hc hA_lb s hs :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.val, (mem_realRpowDomain_iff hA hc hA_lb (s / 2) x.val).mpr
        (rpow_domain_le_of_le ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
          ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le)
          (half_pos hs) (div_le_div_of_nonneg_right hst zero_le_two)
          ((mem_realRpowDomain_iff hA hc hA_lb (t / 2) x.val).mp x.mem))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (c ^ ((s - t) / 2)) fun x ↦ by
      set u : RealLeftDefiniteSpace A hA hc hA_lb s hs :=
        ⟨x.val, (mem_realRpowDomain_iff hA hc hA_lb (s / 2) x.val).mpr
          (rpow_domain_le_of_le ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
            ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le)
            (half_pos hs) (div_le_div_of_nonneg_right hst zero_le_two)
            ((mem_realRpowDomain_iff hA hc hA_lb (t / 2) x.val).mp x.mem))⟩
      have hu_eq : u.toComplex = LeftDefiniteSpace.inclusionCLM hs ht hst x.toComplex := by
        apply LeftDefiniteSpace.coe_injective
        dsimp only
        rw [coe_toComplex, LeftDefiniteSpace.coe_inclusionCLM_apply, coe_toComplex]
      have hle := (LeftDefiniteSpace.inclusionCLM hs ht hst :
          LeftDefiniteSpace A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
            (hasLowerBound_complexifyL2_iff.mpr hA_lb) t ht →L[ℂ] _).le_opNorm x.toComplex
      rw [← hu_eq, norm_toComplex, norm_toComplex] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right
        (LeftDefiniteSpace.norm_inclusionCLM_le hs ht hst) (norm_nonneg x))

@[simp]
theorem coe_inclusionCLM_apply {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (x : RealLeftDefiniteSpace A hA hc hA_lb t ht) :
    ((inclusionCLM hs ht hst x : RealLeftDefiniteSpace A hA hc hA_lb s hs) : H) = (x : H) := by
  unfold inclusionCLM; rfl

theorem denseRange_inclusionCLM {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    DenseRange (inclusionCLM hs ht hst :
      RealLeftDefiniteSpace A hA hc hA_lb t ht →L[ℝ]
        RealLeftDefiniteSpace A hA hc hA_lb s hs) := by
  have hdiff : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.mpr hst) zero_le_two
  set Us := toHilbertEquiv (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb) (r := s) (hr := hs)
  set Ut := toHilbertEquiv (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb) (r := t) (hr := ht)
  have hfac : (inclusionCLM hs ht hst :
      RealLeftDefiniteSpace A hA hc hA_lb t ht →L[ℝ]
        RealLeftDefiniteSpace A hA hc hA_lb s hs) =
      Us.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff).comp
          Ut.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x
    change ((inclusionCLM hs ht hst x : RealLeftDefiniteSpace A hA hc hA_lb s hs) : H) =
      ((Us.symm (realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff (Ut x)) :
        RealLeftDefiniteSpace A hA hc hA_lb s hs) : H)
    rw [coe_inclusionCLM_apply, coe_toHilbertEquiv_symm_apply]
    rw [← ContinuousLinearMap.comp_apply, realInvRpow_comp_realInvRpow]
    have hadd : s / 2 + (t - s) / 2 = t / 2 := by ring
    have heq : realInvRpow A hA hc hA_lb (s / 2 + (t - s) / 2)
        (add_nonneg (half_pos hs).le hdiff) =
        realInvRpow A hA hc hA_lb (t / 2) (half_pos ht).le := by
      ext z
      rw [realInvRpow_def, realInvRpow_def, invRpow_def, invRpow_def]
      refine congrArg (fun f ↦
        ((A.complexifyL2.spectralPVM ((isSelfAdjoint_complexifyL2_iff A).mpr hA)).integral f
          (toLp 2 (Complexification.ofReal z))).ofLp.re) ?_
      ext u
      simp [invRpowSymbol_apply, hadd]
    rw [heq]
    change (x : H) = realInvRpow A hA hc hA_lb (t / 2) (half_pos ht).le (toHilbertEquiv x)
    rw [toHilbertEquiv_apply, halfRpowApply_def]
    exact (realInvRpow_realRpow_apply hA hc hA_lb (half_pos ht).le
      ⟨x.val, (realRpow_domain A hA hc hA_lb (t / 2)).symm ▸ x.mem⟩).symm
  rw [hfac]
  have hdense_inv : DenseRange (realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro y
    have hℂ : DenseRange (invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        c hc ((t - s) / 2) hdiff) := by
      have hrange : Set.range (invRpow A.complexifyL2
          ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc ((t - s) / 2) hdiff) =
          ((A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
            ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le)
            ((t - s) / 2)).domain : Set _) := by
        ext w
        exact (mem_rpow_domain_iff_exists_invRpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
          (hasLowerBound_complexifyL2_iff.mpr hA_lb) hdiff w).symm
      rw [DenseRange, hrange]
      exact (isSelfAdjoint_rpow _ _ _).dense_domain
    have hy_cl : toLp 2 (Complexification.ofReal y) ∈
        _root_.closure (Set.range (invRpow A.complexifyL2
          ((isSelfAdjoint_complexifyL2_iff A).mpr hA) c hc ((t - s) / 2) hdiff)) := by
      rw [denseRange_iff_closure_range.mp hℂ]; trivial
    rw [Metric.mem_closure_iff] at hy_cl ⊢
    intro ε hε
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hy_cl ε hε
    refine ⟨realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff w.ofLp.re, ⟨w.ofLp.re, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hre_sub : y - realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff w.ofLp.re =
        (toLp 2 (Complexification.ofReal y) -
          invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
            c hc ((t - s) / 2) hdiff w).ofLp.re := by
      rw [ofLp_sub, Complexification.sub_re, ofLp_toLp, Complexification.ofReal_re,
        realInvRpow_def]
      congr 1
      have hw_decomp : toLp 2 (Complexification.ofReal w.ofLp.re) =
          w - Complex.I • toLp 2 (Complexification.ofReal w.ofLp.im) := by
        apply ofLp_injective 2
        apply Complexification.ext <;> simp [Complexification.smul_re, Complexification.smul_im]
      rw [hw_decomp, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, ofLp_sub,
        ofLp_smul, Complexification.sub_re, Complexification.smul_re, Complex.I_re, Complex.I_im,
        zero_smul, zero_sub, one_smul]
      have him := invRpow_complexifyL2_ofReal_im hA hc hdiff w.ofLp.im
      rw [him, neg_zero, sub_zero]
    rw [hre_sub]
    refine lt_of_le_of_lt ?_ hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
    nlinarith [sq_nonneg ‖(toLp 2 (Complexification.ofReal y) -
      invRpow A.complexifyL2 ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        c hc ((t - s) / 2) hdiff w).ofLp.im‖]
  exact Us.symm.surjective.denseRange.comp
    (hdense_inv.comp Ut.surjective.denseRange
      (realInvRpow A hA hc hA_lb ((t - s) / 2) hdiff).continuous)
    Us.symm.continuous

end NestingAndProperties

end RealLeftDefiniteSpace

/-- **Real Littlejohn–Wellman Property 2:** for `r > 0`, `dom(A^r) ≤ dom(A^(r / 2))`. -/
theorem realRpow_domain_le_realLeftDefiniteDomain {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hA_lb : A.HasLowerBound c) {r : ℝ} (hr : 0 < r) :
    (realRpow A hA hc hA_lb r).domain ≤ realRpowDomain A hA hc hA_lb (r / 2) := fun x hx ↦ by
  rw [mem_realRpowDomain_iff]
  exact rpow_domain_le_of_le ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
    ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le)
    (half_pos hr) (half_le_self hr.le)
    ((mem_realRpowDomain_iff hA hc hA_lb r x).mp (realRpow_domain A hA hc hA_lb r ▸ hx))

/-- **Real Littlejohn–Wellman Property 2 (`0 < r ≤ 2`):** `A.domain ≤ dom(A^(r / 2))`. -/
theorem domain_le_realLeftDefiniteDomain_of_le_two {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hA_lb : A.HasLowerBound c) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    A.domain ≤ realRpowDomain A hA hc hA_lb (r / 2) := fun x hx ↦ by
  have hx1 : x ∈ (realRpow A hA hc hA_lb 1).domain := by
    rwa [realRpow_one hA hc hA_lb]
  rw [mem_realRpowDomain_iff]
  exact rpow_domain_le_of_le ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
    ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le)
    (half_pos hr) (by linarith : r / 2 ≤ 1)
    ((mem_realRpowDomain_iff hA hc hA_lb 1 x).mp (realRpow_domain A hA hc hA_lb 1 ▸ hx1))

/-- Linear embedding of `A.domain` into `RealLeftDefiniteSpace A hA hc hA_lb r hr` for
`0 < r ≤ 2`. -/
def domainToRealLeftDefiniteOfLeTwo {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    A.domain →ₗ[ℝ] RealLeftDefiniteSpace A hA hc hA_lb r hr where
  toFun x := ⟨(x : H), domain_le_realLeftDefiniteDomain_of_le_two hA hc hA_lb hr hr2 x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_domainToRealLeftDefiniteOfLeTwo_apply {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hA_lb : A.HasLowerBound c) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (x : A.domain) :
    ((domainToRealLeftDefiniteOfLeTwo hA hc hA_lb hr hr2 x :
      RealLeftDefiniteSpace A hA hc hA_lb r hr) : H) = (x : H) := by
  unfold domainToRealLeftDefiniteOfLeTwo; rfl

/-- **Real Littlejohn–Wellman Property 3:** for `0 < r ≤ 2`, `A.domain` embeds with **dense
range** into `RealLeftDefiniteSpace A hA hc hA_lb r hr`. -/
theorem denseRange_domainToRealLeftDefiniteOfLeTwo {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 < c) (hA_lb : A.HasLowerBound c) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    DenseRange (domainToRealLeftDefiniteOfLeTwo hA hc hA_lb hr hr2) := by
  have hdense := RealLeftDefiniteSpace.denseRange_inclusionCLM
    (A := A) (hA := hA) (hc := hc) (hA_lb := hA_lb) hr two_pos hr2
  have hdom_eq : realRpowDomain A hA hc hA_lb ((2 : ℝ) / 2) = A.domain := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, ← realRpow_domain A hA hc hA_lb 1,
      realRpow_one hA hc hA_lb]
  have heq_val : ∀ (u v : RealLeftDefiniteSpace A hA hc hA_lb r hr),
      (u : H) = (v : H) → u = v := fun _ _ h ↦ RealLeftDefiniteSpace.coe_injective h
  have hrange : Set.range (domainToRealLeftDefiniteOfLeTwo hA hc hA_lb hr hr2) =
      Set.range (RealLeftDefiniteSpace.inclusionCLM (A := A) (hA := hA) (hc := hc)
        (hA_lb := hA_lb) hr two_pos hr2) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨(x : H), hdom_eq.symm ▸ x.2⟩, heq_val _ _ ?_⟩
      rw [RealLeftDefiniteSpace.coe_inclusionCLM_apply, coe_domainToRealLeftDefiniteOfLeTwo_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨⟨(z : H), hdom_eq ▸ z.mem⟩, heq_val _ _ ?_⟩
      rw [coe_domainToRealLeftDefiniteOfLeTwo_apply, RealLeftDefiniteSpace.coe_inclusionCLM_apply]
  rwa [DenseRange, hrange]

/-- **Real Littlejohn–Wellman Property 5 (at `r = 1`):** for `x ∈ A.domain` and `y ∈ H_1`,
`⟪x, y⟫_1 = ⟪A x, y⟫_H`. -/
theorem inner_domainToRealLeftDefinite_left {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) (x : A.domain)
    (y : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one) :
    ⟪domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num) x, y⟫_ℝ =
      ⟪A x, (y : H)⟫_ℝ := by
  have h1 : A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
      ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1 = A.complexifyL2 :=
    rpow_one _ _
  have hx_dom1 : toLp 2 (Complexification.ofReal (x : H)) ∈
      (A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1).domain := by
    rw [h1, mem_complexifyL2_domain]; simp [x.2]
  have hℂ := inner_leftDefinite_eq_inner_rpow_left
    ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc (hasLowerBound_complexifyL2_iff.mpr hA_lb)
    zero_lt_one ⟨toLp 2 (Complexification.ofReal (x : H)), hx_dom1⟩ y.toComplex
  have hx_eq : rpowDomainToLeftDefinite ((isSelfAdjoint_complexifyL2_iff A).mpr hA) hc
      (hasLowerBound_complexifyL2_iff.mpr hA_lb) zero_lt_one
      ⟨toLp 2 (Complexification.ofReal (x : H)), hx_dom1⟩ =
      (domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num) x).toComplex := by
    apply LeftDefiniteSpace.coe_injective
    simp
  have hAx_eq : A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
      ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1
      ⟨toLp 2 (Complexification.ofReal (x : H)), hx_dom1⟩ =
      toLp 2 (Complexification.ofReal (A x)) := by
    have hstep : A.complexifyL2.rpow ((isSelfAdjoint_complexifyL2_iff A).mpr hA)
        ((hasLowerBound_complexifyL2_iff.mpr hA_lb).isNonnegative hc.le) 1
        ⟨toLp 2 (Complexification.ofReal (x : H)), hx_dom1⟩ =
        A.complexifyL2 ⟨toLp 2 (Complexification.ofReal (x : H)),
          by rw [mem_complexifyL2_domain]; simp [x.2]⟩ :=
      (LinearPMap.dExt_iff.mp h1).2 rfl
    rw [hstep, complexifyL2_ofReal A x]
  rw [hx_eq, hAx_eq] at hℂ
  have hre := congrArg Complex.re hℂ
  rw [← RealLeftDefiniteSpace.inner_eq_re_inner_toComplex] at hre
  simpa [complexification_re_inner] using hre

/-- **Real Littlejohn–Wellman Property 5 (at `r = 1`, right argument):**
`⟪y, x⟫_1 = ⟪y, A x⟫_H`. -/
theorem inner_domainToRealLeftDefinite_right {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) (x : A.domain)
    (y : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one) :
    ⟪y, domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num) x⟫_ℝ =
      ⟪(y : H), A x⟫_ℝ := by
  rw [real_inner_comm, inner_domainToRealLeftDefinite_left hA hc hA_lb x y, real_inner_comm]

/-- Bounded inverse operator `A⁻¹ : H →L[ℝ] H_1` into the first real left-definite space. -/
def realInvRpowToLeftDefinite (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) :
    H →L[ℝ] RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num)
          ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x, realInvRpow_one_mem_domain hA hc hA_lb x⟩
      map_add' := fun x y ↦ by
        apply RealLeftDefiniteSpace.coe_injective
        simp
      map_smul' := fun a x ↦ by
        apply RealLeftDefiniteSpace.coe_injective
        simp }
    (c ^ (-(1 / 2 : ℝ))) fun x ↦ by
      set u : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one :=
        domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num)
          ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x, realInvRpow_one_mem_domain hA hc hA_lb x⟩
      have hinner : ‖u‖ ^ 2 = ⟪x, (u : H)⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u]
        rw [inner_domainToRealLeftDefinite_left hA hc hA_lb]
        simp
      have hnorm_u : ‖(u : H)‖ ≤ c ^ (-1 : ℝ) * ‖x‖ := by
        have hcoe : (u : H) = realInvRpow A hA hc hA_lb 1 zero_le_one x :=
          coe_domainToRealLeftDefiniteOfLeTwo_apply hA hc hA_lb zero_lt_one (by norm_num) _
        rw [hcoe]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_realInvRpow_le hA hc hA_lb zero_le_one)
            (norm_nonneg x))
      have hsq : ‖u‖ ^ 2 ≤ (c ^ (-(1 / 2 : ℝ)) * ‖x‖) ^ 2 := by
        calc ‖u‖ ^ 2 = ⟪x, (u : H)⟫_ℝ := hinner
          _ ≤ ‖x‖ * ‖(u : H)‖ := real_inner_le_norm x (u : H)
          _ ≤ ‖x‖ * (c ^ (-1 : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg x)
          _ = (c ^ (-(1 / 2 : ℝ)) * ‖x‖) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]
              ring_nf
      exact (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp hsq

theorem realInvRpowToLeftDefinite_apply (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) (x : H) :
    realInvRpowToLeftDefinite A hA hc hA_lb x =
      domainToRealLeftDefiniteOfLeTwo hA hc hA_lb zero_lt_one (by norm_num)
        ⟨realInvRpow A hA hc hA_lb 1 zero_le_one x, realInvRpow_one_mem_domain hA hc hA_lb x⟩ := by
  unfold realInvRpowToLeftDefinite; rfl

@[simp]
theorem coe_realInvRpowToLeftDefinite_apply {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) (x : H) :
    ((realInvRpowToLeftDefinite A hA hc hA_lb x :
      RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one) : H) =
      realInvRpow A hA hc hA_lb 1 zero_le_one x := by
  rw [realInvRpowToLeftDefinite_apply, coe_domainToRealLeftDefiniteOfLeTwo_apply]

@[simp]
theorem inner_realInvRpowToLeftDefinite_left {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) (x : H)
    (ζ : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one) :
    ⟪realInvRpowToLeftDefinite A hA hc hA_lb x, ζ⟫_ℝ = ⟪x, (ζ : H)⟫_ℝ := by
  rw [realInvRpowToLeftDefinite_apply, inner_domainToRealLeftDefinite_left hA hc hA_lb,
    apply_realInvRpow_one]

@[simp]
theorem inner_realInvRpowToLeftDefinite_right {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c)
    (ζ : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one) (x : H) :
    ⟪ζ, realInvRpowToLeftDefinite A hA hc hA_lb x⟫_ℝ = ⟪(ζ : H), x⟫_ℝ := by
  rw [real_inner_comm, inner_realInvRpowToLeftDefinite_left hA hc hA_lb, real_inner_comm]

theorem realInvRpowToLeftDefinite_injective {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) :
    Function.Injective (realInvRpowToLeftDefinite A hA hc hA_lb) := by
  intro x y hxy
  have h1 := congrArg (fun u : RealLeftDefiniteSpace A hA hc hA_lb 1 zero_lt_one ↦ (u : H)) hxy
  rw [coe_realInvRpowToLeftDefinite_apply, coe_realInvRpowToLeftDefinite_apply] at h1
  have hmem1 := realInvRpow_one_mem_domain hA hc hA_lb x
  have hmem2 := realInvRpow_one_mem_domain hA hc hA_lb y
  have hsub : (⟨realInvRpow A hA hc hA_lb 1 zero_le_one x, hmem1⟩ : A.domain) =
      ⟨realInvRpow A hA hc hA_lb 1 zero_le_one y, hmem2⟩ := Subtype.ext h1
  have happ := congrArg (fun d : A.domain ↦ A d) hsub
  simpa only [apply_realInvRpow_one] using happ

theorem realInvRpow_one_injective {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hA_lb : A.HasLowerBound c) :
    Function.Injective (realInvRpow A hA hc hA_lb 1 zero_le_one) := fun x y hxy ↦
  realInvRpowToLeftDefinite_injective hA hc hA_lb
    (RealLeftDefiniteSpace.coe_injective
      (by simpa only [coe_realInvRpowToLeftDefinite_apply] using hxy))

end RealLeftDefinite

end PaperLib.LinearPMap

end
