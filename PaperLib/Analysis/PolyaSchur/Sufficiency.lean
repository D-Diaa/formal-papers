module

public import PaperLib.Analysis.PolyaSchur.Symbol

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Transcendental Symbol Sufficiency for Univariate Hyperbolicity Preservers

This module proves the converse (`⇐`) direction of the Borcea–Brändén characterization of
univariate linear hyperbolicity preservers on `ℝ[X]` (Borcea–Brändén 2009, Theorem 5): every
operator `T : ℝ[X] →ₗ[ℝ] ℝ[X]` satisfying `Polynomial.BorceaBrandenCondition` preserves real
hyperbolicity.

## Main declarations

* `Polynomial.compNegX`, `Polynomial.IsRealHyperbolic.compNegX`,
  `Polynomial.symbolTerm_comp_compNegX`, `Polynomial.hasConvergentSymbol_comp_compNegX_iff`,
  `Polynomial.symbolFun_comp_compNegX`: reflection endomorphism `p(X) ↦ p(-X)` on `ℝ[X]`, its
  involution and hyperbolicity-invariance properties, and exact `w ↦ -w` duality on operator
  symbols.
* `Polynomial.bivariateWDerivOp`, `Polynomial.sliceZeroW`,
  `Polynomial.IsRealHyperbolic.bivariateWDerivOp_eq_zero_or_isRealStableBivariate`,
  `Polynomial.isRealHyperbolic_sliceZeroW`: bivariate differential action `q(-∂_w)` of a
  univariate polynomial `q ∈ ℝ[X]` on `MvPolynomial (Fin 2) ℝ` and specialization at `w = 0`.
* `Polynomial.isHyperbolicityPreserver_of_hasConvergentSymbol_of_mem_realStableBivariateClosure`,
  `Polynomial.isHyperbolicityPreserver_of_borceaBrandenCondition`: sufficiency of the
  transcendental symbol branches and of the full `BorceaBrandenCondition`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology Nat

namespace Polynomial

/-! ### Variable reflection `p(X) ↦ p(-X)` and `w ↦ -w` symbol duality -/

/-- The `ℝ`-linear involution `p(X) ↦ p(-X)` on `ℝ[X]`. -/
noncomputable def compNegX : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (aeval (-X : ℝ[X])).toLinearMap

theorem compNegX_def : compNegX = (aeval (-X : ℝ[X])).toLinearMap := rfl

@[simp, grind =] theorem compNegX_apply (p : ℝ[X]) :
    compNegX p = p.comp (-X) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_comp, hf, hg]
  | monomial n a =>
    rw [compNegX_def, AlgHom.toLinearMap_apply, aeval_monomial, monomial_comp]
    rfl

theorem compNegX_compNegX (p : ℝ[X]) :
    compNegX (compNegX p) = p := by
  rw [compNegX_apply, compNegX_apply, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

theorem compNegX_comp_compNegX : compNegX.comp compNegX = LinearMap.id :=
  LinearMap.ext compNegX_compNegX

theorem compNegX_X_pow (k : ℕ) :
    compNegX (X ^ k) = (-1 : ℝ) ^ k • X ^ k := by
  rw [compNegX_def, AlgHom.toLinearMap_apply, map_pow, aeval_X, neg_pow, smul_eq_C_mul]
  have h1 : (-1 : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) := by simp
  rw [h1]

theorem aeval_compNegX (p : ℝ[X]) (z : ℂ) :
    aeval z (compNegX p) = aeval (-z) p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
  | monomial n a =>
    rw [compNegX_def, AlgHom.toLinearMap_apply, aeval_monomial, aeval_monomial,
      algebraMap_eq, map_mul, aeval_C, map_pow, map_neg, aeval_X]

/-- If `p ∈ ℝ[X]` is real hyperbolic, then `p(-X)` is real hyperbolic. -/
theorem IsRealHyperbolic.compNegX {p : ℝ[X]} (hp : IsRealHyperbolic p) :
    IsRealHyperbolic (Polynomial.compNegX p) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz hzero ↦ ?_
    rw [aeval_compNegX] at hzero
    have hconj : aeval (starRingEnd ℂ (-z)) p = 0 := by
      rw [aeval_conj, hzero, map_zero]
    have him : 0 < (starRingEnd ℂ (-z)).im := by simp [hz]
    exact hp.aeval_ne_zero_of_im_pos hp0 him hconj

/-- Precomposing `T` with `compNegX` negates the `w`-variable in every `symbolTerm`. -/
@[simp, grind =] theorem symbolTerm_comp_compNegX (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm (T.comp compNegX) z w k = symbolTerm T z (-w) k := by
  simp only [symbolTerm_def, LinearMap.comp_apply, compNegX_X_pow, map_smul, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [neg_pow w k]
  have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    ((-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * aeval z (T (X ^ k))) * w ^ k) / (k.factorial : ℂ) =
        (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * aeval z (T (X ^ k)) * w ^ k) / (k.factorial : ℂ) := by ring
    _ = (aeval z (T (X ^ k)) * w ^ k) / (k.factorial : ℂ) := by rw [h1, one_mul]
    _ = ((-1 : ℂ) ^ k * aeval z (T (X ^ k)) * ((-1 : ℂ) ^ k * w ^ k)) / (k.factorial : ℂ) := by
        symm
        calc
          ((-1 : ℂ) ^ k * aeval z (T (X ^ k)) * ((-1 : ℂ) ^ k * w ^ k)) / (k.factorial : ℂ) =
              (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * aeval z (T (X ^ k)) * w ^ k) /
                (k.factorial : ℂ) := by ring
          _ = (aeval z (T (X ^ k)) * w ^ k) / (k.factorial : ℂ) := by rw [h1, one_mul]

/-- `T.comp compNegX` has a convergent symbol if and only if `T` has a convergent symbol. -/
theorem hasConvergentSymbol_comp_compNegX_iff {T : ℝ[X] →ₗ[ℝ] ℝ[X]} :
    HasConvergentSymbol (T.comp compNegX) ↔ HasConvergentSymbol T := by
  refine ⟨fun h z w ↦ ?_, fun h z w ↦ ?_⟩
  · have h1 : Summable (symbolTerm (T.comp compNegX) z (-w)) := h z (-w)
    have heq : symbolTerm (T.comp compNegX) z (-w) = symbolTerm T z w := by
      ext k; rw [symbolTerm_comp_compNegX, neg_neg]
    rwa [heq] at h1
  · have h1 : Summable (symbolTerm T z (-w)) := h z (-w)
    have heq : symbolTerm (T.comp compNegX) z w = symbolTerm T z (-w) := by
      ext k; exact symbolTerm_comp_compNegX T z w k
    rwa [heq]

/-- Precomposing `T` with `compNegX` replaces `w` by `-w` in `symbolFun`. -/
@[simp, grind =] theorem symbolFun_comp_compNegX (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) :
    symbolFun (T.comp compNegX) z w = symbolFun T z (-w) := by
  simp [symbolFun_def]

/-! ### Bivariate differential operator `q(-∂_w)` and `w = 0` specialization -/

/-- The `ℝ`-linear operator `q(-∂_{X₁})` on `MvPolynomial (Fin 2) ℝ` induced by `q ∈ ℝ[X]`. -/
noncomputable def bivariateWDerivOp (q : ℝ[X]) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval (-((MvPolynomial.pderiv (1 : Fin 2) :
    Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap)) q

theorem bivariateWDerivOp_def (q : ℝ[X]) :
    bivariateWDerivOp q =
      aeval (-((MvPolynomial.pderiv (1 : Fin 2) :
        Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap)) q :=
  rfl

private noncomputable abbrev negWDeriv : Module.End ℝ (MvPolynomial (Fin 2) ℝ) :=
  -((MvPolynomial.pderiv (1 : Fin 2) :
    Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap)

/-- Specialization `P(X₀, X₁) ↦ P(X, 0)` from `MvPolynomial (Fin 2) ℝ` to `ℝ[X]`. -/
noncomputable def sliceZeroW : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ[X] :=
  (MvPolynomial.aeval ![X, (0 : ℝ[X])]).toLinearMap

theorem sliceZeroW_def :
    sliceZeroW = (MvPolynomial.aeval ![X, (0 : ℝ[X])]).toLinearMap := rfl

private lemma aeval_sliceZeroW (Q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    aeval z (sliceZeroW Q) = MvPolynomial.aeval ![z, 0] Q := by
  rw [sliceZeroW_def, AlgHom.toLinearMap_apply]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma map_complex_pderiv (i : Fin 2) (Q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv i Q) =
      MvPolynomial.pderiv i (MvPolynomial.map (algebraMap ℝ ℂ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    conv_lhs => rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    conv_rhs => rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [MvPolynomial.pderiv_X_of_ne hji]

private lemma linear_factor_bivariateWDerivOp_preserves (r : ℝ) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q = 0 ∨ IsRealStableBivariate Q) :
    bivariateWDerivOp (X - C r) Q = 0 ∨
      IsRealStableBivariate (bivariateWDerivOp (X - C r) Q) := by
  have happly : bivariateWDerivOp (X - C r) Q = -MvPolynomial.pderiv (1 : Fin 2) Q - r • Q := by
    rw [bivariateWDerivOp_def, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [happly]
  rcases hQ with rfl | hst
  · simp
  · rw [isRealStableBivariate_iff_isHalfPlaneStable] at hst
    by_cases hr : r = 0
    · subst hr
      simp only [zero_smul, sub_zero]
      rcases hst.pderiv_eq_zero_or_isHalfPlaneStable (i := (1 : Fin 2)) with h0 | hpst
      · refine Or.inl (neg_eq_zero.mpr ?_)
        apply MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        simpa [map_complex_pderiv] using h0
      · refine Or.inr fun z w hz hw ↦ ?_
        rw [map_neg, neg_ne_zero, MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
          map_complex_pderiv]
        refine hpst.eval_ne_zero fun i ↦ ?_
        fin_cases i <;> assumption
    · refine Or.inr fun z w hz hw ↦ ?_
      have hpert : (MvPolynomial.map (algebraMap ℝ ℂ) Q +
          MvPolynomial.C ((r⁻¹ : ℝ) : ℂ) *
            MvPolynomial.pderiv (1 : Fin 2)
              (MvPolynomial.map (algebraMap ℝ ℂ) Q)).IsHalfPlaneStable :=
        hst.add_C_mul_pderiv (1 : Fin 2) (by simp)
      have hne := hpert.eval_ne_zero (z := ![z, w]) (fun i ↦ by fin_cases i <;> assumption)
      simp only [map_add, map_mul, MvPolynomial.eval_C, ← map_complex_pderiv,
        MvPolynomial.eval_map, ← MvPolynomial.aeval_def, Complex.ofReal_inv] at hne
      rw [map_sub, map_neg, map_smul, Complex.real_smul]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      intro hzero
      apply hne
      linear_combination -(r : ℂ)⁻¹ * hzero
        - (MvPolynomial.aeval ![z, w] Q) * (inv_mul_cancel₀ hrc)

/-- If `q ∈ ℝ[X]` is real hyperbolic and `Q` is `0` or real stable, then `q(-∂_{X₁}) Q` is `0` or
real stable. -/
theorem IsRealHyperbolic.bivariateWDerivOp_eq_zero_or_isRealStableBivariate
    {q : ℝ[X]} (hq : IsRealHyperbolic q) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q = 0 ∨ IsRealStableBivariate Q) :
    bivariateWDerivOp q Q = 0 ∨ IsRealStableBivariate (bivariateWDerivOp q Q) := by
  by_cases hq0 : q = 0
  · subst hq0
    left
    rw [bivariateWDerivOp_def, map_zero, LinearMap.zero_apply]
  · have hprod : ∀ s : Multiset ℝ, ∀ R : MvPolynomial (Fin 2) ℝ,
        (R = 0 ∨ IsRealStableBivariate R) →
          bivariateWDerivOp (s.map (X - C ·)).prod R = 0 ∨
            IsRealStableBivariate (bivariateWDerivOp (s.map (X - C ·)).prod R) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro R hR
        have h1 : bivariateWDerivOp 1 R = R := by
          rw [bivariateWDerivOp_def, map_one]; rfl
        simpa [h1] using hR
      | cons r t ih =>
        intro R hR
        have hmul : bivariateWDerivOp ((r ::ₘ t).map (X - C ·)).prod R =
            bivariateWDerivOp (X - C r) (bivariateWDerivOp (t.map (X - C ·)).prod R) := by
          rw [bivariateWDerivOp_def, Multiset.map_cons, Multiset.prod_cons, map_mul,
            mul_apply_eq_comp]
          rfl
        rw [hmul]
        exact linear_factor_bivariateWDerivOp_preserves r (ih R hR)
    have h1 := hprod q.roots Q hQ
    have hscale : bivariateWDerivOp q Q =
        q.leadingCoeff • bivariateWDerivOp (q.roots.map (X - C ·)).prod Q := by
      conv_lhs => rw [hq.eq_prod_roots]
      rw [bivariateWDerivOp_def, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
        mul_apply_eq_comp]
      rfl
    rw [hscale]
    rcases h1 with h0 | hst
    · simp [h0]
    · refine Or.inr fun z w hz hw ↦ ?_
      rw [map_smul, Complex.real_smul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0))
        (hst z w hz hw)

private lemma eq_zero_of_aeval_eq_zero_upperHalfPlane {g : ℝ[X]}
    (hg : ∀ z : ℂ, 0 < z.im → aeval z g = 0) : g = 0 := by
  by_contra hg0
  have hmap : g.map (algebraMap ℝ ℂ) ≠ 0 := map_ne_zero hg0
  let f : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * Complex.I
  have hf_im : ∀ k : ℕ, (f k).im = (k : ℝ) + 1 := fun k ↦ by simp [f]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have him : (a : ℝ) + 1 = (b : ℝ) + 1 := by rw [← hf_im a, ← hf_im b, hab]
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hsub : (Finset.range ((g.map (algebraMap ℝ ℂ)).natDegree + 1)).image f ⊆
      (g.map (algebraMap ℝ ℂ)).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hmap, IsRoot.def, eval_map_algebraMap]
    exact hg (f k) (by rw [hf_im]; positivity)
  have h1 : ((Finset.range ((g.map (algebraMap ℝ ℂ)).natDegree + 1)).image f).card =
      (g.map (algebraMap ℝ ℂ)).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have h2 := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (g.map (algebraMap ℝ ℂ)).card_roots')
  omega

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isPreconnected_upperHalfPlane : IsPreconnected {z : ℂ | 0 < z.im} := by
  have heq : {z : ℂ | 0 < z.im} =
      (fun xy : ℝ × ℝ ↦ (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I) '' (Set.univ ×ˢ Set.Ioi 0) := by
    ext z
    refine ⟨fun hz ↦ ⟨⟨z.re, z.im⟩, ⟨trivial, hz⟩, Complex.re_add_im z⟩, ?_⟩
    rintro ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
    simpa using hy
  rw [heq]
  exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ (by fun_prop)

private lemma sliceZ_poly_eval (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    ((MvPolynomial.aeval ![X, C w] (MvPolynomial.map (algebraMap ℝ ℂ) Q) : ℂ[X]).eval z) =
      MvPolynomial.aeval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, eval_mul, map_mul, hp]
    fin_cases i <;> simp

/-- Specializing `X₁ ↦ 0` in a bivariate polynomial that is `0` or real stable yields a univariate
real hyperbolic polynomial. -/
theorem isRealHyperbolic_sliceZeroW {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q = 0 ∨ IsRealStableBivariate Q) :
    IsRealHyperbolic (sliceZeroW Q) := by
  rcases hQ with rfl | hst
  · simp
  · set Ω : Set ℂ := {z : ℂ | 0 < z.im}
    let F : ℕ → ℂ → ℂ := fun m z ↦
      MvPolynomial.aeval ![z, Complex.I / ((m + 1 : ℕ) : ℂ)] Q
    let g : ℂ → ℂ := fun z ↦ aeval z (sliceZeroW Q)
    have hF_diff : ∀ᶠ m in atTop, DifferentiableOn ℂ (F m) Ω := by
      refine Eventually.of_forall fun m ↦ ?_
      let p_m : ℂ[X] :=
        MvPolynomial.aeval ![X, C (Complex.I / ((m + 1 : ℕ) : ℂ))]
          (MvPolynomial.map (algebraMap ℝ ℂ) Q)
      have heval : F m = fun z ↦ p_m.eval z := by
        ext z
        exact (sliceZ_poly_eval Q z (Complex.I / ((m + 1 : ℕ) : ℂ))).symm
      rw [heval]
      exact p_m.differentiable.differentiableOn
    have hconv : TendstoLocallyUniformlyOn F g atTop Ω := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
      intro K _ hKc
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hcont : Continuous fun zw : ℂ × ℂ ↦ MvPolynomial.aeval ![zw.1, zw.2] Q := by
        have heq : (fun zw : ℂ × ℂ ↦ MvPolynomial.aeval ![zw.1, zw.2] Q) =
            (fun v : Fin 2 → ℂ ↦ MvPolynomial.eval v (MvPolynomial.map (algebraMap ℝ ℂ) Q)) ∘
              (fun zw : ℂ × ℂ ↦ ![zw.1, zw.2]) := by
          ext zw; simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]
        rw [heq]
        exact (MvPolynomial.continuous_eval _).comp (by fun_prop)
      have huc : UniformContinuousOn (fun zw : ℂ × ℂ ↦ MvPolynomial.aeval ![zw.1, zw.2] Q)
          (K ×ˢ Metric.closedBall (0 : ℂ) 1) :=
        (hKc.prod (isCompact_closedBall (0 : ℂ) 1)).uniformContinuousOn_of_continuous
          hcont.continuousOn
      rcases Metric.uniformContinuousOn_iff.mp huc ε hε with ⟨δ, hδ, hdist⟩
      have htend : Tendsto (fun m : ℕ ↦ ‖Complex.I / ((m + 1 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        refine hinv.congr fun m ↦ ?_
        rw [norm_div, Complex.norm_I, Complex.norm_natCast, one_div]
      filter_upwards [(tendsto_order.mp htend).2 (min δ 1) (lt_min hδ zero_lt_one)] with m hm z hz
      have hw_le1 : ‖Complex.I / ((m + 1 : ℕ) : ℂ)‖ ≤ 1 := (hm.trans_le (min_le_right δ 1)).le
      have hw_ltδ : ‖Complex.I / ((m + 1 : ℕ) : ℂ)‖ < δ := hm.trans_le (min_le_left δ 1)
      have hmem1 : (z, (0 : ℂ)) ∈ K ×ˢ Metric.closedBall (0 : ℂ) 1 := ⟨hz, by simp⟩
      have hmem2 : (z, Complex.I / ((m + 1 : ℕ) : ℂ)) ∈ K ×ˢ Metric.closedBall (0 : ℂ) 1 :=
        ⟨hz, mem_closedBall_zero_iff.mpr hw_le1⟩
      have hd : dist (z, (0 : ℂ)) (z, Complex.I / ((m + 1 : ℕ) : ℂ)) < δ := by
        simpa [Prod.dist_eq, dist_zero_left] using hw_ltδ
      simpa only [g, F, aeval_sliceZeroW] using hdist _ hmem1 _ hmem2 hd
    have hne : ∃ᶠ m in atTop, ∀ z ∈ Ω, F m z ≠ 0 := by
      refine (Eventually.of_forall fun m z hz ↦ ?_).frequently
      refine hst z (Complex.I / ((m + 1 : ℕ) : ℂ)) hz ?_
      have heq : (Complex.I / ((m + 1 : ℕ) : ℂ)).im = (((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.I_im, one_div]
      rw [heq]
      positivity
    rcases TauCeti.hurwitz isOpen_upperHalfPlane isPreconnected_upperHalfPlane
      hF_diff hconv hne with hnowhere | hzero
    · exact isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ hnowhere z hz
    · rw [eq_zero_of_aeval_eq_zero_upperHalfPlane fun z hz ↦ hzero z hz]
      exact isRealHyperbolic_zero

/-! ### Taylor derivative identification and transcendental symbol sufficiency -/

private lemma sliceW_poly_eval (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    ((MvPolynomial.aeval ![C z, X] (MvPolynomial.map (algebraMap ℝ ℂ) Q) : ℂ[X]).eval w) =
      MvPolynomial.aeval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, eval_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma deriv_aeval_mvPoly_snd (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    deriv (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] Q) w =
      MvPolynomial.aeval ![z, w] (MvPolynomial.pderiv (1 : Fin 2) Q) := by
  let p_z : ℂ[X] := MvPolynomial.aeval ![C z, X] (MvPolynomial.map (algebraMap ℝ ℂ) Q)
  have hfun : (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] Q) = fun u ↦ p_z.eval u := by
    ext u
    exact (sliceW_poly_eval Q z u).symm
  have hpderiv : p_z.derivative =
      MvPolynomial.aeval ![C z, X]
        (MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv (1 : Fin 2) Q)) := by
    dsimp only [p_z]
    rw [map_complex_pderiv]
    induction (MvPolynomial.map (algebraMap ℝ ℂ) Q) using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, derivative_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, hp]
      fin_cases i <;> simp <;> ring
  rw [hfun, p_z.deriv, hpderiv, sliceW_poly_eval]

private lemma iteratedDeriv_aeval_mvPoly_snd (k : ℕ) (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    (-1 : ℂ) ^ k * iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] Q) w =
      MvPolynomial.aeval ![z, w] ((negWDeriv ^ k) Q) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have hrhs : (negWDeriv ^ (k + 1)) Q = negWDeriv ((negWDeriv ^ k) Q) := by
      rw [pow_succ']; rfl
    rw [iteratedDeriv_succ, hrhs]
    have hfun : iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] Q) =
        fun u : ℂ ↦ (-1 : ℂ) ^ k * MvPolynomial.aeval ![z, u] ((negWDeriv ^ k) Q) := by
      ext u
      have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : ℂ) ^ k * ih u -
        iteratedDeriv k (fun u ↦ MvPolynomial.aeval ![z, u] Q) u * h1
    rw [hfun, deriv_const_mul_field, deriv_aeval_mvPoly_snd]
    simp only [negWDeriv, LinearMap.neg_apply, Derivation.coeFn_coe, map_neg]
    have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℂ) ^ (k + 1) *
          ((-1 : ℂ) ^ k * MvPolynomial.aeval ![z, w] (MvPolynomial.pderiv 1 ((negWDeriv ^ k) Q))) =
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (-1 : ℂ) *
            MvPolynomial.aeval ![z, w] (MvPolynomial.pderiv 1 ((negWDeriv ^ k) Q)) := by
          rw [pow_succ]; ring
      _ = -MvPolynomial.aeval ![z, w] (MvPolynomial.pderiv 1 ((negWDeriv ^ k) Q)) := by
          rw [h1]; ring

private lemma aeval_sliceZeroW_bivariateWDerivOp (q : ℝ[X]) (Q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    aeval z (sliceZeroW (bivariateWDerivOp q Q)) =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        (q.coeff k : ℂ) * (-1 : ℂ) ^ k *
          iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] Q) 0 := by
  rw [aeval_sliceZeroW, bivariateWDerivOp_def, aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, Complex.real_smul, ← iteratedDeriv_aeval_mvPoly_snd]
  ring

private lemma hasFPowerSeriesOnBall_symbolFun {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hconv : HasConvergentSymbol T) (z : ℂ) :
    let a : ℕ → ℂ := fun k ↦ ((-1 : ℂ) ^ k * aeval z (T (X ^ k))) / (k.factorial : ℂ)
    HasFPowerSeriesOnBall (symbolFun T z) (FormalMultilinearSeries.ofScalars ℂ a) 0 2 := by
  intro a
  have hterm : ∀ w k, symbolTerm T z w k = a k * w ^ k := fun w k ↦ by
    simp only [symbolTerm_def, a]; ring
  have hrad : (2 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    have ht3 : Tendsto (fun k ↦ ‖a k * (3 : ℂ) ^ k‖) atTop (𝓝 0) := by
      have hs := (hconv z 3).tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop] at hs
      simpa [hterm 3] using hs.norm
    have hsum2 : Summable fun k : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a k‖ * (2 : ℝ) ^ k := by
      have hgeom : Summable fun k : ℕ ↦ ((2 / 3 : ℝ)) ^ k :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      refine Summable.of_norm_bounded_eventually_nat hgeom ?_
      filter_upwards [(tendsto_order.mp ht3).2 1 zero_lt_one] with k hk
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, norm_pow, Complex.norm_ofNat] at hk
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      calc
        ‖a k‖ * (2 : ℝ) ^ k = (‖a k‖ * (3 : ℝ) ^ k) * ((2 / 3 : ℝ) ^ k) := by
          rw [div_pow]; field_simp [h3pos.ne']
        _ ≤ 1 * ((2 / 3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hk.le (by positivity)
        _ = (2 / 3 : ℝ) ^ k := one_mul _
    exact FormalMultilinearSeries.le_radius_of_summable_norm _ (r := 2) hsum2
  refine (((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hrad)).mono (by norm_num) hrad).congr fun w _ ↦ ?_
  rw [symbolFun_def, FormalMultilinearSeries.sum]
  exact tsum_congr fun k ↦ by
    rw [hterm w k, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma iteratedDeriv_symbolFun_zero {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hconv : HasConvergentSymbol T) (z : ℂ) (k : ℕ) :
    iteratedDeriv k (symbolFun T z) 0 = (-1 : ℂ) ^ k * aeval z (T (X ^ k)) := by
  have hfp := hasFPowerSeriesOnBall_symbolFun hconv z
  have hfact := hfp.factorial_smul (1 : ℂ) k
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hfact]
  field_simp [hk_ne]

private lemma differentiableOn_symbolFun_ball_two {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hconv : HasConvergentSymbol T) (z : ℂ) :
    DifferentiableOn ℂ (symbolFun T z) (Metric.ball (0 : ℂ) 2) := by
  have hfp := hasFPowerSeriesOnBall_symbolFun hconv z
  have han : AnalyticOnNhd ℂ (symbolFun T z) (Metric.ball (0 : ℂ) 2) := fun w hw ↦ by
    have hmem : w ∈ Metric.eball (0 : ℂ) 2 := by
      have h2 : (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) := rfl
      rw [h2, Metric.eball_coe]
      exact hw
    simpa using hfp.analyticAt_of_mem hmem
  exact han.differentiableOn

private lemma diffContOnCl_symbolFun_unitBall {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hconv : HasConvergentSymbol T) (z : ℂ) :
    DiffContOnCl ℂ (symbolFun T z) (Metric.ball (0 : ℂ) 1) := by
  have hsub : closure (Metric.ball (0 : ℂ) 1) ⊆ Metric.ball (0 : ℂ) 2 := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  exact ((differentiableOn_symbolFun_ball_two hconv z).mono hsub).diffContOnCl

/-- **Transcendental-symbol sufficiency (case (b) of Borcea–Brändén)**: if `T : ℝ[X] →ₗ[ℝ] ℝ[X]`
has an everywhere convergent symbol on `ℂ²` and `symbolFun T ∈ realStableBivariateClosure`, then
`T` preserves real hyperbolicity. -/
theorem isHyperbolicityPreserver_of_hasConvergentSymbol_of_mem_realStableBivariateClosure
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hconv : HasConvergentSymbol T)
    (hmem : symbolFun T ∈ realStableBivariateClosure) :
    IsHyperbolicityPreserver T := by
  obtain ⟨P, hP, hP_unif⟩ := mem_realStableBivariateClosure.mp hmem
  intro q hq
  let R : ℕ → ℝ[X] := fun n ↦ sliceZeroW (bivariateWDerivOp q (P n))
  have hR_hyp : ∀ n : ℕ, IsRealHyperbolic (R n) := fun n ↦
    isRealHyperbolic_sliceZeroW
      (hq.bivariateWDerivOp_eq_zero_or_isRealStableBivariate (Or.inr (hP n)))
  have hTq_sum : ∀ z : ℂ, aeval z (T q) =
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k : ℂ) * aeval z (T (X ^ k)) := fun z ↦ by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, LinearMap.map_smul, map_smul, Complex.real_smul]
  have hR_unif : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n z ↦ aeval z (R n)) (fun z ↦ aeval z (T q)) atTop K := by
    intro K hKc
    set B : ℝ := ∑ k ∈ Finset.range (q.natDegree + 1), ‖(q.coeff k : ℂ)‖ * (k.factorial : ℝ)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε' : 0 < ε / (B + 1) := div_pos hε (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) zero_lt_one)
    have hKsphere : IsCompact (K ×ˢ Metric.sphere (0 : ℂ) 1) :=
      hKc.prod (isCompact_sphere (0 : ℂ) 1)
    have hunif_prod := Metric.tendstoUniformlyOn_iff.mp (hP_unif _ hKsphere) (ε / (B + 1)) hε'
    filter_upwards [hunif_prod] with n hn z hz
    rw [dist_eq_norm, norm_sub_rev, aeval_sliceZeroW_bivariateWDerivOp, hTq_sum z,
      ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k ∈ Finset.range (q.natDegree + 1),
        ‖(q.coeff k : ℂ) * (-1 : ℂ) ^ k *
            iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] (P n)) 0 -
          (q.coeff k : ℂ) * aeval z (T (X ^ k))‖ ≤
          (‖(q.coeff k : ℂ)‖ * (k.factorial : ℝ)) * (ε / (B + 1)) := by
      intro k _
      let f_z : ℂ → ℂ := fun u ↦ MvPolynomial.aeval ![z, u] (P n)
      let g_z : ℂ → ℂ := symbolFun T z
      let p_z : ℂ[X] := MvPolynomial.aeval ![C z, X] (MvPolynomial.map (algebraMap ℝ ℂ) (P n))
      have hf_poly : f_z = fun u ↦ p_z.eval u := by
        ext u
        exact (sliceW_poly_eval (P n) z u).symm
      have hf_cd : ContDiffAt ℂ k f_z 0 := by
        rw [hf_poly]
        exact p_z.differentiable.contDiff.contDiffAt
      have hg_cd : ContDiffAt ℂ k g_z 0 :=
        ((differentiableOn_symbolFun_ball_two hconv z).contDiffOn isOpen_ball).contDiffAt
          (Metric.ball_mem_nhds 0 (by norm_num))
      have hdiff_cl : DiffContOnCl ℂ (f_z - g_z) (Metric.ball (0 : ℂ) 1) := by
        have hf_cl : DiffContOnCl ℂ f_z (Metric.ball (0 : ℂ) 1) := by
          rw [hf_poly]; exact p_z.differentiable.diffContOnCl
        exact hf_cl.sub (diffContOnCl_symbolFun_unitBall hconv z)
      have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖(f_z - g_z) w‖ ≤ ε / (B + 1) := fun w hw ↦ by
        have hlt := hn (z, w) ⟨hz, hw⟩
        rw [dist_eq_norm, norm_sub_rev] at hlt
        exact hlt.le
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
        hdiff_cl hsphere
      rw [one_pow, div_one, iteratedDeriv_sub hf_cd hg_cd,
        iteratedDeriv_symbolFun_zero hconv z k] at hcauchy
      have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; norm_num
      have hrew : (q.coeff k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv k f_z 0 -
            (q.coeff k : ℂ) * aeval z (T (X ^ k)) =
          (q.coeff k : ℂ) * (-1 : ℂ) ^ k *
            (iteratedDeriv k f_z 0 - (-1 : ℂ) ^ k * aeval z (T (X ^ k))) := by
        calc
          (q.coeff k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv k f_z 0 -
              (q.coeff k : ℂ) * aeval z (T (X ^ k)) =
              (q.coeff k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv k f_z 0 -
                (q.coeff k : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * aeval z (T (X ^ k)) := by
              rw [h1, mul_one]
          _ = (q.coeff k : ℂ) * (-1 : ℂ) ^ k *
                (iteratedDeriv k f_z 0 - (-1 : ℂ) ^ k * aeval z (T (X ^ k))) := by ring
      rw [hrew, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcauchy (norm_nonneg _)
    calc
      ‖∑ k ∈ Finset.range (q.natDegree + 1),
          ((q.coeff k : ℂ) * (-1 : ℂ) ^ k *
              iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] (P n)) 0 -
            (q.coeff k : ℂ) * aeval z (T (X ^ k)))‖ ≤
          ∑ k ∈ Finset.range (q.natDegree + 1),
            ‖(q.coeff k : ℂ) * (-1 : ℂ) ^ k *
                iteratedDeriv k (fun u : ℂ ↦ MvPolynomial.aeval ![z, u] (P n)) 0 -
              (q.coeff k : ℂ) * aeval z (T (X ^ k))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (q.natDegree + 1),
            (‖(q.coeff k : ℂ)‖ * (k.factorial : ℝ)) * (ε / (B + 1)) :=
          Finset.sum_le_sum hterm_le
      _ = B * (ε / (B + 1)) := by rw [← Finset.sum_mul]
      _ < (B + 1) * (ε / (B + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one B) hε'
      _ = ε := mul_div_cancel₀ ε (by
          have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
          linarith)
  by_cases hfreq0 : ∃ᶠ n in atTop, R n = 0
  · have hall : ∀ z : ℂ, 0 < z.im → aeval z (T q) = 0 := fun z hz ↦ by
      have hpt := (hR_unif {z} isCompact_singleton).tendsto_at (Set.mem_singleton z)
      have h0 : ∃ᶠ n in atTop, aeval z (R n) = 0 := hfreq0.mono fun n hn ↦ by simp [hn]
      exact tendsto_nhds_unique_of_frequently_eq hpt tendsto_const_nhds h0
    rw [eq_zero_of_aeval_eq_zero_upperHalfPlane hall]
    exact isRealHyperbolic_zero
  · rw [Filter.not_frequently] at hfreq0
    set Ω : Set ℂ := {z : ℂ | 0 < z.im}
    have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z ↦ aeval z (R n)) Ω := by
      refine Eventually.of_forall fun n ↦ ?_
      have heq : (fun z : ℂ ↦ aeval z (R n)) = fun z ↦ ((R n).map (algebraMap ℝ ℂ)).eval z := by
        ext z; rw [eval_map_algebraMap]
      rw [heq]
      exact ((R n).map (algebraMap ℝ ℂ)).differentiable.differentiableOn
    have hloc : TendstoLocallyUniformlyOn (fun n z ↦ aeval z (R n)) (fun z ↦ aeval z (T q))
        atTop Ω :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane).mpr
        fun K _ hKc ↦ hR_unif K hKc
    have hne : ∃ᶠ n in atTop, ∀ z ∈ Ω, aeval z (R n) ≠ 0 :=
      (hfreq0.mono fun n hn z hz ↦ (hR_hyp n).aeval_ne_zero_of_im_pos hn hz).frequently
    rcases TauCeti.hurwitz isOpen_upperHalfPlane isPreconnected_upperHalfPlane
      hF_diff hloc hne with hnowhere | hzero
    · exact isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ hnowhere z hz
    · rw [eq_zero_of_aeval_eq_zero_upperHalfPlane fun z hz ↦ hzero z hz]
      exact isRealHyperbolic_zero

/-- **Converse direction of Borcea–Brändén's Theorem 5**: every linear operator `T` on `ℝ[X]`
satisfying `BorceaBrandenCondition T` is a hyperbolicity preserver. -/
theorem isHyperbolicityPreserver_of_borceaBrandenCondition {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : BorceaBrandenCondition T) :
    IsHyperbolicityPreserver T := by
  rcases hT with h2 | ⟨hconv, hpos⟩ | ⟨hconv, hneg⟩
  · exact isHyperbolicityPreserver_of_isRankAtMostTwoInterlacingOp h2
  · exact isHyperbolicityPreserver_of_hasConvergentSymbol_of_mem_realStableBivariateClosure
      hconv hpos
  · have hconv' : HasConvergentSymbol (T.comp compNegX) :=
      hasConvergentSymbol_comp_compNegX_iff.mpr hconv
    have hmem' : symbolFun (T.comp compNegX) ∈ realStableBivariateClosure := by
      have heq : symbolFun (T.comp compNegX) = fun z w ↦ symbolFun T z (-w) :=
        funext₂ (symbolFun_comp_compNegX T)
      rwa [heq]
    have hpres := isHyperbolicityPreserver_of_hasConvergentSymbol_of_mem_realStableBivariateClosure
      hconv' hmem'
    intro p hp
    have himg := hpres (compNegX p) hp.compNegX
    simpa only [LinearMap.comp_apply, compNegX_compNegX] using himg

end Polynomial
