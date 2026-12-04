module

public import PaperLib.Analysis.Sobolev.Anisotropic.Truncation
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Bounded Multiplication Algebra on Anisotropic Sobolev Spaces

This module constructs the canonical product `W1pAniso.mulBounded` and `W1p0Aniso.mulBounded` on
`W^{1, p}(Omega) ∩ L^∞(Omega)` and `W_0^{1, p}(Omega) ∩ L^∞(Omega)` via polarization of the `C¹`
quadratic cutoff `AnisotropicSobolev.quadTrunc`, together with `W1p0Aniso.compMulBounded` for
compositions `G(u) * φ` where `G : ℝ → ℝ` is `C¹` and globally Lipschitz without necessarily
vanishing at `0`. All results are proved under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.W1pAniso.mulBounded`, `AnisotropicSobolev.W1p0Aniso.mulBounded`:
  canonical product on `W^{1, p}(Omega) ∩ L^∞(Omega)` and `W_0^{1, p}(Omega) ∩ L^∞(Omega)`.
* `AnisotropicSobolev.W1pAniso.value_mulBounded_ae`,
  `AnisotropicSobolev.W1pAniso.partialDerivLp_mulBounded_ae`: pointwise a.e. value and Leibniz
  product rule on `W^{1, p}(Omega) ∩ L^∞(Omega)`.
* `AnisotropicSobolev.W1pAniso.mulBounded_mem_w1p0AnisoSubmodule`: ideal property ensuring that
  `u * v ∈ W_0^{1, p}(Omega)` whenever `u ∈ W^{1, p}(Omega) ∩ L^∞(Omega)` and
  `v ∈ W_0^{1, p}(Omega) ∩ L^∞(Omega)`.
* `AnisotropicSobolev.W1p0Aniso.value_mulBounded_ae`,
  `AnisotropicSobolev.W1p0Aniso.partialDerivLp_mulBounded_ae`,
  `AnisotropicSobolev.W1p0Aniso.value_mulBounded_ae_of_bound`,
  `AnisotropicSobolev.W1p0Aniso.partialDerivLp_mulBounded_ae_of_bound`,
  `AnisotropicSobolev.W1p0Aniso.abs_value_mulBounded_le_ae`,
  `AnisotropicSobolev.W1p0Aniso.memLp_top_value_mulBounded`: pointwise, Leibniz, and `L^∞`
  stability API on `W_0^{1, p}(Omega) ∩ L^∞(Omega)`.
* `AnisotropicSobolev.W1p0Aniso.compMulBounded`,
  `AnisotropicSobolev.W1p0Aniso.value_compMulBounded_ae`,
  `AnisotropicSobolev.W1p0Aniso.partialDerivLp_compMulBounded_ae`: product `G(u) * φ` in
  `W_0^{1, p}(Omega)` for `C¹` globally Lipschitz `G : ℝ → ℝ` with general `G 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace AnisotropicSobolev

open TauCeti

section BoundedAlgebra

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
  [Fact (∀ j, 1 ≤ p j)]

private def essSupSum (u v : W1pAniso Omega p) : ℝ :=
  (eLpNormEssSup (W1pAniso.value u) (volume.restrict (Omega : Set _))).toReal +
    (eLpNormEssSup (W1pAniso.value v) (volume.restrict (Omega : Set _))).toReal

omit [Fact (∀ j, 1 ≤ p j)] in
private lemma essSupSum_nonneg (u v : W1pAniso Omega p) : 0 ≤ essSupSum u v :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma abs_le_essSup_toReal_ae {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Omega : Set _))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      |f x| ≤ (eLpNormEssSup f (volume.restrict (Omega : Set _))).toReal := by
  have hlt : eLpNormEssSup f (volume.restrict (Omega : Set _)) ≠ ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Omega : Set _))] with x hx
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hlt hx

private def mulPolar (R : ℝ) (hR : 0 ≤ R) (u v : W1pAniso Omega p) : W1pAniso Omega p :=
  (1 / 2 : ℝ) •
    (W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
        (quadTrunc_zero hR) (u + v) -
      W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
        (quadTrunc_zero hR) u -
      W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
        (quadTrunc_zero hR) v)

private lemma value_mulPolar_ae {R : ℝ} (hR : 0 ≤ R) {u v : W1pAniso Omega p}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value u x| ≤ R)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value v x| ≤ R)
    (huv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value u x + W1pAniso.value v x| ≤ R) :
    (W1pAniso.value (mulPolar R hR u v) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ W1pAniso.value u x * W1pAniso.value v x := by
  set quv := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) (u + v)
  set qu := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) u
  set qv := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) v
  change (W1pAniso.value ((1 / 2 : ℝ) • (quv - qu - qv)) : _ → ℝ) =ᵐ[_] _
  rw [W1pAniso.value_smul, W1pAniso.value_sub, W1pAniso.value_sub]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1pAniso.value quv - W1pAniso.value qu -
      W1pAniso.value qv),
    Lp.coeFn_sub (W1pAniso.value quv - W1pAniso.value qu) (W1pAniso.value qv),
    Lp.coeFn_sub (W1pAniso.value quv) (W1pAniso.value qu),
    W1pAniso.value_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) (u + v),
    W1pAniso.value_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) u,
    W1pAniso.value_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) v,
    Lp.coeFn_add (W1pAniso.value u) (W1pAniso.value v), hu, hv, huv]
    with x hsm hs1 hs2 hquv hqu hqv hadd hux hvx huvx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hquv, hqu, hqv,
    W1pAniso.value_add, hadd, Pi.add_apply, quadTrunc_eq_sq_of_abs_le huvx,
    quadTrunc_eq_sq_of_abs_le hux, quadTrunc_eq_sq_of_abs_le hvx]; ring

private lemma partialDerivLp_mulPolar_ae {R : ℝ} (hR : 0 ≤ R) {u v : W1pAniso Omega p}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value u x| ≤ R)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value v x| ≤ R)
    (huv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value u x + W1pAniso.value v x| ≤ R)
    (j : Fin N) :
    (W1pAniso.partialDerivLp Fact.out (mulPolar R hR u v) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ W1pAniso.value u x * W1pAniso.partialDerivLp Fact.out v j x +
        W1pAniso.partialDerivLp Fact.out u j x * W1pAniso.value v x := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  set quv := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) (u + v)
  set qu := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) u
  set qv := W1pAniso.contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
    (quadTrunc_zero hR) v
  change (W1pAniso.partialDerivLp Fact.out ((1 / 2 : ℝ) • (quv - qu - qv)) j : _ → ℝ) =ᵐ[_] _
  rw [W1pAniso.partialDerivLp_smul, W1pAniso.partialDerivLp_sub, W1pAniso.partialDerivLp_sub]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1pAniso.partialDerivLp Fact.out quv j -
      W1pAniso.partialDerivLp Fact.out qu j - W1pAniso.partialDerivLp Fact.out qv j),
    Lp.coeFn_sub (W1pAniso.partialDerivLp Fact.out quv j - W1pAniso.partialDerivLp Fact.out qu j)
      (W1pAniso.partialDerivLp Fact.out qv j),
    Lp.coeFn_sub (W1pAniso.partialDerivLp Fact.out quv j) (W1pAniso.partialDerivLp Fact.out qu j),
    W1pAniso.partialDerivLp_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) Fact.out (u + v) j,
    W1pAniso.partialDerivLp_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) Fact.out u j,
    W1pAniso.partialDerivLp_contDiffComp_ae (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
      (quadTrunc_zero hR) Fact.out v j,
    Lp.coeFn_add (W1pAniso.value u) (W1pAniso.value v),
    Lp.coeFn_add (W1pAniso.partialDerivLp Fact.out u j) (W1pAniso.partialDerivLp Fact.out v j),
    hu, hv, huv] with x hsm hs1 hs2 hquv hqu hqv hadd hdadd hux hvx huvx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hquv, hqu, hqv,
    W1pAniso.value_add, hadd, Pi.add_apply, W1pAniso.partialDerivLp_add, hdadd, Pi.add_apply,
    deriv_quadTrunc hR, deriv_quadTrunc hR, deriv_quadTrunc hR,
    anisoTruncFun_eq_self_of_abs_le huvx, anisoTruncFun_eq_self_of_abs_le hux,
    anisoTruncFun_eq_self_of_abs_le hvx]; ring

/-- Product of two bounded functions in `W1pAniso Omega p`, defined canonically via polarization
of the `C¹` quadratic cutoff at `R = ‖u‖_∞ + ‖v‖_∞`. -/
def W1pAniso.mulBounded (u v : W1pAniso Omega p) : W1pAniso Omega p :=
  mulPolar (essSupSum u v) (essSupSum_nonneg u v) u v

/-- Commutativity of `W1pAniso.mulBounded`. -/
theorem W1pAniso.mulBounded_comm (u v : W1pAniso Omega p) :
    W1pAniso.mulBounded u v = W1pAniso.mulBounded v u := by
  have hR : essSupSum u v = essSupSum v u := add_comm _ _
  have hval (w : W1pAniso Omega p) :
      W1pAniso.contDiffComp (contDiff_quadTrunc (essSupSum_nonneg u v))
        (nnnorm_deriv_quadTrunc_le (essSupSum_nonneg u v))
        (quadTrunc_zero (essSupSum_nonneg u v)) w =
      W1pAniso.contDiffComp (contDiff_quadTrunc (essSupSum_nonneg v u))
        (nnnorm_deriv_quadTrunc_le (essSupSum_nonneg v u))
        (quadTrunc_zero (essSupSum_nonneg v u)) w := by
    apply W1pAniso.ext_value; apply Lp.ext
    filter_upwards [W1pAniso.value_contDiffComp_ae (contDiff_quadTrunc (essSupSum_nonneg u v))
        (nnnorm_deriv_quadTrunc_le (essSupSum_nonneg u v))
        (quadTrunc_zero (essSupSum_nonneg u v)) w,
      W1pAniso.value_contDiffComp_ae (contDiff_quadTrunc (essSupSum_nonneg v u))
        (nnnorm_deriv_quadTrunc_le (essSupSum_nonneg v u))
        (quadTrunc_zero (essSupSum_nonneg v u)) w] with x h1 h2
    rw [h1, h2, hR]
  change mulPolar (essSupSum u v) (essSupSum_nonneg u v) u v =
    mulPolar (essSupSum v u) (essSupSum_nonneg v u) v u
  simp only [mulPolar, hval, add_comm u v]; congr 1; abel

/-- Pointwise a.e. value `u * v` of `W1pAniso.mulBounded` for `u, v ∈ L^∞(Omega)`. -/
theorem W1pAniso.value_mulBounded_ae {u v : W1pAniso Omega p}
    (hu : MemLp (W1pAniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1pAniso.value v) ∞ (volume.restrict (Omega : Set _))) :
    (W1pAniso.value (W1pAniso.mulBounded u v) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ W1pAniso.value u x * W1pAniso.value v x := by
  have hu' := abs_le_essSup_toReal_ae hu
  have hv' := abs_le_essSup_toReal_ae hv
  exact value_mulPolar_ae (essSupSum_nonneg u v)
    (hu'.mono fun _ hx ↦ hx.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    (hv'.mono fun _ hx ↦ hx.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg))
    ((hu'.and hv').mono fun _ ⟨h1, h2⟩ ↦ (abs_add_le _ _).trans (add_le_add h1 h2))

/-- Leibniz rule for weak partial derivatives of `W1pAniso.mulBounded` when `u, v ∈ L^∞`. -/
theorem W1pAniso.partialDerivLp_mulBounded_ae {u v : W1pAniso Omega p}
    (hu : MemLp (W1pAniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1pAniso.value v) ∞ (volume.restrict (Omega : Set _))) (j : Fin N) :
    (W1pAniso.partialDerivLp Fact.out (W1pAniso.mulBounded u v) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ W1pAniso.value u x * W1pAniso.partialDerivLp Fact.out v j x +
        W1pAniso.partialDerivLp Fact.out u j x * W1pAniso.value v x := by
  have hu' := abs_le_essSup_toReal_ae hu
  have hv' := abs_le_essSup_toReal_ae hv
  exact partialDerivLp_mulPolar_ae (essSupSum_nonneg u v)
    (hu'.mono fun _ hx ↦ hx.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    (hv'.mono fun _ hx ↦ hx.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg))
    ((hu'.and hv').mono fun _ ⟨h1, h2⟩ ↦ (abs_add_le _ _).trans (add_le_add h1 h2)) j

/-- **Ideal property of `W_0^{1, p}(Omega) ∩ L^∞(Omega)` inside `W^{1, p}(Omega) ∩ L^∞(Omega)`.**
If `u ∈ W^{1, p}(Omega) ∩ L^∞(Omega)` and `v ∈ W_0^{1, p}(Omega) ∩ L^∞(Omega)`, then the product
`u * v` belongs to `W_0^{1, p}(Omega)`. -/
theorem W1pAniso.mulBounded_mem_w1p0AnisoSubmodule {u v : W1pAniso Omega p}
    (hu : MemLp (W1pAniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1pAniso.value v) ∞ (volume.restrict (Omega : Set _)))
    (hv0 : v ∈ w1p0AnisoSubmodule Omega p) :
    W1pAniso.mulBounded u v ∈ w1p0AnisoSubmodule Omega p := by
  let M₁ := (eLpNormEssSup (W1pAniso.value u) (volume.restrict (Omega : Set _))).toReal
  let M₂ := (eLpNormEssSup (W1pAniso.value v) (volume.restrict (Omega : Set _))).toReal
  have hM₁ : 0 ≤ M₁ := ENNReal.toReal_nonneg
  have hM₂ : 0 ≤ M₂ := ENNReal.toReal_nonneg
  let R := M₁ + M₂
  have hR : 0 ≤ R := add_nonneg hM₁ hM₂
  have hu_le := abs_le_essSup_toReal_ae hu
  have hv_le := abs_le_essSup_toReal_ae hv
  have hv_cl : W1pAniso.clamp (neg_nonpos.mpr hM₂) hM₂ v = v := by
    apply W1pAniso.ext_value; apply Lp.ext
    filter_upwards [W1pAniso.value_clamp_ae (neg_nonpos.mpr hM₂) hM₂ v, hv_le] with x h1 h2
    rw [h1, ← anisoTruncFun_def]; exact anisoTruncFun_eq_self_of_abs_le h2
  have hcont : Continuous (fun w : W1pAniso Omega p ↦
      mulPolar R hR u (W1pAniso.clamp (neg_nonpos.mpr hM₂) hM₂ w)) :=
    ((((W1pAniso.continuous_contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
        (quadTrunc_zero hR)).comp
        (continuous_const.add (W1pAniso.continuous_clamp (neg_nonpos.mpr hM₂) hM₂))).sub
      continuous_const).sub
      ((W1pAniso.continuous_contDiffComp (contDiff_quadTrunc hR) (nnnorm_deriv_quadTrunc_le hR)
        (quadTrunc_zero hR)).comp (W1pAniso.continuous_clamp (neg_nonpos.mpr hM₂) hM₂))).const_smul
      (1 / 2 : ℝ)
  have hmem := w1p0AnisoSubmodule_subset_of_isClosed
    ((isClosed_w1p0AnisoSubmodule Omega p).preimage hcont) (fun phi ↦ by
      set w := W1pAniso.clamp (neg_nonpos.mpr hM₂) hM₂ (W1pAniso.ofTestFunction (p := p) phi)
      have hw_le : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value w x| ≤ M₂ :=
        (W1pAniso.value_clamp_ae (neg_nonpos.mpr hM₂) hM₂ _).mono fun _ hx ↦ by
          rw [hx]; change |min (max _ (-M₂)) M₂| ≤ M₂
          rw [← anisoTruncFun_def]; exact abs_anisoTruncFun_le hM₂ _
      refine W1pAniso.mem_w1p0AnisoSubmodule_of_isCompact phi.hasCompactSupport
        phi.tsupport_subset ?_
      filter_upwards [value_mulPolar_ae hR
          (hu_le.mono fun _ h ↦ h.trans (le_add_of_nonneg_right hM₂))
          (hw_le.mono fun _ h ↦ h.trans (le_add_of_nonneg_left hM₁))
          ((hu_le.and hw_le).mono fun _ ⟨h1, h2⟩ ↦ (abs_add_le _ _).trans (add_le_add h1 h2)),
        W1pAniso.value_clamp_ae (neg_nonpos.mpr hM₂) hM₂ (W1pAniso.ofTestFunction (p := p) phi),
        testFunctionLp_apply_ae (mu := volume) (1 : ℝ≥0∞) phi] with x hmul hcl hphi hxK
      have hphi0 : W1pAniso.value (W1pAniso.ofTestFunction (p := p) phi) x = 0 := by
        rw [W1pAniso.value_def, W1pAniso.ofTestFunction_toW1p1, W1p.value_ofTestFunctionₗ, hphi,
          image_eq_zero_of_notMem_tsupport hxK]
      rw [hmul, hcl, hphi0, max_eq_left (neg_nonpos.mpr hM₂), min_eq_left hM₂, mul_zero]) hv0
  change mulPolar R hR u (W1pAniso.clamp (neg_nonpos.mpr hM₂) hM₂ v) ∈
    w1p0AnisoSubmodule Omega p at hmem
  rwa [hv_cl] at hmem

/-- Product of two bounded functions in `W1p0Aniso Omega p`. -/
def W1p0Aniso.mulBounded (u v : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  ⟨W1pAniso.mulBounded u.toW1pAniso v.toW1pAniso, by
    let S := w1p0AnisoSubmodule Omega p
    exact S.smul_mem (1 / 2 : ℝ) (S.sub_mem (S.sub_mem
      (W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule _ _ _
        (S.add_mem u.mem_w1p0AnisoSubmodule v.mem_w1p0AnisoSubmodule))
      (W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule _ _ _ u.mem_w1p0AnisoSubmodule))
      (W1pAniso.contDiffComp_mem_w1p0AnisoSubmodule _ _ _ v.mem_w1p0AnisoSubmodule))⟩

@[simp]
theorem W1p0Aniso.toW1pAniso_mulBounded (u v : W1p0Aniso Omega p) :
    (W1p0Aniso.mulBounded u v).toW1pAniso = W1pAniso.mulBounded u.toW1pAniso v.toW1pAniso := by
  rfl

theorem W1p0Aniso.mulBounded_comm (u v : W1p0Aniso Omega p) :
    W1p0Aniso.mulBounded u v = W1p0Aniso.mulBounded v u :=
  W1p0Aniso.ext (W1pAniso.mulBounded_comm u.toW1pAniso v.toW1pAniso)

/-- Pointwise a.e. value `u * v` of `W1p0Aniso.mulBounded` for `u, v ∈ L^∞(Omega)`. -/
theorem W1p0Aniso.value_mulBounded_ae {u v : W1p0Aniso Omega p}
    (hu : MemLp (W1p0Aniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1p0Aniso.value v) ∞ (volume.restrict (Omega : Set _))) :
    (W1p0Aniso.value (W1p0Aniso.mulBounded u v) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ W1p0Aniso.value u x * W1p0Aniso.value v x := by
  rw [W1p0Aniso.value_def] at hu hv
  simpa only [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_mulBounded] using
    W1pAniso.value_mulBounded_ae hu hv

/-- Leibniz rule for weak partial derivatives of `W1p0Aniso.mulBounded` when `u, v ∈ L^∞`. -/
theorem W1p0Aniso.partialDerivLp_mulBounded_ae {u v : W1p0Aniso Omega p}
    (hu : MemLp (W1p0Aniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1p0Aniso.value v) ∞ (volume.restrict (Omega : Set _))) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.mulBounded u v) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ W1p0Aniso.value u x * W1p0Aniso.partialDerivLp v j x +
        W1p0Aniso.partialDerivLp u j x * W1p0Aniso.value v x := by
  rw [W1p0Aniso.value_def] at hu hv
  simpa only [W1p0Aniso.partialDerivLp_def, W1p0Aniso.value_def,
    W1p0Aniso.toW1pAniso_mulBounded] using W1pAniso.partialDerivLp_mulBounded_ae hu hv j

/-- Pointwise a.e. value of `W1p0Aniso.mulBounded` from explicit a.e. `L^∞` bounds. -/
theorem W1p0Aniso.value_mulBounded_ae_of_bound {M₁ M₂ : ℝ} {u v : W1p0Aniso Omega p}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value v x| ≤ M₂) :
    (W1p0Aniso.value (W1p0Aniso.mulBounded u v) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ W1p0Aniso.value u x * W1p0Aniso.value v x :=
  W1p0Aniso.value_mulBounded_ae
    (memLp_top_of_bound (Lp.aestronglyMeasurable _) M₁
      (hu.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h))
    (memLp_top_of_bound (Lp.aestronglyMeasurable _) M₂
      (hv.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h))

/-- Leibniz rule for `W1p0Aniso.mulBounded` from explicit a.e. `L^∞` bounds. -/
theorem W1p0Aniso.partialDerivLp_mulBounded_ae_of_bound {M₁ M₂ : ℝ} {u v : W1p0Aniso Omega p}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value v x| ≤ M₂) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.mulBounded u v) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ W1p0Aniso.value u x * W1p0Aniso.partialDerivLp v j x +
        W1p0Aniso.partialDerivLp u j x * W1p0Aniso.value v x :=
  W1p0Aniso.partialDerivLp_mulBounded_ae
    (memLp_top_of_bound (Lp.aestronglyMeasurable _) M₁
      (hu.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h))
    (memLp_top_of_bound (Lp.aestronglyMeasurable _) M₂
      (hv.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)) j

/-- Explicit a.e. uniform bound on `W1p0Aniso.mulBounded u v`. -/
theorem W1p0Aniso.abs_value_mulBounded_le_ae {M₁ M₂ : ℝ} {u v : W1p0Aniso Omega p}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value v x| ≤ M₂) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      |W1p0Aniso.value (W1p0Aniso.mulBounded u v) x| ≤ M₁ * M₂ := by
  filter_upwards [W1p0Aniso.value_mulBounded_ae_of_bound hu hv, hu, hv] with x hmul h1 h2
  rw [hmul, _root_.abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- `W1p0Aniso.mulBounded u v` remains in `L^∞(Omega)` when `u, v ∈ L^∞(Omega)`. -/
theorem W1p0Aniso.memLp_top_value_mulBounded {u v : W1p0Aniso Omega p}
    (hu : MemLp (W1p0Aniso.value u) ∞ (volume.restrict (Omega : Set _)))
    (hv : MemLp (W1p0Aniso.value v) ∞ (volume.restrict (Omega : Set _))) :
    MemLp (W1p0Aniso.value (W1p0Aniso.mulBounded u v)) ∞ (volume.restrict (Omega : Set _)) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ((eLpNormEssSup (W1p0Aniso.value u) (volume.restrict (Omega : Set _))).toReal *
      (eLpNormEssSup (W1p0Aniso.value v) (volume.restrict (Omega : Set _))).toReal)
    ((W1p0Aniso.abs_value_mulBounded_le_ae (abs_le_essSup_toReal_ae hu)
      (abs_le_essSup_toReal_ae hv)).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)

/-- Product `G(u) * φ` in `W1p0Aniso Omega p` for a `C¹` globally Lipschitz function `G : ℝ → ℝ`
not necessarily vanishing at `0`, constructed via `(G(u) - G(0)) * φ + G(0) • φ`. -/
def W1p0Aniso.compMulBounded {G : ℝ → ℝ} {L : ℝ≥0} (hG : ContDiff ℝ 1 G)
    (hL : ∀ t, ‖deriv G t‖₊ ≤ L) (u phi : W1p0Aniso Omega p) : W1p0Aniso Omega p :=
  W1p0Aniso.mulBounded
    (W1p0Aniso.contDiffComp (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u) phi +
    G 0 • phi

theorem W1p0Aniso.compMulBounded_def {G : ℝ → ℝ} {L : ℝ≥0} (hG : ContDiff ℝ 1 G)
    (hL : ∀ t, ‖deriv G t‖₊ ≤ L) (u phi : W1p0Aniso Omega p) :
    W1p0Aniso.compMulBounded hG hL u phi =
      W1p0Aniso.mulBounded
        (W1p0Aniso.contDiffComp (M := L) (hG.sub contDiff_const)
          (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u) phi +
        G 0 • phi := by rfl

/-- Pointwise a.e. value `G(u) * φ` of `W1p0Aniso.compMulBounded` whenever `G ∘ u` and `φ` are
essentially bounded on `Omega`. -/
theorem W1p0Aniso.value_compMulBounded_ae {G : ℝ → ℝ} {L : ℝ≥0} {M₁ M₂ : ℝ}
    (hG : ContDiff ℝ 1 G) (hL : ∀ t, ‖deriv G t‖₊ ≤ L) {u phi : W1p0Aniso Omega p}
    (hGu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |G (W1p0Aniso.value u x)| ≤ M₁)
    (hphi : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value phi x| ≤ M₂) :
    (W1p0Aniso.value (W1p0Aniso.compMulBounded hG hL u phi) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ G (W1p0Aniso.value u x) * W1p0Aniso.value phi x := by
  set w := W1p0Aniso.contDiffComp (M := L) (hG.sub contDiff_const)
    (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u
  have hw_le : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value w x| ≤ M₁ + |G 0| := by
    filter_upwards [W1p0Aniso.value_contDiffComp_ae (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u, hGu] with x h1 h2
    rw [h1]; exact (abs_sub _ _).trans (add_le_add_left h2 |G 0|)
  rw [W1p0Aniso.compMulBounded_def, W1p0Aniso.value_add, W1p0Aniso.value_smul]
  filter_upwards [Lp.coeFn_add (W1p0Aniso.value (W1p0Aniso.mulBounded w phi))
      (G 0 • W1p0Aniso.value phi),
    Lp.coeFn_smul (G 0) (W1p0Aniso.value phi),
    W1p0Aniso.value_mulBounded_ae_of_bound hw_le hphi,
    W1p0Aniso.value_contDiffComp_ae (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u]
    with x hadd hsm hmul hwv
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul, hwv]; ring

/-- Leibniz and chain rule for weak partial derivatives of `W1p0Aniso.compMulBounded`. -/
theorem W1p0Aniso.partialDerivLp_compMulBounded_ae {G : ℝ → ℝ} {L : ℝ≥0} {M₁ M₂ : ℝ}
    (hG : ContDiff ℝ 1 G) (hL : ∀ t, ‖deriv G t‖₊ ≤ L) {u phi : W1p0Aniso Omega p}
    (hGu : ∀ᵐ x ∂volume.restrict (Omega : Set _), |G (W1p0Aniso.value u x)| ≤ M₁)
    (hphi : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value phi x| ≤ M₂) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.compMulBounded hG hL u phi) j :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ G (W1p0Aniso.value u x) * W1p0Aniso.partialDerivLp phi j x +
        deriv G (W1p0Aniso.value u x) * W1p0Aniso.partialDerivLp u j x * W1p0Aniso.value phi x := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  set w := W1p0Aniso.contDiffComp (M := L) (hG.sub contDiff_const)
    (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u
  have hw_le : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1p0Aniso.value w x| ≤ M₁ + |G 0| := by
    filter_upwards [W1p0Aniso.value_contDiffComp_ae (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u, hGu] with x h1 h2
    rw [h1]; exact (abs_sub _ _).trans (add_le_add_left h2 |G 0|)
  rw [W1p0Aniso.compMulBounded_def, W1p0Aniso.partialDerivLp_add, W1p0Aniso.partialDerivLp_smul]
  filter_upwards [Lp.coeFn_add (W1p0Aniso.partialDerivLp (W1p0Aniso.mulBounded w phi) j)
      (G 0 • W1p0Aniso.partialDerivLp phi j),
    Lp.coeFn_smul (G 0) (W1p0Aniso.partialDerivLp phi j),
    W1p0Aniso.partialDerivLp_mulBounded_ae_of_bound hw_le hphi j,
    W1p0Aniso.value_contDiffComp_ae (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u,
    W1p0Aniso.partialDerivLp_contDiffComp_ae (M := L) (hG.sub contDiff_const)
      (fun t ↦ by simpa only [deriv_sub_const] using hL t) (sub_self (G 0)) u j]
    with x hadd hsm hmul hwv hwd
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul, hwv, hwd,
    deriv_sub_const]; ring

end BoundedAlgebra

end AnisotropicSobolev

end
