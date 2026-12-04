/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.LevelOne.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
public import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.PowerSeries.Evaluation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing

/-!
# Rohrlich Cyclotomic Nonvanishing and Weierstrass Zero Finiteness

This module develops the analytic and $p$-adic power-series nonvanishing foundations underlying
Kato's Euler system and modular Iwasawa Selmer theory:

1. **Unconditional outer critical nonvanishing for modular and twisted $L$-functions**:
   Using $\sigma_a \le (k + 1) / 2$ and uniqueness of analytic continuation, we extend
   `CuspForm.LSeries_qExpansion_coeff_eq` to $\mathrm{Re}(s) > (k + 1) / 2$. Combined with the
   Euler product and Hecke's Fricke functional equation, this yields $L(f, j) \neq 0$ and
   $L(f \otimes \psi, j) \neq 0$ across all outer critical integers $1 \le j \le k - 1$,
   $j \neq k / 2$ for every even-weight newform $f$, and concretely for Ramanujan's discriminant
   $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$.
2. **Rohrlich's cyclotomic character averaging along $p^n$-towers** (Rohrlich 1984, §3):
   Orthogonality of Dirichlet characters modulo $p^n$ and dominated convergence show that the
   normalized character average (and primitive character average) converges to $c_1 = 1$, proving
   unconditional existence of nonvanishing primitive cyclotomic twists at deep layers.
3. **Weierstrass preparation zero finiteness and Kato's nontriviality criterion**
   (Kato 2004, §14.2--14.5):
   Over any complete DVR $(\mathcal{O}, \mathfrak{m})$, Weierstrass preparation identifies the
   distinguished factor of $F \neq 0$ with `TauCeti.Iwasawa.charPoly`, bounding zeros in
   $\mathfrak{m}$ and across $\mathcal{O}$-torsion-free domains by the $\lambda$-invariant and
   deducing nontriviality of $L_p$ from any single nonvanishing twist.
4. **Explicit unconditional witnesses and sharpness counterexamples** on
   `TauCeti.discriminantEigenform` and $\mathbb{Z}_p\llbracket X \rrbracket$.

## References

* D. E. Rohrlich, *On $L$-functions of elliptic curves and cyclotomic towers*, Invent. Math. **75**
  (1984), 409--423, §3.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117--290, §14.2--14.5.
-/

public section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 IsLocalRing Matrix.SpecialLinearGroup
open ModularForm Polynomial PowerSeries Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### 1. Outer Critical Nonvanishing of Modular and Twisted $L$-Functions -/

/-- Analytic continuation identifies the $q$-expansion `LSeries` of a positive-weight cusp form
with `(Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s` across the entire Rankin--Selberg
half-plane `((k : ℝ) + 1) / 2 < s.re` (`prop:rohrlich-lseries-continuation-eq`). -/
theorem rohrlichCyclotomic_LSeries_qExpansion_coeff_eq {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (hk : 0 < k) (f : CuspForm Γ k) (s : ℂ)
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  obtain ⟨G, hG_diff, hG_eq⟩ :=
    (CuspForm.hasEntireExtension_qExpansion_coeff f).exists_extension
  have habs : LSeries.abscissaOfAbsConv
      (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤ ((((k : ℝ) + 1) / 2 : ℝ) : EReal) :=
    CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f
  have hG_id : G = fun z ↦ (Γ.strictWidthInfty : ℂ) ^ (-z) * ModularForm.L hk f z := by
    refine CuspForm.eq_strictWidthInfty_cpow_mul_L f hk hG_diff fun {z} hz ↦ hG_eq ?_
    refine habs.trans_lt ?_
    exact_mod_cast (show ((k : ℝ) + 1) / 2 < z.re by linarith)
  have key := hG_eq (habs.trans_lt (by exact_mod_cast hs))
  rw [hG_id] at key
  exact key.symm

/-- On $\Gamma_1(N)$, where the cusp at $\infty$ has strict width $1$, the $q$-expansion `LSeries`
coincides with `ModularForm.L` on `((k : ℝ) + 1) / 2 < s.re`
(`prop:rohrlich-lseries-continuation-eq`). -/
theorem rohrlichCyclotomic_LSeries_gamma1_eq_L {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f).coeff n) s = ModularForm.L hk f s := by
  have hL := rohrlichCyclotomic_LSeries_qExpansion_coeff_eq hk f s hs
  rw [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
  exact hL

/-- Unconditional nonvanishing of `ModularForm.L` for a normalized full Hecke eigenform on the
convergent right critical half-plane `((k : ℝ) + 1) / 2 < s.re`
(`thm:rohrlich-right-critical-ne-zero`). -/
theorem rohrlichRightCritical_eigenform_L_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : Eigenform N k) (hk : 0 < k)
    (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 := by
  rw [← rohrlichCyclotomic_LSeries_gamma1_eq_L hk f.toCuspForm s hs]
  exact f.LSeries_ne_zero_of_lt_re hs

/-- Unconditional nonvanishing of `ModularForm.L` for any newform on `((k : ℝ) + 1) / 2 < s.re`
(`thm:rohrlich-right-critical-ne-zero`). -/
theorem rohrlichRightCritical_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : Newform N k) (hk : 0 < k) (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 := by
  simpa only [Newform.toEigenform_toCuspForm] using
    rohrlichRightCritical_eigenform_L_ne_zero f.toEigenform hk s hs

/-- Unconditional nonvanishing of `ModularForm.L` for the primitive twist `f.primitiveTwist ψ` of a
newform by any Dirichlet character `ψ` on `((k : ℝ) + 1) / 2 < s.re`
(`thm:rohrlich-right-critical-ne-zero`). -/
theorem rohrlichRightCritical_primitiveTwist_ne_zero {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (hk : 0 < k) (s : ℂ)
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk (f.primitiveTwist ψ).toCuspForm s ≠ 0 :=
  rohrlichRightCritical_ne_zero (f.primitiveTwist ψ) hk s hs

/-- Two-form Fricke functional-equation reflection of nonvanishing from the right critical integer
`k - j` to the dual left critical integer `j` (`1 ≤ j < k`) using nonvanishing of `(2π)^{-m} Γ(m)`
at positive integers (`thm:rohrlich-left-critical-ne-zero`). -/
theorem rohrlichLeftCritical_cuspForm_ne_zero_of_fricke
    {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} [Γ₁.IsArithmetic] [Γ₂.IsArithmetic]
    {k : ℕ} (hk : (0 : ℤ) < (k : ℤ)) (f : CuspForm Γ₁ (k : ℤ)) (g : CuspForm Γ₂ (k : ℤ))
    (N : ℕ) [NeZero N]
    (hg : (g : ℍ → ℂ) =
      (Real.sqrt N : ℂ) ^ (2 - (k : ℤ)) • ((f : ℍ → ℂ) ∣[(k : ℤ)] TauCeti.frickeGL ℝ N))
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k)
    (hright : ModularForm.L hk g ((k - j : ℕ) : ℂ) ≠ 0) :
    ModularForm.L hk f (j : ℂ) ≠ 0 := by
  have hkj_pos : 1 ≤ k - j := by omega
  have hΛ_g : ModularForm.Λ hk g ((k - j : ℕ) : ℂ) ≠ 0 := by
    have hm : ((k - j : ℕ) : ℂ) = ((k - j - 1 : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hkj_pos]
    rw [hm] at hright ⊢
    exact (ModularForm.Λ_natCast_add_one_eq_zero_iff hk g (k - j - 1)).not.mpr hright
  set Np : ℕ+ := N.toPNat (NeZero.pos N)
  have hN0 : ((Np : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Np.ne_zero
  have hfricke_g : CuspForm.frickeCompletedL g Np ((k - j : ℕ) : ℂ) ≠ 0 := by
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ g Np hk]
    refine mul_ne_zero ?_ hΛ_g
    intro h0
    exact hN0 ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hfe :=
    CuspForm.frickeCompletedL_functional_equation f g N hg ((k - j : ℕ) : ℂ)
  have hsub_c : ((k : ℤ) : ℂ) - ((k - j : ℕ) : ℂ) = (j : ℂ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega)]
    ring
  rw [hsub_c] at hfe
  have hfricke_f : CuspForm.frickeCompletedL f Np (j : ℂ) ≠ 0 := by
    rw [hfe]
    exact mul_ne_zero (zpow_ne_zero (k : ℤ) Complex.I_ne_zero) hfricke_g
  have hΛ_f : ModularForm.Λ hk f (j : ℂ) ≠ 0 := by
    intro h0
    apply hfricke_f
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ f Np hk, h0, mul_zero]
  have hj_succ : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hj1]
  rw [hj_succ] at hΛ_f ⊢
  exact (ModularForm.Λ_natCast_add_one_eq_zero_iff hk f (j - 1)).not.mp hΛ_f

/-- Unconditional nonvanishing of `ModularForm.L` for any newform `f` at every left outer critical
integer `j` satisfying `1 ≤ j` and `2 * j + 1 < k`, via Fricke reflection against `f.conj`
(`thm:rohrlich-left-critical-ne-zero`). -/
theorem rohrlichLeftCritical_ne_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : (0 : ℤ) < (k : ℤ)) (j : ℕ)
    (hj1 : 1 ≤ j) (hjk : 2 * j + 1 < k) :
    ModularForm.L hk f.toCuspForm (j : ℂ) ≠ 0 := by
  have hright_re : (((k : ℤ) : ℝ) + 1) / 2 < (((k - j : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re, Int.cast_natCast]
    have hjkR : (2 : ℝ) * j + 1 < k := by exact_mod_cast hjk
    have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub (by omega)
    linarith
  have hconj_ne : ModularForm.L hk f.conj.toCuspForm ((k - j : ℕ) : ℂ) ≠ 0 :=
    rohrlichRightCritical_ne_zero f.conj hk ((k - j : ℕ) : ℂ) hright_re
  have hpseudo_ne : f.frickePseudoEigenvalue ≠ 0 := by
    intro hp0
    have hn := f.norm_frickePseudoEigenvalue
    rw [hp0, norm_zero] at hn
    norm_num at hn
  set g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) :=
    TauCeti.normalizedFrickeOperatorCusp (k : ℤ) f.toCuspForm
  have hg_eq : g = f.frickePseudoEigenvalue • f.conj.toCuspForm :=
    f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul
  have hg_L_ne : ModularForm.L hk g ((k - j : ℕ) : ℂ) ≠ 0 := by
    have hkj_pos : 1 ≤ k - j := by omega
    have hm : ((k - j : ℕ) : ℂ) = ((k - j - 1 : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hkj_pos]
    rw [hm] at hconj_ne ⊢
    intro hLg0
    have hΛ0 : ModularForm.Λ hk g (((k - j - 1 : ℕ) : ℂ) + 1) = 0 :=
      (ModularForm.Λ_natCast_add_one_eq_zero_iff hk g (k - j - 1)).mpr hLg0
    have hΛ_conj : ModularForm.Λ hk f.conj.toCuspForm (((k - j - 1 : ℕ) : ℂ) + 1) ≠ 0 :=
      (ModularForm.Λ_natCast_add_one_eq_zero_iff hk f.conj.toCuspForm (k - j - 1)).not.mpr hconj_ne
    set Np : ℕ+ := N.toPNat (NeZero.pos N)
    have hN0 : ((Np : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Np.ne_zero
    have hfr0 : CuspForm.frickeCompletedL g Np (((k - j - 1 : ℕ) : ℂ) + 1) = 0 := by
      rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ g Np hk, hΛ0, mul_zero]
    rw [hg_eq, CuspForm.frickeCompletedL_smul,
      CuspForm.frickeCompletedL_eq_cpow_mul_Λ f.conj.toCuspForm Np hk] at hfr0
    have hpow_ne : ((Np : ℕ) : ℂ) ^ ((((k - j - 1 : ℕ) : ℂ) + 1) / 2) ≠ 0 := by
      intro h0
      exact hN0 ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    exact mul_ne_zero hpseudo_ne (mul_ne_zero hpow_ne hΛ_conj) hfr0
  refine rohrlichLeftCritical_cuspForm_ne_zero_of_fricke hk f.toCuspForm g N
    ?_ j hj1 (by omega) hg_L_ne
  simp only [g, TauCeti.coe_normalizedFrickeOperatorCusp, TauCeti.atkinLehnerNormalizer_def]

/-- Unconditional nonvanishing of `ModularForm.L` across **all** outer critical integers
`1 ≤ j ≤ k - 1`, `j ≠ k / 2`, for every newform `f` of positive even weight `k`
(`thm:rohrlich-outer-critical-ne-zero`). -/
theorem rohrlichOuterCritical_ne_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : (0 : ℤ) < (k : ℤ)) (hk_even : Even k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hne : j ≠ k / 2) :
    ModularForm.L hk f.toCuspForm (j : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm_div : (m + m) / 2 = m := by omega
  rw [hm_div] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact rohrlichLeftCritical_ne_zero f hk j hj1 (by omega)
  · refine rohrlichRightCritical_ne_zero f hk (j : ℂ) ?_
    simp only [Complex.natCast_re, Int.cast_natCast]
    have hjR : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
    push_cast at hjR ⊢
    linarith

/-- Unconditional nonvanishing of `ModularForm.L` across **all** outer critical integers
`1 ≤ j ≤ k - 1`, `j ≠ k / 2`, for the primitive twist `f.primitiveTwist ψ` of any even-weight
newform `f` by any Dirichlet character `ψ` (`thm:rohrlich-outer-critical-ne-zero`). -/
theorem rohrlichOuterCritical_primitiveTwist_ne_zero {N M : ℕ} [NeZero N] [NeZero M] {k : ℕ}
    (f : Newform N (k : ℤ)) (ψ : DirichletCharacter ℂ M)
    (hk : (0 : ℤ) < (k : ℤ)) (hk_even : Even k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hne : j ≠ k / 2) :
    ModularForm.L hk (f.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0 :=
  rohrlichOuterCritical_ne_zero (f.primitiveTwist ψ) hk hk_even j hj1 hjk hne

/-- Ramanujan's modular discriminant $\Delta$, bundled as a level-one `Newform 1 12`
(`cor:rohrlich-discriminant-critical-ne-zero`). -/
@[expose] noncomputable def rohrlichDiscriminantNewform : Newform 1 12 where
  toCuspForm := TauCeti.discriminantEigenform.toCuspForm
  χ := TauCeti.discriminantEigenform.χ
  mem_charSpace := TauCeti.discriminantEigenform.mem_charSpace
  eigenvalue := fun n _ ↦ TauCeti.discriminantEigenform.eigenvalue n
  isEigen := fun n _ ↦ TauCeti.discriminantEigenform.isEigen n
  ne_zero := TauCeti.discriminantEigenform.ne_zero
  isNew := by
    rw [TauCeti.cuspFormsNew_one]
    exact Submodule.mem_top
  isNorm := by
    simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- The underlying $\Gamma_1(1)$ cusp form of `rohrlichDiscriminantNewform` is
`TauCeti.discriminantEigenform.toCuspForm` (`cor:rohrlich-discriminant-critical-ne-zero`). -/
@[simp]
theorem rohrlichDiscriminantNewform_toCuspForm :
    rohrlichDiscriminantNewform.toCuspForm = TauCeti.discriminantEigenform.toCuspForm :=
  rfl

/-- On the upper half-plane, `rohrlichDiscriminantNewform` evaluates as `ModularForm.discriminant`
(`cor:rohrlich-discriminant-critical-ne-zero`). -/
theorem coe_rohrlichDiscriminantNewform :
    (rohrlichDiscriminantNewform.toCuspForm : ℍ → ℂ) = ModularForm.discriminant := by
  simp

/-- Under `TauCeti.levelOneNewformBasis 12`, `rohrlichDiscriminantNewform` maps to Mathlib's
level-one cusp form `CuspForm.discriminant` (`cor:rohrlich-discriminant-critical-ne-zero`). -/
theorem rohrlichDiscriminant_levelOneBasis_eq :
    TauCeti.levelOneNewformBasis 12 rohrlichDiscriminantNewform = CuspForm.discriminant := by
  ext z
  simp [TauCeti.coe_levelOneNewformBasis_apply]

/-- Unconditional nonvanishing of Ramanujan's discriminant $L$-function $L(\Delta, j) \neq 0$ (on
`TauCeti.discriminantEigenform`) at every outer critical integer $1 \le j \le 11$, $j \neq 6$
(`cor:rohrlich-discriminant-critical-ne-zero`). -/
theorem discriminant_critical_L_ne_zero (j : ℕ) (hj1 : 1 ≤ j) (hj11 : j ≤ 11) (hne : j ≠ 6) :
    ModularForm.L (by norm_num : (0 : ℤ) < 12)
      TauCeti.discriminantEigenform.toCuspForm (j : ℂ) ≠ 0 := by
  rw [← rohrlichDiscriminantNewform_toCuspForm]
  exact rohrlichOuterCritical_ne_zero (k := 12) rohrlichDiscriminantNewform
    (by norm_num) ⟨6, rfl⟩ j hj1 hj11 hne

/-- Unconditional nonvanishing of `ModularForm.L` on `CuspForm.discriminant` at every outer
critical integer $1 \le j \le 11$, $j \neq 6$, extending `TauCeti.L_levelOneNewformBasis_ne_zero`
across both halves of the critical strip (`cor:rohrlich-discriminant-critical-ne-zero`). -/
theorem discriminant_cuspForm_critical_L_ne_zero (j : ℕ) (hj1 : 1 ≤ j) (hj11 : j ≤ 11)
    (hne : j ≠ 6) :
    ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant (j : ℂ) ≠ 0 := by
  by_cases hj8 : 8 ≤ j
  · rw [← rohrlichDiscriminant_levelOneBasis_eq]
    refine TauCeti.L_levelOneNewformBasis_ne_zero (by norm_num) rohrlichDiscriminantNewform ?_
    simp only [Complex.natCast_re]
    have hjR : (8 : ℝ) ≤ j := by exact_mod_cast hj8
    linarith
  · intro hL0
    have hj_succ : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hj1]
    rw [hj_succ] at hL0
    have hΛ0 : ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant
        (((j - 1 : ℕ) : ℂ) + 1) = 0 :=
      (ModularForm.Λ_natCast_add_one_eq_zero_iff (by norm_num) CuspForm.discriminant (j - 1)).mpr
        hL0
    have hΛ_eq : ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant
        (((j - 1 : ℕ) : ℂ) + 1) =
      ModularForm.Λ (by norm_num : (0 : ℤ) < 12) TauCeti.discriminantEigenform.toCuspForm
        (((j - 1 : ℕ) : ℂ) + 1) := by
      rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
      congr 1
      ext t
      simp [TauCeti.coe_discriminantEigenform]
    rw [hΛ_eq] at hΛ0
    have hLg1 : ModularForm.L (by norm_num : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform.toCuspForm (j : ℂ) = 0 := by
      rw [hj_succ]
      exact (ModularForm.Λ_natCast_add_one_eq_zero_iff (by norm_num)
        TauCeti.discriminantEigenform.toCuspForm (j - 1)).mp hΛ0
    exact discriminant_critical_L_ne_zero j hj1 hj11 hne hLg1

/-- Unconditional nonvanishing of $L(\Delta \otimes \psi, j) \neq 0$ for the primitive twist of
Ramanujan's discriminant by any Dirichlet character $\psi$ at every outer critical integer
$1 \le j \le 11$, $j \neq 6$ (`cor:rohrlich-discriminant-critical-ne-zero`). -/
theorem discriminant_primitiveTwist_critical_L_ne_zero {M : ℕ} [NeZero M]
    (ψ : DirichletCharacter ℂ M) (j : ℕ) (hj1 : 1 ≤ j) (hj11 : j ≤ 11) (hne : j ≠ 6) :
    ModularForm.L (by norm_num : (0 : ℤ) < 12)
      (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0 :=
  rohrlichOuterCritical_primitiveTwist_ne_zero (k := 12) rohrlichDiscriminantNewform ψ
    (by norm_num) ⟨6, rfl⟩ j hj1 hj11 hne

/-! ### 2. Rohrlich's Cyclotomic Character Averaging Along $p^n$-Towers -/

/-- The $p$-depletion of a Dirichlet-series coefficient sequence `c : ℕ → ℂ`, setting
coefficients at indices divisible by `p` to zero (`def:rohrlich-cyclotomic-average`). -/
@[expose] def rohrlichDeplete (p : ℕ) (c : ℕ → ℂ) (m : ℕ) : ℂ :=
  if p ∣ m then 0 else c m

/-- Every $p$-depleted coefficient sequence vanishes at index $0$
(`def:rohrlich-cyclotomic-average`). -/
@[simp]
theorem rohrlichDeplete_zero (p : ℕ) (c : ℕ → ℂ) :
    rohrlichDeplete p c 0 = 0 := by
  simp [rohrlichDeplete]

/-- For $p \ge 2$, $p$-depletion preserves the leading coefficient $c_1$
(`def:rohrlich-cyclotomic-average`). -/
@[simp]
theorem rohrlichDeplete_one {p : ℕ} (hp : 2 ≤ p) (c : ℕ → ℂ) :
    rohrlichDeplete p c 1 = c 1 := by
  rw [rohrlichDeplete, ite_eq_right]
  intro hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd one_pos hdvd
  omega

/-- $p$-depletion vanishes at every multiple of $p$ (`def:rohrlich-cyclotomic-average`). -/
theorem rohrlichDeplete_of_dvd {p m : ℕ} (c : ℕ → ℂ) (hm : p ∣ m) :
    rohrlichDeplete p c m = 0 := by
  rw [rohrlichDeplete, ite_eq_left hm]

/-- Rohrlich's normalized cyclotomic character average at level $p^n$ for a Dirichlet series
$\sum_{m \ge 0} c_m \chi(m) m^{-s}$ (`def:rohrlich-cyclotomic-average`). -/
@[expose] noncomputable def cyclotomicCharacterAverage (p n : ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  (Nat.totient (p ^ n) : ℂ)⁻¹ *
    ∑ χ : DirichletCharacter ℂ (p ^ n), ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)

/-- Rohrlich's normalized average restricted to **primitive** Dirichlet characters of conductor
$p^n$ (`def:rohrlich-cyclotomic-average`). -/
@[expose]
noncomputable def rohrlichPrimitiveCyclotomicAverage (p n : ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ := by
  classical
  exact ((Finset.univ.filter fun χ : DirichletCharacter ℂ (p ^ n) ↦ χ.IsPrimitive).card : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ n) ↦ χ.IsPrimitive),
      ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)

private lemma dirichletChar_norm_le_one {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (m : ℕ) :
    ‖χ m‖ ≤ 1 := by
  by_cases hu : IsUnit (m : ZMod M)
  · obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq]
    have hpow : (χ u) ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- When `c 0 = 0`, the twisted Dirichlet series $\sum_{m} c_m \chi(m) m^{-s}$ coincides with
Mathlib's `LSeries (fun m ↦ c m * χ m) s` (`prop:rohrlich-cyclotomic-orthogonality-identity`). -/
theorem rohrlichCyclotomic_tsum_eq_LSeries {M : ℕ} (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (χ : DirichletCharacter ℂ M) (s : ℂ) :
    (∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) = LSeries (fun m ↦ c m * χ m) s := by
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hc0]
  · rw [LSeries.term_of_ne_zero hm, Complex.cpow_neg, div_eq_mul_inv]

/-- Character-orthogonality identity for `cyclotomicCharacterAverage`: averaging over all
Dirichlet characters modulo $p^n$ projects onto the residue class $m \equiv 1 \pmod{p^n}$
(`prop:rohrlich-cyclotomic-orthogonality-identity`). -/
theorem cyclotomicCharacterAverage_eq_congruent_tsum {p : ℕ} (hp : 2 ≤ p) (n : ℕ)
    (c : ℕ → ℂ) (s : ℂ) (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    cyclotomicCharacterAverage p n c s =
      ∑' m : ℕ, if (m : ZMod (p ^ n)) = 1 then c m * (m : ℂ) ^ (-s) else 0 := by
  have hp_pos : 0 < p ^ n := pow_pos (by omega) n
  let _ : NeZero (p ^ n) := ⟨hp_pos.ne'⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ n))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hχ_sum : ∀ χ : DirichletCharacter ℂ (p ^ n),
      Summable (fun m : ℕ ↦ c m * χ m * (m : ℂ) ^ (-s)) := by
    intro χ
    refine Summable.of_norm_bounded hsum fun m ↦ ?_
    calc ‖c m * χ m * (m : ℂ) ^ (-s)‖
        = ‖c m * (m : ℂ) ^ (-s)‖ * ‖χ m‖ := by
          rw [mul_right_comm, norm_mul]
      _ ≤ ‖c m * (m : ℂ) ^ (-s)‖ * 1 :=
          mul_le_mul_of_nonneg_left (dirichletChar_norm_le_one χ m) (norm_nonneg _)
      _ = ‖c m * (m : ℂ) ^ (-s)‖ := mul_one _
  rw [cyclotomicCharacterAverage, ← Summable.tsum_finsetSum (fun χ _ ↦ hχ_sum χ), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hpull : (∑ χ : DirichletCharacter ℂ (p ^ n), c m * χ m * (m : ℂ) ^ (-s)) =
      c m * (m : ℂ) ^ (-s) * ∑ χ : DirichletCharacter ℂ (p ^ n), χ (m : ZMod (p ^ n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    ring
  rw [hpull, DirichletCharacter.sum_characters_eq ℂ (m : ZMod (p ^ n))]
  have htot_ne : (Nat.totient (p ^ n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp_pos).ne'
  split_ifs with hm
  · rw [← mul_assoc, mul_comm (Nat.totient (p ^ n) : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ htot_ne,
      mul_one]
  · simp

/-- Explicit Rohrlich tail bound: for $p \ge 2$ and $n \ge 1$, every integer $m \ge 2$ satisfying
$m \equiv 1 \pmod{p^n}$ obeys $m \ge p^n + 1$, bounding $|\mathrm{Avg}_{p^n}(c, s) - c_1|$ by the
tail $\sum_{m \ge p^n + 1} |c_m m^{-s}|$ (`prop:rohrlich-cyclotomic-orthogonality-identity`). -/
theorem rohrlichCyclotomic_norm_average_sub_le {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    ‖cyclotomicCharacterAverage p n c s - c 1‖ ≤
      ∑' m : ℕ, if p ^ n + 1 ≤ m then ‖c m * (m : ℂ) ^ (-s)‖ else 0 := by
  rw [cyclotomicCharacterAverage_eq_congruent_tsum hp n c s hsum]
  have h1 : c 1 = ∑' m : ℕ, (if m = 1 then c m * (m : ℂ) ^ (-s) else 0) := by
    rw [tsum_ite_eq, Nat.cast_one, Complex.one_cpow, mul_one]
  have hf1 : Summable (fun m : ℕ ↦ if (m : ZMod (p ^ n)) = 1 then c m * (m : ℂ) ^ (-s) else 0) := by
    refine Summable.of_norm_bounded hsum fun m ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hf2 : Summable (fun m : ℕ ↦ if m = 1 then c m * (m : ℂ) ^ (-s) else (0 : ℂ)) :=
    summable_of_ne_finset_zero (s := {1}) fun m hm ↦ by
      rw [Finset.mem_singleton] at hm
      exact ite_eq_right hm
  have htail_sum :
      Summable (fun m : ℕ ↦ if p ^ n + 1 ≤ m then ‖c m * (m : ℂ) ^ (-s)‖ else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsum
    · intro m
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    · intro m
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _
  have hp1 : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  rw [h1, ← Summable.tsum_sub hf1 hf2]
  refine (norm_tsum_le_tsum_norm (hf1.sub hf2).norm).trans ?_
  refine Summable.tsum_le_tsum (fun m ↦ ?_) (hf1.sub hf2).norm htail_sum
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hc0]
  rcases eq_or_ne m 1 with rfl | hm1
  · have hnot : ¬ (p ^ n + 1 ≤ 1) := by omega
    simp [hnot]
  · rw [ite_eq_right hm1, sub_zero]
    by_cases hmod : (m : ZMod (p ^ n)) = 1
    · rw [ite_eq_left hmod]
      have hge : p ^ n + 1 ≤ m := by
        by_contra hlt
        have h1lt : 1 < p ^ n := lt_of_lt_of_le one_lt_two hp1
        let _ : Fact (1 < p ^ n) := ⟨h1lt⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (not_le.mp hlt)) with hm_lt | rfl
        · have hval := congrArg ZMod.val hmod
          rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_one] at hval
          exact hm1 hval
        · rw [ZMod.natCast_self] at hmod
          exact zero_ne_one hmod
      rw [ite_eq_left hge]
    · rw [ite_eq_right hmod, norm_zero]
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl

/-- General limit formula for Rohrlich's cyclotomic character average: for any $p \ge 2$ and any
absolutely summable Dirichlet series with $c_0 = 0$, the normalized character average modulo $p^n$
converges to $c_1$ as $n \to \infty$ (`thm:rohrlich-cyclotomic-average-tendsto-one`). -/
theorem rohrlichCyclotomic_average_tendsto_coeff_one {p : ℕ} (hp : 2 ≤ p)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    Tendsto (fun n : ℕ ↦ cyclotomicCharacterAverage p n c s) atTop (𝓝 (c 1)) := by
  have heq : (fun n : ℕ ↦ cyclotomicCharacterAverage p n c s) =
      fun n : ℕ ↦ ∑' m : ℕ, if (m : ZMod (p ^ n)) = 1 then c m * (m : ℂ) ^ (-s) else 0 :=
    funext fun n ↦ cyclotomicCharacterAverage_eq_congruent_tsum hp n c s hsum
  rw [heq]
  have hlim_val : c 1 = ∑' m : ℕ, (if m = 1 then c 1 else 0) := by
    rw [tsum_ite_eq]
  rw [hlim_val]
  refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) (Eventually.of_forall fun n m ↦ ?_)
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [hc0]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · rw [ite_eq_right hm1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hpow : m < p ^ n := by
        calc m < 2 ^ m := m.lt_two_pow_self
          _ ≤ p ^ m := Nat.pow_le_pow_left hp m
          _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
      have h1lt : 1 < p ^ n := by omega
      have hne_mod : (m : ZMod (p ^ n)) ≠ 1 := by
        intro hcongr
        let _ : Fact (1 < p ^ n) := ⟨h1lt⟩
        have hval := congrArg ZMod.val hcongr
        rw [ZMod.val_natCast_of_lt hpow, ZMod.val_one] at hval
        exact hm1 hval
      rw [ite_eq_right hne_mod]
  · split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

/-- **Rohrlich's Cyclotomic Averaging Theorem** (Rohrlich 1984, §3): for $p \ge 2$ and any
normalized ($c_1 = 1$, $c_0 = 0$) absolutely summable Dirichlet series, the normalized average over
all Dirichlet characters modulo $p^n$ converges to $1$ as $n \to \infty$
(`thm:rohrlich-cyclotomic-average-tendsto-one`). -/
theorem cyclotomicCharacterAverage_tendsto_one {p : ℕ} (hp : 2 ≤ p)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    Tendsto (fun n : ℕ ↦ cyclotomicCharacterAverage p n c s) atTop (𝓝 1) := by
  rw [← hc1]
  exact rohrlichCyclotomic_average_tendsto_coeff_one hp c hc0 s hsum

private lemma summable_eigenform_terms {N : ℕ} [NeZero N] {k : ℤ}
    (f : Eigenform N k) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    Summable (fun m : ℕ ↦ ‖(qExpansion 1 f.toCuspForm).coeff m * (m : ℂ) ^ (-s)‖) := by
  have hls := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs
  rw [strictWidthInfty_Gamma1] at hls
  refine hls.norm.congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have hc0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    simp [hc0]
  · rw [LSeries.term_of_ne_zero hm, Complex.cpow_neg, div_eq_mul_inv]

/-- Specialization of Rohrlich's cyclotomic averaging theorem to the $p$-depleted $L$-series of any
normalized full Hecke eigenform $f$ on $\mathrm{Re}(s) > (k + 1) / 2$
(`thm:rohrlich-cyclotomic-average-tendsto-one`). -/
theorem rohrlichCyclotomic_eigenform_average_tendsto_one {N p : ℕ} [NeZero N] (hp : 2 ≤ p)
    {k : ℤ} (f : Eigenform N k) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re) :
    Tendsto
      (fun n : ℕ ↦
        cyclotomicCharacterAverage p n
          (rohrlichDeplete p (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m)) s)
      atTop (𝓝 1) := by
  refine cyclotomicCharacterAverage_tendsto_one hp _ (rohrlichDeplete_zero p _)
    (by rw [rohrlichDeplete_one hp, h₁]) s ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_eigenform_terms f hs)
  dsimp only [rohrlichDeplete]
  split_ifs
  · rw [zero_mul, norm_zero]
    exact norm_nonneg _
  · exact le_rfl

/-- Unconditional existence of a nonvanishing cyclotomic twist (with twisted Dirichlet value of
norm at least $1 / 2$) at every sufficiently deep level $p^n$
(`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem exists_nonvanishing_cyclotomicTwist_at_depth {p : ℕ} (hp : 2 ≤ p)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ χ : DirichletCharacter ℂ (p ^ n),
      ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s) ≠ 0 ∧
        (1 / 2 : ℝ) ≤ ‖∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)‖ := by
  have htend := cyclotomicCharacterAverage_tendsto_one hp c hc0 hc1 s hsum
  have hev : ∀ᶠ n : ℕ in atTop, dist (cyclotomicCharacterAverage p n c s) 1 < 1 / 2 :=
    Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hdist : ‖cyclotomicCharacterAverage p n c s - 1‖ < 1 / 2 := by
    simpa only [dist_eq_norm] using hN₀ n hn
  have hlow : (1 / 2 : ℝ) ≤ ‖cyclotomicCharacterAverage p n c s‖ := by
    have htri : (1 : ℝ) - ‖cyclotomicCharacterAverage p n c s‖ ≤
        ‖1 - cyclotomicCharacterAverage p n c s‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (cyclotomicCharacterAverage p n c s)
    rw [norm_sub_rev] at htri
    linarith
  by_contra hall
  push Not at hall
  have hp_pos : 0 < p ^ n := pow_pos (by omega) n
  let _ : NeZero (p ^ n) := ⟨hp_pos.ne'⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ n))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard :
      (Finset.univ : Finset (DirichletCharacter ℂ (p ^ n))).card = Nat.totient (p ^ n) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p ^ n)]
  have htot_pos : (0 : ℝ) < Nat.totient (p ^ n) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_pos)
  have hsum_lt : ∑ χ : DirichletCharacter ℂ (p ^ n),
      ‖∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)‖ < (Nat.totient (p ^ n) : ℝ) * (1 / 2) := by
    calc ∑ χ : DirichletCharacter ℂ (p ^ n), ‖∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)‖
        < ∑ _χ : DirichletCharacter ℂ (p ^ n), (1 / 2 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun χ _ ↦ ?_
          by_cases hz : (∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) = 0
          · rw [hz, norm_zero]
            norm_num
          · exact hall χ hz
      _ = (Nat.totient (p ^ n) : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have havg_lt : ‖cyclotomicCharacterAverage p n c s‖ < 1 / 2 := by
    rw [cyclotomicCharacterAverage, norm_mul, norm_inv, Complex.norm_natCast]
    calc (Nat.totient (p ^ n) : ℝ)⁻¹ *
          ‖∑ χ : DirichletCharacter ℂ (p ^ n), ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)‖
        ≤ (Nat.totient (p ^ n) : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (p ^ n), ‖∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr htot_pos.le)
      _ < (Nat.totient (p ^ n) : ℝ)⁻¹ * ((Nat.totient (p ^ n) : ℝ) * (1 / 2)) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr htot_pos)
      _ = 1 / 2 := inv_mul_cancel_left₀ htot_pos.ne' (1 / 2)
  linarith

/-- For a prime $p$, a Dirichlet character modulo $p^{n+1}$ fails to be primitive if and only if it
is induced via `DirichletCharacter.changeLevel` from level $p^n$
(`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem rohrlichCyclotomic_not_isPrimitive_iff_mem_range {p n : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ (n + 1))) :
    ¬ χ.IsPrimitive ↔
      χ ∈ Set.range (DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ n))) := by
  have hp_pos : 0 < p ^ (n + 1) := pow_pos hp.pos (n + 1)
  let _ : NeZero (p ^ (n + 1)) := ⟨hp_pos.ne'⟩
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro hne
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    have hj_lt : j ≤ n := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact (hne hj_eq).elim
      · exact Nat.lt_succ_iff.mp hlt
    have hmem : p ^ n ∈ χ.conductorSet :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ
        (pow_dvd_pow p (Nat.le_succ n))).mpr (hj_eq ▸ pow_dvd_pow p hj_lt)
    obtain ⟨_, ψ, hψ⟩ := hmem
    exact ⟨ψ, hψ.symm⟩
  · rintro ⟨ψ, rfl⟩
    have hp_n_pos : 0 < p ^ n := pow_pos hp.pos n
    let _ : NeZero (p ^ n) := ⟨hp_n_pos.ne'⟩
    rw [DirichletCharacter.conductor_changeLevel]
    have hle : ψ.conductor ≤ p ^ n := Nat.le_of_dvd hp_n_pos ψ.conductor_dvd_level
    have hlt : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)
    omega

private lemma changeLevel_prime_pow_apply {p n : ℕ} (hn : 1 ≤ n)
    (ψ : DirichletCharacter ℂ (p ^ n)) (m : ℕ) :
    DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ n)) ψ m = ψ m := by
  by_cases hcop : Nat.Coprime m p
  · have hcop1 : IsCoprime (m : ℤ) (p ^ (n + 1) : ℤ) := by
      exact_mod_cast hcop.pow_right (n + 1)
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (pow_dvd_pow p (Nat.le_succ n)) hcop1
  · have hnu1 : ¬ IsUnit (m : ZMod (p ^ (n + 1))) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ hcop (hc.of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero n)))
    have hnu0 : ¬ IsUnit (m : ZMod (p ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ hcop (hc.of_dvd_right (dvd_pow_self p (by omega)))
    rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu0]

/-- Exact sieve relation expressing `rohrlichPrimitiveCyclotomicAverage` at level $p^{n+1}$ ($n \ge
1$) as $\frac{p}{p - 1} \mathrm{Avg}_{p^{n+1}} - \frac{1}{p - 1} \mathrm{Avg}_{p^n}$
(`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem rohrlichPrimitiveCyclotomicAverage_eq_linear_comb {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (c : ℕ → ℂ) (s : ℂ) :
    rohrlichPrimitiveCyclotomicAverage p (n + 1) c s =
      ((p : ℂ) / ((p : ℂ) - 1)) * cyclotomicCharacterAverage p (n + 1) c s -
        ((1 : ℂ) / ((p : ℂ) - 1)) * cyclotomicCharacterAverage p n c s := by
  classical
  have hp_pos1 : 0 < p ^ (n + 1) := pow_pos hp.pos (n + 1)
  have hp_pos0 : 0 < p ^ n := pow_pos hp.pos n
  let _ : NeZero (p ^ (n + 1)) := ⟨hp_pos1.ne'⟩
  let _ : NeZero (p ^ n) := ⟨hp_pos0.ne'⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ (n + 1)))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ n))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  set hdvd := pow_dvd_pow p (Nat.le_succ n)
  set Pset := Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (n + 1)) ↦ χ.IsPrimitive)
  set Iset := Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdvd)
  have hcompl : Psetᶜ = Iset := by
    ext χ
    simp only [Pset, Iset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, rohrlichCyclotomic_not_isPrimitive_iff_mem_range hp, Set.mem_range]
  have hdisj : Disjoint Pset Iset := hcompl ▸ disjoint_compl_right
  have hunion : Pset ∪ Iset = Finset.univ := hcompl ▸ Finset.union_compl Pset
  have hinj : Function.Injective (DirichletCharacter.changeLevel (R := ℂ) hdvd) :=
    DirichletCharacter.changeLevel_injective hdvd
  have hcard_univ1 :
      (Finset.univ : Finset (DirichletCharacter ℂ (p ^ (n + 1)))).card =
        Nat.totient (p ^ (n + 1)) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p ^ (n + 1))]
  have hcard_I : Iset.card = Nat.totient (p ^ n) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p ^ n)]
  have htot_succ : Nat.totient (p ^ (n + 1)) = p * Nat.totient (p ^ n) := by
    rw [Nat.totient_prime_pow hp (Nat.succ_pos n), Nat.totient_prime_pow hp hn,
      Nat.succ_sub_one]
    have hpow : p ^ n = p * p ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow, mul_assoc]
  have hcard_P : Pset.card = (p - 1) * Nat.totient (p ^ n) := by
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_univ1, hcard_I, htot_succ] at hadd
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1] at hadd ⊢
    linarith
  have hsum_I :
      (∑ χ ∈ Iset, ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) =
        ∑ ψ : DirichletCharacter ℂ (p ^ n), ∑' m : ℕ, c m * ψ m * (m : ℂ) ^ (-s) := by
    rw [Finset.sum_image fun ψ _ ψ' _ heq ↦ hinj heq]
    refine Finset.sum_congr rfl fun ψ _ ↦ tsum_congr fun m ↦ ?_
    rw [changeLevel_prime_pow_apply hn ψ m]
  have hsum_P :
      (∑ χ ∈ Pset, ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) =
        (∑ χ : DirichletCharacter ℂ (p ^ (n + 1)), ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) -
          ∑ ψ : DirichletCharacter ℂ (p ^ n), ∑' m : ℕ, c m * ψ m * (m : ℂ) ^ (-s) := by
    have hsplit := Finset.sum_union hdisj
      (f := fun χ : DirichletCharacter ℂ (p ^ (n + 1)) ↦ ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s))
    rw [hunion, hsum_I] at hsplit
    linear_combination -hsplit
  dsimp only [rohrlichPrimitiveCyclotomicAverage, cyclotomicCharacterAverage]
  change (Pset.card : ℂ)⁻¹ * (∑ χ ∈ Pset, ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s)) = _
  rw [hcard_P, hsum_P, htot_succ]
  have hp_sub_ne : (p : ℂ) - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have htot_ne : (Nat.totient (p ^ n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp_pos0).ne'
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one, Nat.cast_mul]
  field_simp

/-- The average over **primitive** Dirichlet characters modulo $p^n$ converges to $1$ as
$n \to \infty$ (`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem rohrlichPrimitiveCyclotomicAverage_tendsto_one {p : ℕ} (hp : p.Prime)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    Tendsto (fun n : ℕ ↦ rohrlichPrimitiveCyclotomicAverage p n c s) atTop (𝓝 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have ht0 := cyclotomicCharacterAverage_tendsto_one hp.two_le c hc0 hc1 s hsum
  have ht1 : Tendsto (fun n : ℕ ↦ cyclotomicCharacterAverage p (n + 1) c s) atTop (𝓝 1) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr ht0
  have hcomb :
      Tendsto
        (fun n : ℕ ↦
          ((p : ℂ) / ((p : ℂ) - 1)) * cyclotomicCharacterAverage p (n + 1) c s -
            ((1 : ℂ) / ((p : ℂ) - 1)) * cyclotomicCharacterAverage p n c s)
        atTop
        (𝓝 (((p : ℂ) / ((p : ℂ) - 1)) * 1 - ((1 : ℂ) / ((p : ℂ) - 1)) * 1)) :=
    (ht1.const_mul _).sub (ht0.const_mul _)
  have hp_sub_ne : (p : ℂ) - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hval : ((p : ℂ) / ((p : ℂ) - 1)) * 1 - ((1 : ℂ) / ((p : ℂ) - 1)) * 1 = 1 := by
    field_simp
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (rohrlichPrimitiveCyclotomicAverage_eq_linear_comb hp hn c s).symm

/-- Unconditional existence of a **primitive** Dirichlet character modulo $p^n$ at which the
twisted Dirichlet series is nonzero, for all sufficiently large $n$
(`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem exists_nonvanishing_primitiveCyclotomicTwist_at_depth {p : ℕ} (hp : p.Prime)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1) (s : ℂ)
    (hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ χ : DirichletCharacter ℂ (p ^ n),
      χ.IsPrimitive ∧ ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s) ≠ 0 := by
  classical
  have htend := rohrlichPrimitiveCyclotomicAverage_tendsto_one hp c hc0 hc1 s hsum
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ne one_ne_zero)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsum_ne :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ n) ↦ χ.IsPrimitive),
        ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s) ≠ 0 :=
    right_ne_zero_of_mul (hN₀ n hn)
  obtain ⟨χ, hχ_mem, hχ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [Finset.mem_filter] at hχ_mem
  exact ⟨χ, hχ_mem.2, hχ_ne⟩

/-- Unconditional primitive cyclotomic nonvanishing for any normalized full Hecke eigenform $f$ on
$\mathrm{Re}(s) > (k + 1) / 2$ (`cor:rohrlich-exists-nonvanishing-twist`). -/
theorem rohrlichCyclotomic_exists_eigenform_primitiveTwist_ne_zero {N p : ℕ} [NeZero N]
    (hp : p.Prime) {k : ℤ} (f : Eigenform N k) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ χ : DirichletCharacter ℂ (p ^ n),
      χ.IsPrimitive ∧
        LSeries (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m * χ m) s ≠ 0 := by
  have hc0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  obtain ⟨N₀, hN₀⟩ := exists_nonvanishing_primitiveCyclotomicTwist_at_depth hp
    (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m) hc0 h₁ s (summable_eigenform_terms f hs)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨χ, hprim, hne⟩ := hN₀ n hn
  rw [rohrlichCyclotomic_tsum_eq_LSeries _ hc0 χ s] at hne
  exact ⟨χ, hprim, hne⟩

/-! ### 3. $p$-Adic Weierstrass Preparation Finiteness & Kato's Nontriviality Criterion -/

/-- For $x \in \mathfrak{m}$, the linear polynomial $X - x \in \mathcal{O}[X]$ is distinguished at
$\mathfrak{m}$ (`def:rohrlich-maximal-eval`). -/
theorem rohrlichCyclotomic_isDistinguishedAt_X_sub_C {O : Type*} [CommRing O] [IsLocalRing O]
    {x : O} (hx : x ∈ maximalIdeal O) :
    (Polynomial.X - Polynomial.C x : O[X]).IsDistinguishedAt (maximalIdeal O) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, Polynomial.monic_X_sub_C x⟩
  rw [Polynomial.natDegree_X_sub_C] at hi
  obtain rfl : i = 0 := by omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  exact neg_mem hx

/-- Canonical Weierstrass evaluation $\mathcal{O}$-algebra homomorphism
$\mathrm{ev}_x : \mathcal{O}\llbracket X \rrbracket \to \mathcal{O}$ at $x \in \mathfrak{m}$ of an
$\mathfrak{m}$-adically complete local ring $(\mathcal{O}, \mathfrak{m})$, constructed via
Weierstrass division by $X - x$ (`def:rohrlich-maximal-eval`). -/
@[expose] noncomputable def rohrlichMaximalEval {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (x : O) (hx : x ∈ maximalIdeal O) :
    O⟦X⟧ →ₐ[O] O :=
  let g : O[X] := Polynomial.X - Polynomial.C x
  let hg : g.IsDistinguishedAt (maximalIdeal O) :=
    rohrlichCyclotomic_isDistinguishedAt_X_sub_C hx
  have hker : ∀ a ∈ Ideal.span {g}, Polynomial.aeval x a = 0 := by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [g]
  (Ideal.Quotient.liftₐ (Ideal.span {g}) (Polynomial.aeval x) hker).comp
    (hg.algEquivQuotient.symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ O (Ideal.span {(g : O⟦X⟧)})))

/-- `rohrlichMaximalEval` fixes constant power series `C a` (`def:rohrlich-maximal-eval`). -/
@[simp]
theorem rohrlichMaximalEval_C {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (x : O) (hx : x ∈ maximalIdeal O) (a : O) :
    rohrlichMaximalEval x hx (PowerSeries.C a) = a := by
  rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]
  rfl

/-- `rohrlichMaximalEval` sends the indeterminate `X` to `x` (`def:rohrlich-maximal-eval`). -/
@[simp]
theorem rohrlichMaximalEval_X {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (x : O) (hx : x ∈ maximalIdeal O) :
    rohrlichMaximalEval x hx PowerSeries.X = x := by
  have hdiff : rohrlichMaximalEval x hx
      ((Polynomial.X - Polynomial.C x : O[X]) : O⟦X⟧) = 0 := by
    dsimp only [rohrlichMaximalEval]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, map_zero]
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub, rohrlichMaximalEval_C,
    sub_eq_zero] at hdiff
  exact hdiff

/-- On coerced polynomials, `rohrlichMaximalEval` agrees with `Polynomial.eval x`
(`def:rohrlich-maximal-eval`). -/
@[simp]
theorem rohrlichMaximalEval_coe {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (x : O) (hx : x ∈ maximalIdeal O) (P : O[X]) :
    rohrlichMaximalEval x hx (P : O⟦X⟧) = P.eval x := by
  rw [PowerSeries.algHom_coe_eq_aeval, rohrlichMaximalEval_X, Polynomial.coe_aeval_eq_eval]

/-- Vanishing of `rohrlichMaximalEval x hx F` is equivalent to divisibility by `X - C x` in `O⟦X⟧`
(`def:rohrlich-maximal-eval`). -/
theorem rohrlichMaximalEval_eq_zero_iff_dvd {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (x : O) (hx : x ∈ maximalIdeal O) (F : O⟦X⟧) :
    rohrlichMaximalEval x hx F = 0 ↔ (PowerSeries.X - PowerSeries.C x) ∣ F := by
  constructor
  · intro h0
    let g : O[X] := Polynomial.X - Polynomial.C x
    let hg : g.IsDistinguishedAt (maximalIdeal O) :=
      rohrlichCyclotomic_isDistinguishedAt_X_sub_C hx
    obtain ⟨rbar, hrbar⟩ := hg.algEquivQuotient.surjective
      (Ideal.Quotient.mk (Ideal.span {(g : O⟦X⟧)}) F)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {(g : O⟦X⟧)}) (r : O⟦X⟧) =
        Ideal.Quotient.mk (Ideal.span {(g : O⟦X⟧)}) F := by
      simpa [Polynomial.IsDistinguishedAt.algEquivQuotient] using hrbar
    have hdvd_diff : (g : O⟦X⟧) ∣ F - (r : O⟦X⟧) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_eq, sub_self]
    obtain ⟨Q, hQ⟩ := hdvd_diff
    have heval_r : r.eval x = 0 := by
      have hsub_eval := congrArg (rohrlichMaximalEval x hx) hQ
      rw [map_sub, h0, zero_sub, map_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
        map_sub, rohrlichMaximalEval_X, rohrlichMaximalEval_C, sub_self, zero_mul,
        neg_eq_zero, rohrlichMaximalEval_coe] at hsub_eval
      exact hsub_eval
    obtain ⟨pQ, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr heval_r
    have hF : F = (g : O⟦X⟧) * (Q + (pQ : O⟦X⟧)) := by
      rw [Polynomial.coe_mul] at hQ
      linear_combination hQ
    rw [hF]
    exact ⟨Q + (pQ : O⟦X⟧), by simp [g]⟩
  · rintro ⟨Q, rfl⟩
    rw [map_mul, map_sub, rohrlichMaximalEval_X, rohrlichMaximalEval_C, sub_self, zero_mul]

/-- **Weierstrass Preparation via Iwasawa Characteristic Polynomials**: over a complete discrete
valuation ring $(\mathcal{O}, \mathfrak{m})$ with uniformizer $\varpi$, every nonzero power series
$F \in \mathcal{O}\llbracket X \rrbracket$ factors uniquely as
$F = \varpi^{\mu} \cdot u \cdot P(X)$, where $P$ is `TauCeti.Iwasawa.charPoly` and the power-series
$\mu$- and $\lambda$-invariants match those of $\mathcal{O}\llbracket X \rrbracket / (F)$
(`prop:rohrlich-weierstrass-charpoly`). -/
theorem rohrlichCyclotomic_weierstrass_charPoly_factorization {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {F : O⟦X⟧} (hF : F ≠ 0) :
    ∃ u : O⟦X⟧ˣ,
      F.muInvariant = TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) ∧
        F.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) ∧
        F = PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F})) * u *
          (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F}) : O⟦X⟧) := by
  obtain ⟨m, P, u, hm, hdeg, hP_dist, hF_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hF
  have htor : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {F}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self F)
      (mem_nonZeroDivisors_of_ne_zero hF)
  have hchar := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ htor
  rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF] at hchar
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hchar
  set μM := TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F})
  set PM := TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F})
  have hF_eq2 : F = PowerSeries.C (ϖ ^ μM) * (v⁻¹ : O⟦X⟧ˣ) * (PM : O⟦X⟧) := by
    have hv' : F * (v : O⟦X⟧) = PowerSeries.C (ϖ ^ μM) * (PM : O⟦X⟧) := hv
    calc F = F * (v : O⟦X⟧) * (v⁻¹ : O⟦X⟧ˣ) := by simp
      _ = PowerSeries.C (ϖ ^ μM) * (PM : O⟦X⟧) * (v⁻¹ : O⟦X⟧ˣ) := by rw [hv']
      _ = PowerSeries.C (ϖ ^ μM) * (v⁻¹ : O⟦X⟧ˣ) * (PM : O⟦X⟧) := by ring
  have hinj := (PowerSeries.C_pow_mul_unit_mul_inj hϖ hP_dist
    TauCeti.Iwasawa.isDistinguishedAt_charPoly).mp (hF_eq.symm.trans hF_eq2)
  rcases hinj with ⟨rfl, rfl, rfl⟩
  refine ⟨v⁻¹, hm, ?_, hF_eq2⟩
  rw [← hdeg, TauCeti.Iwasawa.lambdaInvariant_def]

/-- For any nonzero $F \in \mathcal{O}\llbracket X \rrbracket$ and any $\mathcal{O}$-algebra
specialization $\varphi : \mathcal{O}\llbracket X \rrbracket \to S$ into an
$\mathcal{O}$-torsion-free integral domain $S$, $\varphi(F) = 0$ if and only if $\varphi(X)$ is a
root of `TauCeti.Iwasawa.charPoly` (`prop:rohrlich-weierstrass-charpoly`). -/
theorem rohrlichCyclotomic_algHom_eq_zero_iff_aeval_charPoly {O S : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing S] [IsDomain S] [Algebra O S] [NoZeroSMulDivisors O S]
    {F : O⟦X⟧} (hF : F ≠ 0) (φ : O⟦X⟧ →ₐ[O] S) :
    φ F = 0 ↔ Polynomial.aeval (φ PowerSeries.X)
      (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F})) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨u, -, -, hF_eq⟩ := rohrlichCyclotomic_weierstrass_charPoly_factorization hϖ hF
  set μM := TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F})
  set PM := TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F})
  have hϖ_ne : φ (PowerSeries.C (ϖ ^ μM)) ≠ 0 := by
    rw [← PowerSeries.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact smul_ne_zero (pow_ne_zero μM hϖ.ne_zero) one_ne_zero
  have hu_ne : φ (u : O⟦X⟧) ≠ 0 := (u.isUnit.map φ.toRingHom).ne_zero
  conv_lhs => rw [hF_eq, map_mul, map_mul, PowerSeries.algHom_coe_eq_aeval]
  rw [mul_eq_zero, mul_eq_zero, or_iff_right (not_or.mpr ⟨hϖ_ne, hu_ne⟩)]

/-- Specialization of `rohrlichCyclotomic_algHom_eq_zero_iff_aeval_charPoly` to points
$x \in \mathfrak{m}$ (`prop:rohrlich-weierstrass-charpoly`). -/
theorem rohrlichMaximalEval_eq_zero_iff_eval_charPoly {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {F : O⟦X⟧} (hF : F ≠ 0) {x : O} (hx : x ∈ maximalIdeal O) :
    rohrlichMaximalEval x hx F = 0 ↔
      (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F})).eval x = 0 := by
  rw [rohrlichCyclotomic_algHom_eq_zero_iff_aeval_charPoly hF (rohrlichMaximalEval x hx),
    rohrlichMaximalEval_X, Polynomial.coe_aeval_eq_eval]

/-- **Weierstrass Zero-Count Bound Across Domain Extensions**: for any nonzero series
$F \in \mathcal{O}\llbracket X \rrbracket$ over a complete DVR $\mathcal{O}$ and any
$\mathcal{O}$-torsion-free integral domain $S$, the set of specialization points $z = \varphi(X)
\in S$ where $\varphi(F) = 0$ is finite of cardinality at most `TauCeti.Iwasawa.lambdaInvariant`
(`thm:rohrlich-iwasawa-finite-zeros`). -/
theorem rohrlichCyclotomic_algHom_zeros_finite_le_lambda {O S : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing S] [IsDomain S] [Algebra O S] [NoZeroSMulDivisors O S]
    {F : O⟦X⟧} (hF : F ≠ 0) :
    Set.Finite {z : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = z ∧ φ F = 0} ∧
      Set.ncard {z : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = z ∧ φ F = 0} ≤
        TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) := by
  classical
  set PM := TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {F})
  set Q : S[X] := PM.map (algebraMap O S)
  have hPM_monic : PM.Monic := TauCeti.Iwasawa.monic_charPoly
  have hQ_ne : Q ≠ 0 := (hPM_monic.map (algebraMap O S)).ne_zero
  have hsub : {z : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = z ∧ φ F = 0} ⊆
      (Q.roots.toFinset : Set S) := by
    rintro z ⟨φ, rfl, hφ0⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    rw [rohrlichCyclotomic_algHom_eq_zero_iff_aeval_charPoly hF φ] at hφ0
    simpa only [Q, Polynomial.aeval_def, Polynomial.eval_map] using hφ0
  have hfin : Set.Finite {z : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = z ∧ φ F = 0} :=
    (Finset.finite_toSet Q.roots.toFinset).subset hsub
  refine ⟨hfin, ?_⟩
  calc Set.ncard {z : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = z ∧ φ F = 0}
      ≤ Set.ncard (Q.roots.toFinset : Set S) := Set.ncard_le_ncard hsub
    _ = Q.roots.toFinset.card := Set.ncard_coe_finset Q.roots.toFinset
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = PM.natDegree := hPM_monic.natDegree_map (algebraMap O S)
    _ = TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) :=
      TauCeti.Iwasawa.lambdaInvariant_def.symm

/-- **$p$-Adic Weierstrass Preparation Zero Finiteness on $\mathfrak{m}$** (Kato 2004, §14.2): over
any complete DVR $(\mathcal{O}, \mathfrak{m})$, a nonzero power series
$F \in \mathcal{O}\llbracket X \rrbracket$ vanishes at only finitely many points
$x \in \mathfrak{m}$, with exact count at most `F.lambdaInvariant` (equivalently
`TauCeti.Iwasawa.lambdaInvariant`) (`thm:rohrlich-iwasawa-finite-zeros`). -/
theorem iwasawaPowerSeries_finite_zeros {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {F : O⟦X⟧} (hF : F ≠ 0) :
    Set.Finite {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx F = 0} ∧
      Set.ncard {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx F = 0} ≤
        F.lambdaInvariant ∧
      Set.ncard {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx F = 0} ≤
        TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨-, -, hlam, -⟩ := rohrlichCyclotomic_weierstrass_charPoly_factorization hϖ hF
  obtain ⟨hfin_all, hle_all⟩ := rohrlichCyclotomic_algHom_zeros_finite_le_lambda (S := O) hF
  have hsub : {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx F = 0} ⊆
      {x : O | ∃ φ : O⟦X⟧ →ₐ[O] O, φ PowerSeries.X = x ∧ φ F = 0} := by
    rintro x ⟨hx, hx0⟩
    exact ⟨rohrlichMaximalEval x hx, rohrlichMaximalEval_X x hx, hx0⟩
  have hle : Set.ncard {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx F = 0} ≤
      TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) :=
    (Set.ncard_le_ncard hsub hfin_all).trans hle_all
  exact ⟨hfin_all.subset hsub, hlam ▸ hle, hle⟩

/-- **Kato's Nontriviality Criterion** (Kato 2004, §14.2--14.5): if an Iwasawa power series or
Coleman-projected zeta element `Lp : O⟦X⟧` satisfies `ι (φ₀ Lp) = c * Lval` under even a single
specialization $\varphi_0$ with $c \neq 0$ and `Lval ≠ 0`, then `Lp ≠ 0` and `Lp` vanishes at only
finitely many (at most $\lambda$) cyclotomic points $\zeta_{p^n} - 1 \in S$
(`thm:rohrlich-kato-nontriviality-criterion`). -/
theorem iwasawaZetaElement_ne_zero_of_twist_ne_zero {O S : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing S] [IsDomain S] [Algebra O S] [NoZeroSMulDivisors O S]
    (Lp : O⟦X⟧) (φ₀ : O⟦X⟧ →ₐ[O] S) (ι : S →+* ℂ) {c Lval : ℂ}
    (hinterp : ι (φ₀ Lp) = c * Lval) (hc : c ≠ 0) (hL : Lval ≠ 0) (p : ℕ) :
    Lp ≠ 0 ∧
      Set.Finite
        {u : S | (∃ n : ℕ, (1 + u) ^ (p ^ n) = 1) ∧
          ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} ∧
      Set.ncard
        {u : S | (∃ n : ℕ, (1 + u) ^ (p ^ n) = 1) ∧
          ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} ≤
        TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {Lp}) := by
  have hLp_ne : Lp ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hinterp
    exact mul_ne_zero hc hL hinterp.symm
  obtain ⟨hfin_all, hle_all⟩ := rohrlichCyclotomic_algHom_zeros_finite_le_lambda (S := S) hLp_ne
  have hsub :
      {u : S | (∃ n : ℕ, (1 + u) ^ (p ^ n) = 1) ∧
        ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} ⊆
      {u : S | ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} :=
    fun _ hu ↦ hu.2
  exact ⟨hLp_ne, hfin_all.subset hsub, (Set.ncard_le_ncard hsub hfin_all).trans hle_all⟩

/-- Direct $\mathfrak{m}$-evaluation form of Kato's nontriviality criterion: if `Lp : O⟦X⟧` is
nonzero at a single point $x_0 \in \mathfrak{m}$, then `Lp ≠ 0`, $\mu(L_p) \neq \infty$, and its
zero count in $\mathfrak{m}$ is at most `Lp.lambdaInvariant`
(`thm:rohrlich-kato-nontriviality-criterion`). -/
theorem rohrlichCyclotomic_zetaElement_ne_zero_of_maximalEval {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (Lp : O⟦X⟧) {x₀ : O} (hx₀ : x₀ ∈ maximalIdeal O)
    (hne : rohrlichMaximalEval x₀ hx₀ Lp ≠ 0) :
    Lp ≠ 0 ∧ Lp.muInvariant ≠ ⊤ ∧
      Set.ncard {x : O | ∃ hx : x ∈ maximalIdeal O, rohrlichMaximalEval x hx Lp = 0} ≤
        Lp.lambdaInvariant := by
  have hLp : Lp ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  exact ⟨hLp, PowerSeries.muInvariant_eq_top_iff.not.mpr hLp,
    (iwasawaPowerSeries_finite_zeros hLp).2.1⟩

/-- **Combined Rohrlich--Kato Nontriviality Theorem**: if `Lp : O⟦X⟧` interpolates twisted
$L$-series of a normalized eigenform $f$ across primitive Dirichlet characters modulo $p^n$ at a
convergent point $\mathrm{Re}(s) > (k + 1) / 2$ with nonzero Euler/period factors, then Rohrlich's
averaging theorem unconditionally forces `Lp ≠ 0` and at most $\lambda$ cyclotomic zeros
(`thm:rohrlich-kato-nontriviality-criterion`). -/
theorem rohrlichCyclotomic_iwasawaSeries_nontrivial_of_eigenform_interpolation
    {O S : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    [CommRing S] [IsDomain S] [Algebra O S] [NoZeroSMulDivisors O S]
    {N p : ℕ} [NeZero N] (hp : p.Prime) {k : ℤ} (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (s : ℂ) (hs : ((k : ℝ) + 1) / 2 < s.re)
    (Lp : O⟦X⟧) (ι : S →+* ℂ) (N_int : ℕ)
    (hinterp : ∀ n ≥ N_int, ∀ χ : DirichletCharacter ℂ (p ^ n), χ.IsPrimitive →
      ∃ (φ : O⟦X⟧ →ₐ[O] S) (c : ℂ), c ≠ 0 ∧
        ι (φ Lp) = c * LSeries (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m * χ m) s) :
    Lp ≠ 0 ∧
      Set.Finite
        {u : S | (∃ n : ℕ, (1 + u) ^ (p ^ n) = 1) ∧
          ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} ∧
      Set.ncard
        {u : S | (∃ n : ℕ, (1 + u) ^ (p ^ n) = 1) ∧
          ∃ φ : O⟦X⟧ →ₐ[O] S, φ PowerSeries.X = u ∧ φ Lp = 0} ≤
        TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {Lp}) := by
  obtain ⟨N₀, hN₀⟩ := rohrlichCyclotomic_exists_eigenform_primitiveTwist_ne_zero hp f h₁ s hs
  obtain ⟨χ, hprim, hL_ne⟩ := hN₀ (max N_int N₀) (le_max_right N_int N₀)
  obtain ⟨φ₀, c, hc_ne, heq⟩ := hinterp (max N_int N₀) (le_max_left N_int N₀) χ hprim
  exact iwasawaZetaElement_ne_zero_of_twist_ne_zero Lp φ₀ ι heq hc_ne hL_ne p

/-! ### 4. Concrete Unconditional Witnesses and Sharpness Counterexamples -/

/-- Concrete modular witness on Ramanujan's `TauCeti.discriminantEigenform`: unconditional
nonvanishing at representative left and right outer critical integers $j \in \{1, 5, 7, 11\}$
(`ex:rohrlich-padic-and-discriminant-witnesses`). -/
private theorem rohrlichCyclotomic_discriminant_outer_witness :
    ModularForm.L (by norm_num : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform.toCuspForm (1 : ℂ) ≠ 0 ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform.toCuspForm (5 : ℂ) ≠ 0 ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform.toCuspForm (7 : ℂ) ≠ 0 ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform.toCuspForm (11 : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast discriminant_critical_L_ne_zero 1 (by omega) (by omega) (by omega)
  · exact_mod_cast discriminant_critical_L_ne_zero 5 (by omega) (by omega) (by omega)
  · exact_mod_cast discriminant_critical_L_ne_zero 7 (by omega) (by omega) (by omega)
  · exact_mod_cast discriminant_critical_L_ne_zero 11 (by omega) (by omega) (by omega)

/-- Concrete Rohrlich cyclotomic tower witness on Ramanujan's `TauCeti.discriminantEigenform` at
$s = 7$ (`ex:rohrlich-padic-and-discriminant-witnesses`). -/
private theorem rohrlichCyclotomic_discriminant_primitiveTwist_witness {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun n : ℕ ↦
        cyclotomicCharacterAverage p n
          (rohrlichDeplete p (fun m ↦
            (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff m)) 7)
      atTop (𝓝 1) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ χ : DirichletCharacter ℂ (p ^ n),
      χ.IsPrimitive ∧
        LSeries (fun m ↦
          (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff m * χ m) 7 ≠ 0 := by
  have h1 : (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff 1 = 1 := by
    simpa using ModularForm.discriminant_qExpansion_coeff_one
  have hs : (((12 : ℤ) : ℝ) + 1) / 2 < (7 : ℂ).re := by norm_num
  exact ⟨rohrlichCyclotomic_eigenform_average_tendsto_one hp.two_le
    TauCeti.discriminantEigenform h1 7 hs,
    rohrlichCyclotomic_exists_eigenform_primitiveTwist_ne_zero hp
      TauCeti.discriminantEigenform h1 7 hs⟩

/-- Concrete $p$-adic unit series witness $1 + X \in \mathbb{Z}_p\llbracket X \rrbracket$:
$\mu = 0$, $\lambda = 0$, characteristic polynomial $1$, and zero roots in $p\mathbb{Z}_p$
(`ex:rohrlich-padic-and-discriminant-witnesses`). -/
private theorem rohrlichCyclotomic_padic_unit_series_witness (p : ℕ) [Fact p.Prime] :
    (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ≠ 0 ∧
      (1 + PowerSeries.X : ℤ_[p]⟦X⟧).muInvariant = 0 ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧)}) =
        1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧)}) = 0 ∧
      Set.ncard
        {x : ℤ_[p] | ∃ hx : x ∈ maximalIdeal ℤ_[p],
          rohrlichMaximalEval x hx (1 + PowerSeries.X : ℤ_[p]⟦X⟧) = 0} = 0 := by
  have hunit : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X,
      add_zero]
    exact isUnit_one
  have hne : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ≠ 0 := hunit.ne_zero
  have hsub : Subsingleton (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧)}) := by
    rw [Ideal.span_singleton_eq_top.mpr hunit]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧)}) = 1 :=
    TauCeti.Iwasawa.charPoly_of_subsingleton
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧)}) = 0 :=
    TauCeti.Iwasawa.lambdaInvariant_of_subsingleton
  have hbound := (iwasawaPowerSeries_finite_zeros hne).2.2
  rw [hlam, Nat.le_zero] at hbound
  exact ⟨hne, PowerSeries.muInvariant_eq_zero_of_isUnit hunit, hchar, hlam, hbound⟩

/-- Concrete $p$-adic Eisenstein series witness $X^2 - p \in \mathbb{Z}_p\llbracket X \rrbracket$:
distinguished irreducible characteristic polynomial $X^2 - p$, $\lambda = 2$,
$\mathrm{ev}_0(X^2 - p) = -p \neq 0$, and at most $2$ zeros
(`ex:rohrlich-padic-and-discriminant-witnesses`). -/
private theorem rohrlichCyclotomic_padic_eisenstein_series_witness (p : ℕ) [Fact p.Prime] :
    let P : ℤ_[p][X] := Polynomial.X ^ 2 - Polynomial.C (p : ℤ_[p])
    (P : ℤ_[p]⟦X⟧) ≠ 0 ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) = P ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) = 2 ∧
      rohrlichMaximalEval (0 : ℤ_[p]) (zero_mem (maximalIdeal ℤ_[p])) (P : ℤ_[p]⟦X⟧) =
        -(p : ℤ_[p]) ∧
      Set.ncard
        {x : ℤ_[p] | ∃ hx : x ∈ maximalIdeal ℤ_[p],
          rohrlichMaximalEval x hx (P : ℤ_[p]⟦X⟧) = 0} ≤ 2 := by
  intro P
  have hp_irr_neg : Irreducible (-(p : ℤ_[p])) :=
    (Associated.neg_right (Associated.refl (p : ℤ_[p]))).irreducible PadicInt.irreducible_p
  have hP_rw : P = Polynomial.X ^ 2 + Polynomial.C (0 : ℤ_[p]) * Polynomial.X +
      Polynomial.C (-(p : ℤ_[p])) := by
    simp [P, sub_eq_add_neg]
  have hE : P.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    rw [hP_rw]
    exact TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible
      (zero_mem (maximalIdeal ℤ_[p])) hp_irr_neg (by omega)
  have hdeg : P.natDegree = 2 := by
    rw [hP_rw]
    exact Polynomial.natDegree_X_pow_add_C_mul_X_add_C 0 (-(p : ℤ_[p])) le_rfl
  have hmon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [P]
  have hdist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hirr : Irreducible P := by
    refine hE.irreducible (maximalIdeal.isMaximal _).isPrime hmon.isPrimitive ?_
    rw [hdeg]
    norm_num
  have hne : (P : ℤ_[p]⟦X⟧) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hmon.ne_zero
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) = P := by
    have h := TauCeti.Iwasawa.charPoly_quotient_span_pow hdist hirr 1
    rwa [pow_one] at h
  have hlam :
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) = 2 := by
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rw [pow_one, one_mul, hdeg] at h
    exact h
  have heval0 :
      rohrlichMaximalEval (0 : ℤ_[p]) (zero_mem (maximalIdeal ℤ_[p])) (P : ℤ_[p]⟦X⟧) =
        -(p : ℤ_[p]) := by
    rw [rohrlichMaximalEval_coe]
    simp [P]
  have hbound := (iwasawaPowerSeries_finite_zeros hne).2.2
  rw [hlam] at hbound
  exact ⟨hne, hchar, hlam, heval0, hbound⟩

/-- Concrete $p$-adic linear series witness $X - p \in \mathbb{Z}_p\llbracket X \rrbracket$
attaining the Weierstrass root bound with exact equality: $\lambda = 1$ and zero set $\{p\} \subset
p\mathbb{Z}_p$ of exact cardinality $1$ (`ex:rohrlich-padic-and-discriminant-witnesses`). -/
theorem rohrlichCyclotomic_padic_linear_series_exact_bound (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C (p : ℤ_[p])
    F ≠ 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}) = 1 ∧
      Set.ncard {x : ℤ_[p] | ∃ hx : x ∈ maximalIdeal ℤ_[p], rohrlichMaximalEval x hx F = 0} =
        1 := by
  intro F
  let P : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
  have hFP : F = (P : ℤ_[p]⟦X⟧) := by
    simp only [F, P, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have hp_mem : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hdist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    rohrlichCyclotomic_isDistinguishedAt_X_sub_C hp_mem
  have hirr : Irreducible P := Polynomial.irreducible_X_sub_C (p : ℤ_[p])
  have hne : F ≠ 0 := by
    rw [hFP]
    exact Polynomial.coe_eq_zero_iff.not.mpr (Polynomial.monic_X_sub_C _).ne_zero
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}) = 1 := by
    rw [hFP]
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rw [pow_one, one_mul, Polynomial.natDegree_X_sub_C] at h
    exact h
  have hset_eq :
      {x : ℤ_[p] | ∃ hx : x ∈ maximalIdeal ℤ_[p], rohrlichMaximalEval x hx F = 0} =
        {(p : ℤ_[p])} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hx0⟩
      rw [hFP, rohrlichMaximalEval_coe, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hx0
      exact hx0
    · rintro rfl
      refine ⟨hp_mem, ?_⟩
      rw [hFP, rohrlichMaximalEval_coe, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self]
  rw [hset_eq, Set.ncard_singleton]
  exact ⟨hne, hlam, rfl⟩

/-- **Sharpness Witness 1a (Necessity of $p$-Coprime Support in Rohrlich Averaging)**: for
$c_m = \delta_{m, p}$, every character twist modulo $p^n$ ($n \ge 1$) and its cyclotomic average
vanish identically (`prop:rohrlich-sharpness-witnesses`). -/
theorem rohrlichCyclotomic_sharpness_p_supported_average_zero {p : ℕ} (hp : p.Prime)
    (s : ℂ) :
    let c : ℕ → ℂ := fun m ↦ if m = p then 1 else 0
    c p = 1 ∧
      Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖) ∧
      (∀ n ≥ 1, ∀ χ : DirichletCharacter ℂ (p ^ n),
        ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s) = 0) ∧
      ∀ n ≥ 1, cyclotomicCharacterAverage p n c s = 0 := by
  intro c
  have hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖) :=
    summable_of_ne_finset_zero (s := {p}) fun m hm ↦ by
      rw [Finset.mem_singleton] at hm
      simp [c, hm]
  have htwist : ∀ n ≥ 1, ∀ χ : DirichletCharacter ℂ (p ^ n),
      ∑' m : ℕ, c m * χ m * (m : ℂ) ^ (-s) = 0 := by
    intro n hn χ
    have hcongr : (fun m : ℕ ↦ c m * χ m * (m : ℂ) ^ (-s)) = fun _ ↦ (0 : ℂ) := by
      funext m
      by_cases hmp : m = p
      · rw [hmp]
        have hnu : ¬ IsUnit (p : ZMod (p ^ n)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact fun hcop ↦
            hp.not_isUnit (Nat.isUnit_iff.mpr (hcop.eq_one_of_dvd (dvd_pow_self p (by omega))))
        rw [MulChar.map_nonunit χ hnu, mul_zero, zero_mul]
      · simp [c, hmp]
    rw [hcongr, tsum_zero]
  refine ⟨by simp [c], hsum, htwist, fun n hn ↦ ?_⟩
  rw [cyclotomicCharacterAverage, Finset.sum_eq_zero (fun χ _ ↦ htwist n hn χ), mul_zero]

/-- **Sharpness Witness 1b (Necessity of $c_1 \neq 0$ Even for $p$-Depleted Series)**: the
nonzero $p$-depleted sequence $c_m = \delta_{m, p + 1}$ has $c_1 = 0$, vanishes in average for all
$n \ge 2$, and converges in average to $0 \neq 1$ (`prop:rohrlich-sharpness-witnesses`). -/
theorem rohrlichCyclotomic_sharpness_c_one_zero_tendsto_zero {p : ℕ} (hp : p.Prime)
    (s : ℂ) :
    let c : ℕ → ℂ := fun m ↦ if m = p + 1 then 1 else 0
    (∀ m : ℕ, p ∣ m → c m = 0) ∧
      c (p + 1) = 1 ∧
      (∀ n ≥ 2, cyclotomicCharacterAverage p n c s = 0) ∧
      Tendsto (fun n : ℕ ↦ cyclotomicCharacterAverage p n c s) atTop (𝓝 0) := by
  intro c
  have hdep : ∀ m : ℕ, p ∣ m → c m = 0 := by
    intro m hdvd
    have hne : m ≠ p + 1 := by
      rintro rfl
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdvd)
    simp [c, hne]
  have hc0 : c 0 = 0 := hdep 0 (dvd_zero p)
  have hc1 : c 1 = 0 := by
    simp [c, hp.ne_zero]
  have hsum : Summable (fun m : ℕ ↦ ‖c m * (m : ℂ) ^ (-s)‖) :=
    summable_of_ne_finset_zero (s := {p + 1}) fun m hm ↦ by
      rw [Finset.mem_singleton] at hm
      simp [c, hm]
  have hvan : ∀ n ≥ 2, cyclotomicCharacterAverage p n c s = 0 := by
    intro n hn
    rw [cyclotomicCharacterAverage_eq_congruent_tsum hp.two_le n c s hsum]
    have hcongr : (fun m : ℕ ↦
        if (m : ZMod (p ^ n)) = 1 then c m * (m : ℂ) ^ (-s) else 0) = fun _ ↦ (0 : ℂ) := by
      funext m
      by_cases hm : m = p + 1
      · subst hm
        have hlt : p + 1 < p ^ n := by
          have hp2 := hp.two_le
          have hsq : p * p ≤ p ^ n := sq p ▸ Nat.pow_le_pow_right hp.pos hn
          nlinarith
        have h1lt : 1 < p ^ n := by
          have hp2 := hp.two_le
          omega
        let _ : Fact (1 < p ^ n) := ⟨h1lt⟩
        have hne_mod : ((p + 1 : ℕ) : ZMod (p ^ n)) ≠ 1 := by
          intro hcongr_mod
          have hval := congrArg ZMod.val hcongr_mod
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
          have hp_pos := hp.pos
          omega
        rw [ite_eq_right hne_mod]
      · simp [c, hm]
    rw [hcongr, tsum_zero]
  have htend := rohrlichCyclotomic_average_tendsto_coeff_one hp.two_le c hc0 s hsum
  rw [hc1] at htend
  exact ⟨hdep, by simp [c], hvan, htend⟩

/-- **Sharpness Witness 2a (Necessity of $F \neq 0$ in Weierstrass Zero Finiteness)**: the
zero series $0 \in \mathbb{Z}_p\llbracket X \rrbracket$ vanishes on the infinite family
$k \mapsto p^{k+1} \in p\mathbb{Z}_p$ (`prop:rohrlich-sharpness-witnesses`). -/
theorem rohrlichCyclotomic_sharpness_zero_series_infinite_zeros (p : ℕ) [Fact p.Prime] :
    Set.Infinite
      {x : ℤ_[p] | ∃ hx : x ∈ maximalIdeal ℤ_[p],
        rohrlichMaximalEval x hx (0 : ℤ_[p]⟦X⟧) = 0} := by
  have hp_mem : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (p : ℤ_[p]) ^ (k + 1)) ?_ (fun k ↦ ?_)
  · intro a b hab
    have hval := congrArg (IsDiscreteValuationRing.addVal ℤ_[p]) hab
    rw [(PadicInt.irreducible_p (p := p)).addVal_pow,
      (PadicInt.irreducible_p (p := p)).addVal_pow] at hval
    have hinj : a + 1 = b + 1 := by exact_mod_cast hval
    omega
  · refine ⟨?_, map_zero _⟩
    rw [pow_succ']
    exact Ideal.mul_mem_right _ _ hp_mem

/-- **Sharpness Witness 2b (Vertical $\mu > 0$ Factor vs. Characteristic-$p$ Reduction)**:
$F = p(1 + X) \in \mathbb{Z}_p\llbracket X \rrbracket$ has $\mu(F) = 1$, $\lambda(F) = 0$, and zero
roots in $p\mathbb{Z}_p$, whereas its modulo-$p$ reduction in
$(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$ vanishes identically
(`prop:rohrlich-sharpness-witnesses`). -/
theorem rohrlichCyclotomic_sharpness_positive_mu_mod_p (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) * (1 + PowerSeries.X)
    F ≠ 0 ∧
      F.muInvariant = 1 ∧
      F.lambdaInvariant = 0 ∧
      (∀ (x : ℤ_[p]) (hx : x ∈ maximalIdeal ℤ_[p]), rohrlichMaximalEval x hx F ≠ 0) ∧
      PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) F = 0 := by
  intro F
  have hunit : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X,
      add_zero]
    exact isUnit_one
  have hp_ne : (p : ℤ_[p]) ≠ 0 := (PadicInt.irreducible_p (p := p)).ne_zero
  have hCp_ne : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hp_ne
  have hne : F ≠ 0 := mul_ne_zero hCp_ne hunit.ne_zero
  have hmu : F.muInvariant = 1 := by
    dsimp only [F]
    rw [PowerSeries.muInvariant_C_mul, PowerSeries.muInvariant_eq_zero_of_isUnit hunit, add_zero]
    simpa using (PadicInt.irreducible_p (p := p)).addVal_pow 1
  have hlam : F.lambdaInvariant = 0 := by
    dsimp only [F]
    rw [PowerSeries.lambdaInvariant_C_mul hp_ne,
      PowerSeries.lambdaInvariant_eq_zero_of_isUnit hunit]
  have hno_root : ∀ (x : ℤ_[p]) (hx : x ∈ maximalIdeal ℤ_[p]), rohrlichMaximalEval x hx F ≠ 0 := by
    intro x hx
    dsimp only [F]
    rw [map_mul, rohrlichMaximalEval_C]
    exact mul_ne_zero hp_ne (hunit.map (rohrlichMaximalEval x hx).toRingHom).ne_zero
  have hmodp : PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) F = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_map_toZMod]
    exact Ideal.mem_span_singleton.mpr ⟨1 + PowerSeries.X, rfl⟩
  exact ⟨hne, hmu, hlam, hno_root, hmodp⟩

end PaperLib.NumberTheory.Iwasawa.KatoSelmer

end
