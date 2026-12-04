/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz
public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz.PeriodDivision
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P2.EulerDivision
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P2.ModulatedMellin
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.PeriodicBasis
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P2.TriangularBiorth
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
# Periodic Schauder Bases in the Presence of Multiplicity (Section 4.6.1, Part 2)

This canonical module assembles the complete formalization of the second part of Section 4.6.1
(*Bases in the presence of multiplicity*):

1. **Analytic Schwartz space $\mathcal{AS}(\mathbb{C})$ and Euler-product division**
   (`AnalyticSchwartz`, `EulerDivision`):
   - `AnalyticSchwartz.eulerProdCLM` for $L_{G,S,\phi}(s) = \prod_{k=1}^N (1 - c_k b_k^s)\phi(s)$,
     uniform strip bounds for all derivatives, and exact removable-singularity division
     `AnalyticSchwartz.divSubPow` with quantitative strip seminorm bounds;
   - exact characterization of the closed range `PaperLib.AnalyticSchwartz.eulerProdRange` via
     vanishing of jet functionals `derivEvalCLM z m` for $0 \le m < N(z)$
     (`mem_range_eulerProdCLM_iff`, `isClosed_range_eulerProdCLM`, `eulerProdCLM_injective`).
2. **Biorthogonal system, Schauder bases, Conditions (1)–(2), and relative containment**
   (`TriangularBiorth`, `PeriodicBasis`):
   - triangular back-substitution constructing `biorthLift` and `biorthQuot` biorthogonal to
     `quotDerivEvalCLM` (`derivEvalCLM_biorthLift`, `quotDerivEvalCLM_biorthQuot`);
   - **absolute Schauder basis** of `AnalyticSchwartz ⧸ eulerProdRange c b` and **unconditional
     Schauder basis** of `StrongDual ℂ (AnalyticSchwartz ⧸ eulerProdRange c b)` for every
     enumeration `e : ℕ ≃ SpectralIndex c b` (`hasSum_quotDerivEval_smul_biorthQuot`,
     `hasSum_equiv_quotDerivEval_smul_biorthQuot`,
     `hasSum_strongDual_biorthQuot_smul_quotDerivEval`,
     `hasSum_equiv_strongDual_biorthQuot_smul_quotDerivEval`);
   - **Condition (1)** (`exists_polynomial_seminorm_biorthQuot_le`): uniform polynomial growth in
     $|n_{\xi,k}|$ for every continuous seminorm on the quotient;
   - **Condition (2)** (`isKotheSeq_derivEval_slice`, `derivEvalSliceKothe`): every fixed-$(k,m)$
     coordinate slice lies in
     `KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1` ($s(\mathbb{Z})$);
   - **relative inclusion** `F_{S/γ₁}(χ|G₁) ⊂ P_{γ₁} S_E(G)(χ|G₁)` directly, not merely modulo
     `P_S` (`biorthLift_mem_range_eulerFactorCLM`).
3. **Modulated LCA groups, Mellin intertwining, and L'Hospital adjoint pullback**
   (`ModulatedMellin`, plus `ModulatedLCA.ideleClassGroup` and `ModulatedLCA.expSchwartzFun`):
   - canonical modulated LCA group realization `ModulatedLCA.rpos` on `ℝ≥0ˣ` and
     `ModulatedLCA.ideleClassGroup` on the idele class group `IdeleClassGroup (𝓞 K) K` of any
     number field `K` (using `TauCeti`);
   - exact Mellin inversion and intertwining with translation, Euler factors $P_\gamma$, and
     polynomial moments $(\log |g|_G)^m$ (`integral_mellinInvLine_mul_exp`,
     `mellinInvLine_eulerFactorCLM`, `integral_mellinInvLine_mul_pow_mul_exp`);
   - exact **L'Hospital and off-zero adjoint pullback formulas** on
     `P_{γ₁} S_E(G)(χ|G₁)` for $a_{\chi,m}$ under $P_{\gamma_1}^{-1} \circ \Phi_{\chi,\gamma_1}$
     (`adjointPullback_of_common_zero`, `adjointPullback_of_not_zero`,
     `modulated_adjointPullback_of_common_zero`, `modulated_adjointPullback_of_not_zero`).
4. **Concrete intended-domain Diophantine and multiplicity witnesses**:
   - single period `N = 1` (`isDiophantineSeparated_single`, $\kappa = 0$);
   - commensurable two-period system with genuine multiplicity $M = 2$ at $z = 0$ and $M = 1$ at
     $z = \pi i$ (`isDiophantineSeparated_commensurable_two`, $\kappa = 0$);
   - non-commensurable quadratic-irrational two-period system $b = (e, e^{\sqrt 2})$
     (`isDiophantineSeparated_sqrt_two`, $\kappa = 1$ via $|m^2 - 2n^2| \ge 1$).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped BigOperators NNReal

/-! ### Canonical Modulated LCA Structure on the Idele Class Group `C_K` -/

namespace ModulatedLCA

/-- **Canonical modulated LCA group structure on the idele class group `C_K`** of any number field
`K`, determined by any infinite place `w : InfinitePlace K`, built directly from `TauCeti`'s
`ideleClassNorm`, `ideleClassNormSection`, and `IdeleClassGroup.compactSpace_normOne`. -/
def ideleClassGroup (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    ModulatedLCA (IdeleClassGroup (𝓞 K) K) where
  norm := ContinuousMonoidHom.mk (ideleClassNorm (K := K)) (continuous_ideleClassNorm (K := K))
  sect := ideleClassNormSection K w
  norm_sect := ideleClassNorm_ideleClassNormSection w
  compact_ker := by
    have hker :
        (ContinuousMonoidHom.mk (ideleClassNorm (K := K))
          (continuous_ideleClassNorm (K := K))).toMonoidHom.ker =
        IdeleClassGroup.normOne K :=
      Subgroup.ext fun x ↦ by
        rw [MonoidHom.mem_ker, IdeleClassGroup.mem_normOne_iff]
    rw [hker]
    exact IdeleClassGroup.compactSpace_normOne K

@[simp, grind =]
theorem ideleClassGroup_norm {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassGroup K w).norm c = ideleClassNorm c := rfl

@[simp, grind =]
theorem ideleClassGroup_sect {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    (t : ℝ≥0ˣ) :
    (ideleClassGroup K w).sect t = ideleClassNormSection K w t := rfl

/-! ### Modulated Group Exponential-Schwartz Realization `S_E(G)(χ|G₁)` and Difference Operators -/

section IsotypicRealization

variable {G : Type*}

/-- The difference operator `(P_γ φ)(g) = φ(g) - φ(γ⁻¹ * g)` on `G → ℂ`. -/
def diffOp [Group G] (γ : G) (φ : G → ℂ) (g : G) : ℂ :=
  φ g - φ (γ⁻¹ * g)

theorem diffOp_def [Group G] (γ : G) (φ : G → ℂ) (g : G) :
    diffOp γ φ g = φ g - φ (γ⁻¹ * g) := rfl

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `χ|G₁`-isotypic exponential Schwartz function `φ_F : G → ℂ` associated to
`F : AnalyticSchwartz` on a modulated LCA group `M : ModulatedLCA G`:
`φ_F(g) = (χ g)⁻¹ * mellinInvLine F (M.logNorm g)` (so `φ_F(g) * χ(g) = mellinInvLine F (log |g|_G)`
depends only on `|g|_G` and integrates along `G₁ × ℝ` to the Mellin transform `F`). -/
def expSchwartzFun (M : ModulatedLCA G) (χ : G →* ℂ) (F : PaperLib.AnalyticSchwartz) (g : G) :
    ℂ :=
  (χ g)⁻¹ * AnalyticSchwartz.mellinInvLine F (M.logNorm g)

theorem expSchwartzFun_def (M : ModulatedLCA G) (χ : G →* ℂ) (F : PaperLib.AnalyticSchwartz)
    (g : G) :
    M.expSchwartzFun χ F g = (χ g)⁻¹ * AnalyticSchwartz.mellinInvLine F (M.logNorm g) := rfl

/-- `χ|G₁`-isotypic transformation law: for every `g₁ ∈ M.normOne` and `g : G`,
`φ_F (g₁ * g) = (χ g₁)⁻¹ * φ_F g`. -/
theorem expSchwartzFun_mul_normOne (M : ModulatedLCA G) (χ : G →* ℂ) (F : PaperLib.AnalyticSchwartz)
    {g₁ : G} (hg₁ : g₁ ∈ M.normOne) (g : G) :
    M.expSchwartzFun χ F (g₁ * g) = (χ g₁)⁻¹ * M.expSchwartzFun χ F g := by
  have hlog : M.logNorm g₁ = 0 := by
    rw [logNorm_def, normReal_def, (M.mem_normOne_iff g₁).mp hg₁, Units.val_one, NNReal.coe_one,
      Real.log_one]
  simp only [expSchwartzFun_def, map_mul, mul_inv, logNorm_mul, hlog, zero_add]
  ring

/-- **Exact intertwining of the difference operator `P_γ` with `eulerFactorCLM`**:
for any character `χ : G →* ℂ`,
`diffOp γ (M.expSchwartzFun χ F) = M.expSchwartzFun χ (eulerFactorCLM (χ γ) (M.normReal γ) F)`. -/
theorem diffOp_expSchwartzFun (M : ModulatedLCA G) (χ : G →* ℂ) (γ : G)
    (F : PaperLib.AnalyticSchwartz) (g : G) :
    diffOp γ (M.expSchwartzFun χ F) g =
      M.expSchwartzFun χ (AnalyticSchwartz.eulerFactorCLM (χ γ) (M.normReal γ) F) g := by
  have hχ_inv : χ γ⁻¹ = (χ γ)⁻¹ := map_inv χ γ
  have hinv_inv : (χ γ⁻¹)⁻¹ = χ γ := by rw [hχ_inv, inv_inv]
  have hlog_eq : M.logNorm (γ⁻¹ * g) = M.logNorm g - Real.log (M.normReal γ) := by
    rw [logNorm_mul, logNorm_inv, logNorm_def, logNorm_def]
    ring
  simp only [diffOp_def, expSchwartzFun_def, AnalyticSchwartz.mellinInvLine_eulerFactorCLM,
    hlog_eq, logNorm_def, map_mul, mul_inv, hinv_inv]
  ring

/-- Positive unit `exp u : ℝ≥0ˣ` for any real `u : ℝ`. -/
def rposExp (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp u, (Real.exp_pos u).le⟩ (by
    intro h
    exact (Real.exp_pos u).ne' (congrArg NNReal.toReal h))

@[simp, grind =]
theorem coe_rposExp (u : ℝ) : ((rposExp u : ℝ≥0) : ℝ) = Real.exp u := rfl

/-- The radial integral functional `D_{χ|·|_G^z, m}` evaluated on `φ = M.expSchwartzFun χ F`
via the radial coordinate `u = log |g|_G` (`g = τ(e^u)`), matching eq. `(4.6.1.14)`:
`∫ u : ℝ, φ(τ(e^u)) * (χ|·|_G^z)(τ(e^u)) * u^m du = derivEvalCLM z m F`. -/
theorem radial_moment_expSchwartzFun (M : ModulatedLCA G) {χ : G →* ℂ}
    (hχ : ∀ g, χ g ≠ 0) (F : PaperLib.AnalyticSchwartz) (z : ℂ) (m : ℕ) :
    ∫ u : ℝ,
      M.expSchwartzFun χ F (M.sect (rposExp u)) *
      M.twistedChar χ z (M.sect (rposExp u)) *
      (u : ℂ) ^ m =
    PaperLib.AnalyticSchwartz.derivEvalCLM z m F := by
  rw [← AnalyticSchwartz.integral_mellinInvLine_mul_pow_mul_exp F m z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hlog_t : M.logNorm (M.sect (rposExp u)) = u := by
    rw [logNorm_def, normReal_def, M.norm_sect (rposExp u), coe_rposExp, Real.log_exp]
  rw [expSchwartzFun_def, twistedChar_def, hlog_t]
  have hne : χ (M.sect (rposExp u)) ≠ 0 := hχ (M.sect (rposExp u))
  calc (χ (M.sect (rposExp u)))⁻¹ * AnalyticSchwartz.mellinInvLine F u *
        (χ (M.sect (rposExp u)) * Complex.exp (z * (u : ℂ))) * (u : ℂ) ^ m
      = ((χ (M.sect (rposExp u)))⁻¹ * χ (M.sect (rposExp u))) *
        (AnalyticSchwartz.mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (z * (u : ℂ))) := by ring
    _ = AnalyticSchwartz.mellinInvLine F u * (u : ℂ) ^ m * Complex.exp (z * (u : ℂ)) := by
        rw [inv_mul_cancel₀ hne, one_mul]

/-- **Section 4.6.1 L'Hospital adjoint pullback on a modulated LCA group (common zero)**:
if `γ₁ ∈ G` satisfies `log |γ₁|_G ≠ 0`, `χ : G →* ℂ` is nowhere vanishing, and
`ξ = χ |·|_G^z ∈ (γ₁^ℤ)_χ^⊥` (i.e. `M.twistedChar χ z γ₁ = 1`), then for every
`F ∈ AnalyticSchwartz`, evaluating `D_{ξ, 0}` on the preimage `φ = M.expSchwartzFun χ F`
equals `-(log |γ₁|_G)⁻¹ * D_{ξ, 1}(P_{γ₁} φ)`. -/
theorem modulated_adjointPullback_of_common_zero (M : ModulatedLCA G) {χ : G →* ℂ}
    (hχ : ∀ g, χ g ≠ 0) {γ₁ : G} (hγ₁ : M.logNorm γ₁ ≠ 0) (F : PaperLib.AnalyticSchwartz) {z : ℂ}
    (hξ : M.twistedChar χ z γ₁ = 1) :
    PaperLib.AnalyticSchwartz.derivEvalCLM z 0 F =
      -((M.logNorm γ₁ : ℂ)⁻¹) *
        PaperLib.AnalyticSchwartz.derivEvalCLM z 1
          (AnalyticSchwartz.eulerFactorCLM (χ γ₁) (M.normReal γ₁) F) := by
  have hz : PaperLib.AnalyticSchwartz.eulerFactor (χ γ₁) (M.normReal γ₁) z = 0 :=
    (M.twistedChar_eq_one_iff_eulerFactor_eq_zero χ γ₁ z).mp hξ
  have hb₁ : Real.log (M.normReal γ₁) ≠ 0 := hγ₁
  have _ := hχ γ₁
  simpa [logNorm_def] using AnalyticSchwartz.adjointPullback_of_common_zero hb₁ F hz

/-- **Section 4.6.1 off-zero adjoint pullback on a modulated LCA group**:
if `ξ = χ |·|_G^z ∉ (γ₁^ℤ)_χ^⊥` (i.e. `M.twistedChar χ z γ₁ ≠ 1`), then for every
`F ∈ AnalyticSchwartz`, the evaluation functional `D_{ξ, 0}` on `φ = M.expSchwartzFun χ F` equals
`(1 - χ(γ₁) |γ₁|_G^z)⁻¹ * D_{ξ, 0}(P_{γ₁} φ)`. -/
theorem modulated_adjointPullback_of_not_zero (M : ModulatedLCA G) (χ : G →* ℂ) (γ₁ : G)
    (F : PaperLib.AnalyticSchwartz) {z : ℂ} (hξ : M.twistedChar χ z γ₁ ≠ 1) :
    PaperLib.AnalyticSchwartz.derivEvalCLM z 0 F =
      (1 - M.twistedChar χ z γ₁)⁻¹ *
        PaperLib.AnalyticSchwartz.derivEvalCLM z 0
          (AnalyticSchwartz.eulerFactorCLM (χ γ₁) (M.normReal γ₁) F) := by
  have hz : PaperLib.AnalyticSchwartz.eulerFactor (χ γ₁) (M.normReal γ₁) z ≠ 0 :=
    mt (M.twistedChar_eq_one_iff_eulerFactor_eq_zero χ γ₁ z).mpr hξ
  have heq : PaperLib.AnalyticSchwartz.eulerFactor (χ γ₁) (M.normReal γ₁) z =
      1 - M.twistedChar χ z γ₁ := by
    rw [PaperLib.AnalyticSchwartz.eulerFactor_def, twistedChar_def, logNorm_def]
  rw [← heq]
  exact AnalyticSchwartz.adjointPullback_of_not_zero F hz

end IsotypicRealization

end ModulatedLCA

/-! ### Concrete Intended-Domain Diophantine and Multiplicity Witnesses -/

namespace AnalyticSchwartz

open PaperLib.AnalyticSchwartz

/-- **Witness 1 (single period `N = 1`, `κ = 0`)**: every single Euler factor with `‖c 0‖ = 1`
and `Real.log (b 0) ≠ 0` is uniformly separated (`IsDiophantineSeparated` with `κ = 0`). -/
theorem isDiophantineSeparated_single (c : Fin 1 → ℂ) (b : Fin 1 → ℝ)
    (hb : Real.log (b 0) ≠ 0) :
    IsDiophantineSeparated c b := by
  refine ⟨2 * Real.pi / |Real.log (b 0)|, 0, by positivity, fun k l m n hne ↦ ?_⟩
  have hk : k = 0 := Fin.eq_zero k
  have hl : l = 0 := Fin.eq_zero l
  subst hk; subst hl
  have hmn : m ≠ n := fun h ↦ hne (congrArg (eulerZero (c 0) (b 0)) h)
  have hge1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
    exact_mod_cast Int.one_le_abs hsub
  rw [pow_zero, div_one, norm_eulerZero_sub_eulerZero]
  have hcast : |(m : ℝ) - (n : ℝ)| = |((m - n : ℤ) : ℝ)| := by push_cast; rfl
  rw [hcast]
  calc 2 * Real.pi / |Real.log (b 0)|
      = 2 * Real.pi / |Real.log (b 0)| * 1 := (mul_one _).symm
    _ ≤ 2 * Real.pi / |Real.log (b 0)| * |((m - n : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left hge1 (by positivity)
    _ = |((m - n : ℤ) : ℝ)| * (2 * Real.pi / |Real.log (b 0)|) := mul_comm _ _
    _ = 2 * Real.pi * |((m - n : ℤ) : ℝ)| / |Real.log (b 0)| := by ring

/-- **Witness 2 (commensurable multi-period with genuine multiplicity `M = 2` and `M = 1`)**:
for `c = ![1, 1]` and `b = ![Real.exp 1, Real.exp 2]`, the two zero lattices are `2π i ℤ` and
`π i ℤ`; they overlap at every `2π i n` (multiplicity `2`) and have simple zeros at `(2n+1) π i`
(multiplicity `1`), and are uniformly separated (`κ = 0`, `C = π`). -/
theorem isDiophantineSeparated_commensurable_two :
    IsDiophantineSeparated (fun _ : Fin 2 ↦ (1 : ℂ)) ![Real.exp 1, Real.exp 2] := by
  refine ⟨Real.pi, 0, Real.pi_pos, fun k l m n hne ↦ ?_⟩
  rw [pow_zero, div_one]
  have harg : Complex.arg (1 : ℂ) = 0 := Complex.arg_one
  have hps : ∀ j : Fin 2, phaseShift 1 (![Real.exp 1, Real.exp 2] j) = 0 := fun j ↦ by
    simp [phaseShift_def, harg]
  have hlog : ∀ j : Fin 2, Real.log (![Real.exp 1, Real.exp 2] j) = if j = 0 then 1 else 2 := by
    intro j; fin_cases j <;> simp
  have hz : ∀ (j : Fin 2) (r : ℤ),
      eulerZero 1 (![Real.exp 1, Real.exp 2] j) r =
        (((if j = 0 then 2 * r else r : ℤ) : ℝ) * Real.pi : ℂ) * Complex.I := by
    intro j r
    apply Complex.ext
    · simp
    · simp only [eulerZero_im, hps, hlog, sub_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      fin_cases j <;> simp <;> ring
  rw [hz k m, hz l n] at hne ⊢
  set a : ℤ := if k = 0 then 2 * m else m
  set d : ℤ := if l = 0 then 2 * n else n
  have had : a ≠ d := by
    intro h; apply hne; rw [h]
  have hge1 : (1 : ℝ) ≤ |((a - d : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr had)
  have hdiff : (((a : ℝ) * Real.pi : ℂ) * Complex.I) - (((d : ℝ) * Real.pi : ℂ) * Complex.I) =
      ((((a - d : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- Explicit multiplicity verification on Witness 2: `z = 0` has multiplicity `2` (common zero of
both factors), while `z = π i` has multiplicity `1` (zero of factor `1` only, not factor `0`). -/
theorem multiplicity_commensurable_two :
    eulerMultiplicity (fun _ : Fin 2 ↦ (1 : ℂ)) ![Real.exp 1, Real.exp 2] 0 = 2 ∧
    eulerMultiplicity (fun _ : Fin 2 ↦ (1 : ℂ)) ![Real.exp 1, Real.exp 2]
      ((Real.pi : ℂ) * Complex.I) = 1 := by
  constructor
  · rw [eulerMultiplicity_eq_sum, Fin.sum_univ_two]
    simp [eulerFactor_def]
  · rw [eulerMultiplicity_eq_sum, Fin.sum_univ_two]
    have h0 : eulerFactor 1 (Real.exp 1) ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
      rw [eulerFactor_def, Real.log_exp, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
      norm_num
    have h1 : eulerFactor 1 (Real.exp 2) ((Real.pi : ℂ) * Complex.I) = 0 := by
      rw [eulerFactor_def, Real.log_exp, show (Real.pi : ℂ) * Complex.I * ((2 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
      norm_num
    simp [h0, h1]

/-- **Witness 3 (non-commensurable quadratic-irrational two-period system, `κ = 1`)**:
for `c = ![1, 1]` and `b = ![Real.exp 1, Real.exp (Real.sqrt 2)]`, the zero lattices `2π i ℤ` and
`(2π / √2) i ℤ` intersect only at `z = 0` (multiplicity `2`), and every pair of distinct zeros
satisfies `IsDiophantineSeparated` with exponent `κ = 1` (by Liouville's bound
`|m^2 - 2 n^2| ≥ 1` for `(m, n) ≠ (0, 0)`). -/
theorem isDiophantineSeparated_sqrt_two :
    IsDiophantineSeparated (fun _ : Fin 2 ↦ (1 : ℂ)) ![Real.exp 1, Real.exp (Real.sqrt 2)] := by
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hlog_0 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog_1 : Real.log (Real.exp (Real.sqrt 2)) = Real.sqrt 2 := Real.log_exp (Real.sqrt 2)
  have hps0 : phaseShift 1 (Real.exp 1) = 0 := by simp [phaseShift_def, Complex.arg_one]
  have hps1 : phaseShift 1 (Real.exp (Real.sqrt 2)) = 0 := by simp [phaseShift_def, Complex.arg_one]
  have hz0 : ∀ r : ℤ, eulerZero 1 (Real.exp 1) r = ((2 * Real.pi * (r : ℝ) : ℝ) : ℂ) * Complex.I :=
    fun r ↦ by
      apply Complex.ext
      · simp
      · simp [hps0, hlog_0]
  have hz1 : ∀ r : ℤ, eulerZero 1 (Real.exp (Real.sqrt 2)) r =
      (((2 * Real.pi / Real.sqrt 2) * (r : ℝ) : ℝ) : ℂ) * Complex.I := fun r ↦ by
    apply Complex.ext
    · simp
    · simp only [eulerZero_im, hps1, hlog_1, sub_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      ring
  have hnorm0 : ∀ r : ℤ, ‖eulerZero 1 (Real.exp 1) r‖ = 2 * Real.pi * |(r : ℝ)| := fun r ↦ by
    rw [hz0 r, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hnorm1 : ∀ r : ℤ, ‖eulerZero 1 (Real.exp (Real.sqrt 2)) r‖ =
      (2 * Real.pi / Real.sqrt 2) * |(r : ℝ)| := fun r ↦ by
    rw [hz1 r, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hsq2_pos)]
  -- Core quadratic Liouville inequality: for `a, d : ℤ` with `(a : ℝ) * √2 ≠ d`,
  -- `|a - d / √2| ≥ 1 / (4 * (1 + |a|))`
  have hliouville : ∀ (a d : ℤ), (a : ℝ) * Real.sqrt 2 ≠ (d : ℝ) →
      1 / (4 * (1 + |(a : ℝ)|)) ≤ |(a : ℝ) - (d : ℝ) / Real.sqrt 2| := by
    intro a d hne
    have hnorm_ge1 : (1 : ℝ) ≤ |(2 * (a : ℝ) ^ 2 - (d : ℝ) ^ 2)| := by
      have hint : 2 * a ^ 2 - d ^ 2 ≠ 0 := by
        intro h0
        have hreal : 2 * (a : ℝ) ^ 2 - (d : ℝ) ^ 2 = 0 := by exact_mod_cast h0
        have hsq : ((a : ℝ) * Real.sqrt 2) ^ 2 = (d : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
        · exact hne heq
        · by_cases ha0 : a = 0
          · subst ha0
            have hd0 : (d : ℝ) = 0 := by
              have h0d : -(d : ℝ) = 0 := by simpa using heq.symm
              linarith
            exact hne (by simp [hd0])
          · have hrat : Real.sqrt 2 = ((-d : ℚ) / (a : ℚ) : ℚ) := by
              push_cast
              have ha_ne : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
              field_simp [ha_ne]
              linarith
            exact irrational_sqrt_two ⟨(-d : ℚ) / (a : ℚ), hrat.symm⟩
      have habs : (1 : ℤ) ≤ |2 * a ^ 2 - d ^ 2| := Int.one_le_abs hint
      exact_mod_cast habs
    by_cases hbig : 1 ≤ |(a : ℝ) - (d : ℝ) / Real.sqrt 2|
    · have hle1 : 1 / (4 * (1 + |(a : ℝ)|)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [abs_nonneg (a : ℝ)]
      exact hle1.trans hbig
    · push Not at hbig
      have hd_bound : |(d : ℝ) / Real.sqrt 2| ≤ |(a : ℝ)| + 1 := by
        have htri := abs_sub_abs_le_abs_sub ((d : ℝ) / Real.sqrt 2) (a : ℝ)
        rw [abs_sub_comm] at htri
        linarith
      have hd_le : |(d : ℝ)| ≤ Real.sqrt 2 * (|(a : ℝ)| + 1) := by
        rw [abs_div, abs_of_pos hsq2_pos, div_le_iff₀ hsq2_pos] at hd_bound
        linarith
      have hsum_le : |(a : ℝ) * Real.sqrt 2 + (d : ℝ)| ≤ Real.sqrt 2 * (2 * |(a : ℝ)| + 1) := by
        calc |(a : ℝ) * Real.sqrt 2 + (d : ℝ)|
            ≤ |(a : ℝ) * Real.sqrt 2| + |(d : ℝ)| := abs_add_le _ _
          _ = |(a : ℝ)| * Real.sqrt 2 + |(d : ℝ)| := by rw [abs_mul, abs_of_pos hsq2_pos]
          _ ≤ |(a : ℝ)| * Real.sqrt 2 + Real.sqrt 2 * (|(a : ℝ)| + 1) := by linarith
          _ = Real.sqrt 2 * (2 * |(a : ℝ)| + 1) := by ring
      have hfact : |(2 * (a : ℝ) ^ 2 - (d : ℝ) ^ 2)| =
          |(a : ℝ) - (d : ℝ) / Real.sqrt 2| *
            (Real.sqrt 2 * |(a : ℝ) * Real.sqrt 2 + (d : ℝ)|) := by
        have heq : 2 * (a : ℝ) ^ 2 - (d : ℝ) ^ 2 =
            ((a : ℝ) - (d : ℝ) / Real.sqrt 2) *
              (Real.sqrt 2 * ((a : ℝ) * Real.sqrt 2 + (d : ℝ))) := by
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [hsq2_pos.ne']
          nlinarith [h2]
        rw [heq, abs_mul, abs_mul, abs_of_pos hsq2_pos]
      have hprod_le : Real.sqrt 2 * |(a : ℝ) * Real.sqrt 2 + (d : ℝ)| ≤ 4 * (1 + |(a : ℝ)|) := by
        calc Real.sqrt 2 * |(a : ℝ) * Real.sqrt 2 + (d : ℝ)|
            ≤ Real.sqrt 2 * (Real.sqrt 2 * (2 * |(a : ℝ)| + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le hsq2_pos.le
          _ = (Real.sqrt 2 * Real.sqrt 2) * (2 * |(a : ℝ)| + 1) := by ring
          _ = 2 * (2 * |(a : ℝ)| + 1) := by rw [Real.mul_self_sqrt (by norm_num)]
          _ ≤ 4 * (1 + |(a : ℝ)|) := by linarith [abs_nonneg (a : ℝ)]
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ |(2 * (a : ℝ) ^ 2 - (d : ℝ) ^ 2)| := hnorm_ge1
        _ = |(a : ℝ) - (d : ℝ) / Real.sqrt 2| *
              (Real.sqrt 2 * |(a : ℝ) * Real.sqrt 2 + (d : ℝ)|) := hfact
        _ ≤ |(a : ℝ) - (d : ℝ) / Real.sqrt 2| * (4 * (1 + |(a : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  -- Now deduce `IsDiophantineSeparated` for all `(k, l) ∈ Fin 2 × Fin 2` with `C = 1 / 4`, `κ = 1`
  refine ⟨1 / 4, 1, by norm_num, fun k l m n hne ↦ ?_⟩
  rw [pow_one]
  have hpi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi_div : (1 : ℝ) ≤ 2 * Real.pi / Real.sqrt 2 := by
    rw [le_div_iff₀ hsq2_pos]; nlinarith [Real.two_le_pi]
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by
    rcases j with ⟨v, hv⟩
    omega
  rcases hfin2 k with rfl | rfl <;> rcases hfin2 l with rfl | rfl
  · -- k = 0, l = 0: same lattice `2π i ℤ`
    change (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖) ≤
      ‖eulerZero 1 (Real.exp 1) m - eulerZero 1 (Real.exp 1) n‖
    have hmn : m ≠ n := fun h ↦ hne (congrArg (eulerZero 1 (Real.exp 1)) h)
    have hge1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [norm_eulerZero_sub_eulerZero, hlog_0, abs_one, div_one]
    have hcast : |(m : ℝ) - (n : ℝ)| = |((m - n : ℤ) : ℝ)| := by push_cast; rfl
    rw [hcast]
    have hle1 : (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [norm_nonneg (eulerZero 1 (Real.exp 1) m)]
    calc (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖)
        ≤ 1 := hle1
      _ ≤ |((m - n : ℤ) : ℝ)| * (2 * Real.pi) := by nlinarith
      _ = 2 * Real.pi * |((m - n : ℤ) : ℝ)| := by ring
  · -- k = 0, l = 1: `2π i m` vs `(2π / √2) i n`
    change (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖) ≤
      ‖eulerZero 1 (Real.exp 1) m - eulerZero 1 (Real.exp (Real.sqrt 2)) n‖
    have hdiff_eq : ‖eulerZero 1 (Real.exp 1) m - eulerZero 1 (Real.exp (Real.sqrt 2)) n‖ =
        2 * Real.pi * |(m : ℝ) - (n : ℝ) / Real.sqrt 2| := by
      rw [hz0 m, hz1 n, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [show 2 * Real.pi * (m : ℝ) - 2 * Real.pi / Real.sqrt 2 * (n : ℝ) =
        2 * Real.pi * ((m : ℝ) - (n : ℝ) / Real.sqrt 2) by ring, abs_mul,
        abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hmn_ne : (m : ℝ) * Real.sqrt 2 ≠ (n : ℝ) := by
      intro heq
      apply hne
      change eulerZero 1 (Real.exp 1) m = eulerZero 1 (Real.exp (Real.sqrt 2)) n
      rw [hz0 m, hz1 n]
      congr 2
      field_simp [hsq2_pos.ne']
      nlinarith
    have hli := hliouville m n hmn_ne
    have h1m : 1 + |(m : ℝ)| ≤ 1 + ‖eulerZero 1 (Real.exp 1) m‖ := by
      rw [hnorm0 m]; nlinarith [abs_nonneg (m : ℝ), Real.two_le_pi]
    rw [hdiff_eq]
    have hinv_le : (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖) ≤
        1 / (4 * (1 + |(m : ℝ)|)) := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    calc (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp 1) m‖)
        ≤ 1 / (4 * (1 + |(m : ℝ)|)) := hinv_le
      _ ≤ |(m : ℝ) - (n : ℝ) / Real.sqrt 2| := hli
      _ ≤ 2 * Real.pi * |(m : ℝ) - (n : ℝ) / Real.sqrt 2| := by
          nlinarith [abs_nonneg ((m : ℝ) - (n : ℝ) / Real.sqrt 2)]
  · -- k = 1, l = 0: `(2π / √2) i m` vs `2π i n`
    change (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) ≤
      ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m - eulerZero 1 (Real.exp 1) n‖
    have hdiff_eq : ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m - eulerZero 1 (Real.exp 1) n‖ =
        2 * Real.pi * |(n : ℝ) - (m : ℝ) / Real.sqrt 2| := by
      rw [hz1 m, hz0 n, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [show 2 * Real.pi / Real.sqrt 2 * (m : ℝ) - 2 * Real.pi * (n : ℝ) =
        -(2 * Real.pi * ((n : ℝ) - (m : ℝ) / Real.sqrt 2)) by ring, abs_neg, abs_mul,
        abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hnm_ne : (n : ℝ) * Real.sqrt 2 ≠ (m : ℝ) := by
      intro heq
      apply hne
      change eulerZero 1 (Real.exp (Real.sqrt 2)) m = eulerZero 1 (Real.exp 1) n
      rw [hz1 m, hz0 n]
      congr 2
      field_simp [hsq2_pos.ne']
      nlinarith
    rw [hdiff_eq]
    by_cases hbig : 1 ≤ |(n : ℝ) - (m : ℝ) / Real.sqrt 2|
    · have hle1 : (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [norm_nonneg (eulerZero 1 (Real.exp (Real.sqrt 2)) m)]
      nlinarith
    · push Not at hbig
      have hn_le : |(n : ℝ)| ≤ |(m : ℝ)| + 1 := by
        have htri := abs_sub_abs_le_abs_sub (n : ℝ) ((m : ℝ) / Real.sqrt 2)
        have hm_div : |(m : ℝ) / Real.sqrt 2| ≤ |(m : ℝ)| := by
          rw [abs_div, abs_of_pos hsq2_pos, div_le_iff₀ hsq2_pos]
          have h1_lt : 1 ≤ Real.sqrt 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          nlinarith [abs_nonneg (m : ℝ)]
        linarith
      have hli := hliouville n m hnm_ne
      have h1n : 1 + |(n : ℝ)| ≤ 2 * (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) := by
        rw [hnorm1 m]; nlinarith [abs_nonneg (m : ℝ)]
      have hinv_le : (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) ≤
          2 * (1 / (4 * (1 + |(n : ℝ)|))) := by
        rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖)
          ≤ 2 * (1 / (4 * (1 + |(n : ℝ)|))) := hinv_le
        _ ≤ 2 * |(n : ℝ) - (m : ℝ) / Real.sqrt 2| := by gcongr
        _ ≤ 2 * Real.pi * |(n : ℝ) - (m : ℝ) / Real.sqrt 2| := by
            nlinarith [abs_nonneg ((n : ℝ) - (m : ℝ) / Real.sqrt 2), Real.two_le_pi]
  · -- k = 1, l = 1: same lattice `(2π / √2) i ℤ`
    change (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) ≤
      ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m - eulerZero 1 (Real.exp (Real.sqrt 2)) n‖
    have hmn : m ≠ n := fun h ↦ hne (congrArg (eulerZero 1 (Real.exp (Real.sqrt 2))) h)
    have hge1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [norm_eulerZero_sub_eulerZero, hlog_1, abs_of_pos hsq2_pos]
    have hcast : |(m : ℝ) - (n : ℝ)| = |((m - n : ℤ) : ℝ)| := by push_cast; rfl
    rw [hcast]
    have hle1 : (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [norm_nonneg (eulerZero 1 (Real.exp (Real.sqrt 2)) m)]
    calc (1 / 4 : ℝ) / (1 + ‖eulerZero 1 (Real.exp (Real.sqrt 2)) m‖)
        ≤ 1 := hle1
      _ ≤ |((m - n : ℤ) : ℝ)| * (2 * Real.pi / Real.sqrt 2) := by nlinarith
      _ = 2 * Real.pi * |((m - n : ℤ) : ℝ)| / Real.sqrt 2 := by ring

end AnalyticSchwartz
