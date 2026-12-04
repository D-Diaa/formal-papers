module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSeries
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Weight-Two Weakly Holomorphic Residue Relations and Eisenstein Building Blocks

Provides analytic residue-sum relations for weakly holomorphic weight-`2` modular forms and
associated modular-form building blocks:
1. Constant-term vanishing for level-`1` weakly holomorphic weight-`2` modular forms
   (`TauCeti.laurentQExpansion_coeff_zero_eq_zero_of_weight_two`), proved by cancelling the
   principal part with derivatives of powers of the modular `j`-invariant and reducing to
   `ModularForm.levelOne_weight_two_rank_zero`.
2. Explicit residue-sum identities for weight-`2` forms on $\Gamma_0(N)$ ($N = 2, 3, 4$) via
   explicit right-coset traces (`TauCeti.weight_two_residue_sum_level2`,
   `TauCeti.weight_two_residue_sum_level3`, `TauCeti.weight_two_residue_sum_level4`).
3. Power-series bridge `TauCeti.meromorphicAt_and_laurentQExpansion_of_hasSum_qParam`,
   Euler-product Laurent expansions, and explicit transformation and expansion identities for
   `E2`, `svFormE2Level2`, and `svFormE2Level3`.
-/

public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators LaurentSeries Manifold MatrixGroups ModularForm PowerSeries Real
open scoped ArithmeticFunction.sigma

local notation "𝕢" => Function.Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex

namespace TauCeti

/-! ### 1. Level-One Weakly Holomorphic Weight-Two Constant-Term Vanishing -/

section LevelOneResidue

private lemma analyticAt_and_qExpansion_normalizedDerivOfComplex_aux {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    AnalyticAt ℂ (cuspFunction 1 (D f)) 0 ∧
      qExpansion 1 (D f) = PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) := by
  have hanF := analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : cuspFunction 1 (D f) =ᶠ[𝓝[≠] 0] fun q ↦ q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqb) hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
    have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f) ∘ (𝕢 1) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
        ← eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (𝕢 1) (2 * Real.pi * Complex.I * 𝕢 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq,
      (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hprod_an : AnalyticAt ℂ (fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q) 0 :=
    analyticAt_id.mul hanF.deriv
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    hprod_an.continuousAt
  refine ⟨hprod_an.congr hcusp0.symm, ?_⟩
  ext m
  rcases m with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, UpperHalfPlane.qExpansion_coeff,
      UpperHalfPlane.qExpansion_coeff, hcusp0.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
        ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : (m : ℂ) + 1 ≠ 0 := mod_cast m.succ_ne_zero
      field_simp [hfac, hm1]
    · intro i _ hi
      rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
    · exact absurd (Finset.mem_range.mpr (by omega))

private lemma normalizedDerivOfComplex_qParam_pow (k : ℕ) :
    D (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k) = fun τ : ℍ ↦ (k : ℂ) * 𝕢 1 (τ : ℂ) ^ k := by
  ext τ
  have heq : (fun z : ℍ ↦ 𝕢 1 (z : ℂ) ^ k) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun w ↦ 𝕢 1 w ^ k := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (fun w : ℂ ↦ 𝕢 1 w ^ k)
      ((k : ℂ) * 𝕢 1 (τ : ℂ) ^ (k - 1) * (𝕢 1 (τ : ℂ) * (2 * Real.pi * Complex.I / (1 : ℝ))))
      (τ : ℂ) :=
    (TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)).pow k
  rw [Derivative.normalizedDerivOfComplex, heq.deriv_eq, hd.deriv]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Complex.ofReal_one, div_one]
    have hpow : 𝕢 1 (τ : ℂ) ^ k * 𝕢 1 (τ : ℂ) = 𝕢 1 (τ : ℂ) ^ (k + 1) := by rw [pow_succ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [← hpow]

private lemma isBoundedAtImInfty_of_analyticAt {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (han : AnalyticAt ℂ (cuspFunction h f) 0) :
    IsBoundedAtImInfty f := by
  have hlim : Tendsto f atImInfty (𝓝 (cuspFunction h f 0)) :=
    (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr fun τ ↦
      eq_cuspFunction τ hh.ne' hfper
  exact hlim.isBigO_one ℝ

private lemma periodic_qParam_pow_mul {h : ℝ} {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (k : ℕ) :
    Function.Periodic ((fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ k * f τ) ∘ ofComplex) h := fun z ↦ by
  have hq : 𝕢 h (ofComplex (z + (h : ℂ)) : ℂ) = 𝕢 h (ofComplex z : ℂ) := by
    simpa [Function.comp_apply] using UpperHalfPlane.periodic_qParam_comp_ofComplex (h := h) z
  have hf : f (ofComplex (z + (h : ℂ))) = f (ofComplex z) := hfper z
  simp only [Function.comp_apply, hq, hf]

private lemma exists_neg_le_meromorphicOrderAt {g : ℂ → ℂ} :
    ∃ k : ℕ, ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g 0 := by
  cases h : meromorphicOrderAt g 0 using WithTop.recTopCoe with
  | top => exact ⟨0, le_top⟩
  | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩

private lemma meromorphicAt_cuspFunction_smul_aux {h : ℝ} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (c : ℂ) :
    MeromorphicAt (cuspFunction h (c • f)) 0 :=
  (analyticAt_const.meromorphicAt.mul hf).congr
    (UpperHalfPlane.cuspFunction_map_eventuallyEq (h := h) (c * ·) f).symm

private lemma qExpansion_smul_aux {h : ℝ} {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (c : ℂ) : qExpansion h (c • f) = c • qExpansion h f := by
  have hnhds : cuspFunction h (c • f) =ᶠ[𝓝 0] fun q ↦ c * cuspFunction h f q :=
    UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      (UpperHalfPlane.cuspFunction_map_eventuallyEq (h := h) (c * ·) f)
      (continuousAt_const.mul hf.continuousAt)
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_smul, UpperHalfPlane.qExpansion_coeff,
    hnhds.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  simp only [smul_eq_mul]; ring

/-- For any `1`-periodic holomorphic function `f` meromorphic at `i∞`, its normalized derivative
`D f` is meromorphic at `i∞` with Laurent `q`-coefficients `n * [q^n] f`. -/
theorem laurentQExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfmer : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction 1 (D f)) 0 ∧
      ∀ n : ℤ, (TauCeti.UpperHalfPlane.laurentQExpansion 1 (D f)).coeff n =
        (n : ℂ) * (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff n := by
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt (g := cuspFunction 1 f)
  set g : ℍ → ℂ := fun τ ↦ 𝕢 1 (τ : ℂ) ^ k * f τ
  have hg_an : AnalyticAt ℂ (cuspFunction 1 g) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hfmer hk
  have hq_hol : MDiff fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k :=
    ((Function.Periodic.differentiable_qParam.pow k).mdifferentiable).comp mdifferentiable_coe
  have hg_hol : MDiff g := hq_hol.mul hfhol
  have hg_per : Function.Periodic (g ∘ ofComplex) 1 := by
    simpa using periodic_qParam_pow_mul hfper k
  have hg_bdd : IsBoundedAtImInfty g := isBoundedAtImInfty_of_analyticAt one_pos hg_per hg_an
  have hprod : (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * D f τ) = D g - (k : ℂ) • g := by
    have hmul := Derivative.normalizedDerivOfComplex_mul
      (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k) f hq_hol hfhol
    rw [normalizedDerivOfComplex_qParam_pow] at hmul
    ext τ
    have hτ := congrFun hmul τ
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g] at hτ ⊢
    linear_combination -hτ
  obtain ⟨hDg_an, hDg_qexp⟩ :=
    analyticAt_and_qExpansion_normalizedDerivOfComplex_aux hg_per hg_hol hg_bdd
  have hkg_an : AnalyticAt ℂ (cuspFunction 1 ((k : ℂ) • g)) 0 := by
    have heq := TauCeti.UpperHalfPlane.cuspFunction_map_eventuallyEq (h := 1) ((k : ℂ) * ·) g
    have hsmul : AnalyticAt ℂ (fun q ↦ (k : ℂ) * cuspFunction 1 g q) 0 :=
      analyticAt_const.mul hg_an
    exact hsmul.congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt heq
        hsmul.continuousAt).symm
  have hprod_an : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * D f τ)) 0 := by
    rw [hprod]
    exact (hDg_an.sub hkg_an).congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
        (TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· - ·) _ _)
        (hDg_an.sub hkg_an).continuousAt).symm
  have hDf_mer : MeromorphicAt (cuspFunction 1 (D f)) 0 := by
    have htw := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos k (D f)
    have heq : cuspFunction 1 (D f) =ᶠ[𝓝[≠] 0]
        fun q ↦ (q ^ k)⁻¹ * cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * D f τ) q := by
      filter_upwards [htw, self_mem_nhdsWithin] with q h₁ hq
      rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]
    exact ((analyticAt_id.pow k).meromorphicAt.inv.mul hprod_an.meromorphicAt).congr heq.symm
  refine ⟨hDf_mer, fun n ↦ ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos hprod_an,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq one_pos hfmer hk,
    hprod, UpperHalfPlane.qExpansion_sub hDg_an hkg_an,
    qExpansion_smul_aux hg_an, hDg_qexp,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe, sub_neg_eq_add]
  rcases lt_or_ge (n + (k : ℤ)) 0 with hlt | hge
  · simp [hlt]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n + (k : ℤ) = (m : ℤ) := ⟨(n + (k : ℤ)).toNat, by omega⟩
    have hn_eq : n = (m : ℤ) - (k : ℤ) := by omega
    rw [hm, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Int.natAbs_natCast, map_sub, PowerSeries.coeff_smul, smul_eq_mul, hn_eq]
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, CharP.cast_eq_zero, zero_sub]
      push_cast; ring
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring

private lemma SL_slash_T_eq_iff (f : ℍ → ℂ) :
    f ∣[(2 : ℤ)] ModularGroup.T = f ↔ ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ := by
  have hden : ∀ τ : ℍ, UpperHalfPlane.denom ModularGroup.T τ = 1 := fun τ ↦ by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  constructor
  · intro h τ
    have hτ := congrFun h τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, hden τ] at hτ
    simpa using hτ
  · intro h
    ext τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, hden τ]
    simpa using h τ

private lemma levelOne_weight_two_holo_eq_zero {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(2 : ℤ)] γ = g) (han : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    g = 0 := by
  have hper : Function.Periodic (g ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex ((SL_slash_T_eq_iff g).mp (hinv ModularGroup.T))
  have hbdd : IsBoundedAtImInfty g := isBoundedAtImInfty_of_analyticAt one_pos hper han
  let G : ModularForm 𝒮ℒ 2 :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun hc ↦ by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hbdd }
  have hG0 : G = 0 := (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) G
  exact congrArg (fun (f : ModularForm 𝒮ℒ 2) ↦ (f : ℍ → ℂ)) hG0

/-- **Constant-term vanishing for level-`1` weakly holomorphic weight-`2` modular forms**:
if `g : ℍ → ℂ` is holomorphic on `ℍ`, invariant under the weight-`2` slash action of `SL(2, ℤ)`,
and meromorphic at `i∞`, then the constant term `[q^0] g` vanishes. -/
theorem laurentQExpansion_coeff_zero_eq_zero_of_weight_two {g : ℍ → ℂ} (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[(2 : ℤ)] γ = g)
    (hmer : MeromorphicAt (cuspFunction 1 g) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff 0 = 0 := by
  suffices h : ∀ N : ℕ, ∀ g : ℍ → ℂ, MDiff g → (∀ γ : SL(2, ℤ), g ∣[(2 : ℤ)] γ = g) →
      MeromorphicAt (cuspFunction 1 g) 0 →
      ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 g) 0 →
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff 0 = 0 by
    cases hord : meromorphicOrderAt (cuspFunction 1 g) 0 using WithTop.recTopCoe with
    | top => exact h 0 g hg hinv hmer (hord ▸ le_top)
    | coe m => exact h (-m).toNat g hg hinv hmer (hord ▸ WithTop.coe_le_coe.mpr (by omega))
  intro N
  induction N with
  | zero =>
    intro g hg hinv hmer hord
    have han : AnalyticAt ℂ (cuspFunction 1 g) 0 := by
      simpa using TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer
        (k := 0) (by simpa using hord)
    rw [levelOne_weight_two_holo_eq_zero hg hinv han, TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    rfl
  | succ N ih =>
    intro g hg hinv hmer hord
    set r : ℕ := N + 1
    set a : ℂ := (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff (-(r : ℤ))
    set jr : ℍ → ℂ := TauCeti.ModularForm.j ^ r
    have hjr_hol : MDiff jr := TauCeti.ModularForm.j_mdifferentiable.pow r
    have hjr_inv : ∀ γ : SL(2, ℤ), jr ∣[(0 : ℤ)] γ = jr := fun γ ↦ by
      ext τ; rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]; simp [jr]
    have hjr_per : Function.Periodic (jr ∘ ofComplex) 1 :=
      UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by simp [jr, ← modular_T_smul]
    have hjr_mer : MeromorphicAt (cuspFunction 1 jr) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
        TauCeti.ModularForm.meromorphicAt_cuspFunction_j r
    have hDjr_slash : ∀ γ : SL(2, ℤ), (D jr) ∣[(2 : ℤ)] γ = D jr := fun γ ↦ by
      have hD := Derivative.normalizedDerivOfComplex_SL_slash (k := 0) hjr_hol (γ := γ)
      rw [hjr_inv γ] at hD; ext τ; simpa using (congrFun hD τ).symm
    have ⟨hDjr_mer, hDjr_coeff⟩ :=
      laurentQExpansion_normalizedDerivOfComplex hjr_per hjr_hol hjr_mer
    have hjr_laurent : TauCeti.UpperHalfPlane.laurentQExpansion 1 jr =
        TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ r :=
      TauCeti.UpperHalfPlane.laurentQExpansion_pow
        TauCeti.ModularForm.meromorphicAt_cuspFunction_j r
    have hjr_pow_coeff : ∀ n : ℤ,
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ r).coeff n =
          if n + (r : ℤ) < 0 then 0
          else ((qExpansion 1 fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) * TauCeti.ModularForm.j τ) ^ r).coeff
            (n + r).natAbs := fun n ↦ by
      simp [TauCeti.ModularForm.laurentQExpansion_j, mul_pow, HahnSeries.single_pow,
        HahnSeries.coeff_single_mul, ← map_pow, PowerSeries.coeff_coe, sub_eq_add_neg]
    have hjr_neg : (TauCeti.UpperHalfPlane.laurentQExpansion 1 jr).coeff (-(r : ℤ)) = 1 := by
      have h0 := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      rw [hjr_laurent, hjr_pow_coeff]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    have hjr_lt : ∀ n : ℤ, n < -(r : ℤ) →
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 jr).coeff n = 0 := fun n hn ↦ by
      rw [hjr_laurent, hjr_pow_coeff, ite_eq_left (by omega)]
    set c : ℂ := a / (r : ℂ)
    set g' : ℍ → ℂ := g + c • D jr
    have hg'_hol : MDiff g' :=
      hg.add ((Derivative.normalizedDerivOfComplex_mdifferentiable hjr_hol).const_smul c)
    have hg'_inv : ∀ γ : SL(2, ℤ), g' ∣[(2 : ℤ)] γ = g' := fun γ ↦ by
      change (g + c • D jr) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = g + c • D jr
      have hdet : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
      rw [SlashAction.add_slash, ModularForm.smul_slash,
        UpperHalfPlane.σ_eq_refl_of_det_pos hdet, ContinuousAlgEquiv.refl_apply]
      exact congrArg₂ (· + c • ·) (hinv γ) (hDjr_slash γ)
    have hg'_mer : MeromorphicAt (cuspFunction 1 g') 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hmer
        (meromorphicAt_cuspFunction_smul_aux hDjr_mer c)
    have hg'_coeff : ∀ n : ℤ,
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 g').coeff n =
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff n +
            c * ((n : ℂ) * (TauCeti.UpperHalfPlane.laurentQExpansion 1 jr).coeff n) := fun n ↦ by
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hmer
          (meromorphicAt_cuspFunction_smul_aux hDjr_mer c),
        TauCeti.UpperHalfPlane.laurentQExpansion_smul hDjr_mer c,
        HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, hDjr_coeff n]
    have hg'_ord : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 g') 0 := by
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hg'_mer,
        HahnSeries.le_orderTop_iff_forall]
      intro n hn
      have hn' : n < -(N : ℤ) := WithTop.coe_lt_coe.mp hn
      have hgN := HahnSeries.le_orderTop_iff_forall.mp
        ((TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer).symm ▸ hord)
      rw [hg'_coeff n]
      rcases lt_or_eq_of_le (show n ≤ -(r : ℤ) by omega) with hlt | rfl
      · rw [hgN n (WithTop.coe_lt_coe.mpr hlt), hjr_lt n hlt]; ring
      · have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hjr_neg]; simp only [c, a, Int.cast_neg, Int.cast_natCast, mul_one]
        field_simp [hr_ne]; ring
    have h0 := ih g' hg'_hol hg'_inv hg'_mer hg'_ord
    rw [hg'_coeff 0] at h0; simpa using h0

end LevelOneResidue

/-! ### 2. Weight-Two Residue-Sum Identities for $\Gamma_0(2)$, $\Gamma_0(3)$, and $\Gamma_0(4)$ -/

section CongruenceResidues

private lemma coe_SL_mul (A B : SL(2, ℤ)) :
    ((A * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = (A : Matrix (Fin 2) (Fin 2) ℤ) * B := rfl
private lemma coe_SL_neg (A : SL(2, ℤ)) :
    ((-A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -(A : Matrix (Fin 2) (Fin 2) ℤ) := rfl
private lemma coe_SL_one : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma coe_SL_S :
    ((ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
private lemma coe_SL_T :
    ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
private lemma coe_SL_T_inv :
    ((ModularGroup.T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  rw [← zpow_neg_one, ModularGroup.coe_T_zpow]
private lemma SL2Z_mat_eq {A B : SL(2, ℤ)} (h : (A : Matrix (Fin 2) (Fin 2) ℤ) = B) : A = B :=
  Subtype.ext h
private lemma SL_slash_even_neg_one (f : ℍ → ℂ) : f ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = f := by
  ext τ; rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply,
    show ((-1 : SL(2, ℤ)) • τ : ℍ) = τ by ext; simp]; simp
private lemma SL_slash_T_zpow_apply (f : ℍ → ℂ) (n : ℤ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] (ModularGroup.T ^ n)) τ = f ((n : ℝ) +ᵥ τ) := by
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul, ModularGroup.denom_apply,
    ModularGroup.coe_T_zpow]; simp

private lemma SL_slash_inv_eq_self {f : ℍ → ℂ} {γ : SL(2, ℤ)} (h : f ∣[(2 : ℤ)] γ = f) :
    f ∣[(2 : ℤ)] γ⁻¹ = f := by
  calc f ∣[(2 : ℤ)] γ⁻¹ = (f ∣[(2 : ℤ)] γ) ∣[(2 : ℤ)] γ⁻¹ := by rw [h]
    _ = f := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma SL_S_mul_S : ModularGroup.S * ModularGroup.S = (-1 : SL(2, ℤ)) :=
  SL2Z_mat_eq (by simp only [coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S]; decide)

private lemma SL_slash_V_and_inv_of_S_periodic {f : ℍ → ℂ} {N : ℕ}
    (hSN : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ) :
    f ∣[(2 : ℤ)] (-(ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) * ModularGroup.S)) = f ∧
    f ∣[(2 : ℤ)] (-(ModularGroup.S * ModularGroup.T ^ (N : ℤ) * ModularGroup.S)) = f := by
  have hTN : (f ∣[(2 : ℤ)] ModularGroup.S) ∣[(2 : ℤ)] (ModularGroup.T ^ (N : ℤ)) =
      f ∣[(2 : ℤ)] ModularGroup.S := by
    ext τ; rw [SL_slash_T_zpow_apply]; simpa using hSN τ
  have hTneg : (f ∣[(2 : ℤ)] ModularGroup.S) ∣[(2 : ℤ)] (ModularGroup.T ^ (-(N : ℤ))) =
      f ∣[(2 : ℤ)] ModularGroup.S := by
    rw [zpow_neg]; exact SL_slash_inv_eq_self hTN
  have haux : ∀ k : ℤ,
      (f ∣[(2 : ℤ)] ModularGroup.S) ∣[(2 : ℤ)] (ModularGroup.T ^ k) = f ∣[(2 : ℤ)] ModularGroup.S →
      f ∣[(2 : ℤ)] (-(ModularGroup.S * ModularGroup.T ^ k * ModularGroup.S)) = f := fun k hk ↦ by
    have hneg : -(ModularGroup.S * ModularGroup.T ^ k * ModularGroup.S) =
        (-1 : SL(2, ℤ)) * (ModularGroup.S * ModularGroup.T ^ k * ModularGroup.S) := by simp
    rw [hneg, SlashAction.slash_mul, SL_slash_even_neg_one, SlashAction.slash_mul,
      SlashAction.slash_mul, hk, ← SlashAction.slash_mul, SL_S_mul_S, SL_slash_even_neg_one]
  exact ⟨haux (-(N : ℤ)) hTneg, haux (N : ℤ) hTN⟩

private lemma SL_slash_forall_of_S_T {F : ℍ → ℂ}
    (hS : F ∣[(2 : ℤ)] ModularGroup.S = F) (hT : F ∣[(2 : ℤ)] ModularGroup.T = F) :
    ∀ γ : SL(2, ℤ), F ∣[(2 : ℤ)] γ = F := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | F ∣[(2 : ℤ)] g = F}
      one_mem' := SlashAction.slash_one (2 : ℤ) F
      mul_mem' := fun {a b} ha hb ↦ by
        change F ∣[(2 : ℤ)] (a * b) = F; rw [SlashAction.slash_mul, ha, hb]
      inv_mem' := fun {g} hg ↦ SL_slash_inv_eq_self hg }
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hS
    · rw [Set.mem_singleton_iff.mp hx']; exact hT
  intro γ
  have hmem : γ ∈ H := by rw [htop]; trivial
  exact hmem

private lemma cuspFunction_shift_vadd {N : ℕ} (hN : 0 < N) {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) (N : ℝ)) (r : ℕ) :
    cuspFunction (N : ℝ) (fun τ : ℍ ↦ g ((r : ℝ) +ᵥ τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction (N : ℝ) g (Complex.exp (2 * π * Complex.I * (r : ℂ) / (N : ℂ)) * q) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (r : ℂ) / (N : ℂ))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNR
    (mem_ball_zero_iff.mp hqb) hq0
  set τ : ℍ := ⟨Function.Periodic.invQParam (N : ℝ) q, him⟩
  have hqτ : 𝕢 (N : ℝ) (τ : ℂ) = q := Function.Periodic.qParam_right_inv hNR.ne' hq0
  have hq_shift : 𝕢 (N : ℝ) (((r : ℝ) +ᵥ τ : ℍ) : ℂ) = ζ * q := by
    rw [← hqτ]
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ζ, Complex.ofReal_natCast,
      ← Complex.exp_add]
    congr 1
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNC]
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
  have heq := (eq_cuspFunction ((r : ℝ) +ᵥ τ) hNR.ne' hgper).symm
  rw [hq_shift] at heq
  exact heq

private lemma meromorphicAt_and_coeff_zero_shift_vadd {N : ℕ} (hN : 0 < N) {g : ℍ → ℂ}
    (hgper : Function.Periodic (g ∘ ofComplex) (N : ℝ))
    (hgmer : MeromorphicAt (cuspFunction (N : ℝ) g) 0) (r : ℕ) :
    MeromorphicAt (cuspFunction (N : ℝ) (fun τ : ℍ ↦ g ((r : ℝ) +ᵥ τ))) 0 ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) (fun τ : ℍ ↦ g ((r : ℝ) +ᵥ τ))).coeff 0 =
        (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) g).coeff 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (r : ℂ) / (N : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hshift := cuspFunction_shift_vadd hN hgper r
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt (g := cuspFunction (N : ℝ) g)
  set G : ℂ → ℂ := cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * g τ)
  have hG_an : AnalyticAt ℂ G 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hgmer hk
  have hG_eq : cuspFunction (N : ℝ) g =ᶠ[𝓝[≠] 0] fun q ↦ (q ^ k)⁻¹ * G q := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hNR k g,
      self_mem_nhdsWithin] with q h₁ hq
    change cuspFunction (N : ℝ) g q =
      (q ^ k)⁻¹ * cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * g τ) q
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]
  have hlin_tend : Tendsto (fun q : ℂ ↦ ζ * q) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.trans_eq (by simp),
        Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦
          mul_ne_zero hζ_ne (Set.mem_compl_singleton_iff.mp hq)⟩
  have hcomp_eq : cuspFunction (N : ℝ) (fun τ : ℍ ↦ g ((r : ℝ) +ᵥ τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ (q ^ k)⁻¹ * ((ζ ^ k)⁻¹ * G (ζ * q)) := by
    filter_upwards [hshift, hlin_tend.eventually hG_eq, self_mem_nhdsWithin] with q h₁ h₂ hq
    rw [h₁, h₂, mul_pow, mul_inv]; ring
  have hGk_an : AnalyticAt ℂ (fun q : ℂ ↦ (ζ ^ k)⁻¹ * G (ζ * q)) 0 :=
    analyticAt_const.mul (hG_an.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp))
  have hmer_shift : MeromorphicAt (cuspFunction (N : ℝ) (fun τ : ℍ ↦ g ((r : ℝ) +ᵥ τ))) 0 :=
    ((analyticAt_id.pow k).meromorphicAt.inv.mul hGk_an.meromorphicAt).congr hcomp_eq.symm
  refine ⟨hmer_shift, ?_⟩
  set g_sh : ℍ → ℂ := fun τ ↦ g ((r : ℝ) +ᵥ τ)
  have htw_eq : cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * g_sh τ) =ᶠ[𝓝[≠] 0]
      fun q ↦ (ζ ^ k)⁻¹ * G (ζ * q) := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hNR k g_sh,
      hcomp_eq, self_mem_nhdsWithin] with q h₁ h₂ hq
    rw [h₁, h₂, mul_inv_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]
  have htw_nhds : cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * g_sh τ) =ᶠ[𝓝 0]
      fun q ↦ (ζ ^ k)⁻¹ * G (ζ * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt htw_eq hGk_an.continuousAt
  have htw_an : AnalyticAt ℂ
      (cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * g_sh τ)) 0 :=
    hGk_an.congr htw_nhds.symm
  have hscale : iteratedDeriv k (fun q : ℂ ↦ (ζ ^ k)⁻¹ * G (ζ * q)) 0 = iteratedDeriv k G 0 := by
    obtain ⟨s, hs, hG_on⟩ := hG_an.exists_ball_analyticOnNhd
    have hdiff_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m G) (Metric.ball 0 s) := fun m ↦ by
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hG_on.differentiableOn
      | succ m ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
    have hlin0 : Tendsto (fun q : ℂ ↦ ζ * q) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul ζ
    have hball : ∀ᶠ q in 𝓝 (0 : ℂ), ζ * q ∈ Metric.ball 0 s :=
      hlin0.eventually (Metric.ball_mem_nhds 0 hs)
    have hcomp_deriv : ∀ m : ℕ, ∀ᶠ q in 𝓝 (0 : ℂ),
        iteratedDeriv m (fun w : ℂ ↦ G (ζ * w)) q = ζ ^ m * iteratedDeriv m G (ζ * q) := fun m ↦ by
      induction m with
      | zero => exact Eventually.of_forall fun _ ↦ by simp
      | succ m ih =>
        filter_upwards [ih.eventually_nhds, hball] with q hq hqs
        have hqeq : (fun w : ℂ ↦ iteratedDeriv m (fun u : ℂ ↦ G (ζ * u)) w) =ᶠ[𝓝 q]
            fun w : ℂ ↦ ζ ^ m * iteratedDeriv m G (ζ * w) := hq
        rw [iteratedDeriv_succ, hqeq.deriv_eq, deriv_const_mul_field]
        have hdiffG : DifferentiableAt ℂ (iteratedDeriv m G) (ζ * q) :=
          (hdiff_on m).differentiableAt (Metric.isOpen_ball.mem_nhds hqs)
        have hmul : HasDerivAt (fun w : ℂ ↦ ζ * w) ζ q := by
          simpa using (hasDerivAt_id q).const_mul ζ
        have hcomp := (hdiffG.hasDerivAt.comp q hmul).deriv
        change ζ ^ m * deriv ((iteratedDeriv m G) ∘ (fun w : ℂ ↦ ζ * w)) q = _
        rw [hcomp, ← iteratedDeriv_succ, pow_succ']; ring
    rw [iteratedDeriv_const_mul_field, (hcomp_deriv k).self_of_nhds, mul_zero,
      inv_mul_cancel_left₀ (pow_ne_zero k hζ_ne)]
  have hkn : ¬ ((k : ℤ) < 0) := by omega
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hNR htw_an,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq hNR hgmer hk,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe, zero_sub, neg_neg]
  simp only [ite_eq_right hkn, Int.natAbs_natCast, UpperHalfPlane.qExpansion_coeff,
    htw_nhds.iteratedDeriv_eq, hscale]; rfl

private lemma meromorphicAt_one_of_meromorphicAt_nat {N : ℕ} (hN : 0 < N) {F : ℍ → ℂ}
    (hFhol : MDiff F) (hFper : Function.Periodic (F ∘ ofComplex) 1)
    (hFmerN : MeromorphicAt (cuspFunction (N : ℝ) F) 0) :
    MeromorphicAt (cuspFunction 1 F) 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt (g := cuspFunction (N : ℝ) F)
  have hFperN : Function.Periodic (F ∘ ofComplex) (N : ℝ) := by simpa using hFper.nat_mul N
  have hanN : AnalyticAt ℂ (cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * F τ)) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hFmerN hk
  have hlimN : Tendsto (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * F τ) atImInfty
      (𝓝 (cuspFunction (N : ℝ) (fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ k * F τ) 0)) :=
    (hanN.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hNR)).congr fun τ ↦
      eq_cuspFunction τ hNR.ne' (periodic_qParam_pow_mul hFperN k)
  have hq_rel : ∀ τ : ℍ, 𝕢 1 (τ : ℂ) ^ k * F τ =
      𝕢 (N : ℝ) (τ : ℂ) ^ (N * k - k) * (𝕢 (N : ℝ) (τ : ℂ) ^ k * F τ) := fun τ ↦ by
    have hqN : 𝕢 (N : ℝ) (τ : ℂ) ^ N = 𝕢 1 (τ : ℂ) := by
      simpa using TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) hN.ne' (τ : ℂ)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hqN]
  have hbdd1 : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * F τ) :=
    ((((qParam_tendsto_atImInfty hNR).pow (N * k - k)).mul hlimN).congr
      fun τ ↦ (hq_rel τ).symm).isBigO_one ℝ
  have hqhol : MDiff fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k :=
    ((Function.Periodic.differentiable_qParam.pow k).mdifferentiable).comp mdifferentiable_coe
  have han1 := analyticAt_cuspFunction_zero one_pos (by simpa using periodic_qParam_pow_mul hFper k)
    (hqhol.mul hFhol) hbdd1
  have heq : cuspFunction 1 F =ᶠ[𝓝[≠] 0]
      fun q ↦ (q ^ k)⁻¹ * cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * F τ) q := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos k F,
      self_mem_nhdsWithin] with q h₁ hq
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]
  exact ((analyticAt_id.pow k).meromorphicAt.inv.mul han1.meromorphicAt).congr heq.symm

private lemma meromorphicAt_nat_of_meromorphicAt_one {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfmer : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction (N : ℝ) f) 0 ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f).coeff 0 =
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcusp : cuspFunction (N : ℝ) f =ᶠ[𝓝[≠] 0] fun q ↦ cuspFunction 1 f (q ^ N) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNR
      (mem_ball_zero_iff.mp hqb) hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam (N : ℝ) q, him⟩
    have hq1 : 𝕢 1 (τ : ℂ) = q ^ N := by
      rw [← Function.Periodic.qParam_right_inv hNR.ne' hq0]
      simpa [τ] using (TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) hN.ne' (τ : ℂ)).symm
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
    have heq := (eq_cuspFunction τ one_ne_zero hfper).symm
    rw [hq1] at heq; exact heq
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt (g := cuspFunction 1 f)
  set G : ℂ → ℂ := cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * f τ)
  have hG_an : AnalyticAt ℂ G 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hfmer hk
  have hG_eq : cuspFunction 1 f =ᶠ[𝓝[≠] 0] fun q ↦ (q ^ k)⁻¹ * G q := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos k f,
      self_mem_nhdsWithin] with q h₁ hq
    change cuspFunction 1 f q = (q ^ k)⁻¹ * cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ k * f τ) q
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]
  have hpow_tend : Tendsto (fun q : ℂ ↦ q ^ N) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (congrArg 𝓝 (zero_pow hN.ne')),
        Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦
          pow_ne_zero N (Set.mem_compl_singleton_iff.mp hq)⟩
  have hcomp_eq : cuspFunction (N : ℝ) f =ᶠ[𝓝[≠] 0] fun q ↦ (q ^ (N * k))⁻¹ * G (q ^ N) := by
    filter_upwards [hcusp, hpow_tend.eventually hG_eq] with q h₁ h₂
    rw [h₁, h₂, ← pow_mul]
  have hmerN : MeromorphicAt (cuspFunction (N : ℝ) f) 0 :=
    ((analyticAt_id.pow (N * k)).meromorphicAt.inv.mul
      (hG_an.comp_of_eq (analyticAt_id.pow N) (zero_pow hN.ne')).meromorphicAt).congr
        hcomp_eq.symm
  refine ⟨hmerN, ?_⟩
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul (h := (1 : ℝ)) hfper hfmer ⟨N, hN⟩
  simp only [PNat.mk_coe, mul_one] at hexp
  rw [hexp]
  simpa using LaurentSeries.coeff_expand_mul (⟨N, hN⟩ : ℕ+)
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f) 0

private lemma slash_add_eq (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f + g) ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] γ + g ∣[(2 : ℤ)] γ :=
  SlashAction.add_slash (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ γ) f g

private lemma mdifferentiable_SL_slash {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff (f ∣[(2 : ℤ)] γ) :=
  hf.slash (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ γ)

private lemma slash_ST_pow (f : ℍ → ℂ) (r : ℕ) :
    f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ)) =
      fun τ : ℍ ↦ (f ∣[(2 : ℤ)] ModularGroup.S) ((r : ℝ) +ᵥ τ) := by
  ext τ; rw [SlashAction.slash_mul, SL_slash_T_zpow_apply]; simp

private lemma meromorphicAt_and_coeff_zero_sum_S_shifts {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfS : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ)
    (hfSmer : MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0) :
    ∀ m : ℕ,
      MeromorphicAt (cuspFunction (N : ℝ)
        (∑ r ∈ Finset.range m, f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ)))) 0 ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (∑ r ∈ Finset.range m, f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ)))).coeff 0 =
        (m : ℂ) * (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
          (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 := by
  have hgper : Function.Periodic ((f ∣[(2 : ℤ)] ModularGroup.S) ∘ ofComplex) (N : ℝ) :=
    UpperHalfPlane.periodic_comp_ofComplex hfS
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact (analyticAt_const (v := (0 : ℂ))).meromorphicAt.congr
        (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦ by
          simp [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)])
    · simp [TauCeti.UpperHalfPlane.laurentQExpansion_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨hmer_r, hc_r⟩ := meromorphicAt_and_coeff_zero_shift_vadd hN hgper hfSmer m
    rw [← slash_ST_pow f m] at hmer_r hc_r
    refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add ih.1 hmer_r, ?_⟩
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_add ih.1 hmer_r,
      HahnSeries.coeff_add, ih.2, hc_r]
    push_cast; ring

private lemma levelN_trace_coeff_zero {N : ℕ} (hN : 0 < N) {F : ℍ → ℂ}
    (hFhol : MDiff F) (hFS : F ∣[(2 : ℤ)] ModularGroup.S = F)
    (hFT : F ∣[(2 : ℤ)] ModularGroup.T = F)
    (hFmerN : MeromorphicAt (cuspFunction (N : ℝ) F) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) F).coeff 0 = 0 := by
  have hFper1 : Function.Periodic (F ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex ((SL_slash_T_eq_iff F).mp hFT)
  have hFmer1 : MeromorphicAt (cuspFunction 1 F) 0 :=
    meromorphicAt_one_of_meromorphicAt_nat hN hFhol hFper1 hFmerN
  rw [(meromorphicAt_nat_of_meromorphicAt_one hN hFper1 hFmer1).2]
  exact laurentQExpansion_coeff_zero_eq_zero_of_weight_two hFhol
    (SL_slash_forall_of_S_T hFS hFT) hFmer1

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, MDiff (g i)) : MDiff (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; exact mdifferentiable_const (c := (0 : ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma levelN_sumS_residue_zero {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} (hfhol : MDiff f)
    (hf1 : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ)
    (hfSN : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ)
    (hfmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hfSmer : MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0)
    (hFS : (f + ∑ r ∈ Finset.range N,
        f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ))) ∣[(2 : ℤ)] ModularGroup.S =
      f + ∑ r ∈ Finset.range N, f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ)))
    (hFT : (f + ∑ r ∈ Finset.range N,
        f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ))) ∣[(2 : ℤ)] ModularGroup.T =
      f + ∑ r ∈ Finset.range N, f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ))) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 +
      (N : ℂ) * (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0 := by
  have hFhol : MDiff (f + ∑ r ∈ Finset.range N,
      f ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T ^ (r : ℤ))) :=
    hfhol.add (mdifferentiable_finset_sum _ _ fun _ _ ↦ mdifferentiable_SL_slash hfhol _)
  have ⟨hfmerN, hfcN⟩ := meromorphicAt_nat_of_meromorphicAt_one hN
    (UpperHalfPlane.periodic_comp_ofComplex hf1) hfmer
  have ⟨hsmerN, hscN⟩ := meromorphicAt_and_coeff_zero_sum_S_shifts hN hfSN hfSmer N
  have hF0 := levelN_trace_coeff_zero hN hFhol hFS hFT
    (UpperHalfPlane.meromorphicAt_cuspFunction_add hfmerN hsmerN)
  rw [UpperHalfPlane.laurentQExpansion_add hfmerN hsmerN,
    HahnSeries.coeff_add, hfcN, hscN] at hF0; exact hF0

/-- **Weight-`2` residue-sum relation on $\Gamma_0(2)$**:
if `f` is holomorphic on `ℍ`, `1`-periodic at `∞`, `f ∣[2] S` is `2`-periodic at cusp `0`,
and both are meromorphic at `i∞`, then `[q^0] f + 2 * [s^0] (f ∣[2] S) = 0`. -/
theorem weight_two_residue_sum_level2 {f : ℍ → ℂ} (hfhol : MDiff f)
    (hf1 : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ)
    (hfS2 : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((2 : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ)
    (hfmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hfSmer : MeromorphicAt (cuspFunction 2 (f ∣[(2 : ℤ)] ModularGroup.S)) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 +
      2 * (TauCeti.UpperHalfPlane.laurentQExpansion 2
        (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0 := by
  set S := ModularGroup.S; set T := ModularGroup.T
  set V2i : SL(2, ℤ) := -(S * T ^ (2 : ℤ) * S)
  have hT : f ∣[(2 : ℤ)] T = f := (SL_slash_T_eq_iff f).mpr hf1
  have hV2i : f ∣[(2 : ℤ)] V2i = f := (SL_slash_V_and_inv_of_S_periodic hfS2).2
  set sumS : ℍ → ℂ := ∑ r ∈ Finset.range 2, f ∣[(2 : ℤ)] (S * T ^ (r : ℤ))
  have hsumS : sumS = f ∣[(2 : ℤ)] S + f ∣[(2 : ℤ)] (S * T) := by
    simp [sumS, Finset.sum_range_succ]
  have hFS : (f + sumS) ∣[(2 : ℤ)] S = f + sumS := by
    rw [hsumS, slash_add_eq, slash_add_eq]
    have h1 : (f ∣[(2 : ℤ)] S) ∣[(2 : ℤ)] S = f := by
      rw [← SlashAction.slash_mul, SL_S_mul_S, SL_slash_even_neg_one]
    have h2 : (f ∣[(2 : ℤ)] (S * T)) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T) := by
      have hm : (S * T) * S = V2i * ((-1 : SL(2, ℤ)) * (T * (S * T))) := SL2Z_mat_eq (by
        simp only [V2i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, hV2i, SlashAction.slash_mul,
        SL_slash_even_neg_one, SlashAction.slash_mul, hT]
    rw [h1, h2]; abel
  have hFT : (f + sumS) ∣[(2 : ℤ)] T = f + sumS := by
    rw [hsumS, slash_add_eq, slash_add_eq, hT, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
    have h2 : f ∣[(2 : ℤ)] (S * T * T) = f ∣[(2 : ℤ)] S := by
      have hm : S * T * T = V2i * S := SL2Z_mat_eq (by
        simp only [V2i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [hm, SlashAction.slash_mul, hV2i]
    rw [h2]; abel
  simpa using levelN_sumS_residue_zero (N := 2) (by omega) hfhol hf1 hfS2 hfmer
    (by simpa using hfSmer) hFS hFT

/-- **Weight-`2` residue-sum relation on $\Gamma_0(3)$**:
if `f` is holomorphic on `ℍ`, `1`-periodic at `∞`, `f ∣[2] S` is `3`-periodic at cusp `0`,
and both are meromorphic at `i∞`, then `[q^0] f + 3 * [s^0] (f ∣[2] S) = 0`. -/
theorem weight_two_residue_sum_level3 {f : ℍ → ℂ} (hfhol : MDiff f)
    (hf1 : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ)
    (hfS3 : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((3 : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ)
    (hfmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hfSmer : MeromorphicAt (cuspFunction 3 (f ∣[(2 : ℤ)] ModularGroup.S)) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 +
      3 * (TauCeti.UpperHalfPlane.laurentQExpansion 3
        (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0 := by
  set S := ModularGroup.S; set T := ModularGroup.T
  set V3 : SL(2, ℤ) := -(S * T ^ (-3 : ℤ) * S); set V3i : SL(2, ℤ) := -(S * T ^ (3 : ℤ) * S)
  have hT : f ∣[(2 : ℤ)] T = f := (SL_slash_T_eq_iff f).mpr hf1
  have hTinv : f ∣[(2 : ℤ)] T⁻¹ = f := SL_slash_inv_eq_self hT
  have ⟨hV3, hV3i⟩ : f ∣[(2 : ℤ)] V3 = f ∧ f ∣[(2 : ℤ)] V3i = f := by
    simpa [V3, V3i] using SL_slash_V_and_inv_of_S_periodic hfS3
  set sumS : ℍ → ℂ := ∑ r ∈ Finset.range 3, f ∣[(2 : ℤ)] (S * T ^ (r : ℤ))
  have hsumS :
      sumS = f ∣[(2 : ℤ)] S + f ∣[(2 : ℤ)] (S * T) + f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) := by
    simp [sumS, Finset.sum_range_succ]
  have hFS : (f + sumS) ∣[(2 : ℤ)] S = f + sumS := by
    rw [hsumS, slash_add_eq, slash_add_eq, slash_add_eq]
    have h1 : (f ∣[(2 : ℤ)] S) ∣[(2 : ℤ)] S = f := by
      rw [← SlashAction.slash_mul, SL_S_mul_S, SL_slash_even_neg_one]
    have h2 : (f ∣[(2 : ℤ)] (S * T)) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) := by
      have hm : (S * T) * S = T⁻¹ * (V3 * (S * T ^ (2 : ℤ))) := SL2Z_mat_eq (by
        simp only [V3, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_SL_T, coe_SL_T_inv,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, hTinv, SlashAction.slash_mul, hV3]
    have h3 : (f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ))) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T) := by
      have hm : (S * T ^ (2 : ℤ)) * S = (-1 : SL(2, ℤ)) * (V3i * (T * (S * T))) := SL2Z_mat_eq (by
        simp only [V3i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, SL_slash_even_neg_one,
        SlashAction.slash_mul, hV3i, SlashAction.slash_mul, hT]
    rw [h1, h2, h3]; abel
  have hFT : (f + sumS) ∣[(2 : ℤ)] T = f + sumS := by
    rw [hsumS, slash_add_eq, slash_add_eq, slash_add_eq, hT,
      ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
    have h2 : S * T * T = S * T ^ (2 : ℤ) := SL2Z_mat_eq (by
      simp only [S, T, coe_SL_mul, coe_SL_S, coe_SL_T, ModularGroup.coe_T_zpow]; decide)
    have h3 : f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ) * T) = f ∣[(2 : ℤ)] S := by
      have hm : S * T ^ (2 : ℤ) * T = V3i * S := SL2Z_mat_eq (by
        simp only [V3i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [hm, SlashAction.slash_mul, hV3i]
    rw [h2, h3]; abel
  simpa using levelN_sumS_residue_zero (N := 3) (by omega) hfhol hf1 hfS3 hfmer
    (by simpa using hfSmer) hFS hFT

/-- Cusp-$1/2$ scaling matrix $M_{1/2} = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ for
$\Gamma_0(4)$. -/
def cuspMatHalf : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

@[simp] theorem coe_cuspMatHalf : (cuspMatHalf : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by
  rw [cuspMatHalf]

/-- **Weight-`2` residue-sum relation on $\Gamma_0(4)$**:
if `f` is holomorphic on `ℍ`, `1`-periodic at `∞`, `f ∣[2] S` is `4`-periodic at cusp `0`,
and `f`, `f ∣[2] S`, and `f ∣[2] cuspMatHalf` are meromorphic at `i∞` (at periods `1`, `4`, `1`),
then `[q^0] f + 4 * [s^0] (f ∣[2] S) + [q^0] (f ∣[2] cuspMatHalf) = 0`. -/
theorem weight_two_residue_sum_level4 {f : ℍ → ℂ} (hfhol : MDiff f)
    (hf1 : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ)
    (hfS4 : ∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((4 : ℝ) +ᵥ τ) =
      (f ∣[(2 : ℤ)] ModularGroup.S) τ)
    (hfmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hfSmer : MeromorphicAt (cuspFunction 4 (f ∣[(2 : ℤ)] ModularGroup.S)) 0)
    (hfMmer : MeromorphicAt (cuspFunction 1 (f ∣[(2 : ℤ)] cuspMatHalf)) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 +
      4 * (TauCeti.UpperHalfPlane.laurentQExpansion 4 (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 +
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (f ∣[(2 : ℤ)] cuspMatHalf)).coeff 0 = 0 := by
  set S := ModularGroup.S; set T := ModularGroup.T; set M := cuspMatHalf
  set V4 : SL(2, ℤ) := -(S * T ^ (-4 : ℤ) * S); set V4i : SL(2, ℤ) := -(S * T ^ (4 : ℤ) * S)
  have hT : f ∣[(2 : ℤ)] T = f := (SL_slash_T_eq_iff f).mpr hf1
  have hTinv : f ∣[(2 : ℤ)] T⁻¹ = f := SL_slash_inv_eq_self hT
  have ⟨hV4, hV4i⟩ : f ∣[(2 : ℤ)] V4 = f ∧ f ∣[(2 : ℤ)] V4i = f := by
    simpa [V4, V4i] using SL_slash_V_and_inv_of_S_periodic hfS4
  have hMT : (f ∣[(2 : ℤ)] M) ∣[(2 : ℤ)] T = f ∣[(2 : ℤ)] M := by
    have hm : M * T = (-1 : SL(2, ℤ)) * (V4 * (T⁻¹ * M)) := SL2Z_mat_eq (by
      simp only [M, V4, S, T, coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S, coe_SL_T,
        coe_SL_T_inv, coe_cuspMatHalf, ModularGroup.coe_T_zpow]; decide)
    rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, SL_slash_even_neg_one,
      SlashAction.slash_mul, hV4, SlashAction.slash_mul, hTinv]
  set sumS : ℍ → ℂ := ∑ r ∈ Finset.range 4, f ∣[(2 : ℤ)] (S * T ^ (r : ℤ))
  set F : ℍ → ℂ := f + sumS + f ∣[(2 : ℤ)] M
  have hsumS_eq : sumS =
      f ∣[(2 : ℤ)] S + f ∣[(2 : ℤ)] (S * T) + f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) +
        f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ)) := by simp [sumS, Finset.sum_range_succ]
  have hFS : F ∣[(2 : ℤ)] S = F := by
    rw [show F = f + (f ∣[(2 : ℤ)] S + f ∣[(2 : ℤ)] (S * T) + f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) +
        f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ))) + f ∣[(2 : ℤ)] M by rw [← hsumS_eq],
      slash_add_eq, slash_add_eq, slash_add_eq, slash_add_eq, slash_add_eq]
    have h1 : (f ∣[(2 : ℤ)] S) ∣[(2 : ℤ)] S = f := by
      rw [← SlashAction.slash_mul, SL_S_mul_S, SL_slash_even_neg_one]
    have h2 : (f ∣[(2 : ℤ)] (S * T)) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ)) := by
      have hm : (S * T) * S = T⁻¹ * (V4 * (S * T ^ (3 : ℤ))) := SL2Z_mat_eq (by
        simp only [V4, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_SL_T, coe_SL_T_inv,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, hTinv, SlashAction.slash_mul, hV4]
    have h3 : (f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ))) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] M := by
      have hm : (S * T ^ (2 : ℤ)) * S = (-1 : SL(2, ℤ)) * (V4i * M) := SL2Z_mat_eq (by
        simp only [M, V4i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S, coe_cuspMatHalf,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, SL_slash_even_neg_one,
        SlashAction.slash_mul, hV4i]
    have h4 : (f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ))) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T) := by
      have hm : (S * T ^ (3 : ℤ)) * S = (-1 : SL(2, ℤ)) * (V4i * (T * (S * T))) := SL2Z_mat_eq (by
        simp only [V4i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_one, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, SL_slash_even_neg_one,
        SlashAction.slash_mul, hV4i, SlashAction.slash_mul, hT]
    have h5 : (f ∣[(2 : ℤ)] M) ∣[(2 : ℤ)] S = f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) := by
      have hm : M * S = V4 * (S * T ^ (2 : ℤ)) := SL2Z_mat_eq (by
        simp only [M, V4, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_cuspMatHalf,
          ModularGroup.coe_T_zpow]; decide)
      rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, hV4]
    rw [h1, h2, h3, h4, h5]; abel
  have hFT : F ∣[(2 : ℤ)] T = F := by
    rw [show F = f + (f ∣[(2 : ℤ)] S + f ∣[(2 : ℤ)] (S * T) + f ∣[(2 : ℤ)] (S * T ^ (2 : ℤ)) +
        f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ))) + f ∣[(2 : ℤ)] M by rw [← hsumS_eq],
      slash_add_eq, slash_add_eq, slash_add_eq, slash_add_eq, slash_add_eq, hT, hMT,
      ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← SlashAction.slash_mul,
      ← SlashAction.slash_mul]
    have h2 : S * T * T = S * T ^ (2 : ℤ) := SL2Z_mat_eq (by
      simp only [S, T, coe_SL_mul, coe_SL_S, coe_SL_T, ModularGroup.coe_T_zpow]; decide)
    have h3 : S * T ^ (2 : ℤ) * T = S * T ^ (3 : ℤ) := SL2Z_mat_eq (by
      simp only [S, T, coe_SL_mul, coe_SL_S, coe_SL_T, ModularGroup.coe_T_zpow]; decide)
    have h4 : f ∣[(2 : ℤ)] (S * T ^ (3 : ℤ) * T) = f ∣[(2 : ℤ)] S := by
      have hm : S * T ^ (3 : ℤ) * T = V4i * S := SL2Z_mat_eq (by
        simp only [V4i, S, T, coe_SL_mul, coe_SL_neg, coe_SL_S, coe_SL_T,
          ModularGroup.coe_T_zpow]; decide)
      rw [hm, SlashAction.slash_mul, hV4i]
    rw [h2, h3, h4]; abel
  have hFhol : MDiff F :=
    (hfhol.add (mdifferentiable_finset_sum _ _ fun _ _ ↦ mdifferentiable_SL_slash hfhol _)).add
      (mdifferentiable_SL_slash hfhol M)
  have ⟨hfmer4, hfc4⟩ := meromorphicAt_nat_of_meromorphicAt_one (N := 4) (by omega)
    (UpperHalfPlane.periodic_comp_ofComplex hf1) hfmer
  have ⟨hMmer4, hMc4⟩ := meromorphicAt_nat_of_meromorphicAt_one (N := 4) (by omega)
    (UpperHalfPlane.periodic_comp_ofComplex ((SL_slash_T_eq_iff _).mp hMT)) hfMmer
  have ⟨hsmer4, hsc4⟩ := meromorphicAt_and_coeff_zero_sum_S_shifts (N := 4) (by omega) hfS4
    (by simpa using hfSmer) 4
  have h12 := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hfmer4 hsmer4
  have hF0 := levelN_trace_coeff_zero (N := 4) (by omega) hFhol hFS hFT
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add h12 hMmer4)
  simp only [Nat.cast_ofNat] at hF0 hfc4 hMc4 hsc4 hfmer4 hMmer4 hsmer4 h12
  rw [show F = f + sumS + f ∣[(2 : ℤ)] M from rfl,
    TauCeti.UpperHalfPlane.laurentQExpansion_add h12 hMmer4,
    TauCeti.UpperHalfPlane.laurentQExpansion_add hfmer4 hsmer4,
    HahnSeries.coeff_add, HahnSeries.coeff_add, hfc4, hMc4, hsc4] at hF0; exact hF0

end CongruenceResidues

/-! ### 3. Power-Series Bridge, Euler Products, and Eisenstein Building Blocks -/

section PowerSeriesAndBuildingBlocks

/-- Coerce an integral formal power series `P : ℤ⟦X⟧` into `LaurentSeries ℂ`. -/
noncomputable def intSeriesToLaurent (P : ℤ⟦X⟧) : LaurentSeries ℂ :=
  ((P.map (Int.castRingHom ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

theorem intSeriesToLaurent_def (P : ℤ⟦X⟧) :
    intSeriesToLaurent P =
      ((P.map (Int.castRingHom ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by rfl
@[simp] theorem intSeriesToLaurent_zero : intSeriesToLaurent 0 = 0 := by simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_one : intSeriesToLaurent 1 = 1 := by simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_add (P Q : ℤ⟦X⟧) :
    intSeriesToLaurent (P + Q) = intSeriesToLaurent P + intSeriesToLaurent Q := by
  simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_sub (P Q : ℤ⟦X⟧) :
    intSeriesToLaurent (P - Q) = intSeriesToLaurent P - intSeriesToLaurent Q := by
  simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_neg (P : ℤ⟦X⟧) :
    intSeriesToLaurent (-P) = -intSeriesToLaurent P := by simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_mul (P Q : ℤ⟦X⟧) :
    intSeriesToLaurent (P * Q) = intSeriesToLaurent P * intSeriesToLaurent Q := by
  simp [intSeriesToLaurent]
@[simp] theorem intSeriesToLaurent_pow (P : ℤ⟦X⟧) (n : ℕ) :
    intSeriesToLaurent (P ^ n) = intSeriesToLaurent P ^ n := by simp [intSeriesToLaurent]
@[simp] theorem coeff_intSeriesToLaurent_nat (P : ℤ⟦X⟧) (n : ℕ) :
    (intSeriesToLaurent P).coeff (n : ℤ) = (P.coeff n : ℂ) := by
  simp [intSeriesToLaurent, LaurentSeries.coeff_coe_powerSeries]

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball 0 r) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => simpa [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_ball {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hF : ∀ N, DifferentiableOn ℂ (F N) (Metric.ball 0 r))
    (ht : TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 r)) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N ↦ iteratedDeriv m (F N)) (iteratedDeriv m f)
      atTop (Metric.ball 0 r) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using ht
  | succ m ih =>
    simpa [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall fun N ↦ differentiableOn_iteratedDeriv_ball (hF N) m)
        Metric.isOpen_ball

private lemma analyticAt_tsum_pow_of_summable {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n) :
    AnalyticAt ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n * q ^ n) 0 ∧
      ∀ n : ℕ,
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ ∑' k : ℕ, a k * q ^ k) 0 = a n := by
  let F : ℕ → ℂ → ℂ := fun N q ↦ ∑ k ∈ Finset.range N, a k * q ^ k
  let g : ℂ → ℂ := fun q ↦ ∑' k : ℕ, a k * q ^ k
  have hFdiff : ∀ N, DifferentiableOn ℂ (F N) (Metric.ball 0 r) := fun N ↦
    DifferentiableOn.fun_sum fun k _ ↦ by fun_prop
  have hunif : TendstoUniformlyOn F g atTop (Metric.ball 0 r) :=
    tendstoUniformlyOn_tsum_nat hsum fun k q hq ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le k) (norm_nonneg _)
  have hloc := hunif.tendstoLocallyUniformlyOn
  have hgdiff := hloc.differentiableOn (Eventually.of_forall hFdiff) Metric.isOpen_ball
  refine ⟨hgdiff.analyticAt (Metric.ball_mem_nhds 0 hr), fun n ↦ ?_⟩
  have hderiv := (tendstoLocallyUniformlyOn_iteratedDeriv_ball hFdiff hloc n).tendsto_at
    (Metric.mem_ball_self hr)
  have hconst : ∀ᶠ N : ℕ in atTop, iteratedDeriv n (F N) 0 = (n.factorial : ℂ) * a n := by
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
    rw [show F N = fun q ↦ ∑ k ∈ Finset.range N, a k * q ^ k from rfl,
      iteratedDeriv_fun_sum fun k _ ↦ by fun_prop]
    have hterm : ∀ k : ℕ, iteratedDeriv n (fun q : ℂ ↦ a k * q ^ k) 0 =
        if n = k then (n.factorial : ℂ) * a n else 0 := fun k ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with h <;> simp [h, mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq _ n, ite_eq_left (Finset.mem_range.mpr (by omega))]
  have heq := tendsto_nhds_unique hderiv
    (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- If `f τ = ∑' n, a n * 𝕢 h τ ^ n` for all sufficiently high `τ : ℍ`, then `cuspFunction h f`
is meromorphic at `0` and its Laurent `q`-expansion equals `PowerSeries.mk a`. -/
theorem meromorphicAt_and_laurentQExpansion_of_hasSum_qParam {h : ℝ} (hh : 0 < h)
    {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hsum : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n : ℕ ↦ a n * 𝕢 h (τ : ℂ) ^ n) (f τ)) :
    MeromorphicAt (cuspFunction h f) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h f =
        ((PowerSeries.mk a : PowerSeries ℂ) : LaurentSeries ℂ) := by
  obtain ⟨τ₀, hτ₀⟩ := hsum.exists
  set q₀ : ℂ := 𝕢 h (τ₀ : ℂ)
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)
  set r : ℝ := ‖q₀‖ / 2
  have hr_pos : 0 < r := by positivity
  have hsummable_r : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := by
    have hbd : ∀ᶠ n : ℕ in cofinite, ‖a n * q₀ ^ n‖ ≤ 1 := by
      have ht := hτ₀.summable.tendsto_cofinite_zero.norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (hbd.mono fun n hn ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show r = ‖q₀‖ * (1 / 2 : ℝ) by ring, mul_pow,
      ← mul_assoc, ← norm_pow, ← norm_mul]
    calc ‖a n * q₀ ^ n‖ * (1 / 2 : ℝ) ^ n ≤ 1 * (1 / 2 : ℝ) ^ n := by gcongr
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  set g : ℂ → ℂ := fun q ↦ ∑' n : ℕ, a n * q ^ n
  obtain ⟨hg_an, hg_deriv⟩ := analyticAt_tsum_pow_of_summable hr_pos hsummable_r
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0] g := by
    have htend : Tendsto (fun q : ℂ ↦ ofComplex (Function.Periodic.invQParam h q))
        (𝓝[≠] 0) atImInfty :=
      UpperHalfPlane.tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto hh)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos),
      htend.eventually hsum] with q hq hqb hqsum
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
      (mem_ball_zero_iff.mp hqb) hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0]
    have hqinv : 𝕢 h (ofComplex (Function.Periodic.invQParam h q) : ℂ) = q := by
      rw [ofComplex_apply_of_im_pos him]; exact Function.Periodic.qParam_right_inv hh.ne' hq0
    rw [← hqsum.tsum_eq]
    exact tsum_congr fun n ↦ by rw [hqinv]
  have hmer : MeromorphicAt (cuspFunction h f) 0 := hg_an.meromorphicAt.congr heq.symm
  refine ⟨hmer, ?_⟩
  set f_g : ℍ → ℂ := fun τ ↦ g (𝕢 h (τ : ℂ))
  have hfg_eq : cuspFunction h f_g =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
      (mem_ball_zero_iff.mp hqb) hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him]
    simp only [f_g, Function.Periodic.qParam_right_inv hh.ne' hq0]
  have hfg_nhds : cuspFunction h f_g =ᶠ[𝓝 0] g :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hfg_eq hg_an.continuousAt
  have hfg_an : AnalyticAt ℂ (cuspFunction h f_g) 0 := hg_an.congr hfg_nhds.symm
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_congr (heq.trans hfg_eq.symm),
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hfg_an]
  congr 1; ext n
  rw [UpperHalfPlane.qExpansion_coeff, hfg_nhds.iteratedDeriv_eq, PowerSeries.coeff_mk]
  simpa [smul_eq_mul] using hg_deriv n

/-- If `𝕢 h τ ^ K * f τ = ∑' n, a n * 𝕢 h τ ^ n` for high `τ : ℍ`, then `f` is meromorphic at
`i∞` and its Laurent `q`-expansion is `q^{-K} * PowerSeries.mk a`. -/
theorem meromorphicAt_and_laurentQExpansion_of_shifted_hasSum {h : ℝ} (hh : 0 < h) (K : ℕ)
    {a : ℕ → ℂ} {f : ℍ → ℂ}
    (hsum : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℕ ↦ a n * 𝕢 h (τ : ℂ) ^ n) (𝕢 h (τ : ℂ) ^ K * f τ)) :
    MeromorphicAt (cuspFunction h f) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h f =
        HahnSeries.single (-(K : ℤ)) 1 *
          ((PowerSeries.mk a : PowerSeries ℂ) : LaurentSeries ℂ) := by
  obtain ⟨hmer_tw, hlexp_tw⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam hh hsum
  have htw := TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hh K f
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0]
      fun q ↦ (q ^ K)⁻¹ * cuspFunction h (fun τ ↦ 𝕢 h (τ : ℂ) ^ K * f τ) q := by
    filter_upwards [htw, self_mem_nhdsWithin] with q h₁ hq
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero K (Set.mem_compl_singleton_iff.mp hq))]
  have hmer : MeromorphicAt (cuspFunction h f) 0 :=
    ((analyticAt_id.pow K).meromorphicAt.inv.mul hmer_tw).congr heq.symm
  refine ⟨hmer, ?_⟩
  have hqpow_an : AnalyticAt ℂ (cuspFunction h (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ K)) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow h K
  have hmul := TauCeti.UpperHalfPlane.laurentQExpansion_mul hqpow_an.meromorphicAt hmer
  have hqpow_exp : TauCeti.UpperHalfPlane.laurentQExpansion h (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ K) =
      HahnSeries.single (K : ℤ) 1 := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hqpow_an,
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow hh K, HahnSeries.ofPowerSeries_X_pow]
  have hfun : (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ K) * f = fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ K * f τ := rfl
  rw [hfun, hlexp_tw, hqpow_exp] at hmul
  calc TauCeti.UpperHalfPlane.laurentQExpansion h f
      = HahnSeries.single (-(K : ℤ)) 1 *
          (HahnSeries.single (K : ℤ) 1 * TauCeti.UpperHalfPlane.laurentQExpansion h f) := by
            rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
              HahnSeries.single_zero_one, one_mul]
    _ = HahnSeries.single (-(K : ℤ)) 1 *
          ((PowerSeries.mk a : PowerSeries ℂ) : LaurentSeries ℂ) := by rw [← hmul]

private lemma hasSum_eulerProd_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (svPhiSeries.coeff n : ℂ) * q ^ n) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  let eulerBall : ℂ → ℂ := fun z ↦ ∏' n : ℕ, (1 - z ^ (n + 1))
  have hdiff : DifferentiableOn ℂ eulerBall (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow
  have hcoeff : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k eulerBall 0 =
      (svPhiSeries.coeff k : ℂ) := by
    intro k
    have hrange : Tendsto Finset.range atTop (atTop : Filter (Finset ℕ)) :=
      Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun n hn x hx ↦
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
    have ht : TendstoLocallyUniformlyOn (fun N z ↦ ∏ i ∈ Finset.range N, (1 - z ^ (i + 1)))
        eulerBall atTop (Metric.ball 0 1) := fun u hu x hx ↦ by
      obtain ⟨t, ht', h⟩ :=
        ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn u hu x hx
      exact ⟨t, ht', hrange.eventually h⟩
    have hdiffN : ∀ N : ℕ,
        DifferentiableOn ℂ (fun z : ℂ ↦ ∏ i ∈ Finset.range N, (1 - z ^ (i + 1)))
          (Metric.ball 0 1) := fun N ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦ by fun_prop)
    have hderiv := (tendstoLocallyUniformlyOn_iteratedDeriv_ball hdiffN ht k).tendsto_at
      (Metric.mem_ball_self zero_lt_one)
    have hconst : ∀ᶠ N : ℕ in atTop,
        iteratedDeriv k (fun z : ℂ ↦ ∏ i ∈ Finset.range N, (1 - z ^ (i + 1))) 0 =
          (k.factorial : ℂ) * (svPhiSeries.coeff k : ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      set P : Polynomial ℤ := ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))
      set Q : Polynomial ℂ := P.map (Int.castRingHom ℂ)
      have hpoly : (fun z : ℂ ↦ ∏ i ∈ Finset.range N, (1 - z ^ (i + 1))) =
          fun z : ℂ ↦ Q.eval z := by
        funext z; simp [Q, P, Polynomial.map_prod, Polynomial.eval_prod]
      have heval : (fun z : ℂ ↦ Q.eval z) =
          fun z : ℂ ↦ ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r * z ^ r := by
        funext z; rw [Polynomial.eval_eq_sum_range]
      rw [hpoly, heval, iteratedDeriv_fun_sum (fun r _ ↦ by fun_prop)]
      have hterm : ∀ r : ℕ, iteratedDeriv k (fun z : ℂ ↦ Q.coeff r * z ^ r) 0 =
          if k = r then (k.factorial : ℂ) * Q.coeff k else 0 := fun r ↦ by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        split_ifs with h
        · subst h; ring
        · simp
      simp_rw [hterm]
      have hP_coeff : P.coeff k = svPhiSeries.coeff k := by
        rw [coeff_svPhiSeries_eq_prod hN]
        have hcoe : (P : ℤ⟦X⟧) =
            ∏ i ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) := by
          change Polynomial.coeToPowerSeries.ringHom P = _
          simp [P, map_prod]
        rw [← hcoe, Polynomial.coeff_coe]
      by_cases hk : k ∈ Finset.range (Q.natDegree + 1)
      · rw [Finset.sum_ite_eq _ k, ite_eq_left hk, Polynomial.coeff_map, eq_intCast, hP_coeff]
      · rw [Finset.sum_ite_eq _ k, ite_eq_right hk]
        have h0 : Q.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hk)
        rw [Polynomial.coeff_map, eq_intCast, hP_coeff] at h0
        rw [h0, mul_zero]
    have heq := tendsto_nhds_unique hderiv
      (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
    rw [heq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  have htaylor := Complex.hasSum_taylorSeries_on_ball hdiff (mem_ball_zero_iff.mpr hq)
  refine htaylor.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul, ← mul_assoc, hcoeff n, mul_comm (q ^ n)]

/-- Laurent `q`-expansion of the scaled Euler product `∏' n, (1 - 𝕢 h τ ^ (k * (n + 1)))`. -/
theorem meromorphicAt_and_laurentQExpansion_eulerProd {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    MeromorphicAt (cuspFunction h (fun τ : ℍ ↦ ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1))))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h
        (fun τ : ℍ ↦ ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1)))) =
        intSeriesToLaurent (svSubPow k svPhiSeries) := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ ((svSubPow k svPhiSeries).coeff n : ℂ) * 𝕢 h (τ : ℂ) ^ n)
        (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1)))) := fun τ ↦ by
    have hqn : ‖𝕢 h (τ : ℂ)‖ < 1 := by
      rw [Function.Periodic.qParam, Complex.norm_exp, Real.exp_lt_one_iff]
      have hre : (2 * π * Complex.I * (τ : ℂ) / (h : ℂ)).re = -(2 * π * τ.im / h) := by
        rw [Complex.div_ofReal_re]; simp [Complex.mul_re]; ring
      rw [hre]
      have : 0 < 2 * π * τ.im / h := by have := τ.im_pos; positivity
      linarith
    have hqkn : ‖𝕢 h (τ : ℂ) ^ k‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqn (by omega)
    have h1 := hasSum_eulerProd_of_norm_lt_one hqkn
    have h2 : (∏' n : ℕ, (1 - (𝕢 h (τ : ℂ) ^ k) ^ (n + 1))) =
        ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1))) :=
      tprod_congr fun n ↦ by rw [← pow_mul]
    rw [h2] at h1
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (by omega : k ≠ 0)) ?_).mp ?_
    · intro n hn
      have hnd : ¬ k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp [coeff_svSubPow, hnd]
    · refine h1.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, coeff_svSubPow, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left m (by omega : 0 < k), pow_mul]
  obtain ⟨hmer, hlexp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam hh
    (Eventually.of_forall hsum)
  refine ⟨hmer, hlexp.trans ?_⟩
  congr 1; ext n; simp

/-- Laurent `q`-expansion of the inverse scaled Euler product
`(∏' n, (1 - 𝕢 h τ ^ (k * (n + 1))))⁻¹`. -/
theorem meromorphicAt_and_laurentQExpansion_eulerProd_inv {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hk : 1 ≤ k) :
    MeromorphicAt
        (cuspFunction h (fun τ : ℍ ↦ (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1))))⁻¹)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion h
        (fun τ : ℍ ↦ (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1))))⁻¹) =
        intSeriesToLaurent (svSubPow k svPartSeries) := by
  obtain ⟨hmer, hlexp⟩ := meromorphicAt_and_laurentQExpansion_eulerProd hh hk
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hmer, ?_⟩
  change TauCeti.UpperHalfPlane.laurentQExpansion h
    (fun τ : ℍ ↦ ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k * (n + 1))))⁻¹ = _
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv hmer, hlexp]
  exact inv_eq_of_mul_eq_one_right
    (by rw [← intSeriesToLaurent_mul, svSubPow_svPhiSeries_mul_svPartSeries hk,
      intSeriesToLaurent_one])

/-- Positive integer scaling `τ ↦ k * τ` on `ℍ`. -/
noncomputable def scaleH (k : ℕ) (hk : 0 < k) (τ : ℍ) : ℍ :=
  ⟨(k : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hk : (0 : ℝ) < (k : ℝ)) τ.im_pos⟩

/-- Positive integer division `τ ↦ τ / k` on `ℍ`. -/
noncomputable def divH (k : ℕ) (hk : 0 < k) (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / (k : ℂ), by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    exact div_pos τ.im_pos (Nat.cast_pos.mpr hk)⟩

@[simp] theorem coe_scaleH (k : ℕ) (hk : 0 < k) (τ : ℍ) :
    ((scaleH k hk τ : ℍ) : ℂ) = (k : ℂ) * (τ : ℂ) := by rw [scaleH]
@[simp] theorem coe_divH (k : ℕ) (hk : 0 < k) (τ : ℍ) :
    ((divH k hk τ : ℍ) : ℂ) = (τ : ℂ) / (k : ℂ) := by rw [divH]

private lemma mdifferentiable_scaleH_E2 (k : ℕ) (hk : 0 < k) :
    MDiff (fun τ : ℍ ↦ EisensteinSeries.E2 (scaleH k hk τ)) := by
  have hE := UpperHalfPlane.mdifferentiable_iff.mp _root_.E2_mdifferentiable
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hmap : Set.MapsTo (fun z : ℂ ↦ (k : ℂ) * z) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz; change 0 < ((k : ℂ) * z).im
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr hk) hz
  refine (hE.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmap).congr fun z hz ↦ ?_
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
    UpperHalfPlane.ofComplex_apply_of_im_pos (hmap hz)]
  exact congrArg EisensteinSeries.E2 (UpperHalfPlane.ext (by rw [coe_scaleH]))

/-- `S`-transformation of `EisensteinSeries.E2`:
`(E2 ∣[2] S) τ = E2 τ + 6 / (π * I * τ)`. -/
theorem E2_S_slash_apply (τ : ℍ) :
    (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) τ =
      EisensteinSeries.E2 τ + 6 / (π * Complex.I * (τ : ℂ)) := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) τ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S, riemannZeta_two] at h
  rw [h]
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hterm : 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * (π : ℂ) * Complex.I / (τ : ℂ)) =
      -(6 / ((π : ℂ) * Complex.I * (τ : ℂ))) := by
    calc 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * (π : ℂ) * Complex.I / (τ : ℂ))
        = 6 * Complex.I / ((π : ℂ) * (τ : ℂ)) := by field_simp [hτ, hpi]
      _ = -(6 / ((π : ℂ) * Complex.I * (τ : ℂ))) := by
            field_simp [hτ, hpi, Complex.I_ne_zero]; linear_combination Complex.I_sq
  rw [hterm, sub_neg_eq_add]

private lemma E2_S_smul_eq (τ : ℍ) :
    EisensteinSeries.E2 (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * EisensteinSeries.E2 τ + 6 * (τ : ℂ) / (π * Complex.I) := by
  have h := congrArg (· * (τ : ℂ) ^ 2) (E2_S_slash_apply τ)
  have hden : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.S]
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ModularForm.SL_slash_apply, hden, zpow_neg, zpow_ofNat, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hτ), mul_one] at h
  rw [h]; field_simp [hτ, hpi, Complex.I_ne_zero]

private lemma E2_vadd_one (τ : ℍ) : EisensteinSeries.E2 ((1 : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
  rw [← UpperHalfPlane.modular_T_smul]; exact EisensteinSeries.E2_T_smul τ
private lemma E2_vadd_nat (k : ℕ) (τ : ℍ) :
    EisensteinSeries.E2 ((k : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_comm, add_vadd, E2_vadd_one, ih]

/-- Laurent `q`-expansion of `E2` at period `1` (`svE2Series`). -/
theorem meromorphicAt_and_laurentQExpansion_E2 :
    MeromorphicAt (cuspFunction 1 EisensteinSeries.E2) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 EisensteinSeries.E2 =
        intSeriesToLaurent svE2Series := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (svE2Series.coeff n : ℂ) * 𝕢 1 (τ : ℂ) ^ n) (EisensteinSeries.E2 τ) :=
    fun τ ↦ (EisensteinSeries.hasSum_qExpansion_E2 (z := τ)).congr_fun fun n ↦ by
      simp only [coeff_svE2Series, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        smul_eq_mul]
      split_ifs; · simp
      · push_cast [ArithmeticFunction.sigma_apply]; ring_nf
  obtain ⟨hmer, hlexp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam one_pos
    (Eventually.of_forall hsum)
  exact ⟨hmer, hlexp.trans (by congr 1; ext n; simp)⟩

/-- Laurent `q`-expansion of `E2` at period `2` is `svSubPow 2 svE2Series`. -/
theorem meromorphicAt_and_laurentQExpansion_E2_period2 :
    MeromorphicAt (cuspFunction 2 EisensteinSeries.E2) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 2 EisensteinSeries.E2 =
        intSeriesToLaurent (svSubPow 2 svE2Series) := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ ((svSubPow 2 svE2Series).coeff n : ℂ) * 𝕢 2 (τ : ℂ) ^ n)
        (EisensteinSeries.E2 τ) := fun τ ↦ by
    have hq : Complex.exp (2 * π * Complex.I * (τ : ℂ)) = 𝕢 2 (τ : ℂ) ^ 2 := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) ?_).mp ?_
    · intro n hn; have hnd : ¬ 2 ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩; simp [coeff_svSubPow, hnd]
    · refine (EisensteinSeries.hasSum_qExpansion_E2 (z := τ)).congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, coeff_svSubPow, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left m (by omega : 0 < 2), coeff_svE2Series, smul_eq_mul, hq, ← pow_mul]
      split_ifs; · simp
      · push_cast [ArithmeticFunction.sigma_apply]; ring_nf
  obtain ⟨hmer, hlexp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam (by norm_num)
    (Eventually.of_forall hsum)
  exact ⟨hmer, hlexp.trans (by congr 1; ext n; simp)⟩

private lemma divisor_sum_sub_mul_eq_filter {t n : ℕ} (ht : 1 ≤ t) :
    (∑ d ∈ n.divisors, (d : ℤ)) -
        (if t ∣ n then (t : ℤ) * ∑ d ∈ (n / t).divisors, (d : ℤ) else 0) =
      ∑ d ∈ n.divisors.filter (fun d ↦ ¬ t ∣ d), (d : ℤ) := by
  rw [← (Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ t ∣ d) (fun d ↦ (d : ℤ)))]
  suffices h : (∑ d ∈ n.divisors.filter (fun d ↦ t ∣ d), (d : ℤ)) =
      if t ∣ n then (t : ℤ) * ∑ d ∈ (n / t).divisors, (d : ℤ) else 0 by omega
  by_cases htn : t ∣ n
  · rw [ite_eq_left htn, Finset.mul_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · symm
      refine Finset.sum_of_injOn (fun d ↦ t * d)
        (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h) (fun d hd ↦ ?_)
        (fun d hd hnot ↦ ?_) (fun d _ ↦ by push_cast; ring)
      · rw [Finset.mem_coe, Nat.mem_divisors] at hd
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        obtain ⟨q, hq⟩ := hd.1
        exact ⟨⟨⟨q, by dsimp; rw [mul_assoc, ← hq, Nat.mul_div_cancel' htn]⟩, hn0.ne'⟩,
          dvd_mul_right t d⟩
      · exfalso; apply hnot
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨d', rfl⟩ := hd.2
        refine ⟨d', Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, ?_⟩), rfl⟩
        · obtain ⟨q, hq⟩ := hd.1.1
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (by omega : 0 < t)
            (by rw [Nat.mul_div_cancel' htn, hq, mul_assoc])⟩
        · intro hz; have : t * (n / t) = 0 := by rw [hz, mul_zero]
          rw [Nat.mul_div_cancel' htn] at this; exact hn0.ne' this
  · rw [ite_eq_right htn]
    exact Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.mem_filter, Nat.mem_divisors] at hd; exact absurd (hd.2.trans hd.1.1) htn

/-- Normalized level-$t$ weight-$2$ Eisenstein series
$E_2^{(t)}(\tau) = (t E_2(t\tau) - E_2(\tau)) / (t - 1)$ for $t \ge 2$. -/
noncomputable def svFormE2Level (t : ℕ) (ht : 2 ≤ t) (τ : ℍ) : ℂ :=
  ((t : ℂ) * EisensteinSeries.E2 (scaleH t (by omega) τ) - EisensteinSeries.E2 τ) / ((t : ℂ) - 1)
theorem svFormE2Level_def (t : ℕ) (ht : 2 ≤ t) (τ : ℍ) :
    svFormE2Level t ht τ =
      ((t : ℂ) * EisensteinSeries.E2 (scaleH t (by omega) τ) - EisensteinSeries.E2 τ) /
        ((t : ℂ) - 1) := by rw [svFormE2Level]
theorem mdifferentiable_svFormE2Level (t : ℕ) (ht : 2 ≤ t) : MDiff (svFormE2Level t ht) :=
  ((mdifferentiable_const.mul (mdifferentiable_scaleH_E2 t (by omega))).sub
    _root_.E2_mdifferentiable).div mdifferentiable_const fun _ ↦
      sub_ne_zero.mpr (by exact_mod_cast (show 1 < t by omega).ne')
theorem svFormE2Level_vadd_one (t : ℕ) (ht : 2 ≤ t) (τ : ℍ) :
    svFormE2Level t ht ((1 : ℝ) +ᵥ τ) = svFormE2Level t ht τ := by
  have hs : scaleH t (by omega) ((1 : ℝ) +ᵥ τ) = (t : ℝ) +ᵥ scaleH t (by omega) τ := by
    ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [svFormE2Level_def, svFormE2Level_def, hs, E2_vadd_nat t, E2_vadd_one]

theorem svFormE2Level_S_slash (t : ℕ) (ht : 2 ≤ t) (τ : ℍ) :
    (svFormE2Level t ht ∣[(2 : ℤ)] ModularGroup.S) τ =
      -(t : ℂ)⁻¹ * svFormE2Level t ht (divH t (by omega) τ) := by
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < t by omega).ne')
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.S]
  have hscaleS : scaleH t (by omega) (ModularGroup.S • τ) =
      ModularGroup.S • divH t (by omega) τ := by
    ext; simp only [coe_scaleH, coe_divH, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    field_simp [hτ, htC]
  have hscale_div : scaleH t (by omega) (divH t (by omega) τ) = τ := by
    ext; simp [mul_div_cancel₀ _ htC]
  rw [ModularForm.SL_slash_apply, svFormE2Level_def, svFormE2Level_def, hden, hscaleS,
    hscale_div, E2_S_smul_eq τ, E2_S_smul_eq (divH t (by omega) τ), coe_divH]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hτ, htC, ht1, hpi, Complex.I_ne_zero]; ring

private lemma hasSum_svFormE2Level (t : ℕ) (ht : 2 ≤ t) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (1 : ℂ)
         else (24 / ((t : ℂ) - 1)) *
           ((∑ d ∈ n.divisors.filter (fun d ↦ ¬ t ∣ d), (d : ℤ) : ℤ) : ℂ)) *
          𝕢 1 (τ : ℂ) ^ n)
      (svFormE2Level t ht τ) := by
  have ht1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < t by omega).ne')
  have h1 := EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have ht_sum := EisensteinSeries.hasSum_qExpansion_E2 (z := scaleH t (by omega) τ)
  have ht' : HasSum (fun n : ℕ ↦
      (if t ∣ n then (if n / t = 0 then (1 : ℂ) else -24 * (σ 1 (n / t) : ℂ)) else 0) *
        𝕢 1 (τ : ℂ) ^ n) (EisensteinSeries.E2 (scaleH t (by omega) τ)) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (by omega : t ≠ 0)) ?_).mp ?_
    · intro n hn; have hnd : ¬ t ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩; simp [hnd]
    · refine ht_sum.congr_fun fun m ↦ ?_
      have hq : Complex.exp (2 * π * Complex.I * ((scaleH t (by omega) τ : ℍ) : ℂ)) =
          𝕢 1 (τ : ℂ) ^ t := by
        simp only [Function.Periodic.qParam, coe_scaleH, Complex.ofReal_one, div_one,
          ← Complex.exp_nat_mul]
        congr 1; ring
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left m (by omega : 0 < t), smul_eq_mul, hq, ← pow_mul]
  rw [svFormE2Level_def,
    show ((t : ℂ) * EisensteinSeries.E2 (scaleH t (by omega) τ) - EisensteinSeries.E2 τ) /
        ((t : ℂ) - 1) =
      ((t : ℂ) - 1)⁻¹ *
        ((t : ℂ) * EisensteinSeries.E2 (scaleH t (by omega) τ) - EisensteinSeries.E2 τ) by
      rw [div_eq_inv_mul]]
  refine (((ht'.mul_left (t : ℂ)).sub h1).mul_left ((t : ℂ) - 1)⁻¹).congr_fun fun n ↦ ?_
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn; simp; field_simp [ht1]
  · rw [ite_eq_right hn, ite_eq_right hn]
    have hdiv := congrArg (Int.cast : ℤ → ℂ)
      (divisor_sum_sub_mul_eq_filter (t := t) (n := n) (by omega))
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
      Int.cast_sum] at hdiv
    push_cast
    rw [← hdiv]
    by_cases htn : t ∣ n
    · have hnd : n / t ≠ 0 := by
        obtain ⟨k, rfl⟩ := htn
        exact (Nat.mul_div_cancel_left k (by omega : 0 < t)).symm ▸ fun h ↦ hn (by simp [h])
      simp only [htn, hnd, ↓reduceIte, ArithmeticFunction.sigma_apply, pow_one, Nat.cast_sum]
      field_simp [ht1]; ring
    · simp only [htn, ↓reduceIte, sub_zero, ArithmeticFunction.sigma_apply, pow_one, Nat.cast_sum]
      field_simp [ht1]; ring

private lemma meromorphicAt_and_laurentQExpansion_svFormE2Level_aux {t : ℕ} (ht : 2 ≤ t)
    {P : ℤ⟦X⟧}
    (hP : ∀ n : ℕ, (P.coeff n : ℂ) = if n = 0 then (1 : ℂ) else (24 / ((t : ℂ) - 1)) *
      ((∑ d ∈ n.divisors.filter (fun d ↦ ¬ t ∣ d), (d : ℤ) : ℤ) : ℂ)) :
    (MeromorphicAt (cuspFunction 1 (svFormE2Level t ht)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (svFormE2Level t ht) = intSeriesToLaurent P) ∧
    (MeromorphicAt (cuspFunction (t : ℝ) (fun τ : ℍ ↦ svFormE2Level t ht (divH t (by omega) τ))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (t : ℝ)
        (fun τ : ℍ ↦ svFormE2Level t ht (divH t (by omega) τ)) = intSeriesToLaurent P) := by
  have h1 : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (P.coeff n : ℂ) * 𝕢 1 (τ : ℂ) ^ n) (svFormE2Level t ht τ) :=
    fun τ ↦ (hasSum_svFormE2Level t ht τ).congr_fun fun n ↦ by rw [hP n]
  have ht_q : ∀ τ : ℍ, 𝕢 1 ((divH t (by omega) τ : ℍ) : ℂ) = 𝕢 (t : ℝ) (τ : ℂ) := fun τ ↦ by
    simp only [Function.Periodic.qParam, coe_divH, Complex.ofReal_one, div_one,
      Complex.ofReal_natCast]; congr 1; ring
  obtain ⟨m1, e1⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam one_pos
    (Eventually.of_forall h1)
  obtain ⟨mt, et⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam
    (Nat.cast_pos.mpr (by omega : 0 < t))
    (Eventually.of_forall fun τ ↦ (h1 (divH t (by omega) τ)).congr_fun fun n ↦ by rw [ht_q τ])
  exact ⟨⟨m1, e1.trans (by congr 1; ext n; simp)⟩, ⟨mt, et.trans (by congr 1; ext n; simp)⟩⟩

/-- Level-`2` weight-`2` Eisenstein series $E_2^{(2)}(\tau) = 2 E_2(2\tau) - E_2(\tau)$. -/
noncomputable abbrev svFormE2Level2 : ℍ → ℂ := svFormE2Level 2 (by decide)
/-- Level-`3` weight-`2` Eisenstein series $E_2^{(3)}(\tau) = (3 E_2(3\tau) - E_2(\tau))/2$. -/
noncomputable abbrev svFormE2Level3 : ℍ → ℂ := svFormE2Level 3 (by decide)

theorem meromorphicAt_and_laurentQExpansion_svFormE2Level2 :
    (MeromorphicAt (cuspFunction 1 svFormE2Level2) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 svFormE2Level2 = intSeriesToLaurent svE2Level2) ∧
    (MeromorphicAt (cuspFunction 2 (fun τ : ℍ ↦ svFormE2Level2 (divH 2 (by decide) τ))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 2
        (fun τ : ℍ ↦ svFormE2Level2 (divH 2 (by decide) τ)) = intSeriesToLaurent svE2Level2) := by
  simpa using meromorphicAt_and_laurentQExpansion_svFormE2Level_aux (t := 2) (by decide)
    (P := svE2Level2) fun n ↦ by
      simp only [coeff_svE2Level2, Nat.cast_ofNat]; split_ifs; · simp
      · rw [Finset.filter_congr (s := n.divisors) (p := fun d ↦ d % 2 = 1)
          (q := fun d ↦ ¬ 2 ∣ d) fun d _ ↦ by omega]; push_cast; ring

theorem meromorphicAt_and_laurentQExpansion_svFormE2Level3 :
    (MeromorphicAt (cuspFunction 1 svFormE2Level3) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 svFormE2Level3 =
        intSeriesToLaurent svSeriesE2Level3) ∧
    (MeromorphicAt (cuspFunction 3 (fun τ : ℍ ↦ svFormE2Level3 (divH 3 (by decide) τ))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 3
        (fun τ : ℍ ↦ svFormE2Level3 (divH 3 (by decide) τ)) =
        intSeriesToLaurent svSeriesE2Level3) := by
  simpa using meromorphicAt_and_laurentQExpansion_svFormE2Level_aux (t := 3) (by decide)
    (P := svSeriesE2Level3) fun n ↦ by
      simp only [coeff_svSeriesE2Level3, Nat.cast_ofNat]; split_ifs; · simp
      · rw [Finset.filter_congr (s := n.divisors) (p := fun d ↦ d % 3 ≠ 0)
          (q := fun d ↦ ¬ 3 ∣ d) fun d _ ↦ by omega]; push_cast; ring

end PowerSeriesAndBuildingBlocks
end TauCeti
