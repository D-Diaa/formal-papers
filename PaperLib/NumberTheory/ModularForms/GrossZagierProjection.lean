/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.AtkinLehnerTrace
public import PaperLib.NumberTheory.ModularForms.CongruenceValenceOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
public import TauCeti.NumberTheory.ModularForms.SturmBound

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Petersson Holomorphic Projection, Sturm Formula, and Gross--Zagier Regularization

Proves unconditionally under standard Lean axioms: (1) level-$N$ Petersson pairing, trace descent
to level $1$, and Riesz-represented `PaperLib.ModularForm.holomorphicProj` on $S_k(\Gamma_0(N))$;
(2) Fourier slices, scaled Gamma integral, level-$N$ Poincaré cusp forms
`PaperLib.ModularForm.poincareCuspFormGamma0`, Rankin--Selberg unfolding, and Sturm's $k > 2$
formula; (3) the Gross--Zagier $s \to 0^+$ weight-$2$ bridge; and (4) non-vacuity witnesses on
$\Gamma_0(11)$ and $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$. -/

public section

open Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory Set Topology
  CongruenceSubgroup ModularForm
open scoped ModularForm MatrixGroups Modular Real ComplexConjugate Pointwise Manifold
namespace PaperLib.ModularForm
/-! ### Section 1: Level-`N` Petersson pairing and Riesz holomorphic projection -/
private lemma smul_slash_SL (k : ℤ) (γ : SL(2, ℤ)) (c : ℂ) (f : ℍ → ℂ) :
    (c • f) ∣[k] γ = c • (f ∣[k] γ) :=
  smul_slash_of_det_pos k (by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, SpecialLinearGroup.det_mapGL]; norm_num) f c
/-- Petersson integrability on `Γ₀(N)` against every `g ∈ S_k(Γ₀(N))` and coset rep. -/
def IsPeterssonIntegrableGamma0 (k : ℤ) (N : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter),
    IntegrableOn (petersson k (⇑g ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹)) 𝒟 volume
/-- Characterization of `IsPeterssonIntegrableGamma0`. -/
theorem isPeterssonIntegrableGamma0_iff (k : ℤ) (N : ℕ) (F : ℍ → ℂ) :
    IsPeterssonIntegrableGamma0 k N F ↔ ∀ (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
      (q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter),
      IntegrableOn (petersson k (⇑g ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹)) 𝒟 volume := Iff.rfl
/-- The zero function is Petersson-integrable on `Γ₀(N)`. -/
theorem isPeterssonIntegrableGamma0_zero (k : ℤ) (N : ℕ) :
    IsPeterssonIntegrableGamma0 k N (0 : ℍ → ℂ) := fun g q ↦ by
  rw [show petersson k (⇑g ∣[k] (q.out)⁻¹) ((0 : ℍ → ℂ) ∣[k] (q.out)⁻¹) = 0 from
    funext fun _ ↦ by simp [petersson, SlashAction.zero_slash]]; exact integrableOn_zero
section
variable (k : ℤ) (N : ℕ) [NeZero N]
/-- Level-`N` Petersson pairing of `g ∈ S_k(Γ₀(N))` against `F : ℍ → ℂ`. -/
noncomputable def peterssonInnerGamma0 (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (F : ℍ → ℂ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, peterssonInner k 𝒟 (⇑g ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹)
/-- Unfolding lemma for `peterssonInnerGamma0`. -/
theorem peterssonInnerGamma0_def (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (F : ℍ → ℂ) :
    peterssonInnerGamma0 k N g F = ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
      peterssonInner k 𝒟 (⇑g ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹) := by rfl
/-- On cusp forms `h ∈ S_k(Γ₀(N))`, `peterssonInnerGamma0` agrees with `peterssonInnerCosets`. -/
@[simp] theorem peterssonInnerGamma0_of_cuspForm (g h : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    peterssonInnerGamma0 k N g (h : ℍ → ℂ) = CuspForm.peterssonInnerCosets g h :=
  (peterssonInnerGamma0_def ..).trans (CuspForm.peterssonInnerCosets_def ..).symm
/-- Every holomorphic modular form on `Γ₀(N)` is Petersson-integrable against `S_k(Γ₀(N))`. -/
theorem isPeterssonIntegrableGamma0_of_modularForm (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    IsPeterssonIntegrableGamma0 k N (f : ℍ → ℂ) := fun g q ↦
  integrableOn_petersson_slash_left k ((Gamma0 N).map (mapGL ℝ)) g f (q.out)⁻¹
/-- Every cusp form on `Γ₀(N)` is Petersson-integrable against `S_k(Γ₀(N))`. -/
theorem isPeterssonIntegrableGamma0_of_cuspForm (h : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    IsPeterssonIntegrableGamma0 k N (h : ℍ → ℂ) :=
  isPeterssonIntegrableGamma0_of_modularForm k N (CuspForm.toModularFormₗ h)
/-- The Petersson pairing vanishes when the right argument is `0`. -/
@[simp] theorem peterssonInnerGamma0_zero_right (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    peterssonInnerGamma0 k N g (0 : ℍ → ℂ) = 0 := by
  simp [peterssonInnerGamma0_def, SlashAction.zero_slash]
/-- The Petersson pairing vanishes when the left argument is `0`. -/
@[simp] theorem peterssonInnerGamma0_zero_left (F : ℍ → ℂ) :
    peterssonInnerGamma0 k N 0 F = 0 := by simp [peterssonInnerGamma0_def, SlashAction.zero_slash]
/-- Conjugate-linearity of `peterssonInnerGamma0` in the left argument. -/
theorem peterssonInnerGamma0_smul_left (c : ℂ) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (F : ℍ → ℂ) : peterssonInnerGamma0 k N (c • g) F = conj c * peterssonInnerGamma0 k N g F := by
  simp only [peterssonInnerGamma0_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  change peterssonInner k 𝒟 ((c • ⇑g) ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹) = _
  rw [smul_slash_SL, peterssonInner_smul_left]
/-- Linearity of `peterssonInnerGamma0` in the right argument. -/
theorem peterssonInnerGamma0_smul_right (c : ℂ) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (F : ℍ → ℂ) : peterssonInnerGamma0 k N g (c • F) = c * peterssonInnerGamma0 k N g F := by
  simp only [peterssonInnerGamma0_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_slash_SL, peterssonInner_smul_right]
private lemma peterssonOrthonormalBasis_exists :
    ∃ (d : ℕ) (b : Fin d → CuspForm ((Gamma0 N).map (mapGL ℝ)) k),
      (∀ i j, CuspForm.peterssonInnerCosets (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k,
        ∑ i, CuspForm.peterssonInnerCosets (b i) g • b i = g) := by
  let E := CuspForm ((Gamma0 N).map (mapGL ℝ)) k
  let _ := @InnerProductSpace.Core.toNormedAddCommGroup ℂ E _ _ _ CuspForm.peterssonInnerCosetsCore
  let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore CuspForm.peterssonInnerCosetsCore.toCore
  let b := stdOrthonormalBasis ℂ E
  have hi : ∀ x y : E, inner ℂ x y = CuspForm.peterssonInnerCosets x y :=
    CuspForm.peterssonInnerCosetsCore_inner
  exact ⟨_, ⇑b, fun i j ↦ by simpa only [hi] using b.inner_eq_ite i j,
    fun g ↦ by simpa only [hi] using b.sum_repr' g⟩
/-- The **holomorphic projection** of `F : ℍ → ℂ` onto `S_k(Γ₀(N))`. -/
noncomputable def holomorphicProj (F : ℍ → ℂ) : CuspForm ((Gamma0 N).map (mapGL ℝ)) k :=
  let h := peterssonOrthonormalBasis_exists k N
  ∑ i : Fin h.choose, peterssonInnerGamma0 k N (h.choose_spec.choose i) F • h.choose_spec.choose i
/-- Scalar-linearity of `holomorphicProj`. -/
theorem holomorphicProj_smul (c : ℂ) (F : ℍ → ℂ) :
    holomorphicProj k N (c • F) = c • holomorphicProj k N F := by
  simp only [holomorphicProj, Finset.smul_sum, peterssonInnerGamma0_smul_right, smul_smul]
end
section
variable {k : ℤ} {N : ℕ}
/-- Petersson integrability on `Γ₀(N)` is closed under addition. -/
theorem isPeterssonIntegrableGamma0_add {F₁ F₂ : ℍ → ℂ}
    (h₁ : IsPeterssonIntegrableGamma0 k N F₁) (h₂ : IsPeterssonIntegrableGamma0 k N F₂) :
    IsPeterssonIntegrableGamma0 k N (F₁ + F₂) := fun g q ↦ by
  rw [show petersson k (⇑g ∣[k] (q.out)⁻¹) ((F₁ + F₂) ∣[k] (q.out)⁻¹) = petersson k
    (⇑g ∣[k] (q.out)⁻¹) (F₁ ∣[k] (q.out)⁻¹) + petersson k (⇑g ∣[k] (q.out)⁻¹) (F₂ ∣[k] (q.out)⁻¹)
    from funext fun _ ↦ (by simp only [SlashAction.add_slash, petersson, Pi.add_apply]; ring)]
  exact (h₁ g q).add (h₂ g q)
/-- Petersson integrability on `Γ₀(N)` is closed under complex scalar multiplication. -/
theorem isPeterssonIntegrableGamma0_smul (c : ℂ) {F : ℍ → ℂ}
    (hF : IsPeterssonIntegrableGamma0 k N F) : IsPeterssonIntegrableGamma0 k N (c • F) :=
  fun g q ↦ by
    rw [show petersson k (⇑g ∣[k] (q.out)⁻¹) ((c • F) ∣[k] (q.out)⁻¹) = c • petersson k
      (⇑g ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹) from funext fun _ ↦ (by
        simp only [smul_slash_SL, petersson, Pi.smul_apply, smul_eq_mul]; ring)]
    exact (hF g q).smul c
variable [NeZero N]
/-- Additivity of `peterssonInnerGamma0` in the left argument for Petersson-integrable `F`. -/
theorem peterssonInnerGamma0_add_left (g₁ g₂ : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) {F : ℍ → ℂ}
    (hF : IsPeterssonIntegrableGamma0 k N F) : peterssonInnerGamma0 k N (g₁ + g₂) F =
      peterssonInnerGamma0 k N g₁ F + peterssonInnerGamma0 k N g₂ F := by
  simp only [peterssonInnerGamma0_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change peterssonInner k 𝒟 ((⇑g₁ + ⇑g₂) ∣[k] (q.out)⁻¹) (F ∣[k] (q.out)⁻¹) = _
  rw [SlashAction.add_slash]; exact peterssonInner_add_left k 𝒟 _ _ _ (hF g₁ q) (hF g₂ q)
/-- Additivity of `peterssonInnerGamma0` in the right argument. -/
theorem peterssonInnerGamma0_add_right (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) {F₁ F₂ : ℍ → ℂ}
    (h₁ : IsPeterssonIntegrableGamma0 k N F₁) (h₂ : IsPeterssonIntegrableGamma0 k N F₂) :
    peterssonInnerGamma0 k N g (F₁ + F₂) =
      peterssonInnerGamma0 k N g F₁ + peterssonInnerGamma0 k N g F₂ := by
  simp only [peterssonInnerGamma0_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [SlashAction.add_slash]; exact peterssonInner_add_right k 𝒟 _ _ _ (h₁ g q) (h₂ g q)
private lemma peterssonInnerGamma0_sum_left {ι : Type*} (s : Finset ι)
    (g : ι → CuspForm ((Gamma0 N).map (mapGL ℝ)) k) {F : ℍ → ℂ}
    (hF : IsPeterssonIntegrableGamma0 k N F) :
    peterssonInnerGamma0 k N (∑ i ∈ s, g i) F = ∑ i ∈ s, peterssonInnerGamma0 k N (g i) F := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, peterssonInnerGamma0_add_left _ _ hF, ih]
/-- **Trace-descent Petersson pairing for `SL(2, ℤ)`-invariant functions**. -/
theorem peterssonInnerGamma0_eq_peterssonInnerGamma0_one_cuspTrace
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) {F : ℍ → ℂ}
    (hFSL : ∀ γ : SL(2, ℤ), F ∣[k] γ = F) (hF : IsPeterssonIntegrableGamma0 k N F) :
    peterssonInnerGamma0 k N g F =
      peterssonInnerGamma0 k 1 (cuspTrace (Γ := Gamma0 N) (Γ' := Gamma0 1) k g) F := by
  have hwcN : (Gamma0 N).withCenter = Gamma0 N :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr neg_one_mem_Gamma0)
  have hcard : (Finset.univ : Finset (SL(2, ℤ) ⧸ (Gamma0 1).withCenter)) =
      {QuotientGroup.mk (1 : SL(2, ℤ))} := by
    have hwc1 : (Gamma0 1).withCenter = ⊤ := by
      rw [Gamma0_one_top, Subgroup.withCenter_eq_self_iff]; exact le_top
    ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    induction q using Quotient.inductionOn with | h _ => rw [QuotientGroup.eq, hwc1]; trivial
  let γ : (SL(2, ℤ) ⧸ (Gamma0 N).withCenter) → Gamma0 1 :=
    fun q ↦ ⟨(q.out)⁻¹, by rw [Gamma0_one_top]; trivial⟩
  have hγ : Function.Bijective fun q ↦
      (QuotientGroup.mk (γ q)⁻¹ : Gamma0 1 ⧸ (Gamma0 N).subgroupOf (Gamma0 1)) :=
    ⟨fun q₁ q₂ hq ↦ by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hq
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact (SetLike.ext_iff.mp hwcN _).mpr (by simpa [γ] using hq), fun r ↦ by
      let q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter := QuotientGroup.mk (r.out : SL(2, ℤ))
      refine ⟨q, ?_⟩; rw [← QuotientGroup.out_eq' r, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [γ] using (SetLike.ext_iff.mp hwcN _).mp
        (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))⟩
  rw [peterssonInnerGamma0_def, peterssonInnerGamma0_def, hcard, Finset.sum_singleton, hFSL,
    SL_slash, coe_GL_eq_mapGL, SlashInvariantFormClass.slash_action_eq _ _ (by
      rw [Gamma0_one_top]; exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top _)),
    coe_cuspTrace_eq_sum_rightCosets γ hγ k g, peterssonInner_sum_left k 𝒟 Finset.univ
      (fun q ↦ ⇑g ∣[k] (γ q : SL(2, ℤ))) F (fun q _ ↦ by simpa [γ, hFSL] using hF g q)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [γ, hFSL]
/-- **Defining Petersson characterization of `holomorphicProj`**. -/
theorem peterssonInnerCosets_holomorphicProj {F : ℍ → ℂ} (hF : IsPeterssonIntegrableGamma0 k N F)
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets g (holomorphicProj k N F) = peterssonInnerGamma0 k N g F := by
  set h := peterssonOrthonormalBasis_exists k N; set b := h.choose_spec.choose
  change CuspForm.peterssonInnerCosets g (∑ i : Fin h.choose,
    peterssonInnerGamma0 k N (b i) F • b i) = peterssonInnerGamma0 k N g F
  have hsum_r : ∀ s : Finset (Fin h.choose),
      CuspForm.peterssonInnerCosets g (∑ i ∈ s, peterssonInnerGamma0 k N (b i) F • b i) =
        ∑ i ∈ s, peterssonInnerGamma0 k N (b i) F * CuspForm.peterssonInnerCosets g (b i) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, CuspForm.peterssonInnerCosets_add_right,
        CuspForm.peterssonInnerCosets_smul_right, ih]
  rw [hsum_r Finset.univ]; conv_rhs => rw [← h.choose_spec.choose_spec.2 g]
  rw [peterssonInnerGamma0_sum_left Finset.univ _ hF]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [peterssonInnerGamma0_smul_left, CuspForm.peterssonInnerCosets_conj_symm, mul_comm]
/-- **Uniqueness of `holomorphicProj`** from its Petersson pairing against `S_k(Γ₀(N))`. -/
theorem holomorphicProj_unique {F : ℍ → ℂ} (hF : IsPeterssonIntegrableGamma0 k N F)
    {h : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hh : ∀ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k,
      CuspForm.peterssonInnerCosets g h = peterssonInnerGamma0 k N g F) :
    h = holomorphicProj k N F :=
  sub_eq_zero.mp <| CuspForm.peterssonInnerCosets_definite (h - holomorphicProj k N F) <| by
    rw [sub_eq_add_neg, CuspForm.peterssonInnerCosets_add_right,
      CuspForm.peterssonInnerCosets_neg_right, hh, peterssonInnerCosets_holomorphicProj hF,
      add_neg_cancel]
/-- Additivity of `holomorphicProj` on Petersson-integrable functions. -/
theorem holomorphicProj_add {F₁ F₂ : ℍ → ℂ} (h₁ : IsPeterssonIntegrableGamma0 k N F₁)
    (h₂ : IsPeterssonIntegrableGamma0 k N F₂) :
    holomorphicProj k N (F₁ + F₂) = holomorphicProj k N F₁ + holomorphicProj k N F₂ :=
  (holomorphicProj_unique (isPeterssonIntegrableGamma0_add h₁ h₂) fun g ↦ by
    rw [CuspForm.peterssonInnerCosets_add_right, peterssonInnerCosets_holomorphicProj h₁,
      peterssonInnerCosets_holomorphicProj h₂, peterssonInnerGamma0_add_right g h₁ h₂]).symm
/-- Vanishing criterion for `holomorphicProj` via orthogonality to `S_k(Γ₀(N))`. -/
theorem holomorphicProj_eq_zero_iff {F : ℍ → ℂ} (hF : IsPeterssonIntegrableGamma0 k N F) :
    holomorphicProj k N F = 0 ↔
      ∀ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k, peterssonInnerGamma0 k N g F = 0 :=
  ⟨fun h0 g ↦ by
    rw [← peterssonInnerCosets_holomorphicProj hF, h0, CuspForm.peterssonInnerCosets_zero_right],
   fun horth ↦ (holomorphicProj_unique hF fun g ↦ by
    rw [CuspForm.peterssonInnerCosets_zero_right, horth g]).symm⟩
end
section
variable (k : ℤ) (N : ℕ) [NeZero N]
/-- Holomorphic projection acts as the identity on holomorphic cusp forms `S_k(Γ₀(N))`. -/
@[simp] theorem holomorphicProj_of_cuspForm (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    holomorphicProj k N (g : ℍ → ℂ) = g :=
  (holomorphicProj_unique (isPeterssonIntegrableGamma0_of_cuspForm k N g)
    fun f ↦ (peterssonInnerGamma0_of_cuspForm k N f g).symm).symm
/-- Holomorphic projection is idempotent. -/
theorem holomorphicProj_idempotent (F : ℍ → ℂ) :
    holomorphicProj k N (holomorphicProj k N F : ℍ → ℂ) = holomorphicProj k N F :=
  holomorphicProj_of_cuspForm k N (holomorphicProj k N F)
/-- Holomorphic projection sends `0` to `0`. -/
@[simp] theorem holomorphicProj_zero : holomorphicProj k N (0 : ℍ → ℂ) = 0 :=
  (holomorphicProj_unique (isPeterssonIntegrableGamma0_zero k N) fun _ ↦ by simp).symm
end
/-! ### Section 2: Fourier slices, Gamma integral, Poincaré series, and Sturm `k > 2` formula -/
private lemma isCusp_infty_Gamma0_map (N : ℕ) [NeZero N] :
    IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ)) :=
  (isCusp_iff_of_relIndex_ne_zero (Subgroup.map_le_range _ _)
    (inferInstance : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex 𝒮ℒ).relIndex_ne_zero _).mpr
    (Fact.out : IsCusp OnePoint.infty 𝒮ℒ)
/-- The `m`-th horizontal Fourier slice coefficient of `F : ℍ → ℂ` at height `y > 0`. -/
noncomputable def fourierSliceCoeff (F : ℍ → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  if 0 < y then ∫ x in (0 : ℝ)..(1 : ℝ), F (ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) *
    Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ)) else 0
/-- Unfolding lemma for `fourierSliceCoeff`. -/
theorem fourierSliceCoeff_def (F : ℍ → ℂ) (m : ℤ) (y : ℝ) : fourierSliceCoeff F m y =
    if 0 < y then ∫ x in (0 : ℝ)..(1 : ℝ), F (ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ)) else 0 := by rfl
/-- Evaluation of `fourierSliceCoeff` at positive height `y > 0`. -/
theorem fourierSliceCoeff_of_pos (F : ℍ → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierSliceCoeff F m y = ∫ x in (0 : ℝ)..(1 : ℝ), F (ofComplex ((x : ℂ) + (y : ℂ) *
      Complex.I)) * Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ)) :=
  (fourierSliceCoeff_def ..).trans (ite_eq_left_iff.mpr fun h ↦ absurd hy h)
/-- Evaluation of `fourierSliceCoeff` at nonpositive height `y ≤ 0`. -/
theorem fourierSliceCoeff_of_nonpos (F : ℍ → ℂ) (m : ℤ) {y : ℝ} (hy : y ≤ 0) :
    fourierSliceCoeff F m y = 0 :=
  (fourierSliceCoeff_def ..).trans (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy))
/-- For `g ∈ M_k(Γ₀(N))` and `y > 0`, `fourierSliceCoeff g m y = a_m(g) · exp(-2π m y)`. -/
theorem fourierSliceCoeff_of_holomorphic_periodic {k : ℤ} {N : ℕ} [NeZero N]
    (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    fourierSliceCoeff (g : ℍ → ℂ) (m : ℤ) y =
      (qExpansion 1 g).coeff m * Real.exp (-2 * π * (m : ℝ) * y) := by
  let _ : Fact (IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ))) := ⟨isCusp_infty_Gamma0_map N⟩
  have hq := qExpansion_coeff_eq_exp_mul_fourierCoeffOn one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex g (TauCeti.one_mem_strictPeriods_Gamma0_map N))
    g.holo' (ModularFormClass.bdd_at_infty g) hy m
  rw [div_one, fourierCoeffOn_eq_integral] at hq
  simp only [fourier_coe_apply, smul_eq_mul, sub_zero, div_one, one_smul] at hq
  have hint : (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (2 * π * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) *
        (x : ℂ) / ((1 : ℝ) : ℂ)) * g ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩) =
      fourierSliceCoeff (g : ℍ → ℂ) (m : ℤ) y := by
    rw [fourierSliceCoeff_of_pos _ _ hy]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) =
      ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩ by
        rw [ofComplex_apply_of_im_pos (by simp [hy])]; ext; simp [UpperHalfPlane.I], mul_comm]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_one, div_one]; congr 1; ring
  rw [show (qExpansion 1 g).coeff m = (Real.exp (2 * π * (m : ℝ) * y) : ℂ) *
      fourierSliceCoeff (g : ℍ → ℂ) (m : ℤ) y by simpa only [hint] using hq,
    mul_comm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; norm_num
/-- Scaled Gamma integral: `∫₀^∞ e^{-A y} y^r dy = Γ(r + 1) / A^{r + 1}` for `A > 0, r > -1`. -/
theorem integral_Ioi_exp_neg_mul_rpow {A r : ℝ} (hA : 0 < A) (hr : -1 < r) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(A * y)) * y ^ r = Real.Gamma (r + 1) / A ^ (r + 1) := by
  have hscale : ∫ y in Ioi (0 : ℝ), Real.exp (-(A * y)) * (A * y) ^ r =
      A⁻¹ * Real.Gamma (r + 1) := by
    simpa [mul_zero, smul_eq_mul, show Real.Gamma (r + 1) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
      u ^ r by simpa [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < r + 1)]
      using integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ r) (0 : ℝ) hA
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by
      dsimp only; rw [Real.mul_rpow hA.le hy.le]; ring :
      EqOn _ (fun y : ℝ ↦ A ^ r * (Real.exp (-(A * y)) * y ^ r)) (Ioi 0)),
    integral_const_mul] at hscale
  have hAr := (Real.rpow_pos_of_pos hA r).ne'
  rw [← inv_mul_cancel_left₀ hAr (∫ y in Ioi (0 : ℝ), Real.exp (-(A * y)) * y ^ r), hscale,
    Real.rpow_add_one hA.ne']; field_simp [hAr, hA.ne']
private lemma integral_Ioi_fourierSlice_cuspForm {k : ℤ} {N m : ℕ} [NeZero N] {r : ℝ}
    (hm : 0 < m) (hr : -1 < r) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    ∫ y in Ioi (0 : ℝ), fourierSliceCoeff (g : ℍ → ℂ) (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ r : ℝ) : ℂ) =
      (qExpansion 1 g).coeff m * ((Real.Gamma (r + 1) / (4 * π * (m : ℝ)) ^ (r + 1) : ℝ) : ℂ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by
      dsimp only
      have hfs : fourierSliceCoeff (g : ℍ → ℂ) (m : ℤ) y = (qExpansion 1 g).coeff m *
        Real.exp (-2 * π * (m : ℝ) * y) :=
          fourierSliceCoeff_of_holomorphic_periodic (CuspForm.toModularFormₗ g) m hy
      rw [hfs]; simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_assoc ((qExpansion 1 g).coeff m), ← Complex.exp_add, mul_assoc]
      congr 2; congr 1; push_cast; ring : EqOn _ (fun y : ℝ ↦
        (qExpansion 1 g).coeff m * ((Real.exp (-(4 * π * (m : ℝ) * y)) * y ^ r : ℝ) : ℂ)) (Ioi 0)),
    integral_const_mul, show (∫ y in Ioi (0 : ℝ),
        ((Real.exp (-(4 * π * (m : ℝ) * y)) * y ^ r : ℝ) : ℂ)) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-(4 * π * (m : ℝ) * y)) * y ^ r : ℝ) : ℂ) from
      integral_ofReal, integral_Ioi_exp_neg_mul_rpow (by positivity) hr]
/-- Sturm's explicit integral formula for the `m`-th Fourier coefficient (`k > 2`, `m ≥ 1`). -/
noncomputable def sturmHolProjCoeff (k : ℕ) (F : ℍ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 ∨ k ≤ 2 then 0
  else (((4 * π * (m : ℝ)) ^ (k - 1) / ((k - 2).factorial : ℝ) : ℝ) : ℂ) *
    ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
      Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ (k - 2) : ℝ) : ℂ)
/-- Unfolding lemma for `sturmHolProjCoeff`. -/
theorem sturmHolProjCoeff_def (k : ℕ) (F : ℍ → ℂ) (m : ℕ) : sturmHolProjCoeff k F m =
    if m = 0 ∨ k ≤ 2 then 0 else (((4 * π * (m : ℝ)) ^ (k - 1) / ((k - 2).factorial : ℝ) : ℝ) : ℂ) *
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ (k - 2) : ℝ) : ℂ) := by rfl
/-- Sturm's integral formula reproduces `(qExpansion 1 g).coeff m` for `g ∈ S_k(Γ₀(N))`. -/
theorem sturmHolProjCoeff_of_cuspForm {k N m : ℕ} [NeZero N] (hk : 2 < k) (hm : 0 < m)
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) (k : ℤ)) :
    sturmHolProjCoeff k (g : ℍ → ℂ) m = (qExpansion 1 g).coeff m := by
  rw [sturmHolProjCoeff_def, ite_eq_right_iff.mpr (by omega)]
  have hi := integral_Ioi_fourierSlice_cuspForm (r := ((k - 2 : ℕ) : ℝ)) hm
    (by linarith [Nat.cast_nonneg (α := ℝ) (k - 2)]) g
  simp only [Real.rpow_natCast] at hi
  rw [hi, Real.Gamma_nat_eq_factorial, show (((k - 2 : ℕ) : ℝ) + 1) = ((k - 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : k - 2 + 1 = k - 1),
    Real.rpow_natCast, ← mul_assoc, mul_comm _ ((qExpansion 1 g).coeff m),
    mul_assoc, ← Complex.ofReal_mul, show ((4 * π * (m : ℝ)) ^ (k - 1) /
      ((k - 2).factorial : ℝ)) * (((k - 2).factorial : ℝ) / (4 * π * (m : ℝ)) ^ (k - 1)) = 1
      by field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2)),
        (pow_ne_zero (k - 1) (by positivity : 4 * π * (m : ℝ) ≠ 0))],
    Complex.ofReal_one, mul_one]
/-! #### Bottom rows of `Γ₀(N)` and level-`N` Poincaré series -/
/-- Canonical representatives of bottom rows `(c, d)` of matrices in `Γ₀(N)` modulo `{±1}`. -/
@[ext] structure Gamma0BottomRow (N : ℕ) where
  /-- Lower-left entry `c`. -/ c : ℤ
  /-- Lower-right entry `d`. -/ d : ℤ
  /-- Coprimality of `c` and `d`. -/ isCoprime : IsCoprime c d
  /-- Divisibility `N ∣ c`. -/ dvd_c : (N : ℤ) ∣ c
  /-- Sign normalization modulo `{±1}`. -/ sign_norm : 0 < c ∨ (c = 0 ∧ 0 < d)
/-- `Gamma0BottomRow N` is countable via `(c, d) ∈ ℤ × ℤ`. -/
instance instCountableGamma0BottomRow (N : ℕ) : Countable (Gamma0BottomRow N) :=
  Function.Injective.countable (f := fun v ↦ (v.c, v.d)) fun _ _ h ↦
    Gamma0BottomRow.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
/-- Canonical matrix lift in `Γ₀(N)` with bottom row `(v.c, v.d)`. -/
noncomputable def gamma0BottomRowLift {N : ℕ} (v : Gamma0BottomRow N) : Gamma0 N := by
  classical let h := v.isCoprime
  exact ⟨⟨!![h.choose_spec.choose, -h.choose; v.c, v.d], by
    rw [Matrix.det_fin_two_of]; linarith [h.choose_spec.choose_spec]⟩,
    mem_Gamma0_iff_dvd.mpr v.dvd_c⟩
private lemma gamma0Lift_bottom_zero {N : ℕ} (v : Gamma0BottomRow N) :
    (gamma0BottomRowLift v : SL(2, ℤ)) 1 0 = v.c := rfl
private lemma gamma0Lift_bottom_one {N : ℕ} (v : Gamma0BottomRow N) :
    (gamma0BottomRowLift v : SL(2, ℤ)) 1 1 = v.d := rfl
/-- The exponential-imaginary seed function `τ ↦ e^{2π i m τ} · (Im τ)^s`. -/
noncomputable def poincareSeed (m : ℕ) (s : ℝ) (τ : ℍ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ)) * ((τ.im ^ s : ℝ) : ℂ)
/-- Unfolding lemma for `poincareSeed`. -/
theorem poincareSeed_def (m : ℕ) (s : ℝ) (τ : ℍ) : poincareSeed m s τ =
    Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ)) * ((τ.im ^ s : ℝ) : ℂ) := by rfl
private lemma poincareSeed_zero (m : ℕ) (τ : ℍ) : poincareSeed m 0 τ =
    Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ)) := by simp [poincareSeed]
private lemma norm_exp_two_pi_I_mul (m : ℕ) (τ : ℍ) :
    ‖Complex.exp (2 * π * Complex.I * (m : ℂ) * (τ : ℂ))‖ = Real.exp (-2 * π * (m : ℝ) * τ.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
private lemma poincareSeed_slash_T_zpow (k : ℤ) (m : ℕ) (s : ℝ) (n : ℤ) :
    poincareSeed m s ∣[k] (ModularGroup.T ^ n : SL(2, ℤ)) = poincareSeed m s := by
  ext τ; rw [TauCeti.ModularForm.slash_T_zpow_apply]
  simp only [poincareSeed, coe_vadd, show ((n : ℝ) +ᵥ τ : ℍ).im = τ.im by
    change (((n : ℝ) : ℂ) + (τ : ℂ)).im = τ.im; simp]
  rw [mul_add, Complex.exp_add, show Complex.exp (2 * π * Complex.I * (m : ℂ) * ((n : ℝ) : ℂ)) = 1
    by rw [show 2 * (π : ℂ) * Complex.I * (m : ℂ) * ((n : ℝ) : ℂ) = ((m * n : ℤ) : ℂ) *
      (2 * π * Complex.I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I (m * n),
    one_mul]
private lemma poincareSeed_slash_neg_one {k : ℤ} (hk : Even k) (m : ℕ) (s : ℝ) :
    poincareSeed m s ∣[k] (-1 : SL(2, ℤ)) = poincareSeed m s := by
  ext τ; obtain ⟨r, rfl⟩ := hk
  rw [SL_slash_apply, show ((-1 : SL(2, ℤ)) • τ) = τ by ext; simp, show denom (-1 : SL(2, ℤ)) τ = -1
    by simp [denom], show (-1 : ℂ) ^ (-(r + r)) = 1 by
      rw [← two_mul, _root_.zpow_neg, _root_.zpow_mul]; norm_num, mul_one]
/-- Level-`N`, weight-`k`, `m`-th **Poincaré series** `P_{k, N, m}`. -/
noncomputable def poincareSeriesGamma0 (k N m : ℕ) (τ : ℍ) : ℂ :=
  ∑' v : Gamma0BottomRow N, (poincareSeed m 0 ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ
/-- Unfolding lemma for `poincareSeriesGamma0`. -/
theorem poincareSeriesGamma0_def (k N m : ℕ) (τ : ℍ) : poincareSeriesGamma0 k N m τ = ∑' v :
    Gamma0BottomRow N, (poincareSeed m 0 ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ := by rfl
/-- The `s`-regularized weight-`2` level-`N` Poincaré series `P_{2, N, m, s}`. -/
noncomputable def poincareSeriesWeightTwoReg (N m : ℕ) (s : ℝ) (τ : ℍ) : ℂ :=
  ∑' v : Gamma0BottomRow N, (poincareSeed m s ∣[(2 : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ
/-- Unfolding lemma for `poincareSeriesWeightTwoReg`. -/
theorem poincareSeriesWeightTwoReg_def (N m : ℕ) (s : ℝ) (τ : ℍ) :
    poincareSeriesWeightTwoReg N m s τ = ∑' v : Gamma0BottomRow N,
      (poincareSeed m s ∣[(2 : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ := by rfl
private lemma norm_poincareSeed_slash_le (k m : ℕ) {s : ℝ} (_hs : 0 ≤ s) (g : SL(2, ℤ)) (τ : ℍ) :
    ‖(poincareSeed m s ∣[(k : ℤ)] g) τ‖ ≤
      τ.im ^ s * ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ ^ (-((k : ℝ) + 2 * s)) := by
  have hden : denom g τ = (g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ) := by simp [denom]
  have hpos : 0 < ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖ :=
    hden ▸ norm_pos_iff.mpr (denom_ne_zero g τ)
  have h1 : ‖Complex.exp (2 * π * Complex.I * (m : ℂ) * ↑(g • τ))‖ ≤ 1 := by
    rw [norm_exp_two_pi_I_mul]; have hnn : 0 ≤ 2 * π * (m : ℝ) * (g • τ).im := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [SL_slash_apply, norm_mul, poincareSeed, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (im_pos _).le s), ModularGroup.im_smul_eq_div_normSq,
    Complex.normSq_eq_norm_sq, Real.div_rpow τ.im_pos.le (sq_nonneg _),
    ← Real.rpow_natCast ‖denom g τ‖ 2, ← Real.rpow_mul (norm_nonneg _), norm_zpow,
    ← Real.rpow_intCast, hden, show (((2 : ℕ) : ℝ) * s) = 2 * s by norm_num, Int.cast_neg,
    Int.cast_natCast]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
    (by positivity)).trans_eq ?_
  rw [one_mul, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
  congr 2; ring
private lemma bottomRow_toVec_injective (N : ℕ) :
    Function.Injective (fun v : Gamma0BottomRow N ↦ (![v.c, v.d] : Fin 2 → ℤ)) := fun _ _ h ↦
  Gamma0BottomRow.ext (congrFun h 0) (congrFun h 1)
private lemma summable_poincareSeed_slash_gamma0Lift {k N m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hks : 2 < (k : ℝ) + 2 * s) (τ : ℍ) :
    Summable fun v : Gamma0BottomRow N ↦
      (poincareSeed m s ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ :=
  Summable.of_norm_bounded ((((EisensteinSeries.summable_one_div_norm_rpow hks).comp_injective
    (bottomRow_toVec_injective N)).mul_left
    (EisensteinSeries.r τ ^ (-((k : ℝ) + 2 * s)))).mul_left (τ.im ^ s)) fun v ↦
    (norm_poincareSeed_slash_le k m hs (gamma0BottomRowLift v : SL(2, ℤ)) τ).trans (by
      rw [gamma0Lift_bottom_zero, gamma0Lift_bottom_one]; gcongr
      simpa using EisensteinSeries.summand_bound (z := τ) (k := (k : ℝ) + 2 * s) (by linarith)
        ![v.c, v.d])
/-- Absolute summability of `poincareSeriesGamma0` for `k ≥ 4`. -/
theorem summable_poincareSeriesGamma0 {k N m : ℕ} (hk : 4 ≤ k) (τ : ℍ) :
    Summable fun v : Gamma0BottomRow N ↦
      (poincareSeed m 0 ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ :=
  summable_poincareSeed_slash_gamma0Lift (k := k) le_rfl
    (by linarith [show (4 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) τ
/-- Absolute summability of `poincareSeriesWeightTwoReg` for `s > 0`. -/
theorem summable_poincareSeriesWeightTwoReg {N m : ℕ} {s : ℝ} (hs : 0 < s) (τ : ℍ) :
    Summable fun v : Gamma0BottomRow N ↦
      (poincareSeed m s ∣[(2 : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ :=
  summable_poincareSeed_slash_gamma0Lift (k := 2) hs.le (by norm_num; linarith) τ
private lemma sign_T_zpow_mul_bottom_row (ε : Bool) (n : ℤ) (g : SL(2, ℤ)) :
    (((if ε then (1 : SL(2, ℤ)) else -1) * (ModularGroup.T ^ n : SL(2, ℤ)) * g) 1 0 =
        (if ε then 1 else -1) * g 1 0) ∧
    (((if ε then (1 : SL(2, ℤ)) else -1) * (ModularGroup.T ^ n : SL(2, ℤ)) * g) 1 1 =
        (if ε then 1 else -1) * g 1 1) := by
  have hT : ∀ j : Fin 2, ((ModularGroup.T ^ n : SL(2, ℤ)).1 * g.1) 1 j = g.1 1 j := fun _ ↦ by
    rw [ModularGroup.coe_T_zpow]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> simp [hT]
private lemma eq_of_gamma0Lift_eq_sign_T_zpow {N : ℕ} {v₁ v₂ : Gamma0BottomRow N} {ε : Bool}
    {n : ℤ} (h : (gamma0BottomRowLift v₁ : SL(2, ℤ)) =
      (if ε then (1 : SL(2, ℤ)) else -1) * (ModularGroup.T ^ n : SL(2, ℤ)) *
        (gamma0BottomRowLift v₂ : SL(2, ℤ))) : v₁ = v₂ := by
  have hr := sign_T_zpow_mul_bottom_row ε n (gamma0BottomRowLift v₂ : SL(2, ℤ))
  have hc : v₁.c = (if ε then 1 else -1) * v₂.c := by
    rw [← gamma0Lift_bottom_zero v₁, h, hr.1, gamma0Lift_bottom_zero]
  have hd : v₁.d = (if ε then 1 else -1) * v₂.d := by
    rw [← gamma0Lift_bottom_one v₁, h, hr.2, gamma0Lift_bottom_one]
  cases ε <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hc hd
  · exfalso; rcases v₁.sign_norm with h1 | ⟨h10, h11⟩ <;>
      rcases v₂.sign_norm with h2 | ⟨h20, h21⟩ <;> omega
  · exact Gamma0BottomRow.ext hc hd
private def gamma0BottomRowRightAction {N : ℕ} (γ : Gamma0 N) (v : Gamma0BottomRow N) :
    Gamma0BottomRow N := by
  let w0 : ℤ := v.c * (γ : SL(2, ℤ)) 0 0 + v.d * (γ : SL(2, ℤ)) 1 0
  let w1 : ℤ := v.c * (γ : SL(2, ℤ)) 0 1 + v.d * (γ : SL(2, ℤ)) 1 1
  have hcop : IsCoprime w0 w1 := Int.isCoprime_iff_gcd_eq_one.mpr <| by
    simpa [EisensteinSeries.finGcdMap, w0, w1, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      EisensteinSeries.vecMulSL_gcd (v := ![v.c, v.d]) (r := 1)
        (Int.isCoprime_iff_gcd_eq_one.mp v.isCoprime) (γ : SL(2, ℤ))
  have hdvd : (N : ℤ) ∣ w0 :=
    dvd_add (dvd_mul_of_dvd_left v.dvd_c _) (dvd_mul_of_dvd_right (mem_Gamma0_iff_dvd.mp γ.2) _)
  have hne : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hcop
    exact absurd (Int.isCoprime_iff_gcd_eq_one.mp hcop) (by decide)
  exact if hpos : 0 < w0 ∨ (w0 = 0 ∧ 0 < w1) then ⟨w0, w1, hcop, hdvd, hpos⟩
  else ⟨-w0, -w1, hcop.neg_left.neg_right, dvd_neg.mpr hdvd, by omega⟩
private lemma sl2_eq_sign_T_zpow_of_same_bottom_row {g₁ g₂ : SL(2, ℤ)}
    (hrow : (g₁ 1 0 = g₂ 1 0 ∧ g₁ 1 1 = g₂ 1 1) ∨ (g₁ 1 0 = -g₂ 1 0 ∧ g₁ 1 1 = -g₂ 1 1)) :
    ∃ (ε : Bool) (n : ℤ),
      g₁ = (if ε then (1 : SL(2, ℤ)) else -1) * (ModularGroup.T ^ n : SL(2, ℤ)) * g₂ := by
  set h : SL(2, ℤ) := g₁ * g₂⁻¹; have hh10 : h 1 0 = 0 := by
    rw [show h 1 0 = g₁ 1 0 * g₂ 1 1 - g₁ 1 1 * g₂ 1 0 by
      change (g₁.1 * (g₂⁻¹ : SL(2, ℤ)).1) 1 0 = _
      rw [SpecialLinearGroup.SL2_inv_expl]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring]
    rcases hrow with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> ring
  have hdet : h 0 0 * h 1 1 = 1 := by
    have hd := h.prop; rw [Matrix.det_fin_two, hh10] at hd; linarith
  refine ⟨decide (h 0 0 = 1), h 0 0 * h 0 1, ?_⟩
  suffices (if decide (h 0 0 = 1) then (1 : SL(2, ℤ)) else -1) *
      (ModularGroup.T ^ (h 0 0 * h 0 1) : SL(2, ℤ)) = h by rw [this]; simp [h, mul_assoc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h00 | h00
  · ext i j; simp only [h00, decide_true, ↓reduceIte, one_mul]; rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, show h 1 1 = 1 by nlinarith, hh10]
  · ext i j
    change ((if decide (h 0 0 = 1) then (1 : SL(2, ℤ)) else -1).1 *
      (ModularGroup.T ^ (h 0 0 * h 0 1) : SL(2, ℤ)).1) i j = h i j
    rw [h00]; simp only [show ¬(-1 : ℤ) = 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      neg_mul, one_mul, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, show h 1 1 = -1 by nlinarith, hh10]
private lemma gamma0Lift_mul_eq_sign_T_zpow {N : ℕ} (γ : Gamma0 N) (v : Gamma0BottomRow N) :
    ∃ (ε : Bool) (n : ℤ), (gamma0BottomRowLift v : SL(2, ℤ)) * (γ : SL(2, ℤ)) =
      (if ε then (1 : SL(2, ℤ)) else -1) * (ModularGroup.T ^ n : SL(2, ℤ)) *
        (gamma0BottomRowLift (gamma0BottomRowRightAction γ v) : SL(2, ℤ)) := by
  apply sl2_eq_sign_T_zpow_of_same_bottom_row
  have hmul : ∀ j : Fin 2, ((gamma0BottomRowLift v : SL(2, ℤ)) * (γ : SL(2, ℤ))) 1 j =
      v.c * (γ : SL(2, ℤ)) 0 j + v.d * (γ : SL(2, ℤ)) 1 j := fun _ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two, gamma0Lift_bottom_zero, gamma0Lift_bottom_one]
  simp only [gamma0Lift_bottom_zero, gamma0Lift_bottom_one, gamma0BottomRowRightAction]
  split_ifs <;> simp [hmul 0, hmul 1]
private def gamma0BottomRowRightEquiv {N : ℕ} (γ : Gamma0 N) :
    Gamma0BottomRow N ≃ Gamma0BottomRow N :=
  have hcancel : ∀ (γ₁ γ₂ : Gamma0 N), (γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ)) = 1 →
      ∀ v, gamma0BottomRowRightAction γ₂ (gamma0BottomRowRightAction γ₁ v) = v := fun γ₁ γ₂ h v ↦ by
    let w := gamma0BottomRowRightAction γ₂ (gamma0BottomRowRightAction γ₁ v)
    obtain ⟨ε₁, n₁, h1⟩ := gamma0Lift_mul_eq_sign_T_zpow γ₁ v
    obtain ⟨ε₂, n₂, h2⟩ := gamma0Lift_mul_eq_sign_T_zpow γ₂ (gamma0BottomRowRightAction γ₁ v)
    let lift : Gamma0BottomRow N → SL(2, ℤ) := fun u ↦ gamma0BottomRowLift u
    let sgn (ε : Bool) : SL(2, ℤ) := if ε then 1 else -1
    have hcomm : ∀ (ε : Bool) (a : SL(2, ℤ)), a * sgn ε = sgn ε * a := fun ε _ ↦ by
      cases ε <;> simp [sgn]
    exact (eq_of_gamma0Lift_eq_sign_T_zpow (ε := (ε₁ == ε₂)) (n := n₁ + n₂) <| by
      calc lift v = (lift v * (γ₁ : SL(2, ℤ))) * (γ₂ : SL(2, ℤ)) := by rw [mul_assoc, h, mul_one]
        _ = sgn ε₁ * ((ModularGroup.T ^ n₁ : SL(2, ℤ)) * sgn ε₂) *
              (ModularGroup.T ^ n₂ : SL(2, ℤ)) * lift w := by
                rw [h1, mul_assoc, h2]; simp [mul_assoc, sgn, lift, w]
        _ = _ := by
            rw [hcomm, ← mul_assoc, mul_assoc _ (ModularGroup.T ^ n₁), ← _root_.zpow_add]
            cases ε₁ <;> cases ε₂ <;> simp [sgn, lift, w]).symm
  ⟨gamma0BottomRowRightAction γ, gamma0BottomRowRightAction γ⁻¹,
   hcancel γ γ⁻¹ (mul_inv_cancel _), hcancel γ⁻¹ γ (inv_mul_cancel _)⟩
private lemma poincareSeries_gen_slash {k N m : ℕ} {s : ℝ} (hke : Even k) (hs : 0 ≤ s)
    (hks : 2 < (k : ℝ) + 2 * s) (γ : Gamma0 N) :
    (fun τ : ℍ ↦ ∑' v : Gamma0BottomRow N, (poincareSeed m s ∣[(k : ℤ)]
        (gamma0BottomRowLift v : SL(2, ℤ))) τ) ∣[(k : ℤ)] (γ : SL(2, ℤ)) =
    (fun τ : ℍ ↦ ∑' v : Gamma0BottomRow N,
      (poincareSeed m s ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ) := by
  let lift : Gamma0BottomRow N → SL(2, ℤ) := fun v ↦ gamma0BottomRowLift v; ext τ
  rw [SL_slash_apply,
    ← (summable_poincareSeed_slash_gamma0Lift hs hks ((γ : SL(2, ℤ)) • τ)).tsum_mul_right]
  refine (tsum_congr fun v ↦ ?_).trans
    (Equiv.tsum_eq (gamma0BottomRowRightEquiv γ) (fun v ↦ (poincareSeed m s ∣[(k : ℤ)] lift v) τ))
  obtain ⟨ε, n, heq⟩ := gamma0Lift_mul_eq_sign_T_zpow γ v
  rw [show (poincareSeed m s ∣[(k : ℤ)] lift v) ((γ : SL(2, ℤ)) • τ) *
      (denom (γ : SL(2, ℤ)) τ : ℂ) ^ (-(k : ℤ)) =
      (poincareSeed m s ∣[(k : ℤ)] (lift v * (γ : SL(2, ℤ)))) τ by
        rw [SlashAction.slash_mul]; exact (SL_slash_apply _ _ _).symm,
    heq, SlashAction.slash_mul, SlashAction.slash_mul,
    show poincareSeed m s ∣[(k : ℤ)] (if ε then (1 : SL(2, ℤ)) else -1) = poincareSeed m s by
      cases ε
      · exact poincareSeed_slash_neg_one (by exact_mod_cast hke) m s
      · simp [SlashAction.slash_one], poincareSeed_slash_T_zpow]; rfl
/-- Weight-`k` `Γ₀(N)`-slash invariance of `poincareSeriesGamma0` for even `k ≥ 4`. -/
theorem poincareSeriesGamma0_slash_of_mem_Gamma0 {k N m : ℕ} (hk : 4 ≤ k) (hke : Even k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    poincareSeriesGamma0 k N m ∣[(k : ℤ)] γ = poincareSeriesGamma0 k N m :=
  poincareSeries_gen_slash hke le_rfl (by linarith [show (4 : ℝ) ≤ k by exact_mod_cast hk]) ⟨γ, hγ⟩
/-- Weight-`2` `Γ₀(N)`-slash invariance of `poincareSeriesWeightTwoReg` for `s > 0`. -/
theorem poincareSeriesWeightTwoReg_slash_of_mem_Gamma0 {N m : ℕ} {s : ℝ} (hs : 0 < s)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    poincareSeriesWeightTwoReg N m s ∣[(2 : ℤ)] γ = poincareSeriesWeightTwoReg N m s :=
  poincareSeries_gen_slash even_two hs.le (by norm_num; linarith) ⟨γ, hγ⟩
private lemma mdifferentiable_poincareSeriesGamma0 {k N m : ℕ} (hk : 4 ≤ k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (poincareSeriesGamma0 k N m) := by
  let lift : Gamma0BottomRow N → SL(2, ℤ) := fun v ↦ gamma0BottomRowLift v
  have hlu_H : TendstoLocallyUniformly (fun (s : Finset (Gamma0BottomRow N)) (τ : ℍ) ↦
      ∑ v ∈ s, (poincareSeed m 0 ∣[(k : ℤ)] lift v) τ) (poincareSeriesGamma0 k N m) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
    obtain ⟨A, B, hB, hKAB⟩ := subset_verticalStrip_of_isCompact hK
    refine (tendstoUniformlyOn_tsum (((EisensteinSeries.summable_one_div_norm_rpow
      (by exact_mod_cast (by omega : 2 < k) : (2 : ℝ) < (k : ℝ))).comp_injective
      (bottomRow_toVec_injective N)).mul_left (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ))))
      (fun v τ hτ ↦ (norm_poincareSeed_slash_le k m le_rfl (lift v) τ).trans (by
        rw [gamma0Lift_bottom_zero, gamma0Lift_bottom_one]
        simp only [Real.rpow_zero, one_mul, mul_zero, add_zero]
        simpa using @EisensteinSeries.summand_bound_of_mem_verticalStrip τ (k : ℝ)
          (by positivity) ![v.c, v.d] A B hB hτ))).mono hKAB
  rw [mdifferentiable_iff]
  have hlu : TendstoLocallyUniformlyOn (fun (s : Finset (Gamma0BottomRow N)) ↦
      ↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, (poincareSeed m 0 ∣[(k : ℤ)] lift v) τ))
      (↑ₕ(poincareSeriesGamma0 k N m)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe]
    exact (tendstoLocallyUniformlyOn_univ.mpr hlu_H).comp ofComplex (mapsTo_univ _ _)
      (by simpa [ofComplex, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
        ofComplex.continuousOn)
  refine hlu.differentiableOn (Eventually.of_forall fun s z hz ↦ ?_) isOpen_upperHalfPlaneSet
  let F (w : ℂ) : ℂ := ∑ v ∈ s, let g := lift v
    Complex.exp (2 * π * Complex.I * (m : ℂ) * (((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) /
      ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)))) * ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) ^ (-(k : ℤ))
  have hF : DifferentiableAt ℂ F z := DifferentiableAt.fun_sum fun v _ ↦ by
    set g := lift v
    have hne : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by simpa [denom] using denom_ne_zero g ⟨z, hz⟩
    exact (Complex.differentiableAt_exp.comp z ((differentiableAt_const _).mul
      ((((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)).div
      (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _))
      hne))).mul ((((differentiableAt_const _).mul differentiableAt_id).add
        (differentiableAt_const _)).zpow (Or.inl hne))
  have heq : ∀ w : ℂ, 0 < w.im →
      (↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, (poincareSeed m 0 ∣[(k : ℤ)] lift v) τ)) w = F w := fun w hw ↦ by
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, F]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [SL_slash_apply, poincareSeed_zero]; simp [specialLinearGroup_apply, denom]
  exact hF.differentiableWithinAt.congr_of_eventuallyEq (by
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
      with w hw using heq w hw) (heq z hz)
private lemma tsum_inv_norm_pow_c_ne_zero_le {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ∑' p : {c : ℤ // c ≠ 0} × ℤ, ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)‖ ^ (-(k : ℤ)) ≤
      C * τ.im ^ (-(k - 2 : ℤ)) := by
  let w (n : ℤ) : ℝ := if n = 0 then 1 else 4 * ((|(n : ℝ)|) ^ 2)⁻¹
  have hsum_int : ∀ r : ℕ, 2 ≤ r → Summable fun z : ℤ ↦ ((|(z : ℝ)|) ^ r)⁻¹ := fun r hr ↦ by
    have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹ := by
      simpa [Real.rpow_natCast] using
        Real.summable_one_div_nat_rpow.mpr (by exact_mod_cast (by omega : 1 < r) : (1 : ℝ) < r)
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat.congr fun _ ↦ by simp, hnat.congr fun _ ↦ by simp⟩
  have hsum_c : Summable fun c : {c : ℤ // c ≠ 0} ↦ (|(c.1 : ℝ)| ^ (k - 2))⁻¹ :=
    (hsum_int (k - 2) (by omega)).subtype _
  have hsum_n : Summable w := ((hsum_int 2 le_rfl).mul_left 4).congr_cofinite <| by
    filter_upwards [mem_cofinite.mpr (show ({0}ᶜ : Set ℤ)ᶜ.Finite by simp)] with n hn
    simp [w, show n ≠ 0 by simpa using hn]
  refine ⟨(∑' c : {c : ℤ // c ≠ 0}, (|(c.1 : ℝ)| ^ (k - 2))⁻¹) * (∑' n : ℤ, w n),
    mul_nonneg (tsum_nonneg fun _ ↦ by positivity)
      (tsum_nonneg fun _ ↦ by dsimp [w]; split_ifs <;> positivity), fun τ hτ ↦ ?_⟩
  rw [← Equiv.tsum_eq ⟨fun p : {c : ℤ // c ≠ 0} × ℤ ↦ (p.1, p.2 + round (-(p.1.1 * τ.re))),
    fun p ↦ (p.1, p.2 - round (-(p.1.1 * τ.re))), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩]
  have hbound : ∀ p : {c : ℤ // c ≠ 0} × ℤ,
      ‖(p.1.1 : ℂ) * (τ : ℂ) + ((p.2 + round (-(p.1.1 * τ.re)) : ℤ) : ℂ)‖ ^ (-(k : ℤ)) ≤
      τ.im ^ (-(k - 2 : ℤ)) * ((|(p.1.1 : ℝ)| ^ (k - 2))⁻¹ * w p.2) := by
    rintro ⟨⟨c, hc⟩, n⟩; set z : ℂ := (c : ℂ) * (τ : ℂ) + ((n + round (-(c * τ.re)) : ℤ) : ℂ)
    have hcy : 1 ≤ |(c : ℝ)| * τ.im :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.one_le_abs hc) hτ
    have him : |(c : ℝ)| * τ.im ≤ ‖z‖ :=
      (by simp [z, abs_mul, abs_of_pos τ.im_pos] : |(c : ℝ)| * τ.im = |z.im|).le.trans
        (Complex.abs_im_le_norm z)
    rw [_root_.zpow_neg, zpow_natCast, show -(k - 2 : ℤ) = -((k - 2 : ℕ) : ℤ) by omega,
      _root_.zpow_neg, zpow_natCast]; dsimp [w]; by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (pow_pos (lt_of_lt_of_le zero_lt_one (hcy.trans him)) k) (by positivity)]
      exact ((by rw [mul_pow, mul_comm] : _ = (|(c : ℝ)| * τ.im) ^ (k - 2)).le.trans
        (pow_le_pow_right₀ hcy (by omega))).trans (pow_le_pow_left₀ (by positivity) him k)
    · simp only [hn, ↓reduceIte]
      have hre : |(n : ℝ)| / 2 ≤ ‖z‖ := by
        have hz_re : z.re = (n : ℝ) - (-(c * τ.re) - (round (-(c * τ.re)) : ℝ)) := by simp [z]; ring
        have h1 : |(n : ℝ)| - 1 / 2 ≤ |z.re| := by
          rw [hz_re]; linarith [abs_sub_abs_le_abs_sub (n : ℝ) (-(c * τ.re) - round (-(c * τ.re))),
            abs_sub_round (-(c * τ.re))]
        have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        linarith [Complex.abs_re_le_norm z]
      rw [show (τ.im ^ (k - 2))⁻¹ * ((|(c : ℝ)| ^ (k - 2))⁻¹ * (4 * (|(n : ℝ)| ^ 2)⁻¹)) =
          ((|(c : ℝ)| * τ.im) ^ (k - 2) * (|(n : ℝ)| / 2) ^ 2)⁻¹ by
        rw [mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp]
      refine inv_anti₀ (by positivity) ((mul_le_mul (pow_le_pow_left₀ (by positivity) him _)
        (pow_le_pow_left₀ (by positivity) hre 2) (by positivity) (by positivity)).trans_eq ?_)
      rw [← pow_add]; congr 1; omega
  have hprod := (hsum_c.mul_of_nonneg hsum_n (fun _ ↦ by positivity)
    (fun _ ↦ by dsimp [w]; split_ifs <;> positivity)).mul_left (τ.im ^ (-(k - 2 : ℤ)))
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hprod).tsum_le_tsum hbound
    hprod).trans_eq (by rw [tsum_mul_left,
      ← tsum_mul_tsum_of_summable_norm hsum_c.norm hsum_n.norm, mul_comm])
/-- Level-`N` Poincaré series `P_{k,N,m}` (`k ≥ 4` even, `m ≥ 1`) as a cusp form in `S_k(Γ₀(N))`. -/
noncomputable def poincareCuspFormGamma0 (k N m : ℕ) [NeZero N]
    (hk : 4 ≤ k) (hke : Even k) (hm : 0 < m) : CuspForm ((Gamma0 N).map (mapGL ℝ)) (k : ℤ) where
  toFun := poincareSeriesGamma0 k N m
  slash_action_eq' := fun _ ⟨γ, hγ, h⟩ ↦ h ▸ (by
    rw [← coe_GL_eq_mapGL, ← SL_slash]; exact poincareSeriesGamma0_slash_of_mem_Gamma0 hk hke hγ)
  holo' := mdifferentiable_poincareSeriesGamma0 hk
  zero_at_cusps' := by
    intro c hc; obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp ((isCusp_iff_of_relIndex_ne_zero
      (Subgroup.map_le_range _ _) (inferInstance : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex
        𝒮ℒ).relIndex_ne_zero c).mp hc)
    rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl, ← coe_GL_eq_mapGL, ← SL_slash]
    change Tendsto (poincareSeriesGamma0 k N m ∣[(k : ℤ)] γ) atImInfty (𝓝 0)
    obtain ⟨C, _, hC⟩ := tsum_inv_norm_pow_c_ne_zero_le hk
    have hlim : Tendsto (fun τ : ℍ ↦ Real.exp (-2 * π * (m : ℝ) * τ.im) + C * τ.im ^ (-(k - 2 : ℤ)))
        atImInfty (𝓝 (0 + 0)) := Tendsto.add (((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < 2 * π * (m : ℝ)))))
      |>.comp (tendsto_comap (f := UpperHalfPlane.im))).congr fun _ ↦ by dsimp; congr 1; ring)
      (((show Tendsto (fun y : ℝ ↦ C * (y ^ (k - 2))⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : k - 2 ≠ 0)))
          |>.const_mul C).comp (tendsto_comap (f := UpperHalfPlane.im))).congr fun _ ↦ by
          simp [show -(k - 2 : ℤ) = -((k - 2 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast])
    rw [add_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : (1 : ℝ) ≤ τ.im)
    let lift : Gamma0BottomRow N → SL(2, ℤ) := fun v ↦ gamma0BottomRowLift v
    let a (v : Gamma0BottomRow N) : ℂ := (poincareSeed m 0 ∣[(k : ℤ)] (lift v * γ)) τ
    rw [show (poincareSeriesGamma0 k N m ∣[(k : ℤ)] γ) τ = ∑' v, a v by
      rw [SL_slash_apply, poincareSeriesGamma0_def,
        ← (summable_poincareSeriesGamma0 (m := m) hk (γ • τ)).tsum_mul_right]
      exact tsum_congr fun _ ↦ by
        dsimp [a]; rw [SlashAction.slash_mul]; exact (SL_slash_apply ..).symm]
    have hsum_norm : Summable fun v ↦ ‖a v‖ :=
      ((summable_poincareSeriesGamma0 (m := m) hk (γ • τ)).mul_right _).norm.congr fun _ ↦ by
        dsimp [a]; rw [SlashAction.slash_mul]; exact congrArg norm (SL_slash_apply ..).symm
    let p (v : Gamma0BottomRow N) : Prop := (lift v * γ) 1 0 = 0; classical
    have hpart0 : ∑' v : {v // p v}, ‖a v.1‖ ≤ Real.exp (-2 * π * (m : ℝ) * τ.im) := by
      have hunit : ∀ g : SL(2, ℤ), g 1 0 = 0 → g 1 1 = 1 ∨ g 1 1 = -1 := fun g hg ↦
        Int.eq_one_or_neg_one_of_mul_eq_one (show g 1 1 * g 0 0 = 1 by
          have hd := g.prop; rw [Matrix.det_fin_two, hg] at hd; linarith)
      have hsub : Subsingleton {v // p v} := ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ Subtype.ext <| by
        obtain ⟨_, _, hEq⟩ := sl2_eq_sign_T_zpow_of_same_bottom_row (g₁ := lift v₁ * γ)
          (g₂ := lift v₂ * γ) (by
            rcases hunit _ hv₁ with h1 | h1 <;> rcases hunit _ hv₂ with h2 | h2 <;>
              simp [show (lift v₁ * γ) 1 0 = 0 from hv₁, show (lift v₂ * γ) 1 0 =
                0 from hv₂, h1, h2])
        exact eq_of_gamma0Lift_eq_sign_T_zpow (by
          simpa [lift, mul_assoc] using congrArg (· * γ⁻¹) hEq)⟩
      by_cases hne : Nonempty {v // p v}
      · obtain ⟨v₀⟩ := hne; rw [tsum_eq_single v₀ fun v hv ↦ absurd (Subsingleton.elim v v₀) hv]
        set g₀ := lift v₀.1 * γ; have hden : ‖denom g₀ τ‖ = 1 := by
          rw [show denom g₀ τ = (g₀ 1 1 : ℂ) by simp [denom, show g₀ 1 0 = 0 from v₀.2]]
          rcases hunit g₀ v₀.2 with h1 | h1 <;> simp [h1]
        rw [show a v₀.1 = (poincareSeed m 0 ∣[(k : ℤ)] g₀) τ from rfl, SL_slash_apply, norm_mul,
          poincareSeed_zero, norm_exp_two_pi_I_mul, show (g₀ • τ).im = τ.im by
            rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, hden]; simp,
          norm_zpow, hden, _root_.one_zpow, mul_one]
      · let _ : IsEmpty {v // p v} := not_nonempty_iff.mp hne; rw [tsum_empty]; positivity
    have hpart1 : ∑' v : {v // ¬ p v}, ‖a v.1‖ ≤ C * τ.im ^ (-(k - 2 : ℤ)) := by
      let f : {v // ¬ p v} → {c : ℤ // c ≠ 0} × ℤ :=
        fun v ↦ (⟨(lift v.1 * γ) 1 0, v.2⟩, (lift v.1 * γ) 1 1)
      have hf_inj : Function.Injective f := fun ⟨v₁, _⟩ ⟨v₂, _⟩ hEq ↦ by
        have hrow : ∀ j : Fin 2, lift v₁ 1 j = lift v₂ 1 j := fun j ↦ by
          have hmul : ∀ g : SL(2, ℤ), g.1 = (g * γ).1 * (γ⁻¹ : SL(2, ℤ)).1 := fun g ↦
            congrArg Subtype.val (by simp [mul_assoc] : g = (g * γ) * γ⁻¹)
          change (lift v₁).1 1 j = (lift v₂).1 1 j; rw [hmul (lift v₁), hmul (lift v₂)]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          exact congrArg₂ (· + ·) (congrArg (· * _) (congrArg (fun x ↦ x.1.1) hEq))
            (congrArg (· * _) (congrArg Prod.snd hEq))
        exact Subtype.ext (Gamma0BottomRow.ext (hrow 0) (hrow 1))
      have hsum_all : Summable fun q : {c : ℤ // c ≠ 0} × ℤ ↦
          ‖(q.1.1 : ℂ) * (τ : ℂ) + (q.2 : ℂ)‖ ^ (-(k : ℤ)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ by
          simpa [← Real.rpow_intCast] using
            EisensteinSeries.summand_bound (z := τ) (k := (k : ℝ)) (by positivity) ![q.1.1, q.2])
          (((EisensteinSeries.summable_one_div_norm_rpow
            (by exact_mod_cast (by omega : 2 < k) : (2 : ℝ) < (k : ℝ))).mul_left
            (EisensteinSeries.r τ ^ (-(k : ℝ)))).comp_injective
            (fun (a b : {c : ℤ // c ≠ 0} × ℤ) h ↦
              Prod.ext (Subtype.ext (congrFun h 0)) (congrFun h 1)))
      exact (((hsum_norm.subtype _).tsum_le_tsum (fun v ↦ by
        simpa [a, f, ← Real.rpow_intCast] using
          norm_poincareSeed_slash_le k m le_rfl (lift v.1 * γ) τ)
        (hsum_all.comp_injective hf_inj)).trans (Summable.tsum_le_tsum_of_inj f hf_inj
          (fun _ _ ↦ zpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl)
          (hsum_all.comp_injective hf_inj) hsum_all)).trans (hC τ hτ)
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_subtype_add_tsum_subtype_compl hsum_norm {v | p v} ▸ add_le_add hpart0 hpart1)
/-- Pointwise evaluation of `poincareCuspFormGamma0`. -/
@[simp] theorem poincareCuspFormGamma0_apply (k N m : ℕ) [NeZero N]
    (hk : 4 ≤ k) (hke : Even k) (hm : 0 < m) (τ : ℍ) :
    poincareCuspFormGamma0 k N m hk hke hm τ = poincareSeriesGamma0 k N m τ := by rfl
/-! #### Rankin--Selberg unfolding and Sturm's `k > 2` holomorphic projection formula -/

private def pslTSubgroup : Subgroup PSL(2, ℤ) := Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ))
private lemma pslTSubgroup_le_gamma0 (N : ℕ) :
    pslTSubgroup ≤ (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) :=
  Subgroup.zpowers_le.mpr
    (Subgroup.mem_map_of_mem _ (mem_Gamma0_iff_dvd.mpr (by simp [ModularGroup.T])))
private lemma pslT_zpow_smul (n : ℤ) (τ : ℍ) :
    ((ModularGroup.T : PSL(2, ℤ)) ^ n) • τ = (ModularGroup.T ^ n : SL(2, ℤ)) • τ := by
  let mk : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  change (mk ModularGroup.T ^ n) • τ = _; rw [← map_zpow mk]; rfl
private lemma stripZeroOne_measurableSet : MeasurableSet {τ : ℍ | 0 < τ.re ∧ τ.re < 1} :=
  ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).measurableSet
private lemma isFundamentalDomain_stripZeroOne :
    IsFundamentalDomain pslTSubgroup {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume := by
  refine IsFundamentalDomain.mk'' stripZeroOne_measurableSet.nullMeasurableSet ?_ ?_ fun g ↦
    (measurePreserving_smul g volume).quasiMeasurePreserving
  · rw [ae_iff]; refine measure_mono_null (t := ⋃ n : ℤ, UpperHalfPlane.coe ⁻¹'
        (Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ univ))) (fun τ hτ ↦ ?_)
      (measure_iUnion_null fun _ ↦ volume_preimage_coe_null <| by
        rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.prod (measurableSet_singleton _) MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
    by_contra hnot; have hne : ∀ n : ℤ, τ.re ≠ (n : ℝ) := fun n hn ↦
      hnot (mem_iUnion.mpr ⟨n, by simpa [Complex.measurableEquivRealProd] using hn⟩)
    let m : ℤ := -⌊τ.re⌋
    have hact : ((⟨(ModularGroup.T : PSL(2, ℤ)) ^ m, ⟨m, rfl⟩⟩ : pslTSubgroup) • τ) =
        ((m : ℝ) +ᵥ τ : ℍ) := by
      change ((ModularGroup.T : PSL(2, ℤ)) ^ m) • τ = _; rw [pslT_zpow_smul, modular_T_zpow_smul]
    have hre : ((m : ℝ) +ᵥ τ : ℍ).re = τ.re - ⌊τ.re⌋ := by
      change (((m : ℝ) : ℂ) + (τ : ℂ)).re = _; simp only [m, Int.cast_neg, Complex.add_re,
        Complex.ofReal_re]; change -(⌊τ.re⌋ : ℝ) + τ.re = _; ring
    exact hτ ⟨⟨(ModularGroup.T : PSL(2, ℤ)) ^ m, ⟨m, rfl⟩⟩, hact ▸
      ⟨hre ▸ sub_pos.mpr (lt_of_le_of_ne (Int.floor_le τ.re) (hne _).symm),
       hre ▸ by linarith [Int.lt_floor_add_one τ.re]⟩⟩
  · intro g hg; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hn0 : n ≠ 0 := fun h0 ↦ hg (Subtype.ext (by rw [← hn, h0, zpow_zero]; rfl))
    refine Disjoint.aedisjoint (disjoint_left.mpr fun _ hτ1 hτ2 ↦ ?_)
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hτ1; have hre : (g • w).re = (n : ℝ) + w.re := by
      rw [show g • w = ((n : ℝ) +ᵥ w : ℍ) by
        change (g : PSL(2, ℤ)) • w = _; rw [← hn, pslT_zpow_smul, modular_T_zpow_smul]]
      change (((n : ℝ) : ℂ) + (w : ℂ)).re = _; simp
    rw [mem_ofPred_eq, hre] at hτ2
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rcases le_or_gt (0 : ℝ) (n : ℝ) with h | h
    · rw [abs_of_nonneg h] at h1; linarith [hw.1, hτ2.2]
    · rw [abs_of_neg h] at h1; linarith [hw.2, hτ2.1]
private lemma isFundamentalDomain_iUnion_gamma0Lift_smul_DN (N : ℕ) :
    IsFundamentalDomain pslTSubgroup (⋃ v : Gamma0BottomRow N, (gamma0BottomRowLift v : SL(2, ℤ)) •
      (⋃ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (𝒟ᵒ : Set ℍ))) volume := by
  let mk : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  let lift : Gamma0BottomRow N → SL(2, ℤ) := fun v ↦ gamma0BottomRowLift v
  set H_N : Subgroup PSL(2, ℤ) := (Gamma0 N).map mk
  set D_N : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (𝒟ᵒ : Set ℍ)
  have hDN := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
  let r : Gamma0BottomRow N → H_N := fun v ↦
    ⟨mk (lift v), Subgroup.mem_map_of_mem _ (gamma0BottomRowLift v).2⟩
  have hbij : Function.Bijective fun v : Gamma0BottomRow N ↦
      (QuotientGroup.mk (r v)⁻¹ : H_N ⧸ pslTSubgroup.subgroupOf H_N) := by
    refine ⟨fun v₁ v₂ hEq ↦ ?_, fun q ↦ ?_⟩
    · rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hEq
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hEq
      have hpsl : mk (lift v₁ * (lift v₂)⁻¹) = mk (ModularGroup.T ^ n : SL(2, ℤ)) := by
        simpa [r, mk, map_mul, map_inv, map_zpow] using hn.symm
      simp only [mk, QuotientGroup.mk'_apply, QuotientGroup.eq,
        SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hpsl
      rcases hpsl with h1 | h1
      · exact eq_of_gamma0Lift_eq_sign_T_zpow (ε := true) (n := n)
          (by simpa [lift, mul_assoc] using congrArg (· * lift v₂) (inv_mul_eq_one.mp h1))
      · have h2 := congrArg (fun x ↦ lift v₁ * (lift v₂)⁻¹ * x) h1
        simp only [mul_inv_cancel_left, mul_neg, mul_one] at h2
        exact eq_of_gamma0Lift_eq_sign_T_zpow (ε := false) (n := n) (by
          simpa [lift, mul_assoc, neg_mul] using congrArg (· * lift v₂) (congrArg Neg.neg h2.symm))
    · induction q using Quotient.inductionOn with | h x =>
        obtain ⟨γ, hγ, hx⟩ := x.2; set g : SL(2, ℤ) := γ⁻¹
        have hcop : IsCoprime (g 1 0) (g 1 1) :=
          ⟨-(g 0 1), g 0 0, by have hd := g.prop; rw [Matrix.det_fin_two] at hd; linarith⟩
        have hdvd : (N : ℤ) ∣ g 1 0 := mem_Gamma0_iff_dvd.mp ((Gamma0 N).inv_mem hγ)
        have hne : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
          by_contra h; push Not at h; rw [h.1, h.2] at hcop
          exact absurd (Int.isCoprime_iff_gcd_eq_one.mp hcop) (by decide)
        let v : Gamma0BottomRow N :=
          if hpos : 0 < g 1 0 ∨ (g 1 0 = 0 ∧ 0 < g 1 1) then ⟨g 1 0, g 1 1, hcop, hdvd, hpos⟩
          else ⟨-(g 1 0), -(g 1 1), hcop.neg_left.neg_right, dvd_neg.mpr hdvd, by omega⟩
        refine ⟨v, ?_⟩; rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        obtain ⟨ε, n, hEq⟩ := sl2_eq_sign_T_zpow_of_same_bottom_row (g₁ := lift v) (g₂ := g) (by
          simp only [lift, gamma0Lift_bottom_zero, gamma0Lift_bottom_one, v]; split_ifs <;> simp)
        refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
        have hsign : mk (if ε then (1 : SL(2, ℤ)) else -1) = 1 := by
          cases ε
          · exact (QuotientGroup.eq_one_iff _).mpr
              (SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))
          · exact map_one mk
        change (ModularGroup.T : PSL(2, ℤ)) ^ n = ((r v)⁻¹⁻¹ * x : H_N)
        rw [inv_inv, Subgroup.coe_mul, ← hx]; change mk ModularGroup.T ^ n = mk (lift v) * mk γ
        rw [← map_mul mk, show lift v * γ = (if ε then (1 : SL(2, ℤ)) else -1) *
            (ModularGroup.T ^ n : SL(2, ℤ)) by simpa [g, mul_assoc] using congrArg (· * γ) hEq,
          map_mul mk, hsign, one_mul, map_zpow mk]
  have hfd := (hDN.iUnion_smul_of_transversal (fun v ↦ hDN.nullMeasurableSet_smul (r v))
    hbij).of_subgroupOf
  rw [inf_eq_left.mpr (pslTSubgroup_le_gamma0 N)] at hfd
  exact (iUnion_congr fun v ↦ SpecialLinearGroup.pslMk_smul_set (lift v) D_N) ▸ hfd
private lemma stripZeroOne_map_comap :
    Measure.map (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe)
      ((volume.comap UpperHalfPlane.coe).restrict {τ : ℍ | 0 < τ.re ∧ τ.re < 1}) =
    (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  have himg : UpperHalfPlane.coe '' {τ : ℍ | 0 < τ.re ∧ τ.re < 1} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
    Set.ext fun w ↦ ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ ⟨hτ, τ.im_pos⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨w, h2⟩, h1, rfl⟩⟩
  rw [← Measure.map_map Complex.measurableEquivRealProd.measurable
      measurableEmbedding_coe.measurable,
    show Measure.map UpperHalfPlane.coe ((volume.comap UpperHalfPlane.coe).restrict
        {τ : ℍ | 0 < τ.re ∧ τ.re < 1}) = (volume : Measure ℂ).restrict (UpperHalfPlane.coe ''
          {τ : ℍ | 0 < τ.re ∧ τ.re < 1}) by
      rw [← Measure.restrict_restrict_of_subset (image_subset_range _ _),
        ← measurableEmbedding_coe.map_comap (volume : Measure ℂ), Measure.restrict_map
          measurableEmbedding_coe.measurable (measurableEmbedding_coe.measurableSet_image.mpr
            stripZeroOne_measurableSet), isOpenEmbedding_coe.injective.preimage_image],
    himg, ← Measure.restrict_map Complex.measurableEquivRealProd.measurable
      (measurableSet_Ioo.prod measurableSet_Ioi),
    Complex.volume_preserving_equiv_real_prod.map_eq, Measure.volume_eq_prod]
private lemma stripZeroOne_pt_eq (f : ℍ → ℂ) (τ : ℍ) :
    ((1 / NNReal.mk τ.im τ.im_pos.le : NNReal) ^ 2) • f τ = (fun p : ℝ × ℝ ↦ (1 / p.2 ^ 2 : ℝ) •
      f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
      ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) τ) := by
  have h1 : Complex.measurableEquivRealProd (τ : ℂ) = (τ.re, τ.im) := rfl
  have h2 : ((τ.re : ℂ) + (τ.im : ℂ) * Complex.I) = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  simp only [Function.comp_apply, h1, h2, ofComplex_apply, NNReal.smul_def, one_div, inv_pow,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_mk]
private lemma stripZeroOne_integrableOn_iff (f : ℍ → ℂ) :
    IntegrableOn f {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume ↔ IntegrableOn (fun p : ℝ × ℝ ↦
      (1 / p.2 ^ 2 : ℝ) • f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
  have he := Complex.measurableEquivRealProd.measurableEmbedding.comp measurableEmbedding_coe
  rw [volume_def, IntegrableOn, restrict_withDensity stripZeroOne_measurableSet,
    integrable_withDensity_iff_integrable_smul (by fun_prop), IntegrableOn,
    ← stripZeroOne_map_comap, he.integrable_map_iff]
  exact ⟨fun h ↦ h.congr (Eventually.of_forall (stripZeroOne_pt_eq f)),
    fun h ↦ h.congr (Eventually.of_forall fun τ ↦ (stripZeroOne_pt_eq f τ).symm)⟩
private lemma setIntegral_stripZeroOne (f : ℍ → ℂ) :
    ∫ τ in {τ : ℍ | 0 < τ.re ∧ τ.re < 1}, f τ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ),
      (1 / p.2 ^ 2 : ℝ) • f (ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      ∂(volume.prod volume) := by
  have he := Complex.measurableEquivRealProd.measurableEmbedding.comp measurableEmbedding_coe
  rw [volume_def, setIntegral_withDensity_eq_setIntegral_smul (by fun_prop) _
      stripZeroOne_measurableSet, ← stripZeroOne_map_comap, he.integral_map]
  exact integral_congr_ae (Eventually.of_forall (stripZeroOne_pt_eq f))
private lemma setIntegral_stripZeroOne_petersson {k m : ℕ} {s : ℝ} {F : ℍ → ℂ}
    (hint : IntegrableOn (petersson (k : ℤ) (poincareSeed m s) F)
      {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume) :
    ∫ τ in {τ : ℍ | 0 < τ.re ∧ τ.re < 1}, petersson (k : ℤ) (poincareSeed m s) F τ =
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ ((k : ℝ) - 2 + s) : ℝ) : ℂ) := by
  let pt (x y : ℝ) : ℍ := ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)
  let Fp (p : ℝ × ℝ) : ℂ := (1 / p.2 ^ 2 : ℝ) • petersson (k : ℤ) (poincareSeed m s) F (pt p.1 p.2)
  rw [setIntegral_stripZeroOne]
  change ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), Fp p ∂(volume.prod volume) = _
  rw [← setIntegral_prod_swap, setIntegral_prod (fun z ↦ Fp z.swap)
    ((stripZeroOne_integrableOn_iff _).mp hint).swap]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy0 : 0 < y) ↦ ?_
  have hinner : EqOn (fun x : ℝ ↦ Fp (x, y)) (fun x : ℝ ↦ (F (pt x y) *
      Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ))) *
      (Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ ((k : ℝ) - 2 + s) : ℝ) : ℂ)))
      (Ioo 0 1) := fun x _ ↦ by
    have hcoe' : ((pt x y : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos (by simp [hy0]))
    have him' : (pt x y).im = y := by rw [← coe_im, hcoe']; simp
    simp only [Fp, petersson, poincareSeed, him', hcoe', Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (Complex.exp (2 * ↑π * Complex.I * ↑m * (↑x + ↑y * Complex.I))) =
        Complex.exp (-2 * π * Complex.I * (m : ℂ) * (x : ℂ)) *
          Complex.exp (-(2 * π * (m : ℝ) * y : ℝ) : ℂ) by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      push_cast; ring_nf; rw [Complex.I_sq]; ring]
    have hy_pow : ((1 / y ^ 2 : ℝ) : ℂ) * ((y ^ s : ℝ) : ℂ) * ((y : ℂ) ^ (k : ℤ)) =
        ((y ^ ((k : ℝ) - 2 + s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [one_div, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy0.le, ← Real.rpow_intCast,
        ← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; push_cast; ring
    linear_combination (F (pt x y) * Complex.exp (-2 * ↑π * Complex.I * ↑m * ↑x) *
      Complex.exp (-↑(2 * π * ↑m * y))) * hy_pow
  change ∫ x in Ioo (0 : ℝ) 1, Fp (x, y) = _
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    fourierSliceCoeff_of_pos F (m : ℤ) hy0]; simp only [pt, Int.cast_natCast, mul_assoc]
private lemma unfold_poincareSeries_petersson {k N m : ℕ} [NeZero N] {s : ℝ}
    (hs : 0 ≤ s) (hks : 2 < (k : ℝ) + 2 * s) {F : ℍ → ℂ}
    (hFΓ : ∀ γ ∈ Gamma0 N, F ∣[(k : ℤ)] γ = F)
    (hFint : IntegrableOn (petersson (k : ℤ) (poincareSeed m s) F)
      {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume) :
    ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, peterssonInner (k : ℤ) 𝒟
        ((fun τ : ℍ ↦ ∑' v : Gamma0BottomRow N,
          (poincareSeed m s ∣[(k : ℤ)] (gamma0BottomRowLift v : SL(2, ℤ))) τ)
            ∣[(k : ℤ)] (q.out)⁻¹) (F ∣[(k : ℤ)] (q.out)⁻¹) =
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ ((k : ℝ) - 2 + s) : ℝ) : ℂ) := by
  let lift : Gamma0BottomRow N → SL(2, ℤ) := fun v ↦ gamma0BottomRowLift v
  let gGL (v : Gamma0BottomRow N) : GL (Fin 2) ℝ := mapGL ℝ (lift v)
  set P : ℍ → ℂ := fun τ ↦ ∑' v, (poincareSeed m s ∣[(k : ℤ)] lift v) τ
  set φ : ℍ → ℂ := petersson (k : ℤ) (poincareSeed m s) F
  let ψ (v : Gamma0BottomRow N) : ℍ → ℂ := petersson (k : ℤ) (poincareSeed m s ∣[(k : ℤ)] lift v) F
  set D_N : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (𝒟ᵒ : Set ℍ)
  set U : Set ℍ := ⋃ v : Gamma0BottomRow N, lift v • D_N
  have hinv_T : ∀ (g : pslTSubgroup) (τ : ℍ), φ (g • τ) = φ τ := fun g τ ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    rw [show g • τ = (ModularGroup.T ^ n : SL(2, ℤ)) • τ by
      change (g : PSL(2, ℤ)) • τ = _; rw [← hn, pslT_zpow_smul]]; dsimp only [φ]
    rw [← petersson_slash_SL, poincareSeed_slash_T_zpow,
      hFΓ _ ((Gamma0 N).zpow_mem (mem_Gamma0_iff_dvd.mpr (by simp [ModularGroup.T])) n)]
  have hUint : IntegrableOn φ U volume :=
    ((isFundamentalDomain_iUnion_gamma0Lift_smul_DN N).integrableOn_iff
      isFundamentalDomain_stripZeroOne hinv_T).mpr hFint
  have hDN := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 N)
  have hnull_v : ∀ v, NullMeasurableSet (lift v • D_N) volume := fun v ↦
    preimage_smul_inv (lift v) D_N ▸ hDN.nullMeasurableSet.preimage
      (measurePreserving_smul (lift v)⁻¹ volume).quasiMeasurePreserving
  have hdisj_v : Pairwise (Function.onFun (AEDisjoint volume) fun v ↦ lift v • D_N) :=
    fun v₁ v₂ hne ↦ by
      have hp1 : (lift v₁ : PSL(2, ℤ)) ≠ (lift v₂ : PSL(2, ℤ)) := fun hEq ↦ by
        rw [QuotientGroup.eq, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hEq
        rcases hEq with h1 | h1
        · exact hne (eq_of_gamma0Lift_eq_sign_T_zpow (ε := true) (n := 0)
            (by simp [lift, inv_mul_eq_one.mp h1]))
        · exact hne (eq_of_gamma0Lift_eq_sign_T_zpow (ε := false) (n := 0) (by
            simpa [lift, mul_assoc] using congrArg (lift v₁ * ·) h1)).symm
      change AEDisjoint volume (lift v₁ • D_N) (lift v₂ • D_N)
      rw [← SpecialLinearGroup.pslMk_smul_set, ← SpecialLinearGroup.pslMk_smul_set]
      exact hDN.aedisjoint_smul_of_inv_mul_mem
        (measurePreserving_smul _ volume).quasiMeasurePreserving (Subgroup.mul_mem _
          (Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ (gamma0BottomRowLift v₁).2))
          (Subgroup.mem_map_of_mem _ (gamma0BottomRowLift v₂).2)) hp1
  have hterm_eq : ∀ v τ, ψ v τ = φ (lift v • τ) := fun v τ ↦ by
    change petersson (k : ℤ) (poincareSeed m s ∣[(k : ℤ)] lift v) F τ = _
    conv_lhs => rw [← hFΓ _ (gamma0BottomRowLift v).2]; exact petersson_slash_SL (k : ℤ) _ _ _ τ
  have hP_eq : ∀ τ, petersson (k : ℤ) P F τ = ∑' v, ψ v τ := fun τ ↦ by
    have hsum' : Summable fun v ↦ (starRingEnd ℂ) ((poincareSeed m s ∣[(k : ℤ)] lift v) τ) :=
      (summable_poincareSeed_slash_gamma0Lift hs hks τ).map Complex.conjCLE
        Complex.conjCLE.continuous
    simp only [petersson, ψ]
    rw [show (starRingEnd ℂ) (P τ) = ∑' v, (starRingEnd ℂ) ((poincareSeed m s ∣[(k : ℤ)] lift v) τ)
      from Complex.conjCLE.map_tsum, ← hsum'.tsum_mul_right,
      ← (hsum'.mul_right (F τ)).tsum_mul_right]
  have hpre (v) : (fun τ : ℍ ↦ gGL v • τ) ⁻¹' (gGL v • D_N) = D_N :=
    Set.ext fun _ ↦ by simp [mem_smul_set]
  have hmp (v) : MeasurePreserving (fun τ : ℍ ↦ gGL v • τ) volume volume :=
    measurePreserving_smul (lift v) volume
  have hlint_fin : ∑' v, ∫⁻ τ in D_N, ‖ψ v τ‖ₑ ∂volume ≠ ⊤ := by
    simp_rw [show ∀ v, ∫⁻ τ in D_N, ‖ψ v τ‖ₑ ∂volume = ∫⁻ τ in lift v • D_N, ‖φ τ‖ₑ ∂volume from
      fun v ↦ by
        simp_rw [hterm_eq v]; rw [ModularGroup.sl_smul_set]
        have hEq := (hmp v).setLIntegral_comp_preimage_emb
          (Homeomorph.smul (gGL v)).measurableEmbedding (fun τ ↦ ‖φ τ‖ₑ) (gGL v • D_N)
        rwa [hpre v] at hEq]
    rw [← lintegral_iUnion₀ hnull_v hdisj_v]; exact hUint.2.ne
  have hmeas_v : ∀ v, AEStronglyMeasurable (ψ v) (volume.restrict D_N) := fun v ↦ by
    have hsub := hUint.mono_set (subset_iUnion _ v); rw [ModularGroup.sl_smul_set] at hsub
    have hcomp := hsub.aestronglyMeasurable.comp_measurePreserving
      ((hmp v).restrict_preimage_emb (Homeomorph.smul (gGL v)).measurableEmbedding (gGL v • D_N))
    rw [hpre v] at hcomp; exact hcomp.congr (Eventually.of_forall fun τ ↦ (hterm_eq v τ).symm)
  have hP_int_DN : IntegrableOn (petersson (k : ℤ) P F) D_N volume :=
    ⟨(AEStronglyMeasurable.tsum hmeas_v).congr (Eventually.of_forall fun τ ↦ (hP_eq τ).symm),
      lt_of_le_of_lt (by
        rw [← lintegral_tsum fun v ↦ (hmeas_v v).eNorm]
        exact lintegral_mono fun τ ↦ by rw [hP_eq τ]; exact eNorm_tsum_le_tsum_eNorm)
        (lt_top_iff_ne_top.mpr hlint_fin)⟩
  rw [show ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, peterssonInner (k : ℤ) 𝒟
        (P ∣[(k : ℤ)] (q.out)⁻¹) (F ∣[(k : ℤ)] (q.out)⁻¹) = ∫ τ in D_N, petersson (k : ℤ) P F τ by
      rw [integral_iUnion_fintype (fun q ↦ (ModularGroup.isOpen_smul_fdo _).measurableSet)
        (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter (Gamma0 N))
        (fun q ↦ hP_int_DN.mono_set (subset_iUnion (fun q' : SL(2, ℤ) ⧸ (Gamma0 N).withCenter ↦
          ((q'.out : SL(2, ℤ)))⁻¹ • (𝒟ᵒ : Set ℍ)) q))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hae : ((q.out : SL(2, ℤ)))⁻¹ • (𝒟 : Set ℍ) =ᵐ[volume]
          ((q.out : SL(2, ℤ)))⁻¹ • (𝒟ᵒ : Set ℍ) := by
        rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
        exact (smul_set_ae_eq _).mpr ModularGroup.fd_ae_eq_fdo
      rw [peterssonInner_slash_slash_SL, peterssonInner_congr_set hae, peterssonInner_def]]
  calc ∫ τ in D_N, petersson (k : ℤ) P F τ = ∫ τ in D_N, ∑' v, ψ v τ := by simp_rw [hP_eq]
    _ = ∑' v, ∫ τ in D_N, ψ v τ := integral_tsum hmeas_v hlint_fin
    _ = ∑' v, ∫ τ in lift v • D_N, φ τ := tsum_congr fun v ↦ by
        have h := peterssonInner_slash_slash_SL (k : ℤ) (lift v) D_N (poincareSeed m s) F
        rw [hFΓ _ (gamma0BottomRowLift v).2] at h; simpa only [peterssonInner_def] using h
    _ = ∫ τ in U, φ τ := (integral_iUnion_ae hnull_v hdisj_v hUint).symm
    _ = ∫ τ in {τ : ℍ | 0 < τ.re ∧ τ.re < 1}, φ τ :=
        (isFundamentalDomain_iUnion_gamma0Lift_smul_DN N).setIntegral_eq
          isFundamentalDomain_stripZeroOne hinv_T
    _ = _ := setIntegral_stripZeroOne_petersson hFint
/-- Every holomorphic cusp form `g ∈ S_k(Γ₀(N))` satisfies strip unfolding integrability. -/
theorem integrableOn_strip_petersson_of_cuspForm {k N m : ℕ} [NeZero N] {s : ℝ}
    (hm : 0 < m) (hks : 2 < (k : ℝ) + 2 * s)
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) (k : ℤ)) :
    IntegrableOn (petersson (k : ℤ) (poincareSeed m s) (g : ℍ → ℂ))
      {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume := by
  rw [stripZeroOne_integrableOn_iff]; obtain ⟨C, hC⟩ := CuspFormClass.exists_bound g
  set r : ℝ := (k : ℝ) / 2 + s - 2; set A : ℝ := 2 * π * (m : ℝ); set M : ℝ := max C 0
  have hA : 0 < A := by positivity
  have hInt_y : IntegrableOn (fun y : ℝ ↦ M * (Real.exp (-(A * y)) * y ^ r)) (Ioi 0) volume := by
    have hreal : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ r) (Ioi 0) volume :=
      (Complex.GammaIntegral_convergent (s := ((r + 1 : ℝ) : ℂ)) (by simpa [r] using by linarith))
        |>.re.congr_fun (fun u hu ↦ by
          simp only [RCLike.re_to_complex]; rw [show ((r + 1 : ℝ) : ℂ) - 1 = (r : ℂ) by
            push_cast; ring, ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_mul, Complex.ofReal_re])
        measurableSet_Ioi
    exact (IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ ↦ Real.exp (-u) * u ^ r) (c := 0) hA).mpr (by simpa using hreal)).const_mul
      (A ^ r)⁻¹) (fun y hy ↦ by
        rw [Real.mul_rpow hA.le hy.le]; field_simp [(Real.rpow_pos_of_pos hA r).ne'])
      measurableSet_Ioi).const_mul M
  have hInt_prod : IntegrableOn (fun p : ℝ × ℝ ↦ M * (Real.exp (-(A * p.2)) * p.2 ^ r))
      (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa [one_mul] using (integrableOn_const (C := (1 : ℝ)) (s := Ioo (0 : ℝ) 1) (μ := volume)
      (hs := by simp)).mul_prod hInt_y
  have hcont : Continuous (petersson (k : ℤ) (poincareSeed m s) (g : ℍ → ℂ)) :=
    petersson_continuous (k : ℤ) ((Complex.continuous_exp.comp
      (continuous_const.mul continuous_coe)).mul (Complex.continuous_ofReal.comp
        (continuous_im.rpow_const fun τ ↦ Or.inl τ.im_pos.ne'))) (ModularFormClass.continuous g)
  have hcont_ofC : ContinuousOn (fun p : ℝ × ℝ ↦ ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr <|
    (((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp
      continuous_snd).mul (continuous_const (y := Complex.I)))).continuousOn).congr fun p hp ↦ by
        dsimp; rw [ofComplex_apply_of_im_pos (by simpa using hp.2)]
  refine hInt_prod.mono' (((continuousOn_const.div (continuousOn_snd.pow 2)
      fun p (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ↦ pow_ne_zero 2 hp.2.ne').smul
      (hcont.comp_continuousOn hcont_ofC)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
  have hy : 0 < p.2 := hp.2; set τ : ℍ := ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hτim : τ.im = p.2 := by dsimp [τ]; rw [ofComplex_apply_of_im_pos (by simp [hy])]; simp
  have hgb : ‖g τ‖ ≤ M / p.2 ^ ((k : ℝ) / 2) := (hC τ).trans (by
    rw [hτim]; push_cast; exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / p.2 ^ 2), petersson, norm_mul,
    Complex.norm_conj, poincareSeed, Complex.norm_real, norm_exp_two_pi_I_mul, norm_zpow, hτim,
    Real.norm_of_nonneg (Real.rpow_nonneg hy.le s), Real.norm_of_nonneg hy.le]
  calc _ ≤ (1 / p.2 ^ 2) * (Real.exp (-2 * π * (m : ℝ) * p.2) * p.2 ^ s *
            (M / p.2 ^ ((k : ℝ) / 2)) * p.2 ^ (k : ℤ)) := by gcongr
    _ = M * (Real.exp (-(A * p.2)) * p.2 ^ r) := by
        have hy_eq : (1 / p.2 ^ 2) * (p.2 ^ s * (p.2 ^ ((k : ℝ) / 2))⁻¹ * p.2 ^ (k : ℤ)) =
            p.2 ^ r := by
          rw [one_div, ← Real.rpow_natCast p.2 2, ← Real.rpow_neg hy.le, ← Real.rpow_neg hy.le,
            ← Real.rpow_intCast, ← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add hy]
          congr 1; simp only [r]; push_cast; ring
        rw [show -(A * p.2) = -2 * π * (m : ℝ) * p.2 by simp only [A]; ring]
        linear_combination M * Real.exp (-2 * π * (m : ℝ) * p.2) * hy_eq
section
variable {k N m : ℕ} [NeZero N] (hk : 4 ≤ k) (hke : Even k) (hm : 0 < m) {F : ℍ → ℂ}
  (hFΓ : ∀ γ ∈ Gamma0 N, F ∣[(k : ℤ)] γ = F)
  (hFint : IntegrableOn (petersson (k : ℤ) (poincareSeed m 0) F)
    {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume)
include hk hke hm hFΓ hFint
/-- **Rankin--Selberg unfolding for level-`N` Poincaré series (`k ≥ 4` even)**. -/
theorem peterssonInnerGamma0_poincareCuspFormGamma0 :
    peterssonInnerGamma0 (k : ℤ) N (poincareCuspFormGamma0 k N m hk hke hm) F =
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ (k - 2) : ℝ) : ℂ) := by
  have h := unfold_poincareSeries_petersson (k := k) (N := N) (m := m) (s := 0) le_rfl
    (by linarith [show (4 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) hFΓ hFint
  rw [peterssonInnerGamma0_def, show (poincareCuspFormGamma0 k N m hk hke hm : ℍ → ℂ) = _ from
      funext fun τ ↦ (poincareCuspFormGamma0_apply ..).trans (poincareSeriesGamma0_def ..), h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [show ((k : ℝ) - 2 + 0) = ((k - 2 : ℕ) : ℝ) by
      rw [add_zero, Nat.cast_sub (by omega)]; norm_num, Real.rpow_natCast]
/-- **Sturm's `k > 2` holomorphic projection Fourier-coefficient theorem**. -/
theorem qExpansion_coeff_holomorphicProj_eq_sturmHolProjCoeff
    (hFpet : IsPeterssonIntegrableGamma0 (k : ℤ) N F) :
    (qExpansion 1 (holomorphicProj (k : ℤ) N F)).coeff m = sturmHolProjCoeff k F m := by
  set P := poincareCuspFormGamma0 k N m hk hke hm; set h := holomorphicProj (k : ℤ) N F
  have hpair : peterssonInnerGamma0 (k : ℤ) N P (h : ℍ → ℂ) = peterssonInnerGamma0 (k : ℤ) N P F :=
    (peterssonInnerGamma0_of_cuspForm ..).trans (peterssonInnerCosets_holomorphicProj hFpet P)
  rw [peterssonInnerGamma0_poincareCuspFormGamma0 hk hke hm
      (fun γ hγ ↦ SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hγ))
      (integrableOn_strip_petersson_of_cuspForm (k := k) (N := N) (m := m) (s := 0) hm
        (by linarith [show (4 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) h),
    peterssonInnerGamma0_poincareCuspFormGamma0 hk hke hm hFΓ hFint] at hpair
  rw [← sturmHolProjCoeff_of_cuspForm (by omega : 2 < k) hm h, sturmHolProjCoeff_def,
    sturmHolProjCoeff_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hpair]
end
/-! ### Section 3: Gross--Zagier `s → 0⁺` regularized weight-2 holomorphic projection -/
/-- Gross--Zagier `s`-regularized weight-`2` `m`-th holomorphic projection coefficient. -/
noncomputable def grossZagierRegCoeff (F : ℍ → ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  if m = 0 ∨ s ≤ 0 then 0 else (((4 * π * (m : ℝ)) ^ (1 + s) / Real.Gamma (1 + s) : ℝ) : ℂ) *
    ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
      Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ)
/-- Unfolding lemma for `grossZagierRegCoeff`. -/
theorem grossZagierRegCoeff_def (F : ℍ → ℂ) (m : ℕ) (s : ℝ) : grossZagierRegCoeff F m s =
    if m = 0 ∨ s ≤ 0 then 0 else (((4 * π * (m : ℝ)) ^ (1 + s) / Real.Gamma (1 + s) : ℝ) : ℂ) *
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ) := by rfl
/-- Gross--Zagier `s → 0⁺` limit coefficient `lim_{s → 0⁺} grossZagierRegCoeff F m s`. -/
noncomputable def grossZagierHolProjCoeff (F : ℍ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else limUnder (𝓝[>] (0 : ℝ)) (grossZagierRegCoeff F m)
/-- Unfolding lemma for `grossZagierHolProjCoeff`. -/
theorem grossZagierHolProjCoeff_def (F : ℍ → ℂ) (m : ℕ) : grossZagierHolProjCoeff F m =
    if m = 0 then 0 else limUnder (𝓝[>] (0 : ℝ)) (grossZagierRegCoeff F m) := by rfl
/-- Gross--Zagier `q`-expansion series formed from the `s → 0⁺` regularized coefficients. -/
noncomputable def grossZagierHolProjSeries (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑' m : ℕ, grossZagierHolProjCoeff F m * Function.Periodic.qParam 1 (τ : ℂ) ^ m
/-- Unfolding lemma for `grossZagierHolProjSeries`. -/
theorem grossZagierHolProjSeries_def (F : ℍ → ℂ) (τ : ℍ) : grossZagierHolProjSeries F τ =
    ∑' m : ℕ, grossZagierHolProjCoeff F m * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by rfl
/-- Rankin--Selberg unfolding for the regularized weight-`2` Poincaré series (`s > 0`). -/
theorem peterssonCosets_poincareSeriesWeightTwoReg {N m : ℕ} [NeZero N] {s : ℝ} (hs : 0 < s)
    {F : ℍ → ℂ} (hFΓ : ∀ γ ∈ Gamma0 N, F ∣[(2 : ℤ)] γ = F)
    (hFint : IntegrableOn (petersson 2 (poincareSeed m s) F)
      {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume) :
    ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, peterssonInner 2 𝒟
        (poincareSeriesWeightTwoReg N m s ∣[(2 : ℤ)] (q.out)⁻¹) (F ∣[(2 : ℤ)] (q.out)⁻¹) =
      ∫ y in Ioi (0 : ℝ), fourierSliceCoeff F (m : ℤ) y *
        Complex.exp (-(2 * π * (m : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ) := by
  have h := unfold_poincareSeries_petersson (k := 2) (N := N) (m := m) (s := s) hs.le
    (by norm_num; linarith) hFΓ hFint
  norm_cast at h
  rw [show poincareSeriesWeightTwoReg N m s = _ from funext (poincareSeriesWeightTwoReg_def N m s),
    h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Complex.ofReal_exp]
section
variable {N : ℕ} [NeZero N] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
/-- On every `g ∈ S₂(Γ₀(N))`, `grossZagierRegCoeff g m s = (qExpansion 1 g).coeff m` (`s > 0`). -/
theorem grossZagierRegCoeff_of_cuspForm {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    grossZagierRegCoeff (g : ℍ → ℂ) m s = (qExpansion 1 g).coeff m := by
  rw [grossZagierRegCoeff_def, ite_eq_right_iff.mpr fun h ↦ by rcases h with rfl | hle <;> linarith,
    integral_Ioi_fourierSlice_cuspForm hm (by linarith) g, show s + 1 = 1 + s by ring, ← mul_assoc,
    mul_comm _ ((qExpansion 1 g).coeff m), mul_assoc, ← Complex.ofReal_mul,
    show ((4 * π * (m : ℝ)) ^ (1 + s) / Real.Gamma (1 + s)) *
      (Real.Gamma (1 + s) / (4 * π * (m : ℝ)) ^ (1 + s)) = 1 by
      field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 + s)).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 4 * π * (m : ℝ)) (1 + s)).ne'],
    Complex.ofReal_one, mul_one]
/-- On every `g ∈ S₂(Γ₀(N))`, `grossZagierHolProjCoeff g m = (qExpansion 1 g).coeff m`. -/
theorem grossZagierHolProjCoeff_of_cuspForm (m : ℕ) :
    grossZagierHolProjCoeff (g : ℍ → ℂ) m = (qExpansion 1 g).coeff m := by
  rw [grossZagierHolProjCoeff_def]; by_cases hm : m = 0
  · subst hm; simpa using (CuspFormClass.qExpansion_coeff_zero g one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    exact (tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (grossZagierRegCoeff_of_cuspForm g (Nat.pos_of_ne_zero hm) hs).symm).limUnder_eq
/-- On every `g ∈ S₂(Γ₀(N))`, `grossZagierHolProjSeries g τ = g τ`. -/
theorem grossZagierHolProjSeries_of_cuspForm (τ : ℍ) :
    grossZagierHolProjSeries (g : ℍ → ℂ) τ = g τ := by
  rw [grossZagierHolProjSeries_def]; simp_rw [grossZagierHolProjCoeff_of_cuspForm g]
  let _ : Fact (IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ))) := ⟨isCusp_infty_Gamma0_map N⟩
  exact (hasSum_qExpansion g one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N) τ).tsum_eq
/-- On every `g ∈ S₂(Γ₀(N))`, `grossZagierHolProjSeries g` equals `holomorphicProj 2 N g`. -/
theorem grossZagierHolProjSeries_eq_holomorphicProj_of_cuspForm (τ : ℍ) :
    grossZagierHolProjSeries (g : ℍ → ℂ) τ = holomorphicProj 2 N (g : ℍ → ℂ) τ := by
  rw [grossZagierHolProjSeries_of_cuspForm, holomorphicProj_of_cuspForm]
end
section
variable {N m : ℕ} [NeZero N] (hm : 0 < m) {F : ℍ → ℂ} (hFΓ : ∀ γ ∈ Gamma0 N, F ∣[(2 : ℤ)] γ = F)
  (hFint : ∀ s : ℝ, 0 < s →
    IntegrableOn (petersson 2 (poincareSeed m s) F) {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume)
  (hvanish : Tendsto (fun s : ℝ ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, peterssonInner 2 𝒟
      (poincareSeriesWeightTwoReg N m s ∣[(2 : ℤ)] (q.out)⁻¹)
      ((fun τ ↦ F τ - holomorphicProj 2 N F τ) ∣[(2 : ℤ)] (q.out)⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0))
include hm hFΓ hFint hvanish
/-- **Gross--Zagier `s → 0⁺` weight-`2` holomorphic projection bridge**. -/
theorem tendsto_grossZagierRegCoeff_holomorphicProj :
    Tendsto (grossZagierRegCoeff F m) (𝓝[>] (0 : ℝ))
      (𝓝 ((qExpansion 1 (holomorphicProj 2 N F)).coeff m)) := by
  set h := holomorphicProj 2 N F; set D : ℍ → ℂ := fun τ ↦ F τ - h τ; set A : ℝ := 4 * π * (m : ℝ)
  have hDΓ : ∀ γ ∈ Gamma0 N, D ∣[(2 : ℤ)] γ = D := fun γ hγ ↦ by
    change ((F - (h : ℍ → ℂ)) ∣[(2 : ℤ)] γ) = F - (h : ℍ → ℂ)
    rw [SlashAction.sub_slash, hFΓ γ hγ, SL_slash, coe_GL_eq_mapGL,
      SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hγ)]
  have hC_lim : Tendsto (fun s : ℝ ↦ ((A ^ (1 + s) / Real.Gamma (1 + s) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (A : ℂ)) := by
    have hcontG : ContinuousAt Real.Gamma (1 + 0) := by
      simpa using (Complex.continuous_re.continuousAt.comp ((Complex.differentiableAt_Gamma
        ((1 : ℝ) : ℂ) fun n he ↦ by
          have := congrArg Complex.re he; norm_num at this; linarith).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).congr (Eventually.of_forall fun _ ↦ by
          simp [Complex.Gamma_ofReal])
    have hA_ne : A ≠ 0 := by positivity
    have hc : ContinuousAt (fun s : ℝ ↦ A ^ (1 + s) / Real.Gamma (1 + s)) 0 :=
      (continuousAt_const.rpow (continuousAt_const.add continuousAt_id) (Or.inl hA_ne)).div
        (hcontG.comp (continuousAt_const.add continuousAt_id)) (by simp [Real.Gamma_one])
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa [Real.Gamma_one] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hdiff_lim : Tendsto (fun s : ℝ ↦ grossZagierRegCoeff F m s - (qExpansion 1 h).coeff m)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (mul_zero (A : ℂ) ▸ hC_lim.mul hvanish).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
    have hhint : IntegrableOn (petersson 2 (poincareSeed m s) (h : ℍ → ℂ))
        {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume := by
      simpa using integrableOn_strip_petersson_of_cuspForm (k := 2) (N := N) (m := m) (s := s)
        hm (by norm_num; linarith) h
    have hDint : IntegrableOn (petersson 2 (poincareSeed m s) D)
        {τ : ℍ | 0 < τ.re ∧ τ.re < 1} volume := ((hFint s hs0).sub hhint).congr_fun
      (fun _ _ ↦ by simp [petersson, D]; ring) stripZeroOne_measurableSet
    have h1 := setIntegral_stripZeroOne_petersson (k := 2) (m := m) (s := s) hDint
    have h2 := setIntegral_stripZeroOne_petersson (k := 2) (m := m) (s := s) (hFint s hs0)
    have h3 := setIntegral_stripZeroOne_petersson (k := 2) (m := m) (s := s) hhint
    simp only [Nat.cast_ofNat, sub_self, zero_add] at h1 h2 h3
    have hite : ¬(m = 0 ∨ s ≤ 0) := fun hc ↦ by rcases hc with rfl | hle <;> linarith
    rw [← grossZagierRegCoeff_of_cuspForm h hm hs0, grossZagierRegCoeff_def,
      grossZagierRegCoeff_def, ite_eq_right_iff.mpr (fun c ↦ absurd c hite),
      ite_eq_right_iff.mpr (fun c ↦ absurd c hite), ← mul_sub,
      peterssonCosets_poincareSeriesWeightTwoReg (N := N) (m := m) hs0 hDΓ hDint,
      ← h1, ← h2, ← h3, ← integral_sub (hFint s hs0) hhint]
    exact congrArg _ (setIntegral_congr_fun stripZeroOne_measurableSet fun _ _ ↦ by
      simp [petersson, D]; ring)
  simpa using (hdiff_lim.add_const ((qExpansion 1 h).coeff m)).congr fun _ ↦ sub_add_cancel _ _
/-- Equality `grossZagierHolProjCoeff F m = (qExpansion 1 (holomorphicProj 2 N F)).coeff m`. -/
theorem grossZagierHolProjCoeff_eq_qExpansion_coeff_holomorphicProj :
    grossZagierHolProjCoeff F m = (qExpansion 1 (holomorphicProj 2 N F)).coeff m := by
  rw [grossZagierHolProjCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
  exact (tendsto_grossZagierRegCoeff_holomorphicProj hm hFΓ hFint hvanish).limUnder_eq
end
/-! ### Section 4: Non-vacuity and instantiated sanity witnesses -/
/-- Sanity witness on `S₂(Γ₀(11))`: `holomorphicProj` fixes `η(τ)² η(11τ)²`. -/
theorem holomorphicProj_gamma0ElevenWeightTwoCuspForm :
    holomorphicProj 2 11 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ) = gamma0ElevenWeightTwoCuspForm :=
  holomorphicProj_of_cuspForm 2 11 gamma0ElevenWeightTwoCuspForm
/-- Sanity witness on `S₂(Γ₀(11))`: `grossZagierHolProjSeries` reproduces `η(τ)² η(11τ)²`. -/
theorem grossZagierHolProjSeries_gamma0ElevenWeightTwoCuspForm (τ : ℍ) :
    grossZagierHolProjSeries (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ) τ =
      gamma0ElevenWeightTwoCuspForm τ :=
  grossZagierHolProjSeries_of_cuspForm gamma0ElevenWeightTwoCuspForm τ
/-- Sanity witness on `S₂(Γ₀(11))`: first Gross--Zagier coefficient of `η(τ)² η(11τ)²` is `1`. -/
theorem grossZagierHolProjCoeff_gamma0ElevenWeightTwoCuspForm_one :
    grossZagierHolProjCoeff (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ) 1 = 1 :=
  (grossZagierHolProjCoeff_of_cuspForm ..).trans qExpansion_coeff_one_gamma0ElevenWeightTwoCuspForm
/-- Smooth, genuinely non-holomorphic, weight-`2` `SL(2, ℤ)`-invariant function on `ℍ`. -/
noncomputable def smoothNonHolomorphicWeightTwoTest (τ : ℍ) : ℂ :=
  ((τ.im ^ 12 : ℝ) : ℂ) * starRingEnd ℂ (CuspForm.discriminant τ) * (E₄ τ) ^ 2 * E₆ τ
/-- Unfolding lemma for `smoothNonHolomorphicWeightTwoTest`. -/
theorem smoothNonHolomorphicWeightTwoTest_def (τ : ℍ) :
    smoothNonHolomorphicWeightTwoTest τ =
      ((τ.im ^ 12 : ℝ) : ℂ) * starRingEnd ℂ (CuspForm.discriminant τ) * (E₄ τ) ^ 2 * E₆ τ := by rfl
/-- `smoothNonHolomorphicWeightTwoTest` is weight-`2` invariant under every `γ ∈ SL(2, ℤ)`. -/
theorem smoothNonHolomorphicWeightTwoTest_slash_SL (γ : SL(2, ℤ)) :
    smoothNonHolomorphicWeightTwoTest ∣[(2 : ℤ)] γ = smoothNonHolomorphicWeightTwoTest := by
  ext τ; rw [SL_slash_apply]; simp only [smoothNonHolomorphicWeightTwoTest_def]
  have hne := denom_ne_zero γ τ; have hcne := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have htr : ∀ {k : ℤ} (f : ModularForm 𝒮ℒ k), f (γ • τ) = denom γ τ ^ k * f τ := fun {k} f ↦ by
    have h := congrFun (SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩) τ
    rw [← coe_GL_eq_mapGL, ← SL_slash, SL_slash_apply] at h
    rw [← h, mul_comm, mul_assoc, ← zpow_add₀ hne]; simp
  rw [Complex.ofReal_pow, show (((γ • τ).im : ℝ) : ℂ) = ((τ.im : ℝ) : ℂ) /
      (denom γ τ * starRingEnd ℂ (denom γ τ)) by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, Complex.ofReal_div,
      Complex.ofReal_pow]; congr 1; exact (Complex.mul_conj' _).symm,
    show CuspForm.discriminant (γ • τ) = _ from htr (CuspForm.toModularFormₗ CuspForm.discriminant),
    htr E₄, htr E₆]
  simp only [CuspForm.toModularFormₗ_apply, zpow_ofNat, map_mul, map_pow, _root_.zpow_neg]
  field_simp [hne, hcne]; rw [Complex.ofReal_pow]; ring
private lemma gamma0_one_map_eq_range : (Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
  ext x; exact ⟨by rintro ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩,
    by rintro ⟨γ, rfl⟩; exact ⟨γ, mem_Gamma0_iff_dvd.mpr (by simp), rfl⟩⟩
private lemma tendsto_E4_E6_atImInfty :
    Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) ∧ Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hp : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods :=
    gamma0_one_map_eq_range ▸ TauCeti.one_mem_strictPeriods_Gamma0_map 1
  have h4 : (qExpansion 1 (E₄ : ℍ → ℂ)).coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) TauCeti.ModularForm.qExpansion_E₄_eq
    rw [PowerSeries.coeff_map] at h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_divisorSumSeries] using h
  have h6 : (qExpansion 1 (E₆ : ℍ → ℂ)).coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) TauCeti.ModularForm.qExpansion_E₆_eq
    rw [PowerSeries.coeff_map] at h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_divisorSumSeries] using h
  exact ⟨by simpa [h4] using ModularFormClass.tendsto_atImInfty E₄ one_pos hp,
    by simpa [h6] using ModularFormClass.tendsto_atImInfty E₆ one_pos hp⟩
private lemma tendsto_smoothTest_atImInfty :
    Tendsto smoothNonHolomorphicWeightTwoTest atImInfty (𝓝 0) := by
  have hpow : Tendsto (fun τ : ℍ ↦ ((τ.im ^ 12 : ℝ) : ℂ) *
      starRingEnd ℂ (Function.Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 0) := by
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π))).const_mul ((2 * π) ^ 12)⁻¹
    simp only [mul_zero] at h2; refine squeeze_zero_norm (fun τ ↦ ?_) ((h2.congr
      (f₂ := fun y : ℝ ↦ y ^ 12 * Real.exp (-2 * π * y)) fun y ↦ by
      dsimp; rw [mul_pow (2 * π) y, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 12 (by positivity)), one_mul, show -(2 * π * y) = -2 * π * y
          by ring]).comp (tendsto_comap (f := UpperHalfPlane.im)))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg τ.im_pos.le _),
      Complex.norm_conj, Function.Periodic.qParam, Function.comp_apply]
    rw [show ‖Complex.exp (2 * π * Complex.I * (τ : ℂ) / ((1 : ℝ) : ℂ))‖ = Real.exp (-2 * π * τ.im)
      by rw [Complex.ofReal_one, div_one]; simpa using norm_exp_two_pi_I_mul 1 τ]
  have hprod := ((hpow.mul ((Complex.conjCLE.continuous.tendsto 1).comp
    TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty)).mul
    (tendsto_E4_E6_atImInfty.1.pow 2)).mul tendsto_E4_E6_atImInfty.2
  simp only [zero_mul] at hprod; refine hprod.congr fun τ ↦ ?_
  have hcqne : starRingEnd ℂ (Function.Periodic.qParam 1 (τ : ℂ)) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (Complex.exp_ne_zero _)
  simp only [smoothNonHolomorphicWeightTwoTest_def, show CuspForm.discriminant τ = discriminant τ
    from rfl, Function.comp_apply, Complex.conjCLE_apply, map_div₀]
  linear_combination ((τ.im ^ 12 : ℝ) : ℂ) * (E₄ τ) ^ 2 * E₆ τ *
    (mul_div_cancel₀ (starRingEnd ℂ (discriminant τ)) hcqne)
/-- `smoothNonHolomorphicWeightTwoTest` is nonzero. -/
theorem smoothNonHolomorphicWeightTwoTest_ne_zero : smoothNonHolomorphicWeightTwoTest ≠ 0 := by
  have _ : atImInfty.NeBot := comap_neBot_iff.mpr fun _ ht ↦ let ⟨y, hy⟩ := eventually_atTop.mp ht
    ⟨⟨Complex.I * max y 1, by simp [lt_max_iff]⟩, hy _ (by simp)⟩
  obtain ⟨τ, h4, h6⟩ := ((tendsto_E4_E6_atImInfty.1.eventually_ne one_ne_zero).and
    (tendsto_E4_E6_atImInfty.2.eventually_ne one_ne_zero)).exists
  intro h0; have hval := congrFun h0 τ; simp only [smoothNonHolomorphicWeightTwoTest_def,
    Pi.zero_apply] at hval
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 12
    τ.im_pos.ne')) ((map_ne_zero (starRingEnd ℂ)).mpr (discriminant_ne_zero τ)))
    (pow_ne_zero 2 h4)) h6 hval
/-- `smoothNonHolomorphicWeightTwoTest` is NOT holomorphic (`¬ MDiff`). -/
theorem not_mdifferentiable_smoothNonHolomorphicWeightTwoTest :
    ¬MDiff smoothNonHolomorphicWeightTwoTest := fun hMD ↦ by
  let f : CuspForm 𝒮ℒ 2 := ⟨⟨smoothNonHolomorphicWeightTwoTest, fun _ ⟨γ, h⟩ ↦ h ▸ by
      rw [← coe_GL_eq_mapGL, ← SL_slash]; exact smoothNonHolomorphicWeightTwoTest_slash_SL γ⟩,
    hMD, fun {c} hc ↦ by
      obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
      rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl, ← coe_GL_eq_mapGL, ← SL_slash,
        smoothNonHolomorphicWeightTwoTest_slash_SL]; exact tendsto_smoothTest_atImInfty⟩
  have _ : Subsingleton (CuspForm 𝒮ℒ 2) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  exact smoothNonHolomorphicWeightTwoTest_ne_zero (congrArg DFunLike.coe (Subsingleton.elim f 0))
/-- `smoothNonHolomorphicWeightTwoTest` is `C^∞` smooth on `{z : ℂ | 0 < z.im}`. -/
theorem contDiff_smoothNonHolomorphicWeightTwoTest : ContDiffOn ℝ ⊤
    (fun z : ℂ ↦ smoothNonHolomorphicWeightTwoTest (ofComplex z)) {z : ℂ | 0 < z.im} := by
  have hholo : ∀ {k : ℤ} (f : ModularForm 𝒮ℒ k),
      ContDiffOn ℝ ⊤ (fun z : ℂ ↦ f (ofComplex z)) {z : ℂ | 0 < z.im} := fun f ↦
    ((show DifferentiableOn ℂ (fun z : ℂ ↦ f (ofComplex z)) {z : ℂ | 0 < z.im} from
      fun z hz ↦ (mdifferentiableAt_iff.mp (f.holo' ⟨z, hz⟩)).differentiableWithinAt.congr
        (fun w (hw : 0 < w.im) ↦ by simp [ofComplex_apply_of_im_pos hw])
        (by simp [ofComplex_apply_of_im_pos hz])).contDiffOn
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  refine (((((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.pow 12)).contDiffOn).mul
    (Complex.conjCLE.contDiff.comp_contDiffOn (hholo (CuspForm.toModularFormₗ
      CuspForm.discriminant)))).mul ((hholo E₄).pow 2)).mul (hholo E₆)).congr fun z hz ↦ by
    simp [smoothNonHolomorphicWeightTwoTest_def, ofComplex_apply_of_im_pos hz]
/-- `smoothNonHolomorphicWeightTwoTest` is Petersson-integrable against `S₂(Γ₀(N))`. -/
theorem isPeterssonIntegrableGamma0_smoothNonHolomorphicWeightTwoTest (N : ℕ) [NeZero N] :
    IsPeterssonIntegrableGamma0 2 N smoothNonHolomorphicWeightTwoTest := fun g q ↦ by
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hcusp : ∀ c, IsCusp c Γ → IsCusp c 𝒮ℒ := fun c hc ↦
    (isCusp_iff_of_relIndex_ne_zero (Subgroup.map_le_range _ _)
      (inferInstance : Γ.IsFiniteRelIndex 𝒮ℒ).relIndex_ne_zero c).mp hc
  have hms : ∀ γ : SL(2, ℤ), (⇑g * ⇑CuspForm.discriminant) ∣[(14 : ℤ)] mapGL ℝ γ =
      (⇑g ∣[(2 : ℤ)] mapGL ℝ γ) * (⇑CuspForm.discriminant ∣[(12 : ℤ)] mapGL ℝ γ) := fun γ ↦ by
    simpa [SpecialLinearGroup.det_mapGL] using
      ModularForm.mul_slash 2 12 (mapGL ℝ γ) ⇑g ⇑CuspForm.discriminant
  let E14SL : ModularForm 𝒮ℒ 14 := (E₄.mul E₄).mul E₆
  let E14 : ModularForm Γ 14 := ⟨⟨E14SL, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ E14SL.slash_action_eq' _ ⟨γ, rfl⟩⟩,
    E14SL.holo', fun hc ↦ E14SL.bdd_at_cusps' (hcusp _ hc)⟩
  let gΔ : CuspForm Γ 14 := ⟨⟨⇑g * ⇑CuspForm.discriminant, fun _ ⟨γ, hγ, h⟩ ↦ by
      rw [← h, hms, SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ),
        SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
          (⟨γ, rfl⟩ : mapGL ℝ γ ∈ 𝒮ℒ)]⟩,
    g.holo'.mul CuspForm.discriminant.holo', fun {c} hc ↦ by
      obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp (hcusp c hc)
      rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl, hms]
      change Tendsto (fun x ↦ (⇑g ∣[(2 : ℤ)] mapGL ℝ γ) x *
        (⇑CuspForm.discriminant ∣[(12 : ℤ)] mapGL ℝ γ) x) atImInfty (𝓝 0)
      simpa using ((OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl).mp (g.zero_at_cusps' hc)).mul
        ((OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl).mp
          (CuspForm.discriminant.zero_at_cusps' (hcusp _ hc)))⟩
  have heq : petersson 2 (⇑g ∣[(2 : ℤ)] (q.out)⁻¹)
      (smoothNonHolomorphicWeightTwoTest ∣[(2 : ℤ)] (q.out)⁻¹) =
      petersson 14 (⇑gΔ ∣[(14 : ℤ)] (q.out)⁻¹) (⇑E14 ∣[(14 : ℤ)] (q.out)⁻¹) := by
    ext τ; rw [smoothNonHolomorphicWeightTwoTest_slash_SL]; simp_rw [SL_slash, coe_GL_eq_mapGL]
    rw [show (⇑gΔ : ℍ → ℂ) = ⇑g * ⇑CuspForm.discriminant from rfl, hms,
      show (⇑E14 : ℍ → ℂ) = ⇑E14SL from rfl,
      SlashInvariantFormClass.slash_action_eq E14SL _ (⟨(q.out)⁻¹, rfl⟩ : mapGL ℝ (q.out)⁻¹ ∈ 𝒮ℒ),
      SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
        (⟨(q.out)⁻¹, rfl⟩ : mapGL ℝ (q.out)⁻¹ ∈ 𝒮ℒ)]
    simp only [petersson, smoothNonHolomorphicWeightTwoTest_def, Pi.mul_apply, map_mul,
      show E14SL τ = E₄ τ * E₄ τ * E₆ τ from rfl, Complex.ofReal_pow, zpow_ofNat]; ring
  exact heq ▸ integrableOn_petersson_slash_left 14 Γ gΔ E14 (q.out)⁻¹
/-- `holomorphicProj 2 N smoothNonHolomorphicWeightTwoTest = 0` for all `N ≥ 1`. -/
theorem holomorphicProj_smoothNonHolomorphicWeightTwoTest (N : ℕ) [NeZero N] :
    holomorphicProj 2 N smoothNonHolomorphicWeightTwoTest = 0 := by
  have hFpet := isPeterssonIntegrableGamma0_smoothNonHolomorphicWeightTwoTest N
  rw [holomorphicProj_eq_zero_iff hFpet]; intro g
  rw [peterssonInnerGamma0_eq_peterssonInnerGamma0_one_cuspTrace g
    smoothNonHolomorphicWeightTwoTest_slash_SL hFpet]
  let tr := cuspTrace (Γ := Gamma0 N) (Γ' := Gamma0 1) 2 g
  let f : CuspForm 𝒮ℒ 2 := ⟨⟨tr, fun _ ⟨γ, hγ⟩ ↦ hγ ▸ SlashInvariantFormClass.slash_action_eq
      tr _ ⟨γ, mem_Gamma0_iff_dvd.mpr (by simp), rfl⟩⟩, tr.holo', fun {c} hc ↦
      CuspFormClass.zero_at_cusps tr (by rwa [gamma0_one_map_eq_range])⟩
  have _ : Subsingleton (CuspForm 𝒮ℒ 2) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  have htr : tr = 0 :=
    DFunLike.coe_injective (show (tr : ℍ →
      ℂ) = 0 from congrArg DFunLike.coe (Subsingleton.elim f 0))
  exact (show peterssonInnerGamma0 2 1 tr smoothNonHolomorphicWeightTwoTest = 0 by
    rw [htr, peterssonInnerGamma0_zero_left])
/-- `gamma0ElevenWeightTwoCuspForm + smoothNonHolomorphicWeightTwoTest` is NOT holomorphic. -/
theorem not_mdifferentiable_gamma0Eleven_add_smoothTest :
    ¬MDiff (fun τ : ℍ ↦ gamma0ElevenWeightTwoCuspForm τ +
      smoothNonHolomorphicWeightTwoTest τ) := fun hMD ↦
  not_mdifferentiable_smoothNonHolomorphicWeightTwoTest
    ((funext fun _ ↦ add_sub_cancel_left _ _ : (fun τ : ℍ ↦ (gamma0ElevenWeightTwoCuspForm τ +
      smoothNonHolomorphicWeightTwoTest τ) - gamma0ElevenWeightTwoCuspForm τ) = _) ▸
      hMD.sub gamma0ElevenWeightTwoCuspForm.holo')
/-- Non-trivial non-holomorphic projection witness on `Γ₀(11)`. -/
theorem holomorphicProj_gamma0Eleven_add_smoothTest :
    holomorphicProj 2 11 (fun τ : ℍ ↦ gamma0ElevenWeightTwoCuspForm τ +
        smoothNonHolomorphicWeightTwoTest τ) = gamma0ElevenWeightTwoCuspForm := by
  simpa only [Pi.add_def, holomorphicProj_gamma0ElevenWeightTwoCuspForm,
    holomorphicProj_smoothNonHolomorphicWeightTwoTest, add_zero] using holomorphicProj_add
      (isPeterssonIntegrableGamma0_of_cuspForm 2 11 gamma0ElevenWeightTwoCuspForm)
      (isPeterssonIntegrableGamma0_smoothNonHolomorphicWeightTwoTest 11)
private noncomputable def discriminantGamma0One : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12 :=
  ⟨⟨CuspForm.discriminant, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ SlashInvariantFormClass.slash_action_eq
      CuspForm.discriminant _ ⟨γ, rfl⟩⟩, CuspForm.discriminant.holo', fun {c} hc ↦
    CuspFormClass.zero_at_cusps CuspForm.discriminant (by rwa [← gamma0_one_map_eq_range])⟩
/-- Weight-`12` level-`1` witness: Sturm's formula on `Δ` returns coefficient `1`. -/
theorem sturmHolProjCoeff_discriminant_one :
    sturmHolProjCoeff 12 (CuspForm.discriminant : ℍ → ℂ) 1 = 1 :=
  (sturmHolProjCoeff_of_cuspForm (k := 12) (N := 1) (m := 1) (by norm_num) one_pos
    discriminantGamma0One).trans (show (qExpansion 1 (discriminant : ℍ → ℂ)).coeff 1 = 1 from
      by simpa using TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_self (N := 1))
/-- Weight-`12` level-`1` witness: `holomorphicProj 12 1` fixes `Δ` pointwise on `ℍ`. -/
theorem holomorphicProj_discriminant (τ : ℍ) :
    holomorphicProj 12 1 (CuspForm.discriminant : ℍ → ℂ) τ = CuspForm.discriminant τ :=
  congrFun (congrArg DFunLike.coe (holomorphicProj_of_cuspForm 12 1 discriminantGamma0One)) τ
end PaperLib.ModularForm
end
