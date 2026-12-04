/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.LatticeTailDecay
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

/-!
# Global Adelic Theta Series and Compatibility with Directional Derivatives

For a number field $F$, this module defines the global adelic theta series
$\Phi_F(f)(g) = \sum_{x \in F} f(xg)$ and its unit-sum counterpart
$\Phi_F^\times(f)(g) = \sum_{x \in F^\times} f(xg)$ on the idele group $\mathbb{A}_F^\times$,
establishes absolute summability and continuity for every global Schwartz--Bruhat function
$f \in \mathcal{S}(\mathbb{A}_F)$, and descends both series to the idele class group
$C_F = \mathbb{A}_F^\times / F^\times$.

Using compactness of the norm-one idele class group $C_F^1$ and local compactness of
$\mathbb{A}_F^\times$, it constructs a compact fundamental lift $E_F^1 \subset \mathbb{A}_F^1$ of
$C_F^1$ and proves uniform convergence of the global theta difference quotients along any
continuous one-parameter subgroup $\gamma : \mathbb{R}_{>0} \to \mathbb{A}_F^\times$ on every
compact subset of $\mathbb{A}_F^\times$ (in particular on $\tau([a', b']) \cdot E_F^1$). This
yields termwise differentiability of $\Phi_F(f)$, the compatibility identity
$\partial_\gamma \Phi_F(f) = \Phi_F(\partial_\gamma f)$ on $C_F$, and continuity of
$\partial_\gamma \Phi_F(f)$.

## Main declarations

* `TauCeti.GlobalNumberFields.globalTheta`, `TauCeti.GlobalNumberFields.globalThetaUnits`,
  `TauCeti.GlobalNumberFields.summable_norm_globalTheta_of_mem_adelicSchwartz`,
  `TauCeti.GlobalNumberFields.summable_globalTheta_of_mem_adelicSchwartz`,
  `TauCeti.GlobalNumberFields.globalTheta_add`,
  `TauCeti.GlobalNumberFields.globalTheta_eq_zero_add_globalThetaUnits`,
  `TauCeti.GlobalNumberFields.globalTheta_mulTranslate`,
  `TauCeti.GlobalNumberFields.globalTheta_unitEmbedding_mul`,
  `TauCeti.GlobalNumberFields.globalThetaUnits_unitEmbedding_mul`: global adelic theta series on
  $\mathbb{A}_F^\times$, absolute convergence, linearity, translation, and $F^\times$-invariance.
* `TauCeti.GlobalNumberFields.ideleClassTheta`,
  `TauCeti.GlobalNumberFields.ideleClassTheta_mk`,
  `TauCeti.GlobalNumberFields.ideleClassThetaUnits`,
  `TauCeti.GlobalNumberFields.ideleClassThetaUnits_mk`,
  `TauCeti.GlobalNumberFields.ideleClassTheta_eq_zero_add_ideleClassThetaUnits`: descent of the
  global adelic theta series to $C_F$.
* `TauCeti.GlobalNumberFields.continuous_globalTheta_of_mem_adelicSchwartz`,
  `TauCeti.GlobalNumberFields.continuous_ideleClassTheta_of_mem_adelicSchwartz`: continuity of the
  global adelic theta function on $\mathbb{A}_F^\times$ and $C_F$ (Lemma 2.2.2.1).
* `TauCeti.GlobalNumberFields.exists_isCompact_normOne_lift`,
  `TauCeti.GlobalNumberFields.isCompact_ideleNormSection_Icc_mul`: compact norm-one lift $E_F^1$ of
  $C_F^1$ and compactness of norm-section products $\tau([a', b']) \cdot E_F^1$.
* `TauCeti.GlobalNumberFields.uniform_globalTheta_diffQuot_on_compact`,
  `TauCeti.GlobalNumberFields.uniform_globalTheta_diffQuot_on_section_mul_normOne`: uniform
  convergence of global theta difference quotients on compact subsets of $\mathbb{A}_F^\times$
  (Equations (2.2.4.21)--(2.2.4.22)).
* `TauCeti.GlobalNumberFields.hasDerivAt_globalTheta`,
  `TauCeti.GlobalNumberFields.tendsto_globalTheta_diffQuot`,
  `TauCeti.GlobalNumberFields.ideleClassDirDerivFun`,
  `TauCeti.GlobalNumberFields.hasDerivAt_ideleClassTheta`,
  `TauCeti.GlobalNumberFields.ideleClassDirDerivFun_ideleClassTheta`,
  `TauCeti.GlobalNumberFields.continuous_ideleClassDirDerivFun_ideleClassTheta`: termwise
  differentiation, compatibility $\partial_\gamma \Phi_F(f) = \Phi_F(\partial_\gamma f)$ on $C_F$
  (Equation (2.2.4.7)), and continuity of $\partial_\gamma \Phi_F(f)$.

## Source correspondence

Formalizes Lemma 2.2.2.1, Equation (2.2.4.7), and Equations (2.2.4.21)--(2.2.4.22) of Section 2.2.4
Part 2.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NNReal NumberField SchwartzMap Topology nonZeroDivisors

namespace TauCeti.GlobalNumberFields

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

/-! ### Auxiliary Lemmas -/

private lemma norm_diffQuot_sub_le (a b c : ℂ) (r : ℝ) :
    ‖(a - b) / (r : ℂ) - c‖ ≤ (‖a‖ + ‖b‖) / |r| + ‖c‖ := by
  have h1 : ‖(a - b) / (r : ℂ)‖ ≤ (‖a‖ + ‖b‖) / |r| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (norm_sub_le a b) (abs_nonneg r)
  exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)

private lemma continuous_ideleInfMixedUnit : Continuous (ideleInfMixedUnit F) := by
  have hval : Continuous (fun g : IdeleGroup (𝓞 F) F ↦ (g : AdeleRing (𝓞 F) F)) :=
    Units.continuous_val
  refine Units.continuous_iff.mpr
    ⟨((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp
        (continuous_fst.comp hval)).congr fun g ↦ (coe_ideleInfMixedUnit F g).symm,
      ((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp
        (continuous_fst.comp (hval.comp continuous_inv))).congr fun g ↦ ?_⟩
  change InfiniteAdeleRing.homeomorphMixedSpace F
      ((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1 =
    (((ideleInfMixedUnit F g)⁻¹ : (mixedSpace F)ˣ) : mixedSpace F)
  rw [← coe_ideleInfMixedUnit F g⁻¹, ideleInfMixedUnit_def, ideleInfMixedUnit_def, map_inv]

private lemma coe_ideleInfMixedUnit_oneParam_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {t : ℝ} (ht : 0 < t) (g : IdeleGroup (𝓞 F) F) :
    (ideleInfMixedUnit F (γ (mkPos t ht) * g) : mixedSpace F) =
      mixedOneParamCurve γ t * (ideleInfMixedUnit F g : mixedSpace F) := by
  rw [ideleInfMixedUnit_def, map_mul, Units.val_mul, ← ideleInfMixedUnit_def,
    ← ideleInfMixedUnit_def, coe_ideleInfMixedUnit, ← mixedOneParamVal_def,
    ← mixedOneParamCurve_of_pos γ ht]

private lemma pureTensor_algebraMap_mul (f_inf : 𝓢(mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) (x : F) (g : IdeleGroup (𝓞 F) F) :
    pureTensor F f_inf f_f (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F)) =
      f_inf (mixedEmbedding F x * (ideleInfMixedUnit F g : mixedSpace F)) *
        f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) := by
  rw [pureTensor_apply, show InfiniteAdeleRing.homeomorphMixedSpace F
      ((algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F)).1) =
    mixedEmbedding F x * (ideleInfMixedUnit F g : mixedSpace F) by
    rw [AdeleRing.fst_mul, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_mul,
      AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      ← InfiniteAdeleRing.homeomorphMixedSpace_apply, ← coe_ideleInfMixedUnit]]
  rfl

private lemma pureTensor_oneParam_mul_algebraMap_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedSpace F, ℂ)) (f_f : FiniteAdeleRing (𝓞 F) F → ℂ)
    {t : ℝ} (ht : 0 < t) (x : F) (g : IdeleGroup (𝓞 F) F) :
    pureTensor F f_inf f_f
        ((γ (mkPos t ht) : AdeleRing (𝓞 F) F) *
          (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))) =
      f_inf (mixedOneParamCurve γ t *
          (mixedEmbedding F x * (ideleInfMixedUnit F g : mixedSpace F))) *
        f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) := by
  rw [show (γ (mkPos t ht) : AdeleRing (𝓞 F) F) *
        (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F)) =
      algebraMap F (AdeleRing (𝓞 F) F) x *
        ((γ (mkPos t ht) * g : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) by
      rw [Units.val_mul, mul_left_comm],
    pureTensor_algebraMap_mul, coe_ideleInfMixedUnit_oneParam_mul F γ ht g, mul_left_comm,
    show ((γ (mkPos t ht) * g : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).2 =
      (g : AdeleRing (𝓞 F) F).2 by
      change (γ (mkPos t ht) : AdeleRing (𝓞 F) F).2 * (g : AdeleRing (𝓞 F) F).2 = _
      rw [snd_coe_oneParamSubgroup_eq_one, one_mul]]

private def equivIdealLattice (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    {x : F // mixedEmbedding F x ∈ idealLattice F J} ≃ idealLattice F J :=
  Equiv.ofBijective (fun x ↦ ⟨mixedEmbedding F x.1, x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (mixedEmbedding_injective F (congrArg Subtype.val h)),
     fun ξ ↦ by
       obtain ⟨x, _, hx⟩ := (mem_idealLattice F J).mp ξ.2
       exact ⟨⟨x, hx.symm ▸ ξ.2⟩, Subtype.ext hx⟩⟩

private lemma mixedEmbedding_equivIdealLattice_symm (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ : idealLattice F J) :
    mixedEmbedding F ((equivIdealLattice F J).symm ξ).1 = (ξ : mixedSpace F) :=
  congrArg Subtype.val ((equivIdealLattice F J).apply_symm_apply ξ)

private lemma exists_lattice_and_bound_of_localSchwartz_isCompact
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F))
    {K : Set (IdeleGroup (𝓞 F) F)} (hK : IsCompact K) :
    ∃ (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (M : ℝ), 0 < M ∧
      (∀ a : FiniteAdeleRing (𝓞 F) F, ‖f_f a‖ ≤ M) ∧
      (∀ g ∈ K, ∀ x : F,
        f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) ≠ 0 →
          mixedEmbedding F x ∈ idealLattice F J) := by
  obtain ⟨hf_lc, hf_cs⟩ := TauCeti.mem_localSchwartz_iff.mp hf_f
  obtain ⟨M', hM'⟩ := (hf_cs.image (continuous_norm.comp hf_lc.continuous)).bddAbove
  let M : ℝ := max M' 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M' 1)
  have hM_bound : ∀ a : FiniteAdeleRing (𝓞 F) F, ‖f_f a‖ ≤ M := fun a ↦ by
    by_cases ha : a ∈ tsupport f_f
    · exact (hM' ⟨a, ha, rfl⟩).trans (le_max_left M' 1)
    · rw [image_eq_zero_of_notMem_tsupport ha, norm_zero]
      exact hM_pos.le
  let K_f : Set (FiniteAdeleRing (𝓞 F) F) :=
    (fun p : FiniteAdeleRing (𝓞 F) F × IdeleGroup (𝓞 F) F ↦
      p.1 * ((p.2⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).2) '' (tsupport f_f ×ˢ K)
  have hK_f : IsCompact K_f :=
    (hf_cs.prod hK).image (continuous_fst.mul
      (continuous_snd.comp (Units.continuous_val.comp (continuous_inv.comp continuous_snd))))
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_of_isCompact_finiteAdele F hK_f
  refine ⟨J, M, hM_pos, hM_bound, fun g hg x hx ↦ hJ x ?_⟩
  refine ⟨(algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2, g),
    ⟨subset_tsupport f_f hx, hg⟩, ?_⟩
  have hinv : (g : AdeleRing (𝓞 F) F).2 *
      ((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).2 = 1 :=
    congrArg Prod.snd (show ((g : AdeleRing (𝓞 F) F) *
      ((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) = 1 from Units.mul_inv g)
  dsimp only
  rw [mul_assoc, hinv, mul_one]

private lemma summable_of_support_subset_idealLattice {E : Type*} [NormedAddCommGroup E]
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {φ : F → E}
    (hsupp : ∀ x : F, mixedEmbedding F x ∉ idealLattice F J → φ x = 0)
    (hsum : Summable (fun ξ : idealLattice F J ↦ φ ((equivIdealLattice F J).symm ξ).1)) :
    Summable φ := by
  let ι : idealLattice F J → F := fun ξ ↦ ((equivIdealLattice F J).symm ξ).1
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp (equivIdealLattice F J).symm.injective
  refine (hι_inj.summable_iff fun x hx ↦ hsupp x fun hmem ↦ hx ?_).mp hsum
  exact ⟨equivIdealLattice F J ⟨x, hmem⟩, by simp [ι]⟩

private lemma tsum_eq_tsum_idealLattice {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {φ : F → E}
    (hsupp : ∀ x : F, mixedEmbedding F x ∉ idealLattice F J → φ x = 0) :
    ∑' x : F, φ x = ∑' ξ : idealLattice F J, φ ((equivIdealLattice F J).symm ξ).1 := by
  have hsub : Function.support φ ⊆ {x : F | mixedEmbedding F x ∈ idealLattice F J} :=
    fun x hx ↦ by_contra fun hnot ↦ hx (hsupp x hnot)
  rw [← tsum_subtype_eq_of_support_subset hsub]
  exact (Equiv.tsum_eq (equivIdealLattice F J).symm (fun x ↦ φ x.1)).symm

/-! ### Global Adelic Theta Series on `IdeleGroup` and `IdeleClassGroup` -/

/-- The global adelic theta series $\Phi_F(f)(g) = \sum_{x \in F} f(xg)$ for a function
$f : \mathbb{A}_F \to \mathbb{C}$ and an idele $g \in \mathbb{A}_F^\times$. -/
def globalTheta (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) : ℂ :=
  ∑' x : F, f (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))

/-- Definitional expansion of `globalTheta`. -/
theorem globalTheta_def (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    globalTheta F f g =
      ∑' x : F, f (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F)) := by rfl

/-- The unit-sum global adelic theta series $\Phi_F^\times(f)(g) = \sum_{x \in F^\times} f(xg)$
for a function $f : \mathbb{A}_F \to \mathbb{C}$ and an idele $g \in \mathbb{A}_F^\times$. -/
def globalThetaUnits (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) : ℂ :=
  ∑' x : Fˣ, f (algebraMap F (AdeleRing (𝓞 F) F) (x : F) * (g : AdeleRing (𝓞 F) F))

/-- Definitional expansion of `globalThetaUnits`. -/
theorem globalThetaUnits_def (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    globalThetaUnits F f g =
      ∑' x : Fˣ, f (algebraMap F (AdeleRing (𝓞 F) F) (x : F) * (g : AdeleRing (𝓞 F) F)) := by
  rfl

/-- Evaluating `globalTheta` on the zero function yields `0`. -/
@[simp, grind =]
theorem globalTheta_zero (g : IdeleGroup (𝓞 F) F) : globalTheta F 0 g = 0 := by
  simp [globalTheta_def]

/-- `globalTheta` is homogeneous under scalar multiplication by `ℂ`. -/
@[simp, grind =]
theorem globalTheta_smul (c : ℂ) (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    globalTheta F (c • f) g = c * globalTheta F f g := by
  simp only [globalTheta_def, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- Evaluating `globalThetaUnits` on the zero function yields `0`. -/
@[simp, grind =]
theorem globalThetaUnits_zero (g : IdeleGroup (𝓞 F) F) : globalThetaUnits F 0 g = 0 := by
  simp [globalThetaUnits_def]

/-- `globalThetaUnits` is homogeneous under scalar multiplication by `ℂ`. -/
@[simp, grind =]
theorem globalThetaUnits_smul (c : ℂ) (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    globalThetaUnits F (c • f) g = c * globalThetaUnits F f g := by
  simp only [globalThetaUnits_def, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

private lemma summable_norm_globalTheta_pureTensor (f_inf : 𝓢(mixedSpace F, ℂ))
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F))
    (g : IdeleGroup (𝓞 F) F) :
    Summable (fun x : F ↦
      ‖pureTensor F f_inf f_f
        (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))‖) := by
  obtain ⟨J, M, _, hM_bound, hJ⟩ :=
    exists_lattice_and_bound_of_localSchwartz_isCompact F hf_f (isCompact_singleton (x := g))
  refine summable_of_support_subset_idealLattice F J ?_ ?_
  · intro x hx
    rw [pureTensor_algebraMap_mul]
    have h0 : f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) = 0 :=
      by_contra fun hne ↦ hx (hJ g rfl x hne)
    rw [h0, mul_zero, norm_zero]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
      ((summable_norm_schwartz_idealLattice_mul F f_inf J (ideleInfMixedUnit F g)).mul_left M)
    rw [pureTensor_algebraMap_mul, norm_mul, mixedEmbedding_equivIdealLattice_symm, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_bound _) (norm_nonneg _)

/-- For any global adelic Schwartz--Bruhat function `f ∈ AdelicSchwartz F` and idele `g`, the
theta series is absolutely summable over `F`. -/
theorem summable_norm_globalTheta_of_mem_adelicSchwartz
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) (g : IdeleGroup (𝓞 F) F) :
    Summable (fun x : F ↦
      ‖f (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))‖) := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hsum : Summable (fun x : F ↦
      ∑ i : Fin n, ‖pureTensor F (f_inf i) (f_f i)
        (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))‖) :=
    summable_sum fun i _ ↦ summable_norm_globalTheta_pureTensor F (f_inf i) (hf_f i) g
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsum
  rw [Finset.sum_apply]
  exact norm_sum_le _ _

/-- For any global adelic Schwartz--Bruhat function `f ∈ AdelicSchwartz F` and idele `g`, the
theta series is summable over `F`. -/
theorem summable_globalTheta_of_mem_adelicSchwartz
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) (g : IdeleGroup (𝓞 F) F) :
    Summable (fun x : F ↦
      f (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))) :=
  (summable_norm_globalTheta_of_mem_adelicSchwartz F hf g).of_norm

/-- `globalTheta` is additive on `AdelicSchwartz F`. -/
theorem globalTheta_add {f₁ f₂ : AdeleRing (𝓞 F) F → ℂ}
    (hf₁ : f₁ ∈ AdelicSchwartz F) (hf₂ : f₂ ∈ AdelicSchwartz F) (g : IdeleGroup (𝓞 F) F) :
    globalTheta F (f₁ + f₂) g = globalTheta F f₁ g + globalTheta F f₂ g :=
  (summable_globalTheta_of_mem_adelicSchwartz F hf₁ g).tsum_add
    (summable_globalTheta_of_mem_adelicSchwartz F hf₂ g)

private lemma globalTheta_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → AdeleRing (𝓞 F) F → ℂ) (hf : ∀ i ∈ s, f i ∈ AdelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) :
    globalTheta F (∑ i ∈ s, f i) g = ∑ i ∈ s, globalTheta F (f i) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      globalTheta_add F (hf a (Finset.mem_insert_self a t))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) g,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Splitting off the `0` term from the global adelic theta series gives
`globalTheta F f g = f 0 + globalThetaUnits F f g` for all `f ∈ AdelicSchwartz F`. -/
theorem globalTheta_eq_zero_add_globalThetaUnits
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) (g : IdeleGroup (𝓞 F) F) :
    globalTheta F f g = f 0 + globalThetaUnits F f g := by
  have hsum := summable_globalTheta_of_mem_adelicSchwartz F hf g
  rw [globalTheta_def, globalThetaUnits_def, ← hsum.sum_add_tsum_subtype_compl ({0} : Finset F)]
  simp only [Finset.sum_singleton, map_zero, zero_mul]
  congr 1
  let e : Fˣ ≃ {x : F // x ∉ ({0} : Finset F)} :=
    { toFun := fun u ↦ ⟨(u : F), by simp [u.ne_zero]⟩
      invFun := fun x ↦ Units.mk0 x.1 (by simpa using x.2)
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact (Equiv.tsum_eq e fun x ↦
    f (algebraMap F (AdeleRing (𝓞 F) F) x.1 * (g : AdeleRing (𝓞 F) F))).symm

/-- Multiplicative translation of `f` by `h` shifts the idele argument of `globalTheta` by left
multiplication by `h`. -/
@[simp, grind =]
theorem globalTheta_mulTranslate (h : IdeleGroup (𝓞 F) F)
    (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    globalTheta F (mulTranslateFun F h f) g = globalTheta F f (h * g) := by
  simp only [globalTheta_def, mulTranslateFun_apply, Units.val_mul, mul_left_comm]

/-- Left `Fˣ`-invariance of `globalTheta` under principal ideles. -/
@[simp, grind =]
theorem globalTheta_unitEmbedding_mul (f : AdeleRing (𝓞 F) F → ℂ) (a : Fˣ)
    (g : IdeleGroup (𝓞 F) F) :
    globalTheta F f (IdeleGroup.unitEmbedding (𝓞 F) F a * g) = globalTheta F f g := by
  rw [globalTheta_def, globalTheta_def]
  simp_rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, ← mul_assoc, ← map_mul]
  exact Equiv.tsum_eq (Equiv.mulRight₀ (a : F) a.ne_zero)
    (fun y : F ↦ f (algebraMap F (AdeleRing (𝓞 F) F) y * (g : AdeleRing (𝓞 F) F)))

/-- Left `Fˣ`-invariance of `globalThetaUnits` under principal ideles. -/
@[simp, grind =]
theorem globalThetaUnits_unitEmbedding_mul (f : AdeleRing (𝓞 F) F → ℂ) (a : Fˣ)
    (g : IdeleGroup (𝓞 F) F) :
    globalThetaUnits F f (IdeleGroup.unitEmbedding (𝓞 F) F a * g) = globalThetaUnits F f g := by
  rw [globalThetaUnits_def, globalThetaUnits_def]
  simp_rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, ← mul_assoc, ← map_mul]
  exact Equiv.tsum_eq (Equiv.mulRight a)
    (fun y : Fˣ ↦ f (algebraMap F (AdeleRing (𝓞 F) F) (y : F) * (g : AdeleRing (𝓞 F) F)))

/-- The global adelic theta function descended to the idele class group $C_F$. -/
def ideleClassTheta (f : AdeleRing (𝓞 F) F → ℂ) : IdeleClassGroup (𝓞 F) F → ℂ :=
  Quotient.lift (globalTheta F f) fun g₁ g₂ h ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp h
    have hg : g₂ = IdeleGroup.unitEmbedding (𝓞 F) F a * g₁ := by
      rw [ha, mul_comm, mul_inv_cancel_left]
    rw [hg, globalTheta_unitEmbedding_mul]

/-- Evaluating `ideleClassTheta` on a quotient class recovers `globalTheta`. -/
@[simp, grind =]
theorem ideleClassTheta_mk (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    ideleClassTheta F f (QuotientGroup.mk g) = globalTheta F f g := by rfl

/-- Evaluating `ideleClassTheta` on the zero function yields `0`. -/
@[simp, grind =]
theorem ideleClassTheta_zero (c : IdeleClassGroup (𝓞 F) F) : ideleClassTheta F 0 c = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp

/-- `ideleClassTheta` is homogeneous under scalar multiplication by `ℂ`. -/
@[simp, grind =]
theorem ideleClassTheta_smul (c : ℂ) (f : AdeleRing (𝓞 F) F → ℂ) (x : IdeleClassGroup (𝓞 F) F) :
    ideleClassTheta F (c • f) x = c * ideleClassTheta F f x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  simp

/-- `ideleClassTheta` is additive on `AdelicSchwartz F`. -/
theorem ideleClassTheta_add {f₁ f₂ : AdeleRing (𝓞 F) F → ℂ}
    (hf₁ : f₁ ∈ AdelicSchwartz F) (hf₂ : f₂ ∈ AdelicSchwartz F) (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassTheta F (f₁ + f₂) c = ideleClassTheta F f₁ c + ideleClassTheta F f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact globalTheta_add F hf₁ hf₂ g

/-- The unit-sum global adelic theta function descended to the idele class group $C_F$. -/
def ideleClassThetaUnits (f : AdeleRing (𝓞 F) F → ℂ) : IdeleClassGroup (𝓞 F) F → ℂ :=
  Quotient.lift (globalThetaUnits F f) fun g₁ g₂ h ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp h
    have hg : g₂ = IdeleGroup.unitEmbedding (𝓞 F) F a * g₁ := by
      rw [ha, mul_comm, mul_inv_cancel_left]
    rw [hg, globalThetaUnits_unitEmbedding_mul]

/-- Evaluating `ideleClassThetaUnits` on a quotient class recovers `globalThetaUnits`. -/
@[simp, grind =]
theorem ideleClassThetaUnits_mk (f : AdeleRing (𝓞 F) F → ℂ) (g : IdeleGroup (𝓞 F) F) :
    ideleClassThetaUnits F f (QuotientGroup.mk g) = globalThetaUnits F f g := by rfl

/-- Splitting off the `0` term on the idele class group:
`ideleClassTheta F f c = f 0 + ideleClassThetaUnits F f c` for all `f ∈ AdelicSchwartz F`. -/
theorem ideleClassTheta_eq_zero_add_ideleClassThetaUnits
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassTheta F f c = f 0 + ideleClassThetaUnits F f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact globalTheta_eq_zero_add_globalThetaUnits F hf g

/-! ### Continuity of the Global Adelic Theta Function (Lemma 2.2.2.1) -/

private lemma continuous_globalTheta_pureTensor (f_inf : 𝓢(mixedSpace F, ℂ))
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    Continuous (globalTheta F (pureTensor F f_inf f_f)) := by
  let _ : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  refine ContinuousOn.continuousAt ?_ hK_nhds
  obtain ⟨J, M, _, hM_bound, hJ⟩ :=
    exists_lattice_and_bound_of_localSchwartz_isCompact F hf_f hK_comp
  let N : ℕ := Module.finrank ℚ F + 1
  have hN : Module.finrank ℚ F < N := Nat.lt_succ_self _
  obtain ⟨C, _, hC_bound⟩ := exists_schwartz_mul_unit_tail_bound F f_inf
    (hK_comp.image (continuous_ideleInfMixedUnit F)) N
  let u : F → ℝ := fun x ↦
    if mixedEmbedding F x ∈ idealLattice F J then
      if x = 0 then M * ‖f_inf 0‖ else M * (C * ‖mixedEmbedding F x‖⁻¹ ^ N)
    else 0
  have hu_sum : Summable u := by
    refine summable_of_support_subset_idealLattice F J
      (fun x hx ↦ by simp only [u, hx, ↓reduceIte]) ?_
    refine (((summable_idealLattice_norm_inv_pow F J hN).mul_left C).mul_left M).congr_cofinite ?_
    have hmem : ({0} : Set (idealLattice F J))ᶜ ∈ Filter.cofinite := by
      rw [Filter.mem_cofinite, compl_compl]
      exact Set.finite_singleton 0
    filter_upwards [hmem] with ξ hξ
    have hξ_ne : (ξ : mixedSpace F) ≠ 0 := fun h0 ↦ hξ (Set.mem_singleton_iff.mpr (Subtype.ext h0))
    have hx_ne : ((equivIdealLattice F J).symm ξ).1 ≠ 0 := fun h0 ↦ hξ_ne <| by
      rw [← mixedEmbedding_equivIdealLattice_symm F J ξ, h0, map_zero]
    simp only [u, mixedEmbedding_equivIdealLattice_symm, ξ.2, hx_ne, ↓reduceIte]
  have hterm_cont : ∀ x : F, ContinuousOn (fun g : IdeleGroup (𝓞 F) F ↦ pureTensor F f_inf f_f
      (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))) K := fun x ↦
    ((continuous_pureTensor F f_inf (TauCeti.mem_localSchwartz_iff.mp hf_f).1).comp
      (continuous_const.mul Units.continuous_val)).continuousOn
  refine continuousOn_tsum hterm_cont hu_sum fun x g hg ↦ ?_
  rw [pureTensor_algebraMap_mul]
  by_cases hxJ : mixedEmbedding F x ∈ idealLattice F J
  · by_cases hx0 : x = 0
    · subst hx0
      simp only [u, map_zero, zero_mem, zero_mul, norm_mul, ↓reduceIte, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM_bound _) (norm_nonneg _)
    · simp only [u, hxJ, hx0, ↓reduceIte, norm_mul]
      have hmx_ne : mixedEmbedding F x ≠ 0 :=
        (map_ne_zero_iff (mixedEmbedding F) (mixedEmbedding_injective F)).mpr hx0
      have hinf_le : ‖f_inf (mixedEmbedding F x * (ideleInfMixedUnit F g : mixedSpace F))‖ ≤
          C * ‖mixedEmbedding F x‖⁻¹ ^ N := by
        rw [mul_comm]
        exact hC_bound (ideleInfMixedUnit F g) ⟨g, hg, rfl⟩ (mixedEmbedding F x) hmx_ne
      rw [mul_comm M]
      exact mul_le_mul hinf_le (hM_bound _) (norm_nonneg _) (le_trans (norm_nonneg _) hinf_le)
  · have h0 : f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) = 0 :=
      by_contra fun hne ↦ hxJ (hJ g hg x hne)
    simp only [u, hxJ, ↓reduceIte, h0, mul_zero, norm_zero, le_refl]

/-- The global adelic theta function `globalTheta F f` is continuous on `IdeleGroup (𝓞 F) F` for
every `f ∈ AdelicSchwartz F`. -/
theorem continuous_globalTheta_of_mem_adelicSchwartz
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    Continuous (globalTheta F f) := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hfun : globalTheta F (∑ i : Fin n, pureTensor F (f_inf i) (f_f i)) =
      fun g ↦ ∑ i : Fin n, globalTheta F (pureTensor F (f_inf i) (f_f i)) g := funext fun g ↦
    globalTheta_finset_sum F Finset.univ (fun i ↦ pureTensor F (f_inf i) (f_f i))
      (fun i _ ↦ pureTensor_mem_adelicSchwartz F (f_inf i) (hf_f i)) g
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_globalTheta_pureTensor F (f_inf i) (hf_f i)

/-- The global adelic theta function `ideleClassTheta F f` is continuous on the idele class group
`IdeleClassGroup (𝓞 F) F` for every `f ∈ AdelicSchwartz F`. -/
theorem continuous_ideleClassTheta_of_mem_adelicSchwartz
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    Continuous (ideleClassTheta F f) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_globalTheta_of_mem_adelicSchwartz F hf)

/-! ### Compact Norm-One Fundamental Lift and Section Products -/

/-- There exists a compact subset `E₁` of the norm-one ideles `IdeleGroup (𝓞 F) F` that surjects
onto the norm-one idele class group `IdeleClassGroup.normOne F`. -/
theorem exists_isCompact_normOne_lift :
    ∃ E₁ : Set (IdeleGroup (𝓞 F) F), IsCompact E₁ ∧
      (∀ g ∈ E₁, ideleNorm g = 1) ∧
      (∀ c ∈ IdeleClassGroup.normOne F, ∃ g ∈ E₁, QuotientGroup.mk g = c) := by
  let _ : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  choose K hK_comp hK_nhds using fun g : IdeleGroup (𝓞 F) F ↦ exists_compact_mem_nhds g
  let U : IdeleGroup (𝓞 F) F → Set (IdeleClassGroup (𝓞 F) F) :=
    fun g ↦ QuotientGroup.mk '' interior (K g)
  have hU_open : ∀ g, IsOpen (U g) := fun g ↦
    (QuotientGroup.isOpenQuotientMap_mk (N := IdeleGroup.principalSubgroup (𝓞 F) F)).isOpenMap _
      isOpen_interior
  have hcover : (IdeleClassGroup.normOne F : Set (IdeleClassGroup (𝓞 F) F)) ⊆
      ⋃ g : IdeleGroup (𝓞 F) F, U g := fun c _ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact Set.mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hK_nhds g), rfl⟩
  obtain ⟨S, hS⟩ := (IdeleClassGroup.isCompact_normOne F).elim_finite_subcover U hU_open hcover
  refine ⟨(⋃ g ∈ S, K g) ∩ {g | ideleNorm g = 1},
    (S.isCompact_biUnion fun g _ ↦ hK_comp g).inter_right
      (isClosed_eq continuous_ideleNorm continuous_const), fun _ hg ↦ hg.2, fun c hc ↦ ?_⟩
  obtain ⟨g, hgS, h, hh_int, rfl⟩ := Set.mem_iUnion₂.mp (hS hc)
  have hh_norm : ideleNorm h = 1 := by
    have hc1 : ideleClassNorm (QuotientGroup.mk h : IdeleClassGroup (𝓞 F) F) = 1 :=
      IdeleClassGroup.mem_normOne_iff.mp hc
    rwa [ideleClassNorm_mk] at hc1
  exact ⟨h, ⟨Set.mem_biUnion hgS (interior_subset hh_int), hh_norm⟩, rfl⟩

/-- For any infinite place `w`, any compact positive interval `[a', b']` with `0 < a'`, and any
compact subset `E₁` of `IdeleGroup (𝓞 F) F`, the product `τ([a', b']) · E₁` is compact. -/
theorem isCompact_ideleNormSection_Icc_mul (w : InfinitePlace F) {a' b' : ℝ} (ha' : 0 < a')
    {E₁ : Set (IdeleGroup (𝓞 F) F)} (hE₁ : IsCompact E₁) :
    IsCompact {g : IdeleGroup (𝓞 F) F |
      ∃ r ∈ Set.Icc a' b', ∃ hr : 0 < r, ∃ e ∈ E₁,
        g = ideleNormSection F w (mkPos r hr) * e} := by
  let sMap : ℝ → IdeleGroup (𝓞 F) F :=
    fun r ↦ ideleNormSection F w (posRealExpHomeomorph (Real.log r))
  have hsMap_cont : ContinuousOn sMap (Set.Icc a' b') :=
    ((ideleNormSection F w).continuous.comp posRealExpHomeomorph.continuous).comp_continuousOn
      (Real.continuousOn_log.mono fun r hr ↦ (lt_of_lt_of_le ha' hr.1).ne')
  have hsMap_eq : ∀ {r : ℝ}, (hr : 0 < r) → sMap r = ideleNormSection F w (mkPos r hr) := by
    intro r hr
    refine congrArg (ideleNormSection F w) (Units.ext <| NNReal.eq ?_)
    rw [posRealExpHomeomorph_apply, coe_mkPos, coe_mkPos, Real.exp_log hr]
  have hset : {g : IdeleGroup (𝓞 F) F |
      ∃ r ∈ Set.Icc a' b', ∃ hr : 0 < r, ∃ e ∈ E₁, g = ideleNormSection F w (mkPos r hr) * e} =
      (fun p : IdeleGroup (𝓞 F) F × IdeleGroup (𝓞 F) F ↦ p.1 * p.2) ''
        ((sMap '' Set.Icc a' b') ×ˢ E₁) := by
    ext g
    constructor
    · rintro ⟨r, hrIcc, hr, e, he, rfl⟩
      exact ⟨(sMap r, e), ⟨⟨r, hrIcc, rfl⟩, he⟩, by rw [hsMap_eq hr]⟩
    · rintro ⟨⟨x, e⟩, ⟨⟨r, hrIcc, rfl⟩, he⟩, rfl⟩
      have hr : 0 < r := lt_of_lt_of_le ha' hrIcc.1
      exact ⟨r, hrIcc, hr, e, he, by rw [hsMap_eq hr]⟩
  rw [hset]
  exact ((isCompact_Icc.image_of_continuousOn hsMap_cont).prod hE₁).image continuous_mul

/-! ### Uniform Convergence of Theta Difference Quotients (Eqs. (2.2.4.21)--(2.2.4.22)) -/

private lemma uniform_globalTheta_diffQuot_pureTensor_on_compact
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedSpace F, ℂ))
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F))
    {K : Set (IdeleGroup (𝓞 F) F)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → ∀ ht : 0 < t, ∀ g ∈ K,
      ‖(globalTheta F (mulTranslateFun F (γ (mkPos t ht)) (pureTensor F f_inf f_f)) g -
          globalTheta F (pureTensor F f_inf f_f) g) / ((t - 1 : ℝ) : ℂ) -
        globalTheta F (dirDerivFun F γ (pureTensor F f_inf f_f)) g‖ < ε := by
  obtain ⟨J, M, hM_pos, hM_bound, hJ⟩ :=
    exists_lattice_and_bound_of_localSchwartz_isCompact F hf_f hK
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_tsum_all_diffQuot_sub_mixedDirDeriv_lt F γ f_inf J
    (hK.image (continuous_ideleInfMixedUnit F)) (div_pos hε hM_pos)
  refine ⟨δ, hδ_pos, fun t ht_dist ht_lt ht g hg ↦ ?_⟩
  let f₀ : AdeleRing (𝓞 F) F → ℂ := pureTensor F f_inf f_f
  have hf₀_mem : f₀ ∈ AdelicSchwartz F := pureTensor_mem_adelicSchwartz F f_inf hf_f
  have hf₁_mem : mulTranslateFun F (γ (mkPos t ht)) f₀ ∈ AdelicSchwartz F :=
    mulTranslateFun_mem_adelicSchwartz F _ hf₀_mem
  have hf₂_mem : dirDerivFun F γ f₀ ∈ AdelicSchwartz F :=
    dirDerivFun_mem_adelicSchwartz F γ hf₀_mem
  have hS₁ := summable_globalTheta_of_mem_adelicSchwartz F hf₁_mem g
  have hS₀ := summable_globalTheta_of_mem_adelicSchwartz F hf₀_mem g
  have hS₂ := summable_globalTheta_of_mem_adelicSchwartz F hf₂_mem g
  let term : F → ℂ := fun x ↦
    (mulTranslateFun F (γ (mkPos t ht)) f₀
        (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F)) -
      f₀ (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))) / ((t - 1 : ℝ) : ℂ) -
    dirDerivFun F γ f₀ (algebraMap F (AdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F))
  have hcomb : (globalTheta F (mulTranslateFun F (γ (mkPos t ht)) f₀) g -
        globalTheta F f₀ g) / ((t - 1 : ℝ) : ℂ) -
      globalTheta F (dirDerivFun F γ f₀) g = ∑' x : F, term x := by
    rw [globalTheta_def, globalTheta_def, globalTheta_def, ← hS₁.tsum_sub hS₀,
      ← tsum_div_const, ← ((hS₁.sub hS₀).div_const _).tsum_sub hS₂]
  have hterm_norm : Summable (fun x : F ↦ ‖term x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun x ↦ norm_diffQuot_sub_le _ _ _ (t - 1))
      ((((summable_norm_globalTheta_of_mem_adelicSchwartz F hf₁_mem g).add
        (summable_norm_globalTheta_of_mem_adelicSchwartz F hf₀_mem g)).div_const |t - 1|).add
        (summable_norm_globalTheta_of_mem_adelicSchwartz F hf₂_mem g))
  let archErr : mixedSpace F → ℂ := fun z ↦
    (f_inf (mixedOneParamCurve γ t * (z * (ideleInfMixedUnit F g : mixedSpace F))) -
      f_inf (z * (ideleInfMixedUnit F g : mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
    mixedDirDerivCLM F (oneParamGenerator γ) f_inf (z * (ideleInfMixedUnit F g : mixedSpace F))
  have hterm_eq : ∀ x : F, term x = archErr (mixedEmbedding F x) *
      f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) := fun x ↦ by
    simp only [term, f₀, mulTranslateFun_apply, dirDerivFun_pureTensor,
      pureTensor_oneParam_mul_algebraMap_mul F γ f_inf f_f ht, pureTensor_algebraMap_mul, archErr]
    ring
  have harch_sum : Summable (fun ξ : idealLattice F J ↦ ‖archErr (ξ : mixedSpace F)‖) := by
    have hs1 : Summable (fun ξ : idealLattice F J ↦
        ‖f_inf (mixedOneParamCurve γ t *
          ((ξ : mixedSpace F) * (ideleInfMixedUnit F g : mixedSpace F)))‖) := by
      have hEq : (fun ξ : idealLattice F J ↦
          ‖f_inf (mixedOneParamCurve γ t *
            ((ξ : mixedSpace F) * (ideleInfMixedUnit F g : mixedSpace F)))‖) =
          fun ξ : idealLattice F J ↦ ‖f_inf ((ξ : mixedSpace F) *
            (ideleInfMixedUnit F (γ (mkPos t ht) * g) : mixedSpace F))‖ := by
        ext ξ
        rw [coe_ideleInfMixedUnit_oneParam_mul F γ ht g, mul_left_comm]
      rw [hEq]
      exact summable_norm_schwartz_idealLattice_mul F f_inf J
        (ideleInfMixedUnit F (γ (mkPos t ht) * g))
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_diffQuot_sub_le _ _ _ (t - 1))
      (((hs1.add (summable_norm_schwartz_idealLattice_mul F f_inf J
        (ideleInfMixedUnit F g))).div_const |t - 1|).add
        (summable_norm_schwartz_idealLattice_mul F
          (mixedDirDerivCLM F (oneParamGenerator γ) f_inf) J (ideleInfMixedUnit F g)))
  have hsupp : ∀ x : F, mixedEmbedding F x ∉ idealLattice F J → ‖term x‖ = 0 := fun x hx ↦ by
    have h0 : f_f (algebraMap F (FiniteAdeleRing (𝓞 F) F) x * (g : AdeleRing (𝓞 F) F).2) = 0 :=
      by_contra fun hne ↦ hx (hJ g hg x hne)
    rw [hterm_eq x, h0, mul_zero, norm_zero]
  have hlat_le : ∀ ξ : idealLattice F J,
      ‖term ((equivIdealLattice F J).symm ξ).1‖ ≤ M * ‖archErr (ξ : mixedSpace F)‖ := fun ξ ↦ by
    rw [hterm_eq, norm_mul, mixedEmbedding_equivIdealLattice_symm, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_bound _) (norm_nonneg _)
  have hterm_lat_sum : Summable (fun ξ : idealLattice F J ↦
      ‖term ((equivIdealLattice F J).symm ξ).1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hlat_le (harch_sum.mul_left M)
  rw [hcomb]
  calc
    ‖∑' x : F, term x‖ ≤ ∑' x : F, ‖term x‖ := norm_tsum_le_tsum_norm hterm_norm
    _ = ∑' ξ : idealLattice F J, ‖term ((equivIdealLattice F J).symm ξ).1‖ :=
      tsum_eq_tsum_idealLattice F J hsupp
    _ ≤ ∑' ξ : idealLattice F J, M * ‖archErr (ξ : mixedSpace F)‖ :=
      Summable.tsum_le_tsum hlat_le hterm_lat_sum (harch_sum.mul_left M)
    _ = M * ∑' ξ : idealLattice F J, ‖archErr (ξ : mixedSpace F)‖ := tsum_mul_left
    _ < M * (ε / M) :=
      mul_lt_mul_of_pos_left (hδ t ht_dist ht_lt ht (ideleInfMixedUnit F g) ⟨g, hg, rfl⟩) hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- For every continuous one-parameter subgroup `γ`, every `f : AdelicSchwartz F`, and every
compact subset `K` of `IdeleGroup (𝓞 F) F`, the global theta difference quotients converge
uniformly on `K` to `globalTheta F (dirDeriv F γ f).1` as `t → 1`. -/
theorem uniform_globalTheta_diffQuot_on_compact
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    {K : Set (IdeleGroup (𝓞 F) F)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → ∀ ht : 0 < t, ∀ g ∈ K,
      ‖(globalTheta F (mulTranslate F (γ (mkPos t ht)) f).1 g -
          globalTheta F f.1 g) / ((t - 1 : ℝ) : ℂ) -
        globalTheta F (dirDeriv F γ f).1 g‖ < ε := by
  obtain ⟨n, f_inf, f_f, hf_f, hf_eq⟩ := exists_finset_sum_pureTensor F f.2
  let f_pure : Fin n → AdelicSchwartz F := fun i ↦
    ⟨pureTensor F (f_inf i) (f_f i), pureTensor_mem_adelicSchwartz F (f_inf i) (hf_f i)⟩
  have hf_sum : f = ∑ i : Fin n, f_pure i := by
    apply Subtype.ext
    rw [hf_eq, Submodule.coe_sum]
  by_cases hn : n = 0
  · subst hn
    have hf0 : f = 0 := by simpa using hf_sum
    refine ⟨1, zero_lt_one, fun t _ _ ht g _ ↦ ?_⟩
    rw [hf0, map_zero, map_zero]
    simpa using hε
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    choose δ_fun hδ_pos hδ using fun i : Fin n ↦
      uniform_globalTheta_diffQuot_pureTensor_on_compact F γ (f_inf i) (hf_f i) hK
        (div_pos hε (Nat.cast_pos.mpr hn_pos))
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δ_fun, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i,
      fun t ht_dist ht_lt ht g hg ↦ ?_⟩
    have hθ₁ : globalTheta F (mulTranslate F (γ (mkPos t ht)) f).1 g =
        ∑ i : Fin n, globalTheta F
          (mulTranslateFun F (γ (mkPos t ht)) (pureTensor F (f_inf i) (f_f i))) g := by
      rw [hf_sum, map_sum, Submodule.coe_sum, globalTheta_finset_sum F Finset.univ
        (fun i ↦ (mulTranslate F (γ (mkPos t ht)) (f_pure i)).1)
        (fun i _ ↦ (mulTranslate F (γ (mkPos t ht)) (f_pure i)).2) g]
      simp only [mulTranslate_def, f_pure]
    have hθ₀ : globalTheta F f.1 g =
        ∑ i : Fin n, globalTheta F (pureTensor F (f_inf i) (f_f i)) g := by
      rw [hf_eq]
      exact globalTheta_finset_sum F Finset.univ (fun i ↦ pureTensor F (f_inf i) (f_f i))
        (fun i _ ↦ pureTensor_mem_adelicSchwartz F (f_inf i) (hf_f i)) g
    have hθ₂ : globalTheta F (dirDeriv F γ f).1 g =
        ∑ i : Fin n, globalTheta F (dirDerivFun F γ (pureTensor F (f_inf i) (f_f i))) g := by
      rw [hf_sum, map_sum, Submodule.coe_sum, globalTheta_finset_sum F Finset.univ
        (fun i ↦ (dirDeriv F γ (f_pure i)).1) (fun i _ ↦ (dirDeriv F γ (f_pure i)).2) g]
      simp only [dirDeriv_def, f_pure]
    rw [hθ₁, hθ₀, hθ₂, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    calc
      ∑ i : Fin n,
          ‖(globalTheta F
              (mulTranslateFun F (γ (mkPos t ht)) (pureTensor F (f_inf i) (f_f i))) g -
            globalTheta F (pureTensor F (f_inf i) (f_f i)) g) / ((t - 1 : ℝ) : ℂ) -
          globalTheta F (dirDerivFun F γ (pureTensor F (f_inf i) (f_f i))) g‖
          < ∑ _i : Fin n, (ε / (n : ℝ)) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
        hδ i t ht_dist (ht_lt.trans_le (Finset.inf'_le δ_fun (Finset.mem_univ i))) ht g hg
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn)]

/-- Uniform convergence of global theta difference quotients specialized to norm-section products
`τ([a', b']) · E₁`: for `r ∈ [a', b']` (`0 < a'`) and `e ∈ E₁` (`E₁` compact), the difference
quotients converge uniformly to `globalTheta F (dirDeriv F γ f).1` as `t → 1`. -/
theorem uniform_globalTheta_diffQuot_on_section_mul_normOne
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (w : InfinitePlace F) {a' b' : ℝ} (ha' : 0 < a')
    {E₁ : Set (IdeleGroup (𝓞 F) F)} (hE₁ : IsCompact E₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → ∀ ht : 0 < t,
      ∀ r ∈ Set.Icc a' b', ∀ hr : 0 < r, ∀ e ∈ E₁,
        ‖(globalTheta F (mulTranslate F (γ (mkPos t ht)) f).1
            (ideleNormSection F w (mkPos r hr) * e) -
            globalTheta F f.1 (ideleNormSection F w (mkPos r hr) * e)) / ((t - 1 : ℝ) : ℂ) -
          globalTheta F (dirDeriv F γ f).1 (ideleNormSection F w (mkPos r hr) * e)‖ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_globalTheta_diffQuot_on_compact F γ f
    (isCompact_ideleNormSection_Icc_mul F w ha' hE₁) hε
  exact ⟨δ, hδ_pos, fun t ht_dist ht_lt ht r hrIcc hr e he ↦
    hδ t ht_dist ht_lt ht (ideleNormSection F w (mkPos r hr) * e) ⟨r, hrIcc, hr, e, he, rfl⟩⟩

/-! ### Compatibility with Directional Derivatives on `IdeleGroup` and `IdeleClassGroup` -/

/-- Pointwise differentiability of `r ↦ globalTheta F f.1 (γ(r) * g)` at `r = 1`, with derivative
`globalTheta F (dirDeriv F γ f).1 g`. -/
theorem hasDerivAt_globalTheta (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦ if hr : 0 < r then globalTheta F f.1 (γ (mkPos r hr) * g) else 0)
      (globalTheta F (dirDeriv F γ f).1 g) 1 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    uniform_globalTheta_diffQuot_on_compact F γ f (isCompact_singleton (x := g)) hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun r hr_ne hr_dist ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hr_ne
  rw [Real.dist_eq] at hr_dist
  have hr_pos : 0 < r := by
    have hlt1 : |r - 1| < 1 := hr_dist.trans_le (min_le_right δ₁ 1)
    rw [abs_lt] at hlt1
    linarith
  rw [dist_eq_norm, slope_def_module, dite_eq_left_of_eq_true (eq_true hr_pos),
    dite_eq_left_of_eq_true (eq_true zero_lt_one), mkPos_one, map_one, one_mul,
    Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  have htr := hδ₁ r (abs_pos.mpr (sub_ne_zero.mpr hr_ne)) (hr_dist.trans_le (min_le_left δ₁ 1))
    hr_pos g rfl
  rwa [mulTranslate_def, globalTheta_mulTranslate] at htr

/-- The difference quotient of `globalTheta F f.1` along `γ` converges at `r = 1` to
`globalTheta F (dirDeriv F γ f).1 g`. -/
theorem tendsto_globalTheta_diffQuot (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) :
    Filter.Tendsto
      (fun r : ℝ ↦
        if hr : 0 < r then
          (globalTheta F f.1 (γ (mkPos r hr) * g) - globalTheta F f.1 g) / ((r - 1 : ℝ) : ℂ)
        else 0)
      (nhdsWithin 1 {1}ᶜ) (nhds (globalTheta F (dirDeriv F γ f).1 g)) := by
  refine ((hasDerivAt_globalTheta F γ f g).tendsto_slope).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds zero_lt_one)] with r hr
  have hr_pos : 0 < r := hr
  rw [slope_def_module, dite_eq_left_of_eq_true (eq_true hr_pos),
    dite_eq_left_of_eq_true (eq_true hr_pos), dite_eq_left_of_eq_true (eq_true zero_lt_one),
    mkPos_one, map_one, one_mul, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- Directional derivative operator `∂_γ Φ` on functions `Φ : IdeleClassGroup (𝓞 F) F → ℂ` along a
continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F`. -/
def ideleClassDirDerivFun (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (Φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : IdeleClassGroup (𝓞 F) F) : ℂ :=
  deriv (fun r : ℝ ↦ if hr : 0 < r then Φ (QuotientGroup.mk (γ (mkPos r hr)) * c) else 0) 1

/-- Definitional expansion of `ideleClassDirDerivFun`. -/
theorem ideleClassDirDerivFun_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (Φ : IdeleClassGroup (𝓞 F) F → ℂ) (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassDirDerivFun F γ Φ c =
      deriv (fun r : ℝ ↦ if hr : 0 < r then Φ (QuotientGroup.mk (γ (mkPos r hr)) * c) else 0) 1 :=
  by rfl

/-- Pointwise differentiability on `C_F`: for every `f : AdelicSchwartz F` and idele class `c`,
the map `r ↦ ideleClassTheta F f.1 (γ(r) · c)` is differentiable at `1` with derivative
`ideleClassTheta F (dirDeriv F γ f).1 c`. -/
theorem hasDerivAt_ideleClassTheta (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (c : IdeleClassGroup (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦
        if hr : 0 < r then ideleClassTheta F f.1 (QuotientGroup.mk (γ (mkPos r hr)) * c) else 0)
      (ideleClassTheta F (dirDeriv F γ f).1 c) 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have hfun : (fun r : ℝ ↦
        if hr : 0 < r then
          ideleClassTheta F f.1 (QuotientGroup.mk (γ (mkPos r hr)) * QuotientGroup.mk g)
        else 0) =
      fun r : ℝ ↦ if hr : 0 < r then globalTheta F f.1 (γ (mkPos r hr) * g) else 0 := by
    ext r
    by_cases hr : 0 < r
    · simp only [dite_eq_left_of_eq_true (eq_true hr), ← QuotientGroup.mk_mul, ideleClassTheta_mk]
    · simp [hr]
  rw [hfun, ideleClassTheta_mk]
  exact hasDerivAt_globalTheta F γ f g

/-- Exact operator compatibility `∂_γ Φ_F(f) = Φ_F(∂_γ f)` on `C_F`: the idele-class directional
derivative of the global adelic theta function equals the global adelic theta function of the
directional derivative. -/
theorem ideleClassDirDerivFun_ideleClassTheta (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f : AdelicSchwartz F) :
    ideleClassDirDerivFun F γ (ideleClassTheta F f.1) =
      ideleClassTheta F (dirDeriv F γ f).1 :=
  funext fun c ↦ (hasDerivAt_ideleClassTheta F γ f c).deriv

/-- Continuity of `∂_γ Φ_F(f)` on `IdeleClassGroup (𝓞 F) F` for every `f : AdelicSchwartz F`. -/
theorem continuous_ideleClassDirDerivFun_ideleClassTheta (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f : AdelicSchwartz F) :
    Continuous (ideleClassDirDerivFun F γ (ideleClassTheta F f.1)) := by
  rw [ideleClassDirDerivFun_ideleClassTheta]
  exact continuous_ideleClassTheta_of_mem_adelicSchwartz F (dirDeriv F γ f).2

end TauCeti.GlobalNumberFields

end
