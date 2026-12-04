/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.PeriodizationOperators
public import Mathlib.Topology.Maps.OpenQuotient

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Quotient Topologies, Sections, and Weighted Quotient Seminorms for $\Phi_\gamma$

This module constructs the continuous linear right inverse `periodizeSectionCLM` to the
$\gamma^{\mathbb{Z}}$-periodization operator `periodizeCLM`, deduces that $\Phi_\gamma$ and the
isotypic restriction of $\Phi_{\gamma,\chi}$ are surjective open topological quotient maps
inducing canonical topological linear quotient isomorphisms, and bridges the quotient
seminorms on $S(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ to Euler derivatives $(t\partial_t)^k$.

## Main declarations

* **Continuous linear right inverse and open quotient properties**:
  - `periodizeSectionCLM`, `periodizeSectionCLM_apply`, `periodizeCLM_periodizeSectionCLM`,
    `periodizeCLM_surjective`, `isQuotientMap_periodizeCLM`, `isOpenQuotientMap_periodizeCLM`,
    `isOpenMap_periodizeCLM`, `periodizeQuotientCLE`, `periodizeQuotientCLE_mkQ`,
    `periodizeQuotientCLE_mk`, `periodizeQuotientCLE_symm_apply`.
* **Surjectivity and open quotient map onto $\omega$-isotypic subspaces**:
  - `periodizeCharCLM_surjective_isotypicSubspace`, `periodizeCharIsotypicCLM`,
    `coe_periodizeCharIsotypicCLM_apply`, `isQuotientMap_periodizeCharIsotypicCLM`,
    `isOpenQuotientMap_periodizeCharIsotypicCLM`, `isOpenMap_periodizeCharIsotypicCLM`.
* **Special case $G = \mathbb{R}_{>0}$ and weighted quotient seminorms**:
  - `posRealQuotSchwartzCLE_periodizeCLM`, `posRealExpSeminorm`, `posRealExpSeminorm_apply`,
    `posRealQuotientCLE`, `posRealQuotientCLE_mkQ`, `posRealQuotientCLE_mk`,
    `posRealQuotientCLE_symm_apply`,
    `posRealQuotientSeminorm`, `posRealQuotientSeminorm_apply`,
    `continuous_posRealQuotientSeminorm`,
    `derivSeminorm_posRealQuotSchwartzCLE_le_const_mul_posRealQuotientSeminorm`,
    `withSeminorms_posRealQuotientSeminorm_of_one_le`, `withSeminorms_posRealQuotientSeminorm`,
    `pow_mul_eulerSupSeminorm_zero_le_posRealQuotientSeminorm`,
    `eulerSupSeminorm_zero_expSystemElem`,
    `pow_le_const_mul_posRealQuotientSeminorm_expSystemElem`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace LocallyConvex.PeriodicSchauder

/-! ### Continuous Linear Right Inverse, Surjectivity, and Open Quotient Property -/

section PeriodizeSectionAndQuotient

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `wordLen` of a product `∏ i ∈ u, f i ^ n i` in any commutative group. -/
private lemma wordLen_finset_prod_zpow_le_aux {Γ ι : Type*} [CommGroup Γ] {S : Finset Γ}
    (u : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ u, f i ∈ fgSubgroup S) (n : ι → ℤ) :
    wordLen S (∏ i ∈ u, f i ^ n i) ≤ ∑ i ∈ u, (n i).natAbs * wordLen S (f i) := by
  classical
  have hzpow : ∀ {g : Γ}, g ∈ fgSubgroup S → ∀ k : ℤ,
      wordLen S (g ^ k) ≤ k.natAbs * wordLen S g := fun {g} hg k ↦ by
    have hnat : ∀ m : ℕ, wordLen S (g ^ m) ≤ m * wordLen S g := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.succ_mul]
        exact (wordLen_mul_le (Subgroup.pow_mem _ hg m) hg).trans (Nat.add_le_add_right ih _)
    cases k with
    | ofNat m => simpa using hnat m
    | negSucc m =>
      rw [zpow_negSucc, Int.natAbs_negSucc, wordLen_inv (Subgroup.pow_mem _ hg (m + 1))]
      exact hnat (m + 1)
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hiu ih =>
    rw [Finset.prod_insert hiu, Finset.sum_insert hiu]
    have hfi := hf i (Finset.mem_insert_self i u)
    have hfu : ∀ j ∈ u, f j ∈ fgSubgroup S := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (wordLen_mul_le (Subgroup.zpow_mem _ hfi _)
      (Subgroup.prod_mem _ fun j hj ↦ Subgroup.zpow_mem _ (hfu j hj) _)).trans
      (Nat.add_le_add (hzpow hfi (n i)) (ih hfu))

/-- Norm-one restriction map `PontryaginDual (G ⧸ gammaSubgroup γ) →*
PontryaginDual (normOneSubgroup mod)`. -/
private def quotientProjNormOne (mod : G →ₜ* ℝ≥0ˣ) (γ : G) :
    PontryaginDual (G ⧸ gammaSubgroup γ) →* PontryaginDual (normOneSubgroup mod) :=
  (restrictNormOne mod).toMonoidHom.comp
    ((Subgroup.subtype (gammaPerp γ)).comp (quotientDualEquivGammaPerp γ).toMonoidHom)

/-- Fiberwise exponential frequency along `τ` for a quotient character
`ψ : PontryaginDual (G ⧸ gammaSubgroup γ)`. -/
private def quotientX0Char (τ : ℝ≥0ˣ →ₜ* G) (γ : G)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ)) : ℝ :=
  x0Char τ (quotientDualEquivGammaPerp γ ψ).1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma quotientX0Char_mul (τ : ℝ≥0ˣ →ₜ* G) (γ : G)
    (ψ₁ ψ₂ : PontryaginDual (G ⧸ gammaSubgroup γ)) :
    quotientX0Char τ γ (ψ₁ * ψ₂) = quotientX0Char τ γ ψ₁ + quotientX0Char τ γ ψ₂ := by
  dsimp only [quotientX0Char]
  rw [map_mul, Subgroup.coe_mul, x0Char_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma abs_quotientX0Char_le (τ : ℝ≥0ˣ →ₜ* G) (γ : G)
    (S_quot : Finset (PontryaginDual (G ⧸ gammaSubgroup γ)))
    {ψ : PontryaginDual (G ⧸ gammaSubgroup γ)} (hψ : ψ ∈ fgSubgroup S_quot) :
    |quotientX0Char τ γ ψ| ≤
      (∑ s : S_quot, |quotientX0Char τ γ s.1|) * (wordLen S_quot ψ : ℝ) := by
  obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hψ
  let f : PontryaginDual (G ⧸ gammaSubgroup γ) →* Multiplicative ℝ :=
    { toFun := fun q ↦ Multiplicative.ofAdd (quotientX0Char τ γ q)
      map_one' := by simp [quotientX0Char]
      map_mul' := fun q₁ q₂ ↦ by simp [quotientX0Char_mul, ofAdd_add] }
  have h1 : quotientX0Char τ γ ψ = ∑ s : S_quot, (n s : ℝ) * quotientX0Char τ γ s.1 := by
    have hp := congrArg Multiplicative.toAdd (map_prod f (fun s : S_quot ↦ s.1 ^ n s) Finset.univ)
    rw [toAdd_prod, hprod] at hp
    change quotientX0Char τ γ ψ = _ at hp
    rw [hp]
    exact Finset.sum_congr rfl fun s _ ↦ by
      have hz := congrArg Multiplicative.toAdd (map_zpow f s.1 (n s))
      simpa [f, toAdd_zpow, zsmul_eq_mul] using hz
  rw [h1]
  calc |∑ s : S_quot, (n s : ℝ) * quotientX0Char τ γ s.1|
      ≤ ∑ s : S_quot, |(n s : ℝ) * quotientX0Char τ γ s.1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S_quot, ((n s).natAbs : ℝ) * |quotientX0Char τ γ s.1| :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ ∑ s : S_quot, ((n s).natAbs : ℝ) * ∑ t : S_quot, |quotientX0Char τ γ t.1| :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun t : S_quot ↦ |quotientX0Char τ γ t.1|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)) (Nat.cast_nonneg _)
    _ = (∑ t : S_quot, |quotientX0Char τ γ t.1|) * (wordLen S_quot ψ : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]; congr 1; exact_mod_cast hsum

/-- Auxiliary lemma: `IsExpSchwartzStepOn` and bounded step estimate for multiplying a
`DiscreteSchwartzStep S_quot` synthesis by a compactly supported smooth function `ηC`. -/
private theorem periodizeSection_step_data (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    [DecidableEq (PontryaginDual (normOneSubgroup mod))]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (ηC : ExpSchwartzReal)
    (S_quot : Finset (PontryaginDual (G ⧸ gammaSubgroup γ))) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    let S := S_quot.image (quotientProjNormOne mod γ)
    let M₀ : ℝ := max 1 (∑ s : S_quot, |quotientX0Char τ γ s.1|)
    (∀ a : DiscreteSchwartzStep S_quot,
      IsExpSchwartzStepOn mod τ S
        (fun x : G ↦ ηC (Real.log (normVal mod x)) *
          (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
            (x : G ⧸ gammaSubgroup γ))) ∧
    (∀ (d N k : ℕ) (a : DiscreteSchwartzStep S_quot)
        (ω : fgSubgroup S) (u : ℝ),
      (1 + (wordLen S ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
        ‖iteratedDeriv k (fiberFourierMode mod τ
          (fun x : G ↦ ηC (Real.log (normVal mod x)) *
            (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
              (x : G ⧸ gammaSubgroup γ)) ω.1) u‖ ≤
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i) *
            stepL1Seminorm S_quot (d + (k - i)) a) := by
  classical
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let S := S_quot.image (quotientProjNormOne mod γ)
  let M₀ : ℝ := max 1 (∑ s : S_quot, |quotientX0Char τ γ s.1|)
  have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
  have hcount : Countable (fgSubgroup S_quot) := by
    refine Set.countable_univ_iff.mp ?_
    have huniv : (Set.univ : Set (fgSubgroup S_quot)) =
        ⋃ R : ℕ, {g : fgSubgroup S_quot | wordLen S_quot g.1 ≤ R} := by
      ext g; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact ⟨_, le_rfl⟩
    rw [huniv]
    exact Set.countable_iUnion fun R ↦ (finite_wordLen_le S_quot R).countable
  have hproj_mem_wl : ∀ ψ ∈ fgSubgroup S_quot,
      quotientProjNormOne mod γ ψ ∈ fgSubgroup S ∧
        wordLen S (quotientProjNormOne mod γ ψ) ≤ wordLen S_quot ψ := fun ψ hψ ↦ by
    obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hψ
    have hprod2 : quotientProjNormOne mod γ ψ = ∏ s : S_quot,
        (quotientProjNormOne mod γ s.1) ^ n s := by
      rw [← hprod, map_prod]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [map_zpow]
    have hmem : quotientProjNormOne mod γ ψ ∈ fgSubgroup S := by
      rw [hprod2]
      exact Subgroup.prod_mem _ fun s _ ↦ Subgroup.zpow_mem _
        (subset_fgSubgroup (Finset.mem_image_of_mem _ s.2)) _
    refine ⟨hmem, ?_⟩
    calc wordLen S (quotientProjNormOne mod γ ψ)
        = wordLen S (∏ s : S_quot, (quotientProjNormOne mod γ s.1) ^ n s) := by rw [hprod2]
      _ ≤ ∑ s : S_quot, (n s).natAbs * wordLen S (quotientProjNormOne mod γ s.1) :=
          wordLen_finset_prod_zpow_le_aux Finset.univ _
            (fun s _ ↦ subset_fgSubgroup (Finset.mem_image_of_mem _ s.2)) n
      _ ≤ ∑ s : S_quot, (n s).natAbs * 1 := Finset.sum_le_sum fun s _ ↦
          Nat.mul_le_mul_left _ (wordLen_mem_self (Finset.mem_image_of_mem _ s.2))
      _ = wordLen S_quot ψ := by simpa using hsum
  have hx0_le : ∀ ψ ∈ fgSubgroup S_quot,
      |quotientX0Char τ γ ψ| ≤ M₀ * (1 + (wordLen S_quot ψ : ℝ)) := fun ψ hψ ↦ by
    have h1 := abs_quotientX0Char_le τ γ S_quot hψ
    have hsum_le : ∑ s : S_quot, |quotientX0Char τ γ s.1| ≤ M₀ := le_max_right _ _
    have hwl_le : (wordLen S_quot ψ : ℝ) ≤ 1 + (wordLen S_quot ψ : ℝ) := by linarith
    exact h1.trans (mul_le_mul hsum_le hwl_le (Nat.cast_nonneg _) hM₀_nn)
  let sliceTerm : DiscreteSchwartzStep S_quot → PontryaginDual (normOneSubgroup mod) →
      fgSubgroup S_quot → ℝ → ℂ := fun a ω ψ u ↦
    if quotientProjNormOne mod γ ψ.1 = ω then
      a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u)
    else 0
  let sliceMode : DiscreteSchwartzStep S_quot → PontryaginDual (normOneSubgroup mod) →
      ℝ → ℂ := fun a ω u ↦ ∑' ψ : fgSubgroup S_quot, sliceTerm a ω ψ u
  have hmode_eq : ∀ (a : DiscreteSchwartzStep S_quot) (ω : PontryaginDual (normOneSubgroup mod))
      (u : ℝ),
      fiberFourierMode mod τ
        (fun x : G ↦ ηC (Real.log (normVal mod x)) *
          (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
            (x : G ⧸ gammaSubgroup γ)) ω u =
        ηC u * sliceMode a ω u := fun a ω u ↦ by
    rw [fiberFourierMode_def]
    let t : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd u)
    have hη_const : ∀ g : normOneSubgroup mod,
        Real.log (normVal mod ((g : G) * τ t)) = u := fun g ↦ by
      rw [normVal_mul, normVal_eq_one_of_mem_normOneSubgroup mod g.2, one_mul, normVal_def, hτ,
        coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
    have hφ_series : ∀ g : normOneSubgroup mod,
        (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
          (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) =
        ∑' ψ : fgSubgroup S_quot,
          a ψ.1 * ((quotientProjNormOne mod γ ψ.1 g : ℂ) *
            Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u)) := fun g ↦ by
      rw [compactFourierCLE_symm_apply, fourierSynthesisFun_def]
      have hsupp : Function.support (fun ψ : PontryaginDual (G ⧸ gammaSubgroup γ) ↦
          (DiscreteSchwartz.ofStep S_quot a) ψ *
            (ψ (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) : ℂ)) ⊆
          (fgSubgroup S_quot : Set (PontryaginDual (G ⧸ gammaSubgroup γ))) := fun ψ hψ ↦ by
        by_contra hnot
        exact hψ (by
          change a ψ * _ = 0
          rw [a.apply_eq_zero_of_notMem hnot, zero_mul])
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      refine tsum_congr fun ψ ↦ ?_
      change a ψ.1 * (ψ.1 (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) : ℂ) = _
      have h1 : ψ.1 (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) =
          (quotientDualEquivGammaPerp γ ψ.1).1 ((g : G) * τ t) :=
        (quotientDualEquivGammaPerp_apply γ ψ.1 ((g : G) * τ t)).symm
      have hlogt : Real.log ((t : ℝ≥0) : ℝ) = u := by
        dsimp only [t]; rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
      have h2 : (((quotientDualEquivGammaPerp γ ψ.1).1 (τ t) : Circle) : ℂ) =
          Complex.exp (Complex.I * (quotientX0Char τ γ ψ.1 : ℂ) * (u : ℂ)) := by
        simpa only [quotientX0Char, hlogt] using
          coe_apply_section_eq_exp τ (quotientDualEquivGammaPerp γ ψ.1).1 t
      rw [h1, map_mul, Circle.coe_mul, h2]
      rfl
    have hintegrand : (fun g : normOneSubgroup mod ↦
        ηC (Real.log (normVal mod ((g : G) * τ t))) *
          (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
            (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) *
          star (ω g : ℂ)) = fun g : normOneSubgroup mod ↦
        ηC u * ∑' ψ : fgSubgroup S_quot,
          a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) *
            ((quotientProjNormOne mod γ ψ.1 g : ℂ) * star (ω g : ℂ)) := funext fun g ↦ by
      rw [hη_const g, hφ_series g, mul_assoc, ← tsum_mul_right]
      congr 1; refine tsum_congr fun ψ ↦ by ring
    rw [hintegrand, MeasureTheory.integral_const_mul]
    congr 1
    have hint : ∀ ψ : fgSubgroup S_quot,
        Integrable (fun g : normOneSubgroup mod ↦
          a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) *
            ((quotientProjNormOne mod γ ψ.1 g : ℂ) * star (ω g : ℂ)))
          (TauCeti.haarProb (normOneSubgroup mod)) := fun ψ ↦
      (continuous_const.mul ((continuous_subtype_val.comp
        (quotientProjNormOne mod γ ψ.1).continuous).mul
        (continuous_star.comp (continuous_subtype_val.comp
          ω.continuous)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hnorm_sum : Summable (fun ψ : fgSubgroup S_quot ↦
        ∫ g : normOneSubgroup mod,
          ‖a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) *
            ((quotientProjNormOne mod γ ψ.1 g : ℂ) * star (ω g : ℂ))‖
          ∂(TauCeti.haarProb (normOneSubgroup mod))) := by
      have hconst : (fun ψ : fgSubgroup S_quot ↦
          ∫ g : normOneSubgroup mod,
            ‖a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) *
              ((quotientProjNormOne mod γ ψ.1 g : ℂ) * star (ω g : ℂ))‖
            ∂(TauCeti.haarProb (normOneSubgroup mod))) = fun ψ : fgSubgroup S_quot ↦ ‖a ψ.1‖ := by
        funext ψ
        have harg : (Complex.I * (quotientX0Char τ γ ψ.1 : ℂ)) * (u : ℂ) =
            ((quotientX0Char τ γ ψ.1 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hpt : (fun g : normOneSubgroup mod ↦
            ‖a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) *
              ((quotientProjNormOne mod γ ψ.1 g : ℂ) * star (ω g : ℂ))‖) =
            fun _ ↦ ‖a ψ.1‖ := funext fun g ↦ by
          rw [norm_mul, norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe,
            harg, Complex.norm_exp_ofReal_mul_I]
          ring
        rw [hpt]; simp
      rw [hconst]
      simpa only [pow_zero, one_mul] using a.summable_weight_mul_norm 0
    rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
    refine tsum_congr fun ψ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_mul_star_pontryaginDual_compact]
    dsimp only [sliceTerm]; split_ifs with h <;> simp
  have hterm_cd : ∀ (a : DiscreteSchwartzStep S_quot) (ω : PontryaginDual (normOneSubgroup mod))
      (ψ : fgSubgroup S_quot), ContDiff ℝ (⊤ : ℕ∞) (sliceTerm a ω ψ) := fun a ω ψ ↦ by
    dsimp only [sliceTerm]; split_ifs
    · exact contDiff_const.mul
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    · exact contDiff_const
  have hterm_bound : ∀ (a : DiscreteSchwartzStep S_quot) (ω : PontryaginDual (normOneSubgroup mod))
      (j : ℕ) (ψ : fgSubgroup S_quot) (t : ℝ),
      ‖iteratedFDeriv ℝ j (sliceTerm a ω ψ) t‖ ≤
        M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ j * ‖a ψ.1‖) := fun a ω j ψ t ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    dsimp only [sliceTerm]; split_ifs with h
    · let cψ : ℂ := Complex.I * quotientX0Char τ γ ψ.1
      have hcd : (fun r : ℝ ↦ a ψ.1 * Complex.exp (cψ * r)) =
          a ψ.1 • (fun r : ℝ ↦ Complex.exp (cψ * r)) := rfl
      have hexp_d : ∀ (r : ℝ), iteratedDeriv j (fun s : ℝ ↦ Complex.exp (cψ * (s : ℂ))) r =
          cψ ^ j * Complex.exp (cψ * (r : ℂ)) := by
        clear t
        induction j with
        | zero => intro r; simp
        | succ m ihm =>
          intro r
          rw [iteratedDeriv_succ, show iteratedDeriv m (fun s : ℝ ↦ Complex.exp (cψ * (s : ℂ))) =
            fun s : ℝ ↦ cψ ^ m * Complex.exp (cψ * (s : ℂ)) from funext ihm]
          have hd : HasDerivAt (fun s : ℝ ↦ cψ * (s : ℂ)) cψ r := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul cψ
          rw [(hd.cexp.const_mul (cψ ^ m)).deriv, pow_succ]; ring
      have harg : cψ * (t : ℂ) = ((quotientX0Char τ γ ψ.1 * t : ℝ) : ℂ) * Complex.I := by
        dsimp only [cψ]; push_cast; ring
      have hncψ : ‖cψ‖ = |quotientX0Char τ γ ψ.1| := by
        dsimp only [cψ]
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hcd, iteratedDeriv_const_smul_field, hexp_d t, norm_smul, norm_mul, norm_pow,
        harg, Complex.norm_exp_ofReal_mul_I, mul_one, hncψ]
      have hpow : |quotientX0Char τ γ ψ.1| ^ j ≤ M₀ ^ j * (1 + (wordLen S_quot ψ.1 : ℝ)) ^ j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx0_le ψ.1 ψ.2) j
      calc ‖a ψ.1‖ * |quotientX0Char τ γ ψ.1| ^ j
          ≤ ‖a ψ.1‖ * (M₀ ^ j * (1 + (wordLen S_quot ψ.1 : ℝ)) ^ j) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ j * ‖a ψ.1‖) := by ring
    · rw [show (fun _ : ℝ ↦ (0 : ℂ)) = 0 from rfl, iteratedDeriv_const_zero, norm_zero]
      exact mul_nonneg (pow_nonneg hM₀_nn j) (mul_nonneg (by positivity) (norm_nonneg _))
  have hslice_cd : ∀ (a : DiscreteSchwartzStep S_quot) (ω : PontryaginDual (normOneSubgroup mod)),
      ContDiff ℝ (⊤ : ℕ∞) (sliceMode a ω) := fun a ω ↦
    contDiff_tsum (N := (⊤ : ℕ∞)) (fun ψ ↦ hterm_cd a ω ψ)
      (fun j _ ↦ (a.summable_weight_mul_norm j).mul_left _)
      (fun j ψ t _ ↦ hterm_bound a ω j ψ t)
  have hslice_bound : ∀ (d j : ℕ) (a : DiscreteSchwartzStep S_quot) (ω : fgSubgroup S) (u : ℝ),
      (1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedDeriv j (sliceMode a ω.1) u‖ ≤
        M₀ ^ j * stepL1Seminorm S_quot (d + j) a := fun d j a ω u ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have htsum := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (k := j)
      (f := sliceTerm a ω.1)
      (v := fun k ψ ↦ M₀ ^ k * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ k * ‖a ψ.1‖))
      (fun ψ ↦ hterm_cd a ω.1 ψ) (fun k _ ↦ (a.summable_weight_mul_norm k).mul_left _)
      (fun k ψ t _ ↦ hterm_bound a ω.1 k ψ t) le_top u
    rw [show sliceMode a ω.1 = fun t ↦ ∑' ψ : fgSubgroup S_quot, sliceTerm a ω.1 ψ t from rfl,
      htsum]
    have hterm_d : ∀ ψ : fgSubgroup S_quot,
        (1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖ ≤
          M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ (d + j) * ‖a ψ.1‖) := fun ψ ↦ by
      by_cases heq : quotientProjNormOne mod γ ψ.1 = ω.1
      · have hle_w : 1 + (wordLen S ω.1 : ℝ) ≤ 1 + (wordLen S_quot ψ.1 : ℝ) := by
          have := (hproj_mem_wl ψ.1 ψ.2).2
          rw [heq] at this
          linarith [Nat.cast_le (α := ℝ).mpr this]
        have hpow_d : (1 + (wordLen S ω.1 : ℝ)) ^ d ≤ (1 + (wordLen S_quot ψ.1 : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) hle_w d
        calc (1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖
            ≤ (1 + (wordLen S_quot ψ.1 : ℝ)) ^ d *
                (M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ j * ‖a ψ.1‖)) :=
              mul_le_mul hpow_d (hterm_bound a ω.1 j ψ u) (norm_nonneg _) (by positivity)
          _ = M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ (d + j) * ‖a ψ.1‖) := by
              rw [pow_add]; ring
      · have hz : sliceTerm a ω.1 ψ = 0 := funext fun _ ↦ by
          simp only [sliceTerm, heq, ↓reduceIte]; rfl
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hz, iteratedDeriv_const_zero, norm_zero,
          mul_zero]
        exact mul_nonneg (pow_nonneg hM₀_nn j) (mul_nonneg (by positivity) (norm_nonneg _))
    have hsum_fderiv : Summable (fun ψ : fgSubgroup S_quot ↦
        ‖iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖) :=
      ((a.summable_weight_mul_norm j).mul_left (M₀ ^ j)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun ψ ↦ hterm_bound a ω.1 j ψ u)
    calc (1 + (wordLen S ω.1 : ℝ)) ^ d * ‖∑' ψ : fgSubgroup S_quot,
            iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖
        ≤ (1 + (wordLen S ω.1 : ℝ)) ^ d *
            ∑' ψ : fgSubgroup S_quot, ‖iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_fderiv) (by positivity)
      _ = ∑' ψ : fgSubgroup S_quot,
            (1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedFDeriv ℝ j (sliceTerm a ω.1 ψ) u‖ :=
          tsum_mul_left.symm
      _ ≤ ∑' ψ : fgSubgroup S_quot,
            M₀ ^ j * ((1 + (wordLen S_quot ψ.1 : ℝ)) ^ (d + j) * ‖a ψ.1‖) :=
          (hsum_fderiv.mul_left _).tsum_le_tsum hterm_d
            ((a.summable_weight_mul_norm (d + j)).mul_left _)
      _ = M₀ ^ j * stepL1Seminorm S_quot (d + j) a := by
          rw [tsum_mul_left, stepL1Seminorm_apply]
  have hmain_bound : ∀ (d N k : ℕ) (a : DiscreteSchwartzStep S_quot) (ω : fgSubgroup S) (u : ℝ),
      (1 + (wordLen S ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
        ‖iteratedDeriv k (fun t : ℝ ↦ ηC t * sliceMode a ω.1 t) u‖ ≤
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i) *
            stepL1Seminorm S_quot (d + (k - i)) a := fun d N k a ω u ↦ by
    have hleib : iteratedDeriv k (fun t : ℝ ↦ ηC t * sliceMode a ω.1 t) u =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i ηC u *
          iteratedDeriv (k - i) (sliceMode a ω.1) u := by
      change iteratedDeriv k (ηC.toFun * sliceMode a ω.1) u = _
      exact iteratedDeriv_mul
        ((ηC.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        (((hslice_cd a ω.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hleib]
    calc (1 + (wordLen S ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
          ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i ηC u *
            iteratedDeriv (k - i) (sliceMode a ω.1) u‖
        ≤ (1 + (wordLen S ω.1 : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
            ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) * iteratedDeriv i ηC u *
              iteratedDeriv (k - i) (sliceMode a ω.1) u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i ηC u‖) *
            ((1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedDeriv (k - i) (sliceMode a ω.1) u‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]; ring
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i) *
              stepL1Seminorm S_quot (d + (k - i)) a := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := exp_mul_norm_iteratedDeriv_le_expSeminorm ηC N i u
          have h2 := hslice_bound d (k - i) a ω u
          have hchoose : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
          have hmul : (k.choose i : ℝ) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i ηC u‖) ≤
              (k.choose i : ℝ) * expSeminorm N i ηC :=
            mul_le_mul_of_nonneg_left h1 hchoose
          calc (k.choose i : ℝ) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i ηC u‖) *
                ((1 + (wordLen S ω.1 : ℝ)) ^ d * ‖iteratedDeriv (k - i) (sliceMode a ω.1) u‖)
              ≤ ((k.choose i : ℝ) * expSeminorm N i ηC) *
                  (M₀ ^ (k - i) * stepL1Seminorm S_quot (d + (k - i)) a) :=
                mul_le_mul hmul h2 (by positivity) (by positivity)
            _ = (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i) *
                  stepL1Seminorm S_quot (d + (k - i)) a := by ring
  refine ⟨fun a ↦ ?_, fun d N k a ω u ↦ ?_⟩
  · let φ := compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a)
    have hcont : Continuous (fun x : G ↦ ηC (Real.log (normVal mod x)) *
        φ (x : G ⧸ gammaSubgroup γ)) :=
      (ηC.smooth.continuous.comp (Real.continuousOn_log.comp_continuous (continuous_normVal mod)
        (normVal_ne_zero mod))).mul (φ.continuous.comp QuotientGroup.continuous_mk)
    refine ⟨hcont, fun ω hω u ↦ ?_, fun ω _ ↦ ?_, fun d N k ↦
      ⟨∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i) *
          stepL1Seminorm S_quot (d + (k - i)) a, fun ω hω u ↦ ?_⟩⟩
    · rw [hmode_eq a ω u]
      have h0 : sliceMode a ω u = 0 := by
        dsimp only [sliceMode, sliceTerm]
        have hall : ∀ ψ : fgSubgroup S_quot,
            (if quotientProjNormOne mod γ ψ.1 = ω then
              a ψ.1 * Complex.exp ((Complex.I * quotientX0Char τ γ ψ.1) * u) else 0) = 0 :=
          fun ψ ↦ by
            have hne : quotientProjNormOne mod γ ψ.1 ≠ ω := fun h ↦
              hω (h ▸ (hproj_mem_wl ψ.1 ψ.2).1)
            simp [hne]
        simp [hall]
      rw [h0, mul_zero]
    · rw [show fiberFourierMode mod τ (fun x : G ↦ ηC (Real.log (normVal mod x)) *
          φ (x : G ⧸ gammaSubgroup γ)) ω = fun t ↦ ηC t * sliceMode a ω t from
        funext (hmode_eq a ω)]
      exact ηC.smooth.mul (hslice_cd a ω)
    · rw [show fiberFourierMode mod τ (fun x : G ↦ ηC (Real.log (normVal mod x)) *
          φ (x : G ⧸ gammaSubgroup γ)) ω = fun t ↦ ηC t * sliceMode a ω t from
        funext (hmode_eq a ω)]
      exact hmain_bound d N k a ⟨ω, hω⟩ u
  · rw [show fiberFourierMode mod τ (fun x : G ↦ ηC (Real.log (normVal mod x)) *
        (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
          (x : G ⧸ gammaSubgroup γ)) ω.1 = fun t ↦ ηC t * sliceMode a ω.1 t from
      funext (hmode_eq a ω.1)]
    exact hmain_bound d N k a ω u

/-- Continuous linear right inverse `periodizeSectionCLM : CompactSchwartz (G ⧸ gammaSubgroup γ)
→L[ℂ] ExpSchwartzModulated mod τ hτ` to `periodizeCLM`, constructed from a smooth compactly
supported `(log |γ|)`-periodic partition of unity on `ℝ`. -/
def periodizeSectionCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    CompactSchwartz (G ⧸ gammaSubgroup γ) →L[ℂ] ExpSchwartzModulated mod τ hτ := by
  classical
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let hη := exists_smooth_compactSupport_periodSum_eq_one (Real.log_pos hγ)
  let η : ℝ → ℝ := hη.choose
  let ηC : ExpSchwartzReal := ExpSchwartzReal.ofCompactSupport
    (Complex.ofRealCLM.contDiff.comp hη.choose_spec.1)
    (hη.choose_spec.2.1.comp_left Complex.ofReal_zero)
  let secLM : DiscreteSchwartz (PontryaginDual (G ⧸ gammaSubgroup γ)) →ₗ[ℂ]
      ExpSchwartzModulated mod τ hτ :=
    { toFun := fun b ↦
        ⟨fun x : G ↦ ηC (Real.log (normVal mod x)) *
            (compactFourierCLE.symm b) (x : G ⧸ gammaSubgroup γ), by
          obtain ⟨S_quot, hS_quot⟩ := b.isSchwartz
          let a : DiscreteSchwartzStep S_quot := ⟨b.toFun, hS_quot⟩
          have hEq : DiscreteSchwartz.ofStep S_quot a = b :=
            DiscreteSchwartz.ext_of_forall fun _ ↦ rfl
          refine ⟨S_quot.image (quotientProjNormOne mod γ), ?_⟩
          have hstep := (periodizeSection_step_data mod τ hτ hγ ηC S_quot).1 a
          rwa [hEq] at hstep⟩
      map_add' := fun b₁ b₂ ↦ ExpSchwartzModulated.ext_of_forall fun x ↦ by
        change ηC (Real.log (normVal mod x)) *
            (compactFourierCLE.symm (b₁ + b₂)) (x : G ⧸ gammaSubgroup γ) =
          ηC (Real.log (normVal mod x)) *
              (compactFourierCLE.symm b₁) (x : G ⧸ gammaSubgroup γ) +
            ηC (Real.log (normVal mod x)) *
              (compactFourierCLE.symm b₂) (x : G ⧸ gammaSubgroup γ)
        rw [map_add, CompactSchwartz.coe_add, mul_add]
      map_smul' := fun c b ↦ ExpSchwartzModulated.ext_of_forall fun x ↦ by
        dsimp only [RingHom.id_apply]
        change ηC (Real.log (normVal mod x)) *
            (compactFourierCLE.symm (c • b)) (x : G ⧸ gammaSubgroup γ) =
          c * (ηC (Real.log (normVal mod x)) *
            (compactFourierCLE.symm b) (x : G ⧸ gammaSubgroup γ))
        rw [map_smul, CompactSchwartz.coe_smul, smul_eq_mul]; ring }
  have hsec_cont : Continuous secLM :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S_quot : Finset (PontryaginDual (G ⧸ gammaSubgroup γ)) ↦
        (DiscreteSchwartz.ofStep S_quot).restrictScalars ℝ) secLM).mpr fun S_quot ↦ by
      let S := S_quot.image (quotientProjNormOne mod γ)
      let M₀ : ℝ := max 1 (∑ s : S_quot, |quotientX0Char τ γ s.1|)
      have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
      let stepMap : DiscreteSchwartzStep S_quot →ₗ[ℂ] ExpSchwartzModulatedStep mod τ hτ S :=
        { toFun := fun a ↦
            ⟨fun x : G ↦ ηC (Real.log (normVal mod x)) *
                (compactFourierCLE.symm (DiscreteSchwartz.ofStep S_quot a))
                  (x : G ⧸ gammaSubgroup γ),
              (periodizeSection_step_data mod τ hτ hγ ηC S_quot).1 a⟩
          map_add' := fun a₁ a₂ ↦ ExpSchwartzModulatedStep.ext_of_forall fun x ↦ by
            have h1 := secLM.map_add (DiscreteSchwartz.ofStep S_quot a₁)
              (DiscreteSchwartz.ofStep S_quot a₂)
            exact congrArg (fun φ : ExpSchwartzModulated mod τ hτ ↦ φ x) h1
          map_smul' := fun c a ↦ ExpSchwartzModulatedStep.ext_of_forall fun x ↦ by
            have h1 := secLM.map_smul c (DiscreteSchwartz.ofStep S_quot a)
            exact congrArg (fun φ : ExpSchwartzModulated mod τ hτ ↦ φ x) h1 }
      have hstep_cont : Continuous stepMap :=
        (DiscreteSchwartzStep.withSeminorms_stepL1Seminorm S_quot).continuous_of_isBounded
          (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ)
            (hτ := hτ) (S := S)) stepMap fun ⟨d, N, k⟩ ↦ by
          let idx : Finset ℕ := (Finset.range (k + 1)).image (fun i ↦ d + (k - i))
          let C : ℝ := ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * expSeminorm N i ηC * M₀ ^ (k - i)
          refine ⟨idx, ⟨C, Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
              (pow_nonneg hM₀_nn _)⟩, fun a ↦ ?_⟩
          simp only [Seminorm.comp_apply]
          change expModStepSeminorm mod τ hτ S d N k (stepMap a) ≤
            C * idx.sup (stepL1Seminorm S_quot) a
          rw [expModStepSeminorm_apply]
          refine ciSup_le fun ⟨ω, u⟩ ↦ ?_
          have hbd := (periodizeSection_step_data mod τ hτ hγ ηC S_quot).2 d N k a ω u
          refine hbd.trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Seminorm.le_finset_sup_apply (Finset.mem_image_of_mem _ hi))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (pow_nonneg hM₀_nn _))
      exact ((ExpSchwartzModulated.ofStepCLM S).continuous.comp hstep_cont).congr fun a ↦ rfl
  let secCLM : DiscreteSchwartz (PontryaginDual (G ⧸ gammaSubgroup γ)) →L[ℂ]
      ExpSchwartzModulated mod τ hτ := { __ := secLM, cont := hsec_cont }
  exact secCLM.comp compactFourierCLE.toContinuousLinearMap

/-- Evaluation of `periodizeSectionCLM` recovers multiplication by the periodic partition of
unity. -/
theorem periodizeSectionCLM_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ))
    (x : G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    periodizeSectionCLM mod τ hτ hγ φ x =
      (((exists_smooth_compactSupport_periodSum_eq_one (Real.log_pos hγ)).choose
        (Real.log (normVal mod x)) : ℝ) : ℂ) * φ (x : G ⧸ gammaSubgroup γ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  dsimp only
  change (((exists_smooth_compactSupport_periodSum_eq_one (Real.log_pos hγ)).choose
      (Real.log (normVal mod x)) : ℝ) : ℂ) *
      (compactFourierCLE.symm (compactFourierCLE φ)) (x : G ⧸ gammaSubgroup γ) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- **Right-inverse property**: `periodizeCLM ... (periodizeSectionCLM ... φ) = φ`. -/
@[simp]
theorem periodizeCLM_periodizeSectionCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    periodizeCLM mod τ hτ hγ (periodizeSectionCLM mod τ hτ hγ φ) = φ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  refine CompactSchwartz.ext_of_forall fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [periodizeCLM_apply_mk, periodizeFun_def]
  have hmk : ∀ k : ℤ, ((γ ^ k * x : G) : G ⧸ gammaSubgroup γ) = (x : G ⧸ gammaSubgroup γ) :=
    fun k ↦ by
      rw [QuotientGroup.eq]
      have hinv : (γ ^ k * x)⁻¹ * x = γ ^ (-k) := by
        rw [mul_inv_rev, mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one, zpow_neg]
      rw [hinv, mem_gammaSubgroup_iff]
      exact ⟨-k, rfl⟩
  have hlog : ∀ k : ℤ, Real.log (normVal mod (γ ^ k * x)) =
      Real.log (normVal mod x) + (k : ℝ) * Real.log (normVal mod γ) := fun k ↦ by
    rw [normVal_mul, normVal_zpow,
      Real.log_mul (zpow_ne_zero _ (normVal_ne_zero mod γ)) (normVal_ne_zero mod x),
      Real.log_zpow, add_comm]
  have hsum_eta :=
    (exists_smooth_compactSupport_periodSum_eq_one (Real.log_pos hγ)).choose_spec.2.2.2.1
      (Real.log (normVal mod x))
  have hpt : (fun k : ℤ ↦ periodizeSectionCLM mod τ hτ hγ φ (γ ^ k * x)) =
      fun k : ℤ ↦ (((exists_smooth_compactSupport_periodSum_eq_one (Real.log_pos hγ)).choose
        (Real.log (normVal mod x) + k * Real.log (normVal mod γ)) : ℝ) : ℂ) *
        φ (x : G ⧸ gammaSubgroup γ) := funext fun k ↦ by
    rw [periodizeSectionCLM_apply, hmk k, hlog k]
  rw [hpt, tsum_mul_right, ← Complex.ofReal_tsum, hsum_eta, Complex.ofReal_one, one_mul]

/-- **Surjectivity of $\Phi_\gamma$**: `periodizeCLM` is surjective onto
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem periodizeCLM_surjective (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    Function.Surjective (periodizeCLM mod τ hτ hγ) :=
  fun φ ↦ ⟨periodizeSectionCLM mod τ hτ hγ φ, periodizeCLM_periodizeSectionCLM mod τ hτ hγ φ⟩

/-- **Quotient map property of $\Phi_\gamma$**: `periodizeCLM` is a topological quotient map onto
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem isQuotientMap_periodizeCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    Topology.IsQuotientMap (periodizeCLM mod τ hτ hγ) :=
  Topology.IsQuotientMap.of_inverse
    (periodizeSectionCLM mod τ hτ hγ).continuous
    (periodizeCLM mod τ hτ hγ).continuous
    (periodizeCLM_periodizeSectionCLM mod τ hτ hγ)

/-- **Open quotient map property of $\Phi_\gamma$**: `periodizeCLM` is an open quotient map onto
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem isOpenQuotientMap_periodizeCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    IsOpenQuotientMap (periodizeCLM mod τ hτ hγ) :=
  AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (isQuotientMap_periodizeCLM mod τ hτ hγ)

/-- **Open mapping property of $\Phi_\gamma$**: `periodizeCLM` is an open map. -/
theorem isOpenMap_periodizeCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    IsOpenMap (periodizeCLM mod τ hτ hγ) :=
  (isOpenQuotientMap_periodizeCLM mod τ hτ hγ).isOpenMap

/-- **Quotient isomorphism for $\Phi_\gamma$**: canonical topological linear isomorphism
`(ExpSchwartzModulated mod τ hτ ⧸ ker Φ_γ) ≃L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def periodizeQuotientCLE (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    (ExpSchwartzModulated mod τ hτ ⧸
      LinearMap.ker (periodizeCLM mod τ hτ hγ).toLinearMap) ≃L[ℂ]
      CompactSchwartz (G ⧸ gammaSubgroup γ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let Φ := periodizeCLM mod τ hτ hγ
  let σ := periodizeSectionCLM mod τ hτ hγ
  let N := LinearMap.ker Φ.toLinearMap
  let toLM := N.liftQ Φ.toLinearMap le_rfl
  let invLM : CompactSchwartz (G ⧸ gammaSubgroup γ) →ₗ[ℂ]
      ExpSchwartzModulated mod τ hτ ⧸ N :=
    N.mkQ.comp σ.toLinearMap
  have hleft : invLM.comp toLM = LinearMap.id := by
    ext ψ
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invLM, toLM, Submodule.liftQ_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    change Φ (σ (Φ ψ) - ψ) = 0
    rw [map_sub, periodizeCLM_periodizeSectionCLM, sub_self]
  have hright : toLM.comp invLM = LinearMap.id := by
    apply LinearMap.ext; intro φ
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invLM, toLM, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
    exact periodizeCLM_periodizeSectionCLM mod τ hτ hγ φ
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM hright hleft
      continuous_toFun := N.isQuotientMap_mkQ.continuous_iff.mpr Φ.continuous
      continuous_invFun := N.continuous_mkQ.comp σ.continuous }

/-- Forward evaluation of `periodizeQuotientCLE` on `mkQ` cosets recovers `periodizeCLM`. -/
theorem periodizeQuotientCLE_mkQ (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (ψ : ExpSchwartzModulated mod τ hτ) :
    periodizeQuotientCLE mod τ hτ hγ
        ((LinearMap.ker (periodizeCLM mod τ hτ hγ).toLinearMap).mkQ ψ) =
      periodizeCLM mod τ hτ hγ ψ :=
  rfl

/-- Forward evaluation of `periodizeQuotientCLE` on quotient cosets recovers `periodizeCLM`. -/
@[simp]
theorem periodizeQuotientCLE_mk (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (ψ : ExpSchwartzModulated mod τ hτ) :
    periodizeQuotientCLE mod τ hτ hγ
        (Submodule.Quotient.mk ψ :
          ExpSchwartzModulated mod τ hτ ⧸
            LinearMap.ker (periodizeCLM mod τ hτ hγ).toLinearMap) =
      periodizeCLM mod τ hτ hγ ψ :=
  rfl

/-- Inverse evaluation of `periodizeQuotientCLE` recovers the coset of `periodizeSectionCLM`. -/
@[simp]
theorem periodizeQuotientCLE_symm_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ)
    (φ : let _ := t2Space_gammaQuotient mod hγ; let _ := compactSpace_gammaQuotient mod hγ
         let _ := borelSpace_gammaQuotient mod hγ; CompactSchwartz (G ⧸ gammaSubgroup γ)) :
    (periodizeQuotientCLE mod τ hτ hγ).symm φ =
      Submodule.Quotient.mk (periodizeSectionCLM mod τ hτ hγ φ) :=
  rfl

/-- **Surjectivity of $\Phi_{\gamma,\chi}$ onto the `(restrictNormOne mod χ)⁻¹`-isotypic subspace**:
every `φ ∈ isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹` is in the range of
`periodizeCharCLM mod τ hτ μ₁ hγ χ`. -/
theorem periodizeCharCLM_surjective_isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    ∀ φ ∈ isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹,
      ∃ ψ : ExpSchwartzModulated mod τ hτ,
        periodizeCharCLM mod τ hτ μ₁ hγ χ ψ = φ := fun φ hφ ↦ by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  have hμ_pos : (0 : ℝ) < μ₁.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ₁ Set.univ)
  refine ⟨(((μ₁.real Set.univ : ℝ)⁻¹ : ℝ) : ℂ) • periodizeSectionCLM mod τ hτ hγ φ, ?_⟩
  rw [periodizeCharCLM_eq_smul_isotypicProjCLM, map_smul, map_smul, smul_smul,
    periodizeCLM_periodizeSectionCLM, isotypicProjCLM_eq_self_of_mem mod hγ _ hφ,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hμ_pos.ne', Complex.ofReal_one, one_smul]

/-- Restriction of `periodizeCharCLM mod τ hτ μ₁ hγ χ` to its target isotypic subspace
`isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹`. -/
def periodizeCharIsotypicCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    ExpSchwartzModulated mod τ hτ →L[ℂ]
      isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹ :=
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  (periodizeCharCLM mod τ hτ μ₁ hγ χ).codRestrict
    (isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹)
    (periodizeCharCLM_mem_isotypicSubspace mod τ hτ μ₁ hγ χ)

@[simp]
theorem coe_periodizeCharIsotypicCLM_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) :
    (periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ φ :
        let _ := t2Space_gammaQuotient mod hγ
        let _ := compactSpace_gammaQuotient mod hγ
        let _ := borelSpace_gammaQuotient mod hγ
        CompactSchwartz (G ⧸ gammaSubgroup γ)) =
      periodizeCharCLM mod τ hτ μ₁ hγ χ φ :=
  rfl

/-- **Quotient map property of $\Phi_{\gamma,\chi}$ onto its isotypic image**:
`periodizeCharIsotypicCLM` is a topological quotient map onto
`isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹`. -/
theorem isQuotientMap_periodizeCharIsotypicCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    Topology.IsQuotientMap (periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  have hμ_pos : (0 : ℝ) < μ₁.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ₁ Set.univ)
  let sec : isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹ →L[ℂ]
      ExpSchwartzModulated mod τ hτ :=
    (((μ₁.real Set.univ : ℝ)⁻¹ : ℝ) : ℂ) •
      (periodizeSectionCLM mod τ hτ hγ).comp
        (isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹).subtypeL
  refine Topology.IsQuotientMap.of_inverse sec.continuous
    (periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ).continuous fun φ ↦ Subtype.ext ?_
  change periodizeCharCLM mod τ hτ μ₁ hγ χ (sec φ) = φ.1
  dsimp only [sec]
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, periodizeCharCLM_eq_smul_isotypicProjCLM,
    map_smul, map_smul, smul_smul, periodizeCLM_periodizeSectionCLM,
    isotypicProjCLM_eq_self_of_mem mod hγ _ φ.2, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hμ_pos.ne', Complex.ofReal_one, one_smul]

/-- **Open quotient map property of $\Phi_{\gamma,\chi}$**: `periodizeCharIsotypicCLM` is an open
quotient map onto `isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹`. -/
theorem isOpenQuotientMap_periodizeCharIsotypicCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsOpenQuotientMap (periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ) :=
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  AddMonoidHom.isOpenQuotientMap_of_isQuotientMap
    (isQuotientMap_periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ)

/-- **Open mapping property of $\Phi_{\gamma,\chi}$**: `periodizeCharIsotypicCLM` is an open
map onto `isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹`. -/
theorem isOpenMap_periodizeCharIsotypicCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsOpenMap (periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ) :=
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  (isOpenQuotientMap_periodizeCharIsotypicCLM mod τ hτ μ₁ hγ χ).isOpenMap

end PeriodizeSectionAndQuotient

/-! ### Special Case $G = \mathbb{R}_{>0}$ and Weighted Quotient Seminorms -/

section PosRealQuotientSeminorms

/-- **Special case $G = \mathbb{R}_{>0}$**: `posRealQuotSchwartzCLE` intertwines `periodizeCLM`
on $S_E(\mathbb{R}_{>0})$ with `periodizeReal` on $S_E(\mathbb{R})$ via
`expSchwartzPosRealEquiv`. -/
theorem posRealQuotSchwartzCLE_periodizeCLM {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (φ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
    posRealQuotSchwartzCLE hγ
        (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
          posRealRightInverse hγ φ) =
      periodizeReal (Real.log ((γ : ℝ≥0) : ℝ)) (expSchwartzPosRealEquiv φ) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  refine SmoothPeriodic.ext_of_forall (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ ?_)
  have hγ' : 1 < normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ := hγ
  rw [posRealQuotSchwartzCLE_apply_coe,
    periodizeCLM_apply_mk (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse hγ' φ (posRealExpEquiv (Multiplicative.ofAdd u)),
    periodizeFun_def, periodizeReal_apply_coe]
  refine tsum_congr fun k ↦ ?_
  change φ (γ ^ k * posRealExpEquiv (Multiplicative.ofAdd u)) =
    φ (posRealExpEquiv (Multiplicative.ofAdd (u + k * Real.log ((γ : ℝ≥0) : ℝ))))
  congr 1
  apply Units.ext; apply NNReal.coe_injective
  have hγ_pos : 0 < ((γ : ℝ≥0) : ℝ) := zero_lt_one.trans hγ
  rw [Units.val_mul, NNReal.coe_mul, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
    coe_posRealExpEquiv_apply, coe_posRealExpEquiv_apply, toAdd_ofAdd, toAdd_ofAdd,
    Real.exp_add, mul_comm (k : ℝ), Real.exp_mul, Real.exp_log hγ_pos, Real.rpow_intCast,
    mul_comm]

/-- Pullback of `expSeminorm N k` to `ExpSchwartzModulated (id ℝ≥0ˣ) (id ℝ≥0ˣ)`. -/
def posRealExpSeminorm (N k : ℕ) :
    Seminorm ℂ (ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :=
  (expSeminorm N k).comp expSchwartzPosRealEquiv.toLinearMap

/-- Evaluation formula for `posRealExpSeminorm`. -/
@[simp]
theorem posRealExpSeminorm_apply (N k : ℕ)
    (φ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    posRealExpSeminorm N k φ = expSeminorm N k (expSchwartzPosRealEquiv φ) :=
  rfl

/-- Canonical topological linear isomorphism between the quotient of $S_E(\mathbb{R}_{>0})$ by
$\ker \Phi_\gamma$ and $S(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$. -/
def posRealQuotientCLE {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    (ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse ⧸
      LinearMap.ker (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ).toLinearMap) ≃L[ℂ]
      CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ) :=
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  periodizeQuotientCLE (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
    posRealRightInverse hγ

/-- Forward evaluation of `posRealQuotientCLE` on `mkQ` cosets recovers `periodizeCLM`. -/
theorem posRealQuotientCLE_mkQ {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientCLE hγ ((LinearMap.ker (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ)
        (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse hγ).toLinearMap).mkQ ψ) =
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ :=
  rfl

/-- Forward evaluation of `posRealQuotientCLE` on quotient cosets recovers `periodizeCLM`. -/
@[simp]
theorem posRealQuotientCLE_mk {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientCLE hγ
        (Submodule.Quotient.mk ψ :
          ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
            posRealRightInverse ⧸
          LinearMap.ker (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ)
            (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse hγ).toLinearMap) =
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ :=
  rfl

/-- Inverse evaluation of `posRealQuotientCLE` recovers the coset of `periodizeSectionCLM`. -/
theorem posRealQuotientCLE_symm_apply {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    (posRealQuotientCLE hγ).symm φ =
      (LinearMap.ker (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ).toLinearMap).mkQ
        (periodizeSectionCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
          posRealRightInverse hγ φ) :=
  rfl

/-- **Weighted Bourbaki quotient seminorm** on `CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)` induced
by `posRealExpSeminorm N k` along `periodizeCLM`. -/
def posRealQuotientSeminorm {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (N k : ℕ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    Seminorm ℂ (CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :=
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  ((posRealExpSeminorm N k).quotient
    (LinearMap.ker (periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse hγ).toLinearMap)).comp (posRealQuotientCLE hγ).symm.toLinearMap

/-- Infimum characterization of `posRealQuotientSeminorm` over all `periodizeCLM` preimages. -/
theorem posRealQuotientSeminorm_apply {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (N k : ℕ)
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientSeminorm hγ N k φ =
      sInf { r : ℝ | ∃ ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
          (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse,
        periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
          posRealRightInverse hγ ψ = φ ∧
        expSeminorm N k (expSchwartzPosRealEquiv ψ) = r } := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  have hγ' : 1 < normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ := hγ
  let Φ₀ := periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
    posRealRightInverse hγ'
  let σ₀ := periodizeSectionCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
    posRealRightInverse hγ'
  let ker₀ := LinearMap.ker Φ₀.toLinearMap
  have hsec : Φ₀ (σ₀ φ) = φ :=
    periodizeCLM_periodizeSectionCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse hγ' φ
  change ((posRealExpSeminorm N k).quotient ker₀) (ker₀.mkQ (σ₀ φ)) = _
  rw [Seminorm.quotient_def]
  congr 1; ext r; constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨ψ, ?_, rfl⟩
    have hq : ker₀.mkQ ψ = ker₀.mkQ (σ₀ φ) := mem_singleton_iff.mp hψ
    have h0 : Φ₀ (ψ - σ₀ φ) = 0 := (Submodule.Quotient.eq ker₀).mp hq
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans hsec
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨ψ, ?_, rfl⟩
    change Submodule.Quotient.mk (p := ker₀) ψ = Submodule.Quotient.mk (p := ker₀) (σ₀ φ)
    rw [Submodule.Quotient.eq]
    change Φ₀ (ψ - σ₀ φ) = 0
    rw [map_sub, hψ, hsec, sub_self]

/-- Each weighted quotient seminorm `posRealQuotientSeminorm hγ N k` is continuous on
`CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)`. -/
theorem continuous_posRealQuotientSeminorm {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (N k : ℕ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    Continuous (posRealQuotientSeminorm hγ N k) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  have hexp_cont : Continuous (posRealExpSeminorm N k) :=
    (withSeminorms_expSeminorm.continuous_seminorm (N, k)).comp expSchwartzPosRealEquiv.continuous
  exact (Seminorm.continuous_quotient hexp_cont _).comp (posRealQuotientCLE hγ).symm.continuous

/-- Auxiliary bilateral geometric series summability for `exp (-1)`. -/
private lemma summable_exp_neg_one_pow_natAbs :
    Summable (fun n : ℤ ↦ (Real.exp (-1)) ^ n.natAbs) := by
  have hnat : Summable (fun n : ℕ ↦ (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- Auxiliary local shift decay estimate for derivatives of `f : ExpSchwartzReal` on `|u| ≤ R`. -/
private lemma norm_iteratedDeriv_shift_le {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal) (k : ℕ)
    {R : ℝ} {u : ℝ} (hu : |u| ≤ R) (n : ℤ) :
    ‖iteratedDeriv k f (u + n * L)‖ ≤
      (expSeminorm (⌈L⁻¹⌉₊ + 1) k f * Real.exp (((⌈L⁻¹⌉₊ + 1 : ℕ) : ℝ) * R)) *
        (Real.exp (-1)) ^ n.natAbs := by
  let N : ℕ := ⌈L⁻¹⌉₊ + 1
  have hNL : (1 : ℝ) ≤ (N : ℝ) * L := by
    have hceil : L⁻¹ ≤ (N : ℝ) := by
      have h1 : L⁻¹ ≤ (⌈L⁻¹⌉₊ : ℝ) := Nat.le_ceil L⁻¹
      have h2 : (⌈L⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    calc (1 : ℝ) = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right hceil hL.le
  have htri : (n.natAbs : ℝ) * L - R ≤ |u + n * L| := by
    have h1 : |(n : ℝ) * L| ≤ |u + n * L| + |u| := by
      have h := abs_sub_le (u + (n : ℝ) * L) 0 u
      simpa [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
    have habs : |(n : ℝ) * L| = (n.natAbs : ℝ) * L := by
      rw [abs_mul, abs_of_pos hL, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    linarith
  have hexp_le : Real.exp (-(N : ℝ) * |u + n * L|) ≤
      Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ n.natAbs := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (n.natAbs : ℝ) ≤ (N : ℝ) * ((n.natAbs : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_right hNL (Nat.cast_nonneg (α := ℝ) n.natAbs)
      linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hdiv : ‖iteratedDeriv k f (u + n * L)‖ ≤
      expSeminorm N k f * Real.exp (-(N : ℝ) * |u + n * L|) := by
    have h1 : ‖iteratedDeriv k f (u + n * L)‖ =
        Real.exp (-(N : ℝ) * |u + n * L|) *
          (Real.exp ((N : ℝ) * |u + n * L|) * ‖iteratedDeriv k f (u + n * L)‖) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1, mul_comm (expSeminorm N k f)]
    exact mul_le_mul_of_nonneg_left
      (exp_mul_norm_iteratedDeriv_le_expSeminorm f N k (u + n * L)) (Real.exp_nonneg _)
  calc ‖iteratedDeriv k f (u + n * L)‖
      ≤ expSeminorm N k f * Real.exp (-(N : ℝ) * |u + n * L|) := hdiv
    _ ≤ expSeminorm N k f * (Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ n.natAbs) :=
        mul_le_mul_of_nonneg_left hexp_le (apply_nonneg _ _)
    _ = (expSeminorm N k f * Real.exp ((N : ℝ) * R)) * (Real.exp (-1)) ^ n.natAbs := by ring

/-- Auxiliary local termwise differentiation for `x ↦ ∑' n : ℤ, f (x + n * L)`. -/
private lemma hasDerivAt_tsum_iteratedDeriv_shift {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal)
    (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L))
      (∑' n : ℤ, iteratedDeriv (k + 1) f (u + n * L)) u := by
  let R : ℝ := |u| + 1
  have hu_mem : u ∈ Set.Ioo (u - 1) (u + 1) := ⟨by linarith, by linarith⟩
  have hbound : ∀ (n : ℤ) (y : ℝ), y ∈ Set.Ioo (u - 1) (u + 1) →
      ‖iteratedDeriv (k + 1) f (y + n * L)‖ ≤
        (expSeminorm (⌈L⁻¹⌉₊ + 1) (k + 1) f * Real.exp (((⌈L⁻¹⌉₊ + 1 : ℕ) : ℝ) * R)) *
          (Real.exp (-1)) ^ n.natAbs := fun n y hy ↦ by
    have hyR : |y| ≤ R := by
      have : |y - u| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc |y| = |(y - u) + u| := by ring_nf
        _ ≤ |y - u| + |u| := abs_add_le _ _
        _ ≤ R := by linarith
    exact norm_iteratedDeriv_shift_le hL f (k + 1) hyR n
  have hsum0 : Summable (fun n : ℤ ↦ iteratedDeriv k f (u + n * L)) :=
    .of_norm_bounded (summable_exp_neg_one_pow_natAbs.mul_left _)
      (fun n ↦ norm_iteratedDeriv_shift_le hL f k (le_rfl : |u| ≤ |u|) n)
  refine hasDerivAt_tsum_of_isPreconnected (y₀ := u)
    (summable_exp_neg_one_pow_natAbs.mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) hbound hu_mem hsum0 hu_mem
  have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (y + n * L)) (y + n * L) := by
    rw [iteratedDeriv_succ]
    exact ((f.smooth.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (y + n * L)).hasDerivAt
  have hcomp := hd.scomp y ((hasDerivAt_id' y).add_const (n * L : ℝ))
  simpa [Function.comp_def] using hcomp

/-- Termwise iterated derivative of `x ↦ ∑' n : ℤ, f (x + n * L)` for `f : ExpSchwartzReal`. -/
private lemma iteratedDeriv_tsum_shift {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L)) t =
      ∑' n : ℤ, iteratedDeriv k f (t + n * L) := by
  have hderiv : ∀ j : ℕ, deriv (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv j f (x + n * L)) =
      fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv (j + 1) f (x + n * L) :=
    fun j ↦ funext fun u ↦ (hasDerivAt_tsum_iteratedDeriv_shift hL f j u).deriv
  have hfn : ∀ j : ℕ, iteratedDeriv j (fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L)) =
      fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv j f (x + n * L) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ, ih, hderiv j]
  exact congrFun (hfn k) t

/-- **Quotient-seminorm domination of Euler derivatives**: for every `N ≥ 1`, `k : ℕ`, and
`φ : CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)`, `derivSeminorm (log γ) k` of
`posRealQuotSchwartzCLE hγ φ` is bounded by a constant multiple of
`posRealQuotientSeminorm hγ N k φ`. -/
theorem derivSeminorm_posRealQuotSchwartzCLE_le_const_mul_posRealQuotientSeminorm
    {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
    derivSeminorm (Real.log ((γ : ℝ≥0) : ℝ)) k (posRealQuotSchwartzCLE hγ φ) ≤
      (Real.exp (Real.log ((γ : ℝ≥0) : ℝ)) *
        ∑' n : ℤ, (Real.exp (-Real.log ((γ : ℝ≥0) : ℝ))) ^ n.natAbs) *
        posRealQuotientSeminorm hγ N k φ := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  dsimp only
  have hγ' : 1 < normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ := hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hL : 0 < L := Real.log_pos hγ
  let r : ℝ := Real.exp (-L)
  have hr_sum : Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
    have hnat : Summable (fun n : ℕ ↦ r ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩
  let C : ℝ := Real.exp L * ∑' n : ℤ, r ^ n.natAbs
  have hsum_ge_one : (1 : ℝ) ≤ ∑' n : ℤ, r ^ n.natAbs := by
    simpa using hr_sum.le_tsum 0 fun _ _ ↦ by positivity
  have hC_pos : 0 < C := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hsum_ge_one)
  rw [posRealQuotientSeminorm_apply]
  have hne : { r₀ : ℝ | ∃ ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse,
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ = φ ∧
      expSeminorm N k (expSchwartzPosRealEquiv ψ) = r₀ }.Nonempty := by
    obtain ⟨ψ, hψ⟩ := periodizeCLM_surjective (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse hγ' φ
    exact ⟨_, ψ, hψ, rfl⟩
  have hle_all : ∀ ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse,
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ = φ →
      derivSeminorm L k (posRealQuotSchwartzCLE hγ φ) ≤
        C * expSeminorm N k (expSchwartzPosRealEquiv ψ) := fun ψ hψ ↦ by
    let f : ExpSchwartzReal := expSchwartzPosRealEquiv ψ
    have hper_eq : posRealQuotSchwartzCLE hγ φ = periodizeReal L f := by
      rw [← hψ]; exact posRealQuotSchwartzCLE_periodizeCLM hγ ψ
    rw [hper_eq, derivSeminorm_apply]
    refine ciSup_le fun u ↦ ?_
    obtain ⟨t, ht, htu⟩ := ((periodizeReal L f).periodic_lift.iteratedDeriv k).exists_mem_Ico₀ hL u
    rw [htu]
    have hlift : (fun x : ℝ ↦ (periodizeReal L f) (x : AddCircle L)) =
        fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L) :=
      funext fun x ↦ periodizeReal_apply_coe f x
    have hterm_le : ∀ n : ℤ,
        ‖iteratedDeriv k f (t + n * L)‖ ≤ (expSeminorm N k f * Real.exp L) * r ^ n.natAbs := by
      intro n
      have htri : (n.natAbs : ℝ) * L - L ≤ |t + n * L| := by
        have h1 : |(n : ℝ) * L| ≤ |t + n * L| + |t| := by
          have h := abs_sub_le (t + (n : ℝ) * L) 0 t
          simpa [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
        have habs : |(n : ℝ) * L| = (n.natAbs : ℝ) * L := by
          rw [abs_mul, abs_of_pos hL, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have ht_abs : |t| ≤ L := by rw [abs_of_nonneg ht.1]; exact ht.2.le
        linarith
      have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hexp_le : Real.exp (-(N : ℝ) * |t + n * L|) ≤ Real.exp L * r ^ n.natAbs := by
        rw [show r = Real.exp (-L) from rfl, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [Int.cast_zero, zero_mul, add_zero, Int.natAbs_zero, Nat.cast_zero]
          linarith [ht.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg t)]
        · have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
          have hpos_tri : 0 ≤ (n.natAbs : ℝ) * L - L := by nlinarith
          have h1 : (n.natAbs : ℝ) * L - L ≤ (N : ℝ) * |t + n * L| := by
            calc (n.natAbs : ℝ) * L - L ≤ |t + n * L| := htri
              _ = 1 * |t + n * L| := (one_mul _).symm
              _ ≤ (N : ℝ) * |t + n * L| := mul_le_mul_of_nonneg_right hN_ge (abs_nonneg _)
          linarith
      have hdiv : ‖iteratedDeriv k f (t + n * L)‖ ≤
          expSeminorm N k f * Real.exp (-(N : ℝ) * |t + n * L|) := by
        have h1 : ‖iteratedDeriv k f (t + n * L)‖ =
            Real.exp (-(N : ℝ) * |t + n * L|) *
              (Real.exp ((N : ℝ) * |t + n * L|) * ‖iteratedDeriv k f (t + n * L)‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
        rw [h1, mul_comm (expSeminorm N k f)]
        exact mul_le_mul_of_nonneg_left
          (exp_mul_norm_iteratedDeriv_le_expSeminorm f N k (t + n * L)) (Real.exp_nonneg _)
      calc ‖iteratedDeriv k f (t + n * L)‖
          ≤ expSeminorm N k f * Real.exp (-(N : ℝ) * |t + n * L|) := hdiv
        _ ≤ expSeminorm N k f * (Real.exp L * r ^ n.natAbs) :=
            mul_le_mul_of_nonneg_left hexp_le (apply_nonneg _ _)
        _ = (expSeminorm N k f * Real.exp L) * r ^ n.natAbs := by ring
    have hsn : Summable (fun n : ℤ ↦ ‖iteratedDeriv k f (t + n * L)‖) :=
      (hr_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [hlift, iteratedDeriv_tsum_shift hL f k t]
    calc ‖∑' n : ℤ, iteratedDeriv k f (t + n * L)‖
        ≤ ∑' n : ℤ, ‖iteratedDeriv k f (t + n * L)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℤ, (expSeminorm N k f * Real.exp L) * r ^ n.natAbs :=
          hsn.tsum_le_tsum hterm_le (hr_sum.mul_left _)
      _ = C * expSeminorm N k f := by rw [tsum_mul_left]; dsimp only [C]; ring
  change derivSeminorm L k (posRealQuotSchwartzCLE hγ φ) ≤ C * _
  rw [mul_comm C]
  refine (div_le_iff₀ hC_pos).mp ?_
  refine le_csInf hne ?_
  rintro r₀ ⟨ψ, hψ, rfl⟩
  exact (div_le_iff₀ hC_pos).mpr ((hle_all ψ hψ).trans_eq (mul_comm C _))

/-- **Single-exponent generating quotient seminorms**: for any `N ≥ 1`, the quotient seminorms
`k ↦ posRealQuotientSeminorm hγ N k` generate the topology of
`CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)`. -/
theorem withSeminorms_posRealQuotientSeminorm_of_one_le {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    WithSeminorms (fun k : ℕ ↦ posRealQuotientSeminorm hγ N k) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  let d : SeminormFamily ℂ (CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) ℕ :=
    fun k ↦ (derivSeminorm L k).comp (posRealQuotSchwartzCLE hγ).toLinearMap
  have hd : WithSeminorms d :=
    (posRealQuotSchwartzCLE hγ).toHomeomorph.isInducing.withSeminorms
      (withSeminorms_derivSeminorm L)
  let C : ℝ := Real.exp L * ∑' n : ℤ, (Real.exp (-L)) ^ n.natAbs
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  refine hd.congr ?_ ?_
  · intro k
    obtain ⟨s, D, _, hle⟩ := Seminorm.bound_of_continuous hd
      (posRealQuotientSeminorm hγ N k) (continuous_posRealQuotientSeminorm hγ N k)
    exact ⟨s, D, hle⟩
  · intro k
    refine ⟨{k}, C.toNNReal, fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
      Real.coe_toNNReal C hC0]
    exact derivSeminorm_posRealQuotSchwartzCLE_le_const_mul_posRealQuotientSeminorm hγ hN k φ

/-- **Full family of generating quotient seminorms**: the quotient seminorms
`(N, k) ↦ posRealQuotientSeminorm hγ N k` generate the topology of
`CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)`. -/
theorem withSeminorms_posRealQuotientSeminorm {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    WithSeminorms (fun nk : ℕ × ℕ ↦ posRealQuotientSeminorm hγ nk.1 nk.2) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  have h1 : WithSeminorms (fun k : ℕ ↦ posRealQuotientSeminorm hγ 1 k) :=
    withSeminorms_posRealQuotientSeminorm_of_one_le hγ le_rfl
  refine h1.congr ?_ ?_
  · rintro ⟨N, k⟩
    obtain ⟨s, D, _, hle⟩ := Seminorm.bound_of_continuous h1
      (posRealQuotientSeminorm hγ N k) (continuous_posRealQuotientSeminorm hγ N k)
    exact ⟨s, D, hle⟩
  · intro k
    exact ⟨{(1, k)}, 1, fun φ ↦ by simp⟩

/-- **Frequency-power domination by quotient seminorms**: for `1 < γ`, `1 ≤ N`, `k : ℕ`, and
`m : ℤ`, `(2π |m| / log γ)^k * eulerSupSeminorm 0 (e_m)` is dominated by a constant multiple of
`posRealQuotientSeminorm hγ N k (expSystemElem id hγ 1 m)`. -/
theorem pow_mul_eulerSupSeminorm_zero_le_posRealQuotientSeminorm
    {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (m : ℤ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    (2 * Real.pi * |(m : ℝ)| / Real.log ((γ : ℝ≥0) : ℝ)) ^ k *
        eulerSupSeminorm 0
          (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
            ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) ≤
      (Real.exp (Real.log ((γ : ℝ≥0) : ℝ)) *
        ∑' n : ℤ, (Real.exp (-Real.log ((γ : ℝ≥0) : ℝ))) ^ n.natAbs) *
        posRealQuotientSeminorm hγ N k
          (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  calc (2 * Real.pi * |(m : ℝ)| / Real.log ((γ : ℝ≥0) : ℝ)) ^ k *
        eulerSupSeminorm 0
          (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
            ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ))
      ≤ eulerSupSeminorm k
          (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
            ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) :=
        pow_mul_eulerSupSeminorm_zero_le_expSystemElem hγ k m
    _ = derivSeminorm (Real.log ((γ : ℝ≥0) : ℝ)) k
          (posRealQuotSchwartzCLE hγ (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m)) :=
        (derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm hγ k _).symm
    _ ≤ (Real.exp (Real.log ((γ : ℝ≥0) : ℝ)) *
          ∑' n : ℤ, (Real.exp (-Real.log ((γ : ℝ≥0) : ℝ))) ^ n.natAbs) *
          posRealQuotientSeminorm hγ N k
            (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m) :=
        derivSeminorm_posRealQuotSchwartzCLE_le_const_mul_posRealQuotientSeminorm hγ hN k _

/-- The `0`-th Euler supremum seminorm of each exponential-system element `e_m` on
`ℝ≥0ˣ ⧸ gammaSubgroup γ` equals `1`. -/
theorem eulerSupSeminorm_zero_expSystemElem {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (m : ℤ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    eulerSupSeminorm 0
      (liftPosRealQuotFun (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m :
        ℝ≥0ˣ ⧸ gammaSubgroup γ → ℂ)) = 1 := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
  dsimp only
  have h0 := derivSeminorm_posRealQuotSchwartzCLE_eq_eulerSupSeminorm hγ 0
    (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m)
  rw [← h0, posRealQuotSchwartzCLE_expSystemElem hγ m, derivSeminorm_fourierElem, pow_zero]

/-- Explicit frequency-power lower bound on `posRealQuotientSeminorm hγ N k (e_m)`. -/
theorem pow_le_const_mul_posRealQuotientSeminorm_expSystemElem
    {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (m : ℤ) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    (2 * Real.pi * |(m : ℝ)| / Real.log ((γ : ℝ≥0) : ℝ)) ^ k ≤
      (Real.exp (Real.log ((γ : ℝ≥0) : ℝ)) *
        ∑' n : ℤ, (Real.exp (-Real.log ((γ : ℝ≥0) : ℝ))) ^ n.natAbs) *
        posRealQuotientSeminorm hγ N k
          (expSystemElem (ContinuousMonoidHom.id ℝ≥0ˣ) hγ 1 m) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  dsimp only
  have h := pow_mul_eulerSupSeminorm_zero_le_posRealQuotientSeminorm hγ hN k m
  have h0 := eulerSupSeminorm_zero_expSystemElem hγ m
  dsimp only at h h0
  rwa [h0, mul_one] at h

end PosRealQuotientSeminorms

end LocallyConvex.PeriodicSchauder
