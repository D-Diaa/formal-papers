module

public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Veronese

import PaperLib.NumberTheory.DiophantineApproximation.GlobalDeterminant
import TauCeti.NumberTheory.Height.Rat

/-!
# Brunebarbe--Maculan Determinant Point Counting and Semiample Sparsity

This module formalizes the Brunebarbe--Maculan determinant-method point-counting theorem over
number fields outside a closed exceptional locus directly on canonical homogeneous prime ideals
`I, I_E : Ideal (MvPolynomial (Fin M) K)` and `Projectivization.idealZeroLocus`, together with
(under standard Lean axioms) slope/curve/Veronese/counting/limsup infrastructure, unconditional
zero-dimensional and
exceptional-locus base cases, exponent-sharpness counterexamples on $\mathbb{P}^1_{\mathbb{Q}}$,
and consequences under standard Lean axioms.

## Main declarations

- **Under standard Lean axioms, subvariety degree slope, curves, and Veronese transport
  (`MvPolynomial`)**:
  `HasSubvarietyDegreeOutsideAtLeast`, `hasSubvarietyDegreeOutsideAtLeast_def`,
  `hasSubvarietyDegreeOutsideAtLeast_iff`, `HasSubvarietyDegreeOutsideAtLeast.mono_slope`,
  `hasSubvarietyDegreeOutsideAtLeast_bot`, `hasSubvarietyDegreeOutsideAtLeast_map_mapEquiv`,
  `hasSubvarietyDegreeOutsideAtLeast_of_curve`, `isPrime_veroneseIdeal`,
  `exists_X_notMem_veroneseIdeal`, `hasSubvarietyDegreeOutsideAtLeast_veroneseIdeal`,
  `hasSubvarietyDegreeOutsideAtLeast_projLine_one`,
  `not_hasSubvarietyDegreeOutsideAtLeast_projLine_two`.
- **Under standard Lean axioms, zero-dimensional point uniqueness (`Projectivization`)**:
  `subsingleton_idealZeroLocus_of_dim_zero`, `ncard_idealZeroLocus_le_one_of_dim_zero`.
- **Under standard Lean axioms, dimension factor, logarithmic growth ratio, and counting API
  (`NumberField`)**:
  `bmDimensionFactor`, `bmDimensionFactor_def`, `bmDimensionFactor_zero_left`,
  `bmDimensionFactor_zero_right`, `bmDimensionFactor_one_right`, `bmDimensionFactor_eq_zero_iff`,
  `bmDimensionFactor_nonneg`, `logGrowthRatio`, `logGrowthRatio_def`, `logGrowthRatio_nonneg`,
  `logGrowthRatio_le_of_le_mul_rpow`, `isCoboundedUnder_logGrowthRatio`,
  `isBoundedUnder_logGrowthRatio`, `limsup_logGrowthRatio_le`, `semiamplePointCount`,
  `semiamplePointCount_def`, `finite_semiamplePointSet`, `semiamplePointCount_bot_exceptional`,
  `semiamplePointCount_mono`, `height_comparable_counting`.
- **Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples
  (`NumberField`)**:
  `brunebarbeMaculan_dim_zero`, `brunebarbeMaculan_exceptional_bot`,
  `not_exists_sublinear_counting_projLineRat`.
- **Main theorem (`NumberField`)**:
  `brunebarbeMaculan_pointCounting`.
- **Consequences (`NumberField`)**:
  `point_counting_ge_one_of_brunebarbeMaculan`, `semiample_counting_of_brunebarbeMaculan`,
  `curve_point_counting_of_brunebarbeMaculan`,
  `isBoundedUnder_logGrowthRatio_semiamplePointCount_of_brunebarbeMaculan`,
  `limsup_logGrowthRatio_le_of_brunebarbeMaculan`,
  `hilbert_limsup_logGrowth_le_of_brunebarbeMaculan`.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Part 1: Under standard Lean axioms, subvariety degree slope, curves, and Veronese
transport -/

namespace MvPolynomial

section SubvarietySlope

variable {σ K : Type*} [Field K]

/-- Predicate that every relevant homogeneous prime ideal $P \supseteq I$ in $K[X_i : i \in \sigma]$
not containing the exceptional ideal $I_E$ (geometrically, every integral closed subvariety
$Z \subseteq V(I)$ not contained in $V(I_E)$) has asymptotic Hilbert degree at least
$\rho_0^{\dim Z}$ along every positive ray. -/
def HasSubvarietyDegreeOutsideAtLeast
    (I I_E : Ideal (MvPolynomial σ K)) (ρ₀ : ℝ) : Prop :=
  ∀ P : Ideal (MvPolynomial σ K),
    P.IsHomogeneous (homogeneousSubmodule σ K) → P.IsPrime →
      (∃ i : σ, X i ∉ P) → I ≤ P → ¬ I_E ≤ P →
      HasAsymptoticDegreeAtLeast P ρ₀

/-- Unfolding equation for `MvPolynomial.HasSubvarietyDegreeOutsideAtLeast`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_def
    (I I_E : Ideal (MvPolynomial σ K)) (ρ₀ : ℝ) :
    HasSubvarietyDegreeOutsideAtLeast I I_E ρ₀ =
      (∀ P : Ideal (MvPolynomial σ K),
        P.IsHomogeneous (homogeneousSubmodule σ K) → P.IsPrime →
          (∃ i : σ, X i ∉ P) → I ≤ P → ¬ I_E ≤ P →
          HasAsymptoticDegreeAtLeast P ρ₀) := by rfl

/-- Equivalence characterization of `MvPolynomial.HasSubvarietyDegreeOutsideAtLeast`. -/
@[grind =]
theorem hasSubvarietyDegreeOutsideAtLeast_iff
    (I I_E : Ideal (MvPolynomial σ K)) (ρ₀ : ℝ) :
    HasSubvarietyDegreeOutsideAtLeast I I_E ρ₀ ↔
      ∀ P : Ideal (MvPolynomial σ K),
        P.IsHomogeneous (homogeneousSubmodule σ K) → P.IsPrime →
          (∃ i : σ, X i ∉ P) → I ≤ P → ¬ I_E ≤ P →
          HasAsymptoticDegreeAtLeast P ρ₀ := by rfl

/-- Monotonicity of `HasSubvarietyDegreeOutsideAtLeast` in a nonnegative slope lower bound. -/
theorem HasSubvarietyDegreeOutsideAtLeast.mono_slope
    {I I_E : Ideal (MvPolynomial σ K)} {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂)
    (hI : HasSubvarietyDegreeOutsideAtLeast I I_E ρ₂) :
    HasSubvarietyDegreeOutsideAtLeast I I_E ρ₁ := by
  intro P hHom hPrime hRel hIP hNotE
  rw [hasAsymptoticDegreeAtLeast_iff]
  intro q m L hq hL ht
  exact le_trans (pow_le_pow_left₀ h0 hle m)
    ((hasAsymptoticDegreeAtLeast_iff P ρ₂).mp (hI P hHom hPrime hRel hIP hNotE) q m L hq hL ht)

/-- When the exceptional ideal is `⊥` (so $V(I_E)$ is the whole ambient space),
`HasSubvarietyDegreeOutsideAtLeast` holds vacuously for every `I` and `ρ₀`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_bot
    (I : Ideal (MvPolynomial σ K)) (ρ₀ : ℝ) :
    HasSubvarietyDegreeOutsideAtLeast I ⊥ ρ₀ :=
  fun _ _ _ _ _ hNotBot ↦ False.elim (hNotBot bot_le)

/-- Transport of `HasSubvarietyDegreeOutsideAtLeast` across any field isomorphism `e : K ≃+* L`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_map_mapEquiv {L : Type*} [Field L] (e : K ≃+* L)
    {I I_E : Ideal (MvPolynomial σ K)} {ρ₀ : ℝ}
    (hI : HasSubvarietyDegreeOutsideAtLeast I I_E ρ₀) :
    HasSubvarietyDegreeOutsideAtLeast
      (I.map (MvPolynomial.mapEquiv σ e).toRingHom)
      (I_E.map (MvPolynomial.mapEquiv σ e).toRingHom) ρ₀ := by
  intro P' hP'Hom hP'Prime hP'Rel hIP' hNotE'
  let P := P'.map (MvPolynomial.mapEquiv σ e.symm).toRingHom
  have hPHom : P.IsHomogeneous (homogeneousSubmodule σ K) :=
    isHomogeneous_ideal_map_mapEquiv e.symm hP'Hom
  have hPPrime : P.IsPrime := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv σ e.symm)
  have hPRel : ∃ i : σ, X i ∉ P := by
    rcases hP'Rel with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun hmem ↦ hi₀ ?_⟩
    rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.mapEquiv σ e.symm).toRingHom
      (MvPolynomial.mapEquiv σ e.symm).surjective] at hmem
    rcases hmem with ⟨G, hGP', hEq⟩
    have hGX : G = X i₀ :=
      (MvPolynomial.mapEquiv σ e.symm).injective (by simpa using hEq)
    exact hGX ▸ hGP'
  have hIP : I ≤ P := by
    intro F hFI
    have hback := Ideal.mem_map_of_mem (MvPolynomial.mapEquiv σ e.symm).toRingHom
      (hIP' (Ideal.mem_map_of_mem (MvPolynomial.mapEquiv σ e).toRingHom hFI))
    have hid : (MvPolynomial.mapEquiv σ e.symm).toRingHom
        ((MvPolynomial.mapEquiv σ e).toRingHom F) = F :=
      (MvPolynomial.mapEquiv σ e).symm_apply_apply F
    rwa [hid] at hback
  have hNotE : ¬ I_E ≤ P := by
    intro hEP
    apply hNotE'
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    have hmemP := hEP hF
    rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.mapEquiv σ e.symm).toRingHom
      (MvPolynomial.mapEquiv σ e.symm).surjective] at hmemP
    rcases hmemP with ⟨G, hGP', hEq⟩
    have hGF : (MvPolynomial.mapEquiv σ e).toRingHom F = G := by
      have := congrArg (MvPolynomial.mapEquiv σ e).toRingHom hEq
      have hcomp : (MvPolynomial.mapEquiv σ e).toRingHom
          ((MvPolynomial.mapEquiv σ e.symm).toRingHom G) = G :=
        (MvPolynomial.mapEquiv σ e).apply_symm_apply G
      rw [hcomp] at this
      exact this.symm
    exact Ideal.mem_comap.mpr (hGF ▸ hGP')
  have hP := hI P hPHom hPPrime hPRel hIP hNotE
  exact (hasAsymptoticDegreeAtLeast_map_mapEquiv e.symm P' ρ₀).mp hP

private lemma coe_decompose_eq_homogeneousComponent {σ R : Type*} [CommSemiring R]
    (F : MvPolynomial σ R) (m : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ R) F m : MvPolynomial σ R) =
      homogeneousComponent m F := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  exact MvPolynomial.decomposition.decompose'_apply F m

private lemma one_le_of_hilbert_zero_tendsto {q : ℕ}
    {P : Ideal (MvPolynomial σ K)} {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun t : ℕ ↦
      (hilbertFunction P (q * t) : ℝ) * ((0 : ℕ).factorial : ℝ) / ((q * t : ℕ) : ℝ) ^ 0)
      atTop (𝓝 L)) :
    1 ≤ L := by
  have ht' : Tendsto (fun t : ℕ ↦ (hilbertFunction P (q * t) : ℝ)) atTop (𝓝 L) := by
    simpa using ht
  have hev : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ (hilbertFunction P (q * t) : ℝ) := by
    filter_upwards [ht'.eventually (Ioi_mem_nhds hL)] with t hpos
    have hnat : 1 ≤ hilbertFunction P (q * t) := Nat.cast_pos.mp hpos
    exact_mod_cast hnat
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' hev

private lemma hilbertFunction_add_le_of_prime_lt [Finite σ]
    {I P : Ideal (MvPolynomial σ K)} (hIHom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIPrime : I.IsPrime) (hIP : I ≤ P) {e : ℕ} {f : MvPolynomial σ K}
    (hf_mem : f ∈ homogeneousSubmodule σ K e) (hfP : f ∈ P) (hfI : f ∉ I)
    {t : ℕ} (hte : e ≤ t) :
    hilbertFunction P t + hilbertFunction I (t - e) ≤ hilbertFunction I t := by
  let J : Ideal (MvPolynomial σ K) := I ⊔ Ideal.span {f}
  have hIJ : I ≤ J := le_sup_left
  have hJP : J ≤ P := sup_le hIP (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfP))
  let qIJ : GradedQuotient I t →ₗ[K] GradedQuotient J t :=
    (idealHomogeneousSubmodule I t).liftQ (mkGradedQuotient J t) fun g hg ↦
      (mkGradedQuotient_eq_zero_iff J t g).mpr (hIJ hg)
  have hqIJ_surj : Function.Surjective qIJ := fun y ↦ by
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J t y
    exact ⟨mkGradedQuotient I t g, rfl⟩
  let qJP : GradedQuotient J t →ₗ[K] GradedQuotient P t :=
    (idealHomogeneousSubmodule J t).liftQ (mkGradedQuotient P t) fun g hg ↦
      (mkGradedQuotient_eq_zero_iff P t g).mpr (hJP hg)
  have hqJP_surj : Function.Surjective qJP := fun y ↦ by
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective P t y
    exact ⟨mkGradedQuotient J t g, rfl⟩
  let mulF0 : homogeneousSubmodule σ K (t - e) →ₗ[K] GradedQuotient I t :=
    { toFun := fun g ↦ mkGradedQuotient I t
        ⟨g.1 * f, by
          have hmul := ((mem_homogeneousSubmodule (t - e) g.1).mp g.2).mul
            ((mem_homogeneousSubmodule e f).mp hf_mem)
          rwa [Nat.sub_add_cancel hte] at hmul⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (add_mul a.1 b.1 f)
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (smul_mul_assoc r a.1 f) }
  let mulF : GradedQuotient I (t - e) →ₗ[K] GradedQuotient I t :=
    (idealHomogeneousSubmodule I (t - e)).liftQ mulF0 fun g hg ↦ by
      simp only [LinearMap.mem_ker, mulF0, LinearMap.coe_mk, AddHom.coe_mk,
        mkGradedQuotient_eq_zero_iff]
      exact I.mul_mem_right f hg
  have hmulF_inj : Function.Injective mulF := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I (t - e) x
    change mulF0 g = 0 at hx
    simp only [mulF0, LinearMap.coe_mk, AddHom.coe_mk, mkGradedQuotient_eq_zero_iff] at hx
    exact (mkGradedQuotient_eq_zero_iff I (t - e) g).mpr ((hIPrime.mem_or_mem hx).resolve_right hfI)
  have hrange_le : LinearMap.range mulF ≤ LinearMap.ker qIJ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I (t - e) x
    change mkGradedQuotient J t _ = 0
    rw [mkGradedQuotient_eq_zero_iff]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g.1, mul_comm g.1 f⟩)
  have hker_le : LinearMap.ker qIJ ≤ LinearMap.range mulF := by
    intro x hx
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I t x
    change mkGradedQuotient J t g = 0 at hx
    rw [mkGradedQuotient_eq_zero_iff] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, haI, b, hbF, hab⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hbF
    refine ⟨mkGradedQuotient I (t - e)
      ⟨homogeneousComponent (t - e) q, homogeneousComponent_mem (t - e) q⟩, ?_⟩
    change mkGradedQuotient I t _ = mkGradedQuotient I t g
    rw [← sub_eq_zero, ← map_sub, mkGradedQuotient_eq_zero_iff]
    have hcomp := congrArg (homogeneousComponent t) hab
    rw [map_add, homogeneousComponent_eq_self ((mem_homogeneousSubmodule t g.1).mp g.2),
      hq, mul_comm f q,
      ((mem_homogeneousSubmodule e f).mp hf_mem).homogeneousComponent_mul_right q t] at hcomp
    simp only [hte, ↓reduceIte] at hcomp
    have ha_t : homogeneousComponent t a ∈ I := homogeneousComponent_mem_of_mem hIHom haI t
    have hsub : homogeneousComponent (t - e) q * f - g.1 = -homogeneousComponent t a := by
      rw [← hcomp]; ring
    change homogeneousComponent (t - e) q * f - g.1 ∈ I
    rw [hsub]
    exact I.neg_mem ha_t
  have hker_eq : LinearMap.ker qIJ = LinearMap.range mulF := le_antisymm hker_le hrange_le
  have h1 := LinearMap.finrank_range_add_finrank_ker qIJ
  rw [LinearMap.range_eq_top.mpr hqIJ_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hmulF_inj] at h1
  have h2 : Module.finrank K (GradedQuotient P t) ≤ Module.finrank K (GradedQuotient J t) :=
    LinearMap.finrank_le_finrank_of_surjective hqJP_surj
  rw [hilbertFunction_def, hilbertFunction_def, hilbertFunction_def]
  omega

/-- Every homogeneous prime ideal `I` of asymptotic Hilbert dimension `1` and degree `deg`
unconditionally satisfies `HasSubvarietyDegreeOutsideAtLeast I I_E (deg : ℝ)` for every
exceptional ideal `I_E`: `I` itself has degree `deg`, and every strictly larger homogeneous prime
ideal `P ⊃ I` has `o(t)` Hilbert growth and hence only `m = 0` ray limits `L ≥ 1 = deg^0`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_of_curve [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {deg : ℕ}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIPrime : I.IsPrime) (hIDimDeg : HasHilbertDimDeg I 1 deg)
    (I_E : Ideal (MvPolynomial σ K)) :
    HasSubvarietyDegreeOutsideAtLeast I I_E (deg : ℝ) := by
  classical
  intro P hPHom hPPrime _ hIP _
  by_cases hPI : P ≤ I
  · have hEq : P = I := le_antisymm hPI hIP
    subst hEq
    rw [hIDimDeg.hasAsymptoticDegreeAtLeast_iff, pow_one]
  · obtain ⟨F, hFP, hFI⟩ : ∃ F ∈ P, F ∉ I := IsConcreteLE.not_le_iff_exists.mp hPI
    have hex_hom : ∃ e : ℕ, homogeneousComponent e F ∈ P ∧ homogeneousComponent e F ∉ I := by
      by_contra hall
      push Not at hall
      apply hFI
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule σ K) F]
      refine Ideal.sum_mem I fun e _ ↦ ?_
      have heP : homogeneousComponent e F ∈ P := homogeneousComponent_mem_of_mem hPHom hFP e
      rw [coe_decompose_eq_homogeneousComponent]
      exact hall e heP
    rcases hex_hom with ⟨e, hfP, hfI⟩
    set f := homogeneousComponent e F
    have hf_mem : f ∈ homogeneousSubmodule σ K e := homogeneousComponent_mem e F
    have he_pos : 1 ≤ e := by
      by_contra he0
      have hez : e = 0 := by omega
      rw [hez, homogeneousSubmodule_zero] at hf_mem
      rcases Submodule.mem_one.mp hf_mem with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0; apply hfI; rw [← hr, h0, map_zero]; exact I.zero_mem
      have hunit : IsUnit f := by
        rw [← hr]; exact (IsUnit.mk0 r hr0).map (algebraMap K _)
      exact hPPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hfP hunit)
    have hle_diff : ∀ t : ℕ, e ≤ t →
        hilbertFunction P t + hilbertFunction I (t - e) ≤ hilbertFunction I t :=
      fun _ hte ↦ hilbertFunction_add_le_of_prime_lt hIHom hIPrime hIP hf_mem hfP hfI hte
    rw [hasAsymptoticDegreeAtLeast_iff]
    intro q m L hq hL ht
    have hq_pos : 0 < q := by omega
    by_cases hm : m = 0
    · subst hm
      rw [pow_zero]
      exact one_le_of_hilbert_zero_tendsto hL ht
    · exfalso
      have hm1 : 1 ≤ m := by omega
      have hlim_I1 : Tendsto (fun s : ℕ ↦ (hilbertFunction I s : ℝ) / (s : ℝ))
          atTop (𝓝 (deg : ℝ)) := by
        simpa using hIDimDeg.tendsto
      have hqt_top : Tendsto (fun t : ℕ ↦ q * t) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left q h)
          fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hq_pos⟩
      have hqte_top : Tendsto (fun t : ℕ ↦ q * t - e) atTop atTop :=
        tendsto_atTop_atTop_of_monotone
          (fun _ _ h ↦ Nat.sub_le_sub_right (Nat.mul_le_mul_left q h) e)
          fun b ↦ ⟨b + e, by have := Nat.le_mul_of_pos_left (b + e) hq_pos; omega⟩
      have hratio_1 : Tendsto (fun t : ℕ ↦ ((q * t - e : ℕ) : ℝ) / ((q * t : ℕ) : ℝ))
          atTop (𝓝 1) := by
        have hinv0 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - (e : ℝ) * (((q * t : ℕ) : ℝ))⁻¹)
            atTop (𝓝 (1 - (e : ℝ) * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hqt_top)))
        have hev : (fun t : ℕ ↦ (1 : ℝ) - (e : ℝ) * (((q * t : ℕ) : ℝ))⁻¹) =ᶠ[atTop]
            (fun t : ℕ ↦ ((q * t - e : ℕ) : ℝ) / ((q * t : ℕ) : ℝ)) := by
          filter_upwards [eventually_ge_atTop (e + 1)] with t ht_ge
          have hle : e ≤ q * t := le_trans (by omega) (Nat.le_mul_of_pos_left t hq_pos)
          have hne : ((q * t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hle, sub_div, div_self hne, div_eq_mul_inv]
        simpa using hinv0.congr' hev
      have hdiff_0 : Tendsto (fun t : ℕ ↦
          (hilbertFunction I (q * t) : ℝ) / ((q * t : ℕ) : ℝ) -
            ((hilbertFunction I (q * t - e) : ℝ) / ((q * t - e : ℕ) : ℝ)) *
              (((q * t - e : ℕ) : ℝ) / ((q * t : ℕ) : ℝ)))
          atTop (𝓝 ((deg : ℝ) - (deg : ℝ) * 1)) :=
        (hlim_I1.comp hqt_top).sub ((hlim_I1.comp hqte_top).mul hratio_1)
      rw [mul_one, sub_self] at hdiff_0
      have hP1_0 : Tendsto (fun t : ℕ ↦ (hilbertFunction P (q * t) : ℝ) / ((q * t : ℕ) : ℝ))
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hdiff_0
        filter_upwards [eventually_ge_atTop (e + 1)] with t ht_ge
        have hle_e : e + 1 ≤ q * t := le_trans ht_ge (Nat.le_mul_of_pos_left t hq_pos)
        have hne_nat : q * t - e ≠ 0 := by omega
        have hqte_ne : ((q * t - e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne_nat
        rw [div_mul_div_cancel₀ hqte_ne, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnat := hle_diff (q * t) (by omega)
        have hcast : (hilbertFunction P (q * t) : ℝ) +
            (hilbertFunction I (q * t - e) : ℝ) ≤ (hilbertFunction I (q * t) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hPm_0 : Tendsto (fun t : ℕ ↦
          (hilbertFunction P (q * t) : ℝ) * (m.factorial : ℝ) / ((q * t : ℕ) : ℝ) ^ m)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
          (by simpa using hP1_0.mul_const (m.factorial : ℝ))
        filter_upwards [eventually_ge_atTop 1] with t ht1
        have hqt1 : (1 : ℝ) ≤ ((q * t : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hq_pos ht1
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by simpa using pow_le_pow_right₀ hqt1 hm1)
      have hL0 := tendsto_nhds_unique ht hPm_0
      linarith

/-- Primality preservation under `veroneseIdeal`. -/
theorem isPrime_veroneseIdeal {M q : ℕ} {I : Ideal (MvPolynomial (Fin M) K)}
    (hI : I.IsPrime) : (veroneseIdeal q I).IsPrime := by
  rw [veroneseIdeal_def]
  exact hI.comap (veroneseHom K M q).toRingHom

/-- Relevance preservation under `veroneseIdeal`: if `I` is prime and omits some variable `X i`,
then `veroneseIdeal q I` omits the pure-power Veronese coordinate corresponding to `X i ^ q`. -/
theorem exists_X_notMem_veroneseIdeal {M q : ℕ} {I : Ideal (MvPolynomial (Fin M) K)}
    (hI : I.IsPrime) (hrel : ∃ i : Fin M, X i ∉ I) :
    ∃ k : Fin (TauCeti.veroneseDim M q), X k ∉ veroneseIdeal q I := by
  classical
  rcases hrel with ⟨i₀, hi₀⟩
  let k : Fin (TauCeti.veroneseDim M q) :=
    (TauCeti.veroneseExponentEquiv M q).symm ⟨Pi.single i₀ q, Fintype.sum_pi_single' i₀ q⟩
  refine ⟨k, fun hmem ↦ hi₀ ?_⟩
  rw [mem_veroneseIdeal_iff, veroneseHom_X, TauCeti.veroneseMonomials_apply,
    TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fintype.prod_pow_pi_single] at hmem
  exact hI.mem_of_pow_mem q hmem

/-- Transport of `HasSubvarietyDegreeOutsideAtLeast` to the `q`-th Veronese pushforward ideals
(`ρ ↦ q * ρ` for `1 ≤ q`) via `veronesePullbackIdeal`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_veroneseIdeal {M q : ℕ}
    (hq : 1 ≤ q) {I I_E : Ideal (MvPolynomial (Fin M) K)} {ρ : ℝ}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIEHom : I_E.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hSlope : HasSubvarietyDegreeOutsideAtLeast I I_E ρ) :
    HasSubvarietyDegreeOutsideAtLeast
      (veroneseIdeal q I) (veroneseIdeal q I_E) ((q : ℝ) * ρ) := by
  intro P' _ hP'Prime hP'Rel hIP' hNotE'
  have hbot_le : veroneseIdeal q (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ veroneseIdeal q I := by
    rw [veroneseIdeal_def, veroneseIdeal_def]
    exact Ideal.comap_mono bot_le
  have hker : veroneseIdeal q (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P' :=
    le_trans hbot_le hIP'
  let P := veronesePullbackIdeal q P'
  have hPHom := isHomogeneous_veronesePullbackIdeal q P'
  have hPPrime := isPrime_veronesePullbackIdeal hP'Prime hker
  have hPRel := exists_X_notMem_veronesePullbackIdeal hq hker hP'Rel
  have hIP : I ≤ P := (ideal_le_veronesePullbackIdeal_iff hq hIHom hP'Prime hker).mpr hIP'
  have hNotE : ¬ I_E ≤ P := fun hEP ↦
    hNotE' ((ideal_le_veronesePullbackIdeal_iff hq hIEHom hP'Prime hker).mp hEP)
  have hAsympP := (hasAsymptoticDegreeAtLeast_iff P ρ).mp (hSlope P hPHom hPPrime hPRel hIP hNotE)
  rw [hasAsymptoticDegreeAtLeast_iff]
  intro r m L hr hL ht
  have hqr : 1 ≤ q * r := Nat.mul_pos (by omega) hr
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hlim_div : Tendsto (fun t : ℕ ↦
      ((hilbertFunction P' (r * t) : ℝ) * (m.factorial : ℝ) / ((r * t : ℕ) : ℝ) ^ m) /
        (q : ℝ) ^ m) atTop (𝓝 (L / (q : ℝ) ^ m)) :=
    ht.div_const ((q : ℝ) ^ m)
  have hev : (fun t : ℕ ↦
      ((hilbertFunction P' (r * t) : ℝ) * (m.factorial : ℝ) / ((r * t : ℕ) : ℝ) ^ m) /
        (q : ℝ) ^ m) =ᶠ[atTop]
      (fun t : ℕ ↦
        (hilbertFunction P ((q * r) * t) : ℝ) * (m.factorial : ℝ) /
          (((q * r) * t : ℕ) : ℝ) ^ m) := by
    filter_upwards with t
    have hH : hilbertFunction P' (r * t) = hilbertFunction P (q * (r * t)) :=
      hilbertFunction_veronesePullbackIdeal hker
    rw [hH, mul_assoc q r t, div_div, ← mul_pow]
    push_cast
    ring_nf
  have hle := hAsympP (q * r) m (L / (q : ℝ) ^ m) hqr (div_pos hL hqm_pos) (hlim_div.congr' hev)
  rw [mul_pow]
  exact (le_div_iff₀' hqm_pos).mp hle

/-- Positive witness (under standard Lean axioms): $\mathbb{P}^1_{\mathbb{Q}}$ with empty
exceptional locus
($I_E = \top$) satisfies `HasSubvarietyDegreeOutsideAtLeast` at slope `1`. -/
theorem hasSubvarietyDegreeOutsideAtLeast_projLine_one :
    HasSubvarietyDegreeOutsideAtLeast (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) ⊤ 1 := by
  simpa using hasSubvarietyDegreeOutsideAtLeast_of_curve
    (Ideal.IsHomogeneous.bot (homogeneousSubmodule (Fin 2) ℚ))
    Ideal.isPrime_bot hasHilbertDimDeg_bot_fin_two_rat ⊤

/-- Sharpness counterexample (under standard Lean axioms): $\mathbb{P}^1_{\mathbb{Q}}$ with empty
exceptional locus
($I_E = \top$) violates `HasSubvarietyDegreeOutsideAtLeast` at slope `2`. -/
theorem not_hasSubvarietyDegreeOutsideAtLeast_projLine_two :
    ¬ HasSubvarietyDegreeOutsideAtLeast (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) ⊤ 2 := by
  intro h
  have hbotPrime : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)).IsPrime := Ideal.isPrime_bot
  have hnot_top : ¬ (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) ≤ ⊥ :=
    fun htop ↦ hbotPrime.ne_top (top_le_iff.mp htop)
  exact not_hasAsymptoticDegreeAtLeast_bot_two
    (h ⊥ (Ideal.IsHomogeneous.bot _) hbotPrime ⟨0, by simp⟩ le_rfl hnot_top)

end SubvarietySlope

end MvPolynomial

/-! ### Part 2: Under standard Lean axioms, zero-dimensional rational point uniqueness -/

namespace Projectivization

section DimZero

open MvPolynomial

/-- Unconditional zero-dimensional rational-point uniqueness (under standard Lean axioms): every
`0`-dimensional
homogeneous prime ideal `I` over an arbitrary field `K` has at most one `K`-rational point in
`idealZeroLocus I`. -/
theorem subsingleton_idealZeroLocus_of_dim_zero {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {deg : ℕ}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIPrime : I.IsPrime) (hIDimDeg : HasHilbertDimDeg I 0 deg) :
    (idealZeroLocus I).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  obtain ⟨x, hx, rfl⟩ : ∃ x hx, mk K x hx = p₁ :=
    ⟨p₁.rep, p₁.rep_ne_zero, p₁.mk_rep⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y hy, mk K y hy = p₂ :=
    ⟨p₂.rep, p₂.rep_ne_zero, p₂.mk_rep⟩
  rw [mem_idealZeroLocus_mk_iff hIHom] at hp₁ hp₂
  have hex_det : ∃ i j : σ, x i * y j - x j * y i ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases Function.ne_iff.mp hy with ⟨j₀, hj₀⟩
    have hx_ne : x j₀ ≠ 0 := by
      intro hx0
      rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
      have hdet := sub_eq_zero.mp (hall i₀ j₀)
      rw [hx0, zero_mul] at hdet
      exact mul_ne_zero hi₀ hj₀ hdet
    apply hne
    rw [mk_eq_mk_iff]
    refine ⟨Units.mk0 (x j₀ / y j₀) (div_ne_zero hx_ne hj₀), ?_⟩
    ext i
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj₀]
    linear_combination -(hall i j₀)
  rcases hex_det with ⟨i, j, hD⟩
  set D := x i * y j - x j * y i
  let Lx : MvPolynomial σ K := C (x i) * X j - C (x j) * X i
  let Ly : MvPolynomial σ K := C (y i) * X j - C (y j) * X i
  have hLx_hom : Lx.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X (x i) j).sub (isHomogeneous_C_mul_X (x j) i)
  have hLy_hom : Ly.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X (y i) j).sub (isHomogeneous_C_mul_X (y j) i)
  have hLx_x : MvPolynomial.eval x Lx = 0 := by simp [Lx]; ring
  have hLx_y : MvPolynomial.eval y Lx = D := by simp [Lx, D]
  have hLy_x : MvPolynomial.eval x Ly = -D := by simp [Ly, D]; ring
  have hLx_not : Lx ∉ I := fun hmem ↦ hD (hLx_y ▸ hp₂ Lx hmem)
  have hlin_indep : ∀ (t : ℕ) (c : Fin (t + 1) → K),
      ∑ k : Fin (t + 1), C (c k) * Lx ^ (k : ℕ) * Ly ^ (t - (k : ℕ)) ∈ I → c = 0 := by
    intro t
    induction t with
    | zero =>
      intro c hmem
      ext k
      fin_cases k
      have hev := hp₁ _ hmem
      rw [Fin.sum_univ_one] at hev
      simpa using hev
    | succ t ih =>
      intro c hmem
      have hev := hp₁ _ hmem
      rw [Fin.sum_univ_succ, map_add] at hev
      have hrest0 : MvPolynomial.eval x
          (∑ k : Fin (t + 1),
            C (c k.succ) * Lx ^ (k.succ : ℕ) * Ly ^ (t + 1 - (k.succ : ℕ))) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Fin.val_succ, pow_succ, hLx_x]
      rw [hrest0, add_zero, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, map_mul, eval_C,
        map_pow, hLy_x] at hev
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr hD))
      have hsum_succ :
          Lx * (∑ k : Fin (t + 1), C (c k.succ) * Lx ^ (k : ℕ) * Ly ^ (t - (k : ℕ))) ∈ I := by
        rw [Fin.sum_univ_succ, hc0, map_zero, zero_mul, zero_mul, zero_add] at hmem
        convert hmem using 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
      have htail := ih (fun k ↦ c k.succ) ((hIPrime.mem_or_mem hsum_succ).resolve_left hLx_not)
      ext k
      refine Fin.cases hc0 (fun r ↦ congrFun htail r) k
  have hcard_le : ∀ t : ℕ, t + 1 ≤ hilbertFunction I t := by
    intro t
    let famSub : Fin (t + 1) → homogeneousSubmodule σ K t := fun k ↦
      ⟨Lx ^ (k : ℕ) * Ly ^ (t - (k : ℕ)),
        (mem_homogeneousSubmodule t _).mpr (by
          have hk : (k : ℕ) + (t - (k : ℕ)) = t := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
          simpa [hk] using (hLx_hom.pow (k : ℕ)).mul (hLy_hom.pow (t - (k : ℕ))))⟩
    let fam : Fin (t + 1) → GradedQuotient I t := fun k ↦ mkGradedQuotient I t (famSub k)
    have hli : LinearIndependent K fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmem : ∑ k : Fin (t + 1), C (c k) * Lx ^ (k : ℕ) * Ly ^ (t - (k : ℕ)) ∈ I := by
        have hsub : mkGradedQuotient I t (∑ k : Fin (t + 1), c k • famSub k) = 0 := by
          simpa [map_sum, map_smul, fam] using hc
        rw [mkGradedQuotient_eq_zero_iff] at hsub
        convert hsub using 1
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [SetLike.val_smul, Algebra.smul_def, algebraMap_eq]
        dsimp only [famSub]
        rw [mul_assoc]
      exact congrFun (hlin_indep t c hmem)
    rw [hilbertFunction_def]
    simpa using hli.fintype_card_le_finrank
  have hev_lt : ∀ᶠ t : ℕ in atTop,
      (hilbertFunction I t : ℝ) * ((0 : ℕ).factorial : ℝ) / (t : ℝ) ^ 0 < (deg : ℝ) + 1 :=
    hIDimDeg.tendsto.eventually (Iio_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev_lt with ⟨t₀, ht₀⟩
  let t₁ := max t₀ (deg + 1)
  have hlt := ht₀ t₁ (le_max_left _ _)
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, div_one] at hlt
  have hge : ((t₁ + 1 : ℕ) : ℝ) ≤ (hilbertFunction I t₁ : ℝ) := by
    exact_mod_cast hcard_le t₁
  have ht₁_ge : (deg : ℝ) + 1 ≤ (t₁ : ℝ) := by
    have : deg + 1 ≤ t₁ := le_max_right _ _
    exact_mod_cast this
  push_cast at hge
  linarith

/-- Unconditional zero-dimensional finiteness and cardinality bound `# V(I)(K) ≤ 1` over any field
`K` (under standard Lean axioms). -/
theorem ncard_idealZeroLocus_le_one_of_dim_zero {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {deg : ℕ}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIPrime : I.IsPrime) (hIDimDeg : HasHilbertDimDeg I 0 deg) :
    (idealZeroLocus I).Finite ∧ (idealZeroLocus I).ncard ≤ 1 := by
  have hsub := subsingleton_idealZeroLocus_of_dim_zero hIHom hIPrime hIDimDeg
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩ <;> simp [h]

end DimZero

end Projectivization

/-! ### Part 3: Under standard Lean axioms, dimension factor, logarithmic growth ratio, and
counting API -/

namespace NumberField

section DimensionFactor

/-- Dimension factor `d * n * (n + 3) / 2` appearing in the Brunebarbe--Maculan counting
exponent `(1 + ε) * d * n * (n + 3) / (2 * ρ)`. -/
noncomputable def bmDimensionFactor (d n : ℕ) : ℝ :=
  (d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2

/-- Unfolding equation for `NumberField.bmDimensionFactor`. -/
theorem bmDimensionFactor_def (d n : ℕ) :
    bmDimensionFactor d n = (d : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / 2 := by rfl

/-- `bmDimensionFactor 0 n` vanishes identically. -/
@[simp]
theorem bmDimensionFactor_zero_left (n : ℕ) : bmDimensionFactor 0 n = 0 := by
  simp [bmDimensionFactor_def]

/-- `bmDimensionFactor d 0` vanishes in dimension `0`. -/
@[simp]
theorem bmDimensionFactor_zero_right (d : ℕ) : bmDimensionFactor d 0 = 0 := by
  simp [bmDimensionFactor_def]

/-- In dimension `1`, `bmDimensionFactor d 1` equals `2 * d`. -/
@[simp]
theorem bmDimensionFactor_one_right (d : ℕ) : bmDimensionFactor d 1 = 2 * (d : ℝ) := by
  rw [bmDimensionFactor_def]
  push_cast
  ring

/-- `bmDimensionFactor d n` vanishes if and only if `d = 0` or `n = 0`. -/
@[simp]
theorem bmDimensionFactor_eq_zero_iff {d n : ℕ} :
    bmDimensionFactor d n = 0 ↔ d = 0 ∨ n = 0 := by
  rw [bmDimensionFactor_def, div_eq_zero_iff]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  simp [hn3]

/-- `bmDimensionFactor d n` is nonnegative for all natural numbers `d` and `n`. -/
theorem bmDimensionFactor_nonneg (d n : ℕ) : 0 ≤ bmDimensionFactor d n := by
  rw [bmDimensionFactor_def]
  positivity

end DimensionFactor

section LogGrowthRatio

/-- Logarithmic growth ratio `log (max 1 (f B)) / log B` measuring the polynomial growth exponent
of a real-valued counting function `f` as `B → ∞`. -/
noncomputable def logGrowthRatio (f : ℝ → ℝ) (B : ℝ) : ℝ :=
  Real.log (max 1 (f B)) / Real.log B

/-- Unfolding equation for `NumberField.logGrowthRatio`. -/
theorem logGrowthRatio_def (f : ℝ → ℝ) (B : ℝ) :
    logGrowthRatio f B = Real.log (max 1 (f B)) / Real.log B := by rfl

/-- For `1 < B`, `logGrowthRatio f B` is nonnegative. -/
theorem logGrowthRatio_nonneg (f : ℝ → ℝ) {B : ℝ} (hB : 1 < B) :
    0 ≤ logGrowthRatio f B :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_pos hB).le

/-- Pointwise upper bound on `logGrowthRatio f B` from a polynomial bound `f B ≤ C * B ^ γ` with
`1 < B`, `1 ≤ C`, and `0 ≤ γ`. -/
theorem logGrowthRatio_le_of_le_mul_rpow {f : ℝ → ℝ} {B C γ : ℝ}
    (hB : 1 < B) (hC : 1 ≤ C) (hγ : 0 ≤ γ) (hfB : f B ≤ C * B ^ γ) :
    logGrowthRatio f B ≤ Real.log C / Real.log B + γ := by
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have h1le : 1 ≤ C * B ^ γ := by
    have h1B : (1 : ℝ) ≤ B ^ γ := Real.one_le_rpow hB.le hγ
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C * B ^ γ := mul_le_mul hC h1B zero_le_one hCpos.le
  have hmax : max 1 (f B) ≤ C * B ^ γ := max_le h1le hfB
  have hmax_pos : 0 < max 1 (f B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [logGrowthRatio_def]
  calc Real.log (max 1 (f B)) / Real.log B
    _ ≤ Real.log (C * B ^ γ) / Real.log B :=
      div_le_div_of_nonneg_right (Real.log_le_log hmax_pos hmax) hlogB.le
    _ = (Real.log C + γ * Real.log B) / Real.log B := by
      rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hBpos γ).ne', Real.log_rpow hBpos]
    _ = Real.log C / Real.log B + γ := by
      rw [add_div, mul_div_cancel_right₀ _ hlogB.ne']

/-- Unconditional coboundedness above of `logGrowthRatio f` along `Filter.atTop` for every
`f : ℝ → ℝ`. -/
theorem isCoboundedUnder_logGrowthRatio (f : ℝ → ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (logGrowthRatio f) := by
  have hnonneg : ∀ᶠ B : ℝ in atTop, 0 ≤ logGrowthRatio f B := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
    exact logGrowthRatio_nonneg f (by linarith)
  refine ⟨0, fun u hu ↦ ?_⟩
  rcases (hnonneg.and (eventually_map.mp hu)).exists with ⟨_, h0, hle⟩
  exact le_trans h0 hle

private lemma eventually_logGrowthRatio_le_add {f : ℝ → ℝ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      f B ≤ C * B ^ (α + ε)) :
    ∀ᶠ B : ℝ in atTop, logGrowthRatio f B ≤ α + δ := by
  obtain ⟨C, _, hC⟩ := hbound (δ / 2) (half_pos hδ)
  let C₁ : ℝ := max 1 C
  have hlim : Tendsto (fun B : ℝ ↦ Real.log C₁ / Real.log B + (α + δ / 2))
      atTop (𝓝 (0 + (α + δ / 2))) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  rw [zero_add] at hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hlim.eventually (Iio_mem_nhds (by linarith : α + δ / 2 < α + δ))] with B hB2 hlt
  have hfB : f B ≤ C₁ * B ^ (α + δ / 2) :=
    le_trans (hC B hB2) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact le_trans
    (logGrowthRatio_le_of_le_mul_rpow (by linarith) (le_max_left _ _) (by linarith) hfB) hlt.le

/-- Boundedness above of `logGrowthRatio f` along `Filter.atTop` whenever
`f B ≤ C * B ^ (α + ε)` for every `ε > 0` and `B ≥ 2` (`α ≥ 0`). -/
theorem isBoundedUnder_logGrowthRatio {f : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      f B ≤ C * B ^ (α + ε)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (logGrowthRatio f) :=
  ⟨α + 1, eventually_map.mpr (eventually_logGrowthRatio_le_add hα one_pos hbound)⟩

/-- Upper bound `Filter.limsup (logGrowthRatio f) atTop ≤ α` whenever `f B ≤ C * B ^ (α + ε)` for
every `ε > 0` and `B ≥ 2` (`α ≥ 0`). -/
theorem limsup_logGrowthRatio_le {f : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      f B ≤ C * B ^ (α + ε)) :
    Filter.limsup (logGrowthRatio f) atTop ≤ α :=
  le_of_forall_pos_le_add fun _ hδ ↦
    Filter.limsup_le_of_le (isCoboundedUnder_logGrowthRatio f)
      (eventually_logGrowthRatio_le_add hα hδ hbound)

end LogGrowthRatio

section SemiampleCounting

/-- Rational point count `#{p ∈ V(I)(K) \ V(I_E)(K) | H(p) ≤ B ^ b}` outside the exceptional locus
`V(I_E)` for real exponent `b` and height threshold `B`. -/
noncomputable def semiamplePointCount {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I I_E : Ideal (MvPolynomial (Fin M) K)) (b B : ℝ) : ℕ :=
  ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
      p.absMulHeight ≤ B ^ b}).ncard

/-- Unfolding equation for `NumberField.semiamplePointCount`. -/
theorem semiamplePointCount_def {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I I_E : Ideal (MvPolynomial (Fin M) K)) (b B : ℝ) :
    semiamplePointCount I I_E b B =
      ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B ^ b}).ncard := by rfl

/-- Unconditional finiteness of the semiample bounded-height rational point set outside `V(I_E)`
by Northcott's theorem (`Projectivization.finite_absMulHeight_le`). -/
theorem finite_semiamplePointSet {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I I_E : Ideal (MvPolynomial (Fin M) K)) (b B : ℝ) :
    ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
        p.absMulHeight ≤ B ^ b}).Finite :=
  (Projectivization.finite_absMulHeight_le (B ^ b)).subset fun _ hp ↦ hp.2

/-- When the exceptional ideal is `⊥` (so $V(\bot) = \mathbb{P}^{M-1}$), `semiamplePointCount`
vanishes identically. -/
@[simp]
theorem semiamplePointCount_bot_exceptional {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I : Ideal (MvPolynomial (Fin M) K)) (b B : ℝ) :
    semiamplePointCount I ⊥ b B = 0 := by
  have hempty :
      {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus ⊥ |
          p.absMulHeight ≤ B ^ b} = ∅ := by
    ext p
    simp [Projectivization.idealZeroLocus_bot]
  rw [semiamplePointCount_def, hempty, Set.ncard_empty]

/-- Monotonicity of `semiamplePointCount` in the height threshold `B` for `0 ≤ b` and `0 ≤ B₁`. -/
theorem semiamplePointCount_mono {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I I_E : Ideal (MvPolynomial (Fin M) K)) {b B₁ B₂ : ℝ}
    (hb : 0 ≤ b) (h0 : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    semiamplePointCount I I_E b B₁ ≤ semiamplePointCount I I_E b B₂ := by
  have hsub :
      {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B₁ ^ b} ⊆
        {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
            p.absMulHeight ≤ B₂ ^ b} :=
    fun _ hp ↦ ⟨hp.1, le_trans hp.2 (Real.rpow_le_rpow h0 hB hb)⟩
  rw [semiamplePointCount_def, semiamplePointCount_def]
  exact Set.ncard_le_ncard hsub (finite_semiamplePointSet I I_E b B₂)

/-- **Height Comparability Invariance**: if a certified finite point-counting bound `C * B ^ γ`
holds with respect to `H` for all `B ≥ 1`, and an alternative nonnegative height `H'` satisfies
`H p ≤ c₁ * H' p ^ c₂` (`c₁ ≥ 1`, `c₂ ≥ 0`) on `X`, then counting with respect to `H' p ≤ B`
remains finite and satisfies `(C * c₁ ^ γ) * B ^ (c₂ * γ)` for all `B ≥ 1`. -/
theorem height_comparable_counting {P : Type*} {X : Set P} {H H' : P → ℝ}
    {C γ c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcomp : ∀ p ∈ X, H p ≤ c₁ * H' p ^ c₂)
    (hH'_nn : ∀ p ∈ X, 0 ≤ H' p)
    (hcount : ∀ B : ℝ, 1 ≤ B →
      {p ∈ X | H p ≤ B}.Finite ∧ ({p ∈ X | H p ≤ B}.ncard : ℝ) ≤ C * B ^ γ) :
    ∀ B : ℝ, 1 ≤ B →
      {p ∈ X | H' p ≤ B}.Finite ∧
        ({p ∈ X | H' p ≤ B}.ncard : ℝ) ≤ (C * c₁ ^ γ) * B ^ (c₂ * γ) := by
  intro B hB
  have hB' : 1 ≤ c₁ * B ^ c₂ := by
    have h1 : (1 : ℝ) ≤ B ^ c₂ := Real.one_le_rpow hB hc₂
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ c₁ * B ^ c₂ := mul_le_mul hc₁ h1 zero_le_one (by linarith)
  obtain ⟨hfin, hcard⟩ := hcount (c₁ * B ^ c₂) hB'
  have hsub : {p ∈ X | H' p ≤ B} ⊆ {p ∈ X | H p ≤ c₁ * B ^ c₂} := fun p ⟨hpX, hpB⟩ ↦
    ⟨hpX, le_trans (hcomp p hpX)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH'_nn p hpX) hpB hc₂) (by linarith))⟩
  refine ⟨hfin.subset hsub, ?_⟩
  calc ({p ∈ X | H' p ≤ B}.ncard : ℝ)
    _ ≤ ({p ∈ X | H p ≤ c₁ * B ^ c₂}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
    _ ≤ C * (c₁ * B ^ c₂) ^ γ := hcard
    _ = (C * c₁ ^ γ) * B ^ (c₂ * γ) := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by linarith)]
      ring

end SemiampleCounting

/-! ### Part 4: Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

/-- **Base case (standard Lean axioms, dimension `n = 0`)**: every `0`-dimensional homogeneous
prime ideal `I`
over a number field `K` has at most `1` rational point of height `≤ B` outside any exceptional
locus `V(I_E)`, matching the `n = 0` Brunebarbe--Maculan exponent
`bmDimensionFactor [K : ℚ] 0 = 0` with constant `C = 1`. -/
theorem brunebarbeMaculan_dim_zero {K : Type*} [Field K] [NumberField K] {M deg : ℕ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIDimDeg : MvPolynomial.HasHilbertDimDeg I 0 deg) (B : ℝ) :
    ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
        p.absMulHeight ≤ B}.ncard : ℝ) ≤ 1 := by
  obtain ⟨hfin, hle⟩ :=
    Projectivization.ncard_idealZeroLocus_le_one_of_dim_zero hIHom hIPrime hIDimDeg
  have hsub :
      {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
          p.absMulHeight ≤ B} ⊆ Projectivization.idealZeroLocus I :=
    fun _ hp ↦ hp.1.1
  exact_mod_cast le_trans (Set.ncard_le_ncard hsub hfin) hle

/-- **Base case (standard Lean axioms, full exceptional locus `I_E = ⊥`)**: when `I_E = ⊥`,
`V(I) \ V(⊥) = ∅` contains `0` rational points for every ideal `I` and every height bound `B`. -/
theorem brunebarbeMaculan_exceptional_bot {K : Type*} [Field K] [NumberField K] {M : ℕ}
    (I : Ideal (MvPolynomial (Fin M) K)) (B : ℝ) :
    ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus ⊥ |
        p.absMulHeight ≤ B}.ncard : ℝ) = 0 := by
  have hempty :
      {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus ⊥ |
          p.absMulHeight ≤ B} = ∅ := by
    ext p
    simp [Projectivization.idealZeroLocus_bot]
  rw [hempty, Set.ncard_empty, Nat.cast_zero]

/-- **Sharpness counterexample (standard Lean axioms, slope hypothesis cannot be dropped or
inflated)**: on
$\mathbb{P}^1_{\mathbb{Q}}$ ($I = \bot$, $I_E = \top$), no exponent $\alpha < 1$ and constant
$C > 0$ satisfy `#{p ∈ ℙ¹(ℚ) | H(p) ≤ B} ≤ C * B ^ α` for all `B ≥ 2` (witnessed by `[1 : k]` for
`1 ≤ k ≤ m`), refuting inflating `ρ₀` on $\mathbb{P}^1_{\mathbb{Q}}$ to e.g. `ρ₀ = 3` with
`ε = 1 / 4` (where `(1 + 1 / 4) * 1 * 1 * 4 / (2 * 3) = 5 / 6 < 1`). -/
theorem not_exists_sublinear_counting_projLineRat {α : ℝ} (hα : α < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      ({p ∈ Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) \
          Projectivization.idealZeroLocus ⊤ |
          p.absMulHeight ≤ B}.ncard : ℝ) ≤ C * B ^ α := by
  classical
  rintro ⟨C, _, hcount⟩
  have h1mα : 0 < 1 - α := by linarith
  have hlim : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ (1 - α))⁻¹) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop h1mα).comp tendsto_natCast_atTop_atTop))
  rw [mul_zero] at hlim
  rcases eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos)) with ⟨m₀, hm₀⟩
  let m : ℕ := max m₀ 2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
    have : 2 ≤ m := le_max_right _ _
    exact_mod_cast this
  have hcard_le := hcount (m : ℝ) hm2
  let pt : ℕ → ℙ ℚ (Fin 2 → ℚ) := fun k ↦
    Projectivization.mk ℚ ![1, (k : ℚ)] (fun h0 ↦ one_ne_zero (congrFun h0 0))
  have hpt_inj : Set.InjOn pt ↑(Finset.Icc 1 m) := by
    intro a _ b _ hab
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp hab
    have hu0 := congrFun hu 0
    have hu1 := congrFun hu 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at hu0 hu1
    rw [hu0, one_mul] at hu1
    exact Nat.cast_injective hu1.symm
  have hset_fin :
      ({p ∈ Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) \
          Projectivization.idealZeroLocus ⊤ |
          p.absMulHeight ≤ (m : ℝ)}).Finite :=
    (Projectivization.finite_absMulHeight_le (m : ℝ)).subset fun _ hp ↦ hp.2
  have himg_sub :
      (↑((Finset.Icc 1 m).image pt) : Set (ℙ ℚ (Fin 2 → ℚ))) ⊆
        {p ∈ Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) \
            Projectivization.idealZeroLocus ⊤ |
            p.absMulHeight ≤ (m : ℝ)} := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    rcases hp with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    refine ⟨by simp [Projectivization.idealZeroLocus_bot, Projectivization.idealZeroLocus_top], ?_⟩
    have hmul_eq : (pt k).absMulHeight = Height.mulHeight ![(1 : ℚ), (k : ℚ)] := by
      rw [Projectivization.absMulHeight_def, Module.finrank_self, Nat.cast_one, inv_one,
        Real.rpow_one, Projectivization.mulHeight_mk]
    have hvec : ![(1 : ℚ), (k : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), (k : ℤ)] := by
      ext i; fin_cases i <;> simp
    have hvec_ne : ![(1 : ℤ), (k : ℤ)] ≠ 0 :=
      fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hmax : (⨆ i : Fin 2, |![(1 : ℤ), (k : ℤ)] i|) ≤ (k : ℤ) := by
      refine ciSup_le fun i ↦ ?_
      fin_cases i
      · simp; omega
      · simp
    have hht_le : Height.mulHeight ![(1 : ℚ), (k : ℚ)] ≤ (k : ℝ) := by
      rw [hvec]
      refine (Rat.mulHeight_le_max_abs hvec_ne).trans ?_
      exact_mod_cast hmax
    rw [hmul_eq]
    exact le_trans hht_le (by exact_mod_cast hkm)
  have hcard_ge : (m : ℝ) ≤
      ({p ∈ Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) \
          Projectivization.idealZeroLocus ⊤ |
          p.absMulHeight ≤ (m : ℝ)}).ncard := by
    have hcard_img : ((Finset.Icc 1 m).image pt).card = m := by
      rw [Finset.card_image_of_injOn hpt_inj]
      simp
    have hnat : m ≤
        ({p ∈ Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) \
            Projectivization.idealZeroLocus ⊤ |
            p.absMulHeight ≤ (m : ℝ)}).ncard :=
      calc m = ((Finset.Icc 1 m).image pt).card := hcard_img.symm
        _ = (↑((Finset.Icc 1 m).image pt) : Set (ℙ ℚ (Fin 2 → ℚ))).ncard :=
          (Set.ncard_coe_finset _).symm
        _ ≤ _ := Set.ncard_le_ncard himg_sub hset_fin
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlt1 : C * ((m : ℝ) ^ (1 - α))⁻¹ < 1 := hm₀ m (le_max_left _ _)
  have hmul_lt : C * (m : ℝ) ^ α < (m : ℝ) := by
    have hEq : C * (m : ℝ) ^ α = (C * ((m : ℝ) ^ (1 - α))⁻¹) * (m : ℝ) := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one, inv_div, mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
    rw [hEq]
    exact (mul_lt_iff_lt_one_left hm_pos).mpr hlt1
  linarith

end BaseCasesAndSharpness

/-! ### Part 5: Brunebarbe--Maculan point counting -/

section BrunebarbeMaculanTheorem

/-- **Brunebarbe--Maculan Determinant-Method Point-Counting Theorem Outside an Exceptional Locus**
(Brunebarbe--Maculan 2022/2023): for every number field `K`, ambient coordinate dimension `M`,
subvariety dimension `n`, degree upper bound `e ≥ 1`, homogeneous exceptional-locus ideal
`I_E ⊆ K[X_0, ..., X_{M - 1}]`, and `ε > 0`, there exists a constant `C > 0` such that for every
integer `ρ₀ ≥ 1`, every relevant homogeneous prime ideal `I ⊆ K[X_0, ..., X_{M - 1}]` of Hilbert
dimension `n` and degree `deg ≤ e` satisfying `HasSubvarietyDegreeOutsideAtLeast I I_E ρ₀`, and
every `B > exp ([K : ℚ] * ε)`,
`#{p ∈ V(I)(K) \ V(I_E)(K) | H(p) ≤ B} ≤ C * B ^ ((1 + ε) * bmDimensionFactor [K : ℚ] n / ρ₀)`. -/
theorem brunebarbeMaculan_pointCounting
    {K : Type*} [Field K] [NumberField K] {M n e : ℕ}
    (he : 1 ≤ e) {I_E : Ideal (MvPolynomial (Fin M) K)}
    (hIE : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ₀ : ℕ), 1 ≤ ρ₀ →
        ∀ (I : Ideal (MvPolynomial (Fin M) K)) (deg : ℕ),
          I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) →
          I.IsPrime →
          (∃ i : Fin M, MvPolynomial.X i ∉ I) →
          MvPolynomial.HasHilbertDimDeg I n deg →
          deg ≤ e →
          MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (ρ₀ : ℝ) →
          ∀ B : ℝ, Real.exp ((Module.finrank ℚ K : ℝ) * ε) < B →
            ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
                p.absMulHeight ≤ B}.ncard : ℝ) ≤
              C * B ^ ((1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / (ρ₀ : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := brunebarbeMaculan_pointCounting_aux
    (fun _ I_E _ hIHom hIPrime hIDimDeg B ↦
      brunebarbeMaculan_dim_zero (I_E := I_E) hIHom hIPrime hIDimDeg B)
    n he hIE hε
  refine ⟨C, hC, fun ρ₀ hρ₀ I deg hIHom hIPrime hIRel hIDimDeg hdeg hSlope B hB ↦ ?_⟩
  rw [bmDimensionFactor_def]
  exact hbound ρ₀ hρ₀ I deg hIHom hIPrime hIRel hIDimDeg hdeg
    ((MvPolynomial.hasSubvarietyDegreeOutsideAtLeast_iff I I_E (ρ₀ : ℝ)).mp hSlope) B hB

end BrunebarbeMaculanTheorem

/-! ### Part 6: Consequences -/

section Consequences

/-- Northcott constant enlargement of `brunebarbeMaculan_pointCounting` from
`B > exp ([K : ℚ] * ε)` to all `B ≥ 1`, using `Projectivization.finite_absMulHeight_le` on the
bounded range `B ≤ exp ([K : ℚ] * ε) + 1`. -/
theorem point_counting_ge_one_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n e : ℕ}
    (he : 1 ≤ e) {I_E : Ideal (MvPolynomial (Fin M) K)}
    (hIE : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ₀ : ℕ), 1 ≤ ρ₀ →
        ∀ (I : Ideal (MvPolynomial (Fin M) K)) (deg : ℕ),
          I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K) →
          I.IsPrime →
          (∃ i : Fin M, MvPolynomial.X i ∉ I) →
          MvPolynomial.HasHilbertDimDeg I n deg →
          deg ≤ e →
          MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (ρ₀ : ℝ) →
          ∀ B : ℝ, 1 ≤ B →
            ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
                p.absMulHeight ≤ B}.ncard : ℝ) ≤
              C * B ^ ((1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / (ρ₀ : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hbound⟩ := brunebarbeMaculan_pointCounting (n := n) he hIE hε
  let B₀ : ℝ := Real.exp ((Module.finrank ℚ K : ℝ) * ε) + 1
  have hfin₀ : {p : ℙ K (Fin M → K) | p.absMulHeight ≤ B₀}.Finite :=
    Projectivization.finite_absMulHeight_le B₀
  let C : ℝ := max C₀ ((hfin₀.toFinset.card : ℝ) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun ρ₀ hρ₀ I deg hIHom hIPrime hIRel hIDimDeg hdeg hSlope B hB ↦ ?_⟩
  let exp := (1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / (ρ₀ : ℝ)
  have hexp_nn : 0 ≤ exp :=
    div_nonneg (mul_nonneg (by linarith) (bmDimensionFactor_nonneg _ _)) (by positivity)
  by_cases hle : B ≤ B₀
  · have hsub :
        {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
            p.absMulHeight ≤ B} ⊆ {p : ℙ K (Fin M → K) | p.absMulHeight ≤ B₀} :=
      fun _ hp ↦ le_trans hp.2 hle
    have hncard :
        ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
            p.absMulHeight ≤ B}.ncard : ℝ) ≤ (hfin₀.toFinset.card : ℝ) := by
      have hnat := Set.ncard_le_ncard hsub hfin₀
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact_mod_cast hnat
    have h1B : (1 : ℝ) ≤ B ^ exp := Real.one_le_rpow hB hexp_nn
    have hcard_le : (hfin₀.toFinset.card : ℝ) ≤ C :=
      le_trans (by linarith) (le_max_right C₀ ((hfin₀.toFinset.card : ℝ) + 1))
    calc ({p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
            p.absMulHeight ≤ B}.ncard : ℝ)
      _ ≤ C * 1 := by linarith
      _ ≤ C * B ^ exp := mul_le_mul_of_nonneg_left h1B hC_pos.le
  · have hgt : Real.exp ((Module.finrank ℚ K : ℝ) * ε) < B := by linarith
    exact le_trans
      (hbound ρ₀ hρ₀ I deg hIHom hIPrime hIRel hIDimDeg hdeg hSlope B hgt)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Semiample Veronese Degree-Rescaling Point Counting Outside an Exceptional Locus**: for a
relevant homogeneous prime ideal `I` of Hilbert dimension `n` and degree `deg` over a number field
`K`, homogeneous exceptional ideal `I_E`, real exponent `b > 0`, and real slope `ρ > 0` satisfying
`HasSubvarietyDegreeOutsideAtLeast I I_E (b * ρ)`, every `ε > 0` admits `C > 0` such that
`semiamplePointCount I I_E b B ≤ C * B ^ ((1 + ε) * bmDimensionFactor [K : ℚ] n / ρ)` for all
`B ≥ 1`. -/
theorem semiample_counting_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n deg : ℕ} {b ρ ε : ℝ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hb : 0 < b) (hρ : 0 < ρ) (hε : 0 < ε)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I n deg)
    (hIEHom : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (b * ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      (semiamplePointCount I I_E b B : ℝ) ≤
        C * B ^ ((1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / ρ) := by
  classical
  have hbρ_pos : 0 < b * ρ := mul_pos hb hρ
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((1 + 2 * (1 + ε) / ε) / (b * ρ))
  let q : ℕ := max q₀ 1
  have hq1 : 1 ≤ q := le_max_right _ _
  have hqbρ_gt : 1 + 2 * (1 + ε) / ε < (q : ℝ) * (b * ρ) := by
    have hq_ge : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_left q₀ 1
    exact lt_of_lt_of_le ((div_lt_iff₀ hbρ_pos).mp hq₀)
      (mul_le_mul_of_nonneg_right hq_ge hbρ_pos.le)
  let d₀ : ℕ := ⌊(q : ℝ) * (b * ρ)⌋₊
  have hqbρ_ge1 : 1 ≤ (q : ℝ) * (b * ρ) := by
    have : (0 : ℝ) ≤ 2 * (1 + ε) / ε := by positivity
    linarith
  have hd₀1 : 1 ≤ d₀ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hqbρ_ge1).ne'
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hd₀_le : (d₀ : ℝ) ≤ (q : ℝ) * (b * ρ) := Nat.floor_le (by positivity)
  have hlt_succ : (q : ℝ) * (b * ρ) < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd₀_gt : 2 * (1 + ε) / ε < (d₀ : ℝ) := by linarith
  have hratio : (1 + ε / 2) * ((b * (q : ℝ)) / (d₀ : ℝ)) ≤ (1 + ε) / ρ := by
    rw [le_div_iff₀ hρ]
    have h1 : (q : ℝ) * b * ρ ≤ (d₀ : ℝ) + 1 := by linarith
    have h2 : (1 + ε / 2) * ((b * (q : ℝ)) / (d₀ : ℝ)) * ρ =
        (1 + ε / 2) * ((q : ℝ) * b * ρ) / (d₀ : ℝ) := by ring
    rw [h2, div_le_iff₀ hd₀_pos]
    have hm := (div_lt_iff₀ hε).mp hd₀_gt
    nlinarith
  let I' := MvPolynomial.veroneseIdeal q I
  let I_E' := MvPolynomial.veroneseIdeal q I_E
  have hI'Hom := MvPolynomial.isHomogeneous_veroneseIdeal hq1 hIHom
  have hI'Prime := MvPolynomial.isPrime_veroneseIdeal (q := q) hIPrime
  have hI'Rel := MvPolynomial.exists_X_notMem_veroneseIdeal (q := q) hIPrime hIRel
  have hI'DimDeg := MvPolynomial.hasHilbertDimDeg_veroneseIdeal hq1 hIDimDeg
  have hIE'Hom := MvPolynomial.isHomogeneous_veroneseIdeal hq1 hIEHom
  have hSlope' : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I' I_E' (d₀ : ℝ) :=
    (MvPolynomial.hasSubvarietyDegreeOutsideAtLeast_veroneseIdeal
      hq1 hIHom hIEHom hSlope).mono_slope (by positivity) hd₀_le
  obtain ⟨C, hC, hBM1⟩ := point_counting_ge_one_of_brunebarbeMaculan (n := n)
    hI'DimDeg.one_le_deg hIE'Hom (half_pos hε)
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let B' : ℝ := B ^ (b * (q : ℝ))
  have hB'1 : 1 ≤ B' := Real.one_le_rpow hB (by positivity)
  have hbound' := hBM1 d₀ hd₀1 I' (q ^ n * deg) hI'Hom hI'Prime hI'Rel hI'DimDeg le_rfl
    hSlope' B' hB'1
  let S : Set (ℙ K (Fin M → K)) :=
    {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus I_E |
        p.absMulHeight ≤ B ^ b}
  let S' : Set (ℙ K (Fin (TauCeti.veroneseDim M q) → K)) :=
    {z ∈ Projectivization.idealZeroLocus I' \ Projectivization.idealZeroLocus I_E' |
        z.absMulHeight ≤ B'}
  have hS'_fin : S'.Finite :=
    (Projectivization.finite_absMulHeight_le B').subset fun _ hz ↦ hz.2
  have himg_sub : Projectivization.veronese K q '' S ⊆ S' := by
    rintro _ ⟨p, ⟨⟨hpI, hpNotE⟩, hpB⟩, rfl⟩
    refine ⟨⟨(MvPolynomial.mem_idealZeroLocus_veroneseIdeal_iff hq1 hIHom p).mpr hpI,
      fun hmem' ↦
        hpNotE ((MvPolynomial.mem_idealZeroLocus_veroneseIdeal_iff hq1 hIEHom p).mp hmem')⟩, ?_⟩
    rw [Projectivization.absMulHeight_veronese]
    calc p.absMulHeight ^ q
      _ ≤ (B ^ b) ^ q := pow_le_pow_left₀ p.absMulHeight_pos.le hpB q
      _ = B ^ (b * (q : ℝ)) := by
        rw [← Real.rpow_natCast (B ^ b) q, ← Real.rpow_mul hBpos.le]
  have hncard_le : (semiamplePointCount I I_E b B : ℝ) ≤ (S'.ncard : ℝ) := by
    rw [semiamplePointCount_def]
    have hq_ne : q ≠ 0 := Nat.one_le_iff_ne_zero.mp hq1
    have hnat : S.ncard ≤ S'.ncard := by
      rw [← Set.ncard_image_of_injective S (Projectivization.veronese_injective hq_ne)]
      exact Set.ncard_le_ncard himg_sub hS'_fin
    exact_mod_cast hnat
  have hexp_le :
      (b * (q : ℝ)) * ((1 + ε / 2) * bmDimensionFactor (Module.finrank ℚ K) n / (d₀ : ℝ)) ≤
        (1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / ρ := by
    have hbm_nn := bmDimensionFactor_nonneg (Module.finrank ℚ K) n
    have h1 : (b * (q : ℝ)) * ((1 + ε / 2) * bmDimensionFactor (Module.finrank ℚ K) n / (d₀ : ℝ)) =
        ((1 + ε / 2) * ((b * (q : ℝ)) / (d₀ : ℝ))) * bmDimensionFactor (Module.finrank ℚ K) n := by
      ring
    have h2 : (1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / ρ =
        ((1 + ε) / ρ) * bmDimensionFactor (Module.finrank ℚ K) n := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hratio hbm_nn
  calc (semiamplePointCount I I_E b B : ℝ)
    _ ≤ (S'.ncard : ℝ) := hncard_le
    _ ≤ C * B' ^ ((1 + ε / 2) * bmDimensionFactor (Module.finrank ℚ K) n / (d₀ : ℝ)) := hbound'
    _ = C * B ^ ((b * (q : ℝ)) *
          ((1 + ε / 2) * bmDimensionFactor (Module.finrank ℚ K) n / (d₀ : ℝ))) := by
      dsimp only [B']
      rw [← Real.rpow_mul hBpos.le]
    _ ≤ C * B ^ ((1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / ρ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB hexp_le) hC.le

/-- **Curve Specialization**: for every relevant homogeneous prime ideal `I` of Hilbert dimension
`1` and degree `e` over a number field `K` (with no auxiliary subvariety slope hypothesis,
discharged unconditionally by `MvPolynomial.hasSubvarietyDegreeOutsideAtLeast_of_curve`) and every
`ε > 0`, there exists `C > 0` such that
`#{p ∈ V(I)(K) | H(p) ≤ B} ≤ C * B ^ (2 * (1 + ε) * [K : ℚ] / e)` for all `B ≥ 1`. -/
theorem curve_point_counting_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M e : ℕ} {ε : ℝ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I 1 e) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ({p ∈ Projectivization.idealZeroLocus I | p.absMulHeight ≤ B}.ncard : ℝ) ≤
        C * B ^ (2 * (1 + ε) * (Module.finrank ℚ K : ℝ) / (e : ℝ)) := by
  have he : 1 ≤ e := hIDimDeg.one_le_deg
  have htop_hom : (⊤ : Ideal (MvPolynomial (Fin M) K)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin M) K) :=
    Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule (Fin M) K)
  have hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I ⊤ ((1 : ℝ) * (e : ℝ)) := by
    simpa using MvPolynomial.hasSubvarietyDegreeOutsideAtLeast_of_curve hIHom hIPrime hIDimDeg ⊤
  obtain ⟨C, hC, hS⟩ := semiample_counting_of_brunebarbeMaculan (I_E := ⊤)
    one_pos (by positivity : (0 : ℝ) < (e : ℝ)) hε hIHom hIPrime hIRel hIDimDeg htop_hom hSlope
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  have hbound := hS B hB
  have hset :
      {p ∈ Projectivization.idealZeroLocus I \ Projectivization.idealZeroLocus ⊤ |
          p.absMulHeight ≤ B ^ (1 : ℝ)} =
        {p ∈ Projectivization.idealZeroLocus I | p.absMulHeight ≤ B} := by
    ext p
    simp [Projectivization.idealZeroLocus_top, Real.rpow_one]
  rw [semiamplePointCount_def, hset] at hbound
  have hexp : (1 + ε) * bmDimensionFactor (Module.finrank ℚ K) 1 / (e : ℝ) =
      2 * (1 + ε) * (Module.finrank ℚ K : ℝ) / (e : ℝ) := by
    rw [bmDimensionFactor_one_right]; ring
  rwa [← hexp]

private lemma exists_semiamplePointCount_le_mul_rpow_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n deg : ℕ} {b ρ : ℝ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hb : 0 < b) (hρ : 0 < ρ)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I n deg)
    (hIEHom : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (b * ρ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      (semiamplePointCount I I_E b B : ℝ) ≤
        C * B ^ (bmDimensionFactor (Module.finrank ℚ K) n / ρ + δ) := by
  have hbm_nn := bmDimensionFactor_nonneg (Module.finrank ℚ K) n
  by_cases hbm0 : bmDimensionFactor (Module.finrank ℚ K) n = 0
  · obtain ⟨C, hC, hS⟩ := semiample_counting_of_brunebarbeMaculan hb hρ one_pos
      hIHom hIPrime hIRel hIDimDeg hIEHom hSlope
    refine ⟨C, hC, fun B hB2 ↦ ?_⟩
    have hbound := hS B (by linarith)
    have hzero : (1 + (1 : ℝ)) * bmDimensionFactor (Module.finrank ℚ K) n / ρ = 0 := by
      rw [hbm0, mul_zero, zero_div]
    rw [hzero, Real.rpow_zero, mul_one] at hbound
    have h1B : (1 : ℝ) ≤ B ^ (bmDimensionFactor (Module.finrank ℚ K) n / ρ + δ) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc (semiamplePointCount I I_E b B : ℝ)
      _ ≤ C * 1 := by linarith
      _ ≤ C * B ^ (bmDimensionFactor (Module.finrank ℚ K) n / ρ + δ) :=
        mul_le_mul_of_nonneg_left h1B hC.le
  · have hbm_pos : 0 < bmDimensionFactor (Module.finrank ℚ K) n :=
      lt_of_le_of_ne hbm_nn (Ne.symm hbm0)
    let ε : ℝ := δ * ρ / bmDimensionFactor (Module.finrank ℚ K) n
    have hε_pos : 0 < ε := by positivity
    obtain ⟨C, hC, hS⟩ := semiample_counting_of_brunebarbeMaculan hb hρ hε_pos
      hIHom hIPrime hIRel hIDimDeg hIEHom hSlope
    refine ⟨C, hC, fun B hB2 ↦ ?_⟩
    have hbound := hS B (by linarith)
    have hexp_eq : (1 + ε) * bmDimensionFactor (Module.finrank ℚ K) n / ρ =
        bmDimensionFactor (Module.finrank ℚ K) n / ρ + δ := by
      dsimp only [ε]
      field_simp [hbm_pos.ne', hρ.ne']
    rwa [hexp_eq] at hbound

/-- Boundedness above along `Filter.atTop` of the logarithmic growth ratio of `semiamplePointCount`
under Brunebarbe--Maculan and real subvariety degree slope `b * ρ` (`b > 0`, `ρ > 0`). -/
theorem isBoundedUnder_logGrowthRatio_semiamplePointCount_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n deg : ℕ} {b ρ : ℝ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hb : 0 < b) (hρ : 0 < ρ)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I n deg)
    (hIEHom : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (b * ρ)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (logGrowthRatio fun B ↦ (semiamplePointCount I I_E b B : ℝ)) :=
  isBoundedUnder_logGrowthRatio
    (div_nonneg (bmDimensionFactor_nonneg _ _) hρ.le) fun _ hδ ↦
      exists_semiamplePointCount_le_mul_rpow_of_brunebarbeMaculan hb hρ hIHom hIPrime hIRel
        hIDimDeg hIEHom hSlope hδ

/-- **General Asymptotic Logarithmic Growth Bound**: under `HasSubvarietyDegreeOutsideAtLeast` at
slope `b * ρ` (`b > 0`, `ρ > 0`), the limsup of `logGrowthRatio` applied to
`semiamplePointCount I I_E b` along `Filter.atTop` is at most
`bmDimensionFactor [K : ℚ] n / ρ`. -/
theorem limsup_logGrowthRatio_le_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n deg : ℕ} {b ρ : ℝ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hb : 0 < b) (hρ : 0 < ρ)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I n deg)
    (hIEHom : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (b * ρ)) :
    Filter.limsup (logGrowthRatio fun B ↦ (semiamplePointCount I I_E b B : ℝ)) atTop ≤
      bmDimensionFactor (Module.finrank ℚ K) n / ρ :=
  limsup_logGrowthRatio_le
    (div_nonneg (bmDimensionFactor_nonneg _ _) hρ.le) fun _ hδ ↦
      exists_semiamplePointCount_le_mul_rpow_of_brunebarbeMaculan hb hρ hIHom hIPrime hIRel
        hIDimDeg hIEHom hSlope hδ

/-- **Hilbert-Modular Specialization of Brunebarbe--Maculan**: for `b > 0`, `t > 0`,
`4 * s ≥ t / √5`, and `HasSubvarietyDegreeOutsideAtLeast I I_E (b * (2 * s))`, the limsup of
`logGrowthRatio` applied to `semiamplePointCount I I_E b` along `Filter.atTop` is at most
`√5 * [K : ℚ] * n * (n + 3) / t`. -/
theorem hilbert_limsup_logGrowth_le_of_brunebarbeMaculan
    {K : Type*} [Field K] [NumberField K] {M n deg : ℕ} {b s t : ℝ}
    {I I_E : Ideal (MvPolynomial (Fin M) K)}
    (hb : 0 < b) (ht : 0 < t) (h4s : t / Real.sqrt 5 ≤ 4 * s)
    (hIHom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, MvPolynomial.X i ∉ I)
    (hIDimDeg : MvPolynomial.HasHilbertDimDeg I n deg)
    (hIEHom : I_E.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin M) K))
    (hSlope : MvPolynomial.HasSubvarietyDegreeOutsideAtLeast I I_E (b * (2 * s))) :
    Filter.limsup (logGrowthRatio fun B ↦ (semiamplePointCount I I_E b B : ℝ)) atTop ≤
      Real.sqrt 5 * (Module.finrank ℚ K : ℝ) * (n : ℝ) * ((n : ℝ) + 3) / t := by
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := by
    have : 0 < t / Real.sqrt 5 := div_pos ht hsqrt5
    linarith
  have hlim := limsup_logGrowthRatio_le_of_brunebarbeMaculan hb (by positivity : 0 < 2 * s)
    hIHom hIPrime hIRel hIDimDeg hIEHom hSlope
  have hnum_nn : 0 ≤ (Module.finrank ℚ K : ℝ) * (n : ℝ) * ((n : ℝ) + 3) := by positivity
  refine le_trans hlim ?_
  rw [bmDimensionFactor_def, div_div]
  have hdiv_le :
      ((Module.finrank ℚ K : ℝ) * (n : ℝ) * ((n : ℝ) + 3)) / (2 * (2 * s)) ≤
        ((Module.finrank ℚ K : ℝ) * (n : ℝ) * ((n : ℝ) + 3)) / (t / Real.sqrt 5) := by
    have h4eq : 2 * (2 * s) = 4 * s := by ring
    rw [h4eq]
    exact div_le_div_of_nonneg_left hnum_nn (div_pos ht hsqrt5) h4s
  refine le_trans hdiv_le (le_of_eq ?_)
  field_simp [ht.ne', hsqrt5.ne']

end Consequences

end NumberField
