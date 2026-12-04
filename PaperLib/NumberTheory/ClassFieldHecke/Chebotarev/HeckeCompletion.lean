/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeKernel
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.LSeries.MellinGrowth
public import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Completed and entire primitive Hecke L-functions

For a primitive ray class character `ψ : PrimitiveRayClassCharacter K` of a number field `K`,
this module packages the global Mellin kernel `heckeKernel ψ` into Mathlib's `WeakFEPair ℂ`
and defines the analytic conductor, archimedean gamma factor, completed L-function
`completedHeckeL ψ`, entire L-function `entireHeckeL ψ`, and meromorphic L-function `heckeL ψ`,
establishing their entireness, global growth order at most `1`, functional equation, and
conjugation symmetry.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ComplexOrder ENNReal nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Conjugation symmetries of the root number and kernels -/

/-- Conjugating the root number replaces `ψ` by `ψ⁻¹`. -/
@[simp]
theorem conj_rootNumber (ψ : PrimitiveRayClassCharacter K) :
    conj (rootNumber ψ) = rootNumber ψ⁻¹ := by
  have hne : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
  have h1 : rootNumber ψ * conj (rootNumber ψ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rootNumber]
    norm_num
  exact mul_left_cancel₀ hne (h1.trans (rootNumber_mul_inv ψ).symm)

private theorem inv_eq_one_iff_char (ψ : PrimitiveRayClassCharacter K) :
    ψ⁻¹ = 1 ↔ ψ = 1 :=
  ⟨fun h ↦ by rw [← inv_inv ψ, h, PrimitiveRayClassCharacter.inv_one],
   fun h ↦ by rw [h, PrimitiveRayClassCharacter.inv_one]⟩

private theorem classScale_inv (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) :
    classScale ψ⁻¹ 𝔟 = classScale ψ 𝔟 := by
  simp [classScale_def, PrimitiveRayClassCharacter.conductor_inv]

/-- The sign-twisted archimedean Gaussian is real-valued. -/
theorem conj_twistedArchGaussian (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) :
    conj (twistedArchGaussian S y x) = twistedArchGaussian S y x := by
  rw [twistedArchGaussian_def, archGaussian_apply, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

/-- Conjugating `twistedTheta ψ 𝔟 y` replaces `ψ` by `ψ⁻¹`. -/
theorem conj_twistedTheta (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (y : realSpace K) :
    conj (twistedTheta ψ 𝔟 y) = twistedTheta ψ⁻¹ 𝔟 y := by
  rw [twistedTheta_def, twistedTheta_def, Complex.conj_tsum]
  refine tsum_congr fun a ↦ ?_
  rw [map_mul, conj_finiteCharExt, conj_twistedArchGaussian]
  rfl

/-- Conjugating `classKernel ψ D 𝔟 u` replaces `ψ` by `ψ⁻¹`. -/
theorem conj_classKernel (ψ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (u : ℝ) :
    conj (classKernel ψ D 𝔟 u) = classKernel ψ⁻¹ D 𝔟 u := by
  have hchar : conj ((ψ.character.onIdeals 𝔟 : ℂ)⁻¹) = (ψ⁻¹.character.onIdeals 𝔟 : ℂ)⁻¹ := by
    have hinv : (ψ⁻¹.character.onIdeals 𝔟 : ℂ) = (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ := by
      simp only [RayClassCharacter.onIdeals_apply, PrimitiveRayClassCharacter.character_inv,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      rfl
    have hnorm : ‖(ψ.character.onIdeals 𝔟 : ℂ)‖ = 1 := by
      rw [RayClassCharacter.onIdeals_apply]
      exact norm_rayClassCharacter_eq_one _ _
    have hne : (ψ.character.onIdeals 𝔟 : ℂ) ≠ 0 := Units.ne_zero _
    rw [hinv, map_inv₀, inv_inv]
    have h1 : (ψ.character.onIdeals 𝔟 : ℂ) * conj (ψ.character.onIdeals 𝔟 : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hconj : conj (ψ.character.onIdeals 𝔟 : ℂ) = (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ :=
      mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)
    rw [hconj, inv_inv]
  rw [classKernel_def, classKernel_def, map_mul, map_mul, map_div₀, map_pow, map_ofNat,
    Complex.conj_natCast, hchar, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [classScale_inv]
  exact conj_twistedTheta ψ 𝔟 _

/-- Conjugating `heckeKernel ψ u` replaces `ψ` by `ψ⁻¹`. -/
theorem conj_heckeKernel (ψ : PrimitiveRayClassCharacter K) {u : ℝ} (hu : 0 < u) :
    conj (heckeKernel ψ u) = heckeKernel ψ⁻¹ u := by
  classical
  cases nonempty_fintype (ClassGroup (𝓞 K))
  rw [heckeKernel_def, heckeKernel_def, tsum_fintype, tsum_fintype, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [conj_classKernel]
  exact classKernel_eq_of_classGroup_eq ψ⁻¹ (isUnitFundamentalDomain_unitFundamentalDomain (K := K))
    (by rw [classGroup_mk_repIdeal, classGroup_mk_repIdeal]) hu

/-- Conjugating `heckeKernelConst ψ` replaces `ψ` by `ψ⁻¹`. -/
@[simp]
theorem conj_heckeKernelConst (ψ : PrimitiveRayClassCharacter K) :
    conj (heckeKernelConst ψ) = heckeKernelConst ψ⁻¹ := by
  by_cases h1 : ψ = 1
  · subst h1
    simp only [PrimitiveRayClassCharacter.inv_one, heckeKernelConst_one, map_mul, map_div₀,
      map_pow, map_ofNat, Complex.conj_ofReal]
  · have h1' : ψ⁻¹ ≠ 1 := fun h ↦ h1 ((inv_eq_one_iff_char ψ).mp h)
    rw [heckeKernelConst_of_ne_one h1, heckeKernelConst_of_ne_one h1', map_zero]

/-! ### 2. The functional-equation pair `heckeFEPair` and growth order -/

/-- Mathlib `WeakFEPair` attached to a primitive ray class character `ψ`. -/
def heckeFEPair (ψ : PrimitiveRayClassCharacter K) : WeakFEPair ℂ where
  f := heckeKernel ψ
  g := heckeKernel ψ⁻¹
  k := 1 / 2
  ε := rootNumber ψ
  f₀ := heckeKernelConst ψ
  g₀ := heckeKernelConst ψ⁻¹
  hf_int := (continuousOn_heckeKernel ψ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_heckeKernel ψ⁻¹).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
  h_feq x hx := by
    rw [one_div x, smul_eq_mul, ← Real.sqrt_eq_rpow]
    exact heckeKernel_inv ψ hx
  hf_top := isBigO_heckeKernel_sub_const_rpow ψ
  hg_top := isBigO_heckeKernel_sub_const_rpow ψ⁻¹

@[simp]
theorem heckeFEPair_f (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).f = heckeKernel ψ := by rfl

@[simp]
theorem heckeFEPair_g (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).g = heckeKernel ψ⁻¹ := by rfl

@[simp]
theorem heckeFEPair_k (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).k = 1 / 2 := by rfl

@[simp]
theorem heckeFEPair_ε (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).ε = rootNumber ψ := by rfl

@[simp]
theorem heckeFEPair_f₀ (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).f₀ = heckeKernelConst ψ := by rfl

@[simp]
theorem heckeFEPair_g₀ (ψ : PrimitiveRayClassCharacter K) :
    (heckeFEPair ψ).g₀ = heckeKernelConst ψ⁻¹ := by rfl

/-- For every non-trivial primitive character `ψ ≠ 1`, `heckeFEPair ψ` is a strong FE-pair. -/
theorem isStrongFEPair_heckeFEPair {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) :
    IsStrongFEPair (heckeFEPair ψ) where
  hf₀ := heckeKernelConst_of_ne_one hψ
  hg₀ := heckeKernelConst_of_ne_one (fun h ↦ hψ ((inv_eq_one_iff_char ψ).mp h))

/-- The symmetric pair `(heckeFEPair ψ).symm` has the same `Λ₀` as `heckeFEPair ψ⁻¹`. -/
theorem heckeFEPair_symm_Λ₀ (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    (heckeFEPair ψ).symm.Λ₀ s = (heckeFEPair ψ⁻¹).Λ₀ s := by
  have hε : (rootNumber ψ)⁻¹ = rootNumber ψ⁻¹ := by
    have hne : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
    exact mul_left_cancel₀ hne ((mul_inv_cancel₀ hne).trans (rootNumber_mul_inv ψ).symm)
  have hfmod : (heckeFEPair ψ).symm.f_modif = (heckeFEPair ψ⁻¹).f_modif := by
    funext x
    simp only [WeakFEPair.f_modif, WeakFEPair.symm_f, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀,
      WeakFEPair.symm_ε, WeakFEPair.symm_k, heckeFEPair, hε, inv_inv]
  rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, hfmod]

/-- The symmetric pair `(heckeFEPair ψ).symm` has the same `Λ` as `heckeFEPair ψ⁻¹`. -/
theorem heckeFEPair_symm_Λ (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    (heckeFEPair ψ).symm.Λ s = (heckeFEPair ψ⁻¹).Λ s := by
  have hε : (rootNumber ψ)⁻¹ = rootNumber ψ⁻¹ := by
    have hne : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
    exact mul_left_cancel₀ hne ((mul_inv_cancel₀ hne).trans (rootNumber_mul_inv ψ).symm)
  rw [WeakFEPair.Λ, WeakFEPair.Λ, heckeFEPair_symm_Λ₀]
  simp only [WeakFEPair.symm_f₀, WeakFEPair.symm_g₀, WeakFEPair.symm_ε, WeakFEPair.symm_k,
    heckeFEPair, hε, inv_inv]

/-- Global stretched-exponential bound on `(1, ∞)` for `heckeKernel ψ u - heckeKernelConst ψ`. -/
theorem exists_norm_heckeKernel_sub_const_le_on_Ioi (ψ : PrimitiveRayClassCharacter K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖heckeKernel ψ u - heckeKernelConst ψ‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨c, hc, C₀, hC₀, hev⟩ := exists_norm_heckeKernel_sub_const_le ψ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  set M := max M₀ 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right M₀ 1
  have hcont : ContinuousOn (fun u ↦ ‖heckeKernel ψ u - heckeKernelConst ψ‖) (Set.Icc 1 M) :=
    ((continuousOn_heckeKernel ψ).sub continuousOn_const).norm.mono fun u hu ↦
      lt_of_lt_of_le zero_lt_one hu.1
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨1, ⟨le_refl 1, hM1⟩⟩ hcont
  set B := max 0 ‖heckeKernel ψ u₀ - heckeKernelConst ψ‖
  set C := max C₀ (B * Real.exp (c * M ^ (Module.finrank ℚ K : ℝ)⁻¹))
  refine ⟨c, hc, C, le_trans hC₀ (le_max_left _ _), fun u hu ↦ ?_⟩
  by_cases huM : M ≤ u
  · exact (hM₀ u (le_trans (le_max_left M₀ 1) huM)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hu_mem : u ∈ Set.Icc (1 : ℝ) M := ⟨le_of_lt hu, le_of_not_ge huM⟩
    have hleB : ‖heckeKernel ψ u - heckeKernelConst ψ‖ ≤ B :=
      (hu₀ hu_mem).trans (le_max_right _ _)
    have hexp_ge : Real.exp (-c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
      refine Real.exp_le_exp.mpr ?_
      have hr : u ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤ M ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by linarith [hu_mem.1]) hu_mem.2 (by positivity)
      nlinarith
    have hmul : B ≤ B * Real.exp (c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) *
        Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
      calc B = B * (Real.exp (c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) *
              Real.exp (-c * M ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
            rw [← Real.exp_add]; ring_nf; simp
        _ = B * Real.exp (c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) *
              Real.exp (-c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring
        _ ≤ B * Real.exp (c * M ^ (Module.finrank ℚ K : ℝ)⁻¹) *
              Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg (le_max_left _ _) (Real.exp_pos _).le)
    exact (hleB.trans hmul).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- The entire part `(heckeFEPair ψ).Λ₀` has growth order at most `1`. -/
theorem orderLE_heckeFEPair_Λ₀ (ψ : PrimitiveRayClassCharacter K) :
    OrderLE (heckeFEPair ψ).Λ₀ 1 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hf⟩ := exists_norm_heckeKernel_sub_const_le_on_Ioi ψ
  obtain ⟨c₂, hc₂, C₂, hC₂, hg⟩ := exists_norm_heckeKernel_sub_const_le_on_Ioi ψ⁻¹
  have hα : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  exact (heckeFEPair ψ).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁ hc₁ hα hC₂ hc₂ hα hf hg

/-! ### 3. Analytic conductor, gamma factor, L-series, and completed/entire L-functions -/

/-- The **analytic conductor** `D_ψ = N(𝔣_ψ) * |d_K|` of a primitive ray class character `ψ`. -/
def analyticConductor (ψ : PrimitiveRayClassCharacter K) : ℕ :=
  Ideal.absNorm ψ.conductor.finitePart * (NumberField.discr K).natAbs

theorem analyticConductor_def (ψ : PrimitiveRayClassCharacter K) :
    analyticConductor ψ = Ideal.absNorm ψ.conductor.finitePart * (NumberField.discr K).natAbs := by
  rfl

@[simp]
theorem analyticConductor_inv (ψ : PrimitiveRayClassCharacter K) :
    analyticConductor ψ⁻¹ = analyticConductor ψ := by
  simp [analyticConductor, PrimitiveRayClassCharacter.conductor_inv]

@[simp]
theorem analyticConductor_one :
    analyticConductor (1 : PrimitiveRayClassCharacter K) = (NumberField.discr K).natAbs := by
  simp [analyticConductor, PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart,
    Ideal.absNorm_top]

theorem analyticConductor_pos (ψ : PrimitiveRayClassCharacter K) :
    0 < analyticConductor ψ :=
  mul_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot))
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))

/-- The **archimedean gamma factor** of `ψ`:
`γ_ψ(s) = Γ_ℝ(s)^(r₁ - #S) * Γ_ℝ(s + 1)^#S * Γ_ℂ(s)^r₂`. -/
def heckeGammaFactor (ψ : PrimitiveRayClassCharacter K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - ψ.conductor.infinitePart.card) *
    Gammaℝ (s + 1) ^ ψ.conductor.infinitePart.card *
    Gammaℂ s ^ nrComplexPlaces K

theorem heckeGammaFactor_def (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    heckeGammaFactor ψ s =
      Gammaℝ s ^ (nrRealPlaces K - ψ.conductor.infinitePart.card) *
        Gammaℝ (s + 1) ^ ψ.conductor.infinitePart.card *
        Gammaℂ s ^ nrComplexPlaces K := by rfl

@[simp]
theorem heckeGammaFactor_inv (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    heckeGammaFactor ψ⁻¹ s = heckeGammaFactor ψ s := by
  simp [heckeGammaFactor, PrimitiveRayClassCharacter.conductor_inv]

theorem heckeGammaFactor_conj (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    conj (heckeGammaFactor ψ s) = heckeGammaFactor ψ (conj s) := by
  simp only [heckeGammaFactor, map_mul, map_pow, ← Complex.Gammaℝ_conj, ← Complex.Gammaℂ_conj,
    map_add, map_one]

theorem heckeGammaFactor_ne_zero_of_re_pos (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 0 < s.re) : heckeGammaFactor ψ s ≠ 0 := by
  have hC : Gammaℂ s ≠ 0 := by
    rw [ne_eq, Gammaℂ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    have : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    linarith [show (-(n : ℂ)).re = -(n : ℝ) by simp]
  exact mul_ne_zero
    (mul_ne_zero
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one))))
    (pow_ne_zero _ hC)

/-- The reciprocal `(heckeGammaFactor ψ s)⁻¹` is entire on `ℂ`. -/
theorem differentiable_inv_heckeGammaFactor (ψ : PrimitiveRayClassCharacter K) :
    Differentiable ℂ (fun s ↦ (heckeGammaFactor ψ s)⁻¹) := by
  have heq : (fun s ↦ (heckeGammaFactor ψ s)⁻¹) = fun s ↦
      ((Gammaℝ s)⁻¹) ^ (nrRealPlaces K - ψ.conductor.infinitePart.card) *
        ((Gammaℝ (s + 1))⁻¹) ^ ψ.conductor.infinitePart.card *
        ((Gammaℂ s)⁻¹) ^ nrComplexPlaces K := by
    funext s
    simp only [heckeGammaFactor, mul_inv, inv_pow]
  rw [heq]
  exact ((differentiable_Gammaℝ_inv.pow _).mul
    ((differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)).pow _)).mul
    (differentiable_Gammaℂ_inv.pow _)

theorem differentiableAt_heckeGammaFactor_of_re_pos (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (heckeGammaFactor ψ) s := by
  have hinv := (differentiable_inv_heckeGammaFactor ψ s).inv
    (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos ψ hs))
  have heq : (fun z ↦ (heckeGammaFactor ψ z)⁻¹)⁻¹ = heckeGammaFactor ψ :=
    funext fun z ↦ inv_inv _
  rwa [heq] at hinv

/-- The Dirichlet series `L(s, ψ) = ∑_𝔞 ψ(𝔞) N(𝔞)^(-s)`. -/
def heckeLSeries (ψ : PrimitiveRayClassCharacter K) (s : ℂ) : ℂ :=
  LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s

theorem heckeLSeries_def (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    heckeLSeries ψ s =
      LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by rfl

@[simp]
theorem heckeLSeries_one :
    heckeLSeries (1 : PrimitiveRayClassCharacter K) = dedekindZeta K := by
  funext s
  have h1 :
      (1 : PrimitiveRayClassCharacter K).character.toUnitaryIdealWeight.toIdealArithmeticFunction =
        (1 : IdealArithmeticFunction K) := by
    funext I
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight]
    have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    have hp :
        Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (1 : PrimitiveRayClassCharacter K).conductor.support := by
      rw [PrimitiveRayClassCharacter.conductor_one, Modulus.support_one]
      exact Ideal.isPrimeTo_iff.mpr (by simpa [Ideal.isPrimeTo_iff] using hI)
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp]
    have hchar1 : (1 : PrimitiveRayClassCharacter K).character =
        (1 : RayClassCharacter (1 : PrimitiveRayClassCharacter K).conductor) := rfl
    rw [hchar1, RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one, Pi.one_apply]
  rw [heckeLSeries, h1, dedekindZeta_eq_LSeries_normCoeff_one]

/-- The **completed Hecke L-function** `Λ(s, ψ) := (heckeFEPair ψ).Λ (s / 2)`. -/
def completedHeckeL (ψ : PrimitiveRayClassCharacter K) (s : ℂ) : ℂ :=
  (heckeFEPair ψ).Λ (s / 2)

theorem completedHeckeL_def (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    completedHeckeL ψ s = (heckeFEPair ψ).Λ (s / 2) := by rfl

/-- The **entire Hecke L-function** `ξ(s, ψ)`: equals `s * (s - 1) * Λ(s, 1)` when `ψ = 1`
(extended smoothly to `s = 0, 1`) and `Λ(s, ψ)` when `ψ ≠ 1`. -/
def entireHeckeL (ψ : PrimitiveRayClassCharacter K) (s : ℂ) : ℂ :=
  @ite ℂ (ψ = 1) (Classical.propDecidable _)
    (s * (s - 1) * (heckeFEPair ψ).Λ₀ (s / 2) + 2 * heckeKernelConst ψ)
    ((heckeFEPair ψ).Λ₀ (s / 2))

/-- The **meromorphically continued Hecke L-function** `L(s, ψ)` on `ℂ`. -/
def heckeL (ψ : PrimitiveRayClassCharacter K) (s : ℂ) : ℂ :=
  completedHeckeL ψ s * (analyticConductor ψ : ℂ) ^ (-(s / 2)) * (heckeGammaFactor ψ s)⁻¹

theorem heckeL_def (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    heckeL ψ s =
      completedHeckeL ψ s * (analyticConductor ψ : ℂ) ^ (-(s / 2)) * (heckeGammaFactor ψ s)⁻¹ := by
  rfl

/-- The pole-cleared trivial Hecke L-function `s ↦ (s - 1) * L(s, 1)`, regular on `ℂ \ {0}`. -/
def heckeLReg1 (F : Type*) [Field F] [NumberField F] (s : ℂ) : ℂ :=
  entireHeckeL (1 : PrimitiveRayClassCharacter F) s / s *
    (analyticConductor (1 : PrimitiveRayClassCharacter F) : ℂ) ^ (-(s / 2)) *
    (heckeGammaFactor (1 : PrimitiveRayClassCharacter F) s)⁻¹

theorem heckeLReg1_def (s : ℂ) :
    heckeLReg1 K s =
      entireHeckeL (1 : PrimitiveRayClassCharacter K) s / s *
        (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (-(s / 2)) *
        (heckeGammaFactor (1 : PrimitiveRayClassCharacter K) s)⁻¹ := by rfl

theorem entireHeckeL_of_ne_one {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) (s : ℂ) :
    entireHeckeL ψ s = completedHeckeL ψ s := by
  have hs := isStrongFEPair_heckeFEPair hψ
  simp only [entireHeckeL, hψ, ↓reduceIte, completedHeckeL, WeakFEPair.Λ, hs.hf₀, hs.hg₀,
    smul_zero, sub_zero]

theorem entireHeckeL_one (s : ℂ) :
    entireHeckeL (1 : PrimitiveRayClassCharacter K) s =
      s * (s - 1) * (heckeFEPair (1 : PrimitiveRayClassCharacter K)).Λ₀ (s / 2) +
        2 * heckeKernelConst (1 : PrimitiveRayClassCharacter K) := by
  simp [entireHeckeL]

theorem entireHeckeL_one_eq_mul_completedHeckeL {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    entireHeckeL (1 : PrimitiveRayClassCharacter K) s =
      s * (s - 1) * completedHeckeL (1 : PrimitiveRayClassCharacter K) s := by
  have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := by
    intro h
    exact hs1 (by linear_combination -2 * h)
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  rw [entireHeckeL_one, completedHeckeL, WeakFEPair.Λ]
  simp only [heckeFEPair, PrimitiveRayClassCharacter.inv_one, rootNumber_one, smul_eq_mul]
  push_cast
  field_simp [hs2, h1s]
  ring

theorem differentiable_entireHeckeL (ψ : PrimitiveRayClassCharacter K) :
    Differentiable ℂ (entireHeckeL ψ) := by
  have hΛ₀ : Differentiable ℂ (fun s : ℂ ↦ (heckeFEPair ψ).Λ₀ (s / 2)) :=
    (heckeFEPair ψ).differentiable_Λ₀.comp (differentiable_id.div_const 2)
  by_cases h1 : ψ = 1
  · subst h1
    have heq : entireHeckeL (1 : PrimitiveRayClassCharacter K) = fun s ↦
        s * (s - 1) * (heckeFEPair 1).Λ₀ (s / 2) + 2 * heckeKernelConst 1 :=
      funext entireHeckeL_one
    rw [heq]
    exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul hΛ₀).add_const _
  · have heq : entireHeckeL ψ = fun s ↦ (heckeFEPair ψ).Λ₀ (s / 2) :=
      funext fun s ↦ by simp [entireHeckeL, h1]
    rw [heq]
    exact hΛ₀

/-- `entireHeckeL ψ` has growth order at most `1`. -/
theorem orderLE_entireHeckeL (ψ : PrimitiveRayClassCharacter K) :
    OrderLE (entireHeckeL ψ) 1 := by
  have hΛ₀ : OrderLE (fun s : ℂ ↦ (heckeFEPair ψ).Λ₀ (s / 2)) 1 := by
    have hcomp := (orderLE_heckeFEPair_Λ₀ ψ).comp_mul_add (a := (2 : ℂ)⁻¹) (b := 0)
    have heq : (fun s : ℂ ↦ (heckeFEPair ψ).Λ₀ (s / 2)) =
        fun s : ℂ ↦ (heckeFEPair ψ).Λ₀ (2⁻¹ * s + 0) :=
      funext fun s ↦ by simp [div_eq_inv_mul]
    rwa [heq]
  by_cases h1 : ψ = 1
  · subst h1
    have heq : entireHeckeL (1 : PrimitiveRayClassCharacter K) = fun s ↦
        s * (s - 1) * (heckeFEPair 1).Λ₀ (s / 2) + 2 * heckeKernelConst 1 :=
      funext entireHeckeL_one
    rw [heq]
    have hpoly : OrderLE (fun s : ℂ ↦ s * (s - 1)) 1 := by
      have hp : (fun s : ℂ ↦ s * (s - 1)) =
          (Polynomial.X * (Polynomial.X - 1 : Polynomial ℂ)).eval :=
        funext fun s ↦ by simp
      rw [hp]
      exact (Polynomial.orderLE_eval _).mono (by norm_num)
    exact (hpoly.mul hΛ₀).add (orderLE_const _ 1)
  · have heq : entireHeckeL ψ = fun s ↦ (heckeFEPair ψ).Λ₀ (s / 2) :=
      funext fun s ↦ by simp [entireHeckeL, h1]
    rw [heq]
    exact hΛ₀

/-- **Functional equation for `completedHeckeL`**: `Λ(1 - s, ψ) = W(ψ) * Λ(s, ψ⁻¹)`. -/
theorem completedHeckeL_one_sub (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    completedHeckeL ψ (1 - s) = rootNumber ψ * completedHeckeL ψ⁻¹ s := by
  have hhalf : (1 - s) / 2 = ((heckeFEPair ψ).k : ℂ) - s / 2 := by
    simp [heckeFEPair]
    ring
  rw [completedHeckeL, hhalf, (heckeFEPair ψ).functional_equation (s / 2), smul_eq_mul,
    heckeFEPair_symm_Λ]
  rfl

/-- **Functional equation for `entireHeckeL`**: `ξ(1 - s, ψ) = W(ψ) * ξ(s, ψ⁻¹)`. -/
theorem entireHeckeL_one_sub (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    entireHeckeL ψ (1 - s) = rootNumber ψ * entireHeckeL ψ⁻¹ s := by
  have hhalf : (1 - s) / 2 = ((heckeFEPair ψ).k : ℂ) - s / 2 := by
    simp [heckeFEPair]
    ring
  have hfe₀ : (heckeFEPair ψ).Λ₀ ((1 - s) / 2) =
      rootNumber ψ * (heckeFEPair ψ⁻¹).Λ₀ (s / 2) := by
    rw [hhalf, (heckeFEPair ψ).functional_equation₀ (s / 2), smul_eq_mul, heckeFEPair_symm_Λ₀]
    rfl
  by_cases h1 : ψ = 1
  · subst h1
    rw [PrimitiveRayClassCharacter.inv_one, rootNumber_one, one_mul, entireHeckeL_one,
      entireHeckeL_one, hfe₀, PrimitiveRayClassCharacter.inv_one, rootNumber_one, one_mul]
    ring
  · have h1' : ψ⁻¹ ≠ 1 := fun h ↦ h1 ((inv_eq_one_iff_char ψ).mp h)
    simp only [entireHeckeL, h1, h1', ↓reduceIte]
    exact hfe₀

/-- **Conjugation symmetry of `(heckeFEPair ψ).Λ₀`**. -/
private theorem conj_heckeFEPair_Λ₀_conj (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    conj ((heckeFEPair ψ).Λ₀ (conj s)) = (heckeFEPair ψ⁻¹).Λ₀ s := by
  rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, mellin, mellin, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hxpos : 0 < x := hx
  have hcpow : conj ((x : ℂ) ^ (conj s - 1)) = (x : ℂ) ^ (s - 1) := by
    have h1 := Complex.cpow_conj (x : ℂ) (conj s - 1)
      (by simp [Complex.arg_ofReal_of_nonneg hxpos.le, Real.pi_pos.ne])
    simp only [Complex.conj_ofReal, map_sub, map_one, Complex.conj_conj] at h1
    exact h1.symm
  rw [smul_eq_mul, smul_eq_mul, map_mul, hcpow]
  congr 1
  simp only [WeakFEPair.f_modif, Pi.add_apply, map_add, heckeFEPair]
  congr 1
  · by_cases h1 : x ∈ Set.Ioi (1 : ℝ)
    · simp only [Set.indicator_of_mem h1, map_sub, conj_heckeKernel ψ hxpos, conj_heckeKernelConst]
    · simp only [Set.indicator_of_notMem h1, map_zero]
  · by_cases h2 : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem h2, map_sub, smul_eq_mul, map_mul,
        conj_heckeKernel ψ hxpos, conj_rootNumber, Complex.conj_ofReal,
        conj_heckeKernelConst, inv_inv]
    · simp only [Set.indicator_of_notMem h2, map_zero]

/-- **Conjugation symmetry of `completedHeckeL`**: `conj (Λ(conj s, ψ)) = Λ(s, ψ⁻¹)`. -/
theorem conj_completedHeckeL_conj (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    conj (completedHeckeL ψ (conj s)) = completedHeckeL ψ⁻¹ s := by
  rw [completedHeckeL, completedHeckeL, WeakFEPair.Λ, WeakFEPair.Λ]
  have hdiv : conj s / 2 = conj (s / 2) := by rw [map_div₀, map_ofNat]
  rw [hdiv, map_sub, map_sub, conj_heckeFEPair_Λ₀_conj]
  simp only [heckeFEPair, smul_eq_mul, map_mul, map_div₀, map_one, map_sub, Complex.conj_ofReal,
    Complex.conj_conj, conj_heckeKernelConst, conj_rootNumber, inv_inv]

/-- **Conjugation symmetry of `entireHeckeL`**: `conj (ξ(conj s, ψ)) = ξ(s, ψ⁻¹)`. -/
theorem conj_entireHeckeL_conj (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    conj (entireHeckeL ψ (conj s)) = entireHeckeL ψ⁻¹ s := by
  have hdiv : conj s / 2 = conj (s / 2) := by rw [map_div₀, map_ofNat]
  by_cases h1 : ψ = 1
  · subst h1
    rw [PrimitiveRayClassCharacter.inv_one, entireHeckeL_one, entireHeckeL_one, hdiv]
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, Complex.conj_conj,
      conj_heckeFEPair_Λ₀_conj, PrimitiveRayClassCharacter.inv_one, conj_heckeKernelConst]
  · have h1' : ψ⁻¹ ≠ 1 := fun h ↦ h1 ((inv_eq_one_iff_char ψ).mp h)
    simp only [entireHeckeL, h1, h1', ↓reduceIte, hdiv]
    exact conj_heckeFEPair_Λ₀_conj ψ (s / 2)

/-- For `ψ ≠ 1`, `heckeL ψ` is entire on `ℂ`. -/
theorem differentiable_heckeL_of_ne_one {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) :
    Differentiable ℂ (heckeL ψ) := by
  have hD : (analyticConductor ψ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne'
  have heq : heckeL ψ = fun s ↦ entireHeckeL ψ s *
      (analyticConductor ψ : ℂ) ^ (-(s / 2)) * (heckeGammaFactor ψ s)⁻¹ :=
    funext fun s ↦ by rw [heckeL, entireHeckeL_of_ne_one hψ]
  rw [heq]
  exact ((differentiable_entireHeckeL ψ).mul
    ((differentiable_id.div_const 2).neg.const_cpow (Or.inl hD))).mul
    (differentiable_inv_heckeGammaFactor ψ)

/-- For `s ≠ 0, 1`, `heckeL 1` is differentiable at `s`. -/
theorem differentiableAt_heckeL_one {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (heckeL (1 : PrimitiveRayClassCharacter K)) s := by
  have hD : (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (analyticConductor_pos _).ne'
  have hΛ : DifferentiableAt ℂ (completedHeckeL (1 : PrimitiveRayClassCharacter K)) s := by
    have hs2 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
    have hs1' : s / 2 ≠ ((heckeFEPair (1 : PrimitiveRayClassCharacter K)).k : ℂ) := by
      intro h
      simp only [heckeFEPair] at h
      push_cast at h
      exact hs1 (by linear_combination 2 * h)
    exact ((heckeFEPair 1).differentiableAt_Λ (Or.inl hs2) (Or.inl hs1')).comp s
      (differentiableAt_id.div_const 2)
  exact (hΛ.mul (((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl hD))).mul
    (differentiable_inv_heckeGammaFactor _ s)

/-- `heckeLReg1 K` is differentiable at every `s ≠ 0`. -/
theorem differentiableAt_heckeLReg1 {s : ℂ} (hs0 : s ≠ 0) :
    DifferentiableAt ℂ (heckeLReg1 K) s := by
  have hD : (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (analyticConductor_pos _).ne'
  exact (((differentiable_entireHeckeL _ s).div differentiableAt_id hs0).mul
    (((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl hD))).mul
    (differentiable_inv_heckeGammaFactor _ s)

theorem heckeLReg1_eq_sub_one_mul_heckeL {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    heckeLReg1 K s = (s - 1) * heckeL (1 : PrimitiveRayClassCharacter K) s := by
  rw [heckeLReg1, heckeL, entireHeckeL_one_eq_mul_completedHeckeL hs0 hs1]
  field_simp [hs0]


end TauCeti.LFunctions
