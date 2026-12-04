module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SSchwartz
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Topology.Algebra.Group.Quotient

/-!
# `S`-Local Adelic `θ`-Functions and Compatibility with Directional Derivatives

Let `F` be a number field and `S` a finite set of finite places of `F`. This module defines the
`S`-local adelic `θ`-function

`Φ_{F,S}(f)(g) = ∑' u : 𝒪_{F,S}ˣ, f(u · g)`

for `f ∈ 𝓢(𝔸_{F,S})` and `g ∈ GL₁(𝔸_{F,S})`, its descent `sThetaClass` to the `S`-idele class
group `J_{F,S} = GL₁(𝔸_{F,S}) / 𝒪_{F,S}ˣ`, and for any continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`
and finite Borel measure `μ` on the compact group `J_{F,S}¹`, its `ω`-isotypic projection

`Φ_{F,S,ω}(f)(g) = ∫ h ∈ J_{F,S}¹, Φ̄_{F,S}(f)(h · ḡ) · ω(h)⁻¹ dμ(h)`.

We establish the following properties:
1. `Φ_{F,S}(f)` converges absolutely with a uniform lattice majorant on every compact subset of
   `GL₁(𝔸_{F,S})`, and defines a continuous `𝒪_{F,S}ˣ`-invariant function on `GL₁(𝔸_{F,S})`.
2. `Φ_{F,S,ω}(f)` is well-defined, continuous, and `𝒪_{F,S}ˣ`-invariant on `GL₁(𝔸_{F,S})`
   (and transforms by `ω` under `J_{F,S}¹` whenever `μ` is left-Haar).
3. For every continuous 1-parameter subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})` and every
   `f ∈ 𝓢(𝔸_{F,S})`, the directional derivatives `∂_γ Φ_{F,S}(f)(g)` and `∂_γ Φ_{F,S,ω}(f)(g)`
   exist at every `g ∈ GL₁(𝔸_{F,S})`, depend continuously on `g`, and satisfy

   `∂_γ Φ_{F,S}(f) = Φ_{F,S}(∂_γ f)` and `∂_γ Φ_{F,S,ω}(f) = Φ_{F,S,ω}(∂_γ f)`

   as continuous `𝒪_{F,S}ˣ`-invariant functions on `GL₁(𝔸_{F,S})`.

## Main definitions

* `NumberField.AdelicTheta.sTheta`: the `S`-local adelic theta function `Φ_{F,S}(f)(g)`.
* `NumberField.AdelicTheta.sThetaClass`: the continuous descent of `Φ_{F,S}(f)` to `J_{F,S}`.
* `NumberField.AdelicTheta.sThetaChar`: the `ω`-averaged `S`-local theta function `Φ_{F,S,ω}(f)(g)`
  for any finite Borel measure `μ` on `J_{F,S}¹` and continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`.
* `NumberField.AdelicTheta.sThetaCharHaar`: specialization of `sThetaChar` to the canonical
  normalized Haar probability measure `TauCeti.haarProb` on the compact group `J_{F,S}¹`.

## Main results

* `NumberField.AdelicTheta.exists_summable_bound_sTheta_on_isCompact`: uniform summable majorant on
  any compact subset `K ⊆ GL₁(𝔸_{F,S})`.
* `NumberField.AdelicTheta.summable_sTheta`, `NumberField.AdelicTheta.continuous_sTheta`,
  `NumberField.AdelicTheta.sTheta_sUnit_mul`: convergence, continuity, and `𝒪_{F,S}ˣ`-invariance.
* `NumberField.AdelicTheta.hasDerivAt_sTheta_oneParam`,
  `NumberField.AdelicTheta.tendsto_sTheta_dirDeriv`: directional differentiability and commutation
  `∂_γ Φ_{F,S}(f) = Φ_{F,S}(∂_γ f)`.
* `NumberField.AdelicTheta.continuous_sThetaChar`, `NumberField.AdelicTheta.sThetaChar_sUnit_mul`,
  `NumberField.AdelicTheta.sThetaChar_normOne_mul_of_isMulLeftInvariant`: continuity,
  `𝒪_{F,S}ˣ`-invariance, and `J_{F,S}¹`-equivariance of `Φ_{F,S,ω}(f)`.
* `NumberField.AdelicTheta.hasDerivAt_sThetaChar_oneParam`,
  `NumberField.AdelicTheta.tendsto_sThetaChar_dirDeriv`: directional differentiability and
  commutation `∂_γ Φ_{F,S,ω}(f) = Φ_{F,S,ω}(∂_γ f)`.
-/

public section

noncomputable section

open Filter IsDedekindDomain HeightOneSpectrum MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open NumberField.AdelicTheta.SUnitDecay (SAdeleRing SIdeleGroup SIdeleClassGroup sUnitEmbedding
  sUnitSubgroup sIdeleNorm)
open scoped NNReal Real SchwartzMap NumberField.AdelicTheta NumberField.AdelicTheta.SUnitDecay

namespace NumberField.AdelicTheta

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instDecidablePredIsReal instDecidablePredIsComplex

/-! ### Uniform lattice majorant for `S`-unit orbits on compact sets -/

section UniformBound

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- Uniform polynomial decay across all fibers of an `S`-local Schwartz–Bruhat function `f`:
for any exponent `k : ℕ`, there exists `C ≥ 0` such that `(1 + ‖y‖)^k * ‖f.fiber xf y‖ ≤ C`
for all `xf ∈ ∏_{v ∈ S} F_v` and `y ∈ mixedSpace F`. -/
theorem exists_uniform_fiber_decay (f : SSchwartzBruhat F S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (xf : SLocalFiniteAdeleRing F S) (y : mixedSpace F),
        (1 + ‖y‖) ^ k * ‖f.fiber xf y‖ ≤ C := by
  classical
  let s : Finset (𝓢(mixedSpace F, ℂ)) := f.finite_range_fiber.toFinset
  let M : ℝ := s.sup' (by
      refine ⟨f.fiber 0, f.finite_range_fiber.mem_toFinset.mpr ⟨0, rfl⟩⟩)
    (fun φ ↦ 2 ^ k * (Finset.Iic (k, 0)).sup
      (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ)
  refine ⟨max M 0, le_max_right _ _, fun xf y ↦ ?_⟩
  have hmem : f.fiber xf ∈ s := f.finite_range_fiber.mem_toFinset.mpr ⟨xf, rfl⟩
  have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    le_rfl le_rfl (f.fiber xf) y
  rw [norm_iteratedFDeriv_zero] at hdec
  have hle : 2 ^ k * (Finset.Iic (k, 0)).sup
      (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) (f.fiber xf) ≤ M :=
    Finset.le_sup' (fun φ ↦ 2 ^ k * (Finset.Iic (k, 0)).sup
      (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ) hmem
  exact hdec.trans (hle.trans (le_max_left _ _))

/-- Helper: `‖algebraMap F (v.adicCompletion F) a‖ = FinitePlace.mk v a`. -/
private lemma norm_algebraMap_adicCompletion_eq (v : HeightOneSpectrum (𝓞 F)) (a : F) :
    ‖algebraMap F (v.adicCompletion F) a‖ = FinitePlace.mk v a := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, ← FinitePlace.norm_embedding]
  congr 1

/-- **Uniform summable majorant on compact sets**: for every `f ∈ 𝓢(𝔸_{F,S})` and every compact
subset `K ⊆ GL₁(𝔸_{F,S})`, there exists a summable nonnegative function `b : 𝒪_{F,S}ˣ → ℝ` such
that `‖f(u · g)‖ ≤ b u` for all `u ∈ 𝒪_{F,S}ˣ` and all `g ∈ K`. -/
theorem exists_summable_bound_sTheta_on_isCompact (f : SSchwartzBruhat F S)
    {K : Set (SIdeleGroup F S)} (hK : IsCompact K) :
    ∃ b : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ,
      Summable b ∧ ∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F),
        ∀ g ∈ K,
          ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ ≤ b u := by
  classical
  -- Step 1: Finite-place support bound `R_f v` for `f`.
  obtain ⟨Rf, hRf0, hRf⟩ := f.exists_bound_fin_support
  -- Step 2: Uniform upper bound `M_v` on `‖(g⁻¹)_v‖` for `g ∈ K`, and `B_K` on `‖(g_∞)⁻¹‖`.
  have hMv (v : S) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ g ∈ K, ‖(sIdeleFinCoord v g⁻¹ : v.1.adicCompletion F)‖ ≤ M := by
    have himg : IsCompact
        ((fun g : SIdeleGroup F S ↦ ‖(sIdeleFinCoord v g⁻¹ : v.1.adicCompletion F)‖) '' K) :=
      hK.image (continuous_norm.comp
        (Units.continuous_val.comp ((continuous_sIdeleFinCoord v).comp continuous_inv)))
    obtain ⟨M, hM⟩ := himg.bddAbove
    exact ⟨max M 0, le_max_right _ _, fun g hg ↦
      (hM ⟨g, hg, rfl⟩).trans (le_max_left _ _)⟩
  choose Mv hMv0 hMv_le using hMv
  obtain ⟨BK, hBK0, hBK_le⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ g ∈ K, ‖(sIdeleMixed g⁻¹ : mixedSpace F)‖ ≤ B := by
    have himg : IsCompact
        ((fun g : SIdeleGroup F S ↦ ‖(sIdeleMixed g⁻¹ : mixedSpace F)‖) '' K) :=
      hK.image (continuous_norm.comp
        (Units.continuous_val.comp (continuous_sIdeleMixed.comp continuous_inv)))
    obtain ⟨B, hB⟩ := himg.bddAbove
    exact ⟨max B 0, le_max_right _ _, fun g hg ↦
      (hB ⟨g, hg, rfl⟩).trans (le_max_left _ _)⟩
  -- Step 3: Clear denominators at all places in `S` simultaneously with a single `d ∈ 𝓞 F \ {0}`.
  let T : Finset (FinitePlace F) := S.image FinitePlace.mk
  let Rbound : FinitePlace F → ℝ := fun w ↦
    if hw : w.maximalIdeal ∈ S then Rf ⟨w.maximalIdeal, hw⟩ * Mv ⟨w.maximalIdeal, hw⟩ else 0
  have hRbound0 : ∀ w ∈ T, 0 ≤ Rbound w := fun w _ ↦ by
    by_cases hw : w.maximalIdeal ∈ S
    · simp only [Rbound, hw, ↓reduceDIte]
      exact mul_nonneg (hRf0 _) (hMv0 _)
    · simp [Rbound, hw]
  obtain ⟨d, hd0, hd_le⟩ := FinitePlace.exists_ne_zero_forall_mul_apply_le T hRbound0
  have hd_F0 : (d : F) ≠ 0 := by
    intro h0
    exact hd0 (Subtype.ext h0)
  -- Step 4: Whenever `f(u * g) ≠ 0` for `g ∈ K`, the product `d * u` lies in `𝓞 F`!
  have hdu_int : ∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F), ∀ g ∈ K,
      f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) ≠ 0 →
      ∃ a : 𝓞 F, (a : F) = (d : F) * ((u : Fˣ) : F) := by
    intro u g hg hne
    have hval_le : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((d : F) * ((u : Fˣ) : F)) ≤ 1 := by
      intro v
      by_cases hv : v ∈ S
      · rw [← FinitePlace.mk_apply_le_one_iff, map_mul]
        have hfp : FinitePlace.mk v ((u : Fˣ) : F) ≤ Rf ⟨v, hv⟩ * Mv ⟨v, hv⟩ := by
          have h1 : ‖(((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S).2
              ⟨v, hv⟩)‖ ≤ Rf ⟨v, hv⟩ := hRf _ hne ⟨v, hv⟩
          have hprod :
              (((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S).2 ⟨v, hv⟩) *
              (sIdeleFinCoord ⟨v, hv⟩ g⁻¹ : v.adicCompletion F) =
              algebraMap F (v.adicCompletion F) ((u : Fˣ) : F) := by
            have hcoord : (((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S).2
                ⟨v, hv⟩) = (sIdeleFinCoord ⟨v, hv⟩ (sUnitEmbedding (S := S) u) :
                  v.adicCompletion F) * (sIdeleFinCoord ⟨v, hv⟩ g : v.adicCompletion F) := by
              rw [← Units.val_mul, ← map_mul, coe_sIdeleFinCoord]
            have hgmul : (sIdeleFinCoord ⟨v, hv⟩ g : v.adicCompletion F) *
                (sIdeleFinCoord ⟨v, hv⟩ g⁻¹ : v.adicCompletion F) = 1 := by
              rw [map_inv, Units.mul_inv]
            rw [hcoord, mul_assoc, hgmul, mul_one, coe_sIdeleFinCoord_sUnitEmbedding]
          rw [← norm_algebraMap_adicCompletion_eq, ← hprod]
          exact (norm_mul_le _ _).trans (mul_le_mul h1 (hMv_le ⟨v, hv⟩ g hg)
            (norm_nonneg _) (hRf0 ⟨v, hv⟩))
        have hdv : FinitePlace.mk v (d : F) * Rbound (FinitePlace.mk v) ≤ 1 :=
          hd_le (FinitePlace.mk v) (Finset.mem_image_of_mem FinitePlace.mk hv)
        have hRb : Rbound (FinitePlace.mk v) = Rf ⟨v, hv⟩ * Mv ⟨v, hv⟩ := by
          have hm : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
          simp only [Rbound, hm, hv, ↓reduceDIte]
        rw [hRb] at hdv
        exact (mul_le_mul_of_nonneg_left hfp (apply_nonneg _ _)).trans hdv
      · rw [map_mul, u.property v hv, mul_one]
        exact v.valuation_le_one d
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hval_le
  -- Step 5: Uniform Archimedean lower bound on `1 + ‖toMixedSpace (u * g)‖` in terms of `d * u`.
  let k : ℕ := Module.finrank ℤ (mixedEmbedding.integerLattice F) + 1
  obtain ⟨Cf, hCf0, hCf⟩ := exists_uniform_fiber_decay f k
  let C1 : ℝ := max 1 (‖mixedEmbedding F (d : F)‖ * BK)
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmixed_bound : ∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F), ∀ g ∈ K,
      1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖ ≤
        C1 * (1 + ‖toMixedSpace
          ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖) := by
    intro u g hg
    have hprod : mixedEmbedding F ((d : F) * ((u : Fˣ) : F)) =
        mixedEmbedding F (d : F) *
          (toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) *
            (sIdeleMixed g⁻¹ : mixedSpace F)) := by
      have hinv :
          toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) *
          (sIdeleMixed g⁻¹ : mixedSpace F) = mixedEmbedding F ((u : Fˣ) : F) := by
        have hgg : toMixedSpace (g : SAdeleRing F S) * (sIdeleMixed g⁻¹ : mixedSpace F) = 1 := by
          rw [← coe_sIdeleMixed g, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
            Units.val_one]
        rw [Units.val_mul, toMixedSpace_mul, mul_assoc, hgg, mul_one,
          coe_sUnitEmbedding_eq_sAdeleDiag, toMixedSpace_sAdeleDiag]
      rw [hinv, map_mul]
    have hnorm : ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖ ≤
        (‖mixedEmbedding F (d : F)‖ * BK) *
          ‖toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ := by
      rw [hprod]
      calc ‖mixedEmbedding F (d : F) *
              (toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) *
                (sIdeleMixed g⁻¹ : mixedSpace F))‖
          ≤ ‖mixedEmbedding F (d : F)‖ *
              ‖toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) *
                (sIdeleMixed g⁻¹ : mixedSpace F)‖ := norm_mul_le _ _
        _ ≤ ‖mixedEmbedding F (d : F)‖ *
              (‖toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ *
                ‖(sIdeleMixed g⁻¹ : mixedSpace F)‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖mixedEmbedding F (d : F)‖ *
              (‖toMixedSpace
                ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ * BK) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hBK_le g hg) (norm_nonneg _)) (norm_nonneg _)
        _ = (‖mixedEmbedding F (d : F)‖ * BK) *
              ‖toMixedSpace
                ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ := by
            ring
    have hC1_1 : (1 : ℝ) ≤ C1 := le_max_left _ _
    have hC1_2 : ‖mixedEmbedding F (d : F)‖ * BK ≤ C1 := le_max_right _ _
    calc 1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖
        ≤ C1 * 1 + C1 *
            ‖toMixedSpace
              ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ := by
          gcongr
          · linarith
          · exact hnorm.trans (mul_le_mul_of_nonneg_right hC1_2 (norm_nonneg _))
      _ = C1 * (1 + ‖toMixedSpace
            ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖) := by ring
  -- Step 6: Define the lattice majorant `b u` and verify summability via
  -- `ZLattice.summable_one_add_norm_pow_inv`.
  let P : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    {u | mixedEmbedding F ((d : F) * ((u : Fˣ) : F)) ∈ mixedEmbedding.integerLattice F}
  let g_lat : mixedEmbedding.integerLattice F → ℝ := fun ℓ ↦
    (Cf * C1 ^ k) * ((1 + ‖(ℓ : mixedSpace F)‖) ^ k)⁻¹
  let b : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ :=
    P.indicator fun u ↦
      (Cf * C1 ^ k) * ((1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖) ^ k)⁻¹
  refine ⟨b, ?_, ?_⟩
  · -- Summability of `b`: push forward along the injective map `u ↦ mixedEmbedding F (d * u)`
    -- into `mixedEmbedding.integerLattice F`.
    have hlat : Summable g_lat :=
      (ZLattice.summable_one_add_norm_pow_inv (mixedEmbedding.integerLattice F)
        (Nat.lt_succ_self _)).mul_left (Cf * C1 ^ k)
    let ι : P → mixedEmbedding.integerLattice F :=
      fun u ↦ ⟨mixedEmbedding F ((d : F) * ((u.1 : Fˣ) : F)), u.2⟩
    have hι_inj : Function.Injective ι := by
      intro u₁ u₂ h
      have h1 : mixedEmbedding F ((d : F) * ((u₁.1 : Fˣ) : F)) =
          mixedEmbedding F ((d : F) * ((u₂.1 : Fˣ) : F)) := congrArg Subtype.val h
      have h2 : (d : F) * ((u₁.1 : Fˣ) : F) = (d : F) * ((u₂.1 : Fˣ) : F) :=
        mixedEmbedding_injective F h1
      have h3 : ((u₁.1 : Fˣ) : F) = ((u₂.1 : Fˣ) : F) := mul_left_cancel₀ hd_F0 h2
      exact Subtype.ext (Subtype.ext (Units.ext h3))
    have hsub : Summable (g_lat ∘ ι) := hlat.comp_injective hι_inj
    exact (summable_subtype_iff_indicator (s := P)).mp hsub
  · -- Pointwise dominance `‖f(u * g)‖ ≤ b u` for all `g ∈ K`.
    intro u g hg
    by_cases h0 : f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) = 0
    · rw [h0, norm_zero]
      by_cases hu : u ∈ P
      · simp only [b, Set.indicator_of_mem hu]
        positivity
      · simp [b, Set.indicator_of_notMem hu]
    · obtain ⟨a, ha⟩ := hdu_int u g hg h0
      have hmem : u ∈ P := ⟨a, by simp [ha]⟩
      simp only [b, Set.indicator_of_mem hmem]
      set y : mixedSpace F :=
        toMixedSpace ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)
      have hdu_pos : 0 < (1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖) ^ k := by positivity
      have hpow : (1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖) ^ k ≤
          C1 ^ k * (1 + ‖y‖) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hmixed_bound u g hg) k
      have hdec : (1 + ‖y‖) ^ k *
          ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ ≤ Cf := by
        rw [SSchwartzBruhat.apply_eq_fiber]
        exact hCf _ y
      rw [← div_eq_mul_inv, le_div_iff₀ hdu_pos]
      calc ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ *
              (1 + ‖mixedEmbedding F ((d : F) * ((u : Fˣ) : F))‖) ^ k
          ≤ ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ *
              (C1 ^ k * (1 + ‖y‖) ^ k) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = C1 ^ k * ((1 + ‖y‖) ^ k *
              ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖) := by ring
        _ ≤ C1 ^ k * Cf := mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = Cf * C1 ^ k := mul_comm _ _

end UniformBound

/-! ### Helper: continuity of positive-real parametrization `s ↦ γ(posRealToNNRealUnits s hs)` -/

section PosRealCurve

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- Totalized positive-real parametrization of a continuous 1-parameter subgroup `γ`, equal to
`γ(posRealToNNRealUnits s hs)` for `s > 0` and `1` for `s ≤ 0`. -/
def oneParamReal (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (s : ℝ) : SIdeleGroup F S :=
  if hs : 0 < s then γ (posRealToNNRealUnits s hs) else 1

theorem oneParamReal_pos (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) {s : ℝ} (hs : 0 < s) :
    oneParamReal γ s = γ (posRealToNNRealUnits s hs) := by
  simp [oneParamReal, hs]

@[simp]
theorem oneParamReal_one (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) :
    oneParamReal γ 1 = 1 := by
  rw [oneParamReal_pos γ zero_lt_one, posRealToNNRealUnits_one, map_one]

/-- On `(0, ∞)`, `oneParamReal γ` agrees with `γ ∘ mulRealEquivNNRealUnits ∘ ofAdd ∘ Real.log`
and is therefore continuous on `Set.Ioi 0`. -/
theorem continuousOn_oneParamReal (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) :
    ContinuousOn (oneParamReal γ) (Set.Ioi (0 : ℝ)) := by
  let ψ : ℝ → SIdeleGroup F S :=
    fun s ↦ γ (mulRealEquivNNRealUnits (Multiplicative.ofAdd (Real.log s)))
  have hcont : ContinuousOn ψ (Set.Ioi (0 : ℝ)) := by
    have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono fun s (hs : 0 < s) ↦ hs.ne'
    exact (γ.continuous.comp mulRealEquivNNRealUnits.continuous).comp_continuousOn hlog
  refine hcont.congr fun s (hs : 0 < s) ↦ ?_
  rw [oneParamReal_pos γ hs]
  congr 1
  apply Units.ext
  apply NNReal.eq
  rw [coe_posRealToNNRealUnits]
  simpa [coe_mulRealEquivNNRealUnits] using (Real.exp_log hs).symm

/-- For `0 < a ≤ c`, the image of `[a, c]` under `s ↦ oneParamReal γ s * g` is compact. -/
theorem isCompact_oneParamReal_mul_Icc (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (g : SIdeleGroup F S) {a c : ℝ} (ha : 0 < a) :
    IsCompact ((fun s : ℝ ↦ oneParamReal γ s * g) '' Set.Icc a c) := by
  have hsub : Set.Icc a c ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le ha hs.1
  have hcont : ContinuousOn (fun s : ℝ ↦ oneParamReal γ s * g) (Set.Icc a c) :=
    ((continuousOn_oneParamReal γ).mono hsub).mul continuousOn_const
  exact isCompact_Icc.image_of_continuousOn hcont

/-- Helper: if `s ↦ φ(oneParamReal γ s)` has derivative `v` at `1`, then the difference quotient
`((t : ℝ) - 1)⁻¹ • (φ(γ t) - φ(1))` converges to `v` as `t → 1` in `ℝ>0 \ {1}`. -/
private lemma tendsto_dirDeriv_of_hasDerivAt_oneParamReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (φ : SIdeleGroup F S → E) (v : E)
    (hderiv : HasDerivAt (fun s : ℝ ↦ φ (oneParamReal γ s)) v 1) :
    Tendsto (fun t : ℝ≥0ˣ ↦ (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (φ (γ t) - φ 1))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 v) := by
  have hslope := hderiv.tendsto_slope_zero
  have hmap : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) :=
        (NNReal.continuous_coe.comp Units.continuous_val).sub continuous_const
      have h0 : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) (𝓝 (1 : ℝ≥0ˣ)) (𝓝 (0 : ℝ)) := by
        simpa using hc.continuousAt (x := (1 : ℝ≥0ˣ)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht h0
      exact ht (Units.ext (NNReal.eq (sub_eq_zero.mp h0)))
  refine (hslope.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have htpos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hteq : posRealToNNRealUnits (((t : ℝ≥0) : ℝ)) htpos = t :=
    Units.ext (NNReal.eq (coe_posRealToNNRealUnits (((t : ℝ≥0) : ℝ)) htpos))
  simp only [Function.comp_apply, add_sub_cancel, oneParamReal_pos γ htpos, hteq,
    oneParamReal_one]

end PosRealCurve

/-! ### The `S`-local adelic `θ`-function `Φ_{F,S}(f)` and its directional derivative -/

section SThetaDef

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **The `S`-local adelic `θ`-function `Φ_{F,S}(f)`** associated to an `S`-local Schwartz–Bruhat
function `f ∈ 𝓢(𝔸_{F,S})`:
`Φ_{F,S}(f)(g) = ∑' u : 𝒪_{F,S}ˣ, f(u · g)`. -/
def sTheta (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) : ℂ :=
  ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
    f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)

theorem sTheta_def (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    sTheta f g = ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) :=
  (rfl)

/-- Absolute convergence of the `S`-local theta series `Φ_{F,S}(f)(g)`. -/
theorem summable_norm_sTheta (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Summable fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      ‖f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)‖ := by
  obtain ⟨b, hb, hle⟩ := exists_summable_bound_sTheta_on_isCompact f isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ hle u g rfl) hb

/-- Convergence of the `S`-local theta series `Φ_{F,S}(f)(g)`. -/
theorem summable_sTheta (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Summable fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) :=
  (summable_norm_sTheta f g).of_norm

/-- Left `𝒪_{F,S}ˣ`-invariance of `Φ_{F,S}(f)`: `Φ_{F,S}(f)(v · g) = Φ_{F,S}(f)(g)`. -/
@[simp]
theorem sTheta_sUnit_mul (f : SSchwartzBruhat F S)
    (v : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sTheta f (sUnitEmbedding (S := S) v * g) = sTheta f g := by
  simp only [sTheta_def]
  have heq : (fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      f ((sUnitEmbedding (S := S) u * (sUnitEmbedding (S := S) v * g) : SIdeleGroup F S) :
        SAdeleRing F S)) =
      fun u ↦ f ((sUnitEmbedding (S := S) (u * v) * g : SIdeleGroup F S) : SAdeleRing F S) := by
    funext u
    rw [map_mul, mul_assoc]
  rw [heq]
  exact (Equiv.mulRight v).tsum_eq
    (fun u ↦ f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S))

/-- Continuity of `Φ_{F,S}(f)` on `GL₁(𝔸_{F,S})`. -/
@[continuity, fun_prop]
theorem continuous_sTheta (f : SSchwartzBruhat F S) : Continuous (sTheta f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨b, hb, hle⟩ := exists_summable_bound_sTheta_on_isCompact f hK_comp
  have hcontOn : ContinuousOn (sTheta f) K := by
    refine continuousOn_tsum (u := b) (fun u ↦ ?_) hb (fun u g hg ↦ hle u g hg)
    have hc : Continuous fun g : SIdeleGroup F S ↦
        f ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) :=
      f.continuous.comp (Units.continuous_val.comp (continuous_const.mul continuous_id))
    exact hc.continuousOn
  exact hcontOn.continuousAt hK_nhds

/-- Descent of `Φ_{F,S}(f)` to the `S`-idele class group `J_{F,S} = GL₁(𝔸_{F,S}) / 𝒪_{F,S}ˣ`. -/
def sThetaClass (f : SSchwartzBruhat F S) : SIdeleClassGroup F S → ℂ :=
  Quotient.lift (sTheta f) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ sUnitSubgroup F S :=
      (QuotientGroup.leftRel_apply (s := sUnitSubgroup F S)).mp hrel
    rcases mem_sUnitSubgroup_iff.mp hmem with ⟨v, hv⟩
    have hg₂ : g₂ = sUnitEmbedding (S := S) v * g₁ := by
      calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        _ = g₁ * sUnitEmbedding (S := S) v := by rw [hv]
        _ = sUnitEmbedding (S := S) v * g₁ := mul_comm _ _
    rw [hg₂, sTheta_sUnit_mul]

@[simp]
theorem sThetaClass_mk (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    sThetaClass f (g : SIdeleClassGroup F S) = sTheta f g :=
  (rfl)

/-- `sThetaClass f` is continuous on the `S`-idele class group `J_{F,S}`. -/
@[continuity, fun_prop]
theorem continuous_sThetaClass (f : SSchwartzBruhat F S) : Continuous (sThetaClass f) :=
  (QuotientGroup.isQuotientMap_mk (sUnitSubgroup F S)).continuous_iff.mpr (continuous_sTheta f)

/-- Directional differentiability of `Φ_{F,S}(f)` at any `t > 0`: for every continuous
1-parameter subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, `f ∈ 𝓢(𝔸_{F,S})`, `g ∈ GL₁(𝔸_{F,S})`, and
`t > 0`, the function `s ↦ Φ_{F,S}(f)(γ(s)g)` has derivative `t⁻¹ • Φ_{F,S}(∂_γ f)(γ(t)g)` at
`t`. -/
theorem hasDerivAt_sTheta_oneParam_pos (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ sTheta f (oneParamReal γ s * g))
      ((t⁻¹ : ℝ) • sTheta (sSchwartzDirDerivCLM γ f) (oneParamReal γ t * g)) t := by
  let a : ℝ := t / 2
  let c : ℝ := 2 * t
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have htc : t < c := lt_two_mul_self ht
  let K : Set (SIdeleGroup F S) := (fun s : ℝ ↦ oneParamReal γ s * g) '' Set.Icc a c
  have hK : IsCompact K := isCompact_oneParamReal_mul_Icc γ g ha
  obtain ⟨b, hb, hle⟩ := exists_summable_bound_sTheta_on_isCompact (sSchwartzDirDerivCLM γ f) hK
  let term : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ → ℂ := fun u s ↦
    f ((sUnitEmbedding (S := S) u * (oneParamReal γ s * g) : SIdeleGroup F S) : SAdeleRing F S)
  let term' : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ → ℂ := fun u s ↦
    (s⁻¹ : ℝ) • sSchwartzDirDerivCLM γ f
      ((sUnitEmbedding (S := S) u * (oneParamReal γ s * g) : SIdeleGroup F S) : SAdeleRing F S)
  have hderiv : HasDerivAt (fun s : ℝ ↦ ∑' u, term u s) (∑' u, term' u t) t := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun u ↦ a⁻¹ * b u)
      (hb.mul_left a⁻¹) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨hat, htc⟩ ?_ ⟨hat, htc⟩
    · intro u y hy
      have hypos : 0 < y := lt_trans ha hy.1
      have h1 := hasDerivAt_sSchwartz_oneParam_pos γ f
        ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S) hypos
      have heq : (fun s : ℝ ↦ term u s) =ᶠ[𝓝 y]
          (fun s : ℝ ↦ if hs : 0 < s then
            f ((γ (posRealToNNRealUnits s hs) : SAdeleRing F S) *
              ((sUnitEmbedding (S := S) u * g : SIdeleGroup F S) : SAdeleRing F S)) else 0) := by
        filter_upwards [Ioi_mem_nhds hypos] with s hs
        have hs' : 0 < s := hs
        simp only [term, oneParamReal_pos γ hs', hs', ↓reduceDIte]
        congr 1
        rw [← Units.val_mul, mul_left_comm]
      refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
      simp only [term', oneParamReal_pos γ hypos]
      congr 2
      rw [← Units.val_mul, mul_left_comm]
    · intro u y hy
      have hypos : 0 < y := lt_trans ha hy.1
      have hy_mem : oneParamReal γ y * g ∈ K := ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩
      rw [show term' u y = (y⁻¹ : ℝ) • sSchwartzDirDerivCLM γ f
          ((sUnitEmbedding (S := S) u * (oneParamReal γ y * g) : SIdeleGroup F S) :
            SAdeleRing F S) from
        rfl, _root_.norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos]
      have hinv : y⁻¹ ≤ a⁻¹ := inv_anti₀ ha hy.1.le
      exact mul_le_mul hinv (hle u _ hy_mem) (norm_nonneg _) (inv_nonneg.mpr ha.le)
    · exact summable_sTheta f (oneParamReal γ t * g)
  refine hderiv.congr_deriv ?_
  have hsum := (summable_sTheta (sSchwartzDirDerivCLM γ f) (oneParamReal γ t * g)).hasSum
  exact (hsum.const_smul (t⁻¹ : ℝ)).tsum_eq

/-- Directional differentiability of `Φ_{F,S}(f)` at `t = 1`: for every continuous 1-parameter
subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, `f ∈ 𝓢(𝔸_{F,S})`, and `g ∈ GL₁(𝔸_{F,S})`,
`s ↦ Φ_{F,S}(f)(γ(s)g)` is differentiable at `s = 1` with derivative `Φ_{F,S}(∂_γ f)(g)`. -/
theorem hasDerivAt_sTheta_oneParam (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    HasDerivAt (fun s : ℝ ↦ sTheta f (oneParamReal γ s * g))
      (sTheta (sSchwartzDirDerivCLM γ f) g) 1 := by
  simpa using hasDerivAt_sTheta_oneParam_pos γ f g zero_lt_one

/-- Directional derivative commutation `∂_γ Φ_{F,S}(f) = Φ_{F,S}(∂_γ f)`: for every
`f ∈ 𝓢(𝔸_{F,S})` and `g ∈ GL₁(𝔸_{F,S})`,
`lim_{t → 1} (Φ_{F,S}(f)(γ(t)g) - Φ_{F,S}(f)(g)) / (t - 1) = Φ_{F,S}(∂_γ f)(g)`. -/
theorem tendsto_sTheta_dirDeriv (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Tendsto (fun t : ℝ≥0ˣ ↦ (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sTheta f (γ t * g) - sTheta f g))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sTheta (sSchwartzDirDerivCLM γ f) g)) := by
  simpa using tendsto_dirDeriv_of_hasDerivAt_oneParamReal γ (fun h ↦ sTheta f (h * g))
    (sTheta (sSchwartzDirDerivCLM γ f) g) (hasDerivAt_sTheta_oneParam γ f g)

end SThetaDef

/-! ### The character-averaged `S`-local adelic `θ`-function `Φ_{F,S,ω}(f)` -/

section SThetaCharDef

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **The `ω`-averaged `S`-local adelic `θ`-function `Φ_{F,S,ω}(f)`** on `GL₁(𝔸_{F,S})` with
respect to a continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ` and a finite Borel measure `μ` on the
compact group `J_{F,S}¹`:
`Φ_{F,S,ω}(f)(g) = ∫ h ∈ J_{F,S}¹, Φ̄_{F,S}(f)(h · ḡ) · ω(h)⁻¹ dμ(h)`. -/
def sThetaChar [MeasurableSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S))
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) : ℂ :=
  ∫ h : sIdeleClassNormOne F S,
    sThetaClass f ((h : SIdeleClassGroup F S) * (g : SIdeleClassGroup F S)) *
      (((ω h)⁻¹ : ℂˣ) : ℂ) ∂μ

/-- Canonical specialization of `sThetaChar` to the normalized Haar probability measure
`TauCeti.haarProb` on the compact group `J_{F,S}¹`. -/
def sThetaCharHaar [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) : ℂ :=
  sThetaChar (TauCeti.haarProb (sIdeleClassNormOne F S)) ω f g

theorem sThetaCharHaar_def [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    sThetaCharHaar ω f g = sThetaChar (TauCeti.haarProb (sIdeleClassNormOne F S)) ω f g :=
  (rfl)

theorem sThetaCharHaar_eq [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) :
    sThetaCharHaar ω f = sThetaChar (TauCeti.haarProb (sIdeleClassNormOne F S)) ω f :=
  (rfl)

theorem sThetaChar_def [MeasurableSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S))
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    sThetaChar μ ω f g = ∫ h : sIdeleClassNormOne F S,
      sThetaClass f ((h : SIdeleClassGroup F S) * (g : SIdeleClassGroup F S)) *
        (((ω h)⁻¹ : ℂˣ) : ℂ) ∂μ :=
  (rfl)

/-- Left `𝒪_{F,S}ˣ`-invariance of `Φ_{F,S,ω}(f)`. -/
@[simp]
theorem sThetaChar_sUnit_mul [MeasurableSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S))
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S)
    (v : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sThetaChar μ ω f (sUnitEmbedding (S := S) v * g) = sThetaChar μ ω f g := by
  simp only [sThetaChar_def]
  congr 1
  funext h
  have hv_mem : sUnitEmbedding (S := S) v ∈ sUnitSubgroup F S := mem_sUnitSubgroup_iff.mpr ⟨v, rfl⟩
  have hmk : ((sUnitEmbedding (S := S) v * g : SIdeleGroup F S) : SIdeleClassGroup F S) =
      (g : SIdeleClassGroup F S) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hv_mem, one_mul]
  rw [hmk]

/-- Transformation law under `J_{F,S}¹` when `μ` is left-translation invariant (e.g. Haar measure):
for any `k ∈ J_{F,S}¹` and `g ∈ GL₁(𝔸_{F,S})` with `k = ḡ₁`,
`Φ_{F,S,ω}(f)(g₁ · g) = ω(k) · Φ_{F,S,ω}(f)(g)`. -/
theorem sThetaChar_normOne_mul_of_isMulLeftInvariant [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [μ.IsMulLeftInvariant]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SSchwartzBruhat F S) (g₁ g : SIdeleGroup F S)
    (hg₁ : sIdeleNorm g₁ = 1) :
    sThetaChar μ ω f (g₁ * g) =
      ((ω ⟨(g₁ : SIdeleClassGroup F S),
        mem_sIdeleClassNormOne_iff.mpr (by rw [sIdeleClassNorm_mk, hg₁])⟩ : ℂˣ) : ℂ) *
      sThetaChar μ ω f g := by
  have hk_mem : (g₁ : SIdeleClassGroup F S) ∈ sIdeleClassNormOne F S :=
    mem_sIdeleClassNormOne_iff.mpr (by rw [sIdeleClassNorm_mk, hg₁])
  let k : sIdeleClassNormOne F S := ⟨(g₁ : SIdeleClassGroup F S), hk_mem⟩
  simp only [sThetaChar_def, ← integral_const_mul]
  have hstep :
      (∫ h : sIdeleClassNormOne F S,
        sThetaClass f ((h : SIdeleClassGroup F S) *
            ((g₁ * g : SIdeleGroup F S) : SIdeleClassGroup F S)) *
          (((ω h)⁻¹ : ℂˣ) : ℂ) ∂μ) =
      ∫ h : sIdeleClassNormOne F S,
        sThetaClass f (((k * h : sIdeleClassNormOne F S) : SIdeleClassGroup F S) *
          (g : SIdeleClassGroup F S)) *
          (((ω h)⁻¹ : ℂˣ) : ℂ) ∂μ := by
    congr 1
    funext h
    rw [QuotientGroup.mk_mul, Subgroup.coe_mul, mul_assoc,
      mul_left_comm (h : SIdeleClassGroup F S)]
  rw [hstep]
  have hsub := integral_mul_left_eq_self
    (fun h' : sIdeleClassNormOne F S ↦
      ((ω k : ℂˣ) : ℂ) * (sThetaClass f ((h' : SIdeleClassGroup F S) * (g : SIdeleClassGroup F S)) *
        (((ω h')⁻¹ : ℂˣ) : ℂ)))
    (μ := μ) k
  rw [← hsub]
  congr 1
  funext h
  have hω : ((ω k : ℂˣ) : ℂ) * (((ω (k * h))⁻¹ : ℂˣ) : ℂ) = (((ω h)⁻¹ : ℂˣ) : ℂ) := by
    have hunit : ω k * (ω (k * h))⁻¹ = (ω h)⁻¹ := by
      rw [map_mul, mul_inv_rev, mul_comm (ω h)⁻¹ (ω k)⁻¹, mul_inv_cancel_left]
    rw [← Units.val_mul, hunit]
  calc sThetaClass f (((k * h : sIdeleClassNormOne F S) : SIdeleClassGroup F S) *
          (g : SIdeleClassGroup F S)) * (((ω h)⁻¹ : ℂˣ) : ℂ)
      = sThetaClass f (((k * h : sIdeleClassNormOne F S) : SIdeleClassGroup F S) *
          (g : SIdeleClassGroup F S)) * (((ω k : ℂˣ) : ℂ) * (((ω (k * h))⁻¹ : ℂˣ) : ℂ)) := by
        rw [hω]
    _ = ((ω k : ℂˣ) : ℂ) * (sThetaClass f
          (((k * h : sIdeleClassNormOne F S) : SIdeleClassGroup F S) *
            (g : SIdeleClassGroup F S)) * (((ω (k * h))⁻¹ : ℂˣ) : ℂ)) := by ring

/-- Joint continuity of the integrand `(g, h) ↦ Φ̄_{F,S}(f)(h · ḡ) · ω(h)⁻¹`. -/
private lemma continuous_sThetaChar_integrand
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (f : SSchwartzBruhat F S) :
    Continuous (fun p : SIdeleGroup F S × sIdeleClassNormOne F S ↦
      sThetaClass f ((p.2 : SIdeleClassGroup F S) * (p.1 : SIdeleClassGroup F S)) *
        (((ω p.2)⁻¹ : ℂˣ) : ℂ)) := by
  have h1 : Continuous (fun p : SIdeleGroup F S × sIdeleClassNormOne F S ↦
      sThetaClass f ((p.2 : SIdeleClassGroup F S) * (p.1 : SIdeleClassGroup F S))) :=
    (continuous_sThetaClass f).comp
      ((continuous_subtype_val.comp continuous_snd).mul
        ((QuotientGroup.continuous_mk).comp continuous_fst))
  have h2 : Continuous (fun p : SIdeleGroup F S × sIdeleClassNormOne F S ↦
      (((ω p.2)⁻¹ : ℂˣ) : ℂ)) :=
    Units.continuous_val.comp (continuous_inv.comp (ω.continuous.comp continuous_snd))
  exact h1.mul h2

/-- Continuity of `Φ_{F,S,ω}(f)`: for any finite Borel measure `μ` on `J_{F,S}¹`,
`Φ_{F,S,ω}(f)` is continuous on `GL₁(𝔸_{F,S})`. -/
@[continuity, fun_prop]
theorem continuous_sThetaChar [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (f : SSchwartzBruhat F S) :
    Continuous (sThetaChar μ ω f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  have hcont_joint := continuous_sThetaChar_integrand ω f
  have hprod_comp : IsCompact (K ×ˢ (Set.univ : Set (sIdeleClassNormOne F S))) :=
    hK_comp.prod isCompact_univ
  obtain ⟨M, hM⟩ := (hprod_comp.image (continuous_norm.comp hcont_joint)).bddAbove
  refine continuousAt_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun g ↦
      (hcont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hK_nhds] with g hg
    refine ae_of_all _ fun h ↦ ?_
    exact (hM ⟨(g, h), ⟨hg, Set.mem_univ h⟩, rfl⟩).trans (le_max_left _ _)
  · refine ae_of_all _ fun h ↦
      (hcont_joint.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Uniform bound on the `s`-derivative of the `Φ_{F,S,ω}` integrand over `(a, c) × J_{F,S}¹`. -/
private lemma exists_bound_sThetaChar_deriv
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) {a c : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ (h : sIdeleClassNormOne F S) (s : ℝ), s ∈ Set.Ioo a c →
      ‖(s⁻¹ : ℝ) • (sThetaClass (sSchwartzDirDerivCLM γ f)
        ((h : SIdeleClassGroup F S) * ((oneParamReal γ s * g : SIdeleGroup F S) :
          SIdeleClassGroup F S)) * (((ω h)⁻¹ : ℂˣ) : ℂ))‖ ≤ C := by
  let K : Set (SIdeleGroup F S) := (fun s : ℝ ↦ oneParamReal γ s * g) '' Set.Icc a c
  have hK : IsCompact K := isCompact_oneParamReal_mul_Icc γ g ha
  have hcont_df := continuous_sThetaChar_integrand ω (sSchwartzDirDerivCLM γ f)
  have hprod_comp : IsCompact (K ×ˢ (Set.univ : Set (sIdeleClassNormOne F S))) :=
    hK.prod isCompact_univ
  obtain ⟨M, hM⟩ := (hprod_comp.image (continuous_norm.comp hcont_df)).bddAbove
  refine ⟨a⁻¹ * max M 0, fun h s hs ↦ ?_⟩
  have hspos : 0 < s := lt_trans ha hs.1
  have hmemK : oneParamReal γ s * g ∈ K := ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hboundM : ‖sThetaClass (sSchwartzDirDerivCLM γ f)
      ((h : SIdeleClassGroup F S) *
        ((oneParamReal γ s * g : SIdeleGroup F S) : SIdeleClassGroup F S)) *
      (((ω h)⁻¹ : ℂˣ) : ℂ)‖ ≤ max M 0 :=
    (hM ⟨(oneParamReal γ s * g, h), ⟨hmemK, Set.mem_univ h⟩, rfl⟩).trans (le_max_left _ _)
  rw [_root_.norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hspos]
  exact mul_le_mul (inv_anti₀ ha hs.1.le) hboundM (norm_nonneg _) (inv_nonneg.mpr ha.le)

/-- Pointwise `s`-differentiability of the `Φ_{F,S,ω}` integrand at any `s > 0`. -/
private lemma hasDerivAt_sThetaChar_integrand
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) (h : sIdeleClassNormOne F S)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun r : ℝ ↦ sThetaClass f ((h : SIdeleClassGroup F S) *
        ((oneParamReal γ r * g : SIdeleGroup F S) : SIdeleClassGroup F S)) *
        (((ω h)⁻¹ : ℂˣ) : ℂ))
      ((s⁻¹ : ℝ) • (sThetaClass (sSchwartzDirDerivCLM γ f)
        ((h : SIdeleClassGroup F S) * ((oneParamReal γ s * g : SIdeleGroup F S) :
          SIdeleClassGroup F S)) * (((ω h)⁻¹ : ℂˣ) : ℂ))) s := by
  obtain ⟨gh, hgh⟩ := QuotientGroup.mk_surjective (h : SIdeleClassGroup F S)
  have hpart1 := hasDerivAt_sTheta_oneParam_pos γ f (gh * g) hs
  have hmul := hpart1.mul_const (((ω h)⁻¹ : ℂˣ) : ℂ)
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp only [← hgh, ← QuotientGroup.mk_mul, sThetaClass_mk]
    congr 2
    rw [mul_left_comm]
  · simp only [← hgh, ← QuotientGroup.mk_mul, sThetaClass_mk, smul_mul_assoc]
    congr 3
    rw [mul_left_comm]

/-- Continuity in `h ∈ J_{F,S}¹` of the `Φ_{F,S,ω}` integrand at fixed `g ∈ GL₁(𝔸_{F,S})`. -/
private lemma continuous_sThetaChar_integrand_slice
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Continuous (fun h : sIdeleClassNormOne F S ↦
      sThetaClass f ((h : SIdeleClassGroup F S) * (g : SIdeleClassGroup F S)) *
        (((ω h)⁻¹ : ℂˣ) : ℂ)) :=
  ((continuous_sThetaClass f).comp (continuous_subtype_val.mul continuous_const)).mul
    (Units.continuous_val.comp (continuous_inv.comp ω.continuous))

/-- Integrability of the `Φ_{F,S,ω}` integrand against any finite Borel measure on `J_{F,S}¹`. -/
private lemma integrable_sThetaChar_integrand [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Integrable (fun h : sIdeleClassNormOne F S ↦
      sThetaClass f ((h : SIdeleClassGroup F S) * (g : SIdeleClassGroup F S)) *
        (((ω h)⁻¹ : ℂˣ) : ℂ)) μ := by
  have hcont := continuous_sThetaChar_integrand_slice ω f g
  obtain ⟨M, hM⟩ := (isCompact_univ.image (continuous_norm.comp hcont)).bddAbove
  exact (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun h ↦ (hM ⟨h, Set.mem_univ h, rfl⟩).trans (le_max_left _ _))

/-- Directional differentiability of `Φ_{F,S,ω}(f)` at any `t > 0`: for every finite Borel
measure `μ` on `J_{F,S}¹`, continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`, continuous 1-parameter
subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, `f ∈ 𝓢(𝔸_{F,S})`, `g ∈ GL₁(𝔸_{F,S})`, and `t > 0`, the
function `s ↦ Φ_{F,S,ω}(f)(γ(s)g)` has derivative `t⁻¹ • Φ_{F,S,ω}(∂_γ f)(γ(t)g)` at `t`. -/
theorem hasDerivAt_sThetaChar_oneParam_pos [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ sThetaChar μ ω f (oneParamReal γ s * g))
      ((t⁻¹ : ℝ) • sThetaChar μ ω (sSchwartzDirDerivCLM γ f) (oneParamReal γ t * g)) t := by
  have ha : 0 < t / 2 := half_pos ht
  have hat : t / 2 < t := half_lt_self ht
  have htc : t < 2 * t := lt_two_mul_self ht
  obtain ⟨C, hC⟩ := exists_bound_sThetaChar_deriv ω γ f g (c := 2 * t) ha
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun s (h : sIdeleClassNormOne F S) ↦
      sThetaClass f ((h : SIdeleClassGroup F S) * ((oneParamReal γ s * g : SIdeleGroup F S) :
        SIdeleClassGroup F S)) * (((ω h)⁻¹ : ℂˣ) : ℂ))
    (F' := fun s (h : sIdeleClassNormOne F S) ↦
      (s⁻¹ : ℝ) • (sThetaClass (sSchwartzDirDerivCLM γ f)
        ((h : SIdeleClassGroup F S) * ((oneParamReal γ s * g : SIdeleGroup F S) :
          SIdeleClassGroup F S)) * (((ω h)⁻¹ : ℂˣ) : ℂ)))
    (s := Set.Ioo (t / 2) (2 * t)) (x₀ := t)
    (bound := fun _ ↦ C)
    (Ioo_mem_nhds hat htc)
    (Eventually.of_forall fun s ↦
      (continuous_sThetaChar_integrand_slice ω f (oneParamReal γ s * g)).aestronglyMeasurable)
    (integrable_sThetaChar_integrand μ ω f (oneParamReal γ t * g))
    (((continuous_const (y := (t⁻¹ : ℝ))).smul
      (continuous_sThetaChar_integrand_slice ω (sSchwartzDirDerivCLM γ f)
        (oneParamReal γ t * g))).aestronglyMeasurable)
    (ae_of_all _ fun h s hs ↦ hC h s hs)
    (integrable_const C)
    (ae_of_all _ fun h s hs ↦ hasDerivAt_sThetaChar_integrand ω γ f g h (lt_trans ha hs.1))
  simp_rw [sThetaChar_def]
  exact hres.2.congr_deriv (integral_smul (t⁻¹ : ℝ) _)

/-- Directional differentiability of `Φ_{F,S,ω}(f)` at `t = 1`: for every finite Borel measure
`μ` on `J_{F,S}¹`, continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`, continuous 1-parameter subgroup
`γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, `f ∈ 𝓢(𝔸_{F,S})`, and `g ∈ GL₁(𝔸_{F,S})`, `s ↦ Φ_{F,S,ω}(f)(γ(s)g)`
is differentiable at `s = 1` with derivative `Φ_{F,S,ω}(∂_γ f)(g)`. -/
theorem hasDerivAt_sThetaChar_oneParam [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    HasDerivAt (fun s : ℝ ↦ sThetaChar μ ω f (oneParamReal γ s * g))
      (sThetaChar μ ω (sSchwartzDirDerivCLM γ f) g) 1 := by
  simpa using hasDerivAt_sThetaChar_oneParam_pos μ ω γ f g zero_lt_one

/-- Directional derivative commutation `∂_γ Φ_{F,S,ω}(f) = Φ_{F,S,ω}(∂_γ f)`: for every finite
Borel measure `μ` on `J_{F,S}¹`, continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`, continuous
1-parameter subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, `f ∈ 𝓢(𝔸_{F,S})`, and `g ∈ GL₁(𝔸_{F,S})`,
`lim_{t → 1} (Φ_{F,S,ω}(f)(γ(t)g) - Φ_{F,S,ω}(f)(g)) / (t - 1) = Φ_{F,S,ω}(∂_γ f)(g)`. -/
theorem tendsto_sThetaChar_dirDeriv [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Tendsto (fun t : ℝ≥0ˣ ↦
        (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sThetaChar μ ω f (γ t * g) - sThetaChar μ ω f g))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sThetaChar μ ω (sSchwartzDirDerivCLM γ f) g)) := by
  simpa using tendsto_dirDeriv_of_hasDerivAt_oneParamReal γ (fun h ↦ sThetaChar μ ω f (h * g))
    (sThetaChar μ ω (sSchwartzDirDerivCLM γ f) g) (hasDerivAt_sThetaChar_oneParam μ ω γ f g)

/-- Specialization of `tendsto_sThetaChar_dirDeriv` to the canonical Haar probability measure
`TauCeti.haarProb` on the compact group `J_{F,S}¹`. -/
theorem tendsto_sThetaCharHaar_dirDeriv [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (g : SIdeleGroup F S) :
    Tendsto (fun t : ℝ≥0ˣ ↦
        (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sThetaCharHaar ω f (γ t * g) - sThetaCharHaar ω f g))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sThetaCharHaar ω (sSchwartzDirDerivCLM γ f) g)) :=
  tendsto_sThetaChar_dirDeriv (TauCeti.haarProb (sIdeleClassNormOne F S)) ω γ f g

end SThetaCharDef

end NumberField.AdelicTheta
