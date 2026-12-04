module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Schwartz–Bruhat Space on the S-Adele Ring

For a number field `F` and a finite set `S` of finite places of `F`, this file develops the
Schwartz–Bruhat space `𝒮(𝔸_{F,S})` of locally constant compactly supported functions on
`∏_{v ∈ S} F_v` valued in the archimedean Schwartz space `𝓢(mixedSpace F, ℂ)`.

## Main definitions

* `NumberField.AdelicTheta.SUnitDecay.SSchwartzSpace`: the `S`-adelic Schwartz–Bruhat space
  `𝒮(𝔸_{F,S})`, modeled as `TauCeti.localSchwartzSubmodule ((v : S) → v.1.adicCompletion F)
  (SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)`.
* `NumberField.AdelicTheta.SUnitDecay.sSchwartzEval`: pointwise evaluation of `f ∈ 𝒮(𝔸_{F,S})` on
  `x ∈ 𝔸_{F,S}`.
* `NumberField.AdelicTheta.SUnitDecay.sSchwartzPureTensor`: the pure tensor `φ ⊗ ψ ∈ 𝒮(𝔸_{F,S})`
  attached to an archimedean Schwartz function `φ` and a finite-place Schwartz–Bruhat function `ψ`.
* `NumberField.AdelicTheta.SUnitDecay.stdArchSchwartz`,
  `NumberField.AdelicTheta.SUnitDecay.stdFiniteIndicator`,
  `NumberField.AdelicTheta.SUnitDecay.stdTestFunction`: the standard Gaussian-times-integers
  indicator test function in `𝒮(𝔸_{F,S})`.

## Main results

* `NumberField.AdelicTheta.SUnitDecay.continuous_sSchwartzEval`: every `f ∈ 𝒮(𝔸_{F,S})` defines a
  continuous complex-valued function on `𝔸_{F,S}`.
* `NumberField.AdelicTheta.SUnitDecay.finite_range_sSchwartz` and
  `NumberField.AdelicTheta.SUnitDecay.exists_finset_sum_pureTensor`: every `f ∈ 𝒮(𝔸_{F,S})` takes
  finitely many Schwartz-function values and decomposes as a finite sum of pure tensors.
* `NumberField.AdelicTheta.SUnitDecay.exists_finite_support_bound`: every `f ∈ 𝒮(𝔸_{F,S})` vanishes
  outside a bounded box at the finite places in `S`.
* `NumberField.AdelicTheta.SUnitDecay.exists_arch_rapid_decay_bound`,
  `NumberField.AdelicTheta.SUnitDecay.completionNormalizedAbsValue_le_one_add_norm_sq`, and
  `NumberField.AdelicTheta.SUnitDecay.exists_exp_arch_decay_bound`: uniform archimedean rapid-decay
  bounds and the exponential-excess decay bound in terms of the maximum normalized infinite-place
  logarithm.
* `NumberField.AdelicTheta.SUnitDecay.sSchwartzEval_stdTestFunction`,
  `NumberField.AdelicTheta.SUnitDecay.sSchwartzEval_stdTestFunction_zero`,
  `NumberField.AdelicTheta.SUnitDecay.sSchwartzEval_stdTestFunction_re_nonneg`, and
  `NumberField.AdelicTheta.SUnitDecay.sSchwartzEval_stdTestFunction_im`: explicit evaluation,
  normalization at `0`, and nonnegativity of `stdTestFunction F S`.
-/

public section
noncomputable section

open Finset IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal Topology

-- Infinite places carry no computable real/complex decidability; matching Mathlib's `mixedSpace`
-- instances supplies `Fintype` on subtypes of `InfinitePlace F`, and hence the `NormedAddCommGroup`
-- instance on `mixedSpace F`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### The Schwartz–Bruhat space `𝒮(𝔸_{F,S})` and pointwise evaluation -/

section SSchwartzSpace

variable (F) in
/-- The `S`-adelic Schwartz–Bruhat space `𝒮(𝔸_{F,S})`: locally constant compactly supported
functions on `∏_{v ∈ S} F_v` valued in the archimedean Schwartz space `𝓢(mixedSpace F, ℂ)`. -/
abbrev SSchwartzSpace (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  TauCeti.localSchwartzSubmodule ((v : S) → v.1.adicCompletion F)
    (SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)

/-- Pointwise evaluation of an `S`-adelic Schwartz–Bruhat function at an `S`-adele. -/
def sSchwartzEval {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (x : SAdeleRing F S) : ℂ :=
  f.1 x.2 (InfiniteAdeleRing.homeomorphMixedSpace F x.1)

/-- Definitional expansion of `sSchwartzEval`. -/
theorem sSchwartzEval_def {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (x : SAdeleRing F S) :
    sSchwartzEval f x = f.1 x.2 (InfiniteAdeleRing.homeomorphMixedSpace F x.1) :=
  (rfl)

@[simp]
theorem sSchwartzEval_zero {S : Finset (HeightOneSpectrum (𝓞 F))} (x : SAdeleRing F S) :
    sSchwartzEval (0 : SSchwartzSpace F S) x = 0 :=
  (rfl)

@[simp]
theorem sSchwartzEval_add {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f g : SSchwartzSpace F S) (x : SAdeleRing F S) :
    sSchwartzEval (f + g) x = sSchwartzEval f x + sSchwartzEval g x :=
  (rfl)

@[simp]
theorem sSchwartzEval_smul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (c : ℂ) (f : SSchwartzSpace F S) (x : SAdeleRing F S) :
    sSchwartzEval (c • f) x = c * sSchwartzEval f x :=
  (rfl)

@[simp]
theorem sSchwartzEval_neg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (x : SAdeleRing F S) :
    sSchwartzEval (-f) x = -sSchwartzEval f x :=
  (rfl)

@[simp]
theorem sSchwartzEval_sub {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f g : SSchwartzSpace F S) (x : SAdeleRing F S) :
    sSchwartzEval (f - g) x = sSchwartzEval f x - sSchwartzEval g x :=
  (rfl)

/-- Pointwise evaluation of an `S`-adelic Schwartz–Bruhat function is continuous on `𝔸_{F,S}`. -/
@[continuity, fun_prop]
theorem continuous_sSchwartzEval {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    Continuous (sSchwartzEval f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hcont : Continuous fun z : SAdeleRing F S ↦
      f.1 x.2 (InfiniteAdeleRing.homeomorphMixedSpace F z.1) :=
    (f.1 x.2).continuous.comp
      ((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp continuous_fst)
  have hev : (fun z : SAdeleRing F S ↦
      f.1 x.2 (InfiniteAdeleRing.homeomorphMixedSpace F z.1)) =ᶠ[𝓝 x] sSchwartzEval f := by
    filter_upwards [continuous_snd.continuousAt.eventually (f.2.1.eventually_eq x.2)] with z hz
    rw [sSchwartzEval_def, hz]
  exact hcont.continuousAt.congr hev

end SSchwartzSpace

/-! ### Pure tensors and finite-tensor decomposition -/

section PureTensors

/-- The pure tensor `φ ⊗ ψ ∈ 𝒮(𝔸_{F,S})` formed from an archimedean Schwartz function `φ` and a
finite-place Schwartz–Bruhat function `ψ`. -/
def sSchwartzPureTensor {S : Finset (HeightOneSpectrum (𝓞 F))}
    (φ : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)
    (ψ : TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) : SSchwartzSpace F S :=
  ⟨fun y ↦ ψ.1 y • φ, by
    rw [TauCeti.mem_localSchwartzSubmodule_iff]
    exact ⟨ψ.2.1.comp (· • φ), ψ.2.2.comp_left (g := (· • φ)) (zero_smul ℂ φ)⟩⟩

@[simp]
theorem sSchwartzEval_pureTensor {S : Finset (HeightOneSpectrum (𝓞 F))}
    (φ : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)
    (ψ : TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) (x : SAdeleRing F S) :
    sSchwartzEval (sSchwartzPureTensor φ ψ) x =
      (ψ : ((v : S) → v.1.adicCompletion F) → ℂ) x.2 *
        φ (InfiniteAdeleRing.homeomorphMixedSpace F x.1) :=
  (rfl)

/-- Every `f ∈ 𝒮(𝔸_{F,S})` assumes only finitely many Schwartz-function values across
`∏_{v ∈ S} F_v`. -/
theorem finite_range_sSchwartz {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    (Set.range f.1).Finite := by
  have hcov : tsupport f.1 ⊆ ⋃ y : (v : S) → v.1.adicCompletion F, f.1 ⁻¹' {f.1 y} :=
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := f.2.2.elim_finite_subcover (fun y ↦ f.1 ⁻¹' {f.1 y})
    (fun y ↦ f.2.1.isOpen_fiber (f.1 y)) hcov
  refine ((t.finite_toSet.image f.1).insert 0).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ tsupport f.1
  · obtain ⟨u, hu, hyu⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_insert_of_mem 0 ⟨u, hu, hyu.symm⟩
  · rw [image_eq_zero_of_notMem_tsupport hy]
    exact Set.mem_insert 0 _

/-- Every `f ∈ 𝒮(𝔸_{F,S})` is a finite sum of pure tensors `φ ⊗ ψ_φ`. -/
theorem exists_finset_sum_pureTensor {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    ∃ (ι : Finset (SchwartzMap (mixedEmbedding.mixedSpace F) ℂ))
      (ψ : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →
        TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)),
      f = ∑ φ ∈ ι, sSchwartzPureTensor φ (ψ φ) := by
  classical
  let ι : Finset (SchwartzMap (mixedEmbedding.mixedSpace F) ℂ) :=
    (finite_range_sSchwartz f).toFinset.erase 0
  let ψ : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →
      TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) := fun φ ↦
    if hφ : φ ≠ 0 then
      ⟨(f.1 ⁻¹' {φ}).indicator (fun _ ↦ (1 : ℂ)), by
        have hopen : IsOpen (f.1 ⁻¹' {φ}) := f.2.1.isOpen_fiber φ
        have hclosed : IsClosed (f.1 ⁻¹' {φ}) := f.2.1.isClosed_fiber φ
        have hsub : f.1 ⁻¹' {φ} ⊆ tsupport f.1 := fun y hy ↦ by
          refine subset_tsupport f.1 ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
          rw [Function.mem_support, hy]
          exact hφ
        have hcomp : IsCompact (f.1 ⁻¹' {φ}) := f.2.2.of_isClosed_subset hclosed hsub
        exact TauCeti.localSchwartz_indicator_isCompact_isOpen hcomp hopen (1 : ℂ)⟩
    else 0
  refine ⟨ι, ψ, ?_⟩
  apply Subtype.ext
  funext y
  rw [Submodule.coe_sum, Finset.sum_apply]
  by_cases hy0 : f.1 y = 0
  · rw [hy0]
    symm
    refine Finset.sum_eq_zero fun φ hφ ↦ ?_
    have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
    have hny : y ∉ f.1 ⁻¹' {φ} := by
      simp [hy0, hφ0.symm]
    change (ψ φ).1 y • φ = 0
    simp [ψ, hφ0, Set.indicator_of_notMem hny]
  · have hmem : f.1 y ∈ ι := by
      rw [Finset.mem_erase]
      exact ⟨hy0, (finite_range_sSchwartz f).mem_toFinset.mpr ⟨y, rfl⟩⟩
    symm
    rw [Finset.sum_eq_single (f.1 y)]
    · change (ψ (f.1 y)).1 y • f.1 y = f.1 y
      simp [ψ, hy0]
    · intro φ hφ hne
      have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
      have hny : y ∉ f.1 ⁻¹' {φ} := by
        simpa using hne.symm
      change (ψ φ).1 y • φ = 0
      simp [ψ, hφ0, Set.indicator_of_notMem hny]
    · intro hnot
      exact (hnot hmem).elim

end PureTensors

/-! ### Finite-place compact support and archimedean rapid-decay bounds -/

section Bounds

/-- Every `f ∈ 𝒮(𝔸_{F,S})` vanishes whenever any finite coordinate `v ∈ S` exceeds a positive
place-dependent bound `B v`. -/
theorem exists_finite_support_bound {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    ∃ B : S → ℝ, (∀ v : S, 0 < B v) ∧
      ∀ x : SAdeleRing F S, sSchwartzEval f x ≠ 0 → ∀ v : S, ‖x.2 v‖ ≤ B v := by
  have hbdd : ∀ v : S, ∃ M : ℝ, ∀ y ∈ tsupport f.1, ‖y v‖ ≤ M := fun v ↦ by
    have himg : IsCompact ((fun y : (u : S) → u.1.adicCompletion F ↦ ‖y v‖) '' tsupport f.1) :=
      f.2.2.image (continuous_norm.comp (continuous_apply v))
    obtain ⟨M, hM⟩ := himg.bddAbove
    exact ⟨M, fun y hy ↦ hM ⟨y, hy, rfl⟩⟩
  choose M hM using hbdd
  refine ⟨fun v ↦ max (M v) 1, fun v ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx v ↦ ?_⟩
  have hne : f.1 x.2 ≠ 0 := fun h0 ↦ hx (by simp [sSchwartzEval_def, h0])
  exact (hM v x.2 (subset_tsupport f.1 hne)).trans (le_max_left _ _)

/-- Every `f ∈ 𝒮(𝔸_{F,S})` satisfies a uniform archimedean rapid-decay bound of any order `k`. -/
theorem exists_arch_rapid_decay_bound {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : SAdeleRing F S,
      (1 + ‖InfiniteAdeleRing.homeomorphMixedSpace F x.1‖) ^ k * ‖sSchwartzEval f x‖ ≤ C := by
  classical
  let s : Finset (SchwartzMap (mixedEmbedding.mixedSpace F) ℂ) :=
    (finite_range_sSchwartz f).toFinset
  let c : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ → ℝ := fun φ ↦
    (2 : ℝ) ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hc_nonneg (φ : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ) : 0 ≤ c φ :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨∑ φ ∈ s, c φ, Finset.sum_nonneg fun φ _ ↦ hc_nonneg φ, fun x ↦ ?_⟩
  have hbound : (1 + ‖InfiniteAdeleRing.homeomorphMixedSpace F x.1‖) ^ k * ‖sSchwartzEval f x‖ ≤
      c (f.1 x.2) := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
      le_rfl le_rfl (f.1 x.2) (InfiniteAdeleRing.homeomorphMixedSpace F x.1)
    simpa only [sSchwartzEval_def, norm_iteratedFDeriv_zero] using h
  exact hbound.trans <| Finset.single_le_sum (fun φ _ ↦ hc_nonneg φ)
    ((finite_range_sSchwartz f).mem_toFinset.mpr ⟨x.2, rfl⟩)

/-- Each archimedean coordinate norm is bounded by the mixed-space norm of the infinite adele. -/
private lemma norm_apply_le_norm_homeomorphMixedSpace (w : InfinitePlace F)
    (x : InfiniteAdeleRing F) :
    ‖x w‖ ≤ ‖InfiniteAdeleRing.homeomorphMixedSpace F x‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · have hcoord : ‖x w‖ = ‖(InfiniteAdeleRing.homeomorphMixedSpace F x).1 ⟨w, hw⟩‖ := by
      rw [InfiniteAdeleRing.homeomorphMixedSpace_apply,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact ((Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) (x w)).symm
    rw [hcoord]
    exact (norm_le_pi_norm (InfiniteAdeleRing.homeomorphMixedSpace F x).1 ⟨w, hw⟩).trans
      (norm_fst_le _)
  · have hcoord : ‖x w‖ = ‖(InfiniteAdeleRing.homeomorphMixedSpace F x).2 ⟨w, hw⟩‖ := by
      rw [InfiniteAdeleRing.homeomorphMixedSpace_apply,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact ((Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (x w)).symm
    rw [hcoord]
    exact (norm_le_pi_norm (InfiniteAdeleRing.homeomorphMixedSpace F x).2 ⟨w, hw⟩).trans
      (norm_snd_le _)

/-- Every normalized archimedean local absolute value of an infinite adele is bounded by
`(1 + ‖homeomorphMixedSpace F x‖) ^ 2`. -/
theorem completionNormalizedAbsValue_le_one_add_norm_sq (w : InfinitePlace F)
    (x : InfiniteAdeleRing F) :
    completionNormalizedAbsValue w (x w) ≤
      (1 + ‖InfiniteAdeleRing.homeomorphMixedSpace F x‖) ^ 2 := by
  have hle := norm_apply_le_norm_homeomorphMixedSpace w x
  have h0 : 0 ≤ ‖x w‖ := norm_nonneg _
  have hz : 0 ≤ ‖InfiniteAdeleRing.homeomorphMixedSpace F x‖ := norm_nonneg _
  rcases w.isReal_or_isComplex with hw | hw
  · rw [completionNormalizedAbsValue_of_isReal w hw]
    nlinarith
  · rw [completionNormalizedAbsValue_of_isComplex w hw]
    nlinarith

/-- **Master exponential-excess archimedean decay bound**: for every `f ∈ 𝒮(𝔸_{F,S})` and every
`α > 0`, there is a constant `K ≥ 0` such that
`‖f(x)‖ ≤ K * exp (-α * max 0 (sup_{w | ∞} log |x_w|_w))`. -/
theorem exists_exp_arch_decay_bound {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {α : ℝ} (hα : 0 < α) :
    ∃ K ≥ (0 : ℝ), ∀ x : SAdeleRing F S,
      ‖sSchwartzEval f x‖ ≤ K * Real.exp (-α * max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun w : InfinitePlace F ↦ Real.log (completionNormalizedAbsValue w (x.1 w))))) := by
  let M : ℕ := 2 * ⌈α⌉₊
  obtain ⟨K, hK0, hK⟩ := exists_arch_rapid_decay_bound f M
  refine ⟨K, hK0, fun x ↦ ?_⟩
  set N : ℝ := 1 + ‖InfiniteAdeleRing.homeomorphMixedSpace F x.1‖
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (norm_nonneg _)
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set E : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun w : InfinitePlace F ↦ Real.log (completionNormalizedAbsValue w (x.1 w))))
  have hαE : α * E ≤ (M : ℝ) * Real.log N := by
    by_cases hE : E = 0
    · rw [hE, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg M) hlogN
    · have hEpos : 0 < E := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hE)
      have hsup_eq : E = Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace F ↦ Real.log (completionNormalizedAbsValue w (x.1 w))) :=
        max_eq_right_of_lt (by
          by_contra hle
          push Not at hle
          exact hEpos.ne' (max_eq_left hle))
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun w : InfinitePlace F ↦ Real.log (completionNormalizedAbsValue w (x.1 w)))
      have hEw : E = Real.log (completionNormalizedAbsValue w (x.1 w)) := hsup_eq.trans hw
      have hcw_nonneg : 0 ≤ completionNormalizedAbsValue w (x.1 w) := by
        rw [completionNormalizedAbsValue_apply]
        positivity
      have hcw_pos : 0 < completionNormalizedAbsValue w (x.1 w) := by
        refine lt_of_le_of_ne hcw_nonneg ?_
        intro h0
        rw [← h0, Real.log_zero] at hEw
        exact hEpos.ne' hEw
      have hE_le : E ≤ 2 * Real.log N := by
        rw [hEw]
        calc Real.log (completionNormalizedAbsValue w (x.1 w))
            ≤ Real.log (N ^ 2) :=
              Real.log_le_log hcw_pos (completionNormalizedAbsValue_le_one_add_norm_sq w x.1)
          _ = 2 * Real.log N := by
              rw [Real.log_pow]
              norm_num
      have h2αM : 2 * α ≤ (M : ℝ) := by
        have hceil : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
        simp only [M, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      calc α * E ≤ α * (2 * Real.log N) := mul_le_mul_of_nonneg_left hE_le hα.le
        _ = (2 * α) * Real.log N := by ring
        _ ≤ (M : ℝ) * Real.log N := mul_le_mul_of_nonneg_right h2αM hlogN
  have hexp_le : Real.exp (α * E) ≤ N ^ M := by
    calc Real.exp (α * E) ≤ Real.exp ((M : ℝ) * Real.log N) := Real.exp_le_exp.mpr hαE
      _ = Real.exp (Real.log (N ^ M)) := by rw [Real.log_pow]
      _ = N ^ M := Real.exp_log (pow_pos hN0 M)
  have hmul : Real.exp (α * E) * ‖sSchwartzEval f x‖ ≤ K :=
    (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans (hK x)
  have hexp_pos : 0 < Real.exp (-α * E) := Real.exp_pos _
  have hcancel : Real.exp (-α * E) * Real.exp (α * E) = 1 := by
    rw [← Real.exp_add]
    simp
  calc ‖sSchwartzEval f x‖
      = Real.exp (-α * E) * (Real.exp (α * E) * ‖sSchwartzEval f x‖) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-α * E) * K := mul_le_mul_of_nonneg_left hmul hexp_pos.le
    _ = K * Real.exp (-α * E) := mul_comm _ _

end Bounds

/-! ### Standard test function `stdTestFunction F S` -/

section StandardTestFunction

variable (F) in
/-- The standard archimedean Gaussian Schwartz function on `mixedSpace F` with constant parameter
`1`. -/
def stdArchSchwartz : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ :=
  TauCeti.LFunctions.archGaussianSchwartz (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

@[simp]
theorem stdArchSchwartz_apply (z : mixedEmbedding.mixedSpace F) :
    stdArchSchwartz F z = TauCeti.LFunctions.archGaussian (fun _ ↦ 1) z :=
  TauCeti.LFunctions.archGaussianSchwartz_apply (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z

variable (F) in
/-- The indicator function of the product of local integer rings `∏_{v ∈ S} 𝒪_{F_v}` as a
finite-place Schwartz–Bruhat function. -/
def stdFiniteIndicator (S : Finset (HeightOneSpectrum (𝓞 F))) :
    TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) :=
  ⟨({y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F}).indicator
      (fun _ ↦ (1 : ℂ)), by
    have hset :
        {y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} =
          Set.pi Set.univ (fun v : S ↦
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) := by
      ext y
      simp
    have hcomp : IsCompact
        {y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} := by
      rw [hset]
      exact isCompact_univ_pi fun v ↦
        isCompact_iff_compactSpace.mpr (HeightOneSpectrum.compactSpace_adicCompletionIntegers v.1)
    have hopen : IsOpen
        {y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} := by
      rw [hset]
      exact isOpen_set_pi Set.finite_univ fun v _ ↦ Valued.isOpen_valuationSubring _
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen hcomp hopen (1 : ℂ)⟩

@[simp]
theorem stdFiniteIndicator_apply (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : (v : S) → v.1.adicCompletion F) :
    (stdFiniteIndicator F S : ((v : S) → v.1.adicCompletion F) → ℂ) y =
      ({y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F}).indicator
        (fun _ ↦ (1 : ℂ)) y :=
  (rfl)

variable (F) in
/-- The standard test function in `𝒮(𝔸_{F,S})`: the pure tensor of the unit archimedean Gaussian
with the indicator of `∏_{v ∈ S} 𝒪_{F_v}`. -/
def stdTestFunction (S : Finset (HeightOneSpectrum (𝓞 F))) : SSchwartzSpace F S :=
  sSchwartzPureTensor (stdArchSchwartz F) (stdFiniteIndicator F S)

/-- Explicit formula for `sSchwartzEval (stdTestFunction F S)`. -/
theorem sSchwartzEval_stdTestFunction (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : SAdeleRing F S) :
    sSchwartzEval (stdTestFunction F S) x =
      ({y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F}).indicator
          (fun _ ↦ (1 : ℂ)) x.2 *
        TauCeti.LFunctions.archGaussian (fun _ ↦ 1)
          (InfiniteAdeleRing.homeomorphMixedSpace F x.1) := by
  rw [stdTestFunction, sSchwartzEval_pureTensor, stdFiniteIndicator_apply, stdArchSchwartz_apply]

/-- On `S`-adeles integral at every place in `S`, `stdTestFunction F S` evaluates to the unit
archimedean Gaussian. -/
theorem sSchwartzEval_stdTestFunction_of_forall_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    {x : SAdeleRing F S} (hx : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F) :
    sSchwartzEval (stdTestFunction F S) x =
      TauCeti.LFunctions.archGaussian (fun _ ↦ 1)
        (InfiniteAdeleRing.homeomorphMixedSpace F x.1) := by
  rw [sSchwartzEval_stdTestFunction, Set.indicator_of_mem hx, one_mul]

/-- Outside the local integer box `∏_{v ∈ S} 𝒪_{F_v}`, `stdTestFunction F S` vanishes. -/
theorem sSchwartzEval_stdTestFunction_of_exists_notMem (S : Finset (HeightOneSpectrum (𝓞 F)))
    {x : SAdeleRing F S} (hx : ∃ v : S, x.2 v ∉ v.1.adicCompletionIntegers F) :
    sSchwartzEval (stdTestFunction F S) x = 0 := by
  have hnot : x.2 ∉
      {y : (v : S) → v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} := by
    simpa [Set.mem_ofPred_eq] using hx
  rw [sSchwartzEval_stdTestFunction, Set.indicator_of_notMem hnot, zero_mul]

/-- The standard test function takes the value `1` at `0 ∈ 𝔸_{F,S}`. -/
@[simp]
theorem sSchwartzEval_stdTestFunction_zero (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sSchwartzEval (stdTestFunction F S) 0 = 1 := by
  rw [sSchwartzEval_stdTestFunction_of_forall_mem S (fun v ↦ zero_mem _)]
  have h0 : InfiniteAdeleRing.homeomorphMixedSpace F (0 : InfiniteAdeleRing F) = 0 := by
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply, map_zero]
  rw [Prod.fst_zero, h0, TauCeti.LFunctions.archGaussian_zero]

/-- The real part of `stdTestFunction F S` is everywhere nonnegative. -/
theorem sSchwartzEval_stdTestFunction_re_nonneg (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : SAdeleRing F S) :
    0 ≤ (sSchwartzEval (stdTestFunction F S) x).re := by
  by_cases hx : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F
  · rw [sSchwartzEval_stdTestFunction_of_forall_mem S hx]
    exact (TauCeti.LFunctions.archGaussian_re_pos _ _).le
  · push Not at hx
    rw [sSchwartzEval_stdTestFunction_of_exists_notMem S hx, Complex.zero_re]

/-- The standard test function is real-valued everywhere. -/
theorem sSchwartzEval_stdTestFunction_im (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : SAdeleRing F S) :
    (sSchwartzEval (stdTestFunction F S) x).im = 0 := by
  by_cases hx : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F
  · rw [sSchwartzEval_stdTestFunction_of_forall_mem S hx]
    exact TauCeti.LFunctions.archGaussian_im _ _
  · push Not at hx
    rw [sSchwartzEval_stdTestFunction_of_exists_notMem S hx, Complex.zero_im]

end StandardTestFunction

end NumberField.AdelicTheta.SUnitDecay
