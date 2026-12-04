/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_4.LogParallelotope

/-!
# Multiplicative `S`-idelic fundamental domains `E_{S,0}` and `I_{K,S}¹`

Let `K` be a number field and `S` a finite set of finite places of `K` (with all Archimedean
places included). Building on `LogParallelotope.lean`, this file proves the `S`-local
multiplicative fundamental domain theory of Section A.2.4:

1. **`E_{S,0} ⊂ GL_1(A_{K,S})¹` (Def. A.2.4.3 & Prop. A.2.4.4 (1)–(3))**: relative compactness,
   nonempty interior, exact unique `𝒪_{K,S}ˣ`-tiling, discreteness of `𝒪_{K,S}ˣ`, and local
   finiteness of `closure E_{S,0}`.
2. **`I_{K,S}`, `I_{K,S}¹`, and `E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ` (Prop. A.2.4.4 (4))**: topological
   product decompositions `sIdelesEquiv` and `sIdeleNormOneFullEquiv`, and the product fundamental
   domain `sIdeleUnitProductDomain` for `𝒪_{K,S}ˣ` acting on `I_{K,S}¹`.
-/

public section
noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace TauCeti.GlobalNumberFields TauCeti.NumberField.SUnit
open scoped NNReal Real RestrictedProduct

namespace NumberField.AdelicAnalysis

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-! ### Part 1: The fundamental domain `E_{S,0} ⊂ GL_1(A_{K,S})¹` (Prop. A.2.4.4 (1)–(3)) -/

/-- **Definition A.2.4.3**: the fundamental domain `E_{S,0} ⊂ GL_1(A_{K,S})¹` associated to a
fundamental system `ε` of `S`-units and a chosen Archimedean place `v₀`, consisting of norm-one
`S`-ideles `g` with `L_S(g) ∈ P_S` and `posArg (ι_{v₀}(g_{v₀})) ∈ [0, 2π / w_K)`. -/
def sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) : Set (sIdeleNormOne K S) :=
  {g | sIdeleLogNormOne K S (Additive.ofMul g) ∈ sLogParallelotope K S hε ∧
    posArg (InfinitePlace.Completion.extensionEmbedding v₀
      (sIdeleInfiniteCoord K S v₀ (g : SIdeleGroup K S) : v₀.Completion)) ∈
        Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K)}

/-- Canonical choice of `E_{S,0}` using `TauCeti.NumberField.SUnit.fundSystem` and a chosen
Archimedean place `v₀`. -/
abbrev sIdeleFundamentalDomainZeroCanon (v₀ : InfinitePlace K) : Set (sIdeleNormOne K S) :=
  sIdeleFundamentalDomainZero K S (isFundSystem_fundSystem (S : Set (HeightOneSpectrum (𝓞 K)))) v₀

theorem mem_sIdeleFundamentalDomainZero_iff {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) {g : sIdeleNormOne K S} :
    g ∈ sIdeleFundamentalDomainZero K S hε v₀ ↔
      sIdeleLogNormOne K S (Additive.ofMul g) ∈ sLogParallelotope K S hε ∧
      posArg (InfinitePlace.Completion.extensionEmbedding v₀
        (sIdeleInfiniteCoord K S v₀ (g : SIdeleGroup K S) : v₀.Completion)) ∈
          Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K) :=
  Iff.rfl

/-- **Proposition A.2.4.4 (1a)**: `E_{S,0}` is relatively compact in `GL_1(A_{K,S})¹`. -/
theorem isCompact_closure_sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    IsCompact (closure (sIdeleFundamentalDomainZero K S hε v₀)) := by
  have hcomp : IsCompact ((fun g : sIdeleNormOne K S ↦ sIdeleLogNormOne K S (Additive.ofMul g)) ⁻¹'
      closure (sLogParallelotope K S hε)) :=
    isCompact_preimage_sIdeleLogNormOne K S (isCompact_closure_sLogParallelotope K S hε)
  have hclosed : IsClosed ((fun g : sIdeleNormOne K S ↦ sIdeleLogNormOne K S (Additive.ofMul g)) ⁻¹'
      closure (sLogParallelotope K S hε)) :=
    isClosed_closure.preimage ((continuous_sIdeleLogNormOne K S).comp continuous_ofMul)
  have hsub : sIdeleFundamentalDomainZero K S hε v₀ ⊆
      (fun g : sIdeleNormOne K S ↦ sIdeleLogNormOne K S (Additive.ofMul g)) ⁻¹'
        closure (sLogParallelotope K S hε) := fun g hg ↦ subset_closure hg.1
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hclosed)

/-- The infinite-place subspace `H_∞ = {x ∈ H_S | ∀ v ∈ S, x_v = 0}` of the sum-zero hyperplane
`H_S`. -/
def sLogInfHyperplane : Submodule ℝ (sLogHyperplane K S) where
  carrier := {x | ∀ v : S, x.1 (Sum.inr v) = 0}
  add_mem' hx hy v := by simp [hx v, hy v]
  zero_mem' v := rfl
  smul_mem' c x hx v := by simp [hx v]

/-- For every `v ∈ S`, the set of units in `K_vˣ` with a prescribed norm is open. -/
private theorem isOpen_setOf_norm_eq_finite (v : HeightOneSpectrum (𝓞 K))
    (u₀ : (v.adicCompletion K)ˣ) :
    IsOpen {u : (v.adicCompletion K)ˣ |
      ‖(u : v.adicCompletion K)‖ = ‖(u₀ : v.adicCompletion K)‖} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hu_pos : 0 < ‖(u : v.adicCompletion K)‖ := norm_pos_iff.mpr u.ne_zero
  have hball_u : IsOpen {w : (v.adicCompletion K)ˣ |
      ‖(w : v.adicCompletion K) - (u : v.adicCompletion K)‖ < ‖(u : v.adicCompletion K)‖} :=
    isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const
  refine Filter.mem_of_superset (hball_u.mem_nhds (by
    change ‖(u : v.adicCompletion K) - (u : v.adicCompletion K)‖ < ‖(u : v.adicCompletion K)‖
    simpa only [sub_self, norm_zero] using hu_pos)) fun w hw ↦ ?_
  change ‖(w : v.adicCompletion K)‖ = ‖(u₀ : v.adicCompletion K)‖
  rw [← hu]
  have hlt_v : Valued.v ((w : v.adicCompletion K) - (u : v.adicCompletion K)) <
      Valued.v (u : v.adicCompletion K) := by
    have hw' : ‖(w : v.adicCompletion K) - (u : v.adicCompletion K)‖ <
        ‖(u : v.adicCompletion K)‖ := hw
    rw [FinitePlace.norm_def v ((w : v.adicCompletion K) - (u : v.adicCompletion K)),
      FinitePlace.norm_def v (u : v.adicCompletion K)] at hw'
    have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (Valued.v ((w : v.adicCompletion K) - (u : v.adicCompletion K))) <
        WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
          (Valued.v (u : v.adicCompletion K)) := by exact_mod_cast hw'
    exact (WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt.mp hnn
  have hval_eq : Valued.v (w : v.adicCompletion K) = Valued.v (u : v.adicCompletion K) := by
    rw [show (w : v.adicCompletion K) =
        ((w : v.adicCompletion K) - (u : v.adicCompletion K)) + (u : v.adicCompletion K) by
      rw [sub_add_cancel]]
    exact (Valuation.map_add_of_distinct_val Valued.v hlt_v.ne).trans (max_eq_right hlt_v.le)
  rw [FinitePlace.norm_def v, FinitePlace.norm_def v, hval_eq]

/-- **Proposition A.2.4.4 (1b)**: `E_{S,0}` has nonempty interior in `GL_1(A_{K,S})¹`. -/
theorem nonempty_interior_sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (interior (sIdeleFundamentalDomainZero K S hε v₀)).Nonempty := by
  classical
  have : Finite ι := hε.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let Hinf := sLogInfHyperplane K S
  let A : (S : Set (HeightOneSpectrum (𝓞 K))).unit K → Set Hinf := fun ξ ↦
    {y : Hinf | sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) + y.1 ∈
      sLogParallelotope K S hε}
  have hP_convex : Convex ℝ (sLogParallelotope K S hε) := by
    intro x hx y hy a b' ha hb hab
    rw [mem_sLogParallelotope_iff] at hx hy ⊢
    intro i
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact convex_Ico (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hA_convex (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) : Convex ℝ (A ξ) := by
    intro x hx y hy a b' ha hb hab
    change sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) +
      (a • x.1 + b' • y.1) ∈ sLogParallelotope K S hε
    have heq : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) +
        (a • x.1 + b' • y.1) =
        a • (sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) + x.1) +
        b' • (sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) + y.1) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [heq]
    exact hP_convex hx hy ha hb hab
  have hcover : (⋃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      (affineSpan ℝ (A ξ) : Set Hinf)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨ξ, hξ⟩ := exists_add_sUnitLog_mem_sLogParallelotope K S hε y.1
    exact Set.mem_iUnion.mpr ⟨ξ, subset_affineSpan ℝ (A ξ) hξ⟩
  have hcount : Countable ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := by
    have hK_count : Countable K := by
      let bK := Module.finBasis ℚ K
      exact Countable.of_equiv _ bK.equivFun.toEquiv.symm
    have hKunits_count : Countable Kˣ := Function.Injective.countable Units.val_injective
    exact Function.Injective.countable Subtype.val_injective
  have hclosed_span (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
      IsClosed (affineSpan ℝ (A ξ) : Set Hinf) :=
    (affineSpan ℝ (A ξ)).isClosed_of_finiteDimensional
  obtain ⟨ξ₀, hξ₀_int⟩ := nonempty_interior_of_iUnion_of_closed hclosed_span hcover
  have hspan_top : affineSpan ℝ (A ξ₀) = ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hξ₀_int
    rw [mem_interior] at hx₀
    obtain ⟨U, hU_sub, hU_open, hx₀_mem⟩ := hx₀
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, hU_sub hx₀_mem⟩,
      Submodule.eq_top_iff']
    intro v
    have htend : Filter.Tendsto (fun t : ℝ ↦ t • v + x₀) (nhds 0) (nhds x₀) := by
      have hc : Continuous (fun t : ℝ ↦ t • v + x₀) :=
        (continuous_id.smul continuous_const).add continuous_const
      simpa only [zero_smul, zero_add] using hc.tendsto (0 : ℝ)
    have hnhds : (fun t : ℝ ↦ t • v + x₀) ⁻¹' U ∈ nhds (0 : ℝ) :=
      htend (hU_open.mem_nhds hx₀_mem)
    obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : (ε₀ / 2) • v + x₀ ∈ affineSpan ℝ (A ξ₀) := by
      apply hU_sub
      apply hball
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε₀_pos)]
      linarith
    have hdir : (ε₀ / 2) • v ∈ (affineSpan ℝ (A ξ₀)).direction := by
      have hvsub := AffineSubspace.vsub_mem_direction hmem (hU_sub hx₀_mem)
      simpa [vsub_eq_sub] using hvsub
    have hinv := (affineSpan ℝ (A ξ₀)).direction.smul_mem (ε₀ / 2)⁻¹ hdir
    rwa [smul_smul, inv_mul_cancel₀ (half_pos hε₀_pos).ne', one_smul] at hinv
  obtain ⟨y₀, hy₀_int⟩ := (hA_convex ξ₀).interior_nonempty_iff_affineSpan_eq_top.mpr hspan_top
  rw [mem_interior] at hy₀_int
  obtain ⟨V, hV_sub, hV_open, hy₀_mem⟩ := hy₀_int
  let z₀ : sLogHyperplane K S :=
    sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)) + y₀.1
  obtain ⟨U, hU_open, hU_arg, hU_norm⟩ := exists_open_argSector_subset K v₀
  obtain ⟨u₀, hu₀_mem, hu₀_norm⟩ := hU_norm (Real.exp (z₀.1 (Sum.inl v₀))) (Real.exp_pos _)
  let g₀_inf : ∀ w : InfinitePlace K, w.Completionˣ := fun w ↦
    if hw : w = v₀ then hw ▸ u₀
    else completionNormSection w (Units.mk0 ⟨Real.exp (z₀.1 (Sum.inl w)), (Real.exp_pos _).le⟩
      (by intro h; exact (Real.exp_pos _).ne' (congrArg NNReal.toReal h)))
  let g₀_fin : ∀ v : S, (v.1.adicCompletion K)ˣ := fun v ↦
    sIdeleFiniteCoord K S v (sUnitEmbedding K S ξ₀)
  let g₀_raw : SIdeleGroup K S := (sIdeleGroupCoordEquiv K S).symm (g₀_inf, g₀_fin)
  have hg₀_inf (w : InfinitePlace K) : sIdeleInfiniteCoord K S w g₀_raw = g₀_inf w := by
    rw [← sIdeleGroupCoordEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]
  have hg₀_fin (v : S) : sIdeleFiniteCoord K S v g₀_raw = g₀_fin v := by
    rw [← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]
  have hg₀_log : sIdeleLog K S (Additive.ofMul g₀_raw) = z₀.1 := by
    ext p
    cases p with
    | inl w =>
      rw [sIdeleLog_apply_inl, hg₀_inf]
      dsimp [g₀_inf]
      by_cases hw : w = v₀
      · subst hw
        simp only [dite_true, hu₀_norm, Real.log_exp]
      · simp only [dite_eq_right_iff.mpr (fun h ↦ (hw h).elim),
          completionNormalizedAbsValue_completionNormSection]
        exact Real.log_exp _
    | inr v =>
      rw [sIdeleLog_apply_inr, hg₀_fin]
      have hy0v : y₀.1.1 (Sum.inr v) = 0 := y₀.2 v
      dsimp [g₀_fin, z₀]
      rw [hy0v, add_zero, coe_sIdeleLogNormOne, coe_sUnitNormOneEmbedding, sIdeleLog_apply_inr]
  have hg₀_norm1 : g₀_raw ∈ sIdeleNormOne K S := by
    rw [mem_sIdeleNormOne_iff_sum_sIdeleLog_eq_zero, hg₀_log]
    exact (mem_sLogHyperplane_iff K S).mp z₀.2
  let g₀ : sIdeleNormOne K S := ⟨g₀_raw, hg₀_norm1⟩
  obtain ⟨V', hV'_open, hV'_eq⟩ := isOpen_induced_iff.mp hV_open
  let W_fin : Set (sIdeleNormOne K S) :=
    ⋂ v : S, (fun g : sIdeleNormOne K S ↦ sIdeleFiniteCoord K S v (g : SIdeleGroup K S)) ⁻¹'
      {u : (v.1.adicCompletion K)ˣ | ‖(u : v.1.adicCompletion K)‖ =
        ‖(g₀_fin v : v.1.adicCompletion K)‖}
  let W_log : Set (sIdeleNormOne K S) :=
    (fun g : sIdeleNormOne K S ↦
      sIdeleLogNormOne K S (Additive.ofMul g) -
        sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀))) ⁻¹' V'
  let W_arg : Set (sIdeleNormOne K S) :=
    (fun g : sIdeleNormOne K S ↦ sIdeleInfiniteCoord K S v₀ (g : SIdeleGroup K S)) ⁻¹' U
  let W : Set (sIdeleNormOne K S) := W_fin ∩ W_log ∩ W_arg
  have hW_open : IsOpen W := by
    refine ((isOpen_iInter_of_finite fun v ↦ ?_).inter ?_).inter ?_
    · exact (isOpen_setOf_norm_eq_finite K v.1 (g₀_fin v)).preimage
        ((continuous_sIdeleFiniteCoord K S v).comp continuous_subtype_val)
    · exact hV'_open.preimage
        (((continuous_sIdeleLogNormOne K S).comp continuous_ofMul).sub continuous_const)
    · exact hU_open.preimage
        ((continuous_sIdeleInfiniteCoord K S v₀).comp continuous_subtype_val)
  have hW_sub : W ⊆ sIdeleFundamentalDomainZero K S hε v₀ := by
    intro g ⟨⟨hg_fin, hg_log⟩, hg_arg⟩
    refine ⟨?_, hU_arg _ hg_arg⟩
    have hdiff_mem : sIdeleLogNormOne K S (Additive.ofMul g) -
        sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)) ∈ Hinf := by
      intro v
      have hv_eq : ‖(sIdeleFiniteCoord K S v (g : SIdeleGroup K S) : v.1.adicCompletion K)‖ =
          ‖(g₀_fin v : v.1.adicCompletion K)‖ :=
        Set.mem_iInter.mp hg_fin v
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply, coe_sIdeleLogNormOne, coe_sIdeleLogNormOne,
        coe_sUnitNormOneEmbedding, sIdeleLog_apply_inr, sIdeleLog_apply_inr, hv_eq]
      simp [g₀_fin]
    let y : Hinf := ⟨sIdeleLogNormOne K S (Additive.ofMul g) -
      sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)), hdiff_mem⟩
    have hyV : y ∈ V := by rw [← hV'_eq]; exact hg_log
    have hyA : y ∈ A ξ₀ := hV_sub hyV
    have hadd : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)) + y.1 =
        sIdeleLogNormOne K S (Additive.ofMul g) := add_sub_cancel _ _
    exact hadd ▸ hyA
  have hg₀_mem : g₀ ∈ W := by
    refine ⟨⟨Set.mem_iInter.mpr fun v ↦ ?_, ?_⟩, ?_⟩
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, g₀, hg₀_fin]
    · have hdiff : sIdeleLogNormOne K S (Additive.ofMul g₀) -
          sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)) = y₀.1 := by
        have h1 : sIdeleLogNormOne K S (Additive.ofMul g₀) = z₀ := by
          apply Subtype.ext
          rw [coe_sIdeleLogNormOne]
          exact hg₀_log
        rw [h1]
        exact add_sub_cancel_left _ _
      change sIdeleLogNormOne K S (Additive.ofMul g₀) -
        sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₀)) ∈ V'
      rw [hdiff]
      have : y₀ ∈ (Subtype.val : Hinf → sLogHyperplane K S) ⁻¹' V' := hV'_eq.symm ▸ hy₀_mem
      exact this
    · change sIdeleInfiniteCoord K S v₀ g₀_raw ∈ U
      rw [hg₀_inf]
      simpa [g₀_inf] using hu₀_mem
  exact ⟨g₀, mem_interior.mpr ⟨W, hW_sub, hW_open, hg₀_mem⟩⟩

/-- **Proposition A.2.4.4 (2a)**: every norm-one `S`-idele `g ∈ GL_1(A_{K,S})¹` has a unique
`S`-unit translate `ξ · g ∈ E_{S,0}`. -/
theorem existsUnique_sUnit_mul_mem_sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) (g : sIdeleNormOne K S) :
    ∃! ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      sUnitNormOneEmbedding K S ξ * g ∈ sIdeleFundamentalDomainZero K S hε v₀ := by
  obtain ⟨ξ₁, hξ₁⟩ :=
    exists_add_sUnitLog_mem_sLogParallelotope K S hε (sIdeleLogNormOne K S (Additive.ofMul g))
  let g₁ : sIdeleNormOne K S := sUnitNormOneEmbedding K S ξ₁ * g
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_uniq⟩ :=
    existsUnique_torsion_sUnit_posArg_mem_Ico K S v₀
      (sIdeleInfiniteCoord K S v₀ (g₁ : SIdeleGroup K S))
  have hlog_tors (ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
      sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ζ.1)) = 0 := by
    apply (sLogHyperplaneEquiv K S).injective
    rw [sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit, map_zero, logEmbedding_eq_zero_iff]
    exact ζ.2
  have hcoord_mul (ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
      (sIdeleInfiniteCoord K S v₀
        ((sUnitNormOneEmbedding K S (ζ * ξ₁) * g : sIdeleNormOne K S) : SIdeleGroup K S) :
          v₀.Completion) =
        algebraMap K v₀.Completion ((ζ : Kˣ) : K) *
          (sIdeleInfiniteCoord K S v₀ (g₁ : SIdeleGroup K S) : v₀.Completion) := by
    rw [map_mul, mul_assoc]
    change (sIdeleInfiniteCoord K S v₀
      ((sUnitNormOneEmbedding K S ζ : SIdeleGroup K S) * (g₁ : SIdeleGroup K S)) :
        v₀.Completion) = _
    rw [map_mul, Units.val_mul, coe_sUnitNormOneEmbedding, coe_sUnitEmbedding_infinite]
  refine ⟨ζ₀.1 * ξ₁, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [ofMul_mul, map_mul, ofMul_mul, map_add, map_add, hlog_tors ζ₀, zero_add]
      exact hξ₁
    · rw [hcoord_mul ζ₀.1]
      exact hζ₀_mem
  · intro ξ hξ
    have hlog₁ : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) +
        sIdeleLogNormOne K S (Additive.ofMul g) ∈ sLogParallelotope K S hε := by
      simpa [ofMul_mul, map_add] using hξ.1
    have htors : ξ * ξ₁⁻¹ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
      mul_inv_mem_torsion_of_add_sUnitLog_mem_sLogParallelotope K S hε hlog₁ hξ₁
    let ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := ⟨ξ * ξ₁⁻¹, htors⟩
    have hξ_eq : ξ = ζ.1 * ξ₁ := by simp [ζ]
    have hζ_mem : posArg (InfinitePlace.Completion.extensionEmbedding v₀
        (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K) *
          (sIdeleInfiniteCoord K S v₀ (g₁ : SIdeleGroup K S) : v₀.Completion))) ∈
        Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K) := by
      rw [← hcoord_mul ζ.1, ← hξ_eq]
      exact hξ.2
    have hζ_eq : ζ = ζ₀ := hζ₀_uniq ζ hζ_mem
    rw [hξ_eq, hζ_eq]

/-- **Proposition A.2.4.4 (2, eq. A.2.4.9)**: `GL_1(A_{K,S})¹ = ⋃_{ξ ∈ 𝒪_{K,S}ˣ} ξ · E_{S,0}`. -/
theorem iUnion_sUnit_mul_sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (⋃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      (fun g : sIdeleNormOne K S ↦ sUnitNormOneEmbedding K S ξ * g) ''
        sIdeleFundamentalDomainZero K S hε v₀) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro g
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sUnit_mul_mem_sIdeleFundamentalDomainZero K S hε v₀ g
  refine Set.mem_iUnion.mpr ⟨ξ⁻¹, sUnitNormOneEmbedding K S ξ * g, hξ, ?_⟩
  dsimp only
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Proposition A.2.4.4 (2, eq. A.2.4.10)**: distinct `S`-unit translates of `E_{S,0}` are
pairwise disjoint. -/
theorem disjoint_sUnit_mul_sIdeleFundamentalDomainZero {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K)
    {ξ₁ ξ₂ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K} (hne : ξ₁ ≠ ξ₂) :
    Disjoint
      ((fun g : sIdeleNormOne K S ↦ sUnitNormOneEmbedding K S ξ₁ * g) ''
        sIdeleFundamentalDomainZero K S hε v₀)
      ((fun g : sIdeleNormOne K S ↦ sUnitNormOneEmbedding K S ξ₂ * g) ''
        sIdeleFundamentalDomainZero K S hε v₀) := by
  rw [Set.disjoint_left]
  rintro g ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  dsimp only at heq
  have h1 : sUnitNormOneEmbedding K S ξ₁⁻¹ * (sUnitNormOneEmbedding K S ξ₁ * g₁) ∈
      sIdeleFundamentalDomainZero K S hε v₀ := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : sUnitNormOneEmbedding K S ξ₂⁻¹ * (sUnitNormOneEmbedding K S ξ₁ * g₁) ∈
      sIdeleFundamentalDomainZero K S hε v₀ := by
    rw [← heq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hg₂
  exact hne (inv_injective
    ((existsUnique_sUnit_mul_mem_sIdeleFundamentalDomainZero K S hε v₀ _).unique h1 h2))

/-- The `S`-unit subgroup inside `GL_1(A_{K,S})¹`. -/
def sUnitNormOneSubgroup : Subgroup (sIdeleNormOne K S) :=
  (sUnitNormOneEmbedding K S).range

/-- **Discreteness of `𝒪_{K,S}ˣ` in `GL_1(A_{K,S})¹`**: the image of `𝒪_{K,S}ˣ` is a discrete
subgroup of `GL_1(A_{K,S})¹`. -/
instance discreteTopology_sUnitNormOneSubgroup :
    DiscreteTopology (sUnitNormOneSubgroup K S) := by
  classical
  have h0_open : IsOpen ({0} : Set (unitLattice S)) := isOpen_discrete _
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp h0_open
  have h0U : (0 : logSpace S) ∈ U := by
    have : (0 : unitLattice S) ∈ (Subtype.val : unitLattice S → _) ⁻¹' U := by
      rw [hU_eq]; rfl
    exact this
  let φ : sIdeleNormOne K S → logSpace S :=
    fun g ↦ sLogHyperplaneEquiv K S (sIdeleLogNormOne K S (Additive.ofMul g))
  have hφ_cont : Continuous φ :=
    (LinearMap.continuous_of_finiteDimensional (sLogHyperplaneEquiv K S).toLinearMap).comp
      ((continuous_sIdeleLogNormOne K S).comp continuous_ofMul)
  let V : Set (sIdeleNormOne K S) := φ ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage hφ_cont
  let T : Set (sIdeleNormOne K S) :=
    (fun ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ↦
      sUnitNormOneEmbedding K S ζ.1) '' Set.univ
  have hT_fin : T.Finite := Set.finite_univ.image _
  have hV_inter : V ∩ (sUnitNormOneSubgroup K S : Set (sIdeleNormOne K S)) ⊆ T := by
    rintro g ⟨hgV, ξ, rfl⟩
    have hmemU : logEmbedding S (Additive.ofMul ξ) ∈ U := by
      simpa [V, φ, sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit] using hgV
    have hmem_lat : logEmbedding S (Additive.ofMul ξ) ∈ unitLattice S :=
      mem_unitLattice_iff.mpr ⟨ξ, rfl⟩
    have hzero : (⟨logEmbedding S (Additive.ofMul ξ), hmem_lat⟩ : unitLattice S) = 0 := by
      have : (⟨logEmbedding S (Additive.ofMul ξ), hmem_lat⟩ : unitLattice S) ∈
          (Subtype.val : unitLattice S → _) ⁻¹' U := hmemU
      rw [hU_eq] at this
      exact this
    have htors : ξ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
      (logEmbedding_eq_zero_iff S).mp (congrArg Subtype.val hzero)
    exact ⟨⟨ξ, htors⟩, Set.mem_univ _, rfl⟩
  let W : Set (sIdeleNormOne K S) := V \ (T \ {1})
  have hW_open : IsOpen W := hV_open.sdiff hT_fin.sdiff.isClosed
  have hW_eq : (Subtype.val : sUnitNormOneSubgroup K S → sIdeleNormOne K S) ⁻¹' W = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one, W,
      Set.mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨hgV, hnot⟩
      exact hnot (hV_inter ⟨hgV, hg⟩)
    · intro h1
      have hg1 : g = 1 := Subtype.ext h1
      subst hg1
      exact ⟨by simpa [V, φ] using h0U, fun _ ↦ rfl⟩
  have h1_open : IsOpen ({1} : Set (sUnitNormOneSubgroup K S)) := by
    rw [← hW_eq]
    exact hW_open.preimage continuous_subtype_val
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hmul : {x} = (fun y : sUnitNormOneSubgroup K S ↦ x⁻¹ * y) ⁻¹' {1} := by
    ext y
    simp [eq_comm]
  rw [hmul]
  exact h1_open.preimage (continuous_const.mul continuous_id)

/-- The `S`-unit subgroup `𝒪_{K,S}ˣ` is closed in `GL_1(A_{K,S})¹`. -/
theorem isClosed_sUnitNormOneSubgroup :
    IsClosed (sUnitNormOneSubgroup K S : Set (sIdeleNormOne K S)) :=
  (sUnitNormOneSubgroup K S).isClosed_of_discreteTopology

/-- **Proposition A.2.4.4 (3, eq. A.2.4.11)**: local finiteness of `S`-unit translates of
`closure E_{S,0}` inside `GL_1(A_{K,S})¹`. -/
theorem finite_sUnit_mul_closure_sIdeleFundamentalDomainZero_inter {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) {L : Set (sIdeleNormOne K S)} (hL : IsCompact L) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
      (((fun g : sIdeleNormOne K S ↦ sUnitNormOneEmbedding K S ξ * g) ''
        closure (sIdeleFundamentalDomainZero K S hε v₀)) ∩ L).Nonempty}.Finite := by
  have hC : IsCompact (closure (sIdeleFundamentalDomainZero K S hε v₀)) :=
    isCompact_closure_sIdeleFundamentalDomainZero K S hε v₀
  have hK : IsCompact ((fun p : sIdeleNormOne K S × sIdeleNormOne K S ↦ p.1 * p.2⁻¹) '' (L ×ˢ
      closure (sIdeleFundamentalDomainZero K S hε v₀))) :=
    (hL.prod hC).image (continuous_fst.mul continuous_snd.inv)
  have hfin_sub : ((fun p : sIdeleNormOne K S × sIdeleNormOne K S ↦ p.1 * p.2⁻¹) '' (L ×ˢ
      closure (sIdeleFundamentalDomainZero K S hε v₀)) ∩
      (sUnitNormOneSubgroup K S : Set (sIdeleNormOne K S))).Finite := by
    have hcomp_inter := hK.inter_right (isClosed_sUnitNormOneSubgroup K S)
    have hdisc : IsDiscrete ((fun p : sIdeleNormOne K S × sIdeleNormOne K S ↦ p.1 * p.2⁻¹) ''
        (L ×ˢ closure (sIdeleFundamentalDomainZero K S hε v₀)) ∩
        (sUnitNormOneSubgroup K S : Set (sIdeleNormOne K S))) :=
      (isDiscrete_iff_discreteTopology.mpr (discreteTopology_sUnitNormOneSubgroup K S)).mono
        Set.inter_subset_right
    exact hcomp_inter.finite hdisc
  refine (hfin_sub.preimage (sUnitNormOneEmbedding_injective K S).injOn).subset ?_
  rintro ξ ⟨g, ⟨x, hx, rfl⟩, hgL⟩
  exact ⟨⟨(sUnitNormOneEmbedding K S ξ * x, x), ⟨hgL, hx⟩, by simp⟩, ⟨ξ, rfl⟩⟩

/-! ### Part 2: `I_{K,S}`, `I_{K,S}¹`, `E_{K,S}¹`, and Proposition A.2.4.4 (4) -/

/-- The subgroup `I_{K,S} ⊂ GL_1(𝔸_K)` of `S`-ideles (units at all finite places outside `S`). -/
def sIdelesSubgroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  (FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K)))).comap
    (IdeleGroup.toFiniteIdele (𝓞 K) K)

@[simp]
theorem mem_sIdelesSubgroup_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ sIdelesSubgroup K S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  simp only [sIdelesSubgroup, Subgroup.mem_comap, FiniteAdeleRing.mem_sIntegralUnits_iff,
    Finset.mem_coe, IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]

theorem continuous_toFiniteIdele :
    Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  have h : (IdeleGroup.toFiniteIdele (𝓞 K) K : IdeleGroup (𝓞 K) K → (FiniteAdeleRing (𝓞 K) K)ˣ) =
      Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) := by
    ext x
    simp [IdeleGroup.coe_toFiniteIdele]
  rw [h]
  exact continuous_snd.units_map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

theorem isOpen_sIdelesSubgroup : IsOpen (sIdelesSubgroup K S : Set (IdeleGroup (𝓞 K) K)) :=
  (TauCeti.isOpen_sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K)))).preimage
    (continuous_toFiniteIdele K)

theorem isClosed_sIdelesSubgroup : IsClosed (sIdelesSubgroup K S : Set (IdeleGroup (𝓞 K) K)) :=
  (sIdelesSubgroup K S).isClosed_of_isOpen (isOpen_sIdelesSubgroup K S)

/-- The norm-one idele group `GL_1(𝔸_K)¹ = ker(ideleNorm)`. -/
def ideleNormOne : Subgroup (IdeleGroup (𝓞 K) K) :=
  (ideleNorm (K := K)).ker

@[simp]
theorem mem_ideleNormOne_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ ideleNormOne K ↔ ideleNorm x = 1 :=
  Iff.rfl

theorem isClosed_ideleNormOne : IsClosed (ideleNormOne K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage (continuous_ideleNorm (K := K))

/-- The norm-one `S`-idele subgroup `I_{K,S}¹ = I_{K,S} ∩ GL_1(𝔸_K)¹`. -/
def sIdeleNormOneFull : Subgroup (IdeleGroup (𝓞 K) K) :=
  sIdelesSubgroup K S ⊓ ideleNormOne K

@[simp]
theorem mem_sIdeleNormOneFull_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ sIdeleNormOneFull K S ↔ x ∈ sIdelesSubgroup K S ∧ ideleNorm x = 1 :=
  Iff.rfl

theorem isClosed_sIdeleNormOneFull :
    IsClosed (sIdeleNormOneFull K S : Set (IdeleGroup (𝓞 K) K)) :=
  (isClosed_sIdelesSubgroup K S).inter (isClosed_ideleNormOne K)

/-- The product of local integral unit groups `∏_{v ∉ S} 𝒪_{K_v}ˣ`. -/
abbrev OutsideSIntegralUnits :=
  ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    (v.1.adicCompletionIntegers K).units

/-- Each local integral unit group `𝒪_{K_v}ˣ` is compact. -/
instance compactSpace_localIntegralUnits (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (v.adicCompletionIntegers K).units := by
  have hcomp_O : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr v.compactSpace_adicCompletionIntegers
  have hcomp_U : IsCompact ((v.adicCompletionIntegers K).units :
      Set (v.adicCompletion K)ˣ) :=
    Submonoid.units_isCompact hcomp_O
  exact isCompact_iff_compactSpace.mp hcomp_U

/-- The product `∏_{v ∉ S} 𝒪_{K_v}ˣ` is compact. -/
instance compactSpace_outsideSIntegralUnits : CompactSpace (OutsideSIntegralUnits K S) :=
  Pi.compactSpace

private lemma sIdelesInv_cofinite (p : SIdeleGroup K S × OutsideSIntegralUnits K S) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (@dite _ (v ∈ S) (Classical.dec _)
        (fun hv ↦ sIdeleFiniteCoord K S ⟨v, hv⟩ p.1) (fun hv ↦ (p.2 ⟨v, hv⟩).1)) ∈
        (v.adicCompletionIntegers K).units := by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  have hv' : v ∉ S := hv
  rw [dite_eq_right hv']
  exact (p.2 ⟨v, hv'⟩).2

/-- **Topological product decomposition of `I_{K,S}`**:
`I_{K,S} ≃ₜ* GL_1(A_{K,S}) × ∏_{v ∉ S} 𝒪_{K_v}ˣ`. -/
def sIdelesEquiv : sIdelesSubgroup K S ≃ₜ* SIdeleGroup K S × OutsideSIntegralUnits K S where
  toFun x :=
    ((sIdeleGroupCoordEquiv K S).symm
        (fun w ↦ w.ideleInfiniteCoord x.1, fun v ↦ v.1.ideleFiniteCoord x.1),
      fun v ↦ ⟨v.1.ideleFiniteCoord x.1,
        HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
          ((mem_sIdelesSubgroup_iff K S).mp x.2 v.1 v.2)⟩)
  invFun p :=
    ⟨ideleOfUnits (fun w ↦ sIdeleInfiniteCoord K S w p.1)
      (fun v ↦ @dite _ (v ∈ S) (Classical.dec _)
        (fun hv ↦ sIdeleFiniteCoord K S ⟨v, hv⟩ p.1) (fun hv ↦ (p.2 ⟨v, hv⟩).1))
      (sIdelesInv_cofinite K S p),
      (mem_sIdelesSubgroup_iff K S).mpr fun v hv ↦ by
        rw [ideleFiniteCoord_ideleOfUnits, dite_eq_right hv]
        exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
          (p.2 ⟨v, hv⟩).2⟩
  left_inv x := by
    apply Subtype.ext
    apply IdeleGroup.ext
    · intro w
      rw [ideleInfiniteCoord_ideleOfUnits, ← sIdeleGroupCoordEquiv_apply_fst,
        ContinuousMulEquiv.apply_symm_apply]
    · intro v
      rw [ideleFiniteCoord_ideleOfUnits]
      split_ifs with hv
      · rw [← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]
      · rfl
  right_inv p := by
    apply Prod.ext
    · apply sIdeleGroup_ext K S
      · intro w
        rw [← sIdeleGroupCoordEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]
        dsimp only
        rw [ideleInfiniteCoord_ideleOfUnits]
      · intro v
        rw [← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]
        dsimp only
        rw [ideleFiniteCoord_ideleOfUnits, dite_eq_left v.2]
    · funext v
      apply Subtype.ext
      dsimp only
      rw [ideleFiniteCoord_ideleOfUnits, dite_eq_right v.2]
  map_mul' x y := by
    apply Prod.ext
    · apply sIdeleGroup_ext K S
      · intro w
        simp only [Prod.fst_mul, map_mul, Subgroup.coe_mul]
        rw [← sIdeleGroupCoordEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply,
          ← sIdeleGroupCoordEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply,
          ← sIdeleGroupCoordEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]
      · intro v
        simp only [Prod.fst_mul, map_mul, Subgroup.coe_mul]
        rw [← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply,
          ← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply,
          ← sIdeleGroupCoordEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]
    · ext v
      simp
  continuous_toFun := by
    have hinf_cont : Continuous fun x : sIdelesSubgroup K S ↦
        fun w : InfinitePlace K ↦ w.ideleInfiniteCoord x.1 := by
      refine continuous_pi fun w ↦ ?_
      have heq : (fun x : sIdelesSubgroup K S ↦ w.ideleInfiniteCoord x.1) =
          (fun p ↦ p.1 w) ∘ (IdeleGroup.localUnitsEquiv (𝓞 K) K) ∘ Subtype.val :=
        funext fun x ↦ (IdeleGroup.localUnitsEquiv_apply_fst x.1 w).symm
      rw [heq]
      exact ((continuous_apply w).comp continuous_fst).comp
        ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp continuous_subtype_val)
    have hfin_cont (v : HeightOneSpectrum (𝓞 K)) :
        Continuous fun x : sIdelesSubgroup K S ↦ v.ideleFiniteCoord x.1 := by
      have heq : (fun x : sIdelesSubgroup K S ↦ v.ideleFiniteCoord x.1) =
          (fun p ↦ p.2 v) ∘ (IdeleGroup.localUnitsEquiv (𝓞 K) K) ∘ Subtype.val :=
        funext fun x ↦ (IdeleGroup.localUnitsEquiv_apply_snd x.1 v).symm
      rw [heq]
      exact ((RestrictedProduct.continuous_eval v).comp continuous_snd).comp
        ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp continuous_subtype_val)
    exact ((sIdeleGroupCoordEquiv K S).symm.continuous.comp
        (hinf_cont.prodMk (continuous_pi fun v : S ↦ hfin_cont v.1))).prodMk
      (continuous_pi fun v ↦ (hfin_cont v.1).subtype_mk _)
  continuous_invFun := by
    have hproj_emb : Topology.IsEmbedding
        (fun x : sIdelesSubgroup K S ↦
          ((fun w : InfinitePlace K ↦ w.ideleInfiniteCoord x.1),
            (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ideleFiniteCoord x.1))) := by
      let e1 : IdeleGroup (𝓞 K) K ≃ₜ
          (∀ w : InfinitePlace K, w.Completionˣ) × (FiniteAdeleRing (𝓞 K) K)ˣ :=
        Homeomorph.prodUnits.trans
          (ContinuousMulEquiv.piUnits.toHomeomorph.prodCongr (Homeomorph.refl _))
      have he1_snd (x : IdeleGroup (𝓞 K) K) :
          (e1 x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
        apply Units.ext
        rw [IdeleGroup.coe_toFiniteIdele]
        rfl
      have hemb1 : Topology.IsEmbedding
          (fun x : sIdelesSubgroup K S ↦
            ((e1 x.1).1,
              (⟨IdeleGroup.toFiniteIdele (𝓞 K) K x.1, x.2⟩ :
                FiniteAdeleRing.sIntegralUnits (𝓞 K) K
                  (S : Set (HeightOneSpectrum (𝓞 K)))))) := by
        have hsub : Topology.IsEmbedding
            (fun p : (∀ w : InfinitePlace K, w.Completionˣ) ×
                FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) ↦
              (p.1, (p.2 : (FiniteAdeleRing (𝓞 K) K)ˣ))) :=
          Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
        refine hsub.of_comp_iff.mp ?_
        have hcomp_eq : (fun p : (∀ w : InfinitePlace K, w.Completionˣ) ×
                FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) ↦
              (p.1, (p.2 : (FiniteAdeleRing (𝓞 K) K)ˣ))) ∘
            (fun x : sIdelesSubgroup K S ↦
              ((e1 x.1).1,
                (⟨IdeleGroup.toFiniteIdele (𝓞 K) K x.1, x.2⟩ :
                  FiniteAdeleRing.sIntegralUnits (𝓞 K) K
                    (S : Set (HeightOneSpectrum (𝓞 K)))))) =
            e1 ∘ Subtype.val :=
          funext fun x ↦ Prod.ext rfl (he1_snd x.1).symm
        rw [hcomp_eq]
        exact e1.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      have h2 := (@Topology.IsEmbedding.id (∀ w : InfinitePlace K, w.Completionˣ) _).prodMap
        (FiniteAdeleRing.isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K) S.finite_toSet)
      have h2_eq : (fun x : sIdelesSubgroup K S ↦
            ((fun w : InfinitePlace K ↦ w.ideleInfiniteCoord x.1),
              (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ideleFiniteCoord x.1))) =
          (Prod.map id (fun y : FiniteAdeleRing.sIntegralUnits (𝓞 K) K
              (S : Set (HeightOneSpectrum (𝓞 K))) ↦
              ⇑(FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K y.1))) ∘
            (fun x : sIdelesSubgroup K S ↦
              ((e1 x.1).1,
                (⟨IdeleGroup.toFiniteIdele (𝓞 K) K x.1, x.2⟩ :
                  FiniteAdeleRing.sIntegralUnits (𝓞 K) K
                    (S : Set (HeightOneSpectrum (𝓞 K)))))) := by
        funext x
        refine Prod.ext (funext fun w ↦ Units.ext ?_) (funext fun v ↦ Units.ext ?_)
        · dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
          rw [InfinitePlace.coe_ideleInfiniteCoord]
          rfl
        · dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
          rw [HeightOneSpectrum.coe_ideleFiniteCoord,
            FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, IdeleGroup.coe_toFiniteIdele]
      rw [h2_eq]
      exact h2.comp hemb1
    rw [hproj_emb.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun w ↦ ?_
      exact ((continuous_sIdeleInfiniteCoord K S w).comp continuous_fst).congr fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [ideleInfiniteCoord_ideleOfUnits]
    · refine continuous_pi fun v ↦ ?_
      by_cases hv : v ∈ S
      · exact ((continuous_sIdeleFiniteCoord K S ⟨v, hv⟩).comp continuous_fst).congr fun p ↦ by
          dsimp only [Function.comp_apply]
          rw [ideleFiniteCoord_ideleOfUnits, dite_eq_left hv]
      · exact (continuous_subtype_val.comp
          ((continuous_apply (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})).comp
            continuous_snd)).congr fun p ↦ by
          dsimp only [Function.comp_apply]
          rw [ideleFiniteCoord_ideleOfUnits, dite_eq_right hv]

@[simp]
theorem sIdelesEquiv_fst_infinite (x : sIdelesSubgroup K S) (w : InfinitePlace K) :
    sIdeleInfiniteCoord K S w (sIdelesEquiv K S x).1 = w.ideleInfiniteCoord x.1 := by
  rw [← sIdeleGroupCoordEquiv_apply_fst]
  change ((sIdeleGroupCoordEquiv K S) ((sIdeleGroupCoordEquiv K S).symm _)).1 w = _
  rw [ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem sIdelesEquiv_fst_finite (x : sIdelesSubgroup K S) (v : S) :
    sIdeleFiniteCoord K S v (sIdelesEquiv K S x).1 = v.1.ideleFiniteCoord x.1 := by
  rw [← sIdeleGroupCoordEquiv_apply_snd]
  change ((sIdeleGroupCoordEquiv K S) ((sIdeleGroupCoordEquiv K S).symm _)).2 v = _
  rw [ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem sIdelesEquiv_snd (x : sIdelesSubgroup K S)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    ((sIdelesEquiv K S x).2 v : (v.1.adicCompletion K)ˣ) = v.1.ideleFiniteCoord x.1 := by
  rfl

/-- On an `S`-idele `x ∈ I_{K,S}`, the global idele norm coincides with the `S`-idelic norm of
its `GL_1(A_{K,S})`-component. -/
theorem ideleNorm_eq_sIdeleNorm (x : sIdelesSubgroup K S) :
    ideleNorm (x : IdeleGroup (𝓞 K) K) = sIdeleNorm K S (sIdelesEquiv K S x).1 := by
  ext
  rw [coe_ideleNorm, coe_sIdeleNorm, sIdeleNormAux_def]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [sIdelesEquiv_fst_infinite]
  · have hout : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        ‖(v.ideleFiniteCoord x.1 : v.adicCompletion K)‖ = 1 := fun v hv ↦ by
      rw [FinitePlace.norm_def v, (mem_sIdelesSubgroup_iff K S).mp x.2 v hv, map_one,
        NNReal.coe_one]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv ↦ by
      by_contra hnot
      exact hv (hout v hnot))]
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [sIdelesEquiv_fst_finite]

private lemma sIdeleNormOneFullEquiv_toFun_mem (x : sIdeleNormOneFull K S) :
    (sIdelesEquiv K S ⟨x.1, x.2.1⟩).1 ∈ sIdeleNormOne K S := by
  rw [mem_sIdeleNormOne_iff, ← ideleNorm_eq_sIdeleNorm K S ⟨x.1, x.2.1⟩]
  exact x.2.2

private lemma sIdeleNormOneFullEquiv_invFun_mem
    (p : sIdeleNormOne K S × OutsideSIntegralUnits K S) :
    ((sIdelesEquiv K S).symm (p.1.1, p.2)).1 ∈ sIdeleNormOneFull K S :=
  ⟨((sIdelesEquiv K S).symm (p.1.1, p.2)).2, by
    change ideleNorm ((sIdelesEquiv K S).symm (p.1.1, p.2) : IdeleGroup (𝓞 K) K) = 1
    rw [ideleNorm_eq_sIdeleNorm K S ((sIdelesEquiv K S).symm (p.1.1, p.2)),
      ContinuousMulEquiv.apply_symm_apply]
    exact (mem_sIdeleNormOne_iff K S).mp p.1.2⟩

/-- **Topological product decomposition of `I_{K,S}¹`**:
`I_{K,S}¹ ≃ₜ* GL_1(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_{K_v}ˣ`. -/
def sIdeleNormOneFullEquiv :
    sIdeleNormOneFull K S ≃ₜ* sIdeleNormOne K S × OutsideSIntegralUnits K S where
  toFun x :=
    (⟨(sIdelesEquiv K S ⟨x.1, x.2.1⟩).1, sIdeleNormOneFullEquiv_toFun_mem K S x⟩,
      (sIdelesEquiv K S ⟨x.1, x.2.1⟩).2)
  invFun p :=
    ⟨((sIdelesEquiv K S).symm (p.1.1, p.2)).1, sIdeleNormOneFullEquiv_invFun_mem K S p⟩
  left_inv x := by
    apply Subtype.ext
    change ((sIdelesEquiv K S).symm (sIdelesEquiv K S ⟨x.1, x.2.1⟩)).1 = x.1
    rw [(sIdelesEquiv K S).symm_apply_apply]
  right_inv p := by
    have h := (sIdelesEquiv K S).apply_symm_apply (p.1.1, p.2)
    have h1 : (sIdelesEquiv K S ((sIdelesEquiv K S).symm (p.1.1, p.2))).1 = p.1.1 :=
      congrArg Prod.fst h
    have h2 : (sIdelesEquiv K S ((sIdelesEquiv K S).symm (p.1.1, p.2))).2 = p.2 :=
      congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  map_mul' x y := by
    let incl : sIdeleNormOneFull K S →* sIdelesSubgroup K S := Subgroup.inclusion inf_le_left
    have hm : sIdelesEquiv K S (incl (x * y)) =
        sIdelesEquiv K S (incl x) * sIdelesEquiv K S (incl y) := by
      rw [map_mul, map_mul]
    have hm1 : (sIdelesEquiv K S (incl (x * y))).1 =
        (sIdelesEquiv K S (incl x)).1 * (sIdelesEquiv K S (incl y)).1 :=
      congrArg Prod.fst hm
    have hm2 : (sIdelesEquiv K S (incl (x * y))).2 =
        (sIdelesEquiv K S (incl x)).2 * (sIdelesEquiv K S (incl y)).2 :=
      congrArg Prod.snd hm
    exact Prod.ext (Subtype.ext hm1) hm2
  continuous_toFun := by
    have hsub : Continuous (fun x : sIdeleNormOneFull K S ↦
        (⟨x.1, x.2.1⟩ : sIdelesSubgroup K S)) :=
      continuous_subtype_val.subtype_mk fun x ↦ x.2.1
    have hcomp := (sIdelesEquiv K S).continuous.comp hsub
    exact ((continuous_fst.comp hcomp).subtype_mk
      (sIdeleNormOneFullEquiv_toFun_mem K S)).prodMk (continuous_snd.comp hcomp)
  continuous_invFun := by
    have hcomp : Continuous (fun p : sIdeleNormOne K S × OutsideSIntegralUnits K S ↦
        ((sIdelesEquiv K S).symm (p.1.1, p.2)).1) :=
      continuous_subtype_val.comp ((sIdelesEquiv K S).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    exact hcomp.subtype_mk (sIdeleNormOneFullEquiv_invFun_mem K S)

/-- Embedding of `S`-units `𝒪_{K,S}ˣ` into `I_{K,S}` via the principal idele embedding. -/
def sUnitToSIdeles : (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* sIdelesSubgroup K S :=
  ((IdeleGroup.unitEmbedding (𝓞 K) K).comp
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype).codRestrict (sIdelesSubgroup K S)
    fun ξ ↦ (mem_sIdelesSubgroup_iff K S).mpr
      ((IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := 𝓞 K)
        (T := (S : Set (HeightOneSpectrum (𝓞 K)))) ξ.1).mpr ξ.2)

@[simp]
theorem coe_sUnitToSIdeles (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sUnitToSIdeles K S ξ : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 := by
  rfl

/-- Embedding of `S`-units `𝒪_{K,S}ˣ` into `I_{K,S}¹`. -/
def sUnitToSIdeleNormOneFull :
    (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* sIdeleNormOneFull K S :=
  ((IdeleGroup.unitEmbedding (𝓞 K) K).comp
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype).codRestrict (sIdeleNormOneFull K S)
    fun ξ ↦ ⟨(sUnitToSIdeles K S ξ).2, ideleNorm_unitEmbedding ξ.1⟩

@[simp]
theorem coe_sUnitToSIdeleNormOneFull (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sUnitToSIdeleNormOneFull K S ξ : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 := by
  rfl

/-- Under `sIdeleNormOneFullEquiv`, the first coordinate of an embedded `S`-unit `ξ` is
`sUnitNormOneEmbedding K S ξ`. -/
@[simp]
theorem sIdeleNormOneFullEquiv_sUnit_fst (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sIdeleNormOneFullEquiv K S (sUnitToSIdeleNormOneFull K S ξ)).1 =
      sUnitNormOneEmbedding K S ξ := by
  apply Subtype.ext
  apply sIdeleGroup_ext K S
  · intro w
    apply Units.ext
    change (sIdeleInfiniteCoord K S w
      (sIdelesEquiv K S ⟨IdeleGroup.unitEmbedding (𝓞 K) K ξ.1, _⟩).1 : w.Completion) = _
    rw [sIdelesEquiv_fst_infinite, InfinitePlace.ideleInfiniteCoord_unitEmbedding,
      coe_sUnitNormOneEmbedding, coe_sUnitEmbedding_infinite]
    rfl
  · intro v
    apply Units.ext
    change (sIdeleFiniteCoord K S v
      (sIdelesEquiv K S ⟨IdeleGroup.unitEmbedding (𝓞 K) K ξ.1, _⟩).1 : v.1.adicCompletion K) = _
    rw [sIdelesEquiv_fst_finite, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
      coe_sUnitNormOneEmbedding, coe_sUnitEmbedding_finite]
    rfl

/-- The product fundamental domain `E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ` inside `I_{K,S}¹`. -/
def sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) : Set (sIdeleNormOneFull K S) :=
  (sIdeleNormOneFullEquiv K S) ⁻¹' (sIdeleFundamentalDomainZero K S hε v₀ ×ˢ Set.univ)

theorem isCompact_closure_sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    IsCompact (closure (sIdeleUnitProductDomain K S hε v₀)) := by
  have heq : closure (sIdeleUnitProductDomain K S hε v₀) =
      (sIdeleNormOneFullEquiv K S).toHomeomorph ⁻¹'
        (closure (sIdeleFundamentalDomainZero K S hε v₀) ×ˢ Set.univ) := by
    rw [← closure_univ, ← closure_prod_eq,
      (sIdeleNormOneFullEquiv K S).toHomeomorph.preimage_closure]
    rfl
  rw [heq]
  exact (sIdeleNormOneFullEquiv K S).toHomeomorph.isCompact_preimage.mpr
    ((isCompact_closure_sIdeleFundamentalDomainZero K S hε v₀).prod isCompact_univ)

theorem nonempty_interior_sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (interior (sIdeleUnitProductDomain K S hε v₀)).Nonempty := by
  have heq : interior (sIdeleUnitProductDomain K S hε v₀) =
      (sIdeleNormOneFullEquiv K S).toHomeomorph ⁻¹'
        (interior (sIdeleFundamentalDomainZero K S hε v₀) ×ˢ Set.univ) := by
    rw [← interior_univ, ← interior_prod_eq,
      (sIdeleNormOneFullEquiv K S).toHomeomorph.preimage_interior]
    rfl
  rw [heq]
  obtain ⟨g₀, hg₀⟩ := nonempty_interior_sIdeleFundamentalDomainZero K S hε v₀
  refine ⟨(sIdeleNormOneFullEquiv K S).symm (g₀, 1), ?_⟩
  rw [Set.mem_preimage]
  change sIdeleNormOneFullEquiv K S ((sIdeleNormOneFullEquiv K S).symm (g₀, 1)) ∈
    interior (sIdeleFundamentalDomainZero K S hε v₀) ×ˢ Set.univ
  rw [(sIdeleNormOneFullEquiv K S).apply_symm_apply]
  exact ⟨hg₀, trivial⟩

/-- **Proposition A.2.4.4 (4 on `I_{K,S}¹`)**: exact unique tiling of `I_{K,S}¹` by
`𝒪_{K,S}ˣ`-translates of `E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ`. -/
theorem existsUnique_sUnit_mul_mem_sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) (x : sIdeleNormOneFull K S) :
    ∃! ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      sUnitToSIdeleNormOneFull K S ξ * x ∈ sIdeleUnitProductDomain K S hε v₀ := by
  simpa only [sIdeleUnitProductDomain, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
    map_mul, Prod.fst_mul, sIdeleNormOneFullEquiv_sUnit_fst] using
    existsUnique_sUnit_mul_mem_sIdeleFundamentalDomainZero K S hε v₀
      (sIdeleNormOneFullEquiv K S x).1

theorem iUnion_sUnit_mul_sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (⋃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      (fun x : sIdeleNormOneFull K S ↦ sUnitToSIdeleNormOneFull K S ξ * x) ''
        sIdeleUnitProductDomain K S hε v₀) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sUnit_mul_mem_sIdeleUnitProductDomain K S hε v₀ x
  refine Set.mem_iUnion.mpr ⟨ξ⁻¹, sUnitToSIdeleNormOneFull K S ξ * x, hξ, ?_⟩
  dsimp only
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem disjoint_sUnit_mul_sIdeleUnitProductDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K)
    {ξ₁ ξ₂ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K} (hne : ξ₁ ≠ ξ₂) :
    Disjoint
      ((fun x : sIdeleNormOneFull K S ↦ sUnitToSIdeleNormOneFull K S ξ₁ * x) ''
        sIdeleUnitProductDomain K S hε v₀)
      ((fun x : sIdeleNormOneFull K S ↦ sUnitToSIdeleNormOneFull K S ξ₂ * x) ''
        sIdeleUnitProductDomain K S hε v₀) := by
  rw [Set.disjoint_left]
  rintro x ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  dsimp only at heq
  have h1 : sUnitToSIdeleNormOneFull K S ξ₁⁻¹ * (sUnitToSIdeleNormOneFull K S ξ₁ * x₁) ∈
      sIdeleUnitProductDomain K S hε v₀ := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : sUnitToSIdeleNormOneFull K S ξ₂⁻¹ * (sUnitToSIdeleNormOneFull K S ξ₁ * x₁) ∈
      sIdeleUnitProductDomain K S hε v₀ := by
    rw [← heq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hx₂
  exact hne (inv_injective ((existsUnique_sUnit_mul_mem_sIdeleUnitProductDomain K S hε v₀ _).unique
    h1 h2))

theorem finite_sUnit_mul_closure_sIdeleUnitProductDomain_inter {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) {L : Set (sIdeleNormOneFull K S)} (hL : IsCompact L) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K |
      (((fun x : sIdeleNormOneFull K S ↦ sUnitToSIdeleNormOneFull K S ξ * x) ''
        closure (sIdeleUnitProductDomain K S hε v₀)) ∩ L).Nonempty}.Finite := by
  let L₀ : Set (sIdeleNormOne K S) := (Prod.fst ∘ sIdeleNormOneFullEquiv K S) '' L
  have hL₀ : IsCompact L₀ :=
    hL.image (continuous_fst.comp (sIdeleNormOneFullEquiv K S).continuous)
  refine (finite_sUnit_mul_closure_sIdeleFundamentalDomainZero_inter K S hε v₀ hL₀).subset ?_
  rintro ξ ⟨y, ⟨x, hx, rfl⟩, hyL⟩
  have hcl : closure (sIdeleUnitProductDomain K S hε v₀) =
      (sIdeleNormOneFullEquiv K S).toHomeomorph ⁻¹'
        (closure (sIdeleFundamentalDomainZero K S hε v₀) ×ˢ Set.univ) := by
    rw [← closure_univ, ← closure_prod_eq,
      (sIdeleNormOneFullEquiv K S).toHomeomorph.preimage_closure]
    rfl
  rw [hcl] at hx
  refine ⟨(sIdeleNormOneFullEquiv K S (sUnitToSIdeleNormOneFull K S ξ * x)).1, ?_,
    ⟨sUnitToSIdeleNormOneFull K S ξ * x, hyL, rfl⟩⟩
  refine ⟨(sIdeleNormOneFullEquiv K S x).1, hx.1, ?_⟩
  rw [map_mul, Prod.fst_mul, sIdeleNormOneFullEquiv_sUnit_fst]

end NumberField.AdelicAnalysis
