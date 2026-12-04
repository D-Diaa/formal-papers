/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.Orientation.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
import TauCeti.Geometry.Manifold.Morse.Inequalities
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Topology

/-!
# Level-Set Circle Parametrizations and Saddle Crossing Signs on Orientable Surfaces

This module provides the Euler-characteristic Morse count, smooth `2π`-periodic parametrizations
of regular level sets near a unique minimum or maximum, and the orientation-sign crossing lemma
for an adapted pseudo-gradient flow at an index-`1` saddle on an orientable surface.

## Main results

* `TauCeti.criticalCount_one_eq_betti_one`: for a Morse function with `c₀ = c₂ = 1` on a closed
  connected orientable surface, `c₁ = b₁(S; ℚ)`.
* `TauCeti.exists_level_circle_param`: smooth `2π`-periodic parametrization of a regular level set
  above a unique global minimum.
* `TauCeti.connectedSpace_level_of_unique_max`: connectedness of a regular level set below a unique
  global maximum.
* `TauCeti.deriv_stable_mul_neg_of_orientable`: on an orientable surface, the stable Morse
  coordinate along a regular level circle crosses `0` with opposite derivatives at the two hits of
  the saddle unstable manifold.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Morse indices and Euler characteristic -/

private lemma exists_two_indices_om :
    ∃ j0 j1 : Fin (finrank ℝ E2), j0 ≠ j1 ∧ ∀ i, i = j0 ∨ i = j1 := by
  have hdim : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let j0 : Fin (finrank ℝ E2) := ⟨0, by omega⟩
  let j1 : Fin (finrank ℝ E2) := ⟨1, by omega⟩
  refine ⟨j0, j1, fun h => by have hv := congrArg Fin.val h; dsimp only [j0, j1] at hv; omega,
    fun i => ?_⟩
  have hlt := i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext (by dsimp only [j1]; omega))

private lemma weight_eq_one_of_index_zero_om {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {m : S} (φ : MorseChart E2 f m)
    (h0 : manifoldMorseIndex (𝓡 2) f m = 0) (i : Fin (finrank ℝ E2)) :
    φ.weight i = 1 := by
  rcases φ.weight_eq_neg_one_or_eq_one i with hneg | hpos
  · exfalso
    have hmem : i ∈ {j | φ.weight j < 0} := by simp [hneg]
    have hempty : {j | φ.weight j < 0} = ∅ :=
      (Set.ncard_eq_zero (s := {j | φ.weight j < 0}) (Set.toFinite _)).1
        (φ.ncard_weight_neg.trans h0)
    rw [hempty] at hmem; exact hmem
  · exact hpos

public theorem exists_saddle_indices_om {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {f : S → ℝ} {q : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f q)
    (hq1 : manifoldMorseIndex (𝓡 2) f q = 1) :
    ∃ i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      i_u ≠ i_s ∧ φ.weight i_u = -1 ∧ φ.weight i_s = 1 ∧ ∀ i, i = i_u ∨ i = i_s := by
  obtain ⟨i_u, hi_u_eq⟩ := Set.ncard_eq_one.1 (φ.ncard_weight_neg.trans hq1)
  have hwu : φ.weight i_u = -1 := by
    have hmem : i_u ∈ {j | φ.weight j < 0} := by rw [hi_u_eq]; exact mem_singleton i_u
    rcases φ.weight_eq_neg_one_or_eq_one i_u with h | h
    · exact h
    · exfalso; linarith [show φ.weight i_u < 0 from hmem]
  obtain ⟨j0, j1, hj_ne, hj_all⟩ := exists_two_indices_om
  let i_s : Fin (finrank ℝ E2) := if i_u = j0 then j1 else j0
  have hi_ne : i_u ≠ i_s := by
    dsimp only [i_s]; split_ifs with h
    · rw [h]; exact hj_ne
    · exact h
  have hall : ∀ i, i = i_u ∨ i = i_s := fun i => by
    rcases hj_all i_u with hu | hu <;> rcases hj_all i with hi | hi
    · exact Or.inl (hi.trans hu.symm)
    · exact Or.inr (by simp [i_s, hu, hi])
    · exact Or.inr (by simp [i_s, hu, hi, hj_ne.symm])
    · exact Or.inl (hi.trans hu.symm)
  have hws : φ.weight i_s = 1 := by
    rcases φ.weight_eq_neg_one_or_eq_one i_s with hneg | hpos
    · exfalso
      have hmem : i_s ∈ {j | φ.weight j < 0} := by simp [hneg]
      rw [hi_u_eq, mem_singleton_iff] at hmem; exact hi_ne hmem.symm
    · exact hpos
  exact ⟨i_u, i_s, hi_ne, hwu, hws, hall⟩

public theorem pair_sum_eq {i0 i1 : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hne : i0 ≠ i1) (hall : ∀ i, i = i0 ∨ i = i1)
    (g : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) :
    ∑ i, g i = g i0 + g i1 := by
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i0, i1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall i
  rw [huniv, Finset.sum_pair hne]

public theorem criticalCount_one_eq_betti_one
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hO : Orientable (𝓡 2) S) {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (hc0 : criticalCount (𝓡 2) f 0 = 1) (hc2 : criticalCount (𝓡 2) f 2 = 1) :
    (criticalCount (𝓡 2) f 1).toNat =
      finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) := by
  have _ : PathConnectedSpace S := (𝓡 2).pathConnectedSpace S
  have hb0 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) = 1 := by
    rw [(asIso ((TopCat.of S).singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq]
    exact finrank_self ℚ
  obtain ⟨o⟩ := hO.nonempty_orientation
  have hfr : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let ho := (o.reindex (finCongr hfr)).toHomologicalOrientation hfr
  have hb2 : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S)) = 1 := by
    rw [(ho.rationalFundamentalClassEquiv hfr).symm.finrank_eq]
    exact finrank_self ℚ
  have heul := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq
    (k := ℚ) (V := ModuleCat.of ℚ ℚ) (n := 2) (by rw [hfr])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, finrank_self, Nat.cast_one, one_mul,
    hb0, hb2, hc0, hc2, ENat.toNat_one] at heul
  norm_num at heul
  omega

/-! ### Section 2: Level-set circle parametrization -/

/-- If `g : ℝ → ℝ` is smooth with `g 0 = c₀`, and `deriv g t = 1` whenever `γ t ∈ U` where
`U ⊇ f⁻¹[c₀, c₁]` is open and `c₀ + T ≤ c₁`, then `g t = c₀ + t` for all `t ∈ [0, T]`. -/
private lemma eq_add_of_deriv_eq_one_on_band {S : Type} [TopologicalSpace S]
    {f : S → ℝ} {γ : ℝ → S} {U : Set S} {c₀ c₁ T : ℝ}
    (hf_cont : Continuous f) (hγ_cont : Continuous γ) (hU_open : IsOpen U)
    (hband : f ⁻¹' Icc c₀ c₁ ⊆ U) (hT : 0 ≤ T) (hc : c₀ + T ≤ c₁)
    (h0 : f (γ 0) = c₀) (hderiv : ∀ t, γ t ∈ U → HasDerivAt (f ∘ γ) 1 t) :
    ∀ t ∈ Icc 0 T, f (γ t) = c₀ + t := by
  let A : Set (Icc (0 : ℝ) T) := {t | f (γ t.1) = c₀ + t.1}
  have hA_ne : A.Nonempty := ⟨⟨0, ⟨le_rfl, hT⟩⟩, by simp [A, h0]⟩
  have hA_closed : IsClosed A :=
    isClosed_eq ((hf_cont.comp hγ_cont).comp continuous_subtype_val)
      (continuous_const.add continuous_subtype_val)
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro t₀ ht₀
    have ht₀' : f (γ t₀.1) = c₀ + t₀.1 := ht₀
    have hmemU : γ t₀.1 ∈ U := hband ⟨by linarith [ht₀', t₀.2.1], by linarith [ht₀', t₀.2.2, hc]⟩
    have hpre_open : IsOpen (γ ⁻¹' U) := hU_open.preimage hγ_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 hpre_open t₀.1 hmemU
    refine ⟨Subtype.val ⁻¹' Ioo (t₀.1 - δ) (t₀.1 + δ), ?_,
      isOpen_Ioo.preimage continuous_subtype_val, ⟨by linarith, by linarith⟩⟩
    intro t ht
    have hsub : Ioo (t₀.1 - δ) (t₀.1 + δ) ⊆ γ ⁻¹' U := fun s hs =>
      hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    let h : ℝ → ℝ := fun s => f (γ s) - (c₀ + s)
    have hh_zero : ∀ s ∈ Ioo (t₀.1 - δ) (t₀.1 + δ), deriv h s = 0 := fun s hs => by
      have h1 := hderiv s (hsub hs)
      have h2 : HasDerivAt (fun x : ℝ => c₀ + x) 1 s := by
        simpa using (hasDerivAt_id s).const_add c₀
      simpa [h] using (h1.fun_sub h2).deriv
    have hdiff : DifferentiableOn ℝ h (Ioo (t₀.1 - δ) (t₀.1 + δ)) := fun s hs =>
      ((hderiv s (hsub hs)).fun_sub
        ((hasDerivAt_id s).const_add c₀)).differentiableAt.differentiableWithinAt
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hh_zero (show t.1 ∈ Ioo (t₀.1 - δ) (t₀.1 + δ) from ht)
      (show t₀.1 ∈ Ioo (t₀.1 - δ) (t₀.1 + δ) from ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩)
    change f (γ t.1) = c₀ + t.1
    dsimp only [h] at hconst
    linarith [ht₀', hconst]
  have hconn : ConnectedSpace (Icc (0 : ℝ) T) :=
    Subtype.connectedSpace ⟨⟨0, ⟨le_rfl, hT⟩⟩, isPreconnected_Icc⟩
  have huniv : A = univ := (isClopen_iff.1 ⟨hA_closed, hA_open⟩).resolve_left hA_ne.ne_empty
  intro t ht
  have : (⟨t, ht⟩ : Icc (0 : ℝ) T) ∈ A := by rw [huniv]; trivial
  exact this

/-- Smooth `2π`-periodic parametrization of a regular level set `{f = a}` above a unique global
minimum `m` with no critical values in `(f m, a]`. -/
public theorem exists_level_circle_param
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {m : S} (hm_crit : mfderiv (𝓡 2) 𝓘(ℝ) f m = 0)
    (hm0 : manifoldMorseIndex (𝓡 2) f m = 0)
    (hmin : ∀ x, x ≠ m → f m < f x)
    {a : ℝ} (hma : f m < a)
    (hno_crit : ∀ x, f m < f x → f x ≤ a → mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0) :
    ∃ γ : ℝ → S,
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ ∧
      (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
      (∀ θ, f (γ θ) = a) ∧
      (∀ x, f x = a → ∃ θ, γ θ = x) ∧
      (∀ θ₁ θ₂, γ θ₁ = γ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi)) ∧
      (∀ θ, mfderiv 𝓘(ℝ) (𝓡 2) γ θ (1 : ℝ) ≠ 0) := by
  classical
  obtain ⟨φm, _⟩ := hX.exists_morseChart m hm_crit
  obtain ⟨r_m, hr_m, hr_mT⟩ := φm.exists_pos_forall_norm_lt_mem_target
  obtain ⟨i0, i1, hi_ne, hi_all⟩ := exists_two_indices_om
  have hw0 : φm.weight i0 = 1 := weight_eq_one_of_index_zero_om φm hm0 i0
  have hw1 : φm.weight i1 = 1 := weight_eq_one_of_index_zero_om φm hm0 i1
  let U_m : Set S := {x ∈ φm.toChart.source | ‖φm.coord (φm.toChart x)‖ < r_m / 2}
  have hUm_open : IsOpen U_m := by
    have hcont : ContinuousOn (fun x => ‖φm.coord (φm.toChart x)‖) φm.toChart.source :=
      (continuous_norm.comp φm.coord.toLinearMap.continuous_of_finiteDimensional).comp_continuousOn
        φm.toChart.continuousOn
    exact hcont.isOpen_inter_preimage φm.toChart.open_source isOpen_Iio
  have hm_in_Um : m ∈ U_m := ⟨φm.mem_source, by rw [φm.apply_self, map_zero, norm_zero]; positivity⟩
  obtain ⟨c_lo, hc_lo_gt, hc_lo_lt, hc_lo_out⟩ :
      ∃ c_lo : ℝ, f m < c_lo ∧ c_lo < a ∧ ∀ x ∉ U_m, c_lo < f x := by
    by_cases hne : U_mᶜ.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        hUm_open.isClosed_compl.isCompact.exists_isMinOn hne hf.contMDiff.continuous.continuousOn
      have hx₀_ne : x₀ ≠ m := fun h => hx₀_mem (h ▸ hm_in_Um)
      have hfm_lt : f m < f x₀ := hmin x₀ hx₀_ne
      refine ⟨min ((f m + f x₀) / 2) ((f m + a) / 2),
        lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith),
        fun x hx => ?_⟩
      have hle : f x₀ ≤ f x := hx₀_min hx
      have h1 : min ((f m + f x₀) / 2) ((f m + a) / 2) ≤ (f m + f x₀) / 2 := min_le_left _ _
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨(f m + a) / 2, by linarith, by linarith, fun x hx => ?_⟩
      have : x ∈ (∅ : Set S) := hne ▸ hx
      exact this.elim
  let δ : ℝ := min (r_m / 4) (Real.sqrt (c_lo - f m))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 (sub_pos.2 hc_lo_gt))
  have hδ_lt_rm : δ < r_m / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_sq_lt : δ ^ 2 / 2 < c_lo - f m := by
    have hle : δ ≤ Real.sqrt (c_lo - f m) := min_le_right _ _
    have hsq : δ ^ 2 ≤ c_lo - f m := by
      calc δ ^ 2 ≤ Real.sqrt (c_lo - f m) ^ 2 := sq_le_sq' (by linarith) hle
        _ = c_lo - f m := Real.sq_sqrt (sub_pos.2 hc_lo_gt).le
    linarith [sq_pos_of_pos hδ_pos]
  let c_lo_val : ℝ := f m + δ ^ 2 / 2
  have hc_val_lt_a : c_lo_val < a := by dsimp only [c_lo_val]; linarith
  -- Parametrize the small sphere `C_m = {f = c_lo_val}` in `φm`.
  let vec : ℝ → Fin (finrank ℝ E2) → ℝ :=
    fun θ => (δ * Real.cos θ) • Pi.single i0 1 + (δ * Real.sin θ) • Pi.single i1 1
  have hvec_norm : ∀ θ, ‖vec θ‖ ≤ δ := fun θ => by
    refine (pi_norm_le_iff_of_nonneg hδ_pos.le).2 fun i => ?_
    rcases hi_all i with rfl | rfl
    · simp only [vec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne,
        smul_eq_mul, mul_one, mul_zero, add_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right hδ_pos.le (Real.abs_cos_le_one θ)
    · simp only [vec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm,
        smul_eq_mul, mul_one, mul_zero, zero_add, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right hδ_pos.le (Real.abs_sin_le_one θ)
  have hvec_tgt : ∀ θ, φm.coord.symm (vec θ) ∈ φm.toChart.target := fun θ =>
    hr_mT _ ((hvec_norm θ).trans_lt (by linarith))
  let c_circ : ℝ → S := fun θ => φm.toChart.symm (φm.coord.symm (vec θ))
  have hc_circ_cd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c_circ := fun θ => by
    have hvec_cd : ContDiff ℝ ∞ vec :=
      ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
        ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
    have hsym : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φm.toChart.symm (φm.coord.symm (vec θ)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas φm.mem_maximalAtlas).contMDiffAt
        (φm.toChart.open_target.mem_nhds (hvec_tgt θ))
    exact hsym.comp θ
      (φm.coord.toContinuousLinearEquiv.symm.contDiff.comp hvec_cd).contMDiff.contMDiffAt
  have hc_circ_val : ∀ θ, f (c_circ θ) = c_lo_val := fun θ => by
    have hmem : c_circ θ ∈ φm.toChart.source := φm.toChart.map_target (hvec_tgt θ)
    have hq := φm.eq_quadratic _ hmem
    have hcr : φm.coord (φm.toChart (c_circ θ)) = vec θ := by
      simp [c_circ, φm.toChart.right_inv (hvec_tgt θ)]
    rw [hq, hcr, pair_sum_eq hi_ne hi_all]
    simp only [vec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne,
      Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, hw0, hw1,
      one_mul, c_lo_val]
    have hsc := Real.cos_sq_add_sin_sq θ
    nlinarith only [hsc]
  have hc_circ_surj : ∀ x, f x = c_lo_val → ∃ θ, c_circ θ = x := fun x hx => by
    have hx_in : x ∈ U_m := by
      by_contra hnot
      have := hc_lo_out x hnot
      dsimp only [c_lo_val] at hx; linarith
    have hq := φm.eq_quadratic _ hx_in.1
    set z := φm.coord (φm.toChart x)
    rw [hq, pair_sum_eq hi_ne hi_all, hw0, hw1, one_mul, one_mul] at hx
    have hsq : z i0 ^ 2 + z i1 ^ 2 = δ ^ 2 := by dsimp only [c_lo_val] at hx; linarith
    let w : ℂ := ⟨z i0, z i1⟩
    have hw_norm : ‖w‖ = δ := by
      have hnsq : ‖w‖ ^ 2 = δ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change z i0 * z i0 + z i1 * z i1 = δ ^ 2
        nlinarith only [hsq]
      nlinarith only [hnsq, norm_nonneg w, hδ_pos]
    refine ⟨Complex.arg w, ?_⟩
    have hcos : δ * Real.cos (Complex.arg w) = z i0 := by
      rw [← hw_norm, Complex.norm_mul_cos_arg]
    have hsin : δ * Real.sin (Complex.arg w) = z i1 := by
      rw [← hw_norm, Complex.norm_mul_sin_arg]
    have hveq : vec (Complex.arg w) = z := by
      ext i; rcases hi_all i with rfl | rfl
      · simp [vec, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, hcos]
      · simp [vec, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm, hsin]
    dsimp only [c_circ]
    rw [hveq, LinearEquiv.symm_apply_apply, φm.toChart.left_inv hx_in.1]
  have hc_circ_inj : ∀ θ₁ θ₂, c_circ θ₁ = c_circ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi) := by
    intro θ₁ θ₂ h
    have hv := φm.coord.symm.injective (φm.toChart.symm.injOn (hvec_tgt θ₁) (hvec_tgt θ₂) h)
    have h0 := congrFun hv i0
    have h1 := congrFun hv i1
    simp only [vec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne,
      Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    have hc : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hδ_pos.ne' h0
    have hs : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hδ_pos.ne' h1
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have hre : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im,
      Complex.intCast_re, hre] at him
    linarith
  have hc_circ_deriv_ne : ∀ θ, mfderiv 𝓘(ℝ) (𝓡 2) c_circ θ (1 : ℝ) ≠ 0 := by
    intro θ h0
    have hmem : c_circ θ ∈ φm.toChart.source := φm.toChart.map_target (hvec_tgt θ)
    have hcomp_eq : (fun t => φm.coord (φm.toChart (c_circ t))) = vec := funext fun t => by
      simp [c_circ, φm.toChart.right_inv (hvec_tgt t)]
    have hd_zero : HasDerivAt vec 0 θ := by
      rw [← hcomp_eq]
      have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c_circ θ 0 := by
        have hm := (hc_circ_cd θ).mdifferentiableAt (by simp)
        have hlm : mfderiv 𝓘(ℝ) (𝓡 2) c_circ θ = 0 :=
          ContinuousLinearMap.ext_ring h0
        rw [← hlm]; exact hm.hasMFDerivAt
      have h2 := ((φm.coord.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp
        (c_circ θ) (contMDiffAt_of_mem_maximalAtlas φm.mem_maximalAtlas hmem)).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h3 := h2.comp θ h1
      rw [ContinuousLinearMap.comp_zero] at h3
      rw [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.toSpanSingleton_zero]
      exact hasMFDerivAt_iff_hasFDerivAt.1 h3
    have hd_vec : HasDerivAt vec
        ((-δ * Real.sin θ) • Pi.single i0 1 + (δ * Real.cos θ) • Pi.single i1 1) θ := by
      have ha : HasDerivAt (fun t => δ * Real.cos t) (-δ * Real.sin θ) θ := by
        simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul δ
      have hb : HasDerivAt (fun t => δ * Real.sin t) (δ * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul δ
      exact (ha.smul_const _).add (hb.smul_const _)
    have heq := hd_vec.unique hd_zero
    have h0' := congrFun heq i0
    have h1' := congrFun heq i1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi_ne,
      Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      Pi.zero_apply] at h0' h1'
    have hsc := Real.cos_sq_add_sin_sq θ
    have hs0 : Real.sin θ = 0 := by nlinarith only [h0', hδ_pos]
    have hc0 : Real.cos θ = 0 := by nlinarith only [h1', hδ_pos]
    nlinarith only [hs0, hc0, hsc]
  -- Normalized descending flow on `[c_lo_val, a]`.
  have hband : ∀ x, c_lo_val ≤ f x → f x ≤ a → mvfderiv (𝓡 2) f x (X x) < 0 := fun x h1 h2 =>
    hX.mvfderiv_apply_lt_zero x (hno_crit x
      (by dsimp only [c_lo_val] at h1; linarith [sq_pos_of_pos hδ_pos]) h2)
  have hcomp_band : IsCompact (f ⁻¹' Icc c_lo_val a) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  obtain ⟨Xn, _, _, ⟨U, hU_open, hU_sub, hXn_U⟩, ψ, hψ_cd, hψ_curve, _, hψ_sub⟩ :=
    exists_flow_apply_eq_sub_of_mvfderiv_lt_zero hf.contMDiff hX.contMDiff hcomp_band hband
  let U' : Set S := U ∩ (criticalPoints (𝓡 2) f)ᶜ
  have hU'_open : IsOpen U' := hU_open.inter hf.finite_criticalPoints.isClosed.isOpen_compl
  have hU'_sub : f ⁻¹' Icc c_lo_val a ⊆ U' := fun x hx =>
    ⟨hU_sub hx, fun hc => hno_crit x
      (by dsimp only [c_lo_val] at hx; linarith [sq_pos_of_pos hδ_pos, hx.1]) hx.2
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hc)⟩
  let T : ℝ := a - c_lo_val
  have hT_pos : 0 < T := sub_pos.2 hc_val_lt_a
  have hψ_up : ∀ x, f x = c_lo_val → f (ψ (-T) x) = a := fun x hx => by
    have hdf : MDifferentiable (𝓡 2) 𝓘(ℝ) f := hf.contMDiff.mdifferentiable (by simp)
    have hres := eq_add_of_deriv_eq_one_on_band (γ := fun t => ψ (-t) x) hf.contMDiff.continuous
      (ψ.continuous continuous_neg continuous_const) hU'_open hU'_sub hT_pos.le
      (by dsimp only [T]; linarith) (by simp [hx]) fun t htU => by
        have hcur : HasDerivAt (fun s => f (ψ s x))
            (mvfderiv (𝓡 2) f (ψ (-t) x) (Xn (ψ (-t) x))) (-t) :=
          Manifold.hasDerivAt_comp_curve (hdf _) (hψ_curve x (-t))
        have hcomp := hcur.comp t (hasDerivAt_neg t)
        have hval : mvfderiv (𝓡 2) f (ψ (-t) x) (Xn (ψ (-t) x)) = -1 := by
          rw [hXn_U _ htU.1, map_smul, smul_eq_mul]
          have hne : mvfderiv (𝓡 2) f (ψ (-t) x) (X (ψ (-t) x)) ≠ 0 :=
            (hX.mvfderiv_apply_lt_zero _ fun h0 =>
              htU.2 (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)).ne
          field_simp [hne]
        simpa [comp_def, hval] using hcomp
    have := hres T ⟨hT_pos.le, le_rfl⟩
    dsimp only [T] at this; linarith
  have hψ_down : ∀ x, f x = a → f (ψ T x) = c_lo_val := fun x hx => by
    have h := hψ_sub x T hT_pos.le (by dsimp only [T]; linarith) hx.le
    dsimp only [T] at h; linarith
  let γ : ℝ → S := fun θ => ψ (-T) (c_circ θ)
  have hγ_cd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ :=
    hψ_cd.comp (contMDiff_const.prodMk hc_circ_cd)
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := fun θ => by
    have hveq : vec (θ + 2 * Real.pi) = vec θ := by
      simp only [vec, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [γ, c_circ, hveq]
  have hγ_val : ∀ θ, f (γ θ) = a := fun θ => hψ_up (c_circ θ) (hc_circ_val θ)
  have hγ_surj : ∀ x, f x = a → ∃ θ, γ θ = x := fun x hx => by
    obtain ⟨θ, hθ⟩ := hc_circ_surj (ψ T x) (hψ_down x hx)
    refine ⟨θ, ?_⟩
    dsimp only [γ]; rw [hθ, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
  have hγ_inj : ∀ θ₁ θ₂, γ θ₁ = γ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi) := by
    intro θ₁ θ₂ heq
    apply hc_circ_inj
    have h := congrArg (ψ T) heq
    dsimp only [γ] at h
    simpa only [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply] using h
  have hγ_deriv : ∀ θ, mfderiv 𝓘(ℝ) (𝓡 2) γ θ (1 : ℝ) ≠ 0 := fun θ h0 => by
    have hcomp_eq : (fun x => ψ T x) ∘ γ = c_circ := funext fun t => by
      change ψ T (ψ (-T) (c_circ t)) = c_circ t
      rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
    have hψT_md : MDifferentiable (𝓡 2) (𝓡 2) (fun x => ψ T x) :=
      (hψ_cd.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    have hγ_md : MDifferentiable 𝓘(ℝ) (𝓡 2) γ := hγ_cd.mdifferentiable (by simp)
    have hd : mfderiv 𝓘(ℝ) (𝓡 2) c_circ θ (1 : ℝ) = 0 := by
      rw [← hcomp_eq, mfderiv_comp θ (hψT_md _) (hγ_md _)]
      change mfderiv (𝓡 2) (𝓡 2) (fun x => ψ T x) (γ θ) (mfderiv 𝓘(ℝ) (𝓡 2) γ θ (1 : ℝ)) = 0
      rw [h0, map_zero]
    exact hc_circ_deriv_ne θ hd
  exact ⟨γ, hγ_cd, hγ_per, hγ_val, hγ_surj, hγ_inj, hγ_deriv⟩

public theorem connectedSpace_level_of_unique_max
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {M : S} (hM_crit : mfderiv (𝓡 2) 𝓘(ℝ) f M = 0)
    (hM2 : manifoldMorseIndex (𝓡 2) f M = 2)
    (hmax : ∀ x, x ≠ M → f x < f M)
    {b : ℝ} (hbM : b < f M)
    (hno_crit : ∀ x, b ≤ f x → f x < f M → mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0) :
    ConnectedSpace {x : S // f x = b} := by
  have hM_crit_neg : mfderiv (𝓡 2) 𝓘(ℝ) (-f) M = 0 := by
    have hmem : M ∈ criticalPoints (𝓡 2) (-f) := by
      rw [criticalPoints_neg]; exact mem_criticalPoints_iff_mfderiv_eq_zero.2 hM_crit
    exact mem_criticalPoints_iff_mfderiv_eq_zero.1 hmem
  have hM0_neg : manifoldMorseIndex (𝓡 2) (-f) M = 0 := by
    have hnd := hf.isManifoldNondegenerateCriticalPoint
      (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.1
        (mem_criticalPoints_iff_mfderiv_eq_zero.2 hM_crit))
    have hsum := hnd.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    omega
  have hmin_neg : ∀ x, x ≠ M → (-f) M < (-f) x := fun x hx => by
    simp only [Pi.neg_apply, neg_lt_neg_iff]; exact hmax x hx
  have hno_neg : ∀ x, (-f) M < (-f) x → (-f) x ≤ -b → mfderiv (𝓡 2) 𝓘(ℝ) (-f) x ≠ 0 := by
    intro x h1 h2 h0
    have hmem : x ∈ criticalPoints (𝓡 2) f := by
      rw [← criticalPoints_neg (I := 𝓡 2) (f := f)]
      exact mem_criticalPoints_iff_mfderiv_eq_zero.2 h0
    simp only [Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff] at h1 h2
    exact hno_crit x h2 h1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hmem)
  obtain ⟨γ, hγ_cd, _, hγ_val, hγ_surj, _, _⟩ :=
    exists_level_circle_param hf.neg (hX.neg hf) hM_crit_neg hM0_neg hmin_neg
      (by simp only [Pi.neg_apply, neg_lt_neg_iff]; exact hbM) hno_neg
  let g : ℝ → {x : S // f x = b} := fun θ =>
    ⟨γ θ, by have h := hγ_val θ; simp only [Pi.neg_apply, neg_inj] at h; exact h⟩
  have hg_cont : Continuous g := hγ_cd.continuous.subtype_mk _
  have hg_surj : Surjective g := fun ⟨x, hx⟩ => by
    obtain ⟨θ, hθ⟩ := hγ_surj x (by simp [hx])
    exact ⟨θ, Subtype.ext hθ⟩
  exact hg_surj.connectedSpace hg_cont

/-! ### Section 3: Orientation signs along the flow and at saddle crossings -/

private lemma isOrientationPreservingAt_of_det_fderiv_pos {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι) {f : E → E} {v : E}
    (hdet : 0 < (fderiv ℝ f v).det) :
    Manifold.Orientation.IsOrientationPreservingAt o o f v := by
  let D : E ≃L[ℝ] E := (fderiv ℝ f v).toContinuousLinearEquivOfDetNeZero hdet.ne'
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o _ v D ?_).mpr ?_
  · rw [mfderiv_eq_fderiv]
    exact (fderiv ℝ f v).coe_toContinuousLinearEquivOfDetNeZero hdet.ne'
  · rw [Manifold.Orientation.orientationAt_eq_orientationAt o (f v) v]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ o.card_eq).mpr hdet

private lemma const_on_Icc_of_locally_const {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℤ}
    (hloc : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, g s = g t) : g a = g b := by
  let A : Set (Icc a b) := {t | g t.1 = g a}
  have hA_ne : A.Nonempty := ⟨⟨a, ⟨le_rfl, hab⟩⟩, rfl⟩
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t.1, g s = g a := by
      filter_upwards [hloc t.1 t.2] with s hs
      exact hs.trans ht
    exact continuous_subtype_val.continuousAt.eventually hev
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    have hne : g t.1 ≠ g a := ht
    have hev : ∀ᶠ s in 𝓝 t.1, g s ≠ g a := by
      filter_upwards [hloc t.1 t.2] with s hs
      exact hs.symm ▸ hne
    exact continuous_subtype_val.continuousAt.eventually hev
  have hconn : ConnectedSpace (Icc a b) :=
    Subtype.connectedSpace ⟨⟨a, ⟨le_rfl, hab⟩⟩, isPreconnected_Icc⟩
  have huniv : A = univ := (isClopen_iff.1 ⟨hA_closed, hA_open⟩).resolve_left hA_ne.ne_empty
  have hb : (⟨b, ⟨hab, le_rfl⟩⟩ : Icc a b) ∈ A := by rw [huniv]; trivial
  exact hb.symm

private lemma det_two_of_col_zero_eq (L : E2 →L[ℝ] E2) {α β : ℝ}
    (h0 : L (EuclideanSpace.single 0 (1 : ℝ)) = α • EuclideanSpace.single 0 (1 : ℝ))
    (h1 : (L (EuclideanSpace.single 1 (1 : ℝ))) 1 = β) :
    L.det = α * β := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.det (L : E2 →ₗ[ℝ] E2) = α * β
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; simp [b, EuclideanSpace.basisFun_apply]
  have h00 : LinearMap.toMatrix b b (L : E2 →ₗ[ℝ] E2) 0 0 = α := by
    rw [LinearMap.toMatrix_apply, hb0, ContinuousLinearMap.coe_coe, h0]
    simp [b, EuclideanSpace.basisFun_repr]
  have h10 : LinearMap.toMatrix b b (L : E2 →ₗ[ℝ] E2) 1 0 = 0 := by
    rw [LinearMap.toMatrix_apply, hb0, ContinuousLinearMap.coe_coe, h0]
    simp [b, EuclideanSpace.basisFun_repr]
  have h11 : LinearMap.toMatrix b b (L : E2 →ₗ[ℝ] E2) 1 1 = β := by
    rw [LinearMap.toMatrix_apply, hb1, ContinuousLinearMap.coe_coe]
    simpa [b, EuclideanSpace.basisFun_repr] using h1
  rw [h00, h10, h11]; ring

public theorem deriv_stable_mul_neg_of_orientable
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X)
    {q : S} (φq : MorseChart (EuclideanSpace ℝ (Fin 2)) f q)
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart y (X y)) =
        fun i => -(φq.weight i * φq.coord (φq.toChart y) i))
    {i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} (hi_ne : i_u ≠ i_s)
    (hwu : φq.weight i_u = -1) (hws : φq.weight i_s = 1)
    (hi_all : ∀ i, i = i_u ∨ i = i_s)
    {r_q ρ : ℝ} (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ < r_q)
    (hr_qT : ∀ z, ‖z‖ < r_q → φq.coord.symm z ∈ φq.toChart.target)
    {γ : ℝ → S} (hγ_cd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ)
    (hγ_val : ∀ θ, f (γ θ) = f q - ρ ^ 2 / 2)
    (hγ_reg : ∀ θ, mfderiv (𝓡 2) 𝓘(ℝ) f (γ θ) ≠ 0)
    (hγ_deriv : ∀ θ, mfderiv 𝓘(ℝ) (𝓡 2) γ θ (1 : ℝ) ≠ 0)
    {θ_p θ_m : ℝ}
    (hθ_p : γ θ_p = φq.toChart.symm (φq.coord.symm (ρ • Pi.single i_u (1 : ℝ))))
    (hθ_m : γ θ_m = φq.toChart.symm (φq.coord.symm ((-ρ) • Pi.single i_u (1 : ℝ)))) :
    deriv (fun θ => φq.coord (φq.toChart (γ θ)) i_s) θ_p *
      deriv (fun θ => φq.coord (φq.toChart (γ θ)) i_s) θ_m < 0 := by
  let e_us_lin : (Fin (finrank ℝ E2) → ℝ) ≃ₗ[ℝ] E2 :=
    { toFun := fun z => WithLp.toLp 2 ![z i_u, z i_s]
      invFun := fun v => v 0 • Pi.single i_u (1 : ℝ) + v 1 • Pi.single i_s (1 : ℝ)
      map_add' := fun z₁ z₂ => by ext j; fin_cases j <;> simp
      map_smul' := fun c z => by ext j; fin_cases j <;> simp
      left_inv := fun z => by
        ext i; rcases hi_all i with rfl | rfl
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm]
      right_inv := fun v => by
        ext j; fin_cases j
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm] }
  let e_us : (Fin (finrank ℝ E2) → ℝ) ≃L[ℝ] E2 := e_us_lin.toContinuousLinearEquiv
  let Ψ : S → E2 := fun y => e_us (φq.coord (φq.toChart y))
  let G : E2 → S := fun v => hX.flow (v 0) (γ (v 1))
  let oE : Manifold.Orientation (𝓡 2) E2 (Fin (finrank ℝ E2)) :=
    Manifold.Orientation.model (I := 𝓡 2) (Module.finBasis ℝ E2).orientation (Fintype.card_fin _)
  have hG_cd : ContMDiff (𝓡 2) (𝓡 2) ∞ G := by
    have hp0 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun v : E2 => v 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff
    have hp1 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun v : E2 => v 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff
    exact hX.contMDiff_flow_uncurry.comp (hp0.prodMk (hγ_cd.comp hp1))
  -- Step A: `mfderiv G (0, θ)` is invertible for all `θ`, so `orientationSign oE o G (0, θ)` is
  -- constant and nonzero.
  have hG_inv : ∀ θ : ℝ, (mfderiv (𝓡 2) (𝓡 2) G (WithLp.toLp 2 ![0, θ])).IsInvertible := by
    intro θ
    set v : E2 := WithLp.toLp 2 ![0, θ]
    let e0 : E2 := WithLp.toLp 2 ![1, 0]
    let e1 : E2 := WithLp.toLp 2 ![0, 1]
    have hGv : G v = γ θ := by simp [G, v]
    have hG_md : MDifferentiableAt (𝓡 2) (𝓡 2) G v := (hG_cd v).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ) f (G v) :=
      (hf.contMDiff (G v)).mdifferentiableAt (by simp)
    let c0 : ℝ → E2 := fun t => WithLp.toLp 2 ![t, θ]
    have hc0_d : HasDerivAt c0 e0 0 := by
      have heq : c0 = fun t : ℝ => v + t • e0 := funext fun t => by
        ext j; fin_cases j <;> simp [c0, v, e0]
      rw [heq]
      have h := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const e0)
      rw [zero_add, one_smul] at h
      exact h
    have hc0_m : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c0 0 (ContinuousLinearMap.toSpanSingleton ℝ e0) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hc0_d.hasFDerivAt
    have hcol0_f : mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e0) =
        mvfderiv (𝓡 2) f (γ θ) (X (γ θ)) := by
      have h1_m := (hf_md.hasMFDerivAt.comp v hG_md.hasMFDerivAt).comp 0 hc0_m
      have h1_d : HasDerivAt ((f ∘ G) ∘ c0)
          (mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e0)) 0 := by
        refine hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 ?_)
        refine h1_m.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        change mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v ((1 : ℝ) • e0)) =
          (1 : ℝ) • mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e0)
        rw [one_smul, one_smul]
      have hfun_eq : (f ∘ G) ∘ c0 = fun t => f (hX.flow t (γ θ)) := funext fun t => by
        simp [G, c0]
      rw [hfun_eq] at h1_d
      have h2_d : HasDerivAt (fun t => f (hX.flow t (γ θ)))
          (mvfderiv (𝓡 2) f (γ θ) (X (γ θ))) 0 := by
        have hcur := Manifold.hasDerivAt_comp_curve
          ((hf.contMDiff (hX.flow 0 (γ θ))).mdifferentiableAt (by simp))
          (hX.isMIntegralCurve_flow (γ θ) 0)
        dsimp only at hcur
        rw [hX.flow.map_zero_apply] at hcur
        exact hcur
      exact h1_d.unique h2_d
    let c1 : ℝ → E2 := fun t => WithLp.toLp 2 ![0, t]
    have hc1_d : HasDerivAt c1 e1 θ := by
      have heq : c1 = fun t : ℝ => (WithLp.toLp 2 ![0, 0] : E2) + t • e1 := funext fun t => by
        ext j; fin_cases j <;> simp [c1, e1]
      rw [heq]
      have h := (hasDerivAt_const θ (WithLp.toLp 2 ![0, 0] : E2)).add
        ((hasDerivAt_id θ).smul_const e1)
      rw [zero_add, one_smul] at h
      exact h
    have hc1_m : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c1 θ (ContinuousLinearMap.toSpanSingleton ℝ e1) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hc1_d.hasFDerivAt
    have hcol1_f : mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e1) = 0 := by
      have h1_m := (hf_md.hasMFDerivAt.comp v hG_md.hasMFDerivAt).comp θ hc1_m
      have h1_d : HasDerivAt ((f ∘ G) ∘ c1)
          (mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e1)) θ := by
        refine hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 ?_)
        refine h1_m.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        change mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v ((1 : ℝ) • e1)) =
          (1 : ℝ) • mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (mfderiv (𝓡 2) (𝓡 2) G v e1)
        rw [one_smul, one_smul]
      have hfun_eq : (f ∘ G) ∘ c1 = fun _ => f q - ρ ^ 2 / 2 := funext fun t => by
        simp [G, c1, hγ_val]
      rw [hfun_eq] at h1_d
      exact h1_d.unique (hasDerivAt_const θ _)
    let dG : E2 →L[ℝ] TangentSpace (𝓡 2) (G v) := mfderiv (𝓡 2) (𝓡 2) G v
    have hcol1_ne : dG e1 ≠ 0 := by
      intro h0
      have hzero : (mfderiv (𝓡 2) (𝓡 2) G v).comp (ContinuousLinearMap.toSpanSingleton ℝ e1) = 0 :=
        ContinuousLinearMap.ext fun t : ℝ => by
          change dG (t • e1) = 0
          rw [dG.map_smul, h0, smul_zero]
      have hGc1_m : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (G ∘ c1) θ 0 :=
        hzero ▸ (hG_md.hasMFDerivAt.comp θ hc1_m)
      have hGc1_eq : G ∘ c1 = γ := funext fun t => by simp [G, c1]
      rw [hGc1_eq] at hGc1_m
      exact hγ_deriv θ (by rw [hGc1_m.mfderiv]; rfl)
    refine isInvertible_mfderiv_of_injective rfl fun w₁ w₂ hw => ?_
    let w₁' : E2 := w₁
    let w₂' : E2 := w₂
    have hker : dG (w₁' - w₂') = 0 := by
      rw [dG.map_sub]
      exact sub_eq_zero.2 hw
    let w : E2 := w₁' - w₂'
    have hw_decomp : w = w 0 • e0 + w 1 • e1 := by
      ext j; fin_cases j <;> simp [e0, e1]
    have hker' : dG (w 0 • e0 + w 1 • e1) = 0 := by
      rw [← hw_decomp]; exact hker
    have hcomb : w 0 • dG e0 + w 1 • dG e1 = 0 := by
      rw [← dG.map_smul, ← dG.map_smul, ← dG.map_add]
      exact hker'
    have hdf_app := congrArg (mfderiv (𝓡 2) 𝓘(ℝ) f (G v)) hcomb
    rw [map_add, map_smul, map_smul, map_zero] at hdf_app
    have hcol0_f' : mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (dG e0) = mvfderiv (𝓡 2) f (γ θ) (X (γ θ)) :=
      hcol0_f
    have hcol1_f' : mfderiv (𝓡 2) 𝓘(ℝ) f (G v) (dG e1) = 0 := hcol1_f
    rw [hcol0_f', hcol1_f', smul_zero, add_zero] at hdf_app
    change w 0 * mvfderiv (𝓡 2) f (γ θ) (X (γ θ)) = 0 at hdf_app
    have hw0 : w 0 = 0 :=
      (mul_eq_zero.1 hdf_app).resolve_right (hX.mvfderiv_apply_lt_zero (γ θ) (hγ_reg θ)).ne
    rw [hw0, zero_smul, zero_add] at hcomb
    have hw1 : w 1 = 0 := (smul_eq_zero.1 hcomb).resolve_right hcol1_ne
    have hw_zero : w = 0 := by rw [hw_decomp, hw0, hw1, zero_smul, zero_smul, add_zero]
    exact sub_eq_zero.1 hw_zero
  have hG_sign_eq : Manifold.Orientation.orientationSign oE o G (WithLp.toLp 2 ![0, θ_p]) =
      Manifold.Orientation.orientationSign oE o G (WithLp.toLp 2 ![0, θ_m]) := by
    have hloc : ∀ t : ℝ, ∀ᶠ s in 𝓝 t,
        Manifold.Orientation.orientationSign oE o G (WithLp.toLp 2 ![0, s]) =
          Manifold.Orientation.orientationSign oE o G (WithLp.toLp 2 ![0, t]) := fun t => by
      have hev := Manifold.Orientation.eventually_orientationSign_eq (o := oE) (o' := o)
        ((hG_cd _).of_le (by simp)) (hG_inv t)
      have hcont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![0, s] : E2)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi fun j => by
            fin_cases j
            · exact continuous_const
            · exact continuous_id)
      exact hcont.continuousAt.eventually hev
    rcases le_total θ_p θ_m with hle | hle
    · exact const_on_Icc_of_locally_const hle fun t _ => hloc t
    · exact (const_on_Icc_of_locally_const hle fun t _ => hloc t).symm
  -- Step B: `orientationSign o oE Ψ` is equal and nonzero at `γ θ_p` and `γ θ_m`.
  have hΨ_cd_at : ∀ y ∈ φq.toChart.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ Ψ y := fun y hy =>
    (e_us.contDiff.comp φq.coord.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt.comp y
      (contMDiffAt_of_mem_maximalAtlas φq.mem_maximalAtlas hy)
  have hΨ_inv : ∀ y ∈ φq.toChart.source, (mfderiv (𝓡 2) (𝓡 2) Ψ y).IsInvertible := fun y hy => by
    let A : E2 ≃L[ℝ] E2 := φq.coord.toContinuousLinearEquiv.trans e_us
    have hch_md : MDifferentiableAt (𝓡 2) (𝓡 2) φq.toChart y :=
      (contMDiffAt_of_mem_maximalAtlas φq.mem_maximalAtlas hy).mdifferentiableAt (by simp)
    have hA_mf : HasMFDerivAt (𝓡 2) (𝓡 2) (fun z : E2 => A z) (φq.toChart y) (A : E2 →L[ℝ] E2) :=
      hasMFDerivAt_iff_hasFDerivAt.2 A.hasFDerivAt
    have hcomp : mfderiv (𝓡 2) (𝓡 2) Ψ y =
        (A : E2 →L[ℝ] E2).comp (mfderiv (𝓡 2) (𝓡 2) φq.toChart y) :=
      (hA_mf.comp y hch_md.hasMFDerivAt).mfderiv
    obtain ⟨e, he⟩ := isInvertible_mfderiv_chart
      (IsManifold.maximalAtlas_subset_of_le (by simp) φq.mem_maximalAtlas) hy
    refine ⟨e.trans A, ?_⟩
    rw [hcomp, ← he]
    rfl
  let axis : ℝ → S := fun t => φq.toChart.symm (φq.coord.symm ((t * ρ) • Pi.single i_u (1 : ℝ)))
  have haxis_tgt : ∀ t ∈ Icc (-1 : ℝ) 1,
      φq.coord.symm ((t * ρ) • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target := fun t ht => by
    refine hr_qT _ ?_
    refine (pi_norm_lt_iff (by linarith)).2 fun i => ?_
    rcases hi_all i with rfl | rfl
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos hρ_pos]
      have : |t| ≤ 1 := abs_le.2 ht
      nlinarith only [this, hρ_pos, h2ρ]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_zero, norm_zero]
      linarith
  have haxis_src : ∀ t ∈ Icc (-1 : ℝ) 1, axis t ∈ φq.toChart.source := fun t ht =>
    φq.toChart.map_target (haxis_tgt t ht)
  have hΨ_sign_eq : Manifold.Orientation.orientationSign o oE Ψ (γ θ_p) =
      Manifold.Orientation.orientationSign o oE Ψ (γ θ_m) := by
    have hp : axis 1 = γ θ_p := by simp [axis, hθ_p]
    have hm : axis (-1) = γ θ_m := by simp [axis, hθ_m]
    rw [← hp, ← hm]
    symm
    refine const_on_Icc_of_locally_const
      (g := fun t => Manifold.Orientation.orientationSign o oE Ψ (axis t))
      (by norm_num : (-1 : ℝ) ≤ 1) fun t ht => ?_
    have hcont : ContinuousAt axis t := by
      let lin : ℝ → E2 := fun s => φq.coord.symm ((s * ρ) • Pi.single i_u (1 : ℝ))
      have hlin : Continuous lin :=
        φq.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
          ((continuous_id.mul continuous_const).smul continuous_const)
      have houter : ContinuousAt φq.toChart.symm (lin t) :=
        φq.toChart.continuousOn_symm.continuousAt (φq.toChart.open_target.mem_nhds (haxis_tgt t ht))
      exact houter.comp hlin.continuousAt
    exact hcont.eventually (Manifold.Orientation.eventually_orientationSign_eq (o := o) (o' := oE)
      ((hΨ_cd_at _ (haxis_src t ht)).of_le (by simp)) (hΨ_inv _ (haxis_src t ht)))
  -- Step C: `orientationSign oE oE (Ψ ∘ G)` is equal and nonzero at `v_p` and `v_m`.
  set v_p : E2 := WithLp.toLp 2 ![0, θ_p]
  set v_m : E2 := WithLp.toLp 2 ![0, θ_m]
  have hγp_src : γ θ_p ∈ φq.toChart.source := by
    simpa [axis, hθ_p] using haxis_src 1 ⟨by norm_num, le_rfl⟩
  have hγm_src : γ θ_m ∈ φq.toChart.source := by
    simpa [axis, hθ_m] using haxis_src (-1) ⟨le_rfl, by norm_num⟩
  have hGp : G v_p = γ θ_p := by simp [G, v_p]
  have hGm : G v_m = γ θ_m := by simp [G, v_m]
  have hcomp_sign_eq : Manifold.Orientation.orientationSign oE oE (Ψ ∘ G) v_p =
      Manifold.Orientation.orientationSign oE oE (Ψ ∘ G) v_m := by
    rw [Manifold.Orientation.orientationSign_comp (o' := o)
        ((hΨ_cd_at _ (hGp ▸ hγp_src)).mdifferentiableAt (by simp))
        ((hG_cd v_p).mdifferentiableAt (by simp)),
      Manifold.Orientation.orientationSign_comp (o' := o)
        ((hΨ_cd_at _ (hGm ▸ hγm_src)).mdifferentiableAt (by simp))
        ((hG_cd v_m).mdifferentiableAt (by simp)),
      hGp, hGm, hΨ_sign_eq, hG_sign_eq]
  have hcomp_sign_ne : Manifold.Orientation.orientationSign oE oE (Ψ ∘ G) v_p ≠ 0 := by
    rw [Manifold.Orientation.orientationSign_comp (o' := o)
        ((hΨ_cd_at _ (hGp ▸ hγp_src)).mdifferentiableAt (by simp))
        ((hG_cd v_p).mdifferentiableAt (by simp)), hGp]
    refine mul_ne_zero ?_ ?_
    · rcases Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one (o := o) (o' := oE)
        (hΨ_inv _ hγp_src) with h | h <;> rw [h] <;> norm_num
    · rcases Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one (o := oE) (o' := o)
        (show (mfderiv (𝓡 2) (𝓡 2) G v_p).IsInvertible from hG_inv θ_p) with h | h <;>
        rw [h] <;> norm_num
  -- Step D: Compute `(fderiv ℝ (Ψ ∘ G) v_ε).det = (ε * ρ) * deriv s_fun θ_ε` for `ε = ±1`.
  let s_fun : ℝ → ℝ := fun θ => φq.coord (φq.toChart (γ θ)) i_s
  have hdet_calc : ∀ (ε θ : ℝ), |ε| = 1 →
      γ θ = φq.toChart.symm (φq.coord.symm ((ε * ρ) • Pi.single i_u (1 : ℝ))) →
      (fderiv ℝ (Ψ ∘ G) (WithLp.toLp 2 ![0, θ])).det = (ε * ρ) * deriv s_fun θ := by
    intro ε θ hε hγθ
    set v : E2 := WithLp.toLp 2 ![0, θ]
    have hGv : G v = γ θ := by simp [G, v]
    have hγθ_tgt : φq.coord.symm ((ε * ρ) • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target := by
      refine hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => ?_)
      rcases hi_all i with rfl | rfl
      · simp [Pi.single_eq_same, hε, abs_of_pos hρ_pos]; linarith
      · simp [Pi.single_eq_of_ne hi_ne.symm]; linarith
    have hγθ_src : γ θ ∈ φq.toChart.source := by
      rw [hγθ]; exact φq.toChart.map_target hγθ_tgt
    have hΨG_diff : DifferentiableAt ℝ (Ψ ∘ G) v :=
      (((hΨ_cd_at _ (hGv ▸ hγθ_src)).comp v (hG_cd v)).mdifferentiableAt (by simp)).differentiableAt
    have hcol0 : fderiv ℝ (Ψ ∘ G) v (EuclideanSpace.single 0 (1 : ℝ)) =
        (ε * ρ) • EuclideanSpace.single 0 (1 : ℝ) := by
      let c0 : ℝ → E2 := fun t => WithLp.toLp 2 ![t, θ]
      have hc0_d : HasDerivAt c0 (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
        have heq : c0 = fun t : ℝ => v + t • EuclideanSpace.single 0 (1 : ℝ) := funext fun t => by
          ext j; fin_cases j <;> simp [c0, v]
        rw [heq]
        have h := (hasDerivAt_const (0 : ℝ) v).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
        rw [zero_add, one_smul] at h
        exact h
      have h1 : HasDerivAt ((Ψ ∘ G) ∘ c0)
          (fderiv ℝ (Ψ ∘ G) v (EuclideanSpace.single 0 (1 : ℝ))) 0 :=
        hΨG_diff.hasFDerivAt.comp_hasDerivAt 0 hc0_d
      have hev_eq : ((Ψ ∘ G) ∘ c0) =ᶠ[𝓝 (0 : ℝ)]
          fun t => (Real.exp t * (ε * ρ)) • EuclideanSpace.single 0 (1 : ℝ) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hlog2) hlog2] with t ht
        have hstay : ∀ s ∈ uIcc 0 t,
            φq.coord.symm (φq.linearFlow s ((ε * ρ) • Pi.single i_u (1 : ℝ))) ∈
              φq.toChart.target := fun s hs => by
          refine hr_qT _ ((pi_norm_lt_iff (by linarith)).2 fun i => ?_)
          rcases hi_all i with rfl | rfl
          · rw [φq.linearFlow_of_weight_eq_neg_one hwu]
            simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs,
              abs_mul, Real.abs_exp, hε, abs_of_pos hρ_pos, one_mul]
            have hs_lt : s < Real.log 2 := by
              rw [← Icc_min_max] at hs
              exact hs.2.trans_lt (max_lt hlog2 ht.2)
            have hexp : Real.exp s < 2 := by
              calc Real.exp s < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hs_lt
                _ = 2 := Real.exp_log two_pos
            nlinarith only [hexp, hρ_pos, h2ρ]
          · rw [φq.linearFlow_of_weight_eq_one hws]
            simp only [Pi.smul_apply, Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_zero,
              norm_zero]
            linarith
        have hfl := hX.flow_toChart_symm_of_forall_mem_uIcc φq hφq hstay
        have hlin_t : φq.linearFlow t ((ε * ρ) • Pi.single i_u (1 : ℝ)) =
            (Real.exp t * (ε * ρ)) • Pi.single i_u (1 : ℝ) := by
          ext i; rcases hi_all i with rfl | rfl
          · rw [φq.linearFlow_of_weight_eq_neg_one hwu]
            simp [Pi.single_eq_same]
          · rw [φq.linearFlow_of_weight_eq_one hws]
            simp [Pi.single_eq_of_ne hi_ne.symm]
        have htarget_t : φq.coord.symm ((Real.exp t * (ε * ρ)) • Pi.single i_u (1 : ℝ)) ∈
            φq.toChart.target := hlin_t ▸ hstay t right_mem_uIcc
        change Ψ (hX.flow ((c0 t) 0) (γ ((c0 t) 1))) = _
        have harg0 : (c0 t) 0 = t := by simp [c0]
        have harg1 : (c0 t) 1 = θ := by simp [c0]
        rw [harg0, harg1, hγθ, hfl, hlin_t]
        dsimp only [Ψ]
        rw [φq.toChart.right_inv htarget_t, LinearEquiv.apply_symm_apply]
        ext j; fin_cases j
        · simp [e_us, e_us_lin, Pi.single_eq_same]
        · simp [e_us, e_us_lin, Pi.single_eq_of_ne hi_ne.symm]
      have h2 : HasDerivAt
          (fun t => (Real.exp t * (ε * ρ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          ((ε * ρ) • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
        simpa using (((Real.hasDerivAt_exp 0).mul_const (ε * ρ)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      exact h1.unique (h2.congr_of_eventuallyEq hev_eq)
    have hcol1 : (fderiv ℝ (Ψ ∘ G) v (EuclideanSpace.single 1 (1 : ℝ))) 1 = deriv s_fun θ := by
      let c1 : ℝ → E2 := fun t => WithLp.toLp 2 ![0, t]
      have hc1_d : HasDerivAt c1 (EuclideanSpace.single 1 (1 : ℝ)) θ := by
        have heq : c1 = fun t : ℝ =>
            (WithLp.toLp 2 ![0, 0] : E2) + t • EuclideanSpace.single 1 (1 : ℝ) :=
          funext fun t => by ext j; fin_cases j <;> simp [c1]
        rw [heq]
        have h := (hasDerivAt_const θ (WithLp.toLp 2 ![0, 0] : E2)).add
          ((hasDerivAt_id θ).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        rw [zero_add, one_smul] at h
        exact h
      have h1 : HasDerivAt ((Ψ ∘ G) ∘ c1)
          (fderiv ℝ (Ψ ∘ G) v (EuclideanSpace.single 1 (1 : ℝ))) θ :=
        hΨG_diff.hasFDerivAt.comp_hasDerivAt θ hc1_d
      have hproj : HasDerivAt (fun t => ((Ψ ∘ G) (c1 t)) 1)
          ((fderiv ℝ (Ψ ∘ G) v (EuclideanSpace.single 1 (1 : ℝ))) 1) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ h1
      have hfun_eq : (fun t => ((Ψ ∘ G) (c1 t)) 1) = s_fun := funext fun t => by
        simp [Ψ, G, c1, e_us, e_us_lin, s_fun]
      rw [hfun_eq] at hproj
      exact hproj.deriv.symm
    exact det_two_of_col_zero_eq _ hcol0 hcol1
  have hdet_p : (fderiv ℝ (Ψ ∘ G) v_p).det = ρ * deriv s_fun θ_p := by
    simpa [one_mul] using hdet_calc 1 θ_p (by simp) (by simpa [one_mul] using hθ_p)
  have hdet_m : (fderiv ℝ (Ψ ∘ G) v_m).det = (-ρ) * deriv s_fun θ_m := by
    simpa [neg_one_mul] using hdet_calc (-1) θ_m (by simp) (by simpa [neg_one_mul] using hθ_m)
  have hdet_ne : ∀ v, Manifold.Orientation.orientationSign oE oE (Ψ ∘ G) v ≠ 0 →
      (fderiv ℝ (Ψ ∘ G) v).det ≠ 0 := fun v hv => by
    have hinv : (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ G) v).IsInvertible := by
      by_contra hnot
      exact hv ((Manifold.Orientation.orientationSign_eq_zero_iff (o := oE) (o' := oE)).2 hnot)
    obtain ⟨e, he⟩ := hinv
    let e' : E2 ≃L[ℝ] E2 :=
      (NormedSpace.fromTangentSpace v).symm.trans
        (e.trans (NormedSpace.fromTangentSpace ((Ψ ∘ G) v)))
    have he' : (e' : E2 →L[ℝ] E2) = fderiv ℝ (Ψ ∘ G) v := by
      refine ContinuousLinearMap.ext fun w => ?_
      change NormedSpace.fromTangentSpace ((Ψ ∘ G) v)
        ((e : TangentSpace (𝓡 2) v →L[ℝ] TangentSpace (𝓡 2) ((Ψ ∘ G) v))
          ((NormedSpace.fromTangentSpace v).symm w)) = fderiv ℝ (Ψ ∘ G) v w
      rw [he, mfderiv_eq_fderiv]
      simp
    intro h0
    let eL : E2 →ₗ[ℝ] E2 := (e' : E2 →L[ℝ] E2).toLinearMap
    let esL : E2 →ₗ[ℝ] E2 := (e'.symm : E2 →L[ℝ] E2).toLinearMap
    have h1 : LinearMap.det (esL.comp eL) = 1 := by
      have : esL.comp eL = LinearMap.id := by ext x; simp [esL, eL]
      rw [this, LinearMap.det_id]
    have h2 : LinearMap.det (esL.comp eL) = 0 := by
      rw [LinearMap.det_comp]
      have : LinearMap.det eL = (fderiv ℝ (Ψ ∘ G) v).det := by
        change LinearMap.det ((e' : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = _
        rw [he']
      rw [this, h0, mul_zero]
    have : (1 : ℝ) = 0 := h1.symm.trans h2
    norm_num at this
  have hdp_ne : (fderiv ℝ (Ψ ∘ G) v_p).det ≠ 0 := hdet_ne v_p hcomp_sign_ne
  have hdm_ne : (fderiv ℝ (Ψ ∘ G) v_m).det ≠ 0 := hdet_ne v_m (hcomp_sign_eq ▸ hcomp_sign_ne)
  have hprod_pos : 0 < (fderiv ℝ (Ψ ∘ G) v_p).det * (fderiv ℝ (Ψ ∘ G) v_m).det := by
    rcases lt_or_gt_of_ne hdp_ne with hdp | hdp <;> rcases lt_or_gt_of_ne hdm_ne with hdm | hdm
    · exact mul_pos_of_neg_of_neg hdp hdm
    · exfalso
      have hsp := (Manifold.Orientation.orientationSign_eq_neg_one_iff (o := oE) (o' := oE)).2
        (Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg oE hdp)
      have hsm := (Manifold.Orientation.orientationSign_eq_one_iff (o := oE) (o' := oE)).2
        (isOrientationPreservingAt_of_det_fderiv_pos oE hdm)
      omega
    · exfalso
      have hsp := (Manifold.Orientation.orientationSign_eq_one_iff (o := oE) (o' := oE)).2
        (isOrientationPreservingAt_of_det_fderiv_pos oE hdp)
      have hsm := (Manifold.Orientation.orientationSign_eq_neg_one_iff (o := oE) (o' := oE)).2
        (Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg oE hdm)
      omega
    · exact mul_pos hdp hdm
  rw [hdet_p, hdet_m] at hprod_pos
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  nlinarith only [hprod_pos, hρ2]


end TauCeti
