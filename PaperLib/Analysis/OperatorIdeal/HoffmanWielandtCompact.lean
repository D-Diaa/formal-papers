module

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Singular
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Compact and Hilbert–Schmidt Hoffman–Wielandt Inequalities

Establishes the infinite-dimensional Hoffman–Wielandt (Mirsky) singular-value and eigenvalue
perturbation inequalities for Hilbert–Schmidt operators on arbitrary Hilbert spaces over `ℝ` or
`ℂ`, together with `L²` integral-kernel specializations on compact measure spaces and intervals
`[a, b]`, under standard Lean axioms.

## Main declarations

* **Decreasing singular values of rank-one expansions**:
  - `ContinuousLinearMap.singularValue_eq_of_antitone_hasSum_rankOne`: for an orthonormal rank-one
    expansion `T = ∑' k, ev k • rankOne (u k) (u k)` with antitone nonnegative `ev : ℕ → ℝ`,
    `(T.singularValue k : ℝ) = ev k`.
  - `ContinuousLinearMap.isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne` and
    `ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_hasSum_rankOne`: Hilbert–Schmidt
    characterization and squared norm formula for orthonormal rank-one expansions.
* **Hilbert–Schmidt Hoffman–Wielandt inequalities**:
  - `ContinuousLinearMap.sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub`: for any
    Hilbert–Schmidt operators `T, S : E →L[𝕜] F` and `K : ℕ`,
    `∑ k ∈ Finset.range K, (σ_k(T) - σ_k(S))² ≤ ‖T - S‖_{HS}²`.
  - `ContinuousLinearMap.summable_singularValue_sub_sq` and
    `ContinuousLinearMap.tsum_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub`: the `ℓ²` series
    bound `∑' k, (σ_k(T) - σ_k(S))² ≤ ‖T - S‖_{HS}²`.
  - `ContinuousLinearMap.sum_range_abs_singularValue_sub_le_sqrt_mul_hilbertSchmidtNorm`:
    Cauchy–Schwarz `ℓ¹` truncation bound `∑_{k < K} |σ_k(T) - σ_k(S)| ≤ √K ‖T - S‖_{HS}`.
  - `ContinuousLinearMap.sum_range_singularValue_sub_sq_le_of_sub_isHilbertSchmidt` and
    `ContinuousLinearMap.tsum_eigenvalue_sub_sq_le_of_hasSum_rankOne`,
    `ContinuousLinearMap.sum_range_abs_eigenvalue_sub_le_of_hasSum_rankOne`: variants assuming
    `T` and `T - S` are Hilbert–Schmidt or given by antitone rank-one expansions.
* **Integral-kernel spectral perturbation and trace identities**:
  - `MeasureTheory.sum_range_singularValue_sub_sq_hilbertSchmidtIntegralCLM_le`,
    `MeasureTheory.tsum_singularValue_sub_sq_hilbertSchmidtIntegralCLM_le`,
    `MeasureTheory.sum_range_abs_singularValue_sub_hilbertSchmidtIntegralCLM_le`.
  - `MeasureTheory.sq_norm_toLp_continuousMap_eq_integral_sq`,
    `MeasureTheory.sq_norm_toLp_continuousMap_Icc_eq_intervalIntegral`,
    `MeasureTheory.tsum_singularValue_hilbertSchmidtIntegralCLM_eq_intervalIntegral`,
    `MeasureTheory.tsum_sq_singularValue_hilbertSchmidtIntegralCLM_eq_intervalIntegral`,
    `MeasureTheory.sum_range_abs_singularValue_sub_continuousMap_Icc_le`.
* **Non-vacuity and sharpness witnesses**:
  - `ContinuousLinearMap.exists_hoffmanWielandt_equality_witness_lp_real`: infinite-dimensional
    diagonal operators on `ℓ²(ℕ, ℝ)` attaining exact equality.
  - `ContinuousLinearMap.exists_hoffmanWielandt_strict_witness_fin_two`: non-commuting positive
    operators on `ℝ²` exhibiting strict inequality.

## References

* A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a normal matrix*,
  Duke Math. J. **20** (1953), 37–39.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. **11**
  (1960), 50–59.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2005), Chapters 1–2.
-/

public section

noncomputable section

open Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal BigOperators lp

namespace ContinuousLinearMap

universe u v w

/-! ### 1. Singular Values and Hilbert–Schmidt Norm of Orthonormal Rank-One Expansions -/

section RankOne

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma decreasingRearrangement_eq_of_antitone {ev : ℕ → ℝ} (hanti : Antitone ev)
    (hnn : ∀ k, 0 ≤ ev k) (k : ℕ) : TauCeti.decreasingRearrangement ev k = ev k := by
  have hbdd : BddAbove (Set.range ev) := ⟨ev 0, by rintro _ ⟨n, rfl⟩; exact hanti (Nat.zero_le n)⟩
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (hnn k) (s := Finset.range k)
      (by simp) fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    exact hanti hi
  · refine TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (k + 1)) (by simp)
      fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact hanti hi

omit [CompleteSpace H] in
private lemma apply_of_orthonormal_hasSum_rankOne {ι : Type*} {T : H →L[𝕜] H} {u : ι → H}
    {ev : ι → ℝ} (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T) (r : ι) :
    T (u r) = (ev r : 𝕜) • u r := by
  classical
  have h1 := hsum.mapL (ContinuousLinearMap.apply 𝕜 H (u r))
  have h2 : HasSum (fun r' ↦ if r' = r then (ev r : 𝕜) • u r else (0 : H))
      ((ev r : 𝕜) • u r) := by
    simpa [eq_comm] using hasSum_ite_eq r ((ev r : 𝕜) • u r)
  have h3 : HasSum (fun r' ↦ if r' = r then (ev r : 𝕜) • u r else (0 : H)) (T (u r)) := by
    refine h1.congr_fun fun r' ↦ ?_
    change (if r' = r then (ev r : 𝕜) • u r else 0) =
      ((ev r' : 𝕜) • rankOne 𝕜 (u r') (u r')) (u r)
    rw [smul_apply, rankOne_apply]
    by_cases hrr' : r' = r
    · subst hrr'
      simp [hu.1 r']
    · simp [hrr', hu.2 hrr']
  exact (h3.unique h2)

omit [CompleteSpace H] in
private lemma apply_eq_zero_of_orth_hasSum_rankOne {ι : Type*} {T : H →L[𝕜] H} {u : ι → H}
    {ev : ι → ℝ} (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T)
    {x : H} (hx : ∀ r, ⟪u r, x⟫_𝕜 = 0) : T x = 0 := by
  have h1 : HasSum (fun _ : ι ↦ (0 : H)) (T x) := by
    refine (hsum.mapL (ContinuousLinearMap.apply 𝕜 H x)).congr_fun fun r ↦ ?_
    simp [rankOne_apply, hx r]
  exact h1.unique hasSum_zero

private lemma exists_hilbertBasis_extending_orthonormal {ι : Type*} {u : ι → H}
    (hu : Orthonormal 𝕜 u) :
    ∃ (B : Set H) (b : HilbertBasis B 𝕜 H) (emb : ι → B),
      Function.Injective emb ∧
      (∀ r, b (emb r) = u r) ∧
      (∀ β, β ∉ Set.range emb → ∀ r, ⟪u r, b β⟫_𝕜 = 0) := by
  have hu_inj : Function.Injective u := hu.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range u → H) :=
    ⟨by rintro ⟨_, r, rfl⟩; exact hu.1 r,
      by
        rintro ⟨_, r, rfl⟩ ⟨_, r', rfl⟩ hne
        exact hu.2 fun hrr' ↦ hne (Subtype.ext (congrArg u hrr'))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun r ↦ ⟨u r, hB_sub ⟨r, rfl⟩⟩
  have hb_emb (r : ι) : b (emb r) = u r := by rw [hb_coe]
  refine ⟨B, b, emb, fun _ _ h ↦ hu_inj (congrArg Subtype.val h), hb_emb, ?_⟩
  intro β hβ r
  have hne : emb r ≠ β := fun h ↦ hβ ⟨r, h⟩
  have h1 : ⟪b (emb r), b β⟫_𝕜 = 0 := b.orthonormal.2 hne
  rwa [hb_emb r] at h1

/-- For an orthonormal rank-one expansion `T = ∑' k, ev k • rankOne 𝕜 (u k) (u k)` with antitone
nonnegative coefficients `ev : ℕ → ℝ`, the `k`-th singular value of `T` equals `ev k`. -/
theorem singularValue_eq_of_antitone_hasSum_rankOne {T : H →L[𝕜] H} {u : ℕ → H} {ev : ℕ → ℝ}
    (hu : Orthonormal 𝕜 u) (hanti : Antitone ev) (hnn : ∀ k, 0 ≤ ev k)
    (hsum : HasSum (fun k : ℕ ↦ (ev k : 𝕜) • rankOne 𝕜 (u k) (u k)) T) (k : ℕ) :
    (T.singularValue k : ℝ) = ev k := by
  classical
  obtain ⟨B, b, emb, hemb_inj, hb_emb, hb_orth⟩ := exists_hilbertBasis_extending_orthonormal hu
  have hT_emb (r : ℕ) : T (b (emb r)) = (ev r : 𝕜) • u r := by
    rw [hb_emb r]
    exact apply_of_orthonormal_hasSum_rankOne hu hsum r
  have hT_out (β : B) (hβ : β ∉ Set.range emb) : T (b β) = 0 :=
    apply_eq_zero_of_orth_hasSum_rankOne hsum (hb_orth β hβ)
  have hpair : Pairwise fun i j : B ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := by
    intro i j hij
    by_cases hi : i ∈ Set.range emb
    · obtain ⟨ri, rfl⟩ := hi
      by_cases hj : j ∈ Set.range emb
      · obtain ⟨rj, rfl⟩ := hj
        have hne : ri ≠ rj := fun h ↦ hij (congrArg emb h)
        rw [hT_emb ri, hT_emb rj, inner_smul_left, inner_smul_right, hu.2 hne, mul_zero, mul_zero]
      · rw [hT_out j hj, inner_zero_right]
    · rw [hT_out i hi, inner_zero_left]
  rw [b.singularValue_eq_decreasingRearrangement hpair k]
  have hnorm_emb (r : ℕ) : ‖T (b (emb r))‖ = ev r := by
    rw [hT_emb r, norm_smul, hu.1 r, mul_one, RCLike.norm_ofReal, abs_of_nonneg (hnn r)]
  have hbdd : BddAbove (Set.range fun β : B ↦ ‖T (b β)‖) := by
    refine ⟨ev 0, ?_⟩
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : β ∈ Set.range emb
    · obtain ⟨r, rfl⟩ := hβ
      rw [hnorm_emb r]
      exact hanti (Nat.zero_le r)
    · rw [hT_out β hβ, norm_zero]
      exact hnn 0
  have hsupp : ∀ β : B, 0 < ‖T (b β)‖ → β ∈ Set.range emb := by
    intro β hpos
    by_contra hnot
    rw [hT_out β hnot, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [← TauCeti.decreasingRearrangement_comp_subtypeVal hsupp k]
  let e : ℕ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hcomp :
      TauCeti.decreasingRearrangement (fun β : Set.range emb ↦ ‖T (b β.1)‖) k =
        TauCeti.decreasingRearrangement ev k := by
    rw [decreasingRearrangement_eq_of_antitone hanti hnn k]
    refine le_antisymm ?_ ?_
    · refine TauCeti.decreasingRearrangement_le_of_card_le (hnn k)
        (s := (Finset.range k).image e) ?_ ?_
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
      · intro β hβ
        have hnot : e.symm β ∉ Finset.range k := fun hmem ↦ by
          apply hβ
          refine Finset.mem_image.mpr ⟨e.symm β, hmem, e.apply_symm_apply β⟩
        rw [Finset.mem_range, not_lt] at hnot
        have hβ_eq : β.1 = emb (e.symm β) := by
          have := e.apply_symm_apply β
          exact congrArg Subtype.val this.symm
        rw [hβ_eq, hnorm_emb]
        exact hanti hnot
    · have hbdd' : BddAbove (Set.range fun β : Set.range emb ↦ ‖T (b β.1)‖) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M, by rintro _ ⟨β, rfl⟩; exact hM ⟨β.1, rfl⟩⟩
      refine TauCeti.le_decreasingRearrangement hbdd'
        (s := (Finset.range (k + 1)).image e) ?_ ?_
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
      · intro β hβ
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
        rw [Finset.mem_range, Nat.lt_succ_iff] at hr
        change ev k ≤ ‖T (b (emb r))‖
        rw [hnorm_emb r]
        exact hanti hr
  rw [hcomp, decreasingRearrangement_eq_of_antitone hanti hnn k]

/-- An operator given by an orthonormal rank-one expansion `T = ∑' r, ev r • |u r⟩⟨u r|` is
Hilbert–Schmidt if and only if `fun r ↦ (ev r) ^ 2` is summable. -/
theorem isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne {ι : Type*} {T : H →L[𝕜] H}
    {u : ι → H} {ev : ι → ℝ} (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T) :
    T.IsHilbertSchmidt ↔ Summable fun r ↦ (ev r) ^ 2 := by
  classical
  obtain ⟨B, b, emb, hemb_inj, hb_emb, hb_orth⟩ := exists_hilbertBasis_extending_orthonormal hu
  have hnorm_emb (r : ι) : ‖T (b (emb r))‖ ^ 2 = (ev r) ^ 2 := by
    rw [hb_emb r, apply_of_orthonormal_hasSum_rankOne hu hsum r, norm_smul, hu.1 r, mul_one,
      RCLike.norm_ofReal, sq_abs]
  have hT_out (β : B) (hβ : β ∉ Set.range emb) : ‖T (b β)‖ ^ 2 = 0 := by
    rw [apply_eq_zero_of_orth_hasSum_rankOne hsum (hb_orth β hβ), norm_zero, sq, mul_zero]
  rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
    T.hilbertSchmidtEnergy_ne_top_iff_summable b]
  refine ⟨fun hB ↦ (hB.comp_injective hemb_inj).congr hnorm_emb, fun hev ↦ ?_⟩
  let e : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hsub : Summable ((fun β : B ↦ ‖T (b β)‖ ^ 2) ∘ ((↑) : Set.range emb → B)) := by
    rw [← e.summable_iff]
    exact hev.congr fun r ↦ (hnorm_emb r).symm
  refine ((summable_subtype_iff_indicator (s := Set.range emb)).mp hsub).congr fun β ↦ ?_
  by_cases hβ : β ∈ Set.range emb
  · simp [hβ]
  · simp [hβ, hT_out β hβ]

/-- For a Hilbert–Schmidt operator given by an orthonormal rank-one expansion
`T = ∑' r, ev r • |u r⟩⟨u r|`, its squared Hilbert–Schmidt norm equals `∑' r, (ev r) ^ 2`. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_sq_of_hasSum_rankOne {ι : Type*} {T : H →L[𝕜] H}
    {u : ι → H} {ev : ι → ℝ} (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T)
    (hsq : Summable fun r ↦ (ev r) ^ 2) :
    T.hilbertSchmidtNorm ^ 2 = ∑' r, (ev r) ^ 2 := by
  classical
  obtain ⟨B, b, emb, hemb_inj, hb_emb, hb_orth⟩ := exists_hilbertBasis_extending_orthonormal hu
  have hHS : T.IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne hu hsum).mpr hsq
  have hnorm_emb (r : ι) : ‖T (b (emb r))‖ ^ 2 = (ev r) ^ 2 := by
    rw [hb_emb r, apply_of_orthonormal_hasSum_rankOne hu hsum r, norm_smul, hu.1 r, mul_one,
      RCLike.norm_ofReal, sq_abs]
  have hsupp : Function.support (fun β : B ↦ ‖T (b β)‖ ^ 2) ⊆ Set.range emb := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_contra hnot
    exact hβ (by rw [apply_eq_zero_of_orth_hasSum_rankOne hsum (hb_orth β hnot), norm_zero]; simp)
  let e : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  rw [← hHS.tsum_norm_sq_apply b, ← tsum_subtype_eq_of_support_subset hsupp, ← e.tsum_eq]
  exact tsum_congr hnorm_emb

end RankOne

/-! ### 2. Hilbert–Schmidt Hoffman–Wielandt Inequality -/

section HoffmanWielandt

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma singularValue_eq_compression_of_orth_zero_range_le
    {T : E →L[𝕜] F} {U : Submodule 𝕜 E} {W : Submodule 𝕜 F}
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 W]
    (hker : ∀ x ∈ Uᗮ, T x = 0) (hrange : ∀ x, T x ∈ W) (n : ℕ) :
    T.singularValue n =
      (W.orthogonalProjectionOnto.comp (T.comp U.subtypeL)).singularValue n := by
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  set C : U →L[𝕜] W := W.orthogonalProjectionOnto.comp (T.comp U.subtypeL)
  refine le_antisymm ?_ ?_
  · have hfac : T = W.subtypeL.comp (C.comp U.orthogonalProjectionOnto) := by
      ext x
      have hdecomp : x = (U.orthogonalProjectionOnto x : E) +
          (x - (U.orthogonalProjectionOnto x : E)) := by abel
      have horth : x - (U.orthogonalProjectionOnto x : E) ∈ Uᗮ :=
        Submodule.sub_starProjection_mem_orthogonal x
      have hTx : T x = T (U.orthogonalProjectionOnto x : E) := by
        calc T x = T ((U.orthogonalProjectionOnto x : E) +
              (x - (U.orthogonalProjectionOnto x : E))) := congrArg T hdecomp
          _ = T (U.orthogonalProjectionOnto x : E) +
              T (x - (U.orthogonalProjectionOnto x : E)) := map_add T _ _
          _ = T (U.orthogonalProjectionOnto x : E) := by rw [hker _ horth, add_zero]
      change T x = (W.orthogonalProjectionOnto (T (U.orthogonalProjectionOnto x : E)) : F)
      rw [hTx]
      exact (Submodule.starProjection_eq_self_iff.mpr (hrange _)).symm
    have h1 := ContinuousLinearMap.singularValue_comp_comp_le
      W.subtypeL C U.orthogonalProjectionOnto n
    rw [← hfac] at h1
    have hW1 : ‖W.subtypeL‖₊ ≤ 1 := by exact_mod_cast Submodule.norm_subtypeL_le W
    have hU1 : ‖U.orthogonalProjectionOnto‖₊ ≤ 1 := by
      exact_mod_cast Submodule.orthogonalProjectionOnto_norm_le U
    calc T.singularValue n ≤ ‖W.subtypeL‖₊ * C.singularValue n * ‖U.orthogonalProjectionOnto‖₊ := h1
      _ ≤ 1 * C.singularValue n * 1 := by gcongr
      _ = C.singularValue n := by simp
  · exact T.singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le W U n

omit [CompleteSpace F] in
private lemma sum_range_singularValue_sub_sq_le_of_common_subspaces
    {T S : E →L[𝕜] F} {U : Submodule 𝕜 E} {W : Submodule 𝕜 F}
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 W]
    (hTker : ∀ x ∈ Uᗮ, T x = 0) (hTrange : ∀ x, T x ∈ W)
    (hSker : ∀ x ∈ Uᗮ, S x = 0) (hSrange : ∀ x, S x ∈ W)
    (hTS : (T - S).IsHilbertSchmidt) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 ≤
      (T - S).hilbertSchmidtNorm ^ 2 := by
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  set C_T : U →L[𝕜] W := W.orthogonalProjectionOnto.comp (T.comp U.subtypeL)
  set C_S : U →L[𝕜] W := W.orthogonalProjectionOnto.comp (S.comp U.subtypeL)
  set m : ℕ := min (Module.finrank 𝕜 U) (Module.finrank 𝕜 W)
  have hsing_T (k : ℕ) : (T.singularValue k : ℝ) = (C_T : U →ₗ[𝕜] W).singularValues k := by
    rw [singularValue_eq_compression_of_orth_zero_range_le hTker hTrange k,
      C_T.singularValue_eq_linearMap_singularValues k]
  have hsing_S (k : ℕ) : (S.singularValue k : ℝ) = (C_S : U →ₗ[𝕜] W).singularValues k := by
    rw [singularValue_eq_compression_of_orth_zero_range_le hSker hSrange k,
      C_S.singularValue_eq_linearMap_singularValues k]
  have hzero_ge (k : ℕ) (hk : m ≤ k) :
      ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 = 0 := by
    have hsing_zero (C : U →L[𝕜] W) : C.singularValue k = 0 := by
      rcases min_cases (Module.finrank 𝕜 U) (Module.finrank 𝕜 W) with ⟨hm, _⟩ | ⟨hm, _⟩
      · refine C.singularValue_eq_zero_of_rank_domain_le ?_
        rw [← Module.finrank_eq_rank]
        dsimp only [m] at hk
        rw [hm] at hk
        exact_mod_cast hk
      · refine C.singularValue_eq_zero_of_rank_le ?_
        dsimp only [m] at hk
        rw [hm] at hk
        calc C.rank ≤ Module.rank 𝕜 W := Submodule.rank_le _
          _ = (Module.finrank 𝕜 W : Cardinal) := (Module.finrank_eq_rank 𝕜 W).symm
          _ ≤ (k : Cardinal) := by exact_mod_cast hk
    rw [singularValue_eq_compression_of_orth_zero_range_le hTker hTrange k,
      singularValue_eq_compression_of_orth_zero_range_le hSker hSrange k,
      hsing_zero C_T, hsing_zero C_S]
    simp
  have hle_m :
      ∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 ≤
        ∑ i : Fin m, ((T.singularValue i : ℝ) - (S.singularValue i : ℝ)) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) m]
    by_cases hKm : K ≤ m
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKm)
        fun _ _ _ ↦ sq_nonneg _
    · push Not at hKm
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k ↦ ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) hKm.le
      rw [← hsplit]
      have htail :
          ∑ k ∈ Finset.Ico m K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hzero_ge k (Finset.mem_Ico.mp hk).1
      rw [htail, add_zero]
  have hHW :
      ∑ i : Fin m, ((T.singularValue i : ℝ) - (S.singularValue i : ℝ)) ^ 2 ≤
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 U W
          ((C_T : U →ₗ[𝕜] W) - (C_S : U →ₗ[𝕜] W)) ^ 2 := by
    simp_rw [hsing_T, hsing_S]
    exact LinearMap.sum_sq_singularValues_sub_le_sq_frobenius_apply_sub
      (C_T : U →ₗ[𝕜] W) (C_S : U →ₗ[𝕜] W)
  have hCsub : C_T - C_S = W.orthogonalProjectionOnto.comp ((T - S).comp U.subtypeL) := by
    ext x
    simp [C_T, C_S]
  have hfrob :
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 U W
          ((C_T : U →ₗ[𝕜] W) - (C_S : U →ₗ[𝕜] W)) ^ 2 =
        (C_T - C_S).hilbertSchmidtNorm ^ 2 := by
    let bU := (stdOrthonormalBasis 𝕜 U).toHilbertBasis
    rw [(C_T - C_S).sq_hilbertSchmidtNorm bU,
      (C_T - C_S).hilbertSchmidtEnergy_eq_ofReal_sq_frobenius bU,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have hcomp_le : (C_T - C_S).hilbertSchmidtNorm ≤ (T - S).hilbertSchmidtNorm := by
    let bE := (exists_hilbertBasis 𝕜 E).choose_spec.choose
    have hfin : (T - S).hilbertSchmidtEnergy bE ≠ ∞ := hTS.hilbertSchmidtEnergy_ne_top bE
    rw [hCsub]
    have h1 := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
      W.orthogonalProjectionOnto (T - S) U.subtypeL bE hfin
    have hW1 : ‖W.orthogonalProjectionOnto‖ ≤ 1 := Submodule.orthogonalProjectionOnto_norm_le W
    have hU1 : ‖U.subtypeL‖ ≤ 1 := Submodule.norm_subtypeL_le U
    have hnn : 0 ≤ (T - S).hilbertSchmidtNorm := (T - S).hilbertSchmidtNorm_nonneg
    calc (W.orthogonalProjectionOnto.comp ((T - S).comp U.subtypeL)).hilbertSchmidtNorm
        ≤ ‖W.orthogonalProjectionOnto‖ * (T - S).hilbertSchmidtNorm * ‖U.subtypeL‖ := h1
      _ ≤ 1 * (T - S).hilbertSchmidtNorm * 1 := by gcongr
      _ = (T - S).hilbertSchmidtNorm := by ring
  calc ∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2
      ≤ ∑ i : Fin m, ((T.singularValue i : ℝ) - (S.singularValue i : ℝ)) ^ 2 := hle_m
    _ ≤ (C_T - C_S).hilbertSchmidtNorm ^ 2 := by rwa [← hfrob]
    _ ≤ (T - S).hilbertSchmidtNorm ^ 2 :=
        pow_le_pow_left₀ (C_T - C_S).hilbertSchmidtNorm_nonneg hcomp_le 2

private lemma exists_finiteRank_approx_hilbertSchmidt {T : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T₁ : E →L[𝕜] F) (U : Submodule 𝕜 E) (W : Submodule 𝕜 F),
      FiniteDimensional 𝕜 U ∧
      FiniteDimensional 𝕜 W ∧
      (∀ x ∈ Uᗮ, T₁ x = 0) ∧
      (∀ x, T₁ x ∈ W) ∧
      T₁.IsHilbertSchmidt ∧
      (T - T₁).hilbertSchmidtNorm < ε := by
  classical
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have hTc : IsCompactOperator T :=
    T.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hT.hilbertSchmidtEnergy_ne_top b₀)
  obtain ⟨ι, e, f, σ, _, he, hf, _, _, hsum, _⟩ := hTc.exists_orthonormal_hasSum_rankOne
  have he_inj : Function.Injective e := he.linearIndependent.injective
  have herange : Orthonormal 𝕜 ((↑) : Set.range e → E) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact he.1 i,
      by
        rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
        exact he.2 fun hij ↦ hne (Subtype.ext (congrArg e hij))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := herange.exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨e i, hB_sub ⟨i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ he_inj (congrArg Subtype.val h)
  have hb_emb (i : ι) : b (emb i) = e i := by rw [hb_coe]
  have hb_orth (β : B) (hβ : β ∉ Set.range emb) (i : ι) : ⟪e i, b β⟫_𝕜 = 0 := by
    have hne : emb i ≠ β := fun h ↦ hβ ⟨i, h⟩
    have h1 : ⟪b (emb i), b β⟫_𝕜 = 0 := b.orthonormal.2 hne
    rwa [hb_emb i] at h1
  have hTe (i : ι) : T (e i) = (σ i : 𝕜) • f i := by
    have h1 := hsum.mapL (ContinuousLinearMap.apply 𝕜 F (e i))
    have h2 : HasSum (fun j ↦ if j = i then (σ i : 𝕜) • f i else (0 : F))
        ((σ i : 𝕜) • f i) := by
      simpa [eq_comm] using hasSum_ite_eq i ((σ i : 𝕜) • f i)
    have h3 : HasSum (fun j ↦ if j = i then (σ i : 𝕜) • f i else (0 : F)) (T (e i)) := by
      refine h1.congr_fun fun j ↦ ?_
      change (if j = i then (σ i : 𝕜) • f i else 0) = ((σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) (e i)
      rw [smul_apply, rankOne_apply]
      by_cases hji : j = i
      · subst hji; simp [he.1 j]
      · simp [hji, he.2 hji]
    exact h3.unique h2
  have hTout (β : B) (hβ : β ∉ Set.range emb) : T (b β) = 0 := by
    have h1 : HasSum (fun _ : ι ↦ (0 : F)) (T (b β)) := by
      refine (hsum.mapL (ContinuousLinearMap.apply 𝕜 F (b β))).congr_fun fun i ↦ ?_
      simp [rankOne_apply, hb_orth β hβ i]
    exact h1.unique hasSum_zero
  have hsq_summable : Summable fun i : ι ↦ (σ i) ^ 2 := by
    refine ((hT.summable_norm_sq_apply b).comp_injective hemb_inj).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hb_emb i, hTe i, norm_smul, hf.1 i, mul_one, RCLike.norm_ofReal, sq_abs]
  have hhasSum_sq := hsq_summable.hasSum
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hhasSum_sq (ε ^ 2) hε2)
  set T₁ : E →L[𝕜] F := ∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)
  set U : Submodule 𝕜 E := Submodule.span 𝕜 (e '' (s : Set ι))
  set W : Submodule 𝕜 F := Submodule.span 𝕜 (f '' (s : Set ι))
  have hUfin : FiniteDimensional 𝕜 U :=
    FiniteDimensional.span_of_finite 𝕜 ((s.finite_toSet).image e)
  have hWfin : FiniteDimensional 𝕜 W :=
    FiniteDimensional.span_of_finite 𝕜 ((s.finite_toSet).image f)
  have hT₁ker : ∀ x ∈ Uᗮ, T₁ x = 0 := by
    intro x hx
    simp only [T₁, sum_apply, smul_apply, rankOne_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have heU : e i ∈ U := Submodule.subset_span ⟨i, hi, rfl⟩
    have horth : ⟪e i, x⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal heU hx
    simp [horth]
  have hT₁range : ∀ x, T₁ x ∈ W := by
    intro x
    simp only [T₁, sum_apply, smul_apply, rankOne_apply]
    refine Submodule.sum_mem W fun i hi ↦ ?_
    exact Submodule.smul_mem W _ (Submodule.smul_mem W _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  have hT₁HS : T₁.IsHilbertSchmidt := by
    refine IsHilbertSchmidt.finset_sum fun i _ ↦ ?_
    refine IsHilbertSchmidt.smul ?_ _
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hzero (β : B) (hβ : β ≠ emb i) :
        ‖(rankOne 𝕜 (f i) (e i)) (b β)‖ₑ ^ 2 = 0 := by
      have horth : ⟪e i, b β⟫_𝕜 = 0 := by
        have h1 : ⟪b (emb i), b β⟫_𝕜 = 0 := b.orthonormal.2 hβ.symm
        rwa [hb_emb i] at h1
      simp [rankOne_apply, horth]
    rw [tsum_eq_single (emb i) hzero]
    simp [hb_emb i, rankOne_apply, he.1 i]
  have hdiffHS : (T - T₁).IsHilbertSchmidt := hT.sub hT₁HS
  have hT₁_emb (i : ι) : T₁ (e i) = if i ∈ s then (σ i : 𝕜) • f i else 0 := by
    simp only [T₁, sum_apply, smul_apply, rankOne_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp [hi, he.1 i]
      · intro j _ hji
        simp [he.2 hji]
      · intro hni; exact absurd hi hni
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [he.2 hji]
  have hdiff_emb (i : ι) :
      ‖(T - T₁) (b (emb i))‖ ^ 2 = if i ∈ s then 0 else (σ i) ^ 2 := by
    rw [hb_emb i, sub_apply, hTe i, hT₁_emb i]
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, norm_smul, hf.1 i, sq_abs]
  have hdiff_out (β : B) (hβ : β ∉ Set.range emb) : (T - T₁) (b β) = 0 := by
    rw [sub_apply, hTout β hβ, zero_sub, neg_eq_zero]
    simp only [T₁, sum_apply, smul_apply, rankOne_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hb_orth β hβ i]
  have hsupp : Function.support (fun β : B ↦ ‖(T - T₁) (b β)‖ ^ 2) ⊆ Set.range emb := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_contra hnot
    exact hβ (by rw [hdiff_out β hnot, norm_zero]; simp)
  let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hnorm_sq : (T - T₁).hilbertSchmidtNorm ^ 2 = (∑' i, (σ i) ^ 2) - ∑ i ∈ s, (σ i) ^ 2 := by
    rw [← hdiffHS.tsum_norm_sq_apply b, ← tsum_subtype_eq_of_support_subset hsupp,
      ← e_range.tsum_eq]
    have hcongr : (∑' i : ι, ‖(T - T₁) (b (e_range i).1)‖ ^ 2) =
        ∑' i : ι, if i ∈ s then (0 : ℝ) else (σ i) ^ 2 :=
      tsum_congr fun i ↦ by simpa [e_range] using hdiff_emb i
    rw [hcongr]
    have hsplit := hsq_summable.sum_add_tsum_compl (s := s)
    have hcompl : (∑' i : ι, if i ∈ s then (0 : ℝ) else (σ i) ^ 2) =
        ∑' i : ↥((s : Set ι)ᶜ), (σ i.1) ^ 2 := by
      have hsub_supp : Function.support (fun i : ι ↦ if i ∈ s then (0 : ℝ) else (σ i) ^ 2) ⊆
          (s : Set ι)ᶜ := by
        intro i hi
        rw [Function.mem_support] at hi
        intro hmem
        exact hi (ite_eq_left_iff.mpr fun h ↦ absurd hmem h)
      rw [← tsum_subtype_eq_of_support_subset hsub_supp]
      refine tsum_congr fun i ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem i.2
    rw [hcompl]
    linarith
  have hdist := hs s le_rfl
  rw [Real.dist_eq, abs_of_nonpos] at hdist
  · have hlt : (T - T₁).hilbertSchmidtNorm ^ 2 < ε ^ 2 := by linarith
    have hnorm_lt : (T - T₁).hilbertSchmidtNorm < ε := by
      nlinarith [(T - T₁).hilbertSchmidtNorm_nonneg, hε]
    exact ⟨T₁, U, W, hUfin, hWfin, hT₁ker, hT₁range, hT₁HS, hnorm_lt⟩
  · have hle : ∑ i ∈ s, (σ i) ^ 2 ≤ ∑' i, (σ i) ^ 2 :=
      hsq_summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    linarith

omit [CompleteSpace F] in
private lemma abs_hilbertSchmidtNorm_sub_le {A B : E →L[𝕜] F}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    |A.hilbertSchmidtNorm - B.hilbertSchmidtNorm| ≤ (A - B).hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have h1 : A.hilbertSchmidtNorm ≤ (A - B).hilbertSchmidtNorm + B.hilbertSchmidtNorm := by
    have := ContinuousLinearMap.hilbertSchmidtNorm_add_le (A - B) B b
      ((hA.sub hB).hilbertSchmidtEnergy_ne_top b)
    simpa [sub_add_cancel] using this
  have h2 : B.hilbertSchmidtNorm ≤ (B - A).hilbertSchmidtNorm + A.hilbertSchmidtNorm := by
    have := ContinuousLinearMap.hilbertSchmidtNorm_add_le (B - A) A b
      ((hB.sub hA).hilbertSchmidtEnergy_ne_top b)
    simpa [sub_add_cancel] using this
  have hneg : (B - A).hilbertSchmidtNorm = (A - B).hilbertSchmidtNorm := by
    have hBA : B - A = (-1 : 𝕜) • (A - B) := by simp
    rw [hBA, ContinuousLinearMap.hilbertSchmidtNorm_smul]
    simp
  rw [hneg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Hilbert–Schmidt Hoffman–Wielandt (Mirsky) inequality (partial sums).** For any two
Hilbert–Schmidt operators `T, S : E →L[𝕜] F` and every `K : ℕ`,
`∑ k ∈ Finset.range K, (T.singularValue k - S.singularValue k)^2 ≤ (T - S).hilbertSchmidtNorm^2`.
-/
theorem sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub
    {T S : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) (hS : S.IsHilbertSchmidt) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 ≤
      (T - S).hilbertSchmidtNorm ^ 2 := by
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set M : ℝ := max (‖T‖ + ‖S‖ + 1) ((T - S).hilbertSchmidtNorm + 1)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (by linarith [(T - S).hilbertSchmidtNorm_nonneg]) (le_max_right _ _)
  set η : ℝ := min 1 (δ / (8 * ((K : ℝ) + 1) * M))
  have hM_ge1 : 1 ≤ M := le_trans (by linarith [(T - S).hilbertSchmidtNorm_nonneg])
    (le_max_right _ _)
  have hdenom_pos : 0 < 8 * ((K : ℝ) + 1) * M := by positivity
  have hη_pos : 0 < η := lt_min one_pos (div_pos hδ hdenom_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le : η ≤ δ / (8 * ((K : ℝ) + 1) * M) := min_le_right _ _
  obtain ⟨T₁, U₁, W₁, hU₁, hW₁, hT₁ker, hT₁range, hT₁HS, hTT₁⟩ :=
    exists_finiteRank_approx_hilbertSchmidt hT hη_pos
  obtain ⟨S₁, U₂, W₂, hU₂, hW₂, hS₁ker, hS₁range, hS₁HS, hSS₁⟩ :=
    exists_finiteRank_approx_hilbertSchmidt hS hη_pos
  have : FiniteDimensional 𝕜 U₁ := hU₁
  have : FiniteDimensional 𝕜 W₁ := hW₁
  have : FiniteDimensional 𝕜 U₂ := hU₂
  have : FiniteDimensional 𝕜 W₂ := hW₂
  set U : Submodule 𝕜 E := U₁ ⊔ U₂
  set W : Submodule 𝕜 F := W₁ ⊔ W₂
  have : FiniteDimensional 𝕜 U := Submodule.finiteDimensional_sup U₁ U₂
  have : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_sup W₁ W₂
  have hT₁ker' : ∀ x ∈ Uᗮ, T₁ x = 0 := fun x hx ↦
    hT₁ker x (Submodule.orthogonal_le le_sup_left hx)
  have hS₁ker' : ∀ x ∈ Uᗮ, S₁ x = 0 := fun x hx ↦
    hS₁ker x (Submodule.orthogonal_le le_sup_right hx)
  have hT₁range' : ∀ x, T₁ x ∈ W := fun x ↦ Submodule.mem_sup_left (hT₁range x)
  have hS₁range' : ∀ x, S₁ x ∈ W := fun x ↦ Submodule.mem_sup_right (hS₁range x)
  have hfin_hw := sum_range_singularValue_sub_sq_le_of_common_subspaces
    hT₁ker' hT₁range' hS₁ker' hS₁range' (hT₁HS.sub hS₁HS) K
  have hT_op : ‖T - T₁‖ ≤ η :=
    ((T - T₁).norm_le_hilbertSchmidtNorm b ((hT.sub hT₁HS).hilbertSchmidtEnergy_ne_top b)).trans
      hTT₁.le
  have hS_op : ‖S - S₁‖ ≤ η :=
    ((S - S₁).norm_le_hilbertSchmidtNorm b ((hS.sub hS₁HS).hilbertSchmidtEnergy_ne_top b)).trans
      hSS₁.le
  have hterm (k : ℕ) :
      ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 -
        ((T₁.singularValue k : ℝ) - (S₁.singularValue k : ℝ)) ^ 2 ≤
          8 * M * η := by
    set a : ℝ := (T.singularValue k : ℝ) - (S.singularValue k : ℝ)
    set a₁ : ℝ := (T₁.singularValue k : ℝ) - (S₁.singularValue k : ℝ)
    have hda : |a - a₁| ≤ 2 * η := by
      have h1 : |(T.singularValue k : ℝ) - (T₁.singularValue k : ℝ)| ≤ η :=
        (T.abs_singularValue_sub_singularValue_le T₁ k).trans hT_op
      have h2 : |(S.singularValue k : ℝ) - (S₁.singularValue k : ℝ)| ≤ η :=
        (S.abs_singularValue_sub_singularValue_le S₁ k).trans hS_op
      have hsplit : a - a₁ = ((T.singularValue k : ℝ) - (T₁.singularValue k : ℝ)) -
          ((S.singularValue k : ℝ) - (S₁.singularValue k : ℝ)) := by ring
      rw [hsplit]
      exact (abs_sub _ _).trans (by linarith)
    have ha_le : |a| ≤ ‖T‖ + ‖S‖ := by
      have hTle : (T.singularValue k : ℝ) ≤ ‖T‖ := by
        exact_mod_cast T.singularValue_le_nnnorm k
      have hSle : (S.singularValue k : ℝ) ≤ ‖S‖ := by
        exact_mod_cast S.singularValue_le_nnnorm k
      exact abs_le.mpr ⟨by linarith [NNReal.coe_nonneg (T.singularValue k)],
        by linarith [NNReal.coe_nonneg (S.singularValue k)]⟩
    have ha1_le : |a₁| ≤ ‖T‖ + ‖S‖ + 2 * η := by
      have htri : |a₁| - |a| ≤ |a - a₁| := by
        have := abs_sub_abs_le_abs_sub a₁ a
        rwa [abs_sub_comm a₁ a] at this
      linarith
    have hsum_abs : |a + a₁| ≤ 4 * M := by
      have h1 : ‖T‖ + ‖S‖ + 1 ≤ M := le_max_left _ _
      exact (abs_add_le a a₁).trans (by linarith)
    have hprod : a ^ 2 - a₁ ^ 2 ≤ |a - a₁| * |a + a₁| := by
      have hsq : a ^ 2 - a₁ ^ 2 = (a - a₁) * (a + a₁) := by ring
      rw [hsq]
      exact (le_abs_self _).trans_eq (abs_mul _ _)
    calc a ^ 2 - a₁ ^ 2 ≤ |a - a₁| * |a + a₁| := hprod
      _ ≤ (2 * η) * (4 * M) := by gcongr
      _ = 8 * M * η := by ring
  have hsum_diff :
      (∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) -
        (∑ k ∈ Finset.range K, ((T₁.singularValue k : ℝ) - (S₁.singularValue k : ℝ)) ^ 2) ≤
          (K : ℝ) * (8 * M * η) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range K,
          (((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 -
            ((T₁.singularValue k : ℝ) - (S₁.singularValue k : ℝ)) ^ 2)
        ≤ ∑ _k ∈ Finset.range K, (8 * M * η) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (K : ℝ) * (8 * M * η) := by simp
  have hhs_diff :
      (T₁ - S₁).hilbertSchmidtNorm - (T - S).hilbertSchmidtNorm ≤ 2 * η := by
    have h1 := abs_hilbertSchmidtNorm_sub_le (hT₁HS.sub hS₁HS) (hT.sub hS)
    have heq : (T₁ - S₁) - (T - S) = (S - S₁) + (-1 : 𝕜) • (T - T₁) := by
      ext x; simp; abel
    have htri : ((T₁ - S₁) - (T - S)).hilbertSchmidtNorm ≤ 2 * η := by
      rw [heq]
      have hadd := ContinuousLinearMap.hilbertSchmidtNorm_add_le (S - S₁) ((-1 : 𝕜) • (T - T₁)) b
        ((hS.sub hS₁HS).hilbertSchmidtEnergy_ne_top b)
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul] at hadd
      simp only [norm_neg, norm_one, one_mul] at hadd
      linarith
    exact (le_abs_self _).trans (h1.trans htri)
  have hhs_sq :
      (T₁ - S₁).hilbertSchmidtNorm ^ 2 - (T - S).hilbertSchmidtNorm ^ 2 ≤ 8 * M * η := by
    have hM2 : (T - S).hilbertSchmidtNorm + 1 ≤ M := le_max_right _ _
    have hnn1 : 0 ≤ (T₁ - S₁).hilbertSchmidtNorm := (T₁ - S₁).hilbertSchmidtNorm_nonneg
    have hnn2 : 0 ≤ (T - S).hilbertSchmidtNorm := (T - S).hilbertSchmidtNorm_nonneg
    have hsum_le : (T₁ - S₁).hilbertSchmidtNorm + (T - S).hilbertSchmidtNorm ≤ 4 * M := by
      linarith
    nlinarith
  have hη_bound : (K : ℝ) * (8 * M * η) + 8 * M * η ≤ δ := by
    have hfact : (K : ℝ) * (8 * M * η) + 8 * M * η = η * (8 * ((K : ℝ) + 1) * M) := by ring
    rw [hfact]
    exact (mul_le_mul_of_nonneg_right hη_le hdenom_pos.le).trans_eq
      (div_mul_cancel₀ δ hdenom_pos.ne')
  linarith

/-- The squared differences of ordered singular values of two Hilbert–Schmidt operators are
summable. -/
theorem summable_singularValue_sub_sq {T S : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt) (hS : S.IsHilbertSchmidt) :
    Summable fun k : ℕ ↦ ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun K ↦ sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub hT hS K)

/-- **Hilbert–Schmidt Hoffman–Wielandt (Mirsky) inequality (full series).** For any two
Hilbert–Schmidt operators `T, S : E →L[𝕜] F`,
`∑' k, (T.singularValue k - S.singularValue k) ^ 2 ≤ (T - S).hilbertSchmidtNorm ^ 2`. -/
theorem tsum_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub {T S : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt) (hS : S.IsHilbertSchmidt) :
    ∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 ≤
      (T - S).hilbertSchmidtNorm ^ 2 :=
  (summable_singularValue_sub_sq hT hS).tsum_le_of_sum_range_le
    (fun K ↦ sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub hT hS K)

/-- Convenience variant of the Hoffman–Wielandt partial-sum inequality assuming `T` and `T - S`
are Hilbert–Schmidt (from which `S = T - (T - S)` is automatically Hilbert–Schmidt). -/
theorem sum_range_singularValue_sub_sq_le_of_sub_isHilbertSchmidt {T S : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt) (hTS : (T - S).IsHilbertSchmidt) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 ≤
      (T - S).hilbertSchmidtNorm ^ 2 := by
  have hS : S.IsHilbertSchmidt := by
    have hEq : S = T - (T - S) := by abel
    rw [hEq]
    exact hT.sub hTS
  exact sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub hT hS K

/-- **Cauchy–Schwarz `ℓ¹` truncation bound from Hoffman–Wielandt.** For any Hilbert–Schmidt
operators `T, S : E →L[𝕜] F` and `K : ℕ`,
`∑ k ∈ Finset.range K, |T.singularValue k - S.singularValue k| ≤ √K * (T - S).hilbertSchmidtNorm`.
-/
theorem sum_range_abs_singularValue_sub_le_sqrt_mul_hilbertSchmidtNorm
    {T S : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) (hS : S.IsHilbertSchmidt) (K : ℕ) :
    ∑ k ∈ Finset.range K, |(T.singularValue k : ℝ) - (S.singularValue k : ℝ)| ≤
      Real.sqrt K * (T - S).hilbertSchmidtNorm := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |(T.singularValue k : ℝ) - (S.singularValue k : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hhw := sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub hT hS K
  have hsq :
      (∑ k ∈ Finset.range K, |(T.singularValue k : ℝ) - (S.singularValue k : ℝ)|) ^ 2 ≤
        (Real.sqrt K * (T - S).hilbertSchmidtNorm) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hhw (Nat.cast_nonneg K))
  have hLHS : 0 ≤ ∑ k ∈ Finset.range K, |(T.singularValue k : ℝ) - (S.singularValue k : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hRHS : 0 ≤ Real.sqrt K * (T - S).hilbertSchmidtNorm :=
    mul_nonneg (Real.sqrt_nonneg _) (T - S).hilbertSchmidtNorm_nonneg
  nlinarith

/-- **Hoffman–Wielandt inequality for antitone nonnegative rank-one expansions.** If `T` and `S`
have orthonormal rank-one expansions with antitone nonnegative square-summable eigenvalues `evT`
and `evS`, then `∑' k, (evT k - evS k) ^ 2 ≤ (T - S).hilbertSchmidtNorm ^ 2`. -/
theorem tsum_eigenvalue_sub_sq_le_of_hasSum_rankOne
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T S : H →L[𝕜] H} {u v : ℕ → H} {evT evS : ℕ → ℝ}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hantiT : Antitone evT) (hantiS : Antitone evS)
    (hnnT : ∀ k, 0 ≤ evT k) (hnnS : ∀ k, 0 ≤ evS k)
    (hsumT : HasSum (fun k : ℕ ↦ (evT k : 𝕜) • rankOne 𝕜 (u k) (u k)) T)
    (hsumS : HasSum (fun k : ℕ ↦ (evS k : 𝕜) • rankOne 𝕜 (v k) (v k)) S)
    (hsqT : Summable fun k ↦ (evT k) ^ 2) (hsqS : Summable fun k ↦ (evS k) ^ 2) :
    ∑' k : ℕ, (evT k - evS k) ^ 2 ≤ (T - S).hilbertSchmidtNorm ^ 2 := by
  have hT : T.IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne hu hsumT).mpr hsqT
  have hS : S.IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne hv hsumS).mpr hsqS
  have heqT (k : ℕ) : (T.singularValue k : ℝ) = evT k :=
    singularValue_eq_of_antitone_hasSum_rankOne hu hantiT hnnT hsumT k
  have heqS (k : ℕ) : (S.singularValue k : ℝ) = evS k :=
    singularValue_eq_of_antitone_hasSum_rankOne hv hantiS hnnS hsumS k
  simpa only [heqT, heqS] using tsum_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub hT hS

/-- **`ℓ¹` truncation bound for antitone nonnegative rank-one expansions.** -/
theorem sum_range_abs_eigenvalue_sub_le_of_hasSum_rankOne
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T S : H →L[𝕜] H} {u v : ℕ → H} {evT evS : ℕ → ℝ}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hantiT : Antitone evT) (hantiS : Antitone evS)
    (hnnT : ∀ k, 0 ≤ evT k) (hnnS : ∀ k, 0 ≤ evS k)
    (hsumT : HasSum (fun k : ℕ ↦ (evT k : 𝕜) • rankOne 𝕜 (u k) (u k)) T)
    (hsumS : HasSum (fun k : ℕ ↦ (evS k : 𝕜) • rankOne 𝕜 (v k) (v k)) S)
    (hsqT : Summable fun k ↦ (evT k) ^ 2) (hsqS : Summable fun k ↦ (evS k) ^ 2) (K : ℕ) :
    ∑ k ∈ Finset.range K, |evT k - evS k| ≤ Real.sqrt K * (T - S).hilbertSchmidtNorm := by
  have hT : T.IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne hu hsumT).mpr hsqT
  have hS : S.IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable_sq_of_hasSum_rankOne hv hsumS).mpr hsqS
  have heqT (k : ℕ) : (T.singularValue k : ℝ) = evT k :=
    singularValue_eq_of_antitone_hasSum_rankOne hu hantiT hnnT hsumT k
  have heqS (k : ℕ) : (S.singularValue k : ℝ) = evS k :=
    singularValue_eq_of_antitone_hasSum_rankOne hv hantiS hnnS hsumS k
  simpa only [heqT, heqS] using
    sum_range_abs_singularValue_sub_le_sqrt_mul_hilbertSchmidtNorm hT hS K

end HoffmanWielandt

end ContinuousLinearMap

/-! ### 3. Integral-Kernel Spectral Perturbation and Trace Identities -/

namespace MeasureTheory

universe u v w

section IntegralKernels

variable {𝕜 : Type u} [RCLike 𝕜]
  {α : Type v} [MeasurableSpace α] {μ : Measure α}
  {β : Type w} [MeasurableSpace β] {ν : Measure β} [SFinite ν]

/-- **Hoffman–Wielandt inequality for `L²` integral operators (partial sums).** -/
theorem sum_range_singularValue_sub_sq_hilbertSchmidtIntegralCLM_le
    (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (((hilbertSchmidtIntegralCLM K₁).singularValue k : ℝ) -
          ((hilbertSchmidtIntegralCLM K₂).singularValue k : ℝ)) ^ 2 ≤
      ‖K₁ - K₂‖ ^ 2 := by
  have hhw := ContinuousLinearMap.sum_range_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁)
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂) N
  rw [← map_sub] at hhw
  have hnorm := hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le (K₁ - K₂)
  exact hhw.trans (pow_le_pow_left₀ (hilbertSchmidtIntegralCLM (K₁ - K₂)).hilbertSchmidtNorm_nonneg
    hnorm 2)

/-- **Hoffman–Wielandt inequality for `L²` integral operators (full series).** -/
theorem tsum_singularValue_sub_sq_hilbertSchmidtIntegralCLM_le
    (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    ∑' k : ℕ,
        (((hilbertSchmidtIntegralCLM K₁).singularValue k : ℝ) -
          ((hilbertSchmidtIntegralCLM K₂).singularValue k : ℝ)) ^ 2 ≤
      ‖K₁ - K₂‖ ^ 2 := by
  have hhw := ContinuousLinearMap.tsum_singularValue_sub_sq_le_sq_hilbertSchmidtNorm_sub
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁)
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂)
  rw [← map_sub] at hhw
  have hnorm := hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le (K₁ - K₂)
  exact hhw.trans (pow_le_pow_left₀ (hilbertSchmidtIntegralCLM (K₁ - K₂)).hilbertSchmidtNorm_nonneg
    hnorm 2)

/-- **`ℓ¹` truncation perturbation bound for `L²` integral operators.** -/
theorem sum_range_abs_singularValue_sub_hilbertSchmidtIntegralCLM_le
    (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        |((hilbertSchmidtIntegralCLM K₁).singularValue k : ℝ) -
          ((hilbertSchmidtIntegralCLM K₂).singularValue k : ℝ)| ≤
      Real.sqrt N * ‖K₁ - K₂‖ := by
  have h1 := ContinuousLinearMap.sum_range_abs_singularValue_sub_le_sqrt_mul_hilbertSchmidtNorm
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁)
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂) N
  rw [← map_sub] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le (K₁ - K₂)) (Real.sqrt_nonneg N))

end IntegralKernels

section ContinuousKernelIcc

/-- Squared `L²(μ × μ)` norm of a continuous real kernel on a compact space equals the iterated
integral `∫ x, ∫ y, K(x, y)² dμ dμ`. -/
theorem sq_norm_toLp_continuousMap_eq_integral_sq
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace (X × X)] (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ)) :
    ‖K.toLp 2 (μ.prod μ) ℝ‖ ^ 2 = ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) ∂μ := by
  have hinner : ‖K.toLp 2 (μ.prod μ) ℝ‖ ^ 2 = ⟪K.toLp 2 (μ.prod μ) ℝ, K.toLp 2 (μ.prod μ) ℝ⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm
  rw [hinner, L2.inner_def]
  have hae : (fun p : X × X ↦ inner ℝ ((K.toLp 2 (μ.prod μ) ℝ) p) ((K.toLp 2 (μ.prod μ) ℝ) p)) =ᵐ[
      μ.prod μ] fun p ↦ K p ^ 2 := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := μ.prod μ) (p := 2) (𝕜 := ℝ) K] with p hp
    rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun p : X × X ↦ K p ^ 2) (μ.prod μ) :=
    (K.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_prod _ hint

/-- Squared `L²` norm of a continuous real kernel on `[a, b] × [a, b]` expressed as an iterated
interval integral. -/
theorem sq_norm_toLp_continuousMap_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {K' : ℝ → ℝ → ℝ}
    (hK' : ∀ x y : Set.Icc a b, K (x, y) = K' x y) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ‖K.toLp 2 (μ.prod μ) ℝ‖ ^ 2 = ∫ u in a..b, ∫ v in a..b, (K' u v) ^ 2 := by
  intro μ
  rw [sq_norm_toLp_continuousMap_eq_integral_sq μ K]
  rw [integral_comap_subtype_Icc_eq_intervalIntegral hab (g' := fun u ↦ ∫ v in a..b, (K' u v) ^ 2)]
  intro x
  exact integral_comap_subtype_Icc_eq_intervalIntegral hab (g' := fun v ↦ (K' x v) ^ 2)
    fun y ↦ by rw [hK' x y]

/-- **Mercer trace identity for singular values on `[a, b]`.** For a continuous positive
semidefinite kernel `K` on `[a, b] × [a, b]` (`a < b`), the singular values (decreasing
eigenvalues) of its integral operator `T_K` are summable and sum to `∫ u in a..b, K(u, u)`. -/
theorem tsum_singularValue_hilbertSchmidtIntegralCLM_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {d : ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hd : ∀ x : Set.Icc a b, K (x, x) = d x) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    let T := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
    Summable (fun k : ℕ ↦ (T.singularValue k : ℝ)) ∧
      (∑' k : ℕ, (T.singularValue k : ℝ)) = ∫ u in a..b, d u := by
  intro μ T
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_comap_subtype_Icc hab
  have hnuc_lt : T.nuclearENorm < ⊤ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef hK_psd
  have hsum_nn : Summable T.singularValue :=
    (ContinuousLinearMap.nuclearENorm_ne_top_iff_summable T).mp hnuc_lt.ne
  have hsum_real : Summable (fun k : ℕ ↦ (T.singularValue k : ℝ)) :=
    NNReal.summable_coe.mpr hsum_nn
  refine ⟨hsum_real, ?_⟩
  have htsum_eq : (∑' k : ℕ, (T.singularValue k : ℝ)) = T.nuclearENorm.toReal := by
    rw [ContinuousLinearMap.nuclearENorm_def]
    have hcoe : (∑' k : ℕ, (T.singularValue k : ℝ≥0∞)) =
        ENNReal.ofReal (∑' k : ℕ, (T.singularValue k : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ NNReal.coe_nonneg _) hsum_real]
      exact tsum_congr fun k ↦ (ENNReal.ofReal_coe_nnreal).symm
    rw [hcoe, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)]
  rw [htsum_eq, nuclearENorm_toReal_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd]
  exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le hd

/-- **Hilbert–Schmidt `ℓ²` spectral identity on `[a, b]`.** For any continuous kernel `K` on
`[a, b] × [a, b]` (`a ≤ b`), the squared singular values of its integral operator `T_K` sum to
`∫ u in a..b, ∫ v in a..b, K(u, v)²`. -/
theorem tsum_sq_singularValue_hilbertSchmidtIntegralCLM_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) {K' : ℝ → ℝ → ℝ}
    (hK' : ∀ x y : Set.Icc a b, K (x, y) = K' x y) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    let T := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
    Summable (fun k : ℕ ↦ (T.singularValue k : ℝ) ^ 2) ∧
      (∑' k : ℕ, (T.singularValue k : ℝ) ^ 2) = ∫ u in a..b, ∫ v in a..b, (K' u v) ^ 2 := by
  intro μ T
  let b₀ := (exists_hilbertBasis ℝ (Lp ℝ 2 μ)).choose_spec.choose
  have hfin : T.hilbertSchmidtEnergy b₀ ≠ ∞ :=
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b₀ _
  have hsum : Summable (fun k : ℕ ↦ (T.singularValue k : ℝ) ^ 2) :=
    (T.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b₀).mp hfin
  refine ⟨hsum, ?_⟩
  rw [← T.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq,
    PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM]
  exact sq_norm_toLp_continuousMap_Icc_eq_intervalIntegral hab K hK'

/-- **`ℓ¹` truncation spectral perturbation bound for continuous kernels on `[a, b]`.** -/
theorem sum_range_abs_singularValue_sub_continuousMap_Icc_le {a b : ℝ} (hab : a ≤ b)
    (K₁ K₂ : C(Set.Icc a b × Set.Icc a b, ℝ)) {K₁' K₂' : ℝ → ℝ → ℝ}
    (hK₁' : ∀ x y : Set.Icc a b, K₁ (x, y) = K₁' x y)
    (hK₂' : ∀ x y : Set.Icc a b, K₂ (x, y) = K₂' x y) (N : ℕ) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    let T₁ := hilbertSchmidtIntegralCLM (K₁.toLp 2 (μ.prod μ) ℝ)
    let T₂ := hilbertSchmidtIntegralCLM (K₂.toLp 2 (μ.prod μ) ℝ)
    ∑ k ∈ Finset.range N, |(T₁.singularValue k : ℝ) - (T₂.singularValue k : ℝ)| ≤
      Real.sqrt N * Real.sqrt (∫ u in a..b, ∫ v in a..b, (K₁' u v - K₂' u v) ^ 2) := by
  intro μ T₁ T₂
  have h1 := sum_range_abs_singularValue_sub_hilbertSchmidtIntegralCLM_le
    (K₁.toLp 2 (μ.prod μ) ℝ) (K₂.toLp 2 (μ.prod μ) ℝ) N
  have hsub : K₁.toLp 2 (μ.prod μ) ℝ - K₂.toLp 2 (μ.prod μ) ℝ =
      (K₁ - K₂).toLp 2 (μ.prod μ) ℝ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (K₁.toLp 2 (μ.prod μ) ℝ) (K₂.toLp 2 (μ.prod μ) ℝ),
      ContinuousMap.coeFn_toLp (μ := μ.prod μ) (p := 2) (𝕜 := ℝ) K₁,
      ContinuousMap.coeFn_toLp (μ := μ.prod μ) (p := 2) (𝕜 := ℝ) K₂,
      ContinuousMap.coeFn_toLp (μ := μ.prod μ) (p := 2) (𝕜 := ℝ) (K₁ - K₂)] with p hp h1p h2p h12
    rw [hp, Pi.sub_apply, h1p, h2p, h12, ContinuousMap.sub_apply]
  rw [hsub] at h1
  have hnorm : ‖(K₁ - K₂).toLp 2 (μ.prod μ) ℝ‖ =
      Real.sqrt (∫ u in a..b, ∫ v in a..b, (K₁' u v - K₂' u v) ^ 2) := by
    have hsq := sq_norm_toLp_continuousMap_Icc_eq_intervalIntegral hab (K₁ - K₂)
      (K' := fun u v ↦ K₁' u v - K₂' u v) fun x y ↦ by simp [hK₁' x y, hK₂' x y]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hnorm] at h1

end ContinuousKernelIcc

end MeasureTheory

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace ContinuousLinearMap

section Witnesses

private lemma geomHalf_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

private lemma geomQuarter_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ (n + 1)) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right h 1)

/-- **Infinite-dimensional equality witness on `ℓ²(ℕ, ℝ)`.** The commuting geometric diagonal
operators `D₁ = diag(2⁻ⁿ)` and `D₂ = diag(2⁻⁽ⁿ⁺¹⁾)` are compact, positive, and Hilbert–Schmidt,
and attain exact equality in the Hilbert–Schmidt Hoffman–Wielandt inequality with common value
`1 / 3`. -/
theorem exists_hoffmanWielandt_equality_witness_lp_real :
    ∃ (T S : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      0 ≤ T ∧ 0 ≤ S ∧ T.IsHilbertSchmidt ∧ S.IsHilbertSchmidt ∧
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) = 1 / 3 ∧
      (T - S).hilbertSchmidtNorm ^ 2 = 1 / 3 ∧
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) =
        (T - S).hilbertSchmidtNorm ^ 2 := by
  let d₁ : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ geomHalf_antitone
  let d₂ : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ geomQuarter_antitone
  let T : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := (2 : ℝ≥0∞)) d₁
  let S : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := (2 : ℝ≥0∞)) d₂
  let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := default
  have hTpos : 0 ≤ T :=
    nonneg_iff_isPositive.mpr (lp.isPositive_diagonalCLM_ofAntitone geomHalf_antitone)
  have hSpos : 0 ≤ S :=
    nonneg_iff_isPositive.mpr (lp.isPositive_diagonalCLM_ofAntitone geomQuarter_antitone)
  have hTsing_nn (k : ℕ) : T.singularValue k = (2⁻¹ : ℝ≥0) ^ k :=
    lp.singularValue_diagonalCLM_ofAntitone (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) geomHalf_antitone k
  have hSsing_nn (k : ℕ) : S.singularValue k = (2⁻¹ : ℝ≥0) ^ (k + 1) :=
    lp.singularValue_diagonalCLM_ofAntitone (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) geomQuarter_antitone k
  have hTsing (k : ℕ) : (T.singularValue k : ℝ) = (2⁻¹ : ℝ) ^ k := by
    rw [hTsing_nn k]; push_cast; rfl
  have hSsing (k : ℕ) : (S.singularValue k : ℝ) = (2⁻¹ : ℝ) ^ (k + 1) := by
    rw [hSsing_nn k]; push_cast; rfl
  have hTsq : Summable fun k : ℕ ↦ (T.singularValue k : ℝ) ^ 2 := by
    simp_rw [hTsing, ← pow_mul, mul_comm _ 2, pow_mul]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hSsq : Summable fun k : ℕ ↦ (S.singularValue k : ℝ) ^ 2 := by
    have hcongr (k : ℕ) : (S.singularValue k : ℝ) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [hSsing k]
      have h1 : (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k := by rw [pow_succ]; ring
      rw [h1, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    simp_rw [hcongr]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hTHS : T.IsHilbertSchmidt :=
    (T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      ((T.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mpr hTsq)
  have hSHS : S.IsHilbertSchmidt :=
    (S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      ((S.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mpr hSsq)
  have hdiff_val (k : ℕ) :
      ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [hTsing k, hSsing k]
    have : (2⁻¹ : ℝ) ^ k - (2⁻¹ : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by
      rw [pow_succ]; ring
    rw [this, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have htsum_eq :
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) = 1 / 3 := by
    simp_rw [hdiff_val]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hS_half : S = (2⁻¹ : ℝ) • T := by
    ext x k
    simp only [S, T, d₁, d₂, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.diagonalCLM_apply, lp.ofAntitone_apply]
    push_cast
    rw [pow_succ]
    ring
  have hTS_eq : T - S = (2⁻¹ : ℝ) • T := by
    rw [hS_half]
    apply ContinuousLinearMap.ext
    intro x
    ext k
    simp only [sub_apply, smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hT_hs_sq : T.hilbertSchmidtNorm ^ 2 = 4 / 3 := by
    rw [T.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
    have hterm (k : ℕ) : (T.singularValue k : ℝ) ^ 2 = (1 / 4 : ℝ) ^ k := by
      rw [hTsing k, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    simp_rw [hterm]
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hTS_hs_sq : (T - S).hilbertSchmidtNorm ^ 2 = 1 / 3 := by
    rw [hTS_eq, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hT_hs_sq]
    norm_num
  exact ⟨T, S, hTpos, hSpos, hTHS, hSHS, htsum_eq, hTS_hs_sq, by rw [htsum_eq, hTS_hs_sq]⟩

/-- **Strict-inequality witness on `ℝ²`.** Two positive operators on `EuclideanSpace ℝ (Fin 2)`
with identical spectrum `{2, 1}` in rotated coordinate axes satisfy
`∑' k, (σ_k(T) - σ_k(S))² = 0 < 2 = ‖T - S‖_{HS}²`. -/
theorem exists_hoffmanWielandt_strict_witness_fin_two :
    ∃ (T S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      0 ≤ T ∧ 0 ≤ S ∧ T.IsHilbertSchmidt ∧ S.IsHilbertSchmidt ∧
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) = 0 ∧
      (T - S).hilbertSchmidtNorm ^ 2 = 2 ∧
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) <
        (T - S).hilbertSchmidtNorm ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • rankOne ℝ (e 0) (e 0) + (1 : ℝ) • rankOne ℝ (e 1) (e 1)
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 : ℝ) • rankOne ℝ (e 0) (e 0) + (2 : ℝ) • rankOne ℝ (e 1) (e 1)
  have hTHS : T.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional T
  have hSHS : S.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional S
  have hrank_pos (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rankOne ℝ v v := by
    rw [nonneg_iff_isPositive]
    refine ⟨?_, fun x ↦ ?_⟩
    · intro x y
      simp only [coe_coe, rankOne_apply, inner_smul_left, inner_smul_right,
        real_inner_comm v x, conj_trivial]
      ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [rankOne_apply, inner_smul_left, RCLike.re_to_real, conj_trivial]
      exact mul_self_nonneg _
  have hTpos : 0 ≤ T :=
    add_nonneg (smul_nonneg (by norm_num) (hrank_pos (e 0)))
      (smul_nonneg (by norm_num) (hrank_pos (e 1)))
  have hSpos : 0 ≤ S :=
    add_nonneg (smul_nonneg (by norm_num) (hrank_pos (e 0)))
      (smul_nonneg (by norm_num) (hrank_pos (e 1)))
  have hTe0 : T (e 0) = (2 : ℝ) • e 0 := by
    simp [T, rankOne_apply, e.orthonormal.1 0, e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hTe1 : T (e 1) = (1 : ℝ) • e 1 := by
    simp [T, rankOne_apply, e.orthonormal.1 1, e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  have hSe0 : S (e 0) = (1 : ℝ) • e 0 := by
    simp [S, rankOne_apply, e.orthonormal.1 0, e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hSe1 : S (e 1) = (2 : ℝ) • e 1 := by
    simp [S, rankOne_apply, e.orthonormal.1 1, e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
  let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.equiv e (Equiv.swap (0 : Fin 2) 1)
  have hU_apply0 : U (e 0) = e 1 := by
    simp [U]
  have hU_apply1 : U (e 1) = e 0 := by
    simp [U]
  let UL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    U.toLinearIsometry.toContinuousLinearMap
  let UsL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hconj : S = UL.comp (T.comp UsL) := by
    apply ContinuousLinearMap.coe_injective
    apply e.toBasis.ext
    intro i
    fin_cases i
    · have hsymm0 : U.symm (e 0) = e 1 := U.symm_apply_eq.mpr hU_apply1.symm
      change S (e 0) = U (T (U.symm (e 0)))
      rw [hSe0, hsymm0, hTe1, map_smul, hU_apply1]
    · have hsymm1 : U.symm (e 1) = e 0 := U.symm_apply_eq.mpr hU_apply0.symm
      change S (e 1) = U (T (U.symm (e 1)))
      rw [hSe1, hsymm1, hTe0, map_smul, hU_apply0]
  have hsing_eq (k : ℕ) : T.singularValue k = S.singularValue k := by
    have hU_le : ‖UL‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      exact U.toLinearIsometry.norm_toContinuousLinearMap_le
    have hUs_le : ‖UsL‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      exact U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    refine le_antisymm ?_ ?_
    · have hTfac : T = UsL.comp (S.comp UL) := by
        rw [hconj]
        ext x
        simp [UL, UsL]
      rw [hTfac]
      calc (UsL.comp (S.comp UL)).singularValue k
          ≤ ‖UsL‖₊ * S.singularValue k * ‖UL‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le UsL S UL k
        _ ≤ 1 * S.singularValue k * 1 := by gcongr
        _ = S.singularValue k := by simp
    · rw [hconj]
      calc (UL.comp (T.comp UsL)).singularValue k
          ≤ ‖UL‖₊ * T.singularValue k * ‖UsL‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le UL T UsL k
        _ ≤ 1 * T.singularValue k * 1 := by gcongr
        _ = T.singularValue k := by simp
  have htsum_zero :
      (∑' k : ℕ, ((T.singularValue k : ℝ) - (S.singularValue k : ℝ)) ^ 2) = 0 := by
    simp [hsing_eq]
  have hTS_sq : (T - S).hilbertSchmidtNorm ^ 2 = 2 := by
    rw [← (hTHS.sub hSHS).tsum_norm_sq_apply e.toHilbertBasis, tsum_fintype, Fin.sum_univ_two]
    have h0 : ‖(T - S) (e.toHilbertBasis 0)‖ ^ 2 = 1 := by
      rw [e.coe_toHilbertBasis, sub_apply, hTe0, hSe0, ← sub_smul, norm_smul, e.orthonormal.1 0]
      norm_num
    have h1 : ‖(T - S) (e.toHilbertBasis 1)‖ ^ 2 = 1 := by
      rw [e.coe_toHilbertBasis, sub_apply, hTe1, hSe1, ← sub_smul, norm_smul, e.orthonormal.1 1]
      norm_num
    rw [h0, h1]
    norm_num
  exact ⟨T, S, hTpos, hSpos, hTHS, hSHS, htsum_zero, hTS_sq, by linarith⟩

end Witnesses

end ContinuousLinearMap

