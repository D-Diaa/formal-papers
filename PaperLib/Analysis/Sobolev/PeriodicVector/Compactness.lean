module

public import PaperLib.Analysis.Sobolev.PeriodicVector.Projection
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Topology.Sequences

/-!
# Fractional Periodic Vector Sobolev Spaces: Rellich--Kondrachov and Kolmogorov Equi-decay

This module establishes the fractional Rellich--Kondrachov compactness theorem, sequential
weak--strong extraction, and the Kolmogorov--Riesz--Fourier compact-closure characterization via
uniform high-frequency tail decay on `UnitAddTorus.PeriodicVectorSobolev d s E`
($H^s(\mathbb{T}^d; E)$) and `UnitAddTorus.TorusVectorL2 d E` ($L^2(\mathbb{T}^d; E)$).

Specifically, we prove:
1. Finite-rank compactness of the symmetric box Fourier projections `boxFourierProj K`,
   `torusBoxFourierProjL2 K`, and cross-regularity truncations
   `(toLower h).comp (boxFourierProj K)`.
2. Norm convergence `(toLower hlt.le).comp (boxFourierProj K) → toLower hlt.le` in operator norm at
   quantitative rate $(1 + K^2)^{-(s_2 - s_1)/2}$ whenever $s_1 < s_2$, yielding the fractional
   Rellich--Kondrachov compactness theorem `isCompactOperator_toLower` ($0 \le s_1 < s_2$) and
   `isCompactOperator_toL2` ($0 < s$), together with precompactness (`IsCompact (closure (toLower
   hlt.le '' B))`) of images of bounded sets.
3. Sequential weak--strong extraction (`exists_subseq_weak_and_strong_toLower`): every bounded
   sequence in $H^{s_2}(\mathbb{T}^d; E)$ ($0 \le s_1 < s_2$) admits a strictly increasing
   subsequence converging weakly in $H^{s_2}(\mathbb{T}^d; E)$ and strongly in
   $H^{s_1}(\mathbb{T}^d; E)$, with weak lower semicontinuity of the $H^{s_2}$ norm.
4. Bidirectional **Fourier Kolmogorov--Riesz compactness criterion**
   (`isCompact_closure_iff_bounded_and_unif_tail` on $H^s(\mathbb{T}^d; E)$ for $0 \le s$, and
   `isCompact_closure_torusVectorL2_iff_bounded_and_unif_tail` on $L^2(\mathbb{T}^d; E)$): a subset
   $A$ has compact closure if and only if $A$ is norm-bounded and has uniform high-frequency Fourier
   tail decay $\sup_{u \in A} \|\mathcal{P}_K u - u\| \to 0$ as $K \to \infty$.
5. Sharp failure of compactness at equal regularity (`not_isCompactOperator_id` on
   $H^s(\mathbb{T}^d; E)$ and `not_isCompactOperator_id_torusVectorL2` on $L^2(\mathbb{T}^d; E)$)
   when $0 < d$ and `Nontrivial E`, witnessing that strict regularity gap $s_1 < s_2$ is essential.

## Main declarations

* `UnitAddTorus.isCompactOperator_torusBoxFourierProjL2`,
  `UnitAddTorus.PeriodicVectorSobolev.isCompactOperator_boxFourierProj`: finite-rank compactness of
  symmetric box Fourier projections.
* `UnitAddTorus.PeriodicVectorSobolev.opNorm_toLower_sub_comp_boxFourierProj_le`,
  `UnitAddTorus.PeriodicVectorSobolev.tendsto_comp_boxFourierProj_toLower`: quantitative
  $(1 + K^2)^{-(s_2 - s_1)/2}$ operator-norm approximation of `toLower`.
* `UnitAddTorus.PeriodicVectorSobolev.isCompactOperator_toLower`,
  `UnitAddTorus.PeriodicVectorSobolev.isCompactOperator_toL2`,
  `UnitAddTorus.PeriodicVectorSobolev.isCompact_closure_image_toLower_of_isBounded`,
  `UnitAddTorus.PeriodicVectorSobolev.isCompact_closure_image_toL2_of_isBounded`: fractional
  Rellich--Kondrachov compactness theorems.
* `UnitAddTorus.PeriodicVectorSobolev.exists_subseq_weak_and_strong_toLower`: sequential
  weak-$H^{s_2}$ / strong-$H^{s_1}$ extraction for bounded sequences.
* `UnitAddTorus.PeriodicVectorSobolev.totallyBounded_iff_bounded_and_unif_tail`,
  `UnitAddTorus.PeriodicVectorSobolev.isCompact_closure_iff_bounded_and_unif_tail`,
  `UnitAddTorus.isCompact_closure_torusVectorL2_iff_bounded_and_unif_tail`: Fourier
  Kolmogorov--Riesz compact-closure criteria via uniform tail decay.
* `UnitAddTorus.PeriodicVectorSobolev.not_isCompactOperator_id`,
  `UnitAddTorus.not_isCompactOperator_id_torusVectorL2`: non-compactness at equal regularity when
  `0 < d` and `Nontrivial E`, under standard Lean axioms.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Finite-Rank Compactness of Box Fourier Projections -/

section FiniteRankBoxProj

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For every cutoff `K : ℕ`, `torusBoxFourierProjL2 K` factors through the finite-dimensional
coefficient space `torusModeBox d K → E × E` and is therefore a compact operator on
`TorusVectorL2 d E`. -/
theorem isCompactOperator_torusBoxFourierProjL2 (K : ℕ) :
    IsCompactOperator (torusBoxFourierProjL2 (d := d) (E := E) K) := by
  let M := torusModeBox d K
  let eval : TorusVectorL2 d E →L[ℝ] (M → E × E) :=
    ContinuousLinearMap.pi fun k : M ↦
      (torusCosCoeffL2CLM (d := d) (E := E) k.1).prod (torusSinCoeffL2CLM k.1)
  let synthLin : (M → E × E) →ₗ[ℝ] TorusVectorL2 d E :=
    { toFun := fun v ↦ ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ
        (torusVectorTrigPoly M
          (fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).1 else 0)
          (fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).2 else 0))
      map_add' := fun v w ↦ by
        let cv : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).1 else 0
        let sv : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).2 else 0
        let cw : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (w ⟨k, hk⟩).1 else 0
        let sw : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (w ⟨k, hk⟩).2 else 0
        have hpoly :
            torusVectorTrigPoly M
                (fun k ↦ if hk : k ∈ M then ((v + w) ⟨k, hk⟩).1 else 0)
                (fun k ↦ if hk : k ∈ M then ((v + w) ⟨k, hk⟩).2 else 0) =
              torusVectorTrigPoly M cv sv + torusVectorTrigPoly M cw sw := by
          ext x
          simp only [ContinuousMap.add_apply, torusVectorTrigPoly_apply,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [cv, sv, cw, sw, hk, ↓reduceDIte, Pi.add_apply, Prod.fst_add, Prod.snd_add,
            smul_add]
          abel
        rw [hpoly, map_add]
      map_smul' := fun c v ↦ by
        let cv : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).1 else 0
        let sv : (Fin d → ℤ) → E := fun k ↦ if hk : k ∈ M then (v ⟨k, hk⟩).2 else 0
        have hpoly :
            torusVectorTrigPoly M
                (fun k ↦ if hk : k ∈ M then ((c • v) ⟨k, hk⟩).1 else 0)
                (fun k ↦ if hk : k ∈ M then ((c • v) ⟨k, hk⟩).2 else 0) =
              c • torusVectorTrigPoly M cv sv := by
          ext x
          simp only [ContinuousMap.smul_apply, torusVectorTrigPoly_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [cv, sv, hk, ↓reduceDIte, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
            smul_sub, smul_comm c]
        rw [RingHom.id_apply, hpoly, map_smul] }
  let synth : (M → E × E) →L[ℝ] TorusVectorL2 d E := synthLin.toContinuousLinearMap
  have hcomp :
      (torusBoxFourierProjL2 (d := d) (E := E) K : TorusVectorL2 d E → TorusVectorL2 d E) =
        synth ∘ eval := by
    funext u
    have hpoly :
        torusVectorTrigPoly M
            (fun k ↦ if hk : k ∈ M then ((eval u) ⟨k, hk⟩).1 else 0)
            (fun k ↦ if hk : k ∈ M then ((eval u) ⟨k, hk⟩).2 else 0) =
          torusBoxFourierProjCont K u := by
      ext x
      simp only [torusVectorTrigPoly_apply, torusBoxFourierProjCont_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [M, eval, hk]
    apply Lp.ext_iff.2
    change (torusBoxFourierProjL2 K u : UnitAddTorus (Fin d) → E) =ᵐ[volume]
      (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ
        (torusVectorTrigPoly M
          (fun k ↦ if hk : k ∈ M then ((eval u) ⟨k, hk⟩).1 else 0)
          (fun k ↦ if hk : k ∈ M then ((eval u) ⟨k, hk⟩).2 else 0)) :
        UnitAddTorus (Fin d) → E)
    rw [hpoly]
    exact (coeFn_torusBoxFourierProjL2 K u).trans
      (ContinuousMap.coeFn_toLp volume (torusBoxFourierProjCont K u)).symm
  rw [hcomp]
  exact ((isCompactOperator_id (E := M → E × E)).clm_comp synth).comp_clm eval

end FiniteRankBoxProj

namespace PeriodicVectorSobolev

/-! ### 2. Rellich--Kondrachov Compactness and Sequential Weak--Strong Extraction -/

section RellichKondrachov

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem tendsto_finset_sum_real {ι : Type*} {l : Filter ℕ} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For `0 ≤ s` and any cutoff `K : ℕ`, `boxFourierProj K` is a compact operator on
`PeriodicVectorSobolev d s E`. -/
theorem isCompactOperator_boxFourierProj {s : ℝ} (hs : 0 ≤ s) (K : ℕ) :
    IsCompactOperator (boxFourierProj (d := d) (s := s) (E := E) K) := by
  have hcomp :
      (boxFourierProj (d := d) (s := s) (E := E) K :
        PeriodicVectorSobolev d s E → PeriodicVectorSobolev d s E) =
      (boxFourierLift (d := d) (E := E) hs K) ∘
        (torusBoxFourierProjL2 (d := d) (E := E) K) ∘
          (toL2 (d := d) (E := E) hs) := by
    funext u
    apply PeriodicVectorSobolev.ext
    simp only [Function.comp_apply, val_boxFourierProj, val_boxFourierLift, toL2_apply,
      torusBoxFourierProjL2_idem]
  rw [hcomp]
  exact ((isCompactOperator_torusBoxFourierProjL2 (d := d) (E := E) K).clm_comp
    (boxFourierLift hs K)).comp_clm (toL2 hs)

/-- Quantitative operator-norm error bound for finite-mode approximation of `toLower`: for
`s₁ ≤ s₂` and any `K : ℕ`,
`‖toLower h - (toLower h).comp (boxFourierProj K)‖ ≤ (1 + K^2)^{-(s₂ - s₁)/2}`. -/
theorem opNorm_toLower_sub_comp_boxFourierProj_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ) :
    ‖toLower (d := d) (E := E) h -
        (toLower (d := d) (E := E) h).comp (boxFourierProj (d := d) (s := s₂) (E := E) K)‖ ≤
      (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁) / 2) := by
  let D : PeriodicVectorSobolev d s₂ E →L[ℝ] PeriodicVectorSobolev d s₁ E :=
    toLower (d := d) (E := E) h -
      (toLower (d := d) (E := E) h).comp (boxFourierProj (d := d) (s := s₂) (E := E) K)
  refine ContinuousLinearMap.opNorm_le_bound D
    (Real.rpow_pos_of_pos (by positivity) _).le fun u ↦ ?_
  have heq : D u = toLower h u - boxFourierProj K (toLower h u) := by
    change toLower h u - toLower h (boxFourierProj K u) = _
    rw [toLower_boxFourierProj]
  rw [heq]
  have htail := norm_sub_boxFourierProj_le_of_le h K u
  have hrem_le : ‖u - boxFourierProj K u‖ ≤ ‖u‖ := by
    have hpyth := norm_sq_eq_boxFourierProj_add_sub K u
    nlinarith [sq_nonneg ‖boxFourierProj K u‖, norm_nonneg (u - boxFourierProj K u), norm_nonneg u]
  exact htail.trans
    (mul_le_mul_of_nonneg_left hrem_le (Real.rpow_pos_of_pos (by positivity) _).le)

/-- When `s₁ < s₂`, `(toLower hlt.le).comp (boxFourierProj K)` converges to `toLower hlt.le` in
operator norm as `K → ∞`. -/
theorem tendsto_comp_boxFourierProj_toLower {s₁ s₂ : ℝ} (hlt : s₁ < s₂) :
    Tendsto
      (fun K : ℕ ↦ (toLower (d := d) (E := E) hlt.le).comp
        (boxFourierProj (d := d) (s := s₂) (E := E) K))
      atTop (𝓝 (toLower (d := d) (E := E) hlt.le)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < (s₂ - s₁) / 2 := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (ε ^ (-(1 / (s₂ - s₁))))
  refine ⟨max 1 K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hbd := opNorm_toLower_sub_comp_boxFourierProj_le (d := d) (E := E) hlt.le K
  have hK_gt : ε ^ (-(1 / (s₂ - s₁))) < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (by exact_mod_cast (le_max_right 1 K₀).trans hK)
  have hK_pos : 0 < (K : ℝ) := by
    have : 1 ≤ K := (le_max_left 1 K₀).trans hK
    exact_mod_cast (Nat.succ_le_iff.1 this)
  have hsq_gt : ε ^ (-(2 / (s₂ - s₁))) < 1 + (K : ℝ) ^ 2 := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hε _).le hK_gt two_pos
    rw [← Real.rpow_mul hε.le,
      show -(1 / (s₂ - s₁)) * (2 : ℝ) = -(2 / (s₂ - s₁)) by ring,
      Real.rpow_two] at hpow
    linarith
  have hrpow_lt : (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁) / 2) < ε := by
    have h1 : ((ε ^ (-(2 / (s₂ - s₁)))) ^ ((s₂ - s₁) / 2)) <
        (1 + (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2) :=
      Real.rpow_lt_rpow (Real.rpow_pos_of_pos hε _).le hsq_gt hδ
    have hexp : (ε ^ (-(2 / (s₂ - s₁)))) ^ ((s₂ - s₁) / 2) = ε⁻¹ := by
      rw [← Real.rpow_mul hε.le,
        show -(2 / (s₂ - s₁)) * ((s₂ - s₁) / 2) = (-1 : ℝ) by field_simp [sub_ne_zero.2 hlt.ne'],
        Real.rpow_neg_one]
    rw [hexp] at h1
    have h2 := inv_strictAnti₀ (inv_pos.2 hε) h1
    rw [inv_inv, ← Real.rpow_neg (by positivity : 0 ≤ 1 + (K : ℝ) ^ 2),
      show -((s₂ - s₁) / 2) = -(s₂ - s₁) / 2 by ring] at h2
    exact h2
  exact lt_of_le_of_lt hbd hrpow_lt

/-- **Fractional Rellich--Kondrachov compactness theorem**: for `0 ≤ s₁ < s₂`, the canonical
inclusion `toLower hlt.le : PeriodicVectorSobolev d s₂ E →L[ℝ] PeriodicVectorSobolev d s₁ E` is a
compact linear operator. -/
theorem isCompactOperator_toLower {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    IsCompactOperator (toLower (d := d) (E := E) hlt.le) := by
  have _ : Fact (0 ≤ s₁) := ⟨hs₁⟩
  have hs₂ : 0 ≤ s₂ := hs₁.trans hlt.le
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun K : ℕ ↦ (toLower (d := d) (E := E) hlt.le).comp
      (boxFourierProj (d := d) (s := s₂) (E := E) K))
    (tendsto_comp_boxFourierProj_toLower hlt)
    (Eventually.of_forall fun K ↦
      (isCompactOperator_boxFourierProj (d := d) (E := E) hs₂ K).clm_comp (toLower hlt.le))

/-- **Fractional Rellich--Kondrachov $L^2$ compactness theorem**: for `0 < s`, the canonical
inclusion `toL2 hs.le : PeriodicVectorSobolev d s E →L[ℝ] TorusVectorL2 d E` is a compact linear
operator. -/
theorem isCompactOperator_toL2 {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (toL2 (d := d) (E := E) hs.le) := by
  let equivCLM : PeriodicVectorSobolev d 0 E →L[ℝ] TorusVectorL2 d E :=
    equivL2Zero.toLinearIsometry.toContinuousLinearMap
  have hcomp : (toL2 (d := d) (E := E) hs.le :
      PeriodicVectorSobolev d s E → TorusVectorL2 d E) =
      equivCLM ∘ toLower hs.le := by
    funext u
    change (toL2 hs.le) u = equivL2Zero (toLower hs.le u)
    rw [toL2_apply, equivL2Zero_apply, val_toLower]
  rw [hcomp]
  exact (isCompactOperator_toLower le_rfl hs).clm_comp equivCLM

/-- Precompactness of the image under `toLower hlt.le` of any norm-bounded subset of
`PeriodicVectorSobolev d s₂ E` when `0 ≤ s₁ < s₂`. -/
theorem isCompact_closure_image_toLower_of_isBounded {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂)
    {B : Set (PeriodicVectorSobolev d s₂ E)} (hB : IsBounded B) :
    IsCompact (closure (toLower (d := d) (E := E) hlt.le '' B)) :=
  (isCompactOperator_toLower hs₁ hlt).isCompact_closure_image_of_bounded hB

/-- Precompactness of the image under `toL2 hs.le` of any norm-bounded subset of
`PeriodicVectorSobolev d s E` when `0 < s`. -/
theorem isCompact_closure_image_toL2_of_isBounded {s : ℝ} (hs : 0 < s)
    {B : Set (PeriodicVectorSobolev d s E)} (hB : IsBounded B) :
    IsCompact (closure (toL2 (d := d) (E := E) hs.le '' B)) :=
  (isCompactOperator_toL2 hs).isCompact_closure_image_of_bounded hB

/-- **Sequential weak--strong extraction on `PeriodicVectorSobolev`**: for `0 ≤ s₁ < s₂`, every
norm-bounded sequence `u : ℕ → PeriodicVectorSobolev d s₂ E` (`∀ n, ‖u n‖ ≤ M`) admits a strictly
increasing subsequence `φ : ℕ → ℕ` and a limit `uStar : PeriodicVectorSobolev d s₂ E` satisfying
`‖uStar‖ ≤ M`, weak convergence `⟪u (φ j), w⟫_ℝ → ⟪uStar, w⟫_ℝ` for all `w` in $H^{s_2}$, and
strong convergence `toLower hlt.le (u (φ j)) → toLower hlt.le uStar` in $H^{s_1}$. -/
theorem exists_subseq_weak_and_strong_toLower {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂)
    {u : ℕ → PeriodicVectorSobolev d s₂ E} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (uStar : PeriodicVectorSobolev d s₂ E) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖uStar‖ ≤ M ∧
        (∀ w : PeriodicVectorSobolev d s₂ E,
          Tendsto (fun j ↦ ⟪u (φ j), w⟫_ℝ) atTop (𝓝 ⟪uStar, w⟫_ℝ)) ∧
        Tendsto (fun j ↦ toLower hlt.le (u (φ j))) atTop (𝓝 (toLower hlt.le uStar)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  have hcomp : IsCompact (closure (toLower (d := d) (E := E) hlt.le '' closedBall 0 M)) :=
    (isCompactOperator_toLower hs₁ hlt).isCompact_closure_image_closedBall M
  obtain ⟨v, -, φ, hφ, hv⟩ := hcomp.tendsto_subseq fun n ↦
    subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hM n), rfl⟩
  have hcos_lim (k : Fin d → ℤ) :
      Tendsto (fun j ↦ torusCosCoeff (u (φ j)).val k) atTop (𝓝 (torusCosCoeff v.val k)) := by
    simpa only [Function.comp_def, cosCoeffCLM_apply, val_toLower] using
      ((cosCoeffCLM (d := d) (s := s₁) (E := E) k).continuous.tendsto v).comp hv
  have hsin_lim (k : Fin d → ℤ) :
      Tendsto (fun j ↦ torusSinCoeff (u (φ j)).val k) atTop (𝓝 (torusSinCoeff v.val k)) := by
    simpa only [Function.comp_def, sinCoeffCLM_apply, val_toLower] using
      ((sinCoeffCLM (d := d) (s := s₁) (E := E) k).continuous.tendsto v).comp hv
  have hfin_bound (S : Finset (Fin d → ℤ)) :
      ∑ k ∈ S, (1 + torusFreqSq k) ^ s₂ *
          (‖torusCosCoeff v.val k‖ ^ 2 + ‖torusSinCoeff v.val k‖ ^ 2) ≤ M ^ 2 := by
    have htend := tendsto_finset_sum_real S
      (f := fun k j ↦ (1 + torusFreqSq k) ^ s₂ *
        (‖torusCosCoeff (u (φ j)).val k‖ ^ 2 + ‖torusSinCoeff (u (φ j)).val k‖ ^ 2)) fun k _ ↦
      ((((continuous_norm.tendsto _).comp (hcos_lim k)).pow 2).add
        (((continuous_norm.tendsto _).comp (hsin_lim k)).pow 2)).const_mul _
    refine le_of_tendsto htend (Eventually.of_forall fun j ↦ ?_)
    have hts := hasSum_norm_sq (u (φ j))
    exact ((hts.summable.sum_le_tsum S fun k _ ↦
        mul_nonneg (one_add_torusFreqSq_rpow_pos s₂ k).le (by positivity)).trans_eq
      hts.tsum_eq).trans (pow_le_pow_left₀ (norm_nonneg _) (hM (φ j)) 2)
  have hv_mem : MemPeriodicVectorSobolev s₂ v.val := by
    rw [memPeriodicVectorSobolev_iff]
    exact summable_of_sum_le
      (fun k ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s₂ k).le (by positivity)) hfin_bound
  let uStar : PeriodicVectorSobolev d s₂ E := ⟨v.val, hv_mem⟩
  have huStar_low : toLower hlt.le uStar = v := by
    apply PeriodicVectorSobolev.ext
    rw [val_toLower]
  have huStar_norm : ‖uStar‖ ≤ M := by
    have hsq : ‖uStar‖ ^ 2 ≤ M ^ 2 := by
      rw [← (hasSum_norm_sq uStar).tsum_eq]
      exact (hasSum_norm_sq uStar).summable.tsum_le_of_sum_le hfin_bound
    nlinarith [norm_nonneg uStar]
  refine ⟨uStar, φ, hφ, huStar_norm, ?_, by rwa [huStar_low]⟩
  intro w
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 (tendsto_boxFourierProj w)
    (ε / (4 * (M + 1))) (by positivity)
  let wK := boxFourierProj K₀ w
  have hwK_dist : ‖w - wK‖ < ε / (4 * (M + 1)) := by
    have h1 := hK₀ K₀ le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at h1
  have hinner_trunc (x : PeriodicVectorSobolev d s₂ E) :
      ⟪x, wK⟫_ℝ = ∑ k ∈ torusModeBox d K₀, (1 + torusFreqSq k) ^ s₂ *
        (⟪torusCosCoeff x.val k, torusCosCoeff w.val k⟫_ℝ +
          ⟪torusSinCoeff x.val k, torusSinCoeff w.val k⟫_ℝ) := by
    rw [inner_eq_tsum, tsum_eq_sum (s := torusModeBox d K₀) fun k hk ↦ by
      simp [wK, hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [wK, hk]
  have htend_wK : Tendsto (fun j ↦ ⟪u (φ j), wK⟫_ℝ) atTop (𝓝 ⟪uStar, wK⟫_ℝ) := by
    simp_rw [hinner_trunc]
    refine tendsto_finset_sum_real (torusModeBox d K₀) fun k _ ↦ ?_
    have h1 : Tendsto (fun j ↦ ⟪torusCosCoeff (u (φ j)).val k, torusCosCoeff w.val k⟫_ℝ)
        atTop (𝓝 ⟪torusCosCoeff uStar.val k, torusCosCoeff w.val k⟫_ℝ) :=
      Filter.Tendsto.inner (hcos_lim k) tendsto_const_nhds
    have h2 : Tendsto (fun j ↦ ⟪torusSinCoeff (u (φ j)).val k, torusSinCoeff w.val k⟫_ℝ)
        atTop (𝓝 ⟪torusSinCoeff uStar.val k, torusSinCoeff w.val k⟫_ℝ) :=
      Filter.Tendsto.inner (hsin_lim k) tendsto_const_nhds
    exact (h1.add h2).const_mul _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_wK (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, show ⟪u (φ j), w⟫_ℝ - ⟪uStar, w⟫_ℝ =
      (⟪u (φ j), wK⟫_ℝ - ⟪uStar, wK⟫_ℝ) + ⟪u (φ j), w - wK⟫_ℝ - ⟪uStar, w - wK⟫_ℝ by
      rw [inner_sub_right, inner_sub_right]; ring]
  have h1 : |⟪u (φ j), wK⟫_ℝ - ⟪uStar, wK⟫_ℝ| < ε / 2 := by
    simpa [Real.dist_eq] using hN j hj
  have h2 : |⟪u (φ j), w - wK⟫_ℝ| ≤ M * ‖w - wK‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM (φ j)) (norm_nonneg _))
  have h3 : |⟪uStar, w - wK⟫_ℝ| ≤ M * ‖w - wK‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right huStar_norm (norm_nonneg _))
  have hMlt : M * ‖w - wK‖ < ε / 4 := by
    have hle1 : M * ‖w - wK‖ ≤ (M + 1) * ‖w - wK‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt1 := mul_lt_mul_of_pos_left hwK_dist (by linarith : (0 : ℝ) < M + 1)
    have hsimp : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by
      field_simp [show M + 1 ≠ 0 by linarith]
    linarith
  have ha := abs_add_le (⟪u (φ j), wK⟫_ℝ - ⟪uStar, wK⟫_ℝ) ⟪u (φ j), w - wK⟫_ℝ
  have hb := abs_sub (⟪u (φ j), wK⟫_ℝ - ⟪uStar, wK⟫_ℝ + ⟪u (φ j), w - wK⟫_ℝ)
    ⟪uStar, w - wK⟫_ℝ
  linarith

end RellichKondrachov

/-! ### 3. Fourier Kolmogorov--Riesz Compactness Criterion via Uniform Tail Decay -/

section KolmogorovTailCriterion

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Total boundedness characterization via uniform Fourier tail decay**: for `0 ≤ s`, a subset
`A ⊆ PeriodicVectorSobolev d s E` is totally bounded if and only if `A` is norm-bounded and its
box-projection error decays uniformly across `A` (`∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, ∀ u ∈ A,
‖boxFourierProj K u - u‖ < ε`). -/
theorem totallyBounded_iff_bounded_and_unif_tail {s : ℝ} (hs : 0 ≤ s)
    (A : Set (PeriodicVectorSobolev d s E)) :
    TotallyBounded A ↔
      IsBounded A ∧ ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ u ∈ A, ‖boxFourierProj K u - u‖ < ε := by
  have _ : Fact (0 ≤ s) := ⟨hs⟩
  constructor
  · intro htb
    have hK : IsCompact (closure A) := htb.closure.isCompact_of_isClosed isClosed_closure
    refine ⟨htb.isBounded, fun ε hε ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := uniform_approx_boxFourierProj_of_isCompact hK hε
    exact ⟨K₀, fun K hK u hu ↦ hK₀ K hK u (subset_closure hu)⟩
  · rintro ⟨hB, htail⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨K₀, hK₀⟩ := htail (ε / 2) hε2
    have hcomp_proj : IsCompact (closure (boxFourierProj K₀ '' A)) :=
      (isCompactOperator_boxFourierProj hs K₀).isCompact_closure_image_of_bounded hB
    have htb_proj : TotallyBounded (boxFourierProj K₀ '' A) :=
      hcomp_proj.totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 htb_proj (ε / 2) hε2
    refine ⟨t, ht_fin, fun u hu ↦ ?_⟩
    have hpu : boxFourierProj K₀ u ∈ boxFourierProj K₀ '' A := mem_image_of_mem _ hu
    have hpu_cov := ht_cov hpu
    simp only [mem_iUnion, Metric.mem_ball] at hpu_cov ⊢
    obtain ⟨z, hz, hpz⟩ := hpu_cov
    refine ⟨z, hz, ?_⟩
    have hut : dist u (boxFourierProj K₀ u) < ε / 2 := by
      rw [dist_eq_norm, norm_sub_rev]
      exact hK₀ K₀ le_rfl u hu
    exact (dist_triangle u (boxFourierProj K₀ u) z).trans_lt (by linarith)

/-- **Fourier Kolmogorov--Riesz compactness criterion on `PeriodicVectorSobolev`**: for `0 ≤ s`, a
subset `A ⊆ PeriodicVectorSobolev d s E` has compact closure if and only if `A` is norm-bounded and
has uniform high-frequency Fourier tail decay. -/
theorem isCompact_closure_iff_bounded_and_unif_tail {s : ℝ} (hs : 0 ≤ s)
    (A : Set (PeriodicVectorSobolev d s E)) :
    IsCompact (closure A) ↔
      IsBounded A ∧ ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ u ∈ A, ‖boxFourierProj K u - u‖ < ε := by
  have _ : Fact (0 ≤ s) := ⟨hs⟩
  constructor
  · intro hK
    refine ⟨hK.isBounded.subset subset_closure, fun ε hε ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := uniform_approx_boxFourierProj_of_isCompact hK hε
    exact ⟨K₀, fun K hK u hu ↦ hK₀ K hK u (subset_closure hu)⟩
  · intro h
    have htb : TotallyBounded A := (totallyBounded_iff_bounded_and_unif_tail hs A).2 h
    exact htb.closure.isCompact_of_isClosed isClosed_closure

end KolmogorovTailCriterion

/-! ### 4. Sharp Non-Compactness at Equal Regularity -/

section Sharpness

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sharpness of Rellich--Kondrachov**: when `0 < d`, `Nontrivial E`, and `0 ≤ s`, the identity
operator (equivalently `toLower le_rfl`) on `PeriodicVectorSobolev d s E` is **not** compact,
because the unit axis modes fail uniform Fourier tail decay. -/
theorem not_isCompactOperator_id (hd : 0 < d) [Nontrivial E] {s : ℝ} (hs : 0 ≤ s) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (PeriodicVectorSobolev d s E)) := by
  intro hcomp
  have hball : IsCompact (closure (closedBall (0 : PeriodicVectorSobolev d s E) 1)) :=
    (hcomp.isCompact_closure_image_closedBall 1).of_isClosed_subset isClosed_closure
      (closure_mono fun x hx ↦ ⟨x, hx, rfl⟩)
  obtain ⟨K₀, hK₀⟩ := ((isCompact_closure_iff_bounded_and_unif_tail hs
    (closedBall (0 : PeriodicVectorSobolev d s E) 1)).1 hball).2 (1 / 2) (by norm_num)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  let i₀ : Fin d := ⟨0, hd⟩
  let N : ℕ := max 1 K₀
  have hN_ge : K₀ ≤ N := le_max_right 1 K₀
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 K₀)
  let k₀ : Fin d → ℤ := Pi.single (M := fun _ : Fin d ↦ ℤ) i₀ (N : ℤ)
  have hk₀_ne_neg : k₀ ≠ -k₀ := by
    intro heq
    have hval := congrFun heq i₀
    simp only [k₀, Pi.neg_apply, Pi.single_eq_same] at hval
    omega
  have hk₀_notMem : k₀ ∉ torusModeBox d N := by
    rw [mem_torusModeBox_iff]
    intro hall
    have h1 := hall i₀
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    simp only [k₀, Pi.single_eq_same, abs_of_nonneg hN0] at h1
    exact lt_irrefl _ h1
  have hbase_pos : 0 < (2 : ℝ) * (1 + torusFreqSq k₀) ^ s :=
    mul_pos two_pos (one_add_torusFreqSq_rpow_pos s k₀)
  let α : ℝ := ((2 : ℝ) * (1 + torusFreqSq k₀) ^ s) ^ (-(1 / 2 : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_sq : α ^ 2 * (2 * (1 + torusFreqSq k₀) ^ s) = 1 := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hbase_pos.ne']
  let c : (Fin d → ℤ) → E := fun k ↦ if k = k₀ ∨ k = -k₀ then α • e₀ else 0
  let σ : (Fin d → ℤ) → E := 0
  have hc_even (k : Fin d → ℤ) : c (-k) = c k := by
    have hiff : (-k = k₀ ∨ -k = -k₀) ↔ (k = k₀ ∨ k = -k₀) := by
      constructor
      · rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.1 h)
        · exact Or.inl (neg_inj.1 h)
      · rintro (h | h)
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (by rw [h, neg_neg])
    dsimp only [c]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  have hσ_odd (k : Fin d → ℤ) : σ (-k) = -σ k := by simp [σ]
  have hsum :
      Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2) := by
    refine summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ ?_
    have hk1 : k ≠ k₀ := fun h ↦ hk (by simp [h])
    have hk2 : k ≠ -k₀ := fun h ↦ hk (by simp [h])
    simp [c, σ, hk1, hk2]
  let u := ofVectorFourierCoeffs hs c σ hc_even hσ_odd hsum
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := {k₀, -k₀}) fun k hk ↦ by
      have hk1 : k ≠ k₀ := fun h ↦ hk (by simp [h])
      have hk2 : k ≠ -k₀ := fun h ↦ hk (by simp [h])
      rw [torusCosCoeff_ofVectorFourierCoeffs, torusSinCoeff_ofVectorFourierCoeffs]
      simp [c, σ, hk1, hk2]]
    rw [Finset.sum_pair hk₀_ne_neg]
    simp only [u, torusCosCoeff_ofVectorFourierCoeffs, torusSinCoeff_ofVectorFourierCoeffs, σ,
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero, torusFreqSq_neg]
    have hc1 : c k₀ = α • e₀ := by simp [c]
    have hc2 : c (-k₀) = α • e₀ := by simp [c]
    rw [hc1, hc2, norm_smul, he₀, mul_one, Real.norm_of_nonneg hα_pos.le]
    calc
      (1 + torusFreqSq k₀) ^ s * α ^ 2 + (1 + torusFreqSq k₀) ^ s * α ^ 2
          = α ^ 2 * (2 * (1 + torusFreqSq k₀) ^ s) := by ring
      _ = 1 := hα_sq
  have hu_ball : u ∈ closedBall (0 : PeriodicVectorSobolev d s E) 1 := by
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg u]
  have hproj_zero : boxFourierProj N u = 0 := by
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_boxFourierProj, val_zero, torusCosCoeff_lp_zero]
      by_cases hk : k ∈ torusModeBox d N
      · simp only [hk, ↓reduceIte, u, torusCosCoeff_ofVectorFourierCoeffs]
        have hk1 : k ≠ k₀ := fun h ↦ hk₀_notMem (h ▸ hk)
        have hk2 : k ≠ -k₀ := fun h ↦ hk₀_notMem (neg_mem_torusModeBox_iff.1 (h ▸ hk))
        simp [c, hk1, hk2]
      · simp [hk]
    · rw [torusSinCoeff_boxFourierProj, val_zero, torusSinCoeff_lp_zero]
      by_cases hk : k ∈ torusModeBox d N
      · simp [u, σ, hk]
      · simp [hk]
  have hlt := hK₀ N hN_ge u hu_ball
  rw [hproj_zero, zero_sub, norm_neg] at hlt
  nlinarith [norm_nonneg u]

end Sharpness

end PeriodicVectorSobolev

/-! ### 5. `L²` Kolmogorov--Riesz Compactness Criterion and Equal-Regularity Sharpness -/

section L2KolmogorovAndSharpness

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Fourier Kolmogorov--Riesz compactness criterion on `TorusVectorL2 d E`**: a subset
`A ⊆ TorusVectorL2 d E` has compact closure if and only if `A` is norm-bounded and has uniform
high-frequency Fourier tail decay `sup_{u ∈ A} ‖torusBoxFourierProjL2 K u - u‖ → 0`. -/
theorem isCompact_closure_torusVectorL2_iff_bounded_and_unif_tail
    (A : Set (TorusVectorL2 d E)) :
    IsCompact (closure A) ↔
      IsBounded A ∧ ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ u ∈ A, ‖torusBoxFourierProjL2 K u - u‖ < ε := by
  let e := PeriodicVectorSobolev.equivL2Zero (d := d) (E := E)
  have hcomp_iff : IsCompact (closure A) ↔ IsCompact (closure (e.symm '' A)) := by
    constructor
    · intro hK
      exact (hK.image e.symm.continuous).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono subset_closure) (hK.image e.symm.continuous).isClosed)
    · intro hK
      have himg : A = e '' (e.symm '' A) := by
        ext u
        simp only [mem_image, exists_exists_and_eq_and, LinearIsometryEquiv.apply_symm_apply,
          exists_eq_right]
      rw [himg]
      exact (hK.image e.continuous).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono subset_closure) (hK.image e.continuous).isClosed)
  have hbdd_iff : IsBounded A ↔ IsBounded (e.symm '' A) :=
    ⟨fun h ↦ e.symm.lipschitzWith.isBounded_image h, fun h ↦ by
      simpa only [← image_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply,
        image_id'] using e.lipschitzWith.isBounded_image h⟩
  rw [hcomp_iff, PeriodicVectorSobolev.isCompact_closure_iff_bounded_and_unif_tail le_rfl,
    hbdd_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun K₀ ↦
    forall₂_congr fun K _ ↦ ?_
  constructor
  · intro h u hu
    have h1 := h (e.symm u) (mem_image_of_mem _ hu)
    have hnorm : ‖PeriodicVectorSobolev.boxFourierProj K (e.symm u) - e.symm u‖ =
        ‖torusBoxFourierProjL2 K u - u‖ := by
      rw [← e.norm_map, map_sub]
      simp [e]
    rwa [hnorm] at h1
  · rintro h w ⟨u, hu, rfl⟩
    have h1 := h u hu
    have hnorm : ‖PeriodicVectorSobolev.boxFourierProj K (e.symm u) - e.symm u‖ =
        ‖torusBoxFourierProjL2 K u - u‖ := by
      rw [← e.norm_map, map_sub]
      simp [e]
    rwa [hnorm]

/-- Non-compactness of the identity operator on `TorusVectorL2 d E` when `0 < d` and
`Nontrivial E`. -/
theorem not_isCompactOperator_id_torusVectorL2 (hd : 0 < d) [Nontrivial E] :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (TorusVectorL2 d E)) := by
  intro hcomp
  apply PeriodicVectorSobolev.not_isCompactOperator_id (d := d) (E := E) hd (s := 0) le_rfl
  let e := PeriodicVectorSobolev.equivL2Zero (d := d) (E := E)
  let eTo : PeriodicVectorSobolev d 0 E →L[ℝ] TorusVectorL2 d E :=
    e.toLinearIsometry.toContinuousLinearMap
  let eFrom : TorusVectorL2 d E →L[ℝ] PeriodicVectorSobolev d 0 E :=
    e.symm.toLinearIsometry.toContinuousLinearMap
  have hid : (ContinuousLinearMap.id ℝ (PeriodicVectorSobolev d 0 E) :
      PeriodicVectorSobolev d 0 E → PeriodicVectorSobolev d 0 E) =
      eFrom ∘ ContinuousLinearMap.id ℝ (TorusVectorL2 d E) ∘ eTo := by
    funext u
    exact (e.symm_apply_apply u).symm
  rw [hid]
  exact (hcomp.clm_comp eFrom).comp_clm eTo

end L2KolmogorovAndSharpness

end UnitAddTorus
