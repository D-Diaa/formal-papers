/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovCover
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# Kolmogorov–Arnold–Lorentz–Kahane Superposition Theorem

Proves Kahane's Baire-category formulation of the Kolmogorov superposition theorem on `[0, 1]^d`
with universal continuous monotone inner functions and a single shared continuous outer function,
extends it to arbitrary compact boxes `∏ q, [a q, b q]`, and establishes a sharp quantitative
non-representability lower bound showing that a single outer term cannot uniformly approximate the
bilinear function `(x₀ - 1 / 2) * (x₁ - 1 / 2)` for `d ≥ 2`:

1. **Universal Unit-Cube Superposition (`exists_kolmogorov_superposition_unitCube_monotone`,
   `exists_kolmogorov_superposition_unitCube`)**:
   For every `d : ℕ`, there exist `2 * d + 1` families of continuous monotone inner functions
   `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
   `f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` admits a single outer function `φ : C(ℝ, ℝ)` with
   `f x = ∑ i, φ (∑ q, ψ i q (x q : ℝ))` on `[0, 1]^d`.
2. **Compact-Box Extensions**:
   * `exists_kolmogorov_superposition_piIcc_common_outer`: universal inner maps `ψ` and shared
     outer map `φ` on any compact product box `(q : Fin d) → Set.Icc (a q) (b q)`.
   * `exists_kolmogorov_superposition_piIcc`: standard `(φ_i, ψ_{i,q})` form on any compact box.
   * `exists_kolmogorov_superposition_pi_Icc_fun`: unbundled `ContinuousOn` form on
     `Set.univ.pi (fun q ↦ Set.Icc (a q) (b q))`.
3. **Single-Outer-Sum Lower Bound (`sup_abs_sum_single_outer_sub_bilinear_ge`)**:
   For `2 ≤ d` and any `φ : C(ℝ, ℝ)`, `ψ : Fin d → C(ℝ, ℝ)`, there exists `x` in `[0, 1]^d`
   such that `1 / 8 ≤ |φ (∑ q, ψ q (x q : ℝ)) -`
   `((x ⟨0, _⟩ : ℝ) - 1 / 2) * ((x ⟨1, _⟩ : ℝ) - 1 / 2)|`.

## Main declarations

* `KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube_monotone`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc_common_outer`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_pi_Icc_fun`
* `KolmogorovSuperposition.sup_abs_sum_single_outer_sub_bilinear_ge`
-/

public section

noncomputable section

namespace KolmogorovSuperposition

open BoundedContinuousFunction
open scoped Topology

/-! ### 1. Baire-Category Proof on `[0, 1]^d` -/

section BaireProof

private abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

private abbrev UnitCube (d : ℕ) : Type := Fin d → UnitInterval

private abbrev InnerTuple (d : ℕ) : Type :=
  Fin (2 * d + 1) → Fin d → (UnitInterval →ᵇ ℝ)

private def IsMonoUnit (d : ℕ) (ψ : InnerTuple d) : Prop :=
  ∀ i q, Monotone (ψ i q) ∧ ∀ t : UnitInterval, (ψ i q t : ℝ) ∈ Set.Icc (0 : ℝ) 1

private lemma isClosed_isMonoUnit (d : ℕ) : IsClosed { ψ : InnerTuple d | IsMonoUnit d ψ } := by
  have heq : { ψ : InnerTuple d | IsMonoUnit d ψ } =
      (⋂ (i : Fin (2 * d + 1)) (q : Fin d) (s : UnitInterval) (t : UnitInterval) (_ : s ≤ t),
        { ψ : InnerTuple d | ψ i q s ≤ ψ i q t }) ∩
      (⋂ (i : Fin (2 * d + 1)) (q : Fin d) (t : UnitInterval),
        { ψ : InnerTuple d | ψ i q t ∈ Set.Icc (0 : ℝ) 1 }) := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsMonoUnit]
    constructor
    · intro h
      exact ⟨fun i q s t hst ↦ (h i q).1 hst, fun i q t ↦ (h i q).2 t⟩
    · intro ⟨h1, h2⟩ i q
      exact ⟨fun s t hst ↦ h1 i q s t hst, fun t ↦ h2 i q t⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun q ↦
      isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    have hev : ∀ u : UnitInterval,
        Continuous (fun ψ : InnerTuple d ↦ ψ i q u) := fun u ↦
      (continuous_eval_const u).comp
        ((continuous_apply q).comp (continuous_apply i))
    exact isClosed_le (hev s) (hev t)
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun q ↦ isClosed_iInter fun t ↦ ?_
    have hev : Continuous (fun ψ : InnerTuple d ↦ ψ i q t) :=
      (continuous_eval_const t).comp
        ((continuous_apply q).comp (continuous_apply i))
    exact isClosed_Icc.preimage hev

private def monoSpaceNonempty (d : ℕ) : { ψ : InnerTuple d // IsMonoUnit d ψ } :=
  ⟨fun _ _ ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩,
    fun _ _ ↦ ⟨fun _ _ h ↦ h, fun t ↦ t.2⟩⟩

private def evalOuterSum {d : ℕ} (g : ℝ →ᵇ ℝ) (ψ : InnerTuple d) : C(UnitCube d, ℝ) :=
  ⟨fun x ↦ ∑ i : Fin (2 * d + 1), g (∑ q : Fin d, ψ i q (x q)), by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine g.continuous.comp (continuous_finsetSum _ fun q _ ↦ ?_)
    exact (ψ i q).continuous.comp (continuous_apply q)⟩

private def contractionRatio (d : ℕ) : ℝ :=
  (4 * (d : ℝ) + 1) / (4 * (d : ℝ) + 2)

private lemma contractionRatio_pos (d : ℕ) : 0 < contractionRatio d := by
  unfold contractionRatio
  positivity

private lemma contractionRatio_lt_one (d : ℕ) : contractionRatio d < 1 := by
  unfold contractionRatio
  rw [div_lt_one (by positivity)]
  linarith

private def approxTarget (d : ℕ) (f : C(UnitCube d, ℝ)) :
    Set { ψ : InnerTuple d // IsMonoUnit d ψ } :=
  { ψ | ∃ g : ℝ →ᵇ ℝ, ‖g‖ ≤ ‖f‖ / (2 * (d : ℝ) + 1) ∧
    ‖f - evalOuterSum g ψ.1‖ < contractionRatio d * ‖f‖ }

private lemma sum_monoUnit_mem_Icc {d : ℕ} {ψ : InnerTuple d} (hψ : IsMonoUnit d ψ)
    (i : Fin (2 * d + 1)) (x : UnitCube d) :
    ∑ q : Fin d, ψ i q (x q) ∈ Set.Icc (0 : ℝ) (d : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun q _ ↦ ((hψ i q).2 (x q)).1
  · calc
      ∑ q : Fin d, ψ i q (x q) ≤ ∑ _q : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ ((hψ i q).2 (x q)).2
      _ = (d : ℝ) := by simp

private lemma isOpen_approxTarget {d : ℕ} (hd : 0 < d) (f : C(UnitCube d, ℝ)) :
    IsOpen (approxTarget d f) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Metric.isOpen_iff]
  rintro ψ₀ ⟨g, hg_norm, hg_err⟩
  let η : ℝ := contractionRatio d * ‖f‖ - ‖f - evalOuterSum g ψ₀.1‖
  have hη_pos : 0 < η := sub_pos.mpr hg_err
  have hθf_pos : 0 < contractionRatio d * ‖f‖ :=
    (norm_nonneg (f - evalOuterSum g ψ₀.1)).trans_lt hg_err
  let K : Type := Set.Icc (0 : ℝ) (d : ℝ)
  let gK : C(K, ℝ) := ⟨fun y ↦ g y.1, g.continuous.comp continuous_subtype_val⟩
  let η' : ℝ := η / (2 * (d : ℝ) + 1)
  have hη'_pos : 0 < η' := div_pos hη_pos (by positivity)
  let δ : ℝ := gK.modulus η' hη'_pos
  have hδ_pos : 0 < δ := gK.modulus_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨δ / (d : ℝ), div_pos hδ_pos hd_pos, fun ψ hψ ↦ ?_⟩
  refine ⟨g, hg_norm, ?_⟩
  rw [(f - evalOuterSum g ψ.1).norm_lt_iff hθf_pos]
  intro x
  have hdiff_eval : ‖(f - evalOuterSum g ψ.1) x‖ = |f x - evalOuterSum g ψ.1 x| := rfl
  rw [hdiff_eval]
  have hsum_close : |evalOuterSum g ψ.1 x - evalOuterSum g ψ₀.1 x| < η := by
    have hterm : ∀ i : Fin (2 * d + 1),
        |g (∑ q : Fin d, ψ.1 i q (x q)) - g (∑ q : Fin d, ψ₀.1 i q (x q))| < η' := by
      intro i
      let y₁ : K := ⟨∑ q : Fin d, ψ.1 i q (x q), sum_monoUnit_mem_Icc ψ.2 i x⟩
      let y₀ : K := ⟨∑ q : Fin d, ψ₀.1 i q (x q), sum_monoUnit_mem_Icc ψ₀.2 i x⟩
      have hdist_y : dist y₁ y₀ < δ := by
        change |∑ q : Fin d, ψ.1 i q (x q) - ∑ q : Fin d, ψ₀.1 i q (x q)| < δ
        rw [← Finset.sum_sub_distrib]
        have hq_le : ∀ q : Fin d, |ψ.1 i q (x q) - ψ₀.1 i q (x q)| < δ / (d : ℝ) := by
          intro q
          have h1 : |ψ.1 i q (x q) - ψ₀.1 i q (x q)| ≤ dist (ψ.1 i q) (ψ₀.1 i q) := by
            simpa [Real.dist_eq] using
              BoundedContinuousFunction.dist_coe_le_dist (f := ψ.1 i q) (g := ψ₀.1 i q) (x q)
          have h2 : dist (ψ.1 i q) (ψ₀.1 i q) ≤ dist (ψ.1 i) (ψ₀.1 i) :=
            dist_le_pi_dist (ψ.1 i) (ψ₀.1 i) q
          have h3 : dist (ψ.1 i) (ψ₀.1 i) ≤ dist ψ.1 ψ₀.1 :=
            dist_le_pi_dist ψ.1 ψ₀.1 i
          have h4 : dist ψ.1 ψ₀.1 < δ / (d : ℝ) := hψ
          exact ((h1.trans h2).trans h3).trans_lt h4
        calc
          |∑ q : Fin d, (ψ.1 i q (x q) - ψ₀.1 i q (x q))|
              ≤ ∑ q : Fin d, |ψ.1 i q (x q) - ψ₀.1 i q (x q)| := Finset.abs_sum_le_sum_abs ..
          _ < ∑ _q : Fin d, δ / (d : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hq_le q
          _ = δ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ δ hd_pos.ne'
      exact gK.dist_lt_of_dist_lt_modulus η' hη'_pos hdist_y
    calc
      |evalOuterSum g ψ.1 x - evalOuterSum g ψ₀.1 x|
          = |∑ i : Fin (2 * d + 1),
              (g (∑ q : Fin d, ψ.1 i q (x q)) - g (∑ q : Fin d, ψ₀.1 i q (x q)))| := by
        simp only [evalOuterSum, ContinuousMap.coe_mk, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin (2 * d + 1),
            |g (∑ q : Fin d, ψ.1 i q (x q)) - g (∑ q : Fin d, ψ₀.1 i q (x q))| :=
        Finset.abs_sum_le_sum_abs ..
      _ < ∑ _i : Fin (2 * d + 1), η' :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      _ = η := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, η']
        push_cast
        have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
  have h0_bound : |f x - evalOuterSum g ψ₀.1 x| ≤ ‖f - evalOuterSum g ψ₀.1‖ :=
    ContinuousMap.norm_coe_le_norm (f - evalOuterSum g ψ₀.1) x
  calc
    |f x - evalOuterSum g ψ.1 x|
        ≤ |f x - evalOuterSum g ψ₀.1 x| + |evalOuterSum g ψ₀.1 x - evalOuterSum g ψ.1 x| :=
      abs_sub_le _ _ _
    _ = |f x - evalOuterSum g ψ₀.1 x| + |evalOuterSum g ψ.1 x - evalOuterSum g ψ₀.1 x| := by
      rw [abs_sub_comm (evalOuterSum g ψ₀.1 x)]
    _ < ‖f - evalOuterSum g ψ₀.1‖ + η := add_lt_add_of_le_of_lt h0_bound hsum_close
    _ = contractionRatio d * ‖f‖ := by dsimp [η]; ring

private lemma approxTarget_norm_lt {d : ℕ} {f : C(UnitCube d, ℝ)} (hf : f ≠ 0)
    {ψ : InnerTuple d} {g : ℝ →ᵇ ℝ}
    (hg_norm : ‖g‖ ≤ ‖f‖ / (2 * (d : ℝ) + 1))
    (hpoint : ∀ x : UnitCube d, ∃ G : Finset (Fin (2 * d + 1)), d + 1 ≤ G.card ∧
      ∀ i ∈ G, |g (∑ q : Fin d, ψ i q (x q)) - f x / (2 * (d : ℝ) + 1)| <
        (‖f‖ / (4 * (2 * (d : ℝ) + 1))) / (2 * (d : ℝ) + 1)) :
    ‖f - evalOuterSum g ψ‖ < contractionRatio d * ‖f‖ := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hθf_pos : 0 < contractionRatio d * ‖f‖ := mul_pos (contractionRatio_pos d) hf_pos
  rw [(f - evalOuterSum g ψ).norm_lt_iff hθf_pos]
  intro x
  change |f x - evalOuterSum g ψ x| < contractionRatio d * ‖f‖
  obtain ⟨G, hG_ge, hgood_err⟩ := hpoint x
  let M : ℝ := 2 * (d : ℝ) + 1
  let η₁ : ℝ := ‖f‖ / (4 * M)
  have hM_pos : 0 < M := by positivity
  have hη₁_pos : 0 < η₁ := by positivity
  have hG_le : G.card ≤ 2 * d + 1 := (Finset.card_le_univ G).trans_eq (Fintype.card_fin _)
  have hsplit : f x - evalOuterSum g ψ x =
      (1 - (G.card : ℝ) / M) * f x +
        ∑ i ∈ G, (f x / M - g (∑ q : Fin d, ψ i q (x q))) -
        ∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q)) := by
    have hsum_split : evalOuterSum g ψ x =
        ∑ i ∈ G, g (∑ q : Fin d, ψ i q (x q)) +
          ∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q)) := by
      change ∑ i : Fin (2 * d + 1), _ = _
      exact (Finset.sum_sdiff (Finset.subset_univ G)).symm.trans (add_comm _ _)
    rw [hsum_split]
    have hG_sum : ∑ _i ∈ G, (f x / M) = ((G.card : ℝ) / M) * f x := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_sub_distrib, hG_sum]
    ring
  have hG_ge' : (d : ℝ) + 1 ≤ (G.card : ℝ) := by exact_mod_cast hG_ge
  have hG_le' : (G.card : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hG_le
  have hcoeff_nonneg : 0 ≤ 1 - (G.card : ℝ) / M := by
    rw [sub_nonneg, div_le_one hM_pos]
    exact hG_le'
  have hcoeff_le : 1 - (G.card : ℝ) / M ≤ (d : ℝ) / M := by
    calc
      1 - (G.card : ℝ) / M = (M - (G.card : ℝ)) / M := by field_simp [hM_pos.ne']
      _ ≤ (M - ((d : ℝ) + 1)) / M := div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ = (d : ℝ) / M := by dsimp [M]; ring_nf
  have h1 : |(1 - (G.card : ℝ) / M) * f x| ≤ ((d : ℝ) / M) * ‖f‖ := by
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    exact mul_le_mul hcoeff_le (ContinuousMap.norm_coe_le_norm f x) (abs_nonneg _)
      (div_nonneg (Nat.cast_nonneg d) hM_pos.le)
  have h2 : |∑ i ∈ G, (f x / M - g (∑ q : Fin d, ψ i q (x q)))| ≤ η₁ := by
    calc
      |∑ i ∈ G, (f x / M - g (∑ q : Fin d, ψ i q (x q)))|
          ≤ ∑ i ∈ G, |f x / M - g (∑ q : Fin d, ψ i q (x q))| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i ∈ G, (η₁ / M) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_sub_comm]
        exact (hgood_err i hi).le
      _ = (G.card : ℝ) * (η₁ / M) := by simp
      _ ≤ M * (η₁ / M) := mul_le_mul_of_nonneg_right hG_le' (div_nonneg hη₁_pos.le hM_pos.le)
      _ = η₁ := mul_div_cancel₀ η₁ hM_pos.ne'
  have hbad_card : ((Finset.univ \ G).card : ℝ) ≤ (d : ℝ) := by
    have hle : (Finset.univ \ G).card ≤ d := by
      have hcard := Finset.card_sdiff_of_subset (Finset.subset_univ G)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    exact_mod_cast hle
  have h3 : |∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q))| ≤ ((d : ℝ) / M) * ‖f‖ := by
    calc
      |∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q))|
          ≤ ∑ i ∈ Finset.univ \ G, |g (∑ q : Fin d, ψ i q (x q))| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i ∈ Finset.univ \ G, (‖f‖ / M) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (g.norm_coe_le_norm _).trans hg_norm
      _ = ((Finset.univ \ G).card : ℝ) * (‖f‖ / M) := by simp
      _ ≤ (d : ℝ) * (‖f‖ / M) :=
        mul_le_mul_of_nonneg_right hbad_card (div_nonneg (norm_nonneg f) hM_pos.le)
      _ = ((d : ℝ) / M) * ‖f‖ := by ring
  calc
    |f x - evalOuterSum g ψ x|
        ≤ |(1 - (G.card : ℝ) / M) * f x +
            ∑ i ∈ G, (f x / M - g (∑ q : Fin d, ψ i q (x q)))| +
          |∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q))| := by
      rw [hsplit]
      exact abs_sub _ _
    _ ≤ |(1 - (G.card : ℝ) / M) * f x| +
          |∑ i ∈ G, (f x / M - g (∑ q : Fin d, ψ i q (x q)))| +
          |∑ i ∈ Finset.univ \ G, g (∑ q : Fin d, ψ i q (x q))| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((d : ℝ) / M) * ‖f‖ + η₁ + ((d : ℝ) / M) * ‖f‖ :=
      add_le_add (add_le_add h1 h2) h3
    _ = ((8 * (d : ℝ) + 1) / (8 * (d : ℝ) + 4)) * ‖f‖ := by
      dsimp [η₁, M]
      field_simp [hM_pos.ne']
      ring
    _ < contractionRatio d * ‖f‖ := by
      unfold contractionRatio
      refine mul_lt_mul_of_pos_right ?_ hf_pos
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith

private lemma dense_approxTarget {d : ℕ} (hd : 0 < d) {f : C(UnitCube d, ℝ)} (hf : f ≠ 0) :
    Dense (approxTarget d f) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Metric.dense_iff]
  intro ψ₀ ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let δ₀ : ℝ := (Finset.univ : Finset (Fin (2 * d + 1) × Fin d)).inf' Finset.univ_nonempty
    fun iq ↦ (ψ₀.1 iq.1 iq.2).toContinuousMap.modulus (ε' / 4) (by positivity)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro iq _
    exact ContinuousMap.modulus_pos _
  let η₁ : ℝ := ‖f‖ / (4 * (2 * (d : ℝ) + 1))
  have hη₁_pos : 0 < η₁ := by positivity
  let δf : ℝ := f.modulus η₁ hη₁_pos
  have hδf_pos : 0 < δf := f.modulus_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (lt_min hδ₀_pos hδf_pos)
  let N : ℕ := M₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos M₀
  have hN_inv_lt : 1 / (N : ℝ) < min δ₀ δf := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hM₀
  have hN_lt_δ₀ : 1 / (N : ℝ) < δ₀ := hN_inv_lt.trans_le (min_le_left _ _)
  have hN_lt_δf : 1 / (N : ℝ) < δf := hN_inv_lt.trans_le (min_le_right _ _)
  let v : Fin (2 * d + 1) → Fin d → Fin (N + 2) → ℝ :=
    fun i q k ↦ ψ₀.1 i q (Set.projIcc 0 1 zero_le_one (coverLeft d N i k))
  have hv_mono : ∀ i q, Monotone (v i q) := fun i q _ _ hk ↦
    (ψ₀.2 i q).1 (monotone_projIcc_coverLeft d N i hk)
  have hv_mem : ∀ i q k, v i q k ∈ Set.Icc (0 : ℝ) 1 := fun i q k ↦
    (ψ₀.2 i q).2 _
  obtain ⟨w, hw_mono, hw_mem, hw_dist, hw_inj⟩ :=
    exists_collisionFree_monotone_values v hv_mono hv_mem (ε := ε' / 4) (by positivity)
  let ψ'Fun : InnerTuple d := fun i q ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : UnitInterval ↦ monotoneStaircase d N i (w i q) t.1,
        (continuous_monotoneStaircase d N i (w i q)).comp continuous_subtype_val⟩
  have hψ'_mono : IsMonoUnit d ψ'Fun := by
    intro i q
    constructor
    · intro s t hst
      exact monotone_monotoneStaircase d N i (hw_mono i q) hst
    · intro t
      exact monotoneStaircase_mem_Icc d N i (hw_mem i q) t.1
  let ψ' : { ψ : InnerTuple d // IsMonoUnit d ψ } := ⟨ψ'Fun, hψ'_mono⟩
  have hψ'_dist : dist ψ' ψ₀ < ε := by
    have hpi : dist ψ'.1 ψ₀.1 ≤ ε' / 2 := by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [dist_pi_le_iff (by positivity)]
      intro q
      rw [BoundedContinuousFunction.dist_le (by positivity)]
      intro t
      have hosc : ∀ a b : UnitInterval,
          |(a : ℝ) - b| ≤ 1 / (N : ℝ) → |ψ₀.1 i q a - ψ₀.1 i q b| ≤ ε' / 4 := by
        intro a b hab
        have hlt : dist a b < (ψ₀.1 i q).toContinuousMap.modulus (ε' / 4) (by positivity) := by
          have hle : dist a b ≤ 1 / (N : ℝ) := hab
          have hmod_ge : δ₀ ≤
              (ψ₀.1 i q).toContinuousMap.modulus (ε' / 4) (by positivity) :=
            Finset.inf'_le (f := fun iq : Fin (2 * d + 1) × Fin d ↦
              (ψ₀.1 iq.1 iq.2).toContinuousMap.modulus (ε' / 4) (by positivity))
              (Finset.mem_univ (i, q))
          exact (hle.trans_lt hN_lt_δ₀).trans_le hmod_ge
        exact ((ψ₀.1 i q).toContinuousMap.dist_lt_of_dist_lt_modulus (ε' / 4) (by positivity)
          hlt).le
      have hbound := abs_monotoneStaircase_sub_le hN_pos i hosc (hw_dist i q) t
      have hval : ψ'.1 i q t = monotoneStaircase d N i (w i q) t.1 := rfl
      rw [Real.dist_eq, hval]
      exact hbound.trans_eq (by ring)
    change dist ψ'.1 ψ₀.1 < ε
    exact hpi.trans_lt (by linarith)
  let P : Type := Fin (2 * d + 1) × (Fin d → Fin (N + 2))
  let y : P → ℝ := fun p ↦ ∑ q : Fin d, w p.1 q (p.2 q)
  let xNode : P → UnitCube d := fun p q ↦
    Set.projIcc 0 1 zero_le_one (coverLeft d N p.1 (p.2 q))
  let K : Set ℝ := Set.range y
  have hK_fin : K.Finite := Set.finite_range y
  have hK_closed : IsClosed K := hK_fin.isClosed
  have : Finite K := hK_fin.to_subtype
  have : DiscreteTopology K := Finite.instDiscreteTopology
  let h₀Fun : K → ℝ := fun z ↦
    f (xNode (Classical.choose z.2)) / (2 * (d : ℝ) + 1)
  let h₀ : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨h₀Fun, continuous_of_discreteTopology⟩
  let T : Set ℝ := Set.Icc (-(‖f‖ / (2 * (d : ℝ) + 1))) (‖f‖ / (2 * (d : ℝ) + 1))
  have hT_ne : T.Nonempty :=
    ⟨0, Set.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩⟩
  have hh₀_mem : ∀ z : K, h₀ z ∈ T := by
    intro z
    have hle : |f (xNode (Classical.choose z.2))| ≤ ‖f‖ :=
      ContinuousMap.norm_coe_le_norm f _
    have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    rw [Set.mem_Icc, ← abs_le]
    change |f (xNode (Classical.choose z.2)) / (2 * (d : ℝ) + 1)| ≤ ‖f‖ / (2 * (d : ℝ) + 1)
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hle hpos.le
  obtain ⟨g, hg_mem, hg_rest⟩ :=
    BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed
      h₀ hK_closed hh₀_mem hT_ne
  have hg_norm : ‖g‖ ≤ ‖f‖ / (2 * (d : ℝ) + 1) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro r
    exact abs_le.mpr (hg_mem r)
  have hg_eval : ∀ p : P, g (y p) = f (xNode p) / (2 * (d : ℝ) + 1) := by
    intro p
    let z : K := ⟨y p, ⟨p, rfl⟩⟩
    have hp_eq : Classical.choose z.2 = p := hw_inj (Classical.choose_spec z.2)
    have hrest := congrArg (fun u : K →ᵇ ℝ ↦ u z) hg_rest
    simpa [z, h₀, h₀Fun, hp_eq] using hrest
  refine ⟨ψ', hψ'_dist, g, hg_norm, approxTarget_norm_lt hf hg_norm fun x ↦ ?_⟩
  let G : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun i ↦
    ∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k
  refine ⟨G, exists_mem_coverInterval_card_ge hN_pos x, fun i hi ↦ ?_⟩
  have hi' : ∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k :=
    (Finset.mem_filter.mp hi).2
  choose k hk using hi'
  let p : P := (i, k)
  have hψ_eq : ∑ q : Fin d, ψ'.1 i q (x q) = y p := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact monotoneStaircase_eq_of_mem_coverInterval hN_pos i (w i q) (hk q)
  rw [hψ_eq, hg_eval p]
  have hdist_x : dist (xNode p) x < δf := by
    rw [dist_pi_lt_iff hδf_pos]
    intro q
    change |(xNode p q : ℝ) - (x q : ℝ)| < δf
    have hmem := mem_coverInterval.mp (hk q)
    have hL_le : coverLeft d N i (k q) ≤ (xNode p q : ℝ) := by
      dsimp [xNode, p]
      rw [Set.coe_projIcc]
      exact le_max_of_le_right (le_min (hmem.1.trans (x q).2.2) le_rfl)
    have hnode_le : (xNode p q : ℝ) ≤ (x q : ℝ) := by
      have hproj : xNode p q ≤ x q := by
        simpa [xNode, p, Set.projIcc_val zero_le_one (x q)] using
          Set.monotone_projIcc zero_le_one hmem.1
      exact hproj
    have habs : |(xNode p q : ℝ) - (x q : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hnode_le), neg_sub]
      calc
        (x q : ℝ) - (xNode p q : ℝ) ≤ coverRight d N i (k q) - coverLeft d N i (k q) :=
          sub_le_sub hmem.2 hL_le
        _ ≤ 1 / (N : ℝ) := coverRight_sub_coverLeft_le d N i (k q)
    exact habs.trans_lt hN_lt_δf
  have hfx : |f (xNode p) - f x| < η₁ :=
    f.dist_lt_of_dist_lt_modulus η₁ hη₁_pos hdist_x
  have hM_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  rw [← sub_div, abs_div, abs_of_pos hM_pos]
  exact div_lt_div_of_pos_right hfx hM_pos

private lemma exists_universal_monoUnit {d : ℕ} (hd : 0 < d) :
    ∃ ψ : InnerTuple d, IsMonoUnit d ψ ∧
      ∀ f : C(UnitCube d, ℝ), ∃ g : ℝ →ᵇ ℝ,
        ‖g‖ ≤ 2 * ‖f‖ / (2 * (d : ℝ) + 1) ∧
        ‖f - evalOuterSum g ψ‖ ≤ ((8 * (d : ℝ) + 3) / (8 * (d : ℝ) + 4)) * ‖f‖ := by
  classical
  let MSpace : Type := { ψ : InnerTuple d // IsMonoUnit d ψ }
  have : CompleteSpace MSpace := (isClosed_isMonoUnit d).completeSpace_coe
  have : BaireSpace MSpace := BaireSpace.of_completelyPseudoMetrizable
  have : Nonempty MSpace := ⟨monoSpaceNonempty d⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (C(UnitCube d, ℝ))
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨seq, hseq⟩ := (Set.countable_iff_exists_surjective hD_ne).mp hD_count
  let V : ℕ → Set MSpace := fun n ↦ if (seq n : C(UnitCube d, ℝ)) = 0 then Set.univ else
    approxTarget d (seq n : C(UnitCube d, ℝ))
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ by
    dsimp [V]
    split_ifs
    · exact isOpen_univ
    · exact isOpen_approxTarget hd _
  have hV_dense : ∀ n, Dense (V n) := fun n ↦ by
    dsimp [V]
    split_ifs with h0
    · exact dense_univ
    · exact dense_approxTarget hd h0
  have hinter_dense : Dense (⋂ n : ℕ, V n) := dense_iInter_of_isOpen_nat hV_open hV_dense
  obtain ⟨ψ, hψ_mem⟩ := hinter_dense.nonempty
  refine ⟨ψ.1, ψ.2, fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · refine ⟨0, by simp, ?_⟩
    have hev : evalOuterSum (0 : ℝ →ᵇ ℝ) ψ.1 = 0 := by
      ext x
      simp [evalOuterSum]
    simp [hev]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let θ : ℝ := contractionRatio d
  let θ' : ℝ := (8 * (d : ℝ) + 3) / (8 * (d : ℝ) + 4)
  have hθ_lt : θ < θ' := by
    dsimp [θ, θ']
    unfold contractionRatio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let δ : ℝ := ((θ' - θ) / 2) * ‖f‖
  have hδ_pos : 0 < δ := mul_pos (div_pos (sub_pos.mpr hθ_lt) zero_lt_two) hf_pos
  have hδ_lt : δ < ‖f‖ := by
    have hcoeff : (θ' - θ) / 2 < 1 := by
      dsimp [θ, θ']
      unfold contractionRatio
      rw [div_lt_one (by positivity)]
      have : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact (mul_lt_iff_lt_one_left hf_pos).mpr hcoeff
  obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp (hD_dense f) δ hδ_pos
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, dist_zero_right] at hh_dist
    linarith
  obtain ⟨n, hn⟩ := hseq ⟨h, hh_mem⟩
  have hψ_n := Set.mem_iInter.mp hψ_mem n
  have hseq_val : (seq n : C(UnitCube d, ℝ)) = h := congrArg Subtype.val hn
  have hψ_in : ψ ∈ approxTarget d h := by
    dsimp [V] at hψ_n
    rw [hseq_val] at hψ_n
    rwa [ite_eq_right_iff.mpr (fun h0 ↦ (hh_ne h0).elim)] at hψ_n
  obtain ⟨g, hg_norm, hg_err⟩ := hψ_in
  have hh_norm : ‖h‖ ≤ ‖f‖ + δ := by
    calc
      ‖h‖ = ‖f - (f - h)‖ := by ring_nf
      _ ≤ ‖f‖ + ‖f - h‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + δ := by
        gcongr
        simpa [dist_eq_norm] using hh_dist.le
  refine ⟨g, ?_, ?_⟩
  · calc
      ‖g‖ ≤ ‖h‖ / (2 * (d : ℝ) + 1) := hg_norm
      _ ≤ (‖f‖ + δ) / (2 * (d : ℝ) + 1) :=
        div_le_div_of_nonneg_right hh_norm (by positivity)
      _ ≤ (2 * ‖f‖) / (2 * (d : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hθ_le : θ ≤ 1 := (contractionRatio_lt_one d).le
    have hθ_nonneg : 0 ≤ θ := (contractionRatio_pos d).le
    calc
      ‖f - evalOuterSum g ψ.1‖
          = ‖(f - h) + (h - evalOuterSum g ψ.1)‖ := by ring_nf
      _ ≤ ‖f - h‖ + ‖h - evalOuterSum g ψ.1‖ := norm_add_le _ _
      _ ≤ δ + θ * ‖h‖ := add_le_add (by simpa [dist_eq_norm] using hh_dist.le) hg_err.le
      _ ≤ δ + θ * (‖f‖ + δ) := by gcongr
      _ = θ * ‖f‖ + (1 + θ) * δ := by ring
      _ ≤ θ * ‖f‖ + 2 * δ := by
        gcongr
        linarith
      _ = θ' * ‖f‖ := by dsimp [δ]; ring

end BaireProof

/-! ### 2. Universal Kolmogorov Superposition on `[0, 1]^d` -/

/-- **Monotone universal Kolmogorov–Arnold–Lorentz–Kahane superposition theorem on `[0, 1]^d`**:
for every dimension `d : ℕ`, there exist `2 * d + 1` families of continuous monotone inner
functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
`f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` is represented exactly on `[0, 1]^d` as
`f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ))` for a single continuous outer
function `φ : C(ℝ, ℝ)`. -/
theorem exists_kolmogorov_superposition_unitCube_monotone (d : ℕ) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      (∀ i q, Monotone (ψ i q)) ∧
      ∀ f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : Fin d → Set.Icc (0 : ℝ) 1,
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ q ↦ Fin.elim0 q, fun _ q ↦ Fin.elim0 q, fun f ↦ ?_⟩
    let x₀ : Fin 0 → Set.Icc (0 : ℝ) 1 := fun q ↦ Fin.elim0 q
    refine ⟨ContinuousMap.const ℝ (f x₀), fun x ↦ ?_⟩
    have hx : x = x₀ := funext fun q ↦ Fin.elim0 q
    simp [hx]
  obtain ⟨ψ₀, hψ₀_mono, hstep⟩ := exists_universal_monoUnit hd
  let ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ) :=
    fun i q ↦ ContinuousMap.IccExtend zero_le_one (ψ₀ i q).toContinuousMap
  have hψ_mono : ∀ i q, Monotone (ψ i q) := fun i q _ _ hst ↦
    (hψ₀_mono i q).1 (Set.monotone_projIcc zero_le_one hst)
  refine ⟨ψ, hψ_mono, fun f ↦ ?_⟩
  let θ' : ℝ := (8 * (d : ℝ) + 3) / (8 * (d : ℝ) + 4)
  have hθ'_nonneg : 0 ≤ θ' := by positivity
  have hθ'_lt : θ' < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  choose stepG hstepG_norm hstepG_err using hstep
  let res : ℕ → C(UnitCube d, ℝ) :=
    Nat.rec f fun _ r ↦ r - evalOuterSum (stepG r) ψ₀
  let g : ℕ → (ℝ →ᵇ ℝ) := fun n ↦ stepG (res n)
  have hres_norm : ∀ n : ℕ, ‖res n‖ ≤ θ' ^ n * ‖f‖ := by
    intro n
    induction n with
    | zero => simp [res]
    | succ n ih =>
      calc
        ‖res (n + 1)‖ = ‖res n - evalOuterSum (g n) ψ₀‖ := rfl
        _ ≤ θ' * ‖res n‖ := hstepG_err (res n)
        _ ≤ θ' * (θ' ^ n * ‖f‖) := mul_le_mul_of_nonneg_left ih hθ'_nonneg
        _ = θ' ^ (n + 1) * ‖f‖ := by rw [pow_succ']; ring
  have hg_norm : ∀ n : ℕ, ‖g n‖ ≤ (2 * ‖f‖ / (2 * (d : ℝ) + 1)) * θ' ^ n := by
    intro n
    calc
      ‖g n‖ = ‖stepG (res n)‖ := rfl
      _ ≤ 2 * ‖res n‖ / (2 * (d : ℝ) + 1) := hstepG_norm (res n)
      _ ≤ 2 * (θ' ^ n * ‖f‖) / (2 * (d : ℝ) + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hres_norm n) zero_le_two)
          (by positivity)
      _ = (2 * ‖f‖ / (2 * (d : ℝ) + 1)) * θ' ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ (2 * ‖f‖ / (2 * (d : ℝ) + 1)) * θ' ^ n) :=
    (summable_geometric_of_lt_one hθ'_nonneg hθ'_lt).mul_left _
  have hg_summable : Summable g := Summable.of_norm_bounded hgeom hg_norm
  let φB : ℝ →ᵇ ℝ := ∑' n : ℕ, g n
  refine ⟨φB.toContinuousMap, fun x ↦ ?_⟩
  have hψ_eval : ∀ i q, ψ i q (x q : ℝ) = ψ₀ i q (x q) := by
    intro i q
    exact Set.IccExtend_val (f := (ψ₀ i q).toContinuousMap) zero_le_one (x q)
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ∑ i : Fin (2 * d + 1), g n (∑ q : Fin d, ψ₀ i q (x q)) =
        f x - res N x := by
    intro N
    induction N with
    | zero => simp [res]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hres_succ : res (N + 1) x = res N x - evalOuterSum (g N) ψ₀ x := rfl
      have heval_eq : evalOuterSum (g N) ψ₀ x =
          ∑ i : Fin (2 * d + 1), g N (∑ q : Fin d, ψ₀ i q (x q)) := rfl
      linarith
  have htend_eval : ∀ y : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n y) Filter.atTop (𝓝 (φB y)) := by
    intro y
    have hsum : HasSum (fun n : ℕ ↦ g n y) (φB y) :=
      hasSum_apply hg_summable.hasSum y
    exact hsum.tendsto_sum_nat
  have htend_sum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ∑ i : Fin (2 * d + 1), g n (∑ q : Fin d, ψ₀ i q (x q)))
      Filter.atTop (𝓝 (∑ i : Fin (2 * d + 1), φB (∑ q : Fin d, ψ₀ i q (x q)))) := by
    have hswap : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ∑ i : Fin (2 * d + 1), g n (∑ q : Fin d, ψ₀ i q (x q)) =
          ∑ i : Fin (2 * d + 1), ∑ n ∈ Finset.range N, g n (∑ q : Fin d, ψ₀ i q (x q)) :=
      fun N ↦ Finset.sum_comm
    simp_rw [hswap]
    exact tendsto_finsetSum _ fun i _ ↦ htend_eval _
  have htend_res : Filter.Tendsto (fun N : ℕ ↦ f x - res N x) Filter.atTop (𝓝 (f x)) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ ‖res N‖) Filter.atTop (𝓝 0) := by
      have hpow : Filter.Tendsto (fun N : ℕ ↦ θ' ^ N * ‖f‖) Filter.atTop (𝓝 (0 * ‖f‖)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ'_nonneg hθ'_lt).mul_const ‖f‖
      rw [zero_mul] at hpow
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun N ↦ norm_nonneg _) hres_norm
    have hres0 : Filter.Tendsto (fun N : ℕ ↦ res N x) Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun N ↦ norm_nonneg _) (fun N ↦ ContinuousMap.norm_coe_le_norm (res N) x)
    simpa using tendsto_const_nhds.sub hres0
  have htend_partial : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ∑ i : Fin (2 * d + 1), g n (∑ q : Fin d, ψ₀ i q (x q)))
      Filter.atTop (𝓝 (f x)) := by
    simpa [hpartial] using htend_res
  have heq := tendsto_nhds_unique htend_partial htend_sum
  simpa [hψ_eval] using heq

/-- **Universal Kolmogorov–Arnold–Lorentz–Kahane superposition theorem on `[0, 1]^d`**:
for every dimension `d : ℕ`, there exist `2 * d + 1` families of continuous inner functions
`ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
`f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` is represented exactly on `[0, 1]^d` as
`f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ))` for a single continuous outer
function `φ : C(ℝ, ℝ)`. -/
theorem exists_kolmogorov_superposition_unitCube (d : ℕ) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      ∀ f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : Fin d → Set.Icc (0 : ℝ) 1,
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ, _, hψ⟩ := exists_kolmogorov_superposition_unitCube_monotone d
  exact ⟨ψ, hψ⟩

/-! ### 3. General Compact-Box Extensions -/

/-- **Kolmogorov superposition on an arbitrary compact box with shared outer function**:
given `a b : Fin d → ℝ` with `a q ≤ b q` for all `q`, there exist universal inner functions
`ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function on
`∏ q, Set.Icc (a q) (b q)` admits a single continuous outer function `φ : C(ℝ, ℝ)` with
`f x = ∑ i, φ (∑ q, ψ i q (x q : ℝ))`. -/
theorem exists_kolmogorov_superposition_piIcc_common_outer {d : ℕ}
    (a b : Fin d → ℝ) (hab : ∀ q, a q ≤ b q) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      ∀ f : C((q : Fin d) → Set.Icc (a q) (b q), ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : (q : Fin d) → Set.Icc (a q) (b q),
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_kolmogorov_superposition_unitCube d
  let toUnit : Fin d → C(ℝ, ℝ) := fun q ↦
    if _ : a q < b q then ⟨fun t ↦ (t - a q) / (b q - a q), by fun_prop⟩
    else 0
  let fromUnit : ∀ q : Fin d, C(Set.Icc (0 : ℝ) 1, Set.Icc (a q) (b q)) := fun q ↦
    ⟨fun s ↦ ⟨a q + (b q - a q) * (s : ℝ), by
      have hs := s.2
      have hba : 0 ≤ b q - a q := sub_nonneg.mpr (hab q)
      constructor
      · linarith [mul_nonneg hba hs.1]
      · have hle : (b q - a q) * (s : ℝ) ≤ b q - a q := by
          simpa using mul_le_mul_of_nonneg_left hs.2 hba
        linarith⟩,
      by fun_prop⟩
  refine ⟨fun i q ↦ (ψ₀ i q).comp (toUnit q), fun f ↦ ?_⟩
  let F : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u ↦ f (fun q ↦ fromUnit q (u q)), by
      refine f.continuous.comp (continuous_pi fun q ↦ ?_)
      exact (fromUnit q).continuous.comp (continuous_apply q)⟩
  obtain ⟨φ, hφ⟩ := hψ₀ F
  refine ⟨φ, fun x ↦ ?_⟩
  have htoUnit_mem : ∀ q : Fin d, toUnit q (x q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro q
    have hx := (x q).2
    dsimp [toUnit]
    split_ifs with hlt
    · have hba : 0 < b q - a q := sub_pos.mpr hlt
      exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        div_le_one_of_le₀ (sub_le_sub_right hx.2 _) hba.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let u : Fin d → Set.Icc (0 : ℝ) 1 := fun q ↦ ⟨toUnit q (x q : ℝ), htoUnit_mem q⟩
  have hinv : (fun q ↦ fromUnit q (u q)) = x := by
    ext q
    change a q + (b q - a q) * toUnit q (x q : ℝ) = (x q : ℝ)
    dsimp [toUnit]
    split_ifs with hlt
    · simp only [ContinuousMap.coe_mk]
      have hba : b q - a q ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hba]
      ring
    · simp only [ContinuousMap.coe_zero, Pi.zero_apply]
      have heq : a q = b q := le_antisymm (hab q) (not_lt.mp hlt)
      have hx := (x q).2
      linarith [hx.1, hx.2]
  have hFx : F u = f x := congrArg f hinv
  simpa [F, u, ← hFx] using hφ u

/-- **Kolmogorov superposition on an arbitrary compact box**: every continuous function `f` on
`(q : Fin d) → Set.Icc (a q) (b q)` admits continuous functions `φ i` and `ψ i q` with
`f x = ∑ i, φ i (∑ q, ψ i q (x q : ℝ))`. -/
theorem exists_kolmogorov_superposition_piIcc {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ q, a q ≤ b q) (f : C((q : Fin d) → Set.Icc (a q) (b q), ℝ)) :
    ∃ (φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)),
      ∀ x : (q : Fin d) → Set.Icc (a q) (b q),
        f x = ∑ i : Fin (2 * d + 1), φ i (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ, hψ⟩ := exists_kolmogorov_superposition_piIcc_common_outer a b hab
  obtain ⟨φ, hφ⟩ := hψ f
  exact ⟨fun _ ↦ φ, ψ, hφ⟩

/-- **Unbundled `ContinuousOn` Kolmogorov superposition on a compact box**: every function `f`
continuous on `Set.univ.pi (fun q ↦ Set.Icc (a q) (b q))` admits a single continuous outer
function `φ : C(ℝ, ℝ)` and continuous inner functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)`
such that `f x = ∑ i, φ (∑ q, ψ i q (x q))` on the box. -/
theorem exists_kolmogorov_superposition_pi_Icc_fun {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ q, a q ≤ b q) {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.univ.pi fun q ↦ Set.Icc (a q) (b q))) :
    ∃ (φ : C(ℝ, ℝ)) (ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)),
      ∀ x ∈ Set.univ.pi (fun q ↦ Set.Icc (a q) (b q)),
        f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q)) := by
  let embed : ((q : Fin d) → Set.Icc (a q) (b q)) → (Fin d → ℝ) := fun x q ↦ (x q : ℝ)
  have hembed_cont : Continuous embed :=
    continuous_pi fun q ↦ continuous_subtype_val.comp (continuous_apply q)
  have hembed_mem : ∀ x, embed x ∈ Set.univ.pi (fun q ↦ Set.Icc (a q) (b q)) :=
    fun x q _ ↦ (x q).2
  let fC : C((q : Fin d) → Set.Icc (a q) (b q), ℝ) :=
    ⟨f ∘ embed, hf.comp_continuous hembed_cont hembed_mem⟩
  obtain ⟨ψ, hψ⟩ := exists_kolmogorov_superposition_piIcc_common_outer a b hab
  obtain ⟨φ, hφ⟩ := hψ fC
  refine ⟨φ, ψ, fun x hx ↦ ?_⟩
  let x' : (q : Fin d) → Set.Icc (a q) (b q) := fun q ↦ ⟨x q, hx q (Set.mem_univ q)⟩
  have hfx : fC x' = f x := rfl
  simpa [x', hfx] using hφ x'

/-! ### 4. Sharpness / Non-Representability Lower Bound for a Single Outer Term -/

/-- **Single-outer-term non-representability lower bound**: for any `d ≥ 2`, any single outer
function `φ : C(ℝ, ℝ)`, and any inner functions `ψ : Fin d → C(ℝ, ℝ)`, there exists a point
`x` in `[0, 1]^d` where
`|φ (∑ q, ψ q (x q : ℝ)) - ((x ⟨0, _⟩ : ℝ) - 1 / 2) * ((x ⟨1, _⟩ : ℝ) - 1 / 2)|`
is at least `1 / 8`. -/
theorem sup_abs_sum_single_outer_sub_bilinear_ge {d : ℕ} (hd : 2 ≤ d)
    (φ : C(ℝ, ℝ)) (ψ : Fin d → C(ℝ, ℝ)) :
    ∃ x : Fin d → Set.Icc (0 : ℝ) 1,
      (1 / 8 : ℝ) ≤ |φ (∑ q : Fin d, ψ q (x q : ℝ)) -
        ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2)| := by
  by_contra hneg
  push Not at hneg
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let mkPt (u v : Set.Icc (0 : ℝ) 1) : Fin d → Set.Icc (0 : ℝ) 1 :=
    fun q ↦ if q = i0 then u else if q = i1 then v else z0
  have hmk0 (u v : Set.Icc (0 : ℝ) 1) : mkPt u v i0 = u := by simp [mkPt]
  have hmk1 (u v : Set.Icc (0 : ℝ) 1) : mkPt u v i1 = v := by simp [mkPt, hi01.symm]
  let rest : ℝ := ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q 0
  let S (u v : ℝ) : ℝ := ψ i0 u + ψ i1 v + rest
  have hS_eq : ∀ u v : Set.Icc (0 : ℝ) 1,
      ∑ q : Fin d, ψ q (mkPt u v q : ℝ) = S (u : ℝ) (v : ℝ) := by
    intro u v
    have h1 : ∑ q : Fin d, ψ q (mkPt u v q : ℝ) =
        ψ i0 (u : ℝ) + ∑ q ∈ Finset.univ.erase i0, ψ q (mkPt u v q : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun q ↦ ψ q (mkPt u v q : ℝ)) (Finset.mem_univ i0),
        hmk0]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    have h2 : ∑ q ∈ Finset.univ.erase i0, ψ q (mkPt u v q : ℝ) =
        ψ i1 (v : ℝ) + ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q (mkPt u v q : ℝ) := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i0)
        (fun q ↦ ψ q (mkPt u v q : ℝ)) hi1_mem, hmk1]
    have h3 : ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q (mkPt u v q : ℝ) = rest := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q ≠ i1 := (Finset.mem_erase.mp hq).1
      have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [mkPt, hq0, hq1, z0]
    rw [h1, h2, h3]
    dsimp [S]
    ring
  have h00 := hneg (mkPt z0 z0)
  have h11 := hneg (mkPt z1 z1)
  have h10 := hneg (mkPt z1 z0)
  have h01 := hneg (mkPt z0 z1)
  rw [hS_eq, hmk0, hmk1] at h00 h11 h10 h01
  change |φ (S 0 0) - (0 - 1 / 2) * (0 - 1 / 2)| < 1 / 8 at h00
  change |φ (S 1 1) - (1 - 1 / 2) * (1 - 1 / 2)| < 1 / 8 at h11
  change |φ (S 1 0) - (1 - 1 / 2) * (0 - 1 / 2)| < 1 / 8 at h10
  change |φ (S 0 1) - (0 - 1 / 2) * (1 - 1 / 2)| < 1 / 8 at h01
  rw [abs_lt] at h00 h11 h10 h01
  let a : ℝ := S 0 0
  let b : ℝ := S 1 1
  let c : ℝ := S 1 0
  let e : ℝ := S 0 1
  have hsum : a + b = c + e := by dsimp [a, b, c, e, S]; ring
  have hdiag_cont : ContinuousOn (fun t : ℝ ↦ S t t) (Set.uIcc 0 1) :=
    ((ψ i0).continuous.add (ψ i1).continuous |>.add continuous_const).continuousOn
  have hanti_cont : ContinuousOn (fun t : ℝ ↦ S (1 - t) t) (Set.uIcc 0 1) :=
    ((((ψ i0).continuous.comp (continuous_const.sub continuous_id)).add
      (ψ i1).continuous).add continuous_const).continuousOn
  have hdiag_ivt : ∀ y ∈ Set.uIcc a b, ∃ t ∈ Set.Icc (0 : ℝ) 1, S t t = y := by
    intro y hy
    have himg : Set.uIcc (S 0 0) (S 1 1) ⊆ (fun t : ℝ ↦ S t t) '' Set.uIcc 0 1 :=
      intermediate_value_uIcc hdiag_cont
    obtain ⟨t, ht, hSt⟩ := himg hy
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨t, ht, hSt⟩
  have hanti_ivt : ∀ y ∈ Set.uIcc c e, ∃ t ∈ Set.Icc (0 : ℝ) 1, S (1 - t) t = y := by
    intro y hy
    have himg : Set.uIcc (S (1 - 0) 0) (S (1 - 1) 1) ⊆
        (fun t : ℝ ↦ S (1 - t) t) '' Set.uIcc 0 1 :=
      intermediate_value_uIcc hanti_cont
    have hy' : y ∈ Set.uIcc (S (1 - 0) 0) (S (1 - 1) 1) := by
      simpa [c, e] using hy
    obtain ⟨t, ht, hSt⟩ := himg hy'
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨t, ht, hSt⟩
  have hcases : c ∈ Set.uIcc a b ∨ e ∈ Set.uIcc a b ∨ a ∈ Set.uIcc c e := by
    by_contra hnone
    simp only [not_or, Set.mem_uIcc, not_and_or, not_le] at hnone
    have hout : ∀ {u v w : ℝ}, (u < v ∨ w < u) ∧ (u < w ∨ v < u) →
        (u < v ∧ u < w) ∨ (v < u ∧ w < u) := by
      rintro u v w ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · linarith
      · linarith
      · exact Or.inr ⟨h2, h1⟩
    rcases hnone with ⟨hc_out, he_out, ha_out⟩
    rcases hout hc_out with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
      rcases hout he_out with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;>
      rcases hout ha_out with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      linarith
  rcases hcases with hc | he | ha
  · obtain ⟨t, ht, hSt⟩ := hdiag_ivt c hc
    have hpt := hneg (mkPt ⟨t, ht⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S t t) - (t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := mul_self_nonneg (t - 1 / 2)
    linarith
  · obtain ⟨t, ht, hSt⟩ := hdiag_ivt e he
    have hpt := hneg (mkPt ⟨t, ht⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S t t) - (t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := mul_self_nonneg (t - 1 / 2)
    linarith
  · obtain ⟨t, ht, hSt⟩ := hanti_ivt a ha
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hpt := hneg (mkPt ⟨1 - t, h1t⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S (1 - t) t) - (1 - t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : (1 - t - 1 / 2) * (t - 1 / 2) ≤ 0 := by
      have hid : (1 - t - 1 / 2) * (t - 1 / 2) = -((t - 1 / 2) * (t - 1 / 2)) := by ring
      rw [hid]
      exact neg_nonpos.mpr (mul_self_nonneg (t - 1 / 2))
    linarith

end KolmogorovSuperposition
