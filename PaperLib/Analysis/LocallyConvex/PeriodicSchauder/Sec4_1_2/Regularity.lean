/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.SchauderBasis
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Regular Schauder Bases, Equicontinuous Coefficient Functionals, and Continuous Norms

Kalton's regularity theory for Schauder bases in locally convex spaces, establishing the
relationship between regularity of a Schauder basis, equicontinuity of its coefficient
functionals, existence of a continuous norm, and non-embeddability of the Fréchet sequence space
`ℕ → 𝕜`, together with explicit Hilbert-space and product-space separation witnesses.

## Main declarations

- `LocallyConvex.HasContinuousNorm`, `LocallyConvex.hasContinuousNorm_def`,
  `LocallyConvex.hasContinuousNorm_iff`: predicate asserting that a topological vector space
  admits a continuous `𝕜`-seminorm with trivial kernel.
- `LocallyConvex.SchauderBasis.isRegular_of_equicontinuous_coord`: equicontinuity of the
  coefficient functionals implies regularity of the Schauder basis.
- `LocallyConvex.SchauderBasis.equicontinuous_coord_of_isRegular_of_barrelledSpace`: in a
  barrelled polynormable space, every regular Schauder basis has equicontinuous coefficient
  functionals.
- `LocallyConvex.SchauderBasis.equicontinuous_coord_of_isRegular_of_mackey`: Kalton §2, Prop. 2.1
  converse — if `E` carries the Mackey topology `τ(E, E')` and `(E', τ(E', E))` is sequentially
  complete, then every regular Schauder basis of `E` has equicontinuous coefficient functionals.
- `LocallyConvex.SchauderBasis.exists_isEquicontinuous_not_equicontinuous_coord_lp_two`: explicit
  rescaled Schauder basis on `ℓ²(ℕ, ℂ)` that is equicontinuous and unconditional, yet neither
  regular nor having equicontinuous coefficient functionals.
- `LocallyConvex.SchauderBasis.hasContinuousNorm_of_isRegular_of_barrelledSpace`,
  `LocallyConvex.SchauderBasis.exists_isRegular_of_hasContinuousNorm`,
  `LocallyConvex.SchauderBasis.exists_isRegular_iff_hasContinuousNorm_of_isFrechetSpace`:
  equivalence between admitting a regular Schauder basis and possessing a continuous norm in
  Fréchet spaces with a Schauder basis.
- `LocallyConvex.not_hasContinuousNorm_nat_pi`,
  `LocallyConvex.not_exists_injective_clm_nat_pi_of_hasContinuousNorm`,
  `LocallyConvex.not_exists_subspace_equiv_nat_pi_of_hasContinuousNorm`,
  `LocallyConvex.SchauderBasis.hasContinuousNorm_and_no_nat_pi_of_isRegular_of_isFrechetSpace`:
  non-existence of a continuous norm on `ℕ → 𝕜` and non-embeddability of `ℕ → 𝕜` into any space
  with a continuous norm (in particular any Fréchet space with a regular Schauder basis).
- `LocallyConvex.SchauderBasis.natPi`, `LocallyConvex.SchauderBasis.isAbsolute_natPi`,
  `LocallyConvex.SchauderBasis.isEquicontinuous_natPi`,
  `LocallyConvex.SchauderBasis.isUnconditional_natPi`,
  `LocallyConvex.SchauderBasis.not_isRegular_natPi`: the canonical coordinate Schauder basis on
  `ℕ → 𝕜`, which is absolute (hence equicontinuous and unconditional) yet not regular.

## Source correspondence

- Manuscript Section `4.1.2` (`Remark 4.1.2.2`, `Remark 4.1.2.3`), citing
  N. J. Kalton, *Normalization properties of Schauder bases*, Proc. London Math. Soc. (3) 22
  (1971), §2 (Proposition 2.1, Theorem 2.3), and
  H. Jarchow, *Locally Convex Spaces*, Part II, Ch. 14 (§14.3, No. 7, Remarks, p. 299).
-/

@[expose] public section

open Bornology Filter Finset Function Set Topology
open scoped BigOperators ComplexOrder NNReal Pointwise

namespace LocallyConvex

/-! ### Continuous norm predicate -/

section ContinuousNorm

variable (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A topological vector space `E` over `𝕜` **has a continuous norm** if there exists a continuous
`𝕜`-seminorm `p` on `E` whose kernel is trivial (`∀ x, p x = 0 → x = 0`). -/
def HasContinuousNorm : Prop :=
  ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ x : E, p x = 0 → x = 0

/-- Definitional unfolding of `LocallyConvex.HasContinuousNorm`. -/
theorem hasContinuousNorm_def :
    HasContinuousNorm 𝕜 E = ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ x : E, p x = 0 → x = 0 := rfl

@[simp, grind =]
theorem hasContinuousNorm_iff :
    HasContinuousNorm 𝕜 E ↔ ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ x : E, p x = 0 → x = 0 := Iff.rfl

end ContinuousNorm

/-! ### Internal equicontinuity helper -/

private lemma equicontinuous_of_forall_norm_le_seminorm {𝕜 E ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {f : ι → E →ₗ[𝕜] 𝕜} {q : Seminorm 𝕜 E} (hq : Continuous q)
    (hle : ∀ (i : ι) (x : E), ‖f i x‖ ≤ q x) :
    Equicontinuous (fun (i : ι) (x : E) ↦ f i x) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hmem : (fun x : E ↦ x - x₀) ⁻¹' q.ball 0 ε ∈ 𝓝 x₀ := by
    have hcont : Continuous fun x : E ↦ x - x₀ := continuous_id.sub continuous_const
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa only [sub_self] using Seminorm.ball_mem_nhds hq hε
  filter_upwards [hmem] with x hx i
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact (hle i (x - x₀)).trans_lt
    (by simpa only [Set.mem_preimage, Seminorm.mem_ball_zero] using hx)

/-! ### Remark 4.1.2.2: equicontinuous coefficient functionals vs regularity -/

namespace SchauderBasis

section EquicontinuousCoord

/-- **Remark 4.1.2.2 (forward direction)**: if the coefficient functionals `{b.coord m}` of a
Schauder basis `b` are equicontinuous, then `b` is regular. -/
theorem isRegular_of_equicontinuous_coord {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {b : SchauderBasis 𝕜 E}
    (heq : Equicontinuous (fun (m : ℕ) (x : E) ↦ b.coord m x)) :
    b.IsRegular := by
  have h0 : ∀ᶠ x : E in 𝓝 0, ∀ m : ℕ, dist (b.coord m 0) (b.coord m x) < (1 : ℝ) / 2 :=
    Metric.equicontinuousAt_iff_right.mp (heq 0) (1 / 2) (by norm_num)
  refine ⟨{x : E | ∀ m : ℕ, dist (b.coord m 0) (b.coord m x) < (1 : ℝ) / 2}, h0, fun m hm ↦ ?_⟩
  have hlt := hm m
  rw [map_zero, b.coord_basis_self, dist_zero_left, norm_one] at hlt
  norm_num at hlt

/-- **Remark 4.1.2.2 (barrelled converse)**: in any barrelled polynormable space, every regular
Schauder basis has equicontinuous coefficient functionals. -/
theorem equicontinuous_coord_of_isRegular_of_barrelledSpace {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsRegular) :
    Equicontinuous (fun (m : ℕ) (x : E) ↦ b.coord m x) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  let p : ℕ → Seminorm 𝕜 E := fun m ↦ (normSeminorm 𝕜 𝕜).comp (b.coord m).toLinearMap
  have hp_cont : ∀ m, Continuous (p m) := fun m ↦ (b.coord m).continuous.norm
  have hp_bdd : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    exact (hb.tendsto_coord_zero u).norm.bddAbove_range
  let q : Seminorm 𝕜 E := ⨆ m, p m
  have hq_cont : Continuous q := by
    have hcont : Continuous (⨆ m, (p m : E → ℝ)) := Seminorm.continuous_iSup p hp_cont hp_bdd
    rwa [← Seminorm.coe_iSup_eq hp_bdd] at hcont
  exact equicontinuous_of_forall_norm_le_seminorm (f := fun m ↦ (b.coord m).toLinearMap)
    hq_cont fun m x ↦ (le_ciSup hp_bdd m) x

/-- **Kalton §2, Proposition 2.1 (Remark 4.1.2.2 full converse)**: if a locally convex space `E`
carries the Mackey topology `τ(E, E')` and the dual Mackey space `(E', τ(E', E))` is sequentially
complete, then every regular Schauder basis of `E` has equicontinuous coefficient functionals. -/
theorem equicontinuous_coord_of_isRegular_of_mackey {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E]
    (hmackey : tE = (topDualPairing 𝕜 E).flip.mackeyTopology)
    (hseq : ∀ u : ℕ → MackeySpace (topDualPairing 𝕜 E),
      (∀ V ∈ 𝓝 (0 : MackeySpace (topDualPairing 𝕜 E)),
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ V) →
      ∃ a, Tendsto u atTop (𝓝 a))
    {b : SchauderBasis 𝕜 E} (hb : b.IsRegular) :
    Equicontinuous (fun (m : ℕ) (x : E) ↦ b.coord m x) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 E := inferInstance
  let B := topDualPairing 𝕜 E
  let M := MackeySpace B
  have hS_bdd : IsVonNBounded 𝕜 (Set.range fun m : ℕ ↦ toMackeySpace B (b.coord m)) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro ψ
    obtain ⟨x, rfl⟩ := mackeyEval_surjective B ψ
    obtain ⟨C, hC⟩ := (hb.tendsto_coord_zero x).norm.bddAbove_range
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact hC (mem_range_self m)
  let K₀ : Set (ℕ → 𝕜) := {a : ℕ → 𝕜 | ∀ s : Finset ℕ, ∑ m ∈ s, ‖a m‖ ≤ 1}
  have hsum_norm : ∀ {a : ℕ → 𝕜}, a ∈ K₀ → Summable (fun m : ℕ ↦ ‖a m‖) :=
    fun ha ↦ summable_of_sum_le (fun _ ↦ norm_nonneg _) ha
  have hconv : ∀ a : ℕ → 𝕜, a ∈ K₀ →
      ∃ ψ : M, Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, a m • toMackeySpace B (b.coord m))
        atTop (𝓝 ψ) := by
    intro a ha
    refine hseq (fun N ↦ ∑ m ∈ Finset.range N, a m • toMackeySpace B (b.coord m)) fun V hV ↦ ?_
    have : PolynormableSpace 𝕜 M := (MackeySpace.withSeminorms B).toPolynormableSpace
    obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 M).mem_iff.mp hV
    obtain ⟨C, hC⟩ := q.isBornivorous_of_continuous hq_cont _ hS_bdd
    let C' : ℝ := max C 0 + 1
    have hC'_pos : 0 < C' := by positivity
    have hq_le : ∀ m : ℕ, q (toMackeySpace B (b.coord m)) ≤ C' := fun m ↦
      (hC (mem_image_of_mem q (mem_range_self m))).trans ((le_max_left C 0).trans (lt_add_one _).le)
    have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ‖a m‖) :=
      (hsum_norm ha).hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy C'⁻¹ (inv_pos.mpr hC'_pos)
    refine ⟨N, fun m hm n hn ↦ hq_sub ?_⟩
    rw [Seminorm.mem_ball_zero]
    have hdiff : ∀ {p r : ℕ}, p ≤ r →
        q ((∑ k ∈ Finset.range r, a k • toMackeySpace B (b.coord k)) -
            ∑ k ∈ Finset.range p, a k • toMackeySpace B (b.coord k)) ≤
          C' * ((∑ k ∈ Finset.range r, ‖a k‖) - ∑ k ∈ Finset.range p, ‖a k‖) := by
      intro p r hpr
      rw [Finset.sum_range_sub_sum_range hpr, Finset.sum_range_sub_sum_range hpr]
      let s := (Finset.range r).filter (fun k ↦ p ≤ k)
      calc q (∑ k ∈ s, a k • toMackeySpace B (b.coord k))
          ≤ ∑ k ∈ s, q (a k • toMackeySpace B (b.coord k)) :=
            Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
        _ = ∑ k ∈ s, ‖a k‖ * q (toMackeySpace B (b.coord k)) :=
            Finset.sum_congr rfl fun k _ ↦ map_smul_eq_mul q _ _
        _ ≤ ∑ k ∈ s, ‖a k‖ * C' :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hq_le k) (norm_nonneg _)
        _ = C' * ∑ k ∈ s, ‖a k‖ := by rw [← Finset.sum_mul, mul_comm]
    rcases le_total m n with hmn | hnm
    · have hdist : (∑ k ∈ Finset.range n, ‖a k‖) - ∑ k ∈ Finset.range m, ‖a k‖ < C'⁻¹ := by
        have := hN n hn m hm
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
      rw [← map_neg_eq_map, neg_sub]
      exact (hdiff hmn).trans_lt
        ((mul_lt_mul_of_pos_left hdist hC'_pos).trans_eq (mul_inv_cancel₀ hC'_pos.ne'))
    · have hdist : (∑ k ∈ Finset.range m, ‖a k‖) - ∑ k ∈ Finset.range n, ‖a k‖ < C'⁻¹ := by
        have := hN m hm n hn
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
      exact (hdiff hnm).trans_lt
        ((mul_lt_mul_of_pos_left hdist hC'_pos).trans_eq (mul_inv_cancel₀ hC'_pos.ne'))
  classical
  let Φ : (ℕ → 𝕜) → StrongDual 𝕜 E := fun a ↦
    if ha : a ∈ K₀ then (toMackeySpace B).symm (Classical.choose (hconv a ha)) else 0
  have hsum_term : ∀ {a : ℕ → 𝕜}, a ∈ K₀ → ∀ x : E, Summable (fun m : ℕ ↦ a m * b.coord m x) := by
    intro a ha x
    obtain ⟨C, hC⟩ := (hb.tendsto_coord_zero x).norm.bddAbove_range
    refine Summable.of_norm_bounded (g := fun m ↦ max C 0 * ‖a m‖)
      ((hsum_norm ha).mul_left (max C 0)) fun m ↦ ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (mem_range_self m)).trans (le_max_left C 0))
      (norm_nonneg _)
  have hΦ_apply : ∀ {a : ℕ → 𝕜}, a ∈ K₀ → ∀ x : E, Φ a x = ∑' m : ℕ, a m * b.coord m x := by
    intro a ha x
    have hψ := Classical.choose_spec (hconv a ha)
    have hev : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, a m * b.coord m x) atTop
        (𝓝 (Φ a x)) := by
      have h1 := ((mackeyEval B x).continuous.tendsto _).comp hψ
      simpa only [Φ, dite_eq_left, ha, Function.comp_def, map_sum, map_smul, mackeyEval_apply,
        toMackeySpace_symm_apply, smul_eq_mul, B, topDualPairing_apply] using h1
    exact tendsto_nhds_unique hev (hsum_term ha x).hasSum.tendsto_sum_nat
  have hK₀_zero : (0 : ℕ → 𝕜) ∈ K₀ := fun s ↦ by simp
  have hK₀_bal : Balanced 𝕜 K₀ := by
    rintro c hc _ ⟨a, ha, rfl⟩ s
    calc ∑ m ∈ s, ‖(c • a) m‖
        = ∑ m ∈ s, ‖c‖ * ‖a m‖ := Finset.sum_congr rfl fun m _ ↦ norm_mul c (a m)
      _ = ‖c‖ * ∑ m ∈ s, ‖a m‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 1 * 1 := mul_le_mul hc (ha s) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hK₀_conv : Convex ℝ K₀ := by
    intro a₁ ha₁ a₂ ha₂ r₁ r₂ hr₁ hr₂ hr s
    calc ∑ m ∈ s, ‖(r₁ • a₁ + r₂ • a₂) m‖
        ≤ ∑ m ∈ s, (‖r₁ • a₁ m‖ + ‖r₂ • a₂ m‖) :=
          Finset.sum_le_sum fun m _ ↦ norm_add_le _ _
      _ = r₁ * (∑ m ∈ s, ‖a₁ m‖) + r₂ * (∑ m ∈ s, ‖a₂ m‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;>
            rw [norm_smul, Real.norm_of_nonneg (by assumption)]
      _ ≤ r₁ * 1 + r₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left (ha₁ s) hr₁)
          (mul_le_mul_of_nonneg_left (ha₂ s) hr₂)
      _ = 1 := by linarith
  have hK₀_compact : IsCompact K₀ := by
    have hclosed : IsClosed K₀ := by
      have hEq : K₀ = ⋂ s : Finset ℕ, {a : ℕ → 𝕜 | ∑ m ∈ s, ‖a m‖ ≤ 1} := by
        ext a; simp [K₀]
      rw [hEq]
      refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
      fun_prop
    refine (isCompact_univ_pi fun _ : ℕ ↦ isCompact_closedBall (0 : 𝕜) 1).of_isClosed_subset
      hclosed fun a ha m _ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [Finset.sum_singleton] using ha {m}
  let K : Set (StrongDual 𝕜 E) := Φ '' K₀
  have hK_disk : B.flip.IsMackeyDisk K := by
    refine ⟨⟨0, hK₀_zero, ContinuousLinearMap.ext fun x ↦ by simp [hΦ_apply hK₀_zero x]⟩,
      ?_, ?_, ?_⟩
    · rintro c hc _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have hca : c • a ∈ K₀ := hK₀_bal c hc (smul_mem_smul_set ha)
      refine ⟨c • a, hca, ContinuousLinearMap.ext fun x ↦ ?_⟩
      rw [hΦ_apply hca x, smul_apply, smul_eq_mul, hΦ_apply ha x, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by simp [mul_assoc]
    · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ r₁ r₂ hr₁ hr₂ hr
      have hcomb : r₁ • a₁ + r₂ • a₂ ∈ K₀ := hK₀_conv ha₁ ha₂ hr₁ hr₂ hr
      refine ⟨r₁ • a₁ + r₂ • a₂, hcomb, ContinuousLinearMap.ext fun x ↦ ?_⟩
      rw [hΦ_apply hcomb x, add_apply, smul_apply, smul_apply, hΦ_apply ha₁ x, hΦ_apply ha₂ x]
      have hsmul1 : r₁ • ∑' m : ℕ, a₁ m * b.coord m x =
          ∑' m : ℕ, (r₁ : 𝕜) * (a₁ m * b.coord m x) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, tsum_mul_left]
      have hsmul2 : r₂ • ∑' m : ℕ, a₂ m * b.coord m x =
          ∑' m : ℕ, (r₂ : 𝕜) * (a₂ m * b.coord m x) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, tsum_mul_left]
      rw [hsmul1, hsmul2,
        ← ((hsum_term ha₁ x).mul_left (r₁ : 𝕜)).tsum_add ((hsum_term ha₂ x).mul_left (r₂ : 𝕜))]
      refine tsum_congr fun m ↦ ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, add_mul, smul_mul_assoc, smul_mul_assoc,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_eq_mul, smul_eq_mul]
    · have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_compact
      let g : K₀ → WeakBilin B.flip.flip := fun a ↦ toWeakBilin B.flip.flip (Φ a.1)
      have hg_cont : Continuous g := by
        refine WeakBilin.continuous_of_continuous_eval B.flip.flip fun x ↦ ?_
        let fN : ℕ → K₀ → 𝕜 := fun N a ↦ ∑ m ∈ Finset.range N, a.1 m * b.coord m x
        let f : K₀ → 𝕜 := fun a ↦ Φ a.1 x
        have hfN_cont : ∀ N : ℕ, Continuous (fN N) := fun N ↦ by
          have h1 : Continuous fun a : ℕ → 𝕜 ↦ ∑ m ∈ Finset.range N, a m * b.coord m x := by
            fun_prop
          exact h1.comp continuous_subtype_val
        have hunif : TendstoUniformly fN f atTop := by
          rw [Metric.tendstoUniformly_iff]
          intro ε hε
          have hzero : Tendsto (fun m : ℕ ↦ ‖b.coord m x‖) atTop (𝓝 0) := by
            simpa only [norm_zero] using (hb.tendsto_coord_zero x).norm
          obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hzero) (ε / 2) (half_pos hε)
          filter_upwards [eventually_ge_atTop N₀] with N hN a
          rw [dist_eq_norm]
          have hlim : Tendsto (fun L : ℕ ↦ ‖fN L a - fN N a‖) atTop (𝓝 ‖f a - fN N a‖) := by
            have h1 : Tendsto (fun L : ℕ ↦ fN L a) atTop (𝓝 (f a)) := by
              rw [show f a = ∑' m, a.1 m * b.coord m x from hΦ_apply a.2 x]
              exact (hsum_term a.2 x).hasSum.tendsto_sum_nat
            exact (h1.sub tendsto_const_nhds).norm
          have hle : ∀ᶠ L : ℕ in atTop, ‖fN L a - fN N a‖ ≤ ε / 2 := by
            filter_upwards [eventually_ge_atTop N] with L hNL
            change ‖(∑ m ∈ Finset.range L, a.1 m * b.coord m x) -
              ∑ m ∈ Finset.range N, a.1 m * b.coord m x‖ ≤ ε / 2
            rw [Finset.sum_range_sub_sum_range hNL]
            let s := (Finset.range L).filter (fun k ↦ N ≤ k)
            calc ‖∑ m ∈ s, a.1 m * b.coord m x‖
                ≤ ∑ m ∈ s, ‖a.1 m * b.coord m x‖ := norm_sum_le _ _
              _ = ∑ m ∈ s, ‖a.1 m‖ * ‖b.coord m x‖ :=
                  Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
              _ ≤ ∑ m ∈ s, ‖a.1 m‖ * (ε / 2) := by
                  refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  have hm' := hN₀ m (hN.trans (Finset.mem_filter.mp hm).2)
                  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm'
                  exact hm'.le
              _ = (∑ m ∈ s, ‖a.1 m‖) * (ε / 2) := (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (a.2 s) (half_pos hε).le
              _ = ε / 2 := one_mul _
          exact (le_of_tendsto hlim hle).trans_lt (half_lt_self hε)
        exact hunif.continuous (Eventually.of_forall hfN_cont).frequently
      have hrange : Set.range g = toWeakBilin B.flip.flip '' K := by
        ext y
        constructor
        · rintro ⟨⟨a, ha⟩, rfl⟩
          exact ⟨Φ a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨⟨a, ha⟩, rfl⟩
      exact hrange ▸ isCompact_range hg_cont
  have hmem_K : ∀ m : ℕ, b.coord m ∈ K := fun m ↦ by
    have hsingle : Pi.single m (1 : 𝕜) ∈ K₀ := fun s ↦ by
      have hterm : ∀ k ∈ s, ‖Pi.single (M := fun _ : ℕ ↦ 𝕜) m (1 : 𝕜) k‖ =
          if k = m then (1 : ℝ) else 0 := fun k _ ↦ by
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [hkm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    refine ⟨Pi.single m (1 : 𝕜), hsingle, ContinuousLinearMap.ext fun x ↦ ?_⟩
    rw [hΦ_apply hsingle x]
    have hfun : (fun k : ℕ ↦ Pi.single (M := fun _ : ℕ ↦ 𝕜) m (1 : 𝕜) k * b.coord k x) =
        fun k ↦ if k = m then b.coord m x else 0 := funext fun k ↦ by
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    rw [hfun, tsum_ite_eq]
  let p : Seminorm 𝕜 E := B.flip.mackeySeminorm K hK_disk
  have hp_cont : Continuous p := by
    have hcontM : Continuous (MackeySpace.seminormFamily B.flip ⟨K, hK_disk⟩) :=
      (MackeySpace.withSeminorms B.flip).continuous_seminorm ⟨K, hK_disk⟩
    rw [hmackey]
    exact hcontM
  exact equicontinuous_of_forall_norm_le_seminorm (f := fun m ↦ (b.coord m).toLinearMap) hp_cont
    fun m x ↦ B.flip.norm_apply_le_mackeySeminorm hK_disk x (hmem_K m)

/-- **Jarchow §14.3, No. 7, Remarks (p. 299)**: on `ℓ²(ℕ, ℂ)`, rescaling the canonical orthonormal
basis by `(m + 1)⁻¹` produces an equicontinuous, unconditional Schauder basis whose coefficient
functionals are NOT equicontinuous and which is NOT regular. -/
theorem exists_isEquicontinuous_not_equicontinuous_coord_lp_two :
    ∃ b : SchauderBasis ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      b.IsEquicontinuous ∧ b.IsUnconditional ∧
        ¬ Equicontinuous (fun (m : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) ↦ b.coord m x) ∧
        ¬ b.IsRegular := by
  have hp : (2 : ENNReal) ≠ ⊤ := by norm_num
  let u := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) hp
  let b₀ : SchauderBasis ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := u.toSchauderBasis.toLocallyConvex
  let c : ℕ → ℂ := fun m ↦ ((m : ℂ) + 1)⁻¹
  have hc : ∀ m : ℕ, c m ≠ 0 := fun m ↦ inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
  let b : SchauderBasis ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := b₀.rescale c hc
  have hnot_reg : ¬ b.IsRegular := by
    have htend : Tendsto (fun m : ℕ ↦ b m) atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℂ) 2)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ m : ℕ, ‖b m‖ = 1 / ((m : ℝ) + 1) := fun m ↦ by
        simp only [b, b₀, u, rescale_apply, _root_.SchauderBasis.toLocallyConvex_apply,
          UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply]
        rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, norm_inv, one_div]
        congr 1
        have hcoe : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp_rw [hnorm]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    rintro ⟨U, hU, hnot⟩
    obtain ⟨m, hm⟩ := (htend.eventually hU).exists
    exact hnot m hm
  refine ⟨b, b.isEquicontinuous_of_barrelledSpace, fun x ↦ ?_,
    fun heq ↦ hnot_reg (isRegular_of_equicontinuous_coord heq), hnot_reg⟩
  refine ⟨x, ?_⟩
  have hfun : (fun m : ℕ ↦ b.coord m x • b m) = fun m ↦ u.coord m x • u m := funext fun m ↦ by
    simp only [b, b₀, rescale_coord, rescale_apply, smul_apply, smul_eq_mul,
      _root_.SchauderBasis.toLocallyConvex_coord, _root_.SchauderBasis.toLocallyConvex_apply,
      UnconditionalSchauderBasis.coe_toSchauderBasis,
      UnconditionalSchauderBasis.toSchauderBasis_coord]
    rw [smul_smul, mul_comm (c m)⁻¹, mul_assoc, inv_mul_cancel₀ (hc m), mul_one]
  rw [hfun]
  exact u.expansion x

end EquicontinuousCoord

/-! ### Remark 4.1.2.3: regular Schauder bases, continuous norms, and `ℕ → 𝕜` -/

section RegularAndContinuousNorm

/-- **Kalton §2, Theorem 2.3 (forward direction)**: every Hausdorff barrelled polynormable space
(in particular every Fréchet space) admitting a regular Schauder basis possesses a continuous norm.
-/
theorem hasContinuousNorm_of_isRegular_of_barrelledSpace {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsRegular) :
    HasContinuousNorm 𝕜 E := by
  let p : ℕ → Seminorm 𝕜 E := fun m ↦ (normSeminorm 𝕜 𝕜).comp (b.coord m).toLinearMap
  have hp_cont : ∀ m, Continuous (p m) := fun m ↦ (b.coord m).continuous.norm
  have hp_bdd : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    exact (hb.tendsto_coord_zero u).norm.bddAbove_range
  refine ⟨⨆ m, p m, ?_, fun u hu ↦ b.eq_zero_iff_forall_coord_eq_zero.mpr fun m ↦ ?_⟩
  · have hcont : Continuous (⨆ m, (p m : E → ℝ)) := Seminorm.continuous_iSup p hp_cont hp_bdd
    rwa [← Seminorm.coe_iSup_eq hp_bdd] at hcont
  · have hle : ‖b.coord m u‖ ≤ (⨆ k, p k) u := (le_ciSup hp_bdd m) u
    rw [hu] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Kalton §2, Theorem 2.3 (converse rescaling)**: if `E` has a continuous norm `p` and a
Schauder basis `b` over `[RCLike 𝕜]`, then rescaling `b` by `((p (b m) : ℝ) : 𝕜)⁻¹` yields a
regular Schauder basis of `E` with the exact same basic projections. -/
theorem exists_isRegular_of_hasContinuousNorm {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    (hcn : HasContinuousNorm 𝕜 E) (b : SchauderBasis 𝕜 E) :
    ∃ b' : SchauderBasis 𝕜 E, b'.IsRegular ∧ ∀ n : ℕ, b'.proj n = b.proj n := by
  obtain ⟨p, hp_cont, hp_zero⟩ := hcn
  have hp_pos : ∀ m : ℕ, 0 < p (b m) := fun m ↦
    lt_of_le_of_ne (apply_nonneg p _) fun h ↦ b.basis_ne_zero m (hp_zero (b m) h.symm)
  let c : ℕ → 𝕜 := fun m ↦ ((p (b m) : ℝ) : 𝕜)⁻¹
  have hc : ∀ m : ℕ, c m ≠ 0 := fun m ↦
    inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hp_pos m).ne')
  refine ⟨b.rescale c hc, ?_, b.rescale_proj c hc⟩
  refine ⟨p.ball 0 1, Seminorm.ball_mem_nhds hp_cont zero_lt_one, fun m hm ↦ ?_⟩
  rw [Seminorm.mem_ball_zero, rescale_apply, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos (hp_pos m), inv_mul_cancel₀ (hp_pos m).ne'] at hm
  exact lt_irrefl 1 hm

/-- **Kalton §2, Theorem 2.3 (Fréchet equivalence)**: a Fréchet space `E` over `[RCLike 𝕜]`
admitting a Schauder basis has a regular Schauder basis if and only if `E` has a continuous norm.
-/
theorem exists_isRegular_iff_hasContinuousNorm_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    (hb₀ : Nonempty (SchauderBasis 𝕜 E)) :
    (∃ b : SchauderBasis 𝕜 E, b.IsRegular) ↔ HasContinuousNorm 𝕜 E := by
  have := hF.t2Space
  have := hF.barrelledSpace
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  constructor
  · rintro ⟨b, hb⟩
    exact hasContinuousNorm_of_isRegular_of_barrelledSpace hb
  · intro hcn
    obtain ⟨b₀⟩ := hb₀
    obtain ⟨b', hb', _⟩ := exists_isRegular_of_hasContinuousNorm hcn b₀
    exact ⟨b', hb'⟩

end RegularAndContinuousNorm

end SchauderBasis

/-! ### Non-existence of a continuous norm on `ℕ → 𝕜` and non-embeddability -/

section NatPiObstruction

private lemma seminorm_single_eq_zero_of_pi_subset_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : Seminorm 𝕜 (ℕ → 𝕜)} {s : Finset ℕ} {t : ℕ → Set 𝕜}
    (ht0 : ∀ i ∈ s, (0 : 𝕜) ∈ t i)
    (hsub : (s : Set ℕ).pi t ⊆ q.ball 0 1) {m : ℕ} (hm : m ∉ s) :
    q (Pi.single m (1 : 𝕜)) = 0 := by
  by_contra hne
  have hpos : 0 < q (Pi.single m (1 : 𝕜)) := lt_of_le_of_ne (apply_nonneg q _) (Ne.symm hne)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (q (Pi.single m (1 : 𝕜)))⁻¹
  have hmem : c • Pi.single m (1 : 𝕜) ∈ (s : Set ℕ).pi t := fun i hi ↦ by
    have him : i ≠ m := fun h ↦ hm (h ▸ hi)
    simpa only [Pi.smul_apply, Pi.single_eq_of_ne him, smul_zero] using ht0 i hi
  have hlt : q (c • Pi.single m (1 : 𝕜)) < 1 := by
    simpa only [Seminorm.mem_ball_zero] using hsub hmem
  rw [map_smul_eq_mul] at hlt
  have hgt : 1 < ‖c‖ * q (Pi.single m (1 : 𝕜)) := (inv_lt_iff_one_lt_mul₀ hpos).mp hc
  exact (hgt.trans hlt).false

/-- The product Fréchet space `ℕ → 𝕜` does not admit a continuous norm. -/
theorem not_hasContinuousNorm_nat_pi (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ HasContinuousNorm 𝕜 (ℕ → 𝕜) := by
  rintro ⟨p, hp_cont, hp_zero⟩
  have hmem : p.ball 0 1 ∈ 𝓝 (0 : ℕ → 𝕜) := Seminorm.ball_mem_nhds hp_cont zero_lt_one
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI_fin, t, ht, hsub⟩ := hmem
  let s : Finset ℕ := hI_fin.toFinset
  have hs_eq : (s : Set ℕ) = I := hI_fin.coe_toFinset
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  have hp0 : p (Pi.single m (1 : 𝕜)) = 0 :=
    seminorm_single_eq_zero_of_pi_subset_ball
      (fun i hi ↦ mem_of_mem_nhds (ht i)) (hs_eq.symm ▸ hsub) hm
  have hsingle0 := hp_zero (Pi.single m (1 : 𝕜)) hp0
  have h1 : (1 : 𝕜) = 0 := by
    simpa only [Pi.single_eq_same, Pi.zero_apply] using congr_fun hsingle0 m
  exact one_ne_zero h1

/-- If `E` admits a continuous norm, there is no injective continuous `𝕜`-linear map
`T : (ℕ → 𝕜) →L[𝕜] E`. -/
theorem not_exists_injective_clm_nat_pi_of_hasContinuousNorm {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (hcn : HasContinuousNorm 𝕜 E) :
    ¬ ∃ T : (ℕ → 𝕜) →L[𝕜] E, Function.Injective T := by
  obtain ⟨p, hp_cont, hp_zero⟩ := hcn
  rintro ⟨T, hT⟩
  refine not_hasContinuousNorm_nat_pi 𝕜 ⟨p.comp T.toLinearMap, hp_cont.comp T.continuous, ?_⟩
  intro x hx
  exact hT ((hp_zero (T x) hx).trans (map_zero T).symm)

/-- If `E` admits a continuous norm, no linear subspace `H : Submodule 𝕜 E` is linearly and
topologically isomorphic to `ℕ → 𝕜`. -/
theorem not_exists_subspace_equiv_nat_pi_of_hasContinuousNorm {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (hcn : HasContinuousNorm 𝕜 E) :
    ¬ ∃ H : Submodule 𝕜 E, Nonempty (H ≃L[𝕜] (ℕ → 𝕜)) := by
  rintro ⟨H, ⟨e⟩⟩
  let ιH : H →L[𝕜] E := ⟨H.subtype, continuous_subtype_val⟩
  exact not_exists_injective_clm_nat_pi_of_hasContinuousNorm hcn
    ⟨ιH.comp e.symm.toContinuousLinearMap, Subtype.val_injective.comp e.symm.injective⟩

end NatPiObstruction

namespace SchauderBasis

/-- **Remark 4.1.2.3 (combined Fréchet obstruction)**: if a Fréchet space `E` has a regular
Schauder basis, then `E` admits a continuous norm, admits no injective continuous linear map from
`ℕ → 𝕜`, and contains no subspace linearly and topologically isomorphic to `ℕ → 𝕜`. -/
theorem hasContinuousNorm_and_no_nat_pi_of_isRegular_of_isFrechetSpace {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [hF : IsFrechetSpace 𝕜 E] {b : SchauderBasis 𝕜 E} (hb : b.IsRegular) :
    HasContinuousNorm 𝕜 E ∧
      (¬ ∃ T : (ℕ → 𝕜) →L[𝕜] E, Function.Injective T) ∧
      (¬ ∃ H : Submodule 𝕜 E, Nonempty (H ≃L[𝕜] (ℕ → 𝕜))) := by
  have := hF.t2Space
  have := hF.barrelledSpace
  have hcn : HasContinuousNorm 𝕜 E := hasContinuousNorm_of_isRegular_of_barrelledSpace hb
  exact ⟨hcn,
    not_exists_injective_clm_nat_pi_of_hasContinuousNorm hcn,
    not_exists_subspace_equiv_nat_pi_of_hasContinuousNorm hcn⟩

/-! ### Concrete witness on `ℕ → 𝕜` -/

section NatPiWitness

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The canonical coordinate Schauder basis `{e_m}` on the product space `ℕ → 𝕜`. -/
def natPi : SchauderBasis 𝕜 (ℕ → 𝕜) where
  basis m := Pi.single m (1 : 𝕜)
  coord m := ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) m
  ortho i j := by
    change Pi.single (M := fun _ : ℕ ↦ 𝕜) j (1 : 𝕜) i = if i = j then 1 else 0
    simp [Pi.single_apply]
  expansion u := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    have hterm : ∀ m ∈ Finset.range N, (u m • Pi.single (M := fun _ : ℕ ↦ 𝕜) m (1 : 𝕜)) k =
        if m = k then u k else 0 := fun m _ ↦ by
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk]
    symm
    simp only [Finset.sum_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hN)]

@[simp, grind =]
theorem natPi_apply (m : ℕ) : natPi 𝕜 m = Pi.single m (1 : 𝕜) := rfl

@[simp, grind =]
theorem natPi_coord (m : ℕ) :
    (natPi 𝕜).coord m = ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) m := rfl

/-- The canonical Schauder basis `natPi 𝕜` on `ℕ → 𝕜` is absolute. -/
theorem isAbsolute_natPi : (natPi 𝕜).IsAbsolute := by
  intro q hq
  have hmem : q.ball 0 1 ∈ 𝓝 (0 : ℕ → 𝕜) := Seminorm.ball_mem_nhds hq zero_lt_one
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI_fin, t, ht, hsub⟩ := hmem
  let s : Finset ℕ := hI_fin.toFinset
  have hs_eq : (s : Set ℕ) = I := hI_fin.coe_toFinset
  have hq0 : ∀ m : ℕ, m ∉ s → q (Pi.single m (1 : 𝕜)) = 0 := fun m hm ↦
    seminorm_single_eq_zero_of_pi_subset_ball
      (fun i hi ↦ mem_of_mem_nhds (ht i)) (hs_eq.symm ▸ hsub) hm
  let q' : Seminorm 𝕜 (ℕ → 𝕜) :=
    Seminorm.ofSMulLE (fun u ↦ ∑ m ∈ s, q (Pi.single m (1 : 𝕜)) * ‖u m‖)
      (by simp)
      (fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦ by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le (u m) (v m)) (apply_nonneg q _))
      (fun c u ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ ↦ by
          rw [Pi.smul_apply, norm_smul, mul_left_comm])
  have hq'_cont : Continuous q' := by
    change Continuous fun u : ℕ → 𝕜 ↦ ∑ m ∈ s, q (Pi.single m (1 : 𝕜)) * ‖u m‖
    fun_prop
  refine ⟨q', hq'_cont, fun u ↦ ?_⟩
  have hzero : ∀ m : ℕ, m ∉ s → q ((natPi 𝕜).coord m u • natPi 𝕜 m) = 0 := fun m hm ↦ by
    rw [map_smul_eq_mul, natPi_apply, hq0 m hm, mul_zero]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hq'_val : q' u = ∑ m ∈ s, q ((natPi 𝕜).coord m u • natPi 𝕜 m) := by
    change ∑ m ∈ s, q (Pi.single m (1 : 𝕜)) * ‖u m‖ = _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul_eq_mul, natPi_apply, natPi_coord, ContinuousLinearMap.proj_apply, mul_comm]
  exact hq'_val.ge

/-- The canonical Schauder basis `natPi 𝕜` on `ℕ → 𝕜` is equicontinuous. -/
theorem isEquicontinuous_natPi : (natPi 𝕜).IsEquicontinuous :=
  (isAbsolute_natPi 𝕜).isEquicontinuous

/-- The canonical Schauder basis `natPi 𝕜` on `ℕ → 𝕜` is unconditional. -/
theorem isUnconditional_natPi : (natPi 𝕜).IsUnconditional :=
  (isAbsolute_natPi 𝕜).isUnconditional

/-- The canonical Schauder basis `natPi 𝕜` on `ℕ → 𝕜` is NOT regular (its basis vectors converge
to `0` in the product topology). -/
theorem not_isRegular_natPi : ¬ (natPi 𝕜).IsRegular := by
  have htend : Tendsto (fun m : ℕ ↦ natPi 𝕜 m) atTop (𝓝 (0 : ℕ → 𝕜)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    exact (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ 𝕜) (ne_of_lt hm) (1 : 𝕜)).symm
  rintro ⟨U, hU, hnot⟩
  obtain ⟨m, hm⟩ := (htend.eventually hU).exists
  exact hnot m hm

/-- Concrete witness on `ℕ → ℂ`: `natPi ℂ` is an absolute (hence equicontinuous and unconditional)
Schauder basis of `ℕ → ℂ` that is not regular. -/
theorem natPi_complex_witness :
    (natPi ℂ).IsAbsolute ∧ (natPi ℂ).IsEquicontinuous ∧
      (natPi ℂ).IsUnconditional ∧ ¬ (natPi ℂ).IsRegular :=
  ⟨isAbsolute_natPi ℂ, isEquicontinuous_natPi ℂ, isUnconditional_natPi ℂ, not_isRegular_natPi ℂ⟩

end NatPiWitness

end SchauderBasis

end LocallyConvex
