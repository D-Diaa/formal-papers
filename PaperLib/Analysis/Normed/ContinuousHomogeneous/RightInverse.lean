/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.ContinuousHomogeneous.Defs

import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# Bartle–Graves–Müller Continuous Homogeneous Right-Inverse Theorem

Every surjective continuous `ℂ`-linear operator `T : Y₁ →L[ℂ] Y₂` between complex Banach spaces
admits a continuous `ℂ`-homogeneous right inverse `R : PaperLib.ContinuousHomogeneousMap ℂ Y₂ Y₁`
satisfying `PaperLib.ContinuousLinearMap.compHomogeneous T R =
PaperLib.ContinuousHomogeneousMap.id ℂ Y₂`, under standard Lean axioms.

The construction proceeds in three stages:

1. **Unit-sphere partition-of-unity approximate selection**: using Banach's open mapping theorem
   (`ContinuousLinearMap.exists_preimage_norm_le`) and a locally finite continuous partition of
   unity on the paracompact metric sphere `Metric.sphere (0 : Y₂) 1`, radial extension yields a
   continuous `ℝ≥0`-homogeneous map `Φ₁ : Y₂ → Y₁` satisfying `‖Φ₁ y‖ ≤ C * ‖y‖` and
   `‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖`.
2. **Complex circle homogenization**: averaging `θ ↦ e^{-iθ} • Φ₁ (e^{iθ} • y)` over `[0, 2π]`
   upgrades `Φ₁` to a complex continuous homogeneous map
   `Φ : PaperLib.ContinuousHomogeneousMap ℂ Y₂ Y₁` with `‖Φ‖ ≤ C` and
   `‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖`.
3. **Banach-space Neumann residual iteration and perturbation stability**: summing the residual
   series `∑' n, Φ.comp (E.iterComp n)` in the Banach space
   `PaperLib.ContinuousHomogeneousMap ℂ Y₂ Y₁` gives an exact right inverse `R_T` with
   `‖R_T‖ ≤ 2 * C`, and the same Banach-space Neumann iteration yields right inverses `R_S` with
   `‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖)` whenever `‖T - S‖ ≤ α` and `α * ‖R_T‖ < 1`.

## Main definitions

- `PaperLib.ContinuousHomogeneousMap.iterComp`: recursive self-composition iterates of a continuous
  homogeneous self-map.
- `PaperLib.ContinuousHomogeneousMap.fstRightInverseZero`,
  `PaperLib.ContinuousHomogeneousMap.fstRightInverseDiag`: explicit linear right inverses
  `z ↦ (z, 0)` and `z ↦ (z, z)` of `ContinuousLinearMap.fst ℂ ℂ ℂ`.
- `PaperLib.ContinuousLinearMap.fstPerturbed`: perturbed coordinate projection `(z, w) ↦ z - α * w`
  on `ℂ × ℂ`.
- `PaperLib.ContinuousLinearMap.projThreeToTwo`,
  `PaperLib.ContinuousHomogeneousMap.nonlinearRightInverseWitness`: coordinate projection
  `ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ` and explicit nonlinear continuous `ℂ`-homogeneous right inverse built
  from `PaperLib.ContinuousHomogeneousMap.nonlinearPairWitness`.

## Main results

- `PaperLib.ContinuousHomogeneousMap.iterComp_zero`,
  `PaperLib.ContinuousHomogeneousMap.iterComp_succ`,
  `PaperLib.ContinuousHomogeneousMap.iterComp_apply`,
  `PaperLib.ContinuousHomogeneousMap.norm_iterComp_le`: recursive identities and operator-norm
  bounds for `PaperLib.ContinuousHomogeneousMap.iterComp`.
- `PaperLib.ContinuousLinearMap.exists_continuous_posHomogeneous_approx_rightInverse`: unit-sphere
  partition-of-unity approximate right inverse `Φ₁`.
- `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_approx_rightInverse_of_posHomogeneous`:
  complex circle homogenization upgrading `Φ₁` to `PaperLib.ContinuousHomogeneousMap ℂ Y₂ Y₁`.
- `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_of_approx`,
  `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse`,
  `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_apply`:
  Bartle–Graves–Müller continuous homogeneous right-inverse theorem.
- `PaperLib.ContinuousLinearMap.summable_perturbationSeries_rightInverse`,
  `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_of_norm_sub_le`,
  `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_of_lt_inv_norm`,
  `PaperLib.ContinuousLinearMap.surjective_of_norm_sub_le`: quantitative perturbation stability and
  open surjectivity around operators with continuous homogeneous right inverses.
- `PaperLib.ContinuousLinearMap.surjective_fst_complex`,
  `PaperLib.ContinuousLinearMap.ker_fst_complex_ne_bot`,
  `PaperLib.ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_fst`,
  `PaperLib.ContinuousLinearMap.fstPerturbed_rightInverse_series`,
  `PaperLib.ContinuousHomogeneousMap.projThreeToTwo_comp_nonlinearRightInverseWitness`,
  `PaperLib.ContinuousHomogeneousMap.nonlinearRightInverseWitness_notMem_range`,
  `PaperLib.ContinuousHomogeneousMap.norm_nonlinearRightInverseWitness`,
  `PaperLib.ContinuousLinearMap.not_exists_rightInverse_at_inv_norm_boundary`:
  coordinate-projection, nonlinear right-inverse, norm-attainment, and boundary-sharpness
  witnesses.

## References

- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics, Vol. 233, Springer, Cham, 2016, `doi:10.1007/978-3-319-31557-7`.
- R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Trans. Amer. Math. Soc.
  **72** (1952), no. 3, 400–413, `doi:10.1090/s0002-9947-1952-0047910-x`.
- E. Michael, *Continuous selections. I*, Ann. of Math. **63** (1956), no. 2, 361–382,
  `doi:10.2307/1969615`.
- V. Müller, *Spectral Theory of Linear Operators and Spectral Systems in Banach Algebras*,
  Operator Theory: Advances and Applications, Vol. 139, Birkhäuser, Basel, 2003,
  `doi:10.1007/978-3-0348-7788-6`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib

/-! ### Self-Composition Iterates and Banach-Space Neumann Series -/

namespace ContinuousHomogeneousMap

section IterComp

variable {𝕜 X : Type*} [SMul 𝕜 X] [TopologicalSpace X]

/-- Recursive `n`-fold self-composition of a continuous homogeneous self-map `E`, starting from
`ContinuousHomogeneousMap.id 𝕜 X` at `n = 0`. -/
@[expose]
def iterComp (E : ContinuousHomogeneousMap 𝕜 X X) : ℕ → ContinuousHomogeneousMap 𝕜 X X
  | 0 => ContinuousHomogeneousMap.id 𝕜 X
  | n + 1 => E.comp (iterComp E n)

@[simp, grind =]
theorem iterComp_zero (E : ContinuousHomogeneousMap 𝕜 X X) :
    E.iterComp 0 = ContinuousHomogeneousMap.id 𝕜 X :=
  rfl

@[simp, grind =]
theorem iterComp_succ (E : ContinuousHomogeneousMap 𝕜 X X) (n : ℕ) :
    E.iterComp (n + 1) = E.comp (E.iterComp n) :=
  rfl

@[simp, grind =]
theorem iterComp_apply (E : ContinuousHomogeneousMap 𝕜 X X) (n : ℕ) (x : X) :
    E.iterComp (n + 1) x = E (E.iterComp n x) :=
  rfl

end IterComp

section IterCompNormed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Operator-norm power bound `‖E.iterComp n‖ ≤ ‖E‖ ^ n`. -/
theorem norm_iterComp_le (E : ContinuousHomogeneousMap 𝕜 X X) (n : ℕ) :
    ‖E.iterComp n‖ ≤ ‖E‖ ^ n := by
  induction n with
  | zero =>
    rw [iterComp_zero, pow_zero]
    exact norm_id_le
  | succ n ih =>
    rw [iterComp_succ, pow_succ']
    exact (E.opNorm_comp_le (E.iterComp n)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg E))

end IterCompNormed

end ContinuousHomogeneousMap

section NeumannHelper

/-- Banach-space Neumann series helper for right inverses: if `T (G z) = z - E z` for all `z`
and `‖E‖ ≤ q < 1`, then `∑' n, G.comp (E.iterComp n)` converges in `ContinuousHomogeneousMap 𝕜 Y X`
to a right inverse of `T` with operator norm at most `‖G‖ / (1 - q)`. -/
private lemma tsum_iterComp_rightInverse {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (G : ContinuousHomogeneousMap 𝕜 Y X)
    (E : ContinuousHomogeneousMap 𝕜 Y Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE_norm : ‖E‖ ≤ q) (hTG : ∀ z : Y, T (G z) = z - E z) :
    Summable (fun n : ℕ ↦ G.comp (E.iterComp n)) ∧
      ContinuousLinearMap.compHomogeneous T (∑' n : ℕ, G.comp (E.iterComp n)) =
        ContinuousHomogeneousMap.id 𝕜 Y ∧
      ‖∑' n : ℕ, G.comp (E.iterComp n)‖ ≤ ‖G‖ / (1 - q) ∧
      (∀ y : Y, HasSum (fun n : ℕ ↦ G (E.iterComp n y))
        ((∑' n : ℕ, G.comp (E.iterComp n)) y)) := by
  have hiter_norm : ∀ n : ℕ, ‖E.iterComp n‖ ≤ q ^ n := fun n ↦
    (E.norm_iterComp_le n).trans (pow_le_pow_left₀ (norm_nonneg E) hE_norm n)
  have hterm_norm : ∀ n : ℕ, ‖G.comp (E.iterComp n)‖ ≤ ‖G‖ * q ^ n := fun n ↦
    (G.opNorm_comp_le (E.iterComp n)).trans
      (mul_le_mul_of_nonneg_left (hiter_norm n) (norm_nonneg G))
  have hgeom_hasSum : HasSum (fun n : ℕ ↦ ‖G‖ * q ^ n) (‖G‖ / (1 - q)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left ‖G‖
  have hsumm : Summable (fun n : ℕ ↦ G.comp (E.iterComp n)) :=
    Summable.of_norm_bounded hgeom_hasSum.summable hterm_norm
  have hR_norm : ‖∑' n : ℕ, G.comp (E.iterComp n)‖ ≤ ‖G‖ / (1 - q) :=
    tsum_of_norm_bounded hgeom_hasSum hterm_norm
  have hpt : ∀ y : Y, HasSum (fun n : ℕ ↦ G (E.iterComp n y))
      ((∑' n : ℕ, G.comp (E.iterComp n)) y) := by
    intro y
    let eval_y : ContinuousHomogeneousMap 𝕜 Y X →+ X :=
      { toFun := fun H ↦ H y
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact hsumm.hasSum.map eval_y (ContinuousHomogeneousMap.continuous_eval y)
  have hright : ContinuousLinearMap.compHomogeneous T (∑' n : ℕ, G.comp (E.iterComp n)) =
      ContinuousHomogeneousMap.id 𝕜 Y := by
    ext y
    rw [ContinuousLinearMap.compHomogeneous_apply, ContinuousHomogeneousMap.id_apply]
    have hT_hasSum : HasSum (fun n : ℕ ↦ T (G (E.iterComp n y)))
        (T ((∑' n : ℕ, G.comp (E.iterComp n)) y)) :=
      (hpt y).map T.toLinearMap.toAddMonoidHom T.continuous
    have hL₁ : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, T (G (E.iterComp n y)))
        atTop (𝓝 (T ((∑' n : ℕ, G.comp (E.iterComp n)) y))) :=
      hT_hasSum.tendsto_sum_nat
    have hsum_eq : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, T (G (E.iterComp n y)) = y - E.iterComp N y := by
      intro N
      have htele : ∀ n : ℕ, T (G (E.iterComp n y)) = E.iterComp n y - E.iterComp (n + 1) y :=
        fun n ↦ by rw [hTG, ContinuousHomogeneousMap.iterComp_apply]
      simp_rw [htele, Finset.sum_range_sub' (fun n ↦ E.iterComp n y) N,
        ContinuousHomogeneousMap.iterComp_zero, ContinuousHomogeneousMap.id_apply]
    have hE_lim : Tendsto (fun N : ℕ ↦ E.iterComp N y) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [sub_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ((E.iterComp N).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hiter_norm N) (norm_nonneg y))) ?_
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul tendsto_const_nhds
    have hL₂ : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, T (G (E.iterComp n y)))
        atTop (𝓝 y) := by
      simp_rw [hsum_eq]
      simpa only [sub_zero] using tendsto_const_nhds.sub hE_lim
    exact tendsto_nhds_unique hL₁ hL₂
  exact ⟨hsumm, hright, hR_norm, hpt⟩

end NeumannHelper

/-! ### Unit-Sphere Partition-of-Unity Approximate Selection and Circle Homogenization -/

namespace ContinuousLinearMap

section ApproxSelection

variable {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]

/-- **Unit-sphere partition-of-unity approximate selection**: for a surjective continuous
`ℂ`-linear operator `T : Y₁ →L[ℂ] Y₂` between complex Banach spaces, there exist a constant
`C > 0` and a continuous `ℝ≥0`-homogeneous map `Φ₁ : Y₂ → Y₁` satisfying `Φ₁ 0 = 0`,
`‖Φ₁ y‖ ≤ C * ‖y‖`, and `‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖` for all `y : Y₂`. -/
theorem exists_continuous_posHomogeneous_approx_rightInverse
    (T : Y₁ →L[ℂ] Y₂) (hT : Function.Surjective T) :
    ∃ C > (0 : ℝ), ∃ Φ₁ : Y₂ → Y₁,
      Continuous Φ₁ ∧
      Φ₁ 0 = 0 ∧
      (∀ (r : ℝ), 0 ≤ r → ∀ y : Y₂, Φ₁ (r • y) = r • Φ₁ y) ∧
      (∀ y : Y₂, ‖Φ₁ y‖ ≤ C * ‖y‖) ∧
      (∀ y : Y₂, ‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) := by
  obtain ⟨C, hC_pos, hC⟩ := T.exists_preimage_norm_le hT
  classical
  let S : Set Y₂ := Metric.sphere (0 : Y₂) 1
  have hpre : ∀ u : S, ∃ x : Y₁, T x = (u : Y₂) ∧ ‖x‖ ≤ C := by
    intro u
    obtain ⟨x, hx_eq, hx_norm⟩ := hC (u : Y₂)
    have hu_norm : ‖(u : Y₂)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [hu_norm, mul_one] at hx_norm
    exact ⟨x, hx_eq, hx_norm⟩
  choose x hx_eq hx_norm using hpre
  let U : S → Set S := fun u ↦ Metric.ball u (1 / 2)
  have hU_open : ∀ u : S, IsOpen (U u) := fun _ ↦ Metric.isOpen_ball
  have hU_cover : (Set.univ : Set S) ⊆ ⋃ u : S, U u := fun v _ ↦
    mem_iUnion.mpr ⟨v, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cover
  let Φ₀ : S → Y₁ := fun v ↦ ∑ᶠ u : S, (ρ u v : ℝ) • x u
  have hΦ₀_cont : Continuous Φ₀ := ρ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
  have hΦ₀_norm : ∀ v : S, ‖Φ₀ v‖ ≤ C := by
    intro v
    have hsum_eq : Φ₀ v = ∑ u ∈ ρ.finsupport v, ρ u v • x u :=
      (ρ.sum_finsupport_smul_eq_finsum (fun u _ ↦ x u)).symm
    rw [hsum_eq]
    calc
      ‖∑ u ∈ ρ.finsupport v, ρ u v • x u‖
        ≤ ∑ u ∈ ρ.finsupport v, ‖ρ u v • x u‖ := norm_sum_le _ _
      _ = ∑ u ∈ ρ.finsupport v, ρ u v * ‖x u‖ := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg u v)]
      _ ≤ ∑ u ∈ ρ.finsupport v, ρ u v * C := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hx_norm u) (ρ.nonneg u v)
      _ = (∑ u ∈ ρ.finsupport v, ρ u v) * C := (Finset.sum_mul _ _ _).symm
      _ = C := by rw [ρ.sum_finsupport (mem_univ v), one_mul]
  have hΦ₀_approx : ∀ v : S, ‖(v : Y₂) - T (Φ₀ v)‖ ≤ (1 / 2 : ℝ) := by
    intro v
    have hsum_eq : Φ₀ v = ∑ u ∈ ρ.finsupport v, ρ u v • x u :=
      (ρ.sum_finsupport_smul_eq_finsum (fun u _ ↦ x u)).symm
    have hv_sum : (v : Y₂) = ∑ u ∈ ρ.finsupport v, ρ u v • (v : Y₂) := by
      rw [← Finset.sum_smul, ρ.sum_finsupport (mem_univ v), one_smul]
    have hT_sum : T (Φ₀ v) = ∑ u ∈ ρ.finsupport v, ρ u v • (u : Y₂) := by
      rw [hsum_eq, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [T.map_smul_of_tower, hx_eq u]
    have hdiff : (v : Y₂) - T (Φ₀ v) =
        ∑ u ∈ ρ.finsupport v, ρ u v • ((v : Y₂) - (u : Y₂)) := by
      calc
        (v : Y₂) - T (Φ₀ v)
          = (∑ u ∈ ρ.finsupport v, ρ u v • (v : Y₂)) -
              (∑ u ∈ ρ.finsupport v, ρ u v • (u : Y₂)) := by
            nth_rw 1 [hv_sum]
            rw [hT_sum]
        _ = ∑ u ∈ ρ.finsupport v, (ρ u v • (v : Y₂) - ρ u v • (u : Y₂)) :=
          (Finset.sum_sub_distrib _ _).symm
        _ = ∑ u ∈ ρ.finsupport v, ρ u v • ((v : Y₂) - (u : Y₂)) :=
          Finset.sum_congr rfl fun u _ ↦ (smul_sub _ _ _).symm
    rw [hdiff]
    calc
      ‖∑ u ∈ ρ.finsupport v, ρ u v • ((v : Y₂) - (u : Y₂))‖
        ≤ ∑ u ∈ ρ.finsupport v, ‖ρ u v • ((v : Y₂) - (u : Y₂))‖ := norm_sum_le _ _
      _ = ∑ u ∈ ρ.finsupport v, ρ u v * ‖(v : Y₂) - (u : Y₂)‖ := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg u v)]
      _ ≤ ∑ u ∈ ρ.finsupport v, ρ u v * (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (ρ.nonneg u v)
        have hmem : v ∈ U u := hρ_sub u (subset_closure ((ρ.mem_finsupport v).mp hu))
        have hdist : dist (v : Y₂) (u : Y₂) < 1 / 2 := Metric.mem_ball.mp hmem
        rw [dist_eq_norm] at hdist
        exact hdist.le
      _ = (∑ u ∈ ρ.finsupport v, ρ u v) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 2 := by rw [ρ.sum_finsupport (mem_univ v), one_mul]
  have hunit_mem : ∀ {y : Y₂}, y ≠ 0 → ((‖y‖⁻¹ : ℝ) • y) ∈ S := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  let Φ₁ : Y₂ → Y₁ := fun y ↦
    if hy : y = 0 then 0 else ‖y‖ • Φ₀ ⟨(‖y‖⁻¹ : ℝ) • y, hunit_mem hy⟩
  have hΦ₁_zero : Φ₁ 0 = 0 := by simp [Φ₁]
  have hΦ₁_ne : ∀ {y : Y₂} (hy : y ≠ 0),
      Φ₁ y = ‖y‖ • Φ₀ ⟨(‖y‖⁻¹ : ℝ) • y, hunit_mem hy⟩ := fun hy ↦ by
    simp only [Φ₁, hy, ↓reduceDIte]
  have hΦ₁_smul : ∀ (r : ℝ), 0 ≤ r → ∀ y : Y₂, Φ₁ (r • y) = r • Φ₁ y := by
    intro r hr y
    by_cases hr0 : r = 0
    · subst hr0
      simp only [zero_smul, hΦ₁_zero]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      by_cases hy0 : y = 0
      · subst hy0
        simp only [smul_zero, hΦ₁_zero]
      · have hry : r • y ≠ 0 := smul_ne_zero hr0 hy0
        rw [hΦ₁_ne hry, hΦ₁_ne hy0]
        have hdir : (⟨(‖r • y‖⁻¹ : ℝ) • (r • y), hunit_mem hry⟩ : S) =
            ⟨(‖y‖⁻¹ : ℝ) • y, hunit_mem hy0⟩ := by
          ext1
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, smul_smul, mul_inv]
          congr 1
          field_simp [hr0]
        rw [hdir, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, smul_smul]
  have hΦ₁_bound : ∀ y : Y₂, ‖Φ₁ y‖ ≤ C * ‖y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      simp [hΦ₁_zero]
    · rw [hΦ₁_ne hy0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hΦ₀_norm _) (norm_nonneg y)
  have hΦ₁_approx : ∀ y : Y₂, ‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      simp [hΦ₁_zero]
    · let v : S := ⟨(‖y‖⁻¹ : ℝ) • y, hunit_mem hy0⟩
      have hΦ₁_val : Φ₁ y = ‖y‖ • Φ₀ v := hΦ₁_ne hy0
      have hyv : y = ‖y‖ • (v : Y₂) := by
        simp only [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
      rw [hΦ₁_val]
      nth_rw 1 [hyv]
      rw [T.map_smul_of_tower, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg y), mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hΦ₀_approx v) (norm_nonneg y)
  have hΦ₁_cont : Continuous Φ₁ := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ = 0
    · subst hy₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      rw [hΦ₁_zero, dist_zero_right]
      calc
        ‖Φ₁ y‖ ≤ C * ‖y‖ := hΦ₁_bound y
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    · let toSphere : {y : Y₂ // y ≠ 0} → S :=
        fun y ↦ ⟨(‖(y : Y₂)‖⁻¹ : ℝ) • (y : Y₂), hunit_mem y.2⟩
      have htoSphere : Continuous toSphere := Continuous.subtype_mk
        ((continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.2).smul
          continuous_subtype_val) _
      have hrestrict : Continuous ({y : Y₂ | y ≠ 0}.domRestrict Φ₁) := by
        have heq : ({y : Y₂ | y ≠ 0}.domRestrict Φ₁) =
            fun y : {y : Y₂ // y ≠ 0} ↦ ‖(y : Y₂)‖ • Φ₀ (toSphere y) := by
          ext y
          exact hΦ₁_ne y.2
        rw [heq]
        exact continuous_subtype_val.norm.smul (hΦ₀_cont.comp htoSphere)
      exact (continuousOn_iff_continuous_domRestrict.mpr hrestrict).continuousAt
        (isOpen_ne.mem_nhds hy₀)
  exact ⟨C, hC_pos, Φ₁, hΦ₁_cont, hΦ₁_zero, hΦ₁_smul, hΦ₁_bound, hΦ₁_approx⟩

end ApproxSelection

section CircleHomogenization

private lemma inv_two_pi_mul_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f θ‖ ≤ M) :
    ‖((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hbound : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ M * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦
      hM θ (Set.Ioc_subset_Icc_self (Set.uIoc_of_le Real.two_pi_pos.le ▸ hθ))
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖
      ≤ (2 * Real.pi)⁻¹ * (M * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M := by
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
      field_simp [Real.two_pi_pos.ne']

variable {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]

/-- **Complex homogenization by circle averaging**: given `0 ≤ C`, a continuous
`ℝ≥0`-homogeneous map `Φ₁ : Y₂ → Y₁`, and `T : Y₁ →L[ℂ] Y₂` between complex Banach spaces
satisfying `‖Φ₁ y‖ ≤ C * ‖y‖` and `‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖` for all `y : Y₂`,
circle averaging produces `Φ : ContinuousHomogeneousMap ℂ Y₂ Y₁` with `‖Φ‖ ≤ C` and
`‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖` for all `y : Y₂`. -/
theorem exists_continuousHomogeneous_approx_rightInverse_of_posHomogeneous
    (T : Y₁ →L[ℂ] Y₂) {C : ℝ} (hC0 : 0 ≤ C) (Φ₁ : Y₂ → Y₁)
    (hΦ₁_cont : Continuous Φ₁)
    (hΦ₁_smul : ∀ (r : ℝ), 0 ≤ r → ∀ y : Y₂, Φ₁ (r • y) = r • Φ₁ y)
    (hΦ₁_bound : ∀ y : Y₂, ‖Φ₁ y‖ ≤ C * ‖y‖)
    (hΦ₁_approx : ∀ y : Y₂, ‖y - T (Φ₁ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    ∃ Φ : ContinuousHomogeneousMap ℂ Y₂ Y₁,
      ‖Φ‖ ≤ C ∧ ∀ y : Y₂, ‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  let g : Y₂ → ℝ → Y₁ := fun y θ ↦
    Complex.exp (-Complex.I * (θ : ℂ)) • Φ₁ (Complex.exp (Complex.I * (θ : ℂ)) • y)
  let Φ_fun : Y₂ → Y₁ := fun y ↦
    ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), g y θ
  have hnorm_pos : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I θ
  have hnorm_neg : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    have heq : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hg_cont_prod : Continuous (fun p : ℝ × Y₂ ↦ g p.2 p.1) := by
    refine Continuous.smul ?_ (hΦ₁_cont.comp (Continuous.smul ?_ continuous_snd))
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
  have hg_cont : ∀ y : Y₂, Continuous (g y) := fun y ↦
    hg_cont_prod.comp (continuous_id.prodMk continuous_const)
  have hΦ₁_zero : Φ₁ 0 = 0 := by
    have h0 := hΦ₁_smul 0 le_rfl 0
    simpa only [zero_smul] using h0
  have hΦ_cont : Continuous Φ_fun := by
    rw [continuous_iff_continuousAt]
    intro y₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let H : ℝ × Y₂ → ℝ := fun p ↦ dist (g p.2 p.1) (g y₀ p.1)
    have hH_cont : Continuous H :=
      hg_cont_prod.dist (hg_cont_prod.comp (continuous_fst.prodMk continuous_const))
    have hH_open : IsOpen (H ⁻¹' Set.Iio (ε / 2)) := isOpen_Iio.preimage hH_cont
    have hH_sub :
        Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({y₀} : Set Y₂) ⊆ H ⁻¹' Set.Iio (ε / 2) := by
      rintro ⟨θ, y⟩ ⟨_, hy⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp only [Set.mem_preimage, Set.mem_Iio, H, dist_self]
      positivity
    obtain ⟨U, V, _, hVo, hKU, hyV, hUV⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hH_open hH_sub
    have hV_nhds : V ∈ 𝓝 y₀ := hVo.mem_nhds (hyV (Set.mem_singleton y₀))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    have hyV_mem : y ∈ V := hball hy
    have hdiff_eq : Φ_fun y - Φ_fun y₀ =
        ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), (g y θ - g y₀ θ) := by
      simp only [Φ_fun, ← smul_sub]
      rw [intervalIntegral.integral_sub ((hg_cont y).intervalIntegrable _ _)
        ((hg_cont y₀).intervalIntegrable _ _)]
    rw [dist_eq_norm, hdiff_eq]
    refine (inv_two_pi_mul_norm_integral_le fun θ hθ ↦ ?_).trans_lt (half_lt_self hε)
    have hlt : H (θ, y) < ε / 2 := hUV (Set.mk_mem_prod (hKU hθ) hyV_mem)
    dsimp only [H] at hlt
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hΦ_smul : ∀ (z : ℂ) (y : Y₂), Φ_fun (z • y) = z • Φ_fun y := by
    intro z y
    by_cases hz : z = 0
    · subst hz
      simp only [zero_smul]
      have h0 : g 0 = 0 := by
        ext θ
        simp only [g, smul_zero, hΦ₁_zero, Pi.zero_apply]
      simp only [Φ_fun, h0, Pi.zero_apply, intervalIntegral.integral_zero, smul_zero]
    · let r : ℝ := ‖z‖
      let φ : ℝ := Complex.arg z
      have hz_polar : z = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
        calc
          z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I z).symm
          _ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by rw [mul_comm (φ : ℂ) Complex.I]
      have hg_shift : ∀ θ : ℝ, g (z • y) θ = z • g y (θ + φ) := by
        intro θ
        have harg_smul : Complex.exp (Complex.I * (θ : ℂ)) • (z • y) =
            r • (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) • y) := by
          rw [smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, hz_polar]
          congr 1
          push_cast
          rw [mul_add, Complex.exp_add, mul_left_comm]
          rfl
        have hΦ₁_eq : Φ₁ (Complex.exp (Complex.I * (θ : ℂ)) • (z • y)) =
            r • Φ₁ (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) • y) := by
          rw [harg_smul, hΦ₁_smul r (norm_nonneg z)]
        dsimp only [g]
        rw [hΦ₁_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul, hz_polar]
        congr 1
        push_cast
        have hcancel : Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc
          Complex.exp (-Complex.I * (θ : ℂ)) * (r : ℂ)
            = (r : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp (-(Complex.I * (φ : ℂ)))) * Complex.exp (-Complex.I * (θ : ℂ)) := by
              rw [hcancel, mul_one, mul_comm]
          _ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
                (Complex.exp (-(Complex.I * (θ : ℂ))) *
                  Complex.exp (-(Complex.I * (φ : ℂ)))) := by
              rw [mul_assoc (r : ℂ), mul_assoc (Complex.exp (Complex.I * (φ : ℂ))),
                mul_comm (Complex.exp (-(Complex.I * (φ : ℂ))))]
              simp only [neg_mul]
              rw [← mul_assoc]
          _ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp (-Complex.I * ((θ : ℂ) + (φ : ℂ))) := by
              rw [← Complex.exp_add, mul_add]
              simp only [neg_mul]
      have hg_per : Function.Periodic (g y) (2 * Real.pi) := by
        intro t
        have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
          rw [mul_comm Complex.I]
          exact Complex.exp_two_pi_mul_I
        have h2pi_neg : Complex.exp (-Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
          rw [neg_mul, Complex.exp_neg, h2pi, inv_one]
        have hexp_pos : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ)) := by
          push_cast
          rw [mul_add, Complex.exp_add, h2pi, mul_one]
        have hexp_neg : Complex.exp (-Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (t : ℂ)) := by
          push_cast
          rw [mul_add, Complex.exp_add, h2pi_neg, mul_one]
        simp only [g, hexp_pos, hexp_neg]
      have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (z • y) θ =
          z • ∫ θ in (0 : ℝ)..(2 * Real.pi), g y θ := by
        calc
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g (z • y) θ
            = ∫ θ in (0 : ℝ)..(2 * Real.pi), z • g y (θ + φ) := by
              refine intervalIntegral.integral_congr fun θ _ ↦ hg_shift θ
          _ = z • ∫ θ in (0 : ℝ)..(2 * Real.pi), g y (θ + φ) :=
            intervalIntegral.integral_smul z (fun θ ↦ g y (θ + φ))
          _ = z • ∫ t in (0 + φ)..(2 * Real.pi + φ), g y t := by
            rw [intervalIntegral.integral_comp_add_right (g y) φ]
          _ = z • ∫ t in (0 : ℝ)..(2 * Real.pi), g y t := by
            have hper_int := hg_per.intervalIntegral_add_eq φ 0
            rw [zero_add, add_comm φ (2 * Real.pi)] at hper_int
            rw [zero_add, hper_int]
      simp only [Φ_fun, hint_eq, smul_comm ((2 * Real.pi)⁻¹ : ℝ) z]
  let Φ : ContinuousHomogeneousMap ℂ Y₂ Y₁ :=
    { toFun := Φ_fun
      map_smul' := hΦ_smul
      continuous_toFun := hΦ_cont }
  have hΦ_norm : ‖Φ‖ ≤ C := by
    refine ContinuousHomogeneousMap.opNorm_le_bound hC0 fun y ↦ ?_
    change ‖Φ_fun y‖ ≤ C * ‖y‖
    refine inv_two_pi_mul_norm_integral_le fun θ _ ↦ ?_
    dsimp only [g]
    rw [norm_smul, hnorm_neg θ, one_mul]
    refine (hΦ₁_bound _).trans ?_
    rw [norm_smul, hnorm_pos θ, one_mul]
  have hΦ_approx : ∀ y : Y₂, ‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    intro y
    change ‖y - T (Φ_fun y)‖ ≤ (1 / 2 : ℝ) * ‖y‖
    have hy_int : y = ((2 * Real.pi)⁻¹ : ℝ) • ∫ _ in (0 : ℝ)..(2 * Real.pi), y := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    have hTΦ_int : T (Φ_fun y) = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), T (g y θ) := by
      simp only [Φ_fun, T.map_smul_of_tower]
      rw [← T.intervalIntegral_comp_comm ((hg_cont y).intervalIntegrable _ _)]
    have hdiff_int : y - T (Φ_fun y) = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (y - T (g y θ)) := by
      calc
        y - T (Φ_fun y)
          = ((2 * Real.pi)⁻¹ : ℝ) • (∫ _ in (0 : ℝ)..(2 * Real.pi), y) -
              ((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), T (g y θ)) := by
            nth_rw 1 [hy_int]
            rw [hTΦ_int]
        _ = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), (y - T (g y θ)) := by
          rw [← smul_sub]
          congr 1
          exact (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            ((T.continuous.comp (hg_cont y)).intervalIntegrable _ _)).symm
    rw [hdiff_int]
    refine inv_two_pi_mul_norm_integral_le fun θ _ ↦ ?_
    have hterm : y - T (g y θ) = Complex.exp (-Complex.I * (θ : ℂ)) •
        (Complex.exp (Complex.I * (θ : ℂ)) • y -
          T (Φ₁ (Complex.exp (Complex.I * (θ : ℂ)) • y))) := by
      dsimp only [g]
      rw [smul_sub, T.map_smul, smul_smul, ← Complex.exp_add, neg_mul,
        neg_add_cancel, Complex.exp_zero, one_smul]
    rw [hterm, norm_smul, hnorm_neg θ, one_mul]
    refine (hΦ₁_approx _).trans ?_
    rw [norm_smul, hnorm_pos θ, one_mul]
  exact ⟨Φ, hΦ_norm, hΦ_approx⟩

end CircleHomogenization

/-! ### Bartle–Graves–Müller Right-Inverse Theorem and Perturbation Stability -/

section RightInverseFromApprox

variable {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]

/-- **Explicit residual series upgrade**: given `Φ : ContinuousHomogeneousMap ℂ Y₂ Y₁` with
`‖Φ‖ ≤ C` and `‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖` for all `y : Y₂`, the series
`∑' n, Φ.comp (E.iterComp n)` with `E := id - ContinuousLinearMap.compHomogeneous T Φ` converges in
`ContinuousHomogeneousMap ℂ Y₂ Y₁` to an exact right inverse `R_T` of `T` satisfying
`‖R_T‖ ≤ 2 * C` and pointwise `HasSum (fun n ↦ Φ (E.iterComp n y)) (R_T y)`. -/
theorem exists_continuousHomogeneous_rightInverse_of_approx
    (T : Y₁ →L[ℂ] Y₂) (Φ : ContinuousHomogeneousMap ℂ Y₂ Y₁) {C : ℝ}
    (hΦ_norm : ‖Φ‖ ≤ C) (hΦ_approx : ∀ y : Y₂, ‖y - T (Φ y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    let E := ContinuousHomogeneousMap.id ℂ Y₂ - ContinuousLinearMap.compHomogeneous T Φ
    let R_T := ∑' n : ℕ, Φ.comp (E.iterComp n)
    Summable (fun n : ℕ ↦ Φ.comp (E.iterComp n)) ∧
      ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ Y₂ ∧
      ‖R_T‖ ≤ 2 * C ∧
      (∀ y : Y₂, HasSum (fun n : ℕ ↦ Φ (E.iterComp n y)) (R_T y)) := by
  let E := ContinuousHomogeneousMap.id ℂ Y₂ - ContinuousLinearMap.compHomogeneous T Φ
  have hE_norm : ‖E‖ ≤ (1 / 2 : ℝ) :=
    ContinuousHomogeneousMap.opNorm_le_bound (by norm_num) fun y ↦ by
      simpa only [E, ContinuousHomogeneousMap.sub_apply, ContinuousHomogeneousMap.id_apply,
        compHomogeneous_apply] using hΦ_approx y
  have hTG : ∀ z : Y₂, T (Φ z) = z - E z := fun z ↦ by
    simp only [E, ContinuousHomogeneousMap.sub_apply, ContinuousHomogeneousMap.id_apply,
      compHomogeneous_apply, sub_sub_cancel]
  obtain ⟨hsumm, hright, hnorm, hpt⟩ :=
    tsum_iterComp_rightInverse T Φ E (by norm_num) (by norm_num) hE_norm hTG
  have hnorm' : ‖∑' n : ℕ, Φ.comp (E.iterComp n)‖ ≤ 2 * C := by
    refine hnorm.trans ?_
    have htwo : ‖Φ‖ / (1 - (1 / 2 : ℝ)) = 2 * ‖Φ‖ := by ring
    rw [htwo]
    linarith
  exact ⟨hsumm, hright, hnorm', hpt⟩

end RightInverseFromApprox

section RightInverseSurjective

variable {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]

/-- **Bartle–Graves–Müller continuous homogeneous right-inverse theorem**: every surjective
continuous `ℂ`-linear operator `T : Y₁ →L[ℂ] Y₂` between complex Banach spaces admits a
continuous `ℂ`-homogeneous right inverse `R : ContinuousHomogeneousMap ℂ Y₂ Y₁` satisfying
`ContinuousLinearMap.compHomogeneous T R = ContinuousHomogeneousMap.id ℂ Y₂`. -/
theorem exists_continuousHomogeneous_rightInverse
    (T : Y₁ →L[ℂ] Y₂) (hT : Function.Surjective T) :
    ∃ R : ContinuousHomogeneousMap ℂ Y₂ Y₁,
      ContinuousLinearMap.compHomogeneous T R = ContinuousHomogeneousMap.id ℂ Y₂ := by
  obtain ⟨C, hC_pos, Φ₁, hΦ₁_cont, _, hΦ₁_smul, hΦ₁_bound, hΦ₁_approx⟩ :=
    ContinuousLinearMap.exists_continuous_posHomogeneous_approx_rightInverse T hT
  obtain ⟨Φ, hΦ_norm, hΦ_approx⟩ :=
    ContinuousLinearMap.exists_continuousHomogeneous_approx_rightInverse_of_posHomogeneous
      T hC_pos.le Φ₁ hΦ₁_cont hΦ₁_smul hΦ₁_bound hΦ₁_approx
  obtain ⟨_, hright, _, _⟩ :=
    ContinuousLinearMap.exists_continuousHomogeneous_rightInverse_of_approx
      T Φ hΦ_norm hΦ_approx
  exact ⟨_, hright⟩

/-- Pointwise form of the Bartle–Graves–Müller continuous homogeneous right-inverse theorem:
every surjective `T : Y₁ →L[ℂ] Y₂` between complex Banach spaces admits a continuous
`ℂ`-homogeneous map `R : ContinuousHomogeneousMap ℂ Y₂ Y₁` with `T (R y) = y` for all `y`. -/
theorem exists_continuousHomogeneous_rightInverse_apply
    (T : Y₁ →L[ℂ] Y₂) (hT : Function.Surjective T) :
    ∃ R : ContinuousHomogeneousMap ℂ Y₂ Y₁, ∀ y : Y₂, T (R y) = y := by
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_continuousHomogeneous_rightInverse T hT
  exact ⟨R, fun y ↦ by
    simpa only [compHomogeneous_apply, ContinuousHomogeneousMap.id_apply]
      using DFunLike.congr_fun hR y⟩

end RightInverseSurjective

section PerturbationStability

variable {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]

/-- **Explicit Neumann perturbation series**: under the hypotheses of perturbation stability,
with `K := ContinuousLinearMap.compHomogeneous (T - S) R_T` and
`R_S := ∑' n, R_T.comp (K.iterComp n)`, the series converges in `ContinuousHomogeneousMap ℂ Y₂ Y₁`
to a right inverse `R_S` of `S` satisfying `‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖)` and pointwise
`HasSum (fun n ↦ R_T (K.iterComp n y)) (R_S y)`. -/
theorem summable_perturbationSeries_rightInverse
    {T S : Y₁ →L[ℂ] Y₂} {R_T : ContinuousHomogeneousMap ℂ Y₂ Y₁} {α : ℝ}
    (hRT : ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ Y₂)
    (hα0 : 0 ≤ α) (hαK : α * ‖R_T‖ < 1) (hTS : ‖T - S‖ ≤ α) :
    let K := ContinuousLinearMap.compHomogeneous (T - S) R_T
    let R_S := ∑' n : ℕ, R_T.comp (K.iterComp n)
    Summable (fun n : ℕ ↦ R_T.comp (K.iterComp n)) ∧
      ContinuousLinearMap.compHomogeneous S R_S = ContinuousHomogeneousMap.id ℂ Y₂ ∧
      ‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖) ∧
      (∀ y : Y₂, HasSum (fun n : ℕ ↦ R_T (K.iterComp n y)) (R_S y)) := by
  let K : ContinuousHomogeneousMap ℂ Y₂ Y₂ := ContinuousLinearMap.compHomogeneous (T - S) R_T
  have hK_norm : ‖K‖ ≤ α * ‖R_T‖ :=
    (ContinuousLinearMap.norm_compHomogeneous_le (T - S) R_T).trans
      (mul_le_mul_of_nonneg_right hTS (norm_nonneg R_T))
  have hSR : ∀ z : Y₂, S (R_T z) = z - K z := by
    intro z
    have hTRz : T (R_T z) = z := by
      simpa only [compHomogeneous_apply, ContinuousHomogeneousMap.id_apply]
        using DFunLike.congr_fun hRT z
    simp only [K, compHomogeneous_apply, sub_apply, hTRz, sub_sub_cancel]
  exact tsum_iterComp_rightInverse S R_T K (mul_nonneg hα0 (norm_nonneg R_T)) hαK hK_norm hSR

/-- **Perturbation stability of continuous homogeneous right inverses**: if `T : Y₁ →L[ℂ] Y₂`
between complex Banach spaces admits a continuous `ℂ`-homogeneous right inverse `R_T`, and
`S : Y₁ →L[ℂ] Y₂` satisfies `‖T - S‖ ≤ α` with `0 ≤ α` and `α * ‖R_T‖ < 1`, then `S` admits a
continuous `ℂ`-homogeneous right inverse `R_S` with `‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖)`. -/
theorem exists_continuousHomogeneous_rightInverse_of_norm_sub_le
    {T S : Y₁ →L[ℂ] Y₂} {R_T : ContinuousHomogeneousMap ℂ Y₂ Y₁} {α : ℝ}
    (hRT : ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ Y₂)
    (hα0 : 0 ≤ α) (hαK : α * ‖R_T‖ < 1) (hTS : ‖T - S‖ ≤ α) :
    ∃ R_S : ContinuousHomogeneousMap ℂ Y₂ Y₁,
      ContinuousLinearMap.compHomogeneous S R_S = ContinuousHomogeneousMap.id ℂ Y₂ ∧
      ‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖) := by
  obtain ⟨_, hright, hnorm, _⟩ :=
    summable_perturbationSeries_rightInverse hRT hα0 hαK hTS
  exact ⟨_, hright, hnorm⟩

/-- Quantitative perturbation stability on a nontrivial target Banach space `Y₂`, expressed in the
strict threshold form `0 < α < 1 / ‖R_T‖`. -/
theorem exists_continuousHomogeneous_rightInverse_of_lt_inv_norm [Nontrivial Y₂]
    {T S : Y₁ →L[ℂ] Y₂} {R_T : ContinuousHomogeneousMap ℂ Y₂ Y₁} {α : ℝ}
    (hRT : ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ Y₂)
    (hα0 : 0 < α) (hα : α < 1 / ‖R_T‖) (hTS : ‖T - S‖ ≤ α) :
    ∃ R_S : ContinuousHomogeneousMap ℂ Y₂ Y₁,
      ContinuousLinearMap.compHomogeneous S R_S = ContinuousHomogeneousMap.id ℂ Y₂ ∧
      ‖R_S‖ ≤ ‖R_T‖ / (1 - α * ‖R_T‖) := by
  have hR_pos : 0 < ‖R_T‖ :=
    ContinuousHomogeneousMap.norm_pos_of_rightInverse fun y ↦ by
      simpa only [compHomogeneous_apply, ContinuousHomogeneousMap.id_apply]
        using DFunLike.congr_fun hRT y
  have hαK : α * ‖R_T‖ < 1 := (lt_div_iff₀ hR_pos).mp (by simpa only [one_div] using hα)
  exact exists_continuousHomogeneous_rightInverse_of_norm_sub_le hRT hα0.le hαK hTS

/-- Openness of surjectivity via homogeneous right-inverse perturbation: any `S : Y₁ →L[ℂ] Y₂`
within `‖T - S‖ ≤ α` (`0 ≤ α`, `α * ‖R_T‖ < 1`) of an operator `T` admitting a continuous
`ℂ`-homogeneous right inverse `R_T` is surjective. -/
theorem surjective_of_norm_sub_le
    {T S : Y₁ →L[ℂ] Y₂} {R_T : ContinuousHomogeneousMap ℂ Y₂ Y₁} {α : ℝ}
    (hRT : ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ Y₂)
    (hα0 : 0 ≤ α) (hαK : α * ‖R_T‖ < 1) (hTS : ‖T - S‖ ≤ α) :
    Function.Surjective S := by
  obtain ⟨R_S, hRS, _⟩ :=
    exists_continuousHomogeneous_rightInverse_of_norm_sub_le hRT hα0 hαK hTS
  intro y
  refine ⟨R_S y, ?_⟩
  simpa only [compHomogeneous_apply, ContinuousHomogeneousMap.id_apply]
    using DFunLike.congr_fun hRS y

end PerturbationStability

end ContinuousLinearMap

/-! ### Examples, Nonlinear Right Inverse, Norm Attainment, and Boundary Sharpness -/

section Witnesses

namespace ContinuousLinearMap

/-- The coordinate projection `ContinuousLinearMap.fst ℂ ℂ ℂ : ℂ × ℂ →L[ℂ] ℂ` is surjective. -/
theorem surjective_fst_complex :
    Function.Surjective (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ) :=
  fun z ↦ ⟨(z, 0), rfl⟩

/-- The coordinate projection `ContinuousLinearMap.fst ℂ ℂ ℂ` has nontrivial kernel. -/
theorem ker_fst_complex_ne_bot :
    LinearMap.ker (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ : ℂ × ℂ →ₗ[ℂ] ℂ) ≠ ⊥ := by
  intro hbot
  have hmem :
      ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ : ℂ × ℂ →ₗ[ℂ] ℂ) :=
    by simp [LinearMap.mem_ker]
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : (1 : ℂ) = 0 := congrArg Prod.snd hmem
  exact one_ne_zero h1

/-- `ContinuousLinearMap.fst ℂ ℂ ℂ` admits a continuous `ℂ`-homogeneous right inverse. -/
theorem exists_continuousHomogeneous_rightInverse_fst :
    ∃ R : ContinuousHomogeneousMap ℂ ℂ (ℂ × ℂ),
      ContinuousLinearMap.compHomogeneous (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ) R =
        ContinuousHomogeneousMap.id ℂ ℂ :=
  ContinuousLinearMap.exists_continuousHomogeneous_rightInverse
    (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ) surjective_fst_complex

end ContinuousLinearMap

namespace ContinuousHomogeneousMap

/-- Explicit right inverse `z ↦ (z, 0)` of `ContinuousLinearMap.fst ℂ ℂ ℂ` bundled as a
`ContinuousHomogeneousMap ℂ ℂ (ℂ × ℂ)`. -/
@[expose]
noncomputable def fstRightInverseZero : ContinuousHomogeneousMap ℂ ℂ (ℂ × ℂ) :=
  ContinuousLinearMap.toContinuousHomogeneous (_root_.ContinuousLinearMap.inl ℂ ℂ ℂ)

theorem fstRightInverseZero_def :
    fstRightInverseZero =
      ContinuousLinearMap.toContinuousHomogeneous (_root_.ContinuousLinearMap.inl ℂ ℂ ℂ) :=
  rfl

@[simp, grind =]
theorem fstRightInverseZero_apply (z : ℂ) :
    fstRightInverseZero z = (z, 0) :=
  rfl

/-- `fstRightInverseZero` is a right inverse to `ContinuousLinearMap.fst ℂ ℂ ℂ`. -/
theorem compHomogeneous_fst_fstRightInverseZero :
    ContinuousLinearMap.compHomogeneous (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ)
      fstRightInverseZero = id ℂ ℂ := by
  ext z
  simp

/-- The homogeneous operator norm of `fstRightInverseZero` is `1`. -/
theorem norm_fstRightInverseZero : ‖fstRightInverseZero‖ = 1 := by
  apply le_antisymm
  · refine opNorm_le_bound zero_le_one fun z ↦ ?_
    simp [Prod.norm_def]
  · have hle := fstRightInverseZero.le_opNorm 1
    simpa [Prod.norm_def] using hle

/-- Diagonal right inverse `z ↦ (z, z)` of `ContinuousLinearMap.fst ℂ ℂ ℂ` bundled as a
`ContinuousHomogeneousMap ℂ ℂ (ℂ × ℂ)`. -/
@[expose]
noncomputable def fstRightInverseDiag : ContinuousHomogeneousMap ℂ ℂ (ℂ × ℂ) :=
  ContinuousLinearMap.toContinuousHomogeneous
    ((_root_.ContinuousLinearMap.id ℂ ℂ).prod (_root_.ContinuousLinearMap.id ℂ ℂ))

theorem fstRightInverseDiag_def :
    fstRightInverseDiag =
      ContinuousLinearMap.toContinuousHomogeneous
        ((_root_.ContinuousLinearMap.id ℂ ℂ).prod (_root_.ContinuousLinearMap.id ℂ ℂ)) :=
  rfl

@[simp, grind =]
theorem fstRightInverseDiag_apply (z : ℂ) :
    fstRightInverseDiag z = (z, z) :=
  rfl

/-- `fstRightInverseDiag` is a right inverse to `ContinuousLinearMap.fst ℂ ℂ ℂ`. -/
theorem compHomogeneous_fst_fstRightInverseDiag :
    ContinuousLinearMap.compHomogeneous (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ)
      fstRightInverseDiag = id ℂ ℂ := by
  ext z
  simp

/-- The homogeneous operator norm of `fstRightInverseDiag` is `1`. -/
theorem norm_fstRightInverseDiag : ‖fstRightInverseDiag‖ = 1 := by
  apply le_antisymm
  · refine opNorm_le_bound zero_le_one fun z ↦ ?_
    simp [Prod.norm_def]
  · have hle := fstRightInverseDiag.le_opNorm 1
    simpa [Prod.norm_def] using hle

end ContinuousHomogeneousMap

namespace ContinuousLinearMap

/-- Perturbed coordinate projection `(z, w) ↦ z - α * w` on `ℂ × ℂ`. -/
@[expose]
noncomputable def fstPerturbed (α : ℝ) : ℂ × ℂ →L[ℂ] ℂ :=
  _root_.ContinuousLinearMap.fst ℂ ℂ ℂ - (α : ℂ) • _root_.ContinuousLinearMap.snd ℂ ℂ ℂ

theorem fstPerturbed_def (α : ℝ) :
    fstPerturbed α =
      _root_.ContinuousLinearMap.fst ℂ ℂ ℂ - (α : ℂ) • _root_.ContinuousLinearMap.snd ℂ ℂ ℂ :=
  rfl

@[simp, grind =]
theorem fstPerturbed_apply (α : ℝ) (p : ℂ × ℂ) :
    fstPerturbed α p = p.1 - (α : ℂ) * p.2 :=
  rfl

/-- For `0 ≤ α`, the operator norm distance `‖fst ℂ ℂ ℂ - fstPerturbed α‖` equals `α`. -/
theorem norm_fst_sub_fstPerturbed {α : ℝ} (hα : 0 ≤ α) :
    ‖_root_.ContinuousLinearMap.fst ℂ ℂ ℂ - fstPerturbed α‖ = α := by
  rw [fstPerturbed_def, sub_sub_cancel, norm_smul, _root_.ContinuousLinearMap.norm_snd, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]

/-- **Attainment of the perturbation norm bound**: for `0 < α < 1`, the Neumann series generated
by `(fst ℂ ℂ ℂ, fstRightInverseDiag, fstPerturbed α)` evaluates to
`((1 - α)⁻¹ * z, (1 - α)⁻¹ * z)`, satisfies `(fstPerturbed α).compHomogeneous R_S = id ℂ ℂ`, and
attains exact norm equality
`‖R_S‖ = 1 / (1 - α) = ‖fstRightInverseDiag‖ / (1 - α * ‖fstRightInverseDiag‖)`. -/
theorem fstPerturbed_rightInverse_series {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let K := ContinuousLinearMap.compHomogeneous
      (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ - fstPerturbed α)
      ContinuousHomogeneousMap.fstRightInverseDiag
    let R_S := ∑' n : ℕ, ContinuousHomogeneousMap.fstRightInverseDiag.comp (K.iterComp n)
    ContinuousLinearMap.compHomogeneous (fstPerturbed α) R_S = ContinuousHomogeneousMap.id ℂ ℂ ∧
      (∀ z : ℂ, R_S z = (((1 - α : ℝ) : ℂ)⁻¹ * z, ((1 - α : ℝ) : ℂ)⁻¹ * z)) ∧
      ‖R_S‖ = 1 / (1 - α) ∧
      ‖R_S‖ = ‖ContinuousHomogeneousMap.fstRightInverseDiag‖ /
        (1 - α * ‖ContinuousHomogeneousMap.fstRightInverseDiag‖) := by
  let K := ContinuousLinearMap.compHomogeneous
    (_root_.ContinuousLinearMap.fst ℂ ℂ ℂ - fstPerturbed α)
    ContinuousHomogeneousMap.fstRightInverseDiag
  let R_S := ∑' n : ℕ, ContinuousHomogeneousMap.fstRightInverseDiag.comp (K.iterComp n)
  have hK_apply : ∀ z : ℂ, K z = (α : ℂ) * z := fun z ↦ by
    simp only [K, compHomogeneous_apply, sub_apply, _root_.ContinuousLinearMap.coe_fst',
      fstPerturbed_apply, ContinuousHomogeneousMap.fstRightInverseDiag_apply]
    ring
  have hK_iter : ∀ (n : ℕ) (z : ℂ), K.iterComp n z = (α : ℂ) ^ n * z := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ContinuousHomogeneousMap.iterComp_apply, hK_apply, ih, pow_succ']
      ring
  have hterm : ∀ n : ℕ,
      ContinuousHomogeneousMap.fstRightInverseDiag.comp (K.iterComp n) =
        ((α : ℂ) ^ n) • ContinuousHomogeneousMap.fstRightInverseDiag := by
    intro n
    ext z
    · simp only [ContinuousHomogeneousMap.comp_apply, ContinuousHomogeneousMap.smul_apply,
        hK_iter, ContinuousHomogeneousMap.fstRightInverseDiag_apply, Prod.smul_fst, smul_eq_mul]
    · simp only [ContinuousHomogeneousMap.comp_apply, ContinuousHomogeneousMap.smul_apply,
        hK_iter, ContinuousHomogeneousMap.fstRightInverseDiag_apply, Prod.smul_snd, smul_eq_mul]
  have hnorm_α : ‖(α : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    exact hα1
  have hhasSum_geom : HasSum (fun n : ℕ ↦ (α : ℂ) ^ n) (1 - (α : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm_α
  have hR_eq : R_S = (1 - (α : ℂ))⁻¹ • ContinuousHomogeneousMap.fstRightInverseDiag := by
    change ∑' n : ℕ, ContinuousHomogeneousMap.fstRightInverseDiag.comp (K.iterComp n) = _
    simp_rw [hterm]
    refine HasSum.tsum_eq (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    have hnorm_tend := by
      simpa only [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hhasSum_geom).mul
          (tendsto_const_nhds (x := ‖ContinuousHomogeneousMap.fstRightInverseDiag‖))
    have heval : ∀ (s : Finset ℕ) (z : ℂ),
        (∑ n ∈ s, (α : ℂ) ^ n • ContinuousHomogeneousMap.fstRightInverseDiag) z =
          (∑ n ∈ s, (α : ℂ) ^ n) • ContinuousHomogeneousMap.fstRightInverseDiag z := by
      intro s z
      induction s using Finset.induction_on with
      | empty => simp
      | insert n s hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn, ContinuousHomogeneousMap.add_apply, ih,
          ContinuousHomogeneousMap.smul_apply, add_smul]
    refine squeeze_zero
      (fun s : Finset ℕ ↦
        norm_nonneg ((∑ n ∈ s, (α : ℂ) ^ n • ContinuousHomogeneousMap.fstRightInverseDiag) -
          (1 - (α : ℂ))⁻¹ • ContinuousHomogeneousMap.fstRightInverseDiag))
      (fun s ↦ ContinuousHomogeneousMap.opNorm_le_bound (by positivity) fun z ↦ ?_) hnorm_tend
    rw [ContinuousHomogeneousMap.sub_apply, heval, ContinuousHomogeneousMap.smul_apply,
      ← sub_smul, ContinuousHomogeneousMap.fstRightInverseDiag_apply, Prod.smul_mk, smul_eq_mul,
      Prod.norm_def, max_self, norm_mul,
      ContinuousHomogeneousMap.norm_fstRightInverseDiag, mul_one]
  have hR_apply : ∀ z : ℂ, R_S z = (((1 - α : ℝ) : ℂ)⁻¹ * z, ((1 - α : ℝ) : ℂ)⁻¹ * z) := by
    intro z
    rw [hR_eq]
    push_cast
    simp only [ContinuousHomogeneousMap.smul_apply,
      ContinuousHomogeneousMap.fstRightInverseDiag_apply, Prod.smul_mk, smul_eq_mul]
  have hright :
      ContinuousLinearMap.compHomogeneous (fstPerturbed α) R_S =
        ContinuousHomogeneousMap.id ℂ ℂ := by
    ext z
    rw [compHomogeneous_apply, ContinuousHomogeneousMap.id_apply, hR_apply, fstPerturbed_apply]
    have h1α : (1 - (α : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      linarith
    push_cast
    calc
      (1 - (α : ℂ))⁻¹ * z - (α : ℂ) * ((1 - (α : ℂ))⁻¹ * z)
        = (1 - (α : ℂ)) * (1 - (α : ℂ))⁻¹ * z := by ring
      _ = z := by rw [mul_inv_cancel₀ h1α, one_mul]
  have hnorm_RS : ‖R_S‖ = 1 / (1 - α) := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hinv_norm : ‖((1 - α : ℝ) : ℂ)⁻¹‖ = 1 / (1 - α) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1α_pos, one_div]
    apply le_antisymm
    · refine ContinuousHomogeneousMap.opNorm_le_bound (by positivity) fun z ↦ ?_
      rw [hR_apply, Prod.norm_def, max_self, norm_mul, hinv_norm]
    · have hle := R_S.le_opNorm 1
      rw [hR_apply, Prod.norm_def, max_self, mul_one, norm_one, mul_one, hinv_norm] at hle
      exact hle
  have hnorm_rhs : 1 / (1 - α) = ‖ContinuousHomogeneousMap.fstRightInverseDiag‖ /
      (1 - α * ‖ContinuousHomogeneousMap.fstRightInverseDiag‖) := by
    rw [ContinuousHomogeneousMap.norm_fstRightInverseDiag, mul_one]
  exact ⟨hright, hR_apply, hnorm_RS, hnorm_RS.trans hnorm_rhs⟩

/-- Projection `(z, w, u) ↦ (z, w)` from `ℂ × ℂ × ℂ` onto `ℂ × ℂ`. -/
@[expose]
noncomputable def projThreeToTwo : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (_root_.ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).prod
    ((_root_.ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (_root_.ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))

theorem projThreeToTwo_def :
    projThreeToTwo =
      (_root_.ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).prod
        ((_root_.ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (_root_.ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) :=
  rfl

@[simp, grind =]
theorem projThreeToTwo_apply (p : ℂ × ℂ × ℂ) :
    projThreeToTwo p = (p.1, p.2.1) :=
  rfl

end ContinuousLinearMap

namespace ContinuousHomogeneousMap

/-- Explicit nonlinear continuous `ℂ`-homogeneous right inverse `(z, w) ↦ (z, w, F(z, w))` to
`ContinuousLinearMap.projThreeToTwo`, built from `nonlinearPairWitness`. -/
@[expose]
noncomputable def nonlinearRightInverseWitness :
    ContinuousHomogeneousMap ℂ (ℂ × ℂ) (ℂ × ℂ × ℂ) where
  toFun p := (p.1, p.2, nonlinearPairWitness p)
  map_smul' c p := by
    have hsmul := nonlinearPairWitness.map_smul c p
    simp only [Prod.smul_mk, smul_eq_mul]
    rw [hsmul]
    rfl
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.prodMk nonlinearPairWitness.continuous)

theorem nonlinearRightInverseWitness_def (p : ℂ × ℂ) :
    nonlinearRightInverseWitness p = (p.1, p.2, nonlinearPairWitness p) :=
  rfl

@[simp, grind =]
theorem nonlinearRightInverseWitness_apply (p : ℂ × ℂ) :
    nonlinearRightInverseWitness p = (p.1, p.2, nonlinearPairWitness p) :=
  rfl

/-- `nonlinearRightInverseWitness` is a right inverse to `ContinuousLinearMap.projThreeToTwo`. -/
theorem projThreeToTwo_comp_nonlinearRightInverseWitness :
    ContinuousLinearMap.compHomogeneous ContinuousLinearMap.projThreeToTwo
      nonlinearRightInverseWitness = id ℂ (ℂ × ℂ) := by
  ext p <;> simp

/-- `nonlinearRightInverseWitness` is genuinely nonlinear (not in the range of
`ContinuousLinearMap.toContinuousHomogeneousLI`). -/
theorem nonlinearRightInverseWitness_notMem_range :
    nonlinearRightInverseWitness ∉
      Set.range (ContinuousLinearMap.toContinuousHomogeneousLI
        (𝕜 := ℂ) (X := ℂ × ℂ) (Y := ℂ × ℂ × ℂ)) := by
  rw [ContinuousLinearMap.mem_range_toContinuousHomogeneousLI_iff]
  intro hadd
  have h10 : nonlinearRightInverseWitness (1, 0) = (1, 0, 0) := by simp
  have h01 : nonlinearRightInverseWitness (0, 1) = (0, 1, 0) := by simp
  have h11 : nonlinearRightInverseWitness (1, 1) = (1, 1, (1 / 2 : ℂ)) := by
    simp only [nonlinearRightInverseWitness_apply, nonlinearPairWitness_apply, norm_one, mul_one]
    norm_num
  have hsum := hadd (1, 0) (0, 1)
  have hpair : ((1 : ℂ), (0 : ℂ)) + (0, 1) = (1, 1) := by ext <;> simp
  rw [hpair, h11, h10, h01] at hsum
  have h3 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) hsum
  norm_num at h3

/-- The homogeneous operator norm of `nonlinearRightInverseWitness` on `ℂ × ℂ` equals `1`. -/
theorem norm_nonlinearRightInverseWitness : ‖nonlinearRightInverseWitness‖ = 1 := by
  apply le_antisymm
  · refine opNorm_le_bound zero_le_one fun p ↦ ?_
    rw [one_mul, nonlinearRightInverseWitness_apply, Prod.norm_def, Prod.norm_def]
    have hF : ‖nonlinearPairWitness p‖ ≤ ‖p‖ := by
      refine (nonlinearPairWitness.le_opNorm p).trans ?_
      rw [norm_nonlinearPairWitness]
      nlinarith [norm_nonneg p]
    rw [Prod.norm_def] at hF
    exact max_le (le_max_left _ _) (max_le (le_max_right _ _) hF)
  · have hle := nonlinearRightInverseWitness.le_opNorm (1, 0)
    have hval : ‖nonlinearRightInverseWitness (1, 0)‖ = 1 := by
      simp [Prod.norm_def]
    have hnorm : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by
      simp [Prod.norm_def]
    rw [hval, hnorm, mul_one] at hle
    exact hle

end ContinuousHomogeneousMap

namespace ContinuousLinearMap

/-- **Sharpness at the critical perturbation boundary `α = 1 / ‖R_T‖`**: for
`T := ContinuousLinearMap.id ℂ ℂ` and `R_T := ContinuousHomogeneousMap.id ℂ ℂ`, one has
`‖R_T‖ = 1` and `S := (0 : ℂ →L[ℂ] ℂ)` satisfies `‖T - S‖ = 1 / ‖R_T‖`, yet `S` admits no
continuous `ℂ`-homogeneous right inverse (indeed no right inverse at all). -/
theorem not_exists_rightInverse_at_inv_norm_boundary :
    let T : ℂ →L[ℂ] ℂ := _root_.ContinuousLinearMap.id ℂ ℂ
    let R_T : ContinuousHomogeneousMap ℂ ℂ ℂ := ContinuousHomogeneousMap.id ℂ ℂ
    let S : ℂ →L[ℂ] ℂ := 0
    ContinuousLinearMap.compHomogeneous T R_T = ContinuousHomogeneousMap.id ℂ ℂ ∧
      ‖R_T‖ = 1 ∧
      ‖T - S‖ = 1 / ‖R_T‖ ∧
      ¬ ∃ R_S : ContinuousHomogeneousMap ℂ ℂ ℂ,
        ContinuousLinearMap.compHomogeneous S R_S = ContinuousHomogeneousMap.id ℂ ℂ := by
  refine ⟨by ext z; simp, ContinuousHomogeneousMap.norm_id, ?_, ?_⟩
  · simp [ContinuousHomogeneousMap.norm_id]
  · rintro ⟨R_S, hRS⟩
    have h1 := DFunLike.congr_fun hRS 1
    simp only [compHomogeneous_apply, zero_apply, ContinuousHomogeneousMap.id_apply] at h1
    exact zero_ne_one h1

end ContinuousLinearMap

end Witnesses

end PaperLib

end
