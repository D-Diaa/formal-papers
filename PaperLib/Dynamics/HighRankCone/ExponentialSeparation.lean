module

public import PaperLib.Dynamics.HighRankCone.Defs

import Mathlib.Analysis.Subadditive
import TauCeti.Dynamics.Flow.Variational

/-!
# $k$-Exponential Separation, Stationary Regularity, Velocity Alignment, and Uniform Repulsion

This module establishes the analytical, ergodic, and geometric consequences of Tereščák
$k$-exponential separations along compact invariant sets of $C^1$ flows on $\mathbb{R}^n$, together
with unconditional full-rank and hyperbolic linear base cases and weak-invariance sharpness:
all-time dominating-bundle invariance, positivity and supermultiplicativity of subspace infimum
norms, uniform two-sided finite-time $k$-Lyapunov bounds, stationary-point regularity via Fekete's
lemma, complementary exponential decay, asymptotic cone-interior alignment, the continuous oblique
projection `KExpSeparation.projDom`, and uniform repulsion of cone-ordered trajectories.

## Main declarations

- `Dynamics.KExpSeparation.map_domBundle_all`, `Dynamics.KExpSeparation.subspaceInfNorm_pos`,
  `Dynamics.KExpSeparation.subspaceInfNorm_mul_le`,
  `Dynamics.KExpSeparation.exists_uniform_bounds_log_subspaceInfNorm`,
  `Dynamics.KExpSeparation.isBoundedUnder_log_subspaceInfNorm`,
  `Dynamics.KExpSeparation.isCoboundedUnder_log_subspaceInfNorm`,
  `Dynamics.KExpSeparation.isKLyapunovRegular_of_isStationaryPt`.
- `Dynamics.KExpSeparation.norm_fderiv_comp_le_mul_subspaceInfNorm`,
  `Dynamics.KExpSeparation.limsup_log_norm_fderiv_comp_le`,
  `Dynamics.KExpSeparation.notMem_compBundle_of_nonpos_kLyapunovExp`,
  `Dynamics.KExpSeparation.eventually_fderiv_mem_interior_of_notMem_compBundle`.
- `Dynamics.KExpSeparation.projDom`, `Dynamics.KExpSeparation.continuous_projDom`,
  `Dynamics.KExpSeparation.projDom_fderiv_eq`,
  `Dynamics.KExpSeparation.exists_pos_frequently_norm_sub_ge`.
- `Dynamics.admitsKExpSeparation_univ`, `Dynamics.diagonalLinearFlow`,
  `Dynamics.isConeMonotone_diagonalLinearFlow`,
  `Dynamics.admitsKExpSeparation_diagonalLinearFlow`, `Dynamics.isEmpty_kExpSeparation_flowId`,
  `Dynamics.isEmpty_kExpSeparation_id_fin2`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace Dynamics

private lemma differentiable_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) : Differentiable ℝ (Φ t) :=
  (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero

private lemma continuous_fderiv_flow_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (Φ p.1) p.2) :=
  Continuous.fderiv_one (hΦ.comp (contDiff_fst.fst.prodMk contDiff_snd)) continuous_snd

private lemma continuous_fderiv_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) :
    Continuous (fun x : E ↦ fderiv ℝ (Φ t) x) :=
  (continuous_fderiv_flow_uncurry hΦ).comp (continuous_const.prodMk continuous_id)

private lemma fderiv_flow_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x : E) :
    Injective (fderiv ℝ (Φ t) x) := fun u v huv ↦ by
  have hc := Flow.fderiv_neg_comp (differentiable_flow_apply hΦ (-t) (Φ t x))
    (differentiable_flow_apply hΦ t x)
  simpa using (congrArg (fun L : E →L[ℝ] E ↦ L u) hc).symm.trans
    ((congrArg (fderiv ℝ (Φ (-t)) (Φ t x)) huv).trans (congrArg (fun L : E →L[ℝ] E ↦ L v) hc))

private lemma exists_unit_mem_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} (hW : 1 ≤ Module.finrank ℝ W) :
    ((W : Set E) ∩ Metric.sphere 0 1).Nonempty := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) (by omega)
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  have hn : 0 < ‖(w : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw0)
  refine ⟨‖(w : E)‖⁻¹ • (w : E), W.smul_mem _ w.2, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

private lemma subspaceInfNorm_le_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {W : Submodule ℝ E} (hW : 1 ≤ Module.finrank ℝ W) :
    subspaceInfNorm L W ≤ ‖L‖ := by
  obtain ⟨v, hvW, hvS⟩ := exists_unit_mem_submodule hW
  rw [mem_sphere_zero_iff_norm] at hvS
  exact (subspaceInfNorm_le_norm L hvW hvS).trans (by simpa [hvS] using L.le_opNorm v)

private lemma inv_le_subspaceInfNorm_of_opNorm_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) {W : Submodule ℝ E}
    (hW : 1 ≤ Module.finrank ℝ W) {x : E} {t B : ℝ} (hB : 0 < B)
    (hop : ‖fderiv ℝ (Φ (-t)) (Φ t x)‖ ≤ B) : B⁻¹ ≤ subspaceInfNorm (fderiv ℝ (Φ t) x) W := by
  rw [subspaceInfNorm_def]
  refine le_csInf ((exists_unit_mem_submodule hW).image _) fun _ hy ↦ ?_
  rcases hy with ⟨v, ⟨-, hvS⟩, rfl⟩; rw [mem_sphere_zero_iff_norm] at hvS
  have hc := Flow.fderiv_neg_comp (differentiable_flow_apply hΦ (-t) (Φ t x))
    (differentiable_flow_apply hΦ t x)
  have hid : fderiv ℝ (Φ (-t)) (Φ t x) (fderiv ℝ (Φ t) x v) = v :=
    congrArg (fun L : E →L[ℝ] E ↦ L v) hc
  refine (inv_le_iff_one_le_mul₀' hB).mpr ?_
  calc (1 : ℝ) = ‖fderiv ℝ (Φ (-t)) (Φ t x) (fderiv ℝ (Φ t) x v)‖ := by rw [hid, hvS]
    _ ≤ ‖fderiv ℝ (Φ (-t)) (Φ t x)‖ * ‖fderiv ℝ (Φ t) x v‖ := (fderiv ℝ (Φ (-t)) _).le_opNorm _
    _ ≤ B * ‖fderiv ℝ (Φ t) x v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)

private lemma opNorm_fderiv_nat_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) {A : Set E} (hA : IsInvariant Φ A) {C : ℝ}
    (hC1 : 1 ≤ C) (hC : ∀ y ∈ A, ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (Φ s) y‖ ≤ C) (ε : ℝ)
    (hε : ε ∈ Icc (-1 : ℝ) 1) : ∀ (m : ℕ) {y : E}, y ∈ A → ‖fderiv ℝ (Φ ((m : ℝ) * ε)) y‖ ≤ C ^ m
  | 0, _, _ => by simp [Φ.map_zero, ContinuousLinearMap.norm_id_le]
  | m + 1, y, hy => by
      have hsplit : ((m + 1 : ℕ) : ℝ) * ε = ε + (m : ℝ) * ε := by push_cast; ring
      rw [hsplit, Flow.fderiv_add (differentiable_flow_apply hΦ ε _)
        (differentiable_flow_apply hΦ ((m : ℝ) * ε) y), pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hC _ (hA _ hy) ε hε) (opNorm_fderiv_nat_le hΦ hA hC1 hC ε hε m hy)
          (norm_nonneg _) (zero_le_one.trans hC1))

private lemma opNorm_fderiv_le_pow_floor_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) {A : Set E} (hA : IsInvariant Φ A) {C : ℝ}
    (hC1 : 1 ≤ C) (hC : ∀ y ∈ A, ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (Φ s) y‖ ≤ C) {y : E}
    (hy : y ∈ A) (t : ℝ) : ‖fderiv ℝ (Φ t) y‖ ≤ C ^ (⌊|t|⌋₊ + 1) := by
  set m : ℕ := ⌊|t|⌋₊
  have hm_le : (m : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  have ht_lt : |t| < (m : ℝ) + 1 := Nat.lt_floor_add_one |t|
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hm_le ht_lt
    rw [show t = (t - m) + (m : ℝ) * 1 by ring, Flow.fderiv_add (differentiable_flow_apply hΦ _ _)
      (differentiable_flow_apply hΦ _ y), pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC _ (hA _ hy) (t - m) ⟨by linarith, by linarith⟩)
        (opNorm_fderiv_nat_le hΦ hA hC1 hC 1 ⟨by norm_num, le_rfl⟩ m hy)
        (norm_nonneg _) (zero_le_one.trans hC1))
  · rw [abs_of_neg ht0] at hm_le ht_lt
    rw [show t = (t + m) + (m : ℝ) * (-1) by ring, Flow.fderiv_add
      (differentiable_flow_apply hΦ _ _) (differentiable_flow_apply hΦ _ y), pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC _ (hA _ hy) (t + m) ⟨by linarith, by linarith⟩)
        (opNorm_fderiv_nat_le hΦ hA hC1 hC (-1) ⟨le_rfl, by norm_num⟩ m hy)
        (norm_nonneg _) (zero_le_one.trans hC1))

private lemma exists_opNorm_fderiv_Icc_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) {A : Set E} (hA : IsCompact A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ A, ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (Φ s) y‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc.prod hA).image
    (continuous_fderiv_flow_uncurry hΦ).norm).bddAbove
  exact ⟨max 1 C₀, le_max_left 1 C₀, fun y hy s hs ↦
    (hC₀ ⟨(s, y), ⟨hs, hy⟩, rfl⟩).trans (le_max_right 1 C₀)⟩

private lemma mem_toEuclidean_iff_starProjectionMap {r N : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ r N) (u : EuclideanSpace ℝ (Fin N)) :
    u ∈ V.toEuclidean ↔ TauCeti.finiteGrassmannian.starProjectionMap V u = u := by
  rw [← TauCeti.finiteGrassmannian.range_starProjectionMap V, LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨u, h⟩⟩
  change TauCeti.finiteGrassmannian.starProjectionMap V w = u at hw
  have hidem := TauCeti.finiteGrassmannian.isIdempotentElem_starProjectionMap V
  have hmul : TauCeti.finiteGrassmannian.starProjectionMap V
      (TauCeti.finiteGrassmannian.starProjectionMap V w) =
      TauCeti.finiteGrassmannian.starProjectionMap V w :=
    congrArg (fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ T w) hidem
  rw [← hw, hmul]

namespace KExpSeparation

variable {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}

/-! ### 1. Positivity guards, supermultiplicativity, uniform bounds, and stationary regularity -/

/-- All-time invariance $D_x \Phi_t(E_x) = E_{\Phi_t(x)}$ for every $t \in \mathbb{R}$ and $x \in K$
along an invariant set $K$. -/
theorem map_domBundle_all (S : KExpSeparation k n Φ K) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hK_inv : IsInvariant Φ K) (x : K) (t : ℝ) :
    Submodule.map (fderiv ℝ (Φ t) x.1).toLinearMap (S.domBundle x).toEuclidean =
      (S.domBundle ⟨Φ t x.1, hK_inv t x.2⟩).toEuclidean := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · set x' : K := ⟨Φ t x.1, hK_inv t x.2⟩
    have hx_back : Φ (-t) x'.1 ∈ K := by simp [x', Φ.map_neg_apply_map]
    have hneg := S.map_domBundle x' (neg_pos.mpr ht) hx_back
    rw [show (⟨Φ (-t) x'.1, hx_back⟩ : K) = x from Subtype.ext (Φ.map_neg_apply_map t x.1)] at hneg
    have hcomp : (fderiv ℝ (Φ t) x.1).toLinearMap.comp
        (fderiv ℝ (Φ (-t)) x'.1).toLinearMap = LinearMap.id := LinearMap.ext fun v ↦ by
      have hc := Flow.fderiv_comp_neg (differentiable_flow_apply hΦ (-t) (Φ t x.1))
        (differentiable_flow_apply hΦ t x.1)
      exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v) hc
    rw [← hneg, ← Submodule.map_comp, hcomp, Submodule.map_id]
  · rw [show (⟨Φ 0 x.1, hK_inv 0 x.2⟩ : K) = x from Subtype.ext (Φ.map_zero_apply x.1),
      Φ.map_zero, fderiv_id]
    exact Submodule.map_id _
  · exact S.map_domBundle x ht (hK_inv t x.2)

/-- For every $x \in K$ and $t \in \mathbb{R}$, $m(D_x \Phi_t|_{E_x}) > 0$. -/
theorem subspaceInfNorm_pos (S : KExpSeparation k n Φ K) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (x : K) (t : ℝ) : 0 < subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean := by
  set W := (S.domBundle x).toEuclidean
  have hfin : 1 ≤ Module.finrank ℝ W := by
    rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
  have hne := exists_unit_mem_submodule hfin
  obtain ⟨v₀, hv₀, hmin⟩ := ((isCompact_sphere 0 1).inter_left
    (Submodule.isClosed_of_finiteDimensional W)).exists_isMinOn hne
      ((fderiv ℝ (Φ t) x.1).continuous.norm).continuousOn
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hs := hv₀.2; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hs; exact zero_ne_one hs
  have hpos : 0 < ‖fderiv ℝ (Φ t) x.1 v₀‖ := norm_pos_iff.mpr fun h0 ↦
    hv₀_ne (fderiv_flow_injective hΦ t x.1 (h0.trans (map_zero _).symm))
  rw [subspaceInfNorm_def]
  exact hpos.trans_le (le_csInf (hne.image _) fun _ hy ↦ by
    rcases hy with ⟨v, hv, rfl⟩; exact hmin hv)

/-- Supermultiplicativity $m(D_{\Phi_t(x)} \Phi_s|_{E_{\Phi_t(x)}}) \cdot m(D_x \Phi_t|_{E_x}) \le
m(D_x \Phi_{t+s}|_{E_x})$ along $K$. -/
theorem subspaceInfNorm_mul_le (S : KExpSeparation k n Φ K) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hK_inv : IsInvariant Φ K) (x : K) (t s : ℝ) :
    subspaceInfNorm (fderiv ℝ (Φ s) (Φ t x.1))
        (S.domBundle ⟨Φ t x.1, hK_inv t x.2⟩).toEuclidean *
      subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean ≤
      subspaceInfNorm (fderiv ℝ (Φ (t + s)) x.1) (S.domBundle x).toEuclidean := by
  have hfin : 1 ≤ Module.finrank ℝ (S.domBundle x).toEuclidean := by
    rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
  rw [subspaceInfNorm_def (fderiv ℝ (Φ (t + s)) x.1)]
  refine le_csInf ((exists_unit_mem_submodule hfin).image _) fun _ hy ↦ ?_
  rcases hy with ⟨v, ⟨hvW, hvS⟩, rfl⟩; rw [mem_sphere_zero_iff_norm] at hvS
  have hchain : fderiv ℝ (Φ (t + s)) x.1 v = fderiv ℝ (Φ s) (Φ t x.1) (fderiv ℝ (Φ t) x.1 v) := by
    rw [add_comm t s, Flow.fderiv_add (differentiable_flow_apply hΦ s (Φ t x.1))
      (differentiable_flow_apply hΦ t x.1), ContinuousLinearMap.comp_apply]
  have hv₂ : fderiv ℝ (Φ t) x.1 v ∈ (S.domBundle ⟨Φ t x.1, hK_inv t x.2⟩).toEuclidean := by
    rw [← S.map_domBundle_all hΦ hK_inv x t]; exact Submodule.mem_map_of_mem hvW
  dsimp only; rw [hchain]
  exact (mul_le_mul_of_nonneg_left (subspaceInfNorm_le_norm _ hvW hvS)
    (subspaceInfNorm_nonneg _ _)).trans (subspaceInfNorm_mul_norm_le _ hv₂)

/-- Uniform two-sided bounds $a \le t^{-1} \log m(D_x \Phi_t|_{E_x}) \le b$ for all $x \in K$ and
$t \ge 1$ along a compact $\Phi$-invariant set $K$. -/
theorem exists_uniform_bounds_log_subspaceInfNorm (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ (x : K) ⦃t : ℝ⦄, 1 ≤ t →
      a ≤ Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t ∧
        Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t ≤ b := by
  obtain ⟨C, hC1, hC⟩ := exists_opNorm_fderiv_Icc_bound hΦ hK_compact
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  refine ⟨-(2 * Real.log C), 2 * Real.log C, by linarith, fun x t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  set W := (S.domBundle x).toEuclidean
  have hfin : 1 ≤ Module.finrank ℝ W := by
    rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
  have hm1_le_2t : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * t := by
    have h1mR : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht)
    push_cast; linarith [Nat.floor_le ht_pos.le]
  have hop_pos : ‖fderiv ℝ (Φ t) x.1‖ ≤ C ^ (⌊t⌋₊ + 1) := by
    simpa [abs_of_pos ht_pos] using opNorm_fderiv_le_pow_floor_abs hΦ hK_inv hC1 hC x.2 t
  have hop_neg : ‖fderiv ℝ (Φ (-t)) (Φ t x.1)‖ ≤ C ^ (⌊t⌋₊ + 1) := by
    simpa [abs_neg, abs_of_pos ht_pos] using
      opNorm_fderiv_le_pow_floor_abs hΦ hK_inv hC1 hC (hK_inv t x.2) (-t)
  have hpow_pos : 0 < C ^ (⌊t⌋₊ + 1) := pow_pos hCpos _
  refine ⟨(le_div_iff₀ ht_pos).mpr ?_, (div_le_iff₀ ht_pos).mpr ?_⟩
  · calc -(2 * Real.log C) * t = -(2 * t * Real.log C) := by ring
      _ ≤ -(((⌊t⌋₊ + 1 : ℕ) : ℝ) * Real.log C) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hm1_le_2t hlogC)
      _ = Real.log ((C ^ (⌊t⌋₊ + 1))⁻¹) := by rw [Real.log_inv, Real.log_pow]
      _ ≤ Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) W) :=
          Real.log_le_log (inv_pos.mpr hpow_pos)
            (inv_le_subspaceInfNorm_of_opNorm_neg hΦ hfin hpow_pos hop_neg)
  · calc Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) W)
        ≤ Real.log (C ^ (⌊t⌋₊ + 1)) :=
          Real.log_le_log (S.subspaceInfNorm_pos hΦ x t)
            ((subspaceInfNorm_le_opNorm _ hfin).trans hop_pos)
      _ = ((⌊t⌋₊ + 1 : ℕ) : ℝ) * Real.log C := Real.log_pow C _
      _ ≤ 2 * Real.log C * t := by
          linarith [mul_le_mul_of_nonneg_right hm1_le_2t hlogC]

/-- Upper boundedness of $t \mapsto t^{-1} \log m(D_x \Phi_t|_{E_x})$ along `Filter.atTop`. -/
theorem isBoundedUnder_log_subspaceInfNorm (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (x : K) : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t) := by
  obtain ⟨_, b, -, hb⟩ := S.exists_uniform_bounds_log_subspaceInfNorm hΦ hK_compact hK_inv
  exact ⟨b, eventually_map.mpr <| (eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ (hb x ht).2⟩

/-- Lower coboundedness of $t \mapsto t^{-1} \log m(D_x \Phi_t|_{E_x})$ along `Filter.atTop`. -/
theorem isCoboundedUnder_log_subspaceInfNorm (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (x : K) : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t) := by
  obtain ⟨a, _, -, ha⟩ := S.exists_uniform_bounds_log_subspaceInfNorm hΦ hK_compact hK_inv
  exact IsCoboundedUnder.of_frequently_ge <|
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ (ha x ht).1).frequently

private lemma tendsto_div_atTop_of_subadditive_real {g : ℝ → ℝ}
    (hsub : ∀ t s : ℝ, g (t + s) ≤ g t + g s) {B : ℝ} (hIcc : ∀ r ∈ Icc (0 : ℝ) 1, g r ≤ B)
    (hbdd : BddBelow (range fun m : ℕ ↦ g m / m)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 L) := by
  have hu : Subadditive (fun m : ℕ ↦ g m) := fun m₁ m₂ ↦ by simpa [Nat.cast_add] using hsub m₁ m₂
  have htend_nat := hu.tendsto_lim hbdd
  have hinv_t : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) := by
    simpa only [id_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id
  have hfloor_div : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv_t) tendsto_const_nhds
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [one_sub_div ht.ne', div_le_div_iff_of_pos_right ht]; linarith [Nat.lt_floor_add_one t])
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (div_le_one ht).mpr (Nat.floor_le ht.le))
  have hsucc_div : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hfloor_div.add hinv_t
  have hlow_lim : Tendsto
      (fun t : ℝ ↦ (g (⌊t⌋₊ + 1 : ℕ) / ((⌊t⌋₊ + 1 : ℕ) : ℝ)) * (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) -
        B / t) atTop (𝓝 hu.lim) := by
    simpa using (((htend_nat.comp (tendsto_add_atTop_nat 1)).comp tendsto_nat_floor_atTop).mul
      hsucc_div).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hhigh_lim : Tendsto
      (fun t : ℝ ↦ (g ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t) + B / t) atTop (𝓝 hu.lim) := by
    simpa using ((htend_nat.comp tendsto_nat_floor_atTop).mul hfloor_div).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  refine ⟨hu.lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hm1_ne : (((⌊t⌋₊ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hr₂ : (((⌊t⌋₊ + 1 : ℕ) : ℝ) - t) ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := (Nat.lt_floor_add_one t).le; push_cast; linarith,
        by push_cast; linarith [Nat.floor_le ht_pos.le]⟩
    have hle : g (⌊t⌋₊ + 1 : ℕ) - B ≤ g t := by
      have hs := hsub t (((⌊t⌋₊ + 1 : ℕ) : ℝ) - t)
      rw [add_sub_cancel] at hs; linarith [hIcc _ hr₂]
    exact (by field_simp [hm1_ne, ht_pos.ne'] : _ = (g (⌊t⌋₊ + 1 : ℕ) - B) / t).trans_le
      (div_le_div_of_nonneg_right hle ht_pos.le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hm_ne : (⌊t⌋₊ : ℝ) ≠ 0 := by
      have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht); exact_mod_cast (by omega : ⌊t⌋₊ ≠ 0)
    have hr₁ : (t - (⌊t⌋₊ : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le ht_pos.le), by linarith [Nat.lt_floor_add_one t]⟩
    have hle : g t ≤ g ⌊t⌋₊ + B := by
      have hs := hsub (⌊t⌋₊ : ℝ) (t - (⌊t⌋₊ : ℝ))
      rw [add_sub_cancel] at hs; linarith [hIcc _ hr₁]
    exact (div_le_div_of_nonneg_right hle ht_pos.le).trans_eq (by field_simp [hm_ne, ht_pos.ne'])

/-- Every stationary point $z \in K \cap \mathcal{E}(\Phi)$ is Lyapunov-regular for $S$. -/
theorem isKLyapunovRegular_of_isStationaryPt (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_inv : IsInvariant Φ K) {z : K}
    (hz : Φ.IsStationaryPt z.1) : S.IsKLyapunovRegular z := by
  set W := (S.domBundle z).toEuclidean
  set g : ℝ → ℝ := fun t ↦ -Real.log (subspaceInfNorm (fderiv ℝ (Φ t) z.1) W)
  have hsub : ∀ t s : ℝ, g (t + s) ≤ g t + g s := fun t s ↦ by
    have hmul := S.subspaceInfNorm_mul_le hΦ hK_inv z t s
    have h1 : subspaceInfNorm (fderiv ℝ (Φ s) (Φ t z.1))
        (S.domBundle ⟨Φ t z.1, hK_inv t z.2⟩).toEuclidean =
        subspaceInfNorm (fderiv ℝ (Φ s) z.1) W := by
      rw [show (⟨Φ t z.1, hK_inv t z.2⟩ : K) = z from Subtype.ext (hz t)]; congr 2; exact hz t
    rw [h1] at hmul
    have hps := S.subspaceInfNorm_pos hΦ z s
    have hpt := S.subspaceInfNorm_pos hΦ z t
    have hlog := Real.log_le_log (mul_pos hps hpt) hmul
    rw [Real.log_mul hps.ne' hpt.ne'] at hlog; dsimp only [g]; linarith
  have hstat_inv : IsInvariant Φ {z.1} := fun t _ hy ↦ by
    rw [mem_singleton_iff] at hy ⊢; rw [hy]; exact hz t
  obtain ⟨C, hC1, hC⟩ := exists_opNorm_fderiv_Icc_bound hΦ isCompact_singleton
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hfin : 1 ≤ Module.finrank ℝ W := by
    rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
  have hIcc : ∀ r ∈ Icc (0 : ℝ) 1, g r ≤ Real.log C := fun r hr ↦ by
    have hop : ‖fderiv ℝ (Φ (-r)) (Φ r z.1)‖ ≤ C := by
      rw [hz r]; exact hC z.1 rfl (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hlog := Real.log_le_log (inv_pos.mpr hCpos)
      (inv_le_subspaceInfNorm_of_opNorm_neg hΦ hfin hCpos hop)
    rw [Real.log_inv] at hlog; dsimp only [g]; linarith
  have hbdd : BddBelow (range fun m : ℕ ↦ g m / m) := by
    refine ⟨-Real.log C, ?_⟩; rintro _ ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Real.log_nonneg hC1]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hop : subspaceInfNorm (fderiv ℝ (Φ (m : ℝ)) z.1) W ≤ C ^ m :=
        (subspaceInfNorm_le_opNorm _ hfin).trans
          (by simpa using opNorm_fderiv_nat_le hΦ hstat_inv hC1 hC 1 ⟨by norm_num, le_rfl⟩ m rfl)
      have hlog := Real.log_le_log (S.subspaceInfNorm_pos hΦ z m) hop
      rw [Real.log_pow] at hlog; rw [le_div_iff₀ hm_pos]; dsimp only [g]; linarith
  obtain ⟨L, hL⟩ := tendsto_div_atTop_of_subadditive_real hsub hIcc hbdd
  rw [S.isKLyapunovRegular_iff_exists_tendsto]
  exact ⟨-L, by simpa [g, neg_div] using hL.neg⟩

/-! ### 2. Complementary exponential decay and asymptotic cone alignment -/

/-- Pointwise exponential domination estimate $\|D_z \Phi_t(w)\| \le M \|w\| \gamma^t
m(D_z \Phi_t|_{E_z})$ for every $w \in F_z$ and $t \ge 0$. -/
theorem norm_fderiv_comp_le_mul_subspaceInfNorm (S : KExpSeparation k n Φ K) (z : K)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (S.compBundle z).toEuclidean) {t : ℝ} (ht : 0 ≤ t) :
    ‖fderiv ℝ (Φ t) z.1 w‖ ≤ S.constM * ‖w‖ * S.rate ^ t *
      subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set w₁ := ‖w‖⁻¹ • w
    have hw₁_mem : w₁ ∈ (S.compBundle z).toEuclidean := (S.compBundle z).toEuclidean.smul_mem _ hw
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']
    have hfac_pos : 0 < S.constM * S.rate ^ t :=
      mul_pos S.constM_pos (Real.rpow_pos_of_pos S.rate_pos t)
    have hfin : 1 ≤ Module.finrank ℝ (S.domBundle z).toEuclidean := by
      rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
    have hinf : ‖fderiv ℝ (Φ t) z.1 w₁‖ / (S.constM * S.rate ^ t) ≤
        subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean := by
      rw [subspaceInfNorm_def]
      refine le_csInf ((exists_unit_mem_submodule hfin).image _) fun _ hy ↦ ?_
      rcases hy with ⟨v, ⟨hvE, hvS⟩, rfl⟩; rw [mem_sphere_zero_iff_norm] at hvS
      exact (div_le_iff₀' hfac_pos).mpr (S.norm_fderiv_comp_le z hw₁_mem hw₁_norm hvE hvS ht)
    have hw₁_le : ‖w‖⁻¹ * ‖fderiv ℝ (Φ t) z.1 w‖ ≤ S.constM * S.rate ^ t *
        subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean := by
      simpa [w₁, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le)] using
        (div_le_iff₀' hfac_pos).mp hinf
    exact ((inv_mul_le_iff₀ hwn_pos).mp hw₁_le).trans_eq (by ring)

/-- Complementary Lyapunov decay: for every $z \in K$ and nonzero $w \in F_z$,
$\limsup_{t \to \infty} t^{-1} \log \|D_z \Phi_t(w)\| \le \lambda_{k, z} + \log \gamma$. -/
theorem limsup_log_norm_fderiv_comp_le (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (z : K) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (S.compBundle z).toEuclidean) (hw0 : w ≠ 0) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log ‖fderiv ℝ (Φ t) z.1 w‖ / t : ℝ) : EReal)) Filter.atTop ≤
      ((S.kLyapunovExp z + Real.log S.rate : ℝ) : EReal) := by
  set L : ℝ := S.kLyapunovExp z + Real.log S.rate
  rw [limsup_le_iff]; intro c hc
  obtain ⟨ε, hε, hLε⟩ : ∃ ε > (0 : ℝ), ((L + 2 * ε : ℝ) : EReal) ≤ c := by
    induction c with
    | bot => exact False.elim (not_lt_bot hc)
    | coe r =>
      have hLr : L < r := EReal.coe_lt_coe_iff.mp hc
      exact ⟨(r - L) / 2, by linarith, EReal.coe_le_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨1, one_pos, le_top⟩
  have hev_dom := eventually_lt_of_limsup_lt (by linarith : S.kLyapunovExp z < S.kLyapunovExp z + ε)
    (S.isBoundedUnder_log_subspaceInfNorm hΦ hK_compact hK_inv z)
  have hev_const : ∀ᶠ t : ℝ in atTop, Real.log (S.constM * ‖w‖) / t < ε :=
    ((tendsto_const_nhds (x := Real.log (S.constM * ‖w‖))).div_atTop tendsto_id).eventually
      (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_dom, hev_const] with t ht hdom hconst
  have hfw_pos : 0 < ‖fderiv ℝ (Φ t) z.1 w‖ := norm_pos_iff.mpr fun h0 ↦
    hw0 (fderiv_flow_injective hΦ t z.1 (h0.trans (map_zero _).symm))
  have hMw_pos : 0 < S.constM * ‖w‖ := mul_pos S.constM_pos (norm_pos_iff.mpr hw0)
  have hrt_pos : 0 < S.rate ^ t := Real.rpow_pos_of_pos S.rate_pos t
  have hm_pos := S.subspaceInfNorm_pos hΦ z t
  have hlog := Real.log_le_log hfw_pos (S.norm_fderiv_comp_le_mul_subspaceInfNorm z hw ht.le)
  rw [Real.log_mul (mul_pos hMw_pos hrt_pos).ne' hm_pos.ne',
    Real.log_mul hMw_pos.ne' hrt_pos.ne', Real.log_rpow S.rate_pos] at hlog
  have hdiv_le : Real.log ‖fderiv ℝ (Φ t) z.1 w‖ / t ≤ Real.log (S.constM * ‖w‖) / t +
      Real.log S.rate +
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) z.1) (S.domBundle z).toEuclidean) / t :=
    (div_le_div_of_nonneg_right hlog ht.le).trans_eq (by field_simp [ht.ne'])
  exact (EReal.coe_lt_coe_iff.mpr (by dsimp only [L]; linarith)).trans_le hLε

/-- If $\lambda_{k, z} \le 0$ and a nonzero vector $v$ satisfies
$\limsup_{t \to \infty} t^{-1} \log \|D_z \Phi_t(v)\| \ge 0$, then $v \notin F_z$. -/
theorem notMem_compBundle_of_nonpos_kLyapunovExp (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    {z : K} (hz : S.kLyapunovExp z ≤ 0) {v : EuclideanSpace ℝ (Fin n)} (hv0 : v ≠ 0)
    (hlim : 0 ≤ Filter.limsup
      (fun t : ℝ ↦ ((Real.log ‖fderiv ℝ (Φ t) z.1 v‖ / t : ℝ) : EReal)) Filter.atTop) :
    v ∉ (S.compBundle z).toEuclidean := fun hv ↦ by
  have hle := hlim.trans (S.limsup_log_norm_fderiv_comp_le hΦ hK_compact hK_inv z hv hv0)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  linarith [Real.log_neg S.rate_pos S.rate_lt_one]

/-- Cone velocity alignment: if $S$ is associated with a $k$-cone $C$ and $v \notin F_z$, there
exists $T > 0$ such that $D_z \Phi_t(v) \in \mathrm{int}(C) \setminus \{0\}$ for all $t > T$. -/
theorem eventually_fderiv_mem_interior_of_notMem_compBundle (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsKCone k C) (hSC : S.IsAssociatedWithCone C)
    (z : K) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∉ (S.compBundle z).toEuclidean) :
    ∃ T > (0 : ℝ), ∀ t > T, fderiv ℝ (Φ t) z.1 v ∈ interior C \ {0} := by
  have hv_sup : v ∈ (S.domBundle z).toEuclidean ⊔ (S.compBundle z).toEuclidean := by
    rw [(S.isCompl z).sup_eq_top]; trivial
  obtain ⟨uE, huE, uF, huF, rfl⟩ := Submodule.mem_sup.mp hv_sup
  have huE_ne : uE ≠ 0 := fun h0 ↦ hv (by simpa [h0] using huF)
  have huE_pos : 0 < ‖uE‖ := norm_pos_iff.mpr huE_ne
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  set Z : Set (K × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {p | TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle p.1) p.2.1 = p.2.1}
  have hZ_closed : IsClosed Z := isClosed_eq
    ((TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp
      (S.continuous_domBundle.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd))
    (continuous_subtype_val.comp continuous_snd)
  set SigmaE : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun p : K × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ p.2.1) '' Z
  have hSigma_sub : SigmaE ⊆ interior C := by
    rintro _ ⟨⟨x, u, huS⟩, huZ, rfl⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at huS; exact zero_ne_one huS
    exact (hSC.isKProbe_domBundle x).diff_zero_subset_interior
      ⟨(mem_toEuclidean_iff_starProjectionMap (S.domBundle x) u).mpr huZ, hu_ne⟩
  obtain ⟨r₀, hr₀, hthick⟩ := (hZ_closed.isCompact.image
    (continuous_subtype_val.comp continuous_snd)).exists_cthickening_subset_open
      isOpen_interior hSigma_sub
  have htend : Tendsto (fun t : ℝ ↦ S.constM * (‖uF‖ / ‖uE‖) * S.rate ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop_of_base_lt_one S.rate (by linarith [S.rate_pos])
      S.rate_lt_one).const_mul (S.constM * (‖uF‖ / ‖uE‖))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (ge_mem_nhds hr₀))
  refine ⟨max 1 T₀, lt_of_lt_of_le one_pos (le_max_left 1 T₀), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (lt_of_lt_of_le one_pos (le_max_left 1 T₀)).trans ht
  set LuE := fderiv ℝ (Φ t) z.1 uE
  set LuF := fderiv ℝ (Φ t) z.1 uF
  have hc_pos : 0 < ‖LuE‖ := norm_pos_iff.mpr fun h0 ↦
    huE_ne (fderiv_flow_injective hΦ t z.1 (h0.trans (map_zero _).symm))
  set y : EuclideanSpace ℝ (Fin n) := ‖LuE‖⁻¹ • LuE
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
  have hy_dom : y ∈ (S.domBundle ⟨Φ t z.1, hK_inv t z.2⟩).toEuclidean := by
    rw [← S.map_domBundle z ht_pos (hK_inv t z.2)]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem huE)
  have hy_Sigma : y ∈ SigmaE :=
    ⟨(⟨Φ t z.1, hK_inv t z.2⟩, ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm⟩),
      (mem_toEuclidean_iff_starProjectionMap _ y).mp hy_dom, rfl⟩
  have hw_le : ‖‖LuE‖⁻¹ • LuF‖ ≤ r₀ := by
    have hLuE_ge := subspaceInfNorm_mul_norm_le (fderiv ℝ (Φ t) z.1) huE
    have hLuF_le := S.norm_fderiv_comp_le_mul_subspaceInfNorm z huF ht_pos.le
    have hfac_nn : 0 ≤ S.constM * (‖uF‖ / ‖uE‖) * S.rate ^ t :=
      mul_nonneg (mul_nonneg S.constM_pos.le (div_nonneg (norm_nonneg _) huE_pos.le))
        (Real.rpow_nonneg S.rate_pos.le t)
    have hmul : ‖LuF‖ ≤ ‖LuE‖ * (S.constM * (‖uF‖ / ‖uE‖) * S.rate ^ t) := by
      have h1 : ‖LuF‖ ≤ (S.constM * (‖uF‖ / ‖uE‖) * S.rate ^ t) * ‖LuE‖ :=
        (hLuF_le.trans_eq (by field_simp [huE_pos.ne'])).trans
          (mul_le_mul_of_nonneg_left hLuE_ge hfac_nn)
      linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    exact ((inv_mul_le_iff₀ hc_pos).mpr hmul).trans (hT₀ t ((le_max_right 1 T₀).trans ht.le))
  have hsum_mem : y + ‖LuE‖⁻¹ • LuF ∈ interior C :=
    hthick (Metric.mem_cthickening_of_dist_le _ y r₀ SigmaE hy_Sigma
      (by simpa [dist_eq_norm] using hw_le))
  have hscale : fderiv ℝ (Φ t) z.1 (uE + uF) = ‖LuE‖ • (y + ‖LuE‖⁻¹ • LuF) := by
    rw [map_add, smul_add, smul_inv_smul₀ hc_pos.ne', smul_inv_smul₀ hc_pos.ne']
  have hv_ne : uE + uF ≠ 0 := fun h0 ↦ hv (h0 ▸ (S.compBundle z).toEuclidean.zero_mem)
  exact ⟨hscale ▸ hC.smul_mem_interior hsum_mem hc_pos.ne',
    fun h0 ↦ hv_ne (fderiv_flow_injective hΦ t z.1 (h0.trans (map_zero _).symm))⟩

/-! ### 3. Continuous oblique projection and uniform repulsion of ordered trajectories -/

private noncomputable def obliqueDenom (S : KExpSeparation k n Φ K) (z : K) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let P := TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
  let Q := TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - Q).comp P +
    Q.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - P)

private lemma continuous_obliqueDenom (S : KExpSeparation k n Φ K) :
    Continuous (obliqueDenom S) := by
  have hP := TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_domBundle
  have hQ := TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_compBundle
  exact ((continuous_const.sub hQ).clm_comp hP).add (hQ.clm_comp (continuous_const.sub hP))

private lemma injective_obliqueDenom (S : KExpSeparation k n Φ K) (z : K) :
    Injective (obliqueDenom S z) := by
  change Injective (obliqueDenom S z).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu; rw [LinearMap.mem_ker] at hu
  set P := TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
  set Q := TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)
  set a := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - Q) (P u)
  set b := Q ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - P) u)
  have hab : a + b = 0 := hu
  have hb_F : b ∈ (S.compBundle z).toEuclidean := by
    rw [← TauCeti.finiteGrassmannian.range_starProjectionMap (S.compBundle z)]
    exact LinearMap.mem_range_self _ _
  have ha_orth : a ∈ (S.compBundle z).toEuclideanᗮ := by
    rw [← TauCeti.finiteGrassmannian.ker_starProjectionMap (S.compBundle z), LinearMap.mem_ker]
    have hidem := TauCeti.finiteGrassmannian.isIdempotentElem_starProjectionMap (S.compBundle z)
    have hQQ : Q (Q (P u)) = Q (P u) :=
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T (P u)) hidem
    simp [a, Q, map_sub, hQQ]
  have ha0 : a = 0 := by
    have hmem : a ∈ (S.compBundle z).toEuclidean ⊓ (S.compBundle z).toEuclideanᗮ :=
      ⟨(eq_neg_of_add_eq_zero_left hab) ▸ (S.compBundle z).toEuclidean.neg_mem hb_F, ha_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hPu_E : P u ∈ (S.domBundle z).toEuclidean := by
    rw [← TauCeti.finiteGrassmannian.range_starProjectionMap (S.domBundle z)]
    exact LinearMap.mem_range_self _ _
  have hPu_F : P u ∈ (S.compBundle z).toEuclidean := by
    have hPQ : P u = Q (P u) := sub_eq_zero.mp (by simpa [a] using ha0)
    rw [hPQ, ← TauCeti.finiteGrassmannian.range_starProjectionMap (S.compBundle z)]
    exact LinearMap.mem_range_self _ _
  have hPu0 : P u = 0 := by
    have hmem : P u ∈ (S.domBundle z).toEuclidean ⊓ (S.compBundle z).toEuclidean := ⟨hPu_E, hPu_F⟩
    rwa [(S.isCompl z).inf_eq_bot, Submodule.mem_bot] at hmem
  have hu_Eorth : u ∈ (S.domBundle z).toEuclideanᗮ := by
    rwa [← TauCeti.finiteGrassmannian.ker_starProjectionMap (S.domBundle z), LinearMap.mem_ker]
  have hu_Forth : u ∈ (S.compBundle z).toEuclideanᗮ := by
    rw [← TauCeti.finiteGrassmannian.ker_starProjectionMap (S.compBundle z), LinearMap.mem_ker]
    simpa [b, ha0, hPu0] using hab
  have hu_sup : u ∈ (S.domBundle z).toEuclidean ⊔ (S.compBundle z).toEuclidean := by
    rw [(S.isCompl z).sup_eq_top]; trivial
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := Submodule.mem_sup.mp hu_sup
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  calc inner ℝ u u = inner ℝ u₁ u + inner ℝ u₂ u := by rw [← hu_sum, inner_add_left]
    _ = 0 := by
      rw [Submodule.inner_right_of_mem_orthogonal hu₁ hu_Eorth,
        Submodule.inner_right_of_mem_orthogonal hu₂ hu_Forth, add_zero]

private noncomputable def obliqueDenomUnit (S : KExpSeparation k n Φ K) (z : K) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ := by
  have hinj : Injective (obliqueDenom S z).toLinearMap := injective_obliqueDenom S z
  let e := LinearEquiv.ofBijective (obliqueDenom S z).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨obliqueDenom S z, e.symm.toLinearMap.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v⟩

private lemma ringInverse_obliqueDenom_apply (S : KExpSeparation k n Φ K) (z : K)
    (v : EuclideanSpace ℝ (Fin n)) : Ring.inverse (obliqueDenom S z) (obliqueDenom S z v) = v :=
  congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T v)
    (Ring.inverse_mul_cancel (obliqueDenom S z) ⟨obliqueDenomUnit S z, rfl⟩)

/-- The continuous oblique projection $\pi_{E_z} : \mathbb{R}^n \to \mathbb{R}^n$ onto
$(S.\mathrm{domBundle}\,z)$ along $(S.\mathrm{compBundle}\,z)$ for $z \in K$. -/
noncomputable def projDom (S : KExpSeparation k n Φ K) (z : K) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let P := TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
  let Q := TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)
  P.comp ((Ring.inverse (obliqueDenom S z)).comp
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - Q))

theorem projDom_def (S : KExpSeparation k n Φ K) (z : K) :
    S.projDom z =
      (TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)).comp
        ((Ring.inverse
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
              TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)).comp
            (TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)) +
            (TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
                TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
            TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z))) := by rfl

/-- Continuity of the oblique projection family $z \mapsto \pi_{E_z}$ on $K$. -/
@[fun_prop]
theorem continuous_projDom (S : KExpSeparation k n Φ K) : Continuous S.projDom := by
  have hP := TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_domBundle
  have hQ := TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_compBundle
  have hinv : Continuous fun z : K ↦ Ring.inverse (obliqueDenom S z) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (show ContinuousAt Ring.inverse (obliqueDenom S z) from
        NormedRing.inverse_continuousAt (obliqueDenomUnit S z)).comp
        (continuous_obliqueDenom S).continuousAt
  exact hP.clm_comp (hinv.clm_comp (continuous_const.sub hQ))

/-- Every image vector $\pi_{E_z}(u)$ belongs to $(S.\mathrm{domBundle}\,z)$. -/
theorem projDom_mem_domBundle (S : KExpSeparation k n Φ K) (z : K)
    (u : EuclideanSpace ℝ (Fin n)) : S.projDom z u ∈ (S.domBundle z).toEuclidean := by
  rw [← TauCeti.finiteGrassmannian.range_starProjectionMap (S.domBundle z)]
  exact LinearMap.mem_range_self _ _

/-- The oblique projection $\pi_{E_z}$ acts as the identity on $(S.\mathrm{domBundle}\,z)$. -/
theorem projDom_eq_self (S : KExpSeparation k n Φ K) (z : K) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (S.domBundle z).toEuclidean) : S.projDom z v = v := by
  have hPv := (mem_toEuclidean_iff_starProjectionMap (S.domBundle z) v).mp hv
  have hDv : obliqueDenom S z v = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)) v := by
    simp [obliqueDenom, hPv]
  change TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
    (Ring.inverse (obliqueDenom S z) ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z)) v)) = v
  rw [← hDv, ringInverse_obliqueDenom_apply S z v, hPv]

/-- The oblique projection $\pi_{E_z}$ vanishes on $(S.\mathrm{compBundle}\,z)$. -/
theorem projDom_eq_zero (S : KExpSeparation k n Φ K) (z : K) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (S.compBundle z).toEuclidean) : S.projDom z w = 0 := by
  have hQw := (mem_toEuclidean_iff_starProjectionMap (S.compBundle z) w).mp hw
  change TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
    (Ring.inverse (obliqueDenom S z)
      (w - TauCeti.finiteGrassmannian.starProjectionMap (S.compBundle z) w)) = 0
  rw [hQw, sub_self, map_zero, map_zero]

attribute [irreducible] projDom

/-- The complementary component $u - \pi_{E_z}(u)$ belongs to $(S.\mathrm{compBundle}\,z)$. -/
theorem sub_projDom_mem_compBundle (S : KExpSeparation k n Φ K) (z : K)
    (u : EuclideanSpace ℝ (Fin n)) : u - S.projDom z u ∈ (S.compBundle z).toEuclidean := by
  have hu_sup : u ∈ (S.domBundle z).toEuclidean ⊔ (S.compBundle z).toEuclidean := by
    rw [(S.isCompl z).sup_eq_top]; trivial
  obtain ⟨uE, huE, uF, huF, rfl⟩ := Submodule.mem_sup.mp hu_sup
  rw [map_add, S.projDom_eq_self z huE, S.projDom_eq_zero z huF, add_zero, add_sub_cancel_left]
  exact huF

/-- Linearized equivariance $\pi_{E_{\Phi_t(z)}}(D_z \Phi_t(v)) = D_z \Phi_t(\pi_{E_z} v)$ for
$t > 0$ along an invariant set $K$. -/
theorem projDom_fderiv_eq (S : KExpSeparation k n Φ K) (hK_inv : IsInvariant Φ K) (z : K)
    {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin n)) :
    S.projDom ⟨Φ t z.1, hK_inv t z.2⟩ (fderiv ℝ (Φ t) z.1 v) =
      fderiv ℝ (Φ t) z.1 (S.projDom z v) := by
  set z' : K := ⟨Φ t z.1, hK_inv t z.2⟩
  have hdom : fderiv ℝ (Φ t) z.1 (S.projDom z v) ∈ (S.domBundle z').toEuclidean := by
    rw [← S.map_domBundle z ht (hK_inv t z.2)]
    exact Submodule.mem_map_of_mem (S.projDom_mem_domBundle z v)
  have hcomp : fderiv ℝ (Φ t) z.1 (v - S.projDom z v) ∈ (S.compBundle z').toEuclidean :=
    S.map_compBundle_le z ht (hK_inv t z.2)
      (Submodule.mem_map_of_mem (S.sub_projDom_mem_compBundle z v))
  conv_lhs => rw [show v = S.projDom z v + (v - S.projDom z v) from (add_sub_cancel _ _).symm,
    map_add, map_add]
  rw [S.projDom_eq_self z' hdom, S.projDom_eq_zero z' hcomp, add_zero]

private lemma exists_cone_norm_le_projDom (S : KExpSeparation k n Φ K) (hK_compact : IsCompact K)
    (hK_ne : K.Nonempty) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsKSolid k C)
    (hSC : S.IsAssociatedWithCone C) :
    ∃ η > (0 : ℝ), ∀ (z : K) {v : EuclideanSpace ℝ (Fin n)}, v ∈ C →
      η * ‖v‖ ≤ ‖S.projDom z v‖ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨W, -, hWC, hWk⟩ := hC.isKCone.2.2.2.1
  obtain ⟨w₀, hw₀W, hw₀S⟩ := exists_unit_mem_submodule (by rw [hWk]; exact S.rank_pos)
  set A : Set (K × EuclideanSpace ℝ (Fin n)) := (Set.univ : Set K) ×ˢ (C ∩ Metric.sphere 0 1)
  have hA_comp : IsCompact A :=
    isCompact_univ.prod ((isCompact_sphere 0 1).inter_left hC.isKCone.isClosed)
  have hcont : Continuous fun q : K × EuclideanSpace ℝ (Fin n) ↦ ‖S.projDom q.1 q.2‖ :=
    ((S.continuous_projDom.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨⟨z₀, v₀⟩, ⟨-, hv₀C, hv₀S⟩, hmin⟩ :=
    hA_comp.exists_isMinOn ⟨(⟨x₀, hx₀⟩, w₀), trivial, hWC hw₀W, hw₀S⟩ hcont.continuousOn
  have hη_pos : 0 < ‖S.projDom z₀ v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hv₀_F : v₀ ∈ (S.compBundle z₀).toEuclidean := by
      simpa [h0] using S.sub_projDom_mem_compBundle z₀ v₀
    have hmem : v₀ ∈ ((S.compBundle z₀).toEuclidean : Set _) ∩ C := ⟨hv₀_F, hv₀C⟩
    rw [(hSC z₀).2, mem_singleton_iff] at hmem
    rw [hmem, mem_sphere_zero_iff_norm, norm_zero] at hv₀S; exact zero_ne_one hv₀S
  refine ⟨‖S.projDom z₀ v₀‖, hη_pos, fun z v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv1_S : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    have hle : ‖S.projDom z₀ v₀‖ ≤ ‖S.projDom z (‖v‖⁻¹ • v)‖ :=
      @hmin (z, ‖v‖⁻¹ • v) ⟨trivial, hC.isKCone.smul_mem hv ‖v‖⁻¹, hv1_S⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)] at hle
    linarith [(le_inv_mul_iff₀ hvn).mp hle]

private lemma exists_local_expansion_cover (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hpos : ∀ w : K, 0 < S.kLyapunovExp w)
    {Pmax η : ℝ} (hPmax_pos : 0 < Pmax) (hPmax : ∀ z : K, ‖S.projDom z‖ ≤ Pmax) (hη_pos : 0 < η)
    (hη_le : ∀ (z : K) {v : EuclideanSpace ℝ (Fin n)}, v ∈ C → η * ‖v‖ ≤ ‖S.projDom z v‖) :
    ∃ (s : Finset K) (Tw : K → ℝ) (V : K → Set K), (∀ w, 0 < Tw w) ∧ (Set.univ ⊆ ⋃ w ∈ s, V w) ∧
      ∀ w ∈ s, ∀ z ∈ V w, ∀ {v : EuclideanSpace ℝ (Fin n)}, v ∈ C →
        4 * ‖v‖ ≤ ‖fderiv ℝ (Φ (Tw w)) z.1 v‖ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have h4_pos : 0 < 4 * Pmax / η := by positivity
  have h8_pos : 0 < 8 * Pmax / η := by positivity
  have hexp_pt : ∀ w : K, ∃ T > (0 : ℝ), ∃ V : Set K, IsOpen V ∧ w ∈ V ∧
      ∀ z ∈ V, 4 * Pmax / η ≤
        subspaceInfNorm (fderiv ℝ (Φ T) z.1) (S.domBundle z).toEuclidean := fun w ↦ by
    have hlam := hpos w
    have hlt_half : S.kLyapunovExp w / 2 < limsup (fun t : ℝ ↦
        Real.log (subspaceInfNorm (fderiv ℝ (Φ t) w.1) (S.domBundle w).toEuclidean) / t) atTop := by
      rw [← S.kLyapunovExp_def w]; exact half_lt_self hlam
    have hfreq := frequently_lt_of_lt_limsup
      (S.isCoboundedUnder_log_subspaceInfNorm hΦ hK_compact hK_inv w) hlt_half
    set Tbase : ℝ := max 1 (max 0 (Real.log (8 * Pmax / η) / (S.kLyapunovExp w / 2)) + 1)
    obtain ⟨Tw, hTw_ge, hTw_quot⟩ := Filter.frequently_atTop.mp hfreq Tbase
    have hTw_pos : 0 < Tw := (lt_of_lt_of_le one_pos (le_max_left _ _)).trans_le hTw_ge
    have hm_gt : 8 * Pmax / η <
        subspaceInfNorm (fderiv ℝ (Φ Tw) w.1) (S.domBundle w).toEuclidean := by
      refine (Real.log_lt_log_iff h8_pos (S.subspaceInfNorm_pos hΦ w Tw)).mp ?_
      have h1 : Real.log (8 * Pmax / η) / (S.kLyapunovExp w / 2) < Tw := by
        have hle2 := (le_max_right _ _).trans hTw_ge
        linarith [le_max_right 0 (Real.log (8 * Pmax / η) / (S.kLyapunovExp w / 2))]
      linarith [(div_lt_iff₀ (half_pos hlam)).mp h1, (lt_div_iff₀ hTw_pos).mp hTw_quot]
    let Pproj : K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun z ↦ TauCeti.finiteGrassmannian.starProjectionMap (S.domBundle z)
    let Lmap : K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun z ↦ fderiv ℝ (Φ Tw) z.1
    have hP_cont : Continuous Pproj :=
      TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp S.continuous_domBundle
    have hL_cont : Continuous Lmap :=
      (continuous_fderiv_flow_apply hΦ Tw).comp continuous_subtype_val
    let gw : K → ℝ := fun z ↦ (8 * Pmax / η) * (1 - ‖Pproj z - Pproj w‖) -
      ‖Lmap z - Lmap w‖ - ‖Lmap w‖ * ‖Pproj z - Pproj w‖
    have hgw_cont : Continuous gw :=
      ((continuous_const.mul (continuous_const.sub (hP_cont.sub continuous_const).norm)).sub
        (hL_cont.sub continuous_const).norm).sub
        (continuous_const.mul (hP_cont.sub continuous_const).norm)
    refine ⟨Tw, hTw_pos, {z : K | 4 * Pmax / η < gw z}, isOpen_lt continuous_const hgw_cont,
      ?_, fun z hz ↦ ?_⟩
    · change 4 * Pmax / η < gw w
      have hgw_w : gw w = 8 * Pmax / η := by simp [gw]
      have h8_eq : 8 * Pmax / η = 2 * (4 * Pmax / η) := by ring
      linarith
    · rw [subspaceInfNorm_def]
      have hfin : 1 ≤ Module.finrank ℝ (S.domBundle z).toEuclidean := by
        rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact S.rank_pos
      refine le_csInf ((exists_unit_mem_submodule hfin).image _) fun _ hy ↦ ?_
      rcases hy with ⟨v, ⟨hvE, hvS⟩, rfl⟩; rw [mem_sphere_zero_iff_norm] at hvS
      have hPv : Pproj z v = v := (mem_toEuclidean_iff_starProjectionMap (S.domBundle z) v).mp hvE
      have hPw_mem : Pproj w v ∈ (S.domBundle w).toEuclidean := by
        rw [← TauCeti.finiteGrassmannian.range_starProjectionMap (S.domBundle w)]
        exact LinearMap.mem_range_self _ _
      have hdiffP : ‖(Pproj z - Pproj w) v‖ ≤ ‖Pproj z - Pproj w‖ := by
        simpa [hvS] using (Pproj z - Pproj w).le_opNorm v
      have hPw_norm : 1 - ‖Pproj z - Pproj w‖ ≤ ‖Pproj w v‖ := by
        have htri : ‖v‖ ≤ ‖Pproj w v‖ + ‖(Pproj z - Pproj w) v‖ := by
          calc ‖v‖ = ‖Pproj w v + (Pproj z v - Pproj w v)‖ := by rw [hPv, add_sub_cancel]
            _ ≤ ‖Pproj w v‖ + ‖(Pproj z - Pproj w) v‖ := norm_add_le _ _
        linarith [hvS]
      have hLwPw : (8 * Pmax / η) * (1 - ‖Pproj z - Pproj w‖) ≤ ‖Lmap w (Pproj w v)‖ :=
        (mul_le_mul_of_nonneg_left hPw_norm h8_pos.le).trans <|
          (mul_le_mul_of_nonneg_right hm_gt.le (norm_nonneg _)).trans
            (subspaceInfNorm_mul_norm_le _ hPw_mem)
      have herr : ‖Lmap w (Pproj w v) - Lmap z v‖ ≤
          ‖Lmap z - Lmap w‖ + ‖Lmap w‖ * ‖Pproj z - Pproj w‖ := by
        have hrew : Lmap w (Pproj w v) - Lmap z v =
            -((Lmap z - Lmap w) v + Lmap w ((Pproj z - Pproj w) v)) := by
          simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, hPv]; abel
        rw [hrew, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add
          (by simpa [hvS] using (Lmap z - Lmap w).le_opNorm v)
          (((Lmap w).le_opNorm _).trans (mul_le_mul_of_nonneg_left hdiffP (norm_nonneg _))))
      have htri2 : ‖Lmap w (Pproj w v)‖ ≤ ‖Lmap z v‖ + ‖Lmap w (Pproj w v) - Lmap z v‖ := by
        calc ‖Lmap w (Pproj w v)‖ = ‖Lmap z v + (Lmap w (Pproj w v) - Lmap z v)‖ := by abel_nf
          _ ≤ ‖Lmap z v‖ + ‖Lmap w (Pproj w v) - Lmap z v‖ := norm_add_le _ _
      exact hz.le.trans (by dsimp only [gw]; linarith)
  choose Tw hTw_pos V hV_open hwV hV_bound using hexp_pt
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover V hV_open fun w _ ↦
    mem_iUnion.mpr ⟨w, hwV w⟩
  refine ⟨s, Tw, V, hTw_pos, hs_cover, fun w _ z hz v hv ↦ ?_⟩
  set z' : K := ⟨Φ (Tw w) z.1, hK_inv (Tw w) z.2⟩
  have heq := S.projDom_fderiv_eq hK_inv z (hTw_pos w) v
  have hupper : ‖S.projDom z' (fderiv ℝ (Φ (Tw w)) z.1 v)‖ ≤ Pmax * ‖fderiv ℝ (Φ (Tw w)) z.1 v‖ :=
    ((S.projDom z').le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPmax z') (norm_nonneg _))
  have hlower : 4 * Pmax * ‖v‖ ≤ ‖fderiv ℝ (Φ (Tw w)) z.1 (S.projDom z v)‖ := by
    calc 4 * Pmax * ‖v‖ = (4 * Pmax / η) * (η * ‖v‖) := by field_simp [hη_pos.ne']
      _ ≤ subspaceInfNorm (fderiv ℝ (Φ (Tw w)) z.1) (S.domBundle z).toEuclidean *
            ‖S.projDom z v‖ := mul_le_mul (hV_bound w z hz) (hη_le z hv)
          (mul_nonneg hη_pos.le (norm_nonneg _)) (subspaceInfNorm_nonneg _ _)
      _ ≤ ‖fderiv ℝ (Φ (Tw w)) z.1 (S.projDom z v)‖ :=
          subspaceInfNorm_mul_norm_le _ (S.projDom_mem_domBundle z v)
  rw [heq] at hupper
  exact le_of_mul_le_mul_left (by linarith) hPmax_pos

private lemma exists_uniform_delta_finset {α X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K₁ : Set X} (hK₁ : IsCompact K₁) (s : Finset α) (F : α → X → Y)
    (hcont : ∀ a ∈ s, Continuous (F a)) :
    ∃ ρ > (0 : ℝ), ∀ a ∈ s, ∀ p ∈ K₁, ∀ q ∈ K₁, dist p q ≤ ρ → ‖F a p - F a q‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | insert a₀ s _ ih =>
    obtain ⟨ρ₁, hρ₁, h1⟩ := ih fun a ha ↦ hcont a (Finset.mem_insert_of_mem ha)
    obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.uniformContinuousOn_iff.mp
      (hK₁.uniformContinuousOn_of_continuous
        (hcont a₀ (Finset.mem_insert_self a₀ s)).continuousOn) 1 one_pos
    refine ⟨min ρ₁ (ρ₂ / 2), lt_min hρ₁ (half_pos hρ₂), fun a ha p hp q hq hpq ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has
    · simpa [dist_eq_norm] using
        (h2 p hp q hq ((hpq.trans (min_le_right _ _)).trans_lt (half_lt_self hρ₂))).le
    · exact h1 a has p hp q hq (hpq.trans (min_le_left _ _))

private lemma eventually_exists_dist_lt_of_omegaLimitPt_subset {n : ℕ}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu_bdd : Bornology.IsBounded (Φ.posOrbit u))
    (hu_omega : Φ.omegaLimitPt u ⊆ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ z : K, dist (Φ t u) z.1 < δ := by
  set U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z : K, Metric.ball z.1 δ
  by_contra hnot
  have hfreqU : ∃ᶠ t : ℝ in atTop, Φ t u ∉ U := by
    simpa [U, mem_iUnion] using Filter.not_eventually.mp hnot
  set B := closure (Φ.posOrbit u) \ U
  have hfreq : ∃ᶠ t : ℝ in atTop, Φ t u ∈ B :=
    (hfreqU.and_eventually (eventually_ge_atTop (0 : ℝ))).mono fun _ ⟨htU, ht0⟩ ↦
      ⟨subset_closure (Φ.apply_mem_posOrbit ht0), htU⟩
  have hB_comp : IsCompact B := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    hu_bdd.closure).diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  let l : Filter ℝ := atTop ⊓ 𝓟 {t : ℝ | Φ t u ∈ B}
  have hl_ne : l.NeBot := Filter.frequently_iff_neBot.mp hfreq
  obtain ⟨p, hpB, hp_cl⟩ := hB_comp.exists_mapClusterPt
    (tendsto_inf_right (tendsto_principal_principal.mpr fun _ h ↦ h) :
      Tendsto (fun t : ℝ ↦ Φ t u) l (𝓟 B))
  have hp_omega : p ∈ Φ.omegaLimitPt u := Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr
    (Filter.NeBot.mono hp_cl (inf_le_inf_left _ (Filter.map_mono inf_le_left)))
  exact hpB.2 (mem_iUnion.mpr ⟨⟨p, hu_omega hp_omega⟩, Metric.mem_ball_self hδ⟩)

/-- **Uniform repulsion of ordered trajectories**: if $S$ is associated with a $k$-solid cone $C$,
$\Phi$ is monotone with respect to $C$, $K$ is nonempty, and $\lambda_{k, w} > 0$ for every
$w \in K$, there exists $\delta > 0$ such that every bounded forward orbit $\mathcal{O}^+(u)$ with
$\omega(u) \subseteq K$ and every $y \neq u$ with $y \sim_C u$ satisfy
$\limsup_{t \to \infty} \|\Phi_t(y) - \Phi_t(u)\| \ge \delta$. -/
theorem exists_pos_frequently_norm_sub_ge (S : KExpSeparation k n Φ K)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (hK_ne : K.Nonempty) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsKSolid k C)
    (hSC : S.IsAssociatedWithCone C) (hmono : IsConeMonotone C Φ)
    (hpos : ∀ w : K, 0 < S.kLyapunovExp w) :
    ∃ δ > (0 : ℝ), ∀ ⦃u y : EuclideanSpace ℝ (Fin n)⦄,
      Bornology.IsBounded (Φ.posOrbit u) → Φ.omegaLimitPt u ⊆ K → y ≠ u → ConeOrdered C y u →
      ((∀ T : ℝ, ∃ t ≥ T, δ ≤ ‖Φ t y - Φ t u‖) ∧
        ((δ : EReal) ≤
          Filter.limsup (fun t : ℝ ↦ ((‖Φ t y - Φ t u‖ : ℝ) : EReal)) Filter.atTop)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨P₀, hP₀⟩ := (isCompact_univ.image S.continuous_projDom.norm).bddAbove
  set Pmax : ℝ := max 1 P₀
  have hPmax_pos : 0 < Pmax := zero_lt_one.trans_le (le_max_left 1 P₀)
  have hPmax : ∀ z : K, ‖S.projDom z‖ ≤ Pmax := fun z ↦
    (hP₀ ⟨z, trivial, rfl⟩).trans (le_max_right 1 P₀)
  obtain ⟨η, hη_pos, hη_le⟩ := exists_cone_norm_le_projDom S hK_compact hK_ne hC hSC
  obtain ⟨s, Tw, V, hTw_pos, hs_cover, hexp_C⟩ :=
    exists_local_expansion_cover S hΦ hK_compact hK_inv hpos hPmax_pos hPmax hη_pos hη_le
  set K₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening 1 K
  have hK₁_comp : IsCompact K₁ := Metric.isCompact_of_isClosed_isBounded
    Metric.isClosed_cthickening hK_compact.isBounded.cthickening
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_uniform_delta_finset hK₁_comp s
    (fun w p ↦ fderiv ℝ (Φ (Tw w)) p) fun w _ ↦ continuous_fderiv_flow_apply hΦ (Tw w)
  set δ : ℝ := min 1 ρ / 4
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun u y hu_bdd hu_omega hyu hord ↦ ?_⟩
  have hfreq_claim : ∀ T : ℝ, ∃ t ≥ T, δ ≤ ‖Φ t y - Φ t u‖ := by
    by_contra! hnot; obtain ⟨T₁, hT₁⟩ := hnot
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (eventually_exists_dist_lt_of_omegaLimitPt_subset hu_bdd hu_omega hδ_pos)
    set t₀ : ℝ := max 0 (max T₁ T₂)
    have ht₀_0 : 0 ≤ t₀ := le_max_left _ _
    have ht₀_1 : T₁ ≤ t₀ := (le_max_left T₁ T₂).trans (le_max_right _ _)
    have ht₀_2 : T₂ ≤ t₀ := (le_max_right T₁ T₂).trans (le_max_right _ _)
    have hstep : ∀ t ≥ t₀, ∃ t' ≥ t₀, 3 * ‖Φ t y - Φ t u‖ ≤ ‖Φ t' y - Φ t' u‖ := fun t ht ↦ by
      obtain ⟨z, hz_dist⟩ := hT₂ t (ht₀_2.trans ht)
      have hdiff_lt : ‖Φ t y - Φ t u‖ < δ := hT₁ t (ht₀_1.trans ht)
      have h3δ_le_1 : 3 * δ ≤ 1 := by have := min_le_left 1 ρ; dsimp only [δ]; linarith
      have h3δ_le_ρ : 3 * δ ≤ ρ := by have := min_le_right 1 ρ; dsimp only [δ]; linarith
      have hu_ball : Φ t u ∈ Metric.closedBall z.1 (3 * δ) :=
        Metric.mem_closedBall.mpr (hz_dist.le.trans (by linarith))
      have hy_ball : Φ t y ∈ Metric.closedBall z.1 (3 * δ) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; rw [dist_eq_norm] at hz_dist
        linarith [norm_sub_le_norm_sub_add_norm_sub (Φ t y) (Φ t u) z.1]
      obtain ⟨w, hws, hzw⟩ : ∃ w ∈ s, z ∈ V w := by simpa using hs_cover (mem_univ z)
      set τ := Tw w
      have hτ_pos : 0 < τ := hTw_pos w
      have hmvt : ‖Φ τ (Φ t y) - Φ τ (Φ t u) - fderiv ℝ (Φ τ) z.1 (Φ t y - Φ t u)‖ ≤
          1 * ‖Φ t y - Φ t u‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := Φ τ) (C := 1)
          (s := Metric.closedBall z.1 (3 * δ)) (x := Φ t u) (y := Φ t y)
          (φ := fderiv ℝ (Φ τ) z.1) (fun p _ ↦ differentiable_flow_apply hΦ τ p)
          (fun p hp ↦ hρ w hws p
            (Metric.mem_cthickening_of_dist_le p z.1 1 K z.2
              ((Metric.mem_closedBall.mp hp).trans h3δ_le_1))
            z.1 (Metric.mem_cthickening_of_dist_le z.1 z.1 1 K z.2 (by simp))
            ((Metric.mem_closedBall.mp hp).trans h3δ_le_ρ))
          (convex_closedBall z.1 (3 * δ)) hu_ball hy_ball
      have hexp_t := hexp_C w hws z hzw (hmono hord (ht₀_0.trans ht))
      refine ⟨t + τ, by linarith, ?_⟩; rw [add_comm t τ, Φ.map_add, Φ.map_add]
      have htri : ‖fderiv ℝ (Φ τ) z.1 (Φ t y - Φ t u)‖ ≤ ‖Φ τ (Φ t y) - Φ τ (Φ t u)‖ +
          ‖Φ τ (Φ t y) - Φ τ (Φ t u) - fderiv ℝ (Φ τ) z.1 (Φ t y - Φ t u)‖ := by
        calc ‖fderiv ℝ (Φ τ) z.1 (Φ t y - Φ t u)‖ = ‖(Φ τ (Φ t y) - Φ τ (Φ t u)) -
            (Φ τ (Φ t y) - Φ τ (Φ t u) - fderiv ℝ (Φ τ) z.1 (Φ t y - Φ t u))‖ := by abel_nf
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hind : ∀ m : ℕ, ∃ t ≥ t₀, (3 : ℝ) ^ m * ‖Φ t₀ y - Φ t₀ u‖ ≤ ‖Φ t y - Φ t u‖ := by
      intro m; induction m with
      | zero => exact ⟨t₀, le_rfl, by simp⟩
      | succ m ih =>
        obtain ⟨t, ht, hm⟩ := ih; obtain ⟨t', ht', h3⟩ := hstep t ht
        refine ⟨t', ht', ?_⟩
        calc (3 : ℝ) ^ (m + 1) * ‖Φ t₀ y - Φ t₀ u‖ = 3 * ((3 : ℝ) ^ m * ‖Φ t₀ y - Φ t₀ u‖) := by
              rw [pow_succ']; ring
          _ ≤ 3 * ‖Φ t y - Φ t u‖ := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ ≤ ‖Φ t' y - Φ t' u‖ := h3
    have hd₀_pos : 0 < ‖Φ t₀ y - Φ t₀ u‖ := norm_sub_pos_iff.mpr fun heq ↦
      hyu (by simpa [Φ.map_neg_apply_map] using congrArg (Φ (-t₀)) heq)
    have hpow_top := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const
      hd₀_pos
    obtain ⟨m, hm_ge⟩ := (hpow_top.eventually_ge_atTop δ).exists
    obtain ⟨t, ht, hpow_le⟩ := hind m
    exact (not_lt_of_ge (hm_ge.trans hpow_le)) (hT₁ t (ht₀_1.trans ht))
  exact ⟨hfreq_claim, le_limsup_of_frequently_le <| Filter.frequently_atTop.mpr fun T ↦
    let ⟨t, ht, hge⟩ := hfreq_claim T; ⟨t, ht, EReal.coe_le_coe_iff.mpr hge⟩⟩

end KExpSeparation

/-! ### 4. Unconditional full-rank and hyperbolic linear base cases and weak-invariance sharpness -/

/-- **Full-rank unconditional base case ($k = n$)**: for $n \ge 1$, every $C^1$ flow $\Phi$ on
$\mathbb{R}^n$ and every subset $K \subseteq \mathbb{R}^n$ unconditionally admit an
$n$-exponential separation along $K$ associated with $\mathbb{R}^n$. -/
theorem admitsKExpSeparation_univ {n : ℕ} (hn : 1 ≤ n)
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (K : Set (EuclideanSpace ℝ (Fin n))) : AdmitsKExpSeparation n n Φ K Set.univ := by
  let Vtop : TauCeti.finiteGrassmannian ℝ n n := ⟨⊤, by rw [finrank_top, Module.finrank_fin_fun]⟩
  let Vbot : TauCeti.finiteGrassmannian ℝ (n - n) n := ⟨⊥, by rw [finrank_bot, Nat.sub_self]⟩
  have htop : Vtop.toEuclidean = ⊤ := Submodule.eq_top_of_finrank_eq <|
    (TauCeti.finiteGrassmannian.finrank_toEuclidean Vtop).trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have hbot : Vbot.toEuclidean = ⊥ := Submodule.finrank_eq_zero.mp <|
    (TauCeti.finiteGrassmannian.finrank_toEuclidean Vbot).trans (Nat.sub_self n)
  let S : KExpSeparation n n Φ K :=
    { domBundle := fun _ ↦ Vtop, compBundle := fun _ ↦ Vbot, rank_pos := hn, rank_le := le_rfl
      continuous_domBundle := continuous_const, continuous_compBundle := continuous_const
      isCompl := fun _ ↦ by rw [htop, hbot]; exact isCompl_top_bot
      map_domBundle := fun x t _ _ ↦ by
        rw [htop]; ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
        have hc := Flow.fderiv_comp_neg (differentiable_flow_apply hΦ (-t) (Φ t x.1))
          (differentiable_flow_apply hΦ t x.1)
        exact ⟨fderiv ℝ (Φ (-t)) (Φ t x.1) y,
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L y) hc⟩
      map_compBundle_le := fun _ _ _ _ ↦ by rw [hbot, Submodule.map_bot]
      exists_exp_domination := ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
        fun _ w hw hwn _ _ _ _ _ ↦ by
          rw [hbot, Submodule.mem_bot] at hw; rw [hw, norm_zero] at hwn
          exact False.elim (zero_ne_one hwn)⟩ }
  rw [admitsKExpSeparation_iff]; refine ⟨S, ?_⟩; rw [S.isAssociatedWithCone_iff]
  refine fun _ ↦ ⟨by rw [interior_univ, univ_union]; exact subset_univ _, ?_⟩
  change (Vbot.toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ∩ Set.univ = {0}
  rw [Set.inter_univ, hbot, Submodule.bot_coe]

/-- The diagonal linear $\mathbb{R}$-flow $\Phi_t(x)_i = e^{\mu_i t} x_i$ on $\mathbb{R}^n$ with
real rate vector $\mu : \mathrm{Fin}\,n \to \mathbb{R}$. -/
@[expose]
noncomputable def diagonalLinearFlow {n : ℕ} (μ : Fin n → ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun t x := WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (μ i * t) * x i)
  cont' := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  map_add' t₁ t₂ x := by
    ext i; change Real.exp (μ i * (t₁ + t₂)) * x i = _
    rw [mul_add, Real.exp_add, mul_assoc]
  map_zero' x := by ext i; change Real.exp (μ i * 0) * x i = x i; simp

theorem diagonalLinearFlow_def {n : ℕ} (μ : Fin n → ℝ) :
    diagonalLinearFlow μ =
      { toFun := fun t x ↦ WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (μ i * t) * x i)
        cont' := (diagonalLinearFlow μ).cont'
        map_add' := (diagonalLinearFlow μ).map_add'
        map_zero' := (diagonalLinearFlow μ).map_zero' } := rfl

@[simp, grind =]
theorem diagonalLinearFlow_apply {n : ℕ} (μ : Fin n → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagonalLinearFlow μ t x i = Real.exp (μ i * t) * x i := rfl

/-- Joint $C^1$ smoothness of `diagonalLinearFlow μ` on $\mathbb{R} \times \mathbb{R}^n$. -/
theorem contDiff_diagonalLinearFlow {n : ℕ} (μ : Fin n → ℝ) :
    ContDiff ℝ 1 (uncurry (diagonalLinearFlow μ)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have heq : uncurry (diagonalLinearFlow μ) = e.symm ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ Real.exp (μ i * p.1) *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i (e p.2)) := rfl
  rw [heq]; refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
      (e.contDiff.comp contDiff_snd))

/-- Spatial Fréchet derivative of `diagonalLinearFlow μ` at time $t$. -/
theorem fderiv_diagonalLinearFlow {n : ℕ} (μ : Fin n → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (diagonalLinearFlow μ t) x =
      (Matrix.toEuclideanLin
        (Matrix.diagonal (fun i : Fin n ↦ Real.exp (μ i * t)))).toContinuousLinearMap := by
  let L := (Matrix.toEuclideanLin
    (Matrix.diagonal (fun i : Fin n ↦ Real.exp (μ i * t)))).toContinuousLinearMap
  have hfun : diagonalLinearFlow μ t = L := by
    ext y i; simp [L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hfun]; exact L.fderiv

@[simp, grind =]
theorem fderiv_diagonalLinearFlow_apply {n : ℕ} (μ : Fin n → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (diagonalLinearFlow μ t) x v i = Real.exp (μ i * t) * v i := by
  rw [fderiv_diagonalLinearFlow]
  change (Matrix.toEuclideanLin (Matrix.diagonal fun j ↦ Real.exp (μ j * t)) v) i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- When $\mu_0 = \dots = \mu_{k-1} > \mu_k \ge \dots \ge \mu_{n-1}$, `diagonalLinearFlow μ` is
monotone with respect to $C^-(\mathrm{diag}(-1, \dots, -1, 1, \dots, 1))$. -/
theorem isConeMonotone_diagonalLinearFlow {k n : ℕ} (hkn : k < n) (μ : Fin n → ℝ)
    (hdom : ∀ i : Fin n, i.1 < k → μ i = μ ⟨0, by omega⟩)
    (hcomp : ∀ j : Fin n, k ≤ j.1 → μ j ≤ μ ⟨k, hkn⟩)
    (hgap : μ ⟨k, hkn⟩ < μ ⟨0, by omega⟩) :
    IsConeMonotone
      (quadraticCone (Matrix.diagonal (fun i : Fin n ↦ if i.1 < k then (-1 : ℝ) else 1)))
      (diagonalLinearFlow μ) := by
  intro x y t hord ht; rw [coneOrdered_iff, mem_quadraticCone_diagonal_iff] at hord ⊢
  set c := Real.exp (μ ⟨0, by omega⟩ * t) ^ 2
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hord : c * _ ≤ 0)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : (diagonalLinearFlow μ t x - diagonalLinearFlow μ t y) i =
      Real.exp (μ i * t) * (x - y) i := by
    change diagonalLinearFlow μ t x i - diagonalLinearFlow μ t y i =
      Real.exp (μ i * t) * (x i - y i); simp [mul_sub]
  rw [hsub]; by_cases hi : i.1 < k
  · simp [hi, hdom i hi, c]; ring_nf; exact le_rfl
  · have hle := mul_le_mul_of_nonneg_right ((hcomp i (Nat.le_of_not_lt hi)).trans hgap.le) ht
    have hexp := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hle) 2
    simp only [hi, ↓reduceIte, one_mul]
    exact (by ring : (Real.exp (μ i * t) * (x - y) i) ^ 2 =
      Real.exp (μ i * t) ^ 2 * (x - y) i ^ 2).trans_le
      (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))

private noncomputable def coordinateSubspace {r n : ℕ} (emb : Fin r → Fin n)
    (hemb : Injective emb) : TauCeti.finiteGrassmannian ℝ r n :=
  TauCeti.finiteGrassmannian.frameSpan
    ⟨fun a ↦ (Pi.single (emb a) (1 : ℝ) : Fin n → ℝ), by
      simpa [Function.comp_def] using (Pi.basisFun ℝ (Fin n)).linearIndependent.comp emb hemb⟩

private lemma mem_toEuclidean_coordinateSubspace {r n : ℕ} (emb : Fin r → Fin n)
    (hemb : Injective emb) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (coordinateSubspace emb hemb).toEuclidean ↔ ∀ i : Fin n, i ∉ range emb → x i = 0 := by
  classical
  rw [coordinateSubspace, TauCeti.finiteGrassmannian.toEuclidean_frameSpan]
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {y | ∀ i : Fin n, i ∉ range emb → y i = 0}
      add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
      zero_mem' := fun _ _ ↦ rfl, smul_mem' := fun _ _ hu i hi ↦ by simp [hu i hi] }
  refine ⟨fun hx ↦ (Submodule.span_le (p := M)).mpr ?_ hx, fun hx ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ i hi; exact Pi.single_eq_of_ne (fun h ↦ hi ⟨a, h.symm⟩) 1
  · have hsum_fn : (WithLp.ofLp x : Fin n → ℝ) =
        ∑ a : Fin r, x (emb a) • (Pi.single (emb a) (1 : ℝ) : Fin n → ℝ) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ range emb
      · rcases hi with ⟨a₀, rfl⟩
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ hne; rw [Pi.single_eq_of_ne (fun h ↦ hne (hemb h.symm)), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hx i hi]; symm
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [Pi.single_eq_of_ne (fun h ↦ hi ⟨a, h.symm⟩), mul_zero]
    have hsum : x = ∑ a : Fin r, x (emb a) •
        (WithLp.toLp 2 (Pi.single (emb a) (1 : ℝ) : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) := by
      simpa [map_sum, map_smul] using congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm hsum_fn
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **Hyperbolic diagonal linear base case ($1 \le k < n$)**: for rates $\mu : \mathrm{Fin}\,n \to
\mathbb{R}$ satisfying $\mu_i = \mu_0$ for $i < k$, $\mu_j \le \mu_k$ for $j \ge k$, and
$\mu_k < \mu_0$, `diagonalLinearFlow μ` unconditionally admits a $k$-exponential separation along
$\{0\}$ associated with $C^-(\mathrm{diag}(-1, \dots, -1, 1, \dots, 1))$. -/
theorem admitsKExpSeparation_diagonalLinearFlow {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (μ : Fin n → ℝ) (hdom : ∀ i : Fin n, i.1 < k → μ i = μ ⟨0, by omega⟩)
    (hcomp : ∀ j : Fin n, k ≤ j.1 → μ j ≤ μ ⟨k, hkn⟩)
    (hgap : μ ⟨k, hkn⟩ < μ ⟨0, by omega⟩) :
    AdmitsKExpSeparation k n (diagonalLinearFlow μ) {0}
      (quadraticCone (Matrix.diagonal (fun i : Fin n ↦ if i.1 < k then (-1 : ℝ) else 1))) := by
  let embDom : Fin k → Fin n := Fin.castLE hkn.le
  let Vdom := coordinateSubspace embDom (Fin.castLE_injective hkn.le)
  let embComp : Fin (n - k) → Fin n := fun b ↦ ⟨k + b.1, by omega⟩
  have hinjComp : Injective embComp := fun b₁ b₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [embComp] at hv; exact Fin.ext (by omega)
  let Vcomp := coordinateSubspace embComp hinjComp
  have hmem_dom : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ Vdom.toEuclidean ↔ ∀ j : Fin n, k ≤ j.1 → x j = 0 := fun x ↦ by
    rw [mem_toEuclidean_coordinateSubspace]
    refine ⟨fun h j hj ↦ h j fun ⟨a, ha⟩ ↦ ?_, fun h j hj ↦ h j ?_⟩
    · have hv := congrArg Fin.val ha; dsimp [embDom] at hv; omega
    · by_contra hlt; exact hj ⟨⟨j.1, Nat.lt_of_not_ge hlt⟩, Fin.ext rfl⟩
  have hmem_comp : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ Vcomp.toEuclidean ↔ ∀ i : Fin n, i.1 < k → x i = 0 := fun x ↦ by
    rw [mem_toEuclidean_coordinateSubspace]
    refine ⟨fun h i hi ↦ h i fun ⟨b, hb⟩ ↦ ?_, fun h i hi ↦ h i ?_⟩
    · have hv := congrArg Fin.val hb; dsimp [embComp] at hv; omega
    · by_contra hge; have hik : k ≤ i.1 := Nat.le_of_not_lt hge
      exact hi ⟨⟨i.1 - k, by omega⟩, Fin.ext (by dsimp [embComp]; omega)⟩
  let S : KExpSeparation k n (diagonalLinearFlow μ) {0} :=
    { domBundle := fun _ ↦ Vdom, compBundle := fun _ ↦ Vcomp, rank_pos := hk1, rank_le := hkn.le
      continuous_domBundle := continuous_const, continuous_compBundle := continuous_const
      isCompl := fun _ ↦ IsCompl.of_eq
        ((Submodule.eq_bot_iff _).mpr fun x ⟨hxD, hxC⟩ ↦ by
          ext i; by_cases hi : i.1 < k
          · exact (hmem_comp x).mp hxC i hi
          · exact (hmem_dom x).mp hxD i (Nat.le_of_not_lt hi))
        (Submodule.eq_top_iff'.mpr fun x ↦ by
          set x₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i.1 < k then x i else 0
          set x₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i.1 < k then 0 else x i
          have hx₁ : x₁ ∈ Vdom.toEuclidean := (hmem_dom x₁).mpr fun j hj ↦ by
            have : ¬ j.1 < k := not_lt_of_ge hj; simp [x₁, this]
          have hx₂ : x₂ ∈ Vcomp.toEuclidean := (hmem_comp x₂).mpr fun i hi ↦ by simp [x₂, hi]
          have hsum : x₁ + x₂ = x := by ext i; by_cases hi : i.1 < k <;> simp [x₁, x₂, hi]
          exact hsum ▸ Submodule.add_mem_sup hx₁ hx₂)
      map_domBundle := fun x t _ _ ↦ by
        ext y; rw [Submodule.mem_map, hmem_dom]
        refine ⟨fun ⟨u, hu, hy⟩ j hj ↦ ?_, fun hy ↦ ?_⟩
        · rw [← hy]; change fderiv ℝ (diagonalLinearFlow μ t) x.1 u j = 0
          simp [(hmem_dom u).mp hu j hj]
        · refine ⟨WithLp.toLp 2 (fun i ↦ Real.exp (-(μ i * t)) * y i),
            (hmem_dom _).mpr fun j hj ↦ by simp [hy j hj], ?_⟩
          ext i; change fderiv ℝ (diagonalLinearFlow μ t) x.1
            (WithLp.toLp 2 fun j ↦ Real.exp (-(μ j * t)) * y j) i = y i
          simp [← mul_assoc, ← Real.exp_add]
      map_compBundle_le := fun x t _ _ _ hy ↦ by
        rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
        refine (hmem_comp _).mpr fun i hi ↦ ?_
        change fderiv ℝ (diagonalLinearFlow μ t) x.1 u i = 0; simp [(hmem_comp u).mp hu i hi]
      exists_exp_domination := by
        set γ := Real.exp (μ ⟨k, hkn⟩ - μ ⟨0, by omega⟩)
        refine ⟨1, one_pos, γ, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
          fun x w hw hwn v hv hvn t ht ↦ ?_⟩
        have hfv : fderiv ℝ (diagonalLinearFlow μ t) x.1 v =
            Real.exp (μ ⟨0, by omega⟩ * t) • v := by
          ext i; rw [fderiv_diagonalLinearFlow_apply, PiLp.smul_apply, smul_eq_mul]
          by_cases hi : i.1 < k
          · rw [hdom i hi]
          · simp [(hmem_dom v).mp hv i (Nat.le_of_not_lt hi)]
        have hfv_norm : ‖fderiv ℝ (diagonalLinearFlow μ t) x.1 v‖ =
            Real.exp (μ ⟨0, by omega⟩ * t) := by
          rw [hfv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hvn, mul_one]
        have hfw_sq : ‖fderiv ℝ (diagonalLinearFlow μ t) x.1 w‖ ^ 2 ≤
            (Real.exp (μ ⟨k, hkn⟩ * t)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← mul_one ((Real.exp (μ ⟨k, hkn⟩ * t)) ^ 2),
            ← sq_eq_one_iff.mpr (Or.inl hwn), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [fderiv_diagonalLinearFlow_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
          by_cases hi : i.1 < k
          · simp [(hmem_comp w).mp hw i hi]
          · have hle := mul_le_mul_of_nonneg_right (hcomp i (Nat.le_of_not_lt hi)) ht
            exact (by ring : (Real.exp (μ i * t) * w i) ^ 2 =
              Real.exp (μ i * t) ^ 2 * w i ^ 2).trans_le (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hle) 2) (sq_nonneg _))
        have hγt : 1 * γ ^ t * Real.exp (μ ⟨0, by omega⟩ * t) = Real.exp (μ ⟨k, hkn⟩ * t) := by
          rw [one_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
        rw [hfv_norm, hγt]; exact le_of_sq_le_sq hfw_sq (Real.exp_pos _).le }
  rw [admitsKExpSeparation_iff]; refine ⟨S, ?_⟩; rw [S.isAssociatedWithCone_iff]
  refine fun _ ↦ ⟨fun v hv ↦ ?_, ?_⟩
  · by_cases hv0 : v = 0
    · exact Or.inr hv0
    · refine Or.inl (subset_interior_quadraticCone _ ?_); change inner ℝ v _ < 0
      have hquad : inner ℝ v (Matrix.toEuclideanLin
          (Matrix.diagonal (fun i : Fin n ↦ if i.1 < k then (-1 : ℝ) else 1)) v) = -‖v‖ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, EuclideanSpace.norm_sq_eq,
          ← Finset.sum_neg_distrib]
        simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · simp [hi]; ring
        · simp [hi, (hmem_dom v).mp hv i (Nat.le_of_not_lt hi)]
      rw [hquad]; exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  · ext w
    simp only [mem_inter_iff, SetLike.mem_coe, mem_quadraticCone_diagonal_iff, mem_singleton_iff]
    refine ⟨fun ⟨hwC, hle⟩ ↦ ?_, ?_⟩
    · have hnorm_sq : ‖w‖ ^ 2 ≤ 0 := by
        rw [EuclideanSpace.norm_sq_eq]; refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hle
        rw [Real.norm_eq_abs, sq_abs]
        by_cases hi : i.1 < k
        · simp [(hmem_comp w).mp hwC i hi]
        · simp [hi]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
    · rintro rfl; exact ⟨Vcomp.toEuclidean.zero_mem, by simp⟩

/-- For $1 \le k < n$ and any nonempty subset $K \subseteq \mathbb{R}^n$, the identity flow
`Flow.id ℝ (EuclideanSpace ℝ (Fin n))` admits no $k$-exponential separation along $K$. -/
theorem isEmpty_kExpSeparation_flowId {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K.Nonempty) :
    IsEmpty (KExpSeparation k n (Flow.id ℝ (EuclideanSpace ℝ (Fin n))) K) := by
  refine ⟨fun S ↦ ?_⟩; obtain ⟨x₀, hx₀⟩ := hK; let z : K := ⟨x₀, hx₀⟩
  obtain ⟨v, hvE, hvS⟩ := exists_unit_mem_submodule (W := (S.domBundle z).toEuclidean)
    (by rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; exact hk1)
  obtain ⟨w, hwF, hwS⟩ := exists_unit_mem_submodule (W := (S.compBundle z).toEuclidean)
    (by rw [TauCeti.finiteGrassmannian.finrank_toEuclidean]; omega)
  rw [mem_sphere_zero_iff_norm] at hvS hwS
  have htend : Tendsto (fun t : ℝ ↦ S.constM * S.rate ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop_of_base_lt_one S.rate (by linarith [S.rate_pos])
      S.rate_lt_one).const_mul S.constM
  obtain ⟨t, ht0, hlt1⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (gt_mem_nhds one_pos))).exists
  have hle := S.norm_fderiv_comp_le z hwF hwS hvE hvS ht0
  simp only [Flow.id_apply, fderiv_id, ContinuousLinearMap.id_apply, hwS, hvS, mul_one] at hle
  linarith

private lemma quadrantCone_fin2_eq_quadraticCone :
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1} =
      quadraticCone (Matrix.of ![![0, (-1 : ℝ)], ![-1, 0]]) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_quadraticCone_iff, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> nlinarith

private lemma isKSolid_quadrantCone_fin2 :
    IsKSolid 1 {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1} := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (-1 : ℝ)], ![-1, 0]]
  have hQ : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hdet_eq : Q.det = -1 := by
    rw [Matrix.det_fin_two]; simp [Q]
  have hdet : IsUnit Q.det := by
    rw [hdet_eq]; exact isUnit_one.neg
  have hprod : hQ.eigenvalues 0 * hQ.eigenvalues 1 = -1 := by
    have hd := hQ.det_eq_prod_eigenvalues
    rw [hdet_eq, Fin.prod_univ_two] at hd
    simpa using hd.symm
  have hneg : Fintype.card {i : Fin 2 // hQ.eigenvalues i < 0} = 1 := by
    rw [Fintype.card_subtype]
    set s := Finset.univ.filter (fun i : Fin 2 ↦ hQ.eigenvalues i < 0)
    have hle : s.card ≤ 2 := (Finset.card_le_univ s).trans_eq (by simp)
    have hne0 : s.card ≠ 0 := by
      intro h0
      have he := Finset.card_eq_zero.mp h0
      have h0_nn : 0 ≤ hQ.eigenvalues 0 :=
        not_lt.mp fun h ↦ Finset.notMem_empty (0 : Fin 2) (he ▸ Finset.mem_filter.mpr ⟨by simp, h⟩)
      have h1_nn : 0 ≤ hQ.eigenvalues 1 :=
        not_lt.mp fun h ↦ Finset.notMem_empty (1 : Fin 2) (he ▸ Finset.mem_filter.mpr ⟨by simp, h⟩)
      nlinarith [mul_nonneg h0_nn h1_nn]
    have hne2 : s.card ≠ 2 := by
      intro h2
      have hu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h2)
      have h0_mem : (0 : Fin 2) ∈ s := hu.symm ▸ Finset.mem_univ 0
      have h1_mem : (1 : Fin 2) ∈ s := hu.symm ▸ Finset.mem_univ 1
      have h0_lt : hQ.eigenvalues 0 < 0 := (Finset.mem_filter.mp h0_mem).2
      have h1_lt : hQ.eigenvalues 1 < 0 := (Finset.mem_filter.mp h1_mem).2
      nlinarith [mul_pos_of_neg_of_neg h0_lt h1_lt]
    omega
  rw [quadrantCone_fin2_eq_quadraticCone]
  exact isKSolid_quadraticCone_of_isUnit_det le_rfl hQ hdet hneg

/-- **Sharpness of strict cone contraction**: on $\mathbb{R}^2$ with the $1$-solid cone
$C = \{x \in \mathbb{R}^2 \mid 0 \le x_0 x_1\}$, the identity flow is $C$-monotone and satisfies
weak linearized cone invariance $D_x \Phi_t(C) \subseteq C$ for all $t \ge 0$, yet admits no
$1$-exponential separation along $\{0\}$. -/
theorem isEmpty_kExpSeparation_id_fin2 :
    IsKSolid 1 {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1} ∧
      IsConeMonotone {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1}
        (Flow.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) ⦃t : ℝ⦄, 0 ≤ t →
        (fderiv ℝ (Flow.id ℝ (EuclideanSpace ℝ (Fin 2)) t) x) ''
          {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1} ⊆
            {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1}) ∧
      IsEmpty (KExpSeparation 1 2 (Flow.id ℝ (EuclideanSpace ℝ (Fin 2))) {0}) ∧
      ¬ AdmitsKExpSeparation 1 2 (Flow.id ℝ (EuclideanSpace ℝ (Fin 2))) {0}
          {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 * x 1} := by
  have hempty : IsEmpty (KExpSeparation 1 2 (Flow.id ℝ (EuclideanSpace ℝ (Fin 2))) {0}) :=
    isEmpty_kExpSeparation_flowId le_rfl (by omega) (singleton_nonempty 0)
  exact ⟨isKSolid_quadrantCone_fin2, fun _ _ _ h _ ↦ h, fun _ _ _ ↦ by simp, hempty,
    fun ⟨S, _⟩ ↦ hempty.false S⟩

end Dynamics
