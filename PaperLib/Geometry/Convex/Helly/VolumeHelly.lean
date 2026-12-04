module

public import PaperLib.Geometry.Convex.Helly.HalfspaceApprox
public import PaperLib.Geometry.Convex.NonSymmetricJohn

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Measure

/-!
# Volume Helly Theorems (`d ≥ 2` and Sharp Planar Bound)

This module proves the general Bárány–Katchalski–Pach (1984) Volume Helly theorem in all dimensions
`d ≥ 2`, the sharp planar (`d = 2`) Volume Helly theorem (`v(2) = 16` and Brazitikos
`v(2) = 64π`), and the four-halfplane sharpness witness showing Helly number `3` fails in `ℝ²`
(building on `PaperLib.Geometry.Convex.Helly.HalfspaceApprox`):

- **General Volume Helly (`2 ≤ d`)**: contact-point extraction for halfspace representations in
  affine John position, empty-interior Helly reduction to `≤ d + 1` halfspaces of measure `0`, the
  quantitative Steinitz / max-determinant and boundary-ray Carathéodory lemma yielding `≤ 2 * d`
  halfspaces whose intersection has volume bounded by a dimensional multiple of `volume K`, and
  `Convex.volume_helly` (`Finset` and `Fintype` forms).
- **Sharp planar (`d = 2`) Volume Helly**: the `1 / 2` John-decomposition bound, cyclic gap pruning
  on `S¹` from `2 * π / 3` to `≤ 4` directions with angular radius `≤ 2 * π / 5`
  (`1 / 4 < cos (2 * π / 5)`), `Convex.planar_volume_helly` (`v(2) = 16`),
  `Convex.planar_volume_helly_brazitikos` (`v(2) = 64 * π`, `Finset` and `Fintype` forms), and the
  four-halfplane sharpness witness `Convex.exists_not_planar_volume_helly_three`.

## Main declarations

- `Convex.exists_mem_eq_of_mem_johnContactSet_iInter_closedHalfspace`,
  `Convex.exists_subset_card_le_add_one_volume_eq_zero_of_interior_eq_empty`,
  `Convex.exists_mem_inv_finrank_le_inner_of_isAffineJohnPosition`,
  `Convex.exists_subset_card_le_two_mul_volume_le_of_isAffineJohnPosition`,
  `Convex.volume_helly`, `Convex.volume_helly_fintype`.
- `Convex.exists_mem_half_le_inner_of_isAffineJohnPosition_fin_two`,
  `Convex.exists_subset_card_le_four_cos_two_pi_div_five_le_inner`,
  `Convex.exists_subset_card_le_four_volume_le_planar`, `Convex.planar_volume_helly`,
  `Convex.planar_volume_helly_brazitikos`, `Convex.planar_volume_helly_brazitikos_fintype`,
  `Convex.exists_not_planar_volume_helly_three`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Finset InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### General Volume Helly (`d ≥ 2`, Bárány–Katchalski–Pach 1984) -/

section GeneralVolumeHelly

private lemma exists_infinite_pigeonhole_finset {α : Type*} (H : Finset α) (P : ℕ → α → Prop)
    (h : ∀ n : ℕ, ∃ p ∈ H, P n p) : ∃ p ∈ H, ∀ N : ℕ, ∃ n ≥ N, P n p := by
  by_contra! hnot; choose N_of hN_of using hnot
  let N : ℕ := H.attach.sup fun q ↦ N_of q.1 q.2
  obtain ⟨p, hpH, hp⟩ := h N
  exact hN_of p hpH N
    (Finset.le_sup (f := fun q : H ↦ N_of q.1 q.2) (Finset.mem_attach H ⟨p, hpH⟩)) hp

/-- Contact-point extraction for halfspace intersections: if `K = ⋂ p ∈ H, closedHalfspace p.1 p.2`
contains `closedBall 0 1` and all normals in `H` have unit norm, then every contact point
`u ∈ johnContactSet K` appears in `H` with offset `1`. -/
theorem exists_mem_eq_of_mem_johnContactSet_iInter_closedHalfspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Finset (E × ℝ)} {K : Set E} (hK : K = ⋂ p ∈ H, closedHalfspace p.1 p.2)
    (hball : closedBall (0 : E) 1 ⊆ K) (hnorm : ∀ p ∈ H, ‖p.1‖ = 1)
    {u : E} (hu : u ∈ johnContactSet K) : ∃ p ∈ H, p.1 = u ∧ p.2 = 1 := by
  rw [mem_johnContactSet_iff] at hu
  have hex (n : ℕ) : ∃ p ∈ H, p.2 < (1 + 1 / ((n : ℝ) + 1)) * ⟪p.1, u⟫_ℝ := by
    have hy_not : (1 + 1 / ((n : ℝ) + 1)) • u ∉ K := fun hyK ↦ by
      have hle := hu.2 _ hyK
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu.1, one_pow,
        mul_one] at hle
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hK, mem_iInter₂] at hy_not; push Not at hy_not
    obtain ⟨p, hpH, hp_lt⟩ := hy_not; rw [mem_closedHalfspace_iff, inner_smul_right] at hp_lt
    exact ⟨p, hpH, not_le.mp hp_lt⟩
  obtain ⟨p, hpH, hp_inf⟩ := exists_infinite_pigeonhole_finset H _ hex
  have hp_norm : ‖p.1‖ = 1 := hnorm p hpH
  have h1_le_p2 : 1 ≤ p.2 := by
    have hle := mem_closedHalfspace_iff.mp (mem_iInter₂.mp
      (hK ▸ hball (mem_closedBall_zero_iff.mpr hp_norm.le)) p hpH)
    rwa [real_inner_self_eq_norm_sq, hp_norm, one_pow] at hle
  have hinner_le : ⟪p.1, u⟫_ℝ ≤ 1 :=
    (real_inner_le_norm p.1 u).trans_eq (by rw [hp_norm, hu.1, mul_one])
  have hp2_le_inner : p.2 ≤ ⟪p.1, u⟫_ℝ := by
    by_contra! hlt; rcases le_or_gt ⟪p.1, u⟫_ℝ 0 with hle0 | hpos_inner
    · obtain ⟨n, -, hn_lt⟩ := hp_inf 0
      have := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1)) hle0
      linarith
    · obtain ⟨N, hN⟩ := exists_nat_gt (⟪p.1, u⟫_ℝ / (p.2 - ⟪p.1, u⟫_ℝ))
      obtain ⟨n, hnN, hn_lt⟩ := hp_inf N
      have hn1 : ⟪p.1, u⟫_ℝ / (p.2 - ⟪p.1, u⟫_ℝ) < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hnN)
      have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn1
      have hdiv : ⟪p.1, u⟫_ℝ / ((n : ℝ) + 1) < p.2 - ⟪p.1, u⟫_ℝ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
      have hadd : (1 + 1 / ((n : ℝ) + 1)) * ⟪p.1, u⟫_ℝ =
          ⟪p.1, u⟫_ℝ + ⟪p.1, u⟫_ℝ / ((n : ℝ) + 1) := by ring
      linarith
  have hinner_eq : ⟪p.1, u⟫_ℝ = 1 := le_antisymm hinner_le (h1_le_p2.trans hp2_le_inner)
  have hdiff_sq : ‖p.1 - u‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hp_norm, hu.1, hinner_eq]; ring
  exact ⟨p, hpH, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)),
    le_antisymm (hp2_le_inner.trans hinner_le) h1_le_p2⟩

/-- **Empty-interior Helly lemma**: if a finite intersection of closed halfspaces in
`EuclideanSpace ℝ (Fin d)` has empty interior, then some `≤ d + 1` of them intersect in a set of
Lebesgue measure `0`. -/
theorem exists_subset_card_le_add_one_volume_eq_zero_of_interior_eq_empty {d : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d) × ℝ))
    (hint : interior (⋂ p ∈ H, closedHalfspace p.1 p.2) = ∅) :
    ∃ H₀ ⊆ H, #H₀ ≤ d + 1 ∧ volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) = 0 := by
  classical
  have hnot : ¬ (⋂ p ∈ H, interior (closedHalfspace p.1 p.2)).Nonempty := by
    have heq := H.finite_toSet.interior_biInter (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      closedHalfspace p.1 p.2)
    change interior (⋂ p ∈ H, closedHalfspace p.1 p.2) =
      ⋂ p ∈ H, interior (closedHalfspace p.1 p.2) at heq
    rw [← heq, hint]; exact not_nonempty_empty
  by_contra! hpos; apply hnot
  refine Convex.helly_theorem' (fun p _ ↦ (convex_closedHalfspace p.1 p.2).interior)
    fun I hIH hIcard ↦ ?_
  rw [finrank_euclideanSpace_fin] at hIcard
  have hconvI : Convex ℝ (⋂ p ∈ I, closedHalfspace p.1 p.2) :=
    convex_iInter fun p ↦ convex_iInter fun _ ↦ convex_closedHalfspace p.1 p.2
  have hinter_ne := hconvI.addHaar_pos_iff_interior_nonempty.mp
    (pos_iff_ne_zero.mpr (hpos I hIH hIcard))
  have heqI := I.finite_toSet.interior_biInter (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
    closedHalfspace p.1 p.2)
  change interior (⋂ p ∈ I, closedHalfspace p.1 p.2) =
    ⋂ p ∈ I, interior (closedHalfspace p.1 p.2) at heqI
  rwa [heqI] at hinter_ne

/-- **Quantitative John contact-cone lemma**: for any compact convex set `K` in affine John position
in a nontrivial finite-dimensional real inner product space `E` of dimension `d`, there is a finite
subset `C ⊆ johnContactSet K` spanning `E` such that every unit vector `e` satisfies
`1 / d ≤ ⟪e, u⟫_ℝ` for some `u ∈ C`. -/
theorem exists_mem_inv_finrank_le_inner_of_isAffineJohnPosition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK : IsAffineJohnPosition K) :
    ∃ C : Finset E, (C : Set E) ⊆ johnContactSet K ∧
      Submodule.span ℝ (C : Set E) = ⊤ ∧
      ∀ e : E, ‖e‖ = 1 → ∃ u ∈ C, 1 / (Module.finrank ℝ E : ℝ) ≤ ⟪e, u⟫_ℝ := by
  classical
  obtain ⟨m, u_raw, c, hu, hc, hcsum, hid, hzero⟩ :=
    hK.exists_sum_rankOne_eq_id_and_sum_eq_zero hK_conv hK_comp
  have hm : 0 < m := by
    by_contra hm0; have hm' : m = 0 := by omega
    subst hm'; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcsum
    have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr finrank_pos; linarith
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let C : Finset E := Finset.univ.image u_raw
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, Finset.coe_image, Finset.coe_univ, Set.image_univ]; rintro _ ⟨i, rfl⟩; exact hu i
  · rw [eq_top_iff]; intro y _
    have hy : y = ∑ i : Fin m, (c i * ⟪u_raw i, y⟫_ℝ) • u_raw i := by
      have hidy := congrArg (fun A : E →L[ℝ] E ↦ A y) hid
      simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply] at hidy
      conv_lhs => rw [← hidy]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul (c i) ⟪u_raw i, y⟫_ℝ (u_raw i)).symm
    rw [hy]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · intro e he
    let α : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪e, u_raw i⟫_ℝ
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪e, u_raw i⟫_ℝ
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, c i * (1 + ⟪e, u_raw i⟫_ℝ) * (α - ⟪e, u_raw i⟫_ℝ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hc i).le (by
        have hcs := abs_real_inner_le_norm e (u_raw i)
        rw [he, (mem_johnContactSet_iff.mp (hu i)).1, mul_one] at hcs
        linarith [(abs_le.mp hcs).1]))
        (sub_nonneg.mpr (Finset.le_sup' (fun j ↦ ⟪e, u_raw j⟫_ℝ) (Finset.mem_univ i)))
    have hsum_inner : ∑ i : Fin m, c i * ⟪e, u_raw i⟫_ℝ = 0 := by
      simpa only [inner_sum, inner_smul_right, inner_zero_right] using
        congrArg (fun z : E ↦ ⟪e, z⟫_ℝ) hzero
    have hsum_sq : ∑ i : Fin m, c i * ⟪e, u_raw i⟫_ℝ ^ 2 = 1 := by
      have hid_e := congrArg (fun A : E →L[ℝ] E ↦ ⟪e, A e⟫_ℝ) hid
      simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
        inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow] at hid_e
      rw [← hid_e]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u_raw i) e]; ring
    have hcalc : ∑ i : Fin m, c i * (1 + ⟪e, u_raw i⟫_ℝ) * (α - ⟪e, u_raw i⟫_ℝ) =
        α * (Module.finrank ℝ E : ℝ) - 1 := by
      have hsplit : ∑ i : Fin m, c i * (1 + ⟪e, u_raw i⟫_ℝ) * (α - ⟪e, u_raw i⟫_ℝ) =
          α * (∑ i : Fin m, c i) + (α - 1) * (∑ i : Fin m, c i * ⟪e, u_raw i⟫_ℝ) -
            ∑ i : Fin m, c i * ⟪e, u_raw i⟫_ℝ ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit, hcsum, hsum_inner, hsum_sq]; ring
    rw [hcalc] at hsum_nonneg
    refine ⟨u_raw i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀), ?_⟩
    rw [one_div, inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr finrank_pos), ← hi₀]; linarith

private lemma closedBall_inv_dim_subset_convexHull {d : ℕ}
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty)
    (hC_cov : ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 → ∃ u ∈ C, 1 / (d : ℝ) ≤ ⟪e, u⟫_ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / (d : ℝ)) ⊆ convexHull ℝ (C : Set _) := by
  let E := EuclideanSpace ℝ (Fin d)
  intro x hx; by_contra hx_not
  obtain ⟨f, t, hft, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (C.finite_toSet.isCompact_convexHull ℝ).isClosed hx_not
  let e₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfe (z : E) : f z = ⟪e₀, z⟫_ℝ := by
    change f z = (InnerProductSpace.toDual ℝ E) e₀ z; simp [e₀]
  obtain ⟨u₀, hu₀⟩ := hC_ne
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := hft u₀ (subset_convexHull ℝ _ hu₀); rw [hfe, h0, inner_zero_left] at h1
    rw [hfe, h0, inner_zero_left] at hfx; linarith
  let e : E := ‖e₀‖⁻¹ • e₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he₀_pos.le), inv_mul_cancel₀ he₀_pos.ne']
  obtain ⟨u, huC, hu_ge⟩ := hC_cov e he_norm
  have hlt_ux : ⟪e, u⟫_ℝ < ⟪e, x⟫_ℝ := by
    simp only [e, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left ((hfe u ▸ hft u (subset_convexHull ℝ _ huC)).trans (hfe x ▸ hfx))
      (inv_pos.mpr he₀_pos)
  have hle_x : ⟪e, x⟫_ℝ ≤ 1 / (d : ℝ) :=
    (real_inner_le_norm e x).trans (by rw [he_norm, one_mul]; exact mem_closedBall_zero_iff.mp hx)
  linarith

private lemma boundary_ray_caratheodory {d : ℕ}
    {C : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ convexHull ℝ (C : Set _))
    {s : EuclideanSpace ℝ (Fin d)} (hs_ne : s ≠ 0) :
    ∃ (t₀ : ℝ) (k : ℕ) (w : Fin k → EuclideanSpace ℝ (Fin d)) (lam : Fin k → ℝ),
      r / ‖s‖ ≤ t₀ ∧ k ≤ d ∧ (∀ i, w i ∈ C) ∧ (∀ i, 0 < lam i) ∧
      (∑ i, lam i = 1) ∧ (∑ i, lam i • w i = -(t₀ • s)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let P : Set E := convexHull ℝ (C : Set E)
  have hP_comp : IsCompact P := C.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (C : Set E)
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  let r₀ : ℝ := r / ‖s‖
  have hr₀_pos : 0 < r₀ := div_pos hr hs_pos
  have hr₀_mem : -(r₀ • s) ∈ P := hball <| by
    rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hr₀_pos.le]
    dsimp [r₀]; rw [div_mul_cancel₀ r hs_pos.ne']
  let f : ℝ → E := fun t ↦ -(t • s)
  have hf_emb : Topology.IsClosedEmbedding f := by
    have hf_eq : f = fun t : ℝ ↦ t • (-s) := by ext t; simp [f]
    exact hf_eq ▸ isClosedEmbedding_smul_left (neg_ne_zero.mpr hs_ne)
  obtain ⟨t₀, ⟨ht₀P, ht₀_nn⟩, ht₀_max⟩ :=
    ((hf_emb.isCompact_preimage hP_comp).inter_right isClosed_Ici).exists_isGreatest
      ⟨r₀, hr₀_mem, hr₀_pos.le⟩
  let z : E := -(t₀ • s)
  have hz_not_int : z ∉ interior P := fun hz_int ↦ by
    obtain ⟨u, ht₀u, hsub⟩ := exists_Ico_subset_of_mem_nhds
      ((isOpen_interior.preimage hf_emb.continuous).mem_nhds hz_int) ⟨t₀ + 1, by linarith⟩
    have hmem : f ((t₀ + u) / 2) ∈ P := interior_subset (hsub ⟨by linarith, by linarith⟩)
    linarith [ht₀_max ⟨hmem, mem_Ici.mpr (by linarith [mem_Ici.mp ht₀_nn])⟩]
  have h0_int : (0 : E) ∈ interior P := interior_mono (ball_subset_closedBall.trans hball)
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)
  obtain ⟨l, hl_lt⟩ := geometric_hahn_banach_open_point hP_conv.interior isOpen_interior hz_not_int
  have hl_z_pos : 0 < l z := by simpa using hl_lt 0 h0_int
  have hl_le : ∀ y ∈ P, l y ≤ l z := fun y hy ↦ closure_minimal (fun u hu ↦ (hl_lt u hu).le)
    (isClosed_le l.continuous continuous_const)
    (hP_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩ ▸ subset_closure hy)
  let C_face : Finset E := C.filter fun y ↦ l y = l z
  have hz_face : z ∈ convexHull ℝ (C_face : Set E) := by
    obtain ⟨ι, _, p, α, hp_sub, -, hα_pos, hα_sum, hα_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull ht₀P
    change ∑ i, α i • p i = z at hα_eq
    have hp_face (i : ι) : p i ∈ (C_face : Set E) := by
      have hpC : p i ∈ C := Finset.mem_coe.mp (hp_sub (mem_range_self i))
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hpC, le_antisymm (hl_le _ (subset_convexHull ℝ _ hpC)) ?_⟩)
      by_contra! hlt
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
        (hl_le _ (subset_convexHull ℝ _ (hp_sub (mem_range_self j)))) (hα_pos j).le)
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hα_pos i)⟩
      have hlz : l z = ∑ j : ι, α j * l (p j) := by
        rw [← hα_eq, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, hα_sum, one_mul, ← hlz] at hsum_lt; exact hsum_lt.false
    rw [← hα_eq]; exact (convex_convexHull ℝ (C_face : Set E)).sum_mem
      (fun i _ ↦ (hα_pos i).le) hα_sum fun i _ ↦ subset_convexHull ℝ _ (hp_face i)
  obtain ⟨ι, _, w₀, lam₀, hw₀_sub, hw₀_aff, hlam₀_pos, hlam₀_sum, hlam₀_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz_face
  have hker_lt : Module.finrank ℝ (LinearMap.ker (l : E →ₗ[ℝ] ℝ)) < d := by
    have hne_top : LinearMap.ker (l : E →ₗ[ℝ] ℝ) ≠ ⊤ := fun htop ↦ by
      have : l z = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top); linarith
    exact (Submodule.finrank_lt hne_top).trans_eq finrank_euclideanSpace_fin
  have hspan_le : vectorSpan ℝ (Set.range w₀) ≤ LinearMap.ker (l : E →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hi := Finset.mem_filter.mp (Finset.mem_coe.mp (hw₀_sub (mem_range_self i)))
    have hj := Finset.mem_filter.mp (Finset.mem_coe.mp (hw₀_sub (mem_range_self j)))
    dsimp only; rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      vsub_eq_sub, map_sub, hi.2, hj.2, sub_self]
  have hcard : Fintype.card ι ≤ d := by
    have h1 := hw₀_aff.card_le_finrank_succ; have h2 := Submodule.finrank_mono hspan_le; omega
  let σ := Fintype.equivFin ι
  refine ⟨t₀, Fintype.card ι, w₀ ∘ σ.symm, lam₀ ∘ σ.symm, ht₀_max ⟨hr₀_mem, hr₀_pos.le⟩, hcard,
    fun i ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp (hw₀_sub (mem_range_self (σ.symm i))))).1,
    fun i ↦ hlam₀_pos (σ.symm i),
    by simpa only [Function.comp_apply] using (σ.symm.sum_comp lam₀).trans hlam₀_sum,
    by simpa only [Function.comp_apply] using
      (σ.symm.sum_comp fun j ↦ lam₀ j • w₀ j).trans hlam₀_eq⟩

private lemma exists_max_det_contact_basis {d : ℕ} (hd : 1 ≤ d)
    {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC_span : Submodule.span ℝ (C : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hC_cov : ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 → ∃ u ∈ C, 1 / (d : ℝ) ≤ ⟪e, u⟫_ℝ) :
    ∃ (u v : Fin d → EuclideanSpace ℝ (Fin d)), (∀ j, u j ∈ C) ∧
      (∀ j, ‖v j‖ ≤ d) ∧ (∀ x, x = ∑ j, ⟪u j, x⟫_ℝ • v j) ∧
      (∀ j, ⟪v ⟨0, hd⟩, u j⟫_ℝ = if j = ⟨0, hd⟩ then 1 else 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let B : Basis (Fin d) ℝ E := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  obtain ⟨s_lin, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (C : Set E)
  have hs_fin : Finite s_lin := (C.finite_toSet.subset hs_sub).to_subtype
  let : Fintype s_lin := Fintype.ofFinite s_lin
  have hs_card : Fintype.card s_lin = d := by
    have hfr := finrank_span_set_eq_card (R := ℝ) (s := s_lin) hs_li
    rw [hs_span, hC_span, finrank_top, finrank_euclideanSpace_fin, Set.toFinset_card] at hfr
    exact hfr.symm
  let eqv_s : Fin d ≃ s_lin := (Fintype.equivFinOfCardEq hs_card).symm
  let f₀ : Fin d → C := fun j ↦ ⟨(eqv_s j).1, hs_sub (eqv_s j).2⟩
  have hf₀_det : B.det (fun j ↦ (f₀ j : E)) ≠ 0 := by
    have hr : Set.range (fun j ↦ (f₀ j : E)) = s_lin := by
      ext x; simp only [Set.mem_range, f₀]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv_s j).2, fun hx ↦ ⟨eqv_s.symm ⟨x, hx⟩, by simp⟩⟩
    have hsp : Submodule.span ℝ (Set.range fun j ↦ (f₀ j : E)) = ⊤ := by rw [hr, hs_span, hC_span]
    exact ((B.is_basis_iff_det).mp ⟨hs_li.comp (fun j ↦ eqv_s j) eqv_s.injective, hsp⟩).ne_zero
  obtain ⟨f_max, -, hf_max⟩ := Finset.univ.exists_max_image
    (fun f : Fin d → C ↦ |B.det (fun j ↦ (f j : E))|) ⟨f₀, Finset.mem_univ f₀⟩
  let u : Fin d → E := fun j ↦ (f_max j : E)
  have hu_det_pos : 0 < |B.det u| :=
    lt_of_lt_of_le (abs_pos.mpr hf₀_det) (hf_max f₀ (Finset.mem_univ f₀))
  have hu_basis := (B.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hu_det_pos))
  let b : Basis (Fin d) ℝ E := Basis.mk hu_basis.1 hu_basis.2.ge
  let v : Fin d → E :=
    fun j ↦ (InnerProductSpace.toDual ℝ E).symm (b.coord j).toContinuousLinearMap
  have hv_inner (j : Fin d) (x : E) : ⟪v j, x⟫_ℝ = b.coord j x := by
    change (InnerProductSpace.toDual ℝ E) (v j) x = b.coord j x; simp [v]
  have hb_coe (j : Fin d) : b j = u j := by simp [b]
  have hv_le_one (j : Fin d) {w : E} (hw : w ∈ C) : |⟪v j, w⟫_ℝ| ≤ 1 := by
    have hupdate : B.det (Function.update u j w) = ⟪v j, w⟫_ℝ * B.det u := by
      have hw_sum : w = ∑ k : Fin d, ⟪v k, w⟫_ℝ • u k := by
        conv_lhs => rw [← b.sum_repr w]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hv_inner k w, b.coord_apply, hb_coe]
      conv_lhs => rw [hw_sum, B.det.map_update_sum Finset.univ j (fun k ↦ ⟪v k, w⟫_ℝ • u k) u]
      rw [Finset.sum_eq_single j]
      · rw [B.det.map_update_smul, Function.update_eq_self, smul_eq_mul]
      · intro k _ hkj; rw [B.det.map_update_smul, smul_eq_mul,
          B.det.map_eq_zero_of_eq (Function.update u j (u k)) (by simp [hkj]) hkj.symm, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hmax := hf_max (Function.update f_max j ⟨w, hw⟩) (Finset.mem_univ _)
    have hdet_eq : B.det (fun k ↦ (Function.update f_max j ⟨w, hw⟩ k : E)) =
        B.det (Function.update u j w) := by
      congr 1; ext k; by_cases hkj : k = j <;> simp [hkj, u]
    rw [hdet_eq, hupdate, abs_mul] at hmax
    exact (mul_le_iff_le_one_left hu_det_pos).mp hmax
  refine ⟨u, v, fun j ↦ (f_max j).2, fun j ↦ ?_, fun x ↦ ?_, fun j ↦ ?_⟩
  · by_cases hv0 : v j = 0
    · rw [hv0, norm_zero]; positivity
    · have hv_pos : 0 < ‖v j‖ := norm_pos_iff.mpr hv0
      obtain ⟨w, hwC, hw_ge⟩ := hC_cov (‖v j‖⁻¹ • v j) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])
      rw [inner_smul_left, RCLike.conj_to_real] at hw_ge
      exact (inv_le_inv₀ (Nat.cast_pos.mpr hd) hv_pos).mp (by
        simpa using hw_ge.trans (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hv_le_one j hwC)) (inv_nonneg.mpr hv_pos.le)))
  · refine ext_inner_left ℝ fun y ↦ ?_
    have hy : y = ∑ j : Fin d, ⟪v j, y⟫_ℝ • u j := by
      conv_lhs => rw [← b.sum_repr y]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_inner j y, b.coord_apply, hb_coe]
    calc ⟪y, x⟫_ℝ = ∑ j : Fin d, ⟪v j, y⟫_ℝ * ⟪u j, x⟫_ℝ := by
          conv_lhs => rw [hy]; simp only [sum_inner, real_inner_smul_left]
      _ = ⟪y, ∑ j : Fin d, ⟪u j, x⟫_ℝ • v j⟫_ℝ := by
          simp only [inner_sum, inner_smul_right, real_inner_comm]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rw [hv_inner, b.coord_apply, ← hb_coe, b.repr_self, Finsupp.single_apply, eq_comm]

/-- **Quantitative Steinitz / max-determinant and boundary-ray Carathéodory lemma**: if
`K = ⋂ p ∈ H, closedHalfspace p.1 p.2` is compact in affine John position in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with unit normals `‖p.1‖ = 1`, then there exist at most
`2 * d` halfspaces `H₀ ⊆ H` whose intersection lies in `closedBall 0 (d^2 * (d^2 + d))` and has
volume at most `(d^2 * (d^2 + d))^d * volume K`. -/
theorem exists_subset_card_le_two_mul_volume_le_of_isAffineJohnPosition
    {d : ℕ} (hd : 1 ≤ d) (H : Finset (EuclideanSpace ℝ (Fin d) × ℝ))
    (hnorm : ∀ p ∈ H, ‖p.1‖ = 1) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_eq : K = ⋂ p ∈ H, closedHalfspace p.1 p.2)
    (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    ∃ H₀ ⊆ H, #H₀ ≤ 2 * d ∧
      (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)) ∧
      volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤
        ENNReal.ofReal (((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)) ^ d) * volume K := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  obtain ⟨C, hC_sub, hC_span, hC_cov⟩ := exists_mem_inv_finrank_le_inner_of_isAffineJohnPosition
    (hK_eq ▸ convex_iInter fun p ↦ convex_iInter fun _ ↦ convex_closedHalfspace p.1 p.2) hK_comp hK
  rw [finrank_euclideanSpace_fin] at hC_cov
  have hC_ne : C.Nonempty := by
    by_contra hC₀; rw [Finset.not_nonempty_iff_eq_empty] at hC₀
    rw [hC₀, Finset.coe_empty, Submodule.span_empty] at hC_span; exact bot_ne_top hC_span
  obtain ⟨u, v, huC, hv_norm, hv_repr, hv_orth⟩ := exists_max_det_contact_basis hd hC_span hC_cov
  let s : E := ∑ j : Fin d, u j
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have h0 : ⟪v ⟨0, hd⟩, s⟫_ℝ = 0 := by rw [hs0, inner_zero_right]
    have h1 : ⟪v ⟨0, hd⟩, s⟫_ℝ = 1 := by simp [s, inner_sum, hv_orth]
    linarith
  have hs_norm : ‖s‖ ≤ d := (norm_sum_le Finset.univ u).trans_eq (by
    calc ∑ j : Fin d, ‖u j‖ = ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ (mem_johnContactSet_iff.mp (hC_sub (huC j))).1
      _ = d := by simp)
  obtain ⟨t₀, k, w, lam, ht₀_ge, hk_le, hwC, hlam_pos, hlam_sum, hlam_eq⟩ :=
    boundary_ray_caratheodory (by positivity : (0 : ℝ) < 1 / (d : ℝ))
      (closedBall_inv_dim_subset_convexHull hC_ne hC_cov) hs_ne
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (div_pos (by positivity) (norm_pos_iff.mpr hs_ne)) ht₀_ge
  have ht₀_inv : t₀⁻¹ ≤ (d : ℝ) ^ 2 := by
    calc t₀⁻¹ ≤ (1 / (d : ℝ) / ‖s‖)⁻¹ :=
          inv_anti₀ (div_pos (by positivity) (norm_pos_iff.mpr hs_ne)) ht₀_ge
      _ = d * ‖s‖ := by field_simp
      _ ≤ d * d := mul_le_mul_of_nonneg_left hs_norm hd_real.le
      _ = (d : ℝ) ^ 2 := (sq _).symm
  let C₀ : Finset E := Finset.univ.image u ∪ Finset.univ.image w
  have hC₀_sub : (C₀ : Set E) ⊆ johnContactSet K := fun q hq ↦ by
    rw [Finset.mem_coe, Finset.mem_union] at hq
    rcases hq with hq₁ | hq₂
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq₁; exact hC_sub (huC j)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq₂; exact hC_sub (hwC i)
  have hC₀_card : #C₀ ≤ 2 * d := (Finset.card_union_le _ _).trans (by
    have := add_le_add (Finset.card_image_le (s := Finset.univ) (f := u))
      (Finset.card_image_le (s := Finset.univ) (f := w))
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega)
  choose p_of hp_mem hp_fst hp_snd using fun q : C₀ ↦
    exists_mem_eq_of_mem_johnContactSet_iInter_closedHalfspace hK_eq hK.closedBall_subset hnorm
      (hC₀_sub q.2)
  let H₀ : Finset (E × ℝ) := C₀.attach.image p_of
  have hH₀_ball : (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ⊆
      closedBall (0 : E) ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)) := fun x hx ↦ by
    have hC₀_le (q : E) (hq : q ∈ C₀) : ⟪q, x⟫_ℝ ≤ 1 := by
      have hx_p := mem_closedHalfspace_iff.mp (mem_iInter₂.mp hx (p_of ⟨q, hq⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_attach C₀ ⟨q, hq⟩)))
      rwa [hp_fst ⟨q, hq⟩, hp_snd ⟨q, hq⟩] at hx_p
    have hux_le (j : Fin d) : ⟪u j, x⟫_ℝ ≤ 1 :=
      hC₀_le (u j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hzx_le : ⟪-(t₀ • s), x⟫_ℝ ≤ 1 := by
      rw [← hlam_eq, sum_inner]
      calc ∑ i : Fin k, ⟪lam i • w i, x⟫_ℝ
          = ∑ i : Fin k, lam i * ⟪w i, x⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
        _ ≤ ∑ i : Fin k, lam i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (hC₀_le (w i) (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) (hlam_pos i).le
        _ = 1 := by simp [hlam_sum]
    have hsx_ge : -((d : ℝ) ^ 2) ≤ ∑ j : Fin d, ⟪u j, x⟫_ℝ := by
      have h1 : -(t₀ * ∑ j : Fin d, ⟪u j, x⟫_ℝ) ≤ 1 := by
        simpa [s, inner_neg_left, real_inner_smul_left, sum_inner] using hzx_le
      have h2 := mul_le_mul_of_nonneg_left (show -1 ≤ t₀ * ∑ j : Fin d, ⟪u j, x⟫_ℝ by linarith)
        (inv_nonneg.mpr ht₀_pos.le)
      rw [mul_neg_one, ← mul_assoc, inv_mul_cancel₀ ht₀_pos.ne', one_mul] at h2; linarith
    have hux_abs (j₀ : Fin d) : |⟪u j₀, x⟫_ℝ| ≤ (d : ℝ) ^ 2 + d := by
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      rw [abs_le]; refine ⟨?_, (hux_le j₀).trans (by nlinarith)⟩
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun j ↦ ⟪u j, x⟫_ℝ) (Finset.mem_univ j₀)).symm
      have hrest : ∑ j ∈ Finset.univ.erase j₀, ⟪u j, x⟫_ℝ ≤ d :=
        (Finset.sum_le_sum fun j _ ↦ hux_le j).trans <|
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ zero_le_one).trans_eq (by simp)
      linarith
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖∑ j : Fin d, ⟪u j, x⟫_ℝ • v j‖ := by conv_lhs => rw [hv_repr x]
      _ ≤ ∑ j : Fin d, ‖⟪u j, x⟫_ℝ • v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, |⟪u j, x⟫_ℝ| * ‖v j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin d, ((d : ℝ) ^ 2 + d) * d := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hux_abs j) (hv_norm j) (norm_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d) := by simp; ring
  let R_d : ℝ := (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)
  refine ⟨H₀, fun p hp ↦ by obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp; exact hp_mem q,
    (Finset.card_image_le.trans (by simp)).trans hC₀_card, hH₀_ball, ?_⟩
  calc volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2)
      ≤ volume (closedBall (0 : E) R_d) := measure_mono hH₀_ball
    _ = ENNReal.ofReal (R_d ^ d) * volume (closedBall (0 : E) 1) := by
        rw [Measure.addHaar_closedBall' volume (0 : E) (by positivity), finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ ENNReal.ofReal (R_d ^ d) * volume K := by gcongr; exact hK.closedBall_subset

private lemma adjoint_ne_zero_of_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) {a : E} (ha : a ≠ 0) :
    (L.toContinuousLinearMap.adjoint) a ≠ 0 := fun h0 ↦ by
  have h1 : ⟪L.symm a, L.toContinuousLinearMap.adjoint a⟫_ℝ = 0 := by rw [h0, inner_zero_right]
  rw [ContinuousLinearMap.adjoint_inner_right] at h1
  have h2 : L.toContinuousLinearMap (L.symm a) = a := L.apply_symm_apply a
  rw [h2, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h1; exact ha h1

private lemma affineEquiv_image_closedHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : E ≃ᵃ[ℝ] E) {a : E} (ha : a ≠ 0)
    (b : ℝ) :
    ∃ (a' : E) (b' : ℝ), ‖a'‖ = 1 ∧ e '' closedHalfspace a b = closedHalfspace a' b' := by
  let L : E ≃ₗ[ℝ] E := e.symm.linear
  let w : E := L.toContinuousLinearMap.adjoint a
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (adjoint_ne_zero_of_linearEquiv L ha)
  refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹ * (b - ⟪a, e.symm 0⟫_ℝ), by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'], ?_⟩
  ext y
  have hmem : y ∈ e '' closedHalfspace a b ↔ e.symm y ∈ closedHalfspace a b :=
    ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have he_symm : e.symm y = L y + e.symm 0 := by
    have h := e.symm.map_vadd 0 y; simpa [L, vadd_eq_add] using h
  have hinner : ⟪a, L y⟫_ℝ = ⟪w, y⟫_ℝ := by
    calc ⟪a, L y⟫_ℝ = ⟪L.toContinuousLinearMap y, a⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, w⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap y a).symm
      _ = ⟪w, y⟫_ℝ := real_inner_comm _ _
  rw [hmem, mem_closedHalfspace_iff, mem_closedHalfspace_iff, he_symm, inner_add_right,
    hinner, inner_smul_left, RCLike.conj_to_real]
  refine ⟨fun hle ↦ mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hw_pos.le),
    fun hle ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hle hw_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, ← mul_assoc,
    mul_inv_cancel₀ hw_pos.ne', one_mul] at h1; linarith

private lemma volume_image_affineEquiv {d : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ]
    EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (e '' S) = ENNReal.ofReal |(e.linear : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).det| * volume S := by
  have he_eq : e '' S = e 0 +ᵥ (e.linear '' S) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    have he_app (x : EuclideanSpace ℝ (Fin d)) : e x = e.linear x + e 0 := by
      have h := e.map_vadd 0 x; simpa [vadd_eq_add] using h
    refine ⟨by rintro ⟨x, hx, rfl⟩; refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩; rw [he_app x, add_comm],
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩; rw [he_app x, add_comm]⟩
  rw [he_eq, measure_vadd]; exact Measure.addHaar_image_linearMap volume (e.linear : _ →ₗ[ℝ] _) S

private lemma volume_helly_of_john_bound {d : ℕ} (hd : 2 ≤ d) {C v : ℝ} (hC : 1 ≤ C) (hCv : C ≤ v)
    (hjohn : ∀ (H : Finset (EuclideanSpace ℝ (Fin d) × ℝ)), (∀ p ∈ H, ‖p.1‖ = 1) →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), K = ⋂ p ∈ H, closedHalfspace p.1 p.2 →
      IsCompact K → IsAffineJohnPosition K → ∃ H₀ ⊆ H, #H₀ ≤ 2 * d ∧
        volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal C * volume K)
    (F : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hF_card : 2 * d ≤ #F)
    (hF_conv : ∀ X ∈ F, Convex ℝ X)
    (hF_vol : ∀ G ⊆ F, #G = 2 * d → ENNReal.ofReal v < volume (⋂ X ∈ G, X)) :
    ENNReal.ofReal 1 < volume (⋂ X ∈ F, X) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  by_contra! hle_one
  have hd_pos : 1 ≤ d := by omega
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨R, hR_ge, hR_vol⟩ := exists_closedBall_radius_of_forall_lt
    (fun G : F.powersetCard (2 * d) ↦ (ENNReal.ofReal_le_ofReal hCv).trans_lt
      (hF_vol G.1 (Finset.mem_powersetCard.mp G.2).1 (Finset.mem_powersetCard.mp G.2).2))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  obtain ⟨G₀_raw, hG₀_sub, hG₀_card⟩ := Finset.exists_subset_card_eq hF_card
  let vals := (F.powersetCard (2 * d)).attach.image fun G ↦
    (volume ((⋂ X ∈ G.1, X) ∩ closedBall (0 : E) R)).toReal
  have hvals_ne : vals.Nonempty := ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_attach _ ⟨G₀_raw, Finset.mem_powersetCard.mpr ⟨hG₀_sub, hG₀_card⟩⟩)⟩
  let M : ℝ := vals.min' hvals_ne
  have hM_gt : C < M := by
    rw [Finset.lt_min'_iff]; intro y hy; obtain ⟨G, -, rfl⟩ := Finset.mem_image.mp hy
    have hfin : volume ((⋂ X ∈ G.1, X) ∩ closedBall (0 : E) R) ≠ ⊤ :=
      ((isCompact_closedBall (0 : E) R).isBounded.subset inter_subset_right).measure_lt_top.ne
    exact (ENNReal.ofReal_lt_iff_lt_toReal hC_pos.le hfin).mp (hR_vol G)
  let ε : ℝ := (M / C - 1) / 2
  have hε : 0 < ε := by have := (one_lt_div hC_pos).mpr hM_gt; dsimp [ε]; linarith
  have hCε_lt : C * (1 + ε) < M := by
    have heq : C * (1 + ε) = (C + M) / 2 := by dsimp [ε]; field_simp; ring
    linarith
  let G_F : Finset (Set E) := F.image fun X ↦ closure (X ∩ closedBall (0 : E) R)
  have hGF_vol : volume (⋂ K ∈ G_F, K) ≤ ENNReal.ofReal 1 := by
    have hbi : (⋂ K ∈ G_F, K) = ⋂ X ∈ F, closure (X ∩ closedBall (0 : E) R) := by
      ext x; simp only [G_F, mem_iInter, Finset.mem_image, forall_exists_index, and_imp]
      exact ⟨fun h X hXF ↦ h _ X hXF rfl, fun h _ X hXF heq ↦ heq ▸ h X hXF⟩
    exact hbi ▸ (volume_iInter_closure_inter_closedBall_le R hF_conv).trans hle_one
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨H, -, hH_prop, hH_ball, hH_vol⟩ := exists_halfspace_cover_of_finite_family hd_pos hR hε
    (hF_ne.image _)
    (fun K hK ↦ by
      obtain ⟨X, hXF, rfl⟩ := Finset.mem_image.mp (show K ∈ Finset.image _ F from hK)
      exact ((hF_conv X hXF).inter (convex_closedBall 0 R)).closure)
    (fun K hK ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (show K ∈ Finset.image _ F from hK)
      exact (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
        (closure_minimal inter_subset_right isClosed_closedBall))
    (fun K hK ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (show K ∈ Finset.image _ F from hK)
      exact closure_minimal inter_subset_right isClosed_closedBall)
  let P : Set E := ⋂ p ∈ H, closedHalfspace p.1 p.2
  have hP_comp : IsCompact P := (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset
    (isClosed_biInter fun p _ ↦ isClosed_closedHalfspace p.1 p.2) hH_ball
  have hP_vol : volume P ≤ ENNReal.ofReal (1 + ε) := by
    calc volume P ≤ volume (⋂ K ∈ G_F, K) + ENNReal.ofReal ε := hH_vol
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (1 + ε) := (ENNReal.ofReal_add zero_le_one hε.le).symm
  have hH₀_ex : ∃ H₀ ⊆ H, #H₀ ≤ 2 * d ∧
      volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal (C * (1 + ε)) := by
    rcases (interior P).eq_empty_or_nonempty with hint | hint
    · obtain ⟨H₀, hH₀_sub, hH₀_card, hH₀_vol⟩ :=
        exists_subset_card_le_add_one_volume_eq_zero_of_interior_eq_empty H hint
      exact ⟨H₀, hH₀_sub, by omega, by rw [hH₀_vol]; exact bot_le⟩
    · obtain ⟨e, he_john⟩ := exists_affineEquiv_isAffineJohnPosition hP_comp hint
      have he_half (p : H) : ∃ (a' : E) (b' : ℝ), ‖a'‖ = 1 ∧
          e '' closedHalfspace p.1.1 p.1.2 = closedHalfspace a' b' :=
        affineEquiv_image_closedHalfspace e
          (norm_ne_zero_iff.mp (by rw [(hH_prop p.1 p.2).1]; exact one_ne_zero)) p.1.2
      choose a_of b_of ha_norm he_eq using he_half
      let H' : Finset (E × ℝ) := H.attach.image fun p ↦ (a_of p, b_of p)
      have hK_eq : e '' P = ⋂ q ∈ H', closedHalfspace q.1 q.2 := by
        ext y; simp only [P, H', mem_image, mem_iInter, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_,
          fun hy ↦ ⟨e.symm y, fun p hpH ↦ ?_, e.apply_symm_apply y⟩⟩
        · rintro _ ⟨p, hpH, rfl⟩; rw [← he_eq ⟨p, hpH⟩]; exact ⟨x, hx p hpH, hxy⟩
        have hy_q := hy (a_of ⟨p, hpH⟩, b_of ⟨p, hpH⟩) ⟨p, hpH, rfl⟩
        change y ∈ closedHalfspace (a_of ⟨p, hpH⟩) (b_of ⟨p, hpH⟩) at hy_q
        rw [← he_eq ⟨p, hpH⟩] at hy_q
        obtain ⟨z, hz, hzy⟩ := hy_q
        have hze : z = e.symm y := by rw [← hzy, e.symm_apply_apply]
        rwa [← hze]
      obtain ⟨H'₀, hH'₀_sub, hH'₀_card, hH'₀_vol⟩ := hjohn H'
        (fun q hq ↦ by obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact ha_norm p)
        (e '' P) hK_eq (hP_comp.image (AffineMap.continuous_linear_iff.1
          e.toAffineMap.linear.continuous_of_finiteDimensional)) he_john
      have hback (q : H'₀) : ∃ p : H, (a_of p, b_of p) = q.1 := by
        obtain ⟨p, -, hpq⟩ := Finset.mem_image.mp (hH'₀_sub q.2); exact ⟨p, hpq⟩
      choose p_back hp_back using hback
      let H₀ : Finset (E × ℝ) := H'₀.attach.image fun q ↦ (p_back q).1
      have he_img_sub : e '' (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ⊆
          ⋂ q ∈ H'₀, closedHalfspace q.1 q.2 := by
        rintro _ ⟨x, hx, rfl⟩; rw [mem_iInter₂]; intro q hq
        have hxq := mem_iInter₂.mp hx (p_back ⟨q, hq⟩).1
          (Finset.mem_image_of_mem _ (Finset.mem_attach H'₀ ⟨q, hq⟩))
        have hq_fst : q.1 = a_of (p_back ⟨q, hq⟩) := congrArg Prod.fst (hp_back ⟨q, hq⟩).symm
        have hq_snd : q.2 = b_of (p_back ⟨q, hq⟩) := congrArg Prod.snd (hp_back ⟨q, hq⟩).symm
        rw [hq_fst, hq_snd]; change e x ∈ closedHalfspace (a_of _) (b_of _)
        rw [← he_eq (p_back ⟨q, hq⟩)]; exact ⟨x, hxq, rfl⟩
      have hdet_pos : 0 < |(e.linear : E →ₗ[ℝ] E).det| :=
        abs_pos.mpr e.linear.isUnit_det'.ne_zero
      have hinv :=
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hdet_pos).ne' ENNReal.ofReal_ne_top
      have hmul : ENNReal.ofReal |(e.linear : E →ₗ[ℝ] E).det| *
            volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤
          ENNReal.ofReal |(e.linear : E →ₗ[ℝ] E).det| * (ENNReal.ofReal C * volume P) := by
        calc ENNReal.ofReal |(e.linear : E →ₗ[ℝ] E).det| *
              volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2)
            = volume (e '' (⋂ p ∈ H₀, closedHalfspace p.1 p.2)) :=
              (volume_image_affineEquiv e _).symm
          _ ≤ volume (⋂ q ∈ H'₀, closedHalfspace q.1 q.2) := measure_mono he_img_sub
          _ ≤ ENNReal.ofReal C * volume (e '' P) := hH'₀_vol
          _ = ENNReal.ofReal |(e.linear : E →ₗ[ℝ] E).det| * (ENNReal.ofReal C * volume P) := by
              rw [volume_image_affineEquiv e P, mul_left_comm]
      have hvol_le : volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal C * volume P := by
        rw [← one_mul (volume _), ← hinv, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hmul bot_le).trans_eq (by rw [← mul_assoc, hinv, one_mul])
      refine ⟨H₀, fun p hp ↦ by obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp; exact (p_back q).2,
        (Finset.card_image_le.trans (by simp)).trans hH'₀_card, hvol_le.trans ?_⟩
      calc ENNReal.ofReal C * volume P ≤ ENNReal.ofReal C * ENNReal.ofReal (1 + ε) :=
            mul_le_mul_of_nonneg_left hP_vol bot_le
        _ = ENNReal.ofReal (C * (1 + ε)) := (ENNReal.ofReal_mul hC_pos.le).symm
  obtain ⟨H₀, hH₀_sub, hH₀_card, hH₀_vol⟩ := hH₀_ex
  have hX_ex (p : H₀) : ∃ X ∈ F, X ∩ closedBall (0 : E) R ⊆ closedHalfspace p.1.1 p.1.2 := by
    obtain ⟨-, K, hK_GF, hK_sub⟩ := hH_prop p.1 (hH₀_sub p.2)
    obtain ⟨X, hXF, rfl⟩ := Finset.mem_image.mp (show K ∈ Finset.image _ F from hK_GF)
    exact ⟨X, hXF, subset_closure.trans hK_sub⟩
  choose X_of hX_mem hX_sub using hX_ex
  let G₀ : Finset (Set E) := H₀.attach.image X_of
  have hG₀_sub : G₀ ⊆ F := fun X hX ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hX; exact hX_mem p
  obtain ⟨G, hG₀G, hGF, hG_card⟩ := Finset.exists_subsuperset_card_eq hG₀_sub
    ((Finset.card_image_le.trans (by simp)).trans hH₀_card) hF_card
  have hsub_H₀ : (⋂ X ∈ G, X) ∩ closedBall (0 : E) R ⊆ ⋂ p ∈ H₀, closedHalfspace p.1 p.2 := by
    intro x hx; rw [mem_iInter₂]; intro p hp
    exact hX_sub ⟨p, hp⟩ ⟨mem_iInter₂.mp hx.1 _
      (hG₀G (Finset.mem_image_of_mem _ (Finset.mem_attach H₀ ⟨p, hp⟩))), hx.2⟩
  have hfin_G : volume ((⋂ X ∈ G, X) ∩ closedBall (0 : E) R) ≠ ⊤ :=
    ((isCompact_closedBall (0 : E) R).isBounded.subset inter_subset_right).measure_lt_top.ne
  have hM_le : ENNReal.ofReal M ≤ volume ((⋂ X ∈ G, X) ∩ closedBall (0 : E) R) := by
    rw [← ENNReal.ofReal_toReal hfin_G]
    exact ENNReal.ofReal_le_ofReal (Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_attach _ (⟨G, Finset.mem_powersetCard.mpr ⟨hGF, hG_card⟩⟩ :
        F.powersetCard (2 * d)))))
  have hlt : ENNReal.ofReal (C * (1 + ε)) < ENNReal.ofReal M :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hCε_lt)).mpr hCε_lt
  exact (lt_of_le_of_lt ((measure_mono hsub_H₀).trans hH₀_vol) (hlt.trans_le hM_le)).false

private lemma volume_helly_fintype_of_finset {d : ℕ} {v : ℝ} (hv : 1 ≤ v)
    (hfin : ∀ F : Finset (Set (EuclideanSpace ℝ (Fin d))), 2 * d ≤ #F →
      (∀ X ∈ F, Convex ℝ X) →
      (∀ G ⊆ F, #G = 2 * d → ENNReal.ofReal v < volume (⋂ X ∈ G, X)) →
      ENNReal.ofReal 1 < volume (⋂ X ∈ F, X))
    {ι : Type*} [Fintype ι] (F : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hcard : 2 * d ≤ Fintype.card ι) (hconv : ∀ i, Convex ℝ (F i))
    (hvol : ∀ G : Finset ι, #G = 2 * d → ENNReal.ofReal v < volume (⋂ i ∈ G, F i)) :
    ENNReal.ofReal 1 < volume (⋂ i, F i) := by
  classical
  let S : Finset (Set (EuclideanSpace ℝ (Fin d))) := Finset.univ.image F
  have hS_iInter : (⋂ X ∈ S, X) = ⋂ i, F i := by ext x; simp [S]
  by_cases hS_card : 2 * d ≤ #S
  · rw [← hS_iInter]
    refine hfin S hS_card (fun X hX ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX; exact hconv i) fun G hGS hG_card ↦ ?_
    have hpick (X : G) : ∃ i : ι, F i = X.1 := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hGS X.2); exact ⟨i, hi⟩
    choose i_of hi_of using hpick
    let Gι : Finset ι := G.attach.image i_of
    have hGι_inj : Set.InjOn i_of (G.attach : Set G) := fun X _ Y _ hij ↦
      Subtype.ext ((hi_of X).symm.trans (hij ▸ hi_of Y))
    have hG_eq : (⋂ i ∈ Gι, F i) = ⋂ X ∈ G, X := by
      ext x; simp only [Gι, mem_iInter, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      refine ⟨fun h X hXG ↦ ?_,
        fun h _ ⟨X, hXG, heq⟩ ↦ heq ▸ (hi_of ⟨X, hXG⟩).symm ▸ h X hXG⟩
      have hmem := h (i_of ⟨X, hXG⟩) ⟨X, hXG, rfl⟩; rwa [hi_of ⟨X, hXG⟩] at hmem
    rw [← hG_eq]; exact hvol Gι
      (by rw [Finset.card_image_of_injOn hGι_inj, Finset.card_attach, hG_card])
  · have hpick (X : S) : ∃ i : ι, F i = X.1 := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp X.2; exact ⟨i, hi⟩
    choose i_of hi_of using hpick
    let G₀ : Finset ι := S.attach.image i_of
    obtain ⟨G, hG₀G, -, hG_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ G₀)
      ((Finset.card_image_le.trans (by simp)).trans (Nat.le_of_not_ge hS_card))
      (by simpa using hcard)
    have hG_eq : (⋂ i ∈ G, F i) = ⋂ i, F i := by
      ext x; simp only [mem_iInter]
      refine ⟨fun hx i ↦ ?_, fun hx i _ ↦ hx i⟩
      let X : S := ⟨F i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hmem := hx (i_of X) (hG₀G (Finset.mem_image_of_mem _ (Finset.mem_attach S X)))
      rwa [hi_of X] at hmem
    rw [← hG_eq]; exact (ENNReal.ofReal_le_ofReal hv).trans_lt (hvol G hG_card)

/-- **General Volume Helly Theorem (Bárány–Katchalski–Pach 1984)**: for every dimension `d ≥ 2`,
there exists a positive threshold `v > 0` such that whenever `F` is a finite set of at least `2 * d`
convex subsets of `EuclideanSpace ℝ (Fin d)` whose every `2 * d`-element subfamily has intersection
volume strictly exceeding `v`, the intersection of all sets in `F` has volume strictly exceeding
`1`. -/
theorem volume_helly (d : ℕ) (hd : 2 ≤ d) :
    ∃ v : ℝ, 0 < v ∧ ∀ F : Finset (Set (EuclideanSpace ℝ (Fin d))),
      2 * d ≤ #F → (∀ X ∈ F, Convex ℝ X) →
      (∀ G ⊆ F, #G = 2 * d → ENNReal.ofReal v < volume (⋂ X ∈ G, X)) →
      ENNReal.ofReal 1 < volume (⋂ X ∈ F, X) := by
  let C : ℝ := ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)) ^ d
  have hC_ge : 1 ≤ C := one_le_pow₀ (by have hd' : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; nlinarith)
  refine ⟨C, by positivity, fun F hF_card hF_conv hF_vol ↦
    volume_helly_of_john_bound hd hC_ge le_rfl (fun H hnorm K hK_eq hK_comp hK ↦ ?_)
      F hF_card hF_conv hF_vol⟩
  obtain ⟨H₀, hH₀_sub, hH₀_card, -, hH₀_vol⟩ :=
    exists_subset_card_le_two_mul_volume_le_of_isAffineJohnPosition (by omega) H hnorm hK_eq
      hK_comp hK
  exact ⟨H₀, hH₀_sub, hH₀_card, hH₀_vol⟩

/-- **General Volume Helly Theorem (`Fintype`-indexed family form)**: for every `d ≥ 2`, there
exists `v > 0` such that any `Fintype`-indexed family of at least `2 * d` convex sets in
`EuclideanSpace ℝ (Fin d)` whose every `2 * d`-element subfamily has intersection volume `> v` has
total intersection volume `> 1`. -/
theorem volume_helly_fintype (d : ℕ) (hd : 2 ≤ d) :
    ∃ v : ℝ, 0 < v ∧ ∀ {ι : Type*} [Fintype ι] (F : ι → Set (EuclideanSpace ℝ (Fin d))),
      2 * d ≤ Fintype.card ι → (∀ i, Convex ℝ (F i)) →
      (∀ G : Finset ι, #G = 2 * d → ENNReal.ofReal v < volume (⋂ i ∈ G, F i)) →
      ENNReal.ofReal 1 < volume (⋂ i, F i) := by
  let C : ℝ := ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 + d)) ^ d
  have hC_ge : 1 ≤ C := one_le_pow₀ (by have hd' : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; nlinarith)
  refine ⟨C, by positivity, fun {ι} _ F hcard hconv hvol ↦
    volume_helly_fintype_of_finset hC_ge (fun F' hF' hF'c hF'v ↦
      volume_helly_of_john_bound hd hC_ge le_rfl (fun H hnorm K hK_eq hK_comp hK ↦ ?_)
        F' hF' hF'c hF'v) F hcard hconv hvol⟩
  obtain ⟨H₀, hH₀_sub, hH₀_card, -, hH₀_vol⟩ :=
    exists_subset_card_le_two_mul_volume_le_of_isAffineJohnPosition (by omega) H hnorm hK_eq
      hK_comp hK
  exact ⟨H₀, hH₀_sub, hH₀_card, hH₀_vol⟩

end GeneralVolumeHelly

/-! ### Sharp planar (`d = 2`) Volume Helly and Brazitikos bound -/

section PlanarVolumeHelly

/-- **Planar John contact half-inner-product bound**: for any compact convex body `K` in affine
John position in `EuclideanSpace ℝ (Fin 2)`, every unit vector `e` has inner product at least
`1 / 2` with some contact vector `u ∈ johnContactSet K`. -/
theorem exists_mem_half_le_inner_of_isAffineJohnPosition_fin_two
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK : IsAffineJohnPosition K) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ johnContactSet K ∧
      ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ u ∈ C, 1 / 2 ≤ ⟪e, u⟫_ℝ := by
  obtain ⟨C, hC_sub, -, hC_cov⟩ :=
    exists_mem_inv_finrank_le_inner_of_isAffineJohnPosition hK_conv hK_comp hK
  rw [finrank_euclideanSpace_fin] at hC_cov
  exact ⟨C, hC_sub, fun e he ↦ by simpa using hC_cov e he⟩

private noncomputable def circleUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private lemma norm_circleUnitVec (θ : ℝ) : ‖circleUnitVec θ‖ = 1 := by
  have hsq : ‖circleUnitVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
    linarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (circleUnitVec θ)]

private lemma inner_circleUnitVec (θ η : ℝ) :
    ⟪circleUnitVec θ, circleUnitVec η⟫_ℝ = Real.cos (θ - η) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [RCLike.inner_apply, conj_trivial]
  change Real.cos η * Real.cos θ + Real.sin η * Real.sin θ = _
  ring

private noncomputable def circleAngle (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := (⟨u 0, u 1⟩ : ℂ).arg
  if 0 ≤ a then a else a + 2 * Real.pi

private lemma circleAngle_mem_Ico {u : EuclideanSpace ℝ (Fin 2)} :
    circleAngle u ∈ Ico 0 (2 * Real.pi) := by
  dsimp [circleAngle]; split_ifs with ha
  · exact ⟨ha, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · have hgt : -Real.pi < (⟨u 0, u 1⟩ : ℂ).arg := Complex.neg_pi_lt_arg _
    exact ⟨by linarith, by linarith⟩

private lemma circleUnitVec_circleAngle {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    circleUnitVec (circleAngle u) = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hu2
      simp only [RCLike.inner_apply, conj_trivial] at hu2; dsimp [z]; linarith
    nlinarith [norm_nonneg z]
  have hcos : Real.cos (circleAngle u) = u 0 := by
    dsimp [circleAngle]; split_ifs
    · simpa [z, hz_norm] using Complex.norm_mul_cos_arg z
    · rw [Real.cos_add_two_pi]; simpa [z, hz_norm] using Complex.norm_mul_cos_arg z
  have hsin : Real.sin (circleAngle u) = u 1 := by
    dsimp [circleAngle]; split_ifs
    · simpa [z, hz_norm] using Complex.norm_mul_sin_arg z
    · rw [Real.sin_add_two_pi]; simpa [z, hz_norm] using Complex.norm_mul_sin_arg z
  ext i; fin_cases i <;> [exact hcos; exact hsin]

private lemma cos_lt_cos_of_mem_Ioo {α t : ℝ} (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (ht₁ : α < t) (ht₂ : t < 2 * Real.pi - α) : Real.cos t < Real.cos α := by
  rcases le_or_gt t Real.pi with htπ | htπ
  · exact Real.strictAntiOn_cos ⟨hα₀, hαπ⟩ ⟨hα₀.trans ht₁.le, htπ⟩ ht₁
  · have h2pi : Real.cos t = Real.cos (2 * Real.pi - t) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    rw [h2pi]; exact Real.strictAntiOn_cos ⟨hα₀, hαπ⟩ ⟨by linarith, by linarith⟩ (by linarith)

private noncomputable def cycNextIdx {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.1 < n then ⟨i.1 + 1, by omega⟩ else 0

private lemma bijective_cycNextIdx (n : ℕ) : Function.Bijective (cycNextIdx (n := n)) := by
  refine Finite.injective_iff_bijective.mp fun i j hij ↦ ?_
  have hval := congrArg Fin.val hij; dsimp [cycNextIdx] at hval
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp [hi, hj] at hval
  · exact Fin.ext (by omega)
  · exact Fin.ext (by have := i.2; have := j.2; omega)

private noncomputable def cycNextVal {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.1 < n then a ⟨i.1 + 1, by omega⟩ else a 0 + 2 * Real.pi

private noncomputable def cycGap {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  cycNextVal a i - a i

private lemma sum_cycGap {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), cycGap a i = 2 * Real.pi := by
  have hnext : ∑ i : Fin (n + 1), cycNextVal a i =
      (∑ i : Fin (n + 1), a (cycNextIdx i)) + 2 * Real.pi := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, cycNextVal a i.castSucc = ∑ i : Fin n, a (cycNextIdx i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [cycNextVal, cycNextIdx, i.2]
    have h2 : cycNextVal a (Fin.last n) = a (cycNextIdx (Fin.last n)) + 2 * Real.pi := by
      simp [cycNextVal, cycNextIdx]
    rw [h1, h2]; ring
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective cycNextIdx (bijective_cycNextIdx n)
  have hshift : ∑ i : Fin (n + 1), a (cycNextIdx i) = ∑ i : Fin (n + 1), a i := e.sum_comp a
  simp only [cycGap, Finset.sum_sub_distrib, hnext, hshift]; ring

private lemma cycGap_le_of_cover {n : ℕ} {a : Fin (n + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_range : ∀ i, a i ∈ Ico 0 (2 * Real.pi)) {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (hcov : ∀ θ : ℝ, ∃ i : Fin (n + 1), Real.cos α ≤ Real.cos (θ - a i)) (i : Fin (n + 1)) :
    cycGap a i ≤ 2 * α := by
  by_contra! hgt
  let θ : ℝ := a i + cycGap a i / 2
  obtain ⟨k, hk⟩ := hcov θ
  have hlt : Real.cos (θ - a k) < Real.cos α := by
    by_cases hi : i.1 < n
    · let i1 : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      have hgap_eq : cycGap a i = a i1 - a i := by simp [cycGap, cycNextVal, hi, i1]
      rcases le_or_gt k i with hki | hki
      · have hak_le := ha_mono.monotone hki
        have : a i1 < 2 * Real.pi := (ha_range i1).2; have : 0 ≤ a k := (ha_range k).1
        exact cos_lt_cos_of_mem_Ioo hα₀ hαπ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
      · have ha_le : a i1 ≤ a k := ha_mono.monotone (by change i.1 + 1 ≤ k.1; exact hki)
        have : a k < 2 * Real.pi := (ha_range k).2; have : 0 ≤ a i := (ha_range i).1
        rw [← Real.cos_neg, neg_sub]
        exact cos_lt_cos_of_mem_Ioo hα₀ hαπ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    · have hi_eq : i.1 = n := by have := i.2; omega
      have hgap_eq : cycGap a i = a 0 + 2 * Real.pi - a i := by simp [cycGap, cycNextVal, hi_eq]
      have ha_k_le : a k ≤ a i := ha_mono.monotone (by change k.1 ≤ i.1; have := k.2; omega)
      have ha_0_le : a 0 ≤ a k := ha_mono.monotone (Fin.zero_le k)
      have hcos_eq : Real.cos (θ - a k) = Real.cos (a k + 2 * Real.pi - θ) := by
        rw [← Real.cos_neg, neg_sub]
        simp only [show a k + 2 * Real.pi - θ = a k - θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
      rw [hcos_eq]
      exact cos_lt_cos_of_mem_Ioo hα₀ hαπ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  linarith

private lemma cover_of_cycGap_le {n : ℕ} {a : Fin (n + 1) → ℝ} (ha_mono : StrictMono a)
    (ha_range : ∀ i, a i ∈ Ico 0 (2 * Real.pi)) {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (hgap : ∀ i : Fin (n + 1), cycGap a i ≤ 2 * α) (θ : ℝ) (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    ∃ i : Fin (n + 1), Real.cos α ≤ Real.cos (θ - a i) := by
  have hgap_last : cycGap a (Fin.last n) = a 0 + 2 * Real.pi - a (Fin.last n) := by
    simp [cycGap, cycNextVal]
  have cos_le_of_dist (x y : ℝ) (hxy0 : 0 ≤ x) (hxy : x ≤ α) (hcos : Real.cos y = Real.cos x) :
      Real.cos α ≤ Real.cos y := by
    rw [hcos]; exact Real.strictAntiOn_cos.antitoneOn ⟨hxy0, hxy.trans hαπ⟩ ⟨hα₀, hαπ⟩ hxy
  rcases le_or_gt θ (a 0) with hle0 | hgt0
  · rcases le_total (a 0 - θ) α with h1 | h1
    · exact ⟨0, cos_le_of_dist (a 0 - θ) _ (by linarith) h1 (by rw [← Real.cos_neg, neg_sub])⟩
    · refine ⟨Fin.last n, cos_le_of_dist (θ + 2 * Real.pi - a (Fin.last n)) _
        (by linarith [(ha_range (Fin.last n)).2, hθ.1]) ?_ ?_⟩
      · have := hgap (Fin.last n); rw [hgap_last] at this; linarith
      · rw [show θ - a (Fin.last n) = (θ + 2 * Real.pi - a (Fin.last n)) - 2 * Real.pi by ring,
          Real.cos_sub_two_pi]
  · rcases le_or_gt (a (Fin.last n)) θ with hle_last | hlt_last
    · rcases le_total (θ - a (Fin.last n)) α with h1 | h1
      · exact ⟨Fin.last n, cos_le_of_dist (θ - a (Fin.last n)) _ (by linarith) h1 rfl⟩
      · refine ⟨0, cos_le_of_dist (a 0 + 2 * Real.pi - θ) _
          (by linarith [(ha_range 0).1, hθ.2]) ?_ ?_⟩
        · have := hgap (Fin.last n); rw [hgap_last] at this; linarith
        · rw [← Real.cos_neg, neg_sub,
            show a 0 - θ = (a 0 + 2 * Real.pi - θ) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
    · let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ a i ≤ θ
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hgt0.le⟩⟩
      let i₀ : Fin (n + 1) := S.max' hSne
      have hi₀_le : a i₀ ≤ θ := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hi₀_lt : i₀.1 < n := by
        by_contra! hge
        have hle_last' : a (Fin.last n) ≤ a i₀ := ha_mono.monotone (by change n ≤ i₀.1; exact hge)
        linarith
      let i₁ : Fin (n + 1) := ⟨i₀.1 + 1, by omega⟩
      have hi₁_gt : θ < a i₁ := by
        by_contra! hle
        have h1 : i₁ ≤ i₀ := S.le_max' i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        change i₀.1 + 1 ≤ i₀.1 at h1; omega
      have hgap_i₀ : cycGap a i₀ = a i₁ - a i₀ := by simp [cycGap, cycNextVal, hi₀_lt, i₁]
      rcases le_total (θ - a i₀) α with h1 | h1
      · exact ⟨i₀, cos_le_of_dist (θ - a i₀) _ (by linarith) h1 rfl⟩
      · refine ⟨i₁, cos_le_of_dist (a i₁ - θ) _ (by linarith) ?_ (by rw [← Real.cos_neg, neg_sub])⟩
        have := hgap i₀; rw [hgap_i₀] at this; linarith

private lemma prune_angles_step {r : ℕ} (hr : 3 ≤ r) (a : Fin (r + 2) → ℝ)
    {B : ℝ} (hB : 4 * Real.pi / 5 ≤ B) (hgap : ∀ i : Fin (r + 2), cycGap a i ≤ B) :
    ∃ j₀ : Fin (r + 2), ∀ k : Fin (r + 1), cycGap (a ∘ j₀.succAbove) k ≤ B := by
  classical
  let e : Fin (r + 2) ≃ Fin (r + 2) := Equiv.ofBijective cycNextIdx (bijective_cycNextIdx (r + 1))
  have hsum : ∑ i : Fin (r + 2), (cycGap a i + cycGap a (e i)) = 4 * Real.pi := by
    rw [Finset.sum_add_distrib, e.sum_comp (cycGap a), sum_cycGap a]; ring
  have hex : ∃ i₀ : Fin (r + 2), cycGap a i₀ + cycGap a (e i₀) ≤ 4 * Real.pi / 5 := by
    by_contra! hgt
    have h1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hgt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hsum] at h1; have hr5 : (5 : ℝ) ≤ (r + 2 : ℕ) := by exact_mod_cast (by omega : 5 ≤ r + 2)
    nlinarith [Real.pi_pos]
  obtain ⟨i₀, hi₀⟩ := hex; let j₀ : Fin (r + 2) := e i₀; refine ⟨j₀, fun k ↦ ?_⟩
  by_cases hk : k.1 < r
  · let k1 : Fin (r + 1) := ⟨k.1 + 1, by omega⟩
    rw [show cycGap (a ∘ j₀.succAbove) k = a (j₀.succAbove k1) - a (j₀.succAbove k) by
      simp [cycGap, cycNextVal, hk, k1]]
    rcases lt_trichotomy (k.1 + 1) j₀.1 with hlt | heq | hgt
    · rw [Fin.succAbove_of_castSucc_lt j₀ k (by change k.1 < j₀.1; omega),
        Fin.succAbove_of_castSucc_lt j₀ k1 (by change k.1 + 1 < j₀.1; exact hlt)]
      have hgk : cycGap a k.castSucc = a k1.castSucc - a k.castSucc := by
        simp [cycGap, cycNextVal, show k.1 < r + 1 by omega, k1]
      rw [← hgk]; exact hgap k.castSucc
    · rw [Fin.succAbove_of_castSucc_lt j₀ k (by change k.1 < j₀.1; omega),
        Fin.succAbove_of_le_castSucc j₀ k1 (by change j₀.1 ≤ k.1 + 1; omega)]
      have hi₀_lt : i₀.1 < r + 1 := by
        by_contra! hi_ge
        have hj0 : j₀ = 0 := by dsimp [j₀, e, cycNextIdx]; simp [show ¬ i₀.1 < r + 1 by omega]
        rw [hj0] at heq; simp at heq
      have hje : j₀.1 = i₀.1 + 1 := by dsimp [j₀, e, cycNextIdx]; simp [hi₀_lt]
      have hi₀_eq : i₀ = k.castSucc := Fin.ext (by change i₀.1 = k.1; omega)
      have hgap1 : cycGap a i₀ = a j₀ - a k.castSucc := by
        have heq1 : (⟨i₀.1 + 1, by omega⟩ : Fin (r + 2)) = j₀ := Fin.ext hje.symm
        rw [← hi₀_eq]; simp [cycGap, cycNextVal, hi₀_lt, heq1]
      have hgap2 : cycGap a (e i₀) = a k1.succ - a j₀ := by
        change cycGap a j₀ = _
        have heq3 : (⟨j₀.1 + 1, by omega⟩ : Fin (r + 2)) = k1.succ := Fin.ext (by simp [k1]; omega)
        simp [cycGap, cycNextVal, show j₀.1 < r + 1 by omega, heq3]
      linarith
    · rw [Fin.succAbove_of_le_castSucc j₀ k (by change j₀.1 ≤ k.1; omega),
        Fin.succAbove_of_le_castSucc j₀ k1 (by change j₀.1 ≤ k.1 + 1; omega)]
      have hgk : cycGap a k.succ = a k1.succ - a k.succ := by
        simp [cycGap, cycNextVal, show k.1 + 1 < r + 1 by omega, k1]
      rw [← hgk]; exact hgap k.succ
  · have hk_eq : k = Fin.last r := by
      rw [Fin.ext_iff]; simp only [Fin.val_last]; have := k.2; omega
    rw [show cycGap (a ∘ j₀.succAbove) k =
        a (j₀.succAbove 0) + 2 * Real.pi - a (j₀.succAbove (Fin.last r)) by
      simp [cycGap, cycNextVal, hk_eq]]
    rcases eq_or_ne j₀ 0 with hj0 | hj0
    · have hi₀_eq : i₀ = Fin.last (r + 1) := by
        by_contra hi_ne
        have hi_lt : i₀.1 < r + 1 := by
          have := i₀.2; have hne : i₀.1 ≠ r + 1 := fun h ↦ hi_ne (Fin.ext h); omega
        have hpos : 0 < j₀.1 := by dsimp [j₀, e, cycNextIdx]; simp [hi_lt]
        rw [hj0] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
      have hgap1 : cycGap a i₀ = a 0 + 2 * Real.pi - a (Fin.last (r + 1)) := by
        rw [hi₀_eq]; simp [cycGap, cycNextVal]
      have hgap2 : cycGap a (e i₀) = a 1 - a 0 := by
        change cycGap a j₀ = _; rw [hj0]; simp [cycGap, cycNextVal]
      rw [show j₀.succAbove 0 = 1 by rw [hj0]; exact congrFun Fin.succAbove_zero 0,
        show j₀.succAbove (Fin.last r) = Fin.last (r + 1) by
          rw [hj0]; exact congrFun Fin.succAbove_zero (Fin.last r)]; linarith
    · rcases eq_or_ne j₀ (Fin.last (r + 1)) with hj_last | hj_last
      · have hi₀_lt : i₀.1 < r + 1 := by
          by_contra hi_ge; exact hj0 (by dsimp [j₀, e, cycNextIdx]; simp [hi_ge])
        have hje : j₀.1 = i₀.1 + 1 := by dsimp [j₀, e, cycNextIdx]; simp [hi₀_lt]
        have hlast_val : j₀.1 = r + 1 := by rw [hj_last]; rfl
        have hi₀_eq : i₀ = ⟨r, by omega⟩ := Fin.ext (by change i₀.1 = r; omega)
        have hgap1 : cycGap a i₀ = a (Fin.last (r + 1)) - a ⟨r, by omega⟩ := by
          rw [hi₀_eq]; simp [cycGap, cycNextVal, show r < r + 1 by omega]; rfl
        have hgap2 : cycGap a (e i₀) = a 0 + 2 * Real.pi - a (Fin.last (r + 1)) := by
          change cycGap a j₀ = _; rw [hj_last]; simp [cycGap, cycNextVal]
        rw [show j₀.succAbove 0 = 0 by
            rw [hj_last]; exact Fin.succAbove_of_castSucc_lt _ 0 (by simp [Fin.lt_def]),
          show j₀.succAbove (Fin.last r) = ⟨r, by omega⟩ by
            rw [hj_last]
            exact Fin.succAbove_of_castSucc_lt _ (Fin.last r) (Fin.castSucc_lt_last _)]
        linarith
      · have hj₀_pos : 0 < j₀.1 := Fin.pos_of_ne_zero hj0
        have hj₀_lt : j₀.1 < r + 1 := by
          have := j₀.2; have hne : j₀.1 ≠ r + 1 := fun h ↦ hj_last (Fin.ext h); omega
        have hgl : cycGap a (Fin.last (r + 1)) = a 0 + 2 * Real.pi - a (Fin.last (r + 1)) := by
          simp [cycGap, cycNextVal]
        rw [Fin.succAbove_of_castSucc_lt j₀ 0 (by change 0 < j₀.1; exact hj₀_pos),
          Fin.succAbove_of_le_castSucc j₀ (Fin.last r) (by change j₀.1 ≤ r; omega),
          Fin.castSucc_zero, Fin.succ_last, ← hgl]; exact hgap (Fin.last (r + 1))

private lemma prune_angles_le_four {n : ℕ} (a : Fin (n + 1) → ℝ) (ha_mono : StrictMono a)
    {B : ℝ} (hB : 4 * Real.pi / 5 ≤ B) (hgap : ∀ i : Fin (n + 1), cycGap a i ≤ B) :
    ∃ (k : ℕ) (_ : k ≤ 3) (f : Fin (k + 1) → Fin (n + 1)),
      Function.Injective f ∧ StrictMono (a ∘ f) ∧ ∀ i : Fin (k + 1), cycGap (a ∘ f) i ≤ B := by
  induction n with
  | zero => exact ⟨0, by omega, id, Function.injective_id, ha_mono, hgap⟩
  | succ m ih =>
    rcases le_or_gt (m + 1) 3 with hm | hm
    · exact ⟨m + 1, hm, id, Function.injective_id, ha_mono, hgap⟩
    · obtain ⟨j₀, hgap'⟩ := prune_angles_step (by omega : 3 ≤ m) a hB hgap
      obtain ⟨k, hk, f, hf_inj, hf_mono, hf_gap⟩ :=
        ih (a ∘ j₀.succAbove) (ha_mono.comp (Fin.strictMono_succAbove j₀)) hgap'
      exact ⟨k, hk, j₀.succAbove ∘ f, (Fin.strictMono_succAbove j₀).injective.comp hf_inj,
        hf_mono, hf_gap⟩

/-- **Planar circular pruning lemma**: any finite subset `C ⊆ sphere (0 : ℝ²) 1` covering the unit
circle within angle `π / 3` (inner product `≥ 1 / 2`) admits a subset `C₀ ⊆ C` with `#C₀ ≤ 4`
covering the unit circle within angle `2 * π / 5` (inner product `≥ cos (2 * π / 5)`). -/
theorem exists_subset_card_le_four_cos_two_pi_div_five_le_inner
    (C : Finset (EuclideanSpace ℝ (Fin 2))) (hC_norm : ∀ u ∈ C, ‖u‖ = 1)
    (hC_cov : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ u ∈ C, 1 / 2 ≤ ⟪e, u⟫_ℝ) :
    ∃ C₀ ⊆ C, #C₀ ≤ 4 ∧ ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
      ∃ u ∈ C₀, Real.cos (2 * Real.pi / 5) ≤ ⟪e, u⟫_ℝ := by
  classical
  obtain ⟨u₀, hu₀C, -⟩ := hC_cov (circleUnitVec 0) (norm_circleUnitVec 0)
  let S : Finset ℝ := C.image circleAngle
  have hm_pos : 0 < #S := Finset.card_pos.mpr ⟨circleAngle u₀, Finset.mem_image_of_mem _ hu₀C⟩
  rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨n, hn⟩
  let iso : Fin (n + 1) ≃o S := S.orderIsoOfFin hn
  let a : Fin (n + 1) → ℝ := fun i ↦ (iso i : ℝ)
  have ha_mono : StrictMono a := fun _ _ hij ↦ iso.strictMono hij
  have ha_range (i : Fin (n + 1)) : a i ∈ Ico 0 (2 * Real.pi) := by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (iso i).2; simpa [a, ← hu] using circleAngle_mem_Ico
  have hcov_a (θ : ℝ) : ∃ i : Fin (n + 1), Real.cos (Real.pi / 3) ≤ Real.cos (θ - a i) := by
    obtain ⟨u, huC, hu_ge⟩ := hC_cov (circleUnitVec θ) (norm_circleUnitVec θ)
    let i : Fin (n + 1) := iso.symm ⟨circleAngle u, Finset.mem_image_of_mem _ huC⟩
    have hai : a i = circleAngle u := congrArg Subtype.val (iso.apply_symm_apply _)
    refine ⟨i, ?_⟩
    rw [hai, ← inner_circleUnitVec θ (circleAngle u), circleUnitVec_circleAngle (hC_norm u huC)]
    simpa [Real.cos_pi_div_three] using hu_ge
  have hgap_init (i : Fin (n + 1)) : cycGap a i ≤ 4 * Real.pi / 5 := by
    have h1 :=
      cycGap_le_of_cover ha_mono ha_range (by positivity) (by linarith [Real.pi_pos]) hcov_a i
    linarith [Real.pi_pos]
  obtain ⟨k, hk, f, -, hf_mono, hf_gap⟩ := prune_angles_le_four a ha_mono le_rfl hgap_init
  let u_of (i : Fin (k + 1)) : EuclideanSpace ℝ (Fin 2) := circleUnitVec (a (f i))
  let C₀ : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image u_of
  refine ⟨C₀, fun u hu ↦ ?_, Finset.card_image_le.trans (by simp; omega), fun e he ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, hwC, hw_eq⟩ := Finset.mem_image.mp (iso (f i)).2
    have h1 : u_of i = w := by
      dsimp [u_of, a]; rw [← hw_eq, circleUnitVec_circleAngle (hC_norm w hwC)]
    rwa [h1]
  · obtain ⟨i, hi⟩ := cover_of_cycGap_le (α := 2 * Real.pi / 5) hf_mono (fun i ↦ ha_range (f i))
      (by positivity) (by linarith [Real.pi_pos]) (fun i ↦ (hf_gap i).trans (by linarith))
      (circleAngle e) circleAngle_mem_Ico
    refine ⟨u_of i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rwa [← circleUnitVec_circleAngle he, inner_circleUnitVec]

private lemma one_fourth_lt_cos_two_pi_div_five : (1 / 4 : ℝ) < Real.cos (2 * Real.pi / 5) := by
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linarith
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **Planar John-position four-halfspace volume bound**: if `K = ⋂ p ∈ H, closedHalfspace p.1 p.2`
is compact in affine John position in `EuclideanSpace ℝ (Fin 2)` with unit normals `‖p.1‖ = 1`,
then there exist at most `4` halfspaces `H₀ ⊆ H` whose intersection lies in `closedBall 0 4`, has
area at most `16 * π`, and has area at most `16 * volume K`. -/
theorem exists_subset_card_le_four_volume_le_planar
    (H : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) (hnorm : ∀ p ∈ H, ‖p.1‖ = 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_eq : K = ⋂ p ∈ H, closedHalfspace p.1 p.2)
    (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    ∃ H₀ ⊆ H, #H₀ ≤ 4 ∧
      (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
      volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal (16 * Real.pi) ∧
      volume (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal 16 * volume K := by
  classical
  have hK_conv : Convex ℝ K :=
    hK_eq ▸ convex_iInter fun p ↦ convex_iInter fun _ ↦ convex_closedHalfspace p.1 p.2
  obtain ⟨C, hC_sub, hC_cov⟩ :=
    exists_mem_half_le_inner_of_isAffineJohnPosition_fin_two hK_conv hK_comp hK
  obtain ⟨C₀, hC₀_sub, hC₀_card, hC₀_cov⟩ :=
    exists_subset_card_le_four_cos_two_pi_div_five_le_inner
      C (fun u hu ↦ (mem_johnContactSet_iff.mp (hC_sub hu)).1) hC_cov
  choose p_of hp_mem hp_fst hp_snd using fun q : C₀ ↦
    exists_mem_eq_of_mem_johnContactSet_iInter_closedHalfspace hK_eq hK.closedBall_subset hnorm
      (hC_sub (hC₀_sub q.2))
  let H₀ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := C₀.attach.image p_of
  have hH₀_ball : (⋂ p ∈ H₀, closedHalfspace p.1 p.2) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne x 0 with rfl | hx0
    · norm_num
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨u, huC₀, hu_ge⟩ := hC₀_cov (‖x‖⁻¹ • x) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])
      have hux_le : ⟪u, x⟫_ℝ ≤ 1 := by
        have h := mem_closedHalfspace_iff.mp (mem_iInter₂.mp hx (p_of ⟨u, huC₀⟩)
          (Finset.mem_image_of_mem _ (Finset.mem_attach C₀ ⟨u, huC₀⟩)))
        rwa [hp_fst ⟨u, huC₀⟩, hp_snd ⟨u, huC₀⟩] at h
      have h1 : (1 / 4 : ℝ) < ‖x‖⁻¹ * ⟪x, u⟫_ℝ := by
        simpa [inner_smul_left] using one_fourth_lt_cos_two_pi_div_five.trans_le hu_ge
      have h2 : ‖x‖⁻¹ * ⟪x, u⟫_ℝ ≤ ‖x‖⁻¹ := by
        rw [real_inner_comm]; exact mul_le_of_le_one_right (inv_nonneg.mpr hx_pos.le) hux_le
      have h4 : ‖x‖ * (1 / 4) < 1 := by
        simpa [mul_inv_cancel₀ hx_pos.ne'] using
          mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hx_pos
      linarith
  have hball4_vol : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) =
      ENNReal.ofReal (16 * Real.pi) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hball4_K :
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) ≤ ENNReal.ofReal 16 * volume K := by
    rw [Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) ≤ 4), finrank_euclideanSpace_fin, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (measure_mono hK.closedBall_subset) bot_le
  refine ⟨H₀, fun p hp ↦ by obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp; exact hp_mem q,
    (Finset.card_image_le.trans (by simp)).trans hC₀_card, hH₀_ball,
    (measure_mono hH₀_ball).trans hball4_vol.le, (measure_mono hH₀_ball).trans hball4_K⟩

/-- **Sharp Planar Volume Helly Theorem (`v(2) = 16`)**: if `F` is a finite set of at least `4`
convex subsets of `EuclideanSpace ℝ (Fin 2)` whose every `4`-element subfamily has intersection area
strictly exceeding `16`, then the intersection of all sets in `F` has area strictly exceeding
`1`. -/
theorem planar_volume_helly (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hF_card : 4 ≤ #F) (hF_conv : ∀ X ∈ F, Convex ℝ X)
    (hF_vol : ∀ G ⊆ F, #G = 4 → ENNReal.ofReal 16 < volume (⋂ X ∈ G, X)) :
    ENNReal.ofReal 1 < volume (⋂ X ∈ F, X) := by
  refine volume_helly_of_john_bound (d := 2) le_rfl (by norm_num : (1 : ℝ) ≤ 16) le_rfl
    (fun H hnorm K hK_eq hK_comp hK ↦ ?_) F hF_card hF_conv hF_vol
  obtain ⟨H₀, hH₀_sub, hH₀_card, -, -, hH₀_vol⟩ :=
    exists_subset_card_le_four_volume_le_planar H hnorm hK_eq hK_comp hK
  exact ⟨H₀, hH₀_sub, hH₀_card, hH₀_vol⟩

/-- **Brazitikos Planar Volume Helly Theorem (`v(2) = 64π`)**: if `F` is a finite set of at least
`4` convex subsets of `EuclideanSpace ℝ (Fin 2)` whose every `4`-element subfamily has intersection
area strictly exceeding `64 * π`, then the intersection of all sets in `F` has area strictly
exceeding `1`. -/
theorem planar_volume_helly_brazitikos (F : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hF_card : 4 ≤ #F) (hF_conv : ∀ X ∈ F, Convex ℝ X)
    (hF_vol : ∀ G ⊆ F, #G = 4 → ENNReal.ofReal (64 * Real.pi) < volume (⋂ X ∈ G, X)) :
    ENNReal.ofReal 1 < volume (⋂ X ∈ F, X) := by
  refine planar_volume_helly F hF_card hF_conv fun G hGF hG_card ↦ ?_
  have h16_le : (16 : ℝ) ≤ 64 * Real.pi := by linarith [Real.two_le_pi]
  exact (ENNReal.ofReal_le_ofReal h16_le).trans_lt (hF_vol G hGF hG_card)

/-- **Brazitikos Planar Volume Helly Theorem (`Fintype`-indexed family form)**: if `F` is a
`Fintype`-indexed family of at least `4` convex sets in `EuclideanSpace ℝ (Fin 2)` whose every
`4`-element subfamily has intersection area strictly exceeding `64 * π`, then `⋂ i, F i` has area
strictly exceeding `1`. -/
theorem planar_volume_helly_brazitikos_fintype {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 2))) (hcard : 4 ≤ Fintype.card ι)
    (hconv : ∀ i, Convex ℝ (F i))
    (hvol : ∀ G : Finset ι, #G = 4 → ENNReal.ofReal (64 * Real.pi) < volume (⋂ i ∈ G, F i)) :
    ENNReal.ofReal 1 < volume (⋂ i, F i) :=
  volume_helly_fintype_of_finset (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 64 * Real.pi)
    planar_volume_helly_brazitikos F hcard hconv hvol

private lemma volume_pi_box_fin_two (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.univ.pi ![s₀, s₁]) =
      volume s₀ * volume s₁ := by
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp [hs₀, hs₁]).nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  rfl

/-- **Sharpness witness (`2 * d = 4` cannot be lowered to `3` in `ℝ²`)**: for every threshold
`v : ℝ`, there exist `4` convex subsets (closed halfplanes) of `EuclideanSpace ℝ (Fin 2)` whose
every `3`-element subfamily has intersection area strictly exceeding `v` (in fact infinite), while
the intersection of all `4` sets has area `1 / 4 ≤ 1`, so Volume Helly fails for Helly number `3`.
(By Helly's theorem on interiors, total intersection area `0` is impossible when all `3`-tuples
have positive area, so `1 / 4` cleanly witnesses failure of `volume > 1`.) -/
theorem exists_not_planar_volume_helly_three (v : ℝ) :
    ∃ F : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      #F = 4 ∧ (∀ X ∈ F, Convex ℝ X) ∧
      (∀ G ⊆ F, #G = 3 → ENNReal.ofReal v < volume (⋂ X ∈ G, X)) ∧
      ¬ ENNReal.ofReal 1 < volume (⋂ X ∈ F, X) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : E := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let X₀ : Set E := closedHalfspace (-e₀) 0
  let X₁ : Set E := closedHalfspace e₀ (1 / 2)
  let X₂ : Set E := closedHalfspace (-e₁) 0
  let X₃ : Set E := closedHalfspace e₁ (1 / 2)
  have hX₀ (x : E) : x ∈ X₀ ↔ 0 ≤ x 0 := by
    rw [mem_closedHalfspace_iff, inner_neg_left, EuclideanSpace.basisFun_inner]; simp
  have hX₁ (x : E) : x ∈ X₁ ↔ x 0 ≤ 1 / 2 := by
    rw [mem_closedHalfspace_iff, EuclideanSpace.basisFun_inner]
  have hX₂ (x : E) : x ∈ X₂ ↔ 0 ≤ x 1 := by
    rw [mem_closedHalfspace_iff, inner_neg_left, EuclideanSpace.basisFun_inner]; simp
  have hX₃ (x : E) : x ∈ X₃ ↔ x 1 ≤ 1 / 2 := by
    rw [mem_closedHalfspace_iff, EuclideanSpace.basisFun_inner]
  let pNeg0 : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  let pPos0 : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let pNeg1 : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  have hne01 : X₀ ≠ X₁ := fun h ↦ (by norm_num : ¬ (0 : ℝ) ≤ -1)
    ((hX₀ pNeg0).mp (h ▸ (hX₁ pNeg0).mpr (by change (-1 : ℝ) ≤ 1 / 2; norm_num)))
  have hne02 : X₀ ≠ X₂ := fun h ↦ (by norm_num : ¬ (0 : ℝ) ≤ -1)
    ((hX₀ pNeg0).mp (h ▸ (hX₂ pNeg0).mpr (by change (0 : ℝ) ≤ 0; norm_num)))
  have hne03 : X₀ ≠ X₃ := fun h ↦ (by norm_num : ¬ (0 : ℝ) ≤ -1)
    ((hX₀ pNeg0).mp (h ▸ (hX₃ pNeg0).mpr (by change (0 : ℝ) ≤ 1 / 2; norm_num)))
  have hne12 : X₁ ≠ X₂ := fun h ↦ (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)
    ((hX₁ pPos0).mp (h ▸ (hX₂ pPos0).mpr (by change (0 : ℝ) ≤ 0; norm_num)))
  have hne13 : X₁ ≠ X₃ := fun h ↦ (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)
    ((hX₁ pPos0).mp (h ▸ (hX₃ pPos0).mpr (by change (0 : ℝ) ≤ 1 / 2; norm_num)))
  have hne23 : X₂ ≠ X₃ := fun h ↦ (by norm_num : ¬ (0 : ℝ) ≤ -1)
    ((hX₂ pNeg1).mp (h ▸ (hX₃ pNeg1).mpr (by change (-1 : ℝ) ≤ 1 / 2; norm_num)))
  let F : Finset (Set E) := {X₀, X₁, X₂, X₃}
  have hF_card : #F = 4 := by
    simp [F, Finset.card_insert_of_notMem, hne01, hne02, hne03, hne12, hne13, hne23]
  refine ⟨F, hF_card, fun X hX ↦ ?_, fun G hGF hG_card ↦ ?_, ?_⟩
  · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl <;> exact convex_closedHalfspace _ _
  · have h_half_ne : volume (Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Real.volume_Icc, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]; norm_num
    have h_miss {Y : Set E} (hYG : Y ∉ G) (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀)
        (hs₁ : MeasurableSet s₁) (htop : volume s₀ * volume s₁ = ⊤)
        (hmem : ∀ x : E, x 0 ∈ s₀ → x 1 ∈ s₁ → ∀ Z ∈ F, Z ≠ Y → x ∈ Z) :
        ENNReal.ofReal v < volume (⋂ X ∈ G, X) := by
      have h_eq : (⊤ : ℝ≥0∞) =
          volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.univ.pi ![s₀, s₁]) := by
        rw [volume_pi_box_fin_two s₀ s₁ hs₀ hs₁, htop]
      refine ENNReal.ofReal_lt_top.trans_le (h_eq ▸ measure_mono fun x hx ↦ mem_iInter₂.mpr
        fun Z hZ ↦ ?_)
      simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_two] at hx
      exact hmem x hx.1 hx.2 Z (hGF hZ) fun h ↦ hYG (h ▸ hZ)
    by_cases h0 : X₀ ∈ G
    · by_cases h1 : X₁ ∈ G
      · by_cases h2 : X₂ ∈ G
        · have h3 : X₃ ∉ G := fun h3 ↦ by
            have hsub : F ⊆ G := fun X hX ↦ by
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with rfl | rfl | rfl | rfl <;> assumption
            have := (Finset.card_le_card hsub).trans_eq hG_card; omega
          refine h_miss h3 (Icc 0 (1 / 2)) (Ici 0) measurableSet_Icc measurableSet_Ici
            (by rw [Real.volume_Ici, ENNReal.mul_top h_half_ne]) fun x hx0 hx1 Z hZF hZY ↦ ?_
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hZF
          rcases hZF with rfl | rfl | rfl | rfl
          · exact (hX₀ x).mpr hx0.1
          · exact (hX₁ x).mpr hx0.2
          · exact (hX₂ x).mpr hx1
          · exact (hZY rfl).elim
        · refine h_miss h2 (Icc 0 (1 / 2)) (Iic (1 / 2)) measurableSet_Icc measurableSet_Iic
            (by rw [Real.volume_Iic, ENNReal.mul_top h_half_ne]) fun x hx0 hx1 Z hZF hZY ↦ ?_
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hZF
          rcases hZF with rfl | rfl | rfl | rfl
          · exact (hX₀ x).mpr hx0.1
          · exact (hX₁ x).mpr hx0.2
          · exact (hZY rfl).elim
          · exact (hX₃ x).mpr hx1
      · refine h_miss h1 (Ici 0) (Icc 0 (1 / 2)) measurableSet_Ici measurableSet_Icc
          (by rw [Real.volume_Ici, ENNReal.top_mul h_half_ne]) fun x hx0 hx1 Z hZF hZY ↦ ?_
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hZF
        rcases hZF with rfl | rfl | rfl | rfl
        · exact (hX₀ x).mpr hx0
        · exact (hZY rfl).elim
        · exact (hX₂ x).mpr hx1.1
        · exact (hX₃ x).mpr hx1.2
    · refine h_miss h0 (Iic (1 / 2)) (Icc 0 (1 / 2)) measurableSet_Iic measurableSet_Icc
        (by rw [Real.volume_Iic, ENNReal.top_mul h_half_ne]) fun x hx0 hx1 Z hZF hZY ↦ ?_
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hZF
      rcases hZF with rfl | rfl | rfl | rfl
      · exact (hZY rfl).elim
      · exact (hX₁ x).mpr hx0
      · exact (hX₂ x).mpr hx1.1
      · exact (hX₃ x).mpr hx1.2
  · have hset : (⋂ X ∈ F, X) = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.univ.pi ![Icc (0 : ℝ) (1 / 2), Icc (0 : ℝ) (1 / 2)] := by
      ext x; simp only [F, mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq, hX₀, hX₁, hX₂, hX₃, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
      exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩,
        fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨h0, h1, h2, h3⟩⟩
    rw [hset, volume_pi_box_fin_two _ _ measurableSet_Icc measurableSet_Icc, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul (by norm_num), not_lt]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end PlanarVolumeHelly

end Convex
