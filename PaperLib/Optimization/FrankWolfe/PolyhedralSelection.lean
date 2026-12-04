module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Active-Face Piecewise-Linear Selection for Polyhedral Quadratic Programs

Finite family of linear selection maps parameterized by active constraint index subsets solving
parametric polyhedral quadratic programs $\min \{ \langle c, w \rangle + \tfrac{1}{2} \langle w,
G w \rangle : M w \le r \}$ on finite-dimensional real inner product spaces, proven under standard
Lean axioms.

## Main declarations

* `Optimization.exists_linearMap_selector_polyhedral_qp`: finite family of linear selection maps
  parameterized by active constraint subsets solving parametric polyhedral quadratic programs
  $\min \{ \langle c, w \rangle + \tfrac{1}{2} \langle w, G w \rangle : M w \le r \}$.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Optimization

private lemma isConvexPolyhedron_linear_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}
    (M : W →ₗ[ℝ] (Fin m → ℝ)) (r : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron {w : W | ∀ i, M w i ≤ r i} := by
  let g : Fin m → (W →ᴬ[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i).comp M).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ W (r i)
  have heq : {w : W | ∀ i, M w i ≤ r i} = {w : W | ∀ i, g i w ≤ 0} := by
    ext w; simp [g]
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma polyQuad_expand {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (G : W →ₗ[ℝ] W) (hG : G.IsSymmetric) (c w v : W) (t : ℝ) :
    (⟪c, w + t • v⟫_ℝ + (1 / 2 : ℝ) * ⟪w + t • v, G (w + t • v)⟫_ℝ) =
      (⟪c, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, G w⟫_ℝ) +
        t * ⟪c + G w, v⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪v, G v⟫_ℝ := by
  have hsym : ⟪w, G v⟫_ℝ = ⟪v, G w⟫_ℝ := (hG w v).symm.trans (real_inner_comm v (G w))
  rw [map_add, map_smul, inner_add_right, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_add_left, hsym, real_inner_comm (G w) v]
  simp only [conj_trivial]
  ring

private lemma inner_orthogonalProjectionOnto_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (U : Submodule ℝ W) (x : W) (u : U) :
    ⟪U.orthogonalProjectionOnto x, u⟫_ℝ = ⟪x, (u : W)⟫_ℝ := by
  have horth : ⟪x - U.starProjection x, (u : W)⟫_ℝ = 0 :=
    (real_inner_comm (u : W) (x - U.starProjection x)).trans
      ((U.sub_starProjection_mem_orthogonal x) (u : W) u.2)
  rw [inner_sub_left, sub_eq_zero] at horth
  change ⟪(U.orthogonalProjectionOnto x : W), (u : W)⟫_ℝ = ⟪x, (u : W)⟫_ℝ
  exact horth.symm

/-- **Active-Face Piecewise-Linear Selection for Polyhedral Quadratic Programs:** given a linear
constraint map `M : W →ₗ[ℝ] (Fin m → ℝ)` and a self-adjoint operator `G : W →ₗ[ℝ] W` on a
finite-dimensional real inner product space `W`, there exists a finite family of linear maps
`S : Fin N → (W × (Fin m → ℝ) →ₗ[ℝ] W)` such that whenever `P(r) = {w : W | ∀ i, M w i ≤ r i}` is
nonempty and `q_c(w) = ⟪c, w⟫_ℝ + (1 / 2) * ⟪w, G w⟫_ℝ` is bounded below on `P(r)`, some
`S k (c, r)` lies in `P(r)` and attains the global minimum of `q_c` on `P(r)`. -/
theorem exists_linearMap_selector_polyhedral_qp
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {m : ℕ} (M : W →ₗ[ℝ] (Fin m → ℝ)) (G : W →ₗ[ℝ] W) (hG : G.IsSymmetric) :
    ∃ (N : ℕ) (S : Fin N → (W × (Fin m → ℝ) →ₗ[ℝ] W)),
      ∀ (c : W) (r : Fin m → ℝ),
        ({w : W | ∀ i, M w i ≤ r i}).Nonempty →
        BddBelow ((fun w ↦ ⟪c, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, G w⟫_ℝ) '' {w : W | ∀ i, M w i ≤ r i}) →
        ∃ k : Fin N,
          S k (c, r) ∈ {w : W | ∀ i, M w i ≤ r i} ∧
          IsMinOn (fun w ↦ ⟪c, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, G w⟫_ℝ)
            {w : W | ∀ i, M w i ≤ r i} (S k (c, r)) := by
  classical
  let eIdx : Fin (Fintype.card (Finset (Fin m))) ≃ Finset (Fin m) :=
    (Fintype.equivFin (Finset (Fin m))).symm
  let L : Finset (Fin m) → Submodule ℝ W := fun I ↦
    ⨅ i ∈ I, LinearMap.ker ((LinearMap.proj i).comp M)
  have hmemL : ∀ (I : Finset (Fin m)) (v : W), v ∈ L I ↔ ∀ i ∈ I, M v i = 0 := fun I v ↦ by
    simp [L]
  let Φ : ∀ I : Finset (Fin m), W →ₗ[ℝ] (L I × (I → ℝ)) := fun I ↦
    LinearMap.prod ((L I).orthogonalProjectionOnto.toLinearMap.comp G)
      { toFun := fun w i ↦ M w i.1
        map_add' := fun w₁ w₂ ↦ by ext i; simp
        map_smul' := fun a w ↦ by ext i; simp }
  let Ψ : ∀ I : Finset (Fin m), W × (Fin m → ℝ) →ₗ[ℝ] (L I × (I → ℝ)) := fun I ↦
    LinearMap.prod
      ((L I).orthogonalProjectionOnto.toLinearMap.comp (-LinearMap.fst ℝ W (Fin m → ℝ)))
      { toFun := fun cr i ↦ cr.2 i.1
        map_add' := fun cr₁ cr₂ ↦ by ext i; simp
        map_smul' := fun a cr ↦ by ext i; simp }
  have hex_sec : ∀ I : Finset (Fin m),
      ∃ S_I : W × (Fin m → ℝ) →ₗ[ℝ] W,
        ∀ (w : W) (cr : W × (Fin m → ℝ)),
          Φ I w = Ψ I cr →
          S_I cr = ((LinearMap.ker (Φ I))ᗮ.orthogonalProjectionOnto w : W) := by
    intro I
    let K_I : Submodule ℝ W := LinearMap.ker (Φ I)
    let Φ_res : K_Iᗮ →ₗ[ℝ] (L I × (I → ℝ)) := (Φ I).comp K_Iᗮ.subtype
    have hker : LinearMap.ker Φ_res = ⊥ := by
      ext ⟨w, hw⟩
      simp only [Φ_res, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_bot, Submodule.mk_eq_zero]
      exact ⟨fun hΦ ↦ inner_self_eq_zero.mp (hw w (LinearMap.mem_ker.mpr hΦ)),
        fun hw0 ↦ by simp [hw0]⟩
    obtain ⟨T_I, hT_I⟩ := LinearMap.exists_leftInverse_of_injective Φ_res hker
    refine ⟨K_Iᗮ.subtype.comp (T_I.comp (Ψ I)), fun w cr hΦΨ ↦ ?_⟩
    let w_perp : K_Iᗮ := K_Iᗮ.orthogonalProjectionOnto w
    have hdiff : w - (w_perp : W) ∈ K_I := by
      have hsum := K_I.starProjection_add_starProjection_orthogonal w
      have hsub : w - (w_perp : W) = K_I.starProjection w := by
        change w - K_Iᗮ.starProjection w = K_I.starProjection w
        calc w - K_Iᗮ.starProjection w
            = (K_I.starProjection w + K_Iᗮ.starProjection w) - K_Iᗮ.starProjection w := by rw [hsum]
          _ = K_I.starProjection w := by abel
      rw [hsub]; exact K_I.starProjection_apply_mem w
    have hΦ_eq : Φ_res w_perp = Ψ I cr := by
      change Φ I (w_perp : W) = Ψ I cr
      have h0 : Φ I (w - (w_perp : W)) = 0 := LinearMap.mem_ker.mp hdiff
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm.trans hΦΨ
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [← hΦ_eq]; exact congrArg Subtype.val (LinearMap.congr_fun hT_I w_perp)
  choose S_fam hS_fam using hex_sec
  refine ⟨Fintype.card (Finset (Fin m)), fun k ↦ S_fam (eIdx k), ?_⟩
  intro c r hne hbdd
  let P : Set W := {w : W | ∀ i, M w i ≤ r i}
  let q : W → ℝ := fun w ↦ ⟪c, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, G w⟫_ℝ
  have hq_eq : q = fun w ↦ ((1 / 2 : ℝ) • (innerₗ W).compl₂ G) w w + (innerₗ W c) w + 0 := by
    ext w; simp [q, add_comm]
  have hbdd' : BddBelow ((fun w ↦
      ((1 / 2 : ℝ) • (innerₗ W).compl₂ G) w w + (innerₗ W c) w + 0) '' P) := by rwa [← hq_eq]
  obtain ⟨w₀, hw₀P, hw₀_min⟩ := exists_isMinOn_quad_of_isConvexPolyhedron
    (isConvexPolyhedron_linear_le M r) hne ((1 / 2 : ℝ) • (innerₗ W).compl₂ G) (innerₗ W c) 0 hbdd'
  rw [← hq_eq] at hw₀_min
  let activeSet : W → Finset (Fin m) := fun w ↦ Finset.univ.filter (fun i : Fin m ↦ M w i = r i)
  let counts : Finset ℕ := (Finset.range (m + 1)).filter
    (fun k ↦ ∃ w ∈ P, IsMinOn q P w ∧ (activeSet w).card = k)
  have hcounts_ne : counts.Nonempty := ⟨(activeSet w₀).card, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by simp))), w₀, hw₀P, hw₀_min, rfl⟩⟩
  obtain ⟨wStar, hwStarP, hwStar_min, hwStar_card⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem counts hcounts_ne)).2
  have hmax_card : ∀ w ∈ P, IsMinOn q P w → (activeSet w).card ≤ (activeSet wStar).card := by
    intro w hwP hw_min
    rw [hwStar_card]
    exact Finset.le_max' counts _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))), w, hwP, hw_min, rfl⟩)
  let I : Finset (Fin m) := activeSet wStar
  have hL_ortho : ∀ v ∈ L I, ⟪c + G wStar, v⟫_ℝ = 0 := by
    intro v hv
    have hv_zero : ∀ i ∈ I, M v i = 0 := (hmemL I v).mp hv
    let J : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i ∉ I)
    let δ : ℝ := if hJ : J.Nonempty then
      J.inf' hJ (fun i ↦ (r i - M wStar i) / (|M v i| + 1)) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]; split_ifs with hJ
      · refine (Finset.lt_inf'_iff hJ).mpr fun i hi ↦ div_pos ?_ (by positivity)
        have hne_i : M wStar i ≠ r i := fun heq ↦
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        exact sub_pos.mpr (lt_of_le_of_ne (hwStarP i) hne_i)
      · exact zero_lt_one
    have hseg : ∀ t : ℝ, |t| ≤ δ → wStar + t • v ∈ P := fun t ht i ↦ by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hiI : i ∈ I
      · rw [hv_zero i hiI, mul_zero, add_zero]; exact hwStarP i
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI⟩
        have hJ : J.Nonempty := ⟨i, hiJ⟩
        have hδ_le : δ ≤ (r i - M wStar i) / (|M v i| + 1) := by
          simp only [δ, hJ, ↓reduceDIte]; exact Finset.inf'_le _ hiJ
        have hmul1 := (le_div_iff₀ (by positivity)).mp hδ_le
        have h1 := le_abs_self (t * M v i)
        rw [abs_mul] at h1
        nlinarith [abs_nonneg (M v i), abs_nonneg t]
    have hquad_nn : ∀ t : ℝ, |t| ≤ δ →
        0 ≤ t * ⟪c + G wStar, v⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪v, G v⟫_ℝ := fun t ht ↦ by
      have hmin := hwStar_min (hseg t ht)
      change q wStar ≤ q (wStar + t • v) at hmin; dsimp only [q] at hmin
      rw [polyQuad_expand G hG] at hmin; linarith
    by_contra hne0
    let a : ℝ := ⟪c + G wStar, v⟫_ℝ
    let b : ℝ := |⟪v, G v⟫_ℝ| + 1
    let t₀ : ℝ := min δ (|a| / b)
    have ht₀_pos : 0 < t₀ := lt_min hδ_pos (div_pos (abs_pos.mpr hne0) (by positivity))
    have ht₀_le_δ : t₀ ≤ δ := min_le_left _ _
    have hquad_bound : (1 / 2 : ℝ) * t₀ ^ 2 * |⟪v, G v⟫_ℝ| ≤ (1 / 2 : ℝ) * t₀ * |a| := by
      have hmul_b := (le_div_iff₀ (by positivity)).mp (min_le_right δ (|a| / b))
      have h1 : t₀ * |⟪v, G v⟫_ℝ| ≤ |a| := by dsimp [b] at hmul_b; nlinarith
      nlinarith
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have h1 := hquad_nn t₀ (by rw [abs_of_pos ht₀_pos]; exact ht₀_le_δ)
      have ha_abs : |a| = -a := abs_of_neg hneg
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self ⟪v, G v⟫_ℝ)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * t₀ ^ 2)
      dsimp only [a] at ha_abs hquad_bound; nlinarith
    · have h1 := hquad_nn (-t₀) (by rw [abs_neg, abs_of_pos ht₀_pos]; exact ht₀_le_δ)
      have ha_abs : |a| = a := abs_of_pos hpos
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self ⟪v, G v⟫_ℝ)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * t₀ ^ 2)
      rw [neg_sq] at h1; dsimp only [a] at ha_abs hquad_bound; nlinarith
  have hΦΨ : Φ I wStar = Ψ I (c, r) := by
    refine Prod.ext (ext_inner_right ℝ fun u ↦ ?_) (funext fun i ↦ (Finset.mem_filter.mp i.2).2)
    change ⟪(L I).orthogonalProjectionOnto (G wStar), u⟫_ℝ =
      ⟪(L I).orthogonalProjectionOnto (-c), u⟫_ℝ
    rw [inner_orthogonalProjectionOnto_eq, inner_orthogonalProjectionOnto_eq, inner_neg_left]
    have hu := hL_ortho (u : W) u.2; rw [inner_add_left] at hu; linarith
  let K_I : Submodule ℝ W := LinearMap.ker (Φ I)
  have hker_quad : ∀ d ∈ K_I, d ∈ L I ∧ ⟪d, G d⟫_ℝ = 0 := fun d hd ↦ by
    have hdΦ : Φ I d = 0 := LinearMap.mem_ker.mp hd
    have hdL : d ∈ L I := (hmemL I d).mpr fun i hi ↦ congrFun (congrArg Prod.snd hdΦ) ⟨i, hi⟩
    have hproj0 : (L I).orthogonalProjectionOnto (G d) = 0 := congrArg Prod.fst hdΦ
    have h1 := (inner_orthogonalProjectionOnto_eq (L I) (G d) ⟨d, hdL⟩).symm
    rw [hproj0, inner_zero_left] at h1
    exact ⟨hdL, (hG d d).symm.trans h1⟩
  have hker_M : ∀ v ∈ K_I, ∀ j : Fin m, M v j = 0 := by
    have hstep : ∀ v ∈ K_I, ∀ j : Fin m, M v j ≤ 0 := by
      intro v hv j; by_contra hpos_j; push Not at hpos_j
      obtain ⟨hvL, hvGv⟩ := hker_quad v hv
      have hq_inv : ∀ t : ℝ, q (wStar + t • v) = q wStar := fun t ↦ by
        dsimp only [q]; rw [polyQuad_expand G hG, hL_ortho v hvL, hvGv]; ring
      let J_pos : Finset (Fin m) := Finset.univ.filter (fun idx : Fin m ↦ 0 < M v idx)
      have hJ_pos : J_pos.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos_j⟩⟩
      let tStar : ℝ := J_pos.inf' hJ_pos (fun idx ↦ (r idx - M wStar idx) / M v idx)
      have htStar_pos : 0 < tStar := (Finset.lt_inf'_iff hJ_pos).mpr fun idx hidx ↦ by
        have hnotI : idx ∉ I := fun hmemI ↦ by
          have := (hmemL I v).mp hvL idx hmemI; linarith [(Finset.mem_filter.mp hidx).2]
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hwStarP idx)
          (fun heq ↦ hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, heq⟩))))
          (Finset.mem_filter.mp hidx).2
      obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
        Finset.exists_mem_eq_inf' hJ_pos (fun idx ↦ (r idx - M wStar idx) / M v idx)
      let w_new : W := wStar + tStar • v
      have hw_new_P : w_new ∈ P := fun idx ↦ by
        simp only [w_new, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hidx : idx ∈ J_pos
        · have hinf : tStar ≤ (r idx - M wStar idx) / M v idx :=
            Finset.inf'_le (fun i ↦ (r i - M wStar i) / M v i) hidx
          have hle := (le_div_iff₀ (Finset.mem_filter.mp hidx).2).mp hinf
          linarith
        · have hmv_le : M v idx ≤ 0 := not_lt.mp fun hgt ↦
            hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hgt⟩)
          have hmul := mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hmv_le; linarith [hwStarP idx]
      have hsub_act : I ⊂ activeSet w_new := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, fun heq ↦ ?_⟩
        · simp [w_new, (hmemL I v).mp hvL idx hidx, (Finset.mem_filter.mp hidx).2]
        · have hj₀_notI : j₀ ∉ I := fun hmemI ↦ by
            have := (hmemL I v).mp hvL j₀ hmemI; linarith [(Finset.mem_filter.mp hj₀).2]
          have hj₀_act : j₀ ∈ activeSet w_new := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
            simp only [w_new, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp only [tStar]
            rw [hj₀_eq, div_mul_cancel₀ _ (Finset.mem_filter.mp hj₀).2.ne']; ring⟩
          rw [← heq] at hj₀_act; exact hj₀_notI hj₀_act
      linarith [Finset.card_lt_card hsub_act, hmax_card w_new hw_new_P (fun y hy ↦ by
        rw [hq_inv tStar]; exact hwStar_min hy)]
    intro v hv j
    refine le_antisymm (hstep v hv j) ?_
    have hneg := hstep (-v) (K_I.neg_mem hv) j
    simpa using hneg
  let k : Fin (Fintype.card (Finset (Fin m))) := eIdx.symm I
  let w' : W := S_fam (eIdx k) (c, r)
  have hw'_eq : w' = (K_Iᗮ.orthogonalProjectionOnto wStar : W) := by
    dsimp only [w']; rw [eIdx.apply_symm_apply I]; exact hS_fam I wStar (c, r) hΦΨ
  have hdiff_K : w' - wStar ∈ K_I := by
    have hsum := K_I.starProjection_add_starProjection_orthogonal wStar
    have hsub : w' - wStar = -K_I.starProjection wStar := by
      rw [hw'_eq]; change K_Iᗮ.starProjection wStar - wStar = -K_I.starProjection wStar
      calc K_Iᗮ.starProjection wStar - wStar
          = K_Iᗮ.starProjection wStar - (K_I.starProjection wStar + K_Iᗮ.starProjection wStar) := by
              rw [hsum]
        _ = -K_I.starProjection wStar := by abel
    rw [hsub]; exact K_I.neg_mem (K_I.starProjection_apply_mem wStar)
  have hw'_P : w' ∈ P := fun j ↦ by
    have hw'_split : w' = wStar + (w' - wStar) := by abel
    rw [hw'_split, map_add, Pi.add_apply, hker_M (w' - wStar) hdiff_K j, add_zero]; exact hwStarP j
  have hw'_min : IsMinOn q P w' := by
    obtain ⟨hdL, hdGd⟩ := hker_quad (w' - wStar) hdiff_K
    have hw'_split : w' = wStar + (1 : ℝ) • (w' - wStar) := by simp
    have hqw' : q w' = q wStar := by
      rw [hw'_split]; dsimp only [q]
      rw [polyQuad_expand G hG, hL_ortho (w' - wStar) hdL, hdGd]; ring
    intro y hy; rw [hqw']; exact hwStar_min hy
  exact ⟨k, hw'_P, hw'_min⟩

end Optimization
