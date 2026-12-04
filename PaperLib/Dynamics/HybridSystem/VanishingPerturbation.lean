module

public import PaperLib.Dynamics.HybridSystem.RobustStability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Varying and Finite-Time Vanishing Hybrid Perturbations and Sharpness Counterexamples

Trajectory-level time-varying hybrid perturbations, finite-horizon vanishing-perturbation recovery
of nominal asymptotic stability, and sharpness counterexamples to semiglobal practical robust
$\mathcal{KL}$-stability:

1. **Time-varying hybrid perturbation trajectories**:
   `Dynamics.HybridInclusion.IsTimeVaryingEnlargedSolution` and
   `Dynamics.HybridInclusion.IsTimeVaryingCaratheodorySolution` formalize hybrid arcs evolving
   under hybrid-time-dependent perturbation radii $\delta(t, j) \ge 0$, with uniform-bound bridges
   to `H.enlarge δ_max` and post-horizon nominal shift lemmas (`shiftHybridDomain_nominal`).
2. **Finite-time vanishing perturbations and asymptotic recovery**:
   `Dynamics.HybridInclusion.kl_bound_after_horizon_of_vanishing`,
   `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing_from`,
   `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing`, and
   `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing_classical` prove that if
   $\delta(t, j) = 0$ after a hybrid horizon for a system satisfying `SatisfiesBasicConditions`
   and nominal `IsCaratheodoryUGpAS A` (or `IsCaratheodoryKLStableOn`), then post-horizon
   trajectories obey exact nominal $\mathcal{KL}$ decay and converge to $A$ as $t + j \to \infty$.
3. **Hypothesis-sharpness counterexamples**:
   - `Dynamics.HybridInclusion.not_robust_kl_without_basicConditions`: dense rational-spike hybrid
     inclusion on `ℝ`, whose nominal Carathéodory trajectories decay exponentially to `{0}` yet
     whose $\delta$-enlargement admits `φ(t, 0) = t` starting from `0 ∈ {0}` for every
     $\delta > 0$.
   - `Dynamics.HybridInclusion.not_global_delta_kl_of_saturating_flow`: the smooth system
     $\dot{x} = -x / (1 + x^2)$ on `ℝ` satisfies `SatisfiesBasicConditions` and `IsUGpAS {0}`, yet
     admits no single global $\delta > 0$ valid simultaneously across all $x_0 \in \mathbb{R}$,
     demonstrating sharpness of compact initial-set quantification $K$.

## Main declarations

- `Dynamics.HybridInclusion.IsTimeVaryingEnlargedSolution`,
  `Dynamics.HybridInclusion.IsTimeVaryingCaratheodorySolution`,
  `Dynamics.HybridInclusion.IsTimeVaryingCaratheodorySolution.shiftHybridDomain_nominal`,
  `Dynamics.HybridInclusion.IsTimeVaryingEnlargedSolution.shiftHybridDomain_nominal`.
- `Dynamics.HybridInclusion.kl_bound_after_horizon_of_vanishing`,
  `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing_from`,
  `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing`,
  `Dynamics.HybridInclusion.tendsto_infDist_zero_of_vanishing_classical`.
- `Dynamics.HybridInclusion.not_robust_kl_without_basicConditions`,
  `Dynamics.HybridInclusion.not_global_delta_kl_of_saturating_flow`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

namespace HybridInclusion

/-! ### Time-varying enlarged hybrid solutions and finite-horizon vanishing perturbations -/

section VanishingPerturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical hybrid solution with hybrid-time-varying perturbation radius `δ : ℝ × ℕ → ℝ`:
at each flow instant `(t, j)` with `t ∈ interior (hybridTimeSlice E_dom j)` the arc satisfies the
flow conditions of `H.enlarge (δ (t, j))`, and at each jump `(t, j) → (t, j + 1)` it satisfies the
jump conditions of `H.enlarge (δ (t, j))`. -/
@[expose] def IsTimeVaryingEnlargedSolution (H : HybridInclusion E) (δ : ℝ × ℕ → ℝ)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) : Prop :=
  IsHybridArc E_dom φ ∧
    (∀ p ∈ E_dom, 0 ≤ δ p) ∧
    (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
      ∀ t ∈ interior (hybridTimeSlice E_dom j),
        φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet ∧
          ∃ v ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)),
            HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
    ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
        φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j))

lemma isTimeVaryingEnlargedSolution_def (H : HybridInclusion E) (δ : ℝ × ℕ → ℝ)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) :
    H.IsTimeVaryingEnlargedSolution δ E_dom φ =
      (IsHybridArc E_dom φ ∧
        (∀ p ∈ E_dom, 0 ≤ δ p) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet ∧
              ∃ v ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)),
                HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
            φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j))) := rfl

lemma isTimeVaryingEnlargedSolution_iff {H : HybridInclusion E}
    {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsTimeVaryingEnlargedSolution δ E_dom φ ↔
      IsHybridArc E_dom φ ∧
        (∀ p ∈ E_dom, 0 ≤ δ p) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet ∧
              ∃ v ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)),
                HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
            φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j)) := Iff.rfl

/-- Carathéodory hybrid solution with hybrid-time-varying perturbation radius `δ : ℝ × ℕ → ℝ`. -/
@[expose] def IsTimeVaryingCaratheodorySolution (H : HybridInclusion E) (δ : ℝ × ℕ → ℝ)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) : Prop :=
  IsHybridArc E_dom φ ∧
    (∀ p ∈ E_dom, 0 ≤ δ p) ∧
    (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
        ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
      (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet) ∧
      (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
        deriv (fun s ↦ φ (s, j)) t ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)))) ∧
    ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
        φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j))

lemma isTimeVaryingCaratheodorySolution_def (H : HybridInclusion E) (δ : ℝ × ℕ → ℝ)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) :
    H.IsTimeVaryingCaratheodorySolution δ E_dom φ =
      (IsHybridArc E_dom φ ∧
        (∀ p ∈ E_dom, 0 ≤ δ p) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
            φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j))) := rfl

lemma isTimeVaryingCaratheodorySolution_iff {H : HybridInclusion E}
    {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsTimeVaryingCaratheodorySolution δ E_dom φ ↔
      IsHybridArc E_dom φ ∧
        (∀ p ∈ E_dom, 0 ≤ δ p) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ (H.enlarge (δ (t, j))).flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ (H.enlarge (δ (t, j))).flowMap (φ (t, j)))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ (H.enlarge (δ (t, j))).jumpSet ∧
            φ (t, j + 1) ∈ (H.enlarge (δ (t, j))).jumpMap (φ (t, j)) := Iff.rfl

/-- Constant-radius `δ(t, j) = ρ` (`0 ≤ ρ`) specialization of
`IsTimeVaryingCaratheodorySolution`. -/
lemma isTimeVaryingCaratheodorySolution_const_iff {H : HybridInclusion E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsTimeVaryingCaratheodorySolution (fun _ ↦ ρ) E_dom φ ↔
      (H.enlarge ρ).IsCaratheodorySolution E_dom φ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, fun _ _ ↦ hρ, h.2.1, h.2.2⟩⟩

/-- Constant-radius `δ(t, j) = ρ` (`0 ≤ ρ`) specialization of `IsTimeVaryingEnlargedSolution`. -/
lemma isTimeVaryingEnlargedSolution_const_iff {H : HybridInclusion E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsTimeVaryingEnlargedSolution (fun _ ↦ ρ) E_dom φ ↔
      (H.enlarge ρ).IsSolution E_dom φ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, fun _ _ ↦ hρ, h.2.1, h.2.2⟩⟩

/-- Any time-varying Carathéodory solution with `δ p ≤ δ_max` on `E_dom` is a Carathéodory
solution of `H.enlarge δ_max`. -/
theorem IsTimeVaryingCaratheodorySolution.enlarge_of_le {H : HybridInclusion E}
    {δ : ℝ × ℕ → ℝ} {δ_max : ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingCaratheodorySolution δ E_dom φ)
    (hle : ∀ p ∈ E_dom, δ p ≤ δ_max) :
    (H.enlarge δ_max).IsCaratheodorySolution E_dom φ := by
  refine ⟨hsol.1, fun j hj ↦ ⟨(hsol.2.2.1 j hj).1, fun t ht ↦ ?_, ?_⟩, fun t j htj htj1 ↦ ?_⟩
  · exact H.enlarge_flowSet_mono
      (hle (t, j) (mem_hybridTimeSlice_iff.mp (interior_subset ht)))
      ((hsol.2.2.1 j hj).2.1 t ht)
  · filter_upwards [(hsol.2.2.1 j hj).2.2,
      ae_restrict_mem isOpen_interior.measurableSet] with t ht ht_int
    exact H.enlarge_flowMap_mono
      (hle (t, j) (mem_hybridTimeSlice_iff.mp (interior_subset ht_int))) _ ht
  · exact ⟨H.enlarge_jumpSet_mono (hle (t, j) htj) (hsol.2.2.2 htj htj1).1,
      H.enlarge_jumpMap_mono (hle (t, j) htj) _ (hsol.2.2.2 htj htj1).2⟩

/-- Any classical time-varying enlarged solution with `δ p ≤ δ_max` on `E_dom` is a classical
solution of `H.enlarge δ_max`. -/
theorem IsTimeVaryingEnlargedSolution.enlarge_of_le {H : HybridInclusion E}
    {δ : ℝ × ℕ → ℝ} {δ_max : ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingEnlargedSolution δ E_dom φ)
    (hle : ∀ p ∈ E_dom, δ p ≤ δ_max) :
    (H.enlarge δ_max).IsSolution E_dom φ := by
  refine ⟨hsol.1, fun j hj t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · have hmem : (t, j) ∈ E_dom := mem_hybridTimeSlice_iff.mp (interior_subset ht)
    obtain ⟨hC, v, hv, hdv⟩ := hsol.2.2.1 j hj t ht
    exact ⟨H.enlarge_flowSet_mono (hle (t, j) hmem) hC, v,
      H.enlarge_flowMap_mono (hle (t, j) hmem) _ hv, hdv⟩
  · exact ⟨H.enlarge_jumpSet_mono (hle (t, j) htj) (hsol.2.2.2 htj htj1).1,
      H.enlarge_jumpMap_mono (hle (t, j) htj) _ (hsol.2.2.2 htj htj1).2⟩

/-- On a finite-dimensional real normed space, if `δ` is bounded on compact slices of `E_dom`
and `H` has closed `flowSet` and locally bounded `flowMap`, every classical time-varying enlarged
solution is a time-varying Carathéodory solution. -/
theorem IsTimeVaryingEnlargedSolution.isTimeVaryingCaratheodorySolution [FiniteDimensional ℝ E]
    {H : HybridInclusion E} {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingEnlargedSolution δ E_dom φ)
    (hC_cl : IsClosed H.flowSet) (hF_bdd : IsLocallyBoundedSetValuedOn H.flowMap H.flowSet)
    (hδ_loc : ∀ j : ℕ, ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
      ∃ M : ℝ, ∀ t ∈ Set.Icc a b, δ (t, j) ≤ M) :
    H.IsTimeVaryingCaratheodorySolution δ E_dom φ := by
  refine ⟨hsol.1, hsol.2.1, fun j hj ↦ ⟨fun a b hab hsub ↦ ?_,
    fun t ht ↦ (hsol.2.2.1 j hj t ht).1, ?_⟩, hsol.2.2.2⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by
        have ht_eq : t = a := le_antisymm ht.2 ht.1; simp [ht_eq]⟩
    · obtain ⟨Mδ, hMδ⟩ := hδ_loc j a b hab hsub
      set ρ := max Mδ 0
      have hρ_nn : 0 ≤ ρ := le_max_right _ _
      have hcont : ContinuousOn (fun s ↦ φ (s, j)) (Set.Icc a b) :=
        hsol.1.continuousOn_Icc hsub
      obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_on_compact_of_isLocallyBoundedOn hF_bdd hC_cl
        ((isCompact_Icc.image_of_continuousOn hcont).cthickening (r := ρ + 1))
      have hIoo_int : Set.Ioo a b ⊆ interior (hybridTimeSlice E_dom j) :=
        (interior_Icc (a := a) (b := b)) ▸ interior_mono hsub
      have hIoo_dist : ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b →
          dist (φ (u, j)) (φ (v, j)) ≤ (M₀ + ρ) * dist u v := by
        intro u v hu hv
        wlog huv : u ≤ v generalizing u v
        · rw [dist_comm, dist_comm u v]; exact this v u hv hu (le_of_not_ge huv)
        have hd : ∀ t ∈ Set.Icc u v,
            ∃ w, HasDerivAt (fun s ↦ φ (s, j)) w t ∧ ‖w‖ ≤ M₀ + ρ := by
          intro t ht
          have ht_ab : t ∈ Set.Icc a b := ⟨hu.1.le.trans ht.1, ht.2.trans hv.2.le⟩
          have ht_int : t ∈ interior (hybridTimeSlice E_dom j) :=
            hIoo_int ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
          obtain ⟨_, w, hwF, hdw⟩ := hsol.2.2.1 j hj t ht_int
          have hwF' : w ∈ (H.enlarge ρ).flowMap (φ (t, j)) :=
            H.enlarge_flowMap_mono ((hMδ t ht_ab).trans (le_max_left Mδ 0)) _ hwF
          rcases hwF' with ⟨u₀, hu_cl, z₀, hz_ball, rfl⟩
          have hu_norm : ‖u₀‖ ≤ M₀ := by
            have hsub_u : ⋃ y ∈ H.flowSet ∩ Metric.closedBall (φ (t, j)) ρ, H.flowMap y ⊆
                Metric.closedBall (0 : E) M₀ := by
              intro q hq; obtain ⟨y, ⟨hyC, hyt⟩, hqy⟩ := Set.mem_iUnion₂.mp hq
              have hyK : y ∈ Metric.cthickening (ρ + 1) ((fun s ↦ φ (s, j)) '' Set.Icc a b) :=
                Metric.mem_cthickening_of_dist_le y (φ (t, j)) (ρ + 1) _
                  ⟨t, ht_ab, rfl⟩ ((Metric.mem_closedBall.mp hyt).trans (by linarith))
              simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ y ⟨hyK, hyC⟩ q hqy
            have hcl_u := closure_minimal
              ((convex_closedBall (0 : E) M₀).convexHull_subset_iff.mpr hsub_u)
              Metric.isClosed_closedBall hu_cl
            simpa [Metric.mem_closedBall, dist_zero_right] using hcl_u
          have hz_norm : ‖z₀‖ ≤ ρ :=
            by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
          exact ⟨u₀ + z₀, hdw, (norm_add_le u₀ z₀).trans (add_le_add hu_norm hz_norm)⟩
        choose w hw_deriv hw_norm using hd
        have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ φ (s, j))
          (f' := fun t ↦ if h : t ∈ Set.Icc u v then w t h else 0) (C := M₀ + ρ)
          (s := Set.Icc u v)
          (fun t ht ↦ by simpa [ht] using (hw_deriv t ht).hasDerivWithinAt)
          (fun t ht ↦ by simpa [ht] using hw_norm t ht)
          (convex_Icc u v) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
        simpa [dist_eq_norm, Real.dist_eq, norm_sub_rev] using hbound
      let Mnn : ℝ≥0 := ⟨M₀ + ρ, add_nonneg hM₀_nn hρ_nn⟩
      have hlip_Ioo : LipschitzOnWith Mnn (fun s ↦ φ (s, j)) (Set.Ioo a b) :=
        lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ hIoo_dist u v hu hv
      have hlip : LipschitzOnWith Mnn (fun s ↦ φ (s, j)) (Set.Icc a b) := by
        rw [← closure_Ioo hlt.ne]
        exact hlip_Ioo.closure (by rwa [closure_Ioo hlt.ne])
      obtain ⟨v, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hlt.le hlip
      exact ⟨v, hv_int, hv_rep⟩
  · refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (Eventually.of_forall fun t ht ↦ ?_)
    obtain ⟨_, v, hvF, hdv⟩ := hsol.2.2.1 j hj t ht
    rwa [hdv.deriv]

/-- **Post-horizon nominal shift lemma (Carathéodory)**: if `H` satisfies
`SatisfiesBasicConditions` and `δ(t, j) = 0` for all `(t, j) ∈ E_dom` with `t₀ ≤ t` and `j₀ ≤ j`
around an anchor `(t₀, j₀) ∈ E_dom`, then shifting `(E_dom, φ)` to `(t₀, j₀)` yields an exact
nominal Carathéodory solution of `H`. -/
theorem IsTimeVaryingCaratheodorySolution.shiftHybridDomain_nominal {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingCaratheodorySolution δ E_dom φ)
    {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E_dom)
    (hzero : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t₀ ≤ t → j₀ ≤ j → δ (t, j) = 0) :
    H.IsCaratheodorySolution (Dynamics.shiftHybridDomain E_dom t₀ j₀)
      (fun p ↦ φ (t₀ + p.1, j₀ + p.2)) := by
  rw [← isCaratheodorySolution_enlarge_zero_iff hH]
  refine ⟨hsol.1.shiftHybridDomain h0, fun k hk ↦ ?_, fun s k hsk hsk1 ↦ ?_⟩
  · have hsub_int : ∀ s ∈ interior (hybridTimeSlice (Dynamics.shiftHybridDomain E_dom t₀ j₀) k),
        0 ≤ s ∧ t₀ + s ∈ interior (hybridTimeSlice E_dom (j₀ + k)) := by
      intro s hs
      have hs_mem := interior_subset hs
      rw [hybridTimeSlice_shiftHybridDomain] at hs hs_mem
      have hs' : s ∈ interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) :=
        (interior_mono Set.inter_subset_right) hs
      have hpre := (Homeomorph.addLeft t₀).preimage_interior (hybridTimeSlice E_dom (j₀ + k))
      change (fun u ↦ t₀ + u) ⁻¹' interior (hybridTimeSlice E_dom (j₀ + k)) =
        interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) at hpre
      rw [← hpre] at hs'; exact ⟨hs_mem.1, hs'⟩
    have hne_orig : (hybridTimeSlice E_dom (j₀ + k)).Nontrivial := by
      obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hk
      exact ⟨t₀ + s₁, hs₁.2, t₀ + s₂, hs₂.2, fun heq ↦ hne (add_left_cancel heq)⟩
    refine ⟨fun a b hab hsub ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · have hsub' : Set.Icc (t₀ + a) (t₀ + b) ⊆ hybridTimeSlice E_dom (j₀ + k) := fun u hu ↦ by
        have h1 : (t₀ + (u - t₀), j₀ + k) ∈ E_dom :=
          (@hsub (u - t₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2
        rwa [add_sub_cancel] at h1
      obtain ⟨v, hv_int, hv_rep⟩ := (hsol.2.2.1 (j₀ + k) hne_orig).1 (t₀ + a) (t₀ + b)
        (by linarith) hsub'
      refine ⟨fun s ↦ v (t₀ + s), by simpa using hv_int.comp_add_left t₀, fun s hs ↦ ?_⟩
      rw [intervalIntegral.integral_comp_add_left (f := v) (a := a) (b := s) t₀]
      exact hv_rep (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨hs0, hs_int⟩ := hsub_int s hs
      have hmem : (t₀ + s, j₀ + k) ∈ E_dom := mem_hybridTimeSlice_iff.mp (interior_subset hs_int)
      have hz : δ (t₀ + s, j₀ + k) = 0 := hzero hmem (by linarith) (Nat.le_add_right j₀ k)
      simpa [hz] using (hsol.2.2.1 (j₀ + k) hne_orig).2.1 (t₀ + s) hs_int
    · have hae := (hsol.2.2.1 (j₀ + k) hne_orig).2.2
      rw [ae_restrict_iff' isOpen_interior.measurableSet] at hae ⊢
      filter_upwards [(MeasureTheory.measurePreserving_add_left volume
        t₀).quasiMeasurePreserving.ae hae] with s hs hs_int
      obtain ⟨hs0, hs_int'⟩ := hsub_int s hs_int
      have hmem : (t₀ + s, j₀ + k) ∈ E_dom := mem_hybridTimeSlice_iff.mp (interior_subset hs_int')
      have hz : δ (t₀ + s, j₀ + k) = 0 := hzero hmem (by linarith) (Nat.le_add_right j₀ k)
      have hderiv_eq : deriv (fun u ↦ φ (t₀ + u, j₀ + k)) s =
          deriv (fun u ↦ φ (u, j₀ + k)) (t₀ + s) := by
        simpa [add_comm] using deriv_comp_add_const (f := fun u ↦ φ (u, j₀ + k)) t₀ s
      rw [hderiv_eq]; simpa [hz] using hs hs_int'
  · have hz : δ (t₀ + s, j₀ + k) = 0 :=
      hzero hsk.2 (by linarith [hsk.1]) (Nat.le_add_right j₀ k)
    simpa [hz, Nat.add_assoc] using hsol.2.2.2 hsk.2 (by simpa [Nat.add_assoc] using hsk1.2)

/-- **Post-horizon nominal shift lemma (Classical)**: if `H` satisfies
`SatisfiesBasicConditions` and `δ(t, j) = 0` for all `(t, j) ∈ E_dom` with `t₀ ≤ t` and `j₀ ≤ j`
around `(t₀, j₀) ∈ E_dom`, then shifting a classical time-varying enlarged solution yields an exact
classical solution of `H`. -/
theorem IsTimeVaryingEnlargedSolution.shiftHybridDomain_nominal {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingEnlargedSolution δ E_dom φ)
    {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E_dom)
    (hzero : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t₀ ≤ t → j₀ ≤ j → δ (t, j) = 0) :
    H.IsSolution (Dynamics.shiftHybridDomain E_dom t₀ j₀)
      (fun p ↦ φ (t₀ + p.1, j₀ + p.2)) := by
  obtain ⟨hC0, hD0, hF0, hG0⟩ := enlarge_zero_sets_and_maps hH
  refine ⟨hsol.1.shiftHybridDomain h0, fun k _ s hs ↦ ?_, fun s k hsk hsk1 ↦ ?_⟩
  · have hs_mem := interior_subset hs
    rw [hybridTimeSlice_shiftHybridDomain] at hs hs_mem
    have hs' : s ∈ interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) :=
      (interior_mono Set.inter_subset_right) hs
    have hpre := (Homeomorph.addLeft t₀).preimage_interior (hybridTimeSlice E_dom (j₀ + k))
    change (fun u ↦ t₀ + u) ⁻¹' interior (hybridTimeSlice E_dom (j₀ + k)) =
      interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) at hpre
    rw [← hpre] at hs'
    have hne : (hybridTimeSlice E_dom (j₀ + k)).Nontrivial := by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs')
      refine ⟨t₀ + s, interior_subset hs', t₀ + s + ε / 2, hb ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have hmem : (t₀ + s, j₀ + k) ∈ E_dom := mem_hybridTimeSlice_iff.mp (interior_subset hs')
    have hs0 : 0 ≤ s := hs_mem.1
    have hz : δ (t₀ + s, j₀ + k) = 0 := hzero hmem (by linarith) (Nat.le_add_right _ _)
    obtain ⟨hxC, v, hvF, hdv⟩ := hsol.2.2.1 (j₀ + k) hne (t₀ + s) hs'
    rw [hz, hC0] at hxC; rw [hz, hF0 _ hxC] at hvF
    have hdv' : HasDerivAt (fun u ↦ φ (u, j₀ + k)) v (s + t₀) := by simpa [add_comm] using hdv
    exact ⟨hxC, v, hvF, by simpa [add_comm] using hdv'.comp_add_const s t₀⟩
  · have hz : δ (t₀ + s, j₀ + k) = 0 :=
      hzero hsk.2 (by linarith [hsk.1]) (Nat.le_add_right j₀ k)
    obtain ⟨hxD, hxG⟩ := hsol.2.2.2 hsk.2 (by simpa [Nat.add_assoc] using hsk1.2)
    rw [hz, hD0] at hxD; rw [hz, hG0 _ hxD] at hxG
    exact ⟨hxD, hxG⟩

/-- **Post-Horizon $\mathcal{KL}$ Bound under Vanishing Perturbations**:
if `H` satisfies `SatisfiesBasicConditions` and nominal Carathéodory $\mathcal{KL}$-stability on
`B`, and `δ(t, j) = 0` for all `(t, j) ∈ E_dom` beyond a restart instant `(t₀, j₀) ∈ E_dom` with
`φ (t₀, j₀) ∈ B`, then for all `(t, j) ∈ E_dom` with `t₀ ≤ t` and `j₀ ≤ j`, `φ (t, j) ∈ B` and
`ω (φ (t, j)) ≤ β (ω (φ (t₀, j₀))) ((t - t₀) + (j - j₀))`. -/
theorem kl_bound_after_horizon_of_vanishing {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {B : Set E} {ω : E → ℝ} {β : ℝ → ℝ → ℝ}
    (hnom : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)))
    {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingCaratheodorySolution δ E_dom φ)
    {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E_dom) (hinit : φ (t₀, j₀) ∈ B)
    (hzero : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t₀ ≤ t → j₀ ≤ j → δ (t, j) = 0)
    {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E_dom) (ht : t₀ ≤ t) (hj : j₀ ≤ j) :
    φ (t, j) ∈ B ∧
      ω (φ (t, j)) ≤ β (ω (φ (t₀, j₀))) ((t - t₀) + ((j - j₀ : ℕ) : ℝ)) := by
  have hsh := hsol.shiftHybridDomain_nominal hH h0 hzero
  have hp_sh : (t - t₀, j - j₀) ∈ Dynamics.shiftHybridDomain E_dom t₀ j₀ := by
    simp [sub_nonneg.mpr ht, add_sub_cancel, Nat.add_sub_of_le hj, hp]
  have hb := hnom hsh (zero_mem_shiftHybridDomain_of_mem h0) (by simpa using hinit) hp_sh
  rwa [show (t₀ + (t - t₀), j₀ + (j - j₀)) = (t, j) from
      Prod.ext (add_sub_cancel t₀ t) (Nat.add_sub_of_le hj),
    show (t₀ + 0, j₀ + 0) = (t₀, j₀) by simp] at hb

/-- **Asymptotic Convergence from a Post-Horizon Anchor under Vanishing Perturbations**:
if `H` satisfies `SatisfiesBasicConditions` and `H.IsCaratheodoryUGpAS A`, and `δ(t, j) = 0`
along `(E_dom, φ)` from a restart anchor `(t₀, j₀) ∈ E_dom` onward, then for every `ε > 0` there
exists `S ≥ t₀ + j₀` such that `Metric.infDist (φ (t, j)) A < ε` for all `(t, j) ∈ E_dom` with
`t₀ ≤ t`, `j₀ ≤ j`, and `S ≤ t + j`. -/
theorem tendsto_infDist_zero_of_vanishing_from {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A : Set E} (hug : H.IsCaratheodoryUGpAS A)
    {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingCaratheodorySolution δ E_dom φ)
    {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E_dom)
    (hzero : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → t₀ ≤ t → j₀ ≤ j → δ (t, j) = 0) :
    ∀ ε > (0 : ℝ), ∃ S ≥ t₀ + (j₀ : ℝ), ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
      (t, j) ∈ E_dom → t₀ ≤ t → j₀ ≤ j → S ≤ t + (j : ℝ) →
        Metric.infDist (φ (t, j)) A < ε := by
  obtain ⟨β, hβ_kl, _, hnom⟩ := hug.exists_continuousOn_isRelaxedClassKL
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
    (hβ_kl.tendsto_atTop_right (Metric.infDist_nonneg (x := φ (t₀, j₀)) (s := A))) ε hε
  refine ⟨t₀ + (j₀ : ℝ) + max M 0, by linarith [le_max_right M 0], fun t j hp ht hj hS ↦ ?_⟩
  have hkl := (kl_bound_after_horizon_of_vanishing hH
    (B := Set.univ) (ω := fun x ↦ Metric.infDist x A)
    (fun _ _ hs h0' _ _ _ hp' ↦ ⟨Set.mem_univ _, hnom hs h0' hp'⟩)
    hsol h0 (Set.mem_univ _) hzero hp ht hj).2
  set s := (t - t₀) + ((j - j₀ : ℕ) : ℝ)
  have hs_ge : M ≤ s := by
    have hcast : ((j - j₀ : ℕ) : ℝ) = (j : ℝ) - (j₀ : ℝ) := Nat.cast_sub hj
    dsimp [s]; rw [hcast]; linarith [le_max_left M 0]
  have hs_nn : 0 ≤ s := add_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg _)
  have hlt := hM s hs_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_kl.nonneg Metric.infDist_nonneg hs_nn)] at hlt
  exact hkl.trans_lt hlt

/-- **Global Vanishing-Perturbation Asymptotic Stability Theorem**:
suppose `H` satisfies `SatisfiesBasicConditions` and `H.IsCaratheodoryUGpAS A` (with `A` nonempty),
and `(E_dom, φ)` is a time-varying Carathéodory solution whose perturbation radius vanishes after
hybrid horizon `P` (`∀ p ∈ E_dom, P ≤ p.1 + p.2 → δ p = 0`) and whose pre-horizon states
`{φ p | p ∈ E_dom ∧ p.1 + p.2 ≤ max P 0 + 2}` are bounded in `E`. Then for every `ε > 0`, there
exists `S ≥ 0` such that `Metric.infDist (φ (t, j)) A < ε` whenever `(t, j) ∈ E_dom` and
`S ≤ t + j`. -/
theorem tendsto_infDist_zero_of_vanishing {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {A : Set E} (hA_ne : A.Nonempty)
    (hug : H.IsCaratheodoryUGpAS A) {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsTimeVaryingCaratheodorySolution δ E_dom φ) {P : ℝ}
    (hvan : ∀ p ∈ E_dom, P ≤ p.1 + (p.2 : ℝ) → δ p = 0)
    (hbdd : Bornology.IsBounded {x : E | ∃ p ∈ E_dom, p.1 + (p.2 : ℝ) ≤ max P 0 + 2 ∧ x = φ p}) :
    ∀ ε > (0 : ℝ), ∃ S ≥ (0 : ℝ), ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
      (t, j) ∈ E_dom → S ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε := by
  obtain ⟨β, hβ_kl, _, hnom⟩ := hug.exists_continuousOn_isRelaxedClassKL
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall a₀
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right _ _
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hβ_kl.tendsto_atTop_right hR'_nn) ε hε
  set P₀ : ℝ := max P 0 + 2
  refine ⟨P₀ + max M 0, by dsimp [P₀]; linarith [le_max_right P 0, le_max_right M 0],
    fun t j hp hS ↦ ?_⟩
  have h0 : (0, 0) ∈ E_dom := hsol.1.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
  have ht0 : 0 ≤ t := hsol.1.isHybridTimeDomain.nonneg_of_mem hp
  obtain ⟨t₁, j₁, ht₁, _, ht₁t, _, hj₁j, ht₁_lo, ht₁_hi⟩ :=
    Dynamics.IsHybridTimeDomain.exists_step_le_add hsol.1.isHybridTimeDomain
      h0 hp ht0 (Nat.zero_le j)
      (by linarith [le_max_right P 0] : 0 < max P 0 + 1)
      (by simp; dsimp [P₀] at hS; linarith [le_max_right M 0])
  simp only [Nat.cast_zero, zero_add] at ht₁_lo ht₁_hi
  have hzero₁ : ∀ ⦃u : ℝ⦄ ⦃k : ℕ⦄, (u, k) ∈ E_dom → t₁ ≤ u → j₁ ≤ k → δ (u, k) = 0 := by
    intro u k huk hu hk
    have hk_cast : (j₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact hvan (u, k) huk (by linarith [le_max_left P 0])
  have hkl := (kl_bound_after_horizon_of_vanishing hH
    (B := Set.univ) (ω := fun x ↦ Metric.infDist x A)
    (fun _ _ hs h0' _ _ _ hp' ↦ ⟨Set.mem_univ _, hnom hs h0' hp'⟩)
    hsol ht₁ (Set.mem_univ _) hzero₁ hp ht₁t hj₁j).2
  have hd_t₁ : Metric.infDist (φ (t₁, j₁)) A ≤ R' := by
    have hmem_ball : φ (t₁, j₁) ∈ Metric.closedBall a₀ R :=
      hR ⟨(t₁, j₁), ht₁, by linarith, rfl⟩
    exact (Metric.infDist_le_dist_of_mem ha₀).trans
      ((Metric.mem_closedBall.mp hmem_ball).trans (le_max_left _ _))
  set s := (t - t₁) + ((j - j₁ : ℕ) : ℝ)
  have hs_nn : 0 ≤ s := add_nonneg (sub_nonneg.mpr ht₁t) (Nat.cast_nonneg _)
  have hs_ge : M ≤ s := by
    have hcast : ((j - j₁ : ℕ) : ℝ) = (j : ℝ) - (j₁ : ℝ) := Nat.cast_sub hj₁j
    dsimp [s]; rw [hcast]; dsimp [P₀] at hS; linarith [le_max_left M 0]
  have hβ_le : β (Metric.infDist (φ (t₁, j₁)) A) s ≤ β R' s :=
    hβ_kl.mono_left Metric.infDist_nonneg hd_t₁ hs_nn
  have hlt := hM s hs_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_kl.nonneg hR'_nn hs_nn)] at hlt
  exact (hkl.trans hβ_le).trans_lt hlt

/-- **Classical deterministic vanishing-perturbation corollary**: on a finite-dimensional real
normed space, if `(ofDeterministic C f D g)` has closed `C, D`, continuous `f, g`, and classical
`IsUGpAS A` (`A` nonempty), and `(E_dom, φ)` is a classical time-varying enlarged solution whose
perturbation radius `δ` vanishes after `P` (`δ(t, j) ≤ δ_max` on `p.1 + p.2 ≤ P` and pre-horizon
states bounded), then `Metric.infDist (φ (t, j)) A → 0` as `t + j → ∞`. -/
theorem tendsto_infDist_zero_of_vanishing_classical [FiniteDimensional ℝ E]
    {C D : Set E} {f g : E → E} (hC : IsClosed C) (hD : IsClosed D)
    (hf : ContinuousOn f C) (hg : ContinuousOn g D)
    {A : Set E} (hA_ne : A.Nonempty) (hug : (ofDeterministic C f D g).IsUGpAS A)
    {δ : ℝ × ℕ → ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : (ofDeterministic C f D g).IsTimeVaryingEnlargedSolution δ E_dom φ)
    {P δ_max : ℝ} (hδ_pre : ∀ p ∈ E_dom, p.1 + (p.2 : ℝ) ≤ P → δ p ≤ δ_max)
    (hvan : ∀ p ∈ E_dom, P ≤ p.1 + (p.2 : ℝ) → δ p = 0)
    (hbdd : Bornology.IsBounded {x : E | ∃ p ∈ E_dom, p.1 + (p.2 : ℝ) ≤ max P 0 + 2 ∧ x = φ p}) :
    ∀ ε > (0 : ℝ), ∃ S ≥ (0 : ℝ), ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
      (t, j) ∈ E_dom → S ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε := by
  have hH := satisfiesBasicConditions_ofDeterministic hC hD hf hg
  have hcar_ug := (isCaratheodoryUGpAS_ofDeterministic_iff hC hf).mpr hug
  have hcar_sol : (ofDeterministic C f D g).IsTimeVaryingCaratheodorySolution δ E_dom φ :=
    hsol.isTimeVaryingCaratheodorySolution hH.isClosed_flowSet
      hH.isLocallyBoundedSetValuedOn_flowMap fun j a b _ hsub ↦ ⟨max δ_max 0, fun t ht ↦ by
        have hmem : (t, j) ∈ E_dom := hsub ht
        by_cases hle : t + (j : ℝ) ≤ P
        · exact (hδ_pre (t, j) hmem hle).trans (le_max_left _ _)
        · rw [hvan (t, j) hmem (le_of_not_ge hle)]; exact le_max_right _ _⟩
  exact tendsto_infDist_zero_of_vanishing hH hA_ne hcar_ug hcar_sol hvan hbdd

end VanishingPerturbations

/-! ### Hypothesis-sharpness counterexamples -/

section SharpnessAndWitnesses

/-- **Sharpness of `SatisfiesBasicConditions` for semiglobal practical robust stability**:
there exists a hybrid inclusion `H` on `ℝ` (failing outer semicontinuity of `flowMap` on the dense
countable set `ℚ \ {0}`) such that `{0}` is `IsCaratheodoryUGpAS` for `H`, yet for EVERY
`β ∈ IsRelaxedClassKL`, NO `δ > 0` bounds trajectories of `H.enlarge δ` starting at `0 ∈ {0}`:
for every `δ > 0`, `φ(t, 0) = t` is a complete Carathéodory solution of `H.enlarge δ` escaping to
`+∞`. -/
theorem not_robust_kl_without_basicConditions :
    ∃ H : HybridInclusion ℝ,
      ¬ H.SatisfiesBasicConditions ∧
      H.IsCaratheodoryUGpAS {0} ∧
      ∀ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β →
        ¬ ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → ℝ⦄,
          (H.enlarge δ).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) = 0 →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              Metric.infDist (φ (t, j)) {0} ≤
                β (Metric.infDist (φ (0, 0)) {0}) (t + (j : ℝ)) + 1 / 2 := by
  classical
  let Qnz : Set ℝ := Set.range (Rat.cast : ℚ → ℝ) \ {0}
  let H : HybridInclusion ℝ :=
    { flowSet := Set.univ
      flowMap := fun x ↦ if x ∈ Qnz then {1} else {-x}
      jumpSet := ∅
      jumpMap := fun _ ↦ ∅ }
  have h0_not_Qnz : (0 : ℝ) ∉ Qnz := fun h ↦ h.2 rfl
  have hnot_bc : ¬ H.SatisfiesBasicConditions := by
    intro hbc
    have hosc := hbc.isOuterSemicontinuousOn_flowMap 0 (Set.mem_univ 0)
    let xs : ℕ → ℝ := fun n ↦ ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)
    have hxs_Q : ∀ n, xs n ∈ Qnz := fun n ↦
      ⟨⟨1 / ((n : ℚ) + 1), rfl⟩, by
        simp only [xs]; push_cast; exact one_div_ne_zero (by positivity)⟩
    have hxs_lim : Tendsto xs atTop (𝓝 0) := by
      have heq : xs = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by ext n; simp [xs]
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h1_mem : (1 : ℝ) ∈ H.flowMap 0 :=
      hosc (fun _ ↦ Set.mem_univ _) hxs_lim
        (fun n ↦ by simp [H, hxs_Q n]) tendsto_const_nhds
    simp [H, h0_not_Qnz] at h1_mem
  have hQ_cnt : Qnz.Countable := (Set.countable_range _).mono Set.sdiff_subset
  have hisol_cnt_rat : ∀ (Sq : Set ℝ),
      (∀ t ∈ Sq, ∃ r > (0 : ℝ), Metric.ball t r ∩ Sq ⊆ {t}) → Sq.Countable := by
    intro Sq hiso
    choose r hr_pos hball using fun t : Sq ↦ hiso t.1 t.2
    have hrat : ∀ x : Sq, ∃ p : ℚ × ℚ, (p.1 : ℝ) < x.1 ∧ x.1 < (p.2 : ℝ) ∧
        Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ Metric.ball x.1 (r x) := fun x ↦ by
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x.1 (hr_pos x))
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x.1 (hr_pos x))
      refine ⟨(a, b), ha2, hb1, fun y hy ↦ Metric.mem_ball.mpr ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    choose pq hpq using hrat
    have hinj : Function.Injective pq := fun x y hxy ↦ by
      have hy_in : y.1 ∈ Set.Ioo ((pq x).1 : ℝ) ((pq x).2 : ℝ) := by
        rw [hxy]; exact ⟨(hpq y).1, (hpq y).2.1⟩
      exact Subtype.ext (Set.mem_singleton_iff.mp (hball x ⟨(hpq x).2.2 hy_in, y.2⟩)).symm
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  have hQ_null : ∀ (g : ℝ → ℝ),
      volume {t : ℝ | g t ∈ Qnz ∧ HasDerivAt g 1 t} = 0 := by
    intro g
    have hcnt : ({t : ℝ | g t ∈ Qnz ∧ HasDerivAt g 1 t}).Countable := by
      have heq : {t : ℝ | g t ∈ Qnz ∧ HasDerivAt g 1 t} =
          ⋃ q ∈ Qnz, {t : ℝ | g t = q ∧ HasDerivAt g 1 t} := by
        ext t; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨hq, hd⟩ ↦ ⟨g t, hq, rfl, hd⟩, fun ⟨q, hq, he, hd⟩ ↦ ⟨he ▸ hq, hd⟩⟩
      rw [heq]; refine hQ_cnt.biUnion fun q _ ↦ hisol_cnt_rat _ fun t ⟨hgt, hdt⟩ ↦ ?_
      have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), dist (h⁻¹ • (g (t + h) - g t)) 1 < 1 / 2 :=
        (HasDerivAt.tendsto_slope_zero hdt).eventually (Metric.ball_mem_nhds 1 (by norm_num))
      rw [nhdsWithin] at hev
      obtain ⟨A, hA_nhds, B, hB_compl, hAB⟩ := Filter.mem_inf_iff.mp hev
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hA_nhds
      refine ⟨r, hr_pos, fun s ⟨hs_b, hsg, _⟩ ↦ Set.mem_singleton_iff.mpr ?_⟩
      by_contra hne
      have hd : dist ((s - t)⁻¹ • (g (t + (s - t)) - g t)) 1 < 1 / 2 :=
        hAB.symm.subset ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs_b),
          hB_compl (sub_ne_zero.mpr hne)⟩
      rw [show (s - t)⁻¹ • (g (t + (s - t)) - g t) = 0 by
        rw [add_sub_cancel, hsg, hgt, sub_self, smul_zero]] at hd
      norm_num at hd
    exact hcnt.measure_zero volume
  have hnom_exact : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → ℝ⦄,
      H.IsCaratheodorySolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → j = 0 ∧ φ (t, j) = φ (0, 0) * Real.exp (-t) := by
    intro E_dom φ hsol t j hp
    have hj0 : j = 0 := by
      obtain ⟨τ, _, _, hstep, htrunc⟩ := hsol.isHybridTimeDomain.exists_truncation_of_mem hp
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rfl
      · exfalso
        have h0_mem : (τ 1, 0) ∈ E_dom := by
          have h1 : (τ 1, 0) ∈ ⋃ q ≤ j, Set.Icc (τ q) (τ (q + 1)) ×ˢ {q} :=
            Set.mem_iUnion₂.mpr ⟨0, Nat.zero_le j, ⟨hstep 0 (by omega), le_rfl⟩, rfl⟩
          rw [← htrunc] at h1; exact h1.1
        have h1_mem : (τ 1, 1) ∈ E_dom := by
          have h1 : (τ 1, 1) ∈ ⋃ q ≤ j, Set.Icc (τ q) (τ (q + 1)) ×ˢ {q} :=
            Set.mem_iUnion₂.mpr ⟨1, hj_pos, ⟨le_rfl, hstep 1 hj_pos⟩, rfl⟩
          rw [← htrunc] at h1; exact h1.1
        exact hsol.mem_jumpSet h0_mem h1_mem
    subst hj0; refine ⟨rfl, ?_⟩
    have h0_mem : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, 0), hp⟩
    have ht0 : 0 ≤ t := hsol.isHybridTimeDomain.nonneg_of_mem hp
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hsub : Set.Icc 0 t ⊆ hybridTimeSlice E_dom 0 := fun s hs ↦
        hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice h0_mem hp hs
      obtain ⟨v, hv_int, hv_rep⟩ := hsol.isAbsolutelyContinuousOn ht_pos.le hsub
      have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht_pos.le hv_int hv_rep
      have hIoo_sub : Set.Ioo 0 t ⊆ interior (hybridTimeSlice E_dom 0) :=
        (interior_Icc (a := (0 : ℝ)) (b := t)) ▸ interior_mono hsub
      have hae_f := ae_restrict_of_ae_restrict_of_subset hIoo_sub
        (hsol.ae_deriv_mem_flowMap ⟨0, h0_mem, t, hp, ht_pos.ne⟩)
      have hae_not1 : ∀ᵐ s : ℝ, ¬ (φ (s, 0) ∈ Qnz ∧ HasDerivAt (fun u ↦ φ (u, 0)) 1 s) :=
        compl_mem_ae_iff.mpr (hQ_null (fun u ↦ φ (u, 0)))
      have hae_lin : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
          HasDerivAt (fun u ↦ φ (u, 0)) (-φ (s, 0)) s := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae_d,
          hae_f, ae_restrict_of_ae hae_not1] with s hds hfs hnot1
        rw [hds.deriv] at hfs
        by_cases hq : φ (s, 0) ∈ Qnz
        · simp only [H, hq, ↓reduceIte, Set.mem_singleton_iff] at hfs
          exact False.elim (hnot1 ⟨hq, hfs ▸ hds⟩)
        · simp only [H, hq, ↓reduceIte, Set.mem_singleton_iff] at hfs
          exact hfs ▸ hds
      have hae_v_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → v s = -φ (s, 0) := by
        have hae_oo : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), v s = -φ (s, 0) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae_d,
            hae_lin] with s h1 h2
          exact h1.unique h2
        rw [ae_restrict_iff' isOpen_Ioo.measurableSet] at hae_oo
        have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hae_oo, hne_t] with s hs hst hmem
        rw [Set.uIoc_of_le ht_pos.le] at hmem
        exact hs ⟨hmem.1, hmem.2.lt_of_ne hst⟩
      have hrep_cont : ∀ s ∈ Set.Icc 0 t,
          φ (s, 0) = φ (0, 0) + ∫ u in (0 : ℝ)..s, -φ (u, 0) := by
        intro s hs; have hrep := hv_rep s hs; dsimp only at hrep; rw [hrep]; congr 1
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_v_eq] with u hu hu_mem
        rw [Set.uIoc_of_le hs.1] at hu_mem
        exact hu (by rw [Set.uIoc_of_le ht_pos.le]; exact ⟨hu_mem.1, hu_mem.2.trans hs.2⟩)
      have hφ_cont : ContinuousOn (fun s ↦ φ (s, 0)) (Set.Icc 0 t) :=
        hsol.isHybridArc.continuousOn_Icc hsub
      have hderiv_all : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt (fun u ↦ Real.exp u * φ (u, 0)) 0 s := by
        intro s hs
        have hf_cont : ContinuousOn (fun u ↦ -φ (u, 0)) (Set.Icc 0 t) := hφ_cont.neg
        have hftc : HasDerivAt (fun w ↦ ∫ u in (0 : ℝ)..w, -φ (u, 0)) (-φ (s, 0)) s :=
          intervalIntegral.integral_hasDerivAt_right
            ((hf_cont.intervalIntegrable_of_Icc ht_pos.le).mono_set
              (Set.uIcc_subset_uIcc left_mem_uIcc
                (by rw [Set.uIcc_of_le ht_pos.le]; exact Set.Ioo_subset_Icc_self hs)))
            (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hf_cont.mono Set.Ioo_subset_Icc_self) s hs)
            (hf_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
        have hd_φ : HasDerivAt (fun u ↦ φ (u, 0)) (-φ (s, 0)) s :=
          (hftc.const_add (φ (0, 0))).congr_of_eventuallyEq
            (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
              fun w hw ↦ hrep_cont w (Set.Ioo_subset_Icc_self hw))
        have hmul : HasDerivAt (fun u ↦ Real.exp u * φ (u, 0))
            (Real.exp s * φ (s, 0) + Real.exp s * (-φ (s, 0))) s :=
          (Real.hasDerivAt_exp s).mul hd_φ
        convert hmul using 1; ring
      have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        (f := fun u ↦ Real.exp u * φ (u, 0)) (f' := fun _ ↦ 0)
        (Real.continuous_exp.continuousOn.mul hφ_cont) hderiv_all intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, Real.exp_zero, one_mul] at hftc0
      have hftc1 : Real.exp t * φ (t, 0) = φ (0, 0) := by linarith
      calc φ (t, 0) = Real.exp (-t) * (Real.exp t * φ (t, 0)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) * φ (0, 0) := by rw [hftc1]
        _ = φ (0, 0) * Real.exp (-t) := mul_comm _ _
  have hug : H.IsCaratheodoryUGpAS {0} := by
    refine ⟨⟨id, ⟨⟨continuousOn_id, rfl, fun _ _ _ _ h ↦ h⟩, tendsto_id⟩,
        fun E_dom φ hsol t j hp ↦ ?_⟩, fun δ hδ r hr ↦ ?_⟩
    · obtain ⟨rfl, hform⟩ := hnom_exact hsol hp
      have ht0 : 0 ≤ t := hsol.isHybridTimeDomain.nonneg_of_mem hp
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero, id_eq, hform, abs_mul,
        abs_of_pos (Real.exp_pos (-t))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
    · refine ⟨max 1 (Real.log (r / δ) + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun E_dom φ hsol h0_le t j hp hT ↦ ?_⟩
      obtain ⟨rfl, hform⟩ := hnom_exact hsol hp
      simp only [Nat.cast_zero, add_zero] at hT
      simp only [Metric.infDist_singleton, Real.dist_eq, sub_zero] at h0_le ⊢
      rw [hform, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      have h1 : Real.log (r / δ) ≤ t := by linarith [le_max_right 1 (Real.log (r / δ) + 1)]
      have h2 : Real.exp (-t) ≤ δ / r := by
        have hexp : Real.exp (-t) ≤ Real.exp (-Real.log (r / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg (Real.log (r / δ)), Real.exp_log (div_pos hr hδ), inv_div] at hexp
        exact hexp
      calc |φ (0, 0)| * Real.exp (-t) ≤ r * (δ / r) :=
            mul_le_mul h0_le h2 (Real.exp_pos _).le hr.le
        _ = δ := mul_div_cancel₀ δ hr.ne'
  refine ⟨H, hnot_bc, hug, fun β hβ ⟨δ, hδ_pos, hrob⟩ ↦ ?_⟩
  let φ_esc : ℝ × ℕ → ℝ := pureFlowArc id
  have h1_in_enlarge : ∀ x : ℝ, (1 : ℝ) ∈ (H.enlarge δ).flowMap x := fun x ↦ by
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x (half_pos hδ_pos))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hq₁_hi
    have hpick : ∃ y ∈ Qnz, y ∈ Metric.closedBall x δ := by
      by_cases hq10 : (q₁ : ℝ) = 0
      · refine ⟨(q₂ : ℝ), ⟨⟨q₂, rfl⟩, ne_of_gt (by linarith)⟩, Metric.mem_closedBall.mpr ?_⟩
        rw [Real.dist_eq, abs_le]; constructor <;> linarith
      · refine ⟨(q₁ : ℝ), ⟨⟨q₁, rfl⟩, hq10⟩, Metric.mem_closedBall.mpr ?_⟩
        rw [Real.dist_eq, abs_le]; constructor <;> linarith
    obtain ⟨y, hyQ, hyB⟩ := hpick
    refine ⟨1, subset_closure (subset_convexHull ℝ _ ?_), 0,
      by simp [hδ_pos.le], by simp⟩
    exact Set.mem_iUnion₂.mpr ⟨y, ⟨Set.mem_univ y, hyB⟩, by simp [H, hyQ]⟩
  have hesc_sol : (H.enlarge δ).IsCaratheodorySolution pureFlowTimeDomain φ_esc := by
    refine ⟨isHybridArc_pureFlowArc continuous_id.continuousOn, fun j hj ↦ ?_,
      fun t j htj htj1 ↦ False.elim (by
        have h1 := (mem_pureFlowTimeDomain_iff.mp htj1).2; omega)⟩
    have hj0 : j = 0 := by
      by_contra hne; simp [hybridTimeSlice_pureFlowTimeDomain, hne] at hj
    subst hj0
    refine ⟨fun a b hab _ ↦ ?_,
      fun t _ ↦ H.subset_enlarge_flowSet hδ_pos.le (Set.mem_univ _),
      Eventually.of_forall fun t ↦ ?_⟩
    · obtain ⟨v, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab
        (LipschitzWith.id.lipschitzOnWith)
      exact ⟨v, hv_int, hv_rep⟩
    · have hd : deriv (fun s ↦ φ_esc (s, 0)) t = 1 := by
        simp [φ_esc]
      rw [hd]; exact h1_in_enlarge _
  have hbd := hrob hesc_sol (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩)
    (by simp [φ_esc]) (t := 1) (j := 0)
    (mem_pureFlowTimeDomain_iff.mpr ⟨zero_le_one, rfl⟩)
  simp only [φ_esc, pureFlowArc_apply, id_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero,
    abs_one, abs_zero, Nat.cast_zero, add_zero, hβ.map_zero_left zero_le_one] at hbd
  linarith

/-- **Sharpness of Semiglobal Compactness for Robust $\mathcal{KL}$-Stability**:
the smooth deterministic system $\dot{x} = -x / (1 + x^2)$ on `ℝ` (`C = Set.univ`, `D = ∅`)
satisfies `SatisfiesBasicConditions` and `IsUGpAS {0}`, yet for EVERY `β ∈ IsRelaxedClassKL`,
there is NO single global `δ > 0` bounding all trajectories of `H.enlarge δ` across all initial
states `x₀ ∈ ℝ` (for tolerance `κ = 1/2`): for any `δ > 0`, at `x₀ = max 1 (2 / δ)` we have
`|-x₀ / (1 + x₀^2)| ≤ δ / 2 < δ`, so `0 ∈ (H.enlarge δ).flowMap x₀` and the constant trajectory
`φ(t, 0) = x₀` never decays toward `{0}`. -/
theorem not_global_delta_kl_of_saturating_flow :
    ∃ H : HybridInclusion ℝ,
      H.SatisfiesBasicConditions ∧
      H.IsUGpAS {0} ∧
      H.IsCaratheodoryUGpAS {0} ∧
      ∀ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β →
        ¬ ∃ δ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → ℝ⦄,
          (H.enlarge δ).IsSolution E_dom φ → (0, 0) ∈ E_dom →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              Metric.infDist (φ (t, j)) {0} ≤
                β (Metric.infDist (φ (0, 0)) {0}) (t + (j : ℝ)) + 1 / 2 := by
  let f : ℝ → ℝ := fun x ↦ -x / (1 + x ^ 2)
  let H : HybridInclusion ℝ := ofDeterministic Set.univ f ∅ id
  have hf_cont : Continuous f :=
    continuous_id.neg.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  have hH : H.SatisfiesBasicConditions :=
    satisfiesBasicConditions_ofDeterministic isClosed_univ isClosed_empty
      hf_cont.continuousOn (continuousOn_empty id)
  -- Lyapunov function `V(x) = x^2 / 2 + x^4 / 4` has exact derivative
  -- `V'(x) = (x + x^3) * (-x / (1 + x^2)) = -x^2`!
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + x ^ 4 / 4
  have hα_k : ODE.IsClassKInf V := by
    refine ⟨⟨by fun_prop, by simp [V], fun a ha b _ hab ↦ ?_⟩, ?_⟩
    · have h1 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by decide)
      have h2 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by decide)
      dsimp [V]; linarith
    · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max (2 * B) 2, fun r hr ↦ ?_⟩
      have hr2 : 2 ≤ r := (le_max_right (2 * B) 2).trans hr
      have hrB : 2 * B ≤ r := (le_max_left (2 * B) 2).trans hr
      have hsq : 2 * r ≤ r ^ 2 := by nlinarith
      have h4 : 0 ≤ r ^ 4 := by positivity
      dsimp [V]; linarith
  have hV_lyap : H.IsLyapunovUGpAS {0} V := by
    refine ⟨V, V, fun r ↦ r ^ 2, hα_k, hα_k,
      ⟨by fun_prop, by simp, fun r hr ↦ by positivity⟩,
      fun x ↦ ?_, fun E_dom φ hsol t₁ t₂ j h12 ht₁ ht₂ ↦ ?_, fun x _ hx _ ↦ hx.elim⟩
    · have heq : V (Metric.infDist x ({0} : Set ℝ)) = V x := by
        simp only [V, Metric.infDist_singleton, Real.dist_eq, sub_zero, sq_abs]
        rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
      exact ⟨heq.le, heq.ge⟩
    · rcases eq_or_lt_of_le h12 with rfl | hlt
      · simp
      · have hsub : Set.Icc t₁ t₂ ⊆ hybridTimeSlice E_dom j := fun s hs ↦
          hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ht₁ ht₂ hs
        have hIoo : Set.Ioo t₁ t₂ ⊆ interior (hybridTimeSlice E_dom j) :=
          (interior_Icc (a := t₁) (b := t₂)) ▸ interior_mono hsub
        have hcont : ContinuousOn (fun s ↦ φ (s, j)) (Set.Icc t₁ t₂) :=
          hsol.isHybridArc.continuousOn_Icc hsub
        have hV_cont : Continuous V := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
          (f := fun s ↦ V (φ (s, j))) (f' := fun s ↦ -(φ (s, j)) ^ 2)
          (hV_cont.comp_continuousOn hcont)
          (fun s hs ↦ by
            have hd := ((isSolution_ofDeterministic_iff.mp hsol).2.1 j
              ⟨t₁, ht₁, t₂, ht₂, hlt.ne⟩ s (hIoo hs)).2
            set x := φ (s, j)
            have hVx : HasDerivAt V (x + x ^ 3) x := by
              have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
                simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
              have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (x ^ 3) x := by
                have hp := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
                convert hp using 1; ring
              exact h1.add h2
            have hval : (x + x ^ 3) * f x = -x ^ 2 := by
              have hpos : 1 + x ^ 2 ≠ 0 := by positivity
              dsimp [f]; field_simp [hpos]
            simpa only [Function.comp_def, hval] using hVx.comp s hd)
          (((continuous_pow 2).comp_continuousOn hcont).neg.intervalIntegrable_of_Icc hlt.le)
        have heq : (∫ t in t₁..t₂, -(φ (t, j)) ^ 2) =
            -∫ t in t₁..t₂, (Metric.infDist (φ (t, j)) ({0} : Set ℝ)) ^ 2 := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [Metric.infDist_singleton, sq_abs]
        linarith
  have hug : H.IsUGpAS {0} := isUGpAS_of_lyapunov hV_lyap
  have hcar_ug : H.IsCaratheodoryUGpAS {0} :=
    (isCaratheodoryUGpAS_ofDeterministic_iff isClosed_univ hf_cont.continuousOn).mpr hug
  refine ⟨H, hH, hug, hcar_ug, fun β hβ ⟨δ, hδ_pos, hrob⟩ ↦ ?_⟩
  set x₀ : ℝ := max 1 (2 / δ)
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
  have hfx₀_le : |f x₀| ≤ δ := by
    have h1 : |f x₀| = x₀ / (1 + x₀ ^ 2) := by
      dsimp [f]; rw [abs_div, abs_neg, abs_of_pos hx₀_pos, abs_of_pos (by positivity)]
    have h2 : x₀ / (1 + x₀ ^ 2) ≤ 1 / x₀ := by
      rw [div_le_div_iff₀ (by positivity) hx₀_pos]; nlinarith
    have h3 : 1 / x₀ ≤ δ / 2 := by
      have hge : 2 / δ ≤ x₀ := le_max_right _ _
      rw [div_le_div_iff₀ hx₀_pos two_pos, one_mul]
      have hmul := mul_le_mul_of_nonneg_left hge hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    linarith
  have h0_in_F : (0 : ℝ) ∈ (H.enlarge δ).flowMap x₀ := by
    refine ⟨f x₀, subset_closure (subset_convexHull ℝ _ ?_), -f x₀, ?_, add_neg_cancel _⟩
    · exact Set.mem_iUnion₂.mpr ⟨x₀, ⟨Set.mem_univ _, Metric.mem_closedBall_self hδ_pos.le⟩,
        by simp [H]⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hfx₀_le
  let φ_const : ℝ × ℕ → ℝ := pureFlowArc (fun _ ↦ x₀)
  have hconst_sol : (H.enlarge δ).IsSolution pureFlowTimeDomain φ_const := by
    refine ⟨isHybridArc_pureFlowArc continuous_const.continuousOn, fun j hj t _ ↦ ?_,
      fun t j htj htj1 ↦ False.elim (by
        have h1 := (mem_pureFlowTimeDomain_iff.mp htj1).2; omega)⟩
    have hj0 : j = 0 := by
      by_contra hne; simp [hybridTimeSlice_pureFlowTimeDomain, hne] at hj
    subst hj0
    exact ⟨H.subset_enlarge_flowSet hδ_pos.le (Set.mem_univ _), 0, h0_in_F,
      by simpa [φ_const] using hasDerivAt_const t x₀⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_atTop_right hx₀_pos.le)
    (1 / 4) (by norm_num)
  set s : ℝ := max T 0
  have hs0 : 0 ≤ s := le_max_right _ _
  have hbd := hrob hconst_sol (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩)
    (t := s) (j := 0) (mem_pureFlowTimeDomain_iff.mpr ⟨hs0, rfl⟩)
  simp only [φ_const, pureFlowArc_apply, Metric.infDist_singleton, Real.dist_eq, sub_zero,
    abs_of_pos hx₀_pos, Nat.cast_zero, add_zero] at hbd
  have hlt := hT s (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg hx₀_pos.le hs0)] at hlt
  linarith

end SharpnessAndWitnesses

end HybridInclusion

end Dynamics
