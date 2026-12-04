module

public import PaperLib.Optimization.ConservativeJacobian.DefinableSetValued

import PaperLib.Optimization.ConservativeJacobian.DefinableDescentCore
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth

/-!
# Bolte–Pauwels Definable Conservative-Gradient Descent Convergence

This module proves the Bolte–Pauwels convergence theorem for nonsmooth subgradient and
conservative-gradient descent methods with diminishing square-summable step sizes on o-minimally
definable functions, together with its main specializations:

- **Cluster-point characterization**: `Optimization.mapClusterPt_atTop_iff_exists_strictMono`.
- **Bolte–Pauwels definable descent convergence**:
  for any locally Lipschitz `D`-definable function `φ` with `D`-definable conservative gradient `J`
  and any bounded trajectory $x_{k+1} = x_k - \alpha_k p_k$ with $p_k \in J(x_k)$, $\alpha_k \ge 0$,
  $\sum \alpha_k = \infty$, and $\sum \alpha_k^2 < \infty$:
  1. the set of cluster points of $(x_k)$ is nonempty and compact;
  2. $(\varphi(x_k))$ converges to a finite limit $v^*$, and $\varphi(x^*) = v^*$ at every cluster
     point $x^*$;
  3. every cluster point $x^*$ satisfies $0 \in \mathrm{conv}(J(x^*))$
  (`Optimization.bolte_pauwels_definable_descent` in `EuclideanSpace ℝ (Fin n)` and
  `Optimization.bolte_pauwels_definable_descent_pi` in `Fin n → ℝ`).
- **Specializations**:
  convex-valued conservative gradients (`Optimization.bolte_pauwels_definable_descent_of_convex`),
  convergent iterates (`Optimization.bolte_pauwels_definable_descent_of_tendsto`),
  isolated critical points (`Optimization.bolte_pauwels_definable_descent_of_isolated` and
  `Optimization.bolte_pauwels_definable_descent_of_all_isolated`), and polynomial step-size
  schedules $\alpha_k = c (k + 1)^{-\zeta}$ for $\zeta \in (1/2, 1]$
  (`Optimization.summable_poly_stepsize_sq`, `Optimization.not_summable_poly_stepsize`,
  `Optimization.bolte_pauwels_definable_descent_poly_stepsize`).

## Main declarations

- `Optimization.mapClusterPt_atTop_iff_exists_strictMono`
- `Optimization.bolte_pauwels_definable_descent`
- `Optimization.bolte_pauwels_definable_descent_pi`
- `Optimization.bolte_pauwels_definable_descent_of_convex`
- `Optimization.bolte_pauwels_definable_descent_of_tendsto`
- `Optimization.bolte_pauwels_definable_descent_of_isolated`
- `Optimization.bolte_pauwels_definable_descent_of_all_isolated`
- `Optimization.summable_poly_stepsize_sq`
- `Optimization.not_summable_poly_stepsize`
- `Optimization.bolte_pauwels_definable_descent_poly_stepsize`
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### Bolte–Pauwels Definable Conservative-Gradient Descent Convergence -/

section BoltePauwelsDescent

/-- In a first-countable space, `MapClusterPt x atTop u` is equivalent to the existence of a
strictly increasing subsequence `u ∘ ψ` converging to `x`. -/
theorem mapClusterPt_atTop_iff_exists_strictMono {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : ℕ → X} {x : X} :
    MapClusterPt x atTop u ↔ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (𝓝 x) :=
  ⟨fun h ↦ h.tendsto_subseq, fun ⟨_, hψ, hlim⟩ ↦ hlim.mapClusterPt.of_comp hψ.tendsto_atTop⟩


/-- **Bolte–Pauwels Definable Conservative-Gradient Descent Convergence**:
Let `D` be an o-minimal structure on `ℝ`, `φ : EuclideanSpace ℝ (Fin n) → ℝ` be locally Lipschitz
and `D`-definable, and `J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))` be a
`D`-definable conservative gradient for `φ`. For any bounded trajectory `x_{k+1} = x_k - α_k p_k`
with `p_k ∈ J(x_k)`, `α_k ≥ 0`, `∑ α_k = ∞`, and `∑ α_k^2 < ∞`:
1. The set of cluster points of `(x_k)` is nonempty and compact.
2. `(φ(x_k))` converges to a finite limit `v^*`, and `φ(x^*) = v^*` for every cluster point `x^*`.
3. Every cluster point `x^*` satisfies `0 ∈ convexHull ℝ (J x^*)`. -/
theorem bolte_pauwels_definable_descent {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R) :
    ({xStar : EuclideanSpace ℝ (Fin n) | MapClusterPt xStar atTop x}.Nonempty ∧
      IsCompact {xStar : EuclideanSpace ℝ (Fin n) | MapClusterPt xStar atTop x}) ∧
    (∃ vStar : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) ∧
      ∀ xStar, MapClusterPt xStar atTop x → φ xStar = vStar) ∧
    (∀ xStar, MapClusterPt xStar atTop x →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J xStar)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hxK : ∀ k, x k ∈ K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k
  have hclust_ne : {xStar : E | MapClusterPt xStar atTop x}.Nonempty := by
    have hle_map : Filter.map x atTop ≤ 𝓟 K :=
      Filter.le_principal_iff.2 (Filter.Eventually.of_forall (f := atTop) hxK)
    obtain ⟨xStar, _, hxStar⟩ := hK.exists_clusterPt hle_map
    exact ⟨xStar, hxStar⟩
  have hclust_comp : IsCompact {xStar : E | MapClusterPt xStar atTop x} := by
    have heq : {xStar : E | MapClusterPt xStar atTop x} = ⋂ i : ℕ, closure (x '' Ici i) := by
      ext z; simp [mapClusterPt_atTop_iff_forall_mem_closure]
    rw [heq]
    refine hK.of_isClosed_subset (isClosed_iInter fun _ ↦ isClosed_closure) fun z hz ↦ ?_
    have hz0 : z ∈ closure (x '' Ici 0) := (mem_iInter.1 hz) 0
    exact Metric.isClosed_closedBall.closure_subset
      (closure_mono (by rintro _ ⟨k, _, rfl⟩; exact hxK k) hz0)
  have hP_inf : (Set.ofPred (fun k : ℕ ↦ 0 < α k)).Infinite := by
    intro hfin
    apply hα_sum
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ?_
    have hnot : ¬ (0 < α k) := fun hpos ↦ hk (hfin.mem_toFinset.2 hpos)
    exact le_antisymm (not_lt.1 hnot) (hα_nn k)
  let σ : ℕ → ℕ := Nat.nth (fun k ↦ 0 < α k)
  have hσ_mono : StrictMono σ := Nat.nth_strictMono hP_inf
  have hσ_pos : ∀ m, 0 < α (σ m) := Nat.nth_mem_of_infinite hP_inf
  have hα_zero_between : ∀ {k : ℕ}, (∀ m, σ m ≠ k) → α k = 0 := by
    intro k hne
    have hnot : ¬ (0 < α k) := by
      intro hpos
      obtain ⟨m, _, hm⟩ := Nat.exists_lt_card_nth_eq (p := fun j ↦ 0 < α j) hpos
      exact hne m hm
    exact le_antisymm (not_lt.1 hnot) (hα_nn k)
  have hx_lt_zero : ∀ k ≤ σ 0, x k = x 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < σ 0 := Nat.lt_of_succ_le hk
      have hαk : α k = 0 := hα_zero_between fun m hmk ↦ by
        have hle : σ 0 ≤ σ m := hσ_mono.monotone (Nat.zero_le m)
        omega
      rw [hstep k, hαk, zero_smul, sub_zero, ih hk_lt.le]
  have hx_between : ∀ m k, σ m + 1 ≤ k → k ≤ σ (m + 1) → x k = x (σ m + 1) := by
    intro m k hlo hhi
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hlo with heq | hgt
      · rw [heq]
      · have hαk : α k = 0 := hα_zero_between fun r hrek ↦ by
          rcases lt_trichotomy r m with hrm | rfl | hrm
          · have hlt : σ r < σ m := hσ_mono hrm; omega
          · omega
          · have hle : σ (m + 1) ≤ σ r := hσ_mono.monotone (Nat.succ_le_of_lt hrm); omega
        rw [hstep k, hαk, zero_smul, sub_zero,
          ih (Nat.le_of_lt_succ hgt) (Nat.le_of_succ_le hhi)]
  let x' : ℕ → E := fun m ↦ x (σ m)
  let p' : ℕ → E := fun m ↦ p (σ m)
  let α' : ℕ → ℝ := fun m ↦ α (σ m)
  have hstep' : ∀ m, x' (m + 1) = x' m - α' m • p' m := fun m ↦ by
    dsimp only [x', p', α']
    have hlt : σ m < σ (m + 1) := hσ_mono (Nat.lt_succ_self m)
    rw [hx_between m (σ (m + 1)) (by omega) le_rfl, hstep (σ m)]
  have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.range (σ M), α k = ∑ m ∈ Finset.range M, α' m := by
    intro M
    induction M with
    | zero =>
      refine Finset.sum_eq_zero fun k hk ↦ hα_zero_between fun m hm ↦ ?_
      have hk0 : k < σ 0 := Finset.mem_range.1 hk
      have hle : σ 0 ≤ σ m := hσ_mono.monotone (Nat.zero_le m)
      omega
    | succ M ih =>
      have hsplit : Finset.range (σ (M + 1)) =
          Finset.range (σ M) ∪ insert (σ M) (Finset.Ioo (σ M) (σ (M + 1))) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
        have hlt : σ M < σ (M + 1) := hσ_mono (Nat.lt_succ_self M)
        omega
      have hdisj1 :
          Disjoint (Finset.range (σ M)) (insert (σ M) (Finset.Ioo (σ M) (σ (M + 1)))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_insert, Finset.mem_Ioo] at hk2
        omega
      have hnotMem : σ M ∉ Finset.Ioo (σ M) (σ (M + 1)) := by simp
      have hzero_ioo : ∑ k ∈ Finset.Ioo (σ M) (σ (M + 1)), α k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ hα_zero_between fun r hr ↦ ?_
        simp only [Finset.mem_Ioo] at hk
        rcases lt_trichotomy r M with hrM | rfl | hrM
        · have hlt : σ r < σ M := hσ_mono hrM; omega
        · omega
        · have hle : σ (M + 1) ≤ σ r := hσ_mono.monotone (Nat.succ_le_of_lt hrM); omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotMem, hzero_ioo, add_zero, ih,
        Finset.sum_range_succ]
  have hα'_sum : ¬ Summable α' := by
    intro hsum
    have htend : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, α' m) atTop (𝓝 (∑' m, α' m)) :=
      hsum.hasSum.tendsto_sum_nat
    have htend_top : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hα_nn).1 hα_sum
    have hcomp := htend_top.comp hσ_mono.tendsto_atTop
    have heq_fn : (fun N ↦ ∑ k ∈ Finset.range N, α k) ∘ σ = fun M ↦ ∑ m ∈ Finset.range M, α' m :=
      funext hsum_eq
    rw [heq_fn] at hcomp
    exact not_tendsto_atTop_of_tendsto_nhds htend hcomp
  have hx_in_x' : ∀ k : ℕ, ∃ m : ℕ, k ≤ σ m ∧ x k = x' m := by
    intro k
    by_cases hk0 : k ≤ σ 0
    · refine ⟨0, hk0, ?_⟩
      dsimp only [x']
      rw [hx_lt_zero k hk0, hx_lt_zero (σ 0) le_rfl]
    · push Not at hk0
      have hex_gt : ∃ m : ℕ, k ≤ σ m := ⟨k, hσ_mono.id_le k⟩
      let m := Nat.find hex_gt
      have hm_ge : k ≤ σ m := Nat.find_spec hex_gt
      have hm_ne0 : m ≠ 0 := by
        intro hm0; have := hm0 ▸ hm_ge; omega
      have hm_prev : σ (m - 1) < k := by
        have hlt_m : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne0) zero_lt_one
        exact not_le.1 (Nat.find_min hex_gt hlt_m)
      refine ⟨m, hm_ge, ?_⟩
      have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)
      have hm_ge' : k ≤ σ ((m - 1) + 1) := hm_eq.symm ▸ hm_ge
      have hself : x (σ ((m - 1) + 1)) = x (σ (m - 1) + 1) :=
        hx_between (m - 1) (σ ((m - 1) + 1))
          (by have := hσ_mono (Nat.lt_succ_self (m - 1)); omega) le_rfl
      dsimp only [x']
      exact (hx_between (m - 1) k hm_prev hm_ge').trans
        (hself.symm.trans (congrArg (fun idx ↦ x (σ idx)) hm_eq))
  have hclust_iff : ∀ z : E, MapClusterPt z atTop x ↔ MapClusterPt z atTop x' := by
    intro z
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz.of_comp hσ_mono.tendsto_atTop⟩
    rw [mapClusterPt_iff_frequently] at hz ⊢
    intro U hU
    have hzU := hz U hU
    rw [Filter.frequently_atTop] at hzU ⊢
    intro M
    obtain ⟨k, hk_ge, hxk⟩ := hzU (σ M)
    obtain ⟨m, hm_ge, hxm⟩ := hx_in_x' k
    exact ⟨m, hσ_mono.le_iff_le.1 (hk_ge.trans hm_ge), hxm ▸ hxk⟩
  obtain ⟨⟨vStar, hv'_lim, hv'_clust⟩, hstat'⟩ :=
    bolte_pauwels_definable_descent_pos D hφ_lip hφ_def hJ hJ_def hstep'
      (fun m ↦ hp (σ m)) hσ_pos hα'_sum (hα_sq.comp_injective hσ_mono.injective)
      (fun m ↦ hx_bd (σ m))
  have hv_lim : Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hv'_lim ε hε
    refine ⟨σ M, fun k hk ↦ ?_⟩
    obtain ⟨m, hm_ge, hxm⟩ := hx_in_x' k
    rw [hxm]
    exact hM m (hσ_mono.le_iff_le.1 (hk.trans hm_ge))
  refine ⟨⟨hclust_ne, hclust_comp⟩, ⟨vStar, hv_lim, fun xStar hxStar ↦ ?_⟩,
    fun xStar hxStar ↦ hstat' xStar ((hclust_iff xStar).1 hxStar)⟩
  exact hv'_clust xStar ((hclust_iff xStar).1 hxStar)

/-- Coordinate-space corollary of `Optimization.bolte_pauwels_definable_descent` on `Fin n → ℝ`. -/
theorem bolte_pauwels_definable_descent_pi {n : ℕ} (D : Real.OMinimalStructure)
    {φ : (Fin n → ℝ) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ φ)
    {J : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hJ : IsConservativeGradient (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x.ofLp)
      (fun x ↦ WithLp.toLp 2 '' J x.ofLp))
    (hJ_def : IsDefinableSetValuedMap D J)
    {x p : ℕ → (Fin n → ℝ)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R) :
    ({xStar : Fin n → ℝ | MapClusterPt xStar atTop x}.Nonempty ∧
      IsCompact {xStar : Fin n → ℝ | MapClusterPt xStar atTop x}) ∧
    (∃ vStar : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) ∧
      ∀ xStar, MapClusterPt xStar atTop x → φ xStar = vStar) ∧
    (∀ xStar, MapClusterPt xStar atTop x →
      (0 : Fin n → ℝ) ∈ convexHull ℝ (J xStar)) := by
  let ee := EuclideanSpace.equiv (Fin n) ℝ
  let φE : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ z.ofLp
  let JE : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ WithLp.toLp 2 '' J z.ofLp
  let xE : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (x k)
  let pE : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (p k)
  have hφE_lip : LocallyLipschitz φE :=
    hφ_lip.comp ee.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have hJE_def : IsDefinableSetValuedMapEucl D JE :=
    isDefinableSetValuedMapEucl_toLp_image_iff.2 hJ_def
  have hstepE : ∀ k, xE (k + 1) = xE k - α k • pE k := fun k ↦ by
    ext i; exact congr_fun (hstep k) i
  have hxE_bd : ∀ k, ‖xE k‖ ≤ Real.sqrt n * max R 0 := fun k ↦ by
    rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ i : Fin n, ‖x k i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin n, (max R 0) ^ 2) := Real.sqrt_le_sqrt <|
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm (x k) i).trans ((hx_bd k).trans (le_max_left R 0))) 2
      _ = Real.sqrt n * max R 0 := by
          simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right R 0)]
  obtain ⟨⟨hclustE_ne, hclustE_comp⟩, ⟨vStar, hv_lim, hv_clust⟩, hstatE⟩ :=
    bolte_pauwels_definable_descent D hφE_lip hφ_def hJ hJE_def hstepE
      (fun k ↦ ⟨p k, hp k, rfl⟩) hα_nn hα_sum hα_sq hxE_bd
  have hclust_eq : {xStar : Fin n → ℝ | MapClusterPt xStar atTop x} =
      ee '' {zStar : EuclideanSpace ℝ (Fin n) | MapClusterPt zStar atTop xE} := by
    ext xStar
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hx ↦ ⟨ee.symm xStar, ?_, ee.apply_symm_apply xStar⟩, ?_⟩
    · exact hx.continuousAt_comp ee.symm.continuous.continuousAt
    · rintro ⟨zStar, hz, rfl⟩
      exact hz.continuousAt_comp ee.continuous.continuousAt
  refine ⟨⟨?_, ?_⟩, ⟨vStar, hv_lim, fun xStar hxStar ↦ ?_⟩, fun xStar hxStar ↦ ?_⟩
  · rw [hclust_eq]; exact hclustE_ne.image ee
  · rw [hclust_eq]; exact hclustE_comp.image ee.continuous
  · exact hv_clust (ee.symm xStar) (hxStar.continuousAt_comp ee.symm.continuous.continuousAt)
  · have h0 := hstatE (ee.symm xStar) (hxStar.continuousAt_comp ee.symm.continuous.continuousAt)
    have himg : ee.toLinearMap '' JE (ee.symm xStar) = J xStar := by
      ext v
      simp only [JE, mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    rw [← himg, ← ee.toLinearMap.image_convexHull]
    exact ⟨0, h0, map_zero ee.toLinearMap⟩

end BoltePauwelsDescent

/-! ### Specializations of Bolte–Pauwels Definable Descent -/

section DescentSpecializations

/-- **Convex-valued conservative gradient specialization**: when `J x` is convex for every `x`,
every cluster point `x^*` satisfies `0 ∈ J x^*`. -/
theorem bolte_pauwels_definable_descent_of_convex {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    (hJ_conv : ∀ y, Convex ℝ (J y))
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R) :
    ∀ xStar, MapClusterPt xStar atTop x → (0 : EuclideanSpace ℝ (Fin n)) ∈ J xStar := by
  intro xStar hxStar
  have hstat := (bolte_pauwels_definable_descent D hφ_lip hφ_def hJ hJ_def hstep hp
    hα_nn hα_sum hα_sq hx_bd).2.2 xStar hxStar
  rwa [(hJ_conv xStar).convexHull_eq] at hstat

/-- **Convergent-iterate specialization**: if `(x_k)` converges to `x^*`, then `φ(x_k) → φ(x^*)`
and `0 ∈ convexHull ℝ (J x^*)`. -/
theorem bolte_pauwels_definable_descent_of_tendsto {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_lim : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ φ (x k)) atTop (𝓝 (φ xStar)) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J xStar) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lim.eventually (Metric.ball_mem_nhds xStar zero_lt_one))
  let R : ℝ := (‖xStar‖ + 1) + ∑ k ∈ Finset.range (N + 1), ‖x k‖
  have hx_bd : ∀ k, ‖x k‖ ≤ R := fun k ↦ by
    by_cases hk : N ≤ k
    · have h1 := Metric.mem_ball.1 (hN k hk)
      have h2 : ‖x k‖ ≤ ‖xStar‖ + 1 := by
        calc
          ‖x k‖ ≤ ‖xStar‖ + ‖x k - xStar‖ := norm_le_insert' (x k) xStar
          _ ≤ ‖xStar‖ + 1 := by rw [← dist_eq_norm]; linarith
      linarith [Finset.sum_nonneg (s := Finset.range (N + 1)) (f := fun j ↦ ‖x j‖)
        (fun _ _ ↦ norm_nonneg _)]
    · push Not at hk
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
      have hle := Finset.single_le_sum (f := fun j ↦ ‖x j‖) (fun _ _ ↦ norm_nonneg _) hmem
      linarith [norm_nonneg xStar]
  obtain ⟨_, ⟨vStar, hv_lim, hv_clust⟩, hstat⟩ :=
    bolte_pauwels_definable_descent D hφ_lip hφ_def hJ hJ_def hstep hp hα_nn hα_sum hα_sq hx_bd
  have hclust : MapClusterPt xStar atTop x := hx_lim.mapClusterPt
  exact ⟨(hv_clust xStar hclust) ▸ hv_lim, hstat xStar hclust⟩

/-- **Isolated critical point specialization**: if `x^*` is a cluster point of `(x_k)` that is
isolated in `{y | 0 ∈ convexHull ℝ (J y)}`, then `x_k → x^*` and `φ(x_k) → φ(x^*)`. -/
theorem bolte_pauwels_definable_descent_of_isolated {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hclust : MapClusterPt xStar atTop x)
    {r : ℝ} (hr : 0 < r)
    (hiso : {y : EuclideanSpace ℝ (Fin n) |
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J y)} ∩ Metric.closedBall xStar r = {xStar}) :
    Tendsto x atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ φ (x k)) atTop (𝓝 (φ xStar)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨M, _, hJ_ball_bd⟩ := exists_bound_on_compact_of_isConservativeGradient hJ hK
  have hstat := (bolte_pauwels_definable_descent D hφ_lip hφ_def hJ hJ_def hstep hp
    hα_nn hα_sum hα_sq hx_bd).2.2
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hsq := hα_sq.tendsto_atTop_zero
    refine squeeze_zero (fun k ↦ hα_nn k) (fun k ↦ ?_) (by simpa using hsq.sqrt)
    rw [Real.sqrt_sq (hα_nn k)]
  have hstep_lim : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using hα_lim.const_mul M)
    rw [dist_eq_norm, hstep k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hα_nn k), mul_comm (α k)]
    refine mul_le_mul_of_nonneg_right ?_ (hα_nn k)
    exact hJ_ball_bd (x k) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd k)
      (p k) (hp k)
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := min ε (r / 2)
    have hε' : 0 < ε' := lt_min hε (half_pos hr)
    let A : Set E := K ∩ {y : E | ε' ≤ dist y xStar ∧ dist y xStar ≤ r}
    have hA_comp : IsCompact A := by
      have hcl : IsClosed {y : E | ε' ≤ dist y xStar ∧ dist y xStar ≤ r} :=
        (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
          (isClosed_le (continuous_id.dist continuous_const) continuous_const)
      exact hK.inter_right hcl
    have hA_fin : {k : ℕ | x k ∈ A}.Finite := by
      by_contra hinf
      have hinf' : (Set.ofPred (fun k : ℕ ↦ x k ∈ A)).Infinite := hinf
      let ψ : ℕ → ℕ := Nat.nth (fun k ↦ x k ∈ A)
      have hψ_mono : StrictMono ψ := Nat.nth_strictMono hinf'
      have hψ_mem : ∀ m, x (ψ m) ∈ A := Nat.nth_mem_of_infinite hinf'
      obtain ⟨y, hyA, ψ', hψ', hy_lim⟩ := hA_comp.tendsto_subseq hψ_mem
      have hy_clust : MapClusterPt y atTop x :=
        hy_lim.mapClusterPt.of_comp (hψ_mono.comp hψ').tendsto_atTop
      have hy_in : y ∈ {z : E | (0 : E) ∈ convexHull ℝ (J z)} ∩ Metric.closedBall xStar r :=
        ⟨hstat y hy_clust, Metric.mem_closedBall.2 hyA.2.2⟩
      rw [hiso, mem_singleton_iff] at hy_in
      have hy_dist : ε' ≤ dist y xStar := hyA.2.1
      rw [hy_in, dist_self] at hy_dist
      linarith
    let K₁ : ℕ := if hne : hA_fin.toFinset.Nonempty then hA_fin.toFinset.max' hne + 1 else 0
    have hK₁ : ∀ k ≥ K₁, x k ∉ A := by
      intro k hk hxkA
      have hk_mem : k ∈ hA_fin.toFinset := hA_fin.mem_toFinset.2 hxkA
      have hne : hA_fin.toFinset.Nonempty := ⟨k, hk_mem⟩
      have hle_max : k ≤ hA_fin.toFinset.max' hne := Finset.le_max' _ k hk_mem
      dsimp only [K₁] at hk
      rw [dite_eq_left hne] at hk
      omega
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
      (hstep_lim.eventually (Iio_mem_nhds (by linarith [min_le_right ε (r / 2)] : 0 < r - ε')))
    have hfreq : ∃ᶠ k in atTop, x k ∈ Metric.ball xStar ε' :=
      mapClusterPt_iff_frequently.1 hclust (Metric.ball xStar ε') (Metric.ball_mem_nhds xStar hε')
    obtain ⟨k₀, hk₀_ge, hk₀_ball⟩ := Filter.frequently_atTop.1 hfreq (max K₁ K₂)
    have htrap : ∀ d : ℕ, dist (x (k₀ + d)) xStar < ε' := by
      intro d
      induction d with
      | zero => simpa using Metric.mem_ball.1 hk₀_ball
      | succ d ih =>
        have hstep_d : dist (x (k₀ + d + 1)) (x (k₀ + d)) < r - ε' :=
          hK₂ (k₀ + d) (by omega)
        have hlt_r : dist (x (k₀ + d + 1)) xStar < r := by
          calc
            dist (x (k₀ + d + 1)) xStar
              ≤ dist (x (k₀ + d + 1)) (x (k₀ + d)) + dist (x (k₀ + d)) xStar :=
                dist_triangle _ _ _
            _ < (r - ε') + ε' := add_lt_add hstep_d ih
            _ = r := sub_add_cancel r ε'
        have hnotA : x (k₀ + d + 1) ∉ A := hK₁ (k₀ + d + 1) (by omega)
        by_contra hge
        push Not at hge
        apply hnotA
        refine ⟨?_, hge, hlt_r.le⟩
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd (k₀ + d + 1)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (htrap d).trans_le (min_le_left ε (r / 2))
  exact ⟨hx_lim, (hφ_lip.continuous.tendsto xStar).comp hx_lim⟩

/-- **All critical points isolated specialization**: if every conservative critical point of `J`
is isolated in `{y | 0 ∈ convexHull ℝ (J y)}`, then `(x_k)` converges to a critical point `x^*`. -/
theorem bolte_pauwels_definable_descent_of_all_isolated {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {R : ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hx_bd : ∀ k, ‖x k‖ ≤ R)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin n),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J y) →
        ∃ r > 0, {z : EuclideanSpace ℝ (Fin n) |
          (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J z)} ∩ Metric.closedBall y r = {y}) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 xStar) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J xStar) := by
  obtain ⟨⟨⟨xStar, hclust⟩, _⟩, _, hstat⟩ :=
    bolte_pauwels_definable_descent D hφ_lip hφ_def hJ hJ_def hstep hp hα_nn hα_sum hα_sq hx_bd
  have hxStar_crit := hstat xStar hclust
  obtain ⟨r, hr, hr_eq⟩ := hiso xStar hxStar_crit
  exact ⟨xStar, (bolte_pauwels_definable_descent_of_isolated D hφ_lip hφ_def hJ hJ_def
    hstep hp hα_nn hα_sum hα_sq hx_bd hclust hr hr_eq).1, hxStar_crit⟩

/-- Square-summability of polynomial step-size schedules `α_k = c (k + 1)^{-ζ}` for `ζ > 1/2`. -/
theorem summable_poly_stepsize_sq {c ζ : ℝ} (hζ : 1 / 2 < ζ) :
    Summable (fun k : ℕ ↦ (c * ((k : ℝ) + 1) ^ (-ζ)) ^ 2) := by
  have hexp : -(2 * ζ) < -1 := by linarith
  have hbase : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(2 * ζ))) := Real.summable_nat_rpow.2 hexp
  have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 * ζ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  have hrew : (fun k : ℕ ↦ (c * ((k : ℝ) + 1) ^ (-ζ)) ^ 2) =
      fun k : ℕ ↦ c ^ 2 * ((k : ℝ) + 1) ^ (-(2 * ζ)) := by
    ext k
    rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-ζ)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    ring_nf
  rw [hrew]
  exact hshift.mul_left (c ^ 2)

/-- Non-summability of polynomial step-size schedules `α_k = c (k + 1)^{-ζ}` for `c > 0` and
`ζ ≤ 1`. -/
theorem not_summable_poly_stepsize {c ζ : ℝ} (hc : 0 < c) (hζ : ζ ≤ 1) :
    ¬ Summable (fun k : ℕ ↦ c * ((k : ℝ) + 1) ^ (-ζ)) := by
  intro hsum
  have hmul : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-ζ)) := by
    simpa [hc.ne'] using hsum.mul_left c⁻¹
  have hmul' : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)) ^ (-ζ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hmul
  have hshift : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-ζ)) := (summable_nat_add_iff 1).1 hmul'
  have hlt := Real.summable_nat_rpow.1 hshift
  linarith

/-- **Polynomial step-size schedule specialization**: for `c > 0` and `ζ ∈ (1/2, 1]`, the step-size
rule `α_k = c (k + 1)^{-ζ}` satisfies all Bolte–Pauwels step-size conditions and yields full
convergence of objective values and cluster-point stationarity. -/
theorem bolte_pauwels_definable_descent_poly_stepsize {n : ℕ} (D : Real.OMinimalStructure)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LocallyLipschitz φ)
    (hφ_def : D.IsDefinableFun Set.univ (fun x ↦ φ (WithLp.toLp 2 x)))
    {J : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hJ : IsConservativeGradient φ J)
    (hJ_def : IsDefinableSetValuedMapEucl D J)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)} {c ζ R : ℝ}
    (hc : 0 < c) (hζ : ζ ∈ Ioc (1 / 2 : ℝ) 1)
    (hstep : ∀ k, x (k + 1) = x k - (c * ((k : ℝ) + 1) ^ (-ζ)) • p k)
    (hp : ∀ k, p k ∈ J (x k))
    (hx_bd : ∀ k, ‖x k‖ ≤ R) :
    ({xStar : EuclideanSpace ℝ (Fin n) | MapClusterPt xStar atTop x}.Nonempty ∧
      IsCompact {xStar : EuclideanSpace ℝ (Fin n) | MapClusterPt xStar atTop x}) ∧
    (∃ vStar : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 vStar) ∧
      ∀ xStar, MapClusterPt xStar atTop x → φ xStar = vStar) ∧
    (∀ xStar, MapClusterPt xStar atTop x →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (J xStar)) :=
  bolte_pauwels_definable_descent D hφ_lip hφ_def hJ hJ_def hstep hp
    (fun k ↦ mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
    (not_summable_poly_stepsize hc hζ.2)
    (summable_poly_stepsize_sq hζ.1)
    hx_bd

end DescentSpecializations

end Optimization
