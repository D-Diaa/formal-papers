module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal Cone Polarity, Intersection Rules, and Affine Fibers

This module develops conic polarity in real inner product spaces (building on
`Optimization.polarCone`), Bouligand–Fréchet tangent-normal duality, finite union and affine-fiber
normal cone formulas, and the finite-dimensional Mordukhovich / Rockafellar–Wets normal cone
intersection rule:

1. **Polar cone calculus and closed cone sums**: elementary identities (`polarCone_empty`,
   `polarCone_singleton_zero`, `polarCone_univ`), union and Minkowski-sum polarity, subspace
   orthogonal-complement identity `polarCone_submodule`, intersection polarity
   `polarCone_inter_eq_closure_add`, finite-dimensional closedness of positively homogeneous
   cone sums under `C₁ ∩ -C₂ ⊆ {0}`, and unconditional subspace orthogonal intersection formulas.
2. **Bouligand–Fréchet polarity and finite unions**: forward contingent polarity in arbitrary real
   inner product spaces, exact finite-dimensional polarity
   `innerFrechetNormalCone_eq_optimizationPolarCone_posTangentConeAt`, and finite-indexed union
   formulas for `posTangentConeAt` and `innerFrechetNormalCone`.
3. **Translation invariance and affine fiber cones**: translation invariance of primal Fréchet and
   limiting normal cones, and exact tangent, Fréchet normal, and limiting normal cones (plus normal
   regularity) of affine fibers `{y | A y = b}` for continuous linear maps and finite-dimensional
   linear maps (including identification with `LinearMap.range (LinearMap.adjoint A)`).
4. **Normal cone intersection rule**: Hilbert-space Riesz characterization of `IsNormallyRegularAt`,
   unconditional Fréchet normal sum inclusion `innerFrechetNormalCone_add_subset_inter`, the
   finite-dimensional intersection rule `innerLimitingNormalCone_inter_subset_add` under
   `innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}`, and exact intersection and
   normal-regularity corollaries under normal regularity.
5. **Sharpness and non-vacuity witnesses**: 3D closed convex cones with non-closed polar sum, a 2D
   parabola-epigraph vs half-plane failure when the qualification condition fails, and a 2D curved
   non-polyhedral positive witness satisfying all hypotheses.

## Main declarations

- `VariationalAnalysis.polarCone_empty`, `VariationalAnalysis.polarCone_singleton_zero`,
  `VariationalAnalysis.polarCone_univ`, `VariationalAnalysis.polarCone_union`,
  `VariationalAnalysis.polarCone_biUnion`, `VariationalAnalysis.polarCone_add`,
  `VariationalAnalysis.polarCone_submodule`, `VariationalAnalysis.polarCone_inter_eq_closure_add`,
  `VariationalAnalysis.isClosed_add_of_isClosed_cone_of_inter_neg_subset_zero`,
  `VariationalAnalysis.polarCone_inter_eq_add_of_inter_neg_subset_zero`,
  `VariationalAnalysis.orthogonal_inf_eq_sup`,
  `VariationalAnalysis.polarCone_inter_submodule_eq_add`.
- `VariationalAnalysis.innerFrechetNormalCone_subset_optimizationPolarCone_posTangentConeAt`,
  `VariationalAnalysis.innerFrechetNormalCone_eq_optimizationPolarCone_posTangentConeAt`,
  `VariationalAnalysis.posTangentConeAt_biUnion_finset`,
  `VariationalAnalysis.innerFrechetNormalCone_biUnion_finset`,
  `VariationalAnalysis.innerFrechetNormalCone_union`.
- `VariationalAnalysis.innerLimitingNormalCone_translate`,
  `VariationalAnalysis.posTangentConeAt_setOf_clm_eq`,
  `VariationalAnalysis.innerFrechetNormalCone_setOf_clm_eq`,
  `VariationalAnalysis.innerLimitingNormalCone_setOf_clm_eq`,
  `VariationalAnalysis.isNormallyRegularAt_setOf_clm_eq`,
  `VariationalAnalysis.posTangentConeAt_setOf_linearMap_eq`,
  `VariationalAnalysis.innerFrechetNormalCone_setOf_linearMap_eq_ker_orthogonal`,
  `VariationalAnalysis.innerFrechetNormalCone_setOf_linearMap_eq_range_adjoint`,
  `VariationalAnalysis.innerLimitingNormalCone_setOf_linearMap_eq_ker_orthogonal`,
  `VariationalAnalysis.innerLimitingNormalCone_setOf_linearMap_eq_range_adjoint`,
  `VariationalAnalysis.isNormallyRegularAt_setOf_linearMap_eq`.
- `VariationalAnalysis.isNormallyRegularAt_iff_innerLimitingNormalCone_eq`,
  `VariationalAnalysis.innerFrechetNormalCone_add_subset_inter`,
  `VariationalAnalysis.innerLimitingNormalCone_inter_subset_add`,
  `VariationalAnalysis.isNormallyRegularAt_inter_of_inter_neg_subset_zero`,
  `VariationalAnalysis.innerLimitingNormalCone_inter_eq_add_of_isNormallyRegularAt`,
  `VariationalAnalysis.innerFrechetNormalCone_inter_eq_add_of_isNormallyRegularAt`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology InnerProductSpace RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Polar Cone Calculus, Hilbert Bipolarity, and Closed Cone Sums -/

section PolarCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polar cone of the empty set is `Set.univ`. -/
@[simp]
theorem polarCone_empty : Optimization.polarCone (∅ : Set E) = Set.univ := by ext v; simp

/-- The polar cone of `{0}` is `Set.univ`. -/
@[simp]
theorem polarCone_singleton_zero : Optimization.polarCone ({0} : Set E) = Set.univ := by ext v; simp

/-- The polar cone of `Set.univ` is `{0}`. -/
@[simp]
theorem polarCone_univ : Optimization.polarCone (Set.univ : Set E) = {0} := by
  ext v
  simp only [Optimization.mem_polarCone_iff, mem_univ, forall_const, mem_singleton_iff]
  exact ⟨fun h ↦ inner_self_eq_zero.1 (le_antisymm (h v) real_inner_self_nonneg),
    by rintro rfl w; simp⟩

/-- The polar cone of a binary union is the intersection of the polar cones. -/
theorem polarCone_union (K₁ K₂ : Set E) :
    Optimization.polarCone (K₁ ∪ K₂) = Optimization.polarCone K₁ ∩ Optimization.polarCone K₂ := by
  ext v; simp only [Optimization.mem_polarCone_iff, mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ h w (Or.inl hw), fun w hw ↦ h w (Or.inr hw)⟩,
    fun ⟨h₁, h₂⟩ w hw ↦ hw.elim (h₁ w) (h₂ w)⟩

/-- The polar cone of a bounded indexed union is the bounded intersection of polars. -/
theorem polarCone_biUnion {ι : Type*} {p : ι → Prop} (K : ι → Set E) :
    Optimization.polarCone (⋃ i, ⋃ (_ : p i), K i) =
      ⋂ i, ⋂ (_ : p i), Optimization.polarCone (K i) := by
  ext v; simp only [Optimization.mem_polarCone_iff, mem_iUnion, mem_iInter, forall_exists_index]
  exact ⟨fun h i hi w hw ↦ h w i hi hw, fun h w i hi hw ↦ h i hi w hw⟩

/-- When `0 ∈ K₁` and `0 ∈ K₂`,
`Optimization.polarCone (K₁ + K₂) = Optimization.polarCone K₁ ∩ Optimization.polarCone K₂`. -/
theorem polarCone_add {K₁ K₂ : Set E} (h₁ : (0 : E) ∈ K₁) (h₂ : (0 : E) ∈ K₂) :
    Optimization.polarCone (K₁ + K₂) =
      Optimization.polarCone K₁ ∩ Optimization.polarCone K₂ := by
  refine Subset.antisymm (subset_inter (fun v hv w hw ↦ ?_) (fun v hv w hw ↦ ?_))
    fun v ⟨hv₁, hv₂⟩ w hw ↦ ?_
  · simpa using hv (w + 0) (add_mem_add hw h₂)
  · simpa using hv (0 + w) (add_mem_add h₁ hw)
  · rcases Set.mem_add.1 hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [inner_add_right]; exact add_nonpos (hv₁ w₁ hw₁) (hv₂ w₂ hw₂)

/-- For any real linear subspace `W : Submodule ℝ E`, `Optimization.polarCone W = Wᗮ`. -/
@[simp]
theorem polarCone_submodule (W : Submodule ℝ E) :
    Optimization.polarCone (W : Set E) = (Wᗮ : Set E) := by
  ext v; simp only [Optimization.mem_polarCone_iff, SetLike.mem_coe, Submodule.mem_orthogonal']
  refine ⟨fun h w hw ↦ le_antisymm (h w hw) ?_, fun h w hw ↦ (h w hw).le⟩
  have hneg := h (-w) (W.neg_mem hw); rw [inner_neg_right] at hneg; linarith

/-- Polar of an intersection in a complete real inner product space: for closed convex cones `K₁`
and `K₂` containing `0`, `Optimization.polarCone (K₁ ∩ K₂)` equals
`closure (Optimization.polarCone K₁ + Optimization.polarCone K₂)`. -/
theorem polarCone_inter_eq_closure_add [CompleteSpace E] {K₁ K₂ : Set E}
    (h0₁ : (0 : E) ∈ K₁) (hclosed₁ : IsClosed K₁) (hconv₁ : Convex ℝ K₁)
    (hcone₁ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₁, c • x ∈ K₁)
    (h0₂ : (0 : E) ∈ K₂) (hclosed₂ : IsClosed K₂) (hconv₂ : Convex ℝ K₂)
    (hcone₂ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₂, c • x ∈ K₂) :
    Optimization.polarCone (K₁ ∩ K₂) =
      closure (Optimization.polarCone K₁ + Optimization.polarCone K₂) := by
  let S : Set E := closure (Optimization.polarCone K₁ + Optimization.polarCone K₂)
  have hS0 : (0 : E) ∈ S := subset_closure (by
    simpa using add_mem_add (Optimization.zero_mem_polarCone K₁)
      (Optimization.zero_mem_polarCone K₂))
  have hSconv : Convex ℝ S :=
    ((Optimization.convex_polarCone K₁).add (Optimization.convex_polarCone K₂)).closure
  have hScone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ S, c • x ∈ S := fun c hc ↦ by
    refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const_smul c))
    intro x hx; rcases Set.mem_add.1 hx with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    change c • (u₁ + u₂) ∈ S; rw [smul_add]
    exact subset_closure (add_mem_add
      (Optimization.smul_mem_polarCone hc hu₁) (Optimization.smul_mem_polarCone hc hu₂))
  have hpolarS : Optimization.polarCone S = K₁ ∩ K₂ := by
    dsimp [S]
    rw [Optimization.polarCone_closure,
      polarCone_add (Optimization.zero_mem_polarCone K₁) (Optimization.zero_mem_polarCone K₂),
      Optimization.polarCone_polarCone ⟨0, h0₁⟩ hclosed₁ hconv₁ hcone₁,
      Optimization.polarCone_polarCone ⟨0, h0₂⟩ hclosed₂ hconv₂ hcone₂]
  rw [← hpolarS]
  exact Optimization.polarCone_polarCone ⟨0, hS0⟩ isClosed_closure hSconv hScone

/-- When `Optimization.polarCone K₁ + Optimization.polarCone K₂` is closed in a complete real inner
product space,
`Optimization.polarCone (K₁ ∩ K₂) = Optimization.polarCone K₁ + Optimization.polarCone K₂`. -/
theorem polarCone_inter_eq_add_of_isClosed [CompleteSpace E] {K₁ K₂ : Set E}
    (h0₁ : (0 : E) ∈ K₁) (hclosed₁ : IsClosed K₁) (hconv₁ : Convex ℝ K₁)
    (hcone₁ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₁, c • x ∈ K₁)
    (h0₂ : (0 : E) ∈ K₂) (hclosed₂ : IsClosed K₂) (hconv₂ : Convex ℝ K₂)
    (hcone₂ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₂, c • x ∈ K₂)
    (hsum : IsClosed (Optimization.polarCone K₁ + Optimization.polarCone K₂)) :
    Optimization.polarCone (K₁ ∩ K₂) = Optimization.polarCone K₁ + Optimization.polarCone K₂ := by
  rw [polarCone_inter_eq_closure_add h0₁ hclosed₁ hconv₁ hcone₁ h0₂ hclosed₂ hconv₂ hcone₂,
    hsum.closure_eq]

end PolarCone

section FiniteDimCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bolzano–Weierstrass / asymptotic-rescaling dichotomy for sums `u₁ k + u₂ k → v` in finite
dimensions. -/
private lemma subseq_tendsto_or_rescaled_tendsto_zero {u₁ u₂ : ℕ → E} {v : E}
    (hsum : Tendsto (fun k ↦ u₁ k + u₂ k) atTop (𝓝 v)) :
    (∃ (ψ : ℕ → ℕ) (v₁ v₂ : E), StrictMono ψ ∧
      Tendsto (u₁ ∘ ψ) atTop (𝓝 v₁) ∧ Tendsto (u₂ ∘ ψ) atTop (𝓝 v₂) ∧ v = v₁ + v₂) ∨
    (∃ (N : ℕ) (ψ : ℕ → ℕ) (d₁ d₂ : E), StrictMono ψ ∧
      (∀ k, 1 ≤ ‖u₁ (k + N)‖ + ‖u₂ (k + N)‖) ∧
      Tendsto (fun j ↦ (‖u₁ (ψ j + N)‖ + ‖u₂ (ψ j + N)‖)⁻¹ • u₁ (ψ j + N)) atTop (𝓝 d₁) ∧
      Tendsto (fun j ↦ (‖u₁ (ψ j + N)‖ + ‖u₂ (ψ j + N)‖)⁻¹ • u₂ (ψ j + N)) atTop (𝓝 d₂) ∧
      ‖d₁‖ + ‖d₂‖ = 1 ∧ d₁ + d₂ = 0) := by
  let r : ℕ → ℝ := fun k ↦ ‖u₁ k‖ + ‖u₂ k‖
  by_cases hr : Tendsto r atTop atTop
  · right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
    have hr_pos : ∀ k, 0 < r (k + N) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN (k + N) (Nat.le_add_left N k))
    let q : ℕ → E × E := fun k ↦ ((r (k + N))⁻¹ • u₁ (k + N), (r (k + N))⁻¹ • u₂ (k + N))
    have hq_norm : ∀ k, ‖(q k).1‖ + ‖(q k).2‖ = 1 := fun k ↦ by
      simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hr_pos k).le), ← mul_add]
      exact inv_mul_cancel₀ (hr_pos k).ne'
    have hq_ball : ∀ k, q k ∈ Metric.closedBall (0 : E × E) 1 := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by linarith [hq_norm k, norm_nonneg (q k).2])
        (by linarith [hq_norm k, norm_nonneg (q k).1])
    obtain ⟨d, _, ψ, hψ, hd⟩ := (isCompact_closedBall (0 : E × E) 1).tendsto_subseq hq_ball
    have hd₁ : Tendsto (fun j ↦ (q (ψ j)).1) atTop (𝓝 d.1) := (continuous_fst.tendsto d).comp hd
    have hd₂ : Tendsto (fun j ↦ (q (ψ j)).2) atTop (𝓝 d.2) := (continuous_snd.tendsto d).comp hd
    have hnorm1 : ‖d.1‖ + ‖d.2‖ = 1 :=
      tendsto_nhds_unique (hd₁.norm.add hd₂.norm)
        (tendsto_const_nhds.congr fun j ↦ (hq_norm (ψ j)).symm)
    have hrinv : Tendsto (fun j ↦ (r (ψ j + N))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp ((hr.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop)
    have hzero : Tendsto (fun j ↦ (q (ψ j)).1 + (q (ψ j)).2) atTop (𝓝 (0 : E)) := by
      have hsmul := hrinv.smul ((hsum.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop)
      rw [zero_smul] at hsmul
      exact hsmul.congr fun j ↦ smul_add _ _ _
    exact ⟨N, ψ, d.1, d.2, hψ, fun k ↦ hN (k + N) (Nat.le_add_left N k),
      hd₁, hd₂, hnorm1, tendsto_nhds_unique (hd₁.add hd₂) hzero⟩
  · left
    rw [Filter.tendsto_atTop] at hr; push Not at hr; rcases hr with ⟨B, hB⟩
    let R : ℝ := max B 0
    have hfreq : ∃ᶠ k in atTop, (u₁ k, u₂ k) ∈ Metric.closedBall (0 : E × E) R :=
      hB.mono fun k hk ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        have hle : ‖u₁ k‖ + ‖u₂ k‖ ≤ R := hk.le.trans (le_max_left B 0)
        exact max_le (by linarith [norm_nonneg (u₂ k)]) (by linarith [norm_nonneg (u₁ k)])
    obtain ⟨p, _, ψ, hψ, hp⟩ := (isCompact_closedBall (0 : E × E) R).tendsto_subseq' hfreq
    have hp₁ : Tendsto (u₁ ∘ ψ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
    have hp₂ : Tendsto (u₂ ∘ ψ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
    exact ⟨ψ, p.1, p.2, hψ, hp₁, hp₂,
      tendsto_nhds_unique (hsum.comp hψ.tendsto_atTop) (hp₁.add hp₂)⟩

/-- In a finite-dimensional real normed space, the Minkowski sum `C₁ + C₂` of two closed positively
homogeneous subsets satisfying `C₁ ∩ -C₂ ⊆ {0}` is closed. -/
theorem isClosed_add_of_isClosed_cone_of_inter_neg_subset_zero {C₁ C₂ : Set E}
    (hcl₁ : IsClosed C₁) (hcone₁ : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ C₁, t • v ∈ C₁)
    (hcl₂ : IsClosed C₂) (hcone₂ : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ C₂, t • v ∈ C₂)
    (hbq : C₁ ∩ -C₂ ⊆ {0}) :
    IsClosed (C₁ + C₂) := by
  rw [← isSeqClosed_iff_isClosed]; intro z w hz hlim
  choose u₁ hu₁ u₂ hu₂ hsum_eq using fun k ↦ Set.mem_add.1 (hz k)
  rcases subseq_tendsto_or_rescaled_tendsto_zero (hlim.congr fun k ↦ (hsum_eq k).symm) with
    ⟨ψ, v₁, v₂, _, hv₁, hv₂, rfl⟩ | ⟨N, ψ, d₁, d₂, _, hr, hd₁, hd₂, hnorm1, hd_sum⟩
  · exact add_mem_add (hcl₁.mem_of_tendsto hv₁ (Eventually.of_forall fun j ↦ hu₁ (ψ j)))
      (hcl₂.mem_of_tendsto hv₂ (Eventually.of_forall fun j ↦ hu₂ (ψ j)))
  · have hd₁_mem : d₁ ∈ C₁ := hcl₁.mem_of_tendsto hd₁ (Eventually.of_forall fun j ↦
      hcone₁ _ (inv_nonneg.2 (zero_le_one.trans (hr (ψ j)))) _ (hu₁ (ψ j + N)))
    have hd₂_mem : d₂ ∈ C₂ := hcl₂.mem_of_tendsto hd₂ (Eventually.of_forall fun j ↦
      hcone₂ _ (inv_nonneg.2 (zero_le_one.trans (hr (ψ j)))) _ (hu₂ (ψ j + N)))
    have hd₁_neg : d₁ ∈ -C₂ := by
      rw [Set.mem_neg, neg_eq_iff_add_eq_zero.2 hd_sum]; exact hd₂_mem
    have hd₁_zero : d₁ = 0 := mem_singleton_iff.1 (hbq ⟨hd₁_mem, hd₁_neg⟩)
    rw [hd₁_zero, zero_add] at hd_sum
    rw [hd₁_zero, hd_sum, norm_zero, add_zero] at hnorm1
    exact absurd hnorm1 zero_ne_one

end FiniteDimCones

section FiniteDimPolarCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact polar of an intersection in finite dimensions under
`Optimization.polarCone K₁ ∩ -Optimization.polarCone K₂ ⊆ {0}`. -/
theorem polarCone_inter_eq_add_of_inter_neg_subset_zero {K₁ K₂ : Set E}
    (h0₁ : (0 : E) ∈ K₁) (hclosed₁ : IsClosed K₁) (hconv₁ : Convex ℝ K₁)
    (hcone₁ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₁, c • x ∈ K₁)
    (h0₂ : (0 : E) ∈ K₂) (hclosed₂ : IsClosed K₂) (hconv₂ : Convex ℝ K₂)
    (hcone₂ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₂, c • x ∈ K₂)
    (hbq : Optimization.polarCone K₁ ∩ -Optimization.polarCone K₂ ⊆ {0}) :
    Optimization.polarCone (K₁ ∩ K₂) = Optimization.polarCone K₁ + Optimization.polarCone K₂ :=
  polarCone_inter_eq_add_of_isClosed h0₁ hclosed₁ hconv₁ hcone₁ h0₂ hclosed₂ hconv₂ hcone₂
    (isClosed_add_of_isClosed_cone_of_inter_neg_subset_zero
      (Optimization.isClosed_polarCone K₁)
      (fun _ ht _ hv ↦ Optimization.smul_mem_polarCone ht hv)
      (Optimization.isClosed_polarCone K₂)
      (fun _ ht _ hv ↦ Optimization.smul_mem_polarCone ht hv) hbq)

/-- Unconditional orthogonal-complement intersection identity for real linear subspaces in finite
dimensions: `((W₁ ⊓ W₂)ᗮ : Set E) = (W₁ᗮ : Set E) + (W₂ᗮ : Set E)`. -/
theorem orthogonal_inf_eq_sup (W₁ W₂ : Submodule ℝ E) :
    ((W₁ ⊓ W₂ : Submodule ℝ E)ᗮ : Set E) = (W₁ᗮ : Set E) + (W₂ᗮ : Set E) := by
  have hsum_eq : (W₁ᗮ : Set E) + (W₂ᗮ : Set E) = ((W₁ᗮ ⊔ W₂ᗮ : Submodule ℝ E) : Set E) := by
    ext x; simp [Set.mem_add, Submodule.mem_sup]
  have hclosed_sum : IsClosed ((W₁ᗮ : Set E) + (W₂ᗮ : Set E)) :=
    hsum_eq ▸ (W₁ᗮ ⊔ W₂ᗮ).isClosed_of_finiteDimensional
  rw [← polarCone_submodule, Submodule.coe_inf, ← polarCone_submodule W₁,
    ← polarCone_submodule W₂]
  exact polarCone_inter_eq_add_of_isClosed
    W₁.zero_mem W₁.isClosed_of_finiteDimensional W₁.convex (fun c _ _ hx ↦ W₁.smul_mem c hx)
    W₂.zero_mem W₂.isClosed_of_finiteDimensional W₂.convex (fun c _ _ hx ↦ W₂.smul_mem c hx)
    (by simpa only [polarCone_submodule] using hclosed_sum)

/-- Unconditional polar cone of an intersection of two linear subspaces in finite dimensions. -/
theorem polarCone_inter_submodule_eq_add (W₁ W₂ : Submodule ℝ E) :
    Optimization.polarCone ((W₁ : Set E) ∩ (W₂ : Set E)) = (W₁ᗮ : Set E) + (W₂ᗮ : Set E) := by
  rw [← Submodule.coe_inf, polarCone_submodule, orthogonal_inf_eq_sup]

end FiniteDimPolarCones

/-! ### Bouligand–Fréchet Polarity and Finite Union Rules -/

section PolarityAndUnions

/-- Finite-indexed union formula for `posTangentConeAt` in any real topological vector space. -/
theorem posTangentConeAt_biUnion_finset {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (I : Finset ι) (S : ι → Set E) (x : E) :
    posTangentConeAt (⋃ i ∈ I, S i) x = ⋃ i ∈ I, posTangentConeAt (S i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, _, _, _, hds, _⟩
    exact hl.ne (empty_mem_iff_bot.mp hds)
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, posTangentConeAt_union, ih]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward Bouligand–Fréchet contingent polarity in any real inner product space, stated for
`Optimization.polarCone`. -/
theorem innerFrechetNormalCone_subset_optimizationPolarCone_posTangentConeAt {S : Set E} {x : E} :
    innerFrechetNormalCone S x ⊆ Optimization.polarCone (posTangentConeAt S x) :=
  fun _ hv _ hu ↦
    apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
      (mem_innerFrechetNormalCone_iff.1 hv) hu

/-- Exact Bouligand–Fréchet polarity in finite-dimensional real inner product spaces, stated for
`Optimization.polarCone`: for `x ∈ S`,
`innerFrechetNormalCone S x = Optimization.polarCone (posTangentConeAt S x)`. -/
theorem innerFrechetNormalCone_eq_optimizationPolarCone_posTangentConeAt [FiniteDimensional ℝ E]
    {S : Set E} {x : E} (hx : x ∈ S) :
    innerFrechetNormalCone S x = Optimization.polarCone (posTangentConeAt S x) := by
  refine Subset.antisymm innerFrechetNormalCone_subset_optimizationPolarCone_posTangentConeAt
    fun v hv ↦ ?_
  by_contra hnot
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hnot; push Not at hnot
  rcases hnot hx with ⟨ε, hε, hbad⟩
  choose y hyS hynorm hygt using
    fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  let h : ℕ → ℝ := fun n ↦ ‖y n - x‖
  have hh_pos : ∀ n, 0 < h n := fun n ↦ by
    by_contra hle
    have hz : y n - x = 0 := norm_eq_zero.1 (le_antisymm (le_of_not_gt hle) (norm_nonneg _))
    have hgt := hygt n; rw [hz, norm_zero, mul_zero, inner_zero_right] at hgt
    exact lt_irrefl 0 hgt
  have hh_lim : Tendsto h atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hynorm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → E := fun n ↦ (h n)⁻¹ • (y n - x)
  have hw_sphere : ∀ n, w n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (hh_pos n).le)]
    exact inv_mul_cancel₀ (hh_pos n).ne'
  obtain ⟨u, _, φ, hφ, hu⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw_sphere
  have hu_tan : u ∈ posTangentConeAt S x := by
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨h ∘ φ, w ∘ φ, fun k ↦ hh_pos (φ k), hh_lim.comp hφ.tendsto_atTop, hu, fun k ↦ ?_⟩
    dsimp only [Function.comp_def, w]
    rw [smul_smul, mul_inv_cancel₀ (hh_pos (φ k)).ne', one_smul, add_sub_cancel]
    exact hyS (φ k)
  have hinner_gt : ∀ k, ε ≤ ⟪v, w (φ k)⟫_ℝ := fun k ↦ by
    dsimp only [w]
    rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ (hh_pos (φ k))]
    exact (hygt (φ k)).le
  have hge : ε ≤ ⟪v, u⟫_ℝ := ge_of_tendsto'
    (((continuous_const.inner continuous_id).tendsto u).comp hu) hinner_gt
  linarith [hv u hu_tan]

/-- Binary union formula for `innerFrechetNormalCone` at `x ∈ S₁` and `x ∈ S₂`. -/
theorem innerFrechetNormalCone_union {S₁ S₂ : Set E} {x : E} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    innerFrechetNormalCone (S₁ ∪ S₂) x =
      innerFrechetNormalCone S₁ x ∩ innerFrechetNormalCone S₂ x := by
  ext v; simp only [mem_innerFrechetNormalCone_iff_exists_pos, mem_inter_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨hx₁, fun ε hε ↦ ?_⟩, ⟨hx₂, fun ε hε ↦ ?_⟩⟩, fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε; exact ⟨δ, hδ, fun y hy hyn ↦ hb y (Or.inl hy) hyn⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε; exact ⟨δ, hδ, fun y hy hyn ↦ hb y (Or.inr hy) hyn⟩
  · refine ⟨Or.inl hx₁, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁ ε hε; obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂ ε hε
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyn ↦ hy.elim
      (fun hy₁ ↦ hb₁ y hy₁ (hyn.trans_le (min_le_left _ _)))
      (fun hy₂ ↦ hb₂ y hy₂ (hyn.trans_le (min_le_right _ _)))⟩

/-- Finite-indexed union formula for `innerFrechetNormalCone` over a nonempty `Finset` when `x`
belongs to every member `S i` (`i ∈ I`). -/
theorem innerFrechetNormalCone_biUnion_finset {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {S : ι → Set E} {x : E} (hx : ∀ i ∈ I, x ∈ S i) :
    innerFrechetNormalCone (⋃ i ∈ I, S i) x = ⋂ i ∈ I, innerFrechetNormalCone (S i) x := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hne ih =>
    have hxa : x ∈ S a := hx a (Finset.mem_cons_self a s)
    have hxs : ∀ i ∈ s, x ∈ S i := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    rcases hne with ⟨b, hb⟩
    simp only [Finset.mem_cons, iUnion_iUnion_eq_or_left, iInter_iInter_eq_or_left]
    rw [innerFrechetNormalCone_union hxa (mem_iUnion₂.2 ⟨b, hb, hxs b hb⟩), ih hxs]

end PolarityAndUnions

/-! ### Translation Invariance and Normal Cones of Affine Fibers -/

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma frechetNormalCone_translate (S : Set E) (x a : E) :
    frechetNormalCone ((· + a) '' S) (x + a) = frechetNormalCone S x := by
  ext ξ; simp only [mem_frechetNormalCone_iff_exists_pos, add_left_inj, mem_image, exists_eq_right]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hy hyn
    simpa [add_sub_add_right_eq_sub] using
      h (y + a) ⟨y, hy, rfl⟩ (by rwa [add_sub_add_right_eq_sub])
  · rintro h _ ⟨y, hy, rfl⟩ hyn
    rw [add_sub_add_right_eq_sub] at hyn ⊢; exact h y hy hyn

private lemma limitingNormalCone_translate (S : Set E) (x a : E) :
    limitingNormalCone ((· + a) '' S) (x + a) = limitingNormalCone S x := by
  ext ξ; simp only [mem_limitingNormalCone_iff]
  refine ⟨fun ⟨u, η, hmem, hu, hη⟩ ↦ ⟨fun n ↦ u n - a, η, fun n ↦ ?_, ?_, hη⟩,
    fun ⟨u, η, hmem, hu, hη⟩ ↦ ⟨fun n ↦ u n + a, η, fun n ↦ ?_, hu.add_const a, hη⟩⟩
  · rw [← frechetNormalCone_translate S (u n - a) a, sub_add_cancel]; exact hmem n
  · simpa [add_sub_cancel_right] using hu.sub_const a
  · rw [frechetNormalCone_translate]; exact hmem n

private lemma innerFrechetNormalCone_translate (S : Set E) (x a : E) :
    innerFrechetNormalCone ((· + a) '' S) (x + a) = innerFrechetNormalCone S x := by
  ext v; simp only [mem_innerFrechetNormalCone_iff, frechetNormalCone_translate]

/-- Simultaneous translation invariance of `innerLimitingNormalCone`. -/
theorem innerLimitingNormalCone_translate (S : Set E) (x a : E) :
    innerLimitingNormalCone ((· + a) '' S) (x + a) = innerLimitingNormalCone S x := by
  ext v; simp only [mem_innerLimitingNormalCone_iff, limitingNormalCone_translate]

end Translation

section AffineFiber

private lemma setOf_linearMap_eq_translate_ker {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    {y : E | A y = b} = (· + x) '' (LinearMap.ker A : Set E) := by
  ext y; simp only [Set.mem_ofPred_eq, mem_image, SetLike.mem_coe, LinearMap.mem_ker]
  exact ⟨fun hy ↦ ⟨y - x, by rw [map_sub, hy, hx, sub_self], sub_add_cancel y x⟩,
    by rintro ⟨w, hw, rfl⟩; rw [map_add, hw, zero_add, hx]⟩

private lemma convex_setOf_linearMap_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F) (b : F) :
    Convex ℝ {y : E | A y = b} := fun y₁ hy₁ y₂ hy₂ c₁ c₂ _ _ hc ↦ by
  change A (c₁ • y₁ + c₂ • y₂) = b
  have hy₁' : A y₁ = b := hy₁; have hy₂' : A y₂ = b := hy₂
  rw [map_add, map_smul, map_smul, hy₁', hy₂', ← add_smul, hc, one_smul]

/-- The Bouligand tangent cone to `{y : E | A y = b}` at `x` (`A x = b`) for `A : E →L[ℝ] F` equals
`A.ker` whenever `F` is `T₁`. -/
theorem posTangentConeAt_setOf_clm_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T1Space F] (A : E →L[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    posTangentConeAt {y : E | A y = b} x = (A.ker : Set E) := by
  have htr : posTangentConeAt ((· + x) '' (A.ker : Set E)) x =
      posTangentConeAt (A.ker : Set E) 0 := by
    simpa only [zero_add] using posTangentConeAt_translate (A.ker : Set E) 0 x
  change posTangentConeAt {y : E | A.toLinearMap y = b} x = _
  rw [setOf_linearMap_eq_translate_ker A.toLinearMap hx]
  exact htr.trans (posTangentConeAt_submodule_of_isClosed A.ker A.isClosed_ker A.ker.zero_mem)

/-- Every affine fiber `{y : E | A y = b}` of `A : E →ₗ[ℝ] F` in a real normed space is normally
regular at each `x` with `A x = b`. -/
theorem isNormallyRegularAt_setOf_linearMap_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F) {x : E} {b : F}
    (hx : A x = b) :
    IsNormallyRegularAt {y : E | A y = b} x :=
  (convex_setOf_linearMap_eq A b).isNormallyRegularAt hx

/-- Every affine fiber `{y : E | A y = b}` of `A : E →L[ℝ] F` in a real normed space is normally
regular at each `x` with `A x = b`. -/
theorem isNormallyRegularAt_setOf_clm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (A : E →L[ℝ] F) {x : E} {b : F}
    (hx : A x = b) :
    IsNormallyRegularAt {y : E | A y = b} x :=
  isNormallyRegularAt_setOf_linearMap_eq A.toLinearMap hx

/-- In a finite-dimensional real normed space `E`, `posTangentConeAt {y : E | A y = b} x` at
`A x = b` equals `LinearMap.ker A`. -/
theorem posTangentConeAt_setOf_linearMap_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    posTangentConeAt {y : E | A y = b} x = (LinearMap.ker A : Set E) := by
  have htr : posTangentConeAt ((· + x) '' (LinearMap.ker A : Set E)) x =
      posTangentConeAt (LinearMap.ker A : Set E) 0 := by
    simpa only [zero_add] using posTangentConeAt_translate (LinearMap.ker A : Set E) 0 x
  rw [setOf_linearMap_eq_translate_ker A hx, htr]
  exact posTangentConeAt_submodule_of_isClosed (LinearMap.ker A)
    (LinearMap.ker A).isClosed_of_finiteDimensional (LinearMap.ker A).zero_mem

/-- The primal Fréchet normal cone to `{y : E | A y = b}` at `x` (`A x = b`) for `A : E →ₗ[ℝ] F`
equals `(LinearMap.ker A)ᗮ`. -/
theorem innerFrechetNormalCone_setOf_linearMap_eq_ker_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerFrechetNormalCone {y : E | A y = b} x = ((LinearMap.ker A)ᗮ : Set E) := by
  have htr : innerFrechetNormalCone ((· + x) '' (LinearMap.ker A : Set E)) x =
      innerFrechetNormalCone (LinearMap.ker A : Set E) 0 := by
    simpa only [zero_add] using innerFrechetNormalCone_translate (LinearMap.ker A : Set E) 0 x
  rw [setOf_linearMap_eq_translate_ker A hx, htr]
  ext v; rw [SetLike.mem_coe, mem_innerFrechetNormalCone_submodule_iff]; simp

/-- The primal limiting normal cone to `{y : E | A y = b}` at `x` (`A x = b`) for `A : E →ₗ[ℝ] F`
equals `(LinearMap.ker A)ᗮ`. -/
theorem innerLimitingNormalCone_setOf_linearMap_eq_ker_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerLimitingNormalCone {y : E | A y = b} x = ((LinearMap.ker A)ᗮ : Set E) := by
  have htr : innerLimitingNormalCone ((· + x) '' (LinearMap.ker A : Set E)) x =
      innerLimitingNormalCone (LinearMap.ker A : Set E) 0 := by
    simpa only [zero_add] using innerLimitingNormalCone_translate (LinearMap.ker A : Set E) 0 x
  rw [setOf_linearMap_eq_translate_ker A hx, htr]
  ext v
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_submodule_iff_mem_closure]
  have h0 : (0 : E) ∈ closure (LinearMap.ker A : Set E) := subset_closure (LinearMap.ker A).zero_mem
  simp only [h0, true_and, SetLike.mem_coe, Submodule.mem_orthogonal']; rfl

/-- The primal Fréchet normal cone to `{y : E | A y = b}` at `x` (`A x = b`) for `A : E →L[ℝ] F`
equals `(A.ker)ᗮ`. -/
theorem innerFrechetNormalCone_setOf_clm_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : E →L[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerFrechetNormalCone {y : E | A y = b} x = ((A.ker)ᗮ : Set E) :=
  innerFrechetNormalCone_setOf_linearMap_eq_ker_orthogonal A.toLinearMap hx

/-- The primal limiting normal cone to `{y : E | A y = b}` at `x` (`A x = b`) for `A : E →L[ℝ] F`
equals `(A.ker)ᗮ`. -/
theorem innerLimitingNormalCone_setOf_clm_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : E →L[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerLimitingNormalCone {y : E | A y = b} x = ((A.ker)ᗮ : Set E) :=
  innerLimitingNormalCone_setOf_linearMap_eq_ker_orthogonal A.toLinearMap hx

/-- Between finite-dimensional real inner product spaces, `innerFrechetNormalCone {y | A y = b} x`
at `A x = b` equals `LinearMap.range (LinearMap.adjoint A)`. -/
theorem innerFrechetNormalCone_setOf_linearMap_eq_range_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerFrechetNormalCone {y : E | A y = b} x =
      (LinearMap.range (LinearMap.adjoint A) : Set E) := by
  rw [innerFrechetNormalCone_setOf_linearMap_eq_ker_orthogonal A hx, LinearMap.orthogonal_ker]

/-- Between finite-dimensional real inner product spaces, `innerLimitingNormalCone {y | A y = b} x`
at `A x = b` equals `LinearMap.range (LinearMap.adjoint A)`. -/
theorem innerLimitingNormalCone_setOf_linearMap_eq_range_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerLimitingNormalCone {y : E | A y = b} x =
      (LinearMap.range (LinearMap.adjoint A) : Set E) := by
  rw [innerLimitingNormalCone_setOf_linearMap_eq_ker_orthogonal A hx, LinearMap.orthogonal_ker]

end AffineFiber

/-! ### Rockafellar–Wets Normal Cone Intersection Rule -/

section IntersectionRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a complete real inner product space, `IsNormallyRegularAt S x` holds iff `x ∈ S` and
`innerLimitingNormalCone S x = innerFrechetNormalCone S x`. -/
theorem isNormallyRegularAt_iff_innerLimitingNormalCone_eq [CompleteSpace E] {S : Set E} {x : E} :
    IsNormallyRegularAt S x ↔ x ∈ S ∧ innerLimitingNormalCone S x = innerFrechetNormalCone S x := by
  rw [isNormallyRegularAt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; rw [mem_innerLimitingNormalCone_iff, mem_innerFrechetNormalCone_iff, h]
  · ext ξ
    let e := InnerProductSpace.toDual ℝ E
    have hmem := Set.ext_iff.1 h (e.symm ξ)
    rw [mem_innerLimitingNormalCone_iff, mem_innerFrechetNormalCone_iff] at hmem
    rwa [show innerSL ℝ (e.symm ξ) = ξ from e.apply_symm_apply ξ] at hmem

/-- Unconditional Fréchet normal sum inclusion: at every `x : E`,
`innerFrechetNormalCone S₁ x + innerFrechetNormalCone S₂ x ⊆ innerFrechetNormalCone (S₁ ∩ S₂) x`.
-/
theorem innerFrechetNormalCone_add_subset_inter {S₁ S₂ : Set E} {x : E} :
    innerFrechetNormalCone S₁ x + innerFrechetNormalCone S₂ x ⊆
      innerFrechetNormalCone (S₁ ∩ S₂) x := by
  rintro _ hmem; rcases Set.mem_add.1 hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff] at hv₁ hv₂
  have hx : x ∈ S₁ ∩ S₂ := ⟨hv₁.1, hv₂.1⟩
  refine add_mem_innerFrechetNormalCone ?_ ?_
  · rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff]
    exact ⟨hx, fun ε hε ↦ (hv₁.2 ε hε).filter_mono (nhdsWithin_mono x inter_subset_left)⟩
  · rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff]
    exact ⟨hx, fun ε hε ↦ (hv₂.2 ε hε).filter_mono (nhdsWithin_mono x inter_subset_right)⟩

private lemma hasFDerivAt_norm_sub_sq (a c : E) :
    HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (a - c))) a := by
  refine (((hasFDerivAt_id a).sub_const c).norm_sq).congr_fderiv ?_
  ext u; simp [two_smul]

private lemma hasFDerivAt_penalty_first (w x' a₁ a₂ : E) {ε τ μ : ℝ} (hτ : 0 < τ) :
    HasFDerivAt
      (fun y : E ↦ -⟪w, y - x'⟫_ℝ + 2 * ε * Real.sqrt (‖y - x'‖ ^ 2 + τ ^ 2) +
        ‖y - x'‖ ^ 2 + μ * ‖y - a₂‖ ^ 2)
      (innerSL ℝ (-w + (2 * ε / Real.sqrt (‖a₁ - x'‖ ^ 2 + τ ^ 2)) • (a₁ - x') +
        (2 : ℝ) • (a₁ - x') + (2 * μ) • (a₁ - a₂))) a₁ := by
  let L : E →L[ℝ] ℝ := innerSL ℝ (-w)
  have h1 : HasFDerivAt (fun y : E ↦ -⟪w, y - x'⟫_ℝ) L a₁ := by
    have hfun : (fun y : E ↦ -⟪w, y - x'⟫_ℝ) = (L ∘ fun y : E ↦ y - x') := by
      ext y; simp [L]
    rw [hfun]
    exact (L.hasFDerivAt.comp a₁ ((hasFDerivAt_id a₁).sub_const x')).congr_fderiv (by ext; simp)
  have hpos : ‖a₁ - x'‖ ^ 2 + τ ^ 2 ≠ 0 := by positivity
  have h2 := (((hasFDerivAt_norm_sub_sq a₁ x').add_const (τ ^ 2)).sqrt hpos).const_mul (2 * ε)
  have h3 := hasFDerivAt_norm_sub_sq a₁ x'
  have h4 := (hasFDerivAt_norm_sub_sq a₁ a₂).const_mul μ
  convert ((h1.add h2).add h3).add h4 using 1
  ext u
  simp only [L, add_apply, smul_apply, map_add, map_neg, map_smul, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma fuzzy_penalty_cluster_eq {S₁ S₂ : Set E} {x' w : E} {ε δ δ₀ : ℝ}
    (hε : 0 < ε) (hδ_lt_δ₀ : δ < δ₀)
    (hball : ∀ y ∈ S₁ ∩ S₂, ‖y - x'‖ < δ₀ → ⟪w, y - x'⟫_ℝ ≤ ε * ‖y - x'‖)
    {p : ℕ → E × E} (hp_mem : ∀ m, p m ∈ (S₁ ∩ Metric.closedBall x' δ) ×ˢ
      (S₂ ∩ Metric.closedBall x' δ))
    (hΦ_bound : ∀ m : ℕ, -⟪w, (p m).1 - x'⟫_ℝ +
      2 * ε * Real.sqrt (‖(p m).1 - x'‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) +
      ‖(p m).1 - x'‖ ^ 2 + (((m : ℝ) + 1) / 2) * ‖(p m).1 - (p m).2‖ ^ 2 ≤
      2 * ε * (1 / ((m : ℝ) + 1)))
    {z : E × E} (hz_mem : z ∈ (S₁ ∩ Metric.closedBall x' δ) ×ˢ (S₂ ∩ Metric.closedBall x' δ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hz_lim : Tendsto (p ∘ φ) atTop (𝓝 z)) :
    z.1 = x' ∧ z.2 = x' := by
  have hz₁_lim : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hz_lim
  have hz₂_lim : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hz_lim
  have hτ_lim : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hz_eq : z.1 = z.2 := by
    have hsq_le : ∀ j, ‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2 ≤
        (2 * ε * (1 / ((φ j : ℝ) + 1)) + ‖w‖ * δ) / (((φ j : ℝ) + 1) / 2) := fun j ↦ by
      rw [le_div_iff₀ (by positivity)]
      have hp1_ball : ‖(p (φ j)).1 - x'‖ ≤ δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using (hp_mem (φ j)).1.2
      have hcs : -⟪w, (p (φ j)).1 - x'⟫_ℝ ≥ -(‖w‖ * δ) := by
        linarith [real_inner_le_norm w ((p (φ j)).1 - x'),
          mul_le_mul_of_nonneg_left hp1_ball (norm_nonneg w)]
      have hnn : 0 ≤ 2 * ε * Real.sqrt (‖(p (φ j)).1 - x'‖ ^ 2 + (1 / ((φ j : ℝ) + 1)) ^ 2) := by
        positivity
      linarith [hΦ_bound (φ j), sq_nonneg ‖(p (φ j)).1 - x'‖,
        mul_comm (((φ j : ℝ) + 1) / 2) (‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2)]
    have hμ_atTop : Tendsto (fun j ↦ ((φ j : ℝ) + 1) / 2) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
        zero_lt_two).comp hφ.tendsto_atTop
    have hrhs_zero : Tendsto (fun j ↦ (2 * ε * (1 / ((φ j : ℝ) + 1)) + ‖w‖ * δ) /
        (((φ j : ℝ) + 1) / 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (((tendsto_const_nhds.mul hτ_lim).add tendsto_const_nhds).div_atTop hμ_atTop)
    have hle0 := le_of_tendsto_of_tendsto (((hz₁_lim.sub hz₂_lim).norm).pow 2) hrhs_zero
      (Eventually.of_forall hsq_le)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _))))
  have hz₁_eq : z.1 = x' := by
    have hz₁_lt_δ₀ : ‖z.1 - x'‖ < δ₀ :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem.1.2 : ‖z.1 - x'‖ ≤ δ).trans_lt
        hδ_lt_δ₀
    have hw_ineq := hball z.1 ⟨hz_mem.1.1, hz_eq.symm ▸ hz_mem.2.1⟩ hz₁_lt_δ₀
    have hdrop : ∀ j, -⟪w, (p (φ j)).1 - x'⟫_ℝ +
        2 * ε * Real.sqrt (‖(p (φ j)).1 - x'‖ ^ 2 + (1 / ((φ j : ℝ) + 1)) ^ 2) +
        ‖(p (φ j)).1 - x'‖ ^ 2 ≤ 2 * ε * (1 / ((φ j : ℝ) + 1)) := fun j ↦ by
      have hpen : 0 ≤ (((φ j : ℝ) + 1) / 2) * ‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2 := by positivity
      linarith [hΦ_bound (φ j)]
    have hlhs : Tendsto (fun j ↦ -⟪w, (p (φ j)).1 - x'⟫_ℝ +
        2 * ε * Real.sqrt (‖(p (φ j)).1 - x'‖ ^ 2 + (1 / ((φ j : ℝ) + 1)) ^ 2) +
        ‖(p (φ j)).1 - x'‖ ^ 2) atTop
        (𝓝 (-⟪w, z.1 - x'⟫_ℝ + 2 * ε * Real.sqrt (‖z.1 - x'‖ ^ 2 + 0 ^ 2) + ‖z.1 - x'‖ ^ 2)) :=
      (((((continuous_const.inner (continuous_id.sub continuous_const)).neg).tendsto z.1).comp
        hz₁_lim).add (tendsto_const_nhds.mul <| (Real.continuous_sqrt.tendsto _).comp <|
          (((hz₁_lim.sub_const x').norm).pow 2).add (hτ_lim.pow 2))).add
        (((hz₁_lim.sub_const x').norm).pow 2)
    have hlim_le := le_of_tendsto_of_tendsto hlhs (tendsto_const_nhds.mul hτ_lim)
      (Eventually.of_forall hdrop)
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _), mul_zero] at hlim_le
    have hsq0 : ‖z.1 - x'‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (z.1 - x')]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  exact ⟨hz₁_eq, hz_eq.symm.trans hz₁_eq⟩

/-- Fuzzy decoupling lemma for Fréchet normals to an intersection of closed sets in finite
dimensions. -/
private lemma exists_fuzzy_frechet_inter [FiniteDimensional ℝ E] {S₁ S₂ : Set E}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) {x' w : E}
    (hw : w ∈ innerFrechetNormalCone (S₁ ∩ S₂) x') {η : ℝ} (hη : 0 < η) :
    ∃ z₁ ∈ S₁, ∃ z₂ ∈ S₂, ∃ u₁ ∈ innerFrechetNormalCone S₁ z₁,
      ∃ u₂ ∈ innerFrechetNormalCone S₂ z₂,
        ‖z₁ - x'‖ < η ∧ ‖z₂ - x'‖ < η ∧ ‖(u₁ + u₂) - w‖ ≤ η := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hw; rcases hw with ⟨hx', hw_ball⟩
  let ε : ℝ := η / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, hball⟩ := hw_ball ε hε
  let δ : ℝ := min (δ₀ / 2) (min (ε / 2) (η / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hε) (half_pos hη))
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_le_ε : 2 * δ ≤ ε := by
    have hle : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_lt_η : δ < η :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  let K₁ : Set E := S₁ ∩ Metric.closedBall x' δ
  let K₂ : Set E := S₂ ∩ Metric.closedBall x' δ
  have hK_comp : IsCompact (K₁ ×ˢ K₂) :=
    ((isCompact_closedBall x' δ).inter_left hS₁).prod ((isCompact_closedBall x' δ).inter_left hS₂)
  have hx'_K : (x', x') ∈ K₁ ×ˢ K₂ :=
    ⟨⟨hx'.1, Metric.mem_closedBall_self hδ.le⟩, ⟨hx'.2, Metric.mem_closedBall_self hδ.le⟩⟩
  let τ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let Φ : ℕ → E × E → ℝ := fun m p ↦
    -⟪w, p.1 - x'⟫_ℝ + 2 * ε * Real.sqrt (‖p.1 - x'‖ ^ 2 + (τ m) ^ 2) +
      ‖p.1 - x'‖ ^ 2 + (((m : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2
  have hex_min : ∀ m : ℕ, ∃ p ∈ K₁ ×ˢ K₂, IsMinOn (Φ m) (K₁ ×ˢ K₂) p := fun m ↦
    hK_comp.exists_isMinOn ⟨(x', x'), hx'_K⟩ (Continuous.continuousOn (by fun_prop))
  choose p hp_mem hp_min using hex_min
  have hΦ_bound : ∀ m : ℕ, Φ m (p m) ≤ 2 * ε * τ m := fun m ↦ by
    have hτ_nn : 0 ≤ τ m := by dsimp [τ]; positivity
    simpa [Φ, Real.sqrt_sq hτ_nn] using hp_min m hx'_K
  obtain ⟨z, hz_mem, φ, hφ, hz_lim⟩ := hK_comp.tendsto_subseq hp_mem
  obtain ⟨hz₁_eq, hz₂_eq⟩ :=
    fuzzy_penalty_cluster_eq hε hδ_lt_δ₀ hball hp_mem hΦ_bound hz_mem hφ hz_lim
  have hev1 : ∀ᶠ j in atTop, (p (φ j)).1 ∈ Metric.ball x' δ :=
    ((continuous_fst.tendsto z).comp hz_lim).eventually (hz₁_eq.symm ▸ Metric.ball_mem_nhds x' hδ)
  have hev2 : ∀ᶠ j in atTop, (p (φ j)).2 ∈ Metric.ball x' δ :=
    ((continuous_snd.tendsto z).comp hz_lim).eventually (hz₂_eq.symm ▸ Metric.ball_mem_nhds x' hδ)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  let m : ℕ := φ j; let a₁ : E := (p m).1; let a₂ : E := (p m).2
  have ha₁_norm : ‖a₁ - x'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hj1
  have ha₂_norm : ‖a₂ - x'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hj2
  have hloc₁ : IsLocalMinOn (fun y ↦ Φ m (y, a₂)) S₁ a₁ :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem (Metric.isOpen_ball.mem_nhds hj1)
      fun _ hy1 hy2 ↦ hp_min m ⟨⟨hy2, Metric.ball_subset_closedBall hy1⟩, (hp_mem m).2⟩)
  have hloc₂ : IsLocalMinOn (fun y ↦ Φ m (a₁, y)) S₂ a₂ :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem (Metric.isOpen_ball.mem_nhds hj2)
      fun _ hy1 hy2 ↦ hp_min m ⟨(hp_mem m).1, ⟨hy2, Metric.ball_subset_closedBall hy1⟩⟩)
  let τm : ℝ := τ m; let μm : ℝ := ((m : ℝ) + 1) / 2
  let s : ℝ := Real.sqrt (‖a₁ - x'‖ ^ 2 + τm ^ 2)
  let u₁ : E := w - (2 * ε / s) • (a₁ - x') - (2 : ℝ) • (a₁ - x') - (2 * μm) • (a₁ - a₂)
  let u₂ : E := (2 * μm) • (a₁ - a₂)
  have hu₁_mem : u₁ ∈ innerFrechetNormalCone S₁ a₁ := by
    rw [mem_innerFrechetNormalCone_iff]
    have hfd₁ := hasFDerivAt_penalty_first w x' a₁ a₂ (ε := ε) (τ := τm) (μ := μm) (by positivity)
    have hneg := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hp_mem m).1.1 hloc₁ hfd₁
    rwa [show -(innerSL ℝ (-w + (2 * ε / s) • (a₁ - x') +
      (2 : ℝ) • (a₁ - x') + (2 * μm) • (a₁ - a₂))) = innerSL ℝ u₁ by
      rw [← map_neg]; congr 1; dsimp [u₁]; abel] at hneg
  have hu₂_mem : u₂ ∈ innerFrechetNormalCone S₂ a₂ := by
    rw [mem_innerFrechetNormalCone_iff]
    have hfun_eq : (fun y : E ↦ Φ m (a₁, y)) =
        fun y : E ↦ (-⟪w, a₁ - x'⟫_ℝ + 2 * ε * s + ‖a₁ - x'‖ ^ 2) + μm * ‖y - a₁‖ ^ 2 := by
      ext y; dsimp [Φ, s, τm, μm]; rw [norm_sub_rev a₁ y]
    rw [hfun_eq] at hloc₂
    have hfd₂ : HasFDerivAt
        (fun y : E ↦ (-⟪w, a₁ - x'⟫_ℝ + 2 * ε * s + ‖a₁ - x'‖ ^ 2) + μm * ‖y - a₁‖ ^ 2)
        (innerSL ℝ ((2 * μm) • (a₂ - a₁))) a₂ := by
      convert ((hasFDerivAt_norm_sub_sq a₂ a₁).const_mul μm).const_add _ using 1
      ext v; simp only [smul_apply, map_smul, innerSL_apply_apply, smul_eq_mul]; ring
    have hneg := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hp_mem m).2.1 hloc₂ hfd₂
    rwa [show -(innerSL ℝ ((2 * μm) • (a₂ - a₁))) = innerSL ℝ u₂ by
      rw [← map_neg]; congr 1; dsimp [u₂]; rw [← smul_neg, neg_sub]] at hneg
  refine ⟨a₁, (hp_mem m).1.1, a₂, (hp_mem m).2.1, u₁, hu₁_mem, u₂, hu₂_mem,
    ha₁_norm.trans hδ_lt_η, ha₂_norm.trans hδ_lt_η, ?_⟩
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by dsimp [τm]; positivity)
  have hnorm_le_s : ‖a₁ - x'‖ ≤ s := by
    rw [← Real.sqrt_sq (norm_nonneg (a₁ - x'))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg τm])
  have hterm1 : ‖(2 * ε / s) • (a₁ - x')‖ ≤ 2 * ε := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 * ε / s) * ‖a₁ - x'‖ ≤ (2 * ε / s) * s :=
          mul_le_mul_of_nonneg_left hnorm_le_s (by positivity)
      _ = 2 * ε := div_mul_cancel₀ _ hs_pos.ne'
  have hterm2 : ‖(2 : ℝ) • (a₁ - x')‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith [ha₁_norm.le]
  rw [show (u₁ + u₂) - w = -((2 * ε / s) • (a₁ - x') + (2 : ℝ) • (a₁ - x')) by dsimp [u₁, u₂]; abel,
    norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by dsimp [ε]; linarith))

/-- Finite-dimensional Mordukhovich / Rockafellar–Wets normal cone intersection rule: for closed
subsets `S₁, S₂` of `E` and `x : E` satisfying
`innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}` (with
`innerLimitingNormalCone (S₁ ∩ S₂) x = ∅` outside `S₁ ∩ S₂`),
`innerLimitingNormalCone (S₁ ∩ S₂) x ⊆ innerLimitingNormalCone S₁ x + innerLimitingNormalCone S₂ x`.
-/
theorem innerLimitingNormalCone_inter_subset_add [FiniteDimensional ℝ E] {S₁ S₂ : Set E} {x : E}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hbq : innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}) :
    innerLimitingNormalCone (S₁ ∩ S₂) x ⊆
      innerLimitingNormalCone S₁ x + innerLimitingNormalCone S₂ x := by
  intro v hv
  rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv
  rcases hv with ⟨xseq, wseq, _, hx_lim, hw_lim, hw_mem⟩
  choose z₁ hz₁ z₂ hz₂ u₁ hu₁ u₂ hu₂ hz₁_dist hz₂_dist hu_dist using fun k : ℕ ↦
    exists_fuzzy_frechet_inter hS₁ hS₂ (hw_mem k) (η := 1 / ((k : ℝ) + 1)) (by positivity)
  have hz₁_lim : Tendsto z₁ atTop (𝓝 x) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hz₁_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)).add hx_lim
  have hz₂_lim : Tendsto z₂ atTop (𝓝 x) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hz₂_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)).add hx_lim
  have hu_lim : Tendsto (fun k ↦ u₁ k + u₂ k) atTop (𝓝 v) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      hu_dist tendsto_one_div_add_atTop_nhds_zero_nat)).add hw_lim
  rcases subseq_tendsto_or_rescaled_tendsto_zero hu_lim with
    ⟨ψ, v₁, v₂, hψ, hv₁, hv₂, rfl⟩ | ⟨N, ψ, d₁, d₂, hψ, hr, hd₁, hd₂, hnorm1, hd_sum⟩
  · exact add_mem_add
      (mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨z₁ ∘ ψ, u₁ ∘ ψ, fun j ↦ hz₁ (ψ j),
        hz₁_lim.comp hψ.tendsto_atTop, hv₁, fun j ↦ hu₁ (ψ j)⟩)
      (mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨z₂ ∘ ψ, u₂ ∘ ψ, fun j ↦ hz₂ (ψ j),
        hz₂_lim.comp hψ.tendsto_atTop, hv₂, fun j ↦ hu₂ (ψ j)⟩)
  · have hd₁_mem : d₁ ∈ innerLimitingNormalCone S₁ x :=
      mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨fun j ↦ z₁ (ψ j + N),
        fun j ↦ (‖u₁ (ψ j + N)‖ + ‖u₂ (ψ j + N)‖)⁻¹ • u₁ (ψ j + N), fun j ↦ hz₁ (ψ j + N),
        (hz₁_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop, hd₁,
        fun j ↦ smul_mem_innerFrechetNormalCone
          (inv_nonneg.2 (zero_le_one.trans (hr (ψ j)))) (hu₁ (ψ j + N))⟩
    have hd₂_mem : d₂ ∈ innerLimitingNormalCone S₂ x :=
      mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨fun j ↦ z₂ (ψ j + N),
        fun j ↦ (‖u₁ (ψ j + N)‖ + ‖u₂ (ψ j + N)‖)⁻¹ • u₂ (ψ j + N), fun j ↦ hz₂ (ψ j + N),
        (hz₂_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop, hd₂,
        fun j ↦ smul_mem_innerFrechetNormalCone
          (inv_nonneg.2 (zero_le_one.trans (hr (ψ j)))) (hu₂ (ψ j + N))⟩
    have hd₁_neg : d₁ ∈ -innerLimitingNormalCone S₂ x := by
      rw [Set.mem_neg, neg_eq_iff_add_eq_zero.2 hd_sum]; exact hd₂_mem
    have hd₁_zero : d₁ = 0 := mem_singleton_iff.1 (hbq ⟨hd₁_mem, hd₁_neg⟩)
    rw [hd₁_zero, zero_add] at hd_sum
    rw [hd₁_zero, hd_sum, norm_zero, add_zero] at hnorm1
    exact absurd hnorm1 zero_ne_one

/-- Preservation of normal regularity under intersection in finite dimensions under
`innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}`. -/
theorem isNormallyRegularAt_inter_of_inter_neg_subset_zero [FiniteDimensional ℝ E]
    {S₁ S₂ : Set E} {x : E} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hreg₁ : IsNormallyRegularAt S₁ x) (hreg₂ : IsNormallyRegularAt S₂ x)
    (hbq : innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}) :
    IsNormallyRegularAt (S₁ ∩ S₂) x := by
  rw [isNormallyRegularAt_iff_innerLimitingNormalCone_eq] at hreg₁ hreg₂ ⊢
  refine ⟨⟨hreg₁.1, hreg₂.1⟩, Subset.antisymm ?_
    (innerFrechetNormalCone_subset_innerLimitingNormalCone (S₁ ∩ S₂) x)⟩
  calc innerLimitingNormalCone (S₁ ∩ S₂) x
      ⊆ innerLimitingNormalCone S₁ x + innerLimitingNormalCone S₂ x :=
        innerLimitingNormalCone_inter_subset_add hS₁ hS₂ hbq
    _ = innerFrechetNormalCone S₁ x + innerFrechetNormalCone S₂ x := by rw [hreg₁.2, hreg₂.2]
    _ ⊆ innerFrechetNormalCone (S₁ ∩ S₂) x := innerFrechetNormalCone_add_subset_inter

/-- Exact limiting normal cone intersection rule under normal regularity in finite dimensions. -/
theorem innerLimitingNormalCone_inter_eq_add_of_isNormallyRegularAt [FiniteDimensional ℝ E]
    {S₁ S₂ : Set E} {x : E} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hreg₁ : IsNormallyRegularAt S₁ x) (hreg₂ : IsNormallyRegularAt S₂ x)
    (hbq : innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}) :
    innerLimitingNormalCone (S₁ ∩ S₂) x =
      innerLimitingNormalCone S₁ x + innerLimitingNormalCone S₂ x := by
  refine Subset.antisymm (innerLimitingNormalCone_inter_subset_add hS₁ hS₂ hbq) ?_
  rw [isNormallyRegularAt_iff_innerLimitingNormalCone_eq] at hreg₁ hreg₂
  rw [hreg₁.2, hreg₂.2]
  exact innerFrechetNormalCone_add_subset_inter.trans
    (innerFrechetNormalCone_subset_innerLimitingNormalCone (S₁ ∩ S₂) x)

/-- Exact Fréchet normal cone intersection rule under normal regularity in finite dimensions. -/
theorem innerFrechetNormalCone_inter_eq_add_of_isNormallyRegularAt [FiniteDimensional ℝ E]
    {S₁ S₂ : Set E} {x : E} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hreg₁ : IsNormallyRegularAt S₁ x) (hreg₂ : IsNormallyRegularAt S₂ x)
    (hbq : innerLimitingNormalCone S₁ x ∩ -innerLimitingNormalCone S₂ x ⊆ {0}) :
    innerFrechetNormalCone (S₁ ∩ S₂) x =
      innerFrechetNormalCone S₁ x + innerFrechetNormalCone S₂ x := by
  have hreg_inter := isNormallyRegularAt_inter_of_inter_neg_subset_zero hS₁ hS₂ hreg₁ hreg₂ hbq
  have heq_lim := innerLimitingNormalCone_inter_eq_add_of_isNormallyRegularAt
    hS₁ hS₂ hreg₁ hreg₂ hbq
  rw [isNormallyRegularAt_iff_innerLimitingNormalCone_eq] at hreg₁ hreg₂ hreg_inter
  rwa [hreg_inter.2, hreg₁.2, hreg₂.2] at heq_lim

end IntersectionRule

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma convex_lorentzCone3 :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2} := by
  intro x hx y hy a b ha hb _
  change Real.sqrt ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) ≤ a * x 2 + b * y 2
  have hx2 : 0 ≤ x 2 := (Real.sqrt_nonneg _).trans hx
  have hy2 : 0 ≤ y 2 := (Real.sqrt_nonneg _).trans hy
  have hcs : (a * x 0) * (b * y 0) + (a * x 1) * (b * y 1) ≤
      Real.sqrt ((a * x 0) ^ 2 + (a * x 1) ^ 2) * Real.sqrt ((b * y 0) ^ 2 + (b * y 1) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    by_cases hneg : (a * x 0) * (b * y 0) + (a * x 1) * (b * y 1) ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((a * x 0) * (b * y 1) -
        (a * x 1) * (b * y 0))])
  have hsum_sq : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤
      (Real.sqrt ((a * x 0) ^ 2 + (a * x 1) ^ 2) +
        Real.sqrt ((b * y 0) ^ 2 + (b * y 1) ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (a * x 0) ^ 2 + (a * x 1) ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ (b * y 0) ^ 2 + (b * y 1) ^ 2 by positivity)]
  have hscale_a : Real.sqrt ((a * x 0) ^ 2 + (a * x 1) ^ 2) ≤ a * x 2 := by
    rw [show (a * x 0) ^ 2 + (a * x 1) ^ 2 = a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
    exact mul_le_mul_of_nonneg_left hx ha
  have hscale_b : Real.sqrt ((b * y 0) ^ 2 + (b * y 1) ^ 2) ≤ b * y 2 := by
    rw [show (b * y 0) ^ 2 + (b * y 1) ^ 2 = b ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
    exact mul_le_mul_of_nonneg_left hy hb
  exact (Real.sqrt_le_iff.2 ⟨by positivity, hsum_sq⟩).trans (add_le_add hscale_a hscale_b)

/-- Sharpness of the cone-sum qualification condition in `EuclideanSpace ℝ (Fin 3)`: there exist
closed convex cones `K₁, K₂` containing `0` such that
`Optimization.polarCone K₁ + Optimization.polarCone K₂` is not closed and
`Optimization.polarCone (K₁ ∩ K₂) ≠ Optimization.polarCone K₁ + Optimization.polarCone K₂`. -/
theorem exists_closed_convex_cones_not_isClosed_polar_add :
    ∃ K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ K₁ ∧ IsClosed K₁ ∧ Convex ℝ K₁ ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₁, c • x ∈ K₁) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ K₂ ∧ IsClosed K₂ ∧ Convex ℝ K₂ ∧
        (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K₂, c • x ∈ K₂) ∧
      ¬ IsClosed (Optimization.polarCone K₁ + Optimization.polarCone K₂) ∧
      Optimization.polarCone (K₁ ∩ K₂) ≠
        Optimization.polarCone K₁ + Optimization.polarCone K₂ := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 3)) := {x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2}
  let C₂ : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = -x 0}
  have hC₁_cl : IsClosed C₁ := isClosed_le (Real.continuous_sqrt.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).pow 2)))
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have hC₁_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C₁, c • x ∈ C₁ := fun c hc x hx ↦ by
    change Real.sqrt ((c * x 0) ^ 2 + (c * x 1) ^ 2) ≤ c * x 2
    rw [show (c * x 0) ^ 2 + (c * x 1) ^ 2 = c ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    exact mul_le_mul_of_nonneg_left hx hc
  have hC₂_cl : IsClosed C₂ :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter <|
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).neg)
  have hC₂_conv : Convex ℝ C₂ := fun x hx y hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by change a * x 1 + b * y 1 = 0; rw [hx.2.1, hy.2.1]; ring,
      by change a * x 2 + b * y 2 = -(a * x 0 + b * y 0); rw [hx.2.2, hy.2.2]; ring⟩
  have hC₂_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C₂, c • x ∈ C₂ := fun c hc x hx ↦
    ⟨mul_nonneg hc hx.1, by change c * x 1 = 0; rw [hx.2.1, mul_zero],
      by change c * x 2 = -(c * x 0); rw [hx.2.2]; ring⟩
  have hnot_closed : ¬ IsClosed (C₁ + C₂) := fun hcl ↦ by
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let z : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ w₀ + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single 2 1
    have hz_mem : ∀ k : ℕ, z k ∈ C₁ + C₂ := fun k ↦ by
      let s : ℝ := (k : ℝ) + 1
      have hs_pos : 0 < s := by positivity
      let t : ℝ := (s ^ 2 - 1) / (2 * s)
      have ht_nn : 0 ≤ t := div_nonneg (by dsimp [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)
      let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-t, 1, (s ^ 2 + 1) / (2 * s)]
      let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![t, 0, -t]
      have hu : u ∈ C₁ := by
        change Real.sqrt ((-t) ^ 2 + 1 ^ 2) ≤ (s ^ 2 + 1) / (2 * s)
        rw [show (-t) ^ 2 + 1 ^ 2 = ((s ^ 2 + 1) / (2 * s)) ^ 2 by dsimp [t]; field_simp; ring,
          Real.sqrt_sq (by positivity)]
      have huv : u + v = z k := by
        ext i; fin_cases i
        · simp [u, v, z, w₀]
        · simp [u, v, z, w₀]
        · change (s ^ 2 + 1) / (2 * s) + -t = 0 + (1 / s) * 1; dsimp [t]; field_simp; ring
      exact huv ▸ add_mem_add hu ⟨ht_nn, rfl, rfl⟩
    have hz_lim : Tendsto z atTop (𝓝 w₀) := by
      simpa [z] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rcases Set.mem_add.1 (hcl.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem)) with
      ⟨u, hu, v, hv, huv⟩
    have hu0 : u 0 = -v 0 := by
      have h0 : u 0 + v 0 = 0 := by
        simpa [w₀] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) huv
      linarith
    have hu1 : u 1 = 1 := by
      have h1 : u 1 + v 1 = 1 := by
        simpa [w₀] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) huv
      rwa [hv.2.1, add_zero] at h1
    have hu2 : u 2 = v 0 := by
      have h2 : u 2 + v 2 = 0 := by
        simpa [w₀] using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) huv
      rw [hv.2.2] at h2; linarith
    have hineq : Real.sqrt (u 0 ^ 2 + u 1 ^ 2) ≤ u 2 := hu
    rw [hu0, hu1, hu2] at hineq
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((-v 0) ^ 2 + 1 ^ 2), hv.1]) hineq
    rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  let K₁ := Optimization.polarCone C₁; let K₂ := Optimization.polarCone C₂
  have hK₁_polar : Optimization.polarCone K₁ = C₁ :=
    Optimization.polarCone_polarCone ⟨0, by simp [C₁]⟩ hC₁_cl convex_lorentzCone3 hC₁_cone
  have hK₂_polar : Optimization.polarCone K₂ = C₂ :=
    Optimization.polarCone_polarCone ⟨0, by simp [C₂]⟩ hC₂_cl hC₂_conv hC₂_cone
  have hnot_closed_K : ¬ IsClosed (Optimization.polarCone K₁ + Optimization.polarCone K₂) := by
    rwa [hK₁_polar, hK₂_polar]
  exact ⟨K₁, K₂, Optimization.zero_mem_polarCone C₁, Optimization.isClosed_polarCone C₁,
    Optimization.convex_polarCone C₁, fun _ hc _ hx ↦ Optimization.smul_mem_polarCone hc hx,
    Optimization.zero_mem_polarCone C₂, Optimization.isClosed_polarCone C₂,
    Optimization.convex_polarCone C₂, fun _ hc _ hx ↦ Optimization.smul_mem_polarCone hc hx,
    hnot_closed_K,
    fun heq ↦ hnot_closed_K (heq ▸ Optimization.isClosed_polarCone (K₁ ∩ K₂))⟩

private lemma convex_parabolaEpigraph2 :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 ≤ p 1} := by
  intro p hp q hq a b ha hb hab
  change (a * p 0 + b * q 0) ^ 2 ≤ a * p 1 + b * q 1
  have hquad : (a * p 0 + b * q 0) ^ 2 ≤ a * p 0 ^ 2 + b * q 0 ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0))]
  exact hquad.trans (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))

private lemma innerLimitingNormalCone_parabolaEpigraph2_zero :
    innerLimitingNormalCone {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 ≤ p 1} 0 =
      {v | v 0 = 0 ∧ v 1 ≤ 0} := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ^ 2 ≤ p 1}
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₁ := by simp [S₁]
  ext v
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex convex_parabolaEpigraph2 h0,
    mem_frechetNormalCone_iff_of_convex convex_parabolaEpigraph2 h0]
  simp_rw [show ∀ p : EuclideanSpace ℝ (Fin 2), (innerSL ℝ v) (p - 0) = v 0 * p 0 + v 1 * p 1 from
    fun p ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]]
  refine ⟨fun h ↦ ?_, fun ⟨hv0, hv1⟩ p (hp : p 0 ^ 2 ≤ p 1) ↦ ?_⟩
  · have hv1 : v 1 ≤ 0 := by simpa using h (WithLp.toLp 2 ![0, 1]) (by simp)
    refine ⟨?_, hv1⟩
    by_cases hv1_eq : v 1 = 0
    · have hp := h (WithLp.toLp 2 ![v 0, (v 0) ^ 2]) (by simp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hv1_eq, zero_mul, add_zero] at hp
      exact sq_eq_zero_iff.1 (le_antisymm (by rwa [sq]) (sq_nonneg _))
    · by_contra hv0_ne
      let t : ℝ := -(v 0) / (2 * v 1)
      have hp := h (WithLp.toLp 2 ![t, t ^ 2]) (by simp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
      rw [show v 0 * t + v 1 * t ^ 2 = -((v 0) ^ 2) / (4 * v 1) by dsimp [t]; field_simp; ring]
        at hp
      linarith [div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hv0_ne))
        (by linarith [lt_of_le_of_ne hv1 hv1_eq] : 4 * v 1 < 0)]
  · rw [hv0, zero_mul, zero_add]; exact mul_nonpos_of_nonpos_of_nonneg hv1 ((sq_nonneg _).trans hp)

private lemma innerLimitingNormalCone_coord_nonpos (i : Fin 2) :
    innerLimitingNormalCone {p : EuclideanSpace ℝ (Fin 2) | p i ≤ 0} 0 =
      {v | 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0} := by
  have heq : {p : EuclideanSpace ℝ (Fin 2) | p i ≤ 0} = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun j : Fin 2 ↦ if j = i then Set.Iic (0 : ℝ) else Set.univ) := by
    ext p; simp only [Set.mem_ofPred_eq, mem_preimage, mem_univ_pi]
    refine ⟨fun hp j ↦ ?_, fun h ↦ by simpa using h i⟩
    split_ifs with hj
    · exact hj ▸ hp
    · exact mem_univ _
  rw [heq]; ext v; rw [mem_innerLimitingNormalCone_piLp_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hvi, hvj⟩ j ↦ ?_⟩
  · have hi := h i
    simp only [↓reduceIte, PiLp.zero_apply, mem_innerLimitingNormalCone_Iic_iff, le_refl,
      true_and] at hi
    exact hi.1
  · have hj' := h j
    simp only [hj, ↓reduceIte, innerLimitingNormalCone_univ, mem_singleton_iff] at hj'
    exact hj'
  · by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, PiLp.zero_apply, mem_innerLimitingNormalCone_Iic_iff]
      exact ⟨le_rfl, hvi, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
    · simp [hj, hvj j hj]

private lemma isClosed_coord_nonpos (i : Fin 2) :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) | p i ≤ 0} :=
  isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i) continuous_const

private lemma isNormallyRegularAt_coord_nonpos (i : Fin 2) :
    IsNormallyRegularAt {p : EuclideanSpace ℝ (Fin 2) | p i ≤ 0} 0 := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p i ≤ 0} := fun _ hp _ hq _ _ ha hb _ ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)
  exact hconv.isNormallyRegularAt (by simp)

/-- Sharpness of the basic qualification condition in `EuclideanSpace ℝ (Fin 2)`: for the closed,
normally regular sets `S₁ = {p | p 0 ^ 2 ≤ p 1}` and `S₂ = {p | p 1 ≤ 0}` at `0`, the basic
qualification condition fails and `innerLimitingNormalCone (S₁ ∩ S₂) 0` is not contained in
`innerLimitingNormalCone S₁ 0 + innerLimitingNormalCone S₂ 0`. -/
theorem exists_isNormallyRegularAt_inter_not_subset_add :
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ^ 2 ≤ p 1}
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}
    IsClosed S₁ ∧ IsClosed S₂ ∧
      IsNormallyRegularAt S₁ 0 ∧ IsNormallyRegularAt S₂ 0 ∧
      ¬ (innerLimitingNormalCone S₁ 0 ∩ -innerLimitingNormalCone S₂ 0 ⊆ {0}) ∧
      innerLimitingNormalCone (S₁ ∩ S₂) 0 = Set.univ ∧
      ¬ (innerLimitingNormalCone (S₁ ∩ S₂) 0 ⊆
        innerLimitingNormalCone S₁ 0 + innerLimitingNormalCone S₂ 0) := by
  intro S₁ S₂
  have hS₁_cl : IsClosed S₁ := isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hinter_zero : S₁ ∩ S₂ = {0} := by
    ext p; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, by rintro rfl; simp [S₁, S₂]⟩
    have hp1_zero : p 1 = 0 := le_antisymm hp2 ((sq_nonneg (p 0)).trans hp1)
    have hp0_zero : p 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (hp1_zero ▸ hp1) (sq_nonneg _))
    ext i; fin_cases i <;> assumption
  have hnot_bq : ¬ (innerLimitingNormalCone S₁ 0 ∩ -innerLimitingNormalCone S₂ 0 ⊆ {0}) :=
    fun hsub ↦ by
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
      have hw1 : w ∈ innerLimitingNormalCone S₁ 0 := by
        rw [innerLimitingNormalCone_parabolaEpigraph2_zero]; simp [w]
      have hw2 : w ∈ -innerLimitingNormalCone S₂ 0 := by
        rw [Set.mem_neg, innerLimitingNormalCone_coord_nonpos 1]; simp [w]
      have hcoord : w 1 = 0 :=
        congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (mem_singleton_iff.1 (hsub ⟨hw1, hw2⟩))
      simp [w] at hcoord
  have huniv : innerLimitingNormalCone (S₁ ∩ S₂) 0 = Set.univ := by
    rw [hinter_zero, innerLimitingNormalCone_singleton_self]
  refine ⟨hS₁_cl, isClosed_coord_nonpos 1, convex_parabolaEpigraph2.isNormallyRegularAt (by simp),
    isNormallyRegularAt_coord_nonpos 1, hnot_bq, huniv, fun hsub ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  rcases Set.mem_add.1 (hsub (huniv ▸ mem_univ e₀)) with ⟨u₁, hu₁, u₂, hu₂, heq⟩
  rw [innerLimitingNormalCone_parabolaEpigraph2_zero] at hu₁
  rw [innerLimitingNormalCone_coord_nonpos 1] at hu₂
  have hc0 : (u₁ + u₂) 0 = e₀ 0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  simp [e₀, hu₁.1, hu₂.2 0 (by decide)] at hc0

/-- Curved non-polyhedral positive witness on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses
of the normal cone intersection rule. -/
theorem exists_curved_normalCone_inter_eq_add_witness :
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ^ 2 ≤ p 1}
    let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0}
    IsClosed S₁ ∧ IsClosed H₁ ∧
      IsNormallyRegularAt S₁ 0 ∧ IsNormallyRegularAt H₁ 0 ∧
      innerLimitingNormalCone S₁ 0 ∩ -innerLimitingNormalCone H₁ 0 ⊆ {0} ∧
      IsNormallyRegularAt (S₁ ∩ H₁) 0 ∧
      innerLimitingNormalCone (S₁ ∩ H₁) 0 = {v | 0 ≤ v 0 ∧ v 1 ≤ 0} ∧
      WithLp.toLp 2 ![1, -1] ∈ innerLimitingNormalCone (S₁ ∩ H₁) 0 ∧
      WithLp.toLp 2 ![-1, 1] ∉ innerLimitingNormalCone (S₁ ∩ H₁) 0 := by
  intro S₁ H₁
  have hS₁_cl : IsClosed S₁ := isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hH₁_cl : IsClosed H₁ := isClosed_coord_nonpos 0
  have hreg₁ : IsNormallyRegularAt S₁ 0 := convex_parabolaEpigraph2.isNormallyRegularAt (by simp)
  have hregH : IsNormallyRegularAt H₁ 0 := isNormallyRegularAt_coord_nonpos 0
  have hbq : innerLimitingNormalCone S₁ 0 ∩ -innerLimitingNormalCone H₁ 0 ⊆ {0} := by
    intro v ⟨hv1, hv2⟩
    rw [innerLimitingNormalCone_parabolaEpigraph2_zero] at hv1
    rw [Set.mem_neg, innerLimitingNormalCone_coord_nonpos 0] at hv2
    rw [mem_singleton_iff]; ext i; fin_cases i
    · exact hv1.1
    · simpa using hv2.2 1 (by decide)
  have hreg_inter :=
    isNormallyRegularAt_inter_of_inter_neg_subset_zero hS₁_cl hH₁_cl hreg₁ hregH hbq
  have hcone_inter : innerLimitingNormalCone (S₁ ∩ H₁) 0 = {v | 0 ≤ v 0 ∧ v 1 ≤ 0} := by
    rw [innerLimitingNormalCone_inter_eq_add_of_isNormallyRegularAt hS₁_cl hH₁_cl hreg₁ hregH hbq,
      innerLimitingNormalCone_parabolaEpigraph2_zero, innerLimitingNormalCone_coord_nonpos 0]
    ext v; refine ⟨fun hv ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ?_⟩
    · rcases Set.mem_add.1 hv with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      exact ⟨by change 0 ≤ u₁ 0 + u₂ 0; rw [hu₁.1, zero_add]; exact hu₂.1,
        by change u₁ 1 + u₂ 1 ≤ 0; rw [hu₂.2 1 (by decide), add_zero]; exact hu₁.2⟩
    · refine Set.mem_add.2 ⟨WithLp.toLp 2 ![0, v 1], ⟨by simp, by simpa using hv1⟩,
        WithLp.toLp 2 ![v 0, 0], ⟨by simpa using hv0, fun j hj ↦ ?_⟩, ?_⟩
      · fin_cases j
        · exact absurd rfl hj
        · simp
      · ext i; fin_cases i <;> simp
  refine ⟨hS₁_cl, hH₁_cl, hreg₁, hregH, hbq, hreg_inter, hcone_inter, ?_, ?_⟩ <;>
    · rw [hcone_inter]; simp

end Witnesses

end VariationalAnalysis
