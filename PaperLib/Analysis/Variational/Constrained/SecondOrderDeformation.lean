module

public import PaperLib.Analysis.Variational.Constrained.LocalDeformation
public import PaperLib.Topology.Dimension.OpenNullhomotopy

/-!
# Global Multi-Patch Second-Order Deformation on $S_\mu$

Finite-multiplicity patching of local parametric second-order deformations (following
Fang--Ghoussoub 1994 and Borthwick--Chang--Jeanjean--Soave 2024) on the Hilbert constraint
manifold $S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Lattice cover multiplicity lower bound**
   (`ConstrainedVariational.two_le_latticeCoverMultiplicity`):
   every dimension $n \in \mathbb{N}$ satisfies $2 \le \mathrm{latticeCoverMultiplicity}(n)$.
2. **Global multi-patch parametric second-order deformation**
   (`ConstrainedVariational.exists_global_secondOrderDeformation`):
   given a closed domain $D \subseteq \mathbb{R}^n$, a compact subset $K_2 \subseteq D$ mapped by
   $f : D \to S_\mu$ into $B(0, R - 1)$ on whose points $D^2\phi(f(y))$ is uniformly
   $\beta$-negative definite on tangent subspaces of rank $\ge n + 1$, and parameters
   $\delta \in (0, \delta_3]$ and $\nu > 0$, finite-multiplicity Euclidean ball covering patches
   `ConstrainedVariational.exists_local_secondOrderDeformation` into a global continuous map
   $\hat{f} : D \to S_\mu$ fixing $D \setminus N_\nu(K_2)$, non-increasing $\phi$, dropping $\phi$
   strictly by $\beta \delta^2 / (864 N(n)^2)$ on $K_2$, and satisfying
   $\|\hat{f}(x) - f(x)\| \le \delta / 2$.

## Main declarations

- `ConstrainedVariational.two_le_latticeCoverMultiplicity`.
- `ConstrainedVariational.exists_global_secondOrderDeformation`.
-/

public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace Topology
open PaperLib.ConstrainedVariational

namespace ConstrainedVariational

/-! ### Lattice cover multiplicity lower bound -/

section MultiplicityBound

/-- For every dimension $n \in \mathbb{N}$, the lattice cover multiplicity
`latticeCoverMultiplicity n` is at least $2$. -/
theorem two_le_latticeCoverMultiplicity (n : ℕ) :
    2 ≤ latticeCoverMultiplicity n := by
  rw [latticeCoverMultiplicity_def]
  have h1 : 1 ≤ (Nat.floor (2 * Real.sqrt (n + 1 : ℝ)) + 1) ^ n :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  omega

end MultiplicityBound

/-! ### Global multi-patch second-order deformation -/

section GlobalSecondOrderDeformation

private lemma delta3_le_linear_term {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (n : ℕ) (R μ α β M K : ℝ) :
    delta3 φ n R μ α β M K ≤ β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ))) := by
  rw [delta3_def]
  split_ifs
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact min_le_left _ _

private lemma exists_filtered_ball_cover {n : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK₂_ne : K₂.Nonempty) (hK₂ : IsCompact K₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      (K₂ ⊆ ⋃ c ∈ S, Metric.ball c (ε / 4)) ∧
      (∀ c ∈ S, (K₂ ∩ Metric.ball c (ε / 4)).Nonempty) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T ⊆ S →
        latticeCoverMultiplicity n ≤ T.card →
        (⋂ c ∈ T, Metric.closedBall c (ε / 2)) = ∅ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{(0 : EuclideanSpace ℝ (Fin 0))}, ?_, ?_, ?_⟩
    · intro x _
      refine mem_iUnion₂.mpr ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [Subsingleton.elim x 0, mem_ball, dist_self]
      linarith
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      obtain ⟨y, hy⟩ := hK₂_ne
      refine ⟨y, hy, ?_⟩
      rw [Subsingleton.elim y 0, mem_ball, dist_self]
      linarith
    · intro T hTS hTcard
      have hle : T.card ≤ 1 := (Finset.card_le_card hTS).trans (by simp)
      rw [latticeCoverMultiplicity_zero] at hTcard
      omega
  · obtain ⟨S₀, hS₀_cov, _, hS₀_mult⟩ :=
      exists_finite_ball_cover_multiplicity_le hn hK₂ hε
    let S := S₀.filter (fun c ↦ (K₂ ∩ Metric.ball c (ε / 4)).Nonempty)
    refine ⟨S, fun y hy ↦ ?_, fun c hc ↦ (Finset.mem_filter.mp hc).2,
      fun T hTS hTcard ↦ hS₀_mult T (hTS.trans (Finset.filter_subset _ S₀)) hTcard⟩
    obtain ⟨c, hcS₀, hyc⟩ := mem_iUnion₂.mp (hS₀_cov hy)
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS₀, ⟨y, hy, hyc⟩⟩, hyc⟩

private lemma exists_subspace_finrank_eq_of_le_rank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (m : ℕ) (h : (m : Cardinal) ≤ Module.rank ℝ W) :
    ∃ W' : Submodule ℝ E, W' ≤ W ∧ FiniteDimensional ℝ W' ∧ Module.finrank ℝ W' = m := by
  obtain ⟨f, hf_li⟩ := exists_linearIndependent_of_le_rank h
  let Z_sub : Submodule ℝ W := Submodule.span ℝ (Set.range f)
  let Z : Submodule ℝ E := Z_sub.map W.subtype
  have hZsub_fd : FiniteDimensional ℝ Z_sub :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hZ_fd : FiniteDimensional ℝ Z := Module.Finite.map Z_sub W.subtype
  refine ⟨Z, ?_, hZ_fd, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · rw [Submodule.finrank_map_subtype_eq]
    simpa using finrank_span_eq_card hf_li

private lemma global_secondOrderDeformation_step
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = n + 1)
    (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsClosed D)
    {f_curr : D → E} (hf_cont : Continuous f_curr)
    (hf_mem : ∀ x : D, f_curr x ∈ constraintManifold ι μ)
    (c : EuclideanSpace ℝ (Fin n)) {ε_cov : ℝ} (hε_cov : 0 < ε_cov)
    (hf_ball : ∀ x : D, x.1 ∈ Metric.closedBall c (ε_cov / 4) →
      f_curr x ∈ Metric.ball u₀ (delta3 φ n R μ α β M K / 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (delta3 φ n R μ α β M K)) :
    ∃ f_next : D → E,
      Continuous f_next ∧
      (∀ x : D, f_next x ∈ constraintManifold ι μ) ∧
      (∀ x : D, x.1 ∉ Metric.ball c (ε_cov / 2) → f_next x = f_curr x) ∧
      (∀ x : D, φ (f_next x) ≤ φ (f_curr x)) ∧
      (∀ x : D, x.1 ∈ Metric.closedBall c (ε_cov / 4) →
        φ (f_next x) < φ (f_curr x) -
          β * δ ^ 2 / (864 * (latticeCoverMultiplicity n : ℝ) ^ 2)) ∧
      (∀ x : D, ‖f_next x - f_curr x‖ ≤ δ / (2 * (latticeCoverMultiplicity n : ℝ))) := by
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall c (ε_cov / 4) ∩ D
  have hK₁_sub : K₁ ⊆ D := inter_subset_right
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall c (ε_cov / 4)).inter_right hD
  obtain ⟨ν₀, hν₀_pos, h34⟩ := exists_local_secondOrderDeformation ι hι_inj hι_norm hR hμ hα hβ
    hM hK_ge hφ hHol hK hu₀ hW_dim hW_le hW_neg hD hK₁_sub hK₁_comp hf_cont hf_mem
    fun x hx ↦ hf_ball x hx.1
  let ν : ℝ := min (ν₀ / 2) (ε_cov / 8)
  have hν_mem : ν ∈ Set.Ioo 0 ν₀ :=
    ⟨lt_min (half_pos hν₀_pos) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hν₀_pos)⟩
  set N : ℝ := (latticeCoverMultiplicity n : ℝ)
  have hN_ge : (2 : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast two_le_latticeCoverMultiplicity n
  have hN_pos : 0 < N := by linarith
  set δ₃ : ℝ := delta3 φ n R μ α β M K
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have hδ₃_pos : 0 < δ₃ := delta3_pos φ n hR hμ hβ.1 hM hK_pos
  let t : ℝ := δ / (6 * N)
  have ht_pos : 0 < t := div_pos hδ.1 (by positivity)
  have ht_le : t ≤ δ₃ / 12 := calc
    t = δ / (6 * N) := rfl
    _ ≤ δ₃ / (6 * 2) := by gcongr; exact hδ.2
    _ = δ₃ / 12 := by ring
  have ht_lt_two_mu : t < 2 * μ / R := by
    have hsn : (2 : ℝ) ≤ 1 + Real.sqrt (n + 1 : ℝ) := by
      have := Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n] :
        (1 : ℝ) ≤ n + 1)
      rw [Real.sqrt_one] at this; linarith
    have hden : 24 * R ≤ 12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)) := by
      have : 2 * 1 ≤ K * (1 + Real.sqrt (n + 1 : ℝ)) := by nlinarith
      nlinarith [show 0 < R by linarith]
    have hlin1 : δ₃ ≤ β * μ / (24 * R) := (delta3_le_linear_term φ n R μ α β M K).trans
      (div_le_div_of_nonneg_left (mul_nonneg hβ.1.le hμ.le) (by positivity) hden)
    have hlin2 : β * μ / (24 * R) < μ / (24 * R) :=
      div_lt_div_of_pos_right (mul_lt_of_lt_one_left hμ hβ.2) (by positivity)
    have hlt1 : δ₃ / 12 < μ / (288 * R) := by
      have : (μ / (24 * R)) / 12 = μ / (288 * R) := by ring
      linarith
    have hlt2 : μ / (288 * R) < 2 * μ / R := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hμ, show 0 < R by linarith]
    exact ht_le.trans_lt (hlt1.trans hlt2)
  have ht_lt_tmax : t < maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ := by
    rw [maxTravelTime_def]
    exact lt_min (by convert ht_lt_two_mu using 1; ring)
      (by rw [show (δ₃ - δ₃ / 2) / (1 + 1) = δ₃ / 4 by ring]; linarith [ht_le, hδ₃_pos])
  let t₀ : ℝ := t / 2
  have ht₀_lt : t₀ < t := half_lt_self ht_pos
  obtain ⟨η, hη_cont, hη_mem, hη_fix, hη_decr, hη_drop, hη_disp⟩ :=
    h34 ν hν_mem t₀ ⟨half_pos ht_pos, ht₀_lt.trans ht_lt_tmax⟩
  have hnbhd_sub : openNbhd K₁ ν ⊆ Metric.ball c (ε_cov / 2) := fun z hz ↦ by
    obtain ⟨y, hyK₁, hzy⟩ := mem_openNbhd_iff.mp hz
    rw [mem_ball]
    linarith [dist_triangle z y c, mem_closedBall.mp hyK₁.1, hzy.trans_le (min_le_right _ _)]
  have ht_Icc : t ∈ Set.Icc 0 (maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃) :=
    ⟨ht_pos.le, ht_lt_tmax.le⟩
  refine ⟨fun x ↦ η (t, x),
    hη_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht_Icc, mem_univ x⟩,
    fun x ↦ hη_mem t ht_Icc x,
    fun x hx ↦ hη_fix t ht_Icc x (Or.inr fun hmem ↦ hx (hnbhd_sub hmem)),
    fun x ↦ hη_decr t ⟨ht_pos.le, ht_lt_tmax⟩ x, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hdrop := hη_drop t ⟨ht₀_lt.le, ht_lt_tmax⟩ x ⟨hx, x.2⟩
    have hsq : (β / 24) * t ^ 2 = β * δ ^ 2 / (864 * N ^ 2) := by dsimp only [t]; ring
    linarith
  · have hdisp := hη_disp t ht_Icc x
    have hmul : 3 * t = δ / (2 * N) := by dsimp only [t]; ring
    linarith

/-- Global multi-patch parametric second-order deformation on $S_\mu$: given real Hilbert spaces
$E, H$, an injective continuous linear map $\iota : E \to_L H$ with $\|\iota\| \le 1$, parameters
$n \in \mathbb{N}$, $R > 1$, $\mu > 0$, $\alpha \in (0, 1]$, $\beta \in (0, 1)$, $M > 0$,
$K \ge 1$, a $C^2$ functional $\phi : E \to \mathbb{R}$ with $\alpha$-Hölder first and second
derivatives (constant $M$) on $B(0, R)$ and $\|D^2\phi(u)\|, \|\phi'(u)\| \le K$ on
$B(0, R) \cap S_\mu$, a closed set $D \subseteq \mathbb{R}^n$, a compact subset
$K_2 \subseteq D$, and a continuous map $f : D \to S_\mu$ with $f(K_2) \subseteq B(0, R - 1)$ such
that at every $y \in K_2$, $D^2\phi(f(y))$ is uniformly $\beta$-negative definite on a tangent
subspace $W \le T_{f(y)} S_\mu$ of rank $\ge n + 1$, for every $\delta \in (0, \delta_3]$ and
$\nu > 0$ there exists a continuous map $\hat{f} : D \to S_\mu$ equal to $f$ outside $N_\nu(K_2)$,
non-increasing $\phi$ on $D$, dropping $\phi$ strictly by
$\beta \delta^2 / (864 \, \mathrm{latticeCoverMultiplicity}(n)^2)$ on $K_2$, and satisfying
$\|\hat{f}(x) - f(x)\| \le \delta / 2$ for all $x \in D$. -/
theorem exists_global_secondOrderDeformation
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {D K₂ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsClosed D)
    (hK₂_sub : K₂ ⊆ D) (hK₂ : IsCompact K₂)
    {f : D → E} (hf_cont : Continuous f) (hf_mem : ∀ x : D, f x ∈ constraintManifold ι μ)
    (hf_ball : ∀ x : D, x.1 ∈ K₂ → f x ∈ Metric.ball 0 (R - 1))
    (hW : ∀ y : D, y.1 ∈ K₂ → ∃ W : Submodule ℝ E, W ≤ tangentSubspace ι (f y) ∧
      ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ W ∧
      ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ (f y) w w < -β * ‖w‖ ^ 2)
    {δ ν : ℝ} (hδ : δ ∈ Set.Ioc 0 (delta3 φ n R μ α β M K)) (hν : 0 < ν) :
    ∃ f_hat : D → E,
      Continuous f_hat ∧
      (∀ x : D, f_hat x ∈ constraintManifold ι μ) ∧
      (∀ x : D, x.1 ∉ openNbhd K₂ ν → f_hat x = f x) ∧
      (∀ x : D, φ (f_hat x) ≤ φ (f x)) ∧
      (∀ x : D, x.1 ∈ K₂ →
        φ (f_hat x) < φ (f x) - β * δ ^ 2 / (864 * (latticeCoverMultiplicity n : ℝ) ^ 2)) ∧
      (∀ x : D, ‖f_hat x - f x‖ ≤ δ / 2) := by
  classical
  by_cases hK₂_empty : K₂ = ∅
  · refine ⟨f, hf_cont, hf_mem, fun _ _ ↦ rfl, fun _ ↦ le_rfl, fun x hx ↦ ?_, fun _ ↦ ?_⟩
    · simp [hK₂_empty] at hx
    · rw [sub_self, norm_zero]; exact (half_pos hδ.1).le
  · have hK₂_ne : K₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₂_empty
    set N_nat : ℕ := latticeCoverMultiplicity n
    set N : ℝ := (N_nat : ℝ)
    have hN_ge : 2 ≤ N_nat := two_le_latticeCoverMultiplicity n
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < N_nat)
    obtain ⟨R_K, hK₂_ball⟩ := hK₂.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let K_nbhd : Set D := Subtype.val ⁻¹' (Metric.closedBall 0 (max R_K 0 + 1) ∩ D)
    have hf_uc : UniformContinuousOn f K_nbhd :=
      (hD.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((isCompact_closedBall 0 (max R_K 0 + 1)).inter_right hD)).uniformContinuousOn_of_continuous
        hf_cont.continuousOn
    obtain ⟨η_u, hη_u_pos, hη_u⟩ :=
      Metric.uniformContinuousOn_iff.mp hf_uc (δ / (4 * N)) (div_pos hδ.1 (by positivity))
    let ε_cov : ℝ := min (min (η_u / 2) 1) ν
    have hε_cov_pos : 0 < ε_cov := lt_min (lt_min (half_pos hη_u_pos) zero_lt_one) hν
    obtain ⟨S, hS_cov, hS_meet, hS_mult⟩ := exists_filtered_ball_cover hK₂_ne hK₂ hε_cov_pos
    have hmult_bound : ∀ (T : Finset (EuclideanSpace ℝ (Fin n))), T ⊆ S → ∀ x : D,
        (T.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2))).card ≤ N_nat - 1 := by
      intro T hTS x
      by_contra hgt
      push Not at hgt
      have hcard : latticeCoverMultiplicity n ≤
          (T.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2))).card := by
        dsimp only [N_nat] at hgt hN_ge; omega
      have hemp := hS_mult _ ((Finset.filter_subset _ T).trans hTS) hcard
      have hx_mem : x.1 ∈ ⋂ c' ∈ T.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2)),
          Metric.closedBall c' (ε_cov / 2) :=
        mem_iInter₂.mpr fun c' hc' ↦ (Finset.mem_filter.mp hc').2
      rw [hemp] at hx_mem; exact hx_mem
    have hind : ∀ S' : Finset (EuclideanSpace ℝ (Fin n)), S' ⊆ S →
        ∃ f_curr : D → E,
          Continuous f_curr ∧
          (∀ x : D, f_curr x ∈ constraintManifold ι μ) ∧
          (∀ x : D, x.1 ∉ (⋃ c ∈ S', Metric.ball c (ε_cov / 2)) → f_curr x = f x) ∧
          (∀ x : D, φ (f_curr x) ≤ φ (f x)) ∧
          (∀ x : D, (∃ c ∈ S', x.1 ∈ Metric.closedBall c (ε_cov / 4)) →
            φ (f_curr x) < φ (f x) - β * δ ^ 2 / (864 * N ^ 2)) ∧
          (∀ x : D, ‖f_curr x - f x‖ ≤
            ((S'.filter (fun c ↦ x.1 ∈ Metric.closedBall c (ε_cov / 2))).card : ℝ) *
              (δ / (2 * N))) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨f, hf_cont, hf_mem, fun _ _ ↦ rfl, fun _ ↦ le_rfl,
          fun _ ⟨_, hc, _⟩ ↦ by simp at hc, fun x ↦ by simp⟩
      | @insert c S' hc_not ih =>
        intro hsub
        have hcS : c ∈ S := hsub (Finset.mem_insert_self c S')
        have hS'_sub : S' ⊆ S := (Finset.subset_insert c S').trans hsub
        obtain ⟨f_curr, hfc_cont, hfc_mem, hfc_fix, hfc_decr, hfc_drop, hfc_disp⟩ := ih hS'_sub
        obtain ⟨y_c, hy_c_K₂, hy_c_ball⟩ := hS_meet c hcS
        let y_cD : D := ⟨y_c, hK₂_sub hy_c_K₂⟩
        have hy_c_mem_nbhd : y_cD ∈ K_nbhd := by
          refine ⟨?_, y_cD.2⟩
          rw [mem_closedBall]
          linarith [mem_closedBall.mp (hK₂_ball hy_c_K₂), le_max_left R_K 0]
        obtain ⟨W₀, hW₀_le, hW₀_rank, hW₀_neg⟩ := hW y_cD hy_c_K₂
        obtain ⟨W, hW_sub, _, hW_dim⟩ := exists_subspace_finrank_eq_of_le_rank W₀ (n + 1) hW₀_rank
        have hf_curr_ball : ∀ x : D, x.1 ∈ Metric.closedBall c (ε_cov / 4) →
            f_curr x ∈ Metric.ball (f y_cD) (delta3 φ n R μ α β M K / 2) := by
          intro x hx_cb
          have hdist_xy : dist x.1 y_c < ε_cov / 2 := by
            linarith [dist_triangle x.1 c y_c, dist_comm c y_c,
              mem_closedBall.mp hx_cb, mem_ball.mp hy_c_ball]
          have hε_lt_ηu : ε_cov / 2 < η_u := by
            linarith [(min_le_left (min (η_u / 2) 1) ν).trans (min_le_left (η_u / 2) 1)]
          have hx_mem_nbhd : x ∈ K_nbhd := by
            refine ⟨?_, x.2⟩
            rw [mem_closedBall]
            linarith [mem_closedBall.mp (hK₂_ball hy_c_K₂), dist_triangle x.1 y_c 0,
              (min_le_left (min (η_u / 2) 1) ν).trans (min_le_right (η_u / 2) 1),
              le_max_left R_K 0]
          have hfx_diff : ‖f x - f y_cD‖ < δ / (4 * N) := by
            rw [← dist_eq_norm]
            exact hη_u x hx_mem_nbhd y_cD hy_c_mem_nbhd (hdist_xy.trans hε_lt_ηu)
          have hfc_diff : ‖f_curr x - f x‖ ≤ ((N : ℝ) - 1) * (δ / (2 * N)) := by
            have hcard :
                ((S'.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2))).card : ℝ) ≤
                  N - 1 := by
              have h2 : (1 : ℕ) ≤ N_nat := by omega
              dsimp only [N]; rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub h2]
              exact_mod_cast hmult_bound S' hS'_sub x
            exact (hfc_disp x).trans (mul_le_mul_of_nonneg_right hcard (by positivity [hδ.1]))
          have htri : ‖f_curr x - f y_cD‖ < δ / 2 := by
            have h1 := (norm_add_le (f_curr x - f x) (f x - f y_cD)).trans_eq'
              (by rw [sub_add_sub_cancel])
            have hval : ((N : ℝ) - 1) * (δ / (2 * N)) + δ / (4 * N) = δ / 2 - δ / (4 * N) := by
              field_simp [hN_pos.ne']; ring
            linarith [div_pos hδ.1 (by positivity : 0 < 4 * N)]
          rw [mem_ball, dist_eq_norm]
          exact htri.trans_le (div_le_div_of_nonneg_right hδ.2 (by norm_num))
        obtain ⟨f_next, hfn_cont, hfn_mem, hfn_fix, hfn_decr, hfn_drop, hfn_disp⟩ :=
          global_secondOrderDeformation_step ι hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ hHol hK
            ⟨hf_ball y_cD hy_c_K₂, hf_mem y_cD⟩ hW_dim (hW_sub.trans hW₀_le)
            (fun w hw ↦ hW₀_neg w (hW_sub hw)) hD hfc_cont hfc_mem c hε_cov_pos hf_curr_ball hδ
        refine ⟨f_next, hfn_cont, hfn_mem, fun x hx ↦ ?_, fun x ↦ (hfn_decr x).trans (hfc_decr x),
          fun x ⟨c', hc', hxcb⟩ ↦ ?_, fun x ↦ ?_⟩
        · rw [hfn_fix x fun hm ↦ hx (mem_iUnion₂.mpr ⟨c, Finset.mem_insert_self c S', hm⟩),
            hfc_fix x fun hm ↦ by
              obtain ⟨c', hc', hmem⟩ := mem_iUnion₂.mp hm
              exact hx (mem_iUnion₂.mpr ⟨c', Finset.mem_insert_of_mem hc', hmem⟩)]
        · rcases Finset.mem_insert.mp hc' with rfl | hc'S'
          · exact (hfn_drop x hxcb).trans_le (sub_le_sub_right (hfc_decr x) _)
          · exact (hfn_decr x).trans_lt (hfc_drop x ⟨c', hc'S', hxcb⟩)
        · by_cases hmem : x.1 ∈ Metric.closedBall c (ε_cov / 2)
          · have hfilter :
                (insert c S').filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2)) =
                  insert c (S'.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2))) := by
              rw [Finset.filter_insert]; split_ifs; rfl
            have hc_not_f : c ∉ S'.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2)) :=
              fun h ↦ hc_not (Finset.mem_filter.mp h).1
            rw [hfilter, Finset.card_insert_of_notMem hc_not_f]; push_cast
            have h1 := (norm_add_le (f_next x - f_curr x) (f_curr x - f x)).trans_eq'
              (by rw [sub_add_sub_cancel])
            linarith [hfn_disp x, hfc_disp x]
          · have hfilter :
                (insert c S').filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2)) =
                  S'.filter (fun c' ↦ x.1 ∈ Metric.closedBall c' (ε_cov / 2)) := by
              rw [Finset.filter_insert]; split_ifs; rfl
            rw [hfn_fix x fun hm ↦ hmem (ball_subset_closedBall hm), hfilter]
            exact hfc_disp x
    obtain ⟨f_hat, hfh_cont, hfh_mem, hfh_fix, hfh_decr, hfh_drop, hfh_disp⟩ := hind S Subset.rfl
    refine ⟨f_hat, hfh_cont, hfh_mem, fun x hx ↦ hfh_fix x fun hm ↦ ?_, hfh_decr,
      fun x hxK₂ ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp hm
      obtain ⟨y_c, hy_c_K₂, hy_c_ball⟩ := hS_meet c hcS
      have hdist : dist x.1 y_c < ν := by
        linarith [dist_triangle x.1 c y_c, mem_ball.mp hxc,
          dist_comm y_c c ▸ mem_ball.mp hy_c_ball, min_le_right (min (η_u / 2) 1) ν]
      exact hx (mem_openNbhd_iff.mpr ⟨y_c, hy_c_K₂, hdist⟩)
    · obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp (hS_cov hxK₂)
      exact hfh_drop x ⟨c, hcS, ball_subset_closedBall hxc⟩
    · have hcard_real :
          ((S.filter (fun c ↦ x.1 ∈ Metric.closedBall c (ε_cov / 2))).card : ℝ) ≤ N := by
        dsimp only [N]
        exact_mod_cast (hmult_bound S Subset.rfl x).trans (Nat.sub_le N_nat 1)
      calc ‖f_hat x - f x‖
          ≤ ((S.filter (fun c ↦ x.1 ∈ Metric.closedBall c (ε_cov / 2))).card : ℝ) *
              (δ / (2 * N)) := hfh_disp x
        _ ≤ N * (δ / (2 * N)) := mul_le_mul_of_nonneg_right hcard_real (by positivity [hδ.1])
        _ = δ / 2 := by field_simp [hN_pos.ne']

end GlobalSecondOrderDeformation

end ConstrainedVariational
