module

public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.CATZeroSplitting.Barycenter
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Hilbert-to-Hadamard Kirszbraun Lipschitz Extension Theorem

Lang--Schroeder's generalization of Kirszbraun's Lipschitz extension theorem (Theorem A of
Lang--Schroeder, *Geom. Funct. Anal.* 7 (1997), 535--560) for maps from a real inner product space
`E` into a complete $\mathrm{CAT}(0)$ (Hadamard) metric space `Y`.

1. **Finite Hilbert-to-Hadamard One-Point Extension and Ball Intersection**:
   - `InnerProductSpace.exists_catZero_dist_le_mul`: given a nonempty finite family `(x i, y i)`
     with `x i : E`, `y i : Y`, and `dist (y i) (y j) ≤ K * dist (x i) (x j)` (`0 ≤ K`), every
     `x₀ : E` admits `y₀ : Y` satisfying `dist y₀ (y i) ≤ K * dist x₀ (x i)` for all `i ∈ s`.
     The proof minimizes the $1$-strongly geodesically convex squared-excess functional
     $z \mapsto \max_{i \in s} (d(z, y_i)^2 - d(x_0, x_i)^2)$ on the complete $\mathrm{CAT}(0)$
     space `Y`, applies geometric Hahn--Banach separation in $\mathbb{R}^s$ to extract convex
     weights $\lambda_i \ge 0$ ($\sum_i \lambda_i = 1$), and bounds the weighted variance at the
     Sturm/Cartan $L^2$-barycenter `Metric.catZeroBarycenter` via Sturm's variance inequality and
     inner-product polarization in `E`.
   - `InnerProductSpace.nonempty_biInter_closedBall_catZero_of_dist_le`: finite closed-ball
     intersection property from a real inner product space into a Hadamard space.
2. **Hadamard Finite-Intersection Property and Arbitrary Ball Families**:
   - `Metric.nonempty_iInter_of_finite_inter_isClosed_isGeodesicallyConvex`: any family of closed
     geodesically convex subsets of a complete $\mathrm{CAT}(0)$ space with a bounded member and
     nonempty finite subintersections has nonempty total intersection.
   - `InnerProductSpace.nonempty_iInter_closedBall_catZero_of_dist_le`: infinite Hilbert-to-Hadamard
     ball-intersection property.
   - `LipschitzOnWith.exists_mem_closed_isGeodesicallyConvex_dist_le`: one-point Lipschitz
     extension into any closed geodesically convex target subset of `Y`.
3. **Global Hilbert-to-Hadamard Kirszbraun Extension Theorem**:
   - `LipschitzOnWith.exists_catZero_kirszbraun_extension_closed_isGeodesicallyConvex`,
     `LipschitzOnWith.exists_catZero_kirszbraun_extension`,
     `InnerProductSpace.exists_catZero_dist_le_mul_extension`,
     `InnerProductSpace.exists_catZero_lipschitzWith_extension_subtype`.
4. **Nontrivial Positive and Negative Witnesses**:
   - `Metric.exists_hyperboloid_kirszbraun_extension_euclidean_fin_two`: positive witness extending
     a non-linear $1$-Lipschitz map from a three-point subset of `EuclideanSpace ℝ (Fin 2)` to
     the hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`.
   - `Metric.exists_lipschitzOnWith_hyperboloid_fin_two_no_extension`: negative witness showing
     that the inner-product domain hypothesis cannot be replaced by a Hadamard space: an
     equilateral triangle in `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` mapped
     isometrically into `EuclideanSpace ℝ (Fin 2)` admits no global $1$-Lipschitz extension.

## Main declarations

- `InnerProductSpace.exists_catZero_dist_le_mul`,
  `InnerProductSpace.nonempty_biInter_closedBall_catZero_of_dist_le`.
- `Metric.nonempty_iInter_of_finite_inter_isClosed_isGeodesicallyConvex`,
  `InnerProductSpace.nonempty_iInter_closedBall_catZero_of_dist_le`,
  `LipschitzOnWith.exists_mem_closed_isGeodesicallyConvex_dist_le`.
- `LipschitzOnWith.exists_catZero_kirszbraun_extension_closed_isGeodesicallyConvex`,
  `LipschitzOnWith.exists_catZero_kirszbraun_extension`,
  `InnerProductSpace.exists_catZero_dist_le_mul_extension`,
  `InnerProductSpace.exists_catZero_lipschitzWith_extension_subtype`.
- `Metric.exists_hyperboloid_kirszbraun_extension_euclidean_fin_two`,
  `Metric.exists_lipschitzOnWith_hyperboloid_fin_two_no_extension`.

## Formalization notes

None.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Set Topology
open scoped NNReal RealInnerProductSpace BigOperators

section FiniteHadamardKirszbraun

namespace InnerProductSpace

/-- Continuity of a finite nonempty pointwise supremum of continuous real-valued functions. -/
private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : α → ι → ℝ} (hf : ∀ i ∈ s, Continuous (fun a ↦ f a i)) :
    Continuous (fun a ↦ s.sup' hs (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i (Finset.mem_singleton_self i)
    · have h1 : Continuous (fun a ↦ f a i) := hf i (Finset.mem_insert_self i t)
      have h2 : Continuous (fun a ↦ t.sup' ht (f a)) :=
        ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sup'_insert ht] using h1.sup h2

/-- Attainment of the global infimum of a continuous $1$-strongly geodesically convex functional
$\Phi : Y \to \mathbb{R}$ on a complete $\mathrm{CAT}(0)$ metric space. -/
private lemma exists_global_min_of_geodesic_strong_convex {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {Φ : Y → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bdd : BddBelow (range Φ))
    (hΦ_conv : ∀ (z₁ z₂ : Y) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Φ (TauCeti.catZeroGeodesic z₁ z₂ t) + t * (1 - t) * dist z₁ z₂ ^ 2 ≤
        (1 - t) * Φ z₁ + t * Φ z₂) :
    ∃ z₀ : Y, ∀ z : Y, Φ z₀ ≤ Φ z := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set M := sInf (range Φ)
  have hne_rng : (range Φ).Nonempty := ⟨Φ y₀, y₀, rfl⟩
  have hM_le (z : Y) : M ≤ Φ z := csInf_le hΦ_bdd ⟨z, rfl⟩
  have hex_seq (n : ℕ) : ∃ z : Y, Φ z < M + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne_rng
      (lt_add_of_pos_right M (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨z, hz⟩
  choose u hu using hex_seq
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid := hΦ_conv (u m) (u n) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 : M ≤ Φ (TauCeti.catZeroGeodesic (u m) (u n) (1 / 2)) := hM_le _
    have hm1 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hlt_N : 1 / ((N : ℝ) + 1) < ε ^ 2 / 4 := by
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      have : 4 / ε ^ 2 < (N : ℝ) + 1 := hN.trans (by linarith)
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).1 this
      linarith
    have hlt_m : 1 / ((m : ℝ) + 1) < ε ^ 2 / 4 :=
      (one_div_le_one_div_of_le (by positivity) hm1).trans_lt hlt_N
    have hlt_n : 1 / ((n : ℝ) + 1) < ε ^ 2 / 4 :=
      (one_div_le_one_div_of_le (by positivity) hn1).trans_lt hlt_N
    have hsq : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      have := hu m; have := hu n; linarith
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΦz₀ : Φ z₀ = M := by
    have hlim : Tendsto (fun n : ℕ ↦ M + 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle : Φ z₀ ≤ M :=
      le_of_tendsto_of_tendsto ((hΦ_cont.tendsto z₀).comp hz₀) hlim
        (Eventually.of_forall fun n ↦ (hu n).le)
    exact le_antisymm hle (hM_le z₀)
  exact ⟨z₀, fun z ↦ hΦz₀ ▸ hM_le z⟩

/-- Inner-product variance identity for a finite convex combination of points. -/
private lemma inner_weighted_pair_sum_eq {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (lam : ι → ℝ) (hlam_sum : ∑ i : ι, lam i = 1) (x : ι → E) (x₀ : E) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, lam i * lam j * dist (x i) (x j) ^ 2 =
      ∑ i : ι, lam i * dist x₀ (x i) ^ 2 - dist x₀ (∑ i : ι, lam i • x i) ^ 2 := by
  set m : E := ∑ i : ι, lam i • x i
  have hcent : ∑ i : ι, lam i • (x i - m) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hlam_sum, one_smul, sub_self]
  have hpair : ∑ i : ι, ∑ j : ι, lam i * lam j * dist (x i) (x j) ^ 2 =
      2 * ∑ i : ι, lam i * ‖x i - m‖ ^ 2 := by
    have h1 : ∀ i j : ι, lam i * lam j * dist (x i) (x j) ^ 2 =
        lam i * lam j * ‖x i - m‖ ^ 2 + lam i * lam j * ‖x j - m‖ ^ 2 -
          2 * ⟪lam i • (x i - m), lam j • (x j - m)⟫_ℝ := by
      intro i j
      rw [dist_eq_norm, show x i - x j = (x i - m) - (x j - m) by abel, norm_sub_sq_real,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i : ι, ∑ j : ι, lam i * lam j * ‖x i - m‖ ^ 2 =
        ∑ i : ι, lam i * ‖x i - m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ j : ι, lam i * lam j * ‖x i - m‖ ^ 2
          = (lam i * ‖x i - m‖ ^ 2) * ∑ j : ι, lam j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = lam i * ‖x i - m‖ ^ 2 := by rw [hlam_sum, mul_one]
    have hs2 : ∑ i : ι, ∑ j : ι, lam i * lam j * ‖x j - m‖ ^ 2 =
        ∑ j : ι, lam j * ‖x j - m‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ i : ι, lam i * lam j * ‖x j - m‖ ^ 2
          = (lam j * ‖x j - m‖ ^ 2) * ∑ i : ι, lam i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = lam j * ‖x j - m‖ ^ 2 := by rw [hlam_sum, mul_one]
    have hs3 : ∑ i : ι, ∑ j : ι, 2 * ⟪lam i • (x i - m), lam j • (x j - m)⟫_ℝ = 0 := by
      simp [← Finset.mul_sum, ← inner_sum, hcent]
    rw [hs1, hs2, hs3]
    ring
  have hshift : ∑ i : ι, lam i * dist x₀ (x i) ^ 2 =
      ∑ i : ι, lam i * ‖x i - m‖ ^ 2 + dist x₀ m ^ 2 := by
    have h2 : ∀ i : ι, lam i * dist x₀ (x i) ^ 2 =
        lam i * ‖x i - m‖ ^ 2 + lam i * dist x₀ m ^ 2 -
          2 * ⟪x₀ - m, lam i • (x i - m)⟫_ℝ := by
      intro i
      rw [dist_eq_norm, dist_eq_norm, show x₀ - x i = (x₀ - m) - (x i - m) by abel,
        norm_sub_sq_real, inner_smul_right]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hlam_sum, one_mul, ← Finset.mul_sum, ← inner_sum, hcent,
      inner_zero_right, mul_zero, sub_zero]
  linarith

/-- Core `K = 1` case of the finite Hilbert-to-Hadamard Kirszbraun one-point extension lemma. -/
private lemma exists_catZero_dist_le_mul_one {E Y ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    {s : Finset ι} (hs : s.Nonempty) {x : ι → E} {y : ι → Y}
    (hxy : ∀ i ∈ s, ∀ j ∈ s, dist (y i) (y j) ≤ dist (x i) (x j)) (x₀ : E) :
    ∃ y₀ : Y, ∀ i ∈ s, dist y₀ (y i) ≤ dist x₀ (x i) := by
  classical
  let I := {i : ι // i ∈ s}
  let _ : Nonempty I := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let i₀ : I := ⟨hs.choose, hs.choose_spec⟩
  let r : I → ℝ := fun i ↦ dist x₀ (x i.1)
  let y' : I → Y := fun i ↦ y i.1
  let _ : Nonempty Y := ⟨y' i₀⟩
  let φ : Y → I → ℝ := fun z i ↦ dist z (y' i) ^ 2 - r i ^ 2
  let Φ : Y → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (φ z)
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sup'_real Finset.univ_nonempty fun i _ ↦ by
      dsimp only [φ]
      exact ((continuous_id.dist continuous_const).pow 2).sub continuous_const
  have hΦ_bdd : BddBelow (range Φ) := by
    refine ⟨-r i₀ ^ 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hle : φ z i₀ ≤ Φ z := Finset.le_sup' (φ z) (Finset.mem_univ i₀)
    have hnn : 0 ≤ dist z (y' i₀) ^ 2 := sq_nonneg _
    dsimp only [φ] at hle
    linarith
  have hΦ_conv : ∀ (z₁ z₂ : Y) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Φ (TauCeti.catZeroGeodesic z₁ z₂ t) + t * (1 - t) * dist z₁ z₂ ^ 2 ≤
        (1 - t) * Φ z₁ + t * Φ z₂ := by
    intro z₁ z₂ t ht
    have hpt (i : I) : φ (TauCeti.catZeroGeodesic z₁ z₂ t) i + t * (1 - t) * dist z₁ z₂ ^ 2 ≤
        (1 - t) * Φ z₁ + t * Φ z₂ := by
      have hseg := (TauCeti.isGeodesicSegment_catZeroGeodesic z₁ z₂).dist_sq_le (y' i) ht
      rw [dist_comm (y' i) z₁, dist_comm (y' i) z₂,
        dist_comm (y' i) (TauCeti.catZeroGeodesic z₁ z₂ t)] at hseg
      have h1 : φ z₁ i ≤ Φ z₁ := Finset.le_sup' (φ z₁) (Finset.mem_univ i)
      have h2 : φ z₂ i ≤ Φ z₂ := Finset.le_sup' (φ z₂) (Finset.mem_univ i)
      have ha : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have hb : 0 ≤ t := ht.1
      dsimp only [φ] at h1 h2 ⊢
      nlinarith
    have hsup : Φ (TauCeti.catZeroGeodesic z₁ z₂ t) ≤
        (1 - t) * Φ z₁ + t * Φ z₂ - t * (1 - t) * dist z₁ z₂ ^ 2 :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by linarith [hpt i]
    linarith
  obtain ⟨z₀, hz₀_min⟩ := exists_global_min_of_geodesic_strong_convex hΦ_cont hΦ_bdd hΦ_conv
  set M : ℝ := Φ z₀
  by_cases hM : M ≤ 0
  · refine ⟨z₀, fun i hi ↦ ?_⟩
    have hle : φ z₀ ⟨i, hi⟩ ≤ M := Finset.le_sup' (φ z₀) (Finset.mem_univ _)
    have hsq : dist z₀ (y i) ^ 2 ≤ dist x₀ (x i) ^ 2 := by
      dsimp only [φ, y', r] at hle
      linarith
    nlinarith [dist_nonneg (x := z₀) (y := y i), dist_nonneg (x := x₀) (y := x i)]
  · push Not at hM
    let U : Set (I → ℝ) := {u | ∀ i : I, u i < M}
    let Kset : Set (I → ℝ) := {u | ∃ z : Y, ∀ i : I, φ z i ≤ u i}
    have hU_conv : Convex ℝ U := by
      intro u hu v hv a b ha hb hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab
        simpa using hv i
      · have h1 : a * u i < a * M := mul_lt_mul_of_pos_left (hu i) ha_pos
        have h2 : b * v i ≤ b * M := mul_le_mul_of_nonneg_left (hv i).le hb
        have hM_eq : a * M + b * M = M := by linear_combination M * hab
        linarith
    have hU_open : IsOpen U := by
      have heq : U = ⋂ i : I, {u : I → ℝ | u i < M} := by ext u; simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
    have hK_conv : Convex ℝ Kset := by
      rintro u ⟨z₁, hz₁⟩ v ⟨z₂, hz₂⟩ a b ha hb hab
      refine ⟨TauCeti.catZeroGeodesic z₁ z₂ b, fun i ↦ ?_⟩
      have hseg := (TauCeti.isGeodesicSegment_catZeroGeodesic z₁ z₂).dist_sq_le
        (y' i) ⟨hb, by linarith⟩
      rw [dist_comm (y' i) z₁, dist_comm (y' i) z₂,
        dist_comm (y' i) (TauCeti.catZeroGeodesic z₁ z₂ b)] at hseg
      have ha_eq : 1 - b = a := by linarith
      rw [ha_eq] at hseg
      have h1 := hz₁ i
      have h2 := hz₂ i
      have hnn : 0 ≤ b * a * dist z₁ z₂ ^ 2 := by positivity
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [φ] at h1 h2 ⊢
      nlinarith
    have hdisj : Disjoint U Kset := by
      rw [Set.disjoint_left]
      rintro u hu ⟨z, hz⟩
      have hlt : Φ z < M :=
        (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ (hz i).trans_lt (hu i)
      exact not_lt_of_ge (hz₀_min z) hlt
    obtain ⟨f, c, hfU, hfK⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
    let w : I → ℝ := fun i ↦ f (Pi.single i 1)
    let W : ℝ := ∑ i : I, w i
    have hf_decomp (u : I → ℝ) : f u = ∑ i : I, u i * w i := by
      have hu : u = ∑ i : I, u i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hMW_le_c : M * W ≤ c := by
      by_contra hlt; push Not at hlt
      let δ : ℝ := (M * W - c) / (|W| + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      have hu_mem : (fun _ : I ↦ M - δ) ∈ U := fun _ ↦ by linarith
      have hfu := hfU (fun _ : I ↦ M - δ) hu_mem
      rw [hf_decomp] at hfu
      have hsum : ∑ i : I, (M - δ) * w i = M * W - δ * W := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      rw [hsum] at hfu
      have hδW : δ * W ≤ M * W - c := by
        have h1 : δ * W ≤ δ * (|W| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self W).trans (by linarith)) hδ_pos.le
        have h2 : δ * (|W| + 1) = M * W - c := div_mul_cancel₀ _ (by positivity)
        linarith
      linarith
    have hw_nonneg (i : I) : 0 ≤ w i := by
      by_contra hneg; push Not at hneg
      let ε : ℝ := 1 / (|W| + 1)
      have hε_pos : 0 < ε := by positivity
      let t : ℝ := (c - M * W + 2) / (-w i)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      let u : I → ℝ := fun j ↦ (M - ε) - (if j = i then t else 0)
      have hu_mem : u ∈ U := fun j ↦ by
        dsimp only [u]; split_ifs <;> linarith
      have hfu := hfU u hu_mem
      rw [hf_decomp] at hfu
      have hsum : ∑ j : I, u j * w j = (M - ε) * W - t * w i := by
        have hpt (j : I) : u j * w j = (M - ε) * w j - (if j = i then t * w j else 0) := by
          dsimp only [u]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq']
        dsimp only [W]
        simp
      rw [hsum] at hfu
      have htw : t * (-w i) = c - M * W + 2 := div_mul_cancel₀ _ (by linarith)
      have hεW : ε * W ≤ 1 := by
        have h1 : ε * W ≤ ε * (|W| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self W).trans (by linarith)) hε_pos.le
        have h2 : ε * (|W| + 1) = 1 := one_div_mul_cancel (by positivity)
        linarith
      linarith
    have hW_pos : 0 < W := by
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
      rcases hW_nn.eq_or_lt with hW0 | hW_gt
      · have hw0 : ∀ i : I, w i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nonneg j).1 hW0.symm i (Finset.mem_univ i)
        have h1 := hfU (fun _ : I ↦ M - 1) (fun _ ↦ by linarith)
        have h2 := hfK (φ (y' i₀)) ⟨y' i₀, fun _ ↦ le_rfl⟩
        rw [hf_decomp] at h1 h2
        simp [hw0] at h1 h2
        linarith
      · exact hW_gt
    let lam : I → ℝ := fun i ↦ w i / W
    have hlam_nonneg (i : I) : 0 ≤ lam i := div_nonneg (hw_nonneg i) hW_pos.le
    have hlam_sum : ∑ i : I, lam i = 1 := by
      simp_rw [lam, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hW_pos.ne'
    let μFinsupp : Y →₀ ℝ := ∑ i : I, Finsupp.single (y' i) (lam i)
    have hμ_apply (p : Y) : μFinsupp p = ∑ i : I, (Finsupp.single (y' i) (lam i)) p := by
      dsimp only [μFinsupp]
      induction Finset.univ (α := I) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    have hμ_sum (g : Y → ℝ → ℝ) (hg0 : ∀ p, g p 0 = 0)
        (hgadd : ∀ p a b, g p (a + b) = g p a + g p b) :
        μFinsupp.sum g = ∑ i : I, g (y' i) (lam i) := by
      dsimp only [μFinsupp]
      induction Finset.univ (α := I) using Finset.induction_on with
      | empty => simp [Finsupp.sum_zero_index]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.sum_add_index' hg0 hgadd, Finsupp.sum_single_index (hg0 _), ih]
    let μ : OptimalTransport.FiniteProbMeasure Y :=
      { toFun := μFinsupp
        nonneg := fun p ↦ by
          rw [hμ_apply]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          rw [Finsupp.single_apply]; split_ifs
          · exact hlam_nonneg i
          · exact le_rfl
        sum_eq_one := by
          rw [hμ_sum (fun _ v ↦ v) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          exact hlam_sum }
    have hμ_int (g : Y → ℝ) : μ.integral g = ∑ i : I, lam i * g (y' i) := by
      rw [OptimalTransport.FiniteProbMeasure.integral_def]
      exact hμ_sum (fun p v ↦ v * g p) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
    let b : Y := Metric.catZeroBarycenter μ
    have hb_lower : M ≤ ∑ i : I, lam i * φ b i := by
      have hK_b := hfK (φ b) ⟨b, fun _ ↦ le_rfl⟩
      rw [hf_decomp] at hK_b
      have hdiv : c / W ≤ (∑ i : I, φ b i * w i) / W := div_le_div_of_nonneg_right hK_b hW_pos.le
      have hM_div : M ≤ c / W := (le_div_iff₀ hW_pos).2 hMW_le_c
      have hsum_eq : (∑ i : I, φ b i * w i) / W = ∑ i : I, lam i * φ b i := by
        simp_rw [lam, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hb_var : ∑ i : I, lam i * dist b (y' i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, lam i * lam j * dist (y' i) (y' j) ^ 2 := by
      have hvar_j (j : I) :
          μ.integral (fun p ↦ dist b p ^ 2) + dist b (y' j) ^ 2 ≤
            μ.integral (fun p ↦ dist (y' j) p ^ 2) := by
        have h := Metric.catZeroBarycenter_variance_le μ (y' j)
        rwa [Metric.catZeroEnergy_def, Metric.catZeroEnergy_def] at h
      have hsum_j : ∑ j : I, lam j * (μ.integral (fun p ↦ dist b p ^ 2) + dist b (y' j) ^ 2) ≤
          ∑ j : I, lam j * μ.integral (fun p ↦ dist (y' j) p ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvar_j j) (hlam_nonneg j)
      simp_rw [hμ_int, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
        at hsum_j
      have hcomm : ∑ j : I, lam j * ∑ i : I, lam i * dist (y' j) (y' i) ^ 2 =
          ∑ i : I, ∑ j : I, lam i * lam j * dist (y' i) (y' j) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dist_comm (y' j) (y' i)]
        ring
      linarith
    have hdist_cmp : ∑ i : I, ∑ j : I, lam i * lam j * dist (y' i) (y' j) ^ 2 ≤
        ∑ i : I, ∑ j : I, lam i * lam j * dist (x i.1) (x j.1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hle := hxy i.1 i.2 j.1 j.2
      have hsq : dist (y' i) (y' j) ^ 2 ≤ dist (x i.1) (x j.1) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hle 2
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hlam_nonneg i) (hlam_nonneg j))
    have hE_pol := inner_weighted_pair_sum_eq lam hlam_sum (fun i : I ↦ x i.1) x₀
    have hb_upper : ∑ i : I, lam i * φ b i ≤ 0 := by
      simp_rw [φ, mul_sub, Finset.sum_sub_distrib]
      have hdist_m_nn : 0 ≤ dist x₀ (∑ i : I, lam i • x i.1) ^ 2 := sq_nonneg _
      linarith
    linarith

/-- **Finite Hilbert-to-Hadamard Kirszbraun One-Point Extension** (Lang--Schroeder 1997,
Theorem A, finite form): given a nonempty finite family `(x i, y i)` with `x i` in a real inner
product space `E` and `y i` in a complete $\mathrm{CAT}(0)$ metric space `Y` satisfying
`dist (y i) (y j) ≤ K * dist (x i) (x j)` with `0 ≤ K`, every `x₀ : E` admits `y₀ : Y` such that
`dist y₀ (y i) ≤ K * dist x₀ (x i)` for all `i ∈ s`. -/
theorem exists_catZero_dist_le_mul {E Y ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    {s : Finset ι} (hs : s.Nonempty) {x : ι → E} {y : ι → Y} {K : ℝ} (hK : 0 ≤ K)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, dist (y i) (y j) ≤ K * dist (x i) (x j)) (x₀ : E) :
    ∃ y₀ : Y, ∀ i ∈ s, dist y₀ (y i) ≤ K * dist x₀ (x i) := by
  have hxy' : ∀ i ∈ s, ∀ j ∈ s, dist (y i) (y j) ≤ dist (K • x i) (K • x j) := by
    intro i hi j hj
    rw [dist_smul₀, Real.norm_of_nonneg hK]
    exact hxy i hi j hj
  obtain ⟨y₀, hy₀⟩ := exists_catZero_dist_le_mul_one hs hxy' (K • x₀)
  refine ⟨y₀, fun i hi ↦ ?_⟩
  have h := hy₀ i hi
  rwa [dist_smul₀, Real.norm_of_nonneg hK] at h

/-- **Finite Hilbert-to-Hadamard Kirszbraun Ball-Intersection Property**: for any finite family
of pairs `(x i, y i)` from a real inner product space `E` into a nonempty complete
$\mathrm{CAT}(0)$ metric space `Y` with `dist (y i) (y j) ≤ dist (x i) (x j)`, if the closed balls
`Metric.closedBall (x i) (r i)` have a common point, then the closed balls
`Metric.closedBall (y i) (r i)` also have a common point. -/
theorem nonempty_biInter_closedBall_catZero_of_dist_le {E Y ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {s : Finset ι} {x : ι → E} {y : ι → Y} {r : ι → ℝ}
    (hxy : ∀ i ∈ s, ∀ j ∈ s, dist (y i) (y j) ≤ dist (x i) (x j))
    (hx : (⋂ i ∈ s, Metric.closedBall (x i) (r i)).Nonempty) :
    (⋂ i ∈ s, Metric.closedBall (y i) (r i)).Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨y₀, by simp⟩
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, hy₀⟩ := exists_catZero_dist_le_mul hs zero_le_one
    (fun i hi j hj ↦ by simpa using hxy i hi j hj) x₀
  refine ⟨y₀, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  have hx₀i : dist x₀ (x i) ≤ r i := by
    simpa [Metric.mem_closedBall, dist_comm] using mem_iInter₂.mp hx₀ i hi
  rw [Metric.mem_closedBall]
  exact (by simpa using hy₀ i hi : dist y₀ (y i) ≤ dist x₀ (x i)).trans hx₀i

end InnerProductSpace

end FiniteHadamardKirszbraun

section HadamardIntersection

namespace Metric

/-- **Hadamard-Space Finite Intersection Property for Closed Geodesically Convex Sets**: if
`A : ι → Set Y` is a family of closed geodesically convex subsets of a complete $\mathrm{CAT}(0)$
metric space `Y` such that at least one member `A i₀` is bounded and every finite subintersection
`⋂ i ∈ t, A i` is nonempty, then `⋂ i, A i` is nonempty. -/
theorem nonempty_iInter_of_finite_inter_isClosed_isGeodesicallyConvex {Y ι : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    {A : ι → Set Y} (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, IsGeodesicallyConvex (A i))
    (hbdd : ∃ i₀, Bornology.IsBounded (A i₀))
    (hfip : ∀ t : Finset ι, (⋂ i ∈ t, A i).Nonempty) :
    (⋂ i, A i).Nonempty := by
  classical
  obtain ⟨i₀, hi₀_bdd⟩ := hbdd
  obtain ⟨y₀, hy₀⟩ := hfip {i₀}
  let B : Finset ι → Set Y := fun t ↦ ⋂ i ∈ t, A i
  have hB_closed : ∀ t, IsClosed (B t) := fun t ↦ isClosed_biInter fun i _ ↦ hclosed i
  have hB_conv : ∀ t, IsGeodesicallyConvex (B t) := fun t ↦
    isGeodesicallyConvex_iInter fun i ↦ isGeodesicallyConvex_iInter fun _ ↦ hconv i
  let u : Finset ι → Y := fun t ↦
    catZeroProj (hfip t) (hB_closed t).isComplete (hB_conv t) y₀
  have huB : ∀ t, u t ∈ B t := fun t ↦ catZeroProj_mem _ _ _ _
  have hu_min : ∀ (t : Finset ι) {w : Y}, w ∈ B t → dist y₀ (u t) ≤ dist y₀ w := fun t {w} hw ↦
    dist_catZeroProj_le (hfip t) (hB_closed t).isComplete (hB_conv t) y₀ hw
  have hu_mono : ∀ {s t : Finset ι}, s ⊆ t → dist y₀ (u s) ≤ dist y₀ (u t) := fun hst ↦
    hu_min _ (mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp (huB _) i (hst hi))
  have hu_quad : ∀ {s t : Finset ι}, s ⊆ t →
      dist (u s) (u t) ^ 2 ≤ dist y₀ (u t) ^ 2 - dist y₀ (u s) ^ 2 := by
    intro s t hst
    have hut_mem : u t ∈ B s := mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp (huB t) i (hst hi)
    have hq := dist_catZeroProj_sq_add_dist_sq_le (hfip s) (hB_closed s).isComplete (hB_conv s) y₀
      hut_mem
    linarith
  obtain ⟨R, hR⟩ := hi₀_bdd.subset_closedBall y₀
  have hbdd_above : BddAbove (range fun t : Finset ι ↦ dist y₀ (u t)) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hmem : u (insert i₀ t) ∈ A i₀ :=
      mem_iInter₂.mp (huB (insert i₀ t)) i₀ (Finset.mem_insert_self i₀ t)
    exact (hu_mono (Finset.subset_insert i₀ t)).trans (mem_closedBall'.1 (hR hmem))
  let L : ℝ := ⨆ t : Finset ι, dist y₀ (u t)
  have hu_le_L : ∀ t : Finset ι, dist y₀ (u t) ≤ L := fun t ↦ le_ciSup hbdd_above t
  have hex_seq : ∀ n : ℕ, ∃ t : Finset ι, L - 1 / ((n : ℝ) + 1) < dist y₀ (u t) := by
    intro n
    have hlt : L - 1 / ((n : ℝ) + 1) < L := by
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    exact exists_lt_of_lt_ciSup hlt
  choose τ hτ using hex_seq
  let s : ℕ → Finset ι := Nat.rec (τ 0) (fun n acc ↦ acc ∪ τ (n + 1))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  have hτ_sub_s : ∀ n, τ n ⊆ s n := by
    intro n
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact Finset.subset_union_right
  have hdist_tendsto : Tendsto (fun n ↦ dist y₀ (u (s n))) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n : ℕ ↦ L - 1 / ((n : ℝ) + 1)) atTop (𝓝 L) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := L)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hτ n).le.trans (hu_mono (hτ_sub_s n))) (fun n ↦ hu_le_L (s n))
  have hdiff_le : ∀ {a b : Finset ι}, a ⊆ b →
      dist (u a) (u b) ≤ √(L ^ 2 - dist y₀ (u a) ^ 2) := by
    intro a b hab
    have hsq : dist (u a) (u b) ^ 2 ≤ L ^ 2 - dist y₀ (u a) ^ 2 := by
      have h1 := hu_quad hab
      have h2 : dist y₀ (u b) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ dist_nonneg (hu_le_L b) 2
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hrad_tendsto : Tendsto (fun n ↦ √(L ^ 2 - dist y₀ (u (s n)) ^ 2)) atTop (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ √(L ^ 2 - r ^ 2)) := by fun_prop
    have hcomp : Tendsto (fun n ↦ √(L ^ 2 - dist y₀ (u (s n)) ^ 2)) atTop
        (𝓝 √(L ^ 2 - L ^ 2)) := (hcont.tendsto L).comp hdist_tendsto
    simpa only [sub_self, Real.sqrt_zero] using hcomp
  have hseq_cauchy : CauchySeq (fun n ↦ u (s n)) := by
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun N ↦ 2 * √(L ^ 2 - dist y₀ (u (s N)) ^ 2), fun N ↦ by positivity, ?_, ?_⟩
    · intro m n N hm hn
      have h1 : dist (u (s N)) (u (s m)) ≤ √(L ^ 2 - dist y₀ (u (s N)) ^ 2) :=
        hdiff_le (hs_mono hm)
      have h2 : dist (u (s N)) (u (s n)) ≤ √(L ^ 2 - dist y₀ (u (s N)) ^ 2) :=
        hdiff_le (hs_mono hn)
      calc dist (u (s m)) (u (s n))
          ≤ dist (u (s m)) (u (s N)) + dist (u (s N)) (u (s n)) := dist_triangle _ _ _
        _ = dist (u (s N)) (u (s m)) + dist (u (s N)) (u (s n)) := by rw [dist_comm]
        _ ≤ 2 * √(L ^ 2 - dist y₀ (u (s N)) ^ 2) := by linarith
    · simpa only [mul_zero] using hrad_tendsto.const_mul 2
  obtain ⟨z₀, hz₀_tendsto⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  refine ⟨z₀, mem_iInter.mpr fun i ↦ ?_⟩
  let s' : ℕ → Finset ι := fun n ↦ insert i (s n)
  have hs'_tendsto : Tendsto (fun n ↦ u (s' n)) atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop] at hz₀_tendsto ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hz₀_tendsto (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrad_tendsto) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : dist (u (s n)) z₀ < ε / 2 := hN₁ n (le_of_max_le_left hn)
    have h2 : dist (u (s' n)) (u (s n)) ≤ √(L ^ 2 - dist y₀ (u (s n)) ^ 2) := by
      rw [dist_comm]
      exact hdiff_le (Finset.subset_insert i (s n))
    have h3 : √(L ^ 2 - dist y₀ (u (s n)) ^ 2) < ε / 2 := by
      have := hN₂ n (le_of_max_le_right hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    calc dist (u (s' n)) z₀
        ≤ dist (u (s' n)) (u (s n)) + dist (u (s n)) z₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h2 h3) h1
      _ = ε := add_halves ε
  exact (hclosed i).mem_of_tendsto hs'_tendsto
    (Eventually.of_forall fun n ↦ mem_iInter₂.mp (huB (s' n)) i (Finset.mem_insert_self i (s n)))

end Metric

namespace InnerProductSpace

/-- **Hilbert-to-Hadamard Ball-Intersection Theorem**: for any family of pairs `(x i, y i)` from
a real inner product space `E` into a nonempty complete $\mathrm{CAT}(0)$ metric space `Y`
satisfying `dist (y i) (y j) ≤ dist (x i) (x j)`, if the closed balls
`Metric.closedBall (x i) (r i)` have a common point, then the closed balls
`Metric.closedBall (y i) (r i)` also have a common point. -/
theorem nonempty_iInter_closedBall_catZero_of_dist_le {E Y ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {x : ι → E} {y : ι → Y} {r : ι → ℝ}
    (hxy : ∀ i j, dist (y i) (y j) ≤ dist (x i) (x j))
    (hx : (⋂ i, Metric.closedBall (x i) (r i)).Nonempty) :
    (⋂ i, Metric.closedBall (y i) (r i)).Nonempty := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨x₀, hx₀⟩ := hx
    refine Metric.nonempty_iInter_of_finite_inter_isClosed_isGeodesicallyConvex
      (fun i ↦ Metric.isClosed_closedBall)
      (fun i ↦ Metric.isGeodesicallyConvex_closedBall (y i) (r i))
      ⟨i₀, Metric.isBounded_closedBall⟩
      fun t ↦ nonempty_biInter_closedBall_catZero_of_dist_le
        (fun i _ j _ ↦ hxy i j)
        ⟨x₀, mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hx₀ i⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨y₀, by simp⟩

end InnerProductSpace

namespace LipschitzOnWith

/-- **One-Point Hilbert-to-Hadamard Extension into a Closed Geodesically Convex Target**: if
`f : E → Y` is `K`-Lipschitz on a nonempty subset `s` of a real inner product space `E` into a
complete $\mathrm{CAT}(0)$ metric space `Y` with `f '' s ⊆ C` for a closed geodesically convex
subset `C ⊆ Y`, then every `x₀ : E` admits `y₀ ∈ C` satisfying `dist y₀ (f x) ≤ K * dist x₀ x`
for all `x ∈ s`. -/
theorem exists_mem_closed_isGeodesicallyConvex_dist_le {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    {s : Set E} (hs : s.Nonempty) {K : ℝ≥0} {f : E → Y}
    (hf : LipschitzOnWith K f s) {C : Set Y} (hC_closed : IsClosed C)
    (hC_conv : Metric.IsGeodesicallyConvex C) (hfs : f '' s ⊆ C) (x₀ : E) :
    ∃ y₀ ∈ C, ∀ x ∈ s, dist y₀ (f x) ≤ K * dist x₀ x := by
  classical
  let A : s → Set Y := fun x ↦ C ∩ Metric.closedBall (f x.1) (K * dist x₀ x.1)
  obtain ⟨a, ha⟩ := hs
  have hfaC : f a ∈ C := hfs ⟨a, ha, rfl⟩
  have hne : (⋂ x : s, A x).Nonempty := by
    refine Metric.nonempty_iInter_of_finite_inter_isClosed_isGeodesicallyConvex
      (fun x ↦ hC_closed.inter Metric.isClosed_closedBall)
      (fun x ↦ hC_conv.inter (Metric.isGeodesicallyConvex_closedBall _ _))
      ⟨⟨a, ha⟩, Metric.isBounded_closedBall.subset inter_subset_right⟩
      fun t ↦ ?_
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨f a, by simp⟩
    obtain ⟨y_t, hy_t⟩ := InnerProductSpace.exists_catZero_dist_le_mul ht K.coe_nonneg
      (x := fun x : s ↦ x.1) (y := fun x : s ↦ f x.1)
      (fun i _ j _ ↦ hf.dist_le_mul i.1 i.2 j.1 j.2) x₀
    let y₀ : Y := Metric.catZeroProj ⟨f a, hfaC⟩ hC_closed.isComplete hC_conv y_t
    have hy₀C : y₀ ∈ C := Metric.catZeroProj_mem _ _ _ _
    refine ⟨y₀, mem_iInter₂.mpr fun x hx ↦ ⟨hy₀C, ?_⟩⟩
    rw [Metric.mem_closedBall]
    have hfxC : f x.1 ∈ C := hfs ⟨x.1, x.2, rfl⟩
    have hproj_le : dist y₀ (f x.1) ≤ dist y_t (f x.1) := by
      have hlip := Metric.lipschitzWith_one_catZeroProj ⟨f a, hfaC⟩ hC_closed.isComplete hC_conv
      have hfix := Metric.catZeroProj_eq_self ⟨f a, hfaC⟩ hC_closed.isComplete hC_conv hfxC
      have hd := hlip.dist_le_mul y_t (f x.1)
      rw [NNReal.coe_one, one_mul, hfix] at hd
      exact hd
    exact hproj_le.trans (hy_t x hx)
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨y₀, (mem_iInter.mp hy₀ ⟨a, ha⟩).1, fun x hx ↦ ?_⟩
  have hmem := (mem_iInter.mp hy₀ ⟨x, hx⟩).2
  rwa [Metric.mem_closedBall] at hmem

end LipschitzOnWith

end HadamardIntersection

section HadamardKirszbraunExtension

/-- **Lang--Schroeder Theorem A (Closed Geodesically Convex Range Control)**: every `K`-Lipschitz
map `f : E → Y` on a subset `s` of a real inner product space `E` into a complete
$\mathrm{CAT}(0)$ metric space `Y` with `f '' s ⊆ C` for a nonempty closed geodesically convex
subset `C ⊆ Y` extends to a globally `K`-Lipschitz map `g : E → Y` agreeing with `f` on `s`
and taking values in `C`. -/
theorem LipschitzOnWith.exists_catZero_kirszbraun_extension_closed_isGeodesicallyConvex
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    {s : Set E} {K : ℝ≥0} {f : E → Y} (hf : LipschitzOnWith K f s)
    {C : Set Y} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Metric.IsGeodesicallyConvex C) (hfs : f '' s ⊆ C) :
    ∃ g : E → Y, LipschitzWith K g ∧ EqOn g f s ∧ range g ⊆ C := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c₀, hc₀⟩ := hC_ne
    refine ⟨fun _ ↦ c₀, (LipschitzWith.const c₀).weaken zero_le, eqOn_empty _ _, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact hc₀
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let P : Set (Set (E × Y)) :=
    {G | (∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ K * dist p.1 q.1) ∧ ∀ p ∈ G, p.2 ∈ C}
  let G₀ : Set (E × Y) := (fun x ↦ (x, f x)) '' s
  have hG₀ : G₀ ∈ P := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hf.dist_le_mul x hx y hy
    · rintro _ ⟨x, hx, rfl⟩
      exact hfs ⟨x, hx, rfl⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ G ∈ c, G ⊆ ub := by
    intro c hcP hch _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hGc ↦ subset_sUnion_of_mem hGc⟩
    · rintro p ⟨G₁, hG₁c, hp⟩ q ⟨G₂, hG₂c, hq⟩
      rcases hch.total hG₁c hG₂c with h12 | h21
      · exact (hcP hG₂c).1 p (h12 hp) q hq
      · exact (hcP hG₁c).1 p hp q (h21 hq)
    · rintro p ⟨G, hGc, hp⟩
      exact (hcP hGc).2 p hp
  obtain ⟨M, hG₀M, hM_max⟩ := zorn_subset_nonempty P hchain G₀ hG₀
  have hMP : M ∈ P := hM_max.prop
  have hM_fun : ∀ {x y₁ y₂}, (x, y₁) ∈ M → (x, y₂) ∈ M → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    have hle := hMP.1 (x, y₁) h1 (x, y₂) h2
    simp only [dist_self, mul_zero] at hle
    exact dist_le_zero.1 hle
  let T : Set E := Prod.fst '' M
  have hsT : s ⊆ T := fun x hx ↦ ⟨(x, f x), hG₀M ⟨x, hx, rfl⟩, rfl⟩
  let g : E → Y := fun x ↦ if hx : x ∈ T then (Classical.choose hx).2 else c₀
  have hg_mem : ∀ {x}, x ∈ T → (x, g x) ∈ M := by
    intro x hx
    have hspec := Classical.choose_spec hx
    have hpair : (x, (Classical.choose hx).2) = Classical.choose hx := Prod.ext hspec.2.symm rfl
    simpa only [g, hx, ↓reduceDIte, hpair] using hspec.1
  have hT_univ : ∀ x₀ : E, x₀ ∈ T := by
    intro x₀
    have hg_lip : LipschitzOnWith K g T :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
        hMP.1 (x, g x) (hg_mem hx) (y, g y) (hg_mem hy)
    have hg_sub : g '' T ⊆ C := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMP.2 (x, g x) (hg_mem hx)
    obtain ⟨y₀, hy₀C, hy₀_lip⟩ := hg_lip.exists_mem_closed_isGeodesicallyConvex_dist_le
      (hs.mono hsT) hC_closed hC_conv hg_sub x₀
    let M' : Set (E × Y) := insert (x₀, y₀) M
    have hM'P : M' ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro p (rfl | hpM) q (rfl | hqM)
        · simp
        · have hqT : q.1 ∈ T := ⟨q, hqM, rfl⟩
          have hq_eq : q.2 = g q.1 := hM_fun hqM (hg_mem hqT)
          simpa [hq_eq] using hy₀_lip q.1 hqT
        · have hpT : p.1 ∈ T := ⟨p, hpM, rfl⟩
          have hp_eq : p.2 = g p.1 := hM_fun hpM (hg_mem hpT)
          rw [dist_comm, dist_comm p.1 x₀, hp_eq]
          exact hy₀_lip p.1 hpT
        · exact hMP.1 p hpM q hqM
      · rintro p (rfl | hpM)
        · exact hy₀C
        · exact hMP.2 p hpM
    have hM'sub : M' ⊆ M := hM_max.le_of_ge hM'P (subset_insert _ _)
    exact ⟨(x₀, y₀), hM'sub (mem_insert _ _), rfl⟩
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact hMP.1 (x, g x) (hg_mem (hT_univ x)) (y, g y) (hg_mem (hT_univ y))
  · exact hM_fun (hg_mem (hT_univ x)) (hG₀M ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    exact hMP.2 (x, g x) (hg_mem (hT_univ x))

/-- **Hilbert-to-Hadamard Kirszbraun Extension Theorem** (Lang--Schroeder 1997, Theorem A):
every `K`-Lipschitz map `f : E → Y` on a subset `s` of a real inner product space `E` into a
nonempty complete $\mathrm{CAT}(0)$ metric space `Y` extends to a globally `K`-Lipschitz map
`g : E → Y` agreeing with `f` on `s`. -/
theorem LipschitzOnWith.exists_catZero_kirszbraun_extension {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {s : Set E} {K : ℝ≥0} {f : E → Y} (hf : LipschitzOnWith K f s) :
    ∃ g : E → Y, LipschitzWith K g ∧ EqOn g f s := by
  obtain ⟨g, hg_lip, hg_eq, -⟩ :=
    hf.exists_catZero_kirszbraun_extension_closed_isGeodesicallyConvex
      Set.univ_nonempty isClosed_univ Metric.isGeodesicallyConvex_univ (subset_univ _)
  exact ⟨g, hg_lip, hg_eq⟩

namespace InnerProductSpace

/-- Real-constant formulation of the Hilbert-to-Hadamard Kirszbraun extension theorem: for
`L ≥ 0`, every map `f : E → Y` satisfying `dist (f x) (f y) ≤ L * dist x y` on a subset `s` of
a real inner product space `E` into a nonempty complete $\mathrm{CAT}(0)$ metric space `Y`
extends to a globally `L`-Lipschitz map `g : E → Y` agreeing with `f` on `s`. -/
theorem exists_catZero_dist_le_mul_extension {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {s : Set E} {L : ℝ} (hL : 0 ≤ L) {f : E → Y}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y) :
    ∃ g : E → Y, (∀ x y : E, dist (g x) (g y) ≤ L * dist x y) ∧ EqOn g f s := by
  have hlip : LipschitzOnWith (Real.toNNReal L) f s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [Real.coe_toNNReal L hL] using hf x hx y hy
  obtain ⟨g, hg_lip, hg_eq⟩ := hlip.exists_catZero_kirszbraun_extension
  refine ⟨g, fun x y ↦ ?_, hg_eq⟩
  simpa [Real.coe_toNNReal L hL] using hg_lip.dist_le_mul x y

/-- Subtype-domain formulation of the Hilbert-to-Hadamard Kirszbraun extension theorem: every
`K`-Lipschitz map `f : s → Y` from a subset `s` of a real inner product space `E` into a
nonempty complete $\mathrm{CAT}(0)$ metric space `Y` extends to a globally `K`-Lipschitz map
`g : E → Y` satisfying `g x = f x` for all `x : s`. -/
theorem exists_catZero_lipschitzWith_extension_subtype {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y] [Nonempty Y]
    {s : Set E} {K : ℝ≥0} {f : s → Y} (hf : LipschitzWith K f) :
    ∃ g : E → Y, LipschitzWith K g ∧ ∀ x : s, g x = f x := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let f' : E → Y := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else y₀
  have hf' : LipschitzOnWith K f' s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simpa [f', Subtype.dist_eq, hx, hy] using hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg_lip, hg_eq⟩ := hf'.exists_catZero_kirszbraun_extension
  refine ⟨g, hg_lip, fun x ↦ ?_⟩
  simpa [f', x.2] using hg_eq x.2

end InnerProductSpace

end HadamardKirszbraunExtension

section Witnesses

namespace Metric

/-- Completeness of the hyperboloid model `HyperboloidSpace E` over a real Hilbert
space `E`. -/
private instance instCompleteSpaceHyperboloidSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    CompleteSpace (HyperboloidSpace E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let o : HyperboloidSpace E := HyperboloidSpace.origin
  let t : ℕ → ℝ := fun n ↦ ((u n).toHyperboloid : ℝ × E).1
  let x : ℕ → E := fun n ↦ ((u n).toHyperboloid : ℝ × E).2
  have ht_eq (n : ℕ) : t n = Real.cosh (dist o (u n)) :=
    (HyperboloidSpace.cosh_dist_origin_left (u n)).symm
  have hd_cauchy : CauchySeq (fun n ↦ dist o (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, dist_comm o (u m), dist_comm o (u n)]
    exact (abs_dist_sub_le (u m) (u n) o).trans_lt (hN m hm n hn)
  obtain ⟨d₀, hd₀⟩ := cauchySeq_tendsto_of_complete hd_cauchy
  have ht_tendsto : Tendsto t atTop (𝓝 (Real.cosh d₀)) := by
    have heq : t = fun n ↦ Real.cosh (dist o (u n)) := funext ht_eq
    rw [heq]
    exact (Real.continuous_cosh.tendsto d₀).comp hd₀
  have hdiff_sq (m n : ℕ) :
      ‖x m - x n‖ ^ 2 = (t m - t n) ^ 2 + 2 * (Real.cosh (dist (u m) (u n)) - 1) := by
    have h1 := (u m).time_sq
    have h2 := (u n).time_sq
    have hc := HyperboloidSpace.cosh_dist (u m) (u n)
    rw [TauCeti.lorentzForm_apply] at hc
    rw [norm_sub_sq_real]
    dsimp only [t, x] at h1 h2 hc ⊢
    linarith
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht_c : CauchySeq t := ht_tendsto.cauchySeq
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 ht_c (ε / 2) (half_pos hε)
    have hcosh_lim : Tendsto (fun p : ℕ × ℕ ↦ 2 * (Real.cosh (dist (u p.1) (u p.2)) - 1))
        atTop (𝓝 0) := by
      have hd0 : Tendsto (fun p : ℕ × ℕ ↦ dist (u p.1) (u p.2)) atTop (𝓝 0) :=
        cauchySeq_iff_tendsto_dist_atTop_0.1 hu
      simpa using ((Real.continuous_cosh.tendsto 0).comp hd0 |>.sub_const (1 : ℝ)).const_mul 2
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hcosh_lim (ε ^ 2 / 2) (by positivity)
    refine ⟨max N₁ (max N₂.1 N₂.2), fun m hm n hn ↦ ?_⟩
    have hm2 : N₂.1 ≤ m := (le_max_left _ _).trans (le_of_max_le_right hm)
    have hn2 : N₂.2 ≤ n := (le_max_right _ _).trans (le_of_max_le_right hn)
    have h1 : |t m - t n| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 : |2 * (Real.cosh (dist (u m) (u n)) - 1)| < ε ^ 2 / 2 := by
      simpa [Real.dist_eq] using hN₂ (m, n) ⟨hm2, hn2⟩
    have hsq : ‖x m - x n‖ ^ 2 < ε ^ 2 := by
      have h1_sq : (t m - t n) ^ 2 < ε ^ 2 / 4 := by
        rw [← sq_abs]
        have habs_nn : 0 ≤ |t m - t n| := abs_nonneg _
        have h1' : |t m - t n| * |t m - t n| < (ε / 2) * (ε / 2) :=
          mul_self_lt_mul_self habs_nn h1
        linarith [show |t m - t n| ^ 2 = |t m - t n| * |t m - t n| by ring,
          show (ε / 2) * (ε / 2) = ε ^ 2 / 4 by ring]
      have h2_le : 2 * (Real.cosh (dist (u m) (u n)) - 1) < ε ^ 2 / 2 :=
        (le_abs_self _).trans_lt h2
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [hdiff_sq m n]
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x m - x n)]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  set t₀ : ℝ := Real.cosh d₀
  have hmem₀ : (t₀, x₀) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
    refine ⟨Real.cosh_pos d₀, ?_⟩
    have hlim_l : Tendsto (fun n ↦ t n ^ 2) atTop (𝓝 (t₀ ^ 2)) := ht_tendsto.pow 2
    have hlim_r : Tendsto (fun n ↦ 1 + ‖x n‖ ^ 2) atTop (𝓝 (1 + ‖x₀‖ ^ 2)) :=
      tendsto_const_nhds.add (hx₀.norm.pow 2)
    have heq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2 :=
      tendsto_nhds_unique hlim_l (hlim_r.congr fun n ↦ ((u n).time_sq).symm)
    linarith
  let p₀ : HyperboloidSpace E := HyperboloidSpace.ofHyperboloid ⟨(t₀, x₀), hmem₀⟩
  refine ⟨p₀, ?_⟩
  have hcosh_lim : Tendsto (fun n ↦ Real.cosh (dist (u n) p₀)) atTop (𝓝 1) := by
    have heq : (fun n ↦ Real.cosh (dist (u n) p₀)) = fun n ↦ t n * t₀ - inner ℝ (x n) x₀ := by
      ext n
      rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
      dsimp only [p₀, t, x, HyperboloidSpace.val_toHyperboloid_ofHyperboloid]
      ring
    rw [heq]
    have h1 : Tendsto (fun n ↦ t n * t₀ - inner ℝ (x n) x₀) atTop
        (𝓝 (t₀ * t₀ - inner ℝ x₀ x₀)) :=
      (ht_tendsto.mul_const t₀).sub (hx₀.inner tendsto_const_nhds)
    have hid : t₀ * t₀ - inner ℝ x₀ x₀ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      have h := (TauCeti.mem_hyperboloid.1 hmem₀).2
      rw [TauCeti.minkowskiNormSq_def] at h
      linarith
    rwa [hid] at h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcosh_lim (Real.cosh ε - 1)
    (by linarith [Real.one_lt_cosh.2 hε.ne'])
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (by linarith [Real.one_le_cosh (dist (u n) p₀)])] at h1
  have hlt : Real.cosh (dist (u n) p₀) < Real.cosh ε := by linarith
  by_contra hge; push Not at hge
  exact not_lt_of_ge (Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg hε.le, abs_of_nonneg dist_nonneg]; exact hge)) hlt

/-- **Positive Hilbert-to-Hadamard Kirszbraun Witness**: the non-linear $1$-Lipschitz map on
`{0, e₀, e₁} ⊆ EuclideanSpace ℝ (Fin 2)` sending `0 ↦ origin`, `e₀ ↦ (cosh 1, sinh 1 • e₀)`, and
`e₁ ↦ origin` into the hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`
admits a global $1$-Lipschitz extension. -/
theorem exists_hyperboloid_kirszbraun_extension_euclidean_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let p₀ : HyperboloidSpace E := HyperboloidSpace.origin
    let p₁ : HyperboloidSpace E := HyperboloidSpace.ofHyperboloid
      ⟨(Real.cosh 1, Real.sinh 1 • e₀), by
        have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
          EuclideanSpace.orthonormal_single
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul, horth.1 0,
          mul_one, Real.norm_eq_abs, sq_abs]
        exact ⟨Real.cosh_pos 1, Real.cosh_sq_sub_sinh_sq 1⟩⟩
    ∃ g : E → HyperboloidSpace E,
      LipschitzWith 1 g ∧ g 0 = p₀ ∧ g e₀ = p₁ ∧ g e₁ = p₀ := by
  intro E e₀ e₁ p₀ p₁
  classical
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have he₀_ne_zero : e₀ ≠ 0 := by
    intro h; have := congr_arg norm h; simp [he₀_norm] at this
  have he₁_ne_e₀ : e₁ ≠ e₀ := by
    intro h
    have h0 := congr_arg (fun v : E ↦ v 0) h
    simp [e₀, e₁] at h0
  let s : Set E := {0, e₀, e₁}
  let f : E → HyperboloidSpace E := fun x ↦ if x = e₀ then p₁ else p₀
  have hdist_p₀_p₁ : dist p₀ p₁ = 1 := by
    apply Real.cosh_injOn dist_nonneg zero_le_one
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hdist_e₀_e₁ : 1 ≤ dist e₀ e₁ := by
    rw [dist_eq_norm]
    have hsq : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, he₀_norm, he₁_norm, horth.2 (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    nlinarith [norm_nonneg (e₀ - e₁)]
  have hf : LipschitzOnWith 1 f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · simp [f, he₀_ne_zero.symm, hdist_p₀_p₁, he₀_norm]
    · simp [f, he₀_ne_zero.symm, he₁_ne_e₀]
    · simp [f, he₀_ne_zero.symm, dist_comm p₁ p₀, hdist_p₀_p₁, he₀_norm]
    · simp
    · simp only [f, ↓reduceIte, he₁_ne_e₀, dist_comm p₁ p₀, hdist_p₀_p₁]
      exact hdist_e₀_e₁
    · simp [f, he₀_ne_zero.symm, he₁_ne_e₀]
    · simp only [f, ↓reduceIte, he₁_ne_e₀, hdist_p₀_p₁, dist_comm e₁ e₀]
      exact hdist_e₀_e₁
    · simp
  obtain ⟨g, hg_lip, hg_eq⟩ := hf.exists_catZero_kirszbraun_extension
  refine ⟨g, hg_lip, ?_, ?_, ?_⟩
  · simpa [f, he₀_ne_zero.symm] using hg_eq (by simp [s] : (0 : E) ∈ s)
  · simpa [f] using hg_eq (by simp [s] : e₀ ∈ s)
  · simpa [f, he₁_ne_e₀] using hg_eq (by simp [s] : e₁ ∈ s)

/-- Fourth-order Taylor upper bound on `Real.cosh D` for `0 < D` with `D ^ 2 ≤ 3 / 4`. -/
private lemma cosh_le_of_sq_le_three_fourths {D : ℝ} (hD_pos : 0 < D)
    (hD_sq : D ^ 2 ≤ 3 * (1 / 2 : ℝ) ^ 2) : Real.cosh D ≤ 1435 / 1024 := by
  have hD_le_one : D ≤ 1 := by nlinarith
  have hexp_D_le : Real.exp D ≤ 1 + D + D ^ 2 / 2 + D ^ 3 / 6 + 5 * D ^ 4 / 96 := by
    have hb := Real.exp_bound' hD_pos.le hD_le_one (n := 4) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 4, D ^ m / (m.factorial : ℝ) =
        1 + D + D ^ 2 / 2 + D ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
      ring
    calc
      Real.exp D ≤ ∑ m ∈ Finset.range 4, D ^ m / (m.factorial : ℝ) +
          D ^ 4 * (((4 : ℕ) : ℝ) + 1) / (((4 : ℕ).factorial : ℝ) * ((4 : ℕ) : ℝ)) := hb
      _ = 1 + D + D ^ 2 / 2 + D ^ 3 / 6 + 5 * D ^ 4 / 96 := by
        rw [hsum]
        have hfac : (4 : ℕ).factorial = 24 := rfl
        rw [hfac]
        norm_num
        ring
  have hexp_D_ge : 1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24 ≤ Real.exp D := by
    have hb := Real.sum_le_exp_of_nonneg hD_pos.le 5
    have hsum : ∑ i ∈ Finset.range 5, D ^ i / (i.factorial : ℝ) =
        1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
      ring
    rwa [hsum] at hb
  have hexp_neg_D_le : Real.exp (-D) ≤ 1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24 := by
    rw [Real.exp_neg]
    have hpos : 0 < 1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24 := by positivity
    have hprod : (1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24) *
        (1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24) =
        1 + D ^ 6 / 72 + D ^ 8 / 576 := by ring
    have hnn1 : 0 ≤ D ^ 6 / 72 := by positivity
    have hnn2 : 0 ≤ D ^ 8 / 576 := by positivity
    have hge1 : 1 ≤ (1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24) *
        (1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24) := by linarith
    have hpos2 : 0 < 1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24 := by
      by_contra hle2; push Not at hle2
      have hle0 : (1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24) *
          (1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le hle2
      linarith
    have hinv_le : (1 + D + D ^ 2 / 2 + D ^ 3 / 6 + D ^ 4 / 24)⁻¹ ≤
        1 - D + D ^ 2 / 2 - D ^ 3 / 6 + D ^ 4 / 24 := by
      rw [inv_le_comm₀ hpos hpos2, inv_eq_one_div, div_le_iff₀ hpos2]
      linarith
    exact (inv_anti₀ hpos hexp_D_ge).trans hinv_le
  rw [Real.cosh_eq]
  have hD4 : D ^ 4 ≤ 9 / 16 := by nlinarith [sq_nonneg D, sq_nonneg (D ^ 2)]
  linarith

/-- Lower bound `2001 / 3840 ≤ Real.sinh (1 / 2)` from the degree-6 Taylor sum of `Real.exp`. -/
private lemma sinh_half_ge : (2001 : ℝ) / 3840 ≤ Real.sinh (1 / 2) := by
  have h1 : (75973 : ℝ) / 46080 ≤ Real.exp (1 / 2) := by
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 7
    have hsum : ∑ i ∈ Finset.range 7, (1 / 2 : ℝ) ^ i / (i.factorial : ℝ) = 75973 / 46080 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul]
      norm_num
    rwa [hsum] at hb
  have hneg : Real.exp (-(1 / 2 : ℝ)) ≤ 46080 / 75973 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 75973 / 46080) h1
    simpa [inv_div] using hinv
  rw [Real.sinh_eq]
  linarith

/-- Contradiction between the hyperboloid equilateral distance bound and the `cosh` identity. -/
private lemma no_hyperbolic_equilateral_bound {D : ℝ} (hD_pos : 0 < D)
    (hD_sq : D ^ 2 ≤ 3 * (1 / 2 : ℝ) ^ 2)
    (hcosh : Real.cosh D = 1 + (3 / 2 : ℝ) * Real.sinh (1 / 2) ^ 2) : False := by
  have hcosh_upper : Real.cosh D ≤ 1435 / 1024 := cosh_le_of_sq_le_three_fourths hD_pos hD_sq
  have hsinh_lower : (2001 : ℝ) / 3840 ≤ Real.sinh (1 / 2) := sinh_half_ge
  nlinarith

/-- **Negative Witness (Hadamard Domain Cannot Replace Inner Product Domain)**: on the hyperbolic
plane `H² = HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` (a complete $\mathrm{CAT}(0)$
space), an equilateral triangle at distance $1/2$ from the origin mapped isometrically onto an
equilateral triangle in `EuclideanSpace ℝ (Fin 2)` admits no global $1$-Lipschitz extension. -/
theorem exists_lipschitzOnWith_hyperboloid_fin_two_no_extension :
    let E := EuclideanSpace ℝ (Fin 2)
    let H := HyperboloidSpace E
    ∃ (s : Set H) (f : H → E),
      LipschitzOnWith 1 f s ∧
      ¬ ∃ g : H → E, LipschitzWith 1 g ∧ EqOn g f s := by
  intro E H
  classical
  let r : ℝ := 1 / 2
  let sq3 : ℝ := √3
  have hsq3_sq : sq3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u₀ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let u₁ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 2), sq3 / 2]
  let u₂ : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 2), -(sq3 / 2)]
  have hu_norm : ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 := by
    have h0 : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₀, Fin.sum_univ_two]
    have h1 : ‖u₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two]; linarith
    have h2 : ‖u₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₂, Fin.sum_univ_two]; linarith
    exact ⟨by nlinarith [norm_nonneg u₀], by nlinarith [norm_nonneg u₁],
      by nlinarith [norm_nonneg u₂]⟩
  have hu_inner :
      inner ℝ u₀ u₁ = -(1 / 2) ∧ inner ℝ u₀ u₂ = -(1 / 2) ∧ inner ℝ u₁ u₂ = -(1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [PiLp.inner_apply]; simp [u₀, u₁, Fin.sum_univ_two]
    · rw [PiLp.inner_apply]; simp [u₀, u₂, Fin.sum_univ_two]
    · rw [PiLp.inner_apply]; simp [u₁, u₂, Fin.sum_univ_two]; linarith
  have hmem_hyp (u : E) (hu : ‖u‖ = 1) :
      (Real.cosh r, Real.sinh r • u) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
    exact ⟨Real.cosh_pos r, Real.cosh_sq_sub_sinh_sq r⟩
  let p₀ : H := HyperboloidSpace.ofHyperboloid ⟨(Real.cosh r, Real.sinh r • u₀),
    hmem_hyp u₀ hu_norm.1⟩
  let p₁ : H := HyperboloidSpace.ofHyperboloid ⟨(Real.cosh r, Real.sinh r • u₁),
    hmem_hyp u₁ hu_norm.2.1⟩
  let p₂ : H := HyperboloidSpace.ofHyperboloid ⟨(Real.cosh r, Real.sinh r • u₂),
    hmem_hyp u₂ hu_norm.2.2⟩
  let o : H := HyperboloidSpace.origin
  have hdist_o : dist o p₀ = r ∧ dist o p₁ = r ∧ dist o p₂ = r := by
    have h (p : H) (ht : ((p.toHyperboloid : ℝ × E).1) = Real.cosh r) : dist o p = r := by
      apply Real.cosh_injOn dist_nonneg (by norm_num [r])
      rw [HyperboloidSpace.cosh_dist_origin_left, ht]
    exact ⟨h p₀ rfl, h p₁ rfl, h p₂ rfl⟩
  let D : ℝ := dist p₀ p₁
  have hcosh_D : Real.cosh D = 1 + (3 / 2 : ℝ) * Real.sinh r ^ 2 := by
    dsimp only [D]
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
    change -(inner ℝ (Real.sinh r • u₀) (Real.sinh r • u₁) - Real.cosh r * Real.cosh r) = _
    rw [real_inner_smul_left, real_inner_smul_right, hu_inner.1]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hdist_p : dist p₀ p₂ = D ∧ dist p₁ p₂ = D := by
    refine ⟨?_, ?_⟩
    · apply Real.cosh_injOn dist_nonneg dist_nonneg
      rw [hcosh_D, HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
      change -(inner ℝ (Real.sinh r • u₀) (Real.sinh r • u₂) - Real.cosh r * Real.cosh r) = _
      rw [real_inner_smul_left, real_inner_smul_right, hu_inner.2.1]
      linarith [Real.cosh_sq_sub_sinh_sq r]
    · apply Real.cosh_injOn dist_nonneg dist_nonneg
      rw [hcosh_D, HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
      change -(inner ℝ (Real.sinh r • u₁) (Real.sinh r • u₂) - Real.cosh r * Real.cosh r) = _
      rw [real_inner_smul_left, real_inner_smul_right, hu_inner.2.2]
      linarith [Real.cosh_sq_sub_sinh_sq r]
  have hD_pos : 0 < D := by
    by_contra hle; push Not at hle
    have hD0 : D = 0 := le_antisymm hle dist_nonneg
    have h1 : Real.cosh D = 1 := by rw [hD0, Real.cosh_zero]
    have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.2 (by norm_num [r])
    nlinarith
  have hp_ne : p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ :=
    ⟨dist_pos.1 hD_pos, dist_pos.1 (hdist_p.1 ▸ hD_pos), dist_pos.1 (hdist_p.2 ▸ hD_pos)⟩
  let R : ℝ := D / sq3
  let y₀ : E := R • u₀
  let y₁ : E := R • u₁
  let y₂ : E := R • u₂
  have hy_dist : dist y₀ y₁ = D ∧ dist y₀ y₂ = D ∧ dist y₁ y₂ = D := by
    have hR_nn : 0 ≤ R := div_nonneg hD_pos.le (Real.sqrt_nonneg 3)
    have hpair (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = -(1 / 2)) :
        dist (R • a) (R • b) = D := by
      have hsq : dist (R • a) (R • b) ^ 2 = D ^ 2 := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR_nn, mul_pow,
          norm_sub_sq_real, ha, hb, hab]
        dsimp only [R]
        rw [div_pow, hsq3_sq]
        ring
      nlinarith [dist_nonneg (x := R • a) (y := R • b)]
    exact ⟨hpair u₀ u₁ hu_norm.1 hu_norm.2.1 hu_inner.1,
      hpair u₀ u₂ hu_norm.1 hu_norm.2.2 hu_inner.2.1,
      hpair u₁ u₂ hu_norm.2.1 hu_norm.2.2 hu_inner.2.2⟩
  let s : Set H := {p₀, p₁, p₂}
  let f : H → E := fun p ↦ if p = p₀ then y₀ else if p = p₁ then y₁ else y₂
  have hf : LipschitzOnWith 1 f s := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    have hfp₀ : f p₀ = y₀ := by simp [f]
    have hfp₁ : f p₁ = y₁ := by simp [f, hp_ne.1.symm]
    have hfp₂ : f p₂ = y₂ := by simp [f, hp_ne.2.1.symm, hp_ne.2.2.symm]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp
    · rw [hfp₀, hfp₁, hy_dist.1]
    · rw [hfp₀, hfp₂, hy_dist.2.1, hdist_p.1]
    · rw [hfp₁, hfp₀, dist_comm y₁ y₀, hy_dist.1, dist_comm p₁ p₀]
    · simp
    · rw [hfp₁, hfp₂, hy_dist.2.2, hdist_p.2]
    · rw [hfp₂, hfp₀, dist_comm y₂ y₀, hy_dist.2.1, dist_comm p₂ p₀, hdist_p.1]
    · rw [hfp₂, hfp₁, dist_comm y₂ y₁, hy_dist.2.2, dist_comm p₂ p₁, hdist_p.2]
    · simp
  refine ⟨s, f, hf, ?_⟩
  rintro ⟨g, hg_lip, hg_eq⟩
  let z : E := g o
  have hs0 : ‖z - y₀‖ ≤ r := by
    have h1 := hg_lip.dist_le_mul o p₀
    rw [NNReal.coe_one, one_mul, hdist_o.1, hg_eq (by simp [s] : p₀ ∈ s)] at h1
    simpa [f, z, dist_eq_norm] using h1
  have hs1 : ‖z - y₁‖ ≤ r := by
    have h1 := hg_lip.dist_le_mul o p₁
    rw [NNReal.coe_one, one_mul, hdist_o.2.1, hg_eq (by simp [s] : p₁ ∈ s)] at h1
    simpa [f, z, dist_eq_norm, hp_ne.1.symm] using h1
  have hs2 : ‖z - y₂‖ ≤ r := by
    have h1 := hg_lip.dist_le_mul o p₂
    rw [NNReal.coe_one, one_mul, hdist_o.2.2, hg_eq (by simp [s] : p₂ ∈ s)] at h1
    simpa [f, z, dist_eq_norm, hp_ne.2.1.symm, hp_ne.2.2.symm] using h1
  have hsum_y : y₀ + y₁ + y₂ = 0 := by
    dsimp only [y₀, y₁, y₂]
    rw [← smul_add, ← smul_add]
    have hu_sum : u₀ + u₁ + u₂ = 0 := by
      ext j
      change u₀.ofLp j + u₁.ofLp j + u₂.ofLp j = 0
      fin_cases j <;> simp [u₀, u₁, u₂]; ring
    rw [hu_sum, smul_zero]
  have hsum_norm_sq : ‖y₀‖ ^ 2 + ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 = D ^ 2 := by
    have hR_nn : 0 ≤ R := div_nonneg hD_pos.le (Real.sqrt_nonneg 3)
    simp only [y₀, y₁, y₂, norm_smul, Real.norm_of_nonneg hR_nn,
      hu_norm.1, hu_norm.2.1, hu_norm.2.2, mul_one]
    dsimp only [R]
    rw [div_pow, hsq3_sq]
    ring
  have hD_sq_le : D ^ 2 ≤ 3 * r ^ 2 := by
    have h0 : ‖z - y₀‖ ^ 2 + ‖z - y₁‖ ^ 2 + ‖z - y₂‖ ^ 2 ≤ 3 * r ^ 2 := by
      nlinarith [norm_nonneg (z - y₀), norm_nonneg (z - y₁), norm_nonneg (z - y₂)]
    have hexp : ‖z - y₀‖ ^ 2 + ‖z - y₁‖ ^ 2 + ‖z - y₂‖ ^ 2 =
        3 * ‖z‖ ^ 2 + (‖y₀‖ ^ 2 + ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
      have hlin : inner ℝ z y₀ + inner ℝ z y₁ + inner ℝ z y₂ = 0 := by
        rw [← inner_add_right, ← inner_add_right, hsum_y, inner_zero_right]
      linarith
    nlinarith [sq_nonneg ‖z‖]
  have hr_eq : r = 1 / 2 := rfl
  exact no_hyperbolic_equilateral_bound hD_pos (by simpa [hr_eq] using hD_sq_le)
    (by simpa [hr_eq] using hcosh_D)

end Metric

end Witnesses
