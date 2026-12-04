/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion

import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.FiniteEmbedding

/-!
# Naor–Neiman Snowflaking Embedding Theorem and Sharpness

This module proves the Naor–Neiman quantitative refinement of Assouad's embedding theorem
(`Metric.exists_assouad_naorNeiman_embedding`), showing that every doubling metric space embeds
after $(1 - \varepsilon)$-snowflaking into finite-dimensional Euclidean space of dimension
independent of the snowflaking parameter $\varepsilon \in (0, 1/2]$, together with its
full-range Assouad corollaries, base cases, and sharpness counterexamples.

## Main results

- `Metric.IsDoublingWith.two_le`: any nontrivial metric space that is doubling with constant $N$
  satisfies $2 \le N$.
- `Metric.exists_assouad_naorNeiman_embedding`: Naor–Neiman (2012, Theorem 1.2) —
  there exist universal constants $C_1, C_2 > 0$ such that every nonempty metric space with doubling
  constant $K$ admits, for all $0 < \varepsilon \le 1/2$ and $0 < \delta \le 1$, an embedding
  into $\mathbb{R}^D$ with $D \le C_2 (\log K) / \delta$ and $(1 - \varepsilon)$-snowflake
  distortion at most $C_1 ((\log K) / \varepsilon)^{1 + \delta}$.
- `Metric.exists_assouad_naorNeiman_snowflaking`,
  `Metric.exists_biLipschitzDistortion_snowflaking_euclidean`: bridges formulating the Naor–Neiman
  bound via `Metric.Snowflaking` and `Metric.IsBiLipschitzDistortion`, and deducing the full
  Assouad embedding theorem for all exponents $\alpha \in (0, 1)$.
- `Metric.isDoublingWith_two_unitPair`, `Metric.isBiLipschitzDistortion_unitPair_euclideanOne`,
  `Metric.exists_assouad_naorNeiman_unitPair`, `Metric.isBiLipschitzDistortion_real_euclideanOne`:
  nontrivial base-case embeddings on $\{0, 1\} \subseteq \mathbb{R}$ and $\mathbb{R}$.
- `Metric.not_exists_isBiLipschitzDistortion_euclidean_of_not_isDoubling`,
  `Metric.not_exists_isBiLipschitzDistortion_euclidean_bcf`,
  `Metric.not_exists_snowflake_embedding_euclidean_bcf`,
  `Metric.one_le_dim_mul_one_sub_of_snowflake_euclidean_real`,
  `Metric.not_exists_dim_indep_snowflake_euclidean_real`: sharpness counterexamples showing that
  non-doubling spaces such as $\ell^\infty(\mathbb{N})$ (`ℕ →ᵇ ℝ`) admit no bi-Lipschitz or
  snowflake embedding into any $\mathbb{R}^D$, and that on $\mathbb{R}$ the target dimension
  satisfies $D \ge (1 - \varepsilon)^{-1}$ so dimension cannot remain bounded as
  $\varepsilon \to 1^-$.

## References

* [P. Assouad, *Plongements lipschitziens dans $\mathbb{R}^n$*][assouad83] (1983), Bull. Soc.
  Math. France 111, doi:10.24033/bsmf.1997.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen01] (2001), Springer,
  doi:10.1007/978-1-4613-0131-8.
* [A. Naor and O. Neiman, *Assouad's theorem with dimension independent of the
  snowflaking*][naor_neiman12] (2012), Rev. Mat. Iberoam. 28, no. 4, 1123–1142,
  doi:10.4171/rmi/706.
* [A. Naor, *Metric Embeddings and Lipschitz Extensions*][naor15] (2015).

## Tags

metric space, doubling space, Assouad embedding, snowflaking, Euclidean distortion
-/

public section

open Set
open scoped BoundedContinuousFunction

namespace Metric

/-! ### Doubling Constant Lower Bound -/

section DoublingLowerBound

/-- Any nontrivial metric space that is metric doubling with constant `N` satisfies `2 ≤ N`. -/
theorem IsDoublingWith.two_le {N : ℕ} {X : Type*} [MetricSpace X] [Nontrivial X]
    (h : IsDoublingWith N X) : 2 ≤ N := by
  by_contra hN
  have hN1 : N ≤ 1 := by omega
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let r₀ : ℝ := dist x y
  have hr₀ : 0 < r₀ := dist_pos.mpr hxy
  obtain ⟨s, hs_card, hs_cov⟩ := h.exists_finset_cover_pow 2 x hr₀
  have hNsq : N ^ 2 ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN1 with rfl | rfl <;> norm_num
  have hs_sub : s.card ≤ 1 := hs_card.trans hNsq
  have hx_mem : x ∈ closedBall x r₀ := mem_closedBall_self hr₀.le
  have hy_mem : y ∈ closedBall x r₀ := by
    simp only [r₀, mem_closedBall, dist_comm, le_rfl]
  rcases mem_iUnion₂.mp (hs_cov hx_mem) with ⟨cx, hcx_mem, hcx_ball⟩
  rcases mem_iUnion₂.mp (hs_cov hy_mem) with ⟨cy, hcy_mem, hcy_ball⟩
  have hceq : cx = cy := Finset.card_le_one.mp hs_sub cx hcx_mem cy hcy_mem
  rw [← hceq] at hcy_ball
  have hdx : dist x cx ≤ r₀ / 4 := by
    have h1 := mem_closedBall.mp hcx_ball
    norm_num at h1
    exact h1
  have hdy : dist y cx ≤ r₀ / 4 := by
    have h1 := mem_closedBall.mp hcy_ball
    norm_num at h1
    exact h1
  have htri : r₀ ≤ dist x cx + dist y cx := dist_triangle_right x y cx
  linarith

end DoublingLowerBound

/-! ### Naor–Neiman Quantitative Assouad Embedding and Corollaries -/

section NaorNeimanEmbedding

/-- **Naor–Neiman Quantitative Assouad Embedding Theorem** (A. Naor and O. Neiman, "Assouad's
theorem with dimension independent of the snowflaking", *Rev. Mat. Iberoam.* **28** (2012),
no. 4, 1123–1142, Theorem 1.2): there exist universal constants $C_1, C_2 > 0$ such that for every
nonempty metric space $X$ with closed-ball doubling constant $K$ and all parameters
$0 < \varepsilon \le 1/2$ and $0 < \delta \le 1$, there exist a dimension $D \in \mathbb{N}$ with
$D \le C_2 (\log K) / \delta$ and an embedding $f \colon X \to \mathbb{R}^D$ satisfying
$\mathrm{dist}(x, y)^{1 - \varepsilon} \le \|f(x) - f(y)\|_2 \le
C_1 ((\log K) / \varepsilon)^{1 + \delta} \, \mathrm{dist}(x, y)^{1 - \varepsilon}$
for all $x, y \in X$. -/
theorem exists_assouad_naorNeiman_embedding.{u} :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {X : Type u} [MetricSpace X] [Nonempty X] {K : ℕ},
        IsDoublingWith K X →
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 2⁻¹ → 0 < δ → δ ≤ 1 →
        ∃ (D : ℕ) (f : X → EuclideanSpace ℝ (Fin D)),
          (D : ℝ) ≤ C₂ * (Real.log (K : ℝ) / δ) ∧
          ∀ x y : X,
            dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ C₁ * (Real.log (K : ℝ) / ε) ^ (1 + δ) * dist x y ^ (1 - ε) := by
  refine ⟨50331648000, 1928, by norm_num, by norm_num,
    fun {X} _ _ {K} hK {ε δ} hε₀ hε₁ hδ₀ hδ₁ ↦ ?_⟩
  classical
  have h1mε_pos : 0 < 1 - ε := by linarith
  by_cases hNontriv : Nontrivial X
  · -- Step 1: Fix two distinct points and set up the uniform finite-subspace dimension & distortion
    have hK2 : 2 ≤ K := hK.two_le
    obtain ⟨x₀, x₁, hx₀₁⟩ := exists_pair_ne X
    let K' : ℕ := K ^ 2
    have hK'2 : 2 ≤ K' := by
      dsimp only [K']
      rw [sq]
      have : 4 ≤ K * K := Nat.mul_le_mul hK2 hK2
      omega
    have hlogK_pos : 0 < Real.log (K : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    have hlogK' : Real.log (K' : ℝ) = 2 * Real.log (K : ℝ) := by
      dsimp only [K']
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    let D₀ : ℕ := Nat.ceil (480 * Real.log (K' : ℝ) / δ)
    let D : ℕ := 2 * D₀
    let F_base : Finset X := {x₀, x₁}
    have hx₀_base : x₀ ∈ F_base := Finset.mem_insert_self _ _
    have hx₁_base : x₁ ∈ F_base := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have _hbase_nt : Nontrivial ↥F_base :=
      ⟨⟨x₀, hx₀_base⟩, ⟨x₁, hx₁_base⟩, fun h ↦ hx₀₁ (Subtype.ext_iff.mp h)⟩
    obtain ⟨_, hD_raw, -⟩ := NaorNeiman.exists_finite_naorNeiman_embedding
      (hK.subtype (fun x ↦ x ∈ F_base)) hK'2 hε₀ hε₁ hδ₀ hδ₁
    have hD_bound : (D : ℝ) ≤ 1928 * (Real.log (K : ℝ) / δ) := by
      change ((2 * D₀ : ℕ) : ℝ) ≤ _ at hD_raw ⊢
      rw [hlogK', mul_div_assoc] at hD_raw
      linarith
    let B : ℝ := 50331648000 * (Real.log (K : ℝ) / ε) ^ (1 + δ)
    have hB_ge : 12582912000 * (Real.log (K' : ℝ) / ε) ^ (1 + δ) ≤ B := by
      have hdiv : Real.log (K' : ℝ) / ε = 2 * (Real.log (K : ℝ) / ε) := by
        rw [hlogK']
        ring
      have h2pow : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      rw [hdiv, Real.mul_rpow (by norm_num) (by positivity)]
      calc 12582912000 * ((2 : ℝ) ^ (1 + δ) * (Real.log (K : ℝ) / ε) ^ (1 + δ))
          ≤ 12582912000 * (4 * (Real.log (K : ℝ) / ε) ^ (1 + δ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by norm_num)
        _ = B := by dsimp only [B]; ring
    -- Step 2: Compactness via Tychonoff product of closed balls pinned at `x₀`
    let E := EuclideanSpace ℝ (Fin D)
    let K_tube : Set (X → E) :=
      Set.univ.pi fun x : X ↦ closedBall (0 : E) (B * dist x x₀ ^ (1 - ε))
    have hK_compact : IsCompact K_tube :=
      isCompact_univ_pi fun x ↦ isCompact_closedBall (0 : E) (B * dist x x₀ ^ (1 - ε))
    let C_pair : X × X → Set (X → E) := fun p ↦
      {g : X → E | dist p.1 p.2 ^ (1 - ε) ≤ dist (g p.1) (g p.2) ∧
        dist (g p.1) (g p.2) ≤ B * dist p.1 p.2 ^ (1 - ε)}
    have hC_closed : ∀ p : X × X, IsClosed (C_pair p) := fun p ↦ by
      have hcont : Continuous (fun g : X → E ↦ dist (g p.1) (g p.2)) :=
        (continuous_apply p.1).dist (continuous_apply p.2)
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    -- Step 3: Verify the finite intersection property using finite subspace embeddings
    have hfip : ∀ u : Finset (X × X), (K_tube ∩ ⋂ p ∈ u, C_pair p).Nonempty := by
      intro u
      let F : Finset X := insert x₀ (insert x₁ (u.image Prod.fst ∪ u.image Prod.snd))
      have hx₀F : x₀ ∈ F := Finset.mem_insert_self _ _
      have hx₁F : x₁ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have _hF_nt : Nontrivial ↥F :=
        ⟨⟨x₀, hx₀F⟩, ⟨x₁, hx₁F⟩, fun h ↦ hx₀₁ (Subtype.ext_iff.mp h)⟩
      obtain ⟨g_F, -, hg_F⟩ := NaorNeiman.exists_finite_naorNeiman_embedding
        (hK.subtype (fun x ↦ x ∈ F)) hK'2 hε₀ hε₁ hδ₀ hδ₁
      let ψ : X → E := fun x ↦ if hx : x ∈ F then g_F ⟨x, hx⟩ - g_F ⟨x₀, hx₀F⟩ else 0
      refine ⟨ψ, ?_, ?_⟩
      · intro x _
        change dist (ψ x) 0 ≤ B * dist x x₀ ^ (1 - ε)
        by_cases hx : x ∈ F
        · simp only [ψ, hx, ↓reduceDIte, dist_zero_right, ← dist_eq_norm]
          have hhi := (hg_F ⟨x, hx⟩ ⟨x₀, hx₀F⟩).2
          rw [Subtype.dist_eq] at hhi
          exact hhi.trans (mul_le_mul_of_nonneg_right hB_ge (by positivity))
        · simp only [ψ, hx, ↓reduceDIte, dist_self]
          positivity
      · refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
        have hp1 : p.1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)))
        have hp2 : p.2 ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)))
        dsimp only [C_pair]
        rw [Set.mem_ofPred_eq]
        have hd_ψ : dist (ψ p.1) (ψ p.2) = dist (g_F ⟨p.1, hp1⟩) (g_F ⟨p.2, hp2⟩) := by
          simp only [ψ, hp1, hp2, ↓reduceDIte, dist_sub_right]
        rw [hd_ψ]
        obtain ⟨hlo, hhi⟩ := hg_F ⟨p.1, hp1⟩ ⟨p.2, hp2⟩
        rw [Subtype.dist_eq] at hlo hhi
        exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hB_ge (by positivity))⟩
    obtain ⟨f, -, hf_all⟩ := hK_compact.inter_iInter_nonempty C_pair hC_closed hfip
    exact ⟨D, f, hD_bound, fun x y ↦ Set.mem_iInter.mp hf_all (x, y)⟩
  · -- Step 4: Subsingleton spaces embed trivially into `Fin 0`
    have hSub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hNontriv
    have hK1 : 1 ≤ K := hK.one_le
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
    refine ⟨0, fun _ ↦ 0, by rw [Nat.cast_zero]; positivity, fun x y ↦ ?_⟩
    have hxy : x = y := hSub.elim x y
    subst hxy
    rw [dist_self, Real.zero_rpow h1mε_pos.ne', dist_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Snowflaking-carrier formulation of `Metric.exists_assouad_naorNeiman_embedding`: for every
nonempty metric space $X$ with doubling constant $K$, exponent $1/2 \le \alpha < 1$, and
$0 < \delta \le 1$, the $\alpha$-snowflaking `Metric.Snowflaking X α` admits a Euclidean embedding
into dimension $D \le C_2 (\log K) / \delta$ with bi-Lipschitz distortion at most
$C_1 ((\log K) / (1 - \alpha))^{1 + \delta}$. -/
theorem exists_assouad_naorNeiman_snowflaking.{u} :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {X : Type u} [MetricSpace X] [Nonempty X] {K : ℕ},
        IsDoublingWith K X →
        ∀ {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) {δ : ℝ},
          0 < δ → δ ≤ 1 →
          ∃ (D : ℕ)
            (f : Snowflaking X α (lt_of_lt_of_le (by norm_num) hα_lo) hα_hi.le →
              EuclideanSpace ℝ (Fin D)),
            (D : ℝ) ≤ C₂ * (Real.log (K : ℝ) / δ) ∧
            IsBiLipschitzDistortion (C₁ * (Real.log (K : ℝ) / (1 - α)) ^ (1 + δ)) f := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hNN⟩ := exists_assouad_naorNeiman_embedding.{u}
  refine ⟨C₁, C₂, hC₁, hC₂, fun {X} _ _ {K} hK {α} hα_lo hα_hi {δ} hδ₀ hδ₁ ↦ ?_⟩
  have hε₀ : 0 < 1 - α := sub_pos.mpr hα_hi
  have hε₁ : 1 - α ≤ 2⁻¹ := by norm_num at hα_lo ⊢; linarith
  obtain ⟨D, f, hD, hf⟩ := hNN hK hε₀ hε₁ hδ₀ hδ₁
  refine ⟨D, fun x ↦ f x.ofSnowflaking, hD, ?_⟩
  refine IsBiLipschitzDistortion.of_dist_bounds zero_lt_one (by rw [div_one]) fun x y ↦ ?_
  have hxy := hf x.ofSnowflaking y.ofSnowflaking
  have hsub : 1 - (1 - α) = α := by ring
  have hdist : dist x.ofSnowflaking y.ofSnowflaking ^ α = dist x y := rfl
  rw [hsub, hdist] at hxy
  simpa only [one_mul] using hxy

/-- **Assouad's Embedding Theorem** (deduced from `Metric.exists_assouad_naorNeiman_embedding` by
iterated snowflaking): for every doubling metric space $X$ and every snowflaking exponent
$\alpha \in (0, 1)$, `Metric.Snowflaking X α` admits a finite-distortion bi-Lipschitz embedding into
finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin D)`. -/
theorem exists_biLipschitzDistortion_snowflaking_euclidean.{u} {X : Type u} [MetricSpace X]
    [IsDoubling X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (D : ℕ) (C : ℝ) (f : Snowflaking X α hα₀ hα₁.le → EuclideanSpace ℝ (Fin D)),
      IsBiLipschitzDistortion C f := by
  -- Step 1: Base range `1 / 2 ≤ β < 1` via `exists_assouad_naorNeiman_snowflaking`
  have h_half : ∀ {β : ℝ} (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1),
      ∃ (D : ℕ) (C : ℝ)
        (f : Snowflaking X β (lt_of_lt_of_le (by norm_num) hβ_lo) hβ_hi.le →
          EuclideanSpace ℝ (Fin D)),
        IsBiLipschitzDistortion C f := by
    intro β hβ_lo hβ_hi
    by_cases hX : Nonempty X
    · obtain ⟨K, hK⟩ := IsDoubling.exists_isDoublingWith (X := X)
      obtain ⟨C₁, C₂, -, -, hNN⟩ := exists_assouad_naorNeiman_snowflaking.{u}
      obtain ⟨D, f, -, hf⟩ := hNN hK hβ_lo hβ_hi zero_lt_one le_rfl
      exact ⟨D, _, f, hf⟩
    · rw [not_nonempty_iff] at hX
      have hSub :
          Subsingleton (Snowflaking X β (lt_of_lt_of_le (by norm_num) hβ_lo) hβ_hi.le) :=
        ⟨fun x ↦ False.elim (hX.false x.ofSnowflaking)⟩
      exact ⟨0, 1, fun x ↦ False.elim (hX.false x.ofSnowflaking),
        IsBiLipschitzDistortion.of_subsingleton 1 _⟩
  -- Step 2: Dyadic induction on `n` for `(1 / 2) ^ (n + 1) ≤ β < 1`
  have h_aux : ∀ (n : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1), (1 / 2 : ℝ) ^ (n + 1) ≤ β →
      ∃ (D : ℕ) (C : ℝ) (f : Snowflaking X β hβ₀ hβ₁.le → EuclideanSpace ℝ (Fin D)),
        IsBiLipschitzDistortion C f := by
    intro n
    induction n with
    | zero =>
      intro β hβ₀ hβ₁ hpow
      have hβ_lo : 1 / 2 ≤ β := by simpa only [zero_add, pow_one] using hpow
      exact h_half hβ_lo hβ₁
    | succ n ih =>
      intro β hβ₀ hβ₁ hpow
      by_cases hle : (1 / 2 : ℝ) ^ (n + 1) ≤ β
      · exact ih hβ₀ hβ₁ hle
      · push Not at hle
        have h2β₀ : 0 < 2 * β := by positivity
        have hpow_le_half : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2β₁ : 2 * β < 1 := by linarith
        have h2β_pow : (1 / 2 : ℝ) ^ (n + 1) ≤ 2 * β := by
          rw [pow_succ] at hpow
          linarith
        obtain ⟨D₁, C₁, g₁, hg₁⟩ := ih h2β₀ h2β₁ h2β_pow
        obtain ⟨K₂, hK₂⟩ := IsDoubling.exists_isDoublingWith (X := EuclideanSpace ℝ (Fin D₁))
        obtain ⟨C₁', C₂', -, -, hNN'⟩ := exists_assouad_naorNeiman_snowflaking.{0}
        obtain ⟨D₂, g₂, -, hg₂⟩ := hNN' hK₂ (le_refl (1 / 2)) (by norm_num) zero_lt_one le_rfl
        set C₂ : ℝ := C₁' * (Real.log (K₂ : ℝ) / (1 - 1 / 2)) ^ (1 + (1 : ℝ))
        obtain ⟨g₁', hg₁'⟩ := (hg₁.mono (le_max_left C₁ 1)).exists_normalized
        obtain ⟨g₂', hg₂'⟩ := (hg₂.mono (le_max_left C₂ 1)).exists_normalized
        let h : Snowflaking X β hβ₀ hβ₁.le → EuclideanSpace ℝ (Fin D₂) := fun x ↦
          g₂' (Snowflaking.toSnowflaking (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking)))
        refine ⟨D₂, max C₂ 1 * (max C₁ 1) ^ (1 / 2 : ℝ), h, ?_⟩
        refine IsBiLipschitzDistortion.of_dist_bounds zero_lt_one (by rw [div_one]) fun x y ↦ ?_
        have h1 := hg₁' (Snowflaking.toSnowflaking x.ofSnowflaking)
          (Snowflaking.toSnowflaking y.ofSnowflaking)
        have h2 := hg₂'
          (Snowflaking.toSnowflaking (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking)))
          (Snowflaking.toSnowflaking (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking)))
        simp only [Snowflaking.dist_toSnowflaking_toSnowflaking] at h1 h2
        have hdist_xy : dist x y = dist x.ofSnowflaking y.ofSnowflaking ^ β := rfl
        have hpow_mul : (dist x.ofSnowflaking y.ofSnowflaking ^ (2 * β)) ^ (1 / 2 : ℝ) =
            dist x y := by
          rw [← Real.rpow_mul dist_nonneg, show (2 * β) * (1 / 2 : ℝ) = β by ring, hdist_xy]
        have hlo_pow : dist x y ≤
            dist (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking))
              (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking)) ^ (1 / 2 : ℝ) := by
          calc dist x y
              = (dist x.ofSnowflaking y.ofSnowflaking ^ (2 * β)) ^ (1 / 2 : ℝ) := hpow_mul.symm
            _ ≤ (dist (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking))
                  (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking))) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h1.1 (by norm_num)
        have hhi_pow :
            dist (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking))
              (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking)) ^ (1 / 2 : ℝ) ≤
            (max C₁ 1) ^ (1 / 2 : ℝ) * dist x y := by
          calc dist (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking))
                (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking)) ^ (1 / 2 : ℝ)
              ≤ (max C₁ 1 * dist x.ofSnowflaking y.ofSnowflaking ^ (2 * β)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow dist_nonneg h1.2 (by norm_num)
            _ = (max C₁ 1) ^ (1 / 2 : ℝ) *
                  (dist x.ofSnowflaking y.ofSnowflaking ^ (2 * β)) ^ (1 / 2 : ℝ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (max C₁ 1) ^ (1 / 2 : ℝ) * dist x y := by rw [hpow_mul]
        refine ⟨one_mul (dist x y) |>.symm ▸ hlo_pow.trans h2.1, ?_⟩
        calc dist (h x) (h y)
            ≤ max C₂ 1 *
                dist (g₁' (Snowflaking.toSnowflaking x.ofSnowflaking))
                  (g₁' (Snowflaking.toSnowflaking y.ofSnowflaking)) ^ (1 / 2 : ℝ) := h2.2
          _ ≤ max C₂ 1 * ((max C₁ 1) ^ (1 / 2 : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hhi_pow (by positivity)
          _ = (max C₂ 1 * (max C₁ 1) ^ (1 / 2 : ℝ)) * dist x y := by ring
  -- Step 3: Pick `k` with `(1 / 2) ^ (k + 1) ≤ α`
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / α) (by norm_num : (1 : ℝ) < 2)
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ α := by
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hinv : 1 / (2 : ℝ) ^ k < α := by
      rw [one_div, inv_lt_comm₀ h2k hα₀, ← one_div]
      exact hk
    have hpowk : (1 / 2 : ℝ) ^ k < α := by simpa only [one_div, inv_pow] using hinv
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    exact hle.trans hpowk.le
  exact h_aux k hα₀ hα₁ hpow

end NaorNeimanEmbedding

/-! ### Base Cases and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- The canonical two-point metric subspace `{0, 1} ⊆ ℝ` is metric doubling with constant `2`. -/
theorem isDoublingWith_two_unitPair : IsDoublingWith 2 ({(0 : ℝ), 1} : Set ℝ) := by
  intro x r hr
  let s : Finset ({(0 : ℝ), 1} : Set ℝ) :=
    {⟨0, mem_insert _ _⟩, ⟨1, mem_insert_of_mem _ (mem_singleton _)⟩}
  refine ⟨s, Finset.card_insert_le _ _, fun z _ ↦ ?_⟩
  rcases z with ⟨z, hz⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact mem_iUnion₂.mpr
      ⟨⟨0, mem_insert _ _⟩, Finset.mem_insert_self _ _, mem_closedBall_self (by positivity)⟩
  · exact mem_iUnion₂.mpr
      ⟨⟨1, mem_insert_of_mem _ (mem_singleton _)⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), mem_closedBall_self (by positivity)⟩

/-- The two-point metric space `{0, 1} ⊆ ℝ` embeds into `EuclideanSpace ℝ (Fin 1)` with
bi-Lipschitz distortion `1`. -/
theorem isBiLipschitzDistortion_unitPair_euclideanOne :
    ∃ f : ({(0 : ℝ), 1} : Set ℝ) → EuclideanSpace ℝ (Fin 1), IsBiLipschitzDistortion 1 f := by
  refine ⟨fun x ↦ EuclideanSpace.single 0 (x : ℝ), ?_⟩
  refine Isometry.isBiLipschitzDistortion ?_
  intro x y
  rw [edist_dist, edist_dist, PiLp.dist_single_same, Subtype.dist_eq]

/-- Explicit Naor–Neiman snowflaking embedding on `{0, 1} ⊆ ℝ`: with constants `C₁ = 1`, `C₂ = 2`,
and target dimension `D = 1`, the quantitative snowflaking bounds hold for every `0 < ε ≤ 1 / 2`
and `0 < δ ≤ 1`. -/
theorem exists_assouad_naorNeiman_unitPair :
    ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
      ∃ (D : ℕ) (f : ({(0 : ℝ), 1} : Set ℝ) → EuclideanSpace ℝ (Fin D)),
        (D : ℝ) ≤ 2 * (Real.log (2 : ℝ) / δ) ∧
        ∀ x y : ({(0 : ℝ), 1} : Set ℝ),
          dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ 1 * (Real.log (2 : ℝ) / ε) ^ (1 + δ) * dist x y ^ (1 - ε) := by
  intro ε δ hε₀ hε₁ hδ₀ hδ₁
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
    norm_num at h
    exact h
  have hD_le : (1 : ℝ) ≤ 2 * (Real.log (2 : ℝ) / δ) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    have h2 : Real.log 2 ≤ Real.log 2 / δ := le_div_self (by linarith) hδ₀ hδ₁
    linarith
  have hlog_div : 1 ≤ Real.log (2 : ℝ) / ε := by
    have hle : (2 : ℝ) / 3 / (1 / 2) ≤ Real.log 2 / ε :=
      div_le_div₀ (by positivity) hlog2.le hε₀ hε₁
    linarith
  have hcoeff : 1 ≤ 1 * (Real.log (2 : ℝ) / ε) ^ (1 + δ) := by
    rw [one_mul]
    exact Real.one_le_rpow hlog_div (by linarith)
  refine ⟨1, fun x ↦ EuclideanSpace.single 0 (x : ℝ), by simpa only [Nat.cast_one] using hD_le,
    fun x y ↦ ?_⟩
  have hdist_eq : dist (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (x : ℝ))
      (EuclideanSpace.single 0 (y : ℝ)) = dist x y := by
    rw [PiLp.dist_single_same, Subtype.dist_eq]
  have hdist_01 : dist x y = 0 ∨ dist x y = 1 := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hsnow : dist x y ^ (1 - ε) = dist x y := by
    rcases hdist_01 with h0 | h1
    · rw [h0, Real.zero_rpow (by linarith)]
    · rw [h1, Real.one_rpow]
  rw [hdist_eq, hsnow]
  exact ⟨le_rfl, le_mul_of_one_le_left dist_nonneg hcoeff⟩

/-- `ℝ` (which is doubling with constant `2`) embeds isometrically into
`EuclideanSpace ℝ (Fin 1)` with bi-Lipschitz distortion `1`. -/
theorem isBiLipschitzDistortion_real_euclideanOne :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 1), IsBiLipschitzDistortion 1 f :=
  ⟨fun x ↦ EuclideanSpace.single 0 x,
    Isometry.isBiLipschitzDistortion fun _ _ ↦ by
      rw [edist_dist, edist_dist, PiLp.dist_single_same]⟩

/-- Doubling necessity: no non-doubling pseudometric space admits a finite-distortion bi-Lipschitz
embedding into any finite-dimensional Euclidean space. -/
theorem not_exists_isBiLipschitzDistortion_euclidean_of_not_isDoubling
    {X : Type*} [PseudoMetricSpace X] (hX : ¬ IsDoubling X) :
    ∀ (D : ℕ) (f : X → EuclideanSpace ℝ (Fin D)) (C : ℝ), ¬ IsBiLipschitzDistortion C f :=
  fun _ _ _ hf ↦ hX hf.isDoubling

/-- Concrete non-doubling obstruction: `ℓ^∞(ℕ) = (ℕ →ᵇ ℝ)` admits no bi-Lipschitz embedding into
any finite-dimensional Euclidean space. -/
theorem not_exists_isBiLipschitzDistortion_euclidean_bcf :
    ∀ (D : ℕ) (f : (ℕ →ᵇ ℝ) → EuclideanSpace ℝ (Fin D)) (C : ℝ),
      ¬ IsBiLipschitzDistortion C f :=
  not_exists_isBiLipschitzDistortion_euclidean_of_not_isDoubling
    not_isDoubling_boundedContinuousFunction_nat_real

/-- Doubling sharpness for snowflakes: for every `0 < α ≤ 1`, the non-doubling space `ℕ →ᵇ ℝ`
admits no `α`-snowflake embedding into any `EuclideanSpace ℝ (Fin D)` with any positive lower and
upper distortion bounds `c, C`. -/
theorem not_exists_snowflake_embedding_euclidean_bcf {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∀ (D : ℕ) (f : (ℕ →ᵇ ℝ) → EuclideanSpace ℝ (Fin D)) (c C : ℝ), 0 < c →
      ¬ ∀ x y : ℕ →ᵇ ℝ,
        c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ α := by
  intro D f c C hc hf
  let g : Snowflaking (ℕ →ᵇ ℝ) α hα₀ hα₁ → EuclideanSpace ℝ (Fin D) := fun x ↦ f x.ofSnowflaking
  have hg : IsBiLipschitzDistortion (C / c) g := by
    refine IsBiLipschitzDistortion.of_dist_bounds hc le_rfl fun x y ↦ ?_
    have hdist : dist x y = dist x.ofSnowflaking y.ofSnowflaking ^ α := rfl
    rw [hdist]
    exact hf x.ofSnowflaking y.ofSnowflaking
  have hdoub_snow : IsDoubling (Snowflaking (ℕ →ᵇ ℝ) α hα₀ hα₁) := hg.isDoubling
  have hdoub : IsDoubling (ℕ →ᵇ ℝ) := (Snowflaking.isDoubling_iff hα₀ hα₁).mp hdoub_snow
  exact not_isDoubling_boundedContinuousFunction_nat_real hdoub

/-- Bounds on the clamped floor cell index for a coordinate normalized into `[0, N]`. -/
private lemma nat_floor_min_bounds {u : ℝ} {N : ℕ} (hu₀ : 0 ≤ u) (huN : u ≤ N) (hN : 0 < N) :
    ((min (Nat.floor u) (N - 1) : ℕ) : ℝ) ≤ u ∧
      u ≤ ((min (Nat.floor u) (N - 1) : ℕ) : ℝ) + 1 := by
  constructor
  · have h1 : ((min (Nat.floor u) (N - 1) : ℕ) : ℝ) ≤ (Nat.floor u : ℝ) := by
      exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le hu₀)
  · by_cases hle : Nat.floor u ≤ N - 1
    · rw [min_eq_left hle]
      exact (Nat.lt_floor_add_one u).le
    · rw [min_eq_right (Nat.le_of_not_ge hle)]
      have hsub : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub hN, Nat.cast_one]
        ring
      rwa [hsub]

/-- Two reals sharing the same clamped `N`-grid cell in `[-B, B]` differ by at most
`w = 2 * B / N`. -/
private lemma dist_le_of_grid_cell_eq {y₁ y₂ y₀ B : ℝ} {N : ℕ} (hN : 0 < N)
    (hB : 0 < B) (hy₁ : |y₁ - y₀| ≤ B) (hy₂ : |y₂ - y₀| ≤ B)
    (heq : min (Nat.floor ((y₁ - (y₀ - B)) / (2 * B / (N : ℝ)))) (N - 1) =
      min (Nat.floor ((y₂ - (y₀ - B)) / (2 * B / (N : ℝ)))) (N - 1)) :
    dist y₁ y₂ ≤ 2 * B / (N : ℝ) := by
  let w : ℝ := 2 * B / (N : ℝ)
  have hw_pos : 0 < w := by positivity
  have hmem : ∀ y : ℝ, |y - y₀| ≤ B → 0 ≤ (y - (y₀ - B)) / w ∧ (y - (y₀ - B)) / w ≤ N := by
    intro y hy
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy
    refine ⟨div_nonneg (by linarith) hw_pos.le, ?_⟩
    calc (y - (y₀ - B)) / w
        ≤ (2 * B) / (2 * B / (N : ℝ)) := div_le_div_of_nonneg_right (by linarith) hw_pos.le
      _ = N := by field_simp
  obtain ⟨hu1₀, hu1N⟩ := hmem y₁ hy₁
  obtain ⟨hu2₀, hu2N⟩ := hmem y₂ hy₂
  have hb1 := nat_floor_min_bounds hu1₀ hu1N hN
  have hb2 := nat_floor_min_bounds hu2₀ hu2N hN
  have heq' : min (Nat.floor ((y₁ - (y₀ - B)) / w)) (N - 1) =
      min (Nat.floor ((y₂ - (y₀ - B)) / w)) (N - 1) := heq
  rw [heq'] at hb1
  have hdiv_abs : |((y₁ - (y₀ - B)) / w) - ((y₂ - (y₀ - B)) / w)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
  have hsub_eq : (y₁ - (y₀ - B)) / w - (y₂ - (y₀ - B)) / w = (y₁ - y₂) / w := by ring
  rw [hsub_eq, abs_div, abs_of_pos hw_pos, div_le_one hw_pos] at hdiv_abs
  rwa [Real.dist_eq]

/-- Dimension-growth lower bound on `ℝ`: any `α`-snowflake bi-Lipschitz embedding (`0 < α`) of `ℝ`
into `EuclideanSpace ℝ (Fin D)` forces `1 ≤ D * α`. In particular, when `α = 1 - ε` (`ε < 1`), the
target dimension must satisfy `D ≥ (1 - ε)⁻¹`. -/
theorem one_le_dim_mul_one_sub_of_snowflake_euclidean_real
    {D : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin D)} {a b ε : ℝ}
    (ha : 0 < a) (hε₁ : ε < 1)
    (hf : ∀ x y : ℝ,
      a * dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ b * dist x y ^ (1 - ε)) :
    1 ≤ (D : ℝ) * (1 - ε) := by
  -- Step 1: Rule out `D = 0` and establish nonnegativity of `b`
  have hα : 0 < 1 - ε := sub_pos.mpr hε₁
  have h01_dist : dist (0 : ℝ) 1 = 1 := by simp only [Real.dist_eq, zero_sub, abs_neg, abs_one]
  have hD_pos : 0 < D := by
    by_contra hD0
    have hD_eq : D = 0 := by omega
    subst hD_eq
    have hlo := (hf 0 1).1
    have hdist0 : dist (f 0) (f 1) = 0 := Subsingleton.elim (f 0) (f 1) ▸ dist_self _
    rw [hdist0, h01_dist, Real.one_rpow, mul_one] at hlo
    linarith
  have hD_real_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hb_nonneg : 0 ≤ b := by
    have h01 := (hf 0 1).2
    rw [h01_dist, Real.one_rpow, mul_one] at h01
    exact dist_nonneg.trans h01
  let B : ℝ := max b 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hb_le_B : b ≤ B := le_max_left b 1
  -- Step 2: Assume `D * (1 - ε) < 1` and choose dyadic grid size `M = 2 ^ k`
  by_contra hlt
  push Not at hlt
  have hθ : 0 < 1 - (D : ℝ) * (1 - ε) := sub_pos.mpr hlt
  let K : ℝ := (2 * B * √(D : ℝ) / a + 1) ^ D
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hθ)
  let M : ℕ := 2 ^ k
  have hM_pos : 0 < M := by positivity
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_one_le : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  have hk_rpow : K < (M : ℝ) ^ (1 - (D : ℝ) * (1 - ε)) := by
    have h2pow : ((2 : ℝ) ^ (1 - (D : ℝ) * (1 - ε))) ^ k = (M : ℝ) ^ (1 - (D : ℝ) * (1 - ε)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (D : ℝ) * (1 - ε))) k,
        ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      push_cast [M]
      rfl
    rwa [h2pow] at hk
  let x : Fin (M + 1) → ℝ := fun j ↦ (j : ℝ) / (M : ℝ)
  let N : ℕ := Nat.floor (2 * B * √(D : ℝ) / a * (M : ℝ) ^ (1 - ε)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * B * √(D : ℝ) / a * (M : ℝ) ^ (1 - ε) < N := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hMα_ge_one : 1 ≤ (M : ℝ) ^ (1 - ε) := Real.one_le_rpow hM_one_le hα.le
  have hN_le : (N : ℝ) ≤ (2 * B * √(D : ℝ) / a + 1) * (M : ℝ) ^ (1 - ε) := by
    have hfl : (Nat.floor (2 * B * √(D : ℝ) / a * (M : ℝ) ^ (1 - ε)) : ℝ) ≤
        2 * B * √(D : ℝ) / a * (M : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
    push_cast [N]
    linarith
  -- Step 3: Pigeonhole map into the `N^D` coordinate box is injective
  let w : ℝ := 2 * B / (N : ℝ)
  let g : Fin (M + 1) → (Fin D → Fin N) := fun j i ↦
    ⟨min (Nat.floor (((f (x j)) i - ((f 0) i - B)) / w)) (N - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.pred_lt hN_pos.ne')⟩
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ heq
    by_contra hne
    have hj_dist : 1 / (M : ℝ) ≤ dist (x j₁) (x j₂) := by
      have hne_nat : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
      have hge1 : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_nat with hlt_n | hgt_n
        · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt_n
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt_n
          rw [abs_of_nonneg (by linarith)]
          linarith
      rw [Real.dist_eq]
      dsimp only [x]
      rw [← sub_div, abs_div, abs_of_pos hM_real_pos]
      exact div_le_div_of_nonneg_right hge1 hM_real_pos.le
    have hfx_lo : a / (M : ℝ) ^ (1 - ε) ≤ dist (f (x j₁)) (f (x j₂)) := by
      have h1 := (hf (x j₁) (x j₂)).1
      have h2 : (1 / (M : ℝ)) ^ (1 - ε) ≤ dist (x j₁) (x j₂) ^ (1 - ε) :=
        Real.rpow_le_rpow (by positivity) hj_dist hα.le
      have h3 : (1 / (M : ℝ)) ^ (1 - ε) = 1 / (M : ℝ) ^ (1 - ε) := by
        rw [one_div, Real.inv_rpow hM_real_pos.le, one_div]
      rw [h3] at h2
      have h4 : a * (1 / (M : ℝ) ^ (1 - ε)) ≤ dist (f (x j₁)) (f (x j₂)) :=
        (mul_le_mul_of_nonneg_left h2 ha.le).trans h1
      rwa [mul_one_div] at h4
    have hcoord_bound : ∀ j : Fin (M + 1), ∀ i : Fin D,
        |(f (x j)) i - (f 0) i| ≤ B := fun j i ↦ by
      have hx0 : dist (x j) 0 ≤ 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        dsimp only [x]
        exact div_le_one_of_le₀ (by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)) hM_real_pos.le
      have hdist_f : dist (f (x j)) (f 0) ≤ B := by
        calc dist (f (x j)) (f 0)
            ≤ b * dist (x j) 0 ^ (1 - ε) := (hf (x j) 0).2
          _ ≤ b * (1 : ℝ) ^ (1 - ε) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx0 hα.le) hb_nonneg
          _ = b := by rw [Real.one_rpow, mul_one]
          _ ≤ B := hb_le_B
      calc |(f (x j)) i - (f 0) i|
          = dist ((f (x j)) i) ((f 0) i) := (Real.dist_eq _ _).symm
        _ ≤ dist (f (x j)) (f 0) := PiLp.dist_apply_le _ _ i
        _ ≤ B := hdist_f
    have hcoord_diff : ∀ i : Fin D, dist ((f (x j₁)) i) ((f (x j₂)) i) ≤ w := fun i ↦
      dist_le_of_grid_cell_eq hN_pos hB_pos (hcoord_bound j₁ i) (hcoord_bound j₂ i)
        (congrArg Fin.val (congrFun heq i))
    have hw_lt : w < a / (√(D : ℝ) * (M : ℝ) ^ (1 - ε)) := by
      have hden_pos : 0 < √(D : ℝ) * (M : ℝ) ^ (1 - ε) := by positivity
      dsimp only [w]
      rw [div_lt_div_iff₀ hN_real_pos hden_pos]
      have hmul : 2 * B * (√(D : ℝ) * (M : ℝ) ^ (1 - ε)) =
          a * (2 * B * √(D : ℝ) / a * (M : ℝ) ^ (1 - ε)) := by field_simp
      rw [hmul]
      exact mul_lt_mul_of_pos_left hN_gt ha
    have hdist_lt : dist (f (x j₁)) (f (x j₂)) < a / (M : ℝ) ^ (1 - ε) := by
      have hsq_sum : dist (f (x j₁)) (f (x j₂)) ^ 2 ≤ (D : ℝ) * w ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        calc ∑ i : Fin D, dist ((f (x j₁)) i) ((f (x j₂)) i) ^ 2
            ≤ ∑ _i : Fin D, w ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ dist_nonneg (hcoord_diff i) 2
          _ = (D : ℝ) * w ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hw_sq : (D : ℝ) * w ^ 2 < (a / (M : ℝ) ^ (1 - ε)) ^ 2 := by
        have hsqrt_sq : (√(D : ℝ) * w) ^ 2 = (D : ℝ) * w ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hD_real_pos.le]
        rw [← hsqrt_sq]
        have hprod_lt : √(D : ℝ) * w < a / (M : ℝ) ^ (1 - ε) := by
          have h1 := mul_lt_mul_of_pos_left hw_lt (Real.sqrt_pos.mpr hD_real_pos)
          have h2 : √(D : ℝ) * (a / (√(D : ℝ) * (M : ℝ) ^ (1 - ε))) =
              a / (M : ℝ) ^ (1 - ε) := by
            have hsq0 : √(D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_real_pos).ne'
            field_simp
          rwa [h2] at h1
        exact pow_lt_pow_left₀ hprod_lt (by positivity) (by norm_num)
      have hsq_lt : dist (f (x j₁)) (f (x j₂)) ^ 2 < (a / (M : ℝ) ^ (1 - ε)) ^ 2 :=
        hsq_sum.trans_lt hw_sq
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    linarith
  -- Step 4: Cardinality comparison yields `M ^ (1 - D * (1 - ε)) < K`, contradicting `hk_rpow`
  have hcard_le : M + 1 ≤ N ^ D := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
  have hreal_le : (M : ℝ) < (N : ℝ) ^ D := by
    have h1 : (M : ℝ) + 1 ≤ (N : ℝ) ^ D := by exact_mod_cast hcard_le
    linarith
  have hN_pow : (N : ℝ) ^ D ≤ K * (M : ℝ) ^ ((D : ℝ) * (1 - ε)) := by
    calc (N : ℝ) ^ D
        ≤ ((2 * B * √(D : ℝ) / a + 1) * (M : ℝ) ^ (1 - ε)) ^ D :=
          pow_le_pow_left₀ hN_real_pos.le hN_le D
      _ = K * ((M : ℝ) ^ (1 - ε)) ^ D := by rw [mul_pow]
      _ = K * (M : ℝ) ^ ((D : ℝ) * (1 - ε)) := by
          rw [← Real.rpow_natCast ((M : ℝ) ^ (1 - ε)) D,
            ← Real.rpow_mul hM_real_pos.le, mul_comm (1 - ε) (D : ℝ)]
  have hlt_K : (M : ℝ) < K * (M : ℝ) ^ ((D : ℝ) * (1 - ε)) := hreal_le.trans_le hN_pow
  have hM_Dα_pos : 0 < (M : ℝ) ^ ((D : ℝ) * (1 - ε)) := Real.rpow_pos_of_pos hM_real_pos _
  have hdiv_lt : (M : ℝ) ^ (1 - (D : ℝ) * (1 - ε)) < K := by
    have h1 : (M : ℝ) / (M : ℝ) ^ ((D : ℝ) * (1 - ε)) < K := (div_lt_iff₀ hM_Dα_pos).mpr hlt_K
    have hpow_sub : (M : ℝ) / (M : ℝ) ^ ((D : ℝ) * (1 - ε)) =
        (M : ℝ) ^ (1 - (D : ℝ) * (1 - ε)) := by
      rw [Real.rpow_sub hM_real_pos, Real.rpow_one]
    rwa [hpow_sub] at h1
  linarith

/-- Sharpness of the upper bound on `ε`: on `ℝ` (which is doubling with constant `2`), there does
not exist a uniform dimension bound `C₂` holding for all `0 < ε < 1` with `(1 - ε)`-snowflaking
Euclidean embeddings. -/
theorem not_exists_dim_indep_snowflake_euclidean_real :
    ¬ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (D : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin D)) (a b : ℝ),
          0 < a ∧ (D : ℝ) ≤ C₂ ∧
          ∀ x y : ℝ,
            a * dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ b * dist x y ^ (1 - ε) := by
  rintro ⟨C₂, hC₂, h⟩
  let ε : ℝ := max (1 / 2) (1 - 1 / (2 * (C₂ + 1)))
  have hε₀ : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h_sub_pos : 0 < 1 / (2 * (C₂ + 1)) := by positivity
  have hε₁ : ε < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨D, f, a, b, ha, hD, hf⟩ := h hε₀ hε₁
  have h1le := one_le_dim_mul_one_sub_of_snowflake_euclidean_real ha hε₁ hf
  have h_one_sub_le : 1 - ε ≤ 1 / (2 * (C₂ + 1)) := by
    have hle := le_max_right (1 / 2 : ℝ) (1 - 1 / (2 * (C₂ + 1)))
    change 1 - 1 / (2 * (C₂ + 1)) ≤ ε at hle
    linarith
  have hmul_le : (D : ℝ) * (1 - ε) ≤ C₂ * (1 / (2 * (C₂ + 1))) :=
    mul_le_mul hD h_one_sub_le (sub_pos.mpr hε₁).le (by positivity)
  have hlt_one : C₂ * (1 / (2 * (C₂ + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

end WitnessesAndSharpness

end Metric

end
