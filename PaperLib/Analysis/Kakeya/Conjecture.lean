module

public import PaperLib.Analysis.Kakeya.Basic

/-!
# Canonical Three-Dimensional Kakeya Maximal Conjectures, Cube Localization, and Witnesses

This module defines the canonical open 3D Kakeya maximal operator conjectures as `Prop`-valued
predicates:
* `MeasureTheory.HasDualKakeyaMaximal3D`
  ($\mathcal{K}^*(\otimes_1 L^\infty \to L^{3/2}; \varepsilon)$)
  and `MeasureTheory.DualKakeyaMaximalConjecture3D`;
* `MeasureTheory.IsNuDisjointPatches`, `MeasureTheory.HasDisjointTrilinearKakeya3D`
  ($\mathcal{K}^*_{\mathrm{disj}\,\nu}(\otimes_3 L^\infty \to L^{1/2}; \varepsilon)$), and
  `MeasureTheory.DisjointTrilinearKakeyaConjecture3D`.

Alongside the canonical conjectures, we prove unconditionally under standard Lean axioms:
* the three-factor Hölder deduction
  `MeasureTheory.hasDisjointTrilinearKakeya3D_of_hasDualKakeyaMaximal3D`
  and `MeasureTheory.disjointTrilinearKakeyaConjecture3D_of_dualKakeyaMaximalConjecture3D`;
* the cube-tiling localization equivalences `MeasureTheory.hasDualKakeyaMaximal3D_iff_cubeLocalized`
  and `MeasureTheory.hasDisjointTrilinearKakeya3D_iff_cubeLocalized` reducing both estimates to
  tubes contained in $[-2, 2]^3$;
* intended-domain non-vacuity and sharpness witnesses: single-tube estimate
  (`MeasureTheory.hasDualKakeyaMaximal3D_singleTube`), unconditional $2/3$-loss estimate
  (`MeasureTheory.hasDualKakeyaMaximal3D_two_thirds`), standard-basis $\nu$-disjoint patches
  (`MeasureTheory.isNuDisjointPatches_standardBasis`), and Kakeya bush sharpness for $p > 3/2$
  (`MeasureTheory.bush_sharpness_of_gt_three_halves`,
  `MeasureTheory.not_hasDualKakeyaMaximal3D_of_neg`).

## Main declarations

* `MeasureTheory.HasDualKakeyaMaximal3D`, `MeasureTheory.DualKakeyaMaximalConjecture3D`.
* `MeasureTheory.IsNuDisjointPatches`, `MeasureTheory.HasDisjointTrilinearKakeya3D`,
  `MeasureTheory.DisjointTrilinearKakeyaConjecture3D`.
* `MeasureTheory.hasDisjointTrilinearKakeya3D_of_hasDualKakeyaMaximal3D`,
  `MeasureTheory.disjointTrilinearKakeyaConjecture3D_of_dualKakeyaMaximalConjecture3D`.
* `MeasureTheory.hasDualKakeyaMaximal3D_iff_cubeLocalized`,
  `MeasureTheory.hasDisjointTrilinearKakeya3D_iff_cubeLocalized`.
* `MeasureTheory.isNuDisjointPatches_standardBasis`,
  `MeasureTheory.hasDualKakeyaMaximal3D_singleTube`,
  `MeasureTheory.hasDualKakeyaMaximal3D_two_thirds`,
  `MeasureTheory.bush_sharpness_of_gt_three_halves`,
  `MeasureTheory.not_hasDualKakeyaMaximal3D_of_neg`.
-/

@[expose] public section

open scoped ENNReal BigOperators InnerProductSpace
open PaperLib.Analysis.NonlinearKineticDecoupling

namespace MeasureTheory

/-! ### Canonical 3D Kakeya maximal operator conjecture predicates -/

section ConjectureDefs

/-- **Dual Kakeya maximal estimate in $\mathbb{R}^3$** ($\mathcal{K}^*(\otimes_1 L^\infty \to
L^{3/2}; \varepsilon)$, cf. Rios and Sawyer (2025)): there exists
$C > 0$ such that every $\delta$-`projDist`-separated finite family of unit-length $\delta$-tubes
($0 < \delta < 1$) satisfies
$\lVert \sum_i \mathbf{1}_{T_i} \rVert_{L^{3/2}} \le C \delta^{-\varepsilon}$.
-/
def HasDualKakeyaMaximal3D (ε : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∀ i, ‖v i‖ = 1) →
      Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
      (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ENNReal.ofReal (C * δ ^ (-ε))

/-- Definitional unfolding of `MeasureTheory.HasDualKakeyaMaximal3D`. -/
lemma hasDualKakeyaMaximal3D_def (ε : ℝ) :
    HasDualKakeyaMaximal3D ε =
      (∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
          (∀ i, ‖v i‖ = 1) →
          Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
          (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
            ENNReal.ofReal (C * δ ^ (-ε))) :=
  rfl

lemma hasDualKakeyaMaximal3D_iff {ε : ℝ} :
    HasDualKakeyaMaximal3D ε ↔
      ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
          (∀ i, ‖v i‖ = 1) →
          Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
          (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
            ENNReal.ofReal (C * δ ^ (-ε)) :=
  Iff.rfl

/-- Monotonicity of `MeasureTheory.HasDualKakeyaMaximal3D` in the loss exponent `ε`. -/
lemma HasDualKakeyaMaximal3D.mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (h : HasDualKakeyaMaximal3D ε₁) :
    HasDualKakeyaMaximal3D ε₂ := by
  obtain ⟨C, hC_pos, hC⟩ := h
  refine ⟨C, hC_pos, fun δ hδ0 hδ1 N a v hv hsep ↦ (hC δ hδ0 hδ1 N a v hv hsep).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
  exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by linarith)

/-- **Dual form of the Kakeya maximal operator conjecture in $\mathbb{R}^3$** (cf. Wolff,
Bourgain, and Rios and Sawyer (2025)): `HasDualKakeyaMaximal3D ε` holds
for all `0 < ε < 1`. -/
def DualKakeyaMaximalConjecture3D : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → HasDualKakeyaMaximal3D ε

/-- Definitional unfolding of `MeasureTheory.DualKakeyaMaximalConjecture3D`. -/
lemma dualKakeyaMaximalConjecture3D_def :
    DualKakeyaMaximalConjecture3D = (∀ ε : ℝ, 0 < ε → ε < 1 → HasDualKakeyaMaximal3D ε) :=
  rfl

lemma dualKakeyaMaximalConjecture3D_iff :
    DualKakeyaMaximalConjecture3D ↔ ∀ ε : ℝ, 0 < ε → ε < 1 → HasDualKakeyaMaximal3D ε :=
  Iff.rfl

/-- A triple `Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))` is **`ν`-disjoint** if each patch lies on
the unit sphere with diameter `≤ ν` and distinct patches have `Metric.projDist ≥ ν`. -/
def IsNuDisjointPatches (ν : ℝ) (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ k, Ω k ⊆ Metric.sphere 0 1) ∧
  (∀ k, Metric.diam (Ω k) ≤ ν) ∧
  (∀ j k, j ≠ k → ∀ u ∈ Ω j, ∀ w ∈ Ω k, ν ≤ Metric.projDist u w)

/-- Definitional unfolding of `MeasureTheory.IsNuDisjointPatches`. -/
lemma isNuDisjointPatches_def (ν : ℝ) (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))) :
    IsNuDisjointPatches ν Ω =
      ((∀ k, Ω k ⊆ Metric.sphere 0 1) ∧
      (∀ k, Metric.diam (Ω k) ≤ ν) ∧
      (∀ j k, j ≠ k → ∀ u ∈ Ω j, ∀ w ∈ Ω k, ν ≤ Metric.projDist u w)) :=
  rfl

lemma isNuDisjointPatches_iff {ν : ℝ} {Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))} :
    IsNuDisjointPatches ν Ω ↔
      (∀ k, Ω k ⊆ Metric.sphere 0 1) ∧
      (∀ k, Metric.diam (Ω k) ≤ ν) ∧
      (∀ j k, j ≠ k → ∀ u ∈ Ω j, ∀ w ∈ Ω k, ν ≤ Metric.projDist u w) :=
  Iff.rfl

/-- **Disjoint trilinear dual Kakeya maximal estimate in $\mathbb{R}^3$**
($\mathcal{K}^*_{\mathrm{disj}\,\nu}(\otimes_3 L^\infty \to L^{1/2}; \varepsilon)$, cf. Rios and
Sawyer (2025)): there exists $C > 0$ such that for all $0 < \delta \le \nu$
and every $\nu$-disjoint triple of $\delta$-`projDist`-separated tube families,
$\lVert \prod_{k=1}^3 \sum_{T \in \mathbb{T}_k} \mathbf{1}_T \rVert_{L^{1/2}} \le
C \delta^{-\varepsilon}$.
-/
def HasDisjointTrilinearKakeya3D (ν ε : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ ν →
    ∀ (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))), IsNuDisjointPatches ν Ω →
      ∀ (N : Fin 3 → ℕ) (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)),
        (∀ k i, v k i ∈ Ω k) →
        (∀ k, Pairwise (fun i j ↦ δ ≤ Metric.projDist (v k i) (v k j))) →
        (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
            (2 : ℝ) ≤
          ENNReal.ofReal (C * δ ^ (-ε))

/-- Definitional unfolding of `MeasureTheory.HasDisjointTrilinearKakeya3D`. -/
lemma hasDisjointTrilinearKakeya3D_def (ν ε : ℝ) :
    HasDisjointTrilinearKakeya3D ν ε =
      (∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ ν →
        ∀ (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))), IsNuDisjointPatches ν Ω →
          ∀ (N : Fin 3 → ℕ) (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)),
            (∀ k i, v k i ∈ Ω k) →
            (∀ k, Pairwise (fun i j ↦ δ ≤ Metric.projDist (v k i) (v k j))) →
            (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
                (2 : ℝ) ≤
              ENNReal.ofReal (C * δ ^ (-ε))) :=
  rfl

lemma hasDisjointTrilinearKakeya3D_iff {ν ε : ℝ} :
    HasDisjointTrilinearKakeya3D ν ε ↔
      ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ ν →
        ∀ (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))), IsNuDisjointPatches ν Ω →
          ∀ (N : Fin 3 → ℕ) (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)),
            (∀ k i, v k i ∈ Ω k) →
            (∀ k, Pairwise (fun i j ↦ δ ≤ Metric.projDist (v k i) (v k j))) →
            (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
                (2 : ℝ) ≤
              ENNReal.ofReal (C * δ ^ (-ε)) :=
  Iff.rfl

/-- **Disjoint trilinear dual Kakeya maximal operator conjecture in $\mathbb{R}^3$**
(cf. Rios and Sawyer (2025)): `HasDisjointTrilinearKakeya3D ν ε` holds
for all `0 < ν < 1` and `0 < ε < 1`. -/
def DisjointTrilinearKakeyaConjecture3D : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 → HasDisjointTrilinearKakeya3D ν ε

/-- Definitional unfolding of `MeasureTheory.DisjointTrilinearKakeyaConjecture3D`. -/
lemma disjointTrilinearKakeyaConjecture3D_def :
    DisjointTrilinearKakeyaConjecture3D =
      (∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 → HasDisjointTrilinearKakeya3D ν ε) :=
  rfl

lemma disjointTrilinearKakeyaConjecture3D_iff :
    DisjointTrilinearKakeyaConjecture3D ↔
      ∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 → HasDisjointTrilinearKakeya3D ν ε :=
  Iff.rfl

end ConjectureDefs

/-! ### Linear-to-trilinear implication via generalized Hölder `(3, 3, 3)` -/

section LinearToTrilinear

private lemma card_le_packing_of_sep {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin 3)) (hv : ∀ i, ‖v i‖ = 1)
    (hsep : Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j))) :
    ∃ C₀ > (0 : ℝ), (N : ℝ) ≤ C₀ * δ ^ (-2 : ℝ) ∧
      ∀ (C₀' : ℝ), (∀ δ' ∈ Set.Ioc (0 : ℝ) 1, ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 →
        Metric.IsProjSeparated δ' (S : Set (EuclideanSpace ℝ (Fin 3))) →
        (S.card : ℝ) ≤ C₀' * δ' ^ (-2 : ℝ)) → (N : ℝ) ≤ C₀' * δ ^ (-2 : ℝ) := by
  classical
  obtain ⟨C₀, hC₀_pos, hpack⟩ := exists_sphere_finite_packing_bound_three
  have hpair := (Metric.pairwise_projDist_iff_injective_isProjSeparated hδ0 v).mp hsep
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image v
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hpair.1, Finset.card_univ, Fintype.card_fin]
  have hS_sph : (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hv i
  have hS_sep : Metric.IsProjSeparated δ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa [S] using hpair.2
  refine ⟨C₀, hC₀_pos, ?_, fun C₀' hpack' ↦ ?_⟩
  · rw [← hS_card]; exact hpack δ ⟨hδ0, hδ1⟩ S hS_sph hS_sep
  · rw [← hS_card]; exact hpack' δ ⟨hδ0, hδ1⟩ S hS_sph hS_sep

private lemma prod_tubeSum_rpow_half_le {N : Fin 3 → ℕ}
    (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)) (r L : ℝ) :
    (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) r L x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      ∏ k : Fin 3, (∫⁻ x, (tubeSumFinite (a k) (v k) r L x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun k x ↦ (tubeSumFinite (a k) (v k) r L x) ^ (3 / 2 : ℝ)
  have hF_meas : ∀ k : Fin 3, Measurable (F k) := fun k ↦
    (measurable_tubeSumFinite (a k) (v k) r L).pow_const (3 / 2)
  have hrew : ∀ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) r L x) ^ (1 / 2 : ℝ) =
      ∏ k : Fin 3, (F k x) ^ (1 / ((2 : ℝ) + 1)) := fun x ↦ by
    rw [Fin.prod_univ_three, Fin.prod_univ_three,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    simp only [F, ← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (1 / ((2 : ℝ) + 1)) = 1 / 2 by norm_num]
  have hhold := lintegral_fin_prod_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 F hF_meas
  rw [Nat.cast_ofNat] at hhold
  simp_rw [← hrew] at hhold
  refine (ENNReal.rpow_le_rpow hhold (by positivity : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [Fin.prod_univ_three, Fin.prod_univ_three,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine congr_arg₂ (· * ·) (congr_arg₂ (· * ·) ?_ ?_) ?_ <;>
    · dsimp only [F]; rw [← ENNReal.rpow_mul]; norm_num

private lemma trilinear_large_delta_bound (ν ε : ℝ) :
    ∃ C_lg > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → 1 ≤ δ → δ ≤ ν →
      ∀ (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))), IsNuDisjointPatches ν Ω →
        ∀ (N : Fin 3 → ℕ) (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)),
          (∀ k i, v k i ∈ Ω k) →
          (∀ k, Pairwise (fun i j ↦ δ ≤ Metric.projDist (v k i) (v k j))) →
          (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
              (2 : ℝ) ≤
            ENNReal.ofReal (C_lg * δ ^ (-ε)) := by
  classical
  obtain ⟨C₀, hC₀_pos, hpack⟩ := exists_sphere_finite_packing_bound_three
  refine ⟨C₀ ^ 3 * 4 * max 1 (2 ^ (ε / 2)), by positivity,
    fun δ hδ0 hδ1 _hδν Ω hΩ N a v hv_mem hv_sep ↦ ?_⟩
  by_cases hgt : √2 < δ
  · have hzero_N : ∃ k₀ : Fin 3, N k₀ = 0 := by
      by_contra hne; push Not at hne
      have h0 : 0 < N 0 := Nat.pos_of_ne_zero (hne 0)
      have h1 : 0 < N 1 := Nat.pos_of_ne_zero (hne 1)
      have hu_norm : ‖v 0 ⟨0, h0⟩‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hΩ.1 0 (hv_mem 0 ⟨0, h0⟩)
      have hw_norm : ‖v 1 ⟨0, h1⟩‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hΩ.1 1 (hv_mem 1 ⟨0, h1⟩)
      have hle := Metric.projDist_le_sqrt_two_of_norm_eq_one hu_norm hw_norm
      have hge := hΩ.2.2 0 1 (by decide) (v 0 ⟨0, h0⟩) (hv_mem 0 _) (v 1 ⟨0, h1⟩) (hv_mem 1 _)
      linarith
    obtain ⟨k₀, hk₀⟩ := hzero_N
    have hpt0 : ∀ x,
        (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) = 0 := fun x ↦ by
      have hprod0 : ∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        rw [tubeSumFinite_apply]
        have hempty : (Finset.univ : Finset (Fin (N k₀))) = ∅ := by
          rw [Finset.univ_eq_empty_iff]
          exact hk₀ ▸ inferInstanceAs (IsEmpty (Fin 0))
        rw [hempty, Finset.sum_empty]
      rw [hprod0, ENNReal.zero_rpow_of_pos (by positivity)]
    simp_rw [hpt0]
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  · push Not at hgt
    have hk_norm : ∀ k i, ‖v k i‖ = 1 := fun k i ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using hΩ.1 k (hv_mem k i)
    have hN_le : ∀ k, (N k : ℝ) ≤ C₀ := fun k ↦ by
      have hsep1 : Pairwise (fun i j ↦ (1 : ℝ) ≤ Metric.projDist (v k i) (v k j)) :=
        fun i j hij ↦ hδ1.trans (hv_sep k hij)
      obtain ⟨_, _, _, hbd⟩ := card_le_packing_of_sep zero_lt_one le_rfl (v k) (hk_norm k) hsep1
      simpa using hbd C₀ hpack
    have hk_int : ∀ k, (∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^
        (2 / 3 : ℝ) ≤ ENNReal.ofReal (C₀ * 2 ^ (2 / 3 : ℝ)) := by
      intro k
      have hL1 : ∫⁻ x, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x ≤ ENNReal.ofReal (C₀ * 2) := by
        have hvol_i : ∀ i : Fin (N k),
            volume (Metric.finiteTube (a k i) (v k i) (δ / 2) (1 / 2)) ≤ ENNReal.ofReal 2 := by
          intro i
          have hle := volume_finiteTube_le (c := a k i) (hk_norm k i) (by linarith : 0 ≤ δ / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
          have hδ2 : δ ^ 2 ≤ 2 := by
            have hsq := pow_le_pow_left₀ hδ0.le hgt 2
            rwa [Real.sq_sqrt zero_le_two] at hsq
          nlinarith
        calc ∫⁻ x, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x
            = ∑ i : Fin (N k), volume (Metric.finiteTube (a k i) (v k i) (δ / 2) (1 / 2)) := by
              simp_rw [tubeSumFinite_apply]
              exact (lintegral_finsetSum Finset.univ fun i _ ↦
                measurable_const.indicator
                  (Metric.measurableSet_finiteTube (a k i) (v k i) (δ / 2) (1 / 2))).trans
                (Finset.sum_congr rfl fun i _ ↦
                  lintegral_indicator_one (Metric.measurableSet_finiteTube _ _ _ _))
          _ ≤ ∑ _i : Fin (N k), ENNReal.ofReal 2 := Finset.sum_le_sum fun i _ ↦ hvol_i i
          _ = ENNReal.ofReal ((N k : ℝ) * 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (C₀ * 2) := ENNReal.ofReal_le_ofReal (by linarith [hN_le k])
      have hpt_le : ∀ x, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x ≤ ENNReal.ofReal C₀ := by
        intro x
        calc tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x
            ≤ ∑ _i : Fin (N k), (1 : ℝ≥0∞) := by
              rw [tubeSumFinite_apply]
              exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self _ _ _
          _ = ENNReal.ofReal (N k : ℝ) := by simp [ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal (hN_le k)
      have h32 : ∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) ≤
          ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) * ENNReal.ofReal (C₀ * 2) := by
        calc ∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
            = ∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) *
                tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x :=
              lintegral_congr fun x ↦ by
                calc (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
                    = (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ ((1 / 2 : ℝ) + 1) := by
                      norm_num
                  _ = (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) *
                        (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 : ℝ) :=
                      ENNReal.rpow_add_of_nonneg (1 / 2) 1 (by norm_num) (by norm_num)
                  _ = _ := by rw [ENNReal.rpow_one]
          _ ≤ ∫⁻ x, ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) *
                tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x :=
              lintegral_mono fun x ↦ by
                gcongr; exact hpt_le x
          _ = ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) *
                ∫⁻ x, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x :=
              lintegral_const_mul _ (measurable_tubeSumFinite _ _ _ _)
          _ ≤ ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) * ENNReal.ofReal (C₀ * 2) := by gcongr
      calc (∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
          ≤ (ENNReal.ofReal C₀ ^ (1 / 2 : ℝ) * ENNReal.ofReal (C₀ * 2)) ^ (2 / 3 : ℝ) :=
            ENNReal.rpow_le_rpow h32 (by positivity)
        _ = ENNReal.ofReal (C₀ * 2 ^ (2 / 3 : ℝ)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC₀_pos.le,
              ← mul_assoc, ← Real.rpow_add hC₀_pos]
            norm_num
    have hprod_le :
        (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
            (2 : ℝ) ≤
          ENNReal.ofReal (C₀ ^ 3 * 4) := by
      refine (prod_tubeSum_rpow_half_le a v (δ / 2) (1 / 2)).trans ?_
      calc ∏ k : Fin 3,
              (∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
          ≤ ∏ _k : Fin 3, ENNReal.ofReal (C₀ * 2 ^ (2 / 3 : ℝ)) := by
            rw [Fin.prod_univ_three, Fin.prod_univ_three]
            gcongr <;> exact hk_int _
        _ = ENNReal.ofReal ((C₀ * 2 ^ (2 / 3 : ℝ)) ^ 3) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal (C₀ ^ 3 * 4) := by
            congr 1
            rw [mul_pow, ← Real.rpow_natCast (2 ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
            norm_num
    refine hprod_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow_ge : 1 ≤ max 1 (2 ^ (ε / 2)) * δ ^ (-ε) := by
      by_cases hε : 0 ≤ ε
      · have hδ_pow : δ ^ ε ≤ 2 ^ (ε / 2) := by
          have h1 : δ ^ ε ≤ (√2) ^ ε := Real.rpow_le_rpow hδ0.le hgt hε
          have h2 : (√2 : ℝ) ^ ε = 2 ^ (ε / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; ring_nf
          exact h1.trans_eq h2
        calc (1 : ℝ) = (2 ^ (ε / 2)) * (2 ^ (ε / 2))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ (2 ^ (ε / 2)) * δ ^ (-ε) := by
              rw [Real.rpow_neg hδ0.le]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hδ_pow) (by positivity)
          _ ≤ max 1 (2 ^ (ε / 2)) * δ ^ (-ε) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · push Not at hε
        have hδ_ge1 : 1 ≤ δ ^ (-ε) := Real.one_le_rpow hδ1 (by linarith)
        calc (1 : ℝ) ≤ 1 * δ ^ (-ε) := by linarith
          _ ≤ max 1 (2 ^ (ε / 2)) * δ ^ (-ε) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith [pow_pos hC₀_pos 3]

/-- **Linear-to-trilinear Kakeya implication:** `HasDualKakeyaMaximal3D (ε / 3)` implies
`HasDisjointTrilinearKakeya3D ν ε` via the threefold Hölder inequality with exponents
`(3, 3, 3)`. -/
theorem hasDisjointTrilinearKakeya3D_of_hasDualKakeyaMaximal3D {ν ε : ℝ}
    (h : HasDualKakeyaMaximal3D (ε / 3)) :
    HasDisjointTrilinearKakeya3D ν ε := by
  obtain ⟨C, hC_pos, hC⟩ := h
  obtain ⟨C_lg, hC_lg_pos, hlg⟩ := trilinear_large_delta_bound ν ε
  let C' : ℝ := max (C ^ 3) C_lg
  refine ⟨C', by positivity, fun δ hδ0 hδν Ω hΩ N a v hv_mem hv_sep ↦ ?_⟩
  by_cases hδ1 : δ < 1
  · refine (prod_tubeSum_rpow_half_le a v (δ / 2) (1 / 2)).trans ?_
    have hk_norm : ∀ k i, ‖v k i‖ = 1 := fun k i ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using hΩ.1 k (hv_mem k i)
    have hfac : ∀ k : Fin 3,
        (∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
          ENNReal.ofReal (C * δ ^ (-(ε / 3))) := fun k ↦
      hC δ hδ0 hδ1 (N k) (a k) (v k) (hk_norm k) (hv_sep k)
    calc ∏ k : Fin 3,
            (∫⁻ x, (tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
        ≤ ∏ _k : Fin 3, ENNReal.ofReal (C * δ ^ (-(ε / 3))) := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          gcongr <;> exact hfac _
      _ = ENNReal.ofReal ((C * δ ^ (-(ε / 3))) ^ 3) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (C ^ 3 * δ ^ (-ε)) := by
          congr 1; rw [mul_pow, ← Real.rpow_natCast (δ ^ (-(ε / 3))) 3, ← Real.rpow_mul hδ0.le]
          ring_nf
      _ ≤ ENNReal.ofReal (C' * δ ^ (-ε)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hδ1
    exact (hlg δ hδ0 hδ1 hδν Ω hΩ N a v hv_mem hv_sep).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Conjecture implication:** `DualKakeyaMaximalConjecture3D` implies
`DisjointTrilinearKakeyaConjecture3D`. -/
theorem disjointTrilinearKakeyaConjecture3D_of_dualKakeyaMaximalConjecture3D
    (h : DualKakeyaMaximalConjecture3D) : DisjointTrilinearKakeyaConjecture3D :=
  fun _ν ε _hν0 _hν1 hε0 hε1 ↦
    hasDisjointTrilinearKakeya3D_of_hasDualKakeyaMaximal3D
      (h (ε / 3) (by linarith) (by linarith))

end LinearToTrilinear

/-! ### Cube-tiling localization equivalences -/

section CubeLocalization

private noncomputable def intVec (α : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦ (α j : ℝ)

private lemma intVec_apply (α : Fin 3 → ℤ) (j : Fin 3) : intVec α j = (α j : ℝ) := rfl

private def unitTile (α : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 3, x j ∈ Set.Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)}

private lemma measurableSet_unitTile (α : Fin 3 → ℤ) : MeasurableSet (unitTile α) := by
  have heq : unitTile α = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ fun j : Fin 3 ↦ Set.Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)) := by
    ext x; simp [unitTile]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable

private lemma pairwiseDisjoint_unitTile :
    Pairwise (fun α β ↦ Disjoint (unitTile α) (unitTile β)) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro x hxα hxβ
  apply hne; ext j
  have h1 : (α j : ℝ) - 1 / 2 ≤ x j ∧ x j < (α j : ℝ) + 1 / 2 := hxα j
  have h2 : (β j : ℝ) - 1 / 2 ≤ x j ∧ x j < (β j : ℝ) + 1 / 2 := hxβ j
  have hf1 : ⌊x j + 1 / 2⌋ = α j := Int.floor_eq_iff.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hf2 : ⌊x j + 1 / 2⌋ = β j := Int.floor_eq_iff.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  exact hf1.symm.trans hf2

private lemma iUnion_unitTile : (⋃ α : Fin 3 → ℤ, unitTile α) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun j ↦ ⌊x j + 1 / 2⌋, fun j ↦ Set.mem_Ico.mpr
    ⟨by linarith [Int.floor_le (x j + 1 / 2)], by linarith [Int.lt_floor_add_one (x j + 1 / 2)]⟩⟩

private lemma finiteTube_dist_le_sqrt_two {a v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.finiteTube a v (δ / 2) (1 / 2))
    (hy : y ∈ Metric.finiteTube a v (δ / 2) (1 / 2)) :
    ‖x - y‖ ≤ √2 := by
  have hball := Metric.finiteTube_subset_closedBall (c := a) hv (δ / 2) (1 / 2)
  have hx_ball := hball hx; have hy_ball := hball hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball hy_ball
  have hr_le : √((δ / 2) ^ 2 + (1 / 2) ^ 2) ≤ √(1 / 2 : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have hδsq : (δ / 2) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hmul : 2 * √(1 / 2 : ℝ) = √2 := by
    have hsq : (2 * √(1 / 2 : ℝ)) ^ 2 = (√2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg 2]
  calc ‖x - y‖ = ‖(x - a) - (y - a)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖x - a‖ + ‖y - a‖ := norm_sub_le _ _
    _ ≤ √(1 / 2 : ℝ) + √(1 / 2 : ℝ) := add_le_add (hx_ball.trans hr_le) (hy_ball.trans hr_le)
    _ = √2 := by linarith

private lemma finiteTube_sub_intVec_subset_cube {a v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {α : Fin 3 → ℤ}
    (hne : (Metric.finiteTube a v (δ / 2) (1 / 2) ∩ unitTile α).Nonempty) :
    Metric.finiteTube (a - intVec α) v (δ / 2) (1 / 2) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-2 : ℝ) 2} := by
  obtain ⟨x₀, hx₀_tube, hx₀_tile⟩ := hne
  intro y hy_tube j
  have hxy : y + intVec α ∈ Metric.finiteTube a v (δ / 2) (1 / 2) := by
    rw [← Metric.image_sub_finiteTube a v (intVec α) (δ / 2) (1 / 2)] at hy_tube
    rcases hy_tube with ⟨z, hz, rfl⟩
    simpa [sub_add_cancel] using hz
  have hj_dist : |(y + intVec α) j - x₀ j| ≤ √2 := by
    calc |(y + intVec α) j - x₀ j|
        = ‖((y + intVec α) - x₀) j‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖(y + intVec α) - x₀‖ := PiLp.norm_apply_le _ j
      _ ≤ √2 := finiteTube_dist_le_sqrt_two hv hδ0 hδ1 hxy hx₀_tube
  have hx₀j : |x₀ j - (α j : ℝ)| ≤ 1 / 2 := by
    have hmem := hx₀_tile j; rw [Set.mem_Ico] at hmem; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt2 : √2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hy_abs : |y j| ≤ 2 := by
    rw [show y j = ((y + intVec α) j - x₀ j) + (x₀ j - (α j : ℝ)) by
      rw [PiLp.add_apply, intVec_apply]; ring]
    linarith [abs_add_le ((y + intVec α) j - x₀ j) (x₀ j - (α j : ℝ))]
  exact Set.mem_Icc.mpr (abs_le.mp hy_abs)

private def mod3Color (α : Fin 3 → ℤ) : Fin 3 → Fin 3 := fun j ↦
  ⟨(α j % 3).toNat, by
    have h0 := Int.emod_nonneg (α j) (by norm_num : (3 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (α j) (by norm_num : (0 : ℤ) < 3)
    omega⟩

private lemma finiteTube_inter_unitTile_unique_of_mod3 {a v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {α β : Fin 3 → ℤ}
    (hcol : mod3Color α = mod3Color β)
    (hα : (Metric.finiteTube a v (δ / 2) (1 / 2) ∩ unitTile α).Nonempty)
    (hβ : (Metric.finiteTube a v (δ / 2) (1 / 2) ∩ unitTile β).Nonempty) :
    α = β := by
  obtain ⟨x, hx_t, hx_q⟩ := hα
  obtain ⟨y, hy_t, hy_q⟩ := hβ
  have hxy : ‖x - y‖ ≤ √2 := finiteTube_dist_le_sqrt_two hv hδ0 hδ1 hx_t hy_t
  ext j
  have hxj : |x j - (α j : ℝ)| ≤ 1 / 2 := by
    have h := hx_q j; rw [Set.mem_Ico] at h; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyj : |y j - (β j : ℝ)| ≤ 1 / 2 := by
    have h := hy_q j; rw [Set.mem_Ico] at h; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxyj : |x j - y j| ≤ √2 := by
    calc |x j - y j| = ‖(x - y) j‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ j
      _ ≤ √2 := hxy
  have hsqrt2 : √2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hdiff_real : |(α j : ℝ) - (β j : ℝ)| < 3 := by
    rw [show (α j : ℝ) - (β j : ℝ) = ((α j : ℝ) - x j) + (x j - y j) + (y j - (β j : ℝ)) by ring]
    have h1 := abs_add_le (((α j : ℝ) - x j) + (x j - y j)) (y j - (β j : ℝ))
    have h2 := abs_add_le ((α j : ℝ) - x j) (x j - y j)
    rw [abs_sub_comm (α j : ℝ) (x j)] at h2
    linarith
  have hdiff_int : |α j - β j| < 3 := by
    exact_mod_cast (by push_cast; exact hdiff_real : ((|α j - β j| : ℤ) : ℝ) < (3 : ℤ))
  have hmod : α j % 3 = β j % 3 := by
    have hfc := congr_arg Fin.val (congr_fun hcol j)
    simp only [mod3Color] at hfc
    have ha0 := Int.emod_nonneg (α j) (by norm_num : (3 : ℤ) ≠ 0)
    have hb0 := Int.emod_nonneg (β j) (by norm_num : (3 : ℤ) ≠ 0)
    omega
  have hdvd : (3 : ℤ) ∣ α j - β j := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  rcases hdvd with ⟨k, hk⟩
  have hk_abs : |k| < 1 := by
    rw [hk, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hdiff_int; omega
  rw [abs_lt] at hk_abs
  omega

private noncomputable def tileBounds (c : EuclideanSpace ℝ (Fin 3)) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (⌊c j⌋ - 2) (⌈c j⌉ + 2)

private lemma mem_tileBounds_of_inter_unitTile {a v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {α : Fin 3 → ℤ}
    (hne : (Metric.finiteTube a v (δ / 2) (1 / 2) ∩ unitTile α).Nonempty) :
    α ∈ tileBounds a := by
  obtain ⟨x, hx_t, hx_q⟩ := hne
  rw [tileBounds, Fintype.mem_piFinset]
  intro j; rw [Finset.mem_Icc]
  have hball := Metric.finiteTube_subset_closedBall (c := a) hv (δ / 2) (1 / 2) hx_t
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hr_le : √((δ / 2) ^ 2 + (1 / 2) ^ 2) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    have hδsq : (δ / 2) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hxj : |x j - a j| ≤ 1 := by
    calc |x j - a j| = ‖(x - a) j‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - a‖ := PiLp.norm_apply_le _ j
      _ ≤ 1 := hball.trans hr_le
  have hqxj : |x j - (α j : ℝ)| ≤ 1 / 2 := by
    have h := hx_q j; rw [Set.mem_Ico] at h; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |(α j : ℝ) - a j| ≤ 3 / 2 := by
    rw [show (α j : ℝ) - a j = ((α j : ℝ) - x j) + (x j - a j) by ring]
    have h1 := abs_add_le ((α j : ℝ) - x j) (x j - a j)
    rw [abs_sub_comm (α j : ℝ) (x j)] at h1; linarith
  have hfl := Int.floor_le (a j); have hcl := Int.le_ceil (a j)
  have hlo : ((⌊a j⌋ - 2 : ℤ) : ℝ) < (α j : ℝ) + 1 := by
    push_cast; linarith [(abs_le.mp hdiff).1]
  have hhi : (α j : ℝ) - 1 < ((⌈a j⌉ + 2 : ℤ) : ℝ) := by
    push_cast; linarith [(abs_le.mp hdiff).2]
  have hlo_z : ⌊a j⌋ - 2 < α j + 1 := by exact_mod_cast hlo
  have hhi_z : α j - 1 < ⌈a j⌉ + 2 := by exact_mod_cast hhi
  exact ⟨by omega, by omega⟩

private lemma finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbin : ∀ a b : ℝ≥0∞, a ^ p + b ^ p ≤ (a + b) ^ p := fun a b ↦ by
    rcases eq_or_ne a ⊤ with rfl | ha; · simp [ENNReal.top_rpow_of_pos hp0]
    rcases eq_or_ne b ⊤ with rfl | hb; · simp [ENNReal.top_rpow_of_pos hp0]
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        hp0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := a.toReal; set y := b.toReal
    have hx := ENNReal.toReal_nonneg (a := a); have hy := ENNReal.toReal_nonneg (a := b)
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0, Real.zero_rpow hp0.ne']
    · have hrx := Real.rpow_le_self_of_le_one (div_nonneg hx hpos.le)
        ((div_le_one hpos).mpr (by linarith)) hp
      have hry := Real.rpow_le_self_of_le_one (div_nonneg hy hpos.le)
        ((div_le_one hpos).mpr (by linarith)) hp
      have hsum : (x / (x + y)) ^ p + (y / (x + y)) ^ p ≤ 1 := by
        have h1 : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hpos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le p)
      rw [one_mul, add_mul, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos p).ne',
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos p).ne'] at hmul
      exact hmul
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (hbin _ _)

private lemma finset_sum_prod3_rpow_half_le {ι : Type*} (s : Finset ι) (f₀ f₁ f₂ : ι → ℝ≥0∞)
    (hf₀ : ∀ i ∈ s, f₀ i ≠ ⊤) (hf₁ : ∀ i ∈ s, f₁ i ≠ ⊤) (hf₂ : ∀ i ∈ s, f₂ i ≠ ⊤) :
    ∑ i ∈ s, (f₀ i * f₁ i * f₂ i) ^ (1 / 2 : ℝ) ≤
      ((∑ i ∈ s, f₀ i) * (∑ i ∈ s, f₁ i) * (∑ i ∈ s, f₂ i)) ^ (1 / 2 : ℝ) := by
  have hsum_r : (∑ i ∈ s, √((f₀ i).toReal * (f₁ i).toReal * (f₂ i).toReal)) ^ 2 ≤
      (∑ i ∈ s, (f₀ i).toReal) * (∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ √((f₀ i).toReal)) (fun i ↦ √((f₁ i).toReal * (f₂ i).toReal))
    have hrew_l : ∑ i ∈ s, √((f₀ i).toReal) * √((f₁ i).toReal * (f₂ i).toReal) =
        ∑ i ∈ s, √((f₀ i).toReal * (f₁ i).toReal * (f₂ i).toReal) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Real.sqrt_mul ENNReal.toReal_nonneg, mul_assoc]
    have hrew_r0 : ∑ i ∈ s, (√((f₀ i).toReal)) ^ 2 = ∑ i ∈ s, (f₀ i).toReal :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
    have hrew_r1 : ∑ i ∈ s, (√((f₁ i).toReal * (f₂ i).toReal)) ^ 2 =
        ∑ i ∈ s, (f₁ i).toReal * (f₂ i).toReal :=
      Finset.sum_congr rfl fun i _ ↦
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [hrew_l, hrew_r0, hrew_r1] at hcs
    have hprod12 : ∑ i ∈ s, (f₁ i).toReal * (f₂ i).toReal ≤
        (∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        Finset.single_le_sum (f := fun j ↦ (f₁ i).toReal * (f₂ j).toReal)
          (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hi
    calc (∑ i ∈ s, √((f₀ i).toReal * (f₁ i).toReal * (f₂ i).toReal)) ^ 2
        ≤ (∑ i ∈ s, (f₀ i).toReal) * ∑ i ∈ s, (f₁ i).toReal * (f₂ i).toReal := hcs
      _ ≤ (∑ i ∈ s, (f₀ i).toReal) * ((∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal)) :=
          mul_le_mul_of_nonneg_left hprod12 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      _ = (∑ i ∈ s, (f₀ i).toReal) * (∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal) := by
          ring
  have hsqrt_le : ∑ i ∈ s, √((f₀ i).toReal * (f₁ i).toReal * (f₂ i).toReal) ≤
      √((∑ i ∈ s, (f₀ i).toReal) * (∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal)) := by
    have hsq := Real.sqrt_le_sqrt hsum_r
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)] at hsq
  have h_enn := ENNReal.ofReal_le_ofReal hsqrt_le
  have hlhs : ENNReal.ofReal (∑ i ∈ s, √((f₀ i).toReal * (f₁ i).toReal * (f₂ i).toReal)) =
      ∑ i ∈ s, (f₀ i * f₁ i * f₂ i) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf₀ i hi),
      ENNReal.ofReal_toReal (hf₁ i hi), ENNReal.ofReal_toReal (hf₂ i hi)]
  have hrhs : ENNReal.ofReal
        (√((∑ i ∈ s, (f₀ i).toReal) * (∑ i ∈ s, (f₁ i).toReal) * (∑ i ∈ s, (f₂ i).toReal))) =
      ((∑ i ∈ s, f₀ i) * (∑ i ∈ s, f₁ i) * (∑ i ∈ s, f₂ i)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_mul (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    congr 1; congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_toReal (hf₀ i hi)
      · exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_toReal (hf₁ i hi)
    · exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_toReal (hf₂ i hi)
  rwa [hlhs, hrhs] at h_enn

private lemma lintegral_unitTile_add_eq {α : Fin 3 → ℤ}
    (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ x in unitTile α, f x = ∫⁻ y in unitTile 0, f (y + intVec α) := by
  have heq_set : (fun y ↦ y + intVec α) ⁻¹' unitTile α = unitTile 0 := by
    ext y
    simp only [Set.mem_preimage, unitTile, Set.mem_ofPred_eq, PiLp.add_apply, intVec_apply,
      Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
    refine forall_congr' fun j ↦ ?_
    simp only [Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 3) ↦ y + intVec α) volume volume :=
    measurePreserving_add_right volume (intVec α)
  rw [← lintegral_indicator (measurableSet_unitTile α),
    ← lintegral_indicator (measurableSet_unitTile 0),
    ← hmp.lintegral_comp_emb (MeasurableEquiv.addRight (intVec α)).measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  change (unitTile α).indicator f (y + intVec α) =
    (unitTile 0).indicator (fun z ↦ f (z + intVec α)) y
  by_cases hy : y ∈ unitTile 0
  · have hy' : y + intVec α ∈ unitTile α := by rwa [← heq_set] at hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
  · have hy' : y + intVec α ∉ unitTile α := by rwa [← heq_set] at hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]

private lemma extract_mod3_cube_subfamily {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (hv : ∀ i, ‖v i‖ = 1)
    (A : Finset (Fin 3 → ℤ)) (r : Fin 3 → Fin 3) :
    ∃ (M : ℕ) (f : Fin M ↪ Fin N) (a' : Fin M → EuclideanSpace ℝ (Fin 3))
      (g : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞),
      (∀ m, Metric.finiteTube (a' m) (v (f m)) (δ / 2) (1 / 2) ⊆
        {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-2 : ℝ) 2}) ∧
      (∀ α ∈ A.filter (fun α ↦ mod3Color α = r), ∀ x ∈ unitTile α,
        tubeSumFinite a v (δ / 2) (1 / 2) x = g α (x - intVec α)) ∧
      (∀ α, Measurable (g α)) ∧ (∀ α y, g α y ≠ ⊤) ∧
      (∀ y, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g α y =
        tubeSumFinite a' (fun m ↦ v (f m)) (δ / 2) (1 / 2) y) := by
  classical
  let A_r : Finset (Fin 3 → ℤ) := A.filter (fun α ↦ mod3Color α = r)
  let I_α : (Fin 3 → ℤ) → Finset (Fin N) := fun α ↦
    Finset.univ.filter fun i ↦
      (Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2) ∩ unitTile α).Nonempty
  let S_r : Finset (Fin N) := A_r.biUnion I_α
  have huniq : ∀ i ∈ S_r, ∃! α ∈ A_r, i ∈ I_α α := by
    intro i hi
    obtain ⟨α, hα_mem, hi_mem⟩ := Finset.mem_biUnion.mp hi
    refine ⟨α, ⟨hα_mem, hi_mem⟩, fun β ⟨hβ_mem, hi_β⟩ ↦ ?_⟩
    have hcol : mod3Color β = mod3Color α :=
      (Finset.mem_filter.mp hβ_mem).2.trans (Finset.mem_filter.mp hα_mem).2.symm
    exact finiteTube_inter_unitTile_unique_of_mod3 (hv i) hδ0 hδ1 hcol
      (Finset.mem_filter.mp hi_β).2 (Finset.mem_filter.mp hi_mem).2
  let α_of : S_r → (Fin 3 → ℤ) := fun i ↦ (huniq i.1 i.2).choose
  have hα_of_spec : ∀ i : S_r, α_of i ∈ A_r ∧ i.1 ∈ I_α (α_of i) :=
    fun i ↦ (huniq i.1 i.2).choose_spec.1
  let α_ext : Fin N → (Fin 3 → ℤ) := fun i ↦ if hi : i ∈ S_r then α_of ⟨i, hi⟩ else 0
  have hα_ext_eq : ∀ {α : Fin 3 → ℤ} {i : Fin N}, α ∈ A_r → i ∈ I_α α → α_ext i = α := by
    intro α i hα hi
    have hiS : i ∈ S_r := Finset.mem_biUnion.mpr ⟨α, hα, hi⟩
    dsimp only [α_ext]; rw [dite_eq_left_of_eq_true (eq_true hiS)]
    exact ((huniq i hiS).choose_spec.2 α ⟨hα, hi⟩).symm
  let e := Fintype.equivFin S_r
  let M : ℕ := Fintype.card S_r
  let f : Fin M ↪ Fin N :=
    { toFun := fun m ↦ (e.symm m).1
      inj' := fun _ _ h ↦ e.symm.injective (Subtype.ext h) }
  let a' : Fin M → EuclideanSpace ℝ (Fin 3) := fun m ↦ a (f m) - intVec (α_of (e.symm m))
  let g : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun α y ↦
    ∑ i ∈ I_α α, (Metric.finiteTube (a i - intVec α) (v i) (δ / 2) (1 / 2)).indicator 1 y
  refine ⟨M, f, a', g, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m ↦ finiteTube_sub_intVec_subset_cube (hv (f m)) hδ0 hδ1
      (Finset.mem_filter.mp (hα_of_spec (e.symm m)).2).2
  · intro α _ x hx
    have hrestrict : tubeSumFinite a v (δ / 2) (1 / 2) x =
        ∑ i ∈ I_α α, (Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2)).indicator 1 x := by
      rw [tubeSumFinite_apply]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hnot : x ∉ Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2) := fun hxt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxt, hx⟩⟩)
      rw [Set.indicator_of_notMem hnot]
    rw [hrestrict]; dsimp only [g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : x ∈ Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2) ↔
        x - intVec α ∈ Metric.finiteTube (a i - intVec α) (v i) (δ / 2) (1 / 2) := by
      rw [Metric.mem_finiteTube_iff, Metric.mem_finiteTube_iff,
        show (x - intVec α) - (a i - intVec α) = x - a i by abel]
    by_cases hxt : x ∈ Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2)
    · rw [Set.indicator_of_mem hxt, Set.indicator_of_mem (hmem.mp hxt)]; rfl
    · rw [Set.indicator_of_notMem hxt, Set.indicator_of_notMem (mt hmem.mpr hxt)]
  · exact fun α ↦ Finset.measurable_sum _ fun i _ ↦
      measurable_const.indicator (Metric.measurableSet_finiteTube _ _ _ _)
  · intro α y
    have hle : g α y ≤ (N : ℝ≥0∞) := by
      calc g α y ≤ ∑ _i ∈ I_α α, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self _ _ _
        _ = ((I_α α).card : ℝ≥0∞) := by simp
        _ ≤ (N : ℝ≥0∞) := by
            exact_mod_cast (Finset.card_le_univ (I_α α)).trans_eq (Fintype.card_fin N)
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hle
  · intro y
    have hdisj : (A_r : Set (Fin 3 → ℤ)).PairwiseDisjoint I_α := by
      intro α hα β hβ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro i hiα hiβ
      exact hne (finiteTube_inter_unitTile_unique_of_mod3 (hv i) hδ0 hδ1
        ((Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm)
        (Finset.mem_filter.mp hiα).2 (Finset.mem_filter.mp hiβ).2)
    have hrew1 : ∑ α ∈ A_r, g α y = ∑ α ∈ A_r, ∑ i ∈ I_α α,
        (Metric.finiteTube (a i - intVec (α_ext i)) (v i) (δ / 2) (1 / 2)).indicator 1 y :=
      Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun i hi ↦ by rw [hα_ext_eq hα hi]
    rw [hrew1, ← Finset.sum_biUnion hdisj]
    change ∑ i ∈ S_r,
        (Metric.finiteTube (a i - intVec (α_ext i)) (v i) (δ / 2) (1 / 2)).indicator
          (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) y = _
    rw [← Finset.sum_attach (s := S_r) (f := fun i ↦
      (Metric.finiteTube (a i - intVec (α_ext i)) (v i) (δ / 2) (1 / 2)).indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) y)]
    have hrew2 : ∑ i ∈ S_r.attach,
        (Metric.finiteTube (a i.1 - intVec (α_ext i.1)) (v i.1) (δ / 2) (1 / 2)).indicator
          (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) y =
        ∑ i : S_r,
          (Metric.finiteTube (a i.1 - intVec (α_of i)) (v i.1) (δ / 2) (1 / 2)).indicator 1 y := by
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_eq : α_ext i.1 = α_of i := by
        dsimp only [α_ext]; rw [dite_eq_left_of_eq_true (eq_true i.2)]
      rw [hi_eq]
    rw [hrew2, tubeSumFinite_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun m ↦ rfl).symm

private lemma lintegral_split_tiles_mod3 (A : Finset (Fin 3 → ℤ))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞)
    (hzero : ∀ α ∉ A, ∀ x ∈ unitTile α, f x = 0) :
    ∫⁻ x, f x = ∑ r : Fin 3 → Fin 3, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
      ∫⁻ x in unitTile α, f x := by
  have htsum : ∫⁻ x, f x = ∑' α : Fin 3 → ℤ, ∫⁻ x in unitTile α, f x := by
    rw [← setLIntegral_univ, ← iUnion_unitTile,
      lintegral_iUnion (fun α ↦ measurableSet_unitTile α) pairwiseDisjoint_unitTile]
  rw [htsum, tsum_eq_sum (fun α hα ↦
    setLIntegral_eq_zero (measurableSet_unitTile α) (hzero α hα))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := mod3Color) (fun _ _ ↦ Finset.mem_univ _)]

/-- **Cube-tiling localization for `MeasureTheory.HasDualKakeyaMaximal3D`:**
`HasDualKakeyaMaximal3D ε` is equivalent to its restriction to families of tubes contained in
`[-2, 2]^3` (cube-tiling localization, cf. Rios and Sawyer (2025)). -/
theorem hasDualKakeyaMaximal3D_iff_cubeLocalized (ε : ℝ) :
    HasDualKakeyaMaximal3D ε ↔
      ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
          (∀ i, ‖v i‖ = 1) →
          Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
          (∀ i, Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2) ⊆
            {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-2 : ℝ) 2}) →
          (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
            ENNReal.ofReal (C * δ ^ (-ε)) := by
  classical
  constructor
  · rintro ⟨C, hC_pos, hC⟩
    exact ⟨C, hC_pos, fun δ hδ0 hδ1 N a v hv hsep _ ↦ hC δ hδ0 hδ1 N a v hv hsep⟩
  · rintro ⟨C, hC_pos, hC⟩
    refine ⟨(27 : ℝ) ^ (2 / 3 : ℝ) * C, by positivity, fun δ hδ0 hδ1 N a v hv hsep ↦ ?_⟩
    let A : Finset (Fin 3 → ℤ) := Finset.univ.biUnion fun i ↦ tileBounds (a i)
    have hsplit : ∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) =
        ∑ r : Fin 3 → Fin 3, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
          ∫⁻ x in unitTile α, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) := by
      refine lintegral_split_tiles_mod3 A _ fun α hα x hx ↦ ?_
      have hsum0 : tubeSumFinite a v (δ / 2) (1 / 2) x = 0 := by
        rw [tubeSumFinite_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : x ∉ Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2) := fun hxt ↦
          hα (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            mem_tileBounds_of_inter_unitTile (hv i) hδ0.le hδ1.le ⟨x, hxt, hx⟩⟩)
        rw [Set.indicator_of_notMem hnot]
      rw [hsum0, ENNReal.zero_rpow_of_pos (by positivity)]
    have hcolor_bd : ∀ r : Fin 3 → Fin 3,
        ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
            ∫⁻ x in unitTile α, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) ≤
          ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) := by
      intro r
      obtain ⟨M, f, a', g, hcube', hpt_eq, hg_meas, _, hg_sum⟩ :=
        extract_mod3_cube_subfamily hδ0.le hδ1.le a v hv A r
      have hC_32 : ∫⁻ y, (tubeSumFinite a' (fun m ↦ v (f m)) (δ / 2) (1 / 2) y) ^ (3 / 2 : ℝ) ≤
          ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) := by
        have hp := ENNReal.rpow_le_rpow
          (hC δ hδ0 hδ1 M a' (fun m ↦ v (f m)) (fun m ↦ hv (f m))
            (fun _ _ hm ↦ hsep (f.injective.ne hm)) hcube')
          (by positivity : (0 : ℝ) ≤ 3 / 2)
        rwa [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
          ENNReal.rpow_one] at hp
      have htile_le : ∀ α ∈ A.filter (fun α ↦ mod3Color α = r),
          ∫⁻ x in unitTile α, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) ≤
            ∫⁻ y, (g α y) ^ (3 / 2 : ℝ) := fun α hα ↦ by
        rw [setLIntegral_congr_fun (measurableSet_unitTile α)
          (fun x hx ↦ congrArg (fun t : ℝ≥0∞ ↦ t ^ (3 / 2 : ℝ)) (hpt_eq α hα x hx)),
          lintegral_unitTile_add_eq]
        simp_rw [add_sub_cancel_right]
        exact setLIntegral_le_lintegral _ _
      calc ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
              ∫⁻ x in unitTile α, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
          ≤ ∑ α ∈ A.filter (fun α ↦ mod3Color α = r), ∫⁻ y, (g α y) ^ (3 / 2 : ℝ) :=
            Finset.sum_le_sum htile_le
        _ = ∫⁻ y, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r), (g α y) ^ (3 / 2 : ℝ) :=
            (lintegral_finsetSum _ fun α _ ↦ (hg_meas α).pow_const _).symm
        _ ≤ ∫⁻ y, (∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g α y) ^ (3 / 2 : ℝ) :=
            lintegral_mono fun y ↦
              finset_sum_rpow_le_rpow_sum _ (fun α ↦ g α y) (by norm_num : (1 : ℝ) ≤ 3 / 2)
        _ = ∫⁻ y, (tubeSumFinite a' (fun m ↦ v (f m)) (δ / 2) (1 / 2) y) ^ (3 / 2 : ℝ) := by
            simp_rw [hg_sum]
        _ ≤ ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) := hC_32
    have hsum_r : ∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) ≤
        27 * ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) := by
      rw [hsplit]
      calc ∑ r : Fin 3 → Fin 3, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
              ∫⁻ x in unitTile α, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
          ≤ ∑ _r : Fin 3 → Fin 3, ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hcolor_bd r
        _ = 27 * ENNReal.ofReal (C * δ ^ (-ε)) ^ (3 / 2 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Fintype.card_fin]
            norm_num
    refine (ENNReal.rpow_le_rpow hsum_r (by positivity : (0 : ℝ) ≤ 2 / 3)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      show (27 : ℝ≥0∞) = ENNReal.ofReal 27 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- **Cube-tiling localization for `MeasureTheory.HasDisjointTrilinearKakeya3D`:**
`HasDisjointTrilinearKakeya3D ν ε` is equivalent to its restriction to families of tubes
contained in `[-2, 2]^3` (cube-tiling localization, cf. Rios and Sawyer (2025)). -/
theorem hasDisjointTrilinearKakeya3D_iff_cubeLocalized (ν ε : ℝ) :
    HasDisjointTrilinearKakeya3D ν ε ↔
      ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ ν →
        ∀ (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))), IsNuDisjointPatches ν Ω →
          ∀ (N : Fin 3 → ℕ) (a v : ∀ k : Fin 3, Fin (N k) → EuclideanSpace ℝ (Fin 3)),
            (∀ k i, v k i ∈ Ω k) →
            (∀ k, Pairwise (fun i j ↦ δ ≤ Metric.projDist (v k i) (v k j))) →
            (∀ k i, Metric.finiteTube (a k i) (v k i) (δ / 2) (1 / 2) ⊆
              {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-2 : ℝ) 2}) →
            (∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)) ^
                (2 : ℝ) ≤
              ENNReal.ofReal (C * δ ^ (-ε)) := by
  classical
  constructor
  · rintro ⟨C, hC_pos, hC⟩
    exact ⟨C, hC_pos, fun δ hδ0 hδν Ω hΩ N a v hv_mem hv_sep _ ↦
      hC δ hδ0 hδν Ω hΩ N a v hv_mem hv_sep⟩
  · rintro ⟨C, hC_pos, hC⟩
    obtain ⟨C_lg, hC_lg_pos, hlg⟩ := trilinear_large_delta_bound ν ε
    refine ⟨max ((27 : ℝ) ^ 2 * C) C_lg, by positivity,
      fun δ hδ0 hδν Ω hΩ N a v hv_mem hv_sep ↦ ?_⟩
    by_cases hδ1 : δ ≤ 1
    · have hk_norm : ∀ k i, ‖v k i‖ = 1 := fun k i ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using hΩ.1 k (hv_mem k i)
      let A : Finset (Fin 3 → ℤ) :=
        Finset.univ.biUnion fun k ↦ Finset.univ.biUnion fun i ↦ tileBounds (a k i)
      have hsplit :
          ∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) =
            ∑ r : Fin 3 → Fin 3, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
              ∫⁻ x in unitTile α,
                (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) := by
        refine lintegral_split_tiles_mod3 A _ fun α hα x hx ↦ ?_
        have h0 : tubeSumFinite (a 0) (v 0) (δ / 2) (1 / 2) x = 0 := by
          rw [tubeSumFinite_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hnot : x ∉ Metric.finiteTube (a 0 i) (v 0 i) (δ / 2) (1 / 2) := fun hxt ↦
            hα (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, mem_tileBounds_of_inter_unitTile (hk_norm 0 i) hδ0.le hδ1
                ⟨x, hxt, hx⟩⟩⟩)
          rw [Set.indicator_of_notMem hnot]
        rw [Finset.prod_eq_zero (Finset.mem_univ 0) h0, ENNReal.zero_rpow_of_pos (by positivity)]
      have hcolor_bd : ∀ r : Fin 3 → Fin 3,
          ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
              ∫⁻ x in unitTile α,
                (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) := by
        intro r
        have hex : ∀ k : Fin 3,
            ∃ (M : ℕ) (f : Fin M ↪ Fin (N k)) (a' : Fin M → EuclideanSpace ℝ (Fin 3))
              (g : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞),
              (∀ m, Metric.finiteTube (a' m) (v k (f m)) (δ / 2) (1 / 2) ⊆
                {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3, x j ∈ Set.Icc (-2 : ℝ) 2}) ∧
              (∀ α ∈ A.filter (fun α ↦ mod3Color α = r), ∀ x ∈ unitTile α,
                tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x = g α (x - intVec α)) ∧
              (∀ α, Measurable (g α)) ∧ (∀ α y, g α y ≠ ⊤) ∧
              (∀ y, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g α y =
                tubeSumFinite a' (fun m ↦ v k (f m)) (δ / 2) (1 / 2) y) := fun k ↦
          extract_mod3_cube_subfamily hδ0.le hδ1 (a k) (v k) (hk_norm k) A r
        choose M f a' g hcube' hpt_eq hg_meas hg_ne_top hg_sum using hex
        have hC_app := hC δ hδ0 hδν Ω hΩ M a' (fun k m ↦ v k (f k m))
          (fun k i ↦ hv_mem k (f k i)) (fun k _ _ hm ↦ hv_sep k ((f k).injective.ne hm)) hcube'
        have hC_half :
            ∫⁻ y, (∏ k : Fin 3,
                tubeSumFinite (a' k) (fun m ↦ v k (f k m)) (δ / 2) (1 / 2) y) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) := by
          have hp := ENNReal.rpow_le_rpow hC_app (by positivity : (0 : ℝ) ≤ 1 / 2)
          rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            ENNReal.rpow_one] at hp
        have htile_le : ∀ α ∈ A.filter (fun α ↦ mod3Color α = r),
            ∫⁻ x in unitTile α,
                (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) ≤
              ∫⁻ y, (g 0 α y * g 1 α y * g 2 α y) ^ (1 / 2 : ℝ) := fun α hα ↦ by
          have hcongr :
              ∫⁻ x in unitTile α,
                  (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) =
                ∫⁻ x in unitTile α,
                  (g 0 α (x - intVec α) * g 1 α (x - intVec α) * g 2 α (x - intVec α)) ^
                    (1 / 2 : ℝ) :=
            setLIntegral_congr_fun (measurableSet_unitTile α) fun x hx ↦
              congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) (by
                rw [Fin.prod_univ_three, hpt_eq 0 α hα x hx, hpt_eq 1 α hα x hx,
                  hpt_eq 2 α hα x hx, mul_assoc])
          rw [hcongr, lintegral_unitTile_add_eq]
          simp_rw [add_sub_cancel_right]
          exact setLIntegral_le_lintegral _ _
        calc ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
                ∫⁻ x in unitTile α,
                  (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)
            ≤ ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
                ∫⁻ y, (g 0 α y * g 1 α y * g 2 α y) ^ (1 / 2 : ℝ) := Finset.sum_le_sum htile_le
          _ = ∫⁻ y, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
                (g 0 α y * g 1 α y * g 2 α y) ^ (1 / 2 : ℝ) :=
              (lintegral_finsetSum _ fun α _ ↦
                (((hg_meas 0 α).mul (hg_meas 1 α)).mul (hg_meas 2 α)).pow_const _).symm
          _ ≤ ∫⁻ y,
                ((∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g 0 α y) *
                 (∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g 1 α y) *
                 (∑ α ∈ A.filter (fun α ↦ mod3Color α = r), g 2 α y)) ^ (1 / 2 : ℝ) :=
              lintegral_mono fun y ↦ finset_sum_prod3_rpow_half_le _ (fun α ↦ g 0 α y)
                (fun α ↦ g 1 α y) (fun α ↦ g 2 α y) (fun α _ ↦ hg_ne_top 0 α y)
                (fun α _ ↦ hg_ne_top 1 α y) (fun α _ ↦ hg_ne_top 2 α y)
          _ = ∫⁻ y, (∏ k : Fin 3,
                tubeSumFinite (a' k) (fun m ↦ v k (f k m)) (δ / 2) (1 / 2) y) ^ (1 / 2 : ℝ) :=
              lintegral_congr fun y ↦ by
                rw [Fin.prod_univ_three, hg_sum 0 y, hg_sum 1 y, hg_sum 2 y, mul_assoc]
          _ ≤ ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) := hC_half
      have hsum_r :
          ∫⁻ x, (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) ≤
            27 * ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) := by
        rw [hsplit]
        calc ∑ r : Fin 3 → Fin 3, ∑ α ∈ A.filter (fun α ↦ mod3Color α = r),
                ∫⁻ x in unitTile α,
                  (∏ k : Fin 3, tubeSumFinite (a k) (v k) (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ)
            ≤ ∑ _r : Fin 3 → Fin 3, ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ hcolor_bd r
          _ = 27 * ENNReal.ofReal (C * δ ^ (-ε)) ^ (1 / 2 : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Fintype.card_fin]
              norm_num
      refine (ENNReal.rpow_le_rpow hsum_r (by positivity : (0 : ℝ) ≤ 2)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        show (27 : ℝ≥0∞) = ENNReal.ofReal 27 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h27 : (27 : ℝ) ^ (2 : ℝ) * (C * δ ^ (-ε)) = (27 : ℝ) ^ 2 * C * δ ^ (-ε) := by
        rw [Real.rpow_two]; ring
      rw [h27]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hδ1
      exact (hlg δ hδ0 hδ1.le hδν Ω hΩ N a v hv_mem hv_sep).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end CubeLocalization

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for `MeasureTheory.IsNuDisjointPatches`:** the singleton patches
formed by the three standard basis vectors in `EuclideanSpace ℝ (Fin 3)` are `ν`-disjoint for
every `0 ≤ ν ≤ √2`. -/
theorem isNuDisjointPatches_standardBasis {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ √2) :
    IsNuDisjointPatches ν (fun k : Fin 3 ↦ ({EuclideanSpace.single k 1} :
      Set (EuclideanSpace ℝ (Fin 3)))) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  refine ⟨fun k x hx ↦ ?_, fun k ↦ by simpa [Metric.diam_singleton] using hν0,
    fun j k hjk u hu w hw ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hx; rw [hx, Metric.mem_sphere, dist_zero_right]; exact horth.1 k
  · rw [Set.mem_singleton_iff] at hu hw; subst hu; subst hw
    have hij := horth.2 hjk
    have hsub : ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)‖ = √2 := by
      have hsq : ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, horth.1 j, horth.1 k, hij]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hadd : ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)‖ = √2 := by
      have hsq : ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, horth.1 j, horth.1 k, hij]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [Metric.projDist_def, hsub, hadd, min_self]
    exact hν1

/-- **Single-tube witness:** for every `ε ≥ 0`, `0 < δ < 1`, and single unit-direction tube
`(a 0, v 0)`, the $L^{3/2}$ tube-sum norm is bounded by `ENNReal.ofReal (1 * δ ^ (-ε))`. -/
theorem hasDualKakeyaMaximal3D_singleTube {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (a v : Fin 1 → EuclideanSpace ℝ (Fin 3)) (hv : ∀ i, ‖v i‖ = 1) :
    (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal (1 * δ ^ (-ε)) := by
  let T : Set (EuclideanSpace ℝ (Fin 3)) := Metric.finiteTube (a 0) (v 0) (δ / 2) (1 / 2)
  have hpt : ∀ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) = T.indicator 1 x := by
    intro x
    rw [tubeSumFinite_apply, Fin.sum_univ_one]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow]
    · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  simp_rw [hpt]
  rw [lintegral_indicator_one (Metric.measurableSet_finiteTube _ _ _ _)]
  have hvol : volume T ≤ ENNReal.ofReal (δ ^ 2) := by
    have hle := volume_finiteTube_le (c := a 0) (hv 0) (by linarith : 0 ≤ δ / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hval : (2 * (δ / 2)) ^ 2 * (2 * (1 / 2 : ℝ)) = δ ^ 2 := by ring
    rwa [hval] at hle
  calc (volume T) ^ (2 / 3 : ℝ)
      ≤ (ENNReal.ofReal (δ ^ 2)) ^ (2 / 3 : ℝ) := ENNReal.rpow_le_rpow hvol (by positivity)
    _ ≤ (1 : ℝ≥0∞) ^ (2 / 3 : ℝ) := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)) (by positivity)
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal (1 * δ ^ (-ε)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_mul, Real.rpow_neg hδ0.le]
        exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ0 ε, Real.rpow_le_one hδ0.le hδ1.le hε⟩

/-- **Unconditional $L^1$--$L^\infty$ interpolation witness:** `HasDualKakeyaMaximal3D ε` holds
unconditionally for all `ε ≥ 2 / 3`. -/
theorem hasDualKakeyaMaximal3D_two_thirds {ε : ℝ} (hε : 2 / 3 ≤ ε) :
    HasDualKakeyaMaximal3D ε := by
  refine HasDualKakeyaMaximal3D.mono hε ?_
  obtain ⟨C₁, hC₁_pos, hL1⟩ := lintegral_tubeSumFinite_le
  obtain ⟨C₀, hC₀_pos, hpack⟩ := exists_sphere_finite_packing_bound_three
  refine ⟨(C₀ ^ (1 / 2 : ℝ) * C₁) ^ (2 / 3 : ℝ), by positivity, fun δ hδ0 hδ1 N a v hv hsep ↦ ?_⟩
  obtain ⟨_, _, _, hN_pack⟩ := card_le_packing_of_sep hδ0 hδ1.le v hv hsep
  have hN_le : (N : ℝ) ≤ C₀ * δ ^ (-2 : ℝ) := hN_pack C₀ hpack
  have hpt_le : ∀ x, tubeSumFinite a v (δ / 2) (1 / 2) x ≤ ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) :=
    fun x ↦ by
      calc tubeSumFinite a v (δ / 2) (1 / 2) x
          ≤ ∑ _i : Fin N, (1 : ℝ≥0∞) := by
            rw [tubeSumFinite_apply]; exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self _ _ _
        _ = ENNReal.ofReal (N : ℝ) := by simp [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hN_le
  have h32 : ∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ) ≤
      ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal C₁ := by
    calc ∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
        = ∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) *
            tubeSumFinite a v (δ / 2) (1 / 2) x :=
          lintegral_congr fun x ↦ by
            calc (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (3 / 2 : ℝ)
                = (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ ((1 / 2 : ℝ) + 1) := by norm_num
              _ = (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (1 / 2 : ℝ) *
                    (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ (1 : ℝ) :=
                  ENNReal.rpow_add_of_nonneg (1 / 2) 1 (by norm_num) (by norm_num)
              _ = _ := by rw [ENNReal.rpow_one]
      _ ≤ ∫⁻ x, ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) *
            tubeSumFinite a v (δ / 2) (1 / 2) x :=
          lintegral_mono fun x ↦ by gcongr; exact hpt_le x
      _ = ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) *
            ∫⁻ x, tubeSumFinite a v (δ / 2) (1 / 2) x :=
          lintegral_const_mul _ (measurable_tubeSumFinite _ _ _ _)
      _ ≤ ENNReal.ofReal (C₀ * δ ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal C₁ := by
          gcongr; exact hL1 hδ0 hδ1.le a v hv hsep
  refine (ENNReal.rpow_le_rpow h32 (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul hδ0.le,
    Real.mul_rpow (by positivity) hC₁_pos.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hδ0.le, show (-2 : ℝ) * (1 / 2 : ℝ) * (2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num,
    Real.mul_rpow (by positivity) hC₁_pos.le]
  ring

private lemma bush_lintegral_lower_bound {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    let δ : ℝ := 1 / (4 * (m : ℝ))
    0 < δ ∧ δ < 1 ∧
      ∃ (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin 3)),
        (∀ i, ‖v i‖ = 1) ∧
        Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) ∧
        ENNReal.ofReal ((1 / (16 * 8 ^ (1 / p))) * δ ^ (3 / p - 2)) ≤
          (∫⁻ x, (tubeSumFinite 0 v (δ / 2) (1 / 2) x) ^ p) ^ (1 / p) := by
  intro δ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨hδ0, hδ1, m * m, ?_⟩
  let e : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  let c : Fin m × Fin m → EuclideanSpace ℝ (Fin 2) := fun ⟨j, k⟩ ↦
    WithLp.toLp 2 fun t : Fin 2 ↦ if t = 0 then (j : ℝ) * δ else (k : ℝ) * δ
  have hc_ball : ∀ q, c q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rintro ⟨j, k⟩; rw [Metric.mem_ball, dist_zero_right]
    have hj_lt : (j : ℝ) * δ < 1 / 4 := by
      calc (j : ℝ) * δ < (m : ℝ) * (1 / (4 * (m : ℝ))) :=
            mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt) hδ0
        _ = 1 / 4 := by field_simp
    have hk_lt : (k : ℝ) * δ < 1 / 4 := by
      calc (k : ℝ) * δ < (m : ℝ) * (1 / (4 * (m : ℝ))) :=
            mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hδ0
        _ = 1 / 4 := by field_simp
    have hsq : ‖c ⟨j, k⟩‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [c, Real.norm_eq_abs, sq_abs, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hj_nn : 0 ≤ (j : ℝ) * δ := by positivity
      have hk_nn : 0 ≤ (k : ℝ) * δ := by positivity
      nlinarith
    nlinarith [norm_nonneg (c ⟨j, k⟩)]
  have hc_sep : ∀ q₁ q₂, q₁ ≠ q₂ → δ ≤ ‖c q₁ - c q₂‖ := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne
    have hcoord_sq : ∀ {a b : Fin m}, a ≠ b → δ ^ 2 ≤ ((a : ℝ) * δ - (b : ℝ) * δ) ^ 2 := by
      intro a b hab
      have hab_int : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have hne_z : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hab
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_z)
      have h1 : 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hab_int 2
      rw [show ((a : ℝ) * δ - (b : ℝ) * δ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 * δ ^ 2 by ring]
      nlinarith [sq_nonneg δ]
    have hsq : δ ^ 2 ≤ ‖c ⟨j₁, k₁⟩ - c ⟨j₂, k₂⟩‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [c, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      by_cases hj : j₁ = j₂
      · exact le_trans (hcoord_sq fun h ↦ hne (Prod.ext hj h))
          (le_add_of_nonneg_left (sq_nonneg _))
      · exact le_trans (hcoord_sq hj) (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [norm_nonneg (c ⟨j₁, k₁⟩ - c ⟨j₂, k₂⟩)]
  let v : Fin (m * m) → EuclideanSpace ℝ (Fin 3) := fun i ↦
    paraboloidNormal (d := 3) (c (e.symm i))
  refine ⟨v, fun i ↦ norm_paraboloidNormal (d := 3) (by decide) _, fun i₁ i₂ hne ↦ ?_, ?_⟩
  · exact (hc_sep _ _ (fun h ↦ hne (e.symm.injective h))).trans
      (paraboloidNormal_biLipschitz_ball_half (hc_ball _) (hc_ball _)).1
  · let box : Set (EuclideanSpace ℝ (Fin 3)) :=
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
        (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(δ / 4)) (δ / 4))
    have hbox_meas : MeasurableSet box :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
        (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable
    have hbox_vol : volume box = ENNReal.ofReal (δ ^ 3 / 8) := by
      rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
        ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet),
        volume_pi_pi, Fin.prod_univ_three]
      simp only [Real.volume_Icc, sub_neg_eq_add]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hbox_mem : ∀ x ∈ box, ∀ i : Fin (m * m),
        x ∈ Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3)) (v i) (δ / 2) (1 / 2) := by
      intro x hx i
      have hx_norm : ‖x‖ ≤ δ / 2 := by
        have hsq : ‖x‖ ^ 2 ≤ (δ / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ t : Fin 3, ‖x t‖ ^ 2
              ≤ ∑ _t : Fin 3, (δ / 4) ^ 2 := Finset.sum_le_sum fun t _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx t (Set.mem_univ t))) 2
            _ = 3 * (δ / 4) ^ 2 := by simp
            _ ≤ (δ / 2) ^ 2 := by nlinarith [sq_nonneg δ]
        nlinarith [norm_nonneg x]
      rw [Metric.mem_finiteTube_iff, sub_zero]
      have hv1 : ‖v i‖ = 1 := norm_paraboloidNormal (d := 3) (by decide) _
      refine ⟨?_, (Metric.norm_orthReject_le hv1 x).trans hx_norm⟩
      calc |⟪x, v i⟫_ℝ| ≤ ‖x‖ * ‖v i‖ := abs_real_inner_le_norm x (v i)
        _ = ‖x‖ := by rw [hv1, mul_one]
        _ ≤ 1 / 2 := by linarith
    have hpt_val : ∀ x ∈ box, tubeSumFinite 0 v (δ / 2) (1 / 2) x =
        ENNReal.ofReal (1 / (16 * δ ^ 2)) := fun x hx ↦ by
      rw [tubeSumFinite_apply]
      simp only [Pi.zero_apply]
      have hsum : ∑ i : Fin (m * m),
          (Metric.finiteTube 0 (v i) (δ / 2) (1 / 2)).indicator 1 x = ((m * m : ℕ) : ℝ≥0∞) := by
        calc ∑ i : Fin (m * m), (Metric.finiteTube 0 (v i) (δ / 2) (1 / 2)).indicator 1 x
            = ∑ _i : Fin (m * m), (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Set.indicator_of_mem (hbox_mem x hx i), Pi.one_apply]
          _ = ((m * m : ℕ) : ℝ≥0∞) := by simp
      rw [hsum, ← ENNReal.ofReal_natCast]
      congr 1; dsimp only [δ]; push_cast; field_simp; ring
    have hlow : ENNReal.ofReal (δ ^ 3 / 8) * ENNReal.ofReal ((1 / (16 * δ ^ 2)) ^ p) ≤
        ∫⁻ x, (tubeSumFinite 0 v (δ / 2) (1 / 2) x) ^ p := by
      calc ENNReal.ofReal (δ ^ 3 / 8) * ENNReal.ofReal ((1 / (16 * δ ^ 2)) ^ p)
          = volume box * (ENNReal.ofReal (1 / (16 * δ ^ 2))) ^ p := by
            rw [hbox_vol, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
        _ = ∫⁻ _ in box, (ENNReal.ofReal (1 / (16 * δ ^ 2))) ^ p := by
            rw [setLIntegral_const, mul_comm]
        _ = ∫⁻ x in box, (tubeSumFinite 0 v (δ / 2) (1 / 2) x) ^ p :=
            setLIntegral_congr_fun hbox_meas fun x hx ↦ by rw [hpt_val x hx]
        _ ≤ ∫⁻ x, (tubeSumFinite 0 v (δ / 2) (1 / 2) x) ^ p := setLIntegral_le_lintegral _ _
    refine le_trans ?_ (ENNReal.rpow_le_rpow hlow (by positivity : (0 : ℝ) ≤ 1 / p))
    rw [← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsimp : ((δ ^ 3 / 8) * (1 / (16 * δ ^ 2)) ^ p) ^ (1 / p) =
        (1 / (16 * 8 ^ (1 / p))) * δ ^ (3 / p - 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 8),
        ← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ0.le,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_natCast δ 2]
      have hexp : δ ^ ((3 : ℝ) * (1 / p)) / δ ^ (2 : ℝ) = δ ^ (3 / p - 2) := by
        rw [← Real.rpow_sub hδ0]
        congr 1; ring
      calc (δ ^ ((3 : ℝ) * (1 / p)) / 8 ^ (1 / p)) * (1 / (16 * δ ^ (2 : ℝ)))
          = (1 / (16 * 8 ^ (1 / p))) * (δ ^ ((3 : ℝ) * (1 / p)) / δ ^ (2 : ℝ)) := by
            ring
        _ = (1 / (16 * 8 ^ (1 / p))) * δ ^ (3 / p - 2) := by rw [hexp]
    exact hsimp.symm.le

private lemma bush_sharpness_general {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : ε < 2 - 3 / p) :
    ¬ ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
        (∀ i, ‖v i‖ = 1) →
        Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
        (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C * δ ^ (-ε)) := by
  rintro ⟨C, hC_pos, hC⟩
  let A : ℝ := 1 / (16 * 8 ^ (1 / p))
  have hA_pos : 0 < A := by positivity
  let α : ℝ := 2 - 3 / p - ε
  have hα_pos : 0 < α := by linarith
  have hpow_le : ∀ m : ℕ, 1 ≤ m → (4 * (m : ℝ)) ^ α ≤ C / A := by
    intro m hm
    have hδ0 : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    obtain ⟨_, hδ1, N, v, hv, hsep, hlow⟩ := bush_lintegral_lower_bound hp m hm
    have hbm := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hlow.trans (hC _ hδ0 hδ1 N 0 v hv hsep))
    have hrew : (1 / (4 * (m : ℝ))) ^ (3 / p - 2) * (1 / (4 * (m : ℝ))) ^ ε =
        (4 * (m : ℝ)) ^ α := by
      rw [← Real.rpow_add hδ0, one_div, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1; dsimp only [α]; ring
    have hmul : A * ((1 / (4 * (m : ℝ))) ^ (3 / p - 2) * (1 / (4 * (m : ℝ))) ^ ε) ≤ C := by
      calc A * ((1 / (4 * (m : ℝ))) ^ (3 / p - 2) * (1 / (4 * (m : ℝ))) ^ ε)
          = (A * (1 / (4 * (m : ℝ))) ^ (3 / p - 2)) * (1 / (4 * (m : ℝ))) ^ ε := by ring
        _ ≤ (C * (1 / (4 * (m : ℝ))) ^ (-ε)) * (1 / (4 * (m : ℝ))) ^ ε :=
            mul_le_mul_of_nonneg_right hbm (by positivity)
        _ = C := by
            rw [mul_assoc, ← Real.rpow_add hδ0, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hrew] at hmul
    exact (le_div_iff₀ hA_pos).mpr (by linarith)
  have htend : Filter.Tendsto (fun m : ℕ ↦ (4 * (m : ℝ)) ^ α) Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop hα_pos).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (C / A + 1))
  have h1 := hm₀ (max 1 m₀) (le_max_right 1 m₀)
  have h2 := hpow_le (max 1 m₀) (le_max_left 1 m₀)
  linarith

/-- **Bush sharpness witness for $p > 3 / 2$:** for every `p > 3 / 2` and every exponent
`ε < 2 - 3 / p`, no $L^p$ finite-tube-sum bound holds with loss `δ ^ (-ε)` across all
`δ`-`projDist`-separated families (in particular, no constant independent of `δ` works). -/
theorem bush_sharpness_of_gt_three_halves {p : ℝ} (hp : 3 / 2 < p) {ε : ℝ}
    (hε : ε < 2 - 3 / p) :
    ¬ ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (N : ℕ) (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
        (∀ i, ‖v i‖ = 1) →
        Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
        (∫⁻ x, (tubeSumFinite a v (δ / 2) (1 / 2) x) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C * δ ^ (-ε)) :=
  bush_sharpness_general (by linarith) hε

/-- **Negative-loss impossibility witness:** `MeasureTheory.HasDualKakeyaMaximal3D ε` fails
for every `ε < 0`. -/
theorem not_hasDualKakeyaMaximal3D_of_neg {ε : ℝ} (hε : ε < 0) :
    ¬ HasDualKakeyaMaximal3D ε := by
  rintro ⟨C, hC_pos, hC⟩
  refine bush_sharpness_general (p := 3 / 2) (by norm_num) (by linarith : ε < 2 - 3 / (3 / 2))
    ⟨C, hC_pos, fun δ hδ0 hδ1 N a v hv hsep ↦ ?_⟩
  rw [show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num]
  exact hC δ hδ0 hδ1 N a v hv hsep

end Witnesses

end MeasureTheory
