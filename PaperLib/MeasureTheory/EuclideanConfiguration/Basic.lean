module

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import PaperLib.MeasureTheory.EuclideanConfiguration.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Rigidity Bridges, Base Cases, and Sharpness Witnesses for Euclidean Configurations

Standard Lean axioms structural equivalences, unconditional base cases, positive Euclidean ball
witnesses, and
hypothesis-sharpness counterexamples for point configurations in subsets of $\mathbb{R}^d$ of
positive upper Lebesgue density or prescribed Hausdorff dimension.

## Main declarations

- **Closure and rigidity bridges**:
  `MeasureTheory.HasPositiveUpperLebesgueDensity.closure`,
  `EuclideanGeometry.isEuclideanCongruent_iff_areCongruent`,
  `EuclideanGeometry.similar_iff_exists_isometryEquiv_smul`,
  `EuclideanGeometry.containsSimilarTriangle_iff_exists_isometryEquiv_smul`,
  `EuclideanGeometry.containsSimilarTriangle_of_dist_eq_one_iff`.
- **Unconditional base cases and positive ball witnesses**:
  `MeasureTheory.ziegler_singleton_base`,
  `EuclideanGeometry.exists_compact_full_dimH_avoiding_parallelogram_zero`,
  `EuclideanGeometry.dimH_closedBall_euclidean`,
  `EuclideanGeometry.containsNonDegenerateParallelogram_closedBall`,
  `EuclideanGeometry.containsEquilateralTriangle_closedBall`.
- **Hypothesis-sharpness counterexamples**:
  `MeasureTheory.periodicHalfIntervals`,
  `MeasureTheory.hasPositiveUpperLebesgueDensity_periodicHalfIntervals`,
  `MeasureTheory.not_exists_large_scale_congruent_periodicHalfIntervals`,
  `EuclideanGeometry.not_containsEquilateralTriangle_of_le_one`,
  `EuclideanGeometry.containsSimilarTriangle_of_not_injective_of_dimH_pos`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal InnerProductSpace Topology

/-! ### Closure invariance and global Euclidean rigidity bridges -/

namespace MeasureTheory

/-- If $E \subset \mathbb{R}^d$ has positive upper Lebesgue density, then its topological closure
$\overline{E}$ also has positive upper Lebesgue density. -/
theorem HasPositiveUpperLebesgueDensity.closure {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperLebesgueDensity d E) :
    HasPositiveUpperLebesgueDensity d (closure E) :=
  hE.mono subset_closure

/-- Unconditional singleton base case ($k = 1$) of Ziegler's configuration theorem: for every
$d \in \mathbb{N}$, every subset $E \subset \mathbb{R}^d$ of positive upper Lebesgue density, and
every singleton $\{v_0\} \subset \mathbb{R}^d$, all scales $l \in \mathbb{R}$ and thicknesses
$\delta > 0$ admit a subset $S \subseteq \mathrm{thickening}\ \delta\ E$ Euclidean congruent to
$l \cdot \{v_0\}$. -/
theorem ziegler_singleton_base {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperLebesgueDensity d E) (v₀ : EuclideanSpace ℝ (Fin d))
    (l : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S ⊆ Metric.thickening δ E ∧
        EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' {v₀}) := by
  obtain ⟨y, hy⟩ := hE.nonempty
  refine ⟨{y}, Set.singleton_subset_iff.mpr (Metric.self_subset_thickening hδ E hy), ?_⟩
  rw [Set.image_singleton]
  exact EuclideanGeometry.isEuclideanCongruent_singleton y (l • v₀)

end MeasureTheory

namespace EuclideanGeometry

variable {d : ℕ}

/-- Global congruence extension: two subsets $A, B \subset \mathbb{R}^d$ are related by a global
isometric equivalence of $\mathbb{R}^d$ if and only if they are intrinsically congruent via a
distance-preserving bijection $A \simeq B$. -/
theorem isEuclideanCongruent_iff_areCongruent
    {A B : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanCongruent A B ↔ A.AreCongruent B := by
  rw [isEuclideanCongruent_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact Set.AreCongruent.of_isometry f.isometry f.injective
  · intro h
    rcases Set.eq_empty_or_nonempty A with rfl | hne
    · rw [Set.areCongruent_def] at h
      rcases h with ⟨e, _⟩
      have hB : B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ (e.symm ⟨b, hb⟩).2
      subst hB
      exact ⟨IsometryEquiv.refl _, Set.image_empty _⟩
    · have : Nonempty A := hne.to_subtype
      rw [Set.areCongruent_def] at h
      rcases h with ⟨e, he⟩
      obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_dist_eq
        (fun a : A ↦ (a : EuclideanSpace ℝ (Fin d)))
        (fun a : A ↦ (e a : EuclideanSpace ℝ (Fin d)))
        (fun a₁ a₂ ↦ he.dist_eq a₁ a₂)
      refine ⟨g.toIsometryEquiv, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_eq : g.toIsometryEquiv x = (e ⟨x, hx⟩ : EuclideanSpace ℝ (Fin d)) := hg ⟨x, hx⟩
        rw [hx_eq]
        exact (e ⟨x, hx⟩).2
      · intro hy
        let a : A := e.symm ⟨y, hy⟩
        refine ⟨a.1, a.2, ?_⟩
        have ha_eq : g.toIsometryEquiv a.1 = (e a : EuclideanSpace ℝ (Fin d)) := hg a
        rw [ha_eq, e.apply_symm_apply]

/-- Global similarity extension: for any nonempty index type $\iota$ and families
$v, w : \iota \to \mathbb{R}^d$, metric similarity `Similar w v` holds if and only if there exist a
positive scale factor $r > 0$ and a global isometric equivalence $f$ of $\mathbb{R}^d$ with
$w_i = f(r v_i)$ for every $i : \iota$. -/
theorem similar_iff_exists_isometryEquiv_smul {ι : Type*} [Nonempty ι]
    (w v : ι → EuclideanSpace ℝ (Fin d)) :
    Similar w v ↔
      ∃ (r : ℝ) (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
        0 < r ∧ ∀ i : ι, w i = f (r • v i) := by
  rw [similar_iff_exists_pos_dist_eq]
  constructor
  · rintro ⟨r, hr, hdist⟩
    have hd : ∀ i j : ι, dist (r • v i) (r • v j) = dist (w i) (w j) := fun i j ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm,
        hdist i j]
    obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_dist_eq (fun i ↦ r • v i) w hd
    exact ⟨r, g.toIsometryEquiv, hr, fun i ↦ (hg i).symm⟩
  · rintro ⟨r, f, hr, hfw⟩
    refine ⟨r, hr, fun i j ↦ ?_⟩
    rw [hfw i, hfw j, f.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, ← dist_eq_norm]

/-- `ContainsSimilarTriangle A x₁ x₂ x₃` holds if and only if there exist a scale factor $r > 0$
and a global isometric equivalence $f$ of $\mathbb{R}^d$ carrying $r x_1, r x_2, r x_3$ into $A$. -/
theorem containsSimilarTriangle_iff_exists_isometryEquiv_smul
    {A : Set (EuclideanSpace ℝ (Fin d))} {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)} :
    ContainsSimilarTriangle A x₁ x₂ x₃ ↔
      ∃ (r : ℝ) (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
        0 < r ∧ f (r • x₁) ∈ A ∧ f (r • x₂) ∈ A ∧ f (r • x₃) ∈ A := by
  rw [containsSimilarTriangle_iff]
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hsim⟩
    obtain ⟨r, f, hr, hf⟩ :=
      (similar_iff_exists_isometryEquiv_smul ![y₁, y₂, y₃] ![x₁, x₂, x₃]).mp hsim
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    exact ⟨r, f, hr, h0 ▸ hy₁, h1 ▸ hy₂, h2 ▸ hy₃⟩
  · rintro ⟨r, f, hr, h₁, h₂, h₃⟩
    refine ⟨f (r • x₁), h₁, f (r • x₂), h₂, f (r • x₃), h₃, ?_⟩
    rw [similar_iff_exists_isometryEquiv_smul]
    refine ⟨r, f, hr, fun i ↦ ?_⟩
    fin_cases i <;> rfl

/-- For any three points $v_0, v_1, v_2 \in \mathbb{R}^d$ at pairwise unit distance, a subset
$E \subset \mathbb{R}^d$ contains a configuration similar to $(v_0, v_1, v_2)$ if and only if $E$
contains an equilateral triangle of some positive side length $t$. -/
theorem containsSimilarTriangle_of_dist_eq_one_iff
    {E : Set (EuclideanSpace ℝ (Fin d))} {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h02 : dist v₀ v₂ = 1) :
    ContainsSimilarTriangle E v₀ v₁ v₂ ↔
      ∃ t : ℝ, ContainsEquilateralTriangle E t := by
  rw [containsSimilarTriangle_iff]
  simp_rw [containsEquilateralTriangle_iff]
  constructor
  · rintro ⟨y₀, hy₀, y₁, hy₁, y₂, hy₂, hsim⟩
    rw [similar_iff_exists_pos_dist_eq] at hsim
    rcases hsim with ⟨r, hr, hdist⟩
    have hd01 := hdist 0 1
    have hd12 := hdist 1 2
    have hd02 := hdist 0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h01, h12, h02, mul_one] at hd01 hd12 hd02
    exact ⟨r, hr, y₀, hy₀, y₁, hy₁, y₂, hy₂, hd01, hd12, hd02⟩
  · rintro ⟨t, ht, y₀, hy₀, y₁, hy₁, y₂, hy₂, d01, d12, d02⟩
    refine ⟨y₀, hy₀, y₁, hy₁, y₂, hy₂, ?_⟩
    rw [similar_iff_exists_pos_dist_eq]
    refine ⟨t, ht, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [h01, h12, h02, d01, d12, d02,
        (dist_comm v₁ v₀).trans h01, (dist_comm v₂ v₁).trans h12, (dist_comm v₂ v₀).trans h02,
        (dist_comm y₁ y₀).trans d01, (dist_comm y₂ y₁).trans d12, (dist_comm y₂ y₀).trans d02]

/-! ### Unconditional base cases and positive ball witnesses -/

/-- Unconditional $d = 0$ base case of full-dimensional parallelogram avoidance: $\mathbb{R}^0$ is
compact, has Hausdorff dimension $0$, and contains no parallelogram. -/
theorem exists_compact_full_dimH_avoiding_parallelogram_zero :
    ∃ A : Set (EuclideanSpace ℝ (Fin 0)),
      IsCompact A ∧ dimH A = (0 : ℝ≥0∞) ∧ ¬ ContainsParallelogram A := by
  refine ⟨Set.univ, isCompact_univ, ?_, ?_⟩
  · rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Nat.cast_zero]
  · rw [containsParallelogram_iff]
    rintro ⟨p₁, _, p₂, _, p₃, _, p₄, _, hp⟩
    rw [isParallelogram_iff] at hp
    have h01 : (0 : Fin 4) = 1 := hp.1 (Subsingleton.elim _ _)
    exact absurd h01 (by decide)

/-- Every closed ball of positive radius $r > 0$ in $\mathbb{R}^d$ has full Hausdorff
dimension $d$. -/
theorem dimH_closedBall_euclidean (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    dimH (Metric.closedBall x r) = (d : ℝ≥0∞) := by
  apply le_antisymm
  · calc dimH (Metric.closedBall x r)
        ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono (Set.subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
            Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin d))
      _ = d := by rw [finrank_euclideanSpace_fin]
  · have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
        ⋃ n : ℕ, Metric.closedBall x (((n : ℝ) + 1) * r) := by
      ext z
      simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist z x / r)
      refine ⟨n, ?_⟩
      have hlt : dist z x < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      linarith
    have hscale : ∀ n : ℕ,
        dimH (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤ dimH (Metric.closedBall x r) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun z ↦ x + ((n : ℝ) + 1) • (z - x)
      have hlip : LipschitzWith (Real.toNNReal ((n : ℝ) + 1)) f :=
        LipschitzWith.of_dist_le_mul fun y z ↦ by
          have hsub : f y - f z = ((n : ℝ) + 1) • (y - z) := by
            ext i; simp only [f, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          simp only [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos,
            Real.coe_toNNReal _ hn_pos.le, le_rfl]
      have himg : Metric.closedBall x (((n : ℝ) + 1) * r) ⊆ f '' Metric.closedBall x r := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        refine ⟨x + ((n : ℝ) + 1)⁻¹ • (z - x), ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
          exact (inv_mul_le_iff₀ hn_pos).mpr hz
        · simp [f, smul_smul, hn_pos.ne']
      exact (dimH_mono himg).trans (hlip.dimH_image_le (Metric.closedBall x r))
    calc (d : ℝ≥0∞)
        = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [finrank_euclideanSpace_fin]
      _ = dimH (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
            (Real.dimH_univ_eq_finrank _).symm
      _ = ⨆ n : ℕ, dimH (Metric.closedBall x (((n : ℝ) + 1) * r)) := by rw [hcov, dimH_iUnion]
      _ ≤ dimH (Metric.closedBall x r) := iSup_le hscale

/-- Positive ball witness: for $d \ge 2$ and $r > 0$, every closed ball $\overline{B}(x, r)$ in
$\mathbb{R}^d$ contains a non-degenerate parallelogram. -/
theorem containsNonDegenerateParallelogram_closedBall (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ContainsNonDegenerateParallelogram (Metric.closedBall x r) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have horth : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, Fin.ext_iff]
  have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
  let p₁ := x
  let p₂ := x + (r / 2) • e₀
  let p₃ := x + (r / 2) • e₁
  let p₄ := x + ((r / 2) • e₀ + (r / 2) • e₁)
  have hp₁ : p₁ ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hp₂ : p₂ ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm₀,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hp₃ : p₃ ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm₁,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hp₄ : p₄ ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hi : inner ℝ ((r / 2) • e₀) ((r / 2) • e₁) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hsq : ‖(r / 2) • e₀ + (r / 2) • e₁‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_add_sq_real, hi, mul_zero, add_zero, norm_smul, norm_smul, hnorm₀, hnorm₁,
        mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp hsq
  rw [containsNonDegenerateParallelogram_iff]
  refine ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, ?_⟩
  rw [isNonDegenerateParallelogram_iff]
  refine ⟨?_, by simp [p₁, p₂, p₃, p₄, add_sub_add_left_eq_sub]⟩
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert p₁ _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨t₂, ht₂⟩ := hv p₂ (by simp)
  obtain ⟨t₃, ht₃⟩ := hv p₃ (by simp)
  have heq₂ : (r / 2) • e₀ = t₂ • v := by
    have h : x + (r / 2) • e₀ = x + t₂ • v := by simpa [p₁, p₂, vadd_eq_add, add_comm] using ht₂
    exact add_left_cancel h
  have heq₃ : (r / 2) • e₁ = t₃ • v := by
    have h : x + (r / 2) • e₁ = x + t₃ • v := by simpa [p₁, p₃, vadd_eq_add, add_comm] using ht₃
    exact add_left_cancel h
  have hi₂ : inner ℝ ((r / 2) • e₀) e₀ = inner ℝ (t₂ • v) e₀ := congrArg (inner ℝ · e₀) heq₂
  have hi₃ : inner ℝ ((r / 2) • e₁) e₀ = inner ℝ (t₃ • v) e₀ := congrArg (inner ℝ · e₀) heq₃
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm₀, one_pow, mul_one,
    real_inner_smul_left] at hi₂
  rw [real_inner_smul_left, real_inner_comm e₀ e₁, horth, mul_zero,
    real_inner_smul_left] at hi₃
  have hv₀ : inner ℝ v e₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hi₂; linarith
  have ht₃0 : t₃ = 0 := (mul_eq_zero.mp hi₃.symm).resolve_right hv₀
  rw [ht₃0, zero_smul] at heq₃
  have hnorm_zero : ‖(r / 2) • e₁‖ = 0 := by rw [heq₃, norm_zero]
  rw [norm_smul, hnorm₁, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)] at hnorm_zero
  linarith

/-- Positive ball witness: for $d \ge 2$ and $r > 0$, every closed ball $\overline{B}(x, r)$ in
$\mathbb{R}^d$ contains an equilateral triangle of side length $r$. -/
theorem containsEquilateralTriangle_closedBall (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ContainsEquilateralTriangle (Metric.closedBall x r) r := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have horth : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, Fin.ext_iff]
  have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hcomb : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ = Real.sqrt (a ^ 2 + b ^ 2) := fun a b ↦ by
    have hi : inner ℝ (a • e₀) (b • e₁) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hi, mul_zero, add_zero,
      norm_smul, norm_smul, hnorm₀, hnorm₁, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hsq : (r / 2) ^ 2 + (r * Real.sqrt 3 / 2) ^ 2 = r ^ 2 := by
    calc (r / 2) ^ 2 + (r * Real.sqrt 3 / 2) ^ 2
      _ = (r ^ 2 / 4) * (1 + (Real.sqrt 3) ^ 2) := by ring
      _ = (r ^ 2 / 4) * (1 + 3) := by rw [Real.sq_sqrt (by norm_num)]
      _ = r ^ 2 := by ring
  let q₁ := x
  let q₂ := x + r • e₀
  let q₃ := x + ((r / 2) • e₀ + (r * Real.sqrt 3 / 2) • e₁)
  have hd12 : dist q₁ q₂ = r := by
    simp [q₁, q₂, dist_eq_norm, norm_smul, hnorm₀, abs_of_pos hr]
  have hd13 : dist q₁ q₃ = r := by
    rw [dist_eq_norm, show q₁ - q₃ = -((r / 2) • e₀ + (r * Real.sqrt 3 / 2) • e₁) by
      simp [q₁, q₃], norm_neg, hcomb, hsq, Real.sqrt_sq hr.le]
  have hd23 : dist q₂ q₃ = r := by
    have hsub : q₂ - q₃ = (r / 2) • e₀ + (-(r * Real.sqrt 3 / 2)) • e₁ := by
      ext i; simp only [q₂, q₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hsub, hcomb, neg_sq, hsq, Real.sqrt_sq hr.le]
  rw [containsEquilateralTriangle_iff]
  refine ⟨hr, q₁, Metric.mem_closedBall_self hr.le,
    q₂, Metric.mem_closedBall.mpr (by rw [dist_comm, hd12]),
    q₃, Metric.mem_closedBall.mpr (by rw [dist_comm, hd13]),
    hd12, hd23, hd13⟩

/-! ### Hypothesis-sharpness counterexamples -/

/-- Dimension sharpness for equilateral triangles: in dimensions $d \le 1$, no subset
$E \subset \mathbb{R}^d$ contains an equilateral triangle of any side length $t$. -/
theorem not_containsEquilateralTriangle_of_le_one (hd : d ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ¬ ContainsEquilateralTriangle E t := by
  rw [containsEquilateralTriangle_iff]
  rintro ⟨ht, x₁, _, x₂, _, x₃, _, h12, h23, h13⟩
  interval_cases d
  · have h0 : dist x₁ x₂ = 0 := by rw [Subsingleton.elim x₁ x₂, dist_self]
    linarith
  · have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have h12' : (x₁ 0 - x₂ 0) ^ 2 = t ^ 2 := by
      rw [← PiLp.sub_apply, ← hnorm1, ← dist_eq_norm, h12]
    have h23' : (x₂ 0 - x₃ 0) ^ 2 = t ^ 2 := by
      rw [← PiLp.sub_apply, ← hnorm1, ← dist_eq_norm, h23]
    have h13' : (x₁ 0 - x₃ 0) ^ 2 = t ^ 2 := by
      rw [← PiLp.sub_apply, ← hnorm1, ← dist_eq_norm, h13]
    have hsum : (x₁ 0 - x₂ 0) + (x₂ 0 - x₃ 0) = x₁ 0 - x₃ 0 := by ring
    have hprod : 2 * (x₁ 0 - x₂ 0) * (x₂ 0 - x₃ 0) = -(t ^ 2) := by
      nlinarith [h12', h23', h13', hsum]
    have hsq4 : (2 * (x₁ 0 - x₂ 0) * (x₂ 0 - x₃ 0)) ^ 2 = 4 * t ^ 4 := by
      calc (2 * (x₁ 0 - x₂ 0) * (x₂ 0 - x₃ 0)) ^ 2
          = 4 * (x₁ 0 - x₂ 0) ^ 2 * (x₂ 0 - x₃ 0) ^ 2 := by ring
        _ = 4 * t ^ 4 := by rw [h12', h23']; ring
    rw [hprod] at hsq4
    nlinarith [pow_pos ht 4, hsq4]

/-- Pairwise-distinctness sharpness for Maga's triangle avoidance theorem: if
$A \subset \mathbb{R}^d$ has positive Hausdorff dimension $\dim_{\mathcal{H}}(A) > 0$ and
$(x_1, x_2, x_3)$ is not pairwise distinct, then $A$ necessarily contains a triple metrically
similar to $(x_1, x_2, x_3)$. -/
theorem containsSimilarTriangle_of_not_injective_of_dimH_pos
    {A : Set (EuclideanSpace ℝ (Fin d))} (hdim : 0 < dimH A)
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)} (hnot : ¬ Function.Injective ![x₁, x₂, x₃]) :
    ContainsSimilarTriangle A x₁ x₂ x₃ := by
  have hnsub : ¬ A.Subsingleton := fun hsub ↦ by
    rw [hsub.countable.dimH_zero] at hdim
    exact lt_irrefl 0 hdim
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hnsub
  have hhab : 0 < dist a b := dist_pos.mpr hab
  have hdeg : x₁ = x₂ ∨ x₂ = x₃ ∨ x₁ = x₃ := by
    by_contra! hne
    rcases hne with ⟨h12, h23, h13⟩
    apply hnot
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [containsSimilarTriangle_iff]
  by_cases hall : x₁ = x₂ ∧ x₂ = x₃
  · rcases hall with ⟨rfl, rfl⟩
    refine ⟨a, ha, a, ha, a, ha, similar_iff_exists_pos_dist_eq.mpr ⟨1, one_pos, fun i j ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> simp
  · rcases hdeg with rfl | h23 | h13
    · have h13 : x₁ ≠ x₃ := fun h ↦ hall ⟨rfl, h⟩
      have hx : 0 < dist x₁ x₃ := dist_pos.mpr h13
      refine ⟨a, ha, a, ha, b, hb,
        similar_iff_exists_pos_dist_eq.mpr ⟨dist a b / dist x₁ x₃, div_pos hhab hx, fun i j ↦ ?_⟩⟩
      fin_cases i <;> fin_cases j <;>
        simp [dist_comm a b, dist_comm x₁ x₃, div_mul_cancel₀ _ (dist_comm x₁ x₃ ▸ hx.ne')]
    · subst h23
      have h12 : x₁ ≠ x₂ := fun h ↦ hall ⟨h, rfl⟩
      have hx : 0 < dist x₁ x₂ := dist_pos.mpr h12
      refine ⟨b, hb, a, ha, a, ha,
        similar_iff_exists_pos_dist_eq.mpr ⟨dist a b / dist x₁ x₂, div_pos hhab hx, fun i j ↦ ?_⟩⟩
      fin_cases i <;> fin_cases j <;>
        simp [dist_comm b a, dist_comm x₂ x₁, div_mul_cancel₀ _ hx.ne']
    · subst h13
      have h12 : x₁ ≠ x₂ := fun h ↦ hall ⟨h, h.symm⟩
      have hx : 0 < dist x₁ x₂ := dist_pos.mpr h12
      refine ⟨a, ha, b, hb, a, ha,
        similar_iff_exists_pos_dist_eq.mpr ⟨dist a b / dist x₁ x₂, div_pos hhab hx, fun i j ↦ ?_⟩⟩
      fin_cases i <;> fin_cases j <;>
        simp [dist_comm b a, dist_comm x₂ x₁, div_mul_cancel₀ _ hx.ne']

end EuclideanGeometry

namespace MeasureTheory

/-- One-dimensional periodic union of intervals $\bigcup_{n \in \mathbb{Z}} [2n, 2n + 1/2]$ in
$\mathbb{R}^1$, serving as the sharpness counterexample to Ziegler's theorem at $d = 1$. -/
def periodicHalfIntervals : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ n : ℤ, 2 * (n : ℝ) ≤ x 0 ∧ x 0 ≤ 2 * (n : ℝ) + 1 / 2}

@[simp, grind =]
theorem mem_periodicHalfIntervals {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ periodicHalfIntervals ↔ ∃ n : ℤ, 2 * (n : ℝ) ≤ x 0 ∧ x 0 ≤ 2 * (n : ℝ) + 1 / 2 :=
  Iff.rfl

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- `periodicHalfIntervals` has positive upper Lebesgue density in $\mathbb{R}^1$. -/
theorem hasPositiveUpperLebesgueDensity_periodicHalfIntervals :
    HasPositiveUpperLebesgueDensity 1 periodicHalfIntervals := by
  rw [hasPositiveUpperLebesgueDensity_iff, upperLebesgueDensity_def]
  have hev : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal (1 / 16) ≤
        volume (periodicHalfIntervals ∩ closedCube 1 R) / ENNReal.ofReal ((2 * R) ^ 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    set N : ℕ := Nat.floor (R / 2)
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
    have hN_le : (N : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
    have hR_lt : R / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one (R / 2)
    let shift : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (k : ℝ) + 1 / 4)
    let block : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦
      (fun x ↦ x + shift k) '' closedCube 1 (1 / 4)
    have hblock_mem : ∀ k : ℕ, ∀ x ∈ block k,
        2 * (k : ℝ) ≤ x 0 ∧ x 0 ≤ 2 * (k : ℝ) + 1 / 2 := by
      rintro k _ ⟨y, hy, rfl⟩
      have hy0 := hy 0
      rw [Set.mem_Icc] at hy0
      change 2 * (k : ℝ) ≤ y 0 + (2 * (k : ℝ) + 1 / 4) ∧
        y 0 + (2 * (k : ℝ) + 1 / 4) ≤ 2 * (k : ℝ) + 1 / 2
      exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    have hblock_pre : ∀ k : ℕ, block k = (fun x ↦ x + (-shift k)) ⁻¹' closedCube 1 (1 / 4) :=
      fun k ↦ by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa [add_assoc] using hy
        · intro hx
          exact ⟨x + (-shift k), hx, neg_add_cancel_right x (shift k)⟩
    have hblock_meas : ∀ k : ℕ, MeasurableSet (block k) := fun k ↦ by
      rw [hblock_pre k]
      exact (measurableSet_closedCube 1 (1 / 4)).preimage (measurable_id.add measurable_const)
    have hblock_vol : ∀ k : ℕ, volume (block k) = ENNReal.ofReal (1 / 2) := fun k ↦ by
      rw [hblock_pre k, measure_preimage_add_right, volume_closedCube 1 (by norm_num)]
      norm_num
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) block := by
      intro j _ k _ hjk
      rw [Function.onFun, Set.disjoint_left]
      intro x hxj hxk
      have hj := hblock_mem j x hxj
      have hk := hblock_mem k x hxk
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith
    have hsub : (⋃ k ∈ Finset.range N, block k) ⊆
        periodicHalfIntervals ∩ closedCube 1 R := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨k, hk, hxk⟩
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk_lt
      have hb := hblock_mem k x hxk
      refine ⟨⟨(k : ℤ), by simpa using hb.1, by simpa using hb.2⟩, fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨by linarith [hb.1], by linarith [hb.2, hN_le]⟩
    have hvol_ge : ENNReal.ofReal ((N : ℝ) / 2) ≤
        volume (periodicHalfIntervals ∩ closedCube 1 R) := by
      calc ENNReal.ofReal ((N : ℝ) / 2)
          = N • ENNReal.ofReal (1 / 2) := by
              rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg N), div_eq_mul_one_div]
        _ = ∑ k ∈ Finset.range N, volume (block k) := by
              simp [hblock_vol]
        _ = volume (⋃ k ∈ Finset.range N, block k) :=
              (measure_biUnion_finset hdisj fun k _ ↦ hblock_meas k).symm
        _ ≤ volume (periodicHalfIntervals ∩ closedCube 1 R) := measure_mono hsub
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hden_pos : 0 < (2 * R) ^ 1 := by positivity
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hvol_ge
  have hlim : ENNReal.ofReal (1 / 16) ≤ Filter.limsup
      (fun R : ℝ ↦ volume (periodicHalfIntervals ∩ closedCube 1 R) /
        ENNReal.ofReal ((2 * R) ^ 1)) atTop :=
    Filter.le_limsup_of_frequently_le hev.frequently
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hlim

/-- Dimension sharpness for Ziegler's theorem ($d = 1$ failure): although `periodicHalfIntervals`
has positive upper Lebesgue density in $\mathbb{R}^1$, for $V = \{0, e_0\}$ and $\delta = 1 / 8$
there exists no threshold $l_0 > 0$ such that every $l > l_0$ admits a subset of
`Metric.thickening (1 / 8) periodicHalfIntervals` Euclidean congruent to $l V$. -/
theorem not_exists_large_scale_congruent_periodicHalfIntervals :
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}
    ¬ ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l →
      ∃ S : Set (EuclideanSpace ℝ (Fin 1)),
        S ⊆ Metric.thickening (1 / 8) periodicHalfIntervals ∧
          EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  intro V
  rintro ⟨l₀, hl₀, hscale⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (l₀ / 2)
  set l : ℝ := 2 * (m : ℝ) + 1
  have hl_gt : l₀ < l := by dsimp [l]; linarith
  have hl_pos : 0 < l := lt_trans hl₀ hl_gt
  obtain ⟨S, hS_sub, hcong⟩ := hscale l hl_gt
  obtain ⟨f, hf⟩ := EuclideanGeometry.isEuclideanCongruent_iff.mp hcong.symm
  let a := f 0
  let b := f (l • EuclideanSpace.single 0 1)
  have ha_mem : a ∈ Metric.thickening (1 / 8) periodicHalfIntervals :=
    hS_sub (hf ▸ ⟨0, ⟨0, Set.mem_insert 0 _, smul_zero l⟩, rfl⟩)
  have hb_mem : b ∈ Metric.thickening (1 / 8) periodicHalfIntervals :=
    hS_sub (hf ▸ ⟨l • EuclideanSpace.single 0 1,
      ⟨EuclideanSpace.single 0 1, Set.mem_insert_of_mem 0 rfl, rfl⟩, rfl⟩)
  obtain ⟨u, ⟨n₁, hu_lo, hu_hi⟩, hau⟩ := Metric.mem_thickening_iff.mp ha_mem
  obtain ⟨v, ⟨n₂, hv_lo, hv_hi⟩, hbv⟩ := Metric.mem_thickening_iff.mp hb_mem
  have hau0 : |a 0 - u 0| < 1 / 8 := by
    simpa [dist_eq_norm, norm_euclidean_fin_one] using hau
  have hbv0 : |b 0 - v 0| < 1 / 8 := by
    simpa [dist_eq_norm, norm_euclidean_fin_one] using hbv
  have hab_dist : |b 0 - a 0| = l := by
    calc |b 0 - a 0|
        = dist b a := by simp [dist_eq_norm, norm_euclidean_fin_one]
      _ = dist (l • EuclideanSpace.single 0 (1 : ℝ)) 0 := f.dist_eq _ _
      _ = l := by
          simp [dist_zero_right, norm_smul, abs_of_pos hl_pos]
  have hbound : |(b 0 - a 0) - 2 * ((n₂ : ℝ) - (n₁ : ℝ))| < 3 / 4 := by
    rw [abs_lt] at hau0 hbv0 ⊢
    exact ⟨by linarith, by linarith⟩
  have hodd_ge_one : ∀ k : ℤ, (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := fun k ↦ by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]
      linarith
  rcases eq_or_eq_neg_of_abs_eq hab_dist with hpos | hneg
  · have h1 := hodd_ge_one ((m : ℤ) - (n₂ - n₁))
    have heq : (b 0 - a 0) - 2 * ((n₂ : ℝ) - (n₁ : ℝ)) =
        2 * (((m : ℤ) - (n₂ - n₁) : ℤ) : ℝ) + 1 := by
      rw [hpos]; push_cast; dsimp [l]; ring
    rw [heq] at hbound
    linarith
  · have h1 := hodd_ge_one (-(m : ℤ) - 1 - (n₂ - n₁))
    have heq : (b 0 - a 0) - 2 * ((n₂ : ℝ) - (n₁ : ℝ)) =
        2 * ((-(m : ℤ) - 1 - (n₂ - n₁) : ℤ) : ℝ) + 1 := by
      rw [hneg]; push_cast; dsimp [l]; ring
    rw [heq] at hbound
    linarith

end MeasureTheory
