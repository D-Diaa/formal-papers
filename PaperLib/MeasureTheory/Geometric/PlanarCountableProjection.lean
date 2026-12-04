/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Planar Countable Orthogonal Projection Conjecture and Endpoint Bounds

Formulation of Tuomas Orponen's open countable planar orthogonal projection conjecture (`Prop`
predicate `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`), its basic conditional
consequence below $\min\{t, 1\}$, and the unconditional endpoint upper box-dimension verification
at $t = 2$ on $[0, 1]^2$, proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`: open conjecture asserting that
  for every countable subset $\Omega \subseteq S^1$ and every $t \in (0, 2)$, there exists
  $E \subseteq [0, 1]^2$ with $\dim_{\mathrm{H}}(E) = t$ such that
  $\overline{\dim}_{\mathrm{B}}(\pi_e(E)) = t / 2$ for every $e \in \Omega$.

## Main results

- `PaperLib.MeasureTheory.orponenCountableProjectionConjecture_def`,
  `PaperLib.MeasureTheory.orponenCountableProjectionConjecture_iff`,
  `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture.exists_subset`: definitional
  unfolding and eliminator API for `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`.
- `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture.iSup_upperBoxDim_lt_min_one`:
  conditional strict gap $\sup_{e \in \Omega} \overline{\dim}_{\mathrm{B}}(\pi_e(E)) < \min\{t, 1\}$
  for $t \in (0, 2)$.
- `PaperLib.MeasureTheory.upperBoxDim_innerSL_image_closedUnitCube_eq_one`: unconditional
  endpoint witness at $t = 2$ showing $\overline{\dim}_{\mathrm{B}}(\pi_e([0, 1]^2)) = 1$ for every
  $e \in S^1$.

## References

- Tuomas Orponen, *On the packing dimension and category of exceptional sets of orthogonal
  projections*, Ann. Mat. Pura Appl. (4) **193** (2014), no. 4, 1179–1194,
  `doi:10.1007/s10231-014-0401-y`.
- Tuomas Orponen, *Projections of planar sets in well-separated directions*, Adv. Math. **295**
  (2016), 312–340, `doi:10.1016/j.aim.2016.04.001`.
- J. D. Howroyd, *Box and packing dimensions of projections and dimension profiles*, Math. Proc.
  Cambridge Philos. Soc. **130** (2001), no. 1, 135–160, `doi:10.1017/s0305004100004849`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., John
  Wiley & Sons, 2003, `doi:10.1002/0470013850`.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, `ISBN 0-521-46576-1`,
  `doi:10.1017/CBO9780511623813`.
- Pertti Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Studies in Advanced
  Mathematics **150**, Cambridge University Press, 2015, `doi:10.1017/cbo9781316227619`.
-/

public section

open Metric Set
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Orponen's Countable Planar Projection Conjecture -/

section OpenConjecture

/-- **Orponen's Countable Planar Projection Conjecture**: for every countable subset
$\Omega \subseteq S^1$ of unit directions in $\mathbb{R}^2$ and every $t \in (0, 2)$, there exists
a subset $E \subseteq [0, 1]^2$ (`PaperLib.MeasureTheory.closedUnitCube 2`) with Hausdorff
dimension $\dim_{\mathrm{H}}(E) = t$ such that
$\overline{\dim}_{\mathrm{B}}(\pi_e(E)) = t / 2$ for every $e \in \Omega$, where
$\pi_e(x) = \langle e, x \rangle_{\mathbb{R}}$ (`innerSL ℝ e`). Restricting to
$E \subseteq [0, 1]^2$ is equivalent to allowing arbitrary bounded planar sets $E$, since uniform
affine rescaling preserves both $\dim_{\mathrm{H}}$ and $\overline{\dim}_{\mathrm{B}}$ of
orthogonal projections. -/
@[expose] def OrponenCountableProjectionConjecture : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
    Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
    Ω.Countable →
    ∀ t : ℝ, 0 < t → t < 2 →
      ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
        E ⊆ closedUnitCube 2 ∧
        dimH E = ENNReal.ofReal t ∧
        ∀ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E) = ENNReal.ofReal (t / 2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`. -/
lemma orponenCountableProjectionConjecture_def :
    OrponenCountableProjectionConjecture =
      (∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
        Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Ω.Countable →
        ∀ t : ℝ, 0 < t → t < 2 →
          ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
            E ⊆ closedUnitCube 2 ∧
            dimH E = ENNReal.ofReal t ∧
            ∀ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E) = ENNReal.ofReal (t / 2)) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`. -/
lemma orponenCountableProjectionConjecture_iff :
    OrponenCountableProjectionConjecture ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
        Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Ω.Countable →
        ∀ t : ℝ, 0 < t → t < 2 →
          ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
            E ⊆ closedUnitCube 2 ∧
            dimH E = ENNReal.ofReal t ∧
            ∀ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E) = ENNReal.ofReal (t / 2) :=
  Iff.rfl

/-- Eliminator for `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`: extracts a
witness subset $E \subseteq [0, 1]^2$ for any countable direction set $\Omega \subseteq S^1$ and
$t \in (0, 2)$. -/
theorem OrponenCountableProjectionConjecture.exists_subset
    (hConj : OrponenCountableProjectionConjecture)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩsub : Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hΩcnt : Ω.Countable)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      E ⊆ closedUnitCube 2 ∧
      dimH E = ENNReal.ofReal t ∧
      ∀ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E) = ENNReal.ofReal (t / 2) :=
  hConj Ω hΩsub hΩcnt t ht0 ht2

/-- Under `PaperLib.MeasureTheory.OrponenCountableProjectionConjecture`, for every countable
$\Omega \subseteq S^1$ and every $t \in (0, 2)$ there exists $E \subseteq [0, 1]^2$ with
$\dim_{\mathrm{H}}(E) = t$ and
$\sup_{e \in \Omega} \overline{\dim}_{\mathrm{B}}(\pi_e(E)) \le t / 2 < \min\{t, 1\}$. -/
theorem OrponenCountableProjectionConjecture.iSup_upperBoxDim_lt_min_one
    (hConj : OrponenCountableProjectionConjecture)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩsub : Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hΩcnt : Ω.Countable)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      E ⊆ closedUnitCube 2 ∧
      dimH E = ENNReal.ofReal t ∧
      (⨆ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E)) ≤ ENNReal.ofReal (t / 2) ∧
      (⨆ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E)) < ENNReal.ofReal (min t 1) := by
  obtain ⟨E, hE_cube, hE_dimH, hE_proj⟩ := hConj.exists_subset hΩsub hΩcnt ht0 ht2
  have hsup_le : (⨆ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E)) ≤ ENNReal.ofReal (t / 2) :=
    iSup₂_le fun e he ↦ (hE_proj e he).le
  have hhalf_lt : t / 2 < min t 1 := lt_min (by linarith) (by linarith)
  have hmin_pos : 0 < min t 1 := lt_min ht0 zero_lt_one
  have hsup_lt :
      (⨆ e ∈ Ω, Metric.upperBoxDim (innerSL ℝ e '' E)) < ENNReal.ofReal (min t 1) :=
    hsup_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hmin_pos).mpr hhalf_lt)
  exact ⟨E, hE_cube, hE_dimH, hsup_le, hsup_lt⟩

end OpenConjecture

/-! ### Unconditional Endpoint Verification at $t = 2$ -/

section EndpointVerification

private lemma innerSL_fin_two_apply (e x : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ e x = e 0 * x 0 + e 1 * x 1 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma max_sub_min_zero (r : ℝ) : max r 0 - min r 0 = |r| := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, min_eq_right hr, abs_of_nonneg hr, sub_zero]
  · rw [max_eq_right hr, min_eq_left hr, abs_of_nonpos hr, zero_sub]

private lemma unit_sphere_fin_two_interval_length_ge_one {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    1 ≤ (max (e 0) 0 + max (e 1) 0) - (min (e 0) 0 + min (e 1) 0) := by
  have hnorm_e : ‖e‖ = 1 := by simpa using he
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hnorm_e
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hlen_eq : (max (e 0) 0 + max (e 1) 0) - (min (e 0) 0 + min (e 1) 0) = |e 0| + |e 1| := by
    rw [show (max (e 0) 0 + max (e 1) 0) - (min (e 0) 0 + min (e 1) 0) =
      (max (e 0) 0 - min (e 0) 0) + (max (e 1) 0 - min (e 1) 0) by ring,
      max_sub_min_zero, max_sub_min_zero]
  have hsq_ge : 1 ≤ (|e 0| + |e 1|) ^ 2 := by
    have hnonneg : 0 ≤ 2 * |e 0| * |e 1| := by positivity
    calc
      (1 : ℝ) = e 0 ^ 2 + e 1 ^ 2 := hsq.symm
      _ = |e 0| ^ 2 + |e 1| ^ 2 := by rw [sq_abs, sq_abs]
      _ ≤ (|e 0| + |e 1|) ^ 2 := by linarith
  rw [hlen_eq]
  nlinarith [abs_nonneg (e 0), abs_nonneg (e 1)]

private lemma innerSL_image_closedUnitCube_two_eq_Icc {e : EuclideanSpace ℝ (Fin 2)}
    (hba : min (e 0) 0 + min (e 1) 0 < max (e 0) 0 + max (e 1) 0) :
    innerSL ℝ e '' closedUnitCube 2 =
      Set.Icc (min (e 0) 0 + min (e 1) 0) (max (e 0) 0 + max (e 1) 0) := by
  let a : ℝ := min (e 0) 0 + min (e 1) 0
  let b : ℝ := max (e 0) 0 + max (e 1) 0
  have hba_pos : 0 < b - a := sub_pos.mpr hba
  let xLo : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![if e 0 ≤ 0 then (1 : ℝ) else 0, if e 1 ≤ 0 then (1 : ℝ) else 0]
  let xHi : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![if 0 ≤ e 0 then (1 : ℝ) else 0, if 0 ≤ e 1 then (1 : ℝ) else 0]
  have hxLo_cube : xLo ∈ closedUnitCube 2 := fun i ↦ by
    fin_cases i <;> dsimp [xLo] <;> split_ifs <;> simp
  have hxHi_cube : xHi ∈ closedUnitCube 2 := fun i ↦ by
    fin_cases i <;> dsimp [xHi] <;> split_ifs <;> simp
  have hmin_if : ∀ r : ℝ, r * (if r ≤ 0 then (1 : ℝ) else 0) = min r 0 := fun r ↦ by
    split_ifs with h
    · rw [mul_one, min_eq_left h]
    · rw [mul_zero, min_eq_right (le_of_not_ge h)]
  have hmax_if : ∀ r : ℝ, r * (if 0 ≤ r then (1 : ℝ) else 0) = max r 0 := fun r ↦ by
    split_ifs with h
    · rw [mul_one, max_eq_left h]
    · rw [mul_zero, max_eq_right (le_of_not_ge h)]
  have hxLo_dot : innerSL ℝ e xLo = a := by
    rw [innerSL_fin_two_apply]
    dsimp only [a, xLo]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hmin_if, hmin_if]
  have hxHi_dot : innerSL ℝ e xHi = b := by
    rw [innerSL_fin_two_apply]
    dsimp only [b, xHi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hmax_if, hmax_if]
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [innerSL_fin_two_apply]
    have hbound : ∀ r u : ℝ, u ∈ Set.Icc 0 1 → min r 0 ≤ r * u ∧ r * u ≤ max r 0 :=
      fun r u hu ↦ by
        rcases le_total 0 r with hr | hr
        · rw [min_eq_right hr, max_eq_left hr]
          exact ⟨mul_nonneg hr hu.1, mul_le_of_le_one_right hr hu.2⟩
        · rw [min_eq_left hr, max_eq_right hr]
          exact ⟨by nlinarith [hu.1, hu.2], mul_nonpos_of_nonpos_of_nonneg hr hu.1⟩
    have hb0 := hbound (e 0) (x 0) (hx 0)
    have hb1 := hbound (e 1) (x 1) (hx 1)
    exact ⟨add_le_add hb0.1 hb1.1, add_le_add hb0.2 hb1.2⟩
  · rintro ⟨hya, hyb⟩
    let θ : ℝ := (y - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hya) hba_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hyb a)
    let x : EuclideanSpace ℝ (Fin 2) := (1 - θ) • xLo + θ • xHi
    have hx_cube : x ∈ closedUnitCube 2 := fun i ↦ by
      simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      have hlo := hxLo_cube i
      have hhi := hxHi_cube i
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hlo.1) (mul_nonneg hθ0 hhi.1), by
        nlinarith [hlo.2, hhi.2]⟩
    refine ⟨x, hx_cube, ?_⟩
    simp only [x, map_add, map_smul, smul_eq_mul, hxLo_dot, hxHi_dot]
    dsimp only [θ]
    field_simp [hba_pos.ne']
    ring

private lemma affine_image_Icc_zero_one {a b : ℝ} (hab : a < b) :
    (fun s : ℝ ↦ a + (b - a) * s) '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hya, hyb⟩
    refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) hba_pos.le,
      (div_le_one hba_pos).mpr (sub_le_sub_right hyb a)⟩, ?_⟩
    field_simp [hba_pos.ne']
    ring

private lemma biLipschitzOnWith_affine_Icc_zero_one {a b : ℝ} (hab : a < b) :
    BiLipschitzOnWith (Real.toNNReal (b - a)⁻¹) (Real.toNNReal (b - a))
      (fun s : ℝ ↦ a + (b - a) * s) (Set.Icc 0 1) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [biLipschitzOnWith_iff_dist]
  intro u _ v _
  simp only [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hba_pos.le),
    Real.coe_toNNReal _ hba_pos.le]
  rw [show a + (b - a) * u - (a + (b - a) * v) = (b - a) * (u - v) by ring, abs_mul,
    abs_of_pos hba_pos]
  exact ⟨le_of_eq (by rw [← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]), le_rfl⟩

/-- For every unit direction $e \in S^1$, the orthogonal projection $\pi_e([0, 1]^2)$ has upper
box-counting dimension $1 = 2 / 2$, illustrating that equality
$\overline{\dim}_{\mathrm{B}}(\pi_e(E)) = t / 2$ holds trivially at the endpoint $t = 2$. -/
theorem upperBoxDim_innerSL_image_closedUnitCube_eq_one
    {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.upperBoxDim (innerSL ℝ e '' closedUnitCube 2) = 1 := by
  -- Step 1: verify non-degeneracy of the projection interval `[a, b]`.
  let a : ℝ := min (e 0) 0 + min (e 1) 0
  let b : ℝ := max (e 0) 0 + max (e 1) 0
  have hba_ge_one : 1 ≤ b - a := unit_sphere_fin_two_interval_length_ge_one he
  have hab : a < b := sub_pos.mp (lt_of_lt_of_le zero_lt_one hba_ge_one)
  -- Step 2: identify `π_e([0, 1]^2)` with the compact interval `[a, b]`.
  have himg_eq : innerSL ℝ e '' closedUnitCube 2 = Set.Icc a b :=
    innerSL_image_closedUnitCube_two_eq_Icc hab
  -- Step 3: conclude via bi-Lipschitz invariance from `[0, 1]`.
  rw [himg_eq, ← affine_image_Icc_zero_one hab,
    (biLipschitzOnWith_affine_Icc_zero_one hab).upperBoxDim_image,
    Metric.upperBoxDim_Icc_zero_one]

end EndpointVerification

end PaperLib.MeasureTheory
