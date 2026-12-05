module

public import PaperLib.Dynamics.IteratedFunctionSystem.SignedSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Planar Diagonal Self-Affine Iterated Function Systems

This module develops the geometry, singular-value pressure, and box/Hausdorff dimension upper
bounds for planar diagonal self-affine iterated function systems on `EuclideanSpace ℝ (Fin 2)`
under standard Lean axioms.

Given contractions $0 < |\alpha_i|, |\beta_i| < 1$ and translations $(t_{x, i}, t_{y, i}) \in
\mathbb{R}^2$, the diagonal affine branches $f_i(x, y) = (\alpha_i x + t_{x, i}, \beta_i y +
t_{y, i})$ decouple coordinatewise into signed 1D affine similarities (`Dynamics.affineSimIFS`).
We establish coordinate calculus, symbolic coding, Hutchinson attractor uniqueness, horizontal
slices, Bernoulli self-affine measures, and the Falconer--Miao upper bound
$\dim_{\mathrm{H}}(\Lambda) \le \overline{\dim}_{\mathrm{B}}(\Lambda) \le
\dim_{\mathrm{Aff}}(\alpha, \beta)$.

## Main declarations

- `Dynamics.euclid2`, `Dynamics.euclid2Equiv`, `Dynamics.diagAffineIFS`,
  `Dynamics.lipschitzWith_diagAffineIFS`, `Dynamics.diagAffineCodingMap`,
  `Dynamics.diagAffineAttractor`, `Dynamics.horizontalSlice`,
  `Dynamics.bernoulliDiagSelfAffineMeasure`.
- `Dynamics.diagAffinityPressure`, `Dynamics.diagAffinityDim`,
  `Dynamics.existsUnique_diagAffinityPressure_eq_one`,
  `Dynamics.upperBoxDim_diagAffineAttractor_le_diagAffinityDim`,
  `Dynamics.dimH_diagAffineAttractor_le_diagAffinityDim`, `Dynamics.diagAffinityDim_quadrantIFS`.
-/

@[expose] public section

namespace Dynamics

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Planar Coordinates, Diagonal Affine IFS, Attractor, Slices, and Measures -/

section PlanarIFS

variable {ι : Type*}

/-- Explicit constructor for a point $(x, y)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

lemma euclid2_def (x y : ℝ) : euclid2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem euclid2_zero (x y : ℝ) : euclid2 x y 0 = x := rfl

@[simp, grind =] theorem euclid2_one (x y : ℝ) : euclid2 x y 1 = y := rfl

@[simp, grind =] theorem euclid2_eta (z : EuclideanSpace ℝ (Fin 2)) :
    euclid2 (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euclid2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    euclid2 x₁ y₁ = euclid2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

@[simp] theorem euclid2_zero_zero : euclid2 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp] theorem euclid2_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 (x₁ + x₂) (y₁ + y₂) = euclid2 x₁ y₁ + euclid2 x₂ y₂ := by ext i; fin_cases i <;> rfl

@[simp] theorem euclid2_smul (c x y : ℝ) : euclid2 (c * x) (c * y) = c • euclid2 x y := by
  ext i; fin_cases i <;> rfl

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
noncomputable def euclid2Equiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  { toFun := fun z ↦ (z 0, z 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := fun p ↦ euclid2 p.1 p.2, left_inv := euclid2_eta, right_inv := fun _ ↦ rfl,
    continuous_toFun := by fun_prop,
    continuous_invFun := by
      let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ p.1 • euclid2 1 0 + p.2 • euclid2 0 1
      have hf : f = fun p ↦ euclid2 p.1 p.2 := funext fun p ↦ by ext i; fin_cases i <;> simp [f]
      rw [← hf]; fun_prop }

@[simp, grind =] theorem euclid2Equiv_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclid2Equiv z = (z 0, z 1) := rfl

@[simp, grind =] theorem euclid2Equiv_symm_apply (p : ℝ × ℝ) :
    euclid2Equiv.symm p = euclid2 p.1 p.2 := rfl

theorem biLipschitzWith_euclid2Equiv : ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ euclid2Equiv :=
  ⟨_, _, biLipschitzWith_iff.mpr
    ⟨euclid2Equiv.antilipschitzWith, euclid2Equiv.toContinuousLinearMap.lipschitzWith⟩⟩

theorem continuous_euclid2 : Continuous fun p : ℝ × ℝ ↦ euclid2 p.1 p.2 :=
  euclid2Equiv.symm.continuous

private lemma norm_euclid2_sq (x y : ℝ) : ‖euclid2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_euclid2_le_add_abs (x y : ℝ) : ‖euclid2 x y‖ ≤ |x| + |y| := by
  have hsq : ‖euclid2 x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [norm_euclid2_sq]; nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
  nlinarith [norm_nonneg (euclid2 x y), abs_nonneg x, abs_nonneg y]

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_sub_coord_le_dist (z w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i - w i| ≤ dist z w := by rw [dist_eq_norm]; exact abs_coord_le_norm (z - w) i

theorem isometry_euclid2_left (y : ℝ) : Isometry fun x : ℝ ↦ euclid2 x y := by
  refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
  have hsub : euclid2 x₁ y - euclid2 x₂ y = euclid2 (x₁ - x₂) 0 := by ext i; fin_cases i <;> simp
  rw [dist_eq_norm, hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Planar diagonal affine iterated function system
$f_i(z_0, z_1) = (\alpha_i z_0 + t_{x, i}, \beta_i z_1 + t_{y, i})$ on `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def diagAffineIFS (α β tx ty : ι → ℝ) (i : ι) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := euclid2 (α i * z 0 + tx i) (β i * z 1 + ty i)

lemma diagAffineIFS_def (α β tx ty : ι → ℝ) :
    diagAffineIFS α β tx ty = fun i z ↦ euclid2 (α i * z 0 + tx i) (β i * z 1 + ty i) := rfl

theorem diagAffineIFS_apply (α β tx ty : ι → ℝ) (i : ι) (z : EuclideanSpace ℝ (Fin 2)) :
    diagAffineIFS α β tx ty i z = euclid2 (α i * z 0 + tx i) (β i * z 1 + ty i) := rfl

@[simp, grind =] theorem diagAffineIFS_apply_zero (α β tx ty : ι → ℝ) (i : ι)
    (z : EuclideanSpace ℝ (Fin 2)) : diagAffineIFS α β tx ty i z 0 = α i * z 0 + tx i := rfl

@[simp, grind =] theorem diagAffineIFS_apply_one (α β tx ty : ι → ℝ) (i : ι)
    (z : EuclideanSpace ℝ (Fin 2)) : diagAffineIFS α β tx ty i z 1 = β i * z 1 + ty i := rfl

theorem diagAffineIFS_zero_eq_affineSimIFS (α β tx ty : ι → ℝ) (i : ι)
    (z : EuclideanSpace ℝ (Fin 2)) :
    diagAffineIFS α β tx ty i z 0 = affineSimIFS α tx i (z 0) := by simp [affineSimIFS_apply]

theorem diagAffineIFS_one_eq_affineSimIFS (α β tx ty : ι → ℝ) (i : ι)
    (z : EuclideanSpace ℝ (Fin 2)) :
    diagAffineIFS α β tx ty i z 1 = affineSimIFS β ty i (z 1) := by simp [affineSimIFS_apply]

theorem diagAffineIFS_eq_euclid2_affineSimIFS (α β tx ty : ι → ℝ) (i : ι)
    (z : EuclideanSpace ℝ (Fin 2)) : diagAffineIFS α β tx ty i z =
      euclid2 (affineSimIFS α tx i (z 0)) (affineSimIFS β ty i (z 1)) := by
  simp [diagAffineIFS_apply, affineSimIFS_apply]

theorem wordMap_diagAffineIFS (α β tx ty : ι → ℝ) (w : Word ι) (z : EuclideanSpace ℝ (Fin 2)) :
    wordMap (diagAffineIFS α β tx ty) w z =
      euclid2 (wordMap (affineSimIFS α tx) w (z 0)) (wordMap (affineSimIFS β ty) w (z 1)) := by
  induction w with
  | nil => simp
  | cons i u ih => simp [wordMap_cons, ih, diagAffineIFS_eq_euclid2_affineSimIFS]

@[simp, grind =] theorem wordMap_diagAffineIFS_zero (α β tx ty : ι → ℝ) (w : Word ι)
    (z : EuclideanSpace ℝ (Fin 2)) :
    wordMap (diagAffineIFS α β tx ty) w z 0 = wordMap (affineSimIFS α tx) w (z 0) := by
  rw [wordMap_diagAffineIFS, euclid2_zero]

@[simp, grind =] theorem wordMap_diagAffineIFS_one (α β tx ty : ι → ℝ) (w : Word ι)
    (z : EuclideanSpace ℝ (Fin 2)) :
    wordMap (diagAffineIFS α β tx ty) w z 1 = wordMap (affineSimIFS β ty) w (z 1) := by
  rw [wordMap_diagAffineIFS, euclid2_one]

/-- Each branch of `Dynamics.diagAffineIFS` is Lipschitz with constant `max |α i| |β i|`. -/
theorem lipschitzWith_diagAffineIFS (α β tx ty : ι → ℝ) (i : ι) :
    LipschitzWith (Real.toNNReal (max |α i| |β i|)) (diagAffineIFS α β tx ty i) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  set M : ℝ := max |α i| |β i|; have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
  have h1 : ‖diagAffineIFS α β tx ty i z - diagAffineIFS α β tx ty i w‖ ^ 2 =
      (α i * (z 0 - w 0)) ^ 2 + (β i * (z 1 - w 1)) ^ 2 := by
    rw [show diagAffineIFS α β tx ty i z - diagAffineIFS α β tx ty i w =
      euclid2 (α i * (z 0 - w 0)) (β i * (z 1 - w 1)) by ext j; fin_cases j <;> simp <;> ring,
      norm_euclid2_sq]
  have h2 : (M * ‖z - w‖) ^ 2 = M ^ 2 * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) := by
    rw [mul_pow, show z - w = euclid2 (z 0 - w 0) (z 1 - w 1) by ext j; fin_cases j <;> simp,
      norm_euclid2_sq]
  have hsq : ‖diagAffineIFS α β tx ty i z - diagAffineIFS α β tx ty i w‖ ^ 2 ≤
      (M * ‖z - w‖) ^ 2 := by
    rw [h1, h2, mul_add, mul_pow, mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact le_max_left _ _)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact le_max_right _ _)) (sq_nonneg _))
  nlinarith [norm_nonneg (diagAffineIFS α β tx ty i z - diagAffineIFS α β tx ty i w),
    mul_nonneg hM0 (norm_nonneg (z - w))]

theorem isHyperbolicIFSWith_diagAffineIFS [Fintype ι] {α β tx ty : ι → ℝ}
    (hα1 : ∀ i, |α i| < 1) (hβ1 : ∀ i, |β i| < 1) :
    IsHyperbolicIFSWith (Finset.univ.sup fun i ↦ Real.toNNReal (max |α i| |β i|))
      (diagAffineIFS α β tx ty) :=
  ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦
    Real.toNNReal_lt_one.mpr (max_lt (hα1 i) (hβ1 i)), fun i ↦
      (lipschitzWith_diagAffineIFS α β tx ty i).weaken <|
        Finset.le_sup (f := fun j ↦ Real.toNNReal (max |α j| |β j|)) (Finset.mem_univ i)⟩

/-- Symbolic coding map $\Pi(\omega) = (\pi_{\alpha, t_x}(\omega), \pi_{\beta, t_y}(\omega))$ for
a planar diagonal affine IFS. -/
noncomputable def diagAffineCodingMap (α β tx ty : ι → ℝ) (ω : ℕ → ι) :
    EuclideanSpace ℝ (Fin 2) := euclid2 (affineSimCodingMap α tx ω) (affineSimCodingMap β ty ω)

lemma diagAffineCodingMap_def (α β tx ty : ι → ℝ) (ω : ℕ → ι) :
    diagAffineCodingMap α β tx ty ω =
      euclid2 (affineSimCodingMap α tx ω) (affineSimCodingMap β ty ω) := rfl

@[simp, grind =] theorem diagAffineCodingMap_zero (α β tx ty : ι → ℝ) (ω : ℕ → ι) :
    diagAffineCodingMap α β tx ty ω 0 = affineSimCodingMap α tx ω := rfl

@[simp, grind =] theorem diagAffineCodingMap_one (α β tx ty : ι → ℝ) (ω : ℕ → ι) :
    diagAffineCodingMap α β tx ty ω 1 = affineSimCodingMap β ty ω := rfl

theorem tendsto_wordMap_zero_diagAffineCodingMap [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap (diagAffineIFS α β tx ty) (seqRestrict ω n) 0)
      atTop (𝓝 (diagAffineCodingMap α β tx ty ω)) := by
  simpa [Function.comp_def, wordMap_diagAffineIFS, diagAffineCodingMap_def] using
    (continuous_euclid2.tendsto _).comp <|
      (tendsto_wordMap_zero_affineSimCodingMap_abs (t := tx) hα0 hα1 ω).prodMk_nhds
        (tendsto_wordMap_zero_affineSimCodingMap_abs (t := ty) hβ0 hβ1 ω)

theorem diagAffineCodingMap_seqPrepend [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) (i : ι) (ω : ℕ → ι) :
    diagAffineCodingMap α β tx ty (seqPrepend i ω) =
      diagAffineIFS α β tx ty i (diagAffineCodingMap α β tx ty ω) := by
  ext j; fin_cases j
  · simpa [diagAffineIFS_zero_eq_affineSimIFS] using affineSimCodingMap_seqPrepend_abs hα0 hα1 i ω
  · simpa [diagAffineIFS_one_eq_affineSimIFS] using affineSimCodingMap_seqPrepend_abs hβ0 hβ1 i ω

theorem diagAffineCodingMap_seqAppendWord [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) (w : Word ι) (ω : ℕ → ι) :
    diagAffineCodingMap α β tx ty (seqAppendWord w ω) =
      wordMap (diagAffineIFS α β tx ty) w (diagAffineCodingMap α β tx ty ω) := by
  ext j; fin_cases j
  · simpa using affineSimCodingMap_seqAppendWord_abs hα0 hα1 w ω
  · simpa using affineSimCodingMap_seqAppendWord_abs hβ0 hβ1 w ω

theorem continuous_diagAffineCodingMap [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {α β tx ty : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) : Continuous (diagAffineCodingMap α β tx ty) :=
  continuous_euclid2.comp <| (continuous_affineSimCodingMap_abs hα0 hα1).prodMk
    (continuous_affineSimCodingMap_abs hβ0 hβ1)

theorem measurable_diagAffineCodingMap [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α β tx ty : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) : Measurable (diagAffineCodingMap α β tx ty) :=
  continuous_euclid2.measurable.comp <| (measurable_affineSimCodingMap_abs hα0 hα1).prodMk
    (measurable_affineSimCodingMap_abs hβ0 hβ1)

/-- Attractor $\Lambda = \mathrm{range}(\Pi)$ of a planar diagonal affine IFS. -/
noncomputable def diagAffineAttractor (α β tx ty : ι → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (diagAffineCodingMap α β tx ty)

lemma diagAffineAttractor_def (α β tx ty : ι → ℝ) :
    diagAffineAttractor α β tx ty = Set.range (diagAffineCodingMap α β tx ty) := rfl

@[simp, grind =] theorem mem_diagAffineAttractor_iff {α β tx ty : ι → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ diagAffineAttractor α β tx ty ↔ ∃ ω : ℕ → ι, diagAffineCodingMap α β tx ty ω = z := Iff.rfl

theorem isCompact_diagAffineAttractor [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    IsCompact (diagAffineAttractor α β tx ty) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  exact isCompact_range (continuous_diagAffineCodingMap hα0 hα1 hβ0 hβ1)

theorem diagAffineAttractor_nonempty [Nonempty ι] (α β tx ty : ι → ℝ) :
    (diagAffineAttractor α β tx ty).Nonempty := Set.range_nonempty _

theorem iUnion_image_diagAffineAttractor [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    (⋃ i : ι, diagAffineIFS α β tx ty i '' diagAffineAttractor α β tx ty) =
      diagAffineAttractor α β tx ty := by
  ext z; simp only [mem_iUnion, mem_image, mem_diagAffineAttractor_iff]
  refine ⟨?_, fun ⟨ω, hω⟩ ↦ ⟨ω 0, _, ⟨seqShift ω, rfl⟩, ?_⟩⟩
  · rintro ⟨i, _, ⟨ω, rfl⟩, rfl⟩
    exact ⟨seqPrepend i ω, diagAffineCodingMap_seqPrepend hα0 hα1 hβ0 hβ1 i ω⟩
  · rw [← diagAffineCodingMap_seqPrepend hα0 hα1 hβ0 hβ1 (ω 0) (seqShift ω),
      seqPrepend_zero_seqShift, hω]

theorem eq_diagAffineAttractor_iff [Finite ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} : K = diagAffineAttractor α β tx ty ↔
      IsCompact K ∧ K.Nonempty ∧ (⋃ i : ι, diagAffineIFS α β tx ty i '' K) = K := by
  refine ⟨fun h ↦ h ▸ ⟨isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1,
    diagAffineAttractor_nonempty α β tx ty, iUnion_image_diagAffineAttractor hα0 hα1 hβ0 hβ1⟩,
    fun ⟨hK, hne, hU⟩ ↦ ?_⟩
  cases nonempty_fintype ι
  have hhyp := (isHyperbolicIFSWith_diagAffineIFS (tx := tx) (ty := ty) hα1 hβ1).isHyperbolicIFS
  let B₁ : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) := ⟨⟨K, hK⟩, hne⟩
  let B₂ : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨diagAffineAttractor α β tx ty, isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1⟩,
      diagAffineAttractor_nonempty α β tx ty⟩
  exact congrArg (fun C : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) ↦
    (C : Set (EuclideanSpace ℝ (Fin 2)))) ((eq_attractor_of_iUnion_image_eq (B := B₁) hhyp hU).trans
      (eq_attractor_of_iUnion_image_eq (B := B₂) hhyp
        (iUnion_image_diagAffineAttractor hα0 hα1 hβ0 hβ1)).symm)

theorem diagAffineAttractor_subset_of_mapsTo [Finite ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsClosed S) (hne : S.Nonempty)
    (hmap : ∀ i, Set.MapsTo (diagAffineIFS α β tx ty i) S S) :
    diagAffineAttractor α β tx ty ⊆ S := by
  cases nonempty_fintype ι
  have hhyp := (isHyperbolicIFSWith_diagAffineIFS (tx := tx) (ty := ty) hα1 hβ1).isHyperbolicIFS
  let B : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨diagAffineAttractor α β tx ty, isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1⟩,
      diagAffineAttractor_nonempty α β tx ty⟩
  have hsub := attractor_subset_of_mapsTo hhyp hS hne hmap
  rwa [← eq_attractor_of_iUnion_image_eq (B := B) hhyp
    (iUnion_image_diagAffineAttractor hα0 hα1 hβ0 hβ1)] at hsub

theorem image_proj_zero_diagAffineAttractor (α β tx ty : ι → ℝ) :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' diagAffineAttractor α β tx ty =
      Set.range (affineSimCodingMap α tx) := by ext x; simp [diagAffineAttractor_def]

theorem image_proj_one_diagAffineAttractor (α β tx ty : ι → ℝ) :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) '' diagAffineAttractor α β tx ty =
      Set.range (affineSimCodingMap β ty) := by ext y; simp [diagAffineAttractor_def]

/-- Horizontal slice $\Lambda_y = \{x \in \mathbb{R} : (x, y) \in \Lambda\}$ of a planar set. -/
def horizontalSlice (Λ : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ) : Set ℝ :=
  {x : ℝ | euclid2 x y ∈ Λ}

lemma horizontalSlice_def (Λ : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ) :
    horizontalSlice Λ y = {x : ℝ | euclid2 x y ∈ Λ} := rfl

@[simp, grind =] theorem mem_horizontalSlice_iff {Λ : Set (EuclideanSpace ℝ (Fin 2))} {x y : ℝ} :
    x ∈ horizontalSlice Λ y ↔ euclid2 x y ∈ Λ := Iff.rfl

theorem image_euclid2_horizontalSlice (Λ : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ) :
    (fun x : ℝ ↦ euclid2 x y) '' horizontalSlice Λ y = {z ∈ Λ | z 1 = y} := by
  ext z; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨hx, euclid2_one x y⟩, fun ⟨hzΛ, hzy⟩ ↦ ⟨z 0, ?_, ?_⟩⟩
  · rw [mem_horizontalSlice_iff, ← hzy, euclid2_eta]; exact hzΛ
  · dsimp only; rw [← hzy, euclid2_eta]

theorem dimH_fiber_eq_dimH_horizontalSlice (Λ : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ) :
    dimH {z ∈ Λ | z 1 = y} = dimH (horizontalSlice Λ y) := by
  rw [← image_euclid2_horizontalSlice, (isometry_euclid2_left y).dimH_image]

/-- Bernoulli self-affine measure $\mu = \Pi_*(\mathbb{P}_p)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bernoulliDiagSelfAffineMeasure [Fintype ι] [MeasurableSpace ι]
    (α β tx ty p : ι → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (bernoulliSymMeasure p).map (diagAffineCodingMap α β tx ty)

lemma bernoulliDiagSelfAffineMeasure_def [Fintype ι] [MeasurableSpace ι] (α β tx ty p : ι → ℝ) :
    bernoulliDiagSelfAffineMeasure α β tx ty p =
      (bernoulliSymMeasure p).map (diagAffineCodingMap α β tx ty) := rfl

private lemma isFiniteMeasure_infinitePi_of_prob {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (ν : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (ν n)] :
    IsFiniteMeasure (Measure.infinitePi ν) := inferInstance

/-- `bernoulliDiagSelfAffineMeasure` is unconditionally a finite Borel measure on the plane. -/
instance instIsFiniteMeasureBernoulliDiagSelfAffineMeasure [Fintype ι] [MeasurableSpace ι]
    (α β tx ty p : ι → ℝ) : IsFiniteMeasure (bernoulliDiagSelfAffineMeasure α β tx ty p) := by
  classical
  let ν : ℕ → Measure ι := fun _ ↦ ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsFiniteMeasure (Measure.infinitePi ν) := by
    by_cases hprob : ∀ n, IsProbabilityMeasure (ν n)
    · exact @isFiniteMeasure_infinitePi_of_prob _ _ ν hprob
    · rw [Measure.infinitePi]; split_ifs; infer_instance
  rw [bernoulliDiagSelfAffineMeasure_def, bernoulliSymMeasure_def]; infer_instance

theorem isProbabilityMeasure_bernoulliDiagSelfAffineMeasure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliDiagSelfAffineMeasure α β tx ty p) := by
  constructor; rw [bernoulliDiagSelfAffineMeasure_def,
    Measure.map_apply (measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1) MeasurableSet.univ,
    preimage_univ]
  simpa using bernoulliSymMeasure_wordCylinder hp0 hp1 ([] : Word ι)

theorem bernoulliDiagSelfAffineMeasure_support [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    bernoulliDiagSelfAffineMeasure α β tx ty p (diagAffineAttractor α β tx ty)ᶜ = 0 := by
  rw [bernoulliDiagSelfAffineMeasure_def,
    Measure.map_apply (measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1)
      (isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1).isClosed.measurableSet.compl,
    diagAffineAttractor_def, preimage_compl, preimage_range, compl_univ, measure_empty]

theorem map_proj_zero_bernoulliDiagSelfAffineMeasure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    (bernoulliDiagSelfAffineMeasure α β tx ty p).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = bernoulliSelfSimilarMeasure α tx p := by
  have hm0 : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  rw [bernoulliDiagSelfAffineMeasure_def,
    Measure.map_map hm0 (measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1),
    bernoulliSelfSimilarMeasure_def]; rfl

theorem map_proj_one_bernoulliDiagSelfAffineMeasure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    (bernoulliDiagSelfAffineMeasure α β tx ty p).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = bernoulliSelfSimilarMeasure β ty p := by
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  rw [bernoulliDiagSelfAffineMeasure_def,
    Measure.map_map hm1 (measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1),
    bernoulliSelfSimilarMeasure_def]; rfl
end PlanarIFS

section CutWords
variable {ι : Type*}
private lemma wordMap_append_singleton {X : Type*} (f : ι → X → X) (w : Word ι) (i : ι) (x : X) :
    wordMap f (w ++ [i]) x = wordMap f w (f i x) := by
  induction w with
  | nil => simp [wordMap_cons]
  | cons a u ih => rw [List.cons_append, wordMap_cons, wordMap_cons]; exact congrArg (f a) ih

private lemma wordProd_append_singleton (r : ι → ℝ) (w : Word ι) (i : ι) :
    wordProd r (w ++ [i]) = wordProd r w * r i := by
  induction w with | nil => simp | cons _ _ ih => simp [wordProd_cons, ih, mul_assoc]

private lemma abs_wordProd_eq (r : ι → ℝ) (w : Word ι) :
    |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with | nil => simp | cons _ _ ih => rw [wordProd_cons, wordProd_cons, abs_mul, ih]

private lemma abs_wordProd_pos {r : ι → ℝ} (hr : ∀ i, 0 < |r i|) (w : Word ι) :
    0 < |wordProd r w| := by
  rw [abs_wordProd_eq]; induction w with | nil => simp | cons i _ ih => exact mul_pos (hr i) ih

private lemma abs_wordProd_le_pow {r : ι → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : ∀ i, |r i| ≤ q) :
    ∀ w : Word ι, |wordProd r w| ≤ q ^ w.length
  | [] => by simp
  | i :: u => by
    rw [wordProd_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hr i) (abs_wordProd_le_pow hq hr u) (abs_nonneg _) hq

private lemma wordProd_rpow_eq {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (s : ℝ) (w : Word ι) :
    (wordProd a w) ^ s = wordProd (fun i ↦ (a i) ^ s) w := by
  induction w with | nil => simp | cons i u ih =>
    have hu : 0 ≤ wordProd a u := by
      clear ih; induction u with | nil => simp | cons j _ ihv => exact mul_nonneg (ha j) ihv
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (ha i) hu, ih]

private lemma wordProd_mul_eq (a b : ι → ℝ) (w : Word ι) :
    wordProd a w * wordProd b w = wordProd (fun i ↦ a i * b i) w := by
  induction w with | nil => simp | cons _ _ ih => simp only [wordProd_cons, ← ih]; ring

private noncomputable def cutWords [Fintype ι] (P : Word ι → Bool) : ℕ → Finset (Word ι)
  | 0 => {[]}
  | n + 1 => by
      classical
      exact (cutWords P n).biUnion fun w ↦ if P w then {w} else Finset.univ.image fun i ↦ w ++ [i]

private lemma subset_iUnion_cutWords {X : Type*} [Fintype ι] (P : Word ι → Bool)
    {f : ι → X → X} {K : Set X} (hK : (⋃ i : ι, f i '' K) = K) :
    ∀ n : ℕ, K ⊆ ⋃ w ∈ cutWords P n, wordMap f w '' K
  | 0 => fun x hx ↦ by simp [cutWords, hx]
  | n + 1 => fun x hx ↦ by
      classical
      rcases mem_iUnion₂.mp (subset_iUnion_cutWords P hK n hx) with ⟨w, hw, y, hyK, rfl⟩
      simp only [cutWords, mem_iUnion, exists_prop]; by_cases hPw : P w = true
      · exact ⟨w, Finset.mem_biUnion.mpr ⟨w, hw, by simp [hPw]⟩, mem_image_of_mem _ hyK⟩
      · rcases mem_iUnion.mp (hK.symm ▸ hyK) with ⟨i, z, hzK, rfl⟩
        exact ⟨w ++ [i], Finset.mem_biUnion.mpr ⟨w, hw, by simp [hPw]⟩,
          z, hzK, wordMap_append_singleton f w i z⟩

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → Finset β) {h : β → ℝ} (hh : ∀ b, 0 ≤ h b) :
    ∑ b ∈ s.biUnion g, h b ≤ ∑ a ∈ s, ∑ b ∈ g a, h b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      linarith [Finset.sum_union_inter (s₁ := g a) (s₂ := u.biUnion g) (f := h),
        Finset.sum_nonneg (s := g a ∩ u.biUnion g) fun b _ ↦ hh b]

private lemma sum_wordProd_cutWords_le_one [Fintype ι] (P : Word ι → Bool)
    {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i : ι, c i ≤ 1) :
    ∀ n : ℕ, ∑ w ∈ cutWords P n, wordProd c w ≤ 1
  | 0 => by simp [cutWords]
  | n + 1 => by
      classical
      have hwc : ∀ w : Word ι, 0 ≤ wordProd c w := fun w ↦ by
        induction w with | nil => simp | cons i _ ih => exact mul_nonneg (hc0 i) ih
      let step : Word ι → Finset (Word ι) :=
        fun w ↦ if P w then {w} else Finset.univ.image fun i ↦ w ++ [i]
      change ∑ w ∈ (cutWords P n).biUnion step, wordProd c w ≤ 1
      refine (finset_sum_biUnion_le_of_nonneg (cutWords P n) step hwc).trans
        ((Finset.sum_le_sum fun w _ ↦ ?_).trans (sum_wordProd_cutWords_le_one P hc0 hc1 n))
      dsimp [step]; split_ifs with hPw
      · simp
      · rw [Finset.sum_image fun _ _ _ _ hij ↦ by simpa using List.append_cancel_left hij]
        simp_rw [wordProd_append_singleton, ← Finset.mul_sum]
        exact mul_le_of_le_one_right (hwc w) hc1

private lemma cutWords_scale_bounds [Fintype ι] {Φ : Word ι → ℝ} {q_min q_max δ : ℝ}
    (hq0 : 0 < q_min) (hΦ0 : Φ [] = 1)
    (hΦ_step : ∀ (w : Word ι) (i : ι), q_min * Φ w ≤ Φ (w ++ [i]))
    (hΦ_len : ∀ w : Word ι, Φ w ≤ q_max ^ w.length) (hδ1 : δ < 1) {N : ℕ} (hN : q_max ^ N ≤ δ) :
    ∀ w ∈ cutWords (fun v ↦ decide (Φ v ≤ δ)) N, δ * q_min < Φ w ∧ Φ w ≤ δ := by
  classical
  set P : Word ι → Bool := fun v ↦ decide (Φ v ≤ δ)
  have hinv : ∀ n : ℕ, ∀ w ∈ cutWords P n,
      (δ * q_min < Φ w ∧ Φ w ≤ δ) ∨ (δ < Φ w ∧ w.length = n) := fun n ↦ by
    induction n with
    | zero => intro w hw; simp only [cutWords, Finset.mem_singleton] at hw; subst hw
              exact Or.inr ⟨hΦ0 ▸ hδ1, rfl⟩
    | succ n ih =>
        intro u hu; simp only [cutWords, Finset.mem_biUnion] at hu; rcases hu with ⟨w, hw, hstep⟩
        by_cases hPw : Φ w ≤ δ
        · simp only [P, decide_eq_true_eq.mpr hPw, ↓reduceIte, Finset.mem_singleton] at hstep
          subst hstep; exact (ih u hw).elim Or.inl fun h2 ↦ (not_lt_of_ge hPw h2.1).elim
        · simp only [P, decide_eq_false hPw, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
            Finset.mem_univ, true_and] at hstep
          rcases hstep with ⟨i, rfl⟩
          refine (ih w hw).elim (fun h1 ↦ (hPw h1.2).elim) fun h2 ↦ ?_
          by_cases hle : Φ (w ++ [i]) ≤ δ
          · exact Or.inl ⟨by nlinarith [h2.1, hΦ_step w i], hle⟩
          · exact Or.inr ⟨lt_of_not_ge hle, by simp [h2.2]⟩
  exact fun w hw ↦
    (hinv N w hw).elim id fun ⟨_, hlen⟩ ↦ by linarith [(hΦ_len w).trans (hlen ▸ hN)]
end CutWords

/-! ### Diagonal Affinity Pressure, Affinity Dimension, and the Falconer--Miao Upper Bound -/
section AffinityDimension
variable {ι : Type*}

/-- Diagonal singular-value pressure $P(\alpha, \beta; s)$ of a planar diagonal affine IFS. -/
noncomputable def diagAffinityPressure [Fintype ι] (α β : ι → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then max (∑ i : ι, |α i| ^ s) (∑ i : ι, |β i| ^ s)
  else if s < 2 then max (∑ i : ι, |α i| * |β i| ^ (s - 1)) (∑ i : ι, |β i| * |α i| ^ (s - 1))
  else ∑ i : ι, (|α i| * |β i|) ^ (s / 2)

lemma diagAffinityPressure_def [Fintype ι] (α β : ι → ℝ) (s : ℝ) : diagAffinityPressure α β s =
    if s ≤ 1 then max (∑ i : ι, |α i| ^ s) (∑ i : ι, |β i| ^ s)
    else if s < 2 then max (∑ i : ι, |α i| * |β i| ^ (s - 1)) (∑ i : ι, |β i| * |α i| ^ (s - 1))
    else ∑ i : ι, (|α i| * |β i|) ^ (s / 2) := rfl

theorem diagAffinityPressure_of_le_one [Fintype ι] (α β : ι → ℝ) {s : ℝ} (hs : s ≤ 1) :
    diagAffinityPressure α β s = max (∑ i : ι, |α i| ^ s) (∑ i : ι, |β i| ^ s) := by
  rw [diagAffinityPressure_def, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

theorem diagAffinityPressure_of_mem_Icc [Fintype ι] (α β : ι → ℝ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) : diagAffinityPressure α β s =
      max (∑ i : ι, |α i| * |β i| ^ (s - 1)) (∑ i : ι, |β i| * |α i| ^ (s - 1)) := by
  rw [diagAffinityPressure_def]; rcases eq_or_lt_of_le hs1 with rfl | h1lt
  · simp [sub_self]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h1lt hle).elim]
    rcases eq_or_lt_of_le hs2 with rfl | hlt2
    · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (2 : ℝ) h).elim]
      have hc : (∑ i : ι, |β i| * |α i|) = ∑ i : ι, |α i| * |β i| :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hr : (∑ i : ι, (|α i| * |β i|) ^ ((2 : ℝ) / 2)) = ∑ i : ι, |α i| * |β i| :=
        Finset.sum_congr rfl fun _ _ ↦ by norm_num
      norm_num [hc, hr]
    · exact ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim

theorem diagAffinityPressure_of_two_le [Fintype ι] (α β : ι → ℝ) {s : ℝ} (hs : 2 ≤ s) :
    diagAffinityPressure α β s = ∑ i : ι, (|α i| * |β i|) ^ (s / 2) := by
  rw [diagAffinityPressure_def,
    ite_eq_right_iff.mpr fun h1 ↦ ((by linarith : ¬ s ≤ 1) h1).elim,
    ite_eq_right_iff.mpr fun h2 ↦ ((not_lt_of_ge hs) h2).elim]

@[simp] theorem diagAffinityPressure_zero [Fintype ι] (α β : ι → ℝ) :
    diagAffinityPressure α β 0 = (Fintype.card ι : ℝ) := by
  rw [diagAffinityPressure_of_le_one α β zero_le_one]; simp

private lemma strictAnti_max {f g : ℝ → ℝ} (hf : StrictAnti f) (hg : StrictAnti g) :
    StrictAnti fun s ↦ max (f s) (g s) := fun _ _ hxy ↦
  max_lt ((hf hxy).trans_le (le_max_left _ _)) ((hg hxy).trans_le (le_max_right _ _))

private lemma strictAnti_sum_rpow [Fintype ι] [Nonempty ι] {c a : ι → ℝ} (hc : ∀ i, 0 < c i)
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) {L : ℝ → ℝ} (hL : StrictMono L) :
    StrictAnti fun s ↦ ∑ i : ι, c i * (a i) ^ (L s) :=
  fun _ _ hxy ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt (ha0 i) (ha1 i) (hL hxy)) (hc i)

theorem continuous_diagAffinityPressure [Fintype ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hβ0 : ∀ i, 0 < |β i|) : Continuous (diagAffinityPressure α β) := by
  let f₁ : ℝ → ℝ := fun s ↦ max (∑ i : ι, |α i| ^ s) (∑ i : ι, |β i| ^ s)
  let f₂ : ℝ → ℝ := fun s ↦
    max (∑ i : ι, |α i| * |β i| ^ (s - 1)) (∑ i : ι, |β i| * |α i| ^ (s - 1))
  let f₃ : ℝ → ℝ := fun s ↦ ∑ i : ι, (|α i| * |β i|) ^ (s / 2)
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]; fun_prop (disch := solve | exact (hα0 _).ne' | exact (hβ0 _).ne')
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]; fun_prop (disch := solve | exact (hα0 _).ne' | exact (hβ0 _).ne')
  have hf₃ : Continuous f₃ := by dsimp [f₃]; fun_prop (disch := exact (mul_pos (hα0 _) (hβ0 _)).ne')
  let g₂₃ : ℝ → ℝ := fun s ↦ if s ≤ 2 then f₂ s else f₃ s
  have hg₂₃ : Continuous g₂₃ := Continuous.if_le hf₂ hf₃ continuous_id continuous_const fun s hs ↦
    hs ▸ (diagAffinityPressure_of_mem_Icc α β (by norm_num) le_rfl).symm.trans
      (diagAffinityPressure_of_two_le α β le_rfl)
  have heq : diagAffinityPressure α β = fun s ↦ if s ≤ 1 then f₁ s else g₂₃ s := by
    ext s; dsimp [g₂₃, f₁, f₂, f₃]; split_ifs with hs1 hs2
    · exact diagAffinityPressure_of_le_one α β hs1
    · exact diagAffinityPressure_of_mem_Icc α β (le_of_not_ge hs1) hs2
    · exact diagAffinityPressure_of_two_le α β (le_of_not_ge hs2)
  rw [heq]; refine Continuous.if_le hf₁ hg₂₃ continuous_id continuous_const fun s hs ↦ ?_
  subst hs; dsimp [g₂₃]; norm_num [f₁, f₂]

private lemma strictAnti_glue {f : ℝ → ℝ} {c : ℝ} (h1 : StrictAntiOn f (Set.Iic c))
    (h2 : StrictAntiOn f (Set.Ici c)) : StrictAnti f := fun a b hab ↦ by
  by_cases hbc : b ≤ c
  · exact h1 (hab.le.trans hbc) hbc hab
  · by_cases hac : a < c
    · exact (h2 le_rfl (lt_of_not_ge hbc).le (lt_of_not_ge hbc)).trans (h1 hac.le le_rfl hac)
    · exact h2 (le_of_not_gt hac) (lt_of_not_ge hbc).le hab

theorem strictAnti_diagAffinityPressure [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) : StrictAnti (diagAffinityPressure α β) := by
  have hIic1 : StrictAntiOn (diagAffinityPressure α β) (Set.Iic 1) := fun a ha b hb hab ↦ by
    rw [diagAffinityPressure_of_le_one α β ha, diagAffinityPressure_of_le_one α β hb]
    have h1 := strictAnti_sum_rpow (fun _ : ι ↦ zero_lt_one) hα0 hα1 strictMono_id hab
    have h2 := strictAnti_sum_rpow (fun _ : ι ↦ zero_lt_one) hβ0 hβ1 strictMono_id hab
    simp only [one_mul, id_eq] at h1 h2
    exact max_lt (h1.trans_le (le_max_left _ _)) (h2.trans_le (le_max_right _ _))
  have hIcc12 : StrictAntiOn (diagAffinityPressure α β) (Set.Icc 1 2) := fun a ha b hb hab ↦ by
    rw [diagAffinityPressure_of_mem_Icc α β ha.1 ha.2,
      diagAffinityPressure_of_mem_Icc α β hb.1 hb.2]
    exact strictAnti_max (strictAnti_sum_rpow hα0 hβ0 hβ1 fun _ _ h ↦ sub_lt_sub_right h 1)
      (strictAnti_sum_rpow hβ0 hα0 hα1 fun _ _ h ↦ sub_lt_sub_right h 1) hab
  have hIci2 : StrictAntiOn (diagAffinityPressure α β) (Set.Ici 2) := fun a ha b hb hab ↦ by
    rw [diagAffinityPressure_of_two_le α β ha, diagAffinityPressure_of_two_le α β hb]
    simpa only [one_mul] using strictAnti_sum_rpow (fun _ : ι ↦ zero_lt_one)
      (fun i ↦ mul_pos (hα0 i) (hβ0 i)) (fun i ↦ by nlinarith [hα0 i, hα1 i, hβ0 i, hβ1 i])
      (fun _ _ h ↦ div_lt_div_of_pos_right h two_pos) hab
  have hIic2 : StrictAntiOn (diagAffinityPressure α β) (Set.Iic 2) := fun a ha b hb hab ↦ by
    by_cases hb1 : b ≤ 1
    · exact hIic1 (hab.le.trans hb1) hb1 hab
    · by_cases ha1 : a < 1
      · exact (hIcc12 ⟨le_rfl, by norm_num⟩ ⟨(lt_of_not_ge hb1).le, hb⟩ (lt_of_not_ge hb1)).trans
          (hIic1 ha1.le le_rfl ha1)
      · exact hIcc12 ⟨le_of_not_gt ha1, ha⟩ ⟨(lt_of_not_ge hb1).le, hb⟩ hab
  exact strictAnti_glue hIic2 hIci2

private lemma tendsto_sum_univ_zero [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun s ↦ ∑ i : ι, f i s) atTop (𝓝 0) := by
  classical
  have : ∀ u : Finset ι, Tendsto (fun s ↦ ∑ i ∈ u, f i s) atTop (𝓝 0) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simp | insert a u ha ih => simpa [Finset.sum_insert ha] using (hf a).add ih
  exact this Finset.univ

/-- Existence and uniqueness of the root $s \ge 0$ of $P(\alpha, \beta; s) = 1$. -/
theorem existsUnique_diagAffinityPressure_eq_one [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    ∃! s : ℝ, 0 ≤ s ∧ diagAffinityPressure α β s = 1 := by
  have hanti := strictAnti_diagAffinityPressure hα0 hα1 hβ0 hβ1
  have h0 : 1 ≤ diagAffinityPressure α β 0 := by
    rw [diagAffinityPressure_zero]; exact_mod_cast Fintype.card_pos (α := ι)
  have hlim : Tendsto (fun s : ℝ ↦ ∑ i : ι, (|α i| * |β i|) ^ (s / 2)) atTop (𝓝 0) :=
    tendsto_sum_univ_zero fun i ↦ (tendsto_rpow_atTop_of_base_lt_one (|α i| * |β i|)
      (by linarith [mul_pos (hα0 i) (hβ0 i)])
      (by nlinarith [hα0 i, hα1 i, hβ0 i, hβ1 i])).comp (tendsto_id.atTop_div_const two_pos)
  obtain ⟨S₀, hS₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have hS_lt : diagAffinityPressure α β (max S₀ 2) < 1 := by
    rw [diagAffinityPressure_of_two_le α β (le_max_right S₀ 2)]; exact hS₀ _ (le_max_left S₀ 2)
  obtain ⟨s, hsIcc, hs_eq⟩ := intermediate_value_Icc' (zero_le_two.trans (le_max_right S₀ 2))
    (continuous_diagAffinityPressure hα0 hβ0).continuousOn ⟨hS_lt.le, h0⟩
  exact ⟨s, ⟨hsIcc.1, hs_eq⟩, fun t ⟨_, ht_eq⟩ ↦ hanti.injective (ht_eq.trans hs_eq.symm)⟩

/-- Affinity dimension $\dim_{\mathrm{Aff}}(\alpha, \beta)$ of a planar diagonal affine IFS,
defined as the unique root $s \ge 0$ of `diagAffinityPressure α β s = 1` (and `0` outside the
contracting regime). -/
noncomputable def diagAffinityDim [Fintype ι] (α β : ι → ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι ∧ (∀ i, 0 < |α i|) ∧ (∀ i, |α i| < 1) ∧
      (∀ i, 0 < |β i|) ∧ (∀ i, |β i| < 1) then
    let _ : Nonempty ι := h.1
    (existsUnique_diagAffinityPressure_eq_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose else 0

lemma diagAffinityDim_def [Fintype ι] (α β : ι → ℝ) : diagAffinityDim α β = by
    classical
    exact if h : Nonempty ι ∧ (∀ i, 0 < |α i|) ∧ (∀ i, |α i| < 1) ∧
        (∀ i, 0 < |β i|) ∧ (∀ i, |β i| < 1) then
      let _ : Nonempty ι := h.1
      (existsUnique_diagAffinityPressure_eq_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
    else 0 := rfl

theorem diagAffinityDim_nonneg [Fintype ι] (α β : ι → ℝ) : 0 ≤ diagAffinityDim α β := by
  classical
  rw [diagAffinityDim_def]; split_ifs with h
  · let _ : Nonempty ι := h.1; exact (existsUnique_diagAffinityPressure_eq_one
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.1.1
  · exact le_rfl

theorem diagAffinityPressure_diagAffinityDim_eq_one [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    diagAffinityPressure α β (diagAffinityDim α β) = 1 := by
  classical
  have hcond : Nonempty ι ∧ (∀ i, 0 < |α i|) ∧ (∀ i, |α i| < 1) ∧
      (∀ i, 0 < |β i|) ∧ (∀ i, |β i| < 1) := ⟨‹_›, hα0, hα1, hβ0, hβ1⟩
  rw [diagAffinityDim_def]; split_ifs
  exact (existsUnique_diagAffinityPressure_eq_one hα0 hα1 hβ0 hβ1).choose_spec.1.2

theorem eq_diagAffinityDim_of_diagAffinityPressure_eq_one [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {s : ℝ} (hs : diagAffinityPressure α β s = 1) : s = diagAffinityDim α β :=
  (strictAnti_diagAffinityPressure hα0 hα1 hβ0 hβ1).injective <|
    hs.trans (diagAffinityPressure_diagAffinityDim_eq_one hα0 hα1 hβ0 hβ1).symm

theorem diagAffinityPressure_lt_one_iff [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {s : ℝ} : diagAffinityPressure α β s < 1 ↔ diagAffinityDim α β < s := by
  rw [← diagAffinityPressure_diagAffinityDim_eq_one hα0 hα1 hβ0 hβ1]
  exact (strictAnti_diagAffinityPressure hα0 hα1 hβ0 hβ1).lt_iff_gt

theorem one_lt_diagAffinityPressure_iff [Fintype ι] [Nonempty ι] {α β : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {s : ℝ} : 1 < diagAffinityPressure α β s ↔ s < diagAffinityDim α β := by
  rw [← diagAffinityPressure_diagAffinityDim_eq_one hα0 hα1 hβ0 hβ1]
  exact (strictAnti_diagAffinityPressure hα0 hα1 hβ0 hβ1).lt_iff_gt

/-! #### Falconer--Miao Upper Bound -/

private lemma cover_Icc_by_closedBalls (c L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ L / ρ + 1 ∧
      Set.Icc (c - L) (c + L) ⊆ ⋃ x ∈ S, closedBall x ρ := by
  classical
  let m : ℕ := ⌊L / ρ⌋₊ + 1; let f : ℕ → ℝ := fun j ↦ (c - L) + (2 * (j : ℝ) + 1) * ρ
  refine ⟨(Finset.range m).image f, by
      have hcr : (((Finset.range m).image f).card : ℝ) ≤ m :=
        by exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range m)
      dsimp [m] at hcr; push_cast at hcr; linarith [Nat.floor_le (div_nonneg hL hρ.le)],
    fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  have h2ρ : 0 < 2 * ρ := by positivity
  let j : ℕ := ⌊(x - (c - L)) / (2 * ρ)⌋₊
  have hj_nn : 0 ≤ (x - (c - L)) / (2 * ρ) := div_nonneg (by linarith) h2ρ.le
  have hj_lt : j < m := (Nat.floor_lt hj_nn).mpr <| by
    have hle : (x - (c - L)) / (2 * ρ) ≤ L / ρ := by rw [div_le_div_iff₀ h2ρ hρ]; nlinarith
    dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one (L / ρ)]
  have h1 := (le_div_iff₀ h2ρ).mp (Nat.floor_le hj_nn)
  have h2 := (div_lt_iff₀ h2ρ).mp (Nat.lt_floor_add_one ((x - (c - L)) / (2 * ρ)))
  refine mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
  rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp [f]; constructor <;> linarith

private lemma cover_thin_rect (cx cy Lx Ly ρ : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hρ : 0 < ρ)
    (hmin : min Lx Ly ≤ ρ) : ∃ D : Finset (ℝ × ℝ), (D.card : ℝ) ≤ max Lx Ly / ρ + 1 ∧
      Set.Icc (cx - Lx) (cx + Lx) ×ˢ Set.Icc (cy - Ly) (cy + Ly) ⊆ ⋃ p ∈ D, closedBall p ρ := by
  classical
  rcases le_total Ly Lx with hle | hle
  · have hLy_ρ : Ly ≤ ρ := (min_eq_right hle) ▸ hmin
    obtain ⟨Sx, hSx_card, hSx_cov⟩ := cover_Icc_by_closedBalls cx Lx ρ hLx hρ
    refine ⟨Sx.image (fun x ↦ (x, cy)), by rw [max_eq_left hle]; exact
      (Nat.cast_le.mpr Finset.card_image_le).trans hSx_card, fun p ⟨hpx, hpy⟩ ↦ ?_⟩
    rcases mem_iUnion₂.mp (hSx_cov hpx) with ⟨x₀, hx₀, hdx⟩
    refine mem_iUnion₂.mpr ⟨(x₀, cy), Finset.mem_image_of_mem _ hx₀, ?_⟩
    rw [← closedBall_prod_same]; exact ⟨hdx, mem_closedBall.mpr
      (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hpy.1], by linarith [hpy.2]⟩)⟩
  · have hLx_ρ : Lx ≤ ρ := (min_eq_left hle) ▸ hmin
    obtain ⟨Sy, hSy_card, hSy_cov⟩ := cover_Icc_by_closedBalls cy Ly ρ hLy hρ
    refine ⟨Sy.image (fun y ↦ (cx, y)), by rw [max_eq_right hle]; exact
      (Nat.cast_le.mpr Finset.card_image_le).trans hSy_card, fun p ⟨hpx, hpy⟩ ↦ ?_⟩
    rcases mem_iUnion₂.mp (hSy_cov hpy) with ⟨y₀, hy₀, hdy⟩
    refine mem_iUnion₂.mpr ⟨(cx, y₀), Finset.mem_image_of_mem _ hy₀, ?_⟩
    rw [← closedBall_prod_same]; exact ⟨mem_closedBall.mpr
      (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hpx.1], by linarith [hpx.2]⟩), hdy⟩

private lemma exists_invariant_radius [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ diagAffineAttractor α β tx ty, |z 0| ≤ R ∧ |z 1| ≤ R := by
  obtain ⟨C, hC⟩ := (isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1).isBounded.subset_closedBall 0
  refine ⟨max 1 C, le_max_left _ _, fun z hz ↦ ?_⟩
  have hnorm : ‖z‖ ≤ max 1 C := (mem_closedBall_zero_iff.mp (hC hz)).trans (le_max_right _ _)
  exact ⟨(abs_coord_le_norm z 0).trans hnorm, (abs_coord_le_norm z 1).trans hnorm⟩

private lemma coveringNumber_le_finset_closedBall_half {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {ε : ℝ≥0} (D : Finset X) (hcov : A ⊆ ⋃ p ∈ D, closedBall p ((ε : ℝ) / 2)) :
    (coveringNumber ε A : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) := by
  have heq : (2 : ℝ≥0) * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
  have h2 : IsCover (ε / 2) A (D : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall]; simpa [NNReal.coe_div, NNReal.coe_ofNat] using hcov
  have h1 : coveringNumber ε A ≤ (D : Set X).encard :=
    (heq ▸ coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
      h2.externalCoveringNumber_le_encard
  exact (ENat.toENNReal_mono (h1.trans_eq (Set.encard_coe_eq_coe_finsetCard D))).trans_eq (by simp)

private lemma hasBoxScaling_of_cut_weights [Fintype ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {s q_min q_max B : ℝ} (hs0 : 0 < s) (hq_min : 0 < q_min) (hq_max : q_max < 1) (hB : 0 < B)
    {Φ : Word ι → ℝ} (hΦ0 : Φ [] = 1)
    (hΦ_step : ∀ (w : Word ι) (i : ι), q_min * Φ w ≤ Φ (w ++ [i]))
    (hΦ_len : ∀ w : Word ι, Φ w ≤ q_max ^ w.length)
    {c₁ c₂ : ι → ℝ} (hc₁0 : ∀ i, 0 ≤ c₁ i) (hc₁1 : ∑ i : ι, c₁ i ≤ 1)
    (hc₂0 : ∀ i, 0 ≤ c₂ i) (hc₂1 : ∑ i : ι, c₂ i ≤ 1)
    (hΦ_min : ∀ w : Word ι, min |wordProd α w| |wordProd β w| ≤ Φ w)
    (hterm : ∀ {δ : ℝ}, 0 < δ → ∀ w : Word ι, δ * q_min < Φ w → Φ w ≤ δ →
      (max |wordProd α w| |wordProd β w| / δ + 1) * δ ^ s ≤ B * (wordProd c₁ w + wordProd c₂ w)) :
    ∃ C : ℝ≥0, HasBoxScaling C (Real.toNNReal s)
      (euclid2Equiv '' diagAffineAttractor α β tx ty) := by
  classical
  obtain ⟨R, h1R, hR_mem⟩ := exists_invariant_radius (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1
  have hR_pos : 0 < R := zero_lt_one.trans_le h1R
  set Λ := diagAffineAttractor α β tx ty; set A := euclid2Equiv '' Λ
  have hrect_piece : ∀ w : Word ι, euclid2Equiv '' (wordMap (diagAffineIFS α β tx ty) w '' Λ) ⊆
      Set.Icc (wordMap (affineSimIFS α tx) w 0 - |wordProd α w| * R)
        (wordMap (affineSimIFS α tx) w 0 + |wordProd α w| * R) ×ˢ
      Set.Icc (wordMap (affineSimIFS β ty) w 0 - |wordProd β w| * R)
        (wordMap (affineSimIFS β ty) w 0 + |wordProd β w| * R) := by
    rintro w _ ⟨_, ⟨z, hzΛ, rfl⟩, rfl⟩; obtain ⟨hz0, hz1⟩ := hR_mem z hzΛ
    rw [euclid2Equiv_apply, wordMap_diagAffineIFS_zero, wordMap_diagAffineIFS_one,
      wordMap_affineSimIFS α tx w (z 0), wordMap_affineSimIFS β ty w (z 1)]
    have hx : |wordProd α w * z 0| ≤ |wordProd α w| * R :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hz0 (abs_nonneg _))
    have hy : |wordProd β w * z 1| ≤ |wordProd β w| * R :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _))
    rw [abs_le] at hx hy; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let K_val : ℝ := 2 * B * (2 * R) ^ s
  refine ⟨Real.toNNReal K_val,
    ((isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1).image euclid2Equiv.continuous).isBounded,
    fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := hε0; let δ : ℝ := (ε : ℝ) / (2 * R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    have h1 : (ε : ℝ) ≤ 1 := hε1; dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos hq_max
  let M := cutWords (fun v ↦ decide (Φ v ≤ δ)) N
  have hM_bds := cutWords_scale_bounds hq_min hΦ0 hΦ_step hΦ_len hδ_lt1 hN.le
  choose D_w hD_card hD_cov using fun w : {v // v ∈ M} ↦ by
    have hmin : min (|wordProd α w.1| * R) (|wordProd β w.1| * R) ≤ (ε : ℝ) / 2 := by
      rw [← min_mul_of_nonneg _ _ hR_pos.le]
      exact (mul_le_mul_of_nonneg_right ((hΦ_min w.1).trans (hM_bds w.1 w.2).2)
        hR_pos.le).trans_eq (by dsimp [δ]; field_simp [hR_pos.ne'])
    exact cover_thin_rect (wordMap (affineSimIFS α tx) w.1 0) (wordMap (affineSimIFS β ty) w.1 0)
      (|wordProd α w.1| * R) (|wordProd β w.1| * R) ((ε : ℝ) / 2)
      (by positivity) (by positivity) (by positivity) hmin
  let D : Finset (ℝ × ℝ) := Finset.univ.biUnion D_w
  have hcovA : A ⊆ ⋃ p ∈ D, closedBall p ((ε : ℝ) / 2) := by
    rintro _ ⟨z, hzΛ, rfl⟩
    rcases mem_iUnion₂.mp (subset_iUnion_cutWords (fun v ↦ decide (Φ v ≤ δ))
      (iUnion_image_diagAffineAttractor (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1) N hzΛ)
      with ⟨w, hwM, hp⟩
    rcases mem_iUnion₂.mp (hD_cov ⟨w, hwM⟩ (hrect_piece w (mem_image_of_mem _ hp)))
      with ⟨p, hpD, hball⟩
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨⟨w, hwM⟩, Finset.mem_univ _, hpD⟩, hball⟩
  have hterm_w : ∀ w : {v // v ∈ M}, ((D_w w).card : ℝ) * δ ^ s ≤
      B * (wordProd c₁ w.1 + wordProd c₂ w.1) := fun w ↦ by
    have hratio : max (|wordProd α w.1| * R) (|wordProd β w.1| * R) / ((ε : ℝ) / 2) =
        max |wordProd α w.1| |wordProd β w.1| / δ := by
      rw [← max_mul_of_nonneg _ _ hR_pos.le]; dsimp [δ]; field_simp [hR_pos.ne', hε_pos.ne']
    exact (mul_le_mul_of_nonneg_right ((hD_card w).trans_eq (by rw [hratio]))
      (by positivity)).trans (hterm hδ_pos w.1 (hM_bds w.1 w.2).1 (hM_bds w.1 w.2).2)
  have hsum_D : (D.card : ℝ) * δ ^ s ≤ 2 * B := by
    have h1 : (D.card : ℝ) * δ ^ s ≤ ∑ w : {v // v ∈ M}, ((D_w w).card : ℝ) * δ ^ s :=
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq
        (by push_cast; rfl)) (by positivity)).trans_eq (Finset.sum_mul _ _ _)
    have h2 : (∑ w : {v // v ∈ M}, ((D_w w).card : ℝ) * δ ^ s) ≤
        B * ((∑ w ∈ M, wordProd c₁ w) + (∑ w ∈ M, wordProd c₂ w)) :=
      (Finset.sum_le_sum fun w _ ↦ hterm_w w).trans_eq <| by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_coe_sort M, Finset.sum_coe_sort M]
    have hsum2 : (∑ w ∈ M, wordProd c₁ w) + (∑ w ∈ M, wordProd c₂ w) ≤ 2 := by
      linarith [sum_wordProd_cutWords_le_one (fun v ↦ decide (Φ v ≤ δ)) hc₁0 hc₁1 N,
        sum_wordProd_cutWords_le_one (fun v ↦ decide (Φ v ≤ δ)) hc₂0 hc₂1 N]
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hsum2 hB.le).trans_eq (by ring)))
  have hbound : (D.card : ℝ) ≤ K_val * ((ε : ℝ)⁻¹) ^ s := by
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos s)).mpr hsum_D).trans_eq ?_; dsimp [K_val, δ]
    rw [show (ε : ℝ) / (2 * R) = ((2 * R) * (ε : ℝ)⁻¹)⁻¹ by field_simp [hε_pos.ne', hR_pos.ne'],
      Real.inv_rpow (by positivity), div_inv_eq_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  refine (coveringNumber_le_finset_closedBall_half D hcovA).trans ?_
  rw [← ENNReal.ofReal_natCast]; refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
  have hK_nn : 0 ≤ K_val := by dsimp [K_val]; positivity
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; congr 1; ext; push_cast
  rw [Real.coe_toNNReal _ hK_nn, Real.coe_toNNReal _ hs0.le]

private lemma hasBoxScaling_image_euclid2Equiv [Fintype ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {s : ℝ} (hs_gt : diagAffinityDim α β < s) (hs2 : s < 2) :
    ∃ C : ℝ≥0, HasBoxScaling C (Real.toNNReal s)
      (euclid2Equiv '' diagAffineAttractor α β tx ty) := by
  have hs0 : 0 < s := lt_of_le_of_lt (diagAffinityDim_nonneg α β) hs_gt
  have hpress : diagAffinityPressure α β s < 1 :=
    (diagAffinityPressure_lt_one_iff hα0 hα1 hβ0 hβ1).mpr hs_gt
  let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ min |α i| |β i|
  let q_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ max |α i| |β i|
  have hq_min_pos : 0 < q_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ lt_min (hα0 i) (hβ0 i)
  have hq_max_lt : q_max < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ max_lt (hα1 i) (hβ1 i)
  have hq_max_nn : 0 ≤ q_max := (abs_nonneg (α (Classical.arbitrary ι))).trans <|
    (le_max_left _ _).trans (Finset.le_sup' (fun j ↦ max |α j| |β j|) (Finset.mem_univ _))
  have hα_max : ∀ i, |α i| ≤ q_max := fun i ↦
    (le_max_left _ _).trans (Finset.le_sup' (fun j ↦ max |α j| |β j|) (Finset.mem_univ i))
  have hβ_max : ∀ i, |β i| ≤ q_max := fun i ↦
    (le_max_right _ _).trans (Finset.le_sup' (fun j ↦ max |α j| |β j|) (Finset.mem_univ i))
  by_cases hs1 : s ≤ 1
  · rw [diagAffinityPressure_of_le_one α β hs1] at hpress
    refine hasBoxScaling_of_cut_weights (Φ := fun w ↦ max |wordProd α w| |wordProd β w|)
      (c₁ := fun i ↦ |α i| ^ s) (c₂ := fun i ↦ |β i| ^ s) hα0 hα1 hβ0 hβ1 hs0 hq_min_pos
      hq_max_lt (by positivity : 0 < 2 * (q_min⁻¹) ^ s) (by simp) (fun w i ↦ by
        have hqi : q_min ≤ min |α i| |β i| := Finset.inf'_le _ (Finset.mem_univ i)
        rw [wordProd_append_singleton, wordProd_append_singleton, abs_mul, abs_mul]
        rcases le_total |wordProd α w| |wordProd β w| with h | h
        · rw [max_eq_right h]; exact (mul_le_mul_of_nonneg_right (hqi.trans (min_le_right _ _))
            (abs_nonneg _)).trans <| (mul_comm |β i| _).trans_le (le_max_right _ _)
        · rw [max_eq_left h]; exact (mul_le_mul_of_nonneg_right (hqi.trans (min_le_left _ _))
            (abs_nonneg _)).trans <| (mul_comm |α i| _).trans_le (le_max_left _ _))
      (fun w ↦ max_le (abs_wordProd_le_pow hq_max_nn hα_max w)
        (abs_wordProd_le_pow hq_max_nn hβ_max w))
      (fun i ↦ Real.rpow_nonneg (abs_nonneg _) s) ((le_max_left _ _).trans hpress.le)
      (fun i ↦ Real.rpow_nonneg (abs_nonneg _) s) ((le_max_right _ _).trans hpress.le)
      (fun _ ↦ min_le_max) (fun {δ} hδ w hlo hhi ↦ by
        have h1 : max |wordProd α w| |wordProd β w| / δ + 1 ≤ 2 := by
          linarith [(div_le_one hδ).mpr hhi]
        have h2 : δ ^ s ≤ (q_min⁻¹) ^ s * (max |wordProd α w| |wordProd β w|) ^ s := by
          rw [← Real.mul_rpow (inv_nonneg.mpr hq_min_pos.le) (by positivity)]
          exact Real.rpow_le_rpow hδ.le ((le_inv_mul_iff₀ hq_min_pos).mpr (by linarith)) hs0.le
        have h3 : (max |wordProd α w| |wordProd β w|) ^ s ≤
            wordProd (fun i ↦ |α i| ^ s) w + wordProd (fun i ↦ |β i| ^ s) w := by
          rw [← wordProd_rpow_eq (fun i ↦ abs_nonneg _) s, ← abs_wordProd_eq,
            ← wordProd_rpow_eq (fun i ↦ abs_nonneg _) s, ← abs_wordProd_eq]
          rcases le_total |wordProd α w| |wordProd β w| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (wordProd α w)) s]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (wordProd β w)) s]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans <|
          (mul_le_mul_of_nonneg_left h2 zero_le_two).trans <|
            (mul_assoc 2 ((q_min⁻¹) ^ s) _).symm.trans_le
              (mul_le_mul_of_nonneg_left h3 (by positivity)))
  · have h1lt : 1 < s := lt_of_not_ge hs1
    rw [diagAffinityPressure_of_mem_Icc α β h1lt.le hs2.le] at hpress
    let c₁ : ι → ℝ := fun i ↦ |α i| * |β i| ^ (s - 1)
    let c₂ : ι → ℝ := fun i ↦ |β i| * |α i| ^ (s - 1)
    refine hasBoxScaling_of_cut_weights (Φ := fun w ↦ min |wordProd α w| |wordProd β w|)
      (c₁ := c₁) (c₂ := c₂) hα0 hα1 hβ0 hβ1 hs0 hq_min_pos hq_max_lt
      (by positivity : 0 < (1 + q_min⁻¹) * (q_min⁻¹) ^ (s - 1)) (by simp) (fun w i ↦ by
        have hqi : q_min ≤ min |α i| |β i| := Finset.inf'_le _ (Finset.mem_univ i)
        rw [wordProd_append_singleton, wordProd_append_singleton, abs_mul, abs_mul]
        exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hq_min_pos.le).trans
            ((mul_le_mul_of_nonneg_right (hqi.trans (min_le_left _ _))
              (abs_nonneg _)).trans_eq (mul_comm _ _)))
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hq_min_pos.le).trans
            ((mul_le_mul_of_nonneg_right (hqi.trans (min_le_right _ _))
              (abs_nonneg _)).trans_eq (mul_comm _ _))))
      (fun w ↦ (min_le_left _ _).trans (abs_wordProd_le_pow hq_max_nn hα_max w))
      (fun i ↦ by dsimp [c₁]; positivity) ((le_max_left _ _).trans hpress.le)
      (fun i ↦ by dsimp [c₂]; positivity) ((le_max_right _ _).trans hpress.le)
      (fun _ ↦ le_rfl) (fun {δ} hδ w hlo _ ↦ by
        have h1_le : 1 ≤ (max |wordProd α w| |wordProd β w| / δ) * q_min⁻¹ := by
          rw [le_mul_inv_iff₀ hq_min_pos, le_div_iff₀ hδ]; linarith [hlo.le.trans min_le_max]
        have hs_split : δ ^ s = δ * δ ^ (s - 1) := by
          rw [← Real.rpow_one_add' hδ.le (by linarith)]; congr 1; ring
        have hδ_min : δ ^ (s - 1) ≤
            (q_min⁻¹) ^ (s - 1) * (min |wordProd α w| |wordProd β w|) ^ (s - 1) := by
          rw [← Real.mul_rpow (inv_nonneg.mpr hq_min_pos.le) (by positivity)]
          exact Real.rpow_le_rpow hδ.le ((le_inv_mul_iff₀ hq_min_pos).mpr (by linarith))
            (by linarith)
        have hmax_min : max |wordProd α w| |wordProd β w| *
            (min |wordProd α w| |wordProd β w|) ^ (s - 1) ≤ wordProd c₁ w + wordProd c₂ w := by
          have hw1 : |wordProd α w| * |wordProd β w| ^ (s - 1) = wordProd c₁ w := by
            rw [abs_wordProd_eq, abs_wordProd_eq, wordProd_rpow_eq (fun i ↦ abs_nonneg _) (s - 1),
              wordProd_mul_eq]
          have hw2 : |wordProd β w| * |wordProd α w| ^ (s - 1) = wordProd c₂ w := by
            rw [abs_wordProd_eq, abs_wordProd_eq, wordProd_rpow_eq (fun i ↦ abs_nonneg _) (s - 1),
              wordProd_mul_eq]
          rcases le_total |wordProd α w| |wordProd β w| with h | h
          · rw [max_eq_right h, min_eq_left h, hw2]; linarith [hw1 ▸ show 0 ≤
              |wordProd α w| * |wordProd β w| ^ (s - 1) by positivity]
          · rw [max_eq_left h, min_eq_right h, hw1]; linarith [hw2 ▸ show 0 ≤
              |wordProd β w| * |wordProd α w| ^ (s - 1) by positivity]
        have step1 : (max |wordProd α w| |wordProd β w| / δ + 1) * δ ^ s ≤
            (1 + q_min⁻¹) * max |wordProd α w| |wordProd β w| * δ ^ (s - 1) := by
          rw [hs_split]; exact (mul_le_mul_of_nonneg_right (by linarith :
            max |wordProd α w| |wordProd β w| / δ + 1 ≤
              (1 + q_min⁻¹) * (max |wordProd α w| |wordProd β w| / δ)) (by positivity)).trans_eq
            (by field_simp [hδ.ne'])
        exact step1.trans <| (mul_le_mul_of_nonneg_left hδ_min (by positivity)).trans <|
          (by ring : (1 + q_min⁻¹) * max |wordProd α w| |wordProd β w| *
            ((q_min⁻¹) ^ (s - 1) * (min |wordProd α w| |wordProd β w|) ^ (s - 1)) =
              ((1 + q_min⁻¹) * (q_min⁻¹) ^ (s - 1)) * (max |wordProd α w| |wordProd β w| *
                (min |wordProd α w| |wordProd β w|) ^ (s - 1))).trans_le
            (mul_le_mul_of_nonneg_left hmax_min (by positivity)))

theorem dimH_diagAffineAttractor_le_upperBoxDim (α β tx ty : ι → ℝ) :
    dimH (diagAffineAttractor α β tx ty) ≤ upperBoxDim (diagAffineAttractor α β tx ty) :=
  (dimH_le_lowerBoxDim _).trans (lowerBoxDim_le_upperBoxDim _)

private lemma upperBoxDim_image_euclid2Equiv_le_two [Finite ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    upperBoxDim (euclid2Equiv '' diagAffineAttractor α β tx ty) ≤ ENNReal.ofReal 2 := by
  classical
  obtain ⟨R, h1R, hR_mem⟩ := exists_invariant_radius (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1
  have hR_pos : 0 < R := zero_lt_one.trans_le h1R
  let A : Set (ℝ × ℝ) := euclid2Equiv '' diagAffineAttractor α β tx ty
  let K : ℝ := (2 * R + 1) ^ 2
  have hK_nn : 0 ≤ K := sq_nonneg _
  have hbox : HasBoxScaling (Real.toNNReal K) 2 A := by
    refine ⟨((isCompact_diagAffineAttractor hα0 hα1 hβ0 hβ1).image
        euclid2Equiv.continuous).isBounded, fun ε hε0 hε1 ↦ ?_⟩
    have hε_pos : (0 : ℝ) < ε := hε0
    have hε_le : (ε : ℝ) ≤ 1 := hε1
    obtain ⟨S, hS_card, hS_cov⟩ :=
      cover_Icc_by_closedBalls 0 R ((ε : ℝ) / 2) hR_pos.le (by positivity)
    let D : Finset (ℝ × ℝ) := S ×ˢ S
    have hcov : A ⊆ ⋃ p ∈ D, closedBall p ((ε : ℝ) / 2) := by
      rintro _ ⟨z, hzΛ, rfl⟩
      obtain ⟨hz0, hz1⟩ := hR_mem z hzΛ
      have h0 : z 0 ∈ Set.Icc (0 - R) (0 + R) := by
        rw [zero_sub, zero_add]; exact abs_le.mp hz0
      have h1 : z 1 ∈ Set.Icc (0 - R) (0 + R) := by
        rw [zero_sub, zero_add]; exact abs_le.mp hz1
      rcases mem_iUnion₂.mp (hS_cov h0) with ⟨x₀, hx₀, hdx⟩
      rcases mem_iUnion₂.mp (hS_cov h1) with ⟨y₀, hy₀, hdy⟩
      refine mem_iUnion₂.mpr ⟨(x₀, y₀), Finset.mem_product.mpr ⟨hx₀, hy₀⟩, ?_⟩
      rw [← closedBall_prod_same]; exact ⟨hdx, hdy⟩
    have hS_le : (S.card : ℝ) ≤ (2 * R + 1) * (ε : ℝ)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le
      have h2 : R / ((ε : ℝ) / 2) = 2 * R * (ε : ℝ)⁻¹ := by field_simp [hε_pos.ne']
      linarith [hS_card]
    have hD_le : (D.card : ℝ) ≤ K * ((ε : ℝ)⁻¹) ^ (2 : ℝ) := by
      have hcard : (D.card : ℝ) = (S.card : ℝ) ^ 2 := by
        dsimp [D]; rw [Finset.card_product, Nat.cast_mul, sq]
      rw [hcard, Real.rpow_two, show K * ((ε : ℝ)⁻¹) ^ 2 = ((2 * R + 1) * (ε : ℝ)⁻¹) ^ 2 by
        dsimp [K]; ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le 2
    refine (coveringNumber_le_finset_closedBall_half D hcov).trans ?_
    rw [← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_le_ofReal hD_le).trans_eq ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    congr 1; ext; push_cast; rw [Real.coe_toNNReal K hK_nn]
  exact (upperBoxDim_le_of_hasBoxScaling hbox).trans_eq (by norm_num)

/-- **Falconer--Miao upper box-dimension bound**: for every finite nonempty contracting planar
diagonal affine IFS,
$\overline{\dim}_{\mathrm{B}}(\Lambda) \le \dim_{\mathrm{Aff}}(\alpha, \beta)$. -/
theorem upperBoxDim_diagAffineAttractor_le_diagAffinityDim [Fintype ι] [Nonempty ι]
    {α β tx ty : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    upperBoxDim (diagAffineAttractor α β tx ty) ≤ ENNReal.ofReal (diagAffinityDim α β) := by
  set Λ := diagAffineAttractor α β tx ty; set s₀ := diagAffinityDim α β
  obtain ⟨_, _, hbi⟩ := biLipschitzWith_euclid2Equiv
  rw [← ((biLipschitzOnWith_univ.mpr hbi).mono (subset_univ Λ)).upperBoxDim_image]
  by_cases hs2 : 2 ≤ s₀
  · exact (upperBoxDim_image_euclid2Equiv_le_two hα0 hα1 hβ0 hβ1).trans
      (ENNReal.ofReal_le_ofReal hs2)
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let s : ℝ := min ((s₀ + 2) / 2) (s₀ + (η : ℝ))
    have hs_gt : s₀ < s := lt_min (by linarith) (lt_add_of_pos_right s₀ (NNReal.coe_pos.mpr hη))
    obtain ⟨_, hCs⟩ := hasBoxScaling_image_euclid2Equiv (tx := tx) (ty := ty)
      hα0 hα1 hβ0 hβ1 hs_gt ((min_le_left _ _).trans_lt (by linarith))
    have hle_s : upperBoxDim (euclid2Equiv '' Λ) ≤ ENNReal.ofReal s :=
      (upperBoxDim_le_of_hasBoxScaling hCs).trans_eq <| by
        rw [← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal s ((diagAffinityDim_nonneg α β).trans hs_gt.le)]
    refine hle_s.trans ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_)
    rw [ENNReal.ofReal_add (diagAffinityDim_nonneg α β) η.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Falconer--Miao Hausdorff dimension upper bound**:
$\dim_{\mathrm{H}}(\Lambda) \le \dim_{\mathrm{Aff}}(\alpha, \beta)$. -/
theorem dimH_diagAffineAttractor_le_diagAffinityDim [Fintype ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) :
    dimH (diagAffineAttractor α β tx ty) ≤ ENNReal.ofReal (diagAffinityDim α β) :=
  (dimH_diagAffineAttractor_le_upperBoxDim α β tx ty).trans
    (upperBoxDim_diagAffineAttractor_le_diagAffinityDim hα0 hα1 hβ0 hβ1)
end AffinityDimension

/-- The four-quadrant IFS on $[0, 1]^2$ has affinity dimension $2$. -/
theorem diagAffinityDim_quadrantIFS :
    diagAffinityDim (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) = 2 :=
  (eq_diagAffinityDim_of_diagAffinityPressure_eq_one
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by rw [diagAffinityPressure_of_two_le _ _ le_rfl]; norm_num)).symm

end Dynamics

