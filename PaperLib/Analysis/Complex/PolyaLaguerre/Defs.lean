module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Pólya–Laguerre Infinite Products

This module develops the genus-zero squared Pólya–Laguerre infinite product
`PaperLib.Complex.polyaLaguerreSqProd a z = ∏' j : ℕ, (1 - z / (a j : ℂ)) ^ 2` and its finite
partial products
`PaperLib.Complex.polyaLaguerreSqPartial N a z = ∏ j ∈ Finset.range N, (1 - z / (a j : ℂ)) ^ 2`
for positive sequences `a : ℕ → ℝ` with `Summable (fun j ↦ (a j)⁻¹)`.

## Main definitions

- `PaperLib.Complex.polyaLaguerreSqProd`, `PaperLib.Complex.polyaLaguerreSqPartial`: infinite and
  finite squared Pólya–Laguerre products.

## Main results

- `PaperLib.Complex.polyaLaguerreSqProd_def`, `PaperLib.Complex.polyaLaguerreSqPartial_def`,
  `PaperLib.Complex.polyaLaguerreSqProd_zero`, `PaperLib.Complex.polyaLaguerreSqPartial_zero`,
  `PaperLib.Complex.polyaLaguerreSqPartial_zero_left`,
  `PaperLib.Complex.polyaLaguerreSqPartial_one`, `PaperLib.Complex.polyaLaguerreSqPartial_succ`,
  `PaperLib.Complex.differentiable_polyaLaguerreSqPartial`,
  `PaperLib.Complex.continuous_polyaLaguerreSqPartial`,
  `PaperLib.Complex.polyaLaguerreSqPartial_conj`, `PaperLib.Complex.polyaLaguerreSqProd_conj`,
  `PaperLib.Complex.polyaLaguerreSqPartial_ofReal_im`,
  `PaperLib.Complex.polyaLaguerreSqProd_ofReal_im`,
  `PaperLib.Complex.polyaLaguerreSqPartial_ofReal`,
  `PaperLib.Complex.polyaLaguerreSqPartial_ofReal_re_nonneg`: evaluation at `0`, regularity of
  partial products, conjugation symmetry, and real axis properties.
- `PaperLib.Complex.summable_norm_polyaLaguerreSqFactor_sub_one`,
  `PaperLib.Complex.multipliable_polyaLaguerreSqProd`,
  `PaperLib.Complex.hasProd_polyaLaguerreSqProd`,
  `PaperLib.Complex.tendsto_polyaLaguerreSqPartial`,
  `PaperLib.Complex.hasProdLocallyUniformlyOn_polyaLaguerreSqProd`,
  `PaperLib.Complex.differentiable_polyaLaguerreSqProd`,
  `PaperLib.Complex.continuous_polyaLaguerreSqProd`,
  `PaperLib.Complex.polyaLaguerreSqProd_ofReal_re_nonneg`: convergence, locally uniform
  convergence, and entireness when `∀ j, 0 < a j` and `Summable (fun j ↦ (a j)⁻¹)`.
- `PaperLib.Complex.polyaLaguerreSqProd_eq_zero_iff`,
  `PaperLib.Complex.polyaLaguerreSqProd_ne_zero_of_re_lt`,
  `PaperLib.Complex.polyaLaguerreSqPartial_ne_zero_of_re_lt`,
  `PaperLib.Complex.polyaLaguerreSqProd_ofReal_pos_of_lt`: exact zero locus
  `{ (a j : ℂ) | j : ℕ }`.
- `PaperLib.Complex.norm_polyaLaguerreSqProd_le_exp`: subexponential growth of order `< 1`.
- `PaperLib.Complex.polyaLaguerreSqPartial_norm_ge_of_re_le`,
  `PaperLib.Complex.polyaLaguerreSqProd_norm_ge_of_re_le`,
  `PaperLib.Complex.polyaLaguerreSqPartial_norm_ge_vertical`,
  `PaperLib.Complex.polyaLaguerreSqProd_norm_ge_vertical`: uniform quadratic vertical-strip and
  half-plane lower bounds.
- `PaperLib.Complex.polyaLaguerreSqProd_sq_succ_eq_sin_div`,
  `PaperLib.Complex.not_multipliable_polyaLaguerreSqProd_succ`,
  `PaperLib.Complex.polyaLaguerreSqProd_zero_root_ne_zero`,
  `PaperLib.Complex.polyaLaguerreSqProd_neg_root_eq_zero`: positive and sharpness witnesses.

## References

* B. Ya. Levin, *Distribution of Zeros of Entire Functions*, Translations of Mathematical
  Monographs, vol. 5, American Mathematical Society, 1964, doi:10.1090/mmono/005.
* B. Ya. Levin, *Lectures on Entire Functions*, Translations of Mathematical Monographs, vol. 150,
  American Mathematical Society, 1996, doi:10.1090/mmono/150.
* I. J. Schoenberg, "On totally positive functions, Laplace integrals and entire functions of the
  Laguerre-Pólya-Schur type", *Proceedings of the National Academy of Sciences* 33 (1947), no. 1,
  11–17, doi:10.1073/pnas.33.1.11.
* I. J. Schoenberg, "On Pólya frequency functions. I. The totally positive functions and their
  Laplace transforms", *Journal d'Analyse Mathématique* 1 (1951), 331–374,
  doi:10.1007/bf02790092.
-/

public section

open Filter Topology

namespace PaperLib.Complex

open _root_.Complex

/-- The squared genus-zero Pólya–Laguerre infinite product
`∏' j : ℕ, (1 - z / (a j : ℂ)) ^ 2`. -/
noncomputable def polyaLaguerreSqProd (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - z / (a j : ℂ)) ^ 2

/-- Definitional unfolding of `PaperLib.Complex.polyaLaguerreSqProd`. -/
theorem polyaLaguerreSqProd_def (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqProd a z = ∏' j : ℕ, (1 - z / (a j : ℂ)) ^ 2 := by
  rfl

/-- The `N`-th finite partial product of `PaperLib.Complex.polyaLaguerreSqProd`. -/
noncomputable def polyaLaguerreSqPartial (N : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N, (1 - z / (a j : ℂ)) ^ 2

/-- Definitional unfolding of `PaperLib.Complex.polyaLaguerreSqPartial`. -/
theorem polyaLaguerreSqPartial_def (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqPartial N a z = ∏ j ∈ Finset.range N, (1 - z / (a j : ℂ)) ^ 2 := by
  rfl

@[simp, grind =]
theorem polyaLaguerreSqProd_zero (a : ℕ → ℝ) : polyaLaguerreSqProd a 0 = 1 := by
  simp [polyaLaguerreSqProd_def]

@[simp, grind =]
theorem polyaLaguerreSqPartial_zero (N : ℕ) (a : ℕ → ℝ) :
    polyaLaguerreSqPartial N a 0 = 1 := by
  simp [polyaLaguerreSqPartial_def]

@[simp, grind =]
theorem polyaLaguerreSqPartial_zero_left (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqPartial 0 a z = 1 := by
  simp [polyaLaguerreSqPartial_def]

@[simp]
theorem polyaLaguerreSqPartial_one (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqPartial 1 a z = (1 - z / (a 0 : ℂ)) ^ 2 := by
  simp [polyaLaguerreSqPartial_def]

/-- Inductive step for `PaperLib.Complex.polyaLaguerreSqPartial`. -/
theorem polyaLaguerreSqPartial_succ (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqPartial (N + 1) a z =
      polyaLaguerreSqPartial N a z * (1 - z / (a N : ℂ)) ^ 2 := by
  simp [polyaLaguerreSqPartial_def, Finset.prod_range_succ]

/-- Each partial Pólya–Laguerre product is entire. -/
@[fun_prop]
theorem differentiable_polyaLaguerreSqPartial (N : ℕ) (a : ℕ → ℝ) :
    Differentiable ℂ (polyaLaguerreSqPartial N a) := by
  rw [show polyaLaguerreSqPartial N a = fun z ↦ ∏ j ∈ Finset.range N, (1 - z / (a j : ℂ)) ^ 2
    from funext (polyaLaguerreSqPartial_def N a)]
  exact Differentiable.fun_finsetProd fun j _ ↦ by fun_prop

/-- Each partial Pólya–Laguerre product is continuous. -/
@[fun_prop]
theorem continuous_polyaLaguerreSqPartial (N : ℕ) (a : ℕ → ℝ) :
    Continuous (polyaLaguerreSqPartial N a) :=
  (differentiable_polyaLaguerreSqPartial N a).continuous

/-- Conjugation symmetry of `PaperLib.Complex.polyaLaguerreSqPartial`. -/
theorem polyaLaguerreSqPartial_conj (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqPartial N a (starRingEnd ℂ z) =
      starRingEnd ℂ (polyaLaguerreSqPartial N a z) := by
  simp [polyaLaguerreSqPartial_def]

/-- Conjugation symmetry of `PaperLib.Complex.polyaLaguerreSqProd`. -/
theorem polyaLaguerreSqProd_conj (a : ℕ → ℝ) (z : ℂ) :
    polyaLaguerreSqProd a (starRingEnd ℂ z) = starRingEnd ℂ (polyaLaguerreSqProd a z) := by
  rw [polyaLaguerreSqProd_def, polyaLaguerreSqProd_def]
  set f : ℕ → ℂ := fun j ↦ (1 - z / (a j : ℂ)) ^ 2
  have hf_conj :
      (fun j ↦ (1 - starRingEnd ℂ z / (a j : ℂ)) ^ 2) = fun j ↦ starRingEnd ℂ (f j) := by
    ext j; simp [f]
  rw [hf_conj]
  by_cases hm : Multipliable f
  · simpa only [Function.comp_def] using
      (hm.hasProd.map (starRingEnd ℂ) continuous_conj).tprod_eq
  · have hm' : ¬ Multipliable (fun j ↦ starRingEnd ℂ (f j)) := by
      intro h
      have hmap := h.hasProd.map (starRingEnd ℂ) continuous_conj
      have hback : (starRingEnd ℂ ∘ fun j ↦ starRingEnd ℂ (f j)) = f := funext fun j ↦ by simp
      rw [hback] at hmap
      exact hm ⟨_, hmap⟩
    rw [tprod_eq_one_of_not_multipliable hm, tprod_eq_one_of_not_multipliable hm', map_one]

@[simp]
theorem polyaLaguerreSqPartial_ofReal_im (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (polyaLaguerreSqPartial N a (x : ℂ)).im = 0 := by
  rw [← conj_eq_iff_im, ← polyaLaguerreSqPartial_conj, conj_ofReal]

@[simp]
theorem polyaLaguerreSqProd_ofReal_im (a : ℕ → ℝ) (x : ℝ) :
    (polyaLaguerreSqProd a (x : ℂ)).im = 0 := by
  rw [← conj_eq_iff_im, ← polyaLaguerreSqProd_conj, conj_ofReal]

/-- On the real axis, `PaperLib.Complex.polyaLaguerreSqPartial` agrees with the cast of the real
partial product. -/
theorem polyaLaguerreSqPartial_ofReal (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    polyaLaguerreSqPartial N a (x : ℂ) = ((∏ j ∈ Finset.range N, (1 - x / a j) ^ 2 : ℝ) : ℂ) := by
  simp [polyaLaguerreSqPartial_def]

/-- On the real axis, the real part of `PaperLib.Complex.polyaLaguerreSqPartial` is
nonnegative. -/
theorem polyaLaguerreSqPartial_ofReal_re_nonneg (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    0 ≤ (polyaLaguerreSqPartial N a (x : ℂ)).re := by
  rw [polyaLaguerreSqPartial_ofReal, ofReal_re]
  exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

section Convergent

private lemma exists_pos_le_of_summable_inv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ j, a₀ ≤ a j := by
  obtain ⟨J, hJ⟩ := (hsum.tendsto_atTop_zero.eventually_le_const one_pos).exists_forall_of_atTop
  have ha_ge1 : ∀ j ≥ J, (1 : ℝ) ≤ a j := fun j hj ↦ by
    have hinv : (a j)⁻¹ ≤ 1 := hJ j hj
    rw [inv_eq_one_div, div_le_one (ha j)] at hinv
    exact hinv
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · exact ⟨1, one_pos, fun j ↦ ha_ge1 j (Nat.zero_le j)⟩
  · set S := (Finset.range J).image a
    have hSne : S.Nonempty := ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_range.mpr hJpos)⟩
    refine ⟨min 1 (S.min' hSne), lt_min one_pos ?_, fun j ↦ ?_⟩
    · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (S.min'_mem hSne)
      rw [← hj₀]
      exact ha j₀
    · by_cases hj : j < J
      · exact (min_le_right _ _).trans
          (Finset.min'_le S (a j) (Finset.mem_image_of_mem a (Finset.mem_range.mpr hj)))
      · exact (min_le_left _ _).trans (ha_ge1 j (Nat.le_of_not_lt hj))

private lemma norm_sq_factor_sub_one_le {a : ℕ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hle : ∀ j, a₀ ≤ a j) (z : ℂ) (j : ℕ) :
    ‖(1 - z / (a j : ℂ)) ^ 2 - 1‖ ≤ (2 * ‖z‖ + ‖z‖ ^ 2 / a₀) * (a j)⁻¹ := by
  have haj : 0 < a j := lt_of_lt_of_le ha₀ (hle j)
  have hid : (1 - z / (a j : ℂ)) ^ 2 - 1 = -2 * (z / (a j : ℂ)) + (z / (a j : ℂ)) ^ 2 := by
    ring
  rw [hid]
  have hnorm_div : ‖z / (a j : ℂ)‖ = ‖z‖ * (a j)⁻¹ := by
    rw [norm_div, _root_.Complex.norm_real, Real.norm_of_nonneg haj.le, div_eq_mul_inv]
  have hinv_le : (a j)⁻¹ ≤ a₀⁻¹ := inv_anti₀ ha₀ (hle j)
  calc ‖-2 * (z / (a j : ℂ)) + (z / (a j : ℂ)) ^ 2‖
      ≤ ‖-2 * (z / (a j : ℂ))‖ + ‖(z / (a j : ℂ)) ^ 2‖ := norm_add_le _ _
    _ = 2 * (‖z‖ * (a j)⁻¹) + (‖z‖ * (a j)⁻¹) ^ 2 := by
        rw [norm_mul, norm_neg, _root_.Complex.norm_ofNat, norm_pow, hnorm_div]
    _ = (2 * ‖z‖ + ‖z‖ ^ 2 * (a j)⁻¹) * (a j)⁻¹ := by ring
    _ ≤ (2 * ‖z‖ + ‖z‖ ^ 2 / a₀) * (a j)⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr

/-- For a positive sequence `a` with `Summable (fun j ↦ (a j)⁻¹)`, the deviations
`(1 - z / (a j : ℂ)) ^ 2 - 1` are absolutely summable at every `z : ℂ`. -/
theorem summable_norm_polyaLaguerreSqFactor_sub_one {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (z : ℂ) :
    Summable (fun j ↦ ‖(1 - z / (a j : ℂ)) ^ 2 - 1‖) := by
  obtain ⟨a₀, ha₀, hle⟩ := exists_pos_le_of_summable_inv ha hsum
  exact (hsum.mul_left (2 * ‖z‖ + ‖z‖ ^ 2 / a₀)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_sq_factor_sub_one_le ha₀ hle z)

/-- The Pólya–Laguerre product converges (`Multipliable`) at every `z : ℂ` when `∀ j, 0 < a j`
and `Summable (fun j ↦ (a j)⁻¹)`. -/
theorem multipliable_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (z : ℂ) :
    Multipliable (fun j ↦ (1 - z / (a j : ℂ)) ^ 2) := by
  have hm := _root_.multipliable_one_add_of_summable
    (f := fun j ↦ (1 - z / (a j : ℂ)) ^ 2 - 1)
    (summable_norm_polyaLaguerreSqFactor_sub_one ha hsum z)
  simpa only [add_sub_cancel] using hm

/-- `HasProd` statement for `PaperLib.Complex.polyaLaguerreSqProd`. -/
theorem hasProd_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (z : ℂ) :
    HasProd (fun j ↦ (1 - z / (a j : ℂ)) ^ 2) (polyaLaguerreSqProd a z) :=
  (multipliable_polyaLaguerreSqProd ha hsum z).hasProd

/-- The finite partial products converge pointwise to `PaperLib.Complex.polyaLaguerreSqProd`. -/
theorem tendsto_polyaLaguerreSqPartial {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (z : ℂ) :
    Tendsto (fun N ↦ polyaLaguerreSqPartial N a z) atTop (𝓝 (polyaLaguerreSqProd a z)) := by
  simpa only [polyaLaguerreSqPartial_def] using
    (hasProd_polyaLaguerreSqProd ha hsum z).tendsto_prod_nat

/-- Locally uniform convergence of the Pólya–Laguerre infinite product on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    HasProdLocallyUniformlyOn (fun (j : ℕ) (z : ℂ) ↦ (1 - z / (a j : ℂ)) ^ 2)
      (polyaLaguerreSqProd a) Set.univ := by
  obtain ⟨a₀, ha₀, hle⟩ := exists_pos_le_of_summable_inv ha hsum
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hKnorm : ∀ z ∈ K, ‖z‖ ≤ max R 0 := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)
  have hprod := (hsum.mul_left (2 * max R 0 + (max R 0) ^ 2 / a₀)).hasProdUniformlyOn_nat_one_add
    hK (f := fun (j : ℕ) (z : ℂ) ↦ (1 - z / (a j : ℂ)) ^ 2 - 1)
    (Eventually.of_forall fun j z hz ↦ ?_) fun j ↦ by fun_prop
  · have h1 : (fun (j : ℕ) (z : ℂ) ↦ 1 + ((1 - z / (a j : ℂ)) ^ 2 - 1)) =
        fun (j : ℕ) (z : ℂ) ↦ (1 - z / (a j : ℂ)) ^ 2 := by ext j z; ring
    have h2 : (fun z : ℂ ↦ ∏' j : ℕ, (1 + ((1 - z / (a j : ℂ)) ^ 2 - 1))) =
        polyaLaguerreSqProd a := by
      funext z; simp [polyaLaguerreSqProd_def]
    rwa [h1, h2] at hprod
  · have hzm := hKnorm z hz
    refine (norm_sq_factor_sub_one_le ha₀ hle z j).trans ?_
    exact mul_le_mul_of_nonneg_right (by gcongr) (inv_nonneg.mpr (ha j).le)

/-- `PaperLib.Complex.polyaLaguerreSqProd a` is entire when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
@[fun_prop]
theorem differentiable_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    Differentiable ℂ (polyaLaguerreSqProd a) := by
  rw [← differentiableOn_univ]
  exact (hasProdLocallyUniformlyOn_polyaLaguerreSqProd ha hsum).differentiableOn
    (Eventually.of_forall fun s ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.fun_finsetProd fun j _ ↦ by fun_prop)
    isOpen_univ

/-- `PaperLib.Complex.polyaLaguerreSqProd a` is continuous when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
@[fun_prop]
theorem continuous_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    Continuous (polyaLaguerreSqProd a) :=
  (differentiable_polyaLaguerreSqProd ha hsum).continuous

/-- On the real axis, the real part of `PaperLib.Complex.polyaLaguerreSqProd` is nonnegative. -/
theorem polyaLaguerreSqProd_ofReal_re_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (x : ℝ) :
    0 ≤ (polyaLaguerreSqProd a (x : ℂ)).re :=
  ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (tendsto_polyaLaguerreSqPartial ha hsum x))
    (Eventually.of_forall fun N ↦ polyaLaguerreSqPartial_ofReal_re_nonneg N a x)

/-- Exact zero locus of `PaperLib.Complex.polyaLaguerreSqProd`: it vanishes at `z` if and only if
`z = (a j : ℂ)` for some `j`. -/
theorem polyaLaguerreSqProd_eq_zero_iff {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (z : ℂ) :
    polyaLaguerreSqProd a z = 0 ↔ ∃ j : ℕ, z = (a j : ℂ) := by
  constructor
  · intro hz
    by_contra! hne
    have hfac : ∀ j : ℕ, 1 + ((1 - z / (a j : ℂ)) ^ 2 - 1) ≠ 0 := fun j ↦ by
      rw [add_sub_cancel]
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun hdiv ↦ hne j ?_)
      have haj : (a j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha j).ne'
      exact (div_eq_one_iff_eq haj).mp hdiv.symm
    have hnz := tprod_one_add_ne_zero_of_summable hfac
      (summable_norm_polyaLaguerreSqFactor_sub_one ha hsum z)
    simp only [add_sub_cancel, ← polyaLaguerreSqProd_def] at hnz
    exact hnz hz
  · rintro ⟨j₀, rfl⟩
    have hzero : ∀ N > j₀, polyaLaguerreSqPartial N a (a j₀ : ℂ) = 0 := fun N hN ↦ by
      rw [polyaLaguerreSqPartial_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
      rw [div_self (ofReal_ne_zero.mpr (ha j₀).ne'), sub_self, sq, mul_zero]
    exact tendsto_nhds_unique (tendsto_polyaLaguerreSqPartial ha hsum (a j₀ : ℂ))
      (tendsto_const_nhds.congr' ((eventually_gt_atTop j₀).mono fun N hN ↦ (hzero N hN).symm))

/-- `PaperLib.Complex.polyaLaguerreSqProd` is nonzero whenever `z.re < a j` for all `j`. -/
theorem polyaLaguerreSqProd_ne_zero_of_re_lt {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {z : ℂ} (hz : ∀ j, z.re < a j) :
    polyaLaguerreSqProd a z ≠ 0 := by
  intro h0
  rw [polyaLaguerreSqProd_eq_zero_iff ha hsum] at h0
  rcases h0 with ⟨j, rfl⟩
  exact (hz j).ne rfl

/-- `PaperLib.Complex.polyaLaguerreSqPartial` is nonzero whenever `z.re < a j` for all `j`. -/
theorem polyaLaguerreSqPartial_ne_zero_of_re_lt {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    {z : ℂ} (hz : ∀ j, z.re < a j) (N : ℕ) :
    polyaLaguerreSqPartial N a z ≠ 0 := by
  rw [polyaLaguerreSqPartial_def, Finset.prod_ne_zero_iff]
  intro j _
  refine pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ ?_)
  have heq : z = (a j : ℂ) := ((div_eq_one_iff_eq (ofReal_ne_zero.mpr (ha j).ne')).mp h.symm)
  exact (hz j).ne (congrArg re heq)

/-- On the real axis strictly to the left of all roots, `PaperLib.Complex.polyaLaguerreSqProd`
has strictly positive real part. -/
theorem polyaLaguerreSqProd_ofReal_pos_of_lt {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {x : ℝ} (hx : ∀ j, x < a j) :
    0 < (polyaLaguerreSqProd a (x : ℂ)).re := by
  refine lt_of_le_of_ne (polyaLaguerreSqProd_ofReal_re_nonneg ha hsum x) fun h0 ↦ ?_
  have hz : polyaLaguerreSqProd a (x : ℂ) = 0 :=
    _root_.Complex.ext h0.symm (polyaLaguerreSqProd_ofReal_im a x)
  exact polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum (fun j ↦ by simpa using hx j) hz

private lemma one_add_le_inv_mul_exp {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 + t ≤ α⁻¹ * Real.exp (α * t) := by
  have h1 : α * (1 + t) ≤ α * t + 1 := by nlinarith
  have h2 : α * t + 1 ≤ Real.exp (α * t) := Real.add_one_le_exp (α * t)
  exact (le_inv_mul_iff₀ hα0).mpr (h1.trans h2)

/-- Subexponential entire growth: for every `ε > 0`, there exists `C > 0` such that
`‖polyaLaguerreSqProd a z‖ ≤ C * Real.exp (ε * ‖z‖)` for all `z : ℂ`. -/
theorem norm_polyaLaguerreSqProd_le_exp {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖polyaLaguerreSqProd a z‖ ≤ C * Real.exp (ε * ‖z‖) := by
  have htail_lim : Tendsto (fun J : ℕ ↦ ∑' j : ℕ, (a (j + J))⁻¹) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun j ↦ (a j)⁻¹)
  obtain ⟨J, hJ⟩ := (htail_lim.eventually_le_const (show 0 < ε / 4 by positivity)).exists
  set δ : ℝ := ε / (4 * ((J : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let c_j : ℕ → ℝ := fun j ↦ min 1 (δ * a j)
  have hc_pos : ∀ j, 0 < c_j j := fun j ↦ lt_min one_pos (mul_pos hδ (ha j))
  let C : ℝ := ∏ j ∈ Finset.range J, (c_j j)⁻¹ ^ 2
  have hC : 0 < C := Finset.prod_pos fun j _ ↦ pow_pos (inv_pos.mpr (hc_pos j)) 2
  refine ⟨C, hC, fun z ↦ ?_⟩
  have hhead : ‖polyaLaguerreSqPartial J a z‖ ≤ C * Real.exp ((ε / 2) * ‖z‖) := by
    rw [polyaLaguerreSqPartial_def, norm_prod]
    have hfac : ∀ j ∈ Finset.range J,
        ‖(1 - z / (a j : ℂ)) ^ 2‖ ≤ (c_j j)⁻¹ ^ 2 * Real.exp (2 * δ * ‖z‖) := fun j _ ↦ by
      have haj : 0 < a j := ha j
      have hsub : ‖1 - z / (a j : ℂ)‖ ≤ 1 + ‖z‖ / a j := by
        calc ‖1 - z / (a j : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z / (a j : ℂ)‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ / a j := by rw [norm_one, norm_div, _root_.Complex.norm_real,
              Real.norm_of_nonneg haj.le]
      have h1 : 1 + ‖z‖ / a j ≤ (c_j j)⁻¹ * Real.exp (c_j j * (‖z‖ / a j)) :=
        one_add_le_inv_mul_exp (hc_pos j) (min_le_left _ _)
      have h2 : c_j j * (‖z‖ / a j) ≤ δ * ‖z‖ := by
        calc c_j j * (‖z‖ / a j) ≤ (δ * a j) * (‖z‖ / a j) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (norm_nonneg _) haj.le)
          _ = δ * ‖z‖ := by field_simp [haj.ne']
      have h3 : ‖1 - z / (a j : ℂ)‖ ≤ (c_j j)⁻¹ * Real.exp (δ * ‖z‖) :=
        hsub.trans (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2)
          (inv_pos.mpr (hc_pos j)).le))
      rw [norm_pow]
      calc ‖1 - z / (a j : ℂ)‖ ^ 2 ≤ ((c_j j)⁻¹ * Real.exp (δ * ‖z‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = (c_j j)⁻¹ ^ 2 * Real.exp (2 * δ * ‖z‖) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc ∏ j ∈ Finset.range J, ‖(1 - z / (a j : ℂ)) ^ 2‖
        ≤ ∏ j ∈ Finset.range J, ((c_j j)⁻¹ ^ 2 * Real.exp (2 * δ * ‖z‖)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = C * (Real.exp (2 * δ * ‖z‖)) ^ J := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ C * Real.exp ((ε / 2) * ‖z‖) := by
          gcongr
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have hJ_le : (J : ℝ) * (2 * δ) ≤ ε / 2 := by
            have heq : (J : ℝ) * (2 * δ) = (ε / 2) * ((J : ℝ) / ((J : ℝ) + 1)) := by
              dsimp [δ]; field_simp; norm_num
            rw [heq]
            exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).mpr (by linarith))
          calc (J : ℝ) * (2 * δ * ‖z‖) = ((J : ℝ) * (2 * δ)) * ‖z‖ := by ring
            _ ≤ (ε / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hJ_le (norm_nonneg _)
  have hpart : ∀ N ≥ J, ‖polyaLaguerreSqPartial N a z‖ ≤ C * Real.exp (ε * ‖z‖) := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [polyaLaguerreSqPartial_def, Finset.prod_range_add, norm_mul, ← polyaLaguerreSqPartial_def]
    have htail_m : ∏ k ∈ Finset.range m, ‖(1 - z / (a (J + k) : ℂ)) ^ 2‖ ≤
        Real.exp ((ε / 2) * ‖z‖) := by
      have hfac : ∀ k ∈ Finset.range m,
          ‖(1 - z / (a (J + k) : ℂ)) ^ 2‖ ≤ Real.exp (2 * (a (k + J))⁻¹ * ‖z‖) := fun k _ ↦ by
        have haj : 0 < a (J + k) := ha (J + k)
        have hsub : ‖1 - z / (a (J + k) : ℂ)‖ ≤ Real.exp ((a (k + J))⁻¹ * ‖z‖) := by
          calc ‖1 - z / (a (J + k) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ + ‖z / (a (J + k) : ℂ)‖ := norm_sub_le _ _
            _ = (a (k + J))⁻¹ * ‖z‖ + 1 := by
                rw [norm_one, add_comm 1 _, add_comm J k, norm_div, _root_.Complex.norm_real,
                  Real.norm_of_nonneg (by rw [add_comm]; exact haj.le), div_eq_inv_mul]
            _ ≤ Real.exp ((a (k + J))⁻¹ * ‖z‖) := Real.add_one_le_exp _
        rw [norm_pow]
        calc ‖1 - z / (a (J + k) : ℂ)‖ ^ 2
            ≤ (Real.exp ((a (k + J))⁻¹ * ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
          _ = Real.exp (2 * (a (k + J))⁻¹ * ‖z‖) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      calc ∏ k ∈ Finset.range m, ‖(1 - z / (a (J + k) : ℂ)) ^ 2‖
          ≤ ∏ k ∈ Finset.range m, Real.exp (2 * (a (k + J))⁻¹ * ‖z‖) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
        _ = Real.exp (∑ k ∈ Finset.range m, 2 * (a (k + J))⁻¹ * ‖z‖) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp ((ε / 2) * ‖z‖) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_tail : Summable (fun k : ℕ ↦ (a (k + J))⁻¹) :=
              (summable_nat_add_iff J).mpr hsum
            have hsum_le : ∑ k ∈ Finset.range m, (a (k + J))⁻¹ ≤ ε / 4 :=
              (hsum_tail.sum_le_tsum (Finset.range m) (fun k _ ↦ inv_nonneg.mpr (ha _).le)).trans
                hJ
            calc ∑ k ∈ Finset.range m, 2 * (a (k + J))⁻¹ * ‖z‖
                = (2 * ∑ k ∈ Finset.range m, (a (k + J))⁻¹) * ‖z‖ := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ ≤ (2 * (ε / 4)) * ‖z‖ :=
                    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ = (ε / 2) * ‖z‖ := by ring
    calc ‖polyaLaguerreSqPartial J a z‖ * ‖∏ k ∈ Finset.range m, (1 - z / (a (J + k) : ℂ)) ^ 2‖
        ≤ (C * Real.exp ((ε / 2) * ‖z‖)) * Real.exp ((ε / 2) * ‖z‖) := by
          gcongr
          rw [norm_prod]
          exact htail_m
      _ = C * Real.exp (ε * ‖z‖) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact le_of_tendsto ((tendsto_polyaLaguerreSqPartial ha hsum z).norm)
    ((eventually_ge_atTop J).mono hpart)

private lemma norm_sq_factor_ge_of_re_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {b : ℝ}
    (hb : ∀ j, b < a j) {z : ℂ} (hz : z.re ≤ b) (j : ℕ) :
    (1 - b / a j) ^ 2 + (z.im / a j) ^ 2 ≤ ‖(1 - z / (a j : ℂ)) ^ 2‖ := by
  have haj : 0 < a j := ha j
  have h1z : 1 - z / (a j : ℂ) = ((1 - z.re / a j : ℝ) : ℂ) + (-(z.im / a j) : ℝ) * I := by
    apply _root_.Complex.ext <;> simp [div_ofReal_re, div_ofReal_im]
  have hnorm : ‖(1 - z / (a j : ℂ)) ^ 2‖ = (1 - z.re / a j) ^ 2 + (z.im / a j) ^ 2 := by
    rw [norm_pow, ← _root_.Complex.normSq_eq_norm_sq, h1z, _root_.Complex.normSq_add_mul_I]
    ring
  rw [hnorm]
  have hre_ge : 1 - b / a j ≤ 1 - z.re / a j := by
    gcongr
  have hb_pos : 0 ≤ 1 - b / a j := by
    rw [sub_nonneg, div_le_one haj]
    exact (hb j).le
  gcongr

/-- Uniform quadratic lower bound on the finite partial products
`PaperLib.Complex.polyaLaguerreSqPartial` in the closed half-plane `z.re ≤ b` whenever `b < a j`
for all `j`. -/
theorem polyaLaguerreSqPartial_norm_ge_of_re_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {b : ℝ} (hb : ∀ j, b < a j) :
    ∃ c > 0, ∀ N ≥ 1, ∀ z : ℂ, z.re ≤ b →
      c * (1 + z.im ^ 2) ≤ ‖polyaLaguerreSqPartial N a z‖ := by
  have h0_pos : 0 < 1 - b / a 0 := sub_pos.mpr ((div_lt_one (ha 0)).mpr (hb 0))
  set c₀ : ℝ := min ((1 - b / a 0) ^ 2) ((a 0)⁻¹ ^ 2)
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_pos h0_pos) (sq_pos_of_pos (inv_pos.mpr (ha 0)))
  let r : ℕ → ℝ := fun j ↦ (1 - b / a (j + 1)) ^ 2
  have hr_pos : ∀ j, 0 < r j := fun j ↦
    sq_pos_of_pos (sub_pos.mpr ((div_lt_one (ha (j + 1))).mpr (hb (j + 1))))
  have htail_lb : ∃ p > 0, ∀ M : ℕ, p ≤ ∏ j ∈ Finset.range M, r j := by
    by_cases hb0 : b ≤ 0
    · refine ⟨1, one_pos, fun M ↦ ?_⟩
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ]
        have hge1 : 1 ≤ 1 - b / a (M + 1) := by
          have hdiv : b / a (M + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb0 (ha (M + 1)).le
          linarith
        exact one_le_mul_of_one_le_of_one_le ih (one_le_pow₀ hge1)
    · push Not at hb0
      have hr_le1 : ∀ j, r j ≤ 1 := fun j ↦ by
        have hpos : 0 < 1 - b / a (j + 1) :=
          sub_pos.mpr ((div_lt_one (ha (j + 1))).mpr (hb (j + 1)))
        have hlt1 : 1 - b / a (j + 1) ≤ 1 := by
          have hdiv : 0 ≤ b / a (j + 1) := div_nonneg hb0.le (ha (j + 1)).le
          linarith
        exact pow_le_one₀ hpos.le hlt1
      have hsum_r : Summable (fun j : ℕ ↦ ‖r j - 1‖) := by
        have hcomp := (summable_norm_polyaLaguerreSqFactor_sub_one ha hsum (b : ℂ)).comp_injective
          Nat.succ_injective
        refine hcomp.congr fun j ↦ ?_
        have hcast : ((r j - 1 : ℝ) : ℂ) = (1 - (b : ℂ) / (a (j + 1) : ℂ)) ^ 2 - 1 := by
          dsimp [r]; push_cast; ring
        dsimp only [Function.comp_def]
        rw [← _root_.Complex.norm_real, hcast]
      have hm_r : Multipliable r := by
        have hm := _root_.multipliable_one_add_of_summable (f := fun j ↦ r j - 1) hsum_r
        simpa only [add_sub_cancel] using hm
      have hp_ne : (∏' j : ℕ, r j) ≠ 0 := by
        have hfac : ∀ j : ℕ, 1 + (r j - 1) ≠ 0 := fun j ↦ by
          rw [add_sub_cancel]; exact (hr_pos j).ne'
        simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hfac hsum_r
      have hp_nn : 0 ≤ ∏' j : ℕ, r j :=
        ge_of_tendsto hm_r.hasProd.tendsto_prod_nat
          (Eventually.of_forall fun M ↦ Finset.prod_nonneg fun j _ ↦ (hr_pos j).le)
      have hp_pos : 0 < ∏' j : ℕ, r j := lt_of_le_of_ne hp_nn hp_ne.symm
      refine ⟨∏' j : ℕ, r j, hp_pos, fun M ↦ ?_⟩
      have hanti : Antitone (fun n : ℕ ↦ ∏ j ∈ Finset.range n, r j) :=
        antitone_nat_of_succ_le fun n ↦ by
          rw [Finset.prod_range_succ]
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ (hr_pos _).le) (hr_le1 n)
      exact hanti.le_of_tendsto hm_r.hasProd.tendsto_prod_nat M
  obtain ⟨p, hp, htail⟩ := htail_lb
  refine ⟨c₀ * p, mul_pos hc₀ hp, fun N hN z hz ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  have hsplit : polyaLaguerreSqPartial (M + 1) a z =
      (1 - z / (a 0 : ℂ)) ^ 2 * ∏ j ∈ Finset.range M, (1 - z / (a (j + 1) : ℂ)) ^ 2 := by
    rw [polyaLaguerreSqPartial_def, Finset.prod_range_succ']
    ring
  rw [hsplit, norm_mul, norm_prod]
  have hfirst : c₀ * (1 + z.im ^ 2) ≤ ‖(1 - z / (a 0 : ℂ)) ^ 2‖ := by
    have h0 := norm_sq_factor_ge_of_re_le ha hb hz 0
    have hc1 : c₀ ≤ (1 - b / a 0) ^ 2 := min_le_left _ _
    have hc2 : c₀ ≤ (a 0)⁻¹ ^ 2 := min_le_right _ _
    have hmul : c₀ * (1 + z.im ^ 2) ≤ (1 - b / a 0) ^ 2 + (z.im / a 0) ^ 2 := by
      calc c₀ * (1 + z.im ^ 2) = c₀ * 1 + c₀ * z.im ^ 2 := by ring
        _ ≤ (1 - b / a 0) ^ 2 * 1 + (a 0)⁻¹ ^ 2 * z.im ^ 2 := by
            gcongr
        _ = (1 - b / a 0) ^ 2 + (z.im / a 0) ^ 2 := by ring
    exact hmul.trans h0
  have hrest : p ≤ ∏ j ∈ Finset.range M, ‖(1 - z / (a (j + 1) : ℂ)) ^ 2‖ := by
    refine (htail M).trans (Finset.prod_le_prod₀ (fun j _ ↦ (hr_pos j).le) fun j _ ↦ ?_)
    have hj := norm_sq_factor_ge_of_re_le ha hb hz (j + 1)
    have hsq : 0 ≤ (z.im / a (j + 1)) ^ 2 := sq_nonneg _
    dsimp [r]
    linarith
  calc c₀ * p * (1 + z.im ^ 2) = (c₀ * (1 + z.im ^ 2)) * p := by ring
    _ ≤ ‖(1 - z / (a 0 : ℂ)) ^ 2‖ * ∏ j ∈ Finset.range M, ‖(1 - z / (a (j + 1) : ℂ)) ^ 2‖ := by
        gcongr

/-- Uniform quadratic lower bound on `PaperLib.Complex.polyaLaguerreSqProd` in the closed
half-plane `z.re ≤ b` whenever `b < a j` for all `j`. -/
theorem polyaLaguerreSqProd_norm_ge_of_re_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {b : ℝ} (hb : ∀ j, b < a j) :
    ∃ c > 0, ∀ z : ℂ, z.re ≤ b → c * (1 + z.im ^ 2) ≤ ‖polyaLaguerreSqProd a z‖ := by
  obtain ⟨c, hc, hpart⟩ := polyaLaguerreSqPartial_norm_ge_of_re_le ha hsum hb
  refine ⟨c, hc, fun z hz ↦ ge_of_tendsto ((tendsto_polyaLaguerreSqPartial ha hsum z).norm) ?_⟩
  exact (eventually_ge_atTop 1).mono fun N hN ↦ hpart N hN z hz

/-- Vertical-line quadratic lower bound on the partial products
`PaperLib.Complex.polyaLaguerreSqPartial` along `ξ + I * y` whenever `ξ < a j` for all `j`. -/
theorem polyaLaguerreSqPartial_norm_ge_vertical {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) :
    ∃ c > 0, ∀ N ≥ 1, ∀ y : ℝ, c * (1 + y ^ 2) ≤ ‖polyaLaguerreSqPartial N a (ξ + I * y)‖ := by
  obtain ⟨c, hc, hbound⟩ := polyaLaguerreSqPartial_norm_ge_of_re_le ha hsum hξ
  refine ⟨c, hc, fun N hN y ↦ ?_⟩
  have h := hbound N hN ((ξ : ℂ) + I * y) (by simp)
  simpa using h

/-- Vertical-line quadratic lower bound on `PaperLib.Complex.polyaLaguerreSqProd` along
`ξ + I * y` whenever `ξ < a j` for all `j`. -/
theorem polyaLaguerreSqProd_norm_ge_vertical {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) :
    ∃ c > 0, ∀ y : ℝ, c * (1 + y ^ 2) ≤ ‖polyaLaguerreSqProd a (ξ + I * y)‖ := by
  obtain ⟨c, hc, hbound⟩ := polyaLaguerreSqProd_norm_ge_of_re_le ha hsum hξ
  refine ⟨c, hc, fun y ↦ ?_⟩
  have h := hbound ((ξ : ℂ) + I * y) (by simp)
  simpa using h

end Convergent

section Witnesses

private lemma summable_inv_sq_succ : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
  exact h.congr fun j ↦ by simp

/-- Positive witness (Euler's sine product): for `a j = (j + 1) ^ 2` and `w ≠ 0`,
`polyaLaguerreSqProd a (w ^ 2) = (sin (π * w) / (π * w)) ^ 2`. -/
theorem polyaLaguerreSqProd_sq_succ_eq_sin_div {w : ℂ} (hw : w ≠ 0) :
    polyaLaguerreSqProd (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) (w ^ 2) =
      (sin (Real.pi * w) / (Real.pi * w)) ^ 2 := by
  have ha : ∀ j : ℕ, 0 < ((j : ℝ) + 1) ^ 2 := fun j ↦ by positivity
  have ht1 : Tendsto (fun N : ℕ ↦
      ∏ j ∈ Finset.range N, (1 - w ^ 2 / (((j : ℂ) + 1) ^ 2))) atTop
      (𝓝 (sin (Real.pi * w) / (Real.pi * w))) := by
    have hsin := _root_.Complex.tendsto_euler_sin_prod w
    have hpiw : (Real.pi : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hw
    have hdiv := hsin.div_const ((Real.pi : ℂ) * w)
    refine hdiv.congr fun N ↦ ?_
    simp only [mul_div_cancel_left₀ _ hpiw]
  have ht2 : Tendsto (fun N : ℕ ↦
      (∏ j ∈ Finset.range N, (1 - w ^ 2 / (((j : ℂ) + 1) ^ 2))) ^ 2) atTop
      (𝓝 ((sin (Real.pi * w) / (Real.pi * w)) ^ 2)) := ht1.pow 2
  have hpart : (fun N : ℕ ↦ polyaLaguerreSqPartial N (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) (w ^ 2)) =
      fun N : ℕ ↦ (∏ j ∈ Finset.range N, (1 - w ^ 2 / (((j : ℂ) + 1) ^ 2))) ^ 2 := by
    ext N
    rw [polyaLaguerreSqPartial_def, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [_root_.Complex.ofReal_add, _root_.Complex.ofReal_one, _root_.Complex.ofReal_natCast,
      _root_.Complex.ofReal_pow]
  exact tendsto_nhds_unique
    (hpart ▸ tendsto_polyaLaguerreSqPartial ha summable_inv_sq_succ (w ^ 2)) ht2

/-- Positive witness: `polyaLaguerreSqProd (fun j ↦ (j + 1) ^ 2)` is entire, vanishes at `1`, and
does not vanish at `-1`. -/
private theorem polyaLaguerreSqProd_sq_succ_witness :
    Differentiable ℂ (polyaLaguerreSqProd (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2)) ∧
      polyaLaguerreSqProd (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) 1 = 0 ∧
      polyaLaguerreSqProd (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) (-1) ≠ 0 := by
  have ha : ∀ j : ℕ, 0 < ((j : ℝ) + 1) ^ 2 := fun j ↦ by positivity
  refine ⟨differentiable_polyaLaguerreSqProd ha summable_inv_sq_succ, ?_, ?_⟩
  · rw [polyaLaguerreSqProd_eq_zero_iff ha summable_inv_sq_succ]
    exact ⟨0, by norm_num⟩
  · exact polyaLaguerreSqProd_ne_zero_of_re_lt ha summable_inv_sq_succ fun j ↦ by
      simp only [neg_re, one_re]
      linarith [ha j]

/-- Sharpness witness: when `a j = j + 1` (reciprocal sum diverges), the Pólya–Laguerre product
diverges at `z = -1`. -/
theorem not_multipliable_polyaLaguerreSqProd_succ :
    ¬ Multipliable (fun j : ℕ ↦ (1 - (-1 : ℂ) / (((j : ℝ) + 1 : ℝ) : ℂ)) ^ 2) := by
  intro hm
  obtain ⟨C, hC⟩ := Filter.Tendsto.bddAbove_range hm.hasProd.tendsto_prod_nat.norm
  have hC' : ∀ N : ℕ, ‖∏ j ∈ Finset.range N, (1 - (-1 : ℂ) / (((j : ℝ) + 1 : ℝ) : ℂ)) ^ 2‖ ≤ C :=
    fun N ↦ hC ⟨N, rfl⟩
  have h_ind : ∀ N : ℕ, 1 + 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ ≤
      ∏ j ∈ Finset.range N, (1 + 2 * ((j : ℝ) + 1)⁻¹) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hj_nn : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
      nlinarith
  have hlb : ∀ N : ℕ, 1 + 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ ≤
      ‖∏ j ∈ Finset.range N, (1 - (-1 : ℂ) / (((j : ℝ) + 1 : ℝ) : ℂ)) ^ 2‖ := fun N ↦ by
    have hprod_eq : ∏ j ∈ Finset.range N, (1 - (-1 : ℂ) / (((j : ℝ) + 1 : ℝ) : ℂ)) ^ 2 =
        ((∏ j ∈ Finset.range N, (1 + ((j : ℝ) + 1)⁻¹) ^ 2 : ℝ) : ℂ) := by
      rw [_root_.Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      rw [neg_div, sub_neg_eq_add, one_div]
    rw [hprod_eq, _root_.Complex.norm_real, Real.norm_of_nonneg
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsq : ∀ j : ℕ, 1 + 2 * ((j : ℝ) + 1)⁻¹ ≤ (1 + ((j : ℝ) + 1)⁻¹) ^ 2 := fun j ↦ by
      nlinarith [sq_nonneg (((j : ℝ) + 1)⁻¹)]
    exact (h_ind N).trans (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hsq j)
  have hsummable : Summable (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) :=
    summable_of_sum_range_le (c := (C - 1) / 2) (fun _ ↦ by positivity) fun N ↦ by
      have h := (hlb N).trans (hC' N)
      linarith
  have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    exact hsummable.congr fun j ↦ by simp
  exact Real.not_summable_natCast_inv hharm

/-- Sharpness witness: when `a 0 = 0`, `0` is not a zero of `polyaLaguerreSqProd a` due to the
totalized division `0 / 0 = 0`. -/
theorem polyaLaguerreSqProd_zero_root_ne_zero :
    polyaLaguerreSqProd (fun j : ℕ ↦ if j = 0 then 0 else ((j : ℝ) + 1) ^ 2) 0 ≠ 0 := by
  rw [polyaLaguerreSqProd_zero]
  exact one_ne_zero

/-- Negative witness: when `a 0 = -1`, `polyaLaguerreSqProd a` vanishes at `-1` in the left
half-plane. -/
theorem polyaLaguerreSqProd_neg_root_eq_zero :
    polyaLaguerreSqProd (fun j : ℕ ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2) (-1) = 0 := by
  rw [polyaLaguerreSqProd_def]
  exact tprod_of_exists_eq_zero ⟨0, by norm_num⟩

end Witnesses

end PaperLib.Complex
