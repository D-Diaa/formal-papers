/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StarQuasiconvex.Defs

/-!
# Additive and Multiplicative Separable Star Quasiconvexity

This module develops additive and multiplicative separability of strongly star quasiconvex and
strongly star quasiconcave functions on finite `ℓ²`-products `PiLp 2 E` of real normed spaces:

1. **Product domains and componentwise extremizers**: `PaperLib.Convex.piLpProdSet`, its membership
   and convexity lemmas, and exact characterizations of `IsMinOn` and `IsMaxOn` on `piLpProdSet X`
   for additively separable sums `∑ i, h i (x i)` and positive products `∏ i, h i (x i)`.
2. **Additive separability on `PiLp 2 E`**: exact equivalence between `γ`-strong star
   quasiconvexity (resp. quasiconcavity) of `x ↦ ∑ i, h i (x i)` on `piLpProdSet X` about `x₀` and
   componentwise `γ`-strong star quasiconvexity (resp. quasiconcavity) of each `h i` on `X i` about
   `x₀ i` for any `γ : ℝ`, heterogeneous-modulus aggregation with modulus `inf' univ _ γ`, and
   nonnegative/positive weighted-sum corollaries.
3. **Resolution of the Debreu–Koopmans aggregation problem**: any finite sum of `γ`-strongly
   quasiconvex functions (in particular, quasiconvex functions for `γ = 0`) attaining minima on
   convex factor domains is `γ`-strongly star quasiconvex on the `ℓ²`-product about the product
   minimizer, accompanied by the continuous 2D witness `x ↦ √|x 0| + √|x 1|` on
   `EuclideanSpace ℝ (Fin 2)` separating star quasiconvexity from quasiconvexity.
4. **Multiplicative separability for positive components**: exact `γ = 0` product characterization
   (and its concave dual), logarithmic strong star quasiconvexity transfer yielding modulus
   `γ * ∏ i, h i (x₀ i)`, and upper-bounded component transfer yielding modulus
   `(∏ i, h i (x₀ i)) * inf' univ _ (fun i ↦ γ i / M i)`.
5. **Sharpness counterexample**: on `Set.Icc (1 : ℝ) 3`, the identity `x ↦ x` is `1`-strongly star
   quasiconvex about `1` with unit value at `1`, while `Real.log` fails to be `1`-strongly star
   quasiconvex about `1`, refuting the converse of the logarithmic product criterion.

## Main definitions

* `PaperLib.Convex.piLpProdSet`.

## Main results

* `PaperLib.Convex.mem_piLpProdSet_iff`, `PaperLib.Convex.convex_piLpProdSet`.
* `PaperLib.Convex.isMinOn_sum_piLpProdSet_iff`, `PaperLib.Convex.isMaxOn_sum_piLpProdSet_iff`,
  `PaperLib.Convex.isMinOn_prod_piLpProdSet_iff`, `PaperLib.Convex.isMaxOn_prod_piLpProdSet_iff`.
* `PaperLib.Convex.strongStarQuasiconvexOn_sum_piLpProdSet_iff`,
  `PaperLib.Convex.strongStarQuasiconvexOn_sum_piLpProdSet_of_forall`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weighted_sum_piLpProdSet_of_forall`,
  `PaperLib.Convex.strongStarQuasiconcaveOn_sum_piLpProdSet_iff`,
  `PaperLib.Convex.strongStarQuasiconcaveOn_sum_piLpProdSet_of_forall`.
* `PaperLib.Convex.strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn_of_forall_isMinOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_sum_of_quasiconvexOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_sqrt_abs_add_univ`,
  `PaperLib.Convex.not_quasiconvexOn_sqrt_abs_add_univ`.
* `PaperLib.Convex.strongStarQuasiconvexOn_zero_prod_piLpProdSet_iff`,
  `PaperLib.Convex.strongStarQuasiconcaveOn_zero_prod_piLpProdSet_iff`,
  `PaperLib.Convex.strongStarQuasiconvexOn_prod_of_log`,
  `PaperLib.Convex.strongStarQuasiconvexOn_prod_of_bddAbove`.
* `PaperLib.Convex.strongStarQuasiconvexOn_id_Icc_one_three`,
  `PaperLib.Convex.not_strongStarQuasiconvexOn_log_Icc_one_three`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: `10.1515/9781400873173`.
* J. Aczél and J. Dhombres, *Functional Equations in Several Variables*, Cambridge University Press,
  1989, DOI: `10.1017/cbo9781139086578`.
* G. Debreu and T. C. Koopmans, *Additively decomposed quasiconvex functions*,
  Mathematical Programming 24(1) (1982), 1–38, DOI: `10.1007/bf01585092`.
* A. M. Rubinov and I. Singer, *Topical and sub-topical functions, downward sets and abstract
  convexity*, Optimization 50(5–6) (2001), 307–351, DOI: `10.1080/02331930108844567`.
-/

public section

namespace PaperLib.Convex

/-! ### Product sets in `PiLp 2` and componentwise extremizers -/

section ProdSetBasic
variable {ι : Type*} {E : ι → Type*}

/-- The Cartesian product `∏ i, X i` viewed as a subset of the `ℓ²`-product space `PiLp 2 E`. -/
@[expose] def piLpProdSet (X : ∀ i, Set (E i)) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ X i}

/-- Definitional equality for `PaperLib.Convex.piLpProdSet`. -/
lemma piLpProdSet_def (X : ∀ i, Set (E i)) :
    piLpProdSet X = {x : PiLp 2 E | ∀ i, x i ∈ X i} := rfl

@[grind =] lemma mem_piLpProdSet_iff {X : ∀ i, Set (E i)} {x : PiLp 2 E} :
    x ∈ piLpProdSet X ↔ ∀ i, x i ∈ X i := .rfl

private lemma piLpSlice_mem [DecidableEq ι] {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E}
    (hx₀ : x₀ ∈ piLpProdSet X) {i : ι} {u : E i} (hu : u ∈ X i) :
    WithLp.toLp 2 (Function.update x₀.ofLp i u) ∈ piLpProdSet X := fun j ↦ by
  rcases eq_or_ne j i with rfl | hji
  · simpa using hu
  · simpa [Function.update_of_ne hji] using hx₀ j

end ProdSetBasic

section ProdSetConvex
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- If every component set `X i` is convex, then `piLpProdSet X` is convex in `PiLp 2 E`. -/
theorem convex_piLpProdSet {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (piLpProdSet X) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hX i (hx i) (hy i) ha hb hab

end ProdSetConvex

section Extremizers
variable {ι : Type*} [Fintype ι] {E : ι → Type*}

private lemma sum_piLpSlice_sub [DecidableEq ι] (x₀ : PiLp 2 E) (h : ∀ i, E i → ℝ) (i : ι)
    (u : E i) :
    (∑ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j)) -
        ∑ j, h j (x₀ j) =
      h i u - h i (x₀ i) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    ).trans ?_
  · change h j (Function.update x₀.ofLp i u j) - h j (x₀ j) = 0
    rw [Function.update_of_ne hji, sub_self]
  · change h i (Function.update x₀.ofLp i u i) - h i (x₀ i) = h i u - h i (x₀ i)
    rw [Function.update_self]

private lemma prod_piLpSlice_eq [DecidableEq ι] (x₀ : PiLp 2 E) (h : ∀ i, E i → ℝ) (i : ι)
    (u : E i) :
    (∏ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j)) =
      h i u * ∏ j ∈ Finset.univ.erase i, h j (x₀ j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · change h i (Function.update x₀.ofLp i u i) = h i u
    rw [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    change h j (Function.update x₀.ofLp i u j) = h j (x₀ j)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma log_prod_eq_sum_on_piLpProdSet {X : ∀ i, Set (E i)} {h : ∀ i, E i → ℝ}
    (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) {x : PiLp 2 E} (hx : x ∈ piLpProdSet X) :
    Real.log (∏ i, h i (x i)) = ∑ i, Real.log (h i (x i)) :=
  Real.log_prod fun i _ ↦ (hpos i (x i) (hx i)).ne'

/-- A point `x₀ ∈ piLpProdSet X` minimizes an additively separable sum `x ↦ ∑ i, h i (x i)` on
`piLpProdSet X` if and only if each coordinate `x₀ i` minimizes `h i` on `X i`. -/
theorem isMinOn_sum_piLpProdSet_iff {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMinOn (fun x : PiLp 2 E ↦ ∑ i, h i (x i)) (piLpProdSet X) x₀ ↔
      ∀ i, IsMinOn (h i) (X i) (x₀ i) := by
  classical
  refine ⟨fun hmin i u hu ↦ ?_, fun hmin y hy ↦ Finset.sum_le_sum fun i _ ↦ hmin i (hy i)⟩
  change h i (x₀ i) ≤ h i u
  have hle : ∑ j, h j (x₀ j) ≤
      ∑ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j) :=
    hmin (piLpSlice_mem hx₀ hu)
  linarith [sum_piLpSlice_sub x₀ h i u]

/-- A point `x₀ ∈ piLpProdSet X` maximizes an additively separable sum `x ↦ ∑ i, h i (x i)` on
`piLpProdSet X` if and only if each coordinate `x₀ i` maximizes `h i` on `X i`. -/
theorem isMaxOn_sum_piLpProdSet_iff {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMaxOn (fun x : PiLp 2 E ↦ ∑ i, h i (x i)) (piLpProdSet X) x₀ ↔
      ∀ i, IsMaxOn (h i) (X i) (x₀ i) := by
  classical
  refine ⟨fun hmax i u hu ↦ ?_, fun hmax y hy ↦ Finset.sum_le_sum fun i _ ↦ hmax i (hy i)⟩
  change h i u ≤ h i (x₀ i)
  have hle : ∑ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j) ≤
      ∑ j, h j (x₀ j) :=
    hmax (piLpSlice_mem hx₀ hu)
  linarith [sum_piLpSlice_sub x₀ h i u]

/-- For positive component functions on `X i`, a point `x₀ ∈ piLpProdSet X` minimizes the product
`x ↦ ∏ i, h i (x i)` on `piLpProdSet X` if and only if each coordinate `x₀ i` minimizes `h i` on
`X i`. -/
theorem isMinOn_prod_piLpProdSet_iff {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMinOn (fun x : PiLp 2 E ↦ ∏ i, h i (x i)) (piLpProdSet X) x₀ ↔
      ∀ i, IsMinOn (h i) (X i) (x₀ i) := by
  classical
  refine ⟨fun hmin i u hu ↦ ?_, fun hmin y hy ↦
    Finset.prod_le_prod₀ (fun i _ ↦ (hpos i _ (hx₀ i)).le) fun i _ ↦ hmin i (hy i)⟩
  have hle : ∏ j, h j (x₀ j) ≤
      ∏ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j) :=
    hmin (piLpSlice_mem hx₀ hu)
  rw [prod_piLpSlice_eq, ← Finset.mul_prod_erase Finset.univ (fun j ↦ h j (x₀ j))
    (Finset.mem_univ i)] at hle
  exact le_of_mul_le_mul_right hle (Finset.prod_pos fun j _ ↦ hpos j _ (hx₀ j))

/-- For positive component functions on `X i`, a point `x₀ ∈ piLpProdSet X` maximizes the product
`x ↦ ∏ i, h i (x i)` on `piLpProdSet X` if and only if each coordinate `x₀ i` maximizes `h i` on
`X i`. -/
theorem isMaxOn_prod_piLpProdSet_iff {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMaxOn (fun x : PiLp 2 E ↦ ∏ i, h i (x i)) (piLpProdSet X) x₀ ↔
      ∀ i, IsMaxOn (h i) (X i) (x₀ i) := by
  classical
  refine ⟨fun hmax i u hu ↦ ?_, fun hmax y hy ↦
    Finset.prod_le_prod₀ (fun i _ ↦ (hpos i _ (hy i)).le) fun i _ ↦ hmax i (hy i)⟩
  have hle : ∏ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j) ≤
      ∏ j, h j (x₀ j) :=
    hmax (piLpSlice_mem hx₀ hu)
  rw [prod_piLpSlice_eq, ← Finset.mul_prod_erase Finset.univ (fun j ↦ h j (x₀ j))
    (Finset.mem_univ i)] at hle
  exact le_of_mul_le_mul_right hle (Finset.prod_pos fun j _ ↦ hpos j _ (hx₀ j))

end Extremizers

/-! ### Additive separability on `PiLp 2` -/

section SliceHelpers
variable {ι : Type*} {E : ι → Type*}

private lemma combo_piLpSlice_apply_eq [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [DecidableEq ι] (x₀ : PiLp 2 E) (i : ι) (u : E i) {a b : ℝ} :
    (a • x₀ + b • (WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E)) i =
      a • x₀ i + b • u := by
  change a • x₀.ofLp i + b • Function.update x₀.ofLp i u i = a • x₀.ofLp i + b • u
  rw [Function.update_self]

private lemma combo_piLpSlice_apply_of_ne [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [DecidableEq ι] (x₀ : PiLp 2 E) (i : ι) (u : E i) {j : ι}
    (hji : j ≠ i) {a b : ℝ} (hab : a + b = 1) :
    (a • x₀ + b • (WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E)) j = x₀ j := by
  change a • x₀.ofLp j + b • Function.update x₀.ofLp i u j = x₀.ofLp j
  rw [Function.update_of_ne hji, ← add_smul, hab, one_smul]

private lemma norm_piLpSlice_sub_sq [Fintype ι] [∀ i, SeminormedAddCommGroup (E i)]
    [DecidableEq ι] (x₀ : PiLp 2 E) (i : ι) (u : E i) :
    ‖(WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) - x₀‖ ^ 2 = ‖u - x₀ i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    ).trans ?_
  · simp [Function.update_of_ne hji]
  · simp

end SliceHelpers

section AdditiveSeparability
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

private lemma sum_combo_piLpSlice_sub [DecidableEq ι] (x₀ : PiLp 2 E) (h : ∀ i, E i → ℝ)
    (i : ι) (u : E i) {a b : ℝ} (hab : a + b = 1) :
    (∑ j, h j ((a • x₀ + b • (WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E)) j)) -
        ∑ j, h j ((WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E) j) =
      h i (a • x₀ i + b • u) - h i u := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    ).trans ?_
  · rw [combo_piLpSlice_apply_of_ne x₀ i u hji hab]
    dsimp only
    rw [Function.update_of_ne hji, sub_self]
  · rw [combo_piLpSlice_apply_eq]
    dsimp only
    rw [Function.update_self]

/-- On `PiLp 2 E`, an additively separable sum `x ↦ ∑ i, h i (x i)` is `γ`-strongly star
quasiconvex on `piLpProdSet X` about `x₀` if and only if each component `h i` is `γ`-strongly star
quasiconvex on `X i` about `x₀ i` (for any modulus `γ : ℝ`). -/
theorem strongStarQuasiconvexOn_sum_piLpProdSet_iff {X : ∀ i, Set (E i)} {γ : ℝ}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconvexOn (piLpProdSet X) γ x₀ (fun x ↦ ∑ i, h i (x i)) ↔
      ∀ i, StrongStarQuasiconvexOn (X i) γ (x₀ i) (h i) := by
  classical
  refine ⟨fun H i ↦ ?_, fun hh ↦ ?_⟩
  · refine ⟨hX i, hx₀ i, (isMinOn_sum_piLpProdSet_iff hx₀).mp H.isMinOn i,
      fun u hu a b ha hb hab ↦ ?_⟩
    have hle := H.le_sub (piLpSlice_mem hx₀ hu) ha hb hab
    rw [norm_piLpSlice_sub_sq] at hle
    linarith [sum_combo_piLpSlice_sub x₀ h i u hab]
  · refine ⟨convex_piLpProdSet hX, hx₀,
      (isMinOn_sum_piLpProdSet_iff hx₀).mpr fun i ↦ (hh i).isMinOn,
      fun y hy a b ha hb hab ↦ ?_⟩
    have hsum : ∑ i, h i ((a • x₀ + b • y) i) ≤
        ∑ i, (h i (y i) - a * b * (γ / 2) * ‖y i - x₀ i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ (hh i).le_sub (hy i) ha hb hab
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hnorm : ∑ i, ‖y i - x₀ i‖ ^ 2 = ‖y - x₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    rwa [hnorm] at hsum

/-- On a nonempty finite index set `ι`, if each component `h i` is `(γ i)`-strongly star
quasiconvex on `X i` about `x₀ i`, then `x ↦ ∑ i, h i (x i)` is strongly star quasiconvex on
`piLpProdSet X` about `x₀` with modulus `Finset.univ.inf' Finset.univ_nonempty γ`. -/
theorem strongStarQuasiconvexOn_sum_piLpProdSet_of_forall [Nonempty ι] {X : ∀ i, Set (E i)}
    {γ : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hh : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) (h i)) :
    StrongStarQuasiconvexOn (piLpProdSet X) (Finset.univ.inf' Finset.univ_nonempty γ) x₀
      (fun x ↦ ∑ i, h i (x i)) :=
  (strongStarQuasiconvexOn_sum_piLpProdSet_iff (fun i ↦ (hh i).convex)
    (fun i ↦ (hh i).mem)).mpr fun i ↦ (hh i).mono_modulus (Finset.inf'_le γ (Finset.mem_univ i))

/-- Nonnegative weighted sums `x ↦ ∑ i, w i * h i (x i)` of `(γ i)`-strongly star quasiconvex
components on a nonempty finite index set `ι` are strongly star quasiconvex on `piLpProdSet X` with
modulus `Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i`. -/
theorem strongStarQuasiconvexOn_weighted_sum_piLpProdSet_of_forall [Nonempty ι]
    {X : ∀ i, Set (E i)} {w γ : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) (h i)) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (fun x ↦ ∑ i, w i * h i (x i)) :=
  strongStarQuasiconvexOn_sum_piLpProdSet_of_forall fun i ↦ (hh i).smul_left (hw i)

/-- For strictly positive weights `w i > 0`, `x ↦ ∑ i, w i * h i (x i)` is `0`-strongly star
quasiconvex on `piLpProdSet X` about `x₀` if and only if each `h i` is `0`-strongly star
quasiconvex on `X i` about `x₀ i`. -/
theorem strongStarQuasiconvexOn_zero_weighted_sum_piLpProdSet_iff {X : ∀ i, Set (E i)}
    {w : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) (hw : ∀ i, 0 < w i) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (fun x ↦ ∑ i, w i * h i (x i)) ↔
      ∀ i, StrongStarQuasiconvexOn (X i) 0 (x₀ i) (h i) := by
  rw [strongStarQuasiconvexOn_sum_piLpProdSet_iff (h := fun i u ↦ w i * h i u) hX hx₀]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by simpa using hi.smul_left (hw i).le⟩
  have hinv := hi.smul_left (inv_nonneg.mpr (hw i).le)
  have heq : (fun u ↦ (w i)⁻¹ * (w i * h i u)) = h i := by
    ext u; rw [← mul_assoc, inv_mul_cancel₀ (hw i).ne', one_mul]
  simpa [heq] using hinv

/-- Concave dual of `strongStarQuasiconvexOn_sum_piLpProdSet_iff`: on `PiLp 2 E`,
`x ↦ ∑ i, h i (x i)` is `γ`-strongly star quasiconcave on `piLpProdSet X` about `x₀` if and only
if each `h i` is `γ`-strongly star quasiconcave on `X i` about `x₀ i` (for any `γ : ℝ`). -/
theorem strongStarQuasiconcaveOn_sum_piLpProdSet_iff {X : ∀ i, Set (E i)} {γ : ℝ}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconcaveOn (piLpProdSet X) γ x₀ (fun x ↦ ∑ i, h i (x i)) ↔
      ∀ i, StrongStarQuasiconcaveOn (X i) γ (x₀ i) (h i) := by
  have heq : -(fun x : PiLp 2 E ↦ ∑ i, h i (x i)) = fun x ↦ ∑ i, (-h i) (x i) := by
    ext x; simp [Finset.sum_neg_distrib]
  rw [strongStarQuasiconcaveOn_def, heq]
  exact strongStarQuasiconvexOn_sum_piLpProdSet_iff hX hx₀

/-- Concave dual of `strongStarQuasiconvexOn_sum_piLpProdSet_of_forall` for heterogeneous
component moduli on a nonempty finite index set `ι`. -/
theorem strongStarQuasiconcaveOn_sum_piLpProdSet_of_forall [Nonempty ι] {X : ∀ i, Set (E i)}
    {γ : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hh : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) (h i)) :
    StrongStarQuasiconcaveOn (piLpProdSet X) (Finset.univ.inf' Finset.univ_nonempty γ) x₀
      (fun x ↦ ∑ i, h i (x i)) := by
  have heq : -(fun x : PiLp 2 E ↦ ∑ i, h i (x i)) = fun x ↦ ∑ i, (-h i) (x i) := by
    ext x; simp [Finset.sum_neg_distrib]
  rw [strongStarQuasiconcaveOn_def, heq]
  exact strongStarQuasiconvexOn_sum_piLpProdSet_of_forall hh

/-- Nonnegative weighted sums `x ↦ ∑ i, w i * h i (x i)` of `(γ i)`-strongly star quasiconcave
components on a nonempty finite index set `ι` are strongly star quasiconcave on `piLpProdSet X`
with modulus `Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i`. -/
theorem strongStarQuasiconcaveOn_weighted_sum_piLpProdSet_of_forall [Nonempty ι]
    {X : ∀ i, Set (E i)} {w γ : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) (h i)) :
    StrongStarQuasiconcaveOn (piLpProdSet X)
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (fun x ↦ ∑ i, w i * h i (x i)) :=
  strongStarQuasiconcaveOn_sum_piLpProdSet_of_forall fun i ↦ (hh i).smul_left (hw i)

/-- For strictly positive weights `w i > 0`, `x ↦ ∑ i, w i * h i (x i)` is `0`-strongly star
quasiconcave on `piLpProdSet X` about `x₀` if and only if each `h i` is `0`-strongly star
quasiconcave on `X i` about `x₀ i`. -/
theorem strongStarQuasiconcaveOn_zero_weighted_sum_piLpProdSet_iff {X : ∀ i, Set (E i)}
    {w : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) (hw : ∀ i, 0 < w i) :
    StrongStarQuasiconcaveOn (piLpProdSet X) 0 x₀ (fun x ↦ ∑ i, w i * h i (x i)) ↔
      ∀ i, StrongStarQuasiconcaveOn (X i) 0 (x₀ i) (h i) := by
  have heq : -(fun x : PiLp 2 E ↦ ∑ i, w i * h i (x i)) = fun x ↦ ∑ i, w i * (-h i) (x i) := by
    ext x; simp [Finset.sum_neg_distrib]
  rw [strongStarQuasiconcaveOn_def, heq]
  exact strongStarQuasiconvexOn_zero_weighted_sum_piLpProdSet_iff hX hx₀ hw

end AdditiveSeparability

/-! ### Debreu–Koopmans aggregation resolution and separation witness -/

section DebreuKoopmans
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

/-- Resolution of the Debreu–Koopmans aggregation problem: if each `h i` is `γ`-strongly
quasiconvex on `X i` and `x₀ ∈ piLpProdSet X` minimizes `x ↦ ∑ i, h i (x i)` on `piLpProdSet X`,
then the sum is `γ`-strongly star quasiconvex on `piLpProdSet X` about `x₀`. -/
theorem strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn {X : ∀ i, Set (E i)} {γ : ℝ}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hh : ∀ i, StrongQuasiconvexOn (X i) γ (h i))
    (hx₀ : x₀ ∈ piLpProdSet X)
    (hmin : IsMinOn (fun x : PiLp 2 E ↦ ∑ i, h i (x i)) (piLpProdSet X) x₀) :
    StrongStarQuasiconvexOn (piLpProdSet X) γ x₀ (fun x ↦ ∑ i, h i (x i)) := by
  have hmin_i := (isMinOn_sum_piLpProdSet_iff hx₀).mp hmin
  exact (strongStarQuasiconvexOn_sum_piLpProdSet_iff (fun i ↦ (hh i).convex) hx₀).mpr fun i ↦
    (hh i).strongStarQuasiconvexOn (hx₀ i) (hmin_i i)

/-- Componentwise-minimizer form of `strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn`: if each
`h i` is `γ`-strongly quasiconvex on `X i` with minimizer `x₀ i ∈ X i`, then `x ↦ ∑ i, h i (x i)`
is `γ`-strongly star quasiconvex on `piLpProdSet X` about `x₀`. -/
theorem strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn_of_forall_isMinOn
    {X : ∀ i, Set (E i)} {γ : ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hh : ∀ i, StrongQuasiconvexOn (X i) γ (h i)) (hx₀ : x₀ ∈ piLpProdSet X)
    (hmin : ∀ i, IsMinOn (h i) (X i) (x₀ i)) :
    StrongStarQuasiconvexOn (piLpProdSet X) γ x₀ (fun x ↦ ∑ i, h i (x i)) :=
  strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn hh hx₀
    ((isMinOn_sum_piLpProdSet_iff hx₀).mpr hmin)

/-- `γ = 0` specialization of Debreu–Koopmans resolution: any finite sum of quasiconvex functions
on convex factor sets is `0`-strongly star quasiconvex about any global minimizer on
`piLpProdSet X`. -/
theorem strongStarQuasiconvexOn_zero_sum_of_quasiconvexOn {X : ∀ i, Set (E i)}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hh : ∀ i, QuasiconvexOn ℝ (X i) (h i))
    (hx₀ : x₀ ∈ piLpProdSet X)
    (hmin : IsMinOn (fun x : PiLp 2 E ↦ ∑ i, h i (x i)) (piLpProdSet X) x₀) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (fun x ↦ ∑ i, h i (x i)) :=
  strongStarQuasiconvexOn_sum_of_strongQuasiconvexOn
    (fun i ↦ strongQuasiconvexOn_zero_of_quasiconvexOn (hh i)) hx₀ hmin

/-- Componentwise-minimizer form of `strongStarQuasiconvexOn_zero_sum_of_quasiconvexOn`: any finite
sum of quasiconvex functions attaining minima at `x₀ i ∈ X i` is `0`-strongly star quasiconvex on
`piLpProdSet X` about `x₀`. -/
theorem strongStarQuasiconvexOn_zero_sum_of_quasiconvexOn_of_forall_isMinOn
    {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hh : ∀ i, QuasiconvexOn ℝ (X i) (h i)) (hx₀ : x₀ ∈ piLpProdSet X)
    (hmin : ∀ i, IsMinOn (h i) (X i) (x₀ i)) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (fun x ↦ ∑ i, h i (x i)) :=
  strongStarQuasiconvexOn_zero_sum_of_quasiconvexOn hh hx₀
    ((isMinOn_sum_piLpProdSet_iff hx₀).mpr hmin)

end DebreuKoopmans

section DebreuKoopmansWitness

/-- On `EuclideanSpace ℝ (Fin 2)`, the continuous additively separable sum of quasiconvex
functions `x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|` is `0`-strongly star quasiconvex about `0`. -/
theorem strongStarQuasiconvexOn_sqrt_abs_add_univ :
    StrongStarQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 0
      (fun x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|) := by
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) =
      piLpProdSet (fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) := by ext x; simp [mem_piLpProdSet_iff]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt |x 0| + Real.sqrt |x 1|) =
      fun x ↦ ∑ i : Fin 2, Real.sqrt |x i| := by ext x; rw [Fin.sum_univ_two]
  rw [huniv, hfun]
  exact (strongStarQuasiconvexOn_sum_piLpProdSet_iff
    (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) (h := fun _ u ↦ Real.sqrt |u|)
    (fun _ ↦ convex_univ) (by simp [mem_piLpProdSet_iff])).mpr
    fun _ ↦ strongStarQuasiconvexOn_sqrt_abs

/-- On `EuclideanSpace ℝ (Fin 2)`, `x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|` fails to be
quasiconvex on `Set.univ`, witnessing the Debreu–Koopmans obstruction for quasiconvexity. -/
theorem not_quasiconvexOn_sqrt_abs_add_univ :
    ¬ QuasiconvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|) := by
  rw [quasiconvexOn_iff_le_max]
  intro ⟨_, hq⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hle := hq (Set.mem_univ x) (Set.mem_univ y) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hy0 : y 0 = 0 := rfl
  have hy1 : y 1 = 1 := rfl
  have hm0 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) 0 = 2⁻¹ := by
    simp [hx0, hy0]
  have hm1 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) 1 = 2⁻¹ := by
    simp [hx1, hy1]
  rw [hx0, hx1, hy0, hy1, hm0, hm1] at hle
  simp only [abs_one, Real.sqrt_one, abs_zero, Real.sqrt_zero, add_zero, zero_add, max_self,
    abs_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)] at hle
  have hsq : (Real.sqrt (2⁻¹) + Real.sqrt (2⁻¹)) ^ 2 = 2 := by
    calc (Real.sqrt (2⁻¹) + Real.sqrt (2⁻¹)) ^ 2 = 4 * Real.sqrt (2⁻¹) ^ 2 := by ring
      _ = 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (2⁻¹ : ℝ)]

/-- Combined Debreu–Koopmans separation statement: `x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|` on
`EuclideanSpace ℝ (Fin 2)` is `0`-strongly star quasiconvex about `0`, yet not quasiconvex. -/
theorem strongStarQuasiconvexOn_sqrt_abs_add_and_not_quasiconvexOn :
    StrongStarQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 0
        (fun x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|) ∧
      ¬ QuasiconvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ Real.sqrt |x 0| + Real.sqrt |x 1|) :=
  ⟨strongStarQuasiconvexOn_sqrt_abs_add_univ, not_quasiconvexOn_sqrt_abs_add_univ⟩

end DebreuKoopmansWitness

/-! ### Multiplicative separability for positive components -/

section ProductSeparability
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

private lemma prod_combo_piLpSlice_eq [DecidableEq ι] (x₀ : PiLp 2 E) (h : ∀ i, E i → ℝ)
    (i : ι) (u : E i) {a b : ℝ} (hab : a + b = 1) :
    (∏ j, h j ((a • x₀ + b • (WithLp.toLp 2 (Function.update x₀.ofLp i u) : PiLp 2 E)) j)) =
      h i (a • x₀ i + b • u) * ∏ j ∈ Finset.univ.erase i, h j (x₀ j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · rw [combo_piLpSlice_apply_eq]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [combo_piLpSlice_apply_of_ne x₀ i u (Finset.ne_of_mem_erase hj) hab]

/-- For positive component functions `h i` on convex sets `X i`, the product
`x ↦ ∏ i, h i (x i)` is `0`-strongly star quasiconvex on `piLpProdSet X` about `x₀` if and only if
each `h i` is `0`-strongly star quasiconvex on `X i` about `x₀ i`. -/
theorem strongStarQuasiconvexOn_zero_prod_piLpProdSet_iff {X : ∀ i, Set (E i)}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (fun x ↦ ∏ i, h i (x i)) ↔
      ∀ i, StrongStarQuasiconvexOn (X i) 0 (x₀ i) (h i) := by
  classical
  refine ⟨fun H i ↦ ?_, fun hh ↦ ?_⟩
  · refine ⟨hX i, hx₀ i, (isMinOn_prod_piLpProdSet_iff hpos hx₀).mp H.isMinOn i,
      fun u hu a b ha hb hab ↦ ?_⟩
    have hle := H.le_sub (piLpSlice_mem hx₀ hu) ha hb hab
    simp only [zero_div, mul_zero, zero_mul, sub_zero] at hle ⊢
    rw [prod_combo_piLpSlice_eq x₀ h i u hab, prod_piLpSlice_eq] at hle
    exact le_of_mul_le_mul_right hle (Finset.prod_pos fun j _ ↦ hpos j _ (hx₀ j))
  · refine ⟨convex_piLpProdSet hX, hx₀,
      (isMinOn_prod_piLpProdSet_iff hpos hx₀).mpr fun i ↦ (hh i).isMinOn,
      fun y hy a b ha hb hab ↦ ?_⟩
    simp only [zero_div, mul_zero, zero_mul, sub_zero]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (hpos i _ (hX i (hx₀ i) (hy i) ha hb hab)).le)
      fun i _ ↦ ?_
    simpa using (hh i).le_sub (hy i) ha hb hab

/-- Concave dual of `strongStarQuasiconvexOn_zero_prod_piLpProdSet_iff`: for positive component
functions `h i` on convex sets `X i`, `x ↦ ∏ i, h i (x i)` is `0`-strongly star quasiconcave on
`piLpProdSet X` about `x₀` if and only if each `h i` is `0`-strongly star quasiconcave on `X i`
about `x₀ i`. -/
theorem strongStarQuasiconcaveOn_zero_prod_piLpProdSet_iff {X : ∀ i, Set (E i)}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) :
    StrongStarQuasiconcaveOn (piLpProdSet X) 0 x₀ (fun x ↦ ∏ i, h i (x i)) ↔
      ∀ i, StrongStarQuasiconcaveOn (X i) 0 (x₀ i) (h i) := by
  classical
  refine ⟨fun H i ↦ ?_, fun hh ↦ ?_⟩
  · rw [strongStarQuasiconcaveOn_iff]
    refine ⟨hX i, hx₀ i, (isMaxOn_prod_piLpProdSet_iff hpos hx₀).mp H.isMaxOn i,
      fun u hu a b ha hb hab ↦ ?_⟩
    have hle := H.add_le (piLpSlice_mem hx₀ hu) ha hb hab
    simp only [zero_div, mul_zero, zero_mul, add_zero] at hle ⊢
    rw [prod_combo_piLpSlice_eq x₀ h i u hab, prod_piLpSlice_eq] at hle
    exact le_of_mul_le_mul_right hle (Finset.prod_pos fun j _ ↦ hpos j _ (hx₀ j))
  · rw [strongStarQuasiconcaveOn_iff]
    refine ⟨convex_piLpProdSet hX, hx₀,
      (isMaxOn_prod_piLpProdSet_iff hpos hx₀).mpr fun i ↦ (hh i).isMaxOn,
      fun y hy a b ha hb hab ↦ ?_⟩
    simp only [zero_div, mul_zero, zero_mul, add_zero]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (hpos i _ (hy i)).le) fun i _ ↦ ?_
    simpa using (hh i).add_le (hy i) ha hb hab

/-- For positive component functions `h i` on convex sets `X i`, `x ↦ Real.log (∏ i, h i (x i))`
is `γ`-strongly star quasiconvex on `piLpProdSet X` about `x₀` if and only if each
`u ↦ Real.log (h i u)` is `γ`-strongly star quasiconvex on `X i` about `x₀ i` (for any `γ : ℝ`). -/
theorem strongStarQuasiconvexOn_log_prod_piLpProdSet_iff {X : ∀ i, Set (E i)} {γ : ℝ}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hX : ∀ i, Convex ℝ (X i))
    (hx₀ : x₀ ∈ piLpProdSet X) (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u) :
    StrongStarQuasiconvexOn (piLpProdSet X) γ x₀ (fun x ↦ Real.log (∏ i, h i (x i))) ↔
      ∀ i, StrongStarQuasiconvexOn (X i) γ (x₀ i) (fun u ↦ Real.log (h i u)) := by
  rw [← strongStarQuasiconvexOn_sum_piLpProdSet_iff hX hx₀, strongStarQuasiconvexOn_iff,
    strongStarQuasiconvexOn_iff]
  have hconv : Convex ℝ (piLpProdSet X) := convex_piLpProdSet hX
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
    · have hle : Real.log (∏ i, h i (x₀ i)) ≤ Real.log (∏ i, h i (y i)) := hmin hy
      rwa [log_prod_eq_sum_on_piLpProdSet hpos hx₀, log_prod_eq_sum_on_piLpProdSet hpos hy] at hle
    · change Real.log (∏ i, h i (x₀ i)) ≤ Real.log (∏ i, h i (y i))
      rw [log_prod_eq_sum_on_piLpProdSet hpos hx₀, log_prod_eq_sum_on_piLpProdSet hpos hy]
      exact hmin hy
  · refine forall₂_congr fun y hy ↦ forall₅_congr fun a b ha hb hab ↦ ?_
    rw [log_prod_eq_sum_on_piLpProdSet hpos (hconv hx₀ hy ha hb hab),
      log_prod_eq_sum_on_piLpProdSet hpos hy]

/-- Logarithmic strong star quasiconvexity for products: if `0 ≤ γ`, each `h i` is positive on
`X i`, and each `u ↦ Real.log (h i u)` is `γ`-strongly star quasiconvex on `X i` about `x₀ i`,
then `x ↦ ∏ i, h i (x i)` is `(γ * ∏ i, h i (x₀ i))`-strongly star quasiconvex on `piLpProdSet X`
about `x₀`. -/
theorem strongStarQuasiconvexOn_prod_of_log {X : ∀ i, Set (E i)} {γ : ℝ}
    {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hγ : 0 ≤ γ)
    (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u)
    (hlog : ∀ i, StrongStarQuasiconvexOn (X i) γ (x₀ i) (fun u ↦ Real.log (h i u))) :
    StrongStarQuasiconvexOn (piLpProdSet X) (γ * ∏ i, h i (x₀ i)) x₀
      (fun x ↦ ∏ i, h i (x i)) := by
  have hX : ∀ i, Convex ℝ (X i) := fun i ↦ (hlog i).convex
  have hx₀ : x₀ ∈ piLpProdSet X := fun i ↦ (hlog i).mem
  have hL : StrongStarQuasiconvexOn (piLpProdSet X) γ x₀
      (fun x ↦ Real.log (∏ i, h i (x i))) :=
    (strongStarQuasiconvexOn_log_prod_piLpProdSet_iff hX hx₀ hpos).mpr hlog
  have hprod_pos : ∀ x ∈ piLpProdSet X, 0 < ∏ i, h i (x i) :=
    fun x hx ↦ Finset.prod_pos fun i _ ↦ hpos i (x i) (hx i)
  have hmin : IsMinOn (fun x : PiLp 2 E ↦ ∏ i, h i (x i)) (piLpProdSet X) x₀ := fun y hy ↦ by
    have hle : Real.log (∏ i, h i (x₀ i)) ≤ Real.log (∏ i, h i (y i)) := hL.isMinOn hy
    rwa [Real.log_le_log_iff (hprod_pos x₀ hx₀) (hprod_pos y hy)] at hle
  refine ⟨hL.convex, hx₀, hmin, fun y hy a b ha hb hab ↦ ?_⟩
  set z : PiLp 2 E := a • x₀ + b • y
  have hz : z ∈ piLpProdSet X := hL.convex hx₀ hy ha hb hab
  have hz_pos : 0 < ∏ i, h i (z i) := hprod_pos z hz
  have hy_pos : 0 < ∏ i, h i (y i) := hprod_pos y hy
  set δ : ℝ := a * b * (γ / 2) * ‖y - x₀‖ ^ 2
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hlog_le : Real.log (∏ i, h i (z i)) ≤ Real.log (∏ i, h i (y i)) - δ :=
    hL.le_sub hy ha hb hab
  have hδ_le_log : δ ≤ Real.log ((∏ i, h i (y i)) / (∏ i, h i (z i))) := by
    rw [Real.log_div hy_pos.ne' hz_pos.ne']; linarith
  have hexp_le : δ + 1 ≤ (∏ i, h i (y i)) / (∏ i, h i (z i)) :=
    (Real.add_one_le_exp δ).trans
      ((Real.exp_le_exp.mpr hδ_le_log).trans_eq (Real.exp_log (div_pos hy_pos hz_pos)))
  have hmul_le : (δ + 1) * ∏ i, h i (z i) ≤ ∏ i, h i (y i) := (le_div_iff₀ hz_pos).mp hexp_le
  have hδ_mono : δ * ∏ i, h i (x₀ i) ≤ δ * ∏ i, h i (z i) :=
    mul_le_mul_of_nonneg_left (hmin hz) hδ_nonneg
  have hring : δ * ∏ i, h i (x₀ i) = a * b * (γ * (∏ i, h i (x₀ i)) / 2) * ‖y - x₀‖ ^ 2 := by
    dsimp [δ]; ring
  linarith

/-- If `f` is `γ`-strongly star quasiconvex (`0 ≤ γ`) on `s` about `x₀` and satisfies
`0 < f x ≤ M` on `s` (`0 < M`), then `x ↦ Real.log (f x)` is `(γ / M)`-strongly star quasiconvex
on `s` about `x₀`. -/
theorem StrongStarQuasiconvexOn.log_of_bddAbove {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set F} {γ M : ℝ} {x₀ : F} {f : F → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hγ : 0 ≤ γ) (hM : 0 < M)
    (hpos : ∀ u ∈ s, 0 < f u) (hbdd : ∀ u ∈ s, f u ≤ M) :
    StrongStarQuasiconvexOn s (γ / M) x₀ (fun u ↦ Real.log (f u)) := by
  refine ⟨hf.convex, hf.mem,
    fun y hy ↦ Real.log_le_log (hpos x₀ hf.mem) (hf.isMinOn hy),
    fun y hy a b ha hb hab ↦ ?_⟩
  let z : F := a • x₀ + b • y
  have hz : z ∈ s := hf.convex hf.mem hy ha hb hab
  have hz_pos : 0 < f z := hpos z hz
  have hy_pos : 0 < f y := hpos y hy
  let δ : ℝ := a * b * (γ / 2) * ‖y - x₀‖ ^ 2
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hle : f z ≤ f y - δ := hf.le_sub hy ha hb hab
  have hsub : δ ≤ f y - f z := by linarith
  have hdiv_M : δ / M ≤ (f y - f z) / f y :=
    (div_le_div_of_nonneg_left hδ_nonneg hy_pos (hbdd y hy)).trans
      (div_le_div_of_nonneg_right hsub hy_pos.le)
  have hlog_div : Real.log (f z) - Real.log (f y) ≤ f z / f y - 1 := by
    rw [← Real.log_div hz_pos.ne' hy_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hz_pos hy_pos)
  have hident : f z / f y - 1 = -((f y - f z) / f y) := by
    field_simp [hy_pos.ne']; ring
  have hring : δ / M = a * b * (γ / M / 2) * ‖y - x₀‖ ^ 2 := by
    have hne : M ≠ 0 := hM.ne'
    dsimp [δ]; field_simp [hne]
  change Real.log (f z) ≤ Real.log (f y) - a * b * (γ / M / 2) * ‖y - x₀‖ ^ 2
  linarith

/-- Product separability under componentwise moduli and upper bounds: on a nonempty finite index
set `ι`, if each `h i` is `(γ i)`-strongly star quasiconvex (`0 ≤ γ i`) on `X i` about `x₀ i` and
satisfies `0 < h i u ≤ M i` (`0 < M i`) on `X i`, then `x ↦ ∏ i, h i (x i)` is strongly star
quasiconvex on `piLpProdSet X` about `x₀` with modulus
`(∏ i, h i (x₀ i)) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i / M i)`. -/
theorem strongStarQuasiconvexOn_prod_of_bddAbove [Nonempty ι] {X : ∀ i, Set (E i)}
    {γ M : ι → ℝ} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (hM : ∀ i, 0 < M i) (hpos : ∀ i, ∀ u ∈ X i, 0 < h i u)
    (hbdd : ∀ i, ∀ u ∈ X i, h i u ≤ M i)
    (hh : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) (h i)) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      ((∏ i, h i (x₀ i)) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i / M i)) x₀
      (fun x ↦ ∏ i, h i (x i)) := by
  set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ γ i / M i
  have hμ : 0 ≤ μ :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ div_nonneg (hγ i) (hM i).le
  have hlog : ∀ i, StrongStarQuasiconvexOn (X i) μ (x₀ i) (fun u ↦ Real.log (h i u)) := fun i ↦
    ((hh i).log_of_bddAbove (hγ i) (hM i) (hpos i) (hbdd i)).mono_modulus
      (Finset.inf'_le (fun j ↦ γ j / M j) (Finset.mem_univ i))
  rw [mul_comm]
  exact strongStarQuasiconvexOn_prod_of_log hμ hpos hlog

end ProductSeparability

/-! ### Sharpness counterexample for the logarithmic product criterion -/

section ProductSharpnessWitness

/-- On `Set.Icc (1 : ℝ) 3`, the identity `x ↦ x` satisfies `(fun x ↦ x) 1 = 1` and is
`1`-strongly star quasiconvex about `1`. -/
theorem strongStarQuasiconvexOn_id_Icc_one_three :
    StrongStarQuasiconvexOn (Set.Icc (1 : ℝ) 3) 1 1 (fun x : ℝ ↦ x) := by
  refine ⟨convex_Icc 1 3, ⟨le_rfl, by norm_num⟩, fun _ hy ↦ hy.1, fun y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨hy1, hy3⟩ := hy
  obtain rfl := eq_sub_of_add_eq' hab
  simp only [smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
  have hprod : 0 ≤ a * (y - 1) * (2 - (1 - a) * (y - 1)) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by nlinarith)
  linarith [show (y - a * (1 - a) * (1 / 2) * (y - 1) ^ 2) - (a + (1 - a) * y) =
    a * (y - 1) * (2 - (1 - a) * (y - 1)) / 2 by ring]

/-- On `Set.Icc (1 : ℝ) 3`, `Real.log` fails to be `1`-strongly star quasiconvex about `1`,
showing that the converse of `strongStarQuasiconvexOn_prod_of_log` fails even for a single
positive factor with unit value at the minimizer. -/
theorem not_strongStarQuasiconvexOn_log_Icc_one_three :
    ¬ StrongStarQuasiconvexOn (Set.Icc (1 : ℝ) 3) 1 1 Real.log := by
  intro hlog
  have hle := hlog.le_sub (y := 3) ⟨by norm_num, le_rfl⟩
    (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2⁻¹ : ℝ) • (1 : ℝ) + (2⁻¹ : ℝ) • (3 : ℝ) = 2 by norm_num,
    show (3 : ℝ) - 1 = 2 by norm_num, Real.norm_eq_abs] at hle
  norm_num at hle
  have hdiv : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hlt : Real.log (3 / 2) < 1 / 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  linarith

end ProductSharpnessWitness

end PaperLib.Convex
