/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FiniteMin

/-!
# Scalar Concave Superdifferentials, Finite Affine Envelopes, and Concave Bregman Divergences

Foundational scalar nonsmooth concave analysis on `ℝ`, connecting
`PaperLib.Convex.concaveSuperdiff` and `PaperLib.Convex.finsetMinEnvelope` from
`PaperLib.Analysis.Convex.FiniteMin` to one-dimensional
interval superdifferentials, active-branch characterizations of piecewise-affine minima, and the
non-differentiable concave Bregman divergence used to analyze Look-Ahead Newton–Dinkelbach
algorithms.

## Main definitions

* `PaperLib.Optimization.scalarConcaveSuperdiff`: scalar concave superdifferential of `f : ℝ → ℝ`
  at `δ : ℝ` via `PaperLib.Convex.concaveSuperdiff`.
* `PaperLib.Optimization.finiteAffineMin`: pointwise minimum envelope of a nonempty finite family
  of affine functions on `ℝ`.
* `PaperLib.Optimization.concaveBregmanDiv`: non-differentiable concave Bregman divergence on `ℝ`.
* `PaperLib.Optimization.twoLineMinWitness`: concrete two-branch piecewise-affine concave witness.

## Main results

* Scalar concave superdifferential (`PaperLib.Optimization`):
  `scalarConcaveSuperdiff_def`, `mem_scalarConcaveSuperdiff_iff`,
  `le_add_of_mem_scalarConcaveSuperdiff`, `isClosed_scalarConcaveSuperdiff`,
  `convex_scalarConcaveSuperdiff`, `sub_le_of_mem_scalarConcaveSuperdiff`,
  `le_sub_of_mem_scalarConcaveSuperdiff`, `bddBelow_scalarConcaveSuperdiff`,
  `bddAbove_scalarConcaveSuperdiff`, `scalarConcaveSuperdiff_antitone`,
  `antitone_of_mem_scalarConcaveSuperdiff`, `scalarConcaveSuperdiff_nonempty_of_concaveOn`,
  `sInf_mem_scalarConcaveSuperdiff`, `sSup_mem_scalarConcaveSuperdiff`,
  `scalarConcaveSuperdiff_eq_Icc`, `mem_scalarConcaveSuperdiff_iff_sInf_le_and_le_sSup`,
  `sInf_scalarConcaveSuperdiff_le_sSup`, `sInf_eq_sSup_of_mem_scalarConcaveSuperdiff_eq`.
* Finite affine minimum envelope (`PaperLib.Optimization`):
  `finiteAffineMin_def`, `finiteAffineMin_apply`, `concaveOn_finiteAffineMin`,
  `continuous_finiteAffineMin`, `strictAnti_finiteAffineMin`, `finiteAffineMin_root`,
  `finiteAffineMin_eq_zero_iff`, `mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet`,
  `mem_scalarConcaveSuperdiff_finiteAffineMin_iff`,
  `exists_mem_activeMinSet_neg_eq_sInf_scalarConcaveSuperdiff`,
  `exists_mem_activeMinSet_neg_eq_sSup_scalarConcaveSuperdiff`,
  `neg_of_mem_scalarConcaveSuperdiff_finiteAffineMin`.
* Concave Bregman divergence (`PaperLib.Optimization`):
  `concaveBregmanDiv_def`, `concaveBregmanDiv_self`,
  `concaveBregmanDiv_eq_of_lt`, `concaveBregmanDiv_eq_of_gt`,
  `add_mul_sub_le_concaveBregmanDiv`, `concaveBregmanDiv_nonneg_of_concaveOn`.
* Witnesses (`PaperLib.Optimization`):
  `twoLineMinWitness_apply`, `twoLineMinWitness_root_one`,
  `scalarConcaveSuperdiff_twoLineMinWitness_one`, `scalarConcaveSuperdiff_twoLineMinWitness_two`,
  `concaveBregmanDiv_twoLineMinWitness_one_two`, `concaveBregmanDiv_twoLineMinWitness_two_one`,
  `concaveBregmanDiv_twoLineMinWitness_three_one`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
* Lev M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, USSR Computational Mathematics
  and Mathematical Physics, 1967, DOI `10.1016/0041-5553(67)90040-7`.
* Werner Dinkelbach, *On Nonlinear Fractional Programming*, Management Science, 1967,
  DOI `10.1287/mnsc.13.7.492`.
* Amir Beck and Marc Teboulle, *Mirror descent and nonlinear projected subgradient methods for
  convex optimization*, Operations Research Letters, 2003, DOI `10.1016/s0167-6377(02)00231-6`.
-/

public section

namespace PaperLib.Optimization

/-! ### Scalar concave superdifferentials -/

section ScalarConcaveSuperdiff

/-- The concave superdifferential of a scalar function `f : ℝ → ℝ` at `δ : ℝ`, defined via the
bilinear multiplication pairing `LinearMap.mul ℝ ℝ` in `PaperLib.Convex.concaveSuperdiff`. -/
def scalarConcaveSuperdiff (f : ℝ → ℝ) (δ : ℝ) : Set ℝ :=
  PaperLib.Convex.concaveSuperdiff (LinearMap.mul ℝ ℝ) f δ

/-- Definitional formula for `PaperLib.Optimization.scalarConcaveSuperdiff`. -/
theorem scalarConcaveSuperdiff_def (f : ℝ → ℝ) (δ : ℝ) :
    scalarConcaveSuperdiff f δ = PaperLib.Convex.concaveSuperdiff (LinearMap.mul ℝ ℝ) f δ := by rfl

/-- Membership characterization for `PaperLib.Optimization.scalarConcaveSuperdiff`: `g` is a
supergradient of `f` at `δ` iff `f δ' ≤ f δ + g * (δ' - δ)` for every `δ' : ℝ`. -/
@[grind =]
theorem mem_scalarConcaveSuperdiff_iff {f : ℝ → ℝ} {δ g : ℝ} :
    g ∈ scalarConcaveSuperdiff f δ ↔ ∀ δ', f δ' ≤ f δ + g * (δ' - δ) := by
  rw [scalarConcaveSuperdiff_def, PaperLib.Convex.mem_concaveSuperdiff_iff]
  refine forall_congr' fun δ' ↦ ?_
  simp only [LinearMap.mul_apply']
  constructor <;> intro h <;> linarith

/-- Supporting affine inequality for `g ∈ scalarConcaveSuperdiff f δ`. -/
theorem le_add_of_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} {δ g : ℝ}
    (hg : g ∈ scalarConcaveSuperdiff f δ) (δ' : ℝ) :
    f δ' ≤ f δ + g * (δ' - δ) :=
  mem_scalarConcaveSuperdiff_iff.mp hg δ'

/-- The scalar concave superdifferential `scalarConcaveSuperdiff f δ` is closed in `ℝ`. -/
theorem isClosed_scalarConcaveSuperdiff (f : ℝ → ℝ) (δ : ℝ) :
    IsClosed (scalarConcaveSuperdiff f δ) :=
  PaperLib.Convex.isClosed_concaveSuperdiff (fun _ ↦ continuous_const.mul continuous_id) f δ

/-- The scalar concave superdifferential `scalarConcaveSuperdiff f δ` is convex. -/
theorem convex_scalarConcaveSuperdiff (f : ℝ → ℝ) (δ : ℝ) :
    Convex ℝ (scalarConcaveSuperdiff f δ) :=
  PaperLib.Convex.convex_concaveSuperdiff (LinearMap.mul ℝ ℝ) f δ

/-- Every `g ∈ scalarConcaveSuperdiff f δ` is bounded below by the unit forward secant
`f (δ + 1) - f δ`. -/
theorem sub_le_of_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} {δ g : ℝ}
    (hg : g ∈ scalarConcaveSuperdiff f δ) :
    f (δ + 1) - f δ ≤ g := by
  have h := le_add_of_mem_scalarConcaveSuperdiff hg (δ + 1)
  linarith

/-- Every `g ∈ scalarConcaveSuperdiff f δ` is bounded above by the unit backward secant
`f δ - f (δ - 1)`. -/
theorem le_sub_of_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} {δ g : ℝ}
    (hg : g ∈ scalarConcaveSuperdiff f δ) :
    g ≤ f δ - f (δ - 1) := by
  have h := le_add_of_mem_scalarConcaveSuperdiff hg (δ - 1)
  linarith

/-- `scalarConcaveSuperdiff f δ` is bounded below for any function `f : ℝ → ℝ`. -/
theorem bddBelow_scalarConcaveSuperdiff (f : ℝ → ℝ) (δ : ℝ) :
    BddBelow (scalarConcaveSuperdiff f δ) :=
  ⟨f (δ + 1) - f δ, fun _ hg ↦ sub_le_of_mem_scalarConcaveSuperdiff hg⟩

/-- `scalarConcaveSuperdiff f δ` is bounded above for any function `f : ℝ → ℝ`. -/
theorem bddAbove_scalarConcaveSuperdiff (f : ℝ → ℝ) (δ : ℝ) :
    BddAbove (scalarConcaveSuperdiff f δ) :=
  ⟨f δ - f (δ - 1), fun _ hg ↦ le_sub_of_mem_scalarConcaveSuperdiff hg⟩

/-- Secant-slope sandwich for supergradients at `δ₁ < δ₂`:
`g₂ ≤ (f δ₂ - f δ₁) / (δ₂ - δ₁) ≤ g₁`. -/
theorem scalarConcaveSuperdiff_antitone {f : ℝ → ℝ} {δ₁ δ₂ g₁ g₂ : ℝ} (hδ : δ₁ < δ₂)
    (hg₁ : g₁ ∈ scalarConcaveSuperdiff f δ₁) (hg₂ : g₂ ∈ scalarConcaveSuperdiff f δ₂) :
    g₂ ≤ (f δ₂ - f δ₁) / (δ₂ - δ₁) ∧ (f δ₂ - f δ₁) / (δ₂ - δ₁) ≤ g₁ := by
  have hpos : 0 < δ₂ - δ₁ := sub_pos.mpr hδ
  have h1 := le_add_of_mem_scalarConcaveSuperdiff hg₁ δ₂
  have h2 := le_add_of_mem_scalarConcaveSuperdiff hg₂ δ₁
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Monotonicity (antitonicity) of supergradients: `δ₁ < δ₂` implies `g₂ ≤ g₁` for any
`g₁ ∈ scalarConcaveSuperdiff f δ₁` and `g₂ ∈ scalarConcaveSuperdiff f δ₂`. -/
theorem antitone_of_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} {δ₁ δ₂ g₁ g₂ : ℝ} (hδ : δ₁ < δ₂)
    (hg₁ : g₁ ∈ scalarConcaveSuperdiff f δ₁) (hg₂ : g₂ ∈ scalarConcaveSuperdiff f δ₂) :
    g₂ ≤ g₁ :=
  (scalarConcaveSuperdiff_antitone hδ hg₁ hg₂).1.trans
    (scalarConcaveSuperdiff_antitone hδ hg₁ hg₂).2

/-- A globally concave function `f : ℝ → ℝ` has nonempty superdifferential at every point,
witnessed by its right directional derivative `-derivWithin (-f) (Set.Ioi δ) δ`. -/
theorem scalarConcaveSuperdiff_nonempty_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (δ : ℝ) :
    (scalarConcaveSuperdiff f δ).Nonempty := by
  have hφ : ConvexOn ℝ Set.univ (fun t ↦ -f t) := hf.neg
  have hδ : δ ∈ interior (Set.univ : Set ℝ) := by simp
  refine ⟨-derivWithin (fun t ↦ -f t) (Set.Ioi δ) δ, mem_scalarConcaveSuperdiff_iff.mpr fun δ' ↦ ?_⟩
  rcases lt_trichotomy δ' δ with hlt | rfl | hgt
  · have hleft := hφ.slope_le_leftDeriv_of_mem_interior (Set.mem_univ δ') hδ hlt
    have hlr := hφ.leftDeriv_le_rightDeriv_of_mem_interior hδ
    rw [slope_def_field] at hleft
    have hpos : 0 < δ - δ' := sub_pos.mpr hlt
    have hmul := (div_le_iff₀ hpos).mp (hleft.trans hlr)
    linarith
  · simp
  · have hright := hφ.rightDeriv_le_slope_of_mem_interior hδ (Set.mem_univ δ') hgt
    rw [slope_def_field] at hright
    have hpos : 0 < δ' - δ := sub_pos.mpr hgt
    have hmul := (le_div_iff₀ hpos).mp hright
    linarith

/-- For globally concave `f : ℝ → ℝ`, the infimum `sInf (scalarConcaveSuperdiff f δ)` belongs to
`scalarConcaveSuperdiff f δ`. -/
theorem sInf_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (δ : ℝ) :
    sInf (scalarConcaveSuperdiff f δ) ∈ scalarConcaveSuperdiff f δ :=
  (isClosed_scalarConcaveSuperdiff f δ).csInf_mem
    (scalarConcaveSuperdiff_nonempty_of_concaveOn hf δ) (bddBelow_scalarConcaveSuperdiff f δ)

/-- For globally concave `f : ℝ → ℝ`, the supremum `sSup (scalarConcaveSuperdiff f δ)` belongs to
`scalarConcaveSuperdiff f δ`. -/
theorem sSup_mem_scalarConcaveSuperdiff {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (δ : ℝ) :
    sSup (scalarConcaveSuperdiff f δ) ∈ scalarConcaveSuperdiff f δ :=
  (isClosed_scalarConcaveSuperdiff f δ).csSup_mem
    (scalarConcaveSuperdiff_nonempty_of_concaveOn hf δ) (bddAbove_scalarConcaveSuperdiff f δ)

/-- Interval characterization of the scalar concave superdifferential: for globally concave `f`,
`scalarConcaveSuperdiff f δ = Set.Icc (sInf ...) (sSup ...)`. -/
theorem scalarConcaveSuperdiff_eq_Icc {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (δ : ℝ) :
    scalarConcaveSuperdiff f δ =
      Set.Icc (sInf (scalarConcaveSuperdiff f δ)) (sSup (scalarConcaveSuperdiff f δ)) := by
  ext g
  refine ⟨fun hg ↦ ⟨csInf_le (bddBelow_scalarConcaveSuperdiff f δ) hg,
      le_csSup (bddAbove_scalarConcaveSuperdiff f δ) hg⟩,
    fun hg ↦ (convex_scalarConcaveSuperdiff f δ).ordConnected.out
      (sInf_mem_scalarConcaveSuperdiff hf δ) (sSup_mem_scalarConcaveSuperdiff hf δ) hg⟩

/-- Membership in `scalarConcaveSuperdiff f δ` for globally concave `f` as a two-sided bound
between `sInf` and `sSup`. -/
theorem mem_scalarConcaveSuperdiff_iff_sInf_le_and_le_sSup {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ Set.univ f) {δ g : ℝ} :
    g ∈ scalarConcaveSuperdiff f δ ↔
      sInf (scalarConcaveSuperdiff f δ) ≤ g ∧ g ≤ sSup (scalarConcaveSuperdiff f δ) := by
  conv_lhs => rw [scalarConcaveSuperdiff_eq_Icc hf δ]
  rw [Set.mem_Icc]

/-- Ordering between extremal supergradients: `sInf (scalarConcaveSuperdiff f δ) ≤ sSup ...`. -/
theorem sInf_scalarConcaveSuperdiff_le_sSup {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (δ : ℝ) :
    sInf (scalarConcaveSuperdiff f δ) ≤ sSup (scalarConcaveSuperdiff f δ) :=
  csInf_le (bddBelow_scalarConcaveSuperdiff f δ) (sSup_mem_scalarConcaveSuperdiff hf δ)

/-- Rigidity along a tight supergradient chord: if `δ₁ < δ₂`, `g ∈ scalarConcaveSuperdiff f δ₂`,
and `f δ₁ = f δ₂ + g * (δ₁ - δ₂)`, then `g` also lies in `scalarConcaveSuperdiff f δ₁`, and
in fact `sInf (scalarConcaveSuperdiff f δ₁) = g` and `sSup (scalarConcaveSuperdiff f δ₂) = g`. -/
theorem sInf_eq_sSup_of_mem_scalarConcaveSuperdiff_eq {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ₁ δ₂ g : ℝ} (hδ : δ₁ < δ₂) (hg : g ∈ scalarConcaveSuperdiff f δ₂)
    (heq : f δ₁ = f δ₂ + g * (δ₁ - δ₂)) :
    sInf (scalarConcaveSuperdiff f δ₁) = g ∧ sSup (scalarConcaveSuperdiff f δ₂) = g := by
  have hg₁ : g ∈ scalarConcaveSuperdiff f δ₁ := mem_scalarConcaveSuperdiff_iff.mpr fun x' ↦ by
    have hx' := le_add_of_mem_scalarConcaveSuperdiff hg x'
    linarith
  have h1 := scalarConcaveSuperdiff_antitone hδ (sInf_mem_scalarConcaveSuperdiff hf δ₁) hg
  have h2 := scalarConcaveSuperdiff_antitone hδ hg₁ (sSup_mem_scalarConcaveSuperdiff hf δ₂)
  have hslope : (f δ₂ - f δ₁) / (δ₂ - δ₁) = g := by
    have hne : δ₂ - δ₁ ≠ 0 := (sub_pos.mpr hδ).ne'
    rw [heq]; field_simp; ring
  rw [hslope] at h1 h2
  refine ⟨le_antisymm (csInf_le (bddBelow_scalarConcaveSuperdiff f δ₁) hg₁) h1.2,
    le_antisymm h2.1 (le_csSup (bddAbove_scalarConcaveSuperdiff f δ₂) hg)⟩

end ScalarConcaveSuperdiff

/-! ### Finite affine minimum envelopes -/

section FiniteAffineMin

variable {ι : Type*}

/-- Pointwise minimum envelope `δ ↦ min_{i ∈ S} (a i - δ * b i)` of a nonempty finite family of
affine functions on `ℝ`, built directly on `PaperLib.Convex.finsetMinEnvelope`. -/
def finiteAffineMin (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) (δ : ℝ) : ℝ :=
  PaperLib.Convex.finsetMinEnvelope S hS (fun i t ↦ a i - t * b i) δ

/-- Definitional formula for `PaperLib.Optimization.finiteAffineMin`. -/
theorem finiteAffineMin_def (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) :
    finiteAffineMin S hS a b =
      PaperLib.Convex.finsetMinEnvelope S hS (fun i t ↦ a i - t * b i) := by rfl

/-- Evaluation of `PaperLib.Optimization.finiteAffineMin` as `Finset.inf'`. -/
@[simp, grind =]
theorem finiteAffineMin_apply (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) (δ : ℝ) :
    finiteAffineMin S hS a b δ = S.inf' hS fun i ↦ a i - δ * b i :=
  PaperLib.Convex.finsetMinEnvelope_eq_inf' S hS (fun i t ↦ a i - t * b i) δ

/-- `finiteAffineMin S hS a b` is globally concave on `ℝ`. -/
theorem concaveOn_finiteAffineMin (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) :
    ConcaveOn ℝ Set.univ (finiteAffineMin S hS a b) := by
  refine PaperLib.Convex.concaveOn_finsetMinEnvelope hS fun i _ ↦ ?_
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha : u * a i + v * a i = a i := by rw [← add_mul, huv, one_mul]
  linarith

/-- `finiteAffineMin S hS a b` is continuous on `ℝ`. -/
theorem continuous_finiteAffineMin (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) :
    Continuous (finiteAffineMin S hS a b) :=
  PaperLib.Convex.continuous_finsetMinEnvelope hS fun _ _ ↦ by fun_prop

/-- When every denominator `b i` (`i ∈ S`) is strictly positive, `finiteAffineMin S hS a b` is
strictly decreasing on `ℝ`. -/
theorem strictAnti_finiteAffineMin {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 < b i) :
    StrictAnti (finiteAffineMin S hS a b) := by
  intro δ₁ δ₂ hδ
  obtain ⟨i, hi, hmin⟩ :=
    PaperLib.Convex.exists_mem_eq_finsetMinEnvelope S hS (fun j t ↦ a j - t * b j) δ₁
  have hle : finiteAffineMin S hS a b δ₂ ≤ a i - δ₂ * b i :=
    PaperLib.Convex.finsetMinEnvelope_le S hS (fun j t ↦ a j - t * b j) δ₂ hi
  have hlt : a i - δ₂ * b i < a i - δ₁ * b i := by nlinarith [hb i hi]
  exact hle.trans_lt (hlt.trans_eq hmin)

/-- When `∀ i ∈ S, 0 < b i`, `δ* := S.inf' hS (fun i ↦ a i / b i)` is a root of
`finiteAffineMin S hS a b`. -/
theorem finiteAffineMin_root {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 < b i) :
    finiteAffineMin S hS a b (S.inf' hS fun i ↦ a i / b i) = 0 := by
  set δ_star := S.inf' hS fun i ↦ a i / b i
  refine le_antisymm ?_ (PaperLib.Convex.le_finsetMinEnvelope hS fun i hi ↦ ?_)
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := S.exists_mem_eq_inf' hS fun i ↦ a i / b i
    have hle := PaperLib.Convex.finsetMinEnvelope_le S hS (fun j t ↦ a j - t * b j) δ_star hi₀
    have hδ_eq : δ_star = a i₀ / b i₀ := hi₀_eq
    have hzero : a i₀ - δ_star * b i₀ = 0 := by
      have hne : b i₀ ≠ 0 := (hb i₀ hi₀).ne'
      rw [hδ_eq]; field_simp; ring
    exact hle.trans_eq hzero
  · have hle_div : δ_star ≤ a i / b i := S.inf'_le (fun j ↦ a j / b j) hi
    have hmul : δ_star * b i ≤ a i := (le_div_iff₀ (hb i hi)).mp hle_div
    linarith

/-- Uniqueness of the root of `finiteAffineMin S hS a b` when `∀ i ∈ S, 0 < b i`. -/
theorem finiteAffineMin_eq_zero_iff {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 < b i) (δ : ℝ) :
    finiteAffineMin S hS a b δ = 0 ↔ δ = S.inf' hS fun i ↦ a i / b i := by
  have hroot := finiteAffineMin_root hS a b hb
  refine ⟨fun h ↦ (strictAnti_finiteAffineMin hS a b hb).injective (h.trans hroot.symm),
    fun h ↦ h ▸ hroot⟩

/-- Every active minimizer `i ∈ PaperLib.Convex.activeMinSet` of `finiteAffineMin S hS a b` at `δ`
yields the supergradient `-b i ∈ scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ`. -/
theorem mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet
    {S : Finset ι} {hS : S.Nonempty} {a b : ι → ℝ} {δ : ℝ} {i : ι}
    (hi : i ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ) :
    -b i ∈ scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ := by
  rw [scalarConcaveSuperdiff_def, finiteAffineMin_def]
  refine PaperLib.Convex.mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet hi ?_
  rw [PaperLib.Convex.mem_concaveSuperdiff_iff]
  intro t
  simp only [LinearMap.mul_apply']
  linarith

private noncomputable def activeMinFinset (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ)
    (δ : ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ a i - δ * b i = finiteAffineMin S hS a b δ) (Classical.decPred _) S

private lemma mem_activeMinFinset {S : Finset ι} {hS : S.Nonempty} {a b : ι → ℝ} {δ : ℝ}
    {i : ι} :
    i ∈ activeMinFinset S hS a b δ ↔ i ∈ S ∧ a i - δ * b i = finiteAffineMin S hS a b δ := by
  simp only [activeMinFinset, Finset.mem_filter]

private lemma coe_activeMinFinset (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ) (δ : ℝ) :
    (activeMinFinset S hS a b δ : Set ι) =
      PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ := by
  ext i
  rw [Finset.mem_coe, mem_activeMinFinset, PaperLib.Convex.mem_activeMinSet_iff,
    finiteAffineMin_def]

private lemma activeMinFinset_nonempty (S : Finset ι) (hS : S.Nonempty) (a b : ι → ℝ)
    (δ : ℝ) :
    (activeMinFinset S hS a b δ).Nonempty := by
  obtain ⟨i, hi⟩ := PaperLib.Convex.activeMinSet_nonempty S hS (fun j t ↦ a j - t * b j) δ
  exact ⟨i, by rwa [← Finset.mem_coe, coe_activeMinFinset]⟩

/-- Exact active-branch characterization of `scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ`
for arbitrary `a b : ι → ℝ`: `g` is a supergradient at `δ` iff it lies between the minimum and
maximum of `{-b i | i ∈ activeMinSet}`. -/
theorem mem_scalarConcaveSuperdiff_finiteAffineMin_iff
    {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ) (δ g : ℝ) :
    g ∈ scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ ↔
      sInf ((fun i ↦ -b i) ''
          PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ) ≤ g ∧
        g ≤ sSup ((fun i ↦ -b i) ''
          PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ) := by
  classical
  let f := fun (j : ι) (t : ℝ) ↦ a j - t * b j
  let act : Finset ι := activeMinFinset S hS a b δ
  have hact_eq : (act : Set ι) = PaperLib.Convex.activeMinSet S hS f δ :=
    coe_activeMinFinset S hS a b δ
  have hact_ne : act.Nonempty := activeMinFinset_nonempty S hS a b δ
  have himg_eq :
      (fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ =
        ((act.image fun i ↦ -b i : Finset ℝ) : Set ℝ) := by
    rw [← hact_eq, Finset.coe_image]
  have hbddB : BddBelow ((fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ) := by
    rw [himg_eq]; exact Finset.bddBelow _
  have hbddA : BddAbove ((fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ) := by
    rw [himg_eq]; exact Finset.bddAbove _
  constructor
  · intro hg
    let inact : Finset ι := S \ act
    let gap : ι → ℝ := fun j ↦ f j δ - finiteAffineMin S hS a b δ
    let m : ℝ := if h : inact.Nonempty then inact.inf' h gap else 1
    have hm_pos : 0 < m := by
      dsimp only [m]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]
        intro j hj
        have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
        have hj_not : j ∉ act := (Finset.mem_sdiff.mp hj).2
        have hle := PaperLib.Convex.finsetMinEnvelope_le S hS f δ hjS
        have hne : f j δ ≠ finiteAffineMin S hS a b δ := fun heq ↦
          hj_not (mem_activeMinFinset.mpr ⟨hjS, heq⟩)
        exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
      · exact one_pos
    let Bsum : ℝ := 1 + ∑ k ∈ S, |b k|
    have hB_pos : 0 < Bsum :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    let ε : ℝ := m / (2 * Bsum)
    have hε_pos : 0 < ε := div_pos hm_pos (mul_pos two_pos hB_pos)
    have h_active_at (t : ℝ) (ht : |t| ≤ ε) :
        ∃ i ∈ act, finiteAffineMin S hS a b (δ + t) = f i (δ + t) := by
      obtain ⟨i, hiS, himin⟩ := PaperLib.Convex.exists_mem_eq_finsetMinEnvelope S hS f (δ + t)
      rw [← finiteAffineMin_def] at himin
      refine ⟨i, ?_, himin.symm⟩
      by_contra hi_not
      have hi_in : i ∈ inact := Finset.mem_sdiff.mpr ⟨hiS, hi_not⟩
      obtain ⟨i₀, hi₀⟩ := hact_ne
      have hi₀S : i₀ ∈ S := (mem_activeMinFinset.mp hi₀).1
      have hi₀_eq : f i₀ δ = finiteAffineMin S hS a b δ := (mem_activeMinFinset.mp hi₀).2
      have hne_in : inact.Nonempty := ⟨i, hi_in⟩
      have hm_le : m ≤ gap i := by
        simpa only [m, hne_in, ↓reduceDIte] using Finset.inf'_le gap hi_in
      have hbi_lt : |b i| + |b i₀| < 2 * Bsum := by
        have h1 : |b i| ≤ ∑ k ∈ S, |b k| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) hiS
        have h2 : |b i₀| ≤ ∑ k ∈ S, |b k| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) hi₀S
        linarith
      have hgap : |t * (b i - b i₀)| < m := by
        calc |t * (b i - b i₀)| = |t| * |b i - b i₀| := abs_mul _ _
          _ ≤ ε * (|b i| + |b i₀|) := by
              refine mul_le_mul ht ?_ (abs_nonneg _) hε_pos.le
              simpa [sub_eq_add_neg] using abs_add_le (b i) (-b i₀)
          _ < ε * (2 * Bsum) := mul_lt_mul_of_pos_left hbi_lt hε_pos
          _ = m := by dsimp [ε]; field_simp
      have hsub : f i (δ + t) - f i₀ (δ + t) = (f i δ - f i₀ δ) - t * (b i - b i₀) := by
        simp only [f]; ring
      rw [hi₀_eq] at hsub
      have hlt_abs : t * (b i - b i₀) < m := (abs_lt.mp hgap).2
      have hlt : f i₀ (δ + t) < f i (δ + t) := by linarith only [hm_le, hlt_abs, hsub]
      have hle_i₀ : finiteAffineMin S hS a b (δ + t) ≤ f i₀ (δ + t) :=
        PaperLib.Convex.finsetMinEnvelope_le S hS f (δ + t) hi₀S
      linarith only [hlt, hle_i₀, himin]
    obtain ⟨ip, hip_act, hip_eq⟩ := h_active_at ε (abs_of_pos hε_pos).le
    obtain ⟨im, him_act, him_eq⟩ := h_active_at (-ε) (by simp [abs_of_pos hε_pos])
    have hip_val : f ip (δ + ε) = finiteAffineMin S hS a b δ + (-b ip) * ε := by
      have hact_ip : f ip δ = finiteAffineMin S hS a b δ := (mem_activeMinFinset.mp hip_act).2
      simp only [f] at hact_ip ⊢; linarith
    have him_val : f im (δ - ε) = finiteAffineMin S hS a b δ + (-b im) * (-ε) := by
      have hact_im : f im δ = finiteAffineMin S hS a b δ := (mem_activeMinFinset.mp him_act).2
      simp only [f] at hact_im ⊢; linarith
    have hgp := le_add_of_mem_scalarConcaveSuperdiff hg (δ + ε)
    have hgm := le_add_of_mem_scalarConcaveSuperdiff hg (δ - ε)
    rw [hip_eq, hip_val] at hgp
    rw [show δ - ε = δ + (-ε) by ring, him_eq, show δ + (-ε) = δ - ε by ring, him_val] at hgm
    have hle_plus : -b ip ≤ g := by nlinarith
    have hle_minus : g ≤ -b im := by nlinarith
    have hip_mem : -b ip ∈ (fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ :=
      ⟨ip, by rw [← hact_eq]; exact hip_act, rfl⟩
    have him_mem : -b im ∈ (fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ :=
      ⟨im, by rw [← hact_eq]; exact him_act, rfl⟩
    exact ⟨(csInf_le hbddB hip_mem).trans hle_plus, hle_minus.trans (le_csSup hbddA him_mem)⟩
  · rintro ⟨hlow, hhigh⟩
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := act.exists_mem_eq_inf' hact_ne fun i ↦ -b i
    obtain ⟨i₂, hi₂, hi₂_eq⟩ := act.exists_mem_eq_sup' hact_ne fun i ↦ -b i
    have hact₁ : i₁ ∈ PaperLib.Convex.activeMinSet S hS f δ := by rw [← hact_eq]; exact hi₁
    have hact₂ : i₂ ∈ PaperLib.Convex.activeMinSet S hS f δ := by rw [← hact_eq]; exact hi₂
    have hsInf_eq :
        sInf ((fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ) = -b i₁ := by
      refine le_antisymm (csInf_le hbddB ⟨i₁, hact₁, rfl⟩) (le_csInf ⟨-b i₁, i₁, hact₁, rfl⟩ ?_)
      rintro _ ⟨j, hj, rfl⟩
      rw [← hact_eq] at hj
      exact hi₁_eq.symm ▸ Finset.inf'_le (fun i ↦ -b i) hj
    have hsSup_eq :
        sSup ((fun i ↦ -b i) '' PaperLib.Convex.activeMinSet S hS f δ) = -b i₂ := by
      refine le_antisymm (csSup_le ⟨-b i₂, i₂, hact₂, rfl⟩ ?_) (le_csSup hbddA ⟨i₂, hact₂, rfl⟩)
      rintro _ ⟨j, hj, rfl⟩
      rw [← hact_eq] at hj
      exact hi₂_eq.symm ▸ Finset.le_sup' (fun i ↦ -b i) hj
    rw [hsInf_eq] at hlow
    rw [hsSup_eq] at hhigh
    exact (convex_scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ).ordConnected.out
      (mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet hact₁)
      (mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet hact₂)
      ⟨hlow, hhigh⟩

/-- Attainment of `sInf (scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ)` by an active index
`i ∈ PaperLib.Convex.activeMinSet`. -/
theorem exists_mem_activeMinSet_neg_eq_sInf_scalarConcaveSuperdiff
    {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ) (δ : ℝ) :
    ∃ i ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ,
      -b i = sInf (scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ) := by
  let act := activeMinFinset S hS a b δ
  obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
    act.exists_mem_eq_inf' (activeMinFinset_nonempty S hS a b δ) fun i ↦ -b i
  have hact_eq := coe_activeMinFinset S hS a b δ
  have hi₀_act : i₀ ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ := by
    rw [← hact_eq]; exact hi₀
  refine ⟨i₀, hi₀_act, le_antisymm ?_ ?_⟩
  · refine le_csInf
      (scalarConcaveSuperdiff_nonempty_of_concaveOn (concaveOn_finiteAffineMin S hS a b) δ) ?_
    intro g hg
    have hlow := (mem_scalarConcaveSuperdiff_finiteAffineMin_iff hS a b δ g).mp hg |>.1
    have hsne :
        ((fun i ↦ -b i) ''
          PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ).Nonempty :=
      ⟨-b i₀, i₀, hi₀_act, rfl⟩
    refine le_trans (le_csInf hsne ?_) hlow
    rintro _ ⟨j, hj, rfl⟩
    rw [← hact_eq] at hj
    exact hi₀_eq.symm ▸ Finset.inf'_le (fun i ↦ -b i) hj
  · exact csInf_le (bddBelow_scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ)
      (mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet hi₀_act)

/-- Attainment of `sSup (scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ)` by an active index
`i ∈ PaperLib.Convex.activeMinSet`. -/
theorem exists_mem_activeMinSet_neg_eq_sSup_scalarConcaveSuperdiff
    {S : Finset ι} (hS : S.Nonempty) (a b : ι → ℝ) (δ : ℝ) :
    ∃ i ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ,
      -b i = sSup (scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ) := by
  let act := activeMinFinset S hS a b δ
  obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
    act.exists_mem_eq_sup' (activeMinFinset_nonempty S hS a b δ) fun i ↦ -b i
  have hact_eq := coe_activeMinFinset S hS a b δ
  have hi₀_act : i₀ ∈ PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ := by
    rw [← hact_eq]; exact hi₀
  refine ⟨i₀, hi₀_act, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ)
      (mem_scalarConcaveSuperdiff_finiteAffineMin_of_mem_activeMinSet hi₀_act)
  · refine csSup_le
      (scalarConcaveSuperdiff_nonempty_of_concaveOn (concaveOn_finiteAffineMin S hS a b) δ) ?_
    intro g hg
    have hhigh := (mem_scalarConcaveSuperdiff_finiteAffineMin_iff hS a b δ g).mp hg |>.2
    have hsne :
        ((fun i ↦ -b i) ''
          PaperLib.Convex.activeMinSet S hS (fun j t ↦ a j - t * b j) δ).Nonempty :=
      ⟨-b i₀, i₀, hi₀_act, rfl⟩
    refine hhigh.trans (csSup_le hsne ?_)
    rintro _ ⟨j, hj, rfl⟩
    rw [← hact_eq] at hj
    exact hi₀_eq.symm ▸ Finset.le_sup' (fun i ↦ -b i) hj

/-- When every `b i` (`i ∈ S`) is strictly positive, every supergradient of
`finiteAffineMin S hS a b` is strictly negative. -/
theorem neg_of_mem_scalarConcaveSuperdiff_finiteAffineMin
    {S : Finset ι} (hS : S.Nonempty) {a b : ι → ℝ} (hb : ∀ i ∈ S, 0 < b i)
    {δ g : ℝ} (hg : g ∈ scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ) :
    g < 0 := by
  obtain ⟨i, hi_act, hi_eq⟩ := exists_mem_activeMinSet_neg_eq_sSup_scalarConcaveSuperdiff hS a b δ
  have hiS : i ∈ S := PaperLib.Convex.activeMinSet_subset S hS _ δ hi_act
  have hle : g ≤ sSup (scalarConcaveSuperdiff (finiteAffineMin S hS a b) δ) :=
    le_csSup (bddAbove_scalarConcaveSuperdiff _ δ) hg
  have hneg : -b i < 0 := neg_lt_zero.mpr (hb i hiS)
  linarith

end FiniteAffineMin

/-! ### Non-differentiable concave Bregman divergence -/

section ConcaveBregmanDiv

/-- Dadush–Koh–Natura–Végh concave Bregman divergence of `f : ℝ → ℝ` from `δ` to `δ'`:
`D_f(δ', δ) := 0` if `δ = δ'`, and `f δ + sSup ((· * (δ' - δ)) '' ∂f(δ)) - f δ'` otherwise. -/
noncomputable def concaveBregmanDiv (f : ℝ → ℝ) (δ' δ : ℝ) : ℝ :=
  if δ = δ' then 0
  else f δ + sSup ((fun g ↦ g * (δ' - δ)) '' scalarConcaveSuperdiff f δ) - f δ'

/-- Definitional formula for `PaperLib.Optimization.concaveBregmanDiv`. -/
theorem concaveBregmanDiv_def (f : ℝ → ℝ) (δ' δ : ℝ) :
    concaveBregmanDiv f δ' δ =
      if δ = δ' then 0
      else f δ + sSup ((fun g ↦ g * (δ' - δ)) '' scalarConcaveSuperdiff f δ) - f δ' := by rfl

/-- Diagonal vanishing: `concaveBregmanDiv f δ δ = 0`. -/
@[simp, grind =]
theorem concaveBregmanDiv_self (f : ℝ → ℝ) (δ : ℝ) :
    concaveBregmanDiv f δ δ = 0 := by
  simp [concaveBregmanDiv_def]

private lemma bddAbove_mul_sub_image (f : ℝ → ℝ) (δ' δ : ℝ) :
    BddAbove ((fun g ↦ g * (δ' - δ)) '' scalarConcaveSuperdiff f δ) := by
  rcases le_total δ δ' with h | h
  · have hnonneg : 0 ≤ δ' - δ := sub_nonneg.mpr h
    obtain ⟨M, hM⟩ := bddAbove_scalarConcaveSuperdiff f δ
    refine ⟨M * (δ' - δ), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact mul_le_mul_of_nonneg_right (hM hg) hnonneg
  · have hnonpos : δ' - δ ≤ 0 := sub_nonpos.mpr h
    obtain ⟨m, hm⟩ := bddBelow_scalarConcaveSuperdiff f δ
    refine ⟨m * (δ' - δ), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact mul_le_mul_of_nonpos_right (hm hg) hnonpos

/-- Left-of-base formula (`δ' < δ`): `concaveBregmanDiv f δ' δ` is attained at
`sInf (scalarConcaveSuperdiff f δ)`. -/
theorem concaveBregmanDiv_eq_of_lt {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ' δ : ℝ} (h : δ' < δ) :
    concaveBregmanDiv f δ' δ =
      f δ + sInf (scalarConcaveSuperdiff f δ) * (δ' - δ) - f δ' := by
  have hne : δ ≠ δ' := h.ne'
  have hsup :
      sSup ((fun g ↦ g * (δ' - δ)) '' scalarConcaveSuperdiff f δ) =
        sInf (scalarConcaveSuperdiff f δ) * (δ' - δ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · exact ((scalarConcaveSuperdiff_nonempty_of_concaveOn hf δ).image _)
      · rintro _ ⟨g, hg, rfl⟩
        exact mul_le_mul_of_nonpos_right (csInf_le (bddBelow_scalarConcaveSuperdiff f δ) hg)
          (sub_nonpos.mpr h.le)
    · exact le_csSup (bddAbove_mul_sub_image f δ' δ)
        ⟨sInf (scalarConcaveSuperdiff f δ), sInf_mem_scalarConcaveSuperdiff hf δ, rfl⟩
  simp only [concaveBregmanDiv_def, hne, ↓reduceIte, hsup]

/-- Right-of-base formula (`δ < δ'`): `concaveBregmanDiv f δ' δ` is attained at
`sSup (scalarConcaveSuperdiff f δ)`. -/
theorem concaveBregmanDiv_eq_of_gt {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ' δ : ℝ} (h : δ < δ') :
    concaveBregmanDiv f δ' δ =
      f δ + sSup (scalarConcaveSuperdiff f δ) * (δ' - δ) - f δ' := by
  have hne : δ ≠ δ' := h.ne
  have hsup :
      sSup ((fun g ↦ g * (δ' - δ)) '' scalarConcaveSuperdiff f δ) =
        sSup (scalarConcaveSuperdiff f δ) * (δ' - δ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · exact ((scalarConcaveSuperdiff_nonempty_of_concaveOn hf δ).image _)
      · rintro _ ⟨g, hg, rfl⟩
        exact mul_le_mul_of_nonneg_right (le_csSup (bddAbove_scalarConcaveSuperdiff f δ) hg)
          (sub_nonneg.mpr h.le)
    · exact le_csSup (bddAbove_mul_sub_image f δ' δ)
        ⟨sSup (scalarConcaveSuperdiff f δ), sSup_mem_scalarConcaveSuperdiff hf δ, rfl⟩
  simp only [concaveBregmanDiv_def, hne, ↓reduceIte, hsup]

/-- Supporting-slope lower bound for `concaveBregmanDiv`: for any `g ∈ scalarConcaveSuperdiff f δ`,
`f δ + g * (δ' - δ) - f δ' ≤ concaveBregmanDiv f δ' δ`. -/
theorem add_mul_sub_le_concaveBregmanDiv {f : ℝ → ℝ}
    {δ g : ℝ} (hg : g ∈ scalarConcaveSuperdiff f δ) (δ' : ℝ) :
    f δ + g * (δ' - δ) - f δ' ≤ concaveBregmanDiv f δ' δ := by
  rcases eq_or_ne δ δ' with rfl | hne
  · simp
  · simp only [concaveBregmanDiv_def, hne, ↓reduceIte]
    have hle := le_csSup (bddAbove_mul_sub_image f δ' δ) ⟨g, hg, rfl⟩
    linarith

/-- Global nonnegativity of `concaveBregmanDiv f δ' δ` for any globally concave `f : ℝ → ℝ`. -/
theorem concaveBregmanDiv_nonneg_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (δ' δ : ℝ) :
    0 ≤ concaveBregmanDiv f δ' δ := by
  obtain ⟨g, hg⟩ := scalarConcaveSuperdiff_nonempty_of_concaveOn hf δ
  have h1 : 0 ≤ f δ + g * (δ' - δ) - f δ' :=
    sub_nonneg.mpr (le_add_of_mem_scalarConcaveSuperdiff hg δ')
  exact h1.trans (add_mul_sub_le_concaveBregmanDiv hg δ')

end ConcaveBregmanDiv

/-! ### Nontrivial two-line piecewise-affine witness -/

section Witnesses

/-- Concrete two-branch piecewise-affine concave function `δ ↦ min (3 - 3 * δ) (7 - 5 * δ)`
with unique root at `δ* = 1` and kink at `δ = 2`. -/
def twoLineMinWitness (δ : ℝ) : ℝ :=
  finiteAffineMin (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty ![3, 7] ![3, 5] δ

/-- Pointwise evaluation `twoLineMinWitness δ = min (3 - 3 * δ) (7 - 5 * δ)`. -/
@[simp, grind =]
theorem twoLineMinWitness_apply (δ : ℝ) :
    twoLineMinWitness δ = min (3 - 3 * δ) (7 - 5 * δ) := by
  rw [twoLineMinWitness, finiteAffineMin_apply]
  apply le_antisymm
  · apply le_min
    · have h0 := Finset.inf'_le
        (fun i : Fin 2 ↦ (![3, 7] : Fin 2 → ℝ) i - δ * (![3, 5] : Fin 2 → ℝ) i)
        (Finset.mem_univ (0 : Fin 2))
      simp only [Matrix.cons_val_zero] at h0; linarith
    · have h1 := Finset.inf'_le
        (fun i : Fin 2 ↦ (![3, 7] : Fin 2 → ℝ) i - δ * (![3, 5] : Fin 2 → ℝ) i)
        (Finset.mem_univ (1 : Fin 2))
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; linarith
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith [min_le_left (3 - 3 * δ) (7 - 5 * δ)]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [min_le_right (3 - 3 * δ) (7 - 5 * δ)]

/-- The unique root of `twoLineMinWitness` is `δ = 1`. -/
theorem twoLineMinWitness_root_one : twoLineMinWitness 1 = 0 := by
  norm_num

/-- At `δ = 1`, `twoLineMinWitness` is differentiable with singleton superdifferential `{-3}`. -/
theorem scalarConcaveSuperdiff_twoLineMinWitness_one :
    scalarConcaveSuperdiff twoLineMinWitness 1 = {-3} := by
  have hact :
      PaperLib.Convex.activeMinSet (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        (fun i t ↦ (![3, 7] : Fin 2 → ℝ) i - t * (![3, 5] : Fin 2 → ℝ) i) 1 = {0} := by
    ext i
    rw [PaperLib.Convex.mem_activeMinSet_iff, ← finiteAffineMin_def]
    rw [← twoLineMinWitness, twoLineMinWitness_apply]
    fin_cases i <;> simp <;> norm_num
  ext g
  have hfun : twoLineMinWitness =
      finiteAffineMin (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty ![3, 7] ![3, 5] := rfl
  rw [hfun, mem_scalarConcaveSuperdiff_finiteAffineMin_iff, hact]
  simp only [Set.image_singleton, csInf_singleton, csSup_singleton, Set.mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- At the kink `δ = 2`, the superdifferential of `twoLineMinWitness` is `Set.Icc (-5) (-3)`. -/
theorem scalarConcaveSuperdiff_twoLineMinWitness_two :
    scalarConcaveSuperdiff twoLineMinWitness 2 = Set.Icc (-5) (-3) := by
  have hact :
      PaperLib.Convex.activeMinSet (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        (fun i t ↦ (![3, 7] : Fin 2 → ℝ) i - t * (![3, 5] : Fin 2 → ℝ) i) 2 = {0, 1} := by
    ext i
    rw [PaperLib.Convex.mem_activeMinSet_iff, ← finiteAffineMin_def]
    rw [← twoLineMinWitness, twoLineMinWitness_apply]
    fin_cases i <;> simp <;> norm_num
  have himg :
      ((fun i : Fin 2 ↦ -(![3, 5] : Fin 2 → ℝ) i) '' ({0, 1} : Set (Fin 2))) = {-5, -3} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inr rfl, by norm_num⟩
      · exact ⟨0, Or.inl rfl, by norm_num⟩
  ext g
  have hfun : twoLineMinWitness =
      finiteAffineMin (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty ![3, 7] ![3, 5] := rfl
  rw [hfun, mem_scalarConcaveSuperdiff_finiteAffineMin_iff, hact, himg]
  have hsInf : sInf ({-5, -3} : Set ℝ) = -5 := by
    refine le_antisymm (csInf_le (by norm_num) (Set.mem_insert _ _))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    rintro y (rfl | rfl) <;> norm_num
  have hsSup : sSup ({-5, -3} : Set ℝ) = -3 := by
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
      (le_csSup (by norm_num) (Or.inr rfl))
    rintro y (rfl | rfl) <;> norm_num
  rw [hsInf, hsSup, Set.mem_Icc]

/-- At `(δ' = 1, δ = 2)`, `concaveBregmanDiv twoLineMinWitness 1 2 = 2`. -/
theorem concaveBregmanDiv_twoLineMinWitness_one_two :
    concaveBregmanDiv twoLineMinWitness 1 2 = 2 := by
  have hconc : ConcaveOn ℝ Set.univ twoLineMinWitness :=
    concaveOn_finiteAffineMin Finset.univ Finset.univ_nonempty ![3, 7] ![3, 5]
  rw [concaveBregmanDiv_eq_of_lt hconc (by norm_num), scalarConcaveSuperdiff_twoLineMinWitness_two,
    csInf_Icc (by norm_num)]
  norm_num

/-- At `(δ' = 2, δ = 1)`, `concaveBregmanDiv twoLineMinWitness 2 1 = 0`. -/
theorem concaveBregmanDiv_twoLineMinWitness_two_one :
    concaveBregmanDiv twoLineMinWitness 2 1 = 0 := by
  have hconc : ConcaveOn ℝ Set.univ twoLineMinWitness :=
    concaveOn_finiteAffineMin Finset.univ Finset.univ_nonempty ![3, 7] ![3, 5]
  rw [concaveBregmanDiv_eq_of_gt hconc (by norm_num), scalarConcaveSuperdiff_twoLineMinWitness_one,
    csSup_singleton]
  norm_num

/-- At `(δ' = 3, δ = 1)`, `concaveBregmanDiv twoLineMinWitness 3 1 = 2`. -/
theorem concaveBregmanDiv_twoLineMinWitness_three_one :
    concaveBregmanDiv twoLineMinWitness 3 1 = 2 := by
  have hconc : ConcaveOn ℝ Set.univ twoLineMinWitness :=
    concaveOn_finiteAffineMin Finset.univ Finset.univ_nonempty ![3, 7] ![3, 5]
  rw [concaveBregmanDiv_eq_of_gt hconc (by norm_num), scalarConcaveSuperdiff_twoLineMinWitness_one,
    csSup_singleton]
  norm_num

end Witnesses

end PaperLib.Optimization
