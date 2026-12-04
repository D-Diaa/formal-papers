/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.TorusUnitary.TorusChar
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.BigOperators

/-!
# Group Random Walks, Coset Markov Averages, and Torus Equidistribution

This module develops finitely supported probability distributions and iterated convolution powers
on groups, the Cesàro mean ergodic theorem for generating random walks on finite-index right-coset
quotients, and the contragredient `GL_N(ℤ)`-action and character Cesàro averages on
`PaperLib.TorusChar N`.

## Main definitions

* `PaperLib.Group.IsProbFinsupp`, `PaperLib.Group.IsSymmetricFinsupp`,
  `PaperLib.Group.IsGeneratingProbFinsupp`, and `PaperLib.Group.IsSymmetricGeneratingProbFinsupp`:
  finitely supported (symmetric, generating) probability distributions on groups.
* `PaperLib.Group.finsuppConv`, `PaperLib.Group.iteratedConv`, and
  `PaperLib.Group.cesaroProbFinsupp`: finitely supported convolution, iterated convolution powers,
  and Cesàro-averaged probability distributions.
* `PaperLib.Group.rightCosetAverage`: uniform average of a left-invariant function over finite-index
  right cosets.
* `PaperLib.TorusChar.glIntAct`, `PaperLib.TorusChar.glStarAct`,
  `PaperLib.TorusChar.charStabilizer`, `PaperLib.TorusChar.charCosetAverage`, and
  `PaperLib.TorusChar.charCesaroAvg`: the `GL_N(ℤ)`-action on `ℤ^N`, the contragredient action on
  `PaperLib.TorusChar N`, character stabilizers, and Cesàro averages.
* `PaperLib.TorusChar.BenoistQuintTorusEquidistribution`: predicate asserting the infinite-index
  Benoist–Quint torus character equidistribution property.

## Main results

* `PaperLib.Group.exists_isSymmetricGeneratingProbFinsupp_of_fg`: existence of a finitely supported
  symmetric generating probability distribution on every finitely generated group.
* `PaperLib.Group.tendsto_cesaro_complex` and `PaperLib.Group.tendsto_cesaro_rightCoset_avg`:
  complex Cesàro convergence and the unconditional Cesàro ergodic theorem on finite-index
  right-coset spaces.
* `PaperLib.TorusChar.tendsto_charCesaroAvg_of_index_ne_zero`,
  `PaperLib.TorusChar.tendsto_charCesaroAvg_of_benoistQuintTorusEquidistribution`, and
  `PaperLib.TorusChar.benoistQuintTorusEquidistribution_of_measure_equidistribution`: unconditional
  finite-index character equidistribution, unified equidistribution, and deduction from
  continuous-observable Haar equidistribution.

## References

* P. Diaconis, *Group Representations in Probability and Statistics*, Institute of Mathematical
  Statistics, Hayward, CA, 1988, doi:10.1214/lnms/1215467407.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press,
  2008, doi:10.1017/cbo9780511542749.
* U. Krengel, *Ergodic Theorems*, Walter de Gruyter, Berlin, 1985, doi:10.1515/9783110844641.
* Y. Kawada and K. Itô, "On the Probability Distribution on a Compact Group. I", *Proceedings of
  the Physico-Mathematical Society of Japan. 3rd Series*, 1940, doi:10.11429/ppmsj1919.22.12_977.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology InnerProductSpace

namespace PaperLib

/-! ### Finitely Supported Probability Distributions and Convolution -/

namespace Group

section ProbFinsupp

variable {G : Type*}

/-- A finitely supported real-valued function `μ : G →₀ ℝ` is a probability distribution if all
weights are nonnegative and sum to `1`. -/
def IsProbFinsupp (μ : G →₀ ℝ) : Prop :=
  (∀ g, 0 ≤ μ g) ∧ μ.sum (fun _ r ↦ r) = 1

/-- Definitional expansion of `IsProbFinsupp`. -/
theorem isProbFinsupp_def (μ : G →₀ ℝ) :
    IsProbFinsupp μ = ((∀ g, 0 ≤ μ g) ∧ μ.sum (fun _ r ↦ r) = 1) := by rfl

@[grind =]
theorem isProbFinsupp_iff (μ : G →₀ ℝ) :
    IsProbFinsupp μ ↔ (∀ g, 0 ≤ μ g) ∧ μ.sum (fun _ r ↦ r) = 1 := Iff.rfl

theorem IsProbFinsupp.nonneg {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) (g : G) : 0 ≤ μ g := hμ.1 g

theorem IsProbFinsupp.sum_eq_one {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) :
    μ.sum (fun _ r ↦ r) = 1 := hμ.2

/-- Every probability distribution has nonempty support. -/
theorem IsProbFinsupp.support_nonempty {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) :
    μ.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum : μ.sum (fun _ r ↦ r) = 0 := by rw [Finsupp.sum, h, Finset.sum_empty]
  linarith [hμ.sum_eq_one]

/-- Every weight of a probability distribution is at most `1`. -/
theorem IsProbFinsupp.le_one {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) (g : G) : μ g ≤ 1 := by
  by_cases hg : g ∈ μ.support
  · exact (Finset.single_le_sum (f := fun x ↦ μ x) (fun x _ ↦ hμ.nonneg x) hg).trans_eq
      hμ.sum_eq_one
  · rw [Finsupp.notMem_support_iff.mp hg]; norm_num

/-- A point mass at any element `g : G` is a probability distribution. -/
theorem isProbFinsupp_single (g : G) : IsProbFinsupp (Finsupp.single g (1 : ℝ)) := by
  refine ⟨fun x ↦ ?_, by simp⟩
  classical
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

/-- The point mass at `1` is a probability distribution. -/
theorem isProbFinsupp_single_one [One G] : IsProbFinsupp (Finsupp.single (1 : G) (1 : ℝ)) :=
  isProbFinsupp_single (1 : G)

/-- The zero finitely supported function is not a probability distribution. -/
theorem not_isProbFinsupp_zero : ¬ IsProbFinsupp (0 : G →₀ ℝ) := fun h ↦ by
  have hsum : (0 : G →₀ ℝ).sum (fun _ r ↦ r) = 0 := by simp
  linarith [h.sum_eq_one]

/-- A finitely supported real-valued function `μ : G →₀ ℝ` is symmetric if `μ g⁻¹ = μ g` for every
`g : G`. -/
def IsSymmetricFinsupp [Inv G] (μ : G →₀ ℝ) : Prop :=
  ∀ g, μ g⁻¹ = μ g

/-- Definitional expansion of `IsSymmetricFinsupp`. -/
theorem isSymmetricFinsupp_def [Inv G] (μ : G →₀ ℝ) :
    IsSymmetricFinsupp μ = (∀ g, μ g⁻¹ = μ g) := by rfl

@[grind =]
theorem isSymmetricFinsupp_iff [Inv G] (μ : G →₀ ℝ) :
    IsSymmetricFinsupp μ ↔ ∀ g, μ g⁻¹ = μ g := Iff.rfl

/-- The point mass at `1` is symmetric in any group. -/
theorem isSymmetricFinsupp_single_one [Group G] :
    IsSymmetricFinsupp (Finsupp.single (1 : G) (1 : ℝ)) := fun g ↦ by
  classical
  simp only [Finsupp.single_apply, eq_comm (a := (1 : G)), inv_eq_one]

/-- Witness that `IsSymmetricFinsupp` is not vacuous: on `Multiplicative ℤ`, the point mass at
`Multiplicative.ofAdd 1` is a probability distribution that is not symmetric. -/
theorem exists_not_isSymmetricFinsupp :
    ∃ μ : Multiplicative ℤ →₀ ℝ, IsProbFinsupp μ ∧ ¬ IsSymmetricFinsupp μ := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  refine ⟨Finsupp.single g (1 : ℝ), isProbFinsupp_single g, fun h ↦ ?_⟩
  have hg := h g
  have hne : g ≠ g⁻¹ := fun heq ↦ by
    have h1 := congrArg Multiplicative.toAdd heq; simp [g] at h1
  classical
  simp only [Finsupp.single_apply, hne, ↓reduceIte] at hg
  norm_num at hg

/-- A probability distribution `μ : G →₀ ℝ` on a group `G` is generating if its support generates
`G` as a submonoid. -/
def IsGeneratingProbFinsupp [Group G] (μ : G →₀ ℝ) : Prop :=
  IsProbFinsupp μ ∧ Submonoid.closure (μ.support : Set G) = ⊤

/-- Definitional expansion of `IsGeneratingProbFinsupp`. -/
theorem isGeneratingProbFinsupp_def [Group G] (μ : G →₀ ℝ) :
    IsGeneratingProbFinsupp μ =
      (IsProbFinsupp μ ∧ Submonoid.closure (μ.support : Set G) = ⊤) := by rfl

@[simp, grind =]
theorem isGeneratingProbFinsupp_iff [Group G] (μ : G →₀ ℝ) :
    IsGeneratingProbFinsupp μ ↔
      IsProbFinsupp μ ∧ Submonoid.closure (μ.support : Set G) = ⊤ := Iff.rfl

theorem IsGeneratingProbFinsupp.isProbFinsupp [Group G] {μ : G →₀ ℝ}
    (hμ : IsGeneratingProbFinsupp μ) : IsProbFinsupp μ := hμ.1

/-- The support of a generating probability distribution generates `G` as a subgroup. -/
theorem IsGeneratingProbFinsupp.subgroup_closure_eq_top [Group G] {μ : G →₀ ℝ}
    (hμ : IsGeneratingProbFinsupp μ) : Subgroup.closure (μ.support : Set G) = ⊤ :=
  Subgroup.closure_eq_top_of_mclosure_eq_top hμ.2

/-- A probability distribution `μ : G →₀ ℝ` on a group `G` is symmetric generating if it is both
generating and symmetric. -/
def IsSymmetricGeneratingProbFinsupp [Group G] (μ : G →₀ ℝ) : Prop :=
  IsGeneratingProbFinsupp μ ∧ IsSymmetricFinsupp μ

/-- Definitional expansion of `IsSymmetricGeneratingProbFinsupp`. -/
theorem isSymmetricGeneratingProbFinsupp_def [Group G] (μ : G →₀ ℝ) :
    IsSymmetricGeneratingProbFinsupp μ =
      (IsGeneratingProbFinsupp μ ∧ IsSymmetricFinsupp μ) := by rfl

@[simp, grind =]
theorem isSymmetricGeneratingProbFinsupp_iff [Group G] (μ : G →₀ ℝ) :
    IsSymmetricGeneratingProbFinsupp μ ↔
      IsGeneratingProbFinsupp μ ∧ IsSymmetricFinsupp μ := Iff.rfl

/-- Every finitely generated group admits a finitely supported symmetric generating probability
distribution. -/
theorem exists_isSymmetricGeneratingProbFinsupp_of_fg [Group G] [_root_.Group.FG G] :
    ∃ μ : G →₀ ℝ, IsSymmetricGeneratingProbFinsupp μ := by
  classical
  obtain ⟨S, hS⟩ := _root_.Group.exists_of_isMulFG G
  let T : Finset G := insert (1 : G) (S ∪ S.image Inv.inv)
  have hT_pos : (0 : ℝ) < (T.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨1, Finset.mem_insert_self 1 _⟩)
  have hT_inv : ∀ g, g⁻¹ ∈ T ↔ g ∈ T := fun g ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h1 | hg | ⟨x, hx, hxeq⟩)
      · exact Or.inl (inv_eq_one.mp h1)
      · exact Or.inr (Or.inr ⟨g⁻¹, hg, inv_inv g⟩)
      · exact Or.inr (Or.inl (inv_injective hxeq ▸ hx))
    · rintro (rfl | hg | ⟨x, hx, rfl⟩)
      · exact Or.inl inv_one
      · exact Or.inr (Or.inr ⟨g, hg, rfl⟩)
      · exact Or.inr (Or.inl (by rwa [inv_inv]))
  let μ : G →₀ ℝ := Finsupp.onFinset T (fun g ↦ if g ∈ T then (T.card : ℝ)⁻¹ else 0)
    fun g hg ↦ by by_contra hnot; exact hg (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
  have hμ_supp : μ.support = T := by
    ext g; simp only [Finsupp.mem_support_iff, μ, Finsupp.onFinset_apply]
    by_cases hg : g ∈ T <;> simp [hg, inv_ne_zero hT_pos.ne']
  refine ⟨μ, ⟨⟨fun g ↦ ?_, ?_⟩, ?_⟩, fun g ↦ by simp only [μ, Finsupp.onFinset_apply, hT_inv g]⟩
  · change 0 ≤ if g ∈ T then (T.card : ℝ)⁻¹ else 0
    split_ifs
    · exact inv_nonneg.mpr hT_pos.le
    · exact le_rfl
  · rw [Finsupp.sum, hμ_supp]
    have hsum : ∑ g ∈ T, μ g = ∑ _g ∈ T, (T.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun g hg ↦ by simp [μ, hg]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  · rw [hμ_supp, eq_top_iff]
    intro g _
    have hinv_closed : ∀ y, y ∈ Submonoid.closure (T : Set G) →
        y⁻¹ ∈ Submonoid.closure (T : Set G) := fun y hy ↦ by
      induction hy using Submonoid.closure_induction with
      | mem z hz => exact Submonoid.subset_closure ((hT_inv z).mpr hz)
      | one => rw [inv_one]; exact Submonoid.one_mem _
      | mul _ _ _ _ ha hb => rw [mul_inv_rev]; exact Submonoid.mul_mem _ hb ha
    have hmem_T : ∀ x, x ∈ Subgroup.closure (S : Set G) → x ∈ Submonoid.closure (T : Set G) :=
      fun x hx ↦ by
        induction hx using Subgroup.closure_induction with
        | mem y hy => exact Submonoid.subset_closure (by simp [T, hy])
        | one => exact Submonoid.one_mem _
        | mul _ _ _ _ ha hb => exact Submonoid.mul_mem _ ha hb
        | inv y _ hy => exact hinv_closed y hy
    exact hmem_T g (hS.symm ▸ Subgroup.mem_top g)

end ProbFinsupp

section Convolution

variable {G : Type*}

/-- Convolution of two finitely supported real-valued functions on a monoid `G`:
`(finsuppConv μ ν) = ∑ g, ∑ h, (μ g * ν h) • δ_{g * h}`. -/
noncomputable def finsuppConv [Monoid G] (μ ν : G →₀ ℝ) : G →₀ ℝ :=
  μ.sum fun g r ↦ ν.sum fun h s ↦ Finsupp.single (g * h) (r * s)

/-- Definitional formula for finitely supported convolution `finsuppConv`. -/
theorem finsuppConv_def [Monoid G] (μ ν : G →₀ ℝ) :
    finsuppConv μ ν = μ.sum fun g r ↦ ν.sum fun h s ↦ Finsupp.single (g * h) (r * s) := by rfl

/-- Evaluating a weighted sum against a convolution `finsuppConv μ ν` reduces to a double sum. -/
theorem finsuppConv_sum_apply [Monoid G] {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (μ ν : G →₀ ℝ) (f : G → M) :
    (finsuppConv μ ν).sum (fun g r ↦ r • f g) =
      μ.sum fun g r ↦ ν.sum fun h s ↦ (r * s) • f (g * h) := by
  let φ : (G →₀ ℝ) →+ M :=
    { toFun := fun ξ ↦ ξ.sum (fun g r ↦ r • f g)
      map_zero' := by simp
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _)
        (fun _ _ _ ↦ add_smul _ _ _) }
  change φ (finsuppConv μ ν) = _
  rw [finsuppConv_def, map_finsuppSum]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun h _ ↦
    Finsupp.sum_single_index (h := fun x r ↦ r • f x) (zero_smul ℝ (f (g * h)))

@[simp, grind =]
theorem finsuppConv_one_left [Monoid G] (μ : G →₀ ℝ) :
    finsuppConv (Finsupp.single (1 : G) (1 : ℝ)) μ = μ := by
  rw [finsuppConv_def, Finsupp.sum_single_index (by simp)]
  simp only [one_mul, Finsupp.sum_single]

@[simp, grind =]
theorem finsuppConv_one_right [Monoid G] (μ : G →₀ ℝ) :
    finsuppConv μ (Finsupp.single (1 : G) (1 : ℝ)) = μ := by
  rw [finsuppConv_def]
  have hinner : ∀ g : G, ∀ r : ℝ,
      (Finsupp.single (1 : G) (1 : ℝ)).sum (fun h s ↦ Finsupp.single (g * h) (r * s)) =
        Finsupp.single g r := fun g r ↦ by
    rw [Finsupp.sum_single_index (by simp), mul_one, mul_one]
  simp only [hinner, Finsupp.sum_single]

/-- Finitely supported convolution is associative on any monoid. -/
theorem finsuppConv_assoc [Monoid G] (μ ν ξ : G →₀ ℝ) :
    finsuppConv (finsuppConv μ ν) ξ = finsuppConv μ (finsuppConv ν ξ) := by
  let L : (G →₀ ℝ) →+ (G →₀ ℝ) :=
    { toFun := fun ρ ↦ finsuppConv ρ ξ
      map_zero' := by simp [finsuppConv_def]
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add] }
  calc
    finsuppConv (finsuppConv μ ν) ξ = L (finsuppConv μ ν) := rfl
    _ = μ.sum fun g r ↦ ν.sum fun h s ↦ L (Finsupp.single (g * h) (r * s)) := by
        rw [finsuppConv_def, map_finsuppSum]
        exact Finsupp.sum_congr fun _ _ ↦ map_finsuppSum L _ _
    _ = μ.sum fun g r ↦ ν.sum fun h s ↦
          ξ.sum fun k t ↦ Finsupp.single (g * (h * k)) (r * (s * t)) :=
        Finsupp.sum_congr fun g _ ↦ Finsupp.sum_congr fun h _ ↦ by
          change finsuppConv (Finsupp.single (g * h) (μ g * ν h)) ξ = _
          rw [finsuppConv_def, Finsupp.sum_single_index (by simp)]
          exact Finsupp.sum_congr fun _ _ ↦ by rw [mul_assoc, mul_assoc]
    _ = finsuppConv μ (finsuppConv ν ξ) :=
        Finsupp.sum_congr fun g _ ↦ by
          have hstep := finsuppConv_sum_apply ν ξ (fun x ↦ Finsupp.single (g * x) (μ g))
          simpa only [Finsupp.smul_single, smul_eq_mul, mul_comm (μ g)] using hstep.symm

/-- Pointwise evaluation formula for `finsuppConv`. -/
theorem finsuppConv_apply [Monoid G] [DecidableEq G] (μ ν : G →₀ ℝ) (x : G) :
    finsuppConv μ ν x = μ.sum fun g r ↦ ν.sum fun h s ↦ if g * h = x then r * s else 0 := by
  rw [finsuppConv_def, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [Finsupp.sum_apply]
  exact Finsupp.sum_congr fun _ _ ↦ Finsupp.single_apply

/-- Convolution of two probability distributions is a probability distribution. -/
theorem IsProbFinsupp.finsuppConv [Monoid G] {μ ν : G →₀ ℝ}
    (hμ : IsProbFinsupp μ) (hν : IsProbFinsupp ν) :
    IsProbFinsupp (finsuppConv μ ν) := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [finsuppConv_apply]
    refine Finsupp.sum_nonneg fun g _ ↦ Finsupp.sum_nonneg fun h _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hμ.nonneg g) (hν.nonneg h)
    · exact le_rfl
  · have h := finsuppConv_sum_apply μ ν (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [h]
    have hinner : μ.sum (fun _ r ↦ ν.sum fun _ s ↦ r * s) = μ.sum fun _ r ↦ r :=
      Finsupp.sum_congr fun _ _ ↦ by
        rw [Finsupp.sum, ← Finset.mul_sum, show ∑ x ∈ ν.support, ν x = 1 from hν.sum_eq_one,
          mul_one]
    rw [hinner, hμ.sum_eq_one]

/-- Reversal identity for symmetric convolutions: if `μ` and `ν` are symmetric on a group `G`,
then `(finsuppConv μ ν) x⁻¹ = (finsuppConv ν μ) x`. -/
theorem finsuppConv_inv_of_isSymmetricFinsupp [Group G] {μ ν : G →₀ ℝ}
    (hμ : IsSymmetricFinsupp μ) (hν : IsSymmetricFinsupp ν) (x : G) :
    finsuppConv μ ν x⁻¹ = finsuppConv ν μ x := by
  classical
  rw [finsuppConv_apply, finsuppConv_apply]
  have hsupp : ∀ {ρ : G →₀ ℝ}, IsSymmetricFinsupp ρ → ρ.support.image Inv.inv = ρ.support :=
    fun hρ ↦ by
      ext g; simp only [Finset.mem_image, Finsupp.mem_support_iff]
      exact ⟨fun ⟨y, hy, hyEq⟩ ↦ hyEq ▸ (hρ y).symm ▸ hy,
        fun hg ↦ ⟨g⁻¹, (hρ g).symm ▸ hg, inv_inv g⟩⟩
  simp only [Finsupp.sum]
  calc
    ∑ g ∈ μ.support, ∑ h ∈ ν.support, (if g * h = x⁻¹ then μ g * ν h else 0)
        = ∑ g ∈ μ.support.image Inv.inv, ∑ h ∈ ν.support.image Inv.inv,
            (if g * h = x⁻¹ then μ g * ν h else 0) := by rw [hsupp hμ, hsupp hν]
    _ = ∑ g ∈ μ.support, ∑ h ∈ ν.support, (if h * g = x then ν h * μ g else 0) := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ inv_injective hab)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ inv_injective hab)]
          exact Finset.sum_congr rfl fun h _ ↦ by
            rw [hμ g, hν h, mul_comm (μ g) (ν h), ← mul_inv_rev, inv_inj]
    _ = ∑ h ∈ ν.support, ∑ g ∈ μ.support, (if h * g = x then ν h * μ g else 0) := Finset.sum_comm

/-- Convolution of two commuting symmetric functions on a group is symmetric. -/
theorem IsSymmetricFinsupp.finsuppConv_of_comm [Group G] {μ ν : G →₀ ℝ}
    (hμ : IsSymmetricFinsupp μ) (hν : IsSymmetricFinsupp ν)
    (hcomm : finsuppConv ν μ = finsuppConv μ ν) :
    IsSymmetricFinsupp (finsuppConv μ ν) := fun x ↦ by
  rw [finsuppConv_inv_of_isSymmetricFinsupp hμ hν, hcomm]

/-- Iterated convolution powers of `μ : G →₀ ℝ`: `iteratedConv μ 0 = δ_1` and
`iteratedConv μ (n + 1) = finsuppConv (iteratedConv μ n) μ`. -/
noncomputable def iteratedConv [Monoid G] (μ : G →₀ ℝ) : ℕ → (G →₀ ℝ)
  | 0 => Finsupp.single 1 1
  | n + 1 => finsuppConv (iteratedConv μ n) μ

@[simp, grind =]
theorem iteratedConv_zero [Monoid G] (μ : G →₀ ℝ) :
    iteratedConv μ 0 = Finsupp.single 1 1 := by rfl

@[simp, grind =]
theorem iteratedConv_succ [Monoid G] (μ : G →₀ ℝ) (n : ℕ) :
    iteratedConv μ (n + 1) = finsuppConv (iteratedConv μ n) μ := by rfl

@[grind =]
theorem iteratedConv_one [Monoid G] (μ : G →₀ ℝ) : iteratedConv μ 1 = μ := by
  simp [iteratedConv_succ, iteratedConv_zero]

/-- Iterated convolution powers turn addition of exponents into convolution. -/
theorem iteratedConv_add [Monoid G] (μ : G →₀ ℝ) (m n : ℕ) :
    iteratedConv μ (m + n) = finsuppConv (iteratedConv μ m) (iteratedConv μ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, iteratedConv_succ, iteratedConv_succ, ih, finsuppConv_assoc]

/-- Left-step recursion `μ^{*(n + 1)} = μ * μ^{*n}`. -/
theorem iteratedConv_succ_left [Monoid G] (μ : G →₀ ℝ) (n : ℕ) :
    iteratedConv μ (n + 1) = finsuppConv μ (iteratedConv μ n) := by
  rw [Nat.add_comm, iteratedConv_add, iteratedConv_one]

/-- Every convolution power of a probability distribution is a probability distribution. -/
theorem IsProbFinsupp.iteratedConv [Monoid G] {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) (n : ℕ) :
    IsProbFinsupp (Group.iteratedConv μ n) := by
  induction n with
  | zero => exact isProbFinsupp_single_one
  | succ _ ih => exact ih.finsuppConv hμ

/-- Every convolution power of a symmetric finitely supported function is symmetric. -/
theorem IsSymmetricFinsupp.iteratedConv [Group G] {μ : G →₀ ℝ} (hμ : IsSymmetricFinsupp μ)
    (n : ℕ) : IsSymmetricFinsupp (Group.iteratedConv μ n) := by
  induction n with
  | zero => exact isSymmetricFinsupp_single_one
  | succ n ih => exact ih.finsuppConv_of_comm hμ (iteratedConv_succ_left μ n).symm

/-- The `n`-th Cesàro average of the positive convolution powers `μ^{*1}, ..., μ^{*n}`:
`cesaroProbFinsupp μ n = n⁻¹ • ∑ j ∈ Icc 1 n, iteratedConv μ j`. -/
noncomputable def cesaroProbFinsupp [Monoid G] (μ : G →₀ ℝ) (n : ℕ) : G →₀ ℝ :=
  ((n : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 n, iteratedConv μ j

/-- Definitional formula for `cesaroProbFinsupp`. -/
theorem cesaroProbFinsupp_def [Monoid G] (μ : G →₀ ℝ) (n : ℕ) :
    cesaroProbFinsupp μ n = ((n : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 n, iteratedConv μ j := by rfl

/-- Evaluating a weighted sum against `cesaroProbFinsupp μ n` equals the Cesàro average of the
weighted sums against `iteratedConv μ j` for `1 ≤ j ≤ n`. -/
theorem cesaroProbFinsupp_sum_smul [Monoid G] {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (μ : G →₀ ℝ) (n : ℕ) (f : G → M) :
    (cesaroProbFinsupp μ n).sum (fun g r ↦ r • f g) =
      ((n : ℝ)⁻¹) • ∑ j ∈ Finset.Icc 1 n, (iteratedConv μ j).sum (fun g r ↦ r • f g) := by
  let φ : (G →₀ ℝ) →ₗ[ℝ] M :=
    { toFun := fun ξ ↦ ξ.sum (fun g r ↦ r • f g)
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _)
        (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply]
        rw [Finsupp.sum_of_support_subset (c • ξ) Finsupp.support_smul (fun g r ↦ r • f g)
          (fun _ _ ↦ zero_smul _ _), Finsupp.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul] }
  change φ (cesaroProbFinsupp μ n) = _
  rw [cesaroProbFinsupp_def, map_smul, map_sum]; rfl

/-- For every `0 < n`, the `n`-th Cesàro average of a probability distribution is a probability
distribution. -/
theorem IsProbFinsupp.cesaroProbFinsupp [Monoid G] {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ)
    {n : ℕ} (hn : 0 < n) : IsProbFinsupp (Group.cesaroProbFinsupp μ n) := by
  refine ⟨fun g ↦ ?_, ?_⟩
  · rw [cesaroProbFinsupp_def, Finsupp.smul_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
    let ev : (G →₀ ℝ) →+ ℝ := Finsupp.applyAddHom g
    change 0 ≤ ev (∑ j ∈ Finset.Icc 1 n, Group.iteratedConv μ j)
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ (hμ.iteratedConv j).nonneg g
  · have h := cesaroProbFinsupp_sum_smul μ n (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [h, Finset.sum_congr rfl fun j _ ↦ (hμ.iteratedConv j).sum_eq_one]
    simp [inv_mul_cancel₀ hnR]

end Convolution

/-! ### Cesàro Convergence and Finite-Index Coset Ergodic Theorem -/

section CesaroLimits

/-- **Cesàro convergence for complex sequences**: if `u n → L` in `ℂ`, then the shifted Cesàro
averages `n⁻¹ * ∑ j ∈ Icc 1 n, u j` also converge to `L`. -/
theorem tendsto_cesaro_complex {u : ℕ → ℂ} {L : ℂ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, u j) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  let B : ℝ := ∑ j ∈ Finset.Icc 1 N, ‖u j - L‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max (max N 1) M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left N 1).trans ((le_max_left _ M).trans hn)
  have h1n : 1 ≤ n := (le_max_right N 1).trans ((le_max_left _ M).trans hn)
  have hMn : M ≤ n := (le_max_right _ M).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1n)
  rw [dist_eq_norm]
  have hdiff : ((n : ℂ)⁻¹) * (∑ j ∈ Finset.Icc 1 n, u j) - L =
      ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, (u j - L) := by
    have hconst : ∑ _j ∈ Finset.Icc 1 n, L = (n : ℂ) * L := by simp
    rw [Finset.sum_sub_distrib, hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hsplit : ∑ j ∈ Finset.Icc 1 n, ‖u j - L‖ = B + ∑ j ∈ Finset.Icc (N + 1) n, ‖u j - L‖ := by
    by_cases hN0 : N = 0
    · subst hN0; simp [B]
    · have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) n = Finset.Icc 1 n := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
  have htail : ∑ j ∈ Finset.Icc (N + 1) n, ‖u j - L‖ ≤ (n : ℝ) * (ε / 2) :=
    (Finset.sum_le_sum fun j hj ↦ (dist_eq_norm (u j) L ▸ hN j (by
      simp only [Finset.mem_Icc] at hj; omega)).le).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)) (half_pos hε).le
  have hB_lt : (n : ℝ)⁻¹ * B < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
    linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr hMn))]
  have hstep1 : (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.Icc 1 n, (u j - L)‖ ≤
      (n : ℝ)⁻¹ * B + (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (N + 1) n, ‖u j - L‖ := by
    rw [← mul_add, ← hsplit]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
  have hstep2 : (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (N + 1) n, ‖u j - L‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  linarith

end CesaroLimits

section FiniteIndexMarkov

variable {G : Type*} [Group G]

private def rightCosetAct (H : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (fun x ↦ x * g) fun _ _ hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢; simpa [mul_assoc] using hxy

private lemma rightCosetAct_one (H : Subgroup G) (q : Quotient (QuotientGroup.rightRel H)) :
    rightCosetAct H 1 q = q := by
  induction q using Quotient.inductionOn with | h x => simp [rightCosetAct]

private lemma rightCosetAct_mul (H : Subgroup G) (g₁ g₂ : G)
    (q : Quotient (QuotientGroup.rightRel H)) :
    rightCosetAct H (g₁ * g₂) q = rightCosetAct H g₂ (rightCosetAct H g₁ q) := by
  induction q using Quotient.inductionOn with | h x => simp [rightCosetAct, mul_assoc]

private def rightCosetActEquiv (H : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) where
  toFun := rightCosetAct H g
  invFun := rightCosetAct H g⁻¹
  left_inv q := by rw [← rightCosetAct_mul, mul_inv_cancel, rightCosetAct_one]
  right_inv q := by rw [← rightCosetAct_mul, inv_mul_cancel, rightCosetAct_one]

private noncomputable def rightCosetShiftOp (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (g : G) :
    EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)) →L[ℂ]
      EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun φ ↦ WithLp.toLp 2 (fun q ↦ φ (rightCosetAct H g q)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma norm_rightCosetShiftOp_apply (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (g : G)
    (φ : EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H))) :
    ‖rightCosetShiftOp H g φ‖ = ‖φ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (rightCosetActEquiv H g) _ _ fun _ ↦ rfl

private noncomputable def rightCosetMarkovOp (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (μ : G →₀ ℝ) :
    EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)) →L[ℂ]
      EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)) :=
  μ.sum fun g r ↦ (r : ℂ) • rightCosetShiftOp H g

private lemma rightCosetMarkovOp_apply (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (μ : G →₀ ℝ)
    (φ : EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)))
    (q : Quotient (QuotientGroup.rightRel H)) :
    rightCosetMarkovOp H μ φ q = μ.sum fun g r ↦ (r : ℂ) * φ (rightCosetAct H g q) := by
  let ev : EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)) →+ ℂ :=
    ⟨⟨fun ψ ↦ ψ q, rfl⟩, fun _ _ ↦ rfl⟩
  change ev (rightCosetMarkovOp H μ φ) = _
  rw [rightCosetMarkovOp, Finsupp.sum, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma norm_rightCosetMarkovOp_le_one (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] {μ : G →₀ ℝ} (hμ : IsProbFinsupp μ) :
    ‖rightCosetMarkovOp H μ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  rw [one_mul, rightCosetMarkovOp, Finsupp.sum, sum_apply]
  calc
    ‖∑ g ∈ μ.support, ((μ g : ℂ) • rightCosetShiftOp H g) φ‖
        ≤ ∑ g ∈ μ.support, ‖((μ g : ℂ) • rightCosetShiftOp H g) φ‖ := norm_sum_le _ _
    _ = ∑ g ∈ μ.support, μ g * ‖φ‖ := Finset.sum_congr rfl fun g _ ↦ by
          rw [smul_apply, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (hμ.nonneg g), norm_rightCosetShiftOp_apply]
    _ = (∑ g ∈ μ.support, μ g) * ‖φ‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖φ‖ := by rw [show ∑ g ∈ μ.support, μ g = 1 from hμ.sum_eq_one, one_mul]

private lemma rightCosetMarkovOp_iterate_apply (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (μ : G →₀ ℝ) (j : ℕ)
    (φ : EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H)))
    (q : Quotient (QuotientGroup.rightRel H)) :
    ((rightCosetMarkovOp H μ)^[j] φ) q =
      (iteratedConv μ j).sum fun g r ↦ (r : ℂ) * φ (rightCosetAct H g q) := by
  induction j generalizing q with
  | zero => simp [iteratedConv_zero, rightCosetAct_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply', rightCosetMarkovOp_apply, iteratedConv_succ_left]
    have hsum' : (finsuppConv μ (iteratedConv μ j)).sum
        (fun g r ↦ (r : ℂ) * φ (rightCosetAct H g q)) =
        μ.sum fun g r ↦ (iteratedConv μ j).sum fun h s ↦
          ((r * s : ℝ) : ℂ) * φ (rightCosetAct H (g * h) q) := by
      simpa only [Complex.real_smul] using
        finsuppConv_sum_apply μ (iteratedConv μ j) (fun g ↦ φ (rightCosetAct H g q))
    rw [hsum']
    refine Finsupp.sum_congr fun g _ ↦ ?_
    rw [ih (rightCosetAct H g q), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Complex.ofReal_mul, mul_assoc, rightCosetAct_mul]

private lemma fixed_rightCosetMarkovOp_eq_const (H : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] {μ : G →₀ ℝ}
    (hμ : IsGeneratingProbFinsupp μ)
    {φ : EuclideanSpace ℂ (Quotient (QuotientGroup.rightRel H))}
    (hφ : rightCosetMarkovOp H μ φ = φ) :
    ∀ q₁ q₂, φ q₁ = φ q₂ := by
  have hreal : ∀ (u : Quotient (QuotientGroup.rightRel H) → ℝ),
      (∀ q, μ.sum (fun g r ↦ r * u (rightCosetAct H g q)) = u q) →
      ∀ q₁ q₂, u q₁ = u q₂ := by
    intro u hu
    obtain ⟨q₀, _, hq₀max⟩ := Finset.exists_max_image Finset.univ u
      ⟨Quotient.mk (QuotientGroup.rightRel H) 1, Finset.mem_univ _⟩
    have hmax : ∀ q, u q ≤ u q₀ := fun q ↦ hq₀max q (Finset.mem_univ q)
    have hstep : ∀ q, u q = u q₀ → ∀ g ∈ μ.support, u (rightCosetAct H g q) = u q₀ := by
      intro q hq g hg
      by_contra hlt_ne
      have hstrict :
          ∑ x ∈ μ.support, μ x * u (rightCosetAct H x q) < ∑ x ∈ μ.support, μ x * u q₀ :=
        Finset.sum_lt_sum
          (fun x _ ↦ mul_le_mul_of_nonneg_left (hmax _) (hμ.isProbFinsupp.nonneg x))
          ⟨g, hg, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmax _) hlt_ne)
            (lt_of_le_of_ne (hμ.isProbFinsupp.nonneg g)
              (Ne.symm (Finsupp.mem_support_iff.mp hg)))⟩
      have hsum_eq : ∑ x ∈ μ.support, μ x * u q₀ = u q₀ := by
        rw [← Finset.sum_mul, show ∑ x ∈ μ.support, μ x = 1 from hμ.isProbFinsupp.sum_eq_one,
          one_mul]
      have huq : ∑ x ∈ μ.support, μ x * u (rightCosetAct H x q) = u q₀ := by
        simpa [Finsupp.sum, hq] using hu q
      linarith
    have hreach : ∀ y, y ∈ Submonoid.closure (μ.support : Set G) →
        ∀ q, u q = u q₀ → u (rightCosetAct H y q) = u q₀ := fun y hy ↦ by
      induction hy using Submonoid.closure_induction with
      | mem z hz => exact fun q hq ↦ hstep q hq z hz
      | one => exact fun q hq ↦ by simpa [rightCosetAct_one] using hq
      | mul _ _ _ _ hc hd => exact fun q hq ↦ by rw [rightCosetAct_mul]; exact hd _ (hc q hq)
    have hall : ∀ q, u q = u q₀ := fun q ↦ by
      induction q₀ using Quotient.inductionOn with
      | h x₀ =>
        induction q using Quotient.inductionOn with
        | h x =>
          have hx : rightCosetAct H (x₀⁻¹ * x) (Quotient.mk (QuotientGroup.rightRel H) x₀) =
              Quotient.mk (QuotientGroup.rightRel H) x := by
            simp [rightCosetAct]
          rw [← hx]
          exact hreach (x₀⁻¹ * x) (hμ.2.symm ▸ Submonoid.mem_top _) _ rfl
    exact fun q₁ q₂ ↦ (hall q₁).trans (hall q₂).symm
  have hre : ∀ q, μ.sum (fun g r ↦ r * (φ (rightCosetAct H g q)).re) = (φ q).re := fun q ↦ by
    have hq := congrArg (fun ψ : EuclideanSpace ℂ _ ↦ (ψ q).re) hφ
    rw [rightCosetMarkovOp_apply, Finsupp.sum] at hq
    rw [← hq, Finsupp.sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_re]
  have him : ∀ q, μ.sum (fun g r ↦ r * (φ (rightCosetAct H g q)).im) = (φ q).im := fun q ↦ by
    have hq := congrArg (fun ψ : EuclideanSpace ℂ _ ↦ (ψ q).im) hφ
    rw [rightCosetMarkovOp_apply, Finsupp.sum] at hq
    rw [← hq, Finsupp.sum, Complex.im_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_im]
  exact fun q₁ q₂ ↦ Complex.ext (hreal (fun q ↦ (φ q).re) hre q₁ q₂)
    (hreal (fun q ↦ (φ q).im) him q₁ q₂)

/-- Uniform average of a left `H`-invariant function `f : G → ℂ` over the right cosets `H \ G`
(totalized to `0` when `H.index = 0`). -/
noncomputable def rightCosetAverage (H : Subgroup G) (f : G → ℂ)
    (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g) : ℂ :=
  if hH : H.index = 0 then 0
  else
    let _ : Fintype (G ⧸ H) := Subgroup.fintypeOfIndexNeZero hH
    ((H.index : ℂ)⁻¹) * ∑ q : Quotient (QuotientGroup.rightRel H),
      Quotient.liftOn' q f fun x y hxy ↦ by
        have hfx := hf (y * x⁻¹) ((QuotientGroup.rightRel_apply).mp hxy) x
        simpa [mul_assoc] using hfx.symm

/-- Definitional formula for `rightCosetAverage` in the finite-index case `H.index ≠ 0`. -/
theorem rightCosetAverage_of_index_ne_zero (H : Subgroup G) (hH : H.index ≠ 0)
    (f : G → ℂ) (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g)
    [Fintype (Quotient (QuotientGroup.rightRel H))] :
    rightCosetAverage H f hf =
      ((H.index : ℂ)⁻¹) * ∑ q : Quotient (QuotientGroup.rightRel H),
        Quotient.liftOn' q f fun x y hxy ↦ by
          have hfx := hf (y * x⁻¹) ((QuotientGroup.rightRel_apply).mp hxy) x
          simpa [mul_assoc] using hfx.symm := by
  rw [rightCosetAverage, dite_eq_right_of_eq_false (eq_false hH)]; convert rfl

/-- When `H` has infinite index (`H.index = 0`), `rightCosetAverage` returns `0`. -/
theorem rightCosetAverage_eq_zero_of_index_eq_zero (H : Subgroup G) (hH : H.index = 0)
    (f : G → ℂ) (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g) :
    rightCosetAverage H f hf = 0 := by
  rw [rightCosetAverage, dite_eq_left_of_eq_true (eq_true hH)]

/-- Norm bound for `rightCosetAverage`: if `‖f g‖ ≤ C` for all `g : G` and `0 ≤ C`, then
`‖rightCosetAverage H f hf‖ ≤ C`. -/
theorem norm_rightCosetAverage_le (H : Subgroup G) (f : G → ℂ)
    (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ g, ‖f g‖ ≤ C) :
    ‖rightCosetAverage H f hf‖ ≤ C := by
  by_cases hH : H.index = 0
  · rw [rightCosetAverage_eq_zero_of_index_eq_zero H hH f hf, norm_zero]; exact hC
  · have _ : Fintype (G ⧸ H) := Subgroup.fintypeOfIndexNeZero hH
    rw [rightCosetAverage_of_index_ne_zero H hH f hf, norm_mul, norm_inv, Complex.norm_natCast]
    have hidx_pos : (0 : ℝ) < (H.index : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    have hcard : Fintype.card (Quotient (QuotientGroup.rightRel H)) = H.index := by
      rw [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    calc
      (H.index : ℝ)⁻¹ * ‖∑ q : Quotient (QuotientGroup.rightRel H), Quotient.liftOn' q f _‖
          ≤ (H.index : ℝ)⁻¹ * ∑ _q : Quotient (QuotientGroup.rightRel H), C :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by
                induction q using Quotient.inductionOn with | h g => exact hbound g))
              (inv_nonneg.mpr hidx_pos.le)
      _ = C := by simp [hcard, ← mul_assoc, inv_mul_cancel₀ hidx_pos.ne']

/-- If `f` is constant with value `c` on `G` and `H.index ≠ 0`, then
`rightCosetAverage H f hf = c`. -/
theorem rightCosetAverage_const (H : Subgroup G) (hH : H.index ≠ 0) (f : G → ℂ)
    (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g) {c : ℂ} (hfc : ∀ g, f g = c) :
    rightCosetAverage H f hf = c := by
  have _ : Fintype (G ⧸ H) := Subgroup.fintypeOfIndexNeZero hH
  rw [rightCosetAverage_of_index_ne_zero H hH f hf]
  have hcard : Fintype.card (Quotient (QuotientGroup.rightRel H)) = H.index := by
    rw [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hsum : ∑ q : Quotient (QuotientGroup.rightRel H),
      Quotient.liftOn' q f (fun x y hxy ↦ by
        have hfx := hf (y * x⁻¹) ((QuotientGroup.rightRel_apply).mp hxy) x
        simpa [mul_assoc] using hfx.symm) = (H.index : ℂ) * c := by
    rw [Finset.sum_congr rfl fun q _ ↦ (by
      induction q using Quotient.inductionOn with | h g => exact hfc g :
      Quotient.liftOn' q f _ = c)]
    simp [hcard]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hH), one_mul]

/-- **Finite-index right-coset Cesàro ergodic theorem**: for any subgroup `H ≤ G` of finite index
(`H.index ≠ 0`), any generating probability distribution `μ : G →₀ ℝ`, and any left `H`-invariant
function `f : G → ℂ`, the Cesàro averages of `∑_g μ^{*j}(g) f(g)` converge to
`rightCosetAverage H f hf`. -/
theorem tendsto_cesaro_rightCoset_avg (H : Subgroup G) (hH : H.index ≠ 0)
    {μ : G →₀ ℝ} (hμ : IsGeneratingProbFinsupp μ) (f : G → ℂ)
    (hf : ∀ h ∈ H, ∀ g : G, f (h * g) = f g) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n,
        (iteratedConv μ j).sum fun g r ↦ (r : ℂ) * f g)
      atTop
      (𝓝 (rightCosetAverage H f hf)) := by
  have _ : Fintype (G ⧸ H) := Subgroup.fintypeOfIndexNeZero hH
  let Q := Quotient (QuotientGroup.rightRel H)
  let fQ : Q → ℂ := fun q ↦ Quotient.liftOn' q f fun x y hxy ↦ by
    have hfx := hf (y * x⁻¹) ((QuotientGroup.rightRel_apply).mp hxy) x
    simpa [mul_assoc] using hfx.symm
  let φ : EuclideanSpace ℂ Q := WithLp.toLp 2 fQ
  let T : EuclideanSpace ℂ Q →L[ℂ] EuclideanSpace ℂ Q := rightCosetMarkovOp H μ
  have hT_norm : ‖T‖ ≤ 1 := norm_rightCosetMarkovOp_le_one H hμ.isProbFinsupp
  have hcardQ : Fintype.card Q = H.index := by
    rw [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hH_ne : (H.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH
  let avg : ℂ := ((H.index : ℂ)⁻¹) * ∑ q : Q, fQ q
  rw [rightCosetAverage_of_index_ne_zero H hH f hf]
  have h1μ : (∑ g ∈ μ.support, (μ g : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hμ.isProbFinsupp.sum_eq_one
  let K : Submodule ℂ (EuclideanSpace ℂ Q) := LinearMap.eqLocus T.toLinearMap 1
  have hconst_mem : ∀ z : ℂ, WithLp.toLp 2 (fun _ : Q ↦ z) ∈ K := fun z ↦ by
    ext q
    change rightCosetMarkovOp H μ (WithLp.toLp 2 fun _ ↦ z) q = z
    rw [rightCosetMarkovOp_apply, Finsupp.sum, ← Finset.sum_mul, h1μ, one_mul]
  let P : EuclideanSpace ℂ Q →L[ℂ] K :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ψ ↦ ⟨WithLp.toLp 2 (fun _ ↦ ((H.index : ℂ)⁻¹) * ∑ q : Q, ψ q), hconst_mem _⟩
        map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext <| by
          ext _; simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun a ψ ↦ Subtype.ext <| by
          ext _; simp [← Finset.mul_sum, mul_left_comm] }
  let q₁ : Q := Quotient.mk (QuotientGroup.rightRel H) 1
  have hP_proj : ∀ x : K, P x = x := fun ⟨ψ, hψ⟩ ↦ Subtype.ext <| by
    ext q
    have hψ_const := fixed_rightCosetMarkovOp_eq_const H hμ hψ
    change ((H.index : ℂ)⁻¹) * ∑ r : Q, ψ r = ψ q
    rw [Finset.sum_congr rfl fun r _ ↦ hψ_const r q, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardQ, ← mul_assoc, inv_mul_cancel₀ hH_ne, one_mul]
  have hP_ker :
      (P.ker : Set (EuclideanSpace ℂ Q)) ⊆ closure (LinearMap.range (T.toLinearMap - 1)) := by
    have hker_sub : P.ker ≤ Kᗮ := fun ψ hψ x hx ↦ by
      have hsum0 : ∑ q : Q, ψ q = 0 := by
        have hq := congrArg (fun v : K ↦ (v : EuclideanSpace ℂ Q) q₁) hψ
        change ((H.index : ℂ)⁻¹) * ∑ q : Q, ψ q = 0 at hq
        exact (mul_eq_zero.mp hq).resolve_left (inv_ne_zero hH_ne)
      have hx_const := fixed_rightCosetMarkovOp_eq_const H hμ hx
      rw [PiLp.inner_apply]
      calc
        ∑ q : Q, ⟪x q, ψ q⟫_ℂ = starRingEnd ℂ (x q₁) * ∑ q : Q, ψ q := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [hx_const q q₁, RCLike.inner_apply]; exact mul_comm _ _
        _ = 0 := by rw [hsum0, mul_zero]
    have horth : (LinearMap.range (T.toLinearMap - 1))ᗮ ≤ K := fun x hx ↦ by
      refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
        (by simpa using T.le_of_opNorm_le hT_norm x) ?_
      have hfix : ∀ y, ⟪T y, x⟫_ℂ = ⟪y, x⟫_ℂ := by
        simpa [Submodule.mem_orthogonal, inner_sub_left, sub_eq_zero] using hx
      simp [hfix, ← Complex.ofReal_pow]
    have hsub : Kᗮ ≤ (LinearMap.range (T.toLinearMap - 1)).topologicalClosure := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure]
      exact Submodule.orthogonal_le horth
    exact (SetLike.coe_subset_coe.mpr (hker_sub.trans hsub)).trans
      (by rw [Submodule.topologicalClosure_coe])
  have hsum_Tφ : ∑ q : Q, (T φ) q = ∑ q : Q, φ q := by
    calc
      ∑ q : Q, (T φ) q = ∑ q : Q, ∑ g ∈ μ.support, (μ g : ℂ) * φ (rightCosetAct H g q) :=
        Finset.sum_congr rfl fun q _ ↦ rightCosetMarkovOp_apply H μ φ q
      _ = ∑ g ∈ μ.support, (μ g : ℂ) * ∑ q : Q, φ (rightCosetAct H g q) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ g ∈ μ.support, (μ g : ℂ)) * ∑ q : Q, φ q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ ↦ congrArg ((μ g : ℂ) * ·)
          (Fintype.sum_equiv (rightCosetActEquiv H g) _ _ fun _ ↦ rfl)
      _ = ∑ q : Q, φ q := by rw [h1μ, one_mul]
  have hmet := LinearMap.tendsto_birkhoffAverage_of_ker_subset_closure (𝕜 := ℂ) T.toLinearMap
    (T.lipschitzWith.weaken hT_norm) P hP_proj hP_ker (T φ)
  have hPTφ : (P (T φ) : EuclideanSpace ℂ Q) q₁ = avg := by
    change ((H.index : ℂ)⁻¹) * ∑ q : Q, (T φ) q = avg; rw [hsum_Tφ]
  have hlim : Tendsto (fun n : ℕ ↦ birkhoffAverage ℂ T _root_.id n (T φ) q₁) atTop (𝓝 avg) := by
    have hcomp := ((EuclideanSpace.proj q₁).continuous.tendsto (P (T φ) : EuclideanSpace ℂ Q)).comp
      hmet
    exact hPTφ ▸ hcomp
  refine hlim.congr fun n ↦ ?_
  let ev : EuclideanSpace ℂ Q →ₗ[ℂ] ℂ := ⟨⟨fun ψ ↦ ψ q₁, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  change ev (birkhoffAverage ℂ T _root_.id n (T φ)) = _
  rw [birkhoffAverage, birkhoffSum, map_smul, map_sum, smul_eq_mul]
  congr 1
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_h1, _hkn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, _hj, _hjk⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (T^[j] (T φ)) q₁ = _
  rw [← Function.iterate_succ_apply T j φ, rightCosetMarkovOp_iterate_apply]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  have hact : rightCosetAct H g q₁ = Quotient.mk (QuotientGroup.rightRel H) g := by
    simp [q₁, rightCosetAct]
  rw [hact]; rfl

end FiniteIndexMarkov

end Group

/-! ### `GL_N(ℤ)`-Action on `ℤ^N`, Contragredient Action on `TorusChar N`, and Equidistribution -/

namespace TorusChar

section GLAction

variable {N : ℕ}

/-- Linear action of `GL (Fin N) ℤ` on `Fin N → ℤ` by matrix-vector multiplication. -/
def glIntAct (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) : Fin N → ℤ :=
  (γ : Matrix (Fin N) (Fin N) ℤ).mulVec a

/-- Definitional formula for `glIntAct`. -/
theorem glIntAct_def (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct γ a = (γ : Matrix (Fin N) (Fin N) ℤ).mulVec a := by rfl

@[simp, grind =]
theorem glIntAct_one (a : Fin N → ℤ) : glIntAct (1 : GL (Fin N) ℤ) a = a := by simp [glIntAct_def]

@[simp, grind =]
theorem glIntAct_mul (γ₁ γ₂ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct (γ₁ * γ₂) a = glIntAct γ₁ (glIntAct γ₂ a) := by
  simp [glIntAct_def, Matrix.mulVec_mulVec]

@[simp, grind =]
theorem glIntAct_inv_apply (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct γ⁻¹ (glIntAct γ a) = a := by rw [← glIntAct_mul, inv_mul_cancel, glIntAct_one]

@[simp, grind =]
theorem glIntAct_apply_inv (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct γ (glIntAct γ⁻¹ a) = a := by rw [← glIntAct_mul, mul_inv_cancel, glIntAct_one]

@[simp, grind =]
theorem glIntAct_zero (γ : GL (Fin N) ℤ) : glIntAct γ 0 = 0 := by simp [glIntAct_def]

@[simp, grind =]
theorem glIntAct_add (γ : GL (Fin N) ℤ) (a b : Fin N → ℤ) :
    glIntAct γ (a + b) = glIntAct γ a + glIntAct γ b := by simp [glIntAct_def, Matrix.mulVec_add]

@[simp, grind =]
theorem glIntAct_neg (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct γ (-a) = -glIntAct γ a := by simp [glIntAct_def, Matrix.mulVec_neg]

@[grind =]
theorem glIntAct_zsmul (γ : GL (Fin N) ℤ) (k : ℤ) (a : Fin N → ℤ) :
    glIntAct γ (k • a) = k • glIntAct γ a := Matrix.mulVec_smul _ k a

@[simp, grind =]
theorem glIntAct_eq_zero_iff (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    glIntAct γ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by simpa using congrArg (glIntAct γ⁻¹) h, fun h ↦ by simp [h]⟩

/-- Contragredient left action of `GL (Fin N) ℤ` on `TorusChar N`, defined by
`(χ.glStarAct γ).eval a = χ.eval (glIntAct γ⁻¹ a)`. -/
noncomputable def glStarAct (χ : TorusChar N) (γ : GL (Fin N) ℤ) : TorusChar N :=
  fun i ↦ χ.eval (glIntAct γ⁻¹ (Pi.single i 1))

/-- Definitional coordinate formula for `glStarAct`. -/
theorem glStarAct_def (χ : TorusChar N) (γ : GL (Fin N) ℤ) (i : Fin N) :
    χ.glStarAct γ i = χ.eval (glIntAct γ⁻¹ (Pi.single i 1)) := by rfl

@[simp, grind =]
theorem glStarAct_eval (χ : TorusChar N) (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    (χ.glStarAct γ).eval a = χ.eval (glIntAct γ⁻¹ a) := by
  rw [TorusChar.eval_def]
  have hsingle : ∀ i : Fin N,
      (χ.glStarAct γ i) ^ a i = χ.eval (glIntAct γ⁻¹ (Pi.single i (a i))) := fun i ↦ by
    have hsmul : Pi.single i (a i) = a i • Pi.single (M := fun _ : Fin N ↦ ℤ) i (1 : ℤ) := by
      ext j; simp [Pi.single_apply]
    rw [glStarAct_def, hsmul, glIntAct_zsmul, TorusChar.eval_zsmul]
  have hprod : ∀ s : Finset (Fin N),
      ∏ i ∈ s, χ.eval (glIntAct γ⁻¹ (Pi.single i (a i))) =
        χ.eval (glIntAct γ⁻¹ (∑ i ∈ s, Pi.single i (a i))) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, glIntAct_add, TorusChar.eval_add, ih]
  rw [Finset.prod_congr rfl fun i _ ↦ hsingle i, hprod Finset.univ, Finset.univ_sum_single]

@[simp, grind =]
theorem glStarAct_one (χ : TorusChar N) : χ.glStarAct (1 : GL (Fin N) ℤ) = χ :=
  TorusChar.ext_eval fun _ ↦ by simp

@[simp, grind =]
theorem glStarAct_mul (χ : TorusChar N) (γ₁ γ₂ : GL (Fin N) ℤ) :
    χ.glStarAct (γ₁ * γ₂) = (χ.glStarAct γ₂).glStarAct γ₁ :=
  TorusChar.ext_eval fun _ ↦ by simp [mul_inv_rev]

@[grind =]
theorem glStarAct_inv_eval (χ : TorusChar N) (γ : GL (Fin N) ℤ) (a : Fin N → ℤ) :
    (χ.glStarAct γ⁻¹).eval a = χ.eval (glIntAct γ a) := by simp

@[simp, grind =]
theorem one_glStarAct (γ : GL (Fin N) ℤ) : (1 : TorusChar N).glStarAct γ = 1 :=
  TorusChar.ext_eval fun _ ↦ by simp

/-- For each fixed `γ : GL (Fin N) ℤ`, the contragredient map `χ ↦ χ.glStarAct γ` is continuous
on `TorusChar N`. -/
@[continuity, fun_prop]
theorem continuous_glStarAct (γ : GL (Fin N) ℤ) :
    Continuous fun χ : TorusChar N ↦ χ.glStarAct γ :=
  continuous_pi fun i ↦ TorusChar.continuous_eval (glIntAct γ⁻¹ (Pi.single i 1))

/-- The stabilizer `Γ_χ = { γ ∈ Γ | γ^* χ = χ }` of a torus character `χ` in a subgroup
`Γ ≤ GL (Fin N) ℤ`. -/
def charStabilizer (Γ : Subgroup (GL (Fin N) ℤ)) (χ : TorusChar N) : Subgroup Γ where
  carrier := {γ : Γ | χ.glStarAct γ.1 = χ}
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change χ.glStarAct (γ₁.1 * γ₂.1) = χ; rw [glStarAct_mul, h₂, h₁]
  one_mem' := glStarAct_one χ
  inv_mem' {γ} hγ := by
    change χ.glStarAct γ.1⁻¹ = χ
    calc
      χ.glStarAct γ.1⁻¹ = (χ.glStarAct γ.1).glStarAct γ.1⁻¹ := by rw [hγ]
      _ = χ.glStarAct (γ.1⁻¹ * γ.1) := (glStarAct_mul χ γ.1⁻¹ γ.1).symm
      _ = χ := by rw [inv_mul_cancel, glStarAct_one]

@[simp, grind =]
theorem mem_charStabilizer_iff (Γ : Subgroup (GL (Fin N) ℤ)) (χ : TorusChar N) (γ : Γ) :
    γ ∈ charStabilizer Γ χ ↔ χ.glStarAct γ.1 = χ := Iff.rfl

/-- Left multiplication by an element of `charStabilizer Γ χ` preserves `χ.eval (glIntAct · a)`. -/
theorem eval_glIntAct_eq_of_mem_charStabilizer {Γ : Subgroup (GL (Fin N) ℤ)}
    {χ : TorusChar N} {γ₀ : Γ} (hγ₀ : γ₀ ∈ charStabilizer Γ χ) (γ : Γ) (a : Fin N → ℤ) :
    χ.eval (glIntAct (γ₀ * γ).1 a) = χ.eval (glIntAct γ.1 a) := by
  have hinv : χ.glStarAct γ₀.1⁻¹ = χ := (charStabilizer Γ χ).inv_mem hγ₀
  calc
    χ.eval (glIntAct (γ₀ * γ).1 a) = χ.eval (glIntAct γ₀.1 (glIntAct γ.1 a)) := by simp
    _ = (χ.glStarAct γ₀.1⁻¹).eval (glIntAct γ.1 a) := (glStarAct_inv_eval χ γ₀.1 _).symm
    _ = χ.eval (glIntAct γ.1 a) := by rw [hinv]

/-- The trivial character is stabilized by the entire subgroup `Γ`. -/
@[simp]
theorem charStabilizer_one (Γ : Subgroup (GL (Fin N) ℤ)) :
    charStabilizer Γ (1 : TorusChar N) = ⊤ := by ext; simp

end GLAction

/-! ### Coset Averages, Cesàro Averages, and Benoist–Quint Equidistribution -/

section Equidistribution

variable {N : ℕ}

/-- The uniform average of `γ ↦ (χ.eval (glIntAct γ.1 a) : ℂ)` over the right cosets `Γ_χ \ Γ`
when `Γ_χ` has finite index, and `0` when `(charStabilizer Γ χ).index = 0`. -/
noncomputable def charCosetAverage (Γ : Subgroup (GL (Fin N) ℤ)) (χ : TorusChar N)
    (a : Fin N → ℤ) : ℂ :=
  Group.rightCosetAverage (charStabilizer Γ χ) (fun γ : Γ ↦ (χ.eval (glIntAct γ.1 a) : ℂ))
    fun _ hγ₀ γ ↦ congrArg (fun z : Circle ↦ (z : ℂ))
      (eval_glIntAct_eq_of_mem_charStabilizer hγ₀ γ a)

/-- Definitional formula for `charCosetAverage` via `Group.rightCosetAverage`. -/
theorem charCosetAverage_def (Γ : Subgroup (GL (Fin N) ℤ)) (χ : TorusChar N) (a : Fin N → ℤ) :
    charCosetAverage Γ χ a =
      Group.rightCosetAverage (charStabilizer Γ χ) (fun γ : Γ ↦ (χ.eval (glIntAct γ.1 a) : ℂ))
        (fun _ hγ₀ γ ↦ congrArg (fun z : Circle ↦ (z : ℂ))
          (eval_glIntAct_eq_of_mem_charStabilizer hγ₀ γ a)) := by rfl

/-- When the character stabilizer has infinite index, `charCosetAverage` equals `0`. -/
theorem charCosetAverage_eq_zero_of_index_eq_zero {Γ : Subgroup (GL (Fin N) ℤ)}
    {χ : TorusChar N} (hinf : (charStabilizer Γ χ).index = 0) (a : Fin N → ℤ) :
    charCosetAverage Γ χ a = 0 :=
  Group.rightCosetAverage_eq_zero_of_index_eq_zero (charStabilizer Γ χ) hinf _ _

/-- When the character stabilizer has finite index, `charCosetAverage Γ χ 0 = 1`. -/
theorem charCosetAverage_zero_of_index_ne_zero {Γ : Subgroup (GL (Fin N) ℤ)}
    {χ : TorusChar N} (hfin : (charStabilizer Γ χ).index ≠ 0) :
    charCosetAverage Γ χ 0 = 1 :=
  Group.rightCosetAverage_const (charStabilizer Γ χ) hfin _ _ fun _ ↦ by simp

/-- The norm of `charCosetAverage Γ χ a` is at most `1`. -/
theorem norm_charCosetAverage_le_one (Γ : Subgroup (GL (Fin N) ℤ)) (χ : TorusChar N)
    (a : Fin N → ℤ) : ‖charCosetAverage Γ χ a‖ ≤ 1 :=
  Group.norm_rightCosetAverage_le (charStabilizer Γ χ) _ _ zero_le_one fun _ ↦ by simp

/-- If `χ.eval (glIntAct γ.1 a) = 1` for every `γ ∈ Γ` and `charStabilizer Γ χ` has finite index,
then `charCosetAverage Γ χ a = 1`. -/
theorem charCosetAverage_eq_one_of_forall_eval_eq_one {Γ : Subgroup (GL (Fin N) ℤ)}
    {χ : TorusChar N} (hfin : (charStabilizer Γ χ).index ≠ 0) {a : Fin N → ℤ}
    (ha : ∀ γ : Γ, χ.eval (glIntAct γ.1 a) = 1) :
    charCosetAverage Γ χ a = 1 :=
  Group.rightCosetAverage_const (charStabilizer Γ χ) hfin _ _ fun γ ↦ by simp [ha γ]

/-- The `n`-th Cesàro random-walk average of `γ ↦ χ(γ a)`:
`charCesaroAvg Γ μ χ a n = n⁻¹ * ∑ j ∈ Icc 1 n, ∑_γ μ^{*j}(γ) * (χ.eval (glIntAct γ.1 a) : ℂ)`. -/
noncomputable def charCesaroAvg (Γ : Subgroup (GL (Fin N) ℤ)) (μ : Γ →₀ ℝ) (χ : TorusChar N)
    (a : Fin N → ℤ) (n : ℕ) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n,
    (Group.iteratedConv μ j).sum fun γ r ↦ (r : ℂ) * (χ.eval (glIntAct γ.1 a) : ℂ)

/-- Definitional formula for `charCesaroAvg`. -/
theorem charCesaroAvg_def (Γ : Subgroup (GL (Fin N) ℤ)) (μ : Γ →₀ ℝ) (χ : TorusChar N)
    (a : Fin N → ℤ) (n : ℕ) :
    charCesaroAvg Γ μ χ a n =
      ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n,
        (Group.iteratedConv μ j).sum fun γ r ↦ (r : ℂ) * (χ.eval (glIntAct γ.1 a) : ℂ) := by rfl

/-- For any probability distribution `μ`, the character Cesàro averages are uniformly bounded in
norm by `1`. -/
theorem norm_charCesaroAvg_le_one {Γ : Subgroup (GL (Fin N) ℤ)} {μ : Γ →₀ ℝ}
    (hμ : Group.IsProbFinsupp μ) (χ : TorusChar N) (a : Fin N → ℤ) (n : ℕ) :
    ‖charCesaroAvg Γ μ χ a n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [charCesaroAvg_def]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [charCesaroAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hstep : ∀ j : ℕ,
        ‖(Group.iteratedConv μ j).sum fun γ r ↦ (r : ℂ) * (χ.eval (glIntAct γ.1 a) : ℂ)‖ ≤ 1 := by
      intro j
      have hprob := hμ.iteratedConv j
      rw [Finsupp.sum]
      refine (norm_sum_le _ _).trans_eq ?_
      rw [Finset.sum_congr rfl fun γ _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hprob.nonneg γ),
          Circle.norm_coe, mul_one]]
      exact hprob.sum_eq_one
    calc
      (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.Icc 1 n,
          (Group.iteratedConv μ j).sum fun γ r ↦ (r : ℂ) * (χ.eval (glIntAct γ.1 a) : ℂ)‖
          ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hstep j))
              (inv_nonneg.mpr hn_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']

/-- At `a = 0`, the character Cesàro average of a probability distribution equals `1` for every
`n ≥ 1`. -/
theorem charCesaroAvg_zero {Γ : Subgroup (GL (Fin N) ℤ)} {μ : Γ →₀ ℝ}
    (hμ : Group.IsProbFinsupp μ) (χ : TorusChar N) {n : ℕ} (hn : 0 < n) :
    charCesaroAvg Γ μ χ 0 n = 1 := by
  rw [charCesaroAvg_def]
  have hterm : ∀ j : ℕ,
      (Group.iteratedConv μ j).sum (fun γ r ↦ (r : ℂ) * (χ.eval (glIntAct γ.1 0) : ℂ)) = 1 := by
    intro j
    simp only [glIntAct_zero, TorusChar.eval_zero, Circle.coe_one, mul_one, Finsupp.sum]
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (hμ.iteratedConv j).sum_eq_one
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp [inv_mul_cancel₀ hnC]

/-- **Unconditional finite-index torus character equidistribution**: whenever `μ` is a generating
probability distribution on `Γ ≤ GL (Fin N) ℤ` and `charStabilizer Γ χ` has finite index,
`charCesaroAvg Γ μ χ a` converges to `charCosetAverage Γ χ a` for every `a : Fin N → ℤ`. -/
theorem tendsto_charCesaroAvg_of_index_ne_zero {Γ : Subgroup (GL (Fin N) ℤ)} {μ : Γ →₀ ℝ}
    (hμ : Group.IsGeneratingProbFinsupp μ) {χ : TorusChar N}
    (hfin : (charStabilizer Γ χ).index ≠ 0) (a : Fin N → ℤ) :
    Tendsto (charCesaroAvg Γ μ χ a) atTop (𝓝 (charCosetAverage Γ χ a)) :=
  Group.tendsto_cesaro_rightCoset_avg (charStabilizer Γ χ) hfin hμ
    (fun γ : Γ ↦ (χ.eval (glIntAct γ.1 a) : ℂ))
    fun _ hγ₀ γ ↦ congrArg (fun z : Circle ↦ (z : ℂ))
      (eval_glIntAct_eq_of_mem_charStabilizer hγ₀ γ a)

/-- Under standard Lean axioms, predicate asserting the infinite-index Benoist–Quint torus
equidistribution property
for a pair `(Γ, μ)`: for every character `χ` with infinite-index stabilizer and every nonzero
`a : Fin N → ℤ`, the character Cesàro averages `charCesaroAvg Γ μ χ a` tend to `0`. -/
def BenoistQuintTorusEquidistribution (Γ : Subgroup (GL (Fin N) ℤ)) (μ : Γ →₀ ℝ) : Prop :=
  ∀ (χ : TorusChar N) (a : Fin N → ℤ),
    a ≠ 0 → (charStabilizer Γ χ).index = 0 →
      Tendsto (charCesaroAvg Γ μ χ a) atTop (𝓝 0)

/-- Definitional expansion of `BenoistQuintTorusEquidistribution`. -/
theorem benoistQuintTorusEquidistribution_def (Γ : Subgroup (GL (Fin N) ℤ)) (μ : Γ →₀ ℝ) :
    BenoistQuintTorusEquidistribution Γ μ =
      (∀ (χ : TorusChar N) (a : Fin N → ℤ),
        a ≠ 0 → (charStabilizer Γ χ).index = 0 →
          Tendsto (charCesaroAvg Γ μ χ a) atTop (𝓝 0)) := by rfl

@[grind =]
theorem benoistQuintTorusEquidistribution_iff (Γ : Subgroup (GL (Fin N) ℤ)) (μ : Γ →₀ ℝ) :
    BenoistQuintTorusEquidistribution Γ μ ↔
      ∀ (χ : TorusChar N) (a : Fin N → ℤ),
        a ≠ 0 → (charStabilizer Γ χ).index = 0 →
          Tendsto (charCesaroAvg Γ μ χ a) atTop (𝓝 0) := Iff.rfl

/-- **Unified character equidistribution**: combining unconditional finite-index coset ergodicity
with `BenoistQuintTorusEquidistribution Γ μ`, `charCesaroAvg Γ μ χ a` converges to
`charCosetAverage Γ χ a` for every `χ : TorusChar N` and every `a ≠ 0`. -/
theorem tendsto_charCesaroAvg_of_benoistQuintTorusEquidistribution
    {Γ : Subgroup (GL (Fin N) ℤ)} {μ : Γ →₀ ℝ}
    (hμ : Group.IsGeneratingProbFinsupp μ) (hbq : BenoistQuintTorusEquidistribution Γ μ)
    (χ : TorusChar N) {a : Fin N → ℤ} (ha : a ≠ 0) :
    Tendsto (charCesaroAvg Γ μ χ a) atTop (𝓝 (charCosetAverage Γ χ a)) := by
  by_cases hfin : (charStabilizer Γ χ).index = 0
  · rw [charCosetAverage_eq_zero_of_index_eq_zero hfin]; exact hbq χ a ha hfin
  · exact tendsto_charCesaroAvg_of_index_ne_zero hμ hfin a

/-- **Continuous-observable Haar equidistribution implies `BenoistQuintTorusEquidistribution`**:
if for every character `χ` with infinite-index stabilizer, the Cesàro-averaged pushforward
measures along the random walk integrate every continuous observable `f : C(TorusChar N, ℂ)` to
its Haar integral `∫ ψ, f ψ ∂TorusChar.haar N`, then `BenoistQuintTorusEquidistribution Γ μ`
holds. -/
theorem benoistQuintTorusEquidistribution_of_measure_equidistribution
    {Γ : Subgroup (GL (Fin N) ℤ)} {μ : Γ →₀ ℝ}
    (hmeas : ∀ χ : TorusChar N, (charStabilizer Γ χ).index = 0 →
      ∀ f : C(TorusChar N, ℂ),
        Tendsto
          (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n,
            (Group.iteratedConv μ j).sum fun γ r ↦ (r : ℂ) * f (χ.glStarAct γ.1⁻¹))
          atTop (𝓝 (∫ ψ : TorusChar N, f ψ ∂TorusChar.haar N))) :
    BenoistQuintTorusEquidistribution Γ μ := by
  intro χ a ha hinf
  let f : C(TorusChar N, ℂ) := ⟨fun ψ ↦ (ψ.eval a : ℂ), TorusChar.continuous_coe_eval a⟩
  have hlim := hmeas χ hinf f
  have hint : ∫ ψ : TorusChar N, f ψ ∂TorusChar.haar N = 0 := by
    change ∫ ψ : TorusChar N, (ψ.eval a : ℂ) ∂TorusChar.haar N = 0
    rw [TorusChar.integral_eval_haar, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
  rw [hint] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [charCesaroAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finsupp.sum_congr fun γ _ ↦ ?_
  change (Group.iteratedConv μ j γ : ℂ) * ((χ.glStarAct γ.1⁻¹).eval a : ℂ) = _
  rw [glStarAct_inv_eval]

end Equidistribution

end TorusChar

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

/-- Positive and negative separation witnesses for `Group.IsProbFinsupp` on `Multiplicative ℤ`. -/
theorem exists_isProbFinsupp_and_not_isProbFinsupp :
    (∃ μ : Multiplicative ℤ →₀ ℝ, Group.IsProbFinsupp μ) ∧
      (∃ ν : Multiplicative ℤ →₀ ℝ, ¬ Group.IsProbFinsupp ν) :=
  ⟨⟨Finsupp.single 1 1, Group.isProbFinsupp_single_one⟩, ⟨0, Group.not_isProbFinsupp_zero⟩⟩

/-- Separation witness: on `Multiplicative ℤ`, there exists a symmetric probability distribution
and a non-symmetric probability distribution. -/
theorem exists_isSymmetricFinsupp_and_not_isSymmetricFinsupp :
    (∃ μ : Multiplicative ℤ →₀ ℝ, Group.IsProbFinsupp μ ∧ Group.IsSymmetricFinsupp μ) ∧
      (∃ ν : Multiplicative ℤ →₀ ℝ, Group.IsProbFinsupp ν ∧ ¬ Group.IsSymmetricFinsupp ν) :=
  ⟨⟨Finsupp.single 1 1, Group.isProbFinsupp_single_one, Group.isSymmetricFinsupp_single_one⟩,
    Group.exists_not_isSymmetricFinsupp⟩

/-- Separation witness: on `Multiplicative ℤ`, there exists a symmetric generating probability
distribution and a probability distribution that is not generating. -/
theorem exists_isGeneratingProbFinsupp_and_not_isGeneratingProbFinsupp :
    (∃ μ : Multiplicative ℤ →₀ ℝ, Group.IsSymmetricGeneratingProbFinsupp μ) ∧
      (∃ ν : Multiplicative ℤ →₀ ℝ,
        Group.IsProbFinsupp ν ∧ ¬ Group.IsGeneratingProbFinsupp ν) := by
  have hfg : Group.FG (Multiplicative ℤ) := by
    change IsMulFG (Multiplicative ℤ)
    rw [Group.isMulFG_iff]
    refine ⟨{Multiplicative.ofAdd 1}, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd :=
      Multiplicative.toAdd.injective (by simp)
    rw [hx]; exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _
  refine ⟨Group.exists_isSymmetricGeneratingProbFinsupp_of_fg,
    Finsupp.single 1 1, Group.isProbFinsupp_single_one, fun h ↦ ?_⟩
  have hsupp : ((Finsupp.single (1 : Multiplicative ℤ) (1 : ℝ)).support : Set (Multiplicative ℤ)) =
      {1} := by ext; simp
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Submonoid.closure ({1} : Set (Multiplicative ℤ)) :=
    (hsupp ▸ h.2).symm ▸ Submonoid.mem_top _
  rw [Submonoid.closure_singleton_one, Submonoid.mem_bot] at hmem
  have h1 := congrArg Multiplicative.toAdd hmem
  simp at h1

/-- Witness for `TorusChar.charStabilizer` and `TorusChar.charCosetAverage`: for any subgroup
`Γ ≤ GL (Fin N) ℤ` and any `a : Fin N → ℤ`, the trivial character `1` has stabilizer index `1`
and coset average `1`. -/
theorem charStabilizer_one_index_and_cosetAverage {N : ℕ} (Γ : Subgroup (GL (Fin N) ℤ))
    (a : Fin N → ℤ) :
    (TorusChar.charStabilizer Γ (1 : TorusChar N)).index = 1 ∧
      TorusChar.charCosetAverage Γ (1 : TorusChar N) a = 1 := by
  have hidx : (TorusChar.charStabilizer Γ (1 : TorusChar N)).index = 1 := by
    rw [TorusChar.charStabilizer_one, Subgroup.index_top]
  refine ⟨hidx, TorusChar.charCosetAverage_eq_one_of_forall_eval_eq_one
    (by omega) fun _ ↦ TorusChar.one_eval _⟩

end Witnesses

end PaperLib
