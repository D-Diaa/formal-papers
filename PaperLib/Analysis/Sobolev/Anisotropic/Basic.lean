module

public import PaperLib.Analysis.Sobolev.Anisotropic.Exponents
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Anisotropic First-Order Sobolev Spaces `W1pAniso` and `W1p0Aniso`

This module defines the anisotropic first-order Sobolev spaces `AnisotropicSobolev.W1pAniso` and
`AnisotropicSobolev.W1p0Aniso` for vector exponents `p : Fin N → ℝ` (`∀ j, 1 ≤ p j`) on open
subsets `Omega ⊆ EuclideanSpace ℝ (Fin N)`.

`W1pAniso Omega p` consists of elements `u ∈ W^{1, 1}(Omega)` whose weak partial derivatives
`∂_j u` belong to `L^{p j}(Omega)` for every coordinate `j : Fin N`, endowed with the complete
Banach norm `‖u‖ = ‖u‖_{W^{1,1}(Omega)} + ∑ j, ‖∂_j u‖_{L^{p j}(Omega)}`. `W1p0Aniso Omega p` is
the closure of compactly supported test functions `𝓓(Omega, ℝ)` in `W1pAniso Omega p`.

## Main declarations

* `AnisotropicSobolev.anisoPartialDerivFun`: weak partial derivative coordinate
  `x ↦ (W1p.gradient u x) j`.
* `AnisotropicSobolev.W1pAniso`, `AnisotropicSobolev.w1p0AnisoSubmodule`,
  `AnisotropicSobolev.W1p0Aniso`: anisotropic Sobolev spaces together with Banach and separable
  instances.
* `AnisotropicSobolev.W1pAniso.partialDerivLp`, `AnisotropicSobolev.W1p0Aniso.partialDerivLp`,
  `AnisotropicSobolev.W1pAniso.value`, `AnisotropicSobolev.W1p0Aniso.value`: `L^{p j}` weak
  partial derivatives and underlying `L^1` values.
* `AnisotropicSobolev.W1pAniso.ofTestFunction`, `AnisotropicSobolev.W1p0Aniso.ofTestFunction`,
  `AnisotropicSobolev.W1p0Aniso.denseRange_ofTestFunction`: smooth compactly supported embeddings
  and density.
* `AnisotropicSobolev.W1pAniso.toW1p1L`, `AnisotropicSobolev.W1p0Aniso.toW1p0One`: continuous
  embeddings into `W^{1, 1}(Omega)` and `W_0^{1, 1}(Omega)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### Weak partial derivative coordinates -/

section PartialDeriv

/-- The `j`-th weak partial derivative coordinate function `x ↦ (W1p.gradient u x) j` of a
Sobolev function `u : W1p volume Omega 1`. -/
def anisoPartialDerivFun {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : W1p volume Omega 1) (j : Fin N) : EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ (W1p.gradient u x) j

/-- Definitional unfolding of `anisoPartialDerivFun`. -/
theorem anisoPartialDerivFun_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : W1p volume Omega 1) (j : Fin N) :
    anisoPartialDerivFun u j = fun x ↦ (W1p.gradient u x) j := by rfl

/-- Strong a.e. measurability of the `j`-th weak partial derivative coordinate. -/
theorem anisoPartialDerivFun_aestronglyMeasurable {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (u : W1p volume Omega 1) (j : Fin N) :
    AEStronglyMeasurable (anisoPartialDerivFun u j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.gradient u))

/-- Weak partial derivative coordinates of `0` vanish almost everywhere. -/
theorem anisoPartialDerivFun_zero_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} (j : Fin N)
    :
    anisoPartialDerivFun (0 : W1p volume Omega 1) j =ᵐ[volume.restrict (Omega : Set _)] 0 := by
  have h0 : W1p.gradient (0 : W1p volume Omega 1) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 1
    (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))] with x hx
  change (W1p.gradient (0 : W1p volume Omega 1) x) j = 0
  rw [h0, hx]; rfl

/-- Weak partial derivative coordinates are additive almost everywhere. -/
theorem anisoPartialDerivFun_add_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : W1p volume Omega 1) (j : Fin N) :
    anisoPartialDerivFun (u + v) j =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ anisoPartialDerivFun u j x + anisoPartialDerivFun v j x := by
  filter_upwards [Lp.coeFn_add (W1p.gradient u) (W1p.gradient v)] with x hx
  change (W1p.gradient (u + v) x) j = (W1p.gradient u x) j + (W1p.gradient v x) j
  rw [W1p.gradient_add, hx]; rfl

/-- Weak partial derivative coordinates commute with scalar multiplication a.e. -/
theorem anisoPartialDerivFun_smul_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (c : ℝ) (u : W1p volume Omega 1) (j : Fin N) :
    anisoPartialDerivFun (c • u) j =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ c * anisoPartialDerivFun u j x := by
  have hs : W1p.gradient (c • u) = c • W1p.gradient u := by
    simp only [← W1p.gradientL_apply, map_smul]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx
  change (W1p.gradient (c • u) x) j = c * (W1p.gradient u x) j
  rw [hs, hx]; rfl

/-- Weak partial derivative coordinates commute with negation almost everywhere. -/
theorem anisoPartialDerivFun_neg_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u : W1p volume Omega 1) (j : Fin N) :
    anisoPartialDerivFun (-u) j =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ -anisoPartialDerivFun u j x := by
  filter_upwards [Lp.coeFn_neg (W1p.gradient u)] with x hx
  change (W1p.gradient (-u) x) j = -(W1p.gradient u x) j
  rw [W1p.gradient_neg, hx]; rfl

/-- Weak partial derivative coordinates commute with subtraction almost everywhere. -/
theorem anisoPartialDerivFun_sub_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : W1p volume Omega 1) (j : Fin N) :
    anisoPartialDerivFun (u - v) j =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ anisoPartialDerivFun u j x - anisoPartialDerivFun v j x := by
  filter_upwards [anisoPartialDerivFun_add_ae u (-v) j,
    anisoPartialDerivFun_neg_ae v j] with x h1 h2
  rw [sub_eq_add_neg, h1, h2, sub_eq_add_neg]

end PartialDeriv

/-! ### Anisotropic Sobolev space `W1pAniso` -/

section W1pAnisoSpace

/-- Derive `Fact (∀ j, 1 ≤ p j)` from `∀ j, 2 ≤ p j`. -/
theorem fact_one_le_of_two_le {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 2 ≤ p j) :
    Fact (∀ j, 1 ≤ p j) :=
  ⟨fun j ↦ by linarith [hp j]⟩

/-- Convert a real exponent bound `1 ≤ r` to `Fact (1 ≤ ENNReal.ofReal r)`. -/
theorem aniso_fact_one_le {r : ℝ} (hr : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨ENNReal.one_le_ofReal.mpr hr⟩

/-- Anisotropic Sobolev space `W^{1, p}(Omega)` of elements `u ∈ W^{1, 1}(Omega)` whose weak
partial derivatives `∂_j u` belong to `L^{p j}(Omega)` for all `j : Fin N`. -/
@[ext]
structure W1pAniso {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (p : Fin N → ℝ) where
  /-- Underlying element of `W^{1, 1}(Omega)`. -/
  toW1p1 : W1p volume Omega 1
  /-- Directional `L^{p j}(Omega)` integrability of each weak partial derivative. -/
  memLp_partialDeriv :
    ∀ j, MemLp (anisoPartialDerivFun toW1p1 j) (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))

/-- The underlying `L^1(Omega)` function of `u : W1pAniso Omega p`. -/
def W1pAniso.value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (u : W1pAniso Omega p) : Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  W1p.value u.toW1p1

/-- Definitional unfolding of `W1pAniso.value`. -/
theorem W1pAniso.value_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (u : W1pAniso Omega p) : W1pAniso.value u = W1p.value u.toW1p1 := by rfl

/-- Extensionality for `W1pAniso Omega p` via `W1pAniso.value`. -/
theorem W1pAniso.ext_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    {u v : W1pAniso Omega p} (h : W1pAniso.value u = W1pAniso.value v) : u = v :=
  W1pAniso.ext (W1p.ext_value h)

/-- The `j`-th weak partial derivative of `u : W1pAniso Omega p` as an element of
`Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict Omega)`. -/
def W1pAniso.partialDerivLp {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (u : W1pAniso Omega p) (j : Fin N) :
    Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  have _ := aniso_fact_one_le (hp j)
  (u.memLp_partialDeriv j).toLp (anisoPartialDerivFun u.toW1p1 j)

/-- Definitional unfolding of `W1pAniso.partialDerivLp`. -/
theorem W1pAniso.partialDerivLp_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j) (u : W1pAniso Omega p) (j : Fin N) :
    W1pAniso.partialDerivLp hp u j =
      (have _ := aniso_fact_one_le (hp j)
       (u.memLp_partialDeriv j).toLp (anisoPartialDerivFun u.toW1p1 j)) := by rfl

/-- Almost everywhere agreement of `W1pAniso.partialDerivLp hp u j` with
`anisoPartialDerivFun u.toW1p1 j`. -/
@[simp]
theorem W1pAniso.coeFn_partialDerivLp_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j) (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hp u j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] anisoPartialDerivFun u.toW1p1 j :=
  (u.memLp_partialDeriv j).coeFn_toLp

/-- Injectivity of `W1pAniso.toW1p1`. -/
theorem W1pAniso.toW1p1_injective {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} : Function.Injective (W1pAniso.toW1p1 (Omega := Omega) (p := p)) :=
  fun _ _ h ↦ W1pAniso.ext h

/-- Normed additive commutative group structure on `W1pAniso Omega p` with norm
`‖u‖ = ‖u.toW1p1‖ + ∑ j, ‖W1pAniso.partialDerivLp Fact.out u j‖`. -/
instance W1pAniso.instNormedAddCommGroup {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    NormedAddCommGroup (W1pAniso Omega p) :=
  let mkZ : W1pAniso Omega p :=
    ⟨0, fun j ↦ (MemLp.zero (p := ENNReal.ofReal (p j))
      (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).ae_eq
        (anisoPartialDerivFun_zero_ae j).symm⟩
  let mkA (u v : W1pAniso Omega p) : W1pAniso Omega p :=
    ⟨u.toW1p1 + v.toW1p1, fun j ↦ ((u.memLp_partialDeriv j).add (v.memLp_partialDeriv j)).ae_eq
      (anisoPartialDerivFun_add_ae u.toW1p1 v.toW1p1 j).symm⟩
  let mkN (u : W1pAniso Omega p) : W1pAniso Omega p :=
    ⟨-u.toW1p1, fun j ↦ (u.memLp_partialDeriv j).neg.ae_eq
      (anisoPartialDerivFun_neg_ae u.toW1p1 j).symm⟩
  let mkSu (u v : W1pAniso Omega p) : W1pAniso Omega p :=
    ⟨u.toW1p1 - v.toW1p1, fun j ↦ ((u.memLp_partialDeriv j).sub (v.memLp_partialDeriv j)).ae_eq
      (anisoPartialDerivFun_sub_ae u.toW1p1 v.toW1p1 j).symm⟩
  let mkSm (c : ℝ) (u : W1pAniso Omega p) : W1pAniso Omega p :=
    ⟨c • u.toW1p1, fun j ↦ ((u.memLp_partialDeriv j).const_smul c).ae_eq
      (anisoPartialDerivFun_smul_ae c u.toW1p1 j).symm⟩
  let _instZ : Zero (W1pAniso Omega p) := ⟨mkZ⟩
  let _instA : Add (W1pAniso Omega p) := ⟨mkA⟩
  let _instN : Neg (W1pAniso Omega p) := ⟨mkN⟩
  let _instSu : Sub (W1pAniso Omega p) := ⟨mkSu⟩
  let _instSN : SMul ℕ (W1pAniso Omega p) := ⟨fun n u ↦ mkSm (n : ℝ) u⟩
  let _instSZ : SMul ℤ (W1pAniso Omega p) := ⟨fun k u ↦ mkSm (k : ℝ) u⟩
  let _instACG : AddCommGroup (W1pAniso Omega p) :=
    Function.Injective.addCommGroup W1pAniso.toW1p1 W1pAniso.toW1p1_injective
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun u n ↦ Nat.cast_smul_eq_nsmul ℝ n u.toW1p1)
      (fun u k ↦ Int.cast_smul_eq_zsmul ℝ k u.toW1p1)
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖u.toW1p1‖ + ∑ j : Fin N,
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        ‖W1pAniso.partialDerivLp Fact.out u j‖
      map_zero' := by
        change (‖mkZ.toW1p1‖ + ∑ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          ‖W1pAniso.partialDerivLp Fact.out mkZ j‖) = 0
        have hz : ∀ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            W1pAniso.partialDerivLp Fact.out mkZ j = 0 := fun j ↦ by
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          exact Lp.ext ((W1pAniso.coeFn_partialDerivLp_ae Fact.out mkZ j).trans
            ((anisoPartialDerivFun_zero_ae j).trans (Lp.coeFn_zero ℝ _ _).symm))
        simp only [mkZ, norm_zero, zero_add]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          rw [hz j, norm_zero]
      add_le' := fun u v ↦ by
        have htri1 : ‖(mkA u v).toW1p1‖ ≤ ‖u.toW1p1‖ + ‖v.toW1p1‖ := norm_add_le u.toW1p1 v.toW1p1
        have hadd : ∀ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            W1pAniso.partialDerivLp Fact.out (mkA u v) j =
              W1pAniso.partialDerivLp Fact.out u j + W1pAniso.partialDerivLp Fact.out v j :=
          fun j ↦ by
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            apply Lp.ext
            filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (mkA u v) j,
              anisoPartialDerivFun_add_ae u.toW1p1 v.toW1p1 j,
              W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
              W1pAniso.coeFn_partialDerivLp_ae Fact.out v j,
              Lp.coeFn_add (W1pAniso.partialDerivLp Fact.out u j)
                (W1pAniso.partialDerivLp Fact.out v j)] with x huv h1 hu hv hsum
            rw [huv]; change anisoPartialDerivFun (u.toW1p1 + v.toW1p1) j x = _
            rw [h1, ← hu, ← hv, hsum]; rfl
        have htri2 : (∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out (mkA u v) j‖) ≤
            (∑ j : Fin N,
              have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
              ‖W1pAniso.partialDerivLp Fact.out u j‖) +
            (∑ j : Fin N,
              have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
              ‖W1pAniso.partialDerivLp Fact.out v j‖) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          rw [hadd j]; exact norm_add_le _ _
        change (‖(mkA u v).toW1p1‖ + ∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out (mkA u v) j‖) ≤
          (‖u.toW1p1‖ + ∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out u j‖) +
          (‖v.toW1p1‖ + ∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out v j‖)
        linarith
      neg' := fun u ↦ by
        change (‖(mkN u).toW1p1‖ + ∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out (mkN u) j‖) = _
        have hneg1 : ‖(mkN u).toW1p1‖ = ‖u.toW1p1‖ := norm_neg u.toW1p1
        have hneg2 : ∀ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            W1pAniso.partialDerivLp Fact.out (mkN u) j =
              -W1pAniso.partialDerivLp Fact.out u j := fun j ↦ by
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          apply Lp.ext
          filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (mkN u) j,
            anisoPartialDerivFun_neg_ae u.toW1p1 j, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
            Lp.coeFn_neg (W1pAniso.partialDerivLp Fact.out u j)] with x hnu h1 hu hns
          rw [hnu]; change anisoPartialDerivFun (-u.toW1p1) j x = _
          rw [h1, ← hu, hns]; rfl
        rw [hneg1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        rw [hneg2 j, norm_neg]
      eq_zero_of_map_eq_zero' := fun {_u} hu ↦ by
        have h1 : 0 ≤ ‖_u.toW1p1‖ := norm_nonneg _
        have h2 : 0 ≤ ∑ j : Fin N,
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
            ‖W1pAniso.partialDerivLp Fact.out _u j‖ :=
          Finset.sum_nonneg fun j _ ↦ by
            have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j); exact norm_nonneg _
        exact W1pAniso.ext (norm_eq_zero.mp (by linarith)) }

/-- Real normed vector space structure on `W1pAniso Omega p`. -/
instance W1pAniso.instNormedSpace {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    NormedSpace ℝ (W1pAniso Omega p) :=
  let mkSm (c : ℝ) (u : W1pAniso Omega p) : W1pAniso Omega p :=
    ⟨c • u.toW1p1, fun j ↦ ((u.memLp_partialDeriv j).const_smul c).ae_eq
      (anisoPartialDerivFun_smul_ae c u.toW1p1 j).symm⟩
  let _instSm : SMul ℝ (W1pAniso Omega p) := ⟨mkSm⟩
  let _instMod : Module ℝ (W1pAniso Omega p) := Function.Injective.module ℝ
    { toFun := W1pAniso.toW1p1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    W1pAniso.toW1p1_injective fun _ _ ↦ rfl
  { norm_smul_le := fun c u ↦ by
      change (‖c • u.toW1p1‖ + ∑ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          ‖W1pAniso.partialDerivLp Fact.out (mkSm c u) j‖) ≤
        ‖c‖ * (‖u.toW1p1‖ + ∑ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          ‖W1pAniso.partialDerivLp Fact.out u j‖)
      have hsm : ∀ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          W1pAniso.partialDerivLp Fact.out (mkSm c u) j =
            c • W1pAniso.partialDerivLp Fact.out u j := fun j ↦ by
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        apply Lp.ext
        filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (mkSm c u) j,
          anisoPartialDerivFun_smul_ae c u.toW1p1 j, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
          Lp.coeFn_smul c (W1pAniso.partialDerivLp Fact.out u j)] with x hcu h1 hu hcs
        rw [hcu]; change anisoPartialDerivFun (c • u.toW1p1) j x = _
        rw [h1, ← hu, hcs]; rfl
      rw [norm_smul, mul_add, Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      rw [hsm j, norm_smul] }

@[simp]
theorem W1pAniso.toW1p1_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : (0 : W1pAniso Omega p).toW1p1 = 0 := by rfl

@[simp]
theorem W1pAniso.toW1p1_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) :
    (u + v).toW1p1 = u.toW1p1 + v.toW1p1 := by rfl

@[simp]
theorem W1pAniso.toW1p1_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) : (-u).toW1p1 = -u.toW1p1 := by rfl

@[simp]
theorem W1pAniso.toW1p1_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) :
    (u - v).toW1p1 = u.toW1p1 - v.toW1p1 := by rfl

@[simp]
theorem W1pAniso.toW1p1_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1pAniso Omega p) :
    (c • u).toW1p1 = c • u.toW1p1 := by rfl

/-- Explicit formula for the norm on `W1pAniso Omega p`. -/
theorem W1pAniso.norm_eq {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) :
    ‖u‖ = ‖u.toW1p1‖ + ∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1pAniso.partialDerivLp Fact.out u j‖ := by rfl

/-- `W1pAniso.value` as an `ℝ`-linear map into `L^1(Omega)`. -/
def W1pAniso.valueLinear {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] :
    W1pAniso Omega p →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) where
  toFun := W1pAniso.value
  map_add' _ _ := by
    simp only [W1pAniso.value, W1pAniso.toW1p1_add, ← W1p.valueL_apply, map_add]
  map_smul' _ _ := by
    simp only [W1pAniso.value, W1pAniso.toW1p1_smul, ← W1p.valueL_apply, map_smul]; rfl

@[simp]
theorem W1pAniso.value_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : W1pAniso.value (0 : W1pAniso Omega p) = 0 :=
  W1pAniso.valueLinear.map_zero

@[simp]
theorem W1pAniso.value_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) :
    W1pAniso.value (u + v) = W1pAniso.value u + W1pAniso.value v :=
  W1pAniso.valueLinear.map_add u v

@[simp]
theorem W1pAniso.value_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) :
    W1pAniso.value (-u) = -W1pAniso.value u :=
  W1pAniso.valueLinear.map_neg u

@[simp]
theorem W1pAniso.value_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) :
    W1pAniso.value (u - v) = W1pAniso.value u - W1pAniso.value v :=
  W1pAniso.valueLinear.map_sub u v

@[simp]
theorem W1pAniso.value_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1pAniso Omega p) :
    W1pAniso.value (c • u) = c • W1pAniso.value u :=
  W1pAniso.valueLinear.map_smul c u

@[simp]
theorem W1pAniso.partialDerivLp_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (j : Fin N) :
    W1pAniso.partialDerivLp Fact.out (0 : W1pAniso Omega p) j = 0 :=
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  Lp.ext ((W1pAniso.coeFn_partialDerivLp_ae Fact.out (0 : W1pAniso Omega p) j).trans
    ((anisoPartialDerivFun_zero_ae j).trans (Lp.coeFn_zero ℝ _ _).symm))

/-- Weak partial derivative coordinates on `W1pAniso` are additive. -/
theorem W1pAniso.partialDerivLp_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) (j : Fin N) :
    W1pAniso.partialDerivLp Fact.out (u + v) j =
      W1pAniso.partialDerivLp Fact.out u j + W1pAniso.partialDerivLp Fact.out v j := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  apply Lp.ext
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (u + v) j,
    anisoPartialDerivFun_add_ae u.toW1p1 v.toW1p1 j, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
    W1pAniso.coeFn_partialDerivLp_ae Fact.out v j,
    Lp.coeFn_add (W1pAniso.partialDerivLp Fact.out u j)
      (W1pAniso.partialDerivLp Fact.out v j)] with x huv hadd hu hv hsum
  rw [huv]; change anisoPartialDerivFun (u.toW1p1 + v.toW1p1) j x = _
  rw [hadd, ← hu, ← hv, hsum]; rfl

/-- Weak partial derivative coordinates on `W1pAniso` commute with scalar multiplication. -/
theorem W1pAniso.partialDerivLp_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1pAniso Omega p) (j : Fin N) :
    W1pAniso.partialDerivLp Fact.out (c • u) j = c • W1pAniso.partialDerivLp Fact.out u j := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  apply Lp.ext
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (c • u) j,
    anisoPartialDerivFun_smul_ae c u.toW1p1 j, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
    Lp.coeFn_smul c (W1pAniso.partialDerivLp Fact.out u j)] with x hcu hsmul hu hcs
  rw [hcu]; change anisoPartialDerivFun (c • u.toW1p1) j x = _
  rw [hsmul, ← hu, hcs]; rfl

/-- Weak partial derivative coordinates on `W1pAniso` commute with negation. -/
theorem W1pAniso.partialDerivLp_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) (j : Fin N) :
    W1pAniso.partialDerivLp Fact.out (-u) j = -W1pAniso.partialDerivLp Fact.out u j := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  apply Lp.ext
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (-u) j,
    anisoPartialDerivFun_neg_ae u.toW1p1 j, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j,
    Lp.coeFn_neg (W1pAniso.partialDerivLp Fact.out u j)] with x hnu hneg hu hns
  rw [hnu]; change anisoPartialDerivFun (-u.toW1p1) j x = _
  rw [hneg, ← hu, hns]; rfl

/-- Weak partial derivative coordinates on `W1pAniso` commute with subtraction. -/
theorem W1pAniso.partialDerivLp_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1pAniso Omega p) (j : Fin N) :
    W1pAniso.partialDerivLp Fact.out (u - v) j =
      W1pAniso.partialDerivLp Fact.out u j - W1pAniso.partialDerivLp Fact.out v j := by
  rw [sub_eq_add_neg, sub_eq_add_neg, W1pAniso.partialDerivLp_add, W1pAniso.partialDerivLp_neg]

/-- The `W^{1,1}` norm is bounded by the `W^{1,p}` norm. -/
theorem W1pAniso.norm_toW1p1_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) :
    ‖u.toW1p1‖ ≤ ‖u‖ := by
  rw [W1pAniso.norm_eq]
  have h2 : 0 ≤ ∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1pAniso.partialDerivLp Fact.out u j‖ :=
    Finset.sum_nonneg fun j _ ↦ by
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j); exact norm_nonneg _
  linarith

/-- Each directional `L^{p j}` derivative norm is bounded by the `W^{1,p}` norm. -/
theorem W1pAniso.norm_partialDerivLp_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) (j : Fin N) :
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    ‖W1pAniso.partialDerivLp Fact.out u j‖ ≤ ‖u‖ := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1pAniso.norm_eq]
  have h1 : 0 ≤ ‖u.toW1p1‖ := norm_nonneg _
  have h2 := Finset.single_le_sum (f := fun i : Fin N ↦
      have _ := aniso_fact_one_le (Fact.out (p := ∀ k, 1 ≤ p k) i)
      ‖W1pAniso.partialDerivLp Fact.out u i‖)
    (fun i _ ↦ by
      have _ := aniso_fact_one_le (Fact.out (p := ∀ k, 1 ≤ p k) i); exact norm_nonneg _)
    (Finset.mem_univ j)
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Completeness (Banach property) of `W1pAniso Omega p`. -/
instance W1pAniso.instCompleteSpace {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : CompleteSpace (W1pAniso Omega p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc_w1p : CauchySeq (fun n ↦ (u n).toW1p1) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← W1pAniso.toW1p1_sub]
      exact (W1pAniso.norm_toW1p1_le (u m - u n)).trans_lt
        (by simpa [dist_eq_norm] using hM m hm n hn)
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hc_w1p
  have hc_deriv : ∀ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      CauchySeq (fun n ↦ W1pAniso.partialDerivLp Fact.out (u n) j) := fun j ↦ by
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← W1pAniso.partialDerivLp_sub]
    exact (W1pAniso.norm_partialDerivLp_le (u m - u n) j).trans_lt
      (by simpa [dist_eq_norm] using hM m hm n hn)
  have hg_ex : ∀ j : Fin N,
      ∃ g : Lp ℝ (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        Tendsto (fun n ↦ W1pAniso.partialDerivLp Fact.out (u n) j) atTop (𝓝 g) := fun j ↦ by
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    exact cauchySeq_tendsto_of_complete (hc_deriv j)
  choose g hg using hg_ex
  have hproj_lim : ∀ j : Fin N,
      Tendsto (fun n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).compLpL 1
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) (W1p.gradient (u n).toW1p1))
        atTop
        (𝓝 ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).compLpL 1
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) (W1p.gradient u_lim))) :=
    fun j ↦ by
      simp_rw [← W1p.gradientL_apply]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).compLpL 1
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).continuous.tendsto _ |>.comp
          ((W1p.gradientL.continuous.tendsto u_lim).comp hu_lim)
  have hae_eq : ∀ j : Fin N,
      anisoPartialDerivFun u_lim j =ᵐ[volume.restrict (Omega : Set _)]
        (g j : EuclideanSpace ℝ (Fin N) → ℝ) := by
    intro j
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    have hm1 : TendstoInMeasure (volume.restrict (Omega : Set _))
        (fun n ↦ anisoPartialDerivFun (u n).toW1p1 j) atTop (anisoPartialDerivFun u_lim j) :=
      (tendstoInMeasure_of_tendsto_Lp (hproj_lim j)).congr
        (fun n ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).coeFn_compLpL _)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).coeFn_compLpL _)
    have hm2 : TendstoInMeasure (volume.restrict (Omega : Set _))
        (fun n ↦ anisoPartialDerivFun (u n).toW1p1 j) atTop
        (g j : EuclideanSpace ℝ (Fin N) → ℝ) :=
      (tendstoInMeasure_of_tendsto_Lp (hg j)).congr
        (fun n ↦ W1pAniso.coeFn_partialDerivLp_ae Fact.out (u n) j) Filter.EventuallyEq.rfl
    exact tendstoInMeasure_ae_unique hm1 hm2
  have hu_mem : ∀ j, MemLp (anisoPartialDerivFun u_lim j) (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set _)) := fun j ↦ (Lp.memLp (g j)).ae_eq (hae_eq j).symm
  refine ⟨⟨u_lim, hu_mem⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsum_zero : Tendsto (fun n ↦ ∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1pAniso.partialDerivLp Fact.out (u n) j - g j‖) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hg j)
  have hzero : Tendsto (fun n ↦ ‖(u n).toW1p1 - u_lim‖ + ∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1pAniso.partialDerivLp Fact.out (u n) j - g j‖) atTop (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).add hsum_zero
  rw [add_zero] at hzero
  refine hzero.congr fun n ↦ ?_
  rw [W1pAniso.norm_eq, W1pAniso.toW1p1_sub]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1pAniso.partialDerivLp_sub]
  have hgj : W1pAniso.partialDerivLp Fact.out ⟨u_lim, hu_mem⟩ j = g j :=
    Lp.ext ((W1pAniso.coeFn_partialDerivLp_ae Fact.out ⟨u_lim, hu_mem⟩ j).trans (hae_eq j))
  rw [hgj]

/-- Second-countability of `W1pAniso Omega p` via the topological embedding into
`W^{1,1}(Omega) × ∏ j, L^{p j}(Omega)`. -/
theorem W1pAniso.secondCountableTopology {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : SecondCountableTopology (W1pAniso Omega p) := by
  let _instFact1 (j : Fin N) : Fact (1 ≤ ENNReal.ofReal (p j)) :=
    aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  let _instFact2 (j : Fin N) : Fact (ENNReal.ofReal (p j) ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  let f : W1pAniso Omega p →
      W1p volume Omega 1 × ∀ j : Fin N,
        Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun u ↦ (u.toW1p1, fun j ↦ W1pAniso.partialDerivLp Fact.out u j)
  have hf_dist : ∀ x y : W1pAniso Omega p, dist (f x) (f y) ≤ dist x y := fun x y ↦ by
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, ← W1pAniso.toW1p1_sub]; exact W1pAniso.norm_toW1p1_le (x - y)
    · rw [dist_pi_le_iff dist_nonneg]
      intro j
      rw [dist_eq_norm, dist_eq_norm, ← W1pAniso.partialDerivLp_sub]
      exact W1pAniso.norm_partialDerivLp_le (x - y) j
  have huc : UniformContinuous f :=
    Metric.uniformContinuous_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {x y} hxy ↦ (hf_dist x y).trans_lt hxy⟩
  have hind : Topology.IsInducing f := by
    refine (Metric.isUniformInducing_iff.mpr ⟨huc, fun δ hδ ↦ ?_⟩).isInducing
    refine ⟨δ / (1 + N), by positivity, fun {x y} hxy ↦ ?_⟩
    rw [dist_eq_norm, W1pAniso.norm_eq]
    have hsub1 : ‖(x - y).toW1p1‖ ≤ dist (f x) (f y) := by
      rw [W1pAniso.toW1p1_sub, ← dist_eq_norm, Prod.dist_eq]
      exact le_max_left _ _
    have hsub2 : ∀ j : Fin N,
        ‖W1pAniso.partialDerivLp Fact.out (x - y) j‖ ≤ dist (f x) (f y) := fun j ↦ by
      rw [W1pAniso.partialDerivLp_sub, ← dist_eq_norm, Prod.dist_eq]
      exact (dist_le_pi_dist (fun i ↦ W1pAniso.partialDerivLp Fact.out x i)
        (fun i ↦ W1pAniso.partialDerivLp Fact.out y i) j).trans (le_max_right _ _)
    calc ‖(x - y).toW1p1‖ + ∑ j : Fin N, ‖W1pAniso.partialDerivLp Fact.out (x - y) j‖
        ≤ dist (f x) (f y) + ∑ _j : Fin N, dist (f x) (f y) :=
          add_le_add hsub1 (Finset.sum_le_sum fun j _ ↦ hsub2 j)
      _ = (1 + N) * dist (f x) (f y) := by simp; ring
      _ < (1 + N) * (δ / (1 + N)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = δ := by field_simp
  have _hsc1 : SecondCountableTopology (W1p volume Omega 1) :=
    W1p.secondCountableTopology (by simp)
  have _hsc2 : ∀ j : Fin N, SecondCountableTopology
      (Lp ℝ (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) := fun j ↦
    have _ : Fact (1 ≤ ENNReal.ofReal (p j)) := _instFact1 j
    have _ : Fact (ENNReal.ofReal (p j) ≠ ∞) := _instFact2 j
    inferInstance
  have _hscPi : SecondCountableTopology (∀ j : Fin N,
      Lp ℝ (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :=
    inferInstance
  exact hind.secondCountableTopology

/-- Separability of `W1pAniso Omega p`. -/
instance W1pAniso.instSeparableSpace {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : SeparableSpace (W1pAniso Omega p) := by
  have _hsc := W1pAniso.secondCountableTopology (Omega := Omega) (p := p)
  infer_instance

/-- Embed a test function `φ : 𝓓(Omega, ℝ)` into `W1pAniso Omega p`. -/
def W1pAniso.ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : 𝓓(Omega, ℝ) →ₗ[ℝ] W1pAniso Omega p where
  toFun phi :=
    ⟨W1p.ofTestFunctionₗ volume Omega 1 phi, fun j ↦ by
      have hcd : ContDiff ℝ 1 (phi : EuclideanSpace ℝ (Fin N) → ℝ) :=
        phi.contDiff.of_le (by simp)
      have hcont : Continuous (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            (hcd.continuous_fderiv one_ne_zero))
      have hsupp :
          HasCompactSupport (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) :=
        HasCompactSupport.of_support_subset_isCompact phi.hasCompactSupport.isCompact
          fun x hx ↦ by
            by_contra hx0
            have hzero : (phi : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.mp hx0
            have hfd : fderiv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
              rw [hzero.fderiv_eq]; simp
            have hgrad : ∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
                (by rw [toDual_gradient, hfd, map_zero])
            apply hx
            dsimp only [Function.mem_support, ne_eq, not_not]
            rw [hgrad]
            simp
      refine ((hcont.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal (p j))
        hsupp).restrict (Omega : Set _)).ae_eq ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 1 phi]
        with x hx
      rw [anisoPartialDerivFun_def, W1p.gradient_ofTestFunctionₗ]
      dsimp only
      rw [hx]⟩
  map_add' phi psi := W1pAniso.ext (by
    change W1p.ofTestFunctionₗ volume Omega 1 (phi + psi) =
      W1p.ofTestFunctionₗ volume Omega 1 phi + W1p.ofTestFunctionₗ volume Omega 1 psi
    exact map_add (W1p.ofTestFunctionₗ volume Omega 1) phi psi)
  map_smul' c phi := W1pAniso.ext (by
    change W1p.ofTestFunctionₗ volume Omega 1 (c • phi) =
      c • W1p.ofTestFunctionₗ volume Omega 1 phi
    exact map_smul (W1p.ofTestFunctionₗ volume Omega 1) c phi)

@[simp]
theorem W1pAniso.ofTestFunction_toW1p1 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (phi : 𝓓(Omega, ℝ)) :
    (W1pAniso.ofTestFunction (Omega := Omega) (p := p) phi).toW1p1 =
      W1p.ofTestFunctionₗ volume Omega 1 phi := by rfl

/-- Continuous `W1pAniso Omega p →L[ℝ] W1p volume Omega 1` projection. -/
def W1pAniso.toW1p1L {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (p : Fin N → ℝ)
    [Fact (∀ j, 1 ≤ p j)] : W1pAniso Omega p →L[ℝ] W1p volume Omega 1 :=
  LinearMap.mkContinuous
    { toFun := W1pAniso.toW1p1
      map_add' := fun u v ↦ W1pAniso.toW1p1_add u v
      map_smul' := fun c u ↦ W1pAniso.toW1p1_smul c u }
    1 fun u ↦ by rw [one_mul]; exact W1pAniso.norm_toW1p1_le u

@[simp]
theorem W1pAniso.toW1p1L_apply {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) :
    W1pAniso.toW1p1L Omega p u = u.toW1p1 := by rfl

end W1pAnisoSpace

/-! ### Zero-boundary anisotropic Sobolev space `W1p0Aniso` -/

section W1p0AnisoSpace

/-- The closed `ℝ`-submodule of `W1pAniso Omega p` generated by compactly supported test functions
`𝓓(Omega, ℝ)`. -/
def w1p0AnisoSubmodule {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (p : Fin N → ℝ)
    [Fact (∀ j, 1 ≤ p j)] : Submodule ℝ (W1pAniso Omega p) :=
  (LinearMap.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p))).topologicalClosure

/-- Definitional unfolding of `w1p0AnisoSubmodule`. -/
theorem w1p0AnisoSubmodule_def {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    (p : Fin N → ℝ) [Fact (∀ j, 1 ≤ p j)] :
    w1p0AnisoSubmodule Omega p =
      (LinearMap.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p))).topologicalClosure :=
  by rfl

/-- Membership characterization for `w1p0AnisoSubmodule`. -/
theorem mem_w1p0AnisoSubmodule_iff {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1pAniso Omega p) :
    u ∈ w1p0AnisoSubmodule Omega p ↔
      u ∈ closure (Set.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p))) := by
  rw [w1p0AnisoSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]

/-- `w1p0AnisoSubmodule Omega p` is topologically closed in `W1pAniso Omega p`. -/
theorem isClosed_w1p0AnisoSubmodule {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    (p : Fin N → ℝ) [Fact (∀ j, 1 ≤ p j)] :
    IsClosed (w1p0AnisoSubmodule Omega p : Set (W1pAniso Omega p)) :=
  Submodule.isClosed_topologicalClosure _

/-- Zero-boundary anisotropic Sobolev space `W_0^{1, p}(Omega)` defined as the closure of
`𝓓(Omega, ℝ)` in `W1pAniso Omega p`. -/
@[ext]
structure W1p0Aniso {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (p : Fin N → ℝ)
    [Fact (∀ j, 1 ≤ p j)] where
  /-- Ambient element in `W1pAniso Omega p`. -/
  toW1pAniso : W1pAniso Omega p
  /-- Membership in the `W1pAniso`-closure of compactly supported smooth test functions. -/
  mem_w1p0AnisoSubmodule : toW1pAniso ∈ w1p0AnisoSubmodule Omega p

/-- Canonical inclusion of `W1p0Aniso Omega p` into `W1pAniso Omega p`. -/
instance W1p0Aniso.instCoe {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : Coe (W1p0Aniso Omega p) (W1pAniso Omega p) :=
  ⟨W1p0Aniso.toW1pAniso⟩

/-- Underlying `W1p0 volume Omega 1` element of `u : W1p0Aniso Omega p`. -/
def W1p0Aniso.toW1p01 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) : W1p0 volume Omega 1 :=
  ⟨u.toW1pAniso.toW1p1, by
    have him : W1pAniso.toW1p1L Omega p ''
        (LinearMap.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p)) :
          Set (W1pAniso Omega p)) ⊆ (w1p0Submodule volume Omega 1 : Set (W1p volume Omega 1)) := by
      rintro y ⟨x, ⟨phi, rfl⟩, rfl⟩
      change W1p.ofTestFunctionₗ volume Omega 1 phi ∈ w1p0Submodule volume Omega 1
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := (1 : ℝ≥0∞)) phi
    have hcl := (w1p0Submodule volume Omega 1).isClosed.closure_subset_iff.mpr him
    have him2 := image_closure_subset_closure_image (W1pAniso.toW1p1L Omega p).continuous
      (s := (LinearMap.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p)) :
        Set (W1pAniso Omega p)))
    have hmem : u.toW1pAniso ∈ closure (LinearMap.range
        (W1pAniso.ofTestFunction (Omega := Omega) (p := p)) : Set (W1pAniso Omega p)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact u.mem_w1p0AnisoSubmodule
    exact hcl (him2 ⟨u.toW1pAniso, hmem, rfl⟩)⟩

@[simp]
theorem W1p0Aniso.coe_toW1p01 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    (u.toW1p01 : W1p volume Omega 1) = u.toW1pAniso.toW1p1 := by rfl

/-- Injectivity of `W1p0Aniso.toW1pAniso`. -/
theorem W1p0Aniso.toW1pAniso_injective {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    Function.Injective (W1p0Aniso.toW1pAniso (Omega := Omega) (p := p)) :=
  fun _ _ h ↦ W1p0Aniso.ext h

/-- Normed additive commutative group structure on `W1p0Aniso Omega p` induced from
`W1pAniso Omega p`. -/
instance W1p0Aniso.instNormedAddCommGroup {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    NormedAddCommGroup (W1p0Aniso Omega p) :=
  let _instZ : Zero (W1p0Aniso Omega p) := ⟨⟨0, (w1p0AnisoSubmodule Omega p).zero_mem⟩⟩
  let _instA : Add (W1p0Aniso Omega p) := ⟨fun u v ↦ ⟨u.toW1pAniso + v.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).add_mem u.mem_w1p0AnisoSubmodule v.mem_w1p0AnisoSubmodule⟩⟩
  let _instN : Neg (W1p0Aniso Omega p) := ⟨fun u ↦ ⟨-u.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).neg_mem u.mem_w1p0AnisoSubmodule⟩⟩
  let _instSu : Sub (W1p0Aniso Omega p) := ⟨fun u v ↦ ⟨u.toW1pAniso - v.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).sub_mem u.mem_w1p0AnisoSubmodule v.mem_w1p0AnisoSubmodule⟩⟩
  let _instSN : SMul ℕ (W1p0Aniso Omega p) := ⟨fun n u ↦ ⟨(n : ℝ) • u.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).smul_mem (n : ℝ) u.mem_w1p0AnisoSubmodule⟩⟩
  let _instSZ : SMul ℤ (W1p0Aniso Omega p) := ⟨fun k u ↦ ⟨(k : ℝ) • u.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).smul_mem (k : ℝ) u.mem_w1p0AnisoSubmodule⟩⟩
  let _instACG : AddCommGroup (W1p0Aniso Omega p) :=
    Function.Injective.addCommGroup W1p0Aniso.toW1pAniso W1p0Aniso.toW1pAniso_injective
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun u n ↦ Nat.cast_smul_eq_nsmul ℝ n u.toW1pAniso)
      (fun u k ↦ Int.cast_smul_eq_zsmul ℝ k u.toW1pAniso)
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖u.toW1pAniso‖
      map_zero' := norm_zero
      add_le' := fun u v ↦ norm_add_le u.toW1pAniso v.toW1pAniso
      neg' := fun u ↦ norm_neg u.toW1pAniso
      eq_zero_of_map_eq_zero' := fun {_u} hu ↦ W1p0Aniso.ext (norm_eq_zero.mp hu) }

/-- Real normed vector space structure on `W1p0Aniso Omega p`. -/
instance W1p0Aniso.instNormedSpace {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    NormedSpace ℝ (W1p0Aniso Omega p) :=
  let _instSm : SMul ℝ (W1p0Aniso Omega p) := ⟨fun c u ↦ ⟨c • u.toW1pAniso,
    (w1p0AnisoSubmodule Omega p).smul_mem c u.mem_w1p0AnisoSubmodule⟩⟩
  let _instMod : Module ℝ (W1p0Aniso Omega p) := Function.Injective.module ℝ
    { toFun := W1p0Aniso.toW1pAniso, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    W1p0Aniso.toW1pAniso_injective fun _ _ ↦ rfl
  { norm_smul_le := fun c u ↦ norm_smul_le c u.toW1pAniso }

@[simp]
theorem W1p0Aniso.toW1pAniso_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : (0 : W1p0Aniso Omega p).toW1pAniso = 0 := by rfl

@[simp]
theorem W1p0Aniso.toW1pAniso_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) :
    (u + v).toW1pAniso = u.toW1pAniso + v.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.toW1pAniso_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    (-u).toW1pAniso = -u.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.toW1pAniso_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) :
    (u - v).toW1pAniso = u.toW1pAniso - v.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.toW1pAniso_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1p0Aniso Omega p) :
    (c • u).toW1pAniso = c • u.toW1pAniso := by rfl

/-- Linear isometry `W1p0Aniso Omega p →ₗᵢ[ℝ] W1pAniso Omega p`. -/
def W1p0Aniso.toW1pAnisoₗᵢ {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : W1p0Aniso Omega p →ₗᵢ[ℝ] W1pAniso Omega p where
  toFun := W1p0Aniso.toW1pAniso
  map_add' := W1p0Aniso.toW1pAniso_add
  map_smul' := W1p0Aniso.toW1pAniso_smul
  norm_map' _ := rfl

@[simp]
theorem W1p0Aniso.toW1pAnisoₗᵢ_apply {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    W1p0Aniso.toW1pAnisoₗᵢ u = u.toW1pAniso := by rfl

/-- Completeness (Banach property) of `W1p0Aniso Omega p`. -/
instance W1p0Aniso.instCompleteSpace {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : CompleteSpace (W1p0Aniso Omega p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq (fun n ↦ (u n).toW1pAniso) :=
    (W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hxmem : x ∈ w1p0AnisoSubmodule Omega p :=
    (isClosed_w1p0AnisoSubmodule Omega p).mem_of_tendsto hx
      (Eventually.of_forall fun n ↦ (u n).mem_w1p0AnisoSubmodule)
  refine ⟨⟨x, hxmem⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine hx.congr fun n ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(u n).toW1pAniso - x‖ = ‖(u n - ⟨x, hxmem⟩).toW1pAniso‖
  rw [W1p0Aniso.toW1pAniso_sub]

/-- Separability of `W1p0Aniso Omega p`. -/
instance W1p0Aniso.instSeparableSpace {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] : SeparableSpace (W1p0Aniso Omega p) :=
  have _hsc := W1pAniso.secondCountableTopology (Omega := Omega) (p := p)
  (W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).isometry.isEmbedding.separableSpace

/-- Underlying `L^1(Omega)` function of `u : W1p0Aniso Omega p`. -/
def W1p0Aniso.value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  u.toW1pAniso.value

/-- Definitional unfolding of `W1p0Aniso.value`. -/
theorem W1p0Aniso.value_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    W1p0Aniso.value u = u.toW1pAniso.value := by rfl

/-- Extensionality for `W1p0Aniso Omega p` via `W1p0Aniso.value`. -/
theorem W1p0Aniso.ext_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] {u v : W1p0Aniso Omega p}
    (h : W1p0Aniso.value u = W1p0Aniso.value v) : u = v :=
  W1p0Aniso.ext (W1pAniso.ext_value h)

@[simp]
theorem W1p0Aniso.value_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : W1p0Aniso.value (0 : W1p0Aniso Omega p) = 0 := by
  rw [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_zero, W1pAniso.value_zero]

@[simp]
theorem W1p0Aniso.value_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) :
    W1p0Aniso.value (u + v) = W1p0Aniso.value u + W1p0Aniso.value v := by
  rw [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_add, W1pAniso.value_add]; rfl

@[simp]
theorem W1p0Aniso.value_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    W1p0Aniso.value (-u) = -W1p0Aniso.value u := by
  rw [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_neg, W1pAniso.value_neg]; rfl

@[simp]
theorem W1p0Aniso.value_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) :
    W1p0Aniso.value (u - v) = W1p0Aniso.value u - W1p0Aniso.value v := by
  rw [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_sub, W1pAniso.value_sub]; rfl

@[simp]
theorem W1p0Aniso.value_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1p0Aniso Omega p) :
    W1p0Aniso.value (c • u) = c • W1p0Aniso.value u := by
  rw [W1p0Aniso.value_def, W1p0Aniso.toW1pAniso_smul, W1pAniso.value_smul]; rfl

/-- The `j`-th weak partial derivative of `u : W1p0Aniso Omega p` in `L^{p j}(Omega)`. -/
def W1p0Aniso.partialDerivLp {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  W1pAniso.partialDerivLp Fact.out u.toW1pAniso j

/-- Definitional unfolding of `W1p0Aniso.partialDerivLp`. -/
theorem W1p0Aniso.partialDerivLp_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.partialDerivLp u j = W1pAniso.partialDerivLp Fact.out u.toW1pAniso j := by rfl

/-- Explicit formula for the norm on `W1p0Aniso Omega p`. -/
theorem W1p0Aniso.norm_eq {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    ‖u‖ = ‖u.toW1pAniso.toW1p1‖ + ∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1p0Aniso.partialDerivLp u j‖ := by rfl

@[simp]
theorem W1p0Aniso.coeFn_partialDerivLp_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp u j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] anisoPartialDerivFun u.toW1pAniso.toW1p1 j :=
  W1pAniso.coeFn_partialDerivLp_ae Fact.out u.toW1pAniso j

@[simp]
theorem W1p0Aniso.partialDerivLp_zero {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (j : Fin N) :
    W1p0Aniso.partialDerivLp (0 : W1p0Aniso Omega p) j = 0 := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.toW1pAniso_zero, W1pAniso.partialDerivLp_zero]

/-- Weak partial derivative coordinates on `W1p0Aniso` are additive. -/
theorem W1p0Aniso.partialDerivLp_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.partialDerivLp (u + v) j =
      W1p0Aniso.partialDerivLp u j + W1p0Aniso.partialDerivLp v j := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.toW1pAniso_add, W1pAniso.partialDerivLp_add]; rfl

/-- Weak partial derivative coordinates on `W1p0Aniso` commute with scalar multiplication. -/
theorem W1p0Aniso.partialDerivLp_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.partialDerivLp (c • u) j = c • W1p0Aniso.partialDerivLp u j := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.toW1pAniso_smul, W1pAniso.partialDerivLp_smul]; rfl

/-- Weak partial derivative coordinates on `W1p0Aniso` commute with negation. -/
theorem W1p0Aniso.partialDerivLp_neg {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.partialDerivLp (-u) j = -W1p0Aniso.partialDerivLp u j := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.toW1pAniso_neg, W1pAniso.partialDerivLp_neg]; rfl

/-- Weak partial derivative coordinates on `W1p0Aniso` commute with subtraction. -/
theorem W1p0Aniso.partialDerivLp_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.partialDerivLp (u - v) j =
      W1p0Aniso.partialDerivLp u j - W1p0Aniso.partialDerivLp v j := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.toW1pAniso_sub, W1pAniso.partialDerivLp_sub]; rfl

/-- Embed a test function `φ : 𝓓(Omega, ℝ)` into `W1p0Aniso Omega p`. -/
def W1p0Aniso.ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : 𝓓(Omega, ℝ) →ₗ[ℝ] W1p0Aniso Omega p where
  toFun phi :=
    ⟨W1pAniso.ofTestFunction phi, Submodule.le_topologicalClosure _ ⟨phi, rfl⟩⟩
  map_add' phi psi := W1p0Aniso.ext (by
    change W1pAniso.ofTestFunction (p := p) (phi + psi) =
      W1pAniso.ofTestFunction (p := p) phi + W1pAniso.ofTestFunction (p := p) psi
    exact map_add W1pAniso.ofTestFunction phi psi)
  map_smul' c phi := W1p0Aniso.ext (by
    change W1pAniso.ofTestFunction (p := p) (c • phi) = c • W1pAniso.ofTestFunction (p := p) phi
    exact map_smul W1pAniso.ofTestFunction c phi)

@[simp]
theorem W1p0Aniso.ofTestFunction_toW1pAniso {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (phi : 𝓓(Omega, ℝ)) :
    (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) phi).toW1pAniso =
      W1pAniso.ofTestFunction (Omega := Omega) (p := p) phi := by rfl

/-- Density of `W1p0Aniso.ofTestFunction` in `W1p0Aniso Omega p`. -/
theorem W1p0Aniso.denseRange_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] :
    DenseRange (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p)) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hmem : u.toW1pAniso ∈
      closure (Set.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p))) := by
    have h := u.mem_w1p0AnisoSubmodule
    rw [w1p0AnisoSubmodule, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      LinearMap.coe_range] at h
    exact h
  obtain ⟨v, ⟨phi, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨W1p0Aniso.ofTestFunction phi, mem_range_self phi, ?_⟩
  rwa [← (W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).isometry.dist_eq]

/-- Almost everywhere agreement of `W1p0Aniso.value (ofTestFunction phi)` with `phi`. -/
theorem W1p0Aniso.value_ofTestFunction_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (phi : 𝓓(Omega, ℝ)) :
    (W1p0Aniso.value (W1p0Aniso.ofTestFunction (p := p) phi) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] phi := by
  rw [W1p0Aniso.value_def, W1pAniso.value_def]
  change (W1p.value (W1p.ofTestFunctionₗ volume Omega 1 phi) :
    EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] phi
  rw [W1p.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae (1 : ℝ≥0∞) phi

/-- Almost everywhere agreement of `partialDerivLp (ofTestFunction phi) j` with `(∇ phi) j`. -/
theorem W1p0Aniso.partialDerivLp_ofTestFunction_ae {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (phi : 𝓓(Omega, ℝ)) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
      fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j := by
  filter_upwards [W1p0Aniso.coeFn_partialDerivLp_ae (W1p0Aniso.ofTestFunction (p := p) phi) j,
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) (1 : ℝ≥0∞) phi] with x h1 h2
  rw [h1, anisoPartialDerivFun_def]
  change (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 1 phi) x) j = _
  rw [W1p.gradient_ofTestFunctionₗ, h2]

/-- `W1p0Aniso.toW1p01` preserves addition. -/
theorem W1p0Aniso.toW1p01_add {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u v : W1p0Aniso Omega p) :
    (u + v).toW1p01 = u.toW1p01 + v.toW1p01 :=
  Subtype.ext (W1pAniso.toW1p1_add u.toW1pAniso v.toW1pAniso)

/-- `W1p0Aniso.toW1p01` preserves scalar multiplication. -/
theorem W1p0Aniso.toW1p01_smul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (c : ℝ) (u : W1p0Aniso Omega p) :
    (c • u).toW1p01 = c • u.toW1p01 :=
  Subtype.ext (W1pAniso.toW1p1_smul c u.toW1pAniso)

/-- The `W^{1,1}_0` norm of `u.toW1p01` is bounded by `‖u‖`. -/
theorem W1p0Aniso.norm_toW1p01_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    ‖u.toW1p01‖ ≤ ‖u‖ := by
  change ‖(u.toW1p01 : W1p volume Omega 1)‖ ≤ ‖u‖
  exact W1pAniso.norm_toW1p1_le u.toW1pAniso

/-- Continuous linear inclusion `W1p0Aniso Omega p →L[ℝ] W1p0 volume Omega 1`. -/
def W1p0Aniso.toW1p0One {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] : W1p0Aniso Omega p →L[ℝ] W1p0 volume Omega 1 :=
  LinearMap.mkContinuous
    { toFun := W1p0Aniso.toW1p01
      map_add' := fun u v ↦ W1p0Aniso.toW1p01_add u v
      map_smul' := fun c u ↦ W1p0Aniso.toW1p01_smul c u }
    1 fun u ↦ (one_mul ‖u‖).symm ▸ W1p0Aniso.norm_toW1p01_le u

@[simp]
theorem W1p0Aniso.toW1p0One_apply {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    W1p0Aniso.toW1p0One u = u.toW1p01 := by rfl

end W1p0AnisoSpace

end AnisotropicSobolev
