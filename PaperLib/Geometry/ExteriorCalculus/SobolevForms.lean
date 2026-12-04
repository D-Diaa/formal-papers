/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.MorreyClosure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Sobolev Differential Forms, Scaled Seminorms, Morrey Extension, and $L^2$-Projector Approximation

Genuine Sobolev differential forms `WkpForm U p n_ord k` on open subsets `U ⊆ V` of a
finite-dimensional real inner product space `V`, constructed via the canonical Gram-orthonormal
basis `altBasisForm V k` of `V [⋀^Fin k]→L[ℝ] ℝ` induced by `stdOrthonormalBasis ℝ V` and
`TauCeti.alternatingFormEquiv`.

## Main declarations

* `ExteriorCalculus.altBasisForm`, `altFormCoord`, `alternatingForm_eq_sum_altBasisForm`,
  `alternatingFormInner_altBasisForm`: canonical Gram-orthonormal coframe of
  `V [⋀^Fin k]→L[ℝ] ℝ` and coordinate functional `altFormCoord`.
* `ExteriorCalculus.WkpForm`, `wkpFormValue`, `wkpFormDropOrderL`: Sobolev differential `k`-form
  space $W^{n,p}\Lambda^k(U)$, almost-everywhere differential form evaluation, and order-lowering
  projection.
* `ExteriorCalculus.wkpFormSeminorm`, `wkpFormScaledSeminorm`: homogeneous $W^{t,p}\Lambda^k(U)$
  seminorm, equivalence with `lpNorm (iteratedFDeriv ℝ t η) p`, and scaled
  $W^{(r+1,s),p}\Lambda^k(U)$ seminorm.
* `ExteriorCalculus.ofPolyForm`, `ofContDiffForm`: embeddings of polynomial forms and globally
  $C^n$ forms into `WkpForm`.
* `ExteriorCalculus.morreyClosureForm`, `exists_norm_morreyClosureForm_le`: supercritical Morrey
  continuous extension up to `closure U` and uniform `h_U`-scaled $C^0(\overline{U})$ estimate.
* `ExteriorCalculus.exists_polyForm_wkpFormSeminorm_sub_le`, `wkpFormL2Proj`,
  `exists_wkpFormL2Proj_wkpFormSeminorm_sub_le`: Dupont–Scott polynomial form approximation and
  $W^{m,p}$ approximation for the $L^2$-orthogonal projector onto `polyForm V r k`.
* `ExteriorCalculus.exists_nontrivial_sobolevForm_euclideanFin2`: concrete 2D unit-disk
  non-vacuity witness exercising `WkpForm`, `morreyClosureForm`, `wkpFormScaledSeminorm`, and
  `wkpFormL2Proj`.
-/

@[expose] public section

noncomputable section

namespace ExteriorCalculus

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Canonical Gram-Orthonormal Coframe of Alternating `k`-Forms -/

section CanonicalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- Canonical Gram-orthonormal basis element of `V [⋀^Fin k]→L[ℝ] ℝ` indexed by
`I : Set.powersetCard (Fin (finrank ℝ V)) k`, transported from
`(stdOrthonormalBasis ℝ V).exteriorPower k` via `TauCeti.alternatingFormEquiv`. -/
def altBasisForm (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    V [⋀^Fin k]→L[ℝ] ℝ :=
  alternatingFormEquiv V k ((stdOrthonormalBasis ℝ V).exteriorPower k I)

theorem altBasisForm_def (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    altBasisForm V k I =
      alternatingFormEquiv V k ((stdOrthonormalBasis ℝ V).exteriorPower k I) := rfl

variable (V) in
/-- Continuous coordinate functional `α ↦ ⟨α, altBasisForm V k I⟩` on `V [⋀^Fin k]→L[ℝ] ℝ`. -/
def altFormCoord (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ ((stdOrthonormalBasis ℝ V).exteriorPower k I)).comp
    (alternatingFormEquiv V k).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem altFormCoord_def (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    altFormCoord V k I α =
      ⟪(stdOrthonormalBasis ℝ V).exteriorPower k I, (alternatingFormEquiv V k).symm α⟫ := rfl

/-- Orthonormality of `altBasisForm V k` under `TauCeti.alternatingFormInner`. -/
theorem alternatingFormInner_altBasisForm (k : ℕ)
    (I J : Set.powersetCard (Fin (finrank ℝ V)) k) :
    alternatingFormInner V k (altBasisForm V k I) (altBasisForm V k J) =
      if I = J then 1 else 0 := by
  classical
  rw [altBasisForm_def, altBasisForm_def, alternatingFormInner_alternatingFormEquiv]
  exact orthonormal_iff_ite.mp ((stdOrthonormalBasis ℝ V).exteriorPower k).orthonormal I J

/-- `altFormCoord V k I α` equals the Gram inner product
`alternatingFormInner V k (altBasisForm V k I) α`. -/
theorem altFormCoord_eq_inner (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    altFormCoord V k I α = alternatingFormInner V k (altBasisForm V k I) α := by
  rw [altFormCoord_def, altBasisForm_def, alternatingFormInner_apply, LinearEquiv.symm_apply_apply]

/-- `altFormCoord` evaluates `α` on the increasing `k`-tuple of `stdOrthonormalBasis ℝ V`
corresponding to `I`. -/
theorem altFormCoord_apply_eq_eval (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    altFormCoord V k I α =
      α (stdOrthonormalBasis ℝ V ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
  have hI : (stdOrthonormalBasis ℝ V).exteriorPower k I =
      exteriorPower.ιMulti ℝ k
        (stdOrthonormalBasis ℝ V ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [altFormCoord_def, hI, real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]

/-- Every alternating `k`-form expands uniquely in the canonical coframe `altBasisForm V k`. -/
theorem alternatingForm_eq_sum_altBasisForm (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    α = ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      altFormCoord V k I α • altBasisForm V k I := by
  let b := (stdOrthonormalBasis ℝ V).exteriorPower k
  let a : ⋀[ℝ]^k V := (alternatingFormEquiv V k).symm α
  have hrepr : ∑ I, ⟪b I, a⟫ • b I = a := b.sum_repr' a
  have hmap := congrArg (alternatingFormEquiv V k) hrepr
  rw [LinearEquiv.apply_symm_apply, map_sum] at hmap
  simpa only [map_smul, altBasisForm_def, altFormCoord_def] using hmap.symm

@[simp]
theorem altFormCoord_altBasisForm (k : ℕ) (I J : Set.powersetCard (Fin (finrank ℝ V)) k) :
    altFormCoord V k I (altBasisForm V k J) = if I = J then 1 else 0 := by
  rw [altFormCoord_eq_inner, alternatingFormInner_altBasisForm]

/-- Coordinate extraction of a linear combination of `altBasisForm V k`. -/
theorem altFormCoord_sum_altBasisForm (k : ℕ)
    (c : Set.powersetCard (Fin (finrank ℝ V)) k → ℝ)
    (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    altFormCoord V k I (∑ J, c J • altBasisForm V k J) = c I := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, altFormCoord_altBasisForm, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Operator norm bound for each coordinate functional `altFormCoord V k I`: `|coord_I α| ≤ ‖α‖`. -/
theorem abs_altFormCoord_le_norm (k : ℕ) (I : Set.powersetCard (Fin (finrank ℝ V)) k)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    |altFormCoord V k I α| ≤ ‖α‖ := by
  rw [altFormCoord_apply_eq_eval, ← Real.norm_eq_abs]
  calc ‖α (stdOrthonormalBasis ℝ V ∘ Set.powersetCard.ofFinEmbEquiv.symm I)‖
      ≤ ‖α‖ * ∏ j : Fin k,
          ‖(stdOrthonormalBasis ℝ V ∘ Set.powersetCard.ofFinEmbEquiv.symm I) j‖ := α.le_opNorm _
    _ = ‖α‖ := by simp [(stdOrthonormalBasis ℝ V).orthonormal.1]

/-- Coordinatewise characterization of `polyForm V r k` in the canonical coframe. -/
theorem altFormCoord_mem_polyScalar_of_mem_polyForm {r k : ℕ} {ω : DiffForm V k}
    (hω : ω ∈ polyForm V r k) (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    (fun x ↦ altFormCoord V k I (ω x)) ∈ polyScalar V r := by
  have heq : (fun x ↦ altFormCoord V k I (ω x)) =
      fun x ↦ ω x (stdOrthonormalBasis ℝ V ∘ Set.powersetCard.ofFinEmbEquiv.symm I) :=
    funext fun x ↦ altFormCoord_apply_eq_eval k I (ω x)
  rw [heq]
  exact (mem_polyForm_iff.mp hω) _

end CanonicalBasis

/-! ### Section 2: Sobolev Differential Form Space `WkpForm`, Seminorms, and Embeddings -/

section WkpFormSpace

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Sobolev differential `k`-form space $W^{n,p}\Lambda^k(U)$, represented by its canonical
Gram-orthonormal coframe coordinates in `TauCeti.Wkp volume U p n_ord`. -/
abbrev WkpForm (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n_ord k : ℕ) :=
  Set.powersetCard (Fin (finrank ℝ V)) k → Wkp volume U p n_ord

/-- Almost-everywhere differential `k`-form value of `ω : WkpForm U p n_ord k` on `U`. -/
def wkpFormValue {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω : WkpForm U p n_ord k) : DiffForm V k :=
  fun x ↦ ∑ I, (Wkp.value n_ord (ω I) x) • altBasisForm V k I

theorem wkpFormValue_def {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω : WkpForm U p n_ord k) :
    wkpFormValue ω = fun x ↦ ∑ I, (Wkp.value n_ord (ω I) x) • altBasisForm V k I := rfl

@[simp]
theorem wkpFormValue_apply {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω : WkpForm U p n_ord k) (x : V) :
    wkpFormValue ω x = ∑ I, (Wkp.value n_ord (ω I) x) • altBasisForm V k I := rfl

/-- Coordinate extraction of `wkpFormValue ω` recovers `Wkp.value n_ord (ω I)` pointwise. -/
theorem altFormCoord_wkpFormValue {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω : WkpForm U p n_ord k) (I : Set.powersetCard (Fin (finrank ℝ V)) k) (x : V) :
    altFormCoord V k I (wkpFormValue ω x) = Wkp.value n_ord (ω I) x := by
  rw [wkpFormValue_apply, altFormCoord_sum_altBasisForm]

/-- `wkpFormValue ω` lies in `MemLp` with exponent `p` on `volume.restrict U`. -/
theorem wkpFormValue_memLp {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω : WkpForm U p n_ord k) :
    MemLp (wkpFormValue ω) p (volume.restrict (U : Set V)) := by
  have hfun : wkpFormValue ω =
      ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I := by
    ext x v; simp [wkpFormValue]
  rw [hfun]
  refine memLp_finsetSum' Finset.univ fun I _ ↦ ?_
  let hL : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k I)
  exact hL.comp_memLp (Wkp.value n_ord (ω I))

/-- Almost-everywhere additivity of `wkpFormValue`. -/
theorem wkpFormValue_add_ae {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω₁ ω₂ : WkpForm U p n_ord k) :
    wkpFormValue (ω₁ + ω₂) =ᵐ[volume.restrict (U : Set V)] wkpFormValue ω₁ + wkpFormValue ω₂ := by
  have hI : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      (Wkp.value n_ord (ω₁ I + ω₂ I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        (Wkp.value n_ord (ω₁ I) : V → ℝ) + (Wkp.value n_ord (ω₂ I) : V → ℝ) := fun I ↦ by
    rw [Wkp.value_add]
    exact Lp.coeFn_add (Wkp.value n_ord (ω₁ I)) (Wkp.value n_ord (ω₂ I))
  have hall : ∀ᵐ x ∂volume.restrict (U : Set V),
      ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        Wkp.value n_ord (ω₁ I + ω₂ I) x =
          Wkp.value n_ord (ω₁ I) x + Wkp.value n_ord (ω₂ I) x :=
    ae_all_iff.mpr hI
  filter_upwards [hall] with x hx
  simp only [wkpFormValue_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hx I, add_smul]

/-- Almost-everywhere scalar homogeneity of `wkpFormValue`. -/
theorem wkpFormValue_smul_ae {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (c : ℝ) (ω : WkpForm U p n_ord k) :
    wkpFormValue (c • ω) =ᵐ[volume.restrict (U : Set V)] c • wkpFormValue ω := by
  have hI : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      (Wkp.value n_ord (c • ω I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        c • (Wkp.value n_ord (ω I) : V → ℝ) := fun I ↦ by
    rw [Wkp.value_smul]
    exact Lp.coeFn_smul c (Wkp.value n_ord (ω I))
  have hall : ∀ᵐ x ∂volume.restrict (U : Set V),
      ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        Wkp.value n_ord (c • ω I) x = c * Wkp.value n_ord (ω I) x :=
    ae_all_iff.mpr hI
  filter_upwards [hall] with x hx
  simp only [wkpFormValue_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hx I, mul_smul]

/-- Almost-everywhere subtraction law for `wkpFormValue`. -/
theorem wkpFormValue_sub_ae {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (ω₁ ω₂ : WkpForm U p n_ord k) :
    wkpFormValue (ω₁ - ω₂) =ᵐ[volume.restrict (U : Set V)] wkpFormValue ω₁ - wkpFormValue ω₂ := by
  have hsub : ω₁ - ω₂ = ω₁ + (-1 : ℝ) • ω₂ := by ext I; simp [sub_eq_add_neg]
  rw [hsub]
  filter_upwards [wkpFormValue_add_ae ω₁ ((-1 : ℝ) • ω₂), wkpFormValue_smul_ae (-1 : ℝ) ω₂]
    with x h1 h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, neg_one_smul] at h1 h2 ⊢
  rw [h1, h2, sub_eq_add_neg]

/-- Continuous linear order-lowering map `WkpForm U p n_ord k →L[ℝ] WkpForm U p s k`
(`s ≤ n_ord`). -/
def wkpFormDropOrderL (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s n_ord k : ℕ) (hsn : s ≤ n_ord) :
    WkpForm U p n_ord k →L[ℝ] WkpForm U p s k :=
  ContinuousLinearMap.pi fun I ↦
    (wkpDropOrderL U p s n_ord hsn).comp (ContinuousLinearMap.proj I)

@[simp]
theorem wkpFormDropOrderL_apply (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hsn : s ≤ n_ord) (ω : WkpForm U p n_ord k)
    (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    wkpFormDropOrderL U p s n_ord k hsn ω I = wkpDropOrderL U p s n_ord hsn (ω I) := rfl

@[simp]
theorem wkpFormValue_wkpFormDropOrderL (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hsn : s ≤ n_ord) (ω : WkpForm U p n_ord k) :
    wkpFormValue (wkpFormDropOrderL U p s n_ord k hsn ω) = wkpFormValue ω := by
  funext x
  simp only [wkpFormValue_apply, wkpFormDropOrderL_apply, value_wkpDropOrderL]

/-- Homogeneous $W^{t,p}\Lambda^k(U)$ seminorm of `ω : WkpForm U p n_ord k`, defined as the sum of
the scalar `wkpSeminorm t` values over the canonical Gram-orthonormal coframe `altBasisForm V k`. -/
def wkpFormSeminorm {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω : WkpForm U p n_ord k) : ℝ :=
  ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, wkpSeminorm t (ω I)

theorem wkpFormSeminorm_def {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω : WkpForm U p n_ord k) :
    wkpFormSeminorm t ω =
      ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, wkpSeminorm t (ω I) := rfl

theorem wkpFormSeminorm_nonneg {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω : WkpForm U p n_ord k) : 0 ≤ wkpFormSeminorm t ω :=
  Finset.sum_nonneg fun I _ ↦ wkpSeminorm_nonneg t (ω I)

@[simp]
theorem wkpFormSeminorm_zero {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (t : ℕ) :
    wkpFormSeminorm t (0 : WkpForm U p n_ord k) = 0 := by
  simp [wkpFormSeminorm]

@[simp]
theorem wkpFormSeminorm_neg {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω : WkpForm U p n_ord k) :
    wkpFormSeminorm t (-ω) = wkpFormSeminorm t ω := by
  simp [wkpFormSeminorm]

@[simp]
theorem wkpFormSeminorm_smul {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (c : ℝ) (ω : WkpForm U p n_ord k) :
    wkpFormSeminorm t (c • ω) = |c| * wkpFormSeminorm t ω := by
  simp [wkpFormSeminorm, Finset.mul_sum]

theorem wkpFormSeminorm_add_le {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω₁ ω₂ : WkpForm U p n_ord k) :
    wkpFormSeminorm t (ω₁ + ω₂) ≤ wkpFormSeminorm t ω₁ + wkpFormSeminorm t ω₂ := by
  rw [wkpFormSeminorm_def, wkpFormSeminorm_def, wkpFormSeminorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun I _ ↦ wkpSeminorm_add_le t (ω₁ I) (ω₂ I)

theorem wkpFormSeminorm_sub_le {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (t : ℕ) (ω₁ ω₂ : WkpForm U p n_ord k) :
    wkpFormSeminorm t (ω₁ - ω₂) ≤ wkpFormSeminorm t ω₁ + wkpFormSeminorm t ω₂ := by
  simpa only [sub_eq_add_neg, wkpFormSeminorm_neg] using wkpFormSeminorm_add_le t ω₁ (-ω₂)

theorem wkpFormSeminorm_wkpFormDropOrderL_of_le (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {t s n_ord k : ℕ} (hts : t ≤ s) (hsn : s ≤ n_ord) (ω : WkpForm U p n_ord k) :
    wkpFormSeminorm t (wkpFormDropOrderL U p s n_ord k hsn ω) = wkpFormSeminorm t ω := by
  simp only [wkpFormSeminorm_def, wkpFormDropOrderL_apply]
  exact Finset.sum_congr rfl fun I _ ↦ wkpSeminorm_wkpDropOrderL_of_le U p hts hsn (ω I)

/-- The $L^p(U)$ norm of `wkpFormValue ω` is bounded by a `(V, k)`-constant times
`wkpFormSeminorm 0 ω`. -/
theorem exists_lpNorm_wkpFormValue_le_wkpFormSeminorm_zero (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens V} (p : ℝ≥0∞) [Fact (1 ≤ p)] {n_ord : ℕ}
      (ω : WkpForm U p n_ord k),
        lpNorm (wkpFormValue ω) p (volume.restrict (U : Set V)) ≤ C * wkpFormSeminorm 0 ω := by
  let M : ℝ := (∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k I‖) + 1
  refine ⟨M, by positivity, fun {U} p _ {n_ord} ω ↦ ?_⟩
  have hfun : wkpFormValue ω =
      ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I := by
    ext x v; simp [wkpFormValue]
  have hmem : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      MemLp (fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I) p
        (volume.restrict (U : Set V)) := fun I ↦ by
    let hL : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k I)
    exact hL.comp_memLp (Wkp.value n_ord (ω I))
  have hterm : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      lpNorm (fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I) p
        (volume.restrict (U : Set V)) ≤ ‖altBasisForm V k I‖ * wkpSeminorm 0 (ω I) := fun I ↦ by
    have hle : eLpNorm (fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I) p
        (volume.restrict (U : Set V)) ≤
        eLpNorm (‖altBasisForm V k I‖ • (Wkp.value n_ord (ω I) : V → ℝ)) p
          (volume.restrict (U : Set V)) := by
      refine eLpNorm_mono (hmem I).aestronglyMeasurable fun x ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg _), mul_comm]
    have hfin : eLpNorm (‖altBasisForm V k I‖ • (Wkp.value n_ord (ω I) : V → ℝ)) p
        (volume.restrict (U : Set V)) ≠ ∞ :=
      ((Lp.memLp (Wkp.value n_ord (ω I))).const_smul ‖altBasisForm V k I‖).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hle
    rw [← lpNorm, ← lpNorm] at hto
    have hsm : lpNorm (‖altBasisForm V k I‖ • (Wkp.value n_ord (ω I) : V → ℝ)) p
        (volume.restrict (U : Set V)) =
        ‖altBasisForm V k I‖ * wkpSeminorm 0 (ω I) := by
      have hconst := lpNorm_const_smul (p := p) ‖altBasisForm V k I‖
        (Wkp.value n_ord (ω I) : V → ℝ) (volume.restrict (U : Set V))
      rw [wkpSeminorm_zero_order, Lp.norm_def, ← lpNorm]
      simpa only [coe_nnNorm, Real.norm_of_nonneg (norm_nonneg _)] using hconst
    exact hto.trans_eq hsm
  calc lpNorm (wkpFormValue ω) p (volume.restrict (U : Set V))
      ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          lpNorm (fun x ↦ (Wkp.value n_ord (ω I) x) • altBasisForm V k I) p
            (volume.restrict (U : Set V)) := by
        rw [hfun]; exact lpNorm_sum_le (fun I _ ↦ hmem I) Fact.out
    _ ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          ‖altBasisForm V k I‖ * wkpSeminorm 0 (ω I) := Finset.sum_le_sum fun I _ ↦ hterm I
    _ ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, M * wkpSeminorm 0 (ω I) := by
        refine Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_right ?_ (wkpSeminorm_nonneg 0 _)
        have hI : ‖altBasisForm V k I‖ ≤
            ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k J‖ :=
          Finset.single_le_sum (fun J _ ↦ norm_nonneg _) (Finset.mem_univ I)
        linarith
    _ = M * wkpFormSeminorm 0 ω := by rw [← Finset.mul_sum, wkpFormSeminorm_def]

/-- Canonical linear embedding of `polyForm V r k` into `WkpForm U p n_ord k` on any bounded open
set `U`. -/
def ofPolyForm {U : Opens V} (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n_ord r k : ℕ) : polyForm V r k →ₗ[ℝ] WkpForm U p n_ord k where
  toFun q I := ofPolyScalar hb p n_ord ⟨fun x ↦ altFormCoord V k I (q.1 x),
    altFormCoord_mem_polyScalar_of_mem_polyForm q.2 I⟩
  map_add' q₁ q₂ := by
    funext I
    have hq : (⟨fun x ↦ altFormCoord V k I ((q₁ + q₂).1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm (q₁ + q₂).2 I⟩ : polyScalar V r) =
        ⟨fun x ↦ altFormCoord V k I (q₁.1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm q₁.2 I⟩ +
        ⟨fun x ↦ altFormCoord V k I (q₂.1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm q₂.2 I⟩ :=
      Subtype.ext (funext fun x ↦ by simp)
    rw [hq, map_add, Pi.add_apply]
  map_smul' c q := by
    funext I
    have hq : (⟨fun x ↦ altFormCoord V k I ((c • q).1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm (c • q).2 I⟩ : polyScalar V r) =
        c • ⟨fun x ↦ altFormCoord V k I (q.1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm q.2 I⟩ :=
      Subtype.ext (funext fun x ↦ by simp)
    rw [hq, map_smul, RingHom.id_apply, Pi.smul_apply]

@[simp]
theorem ofPolyForm_apply {U : Opens V} (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (n_ord r k : ℕ) (q : polyForm V r k)
    (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    ofPolyForm hb p n_ord r k q I =
      ofPolyScalar hb p n_ord ⟨fun x ↦ altFormCoord V k I (q.1 x),
        altFormCoord_mem_polyScalar_of_mem_polyForm q.2 I⟩ := rfl

/-- `wkpFormValue` of `ofPolyForm` agrees a.e. on `U` with the underlying polynomial form. -/
theorem wkpFormValue_ofPolyForm_ae {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (n_ord r k : ℕ) (q : polyForm V r k) :
    wkpFormValue (ofPolyForm hb p n_ord r k q) =ᵐ[volume.restrict (U : Set V)] q.1 := by
  have hI : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      (Wkp.value n_ord (ofPolyForm hb p n_ord r k q I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k I (q.1 x) :=
    fun I ↦ value_ofPolyScalar_ae hb p n_ord _
  filter_upwards [ae_all_iff.mpr hI] with x hx
  rw [wkpFormValue_apply]
  conv_rhs => rw [alternatingForm_eq_sum_altBasisForm k (q.1 x)]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [hx I]

/-- Every Sobolev seminorm of order `t > r` vanishes on `ofPolyForm hb p n_ord r k q`. -/
@[simp]
theorem wkpFormSeminorm_ofPolyForm_eq_zero_of_lt {U : Opens V}
    (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] {n_ord r k t : ℕ}
    (hrt : r < t) (q : polyForm V r k) :
    wkpFormSeminorm t (ofPolyForm hb p n_ord r k q) = 0 := by
  simp [wkpFormSeminorm, wkpSeminorm_ofPolyScalar_eq_zero_of_lt hb p n_ord hrt]

/-- Subtracting a polynomial form of degree `≤ r` preserves `wkpFormSeminorm t` for `r < t`. -/
theorem wkpFormSeminorm_sub_ofPolyForm_eq_of_lt {U : Opens V}
    (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] {n_ord r k t : ℕ}
    (hrt : r < t) (ω : WkpForm U p n_ord k) (q : polyForm V r k) :
    wkpFormSeminorm t (ω - ofPolyForm hb p n_ord r k q) = wkpFormSeminorm t ω := by
  simp only [wkpFormSeminorm_def, Pi.sub_apply, ofPolyForm_apply]
  exact Finset.sum_congr rfl fun I _ ↦ wkpSeminorm_sub_ofPolyScalar_eq_of_lt hb p hrt (ω I) _

private theorem exists_wkp_of_contDiff_coord {U : Opens V}
    (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n_ord k : ℕ)
    {η : DiffForm V k} (hη : ContDiff ℝ ((n_ord : ℕ) : WithTop ℕ∞) η)
    (I : Set.powersetCard (Fin (finrank ℝ V)) k) :
    ∃ u : Wkp volume U p n_ord,
      (Wkp.value n_ord u : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k I (η x) :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact n_ord isOpen_univ
    ((altFormCoord V k I).contDiff.comp hη).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)

/-- Canonical embedding of a globally `C^{n_ord}` differential `k`-form `η` into
`WkpForm U p n_ord k` on a bounded open set `U`. -/
@[no_expose] def ofContDiffForm {U : Opens V} (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (n_ord k : ℕ) {η : DiffForm V k}
    (hη : ContDiff ℝ ((n_ord : ℕ) : WithTop ℕ∞) η) : WkpForm U p n_ord k :=
  fun I ↦ Classical.choose (exists_wkp_of_contDiff_coord hb p n_ord k hη I)

/-- `wkpFormValue` of `ofContDiffForm` agrees a.e. on `U` with `η`. -/
theorem wkpFormValue_ofContDiffForm_ae {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (n_ord k : ℕ) {η : DiffForm V k}
    (hη : ContDiff ℝ ((n_ord : ℕ) : WithTop ℕ∞) η) :
    wkpFormValue (ofContDiffForm hb p n_ord k hη) =ᵐ[volume.restrict (U : Set V)] η := by
  have hI : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      (Wkp.value n_ord (ofContDiffForm hb p n_ord k hη I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k I (η x) :=
    fun I ↦ Classical.choose_spec (exists_wkp_of_contDiff_coord hb p n_ord k hη I)
  filter_upwards [ae_all_iff.mpr hI] with x hx
  rw [wkpFormValue_apply]
  conv_rhs => rw [alternatingForm_eq_sum_altBasisForm k (η x)]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [hx I]

/-- On polynomial forms, `ofContDiffForm` agrees identically with `ofPolyForm`. -/
theorem ofContDiffForm_eq_ofPolyForm {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (n_ord r k : ℕ) (q : polyForm V r k) :
    ofContDiffForm hb p n_ord k ((contDiff_of_mem_polyForm q.2).of_le (by simp)) =
      ofPolyForm hb p n_ord r k q := by
  funext I
  apply Wkp.ext n_ord
  apply Lp.ext_iff.mpr
  have h1 := Classical.choose_spec (exists_wkp_of_contDiff_coord hb p n_ord k
    ((contDiff_of_mem_polyForm q.2).of_le (by simp)) I)
  have h2 := value_ofPolyScalar_ae hb p n_ord
    (⟨fun x ↦ altFormCoord V k I (q.1 x),
      altFormCoord_mem_polyScalar_of_mem_polyForm q.2 I⟩ : polyScalar V r)
  exact h1.trans h2.symm

/-- Shared decomposition of `iteratedFDeriv ℝ t η` into canonical basis coordinates on `U`. -/
private theorem iteratedFDeriv_ae_eq_sum_coords {U : Opens V} {t n_ord k : ℕ}
    (htn : t ≤ n_ord) {η : DiffForm V k}
    (hη : ContDiffOn ℝ ((n_ord : ℕ) : WithTop ℕ∞) η (U : Set V)) :
    iteratedFDeriv ℝ t η =ᵐ[volume.restrict (U : Set V)]
      ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x)) := by
  have hη_eq : η = ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      fun x ↦ altFormCoord V k J (η x) • altBasisForm V k J := by
    ext x v
    rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    conv_lhs => rw [alternatingForm_eq_sum_altBasisForm k (η x)]
    simp
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  have hcd_term : ∀ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      ContDiffAt ℝ ((t : ℕ) : WithTop ℕ∞)
        (fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x := fun J ↦
    ((((altFormCoord V k J).contDiff.comp_contDiffOn hη).of_le
      (by exact_mod_cast htn)).contDiffAt (U.isOpen.mem_nhds hx)).smul contDiffAt_const
  have hsum_deriv : ∀ (s : Finset (Set.powersetCard (Fin (finrank ℝ V)) k)),
      iteratedFDeriv ℝ t
        (∑ J ∈ s, fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x =
        ∑ J ∈ s, iteratedFDeriv ℝ t
          (fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => ext m; simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hs_cd : ContDiffAt ℝ ((t : ℕ) : WithTop ℕ∞)
          (∑ J ∈ s, fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x := by
        have hf : (∑ J ∈ s, fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) =
            fun y ↦ ∑ J ∈ s, altFormCoord V k J (η y) • altBasisForm V k J := by
          ext y v; simp
        rw [hf]
        exact ContDiffAt.sum fun J _ ↦ hcd_term J
      rw [iteratedFDeriv_add_apply (hcd_term a) hs_cd, ih]
  rw [Finset.sum_apply]
  calc iteratedFDeriv ℝ t η x
      = iteratedFDeriv ℝ t
          (∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
            fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x := by rw [← hη_eq]
    _ = ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
          iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y) • altBasisForm V k J) x :=
        hsum_deriv Finset.univ
    _ = ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (altBasisForm V k J)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x)) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        let L : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k J)
        exact L.iteratedFDeriv_comp_left (i := t)
          ((((altFormCoord V k J).contDiff.comp_contDiffOn hη).of_le
            (by exact_mod_cast htn)).contDiffAt (U.isOpen.mem_nhds hx)) le_rfl

/-- Equivalence (upper bound): on any `C^{n_ord}` representative `η` of `ω : WkpForm U p n_ord k`,
`wkpFormSeminorm t ω` (`t ≤ n_ord`) is bounded by a `(V, k)`-constant times
`lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict U)` (independent of `U`, `p`, `t`). -/
theorem exists_wkpFormSeminorm_le_lpNorm_iteratedFDeriv (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens V} (p : ℝ≥0∞) [Fact (1 ≤ p)] {t n_ord : ℕ},
      t ≤ n_ord → ∀ {ω : WkpForm U p n_ord k} {η : DiffForm V k},
        ContDiffOn ℝ ((n_ord : ℕ) : WithTop ℕ∞) η (U : Set V) →
        wkpFormValue ω =ᵐ[volume.restrict (U : Set V)] η →
        wkpFormSeminorm t ω ≤
          C * lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
  let N : ℝ := (Fintype.card (Set.powersetCard (Fin (finrank ℝ V)) k) : ℝ) + 1
  refine ⟨N, by positivity, fun {U} p _ {t n_ord} htn {ω} {η} hη hae ↦ ?_⟩
  have hcoord_mem : ∀ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      MemLp (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y))) p
        (volume.restrict (U : Set V)) := fun J ↦ by
    have haeJ : (Wkp.value n_ord (ω J) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k J (η x) := by
      filter_upwards [hae] with x hx
      rw [← altFormCoord_wkpFormValue ω J x, hx]
    exact Wkp.memLp_iteratedFDeriv_of_contDiffOn n_ord (ω J)
      ((altFormCoord V k J).contDiff.comp_contDiffOn hη) haeJ t htn
  have hη_mem : MemLp (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
    have hsum_mem : MemLp (∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
        (volume.restrict (U : Set V)) := by
      refine memLp_finsetSum' Finset.univ fun J _ ↦ ?_
      let L : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k J)
      let Ψ : (V [×t]→L[ℝ] ℝ) →L[ℝ] (V [×t]→L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ)) :=
        L.compContinuousMultilinearMapL ℝ (fun _ : Fin t ↦ V) ℝ (V [⋀^Fin k]→L[ℝ] ℝ)
      exact Ψ.comp_memLp' (hcoord_mem J)
    exact hsum_mem.ae_eq (iteratedFDeriv_ae_eq_sum_coords htn hη).symm
  have hI : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      wkpSeminorm t (ω I) ≤ lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
    intro I
    have haeI : (Wkp.value n_ord (ω I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k I (η x) := by
      filter_upwards [hae] with x hx
      rw [← altFormCoord_wkpFormValue ω I x, hx]
    have hcdI : ContDiffOn ℝ ((n_ord : ℕ) : WithTop ℕ∞)
        (fun x ↦ altFormCoord V k I (η x)) (U : Set V) :=
      (altFormCoord V k I).contDiff.comp_contDiffOn hη
    rw [wkpSeminorm_eq_lpNorm_of_contDiffOn htn hcdI haeI, lpNorm, lpNorm]
    have hnorm_le : ∀ x ∈ (U : Set V),
        ‖iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k I (η y)) x‖ ≤
          ‖iteratedFDeriv ℝ t η x‖ := fun x hx ↦ by
      have hcdAt : ContDiffAt ℝ ((t : ℕ) : WithTop ℕ∞) η x :=
        (hη.of_le (by exact_mod_cast htn)).contDiffAt (U.isOpen.mem_nhds hx)
      have hcomp := (altFormCoord V k I).iteratedFDeriv_comp_left (i := t) hcdAt le_rfl
      rw [show iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k I (η y)) x =
          (altFormCoord V k I).compContinuousMultilinearMap (iteratedFDeriv ℝ t η x) from hcomp]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
      change |altFormCoord V k I (iteratedFDeriv ℝ t η x m)| ≤
        ‖iteratedFDeriv ℝ t η x‖ * ∏ i, ‖m i‖
      exact (abs_altFormCoord_le_norm k I _).trans ((iteratedFDeriv ℝ t η x).le_opNorm m)
    have hmono : eLpNorm (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k I (η y))) p
        (volume.restrict (U : Set V)) ≤
        eLpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
      refine eLpNorm_mono_ae (hcoord_mem I).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      exact hnorm_le x hx
    exact ENNReal.toReal_mono hη_mem.eLpNorm_lt_top.ne hmono
  calc wkpFormSeminorm t ω
      = ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, wkpSeminorm t (ω I) := rfl
    _ ≤ ∑ _I : Set.powersetCard (Fin (finrank ℝ V)) k,
          lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) :=
        Finset.sum_le_sum fun I _ ↦ hI I
    _ = (Fintype.card (Set.powersetCard (Fin (finrank ℝ V)) k) : ℝ) *
          lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ N * lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) := by
        refine mul_le_mul_of_nonneg_right (by simp only [N]; linarith) ?_
        rw [lpNorm]; exact ENNReal.toReal_nonneg

/-- Equivalence (lower bound): on any `C^{n_ord}` representative `η` of `ω : WkpForm U p n_ord k`,
`lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict U)` (`t ≤ n_ord`) is bounded by a
`(V, k)`-constant times `wkpFormSeminorm t ω` (independent of `U`, `p`, `t`). -/
theorem exists_lpNorm_iteratedFDeriv_le_wkpFormSeminorm (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens V} (p : ℝ≥0∞) [Fact (1 ≤ p)] {t n_ord : ℕ},
      t ≤ n_ord → ∀ {ω : WkpForm U p n_ord k} {η : DiffForm V k},
        ContDiffOn ℝ ((n_ord : ℕ) : WithTop ℕ∞) η (U : Set V) →
        wkpFormValue ω =ᵐ[volume.restrict (U : Set V)] η →
        lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) ≤
          C * wkpFormSeminorm t ω := by
  let M : ℝ := (∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k I‖) + 1
  refine ⟨M, by positivity, fun {U} p _ {t n_ord} htn {ω} {η} hη hae ↦ ?_⟩
  have hcoord_mem : ∀ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      MemLp (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y))) p
        (volume.restrict (U : Set V)) := fun J ↦ by
    have haeJ : (Wkp.value n_ord (ω J) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k J (η x) := by
      filter_upwards [hae] with x hx
      rw [← altFormCoord_wkpFormValue ω J x, hx]
    exact Wkp.memLp_iteratedFDeriv_of_contDiffOn n_ord (ω J)
      ((altFormCoord V k J).contDiff.comp_contDiffOn hη) haeJ t htn
  have hderiv_ae := iteratedFDeriv_ae_eq_sum_coords htn hη
  have hterm_mem : ∀ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      MemLp (fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
        (volume.restrict (U : Set V)) := fun J ↦ by
    let L : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k J)
    let Ψ : (V [×t]→L[ℝ] ℝ) →L[ℝ] (V [×t]→L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ)) :=
      L.compContinuousMultilinearMapL ℝ (fun _ : Fin t ↦ V) ℝ (V [⋀^Fin k]→L[ℝ] ℝ)
    exact Ψ.comp_memLp' (hcoord_mem J)
  have hterm_le : ∀ J : Set.powersetCard (Fin (finrank ℝ V)) k,
      lpNorm (fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
        (volume.restrict (U : Set V)) ≤ ‖altBasisForm V k J‖ * wkpSeminorm t (ω J) := fun J ↦ by
    have haeJ : (Wkp.value n_ord (ω J) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        fun x ↦ altFormCoord V k J (η x) := by
      filter_upwards [hae] with x hx
      rw [← altFormCoord_wkpFormValue ω J x, hx]
    have hsem := wkpSeminorm_eq_lpNorm_of_contDiffOn htn
      ((altFormCoord V k J).contDiff.comp_contDiffOn hη) haeJ
    rw [hsem]
    have hle : eLpNorm (fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
          (volume.restrict (U : Set V)) ≤
        eLpNorm (‖altBasisForm V k J‖ •
          iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y))) p
          (volume.restrict (U : Set V)) := by
      refine eLpNorm_mono (hterm_mem J).aestronglyMeasurable fun x ↦ ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
      change ‖iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x m • altBasisForm V k J‖ ≤
        ‖altBasisForm V k J‖ * ‖iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x‖ *
          ∏ i, ‖m i‖
      rw [norm_smul, mul_comm ‖altBasisForm V k J‖, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x).le_opNorm m) (norm_nonneg _)
        |>.trans_eq (by ring)
    have hfin : eLpNorm (‖altBasisForm V k J‖ •
        iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y))) p
        (volume.restrict (U : Set V)) ≠ ∞ :=
      ((hcoord_mem J).const_smul ‖altBasisForm V k J‖).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hle
    rw [← lpNorm, ← lpNorm] at hto
    have hsm := lpNorm_const_smul (p := p) ‖altBasisForm V k J‖
      (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y))) (volume.restrict (U : Set V))
    rw [coe_nnNorm, Real.norm_of_nonneg (norm_nonneg _)] at hsm
    exact hto.trans_eq hsm
  have hcongr : lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V)) =
      lpNorm (∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (altBasisForm V k J)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
        (volume.restrict (U : Set V)) := by
    rw [lpNorm, lpNorm, eLpNorm_congr_ae hderiv_ae]
  calc lpNorm (iteratedFDeriv ℝ t η) p (volume.restrict (U : Set V))
      ≤ ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
          lpNorm (fun x ↦ ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (altBasisForm V k J)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ t (fun y ↦ altFormCoord V k J (η y)) x))) p
            (volume.restrict (U : Set V)) := by
        rw [hcongr]; exact lpNorm_sum_le (fun J _ ↦ hterm_mem J) Fact.out
    _ ≤ ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k,
          ‖altBasisForm V k J‖ * wkpSeminorm t (ω J) := Finset.sum_le_sum fun J _ ↦ hterm_le J
    _ ≤ ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k, M * wkpSeminorm t (ω J) := by
        refine Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_right ?_ (wkpSeminorm_nonneg t _)
        have hJ : ‖altBasisForm V k J‖ ≤
            ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k I‖ :=
          Finset.single_le_sum (fun I _ ↦ norm_nonneg _) (Finset.mem_univ J)
        linarith
    _ = M * wkpFormSeminorm t ω := by rw [← Finset.mul_sum, wkpFormSeminorm_def]

/-- **Scaled Sobolev seminorm** $| \cdot |_{W^{(r+1,s),p}\Lambda^k(U)}$:
equals `wkpFormSeminorm (r + 1) ω` if `s ≤ r + 1`, and
`∑ t ∈ Icc (r + 1) s, (diam U) ^ (t - (r + 1)) * wkpFormSeminorm t ω` if `r + 1 < s`. -/
def wkpFormScaledSeminorm {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (r s : ℕ) (ω : WkpForm U p n_ord k) : ℝ :=
  if s ≤ r + 1 then wkpFormSeminorm (r + 1) ω
  else ∑ t ∈ Finset.Icc (r + 1) s, (diam (U : Set V)) ^ (t - (r + 1)) * wkpFormSeminorm t ω

theorem wkpFormScaledSeminorm_def {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (r s : ℕ) (ω : WkpForm U p n_ord k) :
    wkpFormScaledSeminorm r s ω =
      if s ≤ r + 1 then wkpFormSeminorm (r + 1) ω
      else ∑ t ∈ Finset.Icc (r + 1) s,
        (diam (U : Set V)) ^ (t - (r + 1)) * wkpFormSeminorm t ω := rfl

theorem wkpFormScaledSeminorm_of_le {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    {r s : ℕ} (h : s ≤ r + 1) (ω : WkpForm U p n_ord k) :
    wkpFormScaledSeminorm r s ω = wkpFormSeminorm (r + 1) ω := ite_eq_left h

theorem wkpFormScaledSeminorm_of_gt {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    {r s : ℕ} (h : r + 1 < s) (ω : WkpForm U p n_ord k) :
    wkpFormScaledSeminorm r s ω =
      ∑ t ∈ Finset.Icc (r + 1) s, (diam (U : Set V)) ^ (t - (r + 1)) * wkpFormSeminorm t ω :=
  ite_eq_right (not_le.mpr h)

theorem wkpFormScaledSeminorm_nonneg {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (r s : ℕ) (ω : WkpForm U p n_ord k) : 0 ≤ wkpFormScaledSeminorm r s ω := by
  by_cases h : s ≤ r + 1
  · rw [wkpFormScaledSeminorm_of_le h]; exact wkpFormSeminorm_nonneg (r + 1) ω
  · rw [wkpFormScaledSeminorm_of_gt (lt_of_not_ge h)]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (pow_nonneg diam_nonneg _) (wkpFormSeminorm_nonneg t ω)

@[simp]
theorem wkpFormScaledSeminorm_zero {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (r s : ℕ) : wkpFormScaledSeminorm r s (0 : WkpForm U p n_ord k) = 0 := by
  by_cases h : s ≤ r + 1
  · rw [wkpFormScaledSeminorm_of_le h, wkpFormSeminorm_zero]
  · rw [wkpFormScaledSeminorm_of_gt (lt_of_not_ge h)]
    simp

/-- `wkpFormSeminorm (r + 1) ω` is always bounded by `wkpFormScaledSeminorm r s ω`. -/
theorem wkpFormSeminorm_r_succ_le_scaled {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ}
    (r s : ℕ) (ω : WkpForm U p n_ord k) :
    wkpFormSeminorm (r + 1) ω ≤ wkpFormScaledSeminorm r s ω := by
  by_cases h : s ≤ r + 1
  · rw [wkpFormScaledSeminorm_of_le h]
  · have hgt : r + 1 < s := lt_of_not_ge h
    rw [wkpFormScaledSeminorm_of_gt hgt]
    have hmem : r + 1 ∈ Finset.Icc (r + 1) s := Finset.mem_Icc.mpr ⟨le_rfl, hgt.le⟩
    have hle := Finset.single_le_sum (f := fun t ↦
      (diam (U : Set V)) ^ (t - (r + 1)) * wkpFormSeminorm t ω)
      (fun t _ ↦ mul_nonneg (pow_nonneg diam_nonneg _) (wkpFormSeminorm_nonneg t ω)) hmem
    simpa only [Nat.sub_self, pow_zero, one_mul] using hle

end WkpFormSpace

/-! ### Section 3: Supercritical Morrey Continuous Extension `morreyClosureForm` -/

section MorreyClosureForm

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- **Supercritical Morrey continuous extension for Sobolev differential forms**:
for any `θ`-chunky star-shaped open set `U`, `1 ≤ p ≤ ∞`, and `s ≤ n_ord` with
`(finrank ℝ V : ℝ≥0∞) < s * p`, maps every `ω : WkpForm U p n_ord k` continuously and linearly
to its unique continuous representative on `closure U`. -/
def morreyClosureForm {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) :
    WkpForm U p n_ord k →L[ℝ] C(closure (U : Set V), V [⋀^Fin k]→L[ℝ] ℝ) := by
  have _ : CompactSpace (closure (U : Set V)) :=
    isCompact_iff_compactSpace.mp hU.isBounded.isCompact_closure
  let smulCLM : Set.powersetCard (Fin (finrank ℝ V)) k →
      C(closure (U : Set V), ℝ) →L[ℝ] C(closure (U : Set V), V [⋀^Fin k]→L[ℝ] ℝ) := fun I ↦
    let L : ℝ →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (altBasisForm V k I)
    let smulLM : C(closure (U : Set V), ℝ) →ₗ[ℝ] C(closure (U : Set V), V [⋀^Fin k]→L[ℝ] ℝ) :=
      { toFun g := ⟨fun z ↦ g z • altBasisForm V k I, L.continuous.comp g.continuous⟩
        map_add' g₁ g₂ := ContinuousMap.ext fun z ↦ by
          change (g₁ z + g₂ z) • altBasisForm V k I =
            g₁ z • altBasisForm V k I + g₂ z • altBasisForm V k I
          exact add_smul _ _ _
        map_smul' c g := ContinuousMap.ext fun z ↦ by
          change (c * g z) • altBasisForm V k I = c • (g z • altBasisForm V k I)
          exact mul_smul _ _ _ }
    smulLM.mkContinuous ‖altBasisForm V k I‖ fun g ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg g))).mpr fun z ↦ ?_
      change ‖g z • altBasisForm V k I‖ ≤ ‖altBasisForm V k I‖ * ‖g‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g z) (norm_nonneg _)
  exact ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
    (smulCLM I).comp ((morreyClosureScalar hU hp hsn).comp (ContinuousLinearMap.proj I))

theorem morreyClosureForm_apply {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord)
    (ω : WkpForm U p n_ord k) (z : closure (U : Set V)) :
    morreyClosureForm hU hp hsn ω z =
      ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        (morreyClosureScalar hU hp hsn (ω I) z) • altBasisForm V k I := by
  simp only [morreyClosureForm, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousMap.coe_sum,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Almost-everywhere agreement of `morreyClosureForm hU hp hsn ω` with `wkpFormValue ω` on `U`. -/
theorem morreyClosureForm_ae {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord)
    (ω : WkpForm U p n_ord k) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ U,
      morreyClosureForm hU hp hsn ω ⟨x, subset_closure hx⟩ = wkpFormValue ω x := by
  have hall : ∀ᵐ x ∂volume, ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      ∀ hx : x ∈ U,
        morreyClosureScalar hU hp hsn (ω I) ⟨x, subset_closure hx⟩ = Wkp.value n_ord (ω I) x :=
    ae_all_iff.mpr fun I ↦ morreyClosureScalar_ae hU hp hsn (ω I)
  filter_upwards [hall] with x hx hxU
  rw [morreyClosureForm_apply, wkpFormValue_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [hx I hxU]

/-- Exact pointwise compatibility of `morreyClosureForm` with forms continuous on `closure U`. -/
theorem morreyClosureForm_eq_of_continuousOn {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord k : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord)
    {ω : WkpForm U p n_ord k} {η : DiffForm V k}
    (hη : ContinuousOn η (closure (U : Set V)))
    (hω : wkpFormValue ω =ᵐ[volume.restrict (U : Set V)] η)
    (z : closure (U : Set V)) :
    morreyClosureForm hU hp hsn ω z = η z.1 := by
  rw [morreyClosureForm_apply]
  conv_rhs => rw [alternatingForm_eq_sum_altBasisForm k (η z.1)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI_ae : (Wkp.value n_ord (ω I) : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
      fun x ↦ altFormCoord V k I (η x) := by
    filter_upwards [hω] with x hx
    rw [← altFormCoord_wkpFormValue ω I x, hx]
  have hI_cont : ContinuousOn (fun x ↦ altFormCoord V k I (η x)) (closure (U : Set V)) :=
    (altFormCoord V k I).continuous.comp_continuousOn hη
  rw [morreyClosureScalar_eq_of_continuousOn hU hp hsn hI_cont hI_ae z]

/-- `morreyClosureForm` evaluates polynomial Sobolev forms `ofPolyForm` identically on
`closure U`. -/
@[simp, grind =]
theorem morreyClosureForm_ofPolyForm {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord r k : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord)
    (q : polyForm V r k) (z : closure (U : Set V)) :
    morreyClosureForm hU hp hsn (ofPolyForm hU.isBounded p n_ord r k q) z = q.1 z.1 :=
  morreyClosureForm_eq_of_continuousOn hU hp hsn
    (contDiff_of_mem_polyForm q.2).continuous.continuousOn
    (wkpFormValue_ofPolyForm_ae hU.isBounded p n_ord r k q) z

/-- **Uniform `h_U`-scaled pointwise Morrey bound for differential forms on `closure U`**:
there exists `C > 0` depending only on `(θ, V, p, s, k)` bounding `‖morreyClosureForm ω z‖` across
all `θ`-chunky star-shaped `U`, `n_ord ≥ s`, `ω : WkpForm U p n_ord k`, and `z ∈ closure U`. -/
theorem exists_norm_morreyClosureForm_le {θ : ℝ} (hθ : 0 < θ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s k : ℕ) (hp : (finrank ℝ V : ℝ≥0∞) < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V) (hU : IsChunkyStarShaped θ U) {n_ord : ℕ} (hsn : s ≤ n_ord)
      (ω : WkpForm U p n_ord k) (z : closure (U : Set V)),
        ‖morreyClosureForm hU hp hsn ω z‖ ≤
          C * ∑ t ∈ Finset.range (s + 1),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
              wkpFormSeminorm t ω := by
  obtain ⟨C₀, hC₀, hscal⟩ := exists_abs_morreyClosureScalar_le (V := V) hθ p s hp
  let M : ℝ := (∑ I : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k I‖) + 1
  refine ⟨M * C₀, by positivity, fun U hU {n_ord} hsn ω z ↦ ?_⟩
  rw [morreyClosureForm_apply]
  calc ‖∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          (morreyClosureScalar hU hp hsn (ω I) z) • altBasisForm V k I‖
      ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          ‖(morreyClosureScalar hU hp hsn (ω I) z) • altBasisForm V k I‖ := norm_sum_le _ _
    _ ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          M * (C₀ * ∑ t ∈ Finset.range (s + 1),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
              wkpSeminorm t (ω I)) := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have hI : ‖altBasisForm V k I‖ ≤ M := by
          have h1 : ‖altBasisForm V k I‖ ≤
              ∑ J : Set.powersetCard (Fin (finrank ℝ V)) k, ‖altBasisForm V k J‖ :=
            Finset.single_le_sum (fun J _ ↦ norm_nonneg _) (Finset.mem_univ I)
          linarith
        exact mul_le_mul hI (hscal U hU hsn (ω I) z) (abs_nonneg _) (by positivity)
    _ = M * C₀ * ∑ t ∈ Finset.range (s + 1),
          (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
            wkpFormSeminorm t ω := by
        simp_rw [← mul_assoc, ← Finset.mul_sum, Finset.sum_comm
          (s := (Finset.univ : Finset (Set.powersetCard (Fin (finrank ℝ V)) k))),
          ← Finset.mul_sum, wkpFormSeminorm_def]

end MorreyClosureForm

/-! ### Section 4: Dupont–Scott and $L^2$-Projector $W^{m,p}$ Approximation (Thm 1.45) -/

section Approximation

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- **Dupont–Scott polynomial differential form approximation** in `WkpForm` for all `1 ≤ p ≤ ∞`
and all dimensions `finrank ℝ V ≥ 0`, with constant depending only on `(θ, V, r)`. -/
theorem exists_polyForm_wkpFormSeminorm_sub_le {θ : ℝ} (hθ : 0 < θ) (r k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V) (hU : IsChunkyStarShaped θ U)
      {n_ord : ℕ}, r + 1 ≤ n_ord → ∀ (ω : WkpForm U p n_ord k),
        ∃ q : polyForm V r k, ∀ m ≤ r + 1,
          wkpFormSeminorm m (ω - ofPolyForm hU.isBounded p n_ord r k q) ≤
            C * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω := by
  obtain ⟨C, hC, hDS⟩ := exists_polyScalar_wkpSeminorm_sub_le (V := V) hθ r
  refine ⟨C, hC, fun p _ U hU {n_ord} hrn ω ↦ ?_⟩
  have hcoord : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      ∃ qI : polyScalar V r, ∀ m ≤ r + 1,
        wkpSeminorm m (wkpDropOrderL U p (r + 1) n_ord hrn (ω I) -
          ofPolyScalar hU.isBounded p (r + 1) qI) ≤
          C * (diam (U : Set V)) ^ (r + 1 - m) *
            wkpSeminorm (r + 1) (wkpDropOrderL U p (r + 1) n_ord hrn (ω I)) :=
    fun I ↦ hDS p U hU (wkpDropOrderL U p (r + 1) n_ord hrn (ω I))
  choose qI hqI using hcoord
  let q_fn : DiffForm V k := fun x ↦ ∑ I, (qI I).1 x • altBasisForm V k I
  have hq_mem : q_fn ∈ polyForm V r k := by
    have hsum : q_fn = ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
        fun x ↦ (qI I).1 x • altBasisForm V k I := by
      ext x v; simp [q_fn]
    rw [hsum]
    exact Submodule.sum_mem _ fun I _ ↦ smul_mem_polyForm (qI I).2 (altBasisForm V k I)
  let q : polyForm V r k := ⟨q_fn, hq_mem⟩
  refine ⟨q, fun m hm ↦ ?_⟩
  have hdrop_poly : ∀ I : Set.powersetCard (Fin (finrank ℝ V)) k,
      wkpDropOrderL U p (r + 1) n_ord hrn (ofPolyForm hU.isBounded p n_ord r k q I) =
        ofPolyScalar hU.isBounded p (r + 1) (qI I) := fun I ↦ by
    apply Wkp.ext (r + 1)
    apply Lp.ext_iff.mpr
    rw [value_wkpDropOrderL, ofPolyForm_apply]
    have hcoord_eq : (fun x ↦ altFormCoord V k I (q.1 x)) = (qI I).1 := funext fun x ↦ by
      simp [q, q_fn]
    have hae1 : (Wkp.value n_ord (ofPolyScalar hU.isBounded p n_ord
        ⟨fun x ↦ altFormCoord V k I (q.1 x),
          altFormCoord_mem_polyScalar_of_mem_polyForm q.2 I⟩) : V → ℝ) =ᵐ[
          volume.restrict (U : Set V)] (fun x ↦ altFormCoord V k I (q.1 x)) :=
      value_ofPolyScalar_ae hU.isBounded p n_ord _
    have hae2 : (fun x ↦ altFormCoord V k I (q.1 x)) =ᵐ[volume.restrict (U : Set V)] (qI I).1 :=
      ae_of_all _ fun x ↦ congrFun hcoord_eq x
    exact hae1.trans (hae2.trans (value_ofPolyScalar_ae hU.isBounded p (r + 1) (qI I)).symm)
  calc wkpFormSeminorm m (ω - ofPolyForm hU.isBounded p n_ord r k q)
      = ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          wkpSeminorm m (ω I - ofPolyForm hU.isBounded p n_ord r k q I) := rfl
    _ = ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          wkpSeminorm m (wkpDropOrderL U p (r + 1) n_ord hrn (ω I) -
            ofPolyScalar hU.isBounded p (r + 1) (qI I)) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← wkpSeminorm_wkpDropOrderL_of_le U p hm hrn, map_sub, hdrop_poly I]
    _ ≤ ∑ I : Set.powersetCard (Fin (finrank ℝ V)) k,
          C * (diam (U : Set V)) ^ (r + 1 - m) *
            wkpSeminorm (r + 1) (wkpDropOrderL U p (r + 1) n_ord hrn (ω I)) :=
        Finset.sum_le_sum fun I _ ↦ hqI I m hm
    _ = C * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω := by
        rw [← Finset.mul_sum, wkpFormSeminorm_def]
        congr 1
        exact Finset.sum_congr rfl fun I _ ↦ wkpSeminorm_wkpDropOrderL_of_le U p le_rfl hrn (ω I)

/-- The $L^2(U)$-orthogonal polynomial projector `WkpForm U p n_ord k → polyForm V r k` on a
`θ`-chunky star-shaped open set `U`. -/
def wkpFormL2Proj {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ) (ω : WkpForm U p n_ord k) :
    polyForm V r k :=
  formL2Proj (U : Set V) (hU.isL2Admissible_polyForm r k) (wkpFormValue ω)

theorem wkpFormL2Proj_def {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ) (ω : WkpForm U p n_ord k) :
    wkpFormL2Proj hU r ω =
      formL2Proj (U : Set V) (hU.isL2Admissible_polyForm r k) (wkpFormValue ω) := rfl

private theorem integrableOn_pair_wkpFormValue {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ)
    (ω : WkpForm U p n_ord k) :
    ∀ μ ∈ polyForm V r k,
      IntegrableOn (fun x ↦ alternatingFormInner V k (wkpFormValue ω x) (μ x))
        (U : Set V) volume := by
  obtain ⟨_, _, hproj⟩ := exists_formL2Proj_l2_le_lpNorm_of_chunky (V := V) hU.theta_pos r k
  exact (hproj p U hU le_rfl (hU.isL2Admissible_polyForm r k) (wkpFormValue_memLp ω)).1

/-- `formL2Proj` depends only on the a.e. equivalence class on `U`. -/
theorem formL2Proj_eq_of_ae_eq {U : Set V} {k : ℕ} {X : Submodule ℝ (DiffForm V k)}
    (hX : IsL2Admissible U X) {η₁ η₂ : DiffForm V k}
    (hae : η₁ =ᵐ[volume.restrict U] η₂)
    (h₁ : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V k (η₁ x) (μ x)) U volume) :
    formL2Proj U hX η₁ = formL2Proj U hX η₂ := by
  have h₂ : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V k (η₂ x) (μ x)) U volume :=
    fun μ hμ ↦ (h₁ μ hμ).congr_fun_ae (by filter_upwards [hae] with x hx; rw [hx])
  refine eq_formL2Proj_of_forall_formL2Inner U hX h₂ fun μ hμ ↦ ?_
  rw [formL2Inner_formL2Proj U hX h₁ hμ, formL2Inner_def, formL2Inner_def]
  exact integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])

/-- `wkpFormL2Proj` reproduces every polynomial form `q : polyForm V r k`. -/
@[simp]
theorem wkpFormL2Proj_ofPolyForm {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ) (q : polyForm V r k) :
    wkpFormL2Proj hU r (ofPolyForm hU.isBounded p n_ord r k q) = q := by
  rw [wkpFormL2Proj_def, formL2Proj_eq_of_ae_eq (hU.isL2Admissible_polyForm r k)
    (wkpFormValue_ofPolyForm_ae hU.isBounded p n_ord r k q)
    (integrableOn_pair_wkpFormValue hU r _)]
  exact Subtype.ext (formL2Proj_eq_self_of_mem (U : Set V) (hU.isL2Admissible_polyForm r k) q.2)

/-- Additivity of `wkpFormL2Proj` on `WkpForm`. -/
theorem wkpFormL2Proj_add {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ) (ω₁ ω₂ : WkpForm U p n_ord k) :
    wkpFormL2Proj hU r (ω₁ + ω₂) = wkpFormL2Proj hU r ω₁ + wkpFormL2Proj hU r ω₂ := by
  rw [wkpFormL2Proj_def, formL2Proj_eq_of_ae_eq (hU.isL2Admissible_polyForm r k)
    (wkpFormValue_add_ae ω₁ ω₂) (integrableOn_pair_wkpFormValue hU r _)]
  exact formL2Proj_add (U : Set V) (hU.isL2Admissible_polyForm r k)
    (integrableOn_pair_wkpFormValue hU r ω₁) (integrableOn_pair_wkpFormValue hU r ω₂)

/-- Subtraction law for `wkpFormL2Proj` against a polynomial form. -/
theorem wkpFormL2Proj_sub_ofPolyForm {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n_ord k : ℕ} (r : ℕ) (ω : WkpForm U p n_ord k)
    (q : polyForm V r k) :
    wkpFormL2Proj hU r (ω - ofPolyForm hU.isBounded p n_ord r k q) = wkpFormL2Proj hU r ω - q := by
  have h := wkpFormL2Proj_add hU r (ω - ofPolyForm hU.isBounded p n_ord r k q)
    (ofPolyForm hU.isBounded p n_ord r k q)
  rw [sub_add_cancel, wkpFormL2Proj_ofPolyForm] at h
  exact eq_sub_of_add_eq h.symm

/-- **$W^{m,p}$ approximation of the $L^2$-projector onto `polyForm V r k`** (Di Pietro–Droniou
2020, Theorem 1.45): for every `θ > 0` and `r, k : ℕ`, there exists `C > 0` (independent of `p`,
`U`, `n_ord`) such that on every `θ`-chunky star-shaped domain `U`, every `1 ≤ p ≤ ∞`, every
`r + 1 ≤ n_ord`, every `ω : WkpForm U p n_ord k`, and every `m ≤ r + 1`,
`|ω - π_r ω|_{W^{m,p}(U)} ≤ C h_U^{r + 1 - m} |ω|_{W^{r+1,p}(U)}`. -/
theorem exists_wkpFormL2Proj_wkpFormSeminorm_sub_le {θ : ℝ} (hθ : 0 < θ) (r k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V) (hU : IsChunkyStarShaped θ U)
      {n_ord : ℕ}, r + 1 ≤ n_ord → ∀ (ω : WkpForm U p n_ord k),
        ∀ m ≤ r + 1,
          wkpFormSeminorm m
            (ω - ofPolyForm hU.isBounded p n_ord r k (wkpFormL2Proj hU r ω)) ≤
            C * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω := by
  obtain ⟨C_DS, hC_DS, hDS⟩ := exists_polyForm_wkpFormSeminorm_sub_le (V := V) hθ r k
  obtain ⟨C_eq, hC_eq, hsem_le⟩ := exists_wkpFormSeminorm_le_lpNorm_iteratedFDeriv (V := V) k
  obtain ⟨C_0, hC_0, hlp0⟩ := exists_lpNorm_wkpFormValue_le_wkpFormSeminorm_zero (V := V) k
  obtain ⟨C_proj, hC_proj, hproj⟩ := exists_formL2Proj_l2_le_lpNorm_of_chunky (V := V) hθ r k
  have hinv_all : ∀ m : Fin (r + 2), ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V), IsChunkyStarShaped θ U →
        ∀ q ∈ polyForm V r k,
          lpNorm (iteratedFDeriv ℝ m.val q) p (volume.restrict (U : Set V)) ≤
            C * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m.val : ℝ)) *
              Real.sqrt (formL2Inner (U : Set V) k q q) :=
    fun m ↦ exists_polyForm_inverse_le_of_chunky (V := V) hθ r k m.val
  choose C_inv hC_inv hinv using hinv_all
  let C_inv_max : ℝ := (∑ m : Fin (r + 2), C_inv m) + 1
  have hC_inv_max : 0 < C_inv_max := by
    have hsum : 0 ≤ ∑ m : Fin (r + 2), C_inv m := Finset.sum_nonneg fun m _ ↦ (hC_inv m).le
    linarith
  let C_tot : ℝ := C_DS + C_eq * C_inv_max * C_proj * C_0 * C_DS
  refine ⟨C_tot, by positivity, fun p _ U hU {n_ord} hrn ω m hm ↦ ?_⟩
  obtain ⟨q_DS, hq_DS⟩ := hDS p U hU hrn ω
  let η : WkpForm U p n_ord k := ω - ofPolyForm hU.isBounded p n_ord r k q_DS
  let πη : polyForm V r k := wkpFormL2Proj hU r η
  have hsplit : ω - ofPolyForm hU.isBounded p n_ord r k (wkpFormL2Proj hU r ω) =
      η - ofPolyForm hU.isBounded p n_ord r k πη := by
    have hproj_sub : πη = wkpFormL2Proj hU r ω - q_DS := wkpFormL2Proj_sub_ofPolyForm hU r ω q_DS
    rw [hproj_sub, map_sub]
    simp only [η]
    abel
  rw [hsplit]
  have htri : wkpFormSeminorm m (η - ofPolyForm hU.isBounded p n_ord r k πη) ≤
      wkpFormSeminorm m η + wkpFormSeminorm m (ofPolyForm hU.isBounded p n_ord r k πη) :=
    wkpFormSeminorm_sub_le m η _
  have hterm1 : wkpFormSeminorm m η ≤
      C_DS * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω := hq_DS m hm
  have hterm2 : wkpFormSeminorm m (ofPolyForm hU.isBounded p n_ord r k πη) ≤
      (C_eq * C_inv_max * C_proj * C_0 * C_DS) * (diam (U : Set V)) ^ (r + 1 - m) *
        wkpFormSeminorm (r + 1) ω := by
    let mF : Fin (r + 2) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hC_inv_le : C_inv mF ≤ C_inv_max := by
      have h1 : C_inv mF ≤ ∑ j : Fin (r + 2), C_inv j :=
        Finset.single_le_sum (fun j _ ↦ (hC_inv j).le) (Finset.mem_univ mF)
      linarith
    have hstep1 : wkpFormSeminorm m (ofPolyForm hU.isBounded p n_ord r k πη) ≤
        C_eq * lpNorm (iteratedFDeriv ℝ m πη.1) p (volume.restrict (U : Set V)) :=
      hsem_le p (hm.trans hrn) ((contDiff_of_mem_polyForm πη.2).contDiffOn.of_le (by simp))
        (wkpFormValue_ofPolyForm_ae hU.isBounded p n_ord r k πη)
    have hstep2 : lpNorm (iteratedFDeriv ℝ m πη.1) p (volume.restrict (U : Set V)) ≤
        C_inv_max *
          (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
          Real.sqrt (formL2Inner (U : Set V) k πη.1 πη.1) := by
      refine (hinv mF p U hU πη.1 πη.2).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_inv_le (Real.rpow_nonneg diam_nonneg _))
        (Real.sqrt_nonneg _)
    have hstep3 : Real.sqrt (formL2Inner (U : Set V) k πη.1 πη.1) ≤
        C_proj * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
          lpNorm (wkpFormValue η) p (volume.restrict (U : Set V)) :=
      (hproj p U hU le_rfl (hU.isL2Admissible_polyForm r k) (wkpFormValue_memLp η)).2
    have hstep4 : lpNorm (wkpFormValue η) p (volume.restrict (U : Set V)) ≤
        C_0 * (C_DS * (diam (U : Set V)) ^ (r + 1) * wkpFormSeminorm (r + 1) ω) := by
      refine (hlp0 p η).trans ?_
      have h0 := hq_DS 0 (Nat.zero_le (r + 1))
      rw [Nat.sub_zero] at h0
      exact mul_le_mul_of_nonneg_left h0 hC_0.le
    rcases Nat.eq_zero_or_pos (finrank ℝ V) with hd0 | hd_pos
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
      have hdiam0 : diam (U : Set V) = 0 :=
        Metric.diam_subsingleton Set.subsingleton_of_subsingleton
      cases m with
      | zero =>
        rw [hd0, Nat.cast_zero, zero_mul, sub_zero, Real.rpow_zero, mul_one] at hstep2
        rw [hd0, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one] at hstep3
        calc wkpFormSeminorm 0 (ofPolyForm hU.isBounded p n_ord r k πη)
            ≤ C_eq * lpNorm (iteratedFDeriv ℝ 0 πη.1) p (volume.restrict (U : Set V)) := hstep1
          _ ≤ C_eq * (C_inv_max * Real.sqrt (formL2Inner (U : Set V) k πη.1 πη.1)) :=
              mul_le_mul_of_nonneg_left hstep2 hC_eq.le
          _ ≤ C_eq * (C_inv_max *
                (C_proj * lpNorm (wkpFormValue η) p (volume.restrict (U : Set V)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC_inv_max.le) hC_eq.le
          _ ≤ C_eq * (C_inv_max *
                (C_proj * (C_0 * (C_DS * (diam (U : Set V)) ^ (r + 1) *
                  wkpFormSeminorm (r + 1) ω)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hstep4 hC_proj.le) hC_inv_max.le) hC_eq.le
          _ = (C_eq * C_inv_max * C_proj * C_0 * C_DS) * (diam (U : Set V)) ^ (r + 1 - 0) *
                wkpFormSeminorm (r + 1) ω := by rw [Nat.sub_zero]; ring
      | succ m' =>
        have hderiv0 : iteratedFDeriv ℝ (m' + 1) πη.1 = 0 := by
          funext x
          apply ContinuousMultilinearMap.ext
          intro v
          have hv0 : v = 0 := funext fun i ↦ Subsingleton.elim (v i) 0
          rw [hv0, (iteratedFDeriv ℝ (m' + 1) πη.1 x).map_coord_zero (0 : Fin (m' + 1)) rfl]
          rfl
        rw [hderiv0, lpNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hstep1
        exact hstep1.trans (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg diam_nonneg _))
          (wkpFormSeminorm_nonneg (r + 1) ω))
    · have hh : 0 < diam (U : Set V) := hU.diam_pos hd_pos
      have hpow_comb :
          (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
            (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
            (diam (U : Set V)) ^ (r + 1) = (diam (U : Set V)) ^ (r + 1 - m) := by
        rw [← Real.rpow_add hh, ← Real.rpow_natCast (diam (U : Set V)) (r + 1),
          ← Real.rpow_add hh, ← Real.rpow_natCast (diam (U : Set V)) (r + 1 - m)]
        congr 1
        rw [Nat.cast_sub hm]
        ring
      calc wkpFormSeminorm m (ofPolyForm hU.isBounded p n_ord r k πη)
          ≤ C_eq * lpNorm (iteratedFDeriv ℝ m πη.1) p (volume.restrict (U : Set V)) := hstep1
        _ ≤ C_eq * (C_inv_max *
              (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
              Real.sqrt (formL2Inner (U : Set V) k πη.1 πη.1)) :=
            mul_le_mul_of_nonneg_left hstep2 hC_eq.le
        _ ≤ C_eq * (C_inv_max *
              (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
              (C_proj * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
                lpNorm (wkpFormValue η) p (volume.restrict (U : Set V)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3
              (mul_nonneg hC_inv_max.le (Real.rpow_nonneg hh.le _))) hC_eq.le
        _ ≤ C_eq * (C_inv_max *
              (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
              (C_proj * (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
                (C_0 * (C_DS * (diam (U : Set V)) ^ (r + 1) * wkpFormSeminorm (r + 1) ω)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstep4
                (mul_nonneg hC_proj.le (Real.rpow_nonneg hh.le _)))
              (mul_nonneg hC_inv_max.le (Real.rpow_nonneg hh.le _))) hC_eq.le
        _ = (C_eq * C_inv_max * C_proj * C_0 * C_DS) *
              ((diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * ((p⁻¹).toReal - 2⁻¹) - (m : ℝ)) *
                (diam (U : Set V)) ^ ((finrank ℝ V : ℝ) * (2⁻¹ - (p⁻¹).toReal)) *
                (diam (U : Set V)) ^ (r + 1)) * wkpFormSeminorm (r + 1) ω := by ring
        _ = (C_eq * C_inv_max * C_proj * C_0 * C_DS) * (diam (U : Set V)) ^ (r + 1 - m) *
              wkpFormSeminorm (r + 1) ω := by rw [hpow_comb]
  calc wkpFormSeminorm m (η - ofPolyForm hU.isBounded p n_ord r k πη)
      ≤ wkpFormSeminorm m η + wkpFormSeminorm m (ofPolyForm hU.isBounded p n_ord r k πη) := htri
    _ ≤ C_DS * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω +
          (C_eq * C_inv_max * C_proj * C_0 * C_DS) * (diam (U : Set V)) ^ (r + 1 - m) *
            wkpFormSeminorm (r + 1) ω := add_le_add hterm1 hterm2
    _ = C_tot * (diam (U : Set V)) ^ (r + 1 - m) * wkpFormSeminorm (r + 1) ω := by
        simp only [C_tot]; ring

end Approximation

/-! ### Section 5: Concrete 2D Unit-Disk Non-Vacuity Witness -/

section Witness

/-- Active non-vacuity witness on the 2D unit disk `U = ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`
(`d = 2`, `s = 2`, `p = 2`, `k = 1`, `r = 0`): a linear polynomial `1`-form `ω ∈ W^{2,2}Λ¹(U)`
whose `morreyClosureForm` boundary evaluation at `(1, 0) ∉ U` is nonzero, whose scaled seminorm
`|ω|_{W^{(1,2),2}Λ¹(U)}` is strictly positive, and whose degree-`0` $L^2$-projection differs from
`ω`. -/
theorem exists_nontrivial_sobolevForm_euclideanFin2 :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hU := isChunkyStarShaped_unitBall_euclideanFin2
    have hp : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞) < (2 : ℕ) * (2 : ℝ≥0∞) := by
      simp; norm_num
    ∃ (ω : WkpForm U 2 2 1) (z : closure (U : Set (EuclideanSpace ℝ (Fin 2)))),
      z.1 ∉ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
      morreyClosureForm hU hp le_rfl ω z ≠ 0 ∧
      0 < wkpFormScaledSeminorm 0 2 ω ∧
      ofPolyForm hU.isBounded 2 2 0 1 (wkpFormL2Proj hU 0 ω) ≠ ω := by
  intro U hU hp
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₀_mem : (fun x : EuclideanSpace ℝ (Fin 2) ↦ e₀ x) ∈
      polyScalar (EuclideanSpace ℝ (Fin 2)) 1 := by
    have h1 := prod_mem_homogPolyScalarAt (0 : EuclideanSpace ℝ (Fin 2)) (fun _ : Fin 1 ↦ e₀)
    exact homogPolyScalarAt_le_polyScalar 0 le_rfl (by simpa using h1)
  let dx₀ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    alternatingFormEquiv (EuclideanSpace ℝ (Fin 2)) 1
      (exteriorPower.ιMulti ℝ 1 ![EuclideanSpace.basisFun (Fin 2) ℝ 0])
  have hq_mem : (fun x : EuclideanSpace ℝ (Fin 2) ↦ e₀ x • dx₀) ∈
      polyForm (EuclideanSpace ℝ (Fin 2)) 1 1 :=
    smul_mem_polyForm he₀_mem dx₀
  let q : polyForm (EuclideanSpace ℝ (Fin 2)) 1 1 := ⟨fun x ↦ e₀ x • dx₀, hq_mem⟩
  let ω : WkpForm U 2 2 1 := ofPolyForm hU.isBounded 2 2 1 1 q
  let pt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hpt_norm : ‖pt‖ = 1 := by simp [pt]
  have hpt_cl : pt ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    change pt ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hpt_norm]
  have hpt_not_U : pt ∉ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    change pt ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [mem_ball_zero_iff, hpt_norm]
    exact lt_irrefl 1
  have hpt_eq : pt = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i; simp [pt, EuclideanSpace.basisFun_apply]
  have hdx₀_val : dx₀ ![pt] = 1 := by
    rw [hpt_eq, show dx₀ = alternatingFormEquiv (EuclideanSpace ℝ (Fin 2)) 1
      (exteriorPower.ιMulti ℝ 1 ![EuclideanSpace.basisFun (Fin 2) ℝ 0]) from rfl,
      alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
    simp
  have he₀_pt : e₀ pt = 1 := by simp [e₀, pt]
  have hmor_ne : morreyClosureForm hU hp le_rfl ω ⟨pt, hpt_cl⟩ ≠ 0 := by
    rw [morreyClosureForm_ofPolyForm]
    intro h0
    have heval : q.1 pt ![pt] = 0 := by rw [h0]; rfl
    have h1 : q.1 pt ![pt] = 1 := by
      simp [q, he₀_pt, hdx₀_val]
    linarith
  have hsemi1_pos : 0 < wkpFormSeminorm 1 ω := by
    obtain ⟨C, hC, hlow⟩ :=
      exists_lpNorm_iteratedFDeriv_le_wkpFormSeminorm (V := EuclideanSpace ℝ (Fin 2)) 1
    have hlp_le := hlow 2 (show (1 : ℕ) ≤ 2 by omega)
      ((contDiff_of_mem_polyForm q.2).contDiffOn.of_le (by simp))
      (wkpFormValue_ofPolyForm_ae hU.isBounded 2 2 1 1 q)
    have hderiv_pos :
        0 < lpNorm (iteratedFDeriv ℝ 1 q.1) 2 (volume.restrict (U : Set _)) := by
      have hconst : ∀ x : EuclideanSpace ℝ (Fin 2),
          ‖iteratedFDeriv ℝ 1 q.1 x‖ = ‖e₀.smulRight dx₀‖ := fun x ↦ by
        rw [norm_iteratedFDeriv_one, (e₀.hasFDerivAt.smul_const dx₀).fderiv]
      have hne_c : e₀.smulRight dx₀ ≠ 0 := fun h0 ↦ by
        have hval := congrArg (fun L ↦ L pt ![pt]) h0
        simp [he₀_pt, hdx₀_val] at hval
      have hlp_eq : lpNorm (iteratedFDeriv ℝ 1 q.1) 2 (volume.restrict (U : Set _)) =
          lpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e₀.smulRight dx₀) 2
            (volume.restrict (U : Set _)) := by
        rw [lpNorm, lpNorm]
        congr 1
        refine eLpNorm_congr_norm_ae
          ((contDiff_of_mem_polyForm q.2).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          aestronglyMeasurable_const (ae_of_all _ hconst)
      rw [hlp_eq, lpNorm_const' (by norm_num) (by norm_num)]
      have hvol : 0 < (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))).real Set.univ := by
        rw [Measure.real, Measure.restrict_apply_univ]
        exact ENNReal.toReal_pos hU.measure_pos.ne' hU.measure_ne_top
      exact mul_pos (norm_pos_iff.mpr hne_c) (Real.rpow_pos_of_pos hvol _)
    nlinarith
  have hscaled_pos : 0 < wkpFormScaledSeminorm 0 2 ω :=
    lt_of_lt_of_le hsemi1_pos (wkpFormSeminorm_r_succ_le_scaled 0 2 ω)
  have hproj_ne : ofPolyForm hU.isBounded 2 2 0 1 (wkpFormL2Proj hU 0 ω) ≠ ω := by
    intro heq
    have h0 : wkpFormSeminorm 1 ω = 0 := by
      rw [← heq, wkpFormSeminorm_ofPolyForm_eq_zero_of_lt hU.isBounded 2 (by omega)]
    linarith
  exact ⟨ω, ⟨pt, hpt_cl⟩, hpt_not_U, hmor_ne, hscaled_pos, hproj_ne⟩

end Witness

end ExteriorCalculus
