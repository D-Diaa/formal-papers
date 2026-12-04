/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P2.EulerDivision
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P2.TriangularBiorth
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Periodic Schauder Bases with Multiplicity on `AnalyticSchwartz` Quotients

This module establishes the Schauder-basis theorem for the quotient Fréchet space
`Q = PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b` and its strong dual `StrongDual ℂ Q`,
under Diophantine separation `IsDiophantineSeparated c b` of the zero lattices of the finite
Euler product `eulerProd c b`:

1. **Spectral index set `SpectralIndex c b`**: a named structure of pairs `(point, order)` with
   `order < eulerMultiplicity c b point`, together with countability (`countable_spectralIndex`),
   infinitude when `0 < N`, and the canonical `ℤ`-parameterization along each lattice `k : Fin N`.
2. **Quotient functionals `quotDerivEvalCLM` and biorthogonal basis `biorthLift` / `biorthQuot`**:
   exact biorthogonality `quotDerivEvalCLM i (biorthQuot j) = δ_{i, j}` and point separation on `Q`.
3. **Individual Euler-factor divisibility (`biorthLift_mem_range_eulerFactorCLM`)**: for any factor
   index `k : Fin N`, every lift `biorthLift i` outside the `k`-th simple-zero slice
   `{(z, 0) | eulerFactor (c k) (b k) z = 0}` lies directly in `range (eulerFactorCLM (c k) (b k))`
   (not merely modulo `eulerProdRange c b`).
4. **Uniform polynomial seminorm growth**: for every continuous seminorm `q` on `Q`, there exist
   `C > 0`, `d : ℕ` (and a polynomial `p : Polynomial ℝ`) such that
   `q (biorthQuot i) ≤ C * (1 + |n|)^d` uniformly over `0 ≤ m < eulerMultiplicity c b z_{k, n}`.
5. **Rapid decay of coordinate slices in `s(ℤ)`**: for every `f : PaperLib.AnalyticSchwartz`,
   fixed `k : Fin N`, and fixed `m : ℕ`, the slice
   `n : ℤ ↦ derivEvalCLM (eulerZero (c k) (b k) n) m f` (supported on indices of multiplicity `> m`)
   belongs to `KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1`.
6. **Absolute Schauder basis of `Q` and unconditional Schauder basis of `StrongDual ℂ Q`**:
   every `x : Q` expands absolutely and unconditionally as
   `∑' i, quotDerivEvalCLM i x • biorthQuot i` with unique coefficients, and every
   `ℓ : StrongDual ℂ Q` expands unconditionally in the strong topology as
   `∑' i, ℓ (biorthQuot i) • quotDerivEvalCLM i` with unique coefficients (hence for every
   enumeration `e : ℕ ≃ SpectralIndex c b`).

## Main declarations

- `PaperLib.AnalyticSchwartz.SpectralIndex`, `PaperLib.AnalyticSchwartz.eulerProdRange`,
  `PaperLib.AnalyticSchwartz.quotDerivEvalCLM`, `PaperLib.AnalyticSchwartz.localJet`,
  `PaperLib.AnalyticSchwartz.biorthLift`, `PaperLib.AnalyticSchwartz.biorthQuot`,
  `PaperLib.AnalyticSchwartz.quotDerivEvalCLM_biorthQuot`.
- `PaperLib.AnalyticSchwartz.biorthLift_mem_range_eulerFactorCLM`.
- `PaperLib.AnalyticSchwartz.exists_poly_seminorm_biorthLift_le`,
  `PaperLib.AnalyticSchwartz.exists_poly_seminorm_biorthQuot_le`,
  `PaperLib.AnalyticSchwartz.exists_polynomial_seminorm_biorthQuot_le`.
- `PaperLib.AnalyticSchwartz.isKotheSeq_derivEval_slice`,
  `PaperLib.AnalyticSchwartz.derivEvalSliceKothe`.
- `PaperLib.AnalyticSchwartz.summable_seminorm_quotDerivEval_smul_biorthQuot`,
  `PaperLib.AnalyticSchwartz.hasSum_quotDerivEval_smul_biorthQuot`,
  `PaperLib.AnalyticSchwartz.hasSum_strongDual_biorthQuot_smul_quotDerivEval`.

## References

- A. Pietsch, *Nuclear Locally Convex Spaces*, Ergebnisse der Mathematik und ihrer Grenzgebiete 66,
  Springer-Verlag, Berlin, 1972, DOI: 10.1007/978-3-642-87665-3.
- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics 2, Clarendon Press, Oxford, 1997, DOI: 10.1093/oso/9780198514855.001.0001.
- C. A. Berenstein and B. A. Taylor, *A new look at interpolation theory for entire functions of
  one variable*, Adv. Math. 33 (1979), 109–143, DOI: 10.1016/s0001-8708(79)80002-x.
- B. S. Mityagin, *Approximate dimension and bases in nuclear spaces*, Russian Math. Surveys 16
  (1961), no. 4, 59–127, DOI: 10.1070/rm1961v016n04abeh004109.
- D. Vogt and M. J. Wagner, *Charakterisierung der Quotientenräume von $s$ und eine Vermutung von
  Martineau*, Studia Math. 67 (1980), 225–240, DOI: 10.4064/sm-67-3-225-240.
-/

public section

noncomputable section

open AnalyticSchwartz Bornology Complex Filter Metric Set Topology
open scoped BigOperators Nat NNReal Pointwise

namespace PaperLib

namespace AnalyticSchwartz

/-! ### Spectral index set and quotient space -/

/-- The countable index set of pairs `(z, m)` with `m < eulerMultiplicity c b z` indexing the
periodic derivative-evaluation functionals `D_{z, m}` and their biorthogonal elements `ψ_{z, m}`. -/
@[ext]
structure SpectralIndex {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) : Type where
  /-- Complex zero location `z ∈ ℂ` of the Euler product. -/
  point : ℂ
  /-- Derivative order `m ∈ ℕ` at `point`. -/
  order : ℕ
  /-- Multiplicity bound `order < eulerMultiplicity c b point`. -/
  order_lt : order < eulerMultiplicity c b point

instance {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ} : DecidableEq (SpectralIndex c b) :=
  fun i j ↦ decidable_of_iff (i.point = j.point ∧ i.order = j.order)
    ⟨fun ⟨hp, ho⟩ ↦ SpectralIndex.ext hp ho, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- The closed submodule `range (eulerProdCLM c b)` of `PaperLib.AnalyticSchwartz`. -/
@[expose]
def eulerProdRange {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) :
    Submodule ℂ PaperLib.AnalyticSchwartz :=
  LinearMap.range (eulerProdCLM c b).toLinearMap

/-- `eulerProdRange c b` is a closed submodule of `PaperLib.AnalyticSchwartz`. -/
theorem isClosed_eulerProdRange {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) :
    IsClosed (eulerProdRange c b : Set PaperLib.AnalyticSchwartz) :=
  isClosed_range_eulerProdCLM hc hb

/-- Every `z : ℂ` with `0 < eulerMultiplicity c b z` is of the form `eulerZero (c k) (b k) n`
for some `k : Fin N` and `n : ℤ`. -/
theorem exists_eulerZero_of_pos_multiplicity {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) {z : ℂ}
    (hz : 0 < eulerMultiplicity c b z) :
    ∃ (k : Fin N) (n : ℤ), z = eulerZero (c k) (b k) n := by
  obtain ⟨k, hk0⟩ := (eulerMultiplicity_pos_iff c b z).mp hz
  obtain ⟨n, rfl⟩ := (eulerFactor_eq_zero_iff (hc k) (hb k) z).mp hk0
  exact ⟨k, n, rfl⟩

/-- Every `i : SpectralIndex c b` has `i.point.re = 0` (lies on `i ℝ`). -/
theorem spectralIndex_re_eq_zero {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (i : SpectralIndex c b) :
    i.point.re = 0 := by
  obtain ⟨k, n, hkn⟩ :=
    exists_eulerZero_of_pos_multiplicity hc hb (lt_of_le_of_lt (Nat.zero_le _) i.order_lt)
  rw [hkn, eulerZero_re]

/-- Every `i : SpectralIndex c b` satisfies `i.order < N`. -/
theorem spectralIndex_order_lt {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ} (i : SpectralIndex c b) :
    i.order < N :=
  lt_of_lt_of_le i.order_lt (eulerMultiplicity_le c b i.point)

/-- `SpectralIndex c b` is countable whenever `‖c k‖ = 1` and `Real.log (b k) ≠ 0`. -/
theorem countable_spectralIndex {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) :
    Countable (SpectralIndex c b) := by
  classical
  have hch : ∀ i : SpectralIndex c b,
      ∃ kn : Fin N × ℤ, i.point = eulerZero (c kn.1) (b kn.1) kn.2 :=
    fun i ↦ by
      obtain ⟨k, n, hkn⟩ :=
        exists_eulerZero_of_pos_multiplicity hc hb (lt_of_le_of_lt (Nat.zero_le _) i.order_lt)
      exact ⟨(k, n), hkn⟩
  choose f hf using hch
  refine Function.Injective.countable (f := fun i : SpectralIndex c b ↦ (f i, i.order)) ?_
  intro i₁ i₂ h
  have h1 : f i₁ = f i₂ := (Prod.mk.inj h).1
  have h2 : i₁.order = i₂.order := (Prod.mk.inj h).2
  ext
  · rw [hf i₁, hf i₂, h1]
  · exact h2

/-- Canonical inclusion of `ℤ` into `SpectralIndex c b` along the `k`-th lattice at order `0`. -/
@[expose]
def spectralIndexOfZero {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ j, ‖c j‖ = 1) (hb : ∀ j, Real.log (b j) ≠ 0) (k : Fin N) (n : ℤ) :
    SpectralIndex c b :=
  ⟨eulerZero (c k) (b k) n, 0,
    (eulerMultiplicity_pos_iff c b _).mpr ⟨k, eulerFactor_eulerZero (hc k) (hb k) n⟩⟩

/-- When `0 < N`, `SpectralIndex c b` is countably infinite, hence admits a bijection
`ℕ ≃ SpectralIndex c b`. -/
theorem infinite_spectralIndex {N : ℕ} (hN : 0 < N) {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ j, ‖c j‖ = 1) (hb : ∀ j, Real.log (b j) ≠ 0) :
    Infinite (SpectralIndex c b) := by
  refine Infinite.of_injective (spectralIndexOfZero hc hb ⟨0, hN⟩) ?_
  intro m n h
  have h1 : eulerZero (c ⟨0, hN⟩) (b ⟨0, hN⟩) m = eulerZero (c ⟨0, hN⟩) (b ⟨0, hN⟩) n :=
    congrArg SpectralIndex.point h
  exact eulerZero_injective (c ⟨0, hN⟩) (hb ⟨0, hN⟩) h1

/-- Quotient continuous linear functional `D_{z, m}` descending from `PaperLib.AnalyticSchwartz` to
`PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`. -/
@[expose]
def quotDerivEvalCLM {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (i : SpectralIndex c b) :
    StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :=
  let L : (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) →ₗ[ℂ] ℂ :=
    (eulerProdRange c b).liftQ (derivEvalCLM i.point i.order).toLinearMap (by
      intro f hf
      rw [LinearMap.mem_ker]
      exact (mem_range_eulerProdCLM_iff hc hb f).mp hf i.point i.order i.order_lt)
  { toLinearMap := L
    cont := (eulerProdRange c b).isQuotientMap_mkQ.continuous_iff.mpr
      (derivEvalCLM i.point i.order).continuous }

@[simp, grind =]
theorem quotDerivEvalCLM_mk {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (i : SpectralIndex c b) (f : PaperLib.AnalyticSchwartz) :
    quotDerivEvalCLM hc hb i (Submodule.Quotient.mk f) = derivEvalCLM i.point i.order f := rfl

theorem quotDerivEvalCLM_mkQ {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (i : SpectralIndex c b) (f : PaperLib.AnalyticSchwartz) :
    quotDerivEvalCLM hc hb i ((eulerProdRange c b).mkQ f) = derivEvalCLM i.point i.order f := rfl

/-- The quotient functionals `{quotDerivEvalCLM hc hb i}` separate points of
`PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`. -/
theorem eq_zero_of_forall_quotDerivEvalCLM_eq_zero {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    {x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b}
    (hx : ∀ i : SpectralIndex c b, quotDerivEvalCLM hc hb i x = 0) :
    x = 0 := by
  obtain ⟨f, rfl⟩ := (eulerProdRange c b).mkQ_surjective x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (mem_range_eulerProdCLM_iff hc hb f).mpr fun z₀ m hm ↦ hx ⟨z₀, m, hm⟩

/-! ### Local jet vectors and explicit biorthogonal lifts `biorthLift` / `biorthQuot` -/

/-- The `r`-th local jet vector at `z₀` (of multiplicity `M = eulerMultiplicity c b z₀`):
`localJet hb z₀ r = divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀ (M - r.1) _`.
It has analytic order `r.1` at `z₀`, and order `eulerMultiplicity c b z₁` at every `z₁ ≠ z₀`. -/
@[expose]
def localJet {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ} (hb : ∀ k, Real.log (b k) ≠ 0)
    (z₀ : ℂ) (r : Fin (eulerMultiplicity c b z₀)) : PaperLib.AnalyticSchwartz :=
  let L := eulerProdCLM c b (shiftedGaussian z₀)
  have hord : analyticOrderAt (L : ℂ → ℂ) z₀ = (eulerMultiplicity c b z₀ : ℕ∞) :=
    analyticOrderAt_eulerProdCLM hb (shiftedGaussian z₀) (shiftedGaussian_ne_zero z₀ z₀)
  divSubPow L z₀ (eulerMultiplicity c b z₀ - r.1)
    (by rw [hord]; exact_mod_cast Nat.sub_le (eulerMultiplicity c b z₀) r.1)

/-- Exact analytic order of `localJet hb z₀ r` at `z₀` is `r.1`. -/
theorem analyticOrderAt_localJet_self {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (z₀ : ℂ) (r : Fin (eulerMultiplicity c b z₀)) :
    analyticOrderAt (localJet hb z₀ r : ℂ → ℂ) z₀ = (r.1 : ℕ∞) := by
  unfold localJet
  have hord : analyticOrderAt (eulerProdCLM c b (shiftedGaussian z₀) : ℂ → ℂ) z₀ =
      (eulerMultiplicity c b z₀ : ℕ∞) :=
    analyticOrderAt_eulerProdCLM hb (shiftedGaussian z₀) (shiftedGaussian_ne_zero z₀ z₀)
  have hle : ((eulerMultiplicity c b z₀ - r.1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (eulerProdCLM c b (shiftedGaussian z₀) : ℂ → ℂ) z₀ := by
    rw [hord]; exact_mod_cast Nat.sub_le (eulerMultiplicity c b z₀) r.1
  have hsub := analyticOrderAt_divSubPow_eq_sub (eulerProdCLM c b (shiftedGaussian z₀))
    hord (Nat.sub_le (eulerMultiplicity c b z₀) r.1) hle
  have hcancel : eulerMultiplicity c b z₀ - (eulerMultiplicity c b z₀ - r.1) = r.1 :=
    Nat.sub_sub_self r.2.le
  rw [hcancel] at hsub
  exact hsub

/-- Exact diagonal derivative formula:
`derivEvalCLM z₀ r.1 (localJet hb z₀ r) = (r.1)! * divSubPow L z₀ M _ z₀`. -/
theorem derivEvalCLM_localJet_self {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (z₀ : ℂ) (r : Fin (eulerMultiplicity c b z₀))
    (hleM : (eulerMultiplicity c b z₀ : ℕ∞) ≤
      analyticOrderAt (eulerProdCLM c b (shiftedGaussian z₀) : ℂ → ℂ) z₀) :
    derivEvalCLM z₀ r.1 (localJet hb z₀ r) =
      (r.1 ! : ℂ) *
        divSubPow (eulerProdCLM c b (shiftedGaussian z₀)) z₀
          (eulerMultiplicity c b z₀) hleM z₀ := by
  rw [derivEvalCLM_apply]
  have hle_r : (r.1 : ℕ∞) ≤ analyticOrderAt (localJet hb z₀ r : ℂ → ℂ) z₀ :=
    le_of_eq (analyticOrderAt_localJet_self hb z₀ r).symm
  rw [iteratedDeriv_eq_factorial_mul_divSubPow (localJet hb z₀ r) r.1 hle_r]
  congr 1
  let L := eulerProdCLM c b (shiftedGaussian z₀)
  let g₁ := divSubPow (localJet hb z₀ r) z₀ r.1 hle_r
  let g₂ := divSubPow L z₀ (eulerMultiplicity c b z₀) hleM
  have heq_ne : ∀ s ≠ z₀, g₁ s = g₂ s := fun s hs ↦ by
    have hpow_ne : (s - z₀) ^ eulerMultiplicity c b z₀ ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hs)
    apply mul_left_cancel₀ hpow_ne
    have hpow_split : (s - z₀) ^ eulerMultiplicity c b z₀ =
        (s - z₀) ^ (eulerMultiplicity c b z₀ - r.1) * (s - z₀) ^ r.1 := by
      rw [← pow_add, Nat.sub_add_cancel r.2.le]
    rw [mul_pow_sub_divSubPow L z₀ (eulerMultiplicity c b z₀) hleM s, hpow_split, mul_assoc,
      mul_pow_sub_divSubPow (localJet hb z₀ r) z₀ r.1 hle_r s]
    exact mul_pow_sub_divSubPow L z₀ (eulerMultiplicity c b z₀ - r.1) _ s
  have hev : (g₁ : ℂ → ℂ) =ᶠ[𝓝[≠] z₀] (g₂ : ℂ → ℂ) :=
    eventually_nhdsWithin_of_forall fun s hs ↦ heq_ne s hs
  exact tendsto_nhds_unique
    (g₁.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((g₂.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- Lower-triangularity and diagonal nonvanishing of the local pairing matrix
`A i r = derivEvalCLM z₀ i.1 (localJet hb z₀ r)`. -/
theorem isLowerTriangularUnit_localJet {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (z₀ : ℂ) :
    TriangularBiorth.IsLowerTriangularUnit
      (fun i r : Fin (eulerMultiplicity c b z₀) ↦ derivEvalCLM z₀ i.1 (localJet hb z₀ r)) := by
  refine ⟨fun i r hir ↦ ?_, fun r ↦ ?_⟩
  · change derivEvalCLM z₀ i.1 (localJet hb z₀ r) = 0
    rw [derivEvalCLM_apply]
    apply iteratedDeriv_eq_zero_of_lt_analyticOrderAt
    rw [analyticOrderAt_localJet_self hb z₀ r]
    exact_mod_cast hir
  · change derivEvalCLM z₀ r.1 (localJet hb z₀ r) ≠ 0
    rw [derivEvalCLM_apply]
    exact iteratedDeriv_ne_zero_of_analyticOrderAt_eq _ (analyticOrderAt_localJet_self hb z₀ r)

/-- Vanishing of `localJet hb z₀ r` and its derivatives of order `< eulerMultiplicity c b z₁` at
every other point `z₁ ≠ z₀`. -/
theorem derivEvalCLM_localJet_of_ne {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) {z₀ z₁ : ℂ} (hne : z₁ ≠ z₀)
    (r : Fin (eulerMultiplicity c b z₀)) {m : ℕ} (hm : m < eulerMultiplicity c b z₁) :
    derivEvalCLM z₁ m (localJet hb z₀ r) = 0 := by
  rw [derivEvalCLM_apply]
  unfold localJet
  have hord₁ : (eulerMultiplicity c b z₁ : ℕ∞) ≤
      analyticOrderAt (eulerProdCLM c b (shiftedGaussian z₀) : ℂ → ℂ) z₁ :=
    le_of_eq (analyticOrderAt_eulerProdCLM hb (shiftedGaussian z₀)
      (shiftedGaussian_ne_zero z₀ z₁)).symm
  exact divSubPow_iteratedDeriv_eq_zero_of_ne _ _ hne hord₁ hm

/-- Explicit biorthogonal lift `ψ_{z₀, m} ∈ PaperLib.AnalyticSchwartz` constructed via
lower-triangular back-substitution on the local jets `localJet hb z₀ r`. -/
@[expose]
def biorthLift {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ} (hb : ∀ k, Real.log (b k) ≠ 0)
    (i : SpectralIndex c b) : PaperLib.AnalyticSchwartz :=
  TriangularBiorth.biorthVec
    (fun k : Fin (eulerMultiplicity c b i.point) ↦ (derivEvalCLM i.point k.1).toLinearMap)
    (localJet hb i.point) ⟨i.order, i.order_lt⟩

/-- The biorthogonal basis element `ψ_{z₀, m} mod eulerProdRange c b` in the quotient Fréchet
space `PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`. -/
@[expose]
def biorthQuot {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ} (hb : ∀ k, Real.log (b k) ≠ 0)
    (i : SpectralIndex c b) : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b :=
  (eulerProdRange c b).mkQ (biorthLift hb i)

/-- **Exact global biorthogonality** of `derivEvalCLM` and `biorthLift` in
`PaperLib.AnalyticSchwartz`. -/
theorem derivEvalCLM_biorthLift {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (i j : SpectralIndex c b) :
    derivEvalCLM i.point i.order (biorthLift hb j) = if i = j then 1 else 0 := by
  by_cases hz : i.point = j.point
  · rcases i with ⟨zi, mi, hmi⟩
    rcases j with ⟨zj, mj, hmj⟩
    dsimp only at hz
    subst hz
    have htri := TriangularBiorth.apply_biorthVec
      (fun k : Fin (eulerMultiplicity c b zi) ↦ (derivEvalCLM zi k.1).toLinearMap)
      (localJet hb zi) (isLowerTriangularUnit_localJet hb zi) ⟨mi, hmi⟩ ⟨mj, hmj⟩
    have hlhs : derivEvalCLM zi mi (biorthLift hb ⟨zi, mj, hmj⟩) =
        (if (⟨mi, hmi⟩ : Fin (eulerMultiplicity c b zi)) = ⟨mj, hmj⟩ then 1 else 0) := htri
    rw [hlhs]
    by_cases hm : mi = mj
    · subst hm; simp
    · have hne : (⟨zi, mi, hmi⟩ : SpectralIndex c b) ≠ ⟨zi, mj, hmj⟩ :=
        fun h ↦ hm (congrArg SpectralIndex.order h)
      have hne' : (⟨mi, hmi⟩ : Fin (eulerMultiplicity c b zi)) ≠ ⟨mj, hmj⟩ :=
        fun h ↦ hm (congrArg Fin.val h)
      simp [hne, hne']
  · have hne : i ≠ j := fun h ↦ hz (congrArg SpectralIndex.point h)
    simp only [hne, ite_false]
    exact TriangularBiorth.external_apply_biorthVec_eq_zero _ _ _
      (derivEvalCLM i.point i.order).toLinearMap fun r _ ↦
        derivEvalCLM_localJet_of_ne hb hz r i.order_lt

/-- **Exact global biorthogonality** on the quotient
`PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`. -/
@[simp, grind =]
theorem quotDerivEvalCLM_biorthQuot {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (i j : SpectralIndex c b) :
    quotDerivEvalCLM hc hb i (biorthQuot hb j) = if i = j then 1 else 0 := by
  rw [biorthQuot, quotDerivEvalCLM_mkQ]
  exact derivEvalCLM_biorthLift hb i j

/-! ### Divisibility of biorthogonal lifts by individual Euler factors -/

/-- **Divisibility by an individual Euler factor**: for any factor index `k : Fin N` and every
spectral index `i = ⟨z, m, _⟩` outside the simple-zero slice
`{(z, 0) | eulerFactor (c k) (b k) z = 0}`, the constructed lift `biorthLift hb i` lies
**directly** in `range (eulerFactorCLM (c k) (b k))` (not merely modulo `eulerProdRange c b`). -/
theorem biorthLift_mem_range_eulerFactorCLM {N : ℕ}
    {c : Fin N → ℂ} {b : Fin N → ℝ} (hc : ∀ j, ‖c j‖ = 1) (hb : ∀ j, Real.log (b j) ≠ 0)
    (k : Fin N) (i : SpectralIndex c b)
    (hi : eulerFactor (c k) (b k) i.point ≠ 0 ∨ 1 ≤ i.order) :
    biorthLift hb i ∈ LinearMap.range (eulerFactorCLM (c k) (b k)).toLinearMap := by
  apply TriangularBiorth.biorthVec_mem_submodule
  intro r hr
  have hzero : ∀ n : ℤ, localJet hb i.point r (eulerZero (c k) (b k) n) = 0 := by
    intro n
    set z₁ := eulerZero (c k) (b k) n
    by_cases hzz : z₁ = i.point
    · rw [hzz]
      have hm1 : 1 ≤ r.1 := by
        rcases hi with hne | h1
        · exfalso
          exact hne (hzz ▸ eulerFactor_eulerZero (hc k) (hb k) n)
        · exact le_trans h1 hr
      have h0 := iteratedDeriv_eq_zero_of_lt_analyticOrderAt (localJet hb i.point r) (k := 0)
        (by rw [analyticOrderAt_localJet_self hb i.point r]; exact_mod_cast hm1)
      simpa using h0
    · have hmult1 : 0 < eulerMultiplicity c b z₁ :=
        (eulerMultiplicity_pos_iff c b z₁).mpr ⟨k, eulerFactor_eulerZero (hc k) (hb k) n⟩
      simpa [derivEvalCLM_apply] using derivEvalCLM_localJet_of_ne hb hzz r hmult1
  exact ⟨divEulerFactor (hc k) (hb k) (localJet hb i.point r) hzero,
    eulerFactorCLM_divEulerFactor (hc k) (hb k) (localJet hb i.point r) hzero⟩

/-! ### Uniform polynomial seminorm growth of `biorthLift` and `biorthQuot` -/

/-- Uniform polynomial bound in `1 + ‖z‖` on every strip seminorm
`seminorm (R, m) (biorthLift hb i)` under `IsDiophantineSeparated c b`. -/
theorem exists_poly_seminorm_biorthLift_le {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b) (R m : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ i : SpectralIndex c b,
        seminorm (R, m) (biorthLift hb i) ≤ C * (1 + ‖i.point‖) ^ d := by
  obtain ⟨C₀, d₀, hC₀, hlead⟩ := exists_poly_lower_bound_leading_eulerProd hc hb hsep
  obtain ⟨CeR, hCeR, hbeR⟩ := isBoundedOnStrips_eulerProd c b (R + 2 * N)
  obtain ⟨Ce1, hCe1, hbe1⟩ := isBoundedOnStrips_eulerProd c b (1 + 2 * N)
  set K_R : ℝ := Real.exp (((R + 2 * N : ℕ) : ℝ) ^ 2) *
      ((2 * (1 + ((R + 2 * N : ℕ) : ℝ))) ^ m * ((m ! : ℝ) + 2))
  set K_1 : ℝ := Real.exp (((1 + 2 * N : ℕ) : ℝ) ^ 2) * 2
  set B : ℝ := (N ! : ℝ) * (Ce1 * K_1)
  have hB : 0 ≤ B := by positivity
  set V₀ : ℝ := (3 ^ m) ^ N * (CeR * K_R)
  set C_final : ℝ := ((N : ℝ) + 1) * ((1 + B / C₀) ^ N / C₀) * (V₀ + 1)
  refine ⟨C_final, (N + 1) * d₀ + m, by positivity, fun i ↦ ?_⟩
  set z₀ := i.point
  set M := eulerMultiplicity c b z₀
  have hM_le_N : M ≤ N := eulerMultiplicity_le c b z₀
  have hz₀_re : z₀.re = 0 := spectralIndex_re_eq_zero hc hb i
  obtain ⟨k₀, n₀, hk₀n₀⟩ :=
    exists_eulerZero_of_pos_multiplicity hc hb (lt_of_le_of_lt (Nat.zero_le _) i.order_lt)
  set L := eulerProdCLM c b (shiftedGaussian z₀)
  have hordL : analyticOrderAt (L : ℂ → ℂ) z₀ = (M : ℕ∞) :=
    analyticOrderAt_eulerProdCLM hb (shiftedGaussian z₀) (shiftedGaussian_ne_zero z₀ z₀)
  have hleM : (M : ℕ∞) ≤ analyticOrderAt (L : ℂ → ℂ) z₀ := le_of_eq hordL.symm
  have h1z : 1 ≤ 1 + ‖z₀‖ := by linarith [norm_nonneg z₀]
  have h1z_pow : 1 ≤ (1 + ‖z₀‖) ^ d₀ := one_le_pow₀ h1z
  set δ : ℝ := C₀ / (1 + ‖z₀‖) ^ d₀
  have hδ : 0 < δ := div_pos hC₀ (by positivity)
  have hdiag : ∀ r : Fin M, δ ≤ ‖(derivEvalCLM z₀ r.1).toLinearMap (localJet hb z₀ r)‖ := by
    intro r
    change δ ≤ ‖derivEvalCLM z₀ r.1 (localJet hb z₀ r)‖
    rw [derivEvalCLM_localJet_self hb z₀ r hleM, norm_mul, Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ (r.1 ! : ℝ) := by exact_mod_cast Nat.factorial_pos r.1
    have hlead_z : δ ≤ ‖divSubPow L z₀ M hleM z₀‖ := by
      have h := hlead k₀ n₀ (by rw [← hk₀n₀]; exact hleM)
      simpa only [← hk₀n₀] using h
    exact hlead_z.trans (le_mul_of_one_le_left (norm_nonneg _) hfac)
  have hL_strip_1 : seminorm (1 + 2 * N, 0) L ≤ Ce1 * K_1 := by
    have h1 : seminorm (1 + 2 * N, 0) L ≤
        Ce1 * seminorm (1 + 2 * N, 0) (shiftedGaussian z₀) := by
      rw [seminorm_le_iff]
      intro s hs
      rw [eulerProdCLM_apply, norm_mul]
      calc (1 + ‖s‖) ^ 0 * (‖eulerProd c b s‖ * ‖shiftedGaussian z₀ s‖)
          = ‖eulerProd c b s‖ * ((1 + ‖s‖) ^ 0 * ‖shiftedGaussian z₀ s‖) := by ring
        _ ≤ Ce1 * seminorm (1 + 2 * N, 0) (shiftedGaussian z₀) :=
            mul_le_mul (hbe1 s hs) (mul_norm_le_seminorm (1 + 2 * N) 0 (shiftedGaussian z₀) hs)
              (by positivity) hCe1
    have h2' : seminorm (1 + 2 * N, 0) (shiftedGaussian z₀) ≤ K_1 := by
      rw [seminorm_le_iff]
      intro s hs
      simp only [pow_zero, one_mul, shiftedGaussian_apply, Complex.norm_exp]
      have hre_s : |s.re| ≤ ((1 + 2 * N : ℕ) : ℝ) := mem_closedStrip_iff.mp hs
      have hre_diff : (s - z₀).re = s.re := by simp [Complex.sub_re, hz₀_re]
      have hsq_re : ((s - z₀) ^ 2).re = s.re ^ 2 - (s - z₀).im ^ 2 := by
        simp [sq, Complex.mul_re, hre_diff]
      rw [hsq_re]
      have hre2 : s.re ^ 2 ≤ ((1 + 2 * N : ℕ) : ℝ) ^ 2 := by
        rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) hre_s 2
      have him2 : 0 ≤ (s - z₀).im ^ 2 := sq_nonneg _
      have hexp : Real.exp (s.re ^ 2 - (s - z₀).im ^ 2) ≤
          Real.exp (((1 + 2 * N : ℕ) : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpos : 0 < Real.exp (((1 + 2 * N : ℕ) : ℝ) ^ 2) := Real.exp_pos _
      simp only [K_1]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2' hCe1)
  have hoff : ∀ a r : Fin M, r < a →
      ‖(derivEvalCLM z₀ a.1).toLinearMap (localJet hb z₀ r)‖ ≤ B := by
    intro a r _
    change ‖derivEvalCLM z₀ a.1 (localJet hb z₀ r)‖ ≤ B
    have hpow := pow_mul_norm_derivEvalCLM_le (localJet hb z₀ r)
      (by simp [mem_closedStrip_iff, hz₀_re] : z₀ ∈ closedStrip ((0 : ℕ) : ℝ)) a.1 0
    simp only [pow_zero, one_mul, mul_one, zero_add] at hpow
    have hjet_le : seminorm (1, 0) (localJet hb z₀ r) ≤ Ce1 * K_1 := by
      unfold localJet
      have hle_sub : ((M - r.1 : ℕ) : ℕ∞) ≤ analyticOrderAt (L : ℂ → ℂ) z₀ := by
        rw [hordL]; exact_mod_cast Nat.sub_le M r.1
      have h1 := seminorm_divSubPow_le L z₀ (M - r.1) hle_sub 1 0
      simp only [pow_zero, one_pow, one_mul] at h1
      have h2 : seminorm (1 + 2 * (M - r.1), 0) L ≤ seminorm (1 + 2 * N, 0) L :=
        seminorm_mono (by omega) le_rfl L
      exact h1.trans (h2.trans hL_strip_1)
    have hfac_le : (a.1 ! : ℝ) ≤ (N ! : ℝ) := by
      exact_mod_cast Nat.factorial_le (le_trans a.2.le hM_le_N)
    calc ‖derivEvalCLM z₀ a.1 (localJet hb z₀ r)‖
        ≤ (a.1 ! : ℝ) * seminorm (1, 0) (localJet hb z₀ r) := hpow
      _ ≤ (N ! : ℝ) * (Ce1 * K_1) :=
          mul_le_mul hfac_le hjet_le (apply_nonneg _ _) (by positivity)
  have hL_strip_R : seminorm (R + 2 * N, m) L ≤ CeR * K_R * (1 + ‖z₀‖) ^ m := by
    have h1 : seminorm (R + 2 * N, m) L ≤
        CeR * seminorm (R + 2 * N, m) (shiftedGaussian z₀) := by
      rw [seminorm_le_iff]
      intro s hs
      rw [eulerProdCLM_apply, norm_mul]
      calc (1 + ‖s‖) ^ m * (‖eulerProd c b s‖ * ‖shiftedGaussian z₀ s‖)
          = ‖eulerProd c b s‖ * ((1 + ‖s‖) ^ m * ‖shiftedGaussian z₀ s‖) := by ring
        _ ≤ CeR * seminorm (R + 2 * N, m) (shiftedGaussian z₀) :=
            mul_le_mul (hbeR s hs) (mul_norm_le_seminorm (R + 2 * N) m (shiftedGaussian z₀) hs)
              (by positivity) hCeR
    have h2 := seminorm_shiftedGaussian_le hz₀_re (R + 2 * N) m
    calc seminorm (R + 2 * N, m) L
        ≤ CeR * seminorm (R + 2 * N, m) (shiftedGaussian z₀) := h1
      _ ≤ CeR * (K_R * (1 + ‖z₀‖) ^ m) := mul_le_mul_of_nonneg_left h2 hCeR
      _ = CeR * K_R * (1 + ‖z₀‖) ^ m := by ring
  have hqv : ∀ r : Fin M, seminorm (R, m) (localJet hb z₀ r) ≤ V₀ * (1 + ‖z₀‖) ^ m := by
    intro r
    unfold localJet
    have hle_sub : ((M - r.1 : ℕ) : ℕ∞) ≤ analyticOrderAt (L : ℂ → ℂ) z₀ := by
      rw [hordL]; exact_mod_cast Nat.sub_le M r.1
    have h1 := seminorm_divSubPow_le L z₀ (M - r.1) hle_sub R m
    have h3 : (3 ^ m : ℝ) ^ (M - r.1) ≤ (3 ^ m : ℝ) ^ N :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (le_trans (Nat.sub_le _ _) hM_le_N)
    have h2 : seminorm (R + 2 * (M - r.1), m) L ≤ seminorm (R + 2 * N, m) L :=
      seminorm_mono (by omega) le_rfl L
    calc seminorm (R, m) (divSubPow L z₀ (M - r.1) hle_sub)
        ≤ (3 ^ m : ℝ) ^ (M - r.1) * seminorm (R + 2 * (M - r.1), m) L := h1
      _ ≤ (3 ^ m : ℝ) ^ N * (CeR * K_R * (1 + ‖z₀‖) ^ m) :=
          mul_le_mul h3 (h2.trans hL_strip_R) (apply_nonneg _ _) (by positivity)
      _ = V₀ * (1 + ‖z₀‖) ^ m := by simp only [V₀]; ring
  have hmain := TriangularBiorth.seminorm_biorthVec_le
    (fun k : Fin M ↦ (derivEvalCLM z₀ k.1).toLinearMap) (localJet hb z₀)
    (seminorm (R, m)) hδ hB hdiag hoff hqv ⟨i.order, i.order_lt⟩
  have hratio : 1 + B / δ ≤ (1 + B / C₀) * (1 + ‖z₀‖) ^ d₀ := by
    have hbd : B / δ = (B / C₀) * (1 + ‖z₀‖) ^ d₀ := by
      simp only [δ]; field_simp [hC₀.ne']
    rw [hbd]
    have : 0 ≤ B / C₀ := div_nonneg hB hC₀.le
    nlinarith
  have hpowM : (1 + B / δ) ^ M ≤ (1 + B / C₀) ^ N * ((1 + ‖z₀‖) ^ d₀) ^ N := by
    have h1 : (1 + B / δ) ^ M ≤ ((1 + B / C₀) * (1 + ‖z₀‖) ^ d₀) ^ M :=
      pow_le_pow_left₀ (by positivity) hratio M
    have h2 : ((1 + B / C₀) * (1 + ‖z₀‖) ^ d₀) ^ M ≤
        ((1 + B / C₀) * (1 + ‖z₀‖) ^ d₀) ^ N :=
      pow_le_pow_right₀ (by nlinarith [div_nonneg hB hC₀.le]) hM_le_N
    exact (h1.trans h2).trans_eq (mul_pow _ _ N)
  have hinvδ : (1 + B / δ) ^ M / δ ≤
      ((1 + B / C₀) ^ N / C₀) * (1 + ‖z₀‖) ^ ((N + 1) * d₀) := by
    have hdiv : (1 + B / δ) ^ M / δ = (1 + B / δ) ^ M / C₀ * (1 + ‖z₀‖) ^ d₀ := by
      simp only [δ]; field_simp [hC₀.ne']
    rw [hdiv]
    calc (1 + B / δ) ^ M / C₀ * (1 + ‖z₀‖) ^ d₀
        ≤ ((1 + B / C₀) ^ N * ((1 + ‖z₀‖) ^ d₀) ^ N) / C₀ * (1 + ‖z₀‖) ^ d₀ := by
          gcongr
      _ = ((1 + B / C₀) ^ N / C₀) * (1 + ‖z₀‖) ^ ((N + 1) * d₀) := by
          rw [← pow_mul, mul_comm d₀ N]
          have hpow_add : (1 + ‖z₀‖) ^ (N * d₀) * (1 + ‖z₀‖) ^ d₀ =
              (1 + ‖z₀‖) ^ ((N + 1) * d₀) := by
            rw [← pow_add]; congr 1; ring
          calc ((1 + B / C₀) ^ N * (1 + ‖z₀‖) ^ (N * d₀)) / C₀ * (1 + ‖z₀‖) ^ d₀
              = ((1 + B / C₀) ^ N / C₀) *
                  ((1 + ‖z₀‖) ^ (N * d₀) * (1 + ‖z₀‖) ^ d₀) := by ring
            _ = ((1 + B / C₀) ^ N / C₀) * (1 + ‖z₀‖) ^ ((N + 1) * d₀) := by rw [hpow_add]
  have hM_real : (M : ℝ) ≤ (N : ℝ) + 1 := by
    have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM_le_N
    linarith
  have hV_le : V₀ ≤ V₀ + 1 := by linarith
  calc seminorm (R, m) (biorthLift hb i)
      ≤ (M : ℝ) * ((1 + B / δ) ^ M / δ) * (V₀ * (1 + ‖z₀‖) ^ m) := hmain
    _ ≤ ((N : ℝ) + 1) * (((1 + B / C₀) ^ N / C₀) * (1 + ‖z₀‖) ^ ((N + 1) * d₀)) *
          ((V₀ + 1) * (1 + ‖z₀‖) ^ m) := by
        gcongr
    _ = C_final * (1 + ‖z₀‖) ^ ((N + 1) * d₀ + m) := by
        simp only [C_final, pow_add]; ring

/-- **Uniform polynomial seminorm growth on the quotient**: for every continuous seminorm `q` on
`Q = PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`, there exist `C > 0` and `d : ℕ` such that
`q (biorthQuot hb i) ≤ C * (1 + ‖i.point‖) ^ d` for all `i : SpectralIndex c b`. -/
theorem exists_poly_seminorm_biorthQuot_le {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b)
    (q : Seminorm ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)) (hq : Continuous q) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ i : SpectralIndex c b,
        q (biorthQuot hb i) ≤ C * (1 + ‖i.point‖) ^ d := by
  have hq_comp : Continuous (q.comp (eulerProdRange c b).mkQ) :=
    hq.comp (eulerProdRange c b).continuous_mkQ
  obtain ⟨s, C₁, _, hC₁⟩ :=
    Seminorm.bound_of_continuous withSeminorms (q.comp (eulerProdRange c b).mkQ) hq_comp
  obtain ⟨⟨R, m⟩, hRm⟩ := directed_seminorm.finset_le s
  obtain ⟨C₂, d, hC₂, hb_lift⟩ := exists_poly_seminorm_biorthLift_le hc hb hsep R m
  refine ⟨((C₁ : ℝ) + 1) * C₂, d, by positivity, fun i ↦ ?_⟩
  have h1 : q (biorthQuot hb i) ≤ (C₁ : ℝ) * (s.sup seminorm) (biorthLift hb i) := by
    have hle := hC₁ (biorthLift hb i)
    simpa only [Seminorm.comp_apply, FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def,
      smul_eq_mul, biorthQuot] using hle
  have h2 : (s.sup seminorm) (biorthLift hb i) ≤ seminorm (R, m) (biorthLift hb i) :=
    Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦ hRm p hp (biorthLift hb i)
  have hC1_le : (C₁ : ℝ) ≤ (C₁ : ℝ) + 1 := by linarith
  calc q (biorthQuot hb i)
      ≤ (C₁ : ℝ) * (s.sup seminorm) (biorthLift hb i) := h1
    _ ≤ ((C₁ : ℝ) + 1) * (C₂ * (1 + ‖i.point‖) ^ d) :=
        mul_le_mul hC1_le (h2.trans (hb_lift i)) (apply_nonneg _ _) (by positivity)
    _ = ((C₁ : ℝ) + 1) * C₂ * (1 + ‖i.point‖) ^ d := by ring

/-- **Polynomial form of uniform seminorm growth**: for every continuous seminorm `q` on
`Q = PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`, there exists `d : ℕ` such that for each
lattice `k : Fin N`, a real polynomial `C_k * (1 + X)^d` bounds
`q (biorthQuot hb ⟨z_{k, n}, m, hm⟩)` uniformly in `0 ≤ m < eulerMultiplicity c b z_{k, n}` by
its value at `|(n : ℝ)|`. -/
theorem exists_polynomial_seminorm_biorthQuot_le {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b)
    (q : Seminorm ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)) (hq : Continuous q) :
    ∃ (d : ℕ), ∀ k : Fin N, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ (n : ℤ) (m : ℕ) (hm : m < eulerMultiplicity c b (eulerZero (c k) (b k) n)),
        q (biorthQuot hb ⟨eulerZero (c k) (b k) n, m, hm⟩) ≤
          (Polynomial.C C_k * (1 + Polynomial.X) ^ d).eval |(n : ℝ)| := by
  obtain ⟨C, d, hC, hbound⟩ := exists_poly_seminorm_biorthQuot_le hc hb hsep q hq
  refine ⟨d, fun k ↦ ?_⟩
  set A_k : ℝ := 1 + 2 * Real.pi / |Real.log (b k)| + |phaseShift (c k) (b k)|
  refine ⟨C * A_k ^ d, by positivity, fun n m hm ↦ ?_⟩
  have h1 := hbound ⟨eulerZero (c k) (b k) n, m, hm⟩
  have h2 := norm_eulerZero_le (c k) (hb k) n
  have hpow : (1 + ‖eulerZero (c k) (b k) n‖) ^ d ≤ A_k ^ d * (1 + |(n : ℝ)|) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 d
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  calc q (biorthQuot hb ⟨eulerZero (c k) (b k) n, m, hm⟩)
      ≤ C * (1 + ‖eulerZero (c k) (b k) n‖) ^ d := h1
    _ ≤ C * (A_k ^ d * (1 + |(n : ℝ)|) ^ d) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C * A_k ^ d * (1 + |(n : ℝ)|) ^ d := by ring

/-! ### Rapid decay of coordinate slices in `s(ℤ)` -/

/-- Auxiliary summability of `n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹`. -/
theorem summable_inv_one_add_abs_int_sq :
    Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simp [Real.summable_nat_pow_inv]
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr h2
    exact hshift.congr fun n ↦ by push_cast; ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- **Rapid decay of coordinate slices**: for any `f : PaperLib.AnalyticSchwartz`, fixed
`k : Fin N`, and fixed `m : ℕ`, the coordinate slice
`n : ℤ ↦ derivEvalCLM (eulerZero (c k) (b k) n) m f` (restricted to
`m < eulerMultiplicity c b (eulerZero (c k) (b k) n)`) belongs to the rapidly decreasing sequence
space `s(ℤ) = KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1`. -/
theorem isKotheSeq_derivEval_slice {N : ℕ} (c : Fin N → ℂ) {b : Fin N → ℝ}
    (hb : ∀ j, Real.log (b j) ≠ 0) (f : PaperLib.AnalyticSchwartz) (k : Fin N) (m : ℕ) :
    KotheSeqSpace.IsKotheSeq ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1
      (fun n : ℤ ↦
        if m < eulerMultiplicity c b (eulerZero (c k) (b k) n)
        then derivEvalCLM (eulerZero (c k) (b k) n) m f
        else 0) := by
  rw [KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl]
  intro j
  set A_k : ℝ := 1 + |Real.log (b k)| / (2 * Real.pi) * (1 + |phaseShift (c k) (b k)|)
  set C_f : ℝ := A_k ^ (j + 3) * ((m ! : ℝ) * 2 ^ (j + 3) * seminorm (1, j + 3) f)
  have hdom : Summable (fun n : ℤ ↦ C_f * ((1 + |(n : ℝ)|) ^ 2)⁻¹) :=
    summable_inv_one_add_abs_int_sq.mul_left C_f
  refine hdom.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg
    (mul_nonneg (norm_nonneg _) (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg n j)) _)
    fun n ↦ ?_
  simp only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
  split_ifs with hm
  · have h1 :=
      pow_mul_norm_derivEvalCLM_le f (eulerZero_mem_closedStrip (c k) (b k) n 0) m (j + 3)
    simp only [zero_add] at h1
    have h2 := one_add_abs_int_le_norm_eulerZero (c k) (hb k) n
    have hpow : (1 + |(n : ℝ)|) ^ (j + 3) ≤
        A_k ^ (j + 3) * (1 + ‖eulerZero (c k) (b k) n‖) ^ (j + 3) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 (j + 3)
    have h3 : (1 + |(n : ℝ)|) ^ (j + 3) *
        ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖ ≤ C_f := by
      calc (1 + |(n : ℝ)|) ^ (j + 3) * ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖
          ≤ (A_k ^ (j + 3) * (1 + ‖eulerZero (c k) (b k) n‖) ^ (j + 3)) *
              ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = A_k ^ (j + 3) * ((1 + ‖eulerZero (c k) (b k) n‖) ^ (j + 3) *
              ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖) := by ring
        _ ≤ A_k ^ (j + 3) * ((m ! : ℝ) * 2 ^ (j + 3) * seminorm (1, j + 3) f) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpos2 : 0 < (1 + |(n : ℝ)|) ^ 2 := by positivity
    have hsplit : (1 + |(n : ℝ)|) ^ (j + 3) =
        (|(n : ℝ)| + 1) ^ (j + 1) * (1 + |(n : ℝ)|) ^ 2 := by
      have : (|(n : ℝ)| + 1) = (1 + |(n : ℝ)|) := add_comm _ _
      rw [this, ← pow_add]
    have hmul : ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖ * ((|(n : ℝ)| + 1) ^ (j + 1)) *
        (1 + |(n : ℝ)|) ^ 2 ≤ C_f := by
      have heq : ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖ * ((|(n : ℝ)| + 1) ^ (j + 1)) *
          (1 + |(n : ℝ)|) ^ 2 =
          (1 + |(n : ℝ)|) ^ (j + 3) * ‖derivEvalCLM (eulerZero (c k) (b k) n) m f‖ := by
        rw [hsplit]; ring
      linarith
    have hdiv := (le_div_iff₀ hpos2).mpr hmul
    simpa [div_eq_mul_inv] using hdiv
  · simp only [norm_zero, zero_mul]
    positivity

/-- The coordinate slice of `f : PaperLib.AnalyticSchwartz` along lattice `k : Fin N` at derivative
order `m : ℕ` as an element of `s(ℤ) = KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1`. -/
@[expose]
def derivEvalSliceKothe {N : ℕ} (c : Fin N → ℂ) {b : Fin N → ℝ}
    (hb : ∀ j, Real.log (b j) ≠ 0) (f : PaperLib.AnalyticSchwartz) (k : Fin N) (m : ℕ) :
    KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
  ⟨fun n : ℤ ↦
    if m < eulerMultiplicity c b (eulerZero (c k) (b k) n)
    then derivEvalCLM (eulerZero (c k) (b k) n) m f
    else 0,
   isKotheSeq_derivEval_slice c hb f k m⟩

@[simp, grind =]
theorem derivEvalSliceKothe_apply {N : ℕ} (c : Fin N → ℂ) {b : Fin N → ℝ}
    (hb : ∀ j, Real.log (b j) ≠ 0) (f : PaperLib.AnalyticSchwartz) (k : Fin N) (m : ℕ) (n : ℤ) :
    derivEvalSliceKothe c hb f k m n =
      if m < eulerMultiplicity c b (eulerZero (c k) (b k) n)
      then derivEvalCLM (eulerZero (c k) (b k) n) m f
      else 0 := rfl

/-! ### Absolute Schauder basis of `Q` and unconditional Schauder basis of `StrongDual ℂ Q` -/

/-- Helper: given any `g : SpectralIndex c b → Fin N × ℤ` witnessing `i.point = eulerZero ...`
and any bound `M ≥ 0` with `∀ i, ((1 + ‖i.point‖)^2)⁻¹ ≤ M * ((1 + |(g i).2|)^2)⁻¹`, the
inverse-square series over `SpectralIndex c b` is summable. -/
private lemma summable_inv_sq_of_witness {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (g : SpectralIndex c b → Fin N × ℤ)
    (hg : ∀ i : SpectralIndex c b, i.point = eulerZero (c (g i).1) (b (g i).1) (g i).2)
    (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i : SpectralIndex c b,
      ((1 + ‖i.point‖) ^ 2)⁻¹ ≤ M * ((1 + |((g i).2 : ℝ)|) ^ 2)⁻¹) :
    Summable (fun i : SpectralIndex c b ↦ ((1 + ‖i.point‖) ^ 2)⁻¹) := by
  classical
  let embed : SpectralIndex c b → (Fin N × Fin N) × ℤ :=
    fun i ↦ (((g i).1, ⟨i.order, spectralIndex_order_lt i⟩), (g i).2)
  have hembed_inj : Function.Injective embed := by
    intro i₁ i₂ h
    have hpair := Prod.ext_iff.mp h
    have h1 := Prod.ext_iff.mp hpair.1
    have hn : (g i₁).2 = (g i₂).2 := hpair.2
    have hk : (g i₁).1 = (g i₂).1 := h1.1
    have hm : i₁.order = i₂.order := congrArg Fin.val h1.2
    exact SpectralIndex.ext (by rw [hg i₁, hg i₂, hk, hn]) hm
  have hZ : Summable (fun n : ℤ ↦ M * ((1 + |(n : ℝ)|) ^ 2)⁻¹) :=
    summable_inv_one_add_abs_int_sq.mul_left M
  have hZ_nonneg : ∀ n : ℤ, 0 ≤ M * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := fun _ ↦ by positivity
  refine summable_of_sum_le (c := ((N * N : ℕ) : ℝ) * ∑' n : ℤ, M * ((1 + |(n : ℝ)|) ^ 2)⁻¹)
    (fun _ ↦ by positivity) fun s ↦ ?_
  let t : Finset ((Fin N × Fin N) × ℤ) := s.image embed
  let sZ : Finset ℤ := t.image Prod.snd
  have hsub : t ⊆ (Finset.univ : Finset (Fin N × Fin N)) ×ˢ sZ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  have hcard : (Finset.univ : Finset (Fin N × Fin N)).card = N * N := by
    simp [Finset.card_univ]
  calc ∑ i ∈ s, ((1 + ‖i.point‖) ^ 2)⁻¹
      ≤ ∑ i ∈ s, M * ((1 + |((g i).2 : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ p ∈ t, M * ((1 + |(p.2 : ℝ)|) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hembed_inj hxy)]
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)) ×ˢ sZ, M * ((1 + |(p.2 : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hZ_nonneg p.2
    _ = ∑ _ab : Fin N × Fin N, ∑ n ∈ sZ, M * ((1 + |(n : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_product _ _ _
    _ = ((N * N : ℕ) : ℝ) * ∑ n ∈ sZ, M * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ((N * N : ℕ) : ℝ) * ∑' n : ℤ, M * ((1 + |(n : ℝ)|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (hZ.sum_le_tsum sZ fun n _ ↦ hZ_nonneg n) (Nat.cast_nonneg _)

/-- Summability of `i ↦ ((1 + ‖i.point‖) ^ 2)⁻¹` over `SpectralIndex c b`. -/
theorem summable_inv_one_add_norm_sq_spectralIndex {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) :
    Summable (fun i : SpectralIndex c b ↦ ((1 + ‖i.point‖) ^ 2)⁻¹) := by
  have hch : ∀ i : SpectralIndex c b,
      ∃ kn : Fin N × ℤ, i.point = eulerZero (c kn.1) (b kn.1) kn.2 :=
    fun i ↦ by
      obtain ⟨k, n, hkn⟩ :=
        exists_eulerZero_of_pos_multiplicity hc hb (lt_of_le_of_lt (Nat.zero_le _) i.order_lt)
      exact ⟨(k, n), hkn⟩
  choose g hg using hch
  let F : Fin N → ℝ := fun k ↦
    (1 + |Real.log (b k)| / (2 * Real.pi) * (1 + |phaseShift (c k) (b k)|)) ^ 2
  obtain ⟨M, hM0, hM_ge⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Fin N, F k ≤ M :=
    ⟨∑ k : Fin N, F k, Finset.sum_nonneg fun k _ ↦ sq_nonneg _,
      fun k ↦ Finset.single_le_sum (f := F) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)⟩
  refine summable_inv_sq_of_witness g hg M hM0 fun i ↦ ?_
  have hcomp := one_add_abs_int_le_norm_eulerZero (c (g i).1) (hb (g i).1) (g i).2
  rw [← hg i] at hcomp
  have hsq : (1 + |((g i).2 : ℝ)|) ^ 2 ≤ F (g i).1 * (1 + ‖i.point‖) ^ 2 := by
    change (1 + |((g i).2 : ℝ)|) ^ 2 ≤ _ ^ 2 * (1 + ‖i.point‖) ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcomp 2
  have h1 : (1 + |((g i).2 : ℝ)|) ^ 2 ≤ M * (1 + ‖i.point‖) ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_right (hM_ge (g i).1) (by positivity))
  have hpos1 : 0 < (1 + ‖i.point‖) ^ 2 := by positivity
  have hpos2 : 0 < (1 + |((g i).2 : ℝ)|) ^ 2 := by positivity
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2, one_mul]
  exact h1

/-- Pointwise weighted tail bound: for any `f : PaperLib.AnalyticSchwartz` and any
`i : SpectralIndex c b`, `(1 + ‖i.point‖) ^ d * ‖derivEvalCLM i.point i.order f‖ ≤
(N! * 2^(d + 2) * seminorm (1, d + 2) f) * ((1 + ‖i.point‖)^2)⁻¹`. -/
theorem pow_mul_norm_derivEvalCLM_le_inv_sq {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (f : PaperLib.AnalyticSchwartz)
    (d : ℕ) (i : SpectralIndex c b) :
    (1 + ‖i.point‖) ^ d * ‖derivEvalCLM i.point i.order f‖ ≤
      ((N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) f) * ((1 + ‖i.point‖) ^ 2)⁻¹ := by
  have hz_strip : i.point ∈ closedStrip ((0 : ℕ) : ℝ) := by
    simp [mem_closedStrip_iff, spectralIndex_re_eq_zero hc hb i]
  have hpow := pow_mul_norm_derivEvalCLM_le f hz_strip i.order (d + 2)
  simp only [zero_add] at hpow
  have hfac : (i.order ! : ℝ) ≤ (N ! : ℝ) := by
    exact_mod_cast Nat.factorial_le (spectralIndex_order_lt i).le
  have hle : (1 + ‖i.point‖) ^ (d + 2) * ‖derivEvalCLM i.point i.order f‖ ≤
      (N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) f := by
    calc (1 + ‖i.point‖) ^ (d + 2) * ‖derivEvalCLM i.point i.order f‖
        ≤ (i.order ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) f := hpow
      _ ≤ (N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) f := by
          have h2pos : 0 ≤ (2 : ℝ) ^ (d + 2) := by positivity
          have hs0 : 0 ≤ seminorm (1, d + 2) f := apply_nonneg _ _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac h2pos) hs0
  have hpos2 : 0 < (1 + ‖i.point‖) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos2]
  have hsplit : (1 + ‖i.point‖) ^ d * ‖derivEvalCLM i.point i.order f‖ * (1 + ‖i.point‖) ^ 2 =
      (1 + ‖i.point‖) ^ (d + 2) * ‖derivEvalCLM i.point i.order f‖ := by
    rw [pow_add]; ring
  linarith

/-- Master weighted summability over `SpectralIndex c b`: for any exponent `d : ℕ`,
`∑' i : SpectralIndex c b, (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖` is finite and
bounded by a continuous quotient seminorm of `x`. -/
theorem summable_pow_mul_norm_quotDerivEvalCLM {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b,
        Summable (fun i : SpectralIndex c b ↦
          (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖) ∧
        ∑' i : SpectralIndex c b, (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖ ≤
          C * ((seminorm (1, d + 2)).quotient (eulerProdRange c b) x) := by
  set S₀ : ℝ := ∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹
  have hsum₀ : Summable (fun i : SpectralIndex c b ↦ ((1 + ‖i.point‖) ^ 2)⁻¹) :=
    summable_inv_one_add_norm_sq_spectralIndex hc hb
  set C : ℝ := S₀ * ((N ! : ℝ) * 2 ^ (d + 2))
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  obtain ⟨f₀, rfl⟩ := (eulerProdRange c b).mkQ_surjective x
  have hsum : Summable (fun i : SpectralIndex c b ↦
      (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i ((eulerProdRange c b).mkQ f₀)‖) := by
    refine (hsum₀.mul_left ((N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) f₀)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun i ↦ ?_
    rw [quotDerivEvalCLM_mkQ]
    exact pow_mul_norm_derivEvalCLM_le_inv_sq hc hb f₀ d i
  refine ⟨hsum, ?_⟩
  have hfor_all_lifts : ∀ y ∈ eulerProdRange c b,
      ∑' i : SpectralIndex c b,
        (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i ((eulerProdRange c b).mkQ f₀)‖ ≤
        C * seminorm (1, d + 2) (f₀ + y) := by
    intro y hy
    have hmk : (eulerProdRange c b).mkQ (f₀ + y) = (eulerProdRange c b).mkQ f₀ := by
      have hy0 : (eulerProdRange c b).mkQ y = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hy
      rw [map_add, hy0, add_zero]
    have hle_i : ∀ i : SpectralIndex c b,
        (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i ((eulerProdRange c b).mkQ f₀)‖ ≤
          ((N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) (f₀ + y)) * ((1 + ‖i.point‖) ^ 2)⁻¹ := by
      intro i
      rw [← hmk, quotDerivEvalCLM_mkQ]
      exact pow_mul_norm_derivEvalCLM_le_inv_sq hc hb (f₀ + y) d i
    calc ∑' i : SpectralIndex c b,
          (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i ((eulerProdRange c b).mkQ f₀)‖
        ≤ ∑' i : SpectralIndex c b,
            ((N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) (f₀ + y)) * ((1 + ‖i.point‖) ^ 2)⁻¹ :=
          hsum.tsum_le_tsum hle_i (hsum₀.mul_left _)
      _ = ((N ! : ℝ) * 2 ^ (d + 2) * seminorm (1, d + 2) (f₀ + y)) * S₀ := tsum_mul_left
      _ = C * seminorm (1, d + 2) (f₀ + y) := by simp only [C]; ring
  by_cases hC0 : C = 0
  · rw [hC0, zero_mul]
    have h := hfor_all_lifts 0 (eulerProdRange c b).zero_mem
    rwa [hC0, zero_mul] at h
  · have hCpos : 0 < C := lt_of_le_of_ne (by positivity) (Ne.symm hC0)
    rw [← div_le_iff₀' hCpos, Seminorm.quotient_mkQ_eq_sInf]
    refine le_csInf ⟨seminorm (1, d + 2) (f₀ + 0), 0, (eulerProdRange c b).zero_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (div_le_iff₀' hCpos).mpr (hfor_all_lifts y hy)

/-- **Absolute summability of the Schauder expansion** on
`Q = PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`: for every continuous seminorm `q` on `Q`,
there exist `C ≥ 0` and `d : ℕ` such that for every `x : Q`, the series
`∑' i, q (quotDerivEvalCLM hc hb i x • biorthQuot hb i)` converges and is bounded by
`C * (seminorm (1, d + 2)).quotient (eulerProdRange c b) x`. -/
theorem summable_seminorm_quotDerivEval_smul_biorthQuot {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b)
    (q : Seminorm ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)) (hq : Continuous q) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b,
        Summable (fun i : SpectralIndex c b ↦
          q (quotDerivEvalCLM hc hb i x • biorthQuot hb i)) ∧
        ∑' i : SpectralIndex c b, q (quotDerivEvalCLM hc hb i x • biorthQuot hb i) ≤
          C * ((seminorm (1, d + 2)).quotient (eulerProdRange c b) x) := by
  obtain ⟨C₁, d, hC₁, hq_poly⟩ := exists_poly_seminorm_biorthQuot_le hc hb hsep q hq
  obtain ⟨C₂, hC₂, hsum_d⟩ := summable_pow_mul_norm_quotDerivEvalCLM hc hb d
  refine ⟨C₁ * C₂, d, mul_nonneg hC₁.le hC₂, fun x ↦ ?_⟩
  obtain ⟨hsum_x, htsum_x⟩ := hsum_d x
  have hle_i : ∀ i : SpectralIndex c b,
      q (quotDerivEvalCLM hc hb i x • biorthQuot hb i) ≤
        C₁ * ((1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖) := by
    intro i
    rw [map_smul_eq_mul]
    calc ‖quotDerivEvalCLM hc hb i x‖ * q (biorthQuot hb i)
        ≤ ‖quotDerivEvalCLM hc hb i x‖ * (C₁ * (1 + ‖i.point‖) ^ d) :=
          mul_le_mul_of_nonneg_left (hq_poly i) (norm_nonneg _)
      _ = C₁ * ((1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖) := by ring
  have hsum_q : Summable (fun i : SpectralIndex c b ↦
      q (quotDerivEvalCLM hc hb i x • biorthQuot hb i)) :=
    (hsum_x.mul_left C₁).of_nonneg_of_le (fun _ ↦ apply_nonneg q _) hle_i
  refine ⟨hsum_q, ?_⟩
  calc ∑' i : SpectralIndex c b, q (quotDerivEvalCLM hc hb i x • biorthQuot hb i)
      ≤ ∑' i : SpectralIndex c b, C₁ * ((1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖) :=
        hsum_q.tsum_le_tsum hle_i (hsum_x.mul_left C₁)
    _ = C₁ * ∑' i : SpectralIndex c b, (1 + ‖i.point‖) ^ d * ‖quotDerivEvalCLM hc hb i x‖ :=
        tsum_mul_left
    _ ≤ C₁ * (C₂ * (seminorm (1, d + 2)).quotient (eulerProdRange c b) x) :=
        mul_le_mul_of_nonneg_left htsum_x hC₁.le
    _ = C₁ * C₂ * (seminorm (1, d + 2)).quotient (eulerProdRange c b) x := by ring

/-- In a complete locally convex space whose topology is generated by a family of seminorms,
absolute summability in every generating seminorm implies summability. -/
private lemma summable_of_summable_seminorm {E ι α : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    {q : SeminormFamily ℂ E ι} (hq : WithSeminorms q)
    {u : α → E} (hu : ∀ p : ι, Summable (fun i ↦ q p (u i))) :
    Summable u := by
  classical
  have hcauchy : Cauchy (Filter.map (fun F : Finset α ↦ ∑ i ∈ F, u i) atTop) := by
    rw [cauchy_map_iff]
    refine ⟨inferInstance, ?_⟩
    rw [uniformity_eq_comap_nhds_zero E, Filter.tendsto_comap_iff]
    intro V hV
    rw [hq.hasBasis.mem_iff] at hV
    rcases hV with ⟨U, hU, hsub⟩
    rw [SeminormFamily.basisSets_iff] at hU
    rcases hU with ⟨s, r, hr, rfl⟩
    have htail : ∀ p : ι, ∃ Fp : Finset α,
        (∑' i, q p (u i)) - ∑ i ∈ Fp, q p (u i) < r / 2 := fun p ↦ by
      have hconv := Metric.tendsto_atTop.mp (hu p).hasSum (r / 2) (by positivity)
      obtain ⟨Fp, hFp⟩ := hconv
      refine ⟨Fp, ?_⟩
      have hdist := hFp Fp le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hdist
      have hnn : 0 ≤ (∑' i, q p (u i)) - ∑ i ∈ Fp, q p (u i) :=
        sub_nonneg.mpr ((hu p).sum_le_tsum Fp fun _ _ ↦ apply_nonneg _ _)
      rwa [abs_of_nonneg hnn] at hdist
    choose Fp hFp using htail
    let F₀ : Finset α := s.biUnion Fp
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.mem_atTop F₀) (Filter.mem_atTop F₀)) ?_
    rintro ⟨F₁, F₂⟩ ⟨hF₁, hF₂⟩
    apply hsub
    dsimp only [Function.comp_apply, id_eq]
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun p hp ↦ ?_
    have hF₀p : Fp p ⊆ F₀ := Finset.subset_biUnion_of_mem Fp hp
    have hsplit : (∑ i ∈ F₂, u i) - (∑ i ∈ F₁, u i) =
        (∑ i ∈ F₂ \ F₀, u i) - (∑ i ∈ F₁ \ F₀, u i) := by
      have h1 : ∑ i ∈ F₁ \ F₀, u i + ∑ i ∈ F₀, u i = ∑ i ∈ F₁, u i := Finset.sum_sdiff hF₁
      have h2 : ∑ i ∈ F₂ \ F₀, u i + ∑ i ∈ F₀, u i = ∑ i ∈ F₂, u i := Finset.sum_sdiff hF₂
      rw [← h1, ← h2, add_sub_add_right_eq_sub]
    rw [hsplit]
    have hbound : ∀ F : Finset α, F₀ ⊆ F → q p (∑ i ∈ F \ F₀, u i) < r / 2 := fun F hF ↦ by
      have hsub1 : F \ F₀ ⊆ F \ Fp p := Finset.sdiff_subset_sdiff Subset.rfl hF₀p
      have hsum_le : ∑ i ∈ F \ Fp p, q p (u i) ≤ (∑' i, q p (u i)) - ∑ i ∈ Fp p, q p (u i) := by
        have hsd := Finset.sum_sdiff (f := fun i ↦ q p (u i)) (hF₀p.trans hF)
        have hle := (hu p).sum_le_tsum F fun _ _ ↦ apply_nonneg _ _
        linarith
      have htri : ∀ T : Finset α, q p (∑ i ∈ T, u i) ≤ ∑ i ∈ T, q p (u i) := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add (q p) _ _).trans (add_le_add le_rfl ih)
      calc q p (∑ i ∈ F \ F₀, u i)
          ≤ ∑ i ∈ F \ F₀, q p (u i) := htri (F \ F₀)
        _ ≤ ∑ i ∈ F \ Fp p, q p (u i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ apply_nonneg _ _
        _ ≤ (∑' i, q p (u i)) - ∑ i ∈ Fp p, q p (u i) := hsum_le
        _ < r / 2 := hFp p
    calc q p ((∑ i ∈ F₂ \ F₀, u i) - (∑ i ∈ F₁ \ F₀, u i))
        ≤ q p (∑ i ∈ F₂ \ F₀, u i) + q p (∑ i ∈ F₁ \ F₀, u i) := map_sub_le_add (q p) _ _
      _ < r / 2 + r / 2 := add_lt_add (hbound F₂ hF₂) (hbound F₁ hF₁)
      _ = r := add_halves r
  exact CompleteSpace.complete hcauchy

/-- **Absolute Schauder basis expansion on `Q = PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b`**:
for every `x : Q`, the series
`∑' i : SpectralIndex c b, quotDerivEvalCLM hc hb i x • biorthQuot hb i` converges unconditionally
to `x` (and absolutely in every continuous seminorm on `Q`). -/
theorem hasSum_quotDerivEval_smul_biorthQuot {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b)
    (x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :
    HasSum (fun i : SpectralIndex c b ↦ quotDerivEvalCLM hc hb i x • biorthQuot hb i) x := by
  let _ : IsClosed (eulerProdRange c b : Set PaperLib.AnalyticSchwartz) :=
    isClosed_eulerProdRange hc hb
  let _ : UniformSpace (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :=
    IsTopologicalAddGroup.rightUniformSpace (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)
  have _ : IsUniformAddGroup (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :=
    isUniformAddGroup_of_addCommGroup
  have _ : T3Space (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :=
    Submodule.t3_quotient_of_isClosed (eulerProdRange c b)
  have _ : CompleteSpace (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :=
    QuotientAddGroup.completeSpace_right PaperLib.AnalyticSchwartz
      (eulerProdRange c b).toAddSubgroup
  have hQ_sem : WithSeminorms (fun p : ℕ × ℕ ↦ (seminorm p).quotient (eulerProdRange c b)) :=
    withSeminorms.quotient directed_seminorm (eulerProdRange c b)
  have hsummable : Summable (fun i : SpectralIndex c b ↦
      quotDerivEvalCLM hc hb i x • biorthQuot hb i) := by
    refine summable_of_summable_seminorm hQ_sem fun p ↦ ?_
    obtain ⟨_, _, _, h⟩ := summable_seminorm_quotDerivEval_smul_biorthQuot hc hb hsep
      ((seminorm p).quotient (eulerProdRange c b)) (hQ_sem.continuous_seminorm p)
    exact (h x).1
  obtain ⟨y, hy⟩ := hsummable
  suffices hyx : y = x from hyx ▸ hy
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_quotDerivEvalCLM_eq_zero hc hb
  intro j
  rw [map_sub]
  have hmap : HasSum (fun i : SpectralIndex c b ↦
      quotDerivEvalCLM hc hb j (quotDerivEvalCLM hc hb i x • biorthQuot hb i))
      (quotDerivEvalCLM hc hb j y) :=
    hy.map (quotDerivEvalCLM hc hb j).toLinearMap.toAddMonoidHom
      (quotDerivEvalCLM hc hb j).continuous
  have hval : HasSum (fun i : SpectralIndex c b ↦
      quotDerivEvalCLM hc hb j (quotDerivEvalCLM hc hb i x • biorthQuot hb i))
      (quotDerivEvalCLM hc hb j x) := by
    have hsingle : (fun i : SpectralIndex c b ↦
        quotDerivEvalCLM hc hb j (quotDerivEvalCLM hc hb i x • biorthQuot hb i)) =
        fun i ↦ if i = j then quotDerivEvalCLM hc hb j x else 0 := by
      ext i
      rw [map_smul, smul_eq_mul, quotDerivEvalCLM_biorthQuot hc hb j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hsingle]
    exact hasSum_ite_eq j (quotDerivEvalCLM hc hb j x)
  rw [hmap.unique hval, sub_self]

/-- **Uniqueness of coordinates** for the Schauder basis `{biorthQuot hb i}` on `Q`. -/
theorem coeff_eq_quotDerivEval_of_hasSum {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    {a : SpectralIndex c b → ℂ} {x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b}
    (ha : HasSum (fun i : SpectralIndex c b ↦ a i • biorthQuot hb i) x) (j : SpectralIndex c b) :
    a j = quotDerivEvalCLM hc hb j x := by
  have hmap : HasSum (fun i : SpectralIndex c b ↦
      quotDerivEvalCLM hc hb j (a i • biorthQuot hb i)) (quotDerivEvalCLM hc hb j x) :=
    ha.map (quotDerivEvalCLM hc hb j).toLinearMap.toAddMonoidHom
      (quotDerivEvalCLM hc hb j).continuous
  have hval : HasSum (fun i : SpectralIndex c b ↦
      quotDerivEvalCLM hc hb j (a i • biorthQuot hb i)) (a j) := by
    have hsingle : (fun i : SpectralIndex c b ↦
        quotDerivEvalCLM hc hb j (a i • biorthQuot hb i)) =
        fun i ↦ if i = j then a j else 0 := by
      ext i
      rw [map_smul, smul_eq_mul, quotDerivEvalCLM_biorthQuot hc hb j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hsingle]
    exact hasSum_ite_eq j (a j)
  exact hval.unique hmap

/-- **Enumerated absolute Schauder basis** of `Q`: for any enumeration `e : ℕ ≃ SpectralIndex c b`,
the series `∑' n, quotDerivEvalCLM hc hb (e n) x • biorthQuot hb (e n)` converges unconditionally
to `x` in `Q`. -/
theorem hasSum_equiv_quotDerivEval_smul_biorthQuot {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b) (e : ℕ ≃ SpectralIndex c b)
    (x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) :
    HasSum (fun n : ℕ ↦ quotDerivEvalCLM hc hb (e n) x • biorthQuot hb (e n)) x :=
  (e.hasSum_iff).mpr (hasSum_quotDerivEval_smul_biorthQuot hc hb hsep x)

/-- Every continuous seminorm on a topological vector space is bounded on every von Neumann
bounded subset. -/
private lemma exists_bound_seminorm_of_isVonNBounded {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {q : Seminorm ℂ E} (hq : Continuous q) {S : Set E}
    (hS : IsVonNBounded ℂ S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, q x ≤ K := by
  have hball_eq : q.ball 0 1 = q ⁻¹' Set.Iio 1 := by
    ext x; simp
  have hV : q.ball 0 1 ∈ 𝓝 (0 : E) := by
    rw [hball_eq]
    exact (hq.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  obtain ⟨r, hr, hrS⟩ := (hS hV).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ r
  have hc_pos : 0 < ‖c‖ := hr.trans hc
  refine ⟨‖c‖, hc_pos.le, fun x hx ↦ ?_⟩
  have hmem : x ∈ c • q.ball 0 1 := hrS c hc.le hx
  rcases Set.mem_smul_set.mp hmem with ⟨y, hy, rfl⟩
  rw [Seminorm.mem_ball_zero] at hy
  rw [map_smul_eq_mul]
  calc ‖c‖ * q y ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hy.le hc_pos.le
    _ = ‖c‖ := mul_one _

/-- **Unconditional Schauder basis of the strong dual `StrongDual ℂ Q`**:
for every continuous linear functional
`ℓ : StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)`, the series
`∑' i : SpectralIndex c b, ℓ (biorthQuot hb i) • quotDerivEvalCLM hc hb i` converges
unconditionally to `ℓ` in the strong dual topology `β(Q', Q)`. -/
theorem hasSum_strongDual_biorthQuot_smul_quotDerivEval {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b)
    (ℓ : StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)) :
    HasSum (fun i : SpectralIndex c b ↦ ℓ (biorthQuot hb i) • quotDerivEvalCLM hc hb i) ℓ := by
  classical
  set Q := PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b
  let q_ℓ : Seminorm ℂ Q := (normSeminorm ℂ ℂ).comp ℓ.toLinearMap
  have hq_ℓ : Continuous q_ℓ := continuous_norm.comp ℓ.continuous
  obtain ⟨C_ℓ, d_ℓ, hC_ℓ, hℓ_poly⟩ := exists_poly_seminorm_biorthQuot_le hc hb hsep q_ℓ hq_ℓ
  rw [HasSum]
  change Tendsto (fun F : Finset (SpectralIndex c b) ↦
      ∑ i ∈ F, ℓ (biorthQuot hb i) • quotDerivEvalCLM hc hb i) atTop (𝓝 ℓ)
  suffices hsub : Tendsto (fun F : Finset (SpectralIndex c b) ↦
      (∑ i ∈ F, ℓ (biorthQuot hb i) • quotDerivEvalCLM hc hb i) - ℓ) atTop
      (𝓝 (0 : StrongDual ℂ Q)) by
    have hadd := hsub.add (tendsto_const_nhds (x := ℓ))
    simpa only [sub_add_cancel, zero_add] using hadd
  rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).tendsto_right_iff]
  rintro ⟨S, ε⟩ ⟨hS, hε⟩
  let q_M : Seminorm ℂ Q := (seminorm (1, d_ℓ + 2)).quotient (eulerProdRange c b)
  have hq_M : Continuous q_M :=
    Seminorm.continuous_quotient (withSeminorms.continuous_seminorm (1, d_ℓ + 2)) _
  obtain ⟨K, hK, hSK⟩ := exists_bound_seminorm_of_isVonNBounded hq_M hS
  set M_const : ℝ := C_ℓ * ((N ! : ℝ) * 2 ^ (d_ℓ + 2) * (K + 1))
  have hM_pos : 0 < M_const := by positivity
  have hsum₀ : Summable (fun i : SpectralIndex c b ↦ ((1 + ‖i.point‖) ^ 2)⁻¹) :=
    summable_inv_one_add_norm_sq_spectralIndex hc hb
  have htail : Tendsto (fun F : Finset (SpectralIndex c b) ↦
      ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹) atTop
      (𝓝 (∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹)) := hsum₀.hasSum
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨F₀, hF₀⟩ := htail (ε / (2 * M_const)) (by positivity)
  refine Filter.eventually_atTop.mpr ⟨F₀, fun F hF x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hprimal := hasSum_quotDerivEval_smul_biorthQuot hc hb hsep x
  have hℓ_sum : HasSum (fun i : SpectralIndex c b ↦
      ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x) (ℓ x) := by
    have h1 := hprimal.map ℓ.toLinearMap.toAddMonoidHom ℓ.continuous
    refine h1.congr_fun fun i ↦ ?_
    change ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x =
      ℓ (quotDerivEvalCLM hc hb i x • biorthQuot hb i)
    rw [map_smul, smul_eq_mul, mul_comm]
  have hfin_eval : (∑ i ∈ F, ℓ (biorthQuot hb i) • quotDerivEvalCLM hc hb i - ℓ) x =
      (∑ i ∈ F, ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x) - ℓ x := by
    simp
  rw [hfin_eval]
  have hdom_x : ∀ i : SpectralIndex c b,
      ‖ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖ ≤
        M_const * ((1 + ‖i.point‖) ^ 2)⁻¹ := by
    intro i
    rw [norm_mul]
    have h1 : ‖ℓ (biorthQuot hb i)‖ ≤ C_ℓ * (1 + ‖i.point‖) ^ d_ℓ := hℓ_poly i
    obtain ⟨f, hfx, hfq⟩ := Seminorm.exists_mkQ_eq_lt_of_quotient_lt
      (show q_M x < K + 1 by linarith [hSK x hx])
    have h2 := pow_mul_norm_derivEvalCLM_le_inv_sq hc hb f d_ℓ i
    rw [← quotDerivEvalCLM_mkQ hc hb i f, hfx] at h2
    have h3 : (1 + ‖i.point‖) ^ d_ℓ * ‖quotDerivEvalCLM hc hb i x‖ ≤
        ((N ! : ℝ) * 2 ^ (d_ℓ + 2) * (K + 1)) * ((1 + ‖i.point‖) ^ 2)⁻¹ := by
      calc (1 + ‖i.point‖) ^ d_ℓ * ‖quotDerivEvalCLM hc hb i x‖
          ≤ ((N ! : ℝ) * 2 ^ (d_ℓ + 2) * seminorm (1, d_ℓ + 2) f) *
              ((1 + ‖i.point‖) ^ 2)⁻¹ := h2
        _ ≤ ((N ! : ℝ) * 2 ^ (d_ℓ + 2) * (K + 1)) * ((1 + ‖i.point‖) ^ 2)⁻¹ := by gcongr
    calc ‖ℓ (biorthQuot hb i)‖ * ‖quotDerivEvalCLM hc hb i x‖
        ≤ (C_ℓ * (1 + ‖i.point‖) ^ d_ℓ) * ‖quotDerivEvalCLM hc hb i x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = C_ℓ * ((1 + ‖i.point‖) ^ d_ℓ * ‖quotDerivEvalCLM hc hb i x‖) := by ring
      _ ≤ C_ℓ * (((N ! : ℝ) * 2 ^ (d_ℓ + 2) * (K + 1)) * ((1 + ‖i.point‖) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hC_ℓ.le
      _ = M_const * ((1 + ‖i.point‖) ^ 2)⁻¹ := by simp only [M_const]; ring
  have hnorm_sum : Summable (fun i : SpectralIndex c b ↦
      ‖ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖) :=
    (hsum₀.mul_left M_const).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom_x
  have hdiff_le : ‖(∑ i ∈ F, ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x) - ℓ x‖ ≤
      M_const * ((∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹) -
        ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹) := by
    have hsplit_ℓ := hℓ_sum.tsum_eq
    have hsub_eq : ℓ x - ∑ i ∈ F, ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x =
        ∑' i : SpectralIndex c b,
          if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x := by
      rw [← hsplit_ℓ]
      have hadd := hℓ_sum.summable.sum_add_tsum_subtype_compl F
      rw [← hadd, add_sub_cancel_left]
      have hsup : Function.support
          (fun i ↦ if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x) ⊆
          (F : Set (SpectralIndex c b))ᶜ := fun i hi ↦ by
        simp only [Function.mem_support, ne_eq] at hi
        intro hmem
        exact hi (ite_eq_left (Finset.mem_coe.mp hmem))
      rw [← tsum_subtype_eq_of_support_subset hsup]
      refine tsum_congr fun ⟨i, hi⟩ ↦ ?_
      have hni : i ∉ F := hi
      simp [hni]
    have hsub_norm : ‖(∑ i ∈ F, ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x) - ℓ x‖ =
        ‖∑' i : SpectralIndex c b,
          if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖ := by
      rw [norm_sub_rev, hsub_eq]
    rw [hsub_norm]
    have hsum_compl : Summable (fun i : SpectralIndex c b ↦
        ‖if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖) :=
      hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
    have hdom_compl : Summable (fun i : SpectralIndex c b ↦
        if i ∈ F then (0 : ℝ) else M_const * ((1 + ‖i.point‖) ^ 2)⁻¹) :=
      (hsum₀.mul_left M_const).of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ by
        split_ifs
        · positivity
        · exact le_rfl
    have hsplit_dom : (∑' i : SpectralIndex c b,
        if i ∈ F then (0 : ℝ) else M_const * ((1 + ‖i.point‖) ^ 2)⁻¹) =
        M_const * ((∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹) -
          ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹) := by
      have h1 := (hsum₀.mul_left M_const).sum_add_tsum_subtype_compl F
      have hsup : Function.support
          (fun i : SpectralIndex c b ↦
            if i ∈ F then (0 : ℝ) else M_const * ((1 + ‖i.point‖) ^ 2)⁻¹) ⊆
          (F : Set (SpectralIndex c b))ᶜ := fun i hi ↦ by
        simp only [Function.mem_support, ne_eq] at hi
        intro hmem
        exact hi (ite_eq_left (Finset.mem_coe.mp hmem))
      have h2 : (∑' i : SpectralIndex c b,
          if i ∈ F then (0 : ℝ) else M_const * ((1 + ‖i.point‖) ^ 2)⁻¹) =
          ∑' i : {i : SpectralIndex c b // i ∉ F}, M_const * ((1 + ‖i.1.point‖) ^ 2)⁻¹ := by
        rw [← tsum_subtype_eq_of_support_subset hsup]
        refine tsum_congr fun ⟨i, hi⟩ ↦ ?_
        have hni : i ∉ F := hi
        simp [hni]
      rw [h2]
      have h3 : (∑' i : {i : SpectralIndex c b // i ∉ F}, M_const * ((1 + ‖i.1.point‖) ^ 2)⁻¹) =
          (∑' i : SpectralIndex c b, M_const * ((1 + ‖i.point‖) ^ 2)⁻¹) -
            ∑ i ∈ F, M_const * ((1 + ‖i.point‖) ^ 2)⁻¹ := eq_sub_of_add_eq' h1
      rw [h3, tsum_mul_left, ← Finset.mul_sum, ← mul_sub]
    calc ‖∑' i : SpectralIndex c b,
            if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖
        ≤ ∑' i : SpectralIndex c b,
            ‖if i ∈ F then (0 : ℂ) else ℓ (biorthQuot hb i) * quotDerivEvalCLM hc hb i x‖ :=
          norm_tsum_le_tsum_norm hsum_compl
      _ ≤ ∑' i : SpectralIndex c b,
            if i ∈ F then (0 : ℝ) else M_const * ((1 + ‖i.point‖) ^ 2)⁻¹ := by
          refine hsum_compl.tsum_le_tsum (fun i ↦ ?_) hdom_compl
          split_ifs
          · simp
          · exact hdom_x i
      _ = M_const * ((∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹) -
            ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹) := hsplit_dom
  have hF_dist := hF₀ F hF
  rw [Real.dist_eq, abs_sub_comm] at hF_dist
  have htail_nonneg : 0 ≤ (∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹) -
      ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹ :=
    sub_nonneg.mpr (hsum₀.sum_le_tsum F fun _ _ ↦ by positivity)
  rw [abs_of_nonneg htail_nonneg] at hF_dist
  have hlt : M_const * ((∑' i : SpectralIndex c b, ((1 + ‖i.point‖) ^ 2)⁻¹) -
      ∑ i ∈ F, ((1 + ‖i.point‖) ^ 2)⁻¹) < ε := by
    have h1 := mul_lt_mul_of_pos_left hF_dist hM_pos
    have h2 : M_const * (ε / (2 * M_const)) = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  exact hdiff_le.trans_lt hlt

/-- **Uniqueness of coordinates** for the strong dual Schauder basis
`{quotDerivEvalCLM hc hb i}`. -/
theorem coeff_eq_eval_biorthQuot_of_hasSum_strongDual {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    {a : SpectralIndex c b → ℂ}
    {ℓ : StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)}
    (ha : HasSum (fun i : SpectralIndex c b ↦ a i • quotDerivEvalCLM hc hb i) ℓ)
    (j : SpectralIndex c b) :
    a j = ℓ (biorthQuot hb j) := by
  let ev : StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b) →+ ℂ :=
    { toFun := fun u ↦ u (biorthQuot hb j)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev_cont : Continuous ev := continuous_eval_const (biorthQuot hb j)
  have hmap : HasSum (fun i : SpectralIndex c b ↦
      (a i • quotDerivEvalCLM hc hb i) (biorthQuot hb j)) (ℓ (biorthQuot hb j)) :=
    ha.map ev hev_cont
  have hval : HasSum (fun i : SpectralIndex c b ↦
      (a i • quotDerivEvalCLM hc hb i) (biorthQuot hb j)) (a j) := by
    have hsingle : (fun i : SpectralIndex c b ↦
        (a i • quotDerivEvalCLM hc hb i) (biorthQuot hb j)) =
        fun i ↦ if i = j then a j else 0 := by
      ext i
      rw [_root_.smul_apply, smul_eq_mul, quotDerivEvalCLM_biorthQuot hc hb i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsingle]
    exact hasSum_ite_eq j (a j)
  exact hval.unique hmap

/-- **Enumerated unconditional Schauder basis of `StrongDual ℂ Q`**: for any enumeration
`e : ℕ ≃ SpectralIndex c b`, the series
`∑' n, ℓ (biorthQuot hb (e n)) • quotDerivEvalCLM hc hb (e n)` converges unconditionally to `ℓ`
in the strong dual topology `β(Q', Q)`. -/
theorem hasSum_equiv_strongDual_biorthQuot_smul_quotDerivEval {N : ℕ} {c : Fin N → ℂ}
    {b : Fin N → ℝ} (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0)
    (hsep : IsDiophantineSeparated c b) (e : ℕ ≃ SpectralIndex c b)
    (ℓ : StrongDual ℂ (PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b)) :
    HasSum (fun n : ℕ ↦ ℓ (biorthQuot hb (e n)) • quotDerivEvalCLM hc hb (e n)) ℓ :=
  (e.hasSum_iff).mpr (hasSum_strongDual_biorthQuot_smul_quotDerivEval hc hb hsep ℓ)

/-! ### Non-vacuity witness -/

/-- Unconditional joint-hypothesis witness for `N = 1`, `c = ![1]`, `b = ![exp 1]`, demonstrating
non-vacuity of the standing hypotheses and non-triviality of `SpectralIndex c b` and the Schauder
basis expansions. -/
private example :
    ∃ (c : Fin 1 → ℂ) (b : Fin 1 → ℝ) (hc : ∀ k, ‖c k‖ = 1) (hb : ∀ k, Real.log (b k) ≠ 0),
      IsDiophantineSeparated c b ∧ Nonempty (SpectralIndex c b) ∧
      ∀ x : PaperLib.AnalyticSchwartz ⧸ eulerProdRange c b,
        HasSum (fun i : SpectralIndex c b ↦ quotDerivEvalCLM hc hb i x • biorthQuot hb i) x := by
  let c : Fin 1 → ℂ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ Real.exp 1
  have hc : ∀ k : Fin 1, ‖c k‖ = 1 := fun _ ↦ by simp [c]
  have hb : ∀ k : Fin 1, Real.log (b k) ≠ 0 := fun _ ↦ by simp [b]
  have hsep : IsDiophantineSeparated c b := by
    refine ⟨2 * Real.pi, 0, by positivity, fun k l m n hne ↦ ?_⟩
    have hk : k = 0 := Fin.eq_zero k
    have hl : l = 0 := Fin.eq_zero l
    subst hk; subst hl
    have hmn : m ≠ n := fun h ↦ hne (congrArg (eulerZero (c 0) (b 0)) h)
    have hge1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [pow_zero, div_one, norm_eulerZero_sub_eulerZero]
    have hlog : |Real.log (b 0)| = 1 := by simp [b]
    rw [hlog, div_one]
    have hcast : |(m : ℝ) - (n : ℝ)| = |((m - n : ℤ) : ℝ)| := by push_cast; rfl
    rw [hcast]
    nlinarith [Real.pi_pos]
  exact ⟨c, b, hc, hb, hsep, ⟨spectralIndexOfZero hc hb 0 0⟩,
    fun x ↦ hasSum_quotDerivEval_smul_biorthQuot hc hb hsep x⟩

end AnalyticSchwartz

end PaperLib
