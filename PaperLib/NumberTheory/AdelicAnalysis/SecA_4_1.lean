/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_4_1.LogSimplex
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_4_1.SAdele
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_4_1.SUnitTorsion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Lattice Point-Counting Estimates for the $S$-Unit Group

For a number field $F$ and a finite set $S$ of finite places of $F$, this module establishes
Dirichlet $S$-unit lattice point-counting estimates for the $S$-unit action on the $S$-adele ring
$A_{F, S} = F_\infty \times \prod_{v \in S} F_v$ and the $S$-idele group
$\mathrm{GL}_1(A_{F, S}) = A_{F, S}^\times$.

Let $Q = \{x \in F_\infty : |x_w|_w \le 1 \text{ for all } w \mid \infty\}$ be the archimedean
hypercube, $B_S = Q \times \prod_{v \in S} \mathcal{O}_{F_v}$ the $S$-unit box, and
$u = \mathbf{1}_{B_S}$ its indicator function. For any $S$-idele $g \in A_{F, S}^\times$, the
$S$-unit counting sum $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)$ counts the $S$-units
$\xi$ whose $S$-logarithm $L_S(\xi)$ lies in the trace-zero slice
$(-L_S(g) + C) \cap H_{\log}$ of the non-positive logarithmic cone $C \subseteq
\mathbb{R}^{\infty_F \sqcup S}$.

Identifying $H_{\log}$ with `TauCeti.NumberField.SUnit.logSpace S` transforms this slice (when
$|g|_{F, S} < 1$) into an affine dilate by $-\log |g|_{F, S} > 0$ of the centered simplex
`sUnitLogSimplex F S` of Lebesgue volume $1 / (\mathrm{rank}(F) + |S|)!$. Combining exact
torsion-fiber counting (`ncard_preimage_sUnitLogEmbedding`, with fiber size $w_F$) with the
coset-uniform lattice point count on the $S$-unit lattice (covolume $R_S$, dimension
$r_S = \mathrm{rank}(F) + |S| = |\infty_F| + |S| - 1$) yields:

1. **Exact asymptotic (`exists_abs_tsum_sUnitBoxIndicator_sub_le`)**: for $|g|_{F, S} \le e^{-1}$,
   $$\left| \sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)
       - \frac{w_F}{R_S \cdot r_S!} |\log |g|_{F, S}|^{r_S} \right|
       \le A |\log |g|_{F, S}|^{r_S - 1}.$$
2. **Upper bound (`exists_tsum_sUnitBoxIndicator_le`)**: there exist $C > 0$ and $\varepsilon > 0$
   (in fact $\varepsilon = e^{-1}$) such that for all $g \in A_{F, S}^\times$ with
   $|g|_{F, S} < \varepsilon$,
   $$\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g) \le C |\log |g|_{F, S}|^{r_S}.$$
3. **General compact-support upper bound (`exists_tsum_bound_of_compactSupport`)**: the same
   $O(|\log |g|_{F, S}|^{r_S})$ bound holds for any bounded function on $A_{F, S}$ supported in a
   compact set $K \subseteq A_{F, S}$.
4. **Full $S$-ideles bridge (`exists_tsum_fullAdeleBoxIndicator_le`)**: the corresponding bound for
   `TauCeti.GlobalNumberFields.sIdeles` and the full adelic unit box
   $Q \times \prod_{v < \infty} \mathcal{O}_{F_v}$.
5. **Cone-slice ball containment (`sIdeleLog_cone_slice_subset_closedBall`,
   `dropDistinguishedPlace_sIdeleLog_cone_slice_subset_closedBall`)**: the trace-zero cone slice
   $(-L_S(g) + C) \cap H_{\log}$ lies inside the closed supremum ball of radius
   $(|\infty_F| + |S|) \|L_S(g)\|_\infty$, and for $|g|_{F, S} < 1$ its projection to `logSpace S`
   lies inside the closed ball centered at `-dropDistinguishedPlace F S (centerToTraceZero (L_S g))`
   of radius $|\log |g|_{F, S}|$.
6. **Non-vacuity witnesses (`exists_sIdele_norm_lt`, `tsum_sUnitBoxIndicator_rat_empty`)**:
   explicit $S$-ideles of arbitrarily small norm for every $(F, S)$, and an exact evaluation over
   $\mathbb{Q}$ with $S = \emptyset$ giving $\sum_{\xi \in \{\pm 1\}} u(\xi g) = 2$ for
   $|g| \le 1$.

## Main declarations

* `NumberField.AdelicAnalysis.dropDistinguishedPlace_sIdeleLog_sUnitEmbedding`,
  `NumberField.AdelicAnalysis.sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane`:
  agreement of `dropDistinguishedPlace ∘ sIdeleLog ∘ sUnitEmbedding` with
  `TauCeti.NumberField.SUnit.logEmbedding` and trace-zero membership of $S$-unit logarithms.
* `NumberField.AdelicAnalysis.sUnit_mul_mem_sUnitBox_iff_sIdeleLog`:
  characterization of $\xi g \in B_S$ via the non-positive logarithmic cone.
* `NumberField.AdelicAnalysis.sUnit_mul_mem_sUnitBox_iff_mem_smul_sUnitLogSimplex`:
  characterization of $\xi g \in B_S$ when $|g|_{F, S} < 1$ via a translated dilate of
  `sUnitLogSimplex F S`.
* `NumberField.AdelicAnalysis.notMem_sUnitBox_of_one_lt_norm`,
  `NumberField.AdelicAnalysis.finite_sUnit_mul_mem_sUnitBox`,
  `NumberField.AdelicAnalysis.summable_sUnitBoxIndicator_mul`,
  `NumberField.AdelicAnalysis.tsum_sUnitBoxIndicator_eq_ncard`,
  `NumberField.AdelicAnalysis.tsum_sUnitBoxIndicator_eq_torsionOrder_mul_ncard`:
  emptiness for $|g|_{F, S} > 1$, finiteness, summability, and exact cardinality/lattice-point
  formulas for $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)$.
* `NumberField.AdelicAnalysis.tsum_sUnitBoxIndicator_mul_sUnit`:
  $\mathcal{O}_{F, S}^\times$-invariance of the counting sum.
* `NumberField.AdelicAnalysis.tsum_sUnitBoxIndicator_eq_zero_of_one_lt_norm`:
  vanishing of the counting sum when $|g|_{F, S} > 1$.
* `NumberField.AdelicAnalysis.exists_abs_tsum_sUnitBoxIndicator_sub_le`:
  asymptotic formula for $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)$ as
  $|g|_{F, S} \to 0$.
* `NumberField.AdelicAnalysis.exists_tsum_sUnitBoxIndicator_le`,
  `NumberField.AdelicAnalysis.exists_tsum_sUnitBoxIndicator_le_card`:
  main upper bound $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)
  \le C |\log |g|_{F, S}|^{|\infty_F| + |S| - 1}$.
* `NumberField.AdelicAnalysis.exists_tsum_bound_of_compactSupport`:
  extension to arbitrary bounded functions of compact support on $A_{F, S}$.
* `NumberField.AdelicAnalysis.exists_tsum_fullAdeleBoxIndicator_le`:
  formulation on `TauCeti.GlobalNumberFields.sIdeles` with `fullAdeleBoxIndicator`.
* `NumberField.AdelicAnalysis.sIdeleLog_cone_slice_subset_closedBall`,
  `NumberField.AdelicAnalysis.dropDistinguishedPlace_sIdeleLog_cone_slice_subset_closedBall`:
  cone-slice closed-ball containment for $(-L_S(g) + C) \cap H_{\log}$ and its `logSpace S`
  projection.
* `NumberField.AdelicAnalysis.exists_sIdele_norm_lt`,
  `NumberField.AdelicAnalysis.tsum_sUnitBoxIndicator_rat_empty`:
  concrete non-vacuity and exact $\mathbb{Q}$, $S = \emptyset$ evaluation.
-/

public section

open scoped Finset NumberField Pointwise NNReal
open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem TauCeti.NumberField.SUnit

-- Infinite places carry no computable equality decidability; matching Mathlib's `regulator`
-- and TauCeti's `logSpace` instances supplies `Fintype` on subtypes of `InfinitePlace F`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicAnalysis

section CountingBridge

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- Projecting the full $S$-idele logarithm of an embedded $S$-unit to `logSpace S` recovers
`TauCeti.NumberField.SUnit.logEmbedding S`. -/
@[simp, grind =]
theorem dropDistinguishedPlace_sIdeleLog_sUnitEmbedding
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    dropDistinguishedPlace F S (sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ))) =
      logEmbedding S (Additive.ofMul ξ) := by
  ext i
  cases i with
  | inl w =>
    rw [dropDistinguishedPlace_apply_inl, sIdeleLog_sUnitEmbedding_inl, logEmbedding_apply_inl]
  | inr v =>
    rw [dropDistinguishedPlace_apply_inr, sIdeleLog_sUnitEmbedding_inr, logEmbedding_apply_inr]

/-- The $S$-logarithm of an embedded $S$-unit lies in the trace-zero hyperplane. -/
theorem sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ)) ∈
      traceZeroHyperplane (InfinitePlace F ⊕ S) :=
  (mem_traceZeroHyperplane_iff _).mpr (sum_sIdeleLog_sUnitEmbedding ξ)

/-- An $S$-unit $\xi$ satisfies $\xi g \in B_S$ iff $L_S(\xi) \in (-L_S(g)) + C$. -/
theorem sUnit_mul_mem_sUnitBox_iff_sIdeleLog
    (g : SIdeleGroup F S) (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S ↔
      sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ)) ∈
        (-sIdeleLog F S (Additive.ofMul g)) +ᵥ logCone (InfinitePlace F ⊕ S) := by
  rw [mem_sUnitBox_iff_forall_sIdeleLog_nonpos, mem_vadd_logCone_iff]
  refine forall_congr' fun i ↦ ?_
  have hadd : sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ * g)) i =
      sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ)) i +
        sIdeleLog F S (Additive.ofMul g) i := by
    rw [ofMul_mul, map_add, Pi.add_apply]
  rw [hadd, Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $|g|_{F, S} < 1$, an $S$-unit $\xi$ satisfies $\xi g \in B_S$ iff its $S$-logarithm
`logEmbedding S ξ` lies in the translated dilate of `sUnitLogSimplex F S` by
$|\log |g|_{F, S}| = -\log |g|_{F, S}$. -/
theorem sUnit_mul_mem_sUnitBox_iff_mem_smul_sUnitLogSimplex
    {g : SIdeleGroup F S} (hg : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 1)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S ↔
      logEmbedding S (Additive.ofMul ξ) ∈
        (-dropDistinguishedPlace F S
            (centerToTraceZero (sIdeleLog F S (Additive.ofMul g)))) +ᵥ
          (|Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| • sUnitLogSimplex F S) := by
  have hlog_neg : Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 0 :=
    Real.log_neg (coe_sIdeleNorm_pos g) hg
  have hsum_neg : ∑ j, sIdeleLog F S (Additive.ofMul g) j < 0 := by
    rwa [sum_sIdeleLog]
  have habs : -(∑ j, sIdeleLog F S (Additive.ofMul g) j) =
      |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
    rw [sum_sIdeleLog, abs_of_neg hlog_neg]
  rw [sUnit_mul_mem_sUnitBox_iff_sIdeleLog,
    mem_neg_vadd_logCone_iff_mem_smul_sUnitLogSimplex hsum_neg
      (sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane ξ),
    dropDistinguishedPlace_sIdeleLog_sUnitEmbedding, habs]

/-- For $|g|_{F, S} > 1$, no $S$-unit satisfies $\xi g \in B_S$. -/
theorem notMem_sUnitBox_of_one_lt_norm
    {g : SIdeleGroup F S} (hg : 1 < ((sIdeleNorm F S g : ℝ≥0) : ℝ))
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∉ sUnitBox F S := by
  rw [sUnit_mul_mem_sUnitBox_iff_sIdeleLog]
  have hsum_pos : 0 < ∑ j, sIdeleLog F S (Additive.ofMul g) j := by
    rw [sum_sIdeleLog]
    exact Real.log_pos hg
  exact notMem_neg_vadd_logCone_of_sum_pos hsum_pos
    (sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane ξ)

/-- For any $S$-idele $g$, only finitely many $S$-units satisfy $\xi g \in B_S$. -/
theorem finite_sUnit_mul_mem_sUnitBox (g : SIdeleGroup F S) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S}.Finite := by
  rcases lt_trichotomy ((sIdeleNorm F S g : ℝ≥0) : ℝ) 1 with hlt | heq | hgt
  · have hEq : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S} =
        {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
          logEmbedding S (Additive.ofMul ξ) ∈
            (-dropDistinguishedPlace F S
                (centerToTraceZero (sIdeleLog F S (Additive.ofMul g)))) +ᵥ
              (|Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| • sUnitLogSimplex F S)} := by
      ext ξ
      exact sUnit_mul_mem_sUnitBox_iff_mem_smul_sUnitLogSimplex hlt ξ
    rw [hEq]
    exact finite_preimage_sUnitLogEmbedding_of_isBounded
      (((isBounded_sUnitLogSimplex F S).smul₀ _).vadd _)
  · have hsum0 : ∑ j, sIdeleLog F S (Additive.ofMul g) j = 0 := by
      rw [sum_sIdeleLog, heq, Real.log_one]
    have hEq : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S} =
        {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
          logEmbedding S (Additive.ofMul ξ) ∈
            ({-dropDistinguishedPlace F S (sIdeleLog F S (Additive.ofMul g))} :
              Set (logSpace S))} := by
      ext ξ
      change ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S ↔
        logEmbedding S (Additive.ofMul ξ) =
          -dropDistinguishedPlace F S (sIdeleLog F S (Additive.ofMul g))
      rw [sUnit_mul_mem_sUnitBox_iff_sIdeleLog,
        mem_neg_vadd_logCone_of_sum_eq_zero_iff hsum0
          (sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane ξ)]
      constructor
      · intro h
        rw [← dropDistinguishedPlace_sIdeleLog_sUnitEmbedding, h, map_neg]
      · intro h
        have hmem_neg : -sIdeleLog F S (Additive.ofMul g) ∈
            traceZeroHyperplane (InfinitePlace F ⊕ S) :=
          Submodule.neg_mem _ ((mem_traceZeroHyperplane_iff _).mpr hsum0)
        have hEq_sub :
            (⟨sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S ξ)),
                sIdeleLog_sUnitEmbedding_mem_traceZeroHyperplane ξ⟩ :
              traceZeroHyperplane (InfinitePlace F ⊕ S)) =
            ⟨-sIdeleLog F S (Additive.ofMul g), hmem_neg⟩ := by
          apply (traceZeroHyperplaneEquivLogSpace F S).injective
          simp only [traceZeroHyperplaneEquivLogSpace_apply,
            dropDistinguishedPlace_sIdeleLog_sUnitEmbedding, map_neg, h]
        exact congrArg Subtype.val hEq_sub
    rw [hEq]
    exact finite_preimage_sUnitLogEmbedding_of_isBounded Bornology.isBounded_singleton
  · have hemp : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S} = ∅ := by
      ext ξ
      exact ⟨fun h ↦ notMem_sUnitBox_of_one_lt_norm hgt ξ h, False.elim⟩
    rw [hemp]
    exact Set.finite_empty

/-- The counting series $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)$ has finite support
and is therefore summable for every $S$-idele $g$. -/
theorem summable_sUnitBoxIndicator_mul (g : SIdeleGroup F S) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) := by
  refine summable_of_ne_finset_zero (s := (finite_sUnit_mul_mem_sUnitBox g).toFinset) fun ξ hξ ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hξ
  exact sUnitBoxIndicator_apply_of_notMem hξ

/-- The counting sum $\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)$ equals the cardinality
of $\{\xi \in \mathcal{O}_{F, S}^\times : \xi g \in B_S\}$. -/
theorem tsum_sUnitBoxIndicator_eq_ncard (g : SIdeleGroup F S) :
    (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) =
      ({ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S}).ncard := by
  have hfin := finite_sUnit_mul_mem_sUnitBox g
  rw [tsum_eq_sum (s := hfin.toFinset) fun ξ hξ ↦ ?_]
  · have hsum : ∑ ξ ∈ hfin.toFinset,
        sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) =
        ∑ _ξ ∈ hfin.toFinset, (1 : ℝ) :=
      Finset.sum_congr rfl fun ξ hξ ↦
        sUnitBoxIndicator_apply_of_mem (hfin.mem_toFinset.mp hξ)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hfin]
  · rw [hfin.mem_toFinset, Set.mem_ofPred_eq] at hξ
    exact sUnitBoxIndicator_apply_of_notMem hξ

/-- The counting sum is invariant under left multiplication by any $S$-unit. -/
theorem tsum_sUnitBoxIndicator_mul_sUnit (g : SIdeleGroup F S)
    (η : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sUnitBoxIndicator F S
        ((sUnitEmbedding F S ξ * (sUnitEmbedding F S η * g) : SIdeleGroup F S) :
          SAdeleRing F S)) =
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) := by
  have heq : (fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      sUnitBoxIndicator F S
        ((sUnitEmbedding F S ξ * (sUnitEmbedding F S η * g) : SIdeleGroup F S) :
          SAdeleRing F S)) =
      (fun ξ ↦ sUnitBoxIndicator F S
        ((sUnitEmbedding F S (Equiv.mulRight η ξ) * g : SIdeleGroup F S) :
          SAdeleRing F S)) := by
    funext ξ
    change sUnitBoxIndicator F S
        ((sUnitEmbedding F S ξ * (sUnitEmbedding F S η * g) : SIdeleGroup F S) :
          SAdeleRing F S) =
      sUnitBoxIndicator F S
        ((sUnitEmbedding F S (ξ * η) * g : SIdeleGroup F S) : SAdeleRing F S)
    rw [map_mul, mul_assoc]
  rw [heq]
  exact Equiv.tsum_eq (Equiv.mulRight η) fun ξ ↦
    sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)

/-- For $|g|_{F, S} > 1$, the $S$-unit counting sum vanishes. -/
theorem tsum_sUnitBoxIndicator_eq_zero_of_one_lt_norm
    {g : SIdeleGroup F S} (hg : 1 < ((sIdeleNorm F S g : ℝ≥0) : ℝ)) :
    (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sUnitBoxIndicator F S
        ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) = 0 := by
  have hzero : ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) = 0 :=
    fun ξ ↦ sUnitBoxIndicator_apply_of_notMem (notMem_sUnitBox_of_one_lt_norm hg ξ)
  simp_rw [hzero]
  exact tsum_zero

/-- For $|g|_{F, S} < 1$, the counting sum equals $w_F$ times the number of lattice points of a
shifted coset of `unitLattice S` inside the dilated centered simplex
$|\log |g|_{F, S}| \cdot \Delta_S$. -/
theorem tsum_sUnitBoxIndicator_eq_torsionOrder_mul_ncard
    {g : SIdeleGroup F S} (hg : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 1) :
    (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sUnitBoxIndicator F S ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) =
      (NumberField.Units.torsionOrder F : ℝ) *
        (((|Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| • sUnitLogSimplex F S) ∩
            (dropDistinguishedPlace F S (centerToTraceZero (sIdeleLog F S (Additive.ofMul g))) +ᵥ
              (unitLattice S : Set (logSpace S)))).ncard : ℝ) := by
  set y₀ : logSpace S :=
    dropDistinguishedPlace F S (centerToTraceZero (sIdeleLog F S (Additive.ofMul g)))
  set D : Set (logSpace S) :=
    |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| • sUnitLogSimplex F S
  have hset : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ sUnitBox F S} =
      {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        logEmbedding S (Additive.ofMul ξ) ∈ (-y₀) +ᵥ D} := by
    ext ξ
    exact sUnit_mul_mem_sUnitBox_iff_mem_smul_sUnitLogSimplex hg ξ
  have hD_bdd : Bornology.IsBounded D := (isBounded_sUnitLogSimplex F S).smul₀ _
  have hshift_eq : (fun z : logSpace S ↦ z + y₀) '' (((-y₀) +ᵥ D) ∩ (unitLattice S : Set _)) =
      D ∩ (y₀ +ᵥ (unitLattice S : Set (logSpace S))) := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨d, hd, hzd⟩, hzL⟩, rfl⟩
      dsimp only at hzd
      refine ⟨?_, ⟨z, hzL, by simp [vadd_eq_add, add_comm]⟩⟩
      change z + y₀ ∈ D
      rw [← hzd, vadd_eq_add, add_comm (-y₀) d, add_assoc, neg_add_cancel, add_zero]
      exact hd
    · rintro ⟨hwD, ⟨z, hzL, hzw⟩⟩
      dsimp only at hzw
      refine ⟨z, ⟨⟨w, hwD, by
        dsimp only; rw [vadd_eq_add, ← hzw, vadd_eq_add, neg_add_cancel_left]⟩, hzL⟩, ?_⟩
      change z + y₀ = w
      rw [← hzw, vadd_eq_add, add_comm]
  have hcard_shift :
      (((-y₀) +ᵥ D) ∩ (unitLattice S : Set (logSpace S))).ncard =
        (D ∩ (y₀ +ᵥ (unitLattice S : Set (logSpace S)))).ncard := by
    rw [← hshift_eq, Set.ncard_image_of_injective _ (add_left_injective y₀)]
  rw [tsum_sUnitBoxIndicator_eq_ncard, hset,
    ncard_preimage_sUnitLogEmbedding (finite_inter_sUnitLattice_of_isBounded (hD_bdd.vadd (-y₀))),
    hcard_shift, Nat.cast_mul]

end CountingBridge

/-! ### Main lattice point-counting estimates -/

section MainEstimates

variable (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- **Asymptotic $S$-unit lattice point count.** There exists a constant $A \ge 0$ depending only
on $(F, S)$ such that for every $S$-idele $g \in A_{F, S}^\times$ with $|g|_{F, S} \le e^{-1}$,
$$\left| \sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)
    - \frac{w_F}{R_S \cdot (\mathrm{rank}(F) + |S|)!}
      |\log |g|_{F, S}|^{\mathrm{rank}(F) + |S|} \right|
    \le A |\log |g|_{F, S}|^{\max(\mathrm{rank}(F) + |S| - 1,\, 0)},$$
where the exponent uses truncated natural-number subtraction (giving a constant error bound when
$\mathrm{rank}(F) + |S| = 0$). -/
theorem exists_abs_tsum_sUnitBoxIndicator_sub_le :
    ∃ A ≥ (0 : ℝ), ∀ g : SIdeleGroup F S,
      ((sIdeleNorm F S g : ℝ≥0) : ℝ) ≤ Real.exp (-1) →
      |(∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          sUnitBoxIndicator F S
            ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) -
          (NumberField.Units.torsionOrder F : ℝ) /
            (regulator S * ((NumberField.Units.rank F + S.card).factorial : ℝ)) *
              |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^
                (NumberField.Units.rank F + S.card)| ≤
        A * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^
          (NumberField.Units.rank F + S.card - 1) := by
  obtain ⟨A₀, hA₀, hlat⟩ := exists_abs_ncard_smul_inter_vadd_sUnitLattice_sub_le
    (isBounded_sUnitLogSimplex F S) (isLipschitzParametrizable_frontier_sUnitLogSimplex F S)
  refine ⟨(NumberField.Units.torsionOrder F : ℝ) * A₀, by positivity, fun g hg ↦ ?_⟩
  have hlt1 : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 1 :=
    lt_of_le_of_lt hg (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hlog_le : Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) ≤ -1 := by
    have h := Real.log_le_log (coe_sIdeleNorm_pos g) hg
    rwa [Real.log_exp] at h
  have hc1 : 1 ≤ |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hmain := hlat
    (dropDistinguishedPlace F S (centerToTraceZero (sIdeleLog F S (Additive.ofMul g))))
    |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| hc1
  rw [measureReal_sUnitLogSimplex] at hmain
  rw [tsum_sUnitBoxIndicator_eq_torsionOrder_mul_ncard hlt1]
  have hcoeff :
      (NumberField.Units.torsionOrder F : ℝ) /
        (regulator S * ((NumberField.Units.rank F + S.card).factorial : ℝ)) =
      (NumberField.Units.torsionOrder F : ℝ) *
        ((((NumberField.Units.rank F + S.card).factorial : ℝ)⁻¹) / regulator S) := by
    field_simp
  rw [hcoeff, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)

/-- **Upper bound on the $S$-unit lattice point-counting function.** There exist constants
$C > 0$ and $\varepsilon > 0$ depending only on $(F, S)$ such that for every $S$-idele
$g \in A_{F, S}^\times$ with $|g|_{F, S} < \varepsilon$,
$$\sum_{\xi \in \mathcal{O}_{F, S}^\times} u(\xi g)
    \le C |\log |g|_{F, S}|^{\mathrm{rank}(F) + |S|}.$$ -/
theorem exists_tsum_sUnitBoxIndicator_le :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ g : SIdeleGroup F S,
      ((sIdeleNorm F S g : ℝ≥0) : ℝ) < ε →
      (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        sUnitBoxIndicator F S
          ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) ≤
        C * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^
          (NumberField.Units.rank F + S.card) := by
  obtain ⟨C₀, hC₀, hlat⟩ := exists_ncard_smul_inter_vadd_sUnitLattice_le
    (isBounded_sUnitLogSimplex F S) (isLipschitzParametrizable_frontier_sUnitLogSimplex F S)
  have htors_pos : (0 : ℝ) < (NumberField.Units.torsionOrder F : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos F
  refine ⟨(NumberField.Units.torsionOrder F : ℝ) * C₀, mul_pos htors_pos hC₀,
    Real.exp (-1), Real.exp_pos (-1), fun g hg ↦ ?_⟩
  have hlt1 : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 1 :=
    lt_trans hg (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hlog_le : Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) ≤ -1 := by
    have h := Real.log_le_log (coe_sIdeleNorm_pos g) hg.le
    rwa [Real.log_exp] at h
  have hc1 : 1 ≤ |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
    rw [abs_of_neg (by linarith)]
    linarith
  rw [tsum_sUnitBoxIndicator_eq_torsionOrder_mul_ncard hlt1, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hlat (dropDistinguishedPlace F S (centerToTraceZero (sIdeleLog F S (Additive.ofMul g))))
      |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| hc1)
    htors_pos.le

/-- **Upper bound with place-cardinality exponent.** Same bound as
`exists_tsum_sUnitBoxIndicator_le`, written with the exponent
`Fintype.card (InfinitePlace F ⊕ S) - 1 = |S_∞ ∪ S_f| - 1`. -/
theorem exists_tsum_sUnitBoxIndicator_le_card :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ g : SIdeleGroup F S,
      ((sIdeleNorm F S g : ℝ≥0) : ℝ) < ε →
      (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        sUnitBoxIndicator F S
          ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)) ≤
        C * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^
          (Fintype.card (InfinitePlace F ⊕ S) - 1) := by
  have hexp : Fintype.card (InfinitePlace F ⊕ S) - 1 = NumberField.Units.rank F + S.card := by
    rw [Fintype.card_sum, Fintype.card_coe]
    have hpos : 1 ≤ Fintype.card (InfinitePlace F) := Fintype.card_pos
    change Fintype.card (InfinitePlace F) + S.card - 1 =
      (Fintype.card (InfinitePlace F) - 1) + S.card
    omega
  rw [hexp]
  exact exists_tsum_sUnitBoxIndicator_le F S

/-- **Compact-support generalization.** For any bounded function $f : A_{F, S} \to \mathbb{R}$
supported in a compact set $K \subseteq A_{F, S}$, there exist $C > 0$ and $\varepsilon > 0$ such
that for every $S$-idele $g$ with $|g|_{F, S} < \varepsilon$, the series
$\sum_{\xi \in \mathcal{O}_{F, S}^\times} |f(\xi g)|$ is summable and bounded by
$C |\log |g|_{F, S}|^{\mathrm{rank}(F) + |S|}$. -/
theorem exists_tsum_bound_of_compactSupport {K : Set (SAdeleRing F S)} (hK : IsCompact K)
    {f : SAdeleRing F S → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ x, x ∉ K → f x = 0) (hbound : ∀ x, |f x| ≤ M) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ g : SIdeleGroup F S,
      ((sIdeleNorm F S g : ℝ≥0) : ℝ) < ε →
      Summable (fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
        |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)|) ∧
      (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)|) ≤
        C * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^
          (NumberField.Units.rank F + S.card) := by
  obtain ⟨h, hh⟩ := exists_sIdele_mul_subset_sUnitBox hK
  obtain ⟨C₀, hC₀, ε₀, hε₀, hmain⟩ := exists_tsum_sUnitBoxIndicator_le F S
  set nh : ℝ := ((sIdeleNorm F S h : ℝ≥0) : ℝ)
  have hnh_pos : 0 < nh := coe_sIdeleNorm_pos h
  set r : ℕ := NumberField.Units.rank F + S.card
  set ε : ℝ := min (min (ε₀ / nh) (Real.exp (-1))) (Real.exp (-(2 * |Real.log nh|)))
  have hε_pos : 0 < ε := lt_min (lt_min (div_pos hε₀ hnh_pos) (Real.exp_pos _)) (Real.exp_pos _)
  set C : ℝ := (M + 1) * C₀ * (2 : ℝ) ^ r
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ε, hε_pos, fun g hg ↦ ?_⟩
  have hhg_lt : ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ) < ε₀ := by
    rw [map_mul, Units.val_mul, NNReal.coe_mul]
    have hg1 : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < ε₀ / nh :=
      lt_of_lt_of_le hg (le_trans (min_le_left _ _) (min_le_left _ _))
    exact (mul_lt_mul_of_pos_left hg1 hnh_pos).trans_eq (mul_div_cancel₀ _ hnh_pos.ne')
  have hdom : ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)| ≤
        M * sUnitBoxIndicator F S
          ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) := by
    intro ξ
    by_cases hxK : ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) ∈ K
    · have hbox : ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) ∈
          sUnitBox F S := by
        have hcomm : ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) =
            (h : SAdeleRing F S) *
              ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) := by
          simp only [Units.val_mul]
          ring
        rw [hcomm]
        exact hh _ hxK
      rw [sUnitBoxIndicator_apply_of_mem hbox, mul_one]
      exact hbound _
    · rw [hsupp _ hxK, abs_zero]
      exact mul_nonneg hM (sUnitBoxIndicator_nonneg _)
  have hsum_dom : Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      M * sUnitBoxIndicator F S
        ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) :=
    (summable_sUnitBoxIndicator_mul (h * g)).mul_left M
  have hsum_f : Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom hsum_dom
  refine ⟨hsum_f, ?_⟩
  have htsum_le : (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)|) ≤
      M * (C₀ * |Real.log ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ)| ^ r) := by
    calc (∑' ξ, |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)|)
        ≤ ∑' ξ, M * sUnitBoxIndicator F S
            ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) :=
          hsum_f.tsum_le_tsum hdom hsum_dom
      _ = M * ∑' ξ, sUnitBoxIndicator F S
            ((sUnitEmbedding F S ξ * (h * g) : SIdeleGroup F S) : SAdeleRing F S) :=
          tsum_mul_left
      _ ≤ M * (C₀ * |Real.log ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ)| ^ r) :=
          mul_le_mul_of_nonneg_left (hmain (h * g) hhg_lt) hM
  have hlog_g_le_2nh : 2 * |Real.log nh| ≤ |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
    have hg3 : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < Real.exp (-(2 * |Real.log nh|)) :=
      lt_of_lt_of_le hg (min_le_right _ _)
    have hlog := Real.log_lt_log (coe_sIdeleNorm_pos g) hg3
    rw [Real.log_exp] at hlog
    have hneg : Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 0 := by
      have : -(2 * |Real.log nh|) ≤ 0 := by linarith [abs_nonneg (Real.log nh)]
      linarith
    rw [abs_of_neg hneg]
    linarith
  have hlog_hg_le : |Real.log ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ)| ≤
      2 * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
    rw [map_mul, Units.val_mul, NNReal.coe_mul,
      Real.log_mul hnh_pos.ne' (coe_sIdeleNorm_pos g).ne']
    calc |Real.log nh + Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)|
        ≤ |Real.log nh| + |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := abs_add_le _ _
      _ ≤ |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| +
            |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by linarith [abs_nonneg (Real.log nh)]
      _ = 2 * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by ring
  have hpow : |Real.log ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ)| ^ r ≤
      (2 : ℝ) ^ r * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hlog_hg_le r
  calc (∑' ξ, |f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)|)
      ≤ M * (C₀ * |Real.log ((sIdeleNorm F S (h * g) : ℝ≥0) : ℝ)| ^ r) := htsum_le
    _ ≤ M * (C₀ * ((2 : ℝ) ^ r * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^ r)) := by
        gcongr
    _ ≤ (M + 1) * C₀ * (2 : ℝ) ^ r * |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^ r := by
        have hnonneg : 0 ≤ C₀ * ((2 : ℝ) ^ r *
            |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| ^ r) := by positivity
        nlinarith

/-- **Full $S$-ideles bridge.** For every full $S$-idele
$g \in \mathrm{TauCeti.GlobalNumberFields.sIdeles}(F, S)$ of global idelic norm
$|g| < \varepsilon$, the sum over $\mathcal{O}_{F, S}^\times$ of `fullAdeleBoxIndicator` is bounded
by $C |\log |g||^{\mathrm{rank}(F) + |S|}$. -/
theorem exists_tsum_fullAdeleBoxIndicator_le :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ g : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))),
        ((TauCeti.GlobalNumberFields.ideleNorm g.1 : ℝ≥0) : ℝ) < ε →
        (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          fullAdeleBoxIndicator F
            (((IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1 :
                IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F))) ≤
          C * |Real.log ((TauCeti.GlobalNumberFields.ideleNorm g.1 : ℝ≥0) : ℝ)| ^
            (NumberField.Units.rank F + S.card) := by
  obtain ⟨C, hC, ε, hε, hmain⟩ := exists_tsum_sUnitBoxIndicator_le F S
  refine ⟨C, hC, ε, hε, fun g hg ↦ ?_⟩
  have hg' : ((sIdeleNorm F S (sIdelesToSIdeleGroup F S g) : ℝ≥0) : ℝ) < ε := by
    rwa [sIdeleNorm_sIdelesToSIdeleGroup]
  have hpoint : ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      fullAdeleBoxIndicator F
        (((IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1 :
            IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) =
        sUnitBoxIndicator F S
          ((sUnitEmbedding F S ξ * sIdelesToSIdeleGroup F S g :
              SIdeleGroup F S) : SAdeleRing F S) := by
    intro ξ
    have hξ_mem : IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 ∈
        TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :=
      (TauCeti.GlobalNumberFields.unitEmbedding_mem_sIdeles_iff
        (K := F) (L := F) (S : Set (HeightOneSpectrum (𝓞 F))) ξ.1).mpr fun v hv ↦
        ξ.2 v fun hmem ↦ hv <| by
          rw [HeightOneSpectrum.mem_primesAbove_iff]
          convert hmem
          ext a
          exact Iff.rfl
    have hprod_mem : IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1 ∈
        TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :=
      Subgroup.mul_mem _ hξ_mem g.2
    have hint : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        (((IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1 :
            IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)).2 v ∈
          v.adicCompletionIntegers F := by
      intro v hv
      have hval1 : Valued.v (v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1) :
          v.adicCompletion F) = 1 := by
        refine (TauCeti.GlobalNumberFields.mem_sIdeles_iff.mp hprod_mem) v ?_
        have hv' : v ∉ (S : Set (HeightOneSpectrum (𝓞 F))) := hv
        convert hv'
        ext a
        exact Iff.rfl
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      rw [HeightOneSpectrum.coe_ideleFiniteCoord] at hval1
      exact hval1.le
    rw [fullAdeleBoxIndicator_eq_sUnitBoxIndicator hint]
    congr 1
    have hproj := sIdelesToSIdeleGroup_unitEmbedding (F := F) (S := S) ξ
    have hmul : sIdelesToSIdeleGroup F S ⟨IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1, hprod_mem⟩ =
        sUnitEmbedding F S ξ * sIdelesToSIdeleGroup F S g := by
      calc sIdelesToSIdeleGroup F S ⟨IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1, hprod_mem⟩
          = sIdelesToSIdeleGroup F S
              (⟨IdeleGroup.unitEmbedding (𝓞 F) F ξ.1, hξ_mem⟩ * g) := rfl
        _ = sIdelesToSIdeleGroup F S ⟨IdeleGroup.unitEmbedding (𝓞 F) F ξ.1, hξ_mem⟩ *
              sIdelesToSIdeleGroup F S g := map_mul _ _ _
        _ = sUnitEmbedding F S ξ * sIdelesToSIdeleGroup F S g := by rw [hproj]
    rw [← hmul]
    let xprod : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :=
      ⟨IdeleGroup.unitEmbedding (𝓞 F) F ξ.1 * g.1, hprod_mem⟩
    exact Prod.ext
      (funext fun w ↦ (coe_sIdelesToSIdeleGroup_fst xprod w).symm)
      (funext fun v ↦ (coe_sIdelesToSIdeleGroup_snd xprod v).symm)
  simp_rw [hpoint]
  have hres := hmain (sIdelesToSIdeleGroup F S g) hg'
  rwa [sIdeleNorm_sIdelesToSIdeleGroup] at hres

/-- **Cone-slice closed-ball containment.** For every $S$-idele $g \in A_{F, S}^\times$, the
trace-zero slice $(-L_S(g) + C) \cap H_{\log}$ is contained in the closed supremum ball around $0$
of radius $(|\infty_F| + |S|) \|L_S(g)\|_\infty$. -/
theorem sIdeleLog_cone_slice_subset_closedBall (g : SIdeleGroup F S) :
    ((-sIdeleLog F S (Additive.ofMul g)) +ᵥ logCone (InfinitePlace F ⊕ S)) ∩
      (traceZeroHyperplane (InfinitePlace F ⊕ S) : Set (InfinitePlace F ⊕ S → ℝ)) ⊆
      Metric.closedBall 0
        ((Fintype.card (InfinitePlace F ⊕ S) : ℝ) * ‖sIdeleLog F S (Additive.ofMul g)‖) := by
  simpa only [norm_neg] using
    vadd_logCone_inter_traceZeroHyperplane_subset_closedBall (-sIdeleLog F S (Additive.ofMul g))

/-- **Centered cone-slice ball containment in `logSpace S`.** For every $S$-idele
$g \in A_{F, S}^\times$ with $|g|_{F, S} < 1$, the projection of the trace-zero slice
$(-L_S(g) + C) \cap H_{\log}$ to `logSpace S` lies inside the closed supremum ball centered at
`-dropDistinguishedPlace F S (centerToTraceZero (L_S g))` of radius $|\log |g|_{F, S}|$. -/
theorem dropDistinguishedPlace_sIdeleLog_cone_slice_subset_closedBall {g : SIdeleGroup F S}
    (hg : ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 1) :
    dropDistinguishedPlace F S ''
        (((-sIdeleLog F S (Additive.ofMul g)) +ᵥ logCone (InfinitePlace F ⊕ S)) ∩
          (traceZeroHyperplane (InfinitePlace F ⊕ S) : Set (InfinitePlace F ⊕ S → ℝ))) ⊆
      Metric.closedBall
        (-dropDistinguishedPlace F S (centerToTraceZero (sIdeleLog F S (Additive.ofMul g))))
        |Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ)| := by
  rintro _ ⟨x, ⟨hx_cone, hx_hyp⟩, rfl⟩
  have hlog_neg : Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) < 0 :=
    Real.log_neg (coe_sIdeleNorm_pos g) hg
  have hsum_neg : ∑ j, sIdeleLog F S (Additive.ofMul g) j < 0 := by
    rwa [sum_sIdeleLog]
  have hmem := (mem_neg_vadd_logCone_iff_mem_smul_sUnitLogSimplex hsum_neg hx_hyp).mp hx_cone
  rw [sum_sIdeleLog, ← abs_of_neg hlog_neg] at hmem
  rcases hmem with ⟨_, ⟨u, hu, rfl⟩, hx_eq⟩
  dsimp only at hx_eq
  rw [← hx_eq, Metric.mem_closedBall, vadd_eq_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_abs]
  have hu1 : ‖u‖ ≤ 1 := by
    have h := sUnitLogSimplex_subset_closedBall_one F S hu
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  exact mul_le_of_le_one_right (abs_nonneg _) hu1

end MainEstimates

/-! ### Non-vacuity witnesses and concrete evaluation over $\mathbb{Q}$ -/

section NonVacuity

/-- For every number field $F$, every finite set of finite places $S$, and every $\varepsilon > 0$,
there exists an $S$-idele $g \in A_{F, S}^\times$ with $|g|_{F, S} < \varepsilon$ (and
automatically $|g|_{F, S} > 0$ by `coe_sIdeleNorm_pos`). -/
theorem exists_sIdele_norm_lt (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SIdeleGroup F S, ((sIdeleNorm F S g : ℝ≥0) : ℝ) < ε := by
  set t0 : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have ht0 : t0 ≠ 0 := by
    intro h0
    have : ε / 2 = 0 := congrArg NNReal.toReal h0
    linarith
  refine ⟨sIdeleDiagonalSection F S (Units.mk0 t0 ht0), ?_⟩
  rw [sIdeleNorm_sIdeleDiagonalSection]
  change ε / 2 < ε
  linarith

/-- Concrete evaluation over $\mathbb{Q}$ with $S = \emptyset$: for every archimedean idele
$g \in A_{\mathbb{Q}, \emptyset}^\times$ with $|g|_{\mathbb{Q}, \emptyset} \le 1$, the counting
sum equals $w_{\mathbb{Q}} = 2$. -/
theorem tsum_sUnitBoxIndicator_rat_empty
    (g : SIdeleGroup ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))
    (hg : ((sIdeleNorm ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) g : ℝ≥0) : ℝ) ≤ 1) :
    (∑' ξ : ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      sUnitBoxIndicator ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        ((sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g :
            SIdeleGroup ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
          SAdeleRing ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))) = 2 := by
  have hall : ∀ ξ : ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ,
      ((sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g :
          SIdeleGroup ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
        SAdeleRing ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) ∈
        sUnitBox ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) := by
    intro ξ
    rw [mem_sUnitBox_iff]
    refine ⟨fun w ↦ ?_, fun v ↦ Finset.notMem_empty v.1 v.2 |>.elim⟩
    have hlog_sum : ∑ i : InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
        sIdeleLog ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
          (Additive.ofMul (sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g)) i ≤
        0 := by
      rw [sum_sIdeleLog, map_mul, sIdeleNorm_sUnitEmbedding, one_mul]
      exact Real.log_nonpos (coe_sIdeleNorm_pos g).le hg
    have hsingle : ∑ i : InfinitePlace ℚ ⊕ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
        sIdeleLog ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
          (Additive.ofMul (sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g)) i =
        sIdeleLog ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
          (Additive.ofMul (sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g))
          (Sum.inl w) := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_empty, add_zero]
      exact congrArg _ (congrArg Sum.inl (Subsingleton.elim _ _))
    rw [hsingle, sIdeleLog_apply_inl] at hlog_sum
    have hpos : 0 < completionNormalizedAbsValue w
        (((sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g :
            SIdeleGroup ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
          SAdeleRing ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))).1 w) := by
      rw [completionNormalizedAbsValue_apply]
      exact pow_pos (norm_pos_iff.mpr (sIdele_fst_ne_zero _ w)) _
    exact (Real.log_nonpos_iff hpos.le).mp hlog_sum
  have hEq_univ : {ξ : ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ |
      ((sUnitEmbedding ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ξ * g :
          SIdeleGroup ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
        SAdeleRing ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) ∈
        sUnitBox ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))} = Set.univ := by
    ext ξ
    exact ⟨fun _ ↦ trivial, fun _ ↦ hall ξ⟩
  rw [tsum_sUnitBoxIndicator_eq_ncard, hEq_univ, Set.ncard_univ]
  have hcard : Nat.card (((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) = 2 := by
    have heq1 : Nat.card (((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) = Nat.card (𝓞 ℚ)ˣ := by
      simpa only [Finset.coe_empty] using
        Nat.card_congr (Set.unitEmptyEquivUnits ℚ).toEquiv
    have heq2 : Nat.card (𝓞 ℚ)ˣ = Nat.card ℤˣ :=
      Nat.card_congr (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).toEquiv
    have hZ : Nat.card ℤˣ = 2 := by
      let e : ℤˣ ≃ Bool :=
        { toFun := fun u ↦ decide (u = 1)
          invFun := fun b ↦ if b then 1 else -1
          left_inv := fun u ↦ by
            rcases Int.units_eq_one_or u with rfl | rfl <;> decide
          right_inv := fun b ↦ by
            cases b <;> decide }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [heq1, heq2, hZ]
  exact_mod_cast hcard

end NonVacuity

end NumberField.AdelicAnalysis

end
