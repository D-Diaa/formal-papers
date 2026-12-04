module

public import PaperLib.Analysis.CalculusOfVariations.CeramiMountainPass
public import PaperLib.Analysis.CalculusOfVariations.MarkushevichBasis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Global Cerami Condition and the Bartsch--Willem--Liu Cerami Fountain Theorem

Under standard Lean axioms, this module proves the Bartsch--Willem--Liu Cerami Fountain Theorem for
even $C^1$ functionals on real Banach spaces without Banach ordinary differential equation flows or
homeomorphic deformation lemmas.

The proof combines:
- the discrete-chain Cerami metric `PaperLib.Analysis.CalculusOfVariations.WithCeramiDist`, weighted
  partition-of-unity tent pseudogradients, and one-dimensional mean-value steepest descent from
  `PaperLib.Analysis.CalculusOfVariations.CeramiMountainPass`,
- the quantitative two-parameter Ekeland variational principle on closed subsets from
  `PaperLib.Analysis.Variational.Ekeland`,
- Markushevich's existence theorem, Fountain prefix/tail subspaces, the Borsuk--Ulam Fountain
  intersection lemma, and compact-operator tail vanishing from
  `PaperLib.Analysis.CalculusOfVariations.MarkushevichBasis`.

## Main declarations

- `PaperLib.CalculusOfVariations.IsCeramiSeq`,
  `PaperLib.CalculusOfVariations.isCeramiSeq_of_isCeramiSeqAt`,
  `PaperLib.CalculusOfVariations.HasCeramiCondition`,
  `PaperLib.CalculusOfVariations.HasCeramiCondition.exists_criticalPoint_of_isCeramiSeqAt`: global
  Cerami sequences, the global Cerami compactness condition `(C)`, and critical-point extraction.
- `PaperLib.CalculusOfVariations.bddAbove_image_fountainPrefix_norm_eq`: automatic boundedness above
  of any continuous functional on every finite-dimensional Fountain prefix sphere
  `{u ∈ Y_j | ‖u‖ = r}`.
- `PaperLib.CalculusOfVariations.exists_odd_weighted_tent_pseudogradient`,
  `PaperLib.CalculusOfVariations.exists_approx_cerami_point_oddBoundaryMapSpace`,
  `PaperLib.CalculusOfVariations.exists_isCeramiSeqAt_oddBoundaryMapSpace`: symmetrized weighted
  tent pseudogradients and odd Ekeland--Cerami minimax theorems on
  `TauCeti.oddBoundaryMapSpace V R`.
- `PaperLib.CalculusOfVariations.cerami_fountain_of_markushevichBasis`,
  `PaperLib.CalculusOfVariations.cerami_fountain`: the Bartsch--Willem--Liu Cerami Fountain Theorem
  along any Markushevich basis on a Banach space and its unconditional reflexive separable
  infinite-dimensional formulation.
- `PaperLib.CalculusOfVariations.exists_cerami_fountain_witness_l2_nat`,
  `PaperLib.CalculusOfVariations.not_exists_unbounded_critical_values_even_cerami_real`:
  infinite-dimensional compact-quartic realization on `ℓ²(ℕ, ℝ)` and finite-dimensional
  counterexample establishing necessity of `¬ Module.Finite ℝ X`.

## References

* T. Bartsch and M. Willem, *On an elliptic equation with concave and convex nonlinearities*,
  Proc. Amer. Math. Soc. **123** (1995), 3555--3561.
* S. B. Liu, *On superlinear problems without the Ambrosetti and Rabinowitz condition*, Nonlinear
  Analysis **73** (2010), 788--795.
* G. Cerami, *An existence criterion for the critical points on unbounded manifolds*, Istit.
  Lombardo Accad. Sci. Lett. Rend. A **112** (1978), 332--336.
-/

public section

open Filter Function Metric Module Set TauCeti TopologicalSpace Topology
open scoped ENNReal

namespace PaperLib.CalculusOfVariations

open PaperLib.Analysis.CalculusOfVariations

/-! ### Part 1: Global Cerami sequences, global Cerami condition, and prefix sphere compactness -/

section GlobalCerami

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `u : ℕ → X` is a *global Cerami sequence* for `E : X → ℝ` if `(E (u j))_j` is
bounded in `ℝ` and `(1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖ → 0` as `j → ∞`. -/
def IsCeramiSeq (E : X → ℝ) (u : ℕ → X) : Prop :=
  Bornology.IsBounded (range (E ∘ u)) ∧
    Tendsto (fun j ↦ (1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖) atTop (𝓝 0)

/-- Definitional equality for `PaperLib.CalculusOfVariations.IsCeramiSeq`. -/
theorem isCeramiSeq_def (E : X → ℝ) (u : ℕ → X) :
    IsCeramiSeq E u = (Bornology.IsBounded (range (E ∘ u)) ∧
      Tendsto (fun j ↦ (1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem isCeramiSeq_iff {E : X → ℝ} {u : ℕ → X} :
    IsCeramiSeq E u ↔ Bornology.IsBounded (range (E ∘ u)) ∧
      Tendsto (fun j ↦ (1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖) atTop (𝓝 0) := by exact Iff.rfl

/-- Along a global Cerami sequence, the energy range `range (E ∘ u)` is bounded in `ℝ`. -/
theorem IsCeramiSeq.isBounded_range {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u) :
    Bornology.IsBounded (range (E ∘ u)) := hu.1

/-- Along a global Cerami sequence, `(1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖ → 0`. -/
theorem IsCeramiSeq.tendsto_cerami_norm {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u) :
    Tendsto (fun j ↦ (1 + ‖u j‖) * ‖fderiv ℝ E (u j)‖) atTop (𝓝 0) := hu.2

/-- Along a global Cerami sequence, `‖fderiv ℝ E (u j)‖ → 0`. -/
theorem IsCeramiSeq.tendsto_norm_fderiv {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u) :
    Tendsto (fun j ↦ ‖fderiv ℝ E (u j)‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2 (fun _ ↦ norm_nonneg _)
    fun j ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (u j)])

/-- Along a global Cerami sequence, `fderiv ℝ E (u j) → 0` in `StrongDual ℝ X`. -/
theorem IsCeramiSeq.tendsto_fderiv {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u) :
    Tendsto (fun j ↦ fderiv ℝ E (u j)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr hu.tendsto_norm_fderiv

/-- Along a global Cerami sequence, the radial pairing `fderiv ℝ E (u j) (u j)` tends to `0`. -/
theorem IsCeramiSeq.tendsto_apply_self {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u) :
    Tendsto (fun j ↦ fderiv ℝ E (u j) (u j)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2 (fun _ ↦ norm_nonneg _)
      fun j ↦ ((fderiv ℝ E (u j)).le_opNorm (u j)).trans
        (by nlinarith [norm_nonneg (fderiv ℝ E (u j))]))

/-- Every strictly increasing subsequence of a global Cerami sequence is a global Cerami
sequence. -/
theorem IsCeramiSeq.comp_strictMono {E : X → ℝ} {u : ℕ → X} (hu : IsCeramiSeq E u)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsCeramiSeq E (u ∘ σ) :=
  ⟨hu.1.subset (by rintro _ ⟨k, rfl⟩; exact ⟨σ k, rfl⟩), hu.2.comp hσ.tendsto_atTop⟩

/-- Every levelwise Cerami sequence `IsCeramiSeqAt E (fderiv ℝ E) c u` is a global Cerami sequence
`IsCeramiSeq E u`. -/
theorem isCeramiSeq_of_isCeramiSeqAt {E : X → ℝ} {c : ℝ} {u : ℕ → X}
    (hu : IsCeramiSeqAt E (fderiv ℝ E) c u) : IsCeramiSeq E u := by
  refine ⟨?_, hu.tendsto_cerami_norm⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu.tendsto_apply 1 one_pos
  let R : ℝ := max (∑ k ∈ Finset.range N, dist (E (u k)) c) 1
  refine (isBounded_closedBall (x := c) (r := R)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall]
  by_cases hn : N ≤ n
  · exact (hN n hn).le.trans (le_max_right _ _)
  · exact (Finset.single_le_sum (f := fun k ↦ dist (E (u k)) c) (fun _ _ ↦ dist_nonneg)
      (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_left _ _)

/-- A functional `E : X → ℝ` *has the global Cerami condition* if every global Cerami sequence
`u : ℕ → X` admits a norm-convergent subsequence in `X`. -/
def HasCeramiCondition (E : X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCeramiSeq E u →
    ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

/-- Definitional equality for `PaperLib.CalculusOfVariations.HasCeramiCondition`. -/
theorem hasCeramiCondition_def (E : X → ℝ) :
    HasCeramiCondition E = (∀ u : ℕ → X, IsCeramiSeq E u →
      ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)) := by rfl

@[grind =] theorem hasCeramiCondition_iff {E : X → ℝ} :
    HasCeramiCondition E ↔ ∀ u : ℕ → X, IsCeramiSeq E u →
      ∃ v : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v) := by exact Iff.rfl

/-- Under `ContDiff ℝ 1 E` and `HasCeramiCondition E`, every Cerami sequence at level `c`
subsequentially converges to a critical point `v : X` with `E v = c` and `fderiv ℝ E v = 0`. -/
theorem HasCeramiCondition.exists_criticalPoint_of_isCeramiSeqAt {E : X → ℝ}
    (hcer : HasCeramiCondition E) (hE : ContDiff ℝ 1 E) {c : ℝ} {u : ℕ → X}
    (hu : IsCeramiSeqAt E (fderiv ℝ E) c u) :
    ∃ v : X, E v = c ∧ fderiv ℝ E v = 0 := by
  obtain ⟨v, σ, hσ, hlim⟩ := hcer u (isCeramiSeq_of_isCeramiSeqAt hu)
  have hEv : E v = c := tendsto_nhds_unique ((hE.continuous.tendsto v).comp hlim)
    (hu.tendsto_apply.comp hσ.tendsto_atTop)
  have hdfv : fderiv ℝ E v = 0 :=
    tendsto_nhds_unique (((hE.continuous_fderiv one_ne_zero).tendsto v).comp hlim)
      (hu.tendsto_deriv.comp hσ.tendsto_atTop)
  exact ⟨v, hEv, hdfv⟩

/-- Adding a constant preserves `PaperLib.CalculusOfVariations.IsCeramiSeq`. -/
theorem isCeramiSeq_add_const {E : X → ℝ} {a : ℝ} {u : ℕ → X} :
    IsCeramiSeq (fun x ↦ E x + a) u ↔ IsCeramiSeq E u := by
  rw [isCeramiSeq_iff, isCeramiSeq_iff]
  refine and_congr ?_ (by simp only [fderiv_add_const])
  constructor <;> intro h
  · obtain ⟨R, hR⟩ := h.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := R + |a|)).subset ?_
    rintro _ ⟨n, rfl⟩
    have hn : |E (u n) + a| ≤ R := by simpa using hR ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, Function.comp_apply]
    have hsub : E (u n) = (E (u n) + a) + (-a) := by ring
    rw [hsub]
    linarith [abs_add_le (E (u n) + a) (-a), abs_neg a]
  · obtain ⟨R, hR⟩ := h.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := R + |a|)).subset ?_
    rintro _ ⟨n, rfl⟩
    have hn : |E (u n)| ≤ R := by simpa using hR ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, Function.comp_apply]
    linarith [abs_add_le (E (u n)) a]

/-- Adding a constant preserves `PaperLib.CalculusOfVariations.HasCeramiCondition`. -/
theorem hasCeramiCondition_add_const {E : X → ℝ} {a : ℝ} :
    HasCeramiCondition (fun x ↦ E x + a) ↔ HasCeramiCondition E := by
  simp only [hasCeramiCondition_iff, isCeramiSeq_add_const]

/-- For every continuous functional `E : X → ℝ`, sequence `e : ℕ → X`, index `j : ℕ`, and radius
`r : ℝ`, the image `E '' {u : X | u ∈ fountainPrefix e j ∧ ‖u‖ = r}` is bounded above because the
sphere of radius `r` in the finite-dimensional subspace `fountainPrefix e j` is compact. -/
theorem bddAbove_image_fountainPrefix_norm_eq {E : X → ℝ} (hE : Continuous E) (e : ℕ → X)
    (j : ℕ) (r : ℝ) :
    BddAbove (E '' {u : X | u ∈ fountainPrefix e j ∧ ‖u‖ = r}) := by
  let V : Submodule ℝ X := fountainPrefix e j
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hcomp : IsCompact ((fun x : V ↦ E (x : X)) '' sphere (0 : V) r) :=
    (isCompact_sphere (0 : V) r).image (hE.comp continuous_subtype_val)
  have heq : E '' {u : X | u ∈ V ∧ ‖u‖ = r} = (fun x : V ↦ E (x : X)) '' sphere (0 : V) r := by
    ext y
    simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨u, ⟨huV, hun⟩, hy⟩ ↦ ⟨⟨u, huV⟩, hun, hy⟩,
      fun ⟨x, hxn, hy⟩ ↦ ⟨(x : X), ⟨x.2, hxn⟩, hy⟩⟩
  exact heq ▸ hcomp.bddAbove

end GlobalCerami

/-! ### Part 2: Symmetrized weighted tent pseudogradient and odd Ekeland--Cerami minimax -/

section OddCeramiMinimax

private lemma fderiv_even_neg_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} (hE_diff : Differentiable ℝ E) (hE_even : ∀ u, E (-u) = E u) (u v : X) :
    fderiv ℝ E (-u) (-v) = fderiv ℝ E u v := by
  have hcomp :
      HasFDerivAt (fun x ↦ E (-x)) ((fderiv ℝ E (-u)).comp (-ContinuousLinearMap.id ℝ X)) u :=
    (hE_diff (-u)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
  rw [show (fun x ↦ E (-x)) = E from funext hE_even] at hcomp
  simpa using (DFunLike.congr_fun hcomp.fderiv v).symm

/-- **Symmetrized Odd Weighted Tent Pseudogradient Lemma.**
Given a subspace `V : Submodule ℝ X`, radius `R : ℝ`, an even $C^1$ functional `E : X → ℝ`, an
admissible odd map `g₀ ∈ oddBoundaryMapSpace V R`, and a compact symmetric subset
`A ⊆ closedBall (0 : V) R` disjoint from `{x | ‖x.1‖ = R}` on which
`m < (1 + ‖g₀ x‖) * ‖fderiv ℝ E (g₀ x)‖` (`m > 0`), there exists an odd finite-rank continuous map
`W : C(closedBall (0 : V) R, X)` vanishing on `‖x.1‖ = R` with `‖W x‖ ≤ 1 + ‖g₀ x‖`,
`fderiv ℝ E (g₀ x) (W x) ≤ 0` everywhere, and `fderiv ℝ E (g₀ x) (W x) ≤ -m` on `A`. -/
theorem exists_odd_weighted_tent_pseudogradient {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {V : Submodule ℝ X} {R : ℝ} {E : X → ℝ} (hE : ContDiff ℝ 1 E)
    (heven : ∀ u, E (-u) = E u) {g₀ : C(closedBall (0 : V) R, X)}
    (hg₀ : g₀ ∈ oddBoundaryMapSpace V R) {A : Set (closedBall (0 : V) R)} (hA : IsCompact A)
    (hA_symm : ∀ x ∈ A, negClosedBall V R x ∈ A)
    (hA_disj : Disjoint A {x : closedBall (0 : V) R | ‖x.1‖ = R})
    {m : ℝ} (hm : 0 < m) (hnorm : ∀ x ∈ A, m < (1 + ‖g₀ x‖) * ‖fderiv ℝ E (g₀ x)‖) :
    ∃ (W : C(closedBall (0 : V) R, X)) (s : Finset (closedBall (0 : V) R))
      (α : closedBall (0 : V) R → C(closedBall (0 : V) R, ℝ))
      (v : closedBall (0 : V) R → X),
      (∀ x, W x = ∑ u ∈ s, α u x • v u) ∧
      (∀ x, W (negClosedBall V R x) = -W x) ∧
      (∀ x, ‖x.1‖ = R → W x = 0) ∧
      (∀ x, ‖W x‖ ≤ 1 + ‖g₀ x‖) ∧
      (∀ x, fderiv ℝ E (g₀ x) (W x) ≤ 0) ∧
      ∀ x ∈ A, fderiv ℝ E (g₀ x) (W x) ≤ -m := by
  let K := closedBall (0 : V) R
  let K₀ : Set K := {x | ‖x.1‖ = R}
  have hgateaux := ContDiff.hasWeakStarGateauxDeriv hE
  obtain ⟨W₀, s, α₀, v, hW₀_sum, hW₀_K₀, hW₀_norm, hW₀_desc, hW₀_steep⟩ :=
    exists_weighted_tent_pseudogradient
      (isClosed_eq continuous_subtype_val.norm continuous_const) hA hA_disj g₀
      hgateaux.continuous_apply hm hnorm
  obtain ⟨hg₀_odd, _⟩ := mem_oddBoundaryMapSpace_iff.mp hg₀
  let negK : C(K, K) := ⟨negClosedBall V R, continuous_negClosedBall V R⟩
  let α : K → C(K, ℝ) := fun u ↦ (2⁻¹ : ℝ) • (α₀ u - (α₀ u).comp negK)
  let W : C(K, X) := ⟨fun x ↦ (2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)),
    continuous_const.smul (W₀.continuous.sub (W₀.continuous.comp (continuous_negClosedBall V R)))⟩
  have hdiff : Differentiable ℝ E := hE.differentiable one_ne_zero
  have hderiv_W (x : K) :
      fderiv ℝ E (g₀ x) (W x) =
        (2⁻¹ : ℝ) * (fderiv ℝ E (g₀ x) (W₀ x) +
          fderiv ℝ E (g₀ (negClosedBall V R x)) (W₀ (negClosedBall V R x))) := by
    have hneg : fderiv ℝ E (g₀ x) (-W₀ (negClosedBall V R x)) =
        fderiv ℝ E (g₀ (negClosedBall V R x)) (W₀ (negClosedBall V R x)) := by
      rw [hg₀_odd x]
      exact (fderiv_even_neg_apply hdiff heven (g₀ x) (-W₀ (negClosedBall V R x))).symm.trans
        (by simp)
    change fderiv ℝ E (g₀ x) ((2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x))) = _
    rw [map_smul, sub_eq_add_neg, map_add, hneg, smul_eq_mul]
  refine ⟨W, s, α, v, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun x hx ↦ ?_⟩
  · change (2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)) =
      ∑ u ∈ s, ((2⁻¹ : ℝ) * (α₀ u x - α₀ u (negClosedBall V R x))) • v u
    rw [hW₀_sum x, hW₀_sum (negClosedBall V R x), ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← sub_smul, mul_smul]
  · change (2⁻¹ : ℝ) • (W₀ (negClosedBall V R x) - W₀ (negClosedBall V R (negClosedBall V R x))) =
      -((2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)))
    rw [negClosedBall_negClosedBall, ← smul_neg, neg_sub]
  · change (2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x)) = 0
    have hneg_bdry : negClosedBall V R x ∈ K₀ := by
      change ‖(negClosedBall V R x : V)‖ = R
      rw [coe_negClosedBall, norm_neg]
      exact hx
    rw [hW₀_K₀ x hx, hW₀_K₀ _ hneg_bdry, sub_self, smul_zero]
  · change ‖(2⁻¹ : ℝ) • (W₀ x - W₀ (negClosedBall V R x))‖ ≤ 1 + ‖g₀ x‖
    have hg₀_norm_neg : ‖g₀ (negClosedBall V R x)‖ = ‖g₀ x‖ := by rw [hg₀_odd x, norm_neg]
    have hnorm_neg : ‖W₀ (negClosedBall V R x)‖ ≤ 1 + ‖g₀ x‖ := by
      simpa only [hg₀_norm_neg] using hW₀_norm (negClosedBall V R x)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_sub_le (W₀ x) (W₀ (negClosedBall V R x)), hW₀_norm x, hnorm_neg]
  · rw [hderiv_W x]
    linarith [hW₀_desc x, hW₀_desc (negClosedBall V R x)]
  · rw [hderiv_W x]
    linarith [hW₀_steep x hx, hW₀_steep (negClosedBall V R x) (hA_symm x hx)]

/-- **Quantitative Odd Ekeland--Cerami Minimax Theorem on `oddBoundaryMapSpace V R`.**
Let `X` be a real Banach space, `V : Submodule ℝ X` be finite-dimensional, `0 ≤ R`, and
`E : X → ℝ` be an even $C^1$ functional such that `pathSupremum E '' oddBoundaryMapSpace V R` is
bounded below with minimax value `c = sInf (pathSupremum E '' oddBoundaryMapSpace V R)` strictly
exceeding `E (x.1 : X)` on the boundary sphere `‖x.1‖ = R`. Then for every `ε > 0` there exists
`u : X` satisfying `|E u - c| ≤ ε` and `(1 + ‖u‖) * ‖fderiv ℝ E u‖ ≤ ε`. -/
theorem exists_approx_cerami_point_oddBoundaryMapSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {V : Submodule ℝ X} [FiniteDimensional ℝ V] {R : ℝ}
    (hR : 0 ≤ R) {E : X → ℝ} (hE : ContDiff ℝ 1 E) (heven : ∀ u, E (-u) = E u)
    (hbdd : BddBelow (pathSupremum E '' oddBoundaryMapSpace V R))
    (hboundary : ∀ x : closedBall (0 : V) R, ‖x.1‖ = R →
      E (x.1 : X) < sInf (pathSupremum E '' oddBoundaryMapSpace V R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X, |E u - sInf (pathSupremum E '' oddBoundaryMapSpace V R)| ≤ ε ∧
      (1 + ‖u‖) * ‖fderiv ℝ E u‖ ≤ ε := by
  let K : Type _ := closedBall (0 : V) R
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) R)
  have : Nonempty K := ⟨⟨0, mem_closedBall_self hR⟩⟩
  let K₀ : Set K := {x | ‖x.1‖ = R}
  have hK₀_closed : IsClosed K₀ := isClosed_eq continuous_subtype_val.norm continuous_const
  let c : ℝ := sInf (pathSupremum E '' oddBoundaryMapSpace V R)
  by_contra! hno
  obtain ⟨ε₀, hε₀, hgap⟩ : ∃ ε₀ > 0, ∀ x : K, ‖x.1‖ = R → E (x.1 : X) ≤ c - ε₀ := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨x_max, hx_mem, hx_max⟩ := hK₀_closed.isCompact.exists_isMaxOn hne
        (hE.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
      exact ⟨c - E (x_max.1 : X), sub_pos.mpr (hboundary x_max hx_mem), fun x hx ↦ by
        have hle : E (x.1 : X) ≤ E (x_max.1 : X) := isMaxOn_iff.mp hx_max x hx
        linarith⟩
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  let η : ℝ := min (ε / 2) (ε₀ / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hε₀)
  let δ : ℝ := min (ε / 2) √η
  have hδ : 0 < δ := lt_min (half_pos hε) (Real.sqrt_pos.mpr hη)
  have hδ_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_sq : δ ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq (Real.sq_sqrt hη.le)
  have hδ_eps : δ ^ 2 ≤ ε / 2 := hδ_sq.trans (min_le_left _ _)
  have hδ_gap : δ ^ 2 ≤ ε₀ / 2 := hδ_sq.trans (min_le_right _ _)
  let ev : X ≃ₜ WithCeramiDist X := equivWithCeramiDist
  let toC : C(K, X) → C(K, WithCeramiDist X) := fun g ↦ (⟨ev, ev.continuous⟩ : C(X, _)).comp g
  let ofC : C(K, WithCeramiDist X) → C(K, X) :=
    fun g ↦ (⟨ev.symm, ev.symm.continuous⟩ : C(_, X)).comp g
  have hof_to (g : C(K, X)) : ofC (toC g) = g := by ext x; exact ev.left_inv (g x)
  let C_cer : Set C(K, WithCeramiDist X) := {g | ofC g ∈ oddBoundaryMapSpace V R}
  have hC_closed : IsClosed C_cer := by
    have heq : C_cer =
        (⋂ x : K, {g : C(K, WithCeramiDist X) |
          ev.symm (g (negClosedBall V R x)) = -ev.symm (g x)}) ∩
        (⋂ x : K, ⋂ _ : ‖x.1‖ = R, {g : C(K, WithCeramiDist X) |
          ev.symm (g x) = (x.1 : X)}) := by
      ext g
      simp only [C_cer, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [mem_oddBoundaryMapSpace_iff]
      rfl
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_eq
        (ev.symm.continuous.comp (continuous_eval_const (negClosedBall V R x)))
        (ev.symm.continuous.comp (continuous_eval_const x)).neg).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_eq
        (ev.symm.continuous.comp (continuous_eval_const x)) continuous_const)
  have hC_nonempty : C_cer.Nonempty :=
    ⟨toC (closedBallInclusion V R), show ofC (toC (closedBallInclusion V R)) ∈
        oddBoundaryMapSpace V R by
      rw [hof_to]
      exact self_mem_oddBoundaryMapSpace V R⟩
  let Ψ : C(K, WithCeramiDist X) → ℝ := pathSupremum (E ∘ ev.symm)
  have hΨ_eq (g : C(K, WithCeramiDist X)) : Ψ g = pathSupremum E (ofC g) := by
    dsimp only [Ψ]
    rw [pathSupremum_def, pathSupremum_def]
    rfl
  have himg_eq : Ψ '' C_cer = pathSupremum E '' oddBoundaryMapSpace V R := Set.ext fun y ↦
    ⟨fun ⟨g, hg, hy⟩ ↦ ⟨ofC g, hg, (hΨ_eq g).symm.trans hy⟩,
      fun ⟨g, hg, hy⟩ ↦ ⟨toC g, show ofC (toC g) ∈ oddBoundaryMapSpace V R by rwa [hof_to],
        by rw [hΨ_eq, hof_to, hy]⟩⟩
  have hbdd_C : BddBelow (Ψ '' C_cer) := himg_eq ▸ hbdd
  have hΨ_cont : Continuous Ψ := continuous_pathSupremum (hE.continuous.comp ev.symm.continuous)
  obtain ⟨η_init, hη_init, -⟩ := exists_isApproxMinOn hC_nonempty hbdd_C (sq_pos_of_pos hδ)
  obtain ⟨η₀, hη₀_mem, hη₀_le, -, hη₀_ek⟩ :=
    hη_init.exists_ekeland hC_closed (hΨ_cont.lowerSemicontinuous.lowerSemicontinuousOn _)
      hbdd_C (sq_pos_of_pos hδ) hδ
  have hslope : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ.ne']
  rw [hslope] at hη₀_le
  let g₀ : C(K, X) := ofC η₀
  have hg₀_mem : g₀ ∈ oddBoundaryMapSpace V R := hη₀_mem
  have hc_le : c ≤ pathSupremum E g₀ := csInf_le hbdd (mem_image_of_mem (pathSupremum E) hg₀_mem)
  have hg₀_up : pathSupremum E g₀ ≤ c + δ ^ 2 := by
    have h1 := hη_init.le_sInf_add
    rw [himg_eq] at h1
    have h2 : pathSupremum E g₀ = Ψ η₀ := (hΨ_eq η₀).symm
    linarith [mul_nonneg hδ.le (dist_nonneg (x := η₀) (y := η_init))]
  let A : Set K := {x : K | pathSupremum E g₀ - δ ^ 2 ≤ E (g₀ x)}
  have hA_comp : IsCompact A :=
    (isClosed_le continuous_const (hE.continuous.comp g₀.continuous)).isCompact
  obtain ⟨hg₀_odd, hg₀_bdry⟩ := mem_oddBoundaryMapSpace_iff.mp hg₀_mem
  have hA_symm : ∀ x ∈ A, negClosedBall V R x ∈ A := fun x hx ↦ by
    change pathSupremum E g₀ - δ ^ 2 ≤ E (g₀ (negClosedBall V R x))
    rw [hg₀_odd x, heven (g₀ x)]
    exact hx
  have hA_disj : Disjoint A K₀ := disjoint_left.mpr fun x hxA hxK₀ ↦ by
    have h1 : pathSupremum E g₀ - δ ^ 2 ≤ E (g₀ x) := hxA
    have h2 : E (g₀ x) = E (x.1 : X) := by rw [hg₀_bdry x hxK₀]
    linarith [hgap x hxK₀]
  have hA_grad (x : K) (hx : x ∈ A) : (3 / 2) * δ < (1 + ‖g₀ x‖) * ‖fderiv ℝ E (g₀ x)‖ := by
    have hlow : pathSupremum E g₀ - δ ^ 2 ≤ E (g₀ x) := hx
    have hhigh : E (g₀ x) ≤ pathSupremum E g₀ := le_pathSupremum hE.continuous g₀ x
    linarith [hno (g₀ x) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  obtain ⟨W, s, α, v, hW_sum, hW_odd, hW_bdry, hW_norm, hW_desc, hW_steep⟩ :=
    exists_odd_weighted_tent_pseudogradient hE heven hg₀_mem hA_comp hA_symm hA_disj
      (by positivity) hA_grad
  obtain ⟨t, ht_pos, ht_tenth, ht_deform⟩ :=
    exists_pathSupremum_add_smul_le_of_hasWeakStarGateauxDeriv
      (ContDiff.hasWeakStarGateauxDeriv hE) hW_sum hδ hW_desc fun x hx ↦ by linarith [hW_steep x hx]
  let g₁ : C(K, X) := g₀ + t • W
  let η₁ : C(K, WithCeramiDist X) := toC g₁
  have hη₁_mem : η₁ ∈ C_cer := by
    change ofC (toC g₁) ∈ oddBoundaryMapSpace V R
    rw [hof_to]
    exact add_smul_mem_oddBoundaryMapSpace hg₀_mem hW_odd hW_bdry t
  have hdist : dist η₁ η₀ ≤ (10 / 9 : ℝ) * t := by
    have hfrac : t / (1 - t) ≤ (10 / 9 : ℝ) * t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    refine ((ContinuousMap.dist_le (div_nonneg ht_pos.le (by linarith))).mpr fun x ↦ ?_).trans hfrac
    have heq_dist : dist (η₁ x) (η₀ x) = ceramiDist (g₀ x + t • W x) (g₀ x) := by
      rw [withCeramiDist_dist_eq]
      change ceramiDist (ev (g₁ x)).toNormed (η₀ x).toNormed = _
      have hg₀x : g₀ x = (η₀ x).toNormed := equivWithCeramiDist_symm_apply (η₀ x)
      rw [equivWithCeramiDist_apply, ← hg₀x]
      rfl
    rw [heq_dist, ceramiDist_comm]
    refine ceramiDist_add_le_div ht_pos.le (by linarith) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_mul_of_nonneg_left (hW_norm x) ht_pos.le
  have hek : pathSupremum E g₀ ≤ pathSupremum E g₁ + δ * dist η₁ η₀ := by
    have hΨ1 : Ψ η₁ = pathSupremum E g₁ := by rw [hΨ_eq, hof_to]
    rw [← hΨ_eq η₀, ← hΨ1]
    rcases eq_or_ne η₁ η₀ with heq | hne
    · rw [heq]; simp
    · have hlt := hη₀_ek η₁ hη₁_mem hne; rw [hslope] at hlt; exact hlt.le
  nlinarith [mul_le_mul_of_nonneg_left hdist hδ.le, mul_pos hδ ht_pos]

/-- **Odd Ekeland--Cerami Minimax Sequence Theorem on `oddBoundaryMapSpace V R`.**
Under the hypotheses of
`PaperLib.CalculusOfVariations.exists_approx_cerami_point_oddBoundaryMapSpace`,
there exists a Cerami sequence `u : ℕ → X` at the odd minimax level
`sInf (pathSupremum E '' oddBoundaryMapSpace V R)`. -/
theorem exists_isCeramiSeqAt_oddBoundaryMapSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {V : Submodule ℝ X} [FiniteDimensional ℝ V] {R : ℝ}
    (hR : 0 ≤ R) {E : X → ℝ} (hE : ContDiff ℝ 1 E) (heven : ∀ u, E (-u) = E u)
    (hbdd : BddBelow (pathSupremum E '' oddBoundaryMapSpace V R))
    (hboundary : ∀ x : closedBall (0 : V) R, ‖x.1‖ = R →
      E (x.1 : X) < sInf (pathSupremum E '' oddBoundaryMapSpace V R)) :
    ∃ u : ℕ → X,
      IsCeramiSeqAt E (fderiv ℝ E) (sInf (pathSupremum E '' oddBoundaryMapSpace V R)) u := by
  choose u hu_val hu_cer using fun n : ℕ ↦
    exists_approx_cerami_point_oddBoundaryMapSpace hR hE heven hbdd hboundary
      (ε := ((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  exact ⟨u, isCeramiSeqAt_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ mul_nonneg (by linarith [norm_nonneg (u n)]) (norm_nonneg _)) hu_cer⟩⟩

end OddCeramiMinimax

/-! ### Part 3: The Bartsch--Willem--Liu Cerami Fountain Theorem -/

section CeramiFountainTheorem

/-- **Bartsch--Willem--Liu Cerami Fountain Theorem (Markushevich Basis Form).**
Let `X` be a real Banach space equipped with a Markushevich basis `(e, eStar)`, and let `E : X → ℝ`
be an even $C^1$ functional satisfying `HasCeramiCondition E`. Suppose `γ ρ : ℕ → ℝ` satisfy
`0 < γ j < ρ j` for all `j : ℕ`, `E` is bounded below on `{u ∈ fountainTail e j | ‖u‖ = γ j}` with
`sInf (E '' {u ∈ fountainTail e j | ‖u‖ = γ j}) → +∞` as `j → ∞`, and
`sSup (E '' {u ∈ fountainPrefix e j | ‖u‖ = ρ j}) ≤ 0` for all `j : ℕ`. Then `E` possesses a
sequence of critical points `u : ℕ → X` (`fderiv ℝ E (u k) = 0`) with `E (u k) → +∞` as
`k → ∞`. -/
theorem cerami_fountain_of_markushevichBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {e : ℕ → X} {eStar : ℕ → StrongDual ℝ X}
    (hm : NormedSpace.IsMarkushevichBasis e eStar)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E) (hcer : HasCeramiCondition E)
    (heven : ∀ u, E (-u) = E u)
    {γ ρ : ℕ → ℝ} (hradii : ∀ j, 0 < γ j ∧ γ j < ρ j)
    (hbdd : ∀ j, BddBelow (E '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = γ j}))
    (hb : Tendsto (fun j ↦ sInf (E '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) atTop atTop)
    (ha : ∀ j, sSup (E '' {u : X | u ∈ fountainPrefix e j ∧ ‖u‖ = ρ j}) ≤ 0) :
    ∃ u : ℕ → X, (∀ k, fderiv ℝ E (u k) = 0) ∧ Tendsto (E ∘ u) atTop atTop := by
  let b : ℕ → ℝ := fun j ↦ sInf (E '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = γ j})
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hb 1)
  have hstep : ∀ k : ℕ, ∃ v : X, fderiv ℝ E v = 0 ∧ b (j₀ + k) ≤ E v := fun k ↦ by
    let j : ℕ := j₀ + k
    have hbj_pos : 0 < b j := zero_lt_one.trans_le (hj₀ j (Nat.le_add_right j₀ k))
    have hρ_pos : 0 < ρ j := (hradii j).1.trans (hradii j).2
    let V : Submodule ℝ X := fountainPrefix e j
    let Γ := oddBoundaryMapSpace V (ρ j)
    let c : ℝ := sInf (pathSupremum E '' Γ)
    have hbj_le_sup : ∀ g ∈ Γ, b j ≤ pathSupremum E g := fun g hg ↦ by
      obtain ⟨x, hx_tail, hx_norm⟩ := exists_mem_fountainTail_and_norm_eq
        hm.isBiorthogonal hm.isFundamental j (hradii j).1 (hradii j).2 hg
      have h1 : b j ≤ E (g x) := csInf_le (hbdd j) (mem_image_of_mem E ⟨hx_tail, hx_norm⟩)
      have : ProperSpace V := FiniteDimensional.proper ℝ V
      have : CompactSpace (closedBall (0 : V) (ρ j)) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) (ρ j))
      exact h1.trans (le_pathSupremum hE.continuous g x)
    have hΓ_bdd : BddBelow (pathSupremum E '' Γ) :=
      ⟨b j, by rintro _ ⟨g, hg, rfl⟩; exact hbj_le_sup g hg⟩
    have hbj_le_c : b j ≤ c := le_csInf ((nonempty_oddBoundaryMapSpace V (ρ j)).image _)
      (by rintro _ ⟨g, hg, rfl⟩; exact hbj_le_sup g hg)
    have hbdry : ∀ x : closedBall (0 : V) (ρ j), ‖x.1‖ = ρ j → E (x.1 : X) < c := fun x hx ↦ by
      have hmem : (x.1 : X) ∈ {u : X | u ∈ V ∧ ‖u‖ = ρ j} := ⟨x.1.2, hx⟩
      have hle_a : E (x.1 : X) ≤ sSup (E '' {u : X | u ∈ V ∧ ‖u‖ = ρ j}) :=
        le_csSup (bddAbove_image_fountainPrefix_norm_eq hE.continuous e j (ρ j))
          (mem_image_of_mem E hmem)
      exact (hle_a.trans (ha j)).trans_lt (hbj_pos.trans_le hbj_le_c)
    obtain ⟨w, hw⟩ :=
      exists_isCeramiSeqAt_oddBoundaryMapSpace hρ_pos.le hE heven hΓ_bdd hbdry
    obtain ⟨v, hEv, hdfv⟩ := hcer.exists_criticalPoint_of_isCeramiSeqAt hE hw
    exact ⟨v, hdfv, hEv ▸ hbj_le_c⟩
  choose u hu_crit hu_ge using hstep
  refine ⟨u, hu_crit, tendsto_atTop_mono hu_ge ?_⟩
  exact hb.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.le_add_left k j₀)⟩)

/-- **Bartsch--Willem--Liu Cerami Fountain Theorem on Reflexive Separable Infinite-Dimensional
Spaces.**
Let `X` be an infinite-dimensional separable reflexive real normed space, and let `E : X → ℝ` be an
even $C^1$ functional satisfying `HasCeramiCondition E`. If for every Markushevich basis
`(e, eStar)` with norm-dense dual span (`NormedSpace.IsFundamental ℝ eStar`) there exist radii
`γ ρ : ℕ → ℝ` with `0 < γ j < ρ j` satisfying the Fountain tail and prefix energy conditions, then
`E` admits a sequence of critical points `u : ℕ → X` with `E (u k) → +∞` as `k → ∞`. -/
theorem cerami_fountain
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hinf : ¬ Module.Finite ℝ X)
    {E : X → ℝ} (hE : ContDiff ℝ 1 E) (hcer : HasCeramiCondition E)
    (heven : ∀ u, E (-u) = E u)
    (hgeom : ∀ (e : ℕ → X) (eStar : ℕ → StrongDual ℝ X),
      NormedSpace.IsMarkushevichBasis e eStar → NormedSpace.IsFundamental ℝ eStar →
      ∃ γ ρ : ℕ → ℝ, (∀ j, 0 < γ j ∧ γ j < ρ j) ∧
        (∀ j, BddBelow (E '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) ∧
        Tendsto (fun j ↦ sInf (E '' {u : X | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) atTop atTop ∧
        ∀ j, sSup (E '' {u : X | u ∈ fountainPrefix e j ∧ ‖u‖ = ρ j}) ≤ 0) :
    ∃ u : ℕ → X, (∀ k, fderiv ℝ E (u k) = 0) ∧ Tendsto (E ∘ u) atTop atTop := by
  have : CompleteSpace X := completeSpace_of_surjective_inclusionInDoubleDual hrefl
  obtain ⟨e, eStar, hm, hfund_dual⟩ := exists_isMarkushevichBasis_of_reflexive hrefl hinf
  obtain ⟨γ, ρ, hradii, hbdd, hb, ha⟩ := hgeom e eStar hm hfund_dual
  exact cerami_fountain_of_markushevichBasis hm hE hcer heven hradii hbdd hb ha

end CeramiFountainTheorem

/-! ### Part 4: Infinite-dimensional realization on `ℓ²(ℕ, ℝ)` and finite-dimensional sharpness -/

section Witnesses

private theorem hasFDerivAt_hilbert_compact_quartic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : H →L[ℝ] H) (u : H) :
    HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖K x‖ ^ 4)
      (innerSL ℝ u - ‖K u‖ ^ 2 • (innerSL ℝ (K u)).comp K) u := by
  have hnorm_sq : ∀ y : H, HasFDerivAt (fun x : H ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := fun y ↦ by
    refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [two_smul]
  have h1 : HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ u) u := by
    refine ((hnorm_sq u).const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hK_sq : HasFDerivAt (fun x : H ↦ ‖K x‖ ^ 2) ((2 : ℝ) • (innerSL ℝ (K u)).comp K) u :=
    (hnorm_sq (K u)).comp u K.hasFDerivAt
  have h2 : HasFDerivAt (fun x : H ↦ (1 / 4 : ℝ) * ‖K x‖ ^ 4)
      (‖K u‖ ^ 2 • (innerSL ℝ (K u)).comp K) u := by
    have heq : (fun x : H ↦ (1 / 4 : ℝ) * ‖K x‖ ^ 4) =
        fun x : H ↦ (1 / 4 : ℝ) * (‖K x‖ ^ 2) ^ 2 := funext fun x ↦ by ring
    rw [heq]
    have hpow := ((hasDerivAt_pow 2 (‖K u‖ ^ 2)).comp_hasFDerivAt u hK_sq).const_mul (1 / 4 : ℝ)
    refine hpow.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  exact h1.sub h2

private theorem contDiff_hilbert_compact_quartic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : H →L[ℝ] H) :
    ContDiff ℝ 1 (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖K x‖ ^ 4) := by
  have hsq : ContDiff ℝ 1 (fun x : H ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : H ↦ ‖x‖ ^ 2) = fun x : H ↦ inner ℝ x x :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact (contDiff_id.inner ℝ contDiff_id).of_le le_top
  have hK4 : ContDiff ℝ 1 (fun x : H ↦ ‖K x‖ ^ 4) := by
    have heq : (fun x : H ↦ ‖K x‖ ^ 4) = fun x : H ↦ (‖K x‖ ^ 2) ^ 2 := funext fun _ ↦ by ring
    rw [heq]
    exact (hsq.comp K.contDiff).pow 2
  exact (contDiff_const.mul hsq).sub (contDiff_const.mul hK4)

private theorem hasCeramiCondition_hilbert_compact_quartic {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : H →L[ℝ] H} (hK : IsCompactOperator K) :
    HasCeramiCondition (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖K x‖ ^ 4) := by
  let E : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖K x‖ ^ 4
  rw [hasCeramiCondition_iff]
  intro u hu
  obtain ⟨C, hC⟩ := hu.isBounded_range.subset_closedBall 0
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu.tendsto_apply_self 1 one_pos
  let C' : ℝ := max (∑ k ∈ Finset.range N₀, |fderiv ℝ E (u k) (u k)|) 1
  have hpair_bdd : ∀ n : ℕ, |fderiv ℝ E (u n) (u n)| ≤ C' := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · have hle1 : |fderiv ℝ E (u n) (u n)| ≤ 1 := by
        have h := (hN₀ n hn).le
        rwa [Real.dist_eq, sub_zero] at h
      exact hle1.trans (le_max_right _ _)
    · exact (Finset.single_le_sum (f := fun k ↦ |fderiv ℝ E (u k) (u k)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_left _ _)
  let R : ℝ := Real.sqrt (max (4 * C + C') 0)
  have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have hEn : |E (u n)| ≤ C := by
      have h := hC ⟨n, rfl⟩
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    have hfd_self : fderiv ℝ E (u n) (u n) = ‖u n‖ ^ 2 - ‖K (u n)‖ ^ 4 := by
      rw [(hasFDerivAt_hilbert_compact_quartic K (u n)).fderiv]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    have har : (1 / 4 : ℝ) * ‖u n‖ ^ 2 = E (u n) - (1 / 4 : ℝ) * fderiv ℝ E (u n) (u n) := by
      dsimp only [E]; rw [hfd_self]; ring
    have hsq_le : ‖u n‖ ^ 2 ≤ max (4 * C + C') 0 := by
      refine le_trans ?_ (le_max_left _ _)
      linarith [le_abs_self (E (u n)), neg_abs_le (fderiv ℝ E (u n) (u n)), hEn, hpair_bdd n]
    simpa only [Real.sqrt_sq (norm_nonneg (u n))] using Real.sqrt_le_sqrt hsq_le
  obtain ⟨M, hM_comp, hM_sub⟩ :=
    (show IsCompactOperator (K : H →ₗ[ℝ] H) from hK).image_closedBall_subset_compact
      (𝕜₁ := ℝ) (σ₁₂ := RingHom.id ℝ) R
  have hKu_M : ∀ n : ℕ, K (u n) ∈ M := fun n ↦
    hM_sub (mem_image_of_mem _ (by simp [hu_bdd n]))
  obtain ⟨y, _, σ, hσ, hy_lim⟩ := hM_comp.isSeqCompact hKu_M
  let J := InnerProductSpace.toDual ℝ H
  let ψ_lim : StrongDual ℝ H := ‖y‖ ^ 2 • (J y).comp K
  have hsub_lim : Tendsto (fun k ↦ ‖K (u (σ k))‖ ^ 2 • (J (K (u (σ k)))).comp K)
      atTop (𝓝 ψ_lim) := by
    have h1 : Tendsto (fun k ↦ ‖K (u (σ k))‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
      simpa only [Function.comp_def] using ((continuous_norm.tendsto y).comp hy_lim).pow 2
    have h2 : Tendsto (fun k ↦ (J (K (u (σ k)))).comp K) atTop (𝓝 ((J y).comp K)) := by
      have hpre : Continuous (fun f : StrongDual ℝ H ↦ f.comp K) :=
        ContinuousLinearMap.compL ℝ H H ℝ |>.flip K |>.continuous
      simpa only [Function.comp_def] using ((hpre.comp J.continuous).tendsto y).comp hy_lim
    exact h1.smul h2
  have hJ_lim : Tendsto (fun k ↦ J (u (σ k))) atTop (𝓝 ψ_lim) := by
    have hfd_eq : ∀ k : ℕ, J (u (σ k)) =
        fderiv ℝ E (u (σ k)) + ‖K (u (σ k))‖ ^ 2 • (J (K (u (σ k)))).comp K := fun k ↦ by
      rw [(hasFDerivAt_hilbert_compact_quartic K (u (σ k))).fderiv]
      ext w
      simp [J]
    simp_rw [hfd_eq]
    have hfd_sub : Tendsto (fun k ↦ fderiv ℝ E (u (σ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using hu.tendsto_fderiv.comp hσ.tendsto_atTop
    simpa only [zero_add] using hfd_sub.add hsub_lim
  refine ⟨J.symm ψ_lim, σ, hσ, ?_⟩
  have hsymm := (J.symm.continuous.tendsto ψ_lim).comp hJ_lim
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hsymm

private lemma l2Diag_memℓp (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * u n) 2 := by
  refine memℓp_gen ?_
  have hsum_u : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs, sq] using lp.summable_inner (𝕜 := ℝ) u u
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_u
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul]
  have hle1 : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2

private noncomputable def l2DiagLinearMap :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * u n, l2Diag_memℓp u⟩
  map_add' u v := lp.ext (funext fun n ↦ by
    change ((n : ℝ) + 1)⁻¹ * (u n + v n) = ((n : ℝ) + 1)⁻¹ * u n + ((n : ℝ) + 1)⁻¹ * v n
    ring)
  map_smul' c u := lp.ext (funext fun n ↦ by
    change ((n : ℝ) + 1)⁻¹ * (c * u n) = c * (((n : ℝ) + 1)⁻¹ * u n)
    ring)

private noncomputable def l2DiagCompactOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  l2DiagLinearMap.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h1 := lp.norm_rpow_eq_tsum hp2 (l2DiagLinearMap u)
    have h2 := lp.norm_rpow_eq_tsum hp2 u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    have hsum_ku : Summable (fun n : ℕ ↦ ‖(l2DiagLinearMap u) n‖ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, sq] using
        lp.summable_inner (𝕜 := ℝ) (l2DiagLinearMap u) (l2DiagLinearMap u)
    have hsum_u : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, sq] using lp.summable_inner (𝕜 := ℝ) u u
    refine hsum_ku.tsum_le_tsum (fun n ↦ ?_) hsum_u
    change ‖((n : ℝ) + 1)⁻¹ * u n‖ ^ 2 ≤ ‖u n‖ ^ 2
    rw [norm_mul]
    have hle1 : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2

private lemma l2DiagCompactOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (l2DiagCompactOp u : ℕ → ℝ) n = ((n : ℝ) + 1)⁻¹ * u n := by
  change (l2DiagLinearMap.mkContinuous 1 _ u : ℕ → ℝ) n = _
  rw [LinearMap.mkContinuous_apply]
  rfl

private theorem injective_l2DiagCompactOp : Injective l2DiagCompactOp := by
  intro u v huv
  ext n
  have hn := congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (w : ℕ → ℝ) n) huv
  rw [l2DiagCompactOp_apply, l2DiagCompactOp_apply] at hn
  exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn

private def l2CoordCLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ where
  toFun u := u k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (lp.lipschitzWith_one_eval 2 k).continuous

private noncomputable def l2TruncRes (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin N ↦ l2CoordCLM i.1

private noncomputable def l2TruncEmbLin (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun w := ∑ i : Fin N, (((i.1 : ℝ) + 1)⁻¹ * w i) • lp.single 2 i.1 (1 : ℝ)
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul]
    congr 1
    ring

private noncomputable def l2TruncOp (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (l2TruncEmbLin N).toContinuousLinearMap.comp (l2TruncRes N)

private lemma l2TruncOp_apply (N : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (l2TruncOp N u : ℕ → ℝ) n = if n < N then ((n : ℝ) + 1)⁻¹ * u n else 0 := by
  have hsum : ∀ s : Finset (Fin N),
      (∑ i ∈ s, (((i.1 : ℝ) + 1)⁻¹ * u i.1) • lp.single 2 i.1 (1 : ℝ) :
        lp (fun _ : ℕ ↦ ℝ) 2) n =
        ∑ i ∈ s, if i.1 = n then ((n : ℝ) + 1)⁻¹ * u n else 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      by_cases han : a.1 = n
      · rw [han]; simp
      · simp [han, lp.single_apply]
  change (∑ i : Fin N, (((i.1 : ℝ) + 1)⁻¹ * u i.1) • lp.single 2 i.1 (1 : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2) n = _
  rw [hsum Finset.univ]
  by_cases hn : n < N
  · have hite : (∑ i : Fin N, if i.1 = n then ((n : ℝ) + 1)⁻¹ * u n else 0) =
        ∑ i : Fin N, if i = ⟨n, hn⟩ then ((n : ℝ) + 1)⁻¹ * u n else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.ext_iff]
    simp [hn, hite]
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.1 ≠ n := fun heq ↦ hn (heq ▸ i.2)
    simp [hne]

private theorem isCompactOperator_l2DiagCompactOp : IsCompactOperator l2DiagCompactOp := by
  have hKN_comp : ∀ N : ℕ, IsCompactOperator (l2TruncOp N) := fun N ↦
    (isCompactOperator_of_locallyCompactSpace_dom (l2TruncRes N)).clm_comp
      (l2TruncEmbLin N).toContinuousLinearMap
  have hnorm_diff : ∀ N : ℕ, ‖l2DiagCompactOp - l2TruncOp N‖ ≤ ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hdiff := lp.norm_rpow_eq_tsum hp2 ((l2DiagCompactOp - l2TruncOp N) u)
    have hu_tsum := lp.norm_rpow_eq_tsum hp2 u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hdiff hu_tsum
    have hpt : ∀ n : ℕ, ‖((l2DiagCompactOp - l2TruncOp N) u) n‖ ^ 2 ≤
        (((N : ℝ) + 1)⁻¹ * ‖u n‖) ^ 2 := fun n ↦ by
      have hval : ((l2DiagCompactOp - l2TruncOp N) u : ℕ → ℝ) n =
          if n < N then 0 else ((n : ℝ) + 1)⁻¹ * u n := by
        rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, l2DiagCompactOp_apply, l2TruncOp_apply N u n]
        split_ifs <;> ring
      rw [hval]
      split_ifs with hn
      · rw [norm_zero, zero_pow two_ne_zero]
        positivity
      · have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (not_lt.mp hn) 1)
        rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hinv_le 2) (sq_nonneg _)
    have hsum_d : Summable (fun n : ℕ ↦ ‖((l2DiagCompactOp - l2TruncOp N) u) n‖ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, sq] using
        lp.summable_inner (𝕜 := ℝ) ((l2DiagCompactOp - l2TruncOp N) u)
          ((l2DiagCompactOp - l2TruncOp N) u)
    have hsum_u : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, sq] using lp.summable_inner (𝕜 := ℝ) u u
    have hsq_le : ‖(l2DiagCompactOp - l2TruncOp N) u‖ ^ 2 ≤ (((N : ℝ) + 1)⁻¹ * ‖u‖) ^ 2 := by
      rw [hdiff, mul_pow, hu_tsum, ← tsum_mul_left]
      exact hsum_d.tsum_le_tsum (fun n ↦ by simpa only [mul_pow] using hpt n)
        (hsum_u.mul_left _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  have htend : Tendsto l2TruncOp atTop (𝓝 l2DiagCompactOp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) fun N ↦ by rw [norm_sub_rev]; exact hnorm_diff N
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hKN_comp)

/-- **Infinite-Dimensional Realization of `cerami_fountain` on `ℓ²(ℕ, ℝ)`.**
On `H = lp (fun _ : ℕ ↦ ℝ) 2`, there exists an even $C^1$ superquadratic functional `E : H → ℝ`
satisfying `HasCeramiCondition E` together with ALL hypotheses of
`PaperLib.CalculusOfVariations.cerami_fountain` along every Markushevich basis `(e, eStar)`,
yielding a sequence of critical points `u : ℕ → H` with `E (u k) → +∞`. -/
theorem exists_cerami_fountain_witness_l2_nat :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ E : H → ℝ, ContDiff ℝ 1 E ∧ HasCeramiCondition E ∧ (∀ u, E (-u) = E u) ∧
      (∀ (e : ℕ → H) (eStar : ℕ → StrongDual ℝ H),
        NormedSpace.IsMarkushevichBasis e eStar → NormedSpace.IsFundamental ℝ eStar →
        ∃ γ ρ : ℕ → ℝ, (∀ j, 0 < γ j ∧ γ j < ρ j) ∧
          (∀ j, BddBelow (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) ∧
          Tendsto (fun j ↦ sInf (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) atTop atTop ∧
          ∀ j, sSup (E '' {u : H | u ∈ fountainPrefix e j ∧ ‖u‖ = ρ j}) ≤ 0) ∧
      ∃ u : ℕ → H, (∀ k, fderiv ℝ E (u k) = 0) ∧ Tendsto (E ∘ u) atTop atTop := by
  intro H
  obtain ⟨hsep, hrefl, hinf, _⟩ := exists_isMarkushevichBasis_l2_nat
  have : SeparableSpace H := hsep
  let K : H →L[ℝ] H := l2DiagCompactOp
  let E : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖K u‖ ^ 4
  have hE_c1 : ContDiff ℝ 1 E := contDiff_hilbert_compact_quartic K
  have hE_cer : HasCeramiCondition E :=
    hasCeramiCondition_hilbert_compact_quartic isCompactOperator_l2DiagCompactOp
  have hE_even : ∀ u : H, E (-u) = E u := fun u ↦ by
    dsimp only [E]
    rw [map_neg, norm_neg, norm_neg]
  have hgeom : ∀ (e : ℕ → H) (eStar : ℕ → StrongDual ℝ H),
      NormedSpace.IsMarkushevichBasis e eStar → NormedSpace.IsFundamental ℝ eStar →
      ∃ γ ρ : ℕ → ℝ, (∀ j, 0 < γ j ∧ γ j < ρ j) ∧
        (∀ j, BddBelow (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) ∧
        Tendsto (fun j ↦ sInf (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j})) atTop atTop ∧
        ∀ j, sSup (E '' {u : H | u ∈ fountainPrefix e j ∧ ‖u‖ = ρ j}) ≤ 0 := by
    intro e eStar hm _
    obtain ⟨hβ_nn, hβ_bound, hβ_lim⟩ :=
      tendsto_sSup_norm_compactOperator_fountainTail hrefl hm isCompactOperator_l2DiagCompactOp
    let β : ℕ → ℝ := fun j ↦ sSup ((fun u ↦ ‖K u‖) '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = 1})
    let γ : ℕ → ℝ := fun j ↦ (β j + ((j : ℝ) + 1)⁻¹)⁻¹
    have hγ_pos : ∀ j : ℕ, 0 < γ j := fun j ↦ inv_pos.mpr (add_pos_of_nonneg_of_pos (hβ_nn j)
      (inv_pos.mpr (by positivity)))
    have hρ_ex : ∀ j : ℕ, ∃ r : ℝ, γ j < r ∧
        sSup (E '' {u : H | u ∈ fountainPrefix e j ∧ ‖u‖ = r}) ≤ 0 := fun j ↦ by
      let V : Submodule ℝ H := fountainPrefix e j
      have : ProperSpace V := FiniteDimensional.proper ℝ V
      have hpos_ej : 0 < ‖e j‖ := hm.isBiorthogonal.norm_pos_left j
      let x₀ : V := ⟨‖e j‖⁻¹ • e j,
        V.smul_mem _ (fountainLine_le_fountainPrefix le_rfl (self_mem_fountainLine e j))⟩
      have hx₀_sph : x₀ ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm]
        change ‖‖e j‖⁻¹ • e j‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos_ej.ne']
      obtain ⟨x_min, hx_mem, hx_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨x₀, hx₀_sph⟩
        (continuous_norm.comp (K.continuous.comp continuous_subtype_val)).continuousOn
      have hxm_ne : (x_min : H) ≠ 0 := fun h0 ↦ by
        have h1 : ‖x_min‖ = 1 := mem_sphere_zero_iff_norm.mp hx_mem
        have h0' : ‖(x_min : H)‖ = 0 := by simp [h0]
        exact one_ne_zero (h1.symm.trans h0')
      have hKxm_pos : 0 < ‖K (x_min : H)‖ :=
        norm_pos_iff.mpr fun hK0 ↦ hxm_ne (injective_l2DiagCompactOp (hK0.trans (map_zero K).symm))
      let mj : ℝ := ‖K (x_min : H)‖
      let r : ℝ := max (γ j + 1) (2 / mj ^ 2)
      have hr_gt : γ j < r := (lt_add_one (γ j)).trans_le (le_max_left _ _)
      have hr_pos : 0 < r := (hγ_pos j).trans hr_gt
      have hne_sph : {u : H | u ∈ V ∧ ‖u‖ = r}.Nonempty :=
        ⟨r • (x₀ : H), V.smul_mem _ x₀.2, by
          have hx₀_n : ‖(x₀ : H)‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_sph
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hx₀_n, mul_one]⟩
      refine ⟨r, hr_gt, csSup_le (hne_sph.image E) ?_⟩
      rintro _ ⟨u, ⟨huV, hun⟩, rfl⟩
      let x_unit : V := ⟨r⁻¹ • u, V.smul_mem _ huV⟩
      have hxu_sph : x_unit ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm]
        change ‖r⁻¹ • u‖ = 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, hun, inv_mul_cancel₀ hr_pos.ne']
      have hmj_le : mj ≤ ‖K (x_unit : H)‖ := isMinOn_iff.mp hx_min x_unit hxu_sph
      have hKu_ge : mj * r ≤ ‖K u‖ := by
        have h1 : ‖K (x_unit : H)‖ = r⁻¹ * ‖K u‖ := by
          change ‖K (r⁻¹ • u)‖ = _
          rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le]
        rw [h1, le_inv_mul_iff₀ hr_pos, mul_comm] at hmj_le
        exact hmj_le
      have hKu4 : (mj * r) ^ 4 ≤ ‖K u‖ ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hKxm_pos.le hr_pos.le) hKu_ge 4
      have hr_ge : 2 / mj ^ 2 ≤ r := le_max_right _ _
      have hmr2 : 2 ≤ mj ^ 2 * r := by
        have h := (div_le_iff₀ (sq_pos_of_pos hKxm_pos)).mp hr_ge
        linarith
      have hmr4 : 4 * r ^ 2 ≤ (mj * r) ^ 4 := by
        have hsq : 4 ≤ (mj ^ 2 * r) ^ 2 := by nlinarith
        nlinarith [sq_nonneg r]
      dsimp only [E]
      rw [hun]
      linarith [sq_nonneg r]
    choose ρ hγρ ha using hρ_ex
    have htail_lb : ∀ j : ℕ, ∀ u ∈ fountainTail e j, ‖u‖ = γ j →
        (1 / 2 : ℝ) * (γ j) ^ 2 - 1 / 4 ≤ E u := fun j u hu_tail hun ↦ by
      have hKu_le : ‖K u‖ ≤ 1 := by
        calc ‖K u‖ ≤ β j * ‖u‖ := hβ_bound j u hu_tail
          _ = β j * (β j + ((j : ℝ) + 1)⁻¹)⁻¹ := by rw [hun]
          _ ≤ (β j + ((j : ℝ) + 1)⁻¹) * (β j + ((j : ℝ) + 1)⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hγ_pos j).le
          _ = 1 := mul_inv_cancel₀ (inv_pos.mp (hγ_pos j)).ne'
      have hKu4 : ‖K u‖ ^ 4 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg (K u)) hKu_le 4
      dsimp only [E]
      rw [hun]
      linarith
    have hbdd : ∀ j : ℕ, BddBelow (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j}) := fun j ↦
      ⟨(1 / 2 : ℝ) * (γ j) ^ 2 - 1 / 4, by
        rintro _ ⟨u, ⟨hu_tail, hun⟩, rfl⟩
        exact htail_lb j u hu_tail hun⟩
    have hb_ge : ∀ j : ℕ, (1 / 2 : ℝ) * (γ j) ^ 2 - 1 / 4 ≤
        sInf (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j}) := fun j ↦
      le_csInf ((nonempty_fountainTail_norm_eq hm.isBiorthogonal j (hγ_pos j).le).image E)
        (by rintro _ ⟨u, ⟨hu_tail, hun⟩, rfl⟩; exact htail_lb j u hu_tail hun)
    have hγ_top : Tendsto γ atTop atTop := by
      have hden_zero : Tendsto (fun j : ℕ ↦ β j + ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0))
        simpa only [add_zero] using hβ_lim.add hinv
      have hden_pos : ∀ᶠ j : ℕ in atTop, 0 < β j + ((j : ℝ) + 1)⁻¹ :=
        Eventually.of_forall fun j ↦ add_pos_of_nonneg_of_pos (hβ_nn j) (by positivity)
      exact Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ hden_zero hden_pos)
    have hb_top : Tendsto (fun j ↦ sInf (E '' {u : H | u ∈ fountainTail e j ∧ ‖u‖ = γ j}))
        atTop atTop := by
      refine tendsto_atTop_mono hb_ge ?_
      exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hγ_top).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    exact ⟨γ, ρ, fun j ↦ ⟨hγ_pos j, hγρ j⟩, hbdd, hb_top, ha⟩
  exact ⟨E, hE_c1, hE_cer, hE_even, hgeom, cerami_fountain hrefl hinf hE_c1 hE_cer hE_even hgeom⟩

/-- **Finite-Dimensional Sharpness Counterexample (`¬ Module.Finite ℝ X` is necessary).**
On the finite-dimensional separable reflexive space `ℝ` (`Module.Finite ℝ ℝ`), the even $C^1$
quartic functional `E(x) = x ^ 2 / 2 - x ^ 4 / 4` satisfies `HasCeramiCondition E`, is
strictly positive on `{|x| = 1}`, and is nonpositive on `{|x| = 2}`, yet every critical point `x`
satisfies `E x ≤ 1 / 4` so `E` admits no sequence of critical points with `E (u k) → +∞`. -/
theorem not_exists_unbounded_critical_values_even_cerami_real :
    ∃ E : ℝ → ℝ, Module.Finite ℝ ℝ ∧ ContDiff ℝ 1 E ∧ HasCeramiCondition E ∧
      (∀ x, E (-x) = E x) ∧ (∀ x : ℝ, ‖x‖ = 1 → 0 < E x) ∧ (∀ x : ℝ, ‖x‖ = 2 → E x ≤ 0) ∧
      ¬ ∃ u : ℕ → ℝ, (∀ k, fderiv ℝ E (u k) = 0) ∧ Tendsto (E ∘ u) atTop atTop := by
  let E : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x ^ 4 / 4
  have hE_c1 : ContDiff ℝ 1 E :=
    ((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 4)
  have hE_cer : HasCeramiCondition E := by
    rw [hasCeramiCondition_iff]
    intro u hu
    obtain ⟨C, hC⟩ := hu.isBounded_range.subset_closedBall 0
    have hbdd_u : ∀ n : ℕ, ‖u n‖ ≤ max 2 (Real.sqrt (max (8 * C) 0)) := fun n ↦ by
      by_cases h2 : ‖u n‖ ≤ 2
      · exact h2.trans (le_max_left _ _)
      · push Not at h2
        have hEn : |E (u n)| ≤ C := by
          have h := hC ⟨n, rfl⟩; rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
        have hsq4 : 4 ≤ (u n) ^ 2 := by rw [Real.norm_eq_abs] at h2; nlinarith [sq_abs (u n)]
        have hge : (1 / 8 : ℝ) * (u n) ^ 2 ≤ |E (u n)| := by
          have hneg : E (u n) ≤ -(1 / 8 : ℝ) * (u n) ^ 2 := by dsimp only [E]; nlinarith
          linarith [neg_le_abs (E (u n))]
        have hsq_le : ‖u n‖ ^ 2 ≤ max (8 * C) 0 := by
          rw [Real.norm_eq_abs, sq_abs]
          exact (by linarith : (u n) ^ 2 ≤ 8 * C).trans (le_max_left _ _)
        exact ((Real.sqrt_sq (norm_nonneg (u n))) ▸ Real.sqrt_le_sqrt hsq_le).trans
          (le_max_right _ _)
    let R := max 2 (Real.sqrt (max (8 * C) 0))
    have hu_cb : ∀ n : ℕ, u n ∈ closedBall (0 : ℝ) R := fun n ↦ by
      rw [mem_closedBall_zero_iff]; exact hbdd_u n
    obtain ⟨v, _, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : ℝ) R).isSeqCompact hu_cb
    exact ⟨v, σ, hσ, hlim⟩
  refine ⟨E, inferInstance, hE_c1, hE_cer, fun x ↦ by dsimp only [E]; ring,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs] at hx; have : x ^ 2 = 1 := by nlinarith [sq_abs x]
    dsimp only [E]; nlinarith
  · rw [Real.norm_eq_abs] at hx; have : x ^ 2 = 4 := by nlinarith [sq_abs x]
    dsimp only [E]; nlinarith
  · rintro ⟨u, _, htop⟩
    have hub : ∀ x : ℝ, E x ≤ 1 / 4 := fun x ↦ by dsimp only [E]; nlinarith [sq_nonneg (x ^ 2 - 1)]
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop 1).exists
    have hk' : 1 ≤ E (u k) := hk
    linarith [hub (u k)]
end Witnesses
end PaperLib.CalculusOfVariations
