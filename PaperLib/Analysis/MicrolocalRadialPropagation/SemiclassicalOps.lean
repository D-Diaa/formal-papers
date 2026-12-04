module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalInner

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

/-!
# Integration by Parts, Formal Adjoints, and the Semiclassical $\mathrm{b}$-Operator Algebra

This module proves integration by parts for smooth $\mathrm{b}$-vector fields relative to
`AdaptedAtlas.bInner`, constructs the conjugate-linear formal adjoint `AdaptedAtlas.opFormalAdjoint`
and `AdaptedAtlas.formalAdjoint`, and defines the order-filtered semiclassical $\mathrm{b}$-operator
algebra `psiBhOp` with canonical coefficient extraction `psiBhCoeff` and all algebraic closure
axioms (identity, monotonicity, composition, formal adjoint, multipliers, semiclassical
$\mathrm{b}$-vector fields, and $O(h)$ commutator drop).

## Main declarations

- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bWeightChiSq`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.divTerm`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.divB`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bInner_bVectorFieldOnVanishing`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.IsFormalAdjoint`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.opFormalAdjoint`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.formalAdjoint`.
- `Microlocal.SemiclassicalAnalysis.psiBhOp`,
  `Microlocal.SemiclassicalAnalysis.psiBhCoeff`,
  and all operator algebra closure theorems.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory Finset
open scoped Manifold ContDiff SchwartzMap LineDeriv Polynomial

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

namespace AdaptedAtlas

/-! ### Section 1: Integration by Parts and Formal Adjoint Construction -/

section FormalAdjoint

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Smooth global product $\chi_i^2 W_i$ supported in $\mathrm{tsupport}(\chi_i) \subseteq W_i$. -/
def bWeightChiSq (i : Fin A.card) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ Set.indicator (A.chartOpen i) (fun y ↦ (A.chi i y) ^ 2 * A.bWeight i y) x, by
    refine contMDiff_of_open_cover_two (A.isOpen_chartOpen i)
      (isClosed_tsupport (A.chi i)).isOpen_compl
      (fun x ↦ by
        by_cases hx : x ∈ A.chartOpen i
        · exact Or.inl hx
        · exact Or.inr fun hmem ↦ hx (A.tsupport_chi_subset i hmem)) ?_ ?_
    · refine (((A.chi i).contMDiff.contMDiffOn.pow 2).mul (A.bWeight_contMDiffOn i)).congr
        fun y hy ↦ Set.indicator_of_mem hy (fun z ↦ (A.chi i z) ^ 2 * A.bWeight i z)
    · refine (contMDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
      by_cases hyi : y ∈ A.chartOpen i
      · rw [Set.indicator_of_mem hyi, image_eq_zero_of_notMem_tsupport hy, sq, zero_mul, zero_mul]
      · exact Set.indicator_of_notMem hyi (fun z ↦ (A.chi i z) ^ 2 * A.bWeight i z)⟩

omit [T2Space X] [CompactSpace X] in
/-- On `A.chartOpen i`, `A.bWeightChiSq i` evaluates to `(A.chi i x) ^ 2 * A.bWeight i x`. -/
lemma bWeightChiSq_apply_of_mem {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) :
    A.bWeightChiSq i x = (A.chi i x) ^ 2 * A.bWeight i x := by
  unfold bWeightChiSq
  exact Set.indicator_of_mem hx (fun y ↦ (A.chi i y) ^ 2 * A.bWeight i y)

omit [T2Space X] [CompactSpace X] in
/-- `A.bWeightChiSq i` vanishes outside `tsupport (A.chi i)`. -/
lemma bWeightChiSq_eq_zero_of_notMem_tsupport {i : Fin A.card} {x : X}
    (hx : x ∉ tsupport (A.chi i)) : A.bWeightChiSq i x = 0 := by
  by_cases hxi : x ∈ A.chartOpen i
  · rw [A.bWeightChiSq_apply_of_mem hxi, image_eq_zero_of_notMem_tsupport hx, sq, zero_mul,
      zero_mul]
  · unfold bWeightChiSq
    exact Set.indicator_of_notMem hxi (fun y ↦ (A.chi i y) ^ 2 * A.bWeight i y)

omit [T2Space X] [CompactSpace X] in
/-- The topological support of `A.bWeightChiSq i` is contained in `tsupport (A.chi i)`. -/
lemma tsupport_bWeightChiSq_subset (i : Fin A.card) :
    tsupport (A.bWeightChiSq i) ⊆ tsupport (A.chi i) :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot
    exact hx (A.bWeightChiSq_eq_zero_of_notMem_tsupport hnot)) (isClosed_tsupport (A.chi i))

omit [T2Space X] [CompactSpace X] in
private lemma fderivWithin_bWeightChiSq_mul_eq_zero
    {i : Fin A.card} (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {y : X} (hyi : y ∈ A.chartOpen i) (hy : y ∉ tsupport (A.chi i)) (a : Fin (n + 1)) :
    fderivWithin ℝ (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) * f) ((A.extChart i).symm z))
      (A.box i) (A.extChart i y) (EuclideanSpace.single a (1 : ℝ)) = 0 := by
  have hpre : (A.extChart i).symm ⁻¹' (tsupport (A.chi i))ᶜ ∈ 𝓝 (A.extChart i y) := by
    refine (continuousAt_extChartAt_symm' hyi.1).preimage_mem_nhds ?_
    rw [(extChartAt (𝓡∂ (n + 1)) (A.center i)).left_inv hyi.1]
    exact (isClosed_tsupport (A.chi i)).isOpen_compl.mem_nhds hy
  have hev : (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) * f) ((A.extChart i).symm z))
      =ᶠ[𝓝[A.box i] (A.extChart i y)] fun _ ↦ (0 : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds hpre] with z hz
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply]
    rw [A.bWeightChiSq_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
  have hfd_eq : fderivWithin ℝ
      (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) * f) ((A.extChart i).symm z))
      (A.box i) (A.extChart i y) =
      fderivWithin ℝ (fun _ ↦ (0 : ℂ)) (A.box i) (A.extChart i y) :=
    hev.fderivWithin_eq (by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply]
      rw [(A.extChart i).left_inv hyi.1, A.bWeightChiSq_eq_zero_of_notMem_tsupport hy,
        Complex.ofReal_zero, zero_mul])
  rw [hfd_eq, (hasFDerivWithinAt_const (0 : ℂ) (A.extChart i y) (A.box i)).fderivWithin
    (A.uniqueDiffOn_box i _ hyi.2), zero_apply]

/-- Local smooth $\mathrm{b}$-divergence contribution of `V` on chart `i`
relative to `A.bWeight`. -/
def divTerm
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) (i : Fin A.card) : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let W := conjDeriv V
  let hW := isBVectorField_conjDeriv hV
  let g : Fin (n + 1) → C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun a ↦ ContMDiffMap.ofReal (A.bWeightChiSq i) * A.bCoeff W hW i a
  ⟨fun x ↦ Set.indicator (A.chartOpen i) (fun y ↦
    ((A.bWeight i y : ℝ) : ℂ)⁻¹ *
      ∑ a : Fin (n + 1), (A.bScale i (A.extChart i y) a : ℂ) *
        fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
          (EuclideanSpace.single a (1 : ℝ))) x, by
    refine contMDiff_of_open_cover_two (A.isOpen_chartOpen i)
      (isClosed_tsupport (A.chi i)).isOpen_compl
      (fun x ↦ by
        by_cases hx : x ∈ A.chartOpen i
        · exact Or.inl hx
        · exact Or.inr fun hmem ↦ hx (A.tsupport_chi_subset i hmem)) ?_ ?_
    · have hinv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
          (fun y ↦ ((A.bWeight i y : ℝ) : ℂ)⁻¹) (A.chartOpen i) := by
        have hreal : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
            (fun y ↦ (A.bWeight i y)⁻¹) (A.chartOpen i) := fun y hy ↦
          (contDiffAt_id.inv (A.bWeight_pos hy).ne').contMDiffAt.comp_contMDiffWithinAt y
            (A.bWeight_contMDiffOn i y hy)
        exact (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hreal).congr
          fun y _ ↦ (Complex.ofReal_inv (A.bWeight i y)).symm
      have hsum : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ (fun y ↦
          ∑ a : Fin (n + 1), (A.bScale i (A.extChart i y) a : ℂ) *
            fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
              (EuclideanSpace.single a (1 : ℝ))) (A.chartOpen i) := by
        refine contMDiffOn_finset_sum fun a _ ↦ ?_
        have hsc : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
            (fun y ↦ (A.bScale i (A.extChart i y) a : ℂ)) (A.chartOpen i) := by
          have h1 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
              (fun y ↦ A.bScale i (A.extChart i y) a) (A.chartOpen i) := by
            cases hi : A.isBdy i
            · exact contMDiffOn_const.congr fun y _ ↦ A.bScale_of_not_isBdy hi _ a
            · refine Fin.cases ?_ (fun b ↦ ?_) a
              · refine ((EuclideanSpace.proj (0 : Fin (n + 1))).contDiff.contMDiff.comp_contMDiffOn
                  ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center i)).mono
                    (fun y hy ↦ (A.extChart_source_eq i).symm ▸
                      A.chartOpen_subset_source i hy))).congr fun y _ ↦ ?_
                exact A.bScale_zero_of_isBdy hi _
              · exact contMDiffOn_const.congr fun y _ ↦ A.bScale_succ i _ b
          exact Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn h1
        have hfd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
            (fun y ↦ fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i)
              (A.extChart i y) (EuclideanSpace.single a (1 : ℝ))) (A.chartOpen i) := by
          have hg_cd : ContDiffOn ℝ ∞ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i) :=
            ((g a).contMDiff.comp_contMDiffOn
              ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
          have hfd_box : ContDiffOn ℝ ∞
              (fun z ↦ fderivWithin ℝ (fun w ↦ g a ((A.extChart i).symm w)) (A.box i) z
                (EuclideanSpace.single a (1 : ℝ))) (A.box i) :=
            (ContinuousLinearMap.apply ℝ ℂ
              (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn
              (hg_cd.fderivWithin (A.uniqueDiffOn_box i) (by simp))
          intro y hy
          have hext := (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center i)
            (x' := y) ((A.extChart_source_eq i).symm ▸ hy.1)).contMDiffWithinAt (s := A.chartOpen i)
          exact (hfd_box.contMDiffOn _ hy.2).comp y hext fun _ hz ↦ hz.2
        exact hsc.mul hfd
      refine (hinv.mul hsum).congr fun y hy ↦ ?_
      exact Set.indicator_of_mem hy (fun y ↦ ((A.bWeight i y : ℝ) : ℂ)⁻¹ *
        ∑ a : Fin (n + 1), (A.bScale i (A.extChart i y) a : ℂ) *
          fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
            (EuclideanSpace.single a (1 : ℝ)))
    · refine (contMDiffOn_const (c := (0 : ℂ))).congr fun y hy ↦ ?_
      by_cases hyi : y ∈ A.chartOpen i
      · rw [Set.indicator_of_mem hyi]
        have hzero_sum : ∀ a : Fin (n + 1),
            fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i) (A.extChart i y)
              (EuclideanSpace.single a (1 : ℝ)) = 0 := fun a ↦
          A.fderivWithin_bWeightChiSq_mul_eq_zero (A.bCoeff W hW i a) hyi hy a
        simp [hzero_sum]
      · exact Set.indicator_of_notMem hyi _⟩

omit [T2Space X] [CompactSpace X] in
/-- Explicit local coordinate formula for `A.divTerm V hV i` on `A.chartOpen i`. -/
lemma divTerm_apply_of_mem
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) :
    A.divTerm V hV i x = ((A.bWeight i x : ℝ) : ℂ)⁻¹ *
      ∑ a : Fin (n + 1), (A.bScale i (A.extChart i x) a : ℂ) *
        fderivWithin ℝ (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) *
          A.bCoeff (conjDeriv V) (isBVectorField_conjDeriv hV) i a) ((A.extChart i).symm z))
          (A.box i) (A.extChart i x) (EuclideanSpace.single a (1 : ℝ)) := by
  unfold divTerm
  exact Set.indicator_of_mem hx (fun y ↦ ((A.bWeight i y : ℝ) : ℂ)⁻¹ *
    ∑ a : Fin (n + 1), (A.bScale i (A.extChart i y) a : ℂ) *
      fderivWithin ℝ (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) *
        A.bCoeff (conjDeriv V) (isBVectorField_conjDeriv hV) i a) ((A.extChart i).symm z))
        (A.box i) (A.extChart i y) (EuclideanSpace.single a (1 : ℝ)))

omit [T2Space X] [CompactSpace X] in
/-- `A.divTerm V hV i` vanishes outside `A.chartOpen i`. -/
lemma divTerm_eq_zero_of_notMem
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {i : Fin A.card} {x : X} (hx : x ∉ A.chartOpen i) :
    A.divTerm V hV i x = 0 := by
  unfold divTerm
  exact Set.indicator_of_notMem hx (fun y ↦ ((A.bWeight i y : ℝ) : ℂ)⁻¹ *
    ∑ a : Fin (n + 1), (A.bScale i (A.extChart i y) a : ℂ) *
      fderivWithin ℝ (fun z ↦ (ContMDiffMap.ofReal (A.bWeightChiSq i) *
        A.bCoeff (conjDeriv V) (isBVectorField_conjDeriv hV) i a) ((A.extChart i).symm z))
        (A.box i) (A.extChart i y) (EuclideanSpace.single a (1 : ℝ)))

omit [T2Space X] [CompactSpace X] in
/-- `A.divTerm V hV i` vanishes outside `tsupport (A.chi i)`. -/
lemma divTerm_eq_zero_of_notMem_tsupport
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {i : Fin A.card} {x : X} (hx : x ∉ tsupport (A.chi i)) :
    A.divTerm V hV i x = 0 := by
  by_cases hxi : x ∈ A.chartOpen i
  · rw [A.divTerm_apply_of_mem hV hxi]
    simp_rw [A.fderivWithin_bWeightChiSq_mul_eq_zero _ hxi hx]
    simp
  · exact A.divTerm_eq_zero_of_notMem hV hxi

/-- Global $\mathrm{b}$-divergence $\mathrm{div}_{\mathrm{b}}(V) \in C^\infty(X; \mathbb{C})$
appearing in the formal adjoint $V^* = -\overline{V} - \mathrm{div}_{\mathrm{b}}(V)$. -/
def divB
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ∑ i : Fin A.card, A.divTerm V hV i

omit [T2Space X] [CompactSpace X] in
private lemma differentiableAt_comp_chartPt (i : Fin A.card)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartDom i) :
    DifferentiableAt ℝ (fun s ↦ f (A.chartPt i s)) t := by
  have hcd : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
    (f.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
  have hnhds : A.box i ∈ 𝓝 (A.chartMap i t) := by
    have h1 := A.box_mem_nhds_of_isInteriorPoint (A.chartPt_mem_chartOpen ht)
      (A.chartPt_isInteriorPoint ht)
    rwa [A.extChart_chartPt ht] at h1
  have hcomp := ((hcd.differentiableOn (by simp) _ ((A.mem_chartDom_iff i).mp ht)).differentiableAt
    hnhds).comp t ((A.contDiff_chartMap i).differentiable (by simp) t)
  convert hcomp using 1
  funext s
  simp only [Function.comp_apply, A.chartPt_eq i s]

/-- Integration by parts on $\dot{C}^\infty(X; \mathbb{C})$: every smooth $\mathrm{b}$-vector
field $V$ has formal adjoint $-\overline{V} - M_{\mathrm{div}_{\mathrm{b}}(V)}$. -/
theorem bInner_bVectorFieldOnVanishing
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) (u v : vanishingToInfiniteOrder ρ) :
    A.bInner (bVectorFieldOnVanishing ρ V hV u) v =
      A.bInner u ((-bVectorFieldOnVanishing ρ (conjDeriv V) (isBVectorField_conjDeriv hV) -
        mulOnVanishing ρ (A.divB V hV)) v) := by
  let W := conjDeriv V
  let hW := isBVectorField_conjDeriv hV
  have hintL : ∀ i j : Fin A.card,
      Integrable (A.chartExt j (fun x ↦
        ((A.chi j x : ℂ) ^ 2) * (((A.chi i x : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 x) * v.1 x))))
        volume := fun i j ↦ by
    let f1 := A.chiPullback j (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi i) ^ 2)
      (bVectorFieldOnVanishing ρ V hV u))
    refine (integrable_conj_mul_of_schwartz f1 (A.chiPullback j v)).congr (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ A.chartDom j
    · simp only [f1, A.chiPullback_apply, A.chartExt_apply_of_mem _ ht, mulOnVanishing_apply,
        bVectorFieldOnVanishing_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
        ContMDiffMap.ofReal_apply, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow,
        Complex.conj_ofReal]
      ring
    · simp [f1, ht]
  have hintR : ∀ i j : Fin A.card,
      Integrable (A.chartExt j (fun x ↦
        ((A.chi j x : ℂ) ^ 2) * (starRingEnd ℂ (u.1 x) *
          (-((A.chi i x : ℂ) ^ 2) * W v.1 x - A.divTerm V hV i x * v.1 x)))) volume :=
    fun i j ↦ by
      let wv : vanishingToInfiniteOrder ρ :=
        -(mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi i) ^ 2)
          (bVectorFieldOnVanishing ρ W hW v)) - mulOnVanishing ρ (A.divTerm V hV i) v
      refine (integrable_conj_mul_of_schwartz (A.chiPullback j u) (A.chiPullback j wv)).congr
        (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ A.chartDom j
      · simp only [wv, A.chiPullback_apply, A.chartExt_apply_of_mem _ ht, Submodule.coe_sub,
          Submodule.coe_neg, mulOnVanishing_apply, bVectorFieldOnVanishing_apply,
          ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
          ContMDiffMap.ofReal_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply,
          map_mul, Complex.conj_ofReal]
        ring
      · simp [ht]
  have hsplitL : A.bInner (bVectorFieldOnVanishing ρ V hV u) v =
      ∑ i : Fin A.card, A.bIntegral (fun x ↦
        ((A.chi i x : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 x) * v.1 x)) := by
    rw [A.bInner_eq, A.bIntegral_eq]
    simp_rw [A.bIntegral_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_finset_sum_of_integrable _ fun i _ ↦ hintL i j]
    congr 1; funext t
    by_cases ht : t ∈ A.chartDom j
    · rw [A.chartExt_apply_of_mem _ ht]
      simp_rw [A.chartExt_apply_of_mem _ ht]
      have hsum1 : ∑ i : Fin A.card, ((A.chi i (A.chartPt j t) : ℂ) ^ 2) = 1 := by
        have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (A.sum_chi_sq (A.chartPt j t))
        simpa [Complex.ofReal_sum, Complex.ofReal_pow] using h
      calc ((A.chi j (A.chartPt j t) : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 (A.chartPt j t)) *
              v.1 (A.chartPt j t))
          = (∑ i : Fin A.card, ((A.chi i (A.chartPt j t) : ℂ) ^ 2)) *
              (((A.chi j (A.chartPt j t) : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 (A.chartPt j t)) *
                v.1 (A.chartPt j t))) := by rw [hsum1, one_mul]
        _ = ∑ i : Fin A.card, ((A.chi j (A.chartPt j t) : ℂ) ^ 2) *
              (((A.chi i (A.chartPt j t) : ℂ) ^ 2) *
                (starRingEnd ℂ (V u.1 (A.chartPt j t)) * v.1 (A.chartPt j t))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [ht]
  have hsplitR :
      A.bInner u ((-bVectorFieldOnVanishing ρ W hW - mulOnVanishing ρ (A.divB V hV)) v) =
      ∑ i : Fin A.card, A.bIntegral (fun x ↦
        starRingEnd ℂ (u.1 x) *
          (-((A.chi i x : ℂ) ^ 2) * W v.1 x - A.divTerm V hV i x * v.1 x)) := by
    rw [A.bInner_eq, A.bIntegral_eq]
    simp_rw [A.bIntegral_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_finset_sum_of_integrable _ fun i _ ↦ hintR i j]
    congr 1; funext t
    by_cases ht : t ∈ A.chartDom j
    · rw [A.chartExt_apply_of_mem _ ht]
      simp_rw [A.chartExt_apply_of_mem _ ht]
      have hsum1 : ∑ i : Fin A.card, ((A.chi i (A.chartPt j t) : ℂ) ^ 2) = 1 := by
        have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (A.sum_chi_sq (A.chartPt j t))
        simpa [Complex.ofReal_sum, Complex.ofReal_pow] using h
      have hdiv_val : A.divB V hV (A.chartPt j t) =
          ∑ i : Fin A.card, A.divTerm V hV i (A.chartPt j t) := by
        unfold divB
        rw [ContMDiffMap.coe_sum, Finset.sum_apply]
      have hval : ((-bVectorFieldOnVanishing ρ W hW - mulOnVanishing ρ (A.divB V hV)) v).1
            (A.chartPt j t) =
          -(W v.1 (A.chartPt j t)) -
            (∑ i : Fin A.card, A.divTerm V hV i (A.chartPt j t)) * v.1 (A.chartPt j t) := by
        simp [LinearMap.sub_apply, LinearMap.neg_apply, hdiv_val]
      rw [hval]
      calc ((A.chi j (A.chartPt j t) : ℂ) ^ 2) *
              (starRingEnd ℂ (u.1 (A.chartPt j t)) *
                (-W v.1 (A.chartPt j t) -
                  (∑ i : Fin A.card, A.divTerm V hV i (A.chartPt j t)) * v.1 (A.chartPt j t)))
          = ((A.chi j (A.chartPt j t) : ℂ) ^ 2) *
              (starRingEnd ℂ (u.1 (A.chartPt j t)) *
                (-(∑ i : Fin A.card, ((A.chi i (A.chartPt j t) : ℂ) ^ 2)) *
                    W v.1 (A.chartPt j t) -
                  (∑ i : Fin A.card, A.divTerm V hV i (A.chartPt j t)) * v.1 (A.chartPt j t))) := by
              rw [hsum1]; ring
        _ = ∑ i : Fin A.card, ((A.chi j (A.chartPt j t) : ℂ) ^ 2) *
              (starRingEnd ℂ (u.1 (A.chartPt j t)) *
                (-((A.chi i (A.chartPt j t) : ℂ) ^ 2) * W v.1 (A.chartPt j t) -
                  A.divTerm V hV i (A.chartPt j t) * v.1 (A.chartPt j t))) := by
              rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    · simp [ht]
  rw [hsplitL, hsplitR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvanL : ∀ x ∉ A.chartOpen i,
      ((A.chi i x : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 x) * v.1 x) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (A.chi i) := fun hmem ↦ hx (A.tsupport_chi_subset i hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, sq, zero_mul, zero_mul]
  have hvanR : ∀ x ∉ A.chartOpen i,
      starRingEnd ℂ (u.1 x) * (-((A.chi i x : ℂ) ^ 2) * W v.1 x - A.divTerm V hV i x * v.1 x) =
        0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (A.chi i) := fun hmem ↦ hx (A.tsupport_chi_subset i hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, A.divTerm_eq_zero_of_notMem hV hx]
    simp
  rw [A.bIntegral_eq_chart_integral_of_vanish hvanL (hintL i),
    A.bIntegral_eq_chart_integral_of_vanish hvanR (hintR i)]
  let g : Fin (n + 1) → C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun a ↦ ContMDiffMap.ofReal (A.bWeightChiSq i) * A.bCoeff W hW i a
  have hg_supp : ∀ a : Fin (n + 1), tsupport (g a) ⊆ tsupport (A.chi i) := fun a ↦
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      have h0 : g a x = 0 := by
        simp only [g, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply,
          A.bWeightChiSq_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
      exact hx h0) (isClosed_tsupport (A.chi i))
  have hg_cb : ∀ a : Fin (n + 1), IsCbSmooth (A.chartExt i (g a)) := fun a ↦
    A.isCbSmooth_chartExt (g a) ((hg_supp a).trans (A.tsupport_chi_subset i))
  let φ : Fin (n + 1) → 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    fun a ↦ SchwartzMap.smulLeftCLM ℂ (A.chartExt i (g a)) (A.chi1Pullback i v)
  let ψ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := A.chi1Pullback i (conjVanishing u)
  have hφ_eq : ∀ a t, φ a t = A.chartExt i (g a * v.1) t := fun a t ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hg_cb a).hasTemperateGrowth, smul_eq_mul,
      A.chi1Pullback_apply]
    by_cases ht : t ∈ A.chartDom i
    · rw [A.chartExt_apply_of_mem _ ht, A.chartExt_apply_of_mem _ ht, A.chartExt_apply_of_mem _ ht]
      simp only [ContMDiffMap.ofReal_apply, Pi.mul_apply]
      by_cases hx : A.chartPt i t ∈ tsupport (A.chi i)
      · have h1 : A.chi1 i (A.chartPt i t) = 1 :=
          (eventually_nhdsSet_iff_forall.mp (A.chi1_one_nhds i) (A.chartPt i t) hx).self_of_nhds
        rw [h1, Complex.ofReal_one, one_mul]
      · have h0 : g a (A.chartPt i t) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp a hmem)
        rw [h0, zero_mul, zero_mul]
    · simp [ht]
  have hstar_V : ∀ x : X, starRingEnd ℂ (V u.1 x) = W (conjVanishing u).1 x := fun x ↦ by
    simp only [W, conjDeriv_apply, conjVanishing_coe, conjSmooth_conjSmooth]
  have hL_pt : ∀ t,
      A.chartExt i (fun x ↦ (A.bWeight i x : ℂ) *
        (((A.chi i x : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 x) * v.1 x))) t =
      ∑ a : Fin (n + 1), φ a t * ∂_{EuclideanSpace.single a (1 : ℝ)} ψ t := fun t ↦ by
    by_cases ht : t ∈ A.chartDom i
    · by_cases hx : A.chartPt i t ∈ tsupport (A.chi i)
      · have hcont_pt : ContinuousAt (A.chartPt i) t :=
          (A.continuousOn_chartPt i).continuousAt ((A.isOpen_chartDom i).mem_nhds ht)
        have hψ_ev : (ψ : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 t]
            fun s ↦ (conjVanishing u).1 (A.chartPt i s) := by
          filter_upwards [(A.isOpen_chartDom i).mem_nhds ht,
            hcont_pt.preimage_mem_nhds
              (eventually_nhdsSet_iff_forall.mp
                (A.chi1_one_nhds i) (A.chartPt i t) hx)] with s hs h1
          have h1' : A.chi1 i (A.chartPt i s) = 1 := h1
          rw [A.chi1Pullback_apply, A.chartExt_apply_of_mem _ hs]
          simp [h1']
        rw [A.chartExt_apply_of_mem _ ht, hstar_V,
          A.bCoeff_apply_eq hW (conjVanishing u).1 (A.chartPt_mem_chartOpen ht),
          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hφ_eq a t, A.chartExt_apply_of_mem _ ht, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          hψ_ev.fderiv_eq, A.fderiv_comp_chartPt_single (conjVanishing u).1 ht a,
          A.extChart_chartPt ht]
        simp only [g, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply,
          A.bWeightChiSq_apply_of_mem (A.chartPt_mem_chartOpen ht), Complex.ofReal_mul,
          Complex.ofReal_pow]
        ring
      · rw [A.chartExt_apply_of_mem _ ht, image_eq_zero_of_notMem_tsupport hx]
        simp only [Complex.ofReal_zero, sq, zero_mul, mul_zero]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hφ_eq a t, A.chartExt_apply_of_mem _ ht]
        have h0 : g a (A.chartPt i t) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp a hmem)
        simp [h0]
    · rw [A.chartExt_apply_of_notMem _ ht]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hφ_eq a t, A.chartExt_apply_of_notMem _ ht, zero_mul]
  have hR_pt : ∀ t,
      A.chartExt i (fun x ↦ (A.bWeight i x : ℂ) *
        (starRingEnd ℂ (u.1 x) *
          (-((A.chi i x : ℂ) ^ 2) * W v.1 x - A.divTerm V hV i x * v.1 x))) t =
      -∑ a : Fin (n + 1), ∂_{EuclideanSpace.single a (1 : ℝ)} (φ a) t * ψ t := fun t ↦ by
    by_cases ht : t ∈ A.chartDom i
    · by_cases hx : A.chartPt i t ∈ tsupport (A.chi i)
      · have hφ_ev : ∀ a, (φ a : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 t]
            ((fun s ↦ g a (A.chartPt i s)) * fun s ↦ v.1 (A.chartPt i s)) := fun a ↦ by
          filter_upwards [(A.isOpen_chartDom i).mem_nhds ht] with s hs
          rw [hφ_eq a s, A.chartExt_apply_of_mem _ hs]
          rfl
        have hψ_val : ψ t = starRingEnd ℂ (u.1 (A.chartPt i t)) := by
          have h1 : A.chi1 i (A.chartPt i t) = 1 :=
            (eventually_nhdsSet_iff_forall.mp (A.chi1_one_nhds i) (A.chartPt i t) hx).self_of_nhds
          rw [A.chi1Pullback_apply, A.chartExt_apply_of_mem _ ht]
          simp [h1]
        have hderiv_φ : ∀ a : Fin (n + 1),
            ∂_{EuclideanSpace.single a (1 : ℝ)} (φ a) t =
              (A.bScale i (A.extChart i (A.chartPt i t)) a : ℂ) *
                (fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i)
                  (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ)) *
                    v.1 (A.chartPt i t) +
                g a (A.chartPt i t) *
                  fderivWithin ℝ (fun z ↦ v.1 ((A.extChart i).symm z)) (A.box i)
                    (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ))) := fun a ↦ by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, (hφ_ev a).fderiv_eq]
          have hfd_g := A.differentiableAt_comp_chartPt i (g a) ht
          have hfd_v := A.differentiableAt_comp_chartPt i v.1 ht
          have hmul := (hfd_g.hasFDerivAt.mul hfd_v.hasFDerivAt).fderiv
          rw [hmul]
          simp only [add_apply, smul_apply, smul_eq_mul,
            A.fderiv_comp_chartPt_single (g a) ht a, A.fderiv_comp_chartPt_single v.1 ht a,
            A.extChart_chartPt ht]
          ring
        have hxi := A.chartPt_mem_chartOpen ht
        have hdiv_mul : (A.bWeight i (A.chartPt i t) : ℂ) * A.divTerm V hV i (A.chartPt i t) =
            ∑ a : Fin (n + 1), (A.bScale i (A.extChart i (A.chartPt i t)) a : ℂ) *
              fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i)
                (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ)) := by
          rw [A.divTerm_apply_of_mem hV hxi, ← mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (A.bWeight_pos hxi).ne'), one_mul]
        rw [A.chartExt_apply_of_mem _ ht, A.bCoeff_apply_eq hW v.1 hxi]
        simp_rw [hderiv_φ, hψ_val]
        calc (A.bWeight i (A.chartPt i t) : ℂ) *
              (starRingEnd ℂ (u.1 (A.chartPt i t)) *
                (-((A.chi i (A.chartPt i t) : ℂ) ^ 2) *
                    (∑ a : Fin (n + 1), A.bCoeff W hW i a (A.chartPt i t) *
                      (A.bScale i (A.extChart i (A.chartPt i t)) a : ℂ) *
                      fderivWithin ℝ (fun z ↦ v.1 ((A.extChart i).symm z)) (A.box i)
                        (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ))) -
                  A.divTerm V hV i (A.chartPt i t) * v.1 (A.chartPt i t)))
            = -(starRingEnd ℂ (u.1 (A.chartPt i t)) *
                ((A.bWeight i (A.chartPt i t) : ℂ) * ((A.chi i (A.chartPt i t) : ℂ) ^ 2) *
                    (∑ a : Fin (n + 1), A.bCoeff W hW i a (A.chartPt i t) *
                      (A.bScale i (A.extChart i (A.chartPt i t)) a : ℂ) *
                      fderivWithin ℝ (fun z ↦ v.1 ((A.extChart i).symm z)) (A.box i)
                        (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ))) +
                  ((A.bWeight i (A.chartPt i t) : ℂ) * A.divTerm V hV i (A.chartPt i t)) *
                    v.1 (A.chartPt i t))) := by ring
          _ = -∑ a : Fin (n + 1),
                (A.bScale i (A.extChart i (A.chartPt i t)) a : ℂ) *
                  (fderivWithin ℝ (fun z ↦ g a ((A.extChart i).symm z)) (A.box i)
                    (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ)) *
                      v.1 (A.chartPt i t) +
                  g a (A.chartPt i t) *
                    fderivWithin ℝ (fun z ↦ v.1 ((A.extChart i).symm z)) (A.box i)
                      (A.extChart i (A.chartPt i t)) (EuclideanSpace.single a (1 : ℝ))) *
                starRingEnd ℂ (u.1 (A.chartPt i t)) := by
              rw [hdiv_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [g, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply,
                A.bWeightChiSq_apply_of_mem hxi, Complex.ofReal_mul, Complex.ofReal_pow]
              ring
      · have hcont_pt : ContinuousAt (A.chartPt i) t :=
          (A.continuousOn_chartPt i).continuousAt ((A.isOpen_chartDom i).mem_nhds ht)
        have hdiv0 : A.divTerm V hV i (A.chartPt i t) = 0 :=
          A.divTerm_eq_zero_of_notMem_tsupport hV hx
        rw [A.chartExt_apply_of_mem _ ht, image_eq_zero_of_notMem_tsupport hx, hdiv0]
        simp only [Complex.ofReal_zero, sq, zero_mul, neg_zero, sub_self, mul_zero]
        symm
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hφ0 : (φ a : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(A.isOpen_chartDom i).mem_nhds ht,
            hcont_pt.preimage_mem_nhds ((isClosed_tsupport (A.chi i)).isOpen_compl.mem_nhds hx)]
            with s hs hns
          rw [hφ_eq a s, A.chartExt_apply_of_mem _ hs]
          have h0 : g a (A.chartPt i s) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ hns (hg_supp a hmem)
          simp [h0]
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ0.fderiv_eq, fderiv_const_apply]
        simp
    · rw [A.chartExt_apply_of_notMem _ ht]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hψ0 : ψ t = 0 := by
        rw [A.chi1Pullback_apply]
        exact A.chartExt_apply_of_notMem _ ht
      rw [hψ0, mul_zero]
  have heqL : (fun t ↦ A.chartExt i (fun x ↦ (A.bWeight i x : ℂ) *
        (((A.chi i x : ℂ) ^ 2) * (starRingEnd ℂ (V u.1 x) * v.1 x))) t) =
      fun t ↦ ∑ a : Fin (n + 1), φ a t * ∂_{EuclideanSpace.single a (1 : ℝ)} ψ t :=
    funext hL_pt
  have heqR : (fun t ↦ A.chartExt i (fun x ↦ (A.bWeight i x : ℂ) *
        (starRingEnd ℂ (u.1 x) *
          (-((A.chi i x : ℂ) ^ 2) * W v.1 x - A.divTerm V hV i x * v.1 x))) t) =
      fun t ↦ -∑ a : Fin (n + 1), ∂_{EuclideanSpace.single a (1 : ℝ)} (φ a) t * ψ t :=
    funext hR_pt
  rw [heqL, heqR,
    integral_finset_sum_of_integrable _ fun a _ ↦ integrable_mul_of_schwartz (φ a) _,
    integral_neg,
    integral_finset_sum_of_integrable _ fun a _ ↦ integrable_mul_of_schwartz _ ψ,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (φ a) ψ
    (EuclideanSpace.single a (1 : ℝ))

/-- Formal adjoint relation relative to `A.bInner`. -/
def IsFormalAdjoint (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) : Prop :=
  ∀ u v : vanishingToInfiniteOrder ρ, A.bInner (P u) v = A.bInner u (Q v)

omit [T2Space X] in
/-- A formal adjoint relative to `A.bInner` is unique when it exists. -/
lemma isFormalAdjoint_unique
    {P Q₁ Q₂ : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (h₁ : A.IsFormalAdjoint P Q₁) (h₂ : A.IsFormalAdjoint P Q₂) : Q₁ = Q₂ := by
  ext v x
  have hv : Q₁ v = Q₂ v := A.bInner_eq_right_of_forall fun u ↦ (h₁ u v).symm.trans (h₂ u v)
  exact congrArg (fun w : vanishingToInfiniteOrder ρ ↦ w.1 x) hv

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Multiplication by `f` has formal adjoint given by multiplication by `conjSmooth f`. -/
lemma isFormalAdjoint_mulOnVanishing (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.IsFormalAdjoint (mulOnVanishing ρ f) (mulOnVanishing ρ (conjSmooth f)) := by
  intro u v
  rw [A.bInner_eq, A.bInner_eq, A.bIntegral_eq, A.bIntegral_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; funext t
  by_cases ht : t ∈ A.chartDom j
  · simp only [A.chartExt_apply_of_mem _ ht, mulOnVanishing_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, conjSmooth_apply, map_mul]
    ring
  · simp [ht]

/-- Every smooth $\mathrm{b}$-vector field `V` has formal adjoint `-conjDeriv V - divB V`. -/
lemma isFormalAdjoint_bVectorFieldOnVanishing
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    A.IsFormalAdjoint (bVectorFieldOnVanishing ρ V hV)
      (-bVectorFieldOnVanishing ρ (conjDeriv V) (isBVectorField_conjDeriv hV) -
        mulOnVanishing ρ (A.divB V hV)) :=
  fun u v ↦ A.bInner_bVectorFieldOnVanishing V hV u v

/-- Every order-`k` $\mathrm{b}$-differential operator has an order-`k` formal adjoint. -/
lemma exists_formalAdjoint_mem_bDiffOpSubmodule {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    ∃ Q ∈ bDiffOpSubmodule ρ k, A.IsFormalAdjoint P Q := by
  refine bDiffOpSubmodule_rec
    (fun j P ↦ ∃ Q ∈ bDiffOpSubmodule ρ j, A.IsFormalAdjoint P Q)
    (fun j ↦ ⟨0, Submodule.zero_mem _, fun u v ↦ by simp [A.bInner_zero_left, A.bInner_zero_right]⟩)
    (fun j P₁ P₂ ⟨Q₁, hQ₁, hadj₁⟩ ⟨Q₂, hQ₂, hadj₂⟩ ↦
      ⟨Q₁ + Q₂, Submodule.add_mem _ hQ₁ hQ₂, fun u v ↦ by
        rw [LinearMap.add_apply, A.bInner_add_left, hadj₁ u v, hadj₂ u v, ← A.bInner_add_right]
        rfl⟩)
    (fun j c P ⟨Q, hQ, hadj⟩ ↦
      ⟨(starRingEnd ℂ c) • Q, Submodule.smul_mem _ _ hQ, fun u v ↦ by
        rw [LinearMap.smul_apply, A.bInner_smul_left, hadj u v, ← A.bInner_smul_right]
        rfl⟩)
    (fun f ↦ ⟨mulOnVanishing ρ (conjSmooth f), mulOnVanishing_mem_bDiffOpSubmodule ρ _,
      A.isFormalAdjoint_mulOnVanishing f⟩)
    (fun j P _ ⟨Q, hQ, hadj⟩ ↦ ⟨Q, bDiffOpSubmodule_mono ρ (Nat.le_succ j) hQ, hadj⟩)
    (fun j V hV R _ ⟨Rstar, hRstar, hRadj⟩ ↦ by
      let Vstar := -bVectorFieldOnVanishing ρ (conjDeriv V) (isBVectorField_conjDeriv hV) -
        mulOnVanishing ρ (A.divB V hV)
      have hVstar_mem : Vstar ∈ bDiffOpSubmodule ρ 1 :=
        Submodule.sub_mem _
          (Submodule.neg_mem _ (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ _ _))
          (bDiffOpSubmodule_mono ρ (Nat.zero_le 1) (mulOnVanishing_mem_bDiffOpSubmodule ρ _))
      refine ⟨Rstar.comp Vstar, comp_mem_bDiffOpSubmodule ρ hRstar hVstar_mem, fun u v ↦ ?_⟩
      rw [LinearMap.comp_apply, A.isFormalAdjoint_bVectorFieldOnVanishing V hV (R u) v, hRadj,
        LinearMap.comp_apply]) hP

private def diffFormalAdjoint :
    bDiffAlg ρ →ₛₗ[starRingEnd ℂ]
      (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
  have hex : ∀ P : bDiffAlg ρ, ∃ Q, A.IsFormalAdjoint P.1 Q := fun P ↦ by
    obtain ⟨k, hk⟩ := mem_bDiffAlg_iff.mp P.2
    obtain ⟨Q, _, hQ⟩ := A.exists_formalAdjoint_mem_bDiffOpSubmodule hk
    exact ⟨Q, hQ⟩
  { toFun := fun P ↦ Classical.choose (hex P)
    map_add' := fun P₁ P₂ ↦ A.isFormalAdjoint_unique (Classical.choose_spec (hex (P₁ + P₂)))
      fun u v ↦ by
        rw [Submodule.coe_add, LinearMap.add_apply, A.bInner_add_left,
          Classical.choose_spec (hex P₁) u v, Classical.choose_spec (hex P₂) u v,
          ← A.bInner_add_right]
        rfl
    map_smul' := fun c P ↦ A.isFormalAdjoint_unique (Classical.choose_spec (hex (c • P)))
      fun u v ↦ by
        rw [SetLike.val_smul, LinearMap.smul_apply, A.bInner_smul_left,
          Classical.choose_spec (hex P) u v, ← A.bInner_smul_right]
        rfl }

/-- Global conjugate-linear formal adjoint endomorphism on
$\mathrm{End}_{\mathbb{C}}(\dot{C}^\infty(X; \mathbb{C}))$, agreeing with the unique
$L^2_{\mathrm{b}}$ formal adjoint on $\mathrm{Diff}_{\mathrm{b}}(X)$. -/
def opFormalAdjoint :
    (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) →ₛₗ[starRingEnd ℂ]
      (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
  let hcompl := Submodule.exists_isCompl (bDiffAlg ρ)
  A.diffFormalAdjoint.comp ((bDiffAlg ρ).projectionOnto (Classical.choose hcompl)
    (Classical.choose_spec hcompl))

/-- On `bDiffOpSubmodule ρ k`, `A.opFormalAdjoint P` is the formal adjoint of `P`. -/
lemma isFormalAdjoint_opFormalAdjoint {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    A.IsFormalAdjoint P (A.opFormalAdjoint P) := by
  have hmem : P ∈ bDiffAlg ρ := mem_bDiffAlg_iff.mpr ⟨k, hP⟩
  have hproj : (bDiffAlg ρ).projectionOnto
      (Classical.choose (Submodule.exists_isCompl (bDiffAlg ρ)))
      (Classical.choose_spec (Submodule.exists_isCompl (bDiffAlg ρ))) P = ⟨P, hmem⟩ :=
    Submodule.projectionOnto_apply_of_mem_left
      (Classical.choose_spec (Submodule.exists_isCompl (bDiffAlg ρ))) hmem
  unfold opFormalAdjoint
  rw [LinearMap.comp_apply, hproj]
  unfold diffFormalAdjoint
  exact Classical.choose_spec (show ∃ Q, A.IsFormalAdjoint P Q from by
    obtain ⟨Q, _, hQ⟩ := A.exists_formalAdjoint_mem_bDiffOpSubmodule hP; exact ⟨Q, hQ⟩)

/-- `A.opFormalAdjoint P` equals any formal adjoint `Q` of `P ∈ bDiffOpSubmodule ρ k`. -/
lemma opFormalAdjoint_eq_of_isFormalAdjoint {k : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : A.IsFormalAdjoint P Q) :
    A.opFormalAdjoint P = Q :=
  A.isFormalAdjoint_unique (A.isFormalAdjoint_opFormalAdjoint hP) hQ

/-- `A.opFormalAdjoint` preserves each order-`k` $\mathrm{b}$-differential submodule. -/
lemma opFormalAdjoint_mem_bDiffOpSubmodule {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    A.opFormalAdjoint P ∈ bDiffOpSubmodule ρ k := by
  obtain ⟨Q, hQmem, hQadj⟩ := A.exists_formalAdjoint_mem_bDiffOpSubmodule hP
  rwa [A.opFormalAdjoint_eq_of_isFormalAdjoint hP hQadj]

/-- The formal adjoint of multiplication by `f` is multiplication by `conjSmooth f`. -/
lemma opFormalAdjoint_mulOnVanishing (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.opFormalAdjoint (mulOnVanishing ρ f) = mulOnVanishing ρ (conjSmooth f) :=
  A.opFormalAdjoint_eq_of_isFormalAdjoint (mulOnVanishing_mem_bDiffOpSubmodule ρ f)
    (A.isFormalAdjoint_mulOnVanishing f)

/-- Formal adjoint formula for a smooth $\mathrm{b}$-vector field `V`. -/
lemma opFormalAdjoint_bVectorFieldOnVanishing
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    A.opFormalAdjoint (bVectorFieldOnVanishing ρ V hV) =
      -bVectorFieldOnVanishing ρ (conjDeriv V) (isBVectorField_conjDeriv hV) -
        mulOnVanishing ρ (A.divB V hV) :=
  A.opFormalAdjoint_eq_of_isFormalAdjoint (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV)
    (A.isFormalAdjoint_bVectorFieldOnVanishing V hV)

/-- `A.opFormalAdjoint` reverses composition on $\mathrm{b}$-differential operators. -/
lemma opFormalAdjoint_comp {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    A.opFormalAdjoint (P.comp Q) = (A.opFormalAdjoint Q).comp (A.opFormalAdjoint P) := by
  refine A.opFormalAdjoint_eq_of_isFormalAdjoint (comp_mem_bDiffOpSubmodule ρ hP hQ) fun u v ↦ ?_
  rw [LinearMap.comp_apply, A.isFormalAdjoint_opFormalAdjoint hP (Q u) v,
    A.isFormalAdjoint_opFormalAdjoint hQ u (A.opFormalAdjoint P v), LinearMap.comp_apply]

/-- Pointwise conjugate-linear formal adjoint on $h$-dependent operator families. -/
def formalAdjoint :
    (ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) →ₛₗ[starRingEnd ℂ]
      (ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) where
  toFun F h := A.opFormalAdjoint (F h)
  map_add' F G := funext fun h ↦ map_add A.opFormalAdjoint (F h) (G h)
  map_smul' c F := funext fun h ↦ map_smulₛₗ A.opFormalAdjoint c (F h)

/-- Pointwise evaluation of `A.formalAdjoint F` at `h`. -/
@[simp] lemma formalAdjoint_apply
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) (h : ℝ) :
    A.formalAdjoint F h = A.opFormalAdjoint (F h) := by
  unfold formalAdjoint; rfl

end FormalAdjoint

end AdaptedAtlas

/-! ### Section 2: Semiclassical $\mathrm{b}$-Operator Algebra $\Psi_{\mathrm{b}, h}^m(X)$ -/

section PsiBhOp

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)

private lemma poly_op_coeff_unique {d : ℕ}
    {c₁ c₂ : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (heq : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      ∑ k ∈ Finset.range (d + 1), (h : ℂ) ^ k • c₁ k =
        ∑ k ∈ Finset.range (d + 1), (h : ℂ) ^ k • c₂ k) :
    ∀ k ≤ d, c₁ k = c₂ k := by
  intro k hk
  ext u x
  let p : ℂ[X] := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((c₁ j u).1 x - (c₂ j u).1 x) * Polynomial.X ^ j
  have hroot : ∀ h ∈ Set.Ioo (0 : ℝ) 1, Polynomial.IsRoot p (h : ℂ) := fun h hh ↦ by
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
    have hval := congrArg (fun T : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ ↦
      (T u).1 x) (heq h hh)
    have heval_sum : ∀ c : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
        ((∑ j ∈ Finset.range (d + 1), (h : ℂ) ^ j • c j) u).1 x =
          ∑ j ∈ Finset.range (d + 1), (h : ℂ) ^ j * (c j u).1 x := fun c ↦ by
      rw [LinearMap.sum_apply, Submodule.coe_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [heval_sum c₁, heval_sum c₂] at hval
    have hsub : ∑ j ∈ Finset.range (d + 1), ((c₁ j u).1 x - (c₂ j u).1 x) * (h : ℂ) ^ j = 0 := by
      have : ∑ j ∈ Finset.range (d + 1), ((c₁ j u).1 x - (c₂ j u).1 x) * (h : ℂ) ^ j =
          (∑ j ∈ Finset.range (d + 1), (h : ℂ) ^ j * (c₁ j u).1 x) -
          (∑ j ∈ Finset.range (d + 1), (h : ℂ) ^ j * (c₂ j u).1 x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hval, sub_self]
    simpa [p, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using hsub
  have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    (hinf.mono fun z hz ↦ by rcases hz with ⟨h, hh, rfl⟩; exact hroot h hh)
  have hcoeff : p.coeff k = 0 := by rw [hp0, Polynomial.coeff_zero]
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact sub_eq_zero.mp hcoeff
  · intro j _ hjk
    simp [hjk.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma linearMap_sum_comp {ι : Type*} (s : Finset ι)
    (f : ι → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (g : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    (∑ j ∈ s, f j).comp g = ∑ j ∈ s, (f j).comp g := by
  ext u x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

private lemma linearMap_comp_sum {ι : Type*} (s : Finset ι)
    (f : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (g : ι → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    f.comp (∑ j ∈ s, g j) = ∑ j ∈ s, f.comp (g j) := by
  ext u
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

/-- Order-filtered semiclassical $\mathrm{b}$-operator submodules $\Psi_{\mathrm{b}, h}^m(X)$ of
polynomial-in-$h$ smooth $\mathrm{b}$-differential families on $(0, 1)$. -/
def psiBhOp (m : ℝ) :
    Submodule ℂ (ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) where
  carrier :=
    if m < 0 then
      {F | ∀ h ∈ Set.Ioo (0 : ℝ) 1, F h = 0}
    else
      {F | ∃ c : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
        (∀ k ≤ ⌊m⌋₊, c k ∈ bDiffOpSubmodule ρ k) ∧
        ∀ h ∈ Set.Ioo (0 : ℝ) 1,
          F h = ∑ k ∈ Finset.range (⌊m⌋₊ + 1), (h : ℂ) ^ k • c k}
  zero_mem' := by
    split_ifs
    · intro _ _; rfl
    · refine ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ by simp⟩
  add_mem' := by
    intro F G hF hG
    split_ifs at hF hG ⊢
    · intro h hh; simp [hF h hh, hG h hh]
    · rcases hF with ⟨c₁, hc₁, hF⟩
      rcases hG with ⟨c₂, hc₂, hG⟩
      refine ⟨fun k ↦ c₁ k + c₂ k, fun k hk ↦ Submodule.add_mem _ (hc₁ k hk) (hc₂ k hk),
        fun h hh ↦ ?_⟩
      simp only [Pi.add_apply, hF h hh, hG h hh, smul_add, Finset.sum_add_distrib]
  smul_mem' := by
    intro a F hF
    split_ifs at hF ⊢
    · intro h hh; simp [hF h hh]
    · rcases hF with ⟨c, hc, hF⟩
      refine ⟨fun k ↦ a • c k, fun k hk ↦ Submodule.smul_mem _ a (hc k hk), fun h hh ↦ ?_⟩
      simp only [Pi.smul_apply, hF h hh, Finset.smul_sum, smul_comm a]

/-- For `m < 0`, membership in `psiBhOp ρ m` means vanishing identically on `(0, 1)`. -/
lemma mem_psiBhOp_of_neg {m : ℝ} (hm : m < 0)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)} :
    F ∈ psiBhOp ρ m ↔ ∀ h ∈ Set.Ioo (0 : ℝ) 1, F h = 0 := by
  unfold psiBhOp
  simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, hm, ↓reduceIte,
    Set.mem_ofPred]

/-- A family that is nonzero at some `h ∈ (0, 1)` does not belong to `psiBhOp ρ m` for `m < 0`. -/
lemma not_mem_psiBhOp_of_neg {m : ℝ} (hm : m < 0)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : ∃ h ∈ Set.Ioo (0 : ℝ) 1, F h ≠ 0) :
    F ∉ psiBhOp ρ m := by
  rw [mem_psiBhOp_of_neg ρ hm]
  push Not
  exact hF

/-- Characterization of `psiBhOp ρ m` for `0 ≤ m` as a polynomial expansion in `h` on `(0, 1)`. -/
@[grind =] lemma mem_psiBhOp_of_nonneg {m : ℝ} (hm : 0 ≤ m)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)} :
    F ∈ psiBhOp ρ m ↔
      ∃ c : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
        (∀ k ≤ ⌊m⌋₊, c k ∈ bDiffOpSubmodule ρ k) ∧
        ∀ h ∈ Set.Ioo (0 : ℝ) 1,
          F h = ∑ k ∈ Finset.range (⌊m⌋₊ + 1), (h : ℂ) ^ k • c k := by
  unfold psiBhOp
  simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, not_lt.mpr hm,
    ↓reduceIte, Set.mem_ofPred]

/-- Canonical coefficient extractor `psiBhCoeff ρ m F k` giving the unique order-$\le k$
$\mathrm{b}$-differential coefficient of $h^k$ in $F \in \Psi_{\mathrm{b}, h}^m(X)$ for
$0 \le m$ and $k \le \lfloor m \rfloor_+$, and `0` otherwise. -/
def psiBhCoeff (m : ℝ)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) (k : ℕ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ := by
  classical
  exact if h : 0 ≤ m ∧ F ∈ psiBhOp ρ m ∧ k ≤ ⌊m⌋₊ then
    Classical.choose ((mem_psiBhOp_of_nonneg ρ h.1).mp h.2.1) k
  else
    0

/-- All extracted coefficients `psiBhCoeff ρ m F k` vanish when `m < 0`. -/
lemma psiBhCoeff_eq_zero_of_neg {m : ℝ} (hm : m < 0)
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) (k : ℕ) :
    psiBhCoeff ρ m F k = 0 := by
  unfold psiBhCoeff
  have hnot : ¬(0 ≤ m ∧ F ∈ psiBhOp ρ m ∧ k ≤ ⌊m⌋₊) := fun h ↦ not_lt.mpr h.1 hm
  simp only [hnot, ↓reduceDIte]

/-- Extracted coefficients `psiBhCoeff ρ m F k` vanish for degrees `k > ⌊m⌋₊`. -/
lemma psiBhCoeff_eq_zero_of_gt {m : ℝ}
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) {k : ℕ}
    (hk : ⌊m⌋₊ < k) :
    psiBhCoeff ρ m F k = 0 := by
  unfold psiBhCoeff
  have hnot : ¬(0 ≤ m ∧ F ∈ psiBhOp ρ m ∧ k ≤ ⌊m⌋₊) := fun h ↦ not_le.mpr hk h.2.2
  simp only [hnot, ↓reduceDIte]

/-- Every extracted coefficient `psiBhCoeff ρ m F k` lies in `bDiffOpSubmodule ρ k`. -/
lemma psiBhCoeff_mem {m : ℝ}
    (F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) (k : ℕ) :
    psiBhCoeff ρ m F k ∈ bDiffOpSubmodule ρ k := by
  unfold psiBhCoeff
  split_ifs with h
  · exact (Classical.choose_spec ((mem_psiBhOp_of_nonneg ρ h.1).mp h.2.1)).1 k h.2.2
  · exact Submodule.zero_mem _

/-- On `(0, 1)`, any `F ∈ psiBhOp ρ m` (`0 ≤ m`) equals its `psiBhCoeff` polynomial sum. -/
lemma psiBhOp_eq_sum_psiBhCoeff {m : ℝ} (hm : 0 ≤ m)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    F h = ∑ k ∈ Finset.range (⌊m⌋₊ + 1), (h : ℂ) ^ k • psiBhCoeff ρ m F k := by
  have hspec := Classical.choose_spec ((mem_psiBhOp_of_nonneg ρ hm).mp hF)
  rw [hspec.2 h hh]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ ⌊m⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold psiBhCoeff
  simp only [hm, hF, hle, and_self, ↓reduceDIte]

/-- Uniqueness of `psiBhCoeff` for any polynomial-in-`h` representation on `(0, 1)`. -/
lemma psiBhCoeff_eq_of_eq {m : ℝ} (hm : 0 ≤ m)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (c : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (hc : ∀ k ≤ ⌊m⌋₊, c k ∈ bDiffOpSubmodule ρ k)
    (heq : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      F h = ∑ k ∈ Finset.range (⌊m⌋₊ + 1), (h : ℂ) ^ k • c k) :
    ∀ k ≤ ⌊m⌋₊, psiBhCoeff ρ m F k = c k := by
  have hF : F ∈ psiBhOp ρ m := (mem_psiBhOp_of_nonneg ρ hm).mpr ⟨c, hc, heq⟩
  refine poly_op_coeff_unique ρ fun h hh ↦ ?_
  rw [← psiBhOp_eq_sum_psiBhCoeff ρ hm hF hh, heq h hh]

private lemma psiBh_comp_expansion {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    (F h).comp (G h) =
      ∑ k ∈ Finset.range (⌊m₁ + m₂⌋₊ + 1), (h : ℂ) ^ k •
        ∑ p ∈ Finset.antidiagonal k,
          (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) := by
  let d := ⌊m₁ + m₂⌋₊
  have hfl : ⌊m₁⌋₊ + ⌊m₂⌋₊ ≤ d :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le hm₁, Nat.floor_le hm₂])
  rw [psiBhOp_eq_sum_psiBhCoeff ρ hm₁ hF hh, psiBhOp_eq_sum_psiBhCoeff ρ hm₂ hG hh]
  have hmul : (∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), (h : ℂ) ^ j • psiBhCoeff ρ m₁ F j).comp
      (∑ l ∈ Finset.range (⌊m₂⌋₊ + 1), (h : ℂ) ^ l • psiBhCoeff ρ m₂ G l) =
      ∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), ∑ l ∈ Finset.range (⌊m₂⌋₊ + 1),
        (h : ℂ) ^ (j + l) • (psiBhCoeff ρ m₁ F j).comp (psiBhCoeff ρ m₂ G l) := by
    simp_rw [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, pow_add]
  rw [hmul]
  have hreidx : ∑ k ∈ Finset.range (d + 1), (h : ℂ) ^ k •
      (∑ p ∈ Finset.antidiagonal k, (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2)) =
      ∑ j ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
        if j + l ≤ d then (h : ℂ) ^ (j + l) • (psiBhCoeff ρ m₁ F j).comp (psiBhCoeff ρ m₂ G l)
        else 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_sigma']
    symm
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p⟩ : (k : ℕ) × (ℕ × ℕ)))
      (fun s : (k : ℕ) × (ℕ × ℕ) ↦ s.2)
      (fun p hp ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨Nat.lt_succ_of_le hp.2, trivial⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      cases s with
      | mk k p => exact Sigma.ext hs.2 (by simp)
  rw [hreidx]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega : ⌊m₁⌋₊ + 1 ≤ d + 1)) fun j _ hj ↦ ?_)
  · refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : ⌊m₂⌋₊ + 1 ≤ d + 1)) fun l _ hl ↦ ?_)
    · have hjle : j ≤ ⌊m₁⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlle : l ≤ ⌊m₂⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hle : j + l ≤ d := by omega
      simp only [hle, ↓reduceIte]
    · have hgt : ⌊m₂⌋₊ < l := Nat.lt_of_not_ge fun hle ↦
        hl (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [psiBhCoeff_eq_zero_of_gt ρ G hgt, LinearMap.comp_zero, smul_zero, ite_self]
  · have hgt : ⌊m₁⌋₊ < j := Nat.lt_of_not_ge fun hle ↦
      hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [psiBhCoeff_eq_zero_of_gt ρ F hgt, LinearMap.zero_comp, smul_zero, ite_self]

private lemma psiBh_comm_expansion {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h)) =
      ∑ k ∈ Finset.range (⌊m₁ + m₂ - 1⌋₊ + 1), (h : ℂ) ^ k •
        ∑ p ∈ Finset.antidiagonal (k + 1),
          ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
            (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1)) := by
  let d := ⌊m₁ + m₂ - 1⌋₊
  have hfl : ⌊m₁⌋₊ + ⌊m₂⌋₊ ≤ d + 1 := by
    have h1 : (⌊m₁⌋₊ : ℝ) ≤ m₁ := Nat.floor_le hm₁
    have h2 : (⌊m₂⌋₊ : ℝ) ≤ m₂ := Nat.floor_le hm₂
    by_cases h0 : ⌊m₁⌋₊ + ⌊m₂⌋₊ = 0
    · omega
    · have h4 : ((⌊m₁⌋₊ + ⌊m₂⌋₊ - 1 : ℕ) : ℝ) ≤ m₁ + m₂ - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        push_cast; linarith
      have h5 : ⌊m₁⌋₊ + ⌊m₂⌋₊ - 1 ≤ d := Nat.le_floor h4
      omega
  have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.1.ne'
  rw [psiBhOp_eq_sum_psiBhCoeff ρ hm₁ hF hh, psiBhOp_eq_sum_psiBhCoeff ρ hm₂ hG hh]
  have h1 : (∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), (h : ℂ) ^ j • psiBhCoeff ρ m₁ F j).comp
      (∑ l ∈ Finset.range (⌊m₂⌋₊ + 1), (h : ℂ) ^ l • psiBhCoeff ρ m₂ G l) =
      ∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), ∑ l ∈ Finset.range (⌊m₂⌋₊ + 1),
        (h : ℂ) ^ (j + l) • (psiBhCoeff ρ m₁ F j).comp (psiBhCoeff ρ m₂ G l) := by
    simp_rw [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, pow_add]
  have h2 : (∑ l ∈ Finset.range (⌊m₂⌋₊ + 1), (h : ℂ) ^ l • psiBhCoeff ρ m₂ G l).comp
      (∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), (h : ℂ) ^ j • psiBhCoeff ρ m₁ F j) =
      ∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), ∑ l ∈ Finset.range (⌊m₂⌋₊ + 1),
        (h : ℂ) ^ (j + l) • (psiBhCoeff ρ m₂ G l).comp (psiBhCoeff ρ m₁ F j) := by
    rw [Finset.sum_comm]
    simp_rw [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, ← pow_add, Nat.add_comm]
  have hexp : (h⁻¹ : ℂ) •
      ((∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), (h : ℂ) ^ j • psiBhCoeff ρ m₁ F j).comp
        (∑ l ∈ Finset.range (⌊m₂⌋₊ + 1), (h : ℂ) ^ l • psiBhCoeff ρ m₂ G l) -
      (∑ l ∈ Finset.range (⌊m₂⌋₊ + 1), (h : ℂ) ^ l • psiBhCoeff ρ m₂ G l).comp
        (∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), (h : ℂ) ^ j • psiBhCoeff ρ m₁ F j)) =
      ∑ j ∈ Finset.range (⌊m₁⌋₊ + 1), ∑ l ∈ Finset.range (⌊m₂⌋₊ + 1),
        if 1 ≤ j + l then
          (h : ℂ) ^ (j + l - 1) • ((psiBhCoeff ρ m₁ F j).comp (psiBhCoeff ρ m₂ G l) -
            (psiBhCoeff ρ m₂ G l).comp (psiBhCoeff ρ m₁ F j))
        else 0 := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← smul_sub, smul_smul]
    by_cases hjl : 1 ≤ j + l
    · simp only [hjl, ↓reduceIte]
      congr 1
      have hpow : (h : ℂ) ^ (j + l) = (h : ℂ) * (h : ℂ) ^ (j + l - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hjl]
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ hhne, one_mul]
    · have hj0 : j = 0 := by omega
      have hl0 : l = 0 := by omega
      subst hj0; subst hl0
      simp only [hjl, ↓reduceIte]
      rw [comm_eq_zero_of_mem_bDiffOpSubmodule_zero
        (psiBhCoeff_mem ρ F 0) (psiBhCoeff_mem ρ G 0), smul_zero]
  rw [hexp]
  have hreidx : ∑ k ∈ Finset.range (d + 1), (h : ℂ) ^ k •
      (∑ p ∈ Finset.antidiagonal (k + 1),
        ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
          (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1))) =
      ∑ j ∈ Finset.range (d + 2), ∑ l ∈ Finset.range (d + 2),
        if 1 ≤ j + l ∧ j + l ≤ d + 1 then
          (h : ℂ) ^ (j + l - 1) • ((psiBhCoeff ρ m₁ F j).comp (psiBhCoeff ρ m₂ G l) -
            (psiBhCoeff ρ m₂ G l).comp (psiBhCoeff ρ m₁ F j))
        else 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_sigma']
    symm
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2 - 1, p⟩ : (k : ℕ) × (ℕ × ℕ)))
      (fun s : (k : ℕ) × (ℕ × ℕ) ↦ s.2)
      (fun p hp ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      cases s with
      | mk k p =>
        have hkeq : p.1 + p.2 - 1 = k := by
          have hp2 : p.1 + p.2 = k + 1 := hs.2
          omega
        exact Sigma.ext hkeq (by simp)
  rw [hreidx]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega : ⌊m₁⌋₊ + 1 ≤ d + 2)) fun j _ hj ↦ ?_)
  · refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : ⌊m₂⌋₊ + 1 ≤ d + 2)) fun l _ hl ↦ ?_)
    · have hjle : j ≤ ⌊m₁⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlle : l ≤ ⌊m₂⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hle : j + l ≤ d + 1 := by omega
      by_cases h1 : 1 ≤ j + l
      · simp [h1, hle]
      · simp [h1]
    · have hgt : ⌊m₂⌋₊ < l := Nat.lt_of_not_ge fun hle ↦
        hl (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [psiBhCoeff_eq_zero_of_gt ρ G hgt, LinearMap.zero_comp, LinearMap.comp_zero, sub_self,
        smul_zero, ite_self]
  · have hgt : ⌊m₁⌋₊ < j := Nat.lt_of_not_ge fun hle ↦
      hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [psiBhCoeff_eq_zero_of_gt ρ F hgt, LinearMap.zero_comp, LinearMap.comp_zero, sub_self,
      smul_zero, ite_self]

/-- The constant identity operator family lies in `psiBhOp ρ 0`. -/
theorem id_mem_psiBhOp :
    (fun _ : ℝ ↦ (LinearMap.id : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) ∈
      psiBhOp ρ 0 := by
  rw [mem_psiBhOp_of_nonneg ρ le_rfl]
  refine ⟨fun _ ↦ LinearMap.id, fun k hk ↦ ?_, fun _ _ ↦ by simp⟩
  have hk0 : k = 0 := by simpa using hk
  subst hk0; exact id_mem_bDiffOpSubmodule ρ

/-- A smooth multiplication operator family lies in `psiBhOp ρ 0`. -/
theorem mulOnVanishing_mem_psiBhOp (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun _ : ℝ ↦ mulOnVanishing ρ f) ∈ psiBhOp ρ 0 := by
  rw [mem_psiBhOp_of_nonneg ρ le_rfl]
  refine ⟨fun _ ↦ mulOnVanishing ρ f, fun k hk ↦ ?_, fun _ _ ↦ by simp⟩
  have hk0 : k = 0 := by simpa using hk
  subst hk0; exact mulOnVanishing_mem_bDiffOpSubmodule ρ f

/-- An `h`-scaled smooth $\mathrm{b}$-vector field family lies in `psiBhOp ρ 1`. -/
theorem semiclassicalBVectorField_mem_psiBhOp
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    (fun h : ℝ ↦ (h : ℂ) • bVectorFieldOnVanishing ρ V hV) ∈ psiBhOp ρ 1 := by
  rw [mem_psiBhOp_of_nonneg ρ zero_le_one]
  refine ⟨fun k ↦ if k = 1 then bVectorFieldOnVanishing ρ V hV else 0, fun k _ ↦ ?_, fun h _ ↦ ?_⟩
  · dsimp only
    split_ifs with hk
    · subst hk; exact bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
    · exact Submodule.zero_mem _
  · simp

/-- Order monotonicity of the semiclassical $\mathrm{b}$-operator filtration `psiBhOp`. -/
theorem psiBhOp_mono {m m' : ℝ} (hmm' : m ≤ m') : psiBhOp ρ m ≤ psiBhOp ρ m' := by
  intro F hF
  by_cases hm : m < 0
  · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) 1, F h = 0 := (mem_psiBhOp_of_neg ρ hm).mp hF
    by_cases hm' : m' < 0
    · exact (mem_psiBhOp_of_neg ρ hm').mpr h0
    · rw [mem_psiBhOp_of_nonneg ρ (not_lt.mp hm')]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun h hh ↦ by simp [h0 h hh]⟩
  · have hm0 : 0 ≤ m := not_lt.mp hm
    have hm'0 : 0 ≤ m' := hm0.trans hmm'
    have hfl : ⌊m⌋₊ ≤ ⌊m'⌋₊ := Nat.floor_mono hmm'
    rw [mem_psiBhOp_of_nonneg ρ hm'0]
    refine ⟨fun k ↦ psiBhCoeff ρ m F k, fun k _ ↦ psiBhCoeff_mem ρ F k, fun h hh ↦ ?_⟩
    rw [psiBhOp_eq_sum_psiBhCoeff ρ hm0 hF hh]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hfl 1)) fun k _ hk ↦ ?_
    have hgt : ⌊m⌋₊ < k := Nat.lt_of_not_ge fun hle ↦
      hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [psiBhCoeff_eq_zero_of_gt ρ F hgt, smul_zero]

/-- Pointwise composition maps `psiBhOp ρ m₁ × psiBhOp ρ m₂` into `psiBhOp ρ (m₁ + m₂)`. -/
theorem comp_mem_psiBhOp {m₁ m₂ : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) :
    (fun h ↦ (F h).comp (G h)) ∈ psiBhOp ρ (m₁ + m₂) := by
  by_cases hm₁ : m₁ < 0
  · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) 1, (F h).comp (G h) = 0 := fun h hh ↦ by
      rw [(mem_psiBhOp_of_neg ρ hm₁).mp hF h hh, LinearMap.zero_comp]
    by_cases hsum : m₁ + m₂ < 0
    · exact (mem_psiBhOp_of_neg ρ hsum).mpr h0
    · rw [mem_psiBhOp_of_nonneg ρ (not_lt.mp hsum)]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun h hh ↦ by simp [h0 h hh]⟩
  by_cases hm₂ : m₂ < 0
  · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) 1, (F h).comp (G h) = 0 := fun h hh ↦ by
      rw [(mem_psiBhOp_of_neg ρ hm₂).mp hG h hh, LinearMap.comp_zero]
    by_cases hsum : m₁ + m₂ < 0
    · exact (mem_psiBhOp_of_neg ρ hsum).mpr h0
    · rw [mem_psiBhOp_of_nonneg ρ (not_lt.mp hsum)]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun h hh ↦ by simp [h0 h hh]⟩
  have hm₁0 : 0 ≤ m₁ := not_lt.mp hm₁
  have hm₂0 : 0 ≤ m₂ := not_lt.mp hm₂
  rw [mem_psiBhOp_of_nonneg ρ (add_nonneg hm₁0 hm₂0)]
  refine ⟨fun k ↦ ∑ p ∈ Finset.antidiagonal k,
      (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2),
    fun k _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_,
    fun h hh ↦ psiBh_comp_expansion ρ hm₁0 hm₂0 hF hG hh⟩
  rw [← Finset.mem_antidiagonal.mp hp]
  exact comp_mem_bDiffOpSubmodule ρ (psiBhCoeff_mem ρ F p.1) (psiBhCoeff_mem ρ G p.2)

/-- The `h⁻¹`-scaled commutator of orders `m₁, m₂` lies in `psiBhOp ρ (m₁ + m₂ - 1)`. -/
theorem comm_mem_psiBhOp {m₁ m₂ : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) :
    (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) ∈
      psiBhOp ρ (m₁ + m₂ - 1) := by
  by_cases hm₁ : m₁ < 0
  · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h)) = 0 := fun h hh ↦ by
      rw [(mem_psiBhOp_of_neg ρ hm₁).mp hF h hh, LinearMap.zero_comp, LinearMap.comp_zero,
        sub_self, smul_zero]
    by_cases hsum : m₁ + m₂ - 1 < 0
    · exact (mem_psiBhOp_of_neg ρ hsum).mpr h0
    · rw [mem_psiBhOp_of_nonneg ρ (not_lt.mp hsum)]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun h hh ↦ by simp [h0 h hh]⟩
  by_cases hm₂ : m₂ < 0
  · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h)) = 0 := fun h hh ↦ by
      rw [(mem_psiBhOp_of_neg ρ hm₂).mp hG h hh, LinearMap.zero_comp, LinearMap.comp_zero,
        sub_self, smul_zero]
    by_cases hsum : m₁ + m₂ - 1 < 0
    · exact (mem_psiBhOp_of_neg ρ hsum).mpr h0
    · rw [mem_psiBhOp_of_nonneg ρ (not_lt.mp hsum)]
      exact ⟨fun _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun h hh ↦ by simp [h0 h hh]⟩
  have hm₁0 : 0 ≤ m₁ := not_lt.mp hm₁
  have hm₂0 : 0 ≤ m₂ := not_lt.mp hm₂
  by_cases hsum : m₁ + m₂ - 1 < 0
  · rw [mem_psiBhOp_of_neg ρ hsum]
    have hfl₁ : ⌊m₁⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hfl₂ : ⌊m₂⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    intro h hh
    rw [psiBhOp_eq_sum_psiBhCoeff ρ hm₁0 hF hh, psiBhOp_eq_sum_psiBhCoeff ρ hm₂0 hG hh,
      hfl₁, hfl₂]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul]
    rw [comm_eq_zero_of_mem_bDiffOpSubmodule_zero (psiBhCoeff_mem ρ F 0) (psiBhCoeff_mem ρ G 0),
      smul_zero]
  · have hsum0 : 0 ≤ m₁ + m₂ - 1 := not_lt.mp hsum
    rw [mem_psiBhOp_of_nonneg ρ hsum0]
    refine ⟨fun k ↦ ∑ p ∈ Finset.antidiagonal (k + 1),
        ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
          (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1)),
      fun k _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_,
      fun h hh ↦ psiBh_comm_expansion ρ hm₁0 hm₂0 hF hG hh⟩
    have hadd : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
    have hm := comm_mem_bDiffOpSubmodule
      (psiBhCoeff_mem ρ (m := m₁) F p.1) (psiBhCoeff_mem ρ (m := m₂) G p.2)
    rwa [hadd, Nat.add_sub_cancel] at hm

/-- The zeroth coefficient of the constant identity family in `psiBhOp ρ 0` is `LinearMap.id`. -/
lemma psiBhCoeff_id :
    psiBhCoeff ρ 0 (fun _ : ℝ ↦ LinearMap.id) 0 = LinearMap.id :=
  psiBhCoeff_eq_of_eq ρ le_rfl (fun _ ↦ LinearMap.id)
    (fun k hk ↦ by
      have hk0 : k = 0 := by simpa using hk
      subst hk0; exact id_mem_bDiffOpSubmodule ρ)
    (fun _ _ ↦ by simp) 0 (by simp)

/-- The zeroth coefficient of `mulOnVanishing ρ f` in `psiBhOp ρ 0` is `mulOnVanishing ρ f`. -/
lemma psiBhCoeff_mulOnVanishing (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    psiBhCoeff ρ 0 (fun _ : ℝ ↦ mulOnVanishing ρ f) 0 = mulOnVanishing ρ f :=
  psiBhCoeff_eq_of_eq ρ le_rfl (fun _ ↦ mulOnVanishing ρ f)
    (fun k hk ↦ by
      have hk0 : k = 0 := by simpa using hk
      subst hk0; exact mulOnVanishing_mem_bDiffOpSubmodule ρ f)
    (fun _ _ ↦ by simp) 0 (by simp)

/-- Additivity of `psiBhCoeff ρ m` on `psiBhOp ρ m`. -/
lemma psiBhCoeff_add {m : ℝ}
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (hG : G ∈ psiBhOp ρ m) (k : ℕ) :
    psiBhCoeff ρ m (F + G) k = psiBhCoeff ρ m F k + psiBhCoeff ρ m G k := by
  by_cases hm : m < 0
  · simp [psiBhCoeff_eq_zero_of_neg ρ hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  by_cases hk : k ≤ ⌊m⌋₊
  · exact psiBhCoeff_eq_of_eq ρ hm0 (fun j ↦ psiBhCoeff ρ m F j + psiBhCoeff ρ m G j)
      (fun j _ ↦ Submodule.add_mem _ (psiBhCoeff_mem ρ F j) (psiBhCoeff_mem ρ G j))
      (fun h hh ↦ by
        simp only [Pi.add_apply, psiBhOp_eq_sum_psiBhCoeff ρ hm0 hF hh,
          psiBhOp_eq_sum_psiBhCoeff ρ hm0 hG hh, smul_add, Finset.sum_add_distrib]) k hk
  · have hgt : ⌊m⌋₊ < k := Nat.lt_of_not_ge hk
    simp [psiBhCoeff_eq_zero_of_gt ρ _ hgt]

/-- Scalar linearity of `psiBhCoeff ρ m` on `psiBhOp ρ m`. -/
lemma psiBhCoeff_smul {m : ℝ} (a : ℂ)
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (k : ℕ) :
    psiBhCoeff ρ m (a • F) k = a • psiBhCoeff ρ m F k := by
  by_cases hm : m < 0
  · simp [psiBhCoeff_eq_zero_of_neg ρ hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  by_cases hk : k ≤ ⌊m⌋₊
  · exact psiBhCoeff_eq_of_eq ρ hm0 (fun j ↦ a • psiBhCoeff ρ m F j)
      (fun j _ ↦ Submodule.smul_mem _ a (psiBhCoeff_mem ρ F j))
      (fun h hh ↦ by
        simp only [Pi.smul_apply, psiBhOp_eq_sum_psiBhCoeff ρ hm0 hF hh, Finset.smul_sum,
          smul_comm a]) k hk
  · have hgt : ⌊m⌋₊ < k := Nat.lt_of_not_ge hk
    simp [psiBhCoeff_eq_zero_of_gt ρ _ hgt]

/-- Cauchy-product formula for the coefficients of a composition in `psiBhOp`. -/
lemma psiBhCoeff_comp {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) {k : ℕ} (hk : k ≤ ⌊m₁ + m₂⌋₊) :
    psiBhCoeff ρ (m₁ + m₂) (fun h ↦ (F h).comp (G h)) k =
      ∑ p ∈ Finset.antidiagonal k, (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) :=
  psiBhCoeff_eq_of_eq ρ (add_nonneg hm₁ hm₂)
    (fun j ↦ ∑ p ∈ Finset.antidiagonal j, (psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2))
    (fun j _ ↦ Submodule.sum_mem _ fun p hp ↦ by
      rw [← Finset.mem_antidiagonal.mp hp]
      exact comp_mem_bDiffOpSubmodule ρ (psiBhCoeff_mem ρ F p.1) (psiBhCoeff_mem ρ G p.2))
    (fun h hh ↦ psiBh_comp_expansion ρ hm₁ hm₂ hF hG hh) k hk

/-- Coefficient formula for the `h⁻¹`-scaled commutator of two `psiBhOp` families. -/
lemma psiBhCoeff_comm {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hsum : 0 ≤ m₁ + m₂ - 1)
    {F G : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m₁) (hG : G ∈ psiBhOp ρ m₂) {k : ℕ} (hk : k ≤ ⌊m₁ + m₂ - 1⌋₊) :
    psiBhCoeff ρ (m₁ + m₂ - 1)
      (fun h : ℝ ↦ (h⁻¹ : ℂ) • ((F h).comp (G h) - (G h).comp (F h))) k =
      ∑ p ∈ Finset.antidiagonal (k + 1),
        ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
          (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1)) :=
  psiBhCoeff_eq_of_eq ρ hsum
    (fun j ↦ ∑ p ∈ Finset.antidiagonal (j + 1),
      ((psiBhCoeff ρ m₁ F p.1).comp (psiBhCoeff ρ m₂ G p.2) -
        (psiBhCoeff ρ m₂ G p.2).comp (psiBhCoeff ρ m₁ F p.1)))
    (fun j _ ↦ Submodule.sum_mem _ fun p hp ↦ by
      have hadd : p.1 + p.2 = j + 1 := Finset.mem_antidiagonal.mp hp
      have hm := comm_mem_bDiffOpSubmodule
        (psiBhCoeff_mem ρ (m := m₁) F p.1) (psiBhCoeff_mem ρ (m := m₂) G p.2)
      rwa [hadd, Nat.add_sub_cancel] at hm)
    (fun h hh ↦ psiBh_comm_expansion ρ hm₁ hm₂ hF hG hh) k hk

end PsiBhOp

namespace AdaptedAtlas

section FormalAdjointPsiBh

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- `A.formalAdjoint` preserves each order-`m` submodule `psiBhOp ρ m`. -/
theorem formalAdjoint_mem_psiBhOp {m : ℝ}
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) :
    A.formalAdjoint F ∈ psiBhOp ρ m := by
  by_cases hm : m < 0
  · rw [mem_psiBhOp_of_neg ρ hm]
    intro h hh
    rw [A.formalAdjoint_apply, (mem_psiBhOp_of_neg ρ hm).mp hF h hh, map_zero]
  · have hm0 : 0 ≤ m := not_lt.mp hm
    rw [mem_psiBhOp_of_nonneg ρ hm0]
    refine ⟨fun k ↦ A.opFormalAdjoint (psiBhCoeff ρ m F k),
      fun k _ ↦ A.opFormalAdjoint_mem_bDiffOpSubmodule (psiBhCoeff_mem ρ F k), fun h hh ↦ ?_⟩
    rw [A.formalAdjoint_apply, psiBhOp_eq_sum_psiBhCoeff ρ hm0 hF hh, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, map_pow, Complex.conj_ofReal]

/-- `psiBhCoeff` commutes with `A.formalAdjoint` and `A.opFormalAdjoint`. -/
lemma psiBhCoeff_formalAdjoint {m : ℝ}
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (k : ℕ) :
    psiBhCoeff ρ m (A.formalAdjoint F) k = A.opFormalAdjoint (psiBhCoeff ρ m F k) := by
  by_cases hm : m < 0
  · simp [psiBhCoeff_eq_zero_of_neg ρ hm]
  have hm0 : 0 ≤ m := not_lt.mp hm
  by_cases hk : k ≤ ⌊m⌋₊
  · exact psiBhCoeff_eq_of_eq ρ hm0 (fun j ↦ A.opFormalAdjoint (psiBhCoeff ρ m F j))
      (fun j _ ↦ A.opFormalAdjoint_mem_bDiffOpSubmodule (psiBhCoeff_mem ρ F j))
      (fun h hh ↦ by
        rw [A.formalAdjoint_apply, psiBhOp_eq_sum_psiBhCoeff ρ hm0 hF hh, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smulₛₗ, map_pow, Complex.conj_ofReal]) k hk
  · have hgt : ⌊m⌋₊ < k := Nat.lt_of_not_ge hk
    simp [psiBhCoeff_eq_zero_of_gt ρ _ hgt]

end FormalAdjointPsiBh

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
