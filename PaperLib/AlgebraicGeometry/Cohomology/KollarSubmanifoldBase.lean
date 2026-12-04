/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.Cohomology.KollarAnalyticMap
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.RingTheory.RingHom.StandardSmooth

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Smooth Complex Analytification and Projective Embedding Base Theory

This file equips the complex analytification `X.Analytification ℂ` of any smooth `ℂ`-scheme `X` of
relative dimension `d` with a canonical `d`-dimensional complex manifold structure
(`ChartedSpace (Fin d → ℂ) (X.Analytification ℂ)` and `IsManifold 𝓘(ℂ, Fin d → ℂ) r`), constructs
the comparison morphism of locally ringed spaces
`smoothAnalytificationComparison : holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)
⟶ X.toLocallyRingedSpace`, proves the homeomorphism
`cpnAnalytificationHomeomorph n` between `TauCeti.ComplexProjectiveSpace n` and
`(projectiveSpace ℂ n).Analytification ℂ`, and constructs the holomorphic map
`projectiveSubmanifoldMap j` and commuting comparison square
`projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison`.

The closed-immersion immersion/Kähler/stalk-surjectivity/stalk-kernel properties are proved in
`PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifold`.
-/

public section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

attribute [local instance] Scheme.Analytification.globalSectionsAlgebra

noncomputable section

/-! ### 1. Complex polynomial calculus and holomorphic inverse function theorem -/

section PolynomialCalculus

/-- Evaluating a multivariate complex polynomial is `C^r` (including complex analytic `r = ω`). -/
lemma contDiff_mvPolynomial_eval {ι : Type*} [Fintype ι] (r : ℕ∞ω)
    (P : MvPolynomial ι ℂ) :
    ContDiff ℂ r (fun z : ι → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using (contDiff_const (𝕜 := ℂ) (n := r) (c := a) (E := ι → ℂ))
  | add p q hp hq =>
    have heq : (fun z : ι → ℂ ↦ MvPolynomial.eval z (p + q)) =
        (fun z ↦ MvPolynomial.eval z p) + (fun z ↦ MvPolynomial.eval z q) :=
      funext fun _ ↦ map_add _ _ _
    exact heq ▸ hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℂ r (fun z : ι → ℂ ↦ z i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).contDiff
    have heq : (fun z : ι → ℂ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z ↦ MvPolynomial.eval z p) * (fun z ↦ z i) :=
      funext fun _ ↦ (MvPolynomial.eval_mul).trans (by rw [MvPolynomial.eval_X]; rfl)
    exact heq ▸ hp.mul hproj

/-- Explicit Fréchet derivative of evaluating a multivariate complex polynomial via `pderiv`. -/
lemma hasFDerivAt_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ)
    (z : ι → ℂ) :
    HasFDerivAt (fun w : ι → ℂ ↦ MvPolynomial.eval w P)
      (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i P)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hsum : (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.C a))) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) = 0 := by
      ext v; simp
    rw [hsum]
    simpa [MvPolynomial.eval_C] using (hasFDerivAt_const (𝕜 := ℂ) (c := a) (x := z))
  | add p q hp hq =>
    have hsum : (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i (p + q))) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) =
        (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i p)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) +
        (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i q)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
      ext v; simp [Finset.sum_add_distrib, add_mul]
    have heq : (fun w : ι → ℂ ↦ MvPolynomial.eval w (p + q)) =
        (fun w ↦ MvPolynomial.eval w p) + (fun w ↦ MvPolynomial.eval w q) :=
      funext fun _ ↦ map_add _ _ _
    rw [hsum, heq]
    exact hp.add hq
  | mul_X p j hp =>
    have hproj : HasFDerivAt (fun w : ι → ℂ ↦ w j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).hasFDerivAt
    have hsum : (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i (p * MvPolynomial.X j))) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) =
        (MvPolynomial.eval z p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j +
        (z j) • (∑ i : ι, (MvPolynomial.eval z (MvPolynomial.pderiv i p)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) := by
      ext v
      simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
        Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X,
        Pi.single_apply, smul_eq_mul, Finset.mul_sum]
      have hdelta : (∑ i : ι, MvPolynomial.eval z p *
          (MvPolynomial.eval z (if j = i then (1 : MvPolynomial ι ℂ) else 0)) * v i) =
          MvPolynomial.eval z p * v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc ∑ i : ι, (MvPolynomial.eval z p *
            MvPolynomial.eval z (if j = i then (1 : MvPolynomial ι ℂ) else 0) +
            z j * MvPolynomial.eval z (MvPolynomial.pderiv i p)) * v i
          = (∑ i : ι, MvPolynomial.eval z p *
              MvPolynomial.eval z (if j = i then (1 : MvPolynomial ι ℂ) else 0) * v i) +
            (∑ i : ι, z j * (MvPolynomial.eval z (MvPolynomial.pderiv i p) * v i)) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [hdelta]
    rw [hsum]
    have hmul := hp.mul hproj
    have heq : (fun w : ι → ℂ ↦ MvPolynomial.eval w (p * MvPolynomial.X j)) =
        (fun w ↦ MvPolynomial.eval w p) * (fun w ↦ w j) :=
      funext fun _ ↦ (MvPolynomial.eval_mul).trans (by rw [MvPolynomial.eval_X]; rfl)
    rw [heq]; exact hmul

/-- Holomorphic inverse function theorem: a `C^ω` map `f : E → F` between finite-dimensional
complex normed spaces with invertible derivative at `a` restricts to an `OpenPartialHomeomorph`
whose forward and inverse maps are both `C^ω`. -/
lemma exists_openPartialHomeomorph_analytic_of_contDiffAt
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {f' : E ≃L[ℂ] F} {a : E}
    (hf : ContDiffAt ℂ ω f a) (hf' : HasFDerivAt f (f' : E →L[ℂ] F) a) :
    ∃ Φ : OpenPartialHomeomorph E F,
      a ∈ Φ.source ∧ (∀ x ∈ Φ.source, Φ x = f x) ∧
      ContDiffOn ℂ ω Φ.symm Φ.target ∧ ContDiffOn ℂ ω Φ Φ.source := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have h1 : ContDiffAt ℂ 1 f a := hf.of_le le_top
  let Φ₀ := h1.toOpenPartialHomeomorph f hf' one_ne_zero
  have hsymm1 : ContDiffAt ℂ 1 Φ₀.symm (f a) :=
    h1.to_localInverse hf' one_ne_zero
  obtain ⟨O₁, hO₁_sub, hO₁_open, hfa_O₁⟩ :=
    eventually_nhds_iff.mp (hsymm1.eventually (by simp : (1 : WithTop ℕ∞) ≠ ∞))
  obtain ⟨U₁, hU₁_sub, hU₁_open, ha_U₁⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  let O : Set F := Φ₀.target ∩ O₁ ∩ Φ₀.symm ⁻¹' (Φ₀.source ∩ U₁)
  have hO_open : IsOpen O := by
    have h1o := Φ₀.symm.continuousOn_toFun.isOpen_inter_preimage Φ₀.open_target
      (Φ₀.open_source.inter hU₁_open)
    have hOeq : O = (Φ₀.target ∩ O₁) ∩ (Φ₀.symm.source ∩ Φ₀.symm ⁻¹' (Φ₀.source ∩ U₁)) := by
      ext y; simp only [O, OpenPartialHomeomorph.symm_source, Set.mem_inter_iff]; tauto
    rw [hOeq]; exact (Φ₀.open_target.inter hO₁_open).inter h1o
  have hfa_O : f a ∈ O := by
    have ha_src : a ∈ Φ₀.source := h1.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
    refine ⟨⟨?_, hfa_O₁⟩, ?_⟩
    · simpa [Φ₀] using Φ₀.map_source ha_src
    · change Φ₀.symm (f a) ∈ Φ₀.source ∩ U₁
      have hΦa : Φ₀ a = f a := rfl
      rw [← hΦa, Φ₀.left_inv ha_src]
      exact ⟨ha_src, ha_U₁⟩
  let S : Set E := Φ₀.source ∩ Φ₀ ⁻¹' O
  have hS_open : IsOpen S := Φ₀.continuousOn_toFun.isOpen_inter_preimage Φ₀.open_source hO_open
  let Φ := Φ₀.restrOpen S hS_open
  have hΦ_target : Φ.target = O := by
    ext y; simp only [Φ, S]
    refine ⟨fun ⟨hy, _, hfy⟩ ↦ ?_, fun hy ↦ ⟨hy.1.1, hy.2.1, ?_⟩⟩
    · change Φ₀ (Φ₀.symm y) ∈ O at hfy; rwa [Φ₀.right_inv hy] at hfy
    · change Φ₀ (Φ₀.symm y) ∈ O; rwa [Φ₀.right_inv hy.1.1]
  have hsymm_diff : DifferentiableOn ℂ Φ.symm Φ.target := fun y hy ↦ by
    rw [hΦ_target] at hy
    exact ((hO₁_sub y hy.1.2).differentiableAt one_ne_zero).differentiableWithinAt
  have hsymm_omega : ContDiffOn ℂ ω Φ.symm Φ.target :=
    hsymm_diff.contDiffOn_of_finiteDimensional Φ.open_target
  have hfwd_omega : ContDiffOn ℂ ω Φ Φ.source := by
    intro x hx
    have hxU₁ : x ∈ U₁ := by
      have hxO : Φ₀ x ∈ O := hx.2.2
      have hinv := Φ₀.left_inv hx.1
      have hmem : Φ₀.symm (Φ₀ x) ∈ U₁ := hxO.2.2
      rwa [hinv] at hmem
    exact ((hU₁_sub x hxU₁).contDiffWithinAt).congr
      (fun y _ ↦ by change Φ₀ y = f y; rfl) (by change Φ₀ x = f x; rfl)
  have ha_src : a ∈ Φ₀.source := h1.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  exact ⟨Φ, ⟨ha_src, ha_src, by simpa [Φ₀] using hfa_O⟩, fun _ _ ↦ rfl, hsymm_omega, hfwd_omega⟩

end PolynomialCalculus

/-! ### 2. Complex manifold structure on `X.Analytification ℂ` -/

section SmoothAnalytification

private lemma opens_eq_top_of_nonempty_specComplex {U : (Spec (.of ℂ)).Opens}
    (h : (U : Set (Spec (.of ℂ))).Nonempty) : U = ⊤ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨y, hy⟩ := h
  rwa [Subsingleton.elim x y]

/-- `V.topIso.inv` agrees with `V.ι.appLE V ⊤ _`. -/
lemma opens_topIso_inv_eq_appLE {X : Scheme.{0}} (V : X.Opens) :
    V.topIso.inv = V.ι.appLE V ⊤ (fun _ _ ↦ by change V.ι _ ∈ V; exact Subtype.prop _) := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; congr 1

/-- `f.appLE ⊤ ⊤ e` equals `f.appTop`. -/
lemma appLE_top_top {X Y : Scheme.{0}} (f : X ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have hid : X.presheaf.map (homOfLE e).op = 𝟙 (X.presheaf.obj (op ⊤)) := X.presheaf.map_id (op ⊤)
  exact (congrArg (f.app ⊤ ≫ ·) hid).trans (Category.comp_id _)

/-- Standard smoothness of relative dimension `d` on a nonempty open `V ⊆ X` over `Spec ℂ`
transfers to `Algebra.IsStandardSmoothOfRelativeDimension d ℂ Γ(V, ⊤)`. -/
lemma isStandardSmoothOfRelativeDimension_globalSections_open
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
    {U : (Spec (.of ℂ)).Opens} {V : X.Opens} {x : X} (hx : x ∈ V)
    (e : V ≤ (X ↘ Spec (.of ℂ)) ⁻¹ᵁ U)
    (hsm : RingHom.IsStandardSmoothOfRelativeDimension d ((X ↘ Spec (.of ℂ)).appLE U V e).hom) :
    Algebra.IsStandardSmoothOfRelativeDimension d ℂ Γ((V : Scheme.{0}), ⊤) := by
  have hU_top : U = ⊤ := opens_eq_top_of_nonempty_specComplex ⟨(X ↘ Spec (.of ℂ)) x, e hx⟩
  subst hU_top
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have halg : algebraMap ℂ Γ((V : Scheme.{0}), ⊤) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (V.ι ≫ (X ↘ Spec (.of ℂ))).appTop).hom := rfl
  rw [halg]
  have hcomm : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (V.ι ≫ (X ↘ Spec (.of ℂ))).appTop =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (X ↘ Spec (.of ℂ)).appLE ⊤ V e ≫ V.topIso.inv := by
    rw [opens_topIso_inv_eq_appLE V, Scheme.Hom.appLE_comp_appLE, appLE_top_top]
  rw [hcomm, CommRingCat.hom_comp, CommRingCat.hom_comp]
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension d
      (((X ↘ Spec (.of ℂ)).appLE ⊤ V e).hom.comp
        ((Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.toRingHom)) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ _ hsm
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _
    V.topIso.symm.commRingCatIsoToRingEquiv h1

/-- Local smooth coordinate chart on `X.Analytification ℂ` arising from a submersive presentation
`P` of relative dimension `d` on an affine open `V ⊆ X`. -/
structure LocalSmoothChart (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ) where
  /-- Affine open neighborhood in `X`. -/
  V : X.Opens
  hV : IsAffineOpen V
  /-- Generator index type for the submersive presentation on `V`. -/
  ι : Type
  /-- Relation index type for the submersive presentation on `V`. -/
  σ : Type
  /-- Finiteness instance on the generator index type `ι`. -/
  instFintypeι : Fintype ι
  /-- Finiteness instance on the relation index type `σ`. -/
  instFintypeσ : Fintype σ
  /-- Decidable equality on the generator index type `ι`. -/
  instDecEqι : DecidableEq ι
  /-- Decidable equality on the relation index type `σ`. -/
  instDecEqσ : DecidableEq σ
  /-- Submersive presentation of `Γ(V, ⊤)` over `ℂ`. -/
  P : Algebra.SubmersivePresentation ℂ Γ((V : Scheme.{0}), ⊤) ι σ
  hdim : P.dimension = d
  /-- Splitting of generators into `d` free coordinates and `σ` dependent coordinates. -/
  coordEquiv : (Fin d ⊕ σ) ≃ ι
  coordEquiv_inr : ∀ j : σ, coordEquiv (Sum.inr j) = P.map j
  /-- Analytic coordinate chart on `X.Analytification ℂ`. -/
  chart : OpenPartialHomeomorph (X.Analytification ℂ) (Fin d → ℂ)
  source_subset_range : chart.source ⊆ Set.range (V.ι.analytificationMap (K := ℂ))
  chart_toFun_eq : ∀ q : (V : Scheme.{0}).Analytification ℂ,
    V.ι.analytificationMap q ∈ chart.source →
    ∀ r : Fin d, chart (V.ι.analytificationMap q) r = q.evalTop (P.val (coordEquiv (Sum.inl r)))
  /-- Holomorphic implicit-function lift of the chart inverse to all presentation coordinates. -/
  ψ : (Fin d → ℂ) → (ι → ℂ)
  contDiffOn_ψ : ContDiffOn ℂ ω ψ chart.target
  chart_symm_eval_val : ∀ u ∈ chart.target,
    ∃ q : (V : Scheme.{0}).Analytification ℂ,
      chart.symm u = V.ι.analytificationMap q ∧ ∀ i : ι, q.evalTop (P.val i) = ψ u i
  ψ_free : ∀ u ∈ chart.target, ∀ r : Fin d, ψ u (coordEquiv (Sum.inl r)) = u r
  ψ_rel : ∀ u ∈ chart.target, ∀ j : σ, MvPolynomial.eval (ψ u) (P.relation j) = 0
  jacobi_inj : ∀ u ∈ chart.target, ∀ w : ι → ℂ,
    (∀ r : Fin d, w (coordEquiv (Sum.inl r)) = 0) →
    (∀ j : σ, ∑ i : ι, MvPolynomial.eval (ψ u) (MvPolynomial.pderiv i (P.relation j)) * w i = 0) →
    w = 0

attribute [local instance] LocalSmoothChart.instFintypeι LocalSmoothChart.instFintypeσ
  LocalSmoothChart.instDecEqι LocalSmoothChart.instDecEqσ

/-- Construct a `LocalSmoothChart` on `X.Analytification ℂ` around `V.ι.analytificationMap q₀`
from a submersive presentation `P` of `Γ(V, ⊤)` of relative dimension `d`. -/
lemma exists_localSmoothChart_of_submersivePresentation
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
    (V : X.Opens) (hV : IsAffineOpen V)
    {ι σ : Type} [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation ℂ Γ((V : Scheme.{0}), ⊤) ι σ)
    (hdim : P.dimension = d) (q₀ : (V : Scheme.{0}).Analytification ℂ) :
    ∃ L : LocalSmoothChart X d,
      L.V = V ∧ V.ι.analytificationMap q₀ ∈ L.chart.source := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : IsAffine (V : Scheme.{0}) := hV
  have halg : algebraMap ℂ Γ((V : Scheme.{0}), ⊤) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((V : Scheme.{0}) ↘ Spec (.of ℂ)).appTop).hom := rfl
  let τ := { i : ι // i ∉ Set.range P.map }
  let eRange : σ ≃ Set.range P.map := Equiv.ofInjective P.map P.map_inj
  have hcard_range : Fintype.card (Set.range P.map) = Fintype.card σ :=
    Fintype.card_congr eRange.symm
  have hcard_le : Fintype.card σ ≤ Fintype.card ι := Fintype.card_le_of_injective P.map P.map_inj
  have hcard_compl : Fintype.card τ + Fintype.card (Set.range P.map) = Fintype.card ι := by
    have h := Fintype.card_subtype_compl (fun i : ι ↦ i ∈ Set.range P.map)
    have hle : Fintype.card (Set.range P.map) ≤ Fintype.card ι := hcard_range ▸ hcard_le
    change Fintype.card τ = Fintype.card ι - Fintype.card (Set.range P.map) at h; omega
  have hcard_τ : Fintype.card τ = d := by
    have h1 : Fintype.card ι - Fintype.card σ = d := by
      simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hdim
    omega
  let eFree : τ ≃ Fin d := Fintype.equivFinOfCardEq hcard_τ
  let coordEquiv : (Fin d ⊕ σ) ≃ ι :=
    ((Equiv.sumComm (Fin d) σ).trans (Equiv.sumCongr eRange eFree.symm)).trans
      (Equiv.sumCompl (· ∈ Set.range P.map))
  have hcoord_inr : ∀ j : σ, coordEquiv (Sum.inr j) = P.map j := fun j ↦ by
    simp only [coordEquiv, Equiv.trans_apply, Equiv.sumComm_apply, Equiv.sumCongr_apply,
      Sum.swap_inr, Sum.map_inl, eRange, Equiv.ofInjective_apply]; rfl
  have hcoord_inl : ∀ r : Fin d, coordEquiv (Sum.inl r) = (eFree.symm r).1 := fun r ↦ by
    simp only [coordEquiv, Equiv.trans_apply, Equiv.sumComm_apply, Equiv.sumCongr_apply,
      Sum.swap_inl, Sum.map_inr]; rfl
  let coordMap : (V : Scheme.{0}).Analytification ℂ → (ι → ℂ) := fun q i ↦ q.evalTop (P.val i)
  have hcoord_cont : Continuous coordMap :=
    continuous_pi fun i ↦ Scheme.Analytification.continuous_evalTop (P.val i)
  have hcoord_inj : Function.Injective coordMap := fun q₁ q₂ h ↦ by
    apply Scheme.Analytification.evalTop_injective_of_isAffine
    have hAlg : q₁.evalTopAlgHom halg = q₂.evalTopAlgHom halg := by
      ext s; rw [← P.aeval_val_σ s]
      have h1 : (q₁.evalTopAlgHom halg).comp (MvPolynomial.aeval P.val) =
          (q₂.evalTopAlgHom halg).comp (MvPolynomial.aeval P.val) :=
        MvPolynomial.algHom_ext fun i ↦ by simpa [coordMap] using congrFun h i
      exact DFunLike.congr_fun h1 (P.σ s)
    exact congrArg AlgHom.toRingHom hAlg
  have hcoord_emb : Topology.IsEmbedding coordMap := by
    refine ⟨Topology.IsInducing.of_comp hcoord_cont
      (continuous_pi fun s : Γ((V : Scheme.{0}), ⊤) ↦
        (contDiff_mvPolynomial_eval ∞ (P.σ s)).continuous) ?_, hcoord_inj⟩
    have hcomp : ((fun (z : ι → ℂ) (s : Γ((V : Scheme.{0}), ⊤)) ↦ MvPolynomial.eval z (P.σ s)) ∘
        coordMap) = fun q s ↦ q.evalTop s := by
      ext q s; change MvPolynomial.eval (coordMap q) (P.σ s) = q.evalTopAlgHom halg s
      conv_rhs => rw [← P.aeval_val_σ s]
      rw [← MvPolynomial.aeval_eq_eval]
      exact (MvPolynomial.comp_aeval_apply P.val (q.evalTopAlgHom halg) (P.σ s)).symm
    rw [hcomp]
    exact (Scheme.Analytification.isEmbedding_evalTop_of_isAffine (K := ℂ)
      (X := (V : Scheme.{0}))).toIsInducing
  let relFun : (ι → ℂ) → (σ → ℂ) := fun z j ↦ MvPolynomial.eval z (P.relation j)
  let freeProj : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun r : Fin d ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (coordEquiv (Sum.inl r))
  let adaptMap : (ι → ℂ) → (Fin d → ℂ) × (σ → ℂ) := fun z ↦ (freeProj z, relFun z)
  have hcoord_rel : ∀ q : (V : Scheme.{0}).Analytification ℂ, relFun (coordMap q) = 0 := fun q ↦ by
    ext j; change MvPolynomial.eval (coordMap q) (P.relation j) = 0
    have hcm : coordMap q = fun i ↦ q.evalTopAlgHom halg (P.val i) := rfl
    rw [← MvPolynomial.aeval_eq_eval, hcm,
      ← MvPolynomial.comp_aeval_apply P.val (q.evalTopAlgHom halg) (P.relation j),
      P.aeval_val_relation j, map_zero]
  have hrange_coord : Set.range coordMap = { z : ι → ℂ | relFun z = 0 } := by
    ext z; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hcoord_rel q, fun hz ↦ ?_⟩
    have hker : P.ker ≤ RingHom.ker (MvPolynomial.aeval z).toRingHom := by
      rw [← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩; change MvPolynomial.aeval z (P.relation j) = 0
      rw [MvPolynomial.aeval_eq_eval]; exact congrFun hz j
    let φ_quot : P.Quotient →ₐ[ℂ] ℂ :=
      Ideal.Quotient.liftₐ P.ker (MvPolynomial.aeval z) fun _ hp ↦ hker hp
    let φ : Γ((V : Scheme.{0}), ⊤) →ₐ[ℂ] ℂ :=
      φ_quot.comp (P.quotientEquiv.symm.restrictScalars ℂ).toAlgHom
    refine ⟨(Scheme.Analytification.evalTopAlgHomEquiv halg).symm φ, funext fun i ↦ ?_⟩
    change ((Scheme.Analytification.evalTopAlgHomEquiv halg).symm φ).evalTop (P.val i) = z i
    rw [Scheme.Analytification.evalTop_evalTopAlgHomEquiv_symm]
    have hmk : P.quotientEquiv.symm (P.val i) = Ideal.Quotient.mk P.ker (MvPolynomial.X i) := by
      apply P.quotientEquiv.injective
      rw [AlgEquiv.apply_symm_apply, Algebra.Presentation.quotientEquiv_mk]
      simp [Algebra.Generators.algebraMap_apply]
    change φ_quot (P.quotientEquiv.symm (P.val i)) = z i
    rw [hmk]; exact (Ideal.Quotient.liftₐ_apply P.ker (MvPolynomial.aeval z) _ _).trans
      (MvPolynomial.aeval_X z i)
  have hjac_inj_at : ∀ (q : (V : Scheme.{0}).Analytification ℂ) (v : ι → ℂ),
      (∀ r : Fin d, v (coordEquiv (Sum.inl r)) = 0) →
      (∀ j : σ, ∑ i : ι, MvPolynomial.eval (coordMap q)
          (MvPolynomial.pderiv i (P.relation j)) * v i = 0) → v = 0 := by
    intro q v hfree0 hrel0
    have hv_free : ∀ i : ι, i ∉ Set.range P.map → v i = 0 := fun i hi ↦ by
      have hri : coordEquiv (Sum.inl (eFree ⟨i, hi⟩)) = i := by rw [hcoord_inl]; simp
      rw [← hri]; exact hfree0 _
    let M : Matrix σ σ ℂ := (MvPolynomial.eval (coordMap q)).mapMatrix P.jacobiMatrix
    have hdet_ne : M.det ≠ 0 := by
      have hdet_eq : M.det = q.evalTopAlgHom halg P.jacobian := by
        rw [P.jacobian_eq_jacobiMatrix_det, ← RingHom.map_det, Algebra.Generators.algebraMap_apply]
        have hcm : coordMap q = fun i ↦ q.evalTopAlgHom halg (P.val i) := rfl
        rw [← MvPolynomial.aeval_eq_eval, hcm,
          ← MvPolynomial.comp_aeval_apply P.val (q.evalTopAlgHom halg)]
      rw [hdet_eq]; exact (P.jacobian_isUnit.map (q.evalTopAlgHom halg)).ne_zero
    have hMt_mul : Mᵀ.mulVec (fun k : σ ↦ v (P.map k)) = 0 := by
      ext j; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hrel0 j,
        ← Equiv.sum_comp coordEquiv, Fintype.sum_sum_type]
      have hleft : (∑ r : Fin d, MvPolynomial.eval (coordMap q)
          (MvPolynomial.pderiv (coordEquiv (Sum.inl r)) (P.relation j)) *
            v (coordEquiv (Sum.inl r))) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hfree0 r, mul_zero]
      rw [hleft, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [hcoord_inr, M, Matrix.transpose_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, P.jacobiMatrix_apply]
    obtain ⟨N, hN⟩ : IsUnit Mᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]; exact hdet_ne
    have hvec : (fun k : σ ↦ v (P.map k)) = 0 := by
      have hmul : (↑N⁻¹ : Matrix σ σ ℂ) * Mᵀ = 1 := by rw [← hN]; exact Units.inv_mul N
      calc (fun k : σ ↦ v (P.map k))
          = (1 : Matrix σ σ ℂ).mulVec _ := (Matrix.one_mulVec _).symm
        _ = ((↑N⁻¹ : Matrix σ σ ℂ) * Mᵀ).mulVec _ := by rw [hmul]
        _ = (↑N⁻¹ : Matrix σ σ ℂ).mulVec (Mᵀ.mulVec _) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMt_mul, Matrix.mulVec_zero]
    funext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨k, rfl⟩ := hi; exact congrFun hvec k
    · exact hv_free i hi
  set z₀ : ι → ℂ := coordMap q₀
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) × (σ → ℂ) :=
    freeProj.prod (ContinuousLinearMap.pi fun j : σ ↦
      ∑ i : ι, (MvPolynomial.eval z₀ (MvPolynomial.pderiv i (P.relation j))) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)
  have hadapt_deriv : HasFDerivAt adaptMap L z₀ :=
    freeProj.hasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun j ↦
      hasFDerivAt_mvPolynomial_eval (P.relation j) z₀)
  have hadapt_omega : ContDiff ℂ ω adaptMap :=
    freeProj.contDiff.prodMk (contDiff_pi.mpr fun j ↦ contDiff_mvPolynomial_eval ω (P.relation j))
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro v hv
    refine hjac_inj_at q₀ v (fun r ↦ congrFun (congrArg Prod.fst hv) r) fun j ↦ ?_
    simpa only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply] using
      congrFun (congrArg Prod.snd hv) j
  have hfinrank : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((Fin d → ℂ) × (σ → ℂ)) := by
    simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_fin]; omega
  let L_equiv : (ι → ℂ) ≃L[ℂ] (Fin d → ℂ) × (σ → ℂ) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_inj)
      (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hL_inj))
  obtain ⟨Φ, hz₀_Φ, hΦ_eq, hΦ_symm_omega, _⟩ :=
    exists_openPartialHomeomorph_analytic_of_contDiffAt (f' := L_equiv) hadapt_omega.contDiffAt
      hadapt_deriv
  let U₁ : Set (Fin d → ℂ) := { u | (u, (0 : σ → ℂ)) ∈ Φ.target }
  have hU₁_open : IsOpen U₁ := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  let ψ : (Fin d → ℂ) → (ι → ℂ) := fun u ↦ Φ.symm (u, 0)
  have hψ_omega : ContDiffOn ℂ ω ψ U₁ :=
    hΦ_symm_omega.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu ↦ hu
  have hψ_mem : ∀ u ∈ U₁, ψ u ∈ Φ.source ∧ freeProj (ψ u) = u ∧ relFun (ψ u) = 0 := fun u hu ↦ by
    have hsrc : ψ u ∈ Φ.source := Φ.map_target hu
    have hr := Φ.right_inv hu; rw [hΦ_eq _ hsrc] at hr
    exact ⟨hsrc, congrArg Prod.fst hr, congrArg Prod.snd hr⟩
  have hfree_mem : ∀ z ∈ Φ.source, relFun z = 0 → freeProj z ∈ U₁ ∧ ψ (freeProj z) = z :=
    fun z hz hrel ↦ by
      have hΦz : Φ z = (freeProj z, 0) := by rw [hΦ_eq z hz, ← hrel]
      refine ⟨by change (freeProj z, (0 : σ → ℂ)) ∈ Φ.target; rw [← hΦz]; exact Φ.map_source hz,
        ?_⟩
      change Φ.symm (freeProj z, 0) = z; rw [← hΦz]; exact Φ.left_inv hz
  let eV := V.ι.analytificationMap (K := ℂ)
  have heV_open : Topology.IsOpenEmbedding eV := V.ι.isOpenEmbedding_analytificationMap
  let src : Set (X.Analytification ℂ) := eV '' (coordMap ⁻¹' Φ.source)
  have hsrc_open : IsOpen src := heV_open.isOpenMap _ (Φ.open_source.preimage hcoord_cont)
  have hlift_ex : ∀ u ∈ U₁, ∃ q : (V : Scheme.{0}).Analytification ℂ, coordMap q = ψ u :=
    fun u hu ↦ by
      change ψ u ∈ Set.range coordMap
      rw [hrange_coord]
      exact (hψ_mem u hu).2.2
  let toFun : X.Analytification ℂ → (Fin d → ℂ) := fun p ↦
    if hp : p ∈ Set.range eV then freeProj (coordMap hp.choose) else 0
  let invFun : (Fin d → ℂ) → X.Analytification ℂ := fun u ↦
    if hu : u ∈ U₁ then eV (hlift_ex u hu).choose else eV q₀
  have htoFun_eV : ∀ q : (V : Scheme.{0}).Analytification ℂ,
      toFun (eV q) = freeProj (coordMap q) := fun q ↦ by
    have hp : eV q ∈ Set.range eV := ⟨q, rfl⟩
    simp only [toFun, hp, ↓reduceDIte]; rw [heV_open.injective hp.choose_spec]
  let c : OpenPartialHomeomorph (X.Analytification ℂ) (Fin d → ℂ) :=
    { toFun := toFun, invFun := invFun, source := src, target := U₁
      open_source := hsrc_open, open_target := hU₁_open
      map_source' := by
        rintro _ ⟨q, hq, rfl⟩; rw [htoFun_eV]; exact (hfree_mem _ hq (hcoord_rel q)).1
      map_target' := fun u hu ↦ by
        simp only [invFun, hu, ↓reduceDIte]
        exact ⟨(hlift_ex u hu).choose, by
          change coordMap _ ∈ Φ.source
          rw [(hlift_ex u hu).choose_spec]; exact (hψ_mem u hu).1, rfl⟩
      left_inv' := by
        rintro _ ⟨q, hq, rfl⟩; rw [htoFun_eV]
        have hu := (hfree_mem (coordMap q) hq (hcoord_rel q)).1
        simp only [invFun, hu, ↓reduceDIte]; congr 1
        exact hcoord_inj ((hlift_ex _ hu).choose_spec.trans (hfree_mem _ hq (hcoord_rel q)).2)
      right_inv' := fun u hu ↦ by
        simp only [invFun, hu, ↓reduceDIte, htoFun_eV, (hlift_ex u hu).choose_spec]
        exact (hψ_mem u hu).2.1
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : src → (V : Scheme.{0}).Analytification ℂ := fun p ↦
          heV_open.toIsEmbedding.toHomeomorph.symm ⟨p.1, by obtain ⟨q, _, hq⟩ := p.2; exact ⟨q, hq⟩⟩
        have hg_cont : Continuous g :=
          heV_open.toIsEmbedding.toHomeomorph.symm.continuous.comp
            (continuous_subtype_val.subtype_mk _)
        refine (freeProj.continuous.comp (hcoord_cont.comp hg_cont)).congr fun p ↦ ?_
        obtain ⟨q, -, hpq⟩ := p.2
        have hgp : g p = q := heV_open.injective ((congrArg Subtype.val
          (heV_open.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨p.1, ⟨q, hpq⟩⟩)).trans hpq.symm)
        change freeProj (coordMap (g p)) = toFun p.1; rw [hgp, ← hpq, htoFun_eV]
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        let f₁ : U₁ → Set.range coordMap := fun u ↦ ⟨ψ u.1, by
          rw [hrange_coord]; exact (hψ_mem u.1 u.2).2.2⟩
        have hf₁_cont : Continuous f₁ :=
          (continuousOn_iff_continuous_domRestrict.mp hψ_omega.continuousOn).subtype_mk _
        refine (heV_open.continuous.comp
          (hcoord_emb.toHomeomorph.symm.continuous.comp hf₁_cont)).congr fun u ↦ ?_
        change eV (hcoord_emb.toHomeomorph.symm (f₁ u)) = invFun u.1
        simp only [invFun, u.2, ↓reduceDIte]; congr 1
        exact hcoord_inj ((congrArg Subtype.val
          (hcoord_emb.toHomeomorph.apply_symm_apply (f₁ u))).trans
            (hlift_ex u.1 u.2).choose_spec.symm) }
  have hsrc_sub : c.source ⊆ Set.range eV := by rintro _ ⟨q, _, hq⟩; exact ⟨q, hq⟩
  have hto_eq : ∀ q : (V : Scheme.{0}).Analytification ℂ, eV q ∈ c.source →
      ∀ r : Fin d, c (eV q) r = q.evalTop (P.val (coordEquiv (Sum.inl r))) :=
    fun q _ r ↦ by change toFun (eV q) r = _; rw [htoFun_eV]; rfl
  have hsymm_ev : ∀ u ∈ c.target, ∃ q : (V : Scheme.{0}).Analytification ℂ,
      c.symm u = eV q ∧ ∀ i : ι, q.evalTop (P.val i) = ψ u i := fun u hu ↦ by
    have hu' : u ∈ U₁ := hu
    refine ⟨(hlift_ex u hu').choose, ?_, fun i ↦ congrFun (hlift_ex u hu').choose_spec i⟩
    change invFun u = _; simp only [invFun, hu', ↓reduceDIte]
  let Lchart : LocalSmoothChart X d :=
    { V := V, hV := hV, ι := ι, σ := σ, instFintypeι := ‹Fintype ι›,
      instFintypeσ := ‹Fintype σ›, instDecEqι := Classical.decEq ι, instDecEqσ := Classical.decEq σ,
      P := P, hdim := hdim, coordEquiv := coordEquiv, coordEquiv_inr := hcoord_inr, chart := c,
      source_subset_range := hsrc_sub, chart_toFun_eq := hto_eq,
      ψ := ψ, contDiffOn_ψ := hψ_omega, chart_symm_eval_val := hsymm_ev,
      ψ_free := fun u hu r ↦ congrFun (hψ_mem u hu).2.1 r,
      ψ_rel := fun u hu j ↦ congrFun (hψ_mem u hu).2.2 j,
      jacobi_inj := fun u hu w hfree0 hrel0 ↦ hjac_inj_at (hlift_ex u hu).choose w hfree0
        (by simpa [(hlift_ex u hu).choose_spec] using hrel0) }
  exact ⟨Lchart, rfl, ⟨q₀, hz₀_Φ, rfl⟩⟩

private lemma exists_localSmoothChart {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p₀ : X.Analytification ℂ) :
    ∃ L : LocalSmoothChart X d, p₀ ∈ L.chart.source := by
  obtain ⟨U, _, V, hV, hpV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := X ↘ Spec (.of ℂ)) p₀.toScheme
  have hSm : Algebra.IsStandardSmoothOfRelativeDimension d ℂ Γ((V : Scheme.{0}), ⊤) :=
    isStandardSmoothOfRelativeDimension_globalSections_open hpV e hstd
  obtain ⟨ι, σ, hFinσ, hFinι, P, hdim⟩ := hSm.out
  obtain ⟨q₀, hq₀⟩ : p₀ ∈ Set.range (V.ι.analytificationMap (K := ℂ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, Scheme.Opens.opensRange_ι]; exact hpV
  obtain ⟨L, -, hp₀⟩ := exists_localSmoothChart_of_submersivePresentation V hV P hdim q₀
  exact ⟨L, hq₀ ▸ hp₀⟩

/-- Congruence of `evalSection` under equality of analytic points. -/
lemma evalSection_eq_of_eq {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {p₁ p₂ : X.Analytification ℂ} (hp : p₁ = p₂) (W : X.Opens)
    (h₁ : ⊤ ≤ p₁.hom ⁻¹ᵁ W) (h₂ : ⊤ ≤ p₂.hom ⁻¹ᵁ W) (s : Γ(X, W)) :
    p₁.evalSection W h₁ s = p₂.evalSection W h₂ s := by subst hp; rfl

/-- Naturality of `evalSection` along `f.analytificationMap`. -/
lemma evalSection_analytificationMap {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]
    (q : X.Analytification ℂ) (W : Y.Opens)
    (h₁ : ⊤ ≤ (f.analytificationMap q).hom ⁻¹ᵁ W) (h₂ : ⊤ ≤ q.hom ⁻¹ᵁ f ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (f.analytificationMap q).evalSection W h₁ s = q.evalSection (f ⁻¹ᵁ W) h₂ (f.app W s) := by
  rw [Scheme.Analytification.evalSection_apply, Scheme.Analytification.evalSection_apply]; rfl

private lemma exists_contDiffAt_evalSection_localChart_symm {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] {d : ℕ} (L : LocalSmoothChart X d) (W : X.Opens) (s : Γ(X, W))
    {u₀ : Fin d → ℂ} (hu₀ : u₀ ∈ L.chart.target) (hW : (L.chart.symm u₀).toScheme ∈ W) :
    ∃ f : (Fin d → ℂ) → ℂ, ContDiffAt ℂ ω f u₀ ∧
      ∀ᶠ u in 𝓝 u₀, ∃ hu : ⊤ ≤ (L.chart.symm u).hom ⁻¹ᵁ W,
        f u = (L.chart.symm u).evalSection W hu s := by
  let _ : IsAffine (L.V : Scheme.{0}) := L.hV
  have halg : algebraMap ℂ Γ((L.V : Scheme.{0}), ⊤) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((L.V : Scheme.{0}) ↘ Spec (.of ℂ)).appTop).hom := rfl
  obtain ⟨q₀, hq₀_eq, hq₀_val⟩ := L.chart_symm_eval_val u₀ hu₀
  have hq₀W : q₀.toScheme ∈ L.V.ι ⁻¹ᵁ W := by
    change L.V.ι q₀.toScheme ∈ W
    rwa [← Scheme.Analytification.toScheme_analytificationMap, ← hq₀_eq]
  obtain ⟨_, ⟨r, rfl⟩, hq₀r, hrW⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen (L.V : Scheme.{0})) hq₀W
  let sV : Γ((L.V : Scheme.{0}), L.V.ι ⁻¹ᵁ W) := L.V.ι.app W s
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hloc⟩ :=
    IsLocalization.surj (Submonoid.powers r) ((L.V : Scheme.{0}).presheaf.map (homOfLE hrW).op sV)
  dsimp only at hloc
  have heval_poly (u : Fin d → ℂ) (q : (L.V : Scheme.{0}).Analytification ℂ)
      (hq_val : ∀ i : L.ι, q.evalTop (L.P.val i) = L.ψ u i) (b : Γ((L.V : Scheme.{0}), ⊤)) :
      MvPolynomial.eval (L.ψ u) (L.P.σ b) = q.evalTop b := by
    rw [← MvPolynomial.aeval_eq_eval]
    have h1 : L.ψ u = fun i ↦ q.evalTopAlgHom halg (L.P.val i) := funext fun i ↦ (hq_val i).symm
    rw [h1, ← MvPolynomial.comp_aeval_apply L.P.val (q.evalTopAlgHom halg) (L.P.σ b)]
    exact congrArg (q.evalTopAlgHom halg) (L.P.aeval_val_σ b)
  have hR_ne : MvPolynomial.eval (L.ψ u₀) (L.P.σ r) ≠ 0 := by
    rw [heval_poly u₀ q₀ hq₀_val r]
    exact (Scheme.Analytification.toScheme_mem_basicOpen_top_iff q₀ r).mp hq₀r
  have hψ_at : ContDiffAt ℂ ω L.ψ u₀ := L.contDiffOn_ψ.contDiffAt (L.chart.open_target.mem_nhds hu₀)
  have hA_at := (contDiff_mvPolynomial_eval ω (L.P.σ a)).contDiffAt.comp u₀ hψ_at
  have hR_at := (contDiff_mvPolynomial_eval ω (L.P.σ r)).contDiffAt.comp u₀ hψ_at
  refine ⟨fun u ↦ MvPolynomial.eval (L.ψ u) (L.P.σ a) / (MvPolynomial.eval (L.ψ u) (L.P.σ r)) ^ m,
    hA_at.div (hR_at.pow m) (pow_ne_zero m hR_ne), ?_⟩
  filter_upwards [L.chart.open_target.mem_nhds hu₀, hR_at.continuousAt.eventually_ne hR_ne]
    with u hu hRu
  obtain ⟨q, hq_eq, hq_val⟩ := L.chart_symm_eval_val u hu
  have hqr : q.evalTop r ≠ 0 := by rwa [← heval_poly u q hq_val r]
  have hq_br : ⊤ ≤ q.hom ⁻¹ᵁ (L.V : Scheme.{0}).basicOpen r :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr
      ((Scheme.Analytification.toScheme_mem_basicOpen_top_iff q r).mpr hqr)
  have hq_W : ⊤ ≤ q.hom ⁻¹ᵁ L.V.ι ⁻¹ᵁ W := hq_br.trans (q.hom.preimage_mono hrW)
  have hu_W : ⊤ ≤ (L.chart.symm u).hom ⁻¹ᵁ W := by
    rw [hq_eq, Scheme.Hom.analytificationMap_hom]; exact hq_W
  refine ⟨hu_W, ?_⟩
  rw [evalSection_eq_of_eq hq_eq W hu_W (by rw [Scheme.Hom.analytificationMap_hom]; exact hq_W) s,
    evalSection_analytificationMap L.V.ι q W _ hq_W s,
    heval_poly u q hq_val a, heval_poly u q hq_val r]
  have hq_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have happ := congrArg (q.evalSection ((L.V : Scheme.{0}).basicOpen r) hq_br) hloc
  rw [map_mul] at happ
  change q.evalSection ((L.V : Scheme.{0}).basicOpen r) hq_br
        ((L.V : Scheme.{0}).presheaf.map (homOfLE hrW).op sV) *
      q.evalSection ((L.V : Scheme.{0}).basicOpen r) hq_br
        ((L.V : Scheme.{0}).presheaf.map (homOfLE ((L.V : Scheme.{0}).basicOpen_le r)).op (r ^ m)) =
    q.evalSection ((L.V : Scheme.{0}).basicOpen r) hq_br
      ((L.V : Scheme.{0}).presheaf.map (homOfLE ((L.V : Scheme.{0}).basicOpen_le r)).op a) at happ
  rw [Scheme.Analytification.evalSection_res hrW q hq_br hq_W sV,
    Scheme.Analytification.evalSection_res
      ((L.V : Scheme.{0}).basicOpen_le r) q hq_br hq_top (r ^ m),
    Scheme.Analytification.evalSection_res ((L.V : Scheme.{0}).basicOpen_le r) q hq_br hq_top a,
    map_pow] at happ
  exact (eq_div_of_mul_eq (pow_ne_zero m hqr) happ).symm

private noncomputable def chosenLocalChart (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    LocalSmoothChart X d :=
  (exists_localSmoothChart p).choose

private lemma mem_chosenLocalChart_source (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    p ∈ (chosenLocalChart X d p).chart.source :=
  (exists_localSmoothChart p).choose_spec

/-- Canonical `ChartedSpace (Fin d → ℂ)` structure on the complex analytification
`X.Analytification ℂ` of a smooth `ℂ`-scheme `X` of relative dimension `d`. -/
@[no_expose]
noncomputable instance instChartedSpaceSmoothAnalytification (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    ChartedSpace (Fin d → ℂ) (X.Analytification ℂ) where
  atlas := Set.range (fun p : X.Analytification ℂ ↦ (chosenLocalChart X d p).chart)
  chartAt p := (chosenLocalChart X d p).chart
  mem_chart_source p := mem_chosenLocalChart_source X d p
  chart_mem_atlas p := Set.mem_range_self p

private lemma contDiffOn_transition_localSmoothChart {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d : ℕ} (L₁ L₂ : LocalSmoothChart X d) (r : ℕ∞ω) :
    ContDiffOn ℂ r (L₁.chart.symm.trans L₂.chart) (L₁.chart.symm.trans L₂.chart).source := by
  refine ((contDiffOn_pi (𝕜 := ℂ)).mpr fun k u₀ hu₀ ↦ ?_).of_le le_top
  have hmem_V2 : (L₁.chart.symm u₀).toScheme ∈ L₂.V := by
    obtain ⟨q, hq⟩ := L₂.source_subset_range hu₀.2
    have hq₀ : L₁.chart.symm u₀ = L₂.V.ι.analytificationMap q := hq.symm
    rw [hq₀, Scheme.Analytification.toScheme_analytificationMap]; exact q.toScheme.2
  let s_k : Γ(X, L₂.V) := L₂.V.topIso.hom (L₂.P.val (L₂.coordEquiv (Sum.inl k)))
  obtain ⟨f, hf_at, hf_ev⟩ :=
    exists_contDiffAt_evalSection_localChart_symm L₁ L₂.V s_k hu₀.1 hmem_V2
  refine (hf_at.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(L₁.chart.symm.trans L₂.chart).open_source.mem_nhds hu₀, hf_ev]
    with u hu ⟨hq_top, hfu⟩
  obtain ⟨q, hq⟩ := L₂.source_subset_range hu.2
  have hq' : L₁.chart.symm u = L₂.V.ι.analytificationMap q := hq.symm
  change L₂.chart (L₁.chart.symm u) k = f u
  have hq_top' : ⊤ ≤ (L₂.V.ι.analytificationMap q).hom ⁻¹ᵁ L₂.V := hq' ▸ hq_top
  rw [hfu, evalSection_eq_of_eq hq' L₂.V hq_top hq_top' s_k, hq',
    L₂.chart_toFun_eq q (hq' ▸ hu.2) k, Scheme.Analytification.evalSection_apply,
    Scheme.Analytification.evalTop_apply]
  congr 1
  have hcomp := Scheme.Hom.appLE_comp_appLE q.hom L₂.V.ι L₂.V ⊤ ⊤
    (fun _ _ ↦ by change L₂.V.ι _ ∈ L₂.V; exact Subtype.prop _)
    (le_of_eq (Scheme.Hom.preimage_top _).symm)
  have h1 := ConcreteCategory.congr_hom hcomp s_k
  rw [← opens_topIso_inv_eq_appLE L₂.V, appLE_top_top, ConcreteCategory.comp_apply] at h1
  have hres : (Spec (.of ℂ)).presheaf.map (homOfLE hq_top').op
      (((L₂.V.ι.analytificationMap q).hom.app L₂.V) s_k) = q.hom.appTop (L₂.V.topIso.inv s_k) := by
    change (q.hom ≫ L₂.V.ι).appLE L₂.V ⊤ hq_top' s_k = _
    exact h1.symm
  rw [hres]
  change q.hom.appTop (L₂.P.val (L₂.coordEquiv (Sum.inl k))) =
    q.hom.appTop ((L₂.V.topIso.hom ≫ L₂.V.topIso.inv) _)
  rw [L₂.V.topIso.hom_inv_id, ConcreteCategory.id_apply]

/-- For every smoothness order `r : ℕ∞ω`, the complex analytification `X.Analytification ℂ` of a
smooth `ℂ`-scheme `X` of relative dimension `d` is a complex manifold modelled on `𝓘(ℂ, Fin d → ℂ)`.
-/
instance instIsManifoldSmoothAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin d → ℂ) r (X.Analytification ℂ) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa using contDiffOn_transition_localSmoothChart
    (chosenLocalChart X d p) (chosenLocalChart X d q) r

/-- Every `LocalSmoothChart` belongs to the maximal `C^r` complex atlas on `X.Analytification ℂ`. -/
lemma mem_maximalAtlas_localSmoothChart {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (L : LocalSmoothChart X d) :
    L.chart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (X.Analytification ℂ) := by
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  rintro e ⟨p, rfl⟩
  have hmem (L₁ L₂ : LocalSmoothChart X d) :
      L₁.chart.symm.trans L₂.chart ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    refine ⟨contDiffOn_transition_localSmoothChart L₁ L₂ ω, ?_⟩
    have hsymm : (L₁.chart.symm.trans L₂.chart).symm = L₂.chart.symm.trans L₁.chart := by
      ext <;> rfl
    rw [show (L₁.chart.symm.trans L₂.chart).target = (L₂.chart.symm.trans L₁.chart).source by
      rw [← OpenPartialHomeomorph.symm_source, hsymm]]
    exact (contDiffOn_transition_localSmoothChart L₂ L₁ ω).congr fun x _ ↦
      congrArg (fun φ : OpenPartialHomeomorph _ _ ↦ φ x) hsymm
  exact ⟨hmem L (chosenLocalChart X d p), hmem (chosenLocalChart X d p) L⟩

/-- On the complex manifold `X.Analytification ℂ`, evaluating any Zariski local section
`s ∈ Γ(X, U)` is holomorphic (`C^∞` over `ℂ`). -/
theorem contMDiff_evalSection_smoothAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (U : X.Opens) (s : Γ(X, U)) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞
      (fun y : (Opens.map (analytificationBaseHom (E := Fin d → ℂ)
          (id : X.Analytification ℂ → X.Analytification ℂ) continuous_id)).obj U ↦
        y.1.evalSection U (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr y.2) s) := by
  intro y
  let L := chosenLocalChart X d y.1
  have hy_src : y.1 ∈ L.chart.source := mem_chosenLocalChart_source X d y.1
  obtain ⟨f, hf_at, hf_ev⟩ := exists_contDiffAt_evalSection_localChart_symm L U s
    (L.chart.map_source hy_src) (by rw [L.chart.left_inv hy_src]; exact y.2)
  have hchart_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ L.chart y.1 :=
    (contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (x := y.1)).contMDiffAt
      (L.chart.open_source.mem_nhds hy_src)
  refine (((hf_at.of_le le_top).contMDiffAt.comp y.1 hchart_at).comp y
    contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(L.chart.open_source.preimage continuous_subtype_val).mem_nhds hy_src,
    (hchart_at.continuousAt.comp continuous_subtype_val.continuousAt).eventually hf_ev]
    with z hz ⟨htz, hfz⟩
  change f (L.chart z.1) = (L.chart.symm (L.chart z.1)).evalSection U htz s at hfz
  change z.1.evalSection U _ s = f (L.chart z.1)
  rw [hfz]; exact evalSection_eq_of_eq (L.chart.left_inv hz).symm U _ htz s

/-- Canonical comparison morphism of locally ringed spaces
`ι_X : holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ) ⟶ X.toLocallyRingedSpace`
for a smooth `ℂ`-scheme `X` of relative dimension `d`. -/
@[expose]
noncomputable def smoothAnalytificationComparison (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] :
    holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ) ⟶ X.toLocallyRingedSpace :=
  holomorphicToScheme (E := Fin d → ℂ) id continuous_id
    (contMDiff_evalSection_smoothAnalytification X d)

@[simp]
theorem smoothAnalytificationComparison_base_apply (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    (smoothAnalytificationComparison X d).base p = p.toScheme := rfl

end SmoothAnalytification

/-! ### 3. Projective embedding into `ComplexProjectiveSpace n` and commuting comparison square -/

section ProjectiveEmbedding

/-- `affineParam i` is a left inverse to `affineChart i` on `affineOpen i`. -/
lemma affineParam_affineChart_eq {n : ℕ} (i : Fin (n + 1))
    {q : TauCeti.ComplexProjectiveSpace n} (hq : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    TauCeti.ComplexProjectiveSpace.affineParam i
      (TauCeti.ComplexProjectiveSpace.affineChart i q) = q := by
  rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q)]
  exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hq

/-- The canonical map `cpnToAnalytification n` from `TauCeti.ComplexProjectiveSpace n` to
`(projectiveSpace ℂ n).Analytification ℂ` is bijective. -/
theorem bijective_cpnToAnalytification (n : ℕ) :
    Function.Bijective (cpnToAnalytification n) := by
  let e (i : Fin (n + 1)) : (Fin n → ℂ) → (projectiveSpace ℂ n).Analytification ℂ :=
    ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).analytificationMap ∘
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm
  have he_eq (i : Fin (n + 1)) (w : Fin n → ℂ) :
      cpnToAnalytification n (TauCeti.ComplexProjectiveSpace.affineParam i w) = e i w :=
    cpnToAnalytification_affineParam n i w
  have he_emb (i : Fin (n + 1)) : Topology.IsOpenEmbedding (e i) :=
    ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i).isOpenEmbedding_analytificationMap
      |>.comp (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm.isOpenEmbedding
  constructor
  · intro q₁ q₂ h
    obtain ⟨i, hi₁⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q₁
    have hi₂ : q₂ ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
      by_contra hnot
      obtain ⟨j, hj₂⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q₂
      have hij : i ≠ j := fun heq ↦ hnot (heq ▸ hj₂)
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hij.symm
      set w₂ := TauCeti.ComplexProjectiveSpace.affineChart j q₂
      have hq₂ := (affineParam_affineChart_eq j hj₂).symm
      have hw₂r : w₂ r = 0 := by
        rw [hq₂, TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff] at hnot
        have h0 := not_not.mp hnot
        rwa [← hr, Fin.insertNth_apply_succAbove] at h0
      let t : ℕ → ℂ := fun m ↦ ((m : ℂ) + 1)⁻¹
      have ht_ne (m : ℕ) : t m ≠ 0 := inv_ne_zero fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre; linarith
      have ht_lim : Tendsto t atTop (𝓝 (0 : ℂ)) := by
        have hR : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have heq : (Complex.ofReal ∘ fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ : ℝ)) = t := by
          ext m; simp [t]
        rw [← heq]; simpa using (Complex.continuous_ofReal.tendsto 0).comp hR
      let u : ℕ → Fin n → ℂ := fun m ↦ Function.update w₂ r (t m)
      have hu_lim : Tendsto u atTop (𝓝 w₂) := tendsto_pi_nhds.mpr fun k ↦ by
        by_cases hk : k = r
        · subst hk; rw [hw₂r]; simpa [u] using ht_lim
        · simp [u, hk]
      let qm : ℕ → TauCeti.ComplexProjectiveSpace n :=
        fun m ↦ TauCeti.ComplexProjectiveSpace.affineParam j (u m)
      have hqm_i (m : ℕ) : qm m ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
        rw [TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff, ← hr,
          Fin.insertNth_apply_succAbove]
        simpa [u] using ht_ne m
      have hcpn_lim : Tendsto (e i ∘ fun m ↦ TauCeti.ComplexProjectiveSpace.affineChart i (qm m))
          atTop (𝓝 (e i (TauCeti.ComplexProjectiveSpace.affineChart i q₁))) := by
        have h1 : Tendsto (fun m ↦ cpnToAnalytification n (qm m))
            atTop (𝓝 (cpnToAnalytification n q₂)) :=
          ((continuous_cpnToAnalytification n).tendsto q₂).comp
            (hq₂ ▸ ((contMDiff_affineParam j).continuous.tendsto w₂).comp hu_lim)
        rw [← h] at h1
        have hEq_m : (fun m ↦ cpnToAnalytification n (qm m)) =
            (e i ∘ fun m ↦ TauCeti.ComplexProjectiveSpace.affineChart i (qm m)) := funext fun m ↦ by
          conv_lhs => rw [← affineParam_affineChart_eq i (hqm_i m)]
          exact he_eq i _
        have hEq₁ : cpnToAnalytification n q₁ =
            e i (TauCeti.ComplexProjectiveSpace.affineChart i q₁) := by
          conv_lhs => rw [← affineParam_affineChart_eq i hi₁]; exact he_eq i _
        rwa [hEq_m, hEq₁] at h1
      have hchart_lim : Tendsto (fun m ↦ TauCeti.ComplexProjectiveSpace.affineChart i (qm m))
          atTop (𝓝 (TauCeti.ComplexProjectiveSpace.affineChart i q₁)) :=
        (he_emb i).toIsEmbedding.isInducing.tendsto_nhds_iff.mpr hcpn_lim
      have hcoord_lim : Tendsto (fun m ↦ TauCeti.ComplexProjectiveSpace.affineChart i (qm m) r')
          atTop (𝓝 (TauCeti.ComplexProjectiveSpace.affineChart i q₁ r')) :=
        (continuous_apply r').continuousAt.tendsto.comp hchart_lim
      have hcoord_eq (m : ℕ) :
          TauCeti.ComplexProjectiveSpace.affineChart i (qm m) r' = (t m)⁻¹ := by
        rw [TauCeti.ComplexProjectiveSpace.affineChart_apply,
          TauCeti.ComplexProjectiveSpace.ratio_affineParam, hr', Fin.insertNth_apply_same,
          ← hr, Fin.insertNth_apply_succAbove]
        simp [u]
      have h1_lim : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa only [hcoord_eq, mul_inv_cancel₀ (ht_ne _), zero_mul] using ht_lim.mul hcoord_lim
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1_lim)
    have hw₁ := (affineParam_affineChart_eq i hi₁).symm
    have hw₂ := (affineParam_affineChart_eq i hi₂).symm
    rw [hw₁, hw₂, he_eq, he_eq] at h
    rw [hw₁, hw₂, (he_emb i).injective h]
  · intro p
    have hmem : p.toScheme ∈ (⊤ : (projectiveSpace ℂ n).Opens) := trivial
    rw [← iSup_projectiveSpaceBasicOpen ℂ n, Opens.mem_iSup] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨u, rfl⟩ : p ∈ Set.range (projectiveSpaceChartι ℂ n i).analytificationMap := by
      rw [(projectiveSpaceChartι ℂ n i).range_analytificationMap_of_isOpenImmersion,
        opensRange_projectiveSpaceChartι]; exact hi
    refine ⟨TauCeti.ComplexProjectiveSpace.affineParam i
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)
        ((kollarChartIso n i).hom.analytificationMap u)), ?_⟩
    rw [cpnToAnalytification_affineParam, Homeomorph.symm_apply_apply,
      Scheme.Hom.analytificationMap_comp]
    congr 1; ext1; simp

/-- Canonical homeomorphism
`TauCeti.ComplexProjectiveSpace n ≃ₜ (projectiveSpace ℂ n).Analytification ℂ` whose underlying
map is `cpnToAnalytification n`. -/
@[expose]
noncomputable def cpnAnalytificationHomeomorph (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n ≃ₜ (projectiveSpace ℂ n).Analytification ℂ :=
  (continuous_cpnToAnalytification n).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (cpnToAnalytification n) (bijective_cpnToAnalytification n))

@[simp]
theorem cpnAnalytificationHomeomorph_apply (n : ℕ) (q : TauCeti.ComplexProjectiveSpace n) :
    cpnAnalytificationHomeomorph n q = cpnToAnalytification n q := rfl

@[simp]
theorem cpnToAnalytification_cpnAnalytificationHomeomorph_symm (n : ℕ)
    (p : (projectiveSpace ℂ n).Analytification ℂ) :
    cpnToAnalytification n ((cpnAnalytificationHomeomorph n).symm p) = p :=
  (cpnAnalytificationHomeomorph n).apply_symm_apply p

/-- A point `q ∈ ℂP^n` lies in the `i`-th standard affine chart `affineOpen i` if and only if
`(cpnToAnalytification n q).toScheme` lies in `projectiveSpaceBasicOpen ℂ n i`. -/
lemma cpnToAnalytification_toScheme_mem_basicOpen_iff {n : ℕ}
    (q : TauCeti.ComplexProjectiveSpace n) (i : Fin (n + 1)) :
    (cpnToAnalytification n q).toScheme ∈ projectiveSpaceBasicOpen ℂ n i ↔
      q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
  constructor
  · intro hmem
    obtain ⟨u, hu⟩ : cpnToAnalytification n q ∈
        Set.range (projectiveSpaceChartι ℂ n i).analytificationMap := by
      rw [(projectiveSpaceChartι ℂ n i).range_analytificationMap_of_isOpenImmersion,
        opensRange_projectiveSpaceChartι]; exact hmem
    let w := Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)
      ((kollarChartIso n i).hom.analytificationMap u)
    have hpt : cpnToAnalytification n (TauCeti.ComplexProjectiveSpace.affineParam i w) =
        cpnToAnalytification n q := by
      rw [cpnToAnalytification_affineParam, Homeomorph.symm_apply_apply,
        Scheme.Hom.analytificationMap_comp, ← hu]
      congr 1; ext1; simp
    rw [← (bijective_cpnToAnalytification n).1 hpt]
    simp
  · intro hq
    rw [← affineParam_affineChart_eq i hq, cpnToAnalytification_affineParam,
      Scheme.Hom.analytificationMap_comp, Scheme.Analytification.toScheme_analytificationMap]
    exact Subtype.prop _

/-- Every scheme `X` projective over `ℂ` admits a closed immersion into `projectiveSpace ℂ n`
over `Spec ℂ` for some `n : ℕ`. -/
theorem exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ] :
    ∃ (n : ℕ) (j : X ⟶ projectiveSpace ℂ n),
      IsClosedImmersion j ∧ j.IsOver (Spec (.of ℂ)) := by
  classical
  obtain ⟨M, hAdd, hMod, hFin, f, hfClosed, hfOver⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := ℂ) (X := X)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  let b₀ := Module.Basis.ofVectorSpace ℂ M
  let ι := Module.Basis.ofVectorSpaceIndex ℂ M
  have _ : Finite ι := Module.Finite.finite_basis b₀
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have _ : Subsingleton M := b₀.repr.toEquiv.subsingleton
    have hEmptyProj : IsEmpty (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ M)) :=
      instIsEmptyProjSymmetricAlgebraOfSubsingleton
    have _ : IsEmpty X := ⟨fun x ↦ hEmptyProj.false (f x)⟩
    let j : X ⟶ projectiveSpace ℂ 0 := (isInitialOfIsEmpty (X := X)).to (projectiveSpace ℂ 0)
    have hClosed : IsClosedImmersion j :=
      { isClosedEmbedding := ⟨⟨Topology.IsInducing.mk (by ext s; simp [Set.eq_empty_of_isEmpty]),
          Function.injective_of_subsingleton _⟩, by
          rw [Set.range_eq_empty_iff.mpr inferInstance]; exact isClosed_empty⟩
        toSurjectiveOnStalks := ⟨fun x ↦ IsEmpty.elim ‹IsEmpty X› x⟩ }
    exact ⟨0, j, hClosed, ⟨isInitialOfIsEmpty.hom_ext _ _⟩⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    let b : Module.Basis (Fin (n + 1)) ℂ M := b₀.reindex (Fintype.equivFinOfCardEq hn)
    exact ⟨n, f ≫ (projSymmetricAlgebraIsoProjectiveSpace b).hom, inferInstance, inferInstance⟩

/-- The analytic map `X.Analytification ℂ → TauCeti.ComplexProjectiveSpace n` induced by a
`ℂ`-morphism `j : X ⟶ projectiveSpace ℂ n`. -/
noncomputable def projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    X.Analytification ℂ → TauCeti.ComplexProjectiveSpace n :=
  fun p ↦ (cpnAnalytificationHomeomorph n).symm (j.analytificationMap p)

@[simp]
theorem cpnToAnalytification_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] (p : X.Analytification ℂ) :
    cpnToAnalytification n (projectiveSubmanifoldMap j p) = j.analytificationMap p :=
  cpnToAnalytification_cpnAnalytificationHomeomorph_symm n (j.analytificationMap p)

/-- For any closed immersion `j : X ⟶ projectiveSpace ℂ n` over `Spec ℂ`, the induced map
`projectiveSubmanifoldMap j` is a closed topological embedding into
`TauCeti.ComplexProjectiveSpace n`. -/
theorem isClosedEmbedding_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j] :
    Topology.IsClosedEmbedding (projectiveSubmanifoldMap j) :=
  (cpnAnalytificationHomeomorph n).symm.isClosedEmbedding.comp
    (j.isClosedEmbedding_analytificationMap (K := ℂ))

/-- The regular section on the `i`-th standard affine chart `projectiveSpaceBasicOpen ℂ n i`
corresponding to a polynomial `F ∈ MvPolynomial (Fin n) ℂ`. -/
@[expose]
noncomputable def projectiveSpacePolySection {n : ℕ} (i : Fin (n + 1))
    (F : MvPolynomial (Fin n) ℂ) : Γ(projectiveSpace ℂ n, projectiveSpaceBasicOpen ℂ n i) :=
  (projectiveSpaceBasicOpen ℂ n i).topIso.hom ((kollarChartIso n i).hom.appTop
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv F))

/-- Evaluating `projectiveSpacePolySection i F` at `cpnToAnalytification n q` for `q ∈ affineOpen i`
equals `MvPolynomial.eval (affineChart i q) F`. -/
lemma evalSection_projectiveSpacePolySection {n : ℕ} (i : Fin (n + 1))
    (F : MvPolynomial (Fin n) ℂ) {q : TauCeti.ComplexProjectiveSpace n}
    (hq : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (htop : ⊤ ≤ (cpnToAnalytification n q).hom ⁻¹ᵁ projectiveSpaceBasicOpen ℂ n i) :
    (cpnToAnalytification n q).evalSection (projectiveSpaceBasicOpen ℂ n i) htop
      (projectiveSpacePolySection i F) =
      MvPolynomial.eval (TauCeti.ComplexProjectiveSpace.affineChart i q) F := by
  let W := projectiveSpaceBasicOpen ℂ n i
  let g_i : Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ projectiveSpace ℂ n :=
    (kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i
  set w := TauCeti.ComplexProjectiveSpace.affineChart i q
  set pt := (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w
  have hq_eq : cpnToAnalytification n q = g_i.analytificationMap pt := by
    conv_lhs => rw [← affineParam_affineChart_eq i hq]
    exact cpnToAnalytification_affineParam n i w
  have hpre : g_i ⁻¹ᵁ W = ⊤ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change projectiveSpaceChartι ℂ n i ((kollarChartIso n i).inv x) ∈ W; exact Subtype.prop _
  have hpt_W : ⊤ ≤ pt.hom ⁻¹ᵁ g_i ⁻¹ᵁ W := by rw [hpre]; exact fun _ _ ↦ trivial
  have hpt_top : ⊤ ≤ pt.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  rw [evalSection_eq_of_eq hq_eq W htop (hq_eq ▸ htop) (projectiveSpacePolySection i F),
    evalSection_analytificationMap g_i pt W _ hpt_W (projectiveSpacePolySection i F),
    ← Scheme.Analytification.evalSection_res (le_of_eq hpre.symm) pt hpt_top hpt_W
      (g_i.app W (projectiveSpacePolySection i F)),
    Scheme.Analytification.evalSection_top]
  have happ : (Spec (.of (MvPolynomial (Fin n) ℂ))).presheaf.map (homOfLE (le_of_eq hpre.symm)).op
        (g_i.app W (projectiveSpacePolySection i F)) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv F := by
    change g_i.appLE W ⊤ (le_of_eq hpre.symm) (projectiveSpacePolySection i F) = _
    have h2 := Scheme.Hom.appLE_comp_appLE (kollarChartIso n i).inv
      (projectiveSpaceChartι ℂ n i) W ⊤ ⊤
      (fun _ _ ↦ by change projectiveSpaceChartι ℂ n i _ ∈ W; exact Subtype.prop _)
      (le_of_eq (Scheme.Hom.preimage_top _).symm)
    have h3 := ConcreteCategory.congr_hom h2 (projectiveSpacePolySection i F)
    have hι : (projectiveSpaceChartι ℂ n i).appLE W ⊤
        (fun _ _ ↦ by change projectiveSpaceChartι ℂ n i _ ∈ W; exact Subtype.prop _) =
        W.topIso.inv := (opens_topIso_inv_eq_appLE W).symm
    rw [hι, appLE_top_top, ConcreteCategory.comp_apply] at h3
    refine h3.symm.trans ?_
    change (kollarChartIso n i).inv.appTop ((W.topIso.hom ≫ W.topIso.inv) _) = _
    rw [W.topIso.hom_inv_id, ConcreteCategory.id_apply]
    have h5 : (kollarChartIso n i).hom.appTop ≫ (kollarChartIso n i).inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop (kollarChartIso n i).inv (kollarChartIso n i).hom,
        Iso.inv_hom_id, Scheme.Hom.id_appTop]
    exact ConcreteCategory.congr_hom h5 ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv F)
  rw [happ, ← Spec.analytificationEquivAlgHom_apply]
  dsimp only [pt]
  rw [Spec.mvPolynomialAnalytificationHomeomorph_symm_apply, Equiv.apply_symm_apply,
    MvPolynomial.aeval_eq_eval]

/-- For any `ℂ`-morphism `j : X ⟶ projectiveSpace ℂ n` from a smooth `ℂ`-scheme `X` of relative
dimension `d`, the induced map `projectiveSubmanifoldMap j` is `C^ω` complex analytic. -/
theorem contMDiff_omega_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d n : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (projectiveSubmanifoldMap j) := by
  intro p₀
  obtain ⟨i, hi₀⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen
    (projectiveSubmanifoldMap j p₀)
  let L := chosenLocalChart X d p₀
  have hp₀_src : p₀ ∈ L.chart.source := mem_chosenLocalChart_source X d p₀
  let W := projectiveSpaceBasicOpen ℂ n i
  let js_coord (r : Fin n) : Γ(X, j ⁻¹ᵁ W) :=
    j.app W (projectiveSpacePolySection i (MvPolynomial.X r))
  have hmem_W : (L.chart.symm (L.chart p₀)).toScheme ∈ j ⁻¹ᵁ W := by
    rw [L.chart.left_inv hp₀_src]
    have h1 : (j.analytificationMap p₀).toScheme ∈ W := by
      rw [← cpnToAnalytification_projectiveSubmanifoldMap j p₀]
      exact (cpnToAnalytification_toScheme_mem_basicOpen_iff _ i).mpr hi₀
    rwa [Scheme.Analytification.toScheme_analytificationMap] at h1
  choose f hf_cd hf_ev using fun r : Fin n ↦
    exists_contDiffAt_evalSection_localChart_symm L (j ⁻¹ᵁ W) (js_coord r)
      (L.chart.map_source hp₀_src) hmem_W
  have hchart_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω L.chart p₀ :=
    (contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) (x := p₀)).contMDiffAt
      (L.chart.open_source.mem_nhds hp₀_src)
  have hparam_ω : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (TauCeti.ComplexProjectiveSpace.affineParam i) :=
    ((contMDiff_affineParam i).mdifferentiable (by simp)).contMDiff
  have hcomp := hparam_ω.contMDiffAt.comp p₀
    ((contDiffAt_pi.mpr hf_cd).contMDiffAt.comp p₀ hchart_at)
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont_j : ContinuousAt (projectiveSubmanifoldMap j) p₀ :=
    ((cpnAnalytificationHomeomorph n).symm.continuous.comp
      (j.continuous_analytificationMap (K := ℂ))).continuousAt
  filter_upwards [L.chart.open_source.mem_nhds hp₀_src,
    hcont_j.eventually ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i).mem_nhds hi₀),
    hchart_at.continuousAt.eventually (Filter.eventually_all.mpr hf_ev)]
    with p hp_src hp_aff hfp
  conv_lhs => rw [← affineParam_affineChart_eq i hp_aff]
  congr 1; funext r
  obtain ⟨hu, hfr⟩ := hfp r
  have htop_p : ⊤ ≤ p.hom ⁻¹ᵁ j ⁻¹ᵁ W := (L.chart.left_inv hp_src) ▸ hu
  have htop_j : ⊤ ≤ (j.analytificationMap p).hom ⁻¹ᵁ W := by
    rw [Scheme.Hom.analytificationMap_hom]; exact htop_p
  have htop_q : ⊤ ≤ (cpnToAnalytification n (projectiveSubmanifoldMap j p)).hom ⁻¹ᵁ W := by
    rwa [cpnToAnalytification_projectiveSubmanifoldMap j p]
  have hval := evalSection_projectiveSpacePolySection i (MvPolynomial.X r) hp_aff htop_q
  rw [MvPolynomial.eval_X] at hval
  change TauCeti.ComplexProjectiveSpace.affineChart i (projectiveSubmanifoldMap j p) r =
    f r (L.chart p)
  rw [hfr, evalSection_eq_of_eq (L.chart.left_inv hp_src) (j ⁻¹ᵁ W) hu htop_p (js_coord r),
    ← evalSection_analytificationMap j p W htop_j htop_p,
    evalSection_eq_of_eq (cpnToAnalytification_projectiveSubmanifoldMap j p).symm W htop_j htop_q,
    hval]

/-- `projectiveSubmanifoldMap j` is `C^∞` holomorphic. -/
theorem contMDiff_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {d n : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (projectiveSubmanifoldMap j) :=
  (contMDiff_omega_projectiveSubmanifoldMap j).of_le le_top

/-- Locally ringed space morphism
`j^{an} : holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ) ⟶
holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)` induced by `j`. -/
@[expose]
noncomputable def projectiveSubmanifoldLRSHom (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ) ⟶
      holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) :=
  ChartedSpace.locallyRingedSpaceMap (projectiveSubmanifoldMap j)
    (contMDiff_projectiveSubmanifoldMap j)

@[simp]
theorem projectiveSubmanifoldLRSHom_base_apply (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] (p : X.Analytification ℂ) :
    (projectiveSubmanifoldLRSHom X d j).base p = projectiveSubmanifoldMap j p := rfl

/-- Naturality square relating the analytic morphism `j^{an}` and the algebraic morphism `j` via
the comparison morphisms `ι_X` and `projectiveSpaceComparison n`. -/
theorem projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] :
    projectiveSubmanifoldLRSHom X d j ≫ projectiveSpaceComparison n =
      smoothAnalytificationComparison X d ≫ j.toLRSHom :=
  holomorphicToScheme_naturality (E := Fin d → ℂ) (F := Fin n → ℂ)
    (eM := id) (heM := continuous_id)
    (hholM := contMDiff_evalSection_smoothAnalytification X d)
    (eN := cpnToAnalytification n) (heN := continuous_cpnToAnalytification n)
    (hholN := contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ)
      (cpnToAnalytification n) (continuous_cpnToAnalytification n)
      (cpnToAnalytification_affine_cover n))
    (f := j) (h := projectiveSubmanifoldMap j)
    (hh := contMDiff_projectiveSubmanifoldMap j)
    (hcomm := cpnToAnalytification_projectiveSubmanifoldMap j)

/-- Pulling back a Kähler form along a holomorphic immersion (holomorphic map with injective
complex differential at every point) produces a Kähler form. -/
theorem isKahler_mpullback_of_injective_mfderiv {E E' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N]
    [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hinj : ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x))
    {τ : TauCeti.SmoothTwoForm 𝓘(ℝ, E') N} (hτ : τ.IsKahler E') :
    TauCeti.SmoothTwoForm.IsKahler E
      (TauCeti.SmoothForm.mpullback f
        (by simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ) τ) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
  have hJ := TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  rw [TauCeti.SmoothTwoForm.isKahler_iff]
  refine ⟨hτ.isClosed.mpullback f hfR, ⟨?_, ?_⟩⟩
  · rw [TauCeti.SmoothTwoForm.invariant_iff]; intro x v w
    have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_mpullback, hcomm v, hcomm w]
    exact TauCeti.SmoothTwoForm.invariant_iff.mp hτ.invariant (f x) _ _
  · rw [TauCeti.SmoothTwoForm.tames_iff]; intro x v hv
    have hcomm := (TauCeti.isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
    have hinjR : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) :=
      TauCeti.injective_mfderiv_restrictScalars (𝕜 := ℝ) (hinj x)
    rw [TauCeti.SmoothForm.eval₂_mpullback, hcomm]
    exact TauCeti.SmoothTwoForm.tames_iff.mp hτ.tames (f x) _
      fun h0 ↦ hv ((injective_iff_map_eq_zero _).mp hinjR v h0)

end ProjectiveEmbedding


end

end AlgebraicGeometry.Kollar
