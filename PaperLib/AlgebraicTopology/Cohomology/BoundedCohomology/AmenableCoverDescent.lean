/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Simplicial
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.AmenableCoverComponents
import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.DiscreteMean
import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.SimplyConnected
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex

/-!
# Gromov's Vanishing Theorem for Amenable Open Covers

This module proves Gromov's vanishing theorem for amenable open covers of a topological manifold:
if a topological manifold `M` modeled on a real normed space `E` admits an open cover
`U : Fin n → Set M` of size `n` such that every `U i` is `π₁`-amenable in `M`, then the bounded
singular cohomology comparison map `(TopCat.of M).boundedSingularCohomologyComparison ℝ ℝ n`
vanishes.

## Proof architecture

1. **Path-component reduction** (`AmenableCoverComponents.lean`): reduces the vanishing of the
   comparison map on `M` to each path component `pathComponent x₀`, which is path-connected,
   locally path-connected, and semilocally simply connected (`ChartedSpace E M`), hence admits the
   universal cover `TauCeti.UniversalCover`.
2. **Equivariant forward Čech–singular double-complex induction** (`exists_equivariant_primitive`,
   `ForwardTower`, `exists_forwardTower`): on the universal cover, bounded singular cohomology
   vanishes in positive degrees (`SimplyConnected.lean`). Because each connected component of the
   preimage of an open intersection `⋂ j, W (I j)` has amenable deck-transformation stabilizer,
   averaging a bounded primitive against a left-invariant mean (`DiscreteMean.lean`) produces a
   deck-equivariant bounded primitive. Iterating this constructs an equivariant double-complex
   zigzag `α k d` (`k + d = r`) starting from the pullback of a bounded `(r + 1)`-cocycle `φ`.
3. **Descent and Weil's backward Čech chase** (`descend`, `descend_d`,
   `boundedSingularCohomologyComparison_eq_zero_of_pathConnected`): deck-equivariant bounded
   cochains on the universal cover descend to ordinary singular cochains on simplices contained in
   the corresponding open intersection. Extending alternatingly to all tuples
   `f : Fin (k + 1) → Fin (r + 1)` and running Weil's Čech–de Rham chase on the small singular
   subcomplex `XP.smallSingularSubcomplex W` constructs a small-chain primitive `ψS` for `φ`. The
   small-chain homotopy equivalence (`TauCeti.smallSingularChainHomotopyEquiv`) then forces the
   ordinary cohomology class of `φ` to vanish.

## Main declarations

* `PaperLib.BoundedCohomology.boundedSingularCohomologyComparison_eq_zero_of_amenableOpenCover`:
  Gromov's vanishing theorem for an `n`-element `π₁`-amenable open cover of a manifold.

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99, §3.1.
* N. V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987),
  1090–1115 (Zap. Nauchn. Sem. LOMI 143 (1985), 69–109), §6.
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, Amer. Math.
  Soc., Providence, RI, 2017, Theorem 5.20 and §5.9.
-/

public noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial

namespace PaperLib.BoundedCohomology

/-! ### Part 1: Equivariant Primitives and Forward Double-Complex Tower -/

section ForwardInduction

private lemma zsmul_neg_one_pow (t : ℕ) (x : ℝ) :
    ((-1 : ℤ) ^ t) • x = (-1 : ℝ) ^ t * x := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma cochainEval_sum {X : SSet.{0}} {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (PaperLib.SSet.cochainComplex X ℝ ℝ).X n) (σ : X _⦋n⦌) :
    PaperLib.SSet.cochainEval X σ (∑ i ∈ s, f i) =
      ∑ i ∈ s, PaperLib.SSet.cochainEval X σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PaperLib.SSet.cochainEval_zero X σ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PaperLib.SSet.cochainEval_add, ih, Finset.sum_insert ha]

private lemma boundedCochain_val_sum {X : SSet.{0}} {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X n) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).1 + ·) ih

private lemma boundedCochain_val_smul {X : SSet.{0}} {n : ℕ} (c : ℝ)
    (x : (PaperLib.SSet.boundedCochainComplex X ℝ ℝ).X n) : (c • x).1 = c • x.1 := rfl

private lemma exists_equivariant_primitive {P : Type} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {V₀ : Set P}
    (hV₀_am : ∀ x : V₀,
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal V₀) x).range)
    {d : ℕ}
    (ω : Comp x₀ V₀ →
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X (d + 1))
    (hω_d : ∀ V,
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).d
        (d + 1) (d + 2) (ω V) = 0)
    (hω_eq : ∀ g V, ω (smulComp x₀ V₀ g V) = (deckCochain x₀ g⁻¹).f (d + 1) (ω V)) :
    ∃ α : Comp x₀ V₀ →
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X d,
      (∀ V,
        (PaperLib.SSet.boundedCochainComplex
          (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).d
          d (d + 1) (α V) = ω V) ∧
      (∀ g V, α (smulComp x₀ V₀ g V) = (deckCochain x₀ g⁻¹).f d (α V)) := by
  let XM := TopCat.of (TauCeti.UniversalCover x₀)
  let SM := TopCat.toSSet.obj XM
  let CB := PaperLib.SSet.boundedCochainComplex SM ℝ ℝ
  have hInvPrim : ∀ V : Comp x₀ V₀, ∃ β : CB.X d,
      CB.d d (d + 1) β = ω V ∧
      ∀ g : FundamentalGroup P x₀, smulComp x₀ V₀ g V = V →
        (deckCochain x₀ g⁻¹).f d β = β := by
    intro V
    have hZero : Limits.IsZero (PaperLib.SSet.boundedCohomology SM ℝ ℝ (d + 1)) :=
      isZero_boundedSingularCohomology_of_simplyConnectedSpace
        (TauCeti.UniversalCover x₀) (Nat.succ_pos d)
    let z : CB.cycles (d + 1) := CB.moduleCatCyclesMk (ω V) (d + 2) (by simp) (hω_d V)
    have hz : CB.iCycles (d + 1) z = ω V := by simp [z]
    have hπ0 : CB.homologyπ (d + 1) z = 0 := by
      have hsub : Subsingleton (PaperLib.SSet.boundedCohomology SM ℝ ℝ (d + 1)) := by
        refine ⟨fun a b ↦ ?_⟩
        have h0 : 𝟙 (PaperLib.SSet.boundedCohomology SM ℝ ℝ (d + 1)) = 0 := hZero.eq_of_src _ _
        have ha := ConcreteCategory.congr_hom h0 a
        have hb := ConcreteCategory.congr_hom h0 b
        exact ha.trans hb.symm
      exact Subsingleton.elim _ _
    obtain ⟨β₀, hβ₀⟩ :=
      (CB.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ d) z).1 hπ0
    have hdβ₀ : CB.d d (d + 1) β₀ = ω V := by
      have h1 := congrArg (CB.iCycles (d + 1)) hβ₀
      have h2 := ConcreteCategory.congr_hom (CB.toCycles_i d (d + 1)) β₀
      exact h2.symm.trans (h1.trans hz)
    obtain ⟨y₀, hy₀, hV⟩ := V.2
    let H := stabSubgroup x₀ V₀ y₀ hy₀
    have hH : TauCeti.HasFoelnerSets H := hasFoelnerSets_stabSubgroup x₀ hV₀_am y₀ hy₀
    obtain ⟨C, hC0, hC⟩ :=
      (PaperLib.SSet.isBoundedCochain_iff SM d β₀.1).1
        ((PaperLib.SSet.mem_boundedCochainSubmodule SM ℝ ℝ).1 β₀.2)
    have hbound_h : ∀ (σ : SM _⦋d⦌) (h : H),
        |PaperLib.SSet.cochainEval SM ((deckSSet x₀ h.1⁻¹).app (op ⦋d⦌) σ) β₀.1| ≤ C :=
      fun σ h ↦ by
        rw [← Real.norm_eq_abs]
        exact hC _
    let βRaw : (PaperLib.SSet.cochainComplex SM ℝ ℝ).X d := PaperLib.SSet.mkCochain SM ℝ fun σ ↦
      groupMean H hH (fun h : H ↦
        PaperLib.SSet.cochainEval SM ((deckSSet x₀ h.1⁻¹).app (op ⦋d⦌) σ) β₀.1)
    have hβ_bd : βRaw ∈ PaperLib.SSet.boundedCochainSubmodule SM ℝ ℝ d := by
      refine (PaperLib.SSet.mem_boundedCochainSubmodule SM ℝ ℝ).2 <|
        (PaperLib.SSet.isBoundedCochain_iff SM d _).2 ⟨C, hC0, fun σ ↦ ?_⟩
      rw [PaperLib.SSet.cochainEval_mkCochain, Real.norm_eq_abs]
      exact abs_groupMean_le hH (hbound_h σ)
    let β : CB.X d := ⟨βRaw, hβ_bd⟩
    refine ⟨β, ?_, ?_⟩
    · apply Subtype.ext
      refine PaperLib.SSet.cochain_ext fun τ ↦ ?_
      rw [PaperLib.SSet.boundedCochainComplex_d_val]
      change PaperLib.SSet.cochainEval SM τ
          ((PaperLib.SSet.cochainComplex SM ℝ ℝ).d d (d + 1) βRaw) =
        PaperLib.SSet.cochainEval SM τ (ω V).1
      rw [PaperLib.SSet.cochainEval_d SM (n := d)]
      simp_rw [zsmul_neg_one_pow]
      have hterm : ∀ t : Fin (d + 2),
          (-1 : ℝ) ^ (t : ℕ) * PaperLib.SSet.cochainEval SM (SM.δ t τ) βRaw =
          groupMean H hH (fun h : H ↦
            (-1 : ℝ) ^ (t : ℕ) *
              PaperLib.SSet.cochainEval SM (SM.δ t ((deckSSet x₀ h.1⁻¹).app (op ⦋d + 1⦌) τ))
                β₀.1) := by
        intro t
        rw [PaperLib.SSet.cochainEval_mkCochain,
          ← groupMean_mul_const hH ((-1 : ℝ) ^ (t : ℕ)) ⟨C, fun h ↦ hbound_h (SM.δ t τ) h⟩]
        rfl
      simp_rw [hterm]
      rw [← groupMean_sum hH (Finset.univ : Finset (Fin (d + 2))) (fun t h ↦
          (-1 : ℝ) ^ (t : ℕ) *
            PaperLib.SSet.cochainEval SM (SM.δ t ((deckSSet x₀ h.1⁻¹).app (op ⦋d + 1⦌) τ)) β₀.1)
        (fun t _ ↦ ⟨C, fun h ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.norm_eq_abs]
          exact hC _⟩)]
      have hinner : ∀ h : H,
          (∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) *
            PaperLib.SSet.cochainEval SM (SM.δ t ((deckSSet x₀ h.1⁻¹).app (op ⦋d + 1⦌) τ)) β₀.1) =
          PaperLib.SSet.cochainEval SM τ (ω V).1 := by
        intro h
        simp_rw [← zsmul_neg_one_pow]
        rw [← PaperLib.SSet.cochainEval_d SM (n := d)]
        have hval := congrArg (fun c : CB.X (d + 1) ↦
          PaperLib.SSet.cochainEval SM ((deckSSet x₀ h.1⁻¹).app (op ⦋d + 1⦌) τ) c.1) hdβ₀
        rw [PaperLib.SSet.boundedCochainComplex_d_val] at hval
        rw [hval, ← deckCochain_f_eval]
        have hfix : smulComp x₀ V₀ h.1 V = V := (smulComp_eq_self_iff x₀ V₀ hy₀ hV h.1).2 h.2
        have heq := hω_eq h.1 V
        rw [hfix] at heq
        rw [← heq]
      simp_rw [hinner]
      exact groupMean_const hH _
    · intro g hg
      have hgH : g ∈ H := (smulComp_eq_self_iff x₀ V₀ hy₀ hV g).1 hg
      apply Subtype.ext
      refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
      rw [deckCochain_f_eval]
      change PaperLib.SSet.cochainEval SM ((deckSSet x₀ g⁻¹).app (op ⦋d⦌) σ) βRaw =
        PaperLib.SSet.cochainEval SM σ βRaw
      rw [PaperLib.SSet.cochainEval_mkCochain, PaperLib.SSet.cochainEval_mkCochain]
      have hshift : (fun h : H ↦
          PaperLib.SSet.cochainEval SM ((deckSSet x₀ h.1⁻¹).app (op ⦋d⦌)
            ((deckSSet x₀ g⁻¹).app (op ⦋d⦌) σ)) β₀.1) =
          fun h : H ↦
            PaperLib.SSet.cochainEval SM
              ((deckSSet x₀ ((⟨g, hgH⟩ * h : H).1⁻¹)).app (op ⦋d⦌) σ) β₀.1 := by
        funext h
        have hmul : ((⟨g, hgH⟩ * h : H).1⁻¹) = h.1⁻¹ * g⁻¹ := mul_inv_rev g h.1
        rw [hmul, deckSSet_mul]
        rfl
      rw [hshift]
      exact groupMean_mul_left hH ⟨g, hgH⟩ ⟨C, hbound_h σ⟩
  let orbitSetoid : Setoid (Comp x₀ V₀) := {
    r := fun V₁ V₂ ↦ ∃ g : FundamentalGroup P x₀, smulComp x₀ V₀ g V₁ = V₂
    iseqv := {
      refl := fun V ↦ ⟨1, one_smulComp x₀ V₀ V⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, ← mul_smulComp, inv_mul_cancel, one_smulComp]⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [mul_smulComp, h₁, h₂]⟩ } }
  let rep : Comp x₀ V₀ → Comp x₀ V₀ := fun V ↦ Quotient.out (Quotient.mk orbitSetoid V)
  have hrep_rel : ∀ V, ∃ g : FundamentalGroup P x₀, smulComp x₀ V₀ g (rep V) = V := fun V ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk orbitSetoid V))
  have hrep_smul : ∀ g V, rep (smulComp x₀ V₀ g V) = rep V := fun g V ↦ by
    dsimp only [rep]
    congr 1
    exact Quotient.sound ⟨g⁻¹, by rw [← mul_smulComp, inv_mul_cancel, one_smulComp]⟩
  let gChoice : Comp x₀ V₀ → FundamentalGroup P x₀ := fun V ↦ Classical.choose (hrep_rel V)
  have hgChoice : ∀ V, smulComp x₀ V₀ (gChoice V) (rep V) = V :=
    fun V ↦ Classical.choose_spec (hrep_rel V)
  let βChoice : (V : Comp x₀ V₀) → CB.X d := fun V ↦ Classical.choose (hInvPrim V)
  have hβChoice_d : ∀ V, CB.d d (d + 1) (βChoice V) = ω V :=
    fun V ↦ (Classical.choose_spec (hInvPrim V)).1
  have hβChoice_inv : ∀ V g, smulComp x₀ V₀ g V = V →
      (deckCochain x₀ g⁻¹).f d (βChoice V) = βChoice V :=
    fun V ↦ (Classical.choose_spec (hInvPrim V)).2
  let α : Comp x₀ V₀ → CB.X d := fun V ↦
    (deckCochain x₀ (gChoice V)⁻¹).f d (βChoice (rep V))
  refine ⟨α, ?_, ?_⟩
  · intro V
    have hcomm := HomologicalComplex.Hom.comm_apply (deckCochain x₀ (gChoice V)⁻¹) d (d + 1)
      (βChoice (rep V))
    change CB.d d (d + 1) ((deckCochain x₀ (gChoice V)⁻¹).f d (βChoice (rep V))) = ω V
    rw [hcomm, hβChoice_d (rep V), ← hω_eq (gChoice V) (rep V), hgChoice V]
  · intro g V
    let g₁ := gChoice (smulComp x₀ V₀ g V)
    let g₂ := gChoice V
    let V₀' := rep V
    have hrep_eq : rep (smulComp x₀ V₀ g V) = V₀' := hrep_smul g V
    let h : FundamentalGroup P x₀ := g₂⁻¹ * g⁻¹ * g₁
    have hfix : smulComp x₀ V₀ h V₀' = V₀' := by
      calc smulComp x₀ V₀ h V₀'
          = smulComp x₀ V₀ (g₂⁻¹ * g⁻¹) (smulComp x₀ V₀ g₁ (rep (smulComp x₀ V₀ g V))) := by
            rw [hrep_eq, mul_smulComp]
        _ = smulComp x₀ V₀ (g₂⁻¹ * g⁻¹) (smulComp x₀ V₀ g V) := by rw [hgChoice]
        _ = smulComp x₀ V₀ g₂⁻¹ (smulComp x₀ V₀ g⁻¹ (smulComp x₀ V₀ g V)) := by
            rw [mul_smulComp]
        _ = smulComp x₀ V₀ g₂⁻¹ V := by
            rw [← mul_smulComp x₀ V₀ g⁻¹ g, inv_mul_cancel, one_smulComp]
        _ = smulComp x₀ V₀ g₂⁻¹ (smulComp x₀ V₀ g₂ V₀') := by rw [hgChoice V]
        _ = V₀' := by rw [← mul_smulComp, inv_mul_cancel, one_smulComp]
    have hg1 : g₁⁻¹ = h⁻¹ * g₂⁻¹ * g⁻¹ := by
      dsimp only [h]
      group
    dsimp only [α]
    rw [hrep_eq]
    change (deckCochain x₀ g₁⁻¹).f d (βChoice V₀') =
      (deckCochain x₀ g⁻¹).f d ((deckCochain x₀ g₂⁻¹).f d (βChoice V₀'))
    rw [hg1, deckCochain_mul_f, deckCochain_mul_f, hβChoice_inv V₀' h hfix]

private structure ForwardTower {P : Type} [TopologicalSpace P] (x₀ : P) {r : ℕ}
    (W : Fin (r + 1) → Set P)
    (φ : (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of P)) ℝ ℝ).X (r + 1))
    (m : ℕ) where
  α : ∀ (k d : ℕ), k ≤ m → k + d = r → (I : Fin (k + 1) ↪o Fin (r + 1)) →
    Comp x₀ (openInter W I) →
    (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X d
  eqv : ∀ k d hkm hkd I g V,
    α k d hkm hkd I (smulComp x₀ (openInter W I) g V) =
      (deckCochain x₀ g⁻¹).f d (α k d hkm hkd I V)
  d_zero : ∀ (I : Fin 1 ↪o Fin (r + 1)) (V : Comp x₀ (openInter W I)),
    (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).d
      r (r + 1) (α 0 r (Nat.zero_le m) (zero_add r) I V) =
    (PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ)
      (TopCat.toSSet.map (TopCat.ofHom
        ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩))).f (r + 1) φ
  d_succ : ∀ (k d : ℕ) (hk : k + 1 ≤ m) (hkd : k + 1 + d = r)
      (I : Fin (k + 2) ↪o Fin (r + 1)) (V : Comp x₀ (openInter W I)),
    (PaperLib.SSet.boundedCochainComplex
      (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).d
      d (d + 1) (α (k + 1) d hk hkd I V) =
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) •
      α k (d + 1) (Nat.le_of_succ_le hk) (by omega) (faceIdx j I)
        (inclComp x₀ (openInter_subset_faceIdx W j I) V)

private lemma exists_forwardTower {P : Type} [TopologicalSpace P]
    [LocallyPathConnectedSpace P]
    [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {r : ℕ} (W : Fin (r + 1) → Set P)
    (hW_am : ∀ i (x : W i),
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal (W i)) x).range)
    (φ : (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of P)) ℝ ℝ).X (r + 1))
    (hφ : (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of P)) ℝ ℝ).d
      (r + 1) (r + 2) φ = 0) :
    ∀ m ≤ r, Nonempty (ForwardTower x₀ W φ m) := by
  let projTop : TopCat.of (TauCeti.UniversalCover x₀) ⟶ TopCat.of P :=
    TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩
  let projSSet := TopCat.toSSet.map projTop
  let projCochain := PaperLib.SSet.boundedCochainMap (k := ℝ) (V := ℝ) projSSet
  let CB := PaperLib.SSet.boundedCochainComplex
    (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ
  have hproj_eq : ∀ g : FundamentalGroup P x₀,
      (deckCochain x₀ g⁻¹).f (r + 1) (projCochain.f (r + 1) φ) = projCochain.f (r + 1) φ := by
    intro g
    apply Subtype.ext
    refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
    rw [deckCochain_f_eval]
    have hss : deckSSet x₀ g⁻¹ ≫ projSSet = projSSet := deckSSet_comp_proj x₀ g⁻¹
    have hval := congrArg (fun u ↦ PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of P))
      (u.app (op ⦋r + 1⦌) σ) φ.1) hss
    dsimp only [projCochain]
    rw [PaperLib.SSet.boundedCochainMap_f_val,
      PaperLib.SSet.cochainEval_cochainComplexMap,
      PaperLib.SSet.cochainEval_cochainComplexMap]
    exact hval
  have hproj_d : CB.d (r + 1) (r + 2) (projCochain.f (r + 1) φ) = 0 := by
    have hcomm := HomologicalComplex.Hom.comm_apply projCochain (r + 1) (r + 2) φ
    change CB.d (r + 1) (r + 2) (projCochain.f (r + 1) φ) = 0
    rw [hcomm]
    change projCochain.f (r + 2)
      ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of P)) ℝ ℝ).d
        (r + 1) (r + 2) φ) = 0
    rw [hφ, map_zero]
  intro m hm
  induction m with
  | zero =>
    have hex0 : ∀ I : Fin 1 ↪o Fin (r + 1), ∃ α0 : Comp x₀ (openInter W I) → CB.X r,
        (∀ V, CB.d r (r + 1) (α0 V) = projCochain.f (r + 1) φ) ∧
        (∀ g V, α0 (smulComp x₀ (openInter W I) g V) = (deckCochain x₀ g⁻¹).f r (α0 V)) :=
      fun I ↦ exists_equivariant_primitive x₀
        (hasFoelnerSets_subset (openInter_subset_zero W I) (hW_am (I 0)))
        (fun _ ↦ projCochain.f (r + 1) φ) (fun _ ↦ hproj_d) (fun g _ ↦ (hproj_eq g).symm)
    refine ⟨{
      α := fun k d hkm hkd I V ↦ by
        have hk0 : k = 0 := Nat.le_zero.1 hkm
        subst k
        have hdr : d = r := by omega
        subst d
        exact Classical.choose (hex0 I) V
      eqv := fun k d hkm hkd I g V ↦ by
        have hk0 : k = 0 := Nat.le_zero.1 hkm
        subst k
        have hdr : d = r := by omega
        subst d
        exact (Classical.choose_spec (hex0 I)).2 g V
      d_zero := fun I V ↦ (Classical.choose_spec (hex0 I)).1 V
      d_succ := fun _ _ hk ↦ absurd hk (by omega) }⟩
  | succ m ih =>
    obtain ⟨T⟩ := ih (Nat.le_of_succ_le hm)
    let dNext : ℕ := r - (m + 1)
    have hdNext : m + 1 + dNext = r := by omega
    have hdPrev : m + (dNext + 1) = r := by omega
    let rhs : (I : Fin (m + 2) ↪o Fin (r + 1)) → Comp x₀ (openInter W I) → CB.X (dNext + 1) :=
      fun I V ↦ ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) •
        T.α m (dNext + 1) (le_refl m) hdPrev (faceIdx j I)
          (inclComp x₀ (openInter_subset_faceIdx W j I) V)
    have hrhs_eq : ∀ I g V,
        rhs I (smulComp x₀ (openInter W I) g V) = (deckCochain x₀ g⁻¹).f (dNext + 1) (rhs I V) := by
      intro I g V
      dsimp only [rhs]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smulComp_inclComp, T.eqv]
    have hrhs_d : ∀ I V, CB.d (dNext + 1) (dNext + 2) (rhs I V) = 0 := by
      intro I V
      dsimp only [rhs]
      rw [map_sum]
      cases m with
      | zero =>
        have hstep : ∀ (d : ℕ) (hd : d = r) (hd0 : 0 + d = r),
            ∑ x : Fin 2, CB.d d (d + 1) ((-1 : ℝ) ^ (x : ℕ) •
              T.α 0 d (le_refl 0) hd0 (faceIdx x I)
                (inclComp x₀ (openInter_subset_faceIdx W x I) V)) = 0 := by
          rintro _ rfl _
          dsimp only [CB]
          simp only [map_smul, T.d_zero]
          rw [Fin.sum_univ_two]
          simp
        exact hstep (dNext + 1) (by omega) hdPrev
      | succ m' =>
        dsimp only [CB]
        simp only [map_smul, T.d_succ m' (dNext + 1) (le_refl _) hdPrev]
        apply Subtype.ext
        refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
        rw [show (0 : (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj
            (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X (dNext + 2)).1 = 0 from rfl,
          PaperLib.SSet.cochainEval_zero]
        have hlin : PaperLib.SSet.cochainEval
            (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) σ
            (∑ j : Fin (m' + 3), (-1 : ℝ) ^ (j : ℕ) •
              ∑ i : Fin (m' + 2), (-1 : ℝ) ^ (i : ℕ) •
                T.α m' (dNext + 2) (Nat.le_succ m') (by omega) (faceIdx i (faceIdx j I))
                  (inclComp x₀ (openInter_subset_faceIdx W i (faceIdx j I))
                    (inclComp x₀ (openInter_subset_faceIdx W j I) V))).1 =
            ∑ j : Fin (m' + 3), ∑ i : Fin (m' + 2), (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) *
              PaperLib.SSet.cochainEval
                (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) σ
                (T.α m' (dNext + 2) (Nat.le_succ m') (by omega) (faceIdx i (faceIdx j I))
                  (inclComp x₀ (openInter_subset_faceIdx W i (faceIdx j I))
                    (inclComp x₀ (openInter_subset_faceIdx W j I) V))).1 := by
          simp only [boundedCochain_val_sum, cochainEval_sum, boundedCochain_val_smul,
            PaperLib.SSet.cochainEval_smul, smul_eq_mul, Finset.mul_sum, ← mul_assoc, ← pow_add]
        rw [hlin]
        refine double_sum_succAbove_eq_zero _ fun i j hij ↦ ?_
        have hIeq : faceIdx i (faceIdx j.succ I) = faceIdx j (faceIdx i.castSucc I) :=
          RelEmbedding.ext fun t ↦ congrArg I (congrFun (succAbove_succ_comp_succAbove hij) t)
        obtain ⟨y, hy, hV⟩ := V.2
        have hyV : y ∈ V.1 := by rw [hV]; exact mem_pathComponentIn_self hy
        have hmem_incl : ∀ (U₁ U₂ : Set P) (h : U₁ ⊆ U₂) (C : Comp x₀ U₁),
            y ∈ C.1 → y ∈ (inclComp x₀ h C).1 := fun U₁ U₂ h C hyC ↦ by
          rw [inclComp_eq_of_mem x₀ h C hyC]
          obtain ⟨y', hy', hC⟩ := C.2
          rw [hC] at hyC
          exact mem_pathComponentIn_self (h (hyC.target_mem))
        have hVeq : HEq
            (inclComp x₀ (openInter_subset_faceIdx W i (faceIdx j.succ I))
              (inclComp x₀ (openInter_subset_faceIdx W j.succ I) V))
            (inclComp x₀ (openInter_subset_faceIdx W j (faceIdx i.castSucc I))
              (inclComp x₀ (openInter_subset_faceIdx W i.castSucc I) V)) := by
          have h1 := inclComp_eq_of_mem x₀ (openInter_subset_faceIdx W i (faceIdx j.succ I))
            (inclComp x₀ (openInter_subset_faceIdx W j.succ I) V)
            (hmem_incl _ _ _ V hyV)
          have h2 := inclComp_eq_of_mem x₀ (openInter_subset_faceIdx W j (faceIdx i.castSucc I))
            (inclComp x₀ (openInter_subset_faceIdx W i.castSucc I) V)
            (hmem_incl _ _ _ V hyV)
          have hgen : ∀ (I₁ I₂ : Fin (m' + 1) ↪o Fin (r + 1)) (hI : I₁ = I₂)
              (C₁ : Comp x₀ (openInter W I₁)) (C₂ : Comp x₀ (openInter W I₂)),
              C₁.1 = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' openInter W I₁) y →
              C₂.1 = pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' openInter W I₂) y →
              HEq C₁ C₂ := by
            rintro I₁ _ rfl C₁ C₂ hC₁ hC₂
            exact heq_of_eq (Subtype.ext (hC₁.trans hC₂.symm))
          exact hgen _ _ hIeq _ _ h1 h2
        have hgen2 : ∀ (I₁ I₂ : Fin (m' + 1) ↪o Fin (r + 1)) (hI : I₁ = I₂)
            (C₁ : Comp x₀ (openInter W I₁)) (C₂ : Comp x₀ (openInter W I₂)),
            HEq C₁ C₂ →
            T.α m' (dNext + 2) (Nat.le_succ m') (by omega) I₁ C₁ =
              T.α m' (dNext + 2) (Nat.le_succ m') (by omega) I₂ C₂ := by
          rintro I₁ _ rfl C₁ C₂ hC
          cases eq_of_heq hC
          rfl
        rw [hgen2 _ _ hIeq _ _ hVeq]
    have hex_next : ∀ I : Fin (m + 2) ↪o Fin (r + 1),
        ∃ αN : Comp x₀ (openInter W I) → CB.X dNext,
          (∀ V, CB.d dNext (dNext + 1) (αN V) = rhs I V) ∧
          (∀ g V, αN (smulComp x₀ (openInter W I) g V) =
            (deckCochain x₀ g⁻¹).f dNext (αN V)) :=
      fun I ↦ exists_equivariant_primitive x₀
        (hasFoelnerSets_subset (openInter_subset_zero W I) (hW_am (I 0)))
        (rhs I) (hrhs_d I) (hrhs_eq I)
    let αNext : (I : Fin (m + 2) ↪o Fin (r + 1)) → Comp x₀ (openInter W I) → CB.X dNext :=
      fun I ↦ Classical.choose (hex_next I)
    have hαNext_d : ∀ I V, CB.d dNext (dNext + 1) (αNext I V) = rhs I V :=
      fun I ↦ (Classical.choose_spec (hex_next I)).1
    have hαNext_eq : ∀ I g V,
        αNext I (smulComp x₀ (openInter W I) g V) =
          (deckCochain x₀ g⁻¹).f dNext (αNext I V) :=
      fun I ↦ (Classical.choose_spec (hex_next I)).2
    refine ⟨{
      α := fun k d hkm hkd I V ↦
        if hk : k ≤ m then T.α k d hk hkd I V
        else by
          have hk' : k = m + 1 := by omega
          subst k
          have hd' : d = dNext := by omega
          subst d
          exact αNext I V
      eqv := fun k d hkm hkd I g V ↦ by
        by_cases hk : k ≤ m
        · simp only [hk, ↓reduceDIte]
          exact T.eqv k d hk hkd I g V
        · have hk' : k = m + 1 := by omega
          subst k
          have hd' : d = dNext := by omega
          subst d
          simp only [hk, ↓reduceDIte]
          exact hαNext_eq I g V
      d_zero := fun I V ↦ by
        simp only [Nat.zero_le, ↓reduceDIte]
        exact T.d_zero I V
      d_succ := fun k d hk hkd I V ↦ by
        by_cases hlt : k + 1 ≤ m
        · have hkm' : k ≤ m := Nat.le_of_succ_le hlt
          simp only [hlt, hkm', ↓reduceDIte]
          exact T.d_succ k d hlt hkd I V
        · have hk' : k = m := by omega
          subst k
          have hd' : d = dNext := by omega
          subst d
          simp only [hlt, le_refl m, ↓reduceDIte]
          exact hαNext_d I V }⟩

end ForwardInduction

/-! ### Part 2: Descent, Alternating Extension, Weil's Čech Chase, and Main Theorem -/

section DescentAndWeilChase

private def descend {P : Type} [TopologicalSpace P] [PathConnectedSpace P]
    [LocallyPathConnectedSpace P] [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {V₀ : Set P} {m : ℕ}
    (c : Comp x₀ V₀ →
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m)
    (σ : (TopCat.toSSet.obj (TopCat.of P)) _⦋m⦌)
    (hσ : Set.range ((TopCat.of P).toSSetObjEquiv (op ⦋m⦌) σ) ⊆ V₀) : ℝ :=
  let f := (TopCat.of P).toSSetObjEquiv (op ⦋m⦌) σ
  let y₀ := Classical.choose (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
    (f (StdSimplex.single 0)))
  have hy₀ : y₀.proj = f (StdSimplex.single 0) :=
    Classical.choose_spec (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
      (f (StdSimplex.single 0)))
  let hex := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ f
    (StdSimplex.single 0) y₀ hy₀
  let F := Classical.choose hex
  let σLift := ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌)).symm F
  let V : Comp x₀ V₀ := ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀,
    ⟨y₀, hy₀.symm ▸ hσ ⟨StdSimplex.single 0, rfl⟩, rfl⟩⟩
  PaperLib.SSet.cochainEval
    (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) σLift (c V).1

private lemma descend_eq_of_lift {P : Type} [TopologicalSpace P] [PathConnectedSpace P]
    [LocallyPathConnectedSpace P] [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {V₀ : Set P} {m : ℕ}
    (c : Comp x₀ V₀ →
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m)
    (hc_eq : ∀ g V, c (smulComp x₀ V₀ g V) = (deckCochain x₀ g⁻¹).f m (c V))
    (σ : (TopCat.toSSet.obj (TopCat.of P)) _⦋m⦌)
    (hσ : Set.range ((TopCat.of P).toSSetObjEquiv (op ⦋m⦌) σ) ⊆ V₀)
    (σLift' : (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) _⦋m⦌)
    (hproj : (TopCat.toSSet.map (TopCat.ofHom
      ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩)).app (op ⦋m⦌)
        σLift' = σ)
    (V' : Comp x₀ V₀)
    (hmem : (((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌) σLift')
      (StdSimplex.single 0)) ∈ V'.1) :
    descend x₀ c σ hσ =
      PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
        σLift' (c V').1 := by
  let f := (TopCat.of P).toSSetObjEquiv (op ⦋m⦌) σ
  let y₀ := Classical.choose (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
    (f (StdSimplex.single 0)))
  have hy₀ : y₀.proj = f (StdSimplex.single 0) :=
    Classical.choose_spec (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
      (f (StdSimplex.single 0)))
  let hex := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ f
    (StdSimplex.single 0) y₀ hy₀
  let F := Classical.choose hex
  have hF : F (StdSimplex.single 0) = y₀ ∧ TauCeti.UniversalCover.proj ∘ F = f :=
    (Classical.choose_spec hex).1
  let F' := (TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌) σLift'
  have hF'_proj : TauCeti.UniversalCover.proj ∘ F' = f := by
    funext z
    have hv := congrArg (fun u ↦ ((TopCat.of P).toSSetObjEquiv (op ⦋m⦌) u) z) hproj
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hv
    exact hv
  have hsame_proj : (F' (StdSimplex.single 0)).proj = y₀.proj := by
    rw [hy₀]; exact congrFun hF'_proj (StdSimplex.single 0)
  obtain ⟨g, hg⟩ := (TauCeti.UniversalCover.proj_eq_iff_mem_orbit (x₀ := x₀)).1 hsame_proj
  change g • y₀ = F' (StdSimplex.single 0) at hg
  let gF : C(StdSimplex ℝ (Fin (m + 1)), TauCeti.UniversalCover x₀) :=
    ⟨fun z ↦ g • F z, (continuous_const_smul g).comp F.continuous⟩
  have hgF_eq : gF = F' := by
    have hex' := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ f
      (StdSimplex.single 0) (F' (StdSimplex.single 0)) (congrFun hF'_proj (StdSimplex.single 0))
    have h1 := (Classical.choose_spec hex').2 gF ⟨by simp [gF, hF.1, hg], by
      funext z; change (g • F z).proj = f z; rw [TauCeti.UniversalCover.proj_smul]
      exact congrFun hF.2 z⟩
    have h2 := (Classical.choose_spec hex').2 F' ⟨rfl, hF'_proj⟩
    exact h1.trans h2.symm
  let σLift := ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌)).symm F
  have hσLift' : σLift' = (deckSSet x₀ g).app (op ⦋m⦌) σLift := by
    apply ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌)).injective
    apply ContinuousMap.ext
    intro z
    rw [toSSetObjEquiv_deckSSet_apply]
    have := congrArg (fun u : C(StdSimplex ℝ (Fin (m + 1)), TauCeti.UniversalCover x₀) ↦ u z)
      hgF_eq
    simpa [σLift, gF, F'] using this.symm
  let V : Comp x₀ V₀ := ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀,
    ⟨y₀, hy₀.symm ▸ hσ ⟨StdSimplex.single 0, rfl⟩, rfl⟩⟩
  have hV' : V' = smulComp x₀ V₀ g V := by
    apply Subtype.ext
    obtain ⟨y', _, hV'_eq⟩ := V'.2
    change V'.1 = (g • ·) '' pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀
    rw [hV'_eq, image_smul_pathComponentIn, hg]
    rw [hV'_eq] at hmem
    exact Set.ext fun z ↦ ⟨hmem.symm.trans, hmem.trans⟩
  change PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
    σLift (c V).1 = _
  rw [hV', hc_eq g V, hσLift', deckCochain_f_eval]
  have hinv : (deckSSet x₀ g⁻¹).app (op ⦋m⦌) ((deckSSet x₀ g).app (op ⦋m⦌) σLift) = σLift := by
    change (deckSSet x₀ g ≫ deckSSet x₀ g⁻¹).app (op ⦋m⦌) σLift = σLift
    rw [← deckSSet_mul, inv_mul_cancel, deckSSet_one]
    rfl
  rw [hinv]

private lemma range_δ_subset {P : Type} [TopologicalSpace P] {m : ℕ} {V₀ : Set P}
    {τ : (TopCat.toSSet.obj (TopCat.of P)) _⦋m + 1⦌}
    (hτ : Set.range ((TopCat.of P).toSSetObjEquiv (op ⦋m + 1⦌) τ) ⊆ V₀) (t : Fin (m + 2)) :
    Set.range ((TopCat.of P).toSSetObjEquiv (op ⦋m⦌)
      ((TopCat.toSSet.obj (TopCat.of P)).δ t τ)) ⊆ V₀ := by
  rintro _ ⟨z, rfl⟩
  change ((TopCat.of P).toSSetObjEquiv (op ⦋m⦌)
    ((TopCat.toSSet.obj (TopCat.of P)).map (SimplexCategory.δ t).op τ)) z ∈ V₀
  rw [TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.δ t)]
  exact hτ ⟨_, rfl⟩

private lemma descend_d {P : Type} [TopologicalSpace P] [PathConnectedSpace P]
    [LocallyPathConnectedSpace P] [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {V₀ : Set P} {m : ℕ}
    (c : Comp x₀ V₀ →
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).X m)
    (hc_eq : ∀ g V, c (smulComp x₀ V₀ g V) = (deckCochain x₀ g⁻¹).f m (c V))
    (τ : (TopCat.toSSet.obj (TopCat.of P)) _⦋m + 1⦌)
    (hτ : Set.range ((TopCat.of P).toSSetObjEquiv (op ⦋m + 1⦌) τ) ⊆ V₀) :
    (∑ t : Fin (m + 2), (-1 : ℝ) ^ (t : ℕ) *
      descend x₀ c ((TopCat.toSSet.obj (TopCat.of P)).δ t τ) (range_δ_subset hτ t)) =
    descend x₀ (fun V ↦
      (PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))) ℝ ℝ).d
        m (m + 1) (c V)) τ hτ := by
  let f := (TopCat.of P).toSSetObjEquiv (op ⦋m + 1⦌) τ
  let y₀ := Classical.choose (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
    (f (StdSimplex.single 0)))
  have hy₀ : y₀.proj = f (StdSimplex.single 0) :=
    Classical.choose_spec (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
      (f (StdSimplex.single 0)))
  let hex := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ f
    (StdSimplex.single 0) y₀ hy₀
  let F := Classical.choose hex
  have hF : F (StdSimplex.single 0) = y₀ ∧ TauCeti.UniversalCover.proj ∘ F = f :=
    (Classical.choose_spec hex).1
  let τLift := ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m + 1⦌)).symm F
  let V : Comp x₀ V₀ := ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀,
    ⟨y₀, hy₀.symm ▸ hτ ⟨StdSimplex.single 0, rfl⟩, rfl⟩⟩
  let projTop : TopCat.of (TauCeti.UniversalCover x₀) ⟶ TopCat.of P :=
    TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩
  have hτ_proj : (TopCat.toSSet.map projTop).app (op ⦋m + 1⦌) τLift = τ := by
    apply ((TopCat.of P).toSSetObjEquiv (op ⦋m + 1⦌)).injective
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    ext z
    simpa [τLift, projTop] using congrFun hF.2 z
  have hface : ∀ t : Fin (m + 2),
      descend x₀ c ((TopCat.toSSet.obj (TopCat.of P)).δ t τ) (range_δ_subset hτ t) =
      PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
        ((TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))).δ t τLift) (c V).1 := by
    intro t
    refine descend_eq_of_lift x₀ c hc_eq _ _ _ ?_ V ?_
    · have hnat := NatTrans.naturality_apply (TopCat.toSSet.map projTop)
        (SimplexCategory.δ t).op τLift
      change (TopCat.toSSet.map projTop).app (op ⦋m⦌)
        ((TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))).map
          (SimplexCategory.δ t).op τLift) = _
      rw [hnat, hτ_proj]
      rfl
    · change ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋m⦌)
        ((TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀))).map
          (SimplexCategory.δ t).op τLift)) (StdSimplex.single 0) ∈ V.1
      rw [TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.δ t)]
      change F (StdSimplex.map (SimplexCategory.δ t) (StdSimplex.single 0)) ∈
        pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' V₀) y₀
      rw [← hF.1]
      refine ⟨(PathConnectedSpace.somePath (StdSimplex.single 0)
        (StdSimplex.map (SimplexCategory.δ t) (StdSimplex.single 0))).map F.continuous,
        fun s ↦ ?_⟩
      change (F _).proj ∈ V₀
      rw [show (F _).proj = f _ from congrFun hF.2 _]
      exact hτ ⟨_, rfl⟩
  simp_rw [hface, ← zsmul_neg_one_pow]
  rw [← PaperLib.SSet.cochainEval_d (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
    (n := m), ← PaperLib.SSet.boundedCochainComplex_d_val]
  rfl

private lemma boundedSingularCohomologyComparison_eq_zero_of_pathConnected {P : Type}
    [TopologicalSpace P] [PathConnectedSpace P] [LocallyPathConnectedSpace P]
    [TauCeti.SemilocallySimplyConnectedSpace P]
    (x₀ : P) {r : ℕ} (W : Fin (r + 1) → Set P)
    (hW_open : ∀ i, IsOpen (W i))
    (hW_am : ∀ i (x : W i),
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal (W i)) x).range)
    (hW_cov : ⋃ i, W i = Set.univ) :
    PaperLib.TopCat.boundedSingularCohomologyComparison (TopCat.of P) ℝ ℝ (r + 1) = 0 := by
  let XP := TopCat.of P
  let SP := TopCat.toSSet.obj XP
  ext α
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  obtain ⟨z, rfl⟩ :=
    (PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).moduleCat_homologyπ_surjective (r + 1) α
  let φ : (PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).X (r + 1) :=
    (PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).iCycles (r + 1) z
  have hφ_d : (PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).d (r + 1) (r + 2) φ = 0 :=
    ConcreteCategory.congr_hom
      ((PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).iCycles_d (r + 1) (r + 2)) z
  obtain ⟨T⟩ := exists_forwardTower x₀ W hW_am φ hφ_d r (le_refl r)
  have horder : ∀ {k : ℕ} (I₁ I₂ : Fin (k + 1) ↪o Fin (r + 1)),
      Set.range I₁ = Set.range I₂ → I₁ = I₂ := by
    intro k I₁ I₂ hr
    have hfin : (Finset.univ.image (⇑I₁)) = (Finset.univ.image (⇑I₂)) := by
      ext x; simpa [Set.mem_range] using congrFun (congrArg Membership.mem hr) x
    have h1 : I₁ = (Finset.univ.image (⇑I₁)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ I₁.injective, Finset.card_univ,
          Fintype.card_fin]) :=
      RelEmbedding.ext fun x ↦ congrFun (Finset.orderEmbOfFin_unique _
        (fun y ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y)) I₁.strictMono) x
    have h2 : I₂ = (Finset.univ.image (⇑I₂)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ I₂.injective, Finset.card_univ,
          Fintype.card_fin]) :=
      RelEmbedding.ext fun x ↦ congrFun (Finset.orderEmbOfFin_unique _
        (fun y ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y)) I₂.strictMono) x
    rw [h1, h2]; congr 1
  let factorInj : ∀ {k : ℕ} {f : Fin (k + 1) → Fin (r + 1)}, Function.Injective f →
      Σ I : Fin (k + 1) ↪o Fin (r + 1), { π : Equiv.Perm (Fin (k + 1)) // I ∘ π = f } := by
    intro k f hf
    let S : Finset (Fin (r + 1)) := Finset.univ.image f
    have hcard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let eI : Fin (k + 1) ≃o S := S.orderIsoOfFin hcard
    let I : Fin (k + 1) ↪o Fin (r + 1) := eI.toOrderEmbedding.trans (OrderEmbedding.subtype _)
    let eF : Fin (k + 1) ≃ S := Equiv.ofBijective
      (fun j ↦ ⟨f j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hy; exact ⟨j, Subtype.ext hj⟩⟩
    let π : Equiv.Perm (Fin (k + 1)) := eF.trans eI.toEquiv.symm
    refine ⟨I, ⟨π, ?_⟩⟩
    funext j
    change (eI (eI.symm (eF j))).1 = f j
    rw [eI.apply_symm_apply]
    rfl
  let aTil : (k d : ℕ) → k + d = r → (Fin (k + 1) → Fin (r + 1)) → SP _⦋d⦌ → ℝ :=
    fun k d hkd f σ ↦
      @dite ℝ (Function.Injective f ∧ Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ ⋂ j, W (f j))
        (Classical.propDecidable _)
        (fun h ↦
          let p := factorInj h.1
          have hsub : Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ openInter W p.1 := by
            intro y hy
            refine Set.mem_iInter.2 fun j ↦ ?_
            have hmem := Set.mem_iInter.1 (h.2 hy) (p.2.1.symm j)
            have hpeq : f (p.2.1.symm j) = p.1 j := by
              have := congrFun p.2.2 (p.2.1.symm j)
              simpa using this.symm
            rwa [← hpeq]
          (Equiv.Perm.sign p.2.1 : ℝ) * descend x₀ (T.α k d (by omega) hkd p.1) σ hsub)
        (fun _ ↦ 0)
  have haTil_alt : ∀ (k d : ℕ) (hkd : k + d = r) (f : Fin (k + 1) → Fin (r + 1))
      (ρ : Equiv.Perm (Fin (k + 1))) (σ : SP _⦋d⦌),
      aTil k d hkd (f ∘ ρ) σ = (Equiv.Perm.sign ρ : ℝ) * aTil k d hkd f σ := by
    intro k d hkd f ρ σ
    have hiff : (Function.Injective (f ∘ ρ) ∧
        Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ ⋂ j, W ((f ∘ ρ) j)) ↔
        (Function.Injective f ∧
        Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ ⋂ j, W (f j)) := by
      constructor
      · rintro ⟨hi, hr⟩
        refine ⟨fun a b hab ↦ ρ.symm.injective (hi (by simpa using hab)),
          fun y hy ↦ Set.mem_iInter.2 fun j ↦ ?_⟩
        simpa using Set.mem_iInter.1 (hr hy) (ρ.symm j)
      · rintro ⟨hi, hr⟩
        exact ⟨hi.comp ρ.injective,
          fun y hy ↦ Set.mem_iInter.2 fun j ↦ Set.mem_iInter.1 (hr hy) (ρ j)⟩
    dsimp only [aTil]
    split_ifs with h' h h
    · let p1 := factorInj h.1
      let p2 := factorInj h'.1
      have hIeq : p2.1 = p1.1 := by
        have hrange : Set.range p2.1 = Set.range p1.1 := by
          ext y; simp only [Set.mem_range]
          refine ⟨fun ⟨j, hj⟩ ↦ ⟨p1.2.1 (ρ (p2.2.1.symm j)), ?_⟩,
            fun ⟨j, hj⟩ ↦ ⟨p2.2.1 (ρ.symm (p1.2.1.symm j)), ?_⟩⟩
          · calc p1.1 (p1.2.1 (ρ (p2.2.1.symm j))) = (f ∘ ρ) (p2.2.1.symm j) :=
                congrFun p1.2.2 (ρ (p2.2.1.symm j))
              _ = p2.1 (p2.2.1 (p2.2.1.symm j)) := (congrFun p2.2.2 (p2.2.1.symm j)).symm
              _ = y := by simpa using hj
          · calc p2.1 (p2.2.1 (ρ.symm (p1.2.1.symm j))) = f (p1.2.1.symm j) := by
                  simpa using congrFun p2.2.2 (ρ.symm (p1.2.1.symm j))
              _ = p1.1 (p1.2.1 (p1.2.1.symm j)) := (congrFun p1.2.2 (p1.2.1.symm j)).symm
              _ = y := by simpa using hj
        exact horder p2.1 p1.1 hrange
      have hπeq : p2.2.1 = p1.2.1 * ρ := by
        refine Equiv.ext fun j ↦ p1.1.injective ?_
        calc p1.1 (p2.2.1 j) = p2.1 (p2.2.1 j) := congrFun (congrArg DFunLike.coe hIeq.symm) _
          _ = (f ∘ ρ) j := congrFun p2.2.2 j
          _ = p1.1 (p1.2.1 (ρ j)) := (congrFun p1.2.2 (ρ j)).symm
      have hgen : ∀ (I₁ I₂ : Fin (k + 1) ↪o Fin (r + 1)) (π₁ π₂ : Equiv.Perm (Fin (k + 1)))
          (hI : I₁ = I₂) (hπ : π₂ = π₁ * ρ) (h1 h2),
          (Equiv.Perm.sign π₂ : ℝ) * descend x₀ (T.α k d (by omega) hkd I₂) σ h2 =
            (Equiv.Perm.sign ρ : ℝ) *
              ((Equiv.Perm.sign π₁ : ℝ) * descend x₀ (T.α k d (by omega) hkd I₁) σ h1) := by
        rintro _ _ _ _ rfl rfl h1 h2
        rw [map_mul, Units.val_mul, Int.cast_mul]
        ring
      exact hgen p1.1 p2.1 p1.2.1 p2.2.1 hIeq.symm hπeq _ _
    · exact absurd (hiff.1 h') h
    · exact absurd (hiff.2 h) h'
    · rw [mul_zero]
  have haTil_emb : ∀ (k d : ℕ) (hkd : k + d = r) (I : Fin (k + 1) ↪o Fin (r + 1)) (σ : SP _⦋d⦌)
      (hσ : Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ openInter W I),
      aTil k d hkd I σ = descend x₀ (T.α k d (by omega) hkd I) σ hσ := by
    intro k d hkd I σ hσ
    have h : Function.Injective I ∧
        Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ) ⊆ ⋂ j, W (I j) := ⟨I.injective, hσ⟩
    dsimp only [aTil]
    split_ifs with h1
    · let p := factorInj h1.1
      have hIeq : p.1 = I := by
        refine horder p.1 I ?_
        ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨p.2.1.symm j, by
            have := congrFun p.2.2 (p.2.1.symm j)
            simpa [hj] using this.symm⟩,
          fun ⟨j, hj⟩ ↦ ⟨p.2.1 j, by
            have := congrFun p.2.2 j
            simpa [hj] using this⟩⟩
      have hπ1 : p.2.1 = 1 := Equiv.ext fun j ↦ I.injective <| by
        calc I (p.2.1 j) = p.1 (p.2.1 j) := congrFun (congrArg DFunLike.coe hIeq.symm) _
          _ = I j := congrFun p.2.2 j
      have hgen : ∀ (I₁ : Fin (k + 1) ↪o Fin (r + 1)) (π : Equiv.Perm (Fin (k + 1)))
          (hI : I₁ = I) (hπ : π = 1) (hsub),
          (Equiv.Perm.sign π : ℝ) * descend x₀ (T.α k d (by omega) hkd I₁) σ hsub =
            descend x₀ (T.α k d (by omega) hkd I) σ hσ := by
        rintro _ _ rfl rfl _; simp
      exact hgen p.1 p.2.1 hIeq hπ1 _
    · exact absurd h h1
  have haTil_d0 : ∀ (f : Fin 1 → Fin (r + 1)) (τ : SP _⦋r + 1⦌),
      Set.range (XP.toSSetObjEquiv (op ⦋r + 1⦌) τ) ⊆ ⋂ j, W (f j) →
      (∑ t : Fin (r + 2), (-1 : ℝ) ^ (t : ℕ) * aTil 0 r (zero_add r) f (SP.δ t τ)) =
        PaperLib.SSet.cochainEval SP τ φ.1 := by
    intro f τ hτ
    let I : Fin 1 ↪o Fin (r + 1) := OrderEmbedding.ofStrictMono f fun a b h ↦ by omega
    have hsub : Set.range (XP.toSSetObjEquiv (op ⦋r + 1⦌) τ) ⊆ openInter W I := hτ
    have hterm : ∀ t : Fin (r + 2),
        aTil 0 r (zero_add r) f (SP.δ t τ) =
          descend x₀ (T.α 0 r (Nat.zero_le r) (zero_add r) I) (SP.δ t τ)
            (range_δ_subset hsub t) :=
      fun t ↦ haTil_emb 0 r (zero_add r) I (SP.δ t τ) (range_δ_subset hsub t)
    simp_rw [hterm]
    rw [descend_d x₀ (T.α 0 r (Nat.zero_le r) (zero_add r) I)
      (T.eqv 0 r (Nat.zero_le r) (zero_add r) I) τ hsub]
    let fτ := XP.toSSetObjEquiv (op ⦋r + 1⦌) τ
    let y₀ := Classical.choose (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
      (fτ (StdSimplex.single 0)))
    have hy₀ : y₀.proj = fτ (StdSimplex.single 0) :=
      Classical.choose_spec (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
        (fτ (StdSimplex.single 0)))
    let hex := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ fτ
      (StdSimplex.single 0) y₀ hy₀
    let F := Classical.choose hex
    have hF := (Classical.choose_spec hex).1
    let τLift := ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋r + 1⦌)).symm F
    let V : Comp x₀ (openInter W I) :=
      ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' openInter W I) y₀,
        ⟨y₀, hy₀.symm ▸ hsub ⟨StdSimplex.single 0, rfl⟩, rfl⟩⟩
    let projTop : TopCat.of (TauCeti.UniversalCover x₀) ⟶ XP :=
      TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩
    have hproj : (TopCat.toSSet.map projTop).app (op ⦋r + 1⦌) τLift = τ := by
      apply (XP.toSSetObjEquiv (op ⦋r + 1⦌)).injective
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
      ext z; simpa [τLift, projTop, fτ, F] using congrFun hF.2 z
    change PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
      τLift ((PaperLib.SSet.boundedCochainComplex
        (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
        ℝ ℝ).d r (r + 1) (T.α 0 r (Nat.zero_le r) (zero_add r) I V)).1 = _
    rw [T.d_zero I V, PaperLib.SSet.boundedCochainMap_f_val,
      PaperLib.SSet.cochainEval_cochainComplexMap, hproj]
  have haTil_dsucc : ∀ (k d : ℕ) (hkd : k + 1 + d = r) (f : Fin (k + 2) → Fin (r + 1))
      (τ : SP _⦋d + 1⦌),
      Set.range (XP.toSSetObjEquiv (op ⦋d + 1⦌) τ) ⊆ ⋂ j, W (f j) →
      (∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) * aTil (k + 1) d hkd f (SP.δ t τ)) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
        aTil k (d + 1) (by omega) (f ∘ j.succAbove) τ := by
    intro k d hkd f τ hτ
    by_cases hfinj : Function.Injective f
    · let p := factorInj hfinj
      have hfeq : f = p.1 ∘ p.2.1 := p.2.2.symm
      rw [hfeq]
      have hlhs_sum : (∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) *
          aTil (k + 1) d hkd (p.1 ∘ p.2.1) (SP.δ t τ)) =
          (Equiv.Perm.sign p.2.1 : ℝ) *
            ∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) * aTil (k + 1) d hkd p.1 (SP.δ t τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [haTil_alt (k + 1) d hkd p.1 p.2.1 (SP.δ t τ)]
        ring
      rw [hlhs_sum]
      have hrhs := cechDiff_alternating (fun g ↦ aTil k (d + 1) (by omega) g τ)
        (fun g ρ ↦ haTil_alt k (d + 1) (by omega) g ρ τ) p.1 p.2.1
      have hcomp : ∀ j : Fin (k + 2),
          ((p.1 ∘ p.2.1) ∘ j.succAbove : Fin (k + 1) → Fin (r + 1)) =
            p.1 ∘ p.2.1 ∘ j.succAbove := fun _ ↦ rfl
      simp_rw [hcomp]
      rw [hrhs]
      congr 1
      have hτI : Set.range (XP.toSSetObjEquiv (op ⦋d + 1⦌) τ) ⊆ openInter W p.1 := by
        intro y hy
        refine Set.mem_iInter.2 fun j ↦ ?_
        have hmem := Set.mem_iInter.1 (hτ hy) (p.2.1.symm j)
        have hpeq : f (p.2.1.symm j) = p.1 j := by
          have := congrFun p.2.2 (p.2.1.symm j); simpa using this.symm
        rwa [← hpeq]
      have hterm1 : ∀ t : Fin (d + 2),
          aTil (k + 1) d hkd p.1 (SP.δ t τ) =
            descend x₀ (T.α (k + 1) d (by omega) hkd p.1) (SP.δ t τ) (range_δ_subset hτI t) :=
        fun t ↦ haTil_emb (k + 1) d hkd p.1 (SP.δ t τ) (range_δ_subset hτI t)
      simp_rw [hterm1]
      rw [descend_d x₀ (T.α (k + 1) d (by omega) hkd p.1)
        (T.eqv (k + 1) d (by omega) hkd p.1) τ hτI]
      let fτ := XP.toSSetObjEquiv (op ⦋d + 1⦌) τ
      let y₀ := Classical.choose (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
        (fτ (StdSimplex.single 0)))
      have hy₀ : y₀.proj = fτ (StdSimplex.single 0) :=
        Classical.choose_spec (TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
          (fτ (StdSimplex.single 0)))
      let hex := TauCeti.UniversalCover.existsUnique_continuousMap_lifts x₀ fτ
        (StdSimplex.single 0) y₀ hy₀
      let F := Classical.choose hex
      have hF := (Classical.choose_spec hex).1
      let τLift := ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv (op ⦋d + 1⦌)).symm F
      let V : Comp x₀ (openInter W p.1) :=
        ⟨pathComponentIn (TauCeti.UniversalCover.proj ⁻¹' openInter W p.1) y₀,
          ⟨y₀, hy₀.symm ▸ hτI ⟨StdSimplex.single 0, rfl⟩, rfl⟩⟩
      let projTop : TopCat.of (TauCeti.UniversalCover x₀) ⟶ XP :=
        TopCat.ofHom ⟨TauCeti.UniversalCover.proj, TauCeti.UniversalCover.continuous_proj x₀⟩
      have hτ_proj : (TopCat.toSSet.map projTop).app (op ⦋d + 1⦌) τLift = τ := by
        apply (XP.toSSetObjEquiv (op ⦋d + 1⦌)).injective
        rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        ext z; simpa [τLift, projTop, fτ, F] using congrFun hF.2 z
      change PaperLib.SSet.cochainEval (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
        τLift ((PaperLib.SSet.boundedCochainComplex
          (TopCat.toSSet.obj (TopCat.of (TauCeti.UniversalCover x₀)))
          ℝ ℝ).d d (d + 1) (T.α (k + 1) d (by omega) hkd p.1 V)).1 = _
      rw [T.d_succ k d (by omega) hkd p.1 V, boundedCochain_val_sum, cochainEval_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [boundedCochain_val_smul, PaperLib.SSet.cochainEval_smul, smul_eq_mul]
      congr 1
      have hτj : Set.range (XP.toSSetObjEquiv (op ⦋d + 1⦌) τ) ⊆ openInter W (faceIdx j p.1) :=
        hτI.trans (openInter_subset_faceIdx W j p.1)
      have hfeq' : (p.1 ∘ j.succAbove : Fin (k + 1) → Fin (r + 1)) = faceIdx j p.1 := rfl
      rw [hfeq', haTil_emb k (d + 1) (by omega) (faceIdx j p.1) τ hτj]
      symm
      refine descend_eq_of_lift x₀ (T.α k (d + 1) (by omega) (by omega) (faceIdx j p.1))
        (T.eqv k (d + 1) (by omega) (by omega) (faceIdx j p.1)) τ hτj τLift hτ_proj
        (inclComp x₀ (openInter_subset_faceIdx W j p.1) V) ?_
      have hy₀mem : y₀.proj ∈ openInter W p.1 := hy₀.symm ▸ hτI ⟨StdSimplex.single 0, rfl⟩
      have hyV : y₀ ∈ V.1 := mem_pathComponentIn_self hy₀mem
      rw [inclComp_eq_of_mem x₀ (openInter_subset_faceIdx W j p.1) V hyV]
      have hF0 : ((TopCat.of (TauCeti.UniversalCover x₀)).toSSetObjEquiv
          (op ⦋d + 1⦌) τLift) (StdSimplex.single 0) = y₀ := by
        simpa [τLift, F] using hF.1
      rw [hF0]
      exact mem_pathComponentIn_self (openInter_subset_faceIdx W j p.1 hy₀mem)
    · have hlhs : ∀ t : Fin (d + 2), aTil (k + 1) d hkd f (SP.δ t τ) = 0 := fun t ↦ by
        dsimp only [aTil]
        split_ifs with hc
        · exact absurd hc.1 hfinj
        · rfl
      simp_rw [hlhs, mul_zero, Finset.sum_const_zero]
      exact (cechDiff_eq_zero_of_not_injective (fun g ↦ aTil k (d + 1) (by omega) g τ)
        (fun g ρ ↦ haTil_alt k (d + 1) (by omega) g ρ τ) hfinj).symm
  let S : SP.Subcomplex := XP.smallSingularSubcomplex W
  let i₀ : ∀ {m : ℕ} (σ : (S : SSet) _⦋m⦌), Fin (r + 1) :=
    fun σ ↦ Classical.choose ((XP.mem_smallSingularSubcomplex_iff W σ.1).1 σ.2)
  have hi₀ : ∀ {m : ℕ} (σ : (S : SSet) _⦋m⦌),
      Set.range (XP.toSSetObjEquiv (op ⦋m⦌) σ.1) ⊆ W (i₀ σ) :=
    fun σ ↦ Classical.choose_spec ((XP.mem_smallSingularSubcomplex_iff W σ.1).1 σ.2)
  have hWeil : ∀ (d k : ℕ) (hkd : k + d = r),
      ∃ w : (Fin (k + 1) → Fin (r + 1)) → (S : SSet) _⦋d⦌ → ℝ,
        (∀ (f : Fin (k + 2) → Fin (r + 1)) (σ : (S : SSet) _⦋d⦌),
          Set.range (XP.toSSetObjEquiv (op ⦋d⦌) σ.1) ⊆ ⋂ j, W (f j) →
          ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * w (f ∘ j.succAbove) σ = 0) ∧
        (∀ (f : Fin (k + 1) → Fin (r + 1)) (τ : (S : SSet) _⦋d + 1⦌),
          Set.range (XP.toSSetObjEquiv (op ⦋d + 1⦌) τ.1) ⊆ ⋂ j, W (f j) →
          (∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) * w f ((S : SSet).δ t τ)) =
          ∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) * aTil k d hkd f (SP.δ t τ.1)) := by
    intro d
    induction d with
    | zero =>
      intro k hkd
      have hkr : k = r := by omega
      subst k
      refine ⟨fun f σ ↦ aTil r 0 hkd f σ.1, ?_, ?_⟩
      · intro f σ _
        have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
          have := Fintype.card_le_of_injective f hinj
          simp only [Fintype.card_fin] at this
          omega
        exact cechDiff_eq_zero_of_not_injective (fun g ↦ aTil r 0 hkd g σ.1)
          (fun g ρ ↦ haTil_alt r 0 hkd g ρ σ.1) hnotinj
      · intro f τ _
        rfl
    | succ d ih =>
      intro k hkd
      obtain ⟨wPrev, hwPrev_cech, hwPrev_d⟩ := ih (k + 1) (by omega)
      let hCoch : (Fin (k + 1) → Fin (r + 1)) → (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).X d :=
        fun f ↦ PaperLib.SSet.mkCochain (S : SSet) ℝ fun σ ↦ wPrev (Fin.cons (i₀ σ) f) σ
      let w : (Fin (k + 1) → Fin (r + 1)) → (S : SSet) _⦋d + 1⦌ → ℝ := fun f σ ↦
        aTil k (d + 1) hkd f σ.1 -
          PaperLib.SSet.cochainEval (S : SSet) σ
            ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).d d (d + 1) (hCoch f))
      refine ⟨w, ?_, ?_⟩
      · intro f σ hσ
        dsimp only [w]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hcech_h : (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
            PaperLib.SSet.cochainEval (S : SSet) σ
              ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).d d (d + 1)
                (hCoch (f ∘ j.succAbove)))) =
            ∑ t : Fin (d + 2), (-1 : ℝ) ^ (t : ℕ) * wPrev f ((S : SSet).δ t σ) := by
          dsimp only [hCoch]
          simp_rw [PaperLib.SSet.cochainEval_d (S : SSet) (n := d), zsmul_neg_one_pow,
            PaperLib.SSet.cochainEval_mkCochain, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hswap : ∀ j : Fin (k + 2),
              (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (t : ℕ) *
                wPrev (Fin.cons (i₀ ((S : SSet).δ t σ)) (f ∘ j.succAbove)) ((S : SSet).δ t σ)) =
              (-1 : ℝ) ^ (t : ℕ) * ((-1 : ℝ) ^ (j : ℕ) *
                wPrev (Fin.cons (i₀ ((S : SSet).δ t σ)) (f ∘ j.succAbove))
                  ((S : SSet).δ t σ)) := fun _ ↦ by ring
          simp_rw [hswap, ← Finset.mul_sum]
          congr 1
          let τ := (S : SSet).δ t σ
          let g : Fin (k + 3) → Fin (r + 1) := Fin.cons (i₀ τ) f
          have hg_range : Set.range (XP.toSSetObjEquiv (op ⦋d⦌) τ.1) ⊆ ⋂ l, W (g l) := by
            intro y hy
            refine Set.mem_iInter.2 fun l ↦ ?_
            refine Fin.cases ?_ ?_ l
            · exact hi₀ τ hy
            · intro j
              exact Set.mem_iInter.1 (range_δ_subset hσ t hy) j
          have h0 := hwPrev_cech g τ hg_range
          rw [Fin.sum_univ_succ] at h0
          have hg0 : g ∘ (0 : Fin (k + 3)).succAbove = f := by
            funext j; simp [g]
          have hgs : ∀ j : Fin (k + 2),
              g ∘ j.succ.succAbove = Fin.cons (i₀ τ) (f ∘ j.succAbove) := fun j ↦ by
            funext l
            refine Fin.cases ?_ ?_ l
            · simp [g]
            · intro a; simp [g, Fin.succ_succAbove_succ]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, hg0, hgs] at h0
          have hneg : ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * -1 *
              wPrev (Fin.cons (i₀ τ) (f ∘ j.succAbove)) τ =
              -(∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
                wPrev (Fin.cons (i₀ τ) (f ∘ j.succAbove)) τ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        rw [hcech_h, hwPrev_d f σ hσ, haTil_dsucc k d (by omega) f σ.1 hσ, sub_self]
      · intro f τ _
        dsimp only [w]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hdd : (∑ t : Fin (d + 3), (-1 : ℝ) ^ (t : ℕ) *
            PaperLib.SSet.cochainEval (S : SSet) ((S : SSet).δ t τ)
              ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).d d (d + 1) (hCoch f))) = 0 := by
          simp_rw [← zsmul_neg_one_pow]
          rw [← PaperLib.SSet.cochainEval_d (S : SSet) (n := d + 1)]
          have hd2 := HomologicalComplex.d_comp_d_apply
            (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ) d (d + 1) (d + 2) (hCoch f)
          rw [hd2, PaperLib.SSet.cochainEval_zero]
        rw [hdd, sub_zero]
        rfl
  obtain ⟨w₀, hw₀_cech, hw₀_d⟩ := hWeil r 0 (zero_add r)
  let ψS : (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).X r :=
    PaperLib.SSet.mkCochain (S : SSet) ℝ fun σ ↦ w₀ (fun _ ↦ i₀ σ) σ
  have hdψS : (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).d r (r + 1) ψS =
      (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι).f
        (r + 1) φ.1 := by
    refine PaperLib.SSet.cochain_ext fun τ ↦ ?_
    rw [PaperLib.SSet.cochainEval_d (S : SSet) (n := r),
      PaperLib.SSet.cochainEval_cochainComplexMap]
    simp_rw [zsmul_neg_one_pow]
    let i := i₀ τ
    have hface : ∀ t : Fin (r + 2),
        PaperLib.SSet.cochainEval (S : SSet) ((S : SSet).δ t τ) ψS =
          w₀ (fun _ ↦ i) ((S : SSet).δ t τ) := by
      intro t
      rw [PaperLib.SSet.cochainEval_mkCochain]
      let σ := (S : SSet).δ t τ
      let f : Fin 2 → Fin (r + 1) := ![i₀ σ, i]
      have hfr : Set.range (XP.toSSetObjEquiv (op ⦋r⦌) σ.1) ⊆ ⋂ j, W (f j) := by
        intro y hy
        refine Set.mem_iInter.2 fun j ↦ ?_
        fin_cases j
        · exact hi₀ σ hy
        · exact range_δ_subset (hi₀ τ) t hy
      have h0 := hw₀_cech f σ hfr
      rw [Fin.sum_univ_two] at h0
      have hf0 : f ∘ (0 : Fin 2).succAbove = fun _ ↦ i := by
        funext a; fin_cases a; rfl
      have hf1 : f ∘ (1 : Fin 2).succAbove = fun _ ↦ i₀ σ := by
        funext a; fin_cases a; rfl
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
        hf0, hf1] at h0
      linarith
    simp_rw [hface]
    have hτi : Set.range (XP.toSSetObjEquiv (op ⦋r + 1⦌) τ.1) ⊆ ⋂ _ : Fin 1, W i := by
      intro y hy; exact Set.mem_iInter.2 fun _ ↦ hi₀ τ hy
    rw [hw₀_d (fun _ ↦ i) τ hτi]
    exact haTil_d0 (fun _ ↦ i) τ.1 hτi
  let he := (TauCeti.smallSingularChainHomotopyEquiv (X := XP) (ModuleCat.of ℝ ℝ) W hW_open
    hW_cov).linearYonedaFunctorMap ℝ (ModuleCat.of ℝ ℝ)
  have he_hom : he.hom = SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) S.ι := by
    rw [HomotopyEquiv.linearYonedaFunctorMap_hom, TauCeti.smallSingularChainHomotopyEquiv_hom]
  let zC := HomologicalComplex.cyclesMap (PaperLib.SSet.boundedCochainInclusion SP ℝ ℝ) (r + 1) z
  let zS := HomologicalComplex.cyclesMap
    (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι)
    (r + 1) zC
  have hzS : zS = (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).toCycles r (r + 1) ψS := by
    apply (ModuleCat.mono_iff_injective
      ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).iCycles (r + 1))).1 inferInstance
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι)
        (r + 1)) zC
    have h2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (PaperLib.SSet.boundedCochainInclusion SP ℝ ℝ) (r + 1)) z
    simp only [ConcreteCategory.comp_apply, PaperLib.SSet.boundedCochainInclusion_f_apply] at h2
    have h3 := ConcreteCategory.congr_hom
      ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).toCycles_i r (r + 1)) ψS
    have h2' := congrArg
      ((SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι).f
        (r + 1)) h2
    exact h1.trans (h2'.trans (hdψS.symm.trans h3.symm))
  have hπS : HomologicalComplex.homologyMap he.hom (r + 1)
      ((PaperLib.SSet.cochainComplex SP ℝ ℝ).homologyπ (r + 1) zC) = 0 := by
    rw [he_hom]
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι)
        (r + 1)) zC
    change ((PaperLib.SSet.cochainComplex SP ℝ ℝ).homologyπ (r + 1) ≫
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) S.ι)
        (r + 1)) zC = 0
    rw [h1]
    change (PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).homologyπ (r + 1) zS = 0
    rw [hzS]
    exact ConcreteCategory.congr_hom
      ((PaperLib.SSet.cochainComplex (S : SSet) ℝ ℝ).toCycles_comp_homologyπ r (r + 1)) ψS
  have hπC : (PaperLib.SSet.cochainComplex SP ℝ ℝ).homologyπ (r + 1) zC = 0 := by
    have hinv := congrArg (HomologicalComplex.homologyMap he.inv (r + 1)) hπS
    rw [map_zero] at hinv
    have hcomp : HomologicalComplex.homologyMap he.hom (r + 1) ≫
        HomologicalComplex.homologyMap he.inv (r + 1) = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
      exact he.homotopyHomInvId.homologyMap_eq (r + 1)
    have happly := ConcreteCategory.congr_hom hcomp
      ((PaperLib.SSet.cochainComplex SP ℝ ℝ).homologyπ (r + 1) zC)
    exact happly.symm.trans hinv
  have hnat : HomologicalComplex.homologyMap (PaperLib.SSet.boundedCochainInclusion SP ℝ ℝ) (r + 1)
      ((PaperLib.SSet.boundedCochainComplex SP ℝ ℝ).homologyπ (r + 1) z) =
      (PaperLib.SSet.cochainComplex SP ℝ ℝ).homologyπ (r + 1) zC :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        (PaperLib.SSet.boundedCochainInclusion SP ℝ ℝ) (r + 1)) z
  change PaperLib.SSet.boundedCohomologyComparison SP ℝ ℝ (r + 1) _ = 0
  rw [PaperLib.SSet.boundedCohomologyComparison_def, hnat, hπC]

end DescentAndWeilChase

/-- **Gromov's Vanishing Theorem for Amenable Open Covers**: if a topological manifold `M`
modeled on a real normed space `E` admits an `n`-element open cover `U : Fin n → Set M` such that
each `U i` is `π₁`-amenable in `M`, then the bounded singular cohomology comparison homomorphism
`PaperLib.TopCat.boundedSingularCohomologyComparison (TopCat.of M) ℝ ℝ n` vanishes. -/
theorem boundedSingularCohomologyComparison_eq_zero_of_amenableOpenCover
    {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    {n : ℕ} (U : Fin n → Set M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_am : ∀ i (x : U i),
      TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) x).range)
    (hU_cov : ⋃ i, U i = Set.univ) :
    PaperLib.TopCat.boundedSingularCohomologyComparison (TopCat.of M) ℝ ℝ n = 0 := by
  cases n with
  | zero =>
    have hempty : IsEmpty M := ⟨fun x ↦ by
      have hx : x ∈ (⋃ i : Fin 0, U i) := hU_cov.symm ▸ Set.mem_univ x
      simp at hx⟩
    ext α
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
    obtain ⟨z, rfl⟩ := (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of M))
      ℝ ℝ).moduleCat_homologyπ_surjective 0 α
    have hzero :
        (PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of M)) ℝ ℝ).iCycles 0 z =
          0 := by
      apply Subtype.ext
      refine PaperLib.SSet.cochain_ext fun σ ↦ ?_
      exact hempty.elim (((TopCat.of M).toSSetObjEquiv (op ⦋0⦌) σ) (StdSimplex.single 0))
    have hz0 : z = 0 :=
      (ModuleCat.mono_iff_injective
        ((PaperLib.SSet.boundedCochainComplex (TopCat.toSSet.obj (TopCat.of M)) ℝ ℝ).iCycles 0)).1
        inferInstance (hzero.trans (map_zero _).symm)
    rw [hz0, map_zero, map_zero]
  | succ r =>
    have _ : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_chartedSpace M E
    refine boundedSingularCohomologyComparison_eq_zero_of_pathComponents fun x₀ ↦ ?_
    have _ : PathConnectedSpace (pathComponent x₀) := pathConnectedSpace_pathComponent x₀
    have _ : LocallyPathConnectedSpace (pathComponent x₀) :=
      (IsOpen.pathComponent x₀).locallyPathConnectedSpace
    have _ : TauCeti.SemilocallySimplyConnectedSpace (pathComponent x₀) :=
      semilocallySimplyConnectedSpace_pathComponent (E := E) x₀
    let W : Fin (r + 1) → Set (pathComponent x₀) := fun i ↦ Subtype.val ⁻¹' U i
    refine boundedSingularCohomologyComparison_eq_zero_of_pathConnected
      (⟨x₀, mem_pathComponent_self x₀⟩ : pathComponent x₀) W
      (fun i ↦ (hU_open i).preimage continuous_subtype_val)
      (fun i ↦ hasFoelnerSets_preimage_pathComponent x₀ (hU_am i)) ?_
    ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, W]
    have hy : y.1 ∈ ⋃ i, U i := hU_cov.symm ▸ Set.mem_univ y.1
    exact Set.mem_iUnion.1 hy

end PaperLib.BoundedCohomology
