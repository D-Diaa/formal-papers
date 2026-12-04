/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
public import PaperLib.GroupTheory.GroupHomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro

import Mathlib.Tactic.Abel

/-!
# Unconditional Linear Homology Stability for General Linear Groups

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17) and W. van der Kallen
(*Invent. Math.* **60** (1980), 269–295), this module proves **unconditional homological stability**
with integral coefficients for `GL_n(R)` over every commutative ring `R` satisfying Bass stable
range `Ring.HasStableRange 2 R` (in particular every Dedekind domain `R` and every ring of integers
`𝓞 F` of a number field `F`), under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`).

Applying inhomogeneous group-homology chains to the augmented `GL_N(R)`-equivariant split
unimodular frame complex `splitFrameChainComplex R N` yields a commuting first-quadrant bicomplex
`D_{p, q} = C_q(GL_N(R), splitFrameRep R N p)` whose rows are exact up to `2 * p + 1 ≤ N`
(`SplitFrameAcyclicity.ker_splitFrameBoundary_eq_range`) and whose vertical homology `E^1_{p, q}`
is identified by Shapiro's lemma (`TauCeti.groupHomology.indIso_inv`) and inner-conjugation
triviality (`groupHomology.map_eq_of_conj`) with `H_q(GL_{N - p}(R), ℤ)` and alternating-sum
differential `glHomologyStabilize` (even `p`) or `0` (odd `p`). A direct element-level staircase
induction on `q` establishes that both finite-rank stabilization `glHomologyStabilize ℤ n R ℤ q`
and colimit stabilization `glHomologyToStable ℤ n R ℤ q` are isomorphisms whenever `2 * q + 2 ≤ n`.

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.LinearHomologyStability`:
  `glHomologyStabilize`, `glHomologyStabilizeLe`, `glHomologyToStable`,
  `splitFrameShapiroIso`, `glHomologyStabilizeAddEquiv`, and `glHomologyToStableAddEquiv`, giving
  the exposed `GL_n(R)` homology stabilization tower, Shapiro identification
  `H_q(GL_{N - p}(R), ℤ) ≅ H_q(GL_N(R), splitFrameRep R N p)`, and explicit additive equivalences
  `H_q(GL_n(R), ℤ) ≃+ H_q(GL_{n + 1}(R), ℤ)` and `H_q(GL_n(R), ℤ) ≃+ H_q(GL(R), ℤ)` for
  `2 * q + 2 ≤ n`.

## Main results

* `splitFrameBoundaryRep_homologyMap_eq_zero_of_odd` and
  `splitFrameBoundaryRep_homologyMap_of_even`: computation of the `E^1`-differential on
  `H_q(GL_N(R), splitFrameRep R N p)`.
* `isIso_glHomologyStabilize_of_hasStableRange_two`: `IsIso (glHomologyStabilize ℤ n R ℤ q)` for
  all `2 * q + 2 ≤ n` over any commutative ring with `Ring.HasStableRange 2 R`.
* `isIso_glHomologyStabilizeLe_of_hasStableRange_two`: multi-step stability isomorphism for
  `2 * q + 2 ≤ n ≤ N`.
* `isIso_glHomologyToStable_of_step_isIso` and `isIso_glHomologyToStable_of_hasStableRange_two`:
  colimit stabilization isomorphism `IsIso (glHomologyToStable ℤ n R ℤ q)` for `2 * q + 2 ≤ n`.
* `isIso_glHomologyStabilize_dedekind`, `isIso_glHomologyToStable_dedekind`,
  `isIso_glHomologyStabilize_ringOfIntegers`, `isIso_glHomologyToStable_ringOfIntegers`:
  specializations to Dedekind domains and number-field rings of integers `𝓞 F`.
* `linearHomologyStability_ground_and_sharpness`: concrete ground and sharpness verification over
  `ℤ`, `ℚ`, `GaussianInt`, and `ZMod 2`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, AMS (2013).
-/

public noncomputable section

open CategoryTheory Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability
  (trivialGLRep trivialStableGLRep hasStableRange_two_of_isDedekindDomain
    hasStableRange_two_of_isDedekindRing)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame splitFrameAct splitFrameAct_one)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
  (splitFrameFace splitFrameBoundary splitFrameChainAct splitFrameChainAct_single
    splitFrameBoundary_comp_boundary tailStdSplitFrame tailStabilizerSubgroup
    tailStabilizerMulEquiv coe_tailStabilizerMulEquiv_symm facePermMatrix
    splitFrameAct_facePermMatrix facePermMatrix_comm_glStabilizeLe splitFrameRep
    splitFrameFaceRep splitFrameBoundaryRep splitFrameBoundaryRep_eq_sum_faceRep
    splitFrameRepIsoInd splitFrameRepIsoInd_hom_mk)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
  (splitFrameBoundary_surjective_zero ker_splitFrameBoundary_eq_range)
open scoped BigOperators NumberField TensorProduct commutatorElement

namespace PaperLib.Algebra.KTheory.HomologicalStability.LinearHomologyStability

universe u

/-! ### 1. Stabilization Maps, Shapiro Identification, and `E^1`-Differential Computation -/

/-- Step group-homology stabilization `H_m(GL_n(R), A) ⟶ H_m(GL_{n + 1}(R), A)` induced by
`TauCeti.stabilizeGL R (Nat.le_succ n)` (`\label{thm:hs-lhs-step-stab}`). -/
@[expose] def glHomologyStabilize (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialGLRep k (n + 1) R A) m :=
  groupHomology.map (TauCeti.stabilizeGL R (Nat.le_succ n))
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      trivialGLRep k n R A ⟶
        Rep.res (TauCeti.stabilizeGL R (Nat.le_succ n)) (trivialGLRep k (n + 1) R A)) m

/-- Multi-step group-homology stabilization `H_m(GL_n(R), A) ⟶ H_m(GL_N(R), A)` for `n ≤ N`
(`\label{thm:hs-lhs-step-stab}`). -/
@[expose] def glHomologyStabilizeLe (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialGLRep k N R A) m :=
  groupHomology.map (TauCeti.stabilizeGL R h)
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      trivialGLRep k n R A ⟶ Rep.res (TauCeti.stabilizeGL R h) (trivialGLRep k N R A)) m

/-- Colimit group-homology stabilization `H_m(GL_n(R), A) ⟶ H_m(GL(R), A)` induced by
`TauCeti.StableGeneralLinearGroup.of R n` (`\label{thm:hs-lhs-colimit}`). -/
@[expose] def glHomologyToStable (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialStableGLRep k R A) m :=
  groupHomology.map (TauCeti.StableGeneralLinearGroup.of R n)
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      trivialGLRep k n R A ⟶
        Rep.res (TauCeti.StableGeneralLinearGroup.of R n) (trivialStableGLRep k R A)) m

private theorem glHomologyStabilizeLe_refl (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    glHomologyStabilizeLe k (le_refl n) R A m = 𝟙 _ :=
  (groupHomology.map_congr (TauCeti.stabilizeGL_refl n) rfl m).trans (groupHomology.map_id m)

private theorem glHomologyStabilizeLe_trans (k : Type u) [CommRing k] {n N L : ℕ} (h₁ : n ≤ N)
    (h₂ : N ≤ L) (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    glHomologyStabilizeLe k h₁ R A m ≫ glHomologyStabilizeLe k h₂ R A m =
      glHomologyStabilizeLe k (h₁.trans h₂) R A m := by
  dsimp only [glHomologyStabilizeLe]
  rw [← groupHomology.map_comp]
  have hcomp : (TauCeti.stabilizeGL R h₂).comp (TauCeti.stabilizeGL R h₁) =
      TauCeti.stabilizeGL R (h₁.trans h₂) :=
    MonoidHom.ext fun g ↦ TauCeti.stabilizeGL_stabilizeGL h₁ h₂ g
  exact groupHomology.map_congr hcomp rfl m

private theorem isIso_glHomologyStabilize_zero (k : Type u) [CommRing k] (n : ℕ) (R : Type u)
    [Ring R] (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (glHomologyStabilize k n R A 0) := by
  have hsq : (groupHomology.H0IsoOfIsTrivial (trivialGLRep k n R A)).inv ≫
      glHomologyStabilize k n R A 0 =
      (groupHomology.H0IsoOfIsTrivial (trivialGLRep k (n + 1) R A)).inv := by
    rw [groupHomology.H0IsoOfIsTrivial_inv_eq_π, groupHomology.H0IsoOfIsTrivial_inv_eq_π,
      glHomologyStabilize, groupHomology.H0π_comp_map]
    ext
    rfl
  have heq : glHomologyStabilize k n R A 0 =
      (groupHomology.H0IsoOfIsTrivial (trivialGLRep k n R A)).hom ≫
        (groupHomology.H0IsoOfIsTrivial (trivialGLRep k (n + 1) R A)).inv := by
    rw [← cancel_epi (groupHomology.H0IsoOfIsTrivial (trivialGLRep k n R A)).inv,
      Iso.inv_hom_id_assoc, hsq]
  rw [heq]
  infer_instance

private theorem isIso_glHomologyStabilizeLe_of_step_isIso {k : Type u} [CommRing k] {R : Type u}
    [Ring R] {A : Type u} [AddCommGroup A] [Module k A] {n N m : ℕ}
    (hstep : ∀ r : ℕ, n ≤ r → IsIso (glHomologyStabilize k r R A m)) (h : n ≤ N) :
    IsIso (glHomologyStabilizeLe k h R A m) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d with
  | zero =>
    change IsIso (glHomologyStabilizeLe k (le_refl n) R A m)
    rw [glHomologyStabilizeLe_refl]
    infer_instance
  | succ d ih =>
    have hle : n ≤ n + d := Nat.le_add_right n d
    have hcomp : glHomologyStabilizeLe k (Nat.le_add_right n (d + 1)) R A m =
        glHomologyStabilizeLe k hle R A m ≫ glHomologyStabilize k (n + d) R A m :=
      (glHomologyStabilizeLe_trans k hle (Nat.le_succ (n + d)) R A m).symm
    have : IsIso (glHomologyStabilizeLe k hle R A m) := ih hle
    have : IsIso (glHomologyStabilize k (n + d) R A m) := hstep (n + d) hle
    rw [hcomp]
    infer_instance

/-- Canonical `GL_{N-p}(R)`-equivariant unit morphism sending `c : ℤ` to the single chain on
`tailStdSplitFrame p N R` (`\label{def:hs-lhs-shapiro}`). -/
@[expose] def tailStdUnitHom (R : Type) [CommRing R] (N p : ℕ) (hpN : p ≤ N) :
    trivialGLRep ℤ (N - p) R ℤ ⟶
      Rep.res (TauCeti.stabilizeGL R (Nat.sub_le N p)) (splitFrameRep R N p) :=
  Rep.ofHom
    ⟨Finsupp.lsingle (tailStdSplitFrame p N R hpN), fun h ↦ by
      refine LinearMap.ext fun c ↦ ?_
      change Finsupp.single (tailStdSplitFrame p N R hpN) c =
        splitFrameChainAct p N (TauCeti.stabilizeGL R (Nat.sub_le N p) h)
          (Finsupp.single (tailStdSplitFrame p N R hpN) c)
      rw [splitFrameChainAct_single]
      have hmem : TauCeti.stabilizeGL R (Nat.sub_le N p) h ∈ tailStabilizerSubgroup p N R hpN := by
        rw [← coe_tailStabilizerMulEquiv_symm hpN h]
        exact ((tailStabilizerMulEquiv p N R hpN).symm h).2
      exact congrArg (fun u ↦ Finsupp.single u c) hmem.symm⟩

/-- Evaluation of `tailStdUnitHom` on `c : ℤ` (`\label{def:hs-lhs-shapiro}`). -/
@[scoped simp]
theorem tailStdUnitHom_apply (R : Type) [CommRing R] (N p : ℕ) (hpN : p ≤ N) (c : ℤ) :
    (tailStdUnitHom R N p hpN).hom c = Finsupp.single (tailStdSplitFrame p N R hpN) c :=
  rfl

private def mulEquivHomologyIso {G H : Type} [Group G] [Group H] (e : G ≃* H) (q : ℕ) :
    groupHomology (Rep.trivial ℤ G ℤ) q ≅ groupHomology (Rep.trivial ℤ H ℤ) q where
  hom := groupHomology.map e.toMonoidHom
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial ℤ G ℤ ⟶ Rep.res e.toMonoidHom (Rep.trivial ℤ H ℤ)) q
  inv := groupHomology.map e.symm.toMonoidHom
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial ℤ H ℤ ⟶ Rep.res e.symm.toMonoidHom (Rep.trivial ℤ G ℤ)) q
  hom_inv_id := by
    rw [← groupHomology.map_comp]
    have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext fun g ↦ e.symm_apply_apply g
    exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
  inv_hom_id := by
    rw [← groupHomology.map_comp]
    have hcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H :=
      MonoidHom.ext fun h ↦ e.apply_symm_apply h
    exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)

private def repIsoHomologyIso {G : Type} [Group G] {A B : Rep ℤ G} (e : A ≅ B) (q : ℕ) :
    groupHomology A q ≅ groupHomology B q where
  hom := groupHomology.map (MonoidHom.id G) (B := B) e.hom q
  inv := groupHomology.map (MonoidHom.id G) (B := A) e.inv q
  hom_inv_id := by
    rw [← groupHomology.map_comp]
    refine (groupHomology.map_congr rfl ?_ q).trans (groupHomology.map_id q)
    exact congrArg (fun f : A ⟶ A ↦ f.hom.toLinearMap) e.hom_inv_id
  inv_hom_id := by
    rw [← groupHomology.map_comp]
    refine (groupHomology.map_congr rfl ?_ q).trans (groupHomology.map_id q)
    exact congrArg (fun f : B ⟶ B ↦ f.hom.toLinearMap) e.inv_hom_id

/-- **Shapiro Identification for Split-Frame Chains**: for any commutative ring `R` with
`Ring.HasStableRange 2 R` and `p = 0 ∨ p + 2 ≤ N`, the vertical homology
`H_q(GL_N(R), splitFrameRep R N p)` is canonically isomorphic to `H_q(GL_{N - p}(R), ℤ)`
(`\label{def:hs-lhs-shapiro}`). -/
def splitFrameShapiroIso (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    (N p q : ℕ) (hp : p = 0 ∨ p + 2 ≤ N) :
    groupHomology (trivialGLRep ℤ (N - p) R ℤ) q ≅ groupHomology (splitFrameRep R N p) q :=
  (mulEquivHomologyIso (tailStabilizerMulEquiv p N R (by omega)).symm q).trans <|
    (groupHomology.indIso (tailStabilizerSubgroup p N R (by omega))
      (Rep.trivial ℤ (tailStabilizerSubgroup p N R (by omega)) ℤ) q).symm.trans <|
      repIsoHomologyIso (splitFrameRepIsoInd R hp) q

/-- Explicit `groupHomology.map` description of `(splitFrameShapiroIso R N p q hp).hom` via
`TauCeti.stabilizeGL` and `tailStdUnitHom` (`\label{thm:hs-lhs-shapiro-hom}`). -/
theorem splitFrameShapiroIso_hom (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    (N p q : ℕ) (hp : p = 0 ∨ p + 2 ≤ N) :
    (splitFrameShapiroIso R N p q hp).hom =
      groupHomology.map (TauCeti.stabilizeGL R (Nat.sub_le N p))
        (tailStdUnitHom R N p (by omega)) q := by
  dsimp only [splitFrameShapiroIso, Iso.trans_hom, Iso.symm_hom, mulEquivHomologyIso,
    repIsoHomologyIso]
  rw [TauCeti.groupHomology.indIso_inv.{0}, ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ q
  · exact MonoidHom.ext fun h ↦ coe_tailStabilizerMulEquiv_symm (by omega) h
  · refine LinearMap.ext fun c ↦ ?_
    let H := tailStabilizerSubgroup p N R (by omega)
    have hunit : ((Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).unit.app
        (Rep.trivial ℤ H ℤ)).hom c =
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c := rfl
    change (splitFrameRepIsoInd R hp).hom.hom
        (((Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).unit.app (Rep.trivial ℤ H ℤ)).hom c) =
      Finsupp.single (tailStdSplitFrame p N R (by omega)) c
    rw [hunit, splitFrameRepIsoInd_hom_mk, inv_one, splitFrameAct_one]

private theorem groupHomology_map_id_zsmul {G : Type} [Group G] {A B : Rep ℤ G}
    (c : ℤ) (f : A ⟶ B) (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (c • f) q =
      c • groupHomology.map (MonoidHom.id G) (B := B) f q :=
  (groupHomology.chainsFunctor ℤ G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q).map_zsmul

private theorem groupHomology_map_id_sum {G : Type} [Group G] {A B : Rep ℤ G} {ι : Type}
    (s : Finset ι) (f : ι → (A ⟶ B)) (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (∑ i ∈ s, f i) q =
      ∑ i ∈ s, groupHomology.map (MonoidHom.id G) (B := B) (f i) q :=
  ((groupHomology.chainsFunctor ℤ G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q).map_sum f s)

private theorem sum_neg_one_pow_fin (p : ℕ) :
    (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even p then 1 else 0 := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin (k + 1), (-1 : ℤ) ^ ((i.castSucc : Fin (k + 2)) : ℕ))
      = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) from rfl, ih, Fin.val_last]
    rcases Nat.even_or_odd k with hk | hodd
    · have hnot : ¬ Even (k + 1) := by
        obtain ⟨m, hm⟩ := hk
        rintro ⟨n, hn⟩
        omega
      simp only [hk, hnot, ↓reduceIte, hk.neg_one_pow, pow_succ]
      ring
    · have hev : Even (k + 1) := hodd.add_one
      simp only [Nat.not_even_iff_odd.mpr hodd, hev, ↓reduceIte, hev.neg_one_pow]
      ring

private theorem splitFrameFaceRep_homologyMap (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {N p : ℕ} (hpN : p + 3 ≤ N) (q : ℕ) (i : Fin (p + 1)) :
    (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (GL (Fin N) R)) (splitFrameFaceRep R N p i) q =
      glHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
        (splitFrameShapiroIso R N p q (Or.inr (by omega))).hom := by
  rw [splitFrameShapiroIso_hom, splitFrameShapiroIso_hom]
  change groupHomology.map (TauCeti.stabilizeGL R (Nat.sub_le N (p + 1)))
        (tailStdUnitHom R N (p + 1) (by omega)) q ≫
      groupHomology.map (MonoidHom.id (GL (Fin N) R)) (splitFrameFaceRep R N p i) q =
    groupHomology.map (TauCeti.stabilizeGL R (by omega : N - (p + 1) ≤ N - p))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
          trivialGLRep ℤ (N - (p + 1)) R ℤ ⟶
            Rep.res (TauCeti.stabilizeGL R (by omega : N - (p + 1) ≤ N - p))
              (trivialGLRep ℤ (N - p) R ℤ)) q ≫
      groupHomology.map (TauCeti.stabilizeGL R (Nat.sub_le N p))
        (tailStdUnitHom R N p (by omega)) q
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  let γ : GL (Fin N) R := facePermMatrix R (by omega : p + 1 ≤ N) i
  refine groupHomology.map_eq_of_conj γ (fun h ↦ ?_) (fun c ↦ ?_) q
  · change TauCeti.stabilizeGL R (Nat.sub_le N (p + 1)) h =
      γ * TauCeti.stabilizeGL R (Nat.sub_le N p)
        (TauCeti.stabilizeGL R (by omega : N - (p + 1) ≤ N - p) h) * γ⁻¹
    have hcomp : TauCeti.stabilizeGL R (Nat.sub_le N p)
        (TauCeti.stabilizeGL R (by omega : N - (p + 1) ≤ N - p) h) =
        TauCeti.stabilizeGL R (Nat.sub_le N (p + 1)) h :=
      TauCeti.stabilizeGL_stabilizeGL (by omega : N - (p + 1) ≤ N - p) (Nat.sub_le N p) h
    rw [hcomp, facePermMatrix_comm_glStabilizeLe R (by omega) i h, mul_assoc, mul_inv_cancel,
      mul_one]
  · change Finsupp.lmapDomain ℤ ℤ (splitFrameFace i)
        (Finsupp.single (tailStdSplitFrame (p + 1) N R (by omega)) c) =
      splitFrameChainAct p N γ (Finsupp.single (tailStdSplitFrame p N R (by omega)) c)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, splitFrameChainAct_single,
      splitFrameAct_facePermMatrix R (by omega) i]

private theorem splitFrameFaceRep_homologyMap_zero (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {N : ℕ} (hN : 3 ≤ N) (q : ℕ) :
    (splitFrameShapiroIso R N 1 q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (GL (Fin N) R)) (splitFrameFaceRep R N 0 0) q =
      glHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ q ≫
        (splitFrameShapiroIso R N 0 q (Or.inl rfl)).hom := by
  rw [splitFrameShapiroIso_hom, splitFrameShapiroIso_hom]
  change groupHomology.map (TauCeti.stabilizeGL R (Nat.sub_le N 1))
        (tailStdUnitHom R N 1 (by omega)) q ≫
      groupHomology.map (MonoidHom.id (GL (Fin N) R)) (splitFrameFaceRep R N 0 0) q =
    groupHomology.map (TauCeti.stabilizeGL R (by omega : N - 1 ≤ N - 0))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
          trivialGLRep ℤ (N - 1) R ℤ ⟶
            Rep.res (TauCeti.stabilizeGL R (by omega : N - 1 ≤ N - 0))
              (trivialGLRep ℤ (N - 0) R ℤ)) q ≫
      groupHomology.map (TauCeti.stabilizeGL R (Nat.sub_le N 0))
        (tailStdUnitHom R N 0 (by omega)) q
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ q
  · exact (MonoidHom.ext
      (TauCeti.stabilizeGL_stabilizeGL (by omega : N - 1 ≤ N - 0) (Nat.sub_le N 0))).symm
  · refine LinearMap.ext fun c ↦ ?_
    change Finsupp.lmapDomain ℤ ℤ (splitFrameFace 0)
        (Finsupp.single (tailStdSplitFrame 1 N R (by omega)) c) =
      Finsupp.single (tailStdSplitFrame 0 N R (by omega)) c
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    ext a
    · exact Fin.elim0 a
    · exact Fin.elim0 a

/-- **Degree-Zero `E^1`-Differential**: for `3 ≤ N`, under `splitFrameShapiroIso`, the map
`d^1_{0, q}` induced by `splitFrameBoundaryRep R N 0` coincides with
`glHomologyStabilizeLe (N - 1 ≤ N)` (`\label{thm:hs-lhs-d1}`). -/
theorem splitFrameBoundaryRep_homologyMap_zero (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {N : ℕ} (hN : 3 ≤ N) (q : ℕ) :
    (splitFrameShapiroIso R N 1 q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (GL (Fin N) R)) (splitFrameBoundaryRep R N 0) q =
      glHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ q ≫
        (splitFrameShapiroIso R N 0 q (Or.inl rfl)).hom := by
  rw [splitFrameBoundaryRep_eq_sum_faceRep, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact splitFrameFaceRep_homologyMap_zero R hN q

/-- **Odd `E^1`-Differential Vanishing**: for odd `p` with `p + 3 ≤ N`, the induced map
`d^1_{p, q} = H_q(GL_N(R), ∂_p)` vanishes identically (`\label{thm:hs-lhs-d1}`). -/
theorem splitFrameBoundaryRep_homologyMap_eq_zero_of_odd (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : p + 3 ≤ N) (hodd : Odd p) (q : ℕ) :
    groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
      (splitFrameBoundaryRep R N p) q = 0 := by
  have hcomp : (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
      groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
        (splitFrameBoundaryRep R N p) q = 0 := by
    rw [splitFrameBoundaryRep_eq_sum_faceRep, groupHomology_map_id_sum, Preadditive.comp_sum]
    have hterm : ∀ i : Fin (p + 1),
        (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
          groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
            ((-1 : ℤ) ^ (i : ℕ) • splitFrameFaceRep R N p i) q =
          (-1 : ℤ) ^ (i : ℕ) •
            (glHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
              (splitFrameShapiroIso R N p q (Or.inr (by omega))).hom) := fun i ↦ by
      rw [groupHomology_map_id_zsmul, Preadditive.comp_zsmul,
        splitFrameFaceRep_homologyMap R hpN q i]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, sum_neg_one_pow_fin]
    simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, zero_smul]
  rw [← Category.id_comp (groupHomology.map _ (B := splitFrameRep R N p) _ _),
    ← (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).inv_hom_id,
    Category.assoc, hcomp, Limits.comp_zero]

/-- **Even `E^1`-Differential Identification**: for even `p` with `p + 3 ≤ N`, under
`splitFrameShapiroIso`, the map `d^1_{p, q} = H_q(GL_N(R), ∂_p)` coincides with
`glHomologyStabilizeLe (N - (p + 1) ≤ N - p)` (`\label{thm:hs-lhs-d1}`). -/
theorem splitFrameBoundaryRep_homologyMap_of_even (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : p + 3 ≤ N) (heven : Even p) (q : ℕ) :
    (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
          (splitFrameBoundaryRep R N p) q =
      glHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
        (splitFrameShapiroIso R N p q (by
          rcases Nat.eq_zero_or_pos p with rfl | _
          · exact Or.inl rfl
          · exact Or.inr (by omega))).hom := by
  rcases Nat.eq_zero_or_pos p with rfl | _
  · exact splitFrameBoundaryRep_homologyMap_zero R (by omega) q
  · rw [splitFrameBoundaryRep_eq_sum_faceRep, groupHomology_map_id_sum, Preadditive.comp_sum]
    have hterm : ∀ i : Fin (p + 1),
        (splitFrameShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
          groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
            ((-1 : ℤ) ^ (i : ℕ) • splitFrameFaceRep R N p i) q =
          (-1 : ℤ) ^ (i : ℕ) •
            (glHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
              (splitFrameShapiroIso R N p q (Or.inr (by omega))).hom) := fun i ↦ by
      rw [groupHomology_map_id_zsmul, Preadditive.comp_zsmul,
        splitFrameFaceRep_homologyMap R hpN q i]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, sum_neg_one_pow_fin]
    simp only [heven, ↓reduceIte, one_smul]

/-! ### 2. Horizontal Exactness and First-Quadrant Staircase Chase -/

private theorem mapRange_surjective {α M M' : Type} [AddCommGroup M] [AddCommGroup M']
    {f : M →ₗ[ℤ] M'} (hf : Function.Surjective f) :
    Function.Surjective (Finsupp.mapRange.linearMap (α := α) (R := ℤ) f) := by
  classical
  intro x
  choose s hs using hf
  refine ⟨∑ a ∈ x.support, Finsupp.single a (s (x a)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hs]

private theorem mapRange_exact {α L M M' : Type} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup M'] {g : L →ₗ[ℤ] M} {f : M →ₗ[ℤ] M'}
    (hex : LinearMap.ker f = LinearMap.range g) {x : α →₀ M}
    (hx : Finsupp.mapRange.linearMap (α := α) (R := ℤ) f x = 0) :
    ∃ y : α →₀ L, Finsupp.mapRange.linearMap (α := α) (R := ℤ) g y = x := by
  classical
  have hmem : ∀ a : α, x a ∈ LinearMap.range g := fun a ↦ by
    rw [← hex, LinearMap.mem_ker]
    have ha := DFunLike.congr_fun hx a
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.zero_apply] at ha
    exact ha
  choose s hs using hmem
  refine ⟨∑ a ∈ x.support, Finsupp.single a (s a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hs]

private theorem chainsMap_splitFrameBoundary_comp (R : Type) [CommRing R] (N p : ℕ) :
    groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N (p + 1))
        (splitFrameBoundaryRep R N (p + 1)) ≫
      groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
        (splitFrameBoundaryRep R N p) = 0 := by
  rw [← groupHomology.chainsMap_comp]
  have hzero : splitFrameBoundaryRep R N (p + 1) ≫ splitFrameBoundaryRep R N p = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
    change splitFrameBoundary p N R (splitFrameBoundary (p + 1) N R (Finsupp.single u c)) = 0
    rw [← LinearMap.comp_apply, splitFrameBoundary_comp_boundary]
    rfl
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (Finsupp.lhom_ext fun g u ↦ ?_)
  change ((groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
      (splitFrameBoundaryRep R N (p + 1) ≫ splitFrameBoundaryRep R N p)).f q).hom
        (Finsupp.single g u) = 0
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single]
  have h0 : (splitFrameBoundaryRep R N (p + 1) ≫ splitFrameBoundaryRep R N p).hom.toLinearMap u =
      0 := by
    rw [hzero]
    rfl
  change Finsupp.single g
      ((splitFrameBoundaryRep R N (p + 1) ≫ splitFrameBoundaryRep R N p).hom.toLinearMap u) = 0
  rw [h0, Finsupp.single_zero]

private theorem chainsMap_splitFrameBoundary_zero_surjective (R : Type) [CommRing R] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    Function.Surjective
      ((groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N 0)
        (splitFrameBoundaryRep R N 0)).f q) := by
  intro x
  have hsurj := mapRange_surjective (α := Fin q → GL (Fin N) R)
    (splitFrameBoundary_surjective_zero R hN)
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨y, ?_⟩
  change ((groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N 0)
    (splitFrameBoundaryRep R N 0)).f q).hom y = x
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  exact hy

private theorem chainsMap_splitFrameBoundary_exact (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : 2 * p + 3 ≤ N) (q : ℕ)
    (x : (groupHomology.inhomogeneousChains (splitFrameRep R N (p + 1))).X q)
    (hx : (groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
        (splitFrameBoundaryRep R N p)).f q x = 0) :
    ∃ y : (groupHomology.inhomogeneousChains (splitFrameRep R N (p + 2))).X q,
      (groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N (p + 1))
        (splitFrameBoundaryRep R N (p + 1))).f q y = x := by
  have hx' : Finsupp.mapRange.linearMap (α := Fin q → GL (Fin N) R) (R := ℤ)
      (splitFrameBoundary p N R) x = 0 := by
    change ((groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
      (splitFrameBoundaryRep R N p)).f q).hom x = 0 at hx
    rw [groupHomology.chainsMap_id_f_hom_eq_mapRange] at hx
    exact hx
  obtain ⟨y, hy⟩ := mapRange_exact (ker_splitFrameBoundary_eq_range R hpN) hx'
  refine ⟨y, ?_⟩
  change ((groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N (p + 1))
    (splitFrameBoundaryRep R N (p + 1))).f q).hom y = x
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  exact hy

private theorem homologyMap_moduleCatCyclesMk {K L : ChainComplex (ModuleCat ℤ) ℕ} (φ : K ⟶ L)
    (r : ℕ) (x : K.X r) (hx : K.d r ((ComplexShape.down ℕ).next r) x = 0) :
    HomologicalComplex.homologyMap φ r
        (K.homologyπ r (K.moduleCatCyclesMk x ((ComplexShape.down ℕ).next r) rfl hx)) =
      L.homologyπ r (L.moduleCatCyclesMk (φ.f r x) ((ComplexShape.down ℕ).next r) rfl
        (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero φ r _ x hx)) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply L.moduleCat_iCycles_injective r
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]

private theorem homologyπ_moduleCatCyclesMk_d_eq_zero (K : ChainComplex (ModuleCat ℤ) ℕ)
    (r : ℕ) (a : K.X (r + 1)) :
    K.homologyπ r (K.moduleCatCyclesMk (K.d (r + 1) r a) ((ComplexShape.down ℕ).next r) rfl
      (K.d_comp_d_apply (r + 1) r _ a)) = 0 := by
  rw [K.moduleCat_homologyπ_eq_zero_iff (m := r + 1) (by simp)]
  refine ⟨a, ?_⟩
  apply K.moduleCat_iCycles_injective r
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]

private theorem staircase_kill {K : ℕ → ChainComplex (ModuleCat ℤ) ℕ}
    (hMap : ∀ p, K (p + 1) ⟶ K p)
    (hcomp : ∀ p, hMap (p + 1) ≫ hMap p = 0) :
    ∀ (r k : ℕ) (w : (K (k + 1)).X r),
      (∃ a : (K (k + 1)).X (r + 1), (K (k + 1)).d (r + 1) r a = w) →
      (hMap k).f r w = 0 →
      (∀ j ≤ r, ∀ u : (K (k + j + 1)).X (r - j),
        (hMap (k + j)).f (r - j) u = 0 → ∃ v, (hMap (k + j + 1)).f (r - j) v = u) →
      (∀ j ≤ r, ∀ c : (K (k + j + 2)).homology (r - j),
        HomologicalComplex.homologyMap (hMap (k + j + 1)) (r - j) c = 0 →
          ∃ c' : (K (k + j + 3)).homology (r - j),
            HomologicalComplex.homologyMap (hMap (k + j + 2)) (r - j) c' = c) →
      ∃ y : (K (k + 1)).X (r + 1), (K (k + 1)).d (r + 1) r y = w ∧ (hMap k).f (r + 1) y = 0 := by
  intro r
  induction r with
  | zero =>
    intro k w ⟨a, ha⟩ hwh hHex hE1
    obtain ⟨u, hu⟩ := hHex 0 le_rfl w hwh
    have hu_cyc : (K (k + 2)).d 0 ((ComplexShape.down ℕ).next 0) u = 0 := by
      rw [(K (k + 2)).shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
      rfl
    let c : (K (k + 2)).homology 0 :=
      (K (k + 2)).homologyπ 0 ((K (k + 2)).moduleCatCyclesMk u _ rfl hu_cyc)
    have hc0 : HomologicalComplex.homologyMap (hMap (k + 1)) 0 c = 0 := by
      dsimp only [c]
      rw [homologyMap_moduleCatCyclesMk]
      have hsame : (K (k + 1)).moduleCatCyclesMk ((hMap (k + 1)).f 0 u) _ rfl
          (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hu_cyc) =
        (K (k + 1)).moduleCatCyclesMk ((K (k + 1)).d 1 0 a) _ rfl
          ((K (k + 1)).d_comp_d_apply 1 0 _ a) := by
        apply (K (k + 1)).moduleCat_iCycles_injective 0
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
          HomologicalComplex.iCycles_moduleCatCyclesMk, hu, ha]
      rw [hsame]
      exact homologyπ_moduleCatCyclesMk_d_eq_zero (K (k + 1)) 0 a
    obtain ⟨c', hc'⟩ := hE1 0 le_rfl c hc0
    obtain ⟨z', rfl⟩ := (K (k + 3)).moduleCat_homologyπ_surjective 0 c'
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc'
    obtain ⟨z, hz⟩ := ((K (k + 2)).moduleCat_homologyπ_eq_iff (m := 1) (by simp) _ _).mp hc'.symm
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hz
    refine ⟨(hMap (k + 1)).f 1 z, ?_, ?_⟩
    · change (K (k + 1)).d 1 0 ((hMap (k + 1)).f 1 z) = w
      rw [HomologicalComplex.Hom.comm_apply, hz, map_sub, hu]
      have h0 : (hMap (k + 1)).f 0 ((hMap (k + 2)).f 0 ((K (k + 3)).iCycles 0 z')) = 0 := by
        have hcomp_f : ((hMap (k + 2)).f 0 ≫ (hMap (k + 1)).f 0) = 0 := by
          rw [← HomologicalComplex.comp_f, hcomp (k + 1)]
          rfl
        rw [← ModuleCat.comp_apply, hcomp_f]
        rfl
      rw [h0, sub_zero]
    · have hcomp_f : ((hMap (k + 1)).f 1 ≫ (hMap k).f 1) = 0 := by
        rw [← HomologicalComplex.comp_f, hcomp k]
        rfl
      rw [← ModuleCat.comp_apply, hcomp_f]
      rfl
  | succ s ih =>
    intro k w ⟨a, ha⟩ hwh hHex hE1
    obtain ⟨u, hu⟩ := hHex 0 (Nat.zero_le _) w hwh
    dsimp only [Nat.add_zero, Nat.sub_zero] at u hu
    let w' : (K (k + 2)).X s := (K (k + 2)).d (s + 1) s u
    have hw'_h : (hMap (k + 1)).f s w' = 0 := by
      dsimp only [w']
      rw [← HomologicalComplex.Hom.comm_apply, hu, ← ha,
        HomologicalComplex.d_comp_d_apply]
    obtain ⟨y', hy'_v, hy'_h⟩ := ih (k + 1) w' ⟨u, rfl⟩ hw'_h
      (fun j hj ↦ by
        have hstep := hHex (j + 1) (by omega)
        have heq1 : k + (j + 1) = k + 1 + j := by omega
        have heq2 : s + 1 - (j + 1) = s - j := by omega
        rw [heq1, heq2] at hstep
        exact hstep)
      (fun j hj ↦ by
        have hstep := hE1 (j + 1) (by omega)
        have heq1 : k + (j + 1) = k + 1 + j := by omega
        have heq2 : s + 1 - (j + 1) = s - j := by omega
        rw [heq1, heq2] at hstep
        exact hstep)
    let u' : (K (k + 2)).X (s + 1) := u - y'
    have hu'_h : (hMap (k + 1)).f (s + 1) u' = w := by
      dsimp only [u']
      rw [map_sub, hu, hy'_h, sub_zero]
    have hu'_cyc : (K (k + 2)).d (s + 1) ((ComplexShape.down ℕ).next (s + 1)) u' = 0 := by
      have hnext : (ComplexShape.down ℕ).next (s + 1) = s := by simp
      rw [hnext]
      dsimp only [u']
      rw [map_sub, hy'_v]
      exact sub_self w'
    let c : (K (k + 2)).homology (s + 1) :=
      (K (k + 2)).homologyπ (s + 1) ((K (k + 2)).moduleCatCyclesMk u' _ rfl hu'_cyc)
    have hc0 : HomologicalComplex.homologyMap (hMap (k + 1)) (s + 1) c = 0 := by
      dsimp only [c]
      rw [homologyMap_moduleCatCyclesMk]
      have hsame : (K (k + 1)).moduleCatCyclesMk ((hMap (k + 1)).f (s + 1) u') _ rfl
          (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hu'_cyc) =
        (K (k + 1)).moduleCatCyclesMk ((K (k + 1)).d (s + 2) (s + 1) a) _ rfl
          ((K (k + 1)).d_comp_d_apply (s + 2) (s + 1) _ a) := by
        apply (K (k + 1)).moduleCat_iCycles_injective (s + 1)
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
          HomologicalComplex.iCycles_moduleCatCyclesMk, hu'_h, ha]
      rw [hsame]
      exact homologyπ_moduleCatCyclesMk_d_eq_zero (K (k + 1)) (s + 1) a
    obtain ⟨c', hc'⟩ := hE1 0 (Nat.zero_le _) c hc0
    dsimp only [Nat.add_zero, Nat.sub_zero] at c' hc'
    obtain ⟨z', rfl⟩ := (K (k + 3)).moduleCat_homologyπ_surjective (s + 1) c'
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc'
    obtain ⟨z, hz⟩ :=
      ((K (k + 2)).moduleCat_homologyπ_eq_iff (m := s + 2) (by simp) _ _).mp hc'.symm
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hz
    refine ⟨(hMap (k + 1)).f (s + 2) z, ?_, ?_⟩
    · change (K (k + 1)).d (s + 2) (s + 1) ((hMap (k + 1)).f (s + 2) z) = w
      rw [HomologicalComplex.Hom.comm_apply, hz, map_sub, hu'_h]
      have h0 : (hMap (k + 1)).f (s + 1)
          ((hMap (k + 2)).f (s + 1) ((K (k + 3)).iCycles (s + 1) z')) = 0 := by
        have hcomp_f : ((hMap (k + 2)).f (s + 1) ≫ (hMap (k + 1)).f (s + 1)) = 0 := by
          rw [← HomologicalComplex.comp_f, hcomp (k + 1)]
          rfl
        rw [← ModuleCat.comp_apply, hcomp_f]
        rfl
      rw [h0, sub_zero]
    · have hcomp_f : ((hMap (k + 1)).f (s + 2) ≫ (hMap k).f (s + 2)) = 0 := by
        rw [← HomologicalComplex.comp_f, hcomp k]
        rfl
      rw [← ModuleCat.comp_apply, hcomp_f]
      rfl

/-! ### 3. Unconditional Linear Homology Stability (`2 * q + 2 ≤ n`) -/

private theorem bijective_glHomologyStabilizeLe_of_step {R : Type} [CommRing R] {m m' q : ℕ}
    (hm : m' = m + 1) (h : Function.Bijective (glHomologyStabilize ℤ m R ℤ q)) :
    Function.Bijective (glHomologyStabilizeLe ℤ (by omega : m ≤ m') R ℤ q) := by
  subst hm
  exact h

private theorem bijective_of_iso_square {X Y X' Y' : ModuleCat ℤ} (eX : X ≅ X') (eY : Y ≅ Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hsq : eX.hom ≫ g = f ≫ eY.hom) :
    Function.Bijective f ↔ Function.Bijective g := by
  have heX : Function.Bijective eX.hom :=
    ⟨(ModuleCat.mono_iff_injective eX.hom).mp inferInstance,
      (ModuleCat.epi_iff_surjective eX.hom).mp inferInstance⟩
  have heY : Function.Bijective eY.hom :=
    ⟨(ModuleCat.mono_iff_injective eY.hom).mp inferInstance,
      (ModuleCat.epi_iff_surjective eY.hom).mp inferInstance⟩
  have hfn : (g ∘ eX.hom) = (eY.hom ∘ f) := by
    funext x
    exact ConcreteCategory.congr_hom hsq x
  constructor
  · intro hf
    have hcomp : Function.Bijective (g ∘ eX.hom) := hfn ▸ heY.comp hf
    exact ⟨fun a b hab ↦ by
        obtain ⟨a', rfl⟩ := heX.2 a
        obtain ⟨b', rfl⟩ := heX.2 b
        exact congrArg eX.hom (hcomp.1 hab),
      fun y ↦ by
        obtain ⟨x, hx⟩ := hcomp.2 y
        exact ⟨eX.hom x, hx⟩⟩
  · intro hg
    have hcomp : Function.Bijective (eY.hom ∘ f) := hfn ▸ hg.comp heX
    exact ⟨fun a b hab ↦ hcomp.1 (congrArg eY.hom hab),
      fun y ↦ by
        obtain ⟨x, hx⟩ := hcomp.2 (eY.hom y)
        exact ⟨x, heY.1 hx⟩⟩

private theorem e1_exact_of_ih (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {N q : ℕ}
    (hIH : ∀ r < q, ∀ m : ℕ, 2 * r + 2 ≤ m → Function.Bijective (glHomologyStabilize ℤ m R ℤ r))
    {m r : ℕ} (hrq : r < q) (_hm1 : 1 ≤ m)
    (hpN : if Even (m + 1) then m + 4 ≤ N else m + 3 ≤ N)
    (hrN : if Even (m + 1) then 2 * r + 2 ≤ N - (m + 2) else 2 * r + 2 ≤ N - (m + 1))
    (c : groupHomology (splitFrameRep R N (m + 1)) r)
    (hc : groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N m)
      (splitFrameBoundaryRep R N m) r c = 0) :
    ∃ c' : groupHomology (splitFrameRep R N (m + 2)) r,
      groupHomology.map (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N (m + 1))
        (splitFrameBoundaryRep R N (m + 1)) r c' = c := by
  rcases Nat.even_or_odd (m + 1) with hev | hodd
  · simp only [hev, ↓reduceIte] at hpN hrN
    have hbij_step := hIH r hrq (N - (m + 2)) hrN
    have hbij_le := bijective_glHomologyStabilizeLe_of_step (R := R) (m' := N - (m + 1))
      (by omega) hbij_step
    have hbij_d1 := (bijective_of_iso_square
      (splitFrameShapiroIso R N (m + 2) r (Or.inr (by omega)))
      (splitFrameShapiroIso R N (m + 1) r (Or.inr (by omega)))
      (splitFrameBoundaryRep_homologyMap_of_even R (p := m + 1) (by omega) hev r)).mp hbij_le
    exact hbij_d1.2 c
  · have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte] at hpN hrN
    have hm_even : Even m := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    have hbij_step := hIH r hrq (N - (m + 1)) hrN
    have hbij_le := bijective_glHomologyStabilizeLe_of_step (R := R) (m' := N - m)
      (by omega) hbij_step
    have hbij_d1 := (bijective_of_iso_square
      (splitFrameShapiroIso R N (m + 1) r (Or.inr (by omega)))
      (splitFrameShapiroIso R N m r (Or.inr (by omega)))
      (splitFrameBoundaryRep_homologyMap_of_even R (p := m) (by omega) hm_even r)).mp hbij_le
    have hc_eq0 : c = 0 := hbij_d1.1 (by
      simpa only [map_zero] using hc)
    exact ⟨0, by rw [map_zero, hc_eq0]⟩

/-- **Unconditional Finite-Rank Homological Stability (Bijective Form)**: over any commutative ring
`R` with `Ring.HasStableRange 2 R`, the step stabilization map
`glHomologyStabilize ℤ n R ℤ q : H_q(GL_n(R), ℤ) ⟶ H_q(GL_{n+1}(R), ℤ)` is bijective whenever
`2 * q + 2 ≤ n` (`\label{thm:hs-lhs-step-stab}`). -/
theorem glHomologyStabilize_bijective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (q : ℕ) :
    ∀ n : ℕ, 2 * q + 2 ≤ n → Function.Bijective (glHomologyStabilize ℤ n R ℤ q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro n hn
    cases q with
    | zero =>
      have : IsIso (glHomologyStabilize ℤ n R ℤ 0) :=
        isIso_glHomologyStabilize_zero ℤ n R ℤ
      exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
        (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
    | succ r =>
      let N : ℕ := n + 1
      let K : ℕ → ChainComplex (ModuleCat ℤ) ℕ := fun p ↦
        groupHomology.inhomogeneousChains (splitFrameRep R N p)
      let hMap : ∀ p, K (p + 1) ⟶ K p := fun p ↦
        groupHomology.chainsMap (MonoidHom.id (GL (Fin N) R)) (B := splitFrameRep R N p)
          (splitFrameBoundaryRep R N p)
      have hcomp : ∀ p, hMap (p + 1) ≫ hMap p = 0 := chainsMap_splitFrameBoundary_comp R N
      have hbij_step : Function.Bijective
          (glHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ (r + 1)) ↔
          Function.Bijective (glHomologyStabilize ℤ n R ℤ (r + 1)) :=
        Iff.rfl
      rw [← hbij_step, bijective_of_iso_square
        (splitFrameShapiroIso R N 1 (r + 1) (Or.inr (by omega)))
        (splitFrameShapiroIso R N 0 (r + 1) (Or.inl rfl))
        (splitFrameBoundaryRep_homologyMap_zero R (by omega) (r + 1))]
      change Function.Bijective (HomologicalComplex.homologyMap (hMap 0) (r + 1))
      constructor
      · -- Injectivity of `d^1_{0, r + 1}`
        intro a b hab
        rw [← sub_eq_zero] at hab ⊢
        rw [← map_sub] at hab
        generalize a - b = cls at hab ⊢
        obtain ⟨z₁, rfl⟩ := (K 1).moduleCat_homologyπ_surjective (r + 1) cls
        rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hab
        obtain ⟨y₀, hy₀⟩ := ((K 0).moduleCat_homologyπ_eq_zero_iff (m := r + 2) (by simp) _).mp hab
        have hy₀_eq : (K 0).d (r + 2) (r + 1) y₀ =
            (hMap 0).f (r + 1) ((K 1).iCycles (r + 1) z₁) := by
          have hi := congrArg ((K 0).iCycles (r + 1)) hy₀
          rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
            HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hi
          exact hi
        obtain ⟨z₁lift, hz₁lift⟩ :=
          chainsMap_splitFrameBoundary_zero_surjective R (by omega) (r + 2) y₀
        let x₁ : (K 1).X (r + 1) := (K 1).iCycles (r + 1) z₁ - (K 1).d (r + 2) (r + 1) z₁lift
        have hx₁_cyc : (K 1).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₁ = 0 := by
          dsimp only [x₁]
          rw [map_sub, HomologicalComplex.moduleCat_d_iCycles_apply,
            HomologicalComplex.d_comp_d_apply, sub_zero]
        have hx₁_cls : (K 1).homologyπ (r + 1) z₁ =
            (K 1).homologyπ (r + 1) ((K 1).moduleCatCyclesMk x₁ _ rfl hx₁_cyc) := by
          rw [(K 1).moduleCat_homologyπ_eq_iff (m := r + 2) (by simp)]
          refine ⟨z₁lift, ?_⟩
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
          dsimp only [x₁]
          abel
        have hx₁_h : (hMap 0).f (r + 1) x₁ = 0 := by
          dsimp only [x₁]
          rw [map_sub, ← HomologicalComplex.Hom.comm_apply, hz₁lift, hy₀_eq, sub_self]
        obtain ⟨x₂, hx₂⟩ := chainsMap_splitFrameBoundary_exact R (by omega : 2 * 0 + 3 ≤ N) (r + 1)
          x₁ hx₁_h
        let w₂ : (K 2).X r := (K 2).d (r + 1) r x₂
        have hw₂_h : (hMap 1).f r w₂ = 0 := by
          dsimp only [w₂]
          rw [← HomologicalComplex.Hom.comm_apply, hx₂]
          dsimp only [x₁]
          rw [map_sub, HomologicalComplex.moduleCat_d_iCycles_apply,
            HomologicalComplex.d_comp_d_apply, sub_zero]
        obtain ⟨y₂, hy₂_v, hy₂_h⟩ := staircase_kill hMap hcomp r 1 w₂ ⟨x₂, rfl⟩ hw₂_h
          (fun j hj u hu ↦ chainsMap_splitFrameBoundary_exact R (by omega) (r - j) u hu)
          (fun j hj c hc ↦ e1_exact_of_ih R ih (m := 1 + j + 1) (r := r - j) (by omega) (by omega)
            (by
              split_ifs with hev
              · have hj1 : 1 ≤ j := by
                  rcases Nat.eq_zero_or_pos j with rfl | hpos
                  · obtain ⟨t, ht⟩ := hev
                    omega
                  · exact hpos
                omega
              · omega)
            (by
              split_ifs with hev
              · have hj1 : 1 ≤ j := by
                  rcases Nat.eq_zero_or_pos j with rfl | hpos
                  · obtain ⟨t, ht⟩ := hev
                    omega
                  · exact hpos
                omega
              · omega)
            c hc)
        let x₂' : (K 2).X (r + 1) := x₂ - y₂
        have hx₂'_cyc : (K 2).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₂' = 0 := by
          have hnext : (ComplexShape.down ℕ).next (r + 1) = r := by simp
          rw [hnext]
          dsimp only [x₂']
          rw [map_sub, hy₂_v]
          exact sub_self w₂
        have hx₂'_h : (hMap 1).f (r + 1) x₂' = x₁ := by
          dsimp only [x₂']
          rw [map_sub, hx₂, hy₂_h, sub_zero]
        have h1_zero : HomologicalComplex.homologyMap (hMap 1) (r + 1) = 0 :=
          splitFrameBoundaryRep_homologyMap_eq_zero_of_odd R (by omega : 1 + 3 ≤ N)
            ⟨0, rfl⟩ (r + 1)
        rw [hx₁_cls]
        have hmap_eq := homologyMap_moduleCatCyclesMk (hMap 1) (r + 1) x₂' hx₂'_cyc
        have hcyc_eq : (K 1).moduleCatCyclesMk ((hMap 1).f (r + 1) x₂') _ rfl
            (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hx₂'_cyc) =
            (K 1).moduleCatCyclesMk x₁ _ rfl hx₁_cyc := by
          apply (K 1).moduleCat_iCycles_injective (r + 1)
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
            HomologicalComplex.iCycles_moduleCatCyclesMk, hx₂'_h]
        rw [← hcyc_eq, ← hmap_eq, h1_zero]
        rfl
      · -- Surjectivity of `d^1_{0, r + 1}`
        intro cls
        obtain ⟨z₀, rfl⟩ := (K 0).moduleCat_homologyπ_surjective (r + 1) cls
        obtain ⟨x₁, hx₁⟩ := chainsMap_splitFrameBoundary_zero_surjective R (by omega) (r + 1)
          ((K 0).iCycles (r + 1) z₀)
        let w₁ : (K 1).X r := (K 1).d (r + 1) r x₁
        have hw₁_h : (hMap 0).f r w₁ = 0 := by
          dsimp only [w₁]
          rw [← HomologicalComplex.Hom.comm_apply, hx₁,
            HomologicalComplex.moduleCat_d_iCycles_apply]
        obtain ⟨y₁, hy₁_v, hy₁_h⟩ := staircase_kill hMap hcomp r 0 w₁ ⟨x₁, rfl⟩ hw₁_h
          (fun j hj u hu ↦ chainsMap_splitFrameBoundary_exact R (by omega) (r - j) u hu)
          (fun j hj c hc ↦ e1_exact_of_ih R ih (m := 0 + j + 1) (r := r - j) (by omega) (by omega)
            (by
              split_ifs
              · omega
              · omega)
            (by
              split_ifs
              · omega
              · omega)
            c hc)
        let x₁' : (K 1).X (r + 1) := x₁ - y₁
        have hx₁'_cyc : (K 1).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₁' = 0 := by
          have hnext : (ComplexShape.down ℕ).next (r + 1) = r := by simp
          rw [hnext]
          dsimp only [x₁']
          rw [map_sub, hy₁_v]
          exact sub_self w₁
        have hx₁'_h : (hMap 0).f (r + 1) x₁' = (K 0).iCycles (r + 1) z₀ := by
          dsimp only [x₁']
          rw [map_sub, hx₁, hy₁_h, sub_zero]
        refine ⟨(K 1).homologyπ (r + 1) ((K 1).moduleCatCyclesMk x₁' _ rfl hx₁'_cyc), ?_⟩
        rw [homologyMap_moduleCatCyclesMk]
        congr 1
        apply (K 0).moduleCat_iCycles_injective (r + 1)
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hx₁'_h]

/-- Surjective step homological stability `H_q(GL_n(R), ℤ) ↠ H_q(GL_{n+1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{thm:hs-lhs-step-stab}`). -/
theorem glHomologyStabilize_surjective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    Function.Surjective (glHomologyStabilize ℤ n R ℤ q) :=
  (glHomologyStabilize_bijective_of_hasStableRange_two R q n hn).2

/-- Injective step homological stability `H_q(GL_n(R), ℤ) ↪ H_q(GL_{n+1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{thm:hs-lhs-step-stab}`). -/
theorem glHomologyStabilize_injective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    Function.Injective (glHomologyStabilize ℤ n R ℤ q) :=
  (glHomologyStabilize_bijective_of_hasStableRange_two R q n hn).1

/-- **Unconditional Finite-Rank Homological Stability (`IsIso` Form)**: over any commutative ring
`R` with `Ring.HasStableRange 2 R`, `glHomologyStabilize ℤ n R ℤ q` is an isomorphism in
`ModuleCat ℤ` whenever `2 * q + 2 ≤ n` (`\label{thm:hs-lhs-step-stab}`). -/
theorem isIso_glHomologyStabilize_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyStabilize ℤ n R ℤ q) := by
  have hbij := glHomologyStabilize_bijective_of_hasStableRange_two R q n hn
  have : Mono (glHomologyStabilize ℤ n R ℤ q) := (ModuleCat.mono_iff_injective _).mpr hbij.1
  have : Epi (glHomologyStabilize ℤ n R ℤ q) := (ModuleCat.epi_iff_surjective _).mpr hbij.2
  exact isIso_of_mono_of_epi _

/-- **Multi-Step Homological Stability**: `glHomologyStabilizeLe ℤ h R ℤ q` is an isomorphism for
all `2 * q + 2 ≤ n ≤ N` (`\label{thm:hs-lhs-step-stab}`). -/
theorem isIso_glHomologyStabilizeLe_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n N : ℕ} (hn : 2 * q + 2 ≤ n) (h : n ≤ N) :
    IsIso (glHomologyStabilizeLe ℤ h R ℤ q) :=
  isIso_glHomologyStabilizeLe_of_step_isIso
    (fun _ hm ↦ isIso_glHomologyStabilize_of_hasStableRange_two R (hn.trans hm)) h

/-! ### 4. Directed-Union Colimit Stability into `GL(R)` and Dedekind Specializations -/

private theorem glHomologyStabilizeLe_comp_toStable (k : Type u) [CommRing k] {n N : ℕ}
    (h : n ≤ N) (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    glHomologyStabilizeLe k h R A q ≫ glHomologyToStable k N R A q =
      glHomologyToStable k n R A q := by
  dsimp only [glHomologyStabilizeLe, glHomologyToStable]
  rw [← groupHomology.map_comp]
  exact groupHomology.map_congr (TauCeti.StableGeneralLinearGroup.of_comp_stabilizeGL h) rfl q

/-- **Directed-Union Colimit Homological Stability**: if every finite-rank step stabilization
`glHomologyStabilize k m R A q` (`m ≥ n₀`) is an isomorphism, then the colimit stabilization map
`glHomologyToStable k n₀ R A q : H_q(GL_{n₀}(R), A) ⟶ H_q(GL(R), A)` is an isomorphism
(`\label{thm:hs-lhs-colimit}`). -/
theorem isIso_glHomologyToStable_of_step_isIso (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] {n₀ q : ℕ}
    (hIso : ∀ m : ℕ, n₀ ≤ m → IsIso (glHomologyStabilize k m R A q)) :
    IsIso (glHomologyToStable k n₀ R A q) := by
  let S : ℕ → Subgroup (TauCeti.StableGeneralLinearGroup R) := fun m ↦
    (TauCeti.StableGeneralLinearGroup.of R m).range
  have hmono : Monotone S := fun m l hml ↦ by
    rintro _ ⟨g, rfl⟩
    exact ⟨TauCeti.stabilizeGL R hml g, TauCeti.StableGeneralLinearGroup.of_stabilizeGL hml g⟩
  have hS : Directed (· ≤ ·) S := hmono.directed_le
  have hG : ⨆ m, S m = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨m, g, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
    exact Subgroup.mem_iSup_of_mem m ⟨g, rfl⟩
  let e : ∀ m, GL (Fin m) R ≃* S m := fun m ↦
    MulEquiv.ofBijective (TauCeti.StableGeneralLinearGroup.of R m).rangeRestrict
      ⟨fun a b hab ↦ TauCeti.StableGeneralLinearGroup.of_injective m (congrArg Subtype.val hab),
        (TauCeti.StableGeneralLinearGroup.of R m).rangeRestrict_surjective⟩
  let φe : ∀ m, trivialGLRep k m R A ⟶
      Rep.res (e m).toMonoidHom (Rep.res (S m).subtype (trivialStableGLRep k R A)) :=
    fun _ ↦ Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let φeInv : ∀ m, Rep.res (S m).subtype (trivialStableGLRep k R A) ⟶
      Rep.res (e m).symm.toMonoidHom (trivialGLRep k m R A) :=
    fun _ ↦ Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have he_sub : ∀ m, (S m).subtype.comp (e m).toMonoidHom =
      TauCeti.StableGeneralLinearGroup.of R m := fun _ ↦
    MonoidHom.ext fun _ ↦ rfl
  have hfactor : ∀ m,
      groupHomology.map (e m).toMonoidHom (φe m) q ≫
        groupHomology.map (S m).subtype
          (𝟙 (Rep.res (S m).subtype (trivialStableGLRep k R A))) q =
        glHomologyToStable k m R A q := fun m ↦ by
    rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (he_sub m) rfl q
  have hsurj : Function.Surjective (glHomologyToStable k n₀ R A q) := fun x ↦ by
    obtain ⟨m, y, hy⟩ := groupHomology.exists_map_subtype_eq
      (A := trivialStableGLRep k R A) hS hG x
    let z : groupHomology (trivialGLRep k m R A) q :=
      groupHomology.map (e m).symm.toMonoidHom (φeInv m) q y
    have hz_map : glHomologyToStable k m R A q z = x := by
      rw [← hfactor m, ModuleCat.comp_apply]
      have hback : groupHomology.map (e m).toMonoidHom (φe m) q z = y := by
        dsimp only [z]
        rw [← ModuleCat.comp_apply, ← groupHomology.map_comp]
        have hcomp : (e m).toMonoidHom.comp (e m).symm.toMonoidHom = MonoidHom.id (S m) :=
          MonoidHom.ext fun s ↦ (e m).apply_symm_apply s
        have hid : groupHomology.map ((e m).toMonoidHom.comp (e m).symm.toMonoidHom)
            (φeInv m ≫ (Rep.resFunctor (e m).symm.toMonoidHom).map (φe m)) q = 𝟙 _ :=
          (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
        rw [hid]
        rfl
      rw [hback, hy]
    let M : ℕ := max n₀ m
    have hnM : n₀ ≤ M := le_max_left n₀ m
    have hmM : m ≤ M := le_max_right n₀ m
    have : IsIso (glHomologyStabilizeLe k hnM R A q) :=
      isIso_glHomologyStabilizeLe_of_step_isIso hIso hnM
    have hsurjLe : Function.Surjective (glHomologyStabilizeLe k hnM R A q) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨w, hw⟩ := hsurjLe (glHomologyStabilizeLe k hmM R A q z)
    refine ⟨w, ?_⟩
    rw [← glHomologyStabilizeLe_comp_toStable k hnM R A q, ModuleCat.comp_apply, hw,
      ← ModuleCat.comp_apply, glHomologyStabilizeLe_comp_toStable k hmM R A q, hz_map]
  have hinj : Function.Injective (glHomologyToStable k n₀ R A q) := fun u v huv ↦ by
    rw [← sub_eq_zero] at huv ⊢
    rw [← map_sub] at huv
    generalize u - v = z at huv ⊢
    let y : groupHomology (Rep.res (S n₀).subtype (trivialStableGLRep k R A)) q :=
      groupHomology.map (e n₀).toMonoidHom (φe n₀) q z
    have hy0 : groupHomology.map (S n₀).subtype
        (𝟙 (Rep.res (S n₀).subtype (trivialStableGLRep k R A))) q y = 0 := by
      dsimp only [y]
      rw [← ModuleCat.comp_apply, hfactor n₀]
      exact huv
    obtain ⟨m, hle, hm0⟩ := groupHomology.exists_map_inclusion_eq_zero
      (A := trivialStableGLRep k R A) hS hG y hy0
    let M : ℕ := max n₀ m
    have hnM : n₀ ≤ M := le_max_left n₀ m
    have hmM : m ≤ M := le_max_right n₀ m
    have hSM : S m ≤ S M := hmono hmM
    have hinc_eq : ((Subgroup.inclusion hSM).comp (Subgroup.inclusion hle)).comp
        (e n₀).toMonoidHom = (e M).toMonoidHom.comp (TauCeti.stabilizeGL R hnM) :=
      MonoidHom.ext fun g ↦ Subtype.ext
        (TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnM g).symm
    have hstab_eq : groupHomology.map (e M).toMonoidHom (φe M) q
        (glHomologyStabilizeLe k hnM R A q z) = 0 := by
      rw [← ModuleCat.comp_apply]
      have hcomm : glHomologyStabilizeLe k hnM R A q ≫
          groupHomology.map (e M).toMonoidHom (φe M) q =
          (groupHomology.map (e n₀).toMonoidHom (φe n₀) q ≫
            groupHomology.map (Subgroup.inclusion hle)
              (Rep.resInclusionHom (trivialStableGLRep k R A) hle) q) ≫
            groupHomology.map (Subgroup.inclusion hSM)
              (Rep.resInclusionHom (trivialStableGLRep k R A) hSM) q := by
        change groupHomology.map (TauCeti.stabilizeGL R hnM) _ q ≫ _ = _
        rw [← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
        refine groupHomology.map_congr hinc_eq.symm ?_ q
        refine LinearMap.ext fun a ↦ ?_
        change a =
          (Rep.resInclusionHom (trivialStableGLRep k R A) hSM).hom
            ((Rep.resInclusionHom (trivialStableGLRep k R A) hle).hom a)
        rw [Rep.resInclusionHom_hom_apply, Rep.resInclusionHom_hom_apply]
      rw [hcomm, ModuleCat.comp_apply, ModuleCat.comp_apply]
      change groupHomology.map (Subgroup.inclusion hSM) _ q
        (groupHomology.map (Subgroup.inclusion hle) _ q y) = 0
      rw [hm0, map_zero]
    have hstab0 : glHomologyStabilizeLe k hnM R A q z = 0 := by
      have heM_iso : IsIso (groupHomology.map (e M).toMonoidHom (φe M) q) := by
        refine ⟨⟨groupHomology.map (e M).symm.toMonoidHom (φeInv M) q, ?_, ?_⟩⟩
        · rw [← groupHomology.map_comp]
          have hcomp : (e M).symm.toMonoidHom.comp (e M).toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun g ↦ (e M).symm_apply_apply g
          exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
        · rw [← groupHomology.map_comp]
          have hcomp : (e M).toMonoidHom.comp (e M).symm.toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun s ↦ (e M).apply_symm_apply s
          exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
      have heM_inj : Function.Injective (groupHomology.map (e M).toMonoidHom (φe M) q) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      exact heM_inj (hstab_eq.trans (map_zero _).symm)
    have : IsIso (glHomologyStabilizeLe k hnM R A q) :=
      isIso_glHomologyStabilizeLe_of_step_isIso hIso hnM
    have hle_inj : Function.Injective (glHomologyStabilizeLe k hnM R A q) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact hle_inj (hstab0.trans (map_zero _).symm)
  have : Mono (glHomologyToStable k n₀ R A q) := (ModuleCat.mono_iff_injective _).mpr hinj
  have : Epi (glHomologyToStable k n₀ R A q) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- **Unconditional Stable Homological Stability**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, `glHomologyToStable ℤ n R ℤ q : H_q(GL_n(R), ℤ) ⟶ H_q(GL(R), ℤ)` is an
isomorphism for every `2 * q + 2 ≤ n` (`\label{thm:hs-lhs-colimit}`). -/
theorem isIso_glHomologyToStable_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyToStable ℤ n R ℤ q) :=
  isIso_glHomologyToStable_of_step_isIso ℤ R ℤ fun _ hm ↦
    isIso_glHomologyStabilize_of_hasStableRange_two R (hn.trans hm)

/-- Explicit additive equivalence `H_q(GL_n(R), ℤ) ≃+ H_q(GL_{n+1}(R), ℤ)` induced by
`glHomologyStabilize ℤ n R ℤ q` for `2 * q + 2 ≤ n` (`\label{thm:hs-lhs-step-stab}`). -/
@[expose] def glHomologyStabilizeAddEquiv (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (trivialGLRep ℤ n R ℤ) q ≃+ groupHomology (trivialGLRep ℤ (n + 1) R ℤ) q :=
  have : IsIso (glHomologyStabilize ℤ n R ℤ q) :=
    isIso_glHomologyStabilize_of_hasStableRange_two R hn
  (ModuleCat.Hom.hom (glHomologyStabilize ℤ n R ℤ q)).toAddMonoidHom.toAddEquiv
    (ModuleCat.Hom.hom (inv (glHomologyStabilize ℤ n R ℤ q))).toAddMonoidHom
    (AddMonoidHom.ext fun x ↦ by
      change (glHomologyStabilize ℤ n R ℤ q ≫ inv (glHomologyStabilize ℤ n R ℤ q)) x = x
      rw [IsIso.hom_inv_id]
      rfl)
    (AddMonoidHom.ext fun y ↦ by
      change (inv (glHomologyStabilize ℤ n R ℤ q) ≫ glHomologyStabilize ℤ n R ℤ q) y = y
      rw [IsIso.inv_hom_id]
      rfl)

/-- Forward evaluation of `glHomologyStabilizeAddEquiv` (`\label{thm:hs-lhs-step-stab}`). -/
@[scoped simp]
theorem glHomologyStabilizeAddEquiv_apply (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) (x : groupHomology (trivialGLRep ℤ n R ℤ) q) :
    glHomologyStabilizeAddEquiv R hn x = glHomologyStabilize ℤ n R ℤ q x :=
  rfl

/-- Explicit additive equivalence `H_q(GL_n(R), ℤ) ≃+ H_q(GL(R), ℤ)` induced by
`glHomologyToStable ℤ n R ℤ q` for `2 * q + 2 ≤ n` (`\label{thm:hs-lhs-colimit}`). -/
@[expose] def glHomologyToStableAddEquiv (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (trivialGLRep ℤ n R ℤ) q ≃+ groupHomology (trivialStableGLRep ℤ R ℤ) q :=
  have : IsIso (glHomologyToStable ℤ n R ℤ q) :=
    isIso_glHomologyToStable_of_hasStableRange_two R hn
  (ModuleCat.Hom.hom (glHomologyToStable ℤ n R ℤ q)).toAddMonoidHom.toAddEquiv
    (ModuleCat.Hom.hom (inv (glHomologyToStable ℤ n R ℤ q))).toAddMonoidHom
    (AddMonoidHom.ext fun x ↦ by
      change (glHomologyToStable ℤ n R ℤ q ≫ inv (glHomologyToStable ℤ n R ℤ q)) x = x
      rw [IsIso.hom_inv_id]
      rfl)
    (AddMonoidHom.ext fun y ↦ by
      change (inv (glHomologyToStable ℤ n R ℤ q) ≫ glHomologyToStable ℤ n R ℤ q) y = y
      rw [IsIso.inv_hom_id]
      rfl)

/-- Forward evaluation of `glHomologyToStableAddEquiv` (`\label{thm:hs-lhs-colimit}`). -/
@[scoped simp]
theorem glHomologyToStableAddEquiv_apply (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) (x : groupHomology (trivialGLRep ℤ n R ℤ) q) :
    glHomologyToStableAddEquiv R hn x = glHomologyToStable ℤ n R ℤ q x :=
  rfl

/-- **Dedekind Domain Step Homological Stability**: over any Dedekind domain `R`,
`glHomologyStabilize ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyStabilize_dedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyStabilize ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact isIso_glHomologyStabilize_of_hasStableRange_two R hn

/-- **Dedekind Domain Stable Homological Stability**: over any Dedekind domain `R`,
`glHomologyToStable ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyToStable_dedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyToStable ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact isIso_glHomologyToStable_of_hasStableRange_two R hn

/-- **Dedekind Ring Step Homological Stability**: over any Dedekind ring `R`,
`glHomologyStabilize ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyStabilize_dedekindRing (R : Type) [CommRing R] [IsDedekindRing R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyStabilize ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindRing R
  exact isIso_glHomologyStabilize_of_hasStableRange_two R hn

/-- **Dedekind Ring Stable Homological Stability**: over any Dedekind ring `R`,
`glHomologyToStable ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyToStable_dedekindRing (R : Type) [CommRing R] [IsDedekindRing R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyToStable ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindRing R
  exact isIso_glHomologyToStable_of_hasStableRange_two R hn

/-- **Number-Field Ring of Integers Step Homological Stability**: for every number field `F`,
`glHomologyStabilize ℤ n (𝓞 F) ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyStabilize_ringOfIntegers (F : Type) [Field F] [NumberField F]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyStabilize ℤ n (𝓞 F) ℤ q) :=
  isIso_glHomologyStabilize_dedekind (𝓞 F) hn

/-- **Number-Field Ring of Integers Stable Homological Stability**: for every number field `F`,
`glHomologyToStable ℤ n (𝓞 F) ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-lhs-dedekind}`). -/
theorem isIso_glHomologyToStable_ringOfIntegers (F : Type) [Field F] [NumberField F]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (glHomologyToStable ℤ n (𝓞 F) ℤ q) :=
  isIso_glHomologyToStable_dedekind (𝓞 F) hn

/-- Dedekind domain step additive equivalence `H_q(GL_n(R), ℤ) ≃+ H_q(GL_{n+1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{cor:hs-lhs-dedekind}`). -/
@[expose] def glHomologyStabilizeAddEquivDedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (trivialGLRep ℤ n R ℤ) q ≃+ groupHomology (trivialGLRep ℤ (n + 1) R ℤ) q :=
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  glHomologyStabilizeAddEquiv R hn

/-- Dedekind domain stable additive equivalence `H_q(GL_n(R), ℤ) ≃+ H_q(GL(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{cor:hs-lhs-dedekind}`). -/
@[expose] def glHomologyToStableAddEquivDedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (trivialGLRep ℤ n R ℤ) q ≃+ groupHomology (trivialStableGLRep ℤ R ℤ) q :=
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  glHomologyToStableAddEquiv R hn

/-! ### 5. Concrete Ground and Sharpness Verification -/

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := x.val_lt
  have hcast : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · exact Or.inl (by rw [← hcast, Nat.lt_one_iff.mp h0, Nat.cast_zero])
  · exact Or.inr (by rw [← hcast, h1, Nat.cast_one])

private def h1IntEquivAb (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv

private theorem h1IntEquivAb_naturality {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 1) :
    h1IntEquivAb H
        (groupHomology.map f
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            Rep.trivial ℤ G ℤ ⟶ Rep.res f (Rep.trivial ℤ H ℤ)) 1 x) =
      (Group.Abelianization.map f).toAdditive (h1IntEquivAb G x) := by
  dsimp only [h1IntEquivAb, AddEquiv.trans_apply]
  rw [TauCeti.groupHomology.H1AddEquivOfIsTrivial_map]
  refine TensorProduct.inductionOn (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ) x)
    (fun z a ↦ by
      change (TensorProduct.rid ℤ _) ((Group.Abelianization.map f).toAdditive z ⊗ₜ[ℤ] a) =
        (Group.Abelianization.map f).toAdditive ((TensorProduct.rid ℤ _) (z ⊗ₜ[ℤ] a))
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_zsmul])
    fun _ _ h₁ h₂ ↦ by
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

private def gl2ZModTwoAct :
    GL (Fin 2) (ZMod 2) →* Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun g :=
    let step (h : GL (Fin 2) (ZMod 2)) (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
        {v : Fin 2 → ZMod 2 // v ≠ 0} :=
      ⟨h.1 *ᵥ v.1, fun h0 ↦ v.2 (by
        have heq := congrArg (h⁻¹.1 *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at heq
        exact heq)⟩
    { toFun := step g
      invFun := step g⁻¹
      left_inv := fun v ↦ Subtype.ext (by
        change g⁻¹.1 *ᵥ (g.1 *ᵥ v.1) = v.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec])
      right_inv := fun v ↦ Subtype.ext (by
        change g.1 *ᵥ (g⁻¹.1 *ᵥ v.1) = v.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]) }
  map_one' := Equiv.ext fun v ↦ Subtype.ext (Matrix.one_mulVec v.1)
  map_mul' a b := Equiv.ext fun v ↦ Subtype.ext (Matrix.mulVec_mulVec v.1 a.1 b.1).symm

private def gl2Sign {R : Type} [CommRing R] (φ : R →+* ZMod 2) : GL (Fin 2) R →* ℤˣ :=
  Equiv.Perm.sign.comp <| gl2ZModTwoAct.comp <| Units.map φ.mapMatrix.toMonoidHom

private def gl2Transvection (R : Type) [CommRing R] : GL (Fin 2) R :=
  SpecialLinearGroup.toGL ⟨Matrix.of ![![1, 1], ![0, 1]], by
    rw [Matrix.det_fin_two]
    simp⟩

private theorem gl2Sign_transvection {R : Type} [CommRing R] (φ : R →+* ZMod 2) :
    gl2Sign φ (gl2Transvection R) = -1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using ZMod.natCast_self 2
  let v₁ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![0, 1], fun h ↦ one_ne_zero (congrFun h 1)⟩
  let v₂ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![1, 1], fun h ↦ one_ne_zero (congrFun h 0)⟩
  have hne : v₁ ≠ v₂ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  have hperm : gl2ZModTwoAct (Units.map φ.mapMatrix.toMonoidHom (gl2Transvection R)) =
      Equiv.swap v₁ v₂ := by
    refine Equiv.ext fun v ↦ Subtype.ext ?_
    rcases zmod_two_eq_zero_or_one (v.1 0) with h0 | h0
    · rcases zmod_two_eq_zero_or_one (v.1 1) with h1 | h1
      · exact False.elim (v.2 (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)))
      · have hv : v = v₁ := Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
        rw [hv, Equiv.swap_apply_left]
        refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        all_goals simp [gl2ZModTwoAct, gl2Transvection, SpecialLinearGroup.toGL, v₁, v₂,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rcases zmod_two_eq_zero_or_one (v.1 1) with h1 | h1
      · have hv1 : v ≠ v₁ := fun h ↦
          one_ne_zero (h0.symm.trans (congrFun (congrArg Subtype.val h) 0))
        have hv2 : v ≠ v₂ := fun h ↦
          zero_ne_one (h1.symm.trans (congrFun (congrArg Subtype.val h) 1))
        rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
        refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        all_goals simp [gl2ZModTwoAct, gl2Transvection, SpecialLinearGroup.toGL, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, h0, h1]
      · have hv : v = v₂ := Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
        rw [hv, Equiv.swap_apply_right]
        refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp [gl2ZModTwoAct, gl2Transvection, SpecialLinearGroup.toGL, v₁, v₂, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, h11]
        · simp [gl2ZModTwoAct, gl2Transvection, SpecialLinearGroup.toGL, v₁, v₂, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]
  change Equiv.Perm.sign
      (gl2ZModTwoAct (Units.map φ.mapMatrix.toMonoidHom (gl2Transvection R))) = -1
  rw [hperm, Equiv.Perm.sign_swap hne]

private theorem not_surjective_glHomologyStabilize_one_one_of_hom {R : Type} [CommRing R]
    (φ : R →+* ZMod 2) : ¬ Function.Surjective (glHomologyStabilize ℤ 1 R ℤ 1) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((h1IntEquivAb (GL (Fin 2) R)).symm
    (Additive.ofMul (Group.Abelianization.of (gl2Transvection R))))
  have hnat := h1IntEquivAb_naturality (TauCeti.stabilizeGL R (Nat.le_succ 1)) x
  change h1IntEquivAb (GL (Fin 2) R) (glHomologyStabilize ℤ 1 R ℤ 1 x) = _ at hnat
  rw [hx, AddEquiv.apply_symm_apply] at hnat
  have hab : Group.Abelianization.map (TauCeti.stabilizeGL R (Nat.le_succ 1))
      (Additive.toMul (h1IntEquivAb (GL (Fin 1) R) x)) =
      Group.Abelianization.of (gl2Transvection R) :=
    Additive.ofMul.injective hnat.symm
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 1) R,
      Group.Abelianization.of g = Additive.toMul (h1IntEquivAb (GL (Fin 1) R) x) :=
    QuotientGroup.mk'_surjective (commutator (GL (Fin 1) R)) _
  have hg1 : Units.map φ.mapMatrix.toMonoidHom (TauCeti.stabilizeGL R (Nat.le_succ 1) g) = 1 := by
    have hmul : g.val 0 0 * g.inv 0 0 = 1 := by
      have h := congrFun (congrFun g.val_inv 0) 0
      simpa [Matrix.mul_apply] using h
    have hφ00 : φ (g.val 0 0) = 1 := by
      rcases zmod_two_eq_zero_or_one (φ (g.val 0 0)) with h0 | h1
      · exfalso
        have h := congrArg φ hmul
        rw [map_mul, map_one, h0, zero_mul] at h
        exact zero_ne_one h
      · exact h1
    apply Units.ext
    ext i j
    change φ ((TauCeti.stabilizeGL R (Nat.le_succ 1) g).1 i j) = (1 : Matrix (Fin 2) (Fin 2) _) i j
    rw [TauCeti.coe_stabilizeGL_apply]
    fin_cases i
    all_goals fin_cases j
    all_goals simp [hφ00]
  rw [← hg, Group.Abelianization.map_of] at hab
  have hsign := congrArg (Group.Abelianization.lift (gl2Sign φ)) hab
  rw [Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of,
    gl2Sign_transvection] at hsign
  have h1 : gl2Sign φ (TauCeti.stabilizeGL R (Nat.le_succ 1) g) = 1 := by
    change Equiv.Perm.sign (gl2ZModTwoAct (Units.map φ.mapMatrix.toMonoidHom
      (TauCeti.stabilizeGL R (Nat.le_succ 1) g))) = 1
    rw [hg1, map_one, map_one]
  rw [h1] at hsign
  have hval := congrArg Units.val hsign
  norm_num at hval

private theorem not_injective_glHomologyStabilize_one_two_of_hom {R : Type} [CommRing R]
    (φ : R →+* ZMod 2) : ¬ Function.Injective (glHomologyStabilize ℤ 2 R ℤ 1) := by
  intro hinj
  let a : GL (Fin 3) R := SpecialLinearGroup.toGL
    ⟨Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]
      simp⟩
  let b : GL (Fin 3) R := SpecialLinearGroup.toGL
    ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by
      rw [Matrix.det_fin_three]
      simp⟩
  have hcomm_eq : a * b = TauCeti.stabilizeGL R (Nat.le_succ 2) (gl2Transvection R) * b * a := by
    apply Units.ext
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, TauCeti.coe_stabilizeGL_apply, Matrix.one_apply]
    fin_cases i
    all_goals fin_cases j
    all_goals dsimp only
    all_goals simp [a, b, gl2Transvection, SpecialLinearGroup.toGL, Fin.sum_univ_three]
  have hmem : TauCeti.stabilizeGL R (Nat.le_succ 2) (gl2Transvection R) ∈
      commutator (GL (Fin 3) R) := by
    have hbracket : TauCeti.stabilizeGL R (Nat.le_succ 2) (gl2Transvection R) = ⁅a, b⁆ := by
      rw [commutatorElement_def, hcomm_eq]
      group
    rw [hbracket]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let x : groupHomology (trivialGLRep ℤ 2 R ℤ) 1 :=
    (h1IntEquivAb (GL (Fin 2) R)).symm
      (Additive.ofMul (Group.Abelianization.of (gl2Transvection R)))
  have hx_map : glHomologyStabilize ℤ 2 R ℤ 1 x = glHomologyStabilize ℤ 2 R ℤ 1 0 := by
    apply (h1IntEquivAb (GL (Fin 3) R)).injective
    have hnat := h1IntEquivAb_naturality (TauCeti.stabilizeGL R (Nat.le_succ 2)) x
    change h1IntEquivAb (GL (Fin 3) R) (glHomologyStabilize ℤ 2 R ℤ 1 x) = _ at hnat
    rw [hnat, map_zero, map_zero]
    dsimp only [x]
    rw [AddEquiv.apply_symm_apply]
    have h1 : Group.Abelianization.of (TauCeti.stabilizeGL R (Nat.le_succ 2) (gl2Transvection R)) =
        1 := (QuotientGroup.eq_one_iff _).mpr hmem
    change Additive.ofMul (Group.Abelianization.of
      (TauCeti.stabilizeGL R (Nat.le_succ 2) (gl2Transvection R))) = 0
    rw [h1]
    rfl
  have hab1 : Group.Abelianization.of (gl2Transvection R) = 1 := by
    have h := congrArg (h1IntEquivAb (GL (Fin 2) R)) (hinj hx_map)
    dsimp only [x] at h
    rw [AddEquiv.apply_symm_apply, map_zero] at h
    exact Additive.ofMul.injective h
  have hsign := congrArg (Group.Abelianization.lift (gl2Sign φ)) hab1
  rw [Group.Abelianization.lift_apply_of, gl2Sign_transvection, map_one] at hsign
  have hval := congrArg Units.val hsign
  norm_num at hval

/-- **Ground and Sharpness Verification**: verifies unconditional stability isomorphisms at
`(q = 1, n = 4)` and `(q = 2, n = 6)` over `ℤ`, `ℚ`, and `GaussianInt`, together with low-rank
sharpness failures at `(q = 1, n = 1, 2)` over `ℤ` and `ZMod 2`
(`\label{prop:hs-lhs-ground}`). -/
theorem linearHomologyStability_ground_and_sharpness :
    IsIso (glHomologyStabilize ℤ 4 ℤ ℤ 1) ∧
      IsIso (glHomologyToStable ℤ 4 ℤ ℤ 1) ∧
      IsIso (glHomologyStabilize ℤ 6 ℤ ℤ 2) ∧
      IsIso (glHomologyToStable ℤ 6 ℤ ℤ 2) ∧
      IsIso (glHomologyToStable ℤ 6 ℚ ℤ 2) ∧
      IsIso (glHomologyToStable ℤ 6 GaussianInt ℤ 2) ∧
      ¬ Function.Surjective (glHomologyStabilize ℤ 1 ℤ ℤ 1) ∧
      ¬ Function.Injective (glHomologyStabilize ℤ 2 ℤ ℤ 1) ∧
      ¬ Function.Surjective (glHomologyStabilize ℤ 1 (ZMod 2) ℤ 1) ∧
      ¬ Function.Injective (glHomologyStabilize ℤ 2 (ZMod 2) ℤ 1) :=
  ⟨isIso_glHomologyStabilize_dedekind ℤ (by omega),
    isIso_glHomologyToStable_dedekind ℤ (by omega),
    isIso_glHomologyStabilize_dedekind ℤ (by omega),
    isIso_glHomologyToStable_dedekind ℤ (by omega),
    isIso_glHomologyToStable_dedekind ℚ (by omega),
    isIso_glHomologyToStable_dedekind GaussianInt (by omega),
    not_surjective_glHomologyStabilize_one_one_of_hom (Int.castRingHom (ZMod 2)),
    not_injective_glHomologyStabilize_one_two_of_hom (Int.castRingHom (ZMod 2)),
    not_surjective_glHomologyStabilize_one_one_of_hom (RingHom.id (ZMod 2)),
    not_injective_glHomologyStabilize_one_two_of_hom (RingHom.id (ZMod 2))⟩

end PaperLib.Algebra.KTheory.HomologicalStability.LinearHomologyStability
