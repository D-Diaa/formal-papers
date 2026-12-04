/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
public import PaperLib.Algebra.KTheory.DedekindHomologyStability
public import PaperLib.Algebra.KTheory.RelativeSpecial.Basic
public import PaperLib.GroupTheory.GroupHomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Special Linear Stabilization Tower and Split Unimodular Frame Complex

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17) and W. van der Kallen
(*Invent. Math.* **60** (1980), 269–295), this module sets up the `SL_n(R)` stabilization tower,
the stable special linear group `SL(R) = ker(det : GL(R) →* Rˣ)`, compatibility with
`Matrix.SpecialLinearGroup.toGL` on group homology, transitive `SL_N(R)`-action on biorthogonal
split unimodular frames over rings of Bass stable range `2`, upper-left block stabilizers
`SL_{N - k}(R)`, determinant-one face-transport conjugators centralizing `SL_{N - k - 1}(R)`, and
the orbit-stabilizer induced-module isomorphism for `SL_N(R)`-equivariant split-frame chains under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slStabilize`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slStabilizeLe`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slToStable`:
  upper-left block stabilization homomorphisms `SL_n(R) →* SL_{n+1}(R)`, `SL_n(R) →* SL_N(R)`,
  and colimit inclusion `SL_n(R) →* SL(R)`.
* `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slHomologyStabilize`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slHomologyStabilizeLe`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slHomologyToStable`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.slToGLHomology`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames.stableSLToGLHomology`:
  group-homology stabilization morphisms and `SL → GL` comparison morphisms.
* `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames`:
  `tailSLStabilizerSubgroup`, `tailSLStabilizerMulEquiv`, `faceSLMatrix`, `splitFrameSLRep`,
  `splitFrameSLFaceRep`, `splitFrameSLBoundaryRep`, `splitFrameSLChainComplex`,
  `splitFrameSLRepIsoInd`, `tailStdSLUnitHom`, and `splitFrameSLShapiroIso`.

## Main results

* `slHomologyStabilizeLe_comp_slToGLHomology` and `slHomologyToStable_comp_stableSLToGLHomology`:
  compatibility of `SL_n` stabilization and `SL_n → SL(R)` with `SL_n → GL_n` on group homology.
* `exists_sl_splitFrameAct_eq_tailStdSplitFrame`: transitive `SL_N(R)`-action on
  `SplitUnimodularFrame k N R` whenever `k = 0 ∨ k + 2 ≤ N` and `Ring.HasStableRange 2 R`.
* `tailSLStabilizerSubgroup_eq_range_slStabilizeLe`: exact identification of the `SL_N(R)`
  stabilizer of `tailStdSplitFrame k N R` with `SL_{N - k}(R)`.
* `splitFrameAct_faceSLMatrix` and `faceSLMatrix_comm_slStabilizeLe`: determinant-one face
  conjugator transporting `tailStdSplitFrame k N R` to the `i`-th face of
  `tailStdSplitFrame (k + 1) N R` while commuting pointwise with `SL_{N - k - 1}(R)`.
* `splitFrameSLRepIsoInd`, `splitFrameSLShapiroIso_hom`,
  `splitFrameSLBoundaryRep_homologyMap_zero`, `splitFrameSLBoundaryRep_homologyMap_eq_zero_of_odd`,
  and `splitFrameSLBoundaryRep_homologyMap_of_even`: induced-module isomorphism, Shapiro
  identification, and first-page `E^1`-differential computation for `SL_N(R)`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, AMS (2013).
-/

public noncomputable section

open CategoryTheory Matrix
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep trivialStableGLRep)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame splitFrameAct splitFrameAct_one splitFrameAct_mul)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
  (splitFrameFace splitFrameBoundary splitFrameChainAct splitFrameChainAct_single
    splitFrameBoundary_comp_boundary splitUnimodularFrame_zero_eq tailStdSplitFrame
    exists_gl_splitFrameAct_eq_tailStdSplitFrame tailStabilizerSubgroup
    tailStabilizerSubgroup_eq_range_glStabilizeLe facePermMatrix splitFrameAct_facePermMatrix
    facePermMatrix_comm_glStabilizeLe splitFrameRep splitFrameFaceRep splitFrameBoundaryRep
    splitFrameBoundaryRep_eq_sum_faceRep)
open scoped BigOperators MonoidAlgebra

namespace PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames

universe u

/-! ### 1. Special Linear Stabilization Tower and Group-Homology Compatibility -/

/-- Multi-step upper-left block stabilization `SL_n(R) →* SL_N(R)` (`n ≤ N`) sending
`s ↦ diag(s, I_{N - n})` (`\label{def:hs-slfc-tower}`). -/
@[expose] def slStabilizeLe {n N : ℕ} (h : n ≤ N) (R : Type u) [CommRing R] :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin N) R :=
  PaperLib.Algebra.KTheory.stabilizeSL h

/-- One-step upper-left block stabilization `SL_n(R) →* SL_{n + 1}(R)` sending `s ↦ diag(s, 1)`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slStabilize (n : ℕ) (R : Type u) [CommRing R] :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin (n + 1)) R :=
  slStabilizeLe (Nat.le_succ n) R

/-- Colimit inclusion `SL_n(R) →* SL(R)` into
`PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slToStable (n : ℕ) (R : Type u) [CommRing R] :
    SpecialLinearGroup (Fin n) R →*
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R :=
  ((TauCeti.StableGeneralLinearGroup.of R n).comp SpecialLinearGroup.toGL).codRestrict
    (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) fun s ↦ by
      rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.mem_specialSubgroup_iff,
        MonoidHom.comp_apply]
      rw [PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of,
        SpecialLinearGroup.coeToGL_det]

/-- Matrix-entry evaluation of `slStabilizeLe h R s` (`\label{prop:hs-slfc-compat}`). -/
theorem coe_slStabilizeLe_apply {n N : ℕ} (h : n ≤ N) {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin n) R) (i j : Fin N) :
    (slStabilizeLe h R s : Matrix (Fin N) (Fin N) R) i j =
      if hij : (i : ℕ) < n ∧ (j : ℕ) < n then s ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix (Fin N) (Fin N) R) i j :=
  PaperLib.Algebra.KTheory.coe_stabilizeSL_apply h s i j

/-- Matrix-entry evaluation of `slStabilize n R s` (`\label{prop:hs-slfc-compat}`). -/
theorem coe_slStabilize_apply {n : ℕ} {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin n) R) (i j : Fin (n + 1)) :
    (slStabilize n R s : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      if hij : (i : ℕ) < n ∧ (j : ℕ) < n then s ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j :=
  coe_slStabilizeLe_apply (Nat.le_succ n) s i j

/-- `slStabilizeLe` intertwines `SpecialLinearGroup.toGL` with `TauCeti.stabilizeGL`
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem toGL_slStabilizeLe {n N : ℕ} (h : n ≤ N) {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin n) R) :
    (slStabilizeLe h R s).toGL = TauCeti.stabilizeGL R h s.toGL :=
  PaperLib.Algebra.KTheory.toGL_stabilizeSL h s

/-- `slStabilize` intertwines `SpecialLinearGroup.toGL` with `TauCeti.stabilizeGL`
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem toGL_slStabilize {n : ℕ} {R : Type u} [CommRing R] (s : SpecialLinearGroup (Fin n) R) :
    (slStabilize n R s).toGL = TauCeti.stabilizeGL R (Nat.le_succ n) s.toGL :=
  PaperLib.Algebra.KTheory.toGL_stabilizeSL (Nat.le_succ n) s

/-- Homomorphism-level compatibility `toGL ∘ slStabilizeLe = stabilizeGL ∘ toGL`
(`\label{prop:hs-slfc-compat}`). -/
theorem toGL_comp_slStabilizeLe {n N : ℕ} (h : n ≤ N) (R : Type u) [CommRing R] :
    SpecialLinearGroup.toGL.comp (slStabilizeLe h R) =
      (TauCeti.stabilizeGL R h).comp SpecialLinearGroup.toGL :=
  MonoidHom.ext fun s ↦ toGL_slStabilizeLe h s

/-- Reflexive stabilization `slStabilizeLe (le_refl n) R` is the identity homomorphism
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slStabilizeLe_refl (n : ℕ) (R : Type u) [CommRing R] :
    slStabilizeLe (le_refl n) R = MonoidHom.id (SpecialLinearGroup (Fin n) R) :=
  PaperLib.Algebra.KTheory.stabilizeSL_refl n

/-- Composition law for `slStabilizeLe` along `n ≤ N ≤ L` (`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slStabilizeLe_trans {n N L : ℕ} (h₁ : n ≤ N) (h₂ : N ≤ L) (R : Type u) [CommRing R] :
    (slStabilizeLe h₂ R).comp (slStabilizeLe h₁ R) = slStabilizeLe (h₁.trans h₂) R :=
  MonoidHom.ext fun s ↦ PaperLib.Algebra.KTheory.stabilizeSL_stabilizeSL h₁ h₂ s

/-- `slStabilizeLe h R` is injective for every `n ≤ N` (`\label{prop:hs-slfc-compat}`). -/
theorem slStabilizeLe_injective {n N : ℕ} (h : n ≤ N) (R : Type u) [CommRing R] :
    Function.Injective (slStabilizeLe h R) := fun _ _ hab ↦
  SpecialLinearGroup.toGL_injective <|
    TauCeti.stabilizeGL_injective h (by
      simpa only [slStabilizeLe, PaperLib.Algebra.KTheory.toGL_stabilizeSL] using
        congrArg SpecialLinearGroup.toGL hab)

/-- `slToStable` is invariant under `slStabilizeLe` (`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slToStable_slStabilizeLe {n N : ℕ} (h : n ≤ N) {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin n) R) :
    slToStable N R (slStabilizeLe h R s) = slToStable n R s :=
  Subtype.ext <| by
    change TauCeti.StableGeneralLinearGroup.of R N (slStabilizeLe h R s).toGL =
      TauCeti.StableGeneralLinearGroup.of R n s.toGL
    rw [toGL_slStabilizeLe]
    exact TauCeti.StableGeneralLinearGroup.of_stabilizeGL h s.toGL

/-- Homomorphism-level compatibility `slToStable N ∘ slStabilizeLe = slToStable n`
(`\label{prop:hs-slfc-compat}`). -/
theorem slToStable_comp_slStabilizeLe {n N : ℕ} (h : n ≤ N) (R : Type u) [CommRing R] :
    (slToStable N R).comp (slStabilizeLe h R) = slToStable n R :=
  MonoidHom.ext (slToStable_slStabilizeLe h)

/-- Step compatibility `slToStable (n + 1) ∘ slStabilize n = slToStable n`
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slToStable_comp_slStabilize (n : ℕ) (R : Type u) [CommRing R] :
    (slToStable (n + 1) R).comp (slStabilize n R) = slToStable n R :=
  slToStable_comp_slStabilizeLe (Nat.le_succ n) R

/-- Compatibility of `slToStable n R` with `SL(R) ↪ GL(R)` and `StableGeneralLinearGroup.of`
(`\label{prop:hs-slfc-compat}`). -/
theorem subtype_comp_slToStable (n : ℕ) (R : Type u) [CommRing R] :
    (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R).subtype.comp
        (slToStable n R) =
      (TauCeti.StableGeneralLinearGroup.of R n).comp SpecialLinearGroup.toGL :=
  MonoidHom.ext fun _ ↦ rfl

/-- `slToStable n R` is injective for every `n : ℕ` (`\label{prop:hs-slfc-compat}`). -/
theorem slToStable_injective (n : ℕ) (R : Type u) [CommRing R] :
    Function.Injective (slToStable n R) := fun _ _ hab ↦
  SpecialLinearGroup.toGL_injective <|
    TauCeti.StableGeneralLinearGroup.of_injective n (congrArg Subtype.val hab)

/-- Every element of `SL(R) = PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R`
lies in the image of `slToStable n R` for some finite rank `n` (`\label{prop:hs-slfc-compat}`). -/
theorem exists_slToStable {R : Type u} [CommRing R]
    (x : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) :
    ∃ (n : ℕ) (s : SpecialLinearGroup (Fin n) R), slToStable n R s = x := by
  obtain ⟨n, g, hg⟩ := TauCeti.StableGeneralLinearGroup.exists_of x.1
  have hdet : GeneralLinearGroup.det g = 1 := by
    rw [← PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of n g, hg]
    exact PaperLib.Algebra.KTheory.StableGeneralLinearGroup.mem_specialSubgroup_iff.mp x.2
  have hdet_mat : (g : Matrix (Fin n) (Fin n) R).det = 1 := by
    simpa only [GeneralLinearGroup.val_det_apply, Units.val_one] using congrArg Units.val hdet
  let s : SpecialLinearGroup (Fin n) R := ⟨(g : Matrix (Fin n) (Fin n) R), hdet_mat⟩
  refine ⟨n, s, Subtype.ext ?_⟩
  change TauCeti.StableGeneralLinearGroup.of R n s.toGL = x.1
  have hs_toGL : s.toGL = g := Units.ext rfl
  rw [hs_toGL, hg]

/-- Step group-homology stabilization `H_m(SL_n(R), A) ⟶ H_m(SL_{n + 1}(R), A)`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slHomologyStabilize (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (Rep.trivial k (SpecialLinearGroup (Fin n) R) A) m ⟶
      groupHomology (Rep.trivial k (SpecialLinearGroup (Fin (n + 1)) R) A) m :=
  groupHomology.map (slStabilize n R)
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial k (SpecialLinearGroup (Fin n) R) A ⟶
        Rep.res (slStabilize n R) (Rep.trivial k (SpecialLinearGroup (Fin (n + 1)) R) A)) m

/-- Multi-step group-homology stabilization `H_m(SL_n(R), A) ⟶ H_m(SL_N(R), A)` for `n ≤ N`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slHomologyStabilizeLe (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (Rep.trivial k (SpecialLinearGroup (Fin n) R) A) m ⟶
      groupHomology (Rep.trivial k (SpecialLinearGroup (Fin N) R) A) m :=
  groupHomology.map (slStabilizeLe h R)
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial k (SpecialLinearGroup (Fin n) R) A ⟶
        Rep.res (slStabilizeLe h R) (Rep.trivial k (SpecialLinearGroup (Fin N) R) A)) m

/-- Colimit group-homology stabilization `H_m(SL_n(R), A) ⟶ H_m(SL(R), A)`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slHomologyToStable (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (Rep.trivial k (SpecialLinearGroup (Fin n) R) A) m ⟶
      groupHomology
        (Rep.trivial k (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)
        m :=
  groupHomology.map (slToStable n R)
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial k (SpecialLinearGroup (Fin n) R) A ⟶
        Rep.res (slToStable n R)
          (Rep.trivial k
            (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)) m

/-- Comparison morphism `H_m(SL_n(R), A) ⟶ H_m(GL_n(R), A)` induced by `SpecialLinearGroup.toGL`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def slToGLHomology (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (Rep.trivial k (SpecialLinearGroup (Fin n) R) A) m ⟶
      groupHomology (trivialGLRep k n R A) m :=
  groupHomology.map (SpecialLinearGroup.toGL (n := Fin n) (R := R))
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial k (SpecialLinearGroup (Fin n) R) A ⟶
        Rep.res (SpecialLinearGroup.toGL (n := Fin n) (R := R)) (trivialGLRep k n R A)) m

/-- Stable comparison morphism `H_m(SL(R), A) ⟶ H_m(GL(R), A)` induced by `SL(R) ↪ GL(R)`
(`\label{def:hs-slfc-tower}`). -/
@[expose] def stableSLToGLHomology (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology
        (Rep.trivial k (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)
        m ⟶
      groupHomology (trivialStableGLRep k R A) m :=
  groupHomology.map (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R).subtype
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
      Rep.trivial k (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A ⟶
        Rep.res (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R).subtype
          (trivialStableGLRep k R A)) m

/-- Reflexive group-homology stabilization `slHomologyStabilizeLe k (le_refl n)` is the identity
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slHomologyStabilizeLe_refl (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilizeLe k (le_refl n) R A m = 𝟙 _ := by
  dsimp only [slHomologyStabilizeLe]
  exact (groupHomology.map_congr (slStabilizeLe_refl n R) rfl m).trans (groupHomology.map_id m)

/-- Functorial composition of `slHomologyStabilizeLe` along `n ≤ N ≤ L`
(`\label{prop:hs-slfc-compat}`). -/
theorem slHomologyStabilizeLe_trans (k : Type u) [CommRing k] {n N L : ℕ} (h₁ : n ≤ N)
    (h₂ : N ≤ L) (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilizeLe k h₁ R A m ≫ slHomologyStabilizeLe k h₂ R A m =
      slHomologyStabilizeLe k (h₁.trans h₂) R A m := by
  dsimp only [slHomologyStabilizeLe]
  rw [← groupHomology.map_comp]
  exact groupHomology.map_congr (slStabilizeLe_trans h₁ h₂ R) rfl m

/-- Multi-step homology stabilization commutes with `slHomologyToStable`
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slHomologyStabilizeLe_comp_toStable (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilizeLe k h R A m ≫ slHomologyToStable k N R A m =
      slHomologyToStable k n R A m := by
  dsimp only [slHomologyStabilizeLe, slHomologyToStable]
  rw [← groupHomology.map_comp]
  exact groupHomology.map_congr (slToStable_comp_slStabilizeLe h R) rfl m

/-- Step homology stabilization commutes with `slHomologyToStable`
(`\label{prop:hs-slfc-compat}`). -/
@[scoped simp]
theorem slHomologyStabilize_comp_toStable (k : Type u) [CommRing k] (n : ℕ) (R : Type u)
    [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilize k n R A m ≫ slHomologyToStable k (n + 1) R A m =
      slHomologyToStable k n R A m :=
  slHomologyStabilizeLe_comp_toStable k (Nat.le_succ n) R A m

/-- Multi-step `SL_n` stabilization is compatible with `SL_n → GL_n` on group homology
(`\label{prop:hs-slfc-compat}`). -/
theorem slHomologyStabilizeLe_comp_slToGLHomology (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilizeLe k h R A m ≫ slToGLHomology k N R A m =
      slToGLHomology k n R A m ≫
        groupHomology.map (TauCeti.stabilizeGL R h)
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            trivialGLRep k n R A ⟶ Rep.res (TauCeti.stabilizeGL R h) (trivialGLRep k N R A)) m := by
  change groupHomology.map (slStabilizeLe h R) _ m ≫
      groupHomology.map SpecialLinearGroup.toGL _ m =
    groupHomology.map SpecialLinearGroup.toGL _ m ≫
      groupHomology.map (TauCeti.stabilizeGL R h) _ m
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr (toGL_comp_slStabilizeLe h R) rfl m

/-- One-step `SL_n` stabilization is compatible with `SL_n → GL_n` on group homology
(`\label{prop:hs-slfc-compat}`). -/
theorem slHomologyStabilize_comp_slToGLHomology (k : Type u) [CommRing k] (n : ℕ) (R : Type u)
    [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyStabilize k n R A m ≫ slToGLHomology k (n + 1) R A m =
      slToGLHomology k n R A m ≫
        groupHomology.map (TauCeti.stabilizeGL R (Nat.le_succ n))
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            trivialGLRep k n R A ⟶
              Rep.res (TauCeti.stabilizeGL R (Nat.le_succ n)) (trivialGLRep k (n + 1) R A)) m :=
  slHomologyStabilizeLe_comp_slToGLHomology k (Nat.le_succ n) R A m

/-- Colimit `SL_n → SL(R)` stabilization is compatible with `SL → GL` on group homology
(`\label{prop:hs-slfc-compat}`). -/
theorem slHomologyToStable_comp_stableSLToGLHomology (k : Type u) [CommRing k] (n : ℕ)
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    slHomologyToStable k n R A m ≫ stableSLToGLHomology k R A m =
      slToGLHomology k n R A m ≫
        groupHomology.map (TauCeti.StableGeneralLinearGroup.of R n)
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            trivialGLRep k n R A ⟶
              Rep.res (TauCeti.StableGeneralLinearGroup.of R n) (trivialStableGLRep k R A)) m := by
  change groupHomology.map (slToStable n R) _ m ≫
      groupHomology.map
        (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R).subtype _ m =
    groupHomology.map SpecialLinearGroup.toGL _ m ≫
      groupHomology.map (TauCeti.StableGeneralLinearGroup.of R n) _ m
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr (subtype_comp_slToStable n R) rfl m

private theorem isIso_trivial_homology_zero (k : Type u) [CommRing k] {G H : Type u}
    [Group G] [Group H] (f : G →* H) (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (groupHomology.map f
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
        Rep.trivial k G A ⟶ Rep.res f (Rep.trivial k H A)) 0) := by
  let φ : Rep.trivial k G A ⟶ Rep.res f (Rep.trivial k H A) :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hsq : (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).inv ≫
      groupHomology.map f φ 0 =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k H A)).inv := by
    rw [groupHomology.H0IsoOfIsTrivial_inv_eq_π, groupHomology.H0IsoOfIsTrivial_inv_eq_π,
      groupHomology.H0π_comp_map]
    ext
    rfl
  have heq : groupHomology.map f φ 0 =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).hom ≫
        (groupHomology.H0IsoOfIsTrivial (Rep.trivial k H A)).inv := by
    rw [← cancel_epi (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).inv,
      Iso.inv_hom_id_assoc, hsq]
  rw [heq]
  infer_instance

/-- Unconditional `H_0` stability for `SL_n(R) → SL_{n + 1}(R)` (`\label{prop:hs-slfc-compat}`). -/
theorem isIso_slHomologyStabilize_zero (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (slHomologyStabilize k n R A 0) :=
  isIso_trivial_homology_zero k (slStabilize n R) A

/-- Unconditional `H_0` stability for `SL_n(R) → SL_N(R)` (`\label{prop:hs-slfc-compat}`). -/
theorem isIso_slHomologyStabilizeLe_zero (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (slHomologyStabilizeLe k h R A 0) :=
  isIso_trivial_homology_zero k (slStabilizeLe h R) A

/-- Unconditional `H_0` stability for `SL_n(R) → SL(R)` (`\label{prop:hs-slfc-compat}`). -/
theorem isIso_slHomologyToStable_zero (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (slHomologyToStable k n R A 0) :=
  isIso_trivial_homology_zero k (slToStable n R) A

/-- Multi-step `IsIso` transfer from step isomorphisms `slHomologyStabilize`
(`\label{prop:hs-slfc-compat}`). -/
theorem isIso_slHomologyStabilizeLe_of_step_isIso {k : Type u} [CommRing k] {R : Type u}
    [CommRing R] {A : Type u} [AddCommGroup A] [Module k A] {n N m : ℕ}
    (hstep : ∀ r : ℕ, n ≤ r → IsIso (slHomologyStabilize k r R A m)) (h : n ≤ N) :
    IsIso (slHomologyStabilizeLe k h R A m) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d with
  | zero =>
    change IsIso (slHomologyStabilizeLe k (le_refl n) R A m)
    rw [slHomologyStabilizeLe_refl]
    infer_instance
  | succ d ih =>
    have hle : n ≤ n + d := Nat.le_add_right n d
    have hcomp : slHomologyStabilizeLe k (Nat.le_add_right n (d + 1)) R A m =
        slHomologyStabilizeLe k hle R A m ≫ slHomologyStabilize k (n + d) R A m :=
      (slHomologyStabilizeLe_trans k hle (Nat.le_succ (n + d)) R A m).symm
    have hiso1 : IsIso (slHomologyStabilizeLe k hle R A m) := ih hle
    have hiso2 : IsIso (slHomologyStabilize k (n + d) R A m) := hstep (n + d) hle
    rw [hcomp]
    infer_instance

/-! ### 2. `SL_N(R)`-Transitivity, Tail-Frame Stabilizers, and Determinant-One Face Conjugators -/

/-- **Transitive `SL_N(R)`-Action on Tail-Ordered Split Frames**: over any commutative ring `R`
with `Ring.HasStableRange 2 R` and any `k, N : ℕ` satisfying `k = 0 ∨ k + 2 ≤ N`, `SL_N(R)` acts
transitively on `SplitUnimodularFrame k N R` (`\label{thm:hs-slfc-trans}`). -/
theorem exists_sl_splitFrameAct_eq_tailStdSplitFrame {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {k N : ℕ} (hk : k = 0 ∨ k + 2 ≤ N)
    (u : SplitUnimodularFrame k N R) :
    ∃ s : SpecialLinearGroup (Fin N) R,
      splitFrameAct s.toGL u = tailStdSplitFrame k N R (by omega) := by
  rcases hk with rfl | hk2
  · refine ⟨1, ?_⟩
    rw [map_one, splitFrameAct_one, splitUnimodularFrame_zero_eq N R u,
      splitUnimodularFrame_zero_eq N R (tailStdSplitFrame 0 N R _)]
  · obtain ⟨g, hg⟩ := exists_gl_splitFrameAct_eq_tailStdSplitFrame (Or.inr hk2) u
    let uMat : GL (Fin (N - k)) R :=
      TauCeti.stabilizeGL R (by omega : 1 ≤ N - k)
        (PaperLib.Algebra.KTheory.glOfUnits R (GeneralLinearGroup.det g)⁻¹)
    let d : GL (Fin N) R :=
      TauCeti.stabilizeGL R (Nat.sub_le N k) uMat
    have hd_stab : d ∈ tailStabilizerSubgroup k N R (by omega) := by
      rw [tailStabilizerSubgroup_eq_range_glStabilizeLe]
      exact ⟨uMat, rfl⟩
    have hdet : GeneralLinearGroup.det (d * g) = 1 := by
      rw [map_mul]
      dsimp only [d, uMat]
      rw [TauCeti.det_stabilizeGL, TauCeti.det_stabilizeGL,
        PaperLib.Algebra.KTheory.det_glOfUnits, inv_mul_cancel]
    have hdet_mat : ((d * g : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).det = 1 := by
      simpa only [GeneralLinearGroup.val_det_apply, Units.val_one] using congrArg Units.val hdet
    let s : SpecialLinearGroup (Fin N) R :=
      ⟨((d * g : GL (Fin N) R) : Matrix (Fin N) (Fin N) R), hdet_mat⟩
    refine ⟨s, ?_⟩
    have hs_toGL : s.toGL = d * g := Units.ext rfl
    rw [hs_toGL, splitFrameAct_mul, hg]
    exact hd_stab

/-- Stabilizer subgroup in `SL_N(R)` of `tailStdSplitFrame k N R hkn`
(`\label{def:hs-slfc-stab}`). -/
@[expose] def tailSLStabilizerSubgroup (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    Subgroup (SpecialLinearGroup (Fin N) R) :=
  (tailStabilizerSubgroup k N R hkn).comap SpecialLinearGroup.toGL

/-- Membership in `tailSLStabilizerSubgroup k N R hkn` (`\label{def:hs-slfc-stab}`). -/
@[scoped simp]
theorem mem_tailSLStabilizerSubgroup_iff {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {s : SpecialLinearGroup (Fin N) R} :
    s ∈ tailSLStabilizerSubgroup k N R hkn ↔
      splitFrameAct s.toGL (tailStdSplitFrame k N R hkn) = tailStdSplitFrame k N R hkn :=
  Iff.rfl

/-- **`SL_N(R)` Upper-Left Block Stabilizer Equality**: the stabilizer of `tailStdSplitFrame k N R`
in `SL_N(R)` equals the exact range of `slStabilizeLe (Nat.sub_le N k) R`
(`\label{thm:hs-slfc-stab}`). -/
theorem tailSLStabilizerSubgroup_eq_range_slStabilizeLe (k N : ℕ) (R : Type u) [CommRing R]
    (hkn : k ≤ N) :
    tailSLStabilizerSubgroup k N R hkn = (slStabilizeLe (Nat.sub_le N k) R).range := by
  refine le_antisymm (fun s hs ↦ ?_) ?_
  · have hs_gl : s.toGL ∈ tailStabilizerSubgroup k N R hkn := hs
    rw [tailStabilizerSubgroup_eq_range_glStabilizeLe] at hs_gl
    obtain ⟨g, hg⟩ := hs_gl
    have hdet : GeneralLinearGroup.det g = 1 := by
      rw [← TauCeti.det_stabilizeGL (Nat.sub_le N k) g, hg, SpecialLinearGroup.coeToGL_det]
    have hdet_mat : (g : Matrix (Fin (N - k)) (Fin (N - k)) R).det = 1 := by
      simpa only [GeneralLinearGroup.val_det_apply, Units.val_one] using congrArg Units.val hdet
    let h : SpecialLinearGroup (Fin (N - k)) R :=
      ⟨(g : Matrix (Fin (N - k)) (Fin (N - k)) R), hdet_mat⟩
    refine ⟨h, SpecialLinearGroup.toGL_injective ?_⟩
    rw [toGL_slStabilizeLe]
    have hh_toGL : h.toGL = g := Units.ext rfl
    rw [hh_toGL, hg]
  · rintro _ ⟨h, rfl⟩
    change (slStabilizeLe (Nat.sub_le N k) R h).toGL ∈ tailStabilizerSubgroup k N R hkn
    rw [toGL_slStabilizeLe, tailStabilizerSubgroup_eq_range_glStabilizeLe]
    exact ⟨h.toGL, rfl⟩

/-- Canonical multiplicative isomorphism `tailSLStabilizerSubgroup k N R hkn ≃* SL_{N - k}(R)`
whose inverse is `slStabilizeLe (Nat.sub_le N k) R` (`\label{def:hs-slfc-stab}`). -/
def tailSLStabilizerMulEquiv (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    tailSLStabilizerSubgroup k N R hkn ≃* SpecialLinearGroup (Fin (N - k)) R :=
  (MulEquiv.ofBijective
    ((slStabilizeLe (Nat.sub_le N k) R).codRestrict (tailSLStabilizerSubgroup k N R hkn) fun h ↦ by
      rw [tailSLStabilizerSubgroup_eq_range_slStabilizeLe]
      exact ⟨h, rfl⟩)
    ⟨fun _ _ hab ↦ slStabilizeLe_injective (Nat.sub_le N k) R (congrArg Subtype.val hab),
      fun ⟨s, hs⟩ ↦ by
        rw [tailSLStabilizerSubgroup_eq_range_slStabilizeLe] at hs
        obtain ⟨h, hh⟩ := hs
        exact ⟨h, Subtype.ext hh⟩⟩).symm

/-- `tailSLStabilizerMulEquiv.symm` embeds into `SL_N(R)` as `slStabilizeLe`
(`\label{thm:hs-slfc-stab}`). -/
@[scoped simp]
theorem coe_tailSLStabilizerMulEquiv_symm {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (h : SpecialLinearGroup (Fin (N - k)) R) :
    ((tailSLStabilizerMulEquiv k N R hkn).symm h : SpecialLinearGroup (Fin N) R) =
      slStabilizeLe (Nat.sub_le N k) R h := by
  rfl

private def diagSingleGL {N : ℕ} {R : Type u} [CommRing R] (c : Fin N) (u : Rˣ) : GL (Fin N) R where
  val := Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R))
  inv := Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c ((u⁻¹ : Rˣ) : R))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin N ↦
        Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R) i *
          Function.update (fun _ : Fin N ↦ (1 : R)) c ((u⁻¹ : Rˣ) : R) i) =
        fun _ ↦ (1 : R) := funext fun i ↦ by
      by_cases hi : i = c
      · subst hi
        simp
      · simp [hi]
    rw [hfun, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin N ↦
        Function.update (fun _ : Fin N ↦ (1 : R)) c ((u⁻¹ : Rˣ) : R) i *
          Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R) i) =
        fun _ ↦ (1 : R) := funext fun i ↦ by
      by_cases hi : i = c
      · subst hi
        simp
      · simp [hi]
    rw [hfun, Matrix.diagonal_one]

private theorem det_diagSingleGL {N : ℕ} {R : Type u} [CommRing R] (c : Fin N) (u : Rˣ) :
    GeneralLinearGroup.det (diagSingleGL c u) = u := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change (Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R))).det = (u : R)
  rw [Matrix.det_diagonal, Finset.prod_eq_single c
    (fun i _ hi ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp

private theorem diagSingleGL_mem_tailStabilizer {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (c : Fin N) (hc : c.val < N - k) (u : Rˣ) :
    diagSingleGL c u ∈ tailStabilizerSubgroup k N R hkn := by
  change splitFrameAct (diagSingleGL c u) (tailStdSplitFrame k N R hkn) =
    tailStdSplitFrame k N R hkn
  have hne : ∀ a : Fin k, (⟨N - 1 - a.val, by omega⟩ : Fin N) ≠ c := fun a h ↦ by
    have hv := congrArg Fin.val h
    dsimp only at hv
    have ha_lt := a.isLt
    omega
  ext a m
  · change (Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R)) *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [Matrix.mulVec_diagonal]
    by_cases hm : m = ⟨N - 1 - a.val, by omega⟩
    · subst hm
      simp [hne a]
    · simp [Pi.single_eq_of_ne hm]
  · change ((Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c ((u⁻¹ : Rˣ) : R)))ᵀ *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    by_cases hm : m = ⟨N - 1 - a.val, by omega⟩
    · subst hm
      simp [hne a]
    · simp [Pi.single_eq_of_ne hm]

private theorem diagSingleGL_comm_glStabilizeLe {m N : ℕ} {R : Type u} [CommRing R] (hm : m ≤ N)
    (c : Fin N) (hc : m ≤ c.val) (u : Rˣ) (h : GL (Fin m) R) :
    diagSingleGL c u * TauCeti.stabilizeGL R hm h =
      TauCeti.stabilizeGL R hm h * diagSingleGL c u := by
  apply Units.ext
  ext p q
  change (Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R)) *
      (TauCeti.stabilizeGL R hm h : Matrix (Fin N) (Fin N) R)) p q =
    ((TauCeti.stabilizeGL R hm h : Matrix (Fin N) (Fin N) R) *
      Matrix.diagonal (Function.update (fun _ : Fin N ↦ (1 : R)) c (u : R))) p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, TauCeti.coe_stabilizeGL_apply]
  by_cases hpq : p.val < m ∧ q.val < m
  · have hpc : p ≠ c := Fin.ne_of_val_ne (by omega)
    have hqc : q ≠ c := Fin.ne_of_val_ne (by omega)
    simp [hpq, hpc, hqc]
  · simp only [hpq, ↓reduceDIte, Matrix.one_apply]
    by_cases hpeq : p = q
    · subst hpeq
      simp
    · simp [hpeq]

/-- Determinant-one face conjugator `γ_i^{SL} ∈ SL_N(R)` built by multiplying `facePermMatrix` on
the right by the single-coordinate diagonal adjustment `diagSingleGL (N - 1 - k) (det γ_i)⁻¹`
(`\label{def:hs-slfc-face}`). -/
def faceSLMatrix {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) : SpecialLinearGroup (Fin N) R :=
  let γ : GL (Fin N) R := facePermMatrix R hk i
  let c : Fin N := ⟨N - 1 - k, by omega⟩
  let g : GL (Fin N) R := γ * diagSingleGL c (GeneralLinearGroup.det γ)⁻¹
  have hdet : GeneralLinearGroup.det g = 1 := by
    dsimp only [g]
    rw [map_mul, det_diagSingleGL, mul_inv_cancel]
  ⟨(g : Matrix (Fin N) (Fin N) R), by
    simpa only [GeneralLinearGroup.val_det_apply, Units.val_one] using congrArg Units.val hdet⟩

/-- `faceSLMatrix R hk i` sends `tailStdSplitFrame k N R` to the `i`-th face of
`tailStdSplitFrame (k + 1) N R` (`\label{thm:hs-slfc-face}`). -/
theorem splitFrameAct_faceSLMatrix {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) :
    splitFrameAct (faceSLMatrix R hk i).toGL (tailStdSplitFrame k N R (by omega)) =
      splitFrameFace i (tailStdSplitFrame (k + 1) N R hk) := by
  let γ : GL (Fin N) R := facePermMatrix R hk i
  let c : Fin N := ⟨N - 1 - k, by omega⟩
  have htoGL : (faceSLMatrix R hk i).toGL = γ * diagSingleGL c (GeneralLinearGroup.det γ)⁻¹ :=
    Units.ext rfl
  have hfix : splitFrameAct (diagSingleGL c (GeneralLinearGroup.det γ)⁻¹)
      (tailStdSplitFrame k N R (by omega)) = tailStdSplitFrame k N R (by omega) :=
    diagSingleGL_mem_tailStabilizer (by omega) c (by
      dsimp only [c]
      omega) (GeneralLinearGroup.det γ)⁻¹
  rw [htoGL, splitFrameAct_mul, hfix]
  exact splitFrameAct_facePermMatrix R hk i

/-- `faceSLMatrix R hk i` commutes pointwise with `slStabilizeLe (Nat.sub_le N (k + 1)) R h` for
every `h ∈ SL_{N - (k + 1)}(R)` (`\label{thm:hs-slfc-face}`). -/
theorem faceSLMatrix_comm_slStabilizeLe {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) (h : SpecialLinearGroup (Fin (N - (k + 1))) R) :
    faceSLMatrix R hk i * slStabilizeLe (Nat.sub_le N (k + 1)) R h =
      slStabilizeLe (Nat.sub_le N (k + 1)) R h * faceSLMatrix R hk i := by
  apply SpecialLinearGroup.toGL_injective
  rw [map_mul, map_mul, toGL_slStabilizeLe]
  let γ : GL (Fin N) R := facePermMatrix R hk i
  let c : Fin N := ⟨N - 1 - k, by omega⟩
  let D : GL (Fin N) R := diagSingleGL c (GeneralLinearGroup.det γ)⁻¹
  have htoGL : (faceSLMatrix R hk i).toGL = γ * D := Units.ext rfl
  have hcommγ : γ * TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h.toGL =
      TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h.toGL * γ :=
    facePermMatrix_comm_glStabilizeLe R hk i h.toGL
  have hcommD : D * TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h.toGL =
      TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h.toGL * D :=
    diagSingleGL_comm_glStabilizeLe (Nat.sub_le N (k + 1)) c (by
      dsimp only [c]
      omega) (GeneralLinearGroup.det γ)⁻¹ h.toGL
  rw [htoGL, mul_assoc, hcommD, ← mul_assoc, hcommγ, mul_assoc]

/-! ### 3. `SL_N(R)`-Equivariant Split-Frame Chains and Induced-Module Isomorphism -/

/-- `SL_N(R)`-representation on integral split `k`-frame chains `ℤ[SplitUnimodularFrame k N R]`
obtained by restricting `splitFrameRep R N k` along `SpecialLinearGroup.toGL`
(`\label{def:hs-slfc-rep}`). -/
@[expose] def splitFrameSLRep (R : Type) [CommRing R] (N k : ℕ) :
    Rep ℤ (SpecialLinearGroup (Fin N) R) :=
  Rep.res SpecialLinearGroup.toGL (splitFrameRep R N k)

/-- `SL_N(R)`-equivariant `i`-th face morphism
`splitFrameSLRep R N (k + 1) ⟶ splitFrameSLRep R N k` (`\label{def:hs-slfc-rep}`). -/
@[expose] def splitFrameSLFaceRep (R : Type) [CommRing R] (N k : ℕ) (i : Fin (k + 1)) :
    splitFrameSLRep R N (k + 1) ⟶ splitFrameSLRep R N k :=
  (Rep.resFunctor SpecialLinearGroup.toGL).map (splitFrameFaceRep R N k i)

/-- `SL_N(R)`-equivariant boundary morphism
`splitFrameSLRep R N (k + 1) ⟶ splitFrameSLRep R N k` (`\label{def:hs-slfc-rep}`). -/
@[expose] def splitFrameSLBoundaryRep (R : Type) [CommRing R] (N k : ℕ) :
    splitFrameSLRep R N (k + 1) ⟶ splitFrameSLRep R N k :=
  (Rep.resFunctor SpecialLinearGroup.toGL).map (splitFrameBoundaryRep R N k)

/-- Underlying linear map of `splitFrameSLFaceRep R N k i` (`\label{def:hs-slfc-rep}`). -/
@[scoped simp]
theorem splitFrameSLFaceRep_hom_apply (R : Type) [CommRing R] (N k : ℕ) (i : Fin (k + 1))
    (z : SplitUnimodularFrame (k + 1) N R →₀ ℤ) :
    (splitFrameSLFaceRep R N k i).hom z = Finsupp.lmapDomain ℤ ℤ (splitFrameFace i) z :=
  rfl

/-- Underlying linear map of `splitFrameSLBoundaryRep R N k` (`\label{def:hs-slfc-rep}`). -/
@[scoped simp]
theorem splitFrameSLBoundaryRep_hom_apply (R : Type) [CommRing R] (N k : ℕ)
    (z : SplitUnimodularFrame (k + 1) N R →₀ ℤ) :
    (splitFrameSLBoundaryRep R N k).hom z = splitFrameBoundary k N R z :=
  rfl

/-- `splitFrameSLBoundaryRep` is the alternating sum of `splitFrameSLFaceRep`
(`\label{def:hs-slfc-rep}`). -/
theorem splitFrameSLBoundaryRep_eq_sum_faceRep (R : Type) [CommRing R] (N k : ℕ) :
    splitFrameSLBoundaryRep R N k =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • splitFrameSLFaceRep R N k i := by
  change (Rep.resFunctor SpecialLinearGroup.toGL).map (splitFrameBoundaryRep R N k) =
    ∑ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • (Rep.resFunctor SpecialLinearGroup.toGL).map (splitFrameFaceRep R N k i)
  rw [splitFrameBoundaryRep_eq_sum_faceRep, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Functor.map_zsmul]

/-- Boundary composition vanishes in `Rep ℤ (SL_N(R))`: `∂_{k + 1} ≫ ∂_k = 0`
(`\label{def:hs-slfc-rep}`). -/
theorem splitFrameSLBoundaryRep_comp (R : Type) [CommRing R] (N k : ℕ) :
    splitFrameSLBoundaryRep R N (k + 1) ≫ splitFrameSLBoundaryRep R N k = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
  change splitFrameBoundary k N R (splitFrameBoundary (k + 1) N R (Finsupp.single u c)) = 0
  rw [← LinearMap.comp_apply, splitFrameBoundary_comp_boundary]
  rfl

/-- Augmented `SL_N(R)`-equivariant split-frame chain complex in `Rep ℤ (SL_N(R))`
(`\label{def:hs-slfc-rep}`). -/
@[expose] def splitFrameSLChainComplex (R : Type) [CommRing R] (N : ℕ) :
    ChainComplex (Rep ℤ (SpecialLinearGroup (Fin N) R)) ℕ :=
  ChainComplex.of (fun k ↦ splitFrameSLRep R N k) (fun k ↦ splitFrameSLBoundaryRep R N k)
    (splitFrameSLBoundaryRep_comp R N)

private theorem indResHomEquiv_symm_mk {G H : Type} [Group G] [Group H] (φ : G →* H)
    (A : Rep ℤ G) (B : Rep ℤ H) (f : A ⟶ Rep.res φ B) (h : H) (a : A) :
    ((Rep.indResHomEquiv φ A B).symm f).hom (Representation.IndV.mk φ A.ρ h a) =
      B.ρ h⁻¹ (f.hom a) := by
  have h1 := Rep.hom_comm_apply ((Rep.indResHomEquiv φ A B).symm f) h⁻¹
    (Representation.IndV.mk φ A.ρ 1 a)
  rw [Representation.ind_mk, inv_inv, one_mul] at h1
  have h2 : ((Rep.indResHomEquiv φ A B).symm f).hom (Representation.IndV.mk φ A.ρ 1 a) =
      f.hom a :=
    congrArg (fun ψ : A ⟶ Rep.res φ B ↦ ψ.hom a) ((Rep.indResHomEquiv φ A B).apply_symm_apply f)
  rw [h1, h2]

/-- **Orbit-Stabilizer Induced Representation Isomorphism for `SL_N(R)`**: whenever
`Ring.HasStableRange 2 R` and `k = 0 ∨ k + 2 ≤ N`, the `SL_N(R)`-module `splitFrameSLRep R N k` is
canonically isomorphic to `Ind_{Stab_{SL}(tailStdSplitFrame k)}^{SL_N(R)} ℤ`
(`\label{thm:hs-slfc-induced}`). -/
def splitFrameSLRepIsoInd (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {k N : ℕ}
    (hk : k = 0 ∨ k + 2 ≤ N) :
    Rep.ind (tailSLStabilizerSubgroup k N R (by omega)).subtype
        (Rep.trivial ℤ (tailSLStabilizerSubgroup k N R (by omega)) ℤ) ≅
      splitFrameSLRep R N k := by
  let H := tailSLStabilizerSubgroup k N R (by omega)
  let e0 := tailStdSplitFrame k N R (by omega)
  let toFunRep : Rep.ind H.subtype (Rep.trivial ℤ H ℤ) ⟶ splitFrameSLRep R N k :=
    (Rep.indResHomEquiv H.subtype (Rep.trivial ℤ H ℤ) (splitFrameSLRep R N k)).symm
      (Rep.ofHom
        ⟨Finsupp.lsingle e0, fun s ↦ by
          refine LinearMap.ext fun c ↦ ?_
          change Finsupp.single e0 c =
            splitFrameChainAct k N (s : SpecialLinearGroup (Fin N) R).toGL (Finsupp.single e0 c)
          rw [splitFrameChainAct_single, s.2]⟩)
  have hto_mk : ∀ (s : SpecialLinearGroup (Fin N) R) (c : ℤ),
      toFunRep.hom (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ s c) =
        Finsupp.single (splitFrameAct s⁻¹.toGL e0) c := fun s c ↦ by
    rw [indResHomEquiv_symm_mk]
    change splitFrameChainAct k N s⁻¹.toGL (Finsupp.single e0 c) = _
    rw [splitFrameChainAct_single]
  let invMap : (SplitUnimodularFrame k N R →₀ ℤ) →ₗ[ℤ]
      Representation.IndV H.subtype (Rep.trivial ℤ H ℤ).ρ :=
    Finsupp.lsum ℤ fun u ↦
      Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ
        (Classical.choose (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u))
  have hinv_single : ∀ (u : SplitUnimodularFrame k N R) (c : ℤ),
      invMap (Finsupp.single u c) =
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ
          (Classical.choose (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)) c := fun u c ↦
    Finsupp.lsum_single _ _ u c
  have hinv_well : ∀ (u : SplitUnimodularFrame k N R) (s : SpecialLinearGroup (Fin N) R) (c : ℤ),
      splitFrameAct s.toGL u = e0 →
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ s c =
          invMap (Finsupp.single u c) := fun u s c hsu ↦ by
    let s₀ := Classical.choose (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
    have hs₀ : splitFrameAct s₀.toGL u = e0 :=
      Classical.choose_spec (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
    have hmem : s * s₀⁻¹ ∈ H := by
      change splitFrameAct (s * s₀⁻¹).toGL e0 = e0
      rw [map_mul, map_inv, ← hs₀, ← splitFrameAct_mul, mul_assoc, inv_mul_cancel, mul_one,
        hsu, hs₀]
    let hsub : H := ⟨s * s₀⁻¹, hmem⟩
    have hgs : (hsub : SpecialLinearGroup (Fin N) R) * s₀ = s := by
      change s * s₀⁻¹ * s₀ = s
      group
    rw [hinv_single, ← hgs]
    have hcoinv := Representation.Coinvariants.mk_self_apply (ρ := Representation.tprod
      ((Representation.leftRegular ℤ (SpecialLinearGroup (Fin N) R)).comp H.subtype)
      (Rep.trivial ℤ H ℤ).ρ) hsub (MonoidAlgebra.single s₀ (1 : ℤ) ⊗ₜ[ℤ] c)
    simpa [Representation.IndV.mk, Representation.ofMulAction_single] using hcoinv
  let invRep : splitFrameSLRep R N k ⟶ Rep.ind H.subtype (Rep.trivial ℤ H ℤ) :=
    Rep.ofHom
      ⟨invMap, fun s ↦ by
        refine Finsupp.lhom_ext fun u c ↦ ?_
        let s₀ := Classical.choose (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
        have hs₀ : splitFrameAct s₀.toGL u = e0 :=
          Classical.choose_spec (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
        change invMap (splitFrameChainAct k N s.toGL (Finsupp.single u c)) =
          (Rep.ind H.subtype (Rep.trivial ℤ H ℤ)).ρ s (invMap (Finsupp.single u c))
        rw [splitFrameChainAct_single]
        rw [← hinv_well (splitFrameAct s.toGL u) (s₀ * s⁻¹) c (by
          rw [map_mul, map_inv, ← splitFrameAct_mul, mul_assoc, inv_mul_cancel, mul_one, hs₀]),
          hinv_single]
        exact (Representation.ind_mk H.subtype (Rep.trivial ℤ H ℤ).ρ s s₀ c).symm⟩
  exact
    { hom := toFunRep
      inv := invRep
      hom_inv_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (Representation.IndV.hom_ext _ _ fun s ↦ LinearMap.ext fun c ↦ ?_))
        change invMap (toFunRep.hom
          (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ s c)) = _
        rw [hto_mk]
        exact (hinv_well (splitFrameAct s⁻¹.toGL e0) s c (by
          rw [← splitFrameAct_mul, ← map_mul, mul_inv_cancel, map_one, splitFrameAct_one])).symm
      inv_hom_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
        let s₀ := Classical.choose (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
        have hs₀ : splitFrameAct s₀.toGL u = e0 :=
          Classical.choose_spec (exists_sl_splitFrameAct_eq_tailStdSplitFrame hk u)
        change toFunRep.hom (invMap (Finsupp.single u c)) = Finsupp.single u c
        rw [hinv_single, hto_mk, ← hs₀, ← splitFrameAct_mul, ← map_mul, inv_mul_cancel, map_one,
          splitFrameAct_one] }

/-- Evaluation of `(splitFrameSLRepIsoInd R hk).hom` on `IndV.mk s c`
(`\label{thm:hs-slfc-induced}`). -/
theorem splitFrameSLRepIsoInd_hom_mk (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {k N : ℕ}
    (hk : k = 0 ∨ k + 2 ≤ N) (s : SpecialLinearGroup (Fin N) R) (c : ℤ) :
    (splitFrameSLRepIsoInd R hk).hom.hom
        (Representation.IndV.mk (tailSLStabilizerSubgroup k N R (by omega)).subtype
          (Rep.trivial ℤ (tailSLStabilizerSubgroup k N R (by omega)) ℤ).ρ s c) =
      Finsupp.single (splitFrameAct s⁻¹.toGL (tailStdSplitFrame k N R (by omega))) c := by
  change ((Rep.indResHomEquiv _ _ _).symm _).hom _ = _
  rw [indResHomEquiv_symm_mk]
  change splitFrameChainAct k N s⁻¹.toGL (Finsupp.single _ c) = _
  rw [splitFrameChainAct_single]

/-! ### 4. Shapiro Identification and `E^1`-Differential Computation -/

/-- Canonical `SL_{N - p}(R)`-equivariant unit morphism sending `c : ℤ` to the single chain on
`tailStdSplitFrame p N R` (`\label{def:hs-slfc-shapiro}`). -/
@[expose] def tailStdSLUnitHom (R : Type) [CommRing R] (N p : ℕ) (hpN : p ≤ N) :
    Rep.trivial ℤ (SpecialLinearGroup (Fin (N - p)) R) ℤ ⟶
      Rep.res (slStabilizeLe (Nat.sub_le N p) R) (splitFrameSLRep R N p) :=
  Rep.ofHom
    ⟨Finsupp.lsingle (tailStdSplitFrame p N R hpN), fun h ↦ by
      refine LinearMap.ext fun c ↦ ?_
      change Finsupp.single (tailStdSplitFrame p N R hpN) c =
        splitFrameChainAct p N (slStabilizeLe (Nat.sub_le N p) R h).toGL
          (Finsupp.single (tailStdSplitFrame p N R hpN) c)
      rw [splitFrameChainAct_single]
      have hmem : slStabilizeLe (Nat.sub_le N p) R h ∈ tailSLStabilizerSubgroup p N R hpN := by
        rw [← coe_tailSLStabilizerMulEquiv_symm hpN h]
        exact ((tailSLStabilizerMulEquiv p N R hpN).symm h).2
      exact congrArg (fun u ↦ Finsupp.single u c) hmem.symm⟩

/-- Evaluation of `tailStdSLUnitHom` on `c : ℤ` (`\label{def:hs-slfc-shapiro}`). -/
@[scoped simp]
theorem tailStdSLUnitHom_apply (R : Type) [CommRing R] (N p : ℕ) (hpN : p ≤ N) (c : ℤ) :
    (tailStdSLUnitHom R N p hpN).hom c = Finsupp.single (tailStdSplitFrame p N R hpN) c :=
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

/-- **Shapiro Identification for `SL_N(R)` Split-Frame Chains**: for any commutative ring `R` with
`Ring.HasStableRange 2 R` and `p = 0 ∨ p + 2 ≤ N`, the vertical homology
`H_q(SL_N(R), splitFrameSLRep R N p)` is canonically isomorphic to `H_q(SL_{N - p}(R), ℤ)`
(`\label{def:hs-slfc-shapiro}`). -/
def splitFrameSLShapiroIso (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    (N p q : ℕ) (hp : p = 0 ∨ p + 2 ≤ N) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin (N - p)) R) ℤ) q ≅
      groupHomology (splitFrameSLRep R N p) q :=
  (mulEquivHomologyIso (tailSLStabilizerMulEquiv p N R (by omega)).symm q).trans <|
    (groupHomology.indIso (tailSLStabilizerSubgroup p N R (by omega))
      (Rep.trivial ℤ (tailSLStabilizerSubgroup p N R (by omega)) ℤ) q).symm.trans <|
      repIsoHomologyIso (splitFrameSLRepIsoInd R hp) q

/-- Explicit `groupHomology.map` description of `(splitFrameSLShapiroIso R N p q hp).hom` via
`slStabilizeLe` and `tailStdSLUnitHom` (`\label{thm:hs-slfc-shapiro-hom}`). -/
theorem splitFrameSLShapiroIso_hom (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    (N p q : ℕ) (hp : p = 0 ∨ p + 2 ≤ N) :
    (splitFrameSLShapiroIso R N p q hp).hom =
      groupHomology.map (slStabilizeLe (Nat.sub_le N p) R)
        (tailStdSLUnitHom R N p (by omega)) q := by
  dsimp only [splitFrameSLShapiroIso, Iso.trans_hom, Iso.symm_hom, mulEquivHomologyIso,
    repIsoHomologyIso]
  rw [TauCeti.groupHomology.indIso_inv.{0}, ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ q
  · exact MonoidHom.ext fun h ↦ coe_tailSLStabilizerMulEquiv_symm (by omega) h
  · refine LinearMap.ext fun c ↦ ?_
    let H := tailSLStabilizerSubgroup p N R (by omega)
    have hunit : ((Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).unit.app
        (Rep.trivial ℤ H ℤ)).hom c =
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c := rfl
    change (splitFrameSLRepIsoInd R hp).hom.hom
        (((Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).unit.app (Rep.trivial ℤ H ℤ)).hom c) =
      Finsupp.single (tailStdSplitFrame p N R (by omega)) c
    rw [hunit, splitFrameSLRepIsoInd_hom_mk, inv_one, map_one, splitFrameAct_one]

private theorem groupHomology_map_id_add {G : Type} [Group G] {A B : Rep ℤ G}
    (f g : A ⟶ B) (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (f + g) q =
      groupHomology.map (MonoidHom.id G) (B := B) f q +
        groupHomology.map (MonoidHom.id G) (B := B) g q := by
  have h : ∀ φ : A ⟶ B, groupHomology.map (MonoidHom.id G) (B := B) φ q =
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q).map
        ((groupHomology.chainsFunctor ℤ G).map φ) := fun _ ↦ rfl
  rw [h (f + g), h f, h g, Functor.map_add, Functor.map_add]
  rfl

private theorem groupHomology_map_id_zero {G : Type} [Group G] {A B : Rep ℤ G} (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (0 : A ⟶ B) q = 0 := by
  have h : ∀ φ : A ⟶ B, groupHomology.map (MonoidHom.id G) (B := B) φ q =
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q).map
        ((groupHomology.chainsFunctor ℤ G).map φ) := fun _ ↦ rfl
  rw [h 0, Functor.map_zero, Functor.map_zero]
  rfl

private theorem groupHomology_map_id_zsmul {G : Type} [Group G] {A B : Rep ℤ G}
    (c : ℤ) (f : A ⟶ B) (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (c • f) q =
      c • groupHomology.map (MonoidHom.id G) (B := B) f q := by
  have h : ∀ φ : A ⟶ B, groupHomology.map (MonoidHom.id G) (B := B) φ q =
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q).map
        ((groupHomology.chainsFunctor ℤ G).map φ) := fun _ ↦ rfl
  rw [h (c • f), h f, Functor.map_zsmul, Functor.map_zsmul]
  rfl

private theorem groupHomology_map_id_sum {G : Type} [Group G] {A B : Rep ℤ G} {ι : Type}
    (s : Finset ι) (f : ι → (A ⟶ B)) (q : ℕ) :
    groupHomology.map (MonoidHom.id G) (B := B) (∑ i ∈ s, f i) q =
      ∑ i ∈ s, groupHomology.map (MonoidHom.id G) (B := B) (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, groupHomology_map_id_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, groupHomology_map_id_add, ih]

private theorem sum_neg_one_pow_fin (p : ℕ) :
    (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even p then 1 else 0 := by
  induction p with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by
        have ⟨m, hm⟩ := hk
        intro ⟨n, hn⟩
        omega
      have ⟨m, hm⟩ := hk
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by
        rw [hm, ← two_mul, pow_succ, pow_mul]
        norm_num
      simp only [Fin.val_last, hk, hnot, ↓reduceIte, hpow]
      ring
    · have hev : Even (k + 1) := by
        rcases Nat.even_or_odd k with he | ⟨m, hm⟩
        · exact absurd he hk
        · exact ⟨m + 1, by omega⟩
      have ⟨m, hm⟩ := hev
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [hm, ← two_mul, pow_mul]
        norm_num
      simp only [Fin.val_last, hk, hev, ↓reduceIte, hpow]
      ring

private theorem splitFrameSLFaceRep_homologyMap (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {N p : ℕ} (hpN : p + 3 ≤ N) (q : ℕ) (i : Fin (p + 1)) :
    (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
          (splitFrameSLFaceRep R N p i) q =
      slHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
        (splitFrameSLShapiroIso R N p q (Or.inr (by omega))).hom := by
  rw [splitFrameSLShapiroIso_hom, splitFrameSLShapiroIso_hom]
  change groupHomology.map (slStabilizeLe (Nat.sub_le N (p + 1)) R)
        (tailStdSLUnitHom R N (p + 1) (by omega)) q ≫
      groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (splitFrameSLFaceRep R N p i) q =
    groupHomology.map (slStabilizeLe (by omega : N - (p + 1) ≤ N - p) R)
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
          Rep.trivial ℤ (SpecialLinearGroup (Fin (N - (p + 1))) R) ℤ ⟶
            Rep.res (slStabilizeLe (by omega : N - (p + 1) ≤ N - p) R)
              (Rep.trivial ℤ (SpecialLinearGroup (Fin (N - p)) R) ℤ)) q ≫
      groupHomology.map (slStabilizeLe (Nat.sub_le N p) R)
        (tailStdSLUnitHom R N p (by omega)) q
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  let γ : SpecialLinearGroup (Fin N) R := faceSLMatrix R (by omega : p + 1 ≤ N) i
  refine groupHomology.map_eq_of_conj γ (fun h ↦ ?_) (fun c ↦ ?_) q
  · change slStabilizeLe (Nat.sub_le N (p + 1)) R h =
      γ * slStabilizeLe (Nat.sub_le N p) R
        (slStabilizeLe (by omega : N - (p + 1) ≤ N - p) R h) * γ⁻¹
    have hcomp : slStabilizeLe (Nat.sub_le N p) R
        (slStabilizeLe (by omega : N - (p + 1) ≤ N - p) R h) =
        slStabilizeLe (Nat.sub_le N (p + 1)) R h := by
      rw [← MonoidHom.comp_apply, slStabilizeLe_trans]
    rw [hcomp, faceSLMatrix_comm_slStabilizeLe R (by omega) i h, mul_assoc, mul_inv_cancel,
      mul_one]
  · change Finsupp.lmapDomain ℤ ℤ (splitFrameFace i)
        (Finsupp.single (tailStdSplitFrame (p + 1) N R (by omega)) c) =
      splitFrameChainAct p N γ.toGL (Finsupp.single (tailStdSplitFrame p N R (by omega)) c)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, splitFrameChainAct_single,
      splitFrameAct_faceSLMatrix R (by omega) i]

private theorem splitFrameSLFaceRep_homologyMap_zero (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N : ℕ} (hN : 3 ≤ N) (q : ℕ) :
    (splitFrameSLShapiroIso R N 1 q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
          (splitFrameSLFaceRep R N 0 0) q =
      slHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ q ≫
        (splitFrameSLShapiroIso R N 0 q (Or.inl rfl)).hom := by
  rw [splitFrameSLShapiroIso_hom, splitFrameSLShapiroIso_hom]
  change groupHomology.map (slStabilizeLe (Nat.sub_le N 1) R)
        (tailStdSLUnitHom R N 1 (by omega)) q ≫
      groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (splitFrameSLFaceRep R N 0 0) q =
    groupHomology.map (slStabilizeLe (by omega : N - 1 ≤ N - 0) R)
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
          Rep.trivial ℤ (SpecialLinearGroup (Fin (N - 1)) R) ℤ ⟶
            Rep.res (slStabilizeLe (by omega : N - 1 ≤ N - 0) R)
              (Rep.trivial ℤ (SpecialLinearGroup (Fin (N - 0)) R) ℤ)) q ≫
      groupHomology.map (slStabilizeLe (Nat.sub_le N 0) R)
        (tailStdSLUnitHom R N 0 (by omega)) q
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ q
  · exact (slStabilizeLe_trans (by omega : N - 1 ≤ N - 0) (Nat.sub_le N 0) R).symm
  · refine LinearMap.ext fun c ↦ ?_
    change Finsupp.lmapDomain ℤ ℤ (splitFrameFace 0)
        (Finsupp.single (tailStdSplitFrame 1 N R (by omega)) c) =
      Finsupp.single (tailStdSplitFrame 0 N R (by omega)) c
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    ext a
    · exact Fin.elim0 a
    · exact Fin.elim0 a

/-- **Degree-Zero `E^1`-Differential for `SL_N(R)`**: for `3 ≤ N`, under `splitFrameSLShapiroIso`,
`d^1_{0, q}` induced by `splitFrameSLBoundaryRep R N 0` coincides with
`slHomologyStabilizeLe (N - 1 ≤ N)` (`\label{thm:hs-slfc-d1}`). -/
theorem splitFrameSLBoundaryRep_homologyMap_zero (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N : ℕ} (hN : 3 ≤ N) (q : ℕ) :
    (splitFrameSLShapiroIso R N 1 q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
          (splitFrameSLBoundaryRep R N 0) q =
      slHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ q ≫
        (splitFrameSLShapiroIso R N 0 q (Or.inl rfl)).hom := by
  rw [splitFrameSLBoundaryRep_eq_sum_faceRep, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact splitFrameSLFaceRep_homologyMap_zero R hN q

/-- **Odd `E^1`-Differential Vanishing for `SL_N(R)`**: for odd `p` with `p + 3 ≤ N`, the induced
map `d^1_{p, q} = H_q(SL_N(R), ∂_p)` vanishes identically (`\label{thm:hs-slfc-d1}`). -/
theorem splitFrameSLBoundaryRep_homologyMap_eq_zero_of_odd (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : p + 3 ≤ N) (hodd : Odd p) (q : ℕ) :
    groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
      (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p) q = 0 := by
  have hcomp : (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
      groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p) q = 0 := by
    rw [splitFrameSLBoundaryRep_eq_sum_faceRep, groupHomology_map_id_sum, Preadditive.comp_sum]
    have hterm : ∀ i : Fin (p + 1),
        (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
          groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
            (B := splitFrameSLRep R N p)
            ((-1 : ℤ) ^ (i : ℕ) • splitFrameSLFaceRep R N p i) q =
          (-1 : ℤ) ^ (i : ℕ) •
            (slHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
              (splitFrameSLShapiroIso R N p q (Or.inr (by omega))).hom) := fun i ↦ by
      rw [groupHomology_map_id_zsmul, Preadditive.comp_zsmul,
        splitFrameSLFaceRep_homologyMap R hpN q i]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, sum_neg_one_pow_fin]
    simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, zero_smul]
  rw [← Category.id_comp (groupHomology.map _ (B := splitFrameSLRep R N p) _ _),
    ← (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).inv_hom_id,
    Category.assoc, hcomp, Limits.comp_zero]

/-- **Even `E^1`-Differential Identification for `SL_N(R)`**: for even `p` with `p + 3 ≤ N`, under
`splitFrameSLShapiroIso`, `d^1_{p, q} = H_q(SL_N(R), ∂_p)` coincides with
`slHomologyStabilizeLe (N - (p + 1) ≤ N - p)` (`\label{thm:hs-slfc-d1}`). -/
theorem splitFrameSLBoundaryRep_homologyMap_of_even (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : p + 3 ≤ N) (heven : Even p) (q : ℕ) :
    (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
        groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
          (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p) q =
      slHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
        (splitFrameSLShapiroIso R N p q (by
          rcases Nat.eq_zero_or_pos p with rfl | _
          · exact Or.inl rfl
          · exact Or.inr (by omega))).hom := by
  rcases Nat.eq_zero_or_pos p with rfl | _
  · exact splitFrameSLBoundaryRep_homologyMap_zero R (by omega) q
  · rw [splitFrameSLBoundaryRep_eq_sum_faceRep, groupHomology_map_id_sum, Preadditive.comp_sum]
    have hterm : ∀ i : Fin (p + 1),
        (splitFrameSLShapiroIso R N (p + 1) q (Or.inr (by omega))).hom ≫
          groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
            (B := splitFrameSLRep R N p)
            ((-1 : ℤ) ^ (i : ℕ) • splitFrameSLFaceRep R N p i) q =
          (-1 : ℤ) ^ (i : ℕ) •
            (slHomologyStabilizeLe ℤ (by omega : N - (p + 1) ≤ N - p) R ℤ q ≫
              (splitFrameSLShapiroIso R N p q (Or.inr (by omega))).hom) := fun i ↦ by
      rw [groupHomology_map_id_zsmul, Preadditive.comp_zsmul,
        splitFrameSLFaceRep_homologyMap R hpN q i]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, sum_neg_one_pow_fin]
    simp only [heven, ↓reduceIte, one_smul]

/-- Concrete verification over `ℤ` exercising `faceSLMatrix`, `splitFrameAct_faceSLMatrix`,
`faceSLMatrix_comm_slStabilizeLe`, `tailSLStabilizerSubgroup_eq_range_slStabilizeLe`, and
`slHomologyStabilize_comp_slToGLHomology` (`\label{prop:hs-slfc-ground}`). -/
theorem specialLinearFrames_ground_int :
    splitFrameAct (faceSLMatrix (k := 1) (N := 4) ℤ (by omega) 0).toGL
        (tailStdSplitFrame 1 4 ℤ (by omega)) =
      splitFrameFace 0 (tailStdSplitFrame 2 4 ℤ (by omega)) ∧
      (faceSLMatrix (k := 1) (N := 4) ℤ (by omega) 0 *
          slStabilizeLe (by omega : 2 ≤ 4) ℤ 1 =
        slStabilizeLe (by omega : 2 ≤ 4) ℤ 1 *
          faceSLMatrix (k := 1) (N := 4) ℤ (by omega) 0) ∧
      tailSLStabilizerSubgroup 1 4 ℤ (by omega) = (slStabilizeLe (by omega : 3 ≤ 4) ℤ).range ∧
      slHomologyStabilize ℤ 3 ℤ ℤ 1 ≫ slToGLHomology ℤ 4 ℤ ℤ 1 =
        slToGLHomology ℤ 3 ℤ ℤ 1 ≫
          groupHomology.map (TauCeti.stabilizeGL ℤ (Nat.le_succ 3))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
              trivialGLRep ℤ 3 ℤ ℤ ⟶
                Rep.res (TauCeti.stabilizeGL ℤ (Nat.le_succ 3)) (trivialGLRep ℤ 4 ℤ ℤ)) 1 :=
  ⟨splitFrameAct_faceSLMatrix ℤ (by omega) 0,
    faceSLMatrix_comm_slStabilizeLe ℤ (by omega) 0 1,
    tailSLStabilizerSubgroup_eq_range_slStabilizeLe 1 4 ℤ (by omega),
    slHomologyStabilize_comp_slToGLHomology ℤ 3 ℤ ℤ 1⟩

end PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames
