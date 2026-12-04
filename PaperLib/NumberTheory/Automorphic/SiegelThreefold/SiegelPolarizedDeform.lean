/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKodairaSpencer
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelModuliStack

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarized Abelian-Surface Deformations, Norman--Oort Symmetry, and Level-$M$ Tangent Bound

Develops the non-CM scheme-level deformation theory of principally polarized abelian varieties
(specifically abelian surfaces $g = 2$) with level-$M$ structure over fields of characteristic not
dividing $2M$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gluing Atlas & Kodaira--Spencer Injectivity**: `SiegelTrivAut`, `SiegelDeformAtlas`,
   `transitionAut`, and `isCoboundary_iff_iso_trivial` (exact injectivity up to pointed isomorphism
   of deformations of $(A, 0)$ via `Scheme.OpenCover.glueMorphisms` and
   `siegelZeroSectionTranslateIso`).
2. **Square-Zero Units & Atiyah / $\mathrm{d}\log$ Čech $2$-Cocycle**: `siegelSqZeroUnit`,
   `siegelDlogObstruction`, `siegelLineBundleLift_cocycle_iff`, and
   `siegelLineBundleObstruction_isCocycle` in every characteristic.
3. **Norman--Oort Symmetry Obstruction & $\mathrm{Sym}^2$ Dimension**: `siegelSymMatrixSubmodule`,
   `siegelAltMatrixSubmodule`, `siegelPolarizationObstructionMap`, `siegelSymMatrix_finrank`
   ($\dim_k \mathrm{Sym}^2_g(k) = g(g + 1)/2$, $3$ for $g = 2$, $6$ for $g = 3$), direct-sum
   splitting when $2 \in k^\times$, bridge to `modStackSymSubmodule` and Grothendieck--Messing
   isotropy, and coordinate-free `siegelPolSymSubmodule A pol`.
4. **Étale Level-$M$ Rigidity & Unconditional Tangent Bound**: étale $[M]_A$ and $A[M]$ with unique
   infinitesimal lifts (`siegelUniqueLiftTorsionOfSqZero`), zero-section translation rigidity,
   Serre rigidity ($-1 \not\equiv 1 \pmod{M}$ for $M \ge 3$), and unconditional tangent bounds
   `siegelPolarizedTangent_finrank_le` and `siegelSurfacePolarizedTangent_finrank_le_three`
   (`Module.Finite k M` and `Module.finrank k M ≤ 3` with no prior finiteness hypothesis).

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, Ch. I, ISBN 978-3-662-02632-8,
  doi:10.1007/978-3-662-02632-8, MR1083353, Zbl 0744.14031.
* P. Norman and F. Oort, *Moduli of abelian varieties*, Ann. of Math. (2) **112** (1980), no. 2,
  413--439, doi:10.2307/1971152, MR0595202, Zbl 0483.14010.
* F. Oort, *Finite group schemes, local moduli for abelian varieties, and lifting problems*,
  Compositio Math. **23** (1971), no. 3, 265--296, MR0301026, Zbl 0223.14024.
* W. Messing, *The Crystals Associated to Barsotti-Tate Groups: With Applications to Abelian
  Schemes*, Lecture Notes in Math. **264**, Springer-Verlag, Berlin, 1972, ISBN
  978-3-540-05840-3, doi:10.1007/BFb0058301, MR0347836, Zbl 0243.14013.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Stud. Math. **5**, Oxford Univ. Press,
  London, 1970, MR0282985, Zbl 0223.14022.
* D. Mumford, *Geometric Invariant Theory*, Ergeb. Math. Grenzgeb. (N.F.) **34**, Springer-Verlag,
  Berlin, 1965, ISBN 3-540-03284-3, MR0214602, Zbl 0147.39304.

## Tags

abelian surface, principal polarization, Kodaira-Spencer, Norman-Oort symmetry, Cech obstruction,
etale torsion rigidity, tangent bound
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Scheme-Level Gluing Atlas and Kodaira--Spencer Injectivity up to Isomorphism -/

section GluingAtlasAndCechInjectivity

variable {k : Type u} [Field k]

/-- The closed-fiber preimage of the trivialized open $W \times_k \mathrm{Spec}(k \oplus I)$ is
$W$. -/
theorem siegelPreimage_trivOpen {A : AbelianVariety k} {I : Type u} [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] (W : A.toScheme.Opens) :
    (SiegelFirstOrderDeform.trivial I A).closedImm ⁻¹ᵁ siegelTrivOpen A I W = W := by
  ext z
  let f : A.toOver.left ⟶ pullback A.toOver.hom (siegelSqZeroStruct k I) :=
    (SiegelFirstOrderDeform.trivial I A).closedImm
  have hc : f ≫ pullback.fst A.toOver.hom (siegelSqZeroStruct k I) = 𝟙 A.toOver.left :=
    pullback.lift_fst _ _ _
  have hpt : (pullback.fst A.toOver.hom (siegelSqZeroStruct k I)) (f z) = z := by
    have h := congrArg (fun m : A.toOver.left ⟶ A.toOver.left ↦ m z) hc
    rw [Scheme.Hom.comp_apply] at h
    exact h
  exact Iff.of_eq (congrArg (· ∈ W) hpt)

/-- Group of infinitesimal automorphisms of $W \times_k \mathrm{Spec}(k \oplus I)$ over
$\mathrm{Spec}(k \oplus I)$ reducing to $\mathrm{id}_W$ on the closed fiber $W \subset A$. -/
@[ext]
structure SiegelTrivAut (A : AbelianVariety k) (I : Type u) [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] (W : A.toScheme.Opens) where
  /-- Underlying scheme automorphism of $W \times_k \mathrm{Spec}(k \oplus I)$. -/
  iso : (siegelTrivOpen A I W).toScheme ≅ (siegelTrivOpen A I W).toScheme
  /-- Compatibility with the projection to $\mathrm{Spec}(k \oplus I)$. -/
  proj_comp :
    iso.hom ≫ (siegelTrivOpen A I W).ι ≫ (SiegelFirstOrderDeform.trivial I A).proj =
      (siegelTrivOpen A I W).ι ≫ (SiegelFirstOrderDeform.trivial I A).proj
  /-- Reduction to $\mathrm{id}_W$ on the closed fiber $W \subset A$. -/
  closedImm_comp :
    ((SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I W) W
      (siegelPreimage_trivOpen W).ge) ≫ iso.hom =
      (SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I W) W
        (siegelPreimage_trivOpen W).ge

namespace SiegelTrivAut

variable {A : AbelianVariety k} {I : Type u} [AddCommGroup I] [Module k I]
  [Module kᵐᵒᵖ I] [IsCentralScalar k I]

/-- Identity automorphism in `SiegelTrivAut A I W`. -/
@[expose] def refl (W : A.toScheme.Opens) : SiegelTrivAut A I W where
  iso := Iso.refl _
  proj_comp := Category.id_comp _
  closedImm_comp := Category.comp_id _

/-- Inverse automorphism in `SiegelTrivAut A I W`. -/
@[expose] def symm {W : A.toScheme.Opens} (α : SiegelTrivAut A I W) : SiegelTrivAut A I W where
  iso := α.iso.symm
  proj_comp := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact α.proj_comp.symm
  closedImm_comp := by
    rw [Iso.symm_hom, Iso.comp_inv_eq]
    exact α.closedImm_comp.symm

/-- Composition of automorphisms in `SiegelTrivAut A I W`. -/
@[expose] def trans {W : A.toScheme.Opens} (α β : SiegelTrivAut A I W) : SiegelTrivAut A I W where
  iso := α.iso ≪≫ β.iso
  proj_comp := by simp only [Iso.trans_hom, Category.assoc, β.proj_comp, α.proj_comp]
  closedImm_comp := by
    simp only [Iso.trans_hom, ← Category.assoc, α.closedImm_comp, β.closedImm_comp]

/-- Every automorphism in `SiegelTrivAut A I W` fixes every underlying topological point. -/
theorem hom_apply_eq {W : A.toScheme.Opens} (α : SiegelTrivAut A I W)
    (x : (siegelTrivOpen A I W).toScheme) : α.iso.hom x = x := by
  obtain ⟨y, hy⟩ := (SiegelFirstOrderDeform.trivial I A).closedImm.surjective
    ((siegelTrivOpen A I W).ι x)
  have hyW : y ∈ W := by
    have hmem : y ∈ (SiegelFirstOrderDeform.trivial I A).closedImm ⁻¹ᵁ siegelTrivOpen A I W := by
      change (SiegelFirstOrderDeform.trivial I A).closedImm y ∈ siegelTrivOpen A I W
      rw [hy]
      exact x.2
    rwa [siegelPreimage_trivOpen W] at hmem
  let yW : W.toScheme := ⟨y, hyW⟩
  have hlift : ((SiegelFirstOrderDeform.trivial I A).closedImm.resLE
      (siegelTrivOpen A I W) W (siegelPreimage_trivOpen W).ge) yW = x := by
    apply Subtype.ext
    change (siegelTrivOpen A I W).ι (((SiegelFirstOrderDeform.trivial I A).closedImm.resLE
      (siegelTrivOpen A I W) W (siegelPreimage_trivOpen W).ge) yW) =
      (siegelTrivOpen A I W).ι x
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
    exact hy
  have hcomp := congrArg (fun f ↦ f yW) α.closedImm_comp
  rw [Scheme.Hom.comp_apply, hlift] at hcomp
  exact hcomp

/-- Restriction of an infinitesimal automorphism along an open inclusion $W' \le W$. -/
@[expose] def res {W W' : A.toScheme.Opens} (h : W' ≤ W) (α : SiegelTrivAut A I W) :
    SiegelTrivAut A I W' :=
  have hle : siegelTrivOpen A I W' ≤ siegelTrivOpen A I W := fun _ hx ↦ h hx
  let ιle := (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hle
  let rHom := IsOpenImmersion.lift ιle (ιle ≫ α.iso.hom)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨x, by
      rw [Scheme.Hom.comp_apply, α.hom_apply_eq]⟩)
  let rInv := IsOpenImmersion.lift ιle (ιle ≫ α.iso.inv)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨x, by
      rw [Scheme.Hom.comp_apply]
      exact (α.symm.hom_apply_eq _).symm⟩)
  have hrHom : rHom ≫ ιle = ιle ≫ α.iso.hom := IsOpenImmersion.lift_fac _ _ _
  have hrInv : rInv ≫ ιle = ιle ≫ α.iso.inv := IsOpenImmersion.lift_fac _ _ _
  { iso :=
      { hom := rHom
        inv := rInv
        hom_inv_id := by
          rw [← cancel_mono ιle, Category.assoc, Category.id_comp, hrInv, ← Category.assoc,
            hrHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        inv_hom_id := by
          rw [← cancel_mono ιle, Category.assoc, Category.id_comp, hrHom, ← Category.assoc,
            hrInv, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
    proj_comp := by
      have hι : (siegelTrivOpen A I W').ι = ιle ≫ (siegelTrivOpen A I W).ι := by simp [ιle]
      change rHom ≫ (siegelTrivOpen A I W').ι ≫ (SiegelFirstOrderDeform.trivial I A).proj = _
      rw [hι, ← Category.assoc, ← Category.assoc, hrHom, Category.assoc, Category.assoc,
        α.proj_comp, ← Category.assoc]
    closedImm_comp := by
      rw [← cancel_mono ιle, Category.assoc]
      change _ ≫ rHom ≫ ιle = _
      rw [hrHom]
      have hcomm :
          ((SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I W') W'
            (siegelPreimage_trivOpen W').ge) ≫ ιle =
          Scheme.homOfLE _ h ≫
            ((SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I W) W
              (siegelPreimage_trivOpen W).ge) := by
        rw [← cancel_mono (siegelTrivOpen A I W).ι]; simp [ιle]
      rw [← Category.assoc, hcomm, Category.assoc, α.closedImm_comp] }

/-- On an affine open $W \subset A$, an infinitesimal automorphism $\alpha \in
\mathrm{Aut}_{k \oplus I}(W \times_k \mathrm{Spec}(k \oplus I), \mathrm{id}_W)$ equals the
identity if and only if it acts trivially on the pulled-back ring $\Gamma(A, W)$. -/
theorem eq_refl_iff_appTop {W : A.toScheme.Opens} (hW : IsAffineOpen W)
    (α : SiegelTrivAut A I W) :
    α = refl W ↔
      ((pullback.fst A.toOver.hom (siegelSqZeroStruct k I)).resLE W (siegelTrivOpen A I W)
        le_rfl).appTop ≫ α.iso.hom.appTop =
      ((pullback.fst A.toOver.hom (siegelSqZeroStruct k I)).resLE W (siegelTrivOpen A I W)
        le_rfl).appTop := by
  constructor
  · intro h; subst h
    simp only [refl, Iso.refl_hom, Scheme.Hom.id_appTop]
    exact Category.comp_id _
  · intro happ
    apply SiegelTrivAut.ext
    apply Iso.ext
    dsimp only [refl]
    rw [← cancel_mono (siegelTrivOpen A I W).ι, Iso.refl_hom, Category.id_comp]
    let p₁ := pullback.fst A.toOver.hom (siegelSqZeroStruct k I)
    let W₀ : (pullback A.toOver.hom (siegelSqZeroStruct k I)).Opens := siegelTrivOpen A I W
    have hle : W₀ ≤ p₁ ⁻¹ᵁ W := le_rfl
    let fAut : W₀.toScheme ⟶ W₀.toScheme := α.iso.hom
    change fAut ≫ W₀.ι = W₀.ι
    apply pullback.hom_ext
    · have hι_fst : W₀.ι ≫ p₁ = p₁.resLE W W₀ hle ≫ W.ι := (Scheme.Hom.resLE_comp_ι p₁ hle).symm
      rw [Category.assoc, hι_fst, ← Category.assoc, cancel_mono W.ι]
      let _ : IsAffine W.toScheme := hW
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop]
      exact happ
    · rw [Category.assoc]
      exact α.proj_comp

end SiegelTrivAut

/-- A local trivialization atlas of a pointed first-order deformation $D$ of $A$ over
$\mathrm{Spec}(k \oplus I)$ along a finite affine open cover $\mathcal{U}$ of $A$. -/
structure SiegelDeformAtlas {A : AbelianVariety k} {I : Type u} [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] (D : SiegelFirstOrderDeform A I)
    (𝒰 : SiegelAffineCover A) where
  /-- Lifted open cover of $D.\mathrm{scheme}$. -/
  V : 𝒰.ι → D.scheme.Opens
  /-- Each open $V_i$ restricts to $U_i$ on the closed fiber $A$. -/
  preimage_V : ∀ i, D.closedImm ⁻¹ᵁ V i = 𝒰.U i
  /-- The lifted opens cover $D.\mathrm{scheme}$. -/
  covers_V : ⨆ i, V i = ⊤
  /-- Local scheme trivializations over $\mathrm{Spec}(k \oplus I)$. -/
  triv : ∀ i, (V i).toScheme ≅ (siegelTrivOpen A I (𝒰.U i)).toScheme
  /-- Compatibility of `triv i` with projections to $\mathrm{Spec}(k \oplus I)$. -/
  triv_proj : ∀ i,
    (triv i).hom ≫ (siegelTrivOpen A I (𝒰.U i)).ι ≫ (SiegelFirstOrderDeform.trivial I A).proj =
      (V i).ι ≫ D.proj
  /-- Reduction of `triv i` to $\mathrm{id}_{U_i}$ on the closed fiber. -/
  triv_closedImm : ∀ i,
    D.closedImm.resLE (V i) (𝒰.U i) (preimage_V i).ge ≫ (triv i).hom =
      (SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I (𝒰.U i)) (𝒰.U i)
        (siegelPreimage_trivOpen (𝒰.U i)).ge

namespace SiegelDeformAtlas

variable {A : AbelianVariety k} {I : Type u} [AddCommGroup I] [Module k I]
  [Module kᵐᵒᵖ I] [IsCentralScalar k I] {D : SiegelFirstOrderDeform A I}
  {𝒰 : SiegelAffineCover A}

/-- Restricts a fiberwise-identity isomorphism between thickened opens `V ≅ T` to subopens
`V' ≤ V` and `T' ≤ T` lying over the same open `U' ≤ U` of `A`. -/
@[expose] def restrictTrivIso {V' V : D.scheme.Opens} {U' U : A.toScheme.Opens}
    (hV : V' ≤ V) (hU : U' ≤ U) (hpre : D.closedImm ⁻¹ᵁ V = U) (hpre' : D.closedImm ⁻¹ᵁ V' = U')
    (e : V.toScheme ≅ (siegelTrivOpen A I U).toScheme)
    (he : D.closedImm.resLE V U hpre.ge ≫ e.hom =
      (SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I U) U
        (siegelPreimage_trivOpen U).ge) :
    V'.toScheme ≅ (siegelTrivOpen A I U').toScheme :=
  have hT : siegelTrivOpen A I U' ≤ siegelTrivOpen A I U := fun _ hx ↦ hU hx
  have hmem_hom : ∀ x : V'.toScheme,
      e.hom (Scheme.homOfLE _ hV x) ∈ (Scheme.homOfLE _ hT).opensRange := by
    intro x
    obtain ⟨y, hy⟩ := D.closedImm.surjective (V'.ι x)
    have hyU : y ∈ U' := by
      have hm : y ∈ D.closedImm ⁻¹ᵁ V' := by change D.closedImm y ∈ V'; rw [hy]; exact x.2
      rwa [hpre'] at hm
    let yU : U.toScheme := ⟨y, hU hyU⟩
    let yU' : U'.toScheme := ⟨y, hyU⟩
    have hliftV : D.closedImm.resLE V U hpre.ge yU = Scheme.homOfLE _ hV x := by
      apply Subtype.ext
      change V.ι (D.closedImm.resLE V U hpre.ge yU) = V.ι (Scheme.homOfLE _ hV x)
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      rw [← Scheme.Hom.comp_apply (Scheme.homOfLE _ hV) V.ι, Scheme.homOfLE_ι]
      exact hy
    have hc := congrArg (fun f ↦ f yU) he
    rw [Scheme.Hom.comp_apply, hliftV] at hc
    refine ⟨(SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I U') U'
      (siegelPreimage_trivOpen U').ge yU', ?_⟩
    apply Subtype.ext
    change (siegelTrivOpen A I U).ι (Scheme.homOfLE _ hT _) =
      (siegelTrivOpen A I U).ι (e.hom (Scheme.homOfLE _ hV x))
    rw [hc, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ← Scheme.Hom.comp_apply,
      Scheme.Hom.resLE_comp_ι, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
    rfl
  have hmem_inv : ∀ x : (siegelTrivOpen A I U').toScheme,
      e.inv (Scheme.homOfLE _ hT x) ∈ (Scheme.homOfLE _ hV).opensRange := by
    intro x
    obtain ⟨y, hy⟩ := (SiegelFirstOrderDeform.trivial I A).closedImm.surjective
      ((siegelTrivOpen A I U').ι x)
    have hyU : y ∈ U' := by
      have hm : y ∈ (SiegelFirstOrderDeform.trivial I A).closedImm ⁻¹ᵁ siegelTrivOpen A I U' := by
        change (SiegelFirstOrderDeform.trivial I A).closedImm y ∈ siegelTrivOpen A I U'
        rw [hy]; exact x.2
      rwa [siegelPreimage_trivOpen U'] at hm
    let yU : U.toScheme := ⟨y, hU hyU⟩
    let yU' : U'.toScheme := ⟨y, hyU⟩
    have hliftT : (SiegelFirstOrderDeform.trivial I A).closedImm.resLE (siegelTrivOpen A I U) U
        (siegelPreimage_trivOpen U).ge yU = Scheme.homOfLE _ hT x := by
      apply Subtype.ext
      change (siegelTrivOpen A I U).ι _ = (siegelTrivOpen A I U).ι (Scheme.homOfLE _ hT x)
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      rw [← Scheme.Hom.comp_apply (Scheme.homOfLE _ hT) (siegelTrivOpen A I U).ι, Scheme.homOfLE_ι]
      exact hy
    have hc := congrArg (fun f ↦ e.inv (f yU)) he
    rw [Scheme.Hom.comp_apply, hliftT, ← Scheme.Hom.comp_apply, Iso.hom_inv_id] at hc
    change D.closedImm.resLE V U hpre.ge yU = e.inv (Scheme.homOfLE _ hT x) at hc
    refine ⟨D.closedImm.resLE V' U' hpre'.ge yU', ?_⟩
    apply Subtype.ext
    change V.ι (Scheme.homOfLE _ hV _) = V.ι (e.inv (Scheme.homOfLE _ hT x))
    rw [← hc, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ← Scheme.Hom.comp_apply,
      Scheme.Hom.resLE_comp_ι, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
    rfl
  let ιV := D.scheme.homOfLE hV
  let ιT := (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hT
  let fHom := IsOpenImmersion.lift ιT (ιV ≫ e.hom) (fun _ ⟨x, hx⟩ ↦ hx ▸ hmem_hom x)
  let fInv := IsOpenImmersion.lift ιV (ιT ≫ e.inv) (fun _ ⟨x, hx⟩ ↦ hx ▸ hmem_inv x)
  have hfHom : fHom ≫ ιT = ιV ≫ e.hom := IsOpenImmersion.lift_fac _ _ _
  have hfInv : fInv ≫ ιV = ιT ≫ e.inv := IsOpenImmersion.lift_fac _ _ _
  { hom := fHom
    inv := fInv
    hom_inv_id := by
      rw [← cancel_mono ιV, Category.assoc, Category.id_comp, hfInv, ← Category.assoc,
        hfHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    inv_hom_id := by
      rw [← cancel_mono ιT, Category.assoc, Category.id_comp, hfHom, ← Category.assoc,
        hfInv, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

private def openCoverOfSupr {X : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hcov : ⨆ i, W i = ⊤) : X.OpenCover where
  I₀ := ι
  X i := (W i).toScheme
  f i := (W i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ trivial : x ∈ ⨆ i, W i)
    exact ⟨i, ⟨x, hi⟩, rfl⟩

private lemma pullback_comp_eq_of_inf_eq {X Y : Scheme.{u}} {U V : X.Opens}
    (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (h : Scheme.homOfLE _ (inf_le_left : U ⊓ V ≤ U) ≫ fU =
      Scheme.homOfLE _ (inf_le_right : U ⊓ V ≤ V) ≫ fV) :
    pullback.fst U.ι V.ι ≫ fU = pullback.snd U.ι V.ι ≫ fV := by
  let p : pullback U.ι V.ι ⟶ (U ⊓ V : X.Opens).toScheme :=
    IsOpenImmersion.lift (U ⊓ V : X.Opens).ι (pullback.fst U.ι V.ι ≫ U.ι) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      refine ⟨(pullback.fst U.ι V.ι x).2, ?_⟩
      have hc := congrArg (fun m ↦ m x) (pullback.condition (f := U.ι) (g := V.ι))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
      change (U.ι (pullback.fst U.ι V.ι x)) ∈ V
      rw [hc]
      exact (pullback.snd U.ι V.ι x).2)
  have hpL : p ≫ Scheme.homOfLE _ (inf_le_left : U ⊓ V ≤ U) = pullback.fst U.ι V.ι := by
    rw [← cancel_mono U.ι]; simp [p]
  have hpR : p ≫ Scheme.homOfLE _ (inf_le_right : U ⊓ V ≤ V) = pullback.snd U.ι V.ι := by
    rw [← cancel_mono V.ι]; simp [p, pullback.condition]
  rw [← hpL, ← hpR, Category.assoc, Category.assoc, h]

/-- Transition automorphism $\tau_{ij} = \mathrm{triv}_j|_{ij} \circ \mathrm{triv}_i|_{ij}^{-1}$
in `SiegelTrivAut A I (𝒰.U i ⊓ 𝒰.U j)` extracted from a local trivialization atlas. -/
@[expose] def transitionAut (𝒜 : SiegelDeformAtlas D 𝒰) (i j : 𝒰.ι) :
    SiegelTrivAut A I (𝒰.U i ⊓ 𝒰.U j) :=
  have hV_inf : D.closedImm ⁻¹ᵁ (𝒜.V i ⊓ 𝒜.V j) = 𝒰.U i ⊓ 𝒰.U j := by
    ext x
    exact and_congr (congrArg (x ∈ ·) (𝒜.preimage_V i)).to_iff
      (congrArg (x ∈ ·) (𝒜.preimage_V j)).to_iff
  have hTL : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U i) :=
    fun _ hx ↦ (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) hx
  have hTR : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U j) :=
    fun _ hx ↦ (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) hx
  let eᵢ := restrictTrivIso inf_le_left inf_le_left (𝒜.preimage_V i) hV_inf (𝒜.triv i)
    (𝒜.triv_closedImm i)
  let eⱼ := restrictTrivIso inf_le_right inf_le_right (𝒜.preimage_V j) hV_inf (𝒜.triv j)
    (𝒜.triv_closedImm j)
  have heᵢ_hom : eᵢ.hom ≫ (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTL =
      D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) ≫ (𝒜.triv i).hom := by
    dsimp only [eᵢ, restrictTrivIso]
    exact IsOpenImmersion.lift_fac ((SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTL) _ _
  have heⱼ_hom : eⱼ.hom ≫ (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTR =
      D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫ (𝒜.triv j).hom := by
    dsimp only [eⱼ, restrictTrivIso]
    exact IsOpenImmersion.lift_fac ((SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTR) _ _
  { iso := eᵢ.symm ≪≫ eⱼ
    proj_comp := by
      have hi : eᵢ.hom ≫ (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι ≫
          (SiegelFirstOrderDeform.trivial I A).proj =
          (𝒜.V i ⊓ 𝒜.V j : D.scheme.Opens).ι ≫ D.proj := by
        have hι : (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι =
            (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTL ≫
              (siegelTrivOpen A I (𝒰.U i)).ι := by simp
        rw [hι, ← Category.assoc eᵢ.hom, ← Category.assoc eᵢ.hom, heᵢ_hom, Category.assoc,
          Category.assoc, 𝒜.triv_proj i, ← Category.assoc, Scheme.homOfLE_ι]
      have hj : eⱼ.hom ≫ (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι ≫
          (SiegelFirstOrderDeform.trivial I A).proj =
          (𝒜.V i ⊓ 𝒜.V j : D.scheme.Opens).ι ≫ D.proj := by
        have hι : (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι =
            (SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTR ≫
              (siegelTrivOpen A I (𝒰.U j)).ι := by simp
        rw [hι, ← Category.assoc eⱼ.hom, ← Category.assoc eⱼ.hom, heⱼ_hom, Category.assoc,
          Category.assoc, 𝒜.triv_proj j, ← Category.assoc, Scheme.homOfLE_ι]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hj, ← hi, Iso.inv_hom_id_assoc]
    closedImm_comp := by
      have hci : D.closedImm.resLE (𝒜.V i ⊓ 𝒜.V j) (𝒰.U i ⊓ 𝒰.U j) hV_inf.ge ≫ eᵢ.hom =
          (SiegelFirstOrderDeform.trivial I A).closedImm.resLE
            (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)) (𝒰.U i ⊓ 𝒰.U j)
            (siegelPreimage_trivOpen (𝒰.U i ⊓ 𝒰.U j)).ge := by
        rw [← cancel_mono ((SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTL),
          Category.assoc, heᵢ_hom, ← Category.assoc]
        have hcomm : D.closedImm.resLE (𝒜.V i ⊓ 𝒜.V j) (𝒰.U i ⊓ 𝒰.U j) hV_inf.ge ≫
            D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) =
            Scheme.homOfLE _ inf_le_left ≫
              D.closedImm.resLE (𝒜.V i) (𝒰.U i) (𝒜.preimage_V i).ge := by
          rw [← cancel_mono (𝒜.V i).ι]; simp
        rw [hcomm, Category.assoc, 𝒜.triv_closedImm i, ← cancel_mono (siegelTrivOpen A I (𝒰.U i)).ι]
        simp
      have hcj : D.closedImm.resLE (𝒜.V i ⊓ 𝒜.V j) (𝒰.U i ⊓ 𝒰.U j) hV_inf.ge ≫ eⱼ.hom =
          (SiegelFirstOrderDeform.trivial I A).closedImm.resLE
            (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)) (𝒰.U i ⊓ 𝒰.U j)
            (siegelPreimage_trivOpen (𝒰.U i ⊓ 𝒰.U j)).ge := by
        rw [← cancel_mono ((SiegelFirstOrderDeform.trivial I A).scheme.homOfLE hTR),
          Category.assoc, heⱼ_hom, ← Category.assoc]
        have hcomm : D.closedImm.resLE (𝒜.V i ⊓ 𝒜.V j) (𝒰.U i ⊓ 𝒰.U j) hV_inf.ge ≫
            D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) =
            Scheme.homOfLE _ inf_le_right ≫
              D.closedImm.resLE (𝒜.V j) (𝒰.U j) (𝒜.preimage_V j).ge := by
          rw [← cancel_mono (𝒜.V j).ι]; simp
        rw [hcomm, Category.assoc, 𝒜.triv_closedImm j, ← cancel_mono (siegelTrivOpen A I (𝒰.U j)).ι]
        simp
      simp only [Iso.trans_hom, Iso.symm_hom, ← hci, Category.assoc, Iso.hom_inv_id_assoc, hcj] }

/-- A local trivialization atlas has vanishing Čech transition class (is a coboundary) when its
gluing transitions split as $\tau_{ij} = \alpha_j|_{ij} \circ \alpha_i|_{ij}^{-1}$. -/
@[expose] def IsCoboundary (𝒜 : SiegelDeformAtlas D 𝒰) : Prop :=
  ∃ α : ∀ i : 𝒰.ι, SiegelTrivAut A I (𝒰.U i),
    ∀ i j : 𝒰.ι,
      𝒜.transitionAut i j =
        ((α i).res (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i)).symm.trans
          ((α j).res (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j))

/-- **Kodaira--Spencer injectivity up to isomorphism of pointed deformations**: a first-order
deformation $D$ of $(A, 0)$ over $\mathrm{Spec}(k \oplus I)$ with local trivialization atlas
$\mathcal{A}$ has coboundary transition cocycle if and only if $D$ is isomorphic as a pointed
deformation to `SiegelFirstOrderDeform.trivial I A`. -/
theorem isCoboundary_iff_iso_trivial (𝒜 : SiegelDeformAtlas D 𝒰) :
    𝒜.IsCoboundary ↔ Nonempty (D.Iso (SiegelFirstOrderDeform.trivial I A)) := by
  let D₀ := SiegelFirstOrderDeform.trivial I A
  constructor
  · rintro ⟨α, hα⟩
    have hcovT : ⨆ i, siegelTrivOpen A I (𝒰.U i) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (𝒰.covers.symm ▸ trivial :
          pullback.fst A.toOver.hom (siegelSqZeroStruct k I) x ∈ ⨆ i, 𝒰.U i)
        exact Opens.mem_iSup.mpr ⟨i, hi⟩
    let covV := openCoverOfSupr 𝒜.V 𝒜.covers_V
    let covT := openCoverOfSupr (fun i ↦ siegelTrivOpen A I (𝒰.U i)) hcovT
    have hboth (i j : 𝒰.ι) :
        (D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) ≫
            ((𝒜.triv i).hom ≫ (α i).iso.inv ≫ (siegelTrivOpen A I (𝒰.U i)).ι) =
          D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫
            ((𝒜.triv j).hom ≫ (α j).iso.inv ≫ (siegelTrivOpen A I (𝒰.U j)).ι)) ∧
        (D₀.scheme.homOfLE (inf_le_left : siegelTrivOpen A I (𝒰.U i) ⊓
              siegelTrivOpen A I (𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U i)) ≫
            ((α i).iso.hom ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι) =
          D₀.scheme.homOfLE (inf_le_right : siegelTrivOpen A I (𝒰.U i) ⊓
              siegelTrivOpen A I (𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U j)) ≫
            ((α j).iso.hom ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι)) := by
      have hTL : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U i) :=
        fun _ hx ↦ (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) hx
      have hTR : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U j) :=
        fun _ hx ↦ (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) hx
      have hV_inf : D.closedImm ⁻¹ᵁ (𝒜.V i ⊓ 𝒜.V j) = 𝒰.U i ⊓ 𝒰.U j := by
        ext x
        exact and_congr (congrArg (x ∈ ·) (𝒜.preimage_V i)).to_iff
          (congrArg (x ∈ ·) (𝒜.preimage_V j)).to_iff
      let eᵢ := restrictTrivIso inf_le_left inf_le_left (𝒜.preimage_V i) hV_inf (𝒜.triv i)
        (𝒜.triv_closedImm i)
      let eⱼ := restrictTrivIso inf_le_right inf_le_right (𝒜.preimage_V j) hV_inf (𝒜.triv j)
        (𝒜.triv_closedImm j)
      have hij : eᵢ.inv ≫ eⱼ.hom =
          ((α i).res inf_le_left).iso.inv ≫ ((α j).res inf_le_right).iso.hom :=
        congrArg (fun τ ↦ τ.iso.hom) (hα i j)
      have heᵢ_hom : eᵢ.hom ≫ D₀.scheme.homOfLE hTL =
          D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) ≫ (𝒜.triv i).hom := by
        dsimp only [eᵢ, restrictTrivIso]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTL) _ _
      have heⱼ_hom : eⱼ.hom ≫ D₀.scheme.homOfLE hTR =
          D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫ (𝒜.triv j).hom := by
        dsimp only [eⱼ, restrictTrivIso]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTR) _ _
      have heᵢ_inv : eᵢ.inv ≫ D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) =
          D₀.scheme.homOfLE hTL ≫ (𝒜.triv i).inv := by
        dsimp only [eᵢ, restrictTrivIso]; exact IsOpenImmersion.lift_fac _ _ _
      have heⱼ_inv : eⱼ.inv ≫ D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) =
          D₀.scheme.homOfLE hTR ≫ (𝒜.triv j).inv := by
        dsimp only [eⱼ, restrictTrivIso]; exact IsOpenImmersion.lift_fac _ _ _
      have hresL_inv : ((α i).res inf_le_left).iso.inv ≫ D₀.scheme.homOfLE hTL =
          D₀.scheme.homOfLE hTL ≫ (α i).iso.inv := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTL) _ _
      have hresR_inv : ((α j).res inf_le_right).iso.inv ≫ D₀.scheme.homOfLE hTR =
          D₀.scheme.homOfLE hTR ≫ (α j).iso.inv := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTR) _ _
      have hresL_hom : ((α i).res inf_le_left).iso.hom ≫ D₀.scheme.homOfLE hTL =
          D₀.scheme.homOfLE hTL ≫ (α i).iso.hom := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTL) _ _
      have hresR_hom : ((α j).res inf_le_right).iso.hom ≫ D₀.scheme.homOfLE hTR =
          D₀.scheme.homOfLE hTR ≫ (α j).iso.hom := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTR) _ _
      constructor
      · have hEq : eᵢ.hom ≫ ((α i).res inf_le_left).iso.inv =
            eⱼ.hom ≫ ((α j).res inf_le_right).iso.inv := by
          have hstep := congrArg (fun m ↦ eᵢ.hom ≫ m ≫ ((α j).res inf_le_right).iso.inv) hij
          simpa [Category.assoc] using hstep.symm
        calc
          D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) ≫
              ((𝒜.triv i).hom ≫ (α i).iso.inv ≫ (siegelTrivOpen A I (𝒰.U i)).ι)
              = (eᵢ.hom ≫ ((α i).res inf_le_left).iso.inv) ≫
                  (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι := by
                rw [← Scheme.homOfLE_ι _ hTL, Category.assoc,
                  ← Category.assoc (((α i).res inf_le_left).iso.inv), hresL_inv,
                  ← Category.assoc eᵢ.hom, ← Category.assoc eᵢ.hom, heᵢ_hom]
                simp only [Category.assoc]
          _ = (eⱼ.hom ≫ ((α j).res inf_le_right).iso.inv) ≫
                (siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j)).ι := by rw [hEq]
          _ = D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫
                ((𝒜.triv j).hom ≫ (α j).iso.inv ≫ (siegelTrivOpen A I (𝒰.U j)).ι) := by
                rw [← Scheme.homOfLE_ι _ hTR, Category.assoc,
                  ← Category.assoc (((α j).res inf_le_right).iso.inv), hresR_inv,
                  ← Category.assoc eⱼ.hom, ← Category.assoc eⱼ.hom, heⱼ_hom]
                simp only [Category.assoc]
      · have hEq : ((α i).res inf_le_left).iso.hom ≫ eᵢ.inv =
            ((α j).res inf_le_right).iso.hom ≫ eⱼ.inv := by
          have hstep := congrArg (fun m ↦ ((α i).res inf_le_left).iso.hom ≫ m ≫ eⱼ.inv) hij
          simpa [Category.assoc] using hstep
        calc
          D₀.scheme.homOfLE hTL ≫ ((α i).iso.hom ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι)
              = (((α i).res inf_le_left).iso.hom ≫ eᵢ.inv) ≫
                  (𝒜.V i ⊓ 𝒜.V j : D.scheme.Opens).ι := by
                rw [← Scheme.homOfLE_ι _ (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i), Category.assoc,
                  ← Category.assoc eᵢ.inv, heᵢ_inv,
                  ← Category.assoc (((α i).res inf_le_left).iso.hom),
                  ← Category.assoc (((α i).res inf_le_left).iso.hom), hresL_hom]
                simp only [Category.assoc]
          _ = (((α j).res inf_le_right).iso.hom ≫ eⱼ.inv) ≫
                (𝒜.V i ⊓ 𝒜.V j : D.scheme.Opens).ι := by rw [hEq]
          _ = D₀.scheme.homOfLE hTR ≫ ((α j).iso.hom ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι) := by
                rw [← Scheme.homOfLE_ι _ (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j), Category.assoc,
                  ← Category.assoc eⱼ.inv, heⱼ_inv,
                  ← Category.assoc (((α j).res inf_le_right).iso.hom),
                  ← Category.assoc (((α j).res inf_le_right).iso.hom), hresR_hom]
                simp only [Category.assoc]
    let fHom : D.scheme ⟶ D₀.scheme := covV.glueMorphisms
      (fun i ↦ (𝒜.triv i).hom ≫ (α i).iso.inv ≫ (siegelTrivOpen A I (𝒰.U i)).ι)
      (fun i j ↦ pullback_comp_eq_of_inf_eq _ _ (hboth i j).1)
    let gHom : D₀.scheme ⟶ D.scheme := covT.glueMorphisms
      (fun i ↦ (α i).iso.hom ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι)
      (fun i j ↦ pullback_comp_eq_of_inf_eq _ _ (hboth i j).2)
    have hf_i (i : 𝒰.ι) : (𝒜.V i).ι ≫ fHom =
        (𝒜.triv i).hom ≫ (α i).iso.inv ≫ (siegelTrivOpen A I (𝒰.U i)).ι :=
      covV.ι_glueMorphisms _ _ i
    have hg_i (i : 𝒰.ι) : (siegelTrivOpen A I (𝒰.U i)).ι ≫ gHom =
        (α i).iso.hom ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι :=
      covT.ι_glueMorphisms _ _ i
    let fIso : D.scheme ≅ D₀.scheme :=
      { hom := fHom
        inv := gHom
        hom_inv_id := covV.hom_ext _ _ fun (i : 𝒰.ι) ↦ by
          change (𝒜.V i).ι ≫ fHom ≫ gHom = (𝒜.V i).ι ≫ 𝟙 _
          rw [← Category.assoc, hf_i, Category.assoc, Category.assoc, hg_i,
            Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
        inv_hom_id := covT.hom_ext _ _ fun (i : 𝒰.ι) ↦ by
          change (siegelTrivOpen A I (𝒰.U i)).ι ≫ gHom ≫ fHom =
            (siegelTrivOpen A I (𝒰.U i)).ι ≫ 𝟙 _
          rw [← Category.assoc, hg_i, Category.assoc, Category.assoc, hf_i,
            Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id] }
    have hf_proj : fIso.hom ≫ D₀.proj = D.proj := covV.hom_ext _ _ fun (i : 𝒰.ι) ↦ by
      change (𝒜.V i).ι ≫ fHom ≫ D₀.proj = (𝒜.V i).ι ≫ D.proj
      rw [← Category.assoc, hf_i, Category.assoc, Category.assoc]
      change (𝒜.triv i).hom ≫ (α i).symm.iso.hom ≫ (siegelTrivOpen A I (𝒰.U i)).ι ≫
        (SiegelFirstOrderDeform.trivial I A).proj = (𝒜.V i).ι ≫ D.proj
      rw [(α i).symm.proj_comp, 𝒜.triv_proj i]
    have hf_closed : D.closedImm ≫ fIso.hom = D₀.closedImm := by
      let covA := openCoverOfSupr 𝒰.U 𝒰.covers
      refine covA.hom_ext _ _ fun (i : 𝒰.ι) ↦ ?_
      have hcommD : (𝒰.U i).ι ≫ D.closedImm =
          D.closedImm.resLE (𝒜.V i) (𝒰.U i) (𝒜.preimage_V i).ge ≫ (𝒜.V i).ι := by simp
      have hcommT : (𝒰.U i).ι ≫ D₀.closedImm =
          D₀.closedImm.resLE (siegelTrivOpen A I (𝒰.U i)) (𝒰.U i)
            (siegelPreimage_trivOpen (𝒰.U i)).ge ≫ (siegelTrivOpen A I (𝒰.U i)).ι := by simp
      change (𝒰.U i).ι ≫ D.closedImm ≫ fHom = (𝒰.U i).ι ≫ D₀.closedImm
      rw [← Category.assoc, hcommD, Category.assoc, hf_i, ← Category.assoc, 𝒜.triv_closedImm i,
        ← Category.assoc]
      change (D₀.closedImm.resLE _ _ _ ≫ (α i).symm.iso.hom) ≫ _ = _
      rw [(α i).symm.closedImm_comp, ← hcommT]
    exact ⟨siegelZeroSectionTranslateIso D fIso hf_proj hf_closed⟩
  · rintro ⟨e⟩
    have hTtop : siegelTrivOpen A I ⊤ = ⊤ := eq_top_iff.mpr fun _ _ ↦ trivial
    let eTop : (⊤ : D.scheme.Opens).toScheme ≅ (siegelTrivOpen A I ⊤).toScheme :=
      D.scheme.topIso ≪≫ e.iso ≪≫ (D₀.scheme.topIso).symm ≪≫ Scheme.isoOfEq _ hTtop.symm
    have heTop_hom : eTop.hom ≫ (siegelTrivOpen A I ⊤).ι =
        (⊤ : D.scheme.Opens).ι ≫ e.iso.hom := by
      simp only [eTop, Iso.trans_hom, Category.assoc]
      change (⊤ : D.scheme.Opens).ι ≫ e.iso.hom ≫ D₀.scheme.topIso.inv ≫
        (D₀.scheme.homOfLE hTtop.symm.le ≫ (siegelTrivOpen A I ⊤).ι) = _
      rw [Scheme.homOfLE_ι]
      change (⊤ : D.scheme.Opens).ι ≫ e.iso.hom ≫ (D₀.scheme.topIso.inv ≫ D₀.scheme.topIso.hom) = _
      rw [Iso.inv_hom_id, Category.comp_id]
    have heTop_inv : eTop.inv ≫ (⊤ : D.scheme.Opens).ι =
        (siegelTrivOpen A I ⊤).ι ≫ e.iso.inv := by
      simp [eTop, Category.assoc]
    let heRes (i : 𝒰.ι) : (𝒜.V i).toScheme ≅ (siegelTrivOpen A I (𝒰.U i)).toScheme :=
      restrictTrivIso (V' := 𝒜.V i) (V := ⊤) (U' := 𝒰.U i) (U := ⊤) le_top le_top
        (by ext x; simp) (𝒜.preimage_V i) eTop (by
          rw [← cancel_mono (siegelTrivOpen A I ⊤).ι, Category.assoc, heTop_hom, ← Category.assoc,
            Scheme.Hom.resLE_comp_ι, Category.assoc, e.closedImm_comp, Scheme.Hom.resLE_comp_ι])
    have hTle (i : 𝒰.ι) : siegelTrivOpen A I (𝒰.U i) ≤ siegelTrivOpen A I ⊤ := fun _ _ ↦ trivial
    have hinv_ι (i : 𝒰.ι) : (heRes i).inv ≫ (𝒜.V i).ι =
        (siegelTrivOpen A I (𝒰.U i)).ι ≫ e.iso.inv := by
      have h1 : (heRes i).inv ≫ D.scheme.homOfLE le_top =
          D₀.scheme.homOfLE (hTle i) ≫ eTop.inv := by
        dsimp only [heRes, restrictTrivIso]; exact IsOpenImmersion.lift_fac _ _ _
      have h2 := congrArg (· ≫ (⊤ : D.scheme.Opens).ι) h1
      rw [Category.assoc, Scheme.homOfLE_ι, Category.assoc, heTop_inv, ← Category.assoc,
        Scheme.homOfLE_ι] at h2
      exact h2
    have hhom_ι (i : 𝒰.ι) : (heRes i).hom ≫ (siegelTrivOpen A I (𝒰.U i)).ι =
        (𝒜.V i).ι ≫ e.iso.hom := by
      have h0 : (heRes i).hom ≫ D₀.scheme.homOfLE (hTle i) =
          D.scheme.homOfLE le_top ≫ eTop.hom := by
        dsimp only [heRes, restrictTrivIso]
        exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE (hTle i)) _ _
      have h2 := congrArg (· ≫ (siegelTrivOpen A I ⊤).ι) h0
      rw [Category.assoc, Scheme.homOfLE_ι, Category.assoc, heTop_hom, ← Category.assoc,
        Scheme.homOfLE_ι] at h2
      exact h2
    let α (i : 𝒰.ι) : SiegelTrivAut A I (𝒰.U i) :=
      { iso := (heRes i).symm ≪≫ 𝒜.triv i
        proj_comp := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, 𝒜.triv_proj i]
          rw [← Category.assoc (heRes i).inv, hinv_ι i, Category.assoc,
            show e.iso.inv ≫ D.proj = D₀.proj from by rw [Iso.inv_comp_eq]; exact e.proj_comp.symm]
        closedImm_comp := by
          have hce : D.closedImm.resLE (𝒜.V i) (𝒰.U i) (𝒜.preimage_V i).ge ≫ (heRes i).hom =
              D₀.closedImm.resLE (siegelTrivOpen A I (𝒰.U i)) (𝒰.U i)
                (siegelPreimage_trivOpen (𝒰.U i)).ge := by
            rw [← cancel_mono (siegelTrivOpen A I (𝒰.U i)).ι, Category.assoc, hhom_ι i,
              ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, e.closedImm_comp,
              Scheme.Hom.resLE_comp_ι]
          change D₀.closedImm.resLE (siegelTrivOpen A I (𝒰.U i)) (𝒰.U i)
            (siegelPreimage_trivOpen (𝒰.U i)).ge ≫ (heRes i).inv ≫ (𝒜.triv i).hom = _
          calc
            _ = (D.closedImm.resLE (𝒜.V i) (𝒰.U i) (𝒜.preimage_V i).ge ≫ (heRes i).hom) ≫
                  (heRes i).inv ≫ (𝒜.triv i).hom := by rw [hce]
            _ = D.closedImm.resLE (𝒜.V i) (𝒰.U i) (𝒜.preimage_V i).ge ≫ (𝒜.triv i).hom := by
                  rw [Category.assoc, Iso.hom_inv_id_assoc]
            _ = _ := 𝒜.triv_closedImm i }
    refine ⟨α, fun i j ↦ ?_⟩
    have hTL : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U i) :=
      fun _ hx ↦ (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i) hx
    have hTR : siegelTrivOpen A I (𝒰.U i ⊓ 𝒰.U j) ≤ siegelTrivOpen A I (𝒰.U j) :=
      fun _ hx ↦ (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j) hx
    apply SiegelTrivAut.ext
    apply Iso.ext
    rw [← cancel_mono (D₀.scheme.homOfLE hTR ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι)]
    have hLHS :
        (𝒜.transitionAut i j).iso.hom ≫ (D₀.scheme.homOfLE hTR ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι) =
        D₀.scheme.homOfLE hTL ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι := by
      have hV_inf : D.closedImm ⁻¹ᵁ (𝒜.V i ⊓ 𝒜.V j) = 𝒰.U i ⊓ 𝒰.U j := by
        ext x
        exact and_congr (congrArg (x ∈ ·) (𝒜.preimage_V i)).to_iff
          (congrArg (x ∈ ·) (𝒜.preimage_V j)).to_iff
      let eᵢ := restrictTrivIso inf_le_left inf_le_left (𝒜.preimage_V i) hV_inf (𝒜.triv i)
        (𝒜.triv_closedImm i)
      let eⱼ := restrictTrivIso inf_le_right inf_le_right (𝒜.preimage_V j) hV_inf (𝒜.triv j)
        (𝒜.triv_closedImm j)
      have heᵢ_inv : eᵢ.inv ≫ D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) =
          D₀.scheme.homOfLE hTL ≫ (𝒜.triv i).inv := by
        dsimp only [eᵢ, restrictTrivIso]; exact IsOpenImmersion.lift_fac _ _ _
      have heⱼ_hom : eⱼ.hom ≫ D₀.scheme.homOfLE hTR =
          D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫ (𝒜.triv j).hom := by
        dsimp only [eⱼ, restrictTrivIso]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTR) _ _
      change (eᵢ.inv ≫ eⱼ.hom) ≫ D₀.scheme.homOfLE hTR ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι = _
      rw [Category.assoc, ← Category.assoc eⱼ.hom, heⱼ_hom, Category.assoc, Iso.hom_inv_id_assoc]
      have hVeq : D.scheme.homOfLE (inf_le_right : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V j) ≫ (𝒜.V j).ι =
          D.scheme.homOfLE (inf_le_left : 𝒜.V i ⊓ 𝒜.V j ≤ 𝒜.V i) ≫ (𝒜.V i).ι := by simp
      rw [hVeq, ← Category.assoc eᵢ.inv, heᵢ_inv, Category.assoc]
    have hRHS :
        (((α i).res inf_le_left).symm.trans ((α j).res inf_le_right)).iso.hom ≫
          (D₀.scheme.homOfLE hTR ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι) =
        D₀.scheme.homOfLE hTL ≫ (𝒜.triv i).inv ≫ (𝒜.V i).ι := by
      have hresR : ((α j).res inf_le_right).iso.hom ≫ D₀.scheme.homOfLE hTR =
          D₀.scheme.homOfLE hTR ≫ (α j).iso.hom := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTR) _ _
      have hresL : ((α i).res inf_le_left).iso.inv ≫ D₀.scheme.homOfLE hTL =
          D₀.scheme.homOfLE hTL ≫ (α i).iso.inv := by
        dsimp only [SiegelTrivAut.res]; exact IsOpenImmersion.lift_fac (D₀.scheme.homOfLE hTL) _ _
      have hαj : (α j).iso.hom ≫ (𝒜.triv j).inv ≫ (𝒜.V j).ι =
          (siegelTrivOpen A I (𝒰.U j)).ι ≫ e.iso.inv := by
        simp only [α, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, hinv_ι j]
      have hαi : (α i).iso.inv ≫ (siegelTrivOpen A I (𝒰.U i)).ι ≫ e.iso.inv =
          (𝒜.triv i).inv ≫ (𝒜.V i).ι := by
        simp only [α, Iso.trans_inv, Iso.symm_inv, Category.assoc]
        rw [← Category.assoc (heRes i).hom, hhom_ι i, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      have hTeq : D₀.scheme.homOfLE hTR ≫ (siegelTrivOpen A I (𝒰.U j)).ι =
          D₀.scheme.homOfLE hTL ≫ (siegelTrivOpen A I (𝒰.U i)).ι :=
        (Scheme.homOfLE_ι _ hTR).trans (Scheme.homOfLE_ι _ hTL).symm
      simp only [SiegelTrivAut.trans, SiegelTrivAut.symm, Iso.trans_hom, Iso.symm_hom,
        Category.assoc]
      rw [← Category.assoc (((α j).res inf_le_right).iso.hom), hresR, Category.assoc, hαj,
        ← Category.assoc (D₀.scheme.homOfLE hTR), hTeq, Category.assoc,
        ← Category.assoc (((α i).res inf_le_left).iso.inv), hresL, Category.assoc, hαi]
    rw [hLHS, hRHS]

/-- **Isomorphism invariance of coboundary vanishing**: isomorphic pointed deformations $D_1 \cong
D_2$ have equivalent coboundary conditions across arbitrary local trivialization atlases. -/
theorem isCoboundary_iff_of_iso {D₁ D₂ : SiegelFirstOrderDeform A I} (e : D₁.Iso D₂)
    (𝒜₁ : SiegelDeformAtlas D₁ 𝒰) (𝒜₂ : SiegelDeformAtlas D₂ 𝒰) :
    𝒜₁.IsCoboundary ↔ 𝒜₂.IsCoboundary := by
  rw [𝒜₁.isCoboundary_iff_iso_trivial, 𝒜₂.isCoboundary_iff_iso_trivial]
  exact ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

end SiegelDeformAtlas

end GluingAtlasAndCechInjectivity

/-! ### 2. Square-Zero Units and Atiyah / $\mathrm{d}\log$ Čech $2$-Cocycle Obstruction -/

section LineBundleLiftObstruction

variable (k R I : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]

/-- Square-zero deformed unit $g(1 + \varepsilon h) = (g, g \cdot h) \in (R \oplus (R \otimes_k
I))^\times$ associated to a unit $g \in R^\times$ and additive perturbation $h \in R \otimes_k
I$. -/
@[expose] def siegelSqZeroUnit (g : Rˣ) (h : R ⊗[k] I) : (siegelSqZeroRing k R I)ˣ where
  val := TrivSqZeroExt.inl (g : R) + TrivSqZeroExt.inr ((g : R) • h)
  inv := TrivSqZeroExt.inl ((g⁻¹ : Rˣ) : R) + TrivSqZeroExt.inr (-(((g⁻¹ : Rˣ) : R) • h))
  val_inv := by
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_neg, smul_smul]
  inv_val := by
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_neg, smul_smul]

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
/-- Multiplicative-to-additive law for square-zero units:
$g_1(1 + \varepsilon h_1) \cdot g_2(1 + \varepsilon h_2) =
(g_1 g_2)(1 + \varepsilon (h_1 + h_2))$. -/
theorem siegelSqZeroUnit_mul (g₁ g₂ : Rˣ) (h₁ h₂ : R ⊗[k] I) :
    siegelSqZeroUnit k R I g₁ h₁ * siegelSqZeroUnit k R I g₂ h₂ =
      siegelSqZeroUnit k R I (g₁ * g₂) (h₁ + h₂) := by
  apply Units.ext; apply TrivSqZeroExt.ext
  · simp [siegelSqZeroUnit]
  · simp only [Units.val_mul, siegelSqZeroUnit, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, op_smul_eq_smul, smul_add, smul_smul]
    rw [mul_comm (g₂ : R) (g₁ : R), add_comm]

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
/-- Equality criterion for square-zero units: $g_1(1 + \varepsilon h_1) = g_2(1 + \varepsilon h_2)$
if and only if $g_1 = g_2$ and $h_1 = h_2$. -/
theorem siegelSqZeroUnit_eq_iff (g₁ g₂ : Rˣ) (h₁ h₂ : R ⊗[k] I) :
    siegelSqZeroUnit k R I g₁ h₁ = siegelSqZeroUnit k R I g₂ h₂ ↔ g₁ = g₂ ∧ h₁ = h₂ := by
  constructor
  · intro h
    have hval := congrArg Units.val h
    have hg : g₁ = g₂ :=
      Units.ext (by simpa [siegelSqZeroUnit] using congrArg TrivSqZeroExt.fst hval)
    subst hg
    have hsnd : (g₁ : R) • h₁ = (g₁ : R) • h₂ := by
      simpa [siegelSqZeroUnit] using congrArg TrivSqZeroExt.snd hval
    refine ⟨rfl, ?_⟩
    calc
      h₁ = ((g₁⁻¹ : Rˣ) : R) • ((g₁ : R) • h₁) := by rw [smul_smul, Units.inv_mul, one_smul]
      _ = ((g₁⁻¹ : Rˣ) : R) • ((g₁ : R) • h₂) := by rw [hsnd]
      _ = h₂ := by rw [smul_smul, Units.inv_mul, one_smul]
  · rintro ⟨rfl, rfl⟩; rfl

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
/-- The logarithmic derivative (Atiyah / $\mathrm{d}\log$ pairing) of a unit $g \in R^\times$ along
a square-zero derivation $\theta \in \mathrm{Der}_k(R, R \otimes_k I)$, defined by
$\mathrm{d}\log_\theta(g) = g^{-1} \cdot \theta(g) \in R \otimes_k I$. -/
@[expose] def siegelDlogObstruction (θ : Derivation k R (R ⊗[k] I)) (g : Rˣ) : R ⊗[k] I :=
  ((g⁻¹ : Rˣ) : R) • θ (g : R)

/-- Action of a square-zero derivation automorphism $\tau_\theta = \mathrm{id} + \varepsilon \theta$
on a lifted transition unit $g(1 + \varepsilon h)$:
$\tau_\theta(g(1 + \varepsilon h)) = g(1 + \varepsilon (h + g^{-1}\theta(g)))$. -/
theorem siegelDerToSqZeroAut_apply_unit (θ : Derivation k R (R ⊗[k] I)) (g : Rˣ)
    (h : R ⊗[k] I) :
    siegelDerToSqZeroAut θ (siegelSqZeroUnit k R I g h : siegelSqZeroRing k R I) =
      (siegelSqZeroUnit k R I g (h + siegelDlogObstruction k R I θ g) :
        siegelSqZeroRing k R I) := by
  apply TrivSqZeroExt.ext <;>
    simp [siegelDerToSqZeroAut_apply, siegelSqZeroUnit, siegelDlogObstruction, smul_add, smul_smul]

/-- **Exact Čech $2$-cocycle line-bundle lifting criterion (valid in every characteristic)**:
given line-bundle transition units $g_{ij} g_{jk} = g_{ik}$ in $R^\times$ and a deformation
transition automorphism $\tau_{ij} = \mathrm{id} + \varepsilon \theta_{ij}$, lifted transition
units $\widetilde{g}_{ab} = g_{ab}(1 + \varepsilon h_{ab})$ satisfy the deformed cocycle equation
$\widetilde{g}_{ij} \cdot \tau_{ij}(\widetilde{g}_{jk}) = \widetilde{g}_{ik}$ if and only if
$h_{ij} + h_{jk} - h_{ik} = -g_{jk}^{-1} \theta_{ij}(g_{jk})$. -/
theorem siegelLineBundleLift_cocycle_iff (θ_ij : Derivation k R (R ⊗[k] I))
    (g_ij g_jk g_ik : Rˣ) (hg : g_ij * g_jk = g_ik) (h_ij h_jk h_ik : R ⊗[k] I) :
    (siegelSqZeroUnit k R I g_ij h_ij : siegelSqZeroRing k R I) *
        siegelDerToSqZeroAut θ_ij (siegelSqZeroUnit k R I g_jk h_jk) =
      (siegelSqZeroUnit k R I g_ik h_ik : siegelSqZeroRing k R I) ↔
      h_ij + h_jk - h_ik = -siegelDlogObstruction k R I θ_ij g_jk := by
  rw [siegelDerToSqZeroAut_apply_unit]
  have hmul := congrArg Units.val (siegelSqZeroUnit_mul k R I g_ij g_jk h_ij
    (h_jk + siegelDlogObstruction k R I θ_ij g_jk))
  rw [← Units.val_mul, hmul, hg]
  have heq :
      (siegelSqZeroUnit k R I g_ik (h_ij + (h_jk + siegelDlogObstruction k R I θ_ij g_jk)) :
        siegelSqZeroRing k R I) =
      (siegelSqZeroUnit k R I g_ik h_ik : siegelSqZeroRing k R I) ↔
      h_ij + (h_jk + siegelDlogObstruction k R I θ_ij g_jk) = h_ik :=
    ⟨fun h ↦ ((siegelSqZeroUnit_eq_iff k R I g_ik g_ik _ _).mp (Units.ext h)).2, fun h ↦ by rw [h]⟩
  rw [heq]
  constructor
  · intro h; rw [← h]; abel
  · intro h
    calc
      h_ij + (h_jk + siegelDlogObstruction k R I θ_ij g_jk)
          = (h_ij + h_jk - h_ik) + h_ik + siegelDlogObstruction k R I θ_ij g_jk := by abel
      _ = h_ik := by rw [h]; abel

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
/-- **Logarithmic derivative cocycle law**: for any unit cocycle $g_{jk} g_{kl} = g_{jl}$ and
derivation $1$-cocycle $\theta_{ij} + \theta_{jk} = \theta_{ik}$, the Atiyah / $\mathrm{d}\log$
obstruction $c_{ijk} = g_{jk}^{-1} \theta_{ij}(g_{jk})$ satisfies the exact Čech $2$-cocycle
identity $c_{jkl} - c_{ikl} + c_{ijl} - c_{ijk} = 0$. -/
theorem siegelLineBundleObstruction_isCocycle
    (θ_ij θ_jk θ_ik : Derivation k R (R ⊗[k] I)) (hθ : θ_ij + θ_jk = θ_ik)
    (g_jk g_kl g_jl : Rˣ) (hg : g_jk * g_kl = g_jl) :
    siegelDlogObstruction k R I θ_jk g_kl -
      siegelDlogObstruction k R I θ_ik g_kl +
      siegelDlogObstruction k R I θ_ij g_jl -
      siegelDlogObstruction k R I θ_ij g_jk = 0 := by
  have hdlog_mul :
      siegelDlogObstruction k R I θ_ij g_jl =
        siegelDlogObstruction k R I θ_ij g_jk + siegelDlogObstruction k R I θ_ij g_kl := by
    rw [← hg, siegelDlogObstruction, siegelDlogObstruction, siegelDlogObstruction]
    simp only [Units.val_mul, Derivation.leibniz, mul_inv_rev, smul_add, smul_smul]
    have h1 : (((g_kl⁻¹ : Rˣ) : R) * ((g_jk⁻¹ : Rˣ) : R)) * (g_jk : R) = ((g_kl⁻¹ : Rˣ) : R) := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    have h2 : (((g_kl⁻¹ : Rˣ) : R) * ((g_jk⁻¹ : Rˣ) : R)) * (g_kl : R) = ((g_jk⁻¹ : Rˣ) : R) := by
      rw [mul_comm ((g_kl⁻¹ : Rˣ) : R), mul_assoc, Units.inv_mul, mul_one]
    rw [h1, h2, add_comm]
  have hdlog_add :
      siegelDlogObstruction k R I θ_ik g_kl =
        siegelDlogObstruction k R I θ_ij g_kl + siegelDlogObstruction k R I θ_jk g_kl := by
    rw [← hθ, siegelDlogObstruction, siegelDlogObstruction, siegelDlogObstruction,
      add_apply, smul_add]
  rw [hdlog_mul, hdlog_add]
  abel

end LineBundleLiftObstruction

/-! ### 3. Norman--Oort / Faltings--Chai Symmetry Obstruction and $\mathrm{Sym}^2$ Dimension -/

section NormanOortSymmetryObstruction

variable (k : Type u) [CommRing k]

/-- The $k$-submodule of symmetric $g \times g$ matrices $\{ B \in M_g(k) \mid B^{\mathsf{T}} = B
\}$, representing the polarized first-order deformation tangent space
$\mathrm{Sym}^2(\mathrm{Lie}(A))$ in arbitrary genus $g$ (whereas
$\mathrm{Sym}^2(\mathrm{Lie}(A)^\vee)$ is the cotangent space $\Omega^1_{\mathcal{A}_g, [A]}$). -/
@[expose] def siegelSymMatrixSubmodule (g : ℕ) : Submodule k (Matrix (Fin g) (Fin g) k) where
  carrier := {B | Bᵀ = B}
  add_mem' {A B} hA hB := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by change (0 : Matrix (Fin g) (Fin g) k)ᵀ = 0; exact Matrix.transpose_zero
  smul_mem' c {B} hB := by change (c • B)ᵀ = c • B; rw [Matrix.transpose_smul, hB]

/-- The $k$-submodule of alternating $g \times g$ matrices
$\{ B \in M_g(k) \mid \forall i,\; B_{ii} = 0 \;\land\; \forall i j,\; B_{ij} + B_{ji} = 0 \}$,
representing the polarization obstruction space $\Lambda^2(\mathrm{Lie}(A))$. -/
@[expose] def siegelAltMatrixSubmodule (g : ℕ) : Submodule k (Matrix (Fin g) (Fin g) k) where
  carrier := {B | (∀ i, B i i = 0) ∧ ∀ i j, B i j + B j i = 0}
  add_mem' {A B} hA hB :=
    ⟨fun i ↦ by simp [hA.1 i, hB.1 i],
      fun i j ↦ by simp only [Matrix.add_apply]; linear_combination hA.2 i j + hB.2 i j⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ zero_add 0⟩
  smul_mem' c {B} hB :=
    ⟨fun i ↦ by simp [hB.1 i],
      fun i j ↦ by simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, hB.2 i j, mul_zero]⟩

/-- The alternating cup-product polarization obstruction map
$\mathrm{ob} : M_g(k) \to_k \mathrm{Map}(\{(a, b) \mid a < b\}, k)$ sending $B$ to
$(B_{ba} - B_{ab})_{a < b}$, representing the class
$\mathrm{KS}(A_\varepsilon) \smile c_1(\mathcal{L})
\in \Lambda^2 H^1(A, \mathcal{O}_A) \hookrightarrow H^2(A, \mathcal{O}_A)$. -/
@[expose] def siegelPolarizationObstructionMap (g : ℕ) :
    Matrix (Fin g) (Fin g) k →ₗ[k] ({p : Fin g × Fin g // p.1 < p.2} → k) where
  toFun B p := B p.1.2 p.1.1 - B p.1.1 p.1.2
  map_add' A B := by ext p; simp only [Matrix.add_apply, Pi.add_apply]; ring
  map_smul' c B := by
    ext p; simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- **Norman--Oort / Faltings--Chai symmetry obstruction theorem (all characteristics)**:
a Kodaira--Spencer matrix $B \in M_g(k)$ has vanishing cup-product polarization obstruction if and
only if $B^{\mathsf{T}} = B$, i.e. $B \in \mathrm{Sym}^2_g(k)$. -/
theorem siegelPolarizationObstruction_eq_zero_iff_sym (g : ℕ) (B : Matrix (Fin g) (Fin g) k) :
    siegelPolarizationObstructionMap k g B = 0 ↔ B ∈ siegelSymMatrixSubmodule k g := by
  constructor
  · intro h; change Bᵀ = B; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact sub_eq_zero.mp (congrFun h ⟨(i, j), hij⟩)
    · rfl
    · exact (sub_eq_zero.mp (congrFun h ⟨(j, i), hji⟩)).symm
  · intro hB; ext ⟨⟨i, j⟩, _⟩
    exact sub_eq_zero.mpr (congrArg (fun M : Matrix (Fin g) (Fin g) k ↦ M i j) hB)

/-- Explicit $k$-linear equivalence between symmetric $g \times g$ matrices and upper-triangular
entries $\{(i, j) \in \mathrm{Fin}\,g \times \mathrm{Fin}\,g \mid i \le j\}$. -/
@[expose] def siegelSymMatrixEquivUpperTri (g : ℕ) :
    siegelSymMatrixSubmodule k g ≃ₗ[k] ({p : Fin g × Fin g // p.1 ≤ p.2} → k) where
  toFun B p := B.1 p.1.1 p.1.2
  invFun v :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩, by
      ext i j
      change (if h : j ≤ i then v ⟨(j, i), h⟩ else v ⟨(i, j), le_of_not_ge h⟩) =
        (if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩)
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · cases le_antisymm hij hji; simp
        · simp [hij, hji]
      · simp [hij, le_of_not_ge hij]⟩
  left_inv B := by
    apply Subtype.ext; ext i j
    by_cases hij : i ≤ j
    · simp [hij]
    · simp only [Matrix.of_apply, hij, ↓reduceDIte]
      exact congrArg (fun M : Matrix (Fin g) (Fin g) k ↦ M i j) B.2
  right_inv v := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem card_upperTri_fin (g : ℕ) :
    Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} = g * (g + 1) / 2 := by
  induction g with
  | zero => simp
  | succ n ih =>
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
        {p : Fin n × Fin n // p.1 ≤ p.2} ⊕ Fin (n + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ if hj : j.val < n then
            Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩ else Sum.inr i
        invFun := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(Fin.castSucc i, Fin.castSucc j), hij⟩
          | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases hj : j.val < n
          · simp [hj]
          · have hjeq : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
            subst hjeq; simp
        right_inv := fun | .inl p => by simp [p.1.2.isLt] | .inr _ => by simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih]
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
    have hmul : (n + 1) * (n + 1 + 1) = 2 * (m + n + 1) := by linarith
    rw [hm, hmul]; omega

/-- **General-genus dimension theorem**: over any commutative ring with strong rank condition (in
particular any field $k$), $\dim_k \mathrm{Sym}^2_g(k) = g(g + 1)/2$. -/
theorem siegelSymMatrix_finrank [StrongRankCondition k] (g : ℕ) :
    Module.finrank k (siegelSymMatrixSubmodule k g) = g * (g + 1) / 2 := by
  rw [(siegelSymMatrixEquivUpperTri k g).finrank_eq, Module.finrank_pi, card_upperTri_fin]

/-- For abelian surfaces ($g = 2$), $\dim_k \mathrm{Sym}^2_2(k) = 3$ in every characteristic. -/
theorem siegelSymMatrix_finrank_two [StrongRankCondition k] :
    Module.finrank k (siegelSymMatrixSubmodule k 2) = 3 :=
  siegelSymMatrix_finrank k 2

/-- For abelian threefolds ($g = 3$), $\dim_k \mathrm{Sym}^2_3(k) = 6$. -/
theorem siegelSymMatrix_finrank_three [StrongRankCondition k] :
    Module.finrank k (siegelSymMatrixSubmodule k 3) = 6 :=
  siegelSymMatrix_finrank k 3

/-- Direct $k$-linear identification between `siegelSymMatrixSubmodule k 2` and
`SiegelModuliStack.modStackSymSubmodule k`. -/
@[expose] def siegelSymMatrix2EquivModStack :
    siegelSymMatrixSubmodule k 2 ≃ₗ[k] modStackSymSubmodule k :=
  LinearEquiv.refl k _

/-- Direct bridge between the Norman--Oort cup-product symmetry obstruction and the
Grothendieck--Messing Lagrangian isotropy theorem in `SiegelModuliStack`: a $2 \times 2$
Kodaira--Spencer matrix $B$ has vanishing polarization obstruction iff its first-order Hodge lift
`modStackFirstOrderLift B` is $J_4$-isotropic. -/
theorem siegelPolarizationObstruction_iff_grothendieckMessing (B : Matrix (Fin 2) (Fin 2) k) :
    siegelPolarizationObstructionMap k 2 B = 0 ↔
      ∀ u v : Fin 2 → k,
        modStackSympPairing (DualNumber k)
          (modStackFirstOrderLift B u) (modStackFirstOrderLift B v) = 0 := by
  rw [siegelPolarizationObstruction_eq_zero_iff_sym, modStack_grothendieckMessing_isotropic_iff_sym]
  rfl

/-- Direct-sum splitting $M_g(k) = \mathrm{Sym}^2_g(k) \oplus \Lambda^2_g(k)$ in every genus $g$
whenever $2 \in k^\times$. -/
theorem siegelMatrix_isCompl_sym_alt (g : ℕ) (h2 : IsUnit (2 : k)) :
    IsCompl (siegelSymMatrixSubmodule k g) (siegelAltMatrixSubmodule k g) := by
  rcases h2 with ⟨u, hu⟩
  have hinv : (u⁻¹ : kˣ).val * (2 : k) = 1 := by rw [← hu]; exact Units.inv_mul u
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; intro B ⟨hBsym, hBalt⟩; change B = 0; ext i j
    have hji : B j i = B i j := congrArg (fun M : Matrix (Fin g) (Fin g) k ↦ M i j) hBsym
    have h2b : (2 : k) * B i j = 0 := by
      have h := hBalt.2 i j; rw [hji] at h; linear_combination h
    change B i j = 0
    linear_combination -B i j * hinv + (u⁻¹ : kˣ).val * h2b
  · rw [codisjoint_iff, eq_top_iff]; intro B _
    let half : k := (u⁻¹ : kˣ).val
    let S : Matrix (Fin g) (Fin g) k := half • (B + Bᵀ)
    let A : Matrix (Fin g) (Fin g) k := half • (B - Bᵀ)
    have hS : S ∈ siegelSymMatrixSubmodule k g := by
      change (half • (B + Bᵀ))ᵀ = half • (B + Bᵀ)
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have hA : A ∈ siegelAltMatrixSubmodule k g :=
      ⟨fun i ↦ by simp [A], fun i j ↦ by
        simp only [A, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
        ring⟩
    have hsum : S + A = B := by
      ext i j
      simp only [S, A, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, smul_eq_mul]
      linear_combination B i j * hinv
    rw [← hsum]; exact Submodule.add_mem_sup hS hA

end NormanOortSymmetryObstruction

section CoordinateFreePolarization

variable {k : Type u} [Field k] (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
  (pol : Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1 ≃ₗ[k] A.TangentSpace)

/-- Matrix coordinate representation of $\mathrm{Hom}_k(\mathrm{Lie}(A)^\vee, H^1(A,
\mathcal{O}_A))$ via $(d\lambda)^{-1} : H^1(A, \mathcal{O}_A) \simeq_k \mathrm{Lie}(A)$ and a
basis $e$ of $\mathrm{Lie}(A)$, transforming by congruence $P^{\mathsf{T}} M P$ under basis
changes of $\mathrm{Lie}(A)$. -/
@[expose] def siegelPolHomEquivMatrix {g : ℕ} (e : Module.Basis (Fin g) k A.TangentSpace) :
    (Module.Dual k A.TangentSpace →ₗ[k]
      Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) ≃ₗ[k]
      Matrix (Fin g) (Fin g) k :=
  (LinearEquiv.arrowCongr (LinearEquiv.refl k (Module.Dual k A.TangentSpace)) pol).trans
    (LinearMap.toMatrix e.dualBasis e)

/-- Coordinate-free polarized first-order deformation tangent subspace
$\mathrm{Sym}^2(\mathrm{Lie}(A)) \subset \mathrm{Hom}_k(\mathrm{Lie}(A)^\vee, H^1(A,
\mathcal{O}_A))$ (as opposed to the cotangent space $\mathrm{Sym}^2(\mathrm{Lie}(A)^\vee)$), cut
out by $(d\lambda)^{-1} : H^1(A, \mathcal{O}_A) \simeq_k \mathrm{Lie}(A)$ via symmetry of
$(\alpha, \beta) \mapsto \beta((d\lambda)^{-1}(\psi(\alpha)))$. -/
@[expose] def siegelPolSymSubmodule :
    Submodule k
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1) where
  carrier := {ψ | ∀ α β : Module.Dual k A.TangentSpace, β (pol (ψ α)) = α (pol (ψ β))}
  add_mem' {ψ₁ ψ₂} h₁ h₂ α β := by simp only [LinearMap.add_apply, map_add, h₁ α β, h₂ α β]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h α β := by simp only [LinearMap.smul_apply, map_smul, h α β]

/-- For any basis $e$ of $\mathrm{Lie}(A)$, `siegelPolHomEquivMatrix A pol e` restricts to a
$k$-linear equivalence identifying `siegelPolSymSubmodule A pol` with
`siegelSymMatrixSubmodule k g`. -/
@[expose] def siegelPolSymSubmoduleEquivMatrix {g : ℕ}
    (e : Module.Basis (Fin g) k A.TangentSpace) :
    siegelPolSymSubmodule A pol ≃ₗ[k] siegelSymMatrixSubmodule k g where
  toFun x := ⟨siegelPolHomEquivMatrix A pol e x.1, by
    ext i j
    rw [Matrix.transpose_apply, siegelPolHomEquivMatrix, LinearEquiv.trans_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← e.dualBasis_apply,
      ← e.dualBasis_apply]
    exact x.2 (e.dualBasis i) (e.dualBasis j)⟩
  invFun B := ⟨(siegelPolHomEquivMatrix A pol e).symm B.1, by
    intro α β
    let ψ := (siegelPolHomEquivMatrix A pol e).symm B.1
    have hentry (i j : Fin g) : B.1 i j = e.dualBasis i (pol (ψ (e.dualBasis j))) := by
      have h := congrFun (congrFun ((siegelPolHomEquivMatrix A pol e).apply_symm_apply B.1) i) j
      rw [← h, siegelPolHomEquivMatrix, LinearEquiv.trans_apply, LinearMap.toMatrix_apply,
        ← e.dualBasis_apply]; rfl
    have hbas (i j : Fin g) :
        e.dualBasis j (pol (ψ (e.dualBasis i))) = e.dualBasis i (pol (ψ (e.dualBasis j))) := by
      rw [← hentry j i, ← hentry i j]
      exact congrArg (fun M : Matrix (Fin g) (Fin g) k ↦ M i j) B.2
    change β (pol (ψ α)) = α (pol (ψ β))
    rw [← e.dualBasis.sum_repr α, ← e.dualBasis.sum_repr β]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbas i j, mul_left_comm]⟩
  left_inv x := Subtype.ext ((siegelPolHomEquivMatrix A pol e).symm_apply_apply x.1)
  right_inv B := Subtype.ext ((siegelPolHomEquivMatrix A pol e).apply_symm_apply B.1)
  map_add' x y := Subtype.ext (map_add (siegelPolHomEquivMatrix A pol e) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (siegelPolHomEquivMatrix A pol e) c x.1)

/-- Dimension of the coordinate-free polarized deformation tangent subspace
`siegelPolSymSubmodule A pol` over a field $k$ is $g(g + 1)/2$ for $g = \dim_k \mathrm{Lie}(A)$
(hence $3$ for abelian surfaces $g = 2$). -/
theorem siegelPolSymSubmodule_finrank :
    Module.finrank k (siegelPolSymSubmodule A pol) =
      Module.finrank k A.TangentSpace * (Module.finrank k A.TangentSpace + 1) / 2 := by
  rw [(siegelPolSymSubmoduleEquivMatrix A pol (Module.finBasis k A.TangentSpace)).finrank_eq,
    siegelSymMatrix_finrank]

/-- Finite-dimensionality of `siegelPolSymSubmodule A pol`. -/
instance instFiniteDimensionalSiegelPolSymSubmodule :
    Module.Finite k (siegelPolSymSubmodule A pol) :=
  Module.Finite.equiv
    ((siegelPolSymSubmoduleEquivMatrix A pol (Module.finBasis k A.TangentSpace)).trans
      (siegelSymMatrixEquivUpperTri k (Module.finrank k A.TangentSpace))).symm

end CoordinateFreePolarization

/-! ### 4. Étale Level-$M$ Rigidity, Serre's Lemma, and Unconditional Tangent Bound -/

section EtaleLevelRigidityAndTangentBound

variable {k : Type u} [Field k]

/-- **Étale level-$M$ torsion criterion**: whenever $(M : k) \neq 0$, multiplication by $M$ on
any abelian variety $A / k$ is an étale isogeny and the $M$-torsion group scheme $A[M]$ is
étale over $\mathrm{Spec}\,k$. -/
theorem siegelEtale_torsion_of_ne_zero (A : AbelianVariety k) (M : ℤ) (hMk : (M : k) ≠ 0) :
    AbelianVariety.IsIsogeny (AbelianVariety.mulBy A M) ∧
      Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A M)) ∧
      Etale (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.hom :=
  ⟨AbelianVariety.isIsogeny_mulBy_of_ne_zero A hMk,
    AbelianVariety.etale_mulBy_of_ne_zero A hMk,
    AbelianVariety.etale_torsion_of_ne_zero A hMk⟩

/-- **Unique infinitesimal lifting of $M$-torsion along square-zero extensions**: whenever
$(M : k) \neq 0$, every $k$-point $t_0$ of $A[M]$ admits a **unique** lift over
$\mathrm{Spec}(k \oplus I)$ along `siegelSqZeroClosedImm k I`. -/
@[instance_reducible, expose]
def siegelUniqueLiftTorsionOfSqZero (A : AbelianVariety k) (I : Type u) [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] (M : ℤ) (hMk : (M : k) ≠ 0)
    (t₀ : Spec (CommRingCat.of k) ⟶
      (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.left)
    (ht₀ : t₀ ≫ (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.hom =
      𝟙 (Spec (CommRingCat.of k))) :
    Unique (Scheme.RelativeMorphismLift (siegelSqZeroClosedImm k I)
      (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.hom t₀
      (siegelSqZeroStruct k I)) :=
  let _ : Etale (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.hom :=
    AbelianVariety.etale_torsion_of_ne_zero A hMk
  Scheme.uniqueRelativeMorphismLiftOfEtale (siegelSqZeroClosedImm k I)
    (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A M).X.hom t₀ (siegelSqZeroStruct k I) (by
      rw [siegelSqZeroClosedImm_comp_struct, ht₀])

/-- **Unique infinitesimal lifting along $[M]_A$**: whenever $(M : k) \neq 0$, any lift along
`siegelSqZeroClosedImm k I` over $[M]_A$ is unique. -/
@[instance_reducible, expose]
def siegelUniqueLiftMulByOfSqZero (A : AbelianVariety k) (I : Type u) [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] (M : ℤ) (hMk : (M : k) ≠ 0)
    (t₀ : Spec (CommRingCat.of k) ⟶ A.toScheme)
    (h : siegelSqZeroSpec k I ⟶ A.toScheme)
    (hw : siegelSqZeroClosedImm k I ≫ h =
      t₀ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A M)) :
    Unique (Scheme.RelativeMorphismLift (siegelSqZeroClosedImm k I)
      (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A M)) t₀ h) :=
  let _ : Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A M)) :=
    AbelianVariety.etale_mulBy_of_ne_zero A hMk
  Scheme.uniqueRelativeMorphismLiftOfEtale (siegelSqZeroClosedImm k I)
    (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A M)) t₀ h hw

open scoped CategoryTheory.MonObj in
/-- **Zero-section infinitesimal translation rigidity**: on the base-changed group scheme
$A \times_k \mathrm{Spec}(k \oplus I)$, right translation by a section $s$ fixes the zero section
$1$ if and only if $s = 1$. -/
theorem siegelZeroSection_translation_rigid (A : AbelianVariety k) (I : Type u) [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (s : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ siegelTrivOver A I) :
    (1 : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ siegelTrivOver A I) ≫
        ((𝟙 (siegelTrivOver A I) : siegelTrivOver A I ⟶ siegelTrivOver A I) *
          (CartesianMonoidalCategory.toUnit (siegelTrivOver A I) ≫ s)) = 1 ↔
      s = 1 := by
  have hu : (1 : 𝟙_ (Over (siegelSqZeroSpec k I)) ⟶ siegelTrivOver A I) ≫
      CartesianMonoidalCategory.toUnit (siegelTrivOver A I) = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, hu, Category.id_comp, one_mul]

/-- **Arithmetic Serre level-$M$ rigidity ($M \ge 3$)**: the central inversion $-1$ acts
nontrivially modulo every integer $M \ge 3$ (whereas $-1 \equiv 1 \pmod{2}$). -/
theorem siegelSerre_neg_one_ne_one_zmod {M : ℕ} (hM : 3 ≤ M) : (-1 : ZMod M) ≠ 1 := by
  intro h
  have hdvd : M ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 M).mp (by linear_combination -h : (2 : ZMod M) = 0)
  have hle : M ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **General-genus unconditional polarized tangent dimension bound**: for ANY $k$-vector space $M$
(with **no** prior `FiniteDimensional k M` assumption!), if the directional Kodaira--Spencer map
`ksDir : M →ₗ[k] Hom_k(Lie(A)∨, H¹(A, 𝒪_A))` is injective (zero kernel) and lands in the
coordinate-free polarized tangent subspace `siegelPolSymSubmodule A pol`, then $M$ is
finite-dimensional and $\dim_k M \le g(g + 1)/2$ for $g = \dim_k \mathrm{Lie}(A)$. -/
theorem siegelPolarizedTangent_finrank_le {M : Type u} [AddCommGroup M] [Module k M]
    (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    (pol : Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1 ≃ₗ[k] A.TangentSpace)
    (ksDir : M →ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1))
    (hinj : ∀ l : M, ksDir l = 0 → l = 0)
    (hsym : ∀ l : M, ksDir l ∈ siegelPolSymSubmodule A pol) :
    Module.Finite k M ∧
      Module.finrank k M ≤
        Module.finrank k A.TangentSpace * (Module.finrank k A.TangentSpace + 1) / 2 := by
  let f : M →ₗ[k] siegelPolSymSubmodule A pol :=
    ksDir.codRestrict (siegelPolSymSubmodule A pol) hsym
  have hf_inj : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun l hl ↦ hinj l (congrArg Subtype.val hl)
  let eqU := (siegelPolSymSubmoduleEquivMatrix A pol (Module.finBasis k A.TangentSpace)).trans
    (siegelSymMatrixEquivUpperTri k (Module.finrank k A.TangentSpace))
  have _ : Module.Finite k (siegelPolSymSubmodule A pol) := Module.Finite.equiv eqU.symm
  refine ⟨Module.Finite.of_injective (eqU.toLinearMap.comp f) (eqU.injective.comp hf_inj), ?_⟩
  exact (LinearMap.finrank_le_finrank_of_injective hf_inj).trans_eq
    (siegelPolSymSubmodule_finrank A pol)

/-- **Unconditional genus-$2$ Siegel threefold tangent bound (`Module.finrank k M ≤ 3`)**: for any
$k$-vector space $M$ (without prior finite-dimensionality), an injective directional
Kodaira--Spencer map into `siegelPolSymSubmodule A pol` for an abelian surface $A / k$
($\dim_k \mathrm{Lie}(A) = 2$) implies `Module.Finite k M` and `Module.finrank k M ≤ 3`. -/
theorem siegelSurfacePolarizedTangent_finrank_le_three {M : Type u} [AddCommGroup M] [Module k M]
    (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    (hdim : Module.finrank k A.TangentSpace = 2)
    (pol : Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1 ≃ₗ[k] A.TangentSpace)
    (ksDir : M →ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1))
    (hinj : ∀ l : M, ksDir l = 0 → l = 0)
    (hsym : ∀ l : M, ksDir l ∈ siegelPolSymSubmodule A pol) :
    Module.Finite k M ∧ Module.finrank k M ≤ 3 := by
  simpa [hdim] using siegelPolarizedTangent_finrank_le A pol ksDir hinj hsym

/-- **Matrix-form genus-$2$ tangent bound** landing directly in `modStackSymSubmodule k`:
for any $k$-vector space $M$ (without prior finite-dimensionality), any $k$-linear map
$B : M \to_k M_2(k)$ with trivial kernel and vanishing polarization obstruction
$\mathrm{ob}(B(l)) = 0$ satisfies `Module.Finite k M` and `Module.finrank k M ≤ 3`. -/
theorem siegelSurfaceMatrixTangent_finrank_le_three {M : Type u} [AddCommGroup M] [Module k M]
    (B : M →ₗ[k] Matrix (Fin 2) (Fin 2) k)
    (hinj : ∀ l : M, B l = 0 → l = 0)
    (hob : ∀ l : M, siegelPolarizationObstructionMap k 2 (B l) = 0) :
    Module.Finite k M ∧ Module.finrank k M ≤ 3 := by
  have hsym : ∀ l : M, B l ∈ siegelSymMatrixSubmodule k 2 := fun l ↦
    (siegelPolarizationObstruction_eq_zero_iff_sym k 2 (B l)).mp (hob l)
  let f : M →ₗ[k] siegelSymMatrixSubmodule k 2 := B.codRestrict (siegelSymMatrixSubmodule k 2) hsym
  have hf_inj : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun l hl ↦ hinj l (congrArg Subtype.val hl)
  let eqU := siegelSymMatrixEquivUpperTri k 2
  have _ : Module.Finite k (siegelSymMatrixSubmodule k 2) := Module.Finite.equiv eqU.symm
  refine ⟨Module.Finite.of_injective (eqU.toLinearMap.comp f) (eqU.injective.comp hf_inj), ?_⟩
  exact (LinearMap.finrank_le_finrank_of_injective hf_inj).trans_eq (siegelSymMatrix_finrank_two k)

/-- **Dual-space formulation (`I = M`, bounding `Module.Dual k M`)**: an injective Kodaira--Spencer
map $M^* \hookrightarrow \mathrm{Sym}^2(\mathrm{Lie}(A))$ for an abelian surface $A / k$
($\dim_k \mathrm{Lie}(A) = 2$) yields `Module.Finite k (Module.Dual k M)` and
`Module.finrank k (Module.Dual k M) ≤ 3`. -/
theorem siegelSurfaceDualTangent_finrank_le_three {M : Type u} [AddCommGroup M] [Module k M]
    (A : AbelianVariety k) [A.toScheme.Over (Spec (CommRingCat.of k))]
    (hdim : Module.finrank k A.TangentSpace = 2)
    (pol : Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1 ≃ₗ[k] A.TangentSpace)
    (ksDual : Module.Dual k M →ₗ[k]
      (Module.Dual k A.TangentSpace →ₗ[k]
        Scheme.Modules.Cohomology (𝟙_ A.toScheme.Modules) 1))
    (hinj : ∀ α : Module.Dual k M, ksDual α = 0 → α = 0)
    (hsym : ∀ α : Module.Dual k M, ksDual α ∈ siegelPolSymSubmodule A pol) :
    Module.Finite k (Module.Dual k M) ∧ Module.finrank k (Module.Dual k M) ≤ 3 :=
  siegelSurfacePolarizedTangent_finrank_le_three A hdim pol ksDual hinj hsym

end EtaleLevelRigidityAndTangentBound

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
