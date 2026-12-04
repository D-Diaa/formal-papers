/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.NoetherianSerre
public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSerreVanishing
public import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
public import PaperLib.AlgebraicGeometry.Deformation.CotangentDeformation
public import PaperLib.AlgebraicGeometry.Deformation.FormalTower
public import PaperLib.AlgebraicGeometry.Deformation.InfinitesimalLifting
public import PaperLib.AlgebraicGeometry.Deformation.SchlessingerFunctor
public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Grothendieck Unobstructed Infinitesimal and Formal Deformation Lifting

Standalone core for unobstructed infinitesimal and formal deformation lifting of smooth
proper schemes and ample line bundles (Grothendieck, *SGA 1* Exp. III; *ÉGA III₁* §2.6, §5.4;
Illusie, *Complexe Cotangent et Déformations I*): small square-zero extensions and jet towers,
Čech tangent/line-bundle obstruction classes and $H^1$-torsors, ÉGA III₁ Cor. 2.6.2 ampleness
preservation across thickenings, polarized deformation towers (`PolarizedDeformationTower`,
`projectiveLineFormalTower`), and closed `0`-binder ground realizations and counterexamples.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace IsLocalRing
  AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Deformation
  TauCeti.Deformation.ArtinLocalAlg
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped Polynomial DualNumber TensorProduct
universe u v w
namespace PaperLib.AlgebraicGeometry.Deformation

/-! ### Section 1: Small Square-Zero Extensions, Tangent Sheaf, and Čech Obstruction Torsors -/

section SmallExtensionsAndJets
section SmallExtensionExact
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
/-- Exactness and square-zero annihilation of $0 \to I \to A' \xrightarrow{p} A \to 0$. -/
theorem smallSqZero_exact_seq {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [hp : IsAnnihilatedHom p] :
    Function.Injective (AnnihilatedKer.val (f := p)) ∧
      Set.range (AnnihilatedKer.val (f := p)) = (RingHom.ker p.hom.left.hom : Set A'.obj.left) ∧
      Function.Surjective p.hom.left.hom ∧ RingHom.ker p.hom.left.hom ^ 2 = ⊥ ∧
      maximalIdeal A'.obj.left * RingHom.ker p.hom.left.hom = ⊥ :=
  ⟨fun _ _ h ↦ AnnihilatedKer.ext h,
    Set.ext fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩,
    hp.surjective, hp.isSquareZeroHom.ker_sq_eq_bot, hp.maximalIdeal_mul_ker⟩
/-- Every small extension `p : A' ⟶ A` has a one-dimensional $k$-vector space kernel. -/
theorem finrank_annihilatedKer_of_small {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (hp : IsSmallExtension p) :
    let _ := hp.isAnnihilatedHom; Module.finrank k (AnnihilatedKer p) = 1 :=
  let _ := hp.isAnnihilatedHom; finrank_annihilatedKer_of_isSmallExtension hp
end SmallExtensionExact
private lemma factor_pow_succ_maxIdeal_mul_ker (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    maximalIdeal (R ⧸ maximalIdeal R ^ (n + 2)) * RingHom.ker (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := maximalIdeal R) (Nat.le_succ (n + 1)))) = ⊥ := by
  let q := Ideal.Quotient.mk (maximalIdeal R ^ (n + 2))
  have _ : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal R)
      (Nat.le_succ (n + 1)))) = (maximalIdeal R ^ (n + 1)).map q := by
    ext x; refine Quotient.inductionOn' x fun r ↦ ?_
    change Ideal.Quotient.mk _ r = 0 ↔ q r ∈ (maximalIdeal R ^ (n + 1)).map q
    rw [Ideal.Quotient.eq_zero_iff_mem]; refine ⟨Ideal.mem_map_of_mem q, fun hr ↦ ?_⟩
    obtain ⟨s, hs, hsr⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hr
    have hsub : r - s ∈ maximalIdeal R ^ (n + 2) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact hsr.symm
    simpa using add_mem (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) hsub) hs
  rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, hker,
    ← Ideal.map_mul, ← pow_succ', Ideal.map_eq_bot_iff_le_ker]
  exact le_of_eq (Ideal.mk_ker (I := maximalIdeal R ^ (n + 2))).symm
/-- Every jet transition `jetTransition R n : R / 𝔪^{n+2} ⟶ R / 𝔪^{n+1}` is annihilated. -/
theorem isAnnihilatedHom_jetTransition (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ) : IsAnnihilatedHom (jetTransition R n) where
  surjective := (instIsSquareZeroHomJetTransition R n).surjective
  maximalIdeal_mul_ker := by
    rw [show (jetTransition R n).hom.left.hom = Ideal.Quotient.factorₐ R
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) from homMk'_hom_left_hom _ _]
    exact factor_pow_succ_maxIdeal_mul_ker R n
/-- Every `jetTransition R n` factors as a finite small-extension chain. -/
theorem isSmallExtensionChain_jetTransition (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ) : IsSmallExtensionChain (jetTransition R n) :=
  isSmallExtensionChain_of_surjective (instIsSquareZeroHomJetTransition R n).surjective
open scoped WittVector.ConstantCoeff in
/-- Every $p$-typical Witt jet transition `wittJetTransition k p n` is an annihilated extension. -/
theorem isAnnihilatedHom_wittJetTransition (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (n : ℕ) : IsAnnihilatedHom (wittJetTransition k p n) where
  surjective := (instIsSquareZeroHomWittJetTransition k p n).surjective
  maximalIdeal_mul_ker := by
    rw [show (wittJetTransition k p n).hom.left.hom = Ideal.Quotient.factorₐ (WittVector p k)
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) from homMk'_hom_left_hom _ _]
    exact factor_pow_succ_maxIdeal_mul_ker (WittVector p k) n
end SmallExtensionsAndJets
section TangentAndCech
/-- Tangent sheaf $T_{X_0/k} = (\Omega^1_{X_0/k})^\vee$ of a smooth $k$-scheme $X_0$. -/
@[expose] def tangentSheaf (k : Type u) [Field k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [Smooth (X₀ ↘ Spec (.of k))] : FiniteLocallyFreeSheaf X₀ :=
  (FiniteLocallyFreeSheaf.relativeDifferentials k X₀).dual
/-- $q$-th tangent cohomology space $H^q(X_0, T_{X_0})$ of a smooth $k$-scheme $X_0$. -/
abbrev tangentCohomology (k : Type u) [Field k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [Smooth (X₀ ↘ Spec (.of k))] (q : ℕ) : Type u := Cohomology (tangentSheaf k X₀).obj q
/-- $q$-th structure-sheaf cohomology space $H^q(X_0, \mathcal{O}_{X_0})$. -/
abbrev structCohomology (X₀ : Scheme.{u}) (q : ℕ) : Type u := Cohomology (𝟙_ X₀.Modules) q
section CochainHelpers
variable {k : Type u} [Field k]
/-- If a $k$-vector space `V` vanishes (`Subsingleton V`), then $V \otimes_k I$ vanishes. -/
theorem subsingleton_tensor_of_subsingleton {V I : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup I] [Module k I] [Subsingleton V] : Subsingleton (V ⊗[k] I) :=
  have h0 (z : V ⊗[k] I) : z = 0 := TensorProduct.inductionOn z
    (fun v _ ↦ by rw [Subsingleton.elim v 0, TensorProduct.zero_tmul])
    (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
  ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
/-- $n$-th cocycle submodule $\ker(d^n)$ of a cochain complex of $k$-modules. -/
abbrev cochainZ (C : CochainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) : Submodule k (C.X n) :=
  LinearMap.ker (C.d n (n + 1)).hom
/-- Positive-degree coboundary submodule $\mathrm{im}(d^m) \le C^{m+1}$. -/
abbrev cochainB (C : CochainComplex (ModuleCat.{u} k) ℕ) (m : ℕ) : Submodule k (C.X (m + 1)) :=
  LinearMap.range (C.d m (m + 1)).hom
/-- Concrete positive-degree cohomology quotient $Z^{m+1}(C) / B^{m+1}(C)$. -/
abbrev CochainQuotH (C : CochainComplex (ModuleCat.{u} k) ℕ) (m : ℕ) : Type u :=
  cochainZ C (m + 1) ⧸ (cochainB C m).comap (cochainZ C (m + 1)).subtype
/-- Canonical $k$-linear isomorphism `C.homology (m + 1) ≃ₗ[k] CochainQuotH C m`. -/
@[expose] def cochainHomologyEquiv (C : CochainComplex (ModuleCat.{u} k) ℕ) (m : ℕ) :
    C.homology (m + 1) ≃ₗ[k] CochainQuotH C m := by
  have hnext : (ComplexShape.up ℕ).next (m + 1) = m + 2 := (ComplexShape.up ℕ).next_eq' rfl
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := (ComplexShape.up ℕ).prev_eq' rfl
  have hg : (C.sc (m + 1)).g ≫ (C.XIsoOfEq hnext).hom = C.d (m + 1) (m + 2) :=
    (fun {j} (h : j = m + 2) ↦ by subst h; simp) hnext
  have hf : (C.XIsoOfEq hprev.symm).hom ≫ (C.sc (m + 1)).f = C.d m (m + 1) :=
    (fun {j} (h : m = j) ↦ by subst h; simp) hprev.symm
  have hker : LinearMap.ker (C.sc (m + 1)).g.hom = cochainZ C (m + 1) := by
    ext x; change (C.sc (m + 1)).g.hom x = 0 ↔ (C.d (m + 1) (m + 2)).hom x = 0
    have h1 : (C.XIsoOfEq hnext).hom.hom ((C.sc (m + 1)).g.hom x) = (C.d (m + 1) (m + 2)).hom x :=
      by have := congrArg (fun f ↦ f.hom x) hg
         simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    exact ⟨fun hx ↦ by rw [← h1, hx, map_zero], fun hx ↦ ((ModuleCat.mono_iff_injective
      (C.XIsoOfEq hnext).hom).mp inferInstance) (by rw [map_zero, h1, hx])⟩
  have hrange : LinearMap.range (C.sc (m + 1)).f.hom = cochainB C m := by
    ext x; change (∃ y, (C.sc (m + 1)).f.hom y = x) ↔ ∃ z, (C.d m (m + 1)).hom z = x
    have h1 (z) : (C.sc (m + 1)).f.hom ((C.XIsoOfEq hprev.symm).hom.hom z) = (C.d m (m + 1)).hom z
      := by have := congrArg (fun f ↦ f.hom z) hf
            simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    exact ⟨fun ⟨y, hy⟩ ↦ let ⟨z, hz⟩ := ((ModuleCat.epi_iff_surjective
        (C.XIsoOfEq hprev.symm).hom).mp inferInstance) y; ⟨z, (h1 z).symm.trans (hz ▸ hy)⟩,
      fun ⟨z, hz⟩ ↦ ⟨(C.XIsoOfEq hprev.symm).hom.hom z, (h1 z).trans hz⟩⟩
  refine (C.sc (m + 1)).moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) (Submodule.ext fun ⟨x, hx⟩ ↦ ?_)
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨y, _⟩, ⟨a, ha⟩, hxy⟩ ↦ by
      have hyeq : y = x := congrArg Subtype.val hxy
      rw [← hyeq, ← hrange]; exact ⟨a, congrArg Subtype.val ha⟩,
    fun hxB ↦ let ⟨a, ha⟩ := hrange.symm ▸ hxB; ⟨⟨x, hker.symm ▸ hx⟩, ⟨a, Subtype.ext ha⟩, rfl⟩⟩
private lemma d_comp_d_hom (C : CochainComplex (ModuleCat.{u} k) ℕ) (m : ℕ) :
    (C.d (m + 1) (m + 2)).hom.comp (C.d m (m + 1)).hom = 0 := LinearMap.ext fun y ↦ by
  have hc := congrArg (fun f ↦ f.hom y) (C.d_comp_d m (m + 1) (m + 2))
  rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hc
/-- Right-tensored cochain complex $C \otimes_k I$ with differentials $d^n \otimes \mathrm{id}_I$.
-/
abbrev tensorComplex (C : CochainComplex (ModuleCat.{u} k) ℕ) (I : Type u) [AddCommGroup I]
    [Module k I] : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (C.X n ⊗[k] I))
    (fun n ↦ ModuleCat.ofHom ((C.d n (n + 1)).hom.rTensor I)) fun n ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun x ↦ by
        change ((C.d (n + 1) (n + 2)).hom.rTensor I).comp ((C.d n (n + 1)).hom.rTensor I) x = 0
        rw [← LinearMap.rTensor_comp, d_comp_d_hom, LinearMap.rTensor_zero, LinearMap.zero_apply]
/-- Exactness of $- \otimes_k I$: $H^{m+1}(C \otimes_k I) \simeq_k H^{m+1}(C) \otimes_k I$. -/
@[expose] def cochainQuotHTensorEquiv (C : CochainComplex (ModuleCat.{u} k) ℕ) (I : Type u)
    [AddCommGroup I] [Module k I] (m : ℕ) :
    CochainQuotH (tensorComplex C I) m ≃ₗ[k] CochainQuotH C m ⊗[k] I := by
  let Z := cochainZ C (m + 1); let B := (cochainB C m).comap Z.subtype
  have hd (n : ℕ) : ((tensorComplex C I).d n (n + 1)).hom = (C.d n (n + 1)).hom.rTensor I := by
    dsimp only [tensorComplex, CochainComplex.of]; rw [CochainComplex.of_d]; rfl
  have hZinj := Module.Flat.rTensor_preserves_injective_linearMap (R := k) (M := I)
    Z.subtype Subtype.val_injective
  let eZ : Z ⊗[k] I ≃ₗ[k] cochainZ (tensorComplex C I) (m + 1) :=
    (LinearEquiv.ofInjective (Z.subtype.rTensor I) hZinj).trans (LinearEquiv.ofEq _ _ (by
      dsimp only [cochainZ]
      rw [show ((tensorComplex C I).d (m + 1) (m + 2)).hom = _ from hd (m + 1),
        LinearMap.exact_iff.mp (Module.Flat.rTensor_exact I
          (LinearMap.exact_subtype_ker_map (C.d (m + 1) (m + 2)).hom))]))
  let q := B.mkQ.rTensor I
  let toB : C.X m →ₗ[k] B := LinearMap.codRestrict B (LinearMap.codRestrict Z (C.d m (m + 1)).hom
    fun y ↦ by
      have hc := congrArg (fun f ↦ f.hom y) (C.d_comp_d m (m + 1) (m + 2))
      rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hc) fun y ↦ ⟨y, rfl⟩
  have hcomp : (Z.subtype.rTensor I).comp ((B.subtype.rTensor I).comp (toB.rTensor I)) =
      (C.d m (m + 1)).hom.rTensor I := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]; rfl
  refine (Submodule.Quotient.equiv _ (LinearMap.ker q) eZ.symm ?_).trans
    (LinearMap.quotKerEquivOfSurjective q (LinearMap.rTensor_surjective I B.mkQ_surjective))
  rw [show LinearMap.ker q = ((cochainB (tensorComplex C I) m).comap
      (cochainZ (tensorComplex C I) (m + 1)).subtype).comap eZ.toLinearMap by
    rw [LinearMap.exact_iff.mp (rTensor_exact I (LinearMap.exact_subtype_mkQ B) B.mkQ_surjective)]
    ext z; simp only [LinearMap.mem_range, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨toB.rTensor I y, hZinj ?_⟩⟩
    · have hsurj : Function.Surjective toB :=
        fun ⟨⟨_, _⟩, y, hy⟩ ↦ ⟨y, Subtype.ext (Subtype.ext hy)⟩
      obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective I hsurj w
      exact ⟨y, by rw [hd m, ← hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hw]; rfl⟩
    · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.comp_assoc, hcomp, ← hd m, hy]
      rfl]
  ext x; simp [Submodule.mem_comap]
/-- Equivalence relation on coboundary primitives $\theta$ of $c$ modulo $\mathrm{im}(d^0)$. -/
@[expose] def cechLiftSetoid {C : CochainComplex (ModuleCat.{u} k) ℕ} (c : cochainZ C 2) :
    Setoid { θ : C.X 1 // (C.d 1 2).hom θ = c.1 } where
  r θ₁ θ₂ := θ₁.1 - θ₂.1 ∈ cochainB C 0
  iseqv := ⟨fun _ ↦ by rw [sub_self]; exact Submodule.zero_mem _,
    fun h ↦ by simpa [neg_sub] using Submodule.neg_mem _ h,
    fun h₁ h₂ ↦ by simpa [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂⟩
/-- Equivalence classes of Čech $1$-cochain lifts killing $c$ modulo chart automorphisms. -/
abbrev CechLiftFiber {C : CochainComplex (ModuleCat.{u} k) ℕ} (c : cochainZ C 2) : Type u :=
  Quotient (cechLiftSetoid c)
/-- Additive action of $H^1(C) = Z^1(C)/B^1(C)$ on `CechLiftFiber c`. -/
@[expose, instance_reducible]
def cechLiftAddAction {C : CochainComplex (ModuleCat.{u} k) ℕ} (c : cochainZ C 2) :
    AddAction (CochainQuotH C 0) (CechLiftFiber c) where
  vadd z q := Quotient.liftOn₂ z q
    (fun a θ ↦ Quotient.mk (cechLiftSetoid c)
      ⟨a.1 + θ.1, by rw [map_add, LinearMap.mem_ker.mp a.2, zero_add, θ.2]⟩)
    (fun a₁ θ₁ a₂ θ₂ ha hθ ↦ Quotient.sound <| by
      change (a₁.1 + θ₁.1) - (a₂.1 + θ₂.1) ∈ cochainB C 0
      exact (show (a₁.1 + θ₁.1) - (a₂.1 + θ₂.1) = (a₁.1 - a₂.1) + (θ₁.1 - θ₂.1) by abel) ▸
        Submodule.add_mem _
          ((Submodule.quotientRel_def ((cochainB C 0).comap (cochainZ C 1).subtype)).mp ha) hθ)
  zero_vadd q := Quotient.inductionOn q fun θ ↦ Quotient.sound <| by
    change (0 + θ.1) - θ.1 ∈ cochainB C 0
    simp only [zero_add, sub_self]; exact Submodule.zero_mem _
  add_vadd z₁ z₂ q := Quotient.inductionOn₃ z₁ z₂ q fun a₁ a₂ θ ↦ Quotient.sound <| by
    change ((a₁.1 + a₂.1) + θ.1) - (a₁.1 + (a₂.1 + θ.1)) ∈ cochainB C 0
    simp only [add_assoc, sub_self]; exact Submodule.zero_mem _
end CochainHelpers
/-- Čech cochain complex $\check{C}^\bullet(\mathcal{U}, \mathcal{F})$ of $k$-modules. -/
abbrev cechComplex (k : Type u) [Field k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))] {ι : Type u}
    (U : ι → X₀.Opens) (F : X₀.Modules) : CochainComplex (ModuleCat.{u} k) ℕ :=
  (CategoryTheory.cechComplexFunctor U).obj ((Scheme.Modules.sectionsBasePresheafFunctor k).obj F)
section CechTorsorClassification
variable (k : Type u) [Field k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  {ι : Type u} [Finite ι] (U : ι → X₀.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
/-- Isomorphism $H^{m+1}(\check{C}^\bullet(\mathcal{U}, \mathcal{F}) \otimes_k I) \simeq_k
H^{m+1}(X_0, \mathcal{F}) \otimes_k I$. -/
@[expose] def cechTensorCohomologyEquiv (F : X₀.Modules) [F.IsQuasicoherent] (I : Type u)
    [AddCommGroup I] [Module k I] (m : ℕ) :
    CochainQuotH (tensorComplex (cechComplex k U F) I) m ≃ₗ[k] Cohomology F (m + 1) ⊗[k] I :=
  (cochainQuotHTensorEquiv (cechComplex k U F) I m).trans <| TensorProduct.congr
    ((cochainHomologyEquiv (cechComplex k U F) m).symm.trans
      (Scheme.Modules.homologyCechComplexLinearEquiv (S := k) U hU hcover F (m + 1)))
    (LinearEquiv.refl k I)
/-- Obstruction class $[c] \in H^2(X_0, \mathcal{F}) \otimes_k I$ of a Čech $2$-cocycle $c$. -/
@[expose] def cechObClass (F : X₀.Modules) [F.IsQuasicoherent] (I : Type u) [AddCommGroup I]
    [Module k I] (c : cochainZ (tensorComplex (cechComplex k U F) I) 2) :
    Cohomology F 2 ⊗[k] I :=
  cechTensorCohomologyEquiv k U hU hcover F I 1 (Submodule.Quotient.mk c)
/-- A Čech $2$-cocycle $c$ is a $1$-coboundary $\delta^1(\theta)$ iff `cechObClass` vanishes. -/
theorem cechObClass_eq_zero_iff (F : X₀.Modules) [F.IsQuasicoherent] (I : Type u) [AddCommGroup I]
    [Module k I] (c : cochainZ (tensorComplex (cechComplex k U F) I) 2) :
    cechObClass k U hU hcover F I c = 0 ↔
      ∃ θ : (tensorComplex (cechComplex k U F) I).X 1,
        ((tensorComplex (cechComplex k U F) I).d 1 2).hom θ = c.1 := by
  rw [cechObClass, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]; exact Iff.rfl
/-- **Obstructed torsor classification for Čech lift fibers** under $H^1(\mathcal{F}) \otimes_k I$
with obstruction in $H^2(\mathcal{F}) \otimes_k I$. -/
theorem isObstructedAddTorsor_cechLiftFiber (F : X₀.Modules) [F.IsQuasicoherent] (I : Type u)
    [AddCommGroup I] [Module k I] (c : cochainZ (tensorComplex (cechComplex k U F) I) 2) :
    let e₁ := cechTensorCohomologyEquiv k U hU hcover F I 0
    let _ := cechLiftAddAction c
    let _ := AddAction.compHom (CechLiftFiber c) e₁.symm.toAddMonoidHom
    IsObstructedAddTorsor (Cohomology F 1 ⊗[k] I) (CechLiftFiber c)
      (cechObClass k U hU hcover F I c) := by
  intro e₁; let _ := cechLiftAddAction c
  let _ := AddAction.compHom (CechLiftFiber c) e₁.symm.toAddMonoidHom
  refine ⟨?_, fun q₀ ↦ Quotient.inductionOn q₀ fun θ₀ ↦ ⟨?_, ?_⟩⟩
  · rw [cechObClass_eq_zero_iff]
    exact ⟨fun ⟨q⟩ ↦ Quotient.inductionOn q fun θ ↦ ⟨θ.1, θ.2⟩,
      fun ⟨θ, hθ⟩ ↦ ⟨Quotient.mk _ ⟨θ, hθ⟩⟩⟩
  · intro v₁ v₂ hv; apply e₁.symm.injective
    have hv' : e₁.symm v₁ +ᵥ Quotient.mk (cechLiftSetoid c) θ₀ =
        e₁.symm v₂ +ᵥ Quotient.mk (cechLiftSetoid c) θ₀ := hv
    revert hv'
    refine Quotient.inductionOn₂ (e₁.symm v₁) (e₁.symm v₂) fun a₁ a₂ h ↦ Quotient.sound <| by
      change (Submodule.quotientRel _) a₁ a₂; rw [Submodule.quotientRel_def]
      change a₁.1 - a₂.1 ∈ cochainB (tensorComplex (cechComplex k U F) I) 0
      exact (show a₁.1 - a₂.1 = (a₁.1 + θ₀.1) - (a₂.1 + θ₀.1) by abel).symm ▸ Quotient.exact h
  · intro q; refine Quotient.inductionOn q fun θ ↦ ?_
    have hd : θ.1 - θ₀.1 ∈ cochainZ (tensorComplex (cechComplex k U F) I) 1 := by
      change ((tensorComplex (cechComplex k U F) I).d 1 2).hom (θ.1 - θ₀.1) = 0
      rw [map_sub, θ.2, θ₀.2, sub_self]
    refine ⟨e₁ (Submodule.Quotient.mk ⟨θ.1 - θ₀.1, hd⟩), ?_⟩
    change e₁.symm (e₁ (Submodule.Quotient.mk ⟨θ.1 - θ₀.1, hd⟩)) +ᵥ
        Quotient.mk (cechLiftSetoid c) θ₀ = Quotient.mk (cechLiftSetoid c) θ
    rw [LinearEquiv.symm_apply_apply]; apply Quotient.sound
    change ((θ.1 - θ₀.1) + θ₀.1) - θ.1 ∈ cochainB (tensorComplex (cechComplex k U F) I) 0
    simp only [sub_add_cancel, sub_self]; exact Submodule.zero_mem _
variable {W : Type u} [CommRing W] [Algebra W k] [Smooth (X₀ ↘ Spec (.of k))]
  {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p]
/-- **Smooth scheme Čech obstruction class** in $H^2(X_0, T_{X_0}) \otimes_k I$ (SGA 1). -/
@[expose] def schemeDeformationObClass
    (c : cochainZ (tensorComplex (cechComplex k U (tangentSheaf k X₀).obj) (AnnihilatedKer p)) 2) :
    tangentCohomology k X₀ 2 ⊗[k] AnnihilatedKer p :=
  cechObClass k U hU hcover (tangentSheaf k X₀).obj (AnnihilatedKer p) c
/-- **Torsor classification of Čech tangent-cocycle lift fibers** under
$H^1(X_0, T_{X_0}) \otimes_k I$. -/
theorem isObstructedAddTorsor_schemeDeformationLift
    (c : cochainZ (tensorComplex (cechComplex k U (tangentSheaf k X₀).obj) (AnnihilatedKer p)) 2) :
    let e₁ := cechTensorCohomologyEquiv k U hU hcover (tangentSheaf k X₀).obj (AnnihilatedKer p) 0
    let _ := cechLiftAddAction c
    let _ := AddAction.compHom (CechLiftFiber c) e₁.symm.toAddMonoidHom
    IsObstructedAddTorsor (tangentCohomology k X₀ 1 ⊗[k] AnnihilatedKer p) (CechLiftFiber c)
      (schemeDeformationObClass k U hU hcover p c) :=
  isObstructedAddTorsor_cechLiftFiber k U hU hcover (tangentSheaf k X₀).obj (AnnihilatedKer p) c
/-- **Unobstructed Čech tangent lifting when $H^2(X_0, T_{X_0}) = 0$**. -/
theorem nonempty_schemeDeformationLift_of_subsingleton_H2 [Subsingleton (tangentCohomology k X₀ 2)]
    (c : cochainZ (tensorComplex (cechComplex k U (tangentSheaf k X₀).obj) (AnnihilatedKer p)) 2) :
    schemeDeformationObClass k U hU hcover p c = 0 ∧ Nonempty (CechLiftFiber c) :=
  have _ : Subsingleton (tangentCohomology k X₀ 2 ⊗[k] AnnihilatedKer p) :=
    subsingleton_tensor_of_subsingleton
  have hob : schemeDeformationObClass k U hU hcover p c = 0 := Subsingleton.elim _ 0
  ⟨hob,
    (isObstructedAddTorsor_schemeDeformationLift k U hU hcover p c).nonempty_iff_ob_eq_zero.mpr hob⟩
end CechTorsorClassification
/-- **Artinian unobstructedness from complete $H^2(X_0, T_{X_0})$-obstruction vanishing**. -/
theorem isUnobstructedFunctor_of_tangentH2_subsingleton {W : Type u} [CommRing W] (k : Type u)
    [Field k] [Algebra W k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
    [Smooth (X₀ ↘ Spec (.of k))] [Subsingleton (tangentCohomology k X₀ 2)]
    {F : ArtinLocalAlg W k ⥤ Type w} (O : ObstructionTheory F (tangentCohomology k X₀ 2))
    (hO : O.IsComplete) : IsUnobstructedFunctor F :=
  O.isUnobstructedFunctor_of_isComplete_of_subsingleton hO
end TangentAndCech

/-! ### Section 2: Line Bundle Obstruction and Ampleness Preservation (ÉGA III₁, Cor. 2.6.2) -/
section LineBundleObstruction
private lemma sqZero_mul_eq_zero {B : Type u} [CommRing B] {J : Ideal B} (hJ : J ^ 2 = ⊥)
    {a b : B} (ha : a ∈ J) (hb : b ∈ J) : a * b = 0 :=
  Ideal.mem_bot.mp (hJ ▸ sq J ▸ Ideal.mul_mem_mul ha hb)
/-- Truncated exponential $x \mapsto 1 + x \in B^\times$ for a square-zero ideal $J \subseteq B$. -/
@[expose] def sqZeroExpUnit {B : Type u} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥)
    (x : J) : Bˣ where
  val := 1 + x.1; inv := 1 - x.1
  val_inv := by
    have hx : x.1 * x.1 = 0 := Ideal.mem_bot.mp (hJ ▸ sq J ▸ Ideal.mul_mem_mul x.2 x.2)
    rw [show (1 + x.1) * (1 - x.1) = 1 - x.1 * x.1 by ring, hx, sub_zero]
  inv_val := by
    have hx : x.1 * x.1 = 0 := Ideal.mem_bot.mp (hJ ▸ sq J ▸ Ideal.mul_mem_mul x.2 x.2)
    rw [show (1 - x.1) * (1 + x.1) = 1 - x.1 * x.1 by ring, hx, sub_zero]
/-- The underlying ring element of `sqZeroExpUnit J hJ x` is `1 + x`. -/
@[simp] theorem sqZeroExpUnit_val {B : Type u} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥)
    (x : J) : ((sqZeroExpUnit J hJ x : Bˣ) : B) = 1 + x.1 := rfl
/-- `sqZeroExpUnit` turns addition in `J` into multiplication in `Bˣ`. -/
@[simp] theorem sqZeroExpUnit_add {B : Type u} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥)
    (x y : J) : sqZeroExpUnit J hJ (x + y) = sqZeroExpUnit J hJ x * sqZeroExpUnit J hJ y :=
  Units.ext <| by
    simp only [sqZeroExpUnit_val, Submodule.coe_add, Units.val_mul]
    exact (show 1 + (x.1 + y.1) = (1 + x.1) * (1 + y.1) - x.1 * y.1 by ring).trans
      (by rw [sqZero_mul_eq_zero hJ x.2 y.2, sub_zero])
/-- `sqZeroExpUnit` turns negation in `J` into inversion in `Bˣ`. -/
@[simp] theorem sqZeroExpUnit_neg {B : Type u} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥)
    (x : J) : sqZeroExpUnit J hJ (-x) = (sqZeroExpUnit J hJ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← sqZeroExpUnit_add, neg_add_cancel]; exact Units.ext (by simp [sqZeroExpUnit_val])
/-- `sqZeroExpUnit J hJ : J → Bˣ` is injective. -/
theorem sqZeroExpUnit_injective {B : Type u} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥) :
    Function.Injective (sqZeroExpUnit J hJ) := fun _ _ h ↦
  Subtype.ext <| add_left_cancel (congrArg Units.val h)
/-- **Square-zero exponential exact sequence** $0 \to \ker \varphi \to (B')^\times \to B^\times
\to 1$. -/
theorem sqZeroUnits_exact_seq {B' B : Type u} [CommRing B'] [CommRing B] (φ : B' →+* B)
    (hsurj : Function.Surjective φ) (hsq : RingHom.ker φ ^ 2 = ⊥) :
    Function.Injective (sqZeroExpUnit (RingHom.ker φ) hsq) ∧
      Function.Surjective (Units.map φ.toMonoidHom) ∧
      ∀ u : B'ˣ, Units.map φ.toMonoidHom u = 1 ↔
        u ∈ Set.range (sqZeroExpUnit (RingHom.ker φ) hsq) := by
  refine ⟨sqZeroExpUnit_injective _ hsq, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hsurj u.val; obtain ⟨b, hb⟩ := hsurj u.inv
    have hk : 1 - a * b ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, ha, hb, u.val_inv, sub_self]
    have hmul : a * (b * (2 - a * b)) = 1 :=
      (show a * (b * (2 - a * b)) = 1 - (1 - a * b) * (1 - a * b) by ring).trans
        (by rw [sqZero_mul_eq_zero hsq hk hk, sub_zero])
    exact ⟨⟨a, b * (2 - a * b), hmul, by rw [mul_comm]; exact hmul⟩, Units.ext ha⟩
  · exact ⟨fun h ↦ ⟨⟨(u : B') - 1, by
        rw [RingHom.mem_ker, map_sub, map_one]; exact sub_eq_zero.mpr (congrArg Units.val h)⟩,
        Units.ext (by simp [sqZeroExpUnit_val])⟩,
      fun ⟨x, hx⟩ ↦ Units.ext <| by
        rw [← hx]; change φ (1 + x.1) = 1; rw [map_add, map_one, RingHom.mem_ker.mp x.2, add_zero]⟩
section LineBundleDefect
variable {B : Type u} [CommRing B] {ι : Type*} (J : Ideal B)
/-- Additive triple-overlap defect $c_{ijk} = g_{ij} g_{jk} g_{ik}^{-1} - 1 \in J$. -/
@[expose] def lineBundleDefect (g : ι → ι → Bˣ)
    (hg : ∀ i j k, ((g i j * g j k * (g i k)⁻¹ : Bˣ) : B) - 1 ∈ J) (i j k : ι) : J :=
  ⟨((g i j * g j k * (g i k)⁻¹ : Bˣ) : B) - 1, hg i j k⟩
/-- Applying `sqZeroExpUnit` to `lineBundleDefect` recovers the multiplicative cocycle defect. -/
@[simp] theorem sqZeroExpUnit_lineBundleDefect (hJ : J ^ 2 = ⊥) (g : ι → ι → Bˣ)
    (hg : ∀ i j k, ((g i j * g j k * (g i k)⁻¹ : Bˣ) : B) - 1 ∈ J) (i j k : ι) :
    sqZeroExpUnit J hJ (lineBundleDefect J g hg i j k) = g i j * g j k * (g i k)⁻¹ :=
  Units.ext (by simp [sqZeroExpUnit_val, lineBundleDefect])
/-- **Čech $2$-cocycle identity for line-bundle defects**:
$c_{jkl} - c_{ikl} + c_{ijl} - c_{ijk} = 0$. -/
theorem lineBundleDefect_cocycle (hJ : J ^ 2 = ⊥) (g : ι → ι → Bˣ)
    (hg : ∀ i j k, ((g i j * g j k * (g i k)⁻¹ : Bˣ) : B) - 1 ∈ J) (i j k l : ι) :
    lineBundleDefect J g hg j k l - lineBundleDefect J g hg i k l +
      lineBundleDefect J g hg i j l - lineBundleDefect J g hg i j k = 0 := by
  have heq : lineBundleDefect J g hg j k l + lineBundleDefect J g hg i j l =
      lineBundleDefect J g hg i k l + lineBundleDefect J g hg i j k := by
    apply sqZeroExpUnit_injective J hJ
    simp only [sqZeroExpUnit_add, sqZeroExpUnit_lineBundleDefect]
    calc _ = g i j * g j k * g k l * (g i l)⁻¹ * ((g j l)⁻¹ * g j l) := by ac_rfl
      _ = g i j * g j k * g k l * (g i l)⁻¹ * (g i k * (g i k)⁻¹) := by
          rw [inv_mul_cancel, mul_inv_cancel]
      _ = _ := by ac_rfl
  exact (show _ = (lineBundleDefect J g hg j k l + lineBundleDefect J g hg i j l) -
    (lineBundleDefect J g hg i k l + lineBundleDefect J g hg i j k) by abel).trans
    (sub_eq_zero.mpr heq)
/-- **Coboundary shift law**: $g'_{ij} = (1 + a_{ij}) g_{ij}$ shifts the defect by $\delta^1(a)$.
-/
theorem lineBundleDefect_mul_exp (hJ : J ^ 2 = ⊥) (g : ι → ι → Bˣ)
    (hg : ∀ i j k, ((g i j * g j k * (g i k)⁻¹ : Bˣ) : B) - 1 ∈ J) (a : ι → ι → J)
    (hg' : ∀ i j k,
      (((sqZeroExpUnit J hJ (a i j) * g i j) * (sqZeroExpUnit J hJ (a j k) * g j k) *
        (sqZeroExpUnit J hJ (a i k) * g i k)⁻¹ : Bˣ) : B) - 1 ∈ J) (i j k : ι) :
    lineBundleDefect J (fun p q ↦ sqZeroExpUnit J hJ (a p q) * g p q) hg' i j k =
      lineBundleDefect J g hg i j k + (a j k - a i k + a i j) := by
  apply sqZeroExpUnit_injective J hJ
  simp only [sqZeroExpUnit_lineBundleDefect, sqZeroExpUnit_add, sub_eq_add_neg, sqZeroExpUnit_neg]
  rw [mul_inv]; ac_rfl
end LineBundleDefect
section LineBundleCech
variable {W : Type u} [CommRing W] (k : Type u) [Field k] [Algebra W k]
  {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))] {ι : Type u} [Finite ι] (U : ι → X₀.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
  {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p]
/-- **Line-bundle Čech obstruction class** in $H^2(X_0, \mathcal{O}_{X_0}) \otimes_k I$. -/
@[expose] def lineBundleObClass
    (c : cochainZ (tensorComplex (cechComplex k U (𝟙_ X₀.Modules)) (AnnihilatedKer p)) 2) :
    structCohomology X₀ 2 ⊗[k] AnnihilatedKer p :=
  cechObClass k U hU hcover (𝟙_ X₀.Modules) (AnnihilatedKer p) c
/-- **Torsor classification of Čech line-bundle lift fibers** under
$H^1(X_0, \mathcal{O}_{X_0}) \otimes_k I$. -/
theorem isObstructedAddTorsor_lineBundleLift
    (c : cochainZ (tensorComplex (cechComplex k U (𝟙_ X₀.Modules)) (AnnihilatedKer p)) 2) :
    let e₁ := cechTensorCohomologyEquiv k U hU hcover (𝟙_ X₀.Modules) (AnnihilatedKer p) 0
    let _ := cechLiftAddAction c
    let _ := AddAction.compHom (CechLiftFiber c) e₁.symm.toAddMonoidHom
    IsObstructedAddTorsor (structCohomology X₀ 1 ⊗[k] AnnihilatedKer p) (CechLiftFiber c)
      (lineBundleObClass k U hU hcover p c) :=
  isObstructedAddTorsor_cechLiftFiber k U hU hcover (𝟙_ X₀.Modules) (AnnihilatedKer p) c
/-- **Unobstructed Čech line-bundle lifting when $H^2(X_0, \mathcal{O}_{X_0}) = 0$**. -/
theorem nonempty_lineBundleLift_of_subsingleton_H2 [Subsingleton (structCohomology X₀ 2)]
    (c : cochainZ (tensorComplex (cechComplex k U (𝟙_ X₀.Modules)) (AnnihilatedKer p)) 2) :
    lineBundleObClass k U hU hcover p c = 0 ∧ Nonempty (CechLiftFiber c) :=
  have _ : Subsingleton (structCohomology X₀ 2 ⊗[k] AnnihilatedKer p) :=
    subsingleton_tensor_of_subsingleton
  have hob : lineBundleObClass k U hU hcover p c = 0 := Subsingleton.elim _ 0
  ⟨hob,
    (isObstructedAddTorsor_lineBundleLift k U hU hcover p c).nonempty_iff_ob_eq_zero.mpr hob⟩
end LineBundleCech
/-- **Artinian unobstructedness of Picard deformation functors** from $H^2(\mathcal{O}) = 0$. -/
theorem isUnobstructedFunctor_of_structH2_subsingleton {W : Type u} [CommRing W] (k : Type u)
    [Field k] [Algebra W k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
    [Subsingleton (structCohomology X₀ 2)] {F : ArtinLocalAlg W k ⥤ Type w}
    (O : ObstructionTheory F (structCohomology X₀ 2)) (hO : O.IsComplete) :
    IsUnobstructedFunctor F :=
  O.isUnobstructedFunctor_of_isComplete_of_subsingleton hO
end LineBundleObstruction

/-! ### Preservation of Ampleness Across Infinitesimal Thickenings (ÉGA III₁, Cor. 2.6.2) -/
section AmplenessPreservation
private lemma mono_app_inj {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Injective (f.app U) :=
  have _ : Mono (C := _root_.SheafOfModules X.ringCatSheaf) f := inferInstanceAs (Mono f)
  (ModuleCat.mono_iff_injective _).mp
    ((_root_.SheafOfModules.evaluation X.ringCatSheaf (.op U)).map_mono f)
private lemma epi_unit_local {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U.1) := by
  have hV := U.2.preimage i; let _ := (i.app U.1).hom.toAlgebra
  let e := i.pullbackSectionsEquiv M U.2 hV
  have hp : Function.Surjective (i.pullbackSections M U.1) := fun y ↦
    let ⟨x, hx⟩ := TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U.1)
      (i.app_surjective U.1 U.2) (e.symm y)
    ⟨x, e.symm.injective ((i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV x).trans hx)⟩
  rwa [show ⇑(i.pullbackSections M U.1) = _ from funext (i.pullbackSections_apply M U.1)] at hp
private lemma mem_ker_unit_ideal_smul {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) {x : Γ(M, U.1)}
    (hx : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U.1 x = 0) :
    x ∈ i.ker.ideal U • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  have hV := U.2.preimage i; let _ := (i.app U.1).hom.toAlgebra
  have htmul0 : (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U)] x = 0 := by
    have h1 := i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV x
    rw [show i.pullbackSections M U.1 x = 0 by rw [i.pullbackSections_apply]; exact hx,
      map_zero] at h1; exact h1.symm
  let J : Ideal Γ(X, U) := RingHom.ker (Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1))
  let e₀ := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1)) (i.app_surjective U.1 U.2)).symm
  let ψ := (TensorProduct.quotTensorEquivQuotSMul Γ(M, U) J).toLinearMap ∘ₗ
    e₀.toLinearEquiv.toLinearMap.rTensor Γ(M, U)
  have h1 : ψ (1 ⊗ₜ[Γ(X, U)] x) = Submodule.Quotient.mk (p := J • ⊤) x := by
    change TensorProduct.quotTensorEquivQuotSMul Γ(M, U) J ((e₀ 1) ⊗ₜ[Γ(X, U)] x) = _
    rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  rw [i.ker_apply U]
  exact (Submodule.Quotient.mk_eq_zero _).mp (h1.symm.trans (by rw [htmul0, map_zero]; rfl))
private lemma tensor_idealSheaf_unit_zero {X : Scheme.{u}} (J : X.IdealSheafData) (F : X.Modules) :
    ((F ◁ (J.sheafι : J.sheaf ⟶ 𝟙_ X.Modules)) ≫ (ρ_ F).hom) ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app F :
        F ⟶ (Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj F)) = 0 := by
  let pf := Scheme.Modules.pushforward J.subschemeι; let iJ : J.sheaf ⟶ 𝟙_ X.Modules := J.sheafι
  let ηF : F ⟶ pf.obj ((Scheme.Modules.pullback J.subschemeι).obj F) :=
    (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app F
  let φ : F ⊗ pf.obj (𝟙_ J.subscheme.Modules) ⟶
      pf.obj ((Scheme.Modules.pullback J.subschemeι).obj F) :=
    (ηF ▷ _) ≫ Functor.LaxMonoidal.μ pf _ _ ≫ pf.map (ρ_ _).hom
  have hfac : (ρ_ F).inv ≫ (F ◁ Functor.LaxMonoidal.ε pf) ≫ φ = ηF := by
    dsimp only [φ]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (ρ_ F).inv, whisker_exchange,
      ← Category.assoc, ← Category.assoc, show (ρ_ F).inv ≫ (ηF ▷ 𝟙_ X.Modules) = ηF ≫ (ρ_ _).inv by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, rightUnitor_naturality],
      Category.assoc, Category.assoc]
    simpa [Category.assoc] using congrArg (ηF ≫ ·) (show ((ρ_ _).inv ≫
        (_ ◁ Functor.LaxMonoidal.ε pf)) ≫ Functor.LaxMonoidal.μ pf _ _ ≫ pf.map (ρ_ _).hom = 𝟙 _ by
      rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id, ← Functor.LaxMonoidal.right_unitality])
  change ((F ◁ iJ) ≫ (ρ_ F).hom) ≫ ηF = 0
  rw [← hfac, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, show iJ ≫ Functor.LaxMonoidal.ε pf = 0 by
      rw [Scheme.Modules.pushforward_ε]; exact J.sheafι_toPushforwardSubscheme]
  change ((tensorLeft F).map (0 : J.sheaf ⟶ pf.obj (𝟙_ J.subscheme.Modules))) ≫ φ = 0
  rw [Functor.map_zero, zero_comp]
private lemma shortExact_tensor_idealSheaf_unit {X : Scheme.{u}} (J : X.IdealSheafData)
    (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] [F.IsQuasicoherent] :
    (ShortComplex.mk ((F ◁ (J.sheafι : J.sheaf ⟶ 𝟙_ X.Modules)) ≫ (ρ_ F).hom)
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app F :
        F ⟶ (Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj F))
      (tensor_idealSheaf_unit_zero J F)).ShortExact := by
  let iJ : J.sheaf ⟶ 𝟙_ X.Modules := J.sheafι; let κ : F ⊗ J.sheaf ⟶ F := (F ◁ iJ) ≫ (ρ_ F).hom
  let η : F ⟶ (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj F) :=
    (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app F
  have _ : Mono (F ◁ iJ) :=
    (Scheme.Modules.shortExact_map_tensorLeft F J.shortExact_toPushforwardSubscheme).mono_f
  have hMono : Mono κ := mono_comp (F ◁ iJ) (ρ_ F).hom
  have hEpi : Epi η := Scheme.Modules.Hom.epi_of_surjective_on_affineOpens η fun U hU ↦
    epi_unit_local J.subschemeι F ⟨U, hU⟩
  have _ := Scheme.Modules.isQuasicoherent_pullback J.subschemeι F
  have _ := Scheme.Modules.isQuasicoherent_pushforward
    ((Scheme.Modules.pullback J.subschemeι).obj F) J.subschemeι
  have _ := Scheme.Modules.isQuasicoherent_kernel η
  let k : F ⊗ J.sheaf ⟶ kernel η := kernel.lift η κ (tensor_idealSheaf_unit_zero J F)
  have hk_iso : IsIso k := Scheme.Modules.Hom.isIso_of_bijective_app k
    (U := fun U : X.affineOpens ↦ U.1) (fun U ↦ U.2) (iSup_affineOpens_eq_top X) fun U ↦ by
    have hc (x : Γ(F ⊗ J.sheaf, U.1)) : (kernel.ι η).app U.1 (k.app U.1 x) = κ.app U.1 x := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.lift_ι]
    refine ⟨fun x₁ x₂ hx ↦ mono_app_inj κ U.1 (by rw [← hc x₁, ← hc x₂, hx]), fun z ↦ ?_⟩
    have hyJ : (kernel.ι η).app U.1 z ∈ J.ideal U • (⊤ : Submodule Γ(X, U) Γ(F, U)) := by
      simpa [J.ker_subschemeι] using mem_ker_unit_ideal_smul J.subschemeι F U (by
        change (kernel.ι η ≫ η).app U.1 z = 0
        rw [kernel.condition, Scheme.Modules.Hom.zero_app]; rfl)
    obtain ⟨x, hx⟩ : ∃ x : Γ(F ⊗ J.sheaf, U.1), κ.app U.1 x = (kernel.ι η).app U.1 z :=
      Submodule.smul_induction_on hyJ (fun a ha t _ ↦
        let e : Γ(J.sheaf, U.1) := J.sectionMk a (by rw [J.sections_eq_ideal U]; exact ha)
        ⟨Scheme.Modules.tmulRight F e t, by
          change ((F ◁ iJ) ≫ (ρ_ F).hom).app U.1 (Scheme.Modules.tmulRight F e t) = a • t
          rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            Scheme.Modules.whiskerLeft_app_tmulRight F iJ e t, J.sheafι_app_sectionMk a _]
          exact Scheme.Modules.rightUnitor_hom_app_tmulRight F a t⟩)
        fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩
    exact ⟨x, mono_app_inj (kernel.ι η) U.1 ((hc x).trans hx)⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit
    (kernelIsKernel η) (Fork.ext (asIso k) (kernel.lift_ι η κ _)).symm)) hMono hEpi
private lemma isAmple_pullback_of_comp {X Y Z : Scheme.{u}} {e : Z ⟶ Y} [IsAffineHom e]
    {f : Y ⟶ X} {g : Z ⟶ X} (h : e ≫ f = g) {L : InvertibleSheaf X}
    (hL : ((InvertibleSheaf.pullback f).obj L).IsAmple) :
    ((InvertibleSheaf.pullback g).obj L).IsAmple := by
  rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk, ← h,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk]
  exact (InvertibleSheaf.isAmple_iff.mp hL).pullback_of_isAffineHom e
private noncomputable def isoOfKerEq {Z₁ Z₂ X : Scheme.{u}} (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] (h : i₁.ker = i₂.ker) : Z₁ ≅ Z₂ where
  hom := IsClosedImmersion.lift i₂ i₁ h.ge; inv := IsClosedImmersion.lift i₁ i₂ h.le
  hom_inv_id := by rw [← cancel_mono i₁, Category.assoc, IsClosedImmersion.lift_fac,
    IsClosedImmersion.lift_fac, Category.id_comp]
  inv_hom_id := by rw [← cancel_mono i₂, Category.assoc, IsClosedImmersion.lift_fac,
    IsClosedImmersion.lift_fac, Category.id_comp]
private lemma isAffineOpen_of_sqZero_preimage {X : Scheme.{u}} [IsNoetherian X]
    (J : X.IdealSheafData) (hJ : J * J = ⊥) {U : X.Opens}
    (haff : IsAffineOpen (J.subschemeι ⁻¹ᵁ U)) : IsAffineOpen U := by
  have _ : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion U.ι
  have _ : TopologicalSpace.NoetherianSpace U := U.ι.isOpenEmbedding.toIsInducing.noetherianSpace
  have _ : IsNoetherian U := ⟨⟩; let JU : U.toScheme.IdealSheafData := J.comap U.ι
  have hJU2 : JU ^ 2 = ⊥ := by
    rw [sq, ← Scheme.IdealSheafData.comap_mul, hJ, Scheme.IdealSheafData.comap_bot]
  have hpb : IsPullback JU.subschemeι
      (Scheme.IdealSheafData.subschemeMap JU J U.ι (J.le_map_comap U.ι)) U.ι J.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp) (by simp [JU])
  have _ : IsAffine (J.subschemeι ⁻¹ᵁ U).toScheme := haff
  have _ : IsAffine JU.subscheme :=
    IsAffine.of_isIso (hpb.isoIsPullback _ _ (isPullback_morphismRestrict J.subschemeι U)).hom
  exact Scheme.isAffine_of_pow_eq_bot_of_isAffine_subscheme JU hJU2
section AmplenessTheorems
variable {R : Type u} [CommRing R] [hNoeth : IsNoetherianRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [hProper : IsProper (X ↘ Spec (.of R))]
include hNoeth hProper
/-- **Asymptotic surjectivity of section restriction across a square-zero thickening** (Serre
vanishing): `Γ(X, L^{⊗ m}) → Γ(V(J), (L|_{V(J)})^{⊗ m})` is surjective for `m ≫ 0`. -/
theorem surjective_pullbackGlobalSection_npow_of_sqZero_idealSheaf (J : X.IdealSheafData)
    (hJ : J * J = ⊥) (L : InvertibleSheaf X)
    (hL : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsAmple) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Function.Surjective (InvertibleSheaf.pullbackGlobalSection J.subschemeι (L.npow m)) := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  let _ : J.subscheme.Over (Spec (.of R)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of R))⟩
  have _ : IsProper (J.subscheme ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (J.subschemeι ≫ (X ↘ Spec (.of R))))
  have _ : IsNoetherian J.subscheme := isNoetherian_of_finiteType (J.subscheme ↘ Spec (.of R))
  have _ := Scheme.IdealSheafData.isFiniteType_sheaf_of_isLocallyNoetherian J
  have _ : J.sheaf.IsCoherent := (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType
    J.sheaf).mpr ⟨inferInstance, inferInstance⟩
  have _ := Scheme.Modules.instIsCoherentPullbackObj J.subschemeι J.sheaf
  let L₀ : InvertibleSheaf J.subscheme := (InvertibleSheaf.pullback J.subschemeι).obj L
  obtain ⟨m₁, hm₁⟩ := AlgebraicGeometry.serre_vanishing_of_isProper_isAmple (R := R) L₀ hL
    ((Scheme.Modules.pullback J.subschemeι).obj J.sheaf)
  refine ⟨m₁.toNat, fun m hm ↦ ?_⟩
  let F : X.Modules := (L.npow m).obj
  have hFLF := ((InvertibleSheaf.toFiniteLocallyFree X).obj (L.npow m)).property
  have _ : F.IsLocallyFree := hFLF.1; have _ : F.IsFinitePresentation := hFLF.2
  have _ : F.IsFiniteType := inferInstance; have _ : F.IsQuasicoherent := inferInstance
  have hS := shortExact_tensor_idealSheaf_unit J F
  have hAnn (U : X.affineOpens) (a : Γ(X, U)) (ha : a ∈ J.ideal U) (s : Γ(F ⊗ J.sheaf, U)) :
      a • s = 0 := by
    let κ : F ⊗ J.sheaf ⟶ F := (F ◁ J.sheafι) ≫ (ρ_ F).hom; have _ : Mono κ := hS.mono_f
    apply mono_app_inj κ U.1; rw [map_zero, Scheme.Modules.Hom.app_smul]
    have hmem : κ.app U.1 s ∈ J.ideal U • (⊤ : Submodule Γ(X, U) Γ(F, U)) := by
      simpa [J.ker_subschemeι] using mem_ker_unit_ideal_smul J.subschemeι F U (by
        change (κ ≫ _).app U.1 s = 0
        rw [tensor_idealSheaf_unit_zero J F, Scheme.Modules.Hom.zero_app]; rfl)
    have hprod : a • κ.app U.1 s ∈ (J.ideal U * J.ideal U) • (⊤ : Submodule Γ(X, U) Γ(F, U)) := by
      rw [mul_smul]; exact Submodule.smul_mem_smul ha hmem
    rw [show J.ideal U * J.ideal U = ⊥ by
      rw [← Pi.mul_apply, ← Scheme.IdealSheafData.ideal_mul, hJ,
        Scheme.IdealSheafData.ideal_bot, Pi.bot_apply], Submodule.bot_smul] at hprod
    exact (Submodule.mem_bot Γ(X, U)).mp hprod
  have _ := Scheme.Modules.isIso_unit_app_of_annihilates J (F ⊗ J.sheaf) hAnn
  obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk
      ((InvertibleSheaf.pullback J.subschemeι).obj (L.npow m)) =
      LineBundleClass.mk (L₀.zpow (m : ℤ)) by
    rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, ← LineBundleClass.pullbackHom_apply,
      map_pow, LineBundleClass.pullbackHom_apply, InvertibleSheaf.mk_zpow, zpow_natCast,
      LineBundleClass.pullback_mk])
  have hH1 : Subsingleton (Cohomology (F ⊗ J.sheaf) 1) := by
    let eU := (cohomologyFunctor X 1).mapIso
      (asIso ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app (F ⊗ J.sheaf)))
    let eP := (cohomologyFunctor J.subscheme 1).mapIso
      (((Scheme.Modules.pullbackTensorLeftIso J.subschemeι F).app J.sheaf) ≪≫
        β_ _ _ ≪≫ whiskerLeftIso _ eL)
    exact eU.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr <|
      (cohomologyPushforwardIso J.subschemeι _
        1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr <|
      eP.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
        (hm₁ (m : ℤ) (by omega) 1 Nat.one_pos)
  intro t₀
  let eTop := ((Scheme.Modules.pullback J.subschemeι).obj F).presheaf.mapIso
    (eqToIso J.subschemeι.preimage_top).op
  obtain ⟨s, hs⟩ := Scheme.Modules.sections_surjective hS hH1 (eTop.inv t₀)
  refine ⟨s, ?_⟩
  rw [InvertibleSheaf.pullbackGlobalSection_def, Scheme.Hom.pullbackSectionsLE_apply,
    show J.subschemeι.pullbackSections F ⊤ s = eTop.inv t₀ by
      rw [J.subschemeι.pullbackSections_apply F ⊤]; exact hs]
  exact ConcreteCategory.congr_hom eTop.inv_hom_id t₀
private lemma isAmple_of_sqZero_idealSheaf_of_isProper (J : X.IdealSheafData) (hJ : J * J = ⊥)
    (L : InvertibleSheaf X) (hL : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsAmple) :
    L.IsAmple := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have _ : IsFirstOrderThickening J.subschemeι := ⟨by rw [J.ker_subschemeι]; exact hJ⟩
  obtain ⟨m₀, hm₀⟩ := surjective_pullbackGlobalSection_npow_of_sqZero_idealSheaf (R := R) J hJ L hL
  let L₀ : InvertibleSheaf J.subscheme := (InvertibleSheaf.pullback J.subschemeι).obj L
  rw [InvertibleSheaf.isAmple_iff]; refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := J.subschemeι.surjective x
  obtain ⟨d, hd, hsec⟩ := (InvertibleSheaf.isAmple_iff.mp hL).exists_pos_forall_mk_eq y
  obtain ⟨s₀, hys₀, haff₀⟩ := hsec (L₀.npow d) (InvertibleSheaf.mk_npow L₀ d)
  let k : ℕ := max 1 m₀; have hk : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left 1 m₀)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk ((L₀.npow d).npow k) =
      LineBundleClass.mk ((InvertibleSheaf.pullback J.subschemeι).obj (L.npow (d * k))) by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullbackHom_apply, ← map_pow, LineBundleClass.pullbackHom_apply,
      ← InvertibleSheaf.mk_npow, LineBundleClass.pullback_mk])
  obtain ⟨t, ht⟩ := hm₀ (d * k) ((le_max_right 1 m₀).trans (Nat.le_mul_of_pos_left k hd))
    (e.hom.app ⊤ ((L₀.npow d).npowSection k ⊤ s₀))
  have hpre : J.subschemeι ⁻¹ᵁ (L.npow (d * k)).obj.nonvanishingLocus t =
      (L₀.npow d).obj.nonvanishingLocus s₀ := by
    rw [← InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection, ht,
      Scheme.Modules.nonvanishingLocus_hom_app e,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ hk]
  refine ⟨d * k, Nat.mul_pos hd hk, L.npow (d * k), InvertibleSheaf.mk_npow L (d * k), t,
    show y ∈ J.subschemeι ⁻¹ᵁ _ by rw [hpre]; exact hys₀,
    isAffineOpen_of_sqZero_preimage J hJ (hpre.symm ▸ haff₀)⟩
/-- **Preservation of ampleness across any first-order thickening** of a proper Noetherian scheme.
-/
theorem isAmple_of_isFirstOrderThickening_of_isProper {Z : Scheme.{u}} (i : Z ⟶ X)
    [hi : IsFirstOrderThickening i] (L : InvertibleSheaf X)
    (hL : ((InvertibleSheaf.pullback i).obj L).IsAmple) : L.IsAmple :=
  let e := isoOfKerEq i i.ker.subschemeι (Scheme.IdealSheafData.ker_subschemeι i.ker).symm
  isAmple_of_sqZero_idealSheaf_of_isProper (R := R) i.ker hi.ker_mul_self L
    (isAmple_pullback_of_comp (e := e.inv) (IsClosedImmersion.lift_fac i i.ker.subschemeι _) hL)
/-- **Preservation of ampleness across any thickening (ÉGA III₁, Cor. 2.6.2)**: `L` is ample on
proper Noetherian `X` whenever `i^* L` is ample on a thickening `i : Z ⟶ X`. -/
theorem isAmple_of_isThickening_of_isProper {Z : Scheme.{u}} (i : Z ⟶ X) [IsThickening i]
    (L : InvertibleSheaf X) (hL : ((InvertibleSheaf.pullback i).obj L).IsAmple) : L.IsAmple := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have hnil : i.ker ≤ X.nilradical := (isThickening_iff_ker_le_nilradical i).mp inferInstance
  obtain ⟨N, hN⟩ : ∃ N : ℕ, i.ker ^ (N + 1) = ⊥ := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.1 : Set X))
      (fun U ↦ U.1.isOpen) fun x _ ↦
        Set.mem_iUnion.mpr (Opens.mem_iSup.mp (by rw [iSup_affineOpens_eq_top X]; trivial))
    have hn (U : X.affineOpens) : ∃ k : ℕ, i.ker.ideal U ^ k ≤ (⊥ : X.IdealSheafData).ideal U :=
      have _ := IsLocallyNoetherian.component_noetherian U
      Ideal.exists_pow_le_of_le_radical_of_fg (by simpa [Scheme.nilradical,
        Scheme.IdealSheafData.radical_ideal] using Scheme.IdealSheafData.le_def.mp hnil U)
        (IsNoetherian.noetherian _)
    choose k hk using hn
    exact ⟨s.sup k, le_bot_iff.mp (Scheme.IdealSheafData.le_of_iSup_eq_top (U := fun j : s ↦ j.1)
      (top_unique fun x _ ↦ let ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
        Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hx⟩)
      fun j ↦ (Ideal.pow_le_pow_right (Nat.le_succ_of_le (Finset.le_sup j.2))).trans (hk j.1))⟩
  have hind (n : ℕ) : ((InvertibleSheaf.pullback (i.ker ^ (n + 1)).subschemeι).obj L).IsAmple := by
    induction n with
    | zero =>
      let e := isoOfKerEq (i.ker ^ 1).subschemeι i
        (by rw [Scheme.IdealSheafData.ker_subschemeι, pow_one])
      exact isAmple_pullback_of_comp (e := e.hom) (IsClosedImmersion.lift_fac _ _ _) hL
    | succ n ih =>
      have hpow : i.ker ^ (n + 2) ≤ i.ker ^ (n + 1) :=
        Scheme.IdealSheafData.le_def.mpr fun _ ↦ Ideal.pow_le_pow_right (Nat.le_succ (n + 1))
      have _ := IsFirstOrderThickening.inclusion_pow_succ (I := i.ker) (n := n) hpow
      let _ : (i.ker ^ (n + 2)).subscheme.Over (Spec (.of R)) :=
        ⟨(i.ker ^ (n + 2)).subschemeι ≫ (X ↘ Spec (.of R))⟩
      have _ : IsProper ((i.ker ^ (n + 2)).subscheme ↘ Spec (.of R)) :=
        inferInstanceAs (IsProper ((i.ker ^ (n + 2)).subschemeι ≫ (X ↘ Spec (.of R))))
      refine isAmple_of_isFirstOrderThickening_of_isProper (R := R)
        (Scheme.IdealSheafData.inclusion hpow) _ ?_
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp, Scheme.IdealSheafData.inclusion_subschemeι,
        LineBundleClass.pullback_mk]
      exact InvertibleSheaf.isAmple_iff.mp ih
  let eN := isoOfKerEq (𝟙 X) (i.ker ^ (N + 1)).subschemeι
    (by rw [Scheme.Hom.ker_eq_bot_of_isIso, Scheme.IdealSheafData.ker_subschemeι, hN])
  have h1 := isAmple_pullback_of_comp (e := eN.hom)
    (IsClosedImmersion.lift_fac (i.ker ^ (N + 1)).subschemeι (𝟙 X) _) (hind N)
  rwa [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_id,
    ← InvertibleSheaf.isAmple_iff] at h1
/-- **Ampleness equivalence across thickenings**: `L.IsAmple ↔ (i^* L).IsAmple`. -/
theorem isAmple_iff_pullback_isAmple_of_isThickening {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsThickening i] (L : InvertibleSheaf X) :
    L.IsAmple ↔ ((InvertibleSheaf.pullback i).obj L).IsAmple :=
  ⟨fun hL ↦ by rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
               exact (InvertibleSheaf.isAmple_iff.mp hL).pullback_of_isAffineHom i,
   isAmple_of_isThickening_of_isProper (R := R) i L⟩
/-- **Projectivity across thickenings**: proper Noetherian `X` with `i^* L` ample is projective. -/
theorem isProjective_of_isThickening_of_isProper_isAmple {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsThickening i] (L : InvertibleSheaf X)
    (hL : ((InvertibleSheaf.pullback i).obj L).IsAmple) :
    IsProjective (X ↘ Spec (.of R)) ∧ X.IsProjectiveOver R :=
  let h := InvertibleSheaf.isAmple_iff.mp (isAmple_of_isThickening_of_isProper (R := R) i L hL)
  ⟨h.isProjective_over, h.isProjectiveOver⟩
end AmplenessTheorems
end AmplenessPreservation

/-! ### Section 3: Inductive Formal Projective Deformation Tower Lifting -/
section PolarizedDeformationTowers
/-- Pure geometric data of a polarized formal deformation tower $(X_n, L_n)_{n \ge 0}$
over $\mathrm{Spf}(R, I)$ lifting $(p_0, L_0)$ (strictly Type-valued fields, zero `: Prop`). -/
structure PolarizedDeformationTower (R : Type u) [CommRing R] (I : Ideal R)
    {X₀ : Scheme.{u}} (p₀ : X₀ ⟶ Spec (.of (R ⧸ I))) (L₀ : InvertibleSheaf X₀) where
  /-- Scheme $X_n$ at thickening level $n$. -/
  obj : ℕ → Scheme.{u}
  /-- Structure morphism $p_n : X_n \to \mathrm{Spec}(R / I^{n+1})$. -/
  proj : ∀ n : ℕ, obj n ⟶ (AdicThickeningSystem.spf I).X n
  /-- Single-step closed thickening transition $j_n : X_n \to X_{n+1}$. -/
  stepMap : ∀ n : ℕ, obj n ⟶ obj (n + 1)
  /-- Polarizing invertible sheaf $L_n$ on $X_n$. -/
  lineBundle : ∀ n : ℕ, InvertibleSheaf (obj n)
  /-- Step pullback isomorphism $j_n^* L_{n+1} \cong L_n$. -/
  lineBundleStepIso : ∀ n : ℕ,
    ((InvertibleSheaf.pullback (stepMap n)).obj (lineBundle (n + 1))).obj ≅ (lineBundle n).obj
  /-- Central-fiber identification $X_0^{\mathrm{tower}} \cong X_0$. -/
  isoZero : obj 0 ≅ X₀
  /-- Central-fiber polarization identification $\mathrm{isoZero}^* L_0 \cong L_0$. -/
  lineBundleZeroIso : ((InvertibleSheaf.pullback isoZero.hom).obj L₀).obj ≅ (lineBundle 0).obj
section TowerBasic
variable {R : Type u} [CommRing R] {I : Ideal R} {X₀ : Scheme.{u}}
  {p₀ : X₀ ⟶ Spec (.of (R ⧸ I))} {L₀ : InvertibleSheaf X₀}
/-- Composite transition $X_m \to X_n$ for $m \le n$ obtained by iterating `T.stepMap`. -/
@[expose] def PolarizedDeformationTower.transition (T : PolarizedDeformationTower R I p₀ L₀) :
    ∀ {m n : ℕ}, m ≤ n → (T.obj m ⟶ T.obj n)
  | m, n, h => if heq : m = n then eqToHom (congrArg T.obj heq) else
    match n, h, heq with
    | 0, h, heq => absurd (Nat.eq_zero_of_le_zero h) heq
    | k + 1, h, heq => T.transition (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) ≫ T.stepMap k
/-- Reflexivity of `PolarizedDeformationTower.transition`: the self-transition is the identity. -/
@[simp] theorem PolarizedDeformationTower.transition_refl (T : PolarizedDeformationTower R I p₀ L₀)
    (m : ℕ) : T.transition (le_refl m) = 𝟙 (T.obj m) := by
  unfold PolarizedDeformationTower.transition; simp
/-- Step recurrence of `PolarizedDeformationTower.transition` for `m ≤ k + 1`. -/
@[simp] theorem PolarizedDeformationTower.transition_succ (T : PolarizedDeformationTower R I p₀ L₀)
    {m k : ℕ} (h : m ≤ k) : T.transition (Nat.le_succ_of_le h) = T.transition h ≫ T.stepMap k := by
  have hne : m ≠ k + 1 := by omega
  conv_lhs => unfold PolarizedDeformationTower.transition
  simp [hne]
/-- Composition law for `PolarizedDeformationTower.transition`. -/
theorem PolarizedDeformationTower.transition_comp (T : PolarizedDeformationTower R I p₀ L₀)
    {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    T.transition h₁ ≫ T.transition h₂ = T.transition (h₁.trans h₂) := by
  induction n, h₂ using Nat.le_induction with
  | base => rw [T.transition_refl, Category.comp_id]
  | succ r hr ih => rw [T.transition_succ hr, T.transition_succ (h₁.trans hr), ← Category.assoc, ih]
/-- Smoothness, properness, flatness, Cartesian transitions, central-fiber compatibility, and
levelwise ampleness predicate for a `PolarizedDeformationTower`. -/
@[expose] def IsSmoothProperProjectiveTower (T : PolarizedDeformationTower R I p₀ L₀) : Prop :=
  (∀ n, Smooth (T.proj n)) ∧ (∀ n, IsProper (T.proj n)) ∧ (∀ n, Flat (T.proj n)) ∧
    (∀ n, IsPullback (T.stepMap n) (T.proj n) (T.proj (n + 1)) ((AdicThickeningSystem.spf I).ι n)) ∧
    T.isoZero.hom ≫ p₀ = T.proj 0 ≫ (AdicThickeningSystem.spfZeroIso R I).hom ∧
    ∀ n, (T.lineBundle n).IsAmple
/-- **Automatic ampleness propagation along a formal deformation tower** over Noetherian `R`. -/
theorem isSmoothProperProjectiveTower_of_centralAmple [IsNoetherianRing R] (hL₀ : L₀.IsAmple)
    (T : PolarizedDeformationTower R I p₀ L₀) (hSm : ∀ n, Smooth (T.proj n))
    (hPr : ∀ n, IsProper (T.proj n)) (hFl : ∀ n, Flat (T.proj n))
    (hPb : ∀ n, IsPullback (T.stepMap n) (T.proj n) (T.proj (n + 1))
      ((AdicThickeningSystem.spf I).ι n))
    (hZero : T.isoZero.hom ≫ p₀ = T.proj 0 ≫ (AdicThickeningSystem.spfZeroIso R I).hom) :
    IsSmoothProperProjectiveTower T := by
  refine ⟨hSm, hPr, hFl, hPb, hZero, fun n ↦ ?_⟩
  induction n with
  | zero =>
    rw [← InvertibleSheaf.isAmple_iff_of_iso T.lineBundleZeroIso, InvertibleSheaf.isAmple_iff,
      ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hL₀).pullback_of_isAffineHom T.isoZero.hom
  | succ k ih =>
    have _ : IsFirstOrderThickening ((AdicThickeningSystem.spf I).ι k) :=
      IsFirstOrderThickening.SpecMap_quotient_factor_pow_succ _
    have _ : IsFirstOrderThickening (T.stepMap k) :=
      MorphismProperty.of_isPullback (hPb k).flip inferInstance
    let _ : (T.obj (k + 1)).Over (Spec (.of (R ⧸ I ^ (k + 2)))) := ⟨T.proj (k + 1)⟩
    have _ : IsProper (T.obj (k + 1) ↘ Spec (.of (R ⧸ I ^ (k + 2)))) := hPr (k + 1)
    exact isAmple_of_isFirstOrderThickening_of_isProper (R := R ⧸ I ^ (k + 2)) (T.stepMap k)
      (T.lineBundle (k + 1)) ((InvertibleSheaf.isAmple_iff_of_iso (T.lineBundleStepIso k)).mpr ih)
/-- Every level `T.proj n` of an `IsSmoothProperProjectiveTower` is projective. -/
theorem isProjective_level_of_isSmoothProperProjectiveTower
    {T : PolarizedDeformationTower R I p₀ L₀} (hT : IsSmoothProperProjectiveTower T) (n : ℕ) :
    IsProjective (T.proj n) :=
  let _ : (T.obj n).Over (Spec (.of (R ⧸ I ^ (n + 1)))) := ⟨T.proj n⟩
  have _ : IsProper (T.obj n ↘ Spec (.of (R ⧸ I ^ (n + 1)))) := hT.2.1 n
  (InvertibleSheaf.isAmple_iff.mp (hT.2.2.2.2.2 n)).isProjective_over (R := R ⧸ I ^ (n + 1))
/-- Bridge constructing a `FormalDeformationTower R I p₀` from a `PolarizedDeformationTower`. -/
@[expose] def PolarizedDeformationTower.toFormalDeformationTower
    (T : PolarizedDeformationTower R I p₀ L₀) (hFl : ∀ n, Flat (T.proj n))
    (hPb : ∀ n, IsPullback (T.stepMap n) (T.proj n) (T.proj (n + 1))
      ((AdicThickeningSystem.spf I).ι n))
    (hZero : T.isoZero.hom ≫ p₀ = T.proj 0 ≫ (AdicThickeningSystem.spfZeroIso R I).hom) :
    FormalDeformationTower R I p₀ where
  tower := { obj := T.obj, map := fun f ↦ T.transition (leOfHom f), map_id := T.transition_refl
             map_comp := fun f g ↦ (T.transition_comp (leOfHom f) (leOfHom g)).symm }
  proj := T.proj; flat_proj := hFl; isoZero := T.isoZero; isoZero_hom_comp := hZero
  isPullback_transition {m n} h := by
    induction n, h using Nat.le_induction with
    | base =>
      change IsPullback (T.transition (le_refl m)) _ _ _
      rw [T.transition_refl, (AdicThickeningSystem.spf I).transition_refl]
      exact IsPullback.of_id_fst
    | succ k hk ih =>
      change IsPullback (T.transition (Nat.le_succ_of_le hk)) _ _ _
      rw [T.transition_succ hk, (AdicThickeningSystem.spf I).transition_succ_of_le hk]
      exact ih.paste_horiz (hPb k)
end TowerBasic
/-- **Inductive compatible formal system lifting for unobstructed functors** along any annihilated
Artinian tower. -/
theorem exists_compatible_formal_system_of_unobstructed {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {F : ArtinLocalAlg W k ⥤ Type w} {V : Type*} [AddCommGroup V]
    [Module k V] [Subsingleton V] (O : ObstructionTheory F V) (hO : O.IsComplete)
    (A : ℕ → ArtinLocalAlg W k) (tr : ∀ n : ℕ, A (n + 1) ⟶ A n)
    [∀ n, IsAnnihilatedHom (tr n)] (x₀ : F.obj (A 0)) :
    ∃ x : ∀ n : ℕ, F.obj (A n), x 0 = x₀ ∧ ∀ n : ℕ, F.map (tr n) (x (n + 1)) = x n := by
  have hlift (n : ℕ) (y : F.obj (A n)) : ∃ y' : F.obj (A (n + 1)), F.map (tr n) y' = y :=
    hO.exists_of_ob_eq_zero (tr n) (Subsingleton.elim _ 0)
  choose step hstep using hlift
  let x : ∀ n : ℕ, F.obj (A n) := fun n ↦ Nat.rec x₀ (fun m ih ↦ step m ih) n
  exact ⟨x, rfl, fun n ↦ hstep n (x n)⟩
/-- **Inductive formal lifting over local-ring jets** when $H^2(X_0, T_{X_0}) = 0$ and
$H^2(X_0, \mathcal{O}_{X_0}) = 0$. -/
theorem exists_compatible_jet_system_of_H2_subsingleton (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of (ResidueField R)))]
    [Smooth (X₀ ↘ Spec (.of (ResidueField R)))]
    [Subsingleton (tangentCohomology (ResidueField R) X₀ 2)]
    [Subsingleton (structCohomology X₀ 2)]
    {F : ArtinLocalAlg R (ResidueField R) ⥤ Type w}
    (O : ObstructionTheory F (tangentCohomology (ResidueField R) X₀ 2 × structCohomology X₀ 2))
    (hO : O.IsComplete) (x₀ : F.obj (jetQuotient R 0)) :
    ∃ x : ∀ n : ℕ, F.obj (jetQuotient R n),
      x 0 = x₀ ∧ ∀ n : ℕ, F.map (jetTransition R n) (x (n + 1)) = x n :=
  let _ : ∀ n, IsAnnihilatedHom (jetTransition R n) := isAnnihilatedHom_jetTransition R
  exists_compatible_formal_system_of_unobstructed O hO (fun n ↦ jetQuotient R n)
    (fun n ↦ jetTransition R n) x₀
section ProjectiveLineTower
/-- Tautological ample twisting sheaf $\mathcal{O}_{\mathbb{P}^1_S}(1)$ on `projectiveLine S`. -/
@[expose] def projectiveLineTwistingOne (S : Type u) [CommRing S] :
    InvertibleSheaf (projectiveLine S) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) 1,
    inferInstance⟩
/-- `projectiveLine S ↘ Spec S` is smooth over any commutative ring `S`. -/
theorem smooth_projectiveLine (S : Type u) [CommRing S] :
    Smooth (projectiveLine S ↘ Spec (.of S)) :=
  SmoothOfRelativeDimension.smooth 1 (projectiveLine S ↘ Spec (.of S))
/-- `projectiveLineTwistingOne S` is ample on `projectiveLine S` over any commutative ring `S`. -/
theorem isAmple_projectiveLineTwistingOne (S : Type u) [CommRing S] :
    (projectiveLineTwistingOne S).IsAmple :=
  InvertibleSheaf.isAmple_iff.mpr <| Proj.isAmple_twistingSheaf (_root_.SymmetricAlgebra.ι S _)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule S (Fin 2 → S))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top S (Fin 2 → S) id (by simp)) Nat.one_pos
/-- Over any field `k`, `H²(ℙ¹_k, T_{ℙ¹_k}) = 0` unconditionally. -/
theorem subsingleton_tangentCohomology_projectiveLine (k : Type u) [Field k] :
    let _ := smooth_projectiveLine k; Subsingleton (tangentCohomology k (projectiveLine k) 2) :=
  let _ := smooth_projectiveLine k
  (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le
    (tangentSheaf k (projectiveLine k)).obj 2 (by simp)
/-- Over any field `k`, `H²(ℙ¹_k, 𝒪_{ℙ¹_k}) = 0` unconditionally. -/
theorem subsingleton_structCohomology_projectiveLine (k : Type u) [Field k] :
    Subsingleton (structCohomology (projectiveLine k) 2) :=
  (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le (𝟙_ (projectiveLine k).Modules) 2
    (by simp)
/-- Base-change morphism $\mathbb{P}^1_S \to \mathbb{P}^1_R$ induced by an $R$-algebra `S`. -/
@[expose] def projectiveLineBaseChange (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    projectiveLine S ⟶ projectiveLine R :=
  (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom ≫
    (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom ≫
      Proj.baseChangeProjection (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) S
/-- Cartesian base-change square for `projectiveLineBaseChange R S`. -/
theorem isPullback_projectiveLineBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    IsPullback (projectiveLineBaseChange R S) (projectiveLine S ↘ Spec (.of S))
      (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, projectiveLineBaseChange,
      Iso.inv_hom_id_assoc])
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]) (by simp) (by simp)
/-- Pullback isomorphism $\mathcal{O}_{\mathbb{P}^1_R}(1)|_{\mathbb{P}^1_S} \cong
\mathcal{O}_{\mathbb{P}^1_S}(1)$ along `projectiveLineBaseChange R S`. -/
@[expose] def projectiveLineBaseChangeTwistingIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    ((InvertibleSheaf.pullback (projectiveLineBaseChange R S)).obj
      (projectiveLineTwistingOne R)).obj ≅ (projectiveLineTwistingOne S).obj := by
  let f₁ := TauCeti.GradedAlgebra.baseChangeMap S
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
  let f₂ := (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := R) (S := S)
    (M := Fin 2 → R)).toGradedRingHom
  let eLin := TensorProduct.piScalarRight R S S (Fin 2)
  let f₃ := _root_.SymmetricAlgebra.gradedMap S eLin.toLinearMap
  let hg := HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S _)
    (HomogeneousIdeal.irrelevant_le_map_comp
      (HomogeneousIdeal.irrelevant_le_map_of_surjective f₂
        TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective f₃ (by
        simpa only [f₃, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
          _root_.SymmetricAlgebra.map_surjective S eLin.toLinearMap eLin.surjective)))
  have hmap : projectiveLineBaseChange R S = Proj.map ((f₃.comp f₂).comp f₁) hg := by
    rw [projectiveLineBaseChange, Proj.symmetricAlgebraMapIso_hom,
      Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def,
      ← Proj.map_comp, ← Proj.map_comp]; rfl
  exact ((Scheme.Modules.pullbackCongr hmap).app _).trans <|
    @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap _ hg 1)
      (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ hg 1)
/-- **Unconditional polarized formal deformation tower of $\mathbb{P}^1_{R/I}$**. -/
@[expose] def projectiveLineFormalTower (R : Type u) [CommRing R] (I : Ideal R) :
    PolarizedDeformationTower R I
      (projectiveLine (R ⧸ I) ↘ Spec (.of (R ⧸ I))) (projectiveLineTwistingOne (R ⧸ I)) where
  obj n := projectiveLine (R ⧸ I ^ (n + 1))
  proj n := projectiveLine (R ⧸ I ^ (n + 1)) ↘ Spec (.of (R ⧸ I ^ (n + 1)))
  stepMap n := let _ := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
    (Nat.le_succ (n + 1)))).toAlgebra; projectiveLineBaseChange (R ⧸ I ^ (n + 2)) (R ⧸ I ^ (n + 1))
  lineBundle n := projectiveLineTwistingOne (R ⧸ I ^ (n + 1))
  lineBundleStepIso n := let _ := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
    (Nat.le_succ (n + 1)))).toAlgebra
    projectiveLineBaseChangeTwistingIso (R ⧸ I ^ (n + 2)) (R ⧸ I ^ (n + 1))
  isoZero := let _ := (Ideal.quotEquivOfEq (pow_one I).symm).toRingHom.toAlgebra
    have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (R ⧸ I ^ 1)))) :=
      inferInstanceAs (IsIso (AdicThickeningSystem.spfZeroIso R I).hom)
    have _ : IsIso (projectiveLineBaseChange (R ⧸ I) (R ⧸ I ^ 1)) :=
      MorphismProperty.of_isPullback (isPullback_projectiveLineBaseChange _ _).flip inferInstance
    asIso (projectiveLineBaseChange (R ⧸ I) (R ⧸ I ^ 1))
  lineBundleZeroIso := let _ := (Ideal.quotEquivOfEq (pow_one I).symm).toRingHom.toAlgebra
    projectiveLineBaseChangeTwistingIso (R ⧸ I) (R ⧸ I ^ 1)
/-- Level `n` scheme of `projectiveLineFormalTower R I` is `projectiveLine (R ⧸ I ^ (n + 1))`. -/
@[simp] theorem projectiveLineFormalTower_obj (R : Type u) [CommRing R] (I : Ideal R) (n : ℕ) :
    (projectiveLineFormalTower R I).obj n = projectiveLine (R ⧸ I ^ (n + 1)) := rfl
/-- Level `n` structure map of `projectiveLineFormalTower R I`. -/
@[simp] theorem projectiveLineFormalTower_proj (R : Type u) [CommRing R] (I : Ideal R) (n : ℕ) :
    (projectiveLineFormalTower R I).proj n =
      projectiveLine (R ⧸ I ^ (n + 1)) ↘ Spec (.of (R ⧸ I ^ (n + 1))) := rfl
/-- Level `n` line bundle of `projectiveLineFormalTower R I` is $\mathcal{O}(1)$. -/
@[simp] theorem projectiveLineFormalTower_lineBundle (R : Type u) [CommRing R] (I : Ideal R)
    (n : ℕ) :
    (projectiveLineFormalTower R I).lineBundle n = projectiveLineTwistingOne (R ⧸ I ^ (n + 1)) :=
  rfl
/-- Level `n` step transition of `projectiveLineFormalTower R I`. -/
@[simp] theorem projectiveLineFormalTower_stepMap (R : Type u) [CommRing R] (I : Ideal R)
    (n : ℕ) :
    (projectiveLineFormalTower R I).stepMap n =
      (let _ := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
        (Nat.le_succ (n + 1)))).toAlgebra
       projectiveLineBaseChange (R ⧸ I ^ (n + 2)) (R ⧸ I ^ (n + 1))) := rfl
/-- `projectiveLineFormalTower R I` is unconditionally smooth, proper, and projective over
Noetherian `R`. -/
theorem isSmoothProperProjectiveTower_projectiveLineFormalTower (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) :
    IsSmoothProperProjectiveTower (projectiveLineFormalTower R I) ∧
      ∀ n : ℕ, IsProjective ((projectiveLineFormalTower R I).proj n) := by
  have hT : IsSmoothProperProjectiveTower (projectiveLineFormalTower R I) := by
    refine isSmoothProperProjectiveTower_of_centralAmple (isAmple_projectiveLineTwistingOne (R ⧸ I))
      (projectiveLineFormalTower R I) (fun n ↦ smooth_projectiveLine (R ⧸ I ^ (n + 1)))
      (fun n ↦ inferInstanceAs
        (IsProper (projectiveLine (R ⧸ I ^ (n + 1)) ↘ Spec (.of (R ⧸ I ^ (n + 1))))))
      (fun n ↦ have _ := smooth_projectiveLine (R ⧸ I ^ (n + 1))
        inferInstanceAs (Flat (projectiveLine (R ⧸ I ^ (n + 1)) ↘ Spec (.of (R ⧸ I ^ (n + 1))))))
      (fun n ↦ let _ := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
          (Nat.le_succ (n + 1)))).toAlgebra
        isPullback_projectiveLineBaseChange (R ⧸ I ^ (n + 2)) (R ⧸ I ^ (n + 1))) ?_
    let _ := (Ideal.quotEquivOfEq (pow_one I).symm).toRingHom.toAlgebra
    have hb : Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (R ⧸ I ^ 1))) =
        (AdicThickeningSystem.spfZeroIso R I).hom := by
      rw [AdicThickeningSystem.spfZeroIso_def]; rfl
    exact (isPullback_projectiveLineBaseChange (R ⧸ I) (R ⧸ I ^ 1)).w.trans (by rw [hb]; rfl)
  exact ⟨hT, isProjective_level_of_isSmoothProperProjectiveTower hT⟩
end ProjectiveLineTower
end PolarizedDeformationTowers

/-! ### Section 4: Closed Ground Realizations and Sharpness Counterexamples -/
section GroundRealizationsAndSharpness
/-- **Equicharacteristic `0`-binder realization**: $\mathbb{P}^1_{\mathbb{Q}}$ lifts over
$\mathbb{Q}[t]/(t^{n+1})$ with vanishing $H^2(T)$ and $H^2(\mathcal{O})$. -/
theorem projectiveLine_rat_polyJet_formalTower :
    let _ := smooth_projectiveLine ℚ
    Subsingleton (tangentCohomology ℚ (projectiveLine ℚ) 2) ∧
      Subsingleton (structCohomology (projectiveLine ℚ) 2) ∧
      IsSmoothProperProjectiveTower
        (projectiveLineFormalTower ℚ[X] (Ideal.span {(Polynomial.X : ℚ[X])})) ∧
      ∀ n : ℕ, IsProjective
        ((projectiveLineFormalTower ℚ[X] (Ideal.span {(Polynomial.X : ℚ[X])})).proj n) :=
  let _ := smooth_projectiveLine ℚ
  let ⟨hT, hP⟩ := isSmoothProperProjectiveTower_projectiveLineFormalTower ℚ[X]
    (Ideal.span {(Polynomial.X : ℚ[X])})
  ⟨subsingleton_tangentCohomology_projectiveLine ℚ,
    subsingleton_structCohomology_projectiveLine ℚ, hT, hP⟩
open scoped WittVector.ConstantCoeff in
/-- **Mixed-characteristic `0`-binder realization**: $\mathbb{P}^1_{\mathbb{F}_5}$ lifts over
$\mathbb{Z}/5^{n+1}\mathbb{Z}$ with vanishing $H^2$ and annihilated Witt transitions. -/
theorem projectiveLine_zmodFive_adic_formalTower :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ := smooth_projectiveLine (ZMod 5)
    Subsingleton (tangentCohomology (ZMod 5) (projectiveLine (ZMod 5)) 2) ∧
      Subsingleton (structCohomology (projectiveLine (ZMod 5)) 2) ∧
      IsSmoothProperProjectiveTower (projectiveLineFormalTower ℤ (Ideal.span {(5 : ℤ)})) ∧
      (∀ n : ℕ, IsProjective ((projectiveLineFormalTower ℤ (Ideal.span {(5 : ℤ)})).proj n)) ∧
      ∀ n : ℕ, IsAnnihilatedHom (wittJetTransition (ZMod 5) 5 n) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ := smooth_projectiveLine (ZMod 5)
  let ⟨hT, hP⟩ := isSmoothProperProjectiveTower_projectiveLineFormalTower ℤ (Ideal.span {(5 : ℤ)})
  ⟨subsingleton_tangentCohomology_projectiveLine (ZMod 5),
    subsingleton_structCohomology_projectiveLine (ZMod 5), hT, hP,
    isAnnihilatedHom_wittJetTransition (ZMod 5) 5⟩
/-- **Non-triviality of $H^2$-vanishing on $\mathbb{P}^2_{\mathbb{Q}}$**: $H^2(\mathcal{O})=0$
while $H^2(\mathcal{O}(-3)) \neq 0$. -/
theorem projectivePlane_rat_cohomology_two_sharpness :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 3 → ℚ)
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 0) 2) ∧
      Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 (-3)) 2) := by
  let b := Pi.basisFun ℚ (Fin 3)
  refine ⟨b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by simp) (by decide), ?_⟩
  obtain ⟨e⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf (-3) (n := 1) (by simp)
  exact ⟨⟨e.symm (Finsupp.single ⟨fun _ ↦ -1, by simp⟩ (1 : ℚ)), 0,
    fun h0 ↦ by have := congrArg e h0; simp at this⟩⟩
/-- **Obstructed-lift sharpness**: along $\mathbb{Q}[t]/(t^3) \to \mathbb{Q}[\varepsilon]$, the
obstruction is nonzero and no lift exists. -/
theorem obstructed_cubeAlgToDualNumbers_rat :
    (sqZeroMaxIdealObstructionTheory ℚ ℚ).ob (cubeAlgToDualNumbers ℚ ℚ)
        (sqZeroMaxIdealDualNumbersEps ℚ ℚ) ≠ 0 ∧
      (¬ ∃ x' : (sqZeroMaxIdealDefFunctor ℚ ℚ).obj (cubeAlg ℚ ℚ),
        (sqZeroMaxIdealDefFunctor ℚ ℚ).map (cubeAlgToDualNumbers ℚ ℚ) x' =
          sqZeroMaxIdealDualNumbersEps ℚ ℚ) ∧
      ¬ IsUnobstructedFunctor (sqZeroMaxIdealDefFunctor ℚ ℚ) :=
  ⟨ob_cubeAlgToDualNumbers_eps_ne_zero ℚ ℚ, not_exists_map_cubeAlgToDualNumbers_eq_eps ℚ ℚ,
    not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor ℚ ℚ⟩
/-- **Ampleness sharpness on $\mathbb{P}^1_{\mathbb{Q}[\varepsilon]}$**: $\mathcal{O}(1)$ is ample
whereas $\mathcal{O}$ is not. -/
theorem not_isAmple_trivial_projectiveLine_dualNumbers_rat :
    (projectiveLineTwistingOne (DualNumber ℚ)).IsAmple ∧
      ¬ (InvertibleSheaf.trivial (projectiveLine (DualNumber ℚ))).IsAmple := by
  refine ⟨isAmple_projectiveLineTwistingOne (DualNumber ℚ), fun hamp ↦ ?_⟩
  let _ : Algebra (DualNumber ℚ) ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.toAlgebra
  let i := projectiveLineBaseChange (DualNumber ℚ) ℚ
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap (DualNumber ℚ) ℚ))) :=
    IsClosedImmersion.spec_of_surjective _ fun q ↦ ⟨TrivSqZeroExt.inl q, by
      change TrivSqZeroExt.fstHom ℚ ℚ ℚ (TrivSqZeroExt.inl q) = q; simp⟩
  have _ : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (isPullback_projectiveLineBaseChange _ _).flip inferInstance
  have hamp0 : (1 : LineBundleClass (projectiveLine ℚ)).IsAmple := by
    have h1 := (InvertibleSheaf.isAmple_iff.mp hamp).pullback_of_isAffineHom i
    rwa [LineBundleClass.mk_trivial, ← LineBundleClass.pullbackHom_apply, map_one] at h1
  exact projectiveLine.not_isQuasiAffine ℚ (LineBundleClass.isAmple_one_iff.mp hamp0)
end GroundRealizationsAndSharpness
end PaperLib.AlgebraicGeometry.Deformation
