module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

import PaperLib.AlgebraicGeometry.Cohomology.ChowLemma
import PaperLib.AlgebraicGeometry.Cohomology.GrauertProjFin
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Cohomology Finiteness for Proper Morphisms via Chow's Lemma and Noetherian Induction

Proves Grothendieck's finiteness theorem `grauert_finCohom_proper` for coherent sheaves
on proper schemes over a Noetherian ring under standard Lean axioms, using Chow's lemma,
closed-immersion
devissage, and Noetherian induction on closed subsets.

## Main declarations

* `AlgebraicGeometry.grauert_finCohom_proper`:
  pure-proof under standard Lean axioms that `H^q(X, M)` is a finitely generated `R`-module for
  every coherent
  `𝒪_X`-module `M` on a proper scheme `X ⟶ Spec R` over a Noetherian ring `R`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

section PushforwardFiniteness

private lemma isFlasque_pushforward_of_isFlasque {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules)
    [F.presheaf.IsFlasque] : ((pushforward f).obj F).presheaf.IsFlasque where
  epi {U V} i := ‹F.presheaf.IsFlasque›.epi ((Opens.map f.base).map i.unop).op

private lemma moduleFinite_of_exact_seq {R A B C : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Module.Finite R A] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g) : Module.Finite R B := by
  have : Module.Finite R (LinearMap.ker g) :=
    (LinearMap.exact_iff.mp hex) ▸ Module.Finite.range f
  have : Module.Finite R (B ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma moduleFinite_cohomology_X₂ {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))] {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (q : ℕ) [Module.Finite R (Cohomology S.X₁ q)] [Module.Finite R (Cohomology S.X₃ q)] :
    Module.Finite R (Cohomology S.X₂ q) :=
  moduleFinite_of_exact_seq (cohomologyMapBaseLinear R Y S.f q) (cohomologyMapBaseLinear R Y S.g q)
    (by simpa only [coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS q)

private lemma moduleFinite_cohomology_X₁ {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))] {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (q : ℕ) [Module.Finite R (Cohomology S.X₂ q)]
    (h₃ : ∀ p, p + 1 = q → Module.Finite R (Cohomology S.X₃ p)) :
    Module.Finite R (Cohomology S.X₁ q) := by
  cases q with
  | zero =>
    have : Mono S.f := hS.mono_f
    exact Module.Finite.of_injective (cohomologyMapBaseLinear R Y S.f 0) (by
      rw [coe_cohomologyMapBaseLinear]; exact cohomologyMap_injective S.f)
  | succ p =>
    have : Module.Finite R (Cohomology S.X₃ p) := h₃ p rfl
    exact moduleFinite_of_exact_seq (cohomologyδBaseLinear R Y hS p (p + 1) rfl)
      (cohomologyMapBaseLinear R Y S.f (p + 1)) (by
        simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
          exact_cohomologyδ_cohomologyMap hS p (p + 1) rfl)

private lemma moduleFinite_cohomology_of_morphism {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))] {A B : Y.Modules} (η : A ⟶ B)
    (hKer : ∀ k, Module.Finite R (Cohomology (kernel η) k))
    (hCok : ∀ k, Module.Finite R (Cohomology (cokernel η) k))
    (hB : ∀ k, Module.Finite R (Cohomology B k)) (q : ℕ) :
    Module.Finite R (Cohomology A q) := by
  let im := kernel (cokernel.π η)
  let S_im := ShortComplex.mk (kernel.ι (cokernel.π η)) (cokernel.π η) (kernel.condition _)
  have hS_im : S_im.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S_im (kernelIsKernel _)) inferInstance inferInstance
  have hFinIm (k : ℕ) : Module.Finite R (Cohomology im k) :=
    have : Module.Finite R (Cohomology B k) := hB k
    moduleFinite_cohomology_X₁ hS_im k fun p _ ↦ hCok p
  let pIm : A ⟶ im := kernel.lift (cokernel.π η) η (cokernel.condition η)
  have : Epi pIm := inferInstanceAs (Epi (Abelian.factorThruImage η))
  let S_ker := ShortComplex.mk (kernel.ι η) pIm (by
    rw [← cancel_mono (kernel.ι (cokernel.π η)), Category.assoc, zero_comp]; simp [pIm])
  have hS_ker : S_ker.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S_ker
      (KernelFork.IsLimit.ofι _ _ (fun k hk ↦ kernel.lift η k <| by
        have := congrArg (· ≫ kernel.ι (cokernel.π η)) hk; simpa [S_ker, pIm] using this)
        (fun _ _ ↦ kernel.lift_ι _ _ _)
        (fun _ _ _ hm ↦ by rw [← cancel_mono (kernel.ι η), hm, kernel.lift_ι])))
    inferInstance inferInstance
  have : Module.Finite R (Cohomology (kernel η) q) := hKer q
  have : Module.Finite R (Cohomology im q) := hFinIm q
  exact moduleFinite_cohomology_X₂ hS_ker q

private def cokernelIsoRightDerivedOne {X Y : Scheme.{u}} (f : X ⟶ Y)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂] :
    cokernel ((pushforward f).map S.g) ≅ (f.higherDirectImage 1).obj S.X₁ := by
  let G := pushforward f
  let R := injectiveResolution S.X₃
  let K := (G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex
  let sc1 := K.sc' 0 1 2
  let ι₀G : G.obj S.X₃ ⟶ sc1.X₂ := G.map R.ι₀
  let g1 : sc1.X₁ ⟶ G.obj S.X₃ := G.map S.g
  have hTzero : ι₀G ≫ sc1.g = 0 := by
    change G.map R.ι₀ ≫ G.map (R.cocomplex.d 0 1) = 0; rw [← G.map_comp]; simp
  have hT : (ShortComplex.mk ι₀G sc1.g hTzero).Exact :=
    R.exact_ι₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have : Mono ι₀G := inferInstanceAs (Mono (G.map R.ι₀))
  have : Epi (kernel.lift sc1.g ι₀G hTzero) := hT.epi_kernelLift
  have : IsIso (kernel.lift sc1.g ι₀G hTzero) := isIso_of_mono_of_epi _
  let kIso : G.obj S.X₃ ≅ kernel sc1.g := asIso (kernel.lift sc1.g ι₀G hTzero)
  have hfac : kernel.lift sc1.g sc1.f sc1.zero = g1 ≫ kIso.hom := by
    apply equalizer.hom_ext
    rw [kernel.lift_ι, Category.assoc, show kIso.hom ≫ kernel.ι sc1.g = ι₀G from
      kernel.lift_ι _ _ _]
    exact G.map_comp S.g R.ι₀
  let eCok : cokernel g1 ≅ cokernel (kernel.lift sc1.g sc1.f sc1.zero) :=
    cokernel.mapIso g1 (kernel.lift sc1.g sc1.f sc1.zero) (Iso.refl _) kIso
      (by simpa using hfac.symm)
  let hData := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel sc1
  exact eCok ≪≫ hData.leftHomologyIso.symm ≪≫ sc1.leftHomologyIso ≪≫
    (HomologicalComplex.homologyIsoSc' K 0 1 2 (by simp) (by simp)).symm ≪≫
    ((R.ofShortExact hS).isoRightDerivedObj G 1).symm

private def cohomologyZeroPushforwardLinearEquiv {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of R))) (N : X.Modules) :
    Cohomology ((pushforward f).obj N) 0 ≃ₗ[R] Cohomology N 0 := by
  let eAdd : Γ((pushforward f).obj N, ⊤) ≃+ Γ(N, ⊤) :=
    (N.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top f).symm).op).addCommGroupIsoToAddEquiv
  let eTop : Γ((pushforward f).obj N, ⊤) ≃ₗ[R] Γ(N, ⊤) :=
    { eAdd with
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply, base_smul_globalSections, base_smul_globalSections]
        let s' : Γ(N, f ⁻¹ᵁ ⊤) := s
        change N.presheaf.map (eqToHom (Scheme.Hom.preimage_top f).symm).op
            (f.app ⊤ (baseRingToGlobalSections R Y r) • s') =
          baseRingToGlobalSections R X r •
            N.presheaf.map (eqToHom (Scheme.Hom.preimage_top f).symm).op s'
        rw [N.map_smul]
        congr 1
        rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply]
        have hcomp := congrArg
          (fun φ : X ⟶ Spec (.of R) ↦ φ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) hf
        rw [Scheme.Hom.comp_appTop] at hcomp
        have happ (x : Γ(Y, ⊤)) :
            (f.app ⊤ ≫ X.presheaf.map (eqToHom (Scheme.Hom.preimage_top f).symm).op) x =
              f.appTop x :=
          ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id X.presheaf (op ⊤)) (f.app ⊤ x)
        exact (happ _).trans hcomp }
  exact (cohomologyZeroBaseLinearEquiv R Y ((pushforward f).obj N)).trans
    (eTop.trans (cohomologyZeroBaseLinearEquiv R X N).symm)

private lemma cohomologyZeroPushforwardLinearEquiv_naturality {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of R)))
    {N₁ N₂ : X.Modules} (φ : N₁ ⟶ N₂) (x : Cohomology ((pushforward f).obj N₁) 0) :
    cohomologyZeroPushforwardLinearEquiv f hf N₂
      (cohomologyMapBaseLinear R Y ((pushforward f).map φ) 0 x) =
    cohomologyMapBaseLinear R X φ 0 (cohomologyZeroPushforwardLinearEquiv f hf N₁ x) := by
  dsimp only [cohomologyZeroPushforwardLinearEquiv, LinearEquiv.trans_apply]
  apply (cohomologyZeroBaseLinearEquiv R X N₂).injective
  rw [LinearEquiv.apply_symm_apply, cohomologyZeroBaseLinearEquiv_naturality,
    cohomologyZeroBaseLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
  exact (φ.mapPresheaf.naturality_apply (eqToHom (Scheme.Hom.preimage_top f).symm).op _).symm

private lemma moduleFinite_cohomology_succ_step
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of R))) (m : ℕ)
    (ih : ∀ m', m = m' + 1 → ∀ (Q : X.Modules),
      (∀ k, 1 ≤ k → k ≤ m' + 1 → Module.Finite R (Cohomology Q k)) →
      (∀ r p, 1 ≤ r → r + p ≤ m' + 1 →
        Module.Finite R (Cohomology ((f.higherDirectImage r).obj Q) p)) →
      Module.Finite R (Cohomology ((pushforward f).obj Q) (m' + 1)))
    (N : X.Modules)
    (hN : ∀ k, 1 ≤ k → k ≤ m + 1 → Module.Finite R (Cohomology N k))
    (hR : ∀ r p, 1 ≤ r → r + p ≤ m + 1 →
      Module.Finite R (Cohomology ((f.higherDirectImage r).obj N) p)) :
    Module.Finite R (Cohomology ((pushforward f).obj N) (m + 1)) := by
  let G := pushforward f
  let I := Injective.under N; let ι : N ⟶ I := Injective.ι N; let Q := cokernel ι
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)) inferInstance inferInstance
  have : I.presheaf.IsFlasque := isFlasque_of_injective I
  have : (G.obj I).presheaf.IsFlasque := isFlasque_pushforward_of_isFlasque f I
  have : Mono (G.map ι) := G.map_mono ι
  let K := cokernel (G.map ι)
  let S₁ := ShortComplex.mk (G.map ι) (cokernel.π (G.map ι)) (cokernel.condition (G.map ι))
  have hS₁ : S₁.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel S₁ (cokernelIsCokernel (G.map ι)))
    inferInstance inferInstance
  let j : K ⟶ G.obj Q := cokernel.desc (G.map ι) (G.map (cokernel.π ι))
    (by rw [← G.map_comp, cokernel.condition, G.map_zero])
  have : Mono j := (S.map G).exact_iff_mono_cokernel_desc.mp
    (hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance)
  cases m with
  | zero =>
    have : Module.Finite R (Cohomology N 1) := hN 1 le_rfl le_rfl
    let eGN := cohomologyOneLinearEquivOfIsFlasque R hS₁
    let eN := cohomologyOneLinearEquivOfIsFlasque R hS
    let eQ := cohomologyZeroPushforwardLinearEquiv f hf Q
    let eI := cohomologyZeroPushforwardLinearEquiv f hf I
    let φK := cohomologyMapBaseLinear R Y j 0
    let πG := cohomologyMapBaseLinear R Y (cokernel.π (G.map ι)) 0
    let πN := cohomologyMapBaseLinear R X (cokernel.π ι) 0
    have hfac (y : Cohomology (G.obj I) 0) : eQ (φK (πG y)) = πN (eI y) := by
      have hcomp : φK (πG y) = cohomologyMapBaseLinear R Y (G.map (cokernel.π ι)) 0 y := by
        dsimp only [φK, πG]
        rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, cokernel.π_desc]
      rw [hcomp]
      exact cohomologyZeroPushforwardLinearEquiv_naturality f hf (cokernel.π ι) y
    let ψ : (Cohomology K 0 ⧸ LinearMap.range πG) →ₗ[R]
        (Cohomology Q 0 ⧸ LinearMap.range πN) :=
      Submodule.mapQ _ _ (eQ.toLinearMap ∘ₗ φK) fun x ⟨y, hy⟩ ↦ ⟨eI y, hy ▸ (hfac y).symm⟩
    refine Module.Finite.of_injective (eN.toLinearMap ∘ₗ ψ ∘ₗ eGN.symm.toLinearMap) ?_
    refine eN.injective.comp (((injective_iff_map_eq_zero ψ).mpr fun q hq ↦ ?_).comp
      eGN.symm.injective)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    have hφ_inj : Function.Injective φK := by
      rw [coe_cohomologyMapBaseLinear]; exact cohomologyMap_injective j
    have hz : z = πG (eI.symm y) := hφ_inj <| eQ.injective <| by
      rw [hfac, LinearEquiv.apply_symm_apply]; exact hy.symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨eI.symm y, hz.symm⟩
  | succ m =>
    let S₂ := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS₂ : S₂.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel S₂ (cokernelIsCokernel j)) inferInstance inferInstance
    have : Module.Finite R (Cohomology (G.obj Q) (m + 1)) :=
      ih m rfl Q
        (fun k hk1 hk2 ↦ by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have : Module.Finite R (Cohomology N (k' + 2)) := hN (k' + 2) (by omega) (by omega)
          exact Module.Finite.equiv (cohomologySuccLinearEquivOfIsFlasque R hS k').symm)
        (fun r p hr hrp ↦ by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
          have : Module.Finite R (Cohomology ((f.higherDirectImage (r' + 2)).obj N) p) :=
            hR (r' + 2) p (by omega) (by omega)
          exact Module.Finite.equiv
            (cohomologyBaseLinearEquivOfIso R (G.rightDerivedObjX₁IsoOfShortExact hS r') p))
    have eCokj : cokernel j ≅ (f.higherDirectImage 1).obj N := by
      have hfac : cokernel.π (G.map ι) ≫ j = G.map (cokernel.π ι) := cokernel.π_desc _ _ _
      let e1 : cokernel j ≅ cokernel (G.map (cokernel.π ι)) :=
        { hom := cokernel.desc j (cokernel.π (G.map (cokernel.π ι)))
            (by rw [← cancel_epi (cokernel.π (G.map ι)), ← Category.assoc, hfac,
              cokernel.condition, comp_zero])
          inv := cokernel.desc (G.map (cokernel.π ι)) (cokernel.π j)
            (by rw [← hfac, Category.assoc, cokernel.condition, comp_zero])
          hom_inv_id := by apply coequalizer.hom_ext; simp
          inv_hom_id := by apply coequalizer.hom_ext; simp }
      exact e1 ≪≫ cokernelIsoRightDerivedOne f hS
    have : Module.Finite R (Cohomology K (m + 1)) :=
      moduleFinite_cohomology_X₁ hS₂ (m + 1) fun p hp ↦ by
        have : Module.Finite R (Cohomology ((f.higherDirectImage 1).obj N) p) :=
          hR 1 p le_rfl (by omega)
        exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R eCokj p).symm
    exact Module.Finite.equiv (cohomologySuccLinearEquivOfIsFlasque R hS₁ m)

private lemma moduleFinite_cohomology_pushforward_of_higherDirectImage
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of R)))
    (N : X.Modules) (q : ℕ)
    (hN : ∀ k, k ≤ q → Module.Finite R (Cohomology N k))
    (hR : ∀ r p, 1 ≤ r → r + p ≤ q →
      Module.Finite R (Cohomology ((f.higherDirectImage r).obj N) p)) :
    Module.Finite R (Cohomology ((pushforward f).obj N) q) := by
  cases q with
  | zero =>
    have : Module.Finite R (Cohomology N 0) := hN 0 le_rfl
    exact Module.Finite.equiv (cohomologyZeroPushforwardLinearEquiv f hf N).symm
  | succ m =>
    have hsucc : ∀ (m : ℕ) (N : X.Modules),
        (∀ k, 1 ≤ k → k ≤ m + 1 → Module.Finite R (Cohomology N k)) →
        (∀ r p, 1 ≤ r → r + p ≤ m + 1 →
          Module.Finite R (Cohomology ((f.higherDirectImage r).obj N) p)) →
        Module.Finite R (Cohomology ((pushforward f).obj N) (m + 1)) := by
      intro m; induction m with
      | zero => exact moduleFinite_cohomology_succ_step f hf 0 (fun _ h ↦ by omega)
      | succ m ih =>
        exact moduleFinite_cohomology_succ_step f hf (m + 1) (fun _ h ↦ by cases h; exact ih)
    exact hsucc m N (fun k _ hk ↦ hN k hk) hR

end PushforwardFiniteness

section ClosedImmersionAnnihilation

private lemma pullbackSections_of_isClosedImmersion {Z Y : Scheme.{u}} (j : Z ⟶ Y)
    [IsClosedImmersion j] (M : Y.Modules) [M.IsQuasicoherent] (U : Y.affineOpens) :
    Function.Surjective (((pullbackPushforwardAdjunction j).unit.app M).app U.1) ∧
    ∀ s : Γ(M, U.1), (((pullbackPushforwardAdjunction j).unit.app M).app U.1) s = 0 →
      s ∈ j.ker.ideal U • (⊤ : Submodule Γ(Y, U.1) Γ(M, U.1)) := by
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen (j ⁻¹ᵁ U.1) := hU.preimage j
  let : Algebra Γ(Y, U.1) Γ(Z, j ⁻¹ᵁ U.1) := (j.app U.1).hom.toAlgebra
  have hsurjR : Function.Surjective (algebraMap Γ(Y, U.1) Γ(Z, j ⁻¹ᵁ U.1)) :=
    j.app_surjective U.1 hU
  let e := j.pullbackSectionsEquiv M hU hV
  refine ⟨fun y ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨s, hs⟩ := TensorProduct.mk_surjective Γ(Y, U.1) Γ(M, U.1) Γ(Z, j ⁻¹ᵁ U.1) hsurjR
      (e.symm y)
    refine ⟨s, (j.pullbackSections_apply M U.1 s).symm.trans <| e.symm.injective ?_⟩
    exact (j.pullbackSectionsEquiv_symm_pullbackSections M hU hV s).trans hs
  · have h0 : j.pullbackSections M U.1 s = 0 := (j.pullbackSections_apply M U.1 s).trans hs
    have h1 : (1 : Γ(Z, j ⁻¹ᵁ U.1)) ⊗ₜ[Γ(Y, U.1)] s = 0 :=
      (j.pullbackSectionsEquiv_symm_pullbackSections M hU hV s).symm.trans
        (by rw [h0, map_zero]; rfl)
    let I := RingHom.ker (Algebra.ofId Γ(Y, U.1) Γ(Z, j ⁻¹ᵁ U.1))
    let e₀ := (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId Γ(Y, U.1) Γ(Z, j ⁻¹ᵁ U.1)) hsurjR).symm
    have hq := congrArg ((TensorProduct.quotTensorEquivQuotSMul Γ(M, U.1) I).toLinearMap ∘ₗ
      e₀.toLinearEquiv.toLinearMap.rTensor Γ(M, U.1)) h1
    have hmem : s ∈ I • (⊤ : Submodule Γ(Y, U.1) Γ(M, U.1)) := by
      simpa [e₀, Submodule.Quotient.mk_eq_zero] using hq
    exact Submodule.smul_mono_left (j.ker_apply U).symm.le hmem

private lemma isZero_of_forall_affineCover_subsingleton {Y : Scheme.{u}} (K : Y.Modules)
    [K.IsQuasicoherent] {ι : Type*} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : ⨆ i, U i = ⊤) (hsub : ∀ i, Subsingleton Γ(K, U i)) : IsZero K := by
  have : IsIso (0 : K ⟶ K) := Hom.isIso_of_bijective_app (0 : K ⟶ K) hU hcover fun i ↦
    have : Subsingleton Γ(K, U i) := hsub i
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  rw [IsZero.iff_id_eq_zero]
  have hinv := IsIso.hom_inv_id (0 : K ⟶ K)
  rw [zero_comp] at hinv
  exact hinv.symm

private lemma epi_unit_of_isClosedImmersion {Z Y : Scheme.{u}} (j : Z ⟶ Y) [IsClosedImmersion j]
    (M : Y.Modules) [M.IsQuasicoherent] : Epi ((pullbackPushforwardAdjunction j).unit.app M) :=
  Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦
    (pullbackSections_of_isClosedImmersion j M ⟨U, hU⟩).1

private lemma smul_eq_zero_of_kernel_unit_closedImmersion {Z Y : Scheme.{u}} (j : Z ⟶ Y)
    [IsClosedImmersion j] (M : Y.Modules) [M.IsQuasicoherent] (U : Y.affineOpens)
    (a : Γ(Y, U.1)) (ha : ∀ b ∈ j.ker.ideal U, ∀ x : Γ(M, U.1), (a * b) • x = 0)
    (s : Γ(kernel ((pullbackPushforwardAdjunction j).unit.app M), U.1)) :
    a • s = 0 := by
  let η := (pullbackPushforwardAdjunction j).unit.app M
  let E := sectionsFunctor U.1
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U.1)))
  have hι_inj : Function.Injective ((kernel.ι η).app U.1) :=
    (ModuleCat.mono_iff_injective (E.map (kernel.ι η))).mp inferInstance
  have hmem : (kernel.ι η).app U.1 s ∈ j.ker.ideal U • (⊤ : Submodule Γ(Y, U.1) Γ(M, U.1)) :=
    (pullbackSections_of_isClosedImmersion j M U).2 _ <|
      congrArg (fun α : kernel η ⟶ _ ↦ α.app U.1 s) (kernel.condition η)
  refine hι_inj ?_
  have hsmul : ((kernel.ι η).app U.1) (a • s) = a • ((kernel.ι η).app U.1 s) :=
    (E.map (kernel.ι η)).hom.map_smul a s
  rw [hsmul, map_zero]
  refine Submodule.smul_induction_on hmem (fun b hb x _ ↦ ?_) (fun _ _ hx hy ↦ by
    rw [smul_add, hx, hy, add_zero])
  rw [smul_smul]; exact ha b hb x

private lemma moduleFinite_cohomology_of_iterated_closedImmersion
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Z Y : Scheme.{u}} [Y.Over (Spec (.of R))] [IsLocallyNoetherian Y]
    (j : Z ⟶ Y) [IsClosedImmersion j]
    {ι : Type*} (U : ι → Y.affineOpens) (hcov : ⨆ i, (U i).1 = ⊤)
    (hZ : ∀ (N : Z.Modules) [N.IsCoherent] (q : ℕ),
      Module.Finite R (Cohomology ((pushforward j).obj N) q)) :
    ∀ (k : ℕ) (M : Y.Modules) [M.IsCoherent],
      (∀ i, ∀ a ∈ j.ker.ideal (U i) ^ k, ∀ s : Γ(M, (U i).1), a • s = 0) →
      ∀ q, Module.Finite R (Cohomology M q)
  | 0, M, _, h0, q => by
    have hZ0 : IsZero M := isZero_of_forall_affineCover_subsingleton M (fun i ↦ (U i).1)
      (fun i ↦ (U i).2) hcov fun i ↦ subsingleton_of_forall_eq 0 fun s ↦ by
        simpa using h0 i 1 (by simp) s
    have : Subsingleton (Cohomology M q) :=
      AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor Y q).map_isZero hZ0)
    exact Module.Finite.of_finite
  | k + 1, M, _, hpow, q => by
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
    let η : M ⟶ (pushforward j).obj ((Scheme.Modules.pullback j).obj M) :=
      (pullbackPushforwardAdjunction j).unit.app M
    have : Epi η := epi_unit_of_isClosedImmersion j M
    have : (kernel η).IsCoherent := instIsCoherentKernel η
    let S := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η)) inferInstance inferInstance
    have : Module.Finite R (Cohomology S.X₃ q) := hZ ((Scheme.Modules.pullback j).obj M) q
    have : Module.Finite R (Cohomology S.X₁ q) :=
      moduleFinite_cohomology_of_iterated_closedImmersion j U hcov hZ k (kernel η)
        (fun i a ha s ↦ smul_eq_zero_of_kernel_unit_closedImmersion j M (U i) a
          (fun b hb x ↦ hpow i (a * b) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb) x) s) q
    exact moduleFinite_cohomology_X₂ hS q

private lemma moduleFinite_cohomology_of_isZero_restrict
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [IsLocallyNoetherian Y] [CompactSpace Y]
    (W : Y.Opens)
    (hZ : ∀ (N : (Scheme.IdealSheafData.vanishingIdeal W.compl).subscheme.Modules) [N.IsCoherent]
      (q : ℕ), Module.Finite R (Cohomology
        ((pushforward (Scheme.IdealSheafData.vanishingIdeal W.compl).subschemeι).obj N) q))
    (G : Y.Modules) [G.IsCoherent] (hW : IsZero (G.restrict W.ι)) (q : ℕ) :
    Module.Finite R (Cohomology G q) := by
  let I := Scheme.IdealSheafData.vanishingIdeal W.compl
  let 𝒰 := Y.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : Y.affineOpens := ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange _⟩
  have hvan (i : 𝒰.I₀) : ∃ k : ℕ, ∀ a ∈ I.ideal (U i) ^ k, ∀ s : Γ(G, (U i).1), a • s = 0 := by
    have : IsNoetherianRing Γ(Y, (U i).1) := IsLocallyNoetherian.component_noetherian (U i)
    have : Module.Finite Γ(Y, (U i).1) Γ(G, (U i).1) :=
      G.finite_sections_of_isAffineOpen (U i).1 (U i).2
    obtain ⟨S_G, hSG⟩ := (inferInstance : Module.Finite Γ(Y, (U i).1) Γ(G, (U i).1)).fg_top
    have ha_pow (a : Γ(Y, (U i).1)) (ha : a ∈ I.ideal (U i)) (s : Γ(G, (U i).1)) :
        ∃ n : ℕ, a ^ n • s = 0 := by
      have hbaW : Y.basicOpen a ≤ W := by
        intro x hx; by_contra hxW
        obtain ⟨p, hpx⟩ : x ∈ Set.range (U i).2.fromSpec :=
          (U i).2.range_fromSpec.symm ▸ Y.basicOpen_le a hx
        have hp : p ∈ PrimeSpectrum.basicOpen a := by
          rw [← (U i).2.fromSpec_preimage_basicOpen a]
          change (U i).2.fromSpec p ∈ Y.basicOpen a; rwa [hpx]
        have hpW : p ∈ (U i).2.fromSpec ⁻¹' (W.compl : Set Y) := by
          change (U i).2.fromSpec p ∈ (W.compl : Set Y); rwa [hpx]
        exact hp ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ha p hpW)
      have hsubB : Subsingleton Γ(G, Y.basicOpen a) := by
        have hEqOpen : W.ι ''ᵁ (W.ι ⁻¹ᵁ Y.basicOpen a) = Y.basicOpen a := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
          exact inf_eq_right.mpr hbaW
        have h0id : (0 : G.restrict W.ι ⟶ G.restrict W.ι) = 𝟙 _ := hW.eq_of_src _ _
        have hsubW : Subsingleton Γ(G.restrict W.ι, W.ι ⁻¹ᵁ Y.basicOpen a) :=
          subsingleton_of_forall_eq 0 fun t ↦
            (congrArg (fun α : G.restrict W.ι ⟶ G.restrict W.ι ↦
              α.app (W.ι ⁻¹ᵁ Y.basicOpen a) t) h0id).symm
        exact @Equiv.subsingleton _ _
          (G.presheaf.mapIso (eqToIso hEqOpen).op).addCommGroupIsoToAddEquiv.toEquiv hsubW
      exact G.exists_pow_smul_eq_zero_of_isCompact (U i).2.isCompact a s (Subsingleton.elim _ 0)
    choose n_as hn_as using fun (a : Γ(Y, (U i).1)) (ha : a ∈ I.ideal (U i))
      (s : { s // s ∈ S_G }) ↦ ha_pow a ha s.1
    have hle_rad : I.ideal (U i) ≤ (Module.annihilator Γ(Y, (U i).1) Γ(G, (U i).1)).radical := by
      intro a ha
      refine ⟨Finset.univ.sup (n_as a ha), Module.mem_annihilator.mpr fun s ↦ ?_⟩
      have hle : (⊤ : Submodule Γ(Y, (U i).1) Γ(G, (U i).1)) ≤
          LinearMap.ker (LinearMap.lsmul Γ(Y, (U i).1) Γ(G, (U i).1)
            (a ^ Finset.univ.sup (n_as a ha))) := by
        rw [← hSG, Submodule.span_le]
        intro t ht
        change a ^ Finset.univ.sup (n_as a ha) • t = 0
        have hN := Finset.le_sup (f := n_as a ha) (Finset.mem_univ ⟨t, ht⟩)
        rw [← Nat.sub_add_cancel hN, pow_add, mul_smul, hn_as a ha ⟨t, ht⟩, smul_zero]
      exact hle Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)
    exact ⟨k, fun a ha s ↦ Module.mem_annihilator.mp (hk ha) s⟩
  choose k hk using hvan
  let K : ℕ := Finset.univ.sup k
  refine moduleFinite_cohomology_of_iterated_closedImmersion I.subschemeι U 𝒰.iSup_opensRange hZ K G
    (fun i a ha s ↦ hk i a ?_ s) q
  rw [I.ker_subschemeι] at ha
  exact Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) ha

end ClosedImmersionAnnihilation

section ProperCoherenceProof

private lemma isIso_restrict_unit_of_isIso_morphismRestrict
    {Y' Y : Scheme.{u}} (f : Y' ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (W : Y.Opens) [IsIso (f ∣_ W)] (M : Y.Modules) [M.IsQuasicoherent] :
    IsIso ((restrictFunctor W.ι).map ((pullbackPushforwardAdjunction f).unit.app M)) := by
  let η : M ⟶ (pushforward f).obj ((Scheme.Modules.pullback f).obj M) :=
    (pullbackPushforwardAdjunction f).unit.app M
  refine Hom.isIso_of_bijective_app ((restrictFunctor W.ι).map η)
    (fun V : W.toScheme.affineOpens ↦ V.2) (iSup_affineOpens_eq_top _) fun V ↦ ?_
  let U := W.ι ''ᵁ V.1
  have hU : IsAffineOpen U := V.2.image_of_isOpenImmersion W.ι
  have hfU : IsAffineOpen (f ⁻¹ᵁ U) :=
    image_morphismRestrict_preimage f W V.1 ▸
      (V.2.preimage (f ∣_ W)).image_of_isOpenImmersion (f ⁻¹ᵁ W).ι
  have hRingIso : IsIso (f.app U) := by
    have : IsIso (f.app U ≫
        Y'.presheaf.map (eqToHom (image_morphismRestrict_preimage f W V.1)).op) :=
      morphismRestrict_app f W V.1 ▸ inferInstanceAs (IsIso ((f ∣_ W).app V.1))
    exact IsIso.of_isIso_comp_right (f.app U)
      (Y'.presheaf.map (eqToHom (image_morphismRestrict_preimage f W V.1)).op)
  let : Algebra Γ(Y, U) Γ(Y', f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have hbij := (ConcreteCategory.isIso_iff_bijective (f.app U)).mp hRingIso
  have hb := TensorProduct.mk_one_bijective_of_ker_le_annihilator (M := Γ(M, U)) hbij.2 fun a ha ↦
    by
      rw [RingHom.mem_ker] at ha
      rw [hbij.1 (ha.trans (map_zero _).symm)]
      exact Submodule.zero_mem _
  let e := f.pullbackSectionsEquiv M hU hfU
  have key : e.symm ∘ f.pullbackSections M U = TensorProduct.mk Γ(Y, U) Γ(Y', f ⁻¹ᵁ U) Γ(M, U) 1 :=
    funext (f.pullbackSectionsEquiv_symm_pullbackSections M hU hfU)
  have hp : Function.Bijective (f.pullbackSections M U) :=
    (e.symm.bijective.of_comp_iff' _).mp (key ▸ hb)
  rwa [show ⇑(f.pullbackSections M U) = _ from funext (f.pullbackSections_apply M U)] at hp

/-- **Cohomology finiteness for proper morphisms over Noetherian rings**: for a proper morphism
`X ↘ Spec R` over a Noetherian ring `R` and any coherent `𝒪_X`-module `M`, the sheaf cohomology
`H^q(X, M)` is a finitely generated `R`-module in every degree `q : ℕ`. -/
theorem grauert_finCohom_proper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsNoetherian X := ⟨⟩
  let P (Z : Closeds X) : Prop :=
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of R))] [IsReduced Y] (i : Y ⟶ X) [IsClosedImmersion i],
      i ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of R)) → Set.range i ⊆ (Z : Set X) →
      ∀ (N : Y.Modules) [N.IsCoherent] (k : ℕ), Module.Finite R (Cohomology N k)
  have hAll : ∀ Z : Closeds X, P Z := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | ind Z ih =>
      intro Y _ _ i _ hi_over hi_sub N _ q
      by_cases hi_eq : Set.range i = (Z : Set X)
      · have : IsProper (Y ↘ Spec (.of R)) := by rw [← hi_over]; infer_instance
        have : IsLocallyNoetherian Y :=
          LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of R))
        have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of R))
        have hFinF (F : Closeds Y) (hFlt : F < ⊤) :
            ∀ (G : (Scheme.IdealSheafData.vanishingIdeal F).subscheme.Modules) [G.IsCoherent]
              (k : ℕ), Module.Finite R (Cohomology
                ((pushforward (Scheme.IdealSheafData.vanishingIdeal F).subschemeι).obj G) k) := by
          let IF := Scheme.IdealSheafData.vanishingIdeal F
          let ZF : Closeds X := ⟨i '' (F : Set Y), i.isClosedEmbedding.isClosedMap _ F.isClosed⟩
          have hlt : ZF < Z := lt_of_le_of_ne
            (by rintro _ ⟨y, _, rfl⟩; exact hi_sub ⟨y, rfl⟩) fun hEq ↦ hFlt.ne <|
              top_unique fun y _ ↦ by
                have hy : i y ∈ (ZF : Set X) := hEq.symm ▸ hi_eq ▸ ⟨y, rfl⟩
                obtain ⟨y', hy'F, hy'eq⟩ := hy
                exact i.isClosedEmbedding.injective hy'eq ▸ hy'F
          let : IF.subscheme.Over (Spec (.of R)) := ⟨IF.subschemeι ≫ (Y ↘ Spec (.of R))⟩
          have : IF.subschemeι.IsOver (Spec (.of R)) := ⟨rfl⟩
          intro G _ k
          refine (IF.subschemeι.moduleFinite_cohomology_pushforward_iff R G k).mpr <|
            ih ZF hlt IF.subscheme (IF.subschemeι ≫ i) (by rw [Category.assoc, hi_over]; rfl)
              ?_ G k
          rintro _ ⟨w, rfl⟩
          exact ⟨IF.subschemeι w, by
            have hw : IF.subschemeι w ∈ Set.range IF.subschemeι := ⟨w, rfl⟩
            rwa [IF.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw, rfl⟩
        by_cases hIrr : IrreducibleSpace Y
        · have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
          obtain ⟨Y', Y'over, Y'proj, f, W, hf_over, hW_ne, hW_iso, hf_proj⟩ :=
            exists_chow_dominating_projective (R := R) (X := Y)
          let : Y'.Over (Spec (.of R)) := Y'over
          have : Y'.IsProjectiveOver R := Y'proj
          have : IsIso (f ∣_ W) := hW_iso
          have : IsProper (f ≫ (Y ↘ Spec (.of R))) := by rw [hf_over]; infer_instance
          have : IsProper f := IsProper.of_comp f (Y ↘ Spec (.of R))
          have : IsLocallyNoetherian Y' :=
            LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of R))
          have hW_lt : W.compl < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
            obtain ⟨y, hy⟩ := hW_ne
            exact (show y ∈ (W.compl : Set Y) from htop ▸ Set.mem_univ y) hy
          have hFinZeroW (G : Y.Modules) [G.IsCoherent] (hG : IsZero (G.restrict W.ι)) (k : ℕ) :
              Module.Finite R (Cohomology G k) :=
            moduleFinite_cohomology_of_isZero_restrict W (hFinF W.compl hW_lt) G hG k
          let N' := (Scheme.Modules.pullback f).obj N
          have : N'.IsCoherent := instIsCoherentPullbackObj f N
          have hN'_fin (k : ℕ) : Module.Finite R (Cohomology N' k) :=
            grauert_finCohom_projOver (R := R) N' k
          have hR_fin (r p : ℕ) (hr : 1 ≤ r) :
              Module.Finite R (Cohomology ((f.higherDirectImage r).obj N') p) := by
            obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
            have : ((f.higherDirectImage (r' + 1)).obj N').IsCoherent :=
              isCoherent_higherDirectImage_of_forall_affineOpen_isProjective f hf_proj N' (r' + 1)
            refine hFinZeroW _ ?_ p
            have : (N'.restrict (f ⁻¹ᵁ W).ι).IsQuasicoherent :=
              isQuasicoherent_restrictFunctor (f ⁻¹ᵁ W).ι N'
            exact IsZero.of_iso ((f ∣_ W).isZero_higherDirectImage_succ_of_isAffineHom _ r')
              ((f.higherDirectImageRestrictIso W (r' + 1)).app N')
          have hPushFin (k : ℕ) : Module.Finite R (Cohomology ((pushforward f).obj N') k) :=
            moduleFinite_cohomology_pushforward_of_higherDirectImage f hf_over N' k
              (fun m _ ↦ hN'_fin m) (fun r p hr _ ↦ hR_fin r p hr)
          have : ((f.higherDirectImage 0).obj N').IsCoherent :=
            isCoherent_higherDirectImage_of_forall_affineOpen_isProjective f hf_proj N' 0
          have : ((pushforward f).obj N').IsCoherent :=
            IsCoherent.of_iso ((f.higherDirectImageZeroIso).app N')
          let η : N ⟶ (pushforward f).obj N' := (pullbackPushforwardAdjunction f).unit.app N
          have : IsIso ((restrictFunctor W.ι).map η) :=
            isIso_restrict_unit_of_isIso_morphismRestrict f W N
          have hKerZero : IsZero ((kernel η).restrict W.ι) :=
            IsZero.of_iso ((Preadditive.mono_iff_isZero_kernel _).mp inferInstance)
              (PreservesKernel.iso (restrictFunctor W.ι) η)
          have hCokZero : IsZero ((cokernel η).restrict W.ι) :=
            IsZero.of_iso ((Preadditive.epi_iff_isZero_cokernel _).mp inferInstance)
              (PreservesCokernel.iso (restrictFunctor W.ι) η)
          have : (kernel η).IsCoherent := instIsCoherentKernel η
          have : (cokernel η).IsCoherent := instIsCoherentCokernel η
          exact moduleFinite_cohomology_of_morphism η
            (fun k ↦ hFinZeroW (kernel η) hKerZero k) (fun k ↦ hFinZeroW (cokernel η) hCokZero k)
            hPushFin q
        · by_cases hEmpty : IsEmpty Y
          · have hZ0 : IsZero N := isZero_of_forall_affineCover_subsingleton N
              (Empty.elim : Empty → Y.Opens) (fun e ↦ e.elim) (top_unique fun y _ ↦ isEmptyElim y)
              (fun e ↦ e.elim)
            have : Subsingleton (Cohomology N q) :=
              AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor Y q).map_isZero hZ0)
            exact Module.Finite.of_finite
          · have : Nonempty Y := not_isEmpty_iff.mp hEmpty
            have hNotPre : ¬ IsPreirreducible (Set.univ : Set Y) := fun h ↦
              hIrr { toPreirreducibleSpace := ⟨h⟩, toNonempty := inferInstance }
            rw [isPreirreducible_iff_isClosed_union_isClosed] at hNotPre
            push Not at hNotPre
            obtain ⟨S₁, S₂, hS₁c, hS₂c, hcov, hS₁ne, hS₂ne⟩ := hNotPre
            let F₁ : Closeds Y := ⟨S₁, hS₁c⟩; let F₂ : Closeds Y := ⟨S₂, hS₂c⟩
            have hF₁lt : F₁ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
              hS₁ne fun x _ ↦ by have hx : x ∈ (⊤ : Closeds Y) := trivial; rwa [← h] at hx
            have hF₂lt : F₂ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
              hS₂ne fun x _ ↦ by have hx : x ∈ (⊤ : Closeds Y) := trivial; rwa [← h] at hx
            have hFsup : F₁ ⊔ F₂ = ⊤ := top_unique fun y _ ↦ hcov (Set.mem_univ y)
            let I₁ := Scheme.IdealSheafData.vanishingIdeal F₁
            let I₂ := Scheme.IdealSheafData.vanishingIdeal F₂
            have : IsLocallyNoetherian I₁.subscheme :=
              LocallyOfFiniteType.isLocallyNoetherian I₁.subschemeι
            let η₁ : N ⟶ (pushforward I₁.subschemeι).obj
                ((Scheme.Modules.pullback I₁.subschemeι).obj N) :=
              (pullbackPushforwardAdjunction I₁.subschemeι).unit.app N
            have : Epi η₁ := epi_unit_of_isClosedImmersion I₁.subschemeι N
            have : ((Scheme.Modules.pullback I₁.subschemeι).obj N).IsCoherent :=
              instIsCoherentPullbackObj I₁.subschemeι N
            have : (kernel η₁).IsCoherent := instIsCoherentKernel η₁
            let S := ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)
            have hS : S.ShortExact := ShortComplex.ShortExact.mk'
              (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η₁)) inferInstance inferInstance
            have : Module.Finite R (Cohomology S.X₃ q) :=
              hFinF F₁ hF₁lt ((Scheme.Modules.pullback I₁.subschemeι).obj N) q
            let 𝒰 := Y.affineCover.finiteSubcover
            let U (l : 𝒰.I₀) : Y.affineOpens := ⟨(𝒰.f l).opensRange, isAffineOpen_opensRange _⟩
            have hK₁_ann (l : 𝒰.I₀) (a : Γ(Y, (U l).1))
                (ha : a ∈ I₂.subschemeι.ker.ideal (U l) ^ 1) (s : Γ(kernel η₁, (U l).1)) :
                a • s = 0 := by
              rw [pow_one, I₂.ker_subschemeι] at ha
              refine smul_eq_zero_of_kernel_unit_closedImmersion I₁.subschemeι N (U l) a
                (fun b hb x ↦ ?_) s
              rw [I₁.ker_subschemeι] at hb
              have hab : a * b ∈ (I₁ ⊓ I₂).ideal (U l) :=
                ⟨Ideal.mul_mem_left _ a hb, Ideal.mul_mem_right b _ ha⟩
              rw [← Scheme.IdealSheafData.vanishingIdeal_sup, hFsup,
                Scheme.IdealSheafData.vanishingIdeal_top, Y.nilradical_eq_bot] at hab
              change a * b ∈ (⊥ : Ideal Γ(Y, (U l).1)) at hab
              rw [Ideal.mem_bot.mp hab, zero_smul]
            have : Module.Finite R (Cohomology S.X₁ q) :=
              moduleFinite_cohomology_of_iterated_closedImmersion I₂.subschemeι U 𝒰.iSup_opensRange
                (hFinF F₂ hF₂lt) 1 (kernel η₁) hK₁_ann q
            exact moduleFinite_cohomology_X₂ hS q
      · exact ih ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩
          (lt_of_le_of_ne hi_sub (fun h ↦ hi_eq (congrArg SetLike.coe h)))
          Y i hi_over le_rfl N q
  let I_nil := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds X)
  let : I_nil.subscheme.Over (Spec (.of R)) := ⟨I_nil.subschemeι ≫ (X ↘ Spec (.of R))⟩
  have : I_nil.subschemeι.IsOver (Spec (.of R)) := ⟨rfl⟩
  let 𝒰 := X.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : X.affineOpens := ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange _⟩
  choose k hk using fun i : 𝒰.I₀ ↦
    have : IsNoetherianRing Γ(X, (U i).1) := IsLocallyNoetherian.component_noetherian (U i)
    IsNoetherianRing.isNilpotent_nilradical Γ(X, (U i).1)
  refine moduleFinite_cohomology_of_iterated_closedImmersion I_nil.subschemeι U 𝒰.iSup_opensRange
    (fun N _ r ↦ (I_nil.subschemeι.moduleFinite_cohomology_pushforward_iff R N r).mpr
      (hAll ⊤ I_nil.subscheme I_nil.subschemeι rfl (Set.subset_univ _) N r))
    (Finset.univ.sup k) M (fun i a ha s ↦ ?_) q
  rw [I_nil.ker_subschemeι] at ha
  dsimp only [I_nil] at ha
  rw [Scheme.IdealSheafData.vanishingIdeal_top] at ha
  have hbot : X.nilradical.ideal (U i) ^ Finset.univ.sup k = ⊥ :=
    le_bot_iff.mp <| (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i))).trans <| by
      change nilradical Γ(X, (U i).1) ^ k i ≤ ⊥; exact (hk i).le
  rw [hbot, Ideal.mem_bot] at ha
  rw [ha, zero_smul]

end ProperCoherenceProof

end AlgebraicGeometry
