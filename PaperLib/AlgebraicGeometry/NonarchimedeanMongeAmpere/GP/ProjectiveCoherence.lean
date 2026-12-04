module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Serre's Theorem A and Cartan–Serre Coherence for Projective Schemes

This module establishes the projective cohomology finiteness and higher-direct-image coherence
results needed for Grothendieck's proper coherence theorem and Snapper–Kleiman intersection theory:

1. **Serre's Theorem A** (`exists_epi_finPowerSheaf_twistingSheaf_neg`): on
   `ℙ^n_R = Proj (Sym_R (Fin (n + 1) → R))` over any commutative ring `R`, every
   quasi-coherent finite-type `𝒪_P`-module `M` admits an epimorphism from a finite direct sum
   of negative twisting sheaves `𝒪_P(-m)`.
2. **Cartan–Serre Cohomology Finiteness** (`moduleFinite_cohomology_of_isProjectiveOver`): for
   every projective scheme `X` over a Noetherian ring `R` and every coherent `𝒪_X`-module `M`,
   each cohomology group `H^q(X, M)` is a finitely generated `R`-module.
3. **Base Change and Projective Higher Direct Image Coherence**
   (`isProjectiveOver_pullback_of_isProjectiveOver`,
   `isCoherent_higherDirectImage_of_forall_isAffineOpen_moduleFinite`,
   `isCoherent_higherDirectImage_of_isProjectiveOver`): projectivity is stable under affine base
   change, and higher direct images `R^q f_* M` of coherent sheaves along morphisms from
   projective `R`-schemes to separated locally Noetherian `R`-schemes are coherent.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyδBaseLinear coe_cohomologyMapBaseLinear
    coe_cohomologyδBaseLinear exact_cohomologyMap_cohomologyMap exact_cohomologyδ_cohomologyMap
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear)
open scoped ZeroObject TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### Section 1 — Noetherian Exact-Sequence Finiteness and Iterated Biproducts -/

section NoetherianExact

/-- Over a Noetherian ring `R`, in an exact sequence `A → B → C` of `R`-modules with `A` and `C`
finitely generated, the middle module `B` is finitely generated. -/
public theorem moduleFinite_of_exact_noetherian {R A B C : Type u} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hker : LinearMap.ker g = LinearMap.range f := hex.linearMap_ker_eq
  have _ : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have _ : Module.Finite R (LinearMap.ker g) := hker ▸ inferInstance
  have _ : _root_.IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  have _ : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (_root_.IsNoetherian.noetherian (LinearMap.range g))
  have _ : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Over a Noetherian ring `R`, in a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `𝒪_X`-modules,
finiteness of `H^q(X, X₁)` and `H^q(X, X₃)` implies finiteness of `H^q(X, X₂)`. -/
public theorem moduleFinite_cohomology_X₂_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ)
    [Module.Finite R (Cohomology S.X₁ q)]
    [Module.Finite R (Cohomology S.X₃ q)] :
    Module.Finite R (Cohomology S.X₂ q) := by
  have hex : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear R X S.f q)
      (Scheme.Modules.cohomologyMapBaseLinear R X S.g q) := by
    rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyMap hS q
  exact moduleFinite_of_exact_noetherian hex

/-- Over a Noetherian ring `R`, in a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `𝒪_X`-modules,
finiteness of `H^q(X, X₂)` and `H^{q+1}(X, X₁)` implies finiteness of `H^q(X, X₃)`. -/
public theorem moduleFinite_cohomology_X₃_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ)
    [Module.Finite R (Cohomology S.X₂ q)]
    [Module.Finite R (Cohomology S.X₁ (q + 1))] :
    Module.Finite R (Cohomology S.X₃ q) :=
  moduleFinite_of_exact_noetherian
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS q)

/-- Over a Noetherian ring `R`, in a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `𝒪_X`-modules,
finiteness of `H^q(X, X₃)` and `H^{q+1}(X, X₂)` implies finiteness of `H^{q+1}(X, X₁)`. -/
public theorem moduleFinite_cohomology_X₁_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ)
    [Module.Finite R (Cohomology S.X₃ q)]
    [Module.Finite R (Cohomology S.X₂ (q + 1))] :
    Module.Finite R (Cohomology S.X₁ (q + 1)) := by
  have hex : Function.Exact (cohomologyδBaseLinear R X hS q (q + 1) rfl)
      (Scheme.Modules.cohomologyMapBaseLinear R X S.f (q + 1)) := by
    rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl
  exact moduleFinite_of_exact_noetherian hex

/-- Iterated binary biproduct `F^{⊕ r}` of an `𝒪_X`-module `F`. -/
public noncomputable def finPowerSheaf {X : Scheme.{u}} (F : X.Modules) : ℕ → X.Modules
  | 0 => 0
  | r + 1 => F ⊞ finPowerSheaf F r

@[simp]
public lemma finPowerSheaf_zero {X : Scheme.{u}} (F : X.Modules) :
    finPowerSheaf F 0 = 0 := by
  rfl

@[simp]
public lemma finPowerSheaf_succ {X : Scheme.{u}} (F : X.Modules) (r : ℕ) :
    finPowerSheaf F (r + 1) = (F ⊞ finPowerSheaf F r) := by
  rfl

private lemma isQuasicoherent_finPowerSheaf {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] : ∀ r : ℕ, (finPowerSheaf F r).IsQuasicoherent
  | 0 => inferInstanceAs (0 : X.Modules).IsQuasicoherent
  | r + 1 => by
    have _ := isQuasicoherent_finPowerSheaf F r
    exact inferInstanceAs (F ⊞ finPowerSheaf F r).IsQuasicoherent

/-- An iterated finite biproduct `F^{⊕ r}` of a coherent `𝒪_X`-module `F` is coherent. -/
public lemma isCoherent_finPowerSheaf {X : Scheme.{u}} (F : X.Modules) [F.IsCoherent] :
    ∀ r : ℕ, (finPowerSheaf F r).IsCoherent
  | 0 => Scheme.Modules.instIsCoherentZero X
  | r + 1 => by
    have _ := isCoherent_finPowerSheaf F r
    exact Scheme.Modules.instIsCoherentBiprod F (finPowerSheaf F r)

/-- Canonical split short exact sequence `0 ⟶ A ⟶ A ⊞ B ⟶ B ⟶ 0`. -/
public lemma biprod_shortExact {X : Scheme.{u}} (A B : X.Modules) :
    (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B)
      biprod.inl_snd).ShortExact := by
  have hker : IsLimit (KernelFork.ofι (biprod.inl : A ⟶ A ⊞ B) biprod.inl_snd) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ k ≫ biprod.fst)
      (fun k hk ↦ by
        apply biprod.hom_ext
        · simp [Category.assoc]
        · simpa [Category.assoc] using hk.symm)
      (fun k hk m hm ↦ by
        have := congrArg (· ≫ biprod.fst) hm
        simpa [Category.assoc] using this)
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ hker)

/-- Morphism `F^{⊕ r} ⟶ M` assembled from a family `φ : Fin r → (F ⟶ M)`. -/
private noncomputable def finPowerDesc {X : Scheme.{u}} {F M : X.Modules} :
    ∀ {r : ℕ}, (Fin r → (F ⟶ M)) → (finPowerSheaf F r ⟶ M)
  | 0, _ => 0
  | _ + 1, φ => biprod.desc (φ 0) (finPowerDesc (fun i ↦ φ i.succ))

/-- Canonical `k`-th inclusion `F ⟶ F^{⊕ r}`. -/
private noncomputable def finPowerInl {X : Scheme.{u}} (F : X.Modules) :
    ∀ {r : ℕ}, Fin r → (F ⟶ finPowerSheaf F r)
  | 0, k => Fin.elim0 k
  | _ + 1, k => Fin.cases biprod.inl (fun i ↦ finPowerInl F i ≫ biprod.inr) k

private lemma finPowerInl_comp_finPowerDesc {X : Scheme.{u}} {F M : X.Modules} :
    ∀ {r : ℕ} (φ : Fin r → (F ⟶ M)) (k : Fin r),
      finPowerInl F k ≫ finPowerDesc φ = φ k
  | 0, _, k => Fin.elim0 k
  | _ + 1, φ, k => by
    induction k using Fin.cases with
    | zero =>
      change biprod.inl ≫ biprod.desc (φ 0) (finPowerDesc (fun i ↦ φ i.succ)) = φ 0
      exact biprod.inl_desc _ _
    | succ i =>
      change (finPowerInl F i ≫ biprod.inr) ≫
        biprod.desc (φ 0) (finPowerDesc (fun j ↦ φ j.succ)) = φ i.succ
      rw [Category.assoc, biprod.inr_desc]
      exact finPowerInl_comp_finPowerDesc (fun j ↦ φ j.succ) i

private lemma moduleFinite_cohomology_finPowerSheaf {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (F : X.Modules) (q : ℕ)
    [Module.Finite R (Cohomology F q)] :
    ∀ r : ℕ, Module.Finite R (Cohomology (finPowerSheaf F r) q)
  | 0 => by
    have _ : Subsingleton (Cohomology (0 : X.Modules) q) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((cohomologyFunctor X q).map_isZero (isZero_zero X.Modules))
    change Module.Finite R (Cohomology (0 : X.Modules) q)
    exact Module.Finite.of_finite
  | r + 1 => by
    have _ := moduleFinite_cohomology_finPowerSheaf (R := R) F q r
    exact moduleFinite_cohomology_X₂_noetherian (R := R)
      (biprod_shortExact F (finPowerSheaf F r)) q

end NoetherianExact

/-! ### Section 2 — Serre's Theorem A on Projective Space -/

section SerreTheoremA

/-- Standard free `R`-module of rank `n + 1` defining `ℙ^n_R`. -/
public abbrev projMod (R : Type u) (n : ℕ) : Type u := Fin (n + 1) → R

/-- Homogeneous grading of `Sym_R (Fin (n + 1) → R)`. -/
public noncomputable abbrev projGrading (R : Type u) [CommRing R] (n : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (projMod R n)

/-- Projective `n`-space `Proj (Sym_R (Fin (n + 1) → R))` over `R`. -/
public noncomputable abbrev projSpace (R : Type u) [CommRing R] (n : ℕ) : Scheme.{u} :=
  Proj (projGrading R n)

variable {R : Type u} [CommRing R] (n : ℕ)

/-- The `j`-th homogeneous coordinate of `projSpace R n`. -/
public noncomputable def projCoord (j : Fin (n + 1)) :
    SymmetricAlgebra R (projMod R n) :=
  _root_.SymmetricAlgebra.ι R (projMod R n) (Pi.single j 1)

public lemma projCoord_def (j : Fin (n + 1)) :
    projCoord (R := R) n j = _root_.SymmetricAlgebra.ι R (projMod R n) (Pi.single j 1) := by
  rfl

/-- Each homogeneous coordinate `projCoord n j` has degree `1`. -/
public lemma projCoord_mem (j : Fin (n + 1)) :
    projCoord (R := R) n j ∈ projGrading R n 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (projMod R n) _

/-- The standard affine chart `D₊(x_j)` of `projSpace R n`. -/
public noncomputable def projChart (j : Fin (n + 1)) : (projSpace R n).Opens :=
  Proj.basicOpen (projGrading R n) (projCoord (R := R) n j)

public lemma projChart_def (j : Fin (n + 1)) :
    projChart (R := R) n j = Proj.basicOpen (projGrading R n) (projCoord (R := R) n j) := by
  rfl

/-- Each standard chart `projChart n j` is affine. -/
public lemma isAffineOpen_projChart (j : Fin (n + 1)) :
    IsAffineOpen (projChart (R := R) n j) :=
  Proj.isAffineOpen_basicOpen (projGrading R n) (projCoord (R := R) n j)
    (projCoord_mem (R := R) n j) one_pos

/-- The standard affine charts cover `projSpace R n`. -/
public lemma iSup_projChart_eq_top :
    ⨆ j : Fin (n + 1), projChart (R := R) n j = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (projMod R n)
    (fun j : Fin (n + 1) ↦ (Pi.single j 1 : projMod R n))
    (by
      have h : (fun j : Fin (n + 1) ↦ (Pi.single j 1 : projMod R n)) =
          ⇑(Pi.basisFun R (Fin (n + 1))) := by
        ext j k
        simp [Pi.basisFun_apply]
      rw [h]
      exact (Pi.basisFun R (Fin (n + 1))).span_eq)

/-- On the affine chart `U l = D₊(x_l)`, the regular function `x_j / x_l`. -/
private noncomputable def projRatio (l j : Fin (n + 1)) :
    Γ(projSpace R n, projChart (R := R) n l) :=
  Proj.awayToSection (projGrading R n) (projCoord (R := R) n l)
    (HomogeneousLocalization.Away.mk (projGrading R n) (projCoord_mem (R := R) n l) 1
      (projCoord (R := R) n j) (by simpa only [one_smul] using projCoord_mem (R := R) n j))

private lemma val_projRatio_apply (l j : Fin (n + 1)) (y : projChart (R := R) n l) :
    ((projRatio (R := R) n l j).1 y).val =
      Localization.mk (projCoord (R := R) n j)
        ⟨projCoord (R := R) n l ^ 1, fun h ↦ y.2 (y.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
  Proj.val_awayToSection_mk_apply (projCoord_mem (R := R) n l) 1
    (projCoord (R := R) n j) (by simpa only [one_smul] using projCoord_mem (R := R) n j) y

private lemma basicOpen_projRatio (l j : Fin (n + 1)) :
    (projSpace R n).basicOpen (projRatio (R := R) n l j) =
      projChart (R := R) n l ⊓ projChart (R := R) n j := by
  have h1 := Proj.basicOpen_awayToSection_mk (𝒜 := projGrading R n)
    (projCoord_mem (R := R) n l) 1 (projCoord (R := R) n j)
    (by simpa only [one_smul] using projCoord_mem (R := R) n j)
  exact h1.trans (Proj.basicOpen_mul (projGrading R n) _ _)

private lemma projRatio_self (j : Fin (n + 1)) :
    projRatio (R := R) n j j = 1 := by
  refine Subtype.ext (funext fun y ↦ HomogeneousLocalization.val_injective _ ?_)
  let y' : Proj.basicOpen (projGrading R n) (projCoord (R := R) n j) := y
  let := y'.1.isPrime
  have hv : ((projRatio (R := R) n j j).1 y').val =
      Localization.mk (projCoord (R := R) n j)
        ⟨projCoord (R := R) n j ^ 1, fun h ↦ y'.2 (y'.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
    val_projRatio_apply (R := R) n j j y'
  refine hv.trans ?_
  simp only [pow_one]
  exact (Localization.mk_self
    (⟨projCoord (R := R) n j, y'.2⟩ : y'.1.asHomogeneousIdeal.toIdeal.primeCompl)).trans
    HomogeneousLocalization.val_one.symm

private lemma projRatio_mul_on_overlap (l l' j : Fin (n + 1))
    {V : (projSpace R n).Opens} (hVl : V ≤ projChart (R := R) n l)
    (hVl' : V ≤ projChart (R := R) n l') :
    (projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l l') *
      (projSpace R n).presheaf.map (homOfLE hVl').op (projRatio (R := R) n l' j) =
      (projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l j) := by
  refine Subtype.ext (funext fun y ↦ HomogeneousLocalization.val_injective _ ?_)
  let yl : projChart (R := R) n l := ⟨y.1, hVl y.2⟩
  let yl' : projChart (R := R) n l' := ⟨y.1, hVl' y.2⟩
  have h1 : (((projRatio (R := R) n l l').1 yl).val) =
      Localization.mk (projCoord (R := R) n l')
        ⟨projCoord (R := R) n l ^ 1, fun h ↦ yl.2 (yl.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
    val_projRatio_apply (R := R) n l l' yl
  have h2 : (((projRatio (R := R) n l' j).1 yl').val) =
      Localization.mk (projCoord (R := R) n j)
        ⟨projCoord (R := R) n l' ^ 1, fun h ↦ yl'.2 (yl'.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
    val_projRatio_apply (R := R) n l' j yl'
  have h3 : (((projRatio (R := R) n l j).1 yl).val) =
      Localization.mk (projCoord (R := R) n j)
        ⟨projCoord (R := R) n l ^ 1, fun h ↦ yl.2 (yl.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
    val_projRatio_apply (R := R) n l j yl
  have hmul : (((projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l l') *
      (projSpace R n).presheaf.map (homOfLE hVl').op (projRatio (R := R) n l' j)).1 y).val =
      ((projRatio (R := R) n l l').1 yl).val * ((projRatio (R := R) n l' j).1 yl').val :=
    HomogeneousLocalization.val_mul _ _
  have hrhs : (((projSpace R n).presheaf.map (homOfLE hVl).op
      (projRatio (R := R) n l j)).1 y).val = ((projRatio (R := R) n l j).1 yl).val := rfl
  rw [hmul, hrhs, h1, h2, h3, Localization.mk_mul]
  let := y.1.isPrime
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (projCoord (R := R) n l ^ 1) * (projCoord (R := R) n l' * projCoord (R := R) n j) =
    (projCoord (R := R) n l ^ 1 * projCoord (R := R) n l' ^ 1) * projCoord (R := R) n j
  simp only [pow_one]
  ring

/-- Transition identity for the standard negative-twist chart generators on `V ≤ U l ⊓ U l'`:
`x_l^{-m} = (x_{l'} / x_l)^m • x_{l'}^{-m}`. -/
private lemma chartGenerator_neg_transition (m : ℕ) (l l' : Fin (n + 1))
    {V : (projSpace R n).Opens} (hVl : V ≤ projChart (R := R) n l)
    (hVl' : V ≤ projChart (R := R) n l') :
    Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n l) (projCoord_mem (R := R) n l) V hVl =
      ((projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l l') ^ m) •
        Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
          (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl' := by
  apply Proj.twistingSheaf.ext
  intro y
  let yV : V := y
  let yl : projChart (R := R) n l := ⟨yV.1, hVl yV.2⟩
  let := yV.1.isPrime
  have hpow : ((((projSpace R n).presheaf.map (homOfLE hVl).op
      (projRatio (R := R) n l l') ^ m).1 yV).val) =
      Localization.mk (projCoord (R := R) n l' ^ m)
        ⟨projCoord (R := R) n l ^ m, fun h ↦
          hVl yV.2 (yV.1.isPrime.mem_of_pow_mem m h)⟩ := by
    have hv1 : (((projSpace R n).presheaf.map (homOfLE hVl).op
        (projRatio (R := R) n l l')).1 yV).val =
        Localization.mk (projCoord (R := R) n l')
          ⟨projCoord (R := R) n l ^ 1, fun h ↦ hVl yV.2 (yV.1.isPrime.mem_of_pow_mem 1 h)⟩ :=
      val_projRatio_apply (R := R) n l l' yl
    have hvpow : ((((projSpace R n).presheaf.map (homOfLE hVl).op
        (projRatio (R := R) n l l') ^ m).1 yV).val) =
        ((((projSpace R n).presheaf.map (homOfLE hVl).op
          (projRatio (R := R) n l l')).1 yV).val) ^ m := by
      have h1 : (((projSpace R n).presheaf.map (homOfLE hVl).op
          (projRatio (R := R) n l l') ^ m).1 yV) =
          (((projSpace R n).presheaf.map (homOfLE hVl).op
            (projRatio (R := R) n l l')).1 yV) ^ m := rfl
      rw [h1, HomogeneousLocalization.val_pow]
    rw [hvpow, hv1]
    clear hvpow
    induction m with
    | zero =>
      simp only [pow_zero]
      exact (Localization.mk_one (S := yV.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm
    | succ k ih =>
      rw [pow_succ, ih, Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      change projCoord (R := R) n l ^ (k + 1) *
          (projCoord (R := R) n l' ^ k * projCoord (R := R) n l') =
        (projCoord (R := R) n l ^ k * projCoord (R := R) n l ^ 1) *
          projCoord (R := R) n l' ^ (k + 1)
      simp only [pow_succ]
      ring
  have hg1 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := projGrading R n) (-(m : ℤ))
    (projCoord (R := R) n l) (projCoord_mem (R := R) n l) V hVl yV
  have hg2 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := projGrading R n) (-(m : ℤ))
    (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl' yV
  have hsmul : ((((projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l l') ^ m) •
      Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl').1 yV) =
      ((((projSpace R n).presheaf.map (homOfLE hVl).op
        (projRatio (R := R) n l l') ^ m).1 yV).val) *
      (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl').1 yV := rfl
  change (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n l) (projCoord_mem (R := R) n l) V hVl).1 yV = _
  rw [hsmul, hg1, hg2, hpow, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have h1 : (-(m : ℤ)).toNat = 0 := by omega
  have h2 : (-(-(m : ℤ))).toNat = m := by omega
  change (projCoord (R := R) n l ^ m * projCoord (R := R) n l' ^ (-(-(m : ℤ))).toNat) *
      projCoord (R := R) n l ^ (-(m : ℤ)).toNat =
    projCoord (R := R) n l ^ (-(-(m : ℤ))).toNat *
      (projCoord (R := R) n l' ^ m * projCoord (R := R) n l' ^ (-(m : ℤ)).toNat)
  rw [h1, h2]
  simp only [pow_zero, mul_one]

private lemma chartCoord_neg_transition (m : ℕ) (l l' : Fin (n + 1))
    {V : (projSpace R n).Opens} (hVl : V ≤ projChart (R := R) n l)
    (hVl' : V ≤ projChart (R := R) n l')
    (a : Γ(Proj.twistingSheaf (projGrading R n) (-(m : ℤ)), V)) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl').symm a =
      (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n l) (projCoord_mem (R := R) n l) V hVl).symm a *
      ((projSpace R n).presheaf.map (homOfLE hVl).op (projRatio (R := R) n l l') ^ m) := by
  dsimp only [projChart] at hVl hVl'
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
    (projCoord (R := R) n l') (projCoord_mem (R := R) n l') V hVl').injective
  rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul,
    ← chartGenerator_neg_transition (R := R) n m l l' hVl hVl',
    ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.apply_symm_apply]

private lemma chartCoord_res (m : ℕ) (k : Fin (n + 1))
    {V W : (projSpace R n).Opens} (hV : V ≤ projChart (R := R) n k) (hWV : W ≤ V)
    (a : Γ(Proj.twistingSheaf (projGrading R n) (-(m : ℤ)), V)) :
    (projSpace R n).presheaf.map (homOfLE hWV).op
      ((Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n k) (projCoord_mem (R := R) n k) V hV).symm a) =
    (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n k) (projCoord_mem (R := R) n k) W (hWV.trans hV)).symm
      ((Proj.twistingSheaf (projGrading R n) (-(m : ℤ))).presheaf.map (homOfLE hWV).op a) := by
  dsimp only [projChart] at hV
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
    (projCoord (R := R) n k) (projCoord_mem (R := R) n k) W (hWV.trans hV)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hnat := Proj.twistingSheaf.res_chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
    (projCoord (R := R) n k) (projCoord_mem (R := R) n k) V hV (homOfLE hWV)
    ((Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n k) (projCoord_mem (R := R) n k) V hV).symm a)
  rw [LinearEquiv.apply_symm_apply] at hnat
  exact hnat.symm

private lemma presheaf_map_comp {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
    (h1 : V ≤ U) (h2 : W ≤ V) (a : Γ(F, U)) :
    F.presheaf.map (homOfLE h2).op (F.presheaf.map (homOfLE h1).op a) =
      F.presheaf.map (homOfLE (h2.trans h1)).op a := by
  simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp]

private lemma ringPresheaf_map_comp {X : Scheme.{u}} {U V W : X.Opens}
    (h1 : V ≤ U) (h2 : W ≤ V) (r : Γ(X, U)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op r) =
      X.presheaf.map (homOfLE (h2.trans h1)).op r := by
  simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp]

private noncomputable def mkSheafModuleHom {X : Scheme.{u}} {F M : X.Modules}
    (app : ∀ U : X.Opens, Γ(F, U) → Γ(M, U))
    (map_zero : ∀ U, app U 0 = 0)
    (map_add : ∀ U a b, app U (a + b) = app U a + app U b)
    (map_smul : ∀ U (r : Γ(X, U)) a, app U (r • a) = r • app U a)
    (nat : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(F, U)),
      M.presheaf.map (homOfLE h).op (app U a) = app V (F.presheaf.map (homOfLE h).op a)) :
    F ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := app V.unop
          map_zero' := map_zero V.unop
          map_add' := map_add V.unop }
      naturality U V i := by
        ext a
        exact (nat i.unop.le a).symm }
    fun U r a ↦ map_smul U.unop r a⟩

private noncomputable def gluedTwistLocalVal {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (t : ∀ l, Γ(M, U l)) (V : X.Opens) (a : Γ(L, V)) (l : ι) : Γ(M, V ⊓ U l) :=
  ((e l (V ⊓ U l) inf_le_right).symm (L.presheaf.map (homOfLE inf_le_left).op a)) •
    M.presheaf.map (homOfLE inf_le_right).op (t l)

private lemma gluedTwistLocalVal_compat {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (g : ∀ l l', Γ(X, U l ⊓ U l'))
    (he_res : ∀ l {V W : X.Opens} (hV : V ≤ U l) (hWV : W ≤ V) (a : Γ(L, V)),
      X.presheaf.map (homOfLE hWV).op ((e l V hV).symm a) =
        (e l W (hWV.trans hV)).symm (L.presheaf.map (homOfLE hWV).op a))
    (he_trans : ∀ l l' {V : X.Opens} (hVl : V ≤ U l) (hVl' : V ≤ U l') (a : Γ(L, V)),
      (e l' V hVl').symm a =
        (e l V hVl).symm a * X.presheaf.map (homOfLE (le_inf hVl hVl')).op (g l l'))
    (t : ∀ l, Γ(M, U l))
    (hcompat : ∀ l l',
      M.presheaf.map (homOfLE (inf_le_left : U l ⊓ U l' ≤ U l)).op (t l) =
        g l l' • M.presheaf.map (homOfLE (inf_le_right : U l ⊓ U l' ≤ U l')).op (t l'))
    (V : X.Opens) (a : Γ(L, V)) (l l' : ι) :
    M.presheaf.map (homOfLE (inf_le_left : (V ⊓ U l) ⊓ (V ⊓ U l') ≤ V ⊓ U l)).op
      (gluedTwistLocalVal U e t V a l) =
    M.presheaf.map (homOfLE (inf_le_right : (V ⊓ U l) ⊓ (V ⊓ U l') ≤ V ⊓ U l')).op
      (gluedTwistLocalVal U e t V a l') := by
  have hWl : (V ⊓ U l) ⊓ (V ⊓ U l') ≤ U l := inf_le_left.trans inf_le_right
  have hWl' : (V ⊓ U l) ⊓ (V ⊓ U l') ≤ U l' := inf_le_right.trans inf_le_right
  have hWll' : (V ⊓ U l) ⊓ (V ⊓ U l') ≤ U l ⊓ U l' := le_inf hWl hWl'
  dsimp only [gluedTwistLocalVal]
  rw [M.map_smul, M.map_smul]
  have hcomp := congrArg (M.presheaf.map (homOfLE hWll').op) (hcompat l l')
  rw [M.map_smul, presheaf_map_comp, presheaf_map_comp] at hcomp
  rw [presheaf_map_comp, presheaf_map_comp, hcomp, smul_smul]
  refine congrArg (· • _) ?_
  rw [he_res l inf_le_right inf_le_left, he_res l' inf_le_right inf_le_right,
    presheaf_map_comp, presheaf_map_comp, he_trans l l' hWl hWl']

private lemma cover_inter_le {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤)
    (V : X.Opens) : V ≤ ⨆ l, V ⊓ U l := fun x hx ↦ by
  have hxtop : x ∈ (⨆ l, U l : X.Opens) := by rw [hcover]; trivial
  rw [Opens.mem_iSup] at hxtop ⊢
  obtain ⟨l, hxl⟩ := hxtop
  exact ⟨l, hx, hxl⟩

private noncomputable def gluedTwistSection {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤)
    (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (g : ∀ l l', Γ(X, U l ⊓ U l'))
    (he_res : ∀ l {V W : X.Opens} (hV : V ≤ U l) (hWV : W ≤ V) (a : Γ(L, V)),
      X.presheaf.map (homOfLE hWV).op ((e l V hV).symm a) =
        (e l W (hWV.trans hV)).symm (L.presheaf.map (homOfLE hWV).op a))
    (he_trans : ∀ l l' {V : X.Opens} (hVl : V ≤ U l) (hVl' : V ≤ U l') (a : Γ(L, V)),
      (e l' V hVl').symm a =
        (e l V hVl).symm a * X.presheaf.map (homOfLE (le_inf hVl hVl')).op (g l l'))
    (t : ∀ l, Γ(M, U l))
    (hcompat : ∀ l l',
      M.presheaf.map (homOfLE (inf_le_left : U l ⊓ U l' ≤ U l)).op (t l) =
        g l l' • M.presheaf.map (homOfLE (inf_le_right : U l ⊓ U l' ≤ U l')).op (t l'))
    (V : X.Opens) (a : Γ(L, V)) : Γ(M, V) :=
  (TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun l ↦ V ⊓ U l) V (fun _ ↦ homOfLE inf_le_left)
    (cover_inter_le U hcover V) (gluedTwistLocalVal U e t V a)
    (fun l l' ↦ gluedTwistLocalVal_compat U e g he_res he_trans t hcompat V a l l')).choose

private lemma gluedTwistSection_res {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤)
    (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (g : ∀ l l', Γ(X, U l ⊓ U l'))
    (he_res : ∀ l {V W : X.Opens} (hV : V ≤ U l) (hWV : W ≤ V) (a : Γ(L, V)),
      X.presheaf.map (homOfLE hWV).op ((e l V hV).symm a) =
        (e l W (hWV.trans hV)).symm (L.presheaf.map (homOfLE hWV).op a))
    (he_trans : ∀ l l' {V : X.Opens} (hVl : V ≤ U l) (hVl' : V ≤ U l') (a : Γ(L, V)),
      (e l' V hVl').symm a =
        (e l V hVl).symm a * X.presheaf.map (homOfLE (le_inf hVl hVl')).op (g l l'))
    (t : ∀ l, Γ(M, U l))
    (hcompat : ∀ l l',
      M.presheaf.map (homOfLE (inf_le_left : U l ⊓ U l' ≤ U l)).op (t l) =
        g l l' • M.presheaf.map (homOfLE (inf_le_right : U l ⊓ U l' ≤ U l')).op (t l'))
    (V : X.Opens) (a : Γ(L, V)) (l : ι) :
    M.presheaf.map (homOfLE (inf_le_left : V ⊓ U l ≤ V)).op
      (gluedTwistSection U hcover e g he_res he_trans t hcompat V a) =
      gluedTwistLocalVal U e t V a l :=
  (TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun l ↦ V ⊓ U l) V (fun _ ↦ homOfLE inf_le_left)
    (cover_inter_le U hcover V) (gluedTwistLocalVal U e t V a)
    (fun l l' ↦ gluedTwistLocalVal_compat U e g he_res he_trans t hcompat V a l l')).choose_spec.1 l

private lemma gluedTwistSection_eq {X : Scheme.{u}} {ι : Type*} (M : X.Modules)
    (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤) (V : X.Opens) (x y : Γ(M, V))
    (h : ∀ l, M.presheaf.map (homOfLE (inf_le_left : V ⊓ U l ≤ V)).op x =
      M.presheaf.map (homOfLE (inf_le_left : V ⊓ U l ≤ V)).op y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun l ↦ V ⊓ U l) V (fun _ ↦ homOfLE inf_le_left)
    (cover_inter_le U hcover V) x y h

private noncomputable def homOfGluedTwist {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤)
    (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (g : ∀ l l', Γ(X, U l ⊓ U l'))
    (he_res : ∀ l {V W : X.Opens} (hV : V ≤ U l) (hWV : W ≤ V) (a : Γ(L, V)),
      X.presheaf.map (homOfLE hWV).op ((e l V hV).symm a) =
        (e l W (hWV.trans hV)).symm (L.presheaf.map (homOfLE hWV).op a))
    (he_trans : ∀ l l' {V : X.Opens} (hVl : V ≤ U l) (hVl' : V ≤ U l') (a : Γ(L, V)),
      (e l' V hVl').symm a =
        (e l V hVl).symm a * X.presheaf.map (homOfLE (le_inf hVl hVl')).op (g l l'))
    (t : ∀ l, Γ(M, U l))
    (hcompat : ∀ l l',
      M.presheaf.map (homOfLE (inf_le_left : U l ⊓ U l' ≤ U l)).op (t l) =
        g l l' • M.presheaf.map (homOfLE (inf_le_right : U l ⊓ U l' ≤ U l')).op (t l')) :
    L ⟶ M :=
  mkSheafModuleHom (gluedTwistSection U hcover e g he_res he_trans t hcompat)
    (fun V ↦ gluedTwistSection_eq M U hcover V _ _ fun l ↦ by
      rw [gluedTwistSection_res, map_zero]
      simp [gluedTwistLocalVal])
    (fun V a b ↦ gluedTwistSection_eq M U hcover V _ _ fun l ↦ by
      rw [gluedTwistSection_res, map_add, gluedTwistSection_res, gluedTwistSection_res]
      simp [gluedTwistLocalVal, add_smul])
    (fun V r a ↦ gluedTwistSection_eq M U hcover V _ _ fun l ↦ by
      rw [gluedTwistSection_res, M.map_smul, gluedTwistSection_res]
      dsimp only [gluedTwistLocalVal]
      rw [L.map_smul, LinearEquiv.map_smul, smul_eq_mul, mul_smul])
    (fun {V W} h a ↦ gluedTwistSection_eq M U hcover W _ _ fun l ↦ by
      rw [gluedTwistSection_res]
      have hle : W ⊓ U l ≤ V ⊓ U l := inf_le_inf_right (U l) h
      have h1 : M.presheaf.map (homOfLE inf_le_left).op
          (M.presheaf.map (homOfLE h).op
            (gluedTwistSection U hcover e g he_res he_trans t hcompat V a)) =
          M.presheaf.map (homOfLE hle).op (gluedTwistLocalVal U e t V a l) := by
        rw [← gluedTwistSection_res U hcover e g he_res he_trans t hcompat V a l,
          presheaf_map_comp, presheaf_map_comp]
      rw [h1]
      dsimp only [gluedTwistLocalVal]
      rw [M.map_smul, he_res l inf_le_right hle, presheaf_map_comp, presheaf_map_comp,
        presheaf_map_comp])

private lemma homOfGluedTwist_app_one {X : Scheme.{u}} {L M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (hcover : ⨆ l, U l = ⊤)
    (e : ∀ l (V : X.Opens), V ≤ U l → Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L, V))
    (g : ∀ l l', Γ(X, U l ⊓ U l'))
    (he_res : ∀ l {V W : X.Opens} (hV : V ≤ U l) (hWV : W ≤ V) (a : Γ(L, V)),
      X.presheaf.map (homOfLE hWV).op ((e l V hV).symm a) =
        (e l W (hWV.trans hV)).symm (L.presheaf.map (homOfLE hWV).op a))
    (he_trans : ∀ l l' {V : X.Opens} (hVl : V ≤ U l) (hVl' : V ≤ U l') (a : Γ(L, V)),
      (e l' V hVl').symm a =
        (e l V hVl).symm a * X.presheaf.map (homOfLE (le_inf hVl hVl')).op (g l l'))
    (t : ∀ l, Γ(M, U l))
    (hcompat : ∀ l l',
      M.presheaf.map (homOfLE (inf_le_left : U l ⊓ U l' ≤ U l)).op (t l) =
        g l l' • M.presheaf.map (homOfLE (inf_le_right : U l ⊓ U l' ≤ U l')).op (t l'))
    (j : ι) :
    (homOfGluedTwist U hcover e g he_res he_trans t hcompat).app (U j) (e j (U j) le_rfl 1) =
      t j := by
  refine gluedTwistSection_eq M U hcover (U j) _ _ fun l ↦ ?_
  change M.presheaf.map (homOfLE inf_le_left).op
      (gluedTwistSection U hcover e g he_res he_trans t hcompat (U j) (e j (U j) le_rfl 1)) =
    M.presheaf.map (homOfLE inf_le_left).op (t j)
  rw [gluedTwistSection_res]
  dsimp only [gluedTwistLocalVal]
  rw [he_trans j l inf_le_left inf_le_right, ← he_res j le_rfl inf_le_left,
    LinearEquiv.symm_apply_apply, map_one, one_mul]
  have hid : X.presheaf.map (homOfLE (le_inf inf_le_left inf_le_right :
      U j ⊓ U l ≤ U j ⊓ U l)).op (g j l) = g j l := by
    change X.presheaf.map (𝟙 _) (g j l) = g j l
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hid, (hcompat j l).symm]

/-- Gluing a compatible chart family `t l ∈ Γ(M, U l)` satisfying
`t l|_{U l ⊓ U l'} = (x_{l'}/x_l)^m • t l'|_{U l ⊓ U l'}` into a sheaf morphism
`𝒪_P(-m) ⟶ M` sending `chartGenerator (-m) (x_j)` to `t j`. -/
private noncomputable def homOfCompatibleChartSections (m : ℕ) (M : (projSpace R n).Modules)
    (t : ∀ l : Fin (n + 1), Γ(M, projChart (R := R) n l))
    (hcompat : ∀ l l' : Fin (n + 1),
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op (t l) =
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
          (projRatio (R := R) n l l') ^ m) •
        M.presheaf.map (homOfLE (inf_le_right :
          projChart (R := R) n l ⊓ projChart (R := R) n l' ≤
            projChart (R := R) n l')).op (t l')) :
    Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⟶ M :=
  homOfGluedTwist (X := projSpace R n) (L := Proj.twistingSheaf (projGrading R n) (-(m : ℤ)))
    (M := M) (projChart (R := R) n) (iSup_projChart_eq_top (R := R) n)
    (fun l V hV ↦ Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n l) (projCoord_mem (R := R) n l) V hV)
    (fun l l' ↦ (projSpace R n).presheaf.map (homOfLE (inf_le_left :
      projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
        (projRatio (R := R) n l l') ^ m)
    (fun l {_ _} hV hWV a ↦ chartCoord_res (R := R) n m l hV hWV a)
    (fun l l' {_} hVl hVl' a ↦ by
      rw [map_pow, ringPresheaf_map_comp]
      exact chartCoord_neg_transition (R := R) n m l l' hVl hVl' a)
    t hcompat

private lemma homOfCompatibleChartSections_app_chartGenerator (m : ℕ)
    (M : (projSpace R n).Modules) (t : ∀ l : Fin (n + 1), Γ(M, projChart (R := R) n l))
    (hcompat : ∀ l l' : Fin (n + 1),
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op (t l) =
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
          (projRatio (R := R) n l l') ^ m) •
        M.presheaf.map (homOfLE (inf_le_right :
          projChart (R := R) n l ⊓ projChart (R := R) n l' ≤
            projChart (R := R) n l')).op (t l'))
    (j : Fin (n + 1)) :
    (homOfCompatibleChartSections (R := R) n m M t hcompat).app (projChart (R := R) n j)
      (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n j) (projCoord_mem (R := R) n j)
        (projChart (R := R) n j) le_rfl) = t j := by
  have h1 : (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n j) (projCoord_mem (R := R) n j) (projChart (R := R) n j) le_rfl) 1 =
      Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
        (projCoord (R := R) n j) (projCoord_mem (R := R) n j) (projChart (R := R) n j) le_rfl :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv_apply (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n j) (projCoord_mem (R := R) n j) (projChart (R := R) n j) le_rfl 1).trans
      (one_smul _ _)
  rw [← h1]
  exact homOfGluedTwist_app_one ..

/-- Every section `s ∈ Γ(M, U j)` of a quasi-coherent sheaf `M` on `ℙ^n_R` extends to a
morphism `𝒪_P(-m) ⟶ M` sending `chartGenerator (-m) (x_j)` to `s`, for all sufficiently large
`m : ℕ`. -/
private lemma exists_hom_twistingSheaf_neg_of_section (M : (projSpace R n).Modules)
    [M.IsQuasicoherent] (j : Fin (n + 1)) (s : Γ(M, projChart (R := R) n j)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ φ : Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⟶ M,
      φ.app (projChart (R := R) n j)
        (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
          (projCoord (R := R) n j) (projCoord_mem (R := R) n j)
          (projChart (R := R) n j) le_rfl) = s := by
  have hext : ∀ l : Fin (n + 1), ∃ (ml : ℕ) (tl : Γ(M, projChart (R := R) n l)),
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n l)).op
          (projRatio (R := R) n l j) ^ ml) •
        M.presheaf.map (homOfLE (inf_le_right :
          projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n j)).op s =
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n l)).op tl := by
    intro l
    exact M.exists_pow_smul_eq_map (isAffineOpen_projChart (R := R) n l)
      (projRatio (R := R) n l j) (basicOpen_projRatio (R := R) n l j) inf_le_left
      (M.presheaf.map (homOfLE inf_le_right).op s)
  choose ml tl htl using hext
  let m₁ : ℕ := Finset.univ.sup ml
  let t₁ (l : Fin (n + 1)) : Γ(M, projChart (R := R) n l) :=
    if hlj : l = j then hlj ▸ s
    else (projRatio (R := R) n l j ^ (m₁ - ml l)) • tl l
  have ht₁_j : t₁ j = s := by simp [t₁]
  have ht₁_ov (l : Fin (n + 1)) :
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n l)).op (t₁ l) =
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n l)).op
          (projRatio (R := R) n l j) ^ m₁) •
        M.presheaf.map (homOfLE (inf_le_right :
          projChart (R := R) n l ⊓ projChart (R := R) n j ≤ projChart (R := R) n j)).op s := by
    by_cases hlj : l = j
    · subst hlj
      simp only [t₁, ↓reduceDIte, projRatio_self, map_one, one_pow, one_smul]
    · simp only [t₁, hlj, ↓reduceDIte]
      rw [M.map_smul, map_pow, ← htl l, smul_smul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := ml) (Finset.mem_univ l))]
  have hkill : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ kp : ℕ,
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n p.1 ⊓ projChart (R := R) n p.2 ≤ projChart (R := R) n p.1)).op
          (projRatio (R := R) n p.1 j) ^ kp) •
      (M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n p.1 ⊓ projChart (R := R) n p.2 ≤ projChart (R := R) n p.1)).op
          (t₁ p.1) -
        ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
          projChart (R := R) n p.1 ⊓ projChart (R := R) n p.2 ≤ projChart (R := R) n p.1)).op
            (projRatio (R := R) n p.1 p.2) ^ m₁) •
        M.presheaf.map (homOfLE (inf_le_right :
          projChart (R := R) n p.1 ⊓ projChart (R := R) n p.2 ≤ projChart (R := R) n p.2)).op
            (t₁ p.2)) = 0 := by
    rintro ⟨l, l'⟩
    have hcomp_aff : IsAffineOpen (projChart (R := R) n l ⊓ projChart (R := R) n l') := by
      rw [← basicOpen_projRatio (R := R) n l l']
      exact (isAffineOpen_projChart (R := R) n l).basicOpen _
    let r_lj : Γ(projSpace R n, projChart (R := R) n l ⊓ projChart (R := R) n l') :=
      (projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
        (projRatio (R := R) n l j)
    let diff : Γ(M, projChart (R := R) n l ⊓ projChart (R := R) n l') :=
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op (t₁ l) -
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
        (projRatio (R := R) n l l') ^ m₁) •
      M.presheaf.map (homOfLE (inf_le_right :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l')).op (t₁ l')
    have hbasic_eq : (projSpace R n).basicOpen r_lj =
        (projChart (R := R) n l ⊓ projChart (R := R) n l') ⊓ projChart (R := R) n j := by
      have h1 := (projSpace R n).basicOpen_res (projRatio (R := R) n l j)
        (homOfLE (inf_le_left :
          projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
      rw [basicOpen_projRatio (R := R) n l j] at h1
      change (projSpace R n).basicOpen r_lj = _
      rw [h1]
      ext x
      simp only [Opens.coe_inf, Set.mem_inter_iff]
      tauto
    refine M.exists_pow_smul_eq_zero_of_isCompact hcomp_aff.isCompact r_lj diff ?_
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, M.map_smul, map_pow, sub_eq_zero]
    have hWl : (projSpace R n).basicOpen r_lj ≤ projChart (R := R) n l :=
      ((projSpace R n).basicOpen_le r_lj).trans inf_le_left
    have hWl' : (projSpace R n).basicOpen r_lj ≤ projChart (R := R) n l' :=
      ((projSpace R n).basicOpen_le r_lj).trans inf_le_right
    have hWj : (projSpace R n).basicOpen r_lj ≤ projChart (R := R) n j := by
      rw [hbasic_eq]; exact inf_le_right
    have hWlj : (projSpace R n).basicOpen r_lj ≤
        projChart (R := R) n l ⊓ projChart (R := R) n j := le_inf hWl hWj
    have hWl'j : (projSpace R n).basicOpen r_lj ≤
        projChart (R := R) n l' ⊓ projChart (R := R) n j := le_inf hWl' hWj
    have hL := congrArg (M.presheaf.map (homOfLE hWlj).op) (ht₁_ov l)
    have hR := congrArg (M.presheaf.map (homOfLE hWl'j).op) (ht₁_ov l')
    rw [M.map_smul, map_pow] at hL hR
    simp only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at hL hR ⊢
    rw [hL, hR, smul_smul, ← mul_pow,
      projRatio_mul_on_overlap (R := R) n l l' j hWl hWl']
  choose kp hkp using hkill
  let k₀ : ℕ := Finset.univ.sup kp
  refine ⟨m₁ + k₀, fun m hm ↦ ?_⟩
  let k : ℕ := m - m₁
  have hk_ge : k₀ ≤ k := by omega
  have hmk : m₁ + k = m := by omega
  let t (l : Fin (n + 1)) : Γ(M, projChart (R := R) n l) :=
    (projRatio (R := R) n l j ^ k) • t₁ l
  have ht_j : t j = s := by
    simp only [t, projRatio_self, one_pow, one_smul, ht₁_j]
  have hcompat (l l' : Fin (n + 1)) :
      M.presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op (t l) =
      ((projSpace R n).presheaf.map (homOfLE (inf_le_left :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l)).op
        (projRatio (R := R) n l l') ^ m) •
      M.presheaf.map (homOfLE (inf_le_right :
        projChart (R := R) n l ⊓ projChart (R := R) n l' ≤ projChart (R := R) n l')).op
        (t l') := by
    dsimp only [t]
    rw [M.map_smul, M.map_smul, map_pow, map_pow, smul_smul, ← hmk, pow_add, mul_assoc,
      ← mul_pow, projRatio_mul_on_overlap (R := R) n l l' j inf_le_left inf_le_right,
      mul_comm ((projSpace R n).presheaf.map _ _ ^ m₁), ← smul_smul]
    rw [← sub_eq_zero, ← smul_sub]
    have hle : kp (l, l') ≤ k := (Finset.le_sup (f := kp) (Finset.mem_univ (l, l'))).trans hk_ge
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hkp (l, l'), smul_zero]
  refine ⟨homOfCompatibleChartSections (R := R) n m M t hcompat, ?_⟩
  rw [homOfCompatibleChartSections_app_chartGenerator, ht_j]

/-- **Serre's Theorem A on projective space**: every quasi-coherent finite-type `𝒪_P`-module `M`
on `P = Proj (Sym_R (Fin (n + 1) → R))` admits an epimorphism from a finite direct sum
`𝒪_P(-m)^{⊕ r}`. -/
public theorem exists_epi_finPowerSheaf_twistingSheaf_neg (M : (projSpace R n).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (m r : ℕ)
      (π : finPowerSheaf (Proj.twistingSheaf (projGrading R n) (-(m : ℤ))) r ⟶ M), Epi π := by
  classical
  have hfin : ∀ j : Fin (n + 1), ∃ (rj : ℕ) (gen : Fin rj → Γ(M, projChart (R := R) n j)),
      Submodule.span Γ(projSpace R n, projChart (R := R) n j) (Set.range gen) = ⊤ := by
    intro j
    have _ : Module.Finite Γ(projSpace R n, projChart (R := R) n j)
        Γ(M, projChart (R := R) n j) :=
      M.finite_sections_of_isAffineOpen (projChart (R := R) n j)
        (isAffineOpen_projChart (R := R) n j)
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Γ(projSpace R n, projChart (R := R) n j))
      (M := Γ(M, projChart (R := R) n j))
    let e := S.equivFin
    refine ⟨S.card, fun i ↦ (e.symm i).1, ?_⟩
    have hrange : Set.range (fun i : Fin S.card ↦ (e.symm i).1) =
        (S : Set Γ(M, projChart (R := R) n j)) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
    rw [hrange, hS]
  choose rj gen hgen using hfin
  let Idx := Σ j : Fin (n + 1), Fin (rj j)
  have hhom : ∀ p : Idx, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ φ : Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⟶ M,
        φ.app (projChart (R := R) n p.1)
          (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
            (projCoord (R := R) n p.1) (projCoord_mem (R := R) n p.1)
            (projChart (R := R) n p.1) le_rfl) =
          gen p.1 p.2 :=
    fun p ↦ exists_hom_twistingSheaf_neg_of_section (R := R) n M p.1 (gen p.1 p.2)
  choose m₀ hm₀ using hhom
  let m : ℕ := Finset.univ.sup m₀
  have hφ : ∀ p : Idx, ∃ φ : Proj.twistingSheaf (projGrading R n) (-(m : ℤ)) ⟶ M,
      φ.app (projChart (R := R) n p.1)
        (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
          (projCoord (R := R) n p.1) (projCoord_mem (R := R) n p.1)
          (projChart (R := R) n p.1) le_rfl) =
        gen p.1 p.2 :=
    fun p ↦ hm₀ p m (Finset.le_sup (f := m₀) (Finset.mem_univ p))
  choose φ hφ using hφ
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let E := finPowerSheaf (Proj.twistingSheaf (projGrading R n) (-(m : ℤ))) (Fintype.card Idx)
  let π : E ⟶ M := finPowerDesc (fun k ↦ φ (eIdx.symm k))
  have hsurj_chart (j : Fin (n + 1)) :
      Function.Surjective (π.app (projChart (R := R) n j)) := by
    intro y
    have hy : y ∈ Submodule.span Γ(projSpace R n, projChart (R := R) n j) (Set.range (gen j)) :=
      hgen j ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      let k := eIdx ⟨j, i⟩
      refine ⟨(finPowerInl _ k).app (projChart (R := R) n j)
        (Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
          (projCoord (R := R) n j) (projCoord_mem (R := R) n j)
          (projChart (R := R) n j) le_rfl), ?_⟩
      change ((finPowerInl _ k).app (projChart (R := R) n j) ≫
        π.app (projChart (R := R) n j)) _ = _
      rw [← Scheme.Modules.Hom.comp_app, finPowerInl_comp_finPowerDesc, Equiv.symm_apply_apply]
      exact hφ ⟨j, i⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨ea, rfl⟩ := ha
      obtain ⟨eb, rfl⟩ := hb
      exact ⟨ea + eb, map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨ea, rfl⟩ := ha
      exact ⟨c • ea, Scheme.Modules.Hom.app_smul _ _ _⟩
  refine ⟨m, Fintype.card Idx, π, ?_⟩
  have : Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (projSpace R n)).map π) := by
    constructor
    intro V s x hxV
    have hxtop : x ∈ (⨆ j, projChart (R := R) n j : (projSpace R n).Opens) := by
      rw [iSup_projChart_eq_top (R := R) n]; trivial
    obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hxtop
    obtain ⟨f, hfV, hxf⟩ :=
      (isAffineOpen_projChart (R := R) n j).exists_basicOpen_le (V := V) ⟨x, hxV⟩ hxj
    let W : (projSpace R n).Opens := (projSpace R n).basicOpen f
    have hWV : W ≤ V := hfV
    have hWU : W ≤ projChart (R := R) n j := (projSpace R n).basicOpen_le f
    obtain ⟨k, y, hy⟩ := M.exists_pow_smul_eq_map (isAffineOpen_projChart (R := R) n j) f rfl hWU
      (M.presheaf.map (homOfLE hWV).op s)
    obtain ⟨e, he⟩ := hsurj_chart j y
    have hu_unit : IsUnit ((projSpace R n).presheaf.map (homOfLE hWU).op f ^ k) :=
      ((projSpace R n).toRingedSpace.isUnit_res_basicOpen f).pow k
    obtain ⟨u, hu⟩ := hu_unit
    let uinv : Γ(projSpace R n, W) := u.inv
    refine ⟨W, homOfLE hWV, ⟨uinv • E.presheaf.map (homOfLE hWU).op e, ?_⟩, hxf⟩
    change π.app W (uinv • E.presheaf.map (homOfLE hWU).op e) = M.presheaf.map (homOfLE hWV).op s
    have hnat : π.app W (E.presheaf.map (homOfLE hWU).op e) =
        M.presheaf.map (homOfLE hWU).op (π.app (projChart (R := R) n j) e) :=
      PresheafOfModules.naturality_apply π.val (homOfLE hWU).op e
    rw [Scheme.Modules.Hom.app_smul, hnat, he, ← hy, smul_smul, ← hu]
    have h1 : uinv * (u : Γ(projSpace R n, W)) = 1 := u.inv_val
    rw [h1, one_smul]
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (projSpace R n)).epi_of_epi_map
    (Sheaf.epi_of_isLocallySurjective _)

end SerreTheoremA

/-! ### Section 3 — Cartan–Serre Cohomology Finiteness for Projective Schemes -/

section CartanSerre

private theorem moduleFinite_cohomology_proj_succ {R : Type u} [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (q : ℕ) :
    ∀ (M : (projSpace R (n + 1)).Modules) [M.IsCoherent],
      Module.Finite R (Cohomology M q) := by
  have hdesc : ∀ k : ℕ, ∀ q : ℕ, n + 2 ≤ q + k →
      ∀ (M : (projSpace R (n + 1)).Modules) [M.IsCoherent],
        Module.Finite R (Cohomology M q) := by
    intro k
    induction k with
    | zero =>
      intro q hq M _
      have _ : Subsingleton (Cohomology M q) :=
        (Pi.basisFun R (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le M q
          (by simpa using hq)
      infer_instance
    | succ k ih =>
      intro q hq M _
      have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
      have _ : IsLocallyNoetherian (projSpace R (n + 1)) :=
        LocallyOfFiniteType.isLocallyNoetherian (projSpace R (n + 1) ↘ Spec (.of R))
      obtain ⟨m, r, π, hπ⟩ := exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) (n + 1) M
      let O := Proj.twistingSheaf (projGrading R (n + 1)) (-(m : ℤ))
      have _ : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R (n + 1)).ringCatSheaf) O :=
        TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R (n + 1)) (-(m : ℤ))
      have _ : O.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := O)
      have _ : O.IsCoherent :=
        (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian O).mpr
          inferInstance
      have _ : (finPowerSheaf O r).IsCoherent := isCoherent_finPowerSheaf O r
      have _ : (kernel π).IsCoherent := Scheme.Modules.instIsCoherentKernel π
      let S : ShortComplex (projSpace R (n + 1)).Modules :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π))
      have _ : Module.Finite R (Cohomology O q) :=
        (Pi.basisFun R (Fin (n + 2))).finite_cohomology_twistingSheaf (-(m : ℤ)) q
      have _ : Module.Finite R (Cohomology (finPowerSheaf O r) q) :=
        moduleFinite_cohomology_finPowerSheaf O q r
      have _ : Module.Finite R (Cohomology (kernel π) (q + 1)) :=
        ih (q + 1) (by omega) (kernel π)
      exact moduleFinite_cohomology_X₃_noetherian hS q
  exact hdesc (n + 2) q (by omega)

/-- **Cartan–Serre cohomology finiteness on `ℙ^n_R`**: for a Noetherian ring `R` and any
coherent sheaf `M` on `Proj (Sym_R (Fin (n + 1) → R))`, `H^q(P, M)` is a finitely generated
`R`-module for every `q : ℕ`. -/
private theorem moduleFinite_cohomology_proj {R : Type u} [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (q : ℕ) :
    ∀ (M : (projSpace R n).Modules) [M.IsCoherent],
      Module.Finite R (Cohomology M q) := by
  cases n with
  | succ n => exact moduleFinite_cohomology_proj_succ n q
  | zero =>
    intro M _
    let π₁ : projMod R 1 →ₗ[R] projMod R 0 := LinearMap.funLeft R R Fin.succ
    have hπ₁ : Function.Surjective π₁ := fun w ↦
      ⟨Fin.cases (0 : R) w, funext fun j ↦ by simp [π₁]⟩
    let φ := SymmetricAlgebra.gradedMap R π₁
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R π₁ hπ₁ x
      exact ⟨y, SymmetricAlgebra.gradedMap_apply R π₁ y⟩
    have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
    let j : projSpace R 0 ⟶ projSpace R 1 := Proj.map φ hφ_irrel
    have _ : IsClosedImmersion j := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
    have _ : j.IsOver (Spec (.of R)) := ⟨by
      rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
        ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
      refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
      change φ (algebraMap R _ r) = algebraMap R _ r
      rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
    have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
    have _ : IsLocallyNoetherian (projSpace R 1) :=
      LocallyOfFiniteType.isLocallyNoetherian (projSpace R 1 ↘ Spec (.of R))
    have _ : ((Scheme.Modules.pushforward j).obj M).IsCoherent :=
      Scheme.Modules.isCoherent_pushforward_of_isFinite j M
    have _ : Module.Finite R (Cohomology ((Scheme.Modules.pushforward j).obj M) q) :=
      moduleFinite_cohomology_proj_succ 0 q ((Scheme.Modules.pushforward j).obj M)
    exact Module.Finite.equiv (j.cohomologyPushforwardBaseLinearEquiv R M q)

/-- Every scheme projective over `R` admits a closed immersion over `Spec R` into
`Proj (Sym_R (Fin (n + 1) → R))` for some `n : ℕ`. -/
public lemma exists_closedImmersion_projSpace {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [hX : X.IsProjectiveOver R] :
    ∃ (n : ℕ) (i : X ⟶ projSpace R n), IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  obtain ⟨M, hAdd, hMod, hFin, f, hfClosed, hfOver⟩ := hX.exists_isClosedImmersion
  obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
  let π₁ : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) := LinearMap.funLeft R R Fin.succ
  have hπ₁ : Function.Surjective π₁ := fun w ↦
    ⟨Fin.cases (0 : R) w, funext fun j ↦ by simp [π₁]⟩
  let g : (projMod R n) →ₗ[R] M := g₀.comp π₁
  have hg : Function.Surjective g := hg₀.comp hπ₁
  let φ := SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶ projSpace R n :=
    Proj.map φ hφ_irrel
  have _ : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have _ : jProj.IsOver (Spec (.of R)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  exact ⟨n, f ≫ jProj, inferInstance, inferInstance⟩

/-- **Cartan–Serre Cohomology Finiteness**: for any projective scheme `X` over a Noetherian ring
`R`, any coherent `𝒪_X`-module `M`, and every `q : ℕ`, the sheaf cohomology `H^q(X, M)` is a
finitely generated `R`-module. -/
public theorem moduleFinite_cohomology_of_isProjectiveOver {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  obtain ⟨n, i, _, _⟩ := exists_closedImmersion_projSpace (R := R) (X := X)
  have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : IsLocallyNoetherian (projSpace R n) :=
    LocallyOfFiniteType.isLocallyNoetherian (projSpace R n ↘ Spec (.of R))
  have _ : ((Scheme.Modules.pushforward i).obj M).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite i M
  have _ : Module.Finite R (Cohomology ((Scheme.Modules.pushforward i).obj M) q) :=
    moduleFinite_cohomology_proj n q ((Scheme.Modules.pushforward i).obj M)
  exact Module.Finite.equiv (i.cohomologyPushforwardBaseLinearEquiv R M q)

end CartanSerre

/-! ### Section 4 — Affine Base Change and Coherence of Higher Direct Images -/

section BaseChangeAndHigherDirectImage

/-- Base change of a projective `R`-scheme along `Spec S ⟶ Spec R` is projective over `S`. -/
public theorem isProjectiveOver_pullback_of_isProjectiveOver {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [hX : X.IsProjectiveOver R] :
    let Y := pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    let _ : Y.Over (Spec (.of S)) := ⟨pullback.snd _ _⟩
    Y.IsProjectiveOver S := by
  intro Y oY
  let _ : Y.Over (Spec (.of S)) := oY
  obtain ⟨M, _, _, _, i, _, _⟩ := hX.exists_isClosedImmersion
  let P_R := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
  let P_S := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] M))
  let iPB : Y ⟶ pullback (P_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    pullback.map (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (P_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) i (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  have hiPB_closed : IsClosedImmersion iPB := by
    have hsq : iPB ≫ pullback.fst (P_R ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
        pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ i := by
      simp [iPB]
    have hpb : IsPullback iPB
        (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))))
        (pullback.fst (P_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S)))) i :=
      IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk iPB _ hsq) fun s ↦ by
        have hcomm : s.snd ≫ (X ↘ Spec (.of R)) =
            (s.fst ≫ pullback.snd (P_R ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R S)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
          rw [← comp_over i (Spec (.of R)), ← Category.assoc, ← s.condition, Category.assoc,
            pullback.condition, ← Category.assoc]
        refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd _ _) hcomm, ?_, ?_, ?_⟩
        · apply pullback.hom_ext
          · simp [iPB, s.condition]
          · simp [iPB]
        · exact pullback.lift_fst _ _ _
        · intro m hm1 hm2
          dsimp only [PullbackCone.mk_pt] at m hm1 hm2 ⊢
          apply pullback.hom_ext
          · simpa using hm2
          · have h1 := hm1 =≫ pullback.snd (P_R ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R S)))
            simpa [iPB] using h1)
    exact MorphismProperty.of_isPullback hpb.flip ‹IsClosedImmersion i›
  have hP_over : (P_R ↘ Spec (.of R)) =
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, Proj.toSpecCoeff_homogeneousSubmodule]
  have hP_S_over : (P_S ↘ Spec (.of S)) =
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] M)) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, Proj.toSpecCoeff_homogeneousSubmodule]
  let eEq : pullback (P_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅
      pullback (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    pullback.congrHom hP_over rfl
  let eBC := Proj.symmetricAlgebraBaseChangeIso R S M
  let emb : Y ⟶ P_S := iPB ≫ eEq.hom ≫ eBC.inv
  have _ : IsClosedImmersion emb := inferInstance
  have _ : emb.IsOver (Spec (.of S)) := ⟨by
    change (iPB ≫ eEq.hom ≫ eBC.inv) ≫ (P_S ↘ Spec (.of S)) = pullback.snd _ _
    rw [Category.assoc, Category.assoc, hP_S_over,
      Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff]
    simp [iPB, eEq]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion S emb

/-- Any isomorphism of schemes over `Spec S` transfers `IsProjectiveOver S`. -/
public theorem isProjectiveOver_of_iso {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of S))] [Scheme.Over Y (Spec (.of S))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (.of S))] [Y.IsProjectiveOver S] :
    X.IsProjectiveOver S :=
  Scheme.IsProjectiveOver.of_isClosedImmersion S e.hom

private noncomputable def higherDirectImageCompIsoRestrictAux {X Y₁ Y₂ : Scheme.{u}}
    (h : X ⟶ Y₁) (e : Y₁ ≅ Y₂) (M : X.Modules) (q : ℕ) :
    ((h.higherDirectImage q).obj M).restrict e.inv ≅
      (((h ≫ e.hom).higherDirectImage q).obj M) :=
  let eComp : Scheme.Modules.pushforward h ⋙ Scheme.Modules.restrictFunctor e.inv ≅
      𝟭 X.Modules ⋙ Scheme.Modules.pushforward (h ≫ e.hom) :=
    Functor.isoWhiskerLeft (Scheme.Modules.pushforward h)
        (TauCeti.AlgebraicGeometry.pushforwardIsoRestrictFunctor e).symm ≪≫
      Scheme.Modules.pushforwardComp h e.hom ≪≫
      (Functor.leftUnitor (Scheme.Modules.pushforward (h ≫ e.hom))).symm
  (Functor.rightDerivedCompIso (Scheme.Modules.pushforward h)
    (Scheme.Modules.restrictFunctor e.inv) (𝟭 X.Modules)
    (Scheme.Modules.pushforward (h ≫ e.hom)) eComp q ≪≫
    Functor.leftUnitor ((h ≫ e.hom).higherDirectImage q)).app M

private lemma baseRingToGlobalSections_spec_self_aux (R : Type u) [CommRing R] (r : R) :
    Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
      (Scheme.ΓSpecIso (.of R)).inv r := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply, specOverSpec_over]
  have hid : (CommRingCat.ofHom (algebraMap R R) : CommRingCat.of R ⟶ CommRingCat.of R) =
      𝟙 (CommRingCat.of R) := rfl
  rw [hid, Spec.map_id, Scheme.Hom.id_appTop]
  rfl

/-- On `Spec (.of R)` with `R` Noetherian, a quasi-coherent sheaf whose global sections (with the
base `R`-module structure) are `R`-linearly equivalent to a finitely generated `R`-module is
coherent. -/
private lemma isCoherent_spec_of_moduleFinite_globalSections {R : Type u} [CommRing R]
    [IsNoetherianRing R] (N : (Spec (.of R)).Modules) [N.IsQuasicoherent]
    {A : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
    (eA : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ A Γ(N, ⊤) _ _ _
      (Scheme.Modules.globalSectionsBaseModule R (Spec (.of R)) N)) : N.IsCoherent := by
  have hMod : Module.Finite (CommRingCat.of R) ((moduleSpecΓFunctor (R := .of R)).obj N) := by
    let e : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ Γ(N, ⊤)
        ((moduleSpecΓFunctor (R := .of R)).obj N) _ _
        (Scheme.Modules.globalSectionsBaseModule R (Spec (.of R)) N) _ :=
      { toFun := fun s ↦ s
        invFun := fun s ↦ s
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' r x := by
          rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
            baseRingToGlobalSections_spec_self_aux]
          rfl }
    exact Module.Finite.equiv (eA.trans e)
  have _ : Module.IsCoherent (CommRingCat.of R) ((moduleSpecΓFunctor (R := .of R)).obj N) :=
    Module.isCoherent_of_finite
  let eN : (tilde ((moduleSpecΓFunctor (R := .of R)).obj N) : (Spec (.of R)).Modules) ≅ N :=
    @asIso (Spec (.of R)).Modules _ _ _ (Scheme.Modules.fromTildeΓ N)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  exact Scheme.Modules.IsCoherent.of_iso eN

/-- **Local-to-global coherence criterion for higher direct images**: for a qcqs morphism
`f : X ⟶ Y` into a locally Noetherian scheme `Y` and a quasi-coherent `𝒪_X`-module `M`, if for
every affine open `U ⊆ Y` the cohomology `H^q(f⁻¹(U), M|_{f⁻¹(U)})` is a finitely generated
`Γ(Y, U)`-module, then `R^q f_* M` is coherent on `Y`. -/
public theorem isCoherent_higherDirectImage_of_forall_isAffineOpen_moduleFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    (hfin : ∀ U : Y.affineOpens,
      let _ : (f ⁻¹ᵁ U.1).toScheme.Over (Spec (.of (Γ(Y, U.1) : Type u))) :=
        ⟨(f ∣_ U.1) ≫ U.2.isoSpec.hom⟩
      Module.Finite Γ(Y, U.1) (Cohomology (M.restrict (f ⁻¹ᵁ U.1).ι) q)) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  refine Scheme.Modules.isCoherent_of_iSup_eq_top _ (fun U : Y.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  have _ : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : (f ⁻¹ᵁ U.1).toScheme.Over (Spec (.of (Γ(Y, U.1) : Type u))) :=
    ⟨(f ∣_ U.1) ≫ U.2.isoSpec.hom⟩
  have _ : CompactSpace (f ⁻¹ᵁ U.1).toScheme :=
    isCompact_iff_compactSpace.mp (f.isCompact_preimage U.2.isCompact)
  have _ : QuasiSeparatedSpace (f ⁻¹ᵁ U.1).toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U.1).2).mp
      (f.isQuasiSeparated_preimage U.2.isQuasiSeparated)
  have _ : QuasiCompact ((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))) := inferInstance
  have _ : QuasiSeparated ((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))) := inferInstance
  have _ : ((((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))).higherDirectImage q).obj
      (M.restrict (f ⁻¹ᵁ U.1).ι)).IsQuasicoherent :=
    ((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))).isQuasicoherent_higherDirectImage
      (M.restrict (f ⁻¹ᵁ U.1).ι) q
  have _ : Module.Finite Γ(Y, U.1) (Cohomology (M.restrict (f ⁻¹ᵁ U.1).ι) q) :=
    hfin U
  have _ : (((f ∣_ U.1 ≫ U.2.isoSpec.hom).higherDirectImage q).obj
      (M.restrict (f ⁻¹ᵁ U.1).ι)).IsCoherent :=
    isCoherent_spec_of_moduleFinite_globalSections
      ((((f ⁻¹ᵁ U.1).toScheme ↘ Spec (.of (Γ(Y, U.1) : Type u))).higherDirectImage q).obj
        (M.restrict (f ⁻¹ᵁ U.1).ι))
      (Scheme.Modules.higherDirectImageGlobalSectionsLinearEquivCohomology
        (R := (Γ(Y, U.1) : Type u)) (X := (f ⁻¹ᵁ U.1).toScheme)
        (M.restrict (f ⁻¹ᵁ U.1).ι) q).symm
  have _ : ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U.1).ι ⋙
      (f ∣_ U.1).higherDirectImage q).obj M).IsCoherent :=
    (Scheme.Modules.isCoherent_restrict_iff_of_isIso _ U.2.isoSpec.inv).mp
      (Scheme.Modules.IsCoherent.of_iso
        (higherDirectImageCompIsoRestrictAux (f ∣_ U.1) U.2.isoSpec
          (M.restrict (f ⁻¹ᵁ U.1).ι) q).symm)
  exact Scheme.Modules.IsCoherent.of_iso ((f.higherDirectImageRestrictIso U.1 q).app M).symm

/-- **Higher direct image coherence for morphisms from projective schemes**: if `X` is projective
over a commutative ring `R`, `Y` is a separated locally Noetherian `R`-scheme, and `f : X ⟶ Y` is
an `R`-morphism, then for every coherent `𝒪_X`-module `M` and every `q : ℕ`, the higher direct
image `R^q f_* M` is coherent on `Y`. -/
public theorem isCoherent_higherDirectImage_of_isProjectiveOver {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [X.IsProjectiveOver R] [IsSeparated (Y ↘ Spec (.of R))] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  have _ : IsProper (X ↘ Spec (.of R)) := inferInstance
  have _ : IsProper (f ≫ (Y ↘ Spec (.of R))) := by
    rw [comp_over f (Spec (.of R))]
    infer_instance
  have _ : IsProper f :=
    MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) f (Y ↘ Spec (.of R)) ‹_› ‹_›
  refine isCoherent_higherDirectImage_of_forall_isAffineOpen_moduleFinite f M q fun U ↦ ?_
  intro oU
  let _ : (f ⁻¹ᵁ U.1).toScheme.Over (Spec (.of (Γ(Y, U.1) : Type u))) := oU
  have _ : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let sMap : Spec (.of (Γ(Y, U.1) : Type u)) ⟶ Spec (.of R) :=
    U.2.isoSpec.inv ≫ U.1.ι ≫ (Y ↘ Spec (.of R))
  let _ : Algebra R Γ(Y, U.1) := (Spec.preimage sMap).hom.toAlgebra
  have hsMap_eq : sMap = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U.1))) :=
    (Spec.map_preimage sMap).symm
  let PB := pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U.1))))
  let _ : PB.Over (Spec (.of (Γ(Y, U.1) : Type u))) := ⟨pullback.snd _ _⟩
  have _ : PB.IsProjectiveOver Γ(Y, U.1) :=
    isProjectiveOver_pullback_of_isProjectiveOver (R := R) (S := Γ(Y, U.1)) (X := X)
  have hcomm : ((f ⁻¹ᵁ U.1).ι ≫ (X ↘ Spec (.of R))) =
      ((f ∣_ U.1) ≫ U.2.isoSpec.hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U.1))) := by
    rw [← hsMap_eq]
    dsimp only [sMap]
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, comp_over f (Spec (.of R))]
  let j : (f ⁻¹ᵁ U.1).toScheme ⟶ PB := pullback.lift (f ⁻¹ᵁ U.1).ι ((f ∣_ U.1) ≫ U.2.isoSpec.hom)
    hcomm
  have hj_closed : IsClosedImmersion j := by
    have _ : IsProper (f ∣_ U.1) := inferInstance
    have _ : IsProper ((f ∣_ U.1) ≫ U.2.isoSpec.hom) := inferInstance
    have _ : IsProper (j ≫ pullback.snd _ _) := by
      rw [pullback.lift_snd]
      infer_instance
    have _ : IsSeparated (pullback.snd (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U.1))))) := inferInstance
    have _ : IsProper j :=
      MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) j (pullback.snd _ _)
        ‹_› ‹_›
    have _ : Mono j :=
      mono_of_mono_fac (pullback.lift_fst (f ⁻¹ᵁ U.1).ι ((f ∣_ U.1) ≫ U.2.isoSpec.hom) hcomm)
    rw [IsClosedImmersion.iff_isProper_and_mono]
    exact ⟨‹_›, ‹_›⟩
  have _ : j.IsOver (Spec (.of (Γ(Y, U.1) : Type u))) := ⟨pullback.lift_snd _ _ _⟩
  have _ : (f ⁻¹ᵁ U.1).toScheme.IsProjectiveOver Γ(Y, U.1) :=
    Scheme.IsProjectiveOver.of_isClosedImmersion Γ(Y, U.1) j
  exact moduleFinite_cohomology_of_isProjectiveOver (M.restrict (f ⁻¹ᵁ U.1).ι) q

private lemma exists_section_nonzero_germ_of_nontrivial_stalk {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hUaff : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (hx : Nontrivial (M.presheaf.stalk x)) :
    ∃ t : Γ(M, U), M.presheaf.germ U x hxU t ≠ 0 := by
  by_contra h
  push Not at h
  have hloc := M.isLocalizedModule_germₗ ⟨x, hxU⟩ hUaff
  obtain ⟨a, b, hab⟩ := hx
  obtain ⟨⟨t₁, s₁⟩, h₁⟩ := hloc.surj a
  obtain ⟨⟨t₂, s₂⟩, h₂⟩ := hloc.surj b
  have ht₁ : M.germₗ ⟨x, hxU⟩ t₁ = 0 := by rw [M.germₗ_apply]; exact h t₁
  have ht₂ : M.germₗ ⟨x, hxU⟩ t₂ = 0 := by rw [M.germₗ_apply]; exact h t₂
  have ha0 : a = 0 := by
    rw [ht₁] at h₁
    exact (IsLocalizedModule.map_units (M.germₗ ⟨x, hxU⟩) s₁).smul_left_cancel.mp
      (by simpa [Submonoid.smul_def] using h₁)
  have hb0 : b = 0 := by
    rw [ht₂] at h₂
    exact (IsLocalizedModule.map_units (M.germₗ ⟨x, hxU⟩) s₂).smul_left_cancel.mp
      (by simpa [Submonoid.smul_def] using h₂)
  exact hab (ha0.trans hb0.symm)

/-- On any projective scheme `X` over a commutative ring `R`, if two quasi-coherent `𝒪_X`-modules
`M₁` and `M₂` both have nontrivial stalks at `x : X`, then there exist a single invertible sheaf
`L` on `X`, morphisms `φ₁ : L.obj ⟶ M₁` and `φ₂ : L.obj ⟶ M₂`, an open neighborhood `U` of `x`,
and a section `s : Γ(L.obj, U)` whose images under `φ₁` and `φ₂` both have nonzero germs at `x`. -/
public theorem exists_hom_common_invertibleSheaf_nonzero_germ_of_isProjectiveOver {R : Type u}
    [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [X.IsProjectiveOver R]
    (M₁ M₂ : X.Modules) [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] {x : X}
    (hx₁ : Nontrivial (M₁.presheaf.stalk x)) (hx₂ : Nontrivial (M₂.presheaf.stalk x)) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (φ₁ : L.obj ⟶ M₁) (φ₂ : L.obj ⟶ M₂)
      (U : X.Opens) (hxU : x ∈ U) (s : Γ(L.obj, U)),
      M₁.presheaf.germ U x hxU (φ₁.app U s) ≠ 0 ∧
      M₂.presheaf.germ U x hxU (φ₂.app U s) ≠ 0 := by
  obtain ⟨n, i, _, _⟩ := exists_closedImmersion_projSpace (R := R) (X := X)
  have hcov : i x ∈ ⨆ j : Fin (n + 1), projChart (R := R) n j := by
    rw [iSup_projChart_eq_top (R := R) n]
    trivial
  obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hcov
  let U : X.Opens := i ⁻¹ᵁ projChart (R := R) n j
  have hxU : x ∈ U := hxj
  have hUaff : IsAffineOpen U := (isAffineOpen_projChart (R := R) n j).preimage i
  obtain ⟨t₁, ht₁⟩ := exists_section_nonzero_germ_of_nontrivial_stalk M₁ hUaff hxU hx₁
  obtain ⟨t₂, ht₂⟩ := exists_section_nonzero_germ_of_nontrivial_stalk M₂ hUaff hxU hx₂
  have _ : ((Scheme.Modules.pushforward i).obj M₁).IsQuasicoherent := inferInstance
  have _ : ((Scheme.Modules.pushforward i).obj M₂).IsQuasicoherent := inferInstance
  obtain ⟨m₁, hm₁⟩ := exists_hom_twistingSheaf_neg_of_section (R := R) n
    ((Scheme.Modules.pushforward i).obj M₁) j t₁
  obtain ⟨m₂, hm₂⟩ := exists_hom_twistingSheaf_neg_of_section (R := R) n
    ((Scheme.Modules.pushforward i).obj M₂) j t₂
  let m : ℕ := max m₁ m₂
  obtain ⟨φ₁₀, hφ₁₀⟩ := hm₁ m (le_max_left m₁ m₂)
  obtain ⟨φ₂₀, hφ₂₀⟩ := hm₂ m (le_max_right m₁ m₂)
  let L₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf (projSpace R n) :=
    ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf (projGrading R n) (-(m : ℤ)))
      inferInstance
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L₀
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let φ₁ : L.obj ⟶ M₁ := (adj.homEquiv L₀.obj M₁).symm φ₁₀
  let φ₂ : L.obj ⟶ M₂ := (adj.homEquiv L₀.obj M₂).symm φ₂₀
  have hfac₁ : adj.unit.app L₀.obj ≫ (Scheme.Modules.pushforward i).map φ₁ = φ₁₀ :=
    (adj.homEquiv_apply L₀.obj M₁ φ₁).symm.trans (Equiv.apply_symm_apply _ _)
  have hfac₂ : adj.unit.app L₀.obj ≫ (Scheme.Modules.pushforward i).map φ₂ = φ₂₀ :=
    (adj.homEquiv_apply L₀.obj M₂ φ₂).symm.trans (Equiv.apply_symm_apply _ _)
  let g0 : Γ(L₀.obj, projChart (R := R) n j) :=
    Proj.twistingSheaf.chartGenerator (𝒜 := projGrading R n) (-(m : ℤ))
      (projCoord (R := R) n j) (projCoord_mem (R := R) n j) (projChart (R := R) n j) le_rfl
  let s : Γ(L.obj, U) := (adj.unit.app L₀.obj).app (projChart (R := R) n j) g0
  have hφ₁s : φ₁.app U s = t₁ :=
    (congrArg (fun ψ : L₀.obj ⟶ (Scheme.Modules.pushforward i).obj M₁ ↦
      ψ.app (projChart (R := R) n j) g0) hfac₁).trans hφ₁₀
  have hφ₂s : φ₂.app U s = t₂ :=
    (congrArg (fun ψ : L₀.obj ⟶ (Scheme.Modules.pushforward i).obj M₂ ↦
      ψ.app (projChart (R := R) n j) g0) hfac₂).trans hφ₂₀
  exact ⟨L, φ₁, φ₂, U, hxU, s, hφ₁s.symm ▸ ht₁, hφ₂s.symm ▸ ht₂⟩

/-- On any projective scheme `X` over a commutative ring `R`, if a quasi-coherent `𝒪_X`-module `M`
has nontrivial stalk at `x : X`, then there exist an invertible sheaf `L` on `X`, a morphism
`φ : L.obj ⟶ M`, an open neighborhood `U` of `x`, and a section `s : Γ(L.obj, U)` whose image
under `φ` has nonzero germ at `x`. -/
public theorem exists_hom_invertibleSheaf_nonzero_germ_of_isProjectiveOver {R : Type u}
    [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsQuasicoherent] {x : X} (hx : Nontrivial (M.presheaf.stalk x)) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (φ : L.obj ⟶ M)
      (U : X.Opens) (hxU : x ∈ U) (s : Γ(L.obj, U)),
      M.presheaf.germ U x hxU (φ.app U s) ≠ 0 := by
  obtain ⟨L, φ, _, U, hxU, s, hφ, _⟩ :=
    exists_hom_common_invertibleSheaf_nonzero_germ_of_isProjectiveOver (R := R) M M hx hx
  exact ⟨L, φ, U, hxU, s, hφ⟩

end BaseChangeAndHigherDirectImage

end PaperLib.AlgebraicGeometry
