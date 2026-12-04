module

public import PaperLib.AlgebraicGeometry.Morphisms.SpreadingOut
public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Serre's Conditions `(R_n)` and `(S_n)` on Schemes and Criteria for Reducedness and Normality

This module formulates Serre's regularity-in-codimension condition `(R_n)` on arbitrary schemes via
specialization coheight (`Order.coheight`) and Serre's depth condition `(S_n)` on sheaves of
`𝒪_X`-modules and schemes via local depth (`IsLocalRing.depth`) and support dimension
(`Module.supportDim`).

Building on the ring-theoretic foundations in `TauCeti.RingTheory.SerreCondition.{Basic,Normal}` and
the scheme-level regular locus and Cohen--Macaulay infrastructure, we establish Zariski locality on
open immersions and open covers, exact affine chart and `Spec` equivalences, characterizations of
regular and Cohen--Macaulay schemes, flat surjective descent and étale invariance on locally
Noetherian schemes, Serre's criteria characterizing reduced schemes by `(R_0) + (S_1)` and normal
schemes by `(R_1) + (S_2)`, and domain-authentic independence witnesses over `ℤ` and `ℚ`.

## Main declarations

* `AlgebraicGeometry.Scheme.SatisfiesSerreR`: Serre's regularity-in-codimension condition `(R_n)`
  on an arbitrary scheme `X`.
* `AlgebraicGeometry.Scheme.Modules.SatisfiesSerreS` and
  `AlgebraicGeometry.Scheme.SatisfiesSerreS`: Serre's depth condition `(S_n)` on sheaves of
  `𝒪_X`-modules and schemes, bridged via `satisfiesSerreS_iff_satisfiesSerreS_unit`.
* `AlgebraicGeometry.IsAffineOpen.depth_stalk_eq_depth_localization`: identification of stalk depth
  on an affine open `U` with prime localization depth of `Γ(X, U)`.
* `AlgebraicGeometry.Scheme.SatisfiesSerreR.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.SatisfiesSerreS.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.satisfiesSerreR_iff_openCover`, and
  `AlgebraicGeometry.Scheme.satisfiesSerreS_iff_openCover`: Zariski locality of `(R_n)` and `(S_n)`
  with no Noetherian assumptions.
* `AlgebraicGeometry.Scheme.satisfiesSerreR_Spec_iff`,
  `AlgebraicGeometry.Scheme.satisfiesSerreR_iff_forall_affineOpens`,
  `AlgebraicGeometry.Scheme.Modules.satisfiesSerreS_tilde_iff`,
  `AlgebraicGeometry.Scheme.satisfiesSerreS_Spec_iff`, and
  `AlgebraicGeometry.Scheme.satisfiesSerreS_iff_forall_affineOpens`: affine `Spec` and
  `affineOpens` characterizations.
* `AlgebraicGeometry.Scheme.SatisfiesSerreR.of_isRegular`,
  `AlgebraicGeometry.Scheme.SatisfiesSerreS.of_isRegular`,
  `AlgebraicGeometry.Scheme.isRegular_of_satisfiesSerreR_of_topologicalKrullDim_le`, and
  `AlgebraicGeometry.Scheme.isCohenMacaulay_iff_isLocallyNoetherian_and_forall_satisfiesSerreS`:
  comparisons with regular and Cohen--Macaulay schemes.
* `AlgebraicGeometry.Scheme.SatisfiesSerreR.of_flat_of_surjective`,
  `AlgebraicGeometry.Scheme.SatisfiesSerreS.of_flat_of_surjective`,
  `AlgebraicGeometry.Scheme.SatisfiesSerreR.of_etale`,
  `AlgebraicGeometry.Scheme.SatisfiesSerreS.of_etale`,
  `AlgebraicGeometry.Scheme.satisfiesSerreR_iff_of_etale_of_surjective`, and
  `AlgebraicGeometry.Scheme.satisfiesSerreS_iff_of_etale_of_surjective`: flat surjective descent
  and étale ascent/equivalence on locally Noetherian schemes.
* `AlgebraicGeometry.IsReduced.satisfiesSerreR_zero`,
  `AlgebraicGeometry.Scheme.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one`, and
  `AlgebraicGeometry.Scheme.isNormalScheme_iff_satisfiesSerreR_one_and_satisfiesSerreS_two`:
  Serre's criteria for reduced and normal schemes.
* `AlgebraicGeometry.Scheme.nontrivial_and_satisfiesSerreR_and_satisfiesSerreS_Spec_int`,
  `AlgebraicGeometry.Scheme.satisfiesSerreS_and_not_satisfiesSerreR_zero_Spec_dualNumbers`,
  `AlgebraicGeometry.Scheme.nontrivial_and_satisfiesSerreS_and_not_satisfiesSerreR_zero_Spec_prod`,
  `AlgebraicGeometry.Scheme.nontrivial_and_satisfiesSerreR_zero_and_not_satisfiesSerreS_one_Spec`,
  and `AlgebraicGeometry.Scheme.nontrivial_and_satisfiesSerreS_and_not_satisfiesSerreR_one_cusp`:
  independence and `[Nontrivial]` witnesses for `(R_0)`, `(S_1)`, `(R_1)`, and `(S_2)`.
-/

public section

universe u

open CategoryTheory Abelian IsLocalRing

namespace AlgebraicGeometry

/-! ### 1. Stalk depth on affine charts and ring isomorphisms -/

private theorem depth_self_eq_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    depth (ModuleCat.of R R) = depth (ModuleCat.of S S) := by
  let F : ModuleCat.{u} S ⥤ ModuleCat.{u} R := ModuleCat.restrictScalars e.toRingHom
  have hExt (X Y : ModuleCat.{u} S) (i : ℕ) : Ext X Y i ≃ Ext (F.obj X) (F.obj Y) i :=
    Equiv.ofBijective ⇑(F.mapExtAddHom X Y i)
      (F.mapExt_bijective_of_preservesProjectiveObjects X Y i)
  have hF (X Y : ModuleCat.{u} S) : (F.obj X).depth (F.obj Y) = X.depth Y := by
    cases h : X.depth Y with
    | top => exact (ModuleCat.depth_eq_top_iff _ _).mpr fun i ↦
        (hExt X Y i).subsingleton_congr.mp ((ModuleCat.depth_eq_top_iff _ _).mp h i)
    | coe n =>
      obtain ⟨hnt, hlt⟩ := (ModuleCat.depth_eq_iff _ _ n).mp h
      exact (ModuleCat.depth_eq_iff _ _ n).mpr ⟨(hExt X Y n).nontrivial_congr.mp hnt,
        fun i hi ↦ (hExt X Y i).subsingleton_congr.mp (hlt i hi)⟩
  have hmax : maximalIdeal S = (maximalIdeal R).map e := by
    change maximalIdeal S = (maximalIdeal R).map e.toRingHom
    exact (map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm
  let eQ : R ⧸ maximalIdeal R ≃+* S ⧸ maximalIdeal S :=
    Ideal.quotientEquiv (maximalIdeal R) (maximalIdeal S) e hmax
  let isoRes : F.obj (ModuleCat.of S (S ⧸ maximalIdeal S)) ≅
      ModuleCat.of R (R ⧸ maximalIdeal R) := by
    let : Module R (ModuleCat.of S (S ⧸ maximalIdeal S)) :=
      Module.compHom (ModuleCat.of S (S ⧸ maximalIdeal S)) e.toRingHom
    refine LinearEquiv.toModuleIso { __ := eQ.symm, map_smul' := fun r y ↦ ?_ }
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    change eQ.symm (e r • Ideal.Quotient.mk _ s) = r • eQ.symm (Ideal.Quotient.mk _ s)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      show Ideal.Quotient.mk (maximalIdeal S) (e r) = eQ (Ideal.Quotient.mk (maximalIdeal R) r)
        from rfl,
      map_mul, eQ.symm_apply_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  change (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))).depth (ModuleCat.of R R) =
    (ModuleCat.of S (Shrink.{u} (S ⧸ maximalIdeal S))).depth (ModuleCat.of S S)
  rw [ModuleCat.depth_eq_of_iso_left _ (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso,
    ModuleCat.depth_eq_of_iso_left _ (Shrink.linearEquiv S (S ⧸ maximalIdeal S)).toModuleIso,
    ← ModuleCat.depth_eq_of_iso_left _ isoRes,
    ← ModuleCat.depth_eq_of_iso_right _ (ModuleCat.restrictScalarsIsoOfEquiv e), hF]

namespace IsAffineOpen

/-- On an affine open `U` of a scheme `X`, the depth of the stalk `𝒪_{X, x}` at a point `x : U`
equals the depth of the localization of `Γ(X, U)` at the corresponding prime ideal
`hU.primeIdealOf x`. -/
theorem depth_stalk_eq_depth_localization {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) :
    depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) =
      depth (ModuleCat.of (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
        (Localization.AtPrime (hU.primeIdealOf x).asIdeal)) := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  exact (IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
    (X.presheaf.stalk x)).toRingEquiv.depth_self_eq.symm

end IsAffineOpen

namespace Scheme

/-! ### 2. Definitions and core APIs for `(R_n)` and `(S_n)` -/

/-- A scheme `X` satisfies *Serre's condition* `(R_n)` if for every point `x : X` of specialization
coheight at most `n`, the stalk `𝒪_{X, x}` is a regular local ring. -/
@[expose]
def SatisfiesSerreR (n : ℕ) (X : Scheme.{u}) : Prop :=
  ∀ x : X, Order.coheight x ≤ n → IsRegularLocalRing (X.presheaf.stalk x)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.SatisfiesSerreR`. -/
theorem satisfiesSerreR_def (n : ℕ) (X : Scheme.{u}) :
    X.SatisfiesSerreR n =
      (∀ x : X, Order.coheight x ≤ n → IsRegularLocalRing (X.presheaf.stalk x)) :=
  rfl

/-- Pointwise characterization of `AlgebraicGeometry.Scheme.SatisfiesSerreR`: a scheme `X`
satisfies `(R_n)` if and only if every point of specialization coheight at most `n` has a regular
local stalk. -/
@[grind =]
theorem satisfiesSerreR_iff {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreR n ↔
      ∀ x : X, Order.coheight x ≤ n → IsRegularLocalRing (X.presheaf.stalk x) :=
  Iff.rfl

/-- A scheme `X` satisfies `(R_n)` if and only if the set of points of specialization coheight at
most `n` is contained in `X.regularLocus`. -/
theorem satisfiesSerreR_iff_subset_regularLocus {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreR n ↔ {x : X | Order.coheight x ≤ n} ⊆ X.regularLocus :=
  Iff.rfl

namespace Modules

/-- A sheaf of `𝒪_X`-modules `F` on a scheme `X` satisfies *Serre's condition* `(S_n)` if for every
point `x : X`, the local depth of `F_x` over `𝒪_{X, x}` is at least
`min (n, dim Supp_{𝒪_{X, x}}(F_x))`. -/
@[expose]
def SatisfiesSerreS (n : ℕ) {X : Scheme.{u}} (F : X.Modules) : Prop :=
  ∀ x : X, min (n : WithBot ℕ∞) (Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x)) ≤
    (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) : WithBot ℕ∞)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.Modules.SatisfiesSerreS`. -/
theorem satisfiesSerreS_def (n : ℕ) {X : Scheme.{u}} (F : X.Modules) :
    F.SatisfiesSerreS n =
      (∀ x : X, min (n : WithBot ℕ∞) (Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x)) ≤
        (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) :
          WithBot ℕ∞)) := rfl

/-- Pointwise characterization of `AlgebraicGeometry.Scheme.Modules.SatisfiesSerreS`: a sheaf of
`𝒪_X`-modules `F` satisfies `(S_n)` if and only if at every point `x : X`, the local depth of `F_x`
is at least `min (n, dim Supp_{𝒪_{X, x}}(F_x))`. -/
@[grind =]
theorem satisfiesSerreS_iff {n : ℕ} {X : Scheme.{u}} {F : X.Modules} :
    F.SatisfiesSerreS n ↔
      ∀ x : X, min (n : WithBot ℕ∞) (Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x)) ≤
        (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) :
          WithBot ℕ∞) := Iff.rfl

/-- Every sheaf of `𝒪_X`-modules satisfies Serre's condition `(S_0)`. -/
@[simp]
theorem satisfiesSerreS_zero {X : Scheme.{u}} (F : X.Modules) : F.SatisfiesSerreS 0 := fun _ ↦
  (min_le_left _ _).trans (by exact_mod_cast zero_le)

/-- Monotonicity of Serre's condition `(S_n)` for sheaves of `𝒪_X`-modules: if `m ≤ n`, then `(S_n)`
implies `(S_m)`. -/
theorem SatisfiesSerreS.mono {m n : ℕ} {X : Scheme.{u}} {F : X.Modules}
    (h : F.SatisfiesSerreS n) (hmn : m ≤ n) : F.SatisfiesSerreS m := fun x ↦
  (min_le_min_right _ (by exact_mod_cast hmn)).trans (h x)

/-- For a Noetherian ring `R` and a finite `R`-module `M`, the quasi-coherent `𝒪_{Spec R}`-module
`tilde M` satisfies `(S_n)` if and only if `M` satisfies `Module.SatisfiesSerreS n R M`. -/
theorem satisfiesSerreS_tilde_iff {R : CommRingCat.{u}} [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] {n : ℕ} :
    (tilde M).SatisfiesSerreS n ↔ Module.SatisfiesSerreS n R M := by
  have key (x : Spec R) [x.asIdeal.IsPrime] :
      (Module.supportDim ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) =
        Module.supportDim (Localization.AtPrime x.asIdeal)
          (LocalizedModule x.asIdeal.primeCompl M)) ∧
      (depth (ModuleCat.of ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x)) =
        depth (ModuleCat.of (Localization.AtPrime x.asIdeal)
          (LocalizedModule x.asIdeal.primeCompl M))) := by
    let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    let y : PrimeSpectrum.Top R := x
    let : Module R ((tilde M).presheaf.stalk x) :=
      inferInstanceAs (Module R ((tilde M).presheaf.stalk y))
    have : IsScalarTower R ((Spec R).presheaf.stalk x) ((tilde M).presheaf.stalk x) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    let A := Localization.AtPrime x.asIdeal
    let B := (Spec R).presheaf.stalk x
    let N := (tilde M).presheaf.stalk x
    let e : A ≃ₐ[R] B := IsLocalization.algEquiv x.asIdeal.primeCompl A B
    let : Algebra A B := e.toRingHom.toAlgebra
    let : Module A N := .compHom N (algebraMap A B)
    have : IsScalarTower A B N := .of_compHom A B N
    have : IsScalarTower R A N := .of_algebraMap_smul fun r m ↦ by
      rw [MulAction.compHom_smul_def, RingHom.algebraMap_toAlgebra]
      exact (congrArg (· • m) (e.commutes r)).trans (algebraMap_smul B r m)
    have : Module.Finite B N := .of_isLocalizedModule y.asIdeal.primeCompl (tilde.toStalk M y).hom
    let l : LocalizedModule x.asIdeal.primeCompl M ≃ₗ[A] N :=
      (IsLocalizedModule.iso y.asIdeal.primeCompl
        (tilde.toStalk M y).hom).extendScalarsOfIsLocalization x.asIdeal.primeCompl A
    have : Module.Finite A N := .equiv l
    have hdepth : depth (ModuleCat.of B N) =
        depth (ModuleCat.of A (LocalizedModule x.asIdeal.primeCompl M)) := by
      rw [← depth_eq_depth_of_surjective e.surjective, depth_eq_of_linearEquiv l.symm]
    let g : A →+* B ⧸ Module.annihilator B N := (Ideal.Quotient.mk _).comp (algebraMap A B)
    have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp e.surjective
    have hker : RingHom.ker g = Module.annihilator A N := by
      ext a
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Module.mem_annihilator, Module.mem_annihilator]
      simp only [algebraMap_smul]
    refine ⟨Eq.trans ?_ (Module.supportDim_eq_of_equiv l).symm, hdepth⟩
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator B N,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator A N,
      ← hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hg)]
  rw [satisfiesSerreS_iff, Module.satisfiesSerreS_iff]
  refine ⟨fun h p hp ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨hsupp, hdepth⟩ := key ⟨p, hp⟩; rw [← hsupp, ← hdepth]; exact h ⟨p, hp⟩
  · have := x.isPrime; obtain ⟨hsupp, hdepth⟩ := key x; rw [hsupp, hdepth]; exact h x.asIdeal

end Modules

/-- A scheme `X` satisfies *Serre's condition* `(S_n)` if for every point `x : X`, the depth of the
local ring `𝒪_{X, x}` is at least `min (n, dim 𝒪_{X, x})`. -/
@[expose]
def SatisfiesSerreS (n : ℕ) (X : Scheme.{u}) : Prop :=
  ∀ x : X, min (n : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
    (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) : WithBot ℕ∞)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.SatisfiesSerreS`. -/
theorem satisfiesSerreS_def (n : ℕ) (X : Scheme.{u}) :
    X.SatisfiesSerreS n =
      (∀ x : X, min (n : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
        (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) :
          WithBot ℕ∞)) := rfl

/-- Pointwise characterization of `AlgebraicGeometry.Scheme.SatisfiesSerreS`: a scheme `X`
satisfies `(S_n)` if and only if at every point `x : X`, the local depth of `𝒪_{X, x}` is at least
`min (n, dim 𝒪_{X, x})`. -/
@[grind =]
theorem satisfiesSerreS_iff {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreS n ↔
      ∀ x : X, min (n : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
        (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) :
          WithBot ℕ∞) := Iff.rfl

/-- A scheme `X` satisfies `(S_n)` if and only if its structure sheaf `𝒪_X` satisfies `(S_n)` as a
sheaf of `𝒪_X`-modules. -/
theorem satisfiesSerreS_iff_satisfiesSerreS_unit {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreS n ↔
      Modules.SatisfiesSerreS n (X := X) (SheafOfModules.unit X.ringCatSheaf) := by
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  refine (forall_congr' fun x ↦ ?_).trans (Modules.satisfiesSerreS_iff (F := F)).symm
  let e := (Modules.nonempty_linearEquiv_stalk_of_isInvertible F x).some
  rw [← Module.supportDim_eq_of_equiv e, Module.supportDim_self_eq_ringKrullDim,
    depth_eq_of_linearEquiv e]

/-! ### 3. Monotonicity, Zariski locality, and affine chart characterizations -/

/-- Every scheme satisfies Serre's condition `(S_0)`. -/
@[simp]
theorem satisfiesSerreS_zero (X : Scheme.{u}) : X.SatisfiesSerreS 0 :=
  satisfiesSerreS_iff_satisfiesSerreS_unit.mpr (Modules.satisfiesSerreS_zero _)

/-- Monotonicity of Serre's condition `(R_n)` on schemes: `(R_n)` implies `(R_m)` when `m ≤ n`. -/
theorem SatisfiesSerreR.mono {m n : ℕ} {X : Scheme.{u}} (h : X.SatisfiesSerreR n) (hmn : m ≤ n) :
    X.SatisfiesSerreR m := fun x hx ↦
  h x (hx.trans (by exact_mod_cast hmn))

/-- Monotonicity of Serre's condition `(S_n)` on schemes: `(S_n)` implies `(S_m)` when `m ≤ n`. -/
theorem SatisfiesSerreS.mono {m n : ℕ} {X : Scheme.{u}} (h : X.SatisfiesSerreS n) (hmn : m ≤ n) :
    X.SatisfiesSerreS m := fun x ↦
  (min_le_min_right _ (by exact_mod_cast hmn)).trans (h x)

/-- Serre's condition `(R_n)` descends along any open immersion `f : U ⟶ X`. -/
theorem SatisfiesSerreR.of_isOpenImmersion {n : ℕ} {U X : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] (hX : X.SatisfiesSerreR n) : U.SatisfiesSerreR n := fun u hu ↦
  (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f u).mp
    (hX (f u) ((coheight_eq_of_isOpenImmersion f).trans_le hu))

/-- Every open subscheme of a scheme satisfying `(R_n)` satisfies `(R_n)`. -/
theorem SatisfiesSerreR.opens {n : ℕ} {X : Scheme.{u}} (hX : X.SatisfiesSerreR n) (U : X.Opens) :
    (U : Scheme.{u}).SatisfiesSerreR n :=
  hX.of_isOpenImmersion U.ι

/-- Serre's condition `(S_n)` descends along any open immersion `f : U ⟶ X`. -/
theorem SatisfiesSerreS.of_isOpenImmersion {n : ℕ} {U X : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] (hX : X.SatisfiesSerreS n) : U.SatisfiesSerreS n := fun u ↦ by
  have := (IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance |>.2 u
  let e := (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv
  rw [← ringKrullDim_eq_of_ringEquiv e, ← depth_self_eq_of_ringEquiv e]
  exact hX (f u)

/-- Every open subscheme of a scheme satisfying `(S_n)` satisfies `(S_n)`. -/
theorem SatisfiesSerreS.opens {n : ℕ} {X : Scheme.{u}} (hX : X.SatisfiesSerreS n) (U : X.Opens) :
    (U : Scheme.{u}).SatisfiesSerreS n :=
  hX.of_isOpenImmersion U.ι

/-- For any open cover `𝒰` of a scheme `X`, `X` satisfies `(R_n)` if and only if each member `𝒰.X i`
satisfies `(R_n)`. -/
theorem satisfiesSerreR_iff_openCover {n : ℕ} {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    X.SatisfiesSerreR n ↔ ∀ i, (𝒰.X i).SatisfiesSerreR n := by
  refine ⟨fun h i ↦ h.of_isOpenImmersion (𝒰.f i), fun h x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := 𝒰.covers x
  have hu' : Order.coheight u ≤ n :=
    (coheight_eq_of_isOpenImmersion (𝒰.f (𝒰.idx x))).symm.trans_le (hu.symm ▸ hx)
  exact hu ▸ (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
    (𝒰.f (𝒰.idx x)) u).mpr (h (𝒰.idx x) u hu')

/-- For any open cover `𝒰` of a scheme `X`, `X` satisfies `(S_n)` if and only if each member `𝒰.X i`
satisfies `(S_n)`. -/
theorem satisfiesSerreS_iff_openCover {n : ℕ} {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    X.SatisfiesSerreS n ↔ ∀ i, (𝒰.X i).SatisfiesSerreS n := by
  refine ⟨fun h i ↦ h.of_isOpenImmersion (𝒰.f i), fun h x ↦ ?_⟩
  obtain ⟨u, hu⟩ := 𝒰.covers x
  rw [← hu]
  have := (IsOpenImmersion.iff_isIso_stalkMap (f := 𝒰.f (𝒰.idx x))).mp inferInstance |>.2 u
  let e := (asIso ((𝒰.f (𝒰.idx x)).stalkMap u)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, depth_self_eq_of_ringEquiv e]
  exact h (𝒰.idx x) u

/-- For any commutative ring `R`, the affine scheme `Spec R` satisfies `(R_n)` if and only if `R`
satisfies `Ring.SatisfiesSerreR n R`. -/
@[simp]
theorem satisfiesSerreR_Spec_iff {n : ℕ} (R : CommRingCat.{u}) :
    (Spec R).SatisfiesSerreR n ↔ Ring.SatisfiesSerreR n R := by
  rw [satisfiesSerreR_iff, Ring.satisfiesSerreR_iff]
  refine ⟨fun h p hp hht ↦ ?_, fun h x hx ↦ ?_⟩
  · let x : Spec R := ⟨p, hp⟩
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff R x).mp
      (h x ((idealHeight_eq_coheight R x).symm.trans_le hht))
  · have := x.isPrime
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff R x).mpr
      (h x.asIdeal ((idealHeight_eq_coheight R x).trans_le hx))

/-- An arbitrary scheme `X` (without Noetherian assumptions) satisfies `(R_n)` if and only if the
coordinate ring `Γ(X, U)` of every affine open `U` of `X` satisfies `(R_n)`. -/
theorem satisfiesSerreR_iff_forall_affineOpens {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreR n ↔ ∀ U : X.affineOpens, Ring.SatisfiesSerreR n Γ(X, U) := by
  refine ⟨fun h U ↦ ?_, fun h x hx ↦ ?_⟩
  · have := U.2.isOpenImmersion_fromSpec
    exact (satisfiesSerreR_Spec_iff Γ(X, U)).mp (h.of_isOpenImmersion U.2.fromSpec)
  · obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    have := hU.isOpenImmersion_fromSpec
    obtain ⟨p, hp⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hxU
    subst hp
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
      hU.fromSpec p).mpr (((satisfiesSerreR_Spec_iff Γ(X, U)).mpr (h ⟨U, hU⟩)) p
      ((coheight_eq_of_isOpenImmersion hU.fromSpec).symm.trans_le hx))

/-- For any commutative ring `R`, the affine scheme `Spec R` satisfies `(S_n)` if and only if `R`
satisfies `Module.SatisfiesSerreS n R R`. -/
theorem satisfiesSerreS_Spec_iff {n : ℕ} (R : CommRingCat.{u}) :
    (Spec R).SatisfiesSerreS n ↔ Module.SatisfiesSerreS n R R := by
  rw [satisfiesSerreS_iff, Module.satisfiesSerreS_self_iff]
  have key (x : Spec R) [x.asIdeal.IsPrime] :
      ringKrullDim ((Spec R).presheaf.stalk x) = ringKrullDim (Localization.AtPrime x.asIdeal) ∧
      depth (ModuleCat.of ((Spec R).presheaf.stalk x) ((Spec R).presheaf.stalk x)) =
        depth (ModuleCat.of (Localization.AtPrime x.asIdeal)
          (Localization.AtPrime x.asIdeal)) := by
    let e := (Spec.stalkIso R x).commRingCatIsoToRingEquiv
    exact ⟨ringKrullDim_eq_of_ringEquiv e, e.symm.depth_self_eq.symm⟩
  refine ⟨fun h p hp ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨hdim, hdepth⟩ := key ⟨p, hp⟩; rw [← hdim, ← hdepth]; exact h ⟨p, hp⟩
  · have := x.isPrime; obtain ⟨hdim, hdepth⟩ := key x; rw [hdim, hdepth]; exact h x.asIdeal

/-- An arbitrary scheme `X` (without Noetherian assumptions) satisfies `(S_n)` if and only if the
coordinate ring `Γ(X, U)` of every affine open `U` of `X` satisfies `(S_n)`. -/
theorem satisfiesSerreS_iff_forall_affineOpens {n : ℕ} {X : Scheme.{u}} :
    X.SatisfiesSerreS n ↔ ∀ U : X.affineOpens, Module.SatisfiesSerreS n Γ(X, U) Γ(X, U) := by
  refine ⟨fun h U ↦ ?_, fun h x ↦ ?_⟩
  · have := U.2.isOpenImmersion_fromSpec
    exact (satisfiesSerreS_Spec_iff Γ(X, U)).mp (h.of_isOpenImmersion U.2.fromSpec)
  · obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    have := hU.isOpenImmersion_fromSpec
    obtain ⟨p, hp⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hxU
    subst hp
    let e := (asIso (hU.fromSpec.stalkMap p)).commRingCatIsoToRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e, e.depth_self_eq]
    exact (satisfiesSerreS_Spec_iff Γ(X, U)).mpr (h ⟨U, hU⟩) p

/-! ### 4. Regularity, Cohen--Macaulayness, and flat/étale permanence -/

/-- Every regular scheme satisfies Serre's condition `(R_n)` for all `n : ℕ`. -/
theorem SatisfiesSerreR.of_isRegular (n : ℕ) (X : Scheme.{u})
    [TauCeti.AlgebraicGeometry.IsRegular X] : X.SatisfiesSerreR n := fun _ _ ↦
  inferInstance

/-- Every regular scheme satisfies Serre's condition `(S_n)` for all `n : ℕ`. -/
theorem SatisfiesSerreS.of_isRegular (n : ℕ) (X : Scheme.{u})
    [TauCeti.AlgebraicGeometry.IsRegular X] : X.SatisfiesSerreS n := fun _ ↦
  (min_le_right _ _).trans TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim.ge

/-- A locally Noetherian scheme of Krull dimension at most `n` that satisfies `(R_n)` is regular. -/
theorem isRegular_of_satisfiesSerreR_of_topologicalKrullDim_le {n : ℕ} {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hR : X.SatisfiesSerreR n) (hdim : topologicalKrullDim X ≤ n) :
    TauCeti.AlgebraicGeometry.IsRegular X :=
  ⟨fun x ↦ hR x (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hdim))⟩

/-- A scheme `X` is Cohen--Macaulay if and only if `X` is locally Noetherian and satisfies `(S_n)`
for every `n : ℕ`. -/
theorem isCohenMacaulay_iff_isLocallyNoetherian_and_forall_satisfiesSerreS {X : Scheme.{u}} :
    X.IsCohenMacaulay ↔ IsLocallyNoetherian X ∧ ∀ n : ℕ, X.SatisfiesSerreS n := by
  rw [isCohenMacaulay_iff_forall_satisfiesSerreS]
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ U ↦ ?_⟩
  · have : IsLocallyNoetherian X := ⟨fun U ↦ (h U).1⟩
    exact ⟨this, fun n ↦ satisfiesSerreS_iff_forall_affineOpens.mpr fun U ↦ (h U).2 n⟩
  · exact ⟨IsLocallyNoetherian.component_noetherian U,
      fun n ↦ satisfiesSerreS_iff_forall_affineOpens.mp (h n) U⟩

private theorem exists_stalk_invariants_eq_of_flat_of_surjective {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] [Surjective f] (x : X) :
    ∃ y : Y, f y = x ∧ Order.coheight y = Order.coheight x ∧
      ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk x) ∧
      depth (ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y)) =
        depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
  obtain ⟨y₀, hy₀⟩ := f.surjective x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hy₀U : y₀ ∈ f ⁻¹ᵁ U := by change f y₀ ∈ U; rwa [hy₀]
  obtain ⟨_, ⟨V, hV, rfl⟩, hy₀V, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy₀U (U.2.preimage f.continuous)
  have hU' : IsAffineOpen U := hU
  have hV' : IsAffineOpen V := hV
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let R := Γ(X, U); let S := Γ(Y, V); let φ : R ⟶ S := f.appLE U V hVU
  algebraize [φ.hom]
  have : Module.Flat R S := f.flat_appLE hU' hV' hVU
  let p := (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal
  let q₀ := (hV'.primeIdealOf ⟨y₀, hy₀V⟩).asIdeal
  have hq₀_under : q₀.under R = p := by
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE U hU' V hV' hVU hy₀V
    rw [show (⟨f y₀, hVU hy₀V⟩ : U) = ⟨x, hxU⟩ from Subtype.ext hy₀] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  obtain ⟨Q, hQmin, hQq₀⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.map_le_iff_le_comap.mpr hq₀_under.ge)
  have : Q.IsPrime := hQmin.1.1
  have hQ_under : Q.under R = p :=
    le_antisymm ((Ideal.comap_mono hQq₀).trans_eq hq₀_under)
      (Ideal.map_le_iff_le_comap.mp hQmin.1.2)
  have : Q.LiesOver p := ⟨hQ_under.symm⟩
  let q : Spec S := ⟨Q, ‹_›⟩
  let y : Y := hV'.fromSpec q
  have hfy : f y = x := by
    have hcomm : hU'.fromSpec (Spec.map φ q) = f y := by
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f hU' hV' hVU,
        Scheme.Hom.comp_apply]
    rw [← hcomm, show Spec.map φ q = hU'.primeIdealOf ⟨x, hxU⟩ from PrimeSpectrum.ext hQ_under]
    exact hU'.fromSpec_primeIdealOf ⟨x, hxU⟩
  let A := Localization.AtPrime p; let B := Localization.AtPrime Q
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsLocalHom (algebraMap A B) := Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat A B := by
    rw [← RingHom.flat_algebraMap_iff]
    exact RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _
  have hmax_map : (maximalIdeal A).map (algebraMap A B) =
      (p.map (algebraMap R S)).map (algebraMap S B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S B]
  let Fq := B ⧸ (maximalIdeal A).map (algebraMap A B)
  have : Nontrivial Fq :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne
  have : IsLocalRing Fq := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hkrull0 : Ring.KrullDimLE 0 Fq := Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ by
    let J' := J.comap (Ideal.Quotient.mk _)
    have hJ'p : J'.IsPrime := hJ.comap _
    have hmap_le : (p.map (algebraMap R S)).map (algebraMap S B) ≤ J' := by
      rw [← hmax_map, ← Ideal.mk_ker (I := (maximalIdeal A).map (algebraMap A B))]
      exact Ideal.ker_le_comap _
    have hunder_Q : J'.under S ≤ Q :=
      (Ideal.comap_mono (le_maximalIdeal hJ'p.ne_top)).trans_eq
        Localization.AtPrime.under_maximalIdeal
    have hJ'_max : J' = maximalIdeal B := Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
      (le_antisymm hunder_Q (hQmin.2 ⟨Ideal.IsPrime.under S J',
        Ideal.map_le_iff_le_comap.mp hmap_le⟩ hunder_Q))
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J,
      show J.comap _ = J' from rfl, hJ'_max,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact maximalIdeal.isMaximal _
  have hfib_dim : ringKrullDim Fq = 0 :=
    le_antisymm (Ring.krullDimLE_iff.mp hkrull0) ringKrullDim_nonneg_of_nontrivial
  have hfib_depth : depth (ModuleCat.of B Fq) = 0 := by
    have hsurj : Function.Surjective (algebraMap B Fq) := Ideal.Quotient.mk_surjective
    rw [depth_eq_depth_of_surjective hsurj]
    have hdle := depth_le_supportDim (R := Fq) (M := Fq)
    rw [Module.supportDim_self_eq_ringKrullDim, hfib_dim] at hdle
    exact nonpos_iff_eq_zero.mp (by exact_mod_cast hdle)
  have hyV : y ∈ V := hV'.range_fromSpec.le ⟨q, rfl⟩
  have hq_eq : hV'.primeIdealOf ⟨y, hyV⟩ = q :=
    (IsAffineOpen.isOpenImmersion_fromSpec hV').base_open.injective
      (hV'.fromSpec_primeIdealOf ⟨y, hyV⟩)
  have hy_dim : ringKrullDim (Y.presheaf.stalk y) = ringKrullDim B := by
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyV⟩
    have : IsLocalization.AtPrime (Y.presheaf.stalk y) Q := hV'.isLocalization_stalk' q hyV
    exact ringKrullDim_eq_of_ringEquiv
      (IsLocalization.algEquiv Q.primeCompl (Y.presheaf.stalk y) B).toRingEquiv
  have hx_dim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim A := by
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
    have := hU'.isLocalization_stalk ⟨x, hxU⟩
    exact ringKrullDim_eq_of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) A).toRingEquiv
  have hdim_eq : ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk x) := by
    rw [hy_dim, TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal A,
      hfib_dim, add_zero, ← hx_dim]
  have hcoh_eq : Order.coheight y = Order.coheight x :=
    WithBot.coe_inj.mp ((ringKrullDim_stalk_eq_coheight y).symm.trans
      (hdim_eq.trans (ringKrullDim_stalk_eq_coheight x)))
  have hy_depth : depth (ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y)) =
      depth (ModuleCat.of B B) := by
    have := IsAffineOpen.depth_stalk_eq_depth_localization hV' ⟨y, hyV⟩; rwa [hq_eq] at this
  refine ⟨y, hfy, hcoh_eq, hdim_eq, ?_⟩
  rw [hy_depth, depth_eq_add_of_flat (R := A) (S := B), hfib_depth, add_zero,
    ← IsAffineOpen.depth_stalk_eq_depth_localization hU' ⟨x, hxU⟩]

/-- Serre's condition `(R_n)` descends along any flat surjective morphism `f : Y ⟶ X` of locally
Noetherian schemes. -/
theorem SatisfiesSerreR.of_flat_of_surjective {n : ℕ} {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] [Surjective f] (hY : Y.SatisfiesSerreR n) :
    X.SatisfiesSerreR n := by
  intro x hx
  obtain ⟨y, rfl, hcoh, -, -⟩ := exists_stalk_invariants_eq_of_flat_of_surjective f x
  have : IsRegularLocalRing (Y.presheaf.stalk y) := hY y (hcoh.trans_le hx)
  exact f.isRegularLocalRing_stalk_of_flat y

/-- Serre's condition `(S_n)` descends along any flat surjective morphism `f : Y ⟶ X` of locally
Noetherian schemes. -/
theorem SatisfiesSerreS.of_flat_of_surjective {n : ℕ} {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] [Surjective f] (hY : Y.SatisfiesSerreS n) :
    X.SatisfiesSerreS n := by
  intro x
  obtain ⟨y, -, -, hdim, hdepth⟩ := exists_stalk_invariants_eq_of_flat_of_surjective f x
  rw [← hdim, ← hdepth]
  exact hY y

/-- Serre's condition `(R_n)` ascends along any étale morphism `f : Y ⟶ X` over a locally
Noetherian scheme `X`. -/
theorem SatisfiesSerreR.of_etale {n : ℕ} {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [Etale f] (hX : X.SatisfiesSerreR n) :
    Y.SatisfiesSerreR n := by
  intro y hy
  have hdim := f.ringKrullDim_stalk_eq_of_etale y
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at hdim
  exact (f.isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified y).mp
    (hX (f y) ((WithBot.coe_inj.mp hdim).trans_le hy))

/-- Serre's condition `(S_n)` ascends along any étale morphism `f : Y ⟶ X` over a locally
Noetherian scheme `X`. -/
theorem SatisfiesSerreS.of_etale {n : ℕ} {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [Etale f] (hX : X.SatisfiesSerreS n) :
    Y.SatisfiesSerreS n := by
  intro y
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    (f.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType y).mp inferInstance
  have hdim := (f.ringKrullDim_stalk_eq_of_etale y).symm
  algebraize [(f.stalkMap y).hom]
  have := f.isLocalHom_stalkMap_toAlgebra y
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  have hmax : (maximalIdeal (X.presheaf.stalk (f y))).map
      (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) =
      maximalIdeal (Y.presheaf.stalk y) :=
    f.map_maximalIdeal_stalkMap_of_formallyUnramified y
  let κ := Y.presheaf.stalk y ⧸ maximalIdeal (Y.presheaf.stalk y)
  let _ : Field κ := Ideal.Quotient.field _
  have hsurj : Function.Surjective (algebraMap (Y.presheaf.stalk y) κ) :=
    Ideal.Quotient.mk_surjective
  have h0 : depth (ModuleCat.of (Y.presheaf.stalk y) κ) = 0 := by
    rw [depth_eq_depth_of_surjective hsurj]
    have hdle := depth_le_supportDim (R := κ) (M := κ)
    rw [Module.supportDim_self_eq_ringKrullDim, ringKrullDim_eq_zero_of_field] at hdle
    exact nonpos_iff_eq_zero.mp (by exact_mod_cast hdle)
  rw [hdim, depth_eq_add_of_flat (R := X.presheaf.stalk (f y)) (S := Y.presheaf.stalk y),
    hmax, h0, add_zero]
  exact hX (f y)

/-- Along an étale surjective morphism `f : Y ⟶ X` of locally Noetherian schemes, `Y` satisfies
`(R_n)` if and only if `X` satisfies `(R_n)`. -/
theorem satisfiesSerreR_iff_of_etale_of_surjective {n : ℕ} {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [Etale f] [Surjective f] :
    Y.SatisfiesSerreR n ↔ X.SatisfiesSerreR n :=
  ⟨fun hY ↦ hY.of_flat_of_surjective f, fun hX ↦ hX.of_etale f⟩

/-- Along an étale surjective morphism `f : Y ⟶ X` of locally Noetherian schemes, `Y` satisfies
`(S_n)` if and only if `X` satisfies `(S_n)`. -/
theorem satisfiesSerreS_iff_of_etale_of_surjective {n : ℕ} {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [Etale f] [Surjective f] :
    Y.SatisfiesSerreS n ↔ X.SatisfiesSerreS n :=
  ⟨fun hY ↦ hY.of_flat_of_surjective f, fun hX ↦ hX.of_etale f⟩

end Scheme

/-! ### 5. Serre's criteria for reduced and normal schemes -/

/-- Any reduced scheme (without Noetherian assumptions) satisfies Serre's condition `(R_0)`. -/
theorem IsReduced.satisfiesSerreR_zero (X : Scheme.{u}) [IsReduced X] : X.SatisfiesSerreR 0 :=
  Scheme.satisfiesSerreR_iff_forall_affineOpens.mpr fun _ ↦ _root_.IsReduced.satisfiesSerreR_zero

namespace Scheme

/-- **Serre's criterion for reducedness**: a locally Noetherian scheme `X` is reduced if and only if
`X` satisfies `(R_0)` and `(S_1)`. -/
theorem isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one {X : Scheme.{u}}
    [IsLocallyNoetherian X] :
    IsReduced X ↔ X.SatisfiesSerreR 0 ∧ X.SatisfiesSerreS 1 := by
  rw [IsReduced.iff_of_openCover X X.affineOpenCover.openCover,
    satisfiesSerreR_iff_openCover X.affineOpenCover.openCover,
    satisfiesSerreS_iff_openCover X.affineOpenCover.openCover, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  have : IsNoetherianRing (X.affineOpenCover.X i) := isLocallyNoetherian_Spec.mp
    (inferInstanceAs (IsLocallyNoetherian (X.affineOpenCover.openCover.X i)))
  exact (affine_isReduced_iff (X.affineOpenCover.X i)).trans <|
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.trans
      (and_congr (satisfiesSerreR_Spec_iff _).symm (satisfiesSerreS_Spec_iff _).symm)

/-- **Serre's criterion for normality**: a locally Noetherian scheme `X` is normal if and only if
`X` satisfies `(R_1)` and `(S_2)`. -/
theorem isNormalScheme_iff_satisfiesSerreR_one_and_satisfiesSerreS_two {X : Scheme.{u}}
    [IsLocallyNoetherian X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X ↔ X.SatisfiesSerreR 1 ∧ X.SatisfiesSerreS 2 := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_affineOpens,
    satisfiesSerreR_iff_forall_affineOpens, satisfiesSerreS_iff_forall_affineOpens, ← forall_and]
  refine forall_congr' fun U ↦ ?_
  have := IsLocallyNoetherian.component_noetherian U
  exact (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization Γ(X, U)).trans
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two

/-! ### 6. Independence and non-vacuity witnesses -/

section Witnesses

open scoped Polynomial

/-- Witness 1 (`\label{prop:scheme-serre-witnesses}`(1)): `Spec ℤ` is a `[Nontrivial]` regular
Noetherian scheme satisfying `(R_n)` and `(S_n)` for every `n : ℕ`. -/
theorem nontrivial_and_satisfiesSerreR_and_satisfiesSerreS_Spec_int :
    Nontrivial (Spec (.of ℤ)) ∧ IsLocallyNoetherian (Spec (.of ℤ)) ∧
      (∀ n : ℕ, (Spec (.of ℤ)).SatisfiesSerreR n) ∧
      (∀ n : ℕ, (Spec (.of ℤ)).SatisfiesSerreS n) := by
  have hnontriv : Nontrivial (Spec (.of ℤ)) := by
    refine ⟨⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩,
      ⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩
    have heq : Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊥ := congrArg PrimeSpectrum.asIdeal h
    exact absurd (Ideal.mem_bot.mp (heq ▸ Ideal.subset_span rfl : (2 : ℤ) ∈ _)) (by decide)
  exact ⟨hnontriv, inferInstance, fun n ↦ SatisfiesSerreR.of_isRegular n _,
    fun n ↦ SatisfiesSerreS.of_isRegular n _⟩

private lemma X_notMem_span_X_sq :
    (Polynomial.X : ℚ[X]) ∉ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X]) := fun h ↦ by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
  have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq
  rw [Polynomial.coeff_X_one, pow_two, mul_assoc, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_mul_zero] at h1
  exact one_ne_zero h1

private lemma isNoetherian_and_serre_dualNumbers :
    IsNoetherianRing (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) ∧
      (∀ n : ℕ, Module.SatisfiesSerreS n
        (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X]))
        (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X]))) ∧
      ¬ Ring.SatisfiesSerreR 0 (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) := by
  let A := ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])
  have hkrull0 : Ring.KrullDimLE 0 A := by
    refine Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ ?_
    let J' := J.comap (Ideal.Quotient.mk _)
    have hJ'p : J'.IsPrime := hJ.comap _
    have hx : (Polynomial.X : ℚ[X]) ∈ J' := hJ'p.mem_of_pow_mem 2 <| by
      have : Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X]) ≤ J' := by
        rw [← Ideal.mk_ker (I := Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X]))]
        exact Ideal.ker_le_comap _
      exact this (Ideal.subset_span rfl)
    have hXmax : (Ideal.span ({Polynomial.X} : Set ℚ[X])).IsMaximal := by
      rw [show Ideal.span ({Polynomial.X} : Set ℚ[X]) =
        Ideal.span ({Polynomial.X - Polynomial.C 0} : Set ℚ[X]) by simp]
      exact Ideal.Quotient.maximal_of_isField _
        (MulEquiv.isField (Field.toIsField ℚ)
          (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℚ)).toMulEquiv)
    have hJ'eq : J' = Ideal.span ({Polynomial.X} : Set ℚ[X]) :=
      (hXmax.eq_of_le hJ'p.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hx)).symm
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J,
      show J.comap _ = J' from rfl, hJ'eq]
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X, sq Polynomial.X⟩)
  have hS : ∀ n, Module.SatisfiesSerreS n A A :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp
      TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have hnot_red : ¬ _root_.IsReduced A := fun hred ↦ X_notMem_span_X_sq <|
    Ideal.Quotient.eq_zero_iff_mem.mp <| hred.eq_zero _ ⟨2, by
      change Ideal.Quotient.mk _ (Polynomial.X ^ 2) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩
  exact ⟨inferInstance, hS, fun hR0 ↦ hnot_red
    (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr ⟨hR0, hS 1⟩)⟩

/-- Witness 2a (`\label{prop:scheme-serre-witnesses}`(2)): the thickened point
`Spec (ℚ[X] ⧸ (X ^ 2))` is a nonempty Noetherian Cohen--Macaulay affine scheme satisfying `(S_n)`
for all `n : ℕ`, while failing `(R_0)`. -/
theorem satisfiesSerreS_and_not_satisfiesSerreR_zero_Spec_dualNumbers :
    Nonempty (Spec (.of (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])))) ∧
      IsLocallyNoetherian (Spec (.of (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])))) ∧
      (∀ n : ℕ,
        (Spec (.of (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])))).SatisfiesSerreS n) ∧
      ¬ (Spec (.of (ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])))).SatisfiesSerreR 0 := by
  let A := ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])
  obtain ⟨hnoeth, hS, hnotR0⟩ := isNoetherian_and_serre_dualNumbers
  have : IsNoetherianRing (CommRingCat.of A) := hnoeth
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℚ[X]) ∈ _)
    simpa using congrArg (fun p : ℚ[X] ↦ p.coeff 0) hq
  exact ⟨inferInstance, isLocallyNoetherian_Spec.mpr hnoeth,
    fun n ↦ (satisfiesSerreS_Spec_iff _).mpr (hS n),
    fun hR0 ↦ hnotR0 ((satisfiesSerreR_Spec_iff _).mp hR0)⟩

/-- Witness 2b (`[Nontrivial]` negative witness for `(R_0)` with all `(S_n)`): the multi-point
Noetherian affine scheme `Spec ((ℚ[X] ⧸ (X ^ 2)) × ℚ)` is `[Nontrivial]` and satisfies `(S_n)` for
every `n : ℕ`, while failing `(R_0)`. -/
theorem nontrivial_and_satisfiesSerreS_and_not_satisfiesSerreR_zero_Spec_prod :
    Nontrivial (Spec (.of ((ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) × ℚ))) ∧
      IsLocallyNoetherian (Spec (.of ((ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) × ℚ))) ∧
      (∀ n : ℕ,
        (Spec (.of ((ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) × ℚ))).SatisfiesSerreS n) ∧
      ¬ (Spec (.of ((ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])) × ℚ))).SatisfiesSerreR
        0 := by
  let A := ℚ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℚ[X])
  obtain ⟨⟨p₁⟩, -, hSA, hnotRA⟩ := satisfiesSerreS_and_not_satisfiesSerreR_zero_Spec_dualNumbers
  let p₂ : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
  let eqv := PrimeSpectrum.primeSpectrumProd A ℚ
  have hnontriv : Nontrivial (Spec (.of (A × ℚ))) :=
    ⟨eqv.symm (.inl p₁), eqv.symm (.inr p₂), fun h ↦ Sum.inl_ne_inr (eqv.symm.injective h)⟩
  let f := coprodSpec (CommRingCat.of A) (CommRingCat.of ℚ)
  let inl : Spec (.of A) ⟶ Spec (.of A) ⨿ Spec (.of ℚ) := Limits.coprod.inl
  let inr : Spec (.of ℚ) ⟶ Spec (.of A) ⨿ Spec (.of ℚ) := Limits.coprod.inr
  have hnotR : ¬ (Spec (.of (A × ℚ))).SatisfiesSerreR 0 := fun hR ↦
    hnotRA ((hR.of_isOpenImmersion f).of_isOpenImmersion inl)
  have hS : ∀ n : ℕ, (Spec (.of (A × ℚ))).SatisfiesSerreS n := fun n ↦ by
    refine SatisfiesSerreS.of_isOpenImmersion (asIso f).inv fun z ↦ ?_
    rcases (coprodMk (Spec (.of A)) (Spec (.of ℚ))).surjective z with ⟨w | w, rfl⟩
    · rw [coprodMk_inl (Spec (.of A)) (Spec (.of ℚ)) w]
      have := (IsOpenImmersion.iff_isIso_stalkMap (f := inl)).mp inferInstance |>.2 w
      let e₁ := (asIso (inl.stalkMap w)).commRingCatIsoToRingEquiv
      rw [ringKrullDim_eq_of_ringEquiv e₁, depth_self_eq_of_ringEquiv e₁]
      exact hSA n w
    · rw [coprodMk_inr (Spec (.of A)) (Spec (.of ℚ)) w]
      have := (IsOpenImmersion.iff_isIso_stalkMap (f := inr)).mp inferInstance |>.2 w
      let e₂ := (asIso (inr.stalkMap w)).commRingCatIsoToRingEquiv
      rw [ringKrullDim_eq_of_ringEquiv e₂, depth_self_eq_of_ringEquiv e₂]
      exact SatisfiesSerreS.of_isRegular n (Spec (.of ℚ)) w
  exact ⟨hnontriv, isLocallyNoetherian_Spec.mpr inferInstance, hS, hnotR⟩

/-- Witness 3 (`\label{prop:scheme-serre-witnesses}`(3)): the affine line with an embedded point
`Spec (ℚ[X₀, X₁] ⧸ (X₀ ^ 2, X₀ * X₁))` is `[Nontrivial]`, locally Noetherian, and satisfies `(R_0)`,
while failing `(S_1)`. -/
theorem nontrivial_and_satisfiesSerreR_zero_and_not_satisfiesSerreS_one_Spec :
    let B := MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) ℚ))
    Nontrivial (Spec (.of B)) ∧ IsLocallyNoetherian (Spec (.of B)) ∧
      (Spec (.of B)).SatisfiesSerreR 0 ∧ ¬ (Spec (.of B)).SatisfiesSerreS 1 := by
  intro B
  have hnoeth : IsNoetherianRing B := inferInstance
  have : IsNoetherianRing (CommRingCat.of B) := hnoeth
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}
  let mkI : MvPolynomial (Fin 2) ℚ →+* B := Ideal.Quotient.mk I
  let vPoly : Fin 2 → Polynomial ℚ := fun i ↦ if i = 0 then 0 else Polynomial.X
  let evPoly : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C vPoly
  have hI_evPoly : I ≤ RingHom.ker evPoly := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [evPoly, vPoly]
  let φPoly : B →+* Polynomial ℚ := Ideal.Quotient.lift I evPoly hI_evPoly
  let evQ : MvPolynomial (Fin 2) ℚ →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) 0
  have hI_evQ : I ≤ RingHom.ker evQ := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [evQ]
  let φQ : B →+* ℚ := Ideal.Quotient.lift I evQ hI_evQ
  have hP0_prime : (RingHom.ker φPoly).IsPrime := RingHom.ker_isPrime φPoly
  have hnontriv : Nontrivial (Spec (.of B)) := by
    refine ⟨⟨RingHom.ker φPoly, hP0_prime⟩, ⟨RingHom.ker φQ, RingHom.ker_isPrime φQ⟩, fun h ↦ ?_⟩
    have heq : RingHom.ker φPoly = RingHom.ker φQ := congrArg PrimeSpectrum.asIdeal h
    have hyQ : mkI (MvPolynomial.X 1) ∈ RingHom.ker φQ := by change evQ _ = 0; simp [evQ]
    have hy : evPoly (MvPolynomial.X 1) = 0 := (heq.symm ▸ hyQ : mkI _ ∈ RingHom.ker φPoly)
    rw [MvPolynomial.eval₂Hom_X'] at hy; simp [vPoly] at hy
  have hmodX0 (f : MvPolynomial (Fin 2) ℚ) :
      ∃ g : MvPolynomial (Fin 2) ℚ, f - (evPoly f).eval₂ MvPolynomial.C (MvPolynomial.X 1) =
        MvPolynomial.X 0 * g := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp [evPoly]⟩
    | add p q hp hq =>
      obtain ⟨gp, hgp⟩ := hp; obtain ⟨gq, hgq⟩ := hq
      refine ⟨gp + gq, ?_⟩
      simp only [map_add, Polynomial.eval₂_add, mul_add]; linear_combination hgp + hgq
    | mul_X p i hp =>
      obtain ⟨gp, hgp⟩ := hp
      fin_cases i
      · refine ⟨p, ?_⟩
        have hev : evPoly (p * MvPolynomial.X 0) = 0 := by simp [evPoly, vPoly]
        change p * MvPolynomial.X 0 - (evPoly (p * MvPolynomial.X 0)).eval₂ MvPolynomial.C
          (MvPolynomial.X 1) = MvPolynomial.X 0 * p
        rw [hev, Polynomial.eval₂_zero, sub_zero, mul_comm]
      · refine ⟨gp * MvPolynomial.X 1, ?_⟩
        have hev : evPoly (p * MvPolynomial.X 1) = evPoly p * Polynomial.X := by
          simp [evPoly, vPoly]
        change p * MvPolynomial.X 1 - (evPoly (p * MvPolynomial.X 1)).eval₂ MvPolynomial.C
          (MvPolynomial.X 1) = MvPolynomial.X 0 * (gp * MvPolynomial.X 1)
        rw [hev, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        linear_combination hgp * MvPolynomial.X 1
  have hker_eq : RingHom.ker φPoly = Ideal.span {mkI (MvPolynomial.X 0)} := by
    refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_singleton_le_iff_mem _ |>.mpr
      (by change evPoly (MvPolynomial.X 0) = 0; simp [evPoly, vPoly]))
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, hg⟩ := hmodX0 f
    rw [show evPoly f = 0 from hz, Polynomial.eval₂_zero, sub_zero] at hg
    exact Ideal.mem_span_singleton.mpr ⟨mkI g, by rw [← map_mul, ← hg]⟩
  have hP0_le (P : Ideal B) [P.IsPrime] : RingHom.ker φPoly ≤ P := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem]
    refine Ideal.IsPrime.mem_of_pow_mem ‹_› 2 ?_
    rw [show mkI (MvPolynomial.X 0) ^ 2 = 0 by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)]
    exact P.zero_mem
  have hR0 : Ring.SatisfiesSerreR 0 B := by
    rw [Ring.satisfiesSerreR_iff]
    intro P hP hPht
    have hPmin : P ∈ minimalPrimes B := Ideal.height_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hPht)
    have hPeq : P = RingHom.ker φPoly :=
      le_antisymm (hPmin.2 ⟨hP0_prime, bot_le⟩ (hP0_le P)) (hP0_le P)
    have hy_notMem : mkI (MvPolynomial.X 1) ∉ P := by
      rw [hPeq]; change evPoly (MvPolynomial.X 1) ≠ 0; rw [MvPolynomial.eval₂Hom_X']; simp [vPoly]
    have hx0_loc : algebraMap B (Localization.AtPrime P) (mkI (MvPolynomial.X 0)) = 0 := by
      rw [IsLocalization.map_eq_zero_iff P.primeCompl]
      refine ⟨⟨mkI (MvPolynomial.X 1), hy_notMem⟩, ?_⟩
      change mkI (MvPolynomial.X 1) * mkI (MvPolynomial.X 0) = 0
      rw [mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    have hmax_bot : IsLocalRing.maximalIdeal (Localization.AtPrime P) = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
        congrArg (Ideal.map _) (hPeq.trans hker_eq),
        Ideal.map_span, Set.image_singleton, hx0_loc, Ideal.span_singleton_eq_bot]
    let _ : Field (Localization.AtPrime P) :=
      IsField.toField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_bot)
    infer_instance
  have hnot_red : ¬ _root_.IsReduced B := fun hred ↦ by
    have h0 : mkI (MvPolynomial.X 0) = 0 := hred.eq_zero _ ⟨2, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
    let vDual : Fin 2 → Polynomial ℚ := fun i ↦ if i = 0 then Polynomial.X else 0
    let ψ : MvPolynomial (Fin 2) ℚ →+*
        Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)) :=
      (Ideal.Quotient.mk _).comp (MvPolynomial.eval₂Hom Polynomial.C vDual)
    have hIψ : I ≤ RingHom.ker ψ := by
      rw [Ideal.span_le]; rintro _ (rfl | rfl)
      · change Ideal.Quotient.mk _ (MvPolynomial.eval₂Hom Polynomial.C vDual _) = 0
        rw [map_pow, MvPolynomial.eval₂Hom_X', show vDual 0 = Polynomial.X from rfl,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      · change Ideal.Quotient.mk _ (MvPolynomial.eval₂Hom Polynomial.C vDual _) = 0; simp [vDual]
    exact X_notMem_span_X_sq <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
      simpa [ψ, vDual] using hIψ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact ⟨hnontriv, isLocallyNoetherian_Spec.mpr hnoeth,
    (satisfiesSerreR_Spec_iff (.of B)).mpr hR0, fun hS1 ↦ hnot_red
    (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr
      ⟨hR0, (satisfiesSerreS_Spec_iff (.of B)).mp hS1⟩)⟩

/-- Witness 4 (`\label{prop:scheme-serre-witnesses}`(4)): the cuspidal cubic
`Spec Polynomial.cuspidalSubalgebra` is a `[Nontrivial]`, locally Noetherian, Cohen--Macaulay
integral scheme satisfying `(R_0)` and `(S_n)` for every `n : ℕ`, while failing `(R_1)`. -/
theorem nontrivial_and_satisfiesSerreS_and_not_satisfiesSerreR_one_cusp :
    Nontrivial (Spec (.of Polynomial.cuspidalSubalgebra)) ∧
      IsLocallyNoetherian (Spec (.of Polynomial.cuspidalSubalgebra)) ∧
      (Spec (.of Polynomial.cuspidalSubalgebra)).SatisfiesSerreR 0 ∧
      (∀ n : ℕ, (Spec (.of Polynomial.cuspidalSubalgebra)).SatisfiesSerreS n) ∧
      ¬ (Spec (.of Polynomial.cuspidalSubalgebra)).SatisfiesSerreR 1 := by
  let C := Polynomial.cuspidalSubalgebra
  have hfg : Algebra.FiniteType ℚ C := by
    refine ⟨⟨{PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen,
      PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen}, ?_⟩⟩
    apply Subalgebra.map_injective (f := C.val) Subtype.val_injective
    rw [Algebra.map_top, Subalgebra.range_val, ← Algebra.adjoin_image, Finset.coe_insert,
      Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    change Algebra.adjoin ℚ ({(PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen : ℚ[X]),
      (PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen : ℚ[X])} : Set ℚ[X]) = C
    rw [PaperLib.AlgebraicGeometry.Morphisms.coe_cuspidalSqGen,
      PaperLib.AlgebraicGeometry.Morphisms.coe_cuspidalCubeGen]
    exact Polynomial.cuspidalSubalgebra_eq_adjoin.symm
  have hnoeth : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℚ C
  have : IsNoetherianRing (CommRingCat.of C) := hnoeth
  have : IsLocallyNoetherian (Spec (.of C)) := isLocallyNoetherian_Spec.mpr hnoeth
  have : Algebra.IsIntegral C ℚ[X] := .of_finite C ℚ[X]
  have : FaithfulSMul C ℚ[X] :=
    (faithfulSMul_iff_algebraMap_injective C ℚ[X]).mpr Subtype.val_injective
  have hdim_le : Ring.KrullDimLE 1 C := by
    rw [Ring.krullDimLE_iff, ← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (S := ℚ[X])]
    exact Ring.krullDimLE_iff.mp inferInstance
  have hcm : TauCeti.Ring.IsCohenMacaulay C := by
    refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p hp ↦ ?_
    have : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    have : Ring.KrullDimLE 1 (Localization.AtPrime p) := by
      rw [Ring.krullDimLE_iff,
        IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
      exact (Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top).trans
        (Ring.krullDimLE_iff.mp hdim_le)
    exact Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one
  have hS : ∀ n : ℕ, (Spec (.of C)).SatisfiesSerreS n := fun n ↦ (satisfiesSerreS_Spec_iff _).mpr
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hcm n)
  have : IsDomain (CommRingCat.of C) := inferInstanceAs (IsDomain C)
  have : _root_.IsReduced (CommRingCat.of C) := inferInstance
  have hR0 : (Spec (.of C)).SatisfiesSerreR 0 :=
    (satisfiesSerreR_Spec_iff _).mpr _root_.IsReduced.satisfiesSerreR_zero
  have hnot_norm : ¬ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of C)) := by
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff]; intro hic
    let K := FractionRing C
    let z : K := IsLocalization.mk' K PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen
      ⟨PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen,
        mem_nonZeroDivisors_of_ne_zero PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen_ne_zero⟩
    have hz_mul : algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen * z =
        algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen :=
      IsLocalization.mk'_spec' K _ _
    have hsq_ne : algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen ≠ 0 :=
      fun h0 ↦ PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen_ne_zero
        (IsFractionRing.injective C K (h0.trans (map_zero _).symm))
    have hz_sq : z ^ 2 = algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hsq_ne)
      have hrel : PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen ^ 2 =
          PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen ^ 3 :=
        Subtype.ext (by simp; ring)
      calc (algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen) ^ 2 * z ^ 2
          = (algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen) ^ 2 := by
              rw [← mul_pow, hz_mul]
        _ = (algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen) ^ 2 *
              algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen := by
              rw [← map_pow, hrel, map_pow, pow_succ]
    have hz_int : _root_.IsIntegral C z :=
      ⟨Polynomial.X ^ 2 - Polynomial.C PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen,
        Polynomial.monic_X_pow_sub_C _ (by decide),
        by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hz_sq, sub_self]⟩
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp hic hz_int
    have heq := IsFractionRing.injective C K (by rw [map_mul, hr, hz_mul] :
      algebraMap C K (PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen * r) =
        algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen)
    have hrX : r.1 = Polynomial.X := mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) <| by
      rw [show Polynomial.X ^ 2 * r.1 = Polynomial.X ^ 3 by simpa using congrArg Subtype.val heq,
        pow_succ]
    exact Polynomial.X_notMem_cuspidalSubalgebra (hrX ▸ r.2)
  exact ⟨inferInstance, inferInstance, hR0, hS, fun hR1 ↦ hnot_norm
    (isNormalScheme_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr ⟨hR1, hS 2⟩)⟩

end Witnesses

end Scheme

end AlgebraicGeometry
