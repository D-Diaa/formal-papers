module

public import PaperLib.AlgebraicGeometry.Rigid.AffinoidLaurentDescent

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Module
import TauCeti.RingTheory.Affinoid.QuotientNorm

/-!
# Associated Algebraic Module Presheaves and Laurent Module Gluing

For an affinoid $K$-algebra $A$ over a complete nontrivially normed ultrametric field $K$ and an
arbitrary $A$-module $M$ (requiring no finite generation, flatness, or Banach topology), this
module constructs the associated algebraic module presheaf
$U \mapsto \widetilde{M}(U) := \mathcal{O}(U) \otimes_A M$ on classical affinoid subdomains of
$\mathrm{Sp}(A)$, proves global recovery, exactness, and faithfully flat separation on finite
affinoid covers, and establishes Kiehl-type algebraic module gluing on global and relative
two-piece Laurent covers with non-flat torsion and infinitely generated free witnesses over
$T_1(K) = K\langle X_0\rangle$.

## Main declarations

* `TauCeti.AffinoidSubdomain.moduleSections`, `TauCeti.AffinoidSubdomain.moduleRestrict`,
  `TauCeti.AffinoidSubdomain.modulePresheaf`: sections `U.sections ⊗[A] M`, restrictions, and the
  presheaf `(AffinoidSubdomain K A)ᵒᵖ ⥤ ModuleCat.{u} K`.
* `TauCeti.AffinoidSubdomain.modulePresheafMap`,
  `TauCeti.AffinoidSubdomain.comapModuleSectionsLinearEquiv`: functoriality and base change.
* `TauCeti.AffinoidSubdomain.globalModuleSectionsLinearEquiv`,
  `TauCeti.AffinoidSubdomain.mapModuleSections_exact`,
  `TauCeti.AffinoidSubdomain.isSeparatedFor_modulePresheaf_of_covers`: global recovery, exactness,
  and faithfully flat separation.
* `TauCeti.AffinoidSubdomain.existsUnique_moduleRestrict_relLaurentPair`,
  `TauCeti.AffinoidSubdomain.isSheafFor_modulePresheaf_relLaurentPair`: two-piece Laurent gluing.
* `TauCeti.AffinoidSubdomain.not_flat_tateOne_quotient_span_sq`,
  `TauCeti.AffinoidSubdomain.toModuleSections_laurentLe_tateOne_quotient_ne_zero`,
  `TauCeti.AffinoidSubdomain.not_finite_finsupp_tateOne`: $T_1(K)$ witnesses.
-/

public section

open CategoryTheory Opposite TensorProduct MvPowerSeries

namespace TauCeti.AffinoidSubdomain

open PaperLib.AffinoidSubdomain

universe u

section Presheaf

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

/-- Canonical $A$-algebra structure on `U.sections` via `U.toSections` (priority `900` avoids a
diamond with `CommAlgCat`'s $K$-algebra instance when $A = K$). -/
noncomputable instance (priority := 900) instAlgebraSections (U : AffinoidSubdomain K A) :
    Algebra A U.sections := U.toSections.toRingHom.toAlgebra

/-- Scalar tower `K → A → U.sections` induced by compatibility of `U.toSections` with $K$. -/
instance instIsScalarTowerSections (U : AffinoidSubdomain K A) : IsScalarTower K A U.sections :=
  IsScalarTower.of_algebraMap_eq' U.toSections.comp_algebraMap.symm

/-- Algebraic module of sections $\widetilde{M}(U) := \mathcal{O}(U) \otimes_A M$ over $U$. -/
abbrev moduleSections (U : AffinoidSubdomain K A) (M : Type u) [AddCommGroup M] [Module A M] :
    Type u := U.sections ⊗[A] M

/-- Definitional unfolding of `U.moduleSections M` as `U.sections ⊗[A] M`. -/
theorem moduleSections_def (U : AffinoidSubdomain K A) (M : Type u) [AddCommGroup M] [Module A M] :
    U.moduleSections M = (U.sections ⊗[A] M) := (rfl)

/-- Global module augmentation $\eta_{U, M} : M \to \widetilde{M}(U)$, $m \mapsto 1 \otimes_A m$. -/
noncomputable def toModuleSections (U : AffinoidSubdomain K A) (M : Type u)
    [AddCommGroup M] [Module A M] : M →ₗ[A] U.moduleSections M := TensorProduct.mk A U.sections M 1

/-- Definitional unfolding of `U.toModuleSections M` as `TensorProduct.mk A U.sections M 1`. -/
theorem toModuleSections_def (U : AffinoidSubdomain K A) (M : Type u)
    [AddCommGroup M] [Module A M] :
    U.toModuleSections M = TensorProduct.mk A U.sections M 1 := (rfl)

/-- Action of `U.toModuleSections M` on an element `m : M`. -/
@[simp, grind =] theorem toModuleSections_apply (U : AffinoidSubdomain K A) (M : Type u)
    [AddCommGroup M] [Module A M] (m : M) : U.toModuleSections M m = 1 ⊗ₜ[A] m := (rfl)

/-- Coordinate restriction `restrict h` viewed as an $A$-linear map. -/
noncomputable def restrictLinearMap {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    V.sections →ₗ[A] U.sections where
  toFun := restrict h
  map_add' := map_add (restrict h)
  map_smul' a s := by
    change restrict h (V.toSections a * s) = U.toSections a * restrict h s
    rw [map_mul, restrict_toSections]

/-- Underlying function of `restrictLinearMap h` is `restrict h`. -/
@[simp, grind =] theorem restrictLinearMap_apply {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (s : V.sections) : restrictLinearMap h s = restrict h s := (rfl)

/-- Module restriction $\mathrm{res}_{V, U}^M : \widetilde{M}(V) \to \widetilde{M}(U)$ along
$U \le V$, defined as $\mathrm{restrict}_{V, U} \otimes_A \mathrm{id}_M$. -/
noncomputable def moduleRestrict {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u)
    [AddCommGroup M] [Module A M] : V.moduleSections M →ₗ[A] U.moduleSections M :=
  (restrictLinearMap h).rTensor M

/-- Definitional unfolding of `moduleRestrict h M` as `(restrictLinearMap h).rTensor M`. -/
theorem moduleRestrict_def {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u)
    [AddCommGroup M] [Module A M] : moduleRestrict h M = (restrictLinearMap h).rTensor M := (rfl)

/-- Action of `moduleRestrict h M` on a pure tensor `s ⊗ₜ[A] m`. -/
@[simp, grind =] theorem moduleRestrict_tmul {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u)
    [AddCommGroup M] [Module A M] (s : V.sections) (m : M) :
    moduleRestrict h M (s ⊗ₜ[A] m) = restrict h s ⊗ₜ[A] m := (rfl)

/-- Module restriction along the reflexive inclusion `U ≤ U` is the identity map. -/
@[simp] theorem moduleRestrict_refl (U : AffinoidSubdomain K A) (M : Type u)
    [AddCommGroup M] [Module A M] : moduleRestrict (le_refl U) M = LinearMap.id := by
  ext s m; simp

/-- Module restrictions compose contravariantly along chains $U \le V \le W$. -/
@[simp] theorem moduleRestrict_comp {U V W : AffinoidSubdomain K A} (hUV : U ≤ V) (hVW : V ≤ W)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (moduleRestrict hUV M).comp (moduleRestrict hVW M) = moduleRestrict (hUV.trans hVW) M := by
  ext s m; simp [← AlgHom.comp_apply]

/-- Pointwise contravariant functoriality of `moduleRestrict` along `U ≤ V ≤ W`. -/
theorem moduleRestrict_trans {U V W : AffinoidSubdomain K A} (hUV : U ≤ V) (hVW : V ≤ W)
    (M : Type u) [AddCommGroup M] [Module A M] (z : W.moduleSections M) :
    moduleRestrict hUV M (moduleRestrict hVW M z) = moduleRestrict (hUV.trans hVW) M z :=
  DFunLike.congr_fun (moduleRestrict_comp hUV hVW M) z

/-- Module restriction along `U ≤ V` is compatible with the global augmentations
`toModuleSections`. -/
@[grind =] theorem moduleRestrict_toModuleSections {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (M : Type u) [AddCommGroup M] [Module A M] (m : M) :
    moduleRestrict h M (V.toModuleSections M m) = U.toModuleSections M m := by simp

/-- Module restriction along $U \le V$ viewed as a $K$-linear map. -/
noncomputable def moduleRestrictK {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u)
    [AddCommGroup M] [Module A M] : V.moduleSections M →ₗ[K] U.moduleSections M :=
  (moduleRestrict h M).restrictScalars K

/-- Definitional unfolding of `moduleRestrictK h M` as `(moduleRestrict h M).restrictScalars K`. -/
theorem moduleRestrictK_def {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u)
    [AddCommGroup M] [Module A M] :
    moduleRestrictK h M = (moduleRestrict h M).restrictScalars K := (rfl)

/-- Underlying action of `moduleRestrictK h M` agrees with `moduleRestrict h M`. -/
@[simp, grind =] theorem moduleRestrictK_apply {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (M : Type u) [AddCommGroup M] [Module A M] (z : V.moduleSections M) :
    moduleRestrictK h M z = moduleRestrict h M z := (rfl)

/-- Associated algebraic module presheaf $\widetilde{M}$ of $K$-vector spaces on the poset of
affinoid subdomains of $\mathrm{Sp}(A)$, sending $U$ to $\mathcal{O}(U) \otimes_A M$. -/
@[expose] noncomputable def modulePresheaf (M : Type u) [AddCommGroup M] [Module A M] :
    (AffinoidSubdomain K A)ᵒᵖ ⥤ ModuleCat.{u} K where
  obj U := ModuleCat.of K (U.unop.moduleSections M)
  map f := ModuleCat.ofHom (moduleRestrictK (leOfHom f.unop) M)
  map_id _ := by apply ModuleCat.hom_ext; ext z; simp
  map_comp f g := by
    apply ModuleCat.hom_ext; ext z
    simpa using (moduleRestrict_trans (leOfHom g.unop) (leOfHom f.unop) M z).symm

/-- Definitional unfolding of `modulePresheaf M`. -/
theorem modulePresheaf_def (M : Type u) [AddCommGroup M] [Module A M] :
    modulePresheaf (K := K) (A := A) M =
      { obj U := ModuleCat.of K (U.unop.moduleSections M)
        map f := ModuleCat.ofHom (moduleRestrictK (leOfHom f.unop) M)
        map_id _ := by apply ModuleCat.hom_ext; ext z; simp
        map_comp f g := by
          apply ModuleCat.hom_ext; ext z
          simpa using (moduleRestrict_trans (leOfHom g.unop) (leOfHom f.unop) M z).symm } := (rfl)

/-- The underlying type of `(modulePresheaf M).obj (op U)` is `U.moduleSections M`. -/
@[simp] theorem modulePresheaf_obj (M : Type u) [AddCommGroup M] [Module A M]
    (U : AffinoidSubdomain K A) :
    ((modulePresheaf (K := K) M).obj (op U) : Type u) = U.moduleSections M := (rfl)

/-- The linear map underlying `(modulePresheaf M).map (homOfLE h).op` is `moduleRestrictK h M`. -/
@[simp] theorem modulePresheaf_map (M : Type u) [AddCommGroup M] [Module A M]
    {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    ((modulePresheaf (K := K) M).map (homOfLE h).op).hom = moduleRestrictK h M := (rfl)

section Functoriality

variable {M N P : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

/-- Base change of $\psi : M \to N$ to $\mathrm{id}_{\mathcal{O}(U)} \otimes_A \psi$. -/
noncomputable def mapModuleSections (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N) :
    U.moduleSections M →ₗ[U.sections] U.moduleSections N := ψ.baseChange U.sections

/-- Definitional unfolding of `U.mapModuleSections ψ` as `ψ.baseChange U.sections`. -/
theorem mapModuleSections_def (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N) :
    U.mapModuleSections ψ = ψ.baseChange U.sections := (rfl)

/-- Underlying function of `U.mapModuleSections ψ` coincides with `ψ.lTensor U.sections`. -/
theorem coe_mapModuleSections (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N) :
    (U.mapModuleSections ψ : U.moduleSections M → U.moduleSections N) = ψ.lTensor U.sections :=
  (rfl)

/-- Action of `U.mapModuleSections ψ` on a pure tensor `s ⊗ₜ[A] m`. -/
@[simp, grind =] theorem mapModuleSections_tmul (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N)
    (s : U.sections) (m : M) : U.mapModuleSections ψ (s ⊗ₜ[A] m) = s ⊗ₜ[A] ψ m := (rfl)

/-- Base change of the identity map on `M` is the identity map on `U.moduleSections M`. -/
@[simp] theorem mapModuleSections_id (U : AffinoidSubdomain K A) :
    U.mapModuleSections (LinearMap.id : M →ₗ[A] M) = LinearMap.id := LinearMap.baseChange_id

/-- Base change of $A$-linear maps respects composition. -/
@[simp] theorem mapModuleSections_comp (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N)
    (ψ' : N →ₗ[A] P) :
    U.mapModuleSections (ψ'.comp ψ) = (U.mapModuleSections ψ').comp (U.mapModuleSections ψ) :=
  LinearMap.baseChange_comp ψ ψ'

/-- Subdomain localization `U.mapModuleSections ψ` preserves surjective $A$-linear maps. -/
theorem mapModuleSections_surjective (U : AffinoidSubdomain K A) {ψ : M →ₗ[A] N}
    (hψ : Function.Surjective ψ) : Function.Surjective (U.mapModuleSections ψ) := by
  rw [coe_mapModuleSections]; exact LinearMap.lTensor_surjective U.sections hψ

/-- `U.mapModuleSections ψ` viewed as an $A$-linear map `ψ.lTensor U.sections`. -/
noncomputable def mapModuleSectionsA (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N) :
    U.moduleSections M →ₗ[A] U.moduleSections N := ψ.lTensor U.sections

/-- Underlying action of `U.mapModuleSectionsA ψ` agrees with `U.mapModuleSections ψ`. -/
@[simp, grind =] theorem mapModuleSectionsA_apply (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N)
    (z : U.moduleSections M) : U.mapModuleSectionsA ψ z = U.mapModuleSections ψ z := (rfl)

/-- `U.mapModuleSections ψ` viewed as a $K$-linear map. -/
noncomputable def mapModuleSectionsK (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N) :
    U.moduleSections M →ₗ[K] U.moduleSections N := (U.mapModuleSectionsA ψ).restrictScalars K

/-- Underlying action of `U.mapModuleSectionsK ψ` agrees with `U.mapModuleSections ψ`. -/
@[simp, grind =] theorem mapModuleSectionsK_apply (U : AffinoidSubdomain K A) (ψ : M →ₗ[A] N)
    (z : U.moduleSections M) : U.mapModuleSectionsK ψ z = U.mapModuleSections ψ z := (rfl)

/-- Module restriction along `U ≤ V` commutes with `mapModuleSections ψ`. -/
theorem moduleRestrict_mapModuleSections {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (ψ : M →ₗ[A] N) (z : V.moduleSections M) :
    moduleRestrict h N (V.mapModuleSections ψ z) =
      U.mapModuleSections ψ (moduleRestrict h M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Presheaf morphism $\widetilde{\psi} : \widetilde{M} \to \widetilde{N}$ induced by $\psi$. -/
noncomputable def modulePresheafMap (ψ : M →ₗ[A] N) :
    modulePresheaf (K := K) (A := A) M ⟶ modulePresheaf (K := K) (A := A) N where
  app U := ModuleCat.ofHom (U.unop.mapModuleSectionsK ψ)
  naturality _ _ f := by
    apply ModuleCat.hom_ext; ext z
    exact (moduleRestrict_mapModuleSections (leOfHom f.unop) ψ z).symm

/-- Component linear map of `modulePresheafMap ψ` at `U` is `U.mapModuleSectionsK ψ`. -/
theorem modulePresheafMap_def (ψ : M →ₗ[A] N) (U : AffinoidSubdomain K A) :
    ((modulePresheafMap (K := K) (A := A) ψ).app (op U)).hom = U.mapModuleSectionsK ψ := (rfl)

/-- Action of `(modulePresheafMap ψ).app (op U)` on a pure tensor `s ⊗ₜ[A] m`. -/
@[simp, grind =] theorem modulePresheafMap_app_tmul (ψ : M →ₗ[A] N) (U : AffinoidSubdomain K A)
    (s : U.sections) (m : M) :
    (modulePresheafMap (K := K) (A := A) ψ).app (op U) (s ⊗ₜ[A] m) = s ⊗ₜ[A] ψ m := (rfl)

/-- Functoriality of $\psi \mapsto \widetilde{\psi}$ preserves identity morphisms. -/
@[simp] theorem modulePresheafMap_id :
    modulePresheafMap (K := K) (A := A) (LinearMap.id : M →ₗ[A] M) =
      𝟙 (modulePresheaf (K := K) (A := A) M) := by
  apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; ext z
  exact DFunLike.congr_fun U.unop.mapModuleSections_id z

/-- Functoriality of $\psi \mapsto \widetilde{\psi}$ respects composition of $A$-linear maps. -/
@[simp] theorem modulePresheafMap_comp (ψ : M →ₗ[A] N) (ψ' : N →ₗ[A] P) :
    modulePresheafMap (K := K) (A := A) (ψ'.comp ψ) =
      modulePresheafMap (K := K) (A := A) ψ ≫ modulePresheafMap (K := K) (A := A) ψ' := by
  apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; ext z
  exact DFunLike.congr_fun (U.unop.mapModuleSections_comp ψ ψ') z

end Functoriality

/-- **Faithfully flat separation on module sections.** Two sections $s, t \in \widetilde{M}(V)$
agreeing on every member of a finite affinoid cover $\{U_i\}_{i \in \iota}$ of $V$ are equal. -/
theorem moduleSections_ext_of_finite_cover {ι : Type*} [Finite ι] {V : AffinoidSubdomain K A}
    (U : ι → AffinoidSubdomain K A) (hUV : ∀ i, U i ≤ V) (hcover : ∀ x ∈ V, ∃ i, x ∈ U i)
    {M : Type u} [AddCommGroup M] [Module A M] {s t : V.moduleSections M}
    (hst : ∀ i, moduleRestrict (hUV i) M s = moduleRestrict (hUV i) M t) : s = t := by
  classical
  let hReindex := equivShrink.{u} ι
  have : Finite (Shrink.{u} ι) := hReindex.finite_iff.mp ‹Finite ι›
  let _ : Fintype (Shrink.{u} ι) := Fintype.ofFinite (Shrink.{u} ι)
  let U' : Shrink.{u} ι → AffinoidSubdomain K A := fun j ↦ U (hReindex.symm j)
  have hU'V : ∀ j, U' j ≤ V := fun j ↦ hUV (hReindex.symm j)
  have hcov' : ∀ x ∈ V, ∃ j, x ∈ U' j := fun x hx ↦
    let ⟨i, hi⟩ := hcover x hx; ⟨hReindex i, by simpa [U'] using hi⟩
  let B : Type u := V.sections; let C : Type u := ∀ j : Shrink.{u} ι, (U' j).sections
  let _ : ∀ j, Algebra B (U' j).sections := fun j ↦ (restrict (hU'V j)).toRingHom.toAlgebra
  have _ : ∀ j, IsScalarTower A B (U' j).sections := fun j ↦
    IsScalarTower.of_algebraMap_eq fun a ↦ (restrict_toSections (hU'V j) a).symm
  have halg : algebraMap B C = RingHom.pi fun j ↦ (restrict (hU'V j)).toRingHom := by ext b j; rfl
  have _ : Module.FaithfullyFlat B C :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (halg ▸ faithfullyFlat_pi_restrict U' hU'V hcov')
  let ePi := TensorProduct.piLeft B (V.moduleSections M) fun j ↦ ((U' j).sections : Type u)
  let eCancel := fun j ↦ AlgebraTensorModule.cancelBaseChange A B (U' j).sections (U' j).sections M
  have hcomm : ∀ (z : V.moduleSections M) (j : Shrink.{u} ι),
      eCancel j (ePi (1 ⊗ₜ[B] z) j) = moduleRestrict (hU'V j) M z := fun z j ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      have h1 : (1 : C) j = (1 : (U' j).sections) := rfl
      rw [show ePi ((1 : C) ⊗ₜ[B] (b ⊗ₜ[A] m)) j = (1 : (U' j).sections) ⊗ₜ[B] (b ⊗ₜ[A] m) by
        simp [ePi, h1]]
      change (algebraMap B (U' j).sections b • (1 : (U' j).sections)) ⊗ₜ[A] m =
        restrict (hU'V j) b ⊗ₜ[A] m
      rw [Algebra.smul_def, mul_one]; rfl
    | add _ _ hx hy => rw [tmul_add, map_add, Pi.add_apply, map_add, hx, hy, map_add]
  have hzero : (1 : C) ⊗ₜ[B] (s - t) = 0 := by
    apply ePi.injective; rw [map_zero]; ext j; apply (eCancel j).injective
    rw [Pi.zero_apply, map_zero, tmul_sub, map_sub, Pi.sub_apply, map_sub, hcomm s j, hcomm t j,
      hst (hReindex.symm j), sub_self]
  exact sub_eq_zero.mp ((Module.FaithfullyFlat.one_tmul_eq_zero_iff
    (R := B) (M := V.moduleSections M) (A := C) (s - t)).mp hzero)

/-- **Separatedness of $\widetilde{M}$ on presieves containing a finite affinoid cover.** -/
theorem isSeparatedFor_modulePresheaf_of_finite_cover {ι : Type*} [Finite ι]
    {V : AffinoidSubdomain K A} (U : ι → AffinoidSubdomain K A) (hUV : ∀ i, U i ≤ V)
    (hcover : ∀ x ∈ V, ∃ i, x ∈ U i) (M : Type u) [AddCommGroup M] [Module A M]
    (R : Presieve V) (hR : ∀ i, R (homOfLE (hUV i))) :
    Presieve.IsSeparatedFor (modulePresheaf (K := K) M ⋙ forget (ModuleCat.{u} K)) R :=
  fun _ _ _ hs ht ↦ moduleSections_ext_of_finite_cover U hUV hcover fun i ↦
    (hs _ (hR i)).trans (ht _ (hR i)).symm

private noncomputable def sectionsLinearEquivOfMap {U : AffinoidSubdomain K A} {B : Type u}
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hB : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) (U : Set (MaximalSpectrum A))) :
    U.sections ≃ₗ[A] B :=
  (AlgEquiv.ofRingEquiv (f := (U.sectionsAlgEquiv hB).toRingEquiv) fun a ↦ by
    change U.sectionsAlgEquiv hB (U.toSections a) = IsScalarTower.toAlgHom K A B a
    exact U.sectionsAlgEquiv_toSections hB a).toLinearEquiv

private theorem rTensor_eq_of_sectionsAlgEquiv {U V : AffinoidSubdomain K A} (hUV : U ≤ V)
    {B C : Type u} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [CommRing C] [Algebra K C] [Algebra A C] [IsScalarTower K A C]
    (hB : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) (V : Set (MaximalSpectrum A)))
    (hC : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A C) (U : Set (MaximalSpectrum A)))
    (ψ : B →ₐ[A] C) {M : Type u} [AddCommGroup M] [Module A M] (z : V.moduleSections M) :
    ψ.toLinearMap.rTensor M (LinearEquiv.rTensor M (sectionsLinearEquivOfMap hB) z) =
      LinearEquiv.rTensor M (sectionsLinearEquivOfMap hC) (moduleRestrict hUV M z) := by
  have sq := sectionsAlgEquiv_restrict hUV hB hC (ψ.restrictScalars K) (AlgHom.ext ψ.commutes)
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    have hr := DFunLike.congr_fun sq r
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at hr
    exact congrArg (· ⊗ₜ[A] m) hr.symm
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Presheaf

section SectionsFact

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- Every subdomain coordinate algebra `V.sections` carries `Fact (IsAffinoidAlgebra K _)`. -/
instance instFactIsAffinoidAlgebraSections (V : AffinoidSubdomain K A) :
    Fact (IsAffinoidAlgebra K V.sections) := ⟨V.isAffinoidAlgebra⟩

end SectionsFact

section Affinoid

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- Global module sections over $\top = \mathrm{Sp}(A)$ canonically recover $M$ as an $A$-module. -/
noncomputable def globalModuleSectionsLinearEquiv (M : Type u) [AddCommGroup M] [Module A M] :
    (⊤ : AffinoidSubdomain K A).moduleSections M ≃ₗ[A] M :=
  (LinearEquiv.rTensor M
    { toFun := globalSectionsAlgEquiv hA.out, invFun := (globalSectionsAlgEquiv hA.out).symm
      left_inv := (globalSectionsAlgEquiv hA.out).left_inv
      right_inv := (globalSectionsAlgEquiv hA.out).right_inv, map_add' := map_add _
      map_smul' a s := by
        change globalSectionsAlgEquiv hA.out ((univ hA.out).toSections a * s) = _
        rw [map_mul, globalSectionsAlgEquiv_toSections]; rfl }).trans (TensorProduct.lid A M)

/-- Action of `globalModuleSectionsLinearEquiv M` on a pure tensor `s ⊗ₜ[A] m`. -/
@[simp, grind =] theorem globalModuleSectionsLinearEquiv_tmul (M : Type u)
    [AddCommGroup M] [Module A M] (s : (⊤ : AffinoidSubdomain K A).sections) (m : M) :
    globalModuleSectionsLinearEquiv (K := K) M (s ⊗ₜ[A] m) =
      globalSectionsAlgEquiv hA.out s • m := (rfl)

/-- Applying `globalModuleSectionsLinearEquiv M` to the global augmentation recovers `m`. -/
@[grind =] theorem globalModuleSectionsLinearEquiv_toModuleSections (M : Type u)
    [AddCommGroup M] [Module A M] (m : M) :
    globalModuleSectionsLinearEquiv (K := K) M
      ((⊤ : AffinoidSubdomain K A).toModuleSections M m) = m := by
  rw [toModuleSections_apply, globalModuleSectionsLinearEquiv_tmul, map_one, one_smul]

/-- The inverse of `globalModuleSectionsLinearEquiv M` is
`(⊤ : AffinoidSubdomain K A).toModuleSections M`. -/
@[simp] theorem globalModuleSectionsLinearEquiv_symm (M : Type u) [AddCommGroup M] [Module A M] :
    (globalModuleSectionsLinearEquiv (K := K) (A := A) M).symm.toLinearMap =
      (⊤ : AffinoidSubdomain K A).toModuleSections M := by
  ext m; apply (globalModuleSectionsLinearEquiv (K := K) (A := A) M).injective
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    globalModuleSectionsLinearEquiv_toModuleSections]

/-- Global elements of $M$ are uniquely determined by their images across any finite affinoid
cover $\{U_i\}_{i \in \iota}$ of $\mathrm{Sp}(A)$. -/
theorem toModuleSections_ext_of_finite_cover {ι : Type*} [Finite ι]
    (U : ι → AffinoidSubdomain K A) (hcover : ∀ x : MaximalSpectrum A, ∃ i, x ∈ U i)
    {M : Type u} [AddCommGroup M] [Module A M] {m₁ m₂ : M}
    (hm : ∀ i, (U i).toModuleSections M m₁ = (U i).toModuleSections M m₂) : m₁ = m₂ := by
  rw [← globalModuleSectionsLinearEquiv_toModuleSections (K := K) (A := A) M m₁,
    ← globalModuleSectionsLinearEquiv_toModuleSections (K := K) (A := A) M m₂]
  exact congrArg _ (moduleSections_ext_of_finite_cover U (fun _ ↦ le_top) (fun x _ ↦ hcover x)
    fun i ↦ by simpa using hm i)

/-- Over the empty affinoid subdomain $\bot = \emptyset$, $\widetilde{M}(\bot) = 0$. -/
theorem subsingleton_moduleSections_empty (M : Type u) [AddCommGroup M] [Module A M] :
    Subsingleton ((⊥ : AffinoidSubdomain K A).moduleSections M) := by
  have : Subsingleton (⊥ : AffinoidSubdomain K A).sections := subsingleton_sections_empty hA.out
  have hzero : ∀ z : (⊥ : AffinoidSubdomain K A).moduleSections M, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s _ => rw [Subsingleton.elim s 0, zero_tmul]
    | add _ _ hu hv => rw [hu, hv, add_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- For every affinoid subdomain $U \subseteq \mathrm{Sp}(A)$, `U.sections` is flat over $A$. -/
instance instModuleFlatSections (U : AffinoidSubdomain K A) : Module.Flat A U.sections :=
  RingHom.flat_algebraMap_iff.mp (U.isAffinoidSubdomainMap.flat hA.out)

/-- Subdomain localization $M \mapsto \widetilde{M}(U)$ preserves injective $A$-linear maps. -/
theorem mapModuleSections_injective (U : AffinoidSubdomain K A)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {ψ : M →ₗ[A] N} (hψ : Function.Injective ψ) :
    Function.Injective (U.mapModuleSections ψ) := by
  rw [coe_mapModuleSections]; exact Module.Flat.lTensor_preserves_injective_linearMap ψ hψ

/-- **Exactness of subdomain localization.** $M \mapsto \widetilde{M}(U)$ preserves exactness of
arbitrary composable $A$-linear pairs $M' \to M \to M''$. -/
theorem mapModuleSections_exact (U : AffinoidSubdomain K A)
    {M' M M'' : Type u} [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
    [AddCommGroup M''] [Module A M''] {f : M' →ₗ[A] M} {g : M →ₗ[A] M''}
    (hfg : Function.Exact f g) :
    Function.Exact (U.mapModuleSections f) (U.mapModuleSections g) :=
  Module.Flat.lTensor_exact U.sections hfg

/-- Every `weakGTopology` covering family is separated for $\widetilde{M}$. -/
theorem isSeparatedFor_modulePresheaf_of_covers {V : AffinoidSubdomain K A}
    {S : Set (AffinoidSubdomain K A)} (hS : weakGTopology.Covers V S)
    (M : Type u) [AddCommGroup M] [Module A M] :
    Presieve.IsSeparatedFor (modulePresheaf (K := K) M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve V S) := by
  rw [weakGTopology_covers_iff] at hS; obtain ⟨hSV, R, hRS, hfin, hcov⟩ := hS
  have : Finite R := hfin
  refine isSeparatedFor_modulePresheaf_of_finite_cover (fun U : R ↦ U.1)
    (fun U ↦ hSV U.1 (hRS U.2)) ?_ M (GTopology.coverPresieve V S) fun U ↦
      (GTopology.coverPresieve_apply S _).mpr (hRS U.2)
  intro x hx
  have hx' : x ∈ ⋃₀ ((fun W : AffinoidSubdomain K A ↦ (W : Set (MaximalSpectrum A))) '' R) :=
    hcov.symm ▸ (hx : x ∈ (V : Set (MaximalSpectrum A)))
  rcases Set.mem_sUnion.mp hx' with ⟨_, ⟨W, hWR, rfl⟩, hxW⟩; exact ⟨⟨W, hWR⟩, hxW⟩

/-- Restriction along $U \le V$ represents `U.comap V.toSections` over `V.sections`. -/
theorem isAffinoidSubdomainMap_restrict_comap {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    IsAffinoidSubdomainMap (restrict h)
      ((U.comap V.toSections : AffinoidSubdomain K V.sections) :
        Set (MaximalSpectrum V.sections)) :=
  (coe_comap U V.toSections).symm ▸ isAffinoidSubdomainMap_restrict h

/-- **Relative base-change equivalence on module sections.** For $U \le V$, viewing $U$ as
`U.comap V.toSections` on $\mathrm{Sp}(\mathcal{O}(V))$ identifies
$\mathcal{O}(U_{\mathcal{O}(V)}) \otimes_{\mathcal{O}(V)} (\mathcal{O}(V) \otimes_A M)$
$K$-linearly with $\mathcal{O}(U) \otimes_A M$. -/
noncomputable def comapModuleSectionsLinearEquiv {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (U.comap V.toSections).moduleSections (V.moduleSections M) ≃ₗ[K] U.moduleSections M :=
  let _ : Algebra V.sections U.sections := (restrict h).toRingHom.toAlgebra
  have : IsScalarTower A V.sections U.sections :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (restrict_toSections h a).symm
  let eAlg : (U.comap V.toSections).sections ≃ₐ[V.sections] U.sections :=
    AlgEquiv.ofRingEquiv
      (f := ((U.comap V.toSections).sectionsAlgEquiv
        (isAffinoidSubdomainMap_restrict_comap h)).toRingEquiv)
      (sectionsAlgEquiv_toSections (U.comap V.toSections) (isAffinoidSubdomainMap_restrict_comap h))
  ((LinearEquiv.rTensor (V.sections ⊗[A] M) eAlg.toLinearEquiv).restrictScalars K).trans
    ((AlgebraTensorModule.cancelBaseChange A V.sections U.sections U.sections M).restrictScalars K)

/-- Action of `comapModuleSectionsLinearEquiv h M` on a nested pure tensor
`r ⊗ₜ[V.sections] (s ⊗ₜ[A] m)`. -/
@[simp, grind =] theorem comapModuleSectionsLinearEquiv_tmul {U V : AffinoidSubdomain K A}
    (h : U ≤ V) (M : Type u) [AddCommGroup M] [Module A M]
    (r : (U.comap V.toSections).sections) (s : V.sections) (m : M) :
    comapModuleSectionsLinearEquiv h M (r ⊗ₜ[V.sections] (s ⊗ₜ[A] m)) =
      (restrict h s * (U.comap V.toSections).sectionsAlgEquiv
        (isAffinoidSubdomainMap_restrict_comap h) r) ⊗ₜ[A] m := (rfl)

/-- Action of `(comapModuleSectionsLinearEquiv h M).symm` on a pure tensor `u ⊗ₜ[A] m`. -/
@[simp, grind =] theorem comapModuleSectionsLinearEquiv_symm_tmul {U V : AffinoidSubdomain K A}
    (h : U ≤ V) (M : Type u) [AddCommGroup M] [Module A M] (u : U.sections) (m : M) :
    (comapModuleSectionsLinearEquiv h M).symm (u ⊗ₜ[A] m) =
      ((U.comap V.toSections).sectionsAlgEquiv (isAffinoidSubdomainMap_restrict_comap h)).symm u
        ⊗ₜ[V.sections] (1 ⊗ₜ[A] m) := (rfl)

/-- On `1 ⊗ₜ[V.sections] z`, `comapModuleSectionsLinearEquiv h M` agrees with
`moduleRestrict h M z`. -/
@[simp, grind =] theorem comapModuleSectionsLinearEquiv_one_tmul
    {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u) [AddCommGroup M] [Module A M]
    (z : V.moduleSections M) :
    comapModuleSectionsLinearEquiv h M (1 ⊗ₜ[V.sections] z) = moduleRestrict h M z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m => rw [comapModuleSectionsLinearEquiv_tmul, map_one, mul_one, moduleRestrict_tmul]
  | add _ _ hx hy => rw [tmul_add, map_add, hx, hy, map_add]

/-- Composing `comapModuleSectionsLinearEquiv h M` with the relative augmentation agrees with
`moduleRestrict h M`. -/
@[grind =] theorem comapModuleSectionsLinearEquiv_toModuleSections
    {U V : AffinoidSubdomain K A} (h : U ≤ V) (M : Type u) [AddCommGroup M] [Module A M]
    (z : V.moduleSections M) :
    comapModuleSectionsLinearEquiv h M
      ((U.comap V.toSections).toModuleSections (V.moduleSections M) z) = moduleRestrict h M z := by
  simp

/-- `comapModuleSectionsLinearEquiv` intertwines relative module restriction on
$\mathrm{Sp}(\mathcal{O}(V))$ with `moduleRestrict` on $\mathrm{Sp}(A)$. -/
theorem comapModuleSectionsLinearEquiv_moduleRestrict {U W V : AffinoidSubdomain K A}
    (hUW : U ≤ W) (hWV : W ≤ V) (M : Type u) [AddCommGroup M] [Module A M]
    (z : (W.comap V.toSections).moduleSections (V.moduleSections M)) :
    comapModuleSectionsLinearEquiv (hUW.trans hWV) M
      (moduleRestrict (comap_mono hUW V.toSections) (V.moduleSections M) z) =
      moduleRestrict hUW M (comapModuleSectionsLinearEquiv hWV M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      have hsq := DFunLike.congr_fun (sectionsAlgEquiv_restrict (comap_mono hUW V.toSections)
        (isAffinoidSubdomainMap_restrict_comap hWV)
        (isAffinoidSubdomainMap_restrict_comap (hUW.trans hWV))
        (restrict hUW) (restrict_comp hUW hWV)) r
      rw [moduleRestrict_tmul, comapModuleSectionsLinearEquiv_tmul,
        comapModuleSectionsLinearEquiv_tmul, moduleRestrict_tmul]
      exact congrArg (· ⊗ₜ[A] m) <| by
        rw [map_mul, ← AlgHom.comp_apply, restrict_comp]; exact congrArg (_ * ·) hsq
    | add _ _ hx hy => rw [tmul_add, map_add, map_add, hx, hy, map_add, map_add]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **Algebraic module gluing on the global two-piece Laurent cover.** For any affinoid $K$-algebra
$A$ (retaining nilpotents, with no chosen norm), any $A$-module $M$, and any $f \in A$, compatible
sections $s_1 \in \widetilde{M}(U_{\le}(f))$ and $s_2 \in \widetilde{M}(U_{\ge}(f))$ agreeing in
$\widetilde{M}(U_{\le}(f) \sqcap U_{\ge}(f))$ come from a unique element $m \in M$. -/
theorem existsUnique_toModuleSections_laurentPair (f : A)
    {M : Type u} [AddCommGroup M] [Module A M]
    (s₁ : (laurentLe f : AffinoidSubdomain K A).moduleSections M)
    (s₂ : (laurentGe f : AffinoidSubdomain K A).moduleSections M)
    (h : moduleRestrict (inf_le_left : (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f ≤ _) M
        s₁ =
      moduleRestrict (inf_le_right : (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f ≤ _) M
        s₂) :
    ∃! m : M, (laurentLe f : AffinoidSubdomain K A).toModuleSections M m = s₁ ∧
      (laurentGe f : AffinoidSubdomain K A).toModuleSections M m = s₂ := by
  let _ := hA.out.residueNormedCommRing; let _ := hA.out.residueNormedAlgebra
  have := hA.out.isUltrametricDist_residueNormedCommRing
  have := hA.out.completeSpace_residueNormedCommRing
  have hDom : ∀ {m n : ℕ} (g : Fin m → A) (h : Fin n → A) (U : AffinoidSubdomain K A)
      (hU : ∀ x : MaximalSpectrum A,
        x ∈ U ↔ (∀ i, pointNorm K x (g i) ≤ 1) ∧ ∀ j, 1 ≤ pointNorm K x (h j)),
      IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A (LaurentFraction g h))
        (U : Set (MaximalSpectrum A)) := fun g h U hU ↦ by
    convert LaurentFraction.isAffinoidSubdomainMap hA.out using 1
    ext x; simpa [mem_laurentDomain] using hU x
  have hLe := hDom (fun _ : Fin 1 ↦ f) Fin.elim0 (laurentLe f) fun x ↦ by simp
  have hGe := hDom Fin.elim0 (fun _ : Fin 1 ↦ f) (laurentGe f) fun x ↦ by simp
  have hOv := hDom (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f) (laurentLe f ⊓ laurentGe f) fun x ↦ by
    simp [le_antisymm_iff]
  let eLe := LinearEquiv.rTensor M (sectionsLinearEquivOfMap hLe)
  let eGe := LinearEquiv.rTensor M (sectionsLinearEquivOfMap hGe)
  let eOv := LinearEquiv.rTensor M (sectionsLinearEquivOfMap hOv)
  have hcompat := ((rTensor_eq_of_sectionsAlgEquiv inf_le_left hLe hOv (LaurentCover.leToOverlap f)
    s₁).trans (congrArg eOv h)).trans
    (rTensor_eq_of_sectionsAlgEquiv inf_le_right hGe hOv (LaurentCover.geToOverlap f) s₂).symm
  have hUnitLe : ∀ m : M, eLe ((laurentLe f : AffinoidSubdomain K A).toModuleSections M m) =
      1 ⊗ₜ[A] m := fun m ↦ congrArg (· ⊗ₜ[A] m) (map_one ((laurentLe f).sectionsAlgEquiv hLe))
  have hUnitGe : ∀ m : M, eGe ((laurentGe f : AffinoidSubdomain K A).toModuleSections M m) =
      1 ⊗ₜ[A] m := fun m ↦ congrArg (· ⊗ₜ[A] m) (map_one ((laurentGe f).sectionsAlgEquiv hGe))
  obtain ⟨m, hm, huniq⟩ :=
    LaurentCover.existsUnique_module_gluing M hA.out f (eLe s₁) (eGe s₂) hcompat
  rw [LaurentCover.moduleAugmentation_apply, Prod.mk.injEq] at hm
  refine ⟨m, ⟨eLe.injective ((hUnitLe m).trans hm.1), eGe.injective ((hUnitGe m).trans hm.2)⟩,
    fun n ⟨hn₁, hn₂⟩ ↦ huniq n ?_⟩
  change LaurentCover.moduleAugmentation M f n = (eLe s₁, eGe s₂)
  rw [LaurentCover.moduleAugmentation_apply, Prod.mk.injEq]
  exact ⟨(hUnitLe n).symm.trans (congrArg eLe hn₁), (hUnitGe n).symm.trans (congrArg eGe hn₂)⟩

/-- **Algebraic module gluing on relative two-piece Laurent covers.** For every affinoid subdomain
$V \subseteq \mathrm{Sp}(A)$, $f \in \mathcal{O}(V)$, and $A$-module $M$, compatible sections on
`V.relLaurentLe f` and `V.relLaurentGe f` glue uniquely to a section in `V.moduleSections M`. -/
theorem existsUnique_moduleRestrict_relLaurentPair (V : AffinoidSubdomain K A) (f : V.sections)
    {M : Type u} [AddCommGroup M] [Module A M]
    (s₁ : (relLaurentLe V f).moduleSections M) (s₂ : (relLaurentGe V f).moduleSections M)
    (h : moduleRestrict (inf_le_left : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) M s₁ =
      moduleRestrict (inf_le_right : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) M s₂) :
    ∃! s : V.moduleSections M, moduleRestrict (relLaurentLe_le V f) M s = s₁ ∧
      moduleRestrict (relLaurentGe_le V f) M s = s₂ := by
  have hinj := V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
  have hLeComap : (laurentLe f : AffinoidSubdomain K _) = (relLaurentLe V f).comap V.toSections :=
    SetLike.coe_injective <| by
      rw [coe_comap, coe_relLaurentLe, coe_laurentLe]; exact (Set.preimage_image_eq _ hinj).symm
  have hGeComap : (laurentGe f : AffinoidSubdomain K _) = (relLaurentGe V f).comap V.toSections :=
    SetLike.coe_injective <| by
      rw [coe_comap, coe_relLaurentGe, coe_laurentGe]; exact (Set.preimage_image_eq _ hinj).symm
  have hOvComap : (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f =
      (relLaurentLe V f ⊓ relLaurentGe V f).comap V.toSections := by
    rw [comap_inf, hLeComap, hGeComap]
  let tr : ∀ {U : AffinoidSubdomain K A} {W : AffinoidSubdomain K V.sections}
      (hU : U ≤ V) (hw : W = U.comap V.toSections),
      W.moduleSections (V.moduleSections M) ≃ₗ[K] U.moduleSections M := fun hU hw ↦
    ({ moduleRestrictK (le_of_eq hw.symm) (V.moduleSections M) with
       invFun := moduleRestrictK (le_of_eq hw) (V.moduleSections M)
       left_inv := fun z ↦ by simp [moduleRestrict_trans]
       right_inv := fun z ↦ by simp [moduleRestrict_trans] } :
      _ ≃ₗ[K] _).trans (comapModuleSectionsLinearEquiv hU M)
  let eLe := tr (relLaurentLe_le V f) hLeComap; let eGe := tr (relLaurentGe_le V f) hGeComap
  let eOv := tr (inf_le_left.trans (relLaurentLe_le V f)) hOvComap
  have hUnit : ∀ {U : AffinoidSubdomain K A} {W : AffinoidSubdomain K V.sections}
      (hU : U ≤ V) (hw : W = U.comap V.toSections) (z : V.moduleSections M),
      tr hU hw (W.toModuleSections (V.moduleSections M) z) = moduleRestrict hU M z :=
    fun hU hw z ↦ by
      change comapModuleSectionsLinearEquiv hU M (moduleRestrict (le_of_eq hw.symm) _ _) = _
      rw [moduleRestrict_toModuleSections, comapModuleSectionsLinearEquiv_toModuleSections]
  have hSq : ∀ {U : AffinoidSubdomain K A} {W : AffinoidSubdomain K V.sections}
      (hU : U ≤ V) (hw : W = U.comap V.toSections) (h1 : relLaurentLe V f ⊓ relLaurentGe V f ≤ U)
      (h2 : (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f ≤ W)
      (u : W.moduleSections (V.moduleSections M)),
      eOv (moduleRestrict h2 (V.moduleSections M) u) = moduleRestrict h1 M (tr hU hw u) :=
    fun hU hw h1 h2 u ↦ by
      change comapModuleSectionsLinearEquiv _ M
        (moduleRestrict (le_of_eq hOvComap.symm) _ (moduleRestrict h2 _ u)) = moduleRestrict h1 M
          (comapModuleSectionsLinearEquiv hU M (moduleRestrict (le_of_eq hw.symm) _ u))
      rw [moduleRestrict_trans, ← comapModuleSectionsLinearEquiv_moduleRestrict h1 hU M,
        moduleRestrict_trans]
  have hcompat : moduleRestrict (inf_le_left : (laurentLe f : AffinoidSubdomain K _) ⊓ _ ≤ _)
      (V.moduleSections M) (eLe.symm s₁) =
      moduleRestrict (inf_le_right : (laurentLe f : AffinoidSubdomain K _) ⊓ _ ≤ _)
        (V.moduleSections M) (eGe.symm s₂) := eOv.injective <| by
    rw [hSq (relLaurentLe_le V f) hLeComap inf_le_left inf_le_left (eLe.symm s₁),
      hSq (relLaurentGe_le V f) hGeComap inf_le_right inf_le_right (eGe.symm s₂),
      eLe.apply_symm_apply, eGe.apply_symm_apply, h]
  obtain ⟨s, ⟨hs₁, hs₂⟩, huniq⟩ := existsUnique_toModuleSections_laurentPair (K := K)
    (A := V.sections) f (eLe.symm s₁) (eGe.symm s₂) hcompat
  refine ⟨s, ⟨?_, ?_⟩, fun t ⟨ht₁, ht₂⟩ ↦ huniq t ⟨?_, ?_⟩⟩
  · rw [← hUnit (relLaurentLe_le V f) hLeComap s, hs₁, eLe.apply_symm_apply]
  · rw [← hUnit (relLaurentGe_le V f) hGeComap s, hs₂, eGe.apply_symm_apply]
  · exact eLe.injective <| by rw [hUnit (relLaurentLe_le V f) hLeComap t, ht₁, eLe.apply_symm_apply]
  · exact eGe.injective <| by rw [hUnit (relLaurentGe_le V f) hGeComap t, ht₂, eGe.apply_symm_apply]

/-- **Categorical sheaf condition for $\widetilde{M}$ on relative two-piece Laurent covers.** -/
theorem isSheafFor_modulePresheaf_relLaurentPair (V : AffinoidSubdomain K A) (f : V.sections)
    (M : Type u) [AddCommGroup M] [Module A M] :
    Presieve.IsSheafFor (modulePresheaf (K := K) M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}) := by
  intro x hx
  have hcov : ∀ p ∈ V, p ∈ relLaurentLe V f ∨ p ∈ relLaurentGe V f := fun p hp ↦
    Set.mem_union _ _ _ |>.mp <|
      (coe_relLaurentLe_union_relLaurentGe V f).symm ▸ (hp : p ∈ (V : Set _))
  have hsep : Presieve.IsSeparatedFor (modulePresheaf (K := K) M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}) := by
    refine isSeparatedFor_modulePresheaf_of_finite_cover (ι := Bool)
      (fun b ↦ cond b (relLaurentLe V f) (relLaurentGe V f))
      (fun b ↦ by cases b <;> [exact relLaurentGe_le V f; exact relLaurentLe_le V f])
      (fun p hp ↦ (hcov p hp).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)) M _ ?_
    intro b; cases b <;> simp
  have hf₁ : GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}
      (homOfLE (relLaurentLe_le V f)) := by simp
  have hf₂ : GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}
      (homOfLE (relLaurentGe_le V f)) := by simp
  have hcompat := @hx _ _ _ (homOfLE (inf_le_left : relLaurentLe V f ⊓ relLaurentGe V f ≤ _))
    (homOfLE (inf_le_right : relLaurentLe V f ⊓ relLaurentGe V f ≤ _)) _ _ hf₁ hf₂
    (Subsingleton.elim _ _)
  obtain ⟨s, hs₁, hs₂⟩ :=
    (existsUnique_moduleRestrict_relLaurentPair V f (x _ hf₁) (x _ hf₂) hcompat).exists
  have hamalg : x.IsAmalgamation s := fun W g hg ↦ by
    rcases (GTopology.coverPresieve_apply _ g).mp hg with rfl | rfl
    · obtain rfl : g = homOfLE (relLaurentLe_le V f) := Subsingleton.elim _ _; exact hs₁
    · obtain rfl : g = homOfLE (relLaurentGe_le V f) := Subsingleton.elim _ _; exact hs₂
  exact ⟨s, hamalg, fun t ht ↦ hsep x t s ht hamalg⟩

/-- **Categorical sheaf condition for $\widetilde{M}$ on global two-piece Laurent covers.** -/
theorem isSheafFor_modulePresheaf_laurentPair (f : A) (M : Type u) [AddCommGroup M] [Module A M] :
    Presieve.IsSheafFor (modulePresheaf (K := K) M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve ⊤ {laurentLe f, laurentGe f}) := by
  simpa only [top_relLaurentLe_toSections, top_relLaurentGe_toSections] using
    isSheafFor_modulePresheaf_relLaurentPair (⊤ : AffinoidSubdomain K A)
      ((⊤ : AffinoidSubdomain K A).toSections f) M

end Affinoid

private abbrev T1 (K : Type u) [NormedField K] [IsUltrametricDist K] : Type u :=
  IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))

section TateAlgebraWitness

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private noncomputable def tateOneX : T1 K := ⟨X 0, isRestricted_X _ 0⟩

private theorem tateOneX_ne_zero : (tateOneX : T1 K) ≠ 0 := fun h ↦
  one_ne_zero <| by
    simpa only [Function.comp_apply, tateOneX, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.coeff_zero_one, Subring.coe_zero, map_zero] using
      congrArg (MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ) ∘ MvPowerSeries.pderiv 0 ∘ Subtype.val) h

private theorem tateOneX_not_mem_span_sq :
    (tateOneX : T1 K) ∉ Ideal.span {(tateOneX : T1 K) ^ 2} := by
  rw [Ideal.mem_span_singleton]; rintro ⟨q, hq⟩
  have hval : (X 0 : MvPowerSeries (Fin 1) K) = X 0 ^ 2 * q.1 := by
    simpa [tateOneX, Subring.coe_pow] using congrArg Subtype.val hq
  have hd := congrArg (MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ) ∘ MvPowerSeries.pderiv 0) hval
  simp only [Function.comp_apply, MvPowerSeries.pderiv_X_self, MvPowerSeries.coeff_zero_one,
    Derivation.leibniz, pow_two, smul_eq_mul, mul_one, map_add] at hd
  rw [mul_assoc, MvPowerSeries.coeff_zero_X_mul, zero_add, mul_add, map_add,
    mul_comm q.1 (X 0), MvPowerSeries.coeff_zero_X_mul, add_zero] at hd
  exact one_ne_zero hd

/-- On $T_1(K) = K\langle X_0\rangle$, the residue class of $X_0$ in $T_1(K) / (X_0^2)$ is
nonzero. -/
theorem tateOne_quotient_mk_X_ne_zero :
    Ideal.Quotient.mk (Ideal.span {((⟨X 0, isRestricted_X _ 0⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) ^ 2)})
      ⟨X 0, isRestricted_X _ 0⟩ ≠ 0 :=
  fun h ↦ tateOneX_not_mem_span_sq (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- The torsion quotient module $T_1(K) / (X_0^2)$ is not flat over $T_1(K)$. -/
theorem not_flat_tateOne_quotient_span_sq :
    ¬ Module.Flat (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))
      (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) ⧸
        Ideal.span {((⟨X 0, isRestricted_X _ 0⟩ :
          IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) ^ 2)}) := by
  intro hFlat; let I : Ideal (T1 K) := Ideal.span {(tateOneX : T1 K) ^ 2}
  have : Module.Flat (T1 K) (T1 K ⧸ I) := hFlat
  refine tateOne_quotient_mk_X_ne_zero
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (R := T1 K) (M := T1 K ⧸ I)
      (mem_nonZeroDivisors_of_ne_zero (tateOneX_ne_zero (K := K))) ?_)
  change Ideal.Quotient.mk I (tateOneX * tateOneX) = (tateOneX : T1 K) • (0 : T1 K ⧸ I)
  rw [smul_zero, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

/-- The direct sum $M_\infty = \bigoplus_{k \in \mathbb{N}} T_1(K)$ is not finitely generated over
$T_1(K)$. -/
theorem not_finite_finsupp_tateOne :
    ¬ Module.Finite (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))
      (ℕ →₀ IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  fun _ ↦ Module.Finite.not_linearIndependent_of_infinite (R := T1 K) (M := ℕ →₀ T1 K) _
    (Finsupp.basisSingleOne : Module.Basis ℕ (T1 K) (ℕ →₀ T1 K)).linearIndependent

end TateAlgebraWitness

section TateLaurentWitness

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateModuleGluing {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

private theorem exists_bool_mem_laurentPair_tateOne (g : T1 K) (x : MaximalSpectrum (T1 K)) :
    ∃ b : Bool, x ∈ (cond b (laurentLe (K := K) g) (laurentGe (K := K) g) :
      AffinoidSubdomain K (T1 K)) :=
  (Set.mem_union _ _ _ |>.mp <| (coe_laurentLe_union_laurentGe (K := K) g).symm ▸
    Set.mem_univ x).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)

/-- On $T_1(K) = K\langle X_0\rangle$ with $g = c^{-1} X_0$, the residue class of $X_0$ in
$T_1(K) / (X_0^2)$ restricts to $0$ on `laurentGe g` because $X_0$ is invertible in
$\mathcal{O}(U_{\ge}(g))$ (nonempty for $0 < \|c\| \le 1$ by `bot_lt_laurentGe_tate_scaledX`). -/
theorem toModuleSections_laurentGe_tateOne_quotient_eq_zero (c : K) :
    let X₀ : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨X 0, isRestricted_X _ 0⟩
    let g := algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ * X₀
    let M_tor := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) ⧸ Ideal.span {X₀ ^ 2}
    (laurentGe g : AffinoidSubdomain K _).toModuleSections M_tor
      (Ideal.Quotient.mk (Ideal.span {X₀ ^ 2}) X₀) = 0 := by
  intro X₀ g M_tor; let U : AffinoidSubdomain K (T1 K) := laurentGe g
  have hUnit : IsUnit (U.toSections X₀) := by
    rw [U.isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero]; intro y hy
    have hyU : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections y ∈ U :=
      U.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩
    rw [mem_laurentGe] at hyU
    have hpt := (U.isAffinoidAlgebra.pointNorm_maximalSpectrumComap U.toSections y X₀).trans hy
    have hg0 : pointNorm K (U.isAffinoidAlgebra.maximalSpectrumComap U.toSections y) g = 0 := by
      rw [show g = c⁻¹ • X₀ by rw [Algebra.smul_def], MaximalSpectrum.pointNorm_smul, hpt, mul_zero]
    exact absurd (hg0 ▸ hyU : (1 : ℝ) ≤ 0) (by norm_num)
  obtain ⟨u, hu⟩ := hUnit; let m₀ : M_tor := Ideal.Quotient.mk (Ideal.span {X₀ ^ 2}) X₀
  have hsq : X₀ ^ 2 • m₀ = 0 := by
    change Ideal.Quotient.mk (Ideal.span {X₀ ^ 2}) (X₀ ^ 2 * X₀) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h1 : (1 : U.sections) = X₀ ^ 2 • ↑(u⁻¹ ^ 2) := by
    change (1 : U.sections) = U.toSections (X₀ ^ 2) * ↑(u⁻¹ ^ 2)
    rw [map_pow, ← hu, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow]
  change (1 : U.sections) ⊗ₜ[T1 K] m₀ = 0; rw [h1, TensorProduct.smul_tmul, hsq, tmul_zero]

/-- On $T_1(K) = K\langle X_0\rangle$ with $g = c^{-1} X_0$, the residue class of $X_0$ in
$T_1(K) / (X_0^2)$ restricts nontrivially to `laurentLe g` (proper nonempty for $0 < \|c\| < 1$). -/
theorem toModuleSections_laurentLe_tateOne_quotient_ne_zero (c : K) :
    let X₀ : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨X 0, isRestricted_X _ 0⟩
    let g := algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ * X₀
    let M_tor := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) ⧸ Ideal.span {X₀ ^ 2}
    (laurentLe g : AffinoidSubdomain K _).toModuleSections M_tor
      (Ideal.Quotient.mk (Ideal.span {X₀ ^ 2}) X₀) ≠ 0 := by
  intro X₀ g M_tor hLe
  have hGe := toModuleSections_laurentGe_tateOne_quotient_eq_zero (K := K) c
  refine tateOne_quotient_mk_X_ne_zero (toModuleSections_ext_of_finite_cover (K := K) (A := T1 K)
    (M := M_tor) (fun b : Bool ↦ cond b (laurentLe g) (laurentGe g))
    (exists_bool_mem_laurentPair_tateOne g) fun b ↦ ?_)
  cases b <;> [simpa using hGe; simpa using hLe]

/-- Every basis vector $e_k$ of $M_\infty = \bigoplus_{k \in \mathbb{N}} T_1(K)$ is nonzero and has
nonzero joint restriction on any two-piece Laurent cover $\{U_{\le}(g), U_{\ge}(g)\}$. -/
theorem toModuleSections_laurentPair_finsupp_single_ne_zero
    (g : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) (k : ℕ) :
    let M_inf := ℕ →₀ IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
    Finsupp.single k (1 : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) ≠ 0 ∧
      ((laurentLe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k 1),
        (laurentGe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k 1)) ≠
        (0, 0) := by
  intro M_inf
  have he : Finsupp.single k (1 : T1 K) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨he, fun hpair ↦ he ?_⟩; rw [Prod.mk.injEq] at hpair
  refine toModuleSections_ext_of_finite_cover (K := K) (A := T1 K) (M := M_inf)
    (fun b : Bool ↦ cond b (laurentLe g) (laurentGe g))
    (exists_bool_mem_laurentPair_tateOne g) fun b ↦ ?_
  cases b <;> [simpa using hpair.2; simpa using hpair.1]

/-- Distinct basis vectors $e_{k_1}, e_{k_2}$ ($k_1 \ne k_2$) of
$M_\infty = \bigoplus_{k \in \mathbb{N}} T_1(K)$ have distinct joint restrictions on any two-piece
Laurent cover $\{U_{\le}(g), U_{\ge}(g)\}$. -/
theorem toModuleSections_laurentPair_finsupp_single_ne
    (g : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    let M_inf := ℕ →₀ IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
    ((laurentLe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k₁ 1),
      (laurentGe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k₁ 1)) ≠
    ((laurentLe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k₂ 1),
      (laurentGe g : AffinoidSubdomain K _).toModuleSections M_inf (Finsupp.single k₂ 1)) := by
  intro M_inf hpair; rw [Prod.mk.injEq] at hpair
  have heq : Finsupp.single k₁ (1 : T1 K) = Finsupp.single k₂ 1 :=
    toModuleSections_ext_of_finite_cover (K := K) (A := T1 K) (M := M_inf)
      (fun b : Bool ↦ cond b (laurentLe g) (laurentGe g))
      (exists_bool_mem_laurentPair_tateOne g) fun b ↦ by cases b <;> [exact hpair.2; exact hpair.1]
  have happ := DFunLike.congr_fun heq k₁
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk] at happ; exact one_ne_zero happ

end TateLaurentWitness

end TauCeti.AffinoidSubdomain
