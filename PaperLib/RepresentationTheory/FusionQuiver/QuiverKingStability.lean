module

public import PaperLib.AlgebraicGeometry.Stability.QuiverKing
public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import PaperLib.RepresentationTheory.Quiver.Brick
public import PaperLib.RepresentationTheory.Quiver.Quotient
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Simple
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RepresentationTheory.Quiver.Symmetrify

import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Data.Fintype.Option
import TauCeti.CategoryTheory.Exact.ExtensionClosed
import TauCeti.CategoryTheory.ObjectProperty

/-!
# Abelian Subcategories of King Semistable and Polystable Quiver Representations

This module develops the abelian wide full subcategory `Quiver.KingSemistableRep k Q θ` of
pointwise finite-dimensional King `θ`-semistable quiver representations (including the zero
representation), characterizes its simple objects as King `θ`-stable representations and its
finite-biproduct semisimple objects as King `θ`-polystable representations, and constructs
non-degenerate separating witnesses over `ℚ` on the Kronecker quiver.

## Main declarations

* `Quiver.IsKingSemistableZero`, `Quiver.kingSemistableObjProp`, `Quiver.KingSemistableRep`:
  finite-dimensional King `θ`-semistable representations (including the zero representation)
  and their abelian wide full subcategory in `TauCeti.QuiverRep k Q`.
* `Quiver.simple_iff_isKingStable`, `Quiver.KingSemistableRep.isBrick_of_simple`,
  `Quiver.KingSemistableRep.isIso_of_ne_zero`: characterization of simple objects as King
  `θ`-stable representations and Schur's lemma in `KingSemistableRep k Q θ`.
* `Quiver.IsKingPolystable`, `Quiver.isKingPolystable_iff_semisimple`: characterization of King
  `θ`-polystable representations as finite biproducts of simple objects in
  `KingSemistableRep k Q θ`.
* `Quiver.exists_kingSemistableRep_rat_witness`: non-degenerate witness over `ℚ` exhibiting
  a nonzero simple object and a non-simple polystable object in `KingSemistableRep`.
-/

public section

noncomputable section

namespace Quiver

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators ZeroObject

universe u v w t m

/-! ### 1. Abelian Subcategory of King `θ`-Semistable Representations -/

section KingSemistableCategory

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Fintype Q]

/-- King `θ`-semistability allowing the zero representation: `M` is pointwise
finite-dimensional, `kingPairing θ ⊤ = 0`, and `kingPairing θ N ≤ 0` for all `N : QuiverSubrep M`.
-/
@[expose] def IsKingSemistableZero (θ : Q → ℤ) (M : QuiverRep.{u, v, w, t} k Q) : Prop :=
  IsFinDim k Q M ∧ kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧
    ∀ N : QuiverSubrep M, kingPairing θ N ≤ 0

/-- Definitional unfolding of `Quiver.IsKingSemistableZero`. -/
theorem isKingSemistableZero_def (θ : Q → ℤ) (M : QuiverRep.{u, v, w, t} k Q) :
    IsKingSemistableZero θ M =
      (IsFinDim k Q M ∧ kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧
        ∀ N : QuiverSubrep M, kingPairing θ N ≤ 0) :=
  rfl

private theorem kingPairing_eq_zero_of_isZero {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsZero M) (N : QuiverSubrep M) : kingPairing θ N = 0 := by
  rw [kingPairing_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have ha : IsZero (M.obj ((Paths.of Q).obj a)) := hM.obj ((Paths.of Q).obj a)
  have hsub : Subsingleton (M.obj ((Paths.of Q).obj a)) := ModuleCat.subsingleton_of_isZero ha
  have hsubN : Subsingleton (N.toSubmodule a) :=
    ⟨fun x y ↦ Subtype.ext (@Subsingleton.elim _ hsub x.1 y.1)⟩
  simp [Module.finrank_zero_of_subsingleton]

/-- Characterization of `Quiver.IsKingSemistableZero`: `M` is pointwise finite-dimensional and
either zero or King `θ`-semistable. -/
@[grind =] theorem isKingSemistableZero_iff {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q} :
    IsKingSemistableZero θ M ↔ IsFinDim k Q M ∧ (IsZero M ∨ IsKingSemistable θ M) := by
  refine ⟨fun ⟨hfd, htop, hle⟩ ↦ ⟨hfd, ?_⟩, ?_⟩
  · by_cases hpos : 0 < (⊤ : QuiverSubrep M).totalDim
    · exact Or.inr ⟨hpos, htop, hle⟩
    · have hzero : (⊤ : QuiverSubrep M).totalDim = 0 := Nat.eq_zero_of_not_pos hpos
      rw [QuiverSubrep.totalDim_top] at hzero
      have hdim : dimVector M = 0 := funext fun a ↦
        (Finset.sum_eq_zero_iff.mp hzero) a (Finset.mem_univ a)
      exact Or.inl (isZero_of_dimVector_eq_zero (fun i ↦ (isFinDim_iff.mp hfd) i) hdim)
  · rintro ⟨hfd, hzero | hss⟩
    · exact ⟨hfd, kingPairing_eq_zero_of_isZero hzero ⊤,
        fun N ↦ (kingPairing_eq_zero_of_isZero hzero N).le⟩
    · exact ⟨hfd, hss.2.1, hss.2.2⟩

/-- Pointwise finite-dimensionality extracted from `Quiver.IsKingSemistableZero`. -/
theorem IsKingSemistableZero.isFinDim {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (h : IsKingSemistableZero θ M) : IsFinDim k Q M :=
  h.1

/-- Total pairing vanishing extracted from `Quiver.IsKingSemistableZero`. -/
theorem IsKingSemistableZero.kingPairing_top {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (h : IsKingSemistableZero θ M) : kingPairing θ (⊤ : QuiverSubrep M) = 0 :=
  h.2.1

/-- Subrepresentation pairing bound extracted from `Quiver.IsKingSemistableZero`. -/
theorem IsKingSemistableZero.kingPairing_nonpos {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (h : IsKingSemistableZero θ M) (N : QuiverSubrep M) : kingPairing θ N ≤ 0 :=
  h.2.2 N

/-- Any zero representation is `IsKingSemistableZero` for every weight `θ`. -/
theorem IsKingSemistableZero.of_isZero (θ : Q → ℤ) {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsZero M) : IsKingSemistableZero θ M :=
  isKingSemistableZero_iff.mpr
    ⟨isFinDim_iff.mpr fun v ↦
      have := ModuleCat.subsingleton_of_isZero (hM.obj v)
      inferInstance,
     Or.inl hM⟩

/-- The zero representation `0 : QuiverRep k Q` satisfies `IsKingSemistableZero θ` for every `θ`.
-/
@[simp] theorem isKingSemistableZero_zero (θ : Q → ℤ) :
    IsKingSemistableZero θ (0 : QuiverRep.{u, v, w, t} k Q) :=
  IsKingSemistableZero.of_isZero θ (Limits.isZero_zero _)

/-- Every pointwise finite-dimensional King `θ`-semistable representation satisfies
`Quiver.IsKingSemistableZero`. -/
theorem isKingSemistableZero_of_isKingSemistable {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (hfd : IsFinDim k Q M) (hss : IsKingSemistable θ M) : IsKingSemistableZero θ M :=
  ⟨hfd, hss.2.1, hss.2.2⟩

/-- Isomorphism invariance of `Quiver.IsKingSemistableZero` along `e : M ≅ M'`. -/
theorem isKingSemistableZero_congr {θ : Q → ℤ} {M M' : QuiverRep.{u, v, w, t} k Q}
    (e : M ≅ M') : IsKingSemistableZero θ M ↔ IsKingSemistableZero θ M' := by
  have htop : QuiverSubrep.mapIso e ⊤ = ⊤ := OrderIso.map_top (QuiverSubrep.mapIso e)
  have hp : kingPairing θ (⊤ : QuiverSubrep M) = kingPairing θ (⊤ : QuiverSubrep M') := by
    rw [← htop, kingPairing_mapIso]
  refine ⟨fun h ↦ ⟨h.isFinDim.of_iso e, hp.symm.trans h.kingPairing_top, fun N' ↦ ?_⟩,
    fun h ↦ ⟨h.isFinDim.of_iso e.symm, hp.trans h.kingPairing_top, fun N ↦ ?_⟩⟩
  · simpa only [kingPairing_mapIso] using h.kingPairing_nonpos (QuiverSubrep.mapIso e.symm N')
  · simpa only [kingPairing_mapIso] using h.kingPairing_nonpos (QuiverSubrep.mapIso e N)

private theorem kingPairing_top_toQuiverRep {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (N : QuiverSubrep M) :
    kingPairing θ (⊤ : QuiverSubrep N.toQuiverRep) = kingPairing θ N := by
  rw [kingPairing_top, kingPairing_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dimVector_apply, Paths.of_obj]
  rfl

private theorem kingPairing_map_of_mono {θ : Q → ℤ} {M M' : QuiverRep.{u, v, w, t} k Q}
    {f : M ⟶ M'} [Mono f] (N : QuiverSubrep M) :
    kingPairing θ (QuiverSubrep.map f N) = kingPairing θ N := by
  rw [kingPairing_def, kingPairing_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmono : Mono (f.app ((Paths.of Q).obj a)) := inferInstance
  have hinj : Function.Injective (f.app a).hom := (ModuleCat.mono_iff_injective _).mp hmono
  rw [QuiverSubrep.toSubmodule_map]
  rw [LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (f.app a).hom hinj (N.toSubmodule a)).symm]

private theorem kingPairing_comap_of_shortExact {θ : Q → ℤ}
    {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (N : QuiverSubrep S.X₂) :
    kingPairing θ (QuiverRep.kerSubrep (N.ι ≫ S.g)) =
      kingPairing θ (QuiverSubrep.comap S.f N) := by
  rw [kingPairing_def, kingPairing_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let _ : Mono S.f := hS.mono_f
  have hmono : Mono (S.f.app ((Paths.of Q).obj a)) := inferInstance
  have hinj : Function.Injective (S.f.app a).hom := (ModuleCat.mono_iff_injective _).mp hmono
  have hex : (S.map ((evaluation (Paths Q) (ModuleCat k)).obj ((Paths.of Q).obj a))).Exact :=
    (hS.map_of_exact _).exact
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have hzero : ∀ x : S.X₁.obj ((Paths.of Q).obj a),
      (S.g.app a).hom ((S.f.app a).hom x) = 0 := fun x ↦ by
    have hcomp : (S.f ≫ S.g).app a = 0 := by rw [S.zero]; rfl
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
  have hker_iff : ∀ y : N.toSubmodule a,
      y ∈ (QuiverRep.kerSubrep (N.ι ≫ S.g)).toSubmodule a ↔
        (S.g.app a).hom y.1 = 0 := fun y ↦ by
    have hι : (N.ι.app a).hom y = y.1 := N.ι_app_apply a y
    have hmem : y ∈ (QuiverRep.kerSubrep (N.ι ≫ S.g)).toSubmodule a ↔
        ((N.ι ≫ S.g).app a).hom y = 0 :=
      Submodule.ext_iff.mp (QuiverRep.toSubmodule_kerSubrep (N.ι ≫ S.g) a) y
    rw [hmem]
    change (S.g.app a).hom ((N.ι.app a).hom y) = 0 ↔ _
    rw [hι]
  let φ : (QuiverSubrep.comap S.f N).toSubmodule a →ₗ[k]
      (QuiverRep.kerSubrep (N.ι ≫ S.g)).toSubmodule a :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨(S.f.app a).hom x, by
            rw [QuiverSubrep.toSubmodule_comap, Submodule.mem_comap] at hx
            exact hx⟩,
          (hker_iff _).mpr (hzero x)⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add _ x.1 y.1))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (map_smul _ c x.1)) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hinj ?_), fun ⟨⟨y, hyN⟩, hyker⟩ ↦ ?_⟩
    · exact congrArg (fun z : (QuiverRep.kerSubrep (N.ι ≫ S.g)).toSubmodule a ↦ z.1.1) hxy
    · have hyker1 : y ∈ LinearMap.ker (S.g.app a).hom :=
        LinearMap.mem_ker.mpr ((hker_iff ⟨y, hyN⟩).mp hyker)
      have hyrng : y ∈ LinearMap.range (S.f.app a).hom := by
        change y ∈ LinearMap.range
          (S.map ((evaluation (Paths Q) (ModuleCat k)).obj ((Paths.of Q).obj a))).f.hom
        rw [hex]
        exact hyker1
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hyrng
      refine ⟨⟨x, ?_⟩, Subtype.ext (Subtype.ext hx)⟩
      rw [QuiverSubrep.toSubmodule_comap, Submodule.mem_comap]
      change (S.f.app a).hom x ∈ N.toSubmodule a
      rw [hx]
      exact hyN
  rw [(LinearEquiv.ofBijective φ hbij).finrank_eq]

/-- Closure of `Quiver.IsKingSemistableZero` under short exact sequences in `QuiverRep k Q`. -/
theorem isKingSemistableZero_of_shortExact {θ : Q → ℤ}
    {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (h₁ : IsKingSemistableZero θ S.X₁) (h₃ : IsKingSemistableZero θ S.X₃) :
    IsKingSemistableZero θ S.X₂ := by
  have hfd2 : IsFinDim k Q S.X₂ := by
    have hext := (ExactStructure.isExtensionClosed_abelian_iff (IsFinDim k Q)).mp
      (IsFinDim.isExtensionClosed k Q)
    exact hext.prop_X₂_of_shortExact hS h₁.isFinDim h₃.isFinDim
  have hdim : dimVector S.X₂ = dimVector S.X₁ + dimVector S.X₃ :=
    dimVector_add_of_shortExact hS
      (fun i ↦ (isFinDim_iff.mp h₁.isFinDim) i)
      (fun i ↦ (isFinDim_iff.mp h₃.isFinDim) i)
  have htop : kingPairing θ (⊤ : QuiverSubrep S.X₂) = 0 := by
    rw [kingPairing_top, hdim]
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [← kingPairing_top, ← kingPairing_top, h₁.kingPairing_top, h₃.kingPairing_top, add_zero]
  refine ⟨hfd2, htop, fun N ↦ ?_⟩
  have hNfd : IsFinDim k Q N.toQuiverRep := hfd2.of_mono N.ι
  have hadd := kingPairing_top_eq_kerSubrep_add_imSubrep θ hNfd (N.ι ≫ S.g)
  rw [kingPairing_top_toQuiverRep, kingPairing_comap_of_shortExact hS N] at hadd
  have hle1 := h₁.kingPairing_nonpos (QuiverSubrep.comap S.f N)
  have hle3 := h₃.kingPairing_nonpos (QuiverRep.imSubrep (N.ι ≫ S.g))
  omega

end KingSemistableCategory

/-- The `ObjectProperty` of `QuiverRep k Q` selecting `IsKingSemistableZero θ M`. -/
@[expose] def kingSemistableObjProp (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    [Fintype Q] (θ : Q → ℤ) : ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ IsKingSemistableZero θ M

/-- Definitional unfolding of `Quiver.kingSemistableObjProp`. -/
theorem kingSemistableObjProp_def (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    [Fintype Q] (θ : Q → ℤ) :
    kingSemistableObjProp.{u, v, w, t} k Q θ = fun M ↦ IsKingSemistableZero θ M :=
  rfl

/-- The abelian wide full subcategory of `QuiverRep k Q` consisting of King `θ`-semistable
representations (including the zero representation). -/
abbrev KingSemistableRep (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    [Fintype Q] (θ : Q → ℤ) :=
  (kingSemistableObjProp.{u, v, w, t} k Q θ).FullSubcategory

section KingSemistableAbelian

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Fintype Q]

/-- Membership in `Quiver.kingSemistableObjProp`. -/
@[grind =] theorem mem_kingSemistableObjProp_iff {θ : Q → ℤ}
    {M : QuiverRep.{u, v, w, t} k Q} :
    kingSemistableObjProp k Q θ M ↔ IsKingSemistableZero θ M :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderIsomorphisms where
  of_iso e h := (isKingSemistableZero_congr e).mp h

instance instContainsZeroKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, isKingSemistableZero_zero θ⟩

instance instIsClosedUnderExtensionsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := isKingSemistableZero_of_shortExact hS h₁ h₃

instance instIsClosedUnderBinaryProductsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hX hY ↦
    (kingSemistableObjProp.{u, v, w, t} k Q θ).prop_biprod hX hY

instance instIsClosedUnderFiniteProductsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

private noncomputable def kernelForkOfKerSubrep {M₁ M₂ : QuiverRep.{u, v, w, t} k Q}
    (f : M₁ ⟶ M₂) : KernelFork f :=
  KernelFork.ofι (QuiverRep.kerSubrep f).ι (by rw [← QuiverRep.le_kerSubrep_iff_comp_eq_zero])

private noncomputable def isLimitKernelForkOfKerSubrep {M₁ M₂ : QuiverRep.{u, v, w, t} k Q}
    (f : M₁ ⟶ M₂) : IsLimit (kernelForkOfKerSubrep f) :=
  KernelFork.IsLimit.ofι _ (by rw [← QuiverRep.le_kerSubrep_iff_comp_eq_zero])
    (fun {Z} g hg ↦
      ({ app := fun a ↦ (by
          change Q at a
          refine ModuleCat.ofHom
            ((g.app a).hom.codRestrict ((QuiverRep.kerSubrep f).toSubmodule a) fun x ↦ ?_)
          rw [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker]
          have h0 : (g ≫ f).app a = 0 := by rw [hg]; rfl
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) x)
         naturality := fun {a b} p ↦ by
          change Q at a b
          refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
          have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.naturality p)) x
          simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
          change ((g.app b).hom ((Z.map p).hom x)) =
            (((QuiverRep.kerSubrep f).toQuiverRep.map p).hom
              ⟨(g.app a).hom x, by
                rw [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker]
                have h0 : (g ≫ f).app a = 0 := by rw [hg]; rfl
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) x⟩).1
          rw [(QuiverRep.kerSubrep f).coe_toQuiverRep_map_apply p _]
          exact hnat } : Z ⟶ (QuiverRep.kerSubrep f).toQuiverRep))
    (fun {Z} g hg ↦ by
      refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      exact (QuiverRep.kerSubrep f).ι_app_apply a _)
    (fun {Z} g hg m hm ↦ by
      refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      have hι : ((QuiverRep.kerSubrep f).ι.app a).hom ((m.app a).hom x) =
          ((m.app a).hom x).1 :=
        (QuiverRep.kerSubrep f).ι_app_apply a _
      have hm_app := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hm a)) x
      exact hι.symm.trans hm_app)

private lemma kingPairing_kerSubrep_imSubrep_eq_zero {θ : Q → ℤ}
    {M₁ M₂ : QuiverRep.{u, v, w, t} k Q} (h₁ : IsKingSemistableZero θ M₁)
    (h₂ : IsKingSemistableZero θ M₂) (f : M₁ ⟶ M₂) :
    kingPairing θ (QuiverRep.kerSubrep f) = 0 ∧ kingPairing θ (QuiverRep.imSubrep f) = 0 := by
  have hadd := kingPairing_top_eq_kerSubrep_add_imSubrep θ h₁.isFinDim f
  rw [h₁.kingPairing_top] at hadd
  have hk_le : kingPairing θ (QuiverRep.kerSubrep f) ≤ 0 :=
    h₁.kingPairing_nonpos (QuiverRep.kerSubrep f)
  have hi_le : kingPairing θ (QuiverRep.imSubrep f) ≤ 0 :=
    h₂.kingPairing_nonpos (QuiverRep.imSubrep f)
  exact ⟨by omega, by omega⟩

/-- The kernel of a morphism between King `θ`-semistable-or-zero representations is
King `θ`-semistable-or-zero. -/
theorem isKingSemistableZero_ker {θ : Q → ℤ}
    {M₁ M₂ : QuiverRep.{u, v, w, t} k Q} (h₁ : IsKingSemistableZero θ M₁)
    (h₂ : IsKingSemistableZero θ M₂) (f : M₁ ⟶ M₂) :
    IsKingSemistableZero θ (QuiverRep.kerSubrep f).toQuiverRep := by
  have hk_zero : kingPairing θ (QuiverRep.kerSubrep f) = 0 :=
    (kingPairing_kerSubrep_imSubrep_eq_zero h₁ h₂ f).1
  refine ⟨h₁.isFinDim.of_mono (QuiverRep.kerSubrep f).ι, ?_, fun L ↦ ?_⟩
  · rw [kingPairing_top_toQuiverRep, hk_zero]
  · rw [← kingPairing_map_of_mono (f := (QuiverRep.kerSubrep f).ι) L]
    exact h₁.kingPairing_nonpos (QuiverSubrep.map (QuiverRep.kerSubrep f).ι L)

instance instIsClosedUnderKernelsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderKernels where
  kernels_le := by
    rintro X ⟨f, kf, hkf, h₁, h₂⟩
    have hiso : kf.pt ≅ (QuiverRep.kerSubrep f).toQuiverRep :=
      IsLimit.conePointUniqueUpToIso hkf (isLimitKernelForkOfKerSubrep f)
    exact (isKingSemistableZero_congr hiso).mpr (isKingSemistableZero_ker h₁ h₂ f)

private noncomputable def isColimitCokernelCoforkOfImSubrep
    {M₁ M₂ : QuiverRep.{u, v, w, t} k Q} (f : M₁ ⟶ M₂)
    (hw : f ≫ (QuiverRep.imSubrep f).mkQ = 0) :
    IsColimit (CokernelCofork.ofπ (QuiverRep.imSubrep f).mkQ hw) :=
  let I := QuiverRep.imSubrep f
  let p : M₁ ⟶ I.toQuiverRep := (QuiverRep.kerSubrep f).mkQ ≫ (QuiverRep.quotientKerIsoIm f).hom
  have hp_epi : Epi p := epi_comp _ _
  have hfac : p ≫ I.ι = f := by
    dsimp only [p, I]
    rw [Category.assoc, QuiverRep.mkQ_quotientKerIsoIm_hom_ι]
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg ↦
      have hIg : I.ι ≫ g = 0 := (cancel_epi p).mp (by rw [← Category.assoc, hfac, hg, comp_zero])
      have hle : I ≤ QuiverRep.kerSubrep g := (QuiverRep.le_kerSubrep_iff_comp_eq_zero I g).mpr hIg
      I.descQ g hle)
    (fun {Z} g hg ↦ QuiverSubrep.mkQ_comp_descQ I g _)
    (fun {Z} g hg m hm ↦ QuiverSubrep.descQ_unique _ hm)

private theorem kingPairing_comap_mkQ {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (I : QuiverSubrep M) (L : QuiverSubrep I.quotientRep) :
    kingPairing θ (QuiverSubrep.comap I.mkQ L) = kingPairing θ I + kingPairing θ L := by
  rw [kingPairing_def, kingPairing_def, kingPairing_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfinM : FiniteDimensional k (M.obj ((Paths.of Q).obj a)) := (isFinDim_iff.mp hM) a
  have hmem_I : ∀ x : M.obj ((Paths.of Q).obj a),
      x ∈ I.toSubmodule a ↔ (I.mkQ.app ((Paths.of Q).obj a)).hom x = 0 := fun x ↦ by
    rw [I.mkQ_app]
    exact (Submodule.Quotient.mk_eq_zero (I.toSubmodule a)).symm
  have hmem_K : ∀ x : M.obj ((Paths.of Q).obj a),
      x ∈ (QuiverSubrep.comap I.mkQ L).toSubmodule a ↔
        (I.mkQ.app ((Paths.of Q).obj a)).hom x ∈ L.toSubmodule a := fun x ↦
    Submodule.ext_iff.mp (QuiverSubrep.toSubmodule_comap I.mkQ L a) x
  have hIK : I.toSubmodule a ≤ (QuiverSubrep.comap I.mkQ L).toSubmodule a := fun x hx ↦
    (hmem_K x).mpr (by rw [(hmem_I x).mp hx]; exact zero_mem _)
  let q : (QuiverSubrep.comap I.mkQ L).toSubmodule a →ₗ[k] L.toSubmodule a :=
    { toFun := fun x ↦ ⟨(I.mkQ.app ((Paths.of Q).obj a)).hom x.1, (hmem_K x.1).mp x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  have hq_surj : Function.Surjective q := fun ⟨y, hy⟩ ↦ by
    have hepi : Function.Surjective (I.mkQ.app ((Paths.of Q).obj a)).hom :=
      (ModuleCat.epi_iff_surjective (I.mkQ.app ((Paths.of Q).obj a))).mp inferInstance
    obtain ⟨x, hx⟩ := hepi y
    exact ⟨⟨x, (hmem_K x).mpr (by rw [hx]; exact hy)⟩, Subtype.ext hx⟩
  have hker_eq : LinearMap.ker q ≃ₗ[k] I.toSubmodule a :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, (hmem_I x).mpr (congrArg Subtype.val hx)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hIK hx⟩, Subtype.ext ((hmem_I x).mp hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrng_eq : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hq_surj
  have : FiniteDimensional k (M.obj a) := hfinM
  have hfinK : FiniteDimensional k ((QuiverSubrep.comap I.mkQ L).toSubmodule a) :=
    FiniteDimensional.of_injective ((QuiverSubrep.comap I.mkQ L).toSubmodule a).subtype
      Subtype.val_injective
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  rw [hrng_eq, finrank_top, hker_eq.finrank_eq] at hrn
  rw [← mul_add, ← Nat.cast_add, add_comm, hrn]

/-- A subrepresentation of zero King pairing in a King `θ`-semistable-or-zero representation is
King `θ`-semistable-or-zero. -/
theorem isKingSemistableZero_of_mono_of_kingPairing_eq_zero {θ : Q → ℤ}
    {M : QuiverRep.{u, v, w, t} k Q} (hM : IsKingSemistableZero θ M)
    {N : QuiverSubrep M} (hN : kingPairing θ N = 0) :
    IsKingSemistableZero θ N.toQuiverRep := by
  refine ⟨hM.isFinDim.of_mono N.ι, ?_, fun L ↦ ?_⟩
  · rw [kingPairing_top_toQuiverRep, hN]
  · rw [← kingPairing_map_of_mono (f := N.ι) L]
    exact hM.kingPairing_nonpos (QuiverSubrep.map N.ι L)

/-- The image of a morphism between King `θ`-semistable-or-zero representations is
King `θ`-semistable-or-zero. -/
theorem isKingSemistableZero_im {θ : Q → ℤ}
    {M₁ M₂ : QuiverRep.{u, v, w, t} k Q} (h₁ : IsKingSemistableZero θ M₁)
    (h₂ : IsKingSemistableZero θ M₂) (f : M₁ ⟶ M₂) :
    IsKingSemistableZero θ (QuiverRep.imSubrep f).toQuiverRep :=
  isKingSemistableZero_of_mono_of_kingPairing_eq_zero h₂
    (kingPairing_kerSubrep_imSubrep_eq_zero h₁ h₂ f).2

/-- The cokernel / quotient-image of a morphism between King `θ`-semistable-or-zero representations
is King `θ`-semistable-or-zero. -/
theorem isKingSemistableZero_quotientIm {θ : Q → ℤ}
    {M₁ M₂ : QuiverRep.{u, v, w, t} k Q} (h₁ : IsKingSemistableZero θ M₁)
    (h₂ : IsKingSemistableZero θ M₂) (f : M₁ ⟶ M₂) :
    IsKingSemistableZero θ (QuiverRep.imSubrep f).quotientRep := by
  have hi_zero : kingPairing θ (QuiverRep.imSubrep f) = 0 :=
    (kingPairing_kerSubrep_imSubrep_eq_zero h₁ h₂ f).2
  have htop_eq : kingPairing θ (⊤ : QuiverSubrep (QuiverRep.imSubrep f).quotientRep) = 0 := by
    have hq_top : kingPairing θ (⊤ : QuiverSubrep M₂) =
        kingPairing θ (QuiverRep.imSubrep f) +
          kingPairing θ (⊤ : QuiverSubrep (QuiverRep.imSubrep f).quotientRep) := by
      rw [kingPairing_top, kingPairing_top, kingPairing_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have : FiniteDimensional k (M₂.obj ((Paths.of Q).obj a)) := (isFinDim_iff.mp h₂.isFinDim) _
      have hd := (QuiverRep.imSubrep f).dimVector_eq_add_quotientRep a
      have hdim_im : dimVector (QuiverRep.imSubrep f).toQuiverRep a =
          Module.finrank k ((QuiverRep.imSubrep f).toSubmodule a) := by
        rw [dimVector_apply]; rfl
      rw [hd, hdim_im, Nat.cast_add, mul_add]
    rw [h₂.kingPairing_top, hi_zero, zero_add] at hq_top
    exact hq_top.symm
  refine ⟨(QuiverRep.imSubrep f).isFinDim_quotientRep h₂.isFinDim, htop_eq, fun L ↦ ?_⟩
  have hL := kingPairing_comap_mkQ (θ := θ) h₂.isFinDim (QuiverRep.imSubrep f) L
  rw [hi_zero, zero_add] at hL
  rw [← hL]
  exact h₂.kingPairing_nonpos (QuiverSubrep.comap (QuiverRep.imSubrep f).mkQ L)

instance instIsClosedUnderCokernelsKingSemistableObjProp (θ : Q → ℤ) :
    (kingSemistableObjProp.{u, v, w, t} k Q θ).IsClosedUnderCokernels where
  cokernels_le := by
    rintro X ⟨f, kf, hkf, h₁, h₂⟩
    have hw : f ≫ (QuiverRep.imSubrep f).mkQ = 0 := by
      calc f ≫ (QuiverRep.imSubrep f).mkQ
          = ((QuiverRep.kerSubrep f).mkQ ≫ (QuiverRep.quotientKerIsoIm f).hom ≫
              (QuiverRep.imSubrep f).ι) ≫ (QuiverRep.imSubrep f).mkQ := by
            rw [QuiverRep.mkQ_quotientKerIsoIm_hom_ι]
        _ = (QuiverRep.kerSubrep f).mkQ ≫ (QuiverRep.quotientKerIsoIm f).hom ≫
              ((QuiverRep.imSubrep f).ι ≫ (QuiverRep.imSubrep f).mkQ) := by
            simp only [Category.assoc]
        _ = 0 := by rw [QuiverSubrep.ι_comp_mkQ, comp_zero, comp_zero]
    have hiso : kf.pt ≅ (QuiverRep.imSubrep f).quotientRep :=
      IsColimit.coconePointUniqueUpToIso hkf (isColimitCokernelCoforkOfImSubrep f hw)
    exact (isKingSemistableZero_congr hiso).mpr (isKingSemistableZero_quotientIm h₁ h₂ f)

instance instPreservesFiniteLimitsKingSemistableObjProp (θ : Q → ℤ) :
    PreservesFiniteLimits (ObjectProperty.ι (kingSemistableObjProp.{u, v, w, t} k Q θ)) :=
  have := ObjectProperty.preservesKernels_ι (kingSemistableObjProp.{u, v, w, t} k Q θ)
  Functor.preservesFiniteLimits_of_preservesKernels _

instance instPreservesFiniteColimitsKingSemistableObjProp (θ : Q → ℤ) :
    PreservesFiniteColimits (ObjectProperty.ι (kingSemistableObjProp.{u, v, w, t} k Q θ)) :=
  have := ObjectProperty.preservesCokernels_ι (kingSemistableObjProp.{u, v, w, t} k Q θ)
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Simple objects in `Quiver.KingSemistableRep k Q θ` are precisely the King `θ`-stable
representations. -/
theorem simple_iff_isKingStable {θ : Q → ℤ}
    (X : KingSemistableRep.{u, v, w, t} k Q θ) :
    Simple X ↔ IsKingStable θ X.obj := by
  let P := kingSemistableObjProp.{u, v, w, t} k Q θ
  constructor
  · intro hS
    have hnz : ¬ IsZero X.obj := fun hz ↦
      (Simple.not_isZero X) (IsZero.of_full_of_faithful_of_isZero P.ι X hz)
    have hss : IsKingSemistable θ X.obj :=
      (isKingSemistableZero_iff.mp X.property).2.resolve_left hnz
    refine ⟨hss, fun N hb ht ↦ ?_⟩
    by_contra hlt
    have hle : kingPairing θ N ≤ 0 := X.property.kingPairing_nonpos N
    have hzero : kingPairing θ N = 0 := by omega
    let Y : KingSemistableRep.{u, v, w, t} k Q θ :=
      ⟨N.toQuiverRep, isKingSemistableZero_of_mono_of_kingPairing_eq_zero X.property hzero⟩
    let f : Y ⟶ X := P.homMk N.ι
    have hf_mono : Mono f := P.ι.mono_of_mono_map (by simpa [f] using (inferInstance : Mono N.ι))
    have hf_ne : f ≠ 0 := fun hf0 ↦
      hb.ne' ((N.ι_eq_zero_iff).mp (by simpa [f] using congrArg P.ι.map hf0))
    have hf_iso : IsIso f := isIso_of_mono_of_ne_zero hf_ne
    have hι_iso : IsIso N.ι := by simpa [f] using P.ι.map_isIso f
    exact ht.ne ((N.isIso_ι_iff).mp hι_iso)
  · intro hstab
    refine ⟨fun {Y} f hf_mono ↦ ⟨fun hf_iso hf0 ↦ ?_, fun hf0 ↦ ?_⟩⟩
    · have hnz : ¬ IsZero X := fun hz ↦ by
        have hX0 : IsZero X.obj := P.ι.map_isZero hz
        have hdim0 : (⊤ : QuiverSubrep X.obj).totalDim = 0 := by
          rw [QuiverSubrep.totalDim_top, dimVector_eq_zero_of_isZero hX0]
          simp
        exact hstab.1.1.ne' hdim0
      have hid0 : 𝟙 X = (0 : X ⟶ X) := by
        calc 𝟙 X = inv f ≫ f := (IsIso.inv_hom_id f).symm
          _ = inv f ≫ 0 := congrArg (inv f ≫ ·) hf0
          _ = 0 := comp_zero
      exact hnz ((IsZero.iff_id_eq_zero X).mpr hid0)
    · have hfhom_ne : f.hom ≠ 0 := fun h0 ↦ hf0 (P.ι.map_injective (by simpa using h0))
      have : Mono (P.ι.map f) := inferInstance
      have hfm : Mono f.hom := this
      have hker : QuiverRep.kerSubrep f.hom = ⊥ :=
        (QuiverRep.mono_iff_kerSubrep_eq_bot f.hom).mp hfm
      have hadd := kingPairing_top_eq_kerSubrep_add_imSubrep θ Y.property.isFinDim f.hom
      rw [Y.property.kingPairing_top, hker, kingPairing_bot, zero_add] at hadd
      have him_zero : kingPairing θ (QuiverRep.imSubrep f.hom) = 0 := hadd.symm
      have him_ne_bot : QuiverRep.imSubrep f.hom ≠ ⊥ := fun hbot ↦ hfhom_ne <| by
        refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        have hx : (f.hom.app a).hom x ∈ (QuiverRep.imSubrep f.hom).toSubmodule a := by
          rw [QuiverRep.toSubmodule_imSubrep, LinearMap.mem_range]; exact ⟨x, rfl⟩
        rw [hbot, QuiverSubrep.toSubmodule_bot, Submodule.mem_bot] at hx
        exact hx
      have him_top : QuiverRep.imSubrep f.hom = ⊤ := by
        by_contra hnt
        have hlt := hstab.2 (QuiverRep.imSubrep f.hom)
          (lt_of_le_of_ne bot_le (Ne.symm him_ne_bot)) (lt_of_le_of_ne le_top hnt)
        omega
      have hfe : Epi f.hom := (QuiverRep.epi_iff_imSubrep_eq_top f.hom).mpr him_top
      have hfiso : IsIso (P.ι.map f) := isIso_of_mono_of_epi f.hom
      exact isIso_of_reflects_iso f P.ι

/-- Every simple object of `Quiver.KingSemistableRep k Q θ` has a brick underlying representation.
-/
theorem KingSemistableRep.isBrick_of_simple {θ : Q → ℤ}
    (X : KingSemistableRep.{u, v, w, t} k Q θ) [Simple X] :
    QuiverRep.IsBrick X.obj :=
  ((simple_iff_isKingStable X).mp inferInstance).isBrick X.property.isFinDim

/-- Every nonzero morphism between simple objects of `Quiver.KingSemistableRep k Q θ` is an
isomorphism. -/
theorem KingSemistableRep.isIso_of_ne_zero {θ : Q → ℤ}
    {X Y : KingSemistableRep.{u, v, w, t} k Q θ} [Simple X] [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  let P := kingSemistableObjProp.{u, v, w, t} k Q θ
  have hfhom : f.hom ≠ 0 := fun h0 ↦ hf (P.ι.map_injective (by simpa using h0))
  have h1 := ((simple_iff_isKingStable X).mp inferInstance)
  have h2 := ((simple_iff_isKingStable Y).mp inferInstance)
  have : IsIso (P.ι.map f) := h1.isIso_of_ne_zero X.property.isFinDim h2 hfhom
  exact isIso_of_reflects_iso f P.ι

/-- King `θ`-polystability: `M` is pointwise finite-dimensional and isomorphic to a finite
biproduct `⨁ S` of King `θ`-stable representations (including `0` via an empty index type). -/
@[expose] def IsKingPolystable (θ : Q → ℤ) (M : QuiverRep.{u, v, w, t} k Q) : Prop :=
  IsFinDim k Q M ∧
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → QuiverRep.{u, v, w, t} k Q) (_ : HasBiproduct S),
      (∀ i, IsKingStable θ (S i)) ∧ Nonempty (M ≅ ⨁ S)

/-- Definitional unfolding of `Quiver.IsKingPolystable`. -/
theorem isKingPolystable_def (θ : Q → ℤ) (M : QuiverRep.{u, v, w, t} k Q) :
    IsKingPolystable θ M = (IsFinDim k Q M ∧
      ∃ (ι : Type) (_ : Fintype ι) (S : ι → QuiverRep.{u, v, w, t} k Q) (_ : HasBiproduct S),
        (∀ i, IsKingStable θ (S i)) ∧ Nonempty (M ≅ ⨁ S)) :=
  rfl

/-- Characterization of `Quiver.IsKingPolystable`. -/
@[grind =] theorem isKingPolystable_iff {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q} :
    IsKingPolystable θ M ↔ IsFinDim k Q M ∧
      ∃ (ι : Type) (_ : Fintype ι) (S : ι → QuiverRep.{u, v, w, t} k Q) (_ : HasBiproduct S),
        (∀ i, IsKingStable θ (S i)) ∧ Nonempty (M ≅ ⨁ S) :=
  Iff.rfl

/-- Isomorphism invariance of `Quiver.IsKingPolystable` along `e : M ≅ M'`. -/
theorem isKingPolystable_congr {θ : Q → ℤ} {M M' : QuiverRep.{u, v, w, t} k Q}
    (e : M ≅ M') : IsKingPolystable θ M ↔ IsKingPolystable θ M' := by
  refine ⟨fun ⟨hfd, ι, hι, S, hb, hS, ⟨iso⟩⟩ ↦ ⟨hfd.of_iso e, ι, hι, S, hb, hS,
      ⟨e.symm ≪≫ iso⟩⟩,
    fun ⟨hfd, ι, hι, S, hb, hS, ⟨iso⟩⟩ ↦ ⟨hfd.of_iso e.symm, ι, hι, S, hb, hS, ⟨e ≪≫ iso⟩⟩⟩

/-- The zero representation is King `θ`-polystable for every weight `θ`. -/
@[simp] theorem isKingPolystable_zero (θ : Q → ℤ) :
    IsKingPolystable θ (0 : QuiverRep.{u, v, w, t} k Q) := by
  refine ⟨(isKingSemistableZero_zero θ).isFinDim, Fin 0, inferInstance, Fin.elim0,
    inferInstance, fun i ↦ i.elim0, ⟨?_⟩⟩
  exact IsZero.iso (Limits.isZero_zero _) (TauCeti.isZero_biproduct_of_isEmpty _)

/-- Every pointwise finite-dimensional King `θ`-stable representation is `θ`-polystable. -/
theorem IsKingPolystable.of_isKingStable {θ : Q → ℤ} {M : QuiverRep.{u, v, w, t} k Q}
    (hfd : IsFinDim k Q M) (h : IsKingStable θ M) : IsKingPolystable θ M :=
  ⟨hfd, Unit, inferInstance, fun _ ↦ M, inferInstance, fun _ ↦ h,
    ⟨(biproductUniqueIso fun _ ↦ M).symm⟩⟩

/-- An object `X : KingSemistableRep k Q θ` is a finite biproduct of simples in
`KingSemistableRep k Q θ` if and only if its underlying representation `X.obj` is King
`θ`-polystable. -/
theorem isKingPolystable_iff_semisimple {θ : Q → ℤ}
    (X : KingSemistableRep.{u, v, w, t} k Q θ) :
    (∃ (ι : Type) (_ : Fintype ι) (S : ι → KingSemistableRep.{u, v, w, t} k Q θ)
      (_ : HasBiproduct S), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)) ↔
      IsKingPolystable θ X.obj := by
  let P := kingSemistableObjProp.{u, v, w, t} k Q θ
  constructor
  · rintro ⟨ι, hι, S, hb, hS, ⟨e⟩⟩
    have := hι
    have := hb
    have : PreservesBiproduct S P.ι := preservesBiproduct_of_preservesProduct P.ι
    refine ⟨X.property.isFinDim, ι, inferInstance, fun i ↦ (S i).obj, inferInstance,
      fun i ↦ (simple_iff_isKingStable (S i)).mp (hS i),
      ⟨P.ι.mapIso e ≪≫ P.ι.mapBiproduct S⟩⟩
  · rintro ⟨hfd, ι, hι, S, hb, hS, ⟨e⟩⟩
    have := hι
    have := hb
    have hSss : ∀ i, IsKingSemistableZero θ (S i) := fun i ↦ by
      have hm : Mono (biproduct.ι S i ≫ e.inv) := inferInstance
      exact isKingSemistableZero_of_isKingSemistable (hfd.of_mono (biproduct.ι S i ≫ e.inv))
        (hS i).isKingSemistable
    let S' : ι → KingSemistableRep.{u, v, w, t} k Q θ := fun i ↦ ⟨S i, hSss i⟩
    have : HasFiniteBiproducts (KingSemistableRep.{u, v, w, t} k Q θ) :=
      Abelian.hasFiniteBiproducts
    have : PreservesBiproduct S' P.ι := preservesBiproduct_of_preservesProduct P.ι
    refine ⟨ι, inferInstance, S', inferInstance,
      fun i ↦ (simple_iff_isKingStable (S' i)).mpr (hS i),
      ⟨?_⟩⟩
    exact P.isoMk (e ≪≫ (P.ι.mapBiproduct S').symm)

/-- Non-degenerate witness over `ℚ`: on `TauCeti.Quiver.Kronecker (Fin 2)` with
`kroneckerPosWeight`, there exist a nonzero simple object `X` and a non-simple polystable object
`Y` in `KingSemistableRep`. -/
theorem exists_kingSemistableRep_rat_witness :
    ∃ (X Y : KingSemistableRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2))
        TauCeti.kroneckerPosWeight),
      Simple X ∧ ¬ IsZero X.obj ∧ IsKingPolystable TauCeti.kroneckerPosWeight X.obj ∧
      ¬ Simple Y ∧ IsKingPolystable TauCeti.kroneckerPosWeight Y.obj := by
  let f : Fin 2 → ℚ := fun _ ↦ 1
  let M : QuiverRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2)) :=
    TauCeti.kroneckerOneOneRep ℚ f
  have hfd : IsFinDim ℚ (TauCeti.Quiver.Kronecker (Fin 2)) M :=
    isFinDim_iff.mpr fun w ↦ TauCeti.instFiniteDimensionalKroneckerOneOneRep f w
  have hstab : IsKingStable TauCeti.kroneckerPosWeight M :=
    (TauCeti.isKingStable_kroneckerPosWeight_iff f).mpr ⟨0, one_ne_zero⟩
  have hXss : IsKingSemistableZero TauCeti.kroneckerPosWeight M :=
    isKingSemistableZero_of_isKingSemistable hfd hstab.isKingSemistable
  let X : KingSemistableRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2))
      TauCeti.kroneckerPosWeight := ⟨M, hXss⟩
  have hXsimple : Simple X := (simple_iff_isKingStable X).mpr hstab
  have hXnz : ¬ IsZero X.obj := fun hz ↦
    (Simple.not_isZero X) (IsZero.of_full_of_faithful_of_isZero
      (kingSemistableObjProp ℚ (TauCeti.Quiver.Kronecker (Fin 2))
        TauCeti.kroneckerPosWeight).ι X hz)
  have : HasFiniteBiproducts (KingSemistableRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2))
      TauCeti.kroneckerPosWeight) := Abelian.hasFiniteBiproducts
  let Y : KingSemistableRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2))
      TauCeti.kroneckerPosWeight := ⨁ fun _ : Bool ↦ X
  have hYpoly : IsKingPolystable TauCeti.kroneckerPosWeight Y.obj :=
    (isKingPolystable_iff_semisimple Y).mp
      ⟨Bool, inferInstance, fun _ ↦ X, inferInstance, fun _ ↦ hXsimple, ⟨Iso.refl Y⟩⟩
  have hYnotSimple : ¬ Simple Y := fun hYs ↦ by
    let ι₀ : X ⟶ Y := biproduct.ι (fun _ : Bool ↦ X) false
    let π₀ : Y ⟶ X := biproduct.π (fun _ : Bool ↦ X) false
    have hιπ : ι₀ ≫ π₀ = 𝟙 X := biproduct.ι_π_self (fun _ : Bool ↦ X) false
    have hne : ι₀ ≠ 0 := fun h0 ↦ by
      have hid : 𝟙 X = (0 : X ⟶ X) := by rw [← hιπ, h0, zero_comp]
      exact (Simple.not_isZero X) ((IsZero.iff_id_eq_zero X).mpr hid)
    have : Mono ι₀ := inferInstance
    have hiso : IsIso ι₀ := (Simple.mono_isIso_iff_nonzero ι₀).mpr hne
    have hι₁0 : biproduct.ι (fun _ : Bool ↦ X) true ≫ inv ι₀ = 0 := by
      rw [← Category.comp_id (biproduct.ι (fun _ : Bool ↦ X) true ≫ inv ι₀), ← hιπ,
        ← Category.assoc, Category.assoc _ (inv ι₀) ι₀, IsIso.inv_hom_id, Category.comp_id,
        biproduct.ι_π_ne _ (by decide)]
    have hι₁ : biproduct.ι (fun _ : Bool ↦ X) true = 0 := by
      calc biproduct.ι (fun _ : Bool ↦ X) true
          = biproduct.ι (fun _ : Bool ↦ X) true ≫ (inv ι₀ ≫ ι₀) := by
              rw [IsIso.inv_hom_id, Category.comp_id]
        _ = (biproduct.ι (fun _ : Bool ↦ X) true ≫ inv ι₀) ≫ ι₀ :=
              (Category.assoc _ _ _).symm
        _ = 0 ≫ ι₀ := by rw [hι₁0]
        _ = 0 := zero_comp
    have hid : 𝟙 X = (0 : X ⟶ X) := by
      rw [← biproduct.ι_π_self (fun _ : Bool ↦ X) true, hι₁, zero_comp]
    exact (Simple.not_isZero X) ((IsZero.iff_id_eq_zero X).mpr hid)
  exact ⟨X, Y, hXsimple, hXnz, IsKingPolystable.of_isKingStable hfd hstab, hYnotSimple, hYpoly⟩

end KingSemistableAbelian

end Quiver
