module

public import PaperLib.RepresentationTheory.Induction.MGroup
public import PaperLib.RepresentationTheory.Induction.PseudoMonomial.GroupClass
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Induction.LiesOver
import Mathlib.RepresentationTheory.Maschke
import PaperLib.RepresentationTheory.BrauerBlock.CoprimeRadical
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Clifford.Dimension
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Semisimple

/-!
# Pseudo-Monomial Representations and Taketa--Isaacs Solvability

This module develops characteristic-free semisimple Clifford retractions and normal-constituent
conjugacy, inducing degree sets $D_k(W)$, pseudo-monomial representations and pseudo-$M$-groups,
prime-power degree monomiality, Isaacs' group-class induction theorem, Taketa's $M$-group
solvability theorem, and Isaacs' solvability theorem for finite pseudo-$M$-groups over
algebraically closed fields of characteristic zero.

## Main declarations

- `PaperLib.FDRep.exists_retraction_of_ne_zero`, `PaperLib.FDRep.liesOver_of_hom_res_ne_zero`,
  `PaperLib.FDRep.exists_conjNormal_iso_of_liesOver`: characteristic-free semisimple Clifford
  retractions, sections, and $G$-conjugacy / dimension equality of simple normal-subgroup
  constituents.
- `PaperLib.FDRep.inducingDegrees`, `PaperLib.FDRep.IsPseudoMonomial`,
  `PaperLib.FDRep.IsPseudoMGroup`, `PaperLib.RepresentationTheory.characterInducingDegrees`:
  inducing degree sets, pseudo-monomial representations and characters, pseudo-$M$-groups,
  isomorphism invariance, and characteristic-zero character equivalence.
- `PaperLib.FDRep.IsPseudoMonomial.isMonomial_of_prime_pow`,
  `PaperLib.RepresentationTheory.exists_monomial_of_prime_pow_of_gcd_characterInducingDegrees`:
  monomiality of prime-power-degree pseudo-monomial representations and ordinary characters.
- `PaperLib.FDRep.mem_isGroupClass_of_forall_simple_induced`, `PaperLib.FDRep.IsMGroup.isSolvable`,
  `PaperLib.FDRep.IsPseudoMGroup.isSolvable`: Isaacs' group-class induction theorem, Taketa's
  theorem, and solvability of finite pseudo-$M$-groups, with `DihedralGroup 4` and
  `alternatingGroup (Fin 5)` witnesses.

## References

- Larry Dornhoff, *M-groups and 2-groups*, Mathematische Zeitschrift **100** (1967), 226--256,
  DOI `10.1007/bf01109806`.
- Bertram Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften, Springer
  Berlin Heidelberg, 1967, DOI `10.1007/978-3-642-64981-3`, ISBN `9783642649820`.
- I. Martin Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics, Elsevier,
  1976, DOI `10.1016/s0079-8169(08)x6037-4`, ISBN `9780123745507`.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, DOI `10.1090/gsm/092`, ISBN `9780821843444`.
-/

public section

open CategoryTheory Module
open scoped MonoidAlgebra Pointwise

universe u v w

namespace PaperLib

/-! ### 1. Characteristic-Free Clifford Retractions and Constituent Conjugacy -/

namespace FDRep

open TauCeti

section CliffordHelpers

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Pointwise equality from equality of `FDRep` morphisms. -/
private theorem congr_hom_apply {X Y : FDRep k G} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f.hom.hom.hom x = g.hom.hom.hom x :=
  LinearMap.congr_fun (congrArg (fun φ : X ⟶ Y ↦ φ.hom.hom.hom) h) x

/-- Build an `FDRep` morphism from a `k`-linear intertwining map. -/
noncomputable def homOfIntertwining {X Y : FDRep k G}
    (i : _root_.Representation.IntertwiningMap X.ρ Y.ρ) : X ⟶ Y :=
  _root_.FDRep.forget₂HomLinearEquiv X Y (Rep.ofHom i)

theorem homOfIntertwining_def {X Y : FDRep k G}
    (i : _root_.Representation.IntertwiningMap X.ρ Y.ρ) :
    homOfIntertwining i = _root_.FDRep.forget₂HomLinearEquiv X Y (Rep.ofHom i) := by
  rfl

@[simp] theorem homOfIntertwining_apply {X Y : FDRep k G}
    (i : _root_.Representation.IntertwiningMap X.ρ Y.ρ) (x : X) :
    (homOfIntertwining i).hom.hom.hom x = i x := by
  rfl

/-- Equivariance of an `FDRep` morphism applied to an element. -/
private theorem hom_comm_apply {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) := by
  simpa only [LinearMap.comp_apply] using
    LinearMap.congr_fun (_root_.FDRep.hom_hom_hom_comm f g) x

/-- Isomorphic `FDRep` objects have equal representation kernels. -/
theorem ker_eq_of_iso {X Y : FDRep k G} (i : X ≅ Y) : X.ρ.ker = Y.ρ.ker := by
  ext g; simp only [MonoidHom.mem_ker]
  refine ⟨fun hg ↦ LinearMap.ext fun y ↦ ?_, fun hg ↦ LinearMap.ext fun x ↦ ?_⟩
  · have h1 := hom_comm_apply i.hom g (i.inv.hom.hom.hom y)
    have hid1 : i.hom.hom.hom (i.inv.hom.hom.hom y) = y := congr_hom_apply i.inv_hom_id y
    rw [hg, one_apply_eq_self, hid1] at h1; exact h1.symm
  · have h1 := hom_comm_apply i.inv g (i.hom.hom.hom x)
    have hid1 : i.inv.hom.hom.hom (i.hom.hom.hom x) = x := congr_hom_apply i.hom_inv_id x
    rw [hg, one_apply_eq_self, hid1] at h1; exact h1.symm

private def toIntertwining {X Y : FDRep k G} (f : X ⟶ Y) :
    _root_.Representation.IntertwiningMap X.ρ Y.ρ :=
  ⟨f.hom.hom.hom, fun g ↦ LinearMap.ext fun x ↦ hom_comm_apply f g x⟩

private theorem toIntertwining_ne_zero {X Y : FDRep k G} {f : X ⟶ Y} (hf : f ≠ 0) :
    toIntertwining f ≠ 0 := fun h0 ↦
  hf (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)))

theorem injective_of_ne_zero {X Y : FDRep k G} [Simple X] {f : X ⟶ Y} (hf : f ≠ 0) :
    Function.Injective f.hom.hom.hom :=
  ((_root_.FDRep.isIrreducible_of_simple X).injective_or_eq_zero (toIntertwining f)).resolve_right
    (toIntertwining_ne_zero hf)

theorem surjective_of_ne_zero {X Y : FDRep k G} [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) :
    Function.Surjective f.hom.hom.hom :=
  ((_root_.FDRep.isIrreducible_of_simple Y).surjective_or_eq_zero (toIntertwining f)).resolve_right
    (toIntertwining_ne_zero hf)

/-- Nonzero morphism between simple `FDRep` objects promoted to an isomorphism. -/
noncomputable def isoOfNeZeroSimple {X Y : FDRep k G} [Simple X] [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) : X ≅ Y :=
  let eLin : X ≃ₗ[k] Y :=
    LinearEquiv.ofBijective f.hom.hom.hom ⟨injective_of_ne_zero hf, surjective_of_ne_zero hf⟩
  { hom := f
    inv := homOfIntertwining ⟨eLin.symm.toLinearMap, fun g ↦ LinearMap.ext fun y ↦ eLin.injective
      ((eLin.apply_symm_apply _).trans ((congrArg (Y.ρ g) (eLin.apply_symm_apply y).symm).trans
        (LinearMap.congr_fun (_root_.FDRep.hom_hom_hom_comm f g) (eLin.symm y)).symm))⟩
    hom_inv_id := Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext eLin.symm_apply_apply))
    inv_hom_id := Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext eLin.apply_symm_apply)) }

theorem isoOfNeZeroSimple_def {X Y : FDRep k G} [Simple X] [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) :
    (isoOfNeZeroSimple hf).hom = f ∧
      ∀ y : Y, (isoOfNeZeroSimple hf).inv.hom.hom.hom y =
        (LinearEquiv.ofBijective f.hom.hom.hom
          ⟨injective_of_ne_zero hf, surjective_of_ne_zero hf⟩).symm y := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp] theorem isoOfNeZeroSimple_hom {X Y : FDRep k G} [Simple X] [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) : (isoOfNeZeroSimple hf).hom = f := by
  rfl

/-- Every $1$-dimensional `FDRep k G` is isomorphic to `FDRep.ofLinearCharacter χ` for some
character $\chi : G \to k^\times$. -/
theorem exists_ofLinearCharacter_iso_of_finrank_eq_one (A : FDRep k G)
    (hdim : Module.finrank k A = 1) :
    ∃ χ : G →* kˣ, Nonempty (_root_.FDRep.ofLinearCharacter χ ≅ A) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A)
  have hspan : (k ∙ v₀) = ⊤ := (finrank_eq_one_iff_of_ne_zero v₀ hv₀).mp hdim
  choose c hc using fun g : G ↦
    Submodule.mem_span_singleton.mp (show A.ρ g v₀ ∈ (k ∙ v₀) from hspan ▸ Submodule.mem_top)
  have hc1 : c 1 = 1 := smul_left_injective k hv₀ (by simpa using hc 1)
  have hcmul : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ * c g₂ := fun g₁ g₂ ↦
    smul_left_injective k hv₀ <| by
      change c (g₁ * g₂) • v₀ = (c g₁ * c g₂) • v₀
      rw [hc (g₁ * g₂), map_mul, mul_apply_eq_comp, ← hc g₂, map_smul, ← hc g₁, smul_smul,
        mul_comm]
  have hcne : ∀ g : G, c g ≠ 0 := fun g h0 ↦ hv₀ <| by
    have h1 := hc (g⁻¹ * g)
    rw [hcmul, h0, mul_zero, zero_smul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
    exact h1.symm
  let χ : G →* kˣ :=
    ⟨⟨fun g ↦ Units.mk0 (c g) (hcne g), Units.ext hc1⟩, fun g₁ g₂ ↦ Units.ext (hcmul g₁ g₂)⟩
  have hρ : ∀ g : G, A.ρ g = (χ g : k) • (1 : Module.End k A) := fun g ↦ LinearMap.ext fun a ↦ by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (show a ∈ (k ∙ v₀) from hspan ▸ trivial)
    change A.ρ g (s • v₀) = (c g) • (s • v₀)
    rw [map_smul, ← hc g, smul_comm]
  have hirr := _root_.Representation.isIrreducible_of_finrank_eq_one A.ρ hdim
  obtain ⟨e⟩ := (hirr.nonempty_equiv_ofLinearCharacter_iff χ).mpr hρ
  refine ⟨χ, ⟨?_⟩⟩
  rw [_root_.FDRep.ofLinearCharacter_def]
  exact LinearEquiv.toFDRepIso
    (X := _root_.FDRep.of (_root_.Representation.ofLinearCharacter χ)) (Y := A)
    e.symm.toLinearEquiv fun g x ↦
      _root_.Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g x

theorem action_res_obj_ρ {H : Type w} [Monoid H] (φ : H →* G) (V : FDRep k G) (h : H) :
    _root_.FDRep.ρ ((Action.res (FGModuleCat k) φ).obj V) h = V.ρ (φ h) := by
  rw [← _root_.FDRep.hom_hom_action_ρ, ← _root_.FDRep.hom_hom_action_ρ, Action.res_obj_ρ]
  exact congrArg (fun u : End V.V ↦ u.asHom.hom.hom) (MonoidHom.comp_apply (Action.ρ V) φ h)

/-- Restricting a simple representation along a surjective group homomorphism preserves
simplicity. -/
theorem simple_actionRes_of_surjective {H : Type w} [Group H] {φ : H →* G}
    (hφ : Function.Surjective φ) (V : FDRep k G) [Simple V] :
    Simple (show FDRep k H from (Action.res (FGModuleCat k) φ).obj V) := by
  let VH : FDRep k H := (Action.res (FGModuleCat k) φ).obj V
  rw [_root_.FDRep.simple_iff_isIrreducible]
  let orderIso : Subrepresentation VH.ρ ≃o Subrepresentation V.ρ :=
    { toFun S := ⟨S.toSubmodule, fun g {_} hx ↦ by
        obtain ⟨h, rfl⟩ := hφ g; have hm := S.apply_mem_toSubmodule h hx
        rwa [action_res_obj_ρ φ V h] at hm⟩
      invFun T := ⟨T.toSubmodule, fun h {x} hx ↦ by
        change (VH.ρ h) x ∈ T.toSubmodule; rw [action_res_obj_ρ φ V h]
        exact T.apply_mem_toSubmodule (φ h) hx⟩
      left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }
  exact orderIso.isSimpleOrder_iff.mpr (_root_.FDRep.isIrreducible_of_simple V)

/-- On a normal subgroup $N \trianglelefteq G$, `Subgroup.resFDRep N W` is semisimple whenever
`W : FDRep k G` is simple. -/
theorem isSemisimpleRepresentation_resFDRep {N : Subgroup G} [N.Normal] (W : FDRep k G)
    [Simple W] :
    _root_.Representation.IsSemisimpleRepresentation (_root_.Subgroup.resFDRep N W).ρ := by
  have := _root_.FDRep.isIrreducible_of_simple W
  rw [show (_root_.Subgroup.resFDRep N W).ρ = W.ρ.comp N.subtype from
    MonoidHom.ext fun n ↦ action_res_obj_ρ N.subtype W n]
  exact _root_.Representation.isSemisimpleRepresentation_comp_subtype W.ρ

/-- Semisimple retraction on a normal subgroup: every nonzero $N$-intertwiner
$f : V \to W|_N$ from a simple $V \in \mathrm{FDRep}\ k\ N$ into a simple $W \in \mathrm{FDRep}\
k\ G$ admits a left inverse $p : W|_N \to V$ (`f ≫ p = 𝟙 V`). -/
theorem exists_retraction_of_ne_zero {N : Subgroup G} [N.Normal] (W : FDRep k G) [Simple W]
    (V : FDRep k N) [Simple V] {f : V ⟶ _root_.Subgroup.resFDRep N W} (hf : f ≠ 0) :
    ∃ p : _root_.Subgroup.resFDRep N W ⟶ V, f ≫ p = 𝟙 V := by
  let WN : FDRep k N := _root_.Subgroup.resFDRep N W
  have hsemi := isSemisimpleRepresentation_resFDRep (N := N) W
  let MW := _root_.Representation.asModule WN.ρ
  let MV := _root_.Representation.asModule V.ρ
  let eMW := _root_.Representation.asModuleEquiv WN.ρ
  let eMV := _root_.Representation.asModuleEquiv V.ρ
  have : IsSemisimpleModule k[N] MW :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule WN.ρ).mp hsemi
  let e1 := _root_.Representation.IntertwiningMap.equivLinearMapAsModule V.ρ WN.ρ
  let e2 := _root_.Representation.IntertwiningMap.equivLinearMapAsModule WN.ρ V.ρ
  let fM : MV →ₗ[k[N]] MW := e1 (toIntertwining f)
  have hfM_inj : Function.Injective fM := fun a b h ↦ eMV.injective <|
    injective_of_ne_zero hf <| by
      have ha : eMW (fM a) = f.hom.hom.hom (eMV a) := rfl
      have hb : eMW (fM b) = f.hom.hom.hom (eMV b) := rfl
      exact ha.symm.trans ((congrArg eMW h).trans hb)
  obtain ⟨C, hCompl⟩ := exists_isCompl (LinearMap.range fM)
  let q : MW →ₗ[k[N]] MV :=
    (LinearEquiv.ofInjective fM hfM_inj).symm.toLinearMap.comp
      ((LinearMap.range fM).projectionOnto C hCompl)
  refine ⟨homOfIntertwining (e2.symm q), Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun v ↦ ?_⟩
  let m : MV := eMV.symm v
  have hproj : (LinearMap.range fM).projectionOnto C hCompl (fM m) = ⟨fM m, ⟨m, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hCompl ⟨fM m, ⟨m, rfl⟩⟩
  have hqm : q (fM m) = m := by
    change (LinearEquiv.ofInjective fM hfM_inj).symm
      ((LinearMap.range fM).projectionOnto C hCompl (fM m)) = m
    rw [hproj]; exact (LinearEquiv.ofInjective fM hfM_inj).symm_apply_apply m
  change eMV (q (fM m)) = v
  rw [hqm]; exact eMV.apply_symm_apply v

/-- Semisimple section on a normal subgroup: every nonzero $N$-intertwiner $p : W|_N \to V$ from a
simple $W \in \mathrm{FDRep}\ k\ G$ onto a simple $V \in \mathrm{FDRep}\ k\ N$ implies that $W$
lies over $V$ (`V ↪ W|_N`). -/
theorem liesOver_of_hom_res_ne_zero {N : Subgroup G} [N.Normal] (W : FDRep k G) [Simple W]
    (V : FDRep k N) [Simple V] {p : _root_.Subgroup.resFDRep N W ⟶ V} (hp : p ≠ 0) :
    W.LiesOver N.subtype V := by
  let WN : FDRep k N := _root_.Subgroup.resFDRep N W
  have hsemi := isSemisimpleRepresentation_resFDRep (N := N) W
  let MW := _root_.Representation.asModule WN.ρ
  let MV := _root_.Representation.asModule V.ρ
  let eMW := _root_.Representation.asModuleEquiv WN.ρ
  let eMV := _root_.Representation.asModuleEquiv V.ρ
  have : IsSemisimpleModule k[N] MW :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule WN.ρ).mp hsemi
  let e1 := _root_.Representation.IntertwiningMap.equivLinearMapAsModule WN.ρ V.ρ
  let e2 := _root_.Representation.IntertwiningMap.equivLinearMapAsModule V.ρ WN.ρ
  let pM : MW →ₗ[k[N]] MV := e1 (toIntertwining p)
  obtain ⟨C, hCompl⟩ := exists_isCompl (LinearMap.ker pM)
  have hbij : Function.Bijective (pM.domRestrict C) := by
    refine ⟨fun a b h ↦ Subtype.ext <| sub_eq_zero.mp <| ?_, fun y ↦ ?_⟩
    · have hm : a.1 - b.1 ∈ LinearMap.ker pM ⊓ C :=
        ⟨by change pM (a.1 - b.1) = 0; rw [map_sub, sub_eq_zero]; exact h, C.sub_mem a.2 b.2⟩
      rwa [hCompl.disjoint.eq_bot, Submodule.mem_bot] at hm
    · obtain ⟨w, hw⟩ := surjective_of_ne_zero hp (eMV y)
      let x : MW := eMW.symm w
      have hx : pM x = y := eMV.injective (hw.trans (eMV.apply_symm_apply _))
      have htop : x ∈ LinearMap.ker pM ⊔ C := hCompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
      obtain ⟨k₀, hk₀, c₀, hc₀, hsum⟩ := Submodule.mem_sup.mp htop
      refine ⟨⟨c₀, hc₀⟩, ?_⟩
      change pM c₀ = y; rw [← hx, ← hsum, map_add, LinearMap.mem_ker.mp hk₀, zero_add]
  let sM : MV →ₗ[k[N]] MW :=
    C.subtype.comp (LinearEquiv.ofBijective (pM.domRestrict C) hbij).symm.toLinearMap
  let s : V ⟶ WN := homOfIntertwining (e2.symm sM)
  have := (_root_.FDRep.isIrreducible_of_simple V).nontrivial
  refine _root_.FDRep.liesOver_iff.mpr ⟨s, fun h0 ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let m : MV := eMV.symm v
  have hps : p.hom.hom.hom (s.hom.hom.hom v) = v := by
    change eMV (pM (sM m)) = v
    have h1 : pM (sM m) = (LinearEquiv.ofBijective (pM.domRestrict C) hbij)
      ((LinearEquiv.ofBijective (pM.domRestrict C) hbij).symm m) := rfl
    rw [h1, LinearEquiv.apply_symm_apply]; exact eMV.apply_symm_apply v
  have hz := congr_hom_apply h0 v
  change s.hom.hom.hom v = 0 at hz
  rw [hz, map_zero] at hps; exact hv hps.symm

/-- Any two simple constituents $V_0, V_1 \in \mathrm{FDRep}\ k\ N$ over which a simple
$W \in \mathrm{FDRep}\ k\ G$ lies are $G$-conjugate (`V₀ ≅ conjNormalFDRep g V₁`) and have equal
dimension. -/
theorem exists_conjNormal_iso_of_liesOver {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] (V₀ V₁ : FDRep k N) [Simple V₀] [Simple V₁]
    (h₀ : W.LiesOver N.subtype V₀) (h₁ : W.LiesOver N.subtype V₁) :
    ∃ g : G, Nonempty (V₀ ≅ conjNormalFDRep g V₁) ∧ Module.finrank k V₀ = Module.finrank k V₁ := by
  have := _root_.FDRep.isIrreducible_of_simple W
  obtain ⟨f₀, hf₀⟩ := _root_.FDRep.liesOver_iff.mp h₀
  obtain ⟨p₀, hp₀_id⟩ := exists_retraction_of_ne_zero W V₀ hf₀
  obtain ⟨f₁, hf₁⟩ := _root_.FDRep.liesOver_iff.mp h₁
  let f₁Lin : V₁ →ₗ[k] W := f₁.hom.hom.hom
  let σ₁ : Subrepresentation (W.ρ.comp N.subtype) :=
    { toSubmodule := LinearMap.range f₁Lin
      apply_mem_toSubmodule := fun n {x} hx ↦ by
        rcases hx with ⟨v, rfl⟩
        have hc := hom_comm_apply f₁ n v
        rw [action_res_obj_ρ N.subtype W n] at hc
        exact ⟨V₁.ρ n v, hc⟩ }
  have := (_root_.FDRep.isIrreducible_of_simple V₀).nontrivial
  have := (_root_.FDRep.isIrreducible_of_simple V₁).nontrivial
  have hσ₁_ne : σ₁ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have hm : f₁Lin v ∈ σ₁.toSubmodule := ⟨v, rfl⟩
    have h0 := congrArg Subrepresentation.toSubmodule hbot
    rw [Subrepresentation.toSubmodule_bot] at h0; rw [h0, Submodule.mem_bot] at hm
    exact hv (injective_of_ne_zero hf₁ (hm.trans (map_zero _).symm))
  have hex_g : ∃ g : G, ∃ x ∈ (_root_.Representation.conjSubrep W.ρ g σ₁).toSubmodule,
      p₀.hom.hom.hom x ≠ 0 := by
    by_contra! hall
    let kerSub : Submodule k W := LinearMap.ker p₀.hom.hom.hom
    have hle : (⨆ g : G, (_root_.Representation.conjSubrep W.ρ g σ₁).toSubmodule) ≤ kerSub :=
      iSup_le fun g x hx ↦ hall g x hx
    rw [_root_.Representation.iSup_conjSubrep_eq_top W.ρ hσ₁_ne, top_le_iff] at hle
    obtain ⟨v, hv⟩ := exists_ne (0 : V₀)
    have hz : p₀.hom.hom.hom (f₀.hom.hom.hom v) = 0 :=
      LinearMap.mem_ker.mp (show (f₀.hom.hom.hom v : W) ∈ kerSub by rw [hle]; trivial)
    exact hv ((congr_hom_apply hp₀_id v).symm.trans hz)
  obtain ⟨g, x₀, hx₀, hpx₀⟩ := hex_g
  let eV₁ : V₁ ≅ _root_.FDRep.of σ₁.toRepresentation := LinearEquiv.toFDRepIso
    (LinearEquiv.ofBijective f₁Lin.rangeRestrict
      ⟨fun a b h ↦ injective_of_ne_zero hf₁ (congrArg Subtype.val h),
       LinearMap.surjective_rangeRestrict _⟩)
    fun n v ↦ Subtype.ext <| by
      change f₁.hom.hom.hom (V₁.ρ n v) = W.ρ n (f₁.hom.hom.hom v)
      rw [hom_comm_apply f₁ n v, action_res_obj_ρ]; rfl
  let eqvConj := _root_.Representation.conjSubrepEquiv W.ρ g σ₁
  let Ug : FDRep k N :=
    _root_.FDRep.of (_root_.Representation.conjSubrep W.ρ g σ₁).toRepresentation
  let eConjσ₁ :
      (show FDRep k N from conjNormalFDRep g (_root_.FDRep.of σ₁.toRepresentation)) ≅ Ug :=
    LinearEquiv.toFDRepIso eqvConj.toLinearEquiv fun n u ↦ by
      have hi := _root_.Representation.IntertwiningMap.isIntertwining _ _
        eqvConj.toIntertwiningMap n u
      have hρ := action_res_obj_ρ (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom
        (_root_.FDRep.of σ₁.toRepresentation) n
      change eqvConj.toLinearEquiv ((_root_.FDRep.ρ ((Action.res _ _).obj _) n) u) = _
      rwa [hρ]
  let ιg : Ug ⟶ _root_.Subgroup.resFDRep N W := homOfIntertwining
    ⟨(_root_.Representation.conjSubrep W.ρ g σ₁).toSubmodule.subtype,
     fun n ↦ LinearMap.ext fun u ↦ by
      change W.ρ n u.1 = (_root_.Subgroup.resFDRep N W).ρ n u.1; rw [action_res_obj_ρ]; rfl⟩
  have hcomp_ne : ιg ≫ p₀ ≠ 0 := fun h0 ↦ hpx₀ (congr_hom_apply h0 ⟨x₀, hx₀⟩)
  have : Simple (_root_.FDRep.of σ₁.toRepresentation) := Simple.of_iso eV₁.symm
  have : Simple (show FDRep k N from conjNormalFDRep g (_root_.FDRep.of σ₁.toRepresentation)) :=
    simple_actionRes_of_surjective (MulAut.conjNormal g⁻¹ : MulAut N).surjective _
  have : Simple Ug := Simple.of_iso eConjσ₁.symm
  let eFinal : V₀ ≅ conjNormalFDRep g V₁ :=
    (isoOfNeZeroSimple hcomp_ne).symm ≪≫ eConjσ₁.symm ≪≫
      (conjNormalFDRepFunctor g).mapIso eV₁.symm
  exact ⟨g, ⟨eFinal⟩, (_root_.FDRep.isoToLinearEquiv eFinal).finrank_eq⟩

end CliffordHelpers

/-! ### 2. Inducing Degrees $D(\chi)$, Pseudo-Monomiality, and Character Bridge -/

/-- The finite set $D(W)$ of dimensions $\dim_k A$ of simple subgroup representations
$A \in \mathrm{FDRep}\ k\ H$ ($H \le G$ of finite index) whose induced representation
$\mathrm{Ind}_H^G A$ is isomorphic to $W$. -/
noncomputable def inducingDegrees {k : Type u} {G : Type v} [Field k] [Group G]
    (W : FDRep k G) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (Module.finrank k W)).filter fun d ↦
    ∃ (H : Subgroup G) (_ : H.FiniteIndex) (A : FDRep k H) (_ : Simple A),
      Nonempty (indFDRep A ≅ W) ∧ Module.finrank k A = d

/-- Definitional expansion of `PaperLib.FDRep.inducingDegrees`. -/
theorem inducingDegrees_def {k : Type u} {G : Type v} [Field k] [Group G] (W : FDRep k G) :
    inducingDegrees W = by
      classical
      exact (Finset.Icc 1 (Module.finrank k W)).filter fun d ↦
        ∃ (H : Subgroup G) (_ : H.FiniteIndex) (A : FDRep k H) (_ : Simple A),
          Nonempty (indFDRep A ≅ W) ∧ Module.finrank k A = d := by
  rfl

/-- Membership characterization of `PaperLib.FDRep.inducingDegrees`. -/
@[grind =] theorem mem_inducingDegrees_iff {k : Type u} {G : Type v} [Field k] [Group G]
    {W : FDRep k G} {d : ℕ} :
    d ∈ inducingDegrees W ↔
      ∃ (H : Subgroup G) (_ : H.FiniteIndex) (A : FDRep k H) (_ : Simple A),
        Nonempty (indFDRep A ≅ W) ∧ Module.finrank k A = d := by
  classical
  rw [inducingDegrees]; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨H, hH, A, _, ⟨iso⟩, rfl⟩
  have := (_root_.FDRep.isIrreducible_of_simple A).nontrivial
  have hdim : Module.finrank k W = H.index * Module.finrank k A := by
    rw [← (_root_.FDRep.isoToLinearEquiv iso).finrank_eq, finrank_indFDRep]
  exact ⟨Module.finrank_pos, hdim ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hH.index_ne_zero)⟩

/-- A representation $W \in \mathrm{FDRep}\ k\ G$ is *pseudo-monomial* if it is simple and
$\gcd D(W) = 1$. -/
def IsPseudoMonomial {k : Type u} {G : Type v} [Field k] [Group G] (W : FDRep k G) : Prop :=
  Simple W ∧ (inducingDegrees W).gcd id = 1

/-- Definitional expansion of `PaperLib.FDRep.IsPseudoMonomial`. -/
theorem isPseudoMonomial_def {k : Type u} {G : Type v} [Field k] [Group G] (W : FDRep k G) :
    IsPseudoMonomial W = (Simple W ∧ (inducingDegrees W).gcd id = 1) := by
  rfl

/-- Logical characterization of `PaperLib.FDRep.IsPseudoMonomial`. -/
@[grind =] theorem isPseudoMonomial_iff {k : Type u} {G : Type v} [Field k] [Group G]
    (W : FDRep k G) : IsPseudoMonomial W ↔ Simple W ∧ (inducingDegrees W).gcd id = 1 := by
  rfl

/-- Isomorphism invariance of `PaperLib.FDRep.inducingDegrees`. -/
theorem inducingDegrees_congr {k : Type u} {G : Type v} [Field k] [Group G]
    {W₁ W₂ : FDRep k G} (e : W₁ ≅ W₂) : inducingDegrees W₁ = inducingDegrees W₂ := by
  ext d; simp only [mem_inducingDegrees_iff]
  exact ⟨fun ⟨H, hH, A, hA, ⟨i⟩, hd⟩ ↦ ⟨H, hH, A, hA, ⟨i ≪≫ e⟩, hd⟩,
    fun ⟨H, hH, A, hA, ⟨i⟩, hd⟩ ↦ ⟨H, hH, A, hA, ⟨i ≪≫ e.symm⟩, hd⟩⟩

/-- Isomorphism invariance of `PaperLib.FDRep.IsPseudoMonomial`. -/
theorem IsPseudoMonomial.of_iso {k : Type u} {G : Type v} [Field k] [Group G]
    {W₁ W₂ : FDRep k G} (h : IsPseudoMonomial W₁) (e : W₁ ≅ W₂) :
    IsPseudoMonomial W₂ := by
  have := h.1; exact ⟨Simple.of_iso e.symm, by rw [← inducingDegrees_congr e, h.2]⟩

private theorem nonempty_actionResMulEquivIndIso {k : Type u} {G : Type v} {G' : Type w}
    [Field k] [Group G] [Group G'] (e : G ≃* G') {H : Subgroup G} [H.FiniteIndex]
    {H' : Subgroup G'} [H'.FiniteIndex] (eqvH : H ≃* H')
    (hsub_eq : ∀ h : H, (eqvH h : G') = e h.1) (B : FDRep k H') :
    Nonempty ((Action.res (FGModuleCat k) e.toMonoidHom).obj (indFDRep B) ≅
      indFDRep ((Action.res (FGModuleCat k) eqvH.toMonoidHom).obj B)) := by
  let B' := (forget₂ (FDRep k H') (Rep k H')).obj B
  let BH : FDRep k H := (Action.res (FGModuleCat k) eqvH.toMonoidHom).obj B
  let BH' := (forget₂ (FDRep k H) (Rep k H)).obj BH
  have hBH_ρ : ∀ (h : H) (b : BH'.V), BH'.ρ h b = B'.ρ (eqvH h) b := fun h b ↦
    LinearMap.congr_fun (action_res_obj_ρ eqvH.toMonoidHom B h) b
  let coindEquiv : _root_.Representation.coindV H'.subtype B'.ρ ≃ₗ[k]
      _root_.Representation.coindV H.subtype BH'.ρ :=
    LinearEquiv.ofLinearMap
      { toFun f := ⟨fun g ↦ f.1 (e g), fun h x ↦ by
          have hf := f.2 (eqvH h) (e x)
          change f.1 ((eqvH h : G') * e x) = B'.ρ (eqvH h) (f.1 (e x)) at hf
          rw [hsub_eq h, ← map_mul e] at hf
          exact hf.trans (hBH_ρ h (f.1 (e x))).symm⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl }
      { toFun F := ⟨fun y ↦ F.1 (e.symm y), fun h' y ↦ by
          have hF := F.2 (eqvH.symm h') (e.symm y)
          change F.1 ((eqvH.symm h' : G) * e.symm y) =
            BH'.ρ (eqvH.symm h') (F.1 (e.symm y)) at hF
          have hsub : (eqvH.symm h' : G) = e.symm h'.1 :=
            e.injective ((hsub_eq _).symm.trans
              ((congrArg Subtype.val (eqvH.apply_symm_apply h')).trans (e.apply_symm_apply _).symm))
          rw [hsub, ← map_mul e.symm, hBH_ρ, eqvH.apply_symm_apply] at hF
          exact hF⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl }
      (by ext F x; change F.1 (e.symm (e x)) = F.1 x; rw [e.symm_apply_apply])
      (by ext f y; change f.1 (e (e.symm y)) = f.1 y; rw [e.apply_symm_apply])
  have e1 := _root_.FDRep.indFDRepEquivCoind B
  have e2 := _root_.FDRep.indFDRepEquivCoind BH
  let IG : FDRep k G := (Action.res (FGModuleCat k) e.toMonoidHom).obj (indFDRep B)
  let e0 : IG.V ≃ₗ[k] (indFDRep B).V :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨LinearEquiv.toFDRepIso (X := IG) (Y := indFDRep BH)
    (e0.trans (e1.toLinearEquiv.trans (coindEquiv.trans e2.symm.toLinearEquiv))) fun g x ↦ ?_⟩
  have h1 : e1.toLinearEquiv ((indFDRep B).ρ (e g) (e0 x)) =
      _root_.Representation.coind H'.subtype B'.ρ (e g) (e1.toLinearEquiv (e0 x)) :=
    _root_.Representation.IntertwiningMap.isIntertwining _ _ e1.toIntertwiningMap (e g) (e0 x)
  have h2 : e2.symm.toLinearEquiv
      (_root_.Representation.coind H.subtype BH'.ρ g (coindEquiv (e1.toLinearEquiv (e0 x)))) =
      (indFDRep BH).ρ g (e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv (e0 x)))) :=
    _root_.Representation.IntertwiningMap.isIntertwining _ _ e2.symm.toIntertwiningMap g
      (coindEquiv (e1.toLinearEquiv (e0 x)))
  have hIG : e0 (IG.ρ g x) = (indFDRep B).ρ (e g) (e0 x) :=
    LinearMap.congr_fun (action_res_obj_ρ e.toMonoidHom (indFDRep B) g) x
  change e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv (e0 (IG.ρ g x)))) =
    (indFDRep BH).ρ g (e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv (e0 x))))
  rw [hIG, ← h2]; congr 1; rw [h1]; ext y
  change (e1.toLinearEquiv (e0 x)).1 (e y * e g) = (e1.toLinearEquiv (e0 x)).1 (e (y * g))
  rw [map_mul]

private theorem mem_inducingDegrees_actionRes_of_mem {k : Type u} {G : Type v} {G' : Type w}
    [Field k] [Group G] [Group G'] (f : G ≃* G') (X : FDRep k G') {d : ℕ}
    (hd : d ∈ inducingDegrees X) :
    d ∈ inducingDegrees (G := G) ((Action.res (FGModuleCat k) f.toMonoidHom).obj X) := by
  obtain ⟨H', hH', B, _, ⟨iso⟩, rfl⟩ := mem_inducingDegrees_iff.mp hd
  let H : Subgroup G := H'.comap f.toMonoidHom
  have : H.FiniteIndex :=
    ⟨by rw [_root_.Subgroup.index_comap_of_surjective _ f.surjective]; exact hH'.index_ne_zero⟩
  let eqvH : H ≃* H' := (f.subgroupMap H).trans
    (_root_.MulEquiv.subgroupCongr
      (_root_.Subgroup.map_comap_eq_self_of_surjective f.surjective H'))
  have : Simple (show FDRep k H from (Action.res (FGModuleCat k) eqvH.toMonoidHom).obj B) :=
    simple_actionRes_of_surjective eqvH.surjective B
  obtain ⟨isoInd⟩ := nonempty_actionResMulEquivIndIso f eqvH (fun _ ↦ rfl) B
  exact mem_inducingDegrees_iff.mpr ⟨H, inferInstance,
    (Action.res (FGModuleCat k) eqvH.toMonoidHom).obj B, ‹_›,
    ⟨isoInd.symm ≪≫ (Action.res (FGModuleCat k) f.toMonoidHom).mapIso iso⟩,
    congrArg (fun V : FGModuleCat k ↦ Module.finrank k V) (Action.res_obj_V _ _ B)⟩

/-- Group-isomorphism invariance of `PaperLib.FDRep.inducingDegrees`. -/
theorem inducingDegrees_actionRes_mulEquiv {k : Type u} {G : Type v} {G' : Type w} [Field k]
    [Group G] [Group G'] (e : G ≃* G') (W : FDRep k G') :
    inducingDegrees (G := G) ((Action.res (FGModuleCat k) e.toMonoidHom).obj W) =
      inducingDegrees W := by
  ext d; refine ⟨fun hd ↦ ?_, mem_inducingDegrees_actionRes_of_mem e W⟩
  obtain ⟨H', hH', A', hA', ⟨iso'⟩, hd'⟩ := mem_inducingDegrees_iff.mp
    (mem_inducingDegrees_actionRes_of_mem e.symm ((Action.res (FGModuleCat k) e.toMonoidHom).obj W)
      hd)
  have hcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G' :=
    MonoidHom.ext e.apply_symm_apply
  have hiso : ((Action.res (FGModuleCat k) e.symm.toMonoidHom).obj
      ((Action.res (FGModuleCat k) e.toMonoidHom).obj W)) ≅ W :=
    (Action.resComp (FGModuleCat k) e.symm.toMonoidHom e.toMonoidHom).symm.app W ≪≫
      eqToIso (congrArg (fun φ ↦ (Action.res (FGModuleCat k) φ).obj W) hcomp) ≪≫
      (Action.resId (FGModuleCat k)).app W
  exact mem_inducingDegrees_iff.mpr ⟨H', hH', A', hA', ⟨iso' ≪≫ hiso⟩, hd'⟩

/-- Every simple monomial representation is pseudo-monomial ($1 \in D(W)$). -/
theorem IsMonomial.isPseudoMonomial {k : Type u} {G : Type v} [Field k] [Group G]
    {W : FDRep k G} [Simple W] (h : W.IsMonomial) : IsPseudoMonomial W := by
  obtain ⟨H, hH, χ, ⟨iso⟩⟩ := h
  exact ⟨‹_›, Nat.eq_one_of_dvd_one (Finset.gcd_dvd (mem_inducingDegrees_iff.mpr
    ⟨H, hH, _root_.FDRep.ofLinearCharacter χ, inferInstance, ⟨iso.symm⟩,
      _root_.FDRep.finrank_ofLinearCharacter χ⟩))⟩

/-- A group $G$ is a *pseudo-$M$-group* over $k$ if every simple $W \in \mathrm{FDRep}\ k\ G$ is
pseudo-monomial ($\gcd D(W) = 1$). -/
def IsPseudoMGroup (k : Type u) (G : Type v) [Field k] [Group G] : Prop :=
  ∀ (W : FDRep k G) [Simple W], IsPseudoMonomial W

/-- Definitional expansion of `PaperLib.FDRep.IsPseudoMGroup`. -/
theorem isPseudoMGroup_def (k : Type u) (G : Type v) [Field k] [Group G] :
    IsPseudoMGroup k G = (∀ (W : FDRep k G) [Simple W], IsPseudoMonomial W) := by
  rfl

/-- Logical characterization of `PaperLib.FDRep.IsPseudoMGroup`. -/
@[grind =] theorem isPseudoMGroup_iff (k : Type u) (G : Type v) [Field k] [Group G] :
    IsPseudoMGroup k G ↔ ∀ (W : FDRep k G) [Simple W], (inducingDegrees W).gcd id = 1 :=
  ⟨fun h W _ ↦ (h W).2, fun h W _ ↦ ⟨‹_›, h W⟩⟩

/-- Every $M$-group over $k$ is a pseudo-$M$-group over $k$. -/
theorem IsMGroup.isPseudoMGroup {k : Type u} {G : Type v} [Field k] [Group G]
    (h : _root_.FDRep.IsMGroup k G) : IsPseudoMGroup k G := fun W _ ↦
  IsMonomial.isPseudoMonomial (h.isMonomial (W := W))

/-- Group-isomorphism invariance of `PaperLib.FDRep.IsPseudoMGroup`. -/
theorem IsPseudoMGroup.of_mulEquiv {k : Type u} {G : Type v} {G' : Type w} [Field k] [Group G]
    [Group G'] (hG : IsPseudoMGroup k G) (e : G ≃* G') : IsPseudoMGroup k G' := by
  rw [isPseudoMGroup_iff] at hG ⊢; intro W _
  have := simple_actionRes_of_surjective (φ := e.toMonoidHom) e.surjective W
  rw [← inducingDegrees_actionRes_mulEquiv e W]; exact hG _

/-- **Prime-power degree pseudo-monomiality implies monomiality** (characteristic-free): if a
pseudo-monomial $W \in \mathrm{FDRep}\ k\ G$ has prime-power dimension $\dim_k W = q^m$ ($q$
prime), then $W$ is monomial (`FDRep.IsMonomial`). -/
theorem IsPseudoMonomial.isMonomial_of_prime_pow {k : Type u} {G : Type v} [Field k] [Group G]
    {W : FDRep k G} (hW : IsPseudoMonomial W) {q m : ℕ} (hq : q.Prime)
    (hdim : Module.finrank k W = q ^ m) :
    W.IsMonomial := by
  obtain ⟨_, hgcd⟩ := hW
  have hex1 : 1 ∈ inducingDegrees W := by
    by_contra hnot1
    have hdvd_all : ∀ d ∈ inducingDegrees W, q ∣ id d := fun d hd ↦ by
      obtain ⟨H, _, A, _, ⟨iso⟩, rfl⟩ := mem_inducingDegrees_iff.mp hd
      have hdvdW : Module.finrank k A ∣ q ^ m := by
        rw [← hdim, ← (_root_.FDRep.isoToLinearEquiv iso).finrank_eq, finrank_indFDRep]
        exact ⟨H.index, mul_comm _ _⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hq).mp hdvdW
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [pow_zero] at hi; exact False.elim (hnot1 (hi ▸ hd))
      · exact hi ▸ dvd_pow_self q hipos.ne'
    exact hq.not_dvd_one (hgcd ▸ Finset.dvd_gcd hdvd_all)
  obtain ⟨H, hH, A, _, ⟨iso⟩, hdimA⟩ := mem_inducingDegrees_iff.mp hex1
  obtain ⟨χ, ⟨eLin⟩⟩ := exists_ofLinearCharacter_iso_of_finrank_eq_one A hdimA
  exact ⟨H, hH, χ, ⟨iso.symm ≪≫ eqToIso (indFDRepFunctor_obj A).symm ≪≫
    (indFDRepFunctor (k := k) (S := H)).mapIso eLin.symm ≪≫ eqToIso (indFDRepFunctor_obj _)⟩⟩

end FDRep

namespace RepresentationTheory

open TauCeti

/-- Character-level degree set $D(\chi)$ for $\chi : G \to K$: the finite set of degrees $d$ of
irreducible subgroup characters $\psi \in \mathrm{Irr}_K(H)$ ($H \le G$) satisfying $\psi^G = \chi$.
-/
noncomputable def characterInducingDegrees {K : Type u} {G : Type v} [Field K] [Group G]
    [Finite G] (χ : G → K) (bound : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 bound).filter fun d ↦
    ∃ (H : Subgroup G) (ψ : H → K), ψ ∈ irreducibleCharacters K H ∧
      _root_.Subgroup.indClassFun H ψ = χ ∧ ψ 1 = (d : K)

/-- Definitional expansion of `PaperLib.RepresentationTheory.characterInducingDegrees`. -/
theorem characterInducingDegrees_def {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]
    (χ : G → K) (bound : ℕ) :
    characterInducingDegrees χ bound = by
      classical
      exact (Finset.Icc 1 bound).filter fun d ↦
        ∃ (H : Subgroup G) (ψ : H → K), ψ ∈ irreducibleCharacters K H ∧
          _root_.Subgroup.indClassFun H ψ = χ ∧ ψ 1 = (d : K) := by
  rfl

/-- Over a characteristic-zero field $K$, `characterInducingDegrees W.character (finrank K W)`
coincides with `PaperLib.FDRep.inducingDegrees W`. -/
@[simp] theorem characterInducingDegrees_character_eq {K : Type u} {G : Type v} [Field K]
    [CharZero K] [Group G] [Finite G] (W : FDRep K G) :
    characterInducingDegrees W.character (Module.finrank K W) = FDRep.inducingDegrees W := by
  classical
  ext d; simp only [characterInducingDegrees, Finset.mem_filter, Finset.mem_Icc,
    FDRep.mem_inducingDegrees_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, H, ψ, hψ, hind, hdeg⟩
    rcases mem_irreducibleCharacters_iff.mp hψ with ⟨n, ρ, hρ, rfl⟩
    let A : FDRep K H := _root_.FDRep.of ρ
    have : _root_.Representation.IsIrreducible A.ρ := hρ
    have : Simple A := _root_.FDRep.simple_of_isIrreducible A
    exact ⟨H, inferInstance, A, inferInstance, _root_.FDRep.nonempty_iso_of_character_eq _ _
      ((_root_.Subgroup.indClassFun_ofFDRep_character H A).symm.trans hind),
      Nat.cast_injective (R := K) ((_root_.Representation.char_one ρ).symm.trans hdeg)⟩
  · rintro ⟨H, hH, A, _, ⟨iso⟩, rfl⟩
    have := (_root_.FDRep.isIrreducible_of_simple A).nontrivial
    have hdim : Module.finrank K W = H.index * Module.finrank K A := by
      rw [← (_root_.FDRep.isoToLinearEquiv iso).finrank_eq, finrank_indFDRep]
    refine ⟨⟨Module.finrank_pos, hdim ▸ Nat.le_mul_of_pos_left _
      (Nat.pos_of_ne_zero hH.index_ne_zero)⟩, H, A.character, A.character_mem_irreducibleCharacters,
      ?_, _root_.FDRep.char_one A⟩
    rw [_root_.Subgroup.indClassFun_ofFDRep_character, _root_.FDRep.char_iso iso]

/-- Character-level characterization of `PaperLib.FDRep.IsPseudoMGroup` in characteristic zero. -/
theorem isPseudoMGroup_iff_forall_irreducibleCharacters {K : Type u} {G : Type v} [Field K]
    [CharZero K] [Group G] [Finite G] :
    FDRep.IsPseudoMGroup K G ↔
      ∀ χ ∈ irreducibleCharacters K G, ∃ d : ℕ, χ 1 = (d : K) ∧
        (characterInducingDegrees χ d).gcd id = 1 := by
  rw [FDRep.isPseudoMGroup_iff]
  refine ⟨fun hG χ hχ ↦ ?_, fun hχ W _ ↦ ?_⟩
  · rcases mem_irreducibleCharacters_iff.mp hχ with ⟨n, ρ, hρ, rfl⟩
    let W : FDRep K G := _root_.FDRep.of ρ
    have : _root_.Representation.IsIrreducible W.ρ := hρ
    have : Simple W := _root_.FDRep.simple_of_isIrreducible W
    exact ⟨Module.finrank K W, _root_.FDRep.char_one W,
      (characterInducingDegrees_character_eq W).symm ▸ hG W⟩
  · obtain ⟨d, hd, hgcd⟩ := hχ W.character W.character_mem_irreducibleCharacters
    rwa [Nat.cast_injective (R := K) (hd.symm.trans (_root_.FDRep.char_one W)),
      characterInducingDegrees_character_eq] at hgcd

/-- Character-level monomiality of prime-power-degree pseudo-monomial ordinary characters. -/
theorem exists_monomial_of_prime_pow_of_gcd_characterInducingDegrees {K : Type u} {G : Type v}
    [Field K] [CharZero K] [Group G] [Finite G] {χ : G → K} (hχ : χ ∈ irreducibleCharacters K G)
    {q m : ℕ} (hq : q.Prime) (hdeg : χ 1 = ((q ^ m : ℕ) : K))
    (hgcd : (characterInducingDegrees χ (q ^ m)).gcd id = 1) :
    ∃ (H : Subgroup G) (μ : H →* Kˣ), _root_.Subgroup.indClassFun H (fun h ↦ (μ h : K)) = χ := by
  rcases mem_irreducibleCharacters_iff.mp hχ with ⟨n, ρ, hρ, rfl⟩
  let W : FDRep K G := _root_.FDRep.of ρ
  have : _root_.Representation.IsIrreducible W.ρ := hρ
  have : Simple W := _root_.FDRep.simple_of_isIrreducible W
  have hcharW : W.character = ρ.character := rfl
  have hdim : Module.finrank K W = q ^ m :=
    Nat.cast_injective (R := K) ((_root_.FDRep.char_one W).symm.trans (hcharW ▸ hdeg))
  rw [← hcharW, ← hdim, characterInducingDegrees_character_eq] at hgcd
  obtain ⟨H, _, μ, ⟨iso⟩⟩ := FDRep.IsPseudoMonomial.isMonomial_of_prime_pow ⟨‹_›, hgcd⟩ hq hdim
  refine ⟨H, μ, ?_⟩
  rw [← hcharW, _root_.FDRep.char_iso iso, ← _root_.Subgroup.indClassFun_ofFDRep_character]
  exact congrArg (_root_.Subgroup.indClassFun H)
    (funext (_root_.FDRep.char_ofLinearCharacter μ)).symm

end RepresentationTheory

/-! ### 3. Isaacs' Theorems A and C and Taketa's Theorem -/

namespace FDRep
open TauCeti
section IsaacsOrdinary

/-- Semisimple kernel detection in characteristic zero: $g \in \ker X$ iff $g \in \ker W$ for every
simple $W \hookrightarrow X$. -/
theorem mem_ker_iff_forall_simple_hom {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G]
    [Finite G] (X : FDRep K G) (g : G) :
    g ∈ X.ρ.ker ↔ ∀ (W : FDRep K G) [Simple W], (∃ f : W ⟶ X, f ≠ 0) → g ∈ W.ρ.ker := by
  refine ⟨fun hg W _ ⟨f, hf⟩ ↦ ?_, fun hall ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢; ext w; apply injective_of_ne_zero hf
    rw [hom_comm_apply f g w, hg, one_apply_eq_self, one_apply_eq_self]
  · let _ : Fintype G := Fintype.ofFinite G
    have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    let M_X := _root_.Representation.asModule X.ρ
    have : IsSemisimpleModule K[G] M_X :=
      (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule X.ρ).mp
        inferInstance
    let eMod := _root_.Representation.asModuleEquiv X.ρ
    let T : Submodule K[G] M_X :=
      { carrier := {m : M_X | ∀ r : K[G], eMod (r • m) = X.ρ g (eMod (r • m))}
        add_mem' := fun {_ _} ha hb r ↦ by rw [smul_add, map_add, map_add, ← ha r, ← hb r]
        zero_mem' := fun _ ↦ by rw [smul_zero, map_zero, map_zero]
        smul_mem' := fun c m hm r ↦ by change eMod (r • (c • m)) = _; rw [← mul_smul]; exact hm _ }
    have hle : sSup {S : Submodule K[G] M_X | IsSimpleModule K[G] S} ≤ T :=
      sSup_le fun S hS m hm r ↦ by
        let _ : IsSimpleModule K[G] S := hS
        let σS : Subrepresentation X.ρ :=
          Subrepresentation.subrepresentationSubmoduleOrderIso.symm S
        have hσS_eq : σS.asSubmodule = S :=
          Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply S
        let WS : FDRep K G := _root_.FDRep.of σS.toRepresentation
        have hS_atom : IsAtom σS := by
          rw [← Subrepresentation.isSimpleModule_asSubmodule_iff, hσS_eq]; exact hS
        have : _root_.Representation.IsIrreducible WS.ρ :=
          _root_.Representation.isIrreducible_toRepresentation_of_isAtom hS_atom
        have : Simple WS := _root_.FDRep.simple_of_isIrreducible WS
        have := (_root_.FDRep.isIrreducible_of_simple WS).nontrivial
        let ι : WS ⟶ X := homOfIntertwining ⟨σS.toSubmodule.subtype, fun _ ↦ rfl⟩
        have hι : ι ≠ 0 := fun h0 ↦ by
          obtain ⟨s, hs⟩ := exists_ne (0 : WS); exact hs (Subtype.ext (congr_hom_apply h0 s))
        have hgWS := MonoidHom.mem_ker.mp (hall WS ⟨ι, hι⟩)
        have hrm_S : eMod (r • m) ∈ σS.toSubmodule :=
          show r • m ∈ σS.asSubmodule from hσS_eq.symm ▸ S.smul_mem r hm
        exact (congrArg Subtype.val (LinearMap.congr_fun hgWS ⟨eMod (r • m), hrm_S⟩)).symm
    rw [IsSemisimpleModule.sSup_simples_eq_top, top_le_iff] at hle
    rw [MonoidHom.mem_ker]; ext x
    have hx1 := (show eMod.symm x ∈ T from hle ▸ Submodule.mem_top) 1
    rw [one_smul, eMod.apply_symm_apply] at hx1; exact hx1.symm

/-- In characteristic zero, the common kernel of all simple $K[G]$-representations is trivial. -/
theorem iInf_ker_simple_eq_bot_of_charZero (K : Type u) (G : Type v) [Field K] [CharZero K]
    [Group G] [Finite G] :
    (⨅ (W : FDRep K G) (_ : Simple W), W.ρ.ker) = ⊥ := by
  let _ : Fintype G := Fintype.ofFinite G
  let reg : FDRep K G := _root_.FDRep.ofShrink (_root_.Representation.leftRegular K G)
  rw [_root_.Subgroup.eq_bot_iff_forall]; intro g hg
  have hreg : g ∈ reg.ρ.ker := (mem_ker_iff_forall_simple_hom reg g).mpr fun W _ _ ↦
    _root_.Subgroup.mem_iInf.mp (_root_.Subgroup.mem_iInf.mp hg W) ‹_›
  rw [(_root_.FDRep.ofShrinkEquiv (_root_.Representation.leftRegular K G)).ker_eq,
    MonoidHom.mem_ker] at hreg
  have h1 := LinearMap.congr_fun hreg (MonoidAlgebra.single (1 : G) (1 : K))
  rw [_root_.Representation.ofMulAction_single, smul_eq_mul, mul_one, one_apply_eq_self] at h1
  exact MonoidAlgebra.single_left_injective (one_ne_zero' K) h1

/-- Every non-trivial simple submodule of $\mathrm{Ind}_H^G 1_H$ has dimension $< [G : H]$, so any
subgroup $N \le G$ lying in the kernel of all simple modules of dimension $< [G : H]$ satisfies
$N \le H$ (characteristic zero). -/
theorem le_subgroup_of_forall_lt_index_le_ker {K : Type u} {G : Type v} [Field K]
    [CharZero K] [Group G] [Finite G] {N H : Subgroup G}
    (hmin : ∀ (W' : FDRep K G) [Simple W'], Module.finrank K W' < H.index → N ≤ W'.ρ.ker) :
    N ≤ H := by
  let oneH : FDRep K H := _root_.FDRep.ofLinearCharacter (1 : H →* Kˣ)
  let oneG : FDRep K G := _root_.FDRep.ofLinearCharacter (1 : G →* Kˣ)
  let θ : FDRep K G := indFDRep oneH
  have hker_le : θ.ρ.ker ≤ H := by
    rw [_root_.FDRep.ker_indFDRep_ofLinearCharacter]
    exact (_root_.Subgroup.normalCore_le _).trans (_root_.Subgroup.map_subtype_le _)
  refine fun g hg ↦ hker_le ((mem_ker_iff_forall_simple_hom θ g).mpr fun W' _ ⟨f₂, hf₂⟩ ↦ ?_)
  have eOne : _root_.Subgroup.resFDRep H oneG ≅ oneH := eqToIso <| by
    change (Action.res (FGModuleCat K) H.subtype).obj (_root_.FDRep.ofLinearCharacter 1) = _
    rw [_root_.FDRep.actionRes_obj_ofLinearCharacter]; rfl
  have := (_root_.FDRep.isIrreducible_of_simple oneH).nontrivial
  have heOne_ne : eOne.hom ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : oneH)
    have hid := congr_hom_apply (eOne.inv ≫= h0) x
    rw [Iso.inv_hom_id] at hid; exact hx hid
  let f₁ : oneG ⟶ θ := _root_.FDRep.resIndFDRepHomEquiv oneH oneG eOne.hom
  have hf₁ : f₁ ≠ 0 :=
    (_root_.FDRep.resIndFDRepHomEquiv oneH oneG).map_ne_zero_iff.mpr heOne_ne
  have hinj₁ := injective_of_ne_zero hf₁
  have hinj₂ := injective_of_ne_zero hf₂
  let R₁ : Submodule K θ := LinearMap.range f₁.hom.hom.hom
  let R₂ : Submodule K θ := LinearMap.range f₂.hom.hom.hom
  by_cases hdisj : R₁ ⊓ R₂ = ⊥
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
    have hR₁ : Module.finrank K R₁ = 1 :=
      (LinearMap.finrank_range_of_inj hinj₁).trans (_root_.FDRep.finrank_ofLinearCharacter _)
    have hR₂ : Module.finrank K R₂ = Module.finrank K W' := LinearMap.finrank_range_of_inj hinj₂
    rw [hdisj, finrank_bot, add_zero, hR₁, hR₂] at hsum
    have hle := Submodule.finrank_le (R₁ ⊔ R₂ : Submodule K θ)
    change Module.finrank K (R₁ ⊔ R₂ : Submodule K θ) ≤ Module.finrank K (indFDRep oneH) at hle
    rw [finrank_indFDRep, _root_.FDRep.finrank_ofLinearCharacter, mul_one] at hle
    exact hmin W' (by omega) hg
  · obtain ⟨y, ⟨hy₁, w₀, rfl⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdisj
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ hy0 (by rw [h0, map_zero])
    let S : Subrepresentation W'.ρ :=
      { toSubmodule := R₁.comap f₂.hom.hom.hom
        apply_mem_toSubmodule := fun x {w} hw ↦ by
          rcases hw with ⟨u, hu⟩
          exact ⟨oneG.ρ x u, by rw [hom_comm_apply f₁ x u, hu, ← hom_comm_apply f₂ x w]⟩ }
    have hStop : S = ⊤ :=
      ((_root_.FDRep.isIrreducible_of_simple W').eq_bot_or_eq_top S).resolve_left
      fun hbot ↦ hw₀ (by
        have hm : w₀ ∈ S.toSubmodule := hy₁
        have h0 := congrArg Subrepresentation.toSubmodule hbot
        rw [Subrepresentation.toSubmodule_bot] at h0; rwa [h0, Submodule.mem_bot] at hm)
    rw [MonoidHom.mem_ker]; ext w
    obtain ⟨u, hu⟩ : f₂.hom.hom.hom w ∈ R₁ := show w ∈ S.toSubmodule from hStop ▸ Submodule.mem_top
    have hone : oneG.ρ g u = u := by
      have hker1 : oneG.ρ.ker = ⊤ := by rw [_root_.FDRep.ker_ofLinearCharacter]; ext; simp
      exact LinearMap.congr_fun (MonoidHom.mem_ker.mp (hker1.symm ▸ _root_.Subgroup.mem_top g)) u
    refine hinj₂ ?_
    change f₂.hom.hom.hom (W'.ρ g w) = f₂.hom.hom.hom w
    rw [hom_comm_apply f₂ g w, ← hu, ← hom_comm_apply f₁ g u, hone]

/-- **Isaacs' Generalized Taketa Theorem (Ordinary Characters)**: let $\mathcal{F}$ be a class of
finite groups (`PaperLib.Group.IsGroupClass ℱ`) and $K$ a characteristic-zero field. If for every
simple $W \in \mathrm{FDRep}\ K\ G$ there exist $H \le G$ and a simple
$A \in \mathrm{FDRep}\ K\ H$ with $\mathrm{Ind}_H^G A \cong W$ and $H / \ker A \in \mathcal{F}$,
then $G \in \mathcal{F}$. -/
theorem mem_isGroupClass_of_forall_simple_induced {ℱ : ∀ (H : Type v) [Group H] [Finite H], Prop}
    (hℱ : Group.IsGroupClass ℱ) {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G]
    [Finite G] (hind : ∀ (W : FDRep K G) [Simple W],
      ∃ (H : Subgroup G) (A : FDRep K H) (_ : Simple A),
        Nonempty (indFDRep A ≅ W) ∧ ℱ (H ⧸ A.ρ.ker)) : ℱ G := by
  classical
  set N : Subgroup G := Subgroup.classResidual ℱ G; suffices hNbot : N = ⊥ from
    (Subgroup.classResidual_eq_bot_iff hℱ).mp hNbot
  by_contra hNne
  obtain ⟨⟨g₀, hg₀N⟩, hg₀1⟩ := _root_.Subgroup.ne_bot_iff_exists_ne_one.mp hNne
  have hex : ∃ n : ℕ, ∃ (W : FDRep K G) (_ : Simple W), Module.finrank K W = n ∧ ¬ N ≤ W.ρ.ker := by
    by_contra! hall
    have hg_ker : g₀ ∈ (⨅ (W : FDRep K G) (_ : Simple W), W.ρ.ker) :=
      _root_.Subgroup.mem_iInf.mpr fun W ↦ _root_.Subgroup.mem_iInf.mpr fun hW ↦
        hall _ W hW rfl hg₀N
    rw [iInf_ker_simple_eq_bot_of_charZero K G, _root_.Subgroup.mem_bot] at hg_ker
    exact hg₀1 (Subtype.ext hg_ker)
  obtain ⟨W, _, hdimW, hNW⟩ := Nat.find_spec hex
  have hmin : ∀ (W' : FDRep K G) [Simple W'], Module.finrank K W' < Module.finrank K W →
      N ≤ W'.ρ.ker := fun W' _ hlt ↦ by
    by_contra hnot; exact Nat.find_min hex (hdimW ▸ hlt) ⟨W', ‹_›, rfl, hnot⟩
  obtain ⟨H, A, _, ⟨iso⟩, hHA⟩ := hind W
  have := (_root_.FDRep.isIrreducible_of_simple A).nontrivial
  have hidx_le : H.index ≤ Module.finrank K W := by
    rw [← (_root_.FDRep.isoToLinearEquiv iso).finrank_eq, finrank_indFDRep]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hNH : N ≤ H := le_subgroup_of_forall_lt_index_le_ker
    fun W' _ hlt ↦ hmin W' (lt_of_lt_of_le hlt hidx_le)
  have hmap_eq : (Subgroup.classResidual ℱ H).map H.subtype = N :=
    Subgroup.map_classResidual_eq_of_classResidual_le hℱ hNH
  have hN_map : N ≤ (A.ρ.ker.map H.subtype).normalCore :=
    _root_.Subgroup.normal_le_normalCore.mpr (hmap_eq ▸ _root_.Subgroup.map_mono
      (Subgroup.classResidual_le_of_normal hHA))
  exact hNW ((ker_eq_of_iso iso) ▸ hN_map.trans (_root_.FDRep.normalCore_map_ker_le_ker_indFDRep A))

/-- **Taketa's Theorem**: every finite $M$-group over a characteristic-zero field is solvable. -/
theorem IsMGroup.isSolvable {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G] [Finite G]
    (hG : _root_.FDRep.IsMGroup K G) : _root_.Group.IsSolvable G := by
  refine mem_isGroupClass_of_forall_simple_induced (K := K) Group.isGroupClass_isSolvable
    fun W _ ↦ ?_
  obtain ⟨H, _, χ, ⟨iso⟩⟩ := hG.isMonomial (W := W)
  refine ⟨H, _root_.FDRep.ofLinearCharacter χ, inferInstance, ⟨iso.symm⟩, ⟨⟨1, ?_⟩⟩⟩
  rw [_root_.Subgroup.derivedSeries_succ, _root_.Subgroup.derivedSeries_zero,
    _root_.Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro q₁ _ q₂ _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
  rw [QuotientGroup.coe_mk', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    _root_.FDRep.ker_ofLinearCharacter, MonoidHom.mem_ker]
  simp only [mul_inv_rev, map_mul, map_inv]
  rw [mul_comm (χ a), mul_assoc, inv_mul_cancel_left, inv_mul_cancel]

/-- If $N \trianglelefteq G$ is a perfect normal subgroup (`commutator N = ⊤`) and a simple
$W \in \mathrm{FDRep}\ k\ G$ satisfies $N \not\le \ker W$, then every simple constituent
$\alpha \in \mathrm{FDRep}\ k\ N$ of $W|_N$ has $\dim_k \alpha > 1$ (characteristic-free). -/
theorem one_lt_finrank_of_commutator_eq_top_of_not_le_ker {k : Type u} {G : Type v} [Field k]
    [Group G] {N : Subgroup G} [N.Normal] (hperf : _root_.commutator N = ⊤)
    (W : FDRep k G) [Simple W] (hNW : ¬ N ≤ W.ρ.ker)
    (α : FDRep k N) [Simple α] (hWα : W.LiesOver N.subtype α) :
    1 < Module.finrank k α := by
  have := _root_.FDRep.isIrreducible_of_simple W
  have := (_root_.FDRep.isIrreducible_of_simple α).nontrivial
  have hpos : 0 < Module.finrank k α := Module.finrank_pos
  by_contra! hle1
  have hdim1 : Module.finrank k α = 1 := by omega
  obtain ⟨f, hf⟩ := _root_.FDRep.liesOver_iff.mp hWα
  let fLin : α →ₗ[k] W := f.hom.hom.hom
  let σ : Subrepresentation (W.ρ.comp N.subtype) :=
    { toSubmodule := LinearMap.range fLin
      apply_mem_toSubmodule := fun n {x} hx ↦ by
        rcases hx with ⟨v, rfl⟩
        have hc := hom_comm_apply f n v
        rw [action_res_obj_ρ N.subtype W n] at hc
        exact ⟨α.ρ n v, hc⟩ }
  have hσ_ne : σ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : α)
    have hm : fLin v ∈ σ.toSubmodule := ⟨v, rfl⟩
    have h0 := congrArg Subrepresentation.toSubmodule hbot
    rw [Subrepresentation.toSubmodule_bot] at h0; rw [h0, Submodule.mem_bot] at hm
    exact hv (injective_of_ne_zero hf (hm.trans (map_zero _).symm))
  have hdimσ : Module.finrank k σ.toSubmodule = 1 :=
    (LinearMap.finrank_range_of_inj (injective_of_ne_zero hf)).trans hdim1
  refine hNW fun x hx ↦ ?_
  let n : N := ⟨x, hx⟩
  let fixSub : Submodule k W := LinearMap.eqLocus (W.ρ x) LinearMap.id
  have hle : (⨆ g : G, (_root_.Representation.conjSubrep W.ρ g σ).toSubmodule) ≤ fixSub :=
    iSup_le fun g ↦ by
      let U : FDRep k N :=
        _root_.FDRep.of (_root_.Representation.conjSubrep W.ρ g σ).toRepresentation
      have hdimU : Module.finrank k U = 1 :=
        (_root_.Representation.conjSubrepEquiv W.ρ g σ).toLinearEquiv.finrank_eq.symm.trans hdimσ
      obtain ⟨φ, ⟨eLin⟩⟩ := exists_ofLinearCharacter_iso_of_finrank_eq_one U hdimU
      have hcomm_le : _root_.commutator N ≤ φ.ker :=
        _root_.Subgroup.commutator_le.mpr fun a _ b _ ↦ by
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
            mul_comm]
      rw [hperf, top_le_iff] at hcomm_le
      have hn_ker : n ∈ U.ρ.ker := by
        rw [← ker_eq_of_iso eLin, _root_.FDRep.ker_ofLinearCharacter]
        exact hcomm_le.symm ▸ _root_.Subgroup.mem_top n
      intro w hw
      have hu := LinearMap.congr_fun (MonoidHom.mem_ker.mp hn_ker) (⟨w, hw⟩ : U)
      rw [one_apply_eq_self] at hu
      exact congrArg Subtype.val hu
  rw [_root_.Representation.iSup_conjSubrep_eq_top W.ρ hσ_ne, top_le_iff] at hle
  rw [MonoidHom.mem_ker]; ext w
  exact show w ∈ fixSub from hle ▸ Submodule.mem_top

/-- **Isaacs' Theorem C (Ordinary Pseudo-$M$-Groups are Solvable)**: every finite pseudo-$M$-group
over an algebraically closed field $K$ of characteristic zero is solvable. -/
theorem IsPseudoMGroup.isSolvable {K : Type u} {G : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Group G] [Finite G] (hG : IsPseudoMGroup K G) :
    _root_.Group.IsSolvable G := by
  classical
  set N : Subgroup G := Subgroup.solvableResidual G
  suffices hNbot : N = ⊥ from
    (Subgroup.classResidual_eq_bot_iff Group.isGroupClass_isSolvable).mp hNbot
  by_contra hNne
  obtain ⟨⟨g₀, hg₀N⟩, hg₀1⟩ := _root_.Subgroup.ne_bot_iff_exists_ne_one.mp hNne
  have hex : ∃ n : ℕ, ∃ (W : FDRep K G) (_ : Simple W),
      Module.finrank K W = n ∧ ¬ N ≤ W.ρ.ker := by
    by_contra! hall
    have hg_ker : g₀ ∈ (⨅ (W : FDRep K G) (_ : Simple W), W.ρ.ker) :=
      _root_.Subgroup.mem_iInf.mpr fun W ↦ _root_.Subgroup.mem_iInf.mpr fun hW ↦
        hall _ W hW rfl hg₀N
    rw [iInf_ker_simple_eq_bot_of_charZero K G, _root_.Subgroup.mem_bot] at hg_ker
    exact hg₀1 (Subtype.ext hg_ker)
  obtain ⟨W, _, hdimW, hNW⟩ := Nat.find_spec hex
  have hmin : ∀ (W' : FDRep K G) [Simple W'], Module.finrank K W' < Module.finrank K W →
      N ≤ W'.ρ.ker := fun W' _ hlt ↦ by
    by_contra hnot; exact Nat.find_min hex (hdimW ▸ hlt) ⟨W', ‹_›, rfl, hnot⟩
  have := (_root_.FDRep.isIrreducible_of_simple W).nontrivial
  obtain ⟨σα, hσα⟩ := _root_.Representation.exists_isAtom (W.ρ.comp N.subtype)
  let α : FDRep K N := _root_.FDRep.of σα.toRepresentation
  have : _root_.Representation.IsIrreducible α.ρ :=
    _root_.Representation.isIrreducible_toRepresentation_of_isAtom hσα
  have : Simple α := _root_.FDRep.simple_of_isIrreducible α
  have hWα : W.LiesOver N.subtype α := _root_.FDRep.liesOver_of_ne_bot W N.subtype hσα.1
  have hgt1 : 1 < Module.finrank K α := one_lt_finrank_of_commutator_eq_top_of_not_le_ker
    Subgroup.commutator_solvableResidual_eq_top W hNW α hWα
  have hex_ndvd : ∃ d ∈ inducingDegrees W, ¬ Module.finrank K α ∣ d := by
    by_contra! hall
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hgt1 ((hG W).2 ▸ Finset.dvd_gcd hall)
  obtain ⟨d, hd, hndvd⟩ := hex_ndvd
  obtain ⟨H, _, ψ, _, ⟨isoW⟩, rfl⟩ := mem_inducingDegrees_iff.mp hd
  have := (_root_.FDRep.isIrreducible_of_simple ψ).nontrivial
  have hidx_le : H.index ≤ Module.finrank K W := by
    rw [← (_root_.FDRep.isoToLinearEquiv isoW).finrank_eq, finrank_indFDRep]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hNH : N ≤ H := le_subgroup_of_forall_lt_index_le_ker
    fun W' _ hlt ↦ hmin W' (lt_of_lt_of_le hlt hidx_le)
  let NH_H : Subgroup H := N.subgroupOf H
  have : NH_H.Normal := _root_.Subgroup.normal_subgroupOf
  obtain ⟨σβ, hσβ⟩ := _root_.Representation.exists_isAtom (ψ.ρ.comp NH_H.subtype)
  let β₁ : FDRep K NH_H := _root_.FDRep.of σβ.toRepresentation
  have : _root_.Representation.IsIrreducible β₁.ρ :=
    _root_.Representation.isIrreducible_toRepresentation_of_isAtom hσβ
  have : Simple β₁ := _root_.FDRep.simple_of_isIrreducible β₁
  obtain ⟨fβ, hfβ⟩ :=
    _root_.FDRep.liesOver_iff.mp (_root_.FDRep.liesOver_of_ne_bot ψ NH_H.subtype hσβ.1)
  obtain ⟨pβ, hpβ_id⟩ := exists_retraction_of_ne_zero ψ β₁ hfβ
  obtain ⟨hfinβ₁, eβ₁, _, ⟨isoβ₁⟩⟩ := ψ.clifford_restrict_iso_of_isAtom σβ hσβ
  let _ : Finite (H ⧸ inertia β₁) := hfinβ₁
  have hdimψ₁ : Module.finrank K ψ = eβ₁ * Nat.card (H ⧸ inertia β₁) * Module.finrank K β₁ := by
    have heq := (_root_.FDRep.isoToLinearEquiv isoβ₁).finrank_eq
    change Module.finrank K ψ = Module.finrank K (β₁.cliffordSum eβ₁) at heq
    rw [heq, _root_.FDRep.finrank_cliffordSum]; ring
  let πH : _root_.Subgroup.resFDRep H W ⟶ ψ :=
    (_root_.FDRep.resIndFDRepHomEquiv ψ W).symm isoW.inv
  have hπH : πH ≠ 0 :=
    (_root_.FDRep.resIndFDRepHomEquiv ψ W).symm.map_ne_zero_iff.mpr fun h0 ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hid := congr_hom_apply (h0 =≫ isoW.hom) w
    rw [Iso.inv_hom_id] at hid
    have hid' : w = isoW.hom.hom.hom.hom 0 := hid
    rw [map_zero] at hid'; exact hw hid'
  have hπH_surj := surjective_of_ne_zero hπH
  let eNH : N ≃* NH_H := (_root_.Subgroup.subgroupOfEquivOfLe hNH).symm
  let βN : FDRep K N := (Action.res (FGModuleCat K) eNH.toMonoidHom).obj β₁
  have : Simple βN := simple_actionRes_of_surjective eNH.surjective β₁
  let pWN : _root_.Subgroup.resFDRep N W ⟶ βN :=
    (Action.res (FGModuleCat K) (NH_H.subtype.comp eNH.toMonoidHom)).map πH ≫
      (Action.res (FGModuleCat K) eNH.toMonoidHom).map pβ
  have := (_root_.FDRep.isIrreducible_of_simple β₁).nontrivial
  have hpWN_ne : pWN ≠ 0 := fun h0 ↦ by
    obtain ⟨b, hb⟩ := exists_ne (0 : β₁)
    obtain ⟨w, hw⟩ := hπH_surj (fβ.hom.hom.hom b)
    have hz := congr_hom_apply h0 w
    change pβ.hom.hom.hom (πH.hom.hom.hom w) = 0 at hz
    rw [hw] at hz
    exact hb ((congr_hom_apply hpβ_id b).symm.trans hz)
  have hWβN : W.LiesOver N.subtype βN := liesOver_of_hom_res_ne_zero W βN hpWN_ne
  obtain ⟨-, -, hdim_eq⟩ := exists_conjNormal_iso_of_liesOver W βN α hWβN hWα
  have hβ_eq : Module.finrank K β₁ = Module.finrank K α := hdim_eq
  exact hndvd (hβ_eq ▸ ⟨eβ₁ * Nat.card (H ⧸ inertia β₁), by rw [hdimψ₁]; ring⟩)

/-- Non-abelian positive witness: `DihedralGroup 4` is a pseudo-$M$-group over `ℂ`. -/
theorem isPseudoMGroup_complex_dihedralGroupFour : IsPseudoMGroup ℂ (DihedralGroup 4) :=
  IsMGroup.isPseudoMGroup _root_.FDRep.isMGroup_complex_dihedralGroupFour

/-- Non-solvable negative witness: `alternatingGroup (Fin 5)` is not a pseudo-$M$-group over any
algebraically closed field $K$ of characteristic zero. -/
theorem not_isPseudoMGroup_alternatingGroup_fin_five (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] : ¬ IsPseudoMGroup K (alternatingGroup (Fin 5)) := fun hG ↦
  Group.not_isPiSeparable_two_alternatingGroup_fin_five.2
    (@Group.IsSolvable.isPiSeparable {2} _ _ _ hG.isSolvable)

end IsaacsOrdinary
end FDRep
end PaperLib
