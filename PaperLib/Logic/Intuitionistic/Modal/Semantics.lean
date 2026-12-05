module

public import PaperLib.Logic.Intuitionistic.Modal.Syntax
public import Mathlib.Data.Fintype.Card

/-!
# Birelational Kripke Semantics and Soundness for Constructive Modal Logic

Birelational Kripke frames (`PaperLib.IntuitionisticModal.CKFrame`) with a maximal exploding
world, persistent valuations (`PaperLib.IntuitionisticModal.CKValuation`), intuitionistic modal
forcing (`PaperLib.IntuitionisticModal.IntModalFormula.CKForces`,
`PaperLib.IntuitionisticModal.IntBoxFormula.CKForces`), semantic consequence
(`PaperLib.IntuitionisticModal.IntModalFormula.CKEntails`), soundness of
$\mathsf{CK} \oplus \mathrm{Ax}$ and $\mathsf{CK}_{\Box}$
(`PaperLib.IntuitionisticModal.CKDerives.sound`,
`PaperLib.IntuitionisticModal.CKBoxDerives.sound`), standard Fischer Servi and forward-confluence
frame conditions (`PaperLib.IntuitionisticModal.CKFrame.SatisfiesNdSuff`,
`PaperLib.IntuitionisticModal.CKFrame.SatisfiesCdStrong`,
`PaperLib.IntuitionisticModal.CKFrame.SatisfiesIdbWeak`), and nontrivial finite witnesses.

## Main definitions

- `PaperLib.IntuitionisticModal.CKFrame`, `PaperLib.IntuitionisticModal.CKFrame.toPreorder`,
  `PaperLib.IntuitionisticModal.CKFrame.mapEquiv`, `PaperLib.IntuitionisticModal.CKFrame.ulift`.
- `PaperLib.IntuitionisticModal.CKValuation`,
  `PaperLib.IntuitionisticModal.CKValuation.constUniv`,
  `PaperLib.IntuitionisticModal.CKValuation.mapEquiv`,
  `PaperLib.IntuitionisticModal.CKValuation.ulift`,
  `PaperLib.IntuitionisticModal.CKValuation.preimage`,
  `PaperLib.IntuitionisticModal.CKValuation.subst`.
- `PaperLib.IntuitionisticModal.IntModalFormula.CKForces`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.CKForces`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ValidInConseq`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ValidOnFrameConseq`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ValidOnFrame`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ValidOnFrameAxioms`,
  `PaperLib.IntuitionisticModal.IntModalFormula.CKEntails`.
- `PaperLib.IntuitionisticModal.CKFrame.SatisfiesNdSuff`,
  `PaperLib.IntuitionisticModal.CKFrame.SatisfiesCdStrong`,
  `PaperLib.IntuitionisticModal.CKFrame.SatisfiesIdbWeak`,
  `PaperLib.IntuitionisticModal.CKFrame.boolIKFrame`.

## Main results

- `PaperLib.IntuitionisticModal.IntModalFormula.CKForces.mono`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckForces_expl`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckForces_bind`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckForces_map`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckForces_mapEquiv`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckForces_ulift`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.ckForces_toIntModalFormula_iff`.
- `PaperLib.IntuitionisticModal.IntModalFormula.ValidOnFrame.bind`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ValidOnFrame.of_mem_substClosure`,
  `PaperLib.IntuitionisticModal.CKDerives.ckForces_of_forall_ckForces`,
  `PaperLib.IntuitionisticModal.CKDerives.sound`,
  `PaperLib.IntuitionisticModal.CKDerives.sound_empty`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.sound`.
- `PaperLib.IntuitionisticModal.CKFrame.SatisfiesNdSuff.validOnFrame_axNdFormula`,
  `PaperLib.IntuitionisticModal.CKFrame.SatisfiesCdStrong.validOnFrame_axCdSchema`,
  `PaperLib.IntuitionisticModal.CKFrame.SatisfiesCdStrong.validOnFrame_axWCDSchema`,
  `PaperLib.IntuitionisticModal.CKFrame.SatisfiesIdbWeak.validOnFrame_axIdbSchema_of_cdStrong`,
  `PaperLib.IntuitionisticModal.CKFrame.exists_nontrivial_ckFrame_ik_conditions`.

## References

- H. Ono, *On Some Intuitionistic Modal Logics*, Publ. RIMS **13** (1977), 687–722,
  `doi:10.2977/prims/1195189604`.
- D. Wijesekera, *Constructive modal logics I*, Ann. Pure Appl. Logic **50** (1990), 271–301,
  `doi:10.1016/0168-0072(90)90059-b`.
- F. Wolter and M. Zakharyaschev, *Intuitionistic Modal Logic*, in *Logic at Work*, Springer, 1999,
  pp. 227–238, `doi:10.1007/978-94-017-2109-7_17`.
- R. Arisaka, A. Das, and L. Straßburger, *On Nested Sequents for Constructive Modal Logics*,
  Log. Methods Comput. Sci. **11** (2015), no. 3, `doi:10.2168/lmcs-11(3:7)2015`.
-/

public section

universe u v w w₁ w₂ w₃

namespace PaperLib.IntuitionisticModal

/-! ### Birelational `CK` Frames and Persistent Valuations -/

/-- A birelational `CK`-frame `(W, ≤, expl, R)` consisting of a preorder `leRel ⊆ W × W`, a
maximal exploding world `expl : W`, and a modal relation `relSet ⊆ W × W` satisfying
`(expl, x) ∈ relSet ↔ x = expl`. -/
@[ext]
structure CKFrame (W : Type w) : Type w where
  /-- Intuitionistic accessibility preorder `leRel ⊆ W × W`. -/ leRel : Set (W × W)
  /-- Reflexivity of `leRel`. -/ leRel_refl : ∀ x, (x, x) ∈ leRel
  /-- Transitivity of `leRel`. -/
  leRel_trans : ∀ {x y z}, (x, y) ∈ leRel → (y, z) ∈ leRel → (x, z) ∈ leRel
  /-- Designated exploding world forcing every formula. -/ expl : W
  /-- Maximality of `expl` under `leRel`. -/
  eq_of_expl_leRel : ∀ {x}, (expl, x) ∈ leRel → x = expl
  /-- Modal accessibility relation `relSet ⊆ W × W`. -/ relSet : Set (W × W)
  /-- Modal accessibility from `expl` characterizes `expl`. -/
  relSet_expl_iff : ∀ {x}, (expl, x) ∈ relSet ↔ x = expl

namespace CKFrame
section Basic
variable {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}
/-- Intuitionistic accessibility preorder `F.le x y` (`(x, y) ∈ F.leRel`). -/
@[expose] def le (F : CKFrame W) (x y : W) : Prop := (x, y) ∈ F.leRel

/-- Characterization of `F.le x y` in terms of `F.leRel`. -/
@[grind =] theorem le_iff_mem_leRel (F : CKFrame W) (x y : W) :
    F.le x y ↔ (x, y) ∈ F.leRel := Iff.rfl

/-- Reflexivity of `F.le`. -/
theorem le_refl (F : CKFrame W) (x : W) : F.le x x := F.leRel_refl x

/-- Transitivity of `F.le`. -/
theorem le_trans (F : CKFrame W) {x y z : W} (hxy : F.le x y) (hyz : F.le y z) : F.le x z :=
  F.leRel_trans hxy hyz

/-- Maximality of `F.expl` under `F.le`. -/
theorem eq_of_expl_le (F : CKFrame W) {x : W} (hx : F.le F.expl x) : x = F.expl :=
  F.eq_of_expl_leRel hx

/-- Modal accessibility relation `F.rel x y` (`(x, y) ∈ F.relSet`). -/
@[expose] def rel (F : CKFrame W) (x y : W) : Prop := (x, y) ∈ F.relSet

/-- Characterization of `F.rel x y` in terms of `F.relSet`. -/
@[grind =] theorem rel_iff_mem_relSet (F : CKFrame W) (x y : W) :
    F.rel x y ↔ (x, y) ∈ F.relSet := Iff.rfl

/-- Modal accessibility from `F.expl` characterizes `F.expl`. -/
theorem rel_expl_iff (F : CKFrame W) {x : W} : F.rel F.expl x ↔ x = F.expl :=
  F.relSet_expl_iff

/-- Characterization of `F.le F.expl x` as `x = F.expl`. -/
@[simp, grind =] theorem expl_le_iff (F : CKFrame W) {x : W} : F.le F.expl x ↔ x = F.expl :=
  ⟨F.eq_of_expl_le, fun h ↦ h ▸ F.le_refl F.expl⟩

/-- The exploding world is always modally related to itself. -/
@[simp, grind .] theorem rel_expl_self (F : CKFrame W) : F.rel F.expl F.expl :=
  F.rel_expl_iff.mpr rfl

/-- The intuitionistic preorder `Preorder W` induced by `F : CKFrame W`. -/
@[expose, instance_reducible] def toPreorder (F : CKFrame W) : Preorder W where
  le := F.le; le_refl := F.le_refl; le_trans _ _ _ := F.le_trans

/-- Order relation of `F.toPreorder` coincides with `F.le`. -/
@[simp] lemma toPreorder_le (F : CKFrame W) (x y : W) : F.toPreorder.le x y ↔ F.le x y := Iff.rfl

/-- Transport a `CKFrame W₁` along an equivalence `e : W₁ ≃ W₂`. -/
@[expose] def mapEquiv (e : W₁ ≃ W₂) (F : CKFrame W₁) : CKFrame W₂ where
  leRel := {p | (e.symm p.1, e.symm p.2) ∈ F.leRel}
  leRel_refl x := F.leRel_refl (e.symm x)
  leRel_trans hxy hyz := F.leRel_trans hxy hyz
  expl := e F.expl
  eq_of_expl_leRel {x} h :=
    e.symm_apply_eq.mp (F.eq_of_expl_leRel (e.symm_apply_apply F.expl ▸ h))
  relSet := {p | (e.symm p.1, e.symm p.2) ∈ F.relSet}
  relSet_expl_iff {x} := by
    change (e.symm (e F.expl), e.symm x) ∈ F.relSet ↔ x = e F.expl
    rw [e.symm_apply_apply, F.relSet_expl_iff, e.symm_apply_eq]

/-- Intuitionistic accessibility on `F.mapEquiv e`. -/
@[simp, grind =] lemma mapEquiv_le (e : W₁ ≃ W₂) (F : CKFrame W₁) (x y : W₂) :
    (F.mapEquiv e).le x y ↔ F.le (e.symm x) (e.symm y) := Iff.rfl

/-- Intuitionistic accessibility on `F.mapEquiv e` evaluated on `e`-images. -/
theorem mapEquiv_le_apply (e : W₁ ≃ W₂) (F : CKFrame W₁) (x y : W₁) :
    (F.mapEquiv e).le (e x) (e y) ↔ F.le x y := by simp

/-- Exploding world of `F.mapEquiv e`. -/
@[simp, grind =] lemma mapEquiv_expl (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    (F.mapEquiv e).expl = e F.expl := rfl

/-- Modal accessibility on `F.mapEquiv e`. -/
@[simp, grind =] lemma mapEquiv_rel (e : W₁ ≃ W₂) (F : CKFrame W₁) (x y : W₂) :
    (F.mapEquiv e).rel x y ↔ F.rel (e.symm x) (e.symm y) := Iff.rfl

/-- Modal accessibility on `F.mapEquiv e` evaluated on `e`-images. -/
theorem mapEquiv_rel_apply (e : W₁ ≃ W₂) (F : CKFrame W₁) (x y : W₁) :
    (F.mapEquiv e).rel (e x) (e y) ↔ F.rel x y := by simp

/-- Transporting along `Equiv.refl` fixes every `CKFrame`. -/
@[simp, grind =] theorem mapEquiv_refl (F : CKFrame W) :
    F.mapEquiv (Equiv.refl W) = F := rfl

/-- Transporting along `e` then `e.symm` recovers `F`. -/
@[simp, grind =] theorem mapEquiv_symm_mapEquiv (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    (F.mapEquiv e).mapEquiv e.symm = F := by ext <;> simp [mapEquiv]

/-- Composition law for `CKFrame.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_trans (e₁ : W₁ ≃ W₂) (e₂ : W₂ ≃ W₃) (F : CKFrame W₁) :
    F.mapEquiv (e₁.trans e₂) = (F.mapEquiv e₁).mapEquiv e₂ := by ext <;> simp [mapEquiv]

/-- Universe-lift a `CKFrame W` to `CKFrame (ULift.{v, w} W)`. -/
@[expose] def ulift (F : CKFrame W) : CKFrame (ULift.{v, w} W) where
  leRel := {p | (p.1.down, p.2.down) ∈ F.leRel}
  leRel_refl x := F.leRel_refl x.down
  leRel_trans hxy hyz := F.leRel_trans hxy hyz
  expl := ULift.up F.expl
  eq_of_expl_leRel h := ULift.ext (F.eq_of_expl_leRel h)
  relSet := {p | (p.1.down, p.2.down) ∈ F.relSet}
  relSet_expl_iff :=
    ⟨fun h ↦ ULift.ext (F.relSet_expl_iff.mp h),
     fun h ↦ F.relSet_expl_iff.mpr (congrArg ULift.down h)⟩

/-- Intuitionistic accessibility on `F.ulift`. -/
@[simp, grind =] lemma ulift_le (F : CKFrame W) (x y : ULift.{v, w} W) :
    (ulift.{v} F).le x y ↔ F.le x.down y.down := Iff.rfl

/-- Exploding world of `F.ulift`. -/
@[simp, grind =] lemma ulift_expl (F : CKFrame W) : (ulift.{v} F).expl = ULift.up F.expl := rfl

/-- Modal accessibility on `F.ulift`. -/
@[simp, grind =] lemma ulift_rel (F : CKFrame W) (x y : ULift.{v, w} W) :
    (ulift.{v} F).rel x y ↔ F.rel x.down y.down := Iff.rfl

/-- Universe lifting agrees definitionally with `mapEquiv Equiv.ulift.symm`. -/
theorem ulift_eq_mapEquiv (F : CKFrame W) : ulift.{v} F = F.mapEquiv Equiv.ulift.symm := rfl

/-- Default single-relation discrete `CKFrame` on any inhabited carrier `W`. -/
instance instInhabited [Inhabited W] : Inhabited (CKFrame W) :=
  ⟨{ leRel := {p | p.1 = p.2}, leRel_refl _ := rfl, leRel_trans h₁ h₂ := h₁.trans h₂,
     expl := default, eq_of_expl_leRel h := h.symm,
     relSet := {p | p.1 = default ∧ p.2 = default},
     relSet_expl_iff := ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩ }⟩
end Basic
end CKFrame

/-- Persistent valuation `V : P → Set W` on a `CKFrame W` such that `F.expl ∈ V p` for all `p`. -/
@[ext]
structure CKValuation (P : Type u) {W : Type w} (F : CKFrame W) : Type (max u w) where
  /-- Assignment of truth sets to atomic variables. -/ val : P → Set W
  /-- Upward persistence along `F.le`. -/ val_upper : ∀ p {x y}, F.le x y → x ∈ val p → y ∈ val p
  /-- Every atomic variable is forced at `F.expl`. -/ expl_mem : ∀ p, F.expl ∈ val p

namespace CKValuation
section Basic
variable {P : Type u} {Q : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}
/-- Function coercion viewing `V : CKValuation P F` as a map `P → Set W`. -/
instance instCoeFun {F : CKFrame W} : CoeFun (CKValuation P F) (fun _ ↦ P → Set W) where coe := val

/-- Evaluation of a constructed `CKValuation`. -/
@[simp] lemma coe_mk {F : CKFrame W} (v : P → Set W)
    (hu : ∀ p {x y}, F.le x y → x ∈ v p → y ∈ v p) (he : ∀ p, F.expl ∈ v p) :
    (mk v hu he : P → Set W) = v := rfl

/-- Pointwise evaluation of a constructed `CKValuation`. -/
lemma coe_mk_apply {F : CKFrame W} (v : P → Set W)
    (hu : ∀ p {x y}, F.le x y → x ∈ v p → y ∈ v p) (he : ∀ p, F.expl ∈ v p) (p : P) :
    mk v hu he p = v p := rfl

/-- Persistence in coerced notation. -/
theorem upper {F : CKFrame W} (V : CKValuation P F) (p : P) {x y : W} (hxy : F.le x y)
    (hx : x ∈ V p) : y ∈ V p := V.val_upper p hxy hx

/-- Every coerced atomic truth set contains `F.expl`. -/
@[simp, grind .] theorem expl_mem_coe {F : CKFrame W} (V : CKValuation P F) (p : P) :
    F.expl ∈ V p := V.expl_mem p

/-- Total valuation assigning `Set.univ` to every variable. -/
@[expose] def constUniv (P : Type u) {W : Type w} (F : CKFrame W) : CKValuation P F where
  val _ := Set.univ; val_upper _ _ _ _ _ := trivial; expl_mem _ := trivial

/-- Default valuation `CKValuation.constUniv P F`. -/
instance instInhabited {F : CKFrame W} : Inhabited (CKValuation P F) := ⟨constUniv P F⟩

/-- Transport a `CKValuation P F` along `e : W₁ ≃ W₂`. -/
@[expose] def mapEquiv (e : W₁ ≃ W₂) {F : CKFrame W₁} (V : CKValuation P F) :
    CKValuation P (F.mapEquiv e) where
  val p := e.symm ⁻¹' V p; val_upper p _ _ hxy hx := V.val_upper p hxy hx
  expl_mem p := by simp

/-- Membership in `(V.mapEquiv e) p`. -/
@[simp, grind =] lemma mem_mapEquiv_iff (e : W₁ ≃ W₂) {F : CKFrame W₁} (V : CKValuation P F)
    (p : P) (x : W₂) : x ∈ V.mapEquiv e p ↔ e.symm x ∈ V p := Iff.rfl

/-- Membership of `e x` in `(V.mapEquiv e) p`. -/
theorem mapEquiv_apply_mem_iff (e : W₁ ≃ W₂) {F : CKFrame W₁} (V : CKValuation P F) (p : P)
    (x : W₁) : e x ∈ V.mapEquiv e p ↔ x ∈ V p := by simp

/-- Lift a `CKValuation P F` to `F.ulift`. -/
@[expose] def ulift {F : CKFrame W} (V : CKValuation P F) :
    CKValuation P (CKFrame.ulift.{v} F) where
  val p := ULift.down ⁻¹' V p; val_upper p _ _ hxy hx := V.val_upper p hxy hx
  expl_mem p := V.expl_mem p

/-- Membership in `V.ulift p`. -/
@[simp, grind =] lemma mem_ulift_iff {F : CKFrame W} (V : CKValuation P F) (p : P)
    (x : ULift.{v, w} W) : x ∈ (V.ulift : CKValuation P (CKFrame.ulift.{v} F)) p ↔ x.down ∈ V p :=
  Iff.rfl

/-- Pull back a `CKValuation P F` along a variable renaming `f : Q → P`. -/
@[expose] def preimage (f : Q → P) {F : CKFrame W} (V : CKValuation P F) : CKValuation Q F where
  val q := V (f q); val_upper q _ _ hxy hx := V.val_upper (f q) hxy hx
  expl_mem q := V.expl_mem (f q)

/-- Evaluation of `V.preimage f`. -/
@[simp, grind =] lemma preimage_apply (f : Q → P) {F : CKFrame W} (V : CKValuation P F) (q : Q) :
    V.preimage f q = V (f q) := rfl

/-- Membership in `(V.preimage f) q`. -/
@[grind =] lemma mem_preimage_iff (f : Q → P) {F : CKFrame W} (V : CKValuation P F) (q : Q)
    (x : W) : x ∈ V.preimage f q ↔ x ∈ V (f q) := Iff.rfl
end Basic
end CKValuation

/-! ### Birelational Forcing, Persistence, Substitution, and Box-Fragment Embedding -/

namespace IntModalFormula
section Forcing
variable {P : Type u} {Q : Type v} {W : Type w}
/-- Birelational `CK` Kripke forcing relation `CKForces F V x φ` ($x \Vdash_V \varphi$). -/
@[expose] def CKForces (F : CKFrame W) (V : CKValuation P F) : W → IntModalFormula P → Prop
  | x, var p => x ∈ V p | x, bot => x = F.expl
  | x, and φ ψ => CKForces F V x φ ∧ CKForces F V x ψ
  | x, or φ ψ => CKForces F V x φ ∨ CKForces F V x ψ
  | x, imp φ ψ => ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ
  | x, box φ => ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ
  | x, dia φ => ∀ ⦃y : W⦄, F.le x y → ∃ z : W, F.rel y z ∧ CKForces F V z φ

/-- Atomic forcing clause: `x` forces `var p` iff `x ∈ V p`. -/
@[simp, grind =] lemma ckForces_var (F : CKFrame W) (V : CKValuation P F) (x : W) (p : P) :
    CKForces F V x (var p) ↔ x ∈ V p := Iff.rfl

/-- Falsum forcing clause: `x` forces `bot` iff `x = F.expl`. -/
@[simp, grind =] lemma ckForces_bot (F : CKFrame W) (V : CKValuation P F) (x : W) :
    CKForces F V x (bot : IntModalFormula P) ↔ x = F.expl := Iff.rfl

/-- Conjunction forcing clause. -/
@[simp, grind =] lemma ckForces_and (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.and ψ) ↔ CKForces F V x φ ∧ CKForces F V x ψ := Iff.rfl

/-- Disjunction forcing clause. -/
@[simp, grind =] lemma ckForces_or (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.or ψ) ↔ CKForces F V x φ ∨ CKForces F V x ψ := Iff.rfl

/-- Implication forcing clause. -/
@[simp, grind =] lemma ckForces_imp (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.imp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ :=
  Iff.rfl

/-- Necessity forcing clause: `x` forces `□φ` iff all `R`-successors of all `≤`-successors of `x`
force `φ`. -/
@[simp, grind =] lemma ckForces_box (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ : IntModalFormula P) :
    CKForces F V x φ.box ↔ ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ := Iff.rfl

/-- Possibility forcing clause: `x` forces `◇φ` iff every `≤`-successor of `x` has an
`R`-successor forcing `φ`. -/
@[simp, grind =] lemma ckForces_dia (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ : IntModalFormula P) :
    CKForces F V x φ.dia ↔ ∀ ⦃y : W⦄, F.le x y → ∃ z : W, F.rel y z ∧ CKForces F V z φ := Iff.rfl

/-- Derived verum `top` is forced at every world in every `CK`-model. -/
@[simp, grind =] theorem ckForces_top (F : CKFrame W) (V : CKValuation P F) (x : W) :
    CKForces F V x (top : IntModalFormula P) ↔ True :=
  iff_true_intro <| by rw [top_def, ckForces_imp]; exact fun _ _ h ↦ h

/-- Derived negation forcing clause: `x` forces `¬φ` iff every `≤`-successor forcing `φ` is
`F.expl`. -/
@[simp, grind =] theorem ckForces_neg (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ : IntModalFormula P) :
    CKForces F V x φ.neg ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → y = F.expl := by
  rw [neg_def, ckForces_imp]; simp only [ckForces_bot]

/-- Derived bi-implication forcing clause. -/
@[simp, grind =] theorem ckForces_biimp (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.biimp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → (CKForces F V y φ ↔ CKForces F V y ψ) := by
  rw [biimp_def, ckForces_and]
  exact ⟨fun ⟨h₁, h₂⟩ _ hxy ↦ ⟨h₁ hxy, h₂ hxy⟩,
    fun h ↦ ⟨fun _ hxy ↦ (h hxy).mp, fun _ hxy ↦ (h hxy).mpr⟩⟩

/-- Persistence (heredity) of birelational Kripke forcing along `F.le`. -/
theorem CKForces.mono {F : CKFrame W} {V : CKValuation P F} {φ : IntModalFormula P} {x y : W}
    (hxy : F.le x y) (h : CKForces F V x φ) : CKForces F V y φ := by
  induction φ generalizing x y with
  | var p => exact V.val_upper p hxy h
  | bot => rw [ckForces_bot] at h ⊢; exact F.eq_of_expl_le (h ▸ hxy)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hxy h.1, ih₂ hxy h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hxy) (ih₂ hxy)
  | imp _ _ _ _ => exact fun _ hyz ↦ h (F.le_trans hxy hyz)
  | box _ _ => exact fun _ _ hyz hzw ↦ h (F.le_trans hxy hyz) hzw
  | dia _ _ => exact fun _ hyz ↦ h (F.le_trans hxy hyz)

/-- Every formula is forced at the exploding world `F.expl`. -/
@[simp, grind .] theorem ckForces_expl (F : CKFrame W) (V : CKValuation P F)
    (φ : IntModalFormula P) : CKForces F V F.expl φ := by
  induction φ with
  | var p => exact V.expl_mem p | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => intro y hy _; rw [F.eq_of_expl_le hy]; exact ih₂
  | box _ ih =>
    intro y z hxy hyz; rw [F.eq_of_expl_le hxy, F.rel_expl_iff] at hyz; rw [hyz]; exact ih
  | dia _ ih =>
    intro y hxy; rw [F.eq_of_expl_le hxy]; exact ⟨F.expl, F.rel_expl_self, ih⟩

/-- Finite conjunction forcing clause. -/
@[simp, grind =] theorem ckForces_conjList (F : CKFrame W) (V : CKValuation P F) (x : W)
    (L : List (IntModalFormula P)) :
    CKForces F V x (conjList L) ↔ ∀ φ ∈ L, CKForces F V x φ := by
  induction L with
  | nil => simp
  | cons _ tl ih => cases tl <;> simp [*]

/-- Finite disjunction forcing clause, accounting for `F.expl` on `[]`. -/
@[simp, grind =] theorem ckForces_disjList (F : CKFrame W) (V : CKValuation P F) (x : W)
    (L : List (IntModalFormula P)) :
    CKForces F V x (disjList L) ↔ x = F.expl ∨ ∃ φ ∈ L, CKForces F V x φ := by
  induction L with
  | nil => simp
  | cons _ tl ih =>
    cases tl with
    | nil =>
      simp only [disjList_singleton, List.mem_singleton, exists_eq_left]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ ckForces_expl F V _) id⟩
    | cons _ _ =>
      simp only [disjList_cons_cons, ckForces_or, ih, List.mem_cons, exists_eq_or_imp]; tauto

/-- At any non-exploding world, `disjList L` is forced iff some member of `L` is forced. -/
theorem ckForces_disjList_of_ne_expl {F : CKFrame W} {V : CKValuation P F} {x : W}
    (hx : x ≠ F.expl) (L : List (IntModalFormula P)) :
    CKForces F V x (disjList L) ↔ ∃ φ ∈ L, CKForces F V x φ := by simp [hx]
end Forcing
end IntModalFormula

namespace CKValuation
section Subst
variable {P : Type u} {Q : Type v} {W : Type w}
/-- Pullback valuation `V_σ p := {x | CKForces F V x (σ p)}` induced by
`σ : P → IntModalFormula Q`. -/
@[expose] def subst {F : CKFrame W} (V : CKValuation Q F) (σ : P → IntModalFormula Q) :
    CKValuation P F where
  val p := {x | IntModalFormula.CKForces F V x (σ p)}
  val_upper _ _ _ hxy hx := IntModalFormula.CKForces.mono hxy hx
  expl_mem p := IntModalFormula.ckForces_expl F V (σ p)

/-- Membership characterization for `CKValuation.subst`. -/
@[simp, grind =] lemma mem_subst_iff {F : CKFrame W} (V : CKValuation Q F)
    (σ : P → IntModalFormula Q) (p : P) (x : W) :
    x ∈ V.subst σ p ↔ IntModalFormula.CKForces F V x (σ p) := Iff.rfl
end Subst
end CKValuation

namespace IntModalFormula
section Transport
variable {P : Type u} {Q : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Forcing a substituted formula `φ.bind σ` under `V` coincides with forcing `φ` under
`V.subst σ`. -/
@[simp, grind =] theorem ckForces_bind {F : CKFrame W} {V : CKValuation Q F}
    (σ : P → IntModalFormula Q) (x : W) (φ : IntModalFormula P) :
    CKForces F V x (φ.bind σ) ↔ CKForces F (V.subst σ) x φ := by
  induction φ generalizing x <;> simp [*]

/-- Forcing a renamed formula `φ.map f` under `V` coincides with forcing `φ` under
`V.preimage f`. -/
@[simp, grind =] theorem ckForces_map {F : CKFrame W} {V : CKValuation Q F}
    (f : P → Q) (x : W) (φ : IntModalFormula P) :
    CKForces F V x (φ.map f) ↔ CKForces F (V.preimage f) x φ := by
  induction φ generalizing x <;> simp [*]

/-- Invariance of forcing under frame and valuation equivalence transport. -/
@[simp, grind =] theorem ckForces_mapEquiv (e : W₁ ≃ W₂) (F : CKFrame W₁) (V : CKValuation P F)
    (x : W₂) (φ : IntModalFormula P) :
    CKForces (F.mapEquiv e) (V.mapEquiv e) x φ ↔ CKForces F V (e.symm x) φ := by
  induction φ generalizing x with
  | var _ => rfl | bot => simp [e.symm_apply_eq]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂] | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [ckForces_imp, CKFrame.mapEquiv_le]
    refine ⟨fun h z hz hφ ↦ ?_, fun h y hy hφ ↦ (ih₂ y).mpr (h hy ((ih₁ y).mp hφ))⟩
    have h' := h (y := e z) (by simpa using hz) ((ih₁ (e z)).mpr (by simpa using hφ))
    simpa using (ih₂ (e z)).mp h'
  | box _ ih =>
    simp only [ckForces_box, CKFrame.mapEquiv_le, CKFrame.mapEquiv_rel]
    refine ⟨fun h y z hy hz ↦ ?_, fun h y z hy hz ↦ (ih z).mpr (h hy hz)⟩
    have h' := h (y := e y) (z := e z) (by simpa using hy) (by simpa using hz)
    simpa using (ih (e z)).mp h'
  | dia _ ih =>
    simp only [ckForces_dia, CKFrame.mapEquiv_le, CKFrame.mapEquiv_rel]
    constructor
    · intro h y hy; obtain ⟨z, hyz, hz⟩ := h (y := e y) (by simpa using hy)
      exact ⟨e.symm z, by simpa using hyz, (ih z).mp hz⟩
    · intro h y hy; obtain ⟨z, hyz, hz⟩ := h hy
      exact ⟨e z, by simpa using hyz, (ih (e z)).mpr (by simpa using hz)⟩

/-- Invariance of forcing evaluated at `e x`. -/
theorem ckForces_mapEquiv_apply (e : W₁ ≃ W₂) (F : CKFrame W₁) (V : CKValuation P F) (x : W₁)
    (φ : IntModalFormula P) :
    CKForces (F.mapEquiv e) (V.mapEquiv e) (e x) φ ↔ CKForces F V x φ := by simp

/-- Invariance of forcing under universe lifting. -/
@[simp, grind =] theorem ckForces_ulift (F : CKFrame W) (V : CKValuation P F) (x : ULift.{v, w} W)
    (φ : IntModalFormula P) : CKForces F.ulift V.ulift x φ ↔ CKForces F V x.down φ := by
  induction φ generalizing x with
  | var _ => rfl | bot => simp [ULift.ext_iff]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂] | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [ckForces_imp, CKFrame.ulift_le]
    exact ⟨fun h z hz hφ ↦ (ih₂ (ULift.up z)).mp (h hz ((ih₁ (ULift.up z)).mpr hφ)),
      fun h y hy hφ ↦ (ih₂ y).mpr (h hy ((ih₁ y).mp hφ))⟩
  | box _ ih =>
    simp only [ckForces_box, CKFrame.ulift_le, CKFrame.ulift_rel]
    exact ⟨fun h y z hy hz ↦ (ih (ULift.up z)).mp (h hy hz), fun h y z hy hz ↦ (ih z).mpr (h hy hz)⟩
  | dia _ ih =>
    simp only [ckForces_dia, CKFrame.ulift_le, CKFrame.ulift_rel]
    exact ⟨fun h y hy ↦ let ⟨z, hyz, hz⟩ := h hy; ⟨z.down, hyz, (ih z).mp hz⟩,
      fun h y hy ↦ let ⟨z, hyz, hz⟩ := h hy; ⟨ULift.up z, hyz, (ih (ULift.up z)).mpr hz⟩⟩
end Transport
end IntModalFormula

namespace IntBoxFormula
section Forcing
variable {P : Type u} {W : Type w}
/-- Birelational Kripke forcing relation for diamond-free formulas `IntBoxFormula P`. -/
@[expose] def CKForces (F : CKFrame W) (V : CKValuation P F) : W → IntBoxFormula P → Prop
  | x, var p => x ∈ V p | x, bot => x = F.expl
  | x, and φ ψ => CKForces F V x φ ∧ CKForces F V x ψ
  | x, or φ ψ => CKForces F V x φ ∨ CKForces F V x ψ
  | x, imp φ ψ => ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ
  | x, box φ => ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ

/-- Atomic forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_var (F : CKFrame W) (V : CKValuation P F) (x : W) (p : P) :
    CKForces F V x (var p) ↔ x ∈ V p := Iff.rfl

/-- Falsum forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_bot (F : CKFrame W) (V : CKValuation P F) (x : W) :
    CKForces F V x (bot : IntBoxFormula P) ↔ x = F.expl := Iff.rfl

/-- Conjunction forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_and (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.and ψ) ↔ CKForces F V x φ ∧ CKForces F V x ψ := Iff.rfl

/-- Disjunction forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_or (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.or ψ) ↔ CKForces F V x φ ∨ CKForces F V x ψ := Iff.rfl

/-- Implication forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_imp (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.imp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ :=
  Iff.rfl

/-- Necessity forcing clause for `IntBoxFormula`. -/
@[simp, grind =] lemma ckForces_box (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ : IntBoxFormula P) :
    CKForces F V x φ.box ↔ ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ := Iff.rfl

/-- Embedding `IntBoxFormula.toIntModalFormula` preserves birelational Kripke forcing. -/
@[simp, grind =] theorem ckForces_toIntModalFormula_iff (F : CKFrame W) (V : CKValuation P F)
    (x : W) (φ : IntBoxFormula P) :
    IntModalFormula.CKForces F V x φ.toIntModalFormula ↔ CKForces F V x φ := by
  induction φ generalizing x <;> simp [*]

/-- Derived verum `top` in `IntBoxFormula` is forced at every world. -/
@[simp, grind =] theorem ckForces_top (F : CKFrame W) (V : CKValuation P F) (x : W) :
    CKForces F V x (top : IntBoxFormula P) ↔ True := by
  rw [← ckForces_toIntModalFormula_iff]; simp

/-- Derived negation forcing clause for `IntBoxFormula`. -/
@[simp, grind =] theorem ckForces_neg (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ : IntBoxFormula P) :
    CKForces F V x φ.neg ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → y = F.expl := by
  rw [neg_def, ckForces_imp]; simp only [ckForces_bot]

/-- Derived bi-implication forcing clause for `IntBoxFormula`. -/
@[simp, grind =] theorem ckForces_biimp (F : CKFrame W) (V : CKValuation P F) (x : W)
    (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.biimp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → (CKForces F V y φ ↔ CKForces F V y ψ) := by
  rw [biimp_def, ckForces_and]
  exact ⟨fun ⟨h₁, h₂⟩ _ hxy ↦ ⟨h₁ hxy, h₂ hxy⟩,
    fun h ↦ ⟨fun _ hxy ↦ (h hxy).mp, fun _ hxy ↦ (h hxy).mpr⟩⟩

/-- Persistence of `IntBoxFormula.CKForces` along `F.le`. -/
theorem CKForces.mono {F : CKFrame W} {V : CKValuation P F} {φ : IntBoxFormula P} {x y : W}
    (hxy : F.le x y) (h : CKForces F V x φ) : CKForces F V y φ := by
  rw [← ckForces_toIntModalFormula_iff] at h ⊢; exact IntModalFormula.CKForces.mono hxy h

/-- Every diamond-free formula is forced at `F.expl`. -/
@[simp, grind .] theorem ckForces_expl (F : CKFrame W) (V : CKValuation P F) (φ : IntBoxFormula P) :
    CKForces F V F.expl φ := by
  rw [← ckForces_toIntModalFormula_iff]
  exact IntModalFormula.ckForces_expl F V φ.toIntModalFormula

/-- Finite conjunction forcing clause for `IntBoxFormula`. -/
@[simp, grind =] theorem ckForces_conjList (F : CKFrame W) (V : CKValuation P F) (x : W)
    (L : List (IntBoxFormula P)) :
    CKForces F V x (conjList L) ↔ ∀ φ ∈ L, CKForces F V x φ := by
  induction L with
  | nil => simp
  | cons _ tl ih => cases tl <;> simp [*]

/-- Finite disjunction forcing clause for `IntBoxFormula`. -/
@[simp, grind =] theorem ckForces_disjList (F : CKFrame W) (V : CKValuation P F) (x : W)
    (L : List (IntBoxFormula P)) :
    CKForces F V x (disjList L) ↔ x = F.expl ∨ ∃ φ ∈ L, CKForces F V x φ := by
  induction L with
  | nil => simp
  | cons _ tl ih =>
    cases tl with
    | nil =>
      simp only [disjList_singleton, List.mem_singleton, exists_eq_left]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ ckForces_expl F V _) id⟩
    | cons _ _ =>
      simp only [disjList_cons_cons, ckForces_or, ih, List.mem_cons, exists_eq_or_imp]; tauto
end Forcing
end IntBoxFormula

/-! ### Validity, Semantic Consequence, and Soundness -/

namespace IntModalFormula
section Validity
variable {P : Type u} {Q : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}
/-- Model validity of a consecution `Γ ⊢ φ` in `(F, V)`. -/
@[expose] def ValidInConseq (F : CKFrame W) (V : CKValuation P F) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) : Prop :=
  ∀ x : W, (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ

/-- Definitional unfolding of `IntModalFormula.ValidInConseq`. -/
lemma validInConseq_def (F : CKFrame W) (V : CKValuation P F) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) :
    ValidInConseq F V Γ φ = ∀ x : W, (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ := rfl

/-- Characterization of `IntModalFormula.ValidInConseq`. -/
@[grind =] theorem validInConseq_iff {F : CKFrame W} {V : CKValuation P F}
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    ValidInConseq F V Γ φ ↔ ∀ x : W, (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ := Iff.rfl

/-- Frame validity of a consecution `Γ ⊢ φ` on `F`. -/
@[expose] def ValidOnFrameConseq (F : CKFrame W) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) : Prop :=
  ∀ V : CKValuation P F, ValidInConseq F V Γ φ

/-- Definitional unfolding of `IntModalFormula.ValidOnFrameConseq`. -/
lemma validOnFrameConseq_def (F : CKFrame W) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) :
    ValidOnFrameConseq F Γ φ = ∀ V : CKValuation P F, ValidInConseq F V Γ φ := rfl

/-- Characterization of `IntModalFormula.ValidOnFrameConseq`. -/
@[grind =] theorem validOnFrameConseq_iff {F : CKFrame W} {Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} :
    ValidOnFrameConseq F Γ φ ↔ ∀ V : CKValuation P F, ValidInConseq F V Γ φ := Iff.rfl

/-- Frame validity `F ⊩ φ` of a single formula `φ`. -/
@[expose] def ValidOnFrame (F : CKFrame W) (φ : IntModalFormula P) : Prop :=
  ∀ (V : CKValuation P F) (x : W), CKForces F V x φ

/-- Definitional unfolding of `IntModalFormula.ValidOnFrame`. -/
lemma validOnFrame_def (F : CKFrame W) (φ : IntModalFormula P) :
    ValidOnFrame F φ = ∀ (V : CKValuation P F) (x : W), CKForces F V x φ := rfl

/-- Characterization of `IntModalFormula.ValidOnFrame`. -/
@[grind =] theorem validOnFrame_iff {F : CKFrame W} {φ : IntModalFormula P} :
    ValidOnFrame F φ ↔ ∀ (V : CKValuation P F) (x : W), CKForces F V x φ := Iff.rfl

/-- Frame validity of the empty-context consecution `∅ ⊢ φ` coincides with `ValidOnFrame F φ`. -/
@[simp, grind =] theorem validOnFrameConseq_empty_iff {F : CKFrame W} {φ : IntModalFormula P} :
    ValidOnFrameConseq F ∅ φ ↔ ValidOnFrame F φ := by
  simp [validOnFrameConseq_def, validInConseq_def, validOnFrame_def]

/-- Frame validity of an axiom set `Ax` on `F`. -/
@[expose] def ValidOnFrameAxioms (F : CKFrame W) (Ax : Set (IntModalFormula P)) : Prop :=
  ∀ α ∈ Ax, ValidOnFrame F α

/-- Definitional unfolding of `IntModalFormula.ValidOnFrameAxioms`. -/
lemma validOnFrameAxioms_def (F : CKFrame W) (Ax : Set (IntModalFormula P)) :
    ValidOnFrameAxioms F Ax = ∀ α ∈ Ax, ValidOnFrame F α := rfl

/-- Characterization of `IntModalFormula.ValidOnFrameAxioms`. -/
@[grind =] theorem validOnFrameAxioms_iff {F : CKFrame W} {Ax : Set (IntModalFormula P)} :
    ValidOnFrameAxioms F Ax ↔ ∀ α ∈ Ax, ValidOnFrame F α := Iff.rfl

/-- Semantic consequence `Γ ⊩_{FClass} φ` over a class of `CK`-frames in universe `w`. -/
@[expose] def CKEntails (FClass : ∀ {W : Type w}, CKFrame W → Prop) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) : Prop :=
  ∀ {W : Type w} (F : CKFrame W), FClass F → ValidOnFrameConseq F Γ φ

/-- Definitional unfolding of `IntModalFormula.CKEntails`. -/
lemma ckEntails_def (FClass : ∀ {W : Type w}, CKFrame W → Prop) (Γ : Set (IntModalFormula P))
    (φ : IntModalFormula P) :
    CKEntails FClass Γ φ = ∀ {W : Type w} (F : CKFrame W), FClass F → ValidOnFrameConseq F Γ φ :=
  rfl

/-- Characterization of `IntModalFormula.CKEntails`. -/
@[grind =] theorem ckEntails_iff {FClass : ∀ {W : Type w}, CKFrame W → Prop}
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKEntails FClass Γ φ ↔
      ∀ {W : Type w} (F : CKFrame W), FClass F → ValidOnFrameConseq F Γ φ := Iff.rfl

/-- Frame validity is preserved under uniform substitution. -/
theorem ValidOnFrame.bind {F : CKFrame W} {α : IntModalFormula P} (h : ValidOnFrame F α)
    (σ : P → IntModalFormula Q) : ValidOnFrame F (α.bind σ) :=
  fun V x ↦ (ckForces_bind σ x α).mpr (h (V.subst σ) x)

/-- Every formula in the substitution closure of `Ax` is valid on any frame validating `Ax`. -/
theorem ValidOnFrame.of_mem_substClosure {F : CKFrame W} {Ax : Set (IntModalFormula P)}
    (hAx : ValidOnFrameAxioms F Ax) {φ : IntModalFormula P} (hφ : φ ∈ substClosure Ax) :
    ValidOnFrame F φ := by
  obtain ⟨α, hα, σ, rfl⟩ := mem_substClosure_iff.mp hφ; exact (hAx α hα).bind σ

/-- Frame validity is invariant under equivalence transport. -/
@[simp, grind =] theorem validOnFrame_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁)
    (φ : IntModalFormula P) : ValidOnFrame (F.mapEquiv e) φ ↔ ValidOnFrame F φ := by
  constructor
  · intro h V x; exact (ckForces_mapEquiv_apply e F V x φ).mp (h (V.mapEquiv e) (e x))
  · intro h V' x'
    let V : CKValuation P F :=
      { val := fun p ↦ e ⁻¹' V' p, val_upper := fun p u v huv hu ↦ V'.val_upper p (by simpa) hu,
        expl_mem := fun p ↦ V'.expl_mem p }
    have hV : V.mapEquiv e = V' := by ext p u; simp [V]
    rw [← hV, ckForces_mapEquiv]; exact h V (e.symm x')

/-- Frame validity is invariant under universe lifting. -/
@[simp, grind =] theorem validOnFrame_ulift_iff (F : CKFrame W) (φ : IntModalFormula P) :
    ValidOnFrame (CKFrame.ulift.{v} F) φ ↔ ValidOnFrame F φ := by
  rw [CKFrame.ulift_eq_mapEquiv, validOnFrame_mapEquiv_iff]
end Validity
end IntModalFormula

namespace CKDerives
section Soundness
variable {P : Type u} {W : Type w}
/-- Local soundness of `CKDerives`: any derivation from `Ax` and `Γ` preserves forcing at each
world of any frame validating `Ax`. -/
theorem ckForces_of_forall_ckForces {F : CKFrame W} {V : CKValuation P F}
    {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} {x : W}
    (hAx : IntModalFormula.ValidOnFrameAxioms F Ax) (h : CKDerives Ax Γ φ)
    (hΓ : ∀ ψ ∈ Γ, IntModalFormula.CKForces F V x ψ) : IntModalFormula.CKForces F V x φ := by
  induction h generalizing x with
  | hyp hm => exact hΓ _ hm | mp _ _ ih₁ ih₂ => exact ih₁ hΓ (F.le_refl x) (ih₂ hΓ)
  | axI1 φ ψ => exact fun y _ hφ z hyz _ ↦ IntModalFormula.CKForces.mono hyz hφ
  | axI2 φ ψ χ =>
    exact fun y _ h₁ z hyz h₂ w hzw h₃ ↦ h₁ (F.le_trans hyz hzw) h₃ (F.le_refl w) (h₂ hzw h₃)
  | axC1 φ ψ => exact fun _ _ h ↦ h.1 | axC2 φ ψ => exact fun _ _ h ↦ h.2
  | axC3 φ ψ => exact fun y _ hφ z hyz hψ ↦ ⟨IntModalFormula.CKForces.mono hyz hφ, hψ⟩
  | axD1 φ ψ => exact fun _ _ hφ ↦ Or.inl hφ | axD2 φ ψ => exact fun _ _ hψ ↦ Or.inr hψ
  | axD3 φ ψ χ => exact fun y _ h₁ z hyz h₂ w hzw h₃ ↦ h₃.elim (h₁ (F.le_trans hyz hzw)) (h₂ hzw)
  | axEFQ φ =>
    intro y _ hbot; rw [IntModalFormula.ckForces_bot] at hbot; subst hbot
    exact IntModalFormula.ckForces_expl F V φ
  | axKb φ ψ =>
    exact fun y _ hbox z hyz hφ w u hzw hwu ↦
      hbox (F.le_trans hyz hzw) hwu (F.le_refl u) (hφ hzw hwu)
  | axKd φ ψ =>
    intro y _ hbox z hyz hdia w hzw; obtain ⟨u, hwu, hφ⟩ := hdia hzw
    exact ⟨u, hwu, hbox (F.le_trans hyz hzw) hwu (F.le_refl u) hφ⟩
  | axExt h => exact IntModalFormula.ValidOnFrame.of_mem_substClosure hAx h V x
  | nec _ ih => exact fun y z _ _ ↦ ih (fun _ hm ↦ hm.elim)

/-- Soundness of `CKDerives Ax` with respect to any class of frames validating `Ax`. -/
theorem sound {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    {FClass : ∀ {W : Type w}, CKFrame W → Prop}
    (hAx : ∀ {W : Type w} (F : CKFrame W), FClass F → IntModalFormula.ValidOnFrameAxioms F Ax)
    (h : CKDerives Ax Γ φ) : IntModalFormula.CKEntails FClass Γ φ :=
  fun _ hF _ _ hΓ ↦ h.ckForces_of_forall_ckForces (hAx _ hF) hΓ

/-- Soundness of minimal constructive modal logic `CKDerives ∅` over all `CK`-frames. -/
theorem sound_empty {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (h : CKDerives ∅ Γ φ) : IntModalFormula.CKEntails (fun {_ : Type w} _ ↦ True) Γ φ :=
  h.sound (FClass := fun {_ : Type w} _ ↦ True) fun _ _ _ hα ↦ False.elim hα
end Soundness
end CKDerives

namespace CKBoxDerives
/-- Soundness of `CKBoxDerives` over all `CK`-frames via the diamond-free embedding. -/
theorem sound {P : Type u} {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P}
    (h : CKBoxDerives Γ φ) :
    ∀ {W : Type w} (F : CKFrame W) (V : CKValuation P F) (x : W),
      (∀ ψ ∈ Γ, IntBoxFormula.CKForces F V x ψ) → IntBoxFormula.CKForces F V x φ := by
  intro W F V x hx; have h' := CKDerives.toIntModalFormula_ckBoxDerives h
  refine (IntBoxFormula.ckForces_toIntModalFormula_iff F V x φ).mp ?_
  refine CKDerives.sound_empty h' F trivial V x fun θ hθ ↦ ?_
  rcases hθ with ⟨ψ, hψ, rfl⟩
  exact (IntBoxFormula.ckForces_toIntModalFormula_iff F V x ψ).mpr (hx ψ hψ)
end CKBoxDerives

/-! ### Standard Fischer Servi and Forward-Confluence Frame Conditions -/

namespace CKFrame
section Confluence
variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Exploding-isolation condition: no non-exploding world modally sees `expl`. -/
@[expose] def SatisfiesNdSuff (F : CKFrame W) : Prop := ∀ x : W, F.rel x F.expl → x = F.expl

/-- Definitional unfolding of `CKFrame.SatisfiesNdSuff`. -/
lemma satisfiesNdSuff_def (F : CKFrame W) :
    F.SatisfiesNdSuff = ∀ x : W, F.rel x F.expl → x = F.expl := rfl

/-- Characterization of `CKFrame.SatisfiesNdSuff`. -/
@[grind =] theorem satisfiesNdSuff_iff {F : CKFrame W} :
    F.SatisfiesNdSuff ↔ ∀ x : W, F.rel x F.expl → x = F.expl := Iff.rfl

/-- Standard forward-confluence condition (`x ≤ y` and `x R z` imply `∃ w, y R w ∧ z ≤ w`) for
birelational Kripke frames of $\mathsf{IK}$ and $\mathsf{FIK}$. -/
@[expose] def SatisfiesCdStrong (F : CKFrame W) : Prop :=
    ∀ x y z : W, F.le x y → F.rel x z → ∃ w : W, F.rel y w ∧ F.le z w

/-- Definitional unfolding of `CKFrame.SatisfiesCdStrong`. -/
lemma satisfiesCdStrong_def (F : CKFrame W) :
    F.SatisfiesCdStrong = ∀ x y z : W, F.le x y → F.rel x z → ∃ w : W, F.rel y w ∧ F.le z w :=
  rfl

/-- Characterization of `CKFrame.SatisfiesCdStrong`. -/
@[grind =] theorem satisfiesCdStrong_iff {F : CKFrame W} :
    F.SatisfiesCdStrong ↔
      ∀ x y z : W, F.le x y → F.rel x z → ∃ w : W, F.rel y w ∧ F.le z w := Iff.rfl

/-- Standard Fischer Servi backward-confluence condition (`x R z` and `z ≤ u` imply
`∃ y, x ≤ y ∧ y R u`) for birelational Kripke frames of $\mathsf{IK}$. -/
@[expose] def SatisfiesIdbWeak (F : CKFrame W) : Prop :=
    ∀ x z u : W, F.rel x z → F.le z u → ∃ y : W, F.le x y ∧ F.rel y u

/-- Definitional unfolding of `CKFrame.SatisfiesIdbWeak`. -/
lemma satisfiesIdbWeak_def (F : CKFrame W) :
    F.SatisfiesIdbWeak = ∀ x z u : W, F.rel x z → F.le z u → ∃ y : W, F.le x y ∧ F.rel y u :=
  rfl

/-- Characterization of `CKFrame.SatisfiesIdbWeak`. -/
@[grind =] theorem satisfiesIdbWeak_iff {F : CKFrame W} :
    F.SatisfiesIdbWeak ↔
      ∀ x z u : W, F.rel x z → F.le z u → ∃ y : W, F.le x y ∧ F.rel y u := Iff.rfl

/-- `SatisfiesNdSuff` is invariant under equivalence transport. -/
@[simp, grind =] theorem satisfiesNdSuff_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    (F.mapEquiv e).SatisfiesNdSuff ↔ F.SatisfiesNdSuff :=
  ⟨fun h x hx ↦ e.injective (h (e x) (by simpa using hx)),
   fun h x hx ↦ e.symm_apply_eq.mp (h (e.symm x) (by simpa using hx))⟩

/-- `SatisfiesNdSuff` is invariant under universe lifting. -/
@[simp, grind =] theorem satisfiesNdSuff_ulift_iff (F : CKFrame W) :
    (ulift.{v} F).SatisfiesNdSuff ↔ F.SatisfiesNdSuff :=
  satisfiesNdSuff_mapEquiv_iff Equiv.ulift.symm F

/-- `SatisfiesCdStrong` is invariant under equivalence transport. -/
@[simp, grind =] theorem satisfiesCdStrong_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    (F.mapEquiv e).SatisfiesCdStrong ↔ F.SatisfiesCdStrong := by
  constructor
  · intro h x y z hxy hxz
    obtain ⟨w, hyw, hzw⟩ := h (e x) (e y) (e z) (by simpa using hxy) (by simpa using hxz)
    exact ⟨e.symm w, by simpa using hyw, by simpa using hzw⟩
  · intro h x y z hxy hxz
    obtain ⟨w, hyw, hzw⟩ := h (e.symm x) (e.symm y) (e.symm z) hxy hxz
    exact ⟨e w, by simpa using hyw, by simpa using hzw⟩

/-- `SatisfiesCdStrong` is invariant under universe lifting. -/
@[simp, grind =] theorem satisfiesCdStrong_ulift_iff (F : CKFrame W) :
    (ulift.{v} F).SatisfiesCdStrong ↔ F.SatisfiesCdStrong :=
  satisfiesCdStrong_mapEquiv_iff Equiv.ulift.symm F

/-- `SatisfiesIdbWeak` is invariant under equivalence transport. -/
@[simp, grind =] theorem satisfiesIdbWeak_mapEquiv_iff (e : W₁ ≃ W₂) (F : CKFrame W₁) :
    (F.mapEquiv e).SatisfiesIdbWeak ↔ F.SatisfiesIdbWeak := by
  constructor
  · intro h x z u hxz hzu
    obtain ⟨y, hxy, hyu⟩ := h (e x) (e z) (e u) (by simpa using hxz) (by simpa using hzu)
    exact ⟨e.symm y, by simpa using hxy, by simpa using hyu⟩
  · intro h x z u hxz hzu
    obtain ⟨y, hxy, hyu⟩ := h (e.symm x) (e.symm z) (e.symm u) hxz hzu
    exact ⟨e y, by simpa using hxy, by simpa using hyu⟩

/-- `SatisfiesIdbWeak` is invariant under universe lifting. -/
@[simp, grind =] theorem satisfiesIdbWeak_ulift_iff (F : CKFrame W) :
    (ulift.{v} F).SatisfiesIdbWeak ↔ F.SatisfiesIdbWeak :=
  satisfiesIdbWeak_mapEquiv_iff Equiv.ulift.symm F

/-- `SatisfiesNdSuff` validates `axNdFormula = ◇⊥ → ⊥`. -/
theorem SatisfiesNdSuff.validOnFrame_axNdFormula {F : CKFrame W} (h : F.SatisfiesNdSuff) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axNdFormula : IntModalFormula P) := by
  rw [IntModalFormula.axNdFormula_def]
  intro V _ x _ hdia; rw [IntModalFormula.ckForces_bot]
  obtain ⟨z, hxz, hz⟩ := hdia (F.le_refl x)
  rw [IntModalFormula.ckForces_bot] at hz
  exact h x (hz ▸ hxz)

/-- Forward confluence `SatisfiesCdStrong` simplifies possibility forcing at `x` to direct
modal successors of `x`. -/
theorem SatisfiesCdStrong.ckForces_dia_iff {F : CKFrame W} (hcd : F.SatisfiesCdStrong)
    (V : CKValuation P F) (x : W) (φ : IntModalFormula P) :
    IntModalFormula.CKForces F V x φ.dia ↔
      ∃ z : W, F.rel x z ∧ IntModalFormula.CKForces F V z φ := by
  refine ⟨fun h ↦ h (F.le_refl x), fun ⟨z, hxz, hz⟩ y hxy ↦ ?_⟩
  obtain ⟨w, hyw, hzw⟩ := hcd x y z hxy hxz
  exact ⟨w, hyw, IntModalFormula.CKForces.mono hzw hz⟩

/-- Forward confluence `SatisfiesCdStrong` validates every schema instance
`axCdSchema φ ψ = ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
theorem SatisfiesCdStrong.validOnFrame_axCdSchema {F : CKFrame W} (hcd : F.SatisfiesCdStrong)
    (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axCdSchema φ ψ) := by
  rw [IntModalFormula.axCdSchema_def]; intro V _ x _ hdia
  obtain ⟨z, hxz, hz | hz⟩ := (hcd.ckForces_dia_iff V x (φ.or ψ)).mp hdia
  · exact Or.inl ((hcd.ckForces_dia_iff V x φ).mpr ⟨z, hxz, hz⟩)
  · exact Or.inr ((hcd.ckForces_dia_iff V x ψ).mpr ⟨z, hxz, hz⟩)

/-- Forward confluence `SatisfiesCdStrong` validates `axCdFormula p q`. -/
theorem SatisfiesCdStrong.validOnFrame_axCdFormula {F : CKFrame W} (hcd : F.SatisfiesCdStrong)
    (p q : P) : IntModalFormula.ValidOnFrame F (IntModalFormula.axCdFormula p q) := by
  rw [IntModalFormula.axCdFormula_def, ← IntModalFormula.axCdSchema_def]
  exact hcd.validOnFrame_axCdSchema (.var p) (.var q)

/-- Forward confluence `SatisfiesCdStrong` validates every schema instance
`axWCDSchema φ ψ = □(φ ∨ ψ) → ((◇φ → □ψ) → □ψ)`. -/
theorem SatisfiesCdStrong.validOnFrame_axWCDSchema {F : CKFrame W} (hcd : F.SatisfiesCdStrong)
    (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axWCDSchema φ ψ) := by
  rw [IntModalFormula.axWCDSchema_def]
  intro V _ x _ hbox y hxy himp z w hyz hzw
  rcases hbox (F.le_trans hxy hyz) hzw with hφ | hψ
  · have hdia : IntModalFormula.CKForces F V z φ.dia :=
      (hcd.ckForces_dia_iff V z φ).mpr ⟨w, hzw, hφ⟩
    exact himp hyz hdia (F.le_refl z) hzw
  · exact hψ

/-- Forward confluence `SatisfiesCdStrong` validates `axWCDFormula p q`. -/
theorem SatisfiesCdStrong.validOnFrame_axWCDFormula {F : CKFrame W} (hcd : F.SatisfiesCdStrong)
    (p q : P) : IntModalFormula.ValidOnFrame F (IntModalFormula.axWCDFormula p q) := by
  rw [IntModalFormula.axWCDFormula_def, ← IntModalFormula.axWCDSchema_def]
  exact hcd.validOnFrame_axWCDSchema (.var p) (.var q)

/-- Joint forward and Fischer Servi confluence (`SatisfiesCdStrong` and `SatisfiesIdbWeak`)
validates every schema instance `axIdbSchema φ ψ = (◇φ → □ψ) → □(φ → ψ)`. -/
theorem SatisfiesIdbWeak.validOnFrame_axIdbSchema_of_cdStrong {F : CKFrame W}
    (hcd : F.SatisfiesCdStrong) (hidb : F.SatisfiesIdbWeak) (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axIdbSchema φ ψ) := by
  rw [IntModalFormula.axIdbSchema_def]
  intro V _ x' _ himp x y hxx' hxy z hyz h
  obtain ⟨u, hxu, huz⟩ := hidb x y z hxy hyz
  have hdia : IntModalFormula.CKForces F V u φ.dia :=
    (hcd.ckForces_dia_iff V u φ).mpr ⟨z, huz, h⟩
  exact himp (F.le_trans hxx' hxu) hdia (F.le_refl u) huz

/-- Joint forward and Fischer Servi confluence (`SatisfiesCdStrong` and `SatisfiesIdbWeak`)
validates `axIdbFormula p q`. -/
theorem SatisfiesIdbWeak.validOnFrame_axIdbFormula_of_cdStrong {F : CKFrame W}
    (hcd : F.SatisfiesCdStrong) (hidb : F.SatisfiesIdbWeak) (p q : P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axIdbFormula p q) := by
  rw [IntModalFormula.axIdbFormula_def, ← IntModalFormula.axIdbSchema_def]
  exact hidb.validOnFrame_axIdbSchema_of_cdStrong hcd (.var p) (.var q)
end Confluence

section Witness
/-- Concrete nontrivial 2-world `CKFrame` on `Bool` (`expl := true`, standard order
`false ≤ true`, reflexive modal relation `rel := (· = ·)`). -/
@[expose] def boolIKFrame : CKFrame Bool where
  leRel := {p : Bool × Bool | p.1 ≤ p.2}
  leRel_refl x := show x ≤ x from le_rfl
  leRel_trans {x _ z} hxy hyz := show x ≤ z from _root_.le_trans hxy hyz
  expl := true
  eq_of_expl_leRel h := eq_top_iff.mpr h
  relSet := {p : Bool × Bool | p.1 = p.2}
  relSet_expl_iff := eq_comm

/-- `boolIKFrame` satisfies `SatisfiesNdSuff`. -/
theorem boolIKFrame_satisfiesNdSuff : boolIKFrame.SatisfiesNdSuff := fun _ h ↦ h

/-- `boolIKFrame` satisfies `SatisfiesCdStrong`. -/
theorem boolIKFrame_satisfiesCdStrong : boolIKFrame.SatisfiesCdStrong :=
  fun x y z hxy (hxz : x = z) ↦ ⟨y, rfl, hxz ▸ hxy⟩

/-- `boolIKFrame` satisfies `SatisfiesIdbWeak`. -/
theorem boolIKFrame_satisfiesIdbWeak : boolIKFrame.SatisfiesIdbWeak :=
  fun x z u (hxz : x = z) hzu ↦ ⟨u, hxz ▸ hzu, rfl⟩

/-- Joint satisfiability witness: there exists a nontrivial finite 2-world `CKFrame` satisfying
`SatisfiesNdSuff`, `SatisfiesCdStrong`, and `SatisfiesIdbWeak`. -/
theorem exists_nontrivial_ckFrame_ik_conditions :
    ∃ (W : Type) (_ : Fintype W) (_ : Nontrivial W) (F : CKFrame W),
      Fintype.card W = 2 ∧ F.SatisfiesNdSuff ∧ F.SatisfiesCdStrong ∧ F.SatisfiesIdbWeak :=
  ⟨Bool, inferInstance, inferInstance, boolIKFrame, Fintype.card_bool,
    boolIKFrame_satisfiesNdSuff, boolIKFrame_satisfiesCdStrong, boolIKFrame_satisfiesIdbWeak⟩
end Witness
end CKFrame

end PaperLib.IntuitionisticModal
