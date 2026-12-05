module

public import PaperLib.RepresentationTheory.ArtinAlgebra.DeloopingLevel.ExtensionByZero

/-!
# One-Point Extensions of Finite-Dimensional Algebras and Infinite Delooping Level

Given a field `k`, a finite-dimensional `k`-algebra `A`, and a finitely generated right `A`-module
`M` (viewed as a `(k, A)`-bimodule via the central `k`-action), the **one-point extension** of `A`
by `M` is the formal `2 × 2` upper-triangular matrix algebra
$$B = T(k, A, M) = \begin{pmatrix} k & M \\ 0 & A \end{pmatrix}.$$
Following Vincent Gélinas (*The depth, the delooping level and the finitistic dimension*, Adv. Math.
**394** (2022), 108052, Section 3), one-point extensions convert module-level delooping obstructions
over `A` into algebra-level delooping obstructions over `B`:

1. The top-left projection `fstHom : B →+* k` defines a simple right `B`-module
   `PaperLib.FormalTriangular.cornerSimple` with projective presentation
   `0 ⟶ extByZero M ⟶ e₁ B ⟶ cornerSimple ⟶ 0`, giving
   `Ω_B [cornerSimple] ≅ stableExtByZero [M]` and
   `Ω_B^n [cornerSimple] ≅ stableExtByZero (Ω_A^(n - 1) [M])` for `n ≥ 1`.
2. Every first syzygy `Ω_B [X]` in `stableModuleCategory B` lies in the essential image of
   `PaperLib.FormalTriangular.stableExtByZero`: presenting `X` by `(e₁ B)^r ⊕ (e₂ B)^d ↠ X` where
   `(e₁ B)^r` maps onto `X e₁` along a `k`-basis forces `K e₁ = 0` on the kernel `K`.
3. Hence `dell_A M ≤ dell_B cornerSimple`; whenever `dell_A M = ⊤`, both `dell_B cornerSimple = ⊤`
   and `dell B = ⊤` hold, producing a finite-dimensional `k`-algebra of infinite delooping level.

## Main definitions

- `PaperLib.FormalTriangular.CornerSimple`, `PaperLib.FormalTriangular.cornerSimple`: the corner
  simple right `FormalTriangular k A M`-module carrier and its `FGModuleCat` object.
- `PaperLib.FormalTriangular.stableLoopCornerSimpleIso`,
  `PaperLib.FormalTriangular.iterateStableLoopCornerSimpleIso`: canonical isomorphisms identifying
  the first and iterated syzygies of `cornerSimple` with `stableExtByZero` applied to syzygies of
  `M`.

## Main results

- `PaperLib.FormalTriangular.instIsSimpleModuleCornerSimple`,
  `PaperLib.FormalTriangular.instIsSimpleModuleCornerSimpleObj`: simplicity of the corner module.
- `PaperLib.FormalTriangular.exists_stableLoop_iso_stableExtByZero`: realization of every first
  syzygy `Ω_B [X]` in the essential image of `PaperLib.FormalTriangular.stableExtByZero`.
- `PaperLib.FormalTriangular.deloopingLevel_le_cornerSimple`,
  `PaperLib.FormalTriangular.moduleDeloopingLevel_le_cornerSimple`,
  `PaperLib.FormalTriangular.cornerSimple_moduleDeloopingLevel_eq_top_of_module`,
  `PaperLib.FormalTriangular.deloopingLevel_eq_top_of_module`,
  `PaperLib.FormalTriangular.ringDeloopingLevel_eq_top_of_module`,
  `PaperLib.Algebra.exists_finiteDimensional_deloopingLevel_eq_top`: passage from infinite module
  delooping level to infinite algebra delooping level via one-point extension.

## References

- V. Gélinas, *The depth, the delooping level and the finitistic dimension*, Adv. Math. **394**
  (2022), 108052, doi:10.1016/j.aim.2021.108052.
- I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, Cambridge University Press, 2006,
  ISBN:978-0-521-58423-4.
- M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press, 1995, doi:10.1017/cbo9780511623608.
- D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
-/

public section

universe u

namespace PaperLib

namespace FormalTriangular

open _root_.FormalTriangular _root_.CategoryTheory _root_.CategoryTheory.Limits MulOpposite
  TauCeti TauCeti.FGModuleCat
open PaperLib.CategoryTheory.Functor (iter iterSuccIso')

/-! ### 1. Corner simple module and its syzygies -/

section CornerSimple

/-- Diamond-free wrapper on `k` carrying the corner right `FormalTriangular k A M`-module structure
`op ⟨c', m', a'⟩ • ⟨c⟩ = ⟨c * c'⟩` along `FormalTriangular.fstHom`. -/
@[ext]
structure CornerSimple (k A M : Type*) where
  /-- Wrap a scalar `c : k` in `CornerSimple k A M`. -/
  ofCorner ::
  /-- Underlying scalar in `k`. -/
  val : k

namespace CornerSimple

variable {k A M : Type*}

@[simp]
theorem val_ofCorner (c : k) : (ofCorner c : CornerSimple k A M).val = c := rfl

instance instZero [Zero k] : Zero (CornerSimple k A M) := ⟨⟨0⟩⟩

instance instInhabited [Zero k] : Inhabited (CornerSimple k A M) := ⟨0⟩

instance instAdd [Add k] : Add (CornerSimple k A M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg [Neg k] : Neg (CornerSimple k A M) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub [Sub k] : Sub (CornerSimple k A M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =]
theorem zero_val [Zero k] : (0 : CornerSimple k A M).val = 0 := rfl

@[simp, grind =]
theorem add_val [Add k] (x y : CornerSimple k A M) : (x + y).val = x.val + y.val := rfl

instance instAddCommGroup [AddCommGroup k] : AddCommGroup (CornerSimple k A M) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Right `FormalTriangular k A M`-module structure on `CornerSimple k A M` via `fstHom`. -/
instance instModule [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] : Module (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M) where
  smul b v := ⟨v.val * b.unop.fst⟩
  one_smul v := by ext; exact mul_one v.val
  mul_smul b₁ b₂ v := by ext; exact (mul_assoc v.val b₂.unop.fst b₁.unop.fst).symm
  smul_zero b := by ext; exact zero_mul b.unop.fst
  smul_add b x y := by ext; exact add_mul x.val y.val b.unop.fst
  add_smul b₁ b₂ v := by ext; exact mul_add v.val b₁.unop.fst b₂.unop.fst
  zero_smul v := by ext; exact mul_zero v.val

@[simp, grind =]
theorem smul_val [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] (b : (FormalTriangular k A M)ᵐᵒᵖ) (v : CornerSimple k A M) :
    (b • v).val = v.val * b.unop.fst := rfl

/-- `CornerSimple k A M` is cyclic, hence finitely generated over `(FormalTriangular k A M)ᵐᵒᵖ`. -/
instance instModuleFinite [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] : Module.Finite (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M) := by
  let q : (FormalTriangular k A M)ᵐᵒᵖ →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] CornerSimple k A M :=
    { toFun := fun b ↦ ⟨b.unop.fst⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective q fun v ↦ ⟨op ⟨v.val, 0, 0⟩, rfl⟩

end CornerSimple

section CornerSimpleProps

variable (k A M : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]

/-- The corner simple right `FormalTriangular k A M`-module `k` viewed in `FGModuleCat`. -/
@[expose]
def cornerSimple : FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ :=
  _root_.FGModuleCat.of (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M)

/-- `CornerSimple k A M` is a simple right `FormalTriangular k A M`-module. -/
instance instIsSimpleModuleCornerSimple :
    IsSimpleModule (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M) := by
  have : IsSimpleOrder (Submodule (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M)) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
        have h1 : (⟨1⟩ : CornerSimple k A M) ∈
            (⊤ : Submodule (FormalTriangular k A M)ᵐᵒᵖ (CornerSimple k A M)) := Submodule.mem_top
        rw [← h, Submodule.mem_bot] at h1
        exact one_ne_zero (congrArg CornerSimple.val h1)⟩
      eq_bot_or_eq_top := fun U ↦ by
        classical
        by_cases hU : ∃ u ∈ U, u ≠ 0
        · right
          obtain ⟨u, huU, hu0⟩ := hU
          have hval : u.val ≠ 0 := fun hv ↦ hu0 (CornerSimple.ext hv)
          rw [eq_top_iff]
          intro w _
          have hw : (op (⟨u.val⁻¹ * w.val, 0, 0⟩ : FormalTriangular k A M)) • u = w := by
            ext
            simp [mul_inv_cancel_left₀ hval]
          rw [← hw]
          exact U.smul_mem _ huU
        · left
          push Not at hU
          rw [eq_bot_iff]
          intro u hu
          rw [Submodule.mem_bot]
          exact hU u hu }
  exact IsSimpleModule.mk

/-- Instance of `IsSimpleModule` on the `FGModuleCat` object `cornerSimple k A M`. -/
instance instIsSimpleModuleCornerSimpleObj :
    IsSimpleModule (FormalTriangular k A M)ᵐᵒᵖ (cornerSimple k A M) :=
  instIsSimpleModuleCornerSimple k A M

variable [IsNoetherianRing Aᵐᵒᵖ]

/-- From the projective presentation `0 ⟶ extByZero M ⟶ e₁ B ⟶ cornerSimple ⟶ 0`, the first syzygy
`Ω_B [cornerSimple]` is canonically isomorphic to `stableExtByZero [M]`. -/
noncomputable def stableLoopCornerSimpleIso :
    (stableModuleLoop (FormalTriangular k A M)).obj
        ((stableModuleFunctor (FormalTriangular k A M)).obj (cornerSimple k A M)) ≅
      (stableExtByZero k A M).obj
        ((stableModuleFunctor A).obj (_root_.FGModuleCat.of Aᵐᵒᵖ M)) := by
  have : Module.Finite (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) := moduleFinite_rowOneMod k A M
  have : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) :=
    moduleProjective_rowOneMod k A M
  let P₁ : FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ :=
    _root_.FGModuleCat.of (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M)
  have : Projective P₁ :=
    _root_.FGModuleCat.projective_of_moduleProjective (FormalTriangular k A M)ᵐᵒᵖ P₁
  let ιLin : ExtByZero k M M →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] RowOneMod k M :=
    { toFun := fun v ↦ ⟨0, v.toExt⟩
      map_add' := fun x y ↦ RowOneMod.ext (zero_add (0 : k)).symm rfl
      map_smul' := fun b v ↦ by
        refine RowOneMod.ext (zero_mul b.unop.fst).symm ?_
        have h0 : (0 : k) • b.unop.offDiag + op b.unop.snd • v.toExt = op b.unop.snd • v.toExt := by
          rw [zero_smul, zero_add]
        exact h0.symm }
  let πLin : RowOneMod k M →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] CornerSimple k A M :=
    { toFun := fun v ↦ ⟨v.fst⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ι : (extByZero k A M).obj (_root_.FGModuleCat.of Aᵐᵒᵖ M) ⟶ P₁ :=
    _root_.FGModuleCat.ofHom ιLin
  let π : P₁ ⟶ cornerSimple k A M := _root_.FGModuleCat.ofHom πLin
  have hzero : ι ≫ π = 0 := by ext; rfl
  let S : ShortComplex (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ) := ShortComplex.mk ι π hzero
  have hSE : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_
      (ConcreteCategory.mono_of_injective ι fun x y h ↦
        ExtByZero.ext (congrArg RowOneMod.offDiag h))
      (ConcreteCategory.epi_of_surjective π fun v ↦ ⟨⟨v.val, 0⟩, rfl⟩)
    rw [← ShortComplex.exact_map_iff_of_faithful S
        (forget₂ (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)
          (ModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro v
    constructor
    · intro hv
      have hv0 : v.fst = 0 := congrArg CornerSimple.val hv
      exact ⟨⟨v.offDiag⟩, RowOneMod.ext hv0.symm rfl⟩
    · rintro ⟨w, rfl⟩
      rfl
  let pres : (ExactStructure.abelian
      (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).ProjectivePresentation (cornerSimple k A M) :=
    { K := (extByZero k A M).obj (_root_.FGModuleCat.of Aᵐᵒᵖ M)
      P := P₁
      i := ι
      p := π
      zero := hzero
      conflation := (ExactStructure.abelian_conflation S).mpr hSE
      isProjective := (ExactStructure.abelian_isProjective_iff P₁).mpr inferInstance }
  exact (ExactStructure.abelian_enoughProjectives
    (A := FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).stableLoopObjIso pres

/-- For every `n ≥ 1`, `Ω_B^n [cornerSimple] ≅ stableExtByZero (Ω_A^(n - 1) [M])`. -/
noncomputable def iterateStableLoopCornerSimpleIso {n : ℕ} (hn : 1 ≤ n) :
    ((iter (stableModuleLoop (FormalTriangular k A M)) n).obj
        ((stableModuleFunctor (FormalTriangular k A M)).obj (cornerSimple k A M))) ≅
      (stableExtByZero k A M).obj
        ((iter (stableModuleLoop A) (n - 1)).obj
          ((stableModuleFunctor A).obj (_root_.FGModuleCat.of Aᵐᵒᵖ M))) := by
  let X := (stableModuleFunctor (FormalTriangular k A M)).obj (cornerSimple k A M)
  have heq : 1 + (n - 1) = n := by omega
  let eSplit : (iter (stableModuleLoop (FormalTriangular k A M)) n).obj X ≅
      (iter (stableModuleLoop (FormalTriangular k A M)) (n - 1)).obj
        ((stableModuleLoop (FormalTriangular k A M)).obj X) :=
    eqToIso (congrArg (fun t ↦ (iter (stableModuleLoop (FormalTriangular k A M)) t).obj X)
      heq.symm) ≪≫
      PaperLib.CategoryTheory.Functor.iterAddObj
        (stableModuleLoop (FormalTriangular k A M)) 1 (n - 1) X
  exact eSplit ≪≫
    (iter (stableModuleLoop (FormalTriangular k A M)) (n - 1)).mapIso
      (stableLoopCornerSimpleIso k A M) ≪≫
    iterateStableExtByZeroLoopIso k A M (n - 1)
      ((stableModuleFunctor A).obj (_root_.FGModuleCat.of Aᵐᵒᵖ M))

end CornerSimpleProps

end CornerSimple

/-! ### 2. Essential image of first syzygies and infinite delooping level -/

section FirstSyzygyAndTop

@[ext]
private structure ZeroCornerRight (K₀ : Type u) where
  ofZero ::
  toZero : K₀

namespace ZeroCornerRight

private instance instZero {K₀ : Type u} [Zero K₀] : Zero (ZeroCornerRight K₀) := ⟨⟨0⟩⟩

private instance instAdd {K₀ : Type u} [Add K₀] : Add (ZeroCornerRight K₀) :=
  ⟨fun x y ↦ ⟨x.toZero + y.toZero⟩⟩

private instance instNeg {K₀ : Type u} [Neg K₀] : Neg (ZeroCornerRight K₀) :=
  ⟨fun x ↦ ⟨-x.toZero⟩⟩

private instance instSub {K₀ : Type u} [Sub K₀] : Sub (ZeroCornerRight K₀) :=
  ⟨fun x y ↦ ⟨x.toZero - y.toZero⟩⟩

@[simp]
private theorem add_toZero {K₀ : Type u} [Add K₀] (x y : ZeroCornerRight K₀) :
    (x + y).toZero = x.toZero + y.toZero := rfl

private instance instAddCommGroup {K₀ : Type u} [AddCommGroup K₀] :
    AddCommGroup (ZeroCornerRight K₀) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[reducible]
private def mkModule (k A M : Type u) {K₀ : Type u} [Ring k] [Ring A] [AddCommGroup M] [Module k M]
    [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup K₀]
    [Module (FormalTriangular k A M)ᵐᵒᵖ K₀]
    (hKill : ∀ y : K₀, (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • y = 0) :
    Module Aᵐᵒᵖ (ZeroCornerRight K₀) where
  smul a z := ⟨(inrOpAddHom k A M a) • z.toZero⟩
  one_smul z := by
    apply ZeroCornerRight.ext
    have h1 : inrOpAddHom k A M (1 : Aᵐᵒᵖ) =
        (1 : (FormalTriangular k A M)ᵐᵒᵖ) - op (idemLeft k A M) := by
      apply unop_injective
      ext <;> simp [inrOpAddHom_apply]
    change (inrOpAddHom k A M 1) • z.toZero = z.toZero
    rw [h1, sub_smul, one_smul, hKill z.toZero, sub_zero]
  mul_smul a₁ a₂ z := by
    apply ZeroCornerRight.ext
    have hmul : inrOpAddHom k A M (a₁ * a₂) =
        inrOpAddHom k A M a₁ * inrOpAddHom k A M a₂ := by
      apply unop_injective
      ext <;> simp [inrOpAddHom_apply]
    change (inrOpAddHom k A M (a₁ * a₂)) • z.toZero =
      (inrOpAddHom k A M a₁) • (inrOpAddHom k A M a₂) • z.toZero
    rw [hmul, mul_smul]
  smul_zero a := ZeroCornerRight.ext (smul_zero (inrOpAddHom k A M a))
  smul_add a x y := ZeroCornerRight.ext (smul_add (inrOpAddHom k A M a) x.toZero y.toZero)
  add_smul a₁ a₂ z := by
    apply ZeroCornerRight.ext
    change (inrOpAddHom k A M (a₁ + a₂)) • z.toZero =
      (inrOpAddHom k A M a₁) • z.toZero + (inrOpAddHom k A M a₂) • z.toZero
    rw [(inrOpAddHom k A M).map_add, add_smul]
  zero_smul z := by
    apply ZeroCornerRight.ext
    change (inrOpAddHom k A M 0) • z.toZero = 0
    rw [(inrOpAddHom k A M).map_zero, zero_smul]

end ZeroCornerRight

section EssentialImageSyzygy

variable (k A M : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing Aᵐᵒᵖ] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]

/-- Every first syzygy `Ω_B [X]` in `stableModuleCategory (FormalTriangular k A M)` is isomorphic to
`(stableExtByZero k A M).obj [N]` for some finitely generated right `A`-module `N`. -/
theorem exists_stableLoop_iso_stableExtByZero
    (X : FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ) :
    ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
      Nonempty ((stableModuleLoop (FormalTriangular k A M)).obj
        ((stableModuleFunctor (FormalTriangular k A M)).obj X) ≅
        (stableExtByZero k A M).obj ((stableModuleFunctor A).obj N)) := by
  let _ : Module k X := Module.compHom X (algebraMap k (FormalTriangular k A M)ᵐᵒᵖ)
  have : IsScalarTower k (FormalTriangular k A M)ᵐᵒᵖ X :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite k (FormalTriangular k A M)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : FiniteDimensional k X := Module.Finite.trans (FormalTriangular k A M)ᵐᵒᵖ X
  let E₁ : X →ₗ[k] X :=
    { toFun := fun x ↦ (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ by
        change (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
          (algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c • x) =
          algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c •
            ((op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  let E₂ : X →ₗ[k] X :=
    { toFun := fun x ↦ (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ by
        change (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
          (algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c • x) =
          algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c •
            ((op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  let V₁ : Submodule k X := LinearMap.ker E₂
  let V₂ : Submodule k X := LinearMap.ker E₁
  let r := Module.finrank k V₁
  let d := Module.finrank k V₂
  let b₁ : Module.Basis (Fin r) k V₁ := Module.finBasis k V₁
  let b₂ : Module.Basis (Fin d) k V₂ := Module.finBasis k V₂
  have hv₁_idem : ∀ v : V₁, (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (v : X) = v := by
    intro v
    have hv : (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (v : X) = 0 := v.2
    have h1 : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) + op (idemRight k A M) = 1 := by
      rw [← MulOpposite.op_add, idemLeft_add_idemRight, MulOpposite.op_one]
    calc (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (v : X)
        = ((op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) + op (idemRight k A M)) • (v : X) :=
            by rw [add_smul, hv, add_zero]
      _ = (v : X) := by rw [h1, one_smul]
  have hv₂_idem : ∀ w : V₂,
      (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (w : X) = w := by
    intro w
    have hw : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (w : X) = 0 := w.2
    have h1 : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) + op (idemRight k A M) = 1 := by
      rw [← MulOpposite.op_add, idemLeft_add_idemRight, MulOpposite.op_one]
    calc (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (w : X)
        = ((op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) + op (idemRight k A M)) • (w : X) :=
            by rw [add_smul, hw, zero_add]
      _ = (w : X) := by rw [h1, one_smul]
  have hv₁_smul : ∀ (c : k) (v : V₁),
      (op (⟨c, 0, 0⟩ : FormalTriangular k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • (v : X) =
        c • (v : X) := by
    intro c v
    have hc : (op (⟨c, 0, 0⟩ : FormalTriangular k A M) : (FormalTriangular k A M)ᵐᵒᵖ) =
        algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c * op (idemLeft k A M) := by
      apply unop_injective
      change (⟨c, 0, 0⟩ : FormalTriangular k A M) =
        idemLeft k A M * algebraMap k (FormalTriangular k A M) c
      ext <;> simp
    rw [hc, mul_smul, hv₁_idem v]
    rfl
  have hv₂_smul : ∀ (c : k) (w : V₂),
      (op (⟨0, 0, algebraMap k A c⟩ : FormalTriangular k A M) :
        (FormalTriangular k A M)ᵐᵒᵖ) • (w : X) = c • (w : X) := by
    intro c w
    have hc : (op (⟨0, 0, algebraMap k A c⟩ : FormalTriangular k A M) :
        (FormalTriangular k A M)ᵐᵒᵖ) =
        algebraMap k (FormalTriangular k A M)ᵐᵒᵖ c * op (idemRight k A M) := by
      apply unop_injective
      change (⟨0, 0, algebraMap k A c⟩ : FormalTriangular k A M) =
        idemRight k A M * algebraMap k (FormalTriangular k A M) c
      ext <;> simp
    rw [hc, mul_smul, hv₂_idem w]
    rfl
  have : Module.Finite (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) := moduleFinite_rowOneMod k A M
  have : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (Fin r → RowOneMod k M) :=
    moduleProjective_pi_rowOneMod k A M r
  have : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (Fin d → ExtByZero k M Aᵐᵒᵖ) :=
    moduleProjective_pi_extByZero_self k A M d
  let eReg := regularDecompLinearEquiv k A M
  let Pmod := (Fin r → RowOneMod k M) × (Fin d → ExtByZero k M Aᵐᵒᵖ)
  have hProjPmod : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ Pmod := inferInstance
  let pLin : Pmod →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] X :=
    { toFun := fun p ↦
        (∑ i : Fin r, (eReg.symm (p.1 i, 0)) • (b₁ i : X)) +
          ∑ j : Fin d, (eReg.symm (0, p.2 j)) • (b₂ j : X)
      map_add' := fun p q ↦ by
        have h₁ : ∀ i : Fin r,
            (eReg.symm ((p + q).1 i, 0)) • (b₁ i : X) =
              (eReg.symm (p.1 i, 0)) • (b₁ i : X) + (eReg.symm (q.1 i, 0)) • (b₁ i : X) := by
          intro i
          have hp1 : ((p + q).1 i, (0 : ExtByZero k M Aᵐᵒᵖ)) = (p.1 i, 0) + (q.1 i, 0) :=
            Prod.ext rfl (add_zero 0).symm
          rw [hp1, eReg.symm.map_add, add_smul]
        have h₂ : ∀ j : Fin d,
            (eReg.symm (0, (p + q).2 j)) • (b₂ j : X) =
              (eReg.symm (0, p.2 j)) • (b₂ j : X) + (eReg.symm (0, q.2 j)) • (b₂ j : X) := by
          intro j
          have hp2 : ((0 : RowOneMod k M), (p + q).2 j) = (0, p.2 j) + (0, q.2 j) :=
            Prod.ext (add_zero 0).symm rfl
          rw [hp2, eReg.symm.map_add, add_smul]
        simp only [h₁, h₂, Finset.sum_add_distrib]
        abel
      map_smul' := fun z p ↦ by
        simp only [RingHom.id_apply, smul_add, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hp1 : ((z • p).1 i, (0 : ExtByZero k M Aᵐᵒᵖ)) = z • (p.1 i, 0) :=
            Prod.ext rfl (smul_zero z).symm
          rw [hp1, eReg.symm.map_smul, smul_eq_mul, mul_smul]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hp2 : ((0 : RowOneMod k M), (z • p).2 j) = z • (0, p.2 j) :=
            Prod.ext (smul_zero z).symm rfl
          rw [hp2, eReg.symm.map_smul, smul_eq_mul, mul_smul] }
  have hpSurj : Function.Surjective pLin := by
    intro x
    have hx1 : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x ∈ V₁ := by
      change (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
        ((op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x) = 0
      rw [← mul_smul, ← MulOpposite.op_mul, idemLeft_mul_idemRight, MulOpposite.op_zero, zero_smul]
    have hx2 : (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x ∈ V₂ := by
      change (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
        ((op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x) = 0
      rw [← mul_smul, ← MulOpposite.op_mul, idemRight_mul_idemLeft, MulOpposite.op_zero, zero_smul]
    let v₁ : V₁ := ⟨(op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x, hx1⟩
    let v₂ : V₂ := ⟨(op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x, hx2⟩
    let u : Fin r → RowOneMod k M := fun i ↦ ⟨b₁.repr v₁ i, 0⟩
    let v : Fin d → ExtByZero k M Aᵐᵒᵖ := fun j ↦ ⟨op (algebraMap k A (b₂.repr v₂ j))⟩
    refine ⟨(u, v), ?_⟩
    dsimp only [pLin, LinearMap.coe_mk, AddHom.coe_mk, u, v, eReg]
    simp only [regularDecompLinearEquiv_symm_apply, ExtByZero.zero_toExt,
      RowOneMod.zero_fst, RowOneMod.zero_offDiag]
    have hsum1 : (∑ i : Fin r,
        (op (⟨b₁.repr v₁ i, 0, (0 : Aᵐᵒᵖ).unop⟩ : FormalTriangular k A M) :
          (FormalTriangular k A M)ᵐᵒᵖ) • (b₁ i : X)) = (v₁ : X) := by
      simp only [MulOpposite.unop_zero, hv₁_smul]
      exact (map_sum V₁.subtype _ _).symm.trans (congrArg Subtype.val (b₁.sum_repr v₁))
    have hsum2 : (∑ j : Fin d,
        (op (⟨0, 0, (op (algebraMap k A (b₂.repr v₂ j))).unop⟩ : FormalTriangular k A M) :
          (FormalTriangular k A M)ᵐᵒᵖ) • (b₂ j : X)) = (v₂ : X) := by
      simp only [MulOpposite.unop_op, hv₂_smul]
      exact (map_sum V₂.subtype _ _).symm.trans (congrArg Subtype.val (b₂.sum_repr v₂))
    rw [hsum1, hsum2]
    change (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x +
      (op (idemRight k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • x = x
    rw [← add_smul, ← MulOpposite.op_add, idemLeft_add_idemRight, MulOpposite.op_one, one_smul]
  let K : Submodule (FormalTriangular k A M)ᵐᵒᵖ Pmod := LinearMap.ker pLin
  have hKillK : ∀ y : K, (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • y = 0 := by
    intro y
    have hy : pLin y.1 = 0 := y.2
    have he1p : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) • pLin y.1 = 0 := by
      rw [hy, smul_zero]
    dsimp only [pLin, LinearMap.coe_mk, AddHom.coe_mk] at he1p
    rw [smul_add, Finset.smul_sum, Finset.smul_sum] at he1p
    have hterm1 : ∀ i : Fin r,
        (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
          ((eReg.symm (y.1.1 i, 0)) • (b₁ i : X)) = (y.1.1 i).fst • (b₁ i : X) := by
      intro i
      rw [← mul_smul]
      have hm : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) * eReg.symm (y.1.1 i, 0) =
          op ⟨(y.1.1 i).fst, 0, 0⟩ := by
        apply unop_injective
        change (⟨(y.1.1 i).fst, (y.1.1 i).offDiag, 0⟩ : FormalTriangular k A M) *
          idemLeft k A M = ⟨(y.1.1 i).fst, 0, 0⟩
        ext <;> simp
      rw [hm, hv₁_smul]
    have hterm2 : ∀ j : Fin d,
        (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) •
          ((eReg.symm (0, y.1.2 j)) • (b₂ j : X)) = 0 := by
      intro j
      rw [← mul_smul]
      have hm : (op (idemLeft k A M) : (FormalTriangular k A M)ᵐᵒᵖ) * eReg.symm (0, y.1.2 j) =
          0 := by
        apply unop_injective
        change (⟨0, 0, (y.1.2 j).toExt.unop⟩ : FormalTriangular k A M) * idemLeft k A M = 0
        ext <;> simp
      rw [hm, zero_smul]
    simp only [hterm1, hterm2, Finset.sum_const_zero, add_zero] at he1p
    have hlin : ∑ i : Fin r, (y.1.1 i).fst • b₁ i = 0 := by
      apply Subtype.ext
      exact (map_sum V₁.subtype _ _).trans he1p
    have hcf : ∀ i : Fin r, (y.1.1 i).fst = 0 :=
      Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i ↦ (y.1.1 i).fst) hlin
    apply Subtype.ext
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · refine RowOneMod.ext ?_ ?_
      · change (y.1.1 i).fst * 1 = 0
        rw [hcf i, zero_mul]
      · change (y.1.1 i).fst • (0 : M) + op (0 : A) • (y.1.1 i).offDiag = 0
        rw [smul_zero, MulOpposite.op_zero, zero_smul, add_zero]
    · apply ExtByZero.ext
      change op (0 : A) • (y.1.2 j).toExt = 0
      rw [MulOpposite.op_zero, zero_smul]
  have hBaction : ∀ (z : (FormalTriangular k A M)ᵐᵒᵖ) (y : K),
      z • y = (inrOpAddHom k A M (op z.unop.snd)) • y := by
    intro z y
    have hz : z = op (⟨z.unop.fst, z.unop.offDiag, 0⟩ : FormalTriangular k A M) *
        op (idemLeft k A M) + inrOpAddHom k A M (op z.unop.snd) := by
      apply unop_injective
      change z.unop =
        idemLeft k A M * (⟨z.unop.fst, z.unop.offDiag, 0⟩ : FormalTriangular k A M) +
          ⟨0, 0, z.unop.snd⟩
      ext <;> simp
    conv_lhs => rw [hz]
    rw [add_smul, mul_smul, hKillK y, smul_zero, zero_add]
  let _ : Module Aᵐᵒᵖ (ZeroCornerRight K) := ZeroCornerRight.mkModule k A M hKillK
  have hFinK : Module.Finite (FormalTriangular k A M)ᵐᵒᵖ K := inferInstance
  have hFinN : Module.Finite Aᵐᵒᵖ (ZeroCornerRight K) := by
    obtain ⟨s, qK, hqK⟩ := Module.Finite.exists_fin' (FormalTriangular k A M)ᵐᵒᵖ K
    let qN : (Fin s → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] ZeroCornerRight K :=
      { toFun := fun w ↦ ⟨qK (fun i ↦ inrOpAddHom k A M (w i))⟩
        map_add' := fun w₁ w₂ ↦ ZeroCornerRight.ext <| by
          have hadd : (fun i : Fin s ↦ inrOpAddHom k A M ((w₁ + w₂) i)) =
              (fun i ↦ inrOpAddHom k A M (w₁ i)) + (fun i ↦ inrOpAddHom k A M (w₂ i)) := by
            funext i
            exact (inrOpAddHom k A M).map_add (w₁ i) (w₂ i)
          exact (congrArg qK hadd).trans (qK.map_add _ _)
        map_smul' := fun a w ↦ ZeroCornerRight.ext <| by
          have hsmul : (fun i : Fin s ↦ inrOpAddHom k A M ((a • w) i)) =
              (inrOpAddHom k A M a) • (fun i ↦ inrOpAddHom k A M (w i)) := by
            funext i
            apply unop_injective
            change (⟨0, 0, (a * w i).unop⟩ : FormalTriangular k A M) =
              (⟨0, 0, (w i).unop⟩ : FormalTriangular k A M) * ⟨0, 0, a.unop⟩
            ext <;> simp
          exact (congrArg qK hsmul).trans (qK.map_smul _ _) }
    refine Module.Finite.of_surjective qN fun z ↦ ?_
    obtain ⟨u, hu⟩ := hqK z.toZero
    refine ⟨fun i ↦ op (u i).unop.snd, ?_⟩
    apply ZeroCornerRight.ext
    dsimp only [qN, LinearMap.coe_mk, AddHom.coe_mk]
    have huSum : u = ∑ i : Fin s, u i • Pi.single i (1 : (FormalTriangular k A M)ᵐᵒᵖ) := by
      funext j; simp [Pi.single_apply]
    have huSum2 : (fun i : Fin s ↦ inrOpAddHom k A M (op (u i).unop.snd)) =
        ∑ i : Fin s, (inrOpAddHom k A M (op (u i).unop.snd)) •
          Pi.single i (1 : (FormalTriangular k A M)ᵐᵒᵖ) := by
      funext j; simp [Pi.single_apply]
    have hqK1 : qK (fun i : Fin s ↦ inrOpAddHom k A M (op (u i).unop.snd)) =
        ∑ i : Fin s, (inrOpAddHom k A M (op (u i).unop.snd)) •
          qK (Pi.single i (1 : (FormalTriangular k A M)ᵐᵒᵖ)) := by
      conv_lhs => rw [huSum2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ qK.map_smul _ _
    have hqK2 : z.toZero =
        ∑ i : Fin s, u i • qK (Pi.single i (1 : (FormalTriangular k A M)ᵐᵒᵖ)) := by
      rw [← hu]
      conv_lhs => rw [huSum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ qK.map_smul _ _
    rw [hqK1, hqK2]
    exact Finset.sum_congr rfl fun i _ ↦ (hBaction (u i) _).symm
  let N : FGModuleCat.{u} Aᵐᵒᵖ := _root_.FGModuleCat.of Aᵐᵒᵖ (ZeroCornerRight K)
  let eK : K ≃ₗ[(FormalTriangular k A M)ᵐᵒᵖ] ExtByZero k M (ZeroCornerRight K) :=
    { toFun := fun y ↦ ⟨⟨y⟩⟩
      invFun := fun v ↦ v.toExt.toZero
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ ExtByZero.ext (ZeroCornerRight.ext rfl)
      map_smul' := fun z y ↦ ExtByZero.ext (ZeroCornerRight.ext (hBaction z y)) }
  let Pobj : FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ :=
    _root_.FGModuleCat.of (FormalTriangular k A M)ᵐᵒᵖ Pmod
  have : Projective Pobj :=
    _root_.FGModuleCat.projective_of_moduleProjective (FormalTriangular k A M)ᵐᵒᵖ Pobj
  let Kobj : FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ :=
    _root_.FGModuleCat.of (FormalTriangular k A M)ᵐᵒᵖ K
  let j : Kobj ⟶ Pobj := _root_.FGModuleCat.ofHom K.subtype
  let p : Pobj ⟶ X := _root_.FGModuleCat.ofHom pLin
  have hzero : j ≫ p = 0 := by
    ext y
    exact y.2
  let S : ShortComplex (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ) := ShortComplex.mk j p hzero
  have hSE : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_
      (ConcreteCategory.mono_of_injective j (Submodule.subtype_injective K))
      (ConcreteCategory.epi_of_surjective p hpSurj)
    rw [← ShortComplex.exact_map_iff_of_faithful S
        (forget₂ (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)
          (ModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_iff.mpr (Submodule.range_subtype K).symm
  let pres : (ExactStructure.abelian
      (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).ProjectivePresentation X :=
    { K := Kobj
      P := Pobj
      i := j
      p := p
      zero := hzero
      conflation := (ExactStructure.abelian_conflation S).mpr hSE
      isProjective := (ExactStructure.abelian_isProjective_iff Pobj).mpr inferInstance }
  let isoLoop : (stableModuleLoop (FormalTriangular k A M)).obj
      ((stableModuleFunctor (FormalTriangular k A M)).obj X) ≅
      (stableModuleFunctor (FormalTriangular k A M)).obj Kobj :=
    (ExactStructure.abelian_enoughProjectives
      (A := FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).stableLoopObjIso pres
  exact ⟨N, ⟨isoLoop ≪≫
    (stableModuleFunctor (FormalTriangular k A M)).mapIso eK.toFGModuleCatIso⟩⟩

/-- Over a right Noetherian finite-dimensional `k`-algebra `A`, `dell_A M ≤ dell_B cornerSimple`
where `B = FormalTriangular k A M`. -/
theorem deloopingLevel_le_cornerSimple :
    FGModuleCat.deloopingLevel A (_root_.FGModuleCat.of Aᵐᵒᵖ M) ≤
      FGModuleCat.deloopingLevel (FormalTriangular k A M) (cornerSimple k A M) := by
  let B := FormalTriangular k A M
  cases h : FGModuleCat.deloopingLevel B (cornerSimple k A M) with
  | top => exact le_top
  | coe n =>
    obtain ⟨Y, ⟨r⟩⟩ := (FGModuleCat.deloopingLevel_le_natCast_iff (cornerSimple k A M) n).mp
      (le_of_eq h)
    let eComm : (stableModuleLoop B).obj
        ((iter (stableModuleLoop B) (n + 1)).obj ((stableModuleFunctor B).obj Y)) ≅
        (iter (stableModuleLoop B) (n + 1)).obj
          ((stableModuleLoop B).obj ((stableModuleFunctor B).obj Y)) :=
      (iterSuccIso' (stableModuleLoop B) (n + 1)).app
        ((stableModuleFunctor B).obj Y)
    let r' : Retract
        ((iter (stableModuleLoop B) (n + 1)).obj
          ((stableModuleFunctor B).obj (cornerSimple k A M)))
        ((iter (stableModuleLoop B) (n + 1)).obj
          ((stableModuleLoop B).obj ((stableModuleFunctor B).obj Y))) :=
      PaperLib.CategoryTheory.Retract.congrIso (Iso.refl _) eComm (r.map (stableModuleLoop B))
    obtain ⟨N, ⟨eY⟩⟩ := exists_stableLoop_iso_stableExtByZero k A M Y
    let eLeft := iterateStableLoopCornerSimpleIso k A M (Nat.le_add_left 1 n)
    let eRight := (iter (stableModuleLoop B) (n + 1)).mapIso eY ≪≫
      iterateStableExtByZeroLoopIso k A M (n + 1) ((stableModuleFunctor A).obj N)
    let rB := PaperLib.CategoryTheory.Retract.congrIso eLeft eRight r'
    let iA := (stableExtByZero k A M).preimage rB.i
    let pA := (stableExtByZero k A M).preimage rB.r
    have hret : iA ≫ pA = 𝟙 _ := by
      apply (stableExtByZero k A M).map_injective
      rw [(stableExtByZero k A M).map_comp, (stableExtByZero k A M).map_preimage,
        (stableExtByZero k A M).map_preimage, rB.retract, (stableExtByZero k A M).map_id]
    exact (FGModuleCat.deloopingLevel_le_natCast_iff (_root_.FGModuleCat.of Aᵐᵒᵖ M) n).mpr
      ⟨N, ⟨⟨iA, pA, hret⟩⟩⟩

/-- When `[IsNoetherianRing Aᵐᵒᵖ]` is in scope, if `PaperLib.FGModuleCat.deloopingLevel A M = ⊤`,
then `PaperLib.FGModuleCat.deloopingLevel (FormalTriangular k A M) cornerSimple = ⊤` and
`PaperLib.Ring.deloopingLevel (FormalTriangular k A M) = ⊤`. -/
theorem ringDeloopingLevel_eq_top_of_module
    (hM : FGModuleCat.deloopingLevel A (_root_.FGModuleCat.of Aᵐᵒᵖ M) = ⊤) :
    FGModuleCat.deloopingLevel (FormalTriangular k A M) (cornerSimple k A M) = ⊤ ∧
      Ring.deloopingLevel (FormalTriangular k A M) = ⊤ := by
  have hCorner : FGModuleCat.deloopingLevel (FormalTriangular k A M) (cornerSimple k A M) = ⊤ :=
    top_unique (hM ▸ deloopingLevel_le_cornerSimple k A M)
  exact ⟨hCorner, Ring.deloopingLevel_eq_top_of_exists_isSimpleModule
    ⟨cornerSimple k A M, inferInstance, hCorner⟩⟩

end EssentialImageSyzygy

section AlgebraOnePointTop

variable (k A M : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]

/-- Over any finite-dimensional `k`-algebra `A`,
`PaperLib.Algebra.moduleDeloopingLevel k A M ≤`
`PaperLib.Algebra.moduleDeloopingLevel k (FormalTriangular k A M) cornerSimple`. -/
theorem moduleDeloopingLevel_le_cornerSimple :
    Algebra.moduleDeloopingLevel k A (_root_.FGModuleCat.of Aᵐᵒᵖ M) ≤
      Algebra.moduleDeloopingLevel k (FormalTriangular k A M) (cornerSimple k A M) := by
  let _ := FiniteDimensional.isNoetherianRing_op k A
  rw [Algebra.moduleDeloopingLevel_eq, Algebra.moduleDeloopingLevel_eq]
  exact deloopingLevel_le_cornerSimple k A M

/-- If `PaperLib.Algebra.moduleDeloopingLevel k A M = ⊤`, then `cornerSimple` has infinite
delooping level over `FormalTriangular k A M`. -/
theorem cornerSimple_moduleDeloopingLevel_eq_top_of_module
    (hM : Algebra.moduleDeloopingLevel k A (_root_.FGModuleCat.of Aᵐᵒᵖ M) = ⊤) :
    Algebra.moduleDeloopingLevel k (FormalTriangular k A M) (cornerSimple k A M) = ⊤ :=
  top_unique (hM ▸ moduleDeloopingLevel_le_cornerSimple k A M)

/-- If `PaperLib.Algebra.moduleDeloopingLevel k A M = ⊤`, then both `cornerSimple` and the
one-point extension algebra `FormalTriangular k A M` have infinite delooping level. -/
theorem deloopingLevel_eq_top_of_module
    (hM : Algebra.moduleDeloopingLevel k A (_root_.FGModuleCat.of Aᵐᵒᵖ M) = ⊤) :
    Algebra.moduleDeloopingLevel k (FormalTriangular k A M) (cornerSimple k A M) = ⊤ ∧
      Algebra.deloopingLevel k (FormalTriangular k A M) = ⊤ := by
  have hCorner := cornerSimple_moduleDeloopingLevel_eq_top_of_module k A M hM
  exact ⟨hCorner, Algebra.deloopingLevel_eq_top_of_exists_isSimpleModule
    ⟨cornerSimple k A M, inferInstance, hCorner⟩⟩

end AlgebraOnePointTop

end FirstSyzygyAndTop

end FormalTriangular

/-! ### 3. Existence of finite-dimensional algebras of infinite delooping level -/

namespace Algebra

open _root_.CategoryTheory MulOpposite

@[ext]
private structure BimoduleOfRight (k A M : Type u) where
  ofMod ::
  toMod : M

namespace BimoduleOfRight

variable {k A M : Type u}

private instance instZero [Zero M] : Zero (BimoduleOfRight k A M) := ⟨⟨0⟩⟩

private instance instAdd [Add M] : Add (BimoduleOfRight k A M) :=
  ⟨fun x y ↦ ⟨x.toMod + y.toMod⟩⟩

private instance instNeg [Neg M] : Neg (BimoduleOfRight k A M) := ⟨fun x ↦ ⟨-x.toMod⟩⟩

private instance instSub [Sub M] : Sub (BimoduleOfRight k A M) :=
  ⟨fun x y ↦ ⟨x.toMod - y.toMod⟩⟩

private instance instAddCommGroup [AddCommGroup M] : AddCommGroup (BimoduleOfRight k A M) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance instModuleOp [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Module Aᵐᵒᵖ (BimoduleOfRight k A M) where
  smul a x := ⟨a • x.toMod⟩
  one_smul x := BimoduleOfRight.ext (one_smul Aᵐᵒᵖ x.toMod)
  mul_smul a₁ a₂ x := BimoduleOfRight.ext (mul_smul a₁ a₂ x.toMod)
  smul_zero a := BimoduleOfRight.ext (smul_zero a)
  smul_add a x y := BimoduleOfRight.ext (smul_add a x.toMod y.toMod)
  add_smul a₁ a₂ x := BimoduleOfRight.ext (add_smul a₁ a₂ x.toMod)
  zero_smul x := BimoduleOfRight.ext (zero_smul Aᵐᵒᵖ x.toMod)

private instance instModuleBase [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] : Module k (BimoduleOfRight k A M) where
  smul c x := ⟨(algebraMap k Aᵐᵒᵖ c) • x.toMod⟩
  one_smul x := BimoduleOfRight.ext (by
    change (algebraMap k Aᵐᵒᵖ 1) • x.toMod = x.toMod; rw [map_one, one_smul])
  mul_smul c₁ c₂ x := BimoduleOfRight.ext (by
    change (algebraMap k Aᵐᵒᵖ (c₁ * c₂)) • x.toMod =
      (algebraMap k Aᵐᵒᵖ c₁) • (algebraMap k Aᵐᵒᵖ c₂) • x.toMod
    rw [map_mul, mul_smul])
  smul_zero c := BimoduleOfRight.ext (smul_zero (algebraMap k Aᵐᵒᵖ c))
  smul_add c x y := BimoduleOfRight.ext (smul_add (algebraMap k Aᵐᵒᵖ c) x.toMod y.toMod)
  add_smul c₁ c₂ x := BimoduleOfRight.ext (by
    change (algebraMap k Aᵐᵒᵖ (c₁ + c₂)) • x.toMod =
      (algebraMap k Aᵐᵒᵖ c₁) • x.toMod + (algebraMap k Aᵐᵒᵖ c₂) • x.toMod
    rw [map_add, add_smul])
  zero_smul x := BimoduleOfRight.ext (by
    change (algebraMap k Aᵐᵒᵖ 0) • x.toMod = 0; rw [map_zero, zero_smul])

private instance instSMulCommClass [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] : SMulCommClass k Aᵐᵒᵖ (BimoduleOfRight k A M) where
  smul_comm c a x := BimoduleOfRight.ext (by
    change (algebraMap k Aᵐᵒᵖ c) • a • x.toMod = a • (algebraMap k Aᵐᵒᵖ c) • x.toMod
    rw [← mul_smul, ← mul_smul, _root_.Algebra.commutes])

private instance instIsScalarTower [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] : IsScalarTower k Aᵐᵒᵖ (BimoduleOfRight k A M) where
  smul_assoc c a x := BimoduleOfRight.ext (by
    change (c • a) • x.toMod = (algebraMap k Aᵐᵒᵖ c) • a • x.toMod
    rw [_root_.Algebra.smul_def, mul_smul])

private def rightLinearEquiv (k A M : Type u) [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    BimoduleOfRight k A M ≃ₗ[Aᵐᵒᵖ] M :=
  ⟨⟨⟨toMod, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instModuleFinite [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M] :
    Module.Finite Aᵐᵒᵖ (BimoduleOfRight k A M) :=
  Module.Finite.equiv (rightLinearEquiv k A M).symm

end BimoduleOfRight

/-- If a finite-dimensional `k`-algebra `A` admits a finitely generated right `A`-module `M` with
`PaperLib.Algebra.moduleDeloopingLevel k A M = ⊤`, then there exists a finite-dimensional
`k`-algebra `B` (namely the one-point extension `FormalTriangular k A M`) with
`PaperLib.Algebra.deloopingLevel k B = ⊤` (Gélinas, Adv. Math. **394** (2022), 108052,
Section 3). -/
theorem exists_finiteDimensional_deloopingLevel_eq_top
    {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
    (M : FGModuleCat.{u} Aᵐᵒᵖ) (hM : Algebra.moduleDeloopingLevel k A M = ⊤) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra k B) (_ : FiniteDimensional k B),
      Algebra.deloopingLevel k B = ⊤ := by
  let _ := FiniteDimensional.isNoetherianRing_op k A
  let M' := BimoduleOfRight k A M
  have hiso : _root_.FGModuleCat.of Aᵐᵒᵖ M' ≅ M :=
    (BimoduleOfRight.rightLinearEquiv k A M).toFGModuleCatIso
  have hM' : Algebra.moduleDeloopingLevel k A (_root_.FGModuleCat.of Aᵐᵒᵖ M') = ⊤ := by
    rw [Algebra.moduleDeloopingLevel_eq,
      FGModuleCat.deloopingLevel_eq_of_stableIso
        ((TauCeti.FGModuleCat.stableModuleFunctor A).mapIso hiso),
      ← Algebra.moduleDeloopingLevel_eq k A M]
    exact hM
  refine ⟨_root_.FormalTriangular k A M', inferInstance, inferInstance, inferInstance, ?_⟩
  exact (FormalTriangular.deloopingLevel_eq_top_of_module k A M' hM').2

end Algebra

end PaperLib
