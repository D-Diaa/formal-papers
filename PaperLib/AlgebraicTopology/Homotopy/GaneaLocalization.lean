module

public import PaperLib.AlgebraicTopology.Homotopy.GaneaCofibrationInvariance
public import PaperLib.AlgebraicTopology.Homotopy.GaneaFibration
public import PaperLib.AlgebraicTopology.Homotopy.Localization

import PaperLib.AlgebraicTopology.Homotopy.GaneaCofibrationExamples

/-!
# Co-H-Spaces, Co-$H_0$-Spaces, Ganea Localization, Arithmetic Square Patching, and Mislin Genus

Foundations (under standard Lean axioms) connecting `p`-localization, rationalization,
homotopy-pullback arithmetic squares, and Mislin genus directly to the concrete Ganea cofibration
and fibration towers on canonical `[TopologicalSpace X]` carriers:

1. **Co-H-spaces and co-$H_0$-spaces**: `TauCeti.WedgeSum.projBool`, `TopologicalSpace.IsCoHSpace`,
   and `TopologicalSpace.IsCoHZeroSpace`, with `_def`/`_iff` API, pointed-contractibility
   criterion, pointed-homotopy-equivalence invariance, `[Nontrivial]` positive witness on `(ℝ, 0)`,
   and `[Nontrivial]` separation witness `¬ TopologicalSpace.IsCoHSpace Bool false`.
2. **Toomer localization monotonicity for Ganea cofibration and fibration towers**: under the
   Toomer equivalence `(G_n X)_(p) ≃_* G_n(X_(p))` (respectively `(E_n X)_(p) ≃_* E_n(X_(p))` and
   their rational analogues), stage-`n` Ganea retractions and sections descend along
   `ContinuousMap.IsLocalizationAt` and `ContinuousMap.IsRationalization`, yielding
   `indcocatENat Xp xp ≤ indcocatENat X x₀`, `indcocatENat X0 x0 ≤ indcocatENat X x₀`,
   `lsCatENat Xp xp ≤ lsCatENat X x₀`, and `lsCatENat X0 x0 ≤ lsCatENat X x₀`.
3. **Constructive arithmetic-square retraction and section patching**: forward localization of a
   Ganea retraction to compatible local and rational retractions, and constructive patching via
   `HomotopyPullback.liftOfHomotopicRel`,
   `ContinuousMap.HomotopicRel.exists_retraction_of_pointedHomotopyEquiv`, and
   `ContinuousMap.HomotopicRel.exists_section_of_pointedHomotopyEquiv` from compatible local
   retractions (respectively sections) to a genuine global Ganea retraction (respectively section).
4. **Mislin genus bounds and Zabrodsky stabilization**: `ENat` and `ℤ` Mislin genus bounds for
   `indcocatENat`/`indcocat`, stabilization equality
   `indcocatENat X x₀ = indcocatENat Y y₀` from `(X × S) ≃_* (Y × S)` with `indcocatENat S s₀ ≤ 2`,
   and closure of `indcocatENat ≤ 2` under indexed products.

## Main declarations

- `TauCeti.WedgeSum.projBool`, `TauCeti.WedgeSum.projBool_base`,
  `TauCeti.WedgeSum.projBool_incl_self`, `TauCeti.WedgeSum.projBool_incl_not`:
  boolean-indexed wedge-sum projections.
- `TopologicalSpace.IsCoHSpace`, `TopologicalSpace.isCoHSpace_def`,
  `TopologicalSpace.isCoHSpace_iff`, `TopologicalSpace.isCoHSpace_of_contractibleSpace`,
  `TauCeti.PointedHomotopyEquiv.isCoHSpace_iff`, `TopologicalSpace.IsCoHZeroSpace`,
  `TopologicalSpace.isCoHZeroSpace_def`, `TopologicalSpace.isCoHZeroSpace_iff`,
  `TauCeti.PointedHomotopyEquiv.isCoHZeroSpace_iff`, `TopologicalSpace.isCoHSpace_real`,
  `TopologicalSpace.isCoHZeroSpace_real`, `TopologicalSpace.not_isCoHSpace_bool`.
- `TauCeti.hasGaneaRetraction_of_isLocalizationAt`,
  `TauCeti.indcocatENat_le_of_isLocalizationAt`,
  `TauCeti.hasGaneaRetraction_of_isRationalization`,
  `TauCeti.indcocatENat_le_of_isRationalization`,
  `TauCeti.hasGaneaSection_of_isLocalizationAt`,
  `TauCeti.lsCatENat_le_of_isLocalizationAt`,
  `TauCeti.hasGaneaSection_of_isRationalization`,
  `TauCeti.lsCatENat_le_of_isRationalization`.
- `TauCeti.exists_compatible_local_retractions_of_hasGaneaRetraction`,
  `TauCeti.hasGaneaRetraction_of_arithmeticSquare`,
  `TauCeti.hasGaneaSection_of_arithmeticSquare`.
- `TauCeti.indcocatENat_mislinGenus_le_add`,
  `TauCeti.abs_indcocat_sub_le_of_mislinGenus`,
  `TauCeti.indcocatENat_eq_of_prod_pointedHomotopyEquiv`,
  `TauCeti.indcocat_eq_of_prod_pointedHomotopyEquiv`,
  `TauCeti.indcocatENat_pi_le_two`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval PaperLib
open scoped ContinuousMap

universe u v

/-! ### Private pointed-homotopy and wedge-sum helpers -/

private theorem homotopicRel_precomp_pt {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {w₀ : W} {x₀ : X} {f g : C(X, Y)} (e : C(W, X)) (he : e w₀ = x₀)
    (H : f.HomotopicRel g {x₀}) : (f.comp e).HomotopicRel (g.comp e) {w₀} :=
  (H.precomp e).mono fun _ hw ↦ by rw [mem_singleton_iff.mp hw]; exact he

private def wedgeMapBool {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(TauCeti.WedgeSum (fun _ : Bool ↦ x₀), TauCeti.WedgeSum (fun _ : Bool ↦ y₀)) :=
  TauCeti.WedgeSum.lift (fun b ↦ (TauCeti.WedgeSum.incl (fun _ : Bool ↦ y₀) b).comp f)
    (TauCeti.WedgeSum.base (fun _ : Bool ↦ y₀))
    fun b ↦ by rw [ContinuousMap.comp_apply, hf, TauCeti.WedgeSum.incl_apply_self]

private theorem wedgeMapBool_base {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    wedgeMapBool f hf (TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀)) =
      TauCeti.WedgeSum.base (fun _ : Bool ↦ y₀) :=
  TauCeti.WedgeSum.lift_base _ _ _

/-! ### 1. Co-H-Spaces and Co-$H_0$-Spaces -/

namespace TauCeti
namespace WedgeSum

/-- Projection of the binary wedge sum `X ∨ X` (indexed by `Bool`) onto the `b`-th summand,
collapsing the opposite summand `!b` to the basepoint `x₀`. -/
def projBool {X : Type u} [TopologicalSpace X] (x₀ : X) (b : Bool) :
    C(WedgeSum (fun _ : Bool ↦ x₀), X) :=
  lift (fun c ↦ if c = b then ContinuousMap.id X else ContinuousMap.const X x₀) x₀
    fun c ↦ by by_cases h : c = b <;> simp [h]

/-- Definitional formula for `TauCeti.WedgeSum.projBool`. -/
theorem projBool_def {X : Type u} [TopologicalSpace X] (x₀ : X) (b : Bool) :
    projBool x₀ b =
      lift (fun c ↦ if c = b then ContinuousMap.id X else ContinuousMap.const X x₀) x₀
        (fun c ↦ by by_cases h : c = b <;> simp [h]) := by
  rfl

/-- `projBool x₀ b` sends the wedge basepoint to `x₀`. -/
@[simp, grind =] theorem projBool_base {X : Type u} [TopologicalSpace X] (x₀ : X) (b : Bool) :
    projBool x₀ b (base (fun _ : Bool ↦ x₀)) = x₀ := by
  rw [projBool_def, lift_base]

/-- `projBool x₀ b` acts as the identity on the `b`-th summand. -/
@[simp, grind =] theorem projBool_incl_self {X : Type u} [TopologicalSpace X] (x₀ : X)
    (b : Bool) (x : X) :
    projBool x₀ b (incl (fun _ : Bool ↦ x₀) b x) = x := by
  rw [projBool_def, lift_incl]; simp

/-- `projBool x₀ b` collapses the opposite summand `!b` to `x₀`. -/
@[simp, grind =] theorem projBool_incl_not {X : Type u} [TopologicalSpace X] (x₀ : X)
    (b : Bool) (x : X) :
    projBool x₀ b (incl (fun _ : Bool ↦ x₀) (!b) x) = x₀ := by
  rw [projBool_def, lift_incl]; cases b <;> simp

/-- `projBool x₀ b` collapses any summand `c ≠ b` to `x₀`. -/
theorem projBool_incl_of_ne {X : Type u} [TopologicalSpace X] (x₀ : X)
    {b c : Bool} (h : c ≠ b) (x : X) :
    projBool x₀ b (incl (fun _ : Bool ↦ x₀) c x) = x₀ := by
  rw [projBool_def, lift_incl]; simp [h]

end WedgeSum
end TauCeti

private theorem projBool_comp_wedgeMapBool {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (b : Bool) :
    (TauCeti.WedgeSum.projBool y₀ b).comp (wedgeMapBool f hf) =
      f.comp (TauCeti.WedgeSum.projBool x₀ b) := by
  apply TauCeti.WedgeSum.hom_ext
  · rw [ContinuousMap.comp_apply, wedgeMapBool_base, TauCeti.WedgeSum.projBool_base,
      ContinuousMap.comp_apply, TauCeti.WedgeSum.projBool_base, hf]
  · intro c
    ext x
    change TauCeti.WedgeSum.projBool y₀ b (wedgeMapBool f hf (TauCeti.WedgeSum.incl _ c x)) =
      f (TauCeti.WedgeSum.projBool x₀ b (TauCeti.WedgeSum.incl _ c x))
    have hw : wedgeMapBool f hf (TauCeti.WedgeSum.incl (fun _ : Bool ↦ x₀) c x) =
        TauCeti.WedgeSum.incl (fun _ : Bool ↦ y₀) c (f x) := by
      rw [wedgeMapBool, TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply]
    rw [hw]
    by_cases hcb : c = b
    · subst hcb
      rw [TauCeti.WedgeSum.projBool_incl_self, TauCeti.WedgeSum.projBool_incl_self]
    · rw [TauCeti.WedgeSum.projBool_incl_of_ne y₀ hcb,
        TauCeti.WedgeSum.projBool_incl_of_ne x₀ hcb, hf]

namespace TopologicalSpace

/-- A pointed topological space `(X, x₀)` is a **co-H-space** if it admits a based comultiplication
`ψ : (X, x₀) → (X ∨ X, *)` whose composites with both wedge projections `projBool x₀ false` and
`projBool x₀ true` are pointed homotopic to `ContinuousMap.id X` relative to `{x₀}`. -/
def IsCoHSpace (X : Type u) [TopologicalSpace X] (x₀ : X) : Prop :=
  ∃ ψ : C(X, TauCeti.WedgeSum (fun _ : Bool ↦ x₀)),
    ψ x₀ = TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀) ∧
    ((TauCeti.WedgeSum.projBool x₀ false).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀} ∧
    ((TauCeti.WedgeSum.projBool x₀ true).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀}

/-- Definitional formula for `TopologicalSpace.IsCoHSpace`. -/
theorem isCoHSpace_def (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsCoHSpace X x₀ =
      (∃ ψ : C(X, TauCeti.WedgeSum (fun _ : Bool ↦ x₀)),
        ψ x₀ = TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀) ∧
        ((TauCeti.WedgeSum.projBool x₀ false).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀} ∧
        ((TauCeti.WedgeSum.projBool x₀ true).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀}) := by
  rfl

/-- Characterization of `TopologicalSpace.IsCoHSpace`. -/
@[grind =] theorem isCoHSpace_iff {X : Type u} [TopologicalSpace X] {x₀ : X} :
    IsCoHSpace X x₀ ↔
      ∃ ψ : C(X, TauCeti.WedgeSum (fun _ : Bool ↦ x₀)),
        ψ x₀ = TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀) ∧
        ((TauCeti.WedgeSum.projBool x₀ false).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀} ∧
        ((TauCeti.WedgeSum.projBool x₀ true).comp ψ).HomotopicRel (ContinuousMap.id X) {x₀} := by
  rfl

/-- Every pointed-contractible space (`id_X ≃_* const x₀` rel `{x₀}`) is a co-H-space via the
constant comultiplication at the wedge point. -/
theorem isCoHSpace_of_contractibleSpace {X : Type u} [TopologicalSpace X] {x₀ : X}
    (h : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀}) :
    IsCoHSpace X x₀ := by
  refine ⟨ContinuousMap.const X (TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀)), rfl, ?_, ?_⟩
  · have hcomp : (TauCeti.WedgeSum.projBool x₀ false).comp
        (ContinuousMap.const X (TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀))) =
        ContinuousMap.const X x₀ :=
      ContinuousMap.ext fun _ ↦ TauCeti.WedgeSum.projBool_base x₀ false
    rw [hcomp]
    exact h.symm
  · have hcomp : (TauCeti.WedgeSum.projBool x₀ true).comp
        (ContinuousMap.const X (TauCeti.WedgeSum.base (fun _ : Bool ↦ x₀))) =
        ContinuousMap.const X x₀ :=
      ContinuousMap.ext fun _ ↦ TauCeti.WedgeSum.projBool_base x₀ true
    rw [hcomp]
    exact h.symm

/-- A pointed topological space `(X, x₀)` is a **co-$H_0$-space** if it admits a rationalization
`e : (X, x₀) → (X₀, x')` whose target `(X₀, x')` is a co-H-space. -/
def IsCoHZeroSpace (X : Type u) [TopologicalSpace X] (x₀ : X) : Prop :=
  ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
    ContinuousMap.IsRationalization x₀ x' e ∧ IsCoHSpace X₀ x'

/-- Definitional formula for `TopologicalSpace.IsCoHZeroSpace`. -/
theorem isCoHZeroSpace_def (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsCoHZeroSpace X x₀ =
      ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
        ContinuousMap.IsRationalization x₀ x' e ∧ IsCoHSpace X₀ x' := by
  rfl

/-- Characterization of `TopologicalSpace.IsCoHZeroSpace`. -/
@[grind =] theorem isCoHZeroSpace_iff {X : Type u} [TopologicalSpace X] {x₀ : X} :
    IsCoHZeroSpace X x₀ ↔
      ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
        ContinuousMap.IsRationalization x₀ x' e ∧ IsCoHSpace X₀ x' := by
  rfl

end TopologicalSpace

private theorem isCoHSpace_of_pointedHomotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) (hX : TopologicalSpace.IsCoHSpace X x₀) :
    TopologicalSpace.IsCoHSpace Y y₀ := by
  obtain ⟨ψ, hψ_bp, hψ_f, hψ_t⟩ := hX
  let ψ' : C(Y, TauCeti.WedgeSum (fun _ : Bool ↦ y₀)) :=
    (wedgeMapBool e.toFun e.map_basepoint_toFun).comp (ψ.comp e.invFun)
  refine ⟨ψ', ?_, ?_, ?_⟩
  · change wedgeMapBool e.toFun e.map_basepoint_toFun (ψ (e.invFun y₀)) = _
    rw [e.map_basepoint_invFun, hψ_bp, wedgeMapBool_base]
  · have hcomp : (TauCeti.WedgeSum.projBool y₀ false).comp ψ' =
        e.toFun.comp (((TauCeti.WedgeSum.projBool x₀ false).comp ψ).comp e.invFun) := by
      dsimp only [ψ']
      rw [← ContinuousMap.comp_assoc, projBool_comp_wedgeMapBool, ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc]
    rw [hcomp]
    have hmid :
        (e.toFun.comp (((TauCeti.WedgeSum.projBool x₀ false).comp ψ).comp e.invFun)).HomotopicRel
          (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) {y₀} :=
      (homotopicRel_precomp_pt e.invFun e.map_basepoint_invFun hψ_f).comp_continuousMap e.toFun
    rw [ContinuousMap.id_comp] at hmid
    exact hmid.trans e.right_inv
  · have hcomp : (TauCeti.WedgeSum.projBool y₀ true).comp ψ' =
        e.toFun.comp (((TauCeti.WedgeSum.projBool x₀ true).comp ψ).comp e.invFun) := by
      dsimp only [ψ']
      rw [← ContinuousMap.comp_assoc, projBool_comp_wedgeMapBool, ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc]
    rw [hcomp]
    have hmid :
        (e.toFun.comp (((TauCeti.WedgeSum.projBool x₀ true).comp ψ).comp e.invFun)).HomotopicRel
          (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) {y₀} :=
      (homotopicRel_precomp_pt e.invFun e.map_basepoint_invFun hψ_t).comp_continuousMap e.toFun
    rw [ContinuousMap.id_comp] at hmid
    exact hmid.trans e.right_inv

/-- Pointed homotopy equivalences preserve and reflect `TopologicalSpace.IsCoHSpace`. -/
theorem TauCeti.PointedHomotopyEquiv.isCoHSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsCoHSpace X x₀ ↔ TopologicalSpace.IsCoHSpace Y y₀ :=
  ⟨isCoHSpace_of_pointedHomotopyEquiv e, isCoHSpace_of_pointedHomotopyEquiv e.symm⟩

/-- Pointed homotopy equivalences preserve and reflect `TopologicalSpace.IsCoHZeroSpace`. -/
theorem TauCeti.PointedHomotopyEquiv.isCoHZeroSpace_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsCoHZeroSpace X x₀ ↔ TopologicalSpace.IsCoHZeroSpace Y y₀ := by
  constructor
  · rintro ⟨X₀, _, x', f, hf, hco⟩
    exact ⟨X₀, inferInstance, x', f.comp e.symm.toFun, hf.comp_pointedHomotopyEquiv e.symm, hco⟩
  · rintro ⟨Y₀, _, y', f, hf, hco⟩
    exact ⟨Y₀, inferInstance, y', f.comp e.toFun, hf.comp_pointedHomotopyEquiv e, hco⟩

namespace TopologicalSpace

/-- `[Nontrivial]` positive witness: `(ℝ, 0)` is a co-H-space. -/
theorem isCoHSpace_real : IsCoHSpace ℝ (0 : ℝ) :=
  isCoHSpace_of_contractibleSpace
    ((PaperLib.indcocatENat_eq_zero_iff ℝ (0 : ℝ)).1 PaperLib.indcocatENat_real)

/-- `[Nontrivial]` positive witness: `(ℝ, 0)` is a co-$H_0$-space. -/
theorem isCoHZeroSpace_real : IsCoHZeroSpace ℝ (0 : ℝ) :=
  ⟨ℝ, inferInstance, 0, ContinuousMap.id ℝ, ContinuousMap.isRationalization_id_real,
    isCoHSpace_real⟩

/-- `[Nontrivial]` separation witness: discrete `(Bool, false)` is not a co-H-space, since a path
in discrete `Bool` is constant, forcing both `projBool false (ψ true) = true` and
`projBool true (ψ true) = true`, which is impossible in `Bool ∨ Bool`. -/
theorem not_isCoHSpace_bool : ¬ IsCoHSpace Bool false := by
  rintro ⟨ψ, _, hf, ht⟩
  obtain ⟨Hf⟩ := hf
  obtain ⟨Ht⟩ := ht
  have hpf : TauCeti.WedgeSum.projBool false false (ψ true) = true := by
    have hconst : Hf (0, true) = Hf (1, true) :=
      (Hf.continuous.comp (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
    rw [Hf.apply_zero true, Hf.apply_one true, ContinuousMap.comp_apply,
      ContinuousMap.id_apply] at hconst
    exact hconst
  have hpt : TauCeti.WedgeSum.projBool false true (ψ true) = true := by
    have hconst : Ht (0, true) = Ht (1, true) :=
      (Ht.continuous.comp (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
    rw [Ht.apply_zero true, Ht.apply_one true, ContinuousMap.comp_apply,
      ContinuousMap.id_apply] at hconst
    exact hconst
  induction h : ψ true using TauCeti.WedgeSum.ind with
  | base =>
    rw [h, TauCeti.WedgeSum.projBool_base] at hpf
    exact Bool.false_ne_true hpf
  | incl c b =>
    cases c with
    | false =>
      rw [h, TauCeti.WedgeSum.projBool_incl_of_ne false (by decide : false ≠ true)] at hpt
      exact Bool.false_ne_true hpt
    | true =>
      rw [h, TauCeti.WedgeSum.projBool_incl_of_ne false (by decide : true ≠ false)] at hpf
      exact Bool.false_ne_true hpf

end TopologicalSpace

/-! ### 2. Toomer Localization Consequences for Ganea Cofibration and Fibration Towers -/

namespace TauCeti

section ToomerCofibration
variable {X Xp GnXp : Type u} [TopologicalSpace X] [TopologicalSpace Xp] [TopologicalSpace GnXp]
  {x₀ : X} {xp : Xp} {gnxp : GnXp}

/-- **Toomer localization descent for stage-`n` Ganea retractions (`p`-localization):** given
`p`-localizations `e : X → Xp` and `eG : G_n X → GnXp`, an induced map `qn_p : Xp → GnXp`
representing `(q_n)_(p)`, and a pointed homotopy equivalence `lp : GnXp ≃_* G_n Xp` commuting with
`q_n(Xp)`, any stage-`n` Ganea retraction on `X` induces a compatible `p`-localized retraction on
`GnXp` and a stage-`n` Ganea retraction on `Xp`. -/
theorem hasGaneaRetraction_of_isLocalizationAt {p n : ℕ}
    {e : C(X, Xp)} {eG : C(ganeaSpace X x₀ n, GnXp)} {qn_p : C(Xp, GnXp)}
    (he : e.IsLocalizationAt p x₀ xp)
    (heG : eG.IsLocalizationAt p (ganeaBasepoint X x₀ n) gnxp)
    (hqn_bp : qn_p xp = gnxp)
    (hqn_comm : (qn_p.comp e).HomotopicRel (eG.comp (ganeaMap X x₀ n)) {x₀})
    (lp : PointedHomotopyEquiv GnXp gnxp (ganeaSpace Xp xp n) (ganeaBasepoint Xp xp n))
    (hlp_comm : (lp.toFun.comp qn_p).HomotopicRel (ganeaMap Xp xp n) {xp})
    (hX : HasGaneaRetraction X x₀ n) :
    HasGaneaRetraction Xp xp n ∧
      ∃ r_p : C(GnXp, Xp), r_p gnxp = xp ∧ (r_p.comp qn_p).HomotopicRel (.id Xp) {xp} := by
  obtain ⟨r, hr⟩ := hX
  obtain ⟨r_p, hrp_bp, hrp_comm⟩ := heG.exists_inducedMap he r.1 r.2
  have hcomp_id : (r_p.comp qn_p).HomotopicRel (.id Xp) {xp} := by
    have h1 : ((r_p.comp qn_p).comp e).HomotopicRel (e.comp (.id X)) {x₀} := by
      have ha : ((r_p.comp qn_p).comp e).HomotopicRel (r_p.comp (eG.comp (ganeaMap X x₀ n))) {x₀} :=
        hqn_comm.comp_continuousMap r_p
      have hb : (r_p.comp (eG.comp (ganeaMap X x₀ n))).HomotopicRel
          ((e.comp r.1).comp (ganeaMap X x₀ n)) {x₀} :=
        homotopicRel_precomp_pt (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) hrp_comm
      have hc : (e.comp (r.1.comp (ganeaMap X x₀ n))).HomotopicRel (e.comp (.id X)) {x₀} :=
        hr.comp_continuousMap e
      exact ha.trans (hb.trans hc)
    exact he.inducedMap_id (by rw [ContinuousMap.comp_apply, hqn_bp, hrp_bp]) h1
  refine ⟨⟨⟨r_p.comp lp.invFun, by
      rw [ContinuousMap.comp_apply, lp.map_basepoint_invFun, hrp_bp]⟩, ?_⟩,
    ⟨r_p, hrp_bp, hcomp_id⟩⟩
  rw [isGaneaRetraction_iff]
  have hstep1 : ((r_p.comp lp.invFun).comp (ganeaMap Xp xp n)).HomotopicRel
      ((r_p.comp lp.invFun).comp (lp.toFun.comp qn_p)) {xp} :=
    hlp_comm.symm.comp_continuousMap (r_p.comp lp.invFun)
  have hstep2 : ((r_p.comp lp.invFun).comp (lp.toFun.comp qn_p)).HomotopicRel
      (r_p.comp ((ContinuousMap.id GnXp).comp qn_p)) {xp} := by
    change (r_p.comp ((lp.invFun.comp lp.toFun).comp qn_p)).HomotopicRel
      (r_p.comp ((ContinuousMap.id GnXp).comp qn_p)) {xp}
    exact (homotopicRel_precomp_pt qn_p hqn_bp lp.left_inv).comp_continuousMap r_p
  rw [ContinuousMap.id_comp] at hstep2
  exact hstep1.trans (hstep2.trans hcomp_id)

/-- **Toomer inequality for `indcocatENat` under `p`-localization:** if the Toomer equivalence
`(G_n X)_(p) ≃_* G_n(X_(p))` holds at every stage `n : ℕ`, then
`indcocatENat Xp xp ≤ indcocatENat X x₀`. -/
theorem indcocatENat_le_of_isLocalizationAt {p : ℕ} {e : C(X, Xp)}
    (he : e.IsLocalizationAt p x₀ xp)
    (htoomer : ∀ n : ℕ,
      ∃ (GnXp : Type u) (_ : TopologicalSpace GnXp) (gnxp : GnXp)
        (eG : C(ganeaSpace X x₀ n, GnXp)) (qn_p : C(Xp, GnXp))
        (lp : PointedHomotopyEquiv GnXp gnxp (ganeaSpace Xp xp n) (ganeaBasepoint Xp xp n)),
        eG.IsLocalizationAt p (ganeaBasepoint X x₀ n) gnxp ∧
        qn_p xp = gnxp ∧
        (qn_p.comp e).HomotopicRel (eG.comp (ganeaMap X x₀ n)) {x₀} ∧
        (lp.toFun.comp qn_p).HomotopicRel (ganeaMap Xp xp n) {xp}) :
    indcocatENat Xp xp ≤ indcocatENat X x₀ := by
  rw [indcocatENat_def, indcocatENat_def]
  refine le_iInf fun n ↦ le_iInf fun hX ↦ ?_
  obtain ⟨GnXp, _, gnxp, eG, qn_p, lp, heG, hqn_bp, hqn_comm, hlp_comm⟩ := htoomer n
  exact iInf₂_le n
    (hasGaneaRetraction_of_isLocalizationAt he heG hqn_bp hqn_comm lp hlp_comm hX).1

/-- **Toomer rationalization descent for stage-`n` Ganea retractions:** rational analogue of
`hasGaneaRetraction_of_isLocalizationAt`. -/
theorem hasGaneaRetraction_of_isRationalization {n : ℕ}
    {e : C(X, Xp)} {eG : C(ganeaSpace X x₀ n, GnXp)} {qn_0 : C(Xp, GnXp)}
    (he : e.IsRationalization x₀ xp)
    (heG : eG.IsRationalization (ganeaBasepoint X x₀ n) gnxp)
    (hqn_bp : qn_0 xp = gnxp)
    (hqn_comm : (qn_0.comp e).HomotopicRel (eG.comp (ganeaMap X x₀ n)) {x₀})
    (l0 : PointedHomotopyEquiv GnXp gnxp (ganeaSpace Xp xp n) (ganeaBasepoint Xp xp n))
    (hl0_comm : (l0.toFun.comp qn_0).HomotopicRel (ganeaMap Xp xp n) {xp})
    (hX : HasGaneaRetraction X x₀ n) :
    HasGaneaRetraction Xp xp n ∧
      ∃ r_0 : C(GnXp, Xp), r_0 gnxp = xp ∧ (r_0.comp qn_0).HomotopicRel (.id Xp) {xp} := by
  obtain ⟨r, hr⟩ := hX
  obtain ⟨r_0, hr0_bp, hr0_comm⟩ := heG.exists_inducedMap he r.1 r.2
  have hcomp_id : (r_0.comp qn_0).HomotopicRel (.id Xp) {xp} := by
    have h1 : ((r_0.comp qn_0).comp e).HomotopicRel (e.comp (.id X)) {x₀} := by
      have ha : ((r_0.comp qn_0).comp e).HomotopicRel (r_0.comp (eG.comp (ganeaMap X x₀ n))) {x₀} :=
        hqn_comm.comp_continuousMap r_0
      have hb : (r_0.comp (eG.comp (ganeaMap X x₀ n))).HomotopicRel
          ((e.comp r.1).comp (ganeaMap X x₀ n)) {x₀} :=
        homotopicRel_precomp_pt (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) hr0_comm
      have hc : (e.comp (r.1.comp (ganeaMap X x₀ n))).HomotopicRel (e.comp (.id X)) {x₀} :=
        hr.comp_continuousMap e
      exact ha.trans (hb.trans hc)
    exact he.inducedMap_id (by rw [ContinuousMap.comp_apply, hqn_bp, hr0_bp]) h1
  refine ⟨⟨⟨r_0.comp l0.invFun, by
      rw [ContinuousMap.comp_apply, l0.map_basepoint_invFun, hr0_bp]⟩, ?_⟩,
    ⟨r_0, hr0_bp, hcomp_id⟩⟩
  rw [isGaneaRetraction_iff]
  have hstep1 : ((r_0.comp l0.invFun).comp (ganeaMap Xp xp n)).HomotopicRel
      ((r_0.comp l0.invFun).comp (l0.toFun.comp qn_0)) {xp} :=
    hl0_comm.symm.comp_continuousMap (r_0.comp l0.invFun)
  have hstep2 : ((r_0.comp l0.invFun).comp (l0.toFun.comp qn_0)).HomotopicRel
      (r_0.comp ((ContinuousMap.id GnXp).comp qn_0)) {xp} := by
    change (r_0.comp ((l0.invFun.comp l0.toFun).comp qn_0)).HomotopicRel
      (r_0.comp ((ContinuousMap.id GnXp).comp qn_0)) {xp}
    exact (homotopicRel_precomp_pt qn_0 hqn_bp l0.left_inv).comp_continuousMap r_0
  rw [ContinuousMap.id_comp] at hstep2
  exact hstep1.trans (hstep2.trans hcomp_id)

/-- **Toomer inequality for `indcocatENat` under rationalization:** if the rational Toomer
equivalence `(G_n X)_(0) ≃_* G_n(X_(0))` holds at every stage `n : ℕ`, then
`indcocatENat X0 x0 ≤ indcocatENat X x₀`. -/
theorem indcocatENat_le_of_isRationalization {e : C(X, Xp)}
    (he : e.IsRationalization x₀ xp)
    (htoomer : ∀ n : ℕ,
      ∃ (GnX0 : Type u) (_ : TopologicalSpace GnX0) (gnx0 : GnX0)
        (eG : C(ganeaSpace X x₀ n, GnX0)) (qn_0 : C(Xp, GnX0))
        (l0 : PointedHomotopyEquiv GnX0 gnx0 (ganeaSpace Xp xp n) (ganeaBasepoint Xp xp n)),
        eG.IsRationalization (ganeaBasepoint X x₀ n) gnx0 ∧
        qn_0 xp = gnx0 ∧
        (qn_0.comp e).HomotopicRel (eG.comp (ganeaMap X x₀ n)) {x₀} ∧
        (l0.toFun.comp qn_0).HomotopicRel (ganeaMap Xp xp n) {xp}) :
    indcocatENat Xp xp ≤ indcocatENat X x₀ := by
  rw [indcocatENat_def, indcocatENat_def]
  refine le_iInf fun n ↦ le_iInf fun hX ↦ ?_
  obtain ⟨GnX0, _, gnx0, eG, qn_0, l0, heG, hqn_bp, hqn_comm, hl0_comm⟩ := htoomer n
  exact iInf₂_le n
    (hasGaneaRetraction_of_isRationalization he heG hqn_bp hqn_comm l0 hl0_comm hX).1

end ToomerCofibration

section ToomerFibration
variable {X Xp EnXp : Type u} [TopologicalSpace X] [TopologicalSpace Xp] [TopologicalSpace EnXp]
  {x₀ : X} {xp : Xp} {enxp : EnXp}

/-- **Localization descent for stage-`n` Ganea fibration sections (`p`-localization):** given
`p`-localizations `e : X → Xp` and `eE : E_n X → EnXp`, an induced projection `pn_p : EnXp → Xp`
representing `(p_n)_(p)`, and a pointed homotopy equivalence `lp : E_n Xp ≃_* EnXp` over `Xp`, any
stage-`n` Ganea section on `X` induces a compatible `p`-localized section of `pn_p` and a stage-`n`
Ganea section on `Xp`. -/
theorem hasGaneaSection_of_isLocalizationAt {p n : ℕ}
    {e : C(X, Xp)} {eE : C(ganeaFibTotal X x₀ n, EnXp)} {pn_p : C(EnXp, Xp)}
    (he : e.IsLocalizationAt p x₀ xp)
    (heE : eE.IsLocalizationAt p (ganeaFibBasepoint X x₀ n) enxp)
    (hpn_bp : pn_p enxp = xp)
    (hpn_comm : (pn_p.comp eE).HomotopicRel (e.comp (ganeaFibProj X x₀ n))
      {ganeaFibBasepoint X x₀ n})
    (lp : PointedHomotopyEquiv (ganeaFibTotal Xp xp n) (ganeaFibBasepoint Xp xp n) EnXp enxp)
    (hlp_comm : (pn_p.comp lp.toFun).HomotopicRel (ganeaFibProj Xp xp n)
      {ganeaFibBasepoint Xp xp n})
    (hX : HasGaneaSection X x₀ n) :
    HasGaneaSection Xp xp n ∧
      ∃ s_p : C(Xp, EnXp), s_p xp = enxp ∧ (pn_p.comp s_p).HomotopicRel (.id Xp) {xp} := by
  obtain ⟨s, hs⟩ := hX
  rw [isGaneaSection_iff] at hs
  obtain ⟨s_p, hsp_bp, hsp_comm⟩ := he.exists_inducedMap heE s.1 s.2
  have hcomp_id : (pn_p.comp s_p).HomotopicRel (.id Xp) {xp} := by
    have h1 : ((pn_p.comp s_p).comp e).HomotopicRel (e.comp (.id X)) {x₀} := by
      have ha : ((pn_p.comp s_p).comp e).HomotopicRel (pn_p.comp (eE.comp s.1)) {x₀} :=
        hsp_comm.comp_continuousMap pn_p
      have hb : (pn_p.comp (eE.comp s.1)).HomotopicRel
          ((e.comp (ganeaFibProj X x₀ n)).comp s.1) {x₀} :=
        homotopicRel_precomp_pt s.1 s.2 hpn_comm
      have hc : (e.comp ((ganeaFibProj X x₀ n).comp s.1)).HomotopicRel (e.comp (.id X)) {x₀} :=
        hs.comp_continuousMap e
      exact ha.trans (hb.trans hc)
    exact he.inducedMap_id (by rw [ContinuousMap.comp_apply, hsp_bp, hpn_bp]) h1
  refine ⟨⟨⟨lp.invFun.comp s_p, by
      rw [ContinuousMap.comp_apply, hsp_bp, lp.map_basepoint_invFun]⟩, ?_⟩,
    ⟨s_p, hsp_bp, hcomp_id⟩⟩
  rw [isGaneaSection_iff]
  have hstep1 : ((ganeaFibProj Xp xp n).comp (lp.invFun.comp s_p)).HomotopicRel
      ((pn_p.comp lp.toFun).comp (lp.invFun.comp s_p)) {xp} :=
    homotopicRel_precomp_pt (lp.invFun.comp s_p)
      (by rw [ContinuousMap.comp_apply, hsp_bp, lp.map_basepoint_invFun]) hlp_comm.symm
  have hstep2 : ((pn_p.comp lp.toFun).comp (lp.invFun.comp s_p)).HomotopicRel
      (pn_p.comp ((ContinuousMap.id EnXp).comp s_p)) {xp} := by
    change (pn_p.comp ((lp.toFun.comp lp.invFun).comp s_p)).HomotopicRel
      (pn_p.comp ((ContinuousMap.id EnXp).comp s_p)) {xp}
    exact (homotopicRel_precomp_pt s_p hsp_bp lp.right_inv).comp_continuousMap pn_p
  rw [ContinuousMap.id_comp] at hstep2
  exact hstep1.trans (hstep2.trans hcomp_id)

/-- **Localization inequality for `lsCatENat` under `p`-localization:** if the dual Toomer
equivalence `E_n(X_(p)) ≃_* (E_n X)_(p)` holds at every stage `n : ℕ`, then
`lsCatENat Xp xp ≤ lsCatENat X x₀`. -/
theorem lsCatENat_le_of_isLocalizationAt {p : ℕ} {e : C(X, Xp)}
    (he : e.IsLocalizationAt p x₀ xp)
    (htoomer : ∀ n : ℕ,
      ∃ (EnXp : Type u) (_ : TopologicalSpace EnXp) (enxp : EnXp)
        (eE : C(ganeaFibTotal X x₀ n, EnXp)) (pn_p : C(EnXp, Xp))
        (lp : PointedHomotopyEquiv (ganeaFibTotal Xp xp n) (ganeaFibBasepoint Xp xp n) EnXp enxp),
        eE.IsLocalizationAt p (ganeaFibBasepoint X x₀ n) enxp ∧
        pn_p enxp = xp ∧
        (pn_p.comp eE).HomotopicRel (e.comp (ganeaFibProj X x₀ n)) {ganeaFibBasepoint X x₀ n} ∧
        (pn_p.comp lp.toFun).HomotopicRel (ganeaFibProj Xp xp n) {ganeaFibBasepoint Xp xp n}) :
    lsCatENat Xp xp ≤ lsCatENat X x₀ := by
  rw [lsCatENat_def, lsCatENat_def]
  refine le_iInf fun n ↦ le_iInf fun hX ↦ ?_
  obtain ⟨EnXp, _, enxp, eE, pn_p, lp, heE, hpn_bp, hpn_comm, hlp_comm⟩ := htoomer n
  exact iInf₂_le n
    (hasGaneaSection_of_isLocalizationAt he heE hpn_bp hpn_comm lp hlp_comm hX).1

/-- **Toomer rationalization descent for stage-`n` Ganea fibration sections:** rational analogue
of `hasGaneaSection_of_isLocalizationAt`. -/
theorem hasGaneaSection_of_isRationalization {n : ℕ}
    {e : C(X, Xp)} {eE : C(ganeaFibTotal X x₀ n, EnXp)} {pn_0 : C(EnXp, Xp)}
    (he : e.IsRationalization x₀ xp)
    (heE : eE.IsRationalization (ganeaFibBasepoint X x₀ n) enxp)
    (hpn_bp : pn_0 enxp = xp)
    (hpn_comm : (pn_0.comp eE).HomotopicRel (e.comp (ganeaFibProj X x₀ n))
      {ganeaFibBasepoint X x₀ n})
    (l0 : PointedHomotopyEquiv (ganeaFibTotal Xp xp n) (ganeaFibBasepoint Xp xp n) EnXp enxp)
    (hl0_comm : (pn_0.comp l0.toFun).HomotopicRel (ganeaFibProj Xp xp n)
      {ganeaFibBasepoint Xp xp n})
    (hX : HasGaneaSection X x₀ n) :
    HasGaneaSection Xp xp n ∧
      ∃ s_0 : C(Xp, EnXp), s_0 xp = enxp ∧ (pn_0.comp s_0).HomotopicRel (.id Xp) {xp} := by
  obtain ⟨s, hs⟩ := hX
  rw [isGaneaSection_iff] at hs
  obtain ⟨s_0, hs0_bp, hs0_comm⟩ := he.exists_inducedMap heE s.1 s.2
  have hcomp_id : (pn_0.comp s_0).HomotopicRel (.id Xp) {xp} := by
    have h1 : ((pn_0.comp s_0).comp e).HomotopicRel (e.comp (.id X)) {x₀} := by
      have ha : ((pn_0.comp s_0).comp e).HomotopicRel (pn_0.comp (eE.comp s.1)) {x₀} :=
        hs0_comm.comp_continuousMap pn_0
      have hb : (pn_0.comp (eE.comp s.1)).HomotopicRel
          ((e.comp (ganeaFibProj X x₀ n)).comp s.1) {x₀} :=
        homotopicRel_precomp_pt s.1 s.2 hpn_comm
      have hc : (e.comp ((ganeaFibProj X x₀ n).comp s.1)).HomotopicRel (e.comp (.id X)) {x₀} :=
        hs.comp_continuousMap e
      exact ha.trans (hb.trans hc)
    exact he.inducedMap_id (by rw [ContinuousMap.comp_apply, hs0_bp, hpn_bp]) h1
  refine ⟨⟨⟨l0.invFun.comp s_0, by
      rw [ContinuousMap.comp_apply, hs0_bp, l0.map_basepoint_invFun]⟩, ?_⟩,
    ⟨s_0, hs0_bp, hcomp_id⟩⟩
  rw [isGaneaSection_iff]
  have hstep1 : ((ganeaFibProj Xp xp n).comp (l0.invFun.comp s_0)).HomotopicRel
      ((pn_0.comp l0.toFun).comp (l0.invFun.comp s_0)) {xp} :=
    homotopicRel_precomp_pt (l0.invFun.comp s_0)
      (by rw [ContinuousMap.comp_apply, hs0_bp, l0.map_basepoint_invFun]) hl0_comm.symm
  have hstep2 : ((pn_0.comp l0.toFun).comp (l0.invFun.comp s_0)).HomotopicRel
      (pn_0.comp ((ContinuousMap.id EnXp).comp s_0)) {xp} := by
    change (pn_0.comp ((l0.toFun.comp l0.invFun).comp s_0)).HomotopicRel
      (pn_0.comp ((ContinuousMap.id EnXp).comp s_0)) {xp}
    exact (homotopicRel_precomp_pt s_0 hs0_bp l0.right_inv).comp_continuousMap pn_0
  rw [ContinuousMap.id_comp] at hstep2
  exact hstep1.trans (hstep2.trans hcomp_id)

/-- **Toomer inequality for `lsCatENat` under rationalization:** if the rational dual Toomer
equivalence `E_n(X_(0)) ≃_* (E_n X)_(0)` holds at every stage `n : ℕ`, then
`lsCatENat X0 x0 ≤ lsCatENat X x₀`. -/
theorem lsCatENat_le_of_isRationalization {e : C(X, Xp)}
    (he : e.IsRationalization x₀ xp)
    (htoomer : ∀ n : ℕ,
      ∃ (EnX0 : Type u) (_ : TopologicalSpace EnX0) (enx0 : EnX0)
        (eE : C(ganeaFibTotal X x₀ n, EnX0)) (pn_0 : C(EnX0, Xp))
        (l0 : PointedHomotopyEquiv (ganeaFibTotal Xp xp n) (ganeaFibBasepoint Xp xp n) EnX0 enx0),
        eE.IsRationalization (ganeaFibBasepoint X x₀ n) enx0 ∧
        pn_0 enx0 = xp ∧
        (pn_0.comp eE).HomotopicRel (e.comp (ganeaFibProj X x₀ n)) {ganeaFibBasepoint X x₀ n} ∧
        (pn_0.comp l0.toFun).HomotopicRel (ganeaFibProj Xp xp n) {ganeaFibBasepoint Xp xp n}) :
    lsCatENat Xp xp ≤ lsCatENat X x₀ := by
  rw [lsCatENat_def, lsCatENat_def]
  refine le_iInf fun n ↦ le_iInf fun hX ↦ ?_
  obtain ⟨EnX0, _, enx0, eE, pn_0, l0, heE, hpn_bp, hpn_comm, hl0_comm⟩ := htoomer n
  exact iInf₂_le n
    (hasGaneaSection_of_isRationalization he heE hpn_bp hpn_comm l0 hl0_comm hX).1

end ToomerFibration

/-! ### 3. Constructive Arithmetic-Square Retraction and Section Patching -/

section ArithmeticSquarePatching

/-- **Forward direction of arithmetic-square retraction compatibility:** given a stage-`n` Ganea
retraction on `(X, x₀)`, `p`-localizations of `X` and `G_n X` for every prime `p`, rationalizations
of `X` and `G_n X`, and rationalization maps from the `p`-localizations to the rationalizations,
the induced local retractions `r_p` of `(q_n)_(p)` and `r_0` of `(q_n)_(0)` all agree after
rationalization up to pointed homotopy. -/
theorem exists_compatible_local_retractions_of_hasGaneaRetraction
    {X X0 GnX0 : Type u} [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace GnX0]
    {x₀ : X} {x0 : X0} {gnx0 : GnX0} {n : ℕ}
    {Xp GnXp : Nat.Primes → Type u}
    [∀ p, TopologicalSpace (Xp p)] [∀ p, TopologicalSpace (GnXp p)]
    {xp : ∀ p, Xp p} {gnxp : ∀ p, GnXp p}
    {e0 : C(X, X0)} {eG0 : C(ganeaSpace X x₀ n, GnX0)} {qn0 : C(X0, GnX0)}
    {ep : ∀ p, C(X, Xp p)} {eGp : ∀ p, C(ganeaSpace X x₀ n, GnXp p)}
    {qnp : ∀ p, C(Xp p, GnXp p)}
    {ratX : ∀ p, C(Xp p, X0)} {ratG : ∀ p, C(GnXp p, GnX0)}
    (he0 : e0.IsRationalization x₀ x0)
    (heG0 : eG0.IsRationalization (ganeaBasepoint X x₀ n) gnx0)
    (hqn0_bp : qn0 x0 = gnx0)
    (hqn0_comm : (qn0.comp e0).HomotopicRel (eG0.comp (ganeaMap X x₀ n)) {x₀})
    (hep : ∀ p, (ep p).IsLocalizationAt p.1 x₀ (xp p))
    (heGp : ∀ p, (eGp p).IsLocalizationAt p.1 (ganeaBasepoint X x₀ n) (gnxp p))
    (hqnp_bp : ∀ p, qnp p (xp p) = gnxp p)
    (hqnp_comm : ∀ p, ((qnp p).comp (ep p)).HomotopicRel ((eGp p).comp (ganeaMap X x₀ n)) {x₀})
    (hratX_bp : ∀ p, ratX p (xp p) = x0)
    (hratX_comm : ∀ p, ((ratX p).comp (ep p)).HomotopicRel e0 {x₀})
    (hratG_bp : ∀ p, ratG p (gnxp p) = gnx0)
    (hratG_comm : ∀ p, ((ratG p).comp (eGp p)).HomotopicRel eG0 {ganeaBasepoint X x₀ n})
    (hX : HasGaneaRetraction X x₀ n) :
    ∃ (r0 : C(GnX0, X0)) (rp : ∀ p, C(GnXp p, Xp p)),
      r0 gnx0 = x0 ∧
      (r0.comp qn0).HomotopicRel (.id X0) {x0} ∧
      (∀ p, rp p (gnxp p) = xp p) ∧
      (∀ p, ((rp p).comp (qnp p)).HomotopicRel (.id (Xp p)) {xp p}) ∧
      ∀ p, ((ratX p).comp (rp p)).HomotopicRel (r0.comp (ratG p)) {gnxp p} := by
  obtain ⟨r, hr⟩ := hX
  obtain ⟨r0, hr0_bp, hr0_comm⟩ := heG0.exists_inducedMap he0 r.1 r.2
  have hloc : ∀ p, ∃ r_p : C(GnXp p, Xp p),
      r_p (gnxp p) = xp p ∧ (r_p.comp (eGp p)).HomotopicRel ((ep p).comp r.1)
        {ganeaBasepoint X x₀ n} :=
    fun p ↦ (heGp p).exists_inducedMap (hep p) r.1 r.2
  choose rp hrp_bp hrp_comm using hloc
  have hr0_ret : (r0.comp qn0).HomotopicRel (.id X0) {x0} := by
    have h1 : ((r0.comp qn0).comp e0).HomotopicRel (e0.comp (.id X)) {x₀} :=
      (hqn0_comm.comp_continuousMap r0).trans <|
        (homotopicRel_precomp_pt (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) hr0_comm).trans
          (hr.comp_continuousMap e0)
    exact he0.inducedMap_id (by rw [ContinuousMap.comp_apply, hqn0_bp, hr0_bp]) h1
  have hrp_ret (p : Nat.Primes) : ((rp p).comp (qnp p)).HomotopicRel (.id (Xp p)) {xp p} := by
    have h1 : (((rp p).comp (qnp p)).comp (ep p)).HomotopicRel ((ep p).comp (.id X)) {x₀} :=
      ((hqnp_comm p).comp_continuousMap (rp p)).trans <|
        (homotopicRel_precomp_pt (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) (hrp_comm p)).trans
          (hr.comp_continuousMap (ep p))
    exact (hep p).inducedMap_id (by rw [ContinuousMap.comp_apply, hqnp_bp p, hrp_bp p]) h1
  have hcompat (p : Nat.Primes) :
      ((ratX p).comp (rp p)).HomotopicRel (r0.comp (ratG p)) {gnxp p} := by
    have hL : (((ratX p).comp (rp p)).comp (eGp p)).HomotopicRel (e0.comp r.1)
        {ganeaBasepoint X x₀ n} :=
      ((hrp_comm p).comp_continuousMap (ratX p)).trans
        (homotopicRel_precomp_pt r.1 r.2 (hratX_comm p))
    have hR : ((r0.comp (ratG p)).comp (eGp p)).HomotopicRel (e0.comp r.1)
        {ganeaBasepoint X x₀ n} :=
      ((hratG_comm p).comp_continuousMap r0).trans hr0_comm
    exact (heGp p).factor_unique he0.isRationalSpace_target.isPLocalSpace
      (by rw [ContinuousMap.comp_apply, hrp_bp p, hratX_bp p])
      (by rw [ContinuousMap.comp_apply, hratG_bp p, hr0_bp])
      (hL.trans hR.symm)
  exact ⟨r0, rp, hr0_bp, hr0_ret, hrp_bp, hrp_ret, hcompat⟩

/-- **Constructive arithmetic-square retraction patching:** given homotopy-pullback presentations
of `X` (as `HomotopyPullback aX bX`) and `G_n X` (compatible with `q_n` via `qn0 : X0 → GnX0` and
`qnP : XP → GnXP`), compatible retractions `r0 : GnX0 → X0` of `qn0` and `rP : GnXP → XP` of
`qnP` agreeing over the rational target `X0P`, and local detection of pointed self-homotopy
equivalences on `X`, patching via `HomotopyPullback.liftOfHomotopicRel` produces a genuine pointed
homotopy retraction `HasGaneaRetraction X x₀ n`. -/
theorem hasGaneaRetraction_of_arithmeticSquare
    {X X0 XP X0P GnX0 GnXP : Type u}
    [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace XP]
    [TopologicalSpace X0P] [TopologicalSpace GnX0] [TopologicalSpace GnXP]
    {x₀ : X} {x0 : X0} {xP : XP} {x0P : X0P} {gnx0 : GnX0} {gnxP : GnXP} {n : ℕ}
    {aX : C(X0, X0P)} {bX : C(XP, X0P)}
    (haX : aX x0 = x0P) (hbX : bX xP = x0P)
    (φX : PointedHomotopyEquiv X x₀ (HomotopyPullback aX bX)
      (HomotopyPullback.basepoint haX hbX))
    {eG0 : C(ganeaSpace X x₀ n, GnX0)} {eGP : C(ganeaSpace X x₀ n, GnXP)}
    (heG0 : eG0 (ganeaBasepoint X x₀ n) = gnx0)
    (heGP : eGP (ganeaBasepoint X x₀ n) = gnxP)
    {qn0 : C(X0, GnX0)} {qnP : C(XP, GnXP)}
    (hqn0_comm : (eG0.comp (ganeaMap X x₀ n)).HomotopicRel
      (qn0.comp ((HomotopyPullback.fst aX bX).comp φX.toFun)) {x₀})
    (hqnP_comm : (eGP.comp (ganeaMap X x₀ n)).HomotopicRel
      (qnP.comp ((HomotopyPullback.snd aX bX).comp φX.toFun)) {x₀})
    {r0 : C(GnX0, X0)} {rP : C(GnXP, XP)}
    (hr0_bp : r0 gnx0 = x0) (hrP_bp : rP gnxP = xP)
    (hr0_ret : (r0.comp qn0).HomotopicRel (.id X0) {x0})
    (hrP_ret : (rP.comp qnP).HomotopicRel (.id XP) {xP})
    (hpatch : (aX.comp (r0.comp eG0)).HomotopicRel (bX.comp (rP.comp eGP))
      {ganeaBasepoint X x₀ n})
    (hdetect : ∀ f : C(X, X), f x₀ = x₀ →
      (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.fst aX bX).comp φX.toFun) {x₀} →
      (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.snd aX bX).comp φX.toFun) {x₀} →
      ∃ e : PointedHomotopyEquiv X x₀ X x₀, f.HomotopicRel e.toFun {x₀}) :
    HasGaneaRetraction X x₀ n := by
  let u : C(ganeaSpace X x₀ n, X0) := r0.comp eG0
  let v : C(ganeaSpace X x₀ n, XP) := rP.comp eGP
  have hu_bp : u (ganeaBasepoint X x₀ n) = x0 := by
    rw [ContinuousMap.comp_apply, heG0, hr0_bp]
  have hv_bp : v (ganeaBasepoint X x₀ n) = xP := by
    rw [ContinuousMap.comp_apply, heGP, hrP_bp]
  obtain ⟨w, hw_bp, hw_fst, hw_snd⟩ :=
    HomotopyPullback.liftOfHomotopicRel haX hbX u hu_bp v hv_bp hpatch
  let h : C(ganeaSpace X x₀ n, X) := φX.invFun.comp w
  have hh_bp : h (ganeaBasepoint X x₀ n) = x₀ := by
    rw [ContinuousMap.comp_apply, hw_bp, φX.map_basepoint_invFun]
  let f : C(X, X) := h.comp (ganeaMap X x₀ n)
  have hf_bp : f x₀ = x₀ := by
    rw [ContinuousMap.comp_apply, ganeaMap_basepoint, hh_bp]
  have hfst_bp : ((HomotopyPullback.fst aX bX).comp φX.toFun) x₀ = x0 := by
    rw [ContinuousMap.comp_apply, φX.map_basepoint_toFun, HomotopyPullback.fst_basepoint]
  have hsnd_bp : ((HomotopyPullback.snd aX bX).comp φX.toFun) x₀ = xP := by
    rw [ContinuousMap.comp_apply, φX.map_basepoint_toFun, HomotopyPullback.snd_basepoint]
  have hf_fst : (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
      ((HomotopyPullback.fst aX bX).comp φX.toFun) {x₀} := by
    have h1 : (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.fst aX bX).comp ((ContinuousMap.id (HomotopyPullback aX bX)).comp
          (w.comp (ganeaMap X x₀ n)))) {x₀} := by
      change ((HomotopyPullback.fst aX bX).comp ((φX.toFun.comp φX.invFun).comp
        (w.comp (ganeaMap X x₀ n)))).HomotopicRel _ {x₀}
      exact (homotopicRel_precomp_pt (w.comp (ganeaMap X x₀ n))
        (by rw [ContinuousMap.comp_apply, ganeaMap_basepoint, hw_bp])
        φX.right_inv).comp_continuousMap (HomotopyPullback.fst aX bX)
    rw [ContinuousMap.id_comp, ← ContinuousMap.comp_assoc (HomotopyPullback.fst aX bX) w,
      hw_fst] at h1
    have h2 : (u.comp (ganeaMap X x₀ n)).HomotopicRel
        ((r0.comp qn0).comp ((HomotopyPullback.fst aX bX).comp φX.toFun)) {x₀} :=
      hqn0_comm.comp_continuousMap r0
    have h3 : ((r0.comp qn0).comp ((HomotopyPullback.fst aX bX).comp φX.toFun)).HomotopicRel
        ((ContinuousMap.id X0).comp ((HomotopyPullback.fst aX bX).comp φX.toFun)) {x₀} :=
      homotopicRel_precomp_pt _ hfst_bp hr0_ret
    rw [ContinuousMap.id_comp] at h3
    exact h1.trans (h2.trans h3)
  have hf_snd : (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
      ((HomotopyPullback.snd aX bX).comp φX.toFun) {x₀} := by
    have h1 : (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.snd aX bX).comp ((ContinuousMap.id (HomotopyPullback aX bX)).comp
          (w.comp (ganeaMap X x₀ n)))) {x₀} := by
      change ((HomotopyPullback.snd aX bX).comp ((φX.toFun.comp φX.invFun).comp
        (w.comp (ganeaMap X x₀ n)))).HomotopicRel _ {x₀}
      exact (homotopicRel_precomp_pt (w.comp (ganeaMap X x₀ n))
        (by rw [ContinuousMap.comp_apply, ganeaMap_basepoint, hw_bp])
        φX.right_inv).comp_continuousMap (HomotopyPullback.snd aX bX)
    rw [ContinuousMap.id_comp, ← ContinuousMap.comp_assoc (HomotopyPullback.snd aX bX) w,
      hw_snd] at h1
    have h2 : (v.comp (ganeaMap X x₀ n)).HomotopicRel
        ((rP.comp qnP).comp ((HomotopyPullback.snd aX bX).comp φX.toFun)) {x₀} :=
      hqnP_comm.comp_continuousMap rP
    have h3 : ((rP.comp qnP).comp ((HomotopyPullback.snd aX bX).comp φX.toFun)).HomotopicRel
        ((ContinuousMap.id XP).comp ((HomotopyPullback.snd aX bX).comp φX.toFun)) {x₀} :=
      homotopicRel_precomp_pt _ hsnd_bp hrP_ret
    rw [ContinuousMap.id_comp] at h3
    exact h1.trans (h2.trans h3)
  obtain ⟨e, he⟩ := hdetect f hf_bp hf_fst hf_snd
  obtain ⟨r, hr_bp, hr_ret⟩ :=
    ContinuousMap.HomotopicRel.exists_retraction_of_pointedHomotopyEquiv hh_bp e he
  exact ⟨⟨r, hr_bp⟩, hr_ret⟩

/-- **Dual constructive arithmetic-square section patching:** given a homotopy-pullback
presentation of `E_n X` (as `HomotopyPullback aE bE`) compatible with `ganeaFibProj X x₀ n` over
`X0` and `XP`, compatible local sections `s0 : X0 → EnX0` and `sP : XP → EnXP` agreeing over the
rational target `EnX0P`, and local detection of pointed self-homotopy equivalences on `X`,
patching via `HomotopyPullback.liftOfHomotopicRel` produces a genuine pointed homotopy section
`HasGaneaSection X x₀ n`. -/
theorem hasGaneaSection_of_arithmeticSquare
    {X X0 XP EnX0 EnXP EnX0P : Type u}
    [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace XP]
    [TopologicalSpace EnX0] [TopologicalSpace EnXP] [TopologicalSpace EnX0P]
    {x₀ : X} {x0 : X0} {xP : XP} {enx0 : EnX0} {enxP : EnXP} {enx0P : EnX0P} {n : ℕ}
    {aE : C(EnX0, EnX0P)} {bE : C(EnXP, EnX0P)}
    (haE : aE enx0 = enx0P) (hbE : bE enxP = enx0P)
    (φE : PointedHomotopyEquiv (ganeaFibTotal X x₀ n) (ganeaFibBasepoint X x₀ n)
      (HomotopyPullback aE bE) (HomotopyPullback.basepoint haE hbE))
    {eX0 : C(X, X0)} {eXP : C(X, XP)}
    (heX0 : eX0 x₀ = x0) (heXP : eXP x₀ = xP)
    {pn0 : C(EnX0, X0)} {pnP : C(EnXP, XP)}
    (hpn0_comm : (eX0.comp (ganeaFibProj X x₀ n)).HomotopicRel
      (pn0.comp ((HomotopyPullback.fst aE bE).comp φE.toFun)) {ganeaFibBasepoint X x₀ n})
    (hpnP_comm : (eXP.comp (ganeaFibProj X x₀ n)).HomotopicRel
      (pnP.comp ((HomotopyPullback.snd aE bE).comp φE.toFun)) {ganeaFibBasepoint X x₀ n})
    {s0 : C(X0, EnX0)} {sP : C(XP, EnXP)}
    (hs0_bp : s0 x0 = enx0) (hsP_bp : sP xP = enxP)
    (hs0_sec : (pn0.comp s0).HomotopicRel (.id X0) {x0})
    (hsP_sec : (pnP.comp sP).HomotopicRel (.id XP) {xP})
    (hpatch : (aE.comp (s0.comp eX0)).HomotopicRel (bE.comp (sP.comp eXP)) {x₀})
    (hdetect : ∀ f : C(X, X), f x₀ = x₀ →
      (eX0.comp f).HomotopicRel eX0 {x₀} →
      (eXP.comp f).HomotopicRel eXP {x₀} →
      ∃ e : PointedHomotopyEquiv X x₀ X x₀, f.HomotopicRel e.toFun {x₀}) :
    HasGaneaSection X x₀ n := by
  let u : C(X, EnX0) := s0.comp eX0
  let v : C(X, EnXP) := sP.comp eXP
  have hu_bp : u x₀ = enx0 := by rw [ContinuousMap.comp_apply, heX0, hs0_bp]
  have hv_bp : v x₀ = enxP := by rw [ContinuousMap.comp_apply, heXP, hsP_bp]
  obtain ⟨w, hw_bp, hw_fst, hw_snd⟩ :=
    HomotopyPullback.liftOfHomotopicRel haE hbE u hu_bp v hv_bp hpatch
  let s : C(X, ganeaFibTotal X x₀ n) := φE.invFun.comp w
  have hs_bp : s x₀ = ganeaFibBasepoint X x₀ n := by
    rw [ContinuousMap.comp_apply, hw_bp, φE.map_basepoint_invFun]
  let f : C(X, X) := (ganeaFibProj X x₀ n).comp s
  have hf_bp : f x₀ = x₀ := by
    rw [ContinuousMap.comp_apply, hs_bp, ganeaFibProj_basepoint]
  have hf_0 : (eX0.comp f).HomotopicRel eX0 {x₀} := by
    have h1 : (eX0.comp f).HomotopicRel
        ((pn0.comp ((HomotopyPullback.fst aE bE).comp φE.toFun)).comp s) {x₀} :=
      homotopicRel_precomp_pt s hs_bp hpn0_comm
    have h2 : ((pn0.comp ((HomotopyPullback.fst aE bE).comp φE.toFun)).comp s).HomotopicRel
        (pn0.comp ((HomotopyPullback.fst aE bE).comp
          ((ContinuousMap.id (HomotopyPullback aE bE)).comp w))) {x₀} := by
      change ((pn0.comp (HomotopyPullback.fst aE bE)).comp
        ((φE.toFun.comp φE.invFun).comp w)).HomotopicRel
        ((pn0.comp (HomotopyPullback.fst aE bE)).comp
          ((ContinuousMap.id (HomotopyPullback aE bE)).comp w)) {x₀}
      exact (homotopicRel_precomp_pt w hw_bp φE.right_inv).comp_continuousMap
        (pn0.comp (HomotopyPullback.fst aE bE))
    rw [ContinuousMap.id_comp, ← ContinuousMap.comp_assoc, hw_fst] at h2
    have h3 : (pn0.comp u).HomotopicRel ((ContinuousMap.id X0).comp eX0) {x₀} :=
      homotopicRel_precomp_pt eX0 heX0 hs0_sec
    rw [ContinuousMap.id_comp] at h3
    exact h1.trans (h2.trans h3)
  have hf_P : (eXP.comp f).HomotopicRel eXP {x₀} := by
    have h1 : (eXP.comp f).HomotopicRel
        ((pnP.comp ((HomotopyPullback.snd aE bE).comp φE.toFun)).comp s) {x₀} :=
      homotopicRel_precomp_pt s hs_bp hpnP_comm
    have h2 : ((pnP.comp ((HomotopyPullback.snd aE bE).comp φE.toFun)).comp s).HomotopicRel
        (pnP.comp ((HomotopyPullback.snd aE bE).comp
          ((ContinuousMap.id (HomotopyPullback aE bE)).comp w))) {x₀} := by
      change ((pnP.comp (HomotopyPullback.snd aE bE)).comp
        ((φE.toFun.comp φE.invFun).comp w)).HomotopicRel
        ((pnP.comp (HomotopyPullback.snd aE bE)).comp
          ((ContinuousMap.id (HomotopyPullback aE bE)).comp w)) {x₀}
      exact (homotopicRel_precomp_pt w hw_bp φE.right_inv).comp_continuousMap
        (pnP.comp (HomotopyPullback.snd aE bE))
    rw [ContinuousMap.id_comp, ← ContinuousMap.comp_assoc, hw_snd] at h2
    have h3 : (pnP.comp v).HomotopicRel ((ContinuousMap.id XP).comp eXP) {x₀} :=
      homotopicRel_precomp_pt eXP heXP hsP_sec
    rw [ContinuousMap.id_comp] at h3
    exact h1.trans (h2.trans h3)
  obtain ⟨e, he⟩ := hdetect f hf_bp hf_0 hf_P
  obtain ⟨s', hs'_bp, hs'_sec⟩ :=
    ContinuousMap.HomotopicRel.exists_section_of_pointedHomotopyEquiv hs_bp e he
  exact ⟨⟨s', hs'_bp⟩, hs'_sec⟩

end ArithmeticSquarePatching

/-! ### 4. Mislin Genus Bounds and Zabrodsky Stabilization -/

section MislinAndStabilization

/-- **Mislin genus upper bound in `ℕ∞`:** if `(X, x₀)` and `(Y, y₀)` share the same Mislin genus,
every `p`-localization of `X` has `indcocatENat ≤ indcocatENat X x₀`, and `indcocatENat Y y₀` is
bounded above by the supremum of its `p`-localizations plus `r : ℕ∞`, then
`indcocatENat Y y₀ ≤ indcocatENat X x₀ + r`. -/
theorem indcocatENat_mislinGenus_le_add {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {r : ℕ∞}
    (hgen : TopologicalSpace.InMislinGenus x₀ y₀)
    (hX_loc : ∀ (p : ℕ) (_ : Nat.Prime p) (Xp : Type u) [TopologicalSpace Xp] (xp : Xp)
      (ex : C(X, Xp)), ex.IsLocalizationAt p x₀ xp → indcocatENat Xp xp ≤ indcocatENat X x₀)
    (hY_bound : ∀ m : ℕ∞,
      (∀ (p : ℕ) (_ : Nat.Prime p) (Yp : Type u) [TopologicalSpace Yp] (yp : Yp)
        (ey : C(Y, Yp)), ey.IsLocalizationAt p y₀ yp → indcocatENat Yp yp ≤ m) →
      indcocatENat Y y₀ ≤ m + r) :
    indcocatENat Y y₀ ≤ indcocatENat X x₀ + r := by
  refine hY_bound (indcocatENat X x₀) fun p hp Yp _ yp ey hey ↦ ?_
  obtain ⟨Xp, Yp', _, _, xp, yp', ex, ey', hex, hey', ⟨eXY⟩⟩ :=
    TopologicalSpace.inMislinGenus_iff.1 hgen p hp
  let eYY : PointedHomotopyEquiv Yp yp Yp' yp' := hey.pointedHomotopyEquiv hey'
  rw [eYY.indcocatENat_eq, ← eXY.indcocatENat_eq]
  exact hX_loc p hp Xp xp ex hex

/-- **Symmetric Mislin genus difference bound in `ℤ`:** under finite inductive cocategory and
symmetric `indcocatENat` upper bounds `indcocatENat Y y₀ ≤ indcocatENat X x₀ + r` and
`indcocatENat X x₀ ≤ indcocatENat Y y₀ + r` for `r : ℕ`, we have
`|(indcocat Y y₀ : ℤ) - (indcocat X x₀ : ℤ)| ≤ r`. -/
theorem abs_indcocat_sub_le_of_mislinGenus {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {r : ℕ}
    (hXfin : HasFiniteIndcocat X x₀) (hYfin : HasFiniteIndcocat Y y₀)
    (hYX : indcocatENat Y y₀ ≤ indcocatENat X x₀ + (r : ℕ∞))
    (hXY : indcocatENat X x₀ ≤ indcocatENat Y y₀ + (r : ℕ∞)) :
    |(indcocat Y y₀ : ℤ) - (indcocat X x₀ : ℤ)| ≤ (r : ℤ) := by
  rw [← coe_indcocat_eq_of_hasFiniteIndcocat hXfin,
    ← coe_indcocat_eq_of_hasFiniteIndcocat hYfin] at hYX hXY
  have h1 : indcocat Y y₀ ≤ indcocat X x₀ + r := by
    exact_mod_cast hYX
  have h2 : indcocat X x₀ ≤ indcocat Y y₀ + r := by
    exact_mod_cast hXY
  rw [abs_le]
  omega

/-- **Zabrodsky stabilization equality for `indcocatENat`:** if `(X × S, (x₀, s₀))` and
`(Y × S, (y₀, s₀))` are pointed homotopy equivalent for a stabilizer `(S, s₀)` with
`indcocatENat S s₀ ≤ 2`, and `X` and `Y` agree on levels `0` and `1`
(`indcocatENat X x₀ = 0 ↔ indcocatENat Y y₀ = 0` and
`indcocatENat X x₀ = 1 ↔ indcocatENat Y y₀ = 1`), then `indcocatENat X x₀ = indcocatENat Y y₀`. -/
theorem indcocatENat_eq_of_prod_pointedHomotopyEquiv
    {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {x₀ : X} {y₀ : Y} {s₀ : S}
    (e : PointedHomotopyEquiv (X × S) (x₀, s₀) (Y × S) (y₀, s₀))
    (hS : indcocatENat S s₀ ≤ 2)
    (h0 : indcocatENat X x₀ = 0 ↔ indcocatENat Y y₀ = 0)
    (h1 : indcocatENat X x₀ = 1 ↔ indcocatENat Y y₀ = 1) :
    indcocatENat X x₀ = indcocatENat Y y₀ := by
  have hprod : max (indcocatENat X x₀) (indcocatENat S s₀) =
      max (indcocatENat Y y₀) (indcocatENat S s₀) := by
    rw [← indcocatENat_prod, ← indcocatENat_prod]
    exact e.indcocatENat_eq
  by_cases hX2 : indcocatENat X x₀ ≤ 2
  · have hY2 : indcocatENat Y y₀ ≤ 2 := by
      have hmax : max (indcocatENat Y y₀) (indcocatENat S s₀) ≤ 2 := by
        rw [← hprod]
        exact max_le hX2 hS
      exact le_trans (le_max_left _ _) hmax
    have hXfin : indcocatENat X x₀ ≠ ⊤ :=
      (hX2.trans_lt (ENat.natCast_lt_top 2)).ne
    have hYfin : indcocatENat Y y₀ ≠ ⊤ :=
      (hY2.trans_lt (ENat.natCast_lt_top 2)).ne
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hXfin
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hYfin
    rw [← ha] at hX2 h0 h1 ⊢
    rw [← hb] at hY2 h0 h1 ⊢
    have ha2 : a ≤ 2 := by exact_mod_cast hX2
    have hb2 : b ≤ 2 := by exact_mod_cast hY2
    have h0' : a = 0 ↔ b = 0 := by exact_mod_cast h0
    have h1' : a = 1 ↔ b = 1 := by exact_mod_cast h1
    have hab : a = b := by omega
    rw [hab]
  · have hlt : (2 : ℕ∞) < indcocatENat X x₀ := not_le.mp hX2
    have hSX : indcocatENat S s₀ < indcocatENat X x₀ := hS.trans_lt hlt
    have hL : max (indcocatENat X x₀) (indcocatENat S s₀) = indcocatENat X x₀ :=
      max_eq_left hSX.le
    rw [hL] at hprod
    have hSY : indcocatENat S s₀ < max (indcocatENat Y y₀) (indcocatENat S s₀) := by
      rw [← hprod]; exact hSX
    have hSY' : indcocatENat S s₀ < indcocatENat Y y₀ := by
      rcases le_or_gt (indcocatENat Y y₀) (indcocatENat S s₀) with hle | hgt
      · rw [max_eq_right hle] at hSY
        exact absurd hSY (lt_irrefl _)
      · exact hgt
    rw [max_eq_left hSY'.le] at hprod
    exact hprod

/-- **Zabrodsky stabilization equality for `indcocat`:** natural-number corollary of
`indcocatENat_eq_of_prod_pointedHomotopyEquiv`. -/
theorem indcocat_eq_of_prod_pointedHomotopyEquiv
    {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {x₀ : X} {y₀ : Y} {s₀ : S}
    (e : PointedHomotopyEquiv (X × S) (x₀, s₀) (Y × S) (y₀, s₀))
    (hS : indcocatENat S s₀ ≤ 2)
    (h0 : indcocatENat X x₀ = 0 ↔ indcocatENat Y y₀ = 0)
    (h1 : indcocatENat X x₀ = 1 ↔ indcocatENat Y y₀ = 1) :
    indcocat X x₀ = indcocat Y y₀ := by
  rw [indcocat_def, indcocat_def,
    indcocatENat_eq_of_prod_pointedHomotopyEquiv e hS h0 h1]

/-- Any product of pointed spaces whose factors all satisfy `indcocatENat ≤ 2` also satisfies
`indcocatENat ≤ 2`. -/
theorem indcocatENat_pi_le_two {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x₀ : ∀ i, X i) (h : ∀ i, indcocatENat (X i) (x₀ i) ≤ 2) :
    indcocatENat (∀ i, X i) x₀ ≤ 2 := by
  rw [indcocatENat_pi]
  exact iSup_le h

end MislinAndStabilization

end TauCeti

end
