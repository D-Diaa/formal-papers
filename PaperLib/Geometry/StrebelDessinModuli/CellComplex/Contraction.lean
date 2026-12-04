module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
public import PaperLib.Combinatorics.RibbonGraph.Contraction

import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Splice

/-!
# Trivalent Codimension Excess and Non-Loop Ribbon Edge Contractions

Finite uncolored ribbon graphs of fixed topological type `(g, F)` whose vertices have degree at
least three stratify the combinatorial moduli complex: trivalent graphs (`trivalentCodim M = 0`)
index top-dimensional cells, and contracting a non-loop edge passes to a codimension-one boundary
cell (`trivalentCodim` steps by `+1`) while preserving face count, Euler characteristic, genus, and
connectedness.

## Main declarations

* `PaperLib.RibbonGraph.trivalentCodim`, `PaperLib.RibbonGraph.trivalentCodim_eq_zero_iff`,
  `PaperLib.RibbonGraph.trivalentCodim_add_three_mul_vertexCount`,
  `PaperLib.RibbonGraph.IsConnected.edgeCount_add_trivalentCodim`.
* `PaperLib.RibbonGraph.IsNonLoopDart`, `PaperLib.RibbonGraph.contractEdge`,
  `PaperLib.RibbonGraph.card_D_contractEdge`, `PaperLib.RibbonGraph.edgeCount_contractEdge`,
  `PaperLib.RibbonGraph.vertexCount_contractEdge`, `PaperLib.RibbonGraph.faceCount_contractEdge`,
  `PaperLib.RibbonGraph.eulerChar_contractEdge`, `PaperLib.RibbonGraph.genus_contractEdge`,
  `PaperLib.RibbonGraph.IsConnected.contractEdge`,
  `PaperLib.RibbonGraph.trivalentCodim_contractEdge`.
* `PaperLib.RibbonGraph.trivalentDipole`,
  `PaperLib.RibbonGraph.exists_nontrivial_isNonLoopDart_and_not`,
  `PaperLib.RibbonGraph.exists_nontrivial_trivalentCodim_step`.
-/

public section

open Equiv Equiv.Perm MulAction TauCeti

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### 1. Trivalent codimension excess and vertex-degree identities -/

section TrivalentCodim

private theorem sum_card_vertexFiber (M : RibbonGraph.{u}) :
    ∑ v : M.Vertex, Fintype.card {d : M.D // M.vertexOf d = v} = Fintype.card M.D := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv M.vertexOf)

/-- The **trivalent codimension** (or branching excess) of a finite uncolored ribbon graph `M`,
defined as `∑ v : M.Vertex, (deg_M(v) - 3)` where `deg_M(v)` is the cardinality of the dart fiber
`{d : M.D // M.vertexOf d = v}`. -/
def trivalentCodim (M : RibbonGraph.{u}) : ℕ :=
  ∑ v : M.Vertex, (Fintype.card {d : M.D // M.vertexOf d = v} - 3)

/-- Definitional formula for `RibbonGraph.trivalentCodim`. -/
theorem trivalentCodim_def (M : RibbonGraph.{u}) :
    M.trivalentCodim = ∑ v : M.Vertex, (Fintype.card {d : M.D // M.vertexOf d = v} - 3) := (rfl)

/-- Isomorphic ribbon graphs have equal `trivalentCodim`. -/
theorem Iso.trivalentCodim_eq {M N : RibbonGraph.{u}} (φ : M.Iso N) :
    M.trivalentCodim = N.trivalentCodim := by
  rw [M.trivalentCodim_def, N.trivalentCodim_def, ← φ.vertexEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (· - 3) (Fintype.card_congr ?_)
  exact
    { toFun := fun x ↦ ⟨φ.dart x.1, by rw [← φ.vertexEquiv_vertexOf, x.2]⟩
      invFun := fun y ↦ ⟨φ.dart.symm y.1, by
        apply φ.vertexEquiv.injective
        rw [φ.vertexEquiv_vertexOf, φ.dart.apply_symm_apply, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (φ.dart.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.dart.apply_symm_apply y.1) }

/-- When every vertex of `M` has degree at least `3`, `M.trivalentCodim + 3 * M.vertexCount`
equals `2 * M.edgeCount` without natural-number subtraction truncation. -/
theorem trivalentCodim_add_three_mul_vertexCount {M : RibbonGraph.{u}}
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {d : M.D // M.vertexOf d = v}) :
    M.trivalentCodim + 3 * M.vertexCount = 2 * M.edgeCount := by
  have hsum : ∑ v : M.Vertex, ((Fintype.card {d : M.D // M.vertexOf d = v} - 3) + 3) =
      ∑ v : M.Vertex, Fintype.card {d : M.D // M.vertexOf d = v} :=
    Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h3 v)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← M.vertexCount_def, ← M.trivalentCodim_def, sum_card_vertexFiber M,
    ← M.two_mul_edgeCount] at hsum
  omega

/-- Integer formula for `trivalentCodim` under minimum vertex degree `≥ 3`:
`(M.trivalentCodim : ℤ) = 2 * (M.edgeCount : ℤ) - 3 * (M.vertexCount : ℤ)`. -/
theorem natCast_trivalentCodim {M : RibbonGraph.{u}}
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {d : M.D // M.vertexOf d = v}) :
    (M.trivalentCodim : ℤ) = 2 * (M.edgeCount : ℤ) - 3 * (M.vertexCount : ℤ) := by
  have h := M.trivalentCodim_add_three_mul_vertexCount h3
  omega

/-- Under minimum vertex degree `≥ 3`, `M.trivalentCodim = 0` holds if and only if `M` is
trivalent (every vertex has degree `3`). -/
theorem trivalentCodim_eq_zero_iff {M : RibbonGraph.{u}}
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {d : M.D // M.vertexOf d = v}) :
    M.trivalentCodim = 0 ↔ ∀ v : M.Vertex, Fintype.card {d : M.D // M.vertexOf d = v} = 3 := by
  rw [M.trivalentCodim_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ by rw [h v, Nat.sub_self]⟩
  have hv := h v (Finset.mem_univ v)
  have hge := h3 v
  omega

/-- **Moduli codimension identity.** For a connected finite ribbon graph `M` whose vertices all
have degree at least `3`, `(M.edgeCount : ℤ) + (M.trivalentCodim : ℤ) = 6 * g - 6 + 3 * F`. -/
theorem IsConnected.edgeCount_add_trivalentCodim {M : RibbonGraph.{u}} (hM : M.IsConnected)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {d : M.D // M.vertexOf d = v}) :
    (M.edgeCount : ℤ) + (M.trivalentCodim : ℤ) =
      6 * (M.genus : ℤ) - 6 + 3 * (M.faceCount : ℤ) := by
  have hcod := M.natCast_trivalentCodim h3
  have hχ := hM.two_sub_two_mul_genus
  rw [M.eulerChar_def] at hχ
  omega

end TrivalentCodim

/-! ### 2. Non-loop darts and ribbon edge contraction -/

section EdgeContraction

/-- Induced permutation on `{x : X // x ≠ a}` obtained by bypassing `a` along `σ` via
`Equiv.removeNone` and `Equiv.optionSubtypeNe`. -/
def removeDart {X : Type u} [DecidableEq X] (σ : Perm X) (a : X) :
    Perm {x : X // x ≠ a} :=
  removeNone ((optionSubtypeNe a).symm.permCongr σ)

private theorem semiconj_val_removeDart {X : Type u} [DecidableEq X] (σ : Perm X) (a : X) :
    Function.Semiconj (Subtype.val : {x : X // x ≠ a} → X)
      (removeDart σ a) (swap a (σ a) * σ) := by
  intro x
  let e := optionSubtypeNe a
  have h := congrArg (fun f : Perm (Option {z : X // z ≠ a}) ↦ e (f (some x)))
    (map_equiv_removeNone (e.symm.permCongr σ))
  dsimp only [removeDart] at h ⊢
  rw [optionCongr_apply, Option.map_some, optionSubtypeNe_some] at h
  have hpx : (e.symm.permCongr σ) (some x) = e.symm (σ x.1) := by
    rw [permCongr_apply, symm_symm, optionSubtypeNe_some]
  have hpn : (e.symm.permCongr σ) none = e.symm (σ a) := by
    rw [permCongr_apply, symm_symm, optionSubtypeNe_none]
  have hn' : none = e.symm a := (optionSubtypeNe_symm_self a).symm
  rw [h, Perm.mul_apply, hpx, hpn, hn', ← e.symm.injective.map_swap, apply_symm_apply,
    Perm.mul_apply]

private theorem removeDart_apply_of_fix {X : Type u} [DecidableEq X] {σ : Perm X} {a : X}
    (hσ : σ a = a) (x : {z : X // z ≠ a}) :
    (removeDart σ a x : X) = σ x.1 := by
  rw [semiconj_val_removeDart, hσ, swap_self, ← Perm.one_def, one_mul]

private theorem removeDart_mul_of_fix {X : Type u} [DecidableEq X] {τ σ : Perm X} {a : X}
    (hτ : τ a = a) :
    removeDart (τ * σ) a = removeDart τ a * removeDart σ a := by
  ext x
  rw [Perm.mul_apply, removeDart_apply_of_fix hτ, semiconj_val_removeDart,
    semiconj_val_removeDart, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
  nth_rw 1 [← hτ]
  exact (τ.injective.map_swap a (σ a) (σ x.1)).symm

private theorem orbitCount_removeDart_of_ne {X : Type u} [DecidableEq X] [Finite X] {σ : Perm X}
    {a : X} (ha : σ a ≠ a) :
    orbitCount (removeDart σ a) = orbitCount σ := by
  have : Finite (Quotient (SameCycle.setoid (swap a (σ a) * σ))) :=
    Finite.of_surjective _ Quotient.mk_surjective
  have h1 := orbitCount_add_one_eq_of_semiconj Subtype.val_injective (fun x ↦ x.2)
    (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) (semiconj_val_removeDart σ a)
  have h2 := orbitCount_swap_mul_of_sameCycle ha.symm ⟨1, rfl⟩
  omega

private theorem sameCycle_removeDart_iff {X : Type u} [DecidableEq X] (σ : Perm X) (a : X)
    (x y : {z : X // z ≠ a}) :
    (removeDart σ a).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  let e : {z : X // z ≠ a} ≃ {z : X // z ≠ a} := Equiv.refl _
  have hτ : swap a (σ a) * σ = (removeDart σ a).extendDomain e := by
    ext z
    by_cases hz : z = a
    · subst hz
      rw [extendDomain_apply_not_subtype _ _ (fun h ↦ h rfl), Perm.mul_apply, swap_apply_right]
    · exact (semiconj_val_removeDart σ a ⟨z, hz⟩).symm.trans
        (extendDomain_apply_subtype (removeDart σ a) e hz).symm
  have hext : (removeDart σ a).SameCycle x y ↔ (swap a (σ a) * σ).SameCycle x.1 y.1 := by
    rw [hτ]
    exact (sameCycle_extendDomain (g := removeDart σ a) (f := e)).symm
  have hmul : swap a (σ a) * σ = σ * swap (σ⁻¹ a) a := by
    ext z
    rw [Perm.mul_apply, Perm.mul_apply]
    by_cases hz : z = σ⁻¹ a
    · subst hz; simp
    · by_cases hza : z = a
      · subst hza; simp
      · rw [swap_apply_of_ne_of_ne hz hza,
          swap_apply_of_ne_of_ne (fun h ↦ hz (by rw [← h]; simp)) (σ.injective.ne hza)]
  rw [hext, hmul, sameCycle_mul_swap_iff_of_apply_eq (by simp) x.2 y.2]

/-- A dart `d` of a ribbon graph `M` is a **non-loop dart** when its two incident endpoints
`M.vertexOf d` and `M.vertexOf (M.edgeRev d)` are distinct vertices. -/
def IsNonLoopDart (M : RibbonGraph.{u}) (d : M.D) : Prop :=
  M.vertexOf d ≠ M.vertexOf (M.edgeRev d)

/-- Defining equivalence for `RibbonGraph.IsNonLoopDart`. -/
@[simp, grind =]
theorem isNonLoopDart_iff (M : RibbonGraph.{u}) (d : M.D) :
    M.IsNonLoopDart d ↔ M.vertexOf d ≠ M.vertexOf (M.edgeRev d) := Iff.rfl

/-- Computable decidability of `RibbonGraph.IsNonLoopDart`. -/
instance instDecidableIsNonLoopDart (M : RibbonGraph.{u}) (d : M.D) :
    Decidable (M.IsNonLoopDart d) :=
  inferInstanceAs (Decidable (M.vertexOf d ≠ M.vertexOf (M.edgeRev d)))

/-- `M.IsNonLoopDart d` holds if and only if `d` and `M.edgeRev d` lie in distinct `rot`-cycles. -/
theorem isNonLoopDart_iff_not_sameCycle (M : RibbonGraph.{u}) (d : M.D) :
    M.IsNonLoopDart d ↔ ¬ M.rot.SameCycle d (M.edgeRev d) := by
  rw [M.isNonLoopDart_iff, ne_eq, M.vertexOf_eq_vertexOf_iff]

/-- Symmetry of `IsNonLoopDart` under `edgeRev`. -/
theorem IsNonLoopDart.edgeRev {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d) :
    M.IsNonLoopDart (M.edgeRev d) := by
  rw [M.isNonLoopDart_iff, M.edgeRev_apply_apply]
  exact Ne.symm hd

/-- `IsNonLoopDart` is invariant under `edgeRev`. -/
theorem isNonLoopDart_edgeRev_iff (M : RibbonGraph.{u}) (d : M.D) :
    M.IsNonLoopDart (M.edgeRev d) ↔ M.IsNonLoopDart d :=
  ⟨fun h ↦ by simpa only [M.edgeRev_apply_apply] using h.edgeRev, IsNonLoopDart.edgeRev⟩

/-- Canonical equivalence flattening nested single-dart removals into the complement dart subtype
`{x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}`. -/
@[expose] def contractDartEquiv (M : RibbonGraph.{u}) (d : M.D) :
    {z : {x : M.D // x ≠ M.edgeRev d} // z ≠ ⟨d, (M.edgeRev_ne d).symm⟩} ≃
      {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d} where
  toFun z := ⟨z.1.1, fun h ↦ z.2 (Subtype.ext h), z.1.2⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, fun h ↦ x.2.1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Ribbon edge contraction** along the dart pair `{d, M.edgeRev d}` on the complement dart
subtype `{x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}`, obtained by splicing the two `rot`-cycles via
`TauCeti.contractRot M.rot M.edgeRev d`, bypassing `M.edgeRev d` and `d`, and restricting
`TauCeti.deleteInvolution M.edgeRev d` to `{x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}`. -/
@[expose] def contractEdge (M : RibbonGraph.{u}) (d : M.D) : RibbonGraph.{u} where
  D := {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (M.contractDartEquiv d).permCongr
    (removeDart (removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d))
      ⟨d, (M.edgeRev_ne d).symm⟩)
  edgeRev := (deleteInvolution M.edgeRev d).subtypePerm fun x ↦ by
    have hself := deleteInvolution_apply_self M.edgeRev d
    have hpart := deleteInvolution_apply_partner M.involutive_edgeRev d
    have hinv := involutive_deleteInvolution M.involutive_edgeRev d
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨fun h ↦ h1 ((congrArg (deleteInvolution M.edgeRev d) h).trans hself),
        fun h ↦ h2 ((congrArg (deleteInvolution M.edgeRev d) h).trans hpart)⟩
    · exact ⟨fun h ↦
          h1 ((hinv x).symm.trans ((congrArg (deleteInvolution M.edgeRev d) h).trans hself)),
        fun h ↦
          h2 ((hinv x).symm.trans ((congrArg (deleteInvolution M.edgeRev d) h).trans hpart))⟩
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨fun x ↦ Subtype.ext (involutive_deleteInvolution M.involutive_edgeRev d x.1),
      fun x hx ↦ M.edgeRev_ne x.1 <|
        (deleteInvolution_apply_of_ne M.involutive_edgeRev x.2.1 x.2.2).symm.trans
          (congrArg Subtype.val hx)⟩

/-- Underlying dart type of `M.contractEdge d`. -/
theorem contractEdge_D (M : RibbonGraph.{u}) (d : M.D) :
    (M.contractEdge d).D = {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d} := (rfl)

/-- On surviving darts `x : (M.contractEdge d).D`, `(M.contractEdge d).edgeRev` acts on underlying
darts identically to `M.edgeRev`. -/
@[simp, grind =]
theorem coe_edgeRev_contractEdge (M : RibbonGraph.{u}) (d : M.D) (x : (M.contractEdge d).D) :
    ((M.contractEdge d).edgeRev x).1 = M.edgeRev x.1 :=
  deleteInvolution_apply_of_ne M.involutive_edgeRev x.2.1 x.2.2

private theorem edgeRev_contractEdge_eq_permCongr (M : RibbonGraph.{u}) (d : M.D) :
    ((M.contractEdge d).edgeRev : Perm {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}) =
      (M.contractDartEquiv d).permCongr
        (removeDart (removeDart (deleteInvolution M.edgeRev d) (M.edgeRev d))
          ⟨d, (M.edgeRev_ne d).symm⟩) := by
  ext x
  have h1 : (deleteInvolution M.edgeRev d) (M.edgeRev d) = M.edgeRev d :=
    deleteInvolution_apply_partner M.involutive_edgeRev d
  have h2 : removeDart (deleteInvolution M.edgeRev d) (M.edgeRev d) ⟨d, (M.edgeRev_ne d).symm⟩ =
      ⟨d, (M.edgeRev_ne d).symm⟩ := by
    ext; rw [removeDart_apply_of_fix h1, deleteInvolution_apply_self]
  apply Subtype.ext
  dsimp only [contractEdge, subtypePerm_apply, permCongr_apply, contractDartEquiv, coe_fn_mk,
    coe_fn_symm_mk]
  exact ((congrArg Subtype.val
    (removeDart_apply_of_fix h2 ⟨⟨x.1, x.2.2⟩, fun h ↦ x.2.1 (congrArg Subtype.val h)⟩)).trans
    (removeDart_apply_of_fix h1 ⟨x.1, x.2.2⟩)).symm

/-- Two surviving darts lie in the same vertex cycle of `M.contractEdge d` if and only if they lie
in the same cycle of `contractRot M.rot M.edgeRev d`. -/
theorem sameCycle_rot_contractEdge_iff (M : RibbonGraph.{u}) (d : M.D)
    (x y : (M.contractEdge d).D) :
    (M.contractEdge d).rot.SameCycle x y ↔ (contractRot M.rot M.edgeRev d).SameCycle x.1 y.1 := by
  let x' : {z : M.D // z ≠ d ∧ z ≠ M.edgeRev d} := x
  let y' : {z : M.D // z ≠ d ∧ z ≠ M.edgeRev d} := y
  exact (sameCycle_permCongr_iff (e := M.contractDartEquiv d)
    (σ := removeDart (removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d))
      ⟨d, (M.edgeRev_ne d).symm⟩) (x := x') (y := y')).trans <|
    (sameCycle_removeDart_iff (removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d))
      ⟨d, (M.edgeRev_ne d).symm⟩ ((M.contractDartEquiv d).symm x')
      ((M.contractDartEquiv d).symm y')).trans <|
    sameCycle_removeDart_iff (contractRot M.rot M.edgeRev d) (M.edgeRev d)
      ((M.contractDartEquiv d).symm x').1 ((M.contractDartEquiv d).symm y').1

/-- Contracting an edge removes the two darts `{d, M.edgeRev d}`, reducing `Fintype.card D` by
`2`. -/
theorem card_D_contractEdge (M : RibbonGraph.{u}) (d : M.D) :
    Fintype.card (M.contractEdge d).D + 2 = Fintype.card M.D := by
  have h1 : Fintype.card {x : M.D // x ≠ M.edgeRev d} + 1 = Fintype.card M.D := by
    rw [← Fintype.card_option, Fintype.card_congr (optionSubtypeNe (M.edgeRev d))]
  have h2 : Fintype.card {z : {x : M.D // x ≠ M.edgeRev d} // z ≠ ⟨d, (M.edgeRev_ne d).symm⟩} + 1 =
      Fintype.card {x : M.D // x ≠ M.edgeRev d} := by
    rw [← Fintype.card_option, Fintype.card_congr
      (optionSubtypeNe (⟨d, (M.edgeRev_ne d).symm⟩ : {x : M.D // x ≠ M.edgeRev d}))]
  have h3 := Fintype.card_congr (M.contractDartEquiv d).symm
  change Fintype.card {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d} + 2 = Fintype.card M.D
  omega

/-- Contracting an edge reduces `edgeCount` by `1`. -/
theorem edgeCount_contractEdge (M : RibbonGraph.{u}) (d : M.D) :
    (M.contractEdge d).edgeCount + 1 = M.edgeCount := by
  have h1 := (M.contractEdge d).two_mul_edgeCount
  have h2 := M.two_mul_edgeCount
  have h3 := M.card_D_contractEdge d
  omega

private theorem exists_dart_of_two_le_edgeCount {M : RibbonGraph.{u}} (d : M.D)
    (hE : 2 ≤ M.edgeCount) :
    ∃ y : M.D, y ≠ d ∧ y ≠ M.edgeRev d := by
  have hcard : 4 ≤ Fintype.card M.D := by have := M.two_mul_edgeCount; omega
  have hpcard : ({d, M.edgeRev d} : Finset M.D).card ≤ 2 := Finset.card_le_two
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({d, M.edgeRev d} : Finset M.D)) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact ⟨y, hy.1, hy.2⟩

/-- Whenever `d` is a non-loop dart and every vertex of `M` has degree at least `3`, `M` has at
least `3` edges. -/
theorem three_le_edgeCount_of_isNonLoopDart {M : RibbonGraph.{u}} {d : M.D}
    (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    3 ≤ M.edgeCount := by
  have hV : 2 ≤ M.vertexCount := by
    rw [M.vertexCount_def]
    exact Fintype.one_lt_card_iff.mpr ⟨M.vertexOf d, M.vertexOf (M.edgeRev d), hd⟩
  have hcod := M.trivalentCodim_add_three_mul_vertexCount h3
  omega

private theorem rot_ne_self_of_two_le_card {M : RibbonGraph.{u}} {x : M.D}
    (h2 : 2 ≤ Fintype.card {z : M.D // M.vertexOf z = M.vertexOf x}) :
    M.rot x ≠ x := by
  intro hfix
  have hsub : Subsingleton {z : M.D // M.vertexOf z = M.vertexOf x} :=
    ⟨fun a b ↦ Subtype.ext <|
      ((M.vertexOf_eq_vertexOf_iff.mp a.2).symm.eq_of_left hfix).symm.trans
        ((M.vertexOf_eq_vertexOf_iff.mp b.2).symm.eq_of_left hfix)⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

private theorem not_both_singleton_rot_of_isConnected {M : RibbonGraph.{u}} {d : M.D}
    (hconn : M.IsConnected) (hE : 2 ≤ M.edgeCount)
    (hd1 : M.rot d = d) (hd2 : M.rot (M.edgeRev d) = M.edgeRev d) : False := by
  obtain ⟨y, hyd, hyr⟩ := exists_dart_of_two_le_edgeCount d hE
  obtain ⟨_, hpre⟩ := M.isConnected_iff.mp hconn
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq d y
  let P : M.D → Prop := fun z ↦ z = d ∨ z = M.edgeRev d
  have hg_mem : (g : Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} :=
    M.monodromyGroup_def ▸ g.2
  have hinv : ∀ z : M.D, P (g.1 z) ↔ P z := by
    refine Subgroup.closure_induction (fun τ hτ z ↦ ?_) (fun _ ↦ Iff.rfl)
      (fun _ _ _ _ h₁ h₂ z ↦ (h₁ _).trans (h₂ z))
      (fun τ _ hτ z ↦ (hτ (τ⁻¹ z)).symm.trans (by rw [Perm.inv_def, τ.apply_symm_apply])) hg_mem
    rcases hτ with rfl | rfl
    · exact ⟨by rintro (h | h)
                · exact Or.inl (M.rot.injective (h.trans hd1.symm))
                · exact Or.inr (M.rot.injective (h.trans hd2.symm)),
             by rintro (rfl | rfl); exacts [Or.inl hd1, Or.inr hd2]⟩
    · exact ⟨by rintro (h | h)
                · exact Or.inr (by rw [← h, M.edgeRev_apply_apply])
                · exact Or.inl (M.edgeRev.injective h),
             by rintro (rfl | rfl); exacts [Or.inr rfl, Or.inl (M.edgeRev_apply_apply d)]⟩
  have hyP : P y := by
    have hg' : g.1 d = y := hg
    rw [← hg', hinv d]; exact Or.inl rfl
  exact hyP.elim hyd hyr

/-- Contracting a non-loop dart `d` whose endpoints do not form an isolated two-dart component
(`M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d`) decreases `vertexCount` by `1`. -/
theorem vertexCount_contractEdge {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d)
    (hdeg : ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d)) :
    (M.contractEdge d).vertexCount + 1 = M.vertexCount := by
  have hnot : ¬ M.rot.SameCycle d (M.edgeRev d) := (M.isNonLoopDart_iff_not_sameCycle d).mp hd
  have hσ_orb : orbitCount (contractRot M.rot M.edgeRev d) + 1 = M.vertexCount := by
    rw [M.vertexCount_eq_orbitCount, contractRot_def]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hnot
  have hne1 : contractRot M.rot M.edgeRev d (M.edgeRev d) ≠ M.edgeRev d := by
    intro hfix
    rw [contractRot_def, Perm.mul_apply] at hfix
    by_cases hrd : M.rot (M.edgeRev d) = d
    · exact hnot (SameCycle.symm ⟨1, hrd⟩)
    · by_cases hrr : M.rot (M.edgeRev d) = M.edgeRev d
      · rw [hrr, swap_apply_right] at hfix; exact (M.edgeRev_ne d).symm hfix
      · rw [swap_apply_of_ne_of_ne hrd hrr] at hfix; exact hrr hfix
  have hne2 : removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d) ⟨d, (M.edgeRev_ne d).symm⟩ ≠
      ⟨d, (M.edgeRev_ne d).symm⟩ := by
    intro hfix
    have hv := (congrArg Subtype.val hfix).symm.trans
      (semiconj_val_removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d)
        ⟨d, (M.edgeRev_ne d).symm⟩)
    dsimp only at hv
    rw [Perm.mul_apply, contractRot_def, Perm.mul_apply, Perm.mul_apply] at hv
    have hrd_eq : M.rot d = d := by
      by_contra hrd_ne
      by_cases hrd_rev : M.rot d = M.edgeRev d
      · exact hnot ⟨1, hrd_rev⟩
      · rw [swap_apply_of_ne_of_ne hrd_ne hrd_rev] at hv
        by_cases hm1 : M.rot d = swap d (M.edgeRev d) (M.rot (M.edgeRev d))
        · rw [hm1, swap_apply_right] at hv; exact (M.edgeRev_ne d).symm hv
        · rw [swap_apply_of_ne_of_ne hrd_rev hm1] at hv; exact hrd_ne hv.symm
    have hrr_eq : M.rot (M.edgeRev d) = M.edgeRev d := by
      rw [hrd_eq, swap_apply_left, swap_apply_left] at hv
      by_cases h1 : M.rot (M.edgeRev d) = d
      · exact (hnot (SameCycle.symm ⟨1, h1⟩)).elim
      · by_cases h2 : M.rot (M.edgeRev d) = M.edgeRev d
        · exact h2
        · rw [swap_apply_of_ne_of_ne h1 h2] at hv; exact (h1 hv.symm).elim
    exact hdeg ⟨hrd_eq, hrr_eq⟩
  have horb : orbitCount (M.contractEdge d).rot =
      orbitCount ((M.contractDartEquiv d).permCongr
        (removeDart (removeDart (contractRot M.rot M.edgeRev d) (M.edgeRev d))
          ⟨d, (M.edgeRev_ne d).symm⟩)) := rfl
  rw [(M.contractEdge d).vertexCount_eq_orbitCount, horb, orbitCount_permCongr,
    orbitCount_removeDart_of_ne hne2, orbitCount_removeDart_of_ne hne1, hσ_orb]

/-- Contracting a non-loop dart `d` whose endpoints do not form an isolated two-dart component
preserves `faceCount`. -/
theorem faceCount_contractEdge {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d)
    (hdeg : ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d)) :
    (M.contractEdge d).faceCount = M.faceCount := by
  have hnot : ¬ M.rot.SameCycle d (M.edgeRev d) := (M.isNonLoopDart_iff_not_sameCycle d).mp hd
  have h1 : (deleteInvolution M.edgeRev d) (M.edgeRev d) = M.edgeRev d :=
    deleteInvolution_apply_partner M.involutive_edgeRev d
  have h2 : removeDart (deleteInvolution M.edgeRev d) (M.edgeRev d) ⟨d, (M.edgeRev_ne d).symm⟩ =
      ⟨d, (M.edgeRev_ne d).symm⟩ := by
    ext; rw [removeDart_apply_of_fix h1, deleteInvolution_apply_self]
  have hmul : orbitCount ((M.contractEdge d).edgeRev * (M.contractEdge d).rot) =
      orbitCount ((M.contractDartEquiv d).permCongr
        (removeDart (removeDart (M.edgeRev * M.rot) (M.edgeRev d))
          ⟨d, (M.edgeRev_ne d).symm⟩)) := by
    have heq : ((M.contractEdge d).edgeRev * (M.contractEdge d).rot :
        Perm {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}) =
      (M.contractDartEquiv d).permCongr
        (removeDart (removeDart (M.edgeRev * M.rot) (M.edgeRev d))
          ⟨d, (M.edgeRev_ne d).symm⟩) := by
      rw [M.edgeRev_contractEdge_eq_permCongr d]
      change (M.contractDartEquiv d).permCongr _ * (M.contractDartEquiv d).permCongr _ = _
      rw [← permCongr_mul, ← removeDart_mul_of_fix h2, ← removeDart_mul_of_fix h1,
        deleteInvolution_mul_contractRot M.involutive_edgeRev]
    exact congrArg orbitCount heq
  have hne1 : (M.edgeRev * M.rot) (M.edgeRev d) ≠ M.edgeRev d := by
    intro hfix
    rw [Perm.mul_apply] at hfix
    have hrot : M.rot (M.edgeRev d) = d := by
      simpa [M.edgeRev_apply_apply] using congrArg M.edgeRev hfix
    exact hnot (SameCycle.symm ⟨1, hrot⟩)
  have hne2 : removeDart (M.edgeRev * M.rot) (M.edgeRev d) ⟨d, (M.edgeRev_ne d).symm⟩ ≠
      ⟨d, (M.edgeRev_ne d).symm⟩ := by
    intro hfix
    have hv := (congrArg Subtype.val hfix).symm.trans
      (semiconj_val_removeDart (M.edgeRev * M.rot) (M.edgeRev d) ⟨d, (M.edgeRev_ne d).symm⟩)
    dsimp only at hv
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply] at hv
    have hrd_eq : M.rot d = d := by
      by_contra hrd_ne
      have h1' : M.edgeRev (M.rot d) ≠ M.edgeRev d := M.edgeRev.injective.ne hrd_ne
      by_cases h2' : M.edgeRev (M.rot d) = M.edgeRev (M.rot (M.edgeRev d))
      · exact (M.edgeRev_ne d).symm (M.rot.injective (M.edgeRev.injective h2'))
      · rw [swap_apply_of_ne_of_ne h1' h2'] at hv
        exact hnot ⟨1, by simpa [M.edgeRev_apply_apply] using congrArg M.edgeRev hv.symm⟩
    have hrr_eq : M.rot (M.edgeRev d) = M.edgeRev d := by
      rw [hrd_eq, swap_apply_left] at hv
      simpa [M.edgeRev_apply_apply] using congrArg M.edgeRev hv.symm
    exact hdeg ⟨hrd_eq, hrr_eq⟩
  rw [(M.contractEdge d).faceCount_eq_orbitCount_mul, M.faceCount_eq_orbitCount_mul, hmul,
    orbitCount_permCongr, orbitCount_removeDart_of_ne hne2, orbitCount_removeDart_of_ne hne1]

/-- Contracting a non-loop dart `d` whose endpoints do not form an isolated two-dart component
preserves `eulerChar`. -/
theorem eulerChar_contractEdge {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d)
    (hdeg : ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d)) :
    (M.contractEdge d).eulerChar = M.eulerChar := by
  have hv := vertexCount_contractEdge hd hdeg
  have he := M.edgeCount_contractEdge d
  have hf := faceCount_contractEdge hd hdeg
  rw [(M.contractEdge d).eulerChar_def, M.eulerChar_def]
  omega

/-- Contracting a non-loop dart `d` whose endpoints do not form an isolated two-dart component
preserves `genus`. -/
theorem genus_contractEdge {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d)
    (hdeg : ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d)) :
    (M.contractEdge d).genus = M.genus := by
  rw [(M.contractEdge d).genus_def, M.genus_def, eulerChar_contractEdge hd hdeg]

private theorem not_both_rot_fix_of_minDegreeThree {M : RibbonGraph.{u}} (d : M.D)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d) := fun ⟨h1, _⟩ ↦
  rot_ne_self_of_two_le_card (Nat.le_trans (by decide) (h3 (M.vertexOf d))) h1

/-- Under minimum vertex degree `≥ 3`, contracting a non-loop dart `d` decreases `vertexCount` by
`1`. -/
theorem vertexCount_contractEdge_of_minDegreeThree {M : RibbonGraph.{u}} {d : M.D}
    (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    (M.contractEdge d).vertexCount + 1 = M.vertexCount :=
  vertexCount_contractEdge hd (not_both_rot_fix_of_minDegreeThree d h3)

/-- Under minimum vertex degree `≥ 3`, contracting a non-loop dart `d` preserves `faceCount`. -/
theorem faceCount_contractEdge_of_minDegreeThree {M : RibbonGraph.{u}} {d : M.D}
    (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    (M.contractEdge d).faceCount = M.faceCount :=
  faceCount_contractEdge hd (not_both_rot_fix_of_minDegreeThree d h3)

/-- Under minimum vertex degree `≥ 3`, contracting a non-loop dart `d` preserves `eulerChar`. -/
theorem eulerChar_contractEdge_of_minDegreeThree {M : RibbonGraph.{u}} {d : M.D}
    (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    (M.contractEdge d).eulerChar = M.eulerChar :=
  eulerChar_contractEdge hd (not_both_rot_fix_of_minDegreeThree d h3)

/-- Under minimum vertex degree `≥ 3`, contracting a non-loop dart `d` preserves `genus`. -/
theorem genus_contractEdge_of_minDegreeThree {M : RibbonGraph.{u}} {d : M.D}
    (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    (M.contractEdge d).genus = M.genus :=
  genus_contractEdge hd (not_both_rot_fix_of_minDegreeThree d h3)

/-- **Connectedness preservation under non-loop edge contraction.** When `M` is connected and has
at least `2` edges, contracting any non-loop dart `d` yields a connected ribbon graph
`M.contractEdge d`. -/
theorem IsConnected.contractEdge {M : RibbonGraph.{u}} {d : M.D}
    (hconn : M.IsConnected) (hd : M.IsNonLoopDart d) (hE : 2 ≤ M.edgeCount) :
    (M.contractEdge d).IsConnected := by
  rw [(M.contractEdge d).isConnected_iff]
  obtain ⟨y₀, hy₀d, hy₀r⟩ := exists_dart_of_two_le_edgeCount d hE
  refine ⟨⟨⟨y₀, hy₀d, hy₀r⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  have hnot : ¬ M.rot.SameCycle d (M.edgeRev d) := (M.isNonLoopDart_iff_not_sameCycle d).mp hd
  obtain ⟨_, hp⟩ := M.isConnected_iff.mp hconn
  have hpre : IsPretransitive
      (Subgroup.closure {contractRot M.rot M.edgeRev d, deleteInvolution M.edgeRev d}) M.D :=
    isPretransitive_closure_contractRot_deleteInvolution hnot (M.monodromyGroup_def ▸ hp)
  let σ := contractRot M.rot M.edgeRev d
  let α' := deleteInvolution M.edgeRev d
  have hmerge : σ.SameCycle d (M.edgeRev d) := by
    dsimp only [σ]; rw [contractRot_def]
    exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (M.rot.injective.mem_periodicPts (M.edgeRev d)) hnot
  have hw₀ : ∃ w₀ : (M.contractEdge d).D, σ.SameCycle d w₀.1 := by
    have hnotboth : ¬ (M.rot d = d ∧ M.rot (M.edgeRev d) = M.edgeRev d) :=
      fun h ↦ not_both_singleton_rot_of_isConnected hconn hE h.1 h.2
    by_cases hrd : M.rot d = d
    · have hrr : M.rot (M.edgeRev d) ≠ M.edgeRev d := fun h ↦ hnotboth ⟨hrd, h⟩
      have hrrd : M.rot (M.edgeRev d) ≠ d := fun h ↦ hnot (SameCycle.symm ⟨1, h⟩)
      refine ⟨⟨M.rot (M.edgeRev d), hrrd, hrr⟩, hmerge.trans ⟨1, ?_⟩⟩
      dsimp only [σ]
      rw [zpow_one, contractRot_def, Perm.mul_apply, swap_apply_of_ne_of_ne hrrd hrr]
    · have hrdr : M.rot d ≠ M.edgeRev d := fun h ↦ hnot ⟨1, h⟩
      refine ⟨⟨M.rot d, hrd, hrdr⟩, ⟨1, ?_⟩⟩
      dsimp only [σ]
      rw [zpow_one, contractRot_def, Perm.mul_apply, swap_apply_of_ne_of_ne hrd hrdr]
  obtain ⟨w₀, hw₀_sc⟩ := hw₀
  set H := (M.contractEdge d).monodromyGroup
  let Q := orbitRel.Quotient H (M.contractEdge d).D
  let π : M.D → Q := fun z ↦
    if hz : z ≠ d ∧ z ≠ M.edgeRev d then
      Quotient.mk (orbitRel H (M.contractEdge d).D) ⟨z, hz⟩
    else
      Quotient.mk (orbitRel H (M.contractEdge d).D) w₀
  have hπ_sub : ∀ u : (M.contractEdge d).D,
      π u.1 = Quotient.mk (orbitRel H (M.contractEdge d).D) u := fun u ↦ by
    dsimp only [π]; rw [dite_eq_left_of_eq_true (eq_true u.2)]; rfl
  have hπ_d : π d = Quotient.mk (orbitRel H (M.contractEdge d).D) w₀ := by
    dsimp only [π]; rw [dite_eq_right_of_eq_false (eq_false fun h ↦ h.1 rfl)]
  have hπ_r : π (M.edgeRev d) = Quotient.mk (orbitRel H (M.contractEdge d).D) w₀ := by
    dsimp only [π]; rw [dite_eq_right_of_eq_false (eq_false fun h ↦ h.2 rfl)]
  have hrot_eq : ∀ u v : (M.contractEdge d).D, σ.SameCycle u.1 v.1 → π v.1 = π u.1 := by
    intro u v huv
    rw [hπ_sub u, hπ_sub v]
    obtain ⟨k, rfl⟩ := (M.sameCycle_rot_contractEdge_iff d u v).mpr huv
    exact Quotient.sound (mem_orbit_iff.mpr
      ⟨⟨(M.contractEdge d).rot ^ k, zpow_mem (M.contractEdge d).rot_mem_monodromyGroup k⟩, rfl⟩)
  have hπ_sameCycle : ∀ a b : M.D, σ.SameCycle a b → π a = π b := by
    intro a b hab
    by_cases ha : a ≠ d ∧ a ≠ M.edgeRev d
    · by_cases hb : b ≠ d ∧ b ≠ M.edgeRev d
      · exact (hrot_eq ⟨a, ha⟩ ⟨b, hb⟩ hab).symm
      · rcases (by tauto : b = d ∨ b = M.edgeRev d) with rfl | rfl
        · rw [hπ_d, ← hπ_sub w₀]; exact (hrot_eq ⟨a, ha⟩ w₀ (hab.trans hw₀_sc)).symm
        · rw [hπ_r, ← hπ_sub w₀]
          exact (hrot_eq ⟨a, ha⟩ w₀ (hab.trans (hmerge.symm.trans hw₀_sc))).symm
    · by_cases hb : b ≠ d ∧ b ≠ M.edgeRev d
      · rcases (by tauto : a = d ∨ a = M.edgeRev d) with rfl | rfl
        · rw [hπ_d, ← hπ_sub w₀]; exact hrot_eq ⟨b, hb⟩ w₀ (hab.symm.trans hw₀_sc)
        · rw [hπ_r, ← hπ_sub w₀]
          exact hrot_eq ⟨b, hb⟩ w₀ (hab.symm.trans (hmerge.symm.trans hw₀_sc))
      · have had : a = d ∨ a = M.edgeRev d := by tauto
        have hbd : b = d ∨ b = M.edgeRev d := by tauto
        rcases had with rfl | rfl <;> rcases hbd with rfl | rfl <;> simp [hπ_d, hπ_r]
  have hinv : ∀ g ∈ ({σ, α'} : Set (Perm M.D)), ∀ z : M.D, π (g z) = π z := by
    rintro g (rfl | rfl) z
    · exact (hπ_sameCycle z (σ z) ⟨1, rfl⟩).symm
    · by_cases hz : z ≠ d ∧ z ≠ M.edgeRev d
      · let u : (M.contractEdge d).D := ⟨z, hz⟩
        let v : (M.contractEdge d).D := (M.contractEdge d).edgeRev u
        have hv : v.1 = α' z := rfl
        rw [← hv, hπ_sub v, hπ_sub u]
        exact Quotient.sound (mem_orbit_iff.mpr
          ⟨⟨(M.contractEdge d).edgeRev, (M.contractEdge d).edgeRev_mem_monodromyGroup⟩, rfl⟩)
      · rcases (by tauto : z = d ∨ z = M.edgeRev d) with rfl | rfl
        · dsimp only [α']; rw [deleteInvolution_apply_self]
        · dsimp only [α']; rw [deleteInvolution_apply_partner M.involutive_edgeRev]
  have heq : π y.1 = π x.1 := apply_eq_apply_of_isPretransitive_closure hinv hpre y.1 x.1
  rw [hπ_sub y, hπ_sub x] at heq
  obtain ⟨g, hg⟩ := Quotient.exact heq
  exact ⟨g, hg⟩

/-- When `M` is connected and every vertex of `M` has degree at least `3`, `2 ≤ M.edgeCount` holds
automatically for every non-loop dart `d`, so `(M.contractEdge d).IsConnected`. -/
theorem IsConnected.contractEdge_of_minDegreeThree {M : RibbonGraph.{u}} {d : M.D}
    (hconn : M.IsConnected) (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v}) :
    (M.contractEdge d).IsConnected :=
  hconn.contractEdge hd (Nat.le_trans (by decide) (three_le_edgeCount_of_isNonLoopDart hd h3))

/-- **Boundary codimension step law.** If every vertex of `M` and every vertex of
`M.contractEdge d` has degree at least `3`, and `d` is a non-loop dart of `M`, then contracting
`{d, M.edgeRev d}` increases the trivalent codimension by `1`:
`(M.contractEdge d).trivalentCodim = M.trivalentCodim + 1`. -/
theorem trivalentCodim_contractEdge {M : RibbonGraph.{u}} {d : M.D} (hd : M.IsNonLoopDart d)
    (h3 : ∀ v : M.Vertex, 3 ≤ Fintype.card {x : M.D // M.vertexOf x = v})
    (h3' : ∀ v : (M.contractEdge d).Vertex,
      3 ≤ Fintype.card {x : (M.contractEdge d).D // (M.contractEdge d).vertexOf x = v}) :
    (M.contractEdge d).trivalentCodim = M.trivalentCodim + 1 := by
  have hcod1 := M.trivalentCodim_add_three_mul_vertexCount h3
  have hcod2 := (M.contractEdge d).trivalentCodim_add_three_mul_vertexCount h3'
  have hv := vertexCount_contractEdge_of_minDegreeThree hd h3
  have he := M.edgeCount_contractEdge d
  omega

end EdgeContraction

/-! ### 3. Concrete contraction witnesses on `Fin 6` and `Fin 4` -/

section ConcreteWitnesses

/-- The planar trivalent dipole (theta) ribbon graph on `Fin 6`, with two degree-`3` vertices
`{0, 1, 2}` and `{3, 4, 5}`, three parallel edges `{0, 5}`, `{1, 4}`, `{2, 3}`, three bigonal
faces, Euler characteristic `2`, genus `0`, and `trivalentCodim = 0`. -/
@[expose] def trivalentDipole : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := swap 0 1 * swap 1 2 * (swap 3 4 * swap 4 5)
  edgeRev := swap 0 5 * swap 1 4 * swap 2 3
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- `trivalentDipole` has `6` darts. -/
@[simp] theorem card_D_trivalentDipole : Fintype.card trivalentDipole.D = 6 := Fintype.card_fin 6

/-- `trivalentDipole` has `2` vertices. -/
@[simp] theorem vertexCount_trivalentDipole : trivalentDipole.vertexCount = 2 := by
  rw [trivalentDipole.vertexCount_def]; decide

/-- `trivalentDipole` has `3` edges. -/
@[simp] theorem edgeCount_trivalentDipole : trivalentDipole.edgeCount = 3 := by
  rw [trivalentDipole.edgeCount_def]; decide

/-- `trivalentDipole` has `3` faces. -/
@[simp] theorem faceCount_trivalentDipole : trivalentDipole.faceCount = 3 := by
  rw [trivalentDipole.faceCount_def]; decide

/-- `trivalentDipole` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_trivalentDipole : trivalentDipole.eulerChar = 2 := by
  rw [trivalentDipole.eulerChar_def, vertexCount_trivalentDipole, edgeCount_trivalentDipole,
    faceCount_trivalentDipole]; rfl

/-- `trivalentDipole` has genus `0`. -/
@[simp] theorem genus_trivalentDipole : trivalentDipole.genus = 0 := by
  rw [trivalentDipole.genus_def, eulerChar_trivalentDipole]; rfl

/-- Every vertex of `trivalentDipole` has degree `3`. -/
theorem vertexDegree_trivalentDipole (v : trivalentDipole.Vertex) :
    Fintype.card {d : trivalentDipole.D // trivalentDipole.vertexOf d = v} = 3 := by
  revert v; decide

/-- `trivalentDipole` has trivalent codimension `0`. -/
@[simp] theorem trivalentCodim_trivalentDipole : trivalentDipole.trivalentCodim = 0 := by
  rw [trivalentDipole.trivalentCodim_def]; decide

/-- `planarBouquet` has trivalent codimension `1` (single vertex of degree `4`). -/
@[simp] theorem trivalentCodim_planarBouquet : planarBouquet.trivalentCodim = 1 := by
  rw [planarBouquet.trivalentCodim_def]; decide

/-- Dart `2 : Fin 6` in `trivalentDipole` is a non-loop dart joining `{0, 1, 2}` to
`{3, 4, 5}`. -/
theorem isNonLoopDart_trivalentDipole_two : trivalentDipole.IsNonLoopDart (2 : Fin 6) := by
  change trivalentDipole.vertexOf (2 : Fin 6) ≠
    trivalentDipole.vertexOf (trivalentDipole.edgeRev (2 : Fin 6))
  decide

/-- Every dart in `planarBouquet` is a loop dart because `planarBouquet` has a single vertex. -/
theorem not_isNonLoopDart_planarBouquet (d : planarBouquet.D) :
    ¬ planarBouquet.IsNonLoopDart d := by
  rw [planarBouquet.isNonLoopDart_iff]; revert d; decide

/-- Contracting the non-loop dart `2 : Fin 6` of `trivalentDipole` produces a four-dart ribbon
graph whose single merged vertex has degree `4` and `trivalentCodim = 1`. -/
theorem trivalentCodim_contractEdge_trivalentDipole :
    (trivalentDipole.contractEdge (2 : Fin 6)).trivalentCodim = 1 := by
  have h3_orig : ∀ v : trivalentDipole.Vertex,
      3 ≤ Fintype.card {d : trivalentDipole.D // trivalentDipole.vertexOf d = v} :=
    fun v ↦ (vertexDegree_trivalentDipole v).ge
  have hcard : Fintype.card (trivalentDipole.contractEdge (2 : Fin 6)).D = 4 := by
    have h := trivalentDipole.card_D_contractEdge (2 : Fin 6)
    rw [card_D_trivalentDipole] at h; omega
  have hv : (trivalentDipole.contractEdge (2 : Fin 6)).vertexCount = 1 := by
    have h := vertexCount_contractEdge_of_minDegreeThree isNonLoopDart_trivalentDipole_two h3_orig
    rw [vertexCount_trivalentDipole] at h; omega
  have hsub : Subsingleton (trivalentDipole.contractEdge (2 : Fin 6)).Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← RibbonGraph.vertexCount_def, hv])
  have h3_contr : ∀ v : (trivalentDipole.contractEdge (2 : Fin 6)).Vertex,
      3 ≤ Fintype.card {x : (trivalentDipole.contractEdge (2 : Fin 6)).D //
        (trivalentDipole.contractEdge (2 : Fin 6)).vertexOf x = v} := fun v ↦ by
    have hall : Fintype.card {x : (trivalentDipole.contractEdge (2 : Fin 6)).D //
        (trivalentDipole.contractEdge (2 : Fin 6)).vertexOf x = v} =
        Fintype.card (trivalentDipole.contractEdge (2 : Fin 6)).D :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _)
    rw [hall, hcard]; decide
  rw [trivalentCodim_contractEdge isNonLoopDart_trivalentDipole_two h3_orig h3_contr,
    trivalentCodim_trivalentDipole]

/-- Non-vacuity and non-tautology of `RibbonGraph.IsNonLoopDart` on `[Nontrivial M.D]` ribbon
graphs. -/
theorem exists_nontrivial_isNonLoopDart_and_not :
    (∃ (M : RibbonGraph.{0}) (d : M.D), Nontrivial M.D ∧ M.IsNonLoopDart d) ∧
      (∃ (M : RibbonGraph.{0}) (d : M.D), Nontrivial M.D ∧ ¬ M.IsNonLoopDart d) :=
  ⟨⟨trivalentDipole, (2 : Fin 6),
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_trivalentDipole]; decide),
      isNonLoopDart_trivalentDipole_two⟩,
    ⟨planarBouquet, (0 : Fin 4),
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_planarBouquet]; decide),
      not_isNonLoopDart_planarBouquet (0 : Fin 4)⟩⟩

/-- Non-vacuity witness for the codimension-one contraction step law from `Fin 6` (`4` surviving
darts, `trivalentCodim` stepping from `0` to `1`). -/
theorem exists_nontrivial_trivalentCodim_step :
    ∃ (M : RibbonGraph.{0}) (d : M.D),
      Fintype.card M.D = 6 ∧
      Fintype.card (M.contractEdge d).D = 4 ∧
      M.IsNonLoopDart d ∧
      M.trivalentCodim = 0 ∧
      (M.contractEdge d).trivalentCodim = 1 :=
  ⟨trivalentDipole, (2 : Fin 6), card_D_trivalentDipole,
    by have h := trivalentDipole.card_D_contractEdge (2 : Fin 6)
       rw [card_D_trivalentDipole] at h; omega,
    isNonLoopDart_trivalentDipole_two,
    trivalentCodim_trivalentDipole,
    trivalentCodim_contractEdge_trivalentDipole⟩

end ConcreteWitnesses

end PaperLib.RibbonGraph
