/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.GuardedFragment.FormulaEncoding
public import PaperLib.Logic.NeighborhoodModal.Semantics

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Standard Translation from Modal Logic `K + U` to `GF²`

Constructs the variable-alternating two-variable guarded standard translation (`modalToGFAt`,
`modalToGF`) from multimodal logic `K + U` (`MultiModal.Formula Bool ℕ`) into the two-variable
equality-free Guarded Fragment `FirstOrder.Language.GFFormula GFArityLang (Fin 2)` under standard
Lean axioms.

Propositional atoms `p : ℕ` map to unary relation symbols `p + 1`, the active Kripke world domain is
relativized by unary guard symbol `0`, local necessity `□` (`false`) relativizes guarded universal
quantification along binary accessibility symbol `0` and the domain guard, and the universal
modality `[U]` (`true`) relativizes guarded universal quantification directly under the unary domain
guard. We prove syntactic well-guardedness, Kripke-to-relational equisatisfiability, and
deterministic polynomial-time Polish bit-chunk compilation.

## Main definitions

* `PaperLib.GuardedFragment.modalToGFAt`: variable-indexed (`v : Bool`) standard translation of
  `MultiModal.Formula Bool ℕ` into `FirstOrder.Language.GFFormula GFArityLang (Fin 2)`.
* `PaperLib.GuardedFragment.modalToGF`: rooted standard translation anchoring the initial world in
  the unary domain guard `R₀(x₀)`.
* `PaperLib.GuardedFragment.compileModalUTokens`: streaming pre-order Polish bit-chunk compiler from
  `K + U` token lists to `GF²` token lists.

## Main results

* `PaperLib.GuardedFragment.freeVars_modalToGFAt_subset`: `modalToGFAt v φ` has free variables
  contained in `{if v then 1 else 0}`.
* `PaperLib.GuardedFragment.wellGuarded_modalToGFAt`,
  `PaperLib.GuardedFragment.wellGuarded_modalToGF`:
  every translated formula is syntactically well-guarded.
* `PaperLib.GuardedFragment.isSatisfiable_modalToGF_iff`: `modalToGF φ` is satisfiable over
  `GFArityLang` if and only if `φ` is Kripke-satisfiable in `K + U`.
* `PaperLib.GuardedFragment.encodeTokens_modalToGF_eq`: exact agreement between
  `GFFormula.encodeTokens (modalToGF φ)` and `compileModalUTokens`.
* `PaperLib.GuardedFragment.computableInPolyTime_compileModalUTokens`: `compileModalUTokens` is
  computable in deterministic polynomial time under `Computability.encodeBitChunks`.

## References

* E. Grädel (1999), "On the Restraining Power of Guards", *Journal of Symbolic Logic* **64**(4),
  1719–1742.
* P. Blackburn, M. de Rijke, and Y. Venema (2001), *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science, Vol. 53, Cambridge University Press, Chapter 2 and Section 6.8.
-/

public section

namespace PaperLib.GuardedFragment

open Computability FirstOrder FirstOrder.Language PaperLib.ModelTheory.GuardedFragment

/-! ### Section 1: Two-Variable Guarded Standard Translation -/

/-- Binary variable selector mapping `true` to `1 : Fin 2` and `false` to `0 : Fin 2`. -/
def varOfBool (v : Bool) : Fin 2 :=
  if v then 1 else 0

/-- Definitional unfolding of `PaperLib.GuardedFragment.varOfBool`. -/
theorem varOfBool_def (v : Bool) : varOfBool v = if v then 1 else 0 := by rfl

private theorem varOfBool_not_ne (v : Bool) : varOfBool (!v) ≠ varOfBool v := by
  cases v
  · intro h
    have hv := congrArg Fin.val h
    simp [varOfBool] at hv
  · intro h
    have hv := congrArg Fin.val h
    simp [varOfBool] at hv

/-- Unary domain guard `R₀(x_v)` over `GFArityLang` and `Fin 2`. -/
def domGuard (v : Bool) : GFGuard GFArityLang (Fin 2) :=
  ⟨1, 0, fun _ ↦ varOfBool v⟩

/-- Definitional unfolding of `PaperLib.GuardedFragment.domGuard`. -/
theorem domGuard_def (v : Bool) :
    domGuard v = (⟨1, 0, fun _ ↦ varOfBool v⟩ : GFGuard GFArityLang (Fin 2)) := by
  rfl

/-- Unary domain atomic formula `R₀(x_v)` over `GFArityLang` and `Fin 2`. -/
def domAtom (v : Bool) : GFFormula GFArityLang (Fin 2) :=
  .rel (n := 1) 0 (fun _ ↦ varOfBool v)

/-- Definitional unfolding of `PaperLib.GuardedFragment.domAtom`. -/
theorem domAtom_def (v : Bool) :
    domAtom v = GFFormula.rel (L := GFArityLang) (n := 1) 0 (fun _ ↦ varOfBool v) := by
  rfl

/-- Directed binary variable pair `(x_v, x_{!v})` in `Fin 2 → Fin 2`. -/
def edgeTuple (v : Bool) (i : Fin 2) : Fin 2 :=
  if i.1 == 0 then varOfBool v else varOfBool (!v)

/-- Definitional unfolding of `PaperLib.GuardedFragment.edgeTuple`. -/
theorem edgeTuple_def (v : Bool) (i : Fin 2) :
    edgeTuple v i = if i.1 == 0 then varOfBool v else varOfBool (!v) := by
  rfl

/-- Binary accessibility guard `R₀(x_v, x_{!v})` over `GFArityLang` and `Fin 2`. -/
def edgeGuard (v : Bool) : GFGuard GFArityLang (Fin 2) :=
  ⟨2, 0, edgeTuple v⟩

/-- Definitional unfolding of `PaperLib.GuardedFragment.edgeGuard`. -/
theorem edgeGuard_def (v : Bool) :
    edgeGuard v = (⟨2, 0, edgeTuple v⟩ : GFGuard GFArityLang (Fin 2)) := by
  rfl

private theorem vars_domGuard (v : Bool) : (domGuard v).vars = {varOfBool v} := by
  ext x
  simp only [GFGuard.mem_vars, domGuard, Finset.mem_singleton]
  exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩

private theorem vars_edgeGuard (v : Bool) : (edgeGuard v).vars = Finset.univ := by
  ext x
  simp only [GFGuard.mem_vars, edgeGuard, Finset.mem_univ, iff_true]
  rcases x with ⟨x, hx⟩
  cases v
  · by_cases h0 : x = 0
    · refine ⟨0, ?_⟩
      subst h0
      rfl
    · have h1 : x = 1 := by omega
      refine ⟨1, ?_⟩
      subst h1
      rfl
  · by_cases h0 : x = 0
    · refine ⟨1, ?_⟩
      subst h0
      rfl
    · have h1 : x = 1 := by omega
      refine ⟨0, ?_⟩
      subst h1
      rfl

/-- Variable-alternating standard translation from `K + U` (`MultiModal.Formula Bool ℕ`) into the
two-variable Guarded Fragment over `GFArityLang`, anchored at variable `if v then 1 else 0`. -/
def modalToGFAt (v : Bool) : MultiModal.Formula Bool ℕ → GFFormula GFArityLang (Fin 2)
  | .bot => .not .top
  | .var p => .rel (n := 1) (p + 1) (fun _ ↦ varOfBool v)
  | .neg ψ => .not (modalToGFAt v ψ)
  | .and ψ₁ ψ₂ => .and (modalToGFAt v ψ₁) (modalToGFAt v ψ₂)
  | .box b ψ =>
      if b then
        GFFormula.forallGuarded {varOfBool (!v)} (domGuard (!v)) (modalToGFAt (!v) ψ)
      else
        GFFormula.forallGuarded {varOfBool (!v)} (edgeGuard v)
          ((domAtom (!v)).imp (modalToGFAt (!v) ψ))

/-- Rooted two-variable guarded translation of a `K + U` formula `φ`, conjoining the unary domain
guard `R₀(x₀)` with `modalToGFAt false φ`. -/
def modalToGF (φ : MultiModal.Formula Bool ℕ) : GFFormula GFArityLang (Fin 2) :=
  .and (domAtom false) (modalToGFAt false φ)

/-- `modalToGFAt` translates `bot` to `.not .top`. -/
@[simp]
theorem modalToGFAt_bot (v : Bool) : modalToGFAt v .bot = .not .top := by rfl

/-- `modalToGFAt` commutes with negation. -/
@[simp]
theorem modalToGFAt_neg (v : Bool) (ψ : MultiModal.Formula Bool ℕ) :
    modalToGFAt v (.neg ψ) = .not (modalToGFAt v ψ) := by rfl

/-- `modalToGFAt` commutes with conjunction. -/
@[simp]
theorem modalToGFAt_and (v : Bool) (ψ₁ ψ₂ : MultiModal.Formula Bool ℕ) :
    modalToGFAt v (.and ψ₁ ψ₂) = .and (modalToGFAt v ψ₁) (modalToGFAt v ψ₂) := by rfl

/-- Every subformula translation `modalToGFAt v φ` has free variables contained in `{if v then 1
else 0}`. -/
theorem freeVars_modalToGFAt_subset (v : Bool) (φ : MultiModal.Formula Bool ℕ) :
    (modalToGFAt v φ).freeVars ⊆ {if v then (1 : Fin 2) else 0} := by
  change (modalToGFAt v φ).freeVars ⊆ {varOfBool v}
  induction φ generalizing v with
  | bot =>
    simp [modalToGFAt]
  | var p =>
    intro x hx
    simp only [modalToGFAt, GFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨_, rfl⟩
    exact Finset.mem_singleton_self _
  | neg ψ ih =>
    simpa [modalToGFAt] using ih v
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [modalToGFAt, GFFormula.freeVars_and]
    exact Finset.union_subset (ih₁ v) (ih₂ v)
  | box b ψ ih =>
    cases b
    · simp only [modalToGFAt, Bool.false_eq_true, ↓reduceIte, GFFormula.freeVars_forallGuarded]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hne : x ≠ varOfBool (!v) := Finset.notMem_singleton.mp hx.2
      rcases x with ⟨x, hxlt⟩
      cases v
      · have hx1 : x ≠ 1 := fun h ↦ hne (Fin.ext h)
        have hx0 : x = 0 := by omega
        subst hx0
        exact Finset.mem_singleton_self _
      · have hx0 : x ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hx1 : x = 1 := by omega
        subst hx1
        exact Finset.mem_singleton_self _
    · simp only [modalToGFAt, ↓reduceIte, GFFormula.freeVars_forallGuarded, vars_domGuard]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp hx.1 with hg | hψ
      · exact False.elim (hx.2 hg)
      · exact False.elim (hx.2 (ih (!v) hψ))

/-- Every variable-indexed translation `modalToGFAt v φ` is syntactically well-guarded. -/
theorem wellGuarded_modalToGFAt (v : Bool) (φ : MultiModal.Formula Bool ℕ) :
    (modalToGFAt v φ).WellGuarded := by
  induction φ generalizing v with
  | bot =>
    simp [modalToGFAt]
  | var p =>
    simp [modalToGFAt]
  | neg ψ ih =>
    simpa [modalToGFAt] using ih v
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    exact ⟨ih₁ v, ih₂ v⟩
  | box b ψ ih =>
    cases b
    · simp only [modalToGFAt, Bool.false_eq_true, ↓reduceIte, GFFormula.forallGuarded_def,
        GFFormula.wellGuarded_not, GFFormula.wellGuarded_existsGuarded, GFFormula.freeVars_not,
        vars_edgeGuard]
      refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
      simp only [GFFormula.imp_def, GFFormula.wellGuarded_not, GFFormula.wellGuarded_and]
      exact ⟨GFFormula.wellGuarded_rel (L := GFArityLang) (Var := Fin 2) (n := 1) 0 _, ih (!v)⟩
    · simp only [modalToGFAt, ↓reduceIte, GFFormula.forallGuarded_def,
        GFFormula.wellGuarded_not, GFFormula.wellGuarded_existsGuarded, GFFormula.freeVars_not,
        vars_domGuard]
      exact ⟨freeVars_modalToGFAt_subset (!v) ψ, Finset.Subset.rfl, ih (!v)⟩

/-- The rooted translation `modalToGF φ` is syntactically well-guarded. -/
theorem wellGuarded_modalToGF (φ : MultiModal.Formula Bool ℕ) : (modalToGF φ).WellGuarded :=
  ⟨GFFormula.wellGuarded_rel (L := GFArityLang) (Var := Fin 2) (n := 1) 0 _,
    wellGuarded_modalToGFAt false φ⟩

/-! ### Section 2: Model Correspondence and Equisatisfiability -/

@[instance_reducible]
private def kripkeToGFStructure {W : Type} (R : W → W → Prop) (V : ℕ → Set W) :
    GFArityLang.Structure W where
  funMap f := PEmpty.elim f
  RelMap {n} r x :=
    match n, r with
    | 1, 0 => True
    | 1, p + 1 => x 0 ∈ V p
    | 2, 0 => R (x 0) (x 1)
    | _, _ => False

private theorem realize_kripkeToGFStructure_iff {W : Type} (R : W → W → Prop) (V : ℕ → Set W)
    (φ : MultiModal.Formula Bool ℕ) (v : Bool) (g : Fin 2 → W) :
    @GFFormula.Realize GFArityLang (Fin 2) W (kripkeToGFStructure R V) g (modalToGFAt v φ) ↔
      φ.KripkeSatisfies (fun b ↦ if b then Set.univ else {(u, u') | R u u'}) V
        (g (varOfBool v)) := by
  let _ : GFArityLang.Structure W := kripkeToGFStructure R V
  induction φ generalizing v g with
  | bot =>
    simp [modalToGFAt]
  | var p =>
    exact Iff.rfl
  | neg ψ ih =>
    simp only [modalToGFAt, GFFormula.realize_not, MultiModal.Formula.kripkeSatisfies_neg]
    exact not_congr (ih v g)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [modalToGFAt, GFFormula.realize_and, MultiModal.Formula.kripkeSatisfies_and]
    exact and_congr (ih₁ v g) (ih₂ v g)
  | box b ψ ih =>
    cases b
    · simp only [modalToGFAt, Bool.false_eq_true, ↓reduceIte, GFFormula.realize_forallGuarded,
        GFFormula.realize_imp, MultiModal.Formula.kripkeSatisfies_box, Set.mem_ofPred_eq]
      constructor
      · intro h u hR
        let g' : Fin 2 → W := fun z ↦ if z = varOfBool (!v) then u else g z
        have hg' : ∀ z ∉ ({varOfBool (!v)} : Finset (Fin 2)), g' z = g z := by
          intro z hz
          have hne : z ≠ varOfBool (!v) := Finset.notMem_singleton.mp hz
          simp [g', hne]
        have hG : (edgeGuard v).Realize g' := by
          change R (g' (edgeTuple v 0)) (g' (edgeTuple v 1))
          have h0 : g' (edgeTuple v 0) = g (varOfBool v) := by
            change g' (varOfBool v) = g (varOfBool v)
            simp [g', (varOfBool_not_ne v).symm]
          have h1 : g' (edgeTuple v 1) = u := by
            change g' (varOfBool (!v)) = u
            simp [g']
          rwa [h0, h1]
        have hDom : (domAtom (!v)).Realize g' := trivial
        have hψ := h g' hg' hG hDom
        have hgu : g' (varOfBool (!v)) = u := by simp [g']
        exact hgu ▸ (ih (!v) g').mp hψ
      · intro h g' hg' hG _
        have hgv : g' (varOfBool v) = g (varOfBool v) :=
          hg' (varOfBool v) (Finset.notMem_singleton.mpr (varOfBool_not_ne v).symm)
        have hR : R (g (varOfBool v)) (g' (varOfBool (!v))) := by
          change R (g' (edgeTuple v 0)) (g' (edgeTuple v 1)) at hG
          have he0 : edgeTuple v 0 = varOfBool v := rfl
          have he1 : edgeTuple v 1 = varOfBool (!v) := rfl
          rw [he0, he1, hgv] at hG
          exact hG
        exact (ih (!v) g').mpr (h (g' (varOfBool (!v))) hR)
    · simp only [modalToGFAt, ↓reduceIte, GFFormula.realize_forallGuarded,
        MultiModal.Formula.kripkeSatisfies_box, Set.mem_univ, forall_true_left]
      constructor
      · intro h u
        let g' : Fin 2 → W := fun z ↦ if z = varOfBool (!v) then u else g z
        have hg' : ∀ z ∉ ({varOfBool (!v)} : Finset (Fin 2)), g' z = g z := by
          intro z hz
          simp [g', Finset.notMem_singleton.mp hz]
        have hG : (domGuard (!v)).Realize g' := trivial
        have hψ := h g' hg' hG
        have hgu : g' (varOfBool (!v)) = u := by simp [g']
        exact hgu ▸ (ih (!v) g').mp hψ
      · intro h g' _ _
        exact (ih (!v) g').mpr (h (g' (varOfBool (!v))))

private theorem gfStructure_to_kripke_iff {M : Type} [GFArityLang.Structure M]
    (φ : MultiModal.Formula Bool ℕ) (v : Bool) (g : Fin 2 → M)
    (hD : (domAtom v).Realize g) :
    let W := {x : M // Structure.RelMap (L := GFArityLang) (n := 1) 0 (fun _ ↦ x)}
    let R : W → W → Prop := fun u u' ↦
      Structure.RelMap (L := GFArityLang) (n := 2) 0 (fun i ↦ if i.1 == 0 then u.1 else u'.1)
    let V : ℕ → Set W := fun p ↦
      {u : W | Structure.RelMap (L := GFArityLang) (n := 1) (p + 1) (fun _ ↦ u.1)}
    (modalToGFAt v φ).Realize g ↔
      φ.KripkeSatisfies (fun b ↦ if b then Set.univ else {(u, u') | R u u'}) V
        ⟨g (varOfBool v), hD⟩ := by
  intro W R V
  induction φ generalizing v g with
  | bot =>
    simp [modalToGFAt]
  | var p =>
    exact Iff.rfl
  | neg ψ ih =>
    simp only [modalToGFAt, GFFormula.realize_not, MultiModal.Formula.kripkeSatisfies_neg]
    exact not_congr (ih v g hD)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [modalToGFAt, GFFormula.realize_and, MultiModal.Formula.kripkeSatisfies_and]
    exact and_congr (ih₁ v g hD) (ih₂ v g hD)
  | box b ψ ih =>
    cases b
    · simp only [modalToGFAt, Bool.false_eq_true, ↓reduceIte, GFFormula.realize_forallGuarded,
        GFFormula.realize_imp, MultiModal.Formula.kripkeSatisfies_box, Set.mem_ofPred_eq]
      constructor
      · intro h u hR
        let g' : Fin 2 → M := fun z ↦ if z = varOfBool (!v) then u.1 else g z
        have hg' : ∀ z ∉ ({varOfBool (!v)} : Finset (Fin 2)), g' z = g z := by
          intro z hz
          simp [g', Finset.notMem_singleton.mp hz]
        have hgv : g' (varOfBool v) = g (varOfBool v) :=
          hg' (varOfBool v) (Finset.notMem_singleton.mpr (varOfBool_not_ne v).symm)
        have hgu : g' (varOfBool (!v)) = u.1 := by simp [g']
        have hG : (edgeGuard v).Realize g' := by
          change Structure.RelMap (L := GFArityLang) (n := 2) 0 (g' ∘ edgeTuple v)
          have hfun : (g' ∘ edgeTuple v) =
              (fun i : Fin 2 ↦ if i.1 == 0 then g (varOfBool v) else u.1) := by
            funext i
            rcases i with ⟨i, hi⟩
            by_cases hi0 : i = 0
            · subst hi0
              simpa [edgeTuple] using hgv
            · have hi1 : i = 1 := by omega
              subst hi1
              simpa [edgeTuple] using hgu
          rw [hfun]
          exact hR
        have hDom : (domAtom (!v)).Realize g' := by
          change Structure.RelMap (L := GFArityLang) (n := 1) 0 (fun _ ↦ g' (varOfBool (!v)))
          rw [hgu]
          exact u.2
        have hψ := (ih (!v) g' hDom).mp (h g' hg' hG hDom)
        have hsub : (⟨g' (varOfBool (!v)), hDom⟩ : W) = u := Subtype.ext hgu
        rwa [hsub] at hψ
      · intro h g' hg' hG hDom
        have hgv : g' (varOfBool v) = g (varOfBool v) :=
          hg' (varOfBool v) (Finset.notMem_singleton.mpr (varOfBool_not_ne v).symm)
        let u : W := ⟨g' (varOfBool (!v)), hDom⟩
        have hR : R ⟨g (varOfBool v), hD⟩ u := by
          change Structure.RelMap (L := GFArityLang) (n := 2) 0 (g' ∘ edgeTuple v) at hG
          have hfun : (g' ∘ edgeTuple v) =
              (fun i : Fin 2 ↦ if i.1 == 0 then g (varOfBool v) else u.1) := by
            funext i
            rcases i with ⟨i, hi⟩
            by_cases hi0 : i = 0
            · subst hi0
              simpa [edgeTuple] using hgv
            · have hi1 : i = 1 := by omega
              subst hi1
              rfl
          rwa [hfun] at hG
        exact (ih (!v) g' hDom).mpr (h u hR)
    · simp only [modalToGFAt, ↓reduceIte, GFFormula.realize_forallGuarded,
        MultiModal.Formula.kripkeSatisfies_box, Set.mem_univ, forall_true_left]
      constructor
      · intro h u
        let g' : Fin 2 → M := fun z ↦ if z = varOfBool (!v) then u.1 else g z
        have hg' : ∀ z ∉ ({varOfBool (!v)} : Finset (Fin 2)), g' z = g z := by
          intro z hz
          simp [g', Finset.notMem_singleton.mp hz]
        have hgu : g' (varOfBool (!v)) = u.1 := by simp [g']
        have hG : (domGuard (!v)).Realize g' := by
          change Structure.RelMap (L := GFArityLang) (n := 1) 0 (fun _ ↦ g' (varOfBool (!v)))
          rw [hgu]
          exact u.2
        have hDom : (domAtom (!v)).Realize g' := hG
        have hψ := (ih (!v) g' hDom).mp (h g' hg' hG)
        have hsub : (⟨g' (varOfBool (!v)), hDom⟩ : W) = u := Subtype.ext hgu
        rwa [hsub] at hψ
      · intro h g' _ hG
        have hDom : (domAtom (!v)).Realize g' := hG
        exact (ih (!v) g' hDom).mpr (h ⟨g' (varOfBool (!v)), hDom⟩)

/-- **Equisatisfiability of `modalToGF`**: a `K + U` formula `φ` is Kripke-satisfiable if and only
if its guarded two-variable translation `modalToGF φ` is satisfiable over `GFArityLang`. -/
theorem isSatisfiable_modalToGF_iff (φ : MultiModal.Formula Bool ℕ) :
    (modalToGF φ).IsSatisfiable ↔
      ∃ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W),
        φ.KripkeSatisfies (fun b ↦ if b then Set.univ else {(u, v) | R u v}) V w := by
  constructor
  · rintro ⟨M, instM, _, g, hD, hφ⟩
    let _ : GFArityLang.Structure M := instM
    refine ⟨{x : M // Structure.RelMap (L := GFArityLang) (n := 1) 0 (fun _ ↦ x)},
      fun u u' ↦
        Structure.RelMap (L := GFArityLang) (n := 2) 0 (fun i ↦ if i.1 == 0 then u.1 else u'.1),
      fun p ↦ {u | Structure.RelMap (L := GFArityLang) (n := 1) (p + 1) (fun _ ↦ u.1)},
      ⟨g 0, hD⟩, ?_⟩
    exact (gfStructure_to_kripke_iff φ false g hD).mp hφ
  · rintro ⟨W, R, V, w, hw⟩
    refine ⟨W, kripkeToGFStructure R V, ⟨w⟩, fun _ ↦ w, trivial, ?_⟩
    exact (realize_kripkeToGFStructure_iff R V φ false (fun _ ↦ w)).mpr hw

/-! ### Section 3: Polynomial-Time Polish Bit-Chunk Compilation -/

/-- Single-token transition of the modal-depth variable-parity stack during pre-order Polish
compilation of a `K + U` formula. -/
def parityStackStep (tok stk : List Bool) : List Bool :=
  if tok.getD 0 false then
    (!(stk.headD false)) :: stk.tail
  else if tok.getD 1 false then
    if tok.getD 2 false then
      stk.headD false :: stk
    else
      stk
  else
    stk.tail

/-- Definitional unfolding of `PaperLib.GuardedFragment.parityStackStep`. -/
theorem parityStackStep_def (tok stk : List Bool) :
    parityStackStep tok stk =
      if tok.getD 0 false then
        (!(stk.headD false)) :: stk.tail
      else if tok.getD 1 false then
        if tok.getD 2 false then stk.headD false :: stk else stk
      else
        stk.tail := by
  rfl

private theorem parityStackStep_length_le (tok stk : List Bool) :
    (parityStackStep tok stk).length ≤ stk.length + 1 := by
  dsimp only [parityStackStep]
  split_ifs
  · simp only [List.length_cons, List.length_tail]
    omega
  · simp
  · omega
  · simp only [List.length_tail]
    omega

private theorem tail_three_eq_drop_three (L : List Bool) : L.tail.tail.tail = L.drop 3 := by
  cases L with
  | nil => rfl
  | cons _ L₁ =>
    cases L₁ with
    | nil => rfl
    | cons _ L₂ =>
      cases L₂ with
      | nil => rfl
      | cons _ _ => rfl

/-- Polish `GF²` bit-chunk fragment emitted for a single `K + U` token `tok` at active variable
parity `v`. -/
def emitModalTokenChunks (tok : List Bool) (v : Bool) : List (List Bool) :=
  if tok.getD 0 false then
    if tok.getD 2 false then
      ([false, true, false] ::
        (GFFormula.encodeTokens
          (GFFormula.existsGuarded {varOfBool (!v)} (domGuard (!v)) .top)).take 1) ++
        [ [false, true, false] ]
    else
      ([false, true, false] ::
        (GFFormula.encodeTokens
          (GFFormula.existsGuarded {varOfBool (!v)} (edgeGuard v) .top)).take 1) ++
        [ [false, true, false], [false, true, false], [false, true, true] ] ++
        GFFormula.encodeTokens (domAtom (!v)) ++
        [ [false, true, false] ]
  else if tok.getD 1 false then
    if tok.getD 2 false then
      [ [false, true, true] ]
    else
      [ [false, true, false] ]
  else if tok.getD 2 false then
    (([false, false, true] ++ encodeBitChunks
      [encodeBinaryNat 1, encodeBinaryNat (natOfBits (tok.drop 3) + 1),
        encodeBinaryNat (if v then 1 else 0)]) : List Bool) :: []
  else
    [ [false, true, false], [false, false, false] ]

/-- Definitional unfolding of `PaperLib.GuardedFragment.emitModalTokenChunks`. -/
theorem emitModalTokenChunks_def (tok : List Bool) (v : Bool) :
    emitModalTokenChunks tok v =
      if tok.getD 0 false then
        if tok.getD 2 false then
          ([false, true, false] ::
            (GFFormula.encodeTokens
              (GFFormula.existsGuarded {varOfBool (!v)} (domGuard (!v)) .top)).take 1) ++
            [ [false, true, false] ]
        else
          ([false, true, false] ::
            (GFFormula.encodeTokens
              (GFFormula.existsGuarded {varOfBool (!v)} (edgeGuard v) .top)).take 1) ++
            [ [false, true, false], [false, true, false], [false, true, true] ] ++
            GFFormula.encodeTokens (domAtom (!v)) ++
            [ [false, true, false] ]
      else if tok.getD 1 false then
        if tok.getD 2 false then [ [false, true, true] ] else [ [false, true, false] ]
      else if tok.getD 2 false then
        (([false, false, true] ++ encodeBitChunks
          [encodeBinaryNat 1, encodeBinaryNat (natOfBits (tok.drop 3) + 1),
            encodeBinaryNat (if v then 1 else 0)]) : List Bool) :: []
      else
        [ [false, true, false], [false, false, false] ] := by
  rfl

/-- Streaming Polish bit-chunk compiler transforming the pre-order token list of a `K + U` formula
into `GFFormula.encodeTokens (modalToGF φ)`. -/
def compileModalUTokens (xss : List (List Bool)) : List (List Bool) :=
  [false, true, true] :: GFFormula.encodeTokens (domAtom false) ++
    (List.range xss.length).flatMap fun i ↦
      let stk := iterUnary
        (fun q : (List (List Bool) × ℕ) × List Bool ↦
          parityStackStep (q.1.1.getD q.1.2 []) q.2)
        (fun _ ↦ [false]) xss i
      emitModalTokenChunks (xss.getD i []) (stk.headD false)

private theorem modalTok_run_correct
    (tokOf : MultiModal.Formula Bool ℕ → List (List Bool))
    (hbot : tokOf .bot = [ [false, false, false] ])
    (hvar : ∀ p, tokOf (.var p) = [ [false, false, true] ++ encodeBinaryNat p])
    (hneg : ∀ ψ, tokOf (.neg ψ) = [false, true, false] :: tokOf ψ)
    (hand : ∀ ψ₁ ψ₂, tokOf (.and ψ₁ ψ₂) = [false, true, true] :: (tokOf ψ₁ ++ tokOf ψ₂))
    (hbox : ∀ b ψ, tokOf (.box b ψ) = [true, false, b] :: tokOf ψ)
    (φ : MultiModal.Formula Bool ℕ) (v : Bool) (stk : List Bool)
    (pre suf : List (List Bool)) (initStk : List Bool)
    (hpre : iterUnary
      (fun q : (List (List Bool) × ℕ) × List Bool ↦
        parityStackStep (q.1.1.getD q.1.2 []) q.2)
      (fun _ ↦ initStk) (pre ++ tokOf φ ++ suf) pre.length = v :: stk) :
    let full := pre ++ tokOf φ ++ suf
    let stepFn := fun q : (List (List Bool) × ℕ) × List Bool ↦
      parityStackStep (q.1.1.getD q.1.2 []) q.2
    iterUnary stepFn (fun _ ↦ initStk) full (pre.length + (tokOf φ).length) = stk ∧
      ((List.range (tokOf φ).length).flatMap fun j ↦
        emitModalTokenChunks (full.getD (pre.length + j) [])
          ((iterUnary stepFn (fun _ ↦ initStk) full (pre.length + j)).headD false)) =
      GFFormula.encodeTokens (modalToGFAt v φ) := by
  induction φ generalizing v stk pre suf with
  | bot =>
    dsimp only
    rw [hbot] at hpre ⊢
    have hget : (pre ++ [ [false, false, false] ] ++ suf).getD pre.length [] =
        [false, false, false] := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    refine ⟨?_, ?_⟩
    · simp only [List.length_singleton]
      rw [iterUnary_succ, hpre, hget]
      rfl
    · simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.add_zero, hpre, List.headD_cons, hget]
      simp [emitModalTokenChunks, modalToGFAt, GFFormula.encodeTokens_not,
        GFFormula.encodeTokens_top]
  | var p =>
    dsimp only
    let c := [false, false, true] ++ encodeBinaryNat p
    have hvar' : tokOf (.var p) = [c] := hvar p
    rw [hvar'] at hpre ⊢
    have hget : (pre ++ [c] ++ suf).getD pre.length [] = c := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    refine ⟨?_, ?_⟩
    · simp only [List.length_singleton]
      rw [iterUnary_succ, hpre, hget]
      rfl
    · simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.add_zero, hpre, List.headD_cons, hget]
      cases v
      · simp [c, emitModalTokenChunks, modalToGFAt, varOfBool, GFFormula.encodeTokens_rel,
          List.finRange_succ, List.finRange_zero, natOfBits_encodeBinaryNat]
      · simp [c, emitModalTokenChunks, modalToGFAt, varOfBool, GFFormula.encodeTokens_rel,
          List.finRange_succ, List.finRange_zero, natOfBits_encodeBinaryNat]
  | neg ψ ih =>
    dsimp only
    rw [hneg ψ] at hpre ⊢
    let c : List Bool := [false, true, false]
    have hfull : pre ++ (c :: tokOf ψ) ++ suf = (pre ++ [c]) ++ tokOf ψ ++ suf := by
      simp [List.append_assoc]
    have hget0 : (pre ++ (c :: tokOf ψ) ++ suf).getD pre.length [] = c := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hpre' : iterUnary
        (fun q : (List (List Bool) × ℕ) × List Bool ↦
          parityStackStep (q.1.1.getD q.1.2 []) q.2)
        (fun _ ↦ initStk) ((pre ++ [c]) ++ tokOf ψ ++ suf) (pre ++ [c]).length = v :: stk := by
      rw [← hfull, List.length_append, List.length_singleton, iterUnary_succ, hpre, hget0]
      rfl
    obtain ⟨hend, hout⟩ := ih v stk (pre ++ [c]) suf hpre'
    rw [← hfull] at hend hout
    refine ⟨?_, ?_⟩
    · simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hend
    · rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero, hpre,
        List.headD_cons, hget0, List.flatMap_map]
      have htail_eq :
          (List.flatMap
            (fun x ↦ emitModalTokenChunks
              ((pre ++ (c :: tokOf ψ) ++ suf).getD (pre.length + (x + 1)) [])
              ((iterUnary
                (fun q : (List (List Bool) × ℕ) × List Bool ↦
                  parityStackStep (q.1.1.getD q.1.2 []) q.2)
                (fun _ ↦ initStk) (pre ++ (c :: tokOf ψ) ++ suf)
                (pre.length + (x + 1))).headD false))
            (List.range (tokOf ψ).length)) =
          GFFormula.encodeTokens (modalToGFAt v ψ) := by
        have hidx : ∀ x, pre.length + (x + 1) = (pre ++ [c]).length + x := by
          intro x
          simp only [List.length_append, List.length_singleton]
          omega
        simpa only [hidx] using hout
      rw [htail_eq]
      simp [c, emitModalTokenChunks, modalToGFAt, GFFormula.encodeTokens_not]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only
    rw [hand ψ₁ ψ₂] at hpre ⊢
    let c : List Bool := [false, true, true]
    have hfull₁ :
        pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf =
          (pre ++ [c]) ++ tokOf ψ₁ ++ (tokOf ψ₂ ++ suf) := by
      simp [List.append_assoc]
    have hget0 : (pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf).getD pre.length [] = c := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hpre₁ : iterUnary
        (fun q : (List (List Bool) × ℕ) × List Bool ↦
          parityStackStep (q.1.1.getD q.1.2 []) q.2)
        (fun _ ↦ initStk) ((pre ++ [c]) ++ tokOf ψ₁ ++ (tokOf ψ₂ ++ suf))
          (pre ++ [c]).length = v :: v :: stk := by
      rw [← hfull₁, List.length_append, List.length_singleton, iterUnary_succ, hpre, hget0]
      rfl
    obtain ⟨hend₁, hout₁⟩ := ih₁ v (v :: stk) (pre ++ [c]) (tokOf ψ₂ ++ suf) hpre₁
    have hfull₂ :
        (pre ++ [c]) ++ tokOf ψ₁ ++ (tokOf ψ₂ ++ suf) =
          (pre ++ [c] ++ tokOf ψ₁) ++ tokOf ψ₂ ++ suf := by
      simp [List.append_assoc]
    have hpre₂ : iterUnary
        (fun q : (List (List Bool) × ℕ) × List Bool ↦
          parityStackStep (q.1.1.getD q.1.2 []) q.2)
        (fun _ ↦ initStk) ((pre ++ [c] ++ tokOf ψ₁) ++ tokOf ψ₂ ++ suf)
          (pre ++ [c] ++ tokOf ψ₁).length = v :: stk := by
      rw [← hfull₂]
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hend₁
    obtain ⟨hend₂, hout₂⟩ := ih₂ v stk (pre ++ [c] ++ tokOf ψ₁) suf hpre₂
    rw [← hfull₂, ← hfull₁] at hend₂ hout₂
    rw [← hfull₁] at hout₁
    refine ⟨?_, ?_⟩
    · simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hend₂
    · rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero, hpre,
        List.headD_cons, hget0, List.flatMap_map, List.length_append, List.range_add,
        List.flatMap_append, List.flatMap_map]
      have h₁ :
          List.flatMap
            (fun x ↦ emitModalTokenChunks
              ((pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf).getD (pre.length + (x + 1)) [])
              ((iterUnary
                (fun q : (List (List Bool) × ℕ) × List Bool ↦
                  parityStackStep (q.1.1.getD q.1.2 []) q.2)
                (fun _ ↦ initStk) (pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf)
                (pre.length + (x + 1))).headD false))
            (List.range (tokOf ψ₁).length) =
          GFFormula.encodeTokens (modalToGFAt v ψ₁) := by
        have hidx : ∀ x, pre.length + (x + 1) = (pre ++ [c]).length + x := by
          intro x
          simp only [List.length_append, List.length_singleton]
          omega
        simpa only [hidx] using hout₁
      have h₂ :
          List.flatMap
            (fun x ↦ emitModalTokenChunks
              ((pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf).getD
                (pre.length + ((tokOf ψ₁).length + x + 1)) [])
              ((iterUnary
                (fun q : (List (List Bool) × ℕ) × List Bool ↦
                  parityStackStep (q.1.1.getD q.1.2 []) q.2)
                (fun _ ↦ initStk) (pre ++ (c :: (tokOf ψ₁ ++ tokOf ψ₂)) ++ suf)
                (pre.length + ((tokOf ψ₁).length + x + 1))).headD false))
            (List.range (tokOf ψ₂).length) =
          GFFormula.encodeTokens (modalToGFAt v ψ₂) := by
        have hidx : ∀ x, pre.length + ((tokOf ψ₁).length + x + 1) =
            (pre ++ [c] ++ tokOf ψ₁).length + x := by
          intro x
          simp only [List.length_append, List.length_singleton]
          omega
        simpa only [hidx] using hout₂
      rw [h₁, h₂]
      simp [c, emitModalTokenChunks, modalToGFAt, GFFormula.encodeTokens_and]
  | box b ψ ih =>
    dsimp only
    rw [hbox b ψ] at hpre ⊢
    let c : List Bool := [true, false, b]
    have hfull : pre ++ (c :: tokOf ψ) ++ suf = (pre ++ [c]) ++ tokOf ψ ++ suf := by
      simp [List.append_assoc]
    have hget0 : (pre ++ (c :: tokOf ψ) ++ suf).getD pre.length [] = c := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hpre' : iterUnary
        (fun q : (List (List Bool) × ℕ) × List Bool ↦
          parityStackStep (q.1.1.getD q.1.2 []) q.2)
        (fun _ ↦ initStk) ((pre ++ [c]) ++ tokOf ψ ++ suf) (pre ++ [c]).length =
          (!v) :: stk := by
      rw [← hfull, List.length_append, List.length_singleton, iterUnary_succ, hpre, hget0]
      rfl
    obtain ⟨hend, hout⟩ := ih (!v) stk (pre ++ [c]) suf hpre'
    rw [← hfull] at hend hout
    refine ⟨?_, ?_⟩
    · simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hend
    · rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero, hpre,
        List.headD_cons, hget0, List.flatMap_map]
      have htail_eq :
          List.flatMap
            (fun x ↦ emitModalTokenChunks
              ((pre ++ (c :: tokOf ψ) ++ suf).getD (pre.length + (x + 1)) [])
              ((iterUnary
                (fun q : (List (List Bool) × ℕ) × List Bool ↦
                  parityStackStep (q.1.1.getD q.1.2 []) q.2)
                (fun _ ↦ initStk) (pre ++ (c :: tokOf ψ) ++ suf)
                (pre.length + (x + 1))).headD false))
            (List.range (tokOf ψ).length) =
          GFFormula.encodeTokens (modalToGFAt (!v) ψ) := by
        have hidx : ∀ x, pre.length + (x + 1) = (pre ++ [c]).length + x := by
          intro x
          simp only [List.length_append, List.length_singleton]
          omega
        simpa only [hidx] using hout
      rw [htail_eq]
      cases b
      · simp [c, emitModalTokenChunks, modalToGFAt, GFFormula.forallGuarded_def,
          GFFormula.imp_def, GFFormula.encodeTokens_not, GFFormula.encodeTokens_existsGuarded,
          GFFormula.encodeTokens_and, GFFormula.encodeTokens_top, List.append_assoc]
      · simp [c, emitModalTokenChunks, modalToGFAt, GFFormula.forallGuarded_def,
          GFFormula.encodeTokens_not, GFFormula.encodeTokens_existsGuarded,
          GFFormula.encodeTokens_top, List.append_assoc]

/-- Exact token-level correctness of `compileModalUTokens` on any pre-order `K + U` token
representation matching `MultiModal.Formula.encodeModalUTokens`. -/
theorem encodeTokens_modalToGF_eq
    (tokOf : MultiModal.Formula Bool ℕ → List (List Bool))
    (hbot : tokOf .bot = [ [false, false, false] ])
    (hvar : ∀ p, tokOf (.var p) = [ [false, false, true] ++ encodeBinaryNat p])
    (hneg : ∀ ψ, tokOf (.neg ψ) = [false, true, false] :: tokOf ψ)
    (hand : ∀ ψ₁ ψ₂, tokOf (.and ψ₁ ψ₂) = [false, true, true] :: (tokOf ψ₁ ++ tokOf ψ₂))
    (hbox : ∀ b ψ, tokOf (.box b ψ) = [true, false, b] :: tokOf ψ)
    (φ : MultiModal.Formula Bool ℕ) :
    compileModalUTokens (tokOf φ) = GFFormula.encodeTokens (modalToGF φ) := by
  have hmain := (modalTok_run_correct tokOf hbot hvar hneg hand hbox φ false [] [] [] [false]
    (by simp)).2
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hmain
  rw [compileModalUTokens, hmain, modalToGF, GFFormula.encodeTokens_and]
  simp [List.cons_append]

/-- `compileModalUTokens` is computable in deterministic polynomial time under
`Computability.encodeBitChunks`. -/
theorem computableInPolyTime_compileModalUTokens :
    ComputableInPolyTime encodeBitChunks encodeBitChunks compileModalUTokens := by
  let encP := encodeProdList encodeBitChunks unaryUnit
  let encS := encodeProdList encP (id : List Bool → List Bool)
  have hstepTok : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (List (List Bool) × ℕ) × List Bool ↦ q.1.1.getD q.1.2 []) :=
    (computableInPolyTime_fst _ _).comp computableInPolyTime_bitChunks_getD
  have hstk : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (List (List Bool) × ℕ) × List Bool ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hb0 := (hstepTok.prodMk (computableInPolyTime_const encS unaryUnit 0)).comp
    computableInPolyTime_list_getD
  have hb1 := (hstepTok.prodMk (computableInPolyTime_const encS unaryUnit 1)).comp
    computableInPolyTime_list_getD
  have hb2 := (hstepTok.prodMk (computableInPolyTime_const encS unaryUnit 2)).comp
    computableInPolyTime_list_getD
  have hhd := hstk.comp computableInPolyTime_list_headD
  have htl := hstk.comp computableInPolyTime_list_tail
  have hBoxS := (hhd.not.prodMk htl).comp computableInPolyTime_list_cons
  have hAndS := (hhd.prodMk hstk).comp computableInPolyTime_list_cons
  let pStep : (List (List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ parityStackStep (q.1.1.getD q.1.2 []) q.2
  have hpStep : ComputableInPolyTime encS (id : List Bool → List Bool) pStep :=
    (ComputableInPolyTime.ite hb0 hBoxS
      (ComputableInPolyTime.ite hb1
        (ComputableInPolyTime.ite hb2 hAndS hstk) htl)).of_eq fun _ ↦ rfl
  let encStep2 := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
  have hpStepLift : ComputableInPolyTime encStep2 (id : List Bool → List Bool)
      (fun r : ((List (List Bool) × ℕ) × ℕ) × List Bool ↦
        parityStackStep (r.1.1.1.getD r.1.2 []) r.2) := by
    have h1 : ComputableInPolyTime encStep2 encodeBitChunks (fun r ↦ r.1.1.1) :=
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
        (computableInPolyTime_fst _ _)
    have h2 : ComputableInPolyTime encStep2 unaryUnit (fun r ↦ r.1.2) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
    have h3 : ComputableInPolyTime encStep2 (id : List Bool → List Bool) (fun r ↦ r.2) :=
      computableInPolyTime_snd _ _
    exact ((h1.prodMk h2).prodMk h3).comp hpStep
  have hlenBound : ∀ (p : List (List Bool) × ℕ) (j : ℕ),
      (iterUnary
        (fun r : ((List (List Bool) × ℕ) × ℕ) × List Bool ↦
          parityStackStep (r.1.1.1.getD r.1.2 []) r.2)
        (fun _ ↦ [false]) p j).length ≤ j + 1 := by
    intro p j
    induction j with
    | zero =>
      simp
    | succ j ih =>
      rw [iterUnary_succ]
      exact (parityStackStep_length_le _ _).trans (Nat.succ_le_succ ih)
  have hIterAt : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦
        iterUnary pStep (fun _ ↦ [false]) p.1 p.2) := by
    have hraw := (computableInPolyTime_snd encodeBitChunks unaryUnit).iterate_unary
      (computableInPolyTime_const encP (id : List Bool → List Bool) [false])
      hpStepLift (Polynomial.X + Polynomial.C 1) fun p j hj ↦ by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          length_encodeProdList, length_unaryUnit]
        have hle := hlenBound p j
        omega
    refine hraw.of_eq fun p ↦ ?_
    have heq : ∀ j,
        iterUnary
          (fun r : ((List (List Bool) × ℕ) × ℕ) × List Bool ↦
            parityStackStep (r.1.1.1.getD r.1.2 []) r.2)
          (fun _ ↦ [false]) p j =
        iterUnary pStep (fun _ ↦ [false]) p.1 j := by
      intro j
      induction j with
      | zero =>
        simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ, iterUnary_succ, ih]
    exact heq p.2
  have hvAt : ComputableInPolyTime encP encodeBool
      (fun p : List (List Bool) × ℕ ↦
        (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false) :=
    hIterAt.comp computableInPolyTime_list_headD
  have htokAt : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦ p.1.getD p.2 []) :=
    computableInPolyTime_bitChunks_getD
  have hdrop3 : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦ ((p.1.getD p.2 []).tail.tail.tail)) :=
    ((htokAt.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_tail
  have hnatP : ComputableInPolyTime encP encodeBinaryNat
      (fun p : List (List Bool) × ℕ ↦ natOfBits ((p.1.getD p.2 []).drop 3)) := by
    have hstrip := hdrop3.comp
      (computableInPolyTime_stripTrailingFalse.reencode fun L ↦
        (stripTrailingFalse_eq_encodeBinaryNat L).symm)
    refine hstrip.of_eq fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [tail_three_eq_drop_three]
  have hp1Bits : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦
        encodeBinaryNat (natOfBits ((p.1.getD p.2 []).drop 3) + 1)) :=
    ((hnatP.prodMk (computableInPolyTime_const encP encodeBinaryNat 1)).comp
      computableInPolyTime_add_binary).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hvBits : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦
        encodeBinaryNat (if (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
          then 1 else 0)) :=
    (ComputableInPolyTime.ite hvAt
      (computableInPolyTime_const encP (id : List Bool → List Bool) (encodeBinaryNat 1))
      (computableInPolyTime_const encP (id : List Bool → List Bool) (encodeBinaryNat 0))).of_eq
      fun p ↦ by
        cases (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
        · rfl
        · rfl
  have hpayChunks : ComputableInPolyTime encP encodeBitChunks
      (fun p : List (List Bool) × ℕ ↦
        [encodeBinaryNat 1,
          encodeBinaryNat (natOfBits ((p.1.getD p.2 []).drop 3) + 1),
          encodeBinaryNat (if (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
            then 1 else 0)]) := by
    have h3 := (hvBits.prodMk (computableInPolyTime_const encP encodeBitChunks [])).comp
      computableInPolyTime_bitChunks_cons
    have h2 := (hp1Bits.prodMk h3).comp computableInPolyTime_bitChunks_cons
    exact ((computableInPolyTime_const encP (id : List Bool → List Bool)
      (encodeBinaryNat 1)).prodMk h2).comp computableInPolyTime_bitChunks_cons
  have hpayBits : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦
        [false, false, true] ++ encodeBitChunks
          [encodeBinaryNat 1,
            encodeBinaryNat (natOfBits ((p.1.getD p.2 []).drop 3) + 1),
            encodeBinaryNat (if (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
              then 1 else 0)]) :=
    ((computableInPolyTime_const encP (id : List Bool → List Bool) [false, false, true]).prodMk
      (hpayChunks.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
        fun _ ↦ rfl))).comp computableInPolyTime_list_append
  have hvarEmit : ComputableInPolyTime encP encodeBitChunks
      (fun p : List (List Bool) × ℕ ↦
        (([false, false, true] ++ encodeBitChunks
          [encodeBinaryNat 1,
            encodeBinaryNat (natOfBits ((p.1.getD p.2 []).drop 3) + 1),
            encodeBinaryNat (if (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
              then 1 else 0)]) : List Bool) :: []) :=
    (hpayBits.prodMk (computableInPolyTime_const encP encodeBitChunks [])).comp
      computableInPolyTime_bitChunks_cons
  have ht0 := (htokAt.prodMk (computableInPolyTime_const encP unaryUnit 0)).comp
    computableInPolyTime_list_getD
  have ht1 := (htokAt.prodMk (computableInPolyTime_const encP unaryUnit 1)).comp
    computableInPolyTime_list_getD
  have ht2 := (htokAt.prodMk (computableInPolyTime_const encP unaryUnit 2)).comp
    computableInPolyTime_list_getD
  let cBox (b v : Bool) : List (List Bool) := emitModalTokenChunks [true, false, b] v
  have hBoxTrue : ComputableInPolyTime encP encodeBitChunks
      (fun p ↦ cBox true ((iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false)) :=
    (ComputableInPolyTime.ite hvAt
      (computableInPolyTime_const encP encodeBitChunks (cBox true true))
      (computableInPolyTime_const encP encodeBitChunks (cBox true false))).of_eq fun p ↦ by
      cases (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
      · rfl
      · rfl
  have hBoxFalse : ComputableInPolyTime encP encodeBitChunks
      (fun p ↦ cBox false ((iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false)) :=
    (ComputableInPolyTime.ite hvAt
      (computableInPolyTime_const encP encodeBitChunks (cBox false true))
      (computableInPolyTime_const encP encodeBitChunks (cBox false false))).of_eq fun p ↦ by
      cases (iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false
      · rfl
      · rfl
  have hemit : ComputableInPolyTime encP encodeBitChunks
      (fun p : List (List Bool) × ℕ ↦
        emitModalTokenChunks (p.1.getD p.2 [])
          ((iterUnary pStep (fun _ ↦ [false]) p.1 p.2).headD false)) :=
    (ComputableInPolyTime.ite ht0
      (ComputableInPolyTime.ite ht2 hBoxTrue hBoxFalse)
      (ComputableInPolyTime.ite ht1
        (ComputableInPolyTime.ite ht2
          (computableInPolyTime_const encP encodeBitChunks [ [false, true, true] ])
          (computableInPolyTime_const encP encodeBitChunks [ [false, true, false] ]))
        (ComputableInPolyTime.ite ht2 hvarEmit
          (computableInPolyTime_const encP encodeBitChunks
            [ [false, true, false], [false, false, false] ])))).of_eq fun _ ↦ rfl
  have hflat := computableInPolyTime_bitChunks_length.build_flatMap_bitChunks hemit
  let prefChunks : List (List Bool) :=
    [false, true, true] :: GFFormula.encodeTokens (domAtom false)
  exact (((computableInPolyTime_const encodeBitChunks encodeBitChunks prefChunks).prodMk
    hflat).comp computableInPolyTime_bitChunks_append).of_eq fun _ ↦ rfl

end PaperLib.GuardedFragment
