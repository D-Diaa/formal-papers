/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Stability.DefinableClosure

import Mathlib.ModelTheory.Graph

/-!
# Definable and Algebraic Closure Fiber-Cardinality Bridge

This module systematizes the interaction between the pigeonhole fiber-cardinality formula
`FirstOrder.Language.fiberCardLeFormula`, exact fiber-cardinality formulas
`ModelTheory.BFScatteredClosureInterop.fiberCardExactFormula`, and the model-theoretic closure
operators `FirstOrder.Language.dcl` and `FirstOrder.Language.acl` from
`PaperLib.ModelTheory.Stability.DefinableClosure`. All results are universe-polymorphic in the
signature and carrier universes and are proved under standard Lean axioms.

## Main definitions

* `ModelTheory.BFScatteredClosureInterop.fiberCardExactFormula`: exact finite fiber-cardinality
  formula on parameter tuples.
* `ModelTheory.BFScatteredClosureInterop.dclSubstructure`: definable closure `L.dcl M A`
  equipped as an `L`-substructure of `M`.
* `ModelTheory.BFScatteredClosureInterop.aclSubstructure`: algebraic closure `L.acl M A`
  equipped as an `L`-substructure of `M`.

## Main results

* `ModelTheory.BFScatteredClosureInterop.realize_fiberCardExactFormula_iff_encard_eq`: exact
  finite fiber-cardinality characterization and Boolean/monotonicity/relabeling calculus for
  `FirstOrder.Language.fiberCardLeFormula`.
* `ModelTheory.BFScatteredClosureInterop.fiberCardLeFormula_acl_mem_iff`,
  `ModelTheory.BFScatteredClosureInterop.fiberCardLeFormula_dcl_mem_iff`,
  `ModelTheory.BFScatteredClosureInterop.mem_acl_iff_exists_fin_fiberCardLeFormula`:
  characterizations of membership in `L.acl M A` and `L.dcl M A` via `fiberCardLeFormula`.
* `ModelTheory.BFScatteredClosureInterop.dcl_le_acl_idempotent_closure_simp`,
  `ModelTheory.BFScatteredClosureInterop.dcl_sUnion_of_directedOn`,
  `ModelTheory.BFScatteredClosureInterop.acl_sUnion_of_directedOn`: closure-absorption laws and
  directed-union finite-character hull identities.
* `ModelTheory.BFScatteredClosureInterop.elementaryEmbedding_realize_fiberCardLeFormula_iff`,
  `ModelTheory.BFScatteredClosureInterop.elementaryEmbedding_image_finite_fiber_eq`,
  `ModelTheory.BFScatteredClosureInterop.elementaryEmbedding_encard_fiber_eq_of_finite`,
  `ModelTheory.BFScatteredClosureInterop.elementarySubstructure_coe_image_acl`: preservation of
  finite definable fibers and closures under elementary embeddings and elementary substructures.
* `ModelTheory.BFScatteredClosureInterop.acl_finiteParam_countable_bound`,
  `ModelTheory.BFScatteredClosureInterop.acl_countable_of_countable`,
  `ModelTheory.BFScatteredClosureInterop.lift_card_acl_le`: countable and cardinal bounds on
  algebraic and definable closures over finite, countable, and general parameter sets.
* `ModelTheory.BFScatteredClosureInterop.exists_infinite_dcl_ssubset_acl_countable_bound`,
  `ModelTheory.BFScatteredClosureInterop.exists_uncountable_acl_of_uncountable_params`,
  `ModelTheory.BFScatteredClosureInterop.exists_uncountable_acl_of_uncountable_language`:
  non-vacuity and hypothesis-sharpness witnesses.

## References

* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139015417.
* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42, Cambridge
  University Press, 1993, ISBN 978-0-521-30442-9, doi:10.1017/cbo9780511551574.
* W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217,
  Springer-Verlag, New York, 2002, ISBN 0-387-98760-6, doi:10.1007/b98860.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace ModelTheory.BFScatteredClosureInterop

section FiberFormulaCalculus

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma finOne_const_eq_vecCons (y : M) : (fun _ : Fin 1 ↦ y) = ![y] :=
  funext fun i ↦ by simp [Subsingleton.elim i 0]

private lemma encard_eq_nat_succ_iff {α : Type*} {S : Set α} {n : ℕ} :
    S.encard = (n + 1 : ℕ) ↔ S.encard ≤ (n + 1 : ℕ) ∧ ¬ S.encard ≤ (n : ℕ) := by
  refine ⟨fun h ↦ ⟨h.le, fun hle ↦ ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
  · rw [h] at hle
    exact Nat.not_succ_le_self n (by exact_mod_cast hle)
  · have hfin : S.Finite := finite_of_encard_le_coe hle
    rw [hfin.encard_eq_coe_toFinset_card] at hle hnot ⊢
    norm_cast at hle hnot ⊢
    omega

/-- Given `φ : L.Formula (β ⊕ Fin 1)` and `k : ℕ`, `fiberCardExactFormula φ k` is the first-order
formula on `β` asserting that `{y : M | φ(u, y)}` has cardinality exactly `k`. -/
@[expose] noncomputable def fiberCardExactFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    L.Formula β :=
  match k with
  | 0 => fiberCardLeFormula φ 0
  | n + 1 => fiberCardLeFormula φ (n + 1) ⊓ (fiberCardLeFormula φ n).not

/-- Definitional unfolding of `fiberCardExactFormula φ k`. -/
theorem fiberCardExactFormula_def {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    fiberCardExactFormula φ k =
      match k with
      | 0 => fiberCardLeFormula φ 0
      | n + 1 => fiberCardLeFormula φ (n + 1) ⊓ (fiberCardLeFormula φ n).not :=
  rfl

/-- Evaluation of `fiberCardExactFormula φ 0`. -/
@[simp]
theorem fiberCardExactFormula_zero {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) :
    fiberCardExactFormula φ 0 = fiberCardLeFormula φ 0 :=
  rfl

/-- Evaluation of `fiberCardExactFormula φ (n + 1)`. -/
@[simp]
theorem fiberCardExactFormula_succ {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (n : ℕ) :
    fiberCardExactFormula φ (n + 1) =
      fiberCardLeFormula φ (n + 1) ⊓ (fiberCardLeFormula φ n).not :=
  rfl

/-- `fiberCardExactFormula φ k` holds at `u : β → M` iff `{y : M | φ(u, y)}.encard = k`. -/
@[simp, grind =]
theorem realize_fiberCardExactFormula_iff_encard_eq {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    (k : ℕ) (u : β → M) :
    (fiberCardExactFormula φ k).Realize u ↔
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard = k := by
  cases k with
  | zero =>
    rw [fiberCardExactFormula_zero, realize_fiberCardLeFormula_iff_encard_le, Nat.cast_zero,
      nonpos_iff_eq_zero]
  | succ n =>
    rw [fiberCardExactFormula_succ, Formula.realize_inf, Formula.realize_not,
      realize_fiberCardLeFormula_iff_encard_le, realize_fiberCardLeFormula_iff_encard_le,
      encard_eq_nat_succ_iff]

/-- Monotonicity of `fiberCardLeFormula` in the upper bound `k ≤ m`. -/
theorem realize_fiberCardLeFormula_mono_bound {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    {k m : ℕ} (hkm : k ≤ m) {u : β → M} (h : (fiberCardLeFormula φ k).Realize u) :
    (fiberCardLeFormula φ m).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le] at h ⊢
  exact h.trans (by exact_mod_cast hkm)

/-- Contravariance of `fiberCardLeFormula` under pointwise implication of fibers. -/
theorem realize_fiberCardLeFormula_of_imp {β₁ β₂ : Type*}
    {φ : L.Formula (β₁ ⊕ Fin 1)} {ψ : L.Formula (β₂ ⊕ Fin 1)}
    {u : β₁ → M} {v : β₂ → M} {k : ℕ}
    (himp : ∀ y : M, φ.Realize (Sum.elim u (fun _ ↦ y)) → ψ.Realize (Sum.elim v (fun _ ↦ y)))
    (hψ : (fiberCardLeFormula ψ k).Realize v) :
    (fiberCardLeFormula φ k).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le] at hψ ⊢
  exact (encard_le_encard fun y hy ↦ himp y hy).trans hψ

/-- Disjunction bound: if `φ(u, ·)` has at most `k` solutions and `ψ(u, ·)` has at most `m`, then
`(φ ⊔ ψ)(u, ·)` has at most `k + m` solutions. -/
theorem realize_fiberCardLeFormula_sup {β : Type*} {φ ψ : L.Formula (β ⊕ Fin 1)}
    {k m : ℕ} {u : β → M} (hφ : (fiberCardLeFormula φ k).Realize u)
    (hψ : (fiberCardLeFormula ψ m).Realize u) :
    (fiberCardLeFormula (φ ⊔ ψ) (k + m)).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le] at hφ hψ ⊢
  have hsub : {y : M | (φ ⊔ ψ).Realize (Sum.elim u (fun _ ↦ y))} ⊆
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))} ∪
        {y : M | ψ.Realize (Sum.elim u (fun _ ↦ y))} := by
    intro y hy
    simpa [Formula.realize_sup] using hy
  calc
    {y : M | (φ ⊔ ψ).Realize (Sum.elim u (fun _ ↦ y))}.encard
      ≤ ({y : M | φ.Realize (Sum.elim u (fun _ ↦ y))} ∪
          {y : M | ψ.Realize (Sum.elim u (fun _ ↦ y))}).encard := encard_le_encard hsub
    _ ≤ {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard +
          {y : M | ψ.Realize (Sum.elim u (fun _ ↦ y))}.encard := encard_union_le _ _
    _ ≤ (k : ℕ∞) + m := add_le_add hφ hψ
    _ = ((k + m : ℕ) : ℕ∞) := by push_cast; rfl

/-- Left conjunction monotonicity for `fiberCardLeFormula`. -/
theorem realize_fiberCardLeFormula_inf_left {β : Type*} {φ ψ : L.Formula (β ⊕ Fin 1)}
    {k : ℕ} {u : β → M} (hφ : (fiberCardLeFormula φ k).Realize u) :
    (fiberCardLeFormula (φ ⊓ ψ) k).Realize u :=
  realize_fiberCardLeFormula_of_imp (fun _ hy ↦ (Formula.realize_inf.mp hy).1) hφ

/-- Right conjunction monotonicity for `fiberCardLeFormula`. -/
theorem realize_fiberCardLeFormula_inf_right {β : Type*} {φ ψ : L.Formula (β ⊕ Fin 1)}
    {k : ℕ} {u : β → M} (hψ : (fiberCardLeFormula ψ k).Realize u) :
    (fiberCardLeFormula (φ ⊓ ψ) k).Realize u :=
  realize_fiberCardLeFormula_of_imp (fun _ hy ↦ (Formula.realize_inf.mp hy).2) hψ

private lemma fiber_relabel_eq {β₁ β₂ : Type*} (φ : L.Formula (β₁ ⊕ Fin 1))
    (g : β₁ → β₂) (u : β₂ → M) :
    {y : M | (φ.relabel (Sum.map g id)).Realize (Sum.elim u (fun _ ↦ y))} =
      {y : M | φ.Realize (Sum.elim (u ∘ g) (fun _ ↦ y))} := by
  ext y
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
    | .inl _ => rfl | .inr _ => rfl))

/-- Relabeling parameters in `fiberCardLeFormula`. -/
theorem realize_fiberCardLeFormula_relabel {β₁ β₂ : Type*} (φ : L.Formula (β₁ ⊕ Fin 1))
    (g : β₁ → β₂) (k : ℕ) (u : β₂ → M) :
    (fiberCardLeFormula (φ.relabel (Sum.map g id)) k).Realize u ↔
      (fiberCardLeFormula φ k).Realize (u ∘ g) := by
  rw [realize_fiberCardLeFormula_iff_encard_le, realize_fiberCardLeFormula_iff_encard_le,
    fiber_relabel_eq]

/-- Relabeling parameters in `fiberCardExactFormula`. -/
theorem realize_fiberCardExactFormula_relabel {β₁ β₂ : Type*} (φ : L.Formula (β₁ ⊕ Fin 1))
    (g : β₁ → β₂) (k : ℕ) (u : β₂ → M) :
    (fiberCardExactFormula (φ.relabel (Sum.map g id)) k).Realize u ↔
      (fiberCardExactFormula φ k).Realize (u ∘ g) := by
  rw [realize_fiberCardExactFormula_iff_encard_eq, realize_fiberCardExactFormula_iff_encard_eq,
    fiber_relabel_eq]

/-- The locus of tuples `u : β → M` whose fiber `{y : M | φ(u, y)}` has cardinality exactly `k`
is `∅`-definable in `M`. -/
theorem definable_fiber_encard_eq {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    (∅ : Set M).Definable L
      {u : β → M | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard = k} :=
  Set.empty_definable_iff.mpr ⟨fiberCardExactFormula φ k,
    Set.ext fun u ↦ (realize_fiberCardExactFormula_iff_encard_eq φ k u).symm⟩

/-- Over any parameter set `A ⊆ M`, the locus of tuples `u : β → M` with fiber cardinality at
most `k` is `A`-definable in `M`. -/
theorem definable_fiber_encard_le_with_params {β : Type*} (A : Set M)
    (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    A.Definable L {u : β → M | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k} :=
  (definable_fiber_encard_le (M := M) φ k).mono (empty_subset A)

end FiberFormulaCalculus

section ClosureFiberCharacterization

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definable₁_iff_exists_formula_sum' {A D : Set M} :
    A.Definable₁ L D ↔
      ∃ φ : L.Formula (A ⊕ Fin 1),
        ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y)) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun y ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Set.ext fun v ↦ ?_⟩⟩
  · have hset := congr_arg (![y] ∈ ·) hφ
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero] at hset
    rw [finOne_const_eq_vecCons y]
    exact hset.to_iff
  · have hv : v = (fun _ : Fin 1 ↦ v 0) := funext fun i ↦ by simp [Subsingleton.elim i 0]
    rw [Set.mem_ofPred_eq, hφ (v 0), Set.mem_ofPred_eq]
    exact Eq.to_iff (congr_arg φ.Realize (congr_arg (Sum.elim Subtype.val) hv.symm))

/-- Characterization of algebraic closure `L.acl M A` via `FirstOrder.Language.fiberCardLeFormula`:
`x ∈ L.acl M A` iff there exist `φ : L.Formula (A ⊕ Fin 1)` and `k : ℕ` satisfied at `(↑, x)`
whose fiber cardinality over `↑ : A → M` is bounded by `k`. -/
theorem fiberCardLeFormula_acl_mem_iff {A : Set M} {x : M} :
    x ∈ L.acl M A ↔
      ∃ (φ : L.Formula (A ⊕ Fin 1)) (k : ℕ),
        φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ x)) ∧
          (fiberCardLeFormula φ k).Realize (Subtype.val : A → M) := by
  rw [mem_acl_iff]
  constructor
  · rintro ⟨D, hD, hfin, hxD⟩
    obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum'.mp hD
    refine ⟨φ, hfin.toFinset.card, (hφ x).mp hxD, ?_⟩
    rw [realize_fiberCardLeFormula_iff_encard_le]
    have hD_eq : {y : M | φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))} = D :=
      Set.ext fun y ↦ (hφ y).symm
    rw [hD_eq, hfin.encard_eq_coe_toFinset_card]
  · rintro ⟨φ, k, hxφ, hcard⟩
    let D : Set M := {y : M | φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))}
    have hD_def : A.Definable₁ L D := definable₁_iff_exists_formula_sum'.mpr ⟨φ, fun _ ↦ Iff.rfl⟩
    have hD_fin : D.Finite :=
      finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le φ k _).mp hcard)
    exact ⟨D, hD_def, hD_fin, hxφ⟩

/-- Characterization of definable closure `L.dcl M A` via `fiberCardLeFormula φ 1`:
`x ∈ L.dcl M A` iff there exists `φ : L.Formula (A ⊕ Fin 1)` satisfied at `(↑, x)` whose fiber
cardinality over `↑ : A → M` is at most `1`. -/
theorem fiberCardLeFormula_dcl_mem_iff {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔
      ∃ φ : L.Formula (A ⊕ Fin 1),
        φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ x)) ∧
          (fiberCardLeFormula φ 1).Realize (Subtype.val : A → M) := by
  rw [mem_dcl_iff]
  constructor
  · intro hx
    obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum'.mp hx
    refine ⟨φ, (hφ x).mp rfl, ?_⟩
    rw [realize_fiberCardLeFormula_iff_encard_le]
    have hD_eq : {y : M | φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))} = {x} :=
      Set.ext fun y ↦ (hφ y).symm
    simp [hD_eq]
  · rintro ⟨φ, hxφ, hcard⟩
    rw [definable₁_iff_exists_formula_sum']
    refine ⟨φ, fun y ↦ ⟨fun hy ↦ hy ▸ hxφ, fun hy ↦ ?_⟩⟩
    have h1 := (realize_fiberCardLeFormula φ 1 (Subtype.val : A → M)).mp hcard
      ![x, y] fun i ↦ by
        rcases i with ⟨_ | _ | _, hi⟩
        · have : (⟨0, hi⟩ : Fin 2) = 0 := rfl
          simpa only [this, Matrix.cons_val_zero, ← finOne_const_eq_vecCons] using hxφ
        · have : (⟨1, hi⟩ : Fin 2) = 1 := rfl
          simpa only [this, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            ← finOne_const_eq_vecCons] using hy
        · omega
    obtain ⟨i, j, hij, heq⟩ := h1
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
    · exact absurd rfl hij
    · exact heq.symm
    · omega
    · exact heq
    · exact absurd rfl hij
    · omega
    · omega
    · omega
    · omega

/-- Exact cardinality-one characterization of `L.dcl M A` via `fiberCardExactFormula φ 1`. -/
theorem fiberCardExactFormula_one_dcl_mem_iff {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔
      ∃ φ : L.Formula (A ⊕ Fin 1),
        φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ x)) ∧
          (fiberCardExactFormula φ 1).Realize (Subtype.val : A → M) := by
  rw [fiberCardLeFormula_dcl_mem_iff]
  refine exists_congr fun φ ↦ and_congr_right fun hxφ ↦ ?_
  rw [realize_fiberCardExactFormula_iff_encard_eq, realize_fiberCardLeFormula_iff_encard_le]
  have hne : (1 : ℕ∞) ≤ {y : M | φ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))}.encard :=
    one_le_encard_iff_nonempty.mpr ⟨x, hxφ⟩
  exact ⟨fun hle ↦ le_antisymm hle hne, fun heq ↦ heq.le⟩

private lemma exists_fin_witness_of_finset {A : Set M} {x : M} {A₀ : Finset M}
    (hA₀ : (A₀ : Set M) ⊆ A) (φ₀ : L.Formula (↥(A₀ : Set M) ⊕ Fin 1)) (k : ℕ)
    (hxφ₀ : φ₀.Realize (Sum.elim (Subtype.val : ↥(A₀ : Set M) → M) (fun _ ↦ x)))
    (hcard₀ : (fiberCardLeFormula φ₀ k).Realize (Subtype.val : ↥(A₀ : Set M) → M)) :
    ∃ (n : ℕ) (u : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)),
      Set.range u ⊆ A ∧
        φ.Realize (Sum.elim u (fun _ ↦ x)) ∧
          (fiberCardLeFormula φ k).Realize u := by
  let e : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
  let u : Fin A₀.card → M := fun i ↦ (e.symm i).1
  let φ : L.Formula (Fin A₀.card ⊕ Fin 1) := φ₀.relabel (Sum.map (⇑e) id)
  have hrange : Set.range u ⊆ A := by
    rintro _ ⟨i, rfl⟩
    exact hA₀ (e.symm i).2
  have hu_coe : (u ∘ ⇑e) = (Subtype.val : ↥(A₀ : Set M) → M) :=
    funext fun a ↦ congr_arg Subtype.val (e.symm_apply_apply a)
  have hxφ : φ.Realize (Sum.elim u (fun _ ↦ x)) := by
    simp only [φ, Formula.realize_relabel]
    have harg : Sum.elim u (fun _ : Fin 1 ↦ x) ∘ Sum.map (⇑e) id =
        Sum.elim (Subtype.val : ↥(A₀ : Set M) → M) (fun _ : Fin 1 ↦ x) := by
      ext (a | _)
      · exact congr_arg Subtype.val (e.symm_apply_apply a)
      · rfl
    simpa only [Function.comp_def] using (congr_arg φ₀.Realize harg).mpr hxφ₀
  have hcard : (fiberCardLeFormula φ k).Realize u := by
    rw [realize_fiberCardLeFormula_relabel, hu_coe]
    exact hcard₀
  exact ⟨A₀.card, u, φ, hrange, hxφ, hcard⟩

private lemma pullback_fin_witness_to_set {A : Set M} {x : M} {n : ℕ}
    {u : Fin n → M} {φ : L.Formula (Fin n ⊕ Fin 1)} {k : ℕ}
    (hrange : Set.range u ⊆ A)
    (hxφ : φ.Realize (Sum.elim u (fun _ ↦ x)))
    (hcard : (fiberCardLeFormula φ k).Realize u) :
    ∃ ψ : L.Formula (A ⊕ Fin 1),
      ψ.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ x)) ∧
        (fiberCardLeFormula ψ k).Realize (Subtype.val : A → M) := by
  let u' : Fin n → A := fun i ↦ ⟨u i, hrange ⟨i, rfl⟩⟩
  have hu' : (Subtype.val : A → M) ∘ u' = u := funext fun _ ↦ rfl
  refine ⟨φ.relabel (Sum.map u' id), ?_, ?_⟩
  · rw [Formula.realize_relabel]
    have harg : Sum.elim (Subtype.val : A → M) (fun _ : Fin 1 ↦ x) ∘ Sum.map u' id =
        Sum.elim u (fun _ : Fin 1 ↦ x) := by
      ext (_ | _) <;> rfl
    rw [harg]
    exact hxφ
  · rw [realize_fiberCardLeFormula_relabel, hu']
    exact hcard

/-- Finite-tuple parameterization of algebraic closure via `fiberCardLeFormula`. -/
theorem mem_acl_iff_exists_fin_fiberCardLeFormula {A : Set M} {x : M} :
    x ∈ L.acl M A ↔
      ∃ (n : ℕ) (u : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)) (k : ℕ),
        Set.range u ⊆ A ∧
          φ.Realize (Sum.elim u (fun _ ↦ x)) ∧
            (fiberCardLeFormula φ k).Realize u := by
  constructor
  · intro hx
    obtain ⟨A₀, hA₀, hx₀⟩ := mem_acl_iff_exists_finset.mp hx
    obtain ⟨φ₀, k, hxφ₀, hcard₀⟩ := fiberCardLeFormula_acl_mem_iff.mp hx₀
    obtain ⟨n, u, φ, hrange, hxφ, hcard⟩ :=
      exists_fin_witness_of_finset hA₀ φ₀ k hxφ₀ hcard₀
    exact ⟨n, u, φ, k, hrange, hxφ, hcard⟩
  · rintro ⟨n, u, φ, k, hrange, hxφ, hcard⟩
    obtain ⟨ψ, hxψ, hcardψ⟩ := pullback_fin_witness_to_set hrange hxφ hcard
    exact fiberCardLeFormula_acl_mem_iff.mpr ⟨ψ, k, hxψ, hcardψ⟩

/-- Finite-tuple parameterization of definable closure via `fiberCardLeFormula φ 1`. -/
theorem mem_dcl_iff_exists_fin_fiberCardLeFormula {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔
      ∃ (n : ℕ) (u : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)),
        Set.range u ⊆ A ∧
          φ.Realize (Sum.elim u (fun _ ↦ x)) ∧
            (fiberCardLeFormula φ 1).Realize u := by
  constructor
  · intro hx
    obtain ⟨A₀, hA₀, hx₀⟩ := mem_dcl_iff_exists_finset.mp hx
    obtain ⟨φ₀, hxφ₀, hcard₀⟩ := fiberCardLeFormula_dcl_mem_iff.mp hx₀
    exact exists_fin_witness_of_finset hA₀ φ₀ 1 hxφ₀ hcard₀
  · rintro ⟨n, u, φ, hrange, hxφ, hcard⟩
    obtain ⟨ψ, hxψ, hcardψ⟩ := pullback_fin_witness_to_set hrange hxφ hcard
    exact fiberCardLeFormula_dcl_mem_iff.mpr ⟨ψ, hxψ, hcardψ⟩

end ClosureFiberCharacterization

section HullAndSubstructures

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Absorption of definable closure into algebraic closure on the left of a union:
`L.acl M (L.dcl M A ∪ B) = L.acl M (A ∪ B)`. -/
@[scoped simp]
theorem dcl_le_acl_idempotent_closure_simp (A B : Set M) :
    L.acl M (L.dcl M A ∪ B) = L.acl M (A ∪ B) := by
  refine Subset.antisymm ?_
    ((L.acl M).monotone (union_subset_union_left B ((L.dcl M).le_closure A)))
  calc
    L.acl M (L.dcl M A ∪ B)
      ⊆ L.acl M (L.acl M A ∪ B) :=
        (L.acl M).monotone (union_subset_union_left B (dcl_subset_acl A))
    _ = L.acl M (A ∪ B) := (L.acl M).closure_sup_closure_left A B

/-- Absorption of definable closure into algebraic closure on the right of a union:
`L.acl M (A ∪ L.dcl M B) = L.acl M (A ∪ B)`. -/
@[scoped simp]
theorem acl_union_dcl_eq (A B : Set M) :
    L.acl M (A ∪ L.dcl M B) = L.acl M (A ∪ B) := by
  rw [union_comm A (L.dcl M B), dcl_le_acl_idempotent_closure_simp, union_comm]

/-- Union absorption `L.dcl M A ∪ L.acl M A = L.acl M A`. -/
@[scoped simp]
theorem dcl_union_acl_eq (A : Set M) : L.dcl M A ∪ L.acl M A = L.acl M A :=
  union_eq_right.mpr (dcl_subset_acl A)

/-- Intersection absorption `L.dcl M A ∩ L.acl M A = L.dcl M A`. -/
@[scoped simp]
theorem dcl_inter_acl_eq (A : Set M) : L.dcl M A ∩ L.acl M A = L.dcl M A :=
  inter_eq_left.mpr (dcl_subset_acl A)

/-- Any `L.acl M`-closed subset `A ⊆ M` is also `L.dcl M`-closed. -/
theorem isClosed_dcl_of_isClosed_acl {A : Set M} (hA : (L.acl M).IsClosed A) :
    (L.dcl M).IsClosed A := by
  rw [isClosed_dcl_iff]
  rw [isClosed_acl_iff] at hA
  refine Subset.antisymm ?_ ((L.dcl M).le_closure A)
  calc
    L.dcl M A ⊆ L.acl M A := dcl_subset_acl A
    _ = A := hA

/-- Exhaustion of `L.dcl M A` by closures of finite subsets of `A`. -/
theorem dcl_eq_iUnion_finset (A : Set M) :
    L.dcl M A = ⋃ (A₀ : Finset M) (_ : (A₀ : Set M) ⊆ A), L.dcl M (A₀ : Set M) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  exact mem_dcl_iff_exists_finset

/-- Exhaustion of `L.acl M A` by closures of finite subsets of `A`. -/
theorem acl_eq_iUnion_finset (A : Set M) :
    L.acl M A = ⋃ (A₀ : Finset M) (_ : (A₀ : Set M) ⊆ A), L.acl M (A₀ : Set M) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  exact mem_acl_iff_exists_finset

private lemma exists_mem_superset_finset_of_directedOn {C : Set (Set M)} (hne : C.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) C) {A₀ : Finset M} (hA₀ : (A₀ : Set M) ⊆ ⋃₀ C) :
    ∃ A ∈ C, (A₀ : Set M) ⊆ A := by
  classical
  induction A₀ using Finset.induction_on with
  | empty => obtain ⟨A, hAC⟩ := hne; exact ⟨A, hAC, by simp⟩
  | insert a s _ ih =>
    obtain ⟨A₁, hA₁C, haA₁⟩ := mem_sUnion.mp (hA₀ (Finset.mem_insert_self a s))
    obtain ⟨A₂, hA₂C, hsA₂⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert a s)).trans hA₀)
    obtain ⟨A, hAC, h₁, h₂⟩ := hdir A₁ hA₁C A₂ hA₂C
    refine ⟨A, hAC, ?_⟩
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨h₁ haA₁, hsA₂.trans h₂⟩

/-- Finite-character directed union hull identity for `L.dcl M`: on any nonempty directed family
`C : Set (Set M)`, `L.dcl M (⋃₀ C) = ⋃ A ∈ C, L.dcl M A`. -/
theorem dcl_sUnion_of_directedOn {C : Set (Set M)} (hne : C.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) C) :
    L.dcl M (⋃₀ C) = ⋃ A ∈ C, L.dcl M A := by
  refine Subset.antisymm ?_
    (iUnion₂_subset fun A hAC ↦ (L.dcl M).monotone (subset_sUnion_of_mem hAC))
  intro x hx
  obtain ⟨A₀, hA₀, hx₀⟩ := mem_dcl_iff_exists_finset.mp hx
  obtain ⟨A, hAC, hA₀A⟩ := exists_mem_superset_finset_of_directedOn hne hdir hA₀
  exact mem_iUnion₂.mpr ⟨A, hAC, (L.dcl M).monotone hA₀A hx₀⟩

/-- Finite-character directed union hull identity for `L.acl M`: on any nonempty directed family
`C : Set (Set M)`, `L.acl M (⋃₀ C) = ⋃ A ∈ C, L.acl M A`. -/
theorem acl_sUnion_of_directedOn {C : Set (Set M)} (hne : C.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) C) :
    L.acl M (⋃₀ C) = ⋃ A ∈ C, L.acl M A := by
  refine Subset.antisymm ?_
    (iUnion₂_subset fun A hAC ↦ (L.acl M).monotone (subset_sUnion_of_mem hAC))
  intro x hx
  obtain ⟨A₀, hA₀, hx₀⟩ := mem_acl_iff_exists_finset.mp hx
  obtain ⟨A, hAC, hA₀A⟩ := exists_mem_superset_finset_of_directedOn hne hdir hA₀
  exact mem_iUnion₂.mpr ⟨A, hAC, (L.acl M).monotone hA₀A hx₀⟩

variable (L M) in
/-- The definable closure `L.dcl M A` equipped as an `L`-substructure of `M`. -/
@[expose] def dclSubstructure (A : Set M) : L.Substructure M where
  carrier := L.dcl M A
  fun_mem {n} f a ha := by
    have hmem : Structure.funMap f a ∈ (Substructure.closure L (L.dcl M A) : Set M) :=
      Substructure.mem_closure.mpr fun K hK ↦ K.fun_mem f a fun i ↦ hK (ha i)
    have hsub := Substructure.closure_subset_dcl (L := L) (M := M) (L.dcl M A) hmem
    rwa [(L.dcl M).idempotent A] at hsub

/-- The underlying carrier set of `dclSubstructure L M A` is `L.dcl M A`. -/
@[simp, grind =]
theorem coe_dclSubstructure (A : Set M) : (dclSubstructure L M A : Set M) = L.dcl M A :=
  rfl

variable (L M) in
/-- The algebraic closure `L.acl M A` equipped as an `L`-substructure of `M`. -/
@[expose] def aclSubstructure (A : Set M) : L.Substructure M where
  carrier := L.acl M A
  fun_mem {n} f a ha := by
    have hmem : Structure.funMap f a ∈ (Substructure.closure L (L.acl M A) : Set M) :=
      Substructure.mem_closure.mpr fun K hK ↦ K.fun_mem f a fun i ↦ hK (ha i)
    have hsub := Substructure.closure_subset_dcl (L := L) (M := M) (L.acl M A) hmem
    rwa [dcl_acl] at hsub

/-- The underlying carrier set of `aclSubstructure L M A` is `L.acl M A`. -/
@[simp, grind =]
theorem coe_aclSubstructure (A : Set M) : (aclSubstructure L M A : Set M) = L.acl M A :=
  rfl

/-- Inclusion of substructures `dclSubstructure L M A ≤ aclSubstructure L M A`. -/
theorem dclSubstructure_le_aclSubstructure (A : Set M) :
    dclSubstructure L M A ≤ aclSubstructure L M A :=
  dcl_subset_acl A

/-- The substructure generated by `A` is contained in `dclSubstructure L M A`. -/
theorem substructure_closure_le_dclSubstructure (A : Set M) :
    Substructure.closure L A ≤ dclSubstructure L M A :=
  Substructure.closure_subset_dcl A

end HullAndSubstructures

section ElementaryMapInvariance

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Elementary embeddings preserve and reflect `fiberCardLeFormula`. -/
theorem elementaryEmbedding_realize_fiberCardLeFormula_iff {β : Type*} (f : M ↪ₑ[L] N)
    (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) (u : β → M) :
    (fiberCardLeFormula φ k).Realize (f ∘ u) ↔ (fiberCardLeFormula φ k).Realize u :=
  f.map_formula (fiberCardLeFormula φ k) u

/-- Elementary embeddings preserve and reflect `fiberCardExactFormula`. -/
theorem elementaryEmbedding_realize_fiberCardExactFormula_iff {β : Type*} (f : M ↪ₑ[L] N)
    (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) (u : β → M) :
    (fiberCardExactFormula φ k).Realize (f ∘ u) ↔ (fiberCardExactFormula φ k).Realize u :=
  f.map_formula (fiberCardExactFormula φ k) u

/-- Finite definable fibers gain no new points under an elementary embedding `f : M ↪ₑ[L] N`. -/
theorem elementaryEmbedding_image_finite_fiber_eq {β : Type*} (f : M ↪ₑ[L] N)
    (φ : L.Formula (β ⊕ Fin 1)) (u : β → M)
    (hfin : {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.Finite) :
    f '' {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))} =
      {y : N | φ.Realize (Sum.elim (f ∘ u) (fun _ ↦ y))} := by
  let S : Set M := {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}
  let T : Set N := {y : N | φ.Realize (Sum.elim (f ∘ u) (fun _ ↦ y))}
  have himg_sub : f '' S ⊆ T := by
    rintro _ ⟨y, hy, rfl⟩
    change φ.Realize (Sum.elim (f ∘ u) (fun _ : Fin 1 ↦ f y))
    have hcomp : Sum.elim (f ∘ u) (fun _ : Fin 1 ↦ f y) =
        f ∘ Sum.elim u (fun _ : Fin 1 ↦ y) := by
      ext (_ | _) <;> rfl
    rw [hcomp, f.map_formula]
    exact hy
  have hcard : T.encard = S.encard := by
    let k := hfin.toFinset.card
    have hMk : (fiberCardExactFormula φ k).Realize u := by
      rw [realize_fiberCardExactFormula_iff_encard_eq]
      exact hfin.encard_eq_coe_toFinset_card
    have hNk : (fiberCardExactFormula φ k).Realize (f ∘ u) :=
      (elementaryEmbedding_realize_fiberCardExactFormula_iff f φ k u).mpr hMk
    rw [realize_fiberCardExactFormula_iff_encard_eq] at hNk
    exact hNk.trans hfin.encard_eq_coe_toFinset_card.symm
  have hTfin : T.Finite :=
    finite_of_encard_le_coe (hcard.le.trans hfin.encard_eq_coe_toFinset_card.le)
  have himg_fin : (f '' S).Finite := hfin.image f
  have hcard_eq : himg_fin.toFinset.card = hTfin.toFinset.card := by
    have h1 : (f '' S).encard = S.encard := f.injective.encard_image S
    have h2 : (himg_fin.toFinset.card : ℕ∞) = (hTfin.toFinset.card : ℕ∞) := by
      rw [← himg_fin.encard_eq_coe_toFinset_card, ← hTfin.encard_eq_coe_toFinset_card, h1, hcard]
    exact_mod_cast h2
  have hsub_fin : himg_fin.toFinset ⊆ hTfin.toFinset := fun z hz ↦
    hTfin.mem_toFinset.mpr (himg_sub (himg_fin.mem_toFinset.mp hz))
  have heq_fin : himg_fin.toFinset = hTfin.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
  ext z
  simpa only [himg_fin.mem_toFinset, hTfin.mem_toFinset] using Finset.ext_iff.mp heq_fin z

/-- Finite definable fibers have identical `encard` across any elementary embedding. -/
theorem elementaryEmbedding_encard_fiber_eq_of_finite {β : Type*} (f : M ↪ₑ[L] N)
    (φ : L.Formula (β ⊕ Fin 1)) (u : β → M)
    (hfin : {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.Finite) :
    {y : N | φ.Realize (Sum.elim (f ∘ u) (fun _ ↦ y))}.encard =
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard := by
  rw [← elementaryEmbedding_image_finite_fiber_eq f φ u hfin, f.injective.encard_image]

/-- For `A ⊆ M` and `f : M ↪ₑ[L] N`, the algebraic closure of `f '' A` lies in `Set.range f`. -/
theorem elementaryEmbedding_acl_image_subset_range (f : M ↪ₑ[L] N) (A : Set M) :
    L.acl N (f '' A) ⊆ Set.range f := by
  rw [f.image_acl]
  exact image_subset_range f (L.acl M A)

/-- For an elementary substructure `S : L.ElementarySubstructure M` and `A : Set M`,
`L.dcl M (A ∩ (S : Set M))` agrees with the image of `L.dcl S` on the preimage of `A`. -/
theorem elementarySubstructure_coe_image_dcl (S : L.ElementarySubstructure M) (A : Set M) :
    ((Subtype.val '' L.dcl S ((Subtype.val : S → M) ⁻¹' A)) : Set M) =
      L.dcl M (A ∩ (S : Set M)) := by
  change (S.subtype '' L.dcl S (S.subtype ⁻¹' A)) = L.dcl M (A ∩ (S : Set M))
  rw [← S.subtype.image_dcl]
  congr 1
  ext x
  simp [Set.mem_image]

/-- For an elementary substructure `S : L.ElementarySubstructure M` and `A : Set M`,
`L.acl M (A ∩ (S : Set M))` agrees with the image of `L.acl S` on the preimage of `A`. -/
theorem elementarySubstructure_coe_image_acl (S : L.ElementarySubstructure M) (A : Set M) :
    ((Subtype.val '' L.acl S ((Subtype.val : S → M) ⁻¹' A)) : Set M) =
      L.acl M (A ∩ (S : Set M)) := by
  change (S.subtype '' L.acl S (S.subtype ⁻¹' A)) = L.acl M (A ∩ (S : Set M))
  rw [← S.subtype.image_acl]
  congr 1
  ext x
  simp [Set.mem_image]

end ElementaryMapInvariance

section CountableAndCardinalBounds

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Over a countable signature, the algebraic closure of any countable parameter set `A ⊆ M` is
countable. -/
theorem acl_countable_of_countable [Countable L.Symbols] {A : Set M} (hA : A.Countable) :
    (L.acl M A).Countable := by
  have : Countable A := hA.to_subtype
  have : Countable (L.Formula (A ⊕ Fin 1)) := inferInstance
  let Idx := {p : L.Formula (A ⊕ Fin 1) × ℕ //
    (fiberCardLeFormula p.1 p.2).Realize (Subtype.val : A → M)}
  have : Countable Idx := inferInstance
  have hcov : L.acl M A =
      ⋃ p : Idx, {y : M | p.1.1.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))} := by
    ext x
    rw [mem_iUnion, fiberCardLeFormula_acl_mem_iff]
    exact ⟨fun ⟨φ, k, hxφ, hcard⟩ ↦ ⟨⟨(φ, k), hcard⟩, hxφ⟩,
      fun ⟨⟨⟨φ, k⟩, hcard⟩, hxφ⟩ ↦ ⟨φ, k, hxφ, hcard⟩⟩
  rw [hcov]
  refine Set.countable_iUnion fun p ↦ ?_
  have hfin : {y : M | p.1.1.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))}.Finite :=
    finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le p.1.1 p.1.2 _).mp p.2)
  exact hfin.countable

/-- **Countable bound on algebraic closure over finite parameter sets**: in a countable first-order
language (`Countable L.Symbols`), `L.acl M (A₀ : Set M)` is countable for every `A₀ : Finset M`. -/
theorem acl_finiteParam_countable_bound [Countable L.Symbols] (A₀ : Finset M) :
    (L.acl M (A₀ : Set M)).Countable :=
  acl_countable_of_countable A₀.countable_toSet

/-- Countable bound on algebraic closure over any `Set.Finite` parameter set in a countable
language. -/
theorem acl_finite_countable_bound [Countable L.Symbols] {A : Set M} (hA : A.Finite) :
    (L.acl M A).Countable :=
  acl_countable_of_countable hA.countable

/-- Countable bound on definable closure over any finite parameter set `A₀ : Finset M` in a
countable language. -/
theorem dcl_finiteParam_countable_bound [Countable L.Symbols] (A₀ : Finset M) :
    (L.dcl M (A₀ : Set M)).Countable :=
  (acl_finiteParam_countable_bound A₀).mono (dcl_subset_acl _)

/-- Countable bound on definable closure over any countable parameter set `A ⊆ M` in a countable
language. -/
theorem dcl_countable_of_countable [Countable L.Symbols] {A : Set M} (hA : A.Countable) :
    (L.dcl M A).Countable :=
  (acl_countable_of_countable hA).mono (dcl_subset_acl _)

/-- General universe-polymorphic cardinal upper bound on `L.acl M A`:
`Cardinal.lift.{max u v} #(L.acl M A) ≤
  max ℵ₀ (Cardinal.lift.{max u v} #A + Cardinal.lift.{w} L.card)`. -/
theorem lift_card_acl_le (A : Set M) :
    Cardinal.lift.{max u v} #(L.acl M A) ≤
      max ℵ₀ (Cardinal.lift.{max u v} #A + Cardinal.lift.{w} L.card) := by
  let Idx : Type (max u v w) := {p : L.Formula (A ⊕ Fin 1) × ℕ //
    (fiberCardLeFormula p.1 p.2).Realize (Subtype.val : A → M)}
  let F : Idx → Set M := fun p ↦
    {y : M | p.1.1.Realize (Sum.elim (Subtype.val : A → M) (fun _ ↦ y))}
  have hcov : L.acl M A = ⋃ p : Idx, F p := by
    ext x
    rw [mem_iUnion, fiberCardLeFormula_acl_mem_iff]
    exact ⟨fun ⟨φ, k, hxφ, hcard⟩ ↦ ⟨⟨(φ, k), hcard⟩, hxφ⟩,
      fun ⟨⟨⟨φ, k⟩, hcard⟩, hxφ⟩ ↦ ⟨φ, k, hxφ, hcard⟩⟩
  have hsurj : Function.Surjective
      (fun q : (Σ p : Idx, ULift.{max u v} (F p)) ↦
        (ULift.up ⟨q.2.down.1, hcov ▸ mem_iUnion.mpr ⟨q.1, q.2.down.2⟩⟩ :
          ULift.{max u v} (L.acl M A))) := by
    rintro ⟨⟨x, hx⟩⟩
    have hx' : x ∈ ⋃ p : Idx, F p := hcov ▸ hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx'
    exact ⟨⟨p, ULift.up ⟨x, hp⟩⟩, congrArg ULift.up (Subtype.ext rfl)⟩
  have hle_sigma :
      Cardinal.lift.{max u v} #(L.acl M A) ≤ #(Σ p : Idx, ULift.{max u v} (F p)) := by
    rw [← Cardinal.mk_uLift]
    exact Cardinal.mk_le_of_surjective hsurj
  have hF_le (p : Idx) : #(ULift.{max u v} (F p)) ≤ ℵ₀ := by
    have hfin : (F p).Finite :=
      finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le p.1.1 p.1.2 _).mp p.2)
    have : Finite (F p) := hfin.to_subtype
    rw [Cardinal.mk_uLift]
    exact (Cardinal.lift_lt.mpr (Cardinal.lt_aleph0_of_finite (F p))).le.trans_eq
      Cardinal.lift_aleph0
  have hsigma_le : #(Σ p : Idx, ULift.{max u v} (F p)) ≤ #Idx * ℵ₀ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' le_rfl (ciSup_le' hF_le))
  have hform_le : #(L.Formula (A ⊕ Fin 1)) ≤
      max ℵ₀ (Cardinal.lift.{max u v} #A + Cardinal.lift.{w} L.card) := by
    have hinj : Function.Injective
        (fun φ : L.Formula (A ⊕ Fin 1) ↦ (⟨0, φ⟩ : Σ n, L.BoundedFormula (A ⊕ Fin 1) n)) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have h1 := (Cardinal.mk_le_of_injective hinj).trans BoundedFormula.card_le
    refine h1.trans (max_le (le_max_left _ _) ?_)
    have hsum : Cardinal.lift.{max u v} #(A ⊕ Fin 1) ≤
        max ℵ₀ (Cardinal.lift.{max u v} #A) := by
      simp only [Cardinal.mk_sum, Cardinal.lift_add, Cardinal.mk_fin, Nat.cast_one,
        Cardinal.lift_lift, Cardinal.lift_one]
      exact Cardinal.add_le_of_le (le_max_left _ _) (le_max_right _ _)
        (le_trans (by simp) (le_max_left _ _))
    refine (add_le_add_left hsum _).trans ?_
    rcases le_total ℵ₀ (Cardinal.lift.{max u v} #A) with hA | hA
    · rw [max_eq_right hA]
      exact le_max_right _ _
    · rw [max_eq_left hA]
      exact Cardinal.add_le_of_le (le_max_left _ _) (le_max_left _ _)
        (le_max_of_le_right le_add_self)
  have hidx_le : #Idx ≤ max ℵ₀ (Cardinal.lift.{max u v} #A + Cardinal.lift.{w} L.card) := by
    have hprod : #Idx ≤ #(L.Formula (A ⊕ Fin 1)) * ℵ₀ := by
      refine (Cardinal.mk_subtype_le _).trans_eq ?_
      rw [Cardinal.mk_prod, Cardinal.mk_nat]
      simp [Cardinal.lift_aleph0]
    exact hprod.trans <| (mul_le_mul' hform_le le_rfl).trans_eq <|
      Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) (by simp)
  exact hle_sigma.trans <| hsigma_le.trans <|
    (mul_le_mul' hidx_le le_rfl).trans_eq <|
      Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) (by simp)

/-- General universe-polymorphic cardinal upper bound on `L.dcl M A`. -/
theorem lift_card_dcl_le (A : Set M) :
    Cardinal.lift.{max u v} #(L.dcl M A) ≤
      max ℵ₀ (Cardinal.lift.{max u v} #A + Cardinal.lift.{w} L.card) :=
  (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset (dcl_subset_acl A))).trans
    (lift_card_acl_le A)

end CountableAndCardinalBounds

section WitnessesAndSharpness

private def singleEdgeGraph : SimpleGraph ℤ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega) (fun ⟨_, _⟩ ↦ by omega)⟩

private lemma singleEdgeGraph_adj_iff (x y : ℤ) :
    singleEdgeGraph.Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) :=
  Iff.rfl

/-- Positive non-vacuity witness: on `ℤ` with the single-edge graph `0 ~ 1` over `Language.graph`,
`dcl ∅ = ∅ ⊂ {0, 1} ⊆ acl ∅`, `Countable Language.graph.Symbols`, and `acl ∅` is countable. -/
theorem exists_infinite_dcl_ssubset_acl_countable_bound :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : Infinite N) (_ : L₀.Structure N)
      (_ : Countable L₀.Symbols),
      L₀.dcl N ∅ ⊂ L₀.acl N ∅ ∧ (L₀.acl N ∅).Countable := by
  let _ : Language.graph.Structure ℤ := singleEdgeGraph.structure
  have hsym : Countable Language.graph.Symbols := by
    have hfun : Countable (Σ n, Language.graph.Functions n) := by infer_instance
    have hrel : Countable (Σ n, Language.graph.Relations n) := by
      refine Function.Injective.countable
        (f := fun p : (Σ n, Language.graph.Relations n) ↦ match p with | ⟨2, .adj⟩ => (0 : ℕ))
        fun a b _ ↦ ?_
      rcases a with ⟨n, ra⟩
      rcases b with ⟨m, rb⟩
      cases ra
      cases rb
      rfl
    change Countable ((Σ n, Language.graph.Functions n) ⊕ (Σ n, Language.graph.Relations n))
    infer_instance
  refine ⟨Language.graph, ℤ, inferInstance, singleEdgeGraph.structure, hsym, ?_, ?_⟩
  · have hdcl : Language.graph.dcl ℤ ∅ = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      by_cases hx01 : x = 0 ∨ x = 1
      · let σ : Equiv.Perm ℤ := Equiv.swap 0 1
        let e : ℤ ≃[Language.graph] ℤ :=
          { toEquiv := σ
            map_fun' := fun f ↦ Empty.elim f
            map_rel' := fun {m} R v ↦ by
              rcases R with ⟨⟩
              change singleEdgeGraph.Adj (σ (v 0)) (σ (v 1)) ↔ singleEdgeGraph.Adj (v 0) (v 1)
              simp only [singleEdgeGraph_adj_iff, σ]
              have hsw0 : Equiv.swap (0 : ℤ) 1 (v 0) = 0 ↔ v 0 = 1 := by
                simp [Equiv.swap_apply_eq_iff]
              have hsw1 : Equiv.swap (0 : ℤ) 1 (v 0) = 1 ↔ v 0 = 0 := by
                simp [Equiv.swap_apply_eq_iff]
              have hw0 : Equiv.swap (0 : ℤ) 1 (v 1) = 0 ↔ v 1 = 1 := by
                simp [Equiv.swap_apply_eq_iff]
              have hw1 : Equiv.swap (0 : ℤ) 1 (v 1) = 1 ↔ v 1 = 0 := by
                simp [Equiv.swap_apply_eq_iff]
              rw [hsw0, hsw1, hw0, hw1]
              tauto }
        have hfix : σ x = x := e.dcl_pointwise_fixpoint (by simp) hx
        rcases hx01 with rfl | rfl
        · exact absurd hfix (by simp [σ])
        · exact absurd hfix (by simp [σ])
      · have hx0 : x ≠ 0 := fun h ↦ hx01 (Or.inl h)
        have hx1 : x ≠ 1 := fun h ↦ hx01 (Or.inr h)
        let y : ℤ := if x = 2 then 3 else 2
        have hy0 : y ≠ 0 := by dsimp [y]; split_ifs <;> omega
        have hy1 : y ≠ 1 := by dsimp [y]; split_ifs <;> omega
        have hxy : x ≠ y := by dsimp [y]; split_ifs <;> omega
        let σ : Equiv.Perm ℤ := Equiv.swap x y
        let e : ℤ ≃[Language.graph] ℤ :=
          { toEquiv := σ
            map_fun' := fun f ↦ Empty.elim f
            map_rel' := fun {m} R v ↦ by
              rcases R with ⟨⟩
              change singleEdgeGraph.Adj (σ (v 0)) (σ (v 1)) ↔ singleEdgeGraph.Adj (v 0) (v 1)
              simp only [singleEdgeGraph_adj_iff]
              have hfix0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx0.symm hy0.symm
              have hfix1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne hx1.symm hy1.symm
              have hv00 : σ (v 0) = 0 ↔ v 0 = 0 := by
                conv_lhs => rw [← hfix0]
                exact σ.injective.eq_iff
              have hv01 : σ (v 0) = 1 ↔ v 0 = 1 := by
                conv_lhs => rw [← hfix1]
                exact σ.injective.eq_iff
              have hv10 : σ (v 1) = 0 ↔ v 1 = 0 := by
                conv_lhs => rw [← hfix0]
                exact σ.injective.eq_iff
              have hv11 : σ (v 1) = 1 ↔ v 1 = 1 := by
                conv_lhs => rw [← hfix1]
                exact σ.injective.eq_iff
              rw [hv00, hv01, hv10, hv11] }
        have hfix : σ x = x := e.dcl_pointwise_fixpoint (by simp) hx
        exact hxy (by simpa [σ] using hfix.symm)
    have h0acl : (0 : ℤ) ∈ Language.graph.acl ℤ ∅ := by
      let φ : Language.graph.Formula ((∅ : Set ℤ) ⊕ Fin 1) :=
        BoundedFormula.ex
          (Language.adj.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inr 0)))
      refine fiberCardLeFormula_acl_mem_iff.mpr ⟨φ, 2, ?_, ?_⟩
      · simp only [φ, Formula.Realize, BoundedFormula.realize_ex,
          BoundedFormula.realize_rel₂, Term.realize_var]
        refine ⟨1, ?_⟩
        change singleEdgeGraph.Adj 0 1
        exact (singleEdgeGraph_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
      · rw [realize_fiberCardLeFormula_iff_encard_le]
        have hsub : {y : ℤ | φ.Realize (Sum.elim Subtype.val (fun _ ↦ y))} ⊆ ({0, 1} : Set ℤ) := by
          intro y hy
          simp only [Set.mem_ofPred_eq, φ, Formula.Realize, BoundedFormula.realize_ex,
            BoundedFormula.realize_rel₂, Term.realize_var] at hy
          obtain ⟨z, hz⟩ := hy
          change singleEdgeGraph.Adj y z at hz
          rw [singleEdgeGraph_adj_iff] at hz
          rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        refine (encard_le_encard hsub).trans ?_
        calc
          ({0, 1} : Set ℤ).encard ≤ ({0} : Set ℤ).encard + ({1} : Set ℤ).encard :=
            encard_union_le {0} {1}
          _ = 2 := by norm_num [Set.encard_singleton]
    rw [hdcl]
    exact empty_ssubset.mpr ⟨0, h0acl⟩
  · simpa using @acl_finiteParam_countable_bound Language.graph ℤ singleEdgeGraph.structure hsym ∅

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hdiag := congrFun hn n
  dsimp [g] at hdiag
  cases f n n <;> simp at hdiag

private lemma not_countable_univ_nat_to_bool : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hcount
  have := hcount.to_subtype
  exact not_countable_nat_to_bool <|
    Function.Injective.countable (f := fun x : ℕ → Bool ↦ (⟨x, mem_univ x⟩ : Set.univ))
      fun _ _ h ↦ congrArg Subtype.val h

/-- Sharpness witness for countability of parameter set: in a countable language, allowing an
uncountable parameter set can make `L.acl M A` uncountable. -/
theorem exists_uncountable_acl_of_uncountable_params :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : L₀.Structure N) (_ : Countable L₀.Symbols)
      (A : Set N), ¬ (L₀.acl N A).Countable := by
  let _ : Language.empty.Structure (ℕ → Bool) := Language.emptyStructure
  refine ⟨Language.empty, ℕ → Bool, Language.emptyStructure, inferInstance, Set.univ, ?_⟩
  have huniv : Language.empty.acl (ℕ → Bool) Set.univ = Set.univ :=
    eq_univ_of_forall fun x ↦ (Language.empty.acl (ℕ → Bool)).le_closure _ (mem_univ x)
  rw [huniv]
  exact not_countable_univ_nat_to_bool

/-- Sharpness witness for `[Countable L.Symbols]`: in an uncountable language, even `L.acl M ∅`
can be uncountable. -/
theorem exists_uncountable_acl_of_uncountable_language :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : L₀.Structure N),
      ¬ Countable L₀.Symbols ∧ ¬ (L₀.acl N ∅).Countable := by
  let L₀ : Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun k ↦ if k = 1 then (ℕ → Bool) else Empty }
  let S : L₀.Structure (ℕ → Bool) :=
    { funMap := fun f _ ↦ Empty.elim f
      RelMap := fun {k} R x ↦ match k, R with
        | 1, R => x 0 = R }
  refine ⟨L₀, ℕ → Bool, S, ?_, ?_⟩
  · intro hcount
    have hinj : Function.Injective (fun f : ℕ → Bool ↦
        (Sum.inr ⟨1, f⟩ : L₀.Symbols)) := by
      intro f g hfg
      have hsig := Sum.inr.inj hfg
      exact eq_of_heq (Sigma.mk.inj hsig).2
    exact not_countable_nat_to_bool hinj.countable
  · have huniv : L₀.acl (ℕ → Bool) ∅ = Set.univ := by
      refine eq_univ_of_forall fun f ↦ dcl_subset_acl ∅ ?_
      rw [mem_dcl_iff, definable₁_iff_exists_formula_sum']
      let R : L₀.Relations 1 := f
      refine ⟨R.boundedFormula₁ (Term.var (Sum.inl (Sum.inr 0))), fun y ↦ ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_rel₁, Term.realize_var]
      change y = f ↔ y = f
      rfl
    rw [huniv]
    exact not_countable_univ_nat_to_bool

end WitnessesAndSharpness

end ModelTheory.BFScatteredClosureInterop
