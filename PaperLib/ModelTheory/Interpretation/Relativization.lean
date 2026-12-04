/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Interpretation.FullMorleyization
public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.Cardinal.Continuum

import TauCeti.ModelTheory.ModelExistence.OmittingTypes

/-!
# Definable Relativization, Vaught's Omitting-Types Lifting, and Spectrum Monotonicity

This module develops the induced $L^*$-structure $\theta(M)^*$
(`FirstOrder.Language.relativizedStructure`) on the parameter-free definable subset
$\theta(M) \subseteq M$ (`FirstOrder.Language.definableSubtype`) cut out by a unary first-order
formula $\theta(x)$, syntactic relativization of $L^*$-formulas to $\theta$
(`FirstOrder.Language.BoundedFormula.foMorleyRelativize`), the relativized theory $T_\theta$
(`FirstOrder.Language.Theory.relativize`) and its completeness when $T$ is complete, Vaught's
omitting-types lifting theorem showing that every countable nonempty model of $T_\theta$ is
isomorphic to $\theta(M)^*$ for a countable model $M \models T$, the countable isomorphism-spectrum
inequality $I(T_\theta, \aleph_0) \le I(T, \aleph_0)$ together with the general continuum upper
bound $I(T, \aleph_0) \le \mathfrak{c}$, and the concrete relativization witness on
$(\mathbb{Z}, \le, 0)$ cutting out $\{x \in \mathbb{Z} \mid 0 \le x\} \simeq \mathbb{N}$. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `FirstOrder.Language.definableSubtype`, `FirstOrder.Language.relativizedStructure`,
  `FirstOrder.Language.Equiv.relativizedEquiv`: the definable subtype $\theta(M)$, its induced
  $L^*$-structure $\theta(M)^*$, and functoriality on first-order $L$-isomorphisms.
* `FirstOrder.Language.formulaAtLast`, `FirstOrder.Language.BoundedFormula.foMorleyRelativize`,
  `FirstOrder.Language.Theory.relativize`, `FirstOrder.Language.existsFormulaSentence`:
  syntactic relativization of bounded $L^*$-formulas to $\theta$, the relativized theory
  $T_\theta$, and the nonemptiness sentence $\exists x\,\theta(x)$.
* `FirstOrder.Language.intNonnegOrderFormula`, `FirstOrder.Language.intOrderZeroStructure`,
  `FirstOrder.Language.definableSubtypeIntNonnegOrderEquivNat`: concrete relativization setup on
  $(\mathbb{Z}, \le, 0)$ cutting out $\{x \in \mathbb{Z} \mid 0 \le x\} \simeq \mathbb{N}$.

## Main results

* `FirstOrder.Language.BoundedFormula.realize_foMorleyRelativize`,
  `FirstOrder.Language.Sentence.realize_foMorleyRelativize`,
  `FirstOrder.Language.Theory.model_relativize`: exact semantic equivalence between $\theta(M)^*$
  and syntactic relativization in $M$.
* `FirstOrder.Language.Theory.IsComplete.relativize_eq_completeTheory`,
  `FirstOrder.Language.Theory.IsComplete.isComplete_relativize`,
  `FirstOrder.Language.Theory.IsComplete.isComplete_relativize_of_entails`: identification of
  $T_\theta$ with $\mathrm{Th}_{L^*}(\theta(M)^*)$ and completeness when $T$ is complete.
* `FirstOrder.Language.Theory.IsComplete.exists_countable_model_relativized_equiv`,
  `FirstOrder.Language.Theory.IsComplete.isomorphismSpectrum_aleph0_relativize_le`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_aleph0_le_continuum`,
  `FirstOrder.Language.Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_relativize`:
  Vaught's omitting-types lifting theorem for $T_\theta$, countable spectrum monotonicity
  $I(T_\theta, \aleph_0) \le I(T, \aleph_0)$, the general countable-spectrum upper bound
  $I(T, \aleph_0) \le \mathfrak{c}$, and continuum lifting.
* `FirstOrder.Language.relativizedStructure_intNonnegOrder_models`: non-vacuity witness showing
  that $\{x \in \mathbb{Z} \mid 0 \le x\}$ is nontrivial and models the complete relativized theory
  of $(\mathbb{Z}, \le, 0)$.

## References

* W. Hodges, *Model Theory* (1993), Cambridge University Press, Ch. 5 (§5.1, Relativization and
  interpretations) and Ch. 7 (§7.2, Omitting types), doi:10.1017/cbo9780511551574, ISBN
  978-0-521-30442-9.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 4 (§4.3,
  Interpretations and relativization) and Ch. 6 (§6.2, Omitting types), ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 1 (§1.3, Morleyization) and Ch. 4 (§4.2, Omitting Types Theorem),
  doi:10.1017/cbo9781139015417.

## Tags

model theory, relativization, full Morleyization, omitting types, isomorphism spectrum
-/

public section

open Cardinal FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelClasses_def carrierModelEquivOfEquiv
    card_carrierModelClasses_eq_isomorphismSpectrum isomorphismSpectrum)

universe u v w w'

namespace FirstOrder.Language

/-! ### Private Helpers -/

private lemma comp_vecCons_one {α β : Type*} (f : α → β) (x : α) : f ∘ ![x] = ![f x] := by
  funext i
  rw [Fin.eq_zero i]
  rfl

private lemma vecCons_one_eq_snoc {α : Type*} (x : α) : ![x] = Fin.snoc finZeroElim x := by
  funext i
  rw [Fin.eq_zero i]
  rfl

private lemma fun_fin1_eq_snoc {α : Type*} (f : Fin 1 → α) :
    f = Fin.snoc finZeroElim (f 0) := by
  funext i
  rw [Fin.eq_zero i]
  rfl

private lemma map_snoc {α β : Type*} (f : α → β) {k : ℕ} (xs : Fin k → α) (x : α) :
    (fun i : Fin (k + 1) ↦ f (Fin.snoc (α := fun _ ↦ α) xs x i)) =
      Fin.snoc (α := fun _ ↦ β) (fun j ↦ f (xs j)) (f x) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-! ### Induced Substructure $\theta(M)^*$ and Relativized Theory $T_\theta$ -/

section Relativization

variable {L : Language.{u, v}}

/-- The definable subtype $\theta(M) = \{x \in M \mid M \models \theta(x)\}$ cut out by a unary
formula $\theta : L.\mathrm{Formula}\;(\mathrm{Fin}\;1)$. -/
abbrev definableSubtype (θ : L.Formula (Fin 1)) (M : Type w) [L.Structure M] : Type w :=
  { x : M // θ.Realize ![x] }

/-- Subtype characterization for `definableSubtype θ M`. -/
theorem definableSubtype_def (θ : L.Formula (Fin 1)) (M : Type w) [L.Structure M] :
    definableSubtype θ M = { x : M // θ.Realize ![x] } := rfl

/-- The induced $L^*$-structure $\theta(M)^*$ on the definable subset $\theta(M)$, where each
relation symbol $\varphi : L.\mathrm{BoundedFormula}\;\mathrm{Empty}\;n$ holds on a tuple in
$\theta(M)$ iff $\varphi$ holds on its underlying tuple in $M$. -/
@[expose, instance_reducible]
def relativizedStructure (θ : L.Formula (Fin 1)) (M : Type w) [L.Structure M] :
    (fullMorleyize L).Structure (definableSubtype θ M) where
  funMap f _ := Empty.elim f
  RelMap φ xs := φ.Realize Empty.elim (fun i ↦ (xs i).1)

/-- Semantic characterization of relation symbols in `relativizedStructure θ M`. -/
@[simp, grind =]
theorem relativizedStructure_relMap {θ : L.Formula (Fin 1)} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (xs : Fin n → definableSubtype θ M) :
    @Structure.RelMap (fullMorleyize L) (definableSubtype θ M) (relativizedStructure θ M) n φ xs ↔
      φ.Realize Empty.elim (fun i ↦ (xs i).1) := Iff.rfl

/-- An $L$-isomorphism $e : M \simeq[L] N$ restricts to an $L^*$-isomorphism
$\theta(M)^* \simeq[L^*] \theta(N)^*$. -/
@[expose]
def Equiv.relativizedEquiv (θ : L.Formula (Fin 1)) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    @Language.Equiv (fullMorleyize L) (definableSubtype θ M) (definableSubtype θ N)
      (relativizedStructure θ M) (relativizedStructure θ N) :=
  let instM : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  let instN : (fullMorleyize L).Structure (definableSubtype θ N) := relativizedStructure θ N
  { toEquiv :=
      { toFun := fun x ↦ ⟨e x.1, by
          rw [← comp_vecCons_one e x.1]
          exact (StrongHomClass.realize_formula e θ).mpr x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rw [← comp_vecCons_one e.symm y.1]
          exact (StrongHomClass.realize_formula e.symm θ).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    map_fun' := fun f _ ↦ Empty.elim f
    map_rel' := fun {_} φ xs ↦ by
      change φ.Realize Empty.elim (e ∘ fun i ↦ (xs i).1) ↔ φ.Realize Empty.elim (fun i ↦ (xs i).1)
      have hcomp : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun x ↦ Empty.elim x
      simpa only [hcomp] using
        StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := fun i ↦ (xs i).1) }

/-- Underlying value of `Equiv.relativizedEquiv θ e` on `x : definableSubtype θ M`. -/
theorem Equiv.relativizedEquiv_toEquiv_coe (θ : L.Formula (Fin 1)) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (x : definableSubtype θ M) :
    ((@Language.Equiv.toEquiv (fullMorleyize L) (definableSubtype θ M) (definableSubtype θ N)
      (relativizedStructure θ M) (relativizedStructure θ N) (e.relativizedEquiv θ)) x).1 =
      e x.1 := rfl

/-- Underlying formula `θ` placed at the last bound variable `Fin.last n` in context
`(α, n + 1)`. -/
@[expose]
def formulaAtLast (θ : L.Formula (Fin 1)) (α : Type*) (n : ℕ) : L.BoundedFormula α (n + 1) :=
  (BoundedFormula.relabel
    (fun _ : Fin 1 ↦ (Sum.inr (Fin.last n) : α ⊕ Fin (n + 1))) θ).castLE (by omega)

/-- Realization of `formulaAtLast θ α n` on `Fin.snoc xs x` coincides with realization of `θ` at
`x`. -/
@[simp, grind =]
theorem realize_formulaAtLast {M : Type w} [L.Structure M] {θ : L.Formula (Fin 1)}
    {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) (x : M) :
    (formulaAtLast θ α n).Realize v (Fin.snoc xs x) ↔ θ.Realize ![x] := by
  dsimp only [formulaAtLast]
  rw [BoundedFormula.realize_castLE_of_eq (n := n + 1) (m := (n + 1) + 0) (by omega),
    BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize, iff_iff_eq]
  congr 1
  funext i
  rw [Fin.eq_zero i]
  simp

/-- Syntactic relativization of an $L^*$-formula to the unary $L$-formula $\theta$: replaces each
relation atom $R_\varphi(\bar t)$ by $\varphi(\bar t)$ and relativizes every universal quantifier
$\forall x\,\psi$ to $\forall x\,(\theta(x) \to \psi)$. -/
@[expose]
def BoundedFormula.foMorleyRelativize (θ : L.Formula (Fin 1)) {α : Type*} :
    ∀ {n : ℕ}, (fullMorleyize L).BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (foMorleyTermToL t₁) (foMorleyTermToL t₂)
  | _, .rel φ ts => BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ
  | _, .imp ψ₁ ψ₂ => (foMorleyRelativize θ ψ₁).imp (foMorleyRelativize θ ψ₂)
  | n, .all ψ => ((formulaAtLast θ α n).imp (foMorleyRelativize θ ψ)).all

/-- Relativization of `.falsum` is `.falsum`. -/
@[simp, grind =]
theorem BoundedFormula.foMorleyRelativize_falsum (θ : L.Formula (Fin 1)) {α : Type*} {n : ℕ} :
    BoundedFormula.foMorleyRelativize θ (.falsum : (fullMorleyize L).BoundedFormula α n) =
      .falsum := rfl

/-- Relativization of an equality atom converts both terms to `L`-variable terms. -/
@[simp, grind =]
theorem BoundedFormula.foMorleyRelativize_equal (θ : L.Formula (Fin 1)) {α : Type*} {n : ℕ}
    (t₁ t₂ : (fullMorleyize L).Term (α ⊕ Fin n)) :
    BoundedFormula.foMorleyRelativize θ (.equal t₁ t₂) =
      .equal (foMorleyTermToL t₁) (foMorleyTermToL t₂) := rfl

/-- Relativization of a Morleyization relation atom relabels the underlying `L`-formula. -/
@[simp, grind =]
theorem BoundedFormula.foMorleyRelativize_rel (θ : L.Formula (Fin 1)) {α : Type*} {n l : ℕ}
    (φ : L.BoundedFormula Empty l) (ts : Fin l → (fullMorleyize L).Term (α ⊕ Fin n)) :
    BoundedFormula.foMorleyRelativize θ (.rel φ ts) =
      BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ := rfl

/-- Relativization commutes with implication. -/
@[simp, grind =]
theorem BoundedFormula.foMorleyRelativize_imp (θ : L.Formula (Fin 1)) {α : Type*} {n : ℕ}
    (ψ₁ ψ₂ : (fullMorleyize L).BoundedFormula α n) :
    BoundedFormula.foMorleyRelativize θ (ψ₁.imp ψ₂) =
      (BoundedFormula.foMorleyRelativize θ ψ₁).imp (BoundedFormula.foMorleyRelativize θ ψ₂) := rfl

/-- Relativization of a universal quantifier guards the bound variable by `formulaAtLast θ`. -/
@[simp, grind =]
theorem BoundedFormula.foMorleyRelativize_all (θ : L.Formula (Fin 1)) {α : Type*} {n : ℕ}
    (ψ : (fullMorleyize L).BoundedFormula α (n + 1)) :
    BoundedFormula.foMorleyRelativize θ ψ.all =
      ((formulaAtLast θ α n).imp (BoundedFormula.foMorleyRelativize θ ψ)).all := rfl

/-- **Fundamental relativization theorem**: an $L^*$-formula $\psi$ holds in the induced structure
$\theta(M)^*$ if and only if its syntactic relativization `foMorleyRelativize θ ψ` holds in $M$. -/
@[simp, grind =]
theorem BoundedFormula.realize_foMorleyRelativize {M : Type w} [L.Structure M]
    (θ : L.Formula (Fin 1)) {α : Type*} {n : ℕ}
    (ψ : (fullMorleyize L).BoundedFormula α n)
    (v : α → definableSubtype θ M) (xs : Fin n → definableSubtype θ M) :
    @BoundedFormula.Realize (fullMorleyize L) (definableSubtype θ M)
        (relativizedStructure θ M) α n ψ v xs ↔
      (BoundedFormula.foMorleyRelativize θ ψ).Realize (fun a ↦ (v a).1) (fun i ↦ (xs i).1) := by
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize, foMorleyRelativize_equal, realize_foMorleyTerm_eq,
      realize_foMorleyTermToL]
    cases foMorleyTermVar t₁ <;> cases foMorleyTermVar t₂ <;> simp [Subtype.ext_iff]
  | rel φ ts =>
    let φ' : L.BoundedFormula Empty _ := φ
    change φ'.Realize Empty.elim (fun i ↦ ((ts i).realize (Sum.elim v xs)).1) ↔
      (BoundedFormula.relabelEmpty (fun i ↦ foMorleyTermVar (ts i)) φ').Realize
        (fun a ↦ (v a).1) (fun i ↦ (xs i).1)
    rw [BoundedFormula.realize_relabelEmpty]
    have harg : (fun i ↦ ((ts i).realize (Sum.elim v xs)).1) =
        fun i ↦ Sum.elim (fun a ↦ (v a).1) (fun j ↦ (xs j).1) (foMorleyTermVar (ts i)) := by
      funext i
      rw [realize_foMorleyTerm_eq]
      cases foMorleyTermVar (ts i) <;> rfl
    rw [harg]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, foMorleyRelativize_imp, ih₁, ih₂]
  | @all k ψ ih =>
    simp only [BoundedFormula.realize_all, foMorleyRelativize_all, BoundedFormula.realize_imp,
      realize_formulaAtLast]
    refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
    · have hx' := (ih (Fin.snoc xs ⟨x, hx⟩)).mp (h ⟨x, hx⟩)
      rwa [map_snoc Subtype.val xs ⟨x, hx⟩] at hx'
    · exact (ih (Fin.snoc xs x)).mpr (by rw [map_snoc Subtype.val xs x]; exact h x.1 x.2)

/-- Sentence-level relativization equivalence in `relativizedStructure θ M`. -/
theorem Sentence.realize_foMorleyRelativize {M : Type w} [L.Structure M]
    (θ : L.Formula (Fin 1)) (σ : (fullMorleyize L).Sentence) :
    @Sentence.Realize (fullMorleyize L) (definableSubtype θ M) (relativizedStructure θ M) σ ↔
      M ⊨ BoundedFormula.foMorleyRelativize θ σ := by
  have hv : (fun a : Empty ↦ ((default : Empty → definableSubtype θ M) a).1) = default :=
    Subsingleton.elim _ _
  have hxs : (fun i : Fin 0 ↦ ((default : Fin 0 → definableSubtype θ M) i).1) = default :=
    Subsingleton.elim _ _
  change @BoundedFormula.Realize (fullMorleyize L) (definableSubtype θ M)
      (relativizedStructure θ M) Empty 0 σ default default ↔
    (BoundedFormula.foMorleyRelativize θ σ).Realize default default
  rw [BoundedFormula.realize_foMorleyRelativize, hv, hxs]

/-- The **relativized theory** $T_\theta$ of an $L$-theory $T$ along a unary $L$-formula $\theta$:
the set of all $L^*$-sentences whose syntactic relativization to $\theta$ is entailed by $T$. -/
@[expose]
def Theory.relativize (T : L.Theory) (θ : L.Formula (Fin 1)) : (fullMorleyize L).Theory :=
  { σ | T ⊨ᵇ BoundedFormula.foMorleyRelativize θ σ }

/-- Definitional characterization of `Theory.relativize T θ`. -/
theorem Theory.relativize_def (T : L.Theory) (θ : L.Formula (Fin 1)) :
    T.relativize θ = { σ | T ⊨ᵇ BoundedFormula.foMorleyRelativize θ σ } := rfl

/-- Membership characterization for `Theory.relativize T θ`. -/
@[simp, grind =]
theorem Theory.mem_relativize {T : L.Theory} {θ : L.Formula (Fin 1)}
    {σ : (fullMorleyize L).Sentence} :
    σ ∈ T.relativize θ ↔ T ⊨ᵇ BoundedFormula.foMorleyRelativize θ σ := Iff.rfl

/-- For any nonempty model $M \models T$, the induced structure $\theta(M)^*$ models
`T.relativize θ`. -/
theorem Theory.model_relativize {T : L.Theory} (θ : L.Formula (Fin 1)) (M : Type w)
    [L.Structure M] [Nonempty M] [M ⊨ T] :
    @Theory.Model (fullMorleyize L) (definableSubtype θ M) (relativizedStructure θ M)
      (T.relativize θ) := by
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  refine ⟨fun σ hσ ↦ ?_⟩
  rw [Sentence.realize_foMorleyRelativize]
  exact hσ.realize_sentence M

/-- If $T$ is complete and $M \models T$ is nonempty, then `T.relativize θ` coincides with the
complete $L^*$-theory of $\theta(M)^*$. -/
theorem Theory.IsComplete.relativize_eq_completeTheory {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    T.relativize θ =
      @(fullMorleyize L).completeTheory (definableSubtype θ M) (relativizedStructure θ M) := by
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  ext σ
  simp only [Theory.mem_relativize, mem_completeTheory, Sentence.realize_foMorleyRelativize]
  exact (hT.realize_sentence_iff (BoundedFormula.foMorleyRelativize θ σ) M).symm

/-- If $T$ is complete and some nonempty model $M \models T$ has nonempty $\theta(M)$, then
`T.relativize θ` is complete. -/
theorem Theory.IsComplete.isComplete_relativize {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    [Nonempty (definableSubtype θ M)] :
    (T.relativize θ).IsComplete := by
  rw [hT.relativize_eq_completeTheory θ M]
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  exact completeTheory.isComplete (fullMorleyize L) (definableSubtype θ M)

/-- The sentence $\exists x\,\theta(x)$ expressing nonemptiness of the $\theta$-locus. -/
@[expose]
def existsFormulaSentence (θ : L.Formula (Fin 1)) : L.Sentence :=
  (formulaAtLast θ Empty 0).ex

/-- Definitional characterization of `existsFormulaSentence θ`. -/
theorem existsFormulaSentence_def (θ : L.Formula (Fin 1)) :
    existsFormulaSentence θ = (formulaAtLast θ Empty 0).ex := rfl

/-- Satisfaction of `existsFormulaSentence θ` in `M` is equivalent to nonemptiness of
`definableSubtype θ M`. -/
@[simp, grind =]
theorem realize_existsFormulaSentence {M : Type w} [L.Structure M] (θ : L.Formula (Fin 1)) :
    M ⊨ existsFormulaSentence θ ↔ Nonempty (definableSubtype θ M) := by
  change (formulaAtLast θ Empty 0).ex.Realize default default ↔ Nonempty (definableSubtype θ M)
  rw [BoundedFormula.realize_ex]
  simp_rw [realize_formulaAtLast]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩, fun ⟨⟨x, hx⟩⟩ ↦ ⟨x, hx⟩⟩

/-- If $T$ is complete and $T \models \exists x\,\theta(x)$, then `T.relativize θ` is complete. -/
theorem Theory.IsComplete.isComplete_relativize_of_entails {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) (hex : T ⊨ᵇ existsFormulaSentence θ) :
    (T.relativize θ).IsComplete := by
  obtain ⟨M⟩ := hT.1
  have : Nonempty (definableSubtype θ M) :=
    (realize_existsFormulaSentence θ).mp (hex.realize_sentence M)
  exact hT.isComplete_relativize θ M

end Relativization

/-! ### Vaught's Omitting-Types Lifting Theorem for $T_\theta$ -/

section VaughtLifting

variable {L : Language.{u, v}}

/-- Any $L^*$-sentence valid in `relativizedStructure θ K` for every `K ⊨ T` lies in
`T.relativize θ`. -/
private lemma mem_relativize_of_forall {T : L.Theory} (θ : L.Formula (Fin 1))
    {σ : (fullMorleyize L).Sentence}
    (h : ∀ (K : Type (max u v)) [L.Structure K],
      @Sentence.Realize (fullMorleyize L) (definableSubtype θ K)
        (relativizedStructure θ K) σ) :
    σ ∈ T.relativize θ := by
  rw [Theory.mem_relativize, Theory.models_sentence_iff]
  intro K
  exact (Sentence.realize_foMorleyRelativize θ σ).mp (h K)

/-- Replace bound variable `i : Fin k` of `φ : L.BoundedFormula Empty k` with constant `c (f i)` in
`L[[N]]`. -/
private def instBoundedConstants {N : Type w} {k : ℕ}
    (φ : L.BoundedFormula Empty k) (f : Fin k → N) : L[[N]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim f))

private lemma realize_instBoundedConstants {N : Type w} {M : Type w'}
    [Language.Structure L M] [Language.Structure L[[N]] M]
    [(L.lhomWithConstants N).IsExpansionOn M]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (f : Fin k → N) :
    M ⊨ instBoundedConstants φ f ↔
      φ.Realize Empty.elim (fun i ↦ (L.con (f i) : M)) := by
  dsimp only [instBoundedConstants]
  rw [Formula.realize_equivSentence, Formula.realize_relabel, BoundedFormula.realize_toFormula,
    iff_iff_eq]
  exact congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ (Empty.elim : Empty → M)) rfl

/-- The $L[[N]]$-theory combining $T$ with the full $L^*$-elementary diagram of $N$. -/
private def vaughtDiagramTheory (T : L.Theory) (N : Type w) [(fullMorleyize L).Structure N] :
    L[[N]].Theory :=
  (L.lhomWithConstants N).onTheory T ∪
    { σ | ∃ (k : ℕ) (φ : L.BoundedFormula Empty k) (f : Fin k → N),
      Structure.RelMap (L := fullMorleyize L) φ f ∧ σ = instBoundedConstants φ f }

private lemma relMap_not_of_not_relMap {T : L.Theory} {θ : L.Formula (Fin 1)} {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.relativize θ)
    {k : ℕ} {φ : L.BoundedFormula Empty k} {xs : Fin k → N}
    (hnot : ¬Structure.RelMap (L := fullMorleyize L) φ xs) :
    Structure.RelMap (L := fullMorleyize L) φ.not xs := by
  let σ_neg : (fullMorleyize L).Sentence :=
    ((BoundedFormula.rel φ.not (fun j ↦ Term.var (Sum.inr j))).iff
      (BoundedFormula.rel φ (fun j ↦ Term.var (Sum.inr j))).not).alls
  have hmem : σ_neg ∈ T.relativize θ := by
    refine mem_relativize_of_forall θ fun K instK ↦ ?_
    let : (fullMorleyize L).Structure (definableSubtype θ K) := relativizedStructure θ K
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_not]
    simp [BoundedFormula.Realize]
  have hreal := (BoundedFormula.realize_alls.mp (hN.realize_of_mem σ_neg hmem)) xs
  have hiff := BoundedFormula.realize_iff.mp hreal
  rw [BoundedFormula.realize_not] at hiff
  simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at hiff
  exact hiff.mpr hnot

private lemma mem_foldr_usedN {N : Type w} [DecidableEq N]
    (ds : List (Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N))) :
    ∀ d ∈ ds, ∀ i : Fin d.1,
      d.2.2 i ∈ ds.foldr (fun d acc ↦ (Finset.univ.image d.2.2) ∪ acc) ∅ := by
  induction ds with
  | nil => intro _ hd; cases hd
  | cons _ _ ih =>
    intro d hd i
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hd with rfl | hds
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Or.inr (ih d hds i)

private def mkDiagConj {N : Type w} [DecidableEq N] (usedN : Finset N) {m : ℕ}
    (enumN : Fin m ≃ usedN)
    (ds : List (Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N))) :
    (fullMorleyize L).BoundedFormula Empty m :=
  ds.foldr (fun d acc ↦ if h : ∀ i : Fin d.1, d.2.2 i ∈ usedN then
    BoundedFormula.rel d.2.1 (fun i ↦ Term.var (Sum.inr (enumN.symm ⟨d.2.2 i, h i⟩))) ⊓ acc
  else acc) ⊤

private lemma realize_mkDiagConj_of_forall {N : Type w} [DecidableEq N]
    [(fullMorleyize L).Structure N] (usedN : Finset N) {m : ℕ} (enumN : Fin m ≃ usedN)
    (ds : List (Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N)))
    (hds : ∀ d ∈ ds, Structure.RelMap (L := fullMorleyize L) d.2.1 d.2.2) :
    (mkDiagConj usedN enumN ds).Realize default (fun j ↦ (enumN j).1) := by
  induction ds with
  | nil => simp [mkDiagConj]
  | cons d ds ih =>
    simp only [mkDiagConj, List.foldr_cons]
    split_ifs with h
    · refine BoundedFormula.realize_inf.mpr
        ⟨?_, ih fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')⟩
      have harg : (fun i : Fin d.1 ↦
          (Term.var (Sum.inr (enumN.symm ⟨d.2.2 i, h i⟩)) :
            (fullMorleyize L).Term (Empty ⊕ Fin m)).realize
            (Sum.elim default (fun j ↦ (enumN j).1))) =
          d.2.2 := funext fun i ↦ by
        simp only [Term.realize_var, Sum.elim_inr]
        exact congrArg Subtype.val (enumN.apply_symm_apply ⟨d.2.2 i, h i⟩)
      simpa only [BoundedFormula.Realize, harg] using hds d List.mem_cons_self
    · exact ih fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')

private lemma realize_mkDiagConj_extract {N : Type w} [DecidableEq N] {M : Type*} [L.Structure M]
    {θ : L.Formula (Fin 1)} (usedN : Finset N) {m : ℕ} (enumN : Fin m ≃ usedN)
    {ms : Fin m → definableSubtype θ M}
    (ds : List (Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N)))
    (hds : @BoundedFormula.Realize (fullMorleyize L) (definableSubtype θ M)
      (relativizedStructure θ M) Empty m (mkDiagConj usedN enumN ds) default ms) :
    ∀ d ∈ ds, (h : ∀ i : Fin d.1, d.2.2 i ∈ usedN) →
      d.2.1.Realize Empty.elim (fun i ↦ (ms (enumN.symm ⟨d.2.2 i, h i⟩)).1) := by
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  intro d hd h
  induction ds with
  | nil => cases hd
  | cons _ _ ih =>
    simp only [mkDiagConj, List.foldr_cons] at hds
    split_ifs at hds with h'
    · obtain ⟨hhead, htail⟩ := BoundedFormula.realize_inf.mp hds
      rcases List.mem_cons.mp hd with rfl | hmem
      · simpa only [BoundedFormula.Realize, relativizedStructure_relMap, Term.realize_var,
          Sum.elim_inr] using hhead
      · exact ih htail hmem
    · rcases List.mem_cons.mp hd with rfl | hmem
      · exact absurd h h'
      · exact ih hds hmem

private lemma vaughtDiagramTheory_satisfiable {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) {N : Type w} [(fullMorleyize L).Structure N]
    (hN : N ⊨ T.relativize θ) :
    (vaughtDiagramTheory T N).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T0 hT0
  -- Step 1: Collect the finite diagram atoms in `T0` and package them into one conjunction.
  let diagList : List (Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N)) :=
    T0.toList.filterMap fun σ ↦
      if h : ∃ (k : ℕ) (φ : L.BoundedFormula Empty k) (f : Fin k → N),
          Structure.RelMap (L := fullMorleyize L) φ f ∧ σ = instBoundedConstants φ f then
        some ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
      else none
  let usedN : Finset N := diagList.foldr (fun d acc ↦ (Finset.univ.image d.2.2) ∪ acc) ∅
  let enumN : Fin usedN.card ≃ usedN := (Fintype.equivFinOfCardEq (Fintype.card_coe usedN)).symm
  have hmem_used : ∀ d ∈ diagList, ∀ i : Fin d.1, d.2.2 i ∈ usedN := mem_foldr_usedN diagList
  let conjFormula : (fullMorleyize L).BoundedFormula Empty usedN.card :=
    mkDiagConj usedN enumN diagList
  -- Step 2: Reflect the existential closure `conjFormula.exs` from `N` to `T` via completeness.
  have hN_exs : N ⊨ conjFormula.exs := by
    refine BoundedFormula.realize_exs.mpr ⟨fun j ↦ (enumN j).1,
      realize_mkDiagConj_of_forall usedN enumN diagList fun d hd ↦ ?_⟩
    simp only [diagList, List.mem_filterMap, Finset.mem_toList] at hd
    obtain ⟨σ, _, hσ⟩ := hd
    split_ifs at hσ with hex
    cases hσ
    exact hex.choose_spec.choose_spec.choose_spec.1
  have hT_exs : T ⊨ᵇ BoundedFormula.foMorleyRelativize θ conjFormula.exs := by
    rcases hT.2 (BoundedFormula.foMorleyRelativize θ conjFormula.exs) with hpos | hneg
    · exact hpos
    · exact False.elim
        ((Sentence.realize_not N).mp (hN.realize_of_mem conjFormula.exs.not hneg) hN_exs)
  -- Step 3: Realize `conjFormula` in `θ(M)^*` for a model `M ⊨ T` and interpret `L[[N]]`.
  obtain ⟨M⟩ := hT.1
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  obtain ⟨ms, hms⟩ := BoundedFormula.realize_exs.mp
    ((Sentence.realize_foMorleyRelativize θ conjFormula.exs).mpr (hT_exs.realize_sentence M))
  let interpN : N → M := fun a ↦
    if ha : a ∈ usedN then (ms (enumN.symm ⟨a, ha⟩)).1 else Classical.arbitrary M
  let : (constantsOn N).Structure M := constantsOn.structure interpN
  have hMT : M ⊨ (L.lhomWithConstants N).onTheory T :=
    (LHom.onTheory_model (L.lhomWithConstants N) T).mpr M.is_model
  have hMT0 : M ⊨ (T0 : L[[N]].Theory) := ⟨fun σ hσ ↦ by
    rcases hT0 hσ with hL | hdiag
    · exact hMT.realize_of_mem σ hL
    · have hhex : ∃ (k : ℕ) (φ : L.BoundedFormula Empty k) (f : Fin k → N),
          Structure.RelMap (L := fullMorleyize L) φ f ∧ σ = instBoundedConstants φ f := hdiag
      let d₀ : Σ k : ℕ, L.BoundedFormula Empty k × (Fin k → N) :=
        ⟨hhex.choose, hhex.choose_spec.choose, hhex.choose_spec.choose_spec.choose⟩
      have hd₀_mem : d₀ ∈ diagList := by
        simp only [diagList, List.mem_filterMap, Finset.mem_toList]
        exact ⟨σ, hσ, by rw [dite_eq_left_of_eq_true (eq_true hhex)]⟩
      rw [hhex.choose_spec.choose_spec.choose_spec.2, realize_instBoundedConstants]
      have hd₀_real := realize_mkDiagConj_extract usedN enumN diagList hms d₀ hd₀_mem
        (hmem_used d₀ hd₀_mem)
      have hcon : (fun i : Fin d₀.1 ↦ (L.con (d₀.2.2 i) : M)) =
          fun i : Fin d₀.1 ↦ (ms (enumN.symm ⟨d₀.2.2 i, hmem_used d₀ hd₀_mem i⟩)).1 :=
        funext fun i ↦ by change interpN (d₀.2.2 i) = _; simp [interpN, hmem_used d₀ hd₀_mem i]
      rwa [hcon]⟩
  exact Theory.Model.isSatisfiable M

/-- The partial 1-type $\Sigma(x) = \{\theta(x)\} \cup \{x \ne c_n \mid n \in N\}$ in `L[[N]]`. -/
private def vaughtOmitType (θ : L.Formula (Fin 1)) (N : Type w) :
    Set (L[[N]].BoundedFormula Empty 1) :=
  insert ((L.lhomWithConstants N).onBoundedFormula (formulaAtLast θ Empty 0))
    (Set.range fun n : N ↦
      (BoundedFormula.equal (Term.var (Sum.inr 0)) (L.con n).term).not)

/-- Abstract all constants of `L[[N]]` occurring in `ψ : L[[N]].BoundedFormula Empty 1` into a
finite tuple of `N`-elements and an `L`-formula `φ : L.BoundedFormula Empty (1 + m)`. -/
private lemma abstractConstants_boundedFormula_one {N : Type w}
    (ψ : L[[N]].BoundedFormula Empty 1) :
    ∃ (m : ℕ) (φ : L.BoundedFormula Empty (1 + m)) (ns : Fin m → N),
      ∀ (M : Type*) [Language.Structure L M] [Language.Structure L[[N]] M]
        [(L.lhomWithConstants N).IsExpansionOn M] (x : M),
        ψ.Realize Empty.elim ![x] ↔
          φ.Realize Empty.elim (Fin.append ![x] (fun j ↦ (L.con (ns j) : M))) := by
  classical
  let ψ' : L.BoundedFormula (N ⊕ Empty) 1 := BoundedFormula.constantsVarsEquiv ψ
  let S : Finset (N ⊕ Empty) := ψ'.freeVarFinset
  let m : ℕ := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ns : Fin m → N := fun j ↦
    match (e j).1 with
    | Sum.inl a => a
    | Sum.inr emp => Empty.elim emp
  let ψ_res : L.BoundedFormula (Fin m) 1 := ψ'.restrictFreeVar e.symm
  let swap : Fin m ⊕ Fin 1 → Empty ⊕ Fin (1 + m) :=
    Sum.elim (fun j ↦ Sum.inr (Fin.natAdd 1 j)) (fun i ↦ Sum.inr (Fin.castAdd m i))
  let φ : L.BoundedFormula Empty (1 + m) :=
    (BoundedFormula.relabel swap ψ_res.toFormula).castLE (by omega)
  refine ⟨m, φ, ns, fun M _ _ _ x ↦ ?_⟩
  rw [← BoundedFormula.realize_constantsVarsEquiv (M := M) (v := Empty.elim) (xs := ![x])]
  have h1 : ψ_res.Realize (fun j : Fin m ↦ (L.con (ns j) : M)) ![x] ↔
      ψ'.Realize (Sum.elim (fun a : N ↦ (L.con a : M)) Empty.elim) ![x] := by
    refine BoundedFormula.realize_restrictFreeVar _ (fun a ↦ ?_)
    have hval : (e (e.symm a)).1 = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    rcases ha : a.1 with n | emp
    · simp only [ns, hval, ha, Sum.elim_inl]
    · exact Empty.elim emp
  rw [← h1]
  dsimp only [φ]
  rw [BoundedFormula.realize_castLE_of_eq (n := 1 + m) (m := (1 + m) + 0) (by omega),
    BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize,
    BoundedFormula.realize_toFormula, iff_iff_eq]
  congr 1
  · funext j
    simp only [Function.comp_apply, swap, Sum.elim_inl, Sum.elim_inr]
    have hidx : Fin.cast (by omega : 1 + m + 0 = 1 + m) (Fin.castAdd 0 (Fin.natAdd 1 j)) =
        Fin.natAdd 1 j := rfl
    rw [hidx, Fin.append_right]
  · funext i
    rw [Fin.eq_zero i]
    simp only [Function.comp_apply, swap, Sum.elim_inr]
    have hidx : Fin.cast (by omega : 1 + m + 0 = 1 + m) (Fin.castAdd 0 (Fin.castAdd m 0)) =
        Fin.castAdd m 0 := rfl
    rw [hidx, Fin.append_left]

private lemma vaughtOmitType_not_isolated {T : L.Theory} (θ : L.Formula (Fin 1)) {N : Type w}
    [(fullMorleyize L).Structure N] (hN : N ⊨ T.relativize θ) :
    ¬∃ ψ : L[[N]].BoundedFormula Empty 1,
      (insert ψ.exs (vaughtDiagramTheory T N)).IsSatisfiable ∧
      ∀ χ ∈ vaughtOmitType θ N, vaughtDiagramTheory T N ⊨ᵇ (ψ.imp χ).alls := by
  rintro ⟨ψ, hsat, hent⟩
  -- Step 1: Abstract the finitely many `N`-constants in `ψ` and form `∃ x, θ(x) ∧ φ_swap(y, x)`.
  obtain ⟨m, φ, ns, hφ⟩ := abstractConstants_boundedFormula_one ψ
  let swapFin : Fin (1 + m) → Empty ⊕ Fin (m + 1) := fun i ↦
    if _ : i.1 = 0 then Sum.inr (Fin.last m) else Sum.inr (Fin.castSucc ⟨i.1 - 1, by omega⟩)
  let φ_swap : L.BoundedFormula Empty (m + 1) := BoundedFormula.relabelEmpty swapFin φ
  have hφ_swap {K : Type (max (max u w) v)} [L.Structure K] (y : Fin m → K) (x : K) :
      φ_swap.Realize Empty.elim (Fin.snoc y x) ↔ φ.Realize Empty.elim (Fin.append ![x] y) := by
    rw [BoundedFormula.realize_relabelEmpty, iff_iff_eq]
    refine congrArg (BoundedFormula.Realize φ Empty.elim) (funext fun i ↦ ?_)
    by_cases h0 : i.1 = 0
    · have hi : i = Fin.castAdd m 0 := Fin.ext h0
      subst hi
      have h0' : (Fin.castAdd m (0 : Fin 1)).1 = 0 := rfl
      simp only [swapFin, h0', ↓reduceDIte, Sum.elim_inr, Fin.snoc_last, Fin.append_left]
      rfl
    · have hi : i = Fin.natAdd 1 ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi]
      simp only [swapFin, Fin.val_natAdd, show ¬(1 + (i.1 - 1) = 0) by omega, ↓reduceDIte,
        Sum.elim_inr, Fin.snoc_castSucc, Fin.append_right]
      congr 1; ext; dsimp; omega
  let θ_last : L.BoundedFormula Empty (m + 1) := formulaAtLast θ Empty m
  let ex_φ : L.BoundedFormula Empty m := (θ_last ⊓ φ_swap).ex
  -- Step 2: Show `N` satisfies `R_{ex_φ}(ns)`, contradicting `ex_φ.not` if it failed.
  have hN_ex : Structure.RelMap (L := fullMorleyize L) ex_φ ns := by
    by_contra hnot
    have hdiag_mem : instBoundedConstants ex_φ.not ns ∈ vaughtDiagramTheory T N :=
      Or.inr ⟨m, ex_φ.not, ns, relMap_not_of_not_relMap hN hnot, rfl⟩
    obtain ⟨M⟩ := hsat
    have hM_exs : M ⊨ ψ.exs :=
      Theory.realize_sentence_of_mem (insert ψ.exs (vaughtDiagramTheory T N)) (Set.mem_insert _ _)
    have hM_diag : M ⊨ vaughtDiagramTheory T N := M.is_model.mono (Set.subset_insert _ _)
    let : L.Structure M := (L.lhomWithConstants N).reduct M
    obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp hM_exs
    let x : M := xs 0
    have hxs_eq : xs = ![x] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [hxs_eq] at hxs
    have hθ_mem : (L.lhomWithConstants N).onBoundedFormula (formulaAtLast θ Empty 0) ∈
        vaughtOmitType θ N := Set.mem_insert _ _
    have hM_θx : θ.Realize ![x] := by
      have hM_imp := (hent _ hθ_mem).realize_sentence M
      have hstep := BoundedFormula.realize_imp.mp
        ((BoundedFormula.realize_alls.mp hM_imp) ![x]) hxs
      rw [LHom.realize_onBoundedFormula, vecCons_one_eq_snoc x, realize_formulaAtLast] at hstep
      exact hstep
    have hxs' : ψ.Realize Empty.elim ![x] := by
      rwa [Subsingleton.elim (Empty.elim : Empty → M) default]
    have hM_φx : φ_swap.Realize Empty.elim (Fin.snoc (fun j ↦ (L.con (ns j) : M)) x) :=
      (hφ_swap _ x).mpr ((hφ M x).mp hxs')
    have hM_exφ : ex_φ.Realize Empty.elim (fun j ↦ (L.con (ns j) : M)) := by
      rw [BoundedFormula.realize_ex]
      exact ⟨x, BoundedFormula.realize_inf.mpr
        ⟨(realize_formulaAtLast Empty.elim _ x).mpr hM_θx, hM_φx⟩⟩
    have hM_not_exφ : M ⊨ instBoundedConstants ex_φ.not ns := hM_diag.realize_of_mem _ hdiag_mem
    rw [realize_instBoundedConstants, BoundedFormula.realize_not] at hM_not_exφ
    exact hM_not_exφ hM_exφ
  -- Step 3: Extract a witness `n₀ ∈ N` for `φ_swap(ns, n₀)` and contradict `(x ≠ c_{n₀}) ∈ Σ(x)`.
  let σ_wit : (fullMorleyize L).Sentence :=
    ((BoundedFormula.rel ex_φ (fun j ↦ Term.var (Sum.inr j))).imp
      (BoundedFormula.rel φ_swap (fun i ↦ Term.var (Sum.inr i))).ex).alls
  have hmem_wit : σ_wit ∈ T.relativize θ := by
    refine mem_relativize_of_forall θ fun M instM ↦ ?_
    let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro a
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    intro ha
    simp only [BoundedFormula.Realize, relativizedStructure_relMap, Term.realize_var,
      Sum.elim_inr] at ha ⊢
    rw [BoundedFormula.realize_ex] at ha
    obtain ⟨x, hx⟩ := ha
    obtain ⟨hxθ, hxφ⟩ := BoundedFormula.realize_inf.mp hx
    let x' : definableSubtype θ M := ⟨x, (realize_formulaAtLast Empty.elim _ x).mp hxθ⟩
    refine ⟨x', ?_⟩
    rwa [map_snoc Subtype.val a x']
  have hN_wit := BoundedFormula.realize_imp.mp
    ((BoundedFormula.realize_alls.mp (hN.realize_of_mem σ_wit hmem_wit)) ns)
    (by simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using hN_ex)
  obtain ⟨n₀, hn₀⟩ := BoundedFormula.realize_ex.mp hN_wit
  have hn₀' : Structure.RelMap (L := fullMorleyize L) φ_swap (Fin.snoc ns n₀) := by
    simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using hn₀
  have hdiag_n₀ : instBoundedConstants φ_swap (Fin.snoc ns n₀) ∈ vaughtDiagramTheory T N :=
    Or.inr ⟨m + 1, φ_swap, Fin.snoc ns n₀, hn₀', rfl⟩
  obtain ⟨M⟩ := hsat.mono (Set.subset_insert _ _)
  let : L.Structure M := (L.lhomWithConstants N).reduct M
  have hM_φn₀ : φ_swap.Realize Empty.elim
      (fun i ↦ (L.con (Fin.snoc (α := fun _ ↦ N) ns n₀ i) : M)) :=
    (realize_instBoundedConstants φ_swap (Fin.snoc ns n₀)).mp
      (M.is_model.realize_of_mem _ hdiag_n₀)
  rw [map_snoc (fun n : N ↦ (L.con n : M)) ns n₀, hφ_swap] at hM_φn₀
  have hM_ψn₀ : ψ.Realize default ![(L.con n₀ : M)] := by
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]
    exact (hφ M (L.con n₀ : M)).mpr hM_φn₀
  have hne_mem : (BoundedFormula.equal (Term.var (Sum.inr 0)) (L.con n₀).term).not ∈
      vaughtOmitType θ N := Set.mem_insert_of_mem _ ⟨n₀, rfl⟩
  have hM_ne := BoundedFormula.realize_imp.mp
    ((BoundedFormula.realize_alls.mp ((hent _ hne_mem).realize_sentence M))
      ![(L.con n₀ : M)]) hM_ψn₀
  exact (BoundedFormula.realize_not.mp hM_ne)
    (by simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Term.realize_constants])

private lemma realize_con_of_model_relativize {T : L.Theory} (θ : L.Formula (Fin 1))
    {N : Type w} [(fullMorleyize L).Structure N] (hN : N ⊨ T.relativize θ)
    {M : Type w'} [L.Structure M] [Language.Structure L[[N]] M]
    [(L.lhomWithConstants N).IsExpansionOn M]
    (hMmod : M ⊨ vaughtDiagramTheory T N) (n : N) :
    θ.Realize ![(L.con n : M)] := by
  let θ_bd : L.BoundedFormula Empty 1 := formulaAtLast θ Empty 0
  have hN_θ : Structure.RelMap (L := fullMorleyize L) θ_bd ![n] := by
    let σ_θ : (fullMorleyize L).Sentence :=
      (BoundedFormula.rel θ_bd (fun i ↦ Term.var (Sum.inr i))).alls
    have hmem : σ_θ ∈ T.relativize θ := by
      refine mem_relativize_of_forall θ fun K instK ↦ ?_
      let : (fullMorleyize L).Structure (definableSubtype θ K) := relativizedStructure θ K
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      intro a
      simp only [BoundedFormula.Realize, relativizedStructure_relMap, Term.realize_var,
        Sum.elim_inr]
      rw [fun_fin1_eq_snoc (fun i ↦ (a i).1)]
      exact (realize_formulaAtLast Empty.elim finZeroElim (a 0).1).mpr (a 0).2
    have hreal := (BoundedFormula.realize_alls.mp (hN.realize_of_mem σ_θ hmem)) ![n]
    simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] using hreal
  have hdiag : instBoundedConstants θ_bd ![n] ∈ vaughtDiagramTheory T N :=
    Or.inr ⟨1, θ_bd, ![n], hN_θ, rfl⟩
  have hM_θ := (realize_instBoundedConstants θ_bd ![n]).mp (hMmod.realize_of_mem _ hdiag)
  rw [fun_fin1_eq_snoc (fun i ↦ (L.con (![n] i) : M))] at hM_θ
  exact (realize_formulaAtLast Empty.elim finZeroElim (L.con n : M)).mp hM_θ

private lemma injective_con_subtype_of_model_relativize {T : L.Theory} (θ : L.Formula (Fin 1))
    {N : Type w} [(fullMorleyize L).Structure N] (hN : N ⊨ T.relativize θ)
    {M : Type w'} [L.Structure M] [Language.Structure L[[N]] M]
    [(L.lhomWithConstants N).IsExpansionOn M]
    (hMmod : M ⊨ vaughtDiagramTheory T N)
    (hθ_con : ∀ n : N, θ.Realize ![(L.con n : M)]) :
    Function.Injective (fun n : N ↦ (⟨(L.con n : M), hθ_con n⟩ : definableSubtype θ M)) := by
  intro n₁ n₂ heq
  by_contra hne
  let neq_bd : L.BoundedFormula Empty 2 :=
    (BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not
  have hN_neq : Structure.RelMap (L := fullMorleyize L) neq_bd ![n₁, n₂] := by
    let σ_neq : (fullMorleyize L).Sentence :=
      ((BoundedFormula.rel neq_bd (fun i ↦ Term.var (Sum.inr i))).iff
        (BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not).alls
    have hmem : σ_neq ∈ T.relativize θ := by
      refine mem_relativize_of_forall θ fun K instK ↦ ?_
      let : (fullMorleyize L).Structure (definableSubtype θ K) := relativizedStructure θ K
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      intro a
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_not]
      simp [BoundedFormula.Realize, neq_bd, Subtype.ext_iff]
    have hreal := BoundedFormula.realize_iff.mp
      ((BoundedFormula.realize_alls.mp (hN.realize_of_mem σ_neq hmem)) ![n₁, n₂])
    rw [BoundedFormula.realize_not] at hreal
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hreal
    exact hreal.mpr hne
  have hdiag : instBoundedConstants neq_bd ![n₁, n₂] ∈ vaughtDiagramTheory T N :=
    Or.inr ⟨2, neq_bd, ![n₁, n₂], hN_neq, rfl⟩
  have hM_neq := (realize_instBoundedConstants neq_bd ![n₁, n₂]).mp (hMmod.realize_of_mem _ hdiag)
  rw [BoundedFormula.realize_not] at hM_neq
  exact hM_neq (by simpa only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg Subtype.val heq)

/-- **Vaught's Omitting-Types Lifting Theorem for $T_\theta$**:
over a language with countably many symbols, if $T$ is a complete first-order theory, $\theta(x)$
is a unary formula, and $N$ is a countable $L^*$-structure modeling $T_\theta$, then there exists
a countable nonempty $L$-structure $M \models T$ (in any target universe $w'$) such that
$\theta(M)^* \simeq[L^*] N$. -/
theorem Theory.IsComplete.exists_countable_model_relativized_equiv
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) (N : Type w) [(fullMorleyize L).Structure N]
    [Countable N] (hN : N ⊨ T.relativize θ) :
    ∃ (M : Type w') (_ : L.Structure M), Countable M ∧ Nonempty M ∧ M ⊨ T ∧
      Nonempty (@Language.Equiv (fullMorleyize L) (definableSubtype θ M) N
        (relativizedStructure θ M) _) := by
  -- Step 1: Apply first-order omitting types to `vaughtDiagramTheory T N` and `vaughtOmitType θ N`.
  have : Countable L[[N]].Symbols := inferInstance
  have : Countable (Σ l, L[[N]].Functions l) :=
    Function.Injective.countable (f := Sum.inl (β := Σ l, L[[N]].Relations l)) Sum.inl_injective
  have : Countable (Σ l, L[[N]].Relations l) :=
    Function.Injective.countable (f := Sum.inr (α := Σ l, L[[N]].Functions l)) Sum.inr_injective
  obtain ⟨M, _, hMc, hMne, hMmod, hMomit⟩ :=
    Theory.exists_countable_model_omitting.{max u w, v, w'}
      (L := L[[N]]) (T := vaughtDiagramTheory T N) (vaughtDiagramTheory_satisfiable hT θ hN)
      (ι := Unit) (n := fun _ ↦ 1) (p := fun _ ↦ vaughtOmitType θ N)
      (fun _ ↦ vaughtOmitType_not_isolated θ hN)
  let hSM : L.Structure M := (L.lhomWithConstants N).reduct M
  have hMT : M ⊨ T :=
    (LHom.onTheory_model (L.lhomWithConstants N) T).mp (hMmod.mono Set.subset_union_left)
  -- Step 2: Verify the constant interpretation map `N → definableSubtype θ M` is bijective.
  have hθ_con : ∀ n : N, θ.Realize ![(L.con n : M)] :=
    realize_con_of_model_relativize θ hN hMmod
  let toSub : N → definableSubtype θ M := fun n ↦ ⟨(L.con n : M), hθ_con n⟩
  have hinj : Function.Injective toSub :=
    injective_con_subtype_of_model_relativize θ hN hMmod hθ_con
  have hsurj : Function.Surjective toSub := by
    intro ⟨x, hx⟩
    obtain ⟨χ, hχ_mem, hχ_not⟩ := hMomit () ![x]
    rcases Set.mem_insert_iff.mp hχ_mem with rfl | ⟨n, rfl⟩
    · exfalso
      apply hχ_not
      rw [LHom.realize_onBoundedFormula, vecCons_one_eq_snoc x]
      exact (realize_formulaAtLast Empty.elim finZeroElim x).mpr hx
    · refine ⟨n, Subtype.ext ?_⟩
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
        Term.realize_constants] at hχ_not
      by_contra hne
      exact hχ_not (Ne.symm hne)
  -- Step 3: Upgrade the bijection `N ≃ definableSubtype θ M` to an `L*`-isomorphism.
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  let eqv : N ≃ definableSubtype θ M := _root_.Equiv.ofBijective toSub ⟨hinj, hsurj⟩
  have hmap_rel : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (xs : Fin k → N),
      @Structure.RelMap (fullMorleyize L) (definableSubtype θ M) (relativizedStructure θ M) k φ
          (eqv ∘ xs) ↔
        Structure.RelMap (L := fullMorleyize L) φ xs := by
    intro k φ xs
    change φ.Realize Empty.elim (fun i ↦ (L.con (xs i) : M)) ↔
      Structure.RelMap (L := fullMorleyize L) φ xs
    constructor
    · intro hMφ
      by_contra hNnot
      have hdiag : instBoundedConstants φ.not xs ∈ vaughtDiagramTheory T N :=
        Or.inr ⟨k, φ.not, xs, relMap_not_of_not_relMap hN hNnot, rfl⟩
      have hM_neg := (realize_instBoundedConstants φ.not xs).mp (hMmod.realize_of_mem _ hdiag)
      exact (BoundedFormula.realize_not.mp hM_neg) hMφ
    · intro hNφ
      exact (realize_instBoundedConstants φ xs).mp
        (hMmod.realize_of_mem _ (Or.inr ⟨k, φ, xs, hNφ, rfl⟩))
  let iso : N ≃[fullMorleyize L] definableSubtype θ M :=
    { toEquiv := eqv, map_fun' := fun f _ ↦ Empty.elim f, map_rel' := fun φ xs ↦ hmap_rel φ xs }
  exact ⟨M, hSM, hMc, hMne, hMT, ⟨iso.symm⟩⟩

private lemma exists_nat_carrierModel_relativized_equiv [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsComplete) (θ : L.Formula (Fin 1)) (S : CarrierModel (T.relativize θ) ℕ) :
    ∃ S' : CarrierModel T ℕ,
      Nonempty (@Language.Equiv (fullMorleyize L)
        (@definableSubtype L θ ℕ S'.1) ℕ (@relativizedStructure L θ ℕ S'.1) S.1) := by
  let : (fullMorleyize L).Structure ℕ := S.1
  obtain ⟨M, hSM, _, hMne, hMT, ⟨iso⟩⟩ :=
    hT.exists_countable_model_relativized_equiv.{u, v, 0, 0} θ ℕ S.is_model
  let : L.Structure M := hSM
  let : (fullMorleyize L).Structure (definableSubtype θ M) := relativizedStructure θ M
  have : Infinite (definableSubtype θ M) :=
    Infinite.of_surjective iso.toEquiv (_root_.Equiv.surjective _)
  have : Infinite M :=
    Infinite.of_injective (f := (Subtype.val : definableSubtype θ M → M)) Subtype.val_injective
  have hCardM : #M = ℵ₀ := le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk M)
  obtain ⟨g⟩ := Cardinal.eq.mp (hCardM.trans Cardinal.mk_nat.symm)
  let S' : CarrierModel T ℕ := carrierModelEquivOfEquiv T g ⟨hSM, hMne, hMT⟩
  let eMN : @Language.Equiv L M ℕ hSM S'.1 := @_root_.Equiv.inducedStructureEquiv L M ℕ hSM g
  let eSub : @Language.Equiv (fullMorleyize L) (definableSubtype θ M)
      (@definableSubtype L θ ℕ S'.1) (relativizedStructure θ M)
      (@relativizedStructure L θ ℕ S'.1) := @Equiv.relativizedEquiv L θ M ℕ hSM S'.1 eMN
  exact ⟨S', ⟨@Language.Equiv.comp (fullMorleyize L) (@definableSubtype L θ ℕ S'.1)
    (definableSubtype θ M) (@relativizedStructure L θ ℕ S'.1) (relativizedStructure θ M) ℕ S.1
    iso (@Language.Equiv.symm (fullMorleyize L) (definableSubtype θ M)
      (@definableSubtype L θ ℕ S'.1) (relativizedStructure θ M)
      (@relativizedStructure L θ ℕ S'.1) eSub)⟩⟩

/-- **Countable isomorphism-spectrum monotonicity under relativization**:
if `L` has countably many symbols, $T$ is a complete $L$-theory, and $\theta(x)$ is a unary
formula, then $I(T_\theta, \aleph_0) \le I(T, \aleph_0)$. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_relativize_le
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) (θ : L.Formula (Fin 1)) :
    isomorphismSpectrum (T.relativize θ) (ℵ₀ : Cardinal.{0}) ≤
      isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) := by
  classical
  rw [← card_carrierModelClasses_eq_isomorphismSpectrum (T.relativize θ) Cardinal.mk_nat,
    ← card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat]
  refine Cardinal.mk_le_of_injective
    (f := fun q ↦ CarrierModelClasses.mk
      (exists_nat_carrierModel_relativized_equiv hT θ (Quotient.out q)).choose) ?_
  intro q₁ q₂ hq
  set h₁ := exists_nat_carrierModel_relativized_equiv hT θ (Quotient.out q₁)
  set h₂ := exists_nat_carrierModel_relativized_equiv hT θ (Quotient.out q₂)
  obtain ⟨eN⟩ := CarrierModelClasses.mk_eq_mk_iff.mp hq
  obtain ⟨iso₁⟩ := h₁.choose_spec
  obtain ⟨iso₂⟩ := h₂.choose_spec
  let eSub := @Equiv.relativizedEquiv L θ ℕ ℕ h₁.choose.1 h₂.choose.1 eN
  let eS₁S₂ : @Language.Equiv (fullMorleyize L) ℕ ℕ (Quotient.out q₁).1 (Quotient.out q₂).1 :=
    @Language.Equiv.comp (fullMorleyize L) ℕ (@definableSubtype L θ ℕ h₂.choose.1)
      (Quotient.out q₁).1 (@relativizedStructure L θ ℕ h₂.choose.1) ℕ (Quotient.out q₂).1 iso₂
      (@Language.Equiv.comp (fullMorleyize L) ℕ (@definableSubtype L θ ℕ h₁.choose.1)
        (Quotient.out q₁).1 (@relativizedStructure L θ ℕ h₁.choose.1)
        (@definableSubtype L θ ℕ h₂.choose.1) (@relativizedStructure L θ ℕ h₂.choose.1) eSub
        (@Language.Equiv.symm (fullMorleyize L) (@definableSubtype L θ ℕ h₁.choose.1) ℕ
          (@relativizedStructure L θ ℕ h₁.choose.1) (Quotient.out q₁).1 iso₁))
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound ⟨eS₁S₂⟩

/-- **Upper bound on countable models**: over a language with countably many symbols, any
first-order theory $T$ satisfies $I(T, \aleph_0) \le \mathfrak{c}$. -/
theorem Theory.isomorphismSpectrum_aleph0_le_continuum [Countable L.Symbols] (T : L.Theory) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≤ 𝔠 := by
  classical
  rw [← card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat,
    carrierModelClasses_def]
  refine Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans ?_)
  let α : Type (max u v) := L.Symbols × (Σ n : ℕ, Fin n → ℕ)
  let enc : L.Structure ℕ → (α → ULift.{max u v} ℕ) :=
    fun S p ↦
      match p with
      | (Sum.inl ⟨n, f⟩, ⟨m, xs⟩) =>
        ULift.up (if h : n = m then S.funMap f (xs ∘ Fin.cast h) else 0)
      | (Sum.inr ⟨n, R⟩, ⟨m, xs⟩) =>
        ULift.up (if h : n = m then if S.RelMap R (xs ∘ Fin.cast h) then 1 else 0 else 0)
  have henc : Function.Injective enc := by
    intro S₁ S₂ heq
    refine Structure.ext (funext fun n ↦ funext fun f ↦ funext fun xs ↦ ?_)
      (funext fun n ↦ funext fun R ↦ funext fun xs ↦ propext ?_)
    · have h := congrArg ULift.down (congrFun heq (Sum.inl ⟨n, f⟩, ⟨n, xs⟩))
      simpa only [enc, ↓reduceDIte, Fin.cast_refl, Function.comp_id] using h
    · have h := congrArg ULift.down (congrFun heq (Sum.inr ⟨n, R⟩, ⟨n, xs⟩))
      simp only [enc, ↓reduceDIte, Fin.cast_refl, Function.comp_id] at h
      exact ⟨fun h₁ ↦ by by_contra h₂; simp [h₁, h₂] at h,
        fun h₂ ↦ by by_contra h₁; simp [h₁, h₂] at h⟩
  have : Countable α := inferInstance
  refine (Cardinal.mk_le_of_injective henc).trans ?_
  calc #(α → ULift.{max u v} ℕ)
      = #(ULift.{max u v} ℕ) ^ #α := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = (ℵ₀ : Cardinal.{max u v}) ^ #α := by simp
    _ ≤ (ℵ₀ : Cardinal.{max u v}) ^ (ℵ₀ : Cardinal.{max u v}) :=
        Cardinal.power_le_power_left Cardinal.aleph0_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

/-- **Continuum spectrum lifting under relativization**:
over a language with countably many symbols, if $T$ is a complete $L$-theory and $\theta(x)$ is a
unary formula such that $I(T_\theta, \aleph_0) = \mathfrak{c}$, then
$I(T, \aleph_0) = \mathfrak{c}$. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_relativize
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) (θ : L.Formula (Fin 1))
    (hcont : isomorphismSpectrum (T.relativize θ) (ℵ₀ : Cardinal.{0}) = 𝔠) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  le_antisymm T.isomorphismSpectrum_aleph0_le_continuum
    (hcont ▸ hT.isomorphismSpectrum_aleph0_relativize_le θ)

end VaughtLifting

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Unary formula $0 \le x$ in `Language.order[[Unit]]` cutting out the nonnegative locus in an
ordered structure with a distinguished constant `0`. -/
@[expose]
def intNonnegOrderFormula : (Language.order[[Unit]]).Formula (Fin 1) :=
  ((Language.order.lhomWithConstants Unit).onRelation
    (IsOrdered.leSymb (L := Language.order))).formula₂
    (Language.order.con ()).term (Term.var 0)

/-- The canonical `Language.order[[Unit]]`-structure on `ℤ` interpreting `≤` as standard integer
order and the constant `()` as `0 : ℤ`. -/
@[expose, instance_reducible]
def intOrderZeroStructure : (Language.order[[Unit]]).Structure ℤ :=
  @Language.withConstantsStructure Language.order ℤ (Language.orderStructure ℤ) Unit
    (constantsOn.structure (fun _ ↦ (0 : ℤ)))

/-- Realization of `intNonnegOrderFormula` in `(ℤ, ≤, 0)` holds at `x` iff `0 ≤ x`. -/
@[simp, grind =]
theorem realize_intNonnegOrderFormula (x : ℤ) :
    @Formula.Realize (Language.order[[Unit]]) ℤ intOrderZeroStructure (Fin 1)
        intNonnegOrderFormula ![x] ↔ (0 : ℤ) ≤ x := by
  let : Language.order.Structure ℤ := Language.orderStructure ℤ
  let : (constantsOn Unit).Structure ℤ := constantsOn.structure (fun _ ↦ (0 : ℤ))
  change @Formula.Realize (Language.order[[Unit]]) ℤ _ (Fin 1) intNonnegOrderFormula ![x] ↔
    (0 : ℤ) ≤ x
  simp only [intNonnegOrderFormula, Formula.realize_rel₂,
    (Language.order.lhomWithConstants Unit).map_onRelation, Term.realize_constants,
    Term.realize_var, Matrix.cons_val_zero]
  rfl

/-- The definable subtype `{x : ℤ // 0 ≤ x}` cut out by `intNonnegOrderFormula` in `(ℤ, ≤, 0)` is
in explicit bijection with `ℕ` (hence infinite and `[Nontrivial]`). -/
@[expose]
def definableSubtypeIntNonnegOrderEquivNat :
    @definableSubtype (Language.order[[Unit]]) intNonnegOrderFormula ℤ
      intOrderZeroStructure ≃ ℕ where
  toFun x := x.1.toNat
  invFun n := ⟨(n : ℤ), (realize_intNonnegOrderFormula (n : ℤ)).mpr (Int.natCast_nonneg n)⟩
  left_inv x := Subtype.ext (Int.toNat_of_nonneg ((realize_intNonnegOrderFormula x.1).mp x.2))
  right_inv n := Int.toNat_natCast n

/-- Forward application formula for `definableSubtypeIntNonnegOrderEquivNat`. -/
@[simp, grind =]
theorem definableSubtypeIntNonnegOrderEquivNat_apply
    (x : @definableSubtype (Language.order[[Unit]]) intNonnegOrderFormula ℤ intOrderZeroStructure) :
    definableSubtypeIntNonnegOrderEquivNat x = x.1.toNat := rfl

/-- Underlying integer value of `definableSubtypeIntNonnegOrderEquivNat.symm n`. -/
@[simp, grind =]
theorem definableSubtypeIntNonnegOrderEquivNat_symm_coe (n : ℕ) :
    (definableSubtypeIntNonnegOrderEquivNat.symm n).1 = (n : ℤ) := rfl

/-- Non-vacuity witness: the induced $L^*$-structure on `{x : ℤ // 0 ≤ x}` models the relativized
complete theory of `(ℤ, ≤, 0)`, the relativized theory is complete, and the definable subtype is
nontrivial. -/
theorem relativizedStructure_intNonnegOrder_models :
    @Theory.Model (fullMorleyize (Language.order[[Unit]]))
      (@definableSubtype (Language.order[[Unit]]) intNonnegOrderFormula ℤ intOrderZeroStructure)
      (@relativizedStructure (Language.order[[Unit]]) intNonnegOrderFormula ℤ
        intOrderZeroStructure)
      ((@(Language.order[[Unit]]).completeTheory ℤ intOrderZeroStructure).relativize
        intNonnegOrderFormula) ∧
    ((@(Language.order[[Unit]]).completeTheory ℤ intOrderZeroStructure).relativize
      intNonnegOrderFormula).IsComplete ∧
    Nontrivial
      (@definableSubtype (Language.order[[Unit]]) intNonnegOrderFormula ℤ
        intOrderZeroStructure) := by
  let : (Language.order[[Unit]]).Structure ℤ := intOrderZeroStructure
  let T := (Language.order[[Unit]]).completeTheory ℤ
  have hT : T.IsComplete := completeTheory.isComplete (Language.order[[Unit]]) ℤ
  have : Nonempty (definableSubtype intNonnegOrderFormula ℤ) :=
    ⟨definableSubtypeIntNonnegOrderEquivNat.symm 0⟩
  have hnt : Nontrivial (definableSubtype intNonnegOrderFormula ℤ) :=
    definableSubtypeIntNonnegOrderEquivNat.symm.injective.nontrivial
  exact ⟨Theory.model_relativize intNonnegOrderFormula ℤ,
    hT.isComplete_relativize intNonnegOrderFormula ℤ, hnt⟩

end Witness

end FirstOrder.Language
