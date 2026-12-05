module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmPreservation
public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower
public import Mathlib.Data.ZMod.Basic

import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import PaperLib.ModelTheory.Saturation.SpecialModel
import PaperLib.ModelTheory.Saturation.SpecialMorphism
import PaperLib.RingTheory.Henselian.Comparability
import PaperLib.RingTheory.Henselian.Valuation
import PaperLib.RingTheory.Valuation.Composite
import PaperLib.RingTheory.Valuation.TameField
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Special-Model Transfer and Uniform Existential/Universal Definability of Henselian Valuations

This module proves special-model transfer principles for `Field.HasEmbeddedResidue` and
`Field.IsZLarge`, together with unconditional proofs (under standard Lean axioms) of the uniform
existential and universal $\emptyset$-definability directions of the Anscombe–Fehm theorem for
henselian valued fields with prescribed residue theory.

All results are proved under standard Lean axioms.

## Main declarations

- `Field.hasEmbeddedResidue_of_ringElemEquiv_of_residueField_hom`: special-model transfer of
  `Field.HasEmbeddedResidue` across elementarily equivalent residue fields.
- `Field.isZLarge_of_ringElemEquiv_of_henselian_residueField_equiv`: special-model transfer of
  `Field.IsZLarge` across elementarily equivalent residue fields.
- `Field.exists_existentialFormula_of_not_hasEmbeddedResidue_unconditional`: unconditional uniform
  existential $\emptyset$-definability of henselian valuation rings when the residue field does not
  have embedded residue.
- `Field.exists_universalFormula_of_not_isZLarge_unconditional`: unconditional uniform universal
  $\emptyset$-definability of henselian valuation rings when the residue field is not
  $\mathbb{Z}$-large.
- `Field.exists_existentialFormula_henselian_residue_zmod_two`,
  `Field.exists_universalFormula_henselian_residue_zmod_two`: concrete witnesses for residue field
  $\mathbb{F}_2$.
-/

public section

noncomputable section

universe u v

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.ValuedField IsLocalRing

open Field
open PaperLib.FirstOrder.ValuedField PaperLib.ValuationSubring

namespace PaperLib.Field

/-! ### 1. Relativization and Speciality on Definable Substructures -/

private def relativizePred {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1) :
    ∀ {α : Type*} {n : ℕ}, L₀.BoundedFormula α n → L.BoundedFormula α n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => ι.onTerm t₁ =' ι.onTerm t₂
  | _, _, .rel s ts => Relations.boundedFormula (ι.onRelation s) (fun i ↦ ι.onTerm (ts i))
  | _, _, .imp φ₁ φ₂ => relativizePred ι r φ₁ ⟹ relativizePred ι r φ₂
  | _, n, .all φ =>
      ∀' (Relations.boundedFormula₁ r &(Fin.last n) ⟹ relativizePred ι r φ)

private lemma realize_onTerm_rel {L₀ L : Language} (ι : L₀ →ᴸ L)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    {γ : Type*} (v : γ → P) :
    ∀ t : L₀.Term γ, Term.realize (fun a ↦ (v a : M)) (ι.onTerm t) = ((Term.realize v t : P) : M)
  | .var _ => rfl
  | .func f ts => by
    simp only [LHom.onTerm, Term.realize_func]
    rw [show (fun i ↦ Term.realize (fun a ↦ (v a : M)) (ι.onTerm (ts i))) =
      (fun i ↦ ((Term.realize v (ts i) : P) : M)) from
        funext fun i ↦ realize_onTerm_rel ι P hFun v (ts i)]
    exact hFun f _

private lemma realize_relativizePred {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs) :
    ∀ {α : Type*} {n : ℕ} (φ : L₀.BoundedFormula α n) (v : α → P) (xs : Fin n → P),
      (relativizePred ι r φ).Realize (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) ↔
        φ.Realize v xs
  | _, _, .falsum, _, _ => by simp [relativizePred, BoundedFormula.Realize]
  | _, _, .equal t₁ t₂, v, xs => by
    simp only [relativizePred, BoundedFormula.realize_bdEqual]
    have hcomp : Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) =
        fun z ↦ ((Sum.elim v xs z : P) : M) := by ext (a | i) <;> rfl
    rw [hcomp, realize_onTerm_rel ι P hFun _ t₁, realize_onTerm_rel ι P hFun _ t₂]
    exact Subtype.val_injective.eq_iff
  | _, _, .rel s ts, v, xs => by
    simp only [relativizePred, BoundedFormula.realize_rel]
    have hcomp : Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) =
        fun z ↦ ((Sum.elim v xs z : P) : M) := by ext (a | i) <;> rfl
    simp_rw [hcomp, realize_onTerm_rel ι P hFun]; exact hRel₀ s _
  | _, _, .imp φ₁ φ₂, v, xs => by
    simp only [relativizePred, BoundedFormula.realize_imp]
    exact imp_congr (realize_relativizePred ι r P hRel hFun hRel₀ φ₁ v xs)
      (realize_relativizePred ι r P hRel hFun hRel₀ φ₂ v xs)
  | _, n, .all φ, v, xs => by
    simp only [relativizePred, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₁, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last]
    have hsnoc : ∀ a : P, Fin.snoc (fun i ↦ (xs i : M)) (a : M) =
        fun i ↦ (Fin.snoc (α := fun _ ↦ P) xs a i : M) :=
      fun a ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
    exact ⟨fun h a ↦ (realize_relativizePred ι r P hRel hFun hRel₀ φ v (Fin.snoc xs a)).mp
        (hsnoc a ▸ h a.1 ((hRel a.1).mpr a.2)),
      fun h b hb ↦ hsnoc ⟨b, (hRel b).mp hb⟩ ▸
        (realize_relativizePred ι r P hRel hFun hRel₀ φ v (Fin.snoc xs ⟨b, (hRel b).mp hb⟩)).mpr
          (h ⟨b, (hRel b).mp hb⟩)⟩

private lemma realize_relativizePred_formula {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    {α : Type*} (φ : L₀.Formula α) (v : α → P) :
    Formula.Realize (relativizePred ι r φ) (fun a ↦ (v a : M)) ↔ φ.Realize v := by
  have h := realize_relativizePred ι r P hRel hFun hRel₀ φ v default
  rwa [show (fun i : Fin 0 ↦ ((default : Fin 0 →
    P) i : M)) = default from Subsingleton.elim _ _] at h

private lemma realize_relativizePred_sentence {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    (σ : L₀.Sentence) : M ⊨ relativizePred ι r σ ↔ P ⊨ σ := by
  have h := realize_relativizePred_formula ι r P hRel hFun hRel₀ σ default
  rwa [show (fun a : Empty ↦ ((default : Empty →
    P) a : M)) = default from Subsingleton.elim _ _] at h

private lemma card_pred_eq_of_isSpecial {L : Language.{0, 0}} {M : Type u} [L.Structure M]
    (hspec : L.IsSpecial M) (r : L.Relations 1)
    (hinf : ({x : M | Structure.RelMap r ![x]} : Set M).Infinite) :
    #({x : M | Structure.RelMap r ![x]} : Set M) = #M := by
  let P : Set M := {x : M | Structure.RelMap r ![x]}
  refine le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨_, B, _, _, hsat⟩ := hspec
  let lam : {c : Cardinal.{u} // c < #M} := ⟨#P, hlt⟩
  let Blam := B lam
  let X : Set Blam := {x : Blam | Structure.RelMap r ![x]}
  have hX_def : (∅ : Set Blam).Definable₁ L X :=
    ⟨Relations.boundedFormula (Sum.inl r) ![Term.var (Sum.inl (0 : Fin 1))], by
      ext x; refine iff_of_eq (congrArg (Structure.RelMap r) ?_); ext i; fin_cases i; rfl⟩
  have hX_inf : X.Infinite := fun hfin ↦ by
    obtain ⟨n, hn⟩ := Set.Finite.exists_finset_coe hfin
    let φn : L.Sentence := Formula.iExs (Fin (n.card + 1)) (Formula.relabel Sum.inr
      (Formula.iInf (fun i : Fin (n.card +
        1) ↦ Relations.boundedFormula r ![Term.var (Sum.inl i)]) ⊓
      Formula.iInf (fun p : {p : Fin (n.card + 1) × Fin (n.card + 1) // p.1 ≠ p.2} ↦
        ∼(Term.equal (Term.var p.1.1) (Term.var p.1.2)))))
    have hM_φn : M ⊨ φn := by
      obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (n.card + 1)
      let es : Fin (n.card + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
      rw [Sentence.Realize, Formula.realize_iExs]; refine ⟨fun i ↦ (es i).1, ?_⟩
      rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf]
      exact ⟨Formula.realize_iInf.mpr fun i ↦ by
          have hv : (fun _ : Fin 1 ↦ (es i).1) = ![(es i).1] := by ext j; fin_cases j; rfl
          simpa [Formula.Realize, BoundedFormula.realize_rel₁, hv] using hs_sub (es i).2,
        Formula.realize_iInf.mpr fun ⟨⟨i, j⟩, hij⟩ ↦ by
          rw [Formula.realize_not, Formula.realize_equal]
          exact fun heq ↦ hij (es.injective (Subtype.ext heq))⟩
    have hB_φn : Blam ⊨ φn := (Blam.subtype.map_sentence φn).mpr hM_φn
    rw [Sentence.Realize, Formula.realize_iExs] at hB_φn; obtain ⟨f, hf⟩ := hB_φn
    rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf] at hf
    have hf_mem : ∀ i, f i ∈ n := fun i ↦ Finset.mem_coe.mp (hn ▸ (by
      have hv : (fun _ : Fin 1 ↦ f i) = ![f i] := by ext j; fin_cases j; rfl
      simpa [X, Formula.Realize, BoundedFormula.realize_rel₁, hv] using
        (Formula.realize_iInf.mp hf.1) i))
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hne' := (Formula.realize_iInf.mp hf.2) ⟨⟨i, j⟩, hne⟩
      rw [Formula.realize_not, Formula.realize_equal] at hne'; exact hne' hij
    have : n.card + 1 ≤ n.card := by
      simpa using Fintype.card_le_of_injective (fun i ↦ (⟨f i, hf_mem i⟩ : n))
        fun i j h ↦ hf_inj (congrArg Subtype.val h)
    omega
  have hle : Order.succ #P ≤ #X :=
    ((hsat lam).finite_or_le_mk_of_definable₁ hX_def).resolve_left hX_inf
  have hX_le_P : #X ≤ #P := Cardinal.mk_le_of_injective (f := fun x : X ↦ (⟨x.1.1, by
      have h2 := (Blam.subtype.map_rel r ![x.1]).mpr x.2
      rwa [show Blam.subtype ∘ ![x.1] = ![x.1.1] by ext i; fin_cases i; rfl] at h2⟩ : P))
    fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P ↦ (z : M)) h))
  exact not_lt_of_ge (hle.trans hX_le_P) (Order.lt_succ #P)

private lemma realize_relativizePred_substructure {L₀ L : Language.{0, 0}} (ι : L₀ →ᴸ L)
    (r : L.Relations 1) {M : Type u} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    (Bm : L.ElementarySubstructure M) (S : L₀.Substructure P) (hS : ∀ a : P, a ∈ S ↔ (a : M) ∈ Bm)
    {α : Type*} (φ : L₀.Formula α) (v : α → S) :
    Formula.Realize (relativizePred ι r φ) (fun a ↦ (⟨((v a : P) : M), (hS (v a)).mp (v a).2⟩ : Bm))
      ↔ φ.Realize v := by
  let Q : Set Bm := {x : Bm | (x : M) ∈ P}
  let eQ : S ≃ Q :=
    { toFun := fun a ↦ ⟨⟨((a : P) : M), (hS a.1).mp a.2⟩, a.1.2⟩
      invFun := fun b ↦ ⟨⟨(b.1 : M), b.2⟩, (hS ⟨(b.1 : M), b.2⟩).mpr b.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let _ : L₀.Structure Q :=
    { funMap := fun {m} f ys ↦ eQ (Structure.funMap f (fun i ↦ eQ.symm (ys i)))
      RelMap := fun {m} s ys ↦ Structure.RelMap s (fun i ↦ eQ.symm (ys i)) }
  let eqvQ : S ≃[L₀] Q :=
    { toEquiv := eQ
      map_fun' := fun f ys ↦ by
        change eQ (Structure.funMap f ys) =
          eQ (Structure.funMap f (fun i ↦ eQ.symm (eQ (ys i)))); simp
      map_rel' := fun s ys ↦ by
        change Structure.RelMap s (fun i ↦ eQ.symm (eQ (ys i))) ↔ Structure.RelMap s ys; simp }
  have hRel_B : ∀ x : Bm, Structure.RelMap r ![x] ↔ x ∈ Q := fun x ↦ by
    have hsub := Bm.subtype.map_rel r ![x]
    rw [show Bm.subtype ∘ ![x] = ![(x : M)] by ext i; fin_cases i; rfl] at hsub
    exact hsub.symm.trans (hRel x.1)
  have hFun_B : ∀ {m : ℕ} (f : L₀.Functions m) (ys : Fin m → Q),
      Structure.funMap (ι.onFunction f) (fun i ↦ (ys i : Bm)) =
        ((Structure.funMap f ys : Q) : Bm) :=
    fun f ys ↦ Subtype.ext <|
      (Bm.subtype.toHom.map_fun (ι.onFunction f) _).trans (hFun f fun i ↦ (eQ.symm (ys i) : P))
  have hRel₀_B : ∀ {m : ℕ} (s : L₀.Relations m) (ys : Fin m → Q),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (ys i : Bm)) ↔ Structure.RelMap s ys := fun s ys ↦
    (Bm.subtype.map_rel (ι.onRelation s) _).symm.trans (hRel₀ s fun i ↦ (eQ.symm (ys i) : P))
  exact (realize_relativizePred_formula ι r Q hRel_B hFun_B hRel₀_B φ (fun a ↦ eQ (v a))).trans
    (eqvQ.toElementaryEmbedding.map_formula φ v)

/-- An infinite `∅`-definable `L₀`-structure carved out of a special `L`-structure by a unary
predicate `r` is itself special of the same cardinality. -/
private lemma isSpecial_of_relativized_pred {L₀ L : Language.{0, 0}} (ι : L₀ →ᴸ L)
    (r : L.Relations 1) {M : Type u} [L.Structure M] (hspec : L.IsSpecial M) (P : Set M)
    [L₀.Structure P] (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    (hP_inf : P.Infinite) : L₀.IsSpecial P ∧ #P = #M := by
  have hP_eq : ({x : M | Structure.RelMap r ![x]} : Set M) = P := Set.ext hRel
  have hcard : #P = #M := hP_eq ▸ card_pred_eq_of_isSpecial hspec r (hP_eq.symm ▸ hP_inf)
  refine ⟨?_, hcard⟩
  obtain ⟨_, B, hmono, hunion, hsat⟩ := hspec
  let subOf (lam : {c : Cardinal.{u} // c < #P}) : L₀.Substructure P :=
    { carrier := {a : P | (a : M) ∈ B ⟨lam.1, hcard ▸ lam.2⟩}
      fun_mem := fun {m} f xs hxs ↦ by
        change ((Structure.funMap f xs : P) : M) ∈ B ⟨lam.1, hcard ▸ lam.2⟩
        rw [← hFun f xs]; exact (B ⟨lam.1,
          hcard ▸ lam.2⟩).toSubstructure.fun_mem (ι.onFunction f) _ hxs }
  let elemOf (lam : {c : Cardinal.{u} // c < #P}) : L₀.ElementarySubstructure P :=
    ⟨subOf lam, fun {n} φ xs ↦ by
      let Bm := B ⟨lam.1, hcard ▸ lam.2⟩
      exact (realize_relativizePred_formula ι r P hRel hFun hRel₀ φ
          fun i ↦ (xs i : P)).symm.trans <|
        (Bm.subtype.map_formula (relativizePred ι r φ)
          fun i ↦ (⟨((xs i : P) : M), (xs i).2⟩ : Bm)).trans <|
        realize_relativizePred_substructure ι r P hRel hFun hRel₀ Bm (subOf lam)
          (fun _ ↦ Iff.rfl) φ xs⟩
  refine ⟨hP_inf.to_subtype, elemOf, fun lam₁ lam₂ hle a ha ↦
      hmono ⟨lam₁.1, hcard ▸ lam₁.2⟩ ⟨lam₂.1, hcard ▸ lam₂.2⟩ hle ha,
    fun a ↦ by obtain ⟨lam', hmem⟩ := hunion (a : M); exact ⟨⟨lam'.1, hcard.symm ▸ lam'.2⟩, hmem⟩,
    fun lam ↦ ?_⟩
  rw [isLambdaSaturated_iff_forall_directed_one_type]
  intro I hI a p h_top h_inf h_sat
  let Bm := B ⟨lam.1, hcard ▸ lam.2⟩
  let aB : I → Bm := fun i ↦ ⟨((a i : P) : M), (a i).2⟩
  let q : Set (L.Formula (I ⊕ Unit)) :=
    {ψ | ∃ φ ∈ p, ∀ (x : Bm) (hx : (x : M) ∈ P),
      φ.Realize (Sum.elim a (fun _ : Unit ↦ (⟨⟨x.1, hx⟩, x.2⟩ : elemOf lam))) →
        ψ.Realize (Sum.elim aB (fun _ : Unit ↦ x))}
  obtain ⟨c, hc⟩ := (hsat ⟨lam.1, hcard ▸ lam.2⟩).exists_realize_of_directed_one_type hI aB q
    ⟨⊤, h_top, fun _ _ _ ↦ by simp⟩
    (by
      rintro ψ₁ ⟨φ₁, hφ₁, h1⟩ ψ₂ ⟨φ₂, hφ₂, h2⟩
      refine ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁ φ₂ hφ₂, fun x hx hreal ↦ ?_⟩
      rw [Formula.realize_inf] at hreal ⊢; exact ⟨h1 x hx hreal.1, h2 x hx hreal.2⟩)
    (by
      rintro ψ ⟨φ, hφ, himp⟩; obtain ⟨y, hy⟩ := h_sat φ hφ
      exact ⟨⟨((y : P) : M), y.2⟩, himp ⟨((y : P) : M), y.2⟩ (y : P).2 hy⟩)
  have hRel_B : ∀ x : Bm, Structure.RelMap r ![x] ↔ (x : M) ∈ P := fun x ↦ by
    have hsub := Bm.subtype.map_rel r ![x]
    rw [show Bm.subtype ∘ ![x] = ![(x : M)] by ext i; fin_cases i; rfl] at hsub
    exact hsub.symm.trans (hRel x.1)
  have hc_mem : (c : M) ∈ P := by
    let ψr : L.Formula (I ⊕ Unit) := Relations.boundedFormula₁ r (Term.var (Sum.inl (Sum.inr ())))
    have hc_r := hc ψr ⟨⊤, h_top, fun x hx _ ↦ by
      rw [Formula.Realize,
        BoundedFormula.realize_rel₁]; simpa [Term.realize] using (hRel_B x).mpr hx⟩
    rw [Formula.Realize, BoundedFormula.realize_rel₁] at hc_r
    exact (hRel_B c).mp (by simpa [Term.realize] using hc_r)
  refine ⟨⟨⟨c.1, hc_mem⟩, c.2⟩, fun φ hφ ↦ ?_⟩
  have hc_φ := hc (relativizePred ι r φ) ⟨φ, hφ, fun x hx hreal ↦ by
    let v : I ⊕ Unit → subOf lam := Sum.elim a (fun _ : Unit ↦ ⟨⟨x.1, hx⟩, x.2⟩)
    have hreal' := (realize_relativizePred_substructure ι r P hRel hFun hRel₀ Bm (subOf lam)
      (fun _ ↦ Iff.rfl) φ v).mpr hreal
    rwa [show (fun z ↦ (⟨((v z : P) : M), (v z).2⟩ : Bm)) = Sum.elim aB (fun _ : Unit ↦ x) by
      ext (i | _) <;> rfl] at hreal'⟩
  let vc : I ⊕ Unit → subOf lam := Sum.elim a (fun _ : Unit ↦ ⟨⟨c.1, hc_mem⟩, c.2⟩)
  rw [show Sum.elim aB (fun _ : Unit ↦ c) = fun z ↦ (⟨((vc z : P) : M), (vc z).2⟩ : Bm) by
    ext (i | _) <;> rfl] at hc_φ
  exact (realize_relativizePred_substructure ι r P hRel hFun hRel₀ Bm (subOf lam)
    (fun _ ↦ Iff.rfl) φ vc).mp hc_φ

/-! ### 2. Two-Field Language and Special-Model Transfer -/

private inductive TFFun0 | zeroA | oneA | zeroB | oneB deriving DecidableEq

private inductive TFFun1 | neg | resMap deriving DecidableEq

private inductive TFFun2 | add | mul deriving DecidableEq

private inductive TFRel1 | predA | predB | predE | predV deriving DecidableEq

private abbrev twoFieldLang : Language.{0, 0} where
  Functions | 0 => TFFun0 | 1 => TFFun1 | 2 => TFFun2 | _ + 3 => Empty
  Relations | 1 => TFRel1 | 0 | _ + 2 => Empty

private def tfRingLHomA : Language.ring →ᴸ twoFieldLang where
  onFunction
    | 2, .add => TFFun2.add | 2, .mul => TFFun2.mul | 1, .neg => TFFun1.neg
    | 0, .zero => TFFun0.zeroA | 0, .one => TFFun0.oneA
  onRelation _ r := Empty.elim r

private def tfRingLHomB : Language.ring →ᴸ twoFieldLang where
  onFunction
    | 2, .add => TFFun2.add | 2, .mul => TFFun2.mul | 1, .neg => TFFun1.neg
    | 0, .zero => TFFun0.zeroB | 0, .one => TFFun0.oneB
  onRelation _ r := Empty.elim r

private def tfValLHomE : Language.valuedRing →ᴸ twoFieldLang where
  onFunction | _, Sum.inl f => tfRingLHomA.onFunction f | _, Sum.inr e => Empty.elim e
  onRelation {n} r := match r with
    | Sum.inl e => Empty.elim e
    | Sum.inr u => match n, u with | 1, () => TFRel1.predV | 0, e | _ + 2, e => Empty.elim e

private lemma card_twoFieldLang_le_aleph0 :
    Cardinal.lift.{u} twoFieldLang.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{u} := by
  rw [Cardinal.lift_id'.{0, u}]; refine Cardinal.lift_le.{u}.mpr ?_
  have _ : Countable (Σ n, twoFieldLang.Functions n) := by
    refine Function.Injective.countable (f := fun p : Σ n, twoFieldLang.Functions n ↦
      match p.1, p.2 with
      | 0, .zeroA => (0 : Fin 8) | 0, .oneA => 1 | 0, .zeroB => 2 | 0, .oneB => 3
      | 1, .neg => 4 | 1, .resMap => 5 | 2, .add => 6 | 2, .mul => 7 | _ + 3, e => Empty.elim e) ?_
    rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    match n₁, f₁, n₂, f₂ with
    | 0, a, 0, b | 1, a, 1, b | 2, a, 2, b => cases a <;> cases b <;> first | rfl | cases h
    | 0, a, 1, b | 0, a, 2, b | 1, a, 0, b | 1, a, 2, b | 2, a, 0, b | 2, a, 1, b =>
        cases a <;> cases b <;> cases h
    | _ + 3, e, _, _ | _, _, _ + 3, e => exact Empty.elim e
  have _ : Countable (Σ n, twoFieldLang.Relations n) := by
    refine Function.Injective.countable (f := fun p : Σ n, twoFieldLang.Relations n ↦
      match p.1, p.2 with
      | 1, .predA => (0 : Fin 4) | 1, .predB => 1 | 1, .predE => 2 | 1, .predV => 3
      | 0, e | _ + 2, e => Empty.elim e) ?_
    rintro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ h
    match n₁, r₁, n₂, r₂ with
    | 1, a, 1, b => cases a <;> cases b <;> first | rfl | cases h
    | 0, e, _, _ | _ + 2, e, _, _ | _, _, 0, e | _, _, _ + 2, e => exact Empty.elim e
  rw [Language.card, Language.Symbols, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_nat, Cardinal.add_le_aleph0]
  exact ⟨Cardinal.mk_le_aleph0, Cardinal.mk_le_aleph0⟩

private abbrev twoFieldStructure {A B : Type u} [_root_.Field A] [_root_.Field B]
    (E : Subfield A) (V : ValuationSubring E) (φ : IsLocalRing.ResidueField V →+* B) :
    twoFieldLang.Structure (A ⊕ B) where
  funMap {n} f xs := by
    classical
    exact match n, f with
      | 0, .zeroA => Sum.inl 0 | 0, .oneA => Sum.inl 1
      | 0, .zeroB => Sum.inr 0 | 0, .oneB => Sum.inr 1
      | 1, .neg => match xs 0 with | Sum.inl x => Sum.inl (-x) | Sum.inr y => Sum.inr (-y)
      | 1, .resMap => match xs 0 with
          | Sum.inl x => if h : ∃ hx : x ∈ E, (⟨x, hx⟩ : E) ∈ V then
              Sum.inr (φ (IsLocalRing.residue V ⟨⟨x, h.1⟩, h.2⟩)) else Sum.inr 0
          | Sum.inr _ => Sum.inr 0
      | 2, .add => match xs 0, xs 1 with
          | Sum.inl x, Sum.inl y => Sum.inl (x + y) | Sum.inr x, Sum.inr y => Sum.inr (x + y)
          | _, _ => Sum.inl 0
      | 2, .mul => match xs 0, xs 1 with
          | Sum.inl x, Sum.inl y => Sum.inl (x * y) | Sum.inr x, Sum.inr y => Sum.inr (x * y)
          | _, _ => Sum.inl 0
      | _ + 3, e => Empty.elim e
  RelMap {n} r xs := match n, r with
    | 1, .predA => ∃ a : A, xs 0 = Sum.inl a | 1, .predB => ∃ b : B, xs 0 = Sum.inr b
    | 1, .predE => ∃ a : E, xs 0 = Sum.inl (a : A) | 1, .predV => ∃ a : V, xs 0 =
      Sum.inl ((a : E) : A)
    | 0, e | _ + 2, e => Empty.elim e

private lemma twoField_resMap_inl {A B : Type u} [_root_.Field A] [_root_.Field B]
    (E : Subfield A) (V : ValuationSubring E) (φ : IsLocalRing.ResidueField V →+* B) (a : V) :
    @Structure.funMap _ (A ⊕ B) (twoFieldStructure E V φ) 1 TFFun1.resMap
      ![Sum.inl ((a : E) : A)] = Sum.inr (φ (IsLocalRing.residue V a)) := by
  classical
  change (if h : ∃ hx : ((a : E) : A) ∈ E, (⟨((a : E) : A), hx⟩ : E) ∈ V then
    Sum.inr (φ (IsLocalRing.residue V ⟨⟨((a : E) : A), h.1⟩, h.2⟩)) else Sum.inr 0) = _
  split_ifs with h
  · rfl
  · exact (h ⟨a.1.2, a.2⟩).elim

private lemma infinite_of_ne_top_valuationSubring {E : Type u} [_root_.Field E]
    (V : ValuationSubring E) (hV : V ≠ ⊤) : Infinite E := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  apply hV; ext x; simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0; · exact hx0 ▸ V.zero_mem
  rcases V.mem_or_inv_mem x with hx | hxi; · exact hx
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 x hx0))
  have h1 : x * x ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn]; exact congrArg Units.val hpow
  have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  rw [mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)]; exact pow_mem hxi (n - 1)

private def ringEquiv_of_langRingEquiv {K L : Type u} [_root_.Field K] [_root_.Field L]
    (e : @Language.Equiv Language.ring K L (FirstOrder.Ring.compatibleRingOfRing K).toStructure
      (FirstOrder.Ring.compatibleRingOfRing L).toStructure) : K ≃+* L :=
  let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := FirstOrder.Ring.compatibleRingOfRing L
  { toEquiv := e.toEquiv
    map_add' := fun x y ↦ by
      have h := e.map_fun (n := 2) .add ![x, y]; change e (x + y) = e x + e y
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h
    map_mul' := fun x y ↦ by
      have h := e.map_fun (n := 2) .mul ![x, y]; change e (x * y) = e x * e y
      simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h }

private lemma compatibleRing_eq_of_modelField (K : Type u) [s : Language.ring.Structure K]
    [K ⊨ Theory.field] :
    let _ : _root_.Field K := FirstOrder.Field.fieldOfModelField K
    (FirstOrder.Ring.compatibleRingOfRing K).toStructure = s := by
  let _ : _root_.Field K := FirstOrder.Field.fieldOfModelField K
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
  refine FirstOrder.Language.Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun x ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ Empty.elim r)
  cases f with
  | add => exact (FirstOrder.Ring.CompatibleRing.funMap_add x).symm
  | mul => exact (FirstOrder.Ring.CompatibleRing.funMap_mul x).symm
  | neg => exact (FirstOrder.Ring.CompatibleRing.funMap_neg x).symm
  | zero => exact (FirstOrder.Ring.CompatibleRing.funMap_zero x).symm
  | one => exact (FirstOrder.Ring.CompatibleRing.funMap_one x).symm

private lemma henselian_of_ringEquiv {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fR := f.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ := HenselianLocalRing.is_henselian fR (hmon.map e.symm.toRingHom)
    (e.symm.toRingHom a₀)
    (by
      dsimp only [fR]; rw [Polynomial.eval_map_apply, IsLocalRing.mem_maximalIdeal]
      exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hfev (by simpa using hu.map e.toRingHom))
    (by
      dsimp only [fR]; rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      exact hderiv.map e.symm.toRingHom)
  refine ⟨e a, ?_, ?_⟩
  · have h1 : e (fR.eval a) = f.eval (e a) := by
      dsimp only [fR]; rw [Polynomial.eval_map]
      simpa using Polynomial.hom_eval₂ f e.symm.toRingHom e.toRingHom a
    change f.eval (e a) = 0; rw [← h1, ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal]
    exact fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp ha_diff
      (by simpa using hu.map e.symm.toRingHom)

private lemma vec1_of_fun {α : Type*} (f : Fin 1 → α) : f = ![f 0] := by ext i; fin_cases i; rfl

private lemma vec2_of_fun {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext i; fin_cases i <;> rfl

private lemma funMap_eq_elim0 {M : Type u} [twoFieldLang.Structure M] (c : TFFun0) (xs : Fin 0 →
    M) :
    Structure.funMap (L := twoFieldLang) c xs = Structure.funMap (L := twoFieldLang) c Fin.elim0 :=
  congrArg _ (Subsingleton.elim _ _)

private lemma funMap_eq_vec1 {M : Type u} [twoFieldLang.Structure M] (f : TFFun1) (xs : Fin 1 → M) :
    Structure.funMap (L := twoFieldLang) f xs = Structure.funMap (L := twoFieldLang) f ![xs 0] :=
  congrArg _ (vec1_of_fun xs)

private lemma funMap_eq_vec2 {M : Type u} [twoFieldLang.Structure M] (f : TFFun2) (xs : Fin 2 → M) :
    Structure.funMap (L := twoFieldLang) f xs = Structure.funMap (L :=
      twoFieldLang) f ![xs 0, xs 1] :=
  congrArg _ (vec2_of_fun xs)

private abbrev PredRingClosed (M : Type u) [twoFieldLang.Structure M]
    (r : TFRel1) (z o : TFFun0) : Prop :=
  Structure.RelMap (L := twoFieldLang) r
      ![Structure.funMap (L := twoFieldLang) (M := M) z Fin.elim0] ∧
  Structure.RelMap (L := twoFieldLang) r
      ![Structure.funMap (L := twoFieldLang) (M := M) o Fin.elim0] ∧
  (∀ a : M, Structure.RelMap (L := twoFieldLang) r ![a] →
    Structure.RelMap (L := twoFieldLang) r ![Structure.funMap (L :=
      twoFieldLang) TFFun1.neg ![a] ]) ∧
  (∀ a b : M, Structure.RelMap (L := twoFieldLang) r ![a] →
    Structure.RelMap (L := twoFieldLang) r ![b] →
    Structure.RelMap (L := twoFieldLang) r
      ![Structure.funMap (L := twoFieldLang) TFFun2.add ![a, b] ]) ∧
  (∀ a b : M, Structure.RelMap (L := twoFieldLang) r ![a] →
    Structure.RelMap (L := twoFieldLang) r ![b] →
    Structure.RelMap (L := twoFieldLang) r
      ![Structure.funMap (L := twoFieldLang) TFFun2.mul ![a, b] ])

private lemma transfer_closure {M M' : Type u} [twoFieldLang.Structure M]
    [twoFieldLang.Structure M'] (emb : M ↪ₑ[twoFieldLang] M') (r : TFRel1) (z o : TFFun0)
    (hcl : PredRingClosed M r z o) : PredRingClosed M' r z o := by
  have h1 : ∀ c : TFFun0,
      Structure.RelMap (L := twoFieldLang) r
        ![Structure.funMap (L := twoFieldLang) (M := M) c Fin.elim0] →
      Structure.RelMap (L := twoFieldLang) r
        ![Structure.funMap (L := twoFieldLang) (M := M') c Fin.elim0] := fun c hc ↦ by
    have hiff := emb.map_sentence
      (Relations.boundedFormula₁ (L := twoFieldLang) r (Term.func c Fin.elim0))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁, Term.realize_func,
      funMap_eq_elim0] at hiff
    exact hiff.mp hc
  have hbin : ∀ f : TFFun2,
      (∀ a b : M, Structure.RelMap (L := twoFieldLang) r ![a] →
        Structure.RelMap (L := twoFieldLang) r ![b] →
        Structure.RelMap (L := twoFieldLang) r
          ![Structure.funMap (L := twoFieldLang) f ![a, b] ]) →
      ∀ a b : M', Structure.RelMap (L := twoFieldLang) r ![a] →
        Structure.RelMap (L := twoFieldLang) r ![b] →
        Structure.RelMap (L := twoFieldLang) r
          ![Structure.funMap (L := twoFieldLang) f ![a, b] ] := fun f hf ↦ by
    have hiff := emb.map_sentence (∀' ∀' (Relations.boundedFormula₁ r (&(0 : Fin 2)) ⟹
      Relations.boundedFormula₁ r (&(1 : Fin 2)) ⟹
      Relations.boundedFormula₁ r (Term.func f ![&(0 : Fin 2), &(1 : Fin 2)])))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
    intro a b ha hb
    have h := (hiff.mp fun x y hx hy ↦ by rw [funMap_eq_vec2]; exact hf x y hx hy) a b ha hb
    rwa [funMap_eq_vec2] at h
  refine ⟨h1 z hcl.1, h1 o hcl.2.1, ?_, hbin TFFun2.add hcl.2.2.2.1, hbin TFFun2.mul hcl.2.2.2.2⟩
  have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ r (&(0 : Fin 1)) ⟹
    Relations.boundedFormula₁ r (Term.func TFFun1.neg ![&(0 : Fin 1)])))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
  intro a ha; have h := (hiff.mp fun x hx ↦ by rw [funMap_eq_vec1]; exact hcl.2.2.1 x hx) a ha
  rwa [funMap_eq_vec1] at h

private lemma transfer_pred_sub {M M' : Type u} [twoFieldLang.Structure M]
    [twoFieldLang.Structure M'] (emb : M ↪ₑ[twoFieldLang] M') (r₁ r₂ : TFRel1)
    (h : ∀ x : M, Structure.RelMap (L := twoFieldLang) r₁ ![x] →
      Structure.RelMap (L := twoFieldLang) r₂ ![x]) :
    ∀ x : M', Structure.RelMap (L := twoFieldLang) r₁ ![x] →
      Structure.RelMap (L := twoFieldLang) r₂ ![x] := by
  have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ r₁ (&(0 : Fin 1)) ⟹
    Relations.boundedFormula₁ r₂ (&(0 : Fin 1))))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp,
    BoundedFormula.realize_rel₁] at hiff
  exact hiff.mp h

private abbrev mkPredRingStruct {M : Type u} [twoFieldLang.Structure M] (r : TFRel1)
    (ι : Language.ring →ᴸ twoFieldLang) (z o : TFFun0)
    (hz_eq : ι.onFunction .zero = z) (ho_eq : ι.onFunction .one = o)
    (hneg_eq : ι.onFunction .neg = TFFun1.neg) (hadd_eq : ι.onFunction .add = TFFun2.add)
    (hmul_eq : ι.onFunction .mul = TFFun2.mul) (hcl : PredRingClosed M r z o) :
    Language.ring.Structure ({x : M | Structure.RelMap (L := twoFieldLang) r ![x]} : Set M) where
  funMap {m} f xs :=
    ⟨Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)), by
      cases f with
      | add => rw [hadd_eq]; exact
          (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.1 _ _ (xs 0).2 (xs 1).2
      | mul => rw [hmul_eq]; exact
          (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.2 _ _ (xs 0).2 (xs 1).2
      | neg => rw [hneg_eq]; exact (vec1_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.1 _ (xs 0).2
      | zero => rw [hz_eq]; exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.1
      | one => rw [ho_eq]; exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.2.1⟩
  RelMap r _ := Empty.elim r

private abbrev mkPredValStruct {M : Type u} [twoFieldLang.Structure M]
    (hcl : PredRingClosed M TFRel1.predE TFFun0.zeroA TFFun0.oneA) :
    Language.valuedRing.Structure
      ({x : M | Structure.RelMap (L := twoFieldLang) TFRel1.predE ![x]} : Set M) where
  funMap {m} f xs :=
    ⟨Structure.funMap (tfValLHomE.onFunction f) (fun i ↦ (xs i : M)), by
      rcases f with f | e
      · cases f with
        | add => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.1 _ _ (xs 0).2 (xs 1).2
        | mul => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.2 _ _ (xs 0).2 (xs 1).2
        | neg => exact (vec1_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.1 _ (xs 0).2
        | zero => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.1
        | one => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.2.1
      · exact Empty.elim e⟩
  RelMap {m} r xs := Structure.RelMap (tfValLHomE.onRelation r) (fun i ↦ (xs i : M))

private lemma predRingOps {M : Type u} [twoFieldLang.Structure M]
    (r : TFRel1) (ι : Language.ring →ᴸ twoFieldLang) (z o : TFFun0)
    (hz : ι.onFunction .zero = z) (ho : ι.onFunction .one = o)
    (hn : ι.onFunction .neg = TFFun1.neg) (ha : ι.onFunction .add = TFFun2.add)
    (hm : ι.onFunction .mul = TFFun2.mul) (hcl : PredRingClosed M r z o)
    (hF : @Theory.Model Language.ring
      ({x : M | Structure.RelMap (L := twoFieldLang) r ![x]} : Set M)
      (mkPredRingStruct r ι z o hz ho hn ha hm hcl) Theory.field) :
    let P := ({x : M | Structure.RelMap (L := twoFieldLang) r ![x]} : Set M)
    let _ := mkPredRingStruct r ι z o hz ho hn ha hm hcl
    let _ : _root_.Field P := FirstOrder.Field.fieldOfModelField P
    ((0 : P) : M) = Structure.funMap (L := twoFieldLang) z Fin.elim0 ∧
    ((1 : P) : M) = Structure.funMap (L := twoFieldLang) o Fin.elim0 ∧
    (∀ x y : P, ((x + y : P) : M) = Structure.funMap (L := twoFieldLang) TFFun2.add ![x.1, y.1]) ∧
    (∀ x y : P, ((x * y : P) : M) = Structure.funMap (L :=
      twoFieldLang) TFFun2.mul ![x.1, y.1]) := by
  let P := ({x : M | Structure.RelMap (L := twoFieldLang) r ![x]} : Set M)
  let _ := mkPredRingStruct r ι z o hz ho hn ha hm hcl
  let _ : _root_.Field P := FirstOrder.Field.fieldOfModelField P
  let _ := FirstOrder.Field.compatibleRingOfModelField P
  open FirstOrder.Ring.CompatibleRing in
  refine ⟨(congrArg Subtype.val (funMap_zero (R := P) Fin.elim0).symm).trans
      (by change Structure.funMap (ι.onFunction .zero) _ = _; rw [hz]; exact funMap_eq_elim0 z _),
    (congrArg Subtype.val (funMap_one (R := P) Fin.elim0).symm).trans
      (by change Structure.funMap (ι.onFunction .one) _ = _; rw [ho]; exact funMap_eq_elim0 o _),
    fun x y ↦ (congrArg Subtype.val (funMap_add (R := P) ![x, y]).symm).trans
      (by change Structure.funMap (ι.onFunction .add) _ = _; rw [ha]; exact funMap_eq_vec2 _ _),
    fun x y ↦ (congrArg Subtype.val (funMap_mul (R := P) ![x, y]).symm).trans
      (by change Structure.funMap (ι.onFunction .mul) _ = _; rw [hm]; exact funMap_eq_vec2 _ _)⟩

private def comapValRingEquiv {K L : Type*} [_root_.Field K] [_root_.Field L]
    (V : ValuationSubring K) (e : K ≃+* L) : V ≃+* V.comap e.symm.toRingHom where
  toFun x := ⟨e x.1, by simp⟩; invFun y := ⟨e.symm y.1, y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1); map_add' x y := Subtype.ext (map_add e x.1 y.1)

private lemma comapVal_ne_top {K L : Type*} [_root_.Field K] [_root_.Field L]
    (V : ValuationSubring K) (e : K ≃+* L) (hV : V ≠ ⊤) : V.comap e.symm.toRingHom ≠ ⊤ :=
  fun htop ↦ hV <| by
    ext x; simp only [ValuationSubring.mem_top, iff_true]
    have hmem : e x ∈ V.comap e.symm.toRingHom := htop ▸ ValuationSubring.mem_top _
    change e.symm (e x) ∈ V at hmem; rwa [e.symm_apply_apply] at hmem

/-- Unified special-model transfer: given fields `A ≡ F ≡ B`, a subfield `E ≤ A`, a proper
valuation subring `V ≠ ⊤` of `E`, and a ring homomorphism `φ : ResidueField V →+* B`, there exist
a field `K' ≡ F`, a subfield `E' ≤ K'`, a proper valuation subring `V' ≠ ⊤` of `E'`, and a ring
homomorphism `φ' : ResidueField V' →+* K'`, preserving `E = ⊤`, `HenselianLocalRing V`, and
surjectivity of `φ`. -/
private theorem special_transfer_twoField
    {F A B : Type u} [_root_.Field F] [_root_.Field A] [_root_.Field B]
    (hAF : RingElemEquiv A F) (hBF : RingElemEquiv B F)
    (E : Subfield A) (V : ValuationSubring E) (hV : V ≠ ⊤)
    (φ : IsLocalRing.ResidueField V →+* B) :
    ∃ (K' : Type u) (_ : _root_.Field K') (E' : Subfield K') (V' : ValuationSubring E')
      (φ' : IsLocalRing.ResidueField V' →+* K'),
      RingElemEquiv K' F ∧ V' ≠ ⊤ ∧
      (E = ⊤ → E' = ⊤) ∧
      (HenselianLocalRing V → HenselianLocalRing V') ∧
      (Function.Surjective φ → Function.Surjective φ') := by
  classical
  have _ : Infinite E := infinite_of_ne_top_valuationSubring V hV
  have _ : Infinite A := Infinite.of_injective E.subtype E.subtype_injective
  have _ : Infinite F := not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite A› (hAF.finite_iff.mpr hfin)
  have _ : Infinite B := not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite F› (hBF.finite_iff.mp hfin)
  let M : Type u := A ⊕ B
  have _ : Infinite M := Infinite.of_injective Sum.inl Sum.inl_injective
  let _ : twoFieldLang.Structure M := twoFieldStructure E V φ
  obtain ⟨M', sM', emb, hspec, -⟩ :=
    twoFieldLang.exists_elementaryEmbedding_isSpecial_of_card_le M Cardinal.aleph0.{u}
      card_twoFieldLang_le_aleph0
  let PA : Set M := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predA ![x]}
  let PB : Set M := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predB ![x]}
  let PE : Set M := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predE ![x]}
  have hclA_M : PredRingClosed M TFRel1.predA TFFun0.zeroA TFFun0.oneA :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  have hclB_M : PredRingClosed M TFRel1.predB TFFun0.zeroB TFFun0.oneB :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  have hclE_M : PredRingClosed M TFRel1.predE TFFun0.zeroA TFFun0.oneA :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  let sPA := mkPredRingStruct TFRel1.predA tfRingLHomA TFFun0.zeroA TFFun0.oneA
    rfl rfl rfl rfl rfl hclA_M
  let sPB := mkPredRingStruct TFRel1.predB tfRingLHomB TFFun0.zeroB TFFun0.oneB
    rfl rfl rfl rfl rfl hclB_M
  let sPE := mkPredValStruct hclE_M
  open FirstOrder.Ring.CompatibleRing in
  let ePA : @Language.Equiv Language.ring A PA
      (FirstOrder.Ring.compatibleRingOfRing A).toStructure sPA :=
    let _ := FirstOrder.Ring.compatibleRingOfRing A; let _ := sPA
    { toFun := fun a ↦ ⟨Sum.inl a, a, rfl⟩
      invFun := fun x ↦ match x.1 with | Sum.inl a => a | Sum.inr _ => 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨y, a, hy⟩; apply Subtype.ext; change y = Sum.inl a at hy; simp [hy]
      map_fun' := fun {m} f xs ↦ by
        cases f <;> exact Subtype.ext (by
          simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero, funMap_one]; rfl)
      map_rel' := fun r _ ↦ Empty.elim r }
  open FirstOrder.Ring.CompatibleRing in
  let ePB : @Language.Equiv Language.ring B PB
      (FirstOrder.Ring.compatibleRingOfRing B).toStructure sPB :=
    let _ := FirstOrder.Ring.compatibleRingOfRing B; let _ := sPB
    { toFun := fun b ↦ ⟨Sum.inr b, b, rfl⟩
      invFun := fun x ↦ match x.1 with | Sum.inr b => b | Sum.inl _ => 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨y, b, hy⟩; apply Subtype.ext; change y = Sum.inr b at hy; simp [hy]
      map_fun' := fun {m} f xs ↦ by
        cases f <;> exact Subtype.ext (by
          simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero, funMap_one]; rfl)
      map_rel' := fun r _ ↦ Empty.elim r }
  open FirstOrder.Ring.CompatibleRing in
  let ePE : @Language.Equiv Language.valuedRing E PE (valStructure V) sPE :=
    let _ := valStructure V; let _ := sPE
    { toFun := fun a ↦ ⟨Sum.inl (a : A), a, rfl⟩
      invFun := fun x ↦ match x.1 with
        | Sum.inl a => if h : a ∈ E then ⟨a, h⟩ else 0
        | Sum.inr _ => 0
      left_inv := fun a ↦ by simp [a.2]
      right_inv := fun x ↦ by
        rcases x with ⟨y, a, hy⟩; apply Subtype.ext; change y = Sum.inl a.1 at hy; simp [hy, a.2]
      map_fun' := fun {m} f xs ↦ by
        rcases f with f | e
        · apply Subtype.ext
          change Sum.inl ((@Structure.funMap _ _ (valStructure V) _ (Sum.inl f) xs : E) : A) = _
          rw [valStructure_funMap_inl V]
          cases f <;> simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero,
            funMap_one] <;> rfl
        · exact Empty.elim e
      map_rel' := fun {m} r xs ↦ by
        rcases r with e | u; · exact Empty.elim e
        match m, u with
        | 1, () =>
          have hrel := valStructure_relMap_valRel V xs
          change (∃ a : V, Sum.inl (xs 0 : A) = Sum.inl ((a : E) : A)) ↔
            @Structure.RelMap _ _ (valStructure V) 1 Language.valuedRing.valRel xs
          rw [hrel]
          exact ⟨fun ⟨a, ha⟩ ↦ (show xs 0 = a.1 from Subtype.ext (Sum.inl.inj ha)) ▸ a.2,
            fun hx ↦ ⟨⟨xs 0, hx⟩, rfl⟩⟩ }
  have hclA := transfer_closure emb TFRel1.predA TFFun0.zeroA TFFun0.oneA hclA_M
  have hclB := transfer_closure emb TFRel1.predB TFFun0.zeroB TFFun0.oneB hclB_M
  have hclE := transfer_closure emb TFRel1.predE TFFun0.zeroA TFFun0.oneA hclE_M
  let PA' : Set M' := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predA ![x]}
  let PB' : Set M' := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predB ![x]}
  let PE' : Set M' := {x | Structure.RelMap (L := twoFieldLang) TFRel1.predE ![x]}
  let sPA' := mkPredRingStruct TFRel1.predA tfRingLHomA TFFun0.zeroA TFFun0.oneA
    rfl rfl rfl rfl rfl hclA
  let sPB' := mkPredRingStruct TFRel1.predB tfRingLHomB TFFun0.zeroB TFFun0.oneB
    rfl rfl rfl rfl rfl hclB
  let sPE' := mkPredValStruct hclE
  let _ := sPA'; let _ := sPB'; let _ := sPE'
  have hPA'_sent : ∀ σ : Language.ring.Sentence, PA' ⊨ σ ↔ @Sentence.Realize Language.ring A
      (FirstOrder.Ring.compatibleRingOfRing A).toStructure σ := fun σ ↦ by
    let _ := (FirstOrder.Ring.compatibleRingOfRing A).toStructure; let _ := sPA
    exact (realize_relativizePred_sentence tfRingLHomA TFRel1.predA PA' (fun _ ↦ Iff.rfl)
      (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) σ).symm.trans <| (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence tfRingLHomA TFRel1.predA PA (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
        (fun r _ ↦ Empty.elim r) σ).trans (ePA.toElementaryEmbedding.map_sentence σ).symm
  have hPB'_sent : ∀ σ : Language.ring.Sentence, PB' ⊨ σ ↔ @Sentence.Realize Language.ring B
      (FirstOrder.Ring.compatibleRingOfRing B).toStructure σ := fun σ ↦ by
    let _ := (FirstOrder.Ring.compatibleRingOfRing B).toStructure; let _ := sPB
    exact (realize_relativizePred_sentence tfRingLHomB TFRel1.predB PB' (fun _ ↦ Iff.rfl)
      (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) σ).symm.trans <| (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence tfRingLHomB TFRel1.predB PB (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
        (fun r _ ↦ Empty.elim r) σ).trans (ePB.toElementaryEmbedding.map_sentence σ).symm
  have hPE'_sent : ∀ σ : Language.valuedRing.Sentence, PE' ⊨ σ ↔
      @Sentence.Realize Language.valuedRing E (valStructure V) σ := fun σ ↦ by
    let _ := valStructure V; let _ := sPE
    exact (realize_relativizePred_sentence tfValLHomE TFRel1.predE PE' (fun _ ↦ Iff.rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) σ).symm.trans <| (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence tfValLHomE TFRel1.predE PE (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ Iff.rfl) σ).trans (ePE.toElementaryEmbedding.map_sentence σ).symm
  have hPA'_fld : PA' ⊨ Theory.field := ⟨fun σ hσ ↦ (hPA'_sent σ).mpr
    ((inferInstance : @Theory.Model Language.ring A
      (FirstOrder.Ring.compatibleRingOfRing A).toStructure Theory.field).realize_of_mem σ hσ)⟩
  have hPB'_fld : PB' ⊨ Theory.field := ⟨fun σ hσ ↦ (hPB'_sent σ).mpr
    ((inferInstance : @Theory.Model Language.ring B
      (FirstOrder.Ring.compatibleRingOfRing B).toStructure Theory.field).realize_of_mem σ hσ)⟩
  let _ : _root_.Field PA' := FirstOrder.Field.fieldOfModelField PA'
  let _ : _root_.Field PB' := FirstOrder.Field.fieldOfModelField PB'
  have hPA'_compat : (FirstOrder.Ring.compatibleRingOfRing PA').toStructure = sPA' :=
    compatibleRing_eq_of_modelField PA'
  have hPB'_compat : (FirstOrder.Ring.compatibleRingOfRing PB').toStructure = sPB' :=
    compatibleRing_eq_of_modelField PB'
  have hElemA : RingElemEquiv PA' A := by
    rw [ringElemEquiv_iff]; intro σ; rw [hPA'_compat]; exact hPA'_sent σ
  have hElemB : RingElemEquiv PB' B := by
    rw [ringElemEquiv_iff]; intro σ; rw [hPB'_compat]; exact hPB'_sent σ
  have hPA'_inf : PA'.Infinite := Set.infinite_coe_iff.mp <| not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite A› (hElemA.finite_iff.mp hfin)
  have hPB'_inf : PB'.Infinite := Set.infinite_coe_iff.mp <| not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite B› (hElemB.finite_iff.mp hfin)
  obtain ⟨hspecA, hcardA⟩ := isSpecial_of_relativized_pred tfRingLHomA TFRel1.predA hspec PA'
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) hPA'_inf
  obtain ⟨hspecB, hcardB⟩ := isSpecial_of_relativized_pred tfRingLHomB TFRel1.predB hspec PB'
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) hPB'_inf
  have hElemBA : RingElemEquiv PB' PA' := hElemB.trans (hBF.trans (hAF.symm.trans hElemA.symm))
  obtain ⟨eBA_lang⟩ := IsSpecial.nonempty_equiv_of_sentence_imp hspecB hspecA
    (hcardB.trans hcardA.symm) fun σ hσ ↦ by
      have hiff := (ringElemEquiv_iff.mp hElemBA) σ
      rw [hPB'_compat, hPA'_compat] at hiff; exact hiff.mp hσ
  have eBA : PB' ≃+* PA' :=
    ringEquiv_of_langRingEquiv (by rw [hPB'_compat, hPA'_compat]; exact eBA_lang)
  have hEsubA := transfer_pred_sub emb TFRel1.predE TFRel1.predA fun _ ⟨a, ha⟩ ↦ ⟨(a : A), ha⟩
  have hVsubE := transfer_pred_sub emb TFRel1.predV TFRel1.predE fun _ ⟨a, ha⟩ ↦ ⟨(a : E), ha⟩
  have _ : PE' ⊨ Theory.valuedField := ⟨fun σ hσ ↦ (hPE'_sent σ).mpr
    ((model_valuedField V).realize_of_mem σ hσ)⟩
  let _ : _root_.Field PE' := fieldOfModelValuedField PE'
  let V_PE' : ValuationSubring PE' := valuationSubringOfModel PE'
  have hValStruct_PE' : valStructure V_PE' = sPE' := valStructure_valuationSubringOfModel PE'
  have hPA'_ops := predRingOps TFRel1.predA tfRingLHomA TFFun0.zeroA TFFun0.oneA
    rfl rfl rfl rfl rfl hclA hPA'_fld
  have hPB'_ops := predRingOps TFRel1.predB tfRingLHomB TFFun0.zeroB TFFun0.oneB
    rfl rfl rfl rfl rfl hclB hPB'_fld
  have hPE'_ops : ((0 : PE') : M') = Structure.funMap (L := twoFieldLang) TFFun0.zeroA Fin.elim0 ∧
      ((1 : PE') : M') = Structure.funMap (L := twoFieldLang) TFFun0.oneA Fin.elim0 ∧
      (∀ x y : PE', ((x + y : PE') : M') =
        Structure.funMap (L := twoFieldLang) TFFun2.add ![x.1, y.1]) ∧
      (∀ x y : PE', ((x * y : PE') : M') =
        Structure.funMap (L := twoFieldLang) TFFun2.mul ![x.1, y.1]) := by
    let _ := FirstOrder.Ring.compatibleRingOfRing PE'
    open FirstOrder.Ring.CompatibleRing in
    have hfun : ∀ {m} (f : Language.ring.Functions m) (xs : Fin m → PE'),
        ((Structure.funMap f xs : PE') : M') =
          Structure.funMap (tfRingLHomA.onFunction f) (fun i ↦ (xs i : M')) := fun f xs ↦ by
      rw [← valStructure_funMap_inl V_PE', hValStruct_PE']; rfl
    open FirstOrder.Ring.CompatibleRing in
    exact ⟨(congrArg Subtype.val (funMap_zero (R := PE') Fin.elim0).symm).trans
        ((hfun .zero _).trans (funMap_eq_elim0 TFFun0.zeroA _)),
      (congrArg Subtype.val (funMap_one (R := PE') Fin.elim0).symm).trans
        ((hfun .one _).trans (funMap_eq_elim0 TFFun0.oneA _)),
      fun x y ↦ (congrArg Subtype.val (funMap_add (R := PE') ![x, y]).symm).trans
        ((hfun .add _).trans (funMap_eq_vec2 TFFun2.add _)),
      fun x y ↦ (congrArg Subtype.val (funMap_mul (R := PE') ![x, y]).symm).trans
        ((hfun .mul _).trans (funMap_eq_vec2 TFFun2.mul _))⟩
  let hPE'_to_PA' : PE' →+* PA' :=
    { toFun := fun x ↦ ⟨x.1, hEsubA x.1 x.2⟩
      map_one' := Subtype.ext (hPE'_ops.2.1.trans hPA'_ops.2.1.symm)
      map_zero' := Subtype.ext (hPE'_ops.1.trans hPA'_ops.1.symm)
      map_add' := fun x y ↦ Subtype.ext ((hPE'_ops.2.2.1 x y).trans
        (hPA'_ops.2.2.1 ⟨x.1, hEsubA x.1 x.2⟩ ⟨y.1, hEsubA y.1 y.2⟩).symm)
      map_mul' := fun x y ↦ Subtype.ext ((hPE'_ops.2.2.2 x y).trans
        (hPA'_ops.2.2.2 ⟨x.1, hEsubA x.1 x.2⟩ ⟨y.1, hEsubA y.1 y.2⟩).symm) }
  let E' : Subfield PA' := hPE'_to_PA'.fieldRange
  let eE' : PE' ≃+* E' := RingEquiv.ofBijective hPE'_to_PA'.rangeRestrictField
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : E' ↦ (z.1 : M')) h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let V' : ValuationSubring E' := V_PE'.comap eE'.symm.toRingHom
  let eV' : V_PE' ≃+* V' := comapValRingEquiv V_PE' eE'
  have hmemV : ∀ x : PE', x ∈ V_PE' ↔ Structure.RelMap (L := twoFieldLang) TFRel1.predV ![x.1] :=
    fun x ↦ (mem_valuationSubringOfModel_iff PE' x).trans <| by
      change Structure.RelMap (L := twoFieldLang) TFRel1.predV (fun i ↦ (![x] i : M')) ↔ _
      exact iff_of_eq (congrArg _ (vec1_of_fun fun i ↦ (![x] i : M')))
  have hV'_ne : V' ≠ ⊤ := by
    have hiff := emb.map_sentence (∃' (Relations.boundedFormula₁ TFRel1.predE (&(0 : Fin 1)) ⊓
      ∼(Relations.boundedFormula₁ TFRel1.predV (&(0 : Fin 1)))))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₁] at hiff
    obtain ⟨x, hxE, hxV⟩ := hiff.mp (by
      have ⟨a, ha⟩ : ∃ a : E, a ∉ V := by
        by_contra hall; push Not at hall; exact hV (by ext x; simp [hall x])
      exact ⟨Sum.inl (a : A), ⟨a, rfl⟩, fun ⟨v, hv⟩ ↦
        ha ((show a = v.1 from Subtype.ext (Sum.inl.inj hv)) ▸ v.2)⟩)
    intro htop
    have hxmem : eE' ⟨x, hxE⟩ ∈ V' := htop ▸ ValuationSubring.mem_top _
    exact hxV ((hmemV ⟨x, hxE⟩).mp (by simpa [V', eE'] using hxmem))
  have hE_top : E = ⊤ → E' = ⊤ := fun hEt ↦ by
    have hAsubE := transfer_pred_sub emb TFRel1.predA TFRel1.predE fun _ ⟨a, ha⟩ ↦
      ⟨⟨a, hEt ▸ Subfield.mem_top a⟩, ha⟩
    ext y; simp only [Subfield.mem_top, iff_true]; exact ⟨⟨y.1, hAsubE y.1 y.2⟩, rfl⟩
  have hHens : HenselianLocalRing V → HenselianLocalRing V' := fun hHV ↦ by
    have hPE'_hens : PE' ⊨ Theory.henselianValuedField := ⟨fun σ hσ ↦ (hPE'_sent σ).mpr
      (((model_henselianValuedField_iff V).mpr hHV).realize_of_mem σ hσ)⟩
    have _ : HenselianLocalRing V_PE' := by
      rw [← model_henselianValuedField_iff V_PE', hValStruct_PE']; exact hPE'_hens
    exact henselian_of_ringEquiv eV'
  have hResInB : ∀ x : M', Structure.RelMap (L := twoFieldLang) TFRel1.predV ![x] →
      Structure.RelMap (L := twoFieldLang) TFRel1.predB
        ![Structure.funMap (L := twoFieldLang) TFFun1.resMap ![x] ] := by
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ TFRel1.predV (&(0 : Fin 1)) ⟹
      Relations.boundedFormula₁ TFRel1.predB (Term.func TFFun1.resMap ![&(0 : Fin 1)])))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
    intro x hx
    have h := (hiff.mp (by
      rintro _ ⟨a, rfl⟩; rw [funMap_eq_vec1]
      exact ⟨φ (IsLocalRing.residue V a), twoField_resMap_inl E V φ a⟩)) x hx
    rwa [funMap_eq_vec1] at h
  have hResConst : ∀ cA cB : TFFun0,
      Structure.funMap (L := twoFieldLang) TFFun1.resMap
          ![Structure.funMap (L := twoFieldLang) (M := M) cA Fin.elim0] =
        Structure.funMap (L := twoFieldLang) (M := M) cB Fin.elim0 →
      Structure.funMap (L := twoFieldLang) TFFun1.resMap
          ![Structure.funMap (L := twoFieldLang) (M := M') cA Fin.elim0] =
        Structure.funMap (L := twoFieldLang) (M := M') cB Fin.elim0 := fun cA cB hM ↦ by
    have hC : ∀ {N : Type u} [twoFieldLang.Structure N],
        (Term.realize (L := twoFieldLang) (Sum.elim (default : Empty → N) (default : Fin 0 → N))
            (Term.func (L := twoFieldLang) TFFun1.resMap
              ![Term.func (L := twoFieldLang) cA Fin.elim0]) =
          Term.realize (L := twoFieldLang) (Sum.elim (default : Empty → N) (default : Fin 0 → N))
            (Term.func (L := twoFieldLang) cB Fin.elim0)) ↔
        (Structure.funMap (L := twoFieldLang) TFFun1.resMap
            ![Structure.funMap (L := twoFieldLang) (M := N) cA Fin.elim0] =
          Structure.funMap (L := twoFieldLang) (M := N) cB Fin.elim0) := by
      intro N _; rw [Term.realize_func, funMap_eq_vec1, Term.realize_func, funMap_eq_elim0]
      change (Structure.funMap (L := twoFieldLang) TFFun1.resMap
        ![Term.realize (L := twoFieldLang) _ (Term.func (L := twoFieldLang) cA Fin.elim0)] = _) ↔ _
      rw [Term.realize_func, funMap_eq_elim0]
    have hiff := emb.map_sentence (Term.func TFFun1.resMap ![Term.func cA Fin.elim0] ='
      Term.func cB Fin.elim0)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual] at hiff
    exact hC.mp (hiff.mp (hC.mpr hM))
  have hResZero := hResConst TFFun0.zeroA TFFun0.zeroB <|
    (twoField_resMap_inl E V φ 0).trans (by simp; rfl)
  have hResOne := hResConst TFFun0.oneA TFFun0.oneB <|
    (twoField_resMap_inl E V φ 1).trans (by simp; rfl)
  have hResBin : ∀ f : TFFun2,
      (∀ x y : M, Structure.RelMap (L := twoFieldLang) TFRel1.predV ![x] →
        Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] →
        Structure.funMap (L := twoFieldLang) TFFun1.resMap
            ![Structure.funMap (L := twoFieldLang) f ![x, y] ] =
          Structure.funMap (L := twoFieldLang) f
            ![Structure.funMap (L := twoFieldLang) TFFun1.resMap ![x],
              Structure.funMap (L := twoFieldLang) TFFun1.resMap ![y] ]) →
      ∀ x y : M', Structure.RelMap (L := twoFieldLang) TFRel1.predV ![x] →
        Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] →
        Structure.funMap (L := twoFieldLang) TFFun1.resMap
            ![Structure.funMap (L := twoFieldLang) f ![x, y] ] =
          Structure.funMap (L := twoFieldLang) f
            ![Structure.funMap (L := twoFieldLang) TFFun1.resMap ![x],
              Structure.funMap (L := twoFieldLang) TFFun1.resMap ![y] ] := fun f hf ↦ by
    have hL : ∀ {N : Type u} [twoFieldLang.Structure N] (u v : N),
        Term.realize (L := twoFieldLang)
          (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc default u) v))
          (Term.func (L := twoFieldLang) TFFun1.resMap
            ![Term.func (L := twoFieldLang) f ![&(0 : Fin 2), &(1 : Fin 2)] ]) =
          Structure.funMap (L := twoFieldLang) TFFun1.resMap
            ![Structure.funMap (L := twoFieldLang) f ![u, v] ] := fun u v ↦ by
      rw [Term.realize_func, funMap_eq_vec1]; congr 1
      change ![Term.realize (L := twoFieldLang) _
        (Term.func (L := twoFieldLang) f ![&(0 : Fin 2), &(1 : Fin 2)])] = _
      rw [Term.realize_func, funMap_eq_vec2]; rfl
    have hR : ∀ {N : Type u} [twoFieldLang.Structure N] (u v : N),
        Term.realize (L := twoFieldLang)
          (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc default u) v))
          (Term.func (L := twoFieldLang) f
            ![Term.func (L := twoFieldLang) TFFun1.resMap ![&(0 : Fin 2)],
              Term.func (L := twoFieldLang) TFFun1.resMap ![&(1 : Fin 2)] ]) =
          Structure.funMap (L := twoFieldLang) f
            ![Structure.funMap (L := twoFieldLang) TFFun1.resMap ![u],
              Structure.funMap (L := twoFieldLang) TFFun1.resMap ![v] ] := fun u v ↦ by
      rw [Term.realize_func, funMap_eq_vec2]; congr 1; ext i; fin_cases i
      · exact (Term.realize_func _ _ _).trans (funMap_eq_vec1 _ _)
      · exact (Term.realize_func _ _ _).trans (funMap_eq_vec1 _ _)
    have hiff := emb.map_sentence (∀' ∀' (Relations.boundedFormula₁ TFRel1.predV (&(0 : Fin 2)) ⟹
      Relations.boundedFormula₁ TFRel1.predV (&(1 : Fin 2)) ⟹
      Term.func TFFun1.resMap ![Term.func f ![&(0 : Fin 2), &(1 : Fin 2)] ] ='
        Term.func f ![Term.func TFFun1.resMap ![&(0 : Fin 2)],
          Term.func TFFun1.resMap ![&(1 : Fin 2)] ]))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_bdEqual] at hiff
    intro x y hx hy
    have h := (hiff.mp fun u v hu hv ↦ by rw [hL, hR]; exact hf u v hu hv) x y hx hy
    rwa [hL, hR] at h
  have hResAdd := hResBin TFFun2.add (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![Sum.inl (((a + b : V) : E) : A)] = _
    rw [twoField_resMap_inl, twoField_resMap_inl, twoField_resMap_inl]; simp; rfl)
  have hResMul := hResBin TFFun2.mul (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![Sum.inl (((a * b : V) : E) : A)] = _
    rw [twoField_resMap_inl, twoField_resMap_inl, twoField_resMap_inl]; simp; rfl)
  have hResKer : ∀ x : M', Structure.RelMap (L := twoFieldLang) TFRel1.predV ![x] →
      (Structure.funMap (L := twoFieldLang) TFFun1.resMap ![x] =
          Structure.funMap (L := twoFieldLang) TFFun0.zeroB Fin.elim0 ↔
        ¬ ∃ y : M', Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] ∧
          Structure.funMap (L := twoFieldLang) TFFun2.mul ![x, y] =
            Structure.funMap (L := twoFieldLang) TFFun0.oneA Fin.elim0) := by
    have hKeq : ∀ {N : Type u} [twoFieldLang.Structure N] (u : N),
        (Term.realize (L := twoFieldLang)
            (Sum.elim (default : Empty → N) (Fin.snoc (default : Fin 0 → N) u))
            (Term.func (L := twoFieldLang) TFFun1.resMap ![&(0 : Fin 1)]) =
          Term.realize (L := twoFieldLang)
            (Sum.elim (default : Empty → N) (Fin.snoc (default : Fin 0 → N) u))
            (Term.func (L := twoFieldLang) TFFun0.zeroB Fin.elim0) ↔
          ¬ ∃ y : N, Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] ∧
            Term.realize (L := twoFieldLang)
              (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc (default : Fin 0 → N) u) y))
              (Term.func (L := twoFieldLang) TFFun2.mul ![&(0 : Fin 2), &(1 : Fin 2)]) =
            Term.realize (L := twoFieldLang)
              (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc (default : Fin 0 → N) u) y))
              (Term.func (L := twoFieldLang) TFFun0.oneA Fin.elim0)) ↔
        (Structure.funMap (L := twoFieldLang) TFFun1.resMap ![u] =
            Structure.funMap (L := twoFieldLang) TFFun0.zeroB Fin.elim0 ↔
          ¬ ∃ y : N, Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] ∧
            Structure.funMap (L := twoFieldLang) TFFun2.mul ![u, y] =
              Structure.funMap (L := twoFieldLang) TFFun0.oneA Fin.elim0) := fun u ↦ by
      refine iff_congr
        (by rw [Term.realize_func, funMap_eq_vec1, Term.realize_func, funMap_eq_elim0]; rfl)
        (not_congr <| exists_congr fun y ↦ and_congr_right fun _ ↦ by
          rw [Term.realize_func, funMap_eq_vec2, Term.realize_func, funMap_eq_elim0]; rfl)
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ TFRel1.predV (&(0 : Fin 1)) ⟹
      ((Term.func TFFun1.resMap ![&(0 : Fin 1)] =' Term.func TFFun0.zeroB Fin.elim0) ⇔
        ∼(∃' (Relations.boundedFormula₁ TFRel1.predV (&(1 : Fin 2)) ⊓
          (Term.func TFFun2.mul ![&(0 : Fin 2), &(1 : Fin 2)] ='
            Term.func TFFun0.oneA Fin.elim0))))))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_bdEqual] at hiff
    intro x hx
    exact (hKeq x).mp <| (hiff.mp (by
      rintro _ ⟨a, rfl⟩; refine (hKeq _).mpr ?_
      have hker : φ (IsLocalRing.residue V a) = 0 ↔ ¬ IsUnit a := by
        rw [map_eq_zero_iff φ φ.injective, IsLocalRing.residue_eq_zero_iff,
          IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      have hunit : IsUnit a ↔ ∃ y : M, Structure.RelMap (L := twoFieldLang) TFRel1.predV ![y] ∧
          Structure.funMap (L := twoFieldLang) TFFun2.mul ![Sum.inl ((a : E) : A), y] =
            Structure.funMap (L := twoFieldLang) TFFun0.oneA Fin.elim0 := by
        rw [isUnit_iff_exists_inv]
        exact ⟨fun ⟨b, hab⟩ ↦ ⟨Sum.inl ((b : E) : A), ⟨b, rfl⟩, by
            change Sum.inl (((a : E) : A) * ((b : E) : A)) = Sum.inl 1
            exact congrArg Sum.inl (congrArg (fun z : V ↦ ((z : E) : A)) hab)⟩,
          fun ⟨_, ⟨b, rfl⟩, hxy⟩ ↦ by
            change Sum.inl (((a : E) : A) * ((b : E) : A)) = Sum.inl 1 at hxy
            exact ⟨b, Subtype.ext (Subtype.ext (Sum.inl.inj hxy))⟩⟩
      change (Structure.funMap (L := twoFieldLang) TFFun1.resMap
        ![Sum.inl ((a : E) : A)] = Sum.inr 0) ↔ _
      rw [twoField_resMap_inl, Sum.inr.injEq, hker, hunit])) x hx
  let gV : V_PE' →+* PB' :=
    { toFun := fun x ↦ ⟨Structure.funMap (L := twoFieldLang) TFFun1.resMap ![x.1.1],
        hResInB x.1.1 ((hmemV x.1).mp x.2)⟩
      map_zero' := Subtype.ext (by
        change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![((0 : PE') : M')] = _
        rw [hPE'_ops.1, hPB'_ops.1, hResZero])
      map_one' := Subtype.ext (by
        change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![((1 : PE') : M')] = _
        rw [hPE'_ops.2.1, hPB'_ops.2.1, hResOne])
      map_add' := fun x y ↦ Subtype.ext (by
        change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![((x.1 + y.1 : PE') : M')] = _
        rw [hPE'_ops.2.2.1 x.1 y.1, hPB'_ops.2.2.1,
          hResAdd _ _ ((hmemV x.1).mp x.2) ((hmemV y.1).mp y.2)])
      map_mul' := fun x y ↦ Subtype.ext (by
        change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![((x.1 * y.1 : PE') : M')] = _
        rw [hPE'_ops.2.2.2 x.1 y.1, hPB'_ops.2.2.2,
          hResMul _ _ ((hmemV x.1).mp x.2) ((hmemV y.1).mp y.2)]) }
  have hgV_ker : ∀ a : V_PE', a ∈ IsLocalRing.maximalIdeal V_PE' → gV a = 0 := fun a ha ↦ by
    apply Subtype.ext
    change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![a.1.1] = ((0 : PB') : M')
    rw [hPB'_ops.1, hResKer a.1.1 ((hmemV a.1).mp a.2)]; rintro ⟨y, hyV, hmul⟩
    let b : V_PE' := ⟨⟨y, hVsubE y hyV⟩, (hmemV ⟨y, hVsubE y hyV⟩).mpr hyV⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_iff_exists_inv.mpr ⟨b,
      Subtype.ext <| Subtype.ext <| (hPE'_ops.2.2.2 a.1 b.1).trans (hmul.trans hPE'_ops.2.1.symm)⟩)
  let φ_PE' : IsLocalRing.ResidueField V_PE' →+* PB' :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V_PE') gV hgV_ker
  let φ' : IsLocalRing.ResidueField V' →+* PA' :=
    eBA.toRingHom.comp (φ_PE'.comp (IsLocalRing.ResidueField.mapEquiv eV'.symm).toRingHom)
  have hSurj : Function.Surjective φ → Function.Surjective φ' := fun hφ_surj ↦ by
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ TFRel1.predB (&(0 : Fin 1)) ⟹
      ∃' (Relations.boundedFormula₁ TFRel1.predV (&(1 : Fin 2)) ⊓
        (Term.func TFFun1.resMap ![&(1 : Fin 2)] =' &(0 : Fin 2)))))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, Term.realize_func] at hiff
    intro y; let b : PB' := eBA.symm y
    obtain ⟨x, hxV, hfx⟩ := (hiff.mp (by
      rintro _ ⟨b₀, rfl⟩; obtain ⟨r, hr⟩ := hφ_surj b₀
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      refine ⟨Sum.inl ((a : E) : A), ⟨a, rfl⟩, ?_⟩
      rw [funMap_eq_vec1]
      change Structure.funMap (L := twoFieldLang) TFFun1.resMap ![Sum.inl ((a : E) : A)] =
        Sum.inr b₀
      rw [twoField_resMap_inl, hr])) b.1 b.2
    rw [funMap_eq_vec1] at hfx
    let a : V_PE' := ⟨⟨x, hVsubE x hxV⟩, (hmemV ⟨x, hVsubE x hxV⟩).mpr hxV⟩
    refine ⟨IsLocalRing.ResidueField.mapEquiv eV' (IsLocalRing.residue V_PE' a), ?_⟩
    dsimp only [φ']; rw [RingHom.comp_apply, RingHom.comp_apply]
    change eBA (φ_PE' ((IsLocalRing.ResidueField.mapEquiv eV'.symm)
      ((IsLocalRing.ResidueField.mapEquiv eV') (IsLocalRing.residue V_PE' a)))) = y
    rw [← RingEquiv.trans_apply, ← IsLocalRing.ResidueField.mapEquiv_trans]
    simp only [RingEquiv.self_trans_symm, IsLocalRing.ResidueField.mapEquiv_refl,
      RingEquiv.refl_apply]
    change eBA (gV a) = y; rw [show gV a = b from Subtype.ext hfx, eBA.apply_symm_apply]
  exact ⟨PA', inferInstance, E', V', φ', hElemA.trans hAF, hV'_ne, hE_top, hHens, hSurj⟩

/-- **Special-Model Transfer for `Field.HasEmbeddedResidue`**: if `k₁ ≡ F ≡ k₂`, `V ≠ ⊤` is a
valuation subring of `k₁`, and `ResidueField V` embeds into `k₂`, then `F` has embedded residue. -/
theorem hasEmbeddedResidue_of_ringElemEquiv_of_residueField_hom
    {F k₁ k₂ : Type u} [_root_.Field F] [_root_.Field k₁] [_root_.Field k₂]
    (hk₁ : RingElemEquiv k₁ F) (hk₂ : RingElemEquiv k₂ F)
    (V : ValuationSubring k₁) (hV : V ≠ ⊤)
    (φ : IsLocalRing.ResidueField V →+* k₂) :
    PaperLib.Field.HasEmbeddedResidue F := by
  let eTop : k₁ ≃+* (⊤ : Subfield k₁) :=
    { toFun := fun x ↦ ⟨x, Subfield.mem_top x⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  obtain ⟨K', _, E', V', φ', hElem, hV'_ne, hE'_top, _, _⟩ := special_transfer_twoField hk₁ hk₂ ⊤
    (V.comap eTop.symm.toRingHom) (comapVal_ne_top V eTop hV)
    (φ.comp (IsLocalRing.ResidueField.mapEquiv (comapValRingEquiv V eTop).symm).toRingHom)
  let eE' : E' ≃+* K' :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hE'_top rfl ▸ Subfield.mem_top x⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨K', inferInstance, V'.comap eE'.symm.toRingHom, hElem.symm, comapVal_ne_top V' eE' hV'_ne,
    ⟨φ'.comp (IsLocalRing.ResidueField.mapEquiv (comapValRingEquiv V' eE').symm).toRingHom⟩⟩

/-- **Special-Model Transfer for `Field.IsZLarge`**: if `k₁ ≡ F ≡ k₂`, `E ≤ k₂` is a subfield,
`V ≠ ⊤` is a henselian valuation subring of `E`, and `ResidueField V ≃+* k₁`, then `F` is
$\mathbb{Z}$-large. -/
theorem isZLarge_of_ringElemEquiv_of_henselian_residueField_equiv
    {F k₁ k₂ : Type u} [_root_.Field F] [_root_.Field k₁] [_root_.Field k₂]
    (hk₁ : RingElemEquiv k₁ F) (hk₂ : RingElemEquiv k₂ F)
    (E : Subfield k₂) (V : ValuationSubring E) (hV : V ≠ ⊤) [HenselianLocalRing V]
    (e : IsLocalRing.ResidueField V ≃+* k₁) :
    PaperLib.Field.IsZLarge F := by
  obtain ⟨K', _, E', V', φ', hElem, hV'_ne, _, hHens, hSurj⟩ :=
    special_transfer_twoField hk₂ hk₁ E V hV e.toRingHom
  exact ⟨K', inferInstance, E', V', hElem.symm, hV'_ne, hHens inferInstance,
    ⟨RingEquiv.ofBijective φ' ⟨φ'.injective, hSurj e.surjective⟩⟩⟩

/-! ### 3. Residue-Field Theory Encoding and Unconditional Anscombe–Fehm Definability -/

private def translateResidueFormula :
    ∀ {n : ℕ}, Language.ring.BoundedFormula Empty n → Language.valuedRing.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => isValMaximal (t₁ + -t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => (translateResidueFormula φ₁) ⟹ (translateResidueFormula φ₂)
  | n, .all φ => ∀' (valPred (ringTerm (&(Fin.last n) : Language.ring.Term (Empty ⊕ Fin (n + 1)))) ⟹
      translateResidueFormula φ)

private lemma realize_term_ringHom {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {α : Type*} (t : Language.ring.Term α) (v : α → R) :
    @Term.realize _ S (FirstOrder.Ring.compatibleRingOfRing S).toStructure _ (f ∘ v) t =
      f (@Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ v t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R; let _ := FirstOrder.Ring.compatibleRingOfRing S
  open FirstOrder.Ring.CompatibleRing in
  induction t with
  | var _ => rfl
  | func g ts ih =>
    rw [Term.realize_func, Term.realize_func]
    cases g with
    | add => simpa [funMap_add, map_add] using congrArg₂ (· + ·) (ih 0) (ih 1)
    | mul => simpa [funMap_mul, map_mul] using congrArg₂ (· * ·) (ih 0) (ih 1)
    | neg => simpa [funMap_neg, map_neg] using congrArg Neg.neg (ih 0)
    | zero => simp [funMap_zero]
    | one => simp [funMap_one]

private lemma realize_translateResidueFormula {K : Type*} [_root_.Field K]
    (A : ValuationSubring K) :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → A),
      @BoundedFormula.Realize _ K (valStructure A) _ _ (translateResidueFormula φ)
          Empty.elim (fun i ↦ (xs i : K)) ↔
        @BoundedFormula.Realize _ (IsLocalRing.ResidueField A)
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ _ φ
          Empty.elim (fun i ↦ IsLocalRing.residue A (xs i))
  | _, .falsum, _ => Iff.rfl
  | n, .equal t₁ t₂, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := FirstOrder.Ring.compatibleRingOfRing A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    let _ := valStructure A
    simp only [translateResidueFormula, realize_isValMaximal]
    have hsub1 : Sum.elim Empty.elim (fun i : Fin n ↦ (xs i : K)) =
        A.subtype ∘ Sum.elim Empty.elim xs := by
      ext z; cases z with | inl e => exact Empty.elim e | inr i => rfl
    have hres1 : Sum.elim Empty.elim (fun i : Fin n ↦ IsLocalRing.residue A (xs i)) =
        IsLocalRing.residue A ∘ Sum.elim Empty.elim xs := by
      ext z; cases z with | inl e => exact Empty.elim e | inr i => rfl
    set a₁ : A := @Term.realize _ A (FirstOrder.Ring.compatibleRingOfRing A).toStructure _
      (Sum.elim Empty.elim xs) t₁
    set a₂ : A := @Term.realize _ A (FirstOrder.Ring.compatibleRingOfRing A).toStructure _
      (Sum.elim Empty.elim xs) t₂
    have hK : @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim Empty.elim (fun i ↦ (xs i : K))) (t₁ + -t₂) = ((a₁ - a₂ : A) : K) := by
      rw [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, hsub1,
        realize_term_ringHom A.subtype t₁, realize_term_ringHom A.subtype t₂]
      exact (sub_eq_add_neg _ _).symm
    dsimp only [BoundedFormula.Realize]
    rw [hK, hres1, realize_term_ringHom (IsLocalRing.residue A) t₁,
      realize_term_ringHom (IsLocalRing.residue A) t₂,
      ← mem_maximalIdeal_iff_not_exists_inv A (a₁ - a₂), ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
  | _, .rel r _, _ => Empty.elim r
  | _, .imp φ₁ φ₂, xs => by
    let _ := valStructure A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    simp only [translateResidueFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_translateResidueFormula A φ₁ xs)
      (realize_translateResidueFormula A φ₂ xs)
  | n, .all φ, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := valStructure A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    simp only [translateResidueFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_valPred]
    have hlast : ∀ b : K, @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim Empty.elim (Fin.snoc (fun i ↦ (xs i : K)) b)) (&(Fin.last n)) = b :=
      fun _ ↦ by simp
    have hsnoc : ∀ a : A, Fin.snoc (fun i ↦ (xs i : K)) (a : K) =
        fun i ↦ ((Fin.snoc (α := fun _ ↦ A) xs a i : A) : K) :=
      fun a ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
    have hsnocR : ∀ a : A,
        Fin.snoc (fun i ↦ IsLocalRing.residue A (xs i)) (IsLocalRing.residue A a) =
          fun i ↦ IsLocalRing.residue A (Fin.snoc (α := fun _ ↦ A) xs a i) :=
      fun a ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
    exact ⟨fun h r ↦ by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
        rw [hsnocR, ← realize_translateResidueFormula A φ (Fin.snoc xs a), ← hsnoc]
        exact h a.1 (by rw [hlast]; exact a.2),
      fun h a haA ↦ by
        rw [hlast] at haA
        rw [hsnoc ⟨a, haA⟩, realize_translateResidueFormula A φ (Fin.snoc xs ⟨a, haA⟩), ← hsnocR]
        exact h (IsLocalRing.residue A ⟨a, haA⟩)⟩

private lemma realize_translateResidueSentence {K : Type*} [_root_.Field K]
    (A : ValuationSubring K) (σ : Language.ring.Sentence) :
    @Sentence.Realize Language.valuedRing K (valStructure A) (translateResidueFormula σ) ↔
      @Sentence.Realize Language.ring (IsLocalRing.ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ := by
  let _ := valStructure A
  let _ := (FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)).toStructure
  simp only [Sentence.Realize, Formula.Realize]
  exact (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))).trans
    ((realize_translateResidueFormula A σ default).trans
      (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

private def henselianResidueTheory (F : Type u) [_root_.Field F] : Language.valuedRing.Theory :=
  Theory.henselianValuedField ∪ { translateResidueFormula σ | (σ : Language.ring.Sentence)
    (_ : @Sentence.Realize Language.ring F (FirstOrder.Ring.compatibleRingOfRing F).toStructure σ) }

private lemma model_henselianResidueTheory_iff {F : Type u} {L : Type*}
    [_root_.Field F] [_root_.Field L] (B : ValuationSubring L) :
    @Theory.Model Language.valuedRing L (valStructure B) (henselianResidueTheory F) ↔
      HenselianLocalRing B ∧ RingElemEquiv (IsLocalRing.ResidueField B) F := by
  let _ := valStructure B; let _ := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
  let _ := (FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField B)).toStructure
  constructor
  · intro hM
    refine ⟨(model_henselianValuedField_iff B).mp ⟨fun σ hσ ↦
        hM.realize_of_mem σ (Set.mem_union_left _ hσ)⟩, ?_⟩
    rw [ringElemEquiv_iff]; intro σ
    have himp : ∀ τ : Language.ring.Sentence, F ⊨ τ → IsLocalRing.ResidueField B ⊨ τ :=
      fun τ hτ ↦ (realize_translateResidueSentence B τ).mp
        (hM.realize_of_mem _ (Set.mem_union_right _ ⟨τ, hτ, rfl⟩))
    refine ⟨fun hB ↦ ?_, himp σ⟩; by_contra hF
    have hnotB := himp (∼σ) (by rw [Sentence.Realize, Formula.realize_not]; exact hF)
    rw [Sentence.Realize, Formula.realize_not] at hnotB; exact hnotB hB
  · rintro ⟨hH, hRes⟩; refine ⟨fun σ hσ ↦ ?_⟩
    rcases hσ with hσ | ⟨τ, hτ, rfl⟩
    · exact ((model_henselianValuedField_iff B).mpr hH).realize_of_mem σ hσ
    · exact (realize_translateResidueSentence B τ).mpr (((ringElemEquiv_iff.mp hRes) τ).mpr hτ)

private def comapValHom {K L : Type*} [_root_.Field K] [_root_.Field L]
    (B : ValuationSubring L) (f : K →+* L) : B.comap f →+* B where
  toFun w := ⟨f w.1, w.2⟩
  map_one' := Subtype.ext (map_one f); map_mul' _ _ := Subtype.ext (map_mul f _ _)
  map_zero' := Subtype.ext (map_zero f); map_add' _ _ := Subtype.ext (map_add f _ _)

private lemma isLocalHom_comapValHom {K L : Type*} [_root_.Field K] [_root_.Field L]
    (B : ValuationSubring L) (f : K →+* L) : IsLocalHom (comapValHom B f) := by
  refine ⟨fun w hw ↦ ?_⟩; obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hw
  have hw0 : (w : K) ≠ 0 := fun h0 ↦ by
    have : f (w : K) * (u : L) = 0 := by simp [h0]
    exact zero_ne_one (this.symm.trans (congrArg Subtype.val hu))
  have hinv : (w : K)⁻¹ ∈ B.comap f := by
    change f (w : K)⁻¹ ∈ B
    have hmul : f (w : K) * (u : L) = 1 := congrArg Subtype.val hu
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hmul]; exact u.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨(w : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hw0)⟩

private def eqValRingEquiv {K : Type*} [_root_.Field K] {A B : ValuationSubring K} (h : A = B) :
    A ≃+* B :=
  { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Core dichotomy for a field homomorphism `f : L₁ →+* L₂` between henselian valued fields:
either `B₁` and `B₂.comap f` are comparable, or `ResidueField B₂` contains a separably closed
subfield. -/
private lemma comparable_or_exists_isSepClosed_subfield
    {L₁ L₂ : Type u} [_root_.Field L₁] [_root_.Field L₂]
    (B₁ : ValuationSubring L₁) (B₂ : ValuationSubring L₂)
    [HenselianLocalRing B₁] [HenselianLocalRing B₂] (f : L₁ →+* L₂) :
    (B₁ ≤ B₂.comap f ∨ B₂.comap f ≤ B₁) ∨
      ∃ S : Subfield (IsLocalRing.ResidueField B₂), IsSepClosed S := by
  let K₀ : Subfield L₂ := f.fieldRange
  let e₀ : L₁ ≃+* K₀ := RingEquiv.ofBijective f.rangeRestrictField
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let E : Subfield L₂ := { (integralClosure K₀ L₂).toSubring with inv_mem' := fun {x} hx ↦ hx.inv }
  let _ : Algebra K₀ E :=
    RingHom.toAlgebra (Subfield.inclusion fun _ hy ↦ isIntegral_algebraMap (x := (⟨_, hy⟩ : K₀)))
  have _ : IsScalarTower K₀ E L₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral K₀ E := ⟨fun a ↦ by
    obtain ⟨q, hq_mon, hq_root⟩ := a.2
    exact ⟨q, hq_mon, E.subtype_injective (by rw [map_zero, Polynomial.hom_eval₂]; exact hq_root)⟩⟩
  have _ : Algebra.IsAlgebraic K₀ E := ⟨fun a ↦ (Algebra.IsIntegral.isIntegral a).isAlgebraic⟩
  let B₂' : ValuationSubring E := B₂.comap E.subtype
  have _ : HenselianLocalRing B₂' :=
    ValuationSubring.henselianLocalRing_comap_of_relAlgClosed B₂ E fun x hx ↦ isIntegral_trans x hx
  let B₁₀ : ValuationSubring K₀ := B₁.comap e₀.symm.toRingHom
  have _ : HenselianLocalRing B₁₀ := henselian_of_ringEquiv (comapValRingEquiv B₁ e₀)
  let B₁' : ValuationSubring E := B₁₀.algebraicExtension E
  have _ : HenselianLocalRing B₁' := ValuationSubring.henselianLocalRing_algebraicExtension B₁₀
  let g : L₁ →+* E := (algebraMap K₀ E).comp e₀.toRingHom
  have hB₁'_comap : B₁'.comap g = B₁ := by
    ext x
    have hmem : algebraMap K₀ E (e₀ x) ∈ B₁' ↔ e₀ x ∈ B₁'.comap (algebraMap K₀ E) := Iff.rfl
    change algebraMap K₀ E (e₀ x) ∈ B₁' ↔ x ∈ B₁
    rw [hmem, ValuationSubring.comap_algebraicExtension B₁₀]
    change e₀.symm (e₀ x) ∈ B₁ ↔ x ∈ B₁; rw [e₀.symm_apply_apply]
  have hB₂'_comap : B₂'.comap g = B₂.comap f := by ext x; rfl
  by_cases hsep : IsSepClosed (IsLocalRing.ResidueField B₂')
  · right
    have _ : IsLocalHom (comapValHom B₂ E.subtype) := isLocalHom_comapValHom B₂ E.subtype
    let ι := IsLocalRing.ResidueField.map (comapValHom B₂ E.subtype)
    let S : Subfield (IsLocalRing.ResidueField B₂) := ι.fieldRange
    let eS : IsLocalRing.ResidueField B₂' ≃+* S := RingEquiv.ofBijective ι.rangeRestrictField
      ⟨fun _ _ h ↦ ι.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact ⟨S, (RingElemEquiv.of_ringEquiv eS).isSepClosed_iff.mp hsep⟩
  · left
    have hcomp :=
      ValuationSubring.comparable_of_henselian_of_not_isSepClosed_residueField B₂' B₁' hsep
    rcases hcomp with hle | hle
    · right; rw [← hB₂'_comap, ← hB₁'_comap]; exact fun x hx ↦ hle hx
    · left; rw [← hB₂'_comap, ← hB₁'_comap]; exact fun x hx ↦ hle hx

/-- **Unconditional Anscombe–Fehm Uniform Existential $\emptyset$-Definability (`(2^∃) ⇒ (1^∃)`)**:
if a field `F` does not have embedded residue, there exists a parameter-free existential
$\mathcal{L}_{\mathrm{ring}}$-formula `ψ : Language.ring.Formula (Fin 1)` that uniformly defines
the valuation subring `B` in every henselian valued field `(L, B)` whose residue field is
$\mathcal{L}_{\mathrm{ring}}$-elementarily equivalent to `F`. -/
theorem exists_existentialFormula_of_not_hasEmbeddedResidue_unconditional
    {F : Type u} [_root_.Field F] (hF : ¬ PaperLib.Field.HasEmbeddedResidue F) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsExistential phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (IsLocalRing.ResidueField B) F →
          ∀ x : L, x ∈ B ↔
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] := by
  obtain ⟨psi, hpsi⟩ := exists_existentialFormula_of_preserved_under_embeddings.{u, v}
    (henselianResidueTheory F)
    (Theory.valuedField_subset_henselianValuedField.trans Set.subset_union_left)
    (fun {L₁ L₂} _ _ B₁ B₂ h₁ h₂ f ↦ by
      obtain ⟨hH₁, hRes₁⟩ := (model_henselianResidueTheory_iff B₁).mp h₁
      obtain ⟨hH₂, hRes₂⟩ := (model_henselianResidueTheory_iff B₂).mp h₂
      by_contra hnotle
      rcases comparable_or_exists_isSepClosed_subfield B₁ B₂ f with (hle | hge) | ⟨S, hsep⟩
      · exact hnotle hle
      · let C : ValuationSubring L₁ := B₂.comap f
        let V : ValuationSubring (IsLocalRing.ResidueField B₁) := B₁.mapResidue C hge
        have hCV : B₁.comapResidue V = C := B₁.comapResidue_mapResidue C hge
        have hV_ne : V ≠ ⊤ := fun htop ↦ hnotle <|
          (hCV.symm.trans (by rw [htop, B₁.comapResidue_top])).symm.le
        have _ : IsLocalHom (comapValHom B₂ f) := isLocalHom_comapValHom B₂ f
        let φ : IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField B₂ :=
          (IsLocalRing.ResidueField.map (comapValHom B₂ f)).comp
            ((IsLocalRing.ResidueField.mapEquiv (eqValRingEquiv hCV)).toRingHom.comp
              (B₁.residueFieldComapResidueEquiv V).symm.toRingHom)
        exact hF (hasEmbeddedResidue_of_ringElemEquiv_of_residueField_hom hRes₁ hRes₂ V hV_ne φ)
      · exact hF ((hasEmbeddedResidue_of_separablyClosed_subfield S).of_ringElemEquiv hRes₂))
  exact ⟨psi, fun B hB hRes x ↦ hpsi B ((model_henselianResidueTheory_iff B).mpr ⟨hB, hRes⟩) x⟩

/-- **Unconditional Anscombe–Fehm Uniform Universal $\emptyset$-Definability (`(2^∀) ⇒ (1^∀)`)**:
if a field `F` is not $\mathbb{Z}$-large, there exists a parameter-free universal
$\mathcal{L}_{\mathrm{ring}}$-formula `ψ : Language.ring.Formula (Fin 1)` that uniformly defines
the valuation subring `B` in every henselian valued field `(L, B)` whose residue field is
$\mathcal{L}_{\mathrm{ring}}$-elementarily equivalent to `F`. -/
theorem exists_universalFormula_of_not_isZLarge_unconditional
    {F : Type u} [_root_.Field F] (hF : ¬ PaperLib.Field.IsZLarge F) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsUniversal phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (IsLocalRing.ResidueField B) F →
          ∀ x : L, x ∈ B ↔
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] := by
  obtain ⟨psi, hpsi⟩ := exists_universalFormula_of_reflected_under_embeddings.{u, v}
    (henselianResidueTheory F)
    (Theory.valuedField_subset_henselianValuedField.trans Set.subset_union_left)
    (fun {L₁ L₂} _ _ B₁ B₂ h₁ h₂ f ↦ by
      obtain ⟨hH₁, hRes₁⟩ := (model_henselianResidueTheory_iff B₁).mp h₁
      obtain ⟨hH₂, hRes₂⟩ := (model_henselianResidueTheory_iff B₂).mp h₂
      by_contra hnotge
      rcases comparable_or_exists_isSepClosed_subfield B₁ B₂ f with (hle | hge) | ⟨S, hsep⟩
      · let C : ValuationSubring L₁ := B₂.comap f
        let V : ValuationSubring (IsLocalRing.ResidueField C) := C.mapResidue B₁ hle
        have hCV : C.comapResidue V = B₁ := C.comapResidue_mapResidue B₁ hle
        have hV_ne : V ≠ ⊤ := fun htop ↦ hnotge <|
          (hCV.symm.trans (by rw [htop, C.comapResidue_top])).symm.le
        have _ : HenselianLocalRing (C.comapResidue V) := hCV ▸ hH₁
        have _ : HenselianLocalRing V :=
          ((ValuationSubring.henselianLocalRing_comapResidue_iff C V).mp inferInstance).2
        have _ : IsLocalHom (comapValHom B₂ f) := isLocalHom_comapValHom B₂ f
        let ι := IsLocalRing.ResidueField.map (comapValHom B₂ f)
        let E_res : Subfield (IsLocalRing.ResidueField B₂) := ι.fieldRange
        let eE : IsLocalRing.ResidueField C ≃+* E_res := RingEquiv.ofBijective ι.rangeRestrictField
          ⟨fun _ _ h ↦ ι.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
        let V_E : ValuationSubring E_res := V.comap eE.symm.toRingHom
        let eV : V ≃+* V_E := comapValRingEquiv V eE
        have _ : HenselianLocalRing V_E := henselian_of_ringEquiv eV
        let eRes : IsLocalRing.ResidueField V_E ≃+* IsLocalRing.ResidueField B₁ :=
          ((IsLocalRing.ResidueField.mapEquiv eV.symm).trans
            (C.residueFieldComapResidueEquiv V).symm).trans
            (IsLocalRing.ResidueField.mapEquiv (eqValRingEquiv hCV))
        exact hF (isZLarge_of_ringElemEquiv_of_henselian_residueField_equiv hRes₁ hRes₂
          E_res V_E (comapVal_ne_top V eE hV_ne) eRes)
      · exact hnotge hge
      · exact hF ((isZLarge_of_separablyClosed_subfield S).of_ringElemEquiv hRes₂))
  exact ⟨psi, fun B hB hRes x ↦ hpsi B ((model_henselianResidueTheory_iff B).mpr ⟨hB, hRes⟩) x⟩

/-! ### 4. Concrete Witnesses for Residue Field $\mathbb{F}_2$ -/

private lemma not_hasEmbeddedResidue_of_finite {F : Type u} [_root_.Field F] [Finite F] :
    ¬ PaperLib.Field.HasEmbeddedResidue F := fun ⟨K', _, V, hFK', hne, _⟩ ↦
  let _ : Finite K' := hFK'.finite_iff.mp ‹Finite F›
  not_finite_iff_infinite.mpr (infinite_of_ne_top_valuationSubring V hne) inferInstance

private lemma not_isZLarge_of_finite' {F : Type u} [_root_.Field F] [Finite F] :
    ¬ PaperLib.Field.IsZLarge F := fun ⟨K', _, E, V, hFK', hne, _, _⟩ ↦
  let _ : Finite K' := hFK'.finite_iff.mp ‹Finite F›
  let _ : Finite E := Subtype.finite
  not_finite_iff_infinite.mpr (infinite_of_ne_top_valuationSubring V hne) inferInstance

/-- Concrete witness: there exists a parameter-free existential
$\mathcal{L}_{\mathrm{ring}}$-formula uniformly defining `B` in every henselian valued field
`(L, B)` with residue field elementarily equivalent to $\mathbb{F}_2$. -/
theorem exists_existentialFormula_henselian_residue_zmod_two :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsExistential phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (IsLocalRing.ResidueField B) (ZMod 2) → ∀ x : L, x ∈ B ↔
          @Language.Formula.Realize Language.ring L
            (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] :=
  exists_existentialFormula_of_not_hasEmbeddedResidue_unconditional.{0, v}
    (not_hasEmbeddedResidue_of_finite (F := ZMod 2))

/-- Concrete witness: there exists a parameter-free universal
$\mathcal{L}_{\mathrm{ring}}$-formula uniformly defining `B` in every henselian valued field
`(L, B)` with residue field elementarily equivalent to $\mathbb{F}_2$. -/
theorem exists_universalFormula_henselian_residue_zmod_two :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsUniversal phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (IsLocalRing.ResidueField B) (ZMod 2) → ∀ x : L, x ∈ B ↔
          @Language.Formula.Realize Language.ring L
            (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] :=
  exists_universalFormula_of_not_isZLarge_unconditional.{0, v}
    (not_isZLarge_of_finite' (F := ZMod 2))

end PaperLib.Field
