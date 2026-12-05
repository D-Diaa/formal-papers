module

public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower

import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import PaperLib.ModelTheory.Saturation.SpecialModel
import PaperLib.ModelTheory.Saturation.SpecialMorphism

/-!
# Special-Model Residue Amalgamation for Embedded Residues

This module proves an unconditional (standard Lean axioms) special-model amalgamation theorem for
valued fields whose residue field has an embedded residue (`PaperLib.Field.HasEmbeddedResidue`): if
`(K, A)` is a valued field and `ResidueField A` has an embedded residue (meaning some field
`F' ≡ ResidueField A` admits a nontrivial valuation ring `V ≠ ⊤` with an embedding
`ResidueField V →+* F'`), then there exist a valued field `(K₁, A₁)` elementarily equivalent to
`(K, A)` in `Language.valuedRing` and a nontrivial valuation subring `V₁ ≠ ⊤` of
`ResidueField A₁` whose residue field embeds into `ResidueField A₁`.

This is the model-theoretic amalgamation step used to reduce the Anscombe–Fehm existential
obstruction (`(0^∃) ⇒ (2^∃)`) to the Anscombe–Fehm existential Ax–Kochen/Ershov theorem
(S. Anscombe and A. Fehm, *Characterizing diophantine henselian valuation rings and valuation
ideals*, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Section 5).

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.ValuationSubring.exists_valElemEquiv_of_hasEmbeddedResidue`: special-model amalgamation
  producing `(K₁, A₁) ≡ (K, A)` together with a nontrivial valuation `V₁ ≠ ⊤` on `ResidueField A₁`
  and a ring embedding `ResidueField V₁ →+* ResidueField A₁`.

## References

- S. Anscombe and A. Fehm, *Characterizing diophantine henselian valuation rings and valuation
  ideals*, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Section 5.
  DOI: `10.1112/plms.12042`.
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics **73**, North-Holland, Amsterdam, 1990, Chapter 5 (Special models).
-/

public section

noncomputable section

universe u

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.ValuedField IsLocalRing

namespace PaperLib.ValuationSubring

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
    simp_rw [hcomp, realize_onTerm_rel ι P hFun]
    exact hRel₀ s _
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
  rwa [show (fun i : Fin 0 ↦ ((default : Fin 0 → P) i : M)) = default from
    Subsingleton.elim _ _] at h

private lemma realize_relativizePred_sentence {L₀ L : Language} (ι : L₀ →ᴸ L) (r : L.Relations 1)
    {M : Type*} [L.Structure M] (P : Set M) [L₀.Structure P]
    (hRel : ∀ x : M, Structure.RelMap r ![x] ↔ x ∈ P)
    (hFun : ∀ {m : ℕ} (f : L₀.Functions m) (xs : Fin m → P),
      Structure.funMap (ι.onFunction f) (fun i ↦ (xs i : M)) = ((Structure.funMap f xs : P) : M))
    (hRel₀ : ∀ {m : ℕ} (s : L₀.Relations m) (xs : Fin m → P),
      Structure.RelMap (ι.onRelation s) (fun i ↦ (xs i : M)) ↔ Structure.RelMap s xs)
    (σ : L₀.Sentence) : M ⊨ relativizePred ι r σ ↔ P ⊨ σ := by
  have h := realize_relativizePred_formula ι r P hRel hFun hRel₀ σ default
  rwa [show (fun a : Empty ↦ ((default : Empty → P) a : M)) = default from
    Subsingleton.elim _ _] at h

private lemma card_pred_eq_of_isSpecial {L : Language.{0, 0}} {M : Type u} [L.Structure M]
    (hspec : L.IsSpecial M) (r : L.Relations 1)
    (hinf : ({x : M | Structure.RelMap r ![x]} : Set M).Infinite) :
    #({x : M | Structure.RelMap r ![x]} : Set M) = #M := by
  let P : Set M := {x : M | Structure.RelMap r ![x]}
  refine le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨_, B, _, _, hsat⟩ := hspec
  let lam : {c : Cardinal.{u} // c < #M} := ⟨#P, hlt⟩
  let Blam := B lam
  let X : Set Blam := {x : Blam | Structure.RelMap r ![x]}
  have hX_def : (∅ : Set Blam).Definable₁ L X :=
    ⟨Relations.boundedFormula (Sum.inl r) ![Term.var (Sum.inl (0 : Fin 1))], by
      ext x
      refine iff_of_eq (congrArg (Structure.RelMap r) ?_)
      ext i; fin_cases i; rfl⟩
  have hX_inf : X.Infinite := fun hfin ↦ by
    obtain ⟨n, hn⟩ := Set.Finite.exists_finset_coe hfin
    let φn : L.Sentence := Formula.iExs (Fin (n.card + 1)) (Formula.relabel Sum.inr
      (Formula.iInf (fun i : Fin (n.card + 1) ↦
        Relations.boundedFormula r ![Term.var (Sum.inl i)]) ⊓
      Formula.iInf (fun p : {p : Fin (n.card + 1) × Fin (n.card + 1) // p.1 ≠ p.2} ↦
        ∼(Term.equal (Term.var p.1.1) (Term.var p.1.2)))))
    have hM_φn : M ⊨ φn := by
      obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (n.card + 1)
      let es : Fin (n.card + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
      rw [Sentence.Realize, Formula.realize_iExs]
      refine ⟨fun i ↦ (es i).1, ?_⟩
      rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf]
      exact ⟨Formula.realize_iInf.mpr fun i ↦ by
          have hv : (fun _ : Fin 1 ↦ (es i).1) = ![(es i).1] := by ext j; fin_cases j; rfl
          simpa [Formula.Realize, BoundedFormula.realize_rel₁, hv] using hs_sub (es i).2,
        Formula.realize_iInf.mpr fun ⟨⟨i, j⟩, hij⟩ ↦ by
          rw [Formula.realize_not, Formula.realize_equal]
          exact fun heq ↦ hij (es.injective (Subtype.ext heq))⟩
    have hB_φn : Blam ⊨ φn := (Blam.subtype.map_sentence φn).mpr hM_φn
    rw [Sentence.Realize, Formula.realize_iExs] at hB_φn
    obtain ⟨f, hf⟩ := hB_φn
    rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf] at hf
    have hf_mem : ∀ i, f i ∈ n := fun i ↦ Finset.mem_coe.mp (hn ▸ (by
      have hv : (fun _ : Fin 1 ↦ f i) = ![f i] := by ext j; fin_cases j; rfl
      simpa [X, Formula.Realize, BoundedFormula.realize_rel₁, hv] using
        (Formula.realize_iInf.mp hf.1) i))
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hne' := (Formula.realize_iInf.mp hf.2) ⟨⟨i, j⟩, hne⟩
      rw [Formula.realize_not, Formula.realize_equal] at hne'
      exact hne' hij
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
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : L₀.Structure Q :=
    { funMap := fun {m} f ys ↦ eQ (Structure.funMap f (fun i ↦ eQ.symm (ys i)))
      RelMap := fun {m} s ys ↦ Structure.RelMap s (fun i ↦ eQ.symm (ys i)) }
  let eqvQ : S ≃[L₀] Q :=
    { toEquiv := eQ
      map_fun' := fun f ys ↦ by
        change eQ (Structure.funMap f ys) =
          eQ (Structure.funMap f (fun i ↦ eQ.symm (eQ (ys i))))
        simp
      map_rel' := fun s ys ↦ by
        change Structure.RelMap s (fun i ↦ eQ.symm (eQ (ys i))) ↔ Structure.RelMap s ys
        simp }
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
        rw [← hFun f xs]
        exact (B ⟨lam.1, hcard ▸ lam.2⟩).toSubstructure.fun_mem (ι.onFunction f) _ hxs }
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
    fun a ↦ by
      obtain ⟨lam', hmem⟩ := hunion (a : M)
      exact ⟨⟨lam'.1, hcard.symm ▸ lam'.2⟩, hmem⟩,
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
      rw [Formula.realize_inf] at hreal ⊢
      exact ⟨h1 x hx hreal.1, h2 x hx hreal.2⟩)
    (by
      rintro ψ ⟨φ, hφ, himp⟩
      obtain ⟨y, hy⟩ := h_sat φ hφ
      exact ⟨⟨((y : P) : M), y.2⟩, himp ⟨((y : P) : M), y.2⟩ (y : P).2 hy⟩)
  have hRel_B : ∀ x : Bm, Structure.RelMap r ![x] ↔ (x : M) ∈ P := fun x ↦ by
    have hsub := Bm.subtype.map_rel r ![x]
    rw [show Bm.subtype ∘ ![x] = ![(x : M)] by ext i; fin_cases i; rfl] at hsub
    exact hsub.symm.trans (hRel x.1)
  have hc_mem : (c : M) ∈ P := by
    let ψr : L.Formula (I ⊕ Unit) := Relations.boundedFormula₁ r (Term.var (Sum.inl (Sum.inr ())))
    have hc_r := hc ψr ⟨⊤, h_top, fun x hx _ ↦ by
      rw [Formula.Realize, BoundedFormula.realize_rel₁]
      simpa [Term.realize] using (hRel_B x).mpr hx⟩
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

/-! ### 2. Three-Sort Residue Amalgamation Language -/

private inductive RAFun0 | zeroK | oneK | zeroR | oneR | zeroF | oneF deriving DecidableEq

private inductive RAFun1 | neg | resMapA | embMapV deriving DecidableEq

private inductive RAFun2 | add | mul deriving DecidableEq

private inductive RARel1 | predK | predA | predR | predF | predV deriving DecidableEq

private abbrev resAmalgLang : Language.{0, 0} where
  Functions | 0 => RAFun0 | 1 => RAFun1 | 2 => RAFun2 | _ + 3 => Empty
  Relations | 1 => RARel1 | 0 | _ + 2 => Empty

private def raRingLHom (z o : RAFun0) : Language.ring →ᴸ resAmalgLang where
  onFunction
    | 2, .add => RAFun2.add
    | 2, .mul => RAFun2.mul
    | 1, .neg => RAFun1.neg
    | 0, .zero => z
    | 0, .one => o
  onRelation _ r := Empty.elim r

private def raValLHom (z o : RAFun0) (rVal : RARel1) :
    Language.valuedRing →ᴸ resAmalgLang where
  onFunction
    | _, Sum.inl f => (raRingLHom z o).onFunction f
    | _, Sum.inr e => Empty.elim e
  onRelation {n} r := match r with
    | Sum.inl e => Empty.elim e
    | Sum.inr u => match n, u with
      | 1, () => rVal
      | 0, e | _ + 2, e => Empty.elim e

private lemma card_resAmalgLang_le_aleph0 :
    Cardinal.lift.{u} resAmalgLang.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{u} := by
  rw [Cardinal.lift_id'.{0, u}]
  refine Cardinal.lift_le.{u}.mpr ?_
  have _ : Countable (Σ n, resAmalgLang.Functions n) := by
    refine Function.Injective.countable (f := fun p : Σ n, resAmalgLang.Functions n ↦
      match p.1, p.2 with
      | 0, .zeroK => (0 : Fin 11) | 0, .oneK => 1 | 0, .zeroR => 2 | 0, .oneR => 3
      | 0, .zeroF => 4 | 0, .oneF => 5 | 1, .neg => 6 | 1, .resMapA => 7 | 1, .embMapV => 8
      | 2, .add => 9 | 2, .mul => 10 | _ + 3, e => Empty.elim e) ?_
    rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    match n₁, f₁, n₂, f₂ with
    | 0, a, 0, b | 1, a, 1, b | 2, a, 2, b => cases a <;> cases b <;> first | rfl | cases h
    | 0, a, 1, b | 0, a, 2, b | 1, a, 0, b | 1, a, 2, b | 2, a, 0, b | 2, a, 1, b =>
        cases a <;> cases b <;> cases h
    | _ + 3, e, _, _ | _, _, _ + 3, e => exact Empty.elim e
  have _ : Countable (Σ n, resAmalgLang.Relations n) := by
    refine Function.Injective.countable (f := fun p : Σ n, resAmalgLang.Relations n ↦
      match p.1, p.2 with
      | 1, .predK => (0 : Fin 5) | 1, .predA => 1 | 1, .predR => 2
      | 1, .predF => 3 | 1, .predV => 4 | 0, e | _ + 2, e => Empty.elim e) ?_
    rintro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ h
    match n₁, r₁, n₂, r₂ with
    | 1, a, 1, b => cases a <;> cases b <;> first | rfl | cases h
    | 0, e, _, _ | _ + 2, e, _, _ | _, _, 0, e | _, _, _ + 2, e => exact Empty.elim e
  rw [Language.card, Language.Symbols, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_nat, Cardinal.add_le_aleph0]
  exact ⟨Cardinal.mk_le_aleph0, Cardinal.mk_le_aleph0⟩

private abbrev resAmalgStructure {K F' : Type u} [_root_.Field K] [_root_.Field F']
    (A : ValuationSubring K) (V : ValuationSubring F') (ι : ResidueField V →+* F') :
    resAmalgLang.Structure ((K ⊕ ResidueField A) ⊕ F') where
  funMap {n} f xs := by
    classical
    exact match n, f with
      | 0, .zeroK => Sum.inl (Sum.inl 0)
      | 0, .oneK => Sum.inl (Sum.inl 1)
      | 0, .zeroR => Sum.inl (Sum.inr 0)
      | 0, .oneR => Sum.inl (Sum.inr 1)
      | 0, .zeroF => Sum.inr 0
      | 0, .oneF => Sum.inr 1
      | 1, .neg => match xs 0 with
          | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (-x))
          | Sum.inl (Sum.inr r) => Sum.inl (Sum.inr (-r))
          | Sum.inr y => Sum.inr (-y)
      | 1, .resMapA => match xs 0 with
          | Sum.inl (Sum.inl x) =>
              if h : x ∈ A then Sum.inl (Sum.inr (residue A ⟨x, h⟩)) else Sum.inl (Sum.inr 0)
          | _ => Sum.inl (Sum.inr 0)
      | 1, .embMapV => match xs 0 with
          | Sum.inr y =>
              if h : y ∈ V then Sum.inr (ι (residue V ⟨y, h⟩)) else Sum.inr 0
          | _ => Sum.inr 0
      | 2, .add => match xs 0, xs 1 with
          | Sum.inl (Sum.inl x), Sum.inl (Sum.inl y) => Sum.inl (Sum.inl (x + y))
          | Sum.inl (Sum.inr x), Sum.inl (Sum.inr y) => Sum.inl (Sum.inr (x + y))
          | Sum.inr x, Sum.inr y => Sum.inr (x + y)
          | _, _ => Sum.inl (Sum.inl 0)
      | 2, .mul => match xs 0, xs 1 with
          | Sum.inl (Sum.inl x), Sum.inl (Sum.inl y) => Sum.inl (Sum.inl (x * y))
          | Sum.inl (Sum.inr x), Sum.inl (Sum.inr y) => Sum.inl (Sum.inr (x * y))
          | Sum.inr x, Sum.inr y => Sum.inr (x * y)
          | _, _ => Sum.inl (Sum.inl 0)
      | _ + 3, e => Empty.elim e
  RelMap {n} r xs := match n, r with
    | 1, .predK => ∃ x : K, xs 0 = Sum.inl (Sum.inl x)
    | 1, .predA => ∃ a : A, xs 0 = Sum.inl (Sum.inl (a : K))
    | 1, .predR => ∃ r : ResidueField A, xs 0 = Sum.inl (Sum.inr r)
    | 1, .predF => ∃ y : F', xs 0 = Sum.inr y
    | 1, .predV => ∃ v : V, xs 0 = Sum.inr (v : F')
    | 0, e | _ + 2, e => Empty.elim e

private lemma resAmalg_resMapA_mem {K F' : Type u} [_root_.Field K] [_root_.Field F']
    (A : ValuationSubring K) (V : ValuationSubring F') (ι : ResidueField V →+* F') (a : A) :
    @Structure.funMap _ ((K ⊕ ResidueField A) ⊕ F') (resAmalgStructure A V ι)
      1 RAFun1.resMapA ![Sum.inl (Sum.inl (a : K))] = Sum.inl (Sum.inr (residue A a)) := by
  classical
  change (if h : (a : K) ∈ A then Sum.inl (Sum.inr (residue A ⟨(a : K), h⟩))
    else Sum.inl (Sum.inr 0)) = _
  split_ifs with h
  · rfl
  · exact (h a.2).elim

private lemma resAmalg_embMapV_mem {K F' : Type u} [_root_.Field K] [_root_.Field F']
    (A : ValuationSubring K) (V : ValuationSubring F') (ι : ResidueField V →+* F') (v : V) :
    @Structure.funMap _ ((K ⊕ ResidueField A) ⊕ F') (resAmalgStructure A V ι)
      1 RAFun1.embMapV ![Sum.inr (v : F')] = Sum.inr (ι (residue V v)) := by
  classical
  change (if h : (v : F') ∈ V then Sum.inr (ι (residue V ⟨(v : F'), h⟩))
    else Sum.inr 0) = _
  split_ifs with h
  · rfl
  · exact (h v.2).elim

/-! ### 3. Generic Transfer Lemmas for `resAmalgLang` -/

private lemma infinite_of_ne_top_valuationSubring {E : Type u} [_root_.Field E]
    (V : ValuationSubring E) (hV : V ≠ ⊤) : Infinite E := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  apply hV
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ V.zero_mem
  rcases V.mem_or_inv_mem x with hx | hxi
  · exact hx
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 x hx0))
  have h1 : x * x ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    exact congrArg Units.val hpow
  have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  rw [mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)]
  exact pow_mem hxi (n - 1)

private def ringEquiv_of_langRingEquiv {K L : Type u} [_root_.Field K] [_root_.Field L]
    (e : @Language.Equiv Language.ring K L (FirstOrder.Ring.compatibleRingOfRing K).toStructure
      (FirstOrder.Ring.compatibleRingOfRing L).toStructure) : K ≃+* L :=
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  { toEquiv := e.toEquiv
    map_add' := fun x y ↦ by
      have h := e.map_fun (n := 2) .add ![x, y]
      change e (x + y) = e x + e y
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h
    map_mul' := fun x y ↦ by
      have h := e.map_fun (n := 2) .mul ![x, y]
      change e (x * y) = e x * e y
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

private lemma vec1_of_fun {α : Type*} (f : Fin 1 → α) : f = ![f 0] := by
  ext i; fin_cases i; rfl

private lemma vec2_of_fun {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext i; fin_cases i <;> rfl

private lemma funMap_eq_elim0 {M : Type u} [resAmalgLang.Structure M]
    (c : RAFun0) (xs : Fin 0 → M) :
    Structure.funMap (L := resAmalgLang) c xs =
      Structure.funMap (L := resAmalgLang) c Fin.elim0 :=
  congrArg _ (Subsingleton.elim _ _)

private lemma funMap_eq_vec1 {M : Type u} [resAmalgLang.Structure M] (f : RAFun1) (xs : Fin 1 → M) :
    Structure.funMap (L := resAmalgLang) f xs =
      Structure.funMap (L := resAmalgLang) f ![xs 0] :=
  congrArg _ (vec1_of_fun xs)

private lemma funMap_eq_vec2 {M : Type u} [resAmalgLang.Structure M] (f : RAFun2) (xs : Fin 2 → M) :
    Structure.funMap (L := resAmalgLang) f xs =
      Structure.funMap (L := resAmalgLang) f ![xs 0, xs 1] :=
  congrArg _ (vec2_of_fun xs)

private abbrev PredRingClosed (M : Type u) [resAmalgLang.Structure M]
    (r : RARel1) (z o : RAFun0) : Prop :=
  Structure.RelMap (L := resAmalgLang) r
      ![Structure.funMap (L := resAmalgLang) (M := M) z Fin.elim0] ∧
  Structure.RelMap (L := resAmalgLang) r
      ![Structure.funMap (L := resAmalgLang) (M := M) o Fin.elim0] ∧
  (∀ a : M, Structure.RelMap (L := resAmalgLang) r ![a] →
    Structure.RelMap (L := resAmalgLang) r
      ![Structure.funMap (L := resAmalgLang) RAFun1.neg ![a] ]) ∧
  (∀ a b : M, Structure.RelMap (L := resAmalgLang) r ![a] →
    Structure.RelMap (L := resAmalgLang) r ![b] →
    Structure.RelMap (L := resAmalgLang) r
      ![Structure.funMap (L := resAmalgLang) RAFun2.add ![a, b] ]) ∧
  (∀ a b : M, Structure.RelMap (L := resAmalgLang) r ![a] →
    Structure.RelMap (L := resAmalgLang) r ![b] →
    Structure.RelMap (L := resAmalgLang) r
      ![Structure.funMap (L := resAmalgLang) RAFun2.mul ![a, b] ])

private lemma transfer_closure {M M' : Type u} [resAmalgLang.Structure M]
    [resAmalgLang.Structure M'] (emb : M ↪ₑ[resAmalgLang] M') (r : RARel1) (z o : RAFun0)
    (hcl : PredRingClosed M r z o) : PredRingClosed M' r z o := by
  have h1 : ∀ c : RAFun0,
      Structure.RelMap (L := resAmalgLang) r
        ![Structure.funMap (L := resAmalgLang) (M := M) c Fin.elim0] →
      Structure.RelMap (L := resAmalgLang) r
        ![Structure.funMap (L := resAmalgLang) (M := M') c Fin.elim0] := fun c hc ↦ by
    have hiff := emb.map_sentence
      (Relations.boundedFormula₁ (L := resAmalgLang) r (Term.func c Fin.elim0))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁, Term.realize_func,
      funMap_eq_elim0] at hiff
    exact hiff.mp hc
  have hbin : ∀ f : RAFun2,
      (∀ a b : M, Structure.RelMap (L := resAmalgLang) r ![a] →
        Structure.RelMap (L := resAmalgLang) r ![b] →
        Structure.RelMap (L := resAmalgLang) r
          ![Structure.funMap (L := resAmalgLang) f ![a, b] ]) →
      ∀ a b : M', Structure.RelMap (L := resAmalgLang) r ![a] →
        Structure.RelMap (L := resAmalgLang) r ![b] →
        Structure.RelMap (L := resAmalgLang) r
          ![Structure.funMap (L := resAmalgLang) f ![a, b] ] := fun f hf ↦ by
    have hiff := emb.map_sentence (∀' ∀' (Relations.boundedFormula₁ r (&(0 : Fin 2)) ⟹
      Relations.boundedFormula₁ r (&(1 : Fin 2)) ⟹
      Relations.boundedFormula₁ r (Term.func f ![&(0 : Fin 2), &(1 : Fin 2)])))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
    intro a b ha hb
    have h := (hiff.mp fun x y hx hy ↦ by rw [funMap_eq_vec2]; exact hf x y hx hy) a b ha hb
    rwa [funMap_eq_vec2] at h
  refine ⟨h1 z hcl.1, h1 o hcl.2.1, ?_, hbin RAFun2.add hcl.2.2.2.1, hbin RAFun2.mul hcl.2.2.2.2⟩
  have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ r (&(0 : Fin 1)) ⟹
    Relations.boundedFormula₁ r (Term.func RAFun1.neg ![&(0 : Fin 1)])))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
  intro a ha
  have h := (hiff.mp fun x hx ↦ by rw [funMap_eq_vec1]; exact hcl.2.2.1 x hx) a ha
  rwa [funMap_eq_vec1] at h

private lemma transfer_pred_sub {M M' : Type u} [resAmalgLang.Structure M]
    [resAmalgLang.Structure M'] (emb : M ↪ₑ[resAmalgLang] M') (r₁ r₂ : RARel1)
    (h : ∀ x : M, Structure.RelMap (L := resAmalgLang) r₁ ![x] →
      Structure.RelMap (L := resAmalgLang) r₂ ![x]) :
    ∀ x : M', Structure.RelMap (L := resAmalgLang) r₁ ![x] →
      Structure.RelMap (L := resAmalgLang) r₂ ![x] := by
  have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ r₁ (&(0 : Fin 1)) ⟹
    Relations.boundedFormula₁ r₂ (&(0 : Fin 1))))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₁] at hiff
  exact hiff.mp h

private abbrev mkPredRingStruct {M : Type u} [resAmalgLang.Structure M] (r : RARel1)
    (z o : RAFun0) (hcl : PredRingClosed M r z o) :
    Language.ring.Structure ({x : M | Structure.RelMap (L := resAmalgLang) r ![x]} : Set M) where
  funMap {m} f xs :=
    ⟨Structure.funMap ((raRingLHom z o).onFunction f) (fun i ↦ (xs i : M)), by
      cases f with
      | add => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.1 _ _ (xs 0).2 (xs 1).2
      | mul => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.2 _ _ (xs 0).2 (xs 1).2
      | neg => exact (vec1_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.1 _ (xs 0).2
      | zero => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.1
      | one => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.2.1⟩
  RelMap r _ := Empty.elim r

private abbrev mkPredValStruct {M : Type u} [resAmalgLang.Structure M]
    (rDom rVal : RARel1) (z o : RAFun0) (hcl : PredRingClosed M rDom z o) :
    Language.valuedRing.Structure
      ({x : M | Structure.RelMap (L := resAmalgLang) rDom ![x]} : Set M) where
  funMap {m} f xs :=
    ⟨Structure.funMap ((raValLHom z o rVal).onFunction f) (fun i ↦ (xs i : M)), by
      rcases f with f | e
      · cases f with
        | add => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.1 _ _ (xs 0).2 (xs 1).2
        | mul => exact (vec2_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.2.2 _ _ (xs 0).2 (xs 1).2
        | neg => exact (vec1_of_fun fun i ↦ (xs i : M)).symm ▸ hcl.2.2.1 _ (xs 0).2
        | zero => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.1
        | one => exact (Subsingleton.elim _ _ : Fin.elim0 = fun i ↦ (xs i : M)) ▸ hcl.2.1
      · exact Empty.elim e⟩
  RelMap {m} r xs := Structure.RelMap ((raValLHom z o rVal).onRelation r) (fun i ↦ (xs i : M))

private abbrev PredFieldOps {M : Type u} [resAmalgLang.Structure M]
    (P : Set M) [_root_.Field P] (z o : RAFun0) : Prop :=
  ((0 : P) : M) = Structure.funMap (L := resAmalgLang) z Fin.elim0 ∧
  ((1 : P) : M) = Structure.funMap (L := resAmalgLang) o Fin.elim0 ∧
  (∀ x y : P, ((x + y : P) : M) = Structure.funMap (L := resAmalgLang) RAFun2.add ![x.1, y.1]) ∧
  (∀ x y : P, ((x * y : P) : M) = Structure.funMap (L := resAmalgLang) RAFun2.mul ![x.1, y.1])

private lemma predRingOps {M : Type u} [resAmalgLang.Structure M]
    (r : RARel1) (z o : RAFun0) (hcl : PredRingClosed M r z o)
    (hF : @Theory.Model Language.ring
      ({x : M | Structure.RelMap (L := resAmalgLang) r ![x]} : Set M)
      (mkPredRingStruct r z o hcl) Theory.field) :
    let P := ({x : M | Structure.RelMap (L := resAmalgLang) r ![x]} : Set M)
    let _ := mkPredRingStruct r z o hcl
    let _ : _root_.Field P := FirstOrder.Field.fieldOfModelField P
    PredFieldOps P z o := by
  let P := ({x : M | Structure.RelMap (L := resAmalgLang) r ![x]} : Set M)
  let _ := mkPredRingStruct r z o hcl
  let _ : _root_.Field P := FirstOrder.Field.fieldOfModelField P
  let _ := FirstOrder.Field.compatibleRingOfModelField P
  open FirstOrder.Ring.CompatibleRing in
  exact ⟨(congrArg Subtype.val (funMap_zero (R := P) Fin.elim0).symm).trans
      (funMap_eq_elim0 z _),
    (congrArg Subtype.val (funMap_one (R := P) Fin.elim0).symm).trans
      (funMap_eq_elim0 o _),
    fun x y ↦ (congrArg Subtype.val (funMap_add (R := P) ![x, y]).symm).trans
      (funMap_eq_vec2 RAFun2.add _),
    fun x y ↦ (congrArg Subtype.val (funMap_mul (R := P) ![x, y]).symm).trans
      (funMap_eq_vec2 RAFun2.mul _)⟩

private lemma predValOps {M : Type u} [resAmalgLang.Structure M]
    (rDom rVal : RARel1) (z o : RAFun0) (hcl : PredRingClosed M rDom z o)
    (hVF : @Theory.Model Language.valuedRing
      ({x : M | Structure.RelMap (L := resAmalgLang) rDom ![x]} : Set M)
      (mkPredValStruct rDom rVal z o hcl) Theory.valuedField) :
    let P := ({x : M | Structure.RelMap (L := resAmalgLang) rDom ![x]} : Set M)
    let _ := mkPredValStruct rDom rVal z o hcl
    let _ : _root_.Field P := fieldOfModelValuedField P
    PredFieldOps P z o := by
  let P := ({x : M | Structure.RelMap (L := resAmalgLang) rDom ![x]} : Set M)
  let _ := mkPredValStruct rDom rVal z o hcl
  let _ : _root_.Field P := fieldOfModelValuedField P
  let V := valuationSubringOfModel P
  have hvs : valStructure V = mkPredValStruct rDom rVal z o hcl :=
    valStructure_valuationSubringOfModel P
  let _ := FirstOrder.Ring.compatibleRingOfRing P
  have hfun : ∀ {m} (f : Language.ring.Functions m) (xs : Fin m → P),
      ((Structure.funMap f xs : P) : M) =
        Structure.funMap ((raRingLHom z o).onFunction f) (fun i ↦ (xs i : M)) := fun f xs ↦ by
    rw [← valStructure_funMap_inl V, hvs]
    rfl
  open FirstOrder.Ring.CompatibleRing in
  exact ⟨(congrArg Subtype.val (funMap_zero (R := P) Fin.elim0).symm).trans
      ((hfun .zero _).trans (funMap_eq_elim0 z _)),
    (congrArg Subtype.val (funMap_one (R := P) Fin.elim0).symm).trans
      ((hfun .one _).trans (funMap_eq_elim0 o _)),
    fun x y ↦ (congrArg Subtype.val (funMap_add (R := P) ![x, y]).symm).trans
      ((hfun .add _).trans (funMap_eq_vec2 RAFun2.add _)),
    fun x y ↦ (congrArg Subtype.val (funMap_mul (R := P) ![x, y]).symm).trans
      ((hfun .mul _).trans (funMap_eq_vec2 RAFun2.mul _))⟩

/-- Generic transfer of a residue-map function symbol `fMap` from `rVal ⊆ PSrc'` into `PDst'`
across an elementary embedding `emb : M ↪ₑ[resAmalgLang] M'`. -/
private theorem transfer_residueMap {M M' : Type u} [resAmalgLang.Structure M]
    [resAmalgLang.Structure M'] (emb : M ↪ₑ[resAmalgLang] M')
    (fMap : RAFun1) (rVal rDst : RARel1) (zSrc oSrc zDst oDst : RAFun0)
    (PSrc' PDst' : Set M') [_root_.Field PSrc'] [_root_.Field PDst']
    (hValSub : ∀ x : M', Structure.RelMap (L := resAmalgLang) rVal ![x] → x ∈ PSrc')
    (hDstMem : ∀ x : M', Structure.RelMap (L := resAmalgLang) rDst ![x] → x ∈ PDst')
    (hSrcOps : PredFieldOps PSrc' zSrc oSrc)
    (hDstOps : PredFieldOps PDst' zDst oDst)
    (V' : ValuationSubring PSrc')
    (hmemV : ∀ x : PSrc', x ∈ V' ↔ Structure.RelMap (L := resAmalgLang) rVal ![x.1])
    (hInDst_M : ∀ x : M, Structure.RelMap (L := resAmalgLang) rVal ![x] →
      Structure.RelMap (L := resAmalgLang) rDst ![Structure.funMap (L := resAmalgLang) fMap ![x] ])
    (hZero_M : Structure.funMap (L := resAmalgLang) fMap
        ![Structure.funMap (L := resAmalgLang) (M := M) zSrc Fin.elim0] =
      Structure.funMap (L := resAmalgLang) (M := M) zDst Fin.elim0)
    (hOne_M : Structure.funMap (L := resAmalgLang) fMap
        ![Structure.funMap (L := resAmalgLang) (M := M) oSrc Fin.elim0] =
      Structure.funMap (L := resAmalgLang) (M := M) oDst Fin.elim0)
    (hAdd_M : ∀ x y : M, Structure.RelMap (L := resAmalgLang) rVal ![x] →
      Structure.RelMap (L := resAmalgLang) rVal ![y] →
      Structure.funMap (L := resAmalgLang) fMap
          ![Structure.funMap (L := resAmalgLang) RAFun2.add ![x, y] ] =
        Structure.funMap (L := resAmalgLang) RAFun2.add
          ![Structure.funMap (L := resAmalgLang) fMap ![x],
            Structure.funMap (L := resAmalgLang) fMap ![y] ])
    (hMul_M : ∀ x y : M, Structure.RelMap (L := resAmalgLang) rVal ![x] →
      Structure.RelMap (L := resAmalgLang) rVal ![y] →
      Structure.funMap (L := resAmalgLang) fMap
          ![Structure.funMap (L := resAmalgLang) RAFun2.mul ![x, y] ] =
        Structure.funMap (L := resAmalgLang) RAFun2.mul
          ![Structure.funMap (L := resAmalgLang) fMap ![x],
            Structure.funMap (L := resAmalgLang) fMap ![y] ])
    (hKer_M : ∀ x : M, Structure.RelMap (L := resAmalgLang) rVal ![x] →
      (Structure.funMap (L := resAmalgLang) fMap ![x] =
          Structure.funMap (L := resAmalgLang) zDst Fin.elim0 ↔
        ¬ ∃ y : M, Structure.RelMap (L := resAmalgLang) rVal ![y] ∧
          Structure.funMap (L := resAmalgLang) RAFun2.mul ![x, y] =
            Structure.funMap (L := resAmalgLang) oSrc Fin.elim0)) :
    ∃ φ : ResidueField V' →+* PDst',
      ∀ a : V', (φ (residue V' a) : M') = Structure.funMap (L := resAmalgLang) fMap ![a.1.1] := by
  have hInDst : ∀ x : M', Structure.RelMap (L := resAmalgLang) rVal ![x] →
      Structure.RelMap (L := resAmalgLang) rDst
        ![Structure.funMap (L := resAmalgLang) fMap ![x] ] := by
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ rVal (&(0 : Fin 1)) ⟹
      Relations.boundedFormula₁ rDst (Term.func fMap ![&(0 : Fin 1)])))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, Term.realize_func] at hiff
    intro x hx
    have h := (hiff.mp fun u hu ↦ by rw [funMap_eq_vec1]; exact hInDst_M u hu) x hx
    rwa [funMap_eq_vec1] at h
  have hConst : ∀ cA cB : RAFun0,
      Structure.funMap (L := resAmalgLang) fMap
          ![Structure.funMap (L := resAmalgLang) (M := M) cA Fin.elim0] =
        Structure.funMap (L := resAmalgLang) (M := M) cB Fin.elim0 →
      Structure.funMap (L := resAmalgLang) fMap
          ![Structure.funMap (L := resAmalgLang) (M := M') cA Fin.elim0] =
        Structure.funMap (L := resAmalgLang) (M := M') cB Fin.elim0 := fun cA cB hM ↦ by
    have hC : ∀ {N : Type u} [resAmalgLang.Structure N],
        (Term.realize (L := resAmalgLang) (Sum.elim (default : Empty → N) (default : Fin 0 → N))
            (Term.func (L := resAmalgLang) fMap ![Term.func (L := resAmalgLang) cA Fin.elim0]) =
          Term.realize (L := resAmalgLang) (Sum.elim (default : Empty → N) (default : Fin 0 → N))
            (Term.func (L := resAmalgLang) cB Fin.elim0)) ↔
        (Structure.funMap (L := resAmalgLang) fMap
            ![Structure.funMap (L := resAmalgLang) (M := N) cA Fin.elim0] =
          Structure.funMap (L := resAmalgLang) (M := N) cB Fin.elim0) := by
      intro N _
      rw [Term.realize_func, funMap_eq_vec1, Term.realize_func, funMap_eq_elim0]
      change (Structure.funMap (L := resAmalgLang) fMap
        ![Term.realize (L := resAmalgLang) _ (Term.func (L := resAmalgLang) cA Fin.elim0)] = _) ↔ _
      rw [Term.realize_func, funMap_eq_elim0]
    have hiff := emb.map_sentence (Term.func fMap ![Term.func cA Fin.elim0] ='
      Term.func cB Fin.elim0)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual] at hiff
    exact hC.mp (hiff.mp (hC.mpr hM))
  have hZero := hConst zSrc zDst hZero_M
  have hOne := hConst oSrc oDst hOne_M
  have hBin : ∀ f : RAFun2,
      (∀ x y : M, Structure.RelMap (L := resAmalgLang) rVal ![x] →
        Structure.RelMap (L := resAmalgLang) rVal ![y] →
        Structure.funMap (L := resAmalgLang) fMap
            ![Structure.funMap (L := resAmalgLang) f ![x, y] ] =
          Structure.funMap (L := resAmalgLang) f
            ![Structure.funMap (L := resAmalgLang) fMap ![x],
              Structure.funMap (L := resAmalgLang) fMap ![y] ]) →
      ∀ x y : M', Structure.RelMap (L := resAmalgLang) rVal ![x] →
        Structure.RelMap (L := resAmalgLang) rVal ![y] →
        Structure.funMap (L := resAmalgLang) fMap
            ![Structure.funMap (L := resAmalgLang) f ![x, y] ] =
          Structure.funMap (L := resAmalgLang) f
            ![Structure.funMap (L := resAmalgLang) fMap ![x],
              Structure.funMap (L := resAmalgLang) fMap ![y] ] := fun f hf ↦ by
    have hL : ∀ {N : Type u} [resAmalgLang.Structure N] (u v : N),
        Term.realize (L := resAmalgLang)
          (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc default u) v))
          (Term.func (L := resAmalgLang) fMap
            ![Term.func (L := resAmalgLang) f ![&(0 : Fin 2), &(1 : Fin 2)] ]) =
          Structure.funMap (L := resAmalgLang) fMap
            ![Structure.funMap (L := resAmalgLang) f ![u, v] ] := fun u v ↦ by
      rw [Term.realize_func, funMap_eq_vec1]; congr 1
      change ![Term.realize (L := resAmalgLang) _
        (Term.func (L := resAmalgLang) f ![&(0 : Fin 2), &(1 : Fin 2)])] = _
      rw [Term.realize_func, funMap_eq_vec2]; rfl
    have hR : ∀ {N : Type u} [resAmalgLang.Structure N] (u v : N),
        Term.realize (L := resAmalgLang)
          (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc default u) v))
          (Term.func (L := resAmalgLang) f
            ![Term.func (L := resAmalgLang) fMap ![&(0 : Fin 2)],
              Term.func (L := resAmalgLang) fMap ![&(1 : Fin 2)] ]) =
          Structure.funMap (L := resAmalgLang) f
            ![Structure.funMap (L := resAmalgLang) fMap ![u],
              Structure.funMap (L := resAmalgLang) fMap ![v] ] := fun u v ↦ by
      rw [Term.realize_func, funMap_eq_vec2]; congr 1; ext i; fin_cases i
      · exact (Term.realize_func _ _ _).trans (funMap_eq_vec1 _ _)
      · exact (Term.realize_func _ _ _).trans (funMap_eq_vec1 _ _)
    have hiff := emb.map_sentence (∀' ∀' (Relations.boundedFormula₁ rVal (&(0 : Fin 2)) ⟹
      Relations.boundedFormula₁ rVal (&(1 : Fin 2)) ⟹
      Term.func fMap ![Term.func f ![&(0 : Fin 2), &(1 : Fin 2)] ] ='
        Term.func f ![Term.func fMap ![&(0 : Fin 2)],
          Term.func fMap ![&(1 : Fin 2)] ]))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_bdEqual] at hiff
    intro x y hx hy
    have h := (hiff.mp fun u v hu hv ↦ by rw [hL, hR]; exact hf u v hu hv) x y hx hy
    rwa [hL, hR] at h
  have hAdd := hBin RAFun2.add hAdd_M
  have hMul := hBin RAFun2.mul hMul_M
  have hKer : ∀ x : M', Structure.RelMap (L := resAmalgLang) rVal ![x] →
      (Structure.funMap (L := resAmalgLang) fMap ![x] =
          Structure.funMap (L := resAmalgLang) zDst Fin.elim0 ↔
        ¬ ∃ y : M', Structure.RelMap (L := resAmalgLang) rVal ![y] ∧
          Structure.funMap (L := resAmalgLang) RAFun2.mul ![x, y] =
            Structure.funMap (L := resAmalgLang) oSrc Fin.elim0) := by
    have hKeq : ∀ {N : Type u} [resAmalgLang.Structure N] (u : N),
        (Term.realize (L := resAmalgLang)
            (Sum.elim (default : Empty → N) (Fin.snoc (default : Fin 0 → N) u))
            (Term.func (L := resAmalgLang) fMap ![&(0 : Fin 1)]) =
          Term.realize (L := resAmalgLang)
            (Sum.elim (default : Empty → N) (Fin.snoc (default : Fin 0 → N) u))
            (Term.func (L := resAmalgLang) zDst Fin.elim0) ↔
          ¬ ∃ y : N, Structure.RelMap (L := resAmalgLang) rVal ![y] ∧
            Term.realize (L := resAmalgLang)
              (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc (default : Fin 0 → N) u) y))
              (Term.func (L := resAmalgLang) RAFun2.mul ![&(0 : Fin 2), &(1 : Fin 2)]) =
            Term.realize (L := resAmalgLang)
              (Sum.elim (default : Empty → N) (Fin.snoc (Fin.snoc (default : Fin 0 → N) u) y))
              (Term.func (L := resAmalgLang) oSrc Fin.elim0)) ↔
        (Structure.funMap (L := resAmalgLang) fMap ![u] =
            Structure.funMap (L := resAmalgLang) zDst Fin.elim0 ↔
          ¬ ∃ y : N, Structure.RelMap (L := resAmalgLang) rVal ![y] ∧
            Structure.funMap (L := resAmalgLang) RAFun2.mul ![u, y] =
              Structure.funMap (L := resAmalgLang) oSrc Fin.elim0) := fun u ↦
      iff_congr
        (by rw [Term.realize_func, funMap_eq_vec1, Term.realize_func, funMap_eq_elim0]; rfl)
        (not_congr <| exists_congr fun y ↦ and_congr_right fun _ ↦ by
          rw [Term.realize_func, funMap_eq_vec2, Term.realize_func, funMap_eq_elim0]; rfl)
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ rVal (&(0 : Fin 1)) ⟹
      ((Term.func fMap ![&(0 : Fin 1)] =' Term.func zDst Fin.elim0) ⇔
        ∼(∃' (Relations.boundedFormula₁ rVal (&(1 : Fin 2)) ⊓
          (Term.func RAFun2.mul ![&(0 : Fin 2), &(1 : Fin 2)] ='
            Term.func oSrc Fin.elim0))))))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_bdEqual] at hiff
    intro x hx
    exact (hKeq x).mp ((hiff.mp fun u hu ↦ (hKeq u).mpr (hKer_M u hu)) x hx)
  let gV : V' →+* PDst' :=
    { toFun := fun x ↦ ⟨Structure.funMap (L := resAmalgLang) fMap ![x.1.1],
        hDstMem _ (hInDst x.1.1 ((hmemV x.1).mp x.2))⟩
      map_zero' := Subtype.ext (by
        change Structure.funMap (L := resAmalgLang) fMap ![((0 : PSrc') : M')] = _
        rw [hSrcOps.1, hDstOps.1, hZero])
      map_one' := Subtype.ext (by
        change Structure.funMap (L := resAmalgLang) fMap ![((1 : PSrc') : M')] = _
        rw [hSrcOps.2.1, hDstOps.2.1, hOne])
      map_add' := fun x y ↦ Subtype.ext (by
        change Structure.funMap (L := resAmalgLang) fMap ![((x.1 + y.1 : PSrc') : M')] = _
        rw [hSrcOps.2.2.1 x.1 y.1, hDstOps.2.2.1,
          hAdd _ _ ((hmemV x.1).mp x.2) ((hmemV y.1).mp y.2)])
      map_mul' := fun x y ↦ Subtype.ext (by
        change Structure.funMap (L := resAmalgLang) fMap ![((x.1 * y.1 : PSrc') : M')] = _
        rw [hSrcOps.2.2.2 x.1 y.1, hDstOps.2.2.2,
          hMul _ _ ((hmemV x.1).mp x.2) ((hmemV y.1).mp y.2)]) }
  have hgV_ker : ∀ a : V', a ∈ maximalIdeal V' → gV a = 0 := fun a ha ↦ by
    apply Subtype.ext
    change Structure.funMap (L := resAmalgLang) fMap ![a.1.1] = ((0 : PDst') : M')
    rw [hDstOps.1, hKer a.1.1 ((hmemV a.1).mp a.2)]
    rintro ⟨y, hyV, hmul⟩
    let b : V' := ⟨⟨y, hValSub y hyV⟩, (hmemV ⟨y, hValSub y hyV⟩).mpr hyV⟩
    exact (mem_maximalIdeal _).mp ha (isUnit_iff_exists_inv.mpr ⟨b,
      Subtype.ext <| Subtype.ext <| (hSrcOps.2.2.2 a.1 b.1).trans (hmul.trans hSrcOps.2.1.symm)⟩)
  refine ⟨Ideal.Quotient.lift (maximalIdeal V') gV hgV_ker, fun a ↦ rfl⟩

private def comapValRingEquiv {K L : Type*} [_root_.Field K] [_root_.Field L]
    (V : ValuationSubring K) (e : L ≃+* K) : V.comap e.toRingHom ≃+* V where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-! ### 4. Main Special-Model Residue Amalgamation Theorem -/

/-- **Special-Model Residue Amalgamation for Embedded Residues**:
if `(K, A)` is a valued field whose residue field `ResidueField A` has an embedded residue
(`PaperLib.Field.HasEmbeddedResidue (ResidueField A)`), then there exist a valued field `(K₁, A₁)`
elementarily equivalent to `(K, A)` in `Language.valuedRing` and a nontrivial valuation subring
`V₁ ≠ ⊤` of `ResidueField A₁` whose residue field embeds into `ResidueField A₁`. -/
theorem exists_valElemEquiv_of_hasEmbeddedResidue {K : Type u} [_root_.Field K]
    (A : ValuationSubring K)
    (hEmb : PaperLib.Field.HasEmbeddedResidue (ResidueField A)) :
    ∃ (K₁ : Type u) (_ : _root_.Field K₁) (A₁ : ValuationSubring K₁)
      (V₁ : ValuationSubring (ResidueField A₁)),
      ValElemEquiv A A₁ ∧ V₁ ≠ ⊤ ∧
      Nonempty (ResidueField V₁ →+* ResidueField A₁) := by
  classical
  obtain ⟨F', _, V, hF'_eq, hV_ne, ⟨ι⟩⟩ := hEmb
  have _ : Infinite F' := infinite_of_ne_top_valuationSubring V hV_ne
  have _ : Infinite (ResidueField A) := not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite F'› (hF'_eq.finite_iff.mp hfin)
  let M : Type u := (K ⊕ ResidueField A) ⊕ F'
  have _ : Infinite M := Infinite.of_injective Sum.inr Sum.inr_injective
  let _ : resAmalgLang.Structure M := resAmalgStructure A V ι
  obtain ⟨M', sM', emb, hspec, -⟩ :=
    resAmalgLang.exists_elementaryEmbedding_isSpecial_of_card_le M Cardinal.aleph0.{u}
      card_resAmalgLang_le_aleph0
  -- Predicates and ring closures in `M`.
  let PK : Set M := {x | Structure.RelMap (L := resAmalgLang) RARel1.predK ![x]}
  let PR : Set M := {x | Structure.RelMap (L := resAmalgLang) RARel1.predR ![x]}
  let PF : Set M := {x | Structure.RelMap (L := resAmalgLang) RARel1.predF ![x]}
  have hclK_M : PredRingClosed M RARel1.predK RAFun0.zeroK RAFun0.oneK :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  have hclR_M : PredRingClosed M RARel1.predR RAFun0.zeroR RAFun0.oneR :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  have hclF_M : PredRingClosed M RARel1.predF RAFun0.zeroF RAFun0.oneF :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩,
      by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩⟩
  let sPK := mkPredValStruct RARel1.predK RARel1.predA RAFun0.zeroK RAFun0.oneK hclK_M
  let sPR := mkPredRingStruct RARel1.predR RAFun0.zeroR RAFun0.oneR hclR_M
  let sPF := mkPredValStruct RARel1.predF RARel1.predV RAFun0.zeroF RAFun0.oneF hclF_M
  -- Language equivalences identifying `(PK, A)`, `PR`, `(PF, V)` inside `M`.
  open FirstOrder.Ring.CompatibleRing in
  let ePK : @Language.Equiv Language.valuedRing K PK (valStructure A) sPK :=
    let _ := valStructure A; let _ := sPK
    { toFun := fun x ↦ ⟨Sum.inl (Sum.inl x), x, rfl⟩
      invFun := fun y ↦ match y.1 with | Sum.inl (Sum.inl x) => x | _ => 0
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨z, x, hz⟩; apply Subtype.ext; change z = Sum.inl (Sum.inl x) at hz; simp [hz]
      map_fun' := fun {m} f xs ↦ by
        rcases f with f | e
        · apply Subtype.ext
          change Sum.inl (Sum.inl (@Structure.funMap _ _ (valStructure A) _ (Sum.inl f) xs)) = _
          rw [valStructure_funMap_inl A]
          cases f <;> simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero, funMap_one] <;>
            rfl
        · exact Empty.elim e
      map_rel' := fun {m} r xs ↦ by
        rcases r with e | u; · exact Empty.elim e
        match m, u with
        | 1, () =>
          have hrel := valStructure_relMap_valRel A xs
          change (∃ a : A, Sum.inl (Sum.inl (xs 0)) = Sum.inl (Sum.inl (a : K))) ↔
            @Structure.RelMap _ _ (valStructure A) 1 Language.valuedRing.valRel xs
          rw [hrel]
          exact ⟨fun ⟨a, ha⟩ ↦ (Sum.inl.inj (Sum.inl.inj ha)) ▸ a.2, fun hx ↦ ⟨⟨xs 0, hx⟩, rfl⟩⟩ }
  open FirstOrder.Ring.CompatibleRing in
  let ePR : @Language.Equiv Language.ring (ResidueField A) PR
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure sPR :=
    let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A); let _ := sPR
    { toFun := fun r ↦ ⟨Sum.inl (Sum.inr r), r, rfl⟩
      invFun := fun y ↦ match y.1 with | Sum.inl (Sum.inr r) => r | _ => 0
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨z, r, hz⟩; apply Subtype.ext; change z = Sum.inl (Sum.inr r) at hz; simp [hz]
      map_fun' := fun {m} f xs ↦ by
        cases f <;> exact Subtype.ext (by
          simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero, funMap_one]; rfl)
      map_rel' := fun r _ ↦ Empty.elim r }
  open FirstOrder.Ring.CompatibleRing in
  let ePF : @Language.Equiv Language.valuedRing F' PF (valStructure V) sPF :=
    let _ := valStructure V; let _ := sPF
    { toFun := fun y ↦ ⟨Sum.inr y, y, rfl⟩
      invFun := fun z ↦ match z.1 with | Sum.inr y => y | _ => 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        rcases z with ⟨w, y, hw⟩; apply Subtype.ext; change w = Sum.inr y at hw; simp [hw]
      map_fun' := fun {m} f xs ↦ by
        rcases f with f | e
        · apply Subtype.ext
          change Sum.inr (@Structure.funMap _ _ (valStructure V) _ (Sum.inl f) xs) = _
          rw [valStructure_funMap_inl V]
          cases f <;> simp only [funMap_add, funMap_mul, funMap_neg, funMap_zero, funMap_one] <;>
            rfl
        · exact Empty.elim e
      map_rel' := fun {m} r xs ↦ by
        rcases r with e | u; · exact Empty.elim e
        match m, u with
        | 1, () =>
          have hrel := valStructure_relMap_valRel V xs
          change (∃ v : V, Sum.inr (xs 0) = Sum.inr (v : F')) ↔
            @Structure.RelMap _ _ (valStructure V) 1 Language.valuedRing.valRel xs
          rw [hrel]
          exact ⟨fun ⟨v, hv⟩ ↦ (Sum.inr.inj hv) ▸ v.2, fun hx ↦ ⟨⟨xs 0, hx⟩, rfl⟩⟩ }
  -- Transfer closures and structures to the special model `M'`.
  have hclK := transfer_closure emb RARel1.predK RAFun0.zeroK RAFun0.oneK hclK_M
  have hclR := transfer_closure emb RARel1.predR RAFun0.zeroR RAFun0.oneR hclR_M
  have hclF := transfer_closure emb RARel1.predF RAFun0.zeroF RAFun0.oneF hclF_M
  let PK' : Set M' := {x | Structure.RelMap (L := resAmalgLang) RARel1.predK ![x]}
  let PR' : Set M' := {x | Structure.RelMap (L := resAmalgLang) RARel1.predR ![x]}
  let PF' : Set M' := {x | Structure.RelMap (L := resAmalgLang) RARel1.predF ![x]}
  let sPK' := mkPredValStruct RARel1.predK RARel1.predA RAFun0.zeroK RAFun0.oneK hclK
  let sPR' := mkPredRingStruct RARel1.predR RAFun0.zeroR RAFun0.oneR hclR
  let sPF' := mkPredValStruct RARel1.predF RARel1.predV RAFun0.zeroF RAFun0.oneF hclF
  let _ := sPK'; let _ := sPR'; let _ := sPF'
  -- Transfer sentences on each sort.
  have hPK'_sent : ∀ σ : Language.valuedRing.Sentence, PK' ⊨ σ ↔
      @Sentence.Realize Language.valuedRing K (valStructure A) σ := fun σ ↦ by
    let _ := valStructure A; let _ := sPK
    exact (realize_relativizePred_sentence (raValLHom RAFun0.zeroK RAFun0.oneK RARel1.predA)
        RARel1.predK PK' (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) σ).symm.trans <|
      (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence (raValLHom RAFun0.zeroK RAFun0.oneK RARel1.predA)
        RARel1.predK PK (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) σ).trans
      (ePK.toElementaryEmbedding.map_sentence σ).symm
  have hPR'_sent : ∀ σ : Language.ring.Sentence, PR' ⊨ σ ↔
      @Sentence.Realize Language.ring (ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure σ := fun σ ↦ by
    let _ := (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure; let _ := sPR
    exact (realize_relativizePred_sentence (raRingLHom RAFun0.zeroR RAFun0.oneR)
        RARel1.predR PR' (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) σ).symm.trans <|
      (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence (raRingLHom RAFun0.zeroR RAFun0.oneR)
        RARel1.predR PR (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) σ).trans
      (ePR.toElementaryEmbedding.map_sentence σ).symm
  have hPF'_sent : ∀ σ : Language.valuedRing.Sentence, PF' ⊨ σ ↔
      @Sentence.Realize Language.valuedRing F' (valStructure V) σ := fun σ ↦ by
    let _ := valStructure V; let _ := sPF
    exact (realize_relativizePred_sentence (raValLHom RAFun0.zeroF RAFun0.oneF RARel1.predV)
        RARel1.predF PF' (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) σ).symm.trans <|
      (emb.map_sentence _).symm.trans <|
      (realize_relativizePred_sentence (raValLHom RAFun0.zeroF RAFun0.oneF RARel1.predV)
        RARel1.predF PF (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) σ).trans
      (ePF.toElementaryEmbedding.map_sentence σ).symm
  -- Extract fields and valuation subrings on `PK'`, `PR'`, `PF'`.
  have hPK'_vf : PK' ⊨ Theory.valuedField :=
    ⟨fun σ hσ ↦ (hPK'_sent σ).mpr ((model_valuedField A).realize_of_mem σ hσ)⟩
  have hPF'_vf : PF' ⊨ Theory.valuedField :=
    ⟨fun σ hσ ↦ (hPF'_sent σ).mpr ((model_valuedField V).realize_of_mem σ hσ)⟩
  have hPR'_fld : PR' ⊨ Theory.field := ⟨fun σ hσ ↦ (hPR'_sent σ).mpr
    ((inferInstance : @Theory.Model Language.ring (ResidueField A)
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure
        Theory.field).realize_of_mem σ hσ)⟩
  let _ : _root_.Field PK' := fieldOfModelValuedField PK'
  let A₁ : ValuationSubring PK' := valuationSubringOfModel PK'
  have hValStruct_PK' : valStructure A₁ = sPK' := valStructure_valuationSubringOfModel PK'
  let _ : _root_.Field PR' := FirstOrder.Field.fieldOfModelField PR'
  have hPR'_compat : (FirstOrder.Ring.compatibleRingOfRing PR').toStructure = sPR' :=
    compatibleRing_eq_of_modelField PR'
  let _ : _root_.Field PF' := fieldOfModelValuedField PF'
  let V_PF' : ValuationSubring PF' := valuationSubringOfModel PF'
  have hValStruct_PF' : valStructure V_PF' = sPF' := valStructure_valuationSubringOfModel PF'
  have hValEq : ValElemEquiv A A₁ := by
    rw [valElemEquiv_iff]
    intro σ
    rw [hValStruct_PK']
    exact (hPK'_sent σ).symm
  have hValEqF : ValElemEquiv V V_PF' := by
    rw [valElemEquiv_iff]
    intro σ
    rw [hValStruct_PF']
    exact (hPF'_sent σ).symm
  have hV_PF'_ne : V_PF' ≠ ⊤ := (hValEqF.ne_top_iff).mp hV_ne
  have hElemR : RingElemEquiv PR' (ResidueField A) := by
    rw [ringElemEquiv_iff]
    intro σ
    rw [hPR'_compat]
    exact hPR'_sent σ
  have hElemF : RingElemEquiv PF' F' := hValEqF.ringElemEquiv.symm
  -- Show `PR'` and `PF'` are infinite, special of cardinality `#M'`, and elementarily equivalent.
  have hPR'_inf : PR'.Infinite := Set.infinite_coe_iff.mp <| not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite (ResidueField A)› (hElemR.finite_iff.mp hfin)
  have hPF'_inf : PF'.Infinite := Set.infinite_coe_iff.mp <| not_finite_iff_infinite.mp fun hfin ↦
    not_finite_iff_infinite.mpr ‹Infinite F'› (hElemF.finite_iff.mp hfin)
  obtain ⟨hspecR, hcardR⟩ := isSpecial_of_relativized_pred (raRingLHom RAFun0.zeroR RAFun0.oneR)
    RARel1.predR hspec PR' (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun r _ ↦ Empty.elim r) hPR'_inf
  have hFun_PF' : ∀ {m : ℕ} (f : Language.ring.Functions m) (xs : Fin m → PF'),
      Structure.funMap ((raRingLHom RAFun0.zeroF RAFun0.oneF).onFunction f) (fun i ↦ (xs i : M')) =
        ((@Structure.funMap Language.ring PF'
          (FirstOrder.Ring.compatibleRingOfRing PF').toStructure m f xs : PF') : M') :=
    fun f xs ↦ by
      rw [← valStructure_funMap_inl V_PF', hValStruct_PF']
      rfl
  obtain ⟨hspecF, hcardF⟩ :=
    @isSpecial_of_relativized_pred Language.ring resAmalgLang
      (raRingLHom RAFun0.zeroF RAFun0.oneF) RARel1.predF M' sM' hspec PF'
      (FirstOrder.Ring.compatibleRingOfRing PF').toStructure
      (fun _ ↦ Iff.rfl) hFun_PF' (fun r _ ↦ Empty.elim r) hPF'_inf
  have hElemRF : RingElemEquiv PR' PF' := hElemR.trans (hF'_eq.trans hElemF.symm)
  obtain ⟨eRF_lang⟩ :=
    @IsSpecial.nonempty_equiv_of_sentence_imp Language.ring PR' PF' sPR'
      (FirstOrder.Ring.compatibleRingOfRing PF').toStructure
      hspecR hspecF (hcardR.trans hcardF.symm) fun σ hσ ↦ by
        have hiff := (ringElemEquiv_iff.mp hElemRF) σ
        rw [hPR'_compat] at hiff
        exact hiff.mp hσ
  have eRF : PR' ≃+* PF' :=
    ringEquiv_of_langRingEquiv (by rw [hPR'_compat]; exact eRF_lang)
  -- Transfer operations and inclusion predicates.
  have hPK'_ops := predValOps RARel1.predK RARel1.predA RAFun0.zeroK RAFun0.oneK hclK hPK'_vf
  have hPR'_ops := predRingOps RARel1.predR RAFun0.zeroR RAFun0.oneR hclR hPR'_fld
  have hPF'_ops := predValOps RARel1.predF RARel1.predV RAFun0.zeroF RAFun0.oneF hclF hPF'_vf
  have hAsubK := transfer_pred_sub emb RARel1.predA RARel1.predK fun _ ⟨a, ha⟩ ↦ ⟨(a : K), ha⟩
  have hVsubF := transfer_pred_sub emb RARel1.predV RARel1.predF fun _ ⟨v, hv⟩ ↦ ⟨(v : F'), hv⟩
  have hmemA₁ : ∀ x : PK', x ∈ A₁ ↔ Structure.RelMap (L := resAmalgLang) RARel1.predA ![x.1] :=
    fun x ↦ (mem_valuationSubringOfModel_iff PK' x).trans <| by
      change Structure.RelMap (L := resAmalgLang) RARel1.predA (fun i ↦ (![x] i : M')) ↔ _
      exact iff_of_eq (congrArg _ (vec1_of_fun fun i ↦ (![x] i : M')))
  have hmemV_PF' : ∀ x : PF',
      x ∈ V_PF' ↔ Structure.RelMap (L := resAmalgLang) RARel1.predV ![x.1] :=
    fun x ↦ (mem_valuationSubringOfModel_iff PF' x).trans <| by
      change Structure.RelMap (L := resAmalgLang) RARel1.predV (fun i ↦ (![x] i : M')) ↔ _
      exact iff_of_eq (congrArg _ (vec1_of_fun fun i ↦ (![x] i : M')))
  -- 1. Transfer `resMapA` to obtain `ResidueField A₁ ≃+* PR'`.
  obtain ⟨φA₁, hφA₁⟩ := transfer_residueMap emb RAFun1.resMapA
    RARel1.predA RARel1.predR RAFun0.zeroK RAFun0.oneK RAFun0.zeroR RAFun0.oneR
    PK' PR' hAsubK (fun _ h ↦ h) hPK'_ops hPR'_ops A₁ hmemA₁
    (by rintro _ ⟨a, rfl⟩; exact ⟨residue A a, resAmalg_resMapA_mem A V ι a⟩)
    ((resAmalg_resMapA_mem A V ι 0).trans (by simp; rfl))
    ((resAmalg_resMapA_mem A V ι 1).trans (by simp; rfl))
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change Structure.funMap (L := resAmalgLang) RAFun1.resMapA
        ![Sum.inl (Sum.inl ((a + b : A) : K))] = _
      rw [resAmalg_resMapA_mem, resAmalg_resMapA_mem, resAmalg_resMapA_mem]
      simp; rfl)
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change Structure.funMap (L := resAmalgLang) RAFun1.resMapA
        ![Sum.inl (Sum.inl ((a * b : A) : K))] = _
      rw [resAmalg_resMapA_mem, resAmalg_resMapA_mem, resAmalg_resMapA_mem]
      simp; rfl)
    (by
      rintro _ ⟨a, rfl⟩
      have hker : residue A a = 0 ↔ ¬ IsUnit a := by
        rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      have hunit : IsUnit a ↔ ∃ y : M, Structure.RelMap (L := resAmalgLang) RARel1.predA ![y] ∧
          Structure.funMap (L := resAmalgLang) RAFun2.mul ![Sum.inl (Sum.inl (a : K)), y] =
            Structure.funMap (L := resAmalgLang) RAFun0.oneK Fin.elim0 := by
        rw [isUnit_iff_exists_inv]
        exact ⟨fun ⟨b, hab⟩ ↦ ⟨Sum.inl (Sum.inl (b : K)), ⟨b, rfl⟩, by
            change Sum.inl (Sum.inl ((a : K) * (b : K))) = Sum.inl (Sum.inl 1)
            exact congrArg (fun z ↦ Sum.inl (Sum.inl z)) (congrArg Subtype.val hab)⟩,
          fun ⟨_, ⟨b, rfl⟩, hxy⟩ ↦ by
            change Sum.inl (Sum.inl ((a : K) * (b : K))) = Sum.inl (Sum.inl 1) at hxy
            exact ⟨b, Subtype.ext (Sum.inl.inj (Sum.inl.inj hxy))⟩⟩
      change (Structure.funMap (L := resAmalgLang) RAFun1.resMapA
        ![Sum.inl (Sum.inl (a : K))] = Sum.inl (Sum.inr 0)) ↔ _
      rw [resAmalg_resMapA_mem, Sum.inl.injEq, Sum.inr.injEq, hker, hunit])
  have hφA₁_surj : Function.Surjective φA₁ := by
    have hiff := emb.map_sentence (∀' (Relations.boundedFormula₁ RARel1.predR (&(0 : Fin 1)) ⟹
      ∃' (Relations.boundedFormula₁ RARel1.predA (&(1 : Fin 2)) ⊓
        (Term.func RAFun1.resMapA ![&(1 : Fin 2)] =' &(0 : Fin 2)))))
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, Term.realize_func] at hiff
    intro y
    obtain ⟨x, hxA, hfx⟩ := (hiff.mp (by
      rintro _ ⟨r, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective r
      refine ⟨Sum.inl (Sum.inl (a : K)), ⟨a, rfl⟩, ?_⟩
      rw [funMap_eq_vec1]
      exact resAmalg_resMapA_mem A V ι a)) y.1 y.2
    rw [funMap_eq_vec1] at hfx
    let a : A₁ := ⟨⟨x, hAsubK x hxA⟩, (hmemA₁ ⟨x, hAsubK x hxA⟩).mpr hxA⟩
    refine ⟨residue A₁ a, Subtype.ext ((hφA₁ a).trans hfx)⟩
  let eResA₁ : ResidueField A₁ ≃+* PR' :=
    RingEquiv.ofBijective φA₁ ⟨φA₁.injective, hφA₁_surj⟩
  -- 2. Transfer `embMapV` to obtain `ResidueField V_PF' →+* PF'`.
  obtain ⟨ι_PF', _⟩ := transfer_residueMap emb RAFun1.embMapV
    RARel1.predV RARel1.predF RAFun0.zeroF RAFun0.oneF RAFun0.zeroF RAFun0.oneF
    PF' PF' hVsubF (fun _ h ↦ h) hPF'_ops hPF'_ops V_PF' hmemV_PF'
    (by rintro _ ⟨v, rfl⟩; exact ⟨ι (residue V v), resAmalg_embMapV_mem A V ι v⟩)
    ((resAmalg_embMapV_mem A V ι 0).trans (by simp; rfl))
    ((resAmalg_embMapV_mem A V ι 1).trans (by simp; rfl))
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change Structure.funMap (L := resAmalgLang) RAFun1.embMapV
        ![Sum.inr ((a + b : V) : F')] = _
      rw [resAmalg_embMapV_mem, resAmalg_embMapV_mem, resAmalg_embMapV_mem]
      simp; rfl)
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change Structure.funMap (L := resAmalgLang) RAFun1.embMapV
        ![Sum.inr ((a * b : V) : F')] = _
      rw [resAmalg_embMapV_mem, resAmalg_embMapV_mem, resAmalg_embMapV_mem]
      simp; rfl)
    (by
      rintro _ ⟨v, rfl⟩
      have hker : ι (residue V v) = 0 ↔ ¬ IsUnit v := by
        rw [map_eq_zero_iff ι ι.injective, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      have hunit : IsUnit v ↔ ∃ y : M, Structure.RelMap (L := resAmalgLang) RARel1.predV ![y] ∧
          Structure.funMap (L := resAmalgLang) RAFun2.mul ![Sum.inr (v : F'), y] =
            Structure.funMap (L := resAmalgLang) RAFun0.oneF Fin.elim0 := by
        rw [isUnit_iff_exists_inv]
        exact ⟨fun ⟨b, hab⟩ ↦ ⟨Sum.inr (b : F'), ⟨b, rfl⟩, by
            change Sum.inr ((v : F') * (b : F')) = Sum.inr 1
            exact congrArg Sum.inr (congrArg Subtype.val hab)⟩,
          fun ⟨_, ⟨b, rfl⟩, hxy⟩ ↦ by
            change Sum.inr ((v : F') * (b : F')) = Sum.inr 1 at hxy
            exact ⟨b, Subtype.ext (Sum.inr.inj hxy)⟩⟩
      change (Structure.funMap (L := resAmalgLang) RAFun1.embMapV
        ![Sum.inr (v : F')] = Sum.inr 0) ↔ _
      rw [resAmalg_embMapV_mem, Sum.inr.injEq, hker, hunit])
  -- 3. Transport `(V_PF', ι_PF')` along `e : ResidueField A₁ ≃+* PF'`.
  let e : ResidueField A₁ ≃+* PF' := eResA₁.trans eRF
  let V₁ : ValuationSubring (ResidueField A₁) := V_PF'.comap e.toRingHom
  let eV₁ : V₁ ≃+* V_PF' := comapValRingEquiv V_PF' e
  have hV₁_ne : V₁ ≠ ⊤ := fun htop ↦ hV_PF'_ne <| by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have hmem : e.symm x ∈ V₁ := htop ▸ ValuationSubring.mem_top _
    change e (e.symm x) ∈ V_PF' at hmem
    rwa [e.apply_symm_apply] at hmem
  let ι₁ : ResidueField V₁ →+* ResidueField A₁ :=
    e.symm.toRingHom.comp (ι_PF'.comp (ResidueField.mapEquiv eV₁).toRingHom)
  exact ⟨PK', inferInstance, A₁, V₁, hValEq, hV₁_ne, ⟨ι₁⟩⟩

end PaperLib.ValuationSubring

end
