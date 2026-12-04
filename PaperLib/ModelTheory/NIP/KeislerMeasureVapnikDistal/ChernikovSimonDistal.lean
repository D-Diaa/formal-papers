/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Classification.DistalTheory

import PaperLib.ModelTheory.NIP.KeislerMeasureVapnikDistal.DistalIndiscernibleNip

/-!
# Chernikov–Simon Strong Honest Definition Formula for Distal Theories

This module proves the pointwise strong honest definition formula theorem for distal theories under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ModelTheory.NIP.exists_strongHonestDef_formula_of_isDistal`: in every nonempty model
  `M ⊨ T` of a distal theory `T`, for any partitioned formula `φ(x; y)`, any nonempty set
  `B ⊆ M^n`, and any `m`-tuple `a`, there exists a single formula `ψ(x; d̄)` witnessing strong
  honest definitions of the `φ`-type of `a` over every nonempty finite subset `B₀ ⊆ B`.

## References

- Artem Chernikov and Pierre Simon, *Externally definable sets and dependent pairs II*, Trans. Amer.
  Math. Soc. **367** (2015), 5217–5235.
- Pierre Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University
  Press, 2015.
-/

public section

universe u v w u₁

open FirstOrder FirstOrder.Language

namespace PaperLib.ModelTheory.NIP

/-! ### 1. Predicate Expansion, Elementary Chains, and Coheir Morley Sequences -/

section ChainsAndCoheirs

private def addPredLang (L : Language.{u, v}) (n : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations k := L.Relations k ⊕ PLift (k = n)

private def addPredSymb (L : Language.{u, v}) (n : ℕ) : (addPredLang L n).Relations n :=
  Sum.inr ⟨rfl⟩

private def addPredLHom (L : Language.{u, v}) (n : ℕ) : L →ᴸ addPredLang L n where
  onFunction _ := id
  onRelation _ := Sum.inl

@[instance_reducible]
private def addPredStruct (L : Language.{u, v}) (M : Type w) [sM : L.Structure M] {n : ℕ}
    (P : Set (Fin n → M)) : (addPredLang L n).Structure M where
  funMap := sM.funMap
  RelMap | Sum.inl r₀, x => sM.RelMap r₀ x | Sum.inr ⟨h⟩, x => (h ▸ x) ∈ P

private def addPredSet (L : Language.{u, v}) {n : ℕ} (N : Type*)
    [(addPredLang L n).Structure N] : Set (Fin n → N) :=
  { x | Structure.RelMap (addPredSymb L n) x }

private theorem addPredLHom_isExpansionOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (P : Set (Fin n → M)) :
    let _ := addPredStruct L M P; (addPredLHom L n).IsExpansionOn M := by
  let _ := addPredStruct L M P; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def forallTuple {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => forallTuple φ.all

private theorem realize_forallTuple {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} : ∀ {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M),
    (forallTuple φ).Realize v ↔ ∀ xs : Fin k → M, φ.Realize v xs
  | 0, φ, v => by
    simp only [forallTuple, Formula.Realize]
    exact ⟨fun h xs ↦ Subsingleton.elim default xs ▸ h, fun h ↦ h default⟩
  | k + 1, φ, v => by
    rw [forallTuple, realize_forallTuple]; simp only [BoundedFormula.realize_all]
    exact ⟨fun h xs ↦ by simpa only [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last k)),
      fun h xs a ↦ h (Fin.snoc xs a)⟩

private def existsTuple {L : Language.{u, v}} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α k) : L.Formula α := ∼ (forallTuple (∼ φ))

private theorem realize_existsTuple {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M) :
    (existsTuple φ).Realize v ↔ ∃ xs : Fin k → M, φ.Realize v xs := by
  simp only [existsTuple, Formula.realize_not, realize_forallTuple, BoundedFormula.realize_not,
    not_forall, not_not]

private theorem realize_relabel_id {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.Formula (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (BoundedFormula.relabel (id : α ⊕ Fin k → α ⊕ Fin k) φ).Realize v xs ↔
      φ.Realize (Sum.elim v xs) := by
  rw [BoundedFormula.realize_relabel]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ (id : α ⊕ Fin k → α ⊕ Fin k) = Sum.elim v xs := by
    ext z; rcases z with _ | _ <;> rfl
  have h2 : (xs ∘ Fin.natAdd k : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h1, h2]; rfl

private def IsFinSatType {L : Language.{u, v}} {N : Type w} [L.Structure N] {α : Type*}
    (p : Set (L.Formula (N ⊕ α))) : Prop :=
  ∀ Δ : Finset (L.Formula (N ⊕ α)), (Δ : Set _) ⊆ p →
    ∃ x : α → N, ∀ φ ∈ Δ, φ.Realize (Sum.elim id x)

private theorem exists_elemEmb_realize_all_types (L : Language.{u, v}) (α : Type)
    (N : Type (max u v w)) [L.Structure N] [Nonempty N] :
    ∃ (N' : Type (max u v w)) (_ : L.Structure N') (e : N ↪ₑ[L] N'),
      ∀ p : Set (L.Formula (N ⊕ α)), IsFinSatType p →
        ∃ x : α → N', ∀ φ ∈ p, φ.Realize (Sum.elim e x) := by
  classical
  let Ty : Type (max u v w) := { p : Set (L.Formula (N ⊕ α)) // IsFinSatType p }
  let L₁ := L[[N]]; let C : Type (max u v w) := Ty × α
  let incl : L →ᴸ L₁[[C]] := (L₁.lhomWithConstants C).comp (L.lhomWithConstants N)
  let mkSent (p : Ty) (φ : L.Formula (N ⊕ α)) : L₁[[C]].Sentence :=
    (incl.onFormula φ).subst
      (Sum.elim (fun a : N ↦ Constants.term ((L₁.lhomWithConstants C).onFunction (L.con a)))
        (fun u : α ↦ Constants.term (L₁.con (p, u))))
  let Γ : L₁[[C]].Theory := (L₁.lhomWithConstants C).onTheory (L.elementaryDiagram N) ∪
    { σ | ∃ (p : Ty) (φ : L.Formula (N ⊕ α)), φ ∈ p.1 ∧ σ = mkSent p φ }
  have hreal : ∀ (M : Type (max u v w)) [L.Structure M] [L₁.Structure M]
      [(L.lhomWithConstants N).IsExpansionOn M] [L₁[[C]].Structure M]
      [(L₁.lhomWithConstants C).IsExpansionOn M] (p : Ty) (φ : L.Formula (N ⊕ α)),
      M ⊨ mkSent p φ ↔ φ.Realize (Sum.elim (fun a : N ↦ ((L.con a : L₁.Constants) : M))
        (fun u : α ↦ ((L₁.con (p, u) : L₁[[C]].Constants) : M))) := by
    intro M _ _ _ _ _ p φ
    simp only [Sentence.Realize, mkSent, Formula.Realize, BoundedFormula.realize_subst]
    have _ : incl.IsExpansionOn M := inferInstance
    rw [show (fun x ↦ Term.realize (default : Empty → M) _) = Sum.elim _ _ by
      ext x; rcases x with a | u
      · simp only [Sum.elim_inl, Term.realize_constants]
        exact (inferInstance : (L₁.lhomWithConstants C).IsExpansionOn M).map_onFunction
          (L.con a) default
      · simp only [Sum.elim_inr, Term.realize_constants]; rfl
    ]
    exact LHom.realize_onFormula incl φ
  have hΓsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Γ₀ hΓ₀
    let Δ_of (p : Ty) : Finset (L.Formula (N ⊕ α)) :=
      Γ₀.biUnion fun σ ↦ if h : ∃ φ ∈ p.1, σ = mkSent p φ then {h.choose} else ∅
    have hΔ_sub : ∀ p : Ty, (Δ_of p : Set _) ⊆ p.1 := fun p φ hφ ↦ by
      rcases Finset.mem_biUnion.mp hφ with ⟨σ, _, hσ⟩
      by_cases h : ∃ φ ∈ p.1, σ = mkSent p φ
      · simp only [h, ↓reduceDIte, Finset.mem_singleton] at hσ; exact hσ ▸ h.choose_spec.1
      · simp [h] at hσ
    let wit (p : Ty) : α → N := (p.2 (Δ_of p) (hΔ_sub p)).choose
    let _ : (Language.constantsOn C).Structure N := constantsOn.structure (fun q ↦ wit q.1 q.2)
    let _ : L₁[[C]].Structure N := L₁.withConstantsStructure C
    have _ : (L₁.lhomWithConstants C).IsExpansionOn N := inferInstance
    have hNΓ₀ : N ⊨ (Γ₀ : L₁[[C]].Theory) :=
        (Theory.model_iff (Γ₀ : L₁[[C]].Theory)).mpr fun σ hσ ↦ by
      rcases hΓ₀ hσ with ⟨τ, hτ, rfl⟩ | ⟨p, φ, hφp, rfl⟩
      · rw [LHom.realize_onSentence (M := N)]
        exact (Theory.model_iff (L.elementaryDiagram N)).mp inferInstance τ hτ
      · have hmem : ∃ φ' ∈ p.1, mkSent p φ = mkSent p φ' := ⟨φ, hφp, rfl⟩
        rw [hmem.choose_spec.2, hreal N p hmem.choose]
        exact (p.2 (Δ_of p) (hΔ_sub p)).choose_spec hmem.choose
          (Finset.mem_biUnion.mpr ⟨mkSent p φ, hσ, by simp [hmem]⟩)
    exact Theory.Model.isSatisfiable (M := N)
  obtain ⟨N'⟩ := hΓsat
  have hN'Γ : ∀ σ ∈ Γ, (N' : Type (max u v w)) ⊨ σ :=
    (Theory.model_iff Γ).mp inferInstance
  let _ : L₁.Structure N' := (L₁.lhomWithConstants C).reduct N'
  have _ : (L₁.lhomWithConstants C).IsExpansionOn N' :=
    LHom.isExpansionOn_reduct (L₁.lhomWithConstants C) N'
  let _ : L.Structure N' := (L.lhomWithConstants N).reduct N'
  have _ : (L.lhomWithConstants N).IsExpansionOn N' :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants N) N'
  have _ : (N' : Type (max u v w)) ⊨ L.elementaryDiagram N :=
      (Theory.model_iff (L.elementaryDiagram N)).mpr fun τ hτ ↦ by
    rw [← LHom.realize_onSentence (M := N') (L₁.lhomWithConstants C)]
    exact hN'Γ _ (Or.inl ⟨τ, hτ, rfl⟩)
  refine ⟨N', inferInstance, ElementaryEmbedding.ofModelsElementaryDiagram L N N', fun p hp ↦ ?_⟩
  refine ⟨fun u ↦ ((L₁.con (⟨p, hp⟩, u) : L₁[[C]].Constants) : N'), fun φ hφ ↦ ?_⟩
  exact (hreal (N' : Type (max u v w)) ⟨p, hp⟩ φ).mp (hN'Γ _ (Or.inr ⟨⟨p, hp⟩, φ, hφ, rfl⟩))

private def listConj {L : Language.{u, v}} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ listConj l

private theorem realize_listConj {L : Language.{u, v}} {M : Type*} [L.Structure M] {α : Type*}
    (l : List (L.Formula α)) (v : α → M) : (listConj l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with | nil => simp [listConj] | cons φ l ih => simp [listConj, ih]

private structure ChainStage (L : Language.{u, v}) : Type (max u v w + 1) where
  carrier : Type (max u v w)
  str : L.Structure carrier
  nonempty : Nonempty carrier

private def chainMap {L : Language.{u, v}} (G : ℕ → Type w) [∀ i, L.Structure (G i)]
    (step : ∀ i, G i ↪ₑ[L] G (i + 1)) {i : ℕ} : ∀ {j : ℕ}, i ≤ j → G i ↪ₑ[L] G j
  | 0, h => (Nat.le_zero.mp h).symm ▸ ElementaryEmbedding.refl L (G 0)
  | j + 1, h =>
    if hij : i = j + 1 then hij.symm ▸ ElementaryEmbedding.refl L (G (j + 1))
    else (step j).comp (chainMap G step (Nat.le_of_lt_succ (lt_of_le_of_ne h hij)))

private theorem chainMap_refl {L : Language.{u, v}} (G : ℕ → Type w) [∀ i, L.Structure (G i)]
    (step : ∀ i, G i ↪ₑ[L] G (i + 1)) (i : ℕ) (x : G i) : chainMap G step le_rfl x = x := by
  cases i with | zero => rfl | succ _ => simp [chainMap]

private theorem chainMap_comp {L : Language.{u, v}} (G : ℕ → Type w) [∀ i, L.Structure (G i)]
    (step : ∀ i, G i ↪ₑ[L] G (i + 1)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : G i) :
    chainMap G step hjk (chainMap G step hij x) = chainMap G step (hij.trans hjk) x := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hjk; obtain rfl := Nat.le_zero.mp hij; rfl
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq; rw [chainMap_refl]
    · have hi_ne : i ≠ k + 1 := by omega
      simp only [chainMap, hjk_eq, hi_ne, ↓reduceDIte, ElementaryEmbedding.comp_apply]
      exact congrArg (step k) (ih (Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjk_eq)))

private theorem exists_omega_chain_limit (L : Language.{u, v}) (n : ℕ)
    (M₀ : Type (max u v w)) [L.Structure M₀] [Nonempty M₀] :
    ∃ (M_inf : Type (max u v w)) (_ : L.Structure M_inf) (e : M₀ ↪ₑ[L] M_inf)
      (S : ℕ → Set M_inf), Set.range e ⊆ S 0 ∧ (∀ i, S i ⊆ S (i + 1)) ∧
      ∀ (i : ℕ) (p : Set (L.Formula (↥(S i) ⊕ Fin n))),
        (∀ Δ : Finset (L.Formula (↥(S i) ⊕ Fin n)), (Δ : Set _) ⊆ p →
          ∃ x : Fin n → M_inf, ∀ φ ∈ Δ, φ.Realize (Sum.elim Subtype.val x)) →
        ∃ x : Fin n → M_inf, (∀ j, x j ∈ S (i + 1)) ∧
          ∀ φ ∈ p, φ.Realize (Sum.elim Subtype.val x) := by
  classical
  let seq : ℕ → ChainStage.{u, v, w} L := Nat.rec ⟨M₀, inferInstance, inferInstance⟩ fun _ X ↦
    let h := @exists_elemEmb_realize_all_types.{u, v, w} L (Fin n) X.carrier X.str X.nonempty
    ⟨h.choose, h.choose_spec.choose,
      ⟨h.choose_spec.choose_spec.choose (@Classical.arbitrary X.carrier X.nonempty)⟩⟩
  let G (i : ℕ) : Type (max u v w) := (seq i).carrier
  let instG : ∀ i, L.Structure (G i) := fun i ↦ (seq i).str
  let stepEmb (i : ℕ) : @ElementaryEmbedding L (G i) (G (i + 1)) (instG i) (instG (i + 1)) :=
    (@exists_elemEmb_realize_all_types.{u, v, w} L (Fin n) (seq i).carrier (seq i).str
      (seq i).nonempty).choose_spec.choose_spec.choose
  have hstepReal (i : ℕ) : ∀ p : Set (L.Formula (G i ⊕ Fin n)),
      @IsFinSatType L (G i) (instG i) (Fin n) p → ∃ x : Fin n → G (i + 1), ∀ φ ∈ p,
        @Formula.Realize L (G (i + 1)) (instG (i + 1)) _ φ (Sum.elim (stepEmb i) x) :=
    (@exists_elemEmb_realize_all_types.{u, v, w} L (Fin n) (seq i).carrier (seq i).str
      (seq i).nonempty).choose_spec.choose_spec.choose_spec
  let r : (Σ i, G i) → (Σ i, G i) → Prop := fun a b ↦
    ∃ k, ∃ (ha : a.1 ≤ k) (hb : b.1 ≤ k), chainMap G stepEmb ha a.2 = chainMap G stepEmb hb b.2
  have hr_equiv : Equivalence r := ⟨fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩,
    fun ⟨k, ha, hb, h⟩ ↦ ⟨k, hb, ha, h.symm⟩,
    fun ⟨k₁, hi₁, hj₁, h₁⟩ ⟨k₂, hj₂, hl₂, h₂⟩ ↦
      ⟨max k₁ k₂, hi₁.trans (le_max_left _ _), hl₂.trans (le_max_right _ _), by
        rw [← chainMap_comp G stepEmb hi₁ (le_max_left _ _), h₁,
          chainMap_comp G stepEmb hj₁ (le_max_left _ _),
          ← chainMap_comp G stepEmb hj₂ (le_max_right _ _), h₂,
          chainMap_comp G stepEmb hl₂ (le_max_right _ _)]⟩⟩
  let setoid : Setoid (Σ i, G i) := ⟨r, hr_equiv⟩
  let M_inf : Type (max u v w) := Quotient setoid
  let ι (i : ℕ) (x : G i) : M_inf := Quotient.mk setoid ⟨i, x⟩
  have hι_step : ∀ (i : ℕ) (x : G i), ι (i + 1) (stepEmb i x) = ι i x := fun i x ↦
    Quotient.sound ⟨i + 1, le_rfl, Nat.le_succ i, by simp [chainMap, chainMap_refl]⟩
  have hι_map : ∀ {i j : ℕ} (h : i ≤ j) (x : G i), ι j (chainMap G stepEmb h x) = ι i x :=
    fun h x ↦ Quotient.sound ⟨_, le_rfl, h, by rw [chainMap_refl]⟩
  have hι_inj : ∀ i, Function.Injective (ι i) := fun i _ _ hxy ↦ by
    rcases Quotient.exact hxy with ⟨_, h₁, _, heq⟩
    exact (chainMap G stepEmb h₁).injective heq
  have hlift : ∀ {k : ℕ} (v : Fin k → M_inf), ∃ (N : ℕ) (w : Fin k → G N), ∀ j, ι N (w j) = v j :=
    fun v ↦ ⟨Finset.univ.sup fun j ↦ (Quotient.out (v j)).1,
      fun j ↦ chainMap G stepEmb (Finset.le_sup (Finset.mem_univ j)) (Quotient.out (v j)).2,
      fun j ↦ by rw [hι_map]; exact Quotient.out_eq (v j)⟩
  have hcommon : ∀ {k N N' : ℕ} {w : Fin k → G N} {w' : Fin k → G N'},
      (∀ j, ι N' (w' j) = ι N (w j)) → ∃ (K : ℕ) (hNK : N ≤ K) (hN'K : N' ≤ K),
        ⇑(chainMap G stepEmb hN'K) ∘ w' = ⇑(chainMap G stepEmb hNK) ∘ w := by
    intro k N N' w w' hw'
    let K := max (max N N') (Finset.univ.sup fun j ↦ (Quotient.exact (hw' j)).choose)
    refine ⟨K, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    ext j; obtain ⟨h1, h2, h12⟩ := (Quotient.exact (hw' j)).choose_spec
    have hsK : _ ≤ K := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
    change chainMap G stepEmb _ (w' j) = chainMap G stepEmb _ (w j)
    rw [← chainMap_comp G stepEmb h1 hsK, h12, chainMap_comp G stepEmb h2 hsK]
  let sMinf : L.Structure M_inf :=
    { funMap := fun f v ↦ ι (hlift v).choose (Structure.funMap f (hlift v).choose_spec.choose)
      RelMap := fun rel v ↦
        ∃ (N : ℕ) (w : _ → G N), (∀ j, ι N (w j) = v j) ∧ Structure.RelMap rel w }
  have hfun : ∀ {k : ℕ} (f : L.Functions k) (N : ℕ) (w : Fin k → G N),
      sMinf.funMap f (ι N ∘ w) = ι N (Structure.funMap f w) := by
    intro k f N w
    obtain ⟨K, hNK, hN'K, heq⟩ := hcommon (hlift (ι N ∘ w)).choose_spec.choose_spec
    change ι _ (Structure.funMap f _) = ι N (Structure.funMap f w)
    rw [← hι_map hN'K, ← hι_map hNK, (chainMap G stepEmb hN'K).map_fun,
      (chainMap G stepEmb hNK).map_fun, heq]
  have hrel : ∀ {k : ℕ} (rel : L.Relations k) (N : ℕ) (w : Fin k → G N),
      sMinf.RelMap rel (ι N ∘ w) ↔ Structure.RelMap rel w := by
    intro k rel N w; refine ⟨?_, fun h ↦ ⟨N, w, fun _ ↦ rfl, h⟩⟩
    rintro ⟨N', w', hw', hrel'⟩; obtain ⟨K, hNK, hN'K, heq⟩ := hcommon hw'
    rw [← StrongHomClass.map_rel (chainMap G stepEmb hNK) rel w, ← heq,
      StrongHomClass.map_rel (chainMap G stepEmb hN'K) rel w']; exact hrel'
  have hterm : ∀ {α : Type} (t : L.Term α) (N : ℕ) (v : α → G N),
      @Term.realize L M_inf sMinf α (ι N ∘ v) t = ι N (Term.realize v t) := by
    intro α t N v; induction t with
    | var _ => rfl
    | func f ts ih =>
      simp only [Term.realize]
      rw [show (fun i ↦ @Term.realize L M_inf sMinf α (ι N ∘ v) (ts i)) = ι N ∘ _ by
        ext i; exact ih i]
      exact hfun f N _
  have hreal : ∀ {α : Type} {k : ℕ} (φ : L.BoundedFormula α k) (N : ℕ)
      (v : α → G N) (xs : Fin k → G N),
      @BoundedFormula.Realize L M_inf sMinf α k φ (ι N ∘ v) (ι N ∘ xs) ↔ φ.Realize v xs := by
    intro α k φ; induction φ with
    | falsum => intro _ _ _; exact Iff.rfl
    | equal t₁ t₂ =>
      intro N v xs; simp only [BoundedFormula.Realize]
      rw [show Sum.elim (ι N ∘ v) (ι N ∘ xs) = ι N ∘ Sum.elim v xs by
        ext x; rcases x with _ | _ <;> rfl, hterm t₁, hterm t₂]
      exact (hι_inj N).eq_iff
    | rel rel ts =>
      intro N v xs; simp only [BoundedFormula.Realize]
      have hs : Sum.elim (ι N ∘ v) (ι N ∘ xs) = ι N ∘ Sum.elim v xs := by
        ext x; rcases x with _ | _ <;> rfl
      rw [show (fun i ↦ @Term.realize L M_inf sMinf _ (Sum.elim (ι N ∘ v) (ι N ∘ xs)) (ts i)) =
        ι N ∘ _ by ext i; rw [hs, hterm (ts i)]; rfl]
      exact hrel rel N _
    | imp _ _ ih₁ ih₂ => intro N v xs; simp only [BoundedFormula.Realize, ih₁, ih₂]
    | all φ ih =>
      intro N v xs; simp only [BoundedFormula.Realize]; constructor
      · intro h a
        rw [← ih N v (Fin.snoc xs a), ← show Fin.snoc (ι N ∘ xs) (ι N a) = ι N ∘ Fin.snoc xs a by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp]
        exact h (ι N a)
      · intro h b; rcases Quotient.exists_rep b with ⟨⟨M, y⟩, rfl⟩
        let K := max N M; have hNK : N ≤ K := le_max_left N M; have hMK : M ≤ K := le_max_right N M
        have hv : ι N ∘ v = ι K ∘ (chainMap G stepEmb hNK ∘ v) := by
          ext a; exact (hι_map hNK (v a)).symm
        have hxs : ι N ∘ xs = ι K ∘ (chainMap G stepEmb hNK ∘ xs) := by
          ext j; exact (hι_map hNK (xs j)).symm
        have hsnoc : Fin.snoc (ι K ∘ (chainMap G stepEmb hNK ∘ xs))
            (ι K (chainMap G stepEmb hMK y)) =
            ι K ∘ Fin.snoc (chainMap G stepEmb hNK ∘ xs) (chainMap G stepEmb hMK y) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        change @BoundedFormula.Realize L M_inf sMinf _ _ φ (ι N ∘ v) (Fin.snoc (ι N ∘ xs) (ι M y))
        rw [hv, hxs, ← hι_map hMK y, hsnoc, ih K]
        exact (((chainMap G stepEmb hNK).map_boundedFormula φ.all v xs).mpr h)
          (chainMap G stepEmb hMK y)
  let ιEmb (i : ℕ) : @ElementaryEmbedding L (G i) M_inf (instG i) sMinf :=
    { toFun := ι i
      map_formula' := fun {k} φ v ↦ by
        simp only [Formula.Realize]
        rw [show (default : Fin 0 → M_inf) = ι i ∘ default by ext x; exact x.elim0]
        exact hreal φ i v default }
  refine ⟨M_inf, sMinf, ιEmb 0, fun i ↦ Set.range (ι i), subset_rfl,
    fun i _ ⟨x, hx⟩ ↦ ⟨stepEmb i x, (hι_step i x).trans hx⟩, fun i p hp ↦ ?_⟩
  let toGi : ↥(Set.range (ι i)) → G i := fun y ↦ y.2.choose
  let p' : Set (L.Formula (G i ⊕ Fin n)) := (fun φ ↦ φ.relabel (Sum.map toGi id)) '' p
  have hp' : @IsFinSatType L (G i) (instG i) (Fin n) p' := by
    intro Δ' hΔ'
    let Δ := Δ'.attach.image fun ψ ↦ (hΔ' ψ.2).choose
    obtain ⟨x, hx⟩ := hp Δ fun χ hχ ↦ by
      rcases Finset.mem_image.mp hχ with ⟨ψ, _, rfl⟩; exact (hΔ' ψ.2).choose_spec.1
    let conjEx : L.Formula (G i) :=
      existsTuple (BoundedFormula.relabel (id : G i ⊕ Fin n → G i ⊕ Fin n) (listConj Δ'.toList))
    have hconj_inf : @Formula.Realize L M_inf sMinf _ conjEx (ι i) := by
      rw [realize_existsTuple]; refine ⟨x, (realize_relabel_id _ _ _).mpr ?_⟩
      rw [realize_listConj]; intro ψ hψ
      have hψm : ψ ∈ Δ' := Finset.mem_toList.mp hψ
      rw [← (hΔ' hψm).choose_spec.2, Formula.realize_relabel]
      have hv : Sum.elim (ι i) x ∘ Sum.map toGi id = Sum.elim Subtype.val x := by
        ext z
        rcases z with y | j
        · exact y.2.choose_spec
        · rfl
      rw [hv]; exact hx _ (Finset.mem_image.mpr ⟨⟨ψ, hψm⟩, Finset.mem_attach _ _, rfl⟩)
    obtain ⟨x₀, hx₀⟩ := (realize_existsTuple _ _).mp (((ιEmb i).map_formula conjEx id).mp hconj_inf)
    exact ⟨x₀, fun ψ hψ ↦
      (realize_listConj _ _).mp ((realize_relabel_id _ _ _).mp hx₀) ψ (Finset.mem_toList.mpr hψ)⟩
  obtain ⟨x₁, hx₁⟩ := hstepReal i p' hp'
  refine ⟨ι (i + 1) ∘ x₁, fun j ↦ ⟨x₁ j, rfl⟩, fun φ hφ ↦ ?_⟩
  have hsat := (@ElementaryEmbedding.map_formula L (G (i + 1)) M_inf (instG (i + 1)) sMinf
    (ιEmb (i + 1)) _ (φ.relabel (Sum.map toGi id)) (Sum.elim (stepEmb i) x₁)).mpr
      (hx₁ _ ⟨φ, hφ, rfl⟩)
  rw [Formula.realize_relabel] at hsat
  convert hsat using 1; ext z; rcases z with y | j
  · exact ((hι_step i (toGi y)).trans y.2.choose_spec).symm
  · rfl

private def IsFinSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (B : Set (Fin n → M)) (p : Set (L.Formula (M ⊕ Fin n))) : Prop :=
  ∀ Δ : Finset (L.Formula (M ⊕ Fin n)), (Δ : Set _) ⊆ p →
    ∃ b ∈ B, ∀ φ ∈ Δ, φ.Realize (Sum.elim id b)

private def IsCompleteFinSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (B : Set (Fin n → M)) (q : Set (L.Formula (M ⊕ Fin n))) : Prop :=
  IsFinSatIn B q ∧ ∀ χ : L.Formula (M ⊕ Fin n), χ ∈ q ∨ ∼χ ∈ q

private theorem exists_complete_finSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {B : Set (Fin n → M)} {p₀ : Set (L.Formula (M ⊕ Fin n))} (hp₀ : IsFinSatIn B p₀) :
    ∃ q : Set (L.Formula (M ⊕ Fin n)), p₀ ⊆ q ∧ IsCompleteFinSatIn B q := by
  classical
  let S : Set (Set (L.Formula (M ⊕ Fin n))) := { p | p₀ ⊆ p ∧ IsFinSatIn B p }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨(hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀), fun Δ hΔ ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    have hex : ∃ s ∈ c, (Δ : Set _) ⊆ s := by
      induction Δ using Finset.induction_on with
      | empty => exact ⟨s₀, hs₀, by simp⟩
      | insert φ Δ' _ ih =>
        rcases Set.mem_sUnion.mp (hΔ (Finset.mem_insert_self φ Δ')) with ⟨s₁, hs₁, hφs₁⟩
        obtain ⟨s₂, hs₂, hΔ's₂⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert φ Δ')).trans hΔ)
        rcases hc.total hs₁ hs₂ with h12 | h21
        · exact ⟨s₂, hs₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h12 hφs₁) hΔ's₂⟩
        · exact ⟨s₁, hs₁, by rw [Finset.coe_insert]; exact Set.insert_subset hφs₁ (hΔ's₂.trans h21)⟩
    obtain ⟨s, hs, hΔs⟩ := hex; exact (hcS hs).2 Δ hΔs
  obtain ⟨q, _, hqmax⟩ := zorn_subset_nonempty S hchain p₀ ⟨subset_rfl, hp₀⟩
  refine ⟨q, hqmax.prop.1, hqmax.prop.2, fun χ ↦ ?_⟩
  by_contra hneither; push Not at hneither
  have hnot : ∀ ψ, ψ ∉ q → ¬ IsFinSatIn B (insert ψ q) := fun ψ hψ h ↦
    hψ ((hqmax.eq_of_le ⟨hqmax.prop.1.trans (Set.subset_insert ψ q), h⟩
      (Set.subset_insert ψ q)).symm ▸ Set.mem_insert ψ q)
  have h1 := hnot χ hneither.1; have h2 := hnot (∼χ) hneither.2
  unfold IsFinSatIn at h1 h2; push Not at h1 h2
  obtain ⟨Δ₁, hΔ₁sub, hΔ₁⟩ := h1; obtain ⟨Δ₂, hΔ₂sub, hΔ₂⟩ := h2
  obtain ⟨b, hbB, hbΔ⟩ := hqmax.prop.2 ((Δ₁.erase χ) ∪ (Δ₂.erase (∼χ))) fun ψ hψ ↦ by
    rcases Finset.mem_union.mp hψ with h | h <;> rcases Finset.mem_erase.mp h with ⟨hne, hm⟩
    · exact (Set.mem_insert_iff.mp (hΔ₁sub hm)).resolve_left hne
    · exact (Set.mem_insert_iff.mp (hΔ₂sub hm)).resolve_left hne
  by_cases hχb : χ.Realize (Sum.elim id b)
  · obtain ⟨ψ, hψ, hn⟩ := hΔ₁ b hbB
    exact hn (if h : ψ = χ then h ▸ hχb else
      hbΔ ψ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hψ⟩)))
  · obtain ⟨ψ, hψ, hn⟩ := hΔ₂ b hbB
    exact hn (if h : ψ = ∼χ then h ▸ hχb else
      hbΔ ψ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, hψ⟩)))

private theorem not_mem_iff_of_completeFinSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) (χ : L.Formula (M ⊕ Fin n)) : (∼χ) ∈ q ↔ χ ∉ q := by
  classical
  refine ⟨fun hnot hmem ↦ ?_, fun hnot ↦ (hq.2 χ).resolve_left hnot⟩
  obtain ⟨b, _, hb⟩ := hq.1 {χ, ∼χ} fun φ hφ ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hφ; rcases hφ with rfl | rfl <;> assumption
  exact (hb (∼χ) (by simp)) (hb χ (by simp))

private theorem mem_iff_of_eqOn_finSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) {χ₁ χ₂ : L.Formula (M ⊕ Fin n)}
    (heq : ∀ b ∈ B, χ₁.Realize (Sum.elim id b) ↔ χ₂.Realize (Sum.elim id b)) :
    χ₁ ∈ q ↔ χ₂ ∈ q := by
  classical
  have step : ∀ {ψ₁ ψ₂ : L.Formula (M ⊕ Fin n)},
      (∀ b ∈ B, ψ₁.Realize (Sum.elim id b) → ψ₂.Realize (Sum.elim id b)) → ψ₁ ∈ q → ψ₂ ∈ q := by
    intro ψ₁ ψ₂ himp h1; by_contra h2
    have h2' : ∼ψ₂ ∈ q := (not_mem_iff_of_completeFinSatIn hq ψ₂).mpr h2
    obtain ⟨b, hbB, hb⟩ := hq.1 {ψ₁, ∼ψ₂} fun φ hφ ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hφ; rcases hφ with rfl | rfl <;> assumption
    exact (hb (∼ψ₂) (by simp)) (himp b hbB (hb ψ₁ (by simp)))
  exact ⟨step fun b hb ↦ (heq b hb).mp, step fun b hb ↦ (heq b hb).mpr⟩

private theorem relabel_relabel_mem_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) {α β : Type*} (f : α → β) (g : β → M)
    (χ : L.Formula (α ⊕ Fin n)) :
    (χ.relabel (Sum.map f id)).relabel (Sum.map g id) ∈ q ↔
      χ.relabel (Sum.map (g ∘ f) id) ∈ q := by
  refine mem_iff_of_eqOn_finSatIn hq fun b _ ↦ ?_
  simp only [Formula.realize_relabel]
  exact iff_of_eq (congrArg χ.Realize (by ext z; rcases z with _ | _ <;> rfl))

private theorem realize_chain_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) {S : Set M} {b : Fin n → M}
    (hb : ∀ χ : L.Formula (↥S ⊕ Fin n), χ.relabel (Sum.map Subtype.val id) ∈ q →
      χ.Realize (Sum.elim Subtype.val b))
    {γ : Type} (v : γ → M) (hv : ∀ u, v u ∈ S) (χ : L.Formula (γ ⊕ Fin n)) :
    χ.Realize (Sum.elim v b) ↔ χ.relabel (Sum.map v id) ∈ q := by
  let vS : γ → ↥S := fun u ↦ ⟨v u, hv u⟩
  let χS : L.Formula (↥S ⊕ Fin n) := χ.relabel (Sum.map vS id)
  have hrel := relabel_relabel_mem_iff hq vS Subtype.val χ
  have hrealS : χS.Realize (Sum.elim Subtype.val b) ↔ χ.Realize (Sum.elim v b) := by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg χ.Realize (by ext z; rcases z with _ | _ <;> rfl))
  refine ⟨fun hsat ↦ ?_, fun hmem ↦ hrealS.mp (hb χS (hrel.mpr hmem))⟩
  by_contra hnot
  have hneg : Formula.relabel (Sum.map Subtype.val id) (∼χS) ∈ q := by
    change ∼ (χS.relabel (Sum.map Subtype.val id)) ∈ q
    exact (not_mem_iff_of_completeFinSatIn hq _).mpr (mt hrel.mp hnot)
  exact (hb (∼χS) hneg) (hrealS.mpr hsat)

private theorem coheir_morley_indiscernible {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) {A : Set M} (hBA : ∀ b ∈ B, ∀ j, b j ∈ A)
    {N : ℕ} (c : Fin N → Fin n → M)
    (hc : ∀ (t : Fin N) {γ : Type} (v : γ → M),
      (∀ u, v u ∈ A ∨ ∃ s < t, ∃ j, v u = c s j) →
      ∀ χ : L.Formula (γ ⊕ Fin n),
        χ.Realize (Sum.elim v (c t)) ↔ χ.relabel (Sum.map v id) ∈ q) :
    ∀ (r : ℕ) {γ : Type} (v : γ → M), (∀ u, v u ∈ A) →
      ∀ (ψ : L.Formula (γ ⊕ (Fin r × Fin n))) (f g : Fin r → Fin N),
        StrictMono f → StrictMono g →
        (ψ.Realize (Sum.elim v (fun p ↦ c (f p.1) p.2)) ↔
          ψ.Realize (Sum.elim v (fun p ↦ c (g p.1) p.2))) := by
  intro r; induction r with
  | zero => intro _ _ _ _ f g _ _; rw [Subsingleton.elim f g]
  | succ r ih =>
    intro γ v hvA ψ f g hf hg
    let toSplit : γ ⊕ (Fin (r + 1) × Fin n) → (γ ⊕ (Fin r × Fin n)) ⊕ Fin n :=
      Sum.elim (fun u ↦ Sum.inl (Sum.inl u))
        (fun p ↦ Fin.lastCases (Sum.inr p.2) (fun p' ↦ Sum.inl (Sum.inr (p', p.2))) p.1)
    let ψ_s := ψ.relabel toSplit
    let vOf (h : Fin (r + 1) → Fin N) : γ ⊕ (Fin r × Fin n) → M :=
      Sum.elim v (fun p ↦ c (h p.1.castSucc) p.2)
    have hre : ∀ h, ψ.Realize (Sum.elim v (fun p ↦ c (h p.1) p.2)) ↔
        ψ_s.Realize (Sum.elim (vOf h) (c (h (Fin.last r)))) := fun h ↦ by
      rw [Formula.realize_relabel]
      refine iff_of_eq (congrArg ψ.Realize ?_)
      ext x
      rcases x with u | ⟨p, j⟩
      · rfl
      · refine Fin.lastCases ?_ (fun p' ↦ ?_) p <;> simp [toSplit, vOf]
    have hvOf : ∀ (h : Fin (r + 1) → Fin N), StrictMono h →
        ∀ u, vOf h u ∈ A ∨ ∃ s < h (Fin.last r), ∃ j, vOf h u = c s j := by
      rintro h hh (u | ⟨p, j⟩)
      · exact Or.inl (hvA u)
      · exact Or.inr ⟨h p.castSucc, hh (Fin.castSucc_lt_last p), j, rfl⟩
    rw [hre f, hre g, hc _ _ (hvOf f hf) ψ_s, hc _ _ (hvOf g hg) ψ_s]
    refine mem_iff_of_eqOn_finSatIn hq fun b hbB ↦ ?_
    let toB : γ ⊕ (Fin (r + 1) × Fin n) → (γ ⊕ Fin n) ⊕ (Fin r × Fin n) :=
      Sum.elim (fun u ↦ Sum.inl (Sum.inl u))
        (fun p ↦ Fin.lastCases (Sum.inl (Sum.inr p.2)) (fun p' ↦ Sum.inr (p', p.2)) p.1)
    let ψ_b := ψ.relabel toB
    have hstep : ∀ h, (ψ_s.relabel (Sum.map (vOf h) id)).Realize (Sum.elim id b) ↔
        ψ_b.Realize (Sum.elim (Sum.elim v b) (fun p ↦ c (h p.1.castSucc) p.2)) := fun h ↦ by
      simp only [ψ_s, ψ_b, Formula.realize_relabel]
      refine iff_of_eq (congrArg ψ.Realize ?_)
      ext x
      rcases x with u | ⟨p, j⟩
      · rfl
      · refine Fin.lastCases ?_ (fun p' ↦ ?_) p <;> simp [toSplit, toB, vOf]
    rw [hstep f, hstep g]
    exact ih (Sum.elim v b)
      (fun x ↦ match x with | Sum.inl u => hvA u | Sum.inr j => hBA b hbB j) ψ_b
      (fun p ↦ f p.castSucc) (fun p ↦ g p.castSucc)
      (fun _ _ h ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr h))
      (fun _ _ h ↦ hg (Fin.castSucc_lt_castSucc_iff.mpr h))

private theorem listConj_mem_of_completeFinSatIn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {B : Set (Fin n → M)} {q : Set (L.Formula (M ⊕ Fin n))}
    (hq : IsCompleteFinSatIn B q) (l : List (L.Formula (M ⊕ Fin n))) (hl : ∀ χ ∈ l, χ ∈ q) :
    listConj l ∈ q := by
  classical
  by_contra hnot
  have hneg := (not_mem_iff_of_completeFinSatIn hq (listConj l)).mpr hnot
  obtain ⟨b, _, hb⟩ := hq.1 (insert (∼ (listConj l)) l.toFinset) fun φ hφ ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset] at hφ
    rcases hφ with rfl | hmem
    · exact hneg
    · exact hl φ hmem
  exact (hb (∼ (listConj l)) (by simp)) ((realize_listConj l _).mpr fun χ hχ ↦ hb χ (by simp [hχ]))

end ChainsAndCoheirs

/-! ### 2. Distality Implies Strong Honest Definitions -/

section StrongHonestDefinition

private def combineTwoHonest {L : Language.{u, v}} {m n : ℕ} {M : Type w}
    (x₁ x₂ : Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) × (Fin (r + 1) → Fin n → M)) :
    Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) × (Fin (r + 1) → Fin n → M) :=
  let e : Fin (x₁.1 + 1) ⊕ Fin (x₂.1 + 1) ≃ Fin (x₁.1 + x₂.1 + 1 + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  ⟨x₁.1 + x₂.1 + 1,
    x₁.2.1.relabel (Sum.map id (Prod.map (fun i ↦ e (Sum.inl i)) id)) ⊓
      x₂.2.1.relabel (Sum.map id (Prod.map (fun i ↦ e (Sum.inr i)) id)),
    fun j ↦ Sum.elim x₁.2.2 x₂.2.2 (e.symm j)⟩

private theorem combineTwoHonest_spec {L : Language.{u, v}} {m n : ℕ} {M : Type w} [L.Structure M]
    (P : Set (Fin n → M))
    (x₁ x₂ : Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) × (Fin (r + 1) → Fin n → M)) :
    ((∀ j, x₁.2.2 j ∈ P) → (∀ j, x₂.2.2 j ∈ P) → ∀ j, (combineTwoHonest x₁ x₂).2.2 j ∈ P) ∧
    (∀ a : Fin m → M,
      (combineTwoHonest x₁ x₂).2.1.Realize
          (Sum.elim a fun q ↦ (combineTwoHonest x₁ x₂).2.2 q.1 q.2) ↔
      x₁.2.1.Realize (Sum.elim a fun q ↦ x₁.2.2 q.1 q.2) ∧
        x₂.2.1.Realize (Sum.elim a fun q ↦ x₂.2.2 q.1 q.2)) := by
  let e : Fin (x₁.1 + 1) ⊕ Fin (x₂.1 + 1) ≃ Fin (x₁.1 + x₂.1 + 1 + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨fun h1 h2 j ↦ ?_, fun a ↦ ?_⟩
  · change Sum.elim x₁.2.2 x₂.2.2 (e.symm j) ∈ P
    rcases e.symm j with j₁ | j₂
    · exact h1 j₁
    · exact h2 j₂
  · simp only [combineTwoHonest, Formula.realize_inf, Formula.realize_relabel]
    refine and_congr (iff_of_eq (congrArg _ ?_)) (iff_of_eq (congrArg _ ?_))
    · ext z; rcases z with _ | ⟨i, j⟩; · rfl
      simp
    · ext z; rcases z with _ | ⟨i, j⟩; · rfl
      simp

private theorem combineListHonest {L : Language.{u, v}} {m n : ℕ} {M : Type w} [L.Structure M]
    (P : Set (Fin n → M))
    (l : List (Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) × (Fin (r + 1) → Fin n → M)))
    (hl : l ≠ []) (hP : ∀ x ∈ l, ∀ j, x.2.2 j ∈ P) :
    ∃ (r : ℕ) (ψ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n))) (dBar : Fin (r + 1) → Fin n → M),
      (∀ j, dBar j ∈ P) ∧ ∀ a : Fin m → M,
        ψ.Realize (Sum.elim a fun q ↦ dBar q.1 q.2) ↔
        ∀ x ∈ l, x.2.1.Realize (Sum.elim a fun q ↦ x.2.2 q.1 q.2) := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x.1, x.2.1, x.2.2, hP x (by simp), fun _ ↦ by simp⟩
    | cons _ _ =>
      obtain ⟨r', ψ', d', hP', hiff'⟩ := ih (by simp) (fun z hz ↦ hP z (by simp [hz]))
      have hspec := combineTwoHonest_spec P x ⟨r', ψ', d'⟩
      refine ⟨(combineTwoHonest x ⟨r', ψ', d'⟩).1, (combineTwoHonest x ⟨r', ψ', d'⟩).2.1,
        (combineTwoHonest x ⟨r', ψ', d'⟩).2.2, hspec.1 (hP x (by simp)) hP', fun a ↦ ?_⟩
      rw [hspec.2 a, hiff' a]; simp

private theorem pullback_honest_formula {L : Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] (B : Set (Fin n → M))
    (M₁ : Type u₁) [(addPredLang L n).Structure M₁]
    (e₁ : @ElementaryEmbedding (addPredLang L n) M M₁ (addPredStruct L M B) _)
    (a : Fin m → M) (r : ℕ) (ψ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)))
    (dBar₁ : Fin (r + 1) → Fin n → M₁) (hdP : ∀ j, dBar₁ j ∈ addPredSet L M₁)
    (hψa : @Formula.Realize L M₁ ((addPredLHom L n).reduct M₁) _ ψ
      (Sum.elim (e₁ ∘ a) fun q ↦ dBar₁ q.1 q.2))
    (himp : ∀ b ∈ B, ∀ x : Fin m → M₁,
      @Formula.Realize L M₁ ((addPredLHom L n).reduct M₁) _ ψ
        (Sum.elim x fun q ↦ dBar₁ q.1 q.2) →
      (@Formula.Realize L M₁ ((addPredLHom L n).reduct M₁) _ φ (Sum.elim x (e₁ ∘ b)) ↔
        @Formula.Realize L M₁ ((addPredLHom L n).reduct M₁) _ φ (Sum.elim (e₁ ∘ a) (e₁ ∘ b))))
    (B₀ : Finset (Fin n → M)) (hB₀ : ∀ b ∈ B₀, b ∈ B) :
    ∃ dBar : Fin (r + 1) → Fin n → M, (∀ j, dBar j ∈ B) ∧
      ψ.Realize (Sum.elim a fun q ↦ dBar q.1 q.2) ∧
      ∀ (x : Fin m → M), ψ.Realize (Sum.elim x fun q ↦ dBar q.1 q.2) →
        ∀ b ∈ B₀, φ.Realize (Sum.elim x b) ↔ φ.Realize (Sum.elim a b) := by
  classical
  let _ : L.Structure M₁ := (addPredLHom L n).reduct M₁
  have _ : (addPredLHom L n).IsExpansionOn M₁ := LHom.isExpansionOn_reduct (addPredLHom L n) M₁
  let k := B₀.card; let bList : Fin k → Fin n → M := fun i ↦ (B₀.equivFin.symm i).1
  let Γ := Fin m ⊕ (Fin k × Fin n); let D := (r + 1) * n
  let eD : Fin (r + 1) × Fin n ≃ Fin D := finProdFinEquiv
  let predAtom (j : Fin (r + 1)) : (addPredLang L n).Formula (Γ ⊕ Fin D) :=
    (addPredSymb L n).boundedFormula fun u : Fin n ↦ Term.var (Sum.inl (Sum.inr (eD (j, u))))
  let ψP : (addPredLang L n).Formula (Γ ⊕ Fin D) :=
    ((addPredLHom L n).onFormula ψ).relabel (Sum.map Sum.inl eD)
  let guardBody (i : Fin k) : (addPredLang L n).Formula ((Γ ⊕ Fin D) ⊕ Fin m) :=
    ((addPredLHom L n).onFormula ψ).relabel
        (Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inr (eD q)))) ⟹
      (((addPredLHom L n).onFormula φ).relabel
          (Sum.elim Sum.inr (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u))))) ⇔
        ((addPredLHom L n).onFormula φ).relabel
          (Sum.elim (fun u ↦ Sum.inl (Sum.inl (Sum.inl u)))
            (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u))))))
  let body : (addPredLang L n).Formula (Γ ⊕ Fin D) :=
    listConj (List.ofFn predAtom) ⊓ (ψP ⊓ listConj (List.ofFn fun i ↦
      forallTuple (BoundedFormula.relabel (id : (Γ ⊕ Fin D) ⊕ Fin m → _) (guardBody i))))
  let Ξ : (addPredLang L n).Formula Γ :=
    existsTuple (BoundedFormula.relabel (id : Γ ⊕ Fin D → _) body)
  let v : Γ → M := Sum.elim a (fun p ↦ bList p.1 p.2)
  have hΞ₁ : Ξ.Realize (e₁ ∘ v) := by
    rw [realize_existsTuple]
    let dFlat : Fin D → M₁ := fun idx ↦ dBar₁ (eD.symm idx).1 (eD.symm idx).2
    refine ⟨dFlat, (realize_relabel_id _ _ _).mpr ?_⟩
    simp only [body, Formula.realize_inf, realize_listConj, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun j ↦ ?_, ?_, fun i ↦ (realize_forallTuple _ _).mpr fun (x : Fin m → M₁) ↦ ?_⟩
    · simpa [predAtom, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
        dFlat, addPredSet] using hdP j
    · rw [Formula.realize_relabel, LHom.realize_onFormula]
      refine iff_of_eq (congrArg ψ.Realize ?_) |>.mpr hψa
      ext z
      rcases z with _ | ⟨_, _⟩
      · rfl
      · simp [dFlat]
    · rw [realize_relabel_id]
      simp only [guardBody, Formula.realize_imp, Formula.realize_iff, Formula.realize_relabel,
        LHom.realize_onFormula]
      have h1 : Sum.elim (Sum.elim (e₁ ∘ v) dFlat) x ∘
          Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inr (eD q))) =
          Sum.elim x fun q ↦ dBar₁ q.1 q.2 := by ext z; rcases z with _ | _ <;> simp [dFlat]
      have h2 : Sum.elim (Sum.elim (e₁ ∘ v) dFlat) x ∘
          Sum.elim Sum.inr (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u)))) =
          Sum.elim x (e₁ ∘ bList i) := by ext z; rcases z with _ | _ <;> simp [v]
      have h3 : Sum.elim (Sum.elim (e₁ ∘ v) dFlat) x ∘
          Sum.elim (fun u ↦ Sum.inl (Sum.inl (Sum.inl u)))
            (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u)))) =
          Sum.elim (e₁ ∘ a) (e₁ ∘ bList i) := by ext z; rcases z with _ | _ <;> simp [v]
      rw [h1, h2, h3]
      exact himp (bList i) (hB₀ (bList i) (B₀.equivFin.symm i).2) x
  let _ : (addPredLang L n).Structure M := addPredStruct L M B
  have _ : (addPredLHom L n).IsExpansionOn M := addPredLHom_isExpansionOn L M B
  obtain ⟨dFlat, hdFlat⟩ := (realize_existsTuple _ _).mp ((e₁.map_formula Ξ v).mp hΞ₁)
  rw [realize_relabel_id] at hdFlat
  simp only [body, Formula.realize_inf, realize_listConj, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff] at hdFlat
  refine ⟨fun j u ↦ dFlat (eD (j, u)), fun j ↦ hdFlat.1 j, ?_, fun x hx b hb ↦ ?_⟩
  · have hψ' := hdFlat.2.1; rw [Formula.realize_relabel, LHom.realize_onFormula] at hψ'
    convert hψ' using 1; ext z; rcases z with _ | _ <;> rfl
  · let i : Fin k := B₀.equivFin ⟨b, hb⟩
    have hbi : bList i = b := by simp [bList, i]
    have hgx := (realize_relabel_id _ _ _).mp ((realize_forallTuple _ _).mp (hdFlat.2.2 i) x)
    simp only [guardBody, Formula.realize_imp, Formula.realize_iff, Formula.realize_relabel,
      LHom.realize_onFormula] at hgx
    have h1 : Sum.elim (Sum.elim v dFlat) x ∘
        Sum.elim Sum.inr (fun q ↦ Sum.inl (Sum.inr (eD q))) =
        Sum.elim x fun q ↦ dFlat (eD q) := by ext z; rcases z with _ | _ <;> rfl
    have h2 : Sum.elim (Sum.elim v dFlat) x ∘
        Sum.elim Sum.inr (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u)))) = Sum.elim x b := by
      ext z; rcases z with _ | _ <;> simp [v, hbi]
    have h3 : Sum.elim (Sum.elim v dFlat) x ∘
        Sum.elim (fun u ↦ Sum.inl (Sum.inl (Sum.inl u)))
          (fun u ↦ Sum.inl (Sum.inl (Sum.inr (i, u)))) = Sum.elim a b := by
      ext z; rcases z with _ | _ <;> simp [v, hbi]
    rw [h1, h2, h3] at hgx; exact hgx hx

/-- In every model of a distal theory, for any partitioned formula `φ(x; y)`, any nonempty set `B`
of `n`-tuples, and any `m`-tuple `a`, there exists a single formula `ψ(x; d̄)` witnessing strong
honest definitions of the `φ`-type of `a` over every nonempty finite subset `B₀ ⊆ B`. -/
theorem exists_strongHonestDef_formula_of_isDistal {L : Language.{u, v}} {T : L.Theory}
    (hdist : T.IsDistal) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    (M : Type w) [L.Structure M] [Nonempty M] (hMT : M ⊨ T)
    (B : Set (Fin n → M)) (hB : B.Nonempty) (a : Fin m → M) :
    ∃ (r : ℕ) (ψ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n))),
      ∀ (B₀ : Finset (Fin n → M)), B₀.Nonempty → (∀ b ∈ B₀, b ∈ B) →
        ∃ dBar : Fin (r + 1) → Fin n → M, (∀ j, dBar j ∈ B) ∧
          ψ.Realize (Sum.elim a (fun q ↦ dBar q.1 q.2)) ∧
          ∀ (x : Fin m → M), ψ.Realize (Sum.elim x (fun q ↦ dBar q.1 q.2)) →
            ∀ b ∈ B₀, φ.Realize (Sum.elim x b) ↔ φ.Realize (Sum.elim a b) := by
  classical
  let L_P := addPredLang L n; let M₀ := ULift.{max u v} M
  let sM_P : L_P.Structure M := addPredStruct L M B
  have hexpM : (addPredLHom L n).IsExpansionOn M := addPredLHom_isExpansionOn L M B
  let sM₀_P : L_P.Structure M₀ :=
    { funMap := fun f x ↦ ULift.up (@Structure.funMap L_P M sM_P _ f (ULift.down ∘ x))
      RelMap := fun r x ↦ @Structure.RelMap L_P M sM_P _ r (ULift.down ∘ x) }
  have _ : Nonempty M₀ := ⟨ULift.up (Classical.arbitrary M)⟩
  let eLift : @Equiv L_P M M₀ sM_P sM₀_P :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_fun' := fun _ _ ↦ rfl, map_rel' := fun _ _ ↦ Iff.rfl }
  obtain ⟨M₁, sM₁_P, e₁₀, S₁, hS₁_base, hS₁_mono, hS₁_real⟩ :=
    @exists_omega_chain_limit.{u, v, w} L_P n M₀ sM₀_P _
  let e₁ : @ElementaryEmbedding L_P M M₁ sM_P sM₁_P := e₁₀.comp eLift.toElementaryEmbedding
  let sM₁_L : L.Structure M₁ := (addPredLHom L n).reduct M₁
  have hexpM₁ : (addPredLHom L n).IsExpansionOn M₁ := LHom.isExpansionOn_reduct (addPredLHom L n) M₁
  let P₁ : Set (Fin n → M₁) := addPredSet L M₁
  let a₁ : Fin m → M₁ := e₁ ∘ a
  let B₁ : Set (Fin n → M₁) := (fun b : Fin n → M ↦ e₁ ∘ b) '' B
  have hB₁_ne : B₁.Nonempty := hB.image _
  have hB₁_sub : B₁ ⊆ P₁ := by
    rintro _ ⟨b, hb, rfl⟩
    exact (StrongHomClass.map_rel e₁ (addPredSymb L n) b).mpr hb
  have hS₁_range : Set.range e₁ ⊆ S₁ 0 := by rintro _ ⟨x, rfl⟩; exact hS₁_base ⟨ULift.up x, rfl⟩
  by_cases hex : ∃ (r : ℕ) (ψ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)))
      (dBar : Fin (r + 1) → Fin n → M₁), (∀ j, dBar j ∈ P₁) ∧
      ψ.Realize (Sum.elim a₁ fun q ↦ dBar q.1 q.2) ∧
      ∀ b ∈ B, ∀ x : Fin m → M₁, ψ.Realize (Sum.elim x fun q ↦ dBar q.1 q.2) →
        (φ.Realize (Sum.elim x (e₁ ∘ b)) ↔ φ.Realize (Sum.elim a₁ (e₁ ∘ b)))
  · obtain ⟨r, ψ, dBar₁, hdP, hψa, himp⟩ := hex
    exact ⟨r, ψ, fun B₀ _ hB₀ ↦
      pullback_honest_formula φ M B M₁ e₁ a r ψ dBar₁ hdP hψa himp B₀ hB₀⟩
  exfalso
  -- Step 1: Compactness in FS(B₁, M₁) produces a single complete B₁-finitely-satisfiable type q.
  have hq_exists : ∃ q : Set (L.Formula (M₁ ⊕ Fin n)), IsCompleteFinSatIn B₁ q ∧
      ∀ (r : ℕ) (θ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n))) (dBar : Fin (r + 1) → Fin n → M₁),
        (∀ j, dBar j ∈ P₁) → θ.Realize (Sum.elim a₁ fun q ↦ dBar q.1 q.2) →
        ∀ χ ∈ q, ∃ (x' : Fin m → M₁) (y : Fin n → M₁),
          y ∈ P₁ ∧ θ.Realize (Sum.elim x' fun q ↦ dBar q.1 q.2) ∧ χ.Realize (Sum.elim id y) ∧
          ¬ (φ.Realize (Sum.elim x' y) ↔ φ.Realize (Sum.elim a₁ y)) := by
    by_contra hnoq; push Not at hnoq
    let FS := { q : Set (L.Formula (M₁ ⊕ Fin n)) // IsCompleteFinSatIn B₁ q }
    let rOf (q : FS) := (hnoq q.1 q.2).choose
    let θOf (q : FS) := (hnoq q.1 q.2).choose_spec.choose
    let dOf (q : FS) := (hnoq q.1 q.2).choose_spec.choose_spec.choose
    let χOf (q : FS) := (hnoq q.1 q.2).choose_spec.choose_spec.choose_spec.2.2.choose
    have hnotfs : ¬ IsFinSatIn B₁ (Set.range fun q : FS ↦ ∼ (χOf q)) := fun hfs ↦ by
      obtain ⟨q₀, hnegq₀, hq₀comp⟩ := exists_complete_finSatIn hfs
      exact ((not_mem_iff_of_completeFinSatIn hq₀comp _).mp (hnegq₀ ⟨⟨q₀, hq₀comp⟩, rfl⟩))
        (hnoq q₀ hq₀comp).choose_spec.choose_spec.choose_spec.2.2.choose_spec.1
    unfold IsFinSatIn at hnotfs; push Not at hnotfs
    obtain ⟨Δ, hΔsub, hΔcov⟩ := hnotfs
    have hΔne : Δ.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      obtain ⟨b₀, hb₀⟩ := hB₁_ne; obtain ⟨ψ, hψ, _⟩ := hΔcov b₀ hb₀; simp [h] at hψ
    let itemOf (χ : { ψ // ψ ∈ Δ }) :
        Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) × (Fin (r + 1) → Fin n → M₁) :=
      let q : FS := (hΔsub χ.2).choose; ⟨rOf q, θOf q, dOf q⟩
    let l := Δ.attach.toList.map itemOf
    have hlne : l ≠ [] := fun h ↦ by
      obtain ⟨ψ, hψ⟩ := hΔne
      have : (⟨ψ, hψ⟩ : { ψ // ψ ∈ Δ }) ∈ Δ.attach.toList := by simp
      simp [List.map_eq_nil_iff.mp h] at this
    obtain ⟨r, ψ, dBar, hdP, hψ_iff⟩ := combineListHonest P₁ l hlne fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨χ, _, rfl⟩
      exact (hnoq _ (hΔsub χ.2).choose.2).choose_spec.choose_spec.choose_spec.1
    refine hex ⟨r, ψ, dBar, hdP, (hψ_iff a₁).mpr fun x hx ↦ ?_, fun b hbB x hx ↦ ?_⟩
    · rcases List.mem_map.mp hx with ⟨χ, _, rfl⟩
      exact (hnoq _ (hΔsub χ.2).choose.2).choose_spec.choose_spec.choose_spec.2.1
    · obtain ⟨ξ, hξΔ, hξnot⟩ := hΔcov (e₁ ∘ b) ⟨b, hbB, rfl⟩
      let q : FS := (hΔsub hξΔ).choose
      have hχb : (χOf q).Realize (Sum.elim id (e₁ ∘ b)) := by
        rw [← (hΔsub hξΔ).choose_spec, Formula.realize_not, not_not] at hξnot; exact hξnot
      have hθx := (hψ_iff x).mp hx _ (List.mem_map.mpr
        ⟨⟨ξ, hξΔ⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      exact (hnoq q.1 q.2).choose_spec.choose_spec.choose_spec.2.2.choose_spec.2 x (e₁ ∘ b)
        (hB₁_sub ⟨b, hbB, rfl⟩) hθx hχb
  obtain ⟨q, hq_comp, hq_wit⟩ := hq_exists
  -- Step 2: Realize (a', bStar) in an L_P-elementary extension M₂ ⪰ M₁.
  have _ : Nonempty M₁ := ⟨e₁ (Classical.arbitrary M)⟩
  obtain ⟨M₂, sM₂_P, e₂, he₂_real⟩ :=
    @exists_elemEmb_realize_all_types.{u, v, w} L_P (Fin m ⊕ Fin n) M₁ sM₁_P _
  let sM₂_L : L.Structure M₂ := (addPredLHom L n).reduct M₂
  have _ : (addPredLHom L n).IsExpansionOn M₂ := LHom.isExpansionOn_reduct (addPredLHom L n) M₂
  let ΦA : Set (L_P.Formula (M₁ ⊕ (Fin m ⊕ Fin n))) :=
    { ψ | ∃ (r : ℕ) (θ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)))
        (dBar : Fin (r + 1) → Fin n → M₁), (∀ j, dBar j ∈ P₁) ∧
        θ.Realize (Sum.elim a₁ fun p ↦ dBar p.1 p.2) ∧
        ψ = ((addPredLHom L n).onFormula θ).relabel
          (Sum.elim (fun u ↦ Sum.inr (Sum.inl u)) (fun p ↦ Sum.inl (dBar p.1 p.2))) }
  let ΦB : Set (L_P.Formula (M₁ ⊕ (Fin m ⊕ Fin n))) :=
    { ψ | ∃ χ ∈ q, ψ = ((addPredLHom L n).onFormula χ).relabel (Sum.map id Sum.inr) }
  let φP_pred : L_P.Formula (M₁ ⊕ (Fin m ⊕ Fin n)) :=
    (addPredSymb L n).boundedFormula fun j : Fin n ↦ Term.var (Sum.inl (Sum.inr (Sum.inr j)))
  let φDiff : L_P.Formula (M₁ ⊕ (Fin m ⊕ Fin n)) :=
    ∼ (((addPredLHom L n).onFormula φ).relabel
        (Sum.elim (fun u ↦ Sum.inr (Sum.inl u)) (fun j ↦ Sum.inr (Sum.inr j))) ⇔
      ((addPredLHom L n).onFormula φ).relabel
        (Sum.elim (fun u ↦ Sum.inl (a₁ u)) (fun j ↦ Sum.inr (Sum.inr j))))
  let Φ := (ΦA ∪ ΦB) ∪ {φP_pred, φDiff}
  have hΦ_fs : @IsFinSatType L_P M₁ sM₁_P (Fin m ⊕ Fin n) Φ := by
    intro Δ hΔ
    let ΔA := Δ.filter fun ψ ↦ ψ ∈ ΦA; let ΔB := Δ.filter fun ψ ↦ ψ ∈ ΦB
    obtain ⟨b₀, hb₀⟩ := hB₁_ne
    let trivItem : Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) ×
        (Fin (r + 1) → Fin n → M₁) := ⟨0, ⊤, fun _ ↦ b₀⟩
    let itemA (ψ : { ξ // ξ ∈ ΔA }) : Σ r : ℕ, L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)) ×
        (Fin (r + 1) → Fin n → M₁) :=
      have hA := (Finset.mem_filter.mp ψ.2).2
      ⟨hA.choose, hA.choose_spec.choose, hA.choose_spec.choose_spec.choose⟩
    let lA := trivItem :: ΔA.attach.toList.map itemA
    obtain ⟨rA, θA, dA, hdA_P, hθA_iff⟩ :=
      combineListHonest P₁ lA (List.cons_ne_nil _ _) fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact fun _ ↦ hB₁_sub hb₀
      · rcases List.mem_map.mp hz' with ⟨ψ, _, rfl⟩
        exact (Finset.mem_filter.mp ψ.2).2.choose_spec.choose_spec.choose_spec.1
    have hθA_a : θA.Realize (Sum.elim a₁ fun p ↦ dA p.1 p.2) := (hθA_iff a₁).mpr fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Formula.realize_top.mpr trivial
      · rcases List.mem_map.mp hz' with ⟨ψ, _, rfl⟩
        exact (Finset.mem_filter.mp ψ.2).2.choose_spec.choose_spec.choose_spec.2.1
    let lB := ΔB.attach.toList.map fun ψ ↦ (Finset.mem_filter.mp ψ.2).2.choose
    have hconjB : listConj lB ∈ q := listConj_mem_of_completeFinSatIn hq_comp lB fun χ hχ ↦ by
      rcases List.mem_map.mp hχ with ⟨ψ, _, rfl⟩; exact (Finset.mem_filter.mp ψ.2).2.choose_spec.1
    obtain ⟨x', y, hyP, hθAx', hconjBy, hdiff⟩ := hq_wit rA θA dA hdA_P hθA_a _ hconjB
    refine ⟨Sum.elim x' y, fun ψ hψΔ ↦ ?_⟩
    rcases hΔ hψΔ with (hA | hB') | (rfl | rfl)
    · have hψA : ψ ∈ ΔA := Finset.mem_filter.mpr ⟨hψΔ, hA⟩
      have hθx' := (hθA_iff x').mp hθAx' _ (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨⟨ψ, hψA⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))
      rw [hA.choose_spec.choose_spec.choose_spec.2.2, Formula.realize_relabel,
        LHom.realize_onFormula]
      convert hθx' using 1; ext z; rcases z with _ | _ <;> rfl
    · have hψB : ψ ∈ ΔB := Finset.mem_filter.mpr ⟨hψΔ, hB'⟩
      have hχy := (realize_listConj lB (Sum.elim id y)).mp hconjBy _ (List.mem_map.mpr
        ⟨⟨ψ, hψB⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      rw [hB'.choose_spec.2, Formula.realize_relabel, LHom.realize_onFormula]
      convert hχy using 1; ext z; rcases z with _ | _ <;> rfl
    · exact hyP
    · simp only [φDiff, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
        LHom.realize_onFormula]
      convert hdiff using 3 <;> (ext z; rcases z with _ | _ <;> rfl)
  obtain ⟨ab, hab⟩ := he₂_real Φ hΦ_fs
  let a' : Fin m → M₂ := fun u ↦ ab (Sum.inl u)
  let bStar : Fin n → M₂ := fun j ↦ ab (Sum.inr j)
  let e₂_L : @ElementaryEmbedding L M₁ M₂ sM₁_L sM₂_L :=
    { toFun := e₂
      map_formula' := fun {k} ψ w ↦ by
        rw [← LHom.realize_onFormula (addPredLHom L n) ψ (M := M₂),
          ← LHom.realize_onFormula (addPredLHom L n) ψ (M := M₁)]
        exact e₂.map_formula ((addPredLHom L n).onFormula ψ) w }
  let e₁_L : @ElementaryEmbedding L M M₁ _ sM₁_L :=
    { toFun := e₁
      map_formula' := fun {k} ψ w ↦ by
        have _ : (addPredLHom L n).IsExpansionOn M := hexpM
        rw [← LHom.realize_onFormula (addPredLHom L n) ψ (M := M₁),
          ← LHom.realize_onFormula (addPredLHom L n) ψ (M := M)]
        exact e₁.map_formula ((addPredLHom L n).onFormula ψ) w }
  have ha'_eq_a₁ : ∀ (r : ℕ) (θ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)))
      (dBar : Fin (r + 1) → Fin n → M₁), (∀ j, dBar j ∈ P₁) →
      (θ.Realize (Sum.elim a' fun p ↦ e₂ (dBar p.1 p.2)) ↔
        θ.Realize (Sum.elim (e₂ ∘ a₁) fun p ↦ e₂ (dBar p.1 p.2))) := by
    have hdir : ∀ (r : ℕ) (θ : L.Formula (Fin m ⊕ (Fin (r + 1) × Fin n)))
        (dBar : Fin (r + 1) → Fin n → M₁), (∀ j, dBar j ∈ P₁) →
        θ.Realize (Sum.elim a₁ fun p ↦ dBar p.1 p.2) →
        θ.Realize (Sum.elim a' fun p ↦ e₂ (dBar p.1 p.2)) := fun r θ dBar hdP hθa ↦ by
      have hsat := hab _ (Or.inl (Or.inl ⟨r, θ, dBar, hdP, hθa, rfl⟩))
      rw [Formula.realize_relabel, LHom.realize_onFormula] at hsat
      convert hsat using 1; ext z; rcases z with _ | _ <;> rfl
    intro r θ dBar hdP
    have hcomp : Sum.elim (e₂ ∘ a₁) (fun p : Fin (r + 1) × Fin n ↦ e₂ (dBar p.1 p.2)) =
        e₂_L ∘ Sum.elim a₁ (fun p : Fin (r + 1) × Fin n ↦ dBar p.1 p.2) := by
      ext z; rcases z with _ | _ <;> rfl
    rw [hcomp, e₂_L.map_formula]
    refine ⟨fun h' ↦ ?_, hdir r θ dBar hdP⟩
    by_contra hnot; exact (hdir r (∼θ) dBar hdP hnot) h'
  have hbStar_q : ∀ χ : L.Formula (M₁ ⊕ Fin n), χ.Realize (Sum.elim e₂ bStar) ↔ χ ∈ q := by
    have himp : ∀ χ ∈ q, χ.Realize (Sum.elim e₂ bStar) := fun χ hχ ↦ by
      have hsat := hab _ (Or.inl (Or.inr ⟨χ, hχ, rfl⟩))
      rw [Formula.realize_relabel, LHom.realize_onFormula] at hsat
      convert hsat using 1; ext z; rcases z with _ | _ <;> rfl
    intro χ; refine ⟨fun hsat ↦ ?_, himp χ⟩
    by_contra hnot; exact (himp (∼χ) ((not_mem_iff_of_completeFinSatIn hq_comp χ).mpr hnot)) hsat
  have hdiff_M₂ : ¬ (φ.Realize (Sum.elim a' bStar) ↔ φ.Realize (Sum.elim (e₂ ∘ a₁) bStar)) := by
    have hsat := hab φDiff (Or.inr (Or.inr rfl))
    simp only [φDiff, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
      LHom.realize_onFormula] at hsat
    convert hsat using 3 <;> (ext z; rcases z with _ | _ <;> rfl)
  -- Step 3: Build L-omega-chain M₃ ⪰ M₂, extend q to q_∞, and apply compactness criterion.
  have _ : Nonempty M₂ := ⟨e₂ (Classical.arbitrary M₁)⟩
  obtain ⟨M₃, sM₃_L, e₃, S₃, hS₃_base, hS₃_mono, hS₃_real⟩ :=
    @exists_omega_chain_limit.{u, v, w} L n M₂ sM₂_L _
  have _ : Nonempty M₃ := ⟨e₃ (Classical.arbitrary M₂)⟩
  let e₂₃ : @ElementaryEmbedding L M₁ M₃ sM₁_L sM₃_L := e₃.comp e₂_L
  have hM₃T : M₃ ⊨ T := (Theory.model_iff T).mpr fun τ hτ ↦
    ((e₂₃.comp e₁_L).map_sentence τ).mp ((Theory.model_iff T).mp hMT τ hτ)
  let B₃ : Set (Fin n → M₃) := (fun b : Fin n → M₁ ↦ e₂₃ ∘ b) '' B₁
  let q_push : Set (L.Formula (M₃ ⊕ Fin n)) :=
    (fun χ : L.Formula (M₁ ⊕ Fin n) ↦ χ.relabel (Sum.map e₂₃ id)) '' q
  obtain ⟨q_inf, hq_sub, hq_inf_comp⟩ :=
      exists_complete_finSatIn (B := B₃) (p₀ := q_push) fun Δ hΔ ↦ by
    obtain ⟨b, hbB₁, hbΔ₁⟩ := hq_comp.1 (Δ.attach.image fun ξ ↦ (hΔ ξ.2).choose) fun χ hχ ↦ by
      rcases Finset.mem_image.mp hχ with ⟨ξ, _, rfl⟩; exact (hΔ ξ.2).choose_spec.1
    refine ⟨e₂₃ ∘ b, ⟨b, hbB₁, rfl⟩, fun ξ hξΔ ↦ ?_⟩
    rw [← (hΔ hξΔ).choose_spec.2, Formula.realize_relabel]
    rw [show Sum.elim id (e₂₃ ∘ b) ∘ Sum.map e₂₃ id = e₂₃ ∘ Sum.elim id b by
      ext z; rcases z with _ | _ <;> rfl, e₂₃.map_formula]
    exact hbΔ₁ _ (Finset.mem_image.mpr ⟨⟨ξ, hξΔ⟩, Finset.mem_attach _ _, rfl⟩)
  have hq_ext : ∀ χ : L.Formula (M₁ ⊕ Fin n), χ.relabel (Sum.map e₂₃ id) ∈ q_inf ↔ χ ∈ q := fun χ ↦
    ⟨fun hmem ↦ by
      by_contra hnot
      have hneg : Formula.relabel (Sum.map e₂₃ id) (∼χ) ∈ q_inf :=
        hq_sub ⟨∼χ, (not_mem_iff_of_completeFinSatIn hq_comp χ).mpr hnot, rfl⟩
      exact ((not_mem_iff_of_completeFinSatIn hq_inf_comp _).mp hneg) hmem,
     fun hmem ↦ hq_sub ⟨χ, hmem, rfl⟩⟩
  refine not_isDistal_of_finiteCut.{u, v, max u v w} φ.opp (fun k _ _ ↦ ?_) hdist
  -- Build b_left : Fin k → Fin n → M₁ and b_right : Fin k → Fin n → M₃ directly from S₁ / S₃.
  have hbl_ex : ∀ t : ℕ, ∃ bt : Fin n → M₁, (bt ∈ P₁ ∧ ∀ j, bt j ∈ S₁ (t + 1)) ∧
      ∀ χ : L.Formula (↥(S₁ t) ⊕ Fin n),
        χ.relabel (Sum.map Subtype.val id) ∈ q → χ.Realize (Sum.elim Subtype.val bt) := fun t ↦ by
    let p_t : Set (L_P.Formula (↥(S₁ t) ⊕ Fin n)) :=
      insert ((addPredSymb L n).boundedFormula fun j ↦ Term.var (Sum.inl (Sum.inr j)))
        { ((addPredLHom L n).onFormula χ) |
          (χ : L.Formula (↥(S₁ t) ⊕ Fin n)) (_ : χ.relabel (Sum.map Subtype.val id) ∈ q) }
    obtain ⟨bt, hbt_S, hbt_sat⟩ := hS₁_real t p_t fun Δ hΔ ↦ by
      let ΔL := Δ.filter fun ψ ↦ ∃ χ : L.Formula (↥(S₁ t) ⊕ Fin n),
        χ.relabel (Sum.map Subtype.val id) ∈ q ∧ (addPredLHom L n).onFormula χ = ψ
      obtain ⟨b, hbB₁, hbΔq⟩ := hq_comp.1
        (ΔL.attach.image fun ψ ↦
          ((Finset.mem_filter.mp ψ.2).2.choose).relabel (Sum.map Subtype.val id))
        fun ξ hξ ↦ by
          rcases Finset.mem_image.mp hξ with ⟨ψ, _, rfl⟩
          exact (Finset.mem_filter.mp ψ.2).2.choose_spec.1
      refine ⟨b, fun ψ hψΔ ↦ ?_⟩
      rcases hΔ hψΔ with rfl | ⟨χ, hχq, rfl⟩
      · exact hB₁_sub hbB₁
      · have hψL : (addPredLHom L n).onFormula χ ∈ ΔL := Finset.mem_filter.mpr ⟨hψΔ, χ, hχq, rfl⟩
        have hsat := hbΔq _ (Finset.mem_image.mpr ⟨⟨_, hψL⟩, Finset.mem_attach _ _, rfl⟩)
        rw [Formula.realize_relabel, show Sum.elim id b ∘ Sum.map (Subtype.val : ↥(S₁ t) → M₁) id =
          Sum.elim Subtype.val b by ext z; rcases z with _ | _ <;> rfl,
          ← LHom.realize_onFormula (addPredLHom L n) _ (M := M₁),
          (Finset.mem_filter.mp hψL).2.choose_spec.2] at hsat
        exact hsat
    exact ⟨bt, ⟨hbt_sat _ (Set.mem_insert _ _), hbt_S⟩, fun χ hχq ↦
      (LHom.realize_onFormula (addPredLHom L n) χ).mp
        (hbt_sat _ (Set.mem_insert_of_mem _ ⟨χ, hχq, rfl⟩))⟩
  have hbr_ex : ∀ t : ℕ, ∃ bt : Fin n → M₃, (∀ j, bt j ∈ S₃ (t + 1)) ∧
      ∀ χ : L.Formula (↥(S₃ t) ⊕ Fin n),
        χ.relabel (Sum.map Subtype.val id) ∈ q_inf → χ.Realize (Sum.elim Subtype.val bt) := fun t ↦
    hS₃_real t { χ | χ.relabel (Sum.map Subtype.val id) ∈ q_inf } fun Δ hΔ ↦ by
      obtain ⟨b, _, hbΔq⟩ := hq_inf_comp.1 (Δ.image fun χ ↦ χ.relabel (Sum.map Subtype.val id))
        fun ξ hξ ↦ by rcases Finset.mem_image.mp hξ with ⟨χ, hχ, rfl⟩; exact hΔ hχ
      refine ⟨b, fun χ hχ ↦ ?_⟩
      have hsat := hbΔq _ (Finset.mem_image_of_mem _ hχ)
      rw [Formula.realize_relabel] at hsat
      convert hsat using 1; ext z; rcases z with _ | _ <;> rfl
  let b_left (i : Fin k) : Fin n → M₁ := (hbl_ex i.1).choose
  let b_right (i : Fin k) : Fin n → M₃ := (hbr_ex i.1).choose
  have hbl_mem (i : Fin k) := (hbl_ex i.1).choose_spec.1
  have hbl_real_q (i : Fin k) {γ : Type} (v : γ → M₁) (hv : ∀ u, v u ∈ S₁ i.1) :=
    realize_chain_iff hq_comp (hbl_ex i.1).choose_spec.2 v hv
  have hbr_mem (i : Fin k) := (hbr_ex i.1).choose_spec.1
  have hbr_real_q (i : Fin k) {γ : Type} (v : γ → M₃) (hv : ∀ u, v u ∈ S₃ i.1) :=
    realize_chain_iff hq_inf_comp (hbr_ex i.1).choose_spec.2 v hv
  have hS₁_le : ∀ {i j : ℕ}, i ≤ j → S₁ i ⊆ S₁ j := fun hij ↦ by
    induction hij with | refl => exact subset_rfl | step _ ih => exact ih.trans (hS₁_mono _)
  have hS₃_le : ∀ {i j : ℕ}, i ≤ j → S₃ i ⊆ S₃ j := fun hij ↦ by
    induction hij with | refl => exact subset_rfl | step _ ih => exact ih.trans (hS₃_mono _)
  let seq : Fin (2 * k + 1) → Fin n → M₃ := fun i ↦
    if h1 : i.1 < k then e₂₃ ∘ b_left ⟨i.1, h1⟩
    else if h2 : i.1 = k then e₃ ∘ bStar else b_right ⟨i.1 - k - 1, by omega⟩
  let a'₃ : Fin m → M₃ := e₃ ∘ a'
  let B₃_coords : Set M₃ := { x | ∃ b ∈ B₃, ∃ j, x = b j }
  -- Claim A: seq is L-indiscernible over B₃_coords (hence over ∅).
  have hseq_ind := coheir_morley_indiscernible (A := B₃_coords) hq_inf_comp
    (fun b hb j ↦ ⟨b, hb, j, rfl⟩) seq fun t γ v hv χ ↦ by
    by_cases h1 : t.1 < k
    · have hvM₁ : ∀ u, ∃ y ∈ S₁ t.1, e₂₃ y = v u := fun u ↦ by
        rcases hv u with ⟨_, ⟨_, ⟨b, _, rfl⟩, rfl⟩, j, hvEq⟩ | ⟨s, hst, j, hvEq⟩
        · exact ⟨e₁ (b j), hS₁_le (Nat.zero_le _) (hS₁_range ⟨b j, rfl⟩), hvEq.symm⟩
        · have hs1 : s.1 < k := lt_trans hst h1
          rw [hvEq]; simp only [seq, hs1, ↓reduceDIte, Function.comp_apply]
          exact ⟨b_left ⟨s.1, hs1⟩ j, hS₁_le hst ((hbl_mem ⟨s.1, hs1⟩).2 j), rfl⟩
      let v₁ : γ → M₁ := fun u ↦ (hvM₁ u).choose
      have hv₁_eq : e₂₃ ∘ v₁ = v := by ext u; exact (hvM₁ u).choose_spec.2
      rw [show seq t = e₂₃ ∘ b_left ⟨t.1, h1⟩ by simp [seq, h1], ← hv₁_eq,
        show Sum.elim (e₂₃ ∘ v₁) (e₂₃ ∘ b_left ⟨t.1, h1⟩) = e₂₃ ∘ Sum.elim v₁ (b_left ⟨t.1, h1⟩) by
          ext z; rcases z with _ | _ <;> rfl,
        e₂₃.map_formula, hbl_real_q ⟨t.1, h1⟩ v₁ (fun u ↦ (hvM₁ u).choose_spec.1), ← hq_ext]
      exact relabel_relabel_mem_iff hq_inf_comp v₁ e₂₃ χ
    · by_cases h2 : t.1 = k
      · have hvM₁ : ∀ u, ∃ y : M₁, e₂₃ y = v u := fun u ↦ by
          rcases hv u with ⟨_, ⟨b, _, rfl⟩, j, hvEq⟩ | ⟨s, hst, j, hvEq⟩
          · exact ⟨b j, hvEq.symm⟩
          · have hs1 : s.1 < k := by omega
            rw [hvEq]; simp only [seq, hs1, ↓reduceDIte, Function.comp_apply]
            exact ⟨b_left ⟨s.1, hs1⟩ j, rfl⟩
        let v₁ : γ → M₁ := fun u ↦ (hvM₁ u).choose
        have hv₁_eq : e₂₃ ∘ v₁ = v := by ext u; exact (hvM₁ u).choose_spec
        rw [show seq t = e₃ ∘ bStar by simp [seq, h2], ← hv₁_eq,
          show Sum.elim (e₂₃ ∘ v₁) (e₃ ∘ bStar) = e₃ ∘ Sum.elim (e₂ ∘ v₁) bStar by
            ext z; rcases z with _ | _ <;> rfl, e₃.map_formula]
        have hsat : χ.Realize (Sum.elim (e₂ ∘ v₁) bStar) ↔
            (χ.relabel (Sum.map v₁ id)).Realize (Sum.elim e₂ bStar) := by
          rw [Formula.realize_relabel]
          exact iff_of_eq (congrArg χ.Realize (by ext z; rcases z with _ | _ <;> rfl))
        rw [hsat, hbStar_q, ← hq_ext]
        exact relabel_relabel_mem_iff hq_inf_comp v₁ e₂₃ χ
      · have hvS₃ : ∀ u, v u ∈ S₃ (t.1 - k - 1) := fun u ↦ by
          rcases hv u with ⟨_, ⟨b, _, rfl⟩, j, hvEq⟩ | ⟨s, hst, j, hvEq⟩
          · rw [hvEq]; exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨e₂ (b j), rfl⟩)
          · rw [hvEq]; by_cases hs1 : s.1 < k
            · simp only [seq, hs1, ↓reduceDIte, Function.comp_apply]
              exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨e₂ (b_left ⟨s.1, hs1⟩ j), rfl⟩)
            · by_cases hs2 : s.1 = k
              · have hs_eq : seq s = e₃ ∘ bStar := by simp [seq, hs2]
                rw [hs_eq]
                exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨bStar j, rfl⟩)
              · have : s.1 < t.1 := hst
                have : s.1 < 2 * k + 1 := s.2
                have : t.1 < 2 * k + 1 := t.2
                have hs_eq : seq s = b_right ⟨s.1 - k - 1, by omega⟩ := by
                  dsimp only [seq]; split_ifs; rfl
                rw [hs_eq]
                let idxS : Fin k := ⟨s.1 - k - 1, by omega⟩
                exact hS₃_le (show idxS.1 + 1 ≤ t.1 - k - 1 by dsimp [idxS]; omega)
                  (hbr_mem idxS j)
        have : t.1 < 2 * k + 1 := t.2
        have ht_eq : seq t = b_right ⟨t.1 - k - 1, by omega⟩ := by
          dsimp only [seq]; split_ifs; rfl
        rw [ht_eq]
        exact hbr_real_q ⟨t.1 - k - 1, by omega⟩ v hvS₃ χ
  -- Helper: key congruence of a' and e₂ ∘ a₁ over P₁, pushed to M₃ and q_inf.
  have ha'_P₁_congr : ∀ {γ : Type} (v : γ → M₃),
      (∀ u, (∃ j : Fin m, v u = a'₃ j) ∨ ∃ d ∈ P₁, ∃ j : Fin n, v u = e₂₃ (d j)) →
      ∀ (χ : L.Formula (γ ⊕ Fin n)), ∃ (v₁ : γ → M₁),
        (∀ u, (∃ j, v u = a'₃ j ∧ v₁ u = a₁ j) ∨
          (¬ (∃ j : Fin m, v u = a'₃ j) ∧ ∃ d ∈ P₁, ∃ j, v u = e₂₃ (d j) ∧ v₁ u = d j)) ∧
        (∀ d ∈ P₁, χ.Realize (Sum.elim v (e₂₃ ∘ d)) ↔ χ.Realize (Sum.elim (e₂₃ ∘ v₁) (e₂₃ ∘ d))) ∧
        (χ.relabel (Sum.map v id) ∈ q_inf ↔ χ.relabel (Sum.map (e₂₃ ∘ v₁) id) ∈ q_inf) := by
    intro γ v hv χ
    let v₁ : γ → M₁ := fun u ↦ if h : ∃ j : Fin m, v u = a'₃ j then a₁ h.choose
      else (hv u |>.resolve_left h).choose (hv u |>.resolve_left h).choose_spec.2.choose
    have hagree : ∀ d ∈ P₁, χ.Realize (Sum.elim v (e₂₃ ∘ d)) ↔
        χ.Realize (Sum.elim (e₂₃ ∘ v₁) (e₂₃ ∘ d)) := fun d hdP ↦ by
      let F := χ.freeVarFinset.toLeft; let rF := F.card; let eF : Fin rF ≃ F := F.equivFin.symm
      let dOf (u : γ) : Fin n → M₁ :=
        if h : ∃ j : Fin m, v u = a'₃ j then d else (hv u |>.resolve_left h).choose
      let dBar : Fin (rF + 1) → Fin n → M₁ := fun i ↦ Fin.lastCases d (fun i' ↦ dOf (eF i').1) i
      have hdBar_P : ∀ i, dBar i ∈ P₁ := fun i ↦ by
        refine Fin.lastCases (by simpa [dBar] using hdP) (fun i' ↦ ?_) i
        simp only [dBar, Fin.lastCases_castSucc, dOf]; split_ifs with h
        · exact hdP
        · exact (hv (eF i').1 |>.resolve_left h).choose_spec.1
      let idxOf : χ.freeVarFinset → Fin m ⊕ (Fin (rF + 1) × Fin n) := fun z ↦
        match hz : z.1 with
        | Sum.inl u => if h : ∃ j : Fin m, v u = a'₃ j then Sum.inl h.choose
          else Sum.inr ((eF.symm ⟨u, Finset.mem_toLeft.mpr (hz ▸ z.2)⟩).castSucc,
            (hv u |>.resolve_left h).choose_spec.2.choose)
        | Sum.inr j => Sum.inr (Fin.last rF, j)
      let θ : L.Formula (Fin m ⊕ (Fin (rF + 1) × Fin n)) := χ.restrictFreeVar idxOf
      have hθ1 : θ.Realize (Sum.elim a' fun p ↦ e₂ (dBar p.1 p.2)) ↔
          χ.Realize (Sum.elim v (e₂₃ ∘ d)) := by
        rw [← e₃.map_formula θ,
          show e₃ ∘ Sum.elim a' (fun p : Fin (rF + 1) × Fin n ↦ e₂ (dBar p.1 p.2)) =
          Sum.elim a'₃ fun p : Fin (rF + 1) × Fin n ↦ e₂₃ (dBar p.1 p.2) by
            ext z; rcases z with _ | _ <;> rfl]
        refine BoundedFormula.realize_restrictFreeVar _ ?_
        rintro ⟨u | j, hz⟩
        · dsimp only [idxOf]; by_cases h : ∃ j : Fin m, v u = a'₃ j
          · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact h.choose_spec.symm
          · simp only [h, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl, dBar, Fin.lastCases_castSucc]
            rw [show (eF (eF.symm ⟨u, Finset.mem_toLeft.mpr hz⟩)).1 = u by simp]
            simp only [dOf, h, ↓reduceDIte]
            exact (hv u |>.resolve_left h).choose_spec.2.choose_spec.symm
        · simp [idxOf, dBar]
      have hθ2 : θ.Realize (Sum.elim (e₂ ∘ a₁) fun p ↦ e₂ (dBar p.1 p.2)) ↔
          χ.Realize (Sum.elim (e₂₃ ∘ v₁) (e₂₃ ∘ d)) := by
        rw [← e₃.map_formula θ,
          show e₃ ∘ Sum.elim (e₂ ∘ a₁) (fun p : Fin (rF + 1) × Fin n ↦ e₂ (dBar p.1 p.2)) =
            Sum.elim (e₂₃ ∘ a₁) fun p : Fin (rF + 1) × Fin n ↦ e₂₃ (dBar p.1 p.2) by
              ext z; rcases z with _ | _ <;> rfl]
        refine BoundedFormula.realize_restrictFreeVar _ ?_
        rintro ⟨u | j, hz⟩
        · dsimp only [idxOf]; by_cases h : ∃ j : Fin m, v u = a'₃ j
          · simp [h, v₁]
          · simp only [h, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
              dBar, Fin.lastCases_castSucc]
            rw [show (eF (eF.symm ⟨u, Finset.mem_toLeft.mpr hz⟩)).1 = u by simp]
            simp only [dOf, h, ↓reduceDIte, v₁]
        · simp [idxOf, dBar]
      rw [← hθ1, ← hθ2]; exact ha'_eq_a₁ rF θ dBar hdBar_P
    refine ⟨v₁, fun u ↦ ?_, hagree, mem_iff_of_eqOn_finSatIn hq_inf_comp fun b ⟨b₁, hb₁, hbe⟩ ↦ ?_⟩
    · by_cases h : ∃ j : Fin m, v u = a'₃ j
      · exact Or.inl ⟨h.choose, h.choose_spec, by simp [v₁, h]⟩
      · have hP := (hv u).resolve_left h
        exact Or.inr ⟨h, hP.choose, hP.choose_spec.1, hP.choose_spec.2.choose,
          hP.choose_spec.2.choose_spec, by simp [v₁, h]⟩
    · rw [← hbe]; simp only [Formula.realize_relabel]
      convert hagree b₁ (hB₁_sub hb₁) using 2 <;> (ext z; rcases z with _ | _ <;> rfl)
  -- Claim B: seq without the cut is L-indiscernible over B₃_coords ∪ range a'₃.
  let noCutIdx : Fin (2 * k) → Fin (2 * k + 1) := fun i ↦
    if i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  let seq_nc : Fin (2 * k) → Fin n → M₃ := seq ∘ noCutIdx
  let A' : Set M₃ := B₃_coords ∪ Set.range a'₃
  have hnc_hc : ∀ (t : Fin (2 * k)) {γ : Type} (v : γ → M₃),
      (∀ u, v u ∈ A' ∨ ∃ s < t, ∃ j, v u = seq_nc s j) → ∀ χ : L.Formula (γ ⊕ Fin n),
        χ.Realize (Sum.elim v (seq_nc t)) ↔ χ.relabel (Sum.map v id) ∈ q_inf := by
    intro t γ v hv χ; by_cases ht : t.1 < k
    · have hvP₁ : ∀ u, (∃ j : Fin m, v u = a'₃ j) ∨
          ∃ d ∈ P₁, (∀ j, d j ∈ S₁ t.1) ∧ ∃ j : Fin n, v u = e₂₃ (d j) := fun u ↦ by
        rcases hv u with (⟨_, ⟨b₁, hb₁, rfl⟩, j, hvEq⟩ | ⟨j, hvEq⟩) | ⟨s, hst, j, hvEq⟩
        · rcases hb₁ with ⟨b, hb, rfl⟩
          exact Or.inr ⟨e₁ ∘ b, hB₁_sub ⟨b, hb, rfl⟩,
            fun l ↦ hS₁_le (Nat.zero_le _) (hS₁_range ⟨b l, rfl⟩), j, hvEq⟩
        · exact Or.inl ⟨j, hvEq.symm⟩
        · have hs : s.1 < k := lt_trans hst ht
          have hseq_s : seq_nc s = e₂₃ ∘ b_left ⟨s.1, hs⟩ := by simp [seq_nc, noCutIdx, seq, hs]
          rw [hvEq, hseq_s]
          exact Or.inr ⟨b_left ⟨s.1, hs⟩, (hbl_mem ⟨s.1, hs⟩).1,
            fun l ↦ hS₁_le hst ((hbl_mem ⟨s.1, hs⟩).2 l), j, rfl⟩
      obtain ⟨v₁, hv₁_prop, hagree, hq_iff⟩ := ha'_P₁_congr v
        (fun u ↦ (hvP₁ u).elim Or.inl fun ⟨d, hdP, _, j, hj⟩ ↦ Or.inr ⟨d, hdP, j, hj⟩) χ
      have hv₁_S₁ : ∀ u, v₁ u ∈ S₁ t.1 := fun u ↦ by
        rcases hv₁_prop u with ⟨j, _, hv1⟩ | ⟨hna, d, _, j, hveq, hv1⟩
        · rw [hv1]; exact hS₁_le (Nat.zero_le _) (hS₁_range ⟨a j, rfl⟩)
        · rcases hvP₁ u with ha' | ⟨d', _, hd'S, j', hj'⟩
          · exact False.elim (hna ha')
          · rw [hv1, e₂₃.injective (hveq.symm.trans hj')]; exact hd'S j'
      rw [show seq_nc t = e₂₃ ∘ b_left ⟨t.1, ht⟩ by simp [seq_nc, noCutIdx, seq, ht],
        hagree (b_left ⟨t.1, ht⟩) (hbl_mem ⟨t.1, ht⟩).1, hq_iff,
        show Sum.elim (e₂₃ ∘ v₁) (e₂₃ ∘ b_left ⟨t.1, ht⟩) = e₂₃ ∘ Sum.elim v₁ (b_left ⟨t.1, ht⟩) by
          ext z; rcases z with _ | _ <;> rfl,
        e₂₃.map_formula, hbl_real_q ⟨t.1, ht⟩ v₁ hv₁_S₁, ← hq_ext]
      exact relabel_relabel_mem_iff hq_inf_comp v₁ e₂₃ χ
    · have hseq_right : ∀ (s : Fin (2 * k)), ¬ (s.1 < k) →
          seq_nc s = b_right ⟨s.1 - k, by omega⟩ := fun s hs ↦ by
        have h1 : ¬ (s.1 + 1 < k) := by omega
        have h2 : s.1 + 1 ≠ k := by omega
        have : s.1 < 2 * k := s.2
        dsimp only [seq_nc, Function.comp_apply, noCutIdx, seq]
        split_ifs; congr 1; exact Fin.ext (by dsimp only; omega)
      have hvS₃ : ∀ u, v u ∈ S₃ (t.1 - k) := fun u ↦ by
        rcases hv u with (⟨_, ⟨b₁, _, rfl⟩, j, hvEq⟩ | ⟨j, hvEq⟩) | ⟨s, hst, j, hvEq⟩
        · rw [hvEq]; exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨e₂ (b₁ j), rfl⟩)
        · rw [← hvEq]; exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨a' j, rfl⟩)
        · rw [hvEq]; by_cases hs : s.1 < k
          · have hseq_s : seq_nc s = e₂₃ ∘ b_left ⟨s.1, hs⟩ := by simp [seq_nc, noCutIdx, seq, hs]
            rw [hseq_s]
            exact hS₃_le (Nat.zero_le _) (hS₃_base ⟨e₂ (b_left ⟨s.1, hs⟩ j), rfl⟩)
          · have : s.1 < t.1 := hst
            have : s.1 < 2 * k := s.2
            have : t.1 < 2 * k := t.2
            rw [hseq_right s hs]
            let idxS : Fin k := ⟨s.1 - k, by omega⟩
            exact hS₃_le (show idxS.1 + 1 ≤ t.1 - k by dsimp [idxS]; omega) (hbr_mem idxS j)
      rw [hseq_right t ht]; exact hbr_real_q ⟨t.1 - k, by omega⟩ v hvS₃ χ
  have hnc_ind := coheir_morley_indiscernible (A := A') hq_inf_comp
    (fun b hb j ↦ Or.inl ⟨b, hb, j, rfl⟩) seq_nc hnc_hc
  let unCut (i : Fin (2 * k + 1)) (hi : i ≠ ⟨k, by omega⟩) : Fin (2 * k) :=
    if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hunCut_eq : ∀ (i : Fin (2 * k + 1)) (hi : i ≠ ⟨k, by omega⟩), noCutIdx (unCut i hi) = i := by
    intro i hi; have hik : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    by_cases hlt : i.1 < k
    · simp [unCut, noCutIdx, hlt]
    · have hgt : ¬ (i.1 - 1 < k) := by omega
      simp only [unCut, noCutIdx, hlt, ↓reduceDIte, hgt, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)
  refine ⟨M₃, sM₃_L, inferInstance, hM₃T, seq, a'₃, ?_, ?_, ?_⟩
  · intro p _ f g hf hg
    have hψ : ∀ h : Fin p.1 → Fin (2 * k + 1), p.2.Realize (fun q ↦ seq (h q.1) q.2) ↔
        (p.2.relabel Sum.inr).Realize (Sum.elim Empty.elim fun q ↦ seq (h q.1) q.2) := fun h ↦ by
      rw [Formula.realize_relabel]; rfl
    rw [hψ f, hψ g]; exact hseq_ind p.1 Empty.elim (fun u ↦ u.elim) (p.2.relabel Sum.inr) f g hf hg
  · intro p _ f g hf hg hnf hng
    have hunCut_mono : ∀ {i₁ i₂ : Fin (2 * k + 1)} (h₁ : i₁ ≠ ⟨k, by omega⟩)
        (h₂ : i₂ ≠ ⟨k, by omega⟩), i₁ < i₂ → unCut i₁ h₁ < unCut i₂ h₂ := fun h₁ h₂ hlt ↦ by
      have : _ ≠ k := fun h ↦ h₁ (Fin.ext h); have : _ ≠ k := fun h ↦ h₂ (Fin.ext h)
      dsimp only [unCut]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
    let f' := fun u ↦ unCut (f u) (hnf u); let g' := fun u ↦ unCut (g u) (hng u)
    have hrf : (fun q : Fin p.1 × Fin n ↦ seq_nc (f' q.1) q.2) =
        fun q ↦ seq (f q.1) q.2 := by ext ⟨u, j⟩; simp [seq_nc, f', hunCut_eq]
    have hrg : (fun q : Fin p.1 × Fin n ↦ seq_nc (g' q.1) q.2) =
        fun q ↦ seq (g q.1) q.2 := by ext ⟨u, j⟩; simp [seq_nc, g', hunCut_eq]
    rw [← hrf, ← hrg]
    exact hnc_ind p.1 a'₃ (fun u ↦ Or.inr ⟨u, rfl⟩) p.2 f' g'
      (fun u v huv ↦ hunCut_mono (hnf u) (hnf v) (hf huv))
      (fun u v huv ↦ hunCut_mono (hng u) (hng v) (hg huv))
  · intro i hi; simp only [Formula.realize_opp]
    have hcut_eq : φ.Realize (Sum.elim a'₃ (seq ⟨k, by omega⟩)) ↔
        φ.Realize (Sum.elim a' bStar) := by
      rw [show seq ⟨k, by omega⟩ = e₃ ∘ bStar by simp [seq],
        show Sum.elim a'₃ (e₃ ∘ bStar) = e₃ ∘ Sum.elim a' bStar by
          ext z; rcases z with _ | _ <;> rfl,
        e₃.map_formula]
    have hnotcut_eq : φ.Realize (Sum.elim a'₃ (seq i)) ↔
        φ.Realize (Sum.elim (e₂ ∘ a₁) bStar) := by
      rw [← show seq_nc (unCut i hi) = seq i by simp [seq_nc, hunCut_eq],
        hnc_hc (unCut i hi) a'₃ (fun u ↦ Or.inl (Or.inr ⟨u, rfl⟩)) φ]
      obtain ⟨v₁, hv₁, _, hq_iff⟩ := ha'_P₁_congr a'₃ (fun u ↦ Or.inl ⟨u, rfl⟩) φ
      have hφ_q : φ.relabel (Sum.map a'₃ id) ∈ q_inf ↔
          φ.relabel (Sum.map (e₂₃ ∘ a₁) id) ∈ q_inf := by
        rw [hq_iff]; refine mem_iff_of_eqOn_finSatIn hq_inf_comp fun b ⟨b₁, hb₁, hbe⟩ ↦ ?_
        rw [← hbe]; simp only [Formula.realize_relabel]
        have hv₁_a₁ : ∀ u, v₁ u = a₁ u := fun u ↦ by
          rcases hv₁ u with ⟨j, hj, hvu⟩ | ⟨hna, _⟩
          · rw [hvu]
            have : a' u = a' j := e₃.injective hj
            have hθ := ha'_eq_a₁ 0
              ((Term.var (Sum.inl u) : L.Term (Fin m ⊕ (Fin 1 × Fin n))).equal
                (Term.var (Sum.inl j)))
              (fun _ ↦ b₁) (fun _ ↦ hB₁_sub hb₁)
            simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl,
              Function.comp_apply] at hθ
            exact (e₂.injective (hθ.mp this)).symm
          · exact False.elim (hna ⟨u, rfl⟩)
        refine iff_of_eq (congrArg φ.Realize ?_)
        ext z
        rcases z with u | j
        · simp [hv₁_a₁]
        · rfl
      rw [hφ_q, ← relabel_relabel_mem_iff hq_inf_comp a₁ e₂₃ φ, hq_ext, ← hbStar_q,
        Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (by ext z; rcases z with _ | _ <;> rfl))
    rw [hcut_eq, hnotcut_eq]; exact hdiff_M₂

end StrongHonestDefinition

end PaperLib.ModelTheory.NIP
