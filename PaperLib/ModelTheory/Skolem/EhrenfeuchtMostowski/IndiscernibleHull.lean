module

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.Skolem.EhrenfeuchtMostowski.SkolemExpansion
public import Mathlib.Order.UpperLower.Basic

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Order-Indiscernible Sequences and Ehrenfeucht–Mostowski Indiscernible Hulls

This module develops parameter-free order-indiscernible sequences `IsOrderIndiscernibleSeq`,
the Ehrenfeucht–Mostowski theorem via finite hypergraph Ramsey and compactness, Ehrenfeucht–
Mostowski Skolem hulls `emHull` and `emHullReduct`, faithful transport of order automorphisms
`emAutOfOrderIso`, and the upper bound `≤ max L.card ℵ₀` on `1`-types realized in `EM(I)` over
cuts and finite parameter subsets of `I`, all proved under standard Lean axioms.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §3.3.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, §11.2.
- D. Marker, *Model Theory: An Introduction*, Springer, 2002, §5.2.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012, §5.1.
-/

public section

universe u v w u₁ u₂

namespace ModelTheory.SubstructureSkolemQuotient

open FirstOrder FirstOrder.Language
open scoped Cardinal

/-! ### Part 1: Order-Indiscernible Sequences -/

/-- A sequence `a : I → M` indexed by a linear order `I` is order-indiscernible in `L` when
strictly increasing `n`-tuples realize the same parameter-free `L`-formulas. -/
def IsOrderIndiscernibleSeq (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] (a : I → M) : Prop :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
    StrictMono i → StrictMono j →
      (φ.Realize Empty.elim (a ∘ i) ↔ φ.Realize Empty.elim (a ∘ j))

/-- Definitional equality for `IsOrderIndiscernibleSeq`. -/
theorem isOrderIndiscernibleSeq_def (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] (a : I → M) :
    IsOrderIndiscernibleSeq L I M a =
      (∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
        StrictMono i → StrictMono j →
          (φ.Realize Empty.elim (a ∘ i) ↔ φ.Realize Empty.elim (a ∘ j))) := by
  rfl

/-- Unfolding equivalence for `IsOrderIndiscernibleSeq`. -/
@[simp, grind =]
theorem isOrderIndiscernibleSeq_iff {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [L.Structure M] {a : I → M} :
    IsOrderIndiscernibleSeq L I M a ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
        StrictMono i → StrictMono j →
          (φ.Realize Empty.elim (a ∘ i) ↔ φ.Realize Empty.elim (a ∘ j)) := by
  rfl

/-- Every constant sequence is order-indiscernible. -/
theorem IsOrderIndiscernibleSeq.const (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] (c : M) :
    IsOrderIndiscernibleSeq L I M (fun _ : I ↦ c) :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

/-- Precomposing an order-indiscernible sequence with a strictly monotone map preserves
order-indiscernibility. -/
theorem IsOrderIndiscernibleSeq.comp_strictMono {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {J : Type u₂} [LinearOrder J] {M : Type w} [L.Structure M] {a : I → M} {e : J → I}
    (he : StrictMono e) (ha : IsOrderIndiscernibleSeq L I M a) :
    IsOrderIndiscernibleSeq L J M (a ∘ e) :=
  fun n φ i j hi hj ↦ ha n φ (e ∘ i) (e ∘ j) (he.comp hi) (he.comp hj)

/-- Pulling back order-indiscernibility along an elementary embedding `f : M ↪ₑ[L] N`. -/
theorem IsOrderIndiscernibleSeq.of_elementaryEmbedding {L : Language.{u, v}} {I : Type u₁}
    [LinearOrder I] {M : Type w} {N : Type u₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) {a : I → M} (h : IsOrderIndiscernibleSeq L I N (f ∘ a)) :
    IsOrderIndiscernibleSeq L I M a := by
  intro n φ i j hi hj
  have h1 := f.map_boundedFormula φ Empty.elim (a ∘ i)
  have h2 := f.map_boundedFormula φ Empty.elim (a ∘ j)
  have he : (f ∘ (Empty.elim : Empty → M)) = Empty.elim := Subsingleton.elim _ _
  rw [he] at h1 h2
  rw [← h1, ← h2]
  exact h n φ i j hi hj

/-- Pushing forward order-indiscernibility along an elementary embedding `f : M ↪ₑ[L] N`. -/
theorem IsOrderIndiscernibleSeq.map_elementaryEmbedding {L : Language.{u, v}} {I : Type u₁}
    [LinearOrder I] {M : Type w} {N : Type u₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) {a : I → M} (h : IsOrderIndiscernibleSeq L I M a) :
    IsOrderIndiscernibleSeq L I N (f ∘ a) := by
  intro n φ i j hi hj
  have h1 := f.map_boundedFormula φ Empty.elim (a ∘ i)
  have h2 := f.map_boundedFormula φ Empty.elim (a ∘ j)
  have he : (f ∘ (Empty.elim : Empty → M)) = Empty.elim := Subsingleton.elim _ _
  rw [he] at h1 h2
  change φ.Realize Empty.elim (f ∘ (a ∘ i)) ↔ φ.Realize Empty.elim (f ∘ (a ∘ j))
  rw [h1, h2]
  exact h n φ i j hi hj

/-- Restricting an order-indiscernible sequence along a language expansion preserves
order-indiscernibility. -/
theorem IsOrderIndiscernibleSeq.reduct {L : Language.{u, v}} {L' : Language.{u₁, u₂}}
    {I : Type*} [LinearOrder I] {M : Type w} [L.Structure M] [Language.Structure L' M]
    (φ : L →ᴸ L') [φ.IsExpansionOn M] {a : I → M} (h : IsOrderIndiscernibleSeq L' I M a) :
    IsOrderIndiscernibleSeq L I M a := by
  intro n ψ i j hi hj
  rw [← LHom.realize_onBoundedFormula φ ψ, ← LHom.realize_onBoundedFormula φ ψ]
  exact h n (φ.onBoundedFormula ψ) i j hi hj

/-- Bridge between parameter-free `IsOrderIndiscernibleSeq` and
`FirstOrder.Language.IsIndiscernibleSeq` over `∅` with `Unit`-tuples. -/
theorem isOrderIndiscernibleSeq_iff_isIndiscernibleSeq (L : Language.{u, v}) (I : Type u₁)
    [LinearOrder I] (M : Type w) [L.Structure M] (a : I → M) :
    IsOrderIndiscernibleSeq L I M a ↔
      L.IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ a i) := by
  constructor
  · intro h n f g hf hg ψ
    let ψ₀ : L.Formula (Fin n × Unit) :=
      (LEquiv.addEmptyConstants L (∅ : Set M)).symm.toLHom.onFormula ψ
    have htr : ∀ w : Fin n × Unit → M, ψ.Realize w ↔ ψ₀.Realize w := fun w ↦ by
      simpa [ψ₀] using
        (LHom.realize_onFormula (LEquiv.addEmptyConstants L (∅ : Set M)).symm.toLHom ψ
          (v := w)).symm
    let ψ₁ : L.Formula (Fin n) := ψ₀.relabel Prod.fst
    let φ : L.BoundedFormula Empty n :=
      BoundedFormula.relabel (fun k : Fin n ↦ (Sum.inr k : Empty ⊕ Fin n)) ψ₁
    have hφ : ∀ u : Fin n → I,
        φ.Realize Empty.elim (a ∘ u) ↔ ψ.Realize (fun p : Fin n × Unit ↦ a (u p.1)) := fun u ↦ by
      rw [htr]
      simp only [φ, ψ₁, BoundedFormula.realize_relabel]
      have harg : (Sum.elim (Empty.elim : Empty → M) ((a ∘ u) ∘ Fin.castAdd 0) ∘
          fun k : Fin n ↦ (Sum.inr k : Empty ⊕ Fin n)) = a ∘ u := funext fun _ ↦ rfl
      have hdef : ((a ∘ u) ∘ (Fin.natAdd n : Fin 0 → Fin (n + 0))) = default :=
        Subsingleton.elim _ _
      rw [harg, hdef]
      change (ψ₀.relabel Prod.fst).Realize (a ∘ u) ↔ ψ₀.Realize (fun p : Fin n × Unit ↦ a (u p.1))
      rw [Formula.realize_relabel]; rfl
    rw [← hφ f, ← hφ g]; exact h n φ f g hf hg
  · intro h n φ i j hi hj
    let ψ₀ : L.Formula (Fin n × Unit) :=
      φ.toFormula.relabel (Sum.elim Empty.elim (fun k : Fin n ↦ (k, ())))
    let ψ : L[[(∅ : Set M)]].Formula (Fin n × Unit) :=
      (LEquiv.addEmptyConstants L (∅ : Set M)).toLHom.onFormula ψ₀
    have hψ : ∀ u : Fin n → I,
        ψ.Realize (fun p : Fin n × Unit ↦ a (u p.1)) ↔ φ.Realize Empty.elim (a ∘ u) := fun u ↦ by
      rw [LHom.realize_onFormula]
      simp only [ψ₀, Formula.realize_relabel]
      have harg : ((fun p : Fin n × Unit ↦ a (u p.1)) ∘
          Sum.elim Empty.elim (fun k : Fin n ↦ (k, ()))) = Sum.elim Empty.elim (a ∘ u) := by
        ext (e | k)
        · exact Empty.elim e
        · rfl
      rw [harg, BoundedFormula.realize_toFormula]; rfl
    rw [← hψ i, ← hψ j]; exact h n i j hi hj ψ

/-- Constancy-or-injectivity dichotomy for `IsOrderIndiscernibleSeq`. -/
theorem IsOrderIndiscernibleSeq.const_or_injective {L : Language.{u, v}} {I : Type u₁}
    [LinearOrder I] {M : Type w} [L.Structure M] {a : I → M}
    (h : IsOrderIndiscernibleSeq L I M a) :
    (∀ i j : I, a i = a j) ∨ Function.Injective a := by
  have h' := (isOrderIndiscernibleSeq_iff_isIndiscernibleSeq L I M a).1 h
  rcases h'.const_or_injective with hconst | hinj
  · exact Or.inl fun i j ↦ congrFun (hconst i j) ()
  · exact Or.inr fun i j hij ↦ hinj (funext fun _ ↦ hij)

/-! ### Part 2: Ehrenfeucht–Mostowski Existence via Ramsey and Compactness -/

private theorem strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  funext k
  induction hn : k.val using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    have hle₁ : g k ≤ f k := by
      rcases (hr ▸ ⟨k, rfl⟩ : f k ∈ Set.range g) with ⟨j, hj⟩
      by_contra hlt
      have hjk : j < k := hg.lt_iff_lt.mp (hj.symm ▸ not_le.mp hlt)
      exact hjk.ne (hf.injective ((ih j.val (hn ▸ hjk) j rfl).trans hj))
    have hle₂ : f k ≤ g k := by
      rcases (hr.symm ▸ ⟨k, rfl⟩ : g k ∈ Set.range f) with ⟨j, hj⟩
      by_contra hlt
      have hjk : j < k := hf.lt_iff_lt.mp (hj.symm ▸ not_le.mp hlt)
      exact hjk.ne (hg.injective ((ih j.val (hn ▸ hjk) j rfl).symm.trans hj))
    exact le_antisymm hle₂ hle₁

private theorem orderEmbOfFin_image_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {f : Fin n → α} (hf : StrictMono f) (hcard : (Finset.univ.image f).card = n) :
    ⇑((Finset.univ.image f).orderEmbOfFin hcard) = f := by
  apply strictMono_eq_of_range_eq ((Finset.univ.image f).orderEmbOfFin hcard).strictMono hf
  rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]

private theorem exists_homogeneous_fin {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Infinite M] (Φ : List (Σ n : ℕ, L.BoundedFormula Empty n)) :
    ∀ m : ℕ, ∃ f : Fin m → M, Function.Injective f ∧
      ∀ p ∈ Φ, ∀ u v : Fin p.1 → Fin m, StrictMono u → StrictMono v →
        (p.2.Realize Empty.elim (f ∘ u) ↔ p.2.Realize Empty.elim (f ∘ v)) := by
  induction Φ with
  | nil =>
    intro m
    let e : ℕ ↪ M := Infinite.natEmbedding M
    exact ⟨fun k ↦ e k.val, fun _ _ h ↦ Fin.ext (e.injective h), by simp⟩
  | cons p Φ' ih =>
    intro m
    classical
    obtain ⟨R, hR⟩ := Finset.exists_isHypergraphRamsey p.1 (fun _ : Fin 2 ↦ m)
    obtain ⟨f₁, hf₁_inj, hf₁_hom⟩ := ih R
    let col : {s : Finset (Fin R) // s.card = p.1} → Fin 2 := fun s ↦
      if p.2.Realize Empty.elim (f₁ ∘ s.1.orderEmbOfFin s.2) then 1 else 0
    obtain ⟨c, H, hHcard, hHmono⟩ := Finset.isHypergraphRamsey_iff.mp hR col
    let hEmb : Fin m ↪o Fin R := H.orderEmbOfFin hHcard
    refine ⟨f₁ ∘ hEmb, hf₁_inj.comp hEmb.injective, fun q hq u v hu hv ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hreal : ∀ w : Fin q.1 → Fin m, StrictMono w →
          (q.2.Realize Empty.elim ((f₁ ∘ hEmb) ∘ w) ↔ c = 1) := by
        intro w hw
        have hhw : StrictMono (hEmb ∘ w) := hEmb.strictMono.comp hw
        let s : Finset (Fin R) := Finset.univ.image (hEmb ∘ w)
        have hs_sub : s ⊆ H := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          exact Finset.orderEmbOfFin_mem H hHcard (w k)
        have hs_card : s.card = q.1 := by
          rw [Finset.card_image_of_injective _ hhw.injective, Finset.card_fin]
        have hs_emb : ⇑(s.orderEmbOfFin hs_card) = hEmb ∘ w :=
          orderEmbOfFin_image_eq hhw hs_card
        have hcol : (if q.2.Realize Empty.elim (f₁ ∘ s.orderEmbOfFin hs_card) then (1 : Fin 2)
            else 0) = c :=
          Finset.isUniformMono_iff.mp hHmono s hs_card hs_sub
        rw [hs_emb] at hcol
        split_ifs at hcol with hsat
        · exact ⟨fun _ ↦ hcol.symm, fun _ ↦ hsat⟩
        · exact ⟨fun h ↦ absurd h hsat, fun hc ↦ absurd (hcol.trans hc) (by decide)⟩
      rw [hreal u hu, hreal v hv]
    · exact hf₁_hom q hq' (hEmb ∘ u) (hEmb ∘ v)
        (hEmb.strictMono.comp hu) (hEmb.strictMono.comp hv)

private def emDistinctSentence (L : Language.{u, v}) (I : Type u₁) (i j : I) :
    L[[I]].Sentence :=
  Formula.equivSentence (∼((Term.var i : L.Term I).equal (Term.var j)))

private def emIndiscernibleSentence (L : Language.{u, v}) (I : Type u₁) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (i j : Fin n → I) : L[[I]].Sentence :=
  Formula.equivSentence
    ((φ.toFormula.relabel (Sum.elim Empty.elim i)).iff
      (φ.toFormula.relabel (Sum.elim Empty.elim j)))

private theorem realize_emDistinctSentence_iff {L : Language.{u, v}} {I : Type u₁}
    {N : Type w} [L.Structure N] [Language.Structure L[[I]] N]
    [(L.lhomWithConstants I).IsExpansionOn N] (i j : I) :
    N ⊨ emDistinctSentence L I i j ↔ (L.con i : N) ≠ (L.con j : N) := by
  rw [emDistinctSentence, Formula.realize_equivSentence, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Term.realize_var]

private theorem realize_emIndiscernibleSentence_iff {L : Language.{u, v}} {I : Type u₁}
    {N : Type w} [L.Structure N] [Language.Structure L[[I]] N]
    [(L.lhomWithConstants I).IsExpansionOn N] {n : ℕ} (φ : L.BoundedFormula Empty n)
    (i j : Fin n → I) :
    N ⊨ emIndiscernibleSentence L I φ i j ↔
      (φ.Realize Empty.elim (fun k ↦ (L.con (i k) : N)) ↔
        φ.Realize Empty.elim (fun k ↦ (L.con (j k) : N))) := by
  rw [emIndiscernibleSentence, Formula.realize_equivSentence]
  change BoundedFormula.Realize _ (fun x : I ↦ (L.con x : N)) default ↔ _
  rw [BoundedFormula.realize_iff]
  have hstep : ∀ u : Fin n → I,
      (φ.toFormula.relabel (Sum.elim Empty.elim u)).Realize (fun x : I ↦ (L.con x : N)) ↔
        φ.Realize Empty.elim (fun k ↦ (L.con (u k) : N)) := fun u ↦ by
    rw [Formula.realize_relabel]
    have harg : ((fun x : I ↦ (L.con x : N)) ∘ Sum.elim Empty.elim u) =
        Sum.elim Empty.elim (fun k ↦ (L.con (u k) : N)) := by
      ext (e | k)
      · exact Empty.elim e
      · rfl
    rw [harg, BoundedFormula.realize_toFormula]
    rfl
  exact iff_congr (hstep i) (hstep j)

private def emTheory (L : Language.{u, v}) (T : L.Theory) (I : Type u₁) [LinearOrder I] :
    L[[I]].Theory :=
  (L.lhomWithConstants I).onTheory T ∪
    { σ | ∃ i j : I, i < j ∧ σ = emDistinctSentence L I i j } ∪
    { σ | ∃ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
      StrictMono i ∧ StrictMono j ∧ σ = emIndiscernibleSentence L I φ i j }

private theorem emTheory_isFinitelySatisfiable (L : Language.{u, v}) (T : L.Theory)
    {M : Type w} [L.Structure M] [Infinite M] [M ⊨ T] (I : Type u₁) [LinearOrder I] :
    (emTheory L T I).IsFinitelySatisfiable := by
  classical
  intro Δ hΔ
  let dataOf : Δ → Finset I × List (Σ n : ℕ, L.BoundedFormula Empty n) := fun σ ↦
    if _ : σ.1 ∈ (L.lhomWithConstants I).onTheory T then (∅, [])
    else if h2 : ∃ i j : I, i < j ∧ σ.1 = emDistinctSentence L I i j then
      ({Classical.choose h2, Classical.choose (Classical.choose_spec h2)}, [])
    else
      have h3 : ∃ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
          StrictMono i ∧ StrictMono j ∧ σ.1 = emIndiscernibleSentence L I φ i j := by
        rcases hΔ σ.2 with (hT | hD) | hI <;> first | contradiction | exact hI
      let i := Classical.choose (Classical.choose_spec (Classical.choose_spec h3))
      let j := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h3)))
      (Finset.univ.image i ∪ Finset.univ.image j,
        [⟨Classical.choose h3, Classical.choose (Classical.choose_spec h3)⟩])
  let S : Finset I := Finset.univ.biUnion (fun σ ↦ (dataOf σ).1)
  let Φ : List (Σ n : ℕ, L.BoundedFormula Empty n) :=
    (Finset.univ.toList.map (fun σ ↦ (dataOf σ).2)).flatten
  obtain ⟨f, hf_inj, hf_hom⟩ := exists_homogeneous_fin (L := L) (M := M) Φ S.card
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have _ : Nonempty M := Infinite.nonempty M
  let c : I → M := fun x ↦ if hx : x ∈ S then f (eS.symm ⟨x, hx⟩) else Classical.arbitrary M
  let _ : (constantsOn I).Structure M := constantsOn.structure c
  have _ : (L.lhomWithConstants I).IsExpansionOn M := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hc_mem : ∀ x (hx : x ∈ S), (L.con x : M) = f (eS.symm ⟨x, hx⟩) := fun x hx ↦ by
    change c x = _; dsimp only [c]; split_ifs; rfl
  have hmod : M ⊨ (Δ : L[[I]].Theory) := by
    refine ⟨fun σ hσ ↦ ?_⟩
    let σ' : Δ := ⟨σ, hσ⟩
    by_cases h1 : σ ∈ (L.lhomWithConstants I).onTheory T
    · exact ((LHom.onTheory_model (L.lhomWithConstants I) T).2 inferInstance).realize_of_mem _ h1
    · by_cases h2 : ∃ i j : I, i < j ∧ σ = emDistinctSentence L I i j
      · let i := Classical.choose h2
        let j := Classical.choose (Classical.choose_spec h2)
        have hij : i < j ∧ σ = emDistinctSentence L I i j :=
          Classical.choose_spec (Classical.choose_spec h2)
        have hdat : (dataOf σ').1 = {i, j} := by dsimp only [dataOf, σ']; split_ifs; rfl
        have hiS : i ∈ S := Finset.mem_biUnion.2 ⟨σ', Finset.mem_univ _, by simp [hdat]⟩
        have hjS : j ∈ S := Finset.mem_biUnion.2 ⟨σ', Finset.mem_univ _, by simp [hdat]⟩
        rw [hij.2, realize_emDistinctSentence_iff, hc_mem i hiS, hc_mem j hjS]
        exact fun heq ↦ hij.1.ne (congrArg Subtype.val (eS.symm.injective (hf_inj heq)))
      · have h3 : ∃ (n : ℕ) (φ : L.BoundedFormula Empty n) (i j : Fin n → I),
            StrictMono i ∧ StrictMono j ∧ σ = emIndiscernibleSentence L I φ i j := by
          rcases hΔ hσ with (hT | hD) | hI
          · exact absurd hT h1
          · exact absurd hD h2
          · exact hI
        let n := Classical.choose h3
        let φ := Classical.choose (Classical.choose_spec h3)
        let i := Classical.choose (Classical.choose_spec (Classical.choose_spec h3))
        let j := Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec h3)))
        have hspec : StrictMono i ∧ StrictMono j ∧ σ = emIndiscernibleSentence L I φ i j :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec h3)))
        have hdat1 : (dataOf σ').1 = Finset.univ.image i ∪ Finset.univ.image j := by
          dsimp only [dataOf, σ']; split_ifs; rfl
        have hdat2 : (dataOf σ').2 = [⟨n, φ⟩] := by dsimp only [dataOf, σ']; split_ifs; rfl
        have hmemΦ : (⟨n, φ⟩ : Σ k : ℕ, L.BoundedFormula Empty k) ∈ Φ := by
          refine List.mem_flatten.2 ⟨[⟨n, φ⟩], ?_, List.mem_singleton_self _⟩
          rw [← hdat2]; exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ σ'))
        have hiS : ∀ k : Fin n, i k ∈ S := fun k ↦ Finset.mem_biUnion.2 ⟨σ', Finset.mem_univ _, by
          rw [hdat1]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem i (Finset.mem_univ k))⟩
        have hjS : ∀ k : Fin n, j k ∈ S := fun k ↦ Finset.mem_biUnion.2 ⟨σ', Finset.mem_univ _, by
          rw [hdat1]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ k))⟩
        let u : Fin n → Fin S.card := fun k ↦ eS.symm ⟨i k, hiS k⟩
        let v : Fin n → Fin S.card := fun k ↦ eS.symm ⟨j k, hjS k⟩
        rw [hspec.2.2, realize_emIndiscernibleSentence_iff,
          show (fun k ↦ (L.con (i k) : M)) = f ∘ u from funext fun k ↦ hc_mem (i k) (hiS k),
          show (fun k ↦ (L.con (j k) : M)) = f ∘ v from funext fun k ↦ hc_mem (j k) (hjS k)]
        exact hf_hom ⟨n, φ⟩ hmemΦ u v
          (fun _ _ hab ↦ eS.symm.strictMono (hspec.1 hab))
          (fun _ _ hab ↦ eS.symm.strictMono (hspec.2.1 hab))
  exact Theory.Model.isSatisfiable M

/-- **Ehrenfeucht–Mostowski Theorem**: For any first-order theory `T` having an infinite model `M`
and any linear order `I`, there exists a nonempty model `N` of `T` containing an injective
order-indiscernible sequence `a : I → N`. -/
theorem ehrenfeuchtMostowski_exists_indiscernibles (L : Language.{u, v}) (T : L.Theory)
    {M : Type w} [L.Structure M] [Infinite M] [M ⊨ T] (I : Type u₁) [LinearOrder I] :
    ∃ (N : Type (max u v u₁)) (_ : L.Structure N) (_ : Nonempty N) (a : I → N),
      N ⊨ T ∧ Function.Injective a ∧ IsOrderIndiscernibleSeq L I N a := by
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2
    (emTheory_isFinitelySatisfiable L T (M := M) I)
  let S_L : L.Structure N := (L.lhomWithConstants I).reduct N
  let _ : L.Structure N := S_L
  have _ : (L.lhomWithConstants I).IsExpansionOn N := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let a : I → N := fun x ↦ (L.con x : N)
  have hT : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants I) T).1
    ⟨fun σ hσ ↦ Theory.realize_sentence_of_mem (emTheory L T I) (Or.inl (Or.inl hσ))⟩
  have hinj : Function.Injective a := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij ((realize_emDistinctSentence_iff i j).1
        (Theory.realize_sentence_of_mem (emTheory L T I) (Or.inl (Or.inr ⟨i, j, hlt, rfl⟩))))
    · rfl
    · exact absurd hij.symm ((realize_emDistinctSentence_iff j i).1
        (Theory.realize_sentence_of_mem (emTheory L T I) (Or.inl (Or.inr ⟨j, i, hgt, rfl⟩))))
  have hind : IsOrderIndiscernibleSeq L I N a := fun n φ i j hi hj ↦
    (realize_emIndiscernibleSentence_iff φ i j).1
      (Theory.realize_sentence_of_mem (emTheory L T I) (Or.inr ⟨n, φ, i, j, hi, hj, rfl⟩))
  exact ⟨N, S_L, inferInstance, a, hT, hinj, hind⟩

/-- **Ehrenfeucht–Mostowski Theorem with Skolem Functions**: For any theory `T` with an infinite
model `M` and any linear order `I`, there exists a model `N` of `skolemTheory L T` carrying an
injective sequence `a : I → N` that is order-indiscernible in `skolemExpansionLanguage L`. -/
theorem ehrenfeuchtMostowski_exists_skolemIndiscernibles (L : Language.{u, v}) (T : L.Theory)
    {M : Type w} [L.Structure M] [Infinite M] [M ⊨ T] (I : Type u₁) [LinearOrder I] :
    ∃ (N : Type (max u v u₁)) (_ : (skolemExpansionLanguage L).Structure N) (_ : Nonempty N)
      (a : I → N),
      N ⊨ skolemTheory L T ∧ Function.Injective a ∧
        IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I N a := by
  have _ : Nonempty M := Infinite.nonempty M
  obtain ⟨S, hExp, hAx⟩ := exists_skolemExpansionStructure L M
  let _ : (skolemExpansionLanguage L).Structure M := S
  have _ : (skolemBaseLHom L).IsExpansionOn M := hExp
  have hT : M ⊨ (skolemBaseLHom L).onTheory T :=
    (LHom.onTheory_model (skolemBaseLHom L) T).2 inferInstance
  have hSkT : M ⊨ skolemTheory L T := (model_skolemTheory_iff L T).2 ⟨hT, hAx⟩
  exact ehrenfeuchtMostowski_exists_indiscernibles (skolemExpansionLanguage L)
    (skolemTheory L T) (M := M) I

/-! ### Part 3: Ehrenfeucht–Mostowski Skolem Hulls -/

/-- The Ehrenfeucht–Mostowski Skolem hull `emHull L I M a`: the `L^Sk`-substructure of `M`
generated by the range of the sequence `a : I → M`. -/
def emHull (L : Language.{u, v}) (I : Type u₁) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (a : I → M) :
    (skolemExpansionLanguage L).Substructure M :=
  skolemHull L M (Set.range a)

/-- Definitional equality for `emHull`. -/
theorem emHull_def (L : Language.{u, v}) (I : Type u₁) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (a : I → M) :
    emHull L I M a = skolemHull L M (Set.range a) := by
  rfl

/-- Every generator `a i` lies in `emHull L I M a`. -/
theorem emHull_mem_of_index (L : Language.{u, v}) (I : Type u₁) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (a : I → M) (i : I) :
    a i ∈ emHull L I M a :=
  subset_skolemHull (Set.range a) ⟨i, rfl⟩

/-- In a model of `skolemAxioms L`, `emHull L I M a` is an elementary `L^Sk`-substructure. -/
theorem emHull_isElementary (L : Language.{u, v}) (I : Type u₁) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] [M ⊨ skolemAxioms L] (a : I → M) :
    (emHull L I M a).IsElementary :=
  skolemHull_isElementary L M (Set.range a)

private theorem term_exists_finset_of_range {L' : Language.{u, v}} {I : Type u₁} {M : Type w}
    [L'.Structure M] (a : I → M) :
    ∀ t : L'.Term (Set.range a),
      ∃ (S : Finset I) (t' : L'.Term S), t'.realize (fun s ↦ a s.1) = t.realize Subtype.val
  | Term.var ⟨y, hy⟩ => by
    classical
    refine ⟨{Classical.choose hy}, Term.var ⟨Classical.choose hy, Finset.mem_singleton_self _⟩, ?_⟩
    simpa [Term.realize] using Classical.choose_spec hy
  | Term.func f ts => by
    classical
    have hts : ∀ r, ∃ (S : Finset I) (t' : L'.Term S),
        t'.realize (fun s ↦ a s.1) = (ts r).realize Subtype.val :=
      fun r ↦ term_exists_finset_of_range a (ts r)
    choose Ss t's ht's using hts
    let S : Finset I := Finset.univ.biUnion Ss
    refine ⟨S, Term.func f (fun r ↦ (t's r).relabel
      (fun s ↦ ⟨s.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, s.2⟩⟩)), ?_⟩
    simp only [Term.realize]
    congr 1; funext r; rw [Term.realize_relabel]; exact ht's r

/-- Membership in `emHull L I M a` is witnessed by an `L^Sk`-term evaluated on a strictly
increasing finite tuple from `a`. -/
theorem mem_emHull_iff {L : Language.{u, v}} {I : Type u₁} [LinearOrder I] {M : Type w}
    [(skolemExpansionLanguage L).Structure M] {a : I → M} {x : M} :
    x ∈ emHull L I M a ↔
      ∃ (k : ℕ) (t : (skolemExpansionLanguage L).Term (Fin k)) (i : Fin k → I),
        StrictMono i ∧ t.realize (a ∘ i) = x := by
  constructor
  · intro hx
    rw [emHull_def, mem_skolemHull_iff] at hx
    obtain ⟨t₀, rfl⟩ := hx
    obtain ⟨S, t₁, ht₁⟩ := term_exists_finset_of_range a t₀
    let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
    refine ⟨S.card, t₁.relabel eS.symm, fun r ↦ (eS r).1, fun _ _ h ↦ eS.strictMono h, ?_⟩
    rw [Term.realize_relabel]
    have harg : ((a ∘ fun r ↦ (eS r).1) ∘ eS.symm) = fun s : S ↦ a s.1 := by
      funext s; simp only [Function.comp_apply, OrderIso.apply_symm_apply]
    rw [harg, ht₁]
  · rintro ⟨k, t, i, _, rfl⟩
    exact t.realize_mem (a ∘ i) (fun r ↦ emHull_mem_of_index L I M a (i r))

/-- Cardinality bound on the Ehrenfeucht–Mostowski Skolem hull:
`#(emHull L I M a) ≤ max (max #I L.card) ℵ₀` up to universe lifts. -/
theorem card_emHull_le (L : Language.{u, v}) (I : Type u₁) (M : Type w)
    [(skolemExpansionLanguage L).Structure M] (a : I → M) :
    Cardinal.lift.{max u v u₁, w} #(emHull L I M a) ≤
      max (max (Cardinal.lift.{max u v w, u₁} #I)
        (Cardinal.lift.{max w u₁, max u v} L.card)) ℵ₀ := by
  have h1 := Cardinal.lift_le.{u₁}.2 (card_skolemHull_le L M (Set.range a))
  simp only [Cardinal.lift_lift, Cardinal.lift_max, Cardinal.lift_aleph0] at h1
  have hrg : Cardinal.lift.{max u v u₁, w} #(Set.range a) ≤
      Cardinal.lift.{max u v w, u₁} #I := by
    simpa only [Cardinal.lift_lift] using
      Cardinal.lift_le.{max u v}.2 (Cardinal.mk_range_le_lift (f := a))
  exact h1.trans (max_le (max_le (hrg.trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _))

/-- The `L`-reduct `emHullReduct L I M a` of the Ehrenfeucht–Mostowski Skolem hull. -/
def emHullReduct (L : Language.{u, v}) (I : Type u₁) (M : Type w) [L.Structure M]
    [(skolemExpansionLanguage L).Structure M] [(skolemBaseLHom L).IsExpansionOn M] (a : I → M) :
    L.Substructure M :=
  (skolemBaseLHom L).substructureReduct (emHull L I M a)

/-- Definitional equality for `emHullReduct`. -/
theorem emHullReduct_def (L : Language.{u, v}) (I : Type u₁) (M : Type w) [L.Structure M]
    [(skolemExpansionLanguage L).Structure M] [(skolemBaseLHom L).IsExpansionOn M] (a : I → M) :
    emHullReduct L I M a = (skolemBaseLHom L).substructureReduct (emHull L I M a) := by
  rfl

/-- Every generator `a i` lies in `emHullReduct L I M a`. -/
theorem emHullReduct_mem_of_index (L : Language.{u, v}) (I : Type u₁) (M : Type w) [L.Structure M]
    [(skolemExpansionLanguage L).Structure M] [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (i : I) : a i ∈ emHullReduct L I M a :=
  emHull_mem_of_index L I M a i

/-- In a model of `skolemAxioms L`, `emHullReduct L I M a` is an elementary `L`-substructure. -/
theorem emHullReduct_isElementary (L : Language.{u, v}) (I : Type u₁) (M : Type w) [L.Structure M]
    [(skolemExpansionLanguage L).Structure M] [(skolemBaseLHom L).IsExpansionOn M]
    [M ⊨ skolemAxioms L] (a : I → M) :
    (emHullReduct L I M a).IsElementary :=
  skolemHull_reduct_isElementary L M (Set.range a)

/-! ### Part 4: Order-Type Invariance and Faithful Transport of Order Automorphisms -/

private theorem IsOrderIndiscernibleSeq.realize_of_order_equiv {L : Language.{u, v}}
    {I : Type u₁} [LinearOrder I] {M : Type w} [L.Structure M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq L I M a) {m : ℕ} (φ : L.BoundedFormula Empty m)
    {u₁ u₂ : Fin m → I} (hord : ∀ x y : Fin m, u₁ x < u₁ y ↔ u₂ x < u₂ y) :
    φ.Realize Empty.elim (a ∘ u₁) ↔ φ.Realize Empty.elim (a ∘ u₂) := by
  classical
  have heq_iff : ∀ x y : Fin m, u₁ x = u₁ y ↔ u₂ x = u₂ y := fun x y ↦
    ⟨fun h ↦ le_antisymm
        (not_lt.1 fun hlt ↦ lt_irrefl _ (h ▸ (hord y x).2 hlt))
        (not_lt.1 fun hlt ↦ lt_irrefl _ (h ▸ (hord x y).2 hlt)),
     fun h ↦ le_antisymm
        (not_lt.1 fun hlt ↦ lt_irrefl _ (h ▸ (hord y x).1 hlt))
        (not_lt.1 fun hlt ↦ lt_irrefl _ (h ▸ (hord x y).1 hlt))⟩
  let S₁ : Finset I := Finset.univ.image u₁
  let S₂ : Finset I := Finset.univ.image u₂
  have hmem₁ : ∀ x : Fin m, u₁ x ∈ S₁ := fun x ↦ Finset.mem_image_of_mem u₁ (Finset.mem_univ x)
  have hmem₂ : ∀ x : Fin m, u₂ x ∈ S₂ := fun x ↦ Finset.mem_image_of_mem u₂ (Finset.mem_univ x)
  let fwd : S₁ → S₂ := fun s ↦ ⟨u₂ (Classical.choose (Finset.mem_image.1 s.2)), hmem₂ _⟩
  let bwd : S₂ → S₁ := fun s ↦ ⟨u₁ (Classical.choose (Finset.mem_image.1 s.2)), hmem₁ _⟩
  have hfwd : ∀ x : Fin m, fwd ⟨u₁ x, hmem₁ x⟩ = ⟨u₂ x, hmem₂ x⟩ := fun x ↦
    Subtype.ext ((heq_iff _ x).1 (Classical.choose_spec (Finset.mem_image.1 (hmem₁ x))).2)
  have hbwd : ∀ x : Fin m, bwd ⟨u₂ x, hmem₂ x⟩ = ⟨u₁ x, hmem₁ x⟩ := fun x ↦
    Subtype.ext ((heq_iff _ x).2 (Classical.choose_spec (Finset.mem_image.1 (hmem₂ x))).2)
  let iso : S₁ ≃o S₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun s ↦ by
        rcases Finset.mem_image.1 s.2 with ⟨x, _, hx⟩
        have hs : s = ⟨u₁ x, hmem₁ x⟩ := Subtype.ext hx.symm
        rw [hs, hfwd, hbwd]
      right_inv := fun s ↦ by
        rcases Finset.mem_image.1 s.2 with ⟨x, _, hx⟩
        have hs : s = ⟨u₂ x, hmem₂ x⟩ := Subtype.ext hx.symm
        rw [hs, hbwd, hfwd]
      map_rel_iff' := fun {s t} ↦ by
        rcases Finset.mem_image.1 s.2 with ⟨x, _, hx⟩
        rcases Finset.mem_image.1 t.2 with ⟨y, _, hy⟩
        have hs : s = ⟨u₁ x, hmem₁ x⟩ := Subtype.ext hx.symm
        have ht : t = ⟨u₁ y, hmem₁ y⟩ := Subtype.ext hy.symm
        rw [hs, ht]
        change fwd ⟨u₁ x, hmem₁ x⟩ ≤ fwd ⟨u₁ y, hmem₁ y⟩ ↔ u₁ x ≤ u₁ y
        rw [hfwd, hfwd]
        change u₂ x ≤ u₂ y ↔ u₁ x ≤ u₁ y
        rw [← not_lt, ← not_lt, hord y x] }
  have hcard : S₁.card = S₂.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr iso.toEquiv
  let e₁ : Fin S₁.card ≃o S₁ := S₁.orderIsoOfFin rfl
  let e₂ : Fin S₁.card ≃o S₂ := S₂.orderIsoOfFin hcard.symm
  have he₂ : ∀ r : Fin S₁.card, iso (e₁ r) = e₂ r := by
    refine congrFun (strictMono_eq_of_range_eq
      (fun _ _ h ↦ iso.strictMono (e₁.strictMono h)) e₂.strictMono ?_)
    ext y
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e₂.symm y, hr ▸ e₂.apply_symm_apply y⟩,
      fun ⟨r, hr⟩ ↦ ⟨e₁.symm (iso.symm y), by simp only [OrderIso.apply_symm_apply]⟩⟩
  let p : Fin m → Fin S₁.card := fun x ↦ e₁.symm ⟨u₁ x, hmem₁ x⟩
  have hp₁ : ∀ x : Fin m, (e₁ (p x)).1 = u₁ x := fun x ↦
    congrArg Subtype.val (e₁.apply_symm_apply _)
  have hp₂ : ∀ x : Fin m, (e₂ (p x)).1 = u₂ x := fun x ↦ by
    rw [← he₂ (p x)]
    change (iso (e₁ (e₁.symm ⟨u₁ x, hmem₁ x⟩))).1 = u₂ x
    rw [e₁.apply_symm_apply]
    exact congrArg Subtype.val (hfwd x)
  let ψ : L.BoundedFormula Empty S₁.card :=
    BoundedFormula.relabel (fun r : Fin S₁.card ↦ (Sum.inr r : Empty ⊕ Fin S₁.card))
      (φ.toFormula.relabel (Sum.elim Empty.elim p))
  have hψ : ∀ w : Fin S₁.card → I,
      ψ.Realize Empty.elim (a ∘ w) ↔ φ.Realize Empty.elim (a ∘ w ∘ p) := fun w ↦ by
    simp only [ψ, BoundedFormula.realize_relabel]
    have hdef : ((a ∘ w) ∘ (Fin.natAdd S₁.card : Fin 0 → Fin (S₁.card + 0))) = default :=
      Subsingleton.elim _ _
    rw [hdef]
    change (φ.toFormula.relabel (Sum.elim Empty.elim p)).Realize _ ↔ _
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    exact iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) rfl)
  have hstep := ha S₁.card ψ (fun r ↦ (e₁ r).1) (fun r ↦ (e₂ r).1)
    (fun _ _ h ↦ e₁.strictMono h) (fun _ _ h ↦ e₂.strictMono h)
  rw [hψ, hψ, show (fun r ↦ (e₁ r).1) ∘ p = u₁ from funext hp₁,
    show (fun r ↦ (e₂ r).1) ∘ p = u₂ from funext hp₂] at hstep
  exact hstep

private theorem IsOrderIndiscernibleSeq.realize_comp_orderIso {L : Language.{u, v}}
    {I : Type u₁} [LinearOrder I] {M : Type w} [L.Structure M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq L I M a) (σ : I ≃o I) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (i : Fin k → I) :
    φ.Realize Empty.elim (a ∘ σ ∘ i) ↔ φ.Realize Empty.elim (a ∘ i) :=
  ha.realize_of_order_equiv φ (fun _ _ ↦ σ.lt_iff_lt)

private theorem term_eq_comp_orderIso {L' : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [L'.Structure M] {a : I → M} (ha : IsOrderIndiscernibleSeq L' I M a)
    (σ : I ≃o I) {k₁ k₂ : ℕ} (t₁ : L'.Term (Fin k₁)) (t₂ : L'.Term (Fin k₂))
    (i₁ : Fin k₁ → I) (i₂ : Fin k₂ → I)
    (h : t₁.realize (a ∘ i₁) = t₂.realize (a ∘ i₂)) :
    t₁.realize (a ∘ σ ∘ i₁) = t₂.realize (a ∘ σ ∘ i₂) := by
  let t₁' : L'.Term (Empty ⊕ Fin (k₁ + k₂)) := t₁.relabel (fun r ↦ Sum.inr (Fin.castAdd k₂ r))
  let t₂' : L'.Term (Empty ⊕ Fin (k₁ + k₂)) := t₂.relabel (fun r ↦ Sum.inr (Fin.natAdd k₁ r))
  have hstep := ha.realize_comp_orderIso σ (t₁'.bdEqual t₂') (Fin.append i₁ i₂)
  simp only [BoundedFormula.realize_bdEqual, t₁', t₂', Term.realize_relabel] at hstep
  have h1 : ∀ (u₁ : Fin k₁ → I) (u₂ : Fin k₂ → I),
      (Sum.elim Empty.elim (a ∘ Fin.append u₁ u₂) ∘
        fun r : Fin k₁ ↦ (Sum.inr (Fin.castAdd k₂ r) : Empty ⊕ Fin (k₁ + k₂))) = a ∘ u₁ := by
    intro u₁ u₂; funext r; simp [Fin.append_left]
  have h2 : ∀ (u₁ : Fin k₁ → I) (u₂ : Fin k₂ → I),
      (Sum.elim Empty.elim (a ∘ Fin.append u₁ u₂) ∘
        fun r : Fin k₂ ↦ (Sum.inr (Fin.natAdd k₁ r) : Empty ⊕ Fin (k₁ + k₂))) = a ∘ u₂ := by
    intro u₁ u₂; funext r; simp [Fin.append_right]
  have happ : σ ∘ Fin.append i₁ i₂ = Fin.append (σ ∘ i₁) (σ ∘ i₂) := by
    funext r; refine Fin.addCases ?_ ?_ r <;> intro s <;> simp
  rw [happ, h1, h2, h1, h2] at hstep
  exact hstep.2 h

private theorem exists_common_tuple_of_fin {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [(skolemExpansionLanguage L).Structure M] (a : I → M) {n : ℕ}
    (xs : Fin n → emHull L I M a) :
    ∃ (K : ℕ) (i : Fin K → I) (ts : Fin n → (skolemExpansionLanguage L).Term (Fin K)),
      ∀ r : Fin n, (ts r).realize (a ∘ i) = (xs r).1 := by
  classical
  have hrep : ∀ r : Fin n, ∃ (S : Finset I) (t' : (skolemExpansionLanguage L).Term S),
      t'.realize (fun s ↦ a s.1) = (xs r).1 := fun r ↦ by
    have hx : (xs r).1 ∈ skolemHull L M (Set.range a) := (xs r).2
    obtain ⟨t₀, ht₀⟩ := mem_skolemHull_iff.1 hx
    obtain ⟨S, t₁, ht₁⟩ := term_exists_finset_of_range a t₀
    exact ⟨S, t₁, ht₁.trans ht₀⟩
  choose Ss ts hts using hrep
  let S : Finset I := Finset.univ.biUnion Ss
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine ⟨S.card, fun k ↦ (e k).1, fun r ↦ (ts r).relabel
    (fun s ↦ e.symm ⟨s.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, s.2⟩⟩), fun r ↦ ?_⟩
  rw [Term.realize_relabel]
  have harg : ((a ∘ fun k ↦ (e k).1) ∘
      fun s : Ss r ↦ e.symm ⟨s.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, s.2⟩⟩) =
      fun s : Ss r ↦ a s.1 := by
    funext s; simp only [Function.comp_apply, OrderIso.apply_symm_apply]
  rw [harg, hts r]

private noncomputable def emSkolemAutFun (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M) (σ : I ≃o I)
    (x : emHull L I M a) : emHull L I M a :=
  have hx := mem_emHull_iff.1 x.2
  let t := Classical.choose (Classical.choose_spec hx)
  let i := Classical.choose (Classical.choose_spec (Classical.choose_spec hx))
  ⟨t.realize (a ∘ σ ∘ i),
    t.realize_mem (a ∘ σ ∘ i) (fun r ↦ emHull_mem_of_index L I M a (σ (i r)))⟩

private theorem emSkolemAutFun_term {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [(skolemExpansionLanguage L).Structure M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I)
    {k : ℕ} (t : (skolemExpansionLanguage L).Term (Fin k)) (i : Fin k → I)
    (hx : t.realize (a ∘ i) ∈ emHull L I M a) :
    (emSkolemAutFun L I M a σ ⟨t.realize (a ∘ i), hx⟩).1 = t.realize (a ∘ σ ∘ i) :=
  term_eq_comp_orderIso ha σ _ t _ i
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (mem_emHull_iff.1 hx)))).2

private theorem emSkolemAutFun_refl {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [(skolemExpansionLanguage L).Structure M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (x : emHull L I M a) :
    emSkolemAutFun L I M a (OrderIso.refl I) x = x := by
  obtain ⟨k, t, i, _, hti⟩ := mem_emHull_iff.1 x.2
  apply Subtype.ext
  have hx : x = ⟨t.realize (a ∘ i), hti.symm ▸ x.2⟩ := Subtype.ext hti.symm
  rw [hx, emSkolemAutFun_term ha]; rfl

private theorem emSkolemAutFun_trans {L : Language.{u, v}} {I : Type u₁} [LinearOrder I]
    {M : Type w} [(skolemExpansionLanguage L).Structure M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a)
    (σ₁ σ₂ : I ≃o I) (x : emHull L I M a) :
    emSkolemAutFun L I M a (σ₁.trans σ₂) x =
      emSkolemAutFun L I M a σ₂ (emSkolemAutFun L I M a σ₁ x) := by
  obtain ⟨k, t, i, _, hti⟩ := mem_emHull_iff.1 x.2
  apply Subtype.ext
  have hx : x = ⟨t.realize (a ∘ i), hti.symm ▸ x.2⟩ := Subtype.ext hti.symm
  have h1 : emSkolemAutFun L I M a σ₁ x =
      ⟨t.realize (a ∘ σ₁ ∘ i),
        t.realize_mem (a ∘ σ₁ ∘ i) (fun r ↦ emHull_mem_of_index L I M a (σ₁ (i r)))⟩ :=
    Subtype.ext (by rw [hx, emSkolemAutFun_term ha])
  rw [h1, emSkolemAutFun_term ha, hx, emSkolemAutFun_term ha]; rfl

/-- Canonical `L^Sk`-automorphism of `emHull L I M a` induced by an order automorphism
`σ : I ≃o I` of the index order. -/
noncomputable def emSkolemAutOfOrderIso (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) :
    emHull L I M a ≃[skolemExpansionLanguage L] emHull L I M a where
  toFun := emSkolemAutFun L I M a σ
  invFun := emSkolemAutFun L I M a σ.symm
  left_inv x := by
    rw [← emSkolemAutFun_trans ha σ σ.symm x, OrderIso.self_trans_symm, emSkolemAutFun_refl ha]
  right_inv x := by
    rw [← emSkolemAutFun_trans ha σ.symm σ x, OrderIso.symm_trans_self, emSkolemAutFun_refl ha]
  map_fun' {n} f xs := by
    obtain ⟨K, i, ts, hts⟩ := exists_common_tuple_of_fin a xs
    apply Subtype.ext
    have hfun : (Structure.funMap f xs : emHull L I M a).1 = (Term.func f ts).realize (a ∘ i) := by
      simp only [Term.realize]
      change Structure.funMap f (fun r ↦ (xs r).1) = Structure.funMap f (fun r ↦ (ts r).realize _)
      congr 1; funext r; exact (hts r).symm
    have hlhs : (Structure.funMap f xs : emHull L I M a) =
        ⟨(Term.func f ts).realize (a ∘ i), hfun ▸ (Structure.funMap f xs).2⟩ := Subtype.ext hfun
    rw [hlhs, emSkolemAutFun_term ha]
    simp only [Term.realize]
    change Structure.funMap f (fun r ↦ (ts r).realize (a ∘ σ ∘ i)) =
      Structure.funMap f (fun r ↦ (emSkolemAutFun L I M a σ (xs r)).1)
    congr 1; funext r
    have hxr : xs r = ⟨(ts r).realize (a ∘ i), (hts r).symm ▸ (xs r).2⟩ := Subtype.ext (hts r).symm
    rw [hxr, emSkolemAutFun_term ha]
  map_rel' {n} R xs := by
    obtain ⟨K, i, ts, hts⟩ := exists_common_tuple_of_fin a xs
    have h1 : ∀ r, (emSkolemAutFun L I M a σ (xs r)).1 = (ts r).realize (a ∘ σ ∘ i) := fun r ↦ by
      have hxr : xs r = ⟨(ts r).realize (a ∘ i), (hts r).symm ▸ (xs r).2⟩ :=
        Subtype.ext (hts r).symm
      rw [hxr, emSkolemAutFun_term ha]
    have hstep := ha.realize_comp_orderIso σ
      (BoundedFormula.rel R (fun r ↦ (ts r).relabel Sum.inr)) i
    change Structure.RelMap R (fun r ↦ ((ts r).relabel Sum.inr).realize
        (Sum.elim Empty.elim (a ∘ σ ∘ i))) ↔
      Structure.RelMap R (fun r ↦ ((ts r).relabel Sum.inr).realize
        (Sum.elim Empty.elim (a ∘ i))) at hstep
    have hterm : ∀ (u : Fin K → I) (r : Fin n),
        ((ts r).relabel (Sum.inr : Fin K → Empty ⊕ Fin K)).realize
          (Sum.elim (Empty.elim : Empty → M) (a ∘ u)) = (ts r).realize (a ∘ u) := fun u r ↦ by
      rw [Term.realize_relabel]; rfl
    change Structure.RelMap R (fun r ↦ (emSkolemAutFun L I M a σ (xs r)).1) ↔
      Structure.RelMap R (fun r ↦ (xs r).1)
    have hl : (fun r ↦ (emSkolemAutFun L I M a σ (xs r)).1) =
        fun r ↦ ((ts r).relabel Sum.inr).realize (Sum.elim Empty.elim (a ∘ σ ∘ i)) :=
      funext fun r ↦ (h1 r).trans (hterm (σ ∘ i) r).symm
    have hr : (fun r ↦ (xs r).1) =
        fun r ↦ ((ts r).relabel Sum.inr).realize (Sum.elim Empty.elim (a ∘ i)) :=
      funext fun r ↦ (hts r).symm.trans (hterm i r).symm
    rw [hl, hr]
    exact hstep

/-- Action of `emSkolemAutOfOrderIso` on a generator `a i`. -/
@[simp]
theorem emSkolemAutOfOrderIso_apply_gen (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) (i : I) :
    emSkolemAutOfOrderIso L I M a ha σ ⟨a i, emHull_mem_of_index L I M a i⟩ =
      ⟨a (σ i), emHull_mem_of_index L I M a (σ i)⟩ :=
  Subtype.ext (emSkolemAutFun_term ha σ (Term.var (0 : Fin 1)) (fun _ ↦ i)
    (emHull_mem_of_index L I M a i))

/-- Functoriality on identity for `emSkolemAutOfOrderIso`. -/
@[simp]
theorem emSkolemAutOfOrderIso_refl (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) :
    emSkolemAutOfOrderIso L I M a ha (OrderIso.refl I) =
      FirstOrder.Language.Equiv.refl (skolemExpansionLanguage L) (emHull L I M a) := by
  ext x
  exact congrArg Subtype.val (emSkolemAutFun_refl ha x)

/-- Functoriality on composition for `emSkolemAutOfOrderIso`. -/
theorem emSkolemAutOfOrderIso_trans (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ₁ σ₂ : I ≃o I) :
    emSkolemAutOfOrderIso L I M a ha (σ₁.trans σ₂) =
      (emSkolemAutOfOrderIso L I M a ha σ₂).comp (emSkolemAutOfOrderIso L I M a ha σ₁) := by
  ext x
  exact congrArg Subtype.val (emSkolemAutFun_trans ha σ₁ σ₂ x)

/-- Functoriality on inverses for `emSkolemAutOfOrderIso`. -/
@[simp]
theorem emSkolemAutOfOrderIso_symm (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [(skolemExpansionLanguage L).Structure M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) :
    emSkolemAutOfOrderIso L I M a ha σ.symm = (emSkolemAutOfOrderIso L I M a ha σ).symm := by
  rfl

/-- Canonical `L`-automorphism of `emHullReduct L I M a` obtained as the `L`-reduct of
`emSkolemAutOfOrderIso`. -/
noncomputable def emAutOfOrderIso (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) :
    emHullReduct L I M a ≃[L] emHullReduct L I M a where
  toFun x := ⟨(emSkolemAutOfOrderIso L I M a ha σ ⟨x.1, x.2⟩).1,
    (emSkolemAutOfOrderIso L I M a ha σ ⟨x.1, x.2⟩).2⟩
  invFun x := ⟨(emSkolemAutOfOrderIso L I M a ha σ.symm ⟨x.1, x.2⟩).1,
    (emSkolemAutOfOrderIso L I M a ha σ.symm ⟨x.1, x.2⟩).2⟩
  left_inv x := Subtype.ext (congrArg Subtype.val
    ((emSkolemAutOfOrderIso L I M a ha σ).symm_apply_apply ⟨x.1, x.2⟩))
  right_inv x := Subtype.ext (congrArg Subtype.val
    ((emSkolemAutOfOrderIso L I M a ha σ).apply_symm_apply ⟨x.1, x.2⟩))
  map_fun' {n} f xs := by
    apply Subtype.ext
    have hmap := congrArg Subtype.val
      ((emSkolemAutOfOrderIso L I M a ha σ).map_fun ((skolemBaseLHom L).onFunction f)
        (fun r ↦ ⟨(xs r).1, (xs r).2⟩))
    change (emSkolemAutOfOrderIso L I M a ha σ
        ⟨Structure.funMap f (fun r ↦ (xs r).1), (Structure.funMap f xs).2⟩).1 =
      Structure.funMap f (fun r ↦ (emSkolemAutOfOrderIso L I M a ha σ ⟨(xs r).1, (xs r).2⟩).1)
    have h1 : (⟨Structure.funMap f (fun r ↦ (xs r).1), (Structure.funMap f xs).2⟩ :
        emHull L I M a) =
        Structure.funMap ((skolemBaseLHom L).onFunction f) (fun r ↦ ⟨(xs r).1, (xs r).2⟩) :=
      Subtype.ext ((skolemBaseLHom L).map_onFunction f (fun r ↦ (xs r).1)).symm
    rw [h1, hmap]
    exact (skolemBaseLHom L).map_onFunction f _
  map_rel' {n} R xs := by
    have hmap := (emSkolemAutOfOrderIso L I M a ha σ).map_rel ((skolemBaseLHom L).onRelation R)
      (fun r ↦ ⟨(xs r).1, (xs r).2⟩)
    change Structure.RelMap R
        (fun r ↦ (emSkolemAutOfOrderIso L I M a ha σ ⟨(xs r).1, (xs r).2⟩).1) ↔
      Structure.RelMap R (fun r ↦ (xs r).1)
    rw [← (skolemBaseLHom L).map_onRelation R, ← (skolemBaseLHom L).map_onRelation R]
    exact hmap

/-- Action of `emAutOfOrderIso` on a generator `a i`. -/
@[simp]
theorem emAutOfOrderIso_apply_gen (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) (i : I) :
    emAutOfOrderIso L I M a ha σ ⟨a i, emHullReduct_mem_of_index L I M a i⟩ =
      ⟨a (σ i), emHullReduct_mem_of_index L I M a (σ i)⟩ :=
  Subtype.ext (congrArg Subtype.val (emSkolemAutOfOrderIso_apply_gen L I M a ha σ i))

/-- Functoriality on identity for `emAutOfOrderIso`. -/
@[simp]
theorem emAutOfOrderIso_refl (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) :
    emAutOfOrderIso L I M a ha (OrderIso.refl I) =
      FirstOrder.Language.Equiv.refl L (emHullReduct L I M a) := by
  ext x
  exact congrArg Subtype.val (emSkolemAutFun_refl ha ⟨x.1, x.2⟩)

/-- Functoriality on composition for `emAutOfOrderIso`. -/
theorem emAutOfOrderIso_trans (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ₁ σ₂ : I ≃o I) :
    emAutOfOrderIso L I M a ha (σ₁.trans σ₂) =
      (emAutOfOrderIso L I M a ha σ₂).comp (emAutOfOrderIso L I M a ha σ₁) := by
  ext x
  exact congrArg Subtype.val (emSkolemAutFun_trans ha σ₁ σ₂ ⟨x.1, x.2⟩)

/-- Functoriality on inverses for `emAutOfOrderIso`. -/
@[simp]
theorem emAutOfOrderIso_symm (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a) (σ : I ≃o I) :
    emAutOfOrderIso L I M a ha σ.symm = (emAutOfOrderIso L I M a ha σ).symm := by
  rfl

/-- **Faithful Transport of Order Automorphisms**: When `a : I → M` is injective, the map
`σ ↦ emAutOfOrderIso ... σ` embeds `I ≃o I` injectively into `Aut_L(emHullReduct L I M a)`. -/
theorem emAutOfOrderIso_injective (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] (a : I → M)
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a)
    (hinj : Function.Injective a) :
    Function.Injective (emAutOfOrderIso L I M a ha) := by
  intro σ₁ σ₂ hEq
  ext i
  have h := congrArg (fun f ↦ (f ⟨a i, emHullReduct_mem_of_index L I M a i⟩).1) hEq
  simp only [emAutOfOrderIso_apply_gen] at h
  exact hinj h

/-! ### Part 5: Upper Bound on Realized `1`-Types Over Cuts and Finite Subsets -/

private theorem exists_finset_constants_of_term {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {A : Set N} {α : Type*} :
    ∀ t : L[[A]].Term α,
      ∃ (S : Finset A) (t' : L.Term (S ⊕ α)),
        ∀ v : α → N, t.realize v = t'.realize (Sum.elim (fun s ↦ (s.1 : N)) v)
  | Term.var x => ⟨∅, Term.var (Sum.inr x), fun _ ↦ rfl⟩
  | Term.func f ts => by
    classical
    cases f with
    | inl g =>
      have hts : ∀ r, ∃ (S : Finset A) (t' : L.Term (S ⊕ α)),
          ∀ v : α → N, (ts r).realize v = t'.realize (Sum.elim (fun s ↦ (s.1 : N)) v) :=
        fun r ↦ exists_finset_constants_of_term (ts r)
      choose Ss t's ht's using hts
      let S : Finset A := Finset.univ.biUnion Ss
      refine ⟨S, Term.func g (fun r ↦ (t's r).relabel
        (Sum.map (fun s ↦ ⟨s.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, s.2⟩⟩) id)),
        fun v ↦ ?_⟩
      simp only [Term.realize]
      change Structure.funMap g (fun r ↦ (ts r).realize v) = _
      congr 1; funext r; rw [Term.realize_relabel]
      have harg : (Sum.elim (fun s : S ↦ (s.1 : N)) v ∘
          Sum.map (fun s : Ss r ↦ (⟨s.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, s.2⟩⟩ : S))
            id) = Sum.elim (fun s : Ss r ↦ (s.1 : N)) v := by ext (s | x) <;> rfl
      rw [harg, ht's r v]
    | inr c =>
      cases ‹ℕ› with
      | zero => exact ⟨{c}, Term.var (Sum.inl ⟨c, Finset.mem_singleton_self c⟩), fun _ ↦ rfl⟩
      | succ _ => exact PEmpty.elim c

private theorem exists_finset_constants_of_boundedFormula {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {A : Set N} {α : Type*} :
    ∀ {k : ℕ} (ψ : L[[A]].BoundedFormula α k),
      ∃ (S : Finset A) (φ : L.BoundedFormula (S ⊕ α) k),
        ∀ (v : α → N) (xs : Fin k → N),
          ψ.Realize v xs ↔ φ.Realize (Sum.elim (fun s ↦ (s.1 : N)) v) xs
  | _, BoundedFormula.falsum => ⟨∅, BoundedFormula.falsum, fun _ _ ↦ Iff.rfl⟩
  | k, BoundedFormula.equal t₁ t₂ => by
    classical
    obtain ⟨S₁, s₁, hs₁⟩ := exists_finset_constants_of_term t₁
    obtain ⟨S₂, s₂, hs₂⟩ := exists_finset_constants_of_term t₂
    let S : Finset A := S₁ ∪ S₂
    let mkLift : ∀ {S₀ : Finset A}, S₀ ⊆ S → S₀ ⊕ (α ⊕ Fin k) → (S ⊕ α) ⊕ Fin k := fun hsub ↦
      Sum.elim (fun c ↦ Sum.inl (Sum.inl ⟨c.1, hsub c.2⟩))
        (Sum.elim (fun a ↦ Sum.inl (Sum.inr a)) Sum.inr)
    let lift₁ := mkLift (Finset.subset_union_left (s₂ := S₂))
    let lift₂ := mkLift (Finset.subset_union_right (s₁ := S₁))
    refine ⟨S, BoundedFormula.equal (s₁.relabel lift₁) (s₂.relabel lift₂), fun v xs ↦ ?_⟩
    change (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)) ↔
      (s₁.relabel lift₁).realize (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs) =
        (s₂.relabel lift₂).realize (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs)
    rw [hs₁, hs₂, Term.realize_relabel, Term.realize_relabel]
    have h1 : (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs ∘ lift₁) =
        Sum.elim (fun s : S₁ ↦ (s.1 : N)) (Sum.elim v xs) := by ext (c | (a | r)) <;> rfl
    have h2 : (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs ∘ lift₂) =
        Sum.elim (fun s : S₂ ↦ (s.1 : N)) (Sum.elim v xs) := by ext (c | (a | r)) <;> rfl
    rw [h1, h2]
  | k, BoundedFormula.rel R ts => by
    classical
    cases R with
    | inl R₀ =>
      have hts : ∀ r, ∃ (S : Finset A) (s : L.Term (S ⊕ (α ⊕ Fin k))),
          ∀ w, (ts r).realize w = s.realize (Sum.elim (fun c ↦ (c.1 : N)) w) :=
        fun r ↦ exists_finset_constants_of_term (ts r)
      choose Ss ss hss using hts
      let S : Finset A := Finset.univ.biUnion Ss
      let liftR : ∀ r, Ss r ⊕ (α ⊕ Fin k) → (S ⊕ α) ⊕ Fin k := fun r ↦
        Sum.elim (fun c ↦ Sum.inl (Sum.inl ⟨c.1, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, c.2⟩⟩))
          (Sum.elim (fun a ↦ Sum.inl (Sum.inr a)) Sum.inr)
      refine ⟨S, BoundedFormula.rel R₀ (fun r ↦ (ss r).relabel (liftR r)), fun v xs ↦ ?_⟩
      change Structure.RelMap R₀ (fun r ↦ (ts r).realize (Sum.elim v xs)) ↔
        Structure.RelMap R₀ (fun r ↦ ((ss r).relabel (liftR r)).realize
          (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs))
      have harg : (fun r ↦ ((ss r).relabel (liftR r)).realize
          (Sum.elim (Sum.elim (fun s : S ↦ (s.1 : N)) v) xs)) =
          (fun r ↦ (ts r).realize (Sum.elim v xs)) := by
        funext r; rw [Term.realize_relabel, hss r]; congr 1; ext (c | (a | j)) <;> rfl
      rw [harg]
    | inr e => exact Empty.elim e
  | k, BoundedFormula.imp ψ₁ ψ₂ => by
    classical
    obtain ⟨S₁, φ₁, h₁⟩ := exists_finset_constants_of_boundedFormula ψ₁
    obtain ⟨S₂, φ₂, h₂⟩ := exists_finset_constants_of_boundedFormula ψ₂
    let S : Finset A := S₁ ∪ S₂
    let mkTf : ∀ {S₀ : Finset A}, S₀ ⊆ S → S₀ ⊕ α → L.Term (S ⊕ α) := fun hsub ↦
      Sum.elim (fun c ↦ Term.var (Sum.inl ⟨c.1, hsub c.2⟩)) (fun a ↦ Term.var (Sum.inr a))
    let tf₁ := mkTf (Finset.subset_union_left (s₂ := S₂))
    let tf₂ := mkTf (Finset.subset_union_right (s₁ := S₁))
    refine ⟨S, BoundedFormula.imp (φ₁.subst tf₁) (φ₂.subst tf₂), fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_subst, h₁, h₂]
    have harg₁ : (fun x : S₁ ⊕ α ↦ (tf₁ x).realize (Sum.elim (fun s : S ↦ (s.1 : N)) v)) =
        Sum.elim (fun s : S₁ ↦ (s.1 : N)) v := by ext (c | a) <;> rfl
    have harg₂ : (fun x : S₂ ⊕ α ↦ (tf₂ x).realize (Sum.elim (fun s : S ↦ (s.1 : N)) v)) =
        Sum.elim (fun s : S₂ ↦ (s.1 : N)) v := by ext (c | a) <;> rfl
    rw [harg₁, harg₂]
  | _, BoundedFormula.all ψ => by
    obtain ⟨S, φ, h⟩ := exists_finset_constants_of_boundedFormula ψ
    exact ⟨S, BoundedFormula.all φ, fun v xs ↦ by simp only [BoundedFormula.realize_all, h]⟩

private theorem exists_finset_constants_of_formula {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {A : Set N} {α : Type*} (ψ : L[[A]].Formula α) :
    ∃ (S : Finset A) (φ : L.Formula (S ⊕ α)),
      ∀ v : α → N, ψ.Realize v ↔ φ.Realize (Sum.elim (fun s ↦ (s.1 : N)) v) := by
  obtain ⟨S, φ, hφ⟩ := exists_finset_constants_of_boundedFormula (k := 0) ψ
  exact ⟨S, φ, fun v ↦ hφ v default⟩

private theorem sameTupleTypeOver_of_elementarySubstructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {S : L.Substructure M} (hS : S.IsElementary) (A : Set S) {x y : S}
    (h : L.SameTupleTypeOver (Subtype.val '' A) (fun _ : Unit ↦ x.1) (fun _ : Unit ↦ y.1)) :
    L.SameTupleTypeOver A (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) := by
  let S_el : L.ElementarySubstructure M := ⟨S, hS⟩
  intro ψ
  obtain ⟨F, φ, hφ⟩ := exists_finset_constants_of_formula ψ
  have hreal : ∀ z : S, ψ.Realize (fun _ : Unit ↦ z) ↔
      φ.Realize (Sum.elim (fun c : F ↦ (c.1.1 : M)) (fun _ : Unit ↦ z.1)) := fun z ↦ by
    rw [hφ]
    have hm := (S_el.subtype.map_formula φ
      (Sum.elim (fun c : F ↦ (c.1 : S_el)) (fun _ : Unit ↦ (z : S_el)))).symm
    have hcomp : ((S_el.subtype : S_el → M) ∘
        Sum.elim (fun c : F ↦ (c.1 : S_el)) (fun _ : Unit ↦ (z : S_el))) =
        Sum.elim (fun c : F ↦ (c.1.1 : M)) (fun _ : Unit ↦ z.1) := by ext (c | u) <;> rfl
    rwa [hcomp] at hm
  let tf : F ⊕ Unit → L[[Subtype.val '' A]].Term Unit :=
    Sum.elim
      (fun c : F ↦ (L.con (⟨c.1.1.1, ⟨c.1.1, c.1.2, rfl⟩⟩ : Subtype.val '' A)).term)
      (fun u : Unit ↦ Term.var u)
  let ψM : L[[Subtype.val '' A]].Formula Unit :=
    ((L.lhomWithConstants (Subtype.val '' A)).onFormula φ).subst tf
  have hψM : ∀ z : S, ψM.Realize (fun _ : Unit ↦ z.1) ↔
      φ.Realize (Sum.elim (fun c : F ↦ (c.1.1 : M)) (fun _ : Unit ↦ z.1)) := fun z ↦ by
    change BoundedFormula.Realize (((L.lhomWithConstants _).onFormula φ).subst tf)
      (fun _ : Unit ↦ z.1) default ↔ _
    rw [BoundedFormula.realize_subst]
    change ((L.lhomWithConstants _).onFormula φ).Realize _ ↔ _
    rw [LHom.realize_onFormula]
    have harg : (fun p : F ⊕ Unit ↦ (tf p).realize (fun _ : Unit ↦ z.1)) =
        Sum.elim (fun c : F ↦ (c.1.1 : M)) (fun _ : Unit ↦ z.1) := by ext (c | u) <;> rfl
    rw [harg]
  rw [hreal x, hreal y, ← hψM x, ← hψM y]
  exact h ψM

private theorem sameTupleTypeOver_skolemTerm_of_order_equiv {L : Language.{u, v}} {I : Type u₁}
    [LinearOrder I] {M : Type w} [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] {a : I → M}
    (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a)
    {C : Set I} {k : ℕ} (t : (skolemExpansionLanguage L).Term (Fin k))
    {j₁ j₂ : Fin k → I}
    (hord : ∀ (S : Finset I), (∀ c ∈ S, c ∈ C) →
      ∀ (x y : S ⊕ Fin k),
        Sum.elim (fun c : S ↦ c.1) j₁ x < Sum.elim (fun c : S ↦ c.1) j₁ y ↔
          Sum.elim (fun c : S ↦ c.1) j₂ x < Sum.elim (fun c : S ↦ c.1) j₂ y) :
    L.SameTupleTypeOver (a '' C)
      (fun _ : Unit ↦ t.realize (a ∘ j₁)) (fun _ : Unit ↦ t.realize (a ∘ j₂)) := by
  classical
  intro ψ
  obtain ⟨F, φ, hφ⟩ := exists_finset_constants_of_formula ψ
  let idxOf : F → I := fun c ↦ Classical.choose c.1.2
  have hidx_mem : ∀ c : F, idxOf c ∈ C := fun c ↦ (Classical.choose_spec c.1.2).1
  have hidx_eq : ∀ c : F, a (idxOf c) = c.1.1 := fun c ↦ (Classical.choose_spec c.1.2).2
  let S : Finset I := Finset.univ.image idxOf
  have hSC : ∀ c ∈ S, c ∈ C := fun c hc ↦ by
    rcases Finset.mem_image.1 hc with ⟨d, _, rfl⟩; exact hidx_mem d
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let φSk : (skolemExpansionLanguage L).Formula (F ⊕ Unit) := (skolemBaseLHom L).onFormula φ
  let tf : F ⊕ Unit → (skolemExpansionLanguage L).Term (Fin (S.card + k)) :=
    Sum.elim
      (fun c ↦ Term.var (Fin.castAdd k
        (eS.symm ⟨idxOf c, Finset.mem_image_of_mem idxOf (Finset.mem_univ c)⟩)))
      (fun _ ↦ t.relabel (Fin.natAdd S.card))
  let Φ : (skolemExpansionLanguage L).BoundedFormula Empty (S.card + k) :=
    BoundedFormula.relabel (fun r : Fin (S.card + k) ↦ (Sum.inr r : Empty ⊕ Fin (S.card + k)))
      (φSk.subst tf)
  have hΦ : ∀ j : Fin k → I,
      Φ.Realize Empty.elim (a ∘ Fin.append (fun p ↦ (eS p).1) j) ↔
        ψ.Realize (fun _ : Unit ↦ t.realize (a ∘ j)) := fun j ↦ by
    rw [hφ]
    simp only [Φ, BoundedFormula.realize_relabel]
    have hdef : ((a ∘ Fin.append (fun p ↦ (eS p).1) j) ∘
        (Fin.natAdd (S.card + k) : Fin 0 → Fin (S.card + k + 0))) = default :=
      Subsingleton.elim _ _
    have harg : (Sum.elim (Empty.elim : Empty → M)
        ((a ∘ Fin.append (fun p ↦ (eS p).1) j) ∘ Fin.castAdd 0) ∘
        fun r : Fin (S.card + k) ↦ (Sum.inr r : Empty ⊕ Fin (S.card + k))) =
        a ∘ Fin.append (fun p ↦ (eS p).1) j := by ext r; rfl
    rw [hdef, harg, BoundedFormula.realize_subst]
    change φSk.Realize (M := M) _ ↔ _
    rw [show φSk.Realize (M := M) _ ↔ φ.Realize (M := M) _ from
      LHom.realize_onFormula (skolemBaseLHom L) φ]
    have hsub : (fun x : F ⊕ Unit ↦ (tf x).realize (a ∘ Fin.append (fun p ↦ (eS p).1) j)) =
        Sum.elim (fun c : F ↦ (c.1 : M)) (fun _ : Unit ↦ t.realize (a ∘ j)) := by
      ext (c | u)
      · simp only [tf, Sum.elim_inl, Term.realize_var, Function.comp_apply, Fin.append_left,
          OrderIso.apply_symm_apply]
        exact hidx_eq c
      · simp only [tf, Sum.elim_inr, Term.realize_relabel]
        congr 1; funext r; simp [Fin.append_right]
    rw [hsub]
  have hord' : ∀ x y : Fin (S.card + k),
      Fin.append (fun p ↦ (eS p).1) j₁ x < Fin.append (fun p ↦ (eS p).1) j₁ y ↔
        Fin.append (fun p ↦ (eS p).1) j₂ x < Fin.append (fun p ↦ (eS p).1) j₂ y := fun x y ↦ by
    let toSum : Fin (S.card + k) → S ⊕ Fin k := Fin.addCases (fun p ↦ Sum.inl (eS p)) Sum.inr
    have hu : ∀ (j : Fin k → I) (z : Fin (S.card + k)),
        Fin.append (fun p ↦ (eS p).1) j z = Sum.elim (fun c : S ↦ c.1) j (toSum z) := fun j z ↦ by
      refine Fin.addCases ?_ ?_ z <;> intro r <;> simp [toSum]
    simp only [hu]
    exact hord S hSC (toSum x) (toSum y)
  rw [← hΦ j₁, ← hΦ j₂]
  exact ha.realize_of_order_equiv Φ hord'

private theorem card_sigma_skolemTerm_le (L : Language.{u, v}) :
    #(Σ k : ℕ, (skolemExpansionLanguage L).Term (Fin k)) ≤ max L.card ℵ₀ := by
  have heq : #(Σ k : ℕ, (skolemExpansionLanguage L).Term (Fin k)) =
      #(Σ k : ℕ, (skolemExpansionLanguage L).Term (Empty ⊕ Fin k)) :=
    Cardinal.mk_congr
      { toFun := fun ⟨k, t⟩ ↦ ⟨k, t.relabel Sum.inr⟩
        invFun := fun ⟨k, t⟩ ↦ ⟨k, t.relabel (Sum.elim Empty.elim id)⟩
        left_inv := fun ⟨k, t⟩ ↦ Sigma.ext rfl (heq_of_eq (by simp))
        right_inv := fun ⟨k, t⟩ ↦ Sigma.ext rfl (heq_of_eq (by
          have h : (Sum.inr ∘ Sum.elim Empty.elim (id : Fin k → Fin k)) = id := by
            ext (e | r)
            · exact Empty.elim e
            · rfl
          simp [h])) }
  rw [heq, Term.card_sigma]
  have hfn : #(Empty ⊕ Σ i, (skolemExpansionLanguage L).Functions i) ≤ max L.card ℵ₀ := by
    rw [Cardinal.mk_sum, Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_uzero]
    have hle : #(Σ i, (skolemExpansionLanguage L).Functions i) ≤
        (skolemExpansionLanguage L).card := by
      rw [Language.card_eq_card_functions_add_card_relations, Cardinal.mk_sigma]
      have hsum : (Cardinal.sum fun i ↦ #((skolemExpansionLanguage L).Functions i)) =
          Cardinal.sum fun i ↦ Cardinal.lift.{v} #((skolemExpansionLanguage L).Functions i) :=
        congrArg Cardinal.sum (funext fun _ ↦ (Cardinal.lift_id' _).symm)
      rw [hsum]
      exact le_add_right le_rfl
    exact hle.trans (card_skolemExpansionLanguage_le L)
  exact max_le (le_max_right _ _) hfn

private theorem card_subset_range_le_max_card {α : Type (max u v)} {β : Type (max u v w)}
    {L : Language.{u, v}} {P : Set β} (Φ : α → β) (hcov : P ⊆ Set.range Φ)
    (hdom : #α ≤ max L.card ℵ₀) :
    #P ≤ max (Cardinal.lift.{w, max u v} L.card) ℵ₀ := by
  have h1 : #P ≤ #(Set.range Φ) := Cardinal.mk_le_mk_of_subset hcov
  have h2 : #(Set.range Φ) ≤ Cardinal.lift.{w, max u v} #α := by
    have h := Cardinal.mk_range_le_lift (f := Φ)
    rw [Cardinal.lift_id'.{max u v, max u v w}] at h
    exact h.trans (le_of_eq (congrFun Cardinal.lift_umax.{max u v, w} #α))
  have h3 : Cardinal.lift.{w, max u v} #α ≤ max (Cardinal.lift.{w, max u v} L.card) ℵ₀ := by
    simpa only [Cardinal.lift_max, Cardinal.lift_aleph0] using
      Cardinal.lift_le.{w, max u v}.2 hdom
  exact (h1.trans h2).trans h3

/-- **Upper Bound on Realized `1`-Types Over a Cut**: For any downward-closed cut `C : Set I`,
the set of complete `1`-types over `a '' C` realized in `emHullReduct L I M a` by elements of
the upper-cut hull `skolemHull L M (a '' Cᶜ)` has cardinality at most `max L.card ℵ₀`. -/
theorem card_realizedOneTypes_over_cut_le (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] [M ⊨ skolemAxioms L]
    (a : I → M) (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a)
    [Nonempty (emHullReduct L I M a)]
    (C : Set I) (hC : IsLowerSet C) :
    let E := emHullReduct L I M a
    let A : Set E := {x : E | x.1 ∈ a '' C}
    #{p : (L[[A]].completeTheory E).CompleteType Unit |
        ∃ x : E, x.1 ∈ skolemHull L M (a '' Cᶜ) ∧
          p = (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦ x)} ≤
      max (Cardinal.lift.{w, max u v} L.card) ℵ₀ := by
  classical
  intro E A
  have hsubA : Subtype.val '' A ⊆ a '' C := fun _ ⟨_, hx, h⟩ ↦ h ▸ hx
  let p₀ : (L[[A]].completeTheory E).CompleteType Unit :=
    (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦ Classical.arbitrary E)
  let dom := Σ k : ℕ, (skolemExpansionLanguage L).Term (Fin k)
  let Φ : dom → (L[[A]].completeTheory E).CompleteType Unit := fun ⟨k, t⟩ ↦
    if h : ∃ (j : Fin k → I), StrictMono j ∧ (∀ r, j r ∉ C) then
      let j := Classical.choose h
      (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦
        (⟨t.realize (a ∘ j),
          t.realize_mem (a ∘ j) (fun r ↦ emHull_mem_of_index L I M a (j r))⟩ : E))
    else p₀
  refine card_subset_range_le_max_card Φ ?_ (card_sigma_skolemTerm_le L)
  rintro p ⟨x, hx, rfl⟩
  have hx' : x.1 ∈ emHull L (↥Cᶜ) M (a ∘ Subtype.val) := by
    have hrg : Set.range (a ∘ (Subtype.val : ↥Cᶜ → I)) = a '' Cᶜ := by
      ext y; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Subtype.exists,
        exists_prop]
    rwa [emHull_def, hrg]
  obtain ⟨k, t, j', hj', htj'⟩ := mem_emHull_iff.1 hx'
  let j : Fin k → I := fun r ↦ (j' r).1
  have hj_mono : StrictMono j := fun _ _ h ↦ hj' h
  have hj_out : ∀ r, j r ∉ C := fun r ↦ (j' r).2
  have hex : ∃ (j₀ : Fin k → I), StrictMono j₀ ∧ (∀ r, j₀ r ∉ C) := ⟨j, hj_mono, hj_out⟩
  refine ⟨⟨k, t⟩, ?_⟩
  dsimp only [Φ]
  split_ifs
  let j₀ := Classical.choose hex
  have hj₀ : StrictMono j₀ ∧ (∀ r, j₀ r ∉ C) := Classical.choose_spec hex
  have hlt_cut : ∀ (c : I), c ∈ C → ∀ (q : I), q ∉ C → c < q := fun c hc q hq ↦ by
    by_contra hle; exact hq (hC (not_lt.1 hle) hc)
  have hsameM : L.SameTupleTypeOver (a '' C)
      (fun _ : Unit ↦ t.realize (a ∘ j₀)) (fun _ : Unit ↦ t.realize (a ∘ j)) := by
    apply sameTupleTypeOver_skolemTerm_of_order_equiv ha t
    intro S hSC u v
    cases u with
    | inl c =>
      cases v with
      | inl c' => exact Iff.rfl
      | inr r => exact ⟨fun _ ↦ hlt_cut c.1 (hSC c.1 c.2) (j r) (hj_out r),
          fun _ ↦ hlt_cut c.1 (hSC c.1 c.2) (j₀ r) (hj₀.2 r)⟩
    | inr r =>
      cases v with
      | inl c =>
        exact ⟨fun h ↦ absurd h (not_lt_of_gt (hlt_cut c.1 (hSC c.1 c.2) (j₀ r) (hj₀.2 r))),
          fun h ↦ absurd h (not_lt_of_gt (hlt_cut c.1 (hSC c.1 c.2) (j r) (hj_out r)))⟩
      | inr r' => exact hj₀.1.lt_iff_lt.trans hj_mono.lt_iff_lt.symm
  refine (sameTupleTypeOver_iff_typeOf_eq (L := L)).1 ?_
  apply sameTupleTypeOver_of_elementarySubstructure (emHullReduct_isElementary L I M a) A
  have htx : t.realize (a ∘ j) = x.1 := htj'
  rw [← htx]
  exact hsameM.mono hsubA

/-- **Upper Bound on Realized `1`-Types Over a Finite Subset**: For any finite parameter subset
`F : Finset I`, the set of all complete `1`-types over `a '' F` realized by elements of the
entire hull `emHullReduct L I M a` has cardinality at most `max L.card ℵ₀`. -/
theorem card_realizedOneTypes_over_finset_le (L : Language.{u, v}) (I : Type u₁) [LinearOrder I]
    (M : Type w) [L.Structure M] [(skolemExpansionLanguage L).Structure M]
    [(skolemBaseLHom L).IsExpansionOn M] [M ⊨ skolemAxioms L]
    (a : I → M) (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage L) I M a)
    [Nonempty (emHullReduct L I M a)] (F : Finset I) :
    let E := emHullReduct L I M a
    let A : Set E := {x : E | x.1 ∈ a '' (F : Set I)}
    #{p : (L[[A]].completeTheory E).CompleteType Unit |
        ∃ x : E, p = (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦ x)} ≤
      max (Cardinal.lift.{w, max u v} L.card) ℵ₀ := by
  classical
  intro E A
  have hsubA : Subtype.val '' A ⊆ a '' (F : Set I) := fun _ ⟨_, hx, h⟩ ↦ h ▸ hx
  let eF : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let p₀ : (L[[A]].completeTheory E).CompleteType Unit :=
    (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦ Classical.arbitrary E)
  let dom := Σ k : ℕ, (skolemExpansionLanguage L).Term (Fin k) × (Fin F.card → Fin k → Ordering)
  let patOf : ∀ {k : ℕ}, (Fin k → I) → (Fin F.card → Fin k → Ordering) :=
    fun j p r ↦ compare (eF p).1 (j r)
  let Φ : dom → (L[[A]].completeTheory E).CompleteType Unit := fun ⟨k, t, pat⟩ ↦
    if h : ∃ (j : Fin k → I), StrictMono j ∧ patOf j = pat then
      let j := Classical.choose h
      (L[[A]].completeTheory E).typeOf (fun _ : Unit ↦
        (⟨t.realize (a ∘ j),
          t.realize_mem (a ∘ j) (fun r ↦ emHull_mem_of_index L I M a (j r))⟩ : E))
    else p₀
  have hdom : #dom ≤ max L.card ℵ₀ := by
    have hM : ℵ₀ ≤ max L.card ℵ₀ := le_max_right _ _
    rw [Cardinal.mk_sigma]
    have hterm : ∀ k : ℕ,
        #((skolemExpansionLanguage L).Term (Fin k) × (Fin F.card → Fin k → Ordering)) ≤
          max L.card ℵ₀ := fun k ↦ by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
      have h1 : #((skolemExpansionLanguage L).Term (Fin k)) ≤ max L.card ℵ₀ :=
        (Cardinal.mk_le_of_injective (f := fun t : (skolemExpansionLanguage L).Term (Fin k) ↦
          (⟨k, t⟩ : Σ n : ℕ, (skolemExpansionLanguage L).Term (Fin n)))
          (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.1 h).2)).trans (card_sigma_skolemTerm_le L)
      have h2 : Cardinal.lift.{max u v, 0} #(Fin F.card → Fin k → Ordering) ≤ ℵ₀ := by
        simpa only [Cardinal.lift_aleph0] using
          Cardinal.lift_le.{max u v, 0}.2 (Cardinal.lt_aleph0_of_finite _).le
      exact (mul_le_mul' h1 h2).trans (by rw [Cardinal.mul_eq_max hM le_rfl, max_eq_left hM])
    exact (Cardinal.sum_le_lift_mk_mul_iSup _).trans
      ((mul_le_mul' (by rw [Cardinal.mk_nat, Cardinal.lift_aleph0]) (ciSup_le' hterm)).trans
        (by rw [Cardinal.mul_eq_max le_rfl hM, max_eq_right hM]))
  refine card_subset_range_le_max_card Φ ?_ hdom
  rintro p ⟨x, rfl⟩
  obtain ⟨k, t, j, hj_mono, htj⟩ := mem_emHull_iff.1 x.2
  have hex : ∃ (j₀ : Fin k → I), StrictMono j₀ ∧ patOf j₀ = patOf j := ⟨j, hj_mono, rfl⟩
  refine ⟨⟨k, t, patOf j⟩, ?_⟩
  dsimp only [Φ]
  split_ifs
  let j₀ := Classical.choose hex
  have hj₀ : StrictMono j₀ ∧ patOf j₀ = patOf j := Classical.choose_spec hex
  have hcmp : ∀ (c : I), c ∈ F → ∀ r : Fin k, compare c (j₀ r) = compare c (j r) :=
    fun c hc r ↦ by
      have hpc : (eF (eF.symm ⟨c, hc⟩)).1 = c := congrArg Subtype.val (eF.apply_symm_apply _)
      rw [← hpc]; exact congrFun (congrFun hj₀.2 (eF.symm ⟨c, hc⟩)) r
  have hsameM : L.SameTupleTypeOver (a '' (F : Set I))
      (fun _ : Unit ↦ t.realize (a ∘ j₀)) (fun _ : Unit ↦ t.realize (a ∘ j)) := by
    apply sameTupleTypeOver_skolemTerm_of_order_equiv ha t
    intro S hSF u v
    cases u with
    | inl c =>
      cases v with
      | inl _ => exact Iff.rfl
      | inr r =>
        change c.1 < j₀ r ↔ c.1 < j r
        rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, hcmp c.1 (hSF c.1 c.2) r]
    | inr r =>
      cases v with
      | inl c =>
        change j₀ r < c.1 ↔ j r < c.1
        rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, hcmp c.1 (hSF c.1 c.2) r]
      | inr _ => exact hj₀.1.lt_iff_lt.trans hj_mono.lt_iff_lt.symm
  refine (sameTupleTypeOver_iff_typeOf_eq (L := L)).1 ?_
  apply sameTupleTypeOver_of_elementarySubstructure (emHullReduct_isElementary L I M a) A
  rw [← htj]
  exact hsameM.mono hsubA

/-! ### Part 6: Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: applying `ehrenfeuchtMostowski_exists_skolemIndiscernibles` over `ℤ`
in `Language.empty` and transporting the unit shift `z ↦ z + 1` produces a nontrivial automorphism
of `emHullReduct`. -/
theorem exists_emAut_int_nontrivial_witness :
    ∃ (N : Type) (_ : Language.empty.Structure N)
      (S : (skolemExpansionLanguage Language.empty).Structure N)
      (_ : @LHom.IsExpansionOn _ _ (skolemBaseLHom Language.empty) N _ S)
      (a : ℤ → N)
      (ha : IsOrderIndiscernibleSeq (skolemExpansionLanguage Language.empty) ℤ N a)
      (σ : ℤ ≃o ℤ),
      Function.Injective a ∧ (∀ z : ℤ, σ z = z + 1) ∧
      emAutOfOrderIso Language.empty ℤ N a ha σ ≠
        FirstOrder.Language.Equiv.refl Language.empty (emHullReduct Language.empty ℤ N a) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have _ : ℕ ⊨ (∅ : Language.empty.Theory) := ⟨fun _ h ↦ False.elim h⟩
  obtain ⟨N, S, _, a, _, hinj, ha⟩ :=
    ehrenfeuchtMostowski_exists_skolemIndiscernibles Language.empty
      (∅ : Language.empty.Theory) (M := ℕ) ℤ
  let _ : (skolemExpansionLanguage Language.empty).Structure N := S
  let _ : Language.empty.Structure N := (skolemBaseLHom Language.empty).reduct N
  have hExp : (skolemBaseLHom Language.empty).IsExpansionOn N := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨N, (skolemBaseLHom Language.empty).reduct N, S, hExp, a, ha,
    OrderIso.addRight (1 : ℤ), hinj, fun _ ↦ rfl, fun hEq ↦ ?_⟩
  rw [← emAutOfOrderIso_refl Language.empty ℤ N a ha] at hEq
  have h0 := congrArg (fun f : ℤ ≃o ℤ ↦ f 0)
    (emAutOfOrderIso_injective Language.empty ℤ N a ha hinj hEq)
  simp at h0

/-- Sharpness witness: the sequence `![0, 0, 1] : Fin 3 → ℤ` in `Language.empty` fails
`IsOrderIndiscernibleSeq`. -/
theorem not_isOrderIndiscernibleSeq_int_witness :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ¬ IsOrderIndiscernibleSeq Language.empty (Fin 3) ℤ (![(0 : ℤ), 0, 1] : Fin 3 → ℤ) := by
  dsimp only
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  rw [isOrderIndiscernibleSeq_iff_isIndiscernibleSeq]
  have hfun : (fun (i : Fin 3) (_ : Unit) ↦ (![(0 : ℤ), 0, 1] : Fin 3 → ℤ) i) =
      (![fun _ : Unit ↦ (0 : ℤ), fun _ ↦ 0, fun _ ↦ 1] : Fin 3 → Unit → ℤ) := by
    funext i u; fin_cases i <;> rfl
  rw [hfun]
  exact not_isIndiscernibleSeq_empty_int_three

end ModelTheory.SubstructureSkolemQuotient
