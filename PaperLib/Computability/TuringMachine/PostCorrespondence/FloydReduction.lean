module

public import PaperLib.Computability.TuringMachine.PostCorrespondence.Basic

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.TFAE

/-!
# Floyd's Reduction and Unary Sharpness for the Post Correspondence Problem

Direct reduction from the word problem of a finite symmetric semigroup presentation
$\langle B \mid R \rangle$ to a bounded nontrivial instance of the Post Correspondence Problem
following Floyd (1966), together with effective complexity classifications of PCP predicates and
primitive-recursive decidability over alphabets of cardinality at most $1$:
1. Effective complexity of PCP predicates on `Finset (FreeMonoid A × FreeMonoid A)`:
   `primrecPred_isNontrivial`, `primrecPred_isSymmetric`, `rePred_hasSolution`, and
   `rePred_hasDiagAugmentedSolution`.
2. Floyd's alphabet `FloydSym B` ($\{\llcorner, \lrcorner, \circ, \overline{\circ}\} \sqcup B
   \sqcup \overline{B}$), word homomorphisms `floydUnbarHom`, `floydBarHom`, `floydUnbarProj`,
   and the bounded nontrivial PCP instance `floydPCP R x y`.
3. Floyd's reduction theorem: nontriviality, uniform cardinality bound
   `2 * Fintype.card B + 2 * R.card + 4`, injectivity and primitive recursiveness of
   `(x, y) ↦ floydPCP R x y`, the five-case sweep-cut soundness proof against
   diagonal-augmented solutions, and equivalence of semigroup word congruence, PCP solvability,
   and diagonal-augmented PCP solvability for symmetric `R` (with sharpness when `R` is asymmetric).
4. Sharpness in alphabet size: explicit characterizations and primitive-recursive decidability of
   `HasSolution` whenever `Fintype.card A ≤ 1`.

## Main declarations

- `PaperLib.Computability.PostCorrespondence.hasDiagAugmentedSolution_iff_exists_list`,
  `PaperLib.Computability.PostCorrespondence.primrecPred_isNontrivial`,
  `PaperLib.Computability.PostCorrespondence.primrecPred_isSymmetric`,
  `PaperLib.Computability.PostCorrespondence.rePred_hasSolution`,
  `PaperLib.Computability.PostCorrespondence.rePred_hasDiagAugmentedSolution`.
- `PaperLib.Computability.PostCorrespondence.FloydSym`,
  `PaperLib.Computability.PostCorrespondence.floydSymEquiv`,
  `PaperLib.Computability.PostCorrespondence.instFintypeFloydSym`,
  `PaperLib.Computability.PostCorrespondence.instPrimcodableFloydSym`,
  `PaperLib.Computability.PostCorrespondence.instDecidableEqFreeMonoidFloydSym`,
  `PaperLib.Computability.PostCorrespondence.card_floydSym`,
  `PaperLib.Computability.PostCorrespondence.floydUnbarHom`,
  `PaperLib.Computability.PostCorrespondence.floydBarHom`,
  `PaperLib.Computability.PostCorrespondence.floydUnbarProj`,
  `PaperLib.Computability.PostCorrespondence.floydPCP`,
  `PaperLib.Computability.PostCorrespondence.mem_floydPCP_iff`.
- `PaperLib.Computability.PostCorrespondence.nonempty_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.isNontrivial_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.card_floydPCP_le`,
  `PaperLib.Computability.PostCorrespondence.floydPCP_injective`,
  `PaperLib.Computability.PostCorrespondence.primrec_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.con_of_hasDiagAugmentedSolution_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_floydPCP_of_con`,
  `PaperLib.Computability.PostCorrespondence.tfae_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.con_iff_hasSolution_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.con_iff_hasDiagAugmentedSolution_floydPCP`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_floydPCP_iff_hasDiagAugmentedSolution`,
  `PaperLib.Computability.PostCorrespondence.con_and_not_hasSolution_floydPCP_asymmetric`.
- `PaperLib.Computability.PostCorrespondence.hasSolution_iff_of_subsingleton`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_iff_nonempty_of_isEmpty`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_iff_of_card_eq_one`,
  `PaperLib.Computability.PostCorrespondence.hasSolution_iff_of_card_le_one`,
  `PaperLib.Computability.PostCorrespondence.primrecPred_hasSolution_of_card_le_one`,
  `PaperLib.Computability.PostCorrespondence.computablePred_hasSolution_of_card_le_one`.
-/

public section

namespace PaperLib.Computability.PostCorrespondence

open scoped PaperLib.FreeSemigroup PaperLib.Finset

private lemma list_sum_map_le {α : Type*} (f g : α → ℕ) {ts : List α}
    (h : ∀ x ∈ ts, f x ≤ g x) : (ts.map f).sum ≤ (ts.map g).sum := by
  induction ts with
  | nil => exact le_rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h q List.mem_cons_self) (ih fun r hr ↦ h r (List.mem_cons_of_mem q hr))

/-! ### 1. Effective Complexity of PCP Predicates on Finite Instances -/

section EffectivePredicates
variable {A : Type*}

/-- Characterization of `HasDiagAugmentedSolution S` via finite lists over `diagExt S` containing
at least one pair from `S`. -/
theorem hasDiagAugmentedSolution_iff_exists_list {S : Set (FreeMonoid A × FreeMonoid A)} :
    HasDiagAugmentedSolution S ↔
      ∃ l : List (FreeMonoid A × FreeMonoid A),
        (∀ p ∈ l, p ∈ diagExt S) ∧ (∃ p ∈ l, p ∈ S) ∧
          (l.map Prod.fst).prod = (l.map Prod.snd).prod := by
  rw [hasDiagAugmentedSolution_iff]
  constructor
  · rintro ⟨w, hw, p, hp_mem, hp_S⟩
    refine ⟨w.toList.map Subtype.val, fun q hq ↦ ?_,
      ⟨p.1, List.mem_map_of_mem hp_mem, hp_S⟩, ?_⟩
    · rcases List.mem_map.mp hq with ⟨r, _, rfl⟩; exact r.2
    · rw [List.map_map, List.map_map]
      rw [isSolution_iff, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
        PaperLib.FreeSemigroup.lift_eq_prod_toList_map] at hw
      exact hw
  · rintro ⟨_ | ⟨hd, tl⟩, hmem, ⟨p₀, hp₀_mem, hp₀_S⟩, hprod⟩
    · simp at hp₀_mem
    · let w : FreeSemigroup (diagExt S) := ⟨⟨hd, hmem hd List.mem_cons_self⟩,
        tl.attach.map fun x ↦ ⟨x.1, hmem x.1 (List.mem_cons_of_mem hd x.2)⟩⟩
      have hlist : w.toList.map Subtype.val = hd :: tl := by
        simp only [w, FreeSemigroup.toList_def, List.map_cons, List.map_map]
        exact congrArg (hd :: ·) ((List.attach_map_val (f := id)).trans (List.map_id tl))
      obtain ⟨q, hq_mem, hq_eq⟩ : ∃ q ∈ w.toList, q.1 = p₀ :=
        List.mem_map.mp (hlist.symm ▸ hp₀_mem)
      refine ⟨w, ?_, q, hq_mem, hq_eq ▸ hp₀_S⟩
      rw [isSolution_iff, PaperLib.FreeSemigroup.lift_eq_prod_toList_map,
        PaperLib.FreeSemigroup.lift_eq_prod_toList_map]
      have h1 : (w.toList.map fun r : diagExt S ↦ r.1.1) = (hd :: tl).map Prod.fst := by
        rw [← hlist, List.map_map]; rfl
      have h2 : (w.toList.map fun r : diagExt S ↦ r.1.2) = (hd :: tl).map Prod.snd := by
        rw [← hlist, List.map_map]; rfl
      rw [h1, h2]; exact hprod

private lemma toList_list_prod (ws : List (FreeMonoid A)) :
    ws.prod.toList = (ws.map FreeMonoid.toList).flatten := by
  induction ws with
  | nil => rfl
  | cons w tl ih => rw [List.prod_cons, FreeMonoid.toList_mul, ih, List.map_cons, List.flatten_cons]

section Primcodable
variable [Primcodable A]

private lemma primrec_freeMonoid_list_prod :
    Primrec (List.prod : List (FreeMonoid A) → FreeMonoid A) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_flatten.comp
    (Primrec.list_map Primrec.id (FreeMonoid.primrec_toList.comp Primrec.snd).to₂))).of_eq
    fun ws ↦ by
      change FreeMonoid.ofList ((ws.map FreeMonoid.toList).flatten) = ws.prod
      rw [← toList_list_prod, FreeMonoid.ofList_toList]

private lemma primrecPred_prod_fst_eq_snd :
    PrimrecPred fun l : List (FreeMonoid A × FreeMonoid A) ↦
      (l.map Prod.fst).prod = (l.map Prod.snd).prod :=
  Primrec.eq.comp
    (primrec_freeMonoid_list_prod.comp (Primrec.list_map Primrec.id
      (Primrec.fst.comp Primrec.snd).to₂))
    (primrec_freeMonoid_list_prod.comp (Primrec.list_map Primrec.id
      (Primrec.snd.comp Primrec.snd).to₂))

/-- Nontriviality `IsNontrivial (S : Set _)` is a primitive recursive predicate on finite PCP
instances over a `Primcodable` alphabet. -/
theorem primrecPred_isNontrivial :
    PrimrecPred fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      IsNontrivial (S : Set (FreeMonoid A × FreeMonoid A)) :=
  (PaperLib.Finset.primrecPred_forall_mem (Primrec.eq.comp Primrec.fst Primrec.snd).not).of_eq
    fun S ↦ by simp [isNontrivial_iff]

/-- Symmetry `IsSymmetric (S : Set _)` is a primitive recursive predicate on finite PCP instances
over a `Primcodable` alphabet. -/
theorem primrecPred_isSymmetric :
    PrimrecPred fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      IsSymmetric (S : Set (FreeMonoid A × FreeMonoid A)) := by
  have hrel : PrimrecRel fun (p : FreeMonoid A × FreeMonoid A)
      (S : Finset (FreeMonoid A × FreeMonoid A)) ↦ (p.2, p.1) ∈ S :=
    (PaperLib.Finset.primrecPred_mem.comp (((Primrec.snd.comp Primrec.fst).pair
      (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).primrecRel
  exact (hrel.forall_mem_list.comp PaperLib.Finset.primrec_toEncodeSortedList Primrec.id).of_eq
    fun S ↦ by simp [isSymmetric_iff]

/-- Solvability `HasSolution (S : Set _)` is computably enumerable on finite PCP instances over a
`Primcodable` alphabet. -/
theorem rePred_hasSolution :
    REPred fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      HasSolution (S : Set (FreeMonoid A × FreeMonoid A)) := by
  let P := FreeMonoid A × FreeMonoid A
  have hne : PrimrecPred fun q : Finset P × List P ↦ q.2 ≠ [] :=
    (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List P))).not
  have hall : PrimrecPred fun q : Finset P × List P ↦ ∀ p ∈ q.2, p ∈ q.1 :=
    (PaperLib.Finset.primrecPred_mem.primrecRel.forall_mem_list).comp Primrec.snd Primrec.fst
  have heq : PrimrecPred fun q : Finset P × List P ↦
      (q.2.map Prod.fst).prod = (q.2.map Prod.snd).prod :=
    primrecPred_prod_fst_eq_snd.comp Primrec.snd
  exact (PaperLib.REPred.exists_primcodable
    (hne.and (hall.and heq)).computablePred.to_re).of_eq fun S ↦ by
    rw [hasSolution_iff_exists_list]; simp only [Finset.mem_coe]; rfl

/-- Diagonal-augmented solvability `HasDiagAugmentedSolution (S : Set _)` is computably enumerable
on finite PCP instances over a `Primcodable` alphabet. -/
theorem rePred_hasDiagAugmentedSolution :
    REPred fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      HasDiagAugmentedSolution (S : Set (FreeMonoid A × FreeMonoid A)) := by
  let P := FreeMonoid A × FreeMonoid A
  have hcoord_step : PrimrecRel fun (r : P) (w : FreeMonoid A) ↦ w = r.1 ∨ w = r.2 :=
    (PrimrecPred.or (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).primrecRel
  have hcoord : PrimrecPred fun q : FreeMonoid A × Finset P ↦ q.1 ∈ coordSet (q.2 : Set P) :=
    (hcoord_step.exists_mem_list.comp
      (PaperLib.Finset.primrec_toEncodeSortedList.comp Primrec.snd) Primrec.fst).of_eq
      fun ⟨w, S⟩ ↦ by
        rw [mem_coordSet_iff]
        simp only [PaperLib.Finset.mem_toEncodeSortedList, Finset.mem_coe]; rfl
  have hdiag_pred : PrimrecPred fun q : P × Finset P ↦ q.1 ∈ diagExt (q.2 : Set P) :=
    (PaperLib.Finset.primrecPred_mem.or ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)).and
      (hcoord.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))).of_eq
      fun ⟨p, S⟩ ↦ by rw [mem_diagExt_iff, Finset.mem_coe]
  have hall : PrimrecPred fun q : Finset P × List P ↦ ∀ p ∈ q.2, p ∈ diagExt (q.1 : Set P) :=
    (hdiag_pred.primrecRel.forall_mem_list).comp Primrec.snd Primrec.fst
  have hex : PrimrecPred fun q : Finset P × List P ↦ ∃ p ∈ q.2, p ∈ q.1 :=
    (PaperLib.Finset.primrecPred_mem.primrecRel.exists_mem_list).comp Primrec.snd Primrec.fst
  have heq : PrimrecPred fun q : Finset P × List P ↦
      (q.2.map Prod.fst).prod = (q.2.map Prod.snd).prod :=
    primrecPred_prod_fst_eq_snd.comp Primrec.snd
  exact (PaperLib.REPred.exists_primcodable
    (hall.and (hex.and heq)).computablePred.to_re).of_eq fun S ↦ by
    rw [hasDiagAugmentedSolution_iff_exists_list]; simp only [Finset.mem_coe]; rfl

end Primcodable
end EffectivePredicates

/-! ### 2. Floyd's Bounded Nontrivial PCP Instance -/

/-- The alphabet $A_{\mathrm{Fl}} = \{\llcorner, \lrcorner, \circ, \overline{\circ}\} \sqcup B
\sqcup \overline{B}$ used in Floyd's reduction from the semigroup word problem to PCP. -/
inductive FloydSym (B : Type*)
  /-- Left sentinel $\llcorner$ marking the start of the cascade. -/
  | lCorner
  /-- Right sentinel $\lrcorner$ marking the end of the cascade. -/
  | rCorner
  /-- Unbarred sweep separator $\circ$. -/
  | circ
  /-- Barred sweep separator $\overline{\circ}$. -/
  | circBar
  /-- Unbarred generator letter $b \in B$. -/
  | unbar (b : B)
  /-- Barred generator letter $\overline{b} \in \overline{B}$. -/
  | bar (b : B)
  deriving DecidableEq

section FloydAlphabet

/-- Explicit equivalence identifying `FloydSym B` with `Fin 4 ⊕ B ⊕ B`. -/
def floydSymEquiv (B : Type*) : FloydSym B ≃ Fin 4 ⊕ B ⊕ B where
  toFun
    | .lCorner => .inl 0 | .rCorner => .inl 1 | .circ => .inl 2 | .circBar => .inl 3
    | .unbar b => .inr (.inl b) | .bar b => .inr (.inr b)
  invFun
    | .inl 0 => .lCorner | .inl 1 => .rCorner | .inl 2 => .circ | .inl 3 => .circBar
    | .inr (.inl b) => .unbar b | .inr (.inr b) => .bar b
  left_inv s := by cases s <;> rfl
  right_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inl ⟨3, _⟩ => rfl
    | .inr (.inl _) | .inr (.inr _) => rfl

theorem floydSymEquiv_def (B : Type*) :
    (floydSymEquiv B : FloydSym B → Fin 4 ⊕ B ⊕ B) = fun
      | .lCorner => .inl 0 | .rCorner => .inl 1 | .circ => .inl 2 | .circBar => .inl 3
      | .unbar b => .inr (.inl b) | .bar b => .inr (.inr b) := (rfl)

@[simp, grind =] theorem floydSymEquiv_lCorner (B : Type*) : floydSymEquiv B .lCorner = .inl 0 :=
  (rfl)

@[simp, grind =] theorem floydSymEquiv_rCorner (B : Type*) : floydSymEquiv B .rCorner = .inl 1 :=
  (rfl)

@[simp, grind =] theorem floydSymEquiv_circ (B : Type*) : floydSymEquiv B .circ = .inl 2 := (rfl)

@[simp, grind =] theorem floydSymEquiv_circBar (B : Type*) : floydSymEquiv B .circBar = .inl 3 :=
  (rfl)

@[simp, grind =] theorem floydSymEquiv_unbar {B : Type*} (b : B) :
    floydSymEquiv B (.unbar b) = .inr (.inl b) := (rfl)

@[simp, grind =] theorem floydSymEquiv_bar {B : Type*} (b : B) :
    floydSymEquiv B (.bar b) = .inr (.inr b) := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inl_zero (B : Type*) :
    (floydSymEquiv B).symm (.inl 0) = .lCorner := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inl_one (B : Type*) :
    (floydSymEquiv B).symm (.inl 1) = .rCorner := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inl_two (B : Type*) :
    (floydSymEquiv B).symm (.inl 2) = .circ := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inl_three (B : Type*) :
    (floydSymEquiv B).symm (.inl 3) = .circBar := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inr_inl {B : Type*} (b : B) :
    (floydSymEquiv B).symm (.inr (.inl b)) = .unbar b := (rfl)

@[simp, grind =] theorem floydSymEquiv_symm_inr_inr {B : Type*} (b : B) :
    (floydSymEquiv B).symm (.inr (.inr b)) = .bar b := (rfl)

/-- Finite-type structure on `FloydSym B` transported along `floydSymEquiv B`. -/
instance instFintypeFloydSym {B : Type*} [Fintype B] : Fintype (FloydSym B) :=
  Fintype.ofEquiv (Fin 4 ⊕ B ⊕ B) (floydSymEquiv B).symm

/-- Canonical `Primcodable` encoding on `FloydSym B` transported along `floydSymEquiv B`. -/
instance instPrimcodableFloydSym {B : Type*} [Primcodable B] : Primcodable (FloydSym B) :=
  Primcodable.ofEquiv (Fin 4 ⊕ B ⊕ B) (floydSymEquiv B)

/-- Constructive decidable equality on `FreeMonoid (FloydSym B)` transported from
`List (FloydSym B)`. -/
instance instDecidableEqFreeMonoidFloydSym {B : Type*} [DecidableEq B] :
    DecidableEq (FreeMonoid (FloydSym B)) :=
  (FreeMonoid.equivList (FloydSym B)).decidableEq

/-- The Floyd alphabet over `B` has `4 + 2 * Fintype.card B` symbols. -/
@[simp, grind =] theorem card_floydSym {B : Type*} [Fintype B] :
    Fintype.card (FloydSym B) = 4 + 2 * Fintype.card B := by
  rw [Fintype.card_congr (floydSymEquiv B)]; simp [two_mul]

/-- Monoid homomorphism `FreeMonoid B →* FreeMonoid (FloydSym B)` embedding `B` as unbarred
symbols `FloydSym.unbar`. -/
def floydUnbarHom {B : Type*} : FreeMonoid B →* FreeMonoid (FloydSym B) :=
  FreeMonoid.map FloydSym.unbar

theorem floydUnbarHom_def {B : Type*} : (@floydUnbarHom B) = FreeMonoid.map FloydSym.unbar := (rfl)

@[simp, grind =] theorem floydUnbarHom_of {B : Type*} (b : B) :
    floydUnbarHom (FreeMonoid.of b) = FreeMonoid.of (.unbar b) := (rfl)

/-- `floydUnbarHom` is injective for every alphabet `B`. -/
theorem floydUnbarHom_injective {B : Type*} : Function.Injective (@floydUnbarHom B) := fun _ _ h ↦
  FreeMonoid.ext <| List.map_injective_iff.mpr (fun _ _ hab ↦ FloydSym.unbar.inj hab)
    (congrArg FreeMonoid.toList h)

/-- `floydUnbarHom` is primitive recursive whenever `[Primcodable B]`. -/
theorem primrec_floydUnbarHom {B : Type*} [Primcodable B] : Primrec (@floydUnbarHom B) := by
  have hunbar : Primrec (FloydSym.unbar : B → FloydSym B) :=
    ((Primrec.of_equiv_symm (e := floydSymEquiv B)).comp
      (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ ↦ rfl
  exact (FreeMonoid.primrec_ofList.comp
    (Primrec.list_map FreeMonoid.primrec_toList (hunbar.comp Primrec.snd).to₂)).of_eq
    fun w ↦ by rw [floydUnbarHom_def, ← FreeMonoid.toList_map, FreeMonoid.ofList_toList]

/-- Monoid homomorphism `FreeMonoid B →* FreeMonoid (FloydSym B)` embedding `B` as barred symbols
`FloydSym.bar`. -/
def floydBarHom {B : Type*} : FreeMonoid B →* FreeMonoid (FloydSym B) := FreeMonoid.map FloydSym.bar

theorem floydBarHom_def {B : Type*} : (@floydBarHom B) = FreeMonoid.map FloydSym.bar := (rfl)

@[simp, grind =] theorem floydBarHom_of {B : Type*} (b : B) :
    floydBarHom (FreeMonoid.of b) = FreeMonoid.of (.bar b) := (rfl)

/-- `floydBarHom` is injective for every alphabet `B`. -/
theorem floydBarHom_injective {B : Type*} : Function.Injective (@floydBarHom B) := fun _ _ h ↦
  FreeMonoid.ext <| List.map_injective_iff.mpr (fun _ _ hab ↦ FloydSym.bar.inj hab)
    (congrArg FreeMonoid.toList h)

/-- `floydBarHom` is primitive recursive whenever `[Primcodable B]`. -/
theorem primrec_floydBarHom {B : Type*} [Primcodable B] : Primrec (@floydBarHom B) := by
  have hbar : Primrec (FloydSym.bar : B → FloydSym B) :=
    ((Primrec.of_equiv_symm (e := floydSymEquiv B)).comp
      (Primrec.sumInr.comp Primrec.sumInr)).of_eq fun _ ↦ rfl
  exact (FreeMonoid.primrec_ofList.comp
    (Primrec.list_map FreeMonoid.primrec_toList (hbar.comp Primrec.snd).to₂)).of_eq
    fun w ↦ by rw [floydBarHom_def, ← FreeMonoid.toList_map, FreeMonoid.ofList_toList]

/-- Unbarring projection `FreeMonoid (B ⊕ B) →* FreeMonoid B` sending both `Sum.inl b` and
`Sum.inr b` to `b`. -/
def floydUnbarProj {B : Type*} : FreeMonoid (B ⊕ B) →* FreeMonoid B :=
  FreeMonoid.map (Sum.elim id id)

theorem floydUnbarProj_def {B : Type*} :
    (@floydUnbarProj B) = FreeMonoid.map (Sum.elim id id) := (rfl)

@[simp, grind =] theorem floydUnbarProj_of_inl {B : Type*} (b : B) :
    floydUnbarProj (FreeMonoid.of (Sum.inl b)) = FreeMonoid.of b := (rfl)

@[simp, grind =] theorem floydUnbarProj_of_inr {B : Type*} (b : B) :
    floydUnbarProj (FreeMonoid.of (Sum.inr b)) = FreeMonoid.of b := (rfl)

@[simp, grind =] theorem floydUnbarProj_inlHom {B : Type*} (w : FreeMonoid B) :
    floydUnbarProj (FreeMonoid.inlHom w) = w := by
  rcases w with ⟨l⟩
  exact FreeMonoid.ext (by simp [floydUnbarProj_def, FreeMonoid.toList_inlHom, List.map_map])

@[simp, grind =] theorem floydUnbarProj_inrHom {B : Type*} (w : FreeMonoid B) :
    floydUnbarProj (FreeMonoid.inrHom w) = w := by
  rcases w with ⟨l⟩
  exact FreeMonoid.ext (by simp [floydUnbarProj_def, FreeMonoid.toList_inrHom, List.map_map])

/-- `floydUnbarProj` is primitive recursive whenever `[Primcodable B]`. -/
theorem primrec_floydUnbarProj {B : Type*} [Primcodable B] : Primrec (@floydUnbarProj B) := by
  have helim : Primrec (Sum.elim id id : B ⊕ B → B) :=
    (Primrec.sumCasesOn Primrec.id Primrec.snd.to₂ Primrec.snd.to₂).of_eq
      fun x ↦ by cases x <;> rfl
  exact (FreeMonoid.primrec_ofList.comp
    (Primrec.list_map FreeMonoid.primrec_toList (helim.comp Primrec.snd).to₂)).of_eq
    fun w ↦ by rw [floydUnbarProj_def, ← FreeMonoid.toList_map, FreeMonoid.ofList_toList]

/-- Floyd's bounded nontrivial PCP instance $P_{x, y}$ over `FloydSym B` associated to a finite
semigroup relation `R` and word pair `(x, y)` in `FreeSemigroup B`, consisting of the start pair,
end pair, two separator pairs, `2 * Fintype.card B` copy pairs, and `2 * R.card` alternating-bar
rewrite pairs. -/
def floydPCP {B : Type*} [Fintype B] [DecidableEq B]
    (R : Finset (FreeSemigroup B × FreeSemigroup B)) (x y : FreeSemigroup B) :
    Finset (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)) :=
  {(FreeMonoid.of .lCorner,
      FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ),
    (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
      FreeMonoid.of .rCorner),
    (FreeMonoid.of .circ, FreeMonoid.of .circBar),
    (FreeMonoid.of .circBar, FreeMonoid.of .circ)} ∪
    (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.unbar b), FreeMonoid.of (.bar b))) ∪
    (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.bar b), FreeMonoid.of (.unbar b))) ∪
    (R.image fun r ↦ (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid)) ∪
    (R.image fun r ↦ (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid))

theorem floydPCP_def {B : Type*} [Fintype B] [DecidableEq B]
    (R : Finset (FreeSemigroup B × FreeSemigroup B)) (x y : FreeSemigroup B) :
    floydPCP R x y =
      {(FreeMonoid.of .lCorner,
          FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ),
        (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
          FreeMonoid.of .rCorner),
        (FreeMonoid.of .circ, FreeMonoid.of .circBar),
        (FreeMonoid.of .circBar, FreeMonoid.of .circ)} ∪
        (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.unbar b), FreeMonoid.of (.bar b))) ∪
        (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.bar b), FreeMonoid.of (.unbar b))) ∪
        (R.image fun r ↦ (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid)) ∪
        (R.image fun r ↦ (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid)) := (rfl)

theorem mem_floydPCP_iff {B : Type*} [Fintype B] [DecidableEq B]
    {R : Finset (FreeSemigroup B × FreeSemigroup B)} {x y : FreeSemigroup B}
    {p : FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)} :
    p ∈ floydPCP R x y ↔
      p = (FreeMonoid.of .lCorner,
          FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ) ∨
      p = (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
          FreeMonoid.of .rCorner) ∨
      p = (FreeMonoid.of .circ, FreeMonoid.of .circBar) ∨
      p = (FreeMonoid.of .circBar, FreeMonoid.of .circ) ∨
      (∃ b : B, p = (FreeMonoid.of (.unbar b), FreeMonoid.of (.bar b))) ∨
      (∃ b : B, p = (FreeMonoid.of (.bar b), FreeMonoid.of (.unbar b))) ∨
      (∃ r ∈ R, p = (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid)) ∨
      (∃ r ∈ R, p = (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid)) := by
  simp only [floydPCP_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, @eq_comm _ p, or_assoc]

end FloydAlphabet

/-! ### 3. Floyd's Reduction Theorem -/

section FloydReduction

private def floydLetterSym {B : Type*} : B ⊕ B → FloydSym B
  | .inl b => .unbar b
  | .inr b => .bar b

private lemma floydLetterSym_injective {B : Type*} : Function.Injective (@floydLetterSym B) := by
  rintro (b₁ | b₁) (b₂ | b₂) h <;> simp only [floydLetterSym] at h
  · exact congrArg Sum.inl (FloydSym.unbar.inj h)
  · nomatch h
  · nomatch h
  · exact congrArg Sum.inr (FloydSym.bar.inj h)

private def floydLetterHom {B : Type*} : FreeMonoid (B ⊕ B) →* FreeMonoid (FloydSym B) :=
  FreeMonoid.map floydLetterSym

private lemma floydLetterHom_inlHom {B : Type*} (w : FreeMonoid B) :
    floydLetterHom (FreeMonoid.inlHom w) = floydUnbarHom w := by
  rcases w with ⟨l⟩
  exact FreeMonoid.ext
    (by simp [floydLetterHom, floydUnbarHom_def, FreeMonoid.toList_inlHom, floydLetterSym])

private lemma floydLetterHom_inrHom {B : Type*} (w : FreeMonoid B) :
    floydLetterHom (FreeMonoid.inrHom w) = floydBarHom w := by
  rcases w with ⟨l⟩
  exact FreeMonoid.ext
    (by simp [floydLetterHom, floydBarHom_def, FreeMonoid.toList_inrHom, floydLetterSym])

private def isFloydLetter {B : Type*} : FloydSym B → Bool
  | .unbar _ | .bar _ => true
  | _ => false

@[simp] private lemma isFloydLetter_floydLetterSym {B : Type*} (s : B ⊕ B) :
    isFloydLetter (floydLetterSym s) = true := by cases s <;> rfl

private lemma toList_toFreeMonoid_eq {B : Type*} (w : FreeSemigroup B) :
    w.toFreeMonoid.toList = w.head :: w.tail := by
  rcases w with ⟨hd, tl⟩
  exact congrArg FreeMonoid.toList (FreeSemigroup.toFreeMonoid_mk_eq_cons hd tl)

private lemma toFreeMonoid_ne_one {B : Type*} (w : FreeSemigroup B) :
    w.toFreeMonoid ≠ 1 := fun h ↦ by
  have hl := congrArg FreeMonoid.toList h
  rw [toList_toFreeMonoid_eq] at hl; exact List.cons_ne_nil _ _ hl

private lemma toList_floydUnbarHom_toFreeMonoid {B : Type*} (w : FreeSemigroup B) :
    (floydUnbarHom w.toFreeMonoid).toList = .unbar w.head :: w.tail.map FloydSym.unbar := by
  rw [floydUnbarHom_def, FreeMonoid.toList_map, toList_toFreeMonoid_eq, List.map_cons]

private lemma toList_floydBarHom_toFreeMonoid {B : Type*} (w : FreeSemigroup B) :
    (floydBarHom w.toFreeMonoid).toList = .bar w.head :: w.tail.map FloydSym.bar := by
  rw [floydBarHom_def, FreeMonoid.toList_map, toList_toFreeMonoid_eq, List.map_cons]

section StructuralAndEffective
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Every Floyd PCP instance `floydPCP R x y` is nonempty (containing the start pair). -/
theorem nonempty_floydPCP (R : Finset (FreeSemigroup B × FreeSemigroup B))
    (x y : FreeSemigroup B) : (floydPCP R x y).Nonempty :=
  ⟨(FreeMonoid.of .lCorner,
      FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ),
    mem_floydPCP_iff.mpr (Or.inl rfl)⟩

/-- Every Floyd PCP instance `floydPCP R x y` is nontrivial (strictly off-diagonal). -/
theorem isNontrivial_floydPCP (R : Finset (FreeSemigroup B × FreeSemigroup B))
    (x y : FreeSemigroup B) :
    IsNontrivial (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) := by
  rw [isNontrivial_iff]
  intro p hp heq
  have hlist := congrArg FreeMonoid.toList heq
  rcases mem_floydPCP_iff.mp hp with
    rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · have hlen := congrArg List.length hlist; simp at hlen
  · have hlen := congrArg List.length hlist; simp [toList_floydUnbarHom_toFreeMonoid] at hlen
  · simp at hlist
  · simp at hlist
  · simp at hlist
  · simp at hlist
  · rw [toList_floydUnbarHom_toFreeMonoid, toList_floydBarHom_toFreeMonoid] at hlist
    nomatch (List.cons.inj hlist).1
  · rw [toList_floydBarHom_toFreeMonoid, toList_floydUnbarHom_toFreeMonoid] at hlist
    nomatch (List.cons.inj hlist).1

/-- Uniform cardinality bound `|floydPCP R x y| ≤ 2 * Fintype.card B + 2 * R.card + 4`,
independent of the query words `x` and `y`. -/
theorem card_floydPCP_le (R : Finset (FreeSemigroup B × FreeSemigroup B))
    (x y : FreeSemigroup B) :
    (floydPCP R x y).card ≤ 2 * Fintype.card B + 2 * R.card + 4 := by
  rw [floydPCP_def]
  have h0 : ({(FreeMonoid.of .lCorner,
        FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ),
      (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
        FreeMonoid.of .rCorner),
      (FreeMonoid.of .circ, FreeMonoid.of .circBar),
      (FreeMonoid.of .circBar, FreeMonoid.of .circ)} :
        Finset (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
  have h1 : (Finset.univ.image fun b : B ↦
      (FreeMonoid.of (FloydSym.unbar b), FreeMonoid.of (FloydSym.bar b))).card ≤ Fintype.card B :=
    Finset.card_image_le.trans (by simp)
  have h2 : (Finset.univ.image fun b : B ↦
      (FreeMonoid.of (FloydSym.bar b), FreeMonoid.of (FloydSym.unbar b))).card ≤ Fintype.card B :=
    Finset.card_image_le.trans (by simp)
  have h3 : (R.image fun r ↦
      (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid)).card ≤ R.card :=
    Finset.card_image_le
  have h4 : (R.image fun r ↦
      (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid)).card ≤ R.card :=
    Finset.card_image_le
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ _ := Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    _ ≤ 2 * Fintype.card B + 2 * R.card + 4 := by omega

/-- The assignment `(x, y) ↦ floydPCP R x y` is injective for every finite relation `R`. -/
theorem floydPCP_injective (R : Finset (FreeSemigroup B × FreeSemigroup B)) :
    Function.Injective (fun p : FreeSemigroup B × FreeSemigroup B ↦ floydPCP R p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq; dsimp only at hEq
  have hx_mem : (FreeMonoid.of .lCorner,
      FreeMonoid.of .lCorner * floydUnbarHom x₁.toFreeMonoid * FreeMonoid.of .circ) ∈
      floydPCP R x₂ y₂ := hEq ▸ mem_floydPCP_iff.mpr (Or.inl rfl)
  have hx : x₁ = x₂ := by
    rcases mem_floydPCP_iff.mp hx_mem with
      h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨r, _, h⟩ | ⟨r, _, h⟩
    · have h2 := congrArg (fun p ↦ p.2.toList) h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at h2
      exact FreeSemigroup.toFreeMonoid_injective (floydUnbarHom_injective
        (FreeMonoid.ext (List.cons.inj (List.append_cancel_right h2)).2))
    · have h1 := congrArg (fun p ↦ p.1.toList.length) h
      simp [toList_floydUnbarHom_toFreeMonoid] at h1
    · exact absurd (congrArg (fun p ↦ p.1.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.1.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.1.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.1.toList) h) (by simp)
    · have h1 := congrArg (fun p ↦ p.1.toList) h
      rw [FreeMonoid.toList_of, toList_floydUnbarHom_toFreeMonoid] at h1
      nomatch (List.cons.inj h1).1
    · have h1 := congrArg (fun p ↦ p.1.toList) h
      rw [FreeMonoid.toList_of, toList_floydBarHom_toFreeMonoid] at h1
      nomatch (List.cons.inj h1).1
  have hy_mem : (floydUnbarHom y₁.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
      FreeMonoid.of .rCorner) ∈ floydPCP R x₂ y₂ :=
    hEq ▸ mem_floydPCP_iff.mpr (Or.inr (Or.inl rfl))
  have hy : y₁ = y₂ := by
    rcases mem_floydPCP_iff.mp hy_mem with
      h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨r, _, h⟩ | ⟨r, _, h⟩
    · exact absurd (congrArg (fun p ↦ p.2.toList) h) (by simp)
    · have h1 := congrArg (fun p ↦ p.1.toList) h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] at h1
      exact FreeSemigroup.toFreeMonoid_injective (floydUnbarHom_injective
        (FreeMonoid.ext (List.append_cancel_right h1)))
    · exact absurd (congrArg (fun p ↦ p.2.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.2.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.2.toList) h) (by simp)
    · exact absurd (congrArg (fun p ↦ p.2.toList) h) (by simp)
    · have h2 := congrArg (fun p ↦ p.2.toList) h
      rw [FreeMonoid.toList_of, toList_floydBarHom_toFreeMonoid] at h2
      nomatch (List.cons.inj h2).1
    · have h2 := congrArg (fun p ↦ p.2.toList) h
      rw [FreeMonoid.toList_of, toList_floydUnbarHom_toFreeMonoid] at h2
      nomatch (List.cons.inj h2).1
  exact Prod.ext hx hy

/-- For any fixed finite alphabet `B` and finite relation `R`, assembling `(x, y) ↦ floydPCP R x y`
is primitive recursive. -/
theorem primrec_floydPCP [Primcodable B] (R : Finset (FreeSemigroup B × FreeSemigroup B)) :
    Primrec (fun p : FreeSemigroup B × FreeSemigroup B ↦ floydPCP R p.1 p.2) := by
  let base : Finset (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)) :=
    {(FreeMonoid.of .circ, FreeMonoid.of .circBar),
      (FreeMonoid.of .circBar, FreeMonoid.of .circ)} ∪
      (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.unbar b), FreeMonoid.of (.bar b))) ∪
      (Finset.univ.image fun b : B ↦ (FreeMonoid.of (.bar b), FreeMonoid.of (.unbar b))) ∪
      (R.image fun r ↦ (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid)) ∪
      (R.image fun r ↦ (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid))
  have hmul : Primrec₂ ((· * ·) :
      FreeMonoid (FloydSym B) → FreeMonoid (FloydSym B) → FreeMonoid (FloydSym B)) :=
    Primrec₂.mk <| (FreeMonoid.primrec_ofList.comp
      (Primrec.list_append.comp (FreeMonoid.primrec_toList.comp Primrec.fst)
        (FreeMonoid.primrec_toList.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl
  have hstart : Primrec fun p : FreeSemigroup B × FreeSemigroup B ↦
      (FreeMonoid.of (.lCorner : FloydSym B),
        FreeMonoid.of .lCorner * floydUnbarHom p.1.toFreeMonoid * FreeMonoid.of .circ) :=
    (Primrec.const _).pair <| hmul.comp (hmul.comp (Primrec.const _)
      (primrec_floydUnbarHom.comp (PaperLib.FreeSemigroup.primrec_toFreeMonoid.comp Primrec.fst)))
      (Primrec.const _)
  have hend : Primrec fun p : FreeSemigroup B × FreeSemigroup B ↦
      (floydUnbarHom p.2.toFreeMonoid * FreeMonoid.of (.circ : FloydSym B) *
          FreeMonoid.of .rCorner, FreeMonoid.of (.rCorner : FloydSym B)) :=
    (hmul.comp (hmul.comp (primrec_floydUnbarHom.comp
      (PaperLib.FreeSemigroup.primrec_toFreeMonoid.comp Primrec.snd)) (Primrec.const _))
      (Primrec.const _)).pair (Primrec.const _)
  refine (PaperLib.Finset.primrec₂_insert.comp hstart
    (PaperLib.Finset.primrec₂_insert.comp hend (Primrec.const base))).of_eq fun ⟨x, y⟩ ↦ ?_
  ext q
  simp only [Finset.mem_insert, mem_floydPCP_iff, base, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, @eq_comm _ q, or_assoc]

end StructuralAndEffective

/-! #### Completeness of Floyd's Reduction (`(i) → (ii)`) -/

section Completeness

private def oneStepRel {B : Type*} (R : Set (FreeSemigroup B × FreeSemigroup B))
    (w w' : FreeSemigroup B) : Prop :=
  ∃ (p s : FreeMonoid B) (r : FreeSemigroup B × FreeSemigroup B),
    r ∈ R ∧ w.toFreeMonoid = p * r.1.toFreeMonoid * s ∧ w'.toFreeMonoid = p * r.2.toFreeMonoid * s

private lemma reflTransGen_oneStepRel_of_con {B : Type*}
    {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) {x y : FreeSemigroup B}
    (hCon : SemigroupPresentation.con (R : Set _) x y) :
    Relation.ReflTransGen (oneStepRel (R : Set _)) x y := by
  have hmr {w w'} (z : FreeSemigroup B) (h : oneStepRel (R : Set _) w w') :
      oneStepRel (R : Set _) (w * z) (w' * z) := by
    rcases h with ⟨p, s, r, hr, hw, hw'⟩
    exact ⟨p, s * z.toFreeMonoid, r, hr, by simp [map_mul, hw, mul_assoc],
      by simp [map_mul, hw', mul_assoc]⟩
  have hml (z : FreeSemigroup B) {w w'} (h : oneStepRel (R : Set _) w w') :
      oneStepRel (R : Set _) (z * w) (z * w') := by
    rcases h with ⟨p, s, r, hr, hw, hw'⟩
    exact ⟨z.toFreeMonoid * p, s, r, hr, by simp [map_mul, hw, mul_assoc],
      by simp [map_mul, hw', mul_assoc]⟩
  have hsy {w w' : FreeSemigroup B} (h : oneStepRel (R : Set _) w w') :
      oneStepRel (R : Set _) w' w := by
    rcases h with ⟨p, s, r, hr, hw, hw'⟩; exact ⟨p, s, (r.2, r.1), hSym r hr, hw', hw⟩
  rw [SemigroupPresentation.con_def] at hCon
  induction hCon with
  | of u v huv => exact Relation.ReflTransGen.single ⟨1, 1, (u, v), huv, by simp, by simp⟩
  | refl _ => exact .refl
  | symm _ ih =>
    clear * - ih hsy
    induction ih with
    | refl => exact .refl
    | tail _ hab ih' => exact (Relation.ReflTransGen.single (hsy hab)).trans ih'
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @mul w₁ w₁' w₂ w₂' _ _ ih₁ ih₂ =>
    exact (ih₁.lift (· * w₂) fun _ _ ↦ hmr w₂).trans (ih₂.lift (w₁' * ·) fun _ _ ↦ hml w₁')

private lemma submonoid_mul_subsemigroup_mem {M : Type*} [Monoid M] {P : Set M} {a b : M}
    (ha : a ∈ Submonoid.closure P) (hb : b ∈ Subsemigroup.closure P) :
    a * b ∈ Subsemigroup.closure P := by
  rw [← SetLike.mem_coe, Submonoid.closure_eq_image_prod] at ha
  rcases ha with ⟨l, hl, rfl⟩
  induction l with
  | nil => simpa using hb
  | cons x tl ih =>
    rw [List.prod_cons, mul_assoc]
    exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (hl x List.mem_cons_self))
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

variable {B : Type*} [Fintype B] [DecidableEq B]

private lemma copy_pair_mem_submonoid_closure
    (R : Finset (FreeSemigroup B × FreeSemigroup B)) (x y : FreeSemigroup B) (w : FreeMonoid B) :
    (floydUnbarHom w, floydBarHom w) ∈ Submonoid.closure (floydPCP R x y : Set _) ∧
      (floydBarHom w, floydUnbarHom w) ∈ Submonoid.closure (floydPCP R x y : Set _) := by
  rcases w with ⟨l⟩
  induction l with
  | nil => exact ⟨one_mem _, one_mem _⟩
  | cons b tl ih =>
    rw [FreeMonoid.ofList_cons]
    have h1 : (FreeMonoid.of (FloydSym.unbar b), FreeMonoid.of (FloydSym.bar b)) ∈
        Submonoid.closure (floydPCP R x y : Set _) :=
      Submonoid.subset_closure <| mem_floydPCP_iff.mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨b, rfl⟩
    have h2 : (FreeMonoid.of (FloydSym.bar b), FreeMonoid.of (FloydSym.unbar b)) ∈
        Submonoid.closure (floydPCP R x y : Set _) :=
      Submonoid.subset_closure <| mem_floydPCP_iff.mpr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨b, rfl⟩
    exact ⟨by simpa [map_mul] using mul_mem h1 ih.1, by simpa [map_mul] using mul_mem h2 ih.2⟩

/-- Completeness of Floyd's reduction: if `R` is symmetric and `x` is congruent to `y` modulo `R`,
then `floydPCP R x y` has a PCP solution. -/
theorem hasSolution_floydPCP_of_con {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) {x y : FreeSemigroup B}
    (hCon : SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) x y) :
    HasSolution (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) := by
  let P : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)) := (floydPCP R x y : Set _)
  have hsep₁ : (FreeMonoid.of .circ, FreeMonoid.of .circBar) ∈ Subsemigroup.closure P :=
    Subsemigroup.subset_closure (mem_floydPCP_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hsep₂ : (FreeMonoid.of .circBar, FreeMonoid.of .circ) ∈ Subsemigroup.closure P :=
    Subsemigroup.subset_closure (mem_floydPCP_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hstep_ub {w w'} (h : oneStepRel (R : Set _) w w') :
      (floydUnbarHom w.toFreeMonoid * FreeMonoid.of .circ,
        floydBarHom w'.toFreeMonoid * FreeMonoid.of .circBar) ∈ Subsemigroup.closure P := by
    rcases h with ⟨p, s, r, hr, hw, hw'⟩
    have hrw : (floydUnbarHom r.1.toFreeMonoid, floydBarHom r.2.toFreeMonoid) ∈
        Submonoid.closure P := Submonoid.subset_closure <| mem_floydPCP_iff.mpr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨r, hr, rfl⟩
    have hpre : (floydUnbarHom w.toFreeMonoid, floydBarHom w'.toFreeMonoid) ∈
        Submonoid.closure P := by
      rw [hw, hw', map_mul, map_mul, map_mul, map_mul]
      exact mul_mem (mul_mem (copy_pair_mem_submonoid_closure R x y p).1 hrw)
        (copy_pair_mem_submonoid_closure R x y s).1
    exact submonoid_mul_subsemigroup_mem hpre hsep₁
  have hstep_bu {w w'} (h : oneStepRel (R : Set _) w w') :
      (floydBarHom w.toFreeMonoid * FreeMonoid.of .circBar,
        floydUnbarHom w'.toFreeMonoid * FreeMonoid.of .circ) ∈ Subsemigroup.closure P := by
    rcases h with ⟨p, s, r, hr, hw, hw'⟩
    have hrw : (floydBarHom r.1.toFreeMonoid, floydUnbarHom r.2.toFreeMonoid) ∈
        Submonoid.closure P := Submonoid.subset_closure <| mem_floydPCP_iff.mpr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨r, hr, rfl⟩
    have hpre : (floydBarHom w.toFreeMonoid, floydUnbarHom w'.toFreeMonoid) ∈
        Submonoid.closure P := by
      rw [hw, hw', map_mul, map_mul, map_mul, map_mul]
      exact mul_mem (mul_mem (copy_pair_mem_submonoid_closure R x y p).2 hrw)
        (copy_pair_mem_submonoid_closure R x y s).2
    exact submonoid_mul_subsemigroup_mem hpre hsep₂
  have hsweep : ∀ {z}, Relation.ReflTransGen (oneStepRel (R : Set _)) x z →
      (∃ U, (U, U * floydUnbarHom z.toFreeMonoid * FreeMonoid.of .circ) ∈
          Subsemigroup.closure P) ∨
        (∃ U, (U, U * floydBarHom z.toFreeMonoid * FreeMonoid.of .circBar) ∈
          Subsemigroup.closure P) := fun {z} hz ↦ by
    induction hz with
    | refl =>
      exact Or.inl ⟨FreeMonoid.of .lCorner,
        Subsemigroup.subset_closure (mem_floydPCP_iff.mpr (Or.inl rfl))⟩
    | @tail w z _ hwz ih =>
      rcases ih with ⟨U, hU⟩ | ⟨U, hU⟩
      · exact Or.inr ⟨U * floydUnbarHom w.toFreeMonoid * FreeMonoid.of .circ,
          by simpa [Prod.mul_def, mul_assoc] using Subsemigroup.mul_mem _ hU (hstep_ub hwz)⟩
      · exact Or.inl ⟨U * floydBarHom w.toFreeMonoid * FreeMonoid.of .circBar,
          by simpa [Prod.mul_def, mul_assoc] using Subsemigroup.mul_mem _ hU (hstep_bu hwz)⟩
  obtain ⟨U', hU'⟩ : ∃ U, (U, U * floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ) ∈
      Subsemigroup.closure P := by
    rcases hsweep (reflTransGen_oneStepRel_of_con hSym hCon) with h | ⟨U, hU⟩
    · exact h
    · have hcopy := submonoid_mul_subsemigroup_mem
        (copy_pair_mem_submonoid_closure R x y y.toFreeMonoid).2 hsep₂
      exact ⟨U * floydBarHom y.toFreeMonoid * FreeMonoid.of .circBar,
        by simpa [Prod.mul_def, mul_assoc] using Subsemigroup.mul_mem _ hU hcopy⟩
  have hend : (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
      FreeMonoid.of .rCorner) ∈ Subsemigroup.closure P :=
    Subsemigroup.subset_closure (mem_floydPCP_iff.mpr (Or.inr (Or.inl rfl)))
  rw [hasSolution_iff_closure_inter_diagonal]
  refine ⟨(U' * floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
    U' * floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner), ?_, rfl⟩
  simpa [Prod.mul_def, mul_assoc] using Subsemigroup.mul_mem _ hU' hend

end Completeness

/-! #### Five-Case Sweep-Cut Soundness (`(iii) → (i)`) -/

section Soundness

private def extConRel {B : Type*} (R : Set (FreeSemigroup B × FreeSemigroup B))
    (u v : FreeMonoid B) : Prop :=
  (u = 1 ∧ v = 1) ∨
    ∃ u' v' : FreeSemigroup B,
      u = u'.toFreeMonoid ∧ v = v'.toFreeMonoid ∧ SemigroupPresentation.con R u' v'

private lemma extConRel_refl {B : Type*} (R : Set (FreeSemigroup B × FreeSemigroup B))
    (u : FreeMonoid B) : extConRel R u u := by
  rcases u with ⟨_ | ⟨hd, tl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨⟨hd, tl⟩, ⟨hd, tl⟩, ?_, ?_, (SemigroupPresentation.con R).refl _⟩ <;>
      exact (FreeSemigroup.toFreeMonoid_mk_eq_cons hd tl).symm

private lemma extConRel_symm {B : Type*} {R : Set (FreeSemigroup B × FreeSemigroup B)}
    {u v : FreeMonoid B} (h : extConRel R u v) : extConRel R v u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨u', v', rfl, rfl, hcon⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨v', u', rfl, rfl, (SemigroupPresentation.con R).symm hcon⟩

private lemma extConRel_trans {B : Type*} {R : Set (FreeSemigroup B × FreeSemigroup B)}
    {u v w : FreeMonoid B} (h₁ : extConRel R u v) (h₂ : extConRel R v w) :
    extConRel R u w := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨u', v₁', rfl, hv₁, hcon₁⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨v₂', _, hv₂, _, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hv₂.symm (toFreeMonoid_ne_one v₂')
  · rcases h₂ with ⟨hv₂, _⟩ | ⟨v₂', w', hv₂, rfl, hcon₂⟩
    · exact absurd (hv₁.symm.trans hv₂) (toFreeMonoid_ne_one v₁')
    · have hv : v₁' = v₂' := FreeSemigroup.toFreeMonoid_injective (hv₁.symm.trans hv₂)
      subst hv; exact Or.inr ⟨u', w', rfl, rfl, (SemigroupPresentation.con R).trans hcon₁ hcon₂⟩

private lemma extConRel_mul {B : Type*} {R : Set (FreeSemigroup B × FreeSemigroup B)}
    {u₁ v₁ u₂ v₂ : FreeMonoid B} (h₁ : extConRel R u₁ v₁) (h₂ : extConRel R u₂ v₂) :
    extConRel R (u₁ * u₂) (v₁ * v₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨u₁', v₁', rfl, rfl, hcon₁⟩
  · simpa using h₂
  · rcases h₂ with ⟨rfl, rfl⟩ | ⟨u₂', v₂', rfl, rfl, hcon₂⟩
    · simp only [mul_one]; exact Or.inr ⟨u₁', v₁', rfl, rfl, hcon₁⟩
    · exact Or.inr ⟨u₁' * u₂', v₁' * v₂', (map_mul _ _ _).symm, (map_mul _ _ _).symm,
        (SemigroupPresentation.con R).mul hcon₁ hcon₂⟩

private lemma extConRel_toFreeMonoid_iff {B : Type*} {R : Set (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} :
    extConRel R x.toFreeMonoid y.toFreeMonoid ↔ SemigroupPresentation.con R x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨x, y, rfl, rfl, h⟩⟩
  rcases h with ⟨hx, _⟩ | ⟨x', y', hx, hy, hcon⟩
  · exact absurd hx (toFreeMonoid_ne_one x)
  · rwa [FreeSemigroup.toFreeMonoid_injective hx, FreeSemigroup.toFreeMonoid_injective hy]

private lemma split_at_nonLetter {B : Type*} :
    ∀ {l₁ l₂ : List (B ⊕ B)} {s₁ s₂ : FloydSym B} {r₁ r₂ : List (FloydSym B)},
      isFloydLetter s₁ = false → isFloydLetter s₂ = false →
      l₁.map floydLetterSym ++ (s₁ :: r₁) = l₂.map floydLetterSym ++ (s₂ :: r₂) →
      l₁ = l₂ ∧ s₁ = s₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, _, _, h => ⟨rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, _, _, hs₁, _, h => by cases (List.cons.inj h).1; simp at hs₁
  | _ :: _, [], _, _, _, _, _, hs₂, h => by rw [← (List.cons.inj h).1] at hs₂; simp at hs₂
  | _ :: _, _ :: _, _, _, _, _, hs₁, hs₂, h =>
    let ⟨hab, htl⟩ := List.cons.inj h
    let ⟨hl, hs, hr⟩ := split_at_nonLetter hs₁ hs₂ htl
    ⟨congrArg₂ List.cons (floydLetterSym_injective hab) hl, hs, hr⟩

private lemma prefix_split_letter {B : Type*} {u₀ z₂ : FreeMonoid (B ⊕ B)} {c : FloydSym B}
    {r A : List (FloydSym B)} (hc : isFloydLetter c = false)
    (h : (floydLetterHom u₀).toList ++ A = (floydLetterHom z₂).toList ++ (c :: r)) :
    ∃ z₂' : FreeMonoid (B ⊕ B), z₂ = u₀ * z₂' := by
  change u₀.toList.map floydLetterSym ++ A = z₂.toList.map floydLetterSym ++ (c :: r) at h
  rcases List.append_eq_append_iff.mp h with ⟨a', hz, _⟩ | ⟨c', hu, hc_eq⟩
  · refine ⟨FreeMonoid.ofList (z₂.toList.drop u₀.toList.length), ?_⟩
    have htake : (z₂.toList.take u₀.toList.length).map floydLetterSym =
        u₀.toList.map floydLetterSym := by
      rw [List.map_take, hz, List.take_left' (List.length_map _)]
    have hu_eq := List.map_injective_iff.mpr floydLetterSym_injective htake
    exact FreeMonoid.ext (by simpa [hu_eq] using
      (List.take_append_drop u₀.toList.length z₂.toList).symm)
  · rcases c' with _ | ⟨d, c''⟩
    · rw [List.append_nil] at hu; refine ⟨1, ?_⟩; rw [mul_one]
      exact FreeMonoid.ext (List.map_injective_iff.mpr floydLetterSym_injective hu.symm)
    · have hd_mem : d ∈ u₀.toList.map floydLetterSym :=
        hu ▸ List.mem_append_right _ List.mem_cons_self
      rcases List.mem_map.mp hd_mem with ⟨_, _, rfl⟩
      rcases List.cons.inj hc_eq with ⟨rfl, _⟩; simp at hc

private lemma drop_leading_diag {A : Type*} {S : Set (FreeMonoid A × FreeMonoid A)} :
    ∀ {l : List (FreeMonoid A × FreeMonoid A)},
      (∀ p ∈ l, p ∈ diagExt S) → (∃ p ∈ l, p ∈ S) →
      (l.map Prod.fst).prod = (l.map Prod.snd).prod →
      ∃ (p₁ : FreeMonoid A × FreeMonoid A) (tl : List (FreeMonoid A × FreeMonoid A)),
        p₁ ∈ S ∧ (∀ p ∈ tl, p ∈ diagExt S) ∧
        p₁.1 * (tl.map Prod.fst).prod = p₁.2 * (tl.map Prod.snd).prod
  | [], _, ⟨_, hp, _⟩, _ => (List.not_mem_nil hp).elim
  | p :: tl, hmem, hex, hprod => by
    classical
    by_cases hpS : p ∈ S
    · exact ⟨p, tl, hpS, fun q hq ↦ hmem q (List.mem_cons_of_mem p hq), by simpa using hprod⟩
    · rcases mem_diagExt_iff.mp (hmem p List.mem_cons_self) with h | ⟨hp12, _⟩
      · exact (hpS h).elim
      · have hex' : ∃ q ∈ tl, q ∈ S := by
          rcases hex with ⟨q, hq_mem, hqS⟩
          rcases List.mem_cons.mp hq_mem with rfl | hq_tl
          · exact (hpS hqS).elim
          · exact ⟨q, hq_tl, hqS⟩
        have hprod' : (tl.map Prod.fst).prod = (tl.map Prod.snd).prod := by
          simp only [List.map_cons, List.prod_cons, hp12] at hprod; exact mul_left_cancel hprod
        exact drop_leading_diag (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)) hex' hprod'

private inductive DiagPairCase {B : Type*} (R : Finset (FreeSemigroup B × FreeSemigroup B))
    (x y : FreeSemigroup B) : FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B) → Prop
  | case1 {u v} : (∃ tl, u.toList = .lCorner :: tl ∨ u.toList = .rCorner :: tl) →
      DiagPairCase R x y (u, v)
  | case2 (u₀ v₀ : FreeMonoid (B ⊕ B)) :
      extConRel (R : Set _) (floydUnbarProj u₀) (floydUnbarProj v₀) →
      DiagPairCase R x y (floydLetterHom u₀, floydLetterHom v₀)
  | case3 (c₁ c₂ : FloydSym B) :
      isFloydLetter c₁ = false → (c₂ = .circ ∨ c₂ = .circBar) →
      DiagPairCase R x y (FreeMonoid.of c₁, FreeMonoid.of c₂)
  | case4 : DiagPairCase R x y
      (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
        FreeMonoid.of .rCorner)
  | case5 : DiagPairCase R x y
      (floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner,
        floydUnbarHom y.toFreeMonoid * FreeMonoid.of .circ * FreeMonoid.of .rCorner)

variable {B : Type*} [Fintype B] [DecidableEq B]

private lemma classify_mem_floydPCP {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} {p : FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)}
    (hp : p ∈ floydPCP R x y) : DiagPairCase R x y p := by
  rcases mem_floydPCP_iff.mp hp with
    rfl | rfl | rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact .case1 ⟨[], Or.inl rfl⟩
  · exact .case4
  · exact .case3 .circ .circBar rfl (Or.inr rfl)
  · exact .case3 .circBar .circ rfl (Or.inl rfl)
  · simpa [floydLetterHom, floydLetterSym] using DiagPairCase.case2 (R := R) (x := x) (y := y)
      (FreeMonoid.of (.inl b)) (FreeMonoid.of (.inr b)) (extConRel_refl _ _)
  · simpa [floydLetterHom, floydLetterSym] using DiagPairCase.case2 (R := R) (x := x) (y := y)
      (FreeMonoid.of (.inr b)) (FreeMonoid.of (.inl b)) (extConRel_refl _ _)
  · rw [← floydLetterHom_inlHom, ← floydLetterHom_inrHom]
    refine .case2 _ _ ?_; rw [floydUnbarProj_inlHom, floydUnbarProj_inrHom]
    exact Or.inr ⟨r.1, r.2, rfl, rfl, SemigroupPresentation.con_of_mem hr⟩
  · rw [← floydLetterHom_inrHom, ← floydLetterHom_inlHom]
    refine .case2 _ _ ?_; rw [floydUnbarProj_inrHom, floydUnbarProj_inlHom]
    exact Or.inr ⟨r.1, r.2, rfl, rfl, SemigroupPresentation.con_of_mem hr⟩

private lemma classify_coord_diag {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} {w : FreeMonoid (FloydSym B)}
    (hw : w ∈ coordSet (floydPCP R x y : Set _)) : DiagPairCase R x y (w, w) := by
  have hL (z : FreeMonoid (B ⊕ B)) : DiagPairCase R x y (floydLetterHom z, floydLetterHom z) :=
    .case2 z z (extConRel_refl _ _)
  rw [mem_coordSet_iff] at hw; rcases hw with ⟨p, hp, hw_eq⟩
  rcases mem_floydPCP_iff.mp hp with
    rfl | rfl | rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · rcases hw_eq with rfl | rfl
    · exact .case1 ⟨[], Or.inl rfl⟩
    · exact .case1 ⟨(floydUnbarHom x.toFreeMonoid * FreeMonoid.of FloydSym.circ).toList,
        Or.inl (by simp [mul_assoc])⟩
  · rcases hw_eq with rfl | rfl
    · exact .case5
    · exact .case1 ⟨[], Or.inr rfl⟩
  · rcases hw_eq with rfl | rfl
    · exact .case3 .circ .circ rfl (Or.inl rfl)
    · exact .case3 .circBar .circBar rfl (Or.inr rfl)
  · rcases hw_eq with rfl | rfl
    · exact .case3 .circBar .circBar rfl (Or.inr rfl)
    · exact .case3 .circ .circ rfl (Or.inl rfl)
  · rcases hw_eq with rfl | rfl
    · simpa [floydLetterHom, floydLetterSym] using hL (FreeMonoid.of (.inl b))
    · simpa [floydLetterHom, floydLetterSym] using hL (FreeMonoid.of (.inr b))
  · rcases hw_eq with rfl | rfl
    · simpa [floydLetterHom, floydLetterSym] using hL (FreeMonoid.of (.inr b))
    · simpa [floydLetterHom, floydLetterSym] using hL (FreeMonoid.of (.inl b))
  · rcases hw_eq with rfl | rfl
    · rw [← floydLetterHom_inlHom]; exact hL _
    · rw [← floydLetterHom_inrHom]; exact hL _
  · rcases hw_eq with rfl | rfl
    · rw [← floydLetterHom_inrHom]; exact hL _
    · rw [← floydLetterHom_inlHom]; exact hL _

private lemma classify_mem_diagExt {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} {p : FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)}
    (hp : p ∈ diagExt (floydPCP R x y : Set _)) : DiagPairCase R x y p := by
  rcases mem_diagExt_iff.mp hp with hpP | ⟨h12, hc⟩
  · exact classify_mem_floydPCP hpP
  · rcases p with ⟨u, v⟩; dsimp only at h12 hc; subst h12; exact classify_coord_diag hc

private lemma start_pair_of_first_mem {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} {p₁ : FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)}
    {uSuffix vSuffix : FreeMonoid (FloydSym B)}
    (hp₁ : p₁ ∈ floydPCP R x y) (hEq : p₁.1 * uSuffix = p₁.2 * vSuffix) :
    p₁ = (FreeMonoid.of .lCorner,
      FreeMonoid.of .lCorner * floydUnbarHom x.toFreeMonoid * FreeMonoid.of .circ) := by
  have hl := congrArg FreeMonoid.toList hEq
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul] at hl
  rcases mem_floydPCP_iff.mp hp₁ with
    rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · rfl
  · simp only [FreeMonoid.toList_mul, toList_floydUnbarHom_toFreeMonoid,
      FreeMonoid.toList_of, List.cons_append] at hl
    nomatch (List.cons.inj hl).1
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · rw [toList_floydUnbarHom_toFreeMonoid, toList_floydBarHom_toFreeMonoid,
      List.cons_append, List.cons_append] at hl
    nomatch (List.cons.inj hl).1
  · rw [toList_floydBarHom_toFreeMonoid, toList_floydUnbarHom_toFreeMonoid,
      List.cons_append, List.cons_append] at hl
    nomatch (List.cons.inj hl).1

private lemma sweep_cut_induction {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B} :
    ∀ (rem : List (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)))
      (z₁ z₂ : FreeMonoid (B ⊕ B)) (c : FloydSym B),
      (c = .circ ∨ c = .circBar) →
      (∀ p ∈ rem, p ∈ diagExt (floydPCP R x y : Set _)) →
      extConRel (R : Set _) (floydUnbarProj z₁ * floydUnbarProj z₂) x.toFreeMonoid →
      (rem.map Prod.fst).prod =
        (floydLetterHom z₂ * FreeMonoid.of c * floydLetterHom z₁) * (rem.map Prod.snd).prod →
      SemigroupPresentation.con (R : Set _) x y
  | [], _, z₂, c, _, _, _, hEq => by
    have hlen := congrArg (fun w : FreeMonoid (FloydSym B) ↦ w.toList.length) hEq; simp at hlen
  | p :: rest, z₁, z₂, c, hc, hmem, hInv, hEq => by
    have hc_false : isFloydLetter c = false := by rcases hc with rfl | rfl <;> rfl
    have hp_case := classify_mem_diagExt (hmem p List.mem_cons_self)
    have hmem_rest : ∀ q ∈ rest, q ∈ diagExt (floydPCP R x y : Set _) :=
      fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.prod_cons] at hEq
    rcases hp_case with
      @⟨u, _, ⟨tl, hcorn⟩⟩ | ⟨u₀, v₀, huv_con⟩ | ⟨c₁, c₂, hc₁, hc₂⟩ | _ | _
    · -- Case 1: first letter of `u` is `.lCorner` or `.rCorner`
      have hl := congrArg FreeMonoid.toList hEq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
      rcases z₂ with ⟨_ | ⟨s, z₂_tl⟩⟩
      · rcases hcorn with hu | hu <;> rw [hu] at hl <;> simp only [List.cons_append] at hl
        · rcases hc with rfl | rfl <;> nomatch (List.cons.inj hl).1
        · rcases hc with rfl | rfl <;> nomatch (List.cons.inj hl).1
      · change u.toList ++ _ = (floydLetterSym s :: _) ++ _ at hl
        rcases hcorn with hu | hu <;> rw [hu] at hl <;> simp only [List.cons_append] at hl
        · cases s <;> nomatch (List.cons.inj hl).1
        · cases s <;> nomatch (List.cons.inj hl).1
    · -- Case 2: copy, rewrite, or letter-diagonal pair `(floydLetterHom u₀, floydLetterHom v₀)`
      have hl := congrArg FreeMonoid.toList hEq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
        List.singleton_append] at hl
      obtain ⟨z₂', rfl⟩ := prefix_split_letter hc_false hl
      have hEq' : (rest.map Prod.fst).prod =
          (floydLetterHom z₂' * FreeMonoid.of c * floydLetterHom (z₁ * v₀)) *
            (rest.map Prod.snd).prod :=
        mul_left_cancel (a := floydLetterHom u₀) (by simpa [map_mul, mul_assoc] using hEq)
      have hInv' : extConRel (R : Set _)
          (floydUnbarProj (z₁ * v₀) * floydUnbarProj z₂') x.toFreeMonoid := by
        rw [map_mul, mul_assoc]
        have hmid := extConRel_mul (extConRel_refl (R : Set _) (floydUnbarProj z₁))
          (extConRel_mul (extConRel_symm huv_con) (extConRel_refl _ (floydUnbarProj z₂')))
        rw [← map_mul floydUnbarProj u₀ z₂'] at hmid; exact extConRel_trans hmid hInv
      exact sweep_cut_induction rest (z₁ * v₀) z₂' c hc hmem_rest hInv' hEq'
    · -- Case 3: separator or separator-diagonal pair `(of c₁, of c₂)`
      have hl := congrArg FreeMonoid.toList hEq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
        List.singleton_append] at hl
      have hl' : ([] : List (B ⊕ B)).map floydLetterSym ++
          (c₁ :: (rest.map Prod.fst).prod.toList) =
          z₂.toList.map floydLetterSym ++
            (c :: ((floydLetterHom z₁).toList ++ c₂ :: (rest.map Prod.snd).prod.toList)) := hl
      obtain ⟨hz₂_nil, rfl, htail⟩ := split_at_nonLetter hc₁ hc_false hl'
      have hz₂ : z₂ = 1 := FreeMonoid.ext hz₂_nil.symm; subst hz₂
      exact sweep_cut_induction rest 1 z₁ c₂ hc₂ hmem_rest (by simpa using hInv)
        (FreeMonoid.ext (by simpa [List.append_assoc] using htail))
    · -- Case 4: end pair `(floydUnbarHom y.toFreeMonoid * of .circ * of .rCorner, of .rCorner)`
      rw [← floydLetterHom_inlHom] at hEq
      have hl := congrArg FreeMonoid.toList hEq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
        List.singleton_append] at hl
      obtain ⟨hz₂_eq, _, htail⟩ := split_at_nonLetter (s₁ := .circ) rfl hc_false hl
      have hz₂ : z₂ = FreeMonoid.inlHom y.toFreeMonoid := FreeMonoid.ext hz₂_eq.symm
      have htail' : ([] : List (B ⊕ B)).map floydLetterSym ++
          (.rCorner :: (rest.map Prod.fst).prod.toList) =
          z₁.toList.map floydLetterSym ++
            (.rCorner :: (rest.map Prod.snd).prod.toList) := htail
      obtain ⟨hz₁_nil, _, _⟩ := split_at_nonLetter (s₁ := .rCorner) (s₂ := .rCorner) rfl rfl htail'
      have hz₁ : z₁ = 1 := FreeMonoid.ext hz₁_nil.symm
      rw [hz₁, hz₂, map_one, one_mul, floydUnbarProj_inlHom] at hInv
      exact extConRel_toFreeMonoid_iff.mp (extConRel_symm hInv)
    · -- Case 5: diagonal of end-pair top `(y ∘ ⌟, y ∘ ⌟)`
      rw [← floydLetterHom_inlHom] at hEq
      have hEq_comb :
          floydLetterHom (FreeMonoid.inlHom y.toFreeMonoid) * FreeMonoid.of .circ *
            FreeMonoid.of .rCorner * (rest.map Prod.fst).prod =
          floydLetterHom z₂ * FreeMonoid.of c *
            floydLetterHom (z₁ * FreeMonoid.inlHom y.toFreeMonoid) * FreeMonoid.of .circ *
            FreeMonoid.of .rCorner * (rest.map Prod.snd).prod := by
        simpa [map_mul, mul_assoc] using hEq
      have hl := congrArg FreeMonoid.toList hEq_comb
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
        List.singleton_append] at hl
      obtain ⟨_, _, htail⟩ := split_at_nonLetter (s₁ := .circ) rfl hc_false hl
      have htail' : ([] : List (B ⊕ B)).map floydLetterSym ++
          (.rCorner :: (rest.map Prod.fst).prod.toList) =
          (z₁ * FreeMonoid.inlHom y.toFreeMonoid).toList.map floydLetterSym ++
            (.circ :: .rCorner :: (rest.map Prod.snd).prod.toList) := htail
      obtain ⟨_, hbad, _⟩ := split_at_nonLetter (s₁ := .rCorner) (s₂ := .circ) rfl rfl htail'
      nomatch hbad

/-- Soundness of Floyd's reduction: any diagonal-augmented PCP solution of `floydPCP R x y`
implies `SemigroupPresentation.con (R : Set _) x y` (even without assuming `R` is symmetric). -/
theorem con_of_hasDiagAugmentedSolution_floydPCP
    {R : Finset (FreeSemigroup B × FreeSemigroup B)} {x y : FreeSemigroup B}
    (hSol : HasDiagAugmentedSolution
      (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)))) :
    SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) x y := by
  obtain ⟨l, hmem, hex, hprod⟩ := hasDiagAugmentedSolution_iff_exists_list.mp hSol
  obtain ⟨p₁, tl, hp₁, htl_mem, hprod₁⟩ := drop_leading_diag hmem hex hprod
  rw [start_pair_of_first_mem hp₁ hprod₁] at hprod₁
  have htl_eq : (tl.map Prod.fst).prod =
      (floydLetterHom (FreeMonoid.inlHom x.toFreeMonoid) * FreeMonoid.of .circ *
        floydLetterHom 1) * (tl.map Prod.snd).prod := by
    rw [floydLetterHom_inlHom, map_one, mul_one]
    exact mul_left_cancel (a := FreeMonoid.of .lCorner) (by simpa [mul_assoc] using hprod₁)
  exact sweep_cut_induction tl 1 (FreeMonoid.inlHom x.toFreeMonoid) .circ
    (Or.inl rfl) htl_mem (by simpa using extConRel_refl (R : Set _) x.toFreeMonoid) htl_eq

end Soundness

/-! #### Full Sweep-Cut Equivalences and Sharpness -/

section EquivalencesAndSharpness
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Floyd's Reduction Theorem (three-way equivalence): for a finite symmetric semigroup relation
`R`, word congruence `SemigroupPresentation.con (R : Set _) x y`, ordinary PCP solvability of
`floydPCP R x y`, and diagonal-augmented PCP solvability of `floydPCP R x y` are equivalent. -/
theorem tfae_floydPCP {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) (x y : FreeSemigroup B) :
    List.TFAE
      [SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) x y,
        HasSolution (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))),
        HasDiagAugmentedSolution
          (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B)))] := by
  tfae_have 1 → 2 := hasSolution_floydPCP_of_con hSym
  tfae_have 2 → 3 := HasSolution.hasDiagAugmentedSolution
  tfae_have 3 → 1 := con_of_hasDiagAugmentedSolution_floydPCP
  tfae_finish

/-- For a finite symmetric semigroup relation `R`, `x` and `y` are congruent modulo `R` if and only
if `floydPCP R x y` has a PCP solution. -/
theorem con_iff_hasSolution_floydPCP {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) (x y : FreeSemigroup B) :
    SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) x y ↔
      HasSolution (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) :=
  ⟨hasSolution_floydPCP_of_con hSym,
    fun h ↦ con_of_hasDiagAugmentedSolution_floydPCP h.hasDiagAugmentedSolution⟩

/-- For a finite symmetric semigroup relation `R`, `x` and `y` are congruent modulo `R` if and only
if `floydPCP R x y` has a diagonal-augmented PCP solution. -/
theorem con_iff_hasDiagAugmentedSolution_floydPCP
    {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) (x y : FreeSemigroup B) :
    SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) x y ↔
      HasDiagAugmentedSolution
        (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) :=
  ⟨fun h ↦ (hasSolution_floydPCP_of_con hSym h).hasDiagAugmentedSolution,
    con_of_hasDiagAugmentedSolution_floydPCP⟩

/-- For a finite symmetric semigroup relation `R`, `floydPCP R x y` has an ordinary PCP solution if
and only if it has a diagonal-augmented PCP solution. -/
theorem hasSolution_floydPCP_iff_hasDiagAugmentedSolution
    {R : Finset (FreeSemigroup B × FreeSemigroup B)}
    (hSym : ∀ p ∈ R, (p.2, p.1) ∈ R) (x y : FreeSemigroup B) :
    HasSolution (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) ↔
      HasDiagAugmentedSolution
        (floydPCP R x y : Set (FreeMonoid (FloydSym B) × FreeMonoid (FloydSym B))) :=
  ⟨HasSolution.hasDiagAugmentedSolution,
    fun h ↦ hasSolution_floydPCP_of_con hSym (con_of_hasDiagAugmentedSolution_floydPCP h)⟩

end EquivalencesAndSharpness

section AsymmetricSharpness

private def countOneSym : FloydSym (Fin 2) → ℕ
  | .unbar 1 | .bar 1 => 1
  | _ => 0

private def wordCountOne (w : FreeMonoid (FloydSym (Fin 2))) : ℕ :=
  (w.toList.map countOneSym).sum

private lemma wordCountOne_mul (u v : FreeMonoid (FloydSym (Fin 2))) :
    wordCountOne (u * v) = wordCountOne u + wordCountOne v := by
  simp [wordCountOne, FreeMonoid.toList_mul]

private lemma wordCountOne_prod : ∀ l : List (FreeMonoid (FloydSym (Fin 2))),
    wordCountOne l.prod = (l.map wordCountOne).sum
  | [] => rfl
  | _ :: tl => by simp [wordCountOne_mul, wordCountOne_prod tl]

/-- Sharpness of symmetry in `con_iff_hasSolution_floydPCP`: for the asymmetric one-relator set
`R = {(of 0, of 1)}` over `Fin 2`, `of 1` and `of 0` are congruent in `SemigroupPresentation.con R`
yet `floydPCP R (of 1) (of 0)` admits no PCP solution. -/
theorem con_and_not_hasSolution_floydPCP_asymmetric :
    let R : Finset (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2)) :=
      {(FreeSemigroup.of 0, FreeSemigroup.of 1)}
    SemigroupPresentation.con (R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2)))
        (FreeSemigroup.of 1) (FreeSemigroup.of 0) ∧
      ¬ HasSolution (floydPCP R (FreeSemigroup.of 1) (FreeSemigroup.of 0) :
          Set (FreeMonoid (FloydSym (Fin 2)) × FreeMonoid (FloydSym (Fin 2)))) := by
  intro R
  refine ⟨(SemigroupPresentation.con
      (R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2)))).symm
      (SemigroupPresentation.con_of_mem (Finset.mem_coe.mpr (Finset.mem_singleton_self _))), ?_⟩
  intro hSol
  obtain ⟨l, hne, hmem, hprod⟩ := hasSolution_iff_exists_list.mp hSol
  rcases l with _ | ⟨p₁, tl⟩
  · exact hne rfl
  have hp₁_S : p₁ ∈ floydPCP R (FreeSemigroup.of 1) (FreeSemigroup.of 0) :=
    Finset.mem_coe.mp (hmem p₁ List.mem_cons_self)
  have hprod₁ : p₁.1 * (tl.map Prod.fst).prod = p₁.2 * (tl.map Prod.snd).prod := by
    simpa using hprod
  have hp₁_eq := start_pair_of_first_mem hp₁_S hprod₁
  have hle : ∀ q ∈ floydPCP R (FreeSemigroup.of 1) (FreeSemigroup.of 0),
      wordCountOne q.1 ≤ wordCountOne q.2 := by
    intro q hq
    rcases mem_floydPCP_iff.mp hq with
      rfl | rfl | rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · decide
    · decide
    · decide
    · decide
    · fin_cases b <;> decide
    · fin_cases b <;> decide
    · rw [Finset.mem_singleton] at hr; subst hr; decide
    · rw [Finset.mem_singleton] at hr; subst hr; decide
  rw [hp₁_eq] at hprod₁
  have hcnt := congrArg wordCountOne hprod₁
  rw [wordCountOne_mul, wordCountOne_mul, wordCountOne_prod, wordCountOne_prod, List.map_map,
    List.map_map] at hcnt
  have hp₁_cnt :
      wordCountOne (FreeMonoid.of (.lCorner : FloydSym (Fin 2))) = 0 ∧
      wordCountOne (FreeMonoid.of .lCorner *
        floydUnbarHom (FreeSemigroup.of (1 : Fin 2)).toFreeMonoid * FreeMonoid.of .circ) = 1 := by
    decide
  rw [hp₁_cnt.1, hp₁_cnt.2] at hcnt
  have hsum_le := list_sum_map_le (wordCountOne ∘ Prod.fst) (wordCountOne ∘ Prod.snd)
    (ts := tl) fun q hq ↦ hle q (Finset.mem_coe.mp (hmem q (List.mem_cons_of_mem p₁ hq)))
  omega

end AsymmetricSharpness
end FloydReduction

/-! ### 4. Unary Alphabet Sharpness -/

section UnarySharpness

private lemma eq_iff_length_eq_of_subsingleton {A : Type*} [Subsingleton A]
    {u v : FreeMonoid A} : u = v ↔ u.toList.length = v.toList.length := by
  refine ⟨congrArg (fun w : FreeMonoid A ↦ w.toList.length), fun h ↦ FreeMonoid.ext ?_⟩
  rcases u with ⟨lu⟩; rcases v with ⟨lv⟩
  change lu.length = lv.length at h; change lu = lv
  induction lu generalizing lv with
  | nil => cases lv with | nil => rfl | cons _ _ => simp at h
  | cons a tl ih =>
    cases lv with
    | nil => simp at h
    | cons b tl' => exact congrArg₂ List.cons (Subsingleton.elim a b) (ih tl' (Nat.succ.inj h))

private lemma length_toList_prod_map {A α : Type*} (f : α → FreeMonoid A) :
    ∀ l : List α, ((l.map f).prod).toList.length = (l.map fun x ↦ (f x).toList.length).sum
  | [] => rfl
  | _ :: tl => by
    rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, List.length_append,
      length_toList_prod_map f tl, List.map_cons, List.sum_cons]

/-- Over a subsingleton (empty or unary) alphabet `A`, a PCP instance `S` has a solution if and
only if either `S` contains a length-balanced pair or `S` contains both a strictly lengthening pair
and a strictly shortening pair. -/
theorem hasSolution_iff_of_subsingleton {A : Type*} [Subsingleton A]
    (S : Set (FreeMonoid A × FreeMonoid A)) :
    HasSolution S ↔
      (∃ p ∈ S, p.1.toList.length = p.2.toList.length) ∨
        ((∃ p ∈ S, p.1.toList.length < p.2.toList.length) ∧
          (∃ q ∈ S, q.2.toList.length < q.1.toList.length)) := by
  rw [hasSolution_iff_exists_list]
  constructor
  · rintro ⟨l, hne, hmem, hprod⟩
    have hsum : (l.map fun p ↦ p.1.toList.length).sum = (l.map fun p ↦ p.2.toList.length).sum := by
      rw [← length_toList_prod_map Prod.fst, ← length_toList_prod_map Prod.snd, hprod]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hno_eq, hno_both⟩
    rcases l with _ | ⟨p₀, tl⟩
    · exact hne rfl
    have hp₀S : p₀ ∈ S := hmem p₀ List.mem_cons_self
    rcases lt_or_gt_of_ne (hno_eq p₀ hp₀S) with hp₀_lt | hp₀_gt
    · have hall_lt : ∀ q ∈ S, q.1.toList.length < q.2.toList.length := fun q hq ↦ by
        have := hno_eq q hq; have := hno_both ⟨p₀, hp₀S, hp₀_lt⟩ q hq; omega
      have hrest := list_sum_map_le (fun p : FreeMonoid A × FreeMonoid A ↦ p.1.toList.length)
        (fun p ↦ p.2.toList.length) (ts := tl)
        fun q hq ↦ le_of_lt (hall_lt q (hmem q (List.mem_cons_of_mem p₀ hq)))
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    · have hall_gt : ∀ p ∈ S, p.2.toList.length < p.1.toList.length := fun p hp ↦ by
        have := hno_eq p hp; by_contra hle_p
        have := hno_both ⟨p, hp, by omega⟩ p₀ hp₀S; omega
      have hrest := list_sum_map_le (fun p : FreeMonoid A × FreeMonoid A ↦ p.2.toList.length)
        (fun p ↦ p.1.toList.length) (ts := tl)
        fun q hq ↦ le_of_lt (hall_gt q (hmem q (List.mem_cons_of_mem p₀ hq)))
      simp only [List.map_cons, List.sum_cons] at hsum; omega
  · rintro (⟨p, hpS, heq⟩ | ⟨⟨p, hpS, hp_lt⟩, ⟨q, hqS, hq_gt⟩⟩)
    · refine ⟨[p], List.cons_ne_nil _ _, fun r hr ↦ (List.mem_singleton.mp hr) ▸ hpS, ?_⟩
      simpa using eq_iff_length_eq_of_subsingleton.mpr heq
    · let d₁ := p.2.toList.length - p.1.toList.length
      let d₂ := q.1.toList.length - q.2.toList.length
      refine ⟨List.replicate d₂ p ++ List.replicate d₁ q, ?_, ?_, ?_⟩
      · intro hnil
        have hd₂_zero : d₂ = 0 := by simpa using (List.append_eq_nil_iff.mp hnil).1
        omega
      · intro r hr
        rcases List.mem_append.mp hr with hrp | hrq
        · exact (List.eq_of_mem_replicate hrp) ▸ hpS
        · exact (List.eq_of_mem_replicate hrq) ▸ hqS
      · rw [eq_iff_length_eq_of_subsingleton, length_toList_prod_map, length_toList_prod_map]
        simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
          smul_eq_mul]
        have hp_add : p.2.toList.length = p.1.toList.length + d₁ := by omega
        have hq_add : q.1.toList.length = q.2.toList.length + d₂ := by omega
        rw [hp_add, hq_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm d₁ d₂]; omega

/-- Over an empty alphabet `A`, a finite PCP instance `S` is solvable if and only if `S` is
nonempty. -/
theorem hasSolution_iff_nonempty_of_isEmpty {A : Type*} [IsEmpty A]
    (S : Finset (FreeMonoid A × FreeMonoid A)) :
    HasSolution (S : Set (FreeMonoid A × FreeMonoid A)) ↔ S.Nonempty := by
  have hlen : ∀ w : FreeMonoid A, w.toList.length = 0 := fun
    | ⟨[]⟩ => rfl
    | ⟨a :: _⟩ => isEmptyElim a
  rw [hasSolution_iff_of_subsingleton]; simp [Finset.Nonempty, hlen]

/-- Over a finite unary alphabet (`Fintype.card A = 1`), solvability of a finite PCP instance `S`
is characterized by a single length-balanced pair or a pair of opposite-sign length differences. -/
theorem hasSolution_iff_of_card_eq_one {A : Type*} [Fintype A] (hA : Fintype.card A = 1)
    (S : Finset (FreeMonoid A × FreeMonoid A)) :
    HasSolution (S : Set (FreeMonoid A × FreeMonoid A)) ↔
      (∃ p ∈ S, p.1.toList.length = p.2.toList.length) ∨
        ((∃ p ∈ S, p.1.toList.length < p.2.toList.length) ∧
          (∃ q ∈ S, q.2.toList.length < q.1.toList.length)) := by
  let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hA)
  simpa using hasSolution_iff_of_subsingleton (S : Set (FreeMonoid A × FreeMonoid A))

/-- Over any finite alphabet of cardinality at most `1` (`Fintype.card A ≤ 1`), solvability of a
finite PCP instance `S` is characterized by a length-balanced pair or opposite-sign length
differences. -/
theorem hasSolution_iff_of_card_le_one {A : Type*} [Fintype A] (hA : Fintype.card A ≤ 1)
    (S : Finset (FreeMonoid A × FreeMonoid A)) :
    HasSolution (S : Set (FreeMonoid A × FreeMonoid A)) ↔
      (∃ p ∈ S, p.1.toList.length = p.2.toList.length) ∨
        ((∃ p ∈ S, p.1.toList.length < p.2.toList.length) ∧
          (∃ q ∈ S, q.2.toList.length < q.1.toList.length)) := by
  let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA
  simpa using hasSolution_iff_of_subsingleton (S : Set (FreeMonoid A × FreeMonoid A))

/-- Sharpness in alphabet size (primitive recursiveness): when `Fintype.card A ≤ 1`, PCP
solvability `HasSolution (S : Set _)` on `Finset (FreeMonoid A × FreeMonoid A)` is primitive
recursive. -/
theorem primrecPred_hasSolution_of_card_le_one {A : Type*} [Fintype A] [Primcodable A]
    (hA : Fintype.card A ≤ 1) :
    PrimrecPred (fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      HasSolution (S : Set (FreeMonoid A × FreeMonoid A))) := by
  have hlen₁ : Primrec fun p : FreeMonoid A × FreeMonoid A ↦ p.1.toList.length :=
    Primrec.list_length.comp (FreeMonoid.primrec_toList.comp Primrec.fst)
  have hlen₂ : Primrec fun p : FreeMonoid A × FreeMonoid A ↦ p.2.toList.length :=
    Primrec.list_length.comp (FreeMonoid.primrec_toList.comp Primrec.snd)
  have heq := PaperLib.Finset.primrecPred_exists_mem (Primrec.eq.comp hlen₁ hlen₂)
  have hlt := PaperLib.Finset.primrecPred_exists_mem (Primrec.nat_lt.comp hlen₁ hlen₂)
  have hgt := PaperLib.Finset.primrecPred_exists_mem (Primrec.nat_lt.comp hlen₂ hlen₁)
  exact (heq.or (hlt.and hgt)).of_eq fun S ↦ (hasSolution_iff_of_card_le_one hA S).symm

/-- Sharpness in alphabet size (decidability): when `Fintype.card A ≤ 1`, PCP solvability
`HasSolution (S : Set _)` on `Finset (FreeMonoid A × FreeMonoid A)` is computable (decidable). -/
theorem computablePred_hasSolution_of_card_le_one {A : Type*} [Fintype A] [Primcodable A]
    (hA : Fintype.card A ≤ 1) :
    ComputablePred (fun S : Finset (FreeMonoid A × FreeMonoid A) ↦
      HasSolution (S : Set (FreeMonoid A × FreeMonoid A))) :=
  (primrecPred_hasSolution_of_card_le_one hA).computablePred

end UnarySharpness

end PaperLib.Computability.PostCorrespondence
