module

public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic
public import Mathlib.Computability.PartrecCode

import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Logic.Small.List
import TauCeti.Computability.RE

/-!
# Analytical Level Two ($\Sigma^1_2$, $\Pi^1_2$, $\Delta^1_2$), Universal Sets, and Shoenfield Trees

This module extends the effective descriptive set theory of
`PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic` to the second level of the
lightface analytical hierarchy ($\Sigma^1_2$, $\Pi^1_2$, and $\Delta^1_2$) on arbitrary
primitive-codable spaces $X$ (`[Primcodable X]`), together with universal sets, diagonal hierarchy
separations, ordinal/cardinal rank characterizations of tree well-foundedness, and the Shoenfield
tree representation theorem.

## Main declarations

* `PaperLib.Descriptive.IsLightfaceSigma12`, `PaperLib.Descriptive.IsLightfacePi12`, and
  `PaperLib.Descriptive.IsLightfaceDelta12`: lightface $\Sigma^1_2$, $\Pi^1_2$, and $\Delta^1_2$
  pointclasses on primitive-codable spaces $X$, with `_def`, `_iff`, and `@[simp, grind =]`
  `_compl_iff` APIs, plus the dual $\Pi^1_2$ normal form
  `PaperLib.Descriptive.isLightfacePi12_iff_forall_exists_computable`.
* Hierarchy inclusion and closure: every lightface $\Pi^1_1$ and $\Sigma^1_1$ set belongs to
  $\Delta^1_2$ (`PaperLib.Descriptive.IsLightfacePi11.isLightfaceSigma12`,
  `PaperLib.Descriptive.IsLightfaceSigma11.isLightfacePi12`,
  `PaperLib.Descriptive.IsLightfaceSigma11.isLightfaceSigma12`,
  `PaperLib.Descriptive.IsLightfacePi11.isLightfacePi12`,
  `PaperLib.Descriptive.IsLightfacePi11.isLightfaceDelta12`,
  `PaperLib.Descriptive.IsLightfaceSigma11.isLightfaceDelta12`); closure of $\Sigma^1_2$,
  $\Pi^1_2$, and $\Delta^1_2$ under computable predicates, computable preimages, many-one and
  one-one reducibility, binary unions, binary intersections, and existential/universal number
  quantification.
* Universal sets, diagonal separation, and hardness:
  - `PaperLib.Descriptive.universalPi11`, `PaperLib.Descriptive.isLightfacePi11_universalPi11`,
    `PaperLib.Descriptive.exists_index_universalPi11`,
    `PaperLib.Descriptive.exists_isLightfacePi11_not_isLightfaceSigma11`,
    `PaperLib.Descriptive.exists_isLightfaceSigma11_not_isLightfacePi11`,
    `PaperLib.Descriptive.not_isLightfacePi11_of_sigma11_hard`, and
    `PaperLib.Descriptive.not_isLightfaceSigma11_of_pi11_hard`.
  - `PaperLib.Descriptive.universalSigma12`,
    `PaperLib.Descriptive.isLightfaceSigma12_universalSigma12`,
    `PaperLib.Descriptive.exists_index_universalSigma12`,
    `PaperLib.Descriptive.exists_isLightfaceSigma12_not_isLightfacePi12`,
    `PaperLib.Descriptive.exists_isLightfacePi12_not_isLightfaceSigma12`,
    `PaperLib.Descriptive.not_isLightfacePi12_of_sigma12_hard`, and
    `PaperLib.Descriptive.not_isLightfaceSigma12_of_pi12_hard`.
  - Countability and Cantor non-membership
    (`PaperLib.Descriptive.countable_setOf_isLightfaceSigma12`,
    `PaperLib.Descriptive.exists_not_isLightfaceSigma12_and_not_isLightfacePi12`, and
    `PaperLib.Descriptive.exists_isLightfaceDelta12_not_isLightfacePi11_and_not_isLightfaceSigma11`
    separating $\Pi^1_1 \cup \Sigma^1_1 \subsetneq \Delta^1_2$).
* Countable ordinals, parametric Kleene trees, rank characterizations, and Shoenfield trees:
  - `PaperLib.Descriptive.CountableOrdinal`, `PaperLib.Descriptive.card_countableOrdinal`, and
    `PaperLib.Descriptive.small_countableOrdinal`.
  - `PaperLib.Descriptive.kleeneTree2`, `PaperLib.Descriptive.mem_kleeneTree2_iff`, and
    `PaperLib.Descriptive.isWellFounded_kleeneTree2_iff`.
  - `PaperLib.Descriptive.isWellFounded_iff_wellFounded_strictPrefix`,
    `PaperLib.Descriptive.isWellFounded_iff_exists_ordinal_rank`,
    `PaperLib.Descriptive.isWellFounded_iff_exists_cardinal_rank`,
    `PaperLib.Descriptive.isWellFounded_iff_exists_cardinal_rank_small`, and
    `PaperLib.Descriptive.isWellFounded_iff_exists_countableOrdinal_rank`.
  - `PaperLib.Descriptive.shoenfieldTree`, `PaperLib.Descriptive.mem_shoenfieldTree_iff`,
    `PaperLib.Descriptive.exists_forall_exists_iff_exists_branch_shoenfieldTree`,
    `PaperLib.Descriptive.exists_forall_exists_iff_not_isWellFounded_shoenfieldTree`,
    `PaperLib.Descriptive.forall_exists_forall_false_iff_isWellFounded_shoenfieldTree`, and
    `PaperLib.Descriptive.forall_exists_forall_false_iff_exists_cardinal_rank_shoenfieldTree`.
-/

public section

universe u v

open scoped Ordinal

namespace PaperLib.Descriptive

/-! ### Internal computability, prefix, and tree-rank helpers -/

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred (fun a ↦ f a = true) :=
  Computable.computablePred (hf.of_eq fun a ↦ by cases f a <;> rfl)

private lemma computablePred_exists_le {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred (fun x : α × ℕ ↦ p x.1 x.2)) {b : α → ℕ} (hb : Computable b) :
    ComputablePred (fun a : α ↦ ∃ y ≤ b a, p a y) := by
  refine (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (Computable.id.pair (Computable.succ.comp hb)))
    (ComputablePred.exists_lt (p := p) hp)).of_eq fun a ↦ ?_
  dsimp only [id_eq, Nat.succ_eq_add_one]
  simp only [Nat.lt_succ_iff]

private lemma take_ofFn_nat {A : Type*} (f : ℕ → A) {k m : ℕ} (hkm : k ≤ m) :
    (List.ofFn (fun i : Fin m ↦ f i)).take k = List.ofFn (fun i : Fin k ↦ f i) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hkm]
  rfl

private lemma map_ofFn_nat {A B : Type*} (g : A → B) (f : ℕ → A) (m : ℕ) :
    (List.ofFn (fun i : Fin m ↦ f i)).map g = List.ofFn (fun i : Fin m ↦ g (f i)) := by
  rw [List.map_ofFn]
  rfl

private lemma exists_code_evaln_iff {α : Type*} [Primcodable α] {R : α → Bool}
    (hR : Computable R) :
    ∃ c : Nat.Partrec.Code, ∀ a : α,
      R a = true ↔
        ∃ k : ℕ, Nat.Partrec.Code.evaln k c (Encodable.encode a) =
          some (Encodable.encode true) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, fun a ↦ ?_⟩
  have hceval := congrFun hc (Encodable.encode a)
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val,
    Part.map_some] at hceval
  have hmem : Encodable.encode true ∈ c.eval (Encodable.encode a) ↔ R a = true := by
    rw [hceval, Part.mem_some_iff, Encodable.encode_inj, eq_comm]
  rw [← hmem, Nat.Partrec.Code.evaln_complete]
  rfl

private lemma nodeRank_le_of_append {A : Type*} {T : _root_.Descriptive.tree A}
    (hT : _root_.Descriptive.Tree.IsWellFounded T) {x l : List A} (hxl : x ++ l ∈ T) :
    (hT.apply ⟨x ++ l, hxl⟩).rank ≤
      (hT.apply ⟨x, _root_.Descriptive.Tree.mem_of_append hxl⟩).rank := by
  induction l generalizing x with
  | nil => simp
  | cons a ls ih =>
    have hxl' : (x ++ [a]) ++ ls ∈ T := by simpa [List.append_assoc] using hxl
    have hle : (hT.apply ⟨x ++ (a :: ls), hxl⟩).rank ≤
        (hT.apply ⟨x ++ [a], _root_.Descriptive.Tree.mem_of_append hxl'⟩).rank := by
      simpa [List.append_assoc] using ih hxl'
    have hlt : (hT.apply ⟨x ++ [a], _root_.Descriptive.Tree.mem_of_append hxl'⟩).rank <
        (hT.apply ⟨x, _root_.Descriptive.Tree.mem_of_append hxl⟩).rank :=
      (hT.apply ⟨x, _root_.Descriptive.Tree.mem_of_append hxl⟩).rank_lt_of_rel
        (_root_.Descriptive.Tree.childRel_iff.mpr ⟨a, rfl⟩)
    exact hle.trans hlt.le

private lemma nodeRank_lt_of_strictPrefix {A : Type*} {T : _root_.Descriptive.tree A}
    (hT : _root_.Descriptive.Tree.IsWellFounded T) {u v : T} (hpref : v.1 <+: u.1)
    (hne : v.1 ≠ u.1) :
    (hT.apply u).rank < (hT.apply v).rank := by
  rcases hpref with ⟨l, hl⟩
  cases l with
  | nil =>
    exact False.elim (hne (by simpa using hl))
  | cons a ls =>
    have hmem : v.1 ++ (a :: ls) ∈ T := hl ▸ u.2
    have hmem' : (v.1 ++ [a]) ++ ls ∈ T := by simpa [List.append_assoc] using hmem
    have hchild : _root_.Descriptive.Tree.ChildRel T
        ⟨v.1 ++ [a], _root_.Descriptive.Tree.mem_of_append hmem'⟩ v :=
      _root_.Descriptive.Tree.childRel_iff.mpr ⟨a, rfl⟩
    have hle : (hT.apply u).rank ≤
        (hT.apply ⟨v.1 ++ [a], _root_.Descriptive.Tree.mem_of_append hmem'⟩).rank := by
      have hu : u = ⟨(v.1 ++ [a]) ++ ls, hmem'⟩ :=
        Subtype.ext (by simpa [List.append_assoc] using hl.symm)
      rw [hu]
      exact nodeRank_le_of_append hT hmem'
    exact hle.trans_lt ((hT.apply v).rank_lt_of_rel hchild)

private lemma zero_lt_aleph_one_ord :
    (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]
  exact Ordinal.omega_pos 1

/-! ### 1. Lightface $\Sigma^1_2$, $\Pi^1_2$, and $\Delta^1_2$ Pointclasses -/

section NormalForm

variable {X : Type*} [Primcodable X]

/-- Kleene normal form for a lightface $\Sigma^1_2$ subset $A \subseteq X$ of a primitive-codable
space $X$: there exists a computable Boolean relation
$R : X \times \mathrm{List}\;\mathbb{N} \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$
such that for every $x \in X$, $x \in A$ holds iff
$\exists \alpha : \mathbb{N} \to \mathbb{N},\; \forall \beta : \mathbb{N} \to \mathbb{N},\;
\exists m : \mathbb{N},\; R(x, \alpha \upharpoonright m, \beta \upharpoonright m) =
\mathrm{true}$. -/
def IsLightfaceSigma12 (A : Set X) : Prop :=
  ∃ R : X × List ℕ × List ℕ → Bool, Computable R ∧
    ∀ x : X, x ∈ A ↔
      ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is lightface $\Pi^1_2$ when its
complement $A^c$ is lightface $\Sigma^1_2$. -/
def IsLightfacePi12 (A : Set X) : Prop :=
  IsLightfaceSigma12 Aᶜ

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is lightface $\Delta^1_2$ when it is
both lightface $\Sigma^1_2$ and lightface $\Pi^1_2$. -/
def IsLightfaceDelta12 (A : Set X) : Prop :=
  IsLightfaceSigma12 A ∧ IsLightfacePi12 A

/-- Equivalence characterization of `IsLightfaceSigma12` via its $\exists\forall\exists$ normal
form. -/
theorem isLightfaceSigma12_iff {A : Set X} :
    IsLightfaceSigma12 A ↔
      ∃ R : X × List ℕ × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔
          ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
            R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true :=
  Iff.rfl

/-- Definitional unfolding of `IsLightfaceSigma12`. -/
theorem isLightfaceSigma12_def (A : Set X) :
    IsLightfaceSigma12 A =
      (∃ R : X × List ℕ × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔
          ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
            R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true) :=
  propext isLightfaceSigma12_iff

/-- Characterization of lightface $\Pi^1_2$ subsets via complementation into lightface
$\Sigma^1_2$. -/
theorem isLightfacePi12_iff {A : Set X} :
    IsLightfacePi12 A ↔ IsLightfaceSigma12 Aᶜ :=
  Iff.rfl

/-- Definitional unfolding of `IsLightfacePi12`. -/
theorem isLightfacePi12_def (A : Set X) :
    IsLightfacePi12 A = IsLightfaceSigma12 Aᶜ :=
  propext isLightfacePi12_iff

/-- Characterization of lightface $\Delta^1_2$ subsets as $\Sigma^1_2 \cap \Pi^1_2$. -/
theorem isLightfaceDelta12_iff {A : Set X} :
    IsLightfaceDelta12 A ↔ IsLightfaceSigma12 A ∧ IsLightfacePi12 A :=
  Iff.rfl

/-- Definitional unfolding of `IsLightfaceDelta12`. -/
theorem isLightfaceDelta12_def (A : Set X) :
    IsLightfaceDelta12 A = (IsLightfaceSigma12 A ∧ IsLightfacePi12 A) :=
  propext isLightfaceDelta12_iff

/-- A complement $A^c$ is lightface $\Sigma^1_2$ if and only if $A$ is lightface $\Pi^1_2$. -/
@[simp, grind =]
theorem isLightfaceSigma12_compl_iff {A : Set X} :
    IsLightfaceSigma12 Aᶜ ↔ IsLightfacePi12 A :=
  Iff.rfl

/-- A complement $A^c$ is lightface $\Pi^1_2$ if and only if $A$ is lightface $\Sigma^1_2$. -/
@[simp, grind =]
theorem isLightfacePi12_compl_iff {A : Set X} :
    IsLightfacePi12 Aᶜ ↔ IsLightfaceSigma12 A := by
  rw [isLightfacePi12_iff, compl_compl]

/-- The lightface ambiguous pointclass $\Delta^1_2$ is closed under complementation. -/
@[simp, grind =]
theorem isLightfaceDelta12_compl_iff {A : Set X} :
    IsLightfaceDelta12 Aᶜ ↔ IsLightfaceDelta12 A := by
  rw [isLightfaceDelta12_iff, isLightfaceDelta12_iff, isLightfaceSigma12_compl_iff,
    isLightfacePi12_compl_iff, and_comm]

/-- Dual $\forall\exists\forall$ normal form for lightface $\Pi^1_2$ subsets of a primitive-codable
space $X$: $A \subseteq X$ is lightface $\Pi^1_2$ if and only if there exists a computable Boolean
relation $R : X \times \mathrm{List}\;\mathbb{N} \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$
such that $x \in A \iff \forall \alpha : \mathbb{N} \to \mathbb{N},\;
\exists \beta : \mathbb{N} \to \mathbb{N},\; \forall m : \mathbb{N},\;
R(x, \alpha \upharpoonright m, \beta \upharpoonright m) = \mathrm{true}$. -/
theorem isLightfacePi12_iff_forall_exists_computable {A : Set X} :
    IsLightfacePi12 A ↔
      ∃ R : X × List ℕ × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔
          ∀ α : ℕ → ℕ, ∃ β : ℕ → ℕ, ∀ m : ℕ,
            R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true := by
  constructor
  · rintro ⟨R, hR, hA⟩
    refine ⟨fun p ↦ !(R p), Primrec.not.to_comp.comp hR, fun x ↦ ?_⟩
    have hx := (hA x).not
    simp only [Set.mem_compl_iff, Classical.not_not, not_exists, not_forall,
      Bool.not_eq_true] at hx
    simpa only [Bool.not_eq_true'] using hx
  · rintro ⟨R, hR, hA⟩
    refine ⟨fun p ↦ !(R p), Primrec.not.to_comp.comp hR, fun x ↦ ?_⟩
    rw [Set.mem_compl_iff, hA x]
    simp only [not_forall, not_exists, Bool.not_eq_true, Bool.not_eq_true']

end NormalForm

/-! ### 2. Hierarchy Inclusions, Preimages, Reducibility, and Boolean Closure -/

section Closure

variable {X Y : Type*} [Primcodable X] [Primcodable Y]

/-- Every lightface $\Pi^1_1$ subset of a primitive-codable space $X$ is lightface $\Sigma^1_2$. -/
theorem IsLightfacePi11.isLightfaceSigma12 {A : Set X} (hA : IsLightfacePi11 A) :
    IsLightfaceSigma12 A := by
  rcases hA with ⟨R, hR, hRA⟩
  refine ⟨fun p : X × List ℕ × List ℕ ↦ R (p.1, p.2.2),
    hR.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)), fun x ↦ ?_⟩
  rw [hRA x]
  exact ⟨fun h ↦ ⟨fun _ ↦ 0, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Every lightface $\Sigma^1_1$ subset of a primitive-codable space $X$ is lightface $\Pi^1_2$. -/
theorem IsLightfaceSigma11.isLightfacePi12 {A : Set X} (hA : IsLightfaceSigma11 A) :
    IsLightfacePi12 A :=
  IsLightfacePi11.isLightfaceSigma12 (isLightfaceSigma11_iff.mp hA)

/-- Every lightface $\Sigma^1_1$ subset of a primitive-codable space $X$ is lightface $\Sigma^1_2$,
absorbing the universal number quantifier into the first coordinate of the universal Baire
sequence. -/
theorem IsLightfaceSigma11.isLightfaceSigma12 {A : Set X} (hA : IsLightfaceSigma11 A) :
    IsLightfaceSigma12 A := by
  obtain ⟨R, hR, hRA⟩ := isLightfaceSigma11_iff_exists_computable.mp hA
  let P : X × List ℕ × List ℕ → Prop := fun p ↦
    ∃ k ≤ p.2.1.length, p.2.2.head? = some k ∧ k < p.2.1.length ∧ R (p.1, p.2.1.take k) = true
  have hhead : ComputablePred (fun q : (X × List ℕ × List ℕ) × ℕ ↦
      q.1.2.2.head? = some q.2) :=
    (Primrec.eq.comp
      (Primrec.list_head?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp Primrec.snd)).computablePred
  have hlt : ComputablePred (fun q : (X × List ℕ × List ℕ) × ℕ ↦ q.2 < q.1.2.1.length) :=
    (Primrec.nat_lt.comp Primrec.snd
      (Primrec.list_length.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).computablePred
  have heval : ComputablePred (fun q : (X × List ℕ × List ℕ) × ℕ ↦
      R (q.1.1, q.1.2.1.take q.2) = true) :=
    computablePred_eq_true (hR.comp ((Computable.fst.comp Computable.fst).pair
      (Primrec.list_take.to_comp.comp Computable.snd
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))))
  have hP : ComputablePred P :=
    computablePred_exists_le
      (p := fun (p : X × List ℕ × List ℕ) (k : ℕ) ↦
        p.2.2.head? = some k ∧ k < p.2.1.length ∧ R (p.1, p.2.1.take k) = true)
      (hhead.and (hlt.and heval))
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
  obtain ⟨R', hR', hR'_eq⟩ := ComputablePred.computable_iff.mp hP
  refine ⟨R', hR', fun x ↦ ?_⟩
  rw [hRA x]
  refine exists_congr fun α ↦ ⟨?_, ?_⟩
  · intro hα β
    refine ⟨β 0 + 1, ?_⟩
    rw [← congrFun hR'_eq (x, _, _)]
    refine ⟨β 0, by simp, ?_, by simp, ?_⟩
    · simp only [List.ofFn_succ, Fin.val_zero, List.head?_cons]
    · rw [take_ofFn_nat α (Nat.le_succ _)]
      exact hα (β 0)
  · intro hα k
    obtain ⟨m, hm⟩ := hα (fun _ ↦ k)
    rw [← congrFun hR'_eq (x, _, _)] at hm
    obtain ⟨k', -, hhd, hltm, htrue⟩ := hm
    cases m with
    | zero => simp at hhd
    | succ m =>
      simp only [List.ofFn_succ, List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hkm : k ≤ m + 1 := by
        simpa using hltm.le
      simpa only [take_ofFn_nat α hkm] using htrue

/-- Every lightface $\Pi^1_1$ subset of a primitive-codable space $X$ is lightface $\Pi^1_2$. -/
theorem IsLightfacePi11.isLightfacePi12 {A : Set X} (hA : IsLightfacePi11 A) :
    IsLightfacePi12 A :=
  IsLightfaceSigma11.isLightfaceSigma12 (isLightfaceSigma11_compl_iff.mpr hA)

/-- Every lightface $\Pi^1_1$ subset of a primitive-codable space $X$ is lightface $\Delta^1_2$. -/
theorem IsLightfacePi11.isLightfaceDelta12 {A : Set X} (hA : IsLightfacePi11 A) :
    IsLightfaceDelta12 A :=
  ⟨IsLightfacePi11.isLightfaceSigma12 hA,
    IsLightfacePi11.isLightfacePi12 hA⟩

/-- Every lightface $\Sigma^1_1$ subset of a primitive-codable space $X$ is lightface
$\Delta^1_2$. -/
theorem IsLightfaceSigma11.isLightfaceDelta12 {A : Set X} (hA : IsLightfaceSigma11 A) :
    IsLightfaceDelta12 A :=
  ⟨IsLightfaceSigma11.isLightfaceSigma12 hA,
    IsLightfaceSigma11.isLightfacePi12 hA⟩

/-- Every lightface $\Delta^1_1$ subset of a primitive-codable space $X$ is lightface
$\Delta^1_2$. -/
theorem IsLightfaceDelta11.isLightfaceDelta12 {A : Set X} (hA : IsLightfaceDelta11 A) :
    IsLightfaceDelta12 A :=
  IsLightfacePi11.isLightfaceDelta12 hA.1

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Delta^1_2$. -/
theorem IsLightfaceDelta12.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfaceDelta12 A :=
  IsLightfacePi11.isLightfaceDelta12 (IsLightfacePi11.of_computablePred hA)

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Sigma^1_2$. -/
theorem IsLightfaceSigma12.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfaceSigma12 A :=
  (IsLightfaceDelta12.of_computablePred hA).1

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Pi^1_2$. -/
theorem IsLightfacePi12.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfacePi12 A :=
  (IsLightfaceDelta12.of_computablePred hA).2

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Delta^1_2$. -/
theorem isLightfaceDelta12_empty : IsLightfaceDelta12 (∅ : Set X) :=
  IsLightfacePi11.isLightfaceDelta12 isLightfacePi11_empty

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Sigma^1_2$. -/
theorem isLightfaceSigma12_empty : IsLightfaceSigma12 (∅ : Set X) :=
  isLightfaceDelta12_empty.1

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Pi^1_2$. -/
theorem isLightfacePi12_empty : IsLightfacePi12 (∅ : Set X) :=
  isLightfaceDelta12_empty.2

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Delta^1_2$. -/
theorem isLightfaceDelta12_univ : IsLightfaceDelta12 (Set.univ : Set X) :=
  IsLightfacePi11.isLightfaceDelta12 isLightfacePi11_univ

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Sigma^1_2$. -/
theorem isLightfaceSigma12_univ : IsLightfaceSigma12 (Set.univ : Set X) :=
  isLightfaceDelta12_univ.1

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Pi^1_2$. -/
theorem isLightfacePi12_univ : IsLightfacePi12 (Set.univ : Set X) :=
  isLightfaceDelta12_univ.2

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Delta^1_2$. -/
theorem isLightfaceDelta12_singleton (x₀ : X) : IsLightfaceDelta12 ({x₀} : Set X) :=
  IsLightfacePi11.isLightfaceDelta12 (isLightfacePi11_singleton x₀)

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Sigma^1_2$. -/
theorem isLightfaceSigma12_singleton (x₀ : X) : IsLightfaceSigma12 ({x₀} : Set X) :=
  (isLightfaceDelta12_singleton x₀).1

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Pi^1_2$. -/
theorem isLightfacePi12_singleton (x₀ : X) : IsLightfacePi12 ({x₀} : Set X) :=
  (isLightfaceDelta12_singleton x₀).2

/-- Lightface $\Sigma^1_2$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfaceSigma12.preimage_of_computable {A : Set Y} (hA : IsLightfaceSigma12 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfaceSigma12 (f ⁻¹' A) := by
  rcases hA with ⟨R, hR, hRA⟩
  exact ⟨fun p : X × List ℕ × List ℕ ↦ R (f p.1, p.2),
    hR.comp ((hf.comp Computable.fst).pair Computable.snd), fun x ↦ hRA (f x)⟩

/-- Lightface $\Pi^1_2$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfacePi12.preimage_of_computable {A : Set Y} (hA : IsLightfacePi12 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfacePi12 (f ⁻¹' A) := by
  rw [isLightfacePi12_iff, ← Set.preimage_compl]
  exact IsLightfaceSigma12.preimage_of_computable hA hf

/-- Lightface $\Delta^1_2$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfaceDelta12.preimage_of_computable {A : Set Y} (hA : IsLightfaceDelta12 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfaceDelta12 (f ⁻¹' A) :=
  ⟨hA.1.preimage_of_computable hf, hA.2.preimage_of_computable hf⟩

/-- Lightface $\Sigma^1_2$ sets are downward closed under many-one reducibility. -/
theorem IsLightfaceSigma12.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceSigma12 A) :
    IsLightfaceSigma12 B := by
  rcases hred with ⟨f, hf, hiff⟩
  exact (Set.ext hiff : B = f ⁻¹' A) ▸ hA.preimage_of_computable hf

/-- Lightface $\Pi^1_2$ sets are downward closed under many-one reducibility. -/
theorem IsLightfacePi12.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfacePi12 A) :
    IsLightfacePi12 B := by
  rcases hred with ⟨f, hf, hiff⟩
  exact (Set.ext hiff : B = f ⁻¹' A) ▸ hA.preimage_of_computable hf

/-- Lightface $\Delta^1_2$ sets are downward closed under many-one reducibility. -/
theorem IsLightfaceDelta12.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceDelta12 A) :
    IsLightfaceDelta12 B :=
  ⟨hA.1.of_manyOneReducible hred, hA.2.of_manyOneReducible hred⟩

/-- Lightface $\Sigma^1_2$ sets are downward closed under one-one reducibility. -/
theorem IsLightfaceSigma12.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceSigma12 A) :
    IsLightfaceSigma12 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Pi^1_2$ sets are downward closed under one-one reducibility. -/
theorem IsLightfacePi12.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfacePi12 A) :
    IsLightfacePi12 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Delta^1_2$ sets are downward closed under one-one reducibility. -/
theorem IsLightfaceDelta12.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceDelta12 A) :
    IsLightfaceDelta12 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Sigma^1_2$ relations on $X \times \mathbb{N}$ are closed under existential
natural-number quantification, absorbing $\exists k : \mathbb{N}$ into the head of the existential
Baire sequence. -/
theorem IsLightfaceSigma12.exists_nat {P : Set (X × ℕ)} (hP : IsLightfaceSigma12 P) :
    IsLightfaceSigma12 {x : X | ∃ k : ℕ, (x, k) ∈ P} := by
  rcases hP with ⟨R, hR, hP_iff⟩
  let R' : X × List ℕ × List ℕ → Bool :=
    fun p ↦ Option.casesOn p.2.1.head? false (fun k ↦ R ((p.1, k), p.2.1.tail, p.2.2.tail))
  have hR' : Computable R' :=
    Computable.option_casesOn
      (Primrec.list_head?.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.const false)
      (hR.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        ((Primrec.list_tail.to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
          (Primrec.list_tail.to_comp.comp
            (Computable.snd.comp (Computable.snd.comp Computable.fst)))))).to₂
  refine ⟨R', hR', fun x ↦ ?_⟩
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨k, hxk⟩
    obtain ⟨α₀, hα₀⟩ := (hP_iff (x, k)).mp hxk
    let α : ℕ → ℕ := fun n ↦ Nat.casesOn n k α₀
    have hα0 : α 0 = k := rfl
    have hαs (j : ℕ) : α (j + 1) = α₀ j := rfl
    refine ⟨α, fun β ↦ ?_⟩
    obtain ⟨m, hm⟩ := hα₀ (fun j ↦ β (j + 1))
    refine ⟨m + 1, ?_⟩
    simpa only [R', List.ofFn_succ, Fin.val_zero, Fin.val_succ, hα0, hαs, List.head?_cons,
      List.tail_cons] using hm
  · rintro ⟨α, hα⟩
    refine ⟨α 0, (hP_iff (x, α 0)).mpr ⟨fun j ↦ α (j + 1), fun β ↦ ?_⟩⟩
    let β' : ℕ → ℕ := fun n ↦ Nat.casesOn n 0 β
    have hβs (j : ℕ) : β' (j + 1) = β j := rfl
    obtain ⟨m, hm⟩ := hα β'
    cases m with
    | zero =>
      simp only [R', List.ofFn_zero, List.head?_nil] at hm
      exact False.elim (Bool.false_ne_true hm)
    | succ m =>
      simp only [R', List.ofFn_succ, Fin.val_zero, Fin.val_succ, hβs, List.head?_cons,
        List.tail_cons] at hm
      exact ⟨m, hm⟩

/-- Lightface $\Pi^1_2$ relations on $X \times \mathbb{N}$ are closed under universal
natural-number quantification. -/
theorem IsLightfacePi12.forall_nat {P : Set (X × ℕ)} (hP : IsLightfacePi12 P) :
    IsLightfacePi12 {x : X | ∀ k : ℕ, (x, k) ∈ P} := by
  rw [isLightfacePi12_iff]
  have hEq : {x : X | ∀ k : ℕ, (x, k) ∈ P}ᶜ = {x : X | ∃ k : ℕ, (x, k) ∈ Pᶜ} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred, not_forall]
  exact hEq ▸ IsLightfaceSigma12.exists_nat hP

/-- Lightface $\Sigma^1_2$ subsets of a primitive-codable space $X$ are closed under binary
union, obtained by existential natural-number quantification over a two-branch selector. -/
theorem IsLightfaceSigma12.union {A B : Set X} (hA : IsLightfaceSigma12 A)
    (hB : IsLightfaceSigma12 B) :
    IsLightfaceSigma12 (A ∪ B) := by
  rcases hA with ⟨RA, hRA, hA_iff⟩
  rcases hB with ⟨RB, hRB, hB_iff⟩
  let P : Set (X × ℕ) := {q | if q.2 = 0 then q.1 ∈ A else q.1 ∈ B}
  have hP : IsLightfaceSigma12 P := by
    refine ⟨fun q ↦ cond (q.1.2 == 0) (RA (q.1.1, q.2)) (RB (q.1.1, q.2)),
      Computable.cond
        (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 0))
        (hRA.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (hRB.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)), ?_⟩
    rintro ⟨x, k⟩
    cases k with
    | zero => simpa [P] using hA_iff x
    | succ k => simpa [P] using hB_iff x
  have hEq : A ∪ B = {x : X | ∃ k : ℕ, (x, k) ∈ P} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred, P]
    exact ⟨fun h ↦ h.elim (fun hxA ↦ ⟨0, by simpa using hxA⟩)
      (fun hxB ↦ ⟨1, by simpa using hxB⟩),
      fun ⟨k, hk⟩ ↦ by by_cases hk0 : k = 0 <;> simp_all⟩
  exact hEq ▸ hP.exists_nat

/-- Lightface $\Sigma^1_2$ subsets of a primitive-codable space $X$ are closed under binary
intersection, combining the two existential Baire witnesses pointwise via Cantor pairing
`Nat.pair`. -/
theorem IsLightfaceSigma12.inter {A B : Set X} (hA : IsLightfaceSigma12 A)
    (hB : IsLightfaceSigma12 B) :
    IsLightfaceSigma12 (A ∩ B) := by
  rcases hA with ⟨RA, hRA, hA_iff⟩
  rcases hB with ⟨RB, hRB, hB_iff⟩
  let proj₁ : List ℕ → List ℕ := fun u ↦ u.map (fun n ↦ (Nat.unpair n).1)
  let proj₂ : List ℕ → List ℕ := fun u ↦ u.map (fun n ↦ (Nat.unpair n).2)
  have hproj₁ : Primrec proj₁ :=
    Primrec.list_map Primrec.id (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hproj₂ : Primrec proj₂ :=
    Primrec.list_map Primrec.id (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hstep₁ : ComputablePred (fun q : (X × List ℕ × List ℕ) × ℕ ↦
      RA (q.1.1, (proj₁ q.1.2.1).take q.2, q.1.2.2.take q.2) = true) :=
    computablePred_eq_true (hRA.comp ((Computable.fst.comp Computable.fst).pair
      ((Primrec.list_take.to_comp.comp Computable.snd
          (hproj₁.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))).pair
        (Primrec.list_take.to_comp.comp Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
  have hstep₂ : ComputablePred (fun q : (X × List ℕ × List ℕ) × ℕ ↦
      RB (q.1.1, (proj₂ q.1.2.1).take q.2, q.1.2.2.take q.2) = true) :=
    computablePred_eq_true (hRB.comp ((Computable.fst.comp Computable.fst).pair
      ((Primrec.list_take.to_comp.comp Computable.snd
          (hproj₂.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))).pair
        (Primrec.list_take.to_comp.comp Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
  have hcomp : ComputablePred (fun p : X × List ℕ × List ℕ ↦
      (∃ m₁ ≤ p.2.1.length, RA (p.1, (proj₁ p.2.1).take m₁, p.2.2.take m₁) = true) ∧
      (∃ m₂ ≤ p.2.1.length, RB (p.1, (proj₂ p.2.1).take m₂, p.2.2.take m₂) = true)) :=
    (computablePred_exists_le
      (p := fun (p : X × List ℕ × List ℕ) (m₁ : ℕ) ↦
        RA (p.1, (proj₁ p.2.1).take m₁, p.2.2.take m₁) = true)
      hstep₁ (Computable.list_length.comp (Computable.fst.comp Computable.snd))).and
    (computablePred_exists_le
      (p := fun (p : X × List ℕ × List ℕ) (m₂ : ℕ) ↦
        RB (p.1, (proj₂ p.2.1).take m₂, p.2.2.take m₂) = true)
      hstep₂ (Computable.list_length.comp (Computable.fst.comp Computable.snd)))
  obtain ⟨R, hR, hR_eq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨R, hR, fun x ↦ ?_⟩
  have hR_iff (u v : List ℕ) : R (x, u, v) = true ↔
      (∃ m₁ ≤ u.length, RA (x, (proj₁ u).take m₁, v.take m₁) = true) ∧
      (∃ m₂ ≤ u.length, RB (x, (proj₂ u).take m₂, v.take m₂) = true) :=
    Iff.of_eq (congrFun hR_eq (x, u, v)).symm
  rw [Set.mem_inter_iff, hA_iff x, hB_iff x]
  constructor
  · rintro ⟨⟨α₁, hα₁⟩, ⟨α₂, hα₂⟩⟩
    refine ⟨fun i ↦ Nat.pair (α₁ i) (α₂ i), fun β ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := hα₁ β
    obtain ⟨m₂, hm₂⟩ := hα₂ β
    refine ⟨max m₁ m₂, (hR_iff _ _).mpr ⟨⟨m₁, ?_, ?_⟩, ⟨m₂, ?_, ?_⟩⟩⟩
    · simp only [List.length_ofFn, le_max_left]
    · dsimp only [proj₁]
      rw [map_ofFn_nat (fun n ↦ (Nat.unpair n).1) (fun k ↦ Nat.pair (α₁ k) (α₂ k))]
      simp only [Nat.unpair_pair]
      rw [take_ofFn_nat α₁ (le_max_left m₁ m₂), take_ofFn_nat β (le_max_left m₁ m₂)]
      exact hm₁
    · simp only [List.length_ofFn, le_max_right]
    · dsimp only [proj₂]
      rw [map_ofFn_nat (fun n ↦ (Nat.unpair n).2) (fun k ↦ Nat.pair (α₁ k) (α₂ k))]
      simp only [Nat.unpair_pair]
      rw [take_ofFn_nat α₂ (le_max_right m₁ m₂), take_ofFn_nat β (le_max_right m₁ m₂)]
      exact hm₂
  · rintro ⟨α, hα⟩
    refine ⟨⟨fun i ↦ (Nat.unpair (α i)).1, fun β ↦ ?_⟩,
      ⟨fun i ↦ (Nat.unpair (α i)).2, fun β ↦ ?_⟩⟩
    · obtain ⟨m, hm⟩ := hα β
      obtain ⟨⟨m₁, hm₁, htrue⟩, -⟩ := (hR_iff _ _).mp hm
      have hm₁' : m₁ ≤ m := by simpa using hm₁
      dsimp only [proj₁] at htrue
      rw [map_ofFn_nat, take_ofFn_nat (fun k ↦ (Nat.unpair (α k)).1) hm₁',
        take_ofFn_nat β hm₁'] at htrue
      exact ⟨m₁, htrue⟩
    · obtain ⟨m, hm⟩ := hα β
      obtain ⟨-, ⟨m₂, hm₂, htrue⟩⟩ := (hR_iff _ _).mp hm
      have hm₂' : m₂ ≤ m := by simpa using hm₂
      dsimp only [proj₂] at htrue
      rw [map_ofFn_nat, take_ofFn_nat (fun k ↦ (Nat.unpair (α k)).2) hm₂',
        take_ofFn_nat β hm₂'] at htrue
      exact ⟨m₂, htrue⟩

/-- Lightface $\Pi^1_2$ subsets of a primitive-codable space $X$ are closed under binary union. -/
theorem IsLightfacePi12.union {A B : Set X} (hA : IsLightfacePi12 A) (hB : IsLightfacePi12 B) :
    IsLightfacePi12 (A ∪ B) := by
  rw [isLightfacePi12_iff, Set.compl_union]
  exact IsLightfaceSigma12.inter hA hB

/-- Lightface $\Pi^1_2$ subsets of a primitive-codable space $X$ are closed under binary
intersection. -/
theorem IsLightfacePi12.inter {A B : Set X} (hA : IsLightfacePi12 A) (hB : IsLightfacePi12 B) :
    IsLightfacePi12 (A ∩ B) := by
  rw [isLightfacePi12_iff, Set.compl_inter]
  exact IsLightfaceSigma12.union hA hB

/-- Lightface $\Delta^1_2$ subsets of a primitive-codable space $X$ are closed under
complementation. -/
theorem IsLightfaceDelta12.compl {A : Set X} (hA : IsLightfaceDelta12 A) :
    IsLightfaceDelta12 Aᶜ :=
  isLightfaceDelta12_compl_iff.mpr hA

/-- Lightface $\Delta^1_2$ subsets of a primitive-codable space $X$ are closed under binary
union. -/
theorem IsLightfaceDelta12.union {A B : Set X} (hA : IsLightfaceDelta12 A)
    (hB : IsLightfaceDelta12 B) :
    IsLightfaceDelta12 (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.2.union hB.2⟩

/-- Lightface $\Delta^1_2$ subsets of a primitive-codable space $X$ are closed under binary
intersection. -/
theorem IsLightfaceDelta12.inter {A B : Set X} (hA : IsLightfaceDelta12 A)
    (hB : IsLightfaceDelta12 B) :
    IsLightfaceDelta12 (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩

end Closure

/-! ### 3. Universal $\Pi^1_1$ and $\Sigma^1_2$ Sets, Diagonal Separation, and Hardness -/

section UniversalAndSeparation

/-- Canonical universal lightface $\Pi^1_1$ subset of $\mathbb{N} \times \mathbb{N}$ indexed by
partial recursive codes `Nat.Partrec.Code` via Kleene's step-bounded evaluation `evaln`. -/
def universalPi11 : Set (ℕ × ℕ) :=
  {p | ∀ α : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
    Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
      (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i))) =
        some (Encodable.encode true)}

/-- Membership characterization for `universalPi11`. -/
theorem mem_universalPi11_iff {p : ℕ × ℕ} :
    p ∈ universalPi11 ↔
      ∀ α : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
        Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
          (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i))) =
            some (Encodable.encode true) :=
  Iff.rfl

/-- Definitional unfolding of `universalPi11`. -/
theorem universalPi11_def :
    universalPi11 =
      {p : ℕ × ℕ | ∀ α : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
        Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
          (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i))) =
            some (Encodable.encode true)} :=
  Set.ext fun _ ↦ mem_universalPi11_iff

/-- The universal set `universalPi11` is itself lightface $\Pi^1_1$. -/
theorem isLightfacePi11_universalPi11 : IsLightfacePi11 universalPi11 := by
  have hcode : Primrec (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      Denumerable.ofNat Nat.Partrec.Code q.1.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hlen : Primrec (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have harg : Primrec (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      Encodable.encode (q.1.1.2, q.1.2.take q.2)) :=
    Primrec.encode.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  have hstep : ComputablePred (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      Nat.Partrec.Code.evaln q.1.2.length (Denumerable.ofNat Nat.Partrec.Code q.1.1.1)
        (Encodable.encode (q.1.1.2, q.1.2.take q.2)) = some (Encodable.encode true)) :=
    (Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp ((hlen.pair hcode).pair harg))
      (Primrec.const (some (Encodable.encode true)))).computablePred
  have hcomp : ComputablePred (fun z : (ℕ × ℕ) × List ℕ ↦
      ∃ m ≤ z.2.length,
        Nat.Partrec.Code.evaln z.2.length (Denumerable.ofNat Nat.Partrec.Code z.1.1)
          (Encodable.encode (z.1.2, z.2.take m)) = some (Encodable.encode true)) :=
    computablePred_exists_le
      (p := fun (z : (ℕ × ℕ) × List ℕ) (m : ℕ) ↦
        Nat.Partrec.Code.evaln z.2.length (Denumerable.ofNat Nat.Partrec.Code z.1.1)
          (Encodable.encode (z.1.2, z.2.take m)) = some (Encodable.encode true))
      hstep (Computable.list_length.comp Computable.snd)
  obtain ⟨R, hR, hR_eq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨R, hR, fun p ↦ ?_⟩
  rw [mem_universalPi11_iff]
  refine forall_congr' fun α ↦ ⟨?_, ?_⟩
  · rintro ⟨m, k, hmk⟩
    refine ⟨max m k, ?_⟩
    rw [← congrFun hR_eq (p, _)]
    refine ⟨m, by simp only [List.length_ofFn, le_max_left], ?_⟩
    simp only [List.length_ofFn, take_ofFn_nat α (le_max_left m k)]
    exact Nat.Partrec.Code.evaln_mono (le_max_right m k) hmk
  · rintro ⟨L, hL⟩
    rw [← congrFun hR_eq (p, _)] at hL
    obtain ⟨m, hmL, hmk⟩ := hL
    have hmL' : m ≤ L := by simpa using hmL
    simp only [List.length_ofFn, take_ofFn_nat α hmL'] at hmk
    exact ⟨m, L, hmk⟩

/-- Universality of `universalPi11`: every lightface $\Pi^1_1$ subset $A \subseteq \mathbb{N}$
occurs as a vertical section of `universalPi11`. -/
theorem exists_index_universalPi11 {A : Set ℕ} (hA : IsLightfacePi11 A) :
    ∃ e : ℕ, ∀ n : ℕ, n ∈ A ↔ (e, n) ∈ universalPi11 := by
  rcases hA with ⟨R, hR, hRA⟩
  obtain ⟨c, hc⟩ := exists_code_evaln_iff hR
  refine ⟨Encodable.encode c, fun n ↦ ?_⟩
  rw [hRA n, mem_universalPi11_iff, Denumerable.ofNat_encode]
  refine forall_congr' fun α ↦ exists_congr fun m ↦ ?_
  exact hc (n, List.ofFn (fun i : Fin m ↦ α i))

/-- Diagonal separation of level 1: there exists a lightface $\Pi^1_1$ subset of $\mathbb{N}$ that
is not lightface $\Sigma^1_1$. -/
theorem exists_isLightfacePi11_not_isLightfaceSigma11 :
    ∃ A : Set ℕ, IsLightfacePi11 A ∧ ¬ IsLightfaceSigma11 A := by
  let D : Set ℕ := (fun n : ℕ ↦ (n, n)) ⁻¹' universalPi11
  have hD : IsLightfacePi11 D :=
    isLightfacePi11_universalPi11.preimage_of_computable (Computable.id.pair Computable.id)
  refine ⟨D, hD, fun hSigma ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_index_universalPi11 (isLightfaceSigma11_iff.mp hSigma)
  have hdiag := he e
  simp only [Set.mem_compl_iff, D, Set.mem_preimage] at hdiag
  exact iff_not_self hdiag.symm

/-- Diagonal separation of level 1 (dual form): there exists a lightface $\Sigma^1_1$ subset of
$\mathbb{N}$ that is not lightface $\Pi^1_1$. -/
theorem exists_isLightfaceSigma11_not_isLightfacePi11 :
    ∃ A : Set ℕ, IsLightfaceSigma11 A ∧ ¬ IsLightfacePi11 A := by
  obtain ⟨A, hPi, hNotSigma⟩ := exists_isLightfacePi11_not_isLightfaceSigma11
  exact ⟨Aᶜ, isLightfaceSigma11_compl_iff.mpr hPi,
    fun h ↦ hNotSigma (isLightfacePi11_compl_iff.mp h)⟩

/-- No $\Sigma^1_1$-hard subset of a primitive-codable space can be lightface $\Pi^1_1$. -/
theorem not_isLightfacePi11_of_sigma11_hard {X : Type*} [Primcodable X] {B : Set X}
    (hB : ∀ A : Set ℕ, IsLightfaceSigma11 A → ManyOneReducible (· ∈ A) (· ∈ B)) :
    ¬ IsLightfacePi11 B := by
  intro hPi
  obtain ⟨A, hSigma, hNotPi⟩ := exists_isLightfaceSigma11_not_isLightfacePi11
  exact hNotPi (hPi.of_manyOneReducible (hB A hSigma))

/-- No $\Pi^1_1$-hard subset of a primitive-codable space can be lightface $\Sigma^1_1$. -/
theorem not_isLightfaceSigma11_of_pi11_hard {X : Type*} [Primcodable X] {B : Set X}
    (hB : ∀ A : Set ℕ, IsLightfacePi11 A → ManyOneReducible (· ∈ A) (· ∈ B)) :
    ¬ IsLightfaceSigma11 B := by
  intro hSigma
  obtain ⟨A, hPi, hNotSigma⟩ := exists_isLightfacePi11_not_isLightfaceSigma11
  exact hNotSigma (hSigma.of_manyOneReducible (hB A hPi))

/-- Canonical universal lightface $\Sigma^1_2$ subset of $\mathbb{N} \times \mathbb{N}$ indexed by
partial recursive codes `Nat.Partrec.Code` via Kleene's step-bounded evaluation `evaln`. -/
def universalSigma12 : Set (ℕ × ℕ) :=
  {p | ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
    Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
      (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i),
        List.ofFn (fun i : Fin m ↦ β i))) = some (Encodable.encode true)}

/-- Membership characterization for `universalSigma12`. -/
theorem mem_universalSigma12_iff {p : ℕ × ℕ} :
    p ∈ universalSigma12 ↔
      ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
        Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
          (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i),
            List.ofFn (fun i : Fin m ↦ β i))) = some (Encodable.encode true) :=
  Iff.rfl

/-- Definitional unfolding of `universalSigma12`. -/
theorem universalSigma12_def :
    universalSigma12 =
      {p : ℕ × ℕ | ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ, ∃ k : ℕ,
        Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code p.1)
          (Encodable.encode (p.2, List.ofFn (fun i : Fin m ↦ α i),
            List.ofFn (fun i : Fin m ↦ β i))) = some (Encodable.encode true)} :=
  Set.ext fun _ ↦ mem_universalSigma12_iff

/-- The universal set `universalSigma12` is itself lightface $\Sigma^1_2$. -/
theorem isLightfaceSigma12_universalSigma12 : IsLightfaceSigma12 universalSigma12 := by
  have hcode : Primrec (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ ↦
      Denumerable.ofNat Nat.Partrec.Code q.1.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hlen : Primrec (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ ↦ q.1.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have harg : Primrec (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ ↦
      Encodable.encode (q.1.1.2, q.1.2.1.take q.2, q.1.2.2.take q.2)) :=
    Primrec.encode.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.list_take.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  have hstep : ComputablePred (fun q : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ ↦
      Nat.Partrec.Code.evaln q.1.2.1.length (Denumerable.ofNat Nat.Partrec.Code q.1.1.1)
        (Encodable.encode (q.1.1.2, q.1.2.1.take q.2, q.1.2.2.take q.2)) =
          some (Encodable.encode true)) :=
    (Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp ((hlen.pair hcode).pair harg))
      (Primrec.const (some (Encodable.encode true)))).computablePred
  have hcomp : ComputablePred (fun z : (ℕ × ℕ) × List ℕ × List ℕ ↦
      ∃ m ≤ z.2.1.length,
        Nat.Partrec.Code.evaln z.2.1.length (Denumerable.ofNat Nat.Partrec.Code z.1.1)
          (Encodable.encode (z.1.2, z.2.1.take m, z.2.2.take m)) =
            some (Encodable.encode true)) :=
    computablePred_exists_le
      (p := fun (z : (ℕ × ℕ) × List ℕ × List ℕ) (m : ℕ) ↦
        Nat.Partrec.Code.evaln z.2.1.length (Denumerable.ofNat Nat.Partrec.Code z.1.1)
          (Encodable.encode (z.1.2, z.2.1.take m, z.2.2.take m)) =
            some (Encodable.encode true))
      hstep (Computable.list_length.comp (Computable.fst.comp Computable.snd))
  obtain ⟨R, hR, hR_eq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨R, hR, fun p ↦ ?_⟩
  rw [mem_universalSigma12_iff]
  refine exists_congr fun α ↦ forall_congr' fun β ↦ ⟨?_, ?_⟩
  · rintro ⟨m, k, hmk⟩
    refine ⟨max m k, ?_⟩
    rw [← congrFun hR_eq (p, _)]
    refine ⟨m, by simp only [List.length_ofFn, le_max_left], ?_⟩
    simp only [List.length_ofFn, take_ofFn_nat α (le_max_left m k),
      take_ofFn_nat β (le_max_left m k)]
    exact Nat.Partrec.Code.evaln_mono (le_max_right m k) hmk
  · rintro ⟨L, hL⟩
    rw [← congrFun hR_eq (p, _)] at hL
    obtain ⟨m, hmL, hmk⟩ := hL
    have hmL' : m ≤ L := by simpa using hmL
    simp only [List.length_ofFn, take_ofFn_nat α hmL', take_ofFn_nat β hmL'] at hmk
    exact ⟨m, L, hmk⟩

/-- Universality of `universalSigma12`: every lightface $\Sigma^1_2$ subset $A \subseteq \mathbb{N}$
occurs as a vertical section of `universalSigma12`. -/
theorem exists_index_universalSigma12 {A : Set ℕ} (hA : IsLightfaceSigma12 A) :
    ∃ e : ℕ, ∀ n : ℕ, n ∈ A ↔ (e, n) ∈ universalSigma12 := by
  rcases hA with ⟨R, hR, hRA⟩
  obtain ⟨c, hc⟩ := exists_code_evaln_iff hR
  refine ⟨Encodable.encode c, fun n ↦ ?_⟩
  rw [hRA n, mem_universalSigma12_iff, Denumerable.ofNat_encode]
  refine exists_congr fun α ↦ forall_congr' fun β ↦ exists_congr fun m ↦ ?_
  exact hc (n, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i))

/-- Diagonal separation of level 2 ($\Sigma^1_2 \neq \Pi^1_2$): there exists a lightface
$\Sigma^1_2$ subset of $\mathbb{N}$ that is not lightface $\Pi^1_2$. -/
theorem exists_isLightfaceSigma12_not_isLightfacePi12 :
    ∃ A : Set ℕ, IsLightfaceSigma12 A ∧ ¬ IsLightfacePi12 A := by
  let D : Set ℕ := (fun n : ℕ ↦ (n, n)) ⁻¹' universalSigma12
  have hD : IsLightfaceSigma12 D :=
    isLightfaceSigma12_universalSigma12.preimage_of_computable (Computable.id.pair Computable.id)
  refine ⟨D, hD, fun hPi ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_index_universalSigma12 (isLightfacePi12_iff.mp hPi)
  have hdiag := he e
  simp only [Set.mem_compl_iff, D, Set.mem_preimage] at hdiag
  exact iff_not_self hdiag.symm

/-- Diagonal separation of level 2 (dual form): there exists a lightface $\Pi^1_2$ subset of
$\mathbb{N}$ that is not lightface $\Sigma^1_2$. -/
theorem exists_isLightfacePi12_not_isLightfaceSigma12 :
    ∃ A : Set ℕ, IsLightfacePi12 A ∧ ¬ IsLightfaceSigma12 A := by
  obtain ⟨A, hSigma, hNotPi⟩ := exists_isLightfaceSigma12_not_isLightfacePi12
  exact ⟨Aᶜ, isLightfacePi12_compl_iff.mpr hSigma,
    fun h ↦ hNotPi (isLightfaceSigma12_compl_iff.mp h)⟩

/-- No $\Sigma^1_2$-hard subset of a primitive-codable space can be lightface $\Pi^1_2$. -/
theorem not_isLightfacePi12_of_sigma12_hard {X : Type*} [Primcodable X] {B : Set X}
    (hB : ∀ A : Set ℕ, IsLightfaceSigma12 A → ManyOneReducible (· ∈ A) (· ∈ B)) :
    ¬ IsLightfacePi12 B := by
  intro hPi
  obtain ⟨A, hSigma, hNotPi⟩ := exists_isLightfaceSigma12_not_isLightfacePi12
  exact hNotPi (hPi.of_manyOneReducible (hB A hSigma))

/-- No $\Pi^1_2$-hard subset of a primitive-codable space can be lightface $\Sigma^1_2$. -/
theorem not_isLightfaceSigma12_of_pi12_hard {X : Type*} [Primcodable X] {B : Set X}
    (hB : ∀ A : Set ℕ, IsLightfacePi12 A → ManyOneReducible (· ∈ A) (· ∈ B)) :
    ¬ IsLightfaceSigma12 B := by
  intro hSigma
  obtain ⟨A, hPi, hNotSigma⟩ := exists_isLightfacePi12_not_isLightfaceSigma12
  exact hNotSigma (hSigma.of_manyOneReducible (hB A hPi))

/-- Strict inclusion
$\Pi^1_1(\mathbb{N}) \cup \Sigma^1_1(\mathbb{N}) \subsetneq \Delta^1_2(\mathbb{N})$:
the disjoint union of a $\Pi^1_1 \setminus \Sigma^1_1$ set and its complement lies in $\Delta^1_2$
yet is neither lightface $\Pi^1_1$ nor lightface $\Sigma^1_1$. -/
theorem exists_isLightfaceDelta12_not_isLightfacePi11_and_not_isLightfaceSigma11 :
    ∃ A : Set ℕ, IsLightfaceDelta12 A ∧ ¬ IsLightfacePi11 A ∧ ¬ IsLightfaceSigma11 A := by
  obtain ⟨B, hBPi, hBNotSigma⟩ := exists_isLightfacePi11_not_isLightfaceSigma11
  let A : Set ℕ := {n : ℕ | if n % 2 = 0 then n / 2 ∈ B else n / 2 ∈ Bᶜ}
  have heven : ComputablePred (fun n : ℕ ↦ n ∈ ({m : ℕ | m % 2 = 0} : Set ℕ)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hdiv : Computable (fun n : ℕ ↦ n / 2) :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  have hEq : A = ({n : ℕ | n % 2 = 0} ∩ ((fun n ↦ n / 2) ⁻¹' B)) ∪
      ({n : ℕ | n % 2 = 0}ᶜ ∩ ((fun n ↦ n / 2) ⁻¹' Bᶜ)) := by
    ext n
    by_cases hn : n % 2 = 0 <;> simp [A, hn]
  have hADelta : IsLightfaceDelta12 A := by
    rw [hEq]
    have hE := IsLightfaceDelta12.of_computablePred heven
    have hBDelta := IsLightfacePi11.isLightfaceDelta12 hBPi
    exact (hE.inter (hBDelta.preimage_of_computable hdiv)).union
      (hE.compl.inter (hBDelta.compl.preimage_of_computable hdiv))
  refine ⟨A, hADelta, fun hAPi ↦ ?_, fun hASigma ↦ ?_⟩
  · have hcomp : Computable (fun k : ℕ ↦ 2 * k + 1) :=
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
    have hpre : (fun k : ℕ ↦ 2 * k + 1) ⁻¹' A = Bᶜ := by
      ext k
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      simp [A, hdiv1]
    exact hBNotSigma (isLightfacePi11_compl_iff.mp (hpre ▸ hAPi.preimage_of_computable hcomp))
  · have hcomp : Computable (fun k : ℕ ↦ 2 * k) :=
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
    have hpre : (fun k : ℕ ↦ 2 * k) ⁻¹' A = B := by
      ext k
      simp [A]
    exact hBNotSigma (hpre ▸ hASigma.preimage_of_computable hcomp)

/-- For any primitive-codable space $X$, the pointclass of lightface $\Sigma^1_2$ subsets of $X$ is
countable. -/
theorem countable_setOf_isLightfaceSigma12 (X : Type*) [Primcodable X] :
    {A : Set X | IsLightfaceSigma12 A}.Countable := by
  let F : Nat.Partrec.Code → Set X := fun c ↦
    {x : X | ∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
      c.eval (Encodable.encode (x, List.ofFn (fun i : Fin m ↦ α i),
        List.ofFn (fun i : Fin m ↦ β i))) = Part.some (Encodable.encode true)}
  refine (Set.countable_range F).mono ?_
  rintro A ⟨R, hR, hRA⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, ?_⟩
  ext x
  simp only [F, Set.mem_ofPred, hRA x]
  refine exists_congr fun α ↦ forall_congr' fun β ↦ exists_congr fun m ↦ ?_
  have hceval := congrFun hc
    (Encodable.encode (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)))
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val,
    Part.map_some] at hceval
  rw [hceval, Part.some_inj, Encodable.encode_inj]

/-- For any primitive-codable space $X$, the pointclass of lightface $\Pi^1_2$ subsets of $X$ is
countable. -/
theorem countable_setOf_isLightfacePi12 (X : Type*) [Primcodable X] :
    {A : Set X | IsLightfacePi12 A}.Countable := by
  have hEq : {A : Set X | IsLightfacePi12 A} = compl '' {A : Set X | IsLightfaceSigma12 A} := by
    ext A
    simp only [Set.mem_ofPred, Set.mem_image, isLightfacePi12_iff]
    exact ⟨fun h ↦ ⟨Aᶜ, h, compl_compl A⟩,
      fun ⟨B, hB, hBA⟩ ↦ hBA ▸ by simpa only [compl_compl] using hB⟩
  exact hEq ▸ (countable_setOf_isLightfaceSigma12 X).image compl

/-- On any infinite primitive-codable space $X$, Cantor's theorem yields a subset $A \subseteq X$
that is neither lightface $\Sigma^1_2$ nor lightface $\Pi^1_2$. -/
theorem exists_not_isLightfaceSigma12_and_not_isLightfacePi12 (X : Type*) [Primcodable X]
    [Infinite X] :
    ∃ A : Set X, ¬ IsLightfaceSigma12 A ∧ ¬ IsLightfacePi12 A := by
  by_contra h
  push Not at h
  have huniv :
      {A : Set X | IsLightfaceSigma12 A} ∪ {A : Set X | IsLightfacePi12 A} = Set.univ := by
    ext A
    simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
    by_cases hsig : IsLightfaceSigma12 A
    · exact Or.inl hsig
    · exact Or.inr (h A hsig)
  have hcntX : Countable (Set X) :=
    Set.countable_univ_iff.mp
      (huniv ▸ (countable_setOf_isLightfaceSigma12 X).union (countable_setOf_isLightfacePi12 X))
  let e : ℕ ↪ X := Infinite.natEmbedding X
  have hinj : Function.Injective (fun S : Set ℕ ↦ e '' S) := by
    intro S₁ S₂ hS
    ext n
    have hn := Set.ext_iff.mp hS (e n)
    simpa only [Set.mem_image, e.injective.eq_iff, exists_eq_right] using hn
  have hcntNat : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end UniversalAndSeparation

/-! ### 4. Countable Ordinals, Kleene Trees, Rank Characterizations, and Shoenfield Trees -/

section ShoenfieldTree

/-- The type of all countable ordinals $\{\alpha : \mathrm{Ordinal}_0 \mid \alpha < \omega_1\}$,
inheriting `LinearOrder` and `WellFoundedLT` from `Ordinal.{0}`. -/
abbrev CountableOrdinal : Type 1 :=
  {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}

/-- The type `CountableOrdinal` is `Small.{0}`. -/
theorem small_countableOrdinal : Small.{0} CountableOrdinal :=
  Ordinal.small_Iio (Cardinal.aleph 1 : Cardinal.{0}).ord

/-- The cardinality of `CountableOrdinal` equals $\aleph_1$ (lifted to `Cardinal.{1}`). -/
theorem card_countableOrdinal_eq_lift :
    Cardinal.mk CountableOrdinal = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
  change Cardinal.mk ↥(Set.Iio (Cardinal.aleph.{0} 1).ord) = _
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]

/-- The cardinality of `CountableOrdinal` equals $\aleph_1$ in `Cardinal.{1}`. -/
theorem card_countableOrdinal :
    Cardinal.mk CountableOrdinal = Cardinal.aleph.{1} 1 := by
  rw [card_countableOrdinal_eq_lift, Cardinal.lift_aleph, Ordinal.lift_one]

/-- The parametric Kleene unsecured-sequence tree associated with
$R : X \times \mathrm{List}\;\mathbb{N} \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$,
parameter $x \in X$, and first sequence $\alpha : \mathbb{N} \to \mathbb{N}$: a finite sequence
$v \in \mathrm{List}\;\mathbb{N}$ lies in `kleeneTree2 R x α` iff
$R(x, \alpha \upharpoonright k, v \upharpoonright k) = \mathrm{false}$ for all $k \le |v|$. -/
def kleeneTree2 {X : Type*} (R : X × List ℕ × List ℕ → Bool) (x : X) (α : ℕ → ℕ) :
    _root_.Descriptive.tree ℕ :=
  ⟨{v : List ℕ | ∀ k ≤ v.length, R (x, List.ofFn (fun i : Fin k ↦ α i), v.take k) = false},
    fun v a hv k hk ↦ by
      have hka : k ≤ (v ++ [a]).length := hk.trans (by simp)
      have htake : (v ++ [a]).take k = v.take k := List.take_eq_left_iff.mpr (Or.inr hk)
      simpa only [htake] using hv k hka⟩

/-- Membership characterization for nodes of `kleeneTree2 R x α`. -/
@[grind =]
theorem mem_kleeneTree2_iff {X : Type*} {R : X × List ℕ × List ℕ → Bool} {x : X} {α : ℕ → ℕ}
    {v : List ℕ} :
    v ∈ kleeneTree2 R x α ↔
      ∀ k ≤ v.length, R (x, List.ofFn (fun i : Fin k ↦ α i), v.take k) = false :=
  Iff.rfl

/-- Definitional unfolding of the node set of `kleeneTree2 R x α`. -/
theorem kleeneTree2_def {X : Type*} (R : X × List ℕ × List ℕ → Bool) (x : X) (α : ℕ → ℕ) :
    (kleeneTree2 R x α : Set (List ℕ)) =
      {v : List ℕ | ∀ k ≤ v.length, R (x, List.ofFn (fun i : Fin k ↦ α i), v.take k) = false} :=
  Set.ext fun _ ↦ mem_kleeneTree2_iff

/-- The parametric Kleene tree `kleeneTree2 R x α` is well-founded if and only if every sequence
$\beta : \mathbb{N} \to \mathbb{N}$ has a finite initial segment secured by $R$ at $(x, \alpha)$. -/
theorem isWellFounded_kleeneTree2_iff {X : Type*} {R : X × List ℕ × List ℕ → Bool} {x : X}
    {α : ℕ → ℕ} :
    _root_.Descriptive.Tree.IsWellFounded (kleeneTree2 R x α) ↔
      ∀ β : ℕ → ℕ, ∃ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true := by
  rw [_root_.Descriptive.Tree.isWellFounded_iff_forall_exists_notMem]
  refine forall_congr' fun β ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    rw [mem_kleeneTree2_iff] at hn
    simp only [List.length_ofFn, not_forall, Bool.not_eq_false] at hn
    obtain ⟨k, hkn, hk⟩ := hn
    exact ⟨k, by simpa only [take_ofFn_nat β hkn] using hk⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun hmem ↦ ?_⟩
    have hfalse := (mem_kleeneTree2_iff.mp hmem) m (by simp)
    rw [take_ofFn_nat β le_rfl] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans hm)

/-- Well-foundedness of a descriptive tree under one-step extension (`ChildRel`) is equivalent to
well-foundedness of the strict-extension relation `v.1 <+: u.1 ∧ v.1 ≠ u.1`. -/
theorem isWellFounded_iff_wellFounded_strictPrefix {A : Type*} {T : _root_.Descriptive.tree A} :
    _root_.Descriptive.Tree.IsWellFounded T ↔
      WellFounded (fun u v : T ↦ v.1 <+: u.1 ∧ v.1 ≠ u.1) := by
  constructor
  · intro hT
    refine Subrelation.wf (r := InvImage (· < ·) (fun u : T ↦ (hT.apply u).rank)) ?_
      (InvImage.wf _ wellFounded_lt)
    rintro u v ⟨hpref, hne⟩
    exact nodeRank_lt_of_strictPrefix hT hpref hne
  · intro hwf
    rw [_root_.Descriptive.Tree.isWellFounded_iff]
    refine Subrelation.wf (r := fun u v : T ↦ v.1 <+: u.1 ∧ v.1 ≠ u.1) ?_ hwf
    intro u v huv
    obtain ⟨a, ha⟩ := _root_.Descriptive.Tree.childRel_iff.mp huv
    refine ⟨⟨[a], ha.symm⟩, fun hEq ↦ ?_⟩
    have hlen : u.1.length = v.1.length := congrArg List.length hEq.symm
    rw [ha] at hlen
    simp at hlen

/-- **Ordinal-rank characterization of tree well-foundedness.** A descriptive tree $T$ on $A$ is
well-founded if and only if there exists a strictly decreasing ranking
$\rho : T \to \mathrm{Ordinal}$ along strict prefix extensions. -/
theorem isWellFounded_iff_exists_ordinal_rank {A : Type u} {T : _root_.Descriptive.tree A} :
    _root_.Descriptive.Tree.IsWellFounded T ↔
      ∃ ρ : T → Ordinal.{u}, ∀ u v : T, v.1 <+: u.1 → v.1 ≠ u.1 → ρ u < ρ v := by
  constructor
  · intro hT
    exact ⟨fun u ↦ (hT.apply u).rank, fun _ _ hpref hne ↦
      nodeRank_lt_of_strictPrefix hT hpref hne⟩
  · rintro ⟨ρ, hρ⟩
    rw [isWellFounded_iff_wellFounded_strictPrefix]
    exact Subrelation.wf (r := InvImage (· < ·) ρ) (fun h ↦ hρ _ _ h.1 h.2)
      (InvImage.wf ρ wellFounded_lt)

/-- **Cardinal-rank characterization of tree well-foundedness.** A descriptive tree $T$ on $A$ is
well-founded if and only if there exists a strictly decreasing ranking
$\rho : T \to \mathrm{Cardinal}$ along strict prefix extensions. -/
theorem isWellFounded_iff_exists_cardinal_rank {A : Type u} {T : _root_.Descriptive.tree A} :
    _root_.Descriptive.Tree.IsWellFounded T ↔
      ∃ ρ : T → Cardinal.{u}, ∀ u v : T, v.1 <+: u.1 → v.1 ≠ u.1 → ρ u < ρ v := by
  constructor
  · intro hT
    obtain ⟨ρ, hρ⟩ := isWellFounded_iff_exists_ordinal_rank.mp hT
    exact ⟨fun u ↦ Cardinal.aleph (ρ u),
      fun u v hpref hne ↦ Cardinal.aleph_lt_aleph.mpr (hρ u v hpref hne)⟩
  · rintro ⟨ρ, hρ⟩
    rw [isWellFounded_iff_wellFounded_strictPrefix]
    exact Subrelation.wf (r := InvImage (· < ·) ρ) (fun h ↦ hρ _ _ h.1 h.2)
      (InvImage.wf ρ wellFounded_lt)

/-- **Small-universe cardinal-rank characterization of tree well-foundedness.** Whenever the
alphabet $A : \mathrm{Type}\;u$ is `Small.{v}`, a descriptive tree $T$ on $A$ is well-founded if
and only if it admits a strictly decreasing ranking into `Cardinal.{v}`. -/
theorem isWellFounded_iff_exists_cardinal_rank_small {A : Type u} [Small.{v} A]
    {T : _root_.Descriptive.tree A} :
    _root_.Descriptive.Tree.IsWellFounded T ↔
      ∃ ρ : T → Cardinal.{v}, ∀ u v : T, v.1 <+: u.1 → v.1 ≠ u.1 → ρ u < ρ v := by
  constructor
  · intro hT
    have hwf : WellFounded (fun u v : T ↦ v.1 <+: u.1 ∧ v.1 ≠ u.1) :=
      isWellFounded_iff_wellFounded_strictPrefix.mp hT
    let e : T ≃ Shrink.{v} T := equivShrink T
    let r' : Shrink.{v} T → Shrink.{v} T → Prop :=
      InvImage (fun u v : T ↦ v.1 <+: u.1 ∧ v.1 ≠ u.1) e.symm
    have hwf' : WellFounded r' := InvImage.wf e.symm hwf
    refine ⟨fun u ↦ Cardinal.aleph (@WellFounded.rank _ r' hwf' (e u)), fun u v hpref hne ↦ ?_⟩
    rw [Cardinal.aleph_lt_aleph]
    have hrel : r' (e u) (e v) := by
      change (e.symm (e v)).1 <+: (e.symm (e u)).1 ∧ (e.symm (e v)).1 ≠ (e.symm (e u)).1
      simpa only [Equiv.symm_apply_apply] using And.intro hpref hne
    exact @WellFounded.rank_lt_of_rel _ _ _ r' hwf' hrel
  · rintro ⟨ρ, hρ⟩
    rw [isWellFounded_iff_wellFounded_strictPrefix]
    exact Subrelation.wf (r := InvImage (· < ·) ρ) (fun h ↦ hρ _ _ h.1 h.2)
      (InvImage.wf ρ wellFounded_lt)

/-- **Countable-ordinal rank characterization for countable trees.** A descriptive tree $T$ over a
countable alphabet $A : \mathrm{Type}\;u$ is well-founded if and only if it admits a strictly
decreasing ranking $\rho : T \to \mathrm{CountableOrdinal}$ below $\omega_1$. -/
theorem isWellFounded_iff_exists_countableOrdinal_rank {A : Type u} [Countable A]
    {T : _root_.Descriptive.tree A} :
    _root_.Descriptive.Tree.IsWellFounded T ↔
      ∃ ρ : T → CountableOrdinal, ∀ u v : T, v.1 <+: u.1 → v.1 ≠ u.1 → ρ u < ρ v := by
  constructor
  · intro hT
    let e : A ≃ Shrink.{0} A := equivShrink.{0} A
    have : Countable (Shrink.{0} A) := e.symm.injective.countable
    let T' : _root_.Descriptive.tree (Shrink.{0} A) :=
      ⟨{l | l.map e.symm ∈ T.1}, fun {l a} hl ↦ T.2 (by simpa [List.map_append] using hl)⟩
    have hT' : _root_.Descriptive.Tree.IsWellFounded T' := by
      rw [isWellFounded_iff_wellFounded_strictPrefix] at hT ⊢
      refine Subrelation.wf
        (r := InvImage (fun u v : T ↦ v.1 <+: u.1 ∧ v.1 ≠ u.1)
          (fun w : T' ↦ ⟨w.1.map e.symm, w.2⟩))
        (fun h ↦ ⟨h.1.map e.symm,
          fun heq ↦ h.2 (List.map_injective_iff.mpr e.symm.injective heq)⟩)
        (InvImage.wf _ hT)
    have hlt_all (u : T') : (hT'.apply u).rank < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      have hle : Order.succ (hT'.apply u).rank ≤ _root_.Descriptive.Tree.rank T' := by
        rw [hT'.rank_eq_iSup]
        exact Ordinal.le_iSup (fun w : T' ↦ Order.succ (hT'.apply w).rank) u
      exact ((Order.lt_succ _).trans_le hle).trans hT'.rank_lt_omega_one
    let toT' (u : T) : T' := ⟨u.1.map e, by
      change (u.1.map e).map e.symm ∈ T.1
      simp [List.map_map, Function.comp_def]⟩
    refine ⟨fun u ↦ ⟨(hT'.apply (toT' u)).rank, hlt_all (toT' u)⟩, fun u v hpref hne ↦ ?_⟩
    exact nodeRank_lt_of_strictPrefix hT' (hpref.map e)
      (fun heq ↦ hne (List.map_injective_iff.mpr e.injective heq))
  · rintro ⟨ρ, hρ⟩
    rw [isWellFounded_iff_wellFounded_strictPrefix]
    exact Subrelation.wf (r := InvImage (· < ·) ρ) (fun h ↦ hρ _ _ h.1 h.2)
      (InvImage.wf ρ wellFounded_lt)

/-- The **Shoenfield tree** associated with a bijection `enum : ℕ ≃ List ℕ`, a Boolean relation
$R : X \times \mathrm{List}\;\mathbb{N} \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$, and
parameter $x \in X$: a finite list
$l \in \mathrm{List}(\mathbb{N} \times \mathrm{CountableOrdinal})$ of length $k$ belongs to
`shoenfieldTree enum R x` when for all $i, j < k$ whose enumerated finite sequences have length at
most $k$, satisfy $\mathrm{enum}(i) \subsetneq \mathrm{enum}(j)$, and are both unsecured for
$R(x, \cdot, \cdot)$ along $l.\mathrm{map}\;\mathrm{Prod.fst}$, their ordinal labels strictly
decrease: $(l[j]).2 < (l[i]).2$. -/
def shoenfieldTree {X : Type*} (enum : ℕ ≃ List ℕ) (R : X × List ℕ × List ℕ → Bool) (x : X) :
    _root_.Descriptive.tree (ℕ × CountableOrdinal) :=
  ⟨{l : List (ℕ × CountableOrdinal) |
    ∀ i j : Fin l.length,
      (enum i.1).length ≤ l.length →
      (enum j.1).length ≤ l.length →
      enum i.1 <+: enum j.1 →
      enum i.1 ≠ enum j.1 →
      (∀ m ≤ (enum i.1).length, R (x, (l.map Prod.fst).take m, (enum i.1).take m) = false) →
      (∀ m ≤ (enum j.1).length, R (x, (l.map Prod.fst).take m, (enum j.1).take m) = false) →
      (l[j]).2 < (l[i]).2},
    fun l a hl i j hi hj hpref hne hci hcj ↦ by
      have hlen : (l ++ [a]).length = l.length + 1 := by simp
      let i' : Fin (l ++ [a]).length := ⟨i.1, by omega⟩
      let j' : Fin (l ++ [a]).length := ⟨j.1, by omega⟩
      have htake_eq : ∀ {m : ℕ}, m ≤ l.length →
          ((l ++ [a]).map Prod.fst).take m = (l.map Prod.fst).take m := by
        intro m hm
        rw [List.map_append]
        exact List.take_eq_left_iff.mpr (Or.inr (by simpa using hm))
      have hlt := hl i' j' (hi.trans (by omega)) (hj.trans (by omega)) hpref hne
        (fun m hm ↦ by rw [htake_eq (hm.trans hi)]; exact hci m hm)
        (fun m hm ↦ by rw [htake_eq (hm.trans hj)]; exact hcj m hm)
      change ((l ++ [a])[j.1]'j'.2).2 < ((l ++ [a])[i.1]'i'.2).2 at hlt
      change (l[j.1]'j.2).2 < (l[i.1]'i.2).2
      simpa only [List.getElem_append_left i.2, List.getElem_append_left j.2] using hlt⟩

/-- Membership characterization for nodes of `shoenfieldTree enum R x`. -/
@[grind =]
theorem mem_shoenfieldTree_iff {X : Type*} {enum : ℕ ≃ List ℕ} {R : X × List ℕ × List ℕ → Bool}
    {x : X} {l : List (ℕ × CountableOrdinal)} :
    l ∈ shoenfieldTree enum R x ↔
      ∀ i j : Fin l.length,
        (enum i.1).length ≤ l.length →
        (enum j.1).length ≤ l.length →
        enum i.1 <+: enum j.1 →
        enum i.1 ≠ enum j.1 →
        (∀ m ≤ (enum i.1).length, R (x, (l.map Prod.fst).take m, (enum i.1).take m) = false) →
        (∀ m ≤ (enum j.1).length, R (x, (l.map Prod.fst).take m, (enum j.1).take m) = false) →
        (l[j]).2 < (l[i]).2 :=
  Iff.rfl

/-- Definitional unfolding of the node set of `shoenfieldTree enum R x`. -/
theorem shoenfieldTree_def {X : Type*} (enum : ℕ ≃ List ℕ) (R : X × List ℕ × List ℕ → Bool)
    (x : X) :
    (shoenfieldTree enum R x : Set (List (ℕ × CountableOrdinal))) =
      {l : List (ℕ × CountableOrdinal) |
        ∀ i j : Fin l.length,
          (enum i.1).length ≤ l.length →
          (enum j.1).length ≤ l.length →
          enum i.1 <+: enum j.1 →
          enum i.1 ≠ enum j.1 →
          (∀ m ≤ (enum i.1).length, R (x, (l.map Prod.fst).take m, (enum i.1).take m) = false) →
          (∀ m ≤ (enum j.1).length, R (x, (l.map Prod.fst).take m, (enum j.1).take m) = false) →
          (l[j]).2 < (l[i]).2} :=
  Set.ext fun _ ↦ mem_shoenfieldTree_iff

/-- **Shoenfield Tree Theorem (branch form).** For any relation
$R : X \times \mathrm{List}\;\mathbb{N} \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$,
bijection `enum : ℕ ≃ List ℕ`, and $x \in X$, the $\Sigma^1_2$ condition
$\exists \alpha,\; \forall \beta,\; \exists m,\;
R(x, \alpha \upharpoonright m, \beta \upharpoonright m) = \mathrm{true}$
holds if and only if `shoenfieldTree enum R x` admits an infinite branch in
$\mathbb{N} \to \mathbb{N} \times \mathrm{CountableOrdinal}$. -/
theorem exists_forall_exists_iff_exists_branch_shoenfieldTree {X : Type*} (enum : ℕ ≃ List ℕ)
    (R : X × List ℕ × List ℕ → Bool) (x : X) :
    (∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true) ↔
      ∃ b : ℕ → ℕ × CountableOrdinal, ∀ k : ℕ,
        List.ofFn (fun i : Fin k ↦ b i) ∈ shoenfieldTree enum R x := by
  classical
  constructor
  · rintro ⟨α, hα⟩
    have hwf : _root_.Descriptive.Tree.IsWellFounded (kleeneTree2 R x α) :=
      isWellFounded_kleeneTree2_iff.mpr hα
    obtain ⟨ρ, hρ⟩ := isWellFounded_iff_exists_countableOrdinal_rank.mp hwf
    let b : ℕ → ℕ × CountableOrdinal := fun i ↦
      (α i, if h : enum i ∈ kleeneTree2 R x α then ρ ⟨enum i, h⟩ else ⟨0, zero_lt_aleph_one_ord⟩)
    refine ⟨b, fun k ↦ mem_shoenfieldTree_iff.mpr fun i j hi hj hpref hne hci hcj ↦ ?_⟩
    have hi_k : (enum i.1).length ≤ k := by simpa using hi
    have hj_k : (enum j.1).length ≤ k := by simpa using hj
    have hmap : (List.ofFn (fun t : Fin k ↦ b t)).map Prod.fst =
        List.ofFn (fun t : Fin k ↦ α t) :=
      map_ofFn_nat Prod.fst b k
    have hi_mem : enum i.1 ∈ kleeneTree2 R x α := by
      rw [mem_kleeneTree2_iff]
      intro m hm
      have h1 := hci m hm
      rw [hmap, take_ofFn_nat α (hm.trans hi_k)] at h1
      exact h1
    have hj_mem : enum j.1 ∈ kleeneTree2 R x α := by
      rw [mem_kleeneTree2_iff]
      intro m hm
      have h1 := hcj m hm
      rw [hmap, take_ofFn_nat α (hm.trans hj_k)] at h1
      exact h1
    have hlt : ρ ⟨enum j.1, hj_mem⟩ < ρ ⟨enum i.1, hi_mem⟩ :=
      hρ ⟨enum j.1, hj_mem⟩ ⟨enum i.1, hi_mem⟩ hpref hne
    change ((List.ofFn (fun t : Fin k ↦ b t))[j.1]'j.2).2 <
      ((List.ofFn (fun t : Fin k ↦ b t))[i.1]'i.2).2
    simp only [List.getElem_ofFn, b, hi_mem, hj_mem, ↓reduceDIte]
    exact hlt
  · rintro ⟨b, hb⟩
    let α : ℕ → ℕ := fun i ↦ (b i).1
    refine ⟨α, isWellFounded_kleeneTree2_iff.mp ?_⟩
    rw [isWellFounded_iff_exists_countableOrdinal_rank]
    refine ⟨fun u ↦ (b (enum.symm u.1)).2, fun u v hpref hne ↦ ?_⟩
    let i₀ : ℕ := enum.symm v.1
    let j₀ : ℕ := enum.symm u.1
    let k : ℕ := max (max (i₀ + 1) (j₀ + 1)) (max v.1.length u.1.length)
    have hmem := mem_shoenfieldTree_iff.mp (hb k)
    let i : Fin (List.ofFn (fun t : Fin k ↦ b t)).length := ⟨i₀, by simp [k]⟩
    let j : Fin (List.ofFn (fun t : Fin k ↦ b t)).length := ⟨j₀, by simp [k]⟩
    have hi_eq : enum i.1 = v.1 := enum.apply_symm_apply v.1
    have hj_eq : enum j.1 = u.1 := enum.apply_symm_apply u.1
    have hmap : (List.ofFn (fun t : Fin k ↦ b t)).map Prod.fst =
        List.ofFn (fun t : Fin k ↦ α t) :=
      map_ofFn_nat Prod.fst b k
    have hvi : v.1.length ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have huj : u.1.length ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have hlt := hmem i j (by simpa [hi_eq] using hvi) (by simpa [hj_eq] using huj)
      (hi_eq.symm ▸ hj_eq.symm ▸ hpref) (hi_eq.symm ▸ hj_eq.symm ▸ hne)
      (fun m hm ↦ by
        rw [hi_eq] at hm ⊢
        rw [hmap, take_ofFn_nat α (hm.trans hvi)]
        exact mem_kleeneTree2_iff.mp v.2 m hm)
      (fun m hm ↦ by
        rw [hj_eq] at hm ⊢
        rw [hmap, take_ofFn_nat α (hm.trans huj)]
        exact mem_kleeneTree2_iff.mp u.2 m hm)
    simpa [i, j, i₀, j₀] using hlt

/-- **Shoenfield Tree Theorem (ill-foundedness form).** The $\Sigma^1_2$ normal form holds at $x$
if and only if `shoenfieldTree enum R x` is not well-founded. -/
theorem exists_forall_exists_iff_not_isWellFounded_shoenfieldTree {X : Type*} (enum : ℕ ≃ List ℕ)
    (R : X × List ℕ × List ℕ → Bool) (x : X) :
    (∃ α : ℕ → ℕ, ∀ β : ℕ → ℕ, ∃ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = true) ↔
      ¬ _root_.Descriptive.Tree.IsWellFounded (shoenfieldTree enum R x) := by
  rw [exists_forall_exists_iff_exists_branch_shoenfieldTree enum R x,
    _root_.Descriptive.Tree.not_isWellFounded_iff]

/-- **Shoenfield Tree Theorem (dual well-foundedness form).** The $\Pi^1_2$ normal form
$\forall \alpha,\; \exists \beta,\; \forall m,\;
R(x, \alpha \upharpoonright m, \beta \upharpoonright m) = \mathrm{false}$
holds if and only if `shoenfieldTree enum R x` is well-founded. -/
theorem forall_exists_forall_false_iff_isWellFounded_shoenfieldTree {X : Type*} (enum : ℕ ≃ List ℕ)
    (R : X × List ℕ × List ℕ → Bool) (x : X) :
    (∀ α : ℕ → ℕ, ∃ β : ℕ → ℕ, ∀ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = false) ↔
      _root_.Descriptive.Tree.IsWellFounded (shoenfieldTree enum R x) := by
  rw [← not_iff_not, ← exists_forall_exists_iff_not_isWellFounded_shoenfieldTree enum R x]
  simp only [not_forall, not_exists, Bool.not_eq_false]

/-- **Shoenfield Tree Theorem (cardinal-rank form).** The $\Pi^1_2$ normal form holds at $x$ if and
only if `shoenfieldTree enum R x` admits a strictly decreasing ranking into `Cardinal.{0}` along
strict prefix extensions. -/
theorem forall_exists_forall_false_iff_exists_cardinal_rank_shoenfieldTree {X : Type*}
    (enum : ℕ ≃ List ℕ) (R : X × List ℕ × List ℕ → Bool) (x : X) :
    (∀ α : ℕ → ℕ, ∃ β : ℕ → ℕ, ∀ m : ℕ,
        R (x, List.ofFn (fun i : Fin m ↦ α i), List.ofFn (fun i : Fin m ↦ β i)) = false) ↔
      ∃ ρ : shoenfieldTree enum R x → Cardinal.{0},
        ∀ u v : shoenfieldTree enum R x, v.1 <+: u.1 → v.1 ≠ u.1 → ρ u < ρ v := by
  have : Small.{0} CountableOrdinal := small_countableOrdinal
  rw [forall_exists_forall_false_iff_isWellFounded_shoenfieldTree enum R x,
    isWellFounded_iff_exists_cardinal_rank_small.{1, 0}]

/-- Positive non-triviality check for `shoenfieldTree`: when $R$ is identically `true`, the
Shoenfield tree is ill-founded (admits an infinite branch). -/
theorem not_isWellFounded_shoenfieldTree_const_true {X : Type*} (enum : ℕ ≃ List ℕ) (x : X) :
    ¬ _root_.Descriptive.Tree.IsWellFounded
      (shoenfieldTree enum (fun _ : X × List ℕ × List ℕ ↦ true) x) :=
  (exists_forall_exists_iff_not_isWellFounded_shoenfieldTree enum _ x).mp
    ⟨fun _ ↦ 0, fun _ ↦ ⟨0, rfl⟩⟩

/-- Negative non-triviality check for `shoenfieldTree`: when $R$ is identically `false`, the
Shoenfield tree is well-founded (and admits a strict cardinal ranking into `Cardinal.{0}`). -/
theorem isWellFounded_shoenfieldTree_const_false {X : Type*} (enum : ℕ ≃ List ℕ) (x : X) :
    _root_.Descriptive.Tree.IsWellFounded
      (shoenfieldTree enum (fun _ : X × List ℕ × List ℕ ↦ false) x) :=
  (forall_exists_forall_false_iff_isWellFounded_shoenfieldTree enum _ x).mp
    (fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ rfl⟩)

end ShoenfieldTree

end PaperLib.Descriptive
