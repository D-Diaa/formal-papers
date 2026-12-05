module

public import PaperLib.Computability.Halting.Completeness
public import TauCeti.Computability.Hierarchy.Basic

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# The Rice–Shapiro Theorem and Second-Level Arithmetical Index Sets

This module develops graph extension (`PFun.IsSubfun`) on `α →. β`, extensional code sets
(`Nat.Partrec.Code.IsExtensional`) and index sets (`Nat.Partrec.Code.indexSet`), the canonical
index sets (`emptyDomSet`, `totalSet`, `finiteDomSet`), the Rice–Shapiro theorem on c.e. index
sets, and sharp `Π⁰₁`, `Π⁰₂`, and `Σ⁰₂` one-one completeness and strictness theorems.

## Main declarations

- `PFun.IsSubfun`, `PFun.isSubfun_iff_graph_subset`, `PFun.isSubfun_iff_dom_subset_and_eq`,
  `PFun.none_isSubfun`: graph-extension partial order on `α →. β`.
- `Nat.Partrec.Code.none`, `Nat.Partrec.Code.indexSet`, `Nat.Partrec.Code.IsExtensional`,
  `Nat.Partrec.Code.emptyDomSet`, `Nat.Partrec.Code.totalSet`, `Nat.Partrec.Code.finiteDomSet`:
  extensional code sets and canonical halting-domain index sets.
- `Nat.Partrec.of_dom_finite`, `Nat.Partrec.Code.rice_shapiro_mono`,
  `Nat.Partrec.Code.rice_shapiro_compact`,
  `Nat.Partrec.Code.mem_iff_exists_finite_subfun_of_rePred_indexSet`,
  `Nat.Partrec.Code.indexSet_eq_empty_or_univ_of_computablePred`: Rice–Shapiro theorem and Rice's
  dichotomy.
- `Nat.Partrec.Code.isPi_one_emptyDomSet`,
  `Nat.Partrec.Code.oneOneReducible_emptyDomSet_of_isPi_one`,
  `Nat.Partrec.Code.isPi_two_totalSet`, `Nat.Partrec.Code.oneOneReducible_totalSet_of_isPi_two`,
  `Nat.Partrec.Code.not_isSigma_two_totalSet`, `Nat.Partrec.Code.isSigma_two_finiteDomSet`,
  `Nat.Partrec.Code.oneOneEquiv_compl_totalSet_finiteDomSet`,
  `Nat.Partrec.Code.oneOneReducible_finiteDomSet_of_isSigma_two`,
  `Nat.Partrec.Code.not_isPi_two_finiteDomSet`: first- and second-level arithmetical one-one
  completeness and strictness.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy

/-! ### Graph extension on partial functions -/

namespace PFun

section Subfun

variable {α β : Type*}

/-- Graph-extension (subfunction) relation on partial functions `α →. β`: `θ.IsSubfun f` holds
when every defined value `y ∈ θ x` of `θ` at any input `x` is also a value `y ∈ f x` of `f`. -/
def IsSubfun (θ f : α →. β) : Prop := ∀ x y, y ∈ θ x → y ∈ f x

/-- Definitional unfolding of `PFun.IsSubfun`. -/
theorem isSubfun_def (θ f : α →. β) : θ.IsSubfun f = ∀ x y, y ∈ θ x → y ∈ f x := (rfl)

/-- Characterization of `PFun.IsSubfun`. -/
@[simp, grind =]
theorem isSubfun_iff {θ f : α →. β} : θ.IsSubfun f ↔ ∀ x y, y ∈ θ x → y ∈ f x := Iff.rfl

/-- A partial function `θ` is a subfunction of `f` if and only if `θ.graph ⊆ f.graph`. -/
theorem isSubfun_iff_graph_subset {θ f : α →. β} : θ.IsSubfun f ↔ θ.graph ⊆ f.graph :=
  ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hy ↦ @h (x, y) hy⟩

/-- If `θ` is a subfunction of `f`, then `θ.Dom ⊆ f.Dom`. -/
theorem IsSubfun.dom_subset {θ f : α →. β} (h : θ.IsSubfun f) : θ.Dom ⊆ f.Dom := fun x hx ↦
  let ⟨y, hy⟩ := (PFun.mem_dom θ x).1 hx
  (PFun.mem_dom f x).2 ⟨y, h x y hy⟩

/-- If `θ` is a subfunction of `f`, then `θ x = f x` at every `x ∈ θ.Dom`. -/
theorem IsSubfun.apply_eq_of_mem_dom {θ f : α →. β} (h : θ.IsSubfun f)
    {x : α} (hx : x ∈ θ.Dom) : θ x = f x :=
  let ⟨y, hy⟩ := (PFun.mem_dom θ x).1 hx
  (Part.eq_some_iff.2 hy).trans (Part.eq_some_iff.2 (h x y hy)).symm

/-- `θ` is a subfunction of `f` if and only if `θ.Dom ⊆ f.Dom` and `θ x = f x` on `θ.Dom`. -/
theorem isSubfun_iff_dom_subset_and_eq {θ f : α →. β} :
    θ.IsSubfun f ↔ θ.Dom ⊆ f.Dom ∧ ∀ x ∈ θ.Dom, θ x = f x :=
  ⟨fun h ↦ ⟨h.dom_subset, fun _ hx ↦ h.apply_eq_of_mem_dom hx⟩,
    fun h x y hy ↦ h.2 x ((PFun.mem_dom θ x).2 ⟨y, hy⟩) ▸ hy⟩

/-- Graph extension is reflexive on `α →. β`. -/
@[refl] protected theorem IsSubfun.refl (f : α →. β) : f.IsSubfun f := fun _ _ h ↦ h

/-- Graph extension is transitive on `α →. β`. -/
protected theorem IsSubfun.trans {θ g f : α →. β} (h₁ : θ.IsSubfun g) (h₂ : g.IsSubfun f) :
    θ.IsSubfun f := fun x y hy ↦ h₂ x y (h₁ x y hy)

/-- Graph extension is antisymmetric: mutual subfunctions are equal as partial functions. -/
protected theorem IsSubfun.antisymm {θ f : α →. β} (h₁ : θ.IsSubfun f) (h₂ : f.IsSubfun θ) :
    θ = f := PFun.ext fun x y ↦ ⟨h₁ x y, h₂ x y⟩

/-- The nowhere-defined partial function `fun _ ↦ Part.none` is a subfunction of every `f`. -/
theorem none_isSubfun (f : α →. β) : IsSubfun (fun _ ↦ Part.none) f := by rintro _ _ ⟨⟨⟩, -⟩

end Subfun

end PFun

/-! ### Finite-domain partial recursive functions -/

namespace Nat.Partrec

private theorem partrec_const_part (p : Part ℕ) : _root_.Partrec fun _ : ℕ ↦ p := by
  by_cases hp : p.Dom
  · exact (Computable.const (p.get hp)).partrec.of_eq
      fun _ ↦ (Part.eq_some_iff.2 (Part.get_mem hp)).symm
  · exact _root_.Partrec.none.of_eq fun _ ↦ (Part.eq_none_iff'.2 hp).symm

private theorem partrec_ite_mem_finset (θ : ℕ →. ℕ) (s : Finset ℕ) :
    _root_.Partrec fun x : ℕ ↦ if x ∈ s then θ x else Part.none := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (_root_.Partrec.none : _root_.Partrec fun _ : ℕ ↦ (Part.none : Part ℕ))
  | @insert a s ha ih =>
    have hc : Computable fun x : ℕ ↦ decide (x = a) :=
      (_root_.Primrec.eq.decide.comp _root_.Primrec.id (_root_.Primrec.const a)).to_comp
    refine (_root_.Partrec.cond hc (partrec_const_part (θ a)) ih).of_eq fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]

/-- Every partial function `θ : ℕ →. ℕ` with finite domain `θ.Dom.Finite` is partial recursive. -/
theorem of_dom_finite {θ : ℕ →. ℕ} (hθ : θ.Dom.Finite) : Nat.Partrec θ := by
  classical
  refine (_root_.Partrec.nat_iff.1 (partrec_ite_mem_finset θ hθ.toFinset)).of_eq fun x ↦ ?_
  by_cases hx : x ∈ θ.Dom
  · simp [hθ.mem_toFinset.2 hx]
  · simp [hθ.mem_toFinset, hx, Part.eq_none_iff'.2 fun hd ↦ hx hd]

end Nat.Partrec

/-! ### Extensional code sets and canonical halting-domain index sets -/

namespace Nat.Partrec.Code

/-- Canonical partial recursive code that diverges on every natural-number input, realized by
unbounded search on `Code.const 1`. -/
protected def none : Code := rfind' (Code.const 1)

/-- Definitional unfolding of `Nat.Partrec.Code.none`. -/
theorem none_def : Code.none = rfind' (Code.const 1) := (rfl)

/-- Evaluating `Code.none` diverges on every natural-number input. -/
@[simp, grind =] theorem eval_none (x : ℕ) : Code.none.eval x = Part.none := by
  rw [Part.eq_none_iff]
  intro y hy
  simp only [Code.none, eval, Nat.unpaired, eval_const, Part.map_eq_map, Part.map_some,
    Part.mem_map_iff] at hy
  obtain ⟨m, hm, -⟩ := hy
  obtain ⟨_, htrue, -⟩ := Nat.rfind_dom.1 hm.1
  cases Part.mem_some_iff.1 htrue

/-- The partial function computed by `Code.none` is `fun _ ↦ Part.none`. -/
theorem eval_none_eq : Code.none.eval = fun _ ↦ Part.none := funext eval_none

/-- The coded domain of `Code.none` is empty on every primitive-codable carrier. -/
@[simp] theorem domSet_none {α : Type*} [Primcodable α] : Code.none.domSet (α := α) = ∅ := by
  ext a; simp

private theorem eval_zero (x : ℕ) : Code.zero.eval x = Part.some 0 := eval_const 0 x

private theorem not_dom_eval_zero_finite : ¬ Code.zero.eval.Dom.Finite := by
  have huniv : Code.zero.eval.Dom = Set.univ := by ext x; simp [PFun.mem_dom, eval_zero]
  exact fun hfin ↦ Set.infinite_univ (huniv ▸ hfin)

/-- The index set `{c : Code | c.eval ∈ C}` of all codes computing a partial function in `C`. -/
def indexSet (C : Set (ℕ →. ℕ)) : Set Code := {c | c.eval ∈ C}

/-- Definitional unfolding of `Nat.Partrec.Code.indexSet`. -/
theorem indexSet_def (C : Set (ℕ →. ℕ)) : indexSet C = {c : Code | c.eval ∈ C} := (rfl)

/-- A code `c` belongs to `indexSet C` if and only if `c.eval ∈ C`. -/
@[simp, grind =]
theorem mem_indexSet {C : Set (ℕ →. ℕ)} {c : Code} : c ∈ indexSet C ↔ c.eval ∈ C := Iff.rfl

/-- Taking index sets commutes with set complementation. -/
@[simp] theorem indexSet_compl (C : Set (ℕ →. ℕ)) : indexSet Cᶜ = (indexSet C)ᶜ := by ext c; simp

/-- The index set of the empty class of partial functions is empty. -/
@[simp] theorem indexSet_empty : indexSet ∅ = (∅ : Set Code) := by ext c; simp

/-- The index set of all partial functions is `Set.univ`. -/
@[simp] theorem indexSet_univ : indexSet Set.univ = (Set.univ : Set Code) := by ext c; simp

/-- A subset `S : Set Code` is **extensional** if membership in `S` depends only on `c.eval`. -/
def IsExtensional (S : Set Code) : Prop := ∀ ⦃c d : Code⦄, c.eval = d.eval → (c ∈ S ↔ d ∈ S)

/-- Definitional unfolding of `Nat.Partrec.Code.IsExtensional`. -/
theorem isExtensional_def (S : Set Code) :
    IsExtensional S = ∀ ⦃c d : Code⦄, c.eval = d.eval → (c ∈ S ↔ d ∈ S) := (rfl)

/-- Characterization of `Nat.Partrec.Code.IsExtensional`. -/
@[simp, grind =] theorem isExtensional_iff {S : Set Code} :
    IsExtensional S ↔ ∀ ⦃c d : Code⦄, c.eval = d.eval → (c ∈ S ↔ d ∈ S) := Iff.rfl

/-- For every class `C : Set (ℕ →. ℕ)`, its index set `indexSet C` is extensional. -/
theorem isExtensional_indexSet (C : Set (ℕ →. ℕ)) : IsExtensional (indexSet C) :=
  fun _ _ h ↦ by simp [h]

/-- Extensional code sets are closed under complementation. -/
theorem IsExtensional.compl {S : Set Code} (hS : IsExtensional S) : IsExtensional Sᶜ :=
  fun _ _ h ↦ not_congr (hS h)

/-- Every extensional set `S : Set Code` equals `indexSet (eval '' S)`. -/
theorem IsExtensional.eq_indexSet_image {S : Set Code} (hS : IsExtensional S) :
    S = indexSet (eval '' S) :=
  Set.ext fun c ↦ ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨d, hd, heq⟩ ↦ (@hS d c heq).1 hd⟩

/-- A set of codes `S` is extensional if and only if `S = indexSet C` for some `C`. -/
theorem isExtensional_iff_exists_indexSet {S : Set Code} :
    IsExtensional S ↔ ∃ C : Set (ℕ →. ℕ), S = indexSet C :=
  ⟨fun hS ↦ ⟨eval '' S, hS.eq_indexSet_image⟩, fun ⟨C, hC⟩ ↦ hC ▸ isExtensional_indexSet C⟩

/-- The empty-domain index set `{c : Code | c.domSet (α := ℕ) = ∅}`. -/
def emptyDomSet : Set Code := {c | c.domSet (α := ℕ) = ∅}

/-- Definitional unfolding of `Nat.Partrec.Code.emptyDomSet`. -/
theorem emptyDomSet_def : emptyDomSet = {c : Code | c.domSet (α := ℕ) = ∅} := (rfl)

/-- A code `c` belongs to `emptyDomSet` if and only if `c.domSet (α := ℕ) = ∅`. -/
@[simp, grind =]
theorem mem_emptyDomSet {c : Code} : c ∈ emptyDomSet ↔ c.domSet (α := ℕ) = ∅ := Iff.rfl

/-- A code `c` belongs to `emptyDomSet` if and only if `c.eval x` diverges for every `x : ℕ`. -/
theorem mem_emptyDomSet_iff_forall_not_dom {c : Code} :
    c ∈ emptyDomSet ↔ ∀ x : ℕ, ¬ (c.eval x).Dom := by
  rw [mem_emptyDomSet, Set.eq_empty_iff_forall_notMem]; simp

/-- `emptyDomSet` is the complement of `nonemptyDomSet`. -/
theorem emptyDomSet_eq_compl_nonemptyDomSet : emptyDomSet = nonemptyDomSetᶜ := by
  ext c; rw [Set.mem_compl_iff, mem_emptyDomSet_iff_forall_not_dom, mem_nonemptyDomSet, not_exists]

/-- Presentation of `emptyDomSet` as the index set of nowhere-defined partial functions. -/
theorem emptyDomSet_eq_indexSet : emptyDomSet = indexSet {f : ℕ →. ℕ | f.Dom = ∅} := by
  ext c
  rw [mem_emptyDomSet_iff_forall_not_dom, mem_indexSet, Set.mem_ofPred_eq,
    Set.eq_empty_iff_forall_notMem]
  simp [PFun.mem_dom, Part.dom_iff_mem]

/-- The empty-domain set `emptyDomSet` is extensional. -/
theorem isExtensional_emptyDomSet : IsExtensional emptyDomSet :=
  emptyDomSet_eq_indexSet ▸ isExtensional_indexSet _

/-- The totality index set `{c : Code | ∀ x : ℕ, (c.eval x).Dom}`. -/
def totalSet : Set Code := {c | ∀ x : ℕ, (c.eval x).Dom}

/-- Definitional unfolding of `Nat.Partrec.Code.totalSet`. -/
theorem totalSet_def : totalSet = {c : Code | ∀ x : ℕ, (c.eval x).Dom} := (rfl)

/-- A code `c` belongs to `totalSet` if and only if `c.eval x` halts for every `x : ℕ`. -/
@[simp, grind =]
theorem mem_totalSet {c : Code} : c ∈ totalSet ↔ ∀ x : ℕ, (c.eval x).Dom := Iff.rfl

/-- A code `c` belongs to `totalSet` if and only if `c.domSet (α := ℕ) = Set.univ`. -/
theorem mem_totalSet_iff_domSet_eq_univ {c : Code} :
    c ∈ totalSet ↔ c.domSet (α := ℕ) = Set.univ := by
  rw [mem_totalSet, Set.eq_univ_iff_forall]; simp

/-- Presentation of `totalSet` as the index set of total partial functions. -/
theorem totalSet_eq_indexSet : totalSet = indexSet {f : ℕ →. ℕ | ∀ x : ℕ, (f x).Dom} :=
  Set.ext fun c ↦ by simp

/-- The totality set `totalSet` is extensional. -/
theorem isExtensional_totalSet : IsExtensional totalSet :=
  totalSet_eq_indexSet ▸ isExtensional_indexSet _

/-- The finite-domain index set `{c : Code | (c.eval : ℕ →. ℕ).Dom.Finite}`. -/
def finiteDomSet : Set Code := {c | (c.eval : ℕ →. ℕ).Dom.Finite}

/-- Definitional unfolding of `Nat.Partrec.Code.finiteDomSet`. -/
theorem finiteDomSet_def : finiteDomSet = {c : Code | (c.eval : ℕ →. ℕ).Dom.Finite} := (rfl)

/-- A code `c` belongs to `finiteDomSet` if and only if `(c.eval : ℕ →. ℕ).Dom` is finite. -/
@[simp, grind =]
theorem mem_finiteDomSet {c : Code} : c ∈ finiteDomSet ↔ (c.eval : ℕ →. ℕ).Dom.Finite := Iff.rfl

/-- A code `c` belongs to `finiteDomSet` if and only if `c.domSet (α := ℕ)` is finite. -/
theorem mem_finiteDomSet_iff_domSet_finite {c : Code} :
    c ∈ finiteDomSet ↔ (c.domSet (α := ℕ)).Finite := by
  have heq : c.domSet (α := ℕ) = (c.eval : ℕ →. ℕ).Dom := by
    ext x; simp [PFun.mem_dom, Part.dom_iff_mem]
  rw [heq, mem_finiteDomSet]

/-- Presentation of `finiteDomSet` as the index set of finite-domain partial functions. -/
theorem finiteDomSet_eq_indexSet : finiteDomSet = indexSet {f : ℕ →. ℕ | f.Dom.Finite} :=
  Set.ext fun c ↦ by simp

/-- The finite-domain set `finiteDomSet` is extensional. -/
theorem isExtensional_finiteDomSet : IsExtensional finiteDomSet :=
  finiteDomSet_eq_indexSet ▸ isExtensional_indexSet _

/-! ### The Rice–Shapiro theorem -/

private theorem exists_computable_code_eval_rfindOpt
    {step : (Code × ℕ) × ℕ → Option ℕ} (hstep : _root_.Primrec step) :
    ∃ r : Code → Code,
      Computable r ∧ ∀ d x, (r d).eval x = Nat.rfindOpt fun s ↦ step ((d, x), s) := by
  have hcomp : Computable₂ fun (n : ℕ) (s : ℕ) ↦ step ((ofNat Code n.unpair.1, n.unpair.2), s) :=
    hstep.to_comp.comp
      ((((Computable.ofNat Code).comp (Computable.fst.comp
          (Computable.unpair.comp Computable.fst))).pair
        (Computable.snd.comp (Computable.unpair.comp Computable.fst))).pair Computable.snd)
  obtain ⟨cM, hcM⟩ := exists_code.1 (_root_.Partrec.nat_iff.1 (_root_.Partrec.rfindOpt hcomp))
  refine ⟨fun d ↦ curry cM (encode d),
    (primrec₂_curry.comp (_root_.Primrec.const cM) _root_.Primrec.encode).to_comp, fun d x ↦ ?_⟩
  rw [eval_curry, hcM]; simp

private theorem primrec_evaln_self_isSome :
    _root_.Primrec fun w : (Code × ℕ) × ℕ ↦ (evaln w.2 w.1.1 (encode w.1.1)).isSome :=
  _root_.Primrec.option_isSome.comp <| primrec_evaln.comp
    ((_root_.Primrec.snd.pair (_root_.Primrec.fst.comp _root_.Primrec.fst)).pair
      (_root_.Primrec.encode.comp (_root_.Primrec.fst.comp _root_.Primrec.fst)))

private theorem primrec_evaln_const (c : Code) :
    _root_.Primrec fun w : (Code × ℕ) × ℕ ↦ evaln w.2 c w.1.2 :=
  primrec_evaln.comp ((_root_.Primrec.snd.pair (_root_.Primrec.const c)).pair
    (_root_.Primrec.snd.comp _root_.Primrec.fst))

private theorem evaln_eq_none_of_notMem_haltingSet {d : Code} (hd : d ∉ haltingSet) (s : ℕ) :
    evaln s d (encode d) = Option.none := by
  cases heq : evaln s d (encode d) with
  | none => rfl
  | some z => exact (hd (mem_haltingSet.2 (Part.dom_iff_mem.2 ⟨z, evaln_sound heq⟩))).elim

/-- **Rice–Shapiro theorem (upward monotonicity).** If `C` has a computably enumerable index set
`indexSet C`, and `θ, f : ℕ →. ℕ` are partial recursive functions with `θ.IsSubfun f` and
`θ ∈ C`, then `f ∈ C`. -/
theorem rice_shapiro_mono {C : Set (ℕ →. ℕ)} (hC : REPred (· ∈ indexSet C))
    {θ f : ℕ →. ℕ} (hθ : Nat.Partrec θ) (hf : Nat.Partrec f)
    (hsub : θ.IsSubfun f) (hθC : θ ∈ C) : f ∈ C := by
  by_contra hfC
  obtain ⟨cθ, hcθ⟩ := exists_code.1 hθ
  obtain ⟨cf, hcf⟩ := exists_code.1 hf
  let step : (Code × ℕ) × ℕ → Option ℕ := fun w ↦
    evaln w.2 cθ w.1.2 <|>
      bif (evaln w.2 w.1.1 (encode w.1.1)).isSome then evaln w.2 cf w.1.2 else Option.none
  have hstep : _root_.Primrec step := _root_.Primrec.option_orElse.comp (primrec_evaln_const cθ)
    (_root_.Primrec.cond primrec_evaln_self_isSome (primrec_evaln_const cf)
      (_root_.Primrec.const Option.none))
  obtain ⟨r, hr, heval⟩ := exists_computable_code_eval_rfindOpt hstep
  have hsub_f : ∀ (d : Code) (x y : ℕ), y ∈ (r d).eval x → y ∈ f x := by
    intro d x y hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (heval d x ▸ hy)
    simp only [step, Option.mem_def, Option.orElse_eq_some] at hs
    rcases hs with hsθ | ⟨-, hsf⟩
    · exact hsub x y (hcθ ▸ evaln_sound hsθ)
    · cases hcond : (evaln s d (encode d)).isSome
      · simp [hcond] at hsf
      · simp only [hcond, Bool.cond_true] at hsf; exact hcf ▸ evaln_sound hsf
  have hred : (· ∈ haltingSet) ≤₀ fun c ↦ c ∉ indexSet C := by
    refine ⟨r, hr, fun d ↦ ?_⟩
    by_cases hd : d ∈ haltingSet
    · suffices (r d).eval = f by simp [hd, this, hfC]
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 (mem_haltingSet.1 hd)
      obtain ⟨s₀, hs₀⟩ := evaln_complete.1 hz
      refine PFun.ext fun x y ↦ ⟨hsub_f d x y, fun hy ↦ ?_⟩
      obtain ⟨s₁, hs₁⟩ := evaln_complete.1 (hcf.symm ▸ hy)
      have hz' : z ∈ evaln (max s₀ s₁) d (encode d) := evaln_mono (le_max_left s₀ s₁) hs₀
      have hy' : y ∈ evaln (max s₀ s₁) cf x := evaln_mono (le_max_right s₀ s₁) hs₁
      have hdom : ((r d).eval x).Dom := by
        rw [heval, Nat.rfindOpt_dom]
        refine ⟨max s₀ s₁, ?_⟩
        cases hθs : evaln (max s₀ s₁) cθ x with
        | none =>
          exact ⟨y, by simp [step, hθs, Option.isSome_iff_exists.2 ⟨z, hz'⟩, Option.mem_def.1 hy']⟩
        | some u => exact ⟨u, by simp [step, hθs]⟩
      exact Part.mem_unique hy (hsub_f d x _ (Part.get_mem hdom)) ▸ Part.get_mem hdom
    · suffices (r d).eval = θ by simp [hd, this, hθC]
      funext x
      have hnone : ∀ s, (evaln s d (encode d)).isSome = false := fun s ↦ by
        rw [evaln_eq_none_of_notMem_haltingSet hd s]; rfl
      have hor : ∀ o : Option ℕ, (o <|> Option.none) = o := fun o ↦ by cases o <;> rfl
      simp only [heval, step, hnone, Bool.cond_false, hor, ← eval_eq_rfindOpt, hcθ]
  have hre_not : REPred fun d ↦ d ∉ haltingSet := by
    classical
    exact REPred.of_manyOneReducible hred.compl (hC.of_eq fun c ↦ not_not.symm)
  exact isOneOneComplete_haltingSet.isManyOneComplete.not_rePred_not hre_not

private theorem finite_Iio_nat (B : ℕ) : {x : ℕ | x < B}.Finite := by
  induction B with
  | zero => simp
  | succ B ih =>
    refine (ih.insert B).subset fun x hx ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
    · exact Set.mem_insert_of_mem B hlt
    · exact Set.mem_insert x _

/-- **Rice–Shapiro theorem (finite compactness).** If `C` has a computably enumerable index set
`indexSet C`, and `f : ℕ →. ℕ` is partial recursive with `f ∈ C`, then there exists a
finite-domain partial function `θ : ℕ →. ℕ` such that `θ.IsSubfun f` and `θ ∈ C`. -/
theorem rice_shapiro_compact {C : Set (ℕ →. ℕ)} (hC : REPred (· ∈ indexSet C))
    {f : ℕ →. ℕ} (hf : Nat.Partrec f) (hfC : f ∈ C) :
    ∃ θ : ℕ →. ℕ, θ.IsSubfun f ∧ θ.Dom.Finite ∧ θ ∈ C := by
  by_contra hno
  obtain ⟨cf, hcf⟩ := exists_code.1 hf
  let stepN : (Code × ℕ) × ℕ → Option ℕ := fun w ↦
    bif (evaln w.2 w.1.1 (encode w.1.1)).isSome then Option.none else evaln w.2 cf w.1.2
  obtain ⟨q, hq, heval⟩ := exists_computable_code_eval_rfindOpt (step := stepN)
    (_root_.Primrec.cond primrec_evaln_self_isSome (_root_.Primrec.const Option.none)
      (primrec_evaln_const cf))
  have hred : (fun d ↦ d ∉ haltingSet) ≤₀ (· ∈ indexSet C) := by
    refine ⟨q, hq, fun d ↦ ?_⟩
    by_cases hd : d ∈ haltingSet
    · suffices q d ∉ indexSet C by simp [hd, this]
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 (mem_haltingSet.1 hd)
      obtain ⟨s₀, hs₀⟩ := evaln_complete.1 hz
      have hsub : (q d).eval.IsSubfun f := by
        intro x y hy
        obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (heval d x ▸ hy)
        cases hcond : (evaln s d (encode d)).isSome
        · simp only [stepN, hcond, Bool.cond_false] at hs; exact hcf ▸ evaln_sound hs
        · simp [stepN, hcond] at hs
      have hfin : (q d).eval.Dom.Finite := by
        refine (finite_Iio_nat s₀).subset fun x hx ↦ ?_
        obtain ⟨y, hy⟩ := (PFun.mem_dom _ x).1 hx
        obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (heval d x ▸ hy)
        cases hcond : (evaln s d (encode d)).isSome
        · simp only [stepN, hcond, Bool.cond_false] at hs
          exact (evaln_bound hs).trans <| not_le.1 fun hle ↦
            Bool.false_ne_true (hcond.symm.trans
              (Option.isSome_iff_exists.2 ⟨z, evaln_mono hle hs₀⟩))
        · simp [stepN, hcond] at hs
      exact fun hmem ↦ hno ⟨(q d).eval, hsub, hfin, mem_indexSet.1 hmem⟩
    · suffices (q d).eval = f by simp [hd, this, hfC]
      funext x
      have hnone : ∀ s, (evaln s d (encode d)).isSome = false := fun s ↦ by
        rw [evaln_eq_none_of_notMem_haltingSet hd s]; rfl
      simp only [heval, stepN, hnone, Bool.cond_false, ← eval_eq_rfindOpt, hcf]
  exact isOneOneComplete_haltingSet.isManyOneComplete.not_rePred_not
    (REPred.of_manyOneReducible hred hC)

/-- **Rice–Shapiro characterization.** For any class `C : Set (ℕ →. ℕ)` with computably enumerable
index set `indexSet C` and any partial recursive function `f : ℕ →. ℕ`, `f ∈ C` holds if and only
if `f` extends some finite-domain partial function `θ ∈ C`. -/
theorem mem_iff_exists_finite_subfun_of_rePred_indexSet {C : Set (ℕ →. ℕ)}
    (hC : REPred (· ∈ indexSet C)) {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    f ∈ C ↔ ∃ θ : ℕ →. ℕ, θ.IsSubfun f ∧ θ.Dom.Finite ∧ θ ∈ C := by
  refine ⟨rice_shapiro_compact hC hf, ?_⟩
  rintro ⟨θ, hsub, hfin, hθC⟩
  exact rice_shapiro_mono (θ := θ) hC (.of_dom_finite hfin) hf hsub hθC

/-- **Recovery of Rice's theorem from Rice–Shapiro.** If `indexSet C` is computable, then either
`indexSet C = ∅` or `indexSet C = Set.univ`. -/
theorem indexSet_eq_empty_or_univ_of_computablePred {C : Set (ℕ →. ℕ)}
    (hC : ComputablePred (· ∈ indexSet C)) :
    indexSet C = ∅ ∨ indexSet C = Set.univ := by
  let f₀ : ℕ →. ℕ := fun _ ↦ Part.none
  by_cases hf₀ : f₀ ∈ C
  · exact Or.inr <| Set.eq_univ_of_forall fun c ↦ mem_indexSet.2 <|
      rice_shapiro_mono hC.to_re Nat.Partrec.none (exists_code.2 ⟨c, rfl⟩)
        (PFun.none_isSubfun c.eval) hf₀
  · have hCc : REPred (· ∈ indexSet Cᶜ) := hC.not.to_re.of_eq fun c ↦ by simp
    exact Or.inl <| Set.eq_empty_of_forall_notMem fun c hc ↦
      rice_shapiro_mono hCc Nat.Partrec.none (exists_code.2 ⟨c, rfl⟩)
        (PFun.none_isSubfun c.eval) hf₀ (mem_indexSet.1 hc)

/-! ### Non-enumerability consequences for `emptyDomSet`, `totalSet`, and `finiteDomSet` -/

/-- `Code.emptyDomSet` belongs to the unrelativized universal class `Π⁰₁`. -/
theorem isPi_one_emptyDomSet : IsPi ∅ 1 (· ∈ emptyDomSet) := by
  refine isSigma_not_iff.1 <|
    (isSigma_one_empty_iff_rePred.2 isOneOneComplete_nonemptyDomSet.rePred).of_eq fun c ↦ ?_
  rw [emptyDomSet_eq_compl_nonemptyDomSet]; simp

/-- `Code.emptyDomSet` is one-one equivalent to `haltingSetᶜ`. -/
theorem oneOneEquiv_emptyDomSet_compl_haltingSet :
    OneOneEquiv (· ∈ emptyDomSet) (· ∈ haltingSetᶜ) := by
  have heq : (· ∈ emptyDomSet) = fun c ↦ c ∉ nonemptyDomSet :=
    funext fun c ↦ propext (by simp [emptyDomSet_eq_compl_nonemptyDomSet])
  exact heq ▸ oneOneEquiv_haltingSet_nonemptyDomSet.symm.compl

/-- **Universe-polymorphic `Π⁰₁` one-one completeness of `emptyDomSet`.** Every `Π⁰₁` predicate
`p` on any primitive-codable carrier `α` reduces one-one to `emptyDomSet`. -/
theorem oneOneReducible_emptyDomSet_of_isPi_one {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : IsPi ∅ 1 p) : p ≤₁ (· ∈ emptyDomSet) := by
  classical
  have hre : REPred fun a ↦ ¬ p a := isSigma_one_empty_iff_rePred.1 (isSigma_not_iff.2 hp)
  obtain ⟨f, hf, hinj, hiff⟩ := (isOneOneComplete_nonemptyDomSet.oneOneReducible hre).compl
  refine ⟨f, hf, hinj, fun a ↦ ?_⟩
  have ha : ¬¬p a ↔ f a ∉ nonemptyDomSet := hiff a
  change p a ↔ f a ∈ emptyDomSet
  rw [emptyDomSet_eq_compl_nonemptyDomSet, Set.mem_compl_iff, ← ha, not_not]

/-- `Code.emptyDomSet` is not computably enumerable. -/
theorem not_rePred_emptyDomSet : ¬ REPred (· ∈ emptyDomSet) := fun hre ↦
  isOneOneComplete_nonemptyDomSet.isManyOneComplete.not_rePred_not <| hre.of_eq fun c ↦ by
    rw [emptyDomSet_eq_compl_nonemptyDomSet, Set.mem_compl_iff]

/-- `Code.emptyDomSet` does not belong to `Σ⁰₁`. -/
theorem not_isSigma_one_emptyDomSet : ¬ IsSigma ∅ 1 (· ∈ emptyDomSet) :=
  mt isSigma_one_empty_iff_rePred.1 not_rePred_emptyDomSet

/-- `Code.totalSet` is not computably enumerable. -/
theorem not_rePred_totalSet : ¬ REPred (· ∈ totalSet) := by
  intro hre
  rw [totalSet_eq_indexSet] at hre
  obtain ⟨θ, -, hfin, htot⟩ := rice_shapiro_compact hre (exists_code.2 ⟨Code.zero, rfl⟩)
    (fun x ↦ by simp [eval_zero])
  have huniv : θ.Dom = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (PFun.mem_dom θ x).2 (Part.dom_iff_mem.1 (htot x))
  exact Set.infinite_univ (huniv ▸ hfin)

/-- The complement `Code.totalSetᶜ` is not computably enumerable. -/
theorem not_rePred_compl_totalSet : ¬ REPred (· ∈ totalSetᶜ) := by
  intro hre
  have hre' : REPred (· ∈ indexSet {f : ℕ →. ℕ | ∀ x : ℕ, (f x).Dom}ᶜ) :=
    hre.of_eq fun c ↦ by rw [totalSet_eq_indexSet]; simp
  exact rice_shapiro_mono hre' Nat.Partrec.none (exists_code.2 ⟨Code.zero, rfl⟩)
    (PFun.none_isSubfun Code.zero.eval) (fun h ↦ by simpa using h 0)
    (fun x ↦ by simp [eval_zero])

/-- `Code.totalSet` does not belong to `Σ⁰₁`. -/
theorem not_isSigma_one_totalSet : ¬ IsSigma ∅ 1 (· ∈ totalSet) :=
  mt isSigma_one_empty_iff_rePred.1 not_rePred_totalSet

/-- `Code.totalSet` does not belong to `Π⁰₁`. -/
theorem not_isPi_one_totalSet : ¬ IsPi ∅ 1 (· ∈ totalSet) :=
  fun hpi ↦ not_rePred_compl_totalSet (isSigma_one_empty_iff_rePred.1 (isSigma_not_iff.2 hpi))

/-- `Code.finiteDomSet` is not computably enumerable. -/
theorem not_rePred_finiteDomSet : ¬ REPred (· ∈ finiteDomSet) := by
  intro hre
  rw [finiteDomSet_eq_indexSet] at hre
  have hnone_fin : (PFun.Dom (fun _ : ℕ ↦ (Part.none : Part ℕ))).Finite := by
    have hempty : PFun.Dom (fun _ : ℕ ↦ (Part.none : Part ℕ)) = ∅ := by ext x; simp
    exact hempty ▸ Set.finite_empty
  exact not_dom_eval_zero_finite
    (rice_shapiro_mono hre Nat.Partrec.none (exists_code.2 ⟨Code.zero, rfl⟩)
      (PFun.none_isSubfun Code.zero.eval) hnone_fin)

/-- The complement `Code.finiteDomSetᶜ` is not computably enumerable. -/
theorem not_rePred_compl_finiteDomSet : ¬ REPred (· ∈ finiteDomSetᶜ) := by
  intro hre
  have hre' : REPred (· ∈ indexSet {f : ℕ →. ℕ | f.Dom.Finite}ᶜ) :=
    hre.of_eq fun c ↦ by rw [finiteDomSet_eq_indexSet]; simp
  have hzero_inf : Code.zero.eval ∈ {f : ℕ →. ℕ | f.Dom.Finite}ᶜ := not_dom_eval_zero_finite
  obtain ⟨θ, -, hfin, hnfin⟩ :=
    rice_shapiro_compact hre' (exists_code.2 ⟨Code.zero, rfl⟩) hzero_inf
  exact hnfin hfin

/-- `Code.finiteDomSet` does not belong to `Σ⁰₁`. -/
theorem not_isSigma_one_finiteDomSet : ¬ IsSigma ∅ 1 (· ∈ finiteDomSet) :=
  mt isSigma_one_empty_iff_rePred.1 not_rePred_finiteDomSet

/-- `Code.finiteDomSet` does not belong to `Π⁰₁`. -/
theorem not_isPi_one_finiteDomSet : ¬ IsPi ∅ 1 (· ∈ finiteDomSet) := fun hpi ↦
  not_rePred_compl_finiteDomSet (isSigma_one_empty_iff_rePred.1 (isSigma_not_iff.2 hpi))

/-! ### Second-level arithmetical completeness of `totalSet` and `finiteDomSet` -/

/-- Any computably enumerable binary relation `R : α → ℕ → Prop` on a primitive-codable carrier
`α` is uniformly represented by the domains of an injective computable family `g : α → Code`. -/
theorem exists_injective_computable_dom_iff {α : Type*} [Primcodable α] {R : α → ℕ → Prop}
    (hR : REPred fun p : α × ℕ ↦ R p.1 p.2) :
    ∃ g : α → Code, Computable g ∧ Function.Injective g ∧ ∀ a x, ((g a).eval x).Dom ↔ R a x := by
  have hW : REPred (· ∈ {p : α × ℕ | R p.1 p.2}) := hR
  obtain ⟨c₀, hc₀⟩ := rePred_iff_exists_domSet.1 hW
  let f₀ : α → Code := fun a ↦ curry c₀ (encode a)
  have hf₀ : Computable f₀ :=
    (primrec₂_curry.comp (_root_.Primrec.const c₀) _root_.Primrec.encode).to_comp
  obtain ⟨g, hg, hinj, heval⟩ := exists_injective_eval_eq hf₀
  refine ⟨g, hg, hinj, fun a x ↦ ?_⟩
  have hmem : (a, x) ∈ c₀.domSet ↔ R a x := by simpa using Set.ext_iff.1 hc₀ (a, x)
  rw [heval a]; simpa [f₀] using hmem

/-- `Code.totalSet` belongs to the unrelativized second universal class `Π⁰₂`. -/
theorem isPi_two_totalSet : IsPi ∅ 2 (· ∈ totalSet) :=
  isPi_succ_iff.2 ⟨fun p ↦ p ∈ pairedHaltingSet,
    isSigma_one_empty_iff_rePred.2 isOneOneComplete_pairedHaltingSet.rePred, fun c ↦ by simp⟩

/-- **Universe-polymorphic `Π⁰₂` one-one completeness of `totalSet`.** Every `Π⁰₂` predicate
`p` on any primitive-codable carrier `α` reduces one-one to `totalSet`. -/
theorem oneOneReducible_totalSet_of_isPi_two {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : IsPi ∅ 2 p) : p ≤₁ (· ∈ totalSet) := by
  obtain ⟨q, hq, hpq⟩ := isPi_succ_iff.1 hp
  have hre : REPred fun z : α × ℕ ↦ q (z.1, z.2) :=
    (isSigma_one_empty_iff_rePred.1 hq).of_eq fun _ ↦ Iff.rfl
  obtain ⟨g, hg, hinj, hdom⟩ := exists_injective_computable_dom_iff (R := fun a x ↦ q (a, x)) hre
  exact ⟨g, hg, hinj, fun a ↦ (hpq a).trans <| forall_congr' fun x ↦ (hdom a x).symm⟩

/-- **Strictness of `totalSet` at level `2`.** `Code.totalSet` does not belong to `Σ⁰₂`. -/
theorem not_isSigma_two_totalSet : ¬ IsSigma ∅ 2 (· ∈ totalSet) := by
  intro htot
  let diag : Code → Code := fun c ↦ curry c (encode c)
  have hdiag : ComputableIn {(∅ : Set ℕ).oracle} diag :=
    (primrec₂_curry.comp _root_.Primrec.id _root_.Primrec.encode).computableIn
  have hP : IsSigma ∅ 2 fun c : Code ↦ ∀ x : ℕ, (c.eval (Nat.pair (encode c) x)).Dom :=
    (htot.preimage hdiag).of_eq fun c ↦ by simp [diag]
  obtain ⟨q₁, hq₁, hPq₁⟩ := isSigma_succ_iff.1 hP
  obtain ⟨q₀, hq₀, hq₁₀⟩ := isPi_succ_iff.1 hq₁
  obtain ⟨b, hb, hbq₀⟩ := isSigma_zero_iff.1 hq₀
  have hrec := hb.recursiveIn
  rw [Set.oracle_empty] at hrec
  have hb_comp : Computable b := hrec.partrec_of_const
  let qSearch : Code → ℕ → (ℕ →. Bool) := fun c x s ↦ Part.some (!b ((c, x), s))
  have hsearch : _root_.Partrec fun n : ℕ ↦
      Nat.rfind (qSearch (ofNat Code n.unpair.1) n.unpair.2) :=
    _root_.Partrec.rfind <|
      (_root_.Primrec.not.to_comp.comp <| hb_comp.comp <|
        (((Computable.ofNat Code).comp (Computable.fst.comp
            (Computable.unpair.comp Computable.fst))).pair
          (Computable.snd.comp (Computable.unpair.comp Computable.fst))).pair
        Computable.snd).partrec
  obtain ⟨cStar, hcStar⟩ := exists_code.1 (_root_.Partrec.nat_iff.1 hsearch)
  have hdom : ∀ x : ℕ,
      (cStar.eval (Nat.pair (encode cStar) x)).Dom ↔ ¬ ∀ s : ℕ, b ((cStar, x), s) = true := by
    intro x
    have heq : cStar.eval (Nat.pair (encode cStar) x) = Nat.rfind (qSearch cStar x) := by
      simpa using congrFun hcStar (Nat.pair (encode cStar) x)
    rw [heq, Nat.rfind_dom]
    simp only [qSearch, Part.mem_some_iff]
    constructor
    · rintro ⟨s, hs, -⟩ hall; rw [hall s] at hs; cases hs
    · intro hnot
      obtain ⟨s, hs⟩ := not_forall.1 hnot
      refine ⟨s, ?_, fun _ ↦ trivial⟩
      cases hb_eq : b ((cStar, x), s)
      · rfl
      · exact (hs hb_eq).elim
  have hiff : (∀ x : ℕ, ¬ ∀ s : ℕ, b ((cStar, x), s) = true) ↔
      ∃ x : ℕ, ∀ s : ℕ, b ((cStar, x), s) = true :=
    (forall_congr' fun x ↦ (hdom x).symm).trans <| (hPq₁ cStar).trans <|
      exists_congr fun x ↦ (hq₁₀ (cStar, x)).trans (forall_congr' fun s ↦ (hbq₀ _).symm)
  by_cases hall : ∀ x : ℕ, ¬ ∀ s : ℕ, b ((cStar, x), s) = true
  · obtain ⟨x, hx⟩ := hiff.1 hall; exact hall x hx
  · exact hall fun x hx ↦ hall (hiff.2 ⟨x, hx⟩)

private theorem finset_exists_bound (F : Finset ℕ) : ∃ B : ℕ, ∀ x ∈ F, x < B := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (a + 1) B, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact (Nat.lt_succ_self x).trans_le (le_max_left _ _)
    · exact (hB x hxs).trans_le (le_max_right _ _)

private theorem finite_set_nat_iff_exists_bound {S : Set ℕ} :
    S.Finite ↔ ∃ B : ℕ, ∀ x ∈ S, x < B :=
  ⟨fun hS ↦ let ⟨B, hB⟩ := finset_exists_bound hS.toFinset
    ⟨B, fun x hx ↦ hB x (hS.mem_toFinset.2 hx)⟩,
   fun ⟨B, hB⟩ ↦ (finite_Iio_nat B).subset hB⟩

/-- `Code.finiteDomSet` belongs to the unrelativized second existential class `Σ⁰₂`. -/
theorem isSigma_two_finiteDomSet : IsSigma ∅ 2 (· ∈ finiteDomSet) := by
  let matrix : (Code × ℕ) × ℕ → Bool := fun w ↦
    !(evaln w.2.unpair.2 w.1.1 w.2.unpair.1).isSome || decide (w.2.unpair.1 < w.1.2)
  have h_evaln : _root_.Primrec fun w : (Code × ℕ) × ℕ ↦
      (evaln w.2.unpair.2 w.1.1 w.2.unpair.1).isSome :=
    _root_.Primrec.option_isSome.comp <| primrec_evaln.comp
      (((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)).pair
          (_root_.Primrec.fst.comp _root_.Primrec.fst)).pair
        (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)))
  have h_lt : _root_.Primrec fun w : (Code × ℕ) × ℕ ↦ decide (w.2.unpair.1 < w.1.2) :=
    _root_.Primrec.nat_lt.decide.comp
      (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd))
      (_root_.Primrec.snd.comp _root_.Primrec.fst)
  have hmatrix : _root_.Primrec matrix :=
    _root_.Primrec.or.comp (_root_.Primrec.not.comp h_evaln) h_lt
  have hq₀ : IsSigma ∅ 0 fun w : (Code × ℕ) × ℕ ↦ matrix w = true :=
    isSigma_zero_iff.2 ⟨matrix, hmatrix.computableIn, fun _ ↦ Iff.rfl⟩
  have hq₁ : IsPi ∅ 1 fun p : Code × ℕ ↦ ∀ n : ℕ, matrix (p, n) = true :=
    isPi_succ_iff.2 ⟨fun w ↦ matrix w = true, hq₀, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨fun p ↦ ∀ n : ℕ, matrix (p, n) = true, hq₁, fun c ↦ ?_⟩
  rw [mem_finiteDomSet, finite_set_nat_iff_exists_bound]
  refine exists_congr fun B ↦ ⟨fun hB n ↦ ?_, fun hB x hx ↦ ?_⟩
  · simp only [matrix, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    cases his : (evaln n.unpair.2 c n.unpair.1).isSome
    · exact Or.inl rfl
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 his
      exact Or.inr (hB n.unpair.1 ((PFun.mem_dom _ _).2 ⟨y, evaln_sound hy⟩))
  · obtain ⟨y, hy⟩ := (PFun.mem_dom _ _).1 hx
    obtain ⟨s, hs⟩ := evaln_complete.1 hy
    have hn := hB (Nat.pair x s)
    have his : (evaln s c x).isSome = true := Option.isSome_iff_exists.2 ⟨y, hs⟩
    dsimp only [matrix] at hn; rw [Nat.unpair_pair, his] at hn; simpa using hn

private theorem exists_stage_forall_lt_isSome {c : Code} (k : ℕ) :
    (∀ m < k, (c.eval m).Dom) → ∃ s : ℕ, ∀ m < k, (evaln s c m).isSome = true := by
  induction k with
  | zero => exact fun _ ↦ ⟨0, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨s₁, hs₁⟩ := ih fun m hm ↦ hk m (Nat.lt_succ_of_lt hm)
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (hk k (Nat.lt_succ_self k))
    obtain ⟨s₂, hs₂⟩ := evaln_complete.1 hy
    refine ⟨max s₁ s₂, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hs₁ m hlt)
      exact Option.isSome_iff_exists.2 ⟨z, evaln_mono (le_max_left s₁ s₂) hz⟩
    · exact Option.isSome_iff_exists.2 ⟨y, evaln_mono (le_max_right s₁ s₂) hs₂⟩

/-- `Code.totalSetᶜ` (non-totality) and `Code.finiteDomSet` are one-one equivalent. -/
theorem oneOneEquiv_compl_totalSet_finiteDomSet :
    OneOneEquiv (· ∈ totalSetᶜ) (· ∈ finiteDomSet) := by
  refine ⟨?_, ?_⟩
  · have hbad_prim : _root_.Primrec fun q : (Code × ℕ) × ℕ ↦ !(evaln q.1.2 q.1.1 q.2).isSome :=
      _root_.Primrec.not.comp <| _root_.Primrec.option_isSome.comp <| primrec_evaln.comp
        (((_root_.Primrec.snd.comp _root_.Primrec.fst).pair
            (_root_.Primrec.fst.comp _root_.Primrec.fst)).pair _root_.Primrec.snd)
    have hbad : ComputablePred fun q : (Code × ℕ) × ℕ ↦
        (evaln q.1.2 q.1.1 q.2).isSome = false :=
      Computable.computablePred (hbad_prim.to_comp.of_eq fun q ↦ by
        cases (evaln q.1.2 q.1.1 q.2).isSome <;> rfl)
    have hex : ComputablePred fun q : (Code × ℕ) × ℕ ↦
        ∃ m < q.2, (evaln q.1.2 q.1.1 m).isSome = false :=
      ComputablePred.exists_lt
        (p := fun (r : Code × ℕ) (m : ℕ) ↦ (evaln r.2 r.1 m).isSome = false) hbad
    have hcheck : ComputablePred fun p : (Code × ℕ) × ℕ ↦
        ¬ ∃ m < p.1.2 + 1, (evaln p.2 p.1.1 m).isSome = false :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p ↦ ((p.1.1, p.2), p.1.2 + 1),
          ((Computable.fst.comp Computable.fst).pair Computable.snd).pair
            (_root_.Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst)),
          fun _ ↦ Iff.rfl⟩ hex.not
    have hre_prefix : REPred fun p : Code × ℕ ↦ ∀ m ≤ p.2, (p.1.eval m).Dom := by
      refine (ComputablePred.rePred_exists
        (p := fun (r : Code × ℕ) (s : ℕ) ↦
          ¬ ∃ m < r.2 + 1, (evaln s r.1 m).isSome = false) hcheck).of_eq fun p ↦ ?_
      refine ⟨fun ⟨s, hs⟩ m hm ↦ ?_, fun hall ↦ ?_⟩
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
          (Bool.ne_false_iff.1 fun hf ↦ hs ⟨m, Nat.lt_succ_of_le hm, hf⟩)
        exact Part.dom_iff_mem.2 ⟨y, evaln_sound hy⟩
      · obtain ⟨s, hs⟩ := exists_stage_forall_lt_isSome (p.2 + 1)
          fun m hm ↦ hall m (Nat.le_of_lt_succ hm)
        exact ⟨s, fun ⟨m, hm, hfalse⟩ ↦ Bool.false_ne_true (hfalse.symm.trans (hs m hm))⟩
    obtain ⟨g, hg, hinj, hdom⟩ := exists_injective_computable_dom_iff
      (R := fun (c : Code) (x : ℕ) ↦ ∀ m ≤ x, (c.eval m).Dom) hre_prefix
    refine ⟨g, hg, hinj, fun c ↦ ?_⟩
    by_cases hc : c ∈ totalSet
    · have huniv : (g c).eval.Dom = Set.univ := Set.eq_univ_of_forall fun x ↦
        (PFun.mem_dom _ x).2 (Part.dom_iff_mem.1 ((hdom c x).2 fun m _ ↦ mem_totalSet.1 hc m))
      have hnfin : g c ∉ finiteDomSet :=
        fun hfin ↦ Set.infinite_univ (huniv ▸ mem_finiteDomSet.1 hfin)
      simp [hc, hnfin]
    · obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ¬ (c.eval m₀).Dom := by simpa [mem_totalSet] using hc
      have hfin : g c ∈ finiteDomSet := mem_finiteDomSet.2 <|
        (finite_Iio_nat m₀).subset fun x hx ↦ not_le.1 fun hle ↦
          let ⟨y, hy⟩ := (PFun.mem_dom _ x).1 hx
          hm₀ ((hdom c x).1 (Part.dom_iff_mem.2 ⟨y, hy⟩) m₀ hle)
      simp [hc, hfin]
  · classical
    have hpi : IsPi ∅ 2 fun c ↦ c ∉ finiteDomSet := isPi_not_iff.2 isSigma_two_finiteDomSet
    obtain ⟨f, hf, hinj, hiff⟩ := (oneOneReducible_totalSet_of_isPi_two hpi).compl
    exact ⟨f, hf, hinj, fun c ↦ not_not.symm.trans (hiff c)⟩

/-- **Universe-polymorphic `Σ⁰₂` one-one completeness of `finiteDomSet`.** Every `Σ⁰₂` predicate
`p` on any primitive-codable carrier `α` reduces one-one to `finiteDomSet`. -/
theorem oneOneReducible_finiteDomSet_of_isSigma_two {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : IsSigma ∅ 2 p) : p ≤₁ (· ∈ finiteDomSet) := by
  classical
  have hpi : IsPi ∅ 2 fun a ↦ ¬ p a := isPi_not_iff.2 hp
  obtain ⟨f, hf, hinj, hiff⟩ := (oneOneReducible_totalSet_of_isPi_two hpi).compl
  have hcompl : p ≤₁ (· ∈ totalSetᶜ) := ⟨f, hf, hinj, fun a ↦ not_not.symm.trans (hiff a)⟩
  exact hcompl.trans oneOneEquiv_compl_totalSet_finiteDomSet.1

/-- **Strictness of `finiteDomSet` at level `2`.** `Code.finiteDomSet` is not in `Π⁰₂`. -/
theorem not_isPi_two_finiteDomSet : ¬ IsPi ∅ 2 (· ∈ finiteDomSet) := by
  intro hpi
  obtain ⟨f, hf, -, hiff⟩ := oneOneEquiv_compl_totalSet_finiteDomSet.1
  have hpi_compl : IsPi ∅ 2 (· ∈ totalSetᶜ) :=
    (hpi.preimage hf.computableIn).of_eq fun c ↦ (hiff c).symm
  have hsigma_tot : IsSigma ∅ 2 (· ∈ totalSet) := by
    classical
    exact (isSigma_not_iff.2 hpi_compl).of_eq fun c ↦ not_not
  exact not_isSigma_two_totalSet hsigma_tot

end Nat.Partrec.Code

/-! ### Non-vacuity and non-tautology witnesses -/

namespace PFun

/-- Positive strict witness on `ℕ`: distinct `θ, f : ℕ →. ℕ` with `θ.IsSubfun f`. -/
theorem exists_ne_and_isSubfun : ∃ θ f : ℕ →. ℕ, θ ≠ f ∧ θ.IsSubfun f := by
  refine ⟨fun _ ↦ Part.none, fun _ ↦ Part.some 0, fun h ↦ ?_, none_isSubfun _⟩
  have h0 := congrArg (fun g : ℕ →. ℕ ↦ (g 0).Dom) h; simp at h0

/-- Negative non-tautology witness on `ℕ`: `θ, f : ℕ →. ℕ` with `¬ θ.IsSubfun f`. -/
theorem exists_not_isSubfun : ∃ θ f : ℕ →. ℕ, ¬ θ.IsSubfun f := by
  refine ⟨fun _ ↦ Part.some 0, fun _ ↦ Part.some 1, fun h ↦ ?_⟩
  have hmem : (0 : ℕ) ∈ (Part.some 1 : Part ℕ) := h 0 0 (Part.mem_some 0); simp at hmem

end PFun

namespace Nat.Partrec.Code

/-- Positive witness for `emptyDomSet`: `Code.none ∈ emptyDomSet`. -/
theorem none_mem_emptyDomSet : Code.none ∈ emptyDomSet := by simp

/-- Negative witness for `emptyDomSet`: `Code.zero ∉ emptyDomSet`. -/
theorem zero_notMem_emptyDomSet : Code.zero ∉ emptyDomSet := by
  rw [mem_emptyDomSet_iff_forall_not_dom]; exact fun h ↦ h 0 (by simp [eval_zero])

/-- Positive witness for `totalSet`: `Code.zero ∈ totalSet`. -/
theorem zero_mem_totalSet : Code.zero ∈ totalSet := fun _ ↦ by simp [eval_zero]

/-- Negative witness for `totalSet`: `Code.none ∉ totalSet`. -/
theorem none_notMem_totalSet : Code.none ∉ totalSet := by
  rw [mem_totalSet]; exact fun h ↦ by simpa using h 0

/-- Positive witness for `finiteDomSet`: `Code.none ∈ finiteDomSet`. -/
theorem none_mem_finiteDomSet : Code.none ∈ finiteDomSet := by
  have hempty : Code.none.eval.Dom = ∅ := by ext x; simp [PFun.mem_dom]
  exact mem_finiteDomSet.2 (hempty ▸ Set.finite_empty)

/-- Negative witness for `finiteDomSet`: `Code.zero ∉ finiteDomSet`. -/
theorem zero_notMem_finiteDomSet : Code.zero ∉ finiteDomSet :=
  mt mem_finiteDomSet.1 not_dom_eval_zero_finite

/-- Nontrivial positive witness: a proper, nonempty extensional subset of `Code`. -/
theorem exists_nonempty_compl_nonempty_isExtensional :
    ∃ S : Set Code, S.Nonempty ∧ Sᶜ.Nonempty ∧ IsExtensional S :=
  ⟨totalSet, ⟨Code.zero, zero_mem_totalSet⟩, ⟨Code.none, none_notMem_totalSet⟩,
    isExtensional_totalSet⟩

/-- Negative non-tautology witness for `IsExtensional`: singleton `{Code.zero}` is not
extensional because `pad Code.zero 0` computes `Code.zero.eval` while differing from `Code.zero`. -/
theorem exists_not_isExtensional : ∃ S : Set Code, ¬ IsExtensional S := by
  refine ⟨{Code.zero}, fun h ↦ ?_⟩
  have hmem : pad Code.zero 0 ∈ ({Code.zero} : Set Code) :=
    (h (eval_pad_eq Code.zero 0).symm).1 rfl
  have hlt := encode_lt_encode_pad Code.zero 0
  rw [Set.mem_singleton_iff.1 hmem] at hlt
  exact lt_irrefl _ hlt

/-- Active Rice–Shapiro witness: a class `C : Set (ℕ →. ℕ)` with nontrivial c.e. index set and a
total partial recursive `f ∈ C` admitting a finite-domain subfunction `θ ∈ C`. -/
theorem exists_rePred_indexSet_nontrivial_finite_subfun :
    ∃ C : Set (ℕ →. ℕ),
      REPred (· ∈ indexSet C) ∧ (indexSet C).Nonempty ∧ (indexSet C)ᶜ.Nonempty ∧
        ∃ f : ℕ →. ℕ, Nat.Partrec f ∧ f ∈ C ∧
          ∃ θ : ℕ →. ℕ, θ.IsSubfun f ∧ θ.Dom.Finite ∧ θ ∈ C := by
  let C : Set (ℕ →. ℕ) := {g | ∃ x : ℕ, (g x).Dom}
  have hidx : indexSet C = nonemptyDomSet := by ext c; simp [C]
  have hre : REPred (· ∈ indexSet C) := hidx ▸ isOneOneComplete_nonemptyDomSet.rePred
  have hf_part : Nat.Partrec Code.zero.eval := exists_code.2 ⟨Code.zero, rfl⟩
  have hfC : Code.zero.eval ∈ C := ⟨0, by simp [eval_zero]⟩
  exact ⟨C, hre, ⟨Code.zero, hfC⟩, ⟨Code.none, fun ⟨x, hx⟩ ↦ by simp at hx⟩,
    Code.zero.eval, hf_part, hfC, rice_shapiro_compact hre hf_part hfC⟩

/-- Negative contrast: a class `C` with neither `indexSet C` nor `(indexSet C)ᶜ` c.e. -/
theorem exists_indexSet_not_rePred_and_not_rePred_compl :
    ∃ C : Set (ℕ →. ℕ), ¬ REPred (· ∈ indexSet C) ∧ ¬ REPred (· ∈ (indexSet C)ᶜ) :=
  ⟨{f : ℕ →. ℕ | ∀ x : ℕ, (f x).Dom},
    totalSet_eq_indexSet ▸ not_rePred_totalSet,
    congrArg Compl.compl totalSet_eq_indexSet ▸ not_rePred_compl_totalSet⟩

end Nat.Partrec.Code

end
