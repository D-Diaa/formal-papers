module

public import PaperLib.Data.PFun.KleeneScottDomain.PartialFunctionDomain
public import PaperLib.GroupTheory.Semigroup.LeftEhresmann
public import Mathlib.Data.PFun

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Part
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Operations
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Hom.Basic

/-!
# Restriction, Antidomain, Symmetric Inverse Monoid, and Conway–Elgot Iteration on `PFun`

Algebraic and fixed-point structures on `PFun` (`α →. β`) over
`PaperLib.Data.StreamSeqPFunDomain.PFunLe`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Data.OptionPFunRelTarski.pfunSubId`, `pfunDom`, `pfunAntidom`, `pfunRan`,
  `pfunAntiran`, `PFunSubId`, `pfunSubIdOrderIso`, `pfunModalDiamond`, `pfunModalBox`:
  subidentity partial maps, domain/antidomain/range/antirange restriction operators, Boolean
  algebra isomorphism `PFunSubId α ≃o Set α`, and modal operators.
* `PaperLib.Data.OptionPFunRelTarski.IsInjectivePFun`, `pfunConvInv`, `InjectivePFun`,
  `injectivePFunEquivPartialPerm`, `injectivePFunIdempotentsOrderIso`, `wagnerPrestonPFunHom`:
  symmetric inverse monoid of injective partial self-maps and Wagner–Preston embedding.
* `PaperLib.Data.OptionPFunRelTarski.pfunElgotSeq`, `pfunElgotSumElim`, `pfunElgotSumMap`,
  `IsTotalPFun`, `pfunElgotIter`: diagrammatic Kleisli composition, sum combinators, totality, and
  Bloom–Ésik Conway/Elgot iteration on `PFun`.

## Main results

* `PaperLib.Data.OptionPFunRelTarski.pfun_domainAntidomain_restrictionMonoid`: antidomain axioms
  (A1)–(A3), Cockett–Lack restriction axioms (D1)–(D4), `PFunSubId α ≃o Set α`, modal
  correspondence, `PaperLib.Semigroup.PFunMonoid` bridge, and negative right-ample witnesses.
* `PaperLib.Data.OptionPFunRelTarski.pfun_injectiveInverseSemigroup_wagnerPreston`:
  `InjectivePFun α ≃* PartialPerm α`, idempotent lattice isomorphism to `Set α`, natural order
  and two-sided ample laws, and faithful order-embedding Wagner–Preston representation.
* `PaperLib.Data.OptionPFunRelTarski.pfun_conwayElgotIteration_leastDefinedFix`: unfolding,
  `IsLeast`/Park induction, naturality, dinaturality, codiagonal, deterministic and partial
  uniformity, Bekič pairing, and countdown/divergent witnesses.

## References

* Jules Desharnais, Bernhard Möller, and Georg Struth, *Kleene algebra with domain*, ACM
  Transactions on Computational Logic (2006), `doi:10.1145/1183278.1183285`.
* J. R. B. Cockett and Stephen Lack, *Restriction categories I: categories of partial maps*,
  Theoretical Computer Science (2002), `doi:10.1016/s0304-3975(00)00382-0`.
* Mark V. Lawson, *Inverse Semigroups*, World Scientific (1998), ISBN `981-02-3316-7`,
  `doi:10.1142/3645`.
* Mario Petrich, *Inverse Semigroups*, Wiley (1984), ISBN `0-471-87545-7`.
* Calvin C. Elgot, *Monadic Computation And Iterative Algebraic Theories*, Studies in Logic and
  the Foundations of Mathematics (1975), `doi:10.1016/s0049-237x(08)71949-9`.
* Stephen L. Bloom and Zoltán Ésik, *Iteration Theories*, Springer (1993),
  `doi:10.1007/978-3-642-78034-9`.
-/

public section

namespace PaperLib.Data.OptionPFunRelTarski

open PaperLib.Data.StreamSeqPFunDomain
  (PFunLe pfunLe_def pfunLe_refl pfunLe_trans pfunLe_antisymm pfunLe_dom_subset pfunEmpty
   pfunEmpty_apply not_mem_pfunEmpty dom_pfunEmpty pfunEmpty_le pfunLe_pfunEmpty_iff
   pfunDomainOrder PFunConsistent)

universe u v w z

private lemma mem_comp_iff {α : Type u} {β : Type v} {γ : Type w} {g : β →. γ} {f : α →. β}
    {a : α} {c : γ} : c ∈ g.comp f a ↔ ∃ b, b ∈ f a ∧ c ∈ g b := Part.mem_bind_iff

/-! ### 1. Subidentities, Domain/Antidomain, Range/Antirange, and Modal Operators -/

section DomainAntidomainRestriction

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Partial identity function restricted to a subset `s : Set α`. -/
@[expose] def pfunSubId (s : Set α) : α →. α := PFun.res id s
theorem pfunSubId_mem_iff {s : Set α} {a b : α} :
    b ∈ pfunSubId s a ↔ a ∈ s ∧ a = b := by
  dsimp only [pfunSubId]; rw [PFun.mem_res, id_eq]
@[simp] theorem pfunSubId_dom (s : Set α) : (pfunSubId s).Dom = s := by
  ext a; simp only [PFun.mem_dom, pfunSubId_mem_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨a, h, rfl⟩⟩
@[simp] theorem pfunSubId_ran (s : Set α) : (pfunSubId s).ran = s := by
  ext b; simp only [PFun.ran, Set.mem_ofPred_eq, pfunSubId_mem_iff]
  exact ⟨fun ⟨_, ha, hab⟩ => hab ▸ ha, fun hb => ⟨b, hb, rfl⟩⟩
@[simp] theorem pfunSubId_univ : pfunSubId (Set.univ : Set α) = PFun.id α := by
  ext a b; simp [pfunSubId_mem_iff, eq_comm]
@[simp] theorem pfunSubId_empty : pfunSubId (∅ : Set α) = pfunEmpty α α := by
  ext a b; simp [pfunSubId_mem_iff]
@[simp] theorem pfunSubId_comp (s t : Set α) :
    (pfunSubId s).comp (pfunSubId t) = pfunSubId (s ∩ t) := by
  ext a b; rw [mem_comp_iff]; simp only [pfunSubId_mem_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨x, ⟨hat, hax⟩, hxs, hxb⟩ => ⟨⟨hax ▸ hxs, hat⟩, hax.trans hxb⟩,
    fun ⟨⟨has, hat⟩, h⟩ => ⟨a, ⟨hat, rfl⟩, has, h⟩⟩
@[simp] theorem pfunSubId_le_iff (s t : Set α) : PFunLe (pfunSubId s) (pfunSubId t) ↔ s ⊆ t := by
  rw [pfunLe_def]; refine ⟨fun h a ha => (pfunSubId_mem_iff.mp (h a a ⟨ha, rfl⟩)).1, ?_⟩
  intro h a b hb; rcases pfunSubId_mem_iff.mp hb with ⟨has, rfl⟩; exact ⟨h has, rfl⟩
theorem pfunSubId_injective : Function.Injective (pfunSubId (α := α)) := fun _ _ h => by
  have hs := congrArg PFun.Dom h; simpa only [pfunSubId_dom] using hs
@[simp] theorem pfunSubId_eq_iff (s t : Set α) : pfunSubId s = pfunSubId t ↔ s = t :=
  pfunSubId_injective.eq_iff

/-- Domain restriction operator `dom(f) = pfunSubId f.Dom`. -/
@[expose] def pfunDom (f : α →. β) : α →. α := PFun.res id f.Dom
/-- Antidomain restriction operator `a(f) = pfunSubId f.Domᶜ`. -/
@[expose] def pfunAntidom (f : α →. β) : α →. α := PFun.res id f.Domᶜ
/-- Range restriction operator `ran(f) = pfunSubId f.ran`. -/
@[expose] def pfunRan (f : α →. β) : β →. β := PFun.res id f.ran
/-- Antirange restriction operator `ar(f) = pfunSubId f.ranᶜ`. -/
@[expose] def pfunAntiran (f : α →. β) : β →. β := PFun.res id f.ranᶜ
theorem pfunDom_eq_pfunSubId (f : α →. β) : pfunDom f = pfunSubId f.Dom := rfl
theorem pfunAntidom_eq_pfunSubId (f : α →. β) : pfunAntidom f = pfunSubId f.Domᶜ := rfl
theorem pfunRan_eq_pfunSubId (f : α →. β) : pfunRan f = pfunSubId f.ran := rfl
theorem pfunAntiran_eq_pfunSubId (f : α →. β) : pfunAntiran f = pfunSubId f.ranᶜ := rfl
theorem pfunDom_mem_iff (f : α →. β) (a b : α) :
    b ∈ pfunDom f a ↔ a ∈ f.Dom ∧ a = b := pfunSubId_mem_iff
theorem pfunAntidom_mem_iff (f : α →. β) (a b : α) :
    b ∈ pfunAntidom f a ↔ a ∉ f.Dom ∧ a = b := pfunSubId_mem_iff
theorem pfunRan_mem_iff (f : α →. β) (b₁ b₂ : β) :
    b₂ ∈ pfunRan f b₁ ↔ b₁ ∈ f.ran ∧ b₁ = b₂ := pfunSubId_mem_iff
theorem pfunAntiran_mem_iff (f : α →. β) (b₁ b₂ : β) :
    b₂ ∈ pfunAntiran f b₁ ↔ b₁ ∉ f.ran ∧ b₁ = b₂ := pfunSubId_mem_iff
@[simp] theorem pfunDom_dom (f : α →. β) : (pfunDom f).Dom = f.Dom := pfunSubId_dom f.Dom
@[simp] theorem pfunAntidom_dom (f : α →. β) : (pfunAntidom f).Dom = f.Domᶜ := pfunSubId_dom _
@[simp] theorem pfunRan_dom (f : α →. β) : (pfunRan f).Dom = f.ran := pfunSubId_dom f.ran
@[simp] theorem pfunAntiran_dom (f : α →. β) : (pfunAntiran f).Dom = f.ranᶜ := pfunSubId_dom _
@[simp] theorem pfunAntidom_pfunSubId (s : Set α) : pfunAntidom (pfunSubId s) = pfunSubId sᶜ := by
  rw [pfunAntidom_eq_pfunSubId, pfunSubId_dom]
@[simp] theorem pfunDom_pfunSubId (s : Set α) : pfunDom (pfunSubId s) = pfunSubId s := by
  rw [pfunDom_eq_pfunSubId, pfunSubId_dom]

/-- A partial self-map is a subidentity iff it lies below `PFun.id α` in `PFunLe`. -/
theorem pfunSubId_iff_le_id (f : α →. α) :
    (∃ s : Set α, f = pfunSubId s) ↔ PFunLe f (PFun.id α) := by
  rw [pfunLe_def]; refine ⟨fun ⟨s, hs⟩ a b hb => ?_, fun hle => ⟨f.Dom, ?_⟩⟩
  · subst hs; rcases pfunSubId_mem_iff.mp hb with ⟨_, rfl⟩; simp
  · ext a b; rw [pfunSubId_mem_iff]; constructor
    · intro hba; have hId : b ∈ PFun.id α a := hle a b hba
      simp only [PFun.id_apply, Part.mem_some_iff] at hId
      exact ⟨(PFun.mem_dom f a).mpr ⟨b, hba⟩, hId.symm⟩
    · rintro ⟨ha, rfl⟩; rcases (PFun.mem_dom f a).mp ha with ⟨b', hb'⟩
      have hId : b' ∈ PFun.id α a := hle a b' hb'
      simp only [PFun.id_apply, Part.mem_some_iff] at hId; exact hId ▸ hb'

/-- Subidentities on `α`: partial self-maps bounded above by `PFun.id α`. -/
@[ext]
structure PFunSubId (α : Type u) where
  /-- Underlying partial self-map. -/
  toPFun : α →. α
  /-- Graph containment inside the identity. -/
  le_id : PaperLib.Data.StreamSeqPFunDomain.PFunLe toPFun (PFun.id α)

namespace PFunSubId

/-- Construct a `PFunSubId` from a subset `s : Set α`. -/
@[expose] def ofSet (s : Set α) : PFunSubId α where
  toPFun := pfunSubId s; le_id := (pfunSubId_iff_le_id (pfunSubId s)).mp ⟨s, rfl⟩

/-- Every `PFunSubId` equals `pfunSubId e.toPFun.Dom`. -/
theorem eq_ofSet_dom (e : PFunSubId α) : e.toPFun = pfunSubId e.toPFun.Dom := by
  rcases (pfunSubId_iff_le_id e.toPFun).mpr e.le_id with ⟨s, hs⟩; rw [hs, pfunSubId_dom]

@[simp] theorem toPFun_ofSet (s : Set α) : (ofSet s).toPFun = pfunSubId s := rfl
theorem dom_ofSet (s : Set α) : (ofSet s).toPFun.Dom = s := pfunSubId_dom s

/-- Boolean algebra structure on `PFunSubId α` where meet is `PFun.comp` and complement is
`pfunAntidom`. -/
instance instBooleanAlgebra : BooleanAlgebra (PFunSubId α) where
  le e f := PFunLe e.toPFun f.toPFun
  le_refl _ := pfunLe_refl _; le_trans _ _ _ := pfunLe_trans
  le_antisymm _ _ h₁ h₂ := PFunSubId.ext (pfunLe_antisymm h₁ h₂)
  sup e f := ⟨pfunSubId (e.toPFun.Dom ∪ f.toPFun.Dom), (pfunSubId_iff_le_id _).mp ⟨_, rfl⟩⟩
  le_sup_left e f := e.eq_ofSet_dom.symm ▸ (pfunSubId_le_iff _ _).mpr Set.subset_union_left
  le_sup_right e f := f.eq_ofSet_dom.symm ▸ (pfunSubId_le_iff _ _).mpr Set.subset_union_right
  sup_le e f g heg hfg := g.eq_ofSet_dom.symm ▸ (pfunSubId_le_iff _ _).mpr
    (Set.union_subset (pfunLe_dom_subset heg) (pfunLe_dom_subset hfg))
  inf e f := ⟨e.toPFun.comp f.toPFun, (pfunSubId_iff_le_id _).mp ⟨e.toPFun.Dom ∩ f.toPFun.Dom,
    by conv_lhs => rw [e.eq_ofSet_dom, f.eq_ofSet_dom, pfunSubId_comp]⟩⟩
  inf_le_left e f := by
    change PFunLe (e.toPFun.comp f.toPFun) e.toPFun
    rw [e.eq_ofSet_dom, f.eq_ofSet_dom, pfunSubId_comp, pfunSubId_le_iff]
    exact Set.inter_subset_left
  inf_le_right e f := by
    change PFunLe (e.toPFun.comp f.toPFun) f.toPFun
    rw [e.eq_ofSet_dom, f.eq_ofSet_dom, pfunSubId_comp, pfunSubId_le_iff]
    exact Set.inter_subset_right
  le_inf e f g hef heg := by
    change PFunLe e.toPFun (f.toPFun.comp g.toPFun)
    rw [e.eq_ofSet_dom, f.eq_ofSet_dom, g.eq_ofSet_dom, pfunSubId_comp, pfunSubId_le_iff]
    exact Set.subset_inter (pfunLe_dom_subset hef) (pfunLe_dom_subset heg)
  le_sup_inf e f g := by
    change PFunLe ((pfunSubId (e.toPFun.Dom ∪ f.toPFun.Dom)).comp
      (pfunSubId (e.toPFun.Dom ∪ g.toPFun.Dom)))
      (pfunSubId (e.toPFun.Dom ∪ (f.toPFun.comp g.toPFun).Dom))
    rw [pfunSubId_comp, pfunSubId_le_iff, f.eq_ofSet_dom, g.eq_ofSet_dom, pfunSubId_comp,
      pfunSubId_dom, pfunSubId_dom, pfunSubId_dom]; exact (Set.union_inter_distrib_left _ _ _).ge
  top := ⟨PFun.id α, pfunLe_refl _⟩; le_top e := e.le_id
  bot := ⟨pfunEmpty α α, pfunEmpty_le _⟩; bot_le e := pfunEmpty_le e.toPFun
  compl e := ⟨pfunAntidom e.toPFun, (pfunSubId_iff_le_id _).mp ⟨e.toPFun.Domᶜ, rfl⟩⟩
  sdiff e f := ⟨pfunSubId (e.toPFun.Dom \ f.toPFun.Dom), (pfunSubId_iff_le_id _).mp ⟨_, rfl⟩⟩
  himp e f := ⟨pfunSubId (e.toPFun.Domᶜ ∪ f.toPFun.Dom), (pfunSubId_iff_le_id _).mp ⟨_, rfl⟩⟩
  himp_eq e f := PFunSubId.ext <| by
    change pfunSubId (e.toPFun.Domᶜ ∪ f.toPFun.Dom) =
      pfunSubId (f.toPFun.Dom ∪ (pfunAntidom e.toPFun).Dom); rw [pfunAntidom_dom, Set.union_comm]
  inf_compl_le_bot e := (pfunLe_def _ _).mpr fun a b hb => by
    rcases mem_comp_iff.mp hb with ⟨x, hx, he⟩
    rcases (pfunAntidom_mem_iff e.toPFun a x).mp hx with ⟨hna, rfl⟩
    exact False.elim (hna ((PFun.mem_dom e.toPFun a).mpr ⟨b, he⟩))
  top_le_sup_compl e := (pfunLe_def _ _).mpr fun a b hb => by
    have hb' : b ∈ PFun.id α a := hb; simp only [PFun.id_apply, Part.mem_some_iff] at hb'; subst hb'
    exact pfunSubId_mem_iff.mpr ⟨by rw [pfunAntidom_dom]; exact Classical.em _, rfl⟩
  sdiff_eq e f := PFunSubId.ext <| PFun.ext fun a b => by
    change b ∈ pfunSubId (e.toPFun.Dom \ f.toPFun.Dom) a ↔
      b ∈ (e.toPFun.comp (pfunAntidom f.toPFun)) a
    rw [e.eq_ofSet_dom, pfunAntidom_eq_pfunSubId, pfunSubId_comp, pfunSubId_mem_iff,
      pfunSubId_mem_iff, Set.sdiff_eq, pfunSubId_dom]

/-- Monoid structure on `PFunSubId α` under `PFun.comp` and `PFun.id α`. -/
instance instMonoid : Monoid (PFunSubId α) where
  mul e f := e ⊓ f; one := ⊤
  mul_assoc _ _ _ := inf_assoc _ _ _; one_mul _ := top_inf_eq _; mul_one _ := inf_top_eq _

@[simp] theorem toPFun_top : (⊤ : PFunSubId α).toPFun = PFun.id α := rfl
@[simp] theorem toPFun_bot : (⊥ : PFunSubId α).toPFun = pfunEmpty α α := rfl
@[simp] theorem toPFun_inf (e f : PFunSubId α) : (e ⊓ f).toPFun = e.toPFun.comp f.toPFun := rfl
@[simp] theorem toPFun_sup (e f : PFunSubId α) :
    (e ⊔ f).toPFun = pfunSubId (e.toPFun.Dom ∪ f.toPFun.Dom) := rfl
@[simp] theorem toPFun_compl (e : PFunSubId α) : (eᶜ).toPFun = pfunAntidom e.toPFun := rfl
@[simp] theorem toPFun_mul (e f : PFunSubId α) : (e * f).toPFun = e.toPFun.comp f.toPFun := rfl
@[simp] theorem toPFun_one : (1 : PFunSubId α).toPFun = PFun.id α := rfl
theorem le_iff_pfunLe (e f : PFunSubId α) : e ≤ f ↔ PFunLe e.toPFun f.toPFun := Iff.rfl

end PFunSubId

/-- Order isomorphism `PFunSubId α ≃o Set α` (Boolean isomorphism of subidentities). -/
noncomputable def pfunSubIdOrderIso (α : Type u) : PFunSubId α ≃o Set α where
  toFun e := e.toPFun.Dom; invFun s := PFunSubId.ofSet s
  left_inv e := PFunSubId.ext e.eq_ofSet_dom.symm; right_inv s := pfunSubId_dom s
  map_rel_iff' {e f} := by
    change e.toPFun.Dom ⊆ f.toPFun.Dom ↔ PFunLe e.toPFun f.toPFun
    have he := e.eq_ofSet_dom; have hf := f.eq_ofSet_dom; conv_rhs => rw [he, hf, pfunSubId_le_iff]

@[simp] theorem pfunSubIdOrderIso_apply (e : PFunSubId α) :
    pfunSubIdOrderIso α e = e.toPFun.Dom := by
  dsimp only [pfunSubIdOrderIso]; rfl
@[simp] theorem pfunSubIdOrderIso_symm_apply (s : Set α) :
    (pfunSubIdOrderIso α).symm s = PFunSubId.ofSet s := by
  dsimp only [pfunSubIdOrderIso]; rfl

/-! #### Antidomain Laws (A1)–(A3) and Cockett–Lack Restriction Laws (D1)–(D4) -/

/-- Desharnais–Struth–Möller axiom `(A1)`: `f ∘ a(f) = ⊥`. -/
@[simp] theorem pfunAntidom_comp_self (f : α →. β) : f.comp (pfunAntidom f) = pfunEmpty α β := by
  ext a b; rw [mem_comp_iff]; simp only [pfunAntidom_mem_iff, not_mem_pfunEmpty, iff_false,
    not_exists, not_and]; rintro x ⟨hna, rfl⟩ hbx; exact hna ((PFun.mem_dom f a).mpr ⟨b, hbx⟩)

/-- Desharnais–Struth–Möller axiom `(A2)`: `a(g ∘ f) = a(a(a(g)) ∘ f)`. -/
theorem pfunAntidom_comp (g : β →. γ) (f : α →. β) :
    pfunAntidom (g.comp f) = pfunAntidom ((pfunAntidom (pfunAntidom g)).comp f) := by
  ext a a'; simp only [pfunAntidom_mem_iff, PFun.dom_comp, PFun.mem_preimage, pfunAntidom_dom,
    Set.mem_compl_iff, not_not]

/-- Desharnais–Struth–Möller axiom `(A3)`: `a(a(f)) = dom(f)`. -/
@[simp] theorem pfunAntidom_antidom (f : α →. β) : pfunAntidom (pfunAntidom f) = pfunDom f := by
  ext a a'; simp only [pfunAntidom_mem_iff, pfunAntidom_dom, Set.mem_compl_iff, not_not,
    pfunDom_mem_iff]

@[simp] theorem pfunAntidom_comp_dom (f : α →. β) :
    (pfunAntidom f).comp (pfunDom f) = pfunEmpty α α := by
  rw [pfunAntidom_eq_pfunSubId, pfunDom_eq_pfunSubId, pfunSubId_comp, Set.compl_inter_self,
    pfunSubId_empty]
@[simp] theorem pfunDom_comp_antidom (f : α →. β) :
    (pfunDom f).comp (pfunAntidom f) = pfunEmpty α α := by
  rw [pfunDom_eq_pfunSubId, pfunAntidom_eq_pfunSubId, pfunSubId_comp, Set.inter_compl_self,
    pfunSubId_empty]
@[simp] theorem pfunAntidom_empty : pfunAntidom (pfunEmpty α β) = PFun.id α := by
  rw [pfunAntidom_eq_pfunSubId, dom_pfunEmpty, Set.compl_empty, pfunSubId_univ]
@[simp] theorem pfunAntidom_id : pfunAntidom (PFun.id α) = pfunEmpty α α := by
  rw [pfunAntidom_eq_pfunSubId, show (PFun.id α).Dom = Set.univ from
    PFun.coe_id α ▸ PFun.dom_coe id, Set.compl_univ, pfunSubId_empty]
theorem pfunAntidom_comm (f : α →. β) (g : α →. γ) :
    (pfunAntidom f).comp (pfunAntidom g) = (pfunAntidom g).comp (pfunAntidom f) := by
  rw [pfunAntidom_eq_pfunSubId, pfunAntidom_eq_pfunSubId, pfunSubId_comp, Set.inter_comm,
    ← pfunSubId_comp]

/-- Cockett–Lack axiom `(D1)`: `f ∘ dom(f) = f`. -/
@[simp] theorem pfunDom_comp_self (f : α →. β) : f.comp (pfunDom f) = f := by
  ext a b; rw [mem_comp_iff]; simp only [pfunDom_mem_iff]
  exact ⟨fun ⟨_, ⟨_, rfl⟩, hbx⟩ => hbx, fun hba => ⟨a, ⟨(PFun.mem_dom f a).mpr ⟨b, hba⟩, rfl⟩, hba⟩⟩

/-- Cockett–Lack axiom `(D2)`: `dom(f) ∘ dom(h) = dom(h) ∘ dom(f)`. -/
theorem pfunDom_comm (f : α →. β) (h : α →. γ) :
    (pfunDom f).comp (pfunDom h) = (pfunDom h).comp (pfunDom f) := by
  rw [pfunDom_eq_pfunSubId, pfunDom_eq_pfunSubId, pfunSubId_comp, Set.inter_comm, ← pfunSubId_comp]

/-- Cockett–Lack axiom `(D3)`: `dom(f ∘ dom(h)) = dom(f) ∘ dom(h)`. -/
theorem pfunDom_comp_dom_right (f : α →. β) (h : α →. γ) :
    pfunDom (f.comp (pfunDom h)) = (pfunDom f).comp (pfunDom h) := by
  rw [pfunDom_eq_pfunSubId, PFun.dom_comp, pfunDom_eq_pfunSubId, pfunDom_eq_pfunSubId,
    pfunSubId_comp, pfunSubId_eq_iff]; ext a; simp only [PFun.mem_preimage, Set.mem_inter_iff]
  refine ⟨fun ⟨x, hxf, hx⟩ => ?_, fun ⟨haf, ha⟩ => ⟨a, haf, (pfunDom_mem_iff h a a).mpr ⟨ha, rfl⟩⟩⟩
  rcases (pfunDom_mem_iff h a x).mp hx with ⟨ha, rfl⟩; exact ⟨hxf, ha⟩

/-- Cockett–Lack axiom `(D4)` (left-ample restriction law): `dom(g) ∘ f = f ∘ dom(g ∘ f)`. -/
theorem pfunDom_leftAmple (f : α →. β) (g : β →. γ) :
    (pfunDom g).comp f = f.comp (pfunDom (g.comp f)) := by
  ext a b; rw [mem_comp_iff, mem_comp_iff]; simp only [pfunDom_mem_iff, PFun.dom_comp,
    PFun.mem_preimage]
  exact ⟨fun ⟨y, hy, hyDom, hyb⟩ => ⟨a, ⟨⟨y, hyDom, hy⟩, rfl⟩, hyb ▸ hy⟩,
    fun ⟨_, ⟨⟨y, hyDom, hy⟩, rfl⟩, hbx⟩ => ⟨b, hbx, (Part.mem_unique hy hbx) ▸ hyDom, rfl⟩⟩

theorem pfunDom_comp (g : β →. γ) (f : α →. β) :
    pfunDom (g.comp f) = pfunDom ((pfunDom g).comp f) := by
  simp only [pfunDom_eq_pfunSubId, PFun.dom_comp, pfunSubId_dom]
@[simp] theorem pfunDom_idem (f : α →. β) : (pfunDom f).comp (pfunDom f) = pfunDom f := by
  rw [pfunDom_eq_pfunSubId, pfunSubId_comp, Set.inter_self]
@[simp] theorem pfunDom_id : pfunDom (PFun.id α) = PFun.id α := by
  rw [pfunDom_eq_pfunSubId, show (PFun.id α).Dom = Set.univ from PFun.coe_id α ▸ PFun.dom_coe id,
    pfunSubId_univ]
@[simp] theorem pfunDom_empty : pfunDom (pfunEmpty α β) = pfunEmpty α α := by
  rw [pfunDom_eq_pfunSubId, dom_pfunEmpty, pfunSubId_empty]

@[simp] theorem pfunRan_comp_self (f : α →. β) : (pfunRan f).comp f = f := by
  ext a b; rw [mem_comp_iff]; simp only [pfunRan_mem_iff]
  exact ⟨fun ⟨_, hfx, _, rfl⟩ => hfx, fun hba => ⟨b, hba, ⟨a, hba⟩, rfl⟩⟩
theorem pfunRan_comm (f : α →. β) (h : γ →. β) :
    (pfunRan f).comp (pfunRan h) = (pfunRan h).comp (pfunRan f) := by
  rw [pfunRan_eq_pfunSubId, pfunRan_eq_pfunSubId, pfunSubId_comp, Set.inter_comm, ← pfunSubId_comp]
theorem pfunRan_comp_ran_left (f : α →. β) (h : γ →. β) :
    pfunRan ((pfunRan h).comp f) = (pfunRan h).comp (pfunRan f) := by
  simp only [pfunRan_eq_pfunSubId, pfunSubId_comp, pfunSubId_eq_iff]
  ext b; simp only [PFun.ran, Set.mem_ofPred_eq, mem_comp_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨a, y, hfy, hyran⟩ => ?_,
    fun ⟨hb, a, hfa⟩ => ⟨a, b, hfa, (pfunRan_mem_iff h b b).mpr ⟨hb, rfl⟩⟩⟩
  rcases (pfunRan_mem_iff h y b).mp hyran with ⟨hb, rfl⟩; exact ⟨hb, a, hfy⟩
theorem pfunRan_comp (g : β →. γ) (f : α →. β) :
    pfunRan (g.comp f) = pfunRan (g.comp (pfunRan f)) := by
  rw [pfunRan_eq_pfunSubId, pfunRan_eq_pfunSubId, pfunSubId_eq_iff]
  ext c; simp only [PFun.ran, Set.mem_ofPred_eq, mem_comp_iff]
  refine ⟨fun ⟨a, b, hfb, hgc⟩ => ⟨b, b, (pfunRan_mem_iff f b b).mpr ⟨⟨a, hfb⟩, rfl⟩, hgc⟩, ?_⟩
  rintro ⟨b, y, hy, hgc⟩; rcases (pfunRan_mem_iff f b y).mp hy with ⟨⟨a, hfa⟩, rfl⟩
  exact ⟨a, b, hfa, hgc⟩
@[simp] theorem pfunAntiran_comp_self (f : α →. β) : (pfunAntiran f).comp f = pfunEmpty α β := by
  ext a b; rw [mem_comp_iff]; simp only [pfunAntiran_mem_iff, not_mem_pfunEmpty, iff_false,
    not_exists, not_and]; rintro x hfx hnx rfl; exact hnx ⟨a, hfx⟩
@[simp] theorem pfunAntiran_antiran (f : α →. β) : pfunAntiran (pfunAntiran f) = pfunRan f := by
  rw [pfunAntiran_eq_pfunSubId, pfunAntiran_eq_pfunSubId, pfunRan_eq_pfunSubId, pfunSubId_ran,
    compl_compl]

/-! #### Modal Diamond and Box Operators -/

/-- Modal diamond `⟨f⟩s = dom(s ∘ f)`. -/
@[expose] def pfunModalDiamond (f : α →. β) (s : Set β) : α →. α := pfunDom ((pfunSubId s).comp f)
/-- Modal box `[f]s = a(a(s) ∘ f)`. -/
@[expose] def pfunModalBox (f : α →. β) (s : Set β) : α →. α :=
  pfunAntidom ((pfunAntidom (pfunSubId s)).comp f)
theorem pfunModal_diamond_eq_pfunSubId_preimage (f : α →. β) (s : Set β) :
    pfunModalDiamond f s = pfunSubId (f.preimage s) := by
  dsimp only [pfunModalDiamond]
  rw [pfunDom_eq_pfunSubId, PFun.dom_comp, pfunSubId_dom]
@[simp] theorem pfunModal_diamond_dom (f : α →. β) (s : Set β) :
    (pfunModalDiamond f s).Dom = f.preimage s := by
  rw [pfunModal_diamond_eq_pfunSubId_preimage, pfunSubId_dom]
theorem pfunModal_box_eq_pfunSubId_core (f : α →. β) (s : Set β) :
    pfunModalBox f s = pfunSubId (f.core s) := by
  dsimp only [pfunModalBox]
  rw [pfunAntidom_pfunSubId, pfunAntidom_eq_pfunSubId, PFun.dom_comp,
    pfunSubId_dom, pfunSubId_eq_iff]; ext a
  simp only [Set.mem_compl_iff, PFun.mem_preimage, PFun.mem_core, not_exists, not_and]
  exact ⟨fun h b hb => by_contra fun hnb => h b hnb hb, fun h b hnb hb => hnb (h b hb)⟩
@[simp] theorem pfunModal_box_dom (f : α →. β) (s : Set β) :
    (pfunModalBox f s).Dom = f.core s := by rw [pfunModal_box_eq_pfunSubId_core, pfunSubId_dom]
theorem pfunModal_box_eq_antidom_diamond_compl (f : α →. β) (s : Set β) :
    pfunModalBox f s = pfunAntidom (pfunModalDiamond f sᶜ) := by
  rw [pfunModal_box_eq_pfunSubId_core, pfunModal_diamond_eq_pfunSubId_preimage,
    pfunAntidom_pfunSubId, pfunSubId_eq_iff, PFun.core_eq]; ext a
  simp only [Set.mem_union, Set.mem_compl_iff, PFun.mem_preimage, PFun.mem_dom]; constructor
  · rintro (⟨y, hys, hya⟩ | hna)
    · exact fun ⟨z, hnz, hza⟩ => hnz (Part.mem_unique hza hya ▸ hys)
    · exact fun ⟨z, _, hza⟩ => hna ⟨z, hza⟩
  · intro h; rcases Classical.em (∃ y, y ∈ f a) with ⟨y, hya⟩ | hnd
    exacts [Or.inl ⟨y, by_contra fun hny => h ⟨y, hny, hya⟩, hya⟩, Or.inr hnd]
theorem pfunModal_diamond_eq_antidom_box_compl (f : α →. β) (s : Set β) :
    pfunModalDiamond f s = pfunAntidom (pfunModalBox f sᶜ) := by
  rw [pfunModal_box_eq_antidom_diamond_compl, compl_compl, pfunAntidom_antidom,
    pfunModal_diamond_eq_pfunSubId_preimage, pfunDom_pfunSubId]
theorem pfunModal_diamond_comp (g : β →. γ) (f : α →. β) (s : Set γ) :
    pfunModalDiamond (g.comp f) s = pfunModalDiamond f (g.preimage s) := by
  simp only [pfunModal_diamond_eq_pfunSubId_preimage, PFun.preimage_comp]
theorem pfunModal_box_comp (g : β →. γ) (f : α →. β) (s : Set γ) :
    pfunModalBox (g.comp f) s = pfunModalBox f (g.core s) := by
  simp only [pfunModal_box_eq_pfunSubId_core, pfunSubId_eq_iff]; ext a
  simp only [PFun.mem_core, mem_comp_iff]
  exact ⟨fun h b hfb c hgc => h c ⟨b, hfb, hgc⟩, fun h c ⟨b, hfb, hgc⟩ => h b hfb c hgc⟩
theorem pfunModal_image_subset_iff_subset_core (f : α →. β) (s : Set α) (t : Set β) :
    f.image s ⊆ t ↔ s ⊆ f.core t :=
  ⟨fun h _ has _ hba => h ⟨_, has, hba⟩, fun h _ ⟨_, has, hba⟩ => h has hba⟩

/-! #### Bridge to `PaperLib.Semigroup.PFunMonoid` and Negative Right-Ample Witnesses -/

theorem pfunDom_eq_lproj (f : PaperLib.Semigroup.PFunMonoid α) :
    pfunDom f.toPFun = (PaperLib.Semigroup.lproj f).toPFun := rfl
theorem pfunRan_eq_rproj (f : PaperLib.Semigroup.PFunMonoid α) :
    pfunRan f.toPFun = (PaperLib.Semigroup.rproj f).toPFun := rfl
theorem pfunDom_pfunMonoid_leftAmple (f g : PaperLib.Semigroup.PFunMonoid α) :
    f * PaperLib.Semigroup.lproj g = PaperLib.Semigroup.lproj (f * g) * f :=
  PaperLib.Semigroup.LeftRestrictionSemigroup.lproj_ample f g

private lemma not_rightAmple_pair {τ : Type} {c d : τ} (hne : c ≠ d) :
    ∃ f g : τ →. τ, f.comp (pfunRan g) ≠ (pfunRan (f.comp g)).comp f := by
  classical
  let f : τ →. τ := fun _ => Part.some c
  let g : τ →. τ := fun x => if x = c then Part.some d else Part.none
  refine ⟨f, g, fun hEq => ?_⟩
  have hm : c ∈ ((pfunRan (f.comp g)).comp f) c := mem_comp_iff.mpr ⟨c, by simp [f],
    (pfunRan_mem_iff (f.comp g) c c).mpr
      ⟨⟨c, mem_comp_iff.mpr ⟨d, by simp [g], by simp [f]⟩⟩, rfl⟩⟩
  rw [← hEq, mem_comp_iff] at hm; rcases hm with ⟨x, hx, _⟩
  rcases (pfunRan_mem_iff g c x).mp hx with ⟨⟨a, hga⟩, rfl⟩
  by_cases hac : a = c
  · simp only [g, hac, ↓reduceIte, Part.mem_some_iff] at hga; exact hne hga
  · simp only [g, hac, ↓reduceIte, Part.notMem_none] at hga

theorem pfunRan_bool_not_rightAmple :
    ∃ f g : Bool →. Bool, f.comp (pfunRan g) ≠ (pfunRan (f.comp g)).comp f :=
  not_rightAmple_pair Bool.false_ne_true

theorem pfunRan_fin2_not_rightAmple :
    ∃ f g : Fin 2 →. Fin 2, f.comp (pfunRan g) ≠ (pfunRan (f.comp g)).comp f :=
  not_rightAmple_pair (by decide : (0 : Fin 2) ≠ 1)

/-- Bundled theorem for Cockett–Lack domain/range restriction, antidomain algebra, Boolean
subidentity isomorphism, modal correspondence, `PFunMonoid` left-restriction bridge, and negative
right-ample sharpness witness. -/
theorem pfun_domainAntidomain_restrictionMonoid :
    (∀ {α : Type u} (f : PaperLib.Semigroup.PFunMonoid α),
      pfunDom f.toPFun = (PaperLib.Semigroup.lproj f).toPFun ∧
      pfunRan f.toPFun = (PaperLib.Semigroup.rproj f).toPFun) ∧
    (∀ {α : Type u} (f g : PaperLib.Semigroup.PFunMonoid α),
      f * PaperLib.Semigroup.lproj g = PaperLib.Semigroup.lproj (f * g) * f) ∧
    (∀ {α : Type u} {β : Type v} {γ : Type w} (f : α →. β) (g : β →. γ),
      f.comp (pfunAntidom f) = pfunEmpty α β ∧
      pfunAntidom (g.comp f) = pfunAntidom ((pfunAntidom (pfunAntidom g)).comp f) ∧
      pfunAntidom (pfunAntidom f) = pfunDom f) ∧
    (∀ {α : Type u} {β : Type v} {γ : Type w} (f : α →. β) (g : β →. γ) (h : α →. γ),
      f.comp (pfunDom f) = f ∧ (pfunDom f).comp (pfunDom h) = (pfunDom h).comp (pfunDom f) ∧
      pfunDom (f.comp (pfunDom h)) = (pfunDom f).comp (pfunDom h) ∧
      (pfunDom g).comp f = f.comp (pfunDom (g.comp f))) ∧
    (∀ (α : Type u), Nonempty (PFunSubId α ≃o Set α)) ∧
    (∀ {α : Type u} {β : Type v} (f : α →. β) (s : Set β),
      (pfunModalDiamond f s).Dom = f.preimage s ∧ (pfunModalBox f s).Dom = f.core s) ∧
    (∃ f g : Bool →. Bool, f.comp (pfunRan g) ≠ (pfunRan (f.comp g)).comp f) :=
  ⟨fun f => ⟨pfunDom_eq_lproj f, pfunRan_eq_rproj f⟩, fun f g => pfunDom_pfunMonoid_leftAmple f g,
   fun f g => ⟨pfunAntidom_comp_self f, pfunAntidom_comp g f, pfunAntidom_antidom f⟩,
   fun f g h => ⟨pfunDom_comp_self f, pfunDom_comm f h, pfunDom_comp_dom_right f h,
     pfunDom_leftAmple f g⟩,
   fun α => ⟨pfunSubIdOrderIso α⟩, fun f s => ⟨pfunModal_diamond_dom f s, pfunModal_box_dom f s⟩,
   pfunRan_bool_not_rightAmple⟩

end DomainAntidomainRestriction

/-! ### 2. Symmetric Inverse Monoid `InjectivePFun` and Wagner–Preston Representation -/

section SymmetricInverseMonoid

variable {α : Type u} {β : Type v} {γ : Type w}

/-- A partial function is injective if distinct inputs never produce the same defined output. -/
def IsInjectivePFun (f : α →. β) : Prop :=
  ∀ ⦃a₁ a₂ : α⦄ ⦃b : β⦄, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂

namespace IsInjectivePFun
theorem iff {f : α →. β} :
    IsInjectivePFun f ↔ ∀ ⦃a₁ a₂ : α⦄ ⦃b : β⦄, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂ := Iff.rfl
theorem id (α : Type u) : IsInjectivePFun (PFun.id α) := fun _ _ _ h₁ h₂ => by
  simp only [PFun.id_apply, Part.mem_some_iff] at h₁ h₂; exact h₁.symm.trans h₂
theorem empty (α : Type u) (β : Type v) : IsInjectivePFun (pfunEmpty α β) :=
  fun a₁ _ b h₁ _ => False.elim (not_mem_pfunEmpty a₁ b h₁)
theorem comp {g : β →. γ} {f : α →. β} (hg : IsInjectivePFun g) (hf : IsInjectivePFun f) :
    IsInjectivePFun (g.comp f) := fun _ _ _ h₁ h₂ => by
  rw [mem_comp_iff] at h₁ h₂; rcases h₁ with ⟨b₁, hb₁, hc₁⟩; rcases h₂ with ⟨b₂, hb₂, hc₂⟩
  exact hf hb₁ ((hg hc₁ hc₂) ▸ hb₂)
theorem subId (s : Set α) : IsInjectivePFun (pfunSubId s) := fun _ _ _ h₁ h₂ => by
  rcases pfunSubId_mem_iff.mp h₁ with ⟨_, rfl⟩
  rcases pfunSubId_mem_iff.mp h₂ with ⟨_, hEq⟩; exact hEq.symm
theorem dom (f : α →. β) : IsInjectivePFun (pfunDom f) := subId f.Dom
theorem ran (f : α →. β) : IsInjectivePFun (pfunRan f) := subId f.ran
theorem bool_const_false : ¬ IsInjectivePFun (fun _ : Bool => Part.some false) := fun h =>
  Bool.false_ne_true (h (a₁ := false) (a₂ := true) (b := false) (Part.mem_some _) (Part.mem_some _))
end IsInjectivePFun

/-- Converse relation (partial inverse on the range) of a partial function `f : α →. β`. -/
noncomputable def pfunConvInv (f : α →. β) : β →. α :=
  fun b => ⟨∃ a : α, b ∈ f a, fun h => Classical.choose h⟩
theorem pfunConvInv_mem_iff {f : α →. β} (hf : IsInjectivePFun f) {a : α} {b : β} :
    a ∈ pfunConvInv f b ↔ b ∈ f a := by
  refine ⟨fun ⟨h, hEq⟩ => hEq ▸ Classical.choose_spec h, fun hba => ?_⟩
  have hdom : ∃ a', b ∈ f a' := ⟨a, hba⟩
  exact ⟨hdom, hf (Classical.choose_spec hdom) hba⟩
theorem pfunConvInv_isInjective (f : α →. β) : IsInjectivePFun (pfunConvInv f) := by
  intro b₁ b₂ a ⟨hd₁, h₁⟩ ⟨hd₂, h₂⟩; dsimp only [pfunConvInv] at h₁ h₂
  exact Part.mem_unique (h₁ ▸ Classical.choose_spec hd₁) (h₂ ▸ Classical.choose_spec hd₂)
theorem pfunConvInv_involutive {f : α →. β} (hf : IsInjectivePFun f) :
    pfunConvInv (pfunConvInv f) = f := by
  ext a b; rw [pfunConvInv_mem_iff (pfunConvInv_isInjective f), pfunConvInv_mem_iff hf]
theorem pfunConvInv_comp {g : β →. γ} {f : α →. β}
    (hg : IsInjectivePFun g) (hf : IsInjectivePFun f) :
    pfunConvInv (g.comp f) = (pfunConvInv f).comp (pfunConvInv g) := by
  ext c a; rw [pfunConvInv_mem_iff (IsInjectivePFun.comp hg hf), mem_comp_iff, mem_comp_iff]
  refine ⟨fun ⟨b, hfb, hgc⟩ =>
      ⟨b, (pfunConvInv_mem_iff hg).mpr hgc, (pfunConvInv_mem_iff hf).mpr hfb⟩,
    fun ⟨b, hgc, hfb⟩ => ⟨b, (pfunConvInv_mem_iff hf).mp hfb, (pfunConvInv_mem_iff hg).mp hgc⟩⟩

/-- Injective partial self-maps on `α` forming the symmetric inverse monoid `ℐ(α)`. -/
@[ext]
structure InjectivePFun (α : Type u) where
  /-- The underlying partial self-map `α →. α`. -/
  toPFun : α →. α
  /-- Injectivity witness on `toPFun`. -/
  injective : IsInjectivePFun toPFun

namespace InjectivePFun

theorem ext_mem_iff {f g : InjectivePFun α}
    (h : ∀ a b : α, b ∈ f.toPFun a ↔ b ∈ g.toPFun a) : f = g := InjectivePFun.ext (PFun.ext h)
theorem toPFun_injective : Function.Injective (InjectivePFun.toPFun (α := α)) :=
  fun _ _ h => InjectivePFun.ext h

/-- Monoid structure on `InjectivePFun α` under `g.comp f` and `PFun.id α`. -/
instance instMonoid : Monoid (InjectivePFun α) where
  mul f g := ⟨g.toPFun.comp f.toPFun, IsInjectivePFun.comp g.injective f.injective⟩
  one := ⟨PFun.id α, IsInjectivePFun.id α⟩
  mul_assoc _ _ _ := InjectivePFun.ext (PFun.comp_assoc _ _ _).symm
  one_mul _ := InjectivePFun.ext (PFun.comp_id _)
  mul_one _ := InjectivePFun.ext (PFun.id_comp _)

/-- `StarMul` structure on `InjectivePFun α` via `pfunConvInv`. -/
noncomputable instance instStarMul : StarMul (InjectivePFun α) where
  star f := ⟨pfunConvInv f.toPFun, pfunConvInv_isInjective f.toPFun⟩
  star_involutive f := InjectivePFun.ext (pfunConvInv_involutive f.injective)
  star_mul f g := InjectivePFun.ext (pfunConvInv_comp g.injective f.injective)

@[simp] theorem toPFun_one : (1 : InjectivePFun α).toPFun = PFun.id α := rfl
theorem toPFun_mul (f g : InjectivePFun α) : (f * g).toPFun = g.toPFun.comp f.toPFun := rfl
theorem toPFun_star (f : InjectivePFun α) : (star f).toPFun = pfunConvInv f.toPFun := rfl
theorem mem_mul_iff (f g : InjectivePFun α) (a c : α) :
    c ∈ (f * g).toPFun a ↔ ∃ b, b ∈ f.toPFun a ∧ c ∈ g.toPFun b := mem_comp_iff
@[simp] theorem mem_star_iff (f : InjectivePFun α) (a b : α) :
    a ∈ (star f).toPFun b ↔ b ∈ f.toPFun a := pfunConvInv_mem_iff f.injective
@[simp] theorem toPFun_mul_star (f : InjectivePFun α) : (f * star f).toPFun = pfunDom f.toPFun := by
  ext a c; simp only [mem_mul_iff, mem_star_iff, pfunDom_mem_iff, PFun.mem_dom]
  refine ⟨fun ⟨b, hba, hbc⟩ => ⟨⟨b, hba⟩, f.injective hba hbc⟩, ?_⟩
  rintro ⟨⟨b, hba⟩, rfl⟩; exact ⟨b, hba, hba⟩
@[simp] theorem toPFun_star_mul (f : InjectivePFun α) : (star f * f).toPFun = pfunRan f.toPFun := by
  ext b c; simp only [mem_mul_iff, mem_star_iff, pfunRan_mem_iff, PFun.ran, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, hba, hca⟩ => ⟨⟨a, hba⟩, Part.mem_unique hba hca⟩, ?_⟩
  rintro ⟨⟨a, hba⟩, rfl⟩; exact ⟨a, hba, hba⟩

private lemma mem_idempotent_eq {e : InjectivePFun α} (he : e * e = e) {a b : α}
    (hba : b ∈ e.toPFun a) : b = a := by
  have hmul : b ∈ (e * e).toPFun a := by rwa [he]
  rcases (mem_mul_iff e e a b).mp hmul with ⟨x, hxa, hbx⟩
  exact e.injective ((Part.mem_unique hxa hba) ▸ hbx) hba

/-- `InverseSemigroup`, `InverseMonoid`, and `PartialOrder` structures on `InjectivePFun α`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (InjectivePFun α) where
  mul_star_mul_self f := ext_mem_iff fun a b => by
    rw [mem_mul_iff]; simp only [toPFun_mul_star, pfunDom_mem_iff, PFun.mem_dom]
    exact ⟨fun ⟨_, ⟨_, rfl⟩, hba⟩ => hba, fun hba => ⟨a, ⟨⟨b, hba⟩, rfl⟩, hba⟩⟩
  comm_of_idempotent {e f} he hf := ext_mem_iff fun a c => by
    rw [mem_mul_iff, mem_mul_iff]
    refine ⟨fun ⟨b, hbe, hcf⟩ => ?_, fun ⟨b, hbf, hce⟩ => ?_⟩
    · have hba := mem_idempotent_eq he hbe; have hca := (mem_idempotent_eq hf hcf).trans hba
      subst b c; exact ⟨a, hcf, hbe⟩
    · have hba := mem_idempotent_eq hf hbf; have hca := (mem_idempotent_eq he hce).trans hba
      subst b c; exact ⟨a, hce, hbf⟩

noncomputable instance instInverseMonoid : InverseMonoid (InjectivePFun α) := {}

instance instPartialOrder : PartialOrder (InjectivePFun α) where
  le f g := PFunLe f.toPFun g.toPFun
  le_refl _ := pfunLe_refl _; le_trans _ _ _ := pfunLe_trans
  le_antisymm _ _ h₁ h₂ := InjectivePFun.ext (pfunLe_antisymm h₁ h₂)

theorem le_iff_pfunLe (f g : InjectivePFun α) : f ≤ g ↔ PFunLe f.toPFun g.toPFun := Iff.rfl

theorem le_iff_naturalLE (f g : InjectivePFun α) : f ≤ g ↔ InverseSemigroup.NaturalLE f g := by
  rw [InverseSemigroup.naturalLE_iff, le_iff_pfunLe, pfunLe_def]; constructor
  · intro hfg; refine ext_mem_iff fun a b => ?_; rw [mul_assoc, mem_mul_iff, toPFun_star_mul]
    refine ⟨fun hba => ⟨b, hfg a b hba, (pfunRan_mem_iff f.toPFun b b).mpr ⟨⟨a, hba⟩, rfl⟩⟩, ?_⟩
    rintro ⟨x, hxg, hxb⟩; rcases (pfunRan_mem_iff f.toPFun x b).mp hxb with ⟨⟨a', hfa'⟩, rfl⟩
    exact (g.injective (hfg a' x hfa') hxg) ▸ hfa'
  · intro hEq a b hba; have hmem : b ∈ (g * star f * f).toPFun a := hEq ▸ hba
    rw [mul_assoc, mem_mul_iff, toPFun_star_mul] at hmem; rcases hmem with ⟨x, hxg, hxb⟩
    rcases (pfunRan_mem_iff f.toPFun x b).mp hxb with ⟨_, rfl⟩; exact hxg

theorem leftAmple_pfunDom (f g : InjectivePFun α) :
    (pfunDom g.toPFun).comp f.toPFun = f.toPFun.comp (pfunDom (g.toPFun.comp f.toPFun)) :=
  pfunDom_leftAmple f.toPFun g.toPFun

theorem rightAmple_pfunRan (f g : InjectivePFun α) :
    f.toPFun.comp (pfunRan g.toPFun) = (pfunRan (f.toPFun.comp g.toPFun)).comp f.toPFun := by
  have hR := congrArg InjectivePFun.toPFun
    (PaperLib.Semigroup.RightRestrictionSemigroup.rproj_ample f g)
  rwa [toPFun_mul, toPFun_mul, PaperLib.InverseMonoid.rproj_eq, PaperLib.InverseMonoid.rproj_eq,
    toPFun_star_mul, toPFun_star_mul, toPFun_mul] at hR

theorem leftAmple_and_rightAmple (f g : InjectivePFun α) :
    f * PaperLib.Semigroup.lproj g = PaperLib.Semigroup.lproj (f * g) * f ∧
    PaperLib.Semigroup.rproj g * f = f * PaperLib.Semigroup.rproj (g * f) :=
  ⟨PaperLib.Semigroup.LeftRestrictionSemigroup.lproj_ample f g,
   PaperLib.Semigroup.RightRestrictionSemigroup.rproj_ample f g⟩

theorem mem_idempotents_iff (e : InjectivePFun α) :
    e ∈ InverseSemigroup.idempotents (InjectivePFun α) ↔ ∃ s : Set α, e.toPFun = pfunSubId s := by
  rw [InverseSemigroup.mem_idempotents_iff, pfunSubId_iff_le_id, pfunLe_def]; constructor
  · intro he a b hba; simp only [PFun.id_apply, Part.mem_some_iff]; exact mem_idempotent_eq he hba
  · intro hle; rcases (pfunSubId_iff_le_id e.toPFun).mpr ((pfunLe_def _ _).mpr hle) with ⟨s, hs⟩
    apply InjectivePFun.ext; rw [toPFun_mul, hs, pfunSubId_comp, Set.inter_self]

private lemma star_mul_idem_iff_consistent (f g : InjectivePFun α) :
    (star f * g) * (star f * g) = star f * g ↔
      PFunConsistent ({f.toPFun, g.toPFun} : Set (α →. α)) := by
  rw [PaperLib.Data.StreamSeqPFunDomain.pfunConsistent_def]; constructor
  · rintro hid p (rfl | rfl) q (rfl | rfl) a b₁ b₂ hb₁ hb₂
    · exact Part.mem_unique hb₁ hb₂
    · exact (mem_idempotent_eq hid
        ((mem_mul_iff (star f) g b₁ b₂).mpr ⟨a, (mem_star_iff f a b₁).mpr hb₁, hb₂⟩)).symm
    · exact mem_idempotent_eq hid
        ((mem_mul_iff (star f) g b₂ b₁).mpr ⟨a, (mem_star_iff f a b₂).mpr hb₂, hb₁⟩)
    · exact Part.mem_unique hb₁ hb₂
  · intro hcons; refine ext_mem_iff fun b₁ b₂ => ?_
    have hsub : ∀ x y, y ∈ (star f * g).toPFun x → y = x := fun x y hxy => by
      rcases (mem_mul_iff (star f) g x y).mp hxy with ⟨a, hax, hay⟩
      exact hcons g.toPFun (Or.inr rfl) f.toPFun (Or.inl rfl) a y x hay
        ((mem_star_iff f a x).mp hax)
    rw [mem_mul_iff]
    exact ⟨fun ⟨z, hz, hzb⟩ => (hsub b₁ z hz) ▸ hzb,
      fun h12 => ⟨b₁, (hsub b₁ b₂ h12) ▸ h12, h12⟩⟩

theorem areCompatible_iff_consistent (f g : InjectivePFun α) :
    InverseSemigroup.AreCompatible f g ↔
      PFunConsistent ({f.toPFun, g.toPFun} : Set (α →. α)) ∧
      PFunConsistent ({(star f).toPFun, (star g).toPFun} : Set (α →. α)) := by
  rw [InverseSemigroup.areCompatible_iff, InverseSemigroup.mem_idempotents_iff,
    InverseSemigroup.mem_idempotents_iff, star_mul_idem_iff_consistent]
  have h2 := star_mul_idem_iff_consistent (star f) (star g)
  rw [star_star] at h2; exact and_congr Iff.rfl h2

end InjectivePFun

private lemma mem_ite_dom_iff {α : Type u} (p : α →. α) (x y : α) :
    (have := Classical.propDecidable (p x).Dom
     if h : (p x).Dom then some ((p x).get h) else none) = some y ↔ y ∈ p x := by
  classical
  by_cases hd : (p x).Dom
  · simp only [hd, ↓reduceDIte, Option.some.injEq]
    exact ⟨fun h => h ▸ Part.get_mem hd, fun hy => Part.mem_unique (Part.get_mem hd) hy⟩
  · simp only [hd, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun hy => hd ((PFun.mem_dom _ _).mpr ⟨y, hy⟩)

private noncomputable def injectivePFunToPEquiv {α : Type u} (f : InjectivePFun α) : α ≃. α where
  toFun a := have := Classical.propDecidable (f.toPFun a).Dom
    if h : (f.toPFun a).Dom then some ((f.toPFun a).get h) else none
  invFun b := have := Classical.propDecidable ((star f).toPFun b).Dom
    if h : ((star f).toPFun b).Dom then some (((star f).toPFun b).get h) else none
  inv a b := by
    dsimp only; rw [mem_ite_dom_iff, mem_ite_dom_iff, InjectivePFun.mem_star_iff]

private lemma mem_injectivePFunToPEquiv_iff {α : Type u} (f : InjectivePFun α) (a b : α) :
    b ∈ injectivePFunToPEquiv f a ↔ b ∈ f.toPFun a := by
  change (injectivePFunToPEquiv f).toFun a = some b ↔ _
  exact mem_ite_dom_iff f.toPFun a b

private def partialPermToInjectivePFun {α : Type u} (p : InverseSemigroup.PartialPerm α) :
    InjectivePFun α where
  toPFun a := Option.elim (p.toPEquiv a) Part.none Part.some
  injective a₁ a₂ b h₁ h₂ := by
    have hp : ∀ x, b ∈ Option.elim (p.toPEquiv x) Part.none Part.some → b ∈ p.toPEquiv x :=
      fun x hx => by
        cases ho : p.toPEquiv x <;> simp only [ho, Option.elim_none, Option.elim_some,
          Part.notMem_none, Part.mem_some_iff] at hx; simp only [Option.mem_def, hx]
    exact p.toPEquiv.inj (hp a₁ h₁) (hp a₂ h₂)

private lemma mem_partialPermToInjectivePFun_iff {α : Type u}
    (p : InverseSemigroup.PartialPerm α) (a b : α) :
    b ∈ (partialPermToInjectivePFun p).toPFun a ↔ b ∈ p.toPEquiv a := by
  dsimp only [partialPermToInjectivePFun]; cases p.toPEquiv a <;> simp [Option.mem_def, eq_comm]

/-- Multiplicative equivalence between `InjectivePFun α` and `InverseSemigroup.PartialPerm α`. -/
noncomputable def injectivePFunEquivPartialPerm (α : Type u) :
    InjectivePFun α ≃* InverseSemigroup.PartialPerm α where
  toFun f := ⟨injectivePFunToPEquiv f⟩; invFun p := partialPermToInjectivePFun p
  left_inv f := InjectivePFun.ext_mem_iff fun a b =>
    (mem_partialPermToInjectivePFun_iff ⟨injectivePFunToPEquiv f⟩ a b).trans
      (mem_injectivePFunToPEquiv_iff f a b)
  right_inv p := InverseSemigroup.PartialPerm.ext_mem_iff fun a b =>
    (mem_injectivePFunToPEquiv_iff _ a b).trans (mem_partialPermToInjectivePFun_iff p a b)
  map_mul' _ _ := InverseSemigroup.PartialPerm.ext_mem_iff fun _ _ => by
    rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]; dsimp only
    simp only [mem_injectivePFunToPEquiv_iff, InjectivePFun.mem_mul_iff]

@[simp] theorem injectivePFunEquivPartialPerm_mem_iff (f : InjectivePFun α) (a b : α) :
    (injectivePFunEquivPartialPerm α f).toPEquiv a = some b ↔ b ∈ f.toPFun a :=
  Option.mem_def.symm.trans (mem_injectivePFunToPEquiv_iff f a b)
@[simp] theorem injectivePFunEquivPartialPerm_star (f : InjectivePFun α) :
    injectivePFunEquivPartialPerm α (star f) = star (injectivePFunEquivPartialPerm α f) := by
  refine InverseSemigroup.PartialPerm.ext_mem_iff fun b a => ?_
  rw [InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]
  simp only [Option.mem_def, injectivePFunEquivPartialPerm_mem_iff, InjectivePFun.mem_star_iff]
@[simp] theorem injectivePFunEquivPartialPerm_le_iff (f g : InjectivePFun α) :
    injectivePFunEquivPartialPerm α f ≤ injectivePFunEquivPartialPerm α g ↔ f ≤ g := by
  rw [InverseSemigroup.PartialPerm.le_iff_mem, InjectivePFun.le_iff_pfunLe, pfunLe_def]
  simp only [Option.mem_def, injectivePFunEquivPartialPerm_mem_iff]

/-- Order isomorphism `InjectivePFun α ≃o InverseSemigroup.PartialPerm α`. -/
noncomputable def injectivePFunOrderIsoPartialPerm (α : Type u) :
    InjectivePFun α ≃o InverseSemigroup.PartialPerm α :=
  ⟨(injectivePFunEquivPartialPerm α).toEquiv, injectivePFunEquivPartialPerm_le_iff _ _⟩

/-- Order isomorphism between the idempotents of `InjectivePFun α` and `Set α` via `pfunSubId`. -/
noncomputable def injectivePFunIdempotentsOrderIso (α : Type u) :
    InverseSemigroup.idempotents (InjectivePFun α) ≃o Set α where
  toFun e := e.1.toPFun.Dom
  invFun s := ⟨⟨pfunSubId s, IsInjectivePFun.subId s⟩,
    (InjectivePFun.mem_idempotents_iff _).mpr ⟨s, rfl⟩⟩
  left_inv e := by
    apply Subtype.ext; apply InjectivePFun.ext
    rcases (InjectivePFun.mem_idempotents_iff e.1).mp e.2 with ⟨s, hs⟩
    change pfunSubId e.1.toPFun.Dom = e.1.toPFun; rw [hs, pfunSubId_dom]
  right_inv s := pfunSubId_dom s
  map_rel_iff' {e₁ e₂} := by
    change e₁.1.toPFun.Dom ⊆ e₂.1.toPFun.Dom ↔ e₁.1 ≤ e₂.1
    rcases (InjectivePFun.mem_idempotents_iff e₁.1).mp e₁.2 with ⟨s₁, hs₁⟩
    rcases (InjectivePFun.mem_idempotents_iff e₂.1).mp e₂.2 with ⟨s₂, hs₂⟩
    rw [InjectivePFun.le_iff_pfunLe, hs₁, hs₂, pfunSubId_dom, pfunSubId_dom, pfunSubId_le_iff]

@[simp] theorem injectivePFunIdempotentsOrderIso_symm_apply (s : Set α) :
    ((injectivePFunIdempotentsOrderIso α).symm s : InjectivePFun α).toPFun = pfunSubId s := by
  dsimp only [injectivePFunIdempotentsOrderIso]; rfl

/-! #### Wagner–Preston Faithful Embedding for Arbitrary `[InverseMonoid M]` -/

/-- Domain equivalence for Wagner–Preston: `star x * x ≤ a * star a ↔ x * a * star a = x`. -/
theorem wagnerPrestonPFun_domain_iff {M : Type u} [InverseMonoid M] (x a : M) :
    InverseSemigroup.NaturalLE (star x * x) (a * star a) ↔ x * a * star a = x := by
  have hx := InverseSemigroup.star_mul_self_mem_idempotents x
  have ha := InverseSemigroup.mul_star_self_mem_idempotents a
  rw [InverseSemigroup.naturalLE_iff, InverseSemigroup.star_eq_self_of_mem_idempotents hx,
    mul_assoc (a * star a), InverseSemigroup.mem_idempotents_iff.mp hx,
    InverseSemigroup.comm_of_idempotent ha hx]
  refine ⟨fun h => ?_, fun h => by
    calc star x * x = star x * (x * a * star a) := by rw [h]
      _ = (star x * x) * (a * star a) := by simp only [mul_assoc]⟩
  calc x * a * star a = (x * star x * x) * (a * star a) := by
        rw [InverseSemigroup.mul_star_mul_self x, mul_assoc]
    _ = x * ((star x * x) * (a * star a)) := by simp only [mul_assoc]
    _ = x * (star x * x) := by rw [← h]
    _ = x := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self x]

private lemma wagnerPrestonPFun_one_domain {M : Type u} [InverseMonoid M] (x : M) :
    InverseSemigroup.NaturalLE (star x * x) ((1 : M) * star (1 : M)) := by
  rw [wagnerPrestonPFun_domain_iff, mul_one, star_one, mul_one]

/-- **Wagner–Preston faithful embedding** of an arbitrary `[InverseMonoid M]` into
`InjectivePFun M` via right multiplication `x ↦ x * a` on `{x | star x * x ≤ a * star a}`. -/
noncomputable def wagnerPrestonPFunHom (M : Type u) [InverseMonoid M] : M →* InjectivePFun M where
  toFun a :=
    { toPFun := fun x => ⟨InverseSemigroup.NaturalLE (star x * x) (a * star a), fun _ => x * a⟩
      injective := fun x₁ x₂ y h₁ h₂ => by
        rcases (Part.mem_mk_iff.mp h₁) with ⟨hd₁, hy₁⟩
        rcases (Part.mem_mk_iff.mp h₂) with ⟨hd₂, hy₂⟩
        rw [wagnerPrestonPFun_domain_iff] at hd₁ hd₂; rw [← hd₁, hy₁, ← hy₂, hd₂] }
  map_one' := InjectivePFun.ext_mem_iff fun x y => by
    simp only [Part.mem_mk_iff, InjectivePFun.toPFun_one, PFun.id_apply, Part.mem_some_iff]
    exact ⟨fun ⟨_, hy⟩ => by simpa only [mul_one] using hy.symm,
      fun h => ⟨h ▸ wagnerPrestonPFun_one_domain x, by rw [h, mul_one]⟩⟩
  map_mul' a b := InjectivePFun.ext_mem_iff fun x z => by
    rw [InjectivePFun.mem_mul_iff]; simp only [Part.mem_mk_iff, wagnerPrestonPFun_domain_iff]
    constructor
    · rintro ⟨hx_ab, rfl⟩
      have hc := InverseSemigroup.comm_of_idempotent
        (InverseSemigroup.mul_star_self_mem_idempotents b)
        (InverseSemigroup.star_mul_self_mem_idempotents a)
      have hxa : x * a * star a = x := by
        calc x * a * star a = (x * (a * b) * star (a * b)) * a * star a := by rw [hx_ab]
          _ = x * a * ((b * star b) * (star a * a)) * star a := by simp only [star_mul, mul_assoc]
          _ = x * (a * star a * a) * b * star b * star a := by rw [hc]; simp only [mul_assoc]
          _ = x * (a * b) * star (a * b) := by
            rw [InverseSemigroup.mul_star_mul_self a]; simp only [star_mul, mul_assoc]
          _ = x := hx_ab
      refine ⟨x * a, ⟨hxa, rfl⟩, ?_, mul_assoc x a b⟩
      calc (x * a) * b * star b = (x * a * star a) * a * (b * star b) := by
            rw [hxa, mul_assoc (x * a)]
        _ = x * a * ((star a * a) * (b * star b)) := by simp only [mul_assoc]
        _ = x * a * ((b * star b) * (star a * a)) := by rw [hc]
        _ = (x * (a * b) * star (a * b)) * a := by simp only [star_mul, mul_assoc]
        _ = x * a := by rw [hx_ab]
    · rintro ⟨_, ⟨hx_a, rfl⟩, hy_b, rfl⟩; refine ⟨?_, (mul_assoc x a b).symm⟩
      calc x * (a * b) * star (a * b) = ((x * a) * b * star b) * star a := by
            simp only [star_mul, mul_assoc]
        _ = x := by rw [hy_b, hx_a]

theorem wagnerPrestonPFun_mem_iff {M : Type u} [InverseMonoid M] (a x y : M) :
    y ∈ (wagnerPrestonPFunHom M a).toPFun x ↔
      InverseSemigroup.NaturalLE (star x * x) (a * star a) ∧ x * a = y := by
  dsimp only [wagnerPrestonPFunHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Part.mem_mk_iff]; simp only [exists_prop]
@[simp] theorem wagnerPrestonPFun_map_star {M : Type u} [InverseMonoid M] (a : M) :
    wagnerPrestonPFunHom M (star a) = star (wagnerPrestonPFunHom M a) :=
  InverseSemigroup.map_star (wagnerPrestonPFunHom M).toMulHom a

theorem wagnerPrestonPFun_injective (M : Type u) [InverseMonoid M] :
    Function.Injective (wagnerPrestonPFunHom M) := by
  intro a b hab
  have hstep : ∀ u v : M, wagnerPrestonPFunHom M u = wagnerPrestonPFunHom M v →
      (u * star u) * (v * star v) = u * star u ∧ (u * star u) * v = u := by
    intro u v huv
    have hm : u ∈ (wagnerPrestonPFunHom M v).toPFun (u * star u) := by
      rw [← huv, wagnerPrestonPFun_mem_iff, wagnerPrestonPFun_domain_iff]
      exact ⟨by rw [InverseSemigroup.mul_star_mul_self], InverseSemigroup.mul_star_mul_self u⟩
    rw [wagnerPrestonPFun_mem_iff, wagnerPrestonPFun_domain_iff] at hm
    exact ⟨by simpa only [mul_assoc] using hm.1, hm.2⟩
  rcases hstep a b hab with ⟨hd1, hba⟩; rcases hstep b a hab.symm with ⟨hd2, _⟩
  have hidem : a * star a = b * star b := hd1.symm.trans ((InverseSemigroup.comm_of_idempotent
    (InverseSemigroup.mul_star_self_mem_idempotents a)
    (InverseSemigroup.mul_star_self_mem_idempotents b)).trans hd2)
  rwa [hidem, InverseSemigroup.mul_star_mul_self, eq_comm] at hba

theorem wagnerPrestonPFun_le_iff_naturalLE {M : Type u} [InverseMonoid M] (a b : M) :
    InverseSemigroup.NaturalLE a b ↔
      PFunLe (wagnerPrestonPFunHom M a).toPFun (wagnerPrestonPFunHom M b).toPFun := by
  rw [pfunLe_def]; constructor
  · intro hab x y hxy; rcases (wagnerPrestonPFun_mem_iff a x y).mp hxy with ⟨hdom, rfl⟩
    rw [wagnerPrestonPFun_mem_iff]
    refine ⟨hdom.trans (InverseSemigroup.NaturalLE.mul_mono hab hab.star_mono), ?_⟩
    have h1 : (star x * x) * (a * star a) = star x * x := by
      simpa only [mul_assoc] using congrArg (star x * ·)
        ((wagnerPrestonPFun_domain_iff x a).mp hdom)
    have h2 : a = (a * star a) * b := ((InverseSemigroup.naturalLE_tfae a b).out 1 3).mp hab
    calc x * b = (x * star x * x) * b := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = x * ((star x * x) * (a * star a)) * b := by rw [h1, mul_assoc x]
      _ = (x * star x * x) * ((a * star a) * b) := by simp only [mul_assoc]
      _ = x * a := by rw [← h2, InverseSemigroup.mul_star_mul_self x]
  · intro hle
    have ha : a ∈ (wagnerPrestonPFunHom M a).toPFun (a * star a) := by
      rw [wagnerPrestonPFun_mem_iff, wagnerPrestonPFun_domain_iff]
      exact ⟨by rw [InverseSemigroup.mul_star_mul_self], InverseSemigroup.mul_star_mul_self a⟩
    exact ((InverseSemigroup.naturalLE_tfae a b).out 1 3).mpr
      ((wagnerPrestonPFun_mem_iff b (a * star a) a).mp (hle (a * star a) a ha)).2.symm

theorem wagnerPrestonPFun_areCompatible_iff {M : Type u} [InverseMonoid M] (a b : M) :
    InverseSemigroup.AreCompatible (wagnerPrestonPFunHom M a) (wagnerPrestonPFunHom M b) ↔
      InverseSemigroup.AreCompatible a b := by
  simp only [InverseSemigroup.areCompatible_iff, InverseSemigroup.mem_idempotents_iff,
    ← wagnerPrestonPFun_map_star, ← map_mul]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨wagnerPrestonPFun_injective M h₁, wagnerPrestonPFun_injective M h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨congrArg (wagnerPrestonPFunHom M) h₁, congrArg (wagnerPrestonPFunHom M) h₂⟩⟩

theorem wagnerPrestonPFun_comp_equiv_partialPerm (M : Type u) [InverseMonoid M] (a : M) :
    injectivePFunEquivPartialPerm M (wagnerPrestonPFunHom M a) =
      InverseSemigroup.wagnerPrestonHom a := by
  refine InverseSemigroup.PartialPerm.ext_mem_iff fun x y => ?_
  rw [InverseSemigroup.toPEquiv_wagnerPrestonHom, InverseSemigroup.mem_wagnerPrestonPEquiv_iff,
    Option.mem_def, injectivePFunEquivPartialPerm_mem_iff, wagnerPrestonPFun_mem_iff,
    wagnerPrestonPFun_domain_iff]

theorem injectivePFun_fin2_noncomm : ∃ f g : InjectivePFun (Fin 2), f * g ≠ g * f := by
  let f : InjectivePFun (Fin 2) :=
    { toPFun := fun i => if i = 0 then Part.some 1 else Part.none
      injective := fun a₁ a₂ b h₁ h₂ => by fin_cases a₁ <;> fin_cases a₂ <;> simp at h₁ h₂ ⊢ }
  let g : InjectivePFun (Fin 2) :=
    { toPFun := pfunSubId {(0 : Fin 2)}, injective := IsInjectivePFun.subId _ }
  refine ⟨f, g, fun hEq => ?_⟩
  have hm : (1 : Fin 2) ∈ (g * f).toPFun 0 := (InjectivePFun.mem_mul_iff g f 0 1).mpr
    ⟨0, pfunSubId_mem_iff.mpr ⟨Set.mem_singleton 0, rfl⟩, by simp [f]⟩
  rw [← hEq, InjectivePFun.mem_mul_iff] at hm; rcases hm with ⟨x, hxf, hxg⟩
  have hx : x = 1 := by fin_cases x <;> simp [f] at hxf; rfl
  subst hx; exact absurd (pfunSubId_mem_iff.mp hxg).1 (by decide)

/-- Bundled theorem for the symmetric inverse monoid `InjectivePFun α` and the faithful
Wagner–Preston embedding `wagnerPrestonPFunHom`. -/
theorem pfun_injectiveInverseSemigroup_wagnerPreston :
    (∀ (α : Type u), Nonempty (InjectivePFun α ≃* InverseSemigroup.PartialPerm α) ∧
      Nonempty (InverseSemigroup.idempotents (InjectivePFun α) ≃o Set α)) ∧
    (∀ {α : Type u} (f g : InjectivePFun α),
      (f ≤ g ↔ PFunLe f.toPFun g.toPFun) ∧ (f ≤ g ↔ InverseSemigroup.NaturalLE f g) ∧
      (f * PaperLib.Semigroup.lproj g = PaperLib.Semigroup.lproj (f * g) * f ∧
       PaperLib.Semigroup.rproj g * f = f * PaperLib.Semigroup.rproj (g * f))) ∧
    (∀ (M : Type v) [InverseMonoid M], Function.Injective (wagnerPrestonPFunHom M) ∧
      (∀ a : M, wagnerPrestonPFunHom M (star a) = star (wagnerPrestonPFunHom M a)) ∧
      (∀ a b : M, InverseSemigroup.NaturalLE a b ↔
        PFunLe (wagnerPrestonPFunHom M a).toPFun (wagnerPrestonPFunHom M b).toPFun) ∧
      (∀ a b : M, InverseSemigroup.AreCompatible (wagnerPrestonPFunHom M a)
        (wagnerPrestonPFunHom M b) ↔ InverseSemigroup.AreCompatible a b)) ∧
    (∃ f g : InjectivePFun (Fin 2), f * g ≠ g * f) ∧
    (¬ IsInjectivePFun (fun _ : Bool => Part.some false)) :=
  ⟨fun α => ⟨⟨injectivePFunEquivPartialPerm α⟩, ⟨injectivePFunIdempotentsOrderIso α⟩⟩,
   fun f g => ⟨InjectivePFun.le_iff_pfunLe f g, InjectivePFun.le_iff_naturalLE f g,
     InjectivePFun.leftAmple_and_rightAmple f g⟩,
   fun M _ => ⟨wagnerPrestonPFun_injective M, wagnerPrestonPFun_map_star,
     wagnerPrestonPFun_le_iff_naturalLE, wagnerPrestonPFun_areCompatible_iff⟩,
   injectivePFun_fin2_noncomm, IsInjectivePFun.bool_const_false⟩

end SymmetricInverseMonoid

/-! ### 3. Bloom–Ésik Conway and Elgot While-Loop Iteration -/

section ConwayElgotIteration

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

/-- Diagrammatic left-to-right Kleisli composition on `PFun`: `pfunElgotSeq f g = g.comp f`. -/
@[expose] def pfunElgotSeq (f : α →. β) (g : β →. γ) : α →. γ := g.comp f
theorem pfunElgotSeq_mem_iff (f : α →. β) (g : β →. γ) (a : α) (c : γ) :
    c ∈ pfunElgotSeq f g a ↔ ∃ b : β, b ∈ f a ∧ c ∈ g b := mem_comp_iff
theorem pfunElgotSeq_assoc {ε : Type*} (f : α →. β) (g : β →. γ) (h : γ →. ε) :
    pfunElgotSeq (pfunElgotSeq f g) h = pfunElgotSeq f (pfunElgotSeq g h) :=
  (PFun.comp_assoc h g f).symm
@[simp] theorem pfunElgotSeq_id_left (f : α →. β) : pfunElgotSeq (PFun.id α) f = f := PFun.comp_id f
@[simp] theorem pfunElgotSeq_id_right (f : α →. β) : pfunElgotSeq f (PFun.id β) = f :=
  PFun.id_comp f
theorem pfunElgotSeq_mono {f₁ f₂ : α →. β} {g₁ g₂ : β →. γ}
    (hf : PFunLe f₁ f₂) (hg : PFunLe g₁ g₂) : PFunLe (pfunElgotSeq f₁ g₁) (pfunElgotSeq f₂ g₂) := by
  rw [pfunLe_def]; intro a c hc; rw [pfunElgotSeq_mem_iff] at hc ⊢; rcases hc with ⟨b, hbf, hcg⟩
  exact ⟨b, (pfunLe_def _ _).mp hf a b hbf, (pfunLe_def _ _).mp hg b c hcg⟩
private lemma mem_seq_lift_left_iff {α₁ : Type*} {α₂ : Type*} {β₁ : Type*}
    (k : α₁ → α₂) (g : α₂ →. β₁) (a : α₁) (b : β₁) :
    b ∈ pfunElgotSeq (PFun.lift k) g a ↔ b ∈ g (k a) := by simp [pfunElgotSeq_mem_iff]
private lemma mem_seq_lift_right_iff {α₁ : Type*} {α₂ : Type*} {β₁ : Type*}
    (f : α₁ →. α₂) (k : α₂ → β₁) (a : α₁) (b : β₁) :
    b ∈ pfunElgotSeq f (PFun.lift k) a ↔ ∃ x, x ∈ f a ∧ k x = b := by
  simp [pfunElgotSeq_mem_iff, eq_comm]

/-- Copairing `[f, g] : α ⊕ β →. γ` and disjoint sum functor `f ⊕ g : α ⊕ β →. γ ⊕ δ`. -/
@[expose] def pfunElgotSumElim (f : α →. γ) (g : β →. γ) : α ⊕ β →. γ := Sum.elim f g
@[simp] theorem pfunElgotSumElim_inl (f : α →. γ) (g : β →. γ) (a : α) :
    pfunElgotSumElim f g (Sum.inl a) = f a := rfl
@[simp] theorem pfunElgotSumElim_inr (f : α →. γ) (g : β →. γ) (b : β) :
    pfunElgotSumElim f g (Sum.inr b) = g b := rfl
private lemma mem_elim_inr_iff {α₁ : Type*} {β₁ : Type*} (k : α₁ →. β₁) (b c : β₁) :
    c ∈ pfunElgotSumElim k (PFun.id β₁) (Sum.inr b) ↔ c = b := by simp
theorem pfunElgotSumElim_mono {f₁ f₂ : α →. γ} {g₁ g₂ : β →. γ}
    (hf : PFunLe f₁ f₂) (hg : PFunLe g₁ g₂) :
    PFunLe (pfunElgotSumElim f₁ g₁) (pfunElgotSumElim f₂ g₂) := by
  rw [pfunLe_def]; rintro (a | b) c hc
  exacts [(pfunLe_def _ _).mp hf a c hc, (pfunLe_def _ _).mp hg b c hc]
/-- Disjoint sum functor `f ⊕ g : α ⊕ β →. γ ⊕ δ`. -/
@[expose] def pfunElgotSumMap (f : α →. γ) (g : β →. δ) : α ⊕ β →. γ ⊕ δ :=
  pfunElgotSumElim (PFun.map Sum.inl f) (PFun.map Sum.inr g)
@[simp] theorem pfunElgotSumMap_inl (f : α →. γ) (g : β →. δ) (a : α) :
    pfunElgotSumMap f g (Sum.inl a) = (f a).map Sum.inl := rfl
@[simp] theorem pfunElgotSumMap_inr (f : α →. γ) (g : β →. δ) (b : β) :
    pfunElgotSumMap f g (Sum.inr b) = (g b).map Sum.inr := rfl

/-- Totality predicate for partial functions `f : α →. β`. -/
def IsTotalPFun (f : α →. β) : Prop := f.Dom = Set.univ
namespace IsTotalPFun
theorem iff {f : α →. β} : IsTotalPFun f ↔ f.Dom = Set.univ := Iff.rfl
theorem lift (h : α → β) : IsTotalPFun (PFun.lift h) := PFun.dom_coe h
theorem iff_exists_lift (f : α →. β) : IsTotalPFun f ↔ ∃ h : α → β, f = PFun.lift h :=
  PaperLib.Data.StreamSeqPFunDomain.dom_eq_univ_iff_exists_total f
end IsTotalPFun

/-- Elgot iteration operator `f† : α →. β` for `f : α →. α ⊕ β`. -/
@[expose] def pfunElgotIter (f : α →. α ⊕ β) : α →. β := PFun.fix (PFun.map Sum.swap f)
theorem pfunElgotIter_mem_iff (f : α →. α ⊕ β) (a : α) (b : β) :
    b ∈ pfunElgotIter f a ↔
      Sum.inr b ∈ f a ∨ ∃ a' : α, Sum.inl a' ∈ f a ∧ b ∈ pfunElgotIter f a' := by
  dsimp only [pfunElgotIter]
  rw [PFun.mem_fix_iff]; simp only [PFun.mem_map, Sum.swap]; constructor
  · rintro (⟨x, hx, hsw⟩ | ⟨a', ⟨x, hx, hsw⟩, hfix⟩)
    · cases x with | inl _ => cases hsw | inr b' => cases hsw; exact Or.inl hx
    · cases x with | inl _ => cases hsw; exact Or.inr ⟨a', hx, hfix⟩ | inr _ => cases hsw
  · rintro (hb | ⟨a', ha', hfix⟩)
    · exact Or.inl ⟨Sum.inr b, hb, rfl⟩
    · exact Or.inr ⟨a', ⟨Sum.inl a', ha', rfl⟩, hfix⟩
private lemma pfunElgotIter_fwd_eq {f : α →. α ⊕ β} {a a' : α} (ha' : Sum.inl a' ∈ f a) :
    pfunElgotIter f a = pfunElgotIter f a' :=
  PFun.fix_fwd_eq (by rw [PFun.mem_map]; exact ⟨Sum.inl a', ha', rfl⟩)
private lemma pfunElgotIter_induction {f : α →. α ⊕ β} {a : α} {b : β} {P : α → Prop}
    (h : b ∈ pfunElgotIter f a) (hbase : ∀ a₀, Sum.inr b ∈ f a₀ → P a₀)
    (hstep : ∀ a₀ a', Sum.inl a' ∈ f a₀ → b ∈ pfunElgotIter f a' → P a' → P a₀) : P a := by
  dsimp only [pfunElgotIter] at h
  refine PFun.fixInduction' h (fun a₀ hs => ?_) (fun a₀ a' hrec hs₁ ih => ?_)
  · simp only [PFun.mem_map, Sum.swap] at hs; rcases hs with ⟨x, hx, hsw⟩
    cases x with | inl _ => cases hsw | inr _ => cases hsw; exact hbase a₀ hx
  · simp only [PFun.mem_map, Sum.swap] at hs₁; rcases hs₁ with ⟨x, hx, hsw⟩
    cases x with
    | inr _ => cases hsw
    | inl _ => rw [Sum.inr.inj hsw] at hx; exact hstep a₀ a' hx hrec ih

/-- **Unfolding / fixpoint law**: `f† = f ; [f†, id]`. -/
theorem pfunElgotIter_unfold (f : α →. α ⊕ β) :
    pfunElgotIter f = pfunElgotSeq f (pfunElgotSumElim (pfunElgotIter f) (PFun.id β)) := by
  ext a b; rw [pfunElgotIter_mem_iff, pfunElgotSeq_mem_iff]; constructor
  · rintro (hb | ⟨a', ha', hrec⟩)
    exacts [⟨Sum.inr b, hb, Part.mem_some _⟩, ⟨Sum.inl a', ha', hrec⟩]
  · rintro ⟨x, hx, hbx⟩; cases x with
    | inl a' => exact Or.inr ⟨a', hx, hbx⟩
    | inr _ => rw [mem_elim_inr_iff] at hbx; exact Or.inl (hbx ▸ hx)

private lemma pfunElgotIter_congr_apply {f : α →. α ⊕ β} {a a' : α} (h : f a = f a') :
    pfunElgotIter f a = pfunElgotIter f a' := by
  ext b; rw [congrFun (pfunElgotIter_unfold f) a, congrFun (pfunElgotIter_unfold f) a']
  change b ∈ (f a).bind _ ↔ b ∈ (f a').bind _; rw [h]

/-- **Park induction principle**: every pre-fixed point lies above `f†`. -/
theorem pfunElgotIter_park {f : α →. α ⊕ β} {g : α →. β}
    (hg : PFunLe (pfunElgotSeq f (pfunElgotSumElim g (PFun.id β))) g) :
    PFunLe (pfunElgotIter f) g := by
  rw [pfunLe_def] at hg ⊢; intro a b h
  exact pfunElgotIter_induction (P := fun x => b ∈ g x) h
    (fun a₀ hx => hg a₀ b ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr b, hx, by simp⟩))
    (fun a₀ a' hx _ ih => hg a₀ b ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a', hx, ih⟩))

/-- **Least pre-fixed point** and **least fixed point** under `pfunDomainOrder`. -/
theorem pfunElgotIter_isLeast_preFixedPt (f : α →. α ⊕ β) :
    @IsLeast (α →. β) (pfunDomainOrder α β).toLE
      {g : α →. β | PFunLe (pfunElgotSeq f (pfunElgotSumElim g (PFun.id β))) g}
      (pfunElgotIter f) :=
  ⟨by change PFunLe _ _; rw [← pfunElgotIter_unfold f]; exact pfunLe_refl _,
   fun _ hg => pfunElgotIter_park hg⟩
theorem pfunElgotIter_isLeast_fixedPt (f : α →. α ⊕ β) :
    @IsLeast (α →. β) (pfunDomainOrder α β).toLE
      {g : α →. β | g = pfunElgotSeq f (pfunElgotSumElim g (PFun.id β))} (pfunElgotIter f) :=
  ⟨pfunElgotIter_unfold f, fun g hg => pfunElgotIter_park (hg ▸ pfunLe_refl g)⟩

/-- **Naturality law**: `f† ; g = (f ; (id ⊕ g))†`. -/
theorem pfunElgotIter_natural (f : α →. α ⊕ β) (g : β →. γ) :
    pfunElgotSeq (pfunElgotIter f) g =
      pfunElgotIter (pfunElgotSeq f (pfunElgotSumMap (PFun.id α) g)) := by
  apply pfunLe_antisymm
  · rw [pfunLe_def]; intro a c hc; rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨b, hb, hcg⟩
    refine pfunElgotIter_induction (P := fun x =>
      c ∈ pfunElgotIter (pfunElgotSeq f (pfunElgotSumMap (PFun.id α) g)) x) hb
      (fun _ hx => (pfunElgotIter_mem_iff _ _ _).mpr (Or.inl ((pfunElgotSeq_mem_iff _ _ _ _).mpr
        ⟨Sum.inr b, hx, by rw [pfunElgotSumMap_inr, Part.mem_map_iff]; exact ⟨c, hcg, rfl⟩⟩)))
      (fun _ a' hx _ ih => (pfunElgotIter_mem_iff _ _ _).mpr (Or.inr ⟨a',
        (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a', hx, by
          rw [pfunElgotSumMap_inl, Part.mem_map_iff]; exact ⟨a', by simp, rfl⟩⟩, ih⟩))
  · refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a c hc
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨y, hy, hcy⟩
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hy with ⟨x, hx, hyx⟩; cases x with
    | inl a' =>
      rw [pfunElgotSumMap_inl, Part.mem_map_iff] at hyx; rcases hyx with ⟨a₀, ha₀, rfl⟩
      simp only [PFun.id_apply, Part.mem_some_iff] at ha₀
      rw [pfunElgotSumElim_inl, pfunElgotSeq_mem_iff] at hcy; rcases hcy with ⟨b, hba', hcb⟩
      exact (pfunElgotSeq_mem_iff _ _ _ _).mpr
        ⟨b, (pfunElgotIter_mem_iff f a b).mpr (Or.inr ⟨a', hx, ha₀ ▸ hba'⟩), hcb⟩
    | inr b =>
      rw [pfunElgotSumMap_inr, Part.mem_map_iff] at hyx; rcases hyx with ⟨c', hc', rfl⟩
      rw [mem_elim_inr_iff] at hcy; subst hcy
      exact (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨b, (pfunElgotIter_mem_iff f a b).mpr (Or.inl hx),
        hc'⟩

private lemma pfunElgotIter_dinatural_le (f : α →. β ⊕ γ) (g : β →. α ⊕ γ) :
    PFunLe (pfunElgotIter (pfunElgotSeq f (pfunElgotSumElim g (PFun.lift (Sum.inr : γ → α ⊕ γ)))))
      (pfunElgotSeq f (pfunElgotSumElim
        (pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim f (PFun.lift (Sum.inr : γ → β ⊕ γ)))))
        (PFun.id γ))) := by
  let G := pfunElgotSeq g (pfunElgotSumElim f (PFun.lift (Sum.inr : γ → β ⊕ γ)))
  refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a c hc
  rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨x, hxF, hcx⟩
  rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hxF with ⟨y, hyf, hxy⟩; cases y with
  | inr _ =>
    simp only [pfunElgotSumElim_inr, PFun.coe_val, Part.mem_some_iff] at hxy; subst hxy
    rw [mem_elim_inr_iff] at hcx; subst hcx
    exact (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr c, hyf, by simp⟩
  | inl b =>
    rw [pfunElgotSumElim_inl] at hxy; refine (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl b, hyf, ?_⟩
    cases x with
    | inr _ =>
      rw [mem_elim_inr_iff] at hcx; subst hcx
      exact (pfunElgotIter_mem_iff G b c).mpr
        (Or.inl ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr c, hxy, by simp⟩))
    | inl a' =>
      rw [pfunElgotSumElim_inl, pfunElgotSeq_mem_iff] at hcx; rcases hcx with ⟨z, hzf, hcz⟩
      cases z with
      | inr _ =>
        rw [mem_elim_inr_iff] at hcz; subst hcz
        exact (pfunElgotIter_mem_iff G b c).mpr
          (Or.inl ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a', hxy, hzf⟩))
      | inl b' =>
        exact (pfunElgotIter_mem_iff G b c).mpr
          (Or.inr ⟨b', (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a', hxy, hzf⟩, hcz⟩)

/-- **Dinaturality law**: `(f ; [g, inr])† = f ; [(g ; [f, inr])†, id]`. -/
theorem pfunElgotIter_dinatural (f : α →. β ⊕ γ) (g : β →. α ⊕ γ) :
    pfunElgotIter (pfunElgotSeq f (pfunElgotSumElim g (PFun.lift Sum.inr))) =
      pfunElgotSeq f (pfunElgotSumElim
        (pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim f (PFun.lift Sum.inr)))) (PFun.id γ)) := by
  let F := pfunElgotSeq f (pfunElgotSumElim g (PFun.lift (Sum.inr : γ → α ⊕ γ)))
  apply pfunLe_antisymm (pfunElgotIter_dinatural_le f g)
  refine pfunLe_trans (pfunElgotSeq_mono (pfunLe_refl f)
    (pfunElgotSumElim_mono (pfunElgotIter_dinatural_le g f) (pfunLe_refl (PFun.id γ)))) ?_
  rw [pfunLe_def]; intro a c hc; rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨x, hxf, hcx⟩
  rw [pfunElgotIter_unfold F, pfunElgotSeq_mem_iff]; cases x with
  | inr _ =>
    rw [mem_elim_inr_iff] at hcx; subst hcx
    exact ⟨Sum.inr c, (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr c, hxf, by simp⟩, by simp⟩
  | inl b =>
    rw [pfunElgotSumElim_inl, pfunElgotSeq_mem_iff] at hcx; rcases hcx with ⟨y, hyg, hcy⟩
    exact ⟨y, (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl b, hxf, hyg⟩, hcy⟩

/-- **Codiagonal law**: `(f†)† = (f ; [inl, id])†`. -/
theorem pfunElgotIter_codiagonal (f : α →. α ⊕ (α ⊕ β)) :
    pfunElgotIter (pfunElgotIter f) =
      pfunElgotIter (pfunElgotSeq f (PFun.lift (Sum.elim Sum.inl id))) := by
  apply pfunLe_antisymm
  · refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a b hb
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨y, hy, hby⟩
    refine pfunElgotIter_induction (P := fun x =>
      b ∈ pfunElgotIter (pfunElgotSeq f (PFun.lift (Sum.elim Sum.inl id))) x) hy ?_ ?_
    · intro _ hx; cases y with
      | inl a' =>
        exact (pfunElgotIter_mem_iff _ _ _).mpr (Or.inr ⟨a',
          (mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inl a'), hx, rfl⟩, hby⟩)
      | inr _ =>
        rw [mem_elim_inr_iff] at hby; subst hby
        exact (pfunElgotIter_mem_iff _ _ _).mpr
          (Or.inl ((mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inr b), hx, rfl⟩))
    · intro _ a' hx _ ih; exact (pfunElgotIter_mem_iff _ _ _).mpr
        (Or.inr ⟨a', (mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inl a', hx, rfl⟩, ih⟩)
  · refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a b hb
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨y, hyH, hby⟩
    rcases (mem_seq_lift_right_iff _ _ _ _).mp hyH with ⟨x, hxf, rfl⟩
    rcases x with a' | a' | b'
    · rw [Sum.elim_inl, pfunElgotSumElim_inl] at hby
      rw [pfunElgotIter_congr_apply (pfunElgotIter_fwd_eq hxf)]; exact hby
    · exact (pfunElgotIter_mem_iff (pfunElgotIter f) a b).mpr
        (Or.inr ⟨a', (pfunElgotIter_mem_iff f a (Sum.inl a')).mpr (Or.inl hxf), hby⟩)
    · rw [Sum.elim_inr, id_eq, mem_elim_inr_iff] at hby; subst hby
      exact (pfunElgotIter_mem_iff (pfunElgotIter f) a b).mpr
        (Or.inl ((pfunElgotIter_mem_iff f a (Sum.inr b)).mpr (Or.inl hxf)))

/-- **General Kleisli uniformity law** in `PFun`: if `f ; (h ⊕ id) = h ; g`, then `f† = h ; g†`. -/
theorem pfunElgotIter_uniform_partial {α' : Type z} (h : α →. α')
    (f : α →. α ⊕ β) (g : α' →. α' ⊕ β)
    (hsq : pfunElgotSeq f (pfunElgotSumMap h (PFun.id β)) = pfunElgotSeq h g) :
    pfunElgotIter f = pfunElgotSeq h (pfunElgotIter g) := by
  apply pfunLe_antisymm
  · refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a b hb
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨x, hxf, hbx⟩
    have hxSq : ∃ y, y ∈ pfunElgotSeq f (pfunElgotSumMap h (PFun.id β)) a ∧
        b ∈ pfunElgotSumElim (pfunElgotIter g) (PFun.id β) y := by
      cases x with
      | inl a₁ =>
        rw [pfunElgotSumElim_inl, pfunElgotSeq_mem_iff] at hbx; rcases hbx with ⟨a₁', ha₁', hbg⟩
        exact ⟨Sum.inl a₁', (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a₁, hxf, by
          rw [pfunElgotSumMap_inl, Part.mem_map_iff]; exact ⟨a₁', ha₁', rfl⟩⟩, hbg⟩
      | inr _ =>
        rw [mem_elim_inr_iff] at hbx; subst hbx
        exact ⟨Sum.inr b, (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr b, hxf, by
          rw [pfunElgotSumMap_inr, Part.mem_map_iff]; exact ⟨b, by simp, rfl⟩⟩, by simp⟩
    rw [hsq] at hxSq; rcases hxSq with ⟨y, hy, hby⟩
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hy with ⟨a', ha', hyg⟩
    refine (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨a', ha', ?_⟩
    rw [pfunElgotIter_unfold g, pfunElgotSeq_mem_iff]; exact ⟨y, hyg, hby⟩
  · rw [pfunLe_def]; intro a b hb; rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨a', ha', hbg⟩
    refine pfunElgotIter_induction (P := fun x => ∀ a, x ∈ h a → b ∈ pfunElgotIter f a) hbg
      ?_ ?_ a ha'
    · intro a_final hx a ha
      have hm : Sum.inr b ∈ pfunElgotSeq h g a :=
        (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨a_final, ha, hx⟩
      rw [← hsq, pfunElgotSeq_mem_iff] at hm; rcases hm with ⟨s, hsf, hsmap⟩; cases s with
      | inl _ => rw [pfunElgotSumMap_inl, Part.mem_map_iff] at hsmap; cases hsmap.choose_spec.2
      | inr _ =>
        rw [pfunElgotSumMap_inr, Part.mem_map_iff] at hsmap; rcases hsmap with ⟨b₀, hb₀, hEq⟩
        simp only [PFun.id_apply, Part.mem_some_iff] at hb₀; subst hb₀; cases hEq
        exact (pfunElgotIter_mem_iff f a b).mpr (Or.inl hsf)
    · intro a₀' a'' hx _ ih a₀ ha₀
      have hm : Sum.inl a'' ∈ pfunElgotSeq h g a₀ :=
        (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨a₀', ha₀, hx⟩
      rw [← hsq, pfunElgotSeq_mem_iff] at hm; rcases hm with ⟨s, hsf, hsmap⟩; cases s with
      | inl a₁ =>
        rw [pfunElgotSumMap_inl, Part.mem_map_iff] at hsmap; rcases hsmap with ⟨a₀'', ha₀'', hEq⟩
        cases hEq; exact (pfunElgotIter_mem_iff f a₀ b).mpr (Or.inr ⟨a₁, hsf, ih a₁ ha₀''⟩)
      | inr _ => rw [pfunElgotSumMap_inr, Part.mem_map_iff] at hsmap; cases hsmap.choose_spec.2

/-- **Bloom–Ésik uniformity law** for total deterministic maps `h : α → α'` (`PFun.lift h`). -/
theorem pfunElgotIter_uniform {α' : Type z} (h : α → α') (f : α →. α ⊕ β) (g : α' →. α' ⊕ β)
    (hsq : pfunElgotSeq f (pfunElgotSumMap (PFun.lift h) (PFun.id β)) =
      pfunElgotSeq (PFun.lift h) g) :
    pfunElgotIter f = pfunElgotSeq (PFun.lift h) (pfunElgotIter g) :=
  pfunElgotIter_uniform_partial (PFun.lift h) f g hsq

theorem pfunElgotIter_uniform_id (f g : α →. α ⊕ β)
    (hsq : pfunElgotSeq f (pfunElgotSumMap (PFun.id α) (PFun.id β)) =
      pfunElgotSeq (PFun.id α) g) : pfunElgotIter f = pfunElgotIter g := by
  simpa only [pfunElgotSeq_id_left] using pfunElgotIter_uniform_partial (PFun.id α) f g hsq

theorem pfunElgotIter_not_uncomposed_uniform_pfunEmpty :
    ∃ (f g : Unit →. Unit ⊕ Unit),
      let h : Unit →. Unit := pfunEmpty Unit Unit
      pfunElgotSeq f (pfunElgotSumMap h (PFun.id Unit)) = pfunElgotSeq h g ∧
        pfunElgotIter f ≠ pfunElgotIter g := by
  let f : Unit →. Unit ⊕ Unit := PFun.lift fun _ => Sum.inl ()
  let g : Unit →. Unit ⊕ Unit := PFun.lift fun _ => Sum.inr ()
  refine ⟨f, g, ?_, fun hEq => ?_⟩
  · ext u x; rw [pfunElgotSeq_mem_iff, pfunElgotSeq_mem_iff]
    refine ⟨?_, fun ⟨_, ha, _⟩ => False.elim (not_mem_pfunEmpty _ _ ha)⟩
    rintro ⟨s, hs, hxs⟩; simp only [f, PFun.coe_val, Part.mem_some_iff] at hs; subst hs
    rw [pfunElgotSumMap_inl, Part.mem_map_iff] at hxs
    exact False.elim (not_mem_pfunEmpty _ _ hxs.choose_spec.1)
  · have hm : () ∈ pfunElgotIter g () := (pfunElgotIter_mem_iff g () ()).mpr (Or.inl (by simp [g]))
    rw [← hEq] at hm
    have hle : PFunLe (pfunElgotIter f) (pfunEmpty Unit Unit) := by
      refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a b hb
      rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨x, hx, hbx⟩
      simp only [f, PFun.coe_val, Part.mem_some_iff] at hx; subst hx; exact hbx
    exact not_mem_pfunEmpty () () ((pfunLe_def _ _).mp hle () () hm)

theorem pfunElgotIter_not_laxUniform_pfunEmpty :
    ∃ (f g : Unit →. Unit ⊕ Unit),
      let h : Unit →. Unit := pfunEmpty Unit Unit
      PFunLe (pfunElgotSeq h g) (pfunElgotSeq f (pfunElgotSumMap h (PFun.id Unit))) ∧
        pfunElgotIter f ≠ pfunElgotSeq h (pfunElgotIter g) := by
  let f : Unit →. Unit ⊕ Unit := PFun.lift fun _ => Sum.inr ()
  let g : Unit →. Unit ⊕ Unit := PFun.lift fun _ => Sum.inr ()
  refine ⟨f, g, (pfunLe_def _ _).mpr fun u x hx => ?_, fun hEq => ?_⟩
  · rw [pfunElgotSeq_mem_iff] at hx; exact False.elim (not_mem_pfunEmpty _ _ hx.choose_spec.1)
  · have hm : () ∈ pfunElgotIter f () := (pfunElgotIter_mem_iff f () ()).mpr (Or.inl (by simp [f]))
    rw [hEq, pfunElgotSeq_mem_iff] at hm; exact not_mem_pfunEmpty _ _ hm.choose_spec.1

/-- Reassociation map `α ⊕ (β ⊕ γ) → (α ⊕ β) ⊕ γ` used in Bekič pairing. -/
@[expose] def pfunElgotSumAssocInv (α : Type u) (β : Type v) (γ : Type w) :
    α ⊕ (β ⊕ γ) → (α ⊕ β) ⊕ γ :=
  Sum.elim (fun a => Sum.inl (Sum.inl a)) (Sum.elim (fun b => Sum.inl (Sum.inr b)) Sum.inr)
@[simp] theorem pfunElgotSumAssocInv_inl (a : α) :
    pfunElgotSumAssocInv α β γ (Sum.inl a) = Sum.inl (Sum.inl a) := rfl
@[simp] theorem pfunElgotSumAssocInv_inr_inl (b : β) :
    pfunElgotSumAssocInv α β γ (Sum.inr (Sum.inl b)) = Sum.inl (Sum.inr b) := rfl
@[simp] theorem pfunElgotSumAssocInv_inr_inr (c : γ) :
    pfunElgotSumAssocInv α β γ (Sum.inr (Sum.inr c)) = Sum.inr c := rfl

private lemma pfunElgotIter_bekic_le (f : α →. α ⊕ (β ⊕ γ)) (g : β →. α ⊕ (β ⊕ γ)) :
    let h := pfunElgotSeq (pfunElgotSumElim f g) (PFun.lift (pfunElgotSumAssocInv α β γ))
    let u := pfunElgotIter f
    let rhsB := pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim u (PFun.id (β ⊕ γ))))
    let rhsA := pfunElgotSeq u (pfunElgotSumElim rhsB (PFun.id γ))
    PFunLe (pfunElgotIter h) (pfunElgotSumElim rhsA rhsB) := by
  intro h u rhsB rhsA; let g_u := pfunElgotSeq g (pfunElgotSumElim u (PFun.id (β ⊕ γ)))
  refine pfunElgotIter_park ?_; rw [pfunLe_def]; rintro (a | b) c hc
  · rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨y, hyh, hcy⟩
    rcases (mem_seq_lift_right_iff _ _ _ _).mp hyh with ⟨z, hzf, rfl⟩
    rw [pfunElgotSumElim_inl] at hzf; rcases z with a' | b' | c'
    · simp only [pfunElgotSumAssocInv_inl, pfunElgotSumElim_inl] at hcy
      change c ∈ rhsA a; change c ∈ rhsA a' at hcy; rw [pfunElgotSeq_mem_iff] at hcy ⊢
      rcases hcy with ⟨w, hwu, hcw⟩
      exact ⟨w, (pfunElgotIter_mem_iff f a w).mpr (Or.inr ⟨a', hzf, hwu⟩), hcw⟩
    · simp only [pfunElgotSumAssocInv_inr_inl, pfunElgotSumElim_inl, pfunElgotSumElim_inr] at hcy
      exact (pfunElgotSeq_mem_iff _ _ _ _).mpr
        ⟨Sum.inl b', (pfunElgotIter_mem_iff f a _).mpr (Or.inl hzf), hcy⟩
    · rw [pfunElgotSumAssocInv_inr_inr, mem_elim_inr_iff] at hcy; subst hcy
      exact (pfunElgotSeq_mem_iff _ _ _ _).mpr
        ⟨Sum.inr c, (pfunElgotIter_mem_iff f a _).mpr (Or.inl hzf), by simp⟩
  · rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨y, hyh, hcy⟩
    rcases (mem_seq_lift_right_iff _ _ _ _).mp hyh with ⟨z, hzg, rfl⟩
    rw [pfunElgotSumElim_inr] at hzg; rcases z with a' | b' | c'
    · simp only [pfunElgotSumAssocInv_inl, pfunElgotSumElim_inl] at hcy
      change c ∈ rhsB b; rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hcy with ⟨w, hwu, hcw⟩
      have hwgu : w ∈ g_u b := (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inl a', hzg, hwu⟩
      rcases w with b' | _
      · exact (pfunElgotIter_mem_iff g_u b c).mpr (Or.inr ⟨b', hwgu, hcw⟩)
      · rw [mem_elim_inr_iff] at hcw; subst hcw
        exact (pfunElgotIter_mem_iff g_u b c).mpr (Or.inl hwgu)
    · simp only [pfunElgotSumAssocInv_inr_inl, pfunElgotSumElim_inl, pfunElgotSumElim_inr] at hcy
      exact (pfunElgotIter_mem_iff g_u b c).mpr
        (Or.inr ⟨b', (pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inl b'), hzg, by simp⟩, hcy⟩)
    · rw [pfunElgotSumAssocInv_inr_inr, mem_elim_inr_iff] at hcy; subst hcy
      exact (pfunElgotIter_mem_iff g_u b c).mpr
        (Or.inl ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inr c), hzg, by simp⟩))

/-- **Bekič pairing law** for mutual `PFun` iteration over `α ⊕ β`. -/
theorem pfunElgotIter_bekic (f : α →. α ⊕ (β ⊕ γ)) (g : β →. α ⊕ (β ⊕ γ)) :
    let h := pfunElgotSeq (pfunElgotSumElim f g) (PFun.lift (pfunElgotSumAssocInv α β γ))
    let u := pfunElgotIter f
    let rhsB := pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim u (PFun.id (β ⊕ γ))))
    let rhsA := pfunElgotSeq u (pfunElgotSumElim rhsB (PFun.id γ))
    pfunElgotIter h = pfunElgotSumElim rhsA rhsB := by
  intro h u rhsB rhsA; apply pfunLe_antisymm (pfunElgotIter_bekic_le f g)
  let lhsA : α →. γ := pfunElgotSeq (PFun.lift Sum.inl) (pfunElgotIter h)
  let lhsB : β →. γ := pfunElgotSeq (PFun.lift Sum.inr) (pfunElgotIter h)
  have hlhsA : ∀ a c, c ∈ lhsA a ↔ c ∈ pfunElgotIter h (Sum.inl a) :=
    fun a c => mem_seq_lift_left_iff _ _ _ _
  have hlhsB : ∀ b c, c ∈ lhsB b ↔ c ∈ pfunElgotIter h (Sum.inr b) :=
    fun b c => mem_seq_lift_left_iff _ _ _ _
  have hu_le : PFunLe (pfunElgotSeq u (pfunElgotSumElim lhsB (PFun.id γ))) lhsA := by
    rw [pfunLe_def]; intro a c hc; rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨x, hxu, hcx⟩
    refine pfunElgotIter_induction (P := fun y => c ∈ lhsA y) hxu ?_ ?_
    · intro y₀ hyf; rw [hlhsA, pfunElgotIter_mem_iff]; cases x with
      | inl b =>
        rw [pfunElgotSumElim_inl, hlhsB] at hcx
        exact Or.inr ⟨Sum.inr b, (mem_seq_lift_right_iff _ _ _ _).mpr
          ⟨Sum.inr (Sum.inl b), hyf, rfl⟩, hcx⟩
      | inr _ =>
        rw [mem_elim_inr_iff] at hcx; subst hcx
        exact Or.inl ((mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inr c), hyf, rfl⟩)
    · intro y₀ a' hyf _ ih; rw [hlhsA] at ih ⊢; rw [pfunElgotIter_mem_iff]
      exact Or.inr ⟨Sum.inl a', (mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inl a', hyf, rfl⟩, ih⟩
  have hrhsB_le : PFunLe rhsB lhsB := by
    refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro b c hc
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hc with ⟨w, hwg, hcw⟩
    rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hwg with ⟨z, hzg, hwz⟩
    rw [hlhsB, pfunElgotIter_mem_iff]; cases z with
    | inl a =>
      rw [pfunElgotSumElim_inl] at hwz
      have hca := (hlhsA a c).mp ((pfunLe_def _ _).mp hu_le a c
        ((pfunElgotSeq_mem_iff _ _ _ _).mpr ⟨w, hwz, hcw⟩))
      exact Or.inr ⟨Sum.inl a, (mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inl a, hzg, rfl⟩, hca⟩
    | inr _ =>
      rw [mem_elim_inr_iff] at hwz; subst hwz; cases w with
      | inl b' =>
        rw [pfunElgotSumElim_inl, hlhsB] at hcw
        exact Or.inr ⟨Sum.inr b', (mem_seq_lift_right_iff _ _ _ _).mpr
          ⟨Sum.inr (Sum.inl b'), hzg, rfl⟩, hcw⟩
      | inr _ =>
        rw [mem_elim_inr_iff] at hcw; subst hcw
        exact Or.inl ((mem_seq_lift_right_iff _ _ _ _).mpr ⟨Sum.inr (Sum.inr c), hzg, rfl⟩)
  have hrhsA_le : PFunLe rhsA lhsA := pfunLe_trans
    (pfunElgotSeq_mono (pfunLe_refl u)
      (pfunElgotSumElim_mono hrhsB_le (pfunLe_refl (PFun.id γ)))) hu_le
  rw [pfunLe_def]; rintro (a | b) c hc
  · exact (hlhsA a c).mp ((pfunLe_def _ _).mp hrhsA_le a c hc)
  · exact (hlhsB b c).mp ((pfunLe_def _ _).mp hrhsB_le b c hc)

/-- Bridge to `PaperLib.Data.StreamSeqPFunDomain.whileLoopDenotation`. -/
theorem pfunElgotIter_eq_whileLoopDenotation {σ : Type u} (cond : σ → Bool) (body : σ →. σ) :
    pfunElgotIter (PFun.map Sum.swap (PaperLib.Data.StreamSeqPFunDomain.whileLoopStep cond body)) =
      PaperLib.Data.StreamSeqPFunDomain.whileLoopDenotation cond body := by
  rw [PaperLib.Data.StreamSeqPFunDomain.whileLoopDenotation_eq_pfunFix]
  dsimp only [pfunElgotIter]
  congr 1; ext s x; simp only [PFun.mem_map]
  refine ⟨fun ⟨_, ⟨z, ha, h1⟩, h2⟩ => ?_, fun hx => ⟨x.swap, ⟨x, hx, rfl⟩, Sum.swap_swap x⟩⟩
  rw [← h2, ← h1, Sum.swap_swap]; exact ha

/-- One-step countdown transition for addition on `ℕ × ℕ`, and concrete witnesses. -/
@[expose] def pfunElgotCountdownStep : ℕ × ℕ →. (ℕ × ℕ) ⊕ ℕ :=
  PFun.lift fun p => match p.1 with | 0 => Sum.inr p.2 | n + 1 => Sum.inl (n, p.2 + 1)
theorem pfunElgotIter_countdown_apply (a b : ℕ) :
    pfunElgotIter pfunElgotCountdownStep (a, b) = Part.some (a + b) := by
  induction a generalizing b with
  | zero =>
    rw [Part.eq_some_iff, pfunElgotIter_mem_iff]; exact Or.inl (by simp [pfunElgotCountdownStep])
  | succ n ih =>
    have hs : Sum.inl (n, b + 1) ∈ pfunElgotCountdownStep (n + 1, b) := by
      simp [pfunElgotCountdownStep]
    rw [pfunElgotIter_fwd_eq hs, ih (b + 1), Nat.add_right_comm, Nat.add_assoc]
theorem pfunElgotIter_countdown_dom (a b : ℕ) :
    (a, b) ∈ (pfunElgotIter pfunElgotCountdownStep).Dom := by
  rw [PFun.mem_dom]; exact ⟨a + b, by rw [pfunElgotIter_countdown_apply]; exact Part.mem_some _⟩
/-- Purely divergent transition `a ↦ Sum.inl a` on `α →. α ⊕ β`. -/
@[expose] def pfunElgotDivergeStep (α : Type u) (β : Type v) : α →. α ⊕ β := PFun.lift Sum.inl
theorem pfunElgotIter_diverge_eq_empty (α : Type u) (β : Type v) :
    pfunElgotIter (pfunElgotDivergeStep α β) = pfunEmpty α β := by
  rw [← pfunLe_pfunEmpty_iff]; refine pfunElgotIter_park ?_; rw [pfunLe_def]; intro a b hb
  rcases (pfunElgotSeq_mem_iff _ _ _ _).mp hb with ⟨x, hx, hbx⟩
  simp only [pfunElgotDivergeStep, PFun.coe_val, Part.mem_some_iff] at hx; subst hx; exact hbx

/-- Bundled theorem for Bloom–Ésik Conway and Elgot iteration on `PFun`. -/
theorem pfun_conwayElgotIteration_leastDefinedFix :
    (∀ {α : Type u} {β : Type v} (f : α →. α ⊕ β),
      pfunElgotIter f = pfunElgotSeq f (pfunElgotSumElim (pfunElgotIter f) (PFun.id β)) ∧
      @IsLeast (α →. β) (pfunDomainOrder α β).toLE
        {g : α →. β | g = pfunElgotSeq f (pfunElgotSumElim g (PFun.id β))} (pfunElgotIter f) ∧
      (∀ g : α →. β, PFunLe (pfunElgotSeq f (pfunElgotSumElim g (PFun.id β))) g →
        PFunLe (pfunElgotIter f) g)) ∧
    (∀ {α : Type u} {β : Type v} {γ : Type w} (f : α →. α ⊕ β) (g : β →. γ),
      pfunElgotSeq (pfunElgotIter f) g =
        pfunElgotIter (pfunElgotSeq f (pfunElgotSumMap (PFun.id α) g))) ∧
    (∀ {α : Type u} {β : Type v} {γ : Type w} (f : α →. β ⊕ γ) (g : β →. α ⊕ γ),
      pfunElgotIter (pfunElgotSeq f (pfunElgotSumElim g (PFun.lift Sum.inr))) =
        pfunElgotSeq f (pfunElgotSumElim
          (pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim f (PFun.lift Sum.inr))))
          (PFun.id γ))) ∧
    (∀ {α : Type u} {β : Type v} (f : α →. α ⊕ (α ⊕ β)),
      pfunElgotIter (pfunElgotIter f) =
        pfunElgotIter (pfunElgotSeq f (PFun.lift (Sum.elim Sum.inl id)))) ∧
    (∀ {α : Type u} {α' : Type z} {β : Type v} (h : α → α') (f : α →. α ⊕ β) (g : α' →. α' ⊕ β),
      pfunElgotSeq f (pfunElgotSumMap (PFun.lift h) (PFun.id β)) = pfunElgotSeq (PFun.lift h) g →
      pfunElgotIter f = pfunElgotSeq (PFun.lift h) (pfunElgotIter g)) ∧
    (∀ {α : Type u} {β : Type v} {γ : Type w} (f : α →. α ⊕ (β ⊕ γ)) (g : β →. α ⊕ (β ⊕ γ)),
      let h := pfunElgotSeq (pfunElgotSumElim f g) (PFun.lift (pfunElgotSumAssocInv α β γ))
      let u := pfunElgotIter f
      let rhsB := pfunElgotIter (pfunElgotSeq g (pfunElgotSumElim u (PFun.id (β ⊕ γ))))
      let rhsA := pfunElgotSeq u (pfunElgotSumElim rhsB (PFun.id γ))
      pfunElgotIter h = pfunElgotSumElim rhsA rhsB) ∧
    (∃ (f g : Unit →. Unit ⊕ Unit),
      let h : Unit →. Unit := pfunEmpty Unit Unit
      pfunElgotSeq f (pfunElgotSumMap h (PFun.id Unit)) = pfunElgotSeq h g ∧
        pfunElgotIter f ≠ pfunElgotIter g) ∧
    ((∀ a b : ℕ, pfunElgotIter pfunElgotCountdownStep (a, b) = Part.some (a + b)) ∧
     (∀ (α : Type u) (β : Type v), pfunElgotIter (pfunElgotDivergeStep α β) = pfunEmpty α β)) :=
  ⟨fun f => ⟨pfunElgotIter_unfold f, pfunElgotIter_isLeast_fixedPt f, fun _ => pfunElgotIter_park⟩,
   pfunElgotIter_natural, pfunElgotIter_dinatural, pfunElgotIter_codiagonal,
   pfunElgotIter_uniform, pfunElgotIter_bekic, pfunElgotIter_not_uncomposed_uniform_pfunEmpty,
   ⟨pfunElgotIter_countdown_apply, pfunElgotIter_diverge_eq_empty⟩⟩

end ConwayElgotIteration

end PaperLib.Data.OptionPFunRelTarski
