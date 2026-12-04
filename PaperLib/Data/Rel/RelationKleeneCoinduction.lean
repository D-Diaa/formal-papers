module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Stream.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Basic.Rel
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Stream.Init
import Mathlib.Logic.Relation
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Disjoint
import Mathlib.Order.Lattice
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.TFAE

/-!
# Tarski Relation Algebras, Kleene Algebra with Tests, and Stream Coinduction

This module develops three interconnected algebraic and coalgebraic calculi for binary relations,
program verification, and infinite streams, proved completely under standard Lean axioms:

1. **Tarski relation algebra laws**: Extending `RelationAlgebra` and `FullRelAlgebra`, we prove the
   six-way Tarski--Schröder equivalence (`tarskiRelation_schroeder_equivs`), left and right Dedekind
   modular inequalities (`tarskiRelation_dedekind_left`, `tarskiRelation_dedekind_right`), the full
   Dedekind modular law (`tarskiRelation_dedekindSchroederLaw`), its specialization to binary
   relations `SetRel X X` (`setRel_dedekind_modular`), and a strictness witness on `Fin 2`.
2. **Kleene algebra star calculus and Kozen's Kleene algebra with tests (KAT)**: Over any
   `KleeneAlgebra`, we prove star unfolding, sliding (`kleeneStar_sliding`), denesting
   (`kleeneStar_denesting`), and the bisimulation transfer rule (`kleeneStar_bisim_rule`). We define
   Kozen's `KleeneAlgebraWithTests` typeclass, construct its canonical relational model on
   `FullRelAlgebra X` with tests `Set X` and reflexive-transitive closure star, encode partial
   correctness as `HoareTriple`, prove the Hoare rules (`hoareTriple_skip`, `hoareTriple_weaken`,
   `hoareTriple_seq`, `hoareTriple_cond`, `hoareTriple_while`), relate abstract KAT triples to
   relational partial correctness, and verify a concrete decrementing loop on `ℕ`.
3. **Rutten stream-coalgebra bisimulation coinduction and stream calculus**: On Mathlib's
   `Stream' α`, we define stream bisimulations (`IsStreamBisim`), prove coinductive extensionality
   (`streamBisim_coinduction_ext`) and characterization of greatest bisimilarity
   (`streamBisimilarity_eq_eq`), develop Rutten's stream derivative (`streamDerivative`) and
   convolution product (`streamConvolution`) satisfying the fundamental behavioral differential
   equation (`head_streamConvolution`, `streamDerivative_convolution`), prove up-to-context
   coinduction (`streamBisim_upToContext`) for congruence closure under equivalence, addition,
   scalar multiplication, and convolution, derive convolution ring laws and uniqueness of stream
   differential equations, and provide concrete geometric and Fibonacci stream witnesses.

## Main declarations

- Tarski relation algebras: `tarskiRelation_schroeder_equivs`, `tarskiRelation_schroeder_left`,
  `tarskiRelation_schroeder_right`, `tarskiRelation_dedekind_left`,
  `tarskiRelation_dedekind_right`, `tarskiRelation_dedekindSchroederLaw`,
  `setRel_dedekind_modular`, `exists_fullRelAlgebra_fin2_dedekind_strict`.
- Kleene algebra and KAT: `kleeneStar_unfold_left`, `kleeneStar_unfold_right`,
  `kleeneStar_sliding`, `kleeneStar_denesting`, `kleeneStar_bisim_rule`,
  `KleeneAlgebraWithTests`, `fullRelKStar`, `fullRelTest`, `instKleeneAlgebraFullRelAlgebra`,
  `instKleeneAlgebraWithTestsFullRelAlgebra`, `HoareTriple`, `hoareTriple_iff_eq`,
  `hoareTriple_iff_le`, `hoareTriple_skip`, `hoareTriple_weaken`, `hoareTriple_seq`,
  `hoareTriple_cond`, `hoareTriple_while`, `fullRel_hoareTriple_iff`,
  `nat_even_dec2_loop_hoareTriple`.
- Stream coalgebras and calculus: `IsStreamBisim`, `streamBisim_coinduction_ext`,
  `streamBisimilarity`, `streamBisimilarity_eq_eq`, `streamBisim_upToEquiv`, `streamDerivative`,
  `streamZero`, `streamOne`, `streamAdd`, `streamSmul`, `streamConvolution`,
  `head_streamConvolution`, `streamDerivative_convolution`, `StreamContextClosure`,
  `streamBisim_upToContext`, `streamConvolution_assoc`, `streamConvolution_comm`,
  `streamConvolutionODE_unique`, `streamAffineODE_unique`, `geomStream`, `geomStream_unique`,
  `fibStream`, `fibStream_unique`.
-/

public section

universe u v

namespace PaperLib.Data.Rel.RelationKleeneCoinduction

open PaperLib
open scoped Computability

/-! ### Section 1: Tarski Relation Algebra Schröder and Dedekind Laws -/

section TarskiRelationAlgebra

variable {α : Type u} [RelationAlgebra α]

/-- Six-way Tarski--Schröder equivalences relating composition, converse, complementation, and
disjointness in any Tarski relation algebra. -/
theorem tarskiRelation_schroeder_equivs (x y z : α) :
    List.TFAE
      [ x * y ≤ z
      , star x * zᶜ ≤ yᶜ
      , zᶜ * star y ≤ xᶜ
      , Disjoint (x * y) zᶜ
      , Disjoint (star x * zᶜ) y
      , Disjoint (zᶜ * star y) x ] := by
  tfae_have 1 ↔ 4 := disjoint_compl_right_iff.symm
  tfae_have 4 ↔ 5 := by
    rw [disjoint_iff, disjoint_iff, inf_comm (x * y) zᶜ,
      RelationAlgebra.inf_mul_eq_bot_iff_left, inf_comm]
  tfae_have 4 ↔ 6 := by
    rw [disjoint_iff, disjoint_iff, inf_comm (x * y) zᶜ,
      RelationAlgebra.inf_mul_eq_bot_iff, inf_comm]
  tfae_have 2 ↔ 5 := le_compl_iff_disjoint_right
  tfae_have 3 ↔ 6 := le_compl_iff_disjoint_right
  tfae_finish

/-- Left Schröder equivalence in a Tarski relation algebra: `x * y ≤ z ↔ star x * zᶜ ≤ yᶜ`. -/
theorem tarskiRelation_schroeder_left (x y z : α) : x * y ≤ z ↔ star x * zᶜ ≤ yᶜ :=
  (tarskiRelation_schroeder_equivs x y z).out 1 2

/-- Right Schröder equivalence in a Tarski relation algebra: `x * y ≤ z ↔ zᶜ * star y ≤ xᶜ`. -/
theorem tarskiRelation_schroeder_right (x y z : α) : x * y ≤ z ↔ zᶜ * star y ≤ xᶜ :=
  (tarskiRelation_schroeder_equivs x y z).out 1 3

/-- Left Dedekind modular inequality in a Tarski relation algebra. -/
theorem tarskiRelation_dedekind_left (r s t : α) :
    (r * s) ⊓ t ≤ (r ⊓ (t * star s)) * s := by
  have hsplit : r = (r ⊓ (t * star s)) ⊔ (r ⊓ (t * star s)ᶜ) := by
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hzero : ((r ⊓ (t * star s)ᶜ) * s) ⊓ t = ⊥ := by
    rw [inf_comm, RelationAlgebra.inf_mul_eq_bot_iff, inf_assoc, compl_inf_self, inf_bot_eq]
  calc
    (r * s) ⊓ t
        = (((r ⊓ (t * star s)) ⊔ (r ⊓ (t * star s)ᶜ)) * s) ⊓ t := by conv_lhs => rw [hsplit]
    _ = ((r ⊓ (t * star s)) * s ⊔ (r ⊓ (t * star s)ᶜ) * s) ⊓ t := by rw [RelationAlgebra.sup_mul]
    _ = ((r ⊓ (t * star s)) * s ⊓ t) ⊔ ((r ⊓ (t * star s)ᶜ) * s ⊓ t) := by rw [inf_sup_right]
    _ = (r ⊓ (t * star s)) * s ⊓ t := by rw [hzero, sup_bot_eq]
    _ ≤ (r ⊓ (t * star s)) * s := inf_le_left

/-- Right Dedekind modular inequality in a Tarski relation algebra, dual to
`tarskiRelation_dedekind_left` under relational converse. -/
theorem tarskiRelation_dedekind_right (r s t : α) :
    (r * s) ⊓ t ≤ r * (s ⊓ (star r * t)) := by
  rw [← RelationAlgebra.star_le_star_iff]
  have h := tarskiRelation_dedekind_left (star s) (star r) (star t)
  simpa only [RelationAlgebra.star_inf, RelationAlgebra.star_mul, star_star] using h

/-- Dedekind's full modular law in a Tarski relation algebra. -/
theorem tarskiRelation_dedekindSchroederLaw (r s t : α) :
    (r * s) ⊓ t ≤ (r ⊓ (t * star s)) * (s ⊓ (star r * t)) := by
  have h1 : (r * s) ⊓ t ≤ ((r ⊓ (t * star s)) * s) ⊓ t :=
    le_inf (tarskiRelation_dedekind_left r s t) inf_le_right
  have h2 := tarskiRelation_dedekind_right (r ⊓ (t * star s)) s t
  have h3 : star (r ⊓ (t * star s)) * t ≤ star r * t :=
    RelationAlgebra.mul_mono_left (RelationAlgebra.star_mono inf_le_left)
  exact h1.trans (h2.trans (RelationAlgebra.mul_mono_right (inf_le_inf_left s h3)))

/-- Dedekind's modular law specialized to concrete binary relations `SetRel X X` via
`FullRelAlgebra X`. -/
theorem setRel_dedekind_modular {X : Type u} (R S T : SetRel X X) :
    (R.comp S) ∩ T ⊆ (R ∩ T.comp S.inv).comp (S ∩ R.inv.comp T) := by
  rintro ⟨x, y⟩ hp
  have hlaw := tarskiRelation_dedekindSchroederLaw
    (FullRelAlgebra.ofSetRel R) (FullRelAlgebra.ofSetRel S) (FullRelAlgebra.ofSetRel T)
  have hp' : (x, y) ∈ (FullRelAlgebra.ofSetRel R * FullRelAlgebra.ofSetRel S) ⊓
      FullRelAlgebra.ofSetRel T := by
    rw [FullRelAlgebra.mem_inf, FullRelAlgebra.mem_mul]
    rcases hp with ⟨hcomp, ht⟩
    rw [SetRel.mem_comp] at hcomp
    exact ⟨hcomp, ht⟩
  have hres := hlaw hp'
  rw [FullRelAlgebra.mem_mul] at hres
  rcases hres with ⟨z, h1, h2⟩
  rw [FullRelAlgebra.mem_inf, FullRelAlgebra.mem_mul] at h1 h2
  rw [SetRel.mem_comp]
  refine ⟨z, ⟨h1.1, ?_⟩, ⟨h2.1, ?_⟩⟩
  · rcases h1.2 with ⟨w, hxw, hzw⟩
    rw [FullRelAlgebra.mem_star] at hzw
    exact SetRel.mem_comp.mpr ⟨w, hxw, SetRel.mem_inv.mpr hzw⟩
  · rcases h2.2 with ⟨w, hzw, hwy⟩
    rw [FullRelAlgebra.mem_star] at hzw
    exact SetRel.mem_comp.mpr ⟨w, SetRel.mem_inv.mpr hzw, hwy⟩

/-- Sharpness witness on `FullRelAlgebra (Fin 2)`: Dedekind's modular inclusion can be strict. -/
theorem exists_fullRelAlgebra_fin2_dedekind_strict :
    ∃ r s t : FullRelAlgebra (Fin 2),
      (r * s) ⊓ t < (r ⊓ (t * star s)) * (s ⊓ (star r * t)) := by
  let r : FullRelAlgebra (Fin 2) := FullRelAlgebra.ofSetRel {(0, 0), (1, 0)}
  let s : FullRelAlgebra (Fin 2) := FullRelAlgebra.ofSetRel {(0, 0), (0, 1)}
  let t : FullRelAlgebra (Fin 2) := FullRelAlgebra.ofSetRel {(0, 0), (1, 1)}
  refine ⟨r, s, t, lt_of_le_of_ne (tarskiRelation_dedekindSchroederLaw r s t) ?_⟩
  intro heq
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ (r ⊓ (t * star s)) * (s ⊓ (star r * t)) := by
    rw [FullRelAlgebra.mem_mul]
    refine ⟨0, ?_, ?_⟩
    · rw [FullRelAlgebra.mem_inf, FullRelAlgebra.mem_mul]
      exact ⟨by simp [r], ⟨0, by simp [t], by simp [s]⟩⟩
    · rw [FullRelAlgebra.mem_inf, FullRelAlgebra.mem_mul]
      exact ⟨by simp [s], ⟨1, by simp [r], by simp [t]⟩⟩
  have hmem' : ((0 : Fin 2), (1 : Fin 2)) ∈ (r * s) ⊓ t := heq ▸ hmem
  rw [FullRelAlgebra.mem_inf] at hmem'
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ t := hmem'.2
  simp [t] at h01

end TarskiRelationAlgebra

/-! ### Section 2: Kleene Algebra Star Calculus and Kleene Algebra with Tests -/

section KleeneCalculus

variable {α : Type u} [KleeneAlgebra α]

/-- Left star unfolding law `1 + a * a∗ = a∗` in any Kleene algebra. -/
theorem kleeneStar_unfold_left (a : α) : 1 + a * a∗ = a∗ := one_add_mul_kstar

/-- Right star unfolding law `1 + a∗ * a = a∗` in any Kleene algebra. -/
theorem kleeneStar_unfold_right (a : α) : 1 + a∗ * a = a∗ := one_add_kstar_mul

/-- Kleene star sliding rule: `a * (b * a)∗ = (a * b)∗ * a`. -/
theorem kleeneStar_sliding (a b : α) : a * (b * a)∗ = (a * b)∗ * a := by
  apply le_antisymm
  · refine mul_kstar_le ?_ ?_
    · simpa only [one_mul] using mul_le_mul_left (one_le_kstar : (1 : α) ≤ (a * b)∗) a
    · calc
        (a * b)∗ * a * (b * a) = ((a * b)∗ * (a * b)) * a := by simp only [mul_assoc]
        _ ≤ (a * b)∗ * a := mul_le_mul_left kstar_mul_le_kstar a
  · refine kstar_mul_le ?_ ?_
    · simpa only [mul_one] using mul_le_mul_right (one_le_kstar : (1 : α) ≤ (b * a)∗) a
    · calc
        a * b * (a * (b * a)∗) = a * ((b * a) * (b * a)∗) := by simp only [mul_assoc]
        _ ≤ a * (b * a)∗ := mul_le_mul_right mul_kstar_le_kstar a

/-- Kleene star denesting (sum-star) rule: `(a + b)∗ = a∗ * (b * a∗)∗`. -/
theorem kleeneStar_denesting (a b : α) : (a + b)∗ = a∗ * (b * a∗)∗ := by
  apply le_antisymm
  · refine kstar_le_of_mul_le_right
      (by simpa only [mul_one] using mul_le_mul' (one_le_kstar (a := a)) (one_le_kstar (a :=
        b * a∗)))
      ?_
    rw [add_mul]
    refine add_le ?_ ?_
    · calc
        a * (a∗ * (b * a∗)∗) = (a * a∗) * (b * a∗)∗ := (mul_assoc _ _ _).symm
        _ ≤ a∗ * (b * a∗)∗ := mul_le_mul_left mul_kstar_le_kstar _
    · calc
        b * (a∗ * (b * a∗)∗) = (b * a∗) * (b * a∗)∗ := (mul_assoc _ _ _).symm
        _ ≤ (b * a∗)∗ := mul_kstar_le_kstar
        _ = 1 * (b * a∗)∗ := (one_mul _).symm
        _ ≤ a∗ * (b * a∗)∗ := mul_le_mul_left one_le_kstar _
  · have ha : a∗ ≤ (a + b)∗ := kstar_mono (by rw [add_eq_sup]; exact le_sup_left)
    have hb : b * a∗ ≤ (a + b)∗ := by
      calc
        b * a∗ ≤ (a + b) * (a + b)∗ :=
          mul_le_mul' (by rw [add_eq_sup]; exact le_sup_right) ha
        _ ≤ (a + b)∗ := mul_kstar_le_kstar
    calc
      a∗ * (b * a∗)∗ ≤ (a + b)∗ * (a + b)∗∗ := mul_le_mul' ha (kstar_mono hb)
      _ = (a + b)∗ * (a + b)∗ := by rw [kstar_idem]
      _ = (a + b)∗ := kstar_mul_kstar (a + b)

/-- Left simulation transfer for Kleene star: `a * c ≤ c * b` implies `a∗ * c ≤ c * b∗`. -/
theorem kleeneStar_bisim_le {a b c : α} (h : a * c ≤ c * b) : a∗ * c ≤ c * b∗ := by
  refine kstar_mul_le
    (by simpa only [mul_one] using mul_le_mul_right (one_le_kstar : (1 : α) ≤ b∗) c) ?_
  calc
    a * (c * b∗) = (a * c) * b∗ := (mul_assoc _ _ _).symm
    _ ≤ (c * b) * b∗ := mul_le_mul_left h b∗
    _ = c * (b * b∗) := mul_assoc _ _ _
    _ ≤ c * b∗ := mul_le_mul_right mul_kstar_le_kstar c

/-- Right simulation transfer for Kleene star: `c * b ≤ a * c` implies `c * b∗ ≤ a∗ * c`. -/
theorem kleeneStar_bisim_ge {a b c : α} (h : c * b ≤ a * c) : c * b∗ ≤ a∗ * c := by
  refine mul_kstar_le
    (by simpa only [one_mul] using mul_le_mul_left (one_le_kstar : (1 : α) ≤ a∗) c) ?_
  calc
    a∗ * c * b = a∗ * (c * b) := mul_assoc _ _ _
    _ ≤ a∗ * (a * c) := mul_le_mul_right h a∗
    _ = (a∗ * a) * c := (mul_assoc _ _ _).symm
    _ ≤ a∗ * c := mul_le_mul_left kstar_mul_le_kstar c

/-- Kleene star bisimulation rule: if `a * c = c * b`, then `a∗ * c = c * b∗`. -/
theorem kleeneStar_bisim_rule {a b c : α} (h : a * c = c * b) : a∗ * c = c * b∗ :=
  le_antisymm (kleeneStar_bisim_le h.le) (kleeneStar_bisim_ge h.symm.le)

end KleeneCalculus

/-! #### Kozen's Kleene Algebra with Tests (KAT) -/

/-- Kozen's *Kleene algebra with tests* (KAT): a Kleene algebra `K` equipped with an injective
Boolean-algebra embedding `inj : B → K` sending `⊥, ⊤, ⊔, ⊓` to `0, 1, +, *`. -/
class KleeneAlgebraWithTests (K : Type u) (B : outParam (Type v))
    [KleeneAlgebra K] [BooleanAlgebra B] where
  /-- Embedding of Boolean tests into the Kleene algebra. -/
  inj : B → K
  /-- The test embedding is injective. -/
  inj_injective : Function.Injective inj
  /-- False test embeds as `0`. -/
  inj_bot : inj ⊥ = 0
  /-- True test embeds as `1`. -/
  inj_top : inj ⊤ = 1
  /-- Join of tests embeds as Kleene addition. -/
  inj_sup : ∀ p q : B, inj (p ⊔ q) = inj p + inj q
  /-- Meet of tests embeds as Kleene multiplication. -/
  inj_inf : ∀ p q : B, inj (p ⊓ q) = inj p * inj q

/-- Two-element Boolean test-and-action carrier (`Bool` packaged as a `KleeneAlgebraWithTests`
witness) ensuring `KleeneAlgebraWithTests` has a canonical global instance without adding global
`+` or `∗` instances onto `Bool` or `FullRelAlgebra`. -/
@[ext]
structure BoolKleene : Type where
  /-- Underlying Boolean truth/halting value. -/
  val : Bool
  deriving DecidableEq

/-- Canonical Boolean algebra structure on `BoolKleene` inherited from `Bool`. -/
instance instBooleanAlgebraBoolKleene : BooleanAlgebra BoolKleene where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := BoolKleene.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val || b.val⟩
  le_sup_left a b := Bool.left_le_or a.val b.val
  le_sup_right a b := Bool.right_le_or a.val b.val
  sup_le a b c h1 h2 := by
    change (a.val || b.val) ≤ c.val
    change a.val ≤ c.val at h1
    change b.val ≤ c.val at h2
    cases ha_v : a.val <;> cases hb_v : b.val <;> cases hc_v : c.val <;>
      simp_all
  inf a b := ⟨a.val && b.val⟩
  inf_le_left a b := Bool.and_le_left a.val b.val
  inf_le_right a b := Bool.and_le_right a.val b.val
  le_inf a b c h1 h2 := by
    change a.val ≤ (b.val && c.val)
    change a.val ≤ b.val at h1
    change a.val ≤ c.val at h2
    cases ha_v : a.val <;> cases hb_v : b.val <;> cases hc_v : c.val <;>
      simp_all
  top := ⟨true⟩
  le_top a := Bool.le_true a.val
  bot := ⟨false⟩
  bot_le a := Bool.false_le a.val
  le_sup_inf a b c := by
    change ((a.val || b.val) && (a.val || c.val)) ≤ (a.val || (b.val && c.val))
    cases a.val <;> cases b.val <;> cases c.val <;> decide
  compl a := ⟨!a.val⟩
  sdiff a b := ⟨a.val && !b.val⟩
  himp a b := ⟨!a.val || b.val⟩
  inf_compl_le_bot a := by
    change (a.val && !a.val) ≤ false
    cases a.val <;> decide
  top_le_sup_compl a := by
    change true ≤ (a.val || !a.val)
    cases a.val <;> decide
  sdiff_eq _ _ := rfl
  himp_eq a b := by
    ext
    change (!a.val || b.val) = (b.val || !a.val)
    exact Bool.or_comm _ _

/-- Canonical Kleene algebra structure on `BoolKleene` (`+ = ⊔`, `* = ⊓`, `a∗ = ⊤`). -/
instance instKleeneAlgebraBoolKleene : KleeneAlgebra BoolKleene where
  zero := ⊥
  add := (· ⊔ ·)
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  nsmul n a := if n = 0 then ⊥ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    change (if n + 1 = 0 then (⊥ : BoolKleene) else a) = (if n = 0 then ⊥ else a) ⊔ a
    cases n <;> simp
  add_comm := sup_comm
  one := ⊤
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  zero_mul := bot_inf_eq
  mul_zero := inf_bot_eq
  left_distrib a b c := inf_sup_left a b c
  right_distrib a b c := inf_sup_right a b c
  natCast n := if n = 0 then ⊥ else ⊤
  natCast_zero := rfl
  natCast_succ n := by
    change (if n + 1 = 0 then (⊥ : BoolKleene) else ⊤) = (if n = 0 then ⊥ else ⊤) ⊔ ⊤
    cases n <;> simp
  add_eq_sup _ _ := rfl
  kstar _ := ⊤
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar _ := le_top
  kstar_mul_le_kstar _ := le_top
  mul_kstar_le_self _ b _ := by
    change b ⊓ ⊤ ≤ b
    exact inf_le_left
  kstar_mul_le_self _ b _ := by
    change ⊤ ⊓ b ≤ b
    exact inf_le_right

/-- Canonical global `KleeneAlgebraWithTests` witness on `BoolKleene`. -/
instance instKleeneAlgebraWithTestsBoolKleene :
    KleeneAlgebraWithTests BoolKleene BoolKleene where
  inj := id
  inj_injective := Function.injective_id
  inj_bot := rfl
  inj_top := rfl
  inj_sup _ _ := rfl
  inj_inf _ _ := rfl

namespace KleeneAlgebraWithTests

variable {K : Type u} {B : Type v} [KleeneAlgebra K] [BooleanAlgebra B] [KleeneAlgebraWithTests K B]

attribute [simp] inj_bot inj_top inj_sup inj_inf

/-- The test embedding is monotone with respect to the Boolean and Kleene orders. -/
theorem inj_mono {p q : B} (h : p ≤ q) : inj (K := K) p ≤ inj (K := K) q := by
  have hsum : inj (K := K) p + inj (K := K) q = inj (K := K) q := by
    rw [← inj_sup, sup_eq_right.mpr h]
  exact add_eq_right_iff_le.mp hsum

/-- Every embedded test is sub-identity (`inj p ≤ 1`). -/
theorem inj_le_one (p : B) : inj (K := K) p ≤ 1 := by
  simpa only [inj_top] using inj_mono (K := K) (le_top : p ≤ ⊤)

/-- Multiplication of embedded tests is idempotent. -/
@[simp] theorem inj_mul_self (p : B) : inj (K := K) p * inj (K := K) p = inj (K := K) p := by
  rw [← inj_inf, inf_idem]

/-- Embedded tests commute under multiplication. -/
theorem inj_mul_comm (p q : B) :
    inj (K := K) p * inj (K := K) q = inj (K := K) q * inj (K := K) p := by
  rw [← inj_inf, ← inj_inf, inf_comm]

/-- Complementary tests sum to `1`. -/
@[simp] theorem inj_add_compl (p : B) : inj (K := K) p + inj (K := K) pᶜ = 1 := by
  rw [← inj_sup, sup_compl_eq_top, inj_top]

/-- Complementary tests multiply to `0`. -/
@[simp] theorem inj_mul_compl (p : B) : inj (K := K) p * inj (K := K) pᶜ = 0 := by
  rw [← inj_inf, inf_compl_eq_bot, inj_bot]

/-- Complementary tests multiply to `0` on the left as well. -/
@[simp] theorem inj_compl_mul (p : B) : inj (K := K) pᶜ * inj (K := K) p = 0 := by
  rw [← inj_inf, compl_inf_eq_bot, inj_bot]

/-- The Kleene star of any embedded test is `1`. -/
@[simp] theorem inj_kstar (p : B) : (inj (K := K) p)∗ = 1 :=
  kstar_eq_one.mpr (inj_le_one p)

end KleeneAlgebraWithTests

/-! #### Hoare Logic in Kleene Algebra with Tests -/

section HoareLogic

open KleeneAlgebraWithTests

variable {K : Type u} {B : Type v} [KleeneAlgebra K] [BooleanAlgebra B] [KleeneAlgebraWithTests K B]

/-- Partial-correctness Hoare triple `{p} a {q}` encoded in a Kleene algebra with tests as
`inj p * a * inj qᶜ = 0`. -/
@[expose] def HoareTriple (p : B) (a : K) (q : B) : Prop :=
  inj p * a * inj qᶜ = 0

/-- Unapplied definitional unfolding of `HoareTriple`. -/
theorem hoareTriple_def (p : B) (a : K) (q : B) :
    HoareTriple p a q = (inj p * a * inj qᶜ = 0) := rfl

/-- Characterization of `HoareTriple` by its defining KAT equation. -/
@[simp] theorem hoareTriple_iff (p : B) (a : K) (q : B) :
    HoareTriple p a q ↔ inj p * a * inj qᶜ = 0 := Iff.rfl

/-- Equivalent equational formulation of a Hoare triple: `inj p * a * inj q = inj p * a`. -/
theorem hoareTriple_iff_eq (p : B) (a : K) (q : B) :
    HoareTriple p a q ↔ inj p * a * inj q = inj p * a := by
  constructor
  · intro h
    have h0 : inj p * a * inj qᶜ = 0 := h
    calc
      inj p * a * inj q = inj p * a * inj q + inj p * a * inj qᶜ := by rw [h0, add_zero]
      _ = inj p * a * (inj q + inj qᶜ) := (mul_add _ _ _).symm
      _ = inj p * a := by rw [inj_add_compl, mul_one]
  · intro h
    rw [hoareTriple_iff]
    calc
      inj p * a * inj qᶜ = (inj p * a * inj q) * inj qᶜ := by rw [h]
      _ = inj p * a * (inj q * inj qᶜ) := mul_assoc _ _ _
      _ = 0 := by rw [inj_mul_compl, mul_zero]

/-- Equivalent order formulation of a Hoare triple: `inj p * a ≤ inj p * a * inj q`. -/
theorem hoareTriple_iff_le (p : B) (a : K) (q : B) :
    HoareTriple p a q ↔ inj p * a ≤ inj p * a * inj q := by
  rw [hoareTriple_iff_eq]
  refine ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm ?_ h⟩
  simpa only [mul_one] using mul_le_mul_right (inj_le_one (K := K) q) (inj p * a)

/-- Hoare skip rule: `{p} 1 {p}`. -/
theorem hoareTriple_skip (p : B) : HoareTriple p (1 : K) p := by
  rw [hoareTriple_iff, mul_one, inj_mul_compl]

/-- Hoare consequence (weakening/strengthening) rule. -/
theorem hoareTriple_weaken {p' p q q' : B} {a : K}
    (hp : p' ≤ p) (h : HoareTriple p a q) (hq : q ≤ q') : HoareTriple p' a q' := by
  rw [hoareTriple_iff] at h ⊢
  refine le_antisymm ?_ zero_le
  calc
    inj p' * a * inj q'ᶜ ≤ inj p * a * inj qᶜ :=
      mul_le_mul' (mul_le_mul_left (inj_mono hp) a) (inj_mono (compl_le_compl hq))
    _ = 0 := h

/-- Hoare sequential composition rule: `{p} a {r}` and `{r} b {q}` imply `{p} a * b {q}`. -/
theorem hoareTriple_seq {p r q : B} {a b : K}
    (ha : HoareTriple p a r) (hb : HoareTriple r b q) : HoareTriple p (a * b) q := by
  have ha' := (hoareTriple_iff_eq p a r).mp ha
  have hb' : inj r * b * inj qᶜ = 0 := hb
  rw [hoareTriple_iff]
  calc
    inj p * (a * b) * inj qᶜ = (inj p * a) * b * inj qᶜ := by simp only [mul_assoc]
    _ = (inj p * a * inj r) * b * inj qᶜ := by rw [ha']
    _ = inj p * a * (inj r * b * inj qᶜ) := by simp only [mul_assoc]
    _ = 0 := by rw [hb', mul_zero]

/-- Hoare conditional rule in KAT: if `{b ⊓ p} a {q}` and `{bᶜ ⊓ p} c {q}`, then
`{p} (inj b * a + inj bᶜ * c) {q}`. -/
theorem hoareTriple_cond {b p q : B} {a c : K}
    (ha : HoareTriple (b ⊓ p) a q) (hc : HoareTriple (bᶜ ⊓ p) c q) :
    HoareTriple p (inj b * a + inj bᶜ * c) q := by
  have ha' : inj (b ⊓ p) * a * inj qᶜ = 0 := ha
  have hc' : inj (bᶜ ⊓ p) * c * inj qᶜ = 0 := hc
  rw [hoareTriple_iff, mul_add, add_mul]
  have h1 : inj p * (inj b * a) * inj qᶜ = 0 := by
    calc
      inj p * (inj b * a) * inj qᶜ = (inj p * inj b) * a * inj qᶜ := by simp only [mul_assoc]
      _ = inj (b ⊓ p) * a * inj qᶜ := by rw [inj_mul_comm, ← inj_inf]
      _ = 0 := ha'
  have h2 : inj p * (inj bᶜ * c) * inj qᶜ = 0 := by
    calc
      inj p * (inj bᶜ * c) * inj qᶜ = (inj p * inj bᶜ) * c * inj qᶜ := by simp only [mul_assoc]
      _ = inj (bᶜ ⊓ p) * c * inj qᶜ := by rw [inj_mul_comm, ← inj_inf]
      _ = 0 := hc'
  rw [h1, h2, add_zero]

/-- Hoare while-loop rule in KAT: if `{b ⊓ p} a {p}`, then
`{p} ((inj b * a)∗ * inj bᶜ) {bᶜ ⊓ p}`. -/
theorem hoareTriple_while {b p : B} {a : K} (h : HoareTriple (b ⊓ p) a p) :
    HoareTriple p ((inj b * a)∗ * inj bᶜ) (bᶜ ⊓ p) := by
  have hbody : inj p * (inj b * a) ≤ (inj b * a) * inj p := by
    have heq := (hoareTriple_iff_eq (b ⊓ p) a p).mp h
    calc
      inj p * (inj b * a) = (inj p * inj b) * a := (mul_assoc _ _ _).symm
      _ = inj (b ⊓ p) * a := by rw [inj_mul_comm, ← inj_inf]
      _ = inj (b ⊓ p) * a * inj p := heq.symm
      _ = inj p * (inj b * a) * inj p := by
            rw [inj_inf, inj_mul_comm]; simp only [mul_assoc]
      _ ≤ 1 * (inj b * a) * inj p :=
            mul_le_mul_left (mul_le_mul_left (inj_le_one p) _) _
      _ = (inj b * a) * inj p := by rw [one_mul]
  have hstar : inj p * (inj b * a)∗ ≤ (inj b * a)∗ * inj p := kleeneStar_bisim_ge hbody
  rw [hoareTriple_iff]
  refine le_antisymm ?_ zero_le
  calc
    inj p * ((inj b * a)∗ * inj bᶜ) * inj (bᶜ ⊓ p)ᶜ
        = (inj p * (inj b * a)∗) * inj bᶜ * inj (bᶜ ⊓ p)ᶜ := by simp only [mul_assoc]
    _ ≤ ((inj b * a)∗ * inj p) * inj bᶜ * inj (bᶜ ⊓ p)ᶜ :=
          mul_le_mul_left (mul_le_mul_left hstar _) _
    _ = (inj b * a)∗ * ((inj p * inj bᶜ) * inj (bᶜ ⊓ p)ᶜ) := by simp only [mul_assoc]
    _ = (inj b * a)∗ * (inj (bᶜ ⊓ p) * inj (bᶜ ⊓ p)ᶜ) := by rw [inj_mul_comm, ← inj_inf]
    _ = 0 := by rw [inj_mul_compl, mul_zero]

end HoareLogic

/-! #### Canonical Relational Model of `KleeneAlgebraWithTests` on `FullRelAlgebra X` -/

section RelationalKAT

variable {X : Type u}

/-- Reflexive-transitive closure of a relation in `FullRelAlgebra X`. -/
@[expose] def fullRelKStar (R : FullRelAlgebra X) : FullRelAlgebra X :=
  FullRelAlgebra.ofSetRel
    {p : X × X | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) p.1 p.2}

/-- Unapplied definitional unfolding of `fullRelKStar`. -/
theorem fullRelKStar_def (R : FullRelAlgebra X) :
    fullRelKStar R =
      FullRelAlgebra.ofSetRel
        {p : X × X | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) p.1 p.2} := rfl

/-- Membership characterization of `fullRelKStar`. -/
@[simp] theorem mem_fullRelKStar {R : FullRelAlgebra X} {p : X × X} :
    p ∈ fullRelKStar R ↔ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) p.1 p.2 := Iff.rfl

/-- Sub-identity diagonal relation associated to a subset `S : Set X`. -/
@[expose] def fullRelTest (S : Set X) : FullRelAlgebra X :=
  FullRelAlgebra.ofSetRel {p : X × X | p.1 = p.2 ∧ p.1 ∈ S}

/-- Unapplied definitional unfolding of `fullRelTest`. -/
theorem fullRelTest_def (S : Set X) :
    fullRelTest S = FullRelAlgebra.ofSetRel {p : X × X | p.1 = p.2 ∧ p.1 ∈ S} := rfl

/-- Membership characterization of `fullRelTest`. -/
@[simp] theorem mem_fullRelTest {S : Set X} {p : X × X} :
    p ∈ fullRelTest S ↔ p.1 = p.2 ∧ p.1 ∈ S := Iff.rfl

/-- Scoped Kleene algebra instance on `FullRelAlgebra X`, compatible with its
`CompleteBooleanAlgebra` and `RelationAlgebra` structures. -/
scoped instance instKleeneAlgebraFullRelAlgebra : KleeneAlgebra (FullRelAlgebra X) where
  toSemilatticeSup := FullRelAlgebra.instCompleteBooleanAlgebra.toSemilatticeSup
  toOrderBot := FullRelAlgebra.instCompleteBooleanAlgebra.toOrderBot
  toMonoid := FullRelAlgebra.instRelationAlgebra.toMonoid
  zero := ⊥
  add := (· ⊔ ·)
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm
  nsmul := fun n R ↦ if n = 0 then ⊥ else R
  nsmul_zero _ := rfl
  nsmul_succ n R := by
    change (if n + 1 = 0 then (⊥ : FullRelAlgebra X) else R) =
      (if n = 0 then ⊥ else R) ⊔ R
    cases n <;> simp
  left_distrib := RelationAlgebra.mul_sup
  right_distrib := RelationAlgebra.sup_mul
  zero_mul := RelationAlgebra.bot_mul
  mul_zero := RelationAlgebra.mul_bot
  natCast := fun n ↦ if n = 0 then ⊥ else 1
  natCast_zero := rfl
  natCast_succ n := by
    change (if n + 1 = 0 then (⊥ : FullRelAlgebra X) else 1) =
      (if n = 0 then ⊥ else 1) ⊔ 1
    cases n <;> simp
  add_eq_sup _ _ := rfl
  kstar := fullRelKStar
  one_le_kstar R := by
    intro p hp
    rw [FullRelAlgebra.mem_one] at hp
    rw [mem_fullRelKStar, hp]
  mul_kstar_le_kstar R := by
    intro p hp
    rw [FullRelAlgebra.mem_mul] at hp
    rcases hp with ⟨z, hxz, hzy⟩
    change (z, p.2) ∈ fullRelKStar R at hzy
    rw [mem_fullRelKStar] at hzy ⊢
    exact Relation.ReflTransGen.head hxz hzy
  kstar_mul_le_kstar R := by
    intro p hp
    rw [FullRelAlgebra.mem_mul] at hp
    rcases hp with ⟨z, hxz, hzy⟩
    change (p.1, z) ∈ fullRelKStar R at hxz
    rw [mem_fullRelKStar] at hxz ⊢
    exact Relation.ReflTransGen.tail hxz hzy
  mul_kstar_le_self R S h := by
    rintro ⟨x, y⟩ hp
    rw [FullRelAlgebra.mem_mul] at hp
    rcases hp with ⟨z, hxz, hzy⟩
    change Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) z y at hzy
    induction hzy with
    | refl => exact hxz
    | tail _ hstep ih => exact h ((FullRelAlgebra.mem_mul).mpr ⟨_, ih hxz, hstep⟩)
  kstar_mul_le_self R S h := by
    rintro ⟨x, y⟩ hp
    rw [FullRelAlgebra.mem_mul] at hp
    rcases hp with ⟨z, hxz, hzy⟩
    change Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) x z at hxz
    induction hxz using Relation.ReflTransGen.head_induction_on with
    | refl => exact hzy
    | head hstep _ ih => exact h ((FullRelAlgebra.mem_mul).mpr ⟨_, hstep, ih hzy⟩)

/-- Canonical relational `KleeneAlgebraWithTests` model on `FullRelAlgebra X` with tests
`Set X`. -/
scoped instance instKleeneAlgebraWithTestsFullRelAlgebra :
    KleeneAlgebraWithTests (FullRelAlgebra X) (Set X) where
  inj := fullRelTest
  inj_injective := by
    intro S T h
    ext x
    have hx := SetLike.ext_iff.mp h (x, x)
    simpa only [mem_fullRelTest, true_and] using hx
  inj_bot := by
    refine FullRelAlgebra.ext_mem fun p ↦ ?_
    change p ∈ fullRelTest ∅ ↔ p ∈ (⊥ : FullRelAlgebra X)
    simp
  inj_top := by
    refine FullRelAlgebra.ext_mem fun p ↦ ?_
    change p ∈ fullRelTest Set.univ ↔ p ∈ (1 : FullRelAlgebra X)
    rw [mem_fullRelTest, FullRelAlgebra.mem_one]
    simp
  inj_sup S T := by
    refine FullRelAlgebra.ext_mem fun p ↦ ?_
    change p ∈ fullRelTest (S ∪ T) ↔ p ∈ fullRelTest S ⊔ fullRelTest T
    simp only [mem_fullRelTest, Set.mem_union, FullRelAlgebra.mem_sup, and_or_left]
  inj_inf S T := by
    refine FullRelAlgebra.ext_mem fun p ↦ ?_
    change p ∈ fullRelTest (S ∩ T) ↔ p ∈ fullRelTest S * fullRelTest T
    simp only [mem_fullRelTest, Set.mem_inter_iff, FullRelAlgebra.mem_mul]
    exact ⟨fun ⟨h12, hS, hT⟩ ↦ ⟨p.1, ⟨rfl, hS⟩, ⟨h12, hT⟩⟩,
      fun ⟨_, ⟨h1z, hS⟩, ⟨hz2, hT⟩⟩ ↦ ⟨h1z.trans hz2, hS, h1z ▸ hT⟩⟩

/-- In the relational model `FullRelAlgebra X`, an abstract KAT Hoare triple coincides with
standard relational partial correctness. -/
theorem fullRel_hoareTriple_iff (P Q : Set X) (R : FullRelAlgebra X) :
    HoareTriple P R Q ↔ ∀ x y : X, x ∈ P → (x, y) ∈ R → y ∈ Q := by
  rw [hoareTriple_iff]
  change (fullRelTest P * R * fullRelTest Qᶜ = (⊥ : FullRelAlgebra X)) ↔ _
  rw [SetLike.ext_iff]
  simp only [FullRelAlgebra.mem_bot, iff_false, Prod.forall, FullRelAlgebra.mem_mul,
    mem_fullRelTest, Set.mem_compl_iff]
  constructor
  · intro h x y hx hxy
    by_contra hy
    exact h x y ⟨y, ⟨x, ⟨rfl, hx⟩, hxy⟩, ⟨rfl, hy⟩⟩
  · intro h x y ⟨w, ⟨z, ⟨hxz, hx⟩, hzw⟩, ⟨hwy, hnw⟩⟩
    subst hxz; subst hwy
    exact hnw (h x w hx hzw)

/-- Concrete relational Hoare loop verification witness on `FullRelAlgebra ℕ`: decrementing an
even natural number by `2` while positive terminates only at `0`, and `(4, 0)` witnesses genuine
non-trivial execution of the loop relation. -/
theorem nat_even_dec2_loop_hoareTriple :
    let evenSet : Set ℕ := {n | Even n};
    let posSet : Set ℕ := {n | 0 < n};
    let dec2 : FullRelAlgebra ℕ := FullRelAlgebra.ofSetRel {p : ℕ × ℕ | p.1 = p.2 + 2};
    let loop : FullRelAlgebra ℕ :=
      (KleeneAlgebraWithTests.inj posSet * dec2)∗ * KleeneAlgebraWithTests.inj posSetᶜ;
    HoareTriple evenSet loop ({0} : Set ℕ) ∧ ((4 : ℕ), (0 : ℕ)) ∈ loop := by
  intro evenSet posSet dec2 loop
  have hbody : HoareTriple (posSet ⊓ evenSet) dec2 evenSet := by
    rw [fullRel_hoareTriple_iff]
    intro x y hx hxy
    have hEq : x = y + 2 := by simpa [dec2] using hxy
    rcases hx.2 with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hwhile : HoareTriple evenSet loop (posSetᶜ ⊓ evenSet) := hoareTriple_while hbody
  have hpost : posSetᶜ ⊓ evenSet ≤ ({0} : Set ℕ) := by
    intro n hn
    have hnotpos : ¬ 0 < n := hn.1
    simp only [Set.mem_singleton_iff]
    omega
  refine ⟨hoareTriple_weaken le_rfl hwhile hpost, ?_⟩
  rw [FullRelAlgebra.mem_mul]
  refine ⟨0, ?_, ?_⟩
  · change ((4 : ℕ), (0 : ℕ)) ∈ fullRelKStar (fullRelTest posSet * dec2)
    rw [mem_fullRelKStar]
    have step42 : ((4 : ℕ), (2 : ℕ)) ∈ fullRelTest posSet * dec2 :=
      FullRelAlgebra.mem_mul.mpr ⟨4, ⟨rfl, by simp [posSet]⟩, by simp [dec2]⟩
    have step20 : ((2 : ℕ), (0 : ℕ)) ∈ fullRelTest posSet * dec2 :=
      FullRelAlgebra.mem_mul.mpr ⟨2, ⟨rfl, by simp [posSet]⟩, by simp [dec2]⟩
    exact Relation.ReflTransGen.head step42 (Relation.ReflTransGen.single step20)
  · change ((0 : ℕ), (0 : ℕ)) ∈ fullRelTest posSetᶜ
    rw [mem_fullRelTest]
    exact ⟨rfl, by simp [posSet]⟩

end RelationalKAT

/-! ### Section 3: Rutten Stream-Coalgebra Bisimulation Coinduction and Stream Calculus -/

section StreamCoalgebra

/-- A binary relation `R` on `Stream' α` is a *stream bisimulation* if related streams have equal
heads and their tails remain related by `R`. -/
@[expose] def IsStreamBisim {α : Type u} (R : Stream' α → Stream' α → Prop) : Prop :=
  ∀ s t : Stream' α, R s t → s.head = t.head ∧ R s.tail t.tail

/-- Unapplied definitional unfolding of `IsStreamBisim`. -/
theorem isStreamBisim_def {α : Type u} (R : Stream' α → Stream' α → Prop) :
    IsStreamBisim R = (∀ s t : Stream' α, R s t → s.head = t.head ∧ R s.tail t.tail) := rfl

/-- Characterization of `IsStreamBisim`. -/
theorem isStreamBisim_iff {α : Type u} (R : Stream' α → Stream' α → Prop) :
    IsStreamBisim R ↔ ∀ s t : Stream' α, R s t → s.head = t.head ∧ R s.tail t.tail := Iff.rfl

/-- Stream coinduction principle: any two streams related by a stream bisimulation are equal. -/
theorem streamBisim_coinduction_ext {α : Type u} {R : Stream' α → Stream' α → Prop}
    (hR : IsStreamBisim R) {s t : Stream' α} (hst : R s t) : s = t :=
  Stream'.eq_of_bisim R (fun _ _ h ↦ hR _ _ h) hst

/-- Greatest stream bisimulation (bisimilarity) on `Stream' α`. -/
@[expose] def streamBisimilarity (α : Type u) (s t : Stream' α) : Prop :=
  ∃ R : Stream' α → Stream' α → Prop, IsStreamBisim R ∧ R s t

/-- Unapplied definitional unfolding of `streamBisimilarity`. -/
theorem streamBisimilarity_def (α : Type u) (s t : Stream' α) :
    streamBisimilarity α s t =
      (∃ R : Stream' α → Stream' α → Prop, IsStreamBisim R ∧ R s t) := rfl

/-- `streamBisimilarity α` is itself a stream bisimulation. -/
theorem streamBisimilarity_isStreamBisim (α : Type u) : IsStreamBisim (streamBisimilarity α) := by
  intro s t ⟨R, hR, hst⟩
  rcases hR s t hst with ⟨hhd, htl⟩
  exact ⟨hhd, R, hR, htl⟩

/-- Stream bisimilarity coincides with propositional equality on `Stream' α`. -/
@[simp] theorem streamBisimilarity_eq_eq {α : Type u} (s t : Stream' α) :
    streamBisimilarity α s t ↔ s = t := by
  refine ⟨fun ⟨R, hR, hst⟩ ↦ streamBisim_coinduction_ext hR hst, ?_⟩
  rintro rfl
  exact ⟨Eq, fun _ _ huv ↦ ⟨congrArg Stream'.head huv, congrArg Stream'.tail huv⟩, rfl⟩

/-- Coinduction up to equivalence closure on arbitrary `Stream' α`. -/
theorem streamBisim_upToEquiv {α : Type u} {R : Stream' α → Stream' α → Prop}
    (hR : ∀ s t : Stream' α, R s t → s.head = t.head ∧ Relation.EqvGen R s.tail t.tail)
    {s t : Stream' α} (hst : R s t) : s = t := by
  have hbisim : IsStreamBisim (Relation.EqvGen R) := by
    intro u v huv
    induction huv with
    | rel x y hxy => exact hR x y hxy
    | refl x => exact ⟨rfl, Relation.EqvGen.refl x.tail⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, Relation.EqvGen.symm _ _ ih.2⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, Relation.EqvGen.trans _ _ _ ih₁.2 ih₂.2⟩
  exact streamBisim_coinduction_ext hbisim (Relation.EqvGen.rel s t hst)

/-- Rutten's stream derivative `s' = s.tail`. -/
@[expose] def streamDerivative {α : Type u} (s : Stream' α) : Stream' α := s.tail

/-- Unapplied definitional unfolding of `streamDerivative`. -/
theorem streamDerivative_def {α : Type u} (s : Stream' α) : streamDerivative s = s.tail := rfl

/-- The `n`-th entry of the stream derivative `streamDerivative s` is `s.get (n + 1)`. -/
@[simp] theorem streamDerivative_get {α : Type u} (s : Stream' α) (n : ℕ) :
    (streamDerivative s).get n = s.get (n + 1) := rfl

/-- Stream derivative of a `cons` stream. -/
@[simp] theorem streamDerivative_cons {α : Type u} (a : α) (s : Stream' α) :
    streamDerivative (Stream'.cons a s) = s := rfl

/-- Constant zero stream over a type with `0`. -/
@[expose] def streamZero {R : Type u} [Zero R] : Stream' R := Stream'.const 0

/-- Unapplied definitional unfolding of `streamZero`. -/
theorem streamZero_def {R : Type u} [Zero R] : (streamZero : Stream' R) = Stream'.const 0 := rfl

/-- Entries of `streamZero`. -/
@[simp] theorem streamZero_get {R : Type u} [Zero R] (n : ℕ) :
    (streamZero : Stream' R).get n = 0 := rfl

/-- Head of `streamZero`. -/
@[simp] theorem head_streamZero {R : Type u} [Zero R] : (streamZero : Stream' R).head = 0 := rfl

/-- Derivative of `streamZero`. -/
@[simp] theorem streamDerivative_zero {R : Type u} [Zero R] :
    streamDerivative (streamZero : Stream' R) = streamZero := rfl

/-- Multiplicative unit stream `1 :: 0 :: 0 :: ...` for stream convolution. -/
@[expose] def streamOne {R : Type u} [Zero R] [One R] : Stream' R := Stream'.cons 1 streamZero

/-- Unapplied definitional unfolding of `streamOne`. -/
theorem streamOne_def {R : Type u} [Zero R] [One R] :
    (streamOne : Stream' R) = Stream'.cons 1 streamZero := rfl

/-- Head of `streamOne`. -/
@[simp] theorem head_streamOne {R : Type u} [Zero R] [One R] :
    (streamOne : Stream' R).head = 1 := rfl

/-- Derivative of `streamOne`. -/
@[simp] theorem streamDerivative_one {R : Type u} [Zero R] [One R] :
    streamDerivative (streamOne : Stream' R) = streamZero := rfl

/-- Pointwise addition of streams. -/
@[expose] def streamAdd {R : Type u} [Add R] (s t : Stream' R) : Stream' R :=
  Stream'.zip (· + ·) s t

/-- Unapplied definitional unfolding of `streamAdd`. -/
theorem streamAdd_def {R : Type u} [Add R] (s t : Stream' R) :
    streamAdd s t = Stream'.zip (· + ·) s t := rfl

/-- Entries of `streamAdd`. -/
@[simp] theorem streamAdd_get {R : Type u} [Add R] (s t : Stream' R) (n : ℕ) :
    (streamAdd s t).get n = s.get n + t.get n := rfl

/-- Head of `streamAdd`. -/
@[simp] theorem head_streamAdd {R : Type u} [Add R] (s t : Stream' R) :
    (streamAdd s t).head = s.head + t.head := rfl

/-- Stream derivative distributes over `streamAdd`. -/
@[simp] theorem streamDerivative_add {R : Type u} [Add R] (s t : Stream' R) :
    streamDerivative (streamAdd s t) = streamAdd (streamDerivative s) (streamDerivative t) := rfl

/-- Left scalar multiplication of a stream by a constant `c : R`. -/
@[expose] def streamSmul {R : Type u} [Mul R] (c : R) (s : Stream' R) : Stream' R :=
  Stream'.map (c * ·) s

/-- Unapplied definitional unfolding of `streamSmul`. -/
theorem streamSmul_def {R : Type u} [Mul R] (c : R) (s : Stream' R) :
    streamSmul c s = Stream'.map (c * ·) s := rfl

/-- Entries of `streamSmul`. -/
@[simp] theorem streamSmul_get {R : Type u} [Mul R] (c : R) (s : Stream' R) (n : ℕ) :
    (streamSmul c s).get n = c * s.get n := rfl

/-- Head of `streamSmul`. -/
@[simp] theorem head_streamSmul {R : Type u} [Mul R] (c : R) (s : Stream' R) :
    (streamSmul c s).head = c * s.head := rfl

/-- Stream derivative commutes with `streamSmul`. -/
@[simp] theorem streamDerivative_smul {R : Type u} [Mul R] (c : R) (s : Stream' R) :
    streamDerivative (streamSmul c s) = streamSmul c (streamDerivative s) := rfl

/-- Cauchy convolution product of two streams over a semiring `R`. -/
@[expose] def streamConvolution {R : Type u} [Semiring R] (s t : Stream' R) : Stream' R :=
  fun n ↦ ∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k)

/-- Unapplied definitional unfolding of `streamConvolution`. -/
theorem streamConvolution_def {R : Type u} [Semiring R] (s t : Stream' R) :
    streamConvolution s t =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k) := rfl

/-- Entrywise formula for `streamConvolution`. -/
@[simp] theorem streamConvolution_get {R : Type u} [Semiring R] (s t : Stream' R) (n : ℕ) :
    (streamConvolution s t).get n =
      ∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k) := rfl

/-- Head of a stream convolution product: `(s ⊗ t).head = s.head * t.head`. -/
theorem head_streamConvolution {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamConvolution s t).head = s.head * t.head := by
  change (∑ k ∈ Finset.range 1, s.get k * t.get (0 - k)) = s.get 0 * t.get 0
  simp

/-- Rutten's fundamental stream differential equation for convolution:
`(s ⊗ t)' = (s' ⊗ t) + s.head • t'`. -/
theorem streamDerivative_convolution {R : Type u} [Semiring R] (s t : Stream' R) :
    streamDerivative (streamConvolution s t) =
      streamAdd (streamConvolution (streamDerivative s) t)
        (streamSmul s.head (streamDerivative t)) := by
  funext n
  change ∑ k ∈ Finset.range (n + 2), s.get k * t.get (n + 1 - k) =
    (∑ k ∈ Finset.range (n + 1), s.get (k + 1) * t.get (n - k)) + s.get 0 * t.get (n + 1)
  rw [Finset.sum_range_succ']
  simp

/-! #### Bisimulation Up-To-Context (Congruence Closure) -/

/-- Congruence and equivalence closure of a relation on streams over a semiring `R`, closed under
reflexivity, symmetry, transitivity, `streamAdd`, `streamSmul`, and `streamConvolution`. -/
inductive StreamContextClosure {R : Type u} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Stream' R → Stream' R → Prop
  | base {s t : Stream' R} : Rel s t → StreamContextClosure Rel s t
  | refl (s : Stream' R) : StreamContextClosure Rel s s
  | symm {s t : Stream' R} : StreamContextClosure Rel s t → StreamContextClosure Rel t s
  | trans {s t u : Stream' R} :
      StreamContextClosure Rel s t → StreamContextClosure Rel t u → StreamContextClosure Rel s u
  | add {s₁ s₂ t₁ t₂ : Stream' R} :
      StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
        StreamContextClosure Rel (streamAdd s₁ t₁) (streamAdd s₂ t₂)
  | smul (c : R) {s t : Stream' R} :
      StreamContextClosure Rel s t →
        StreamContextClosure Rel (streamSmul c s) (streamSmul c t)
  | conv {s₁ s₂ t₁ t₂ : Stream' R} :
      StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
        StreamContextClosure Rel (streamConvolution s₁ t₁) (streamConvolution s₂ t₂)

/-- Rutten's bisimulation up-to-context coinduction principle: if every pair in `Rel` has equal
heads and derivatives in `StreamContextClosure Rel`, then `StreamContextClosure Rel` is a stream
bisimulation and every pair in `Rel` is equal. -/
theorem streamBisim_upToContext {R : Type u} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop}
    (hRel : ∀ s t : Stream' R,
      Rel s t →
        s.head = t.head ∧
          StreamContextClosure Rel (streamDerivative s) (streamDerivative t))
    {s t : Stream' R} (hst : Rel s t) : s = t := by
  have hbisim : IsStreamBisim (StreamContextClosure Rel) := by
    intro u v huv
    induction huv with
    | base h => exact hRel _ _ h
    | refl x => exact ⟨rfl, StreamContextClosure.refl x.tail⟩
    | symm _ ih => exact ⟨ih.1.symm, StreamContextClosure.symm ih.2⟩
    | trans _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, StreamContextClosure.trans ih₁.2 ih₂.2⟩
    | add _ _ ih₁ ih₂ =>
      exact ⟨congrArg₂ (· + ·) ih₁.1 ih₂.1, StreamContextClosure.add ih₁.2 ih₂.2⟩
    | smul c _ ih =>
      exact ⟨congrArg (c * ·) ih.1, StreamContextClosure.smul c ih.2⟩
    | conv _ h₂ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [head_streamConvolution, head_streamConvolution]
        exact congrArg₂ (· * ·) ih₁.1 ih₂.1
      · change StreamContextClosure Rel (streamDerivative (streamConvolution _ _))
          (streamDerivative (streamConvolution _ _))
        rw [streamDerivative_convolution, streamDerivative_convolution, ih₁.1]
        exact StreamContextClosure.add
          (StreamContextClosure.conv ih₁.2 h₂)
          (StreamContextClosure.smul _ ih₂.2)
  exact streamBisim_coinduction_ext hbisim (StreamContextClosure.base hst)

/-! #### Algebraic Laws of Stream Convolution and Uniqueness of Stream Differential Equations -/

section StreamCalculusLaws

variable {R : Type u} [Semiring R]

/-- Pointwise stream addition is associative. -/
theorem streamAdd_assoc (s t u : Stream' R) :
    streamAdd (streamAdd s t) u = streamAdd s (streamAdd t u) :=
  funext fun n ↦ add_assoc (s.get n) (t.get n) (u.get n)

/-- Pointwise stream addition is commutative. -/
theorem streamAdd_comm (s t : Stream' R) : streamAdd s t = streamAdd t s :=
  funext fun n ↦ add_comm (s.get n) (t.get n)

/-- `streamZero` is a left identity for `streamAdd`. -/
@[simp] theorem streamAdd_zero_left (s : Stream' R) : streamAdd streamZero s = s :=
  funext fun n ↦ zero_add (s.get n)

/-- `streamZero` is a right identity for `streamAdd`. -/
@[simp] theorem streamAdd_zero_right (s : Stream' R) : streamAdd s streamZero = s :=
  funext fun n ↦ add_zero (s.get n)

/-- Scalar multiplication by `0` yields `streamZero`. -/
@[simp] theorem streamSmul_zero (s : Stream' R) : streamSmul (0 : R) s = streamZero :=
  funext fun n ↦ zero_mul (s.get n)

/-- Scalar multiplication by `1` is the identity. -/
@[simp] theorem streamSmul_one (s : Stream' R) : streamSmul (1 : R) s = s :=
  funext fun n ↦ one_mul (s.get n)

/-- Scalar multiplication distributes over `streamAdd`. -/
theorem streamSmul_add (c : R) (s t : Stream' R) :
    streamSmul c (streamAdd s t) = streamAdd (streamSmul c s) (streamSmul c t) :=
  funext fun n ↦ mul_add c (s.get n) (t.get n)

/-- Associativity of scalar multiplication on streams. -/
theorem streamSmul_smul (a b : R) (s : Stream' R) :
    streamSmul (a * b) s = streamSmul a (streamSmul b s) :=
  funext fun n ↦ mul_assoc a b (s.get n)

/-- Convolution with `streamZero` on the left yields `streamZero`. -/
@[simp] theorem streamConvolution_zero_left (s : Stream' R) :
    streamConvolution streamZero s = streamZero := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), (0 : R) * s.get (n - k)) = 0
  simp

/-- Convolution with `streamZero` on the right yields `streamZero`. -/
@[simp] theorem streamConvolution_zero_right (s : Stream' R) :
    streamConvolution s streamZero = streamZero := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), s.get k * (0 : R)) = 0
  simp

/-- `streamOne` is a left identity for stream convolution, proved coinductively. -/
@[simp] theorem streamConvolution_one_left (s : Stream' R) :
    streamConvolution streamOne s = s := by
  refine streamBisim_upToContext
    (Rel := fun u v ↦ u = streamConvolution streamOne s ∧ v = s) ?_ ⟨rfl, rfl⟩
  rintro u v ⟨hu, hv⟩
  subst u; subst v
  refine ⟨by simp, ?_⟩
  rw [streamDerivative_convolution, streamDerivative_one, streamConvolution_zero_left,
    streamAdd_zero_left, head_streamOne, streamSmul_one]
  exact StreamContextClosure.refl (streamDerivative s)

/-- `streamOne` is a right identity for stream convolution, proved coinductively. -/
@[simp] theorem streamConvolution_one_right (s : Stream' R) :
    streamConvolution s streamOne = s := by
  refine streamBisim_upToContext
    (Rel := fun u v ↦ ∃ x : Stream' R, u = streamConvolution x streamOne ∧ v = x) ?_
    ⟨s, rfl, rfl⟩
  rintro u v ⟨x, hu, hv⟩
  subst u; subst v
  refine ⟨by simp, ?_⟩
  rw [streamDerivative_convolution, streamDerivative_one]
  have hsmul : streamSmul x.head (streamZero : Stream' R) = streamZero :=
    funext fun _ ↦ mul_zero x.head
  rw [hsmul, streamAdd_zero_right]
  exact StreamContextClosure.base ⟨streamDerivative x, rfl, rfl⟩

/-- Left distributivity of stream convolution over `streamAdd`. -/
theorem streamConvolution_add_left (s t u : Stream' R) :
    streamConvolution (streamAdd s t) u =
      streamAdd (streamConvolution s u) (streamConvolution t u) := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), (s.get k + t.get k) * u.get (n - k)) =
    (∑ k ∈ Finset.range (n + 1), s.get k * u.get (n - k)) +
      ∑ k ∈ Finset.range (n + 1), t.get k * u.get (n - k)
  simp only [add_mul, Finset.sum_add_distrib]

/-- Right distributivity of stream convolution over `streamAdd`. -/
theorem streamConvolution_add_right (s t u : Stream' R) :
    streamConvolution s (streamAdd t u) =
      streamAdd (streamConvolution s t) (streamConvolution s u) := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), s.get k * (t.get (n - k) + u.get (n - k))) =
    (∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k)) +
      ∑ k ∈ Finset.range (n + 1), s.get k * u.get (n - k)
  simp only [mul_add, Finset.sum_add_distrib]

/-- Left scalar compatibility of stream convolution. -/
theorem streamConvolution_smul_left (c : R) (s t : Stream' R) :
    streamConvolution (streamSmul c s) t = streamSmul c (streamConvolution s t) := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), (c * s.get k) * t.get (n - k)) =
    c * ∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k)
  simp only [mul_assoc, Finset.mul_sum]

/-- Associativity of stream convolution, proved via Rutten's up-to-context coinduction. -/
theorem streamConvolution_assoc (s t u : Stream' R) :
    streamConvolution (streamConvolution s t) u =
      streamConvolution s (streamConvolution t u) := by
  let Rel : Stream' R → Stream' R → Prop := fun lhs rhs ↦
    ∃ a b c : Stream' R,
      lhs = streamConvolution (streamConvolution a b) c ∧
        rhs = streamConvolution a (streamConvolution b c)
  refine streamBisim_upToContext (Rel := Rel) ?_ ⟨s, t, u, rfl, rfl⟩
  rintro _ _ ⟨a, b, c, rfl, rfl⟩
  refine ⟨by simp [mul_assoc], ?_⟩
  rw [streamDerivative_convolution, streamDerivative_convolution, streamDerivative_convolution,
    streamDerivative_convolution, streamConvolution_add_left, streamConvolution_smul_left,
    head_streamConvolution, streamSmul_smul, streamSmul_add, streamAdd_assoc]
  exact StreamContextClosure.add
    (StreamContextClosure.base ⟨streamDerivative a, b, c, rfl, rfl⟩)
    (StreamContextClosure.refl _)

/-- Commutativity of stream convolution over a commutative semiring. -/
theorem streamConvolution_comm {S : Type u} [CommSemiring S] (s t : Stream' S) :
    streamConvolution s t = streamConvolution t s := by
  funext n
  change (∑ k ∈ Finset.range (n + 1), s.get k * t.get (n - k)) =
    ∑ k ∈ Finset.range (n + 1), t.get k * s.get (n - k)
  refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab; omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨n - k, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
    dsimp only; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, mul_comm]

/-- Coinductive uniqueness of solutions to linear convolution differential equations
`s' = (f ⊗ s) + g` with prescribed initial value `s.head`. -/
theorem streamConvolutionODE_unique (f g s t : Stream' R)
    (hhead : s.head = t.head)
    (hs : streamDerivative s = streamAdd (streamConvolution f s) g)
    (ht : streamDerivative t = streamAdd (streamConvolution f t) g) : s = t := by
  refine streamBisim_upToContext (Rel := fun u v ↦ u = s ∧ v = t) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨hhead, ?_⟩
  rw [hs, ht]
  exact StreamContextClosure.add
    (StreamContextClosure.conv (StreamContextClosure.refl f)
      (StreamContextClosure.base ⟨rfl, rfl⟩))
    (StreamContextClosure.refl g)

/-- Coinductive uniqueness of solutions to affine scalar stream differential equations
`s' = a • s + g` with prescribed initial value `s.head`. -/
theorem streamAffineODE_unique (a : R) (g s t : Stream' R)
    (hhead : s.head = t.head)
    (hs : streamDerivative s = streamAdd (streamSmul a s) g)
    (ht : streamDerivative t = streamAdd (streamSmul a t) g) : s = t := by
  refine streamBisim_upToContext (Rel := fun u v ↦ u = s ∧ v = t) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨hhead, ?_⟩
  rw [hs, ht]
  exact StreamContextClosure.add
    (StreamContextClosure.smul a (StreamContextClosure.base ⟨rfl, rfl⟩))
    (StreamContextClosure.refl g)

/-- Geometric stream `n ↦ a ^ n` solving the stream differential equation `s.head = 1`,
`s' = a • s`. -/
@[expose] def geomStream (a : R) : Stream' R := fun n ↦ a ^ n

/-- Unapplied definitional unfolding of `geomStream`. -/
theorem geomStream_def (a : R) : geomStream a = fun n ↦ a ^ n := rfl

/-- Entrywise evaluation of `geomStream`. -/
@[simp] theorem geomStream_get (a : R) (n : ℕ) : (geomStream a).get n = a ^ n := rfl

/-- Head of `geomStream`. -/
theorem head_geomStream (a : R) : (geomStream a).head = 1 := pow_zero a

/-- Behavioral differential equation satisfied by `geomStream a`. -/
theorem streamDerivative_geomStream (a : R) :
    streamDerivative (geomStream a) = streamSmul a (geomStream a) :=
  funext fun n ↦ pow_succ' a n

/-- Uniqueness of the geometric stream as the sole solution to `s.head = 1` and `s' = a • s`. -/
theorem geomStream_unique (a : R) (s : Stream' R)
    (hhead : s.head = 1) (hderiv : streamDerivative s = streamSmul a s) :
    s = geomStream a := by
  refine streamAffineODE_unique a streamZero s (geomStream a) ?_ ?_ ?_
  · rw [hhead, head_geomStream]
  · rw [hderiv, streamAdd_zero_right]
  · rw [streamDerivative_geomStream, streamAdd_zero_right]

end StreamCalculusLaws

/-! #### Concrete Fibonacci Stream Witness -/

section ConcreteStreamWitness

private def fibPairStream (a b : ℕ) : Stream' ℕ :=
  Stream'.corec Prod.fst (fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2)) (a, b)

private theorem streamDerivative_fibPairStream (a b : ℕ) :
    streamDerivative (fibPairStream a b) = fibPairStream b (a + b) := by
  rw [fibPairStream, Stream'.corec_eq, streamDerivative_cons]
  rfl

private theorem streamAdd_fibPairStream (a b c d : ℕ) :
    streamAdd (fibPairStream a b) (fibPairStream c d) = fibPairStream (a + c) (b + d) := by
  let Rel : Stream' ℕ → Stream' ℕ → Prop := fun u v ↦
    ∃ a b c d : ℕ,
      u = streamAdd (fibPairStream a b) (fibPairStream c d) ∧
        v = fibPairStream (a + c) (b + d)
  refine streamBisim_coinduction_ext (R := Rel) ?_ ⟨a, b, c, d, rfl, rfl⟩
  rintro _ _ ⟨a, b, c, d, rfl, rfl⟩
  refine ⟨rfl, b, a + b, d, c + d, ?_, ?_⟩
  · change streamDerivative (streamAdd (fibPairStream a b) (fibPairStream c d)) = _
    rw [streamDerivative_add, streamDerivative_fibPairStream, streamDerivative_fibPairStream]
  · change streamDerivative (fibPairStream (a + c) (b + d)) = _
    rw [streamDerivative_fibPairStream]
    congr 1; omega

/-- Fibonacci stream `0, 1, 1, 2, 3, 5, 8, ...` constructed coinductively via `Stream'.corec`. -/
@[expose] def fibStream : Stream' ℕ :=
  Stream'.corec Prod.fst (fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2)) (0, 1)

/-- Unapplied definitional unfolding of `fibStream`. -/
theorem fibStream_def :
    fibStream = Stream'.corec Prod.fst (fun p : ℕ × ℕ ↦ (p.2, p.1 + p.2)) (0, 1) := rfl

/-- Initial value of `fibStream`. -/
@[simp] theorem head_fibStream : fibStream.head = 0 := rfl

/-- Second value of `fibStream`. -/
theorem head_streamDerivative_fibStream : (streamDerivative fibStream).head = 1 := rfl

/-- Second-order behavioral differential equation for `fibStream`. -/
theorem streamDerivative_two_fibStream :
    streamDerivative (streamDerivative fibStream) =
      streamAdd fibStream (streamDerivative fibStream) := by
  change streamDerivative (streamDerivative (fibPairStream 0 1)) =
    streamAdd (fibPairStream 0 1) (streamDerivative (fibPairStream 0 1))
  rw [streamDerivative_fibPairStream, streamDerivative_fibPairStream, streamAdd_fibPairStream]

/-- Coinductive uniqueness of the Fibonacci stream from its two initial values and second-order
behavioral differential equation. -/
theorem fibStream_unique (s : Stream' ℕ)
    (h0 : s.head = 0) (h1 : (streamDerivative s).head = 1)
    (h2 : streamDerivative (streamDerivative s) = streamAdd s (streamDerivative s)) :
    s = fibStream := by
  let Rel : Stream' ℕ → Stream' ℕ → Prop := fun u v ↦
    (u = s ∧ v = fibStream) ∨
      (u = streamDerivative s ∧ v = streamDerivative fibStream)
  refine streamBisim_upToContext (Rel := Rel) ?_ (Or.inl ⟨rfl, rfl⟩)
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨by rw [h0, head_fibStream], StreamContextClosure.base (Or.inr ⟨rfl, rfl⟩)⟩
  · refine ⟨by rw [h1, head_streamDerivative_fibStream], ?_⟩
    rw [h2, streamDerivative_two_fibStream]
    exact StreamContextClosure.add
      (StreamContextClosure.base (Or.inl ⟨rfl, rfl⟩))
      (StreamContextClosure.base (Or.inr ⟨rfl, rfl⟩))

/-- Concrete non-vacuity evaluation witness for `fibStream` and `geomStream`. -/
private theorem concrete_stream_witnesses :
    fibStream.get 6 = 8 ∧
      (streamConvolution (geomStream (1 : ℕ)) (geomStream (1 : ℕ))).get 4 = 5 := by
  refine ⟨by decide, ?_⟩
  simp [streamConvolution_get]

end ConcreteStreamWitness

end StreamCoalgebra

end PaperLib.Data.Rel.RelationKleeneCoinduction
