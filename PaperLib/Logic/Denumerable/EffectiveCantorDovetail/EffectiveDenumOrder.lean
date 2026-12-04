module

public import PaperLib.Computability.Halting.MyhillIsomorphism
public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.CalkinWilf
public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Tree
public import Mathlib.Data.Nat.Nth

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Effective Myhill–Cantor–Bernstein, Stern–Brocot Rationals, and HF Multisets

Three effective denumerability and order-stratified constructions under standard Lean axioms:
the effective Myhill–Cantor–Schröder–Bernstein isomorphism on denumerable types, the binary-path
Stern–Brocot bijection on positive rationals stratified by depth and sum height, and the
Matula–Gödel prime-factorization encoding of hereditarily finite multisets with primitive
recursive arithmetic operations.

## Main definitions

- `PaperLib.Logic.SubstructuralHuffmanCode.myhillStageTable`: finite-stage back-and-forth Myhill
  correspondence table on denumerable types.
- `PaperLib.Logic.SubstructuralHuffmanCode.effectiveCantorBernsteinEquiv`: effective bijection
  between denumerable types from mutual injections.
- `PaperLib.Logic.SubstructuralHuffmanCode.sternBrocotBST`,
  `PaperLib.Logic.SubstructuralHuffmanCode.sternBrocotBSTEquiv`,
  `PaperLib.Logic.SubstructuralHuffmanCode.sternBrocotDepth`,
  `PaperLib.Logic.SubstructuralHuffmanCode.posRatHeight`,
  `PaperLib.Logic.SubstructuralHuffmanCode.sternBrocotNatEquiv`,
  `PaperLib.Logic.SubstructuralHuffmanCode.sternBrocotDenumerablePosRat`: top-down Stern–Brocot
  binary search tree valuation, depth, sum height, and breadth-first enumeration of positive
  rationals `{q : ℚ // 0 < q}`.
- `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.rank`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.unrank`,
  `PaperLib.Logic.SubstructuralHuffmanCode.hfMultisetEquivMultiset`: hereditarily finite multisets
  via Matula–Gödel prime-factorization codes and their isomorphism with `Multiset HFMultiset`.

## Main results

- `PaperLib.Logic.SubstructuralHuffmanCode.effectiveCantorBernstein_computableEquiv`:
  computability, primitive recursiveness, finite-stage table membership, and set-image transport
  for the effective Myhill–Cantor–Schröder–Bernstein bijection.
- `PaperLib.Logic.SubstructuralHuffmanCode.positiveRationals_sternBrocot_heightOrder`:
  depth–height inequality, finiteness of height shells, depth monotonicity, level-index bounds,
  strict binary search tree ordering, and initial breadth-first values.
- `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.ext`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.rank_lt_of_mem`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.mem_wf`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.card_le_log_rank_add_one`: extensionality,
  strict rank descent, well-foundedness of membership, and logarithmic cardinality bound.
- `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_rank`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_unrank`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_add`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_singleton`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_count`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrecRel_mem`,
  `PaperLib.Logic.SubstructuralHuffmanCode.HFMultiset.primrec_card`: primitive recursiveness of
  hereditarily finite multiset operations.

## References

- H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN 978-0-12-238440-0.
- D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer-Verlag, Berlin, 1987,
  DOI 10.1007/978-3-662-02460-7.
- B. Bates, M. W. Bunder, and K. P. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European Journal of Combinatorics, 2010, DOI 10.1016/j.ejc.2010.04.002.
- E. Deutsch, *Rooted tree statistics from Matula numbers*, Discrete Applied Mathematics, 2012,
  DOI 10.1016/j.dam.2012.05.012.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Studies in Logic and the Foundations of Mathematics 125, Elsevier, 1989, ISBN 978-0-444-87295-1.
-/

namespace PaperLib.Logic.SubstructuralHuffmanCode

public section

/-! ## Section 1: Effective Myhill–Cantor–Schröder–Bernstein Isomorphism -/

private def encLift {α β : Type*} [Denumerable α] [Denumerable β] (f : α → β) (n : ℕ) : ℕ :=
  Encodable.encode (f (Denumerable.ofNat α n))

private lemma encLift_inj {α β : Type*} [Denumerable α] [Denumerable β] {f : α → β}
    (hf : Function.Injective f) : Function.Injective (encLift f) :=
  fun _ _ h ↦ by simpa using congrArg Encodable.encode (hf (Encodable.encode_injective h))

/-- Finite-stage Myhill correspondence table lifted from `Equiv.myhillTable`. -/
def myhillStageTable {α β : Type*} [Denumerable α] [Denumerable β]
    (f : α → β) (g : β → α) (n : ℕ) : List (α × β) :=
  (Equiv.myhillTable (encLift f) (encLift g) n).map
    fun p ↦ (Denumerable.ofNat α p.1, Denumerable.ofNat β p.2)

/-- Definitional characterization of `myhillStageTable` via `Equiv.myhillTable`. -/
theorem myhillStageTable_def {α β : Type*} [Denumerable α] [Denumerable β]
    (f : α → β) (g : β → α) (n : ℕ) :
    myhillStageTable f g n =
      (Equiv.myhillTable (fun k ↦ Encodable.encode (f (Denumerable.ofNat α k)))
        (fun k ↦ Encodable.encode (g (Denumerable.ofNat β k))) n).map
        fun p ↦ (Denumerable.ofNat α p.1, Denumerable.ofNat β p.2) := by rfl

@[simp]
theorem myhillStageTable_zero {α β : Type*} [Denumerable α] [Denumerable β]
    (f : α → β) (g : β → α) : myhillStageTable f g 0 = [] := by simp [myhillStageTable]

/-- Prefix monotonicity across stages of `myhillStageTable`. -/
theorem myhillStageTable_prefix {α β : Type*} [Denumerable α] [Denumerable β]
    (f : α → β) (g : β → α) {m n : ℕ} (hmn : m ≤ n) :
    myhillStageTable f g m <+: myhillStageTable f g n :=
  (Equiv.prefix_myhillTable hmn).map _

/-- Effective Myhill–Cantor–Schröder–Bernstein bijection built from `Equiv.myhillNat`. -/
def effectiveCantorBernsteinEquiv {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) : α ≃ β :=
  ((Denumerable.eqv α).trans (Equiv.myhillNat (encLift_inj hf) (encLift_inj hg))).trans
    (Denumerable.eqv β).symm

/-- Definitional characterization of `effectiveCantorBernsteinEquiv` via `Equiv.myhillNat`. -/
theorem effectiveCantorBernsteinEquiv_def {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    effectiveCantorBernsteinEquiv hf hg =
      ((Denumerable.eqv α).trans
        (Equiv.myhillNat
          (Encodable.encode_injective.comp (hf.comp (Denumerable.eqv α).symm.injective))
          (Encodable.encode_injective.comp (hg.comp (Denumerable.eqv β).symm.injective)))).trans
        (Denumerable.eqv β).symm := by rfl

/-- Forward evaluation of `effectiveCantorBernsteinEquiv` via `Equiv.myhillNat`. -/
@[simp]
theorem effectiveCantorBernsteinEquiv_apply {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) (a : α) :
    effectiveCantorBernsteinEquiv hf hg a =
      Denumerable.ofNat β
        (Equiv.myhillNat
          (Encodable.encode_injective.comp (hf.comp (Denumerable.eqv α).symm.injective))
          (Encodable.encode_injective.comp (hg.comp (Denumerable.eqv β).symm.injective))
          (Encodable.encode a)) := by rfl

/-- Inverse evaluation of `effectiveCantorBernsteinEquiv` via `(Equiv.myhillNat _ _).symm`. -/
@[simp]
theorem effectiveCantorBernsteinEquiv_symm_apply {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) (b : β) :
    (effectiveCantorBernsteinEquiv hf hg).symm b =
      Denumerable.ofNat α
        ((Equiv.myhillNat
          (Encodable.encode_injective.comp (hf.comp (Denumerable.eqv α).symm.injective))
          (Encodable.encode_injective.comp (hg.comp (Denumerable.eqv β).symm.injective))).symm
          (Encodable.encode b)) := by rfl

/-- Every `a : α` appears with its image in `myhillStageTable` at stage `encode a + 1`. -/
theorem effectiveCantorBernsteinEquiv_mem_myhillStageTable_succ {α β : Type*}
    [Denumerable α] [Denumerable β] {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (a : α) :
    (a, effectiveCantorBernsteinEquiv hf hg a) ∈
      myhillStageTable f g (Encodable.encode a + 1) :=
  List.mem_map.mpr ⟨(_, _), Equiv.mem_myhillTable_succ_myhillNat
    (encLift_inj hf) (encLift_inj hg) (Encodable.encode a), Prod.ext (by simp) rfl⟩

/-- Every `b : β` appears with its preimage in `myhillStageTable` at stage `encode b + 1`. -/
theorem effectiveCantorBernsteinEquiv_symm_mem_myhillStageTable_succ {α β : Type*}
    [Denumerable α] [Denumerable β] {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (b : β) :
    ((effectiveCantorBernsteinEquiv hf hg).symm b, b) ∈
      myhillStageTable f g (Encodable.encode b + 1) :=
  List.mem_map.mpr ⟨(_, _), Equiv.mem_myhillTable_succ_myhillNat_symm
    (encLift_inj hf) (encLift_inj hg) (Encodable.encode b), Prod.ext rfl (by simp)⟩

/-- Computability of `effectiveCantorBernsteinEquiv` when `f` and `g` are computable. -/
theorem effectiveCantorBernsteinEquiv_computable {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfc : Computable f) (hgc : Computable g) :
    (effectiveCantorBernsteinEquiv hf hg).Computable :=
  ((Computable.eqv α).trans (Equiv.computable_myhillNat (encLift_inj hf) (encLift_inj hg)
    (Computable.encode.comp (hfc.comp (Computable.ofNat α)))
    (Computable.encode.comp (hgc.comp (Computable.ofNat β))))).trans (Computable.eqv β).symm

/-- Primitive recursiveness of `effectiveCantorBernsteinEquiv` and its inverse. -/
theorem effectiveCantorBernsteinEquiv_primrec {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfp : Primrec f) (hgp : Primrec g) :
    Primrec (effectiveCantorBernsteinEquiv hf hg) ∧
      Primrec (effectiveCantorBernsteinEquiv hf hg).symm := by
  have hm := Equiv.primrec_myhillNat (encLift_inj hf) (encLift_inj hg)
    (Primrec.encode.comp (hfp.comp (Primrec.ofNat α)))
    (Primrec.encode.comp (hgp.comp (Primrec.ofNat β)))
  exact ⟨(Primrec.ofNat β).comp (hm.1.comp Primrec.encode),
    (Primrec.ofNat α).comp (hm.2.comp Primrec.encode)⟩

/-- Set-image transport for `effectiveCantorBernsteinEquiv` under mutual one-one reductions. -/
theorem effectiveCantorBernsteinEquiv_image_eq {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    {A : Set α} {B : Set β} (hAB : ∀ a, a ∈ A ↔ f a ∈ B) (hBA : ∀ b, b ∈ B ↔ g b ∈ A) :
    effectiveCantorBernsteinEquiv hf hg '' A = B ∧
      (effectiveCantorBernsteinEquiv hf hg).symm '' B = A := by
  let p : ℕ → Prop := fun n ↦ Denumerable.ofNat α n ∈ A
  let q : ℕ → Prop := fun m ↦ Denumerable.ofNat β m ∈ B
  have he : ∀ a : α, a ∈ A ↔ effectiveCantorBernsteinEquiv hf hg a ∈ B := fun a ↦ by
    have hnat := Equiv.myhillNat_iff (encLift_inj hf) (encLift_inj hg) (p := p) (q := q)
      (fun n ↦ by simpa [p, q, encLift] using hAB (Denumerable.ofNat α n))
      (fun m ↦ by simpa [p, q, encLift] using hBA (Denumerable.ofNat β m)) (Encodable.encode a)
    change a ∈ A ↔ Denumerable.ofNat β (Equiv.myhillNat _ _ (Encodable.encode a)) ∈ B
    simpa only [p, q, Denumerable.ofNat_encode] using hnat
  have hfwd : effectiveCantorBernsteinEquiv hf hg '' A = B := Set.ext fun b ↦
    ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (he a).mp ha, fun hb ↦
      ⟨(effectiveCantorBernsteinEquiv hf hg).symm b,
        (he _).mpr (by simpa using hb), Equiv.apply_symm_apply _ b⟩⟩
  refine ⟨hfwd, ?_⟩; rw [← hfwd, Set.image_image]; ext a; simp

/-- **Effective Myhill–Cantor–Schröder–Bernstein Isomorphism**: computable/primitive-recursive
bijection with finite-stage table witnesses and intertwined-set image transport. -/
theorem effectiveCantorBernstein_computableEquiv {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfc : Computable f) (hgc : Computable g) :
    let e := effectiveCantorBernsteinEquiv hf hg
    e.Computable ∧
      (Primrec f → Primrec g → Primrec e ∧ Primrec e.symm) ∧
      (∀ a : α, (a, e a) ∈ myhillStageTable f g (Encodable.encode a + 1)) ∧
      (∀ b : β, (e.symm b, b) ∈ myhillStageTable f g (Encodable.encode b + 1)) ∧
      (∀ {A : Set α} {B : Set β},
        (∀ a, a ∈ A ↔ f a ∈ B) → (∀ b, b ∈ B ↔ g b ∈ A) → e '' A = B ∧ e.symm '' B = A) :=
  ⟨effectiveCantorBernsteinEquiv_computable hf hg hfc hgc,
    effectiveCantorBernsteinEquiv_primrec hf hg,
    effectiveCantorBernsteinEquiv_mem_myhillStageTable_succ hf hg,
    effectiveCantorBernsteinEquiv_symm_mem_myhillStageTable_succ hf hg,
    effectiveCantorBernsteinEquiv_image_eq hf hg⟩

/-- Positive witness: primitive-recursive bijection mapping `{2 ∣ n}` onto `{3 ∣ n}`. -/
private theorem effectiveCantor_witness_mulTwo_mulThree :
    ∃ e : ℕ ≃ ℕ, e.Computable ∧ Primrec e ∧ Primrec e.symm ∧
      e '' {n : ℕ | 2 ∣ n} = {n : ℕ | 3 ∣ n} ∧
      e.symm '' {n : ℕ | 3 ∣ n} = {n : ℕ | 2 ∣ n} := by
  let f : ℕ → ℕ := fun n ↦ if 2 ∣ n then 3 * n else 3 * n + 1
  let g : ℕ → ℕ := fun n ↦ if 3 ∣ n then 2 * n else 2 * n + 1
  have hf : Function.Injective f := fun _ _ h ↦ by dsimp only [f] at h; split_ifs at h <;> omega
  have hg : Function.Injective g := fun _ _ h ↦ by dsimp only [g] at h; split_ifs at h <;> omega
  have hfp : Primrec f := Primrec.ite (Primrec.nat_dvd.comp (Primrec.const 2) Primrec.id)
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
  have hgp : Primrec g := Primrec.ite (Primrec.nat_dvd.comp (Primrec.const 3) Primrec.id)
    Primrec.nat_double Primrec.nat_double_succ
  have hm := effectiveCantorBernstein_computableEquiv hf hg hfp.to_comp hgp.to_comp
  have hp := hm.2.1 hfp hgp
  have hi := hm.2.2.2.2 (A := {n : ℕ | 2 ∣ n}) (B := {n : ℕ | 3 ∣ n})
    (fun a ↦ by simp only [Set.mem_ofPred_eq, f]
                split_ifs with h <;> simp [h, Nat.dvd_iff_mod_eq_zero])
    (fun b ↦ by simp only [Set.mem_ofPred_eq, g]
                split_ifs with h <;> simp [h, Nat.dvd_iff_mod_eq_zero])
  exact ⟨effectiveCantorBernsteinEquiv hf hg, hm.1, hp.1, hp.2, hi.1, hi.2⟩

/-- Negative witness: `∅` and `Set.univ` on `ℕ` are neither one-one equivalent nor bijective. -/
private theorem effectiveCantor_witness_not_oneOneEquiv_empty_univ :
    ¬ OneOneEquiv (· ∈ (∅ : Set ℕ)) (· ∈ (Set.univ : Set ℕ)) ∧
      ¬ ∃ e : ℕ ≃ ℕ, e '' (∅ : Set ℕ) = Set.univ :=
  ⟨fun ⟨⟨_, _, _, hf⟩, _⟩ ↦ by simpa using hf 0,
    fun ⟨e, he⟩ ↦ by have h : (0 : ℕ) ∈ e '' (∅ : Set ℕ) := he.symm ▸ trivial; simp at h⟩

/-! ## Section 2: Positive Rationals Stern–Brocot Tree & Height-Order Stratification -/

/-- Top-down Stern–Brocot BST evaluation obtained by reversing the bottom-up Calkin–Wilf path
in `PaperLib.Rat.sternBrocotEval`. -/
def sternBrocotBST (w : List Bool) : {q : ℚ // 0 < q} :=
  PaperLib.Rat.sternBrocotEval w.reverse

/-- Definitional formula for `sternBrocotBST`. -/
theorem sternBrocotBST_def (w : List Bool) :
    sternBrocotBST w = PaperLib.Rat.sternBrocotEval w.reverse := by rfl

/-- Evaluation of `sternBrocotBST` at the empty word. -/
@[simp]
theorem sternBrocotBST_nil : sternBrocotBST [] = ⟨1, one_pos⟩ := by
  simp [sternBrocotBST]

/-- Left-step recursion for `sternBrocotBST`. -/
@[simp]
theorem sternBrocotBST_false_cons (w : List Bool) :
    sternBrocotBST (false :: w) = PaperLib.Rat.sternBrocotLeft (sternBrocotBST w) := by
  simp [sternBrocotBST]

/-- Right-step recursion for `sternBrocotBST`. -/
@[simp]
theorem sternBrocotBST_true_cons (w : List Bool) :
    sternBrocotBST (true :: w) = PaperLib.Rat.sternBrocotRight (sternBrocotBST w) := by
  simp [sternBrocotBST]

/-- Bijection `List Bool ≃ {q : ℚ // 0 < q}` sending a top-down Stern–Brocot BST path to its
positive rational value. -/
def sternBrocotBSTEquiv : List Bool ≃ {q : ℚ // 0 < q} :=
  (Equiv.mk List.reverse List.reverse List.reverse_reverse List.reverse_reverse).trans
    PaperLib.Rat.sternDiatomicEquiv

/-- Definitional characterization of `sternBrocotBSTEquiv`. -/
theorem sternBrocotBSTEquiv_def :
    sternBrocotBSTEquiv =
      (Equiv.mk List.reverse List.reverse List.reverse_reverse List.reverse_reverse).trans
        PaperLib.Rat.sternDiatomicEquiv := by rfl

/-- Forward evaluation of `sternBrocotBSTEquiv`. -/
@[simp]
theorem sternBrocotBSTEquiv_apply (w : List Bool) :
    sternBrocotBSTEquiv w = sternBrocotBST w := by
  simp [sternBrocotBSTEquiv, sternBrocotBST]

/-- Inverse evaluation of `sternBrocotBSTEquiv` via `PaperLib.Rat.sternBrocotCode`. -/
@[simp]
theorem sternBrocotBSTEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotBSTEquiv.symm q = (PaperLib.Rat.sternBrocotCode q).reverse := by
  simp [sternBrocotBSTEquiv]

private lemma sternBrocotLeft_strictMono {q₁ q₂ : {q : ℚ // 0 < q}} (h : q₁ < q₂) :
    PaperLib.Rat.sternBrocotLeft q₁ < PaperLib.Rat.sternBrocotLeft q₂ := by
  change (PaperLib.Rat.sternBrocotLeft q₁).1 < (PaperLib.Rat.sternBrocotLeft q₂).1
  rw [PaperLib.Rat.coe_sternBrocotLeft, PaperLib.Rat.coe_sternBrocotLeft,
    div_lt_div_iff₀ (add_pos q₁.2 one_pos) (add_pos q₂.2 one_pos)]
  have h12 : q₁.1 < q₂.1 := h
  nlinarith

private lemma sternBrocotRight_strictMono {q₁ q₂ : {q : ℚ // 0 < q}} (h : q₁ < q₂) :
    PaperLib.Rat.sternBrocotRight q₁ < PaperLib.Rat.sternBrocotRight q₂ := by
  change (PaperLib.Rat.sternBrocotRight q₁).1 < (PaperLib.Rat.sternBrocotRight q₂).1
  rw [PaperLib.Rat.coe_sternBrocotRight, PaperLib.Rat.coe_sternBrocotRight]
  have h12 : q₁.1 < q₂.1 := h
  linarith

/-- Strict left-subtree BST ordering for `sternBrocotBST`. -/
theorem sternBrocotBST_append_false_lt (w p : List Bool) :
    sternBrocotBST (w ++ false :: p) < sternBrocotBST w := by
  induction w with
  | nil =>
    simp only [List.nil_append, sternBrocotBST_nil, sternBrocotBST_false_cons]
    exact PaperLib.Rat.sternBrocotLeft_lt_one (sternBrocotBST p)
  | cons b w ih =>
    cases b with
    | false =>
      simpa [sternBrocotBST_false_cons] using sternBrocotLeft_strictMono ih
    | true =>
      simpa [sternBrocotBST_true_cons] using sternBrocotRight_strictMono ih

/-- Strict right-subtree BST ordering for `sternBrocotBST`. -/
theorem sternBrocotBST_lt_append_true (w p : List Bool) :
    sternBrocotBST w < sternBrocotBST (w ++ true :: p) := by
  induction w with
  | nil =>
    simp only [List.nil_append, sternBrocotBST_nil, sternBrocotBST_true_cons]
    exact PaperLib.Rat.one_lt_sternBrocotRight (sternBrocotBST p)
  | cons b w ih =>
    cases b with
    | false =>
      simpa [sternBrocotBST_false_cons] using sternBrocotLeft_strictMono ih
    | true =>
      simpa [sternBrocotBST_true_cons] using sternBrocotRight_strictMono ih

/-- Combined strict BST subtree ordering for `sternBrocotBST`. -/
theorem sternBrocotBST_subtree_order (p p' w : List Bool) :
    sternBrocotBST (w ++ false :: p) < sternBrocotBST w ∧
      sternBrocotBST w < sternBrocotBST (w ++ true :: p') :=
  ⟨sternBrocotBST_append_false_lt w p, sternBrocotBST_lt_append_true w p'⟩

/-- Stern–Brocot depth of a positive rational `q`. -/
def sternBrocotDepth (q : {q : ℚ // 0 < q}) : ℕ :=
  (sternBrocotBSTEquiv.symm q).length

/-- Definitional formula for `sternBrocotDepth`. -/
theorem sternBrocotDepth_def (q : {q : ℚ // 0 < q}) :
    sternBrocotDepth q = (sternBrocotBSTEquiv.symm q).length := by rfl

/-- Sum height `|num| + den` of a positive rational `q`. -/
def posRatHeight (q : {q : ℚ // 0 < q}) : ℕ := q.1.num.natAbs + q.1.den

/-- Definitional formula for `posRatHeight`. -/
theorem posRatHeight_def (q : {q : ℚ // 0 < q}) :
    posRatHeight q = q.1.num.natAbs + q.1.den := by rfl

private lemma length_add_two_le_posRatHeight_sternBrocotBST (w : List Bool) :
    w.length + 2 ≤ posRatHeight (sternBrocotBST w) := by
  induction w with
  | nil =>
    simp [posRatHeight]
  | cons b w ih =>
    cases b with
    | false =>
      have hnum : 1 ≤ (sternBrocotBST w).1.num.natAbs := by
        have hpos : (0 : ℤ) < (sternBrocotBST w).1.num := Rat.num_pos.mpr (sternBrocotBST w).2
        omega
      simp only [List.length_cons, sternBrocotBST_false_cons, posRatHeight,
        PaperLib.Rat.natAbs_num_sternBrocotLeft, PaperLib.Rat.den_sternBrocotLeft]
      simp only [posRatHeight] at ih
      omega
    | true =>
      have hden : 1 ≤ (sternBrocotBST w).1.den := (sternBrocotBST w).1.den_pos
      simp only [List.length_cons, sternBrocotBST_true_cons, posRatHeight,
        PaperLib.Rat.natAbs_num_sternBrocotRight, PaperLib.Rat.den_sternBrocotRight]
      simp only [posRatHeight] at ih
      omega

/-- Height–depth bound: every positive rational `q` satisfies
`sternBrocotDepth q + 2 ≤ posRatHeight q`. -/
theorem sternBrocotDepth_add_two_le_posRatHeight (q : {q : ℚ // 0 < q}) :
    sternBrocotDepth q + 2 ≤ posRatHeight q := by
  have h := length_add_two_le_posRatHeight_sternBrocotBST (sternBrocotBSTEquiv.symm q)
  have hq : sternBrocotBST (sternBrocotBSTEquiv.symm q) = q := by
    rw [← sternBrocotBSTEquiv_apply, Equiv.apply_symm_apply]
  rw [hq] at h
  exact h

/-- Breadth-first bijection `ℕ ≃ {q : ℚ // 0 < q}` stratified by Stern–Brocot depth. -/
def sternBrocotNatEquiv : ℕ ≃ {q : ℚ // 0 < q} :=
  Nat.lengthLexEquiv.symm.trans sternBrocotBSTEquiv

/-- Definitional characterization of `sternBrocotNatEquiv`. -/
theorem sternBrocotNatEquiv_def :
    sternBrocotNatEquiv = Nat.lengthLexEquiv.symm.trans sternBrocotBSTEquiv := by rfl

/-- Forward evaluation of `sternBrocotNatEquiv` via `sternBrocotBST`. -/
@[simp]
theorem sternBrocotNatEquiv_apply (n : ℕ) :
    sternBrocotNatEquiv n = sternBrocotBST (Nat.ofLengthLexRank n) := by
  simp [sternBrocotNatEquiv]

/-- Inverse evaluation of `sternBrocotNatEquiv` via `Nat.lengthLexRank`. -/
@[simp]
theorem sternBrocotNatEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotNatEquiv.symm q = Nat.lengthLexRank (PaperLib.Rat.sternBrocotCode q).reverse := by
  simp [sternBrocotNatEquiv]

/-- Explicit `Denumerable` structure on `{q : ℚ // 0 < q}` via `sternBrocotNatEquiv`. -/
@[instance_reducible]
def sternBrocotDenumerablePosRat : Denumerable {q : ℚ // 0 < q} :=
  Denumerable.mk' sternBrocotNatEquiv.symm

/-- Encoding map of `sternBrocotDenumerablePosRat`. -/
theorem sternBrocotDenumerablePosRat_encode (q : {q : ℚ // 0 < q}) :
    @Encodable.encode _ sternBrocotDenumerablePosRat.toEncodable q =
      sternBrocotNatEquiv.symm q := by rfl

/-- Decoding map of `sternBrocotDenumerablePosRat`. -/
theorem sternBrocotDenumerablePosRat_ofNat (n : ℕ) :
    @Denumerable.ofNat _ sternBrocotDenumerablePosRat n = sternBrocotNatEquiv n := by rfl

/-- Exact level-index bounds: `2 ^ d - 1 ≤ sternBrocotNatEquiv.symm q < 2 ^ (d + 1) - 1`. -/
theorem sternBrocotNatEquiv_symm_bounds (q : {q : ℚ // 0 < q}) :
    2 ^ sternBrocotDepth q - 1 ≤ sternBrocotNatEquiv.symm q ∧
      sternBrocotNatEquiv.symm q < 2 ^ (sternBrocotDepth q + 1) - 1 := by
  have hlen : (PaperLib.Rat.sternBrocotCode q).reverse.length = sternBrocotDepth q := by
    simp [sternBrocotDepth]
  rw [sternBrocotNatEquiv_symm_apply]
  exact ⟨by simpa [hlen] using
      Nat.lengthLexRank_ge_two_pow_sub_one (PaperLib.Rat.sternBrocotCode q).reverse,
    by simpa [hlen] using
      Nat.lengthLexRank_lt_two_pow_succ_sub_one (PaperLib.Rat.sternBrocotCode q).reverse⟩

/-- Depth-level monotonicity of `sternBrocotNatEquiv`. -/
theorem sternBrocotDepth_sternBrocotNatEquiv_mono {m n : ℕ} (hmn : m ≤ n) :
    sternBrocotDepth (sternBrocotNatEquiv m) ≤ sternBrocotDepth (sternBrocotNatEquiv n) := by
  by_contra hlt
  have hm := (sternBrocotNatEquiv_symm_bounds (sternBrocotNatEquiv m)).1
  have hn := (sternBrocotNatEquiv_symm_bounds (sternBrocotNatEquiv n)).2
  rw [Equiv.symm_apply_apply] at hm hn
  have hpow : 2 ^ (sternBrocotDepth (sternBrocotNatEquiv n) + 1) ≤
      2 ^ sternBrocotDepth (sternBrocotNatEquiv m) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ 2 ^ sternBrocotDepth (sternBrocotNatEquiv m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (sternBrocotDepth (sternBrocotNatEquiv n) + 1) := Nat.one_le_two_pow
  omega

/-- Finiteness of height shells `{q : {q : ℚ // 0 < q} | posRatHeight q ≤ H}`. -/
theorem posRatHeight_shell_finite (H : ℕ) :
    ({q : {q : ℚ // 0 < q} | posRatHeight q ≤ H}).Finite := by
  refine ((Finset.range (2 ^ (H + 1))).finite_toSet.image sternBrocotNatEquiv).subset fun q hq ↦ ?_
  change posRatHeight q ≤ H at hq
  have hdep : sternBrocotDepth q + 2 ≤ posRatHeight q :=
    sternBrocotDepth_add_two_le_posRatHeight q
  have hbd := (sternBrocotNatEquiv_symm_bounds q).2
  have hpow : 2 ^ (sternBrocotDepth q + 1) ≤ 2 ^ (H + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨sternBrocotNatEquiv.symm q,
    Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_lt_of_le hbd (Nat.sub_le _ _)) hpow),
    sternBrocotNatEquiv.apply_symm_apply q⟩

/-- **Positive Rationals Stern–Brocot Tree & Height-Order Stratification**: height–depth bound,
shell finiteness, depth monotonicity, level-index bounds, strict BST order, and witnesses 0..6. -/
theorem positiveRationals_sternBrocot_heightOrder :
    (∀ q : {q : ℚ // 0 < q}, sternBrocotDepth q + 2 ≤ posRatHeight q) ∧
      (∀ H : ℕ, ({q : {q : ℚ // 0 < q} | posRatHeight q ≤ H}).Finite) ∧
      (∀ m n : ℕ, m ≤ n →
        sternBrocotDepth (sternBrocotNatEquiv m) ≤ sternBrocotDepth (sternBrocotNatEquiv n)) ∧
      (∀ q : {q : ℚ // 0 < q},
        2 ^ sternBrocotDepth q - 1 ≤ sternBrocotNatEquiv.symm q ∧
          sternBrocotNatEquiv.symm q < 2 ^ (sternBrocotDepth q + 1) - 1) ∧
      (∀ p p' w : List Bool,
        sternBrocotBST (w ++ false :: p) < sternBrocotBST w ∧
          sternBrocotBST w < sternBrocotBST (w ++ true :: p')) ∧
      ((sternBrocotNatEquiv 0 : ℚ) = 1 ∧ (sternBrocotNatEquiv 1 : ℚ) = 1 / 2 ∧
        (sternBrocotNatEquiv 2 : ℚ) = 2 ∧ (sternBrocotNatEquiv 3 : ℚ) = 1 / 3 ∧
        (sternBrocotNatEquiv 4 : ℚ) = 2 / 3 ∧ (sternBrocotNatEquiv 5 : ℚ) = 3 / 2 ∧
        (sternBrocotNatEquiv 6 : ℚ) = 3) := by
  refine ⟨sternBrocotDepth_add_two_le_posRatHeight, posRatHeight_shell_finite,
    fun _ _ hmn ↦ sternBrocotDepth_sternBrocotNatEquiv_mono hmn,
    sternBrocotNatEquiv_symm_bounds,
    sternBrocotBST_subtree_order,
    ?_⟩
  have hw0 : Nat.ofLengthLexRank 0 = [] := Nat.ofLengthLexRank_zero
  have hw1 : Nat.ofLengthLexRank 1 = [false] := by
    simpa [hw0] using Nat.ofLengthLexRank_two_mul_add_one 0
  have hw2 : Nat.ofLengthLexRank 2 = [true] := by
    simpa [hw0] using Nat.ofLengthLexRank_two_mul_add_two 0
  have hw3 : Nat.ofLengthLexRank 3 = [false, false] := by
    simpa [hw1] using Nat.ofLengthLexRank_two_mul_add_one 1
  have hw4 : Nat.ofLengthLexRank 4 = [false, true] := by
    simpa [hw1] using Nat.ofLengthLexRank_two_mul_add_two 1
  have hw5 : Nat.ofLengthLexRank 5 = [true, false] := by
    simpa [hw2] using Nat.ofLengthLexRank_two_mul_add_one 2
  have hw6 : Nat.ofLengthLexRank 6 = [true, true] := by
    simpa [hw2] using Nat.ofLengthLexRank_two_mul_add_two 2
  exact ⟨by simp [hw0],
    by simp [hw1, PaperLib.Rat.coe_sternBrocotLeft]; norm_num,
    by simp [hw2, PaperLib.Rat.coe_sternBrocotRight]; norm_num,
    by simp [hw3, PaperLib.Rat.coe_sternBrocotLeft]; norm_num,
    by simp [hw4, PaperLib.Rat.coe_sternBrocotLeft, PaperLib.Rat.coe_sternBrocotRight]; norm_num,
    by simp [hw5, PaperLib.Rat.coe_sternBrocotLeft, PaperLib.Rat.coe_sternBrocotRight]; norm_num,
    by simp [hw6, PaperLib.Rat.coe_sternBrocotRight]; norm_num⟩

/-! ## Section 3: Hereditarily Finite Multisets (`HFMultiset`) -/

/-- Hereditarily finite multiset encoded uniquely via Matula–Gödel prime factorization. -/
structure HFMultiset where
  /-- The positive-integer Matula–Gödel prime-factorization code. -/
  code : ℕ+
  deriving DecidableEq

/-- Canonical bijection `HFMultiset ≃ ℕ` sending `m` to `(m.code : ℕ) - 1`. -/
def HFMultiset.rank : HFMultiset ≃ ℕ where
  toFun m := (m.code : ℕ) - 1
  invFun n := ⟨⟨n + 1, Nat.succ_pos n⟩⟩
  left_inv := fun ⟨c⟩ ↦ by dsimp only; congr 1; exact PNat.eq (Nat.sub_add_cancel c.pos)
  right_inv n := by simp

/-- Inverse of `HFMultiset.rank`, decoding `n : ℕ` to code `n + 1`. -/
def HFMultiset.unrank (n : ℕ) : HFMultiset := HFMultiset.rank.symm n

/-- Definitional formula for `HFMultiset.rank`. -/
theorem HFMultiset.rank_apply (m : HFMultiset) : m.rank = (m.code : ℕ) - 1 := by rfl

/-- Definitional formula for `HFMultiset.unrank`. -/
theorem HFMultiset.unrank_def (n : ℕ) :
    HFMultiset.unrank n = ⟨⟨n + 1, Nat.succ_pos n⟩⟩ := by rfl

@[simp]
theorem HFMultiset.rank_unrank (n : ℕ) : (HFMultiset.unrank n).rank = n :=
  HFMultiset.rank.apply_symm_apply n

@[simp]
theorem HFMultiset.unrank_rank (m : HFMultiset) : HFMultiset.unrank m.rank = m :=
  HFMultiset.rank.symm_apply_apply m

/-- Relation between `HFMultiset.rank` and the underlying positive-integer code. -/
theorem HFMultiset.rank_add_one (m : HFMultiset) : m.rank + 1 = (m.code : ℕ) :=
  Nat.sub_add_cancel m.code.pos

/-- Canonical `Denumerable` instance on `HFMultiset` induced by `HFMultiset.rank`. -/
instance HFMultiset.instDenumerable : Denumerable HFMultiset :=
  Denumerable.mk' HFMultiset.rank

/-- Decoding `Denumerable.ofNat HFMultiset` agrees with `HFMultiset.unrank`. -/
@[simp]
theorem HFMultiset.ofNat_eq_unrank (n : ℕ) :
    Denumerable.ofNat HFMultiset n = HFMultiset.unrank n := by rfl

/-- Encoding `Encodable.encode` on `HFMultiset` agrees with `HFMultiset.rank`. -/
@[simp]
theorem HFMultiset.encode_eq_rank (m : HFMultiset) : Encodable.encode m = m.rank := by rfl

/-- Canonical `Primcodable` instance on `HFMultiset` induced by `HFMultiset.rank`. -/
instance HFMultiset.instPrimcodable : Primcodable HFMultiset where
  toEncodable := HFMultiset.instDenumerable.toEncodable
  prim := Nat.Primrec.succ.of_eq fun n ↦ by
    change Encodable.encode (some (HFMultiset.rank.symm n)) = n + 1
    rw [Encodable.encode_some]; exact congrArg (· + 1) (HFMultiset.rank.apply_symm_apply n)

private lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

/-- Empty hereditarily finite multiset (`code = 1`, `rank = 0`). -/
def HFMultiset.empty : HFMultiset := ⟨1⟩

/-- Singleton hereditarily finite multiset `{x}`, encoded by `p_{rank x}`. -/
noncomputable def HFMultiset.singleton (x : HFMultiset) : HFMultiset :=
  ⟨⟨Nat.nth Nat.Prime x.rank, (nth_prime_prime x.rank).pos⟩⟩

/-- Multiset sum on `HFMultiset`, encoded by multiplying Gödel codes. -/
def HFMultiset.add (m₁ m₂ : HFMultiset) : HFMultiset := ⟨m₁.code * m₂.code⟩

/-- Multiplicity of `x` in `m`, given by the `p_{rank x}`-adic valuation of `m.code`. -/
noncomputable def HFMultiset.count (x m : HFMultiset) : ℕ :=
  padicValNat (Nat.nth Nat.Prime x.rank) (m.code : ℕ)

/-- Membership predicate `x ∈ m` on `HFMultiset`: `0 < count x m`. -/
def HFMultiset.mem (x m : HFMultiset) : Prop := 0 < HFMultiset.count x m

/-- Canonical `Membership` instance on `HFMultiset` given by `HFMultiset.mem`. -/
instance HFMultiset.instMembership : Membership HFMultiset HFMultiset :=
  ⟨fun m x ↦ HFMultiset.mem x m⟩

/-- Cardinality (total multiplicity) of `m : HFMultiset`. -/
def HFMultiset.card (m : HFMultiset) : ℕ := (m.code : ℕ).primeFactorsList.length

/-- Characterization of `x ∈ m` on `HFMultiset` via positive multiplicity. -/
theorem HFMultiset.mem_def (x m : HFMultiset) : (x ∈ m) ↔ 0 < HFMultiset.count x m := Iff.rfl

@[simp]
theorem HFMultiset.rank_empty : HFMultiset.empty.rank = 0 := by
  simp [HFMultiset.rank, HFMultiset.empty]

@[simp]
theorem HFMultiset.rank_singleton (x : HFMultiset) :
    (HFMultiset.singleton x).rank = Nat.nth Nat.Prime x.rank - 1 := by
  simp [HFMultiset.rank, HFMultiset.singleton]

@[simp]
theorem HFMultiset.rank_add (m₁ m₂ : HFMultiset) :
    (m₁.add m₂).rank = (m₁.rank + 1) * (m₂.rank + 1) - 1 := by
  simp only [HFMultiset.rank, HFMultiset.add, Equiv.coe_fn_mk, PNat.mul_coe]
  rw [Nat.sub_add_cancel m₁.code.pos, Nat.sub_add_cancel m₂.code.pos]

@[simp]
theorem HFMultiset.count_empty (x : HFMultiset) : HFMultiset.count x HFMultiset.empty = 0 := by
  simp [HFMultiset.count, HFMultiset.empty, Nat.padicValNat_def,
    ← Nat.factorization_def _ (nth_prime_prime x.rank)]

@[simp]
theorem HFMultiset.not_mem_empty (x : HFMultiset) : x ∉ HFMultiset.empty := by
  simp [HFMultiset.mem_def]

@[simp]
theorem HFMultiset.count_add (x m₁ m₂ : HFMultiset) :
    HFMultiset.count x (m₁.add m₂) = HFMultiset.count x m₁ + HFMultiset.count x m₂ := by
  simp only [HFMultiset.count, HFMultiset.add, PNat.mul_coe, Nat.padicValNat_def,
    ← Nat.factorization_def _ (nth_prime_prime x.rank)]
  exact congrArg (fun f : ℕ →₀ ℕ ↦ f (Nat.nth Nat.Prime x.rank))
    (Nat.factorization_mul m₁.code.ne_zero m₂.code.ne_zero)

@[simp]
theorem HFMultiset.count_singleton (x y : HFMultiset) :
    HFMultiset.count x (HFMultiset.singleton y) = if x = y then 1 else 0 := by
  have hpy := nth_prime_prime y.rank
  simp only [HFMultiset.count, HFMultiset.singleton, Nat.padicValNat_def,
    ← Nat.factorization_def _ (nth_prime_prime x.rank)]
  change (Nat.nth Nat.Prime y.rank).factorization (Nat.nth Nat.Prime x.rank) = _
  rw [hpy.factorization, Finsupp.single_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : Nat.nth Nat.Prime y.rank ≠ Nat.nth Nat.Prime x.rank := fun h ↦
      hxy (HFMultiset.rank.injective (Nat.nth_injective Nat.infinite_setOfPred_prime h)).symm
    simp [hxy, hne]

@[simp]
theorem HFMultiset.mem_singleton (x y : HFMultiset) : x ∈ HFMultiset.singleton y ↔ x = y := by
  simp only [HFMultiset.mem_def, HFMultiset.count_singleton]; split_ifs with h <;> simp [h]

@[simp]
theorem HFMultiset.card_empty : HFMultiset.empty.card = 0 := by
  simp [HFMultiset.card, HFMultiset.empty]

@[simp]
theorem HFMultiset.card_singleton (x : HFMultiset) : (HFMultiset.singleton x).card = 1 := by
  change (Nat.nth Nat.Prime x.rank).primeFactorsList.length = 1
  rw [Nat.primeFactorsList_prime (nth_prime_prime x.rank)]; rfl

@[simp]
theorem HFMultiset.card_add (m₁ m₂ : HFMultiset) : (m₁.add m₂).card = m₁.card + m₂.card := by
  simp only [HFMultiset.card, HFMultiset.add, PNat.mul_coe]
  rw [(Nat.perm_primeFactorsList_mul m₁.code.ne_zero m₂.code.ne_zero).length_eq, List.length_append]

private lemma hfMultiset_count_map_eq (m x : HFMultiset) :
    (Multiset.ofList ((m.code : ℕ).primeFactorsList.map
      (fun p ↦ HFMultiset.unrank (Nat.count Nat.Prime p)))).count x = HFMultiset.count x m := by
  rw [Multiset.coe_count, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  have hfilt : (m.code : ℕ).primeFactorsList.filter
      ((· == x) ∘ fun p ↦ HFMultiset.unrank (Nat.count Nat.Prime p)) =
      (m.code : ℕ).primeFactorsList.filter (fun p ↦ p == Nat.nth Nat.Prime x.rank) := by
    refine List.filter_congr fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    rw [Function.comp_apply, Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact ⟨fun h ↦ by
        have hr := congrArg HFMultiset.rank h
        rw [HFMultiset.rank_unrank] at hr
        rw [← hr, Nat.nth_count hpr],
      fun h ↦ by
        rw [h, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime, HFMultiset.unrank_rank]⟩
  rw [hfilt, ← List.countP_eq_length_filter, ← List.count_eq_countP, Nat.primeFactorsList_count_eq,
    HFMultiset.count, Nat.padicValNat_def, Nat.factorization_def _ (nth_prime_prime _)]

/-- Canonical bijection `HFMultiset ≃ Multiset HFMultiset`. -/
noncomputable def hfMultisetEquivMultiset : HFMultiset ≃ Multiset HFMultiset where
  toFun m := ↑((m.code : ℕ).primeFactorsList.map
    fun p ↦ HFMultiset.unrank (Nat.count Nat.Prime p))
  invFun s := ⟨⟨(s.map (fun x : HFMultiset ↦ Nat.nth Nat.Prime x.rank)).prod,
    Multiset.prod_pos fun p hp ↦ by
      rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩; exact (nth_prime_prime x.rank).pos⟩⟩
  left_inv := fun ⟨c⟩ ↦ by
    dsimp only; congr 1; apply PNat.eq
    change (Multiset.map (fun x : HFMultiset ↦ Nat.nth Nat.Prime x.rank)
      ↑((c : ℕ).primeFactorsList.map
        fun p ↦ HFMultiset.unrank (Nat.count Nat.Prime p))).prod = (c : ℕ)
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_map,
      List.map_congr_left (g := id) fun p hp ↦ by
        simp [Nat.nth_count (Nat.prime_of_mem_primeFactorsList hp)],
      List.map_id]
    exact Nat.prod_primeFactorsList c.ne_zero
  right_inv s := by
    ext x
    let m : HFMultiset := ⟨⟨(s.map (fun y : HFMultiset ↦ Nat.nth Nat.Prime y.rank)).prod,
      Multiset.prod_pos fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨y, _, rfl⟩; exact (nth_prime_prime y.rank).pos⟩⟩
    change (Multiset.ofList ((m.code : ℕ).primeFactorsList.map
      fun p ↦ HFMultiset.unrank (Nat.count Nat.Prime p))).count x = s.count x
    rw [hfMultiset_count_map_eq, HFMultiset.count, Nat.padicValNat_def,
      ← Nat.factorization_def _ (nth_prime_prime x.rank)]
    change (s.map (fun y : HFMultiset ↦ Nat.nth Nat.Prime y.rank)).prod.factorization
      (Nat.nth Nat.Prime x.rank) = s.count x
    clear m; induction s using Multiset.induction_on with
    | empty => simp
    | @cons y t ih =>
      have ht0 : (t.map (fun z : HFMultiset ↦ Nat.nth Nat.Prime z.rank)).prod ≠ 0 :=
        (Multiset.prod_pos fun p hp ↦ by
          rcases Multiset.mem_map.mp hp with ⟨z, _, rfl⟩; exact (nth_prime_prime z.rank).pos).ne'
      have hpy := nth_prime_prime y.rank
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.factorization_mul hpy.ne_zero ht0,
        Finsupp.add_apply, ih, hpy.factorization, Finsupp.single_apply, Multiset.count_cons]
      by_cases hyx : y = x
      · subst hyx; simp [add_comm]
      · have hne : Nat.nth Nat.Prime y.rank ≠ Nat.nth Nat.Prime x.rank := fun h ↦
          hyx (HFMultiset.rank.injective (Nat.nth_injective Nat.infinite_setOfPred_prime h))
        simp [hne, Ne.symm hyx]

/-- Forward multiplicity transport for `hfMultisetEquivMultiset`. -/
@[simp]
theorem count_hfMultisetEquivMultiset (x m : HFMultiset) :
    (hfMultisetEquivMultiset m).count x = HFMultiset.count x m :=
  hfMultiset_count_map_eq m x

/-- `hfMultisetEquivMultiset` sends `HFMultiset.empty` to `0`. -/
@[simp]
theorem hfMultisetEquivMultiset_empty : hfMultisetEquivMultiset HFMultiset.empty = 0 :=
  Multiset.ext.mpr fun x ↦ by simp

/-- `hfMultisetEquivMultiset` sends `HFMultiset.singleton x` to `{x}`. -/
@[simp]
theorem hfMultisetEquivMultiset_singleton (x : HFMultiset) :
    hfMultisetEquivMultiset (HFMultiset.singleton x) = {x} :=
  Multiset.ext.mpr fun y ↦ by simp [Multiset.count_singleton]

/-- `hfMultisetEquivMultiset` transports `HFMultiset.add` to multiset addition. -/
@[simp]
theorem hfMultisetEquivMultiset_add (m₁ m₂ : HFMultiset) :
    hfMultisetEquivMultiset (m₁.add m₂) =
      hfMultisetEquivMultiset m₁ + hfMultisetEquivMultiset m₂ :=
  Multiset.ext.mpr fun x ↦ by simp

/-- Multiplicity characterization for `hfMultisetEquivMultiset.symm`. -/
theorem HFMultiset.count_ofMultiset (x : HFMultiset) (s : Multiset HFMultiset) :
    HFMultiset.count x (hfMultisetEquivMultiset.symm s) = s.count x :=
  (hfMultiset_count_map_eq (hfMultisetEquivMultiset.symm s) x).symm.trans
    (congrArg (Multiset.count x) (hfMultisetEquivMultiset.apply_symm_apply s))

/-- Extensionality of `HFMultiset` via element multiplicities. -/
@[ext]
theorem HFMultiset.ext {m₁ m₂ : HFMultiset}
    (h : ∀ x : HFMultiset, HFMultiset.count x m₁ = HFMultiset.count x m₂) : m₁ = m₂ :=
  hfMultisetEquivMultiset.injective <| Multiset.ext.mpr fun x ↦ by
    rw [count_hfMultisetEquivMultiset, count_hfMultisetEquivMultiset, h x]

private lemma add_two_le_nth_prime : ∀ k : ℕ, k + 2 ≤ Nat.nth Nat.Prime k
  | 0 => by simp
  | k + 1 =>
    have hk := add_two_le_nth_prime k
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    by omega

/-- Strict rank descent: every member `x ∈ m` has strictly smaller rank `x.rank < m.rank`. -/
theorem HFMultiset.rank_lt_of_mem {x m : HFMultiset} (hx : x ∈ m) : x.rank < m.rank := by
  change 0 < padicValNat (Nat.nth Nat.Prime x.rank) (m.code : ℕ) at hx
  have hdvd : Nat.nth Nat.Prime x.rank ∣ (m.code : ℕ) := by
    simpa [pow_one] using (Nat.pow_dvd_iff_le_multiplicity (nth_prime_prime x.rank).ne_one
      m.code.ne_zero (k := 1)).mpr (by rw [← Nat.padicValNat_def]; exact hx)
  have hle := Nat.le_of_dvd m.code.pos hdvd
  have h2 := add_two_le_nth_prime x.rank; have := m.code.pos
  change x.rank < (m.code : ℕ) - 1; omega

/-- Well-foundedness of membership on `HFMultiset`. -/
theorem HFMultiset.mem_wf : WellFounded (fun a b : HFMultiset ↦ a ∈ b) :=
  Subrelation.wf (fun h ↦ HFMultiset.rank_lt_of_mem h) (measure HFMultiset.rank).wf

/-- Logarithmic cardinality bound: `m.card ≤ Nat.log 2 (m.rank + 1)`. -/
theorem HFMultiset.card_le_log_rank_add_one (m : HFMultiset) :
    m.card ≤ Nat.log 2 (m.rank + 1) := by
  rw [HFMultiset.rank_add_one]; refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
  have hpow : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons p ps ih =>
      intro h; simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (List.mem_cons_self ..))
        (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))
  exact (hpow _ fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq
    (Nat.prod_primeFactorsList m.code.ne_zero)

/-! ### Primitive Recursiveness of `HFMultiset` Operations and Witnesses -/

private lemma primrec_padicValNat_nth_prime :
    Primrec₂ (fun k n : ℕ ↦ padicValNat (Nat.nth Nat.Prime k) (n + 1)) := by
  have hR : PrimrecRel (fun (q : ℕ × ℕ) (k : ℕ) ↦ ¬ q.1 ^ (k + 1) ∣ q.2) :=
    (Primrec.nat_dvd.comp
      (Primrec.nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)).not
  refine ((Primrec.nat_boundedMin Primrec.snd hR).comp
    (Primrec.pair (Primrec.nat_nth_prime.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd))).of_eq fun ⟨k, n⟩ ↦ ?_
  set p := Nat.nth Nat.Prime k; set N := n + 1; set m := padicValNat p N
  have hp : 1 < p := (nth_prime_prime k).one_lt
  have hm_lt : m < N := by
    rw [show m = multiplicity p N from Nat.padicValNat_def]
    exact Nat.multiplicity_lt_self (Nat.succ_ne_zero n)
  have hm_prop : ¬ p ^ (m + 1) ∣ N := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne' (Nat.succ_ne_zero n)]
    change ¬ m + 1 ≤ multiplicity p N
    rw [← Nat.padicValNat_def]
    exact Nat.not_succ_le_self m
  have hle := Nat.boundedMin_le_of_lt (b := fun q : ℕ × ℕ ↦ q.2)
    (R := fun q k ↦ ¬ q.1 ^ (k + 1) ∣ q.2) (a := (p, N)) hm_lt hm_prop
  have hge : m ≤ Nat.boundedMin (fun q : ℕ × ℕ ↦ q.2)
      (fun q k ↦ ¬ q.1 ^ (k + 1) ∣ q.2) (p, N) := by
    by_contra hlt
    have hlt' : Nat.boundedMin (fun q : ℕ × ℕ ↦ q.2)
        (fun q k ↦ ¬ q.1 ^ (k + 1) ∣ q.2) (p, N) + 1 ≤ m := by omega
    have hdvd : p ^ (Nat.boundedMin (fun q : ℕ × ℕ ↦ q.2)
        (fun q k ↦ ¬ q.1 ^ (k + 1) ∣ q.2) (p, N) + 1) ∣ N := by
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne' (Nat.succ_ne_zero n)]
      change _ ≤ multiplicity p N
      rw [← Nat.padicValNat_def]
      exact hlt'
    exact Nat.boundedMin_spec (b := fun q : ℕ × ℕ ↦ q.2)
      (R := fun q k ↦ ¬ q.1 ^ (k + 1) ∣ q.2) (a := (p, N)) ⟨m, hm_lt, hm_prop⟩ hdvd
  exact le_antisymm hle hge

/-- `HFMultiset.rank` is primitive recursive. -/
theorem HFMultiset.primrec_rank : Primrec HFMultiset.rank := Primrec.encode.of_eq fun _ ↦ rfl

/-- `HFMultiset.unrank` is primitive recursive. -/
theorem HFMultiset.primrec_unrank : Primrec HFMultiset.unrank :=
  (Primrec.ofNat HFMultiset).of_eq fun _ ↦ rfl

/-- `HFMultiset.add` is primitive recursive. -/
theorem HFMultiset.primrec_add : Primrec₂ HFMultiset.add :=
  (HFMultiset.primrec_unrank.comp (Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.succ.comp (HFMultiset.primrec_rank.comp Primrec.fst))
      (Primrec.succ.comp (HFMultiset.primrec_rank.comp Primrec.snd)))
    (Primrec.const 1))).of_eq fun ⟨m₁, m₂⟩ ↦ by
      change HFMultiset.unrank ((m₁.rank + 1) * (m₂.rank + 1) - 1) = m₁.add m₂
      rw [HFMultiset.rank_add_one, HFMultiset.rank_add_one]
      exact HFMultiset.unrank_rank (m₁.add m₂)

/-- `HFMultiset.singleton` is primitive recursive. -/
theorem HFMultiset.primrec_singleton : Primrec HFMultiset.singleton :=
  (HFMultiset.primrec_unrank.comp (Primrec.nat_sub.comp
    (Primrec.nat_nth_prime.comp HFMultiset.primrec_rank) (Primrec.const 1))).of_eq fun x ↦
      HFMultiset.unrank_rank (HFMultiset.singleton x)

/-- `HFMultiset.count` is primitive recursive. -/
theorem HFMultiset.primrec_count : Primrec₂ HFMultiset.count :=
  (primrec_padicValNat_nth_prime.comp (HFMultiset.primrec_rank.comp Primrec.fst)
    (HFMultiset.primrec_rank.comp Primrec.snd)).of_eq fun ⟨x, m⟩ ↦ by
      simp [HFMultiset.count, HFMultiset.rank_add_one]

/-- Membership on `HFMultiset` is a primitive recursive relation. -/
theorem HFMultiset.primrecRel_mem : PrimrecRel HFMultiset.mem :=
  (Primrec.nat_lt.comp (Primrec.const 0) HFMultiset.primrec_count).of_eq fun _ ↦ by
    simp [HFMultiset.mem]

/-- `HFMultiset.card` is primitive recursive. -/
theorem HFMultiset.primrec_card : Primrec HFMultiset.card := by
  have hg : Primrec₂ (fun (m : HFMultiset) (k : ℕ) ↦
      padicValNat (Nat.nth Nat.Prime k) (m.rank + 1)) :=
    primrec_padicValNat_nth_prime.comp Primrec.snd (HFMultiset.primrec_rank.comp Primrec.fst)
  refine (Primrec.finset_sum_range (Primrec.succ.comp HFMultiset.primrec_rank) hg).of_eq fun m ↦ ?_
  rw [Nat.succ_eq_add_one, HFMultiset.rank_add_one, HFMultiset.card]
  have hsub : (m.code : ℕ).primeFactorsList.toFinset.image (Nat.count Nat.Prime) ⊆
      Finset.range (m.code : ℕ) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hlp := List.mem_toFinset.mp hp; have hpr := Nat.prime_of_mem_primeFactorsList hlp
    have hle := Nat.le_of_dvd m.code.pos (Nat.dvd_of_mem_primeFactorsList hlp)
    have h2 := add_two_le_nth_prime (Nat.count Nat.Prime p); rw [Nat.nth_count hpr] at h2
    exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ k ∈ Finset.range (m.code : ℕ),
      k ∉ (m.code : ℕ).primeFactorsList.toFinset.image (Nat.count Nat.Prime) →
      padicValNat (Nat.nth Nat.Prime k) (m.code : ℕ) = 0 := fun k _ hnot ↦ by
    by_contra hne; have hp := nth_prime_prime k
    have hdvd : Nat.nth Nat.Prime k ∣ (m.code : ℕ) := by
      simpa [pow_one] using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one m.code.ne_zero (k := 1)).mpr
        (by rw [← Nat.padicValNat_def]; exact Nat.pos_of_ne_zero hne)
    exact hnot (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr
      ((Nat.mem_primeFactorsList m.code.ne_zero).mpr ⟨hp, hdvd⟩),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k⟩)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun p hp q hq h ↦ by
    rw [← Nat.nth_count (Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)),
      ← Nat.nth_count (Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hq)), h]]
  have hterm : ∑ p ∈ (m.code : ℕ).primeFactorsList.toFinset,
      padicValNat (Nat.nth Nat.Prime (Nat.count Nat.Prime p)) (m.code : ℕ) =
      ∑ p ∈ (m.code : ℕ).primeFactorsList.toFinset, (m.code : ℕ).primeFactorsList.count p :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)
      rw [Nat.nth_count hpr, Nat.primeFactorsList_count_eq, Nat.factorization_def _ hpr,
        Nat.padicValNat_def]
  rw [hterm]
  simpa using Finset.sum_filter_count_eq_countP (fun _ : ℕ ↦ True) (m.code : ℕ).primeFactorsList

/-- Concrete witness for `HFMultiset`: ranks, multiplicities, rank descent, and log-card bound. -/
private theorem hfMultiset_witness :
    let e := HFMultiset.empty
    let s := HFMultiset.singleton e
    let d := s.add s
    let t := HFMultiset.singleton s
    e.rank = 0 ∧ s.rank = 1 ∧ d.rank = 3 ∧ t.rank = 2 ∧
      e ∈ s ∧ e.rank < s.rank ∧ HFMultiset.count e d = 2 ∧
      HFMultiset.count s t = 1 ∧ HFMultiset.count e t = 0 ∧
      d.card = 2 ∧ d.card ≤ Nat.log 2 (d.rank + 1) := by
  have hs : (HFMultiset.singleton HFMultiset.empty).rank = 1 := by
    simp [Nat.nth_prime_zero_eq_two]
  have hd : ((HFMultiset.singleton HFMultiset.empty).add
      (HFMultiset.singleton HFMultiset.empty)).rank = 3 := by simp [hs]
  have ht : (HFMultiset.singleton (HFMultiset.singleton HFMultiset.empty)).rank = 2 := by
    simp [hs, Nat.nth_prime_one_eq_three]
  have hne : HFMultiset.empty ≠ HFMultiset.singleton HFMultiset.empty := fun h ↦ by
    have := congrArg HFMultiset.rank h; rw [HFMultiset.rank_empty, hs] at this; omega
  exact ⟨rfl, hs, hd, ht, by simp, HFMultiset.rank_lt_of_mem (by simp), by simp, by simp,
    by simp [hne], by simp, HFMultiset.card_le_log_rank_add_one _⟩

end

end PaperLib.Logic.SubstructuralHuffmanCode
