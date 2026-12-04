module

public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pi

/-!
# Rewriting Complexity, Derivational Depth, Word Distance, and Dehn Functions

Complexity-theoretic infrastructure for string rewriting systems and finitely presented monoids on
canonical `FreeMonoid`, `PresentedMonoid`, `ENat`, and `Asymptotics.IsTheta` carriers inside
`namespace PaperLib.FreeMonoid`:

1. **Symmetrized rewriting and length-preserving systems (`symmRel`, `IsLengthPreserving`)**:
   symmetzed rule relations bridging `RewritesTo (symmRel R)` directly to `ThueEquiv R`,
   word-length invariance under length-preserving systems, and finiteness of fixed-length words
   and `ThueEquiv`-classes over finite alphabets.
2. **Explicit rewrite chains (`RewriteChain`)**:
   inductive step sequences carrying exact length and visited-word lists, concatenation,
   reversal under `symmRel R`, two-sided context and functorial pushforward maps, cycle-erasing
   shortcutting producing `Nodup` chains, and cardinality bounds in finite reachable sets.
3. **Derivational complexity, word distance, and Dehn functions (`derivDepth`,
   `derivComplexity`, `simpleRewriteDepth`, `rewriteDist`, `wordMaxDist`, `maxRewriteDist`,
   `dehnFunction`)**:
   canonical `ℕ∞`-valued derivational depth and complexity (`δ` and `Δ`), cycle-free depth (`γ`),
   word metric `rewriteDist`, fixed-length maximum distance (`Γ`), and Dehn function `D`
   with the length-preserving identity `dehnFunction R n = (Finset.range (n / 2 + 1)).sup
   (maxRewriteDist R)`.
4. **Dehn asymptotic dominance and equivalence (`DehnLe`, `DehnEquiv`, `DehnLt`)**:
   quasi-order `≼`, equivalence `~`, and strict dominance `≺` on functions `ℕ → ℝ`, bridged to
   `Asymptotics.IsTheta` (including `f ~ n log₂ n ↔ f =Θ[atTop] (n log₂ n)` for non-decreasing
   nonnegative `f`, the `Dehn`–`maxRewriteDist` transfer theorem, and `n ≺ n log₂ n ≺ n²`).

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.FreeMonoid.symmRel`, `PaperLib.FreeMonoid.IsLengthPreserving`,
  `PaperLib.FreeMonoid.IsLengthPreserving.finite_thueEquiv`.
* `PaperLib.FreeMonoid.RewriteChain`, `PaperLib.FreeMonoid.RewriteChain.length`,
  `PaperLib.FreeMonoid.RewriteChain.words`, `PaperLib.FreeMonoid.RewriteChain.Nodup`,
  `PaperLib.FreeMonoid.RewriteChain.exists_nodup_le`.
* `PaperLib.FreeMonoid.derivDepth`, `PaperLib.FreeMonoid.derivComplexity`,
  `PaperLib.FreeMonoid.simpleRewriteDepth`, `PaperLib.FreeMonoid.rewriteDist`,
  `PaperLib.FreeMonoid.wordMaxDist`, `PaperLib.FreeMonoid.maxRewriteDist`,
* `PaperLib.FreeMonoid.dehnFunction`,
  `PaperLib.FreeMonoid.IsLengthPreserving.dehnFunction_eq_sup_maxRewriteDist`.
* `PaperLib.FreeMonoid.DehnLe`, `PaperLib.FreeMonoid.DehnEquiv`, `PaperLib.FreeMonoid.DehnLt`,
  `PaperLib.FreeMonoid.dehnEquiv_nLog2_iff_isTheta`,
  `PaperLib.FreeMonoid.isTheta_nLog2_of_dehnFunction_maxRewriteDist`,
  `PaperLib.FreeMonoid.dehnLt_id_nLog2`, `PaperLib.FreeMonoid.dehnLt_nLog2_sq`.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-77920-0.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 89, Springer-Verlag, Berlin, 1977, ISBN 3-540-07642-5.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer-Verlag, Berlin, 1999,
  doi:10.1007/978-3-662-12494-9.
* C. C. Squier, *Word problems and a homological finiteness condition for monoids*, J. Pure Appl.
  Algebra 49 (1987), 201–217, doi:10.1016/0022-4049(87)90129-0.
* A. Geser, D. Hofbauer, and J. Waldmann, *Match-Bounded String Rewriting Systems*, Applicable
  Algebra in Engineering, Communication and Computing (2004), doi:10.1007/s00200-004-0162-8.
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

universe u v

section SymmetrizedAndLengthPreserving
variable {α : Type u}

/-- Symmetrized rewriting rule relation `R ∪ R⁻¹` on `FreeMonoid α`. -/
@[expose] def symmRel (R : FreeMonoid α → FreeMonoid α → Prop) (l r : FreeMonoid α) : Prop :=
  R l r ∨ R r l

/-- Definitional unfolding of `PaperLib.FreeMonoid.symmRel`. -/
theorem symmRel_def (R : FreeMonoid α → FreeMonoid α → Prop) (l r : FreeMonoid α) :
    symmRel R l r = (R l r ∨ R r l) := rfl

/-- Membership characterization of `PaperLib.FreeMonoid.symmRel`. -/
@[simp, grind =] theorem symmRel_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {l r : FreeMonoid α} : symmRel R l r ↔ R l r ∨ R r l := Iff.rfl

/-- Symmetry of `PaperLib.FreeMonoid.symmRel`. -/
theorem symmRel_symm {R : FreeMonoid α → FreeMonoid α → Prop} {l r : FreeMonoid α}
    (h : symmRel R l r) : symmRel R r l := h.symm

/-- Single-step rewriting under `symmRel R` equals `RewriteStep R u v ∨ RewriteStep R v u`. -/
theorem rewriteStep_symmRel_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} :
    RewriteStep (symmRel R) u v ↔ RewriteStep R u v ∨ RewriteStep R v u := by
  constructor
  · rintro ⟨p, q, l, r, hlr | hrl, rfl, rfl⟩
    · exact Or.inl ⟨p, q, l, r, hlr, rfl, rfl⟩
    · exact Or.inr ⟨p, q, r, l, hrl, rfl, rfl⟩
  · rintro (⟨p, q, l, r, hlr, rfl, rfl⟩ | ⟨p, q, l, r, hlr, rfl, rfl⟩)
    · exact ⟨p, q, l, r, Or.inl hlr, rfl, rfl⟩
    · exact ⟨p, q, r, l, Or.inr hlr, rfl, rfl⟩

/-- Symmetry of single-step rewriting under `symmRel R`. -/
theorem RewriteStep.symmRel_symm {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (h : RewriteStep (symmRel R) u v) : RewriteStep (symmRel R) v u :=
  rewriteStep_symmRel_iff.mpr (rewriteStep_symmRel_iff.mp h).symm

/-- Multi-step derivation under `symmRel R` is symmetric. -/
theorem RewritesTo.symmRel_symm {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (h : RewritesTo (symmRel R) u v) : RewritesTo (symmRel R) v u := by
  induction h with
  | refl => exact RewritesTo.refl _
  | tail _ hs ih => exact RewritesTo.head hs.symmRel_symm ih

/-- Multi-step derivation under `symmRel R` coincides with Thue equivalence `ThueEquiv R`. -/
theorem rewritesTo_symmRel_iff_thueEquiv {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} : RewritesTo (symmRel R) u v ↔ ThueEquiv R u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ThueEquiv.refl u
    | tail _ hs ih =>
      rcases rewriteStep_symmRel_iff.mp hs with hfwd | hbwd
      · exact ih.trans (ThueEquiv.of_rewriteStep hfwd)
      · exact ih.trans (ThueEquiv.of_rewriteStep hbwd).symm
  · intro h
    induction h with
    | rel x y hxy => exact RewritesTo.single (rewriteStep_symmRel_iff.mpr (Or.inl hxy))
    | refl x => exact RewritesTo.refl x
    | symm _ _ _ ih => exact ih.symmRel_symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A string rewriting system `R` is length-preserving if every rule preserves word length. -/
@[expose] def IsLengthPreserving (R : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  ∀ ⦃l r : FreeMonoid α⦄, R l r → l.toList.length = r.toList.length

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsLengthPreserving`. -/
theorem isLengthPreserving_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    IsLengthPreserving R = ∀ ⦃l r : FreeMonoid α⦄, R l r → l.toList.length = r.toList.length := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsLengthPreserving`. -/
@[grind =] theorem isLengthPreserving_iff {R : FreeMonoid α → FreeMonoid α → Prop} :
    IsLengthPreserving R ↔ ∀ ⦃l r : FreeMonoid α⦄, R l r → l.toList.length = r.toList.length :=
  Iff.rfl

/-- Symmetrizing a length-preserving system yields a length-preserving system. -/
theorem IsLengthPreserving.symmRel {R : FreeMonoid α → FreeMonoid α → Prop}
    (hpres : IsLengthPreserving R) : IsLengthPreserving (symmRel R) := by
  rintro l r (hlr | hrl)
  · exact hpres hlr
  · exact (hpres hrl).symm

/-- Every single-step rewrite in a length-preserving system preserves word length. -/
theorem IsLengthPreserving.length_eq_of_rewriteStep {R : FreeMonoid α → FreeMonoid α → Prop}
    (hpres : IsLengthPreserving R) {u v : FreeMonoid α} (h : RewriteStep R u v) :
    u.toList.length = v.toList.length := by
  rcases h with ⟨p, q, l, r, hlr, rfl, rfl⟩
  simp only [toList_mul, List.length_append, hpres hlr]

/-- Every multi-step derivation in a length-preserving system preserves word length. -/
theorem IsLengthPreserving.length_eq_of_rewritesTo {R : FreeMonoid α → FreeMonoid α → Prop}
    (hpres : IsLengthPreserving R) {u v : FreeMonoid α} (h : RewritesTo R u v) :
    u.toList.length = v.toList.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (hpres.length_eq_of_rewriteStep hs)

/-- Every Thue equivalence in a length-preserving system preserves word length. -/
theorem IsLengthPreserving.length_eq_of_thueEquiv {R : FreeMonoid α → FreeMonoid α → Prop}
    (hpres : IsLengthPreserving R) {u v : FreeMonoid α} (h : ThueEquiv R u v) :
    u.toList.length = v.toList.length :=
  hpres.symmRel.length_eq_of_rewritesTo (rewritesTo_symmRel_iff_thueEquiv.mpr h)

/-- Over a finite alphabet, the set of words of a given length `n` is finite. -/
theorem finite_toList_length_eq [Finite α] (n : ℕ) :
    {w : FreeMonoid α | w.toList.length = n}.Finite := by
  let f : {w : FreeMonoid α // w.toList.length = n} → Fin n → α :=
    fun w i ↦ w.1.toList[i.1]'(by have := w.2; omega)
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    ext1
    apply FreeMonoid.ext
    apply List.ext_getElem (w₁.2.trans w₂.2.symm)
    intro i hi₁ _
    exact congr_fun h ⟨i, w₁.2 ▸ hi₁⟩
  have hfin : Finite {w : FreeMonoid α // w.toList.length = n} := Finite.of_injective f hf
  exact Set.finite_coe_iff.mp hfin

/-- Over a finite alphabet, the set of words of length at most `n` is finite. -/
theorem finite_toList_length_le [Finite α] (n : ℕ) :
    {w : FreeMonoid α | w.toList.length ≤ n}.Finite := by
  have hsub : {w : FreeMonoid α | w.toList.length ≤ n} =
      ⋃ k ∈ Set.Iic n, {w : FreeMonoid α | w.toList.length = k} := by
    ext w
    simp
  rw [hsub]
  exact (Set.finite_Iic n).biUnion fun k _ ↦ finite_toList_length_eq k

/-- In a length-preserving system over a finite alphabet, each `ThueEquiv`-class is finite. -/
theorem IsLengthPreserving.finite_thueEquiv [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R)
    (u : FreeMonoid α) : {v : FreeMonoid α | ThueEquiv R u v}.Finite :=
  (finite_toList_length_eq u.toList.length).subset fun _ hv ↦
    (hpres.length_eq_of_thueEquiv hv).symm

/-- In a length-preserving system over a finite alphabet, the forward reachable set is finite. -/
theorem IsLengthPreserving.finite_rewritesTo [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R)
    (u : FreeMonoid α) : {v : FreeMonoid α | RewritesTo R u v}.Finite :=
  (finite_toList_length_eq u.toList.length).subset fun _ hv ↦
    (hpres.length_eq_of_rewritesTo hv).symm

end SymmetrizedAndLengthPreserving

section RewriteChains
variable {α : Type u} {β : Type v} {R : FreeMonoid α → FreeMonoid α → Prop}

/-- Explicit sequence of single-step rewrites `u →_R^* v` on `FreeMonoid α`. -/
inductive RewriteChain (R : FreeMonoid α → FreeMonoid α → Prop) :
    FreeMonoid α → FreeMonoid α → Type u
  | nil (u : FreeMonoid α) : RewriteChain R u u
  | cons {u v w : FreeMonoid α} (h : RewriteStep R u v) (c : RewriteChain R v w) :
      RewriteChain R u w

namespace RewriteChain

/-- Number of rewriting steps in a `PaperLib.FreeMonoid.RewriteChain`. -/
@[expose] def length : ∀ {u v : FreeMonoid α}, RewriteChain R u v → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ c => c.length + 1

/-- Length of an empty rewrite chain is `0`. -/
@[simp] theorem length_nil (u : FreeMonoid α) : (nil (R := R) u).length = 0 := rfl

/-- Length of a cons rewrite chain is `c.length + 1`. -/
@[simp] theorem length_cons {u v w : FreeMonoid α} (h : RewriteStep R u v)
    (c : RewriteChain R v w) : (cons h c).length = c.length + 1 := rfl

/-- List of words visited by a `PaperLib.FreeMonoid.RewriteChain`, including both endpoints. -/
@[expose] def words : ∀ {u v : FreeMonoid α}, RewriteChain R u v → List (FreeMonoid α)
  | u, _, nil _ => [u]
  | u, _, cons _ c => u :: c.words

/-- Visited words of an empty chain `nil u` is `[u]`. -/
@[simp] theorem words_nil (u : FreeMonoid α) : (nil (R := R) u).words = [u] := rfl

/-- Visited words of `cons h c` prepends `u` to `c.words`. -/
@[simp] theorem words_cons {u v w : FreeMonoid α} (h : RewriteStep R u v)
    (c : RewriteChain R v w) : (cons h c).words = u :: c.words := rfl

/-- A chain has `c.words.length = c.length + 1`. -/
@[simp] theorem length_words : ∀ {u v : FreeMonoid α} (c : RewriteChain R u v),
    c.words.length = c.length + 1
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [length_words c]

/-- The start word `u` belongs to `c.words`. -/
theorem mem_words_start : ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), u ∈ c.words
  | _, _, nil _ => by simp
  | _, _, cons _ _ => by simp

/-- The target word `v` belongs to `c.words`. -/
theorem mem_words_end : ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), v ∈ c.words
  | _, _, nil _ => by simp
  | _, _, cons _ c => by simp [mem_words_end c]

/-- Predicate that a rewrite chain visits no word more than once. -/
@[expose] def Nodup {u v : FreeMonoid α} (c : RewriteChain R u v) : Prop := c.words.Nodup

/-- Definitional unfolding of `PaperLib.FreeMonoid.RewriteChain.Nodup`. -/
theorem nodup_def {u v : FreeMonoid α} (c : RewriteChain R u v) :
    c.Nodup = c.words.Nodup := rfl

/-- Characterization of `PaperLib.FreeMonoid.RewriteChain.Nodup`. -/
@[simp, grind =] theorem nodup_iff {u v : FreeMonoid α} {c : RewriteChain R u v} :
    c.Nodup ↔ c.words.Nodup := Iff.rfl

/-- Underlying `RewritesTo R u v` derivation witnessed by a `RewriteChain R u v`. -/
theorem rewritesTo : ∀ {u v : FreeMonoid α}, RewriteChain R u v → RewritesTo R u v
  | u, _, nil _ => RewritesTo.refl u
  | _, _, cons h c => RewritesTo.head h c.rewritesTo

/-- Every word visited by `c : RewriteChain R u v` is reachable from `u`. -/
theorem rewritesTo_of_mem_words : ∀ {u v x : FreeMonoid α} (c : RewriteChain R u v),
    x ∈ c.words → RewritesTo R u x
  | u, _, x, nil _, hx => by
    simp only [words_nil, List.mem_singleton] at hx
    cases hx
    exact RewritesTo.refl u
  | u, _, x, cons h c, hx => by
    simp only [words_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact RewritesTo.refl _
    · exact RewritesTo.head h (c.rewritesTo_of_mem_words hx)

/-- Concatenation of two rewrite chains. -/
@[expose] def append : ∀ {u v w : FreeMonoid α},
    RewriteChain R u v → RewriteChain R v w → RewriteChain R u w
  | _, _, _, nil _, c₂ => c₂
  | _, _, _, cons h c₁, c₂ => cons h (c₁.append c₂)

/-- Length of a concatenated rewrite chain equals the sum of the lengths. -/
@[simp] theorem length_append : ∀ {u v w : FreeMonoid α}
    (c₁ : RewriteChain R u v) (c₂ : RewriteChain R v w),
    (c₁.append c₂).length = c₁.length + c₂.length
  | _, _, _, nil _, c₂ => by simp [append]
  | _, _, _, cons h c₁, c₂ => by simp [append, length_append c₁ c₂, Nat.add_right_comm]

/-- Visited words of a concatenated chain `c₁.append c₂`. -/
@[simp] theorem words_append : ∀ {u v w : FreeMonoid α}
    (c₁ : RewriteChain R u v) (c₂ : RewriteChain R v w),
    (c₁.append c₂).words = c₁.words.dropLast ++ c₂.words
  | _, _, _, nil _, c₂ => by simp [append]
  | u, _, _, cons h c₁, c₂ => by
    simp only [append, words_cons]
    have hne : c₁.words ≠ [] := by
      intro he
      have := c₁.length_words
      simp [he] at this
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, words_append c₁ c₂]

/-- Appending a single step to the right end of a chain. -/
@[expose] def snoc {u v w : FreeMonoid α} (c : RewriteChain R u v) (h : RewriteStep R v w) :
    RewriteChain R u w :=
  c.append (cons h (nil w))

/-- Length of `c.snoc h` equals `c.length + 1`. -/
@[simp] theorem length_snoc {u v w : FreeMonoid α} (c : RewriteChain R u v)
    (h : RewriteStep R v w) : (c.snoc h).length = c.length + 1 := by
  simp [snoc]

/-- Visited words of `c.snoc h` appends `[w]` to `c.words`. -/
@[simp] theorem words_snoc : ∀ {u v w : FreeMonoid α} (c : RewriteChain R u v)
    (h : RewriteStep R v w), (c.snoc h).words = c.words ++ [w]
  | _, _, _, nil _, _ => rfl
  | u, _, _, cons h' c, h => by
    change ((cons h' c).append (cons h (nil _))).words = (u :: c.words) ++ [_]
    change u :: (c.snoc h).words = u :: (c.words ++ [_])
    rw [words_snoc c h]

end RewriteChain

/-- Every `RewritesTo R u v` derivation admits a `RewriteChain R u v`. -/
theorem RewritesTo.nonempty_rewriteChain {u v : FreeMonoid α}
    (h : RewritesTo R u v) : Nonempty (RewriteChain R u v) := by
  induction h with
  | refl => exact ⟨RewriteChain.nil u⟩
  | tail _ hs ih =>
    rcases ih with ⟨c⟩
    exact ⟨c.snoc hs⟩

namespace RewriteChain

/-- Monotonicity of `RewriteChain` under inclusion of rule relations. -/
@[expose] def mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop} (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) :
    ∀ {u v : FreeMonoid α}, RewriteChain R₁ u v → RewriteChain R₂ u v
  | u, _, nil _ => nil u
  | _, _, cons h c => cons (h.mono hR) (c.mono hR)

/-- Length is preserved by `RewriteChain.mono`. -/
@[simp] theorem length_mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R₁ u v), (c.mono hR).length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mono, length_mono hR c]

/-- Visited words are preserved by `RewriteChain.mono`. -/
@[simp] theorem words_mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R₁ u v), (c.mono hR).words = c.words
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mono, words_mono hR c]

/-- Cycle-freeness is preserved by `RewriteChain.mono`. -/
theorem nodup_mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {u v : FreeMonoid α} (c : RewriteChain R₁ u v) :
    (c.mono hR).Nodup ↔ c.Nodup := by
  simp [nodup_iff]

/-- Two-sided context compatibility of `RewriteChain`. -/
@[expose] def mulContext (p q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α}, RewriteChain R u v → RewriteChain R (p * u * q) (p * v * q)
  | u, _, nil _ => nil (p * u * q)
  | _, _, cons h c => cons (h.mul_context p q) (c.mulContext p q)

/-- Length is preserved by `RewriteChain.mulContext`. -/
@[simp] theorem length_mulContext (p q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), (c.mulContext p q).length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulContext, length_mulContext p q c]

/-- Visited words of `c.mulContext p q` are mapped by `(p * · * q)`. -/
@[simp] theorem words_mulContext (p q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v),
      (c.mulContext p q).words = c.words.map (fun x ↦ p * x * q)
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulContext, words_mulContext p q c]

/-- Cycle-freeness is preserved by `RewriteChain.mulContext`. -/
theorem nodup_mulContext (p q : FreeMonoid α) {u v : FreeMonoid α}
    (c : RewriteChain R u v) : (c.mulContext p q).Nodup ↔ c.Nodup := by
  have hinj : Function.Injective (fun x : FreeMonoid α ↦ p * x * q) :=
    fun _ _ h ↦ mul_left_cancel (mul_right_cancel h)
  simp [nodup_iff, List.nodup_map_iff hinj]

/-- Left multiplication compatibility of `RewriteChain`. -/
@[expose] def mulLeft (p : FreeMonoid α) :
    ∀ {u v : FreeMonoid α}, RewriteChain R u v → RewriteChain R (p * u) (p * v)
  | u, _, nil _ => nil (p * u)
  | _, _, cons h c => cons (h.mul_left p) (c.mulLeft p)

/-- Length is preserved by `RewriteChain.mulLeft`. -/
@[simp] theorem length_mulLeft (p : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), (c.mulLeft p).length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulLeft, length_mulLeft p c]

/-- Visited words of `c.mulLeft p` are mapped by `(p * ·)`. -/
@[simp] theorem words_mulLeft (p : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v),
      (c.mulLeft p).words = c.words.map (fun x ↦ p * x)
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulLeft, words_mulLeft p c]

/-- Cycle-freeness is preserved by `RewriteChain.mulLeft`. -/
theorem nodup_mulLeft (p : FreeMonoid α) {u v : FreeMonoid α}
    (c : RewriteChain R u v) : (c.mulLeft p).Nodup ↔ c.Nodup := by
  have hinj : Function.Injective (fun x : FreeMonoid α ↦ p * x) := fun _ _ h ↦ mul_left_cancel h
  simp [nodup_iff, List.nodup_map_iff hinj]

/-- Right multiplication compatibility of `RewriteChain`. -/
@[expose] def mulRight (q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α}, RewriteChain R u v → RewriteChain R (u * q) (v * q)
  | u, _, nil _ => nil (u * q)
  | _, _, cons h c => cons (h.mul_right q) (c.mulRight q)

/-- Length is preserved by `RewriteChain.mulRight`. -/
@[simp] theorem length_mulRight (q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), (c.mulRight q).length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulRight, length_mulRight q c]

/-- Visited words of `c.mulRight q` are mapped by `(· * q)`. -/
@[simp] theorem words_mulRight (q : FreeMonoid α) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v),
      (c.mulRight q).words = c.words.map (fun x ↦ x * q)
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [mulRight, words_mulRight q c]

/-- Cycle-freeness is preserved by `RewriteChain.mulRight`. -/
theorem nodup_mulRight (q : FreeMonoid α) {u v : FreeMonoid α}
    (c : RewriteChain R u v) : (c.mulRight q).Nodup ↔ c.Nodup := by
  have hinj : Function.Injective (fun x : FreeMonoid α ↦ x * q) := fun _ _ h ↦ mul_right_cancel h
  simp [nodup_iff, List.nodup_map_iff hinj]

/-- Functorial pushforward of a `RewriteChain` along a letter map `f : α → β`. -/
@[expose] def map (f : α → β) : ∀ {u v : FreeMonoid α}, RewriteChain R u v →
    RewriteChain (mapRel f R) (_root_.FreeMonoid.map f u) (_root_.FreeMonoid.map f v)
  | u, _, nil _ => nil (_root_.FreeMonoid.map f u)
  | _, _, cons h c => cons (h.map f) (c.map f)

/-- Length is preserved by `RewriteChain.map`. -/
@[simp] theorem length_map (f : α → β) :
    ∀ {u v : FreeMonoid α} (c : RewriteChain R u v), (c.map f).length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [map, length_map f c]

/-- Reversal of a rewrite chain in the symmetrized system `symmRel R`. -/
@[expose] def reverse : ∀ {u v : FreeMonoid α},
    RewriteChain (symmRel R) u v → RewriteChain (symmRel R) v u
  | u, _, nil _ => nil u
  | _, _, cons h c => c.reverse.snoc h.symmRel_symm

/-- Reversal preserves chain length. -/
@[simp] theorem length_reverse : ∀ {u v : FreeMonoid α} (c : RewriteChain (symmRel R) u v),
    c.reverse.length = c.length
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [reverse, length_reverse c]

/-- Visited words of `c.reverse` equal `c.words.reverse`. -/
@[simp] theorem words_reverse : ∀ {u v : FreeMonoid α} (c : RewriteChain (symmRel R) u v),
    c.reverse.words = c.words.reverse
  | _, _, nil _ => rfl
  | _, _, cons _ c => by simp [reverse, words_reverse c]

/-- Reversal preserves cycle-freeness (`Nodup`). -/
theorem nodup_reverse {u v : FreeMonoid α} (c : RewriteChain (symmRel R) u v) :
    c.reverse.Nodup ↔ c.Nodup := by
  simp [nodup_iff]

private noncomputable def suffixAt : ∀ {u v x : FreeMonoid α} (c : RewriteChain R u v),
    x ∈ c.words → {c' : RewriteChain R x v // c'.length ≤ c.length}
  | u, _, x, nil _, hx => by
    simp only [words_nil, List.mem_singleton] at hx
    cases hx
    exact ⟨nil u, le_rfl⟩
  | u, _, x, cons h c, hx => by
    classical
    by_cases hux : x = u
    · subst hux
      exact ⟨cons h c, le_rfl⟩
    · have hxc : x ∈ c.words := by
        simp only [words_cons, List.mem_cons] at hx
        exact hx.resolve_left hux
      rcases suffixAt c hxc with ⟨c', hle⟩
      exact ⟨c', Nat.le_succ_of_le hle⟩

private theorem nodup_suffixAt : ∀ {u v x : FreeMonoid α} (c : RewriteChain R u v)
    (hx : x ∈ c.words), c.Nodup → (suffixAt c hx).1.Nodup
  | u, _, x, nil _, hx, hnd => by
    simp only [words_nil, List.mem_singleton] at hx
    cases hx
    exact hnd
  | u, _, x, cons h c, hx, hnd => by
    classical
    dsimp only [suffixAt]
    split_ifs with hxu
    · subst hxu
      exact hnd
    · have hnd' : c.Nodup := (List.nodup_cons.mp hnd).2
      exact nodup_suffixAt c _ hnd'

/-- Every `RewriteChain R u v` can be shortcut to a cycle-free (`Nodup`) chain of at most the same
length, strictly shorter whenever `c` repeats a word. -/
theorem exists_nodup_le : ∀ {u v : FreeMonoid α} (c : RewriteChain R u v),
    ∃ c' : RewriteChain R u v, c'.Nodup ∧ c'.length ≤ c.length ∧ (¬ c.Nodup → c'.length < c.length)
  | u, _, nil _ => ⟨nil u, by simp [nodup_iff], le_rfl, fun h ↦ absurd (by simp [nodup_iff]) h⟩
  | u, _, cons h c => by
    classical
    by_cases hnd_top : (cons h c).Nodup
    · exact ⟨cons h c, hnd_top, le_rfl, fun hnot ↦ absurd hnd_top hnot⟩
    · by_cases hc_nd : c.Nodup
      · have hu_c : u ∈ c.words := by
          simp only [nodup_iff, words_cons, List.nodup_cons, not_and] at hnd_top
          by_contra hnu
          exact hnd_top hnu hc_nd
        let c₂ := (suffixAt c hu_c).1
        have hc₂_le : c₂.length ≤ c.length := (suffixAt c hu_c).2
        have hc₂_nd : c₂.Nodup := nodup_suffixAt c hu_c hc_nd
        exact ⟨c₂, hc₂_nd, Nat.le_succ_of_le hc₂_le, fun _ ↦ Nat.lt_succ_of_le hc₂_le⟩
      · rcases exists_nodup_le c with ⟨c₁, hc₁_nd, _, hc₁_lt⟩
        have hc₁_lt' := hc₁_lt hc_nd
        by_cases hu : u ∈ c₁.words
        · let c₂ := (suffixAt c₁ hu).1
          have hc₂_le : c₂.length ≤ c₁.length := (suffixAt c₁ hu).2
          have hc₂_nd : c₂.Nodup := nodup_suffixAt c₁ hu hc₁_nd
          refine ⟨c₂, hc₂_nd, ?_, fun _ ↦ ?_⟩ <;> simp only [length_cons] <;> omega
        · refine ⟨cons h c₁, ?_, Nat.le_of_lt (Nat.succ_lt_succ hc₁_lt'),
            fun _ ↦ Nat.succ_lt_succ hc₁_lt'⟩
          simp only [nodup_iff, words_cons, List.nodup_cons]
          exact ⟨hu, hc₁_nd⟩

/-- If every word visited by a cycle-free chain `c` lies in a finite set `S`, then
`c.length + 1 ≤ S.ncard`. -/
theorem length_add_one_le_ncard_of_nodup {u v : FreeMonoid α} {c : RewriteChain R u v}
    (hnd : c.Nodup) {S : Set (FreeMonoid α)} (hfin : S.Finite)
    (hsub : ∀ x ∈ c.words, x ∈ S) : c.length + 1 ≤ S.ncard := by
  classical
  have hlen : c.words.length = c.words.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  rw [← length_words c, hlen]
  have hsub' : c.words.toFinset ⊆ hfin.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact hsub x (List.mem_toFinset.mp hx)
  calc
    c.words.toFinset.card ≤ hfin.toFinset.card := Finset.card_le_card hsub'
    _ = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm

end RewriteChain

end RewriteChains

section DerivationalDepthAndDistance
variable {α : Type u}

/-- Derivational depth `δ_R(u) ∈ ℕ∞`: supremum of lengths of `R`-derivations starting at `u`. -/
@[expose] noncomputable def derivDepth (R : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ (v : FreeMonoid α) (c : RewriteChain R u v), n = c.length}

/-- Definitional unfolding of `PaperLib.FreeMonoid.derivDepth`. -/
theorem derivDepth_def (R : FreeMonoid α → FreeMonoid α → Prop) (u : FreeMonoid α) :
    derivDepth R u = sSup {n : ℕ∞ | ∃ (v : FreeMonoid α) (c : RewriteChain R u v), n = c.length} :=
  rfl

/-- Every `R`-derivation starting at `u` has length at most `derivDepth R u`. -/
theorem RewriteChain.length_le_derivDepth {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (c : RewriteChain R u v) : (c.length : ℕ∞) ≤ derivDepth R u :=
  le_sSup ⟨v, c, rfl⟩

/-- Upper bound criterion for `derivDepth R u`. -/
theorem derivDepth_le_iff {R : FreeMonoid α → FreeMonoid α → Prop} {u : FreeMonoid α} {N : ℕ∞} :
    derivDepth R u ≤ N ↔ ∀ (v : FreeMonoid α) (c : RewriteChain R u v), (c.length : ℕ∞) ≤ N := by
  constructor
  · intro h v c
    exact c.length_le_derivDepth.trans h
  · intro h
    refine sSup_le ?_
    rintro _ ⟨v, c, rfl⟩
    exact h v c

/-- Derivational complexity `Δ_R(n) ∈ ℕ∞`: supremum of `derivDepth R u` over words of length `n`. -/
@[expose] noncomputable def derivComplexity (R : FreeMonoid α → FreeMonoid α → Prop)
    (n : ℕ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ u : FreeMonoid α, u.toList.length = n ∧ d = derivDepth R u}

/-- Definitional unfolding of `PaperLib.FreeMonoid.derivComplexity`. -/
theorem derivComplexity_def (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    derivComplexity R n =
      sSup {d : ℕ∞ | ∃ u : FreeMonoid α, u.toList.length = n ∧ d = derivDepth R u} := rfl

/-- For every word `u` of length `n`, `derivDepth R u ≤ derivComplexity R n`. -/
theorem derivDepth_le_derivComplexity {R : FreeMonoid α → FreeMonoid α → Prop}
    {u : FreeMonoid α} {n : ℕ} (hu : u.toList.length = n) :
    derivDepth R u ≤ derivComplexity R n :=
  le_sSup ⟨u, hu, rfl⟩

/-- Upper bound criterion for `derivComplexity R n`. -/
theorem derivComplexity_le_iff {R : FreeMonoid α → FreeMonoid α → Prop} {n : ℕ} {N : ℕ∞} :
    derivComplexity R n ≤ N ↔ ∀ u : FreeMonoid α, u.toList.length = n → derivDepth R u ≤ N := by
  constructor
  · intro h u hu
    exact (derivDepth_le_derivComplexity hu).trans h
  · intro h
    refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu

/-- Simple (cycle-free) derivational depth `γ_R(u) ∈ ℕ∞`: supremum of lengths of `Nodup` chains
starting at `u`. -/
@[expose] noncomputable def simpleRewriteDepth (R : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ (v : FreeMonoid α) (c : RewriteChain R u v), c.Nodup ∧ n = c.length}

/-- Definitional unfolding of `PaperLib.FreeMonoid.simpleRewriteDepth`. -/
theorem simpleRewriteDepth_def (R : FreeMonoid α → FreeMonoid α → Prop) (u : FreeMonoid α) :
    simpleRewriteDepth R u =
      sSup {n : ℕ∞ | ∃ (v : FreeMonoid α) (c : RewriteChain R u v), c.Nodup ∧ n = c.length} :=
  rfl

/-- Every cycle-free chain starting at `u` has length at most `simpleRewriteDepth R u`. -/
theorem RewriteChain.length_le_simpleRewriteDepth {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} {c : RewriteChain R u v} (hnd : c.Nodup) :
    (c.length : ℕ∞) ≤ simpleRewriteDepth R u :=
  le_sSup ⟨v, c, hnd, rfl⟩

/-- Upper bound criterion for `simpleRewriteDepth R u`. -/
theorem simpleRewriteDepth_le_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {u : FreeMonoid α} {N : ℕ∞} :
    simpleRewriteDepth R u ≤ N ↔
      ∀ (v : FreeMonoid α) (c : RewriteChain R u v), c.Nodup → (c.length : ℕ∞) ≤ N := by
  constructor
  · intro h v c hnd
    exact (c.length_le_simpleRewriteDepth hnd).trans h
  · intro h
    refine sSup_le ?_
    rintro _ ⟨v, c, hnd, rfl⟩
    exact h v c hnd

/-- Cycle-free derivational depth is bounded above by full derivational depth. -/
theorem simpleRewriteDepth_le_derivDepth (R : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : simpleRewriteDepth R u ≤ derivDepth R u :=
  simpleRewriteDepth_le_iff.mpr fun _ c _ ↦ c.length_le_derivDepth

/-- In a length-preserving system over a finite alphabet, `simpleRewriteDepth R u < ⊤`. -/
theorem IsLengthPreserving.simpleRewriteDepth_lt_top [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R)
    (u : FreeMonoid α) : simpleRewriteDepth R u < ⊤ := by
  have hfin := hpres.finite_rewritesTo u
  have hle : simpleRewriteDepth R u ≤ (hfin.toFinset.card : ℕ∞) := by
    rw [simpleRewriteDepth_le_iff]
    intro v c hnd
    have hcard := c.length_add_one_le_ncard_of_nodup hnd hfin
      (fun _ hx ↦ c.rewritesTo_of_mem_words hx)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
    exact_mod_cast (by omega : c.length ≤ hfin.toFinset.card)
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)

/-- Shortest-path distance `d_R(u, v)` in the symmetrized rewriting system `symmRel R`. -/
@[expose] noncomputable def rewriteDist (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) : ℕ :=
  sInf {n : ℕ | ∃ c : RewriteChain (symmRel R) u v, c.length = n}

/-- Definitional unfolding of `PaperLib.FreeMonoid.rewriteDist`. -/
theorem rewriteDist_def (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α) :
    rewriteDist R u v = sInf {n : ℕ | ∃ c : RewriteChain (symmRel R) u v, c.length = n} := rfl

/-- Any symmetrized rewrite chain between `u` and `v` upper-bounds `rewriteDist R u v`. -/
theorem rewriteDist_le_of_chain {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (c : RewriteChain (symmRel R) u v) : rewriteDist R u v ≤ c.length :=
  Nat.sInf_le ⟨c, rfl⟩

/-- Any directed rewrite chain between `u` and `v` upper-bounds `rewriteDist R u v`. -/
theorem rewriteDist_le_of_dir_chain {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (c : RewriteChain R u v) : rewriteDist R u v ≤ c.length := by
  rw [← RewriteChain.length_mono (fun _ _ hr ↦ Or.inl hr) c]
  exact rewriteDist_le_of_chain (c.mono (fun _ _ hr ↦ Or.inl hr))

/-- Whenever `ThueEquiv R u v`, there exists a shortest chain of length `rewriteDist R u v`. -/
theorem exists_rewriteChain_length_eq_rewriteDist {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : ThueEquiv R u v) :
    ∃ c : RewriteChain (symmRel R) u v, c.length = rewriteDist R u v := by
  obtain ⟨c⟩ := (rewritesTo_symmRel_iff_thueEquiv.mpr h).nonempty_rewriteChain
  exact Nat.sInf_mem (s := {n : ℕ | ∃ c : RewriteChain (symmRel R) u v, c.length = n})
    ⟨c.length, c, rfl⟩

/-- A shortest rewrite chain is necessarily cycle-free (`Nodup`). -/
theorem nodup_of_length_eq_rewriteDist {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} {c : RewriteChain (symmRel R) u v}
    (hc : c.length = rewriteDist R u v) : c.Nodup := by
  by_contra hnd
  rcases c.exists_nodup_le with ⟨c', _, _, hlt⟩
  have hlt' : c'.length < c.length := hlt hnd
  have hle := rewriteDist_le_of_chain c'
  omega

/-- Distance from a word to itself is `0`. -/
@[simp] theorem rewriteDist_self (R : FreeMonoid α → FreeMonoid α → Prop) (u : FreeMonoid α) :
    rewriteDist R u u = 0 :=
  Nat.eq_zero_of_le_zero (rewriteDist_le_of_chain (RewriteChain.nil u))

/-- For `ThueEquiv R u v`, `rewriteDist R u v = 0 ↔ u = v`. -/
theorem rewriteDist_eq_zero_iff {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (h : ThueEquiv R u v) : rewriteDist R u v = 0 ↔ u = v := by
  constructor
  · intro h0
    rcases exists_rewriteChain_length_eq_rewriteDist h with ⟨c, hc⟩
    rw [h0] at hc
    cases c with
    | nil => rfl
    | cons _ _ => simp at hc
  · rintro rfl
    exact rewriteDist_self R u

/-- Symmetry of `PaperLib.FreeMonoid.rewriteDist`. -/
theorem rewriteDist_symm (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α) :
    rewriteDist R u v = rewriteDist R v u := by
  have hle : ∀ x y : FreeMonoid α, rewriteDist R x y ≤ rewriteDist R y x := by
    intro x y
    by_cases hxy : ThueEquiv R x y
    · rcases exists_rewriteChain_length_eq_rewriteDist hxy.symm with ⟨c, hc⟩
      have hdist := rewriteDist_le_of_chain c.reverse
      simpa only [RewriteChain.length_reverse, hc] using hdist
    · have hemp : {n : ℕ | ∃ c : RewriteChain (symmRel R) x y, c.length = n} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro c _
        exact hxy (rewritesTo_symmRel_iff_thueEquiv.mp c.rewritesTo)
      rw [rewriteDist_def, hemp, Nat.sInf_empty]
      exact Nat.zero_le _
  exact le_antisymm (hle u v) (hle v u)

/-- Triangle inequality for `PaperLib.FreeMonoid.rewriteDist`. -/
theorem rewriteDist_triangle {R : FreeMonoid α → FreeMonoid α → Prop} {u v w : FreeMonoid α}
    (huv : ThueEquiv R u v) (hvw : ThueEquiv R v w) :
    rewriteDist R u w ≤ rewriteDist R u v + rewriteDist R v w := by
  rcases exists_rewriteChain_length_eq_rewriteDist huv with ⟨c₁, hc₁⟩
  rcases exists_rewriteChain_length_eq_rewriteDist hvw with ⟨c₂, hc₂⟩
  have hle := rewriteDist_le_of_chain (c₁.append c₂)
  simpa only [RewriteChain.length_append, hc₁, hc₂] using hle

/-- Context compatibility of `PaperLib.FreeMonoid.rewriteDist`. -/
theorem rewriteDist_mulContext {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α}
    (p q : FreeMonoid α) (h : ThueEquiv R u v) :
    rewriteDist R (p * u * q) (p * v * q) ≤ rewriteDist R u v := by
  rcases exists_rewriteChain_length_eq_rewriteDist h with ⟨c, hc⟩
  have hle := rewriteDist_le_of_chain (c.mulContext p q)
  simpa only [RewriteChain.length_mulContext, hc] using hle

/-- For `ThueEquiv R u v`, `rewriteDist R u v ≤ simpleRewriteDepth (symmRel R) u` in `ℕ∞`. -/
theorem rewriteDist_le_simpleRewriteDepth {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : ThueEquiv R u v) :
    (rewriteDist R u v : ℕ∞) ≤ simpleRewriteDepth (symmRel R) u := by
  rcases exists_rewriteChain_length_eq_rewriteDist h with ⟨c, hc⟩
  rw [← hc]
  exact c.length_le_simpleRewriteDepth (nodup_of_length_eq_rewriteDist hc)

/-- Word-level maximum distance `ε_R(u) ∈ ℕ∞`: supremum of `rewriteDist R u v` over words
`v` equivalent to `u`. -/
@[expose] noncomputable def wordMaxDist (R : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ v : FreeMonoid α, ThueEquiv R u v ∧ d = rewriteDist R u v}

/-- Definitional unfolding of `PaperLib.FreeMonoid.wordMaxDist`. -/
theorem wordMaxDist_def (R : FreeMonoid α → FreeMonoid α → Prop) (u : FreeMonoid α) :
    wordMaxDist R u =
      sSup {d : ℕ∞ | ∃ v : FreeMonoid α, ThueEquiv R u v ∧ d = rewriteDist R u v} := rfl

/-- For `ThueEquiv R u v`, `rewriteDist R u v ≤ wordMaxDist R u` in `ℕ∞`. -/
theorem rewriteDist_le_wordMaxDist {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : ThueEquiv R u v) :
    (rewriteDist R u v : ℕ∞) ≤ wordMaxDist R u :=
  le_sSup ⟨v, h, rfl⟩

/-- Upper bound criterion for `wordMaxDist R u`. -/
theorem wordMaxDist_le_iff {R : FreeMonoid α → FreeMonoid α → Prop} {u : FreeMonoid α}
    {N : ℕ∞} :
    wordMaxDist R u ≤ N ↔ ∀ v : FreeMonoid α, ThueEquiv R u v → (rewriteDist R u v : ℕ∞) ≤ N := by
  constructor
  · intro h v hv
    exact (rewriteDist_le_wordMaxDist hv).trans h
  · intro h
    refine sSup_le ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- `wordMaxDist R u ≤ simpleRewriteDepth (symmRel R) u` in `ℕ∞`. -/
theorem wordMaxDist_le_simpleRewriteDepth (R : FreeMonoid α → FreeMonoid α → Prop)
    (u : FreeMonoid α) : wordMaxDist R u ≤ simpleRewriteDepth (symmRel R) u :=
  wordMaxDist_le_iff.mpr fun _ hv ↦ rewriteDist_le_simpleRewriteDepth hv

/-- In a length-preserving system over a finite alphabet, `wordMaxDist R u < ⊤`. -/
theorem IsLengthPreserving.wordMaxDist_lt_top [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R)
    (u : FreeMonoid α) : wordMaxDist R u < ⊤ :=
  lt_of_le_of_lt (wordMaxDist_le_simpleRewriteDepth R u)
    (hpres.symmRel.simpleRewriteDepth_lt_top u)

/-- Fixed-length maximum distance `Γ_R(n) ∈ ℕ` over Thue-equivalent pairs of length `n`. -/
@[expose] noncomputable def maxRewriteDist (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
    u.toList.length = n ∧ v.toList.length = n ∧ d = rewriteDist R u v}

/-- Definitional unfolding of `PaperLib.FreeMonoid.maxRewriteDist`. -/
theorem maxRewriteDist_def (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    maxRewriteDist R n = sSup {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
      u.toList.length = n ∧ v.toList.length = n ∧ d = rewriteDist R u v} := rfl

private theorem bddAbove_maxRewriteDist [Finite α]
    (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    BddAbove {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
      u.toList.length = n ∧ v.toList.length = n ∧ d = rewriteDist R u v} := by
  have hfin : ({u : FreeMonoid α | u.toList.length = n} ×ˢ
      {v : FreeMonoid α | v.toList.length = n}).Finite :=
    (finite_toList_length_eq n).prod (finite_toList_length_eq n)
  refine (hfin.image (fun p : FreeMonoid α × FreeMonoid α ↦ rewriteDist R p.1 p.2)).bddAbove.mono ?_
  rintro d ⟨u, v, _, hu, hv, rfl⟩
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- Lower bound on `maxRewriteDist R n` from a concrete Thue-equivalent pair of length `n`. -/
theorem rewriteDist_le_maxRewriteDist [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α} {n : ℕ}
    (h : ThueEquiv R u v) (hu : u.toList.length = n) (hv : v.toList.length = n) :
    rewriteDist R u v ≤ maxRewriteDist R n :=
  le_csSup (bddAbove_maxRewriteDist R n) ⟨u, v, h, hu, hv, rfl⟩

/-- Upper bound criterion for `maxRewriteDist R n`. -/
theorem maxRewriteDist_le_iff [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} {n N : ℕ} :
    maxRewriteDist R n ≤ N ↔ ∀ u v : FreeMonoid α, ThueEquiv R u v →
      u.toList.length = n → v.toList.length = n → rewriteDist R u v ≤ N := by
  constructor
  · intro h u v huv hu hv
    exact (rewriteDist_le_maxRewriteDist huv hu hv).trans h
  · intro h
    by_cases hne : {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
        u.toList.length = n ∧ v.toList.length = n ∧ d = rewriteDist R u v}.Nonempty
    · refine csSup_le hne ?_
      rintro d ⟨u, v, huv, hu, hv, rfl⟩
      exact h u v huv hu hv
    · rw [maxRewriteDist_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le N

/-- Dehn function `D_R(n) ∈ ℕ` of a string rewriting system `(α, R)`. -/
@[expose] noncomputable def dehnFunction (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
    u.toList.length + v.toList.length ≤ n ∧ d = rewriteDist R u v}

/-- Definitional unfolding of `PaperLib.FreeMonoid.dehnFunction`. -/
theorem dehnFunction_def (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    dehnFunction R n = sSup {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
      u.toList.length + v.toList.length ≤ n ∧ d = rewriteDist R u v} := rfl

private theorem bddAbove_dehnFunction [Finite α]
    (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    BddAbove {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
      u.toList.length + v.toList.length ≤ n ∧ d = rewriteDist R u v} := by
  have hfin : ({u : FreeMonoid α | u.toList.length ≤ n} ×ˢ
      {v : FreeMonoid α | v.toList.length ≤ n}).Finite :=
    (finite_toList_length_le n).prod (finite_toList_length_le n)
  refine (hfin.image (fun p : FreeMonoid α × FreeMonoid α ↦ rewriteDist R p.1 p.2)).bddAbove.mono ?_
  rintro d ⟨u, v, _, hlen, rfl⟩
  exact ⟨(u, v), ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩

private theorem nonempty_dehnFunction (R : FreeMonoid α → FreeMonoid α → Prop) (n : ℕ) :
    {d : ℕ | ∃ u v : FreeMonoid α, ThueEquiv R u v ∧
      u.toList.length + v.toList.length ≤ n ∧ d = rewriteDist R u v}.Nonempty :=
  ⟨0, 1, 1, ThueEquiv.refl 1, by simp, (rewriteDist_self R 1).symm⟩

/-- Lower bound on `dehnFunction R n` from a concrete Thue-equivalent pair with `|u| + |v| ≤ n`. -/
theorem rewriteDist_le_dehnFunction [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α} {n : ℕ}
    (h : ThueEquiv R u v) (hlen : u.toList.length + v.toList.length ≤ n) :
    rewriteDist R u v ≤ dehnFunction R n :=
  le_csSup (bddAbove_dehnFunction R n) ⟨u, v, h, hlen, rfl⟩

/-- Upper bound criterion for `dehnFunction R n`. -/
theorem dehnFunction_le_iff [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} {n N : ℕ} :
    dehnFunction R n ≤ N ↔ ∀ u v : FreeMonoid α, ThueEquiv R u v →
      u.toList.length + v.toList.length ≤ n → rewriteDist R u v ≤ N := by
  constructor
  · intro h u v huv hlen
    exact (rewriteDist_le_dehnFunction huv hlen).trans h
  · intro h
    refine csSup_le (nonempty_dehnFunction R n) ?_
    rintro d ⟨u, v, huv, hlen, rfl⟩
    exact h u v huv hlen

/-- The Dehn function `dehnFunction R` is monotone in `n` over any finite alphabet. -/
theorem dehnFunction_mono [Finite α] (R : FreeMonoid α → FreeMonoid α → Prop) :
    Monotone (dehnFunction R) := by
  intro m n hmn
  rw [dehnFunction_le_iff]
  intro u v huv hlen
  exact rewriteDist_le_dehnFunction huv (hlen.trans hmn)

/-- For a length-preserving system, `maxRewriteDist R k ≤ dehnFunction R n` whenever `2 * k ≤ n`. -/
theorem IsLengthPreserving.maxRewriteDist_le_dehnFunction [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (_hpres : IsLengthPreserving R)
    {k n : ℕ} (hk : 2 * k ≤ n) : maxRewriteDist R k ≤ dehnFunction R n := by
  rw [maxRewriteDist_le_iff]
  intro u v huv hu hv
  exact rewriteDist_le_dehnFunction huv (by omega)

/-- For a length-preserving system over a finite alphabet,
`dehnFunction R n = (Finset.range (n / 2 + 1)).sup (maxRewriteDist R)`. -/
theorem IsLengthPreserving.dehnFunction_eq_sup_maxRewriteDist [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R) (n : ℕ) :
    dehnFunction R n = (Finset.range (n / 2 + 1)).sup (maxRewriteDist R) := by
  apply le_antisymm
  · rw [dehnFunction_le_iff]
    intro u v huv hlen
    have heq := hpres.length_eq_of_thueEquiv huv
    have hk : u.toList.length ∈ Finset.range (n / 2 + 1) := by
      rw [Finset.mem_range]
      omega
    exact (rewriteDist_le_maxRewriteDist huv rfl heq.symm).trans
      (Finset.le_sup (f := maxRewriteDist R) hk)
  · refine Finset.sup_le ?_
    intro k hk
    rw [Finset.mem_range] at hk
    exact hpres.maxRewriteDist_le_dehnFunction (by omega)

end DerivationalDepthAndDistance

section DehnAsymptotics

/-- Dehn asymptotic dominance `f ≼ g` on `ℕ → ℝ`:
`∃ c > 0, ∃ N, ∀ n ≥ N, f n ≤ c * g (c * n) + c * n + c`. -/
@[expose] def DehnLe (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, f n ≤ (c : ℝ) * g (c * n) + c * n + c

/-- Definitional unfolding of `PaperLib.FreeMonoid.DehnLe`. -/
theorem dehnLe_def (f g : ℕ → ℝ) :
    DehnLe f g = ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, f n ≤ (c : ℝ) * g (c * n) + c * n + c :=
  rfl

/-- Characterization of `PaperLib.FreeMonoid.DehnLe`. -/
@[grind =] theorem dehnLe_iff {f g : ℕ → ℝ} :
    DehnLe f g ↔ ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, f n ≤ (c : ℝ) * g (c * n) + c * n + c :=
  Iff.rfl

/-- Dehn asymptotic equivalence `f ~ g`: mutual `DehnLe` dominance. -/
@[expose] def DehnEquiv (f g : ℕ → ℝ) : Prop := DehnLe f g ∧ DehnLe g f

/-- Definitional unfolding of `PaperLib.FreeMonoid.DehnEquiv`. -/
theorem dehnEquiv_def (f g : ℕ → ℝ) : DehnEquiv f g = (DehnLe f g ∧ DehnLe g f) := rfl

/-- Characterization of `PaperLib.FreeMonoid.DehnEquiv`. -/
@[simp, grind =] theorem dehnEquiv_iff {f g : ℕ → ℝ} :
    DehnEquiv f g ↔ DehnLe f g ∧ DehnLe g f := Iff.rfl

/-- Strict Dehn asymptotic dominance `f ≺ g`. -/
@[expose] def DehnLt (f g : ℕ → ℝ) : Prop := DehnLe f g ∧ ¬ DehnLe g f

/-- Definitional unfolding of `PaperLib.FreeMonoid.DehnLt`. -/
theorem dehnLt_def (f g : ℕ → ℝ) : DehnLt f g = (DehnLe f g ∧ ¬ DehnLe g f) := rfl

/-- Characterization of `PaperLib.FreeMonoid.DehnLt`. -/
@[simp, grind =] theorem dehnLt_iff {f g : ℕ → ℝ} :
    DehnLt f g ↔ DehnLe f g ∧ ¬ DehnLe g f := Iff.rfl

/-- Reflexivity of `PaperLib.FreeMonoid.DehnLe` on nonnegative functions. -/
theorem DehnLe.refl {f : ℕ → ℝ} (_hf : ∀ n, 0 ≤ f n) : DehnLe f f := by
  refine ⟨1, Nat.one_pos, 0, fun n _ ↦ ?_⟩
  simp only [Nat.cast_one, one_mul]
  linarith

/-- Transitivity of `PaperLib.FreeMonoid.DehnLe` when the upper function is nonnegative and
monotone. -/
theorem DehnLe.trans {f g h : ℕ → ℝ} (hfg : DehnLe f g) (hgh : DehnLe g h)
    (hh_mono : Monotone h) (hh_nn : ∀ n, 0 ≤ h n) : DehnLe f h := by
  rcases hfg with ⟨c₁, hc₁, N₁, hfg⟩
  rcases hgh with ⟨c₂, hc₂, N₂, hgh⟩
  let c : ℕ := c₁ * c₂ + c₁ * c₁ * c₂ + c₁
  have hc : 0 < c := by
    have : 0 < c₁ * c₂ := Nat.mul_pos hc₁ hc₂
    omega
  refine ⟨c, hc, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ c₁ * n := by
    have : n ≤ c₁ * n := Nat.le_mul_of_pos_left n hc₁
    exact le_trans (le_max_right _ _) (hn.trans this)
  have h1 := hfg n hn₁
  have h2 := hgh (c₁ * n) hn₂
  push_cast at h2
  have hc2c1_le : c₂ * (c₁ * n) ≤ c * n := by
    have : c₂ * c₁ ≤ c := by
      dsimp [c]
      rw [Nat.mul_comm c₂ c₁]
      omega
    calc
      c₂ * (c₁ * n) = (c₂ * c₁) * n := by ring
      _ ≤ c * n := Nat.mul_le_mul_right n this
  have hh_le : h (c₂ * (c₁ * n)) ≤ h (c * n) := hh_mono hc2c1_le
  have hc_real : (c₁ : ℝ) * c₂ ≤ c := by
    exact_mod_cast (by dsimp [c]; omega : c₁ * c₂ ≤ c)
  have hlin_n : (c₁ : ℝ) * c₂ * (c₁ * n) + c₁ * n ≤ c * n := by
    have hnat : c₁ * c₂ * c₁ + c₁ ≤ c := by
      dsimp [c]
      nlinarith
    have hnat' : (c₁ * c₂ * c₁ + c₁) * n ≤ c * n := Nat.mul_le_mul_right n hnat
    have hr : ((c₁ * c₂ * c₁ + c₁) * n : ℝ) = (c₁ : ℝ) * c₂ * (c₁ * n) + c₁ * n := by
      ring
    rw [← hr]
    exact_mod_cast hnat'
  have hlin_c : (c₁ : ℝ) * c₂ + c₁ ≤ c := by
    exact_mod_cast (by dsimp [c]; omega : c₁ * c₂ + c₁ ≤ c)
  have hmul : (c₁ : ℝ) * g (c₁ * n) ≤
      (c₁ : ℝ) * ((c₂ : ℝ) * h (c₂ * (c₁ * n)) + c₂ * (c₁ * n) + c₂) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmul' : (c₁ : ℝ) * ((c₂ : ℝ) * h (c₂ * (c₁ * n))) ≤ (c₁ : ℝ) * ((c₂ : ℝ) * h (c * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_le (by positivity)) (by positivity)
  have hlead : (c₁ : ℝ) * ((c₂ : ℝ) * h (c * n)) ≤ (c : ℝ) * h (c * n) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc_real (hh_nn (c * n))
  have hexp : (c₁ : ℝ) * ((c₂ : ℝ) * h (c₂ * (c₁ * n)) + c₂ * (c₁ * n) + c₂) =
      (c₁ : ℝ) * ((c₂ : ℝ) * h (c₂ * (c₁ * n))) + (c₁ : ℝ) * c₂ * (c₁ * n) + (c₁ : ℝ) * c₂ := by
    ring
  linarith [h1, hmul, hexp, hmul', hlead, hlin_n, hlin_c]

/-- Monotonicity of `n ↦ n * log₂ n` on `ℕ`. -/
theorem monotone_nLog2 : Monotone (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      positivity
  · have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog_m : 0 ≤ Real.logb 2 (m : ℝ) := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)
    have hlog_le : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hm_r (by exact_mod_cast hmn)
    exact mul_le_mul (by exact_mod_cast hmn) hlog_le hlog_m (by positivity)

/-- `Asymptotics.IsBigO` implies `DehnLe` when the upper function is monotone and nonnegative. -/
theorem DehnLe.of_isBigO {f g : ℕ → ℝ} (hO : f =O[Filter.atTop] g)
    (hg_mono : Monotone g) (hg_nn : ∀ n, 0 ≤ g n) : DehnLe f g := by
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N, hN⟩
  let c : ℕ := max (Nat.ceil C) 1
  have hc_pos : 0 < c := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hC_le : C ≤ (c : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_left _ _)
  refine ⟨c, hc_pos, N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have hf_le : f n ≤ ‖f n‖ := le_abs_self _
  have hg_eq : ‖g n‖ = g n := Real.norm_of_nonneg (hg_nn n)
  have hle_g : g n ≤ g (c * n) := hg_mono (Nat.le_mul_of_pos_left n hc_pos)
  have hmul : C * g n ≤ (c : ℝ) * g (c * n) := by
    calc
      C * g n ≤ (c : ℝ) * g n := mul_le_mul_of_nonneg_right hC_le (hg_nn n)
      _ ≤ (c : ℝ) * g (c * n) := mul_le_mul_of_nonneg_left hle_g (by positivity)
  rw [hg_eq] at h1
  have hpos : (0 : ℝ) ≤ (c : ℝ) * n + c := by positivity
  linarith

/-- Equivalence `f ~ n log₂ n ↔ f =Θ[atTop] (n log₂ n)` for monotone nonnegative `f : ℕ → ℝ`. -/
theorem dehnEquiv_nLog2_iff_isTheta {f : ℕ → ℝ} (hf_mono : Monotone f) (hf_nn : ∀ n, 0 ≤ f n) :
    DehnEquiv f (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) ↔
      f =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.logb 2 n
  have hg_mono : Monotone g := monotone_nLog2
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    simpa [g] using hg_mono (Nat.zero_le n)
  constructor
  · rintro ⟨⟨c₁, hc₁, N₁, hfg⟩, ⟨c₂, hc₂, N₂, hgf⟩⟩
    refine ⟨?_, ?_⟩
    · rw [Asymptotics.isBigO_iff]
      let K₁ : ℕ := max N₁ (max c₁ 4)
      refine ⟨2 * (c₁ : ℝ) ^ 2 + 2 * c₁, Filter.eventually_atTop.mpr ⟨K₁, fun n hn ↦ ?_⟩⟩
      have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hnc : c₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hlogn_ge : 2 ≤ Real.logb 2 (n : ℝ) := by
        have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ n := by exact_mod_cast hn4
        calc
          (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow]; norm_num
          _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4
      have hlog_mul : Real.logb 2 ((c₁ : ℝ) * n) ≤ 2 * Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by exact_mod_cast hc₁.ne') (by positivity)]
        have hlc : Real.logb 2 (c₁ : ℝ) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hc₁) (by exact_mod_cast hnc)
        linarith
      have hfn := hfg n hn₁
      dsimp only at hfn
      push_cast at hfn
      have h1 : (c₁ : ℝ) * ((c₁ : ℝ) * n * Real.logb 2 ((c₁ : ℝ) * n)) ≤
          2 * (c₁ : ℝ) ^ 2 * ((n : ℝ) * Real.logb 2 n) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_mul (by positivity : (0 : ℝ) ≤ (c₁ : ℝ) ^ 2 * n)
        linarith
      have h2n : 2 * (n : ℝ) ≤ (n : ℝ) * Real.logb 2 n := by
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [hlogn_ge, hn_nn]
      have h2 : (c₁ : ℝ) * n + c₁ ≤ 2 * (c₁ : ℝ) * ((n : ℝ) * Real.logb 2 n) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hc1_nn : (0 : ℝ) ≤ c₁ := by positivity
        nlinarith [h2n, hn1, hc1_nn]
      rw [Real.norm_of_nonneg (hf_nn n), Real.norm_of_nonneg (hg_nn n)]
      dsimp [g]
      linarith
    · rw [Asymptotics.isBigO_iff]
      let B : ℕ := max N₂ (max (2 * c₂) (2 ^ (4 * c₂ + 2)))
      refine ⟨8 * (c₂ : ℝ) ^ 2, Filter.eventually_atTop.mpr ⟨c₂ * B, fun m hm ↦ ?_⟩⟩
      let n : ℕ := m / c₂
      have hn_ge_B : B ≤ n := Nat.le_div_iff_mul_le hc₂ |>.mpr (by simpa [mul_comm] using hm)
      have hn_ge_N2 : N₂ ≤ n := le_trans (le_max_left _ _) hn_ge_B
      have hn_ge_2c2 : 2 * c₂ ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge_B)
      have hn_ge_pow : 2 ^ (4 * c₂ + 2) ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_B)
      have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_ge_pow
      have hm_pos : 0 < m := by
        have : c₂ * 1 ≤ m := le_trans (Nat.mul_le_mul_left c₂ (by omega : 1 ≤ B)) hm
        omega
      have hm_lt : m < c₂ * (n + 1) := by
        have := Nat.lt_div_mul_add hc₂ (a := m)
        dsimp [n]
        nlinarith [this]
      have hm_le_2c2n : m ≤ 2 * c₂ * n := by nlinarith [hm_lt, hn_pos]
      have hlogn_ge : (4 * (c₂ : ℝ) + 2) ≤ Real.logb 2 (n : ℝ) := by
        have hp : (2 : ℝ) ^ (4 * c₂ + 2) ≤ n := by exact_mod_cast hn_ge_pow
        calc
          (4 * (c₂ : ℝ) + 2) = Real.logb 2 ((2 : ℝ) ^ (4 * c₂ + 2)) := by
            rw [Real.logb_pow]; push_cast; norm_num
          _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hp
      have hgn_step := hgf n hn_ge_N2
      have hlin : (c₂ : ℝ) * n + c₂ ≤ (1 / 2 : ℝ) * g n := by
        dsimp [g]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        nlinarith [hlogn_ge, hn1, show (0 : ℝ) ≤ c₂ by positivity]
      have hhalf_gn : (1 / 2 : ℝ) * g n ≤ (c₂ : ℝ) * f m := by
        have hfm : f (c₂ * n) ≤ f m := hf_mono (Nat.mul_div_le m c₂)
        have hmul : (c₂ : ℝ) * f (c₂ * n) ≤ (c₂ : ℝ) * f m :=
          mul_le_mul_of_nonneg_left hfm (by positivity)
        linarith
      have hlogm_le : Real.logb 2 (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          have : m ≤ n * n := hm_le_2c2n.trans (Nat.mul_le_mul_right n hn_ge_2c2)
          exact_mod_cast (by simpa [sq] using this)
        calc
          Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm_pos) hm_le_n2
          _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
      have hgm_le : g m ≤ 4 * (c₂ : ℝ) * g n := by
        dsimp [g]
        have hm_r : (m : ℝ) ≤ 2 * (c₂ : ℝ) * n := by exact_mod_cast hm_le_2c2n
        have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := by
          rw [← Real.logb_one (b := 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm_pos)
        calc
          (m : ℝ) * Real.logb 2 m ≤ (2 * (c₂ : ℝ) * n) * (2 * Real.logb 2 n) :=
            mul_le_mul hm_r hlogm_le hlogm_nn (by positivity)
          _ = 4 * (c₂ : ℝ) * ((n : ℝ) * Real.logb 2 n) := by ring
      rw [Real.norm_of_nonneg (hg_nn m), Real.norm_of_nonneg (hf_nn m)]
      nlinarith [hhalf_gn, hgm_le, show (0 : ℝ) ≤ (c₂ : ℝ) by positivity]
  · intro htheta
    exact ⟨DehnLe.of_isBigO htheta.1 hg_mono hg_nn, DehnLe.of_isBigO htheta.2 hf_mono hf_nn⟩

/-- Transfer of `Θ(n log₂ n)` from `maxRewriteDist` (`Γ`) to `dehnFunction` (`D`) in any
length-preserving system over a finite alphabet. -/
theorem isTheta_nLog2_of_dehnFunction_maxRewriteDist {α : Type u} [Finite α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hpres : IsLengthPreserving R)
    (hGamma : (fun n : ℕ ↦ (maxRewriteDist R n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n)) :
    (fun n : ℕ ↦ (dehnFunction R n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.logb 2 n
  have hg_mono : Monotone g := monotone_nLog2
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by simpa [g] using hg_mono (Nat.zero_le n)
  refine ⟨?_, ?_⟩
  · have hG1 := hGamma.1
    rw [Asymptotics.isBigO_iff] at hG1 ⊢
    rcases hG1 with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    let M₁ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k ↦ (maxRewriteDist R k : ℝ))
    have hM1_nn : 0 ≤ M₁ := le_trans (Nat.cast_nonneg _)
      (Finset.le_sup' (fun k ↦ (maxRewriteDist R k : ℝ))
        (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    refine ⟨max C 0 + M₁, Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩⟩
    have hgn_ge : 1 ≤ g n := by
      dsimp [g]
      have hlog : 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ n))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hsup_le : (dehnFunction R n : ℝ) ≤ (max C 0 + M₁) * g n := by
      rw [hpres.dehnFunction_eq_sup_maxRewriteDist n]
      have hle_sup : ∀ k ∈ Finset.range (n / 2 + 1),
          (maxRewriteDist R k : ℝ) ≤ (max C 0 + M₁) * g n := by
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hkN : k < N
        · have hkN1 : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN)
          have h1 : (maxRewriteDist R k : ℝ) ≤ M₁ :=
            Finset.le_sup' (fun j ↦ (maxRewriteDist R j : ℝ)) hkN1
          have h2 : M₁ ≤ M₁ * g n := le_mul_of_one_le_right hM1_nn hgn_ge
          nlinarith [h1, h2, show 0 ≤ max C 0 * g n by positivity]
        · have hk_le : N ≤ k := not_lt.mp hkN
          have hNk := hN k hk_le
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hg_nn k)] at hNk
          have hgk : g k ≤ g n := hg_mono (by omega)
          have hC' : C * g k ≤ max C 0 * g n := by
            calc
              C * g k ≤ max C 0 * g k := mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_nn k)
              _ ≤ max C 0 * g n := mul_le_mul_of_nonneg_left hgk (le_max_right _ _)
          nlinarith [hNk, hC', show 0 ≤ M₁ * g n by positivity]
      have hsup_nat : (((Finset.range (n / 2 + 1)).sup (maxRewriteDist R) : ℕ) : ℝ) ≤
          (max C 0 + M₁) * g n := by
        refine Finset.sup_induction (p := fun (m : ℕ) ↦ (m : ℝ) ≤ (max C 0 + M₁) * g n)
          ?_ ?_ hle_sup
        · simpa [Nat.bot_eq_zero] using
            mul_nonneg (add_nonneg (le_max_right C 0) hM1_nn) (hg_nn n)
        · intro a ha b hb
          rw [Nat.cast_max]
          exact max_le ha hb
      exact hsup_nat
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hg_nn n)]
    exact hsup_le
  · have hG2 := hGamma.2
    rw [Asymptotics.isBigO_iff] at hG2 ⊢
    rcases hG2 with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    let K : ℕ := max (2 * N + 2) 16
    refine ⟨6 * max C 1, Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩⟩
    have hn_ge_2N : 2 * N + 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    have hk_ge_N : N ≤ n / 2 := by omega
    have hk_ge_8 : 8 ≤ n / 2 := by omega
    have hNk := hN (n / 2) hk_ge_N
    rw [Real.norm_of_nonneg (hg_nn _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hNk
    have hgamma_le : (maxRewriteDist R (n / 2) : ℝ) ≤ (dehnFunction R n : ℝ) := by
      exact_mod_cast hpres.maxRewriteDist_le_dehnFunction (by omega : 2 * (n / 2) ≤ n)
    have hgn_le : g n ≤ 6 * g (n / 2) := by
      dsimp [g]
      have hn_le_3k : (n : ℝ) ≤ 3 * (n / 2 : ℕ) := by
        exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      have hk2_ge_n : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
        have : n ≤ (n / 2) * (n / 2) := by nlinarith [hk_ge_8, show n ≤ 2 * (n / 2) + 1 by omega]
        exact_mod_cast (by simpa [sq] using this)
      have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 ((n / 2 : ℕ) : ℝ) := by
        calc
          Real.logb 2 (n : ℝ) ≤ Real.logb 2 (((n / 2 : ℕ) : ℝ) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)) hk2_ge_n
          _ = 2 * Real.logb 2 ((n / 2 : ℕ) : ℝ) := by rw [Real.logb_pow]; norm_num
      have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith [mul_le_mul hn_le_3k hlog_le hlogn_nn (by positivity)]
    have hC_le : C * (maxRewriteDist R (n / 2) : ℝ) ≤ max C 1 * (dehnFunction R n : ℝ) := by
      calc
        C * (maxRewriteDist R (n / 2) : ℝ) ≤ max C 1 * (maxRewriteDist R (n / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
        _ ≤ max C 1 * (dehnFunction R n : ℝ) :=
          mul_le_mul_of_nonneg_left hgamma_le (le_trans (by norm_num) (le_max_right C 1))
    rw [Real.norm_of_nonneg (hg_nn n), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith

private lemma nat_pow_two_gt_mul_add (A N : ℕ) : ∃ K ≥ N, A * K + A < 2 ^ K := by
  let K : ℕ := 2 * max A N + 5
  refine ⟨K, by omega, ?_⟩
  have hquad : ∀ m : ℕ, 5 ≤ m → m * m < 2 ^ m := fun m hm ↦
    Nat.le_induction (by norm_num) (fun k hk ih ↦ by
      have hk1 : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith [hk]
      calc
        (k + 1) * (k + 1) ≤ 2 * (k * k) := hk1
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (k + 1) := by rw [pow_succ']) m hm
  have hAK : A * K + A ≤ K * K := by
    have : A + 1 ≤ K := by dsimp [K]; omega
    nlinarith
  exact lt_of_le_of_lt hAK (hquad K (by dsimp [K]; omega))

/-- Strict Dehn separation `n ≺ n log₂ n`. -/
theorem dehnLt_id_nLog2 :
    DehnLt (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) := by
  refine ⟨⟨1, Nat.one_pos, 2, fun n hn2 ↦ ?_⟩, ?_⟩
  · have hlog : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) ≤ (n : ℝ) * Real.logb 2 n := le_mul_of_one_le_right hn_nn hlog
    simp only [Nat.cast_one, one_mul]
    linarith
  · rintro ⟨c, _, N, hN⟩
    let K : ℕ := max N (c ^ 2 + c + c + 1)
    have hn_ge : N ≤ 2 ^ K := le_trans (le_max_left _ _) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h := hN (2 ^ K) hn_ge
    dsimp only at h
    push_cast at h
    have hlog : Real.logb 2 ((2 : ℝ) ^ K) = K := by rw [Real.logb_pow]; norm_num
    rw [hlog] at h
    have hK_ge : (c : ℝ) ^ 2 + c + c + 1 ≤ K := by
      exact_mod_cast le_max_right N (c ^ 2 + c + c + 1)
    have hpow_pos : (1 : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.one_le_two_pow (n := K)
    have hc_le : (c : ℝ) ≤ c * (2 : ℝ) ^ K := by nlinarith
    nlinarith [h, hK_ge, hpow_pos, hc_le]

/-- Strict Dehn separation `n log₂ n ≺ n²`. -/
theorem dehnLt_nLog2_sq :
    DehnLt (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n) (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨⟨1, Nat.one_pos, 1, fun n hn1 ↦ ?_⟩, ?_⟩
  · have hlog : Real.logb 2 (n : ℝ) ≤ n := by
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
      calc
        Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn1) hn_le
        _ = n := by rw [Real.logb_pow]; norm_num
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) * Real.logb 2 n ≤ (n : ℝ) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hlog hn_nn
    simp only [Nat.cast_one, one_mul]
    linarith
  · rintro ⟨c, hc, N, hN⟩
    obtain ⟨K, hKN, hK_lt⟩ := nat_pow_two_gt_mul_add (c ^ 2 + c ^ 2 * c + c + c + 1) N
    have hn_ge : N ≤ 2 ^ K := le_trans hKN (Nat.le_of_lt Nat.lt_two_pow_self)
    have h := hN (2 ^ K) hn_ge
    dsimp only at h
    push_cast at h
    have hlogc : Real.logb 2 (c : ℝ) ≤ c := by
      have hc_le : (c : ℝ) ≤ (2 : ℝ) ^ c := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := c))
      calc
        Real.logb 2 (c : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hc) hc_le
        _ = c := by rw [Real.logb_pow]; norm_num
    have hlog_prod : Real.logb 2 ((c : ℝ) * (2 : ℝ) ^ K) ≤ c + K := by
      rw [Real.logb_mul (by exact_mod_cast hc.ne') (by positivity)]
      have hlogK : Real.logb 2 ((2 : ℝ) ^ K) = K := by rw [Real.logb_pow]; norm_num
      linarith [hlogc, hlogK]
    have hpow_ge : ((c : ℝ) ^ 2 + (c : ℝ) ^ 2 * c + c + c + 1) * (K + 1) < (2 : ℝ) ^ K := by
      have hK_r : ((c ^ 2 + c ^ 2 * c + c + c + 1 : ℕ) : ℝ) * K +
          ((c ^ 2 + c ^ 2 * c + c + c + 1 : ℕ) : ℝ) < (2 : ℝ) ^ K := by
        exact_mod_cast hK_lt
      push_cast at hK_r
      linarith
    have hpow_pos : (1 : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.one_le_two_pow (n := K)
    have hmul : (c : ℝ) * ((c : ℝ) * (2 : ℝ) ^ K * Real.logb 2 ((c : ℝ) * (2 : ℝ) ^ K)) ≤
        (c : ℝ) ^ 2 * (2 : ℝ) ^ K * (c + K) := by
      have h1 : (c : ℝ) * ((c : ℝ) * (2 : ℝ) ^ K * Real.logb 2 ((c : ℝ) * (2 : ℝ) ^ K)) =
          (c : ℝ) ^ 2 * (2 : ℝ) ^ K * Real.logb 2 ((c : ℝ) * (2 : ℝ) ^ K) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlog_prod (by positivity)
    have hK_nn : (0 : ℝ) ≤ K := by positivity
    have hc_nn : (0 : ℝ) ≤ c := by positivity
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
    have hc_le : (c : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ K := le_mul_of_one_le_right hc_nn hpow_pos
    have h1_le : (c : ℝ) ^ 2 * (c + K) ≤ ((c : ℝ) ^ 2 + (c : ℝ) ^ 2 * c) * (K + 1) := by
      linarith [show (0 : ℝ) ≤ (c : ℝ) ^ 2 * c * K + (c : ℝ) ^ 2 by positivity]
    have h2_le : 2 * (c : ℝ) ≤ (2 * c + 1) * (K + 1) := by nlinarith [hc_nn, hK_nn]
    have hmul1 : (c : ℝ) ^ 2 * (c + K) * (2 : ℝ) ^ K ≤
        ((c : ℝ) ^ 2 + (c : ℝ) ^ 2 * c) * (K + 1) * (2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right h1_le h2_nn
    have hmul2 : 2 * (c : ℝ) * (2 : ℝ) ^ K ≤ (2 * c + 1) * (K + 1) * (2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right h2_le h2_nn
    have hlt_sq : ((c : ℝ) ^ 2 + (c : ℝ) ^ 2 * c + c + c + 1) * (K + 1) * (2 : ℝ) ^ K <
        ((2 : ℝ) ^ K) ^ 2 := by
      have hmul3 := mul_lt_mul_of_pos_right hpow_ge (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)
      simpa [sq] using hmul3
    linarith [h, hmul, hc_le, hmul1, hmul2, hlt_sq]

end DehnAsymptotics

end PaperLib.FreeMonoid
