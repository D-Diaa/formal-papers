/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TermRewriting.AbstractRewriting
public import Mathlib.Order.FixedPoints

/-!
# Random Descent, Diamond Consequences, Strong Bisimulation Transfer, and Coinductive Invariants

This module extends `PaperLib.Computability.TermRewriting.AbstractRewriting` inside
`namespace Relation` on universe-polymorphic carriers, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Additional `RelPow` algebra**: left-step splitting, additive concatenation decomposition, and
   normal-form absorption for exact-length reductions `RelPow r n a b`.
2. **Exact-length normal forms, random descent, and uniform normalization**: predicates
   `HasNormalFormN`, `HasRandomDescent`, and `IsUniformlyNormalizing`, together with step
   subtraction, strip property, Church–Rosser/local confluence, random descent, uniform
   normalization, and reduction-length bounds for `IsDiamond`.
3. **Strong bisimulation transfer and multi-step postponement**: one-step and multi-step simulation
   transfer, preservation of `wellFoundedPart (flip r)`, and multi-step postponement modulo a
   reflexive transitive strong bisimulation.
4. **Strong-normalization transfer, invariant subtypes, and coinductive safety**: equivalence
   between `wellFoundedPart (flip r)` and `IsStronglyNormalizing` / `TransGen`, simulation transfer,
   subtype invariance bridges, and the greatest coinductive safety invariant `CoindInvariant P r`
   via `OrderHom.gfp`.
5. **Non-vacuity and sharpness witnesses**: concrete finite separation witnesses on `Bool`, `Fin 3`,
   and `Fin 4`.

## Main definitions

* `Relation.HasNormalFormN`, `Relation.HasRandomDescent`, `Relation.IsUniformlyNormalizing`:
  exact-length normal forms, random descent, and uniform normalization.
* `Relation.invariantOp`, `Relation.CoindInvariant`: monotone safety-step operator on `Set α` and
  its greatest coinductive invariant via `OrderHom.gfp`.

## Main results

* `Relation.relPow_succ_iff`, `Relation.relPow_add`, `Relation.IsNormalForm.eq_of_relPow`,
  `Relation.IsNormalForm.zero_of_relPow`: exact-length `RelPow` splitting and normal-form
  absorption.
* `Relation.IsDiamond.relPow_sub_one`, `Relation.IsDiamond.step_reflTransGen`,
  `Relation.IsDiamond.isChurchRosser`, `Relation.IsDiamond.isLocallyConfluent`,
  `Relation.IsDiamond.hasRandomDescent`, `Relation.IsDiamond.acc_converse_of_hasNormalFormN`,
  `Relation.IsDiamond.isUniformlyNormalizing`, `Relation.IsDiamond.length_le_of_hasNormalFormN`:
  diamond consequences, random descent, uniform normalization, and reduction-length bounds.
* `Relation.IsStrongBisimulation.step_left`, `Relation.IsStrongBisimulation.step_right`,
  `Relation.IsStrongBisimulation.reflTransGen_left`,
  `Relation.IsStrongBisimulation.reflTransGen_right`,
  `Relation.IsStrongBisimulation.acc_converse_left`,
  `Relation.IsStrongBisimulation.acc_converse_right`,
  `Relation.IsStrongBisimulation.wellFoundedPart_iff`,
  `Relation.IsStrongBisimulation.postpone_reflTransGen`: strong bisimulation transfer and
  multi-step postponement.
* `Relation.mem_wellFoundedPart_flip_iff_isStronglyNormalizing`,
  `Relation.wellFoundedPart_flip_iff_forall`, `Relation.wellFoundedPart_flip_iff_transGen`,
  `Relation.wellFoundedPart_flip_of_sim`, `Relation.isDiamond_subtype_of`,
  `Relation.isLocallyConfluent_subtype_of`, `Relation.wellFoundedPart_flip_subtype_iff`,
  `Relation.isTerminating_subtype_of_forall_mem`: strong-normalization transfer and subtype
  invariance bridges.
* `Relation.coindInvariant_eq_invariantOp`, `Relation.mem_coindInvariant_iff`,
  `Relation.coindInvariant_iff_forall_reflTransGen`, `Relation.coindInvariant_coind`,
  `Relation.coindInvariant_step`: fixed-point unfolding, coinduction, and reachability
  characterization for `Relation.CoindInvariant`.
* `Relation.exists_isDiamond_uniformlyNormalizing_hasRandomDescent_fin4`,
  `Relation.exists_isLocallyConfluent_not_hasRandomDescent_fin4`,
  `Relation.exists_not_isUniformlyNormalizing_bool`,
  `Relation.exists_isStrongBisimulation_fin3`, `Relation.exists_coindInvariant_fin3`: finite
  non-vacuity and sharpness witnesses.

## References

* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics **103**, North-Holland Publishing Co., Amsterdam, 1984,
  Ch. 3 (§3.1) and Ch. 11, ISBN 0-444-87508-5.
* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, Cambridge,
  1998, Ch. 2.
* Terese (M. Bezem, J. W. Klop, and R. de Vrijer, eds.), *Term Rewriting Systems*, Cambridge Tracts
  in Theoretical Computer Science **55**, Cambridge University Press, Cambridge, 2003, Ch. 1.
* D. Sangiorgi, *Introduction to Bisimulation and Coinduction*, Cambridge University Press,
  Cambridge, 2011, Ch. 1–2.
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific Journal of
  Mathematics **5** (1955), 285–309.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, Ch. 8, ISBN 0-521-78451-4, doi:10.1017/CBO9780511809088.

## Tags

abstract rewriting, diamond property, random descent, uniform normalization, strong bisimulation,
coinductive invariant
-/

public section

namespace Relation

universe u v

/-! ### Additional algebra for step-indexed reductions -/

section RelPowExtra

variable {α : Type u}

/-- Left-step decomposition of `(n + 1)`-step reduction. -/
theorem relPow_succ_iff {r : α → α → Prop} {n : ℕ} {a c : α} :
    RelPow r (n + 1) a c ↔ ∃ b, r a b ∧ RelPow r n b c := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hab, hbc⟩ ↦ .succ hab hbc⟩
  cases h with
  | succ hab hbc => exact ⟨_, hab, hbc⟩

/-- Splitting an `(m + n)`-step reduction into an `m`-step prefix and an `n`-step suffix. -/
theorem relPow_add {r : α → α → Prop} {m n : ℕ} {a c : α} :
    RelPow r (m + n) a c ↔ ∃ b, RelPow r m a b ∧ RelPow r n b c := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hab, hbc⟩ ↦ hab.trans hbc⟩
  induction m generalizing a with
  | zero => rw [Nat.zero_add] at h; exact ⟨a, .zero a, h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    rcases relPow_succ_iff.mp h with ⟨a₁, haa₁, ha₁c⟩
    rcases ih ha₁c with ⟨b, ha₁b, hbc⟩
    exact ⟨b, .succ haa₁ ha₁b, hbc⟩

/-- A normal form admits only `a = b` under `RelPow r n a b`. -/
theorem IsNormalForm.eq_of_relPow {r : α → α → Prop} {n : ℕ} {a b : α}
    (hna : IsNormalForm r a) (hab : RelPow r n a b) : a = b :=
  (hab.eq_of_isNormalForm hna).2

/-- Any `n`-step reduction starting from a normal form has length `n = 0`. -/
theorem IsNormalForm.zero_of_relPow {r : α → α → Prop} {n : ℕ} {a b : α}
    (hna : IsNormalForm r a) (hab : RelPow r n a b) : n = 0 :=
  (hab.eq_of_isNormalForm hna).1

end RelPowExtra

/-! ### Random descent and diamond consequences -/

section DiamondAndDescent

variable {α : Type u}

/-- `HasNormalFormN r n a b` holds when `a` reduces to normal form `b` in exactly `n` steps. -/
def HasNormalFormN (r : α → α → Prop) (n : ℕ) (a b : α) : Prop :=
  RelPow r n a b ∧ IsNormalForm r b

/-- Definitional expansion of `Relation.HasNormalFormN`. -/
theorem hasNormalFormN_def (r : α → α → Prop) (n : ℕ) (a b : α) :
    HasNormalFormN r n a b = (RelPow r n a b ∧ IsNormalForm r b) := by
  rfl

/-- Characterization of `Relation.HasNormalFormN`. -/
@[simp, grind =]
theorem hasNormalFormN_iff {r : α → α → Prop} {n : ℕ} {a b : α} :
    HasNormalFormN r n a b ↔ RelPow r n a b ∧ IsNormalForm r b := by
  rfl

/-- A reduction relation `r` has random descent (`HasRandomDescent r`) if every two normal-form
reductions from the same starting term reach the same normal form in the exact same number of
steps. -/
def HasRandomDescent (r : α → α → Prop) : Prop :=
  ∀ a b c m n, HasNormalFormN r m a b → HasNormalFormN r n a c → m = n ∧ b = c

/-- Definitional expansion of `Relation.HasRandomDescent`. -/
theorem hasRandomDescent_def (r : α → α → Prop) :
    HasRandomDescent r =
      (∀ a b c m n, HasNormalFormN r m a b → HasNormalFormN r n a c → m = n ∧ b = c) := by
  rfl

/-- Characterization of `Relation.HasRandomDescent`. -/
@[simp, grind =]
theorem hasRandomDescent_iff {r : α → α → Prop} :
    HasRandomDescent r ↔
      ∀ a b c m n, HasNormalFormN r m a b → HasNormalFormN r n a c → m = n ∧ b = c := by
  rfl

/-- A reduction relation `r` is uniformly normalizing (`IsUniformlyNormalizing r`) if every
weakly normalizing term `a` (one admitting a normal form) is strongly normalizing, i.e.,
`a ∈ wellFoundedPart (flip r)`. -/
def IsUniformlyNormalizing (r : α → α → Prop) : Prop :=
  ∀ a, (∃ b, HasNormalForm r a b) → a ∈ wellFoundedPart (flip r)

/-- Definitional expansion of `Relation.IsUniformlyNormalizing`. -/
theorem isUniformlyNormalizing_def (r : α → α → Prop) :
    IsUniformlyNormalizing r =
      (∀ a, (∃ b, HasNormalForm r a b) → a ∈ wellFoundedPart (flip r)) := by
  rfl

/-- Characterization of `Relation.IsUniformlyNormalizing`. -/
@[simp, grind =]
theorem isUniformlyNormalizing_iff {r : α → α → Prop} :
    IsUniformlyNormalizing r ↔
      ∀ a, (∃ b, HasNormalForm r a b) → a ∈ wellFoundedPart (flip r) := by
  rfl

/-- In a diamond relation, any one-step reduct `z` of `x` can still reach a normal form `y` in
one fewer step than a given `k`-step reduction `x →^k y`. -/
theorem IsDiamond.relPow_sub_one {r : α → α → Prop} (hD : IsDiamond r) {k : ℕ} {x y z : α}
    (hxy : RelPow r k x y) (hy : IsNormalForm r y) (hxz : r x z) :
    1 ≤ k ∧ RelPow r (k - 1) z y :=
  hD.relPow_pred_of_step_of_isNormalForm hxz hxy hy

/-- Strip step for the diamond property: a one-step reduct `b` and a multi-step reduct `c`
of `a` join at some `d` via `ReflTransGen r b d` and `r c d ∨ c = d`. -/
theorem IsDiamond.step_reflTransGen {r : α → α → Prop} (hD : IsDiamond r) {a b c : α}
    (hab : r a b) (hac : ReflTransGen r a c) :
    ∃ d, ReflTransGen r b d ∧ (r c d ∨ c = d) := by
  rcases reflTransGen_iff_exists_relPow.mp hac with ⟨n, hpow⟩
  rcases hD.strip_relPow hab hpow with ⟨d, ⟨hbd, hcd⟩ | ⟨_, hbd, rfl⟩⟩
  · exact ⟨d, hbd.reflTransGen, Or.inl hcd⟩
  · exact ⟨c, hbd.reflTransGen, Or.inr rfl⟩

/-- Every diamond relation satisfies the Church–Rosser property. -/
theorem IsDiamond.isChurchRosser {r : α → α → Prop} (hD : IsDiamond r) : IsChurchRosser r :=
  hD.isConfluent.isChurchRosser

/-- Every diamond relation is locally confluent. -/
theorem IsDiamond.isLocallyConfluent {r : α → α → Prop} (hD : IsDiamond r) :
    IsLocallyConfluent r :=
  hD.isSemiConfluent.isLocallyConfluent

/-- Every diamond relation satisfies random descent: both the normal form and the reduction
length to it are uniquely determined. -/
theorem IsDiamond.hasRandomDescent {r : α → α → Prop} (hD : IsDiamond r) :
    HasRandomDescent r := by
  intro a b c m n hm hn
  have hbc : b = c := normalForm_unique_of_isConfluent hD.isConfluent
    ⟨hm.1.reflTransGen, hm.2⟩ ⟨hn.1.reflTransGen, hn.2⟩
  subst hbc
  exact ⟨hD.length_eq_of_isNormalForm hm.1 hn.1 hm.2, rfl⟩

/-- Characterization of `a ∈ wellFoundedPart (flip r)` as `IsStronglyNormalizing r a`. -/
theorem mem_wellFoundedPart_flip_iff_isStronglyNormalizing {r : α → α → Prop} {a : α} :
    a ∈ wellFoundedPart (flip r) ↔ IsStronglyNormalizing r a := by
  rw [mem_wellFoundedPart_iff, isStronglyNormalizing_iff]
  rfl

/-- In a diamond relation, any term admitting a normal form in `n` steps is strongly
normalizing (`a ∈ wellFoundedPart (flip r)`). -/
theorem IsDiamond.acc_converse_of_hasNormalFormN {r : α → α → Prop} (hD : IsDiamond r)
    {n : ℕ} {a b : α} (h : HasNormalFormN r n a b) : a ∈ wellFoundedPart (flip r) :=
  mem_wellFoundedPart_flip_iff_isStronglyNormalizing.mpr
    (hD.isStronglyNormalizing_of_relPow_isNormalForm h.1 h.2)

/-- Every diamond relation is uniformly normalizing. -/
theorem IsDiamond.isUniformlyNormalizing {r : α → α → Prop} (hD : IsDiamond r) :
    IsUniformlyNormalizing r := by
  intro a ⟨b, hab, hnb⟩
  exact mem_wellFoundedPart_flip_iff_isStronglyNormalizing.mpr
    (hD.isWeaklyNormalizing_iff_isStronglyNormalizing.mp
      (isWeaklyNormalizing_iff.mpr ⟨b, hab, hnb⟩))

/-- In a diamond relation, any `k`-step reduction from `a` to `c` has length `k ≤ m` and extends
to any `m`-step normal form `b` of `a` in `m - k` steps. -/
theorem IsDiamond.length_le_of_hasNormalFormN {r : α → α → Prop} (hD : IsDiamond r)
    {m k : ℕ} {a b c : α} (hm : HasNormalFormN r m a b) (hk : RelPow r k a c) :
    k ≤ m ∧ RelPow r (m - k) c b := by
  induction k generalizing m a with
  | zero =>
    have hac : a = c := relPow_zero_iff.mp hk
    subst hac
    exact ⟨Nat.zero_le m, by simpa only [Nat.sub_zero] using hm.1⟩
  | succ j ih =>
    rcases relPow_succ_iff.mp hk with ⟨x, hax, hxc⟩
    rcases hD.relPow_sub_one hm.1 hm.2 hax with ⟨hm1, hxb⟩
    rcases ih ⟨hxb, hm.2⟩ hxc with ⟨hjm, hcb⟩
    refine ⟨by omega, ?_⟩
    rw [← Nat.sub_add_eq, Nat.add_comm 1 j] at hcb
    exact hcb

end DiamondAndDescent

/-! ### Strong bisimulation transfer and postponement -/

section StrongBisimulationTransfer

variable {α : Type u}

/-- Left-to-right one-step transfer of a strong bisimulation `IsStrongBisimulation s r`. -/
theorem IsStrongBisimulation.step_left {s r : α → α → Prop} (h : IsStrongBisimulation s r)
    {a b a' : α} (hs : s a b) (hr : r a a') : ∃ b', r b b' ∧ s a' b' :=
  (isStrongBisimulation_iff.mp h).1 a b a' hs hr

/-- Right-to-left one-step transfer of a strong bisimulation `IsStrongBisimulation s r`. -/
theorem IsStrongBisimulation.step_right {s r : α → α → Prop} (h : IsStrongBisimulation s r)
    {a b b' : α} (hs : s a b) (hr : r b b') : ∃ a', r a a' ∧ s a' b' :=
  (isStrongBisimulation_iff.mp h).2 a b b' hs hr

/-- Left-to-right multi-step lifting of a strong bisimulation to `ReflTransGen r`. -/
theorem IsStrongBisimulation.reflTransGen_left {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) {a b a' : α} (hs : s a b) (hr : ReflTransGen r a a') :
    ∃ b', ReflTransGen r b b' ∧ s a' b' := by
  rcases reflTransGen_iff_exists_relPow.mp hr with ⟨k, hk⟩
  rcases h.relPow_left hs hk with ⟨b', hbb', hs'⟩
  exact ⟨b', hbb'.reflTransGen, hs'⟩

/-- Right-to-left multi-step lifting of a strong bisimulation to `ReflTransGen r`. -/
theorem IsStrongBisimulation.reflTransGen_right {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) {a b b' : α} (hs : s a b) (hr : ReflTransGen r b b') :
    ∃ a', ReflTransGen r a a' ∧ s a' b' := by
  rcases reflTransGen_iff_exists_relPow.mp hr with ⟨k, hk⟩
  rcases h.relPow_right hs hk with ⟨a', haa', hs'⟩
  exact ⟨a', haa'.reflTransGen, hs'⟩

private lemma IsStrongBisimulation.flip_rel {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) : IsStrongBisimulation (fun x y ↦ s y x) r :=
  isStrongBisimulation_iff.mpr
    ⟨fun _ _ _ hxy hr ↦ h.step_right hxy hr, fun _ _ _ hxy hr ↦ h.step_left hxy hr⟩

/-- Strong bisimulation preserves `wellFoundedPart (flip r)` from left to right. -/
theorem IsStrongBisimulation.acc_converse_left {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) {a b : α} (hs : s a b) (ha : a ∈ wellFoundedPart (flip r)) :
    b ∈ wellFoundedPart (flip r) := by
  have hmain : ∀ x, Acc (flip r) x → ∀ y, s x y → Acc (flip r) y := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro y hxy
      refine Acc.intro y fun d hyd ↦ ?_
      rcases h.step_right hxy hyd with ⟨c, hxc, hcd⟩
      exact ih c hxc d hcd
  exact mem_wellFoundedPart_iff.mpr (hmain a (mem_wellFoundedPart_iff.mp ha) b hs)

/-- Strong bisimulation preserves `wellFoundedPart (flip r)` from right to left. -/
theorem IsStrongBisimulation.acc_converse_right {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) {a b : α} (hs : s a b) (hb : b ∈ wellFoundedPart (flip r)) :
    a ∈ wellFoundedPart (flip r) :=
  h.flip_rel.acc_converse_left hs hb

/-- Two strongly bisimilar elements lie in `wellFoundedPart (flip r)` simultaneously. -/
theorem IsStrongBisimulation.wellFoundedPart_iff {s r : α → α → Prop}
    (h : IsStrongBisimulation s r) {a b : α} (hs : s a b) :
    a ∈ wellFoundedPart (flip r) ↔ b ∈ wellFoundedPart (flip r) :=
  ⟨h.acc_converse_left hs, h.acc_converse_right hs⟩

/-- Multi-step postponement modulo a reflexive transitive strong bisimulation `s` for `r`. -/
theorem IsStrongBisimulation.postpone_reflTransGen {s r : α → α → Prop}
    (hrefl : ∀ a, s a a) (htrans : ∀ a b c, s a b → s b c → s a c)
    (h : IsStrongBisimulation s r) {a b : α}
    (hab : ReflTransGen (fun x y ↦ ∃ u v, s x u ∧ r u v ∧ s v y) a b) :
    ∃ c, ReflTransGen r a c ∧ s c b := by
  rcases reflTransGen_iff_exists_relPow.mp hab with ⟨k, hk⟩
  rcases h.postpone_relPow hrefl htrans hk with ⟨c, hac, hcb⟩
  exact ⟨c, hac.reflTransGen, hcb⟩

end StrongBisimulationTransfer

/-! ### Strong-normalization transfer, invariant subtypes, and coinductive invariants -/

section NormalizationTransferAndCoinduction

variable {α : Type u} {β : Type v}

/-- One-step characterization of `wellFoundedPart (flip r)`. -/
theorem wellFoundedPart_flip_iff_forall {r : α → α → Prop} {a : α} :
    a ∈ wellFoundedPart (flip r) ↔ ∀ b, r a b → b ∈ wellFoundedPart (flip r) :=
  mem_wellFoundedPart_iff_forall

/-- Equivalence between strong normalization of `r` and `TransGen r` at any element `a`. -/
theorem wellFoundedPart_flip_iff_transGen {r : α → α → Prop} {a : α} :
    a ∈ wellFoundedPart (flip r) ↔ a ∈ wellFoundedPart (flip (TransGen r)) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hclaim : ∀ x, Acc (flip r) x →
        ∀ y, TransGen r x y → Acc (flip (TransGen r)) y := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro y hxy
        rcases TransGen.head'_iff.mp hxy with ⟨c, hxc, hcy⟩
        rcases ReflTransGen.cases_head hcy with rfl | ⟨d, hcd, hdy⟩
        · exact Acc.intro c fun w hcw ↦ ih c hxc w hcw
        · exact ih c hxc y (TransGen.head' hcd hdy)
    exact mem_wellFoundedPart_iff.mpr
      (Acc.intro a fun y hay ↦ hclaim a (mem_wellFoundedPart_iff.mp ha) y hay)
  · exact wellFoundedPart_anti (r := flip r) (r' := flip (TransGen r))
      (fun _ _ h ↦ TransGen.single h) ha

/-- Transfer of strong normalization along a `TransGen`-simulation `f : α → β`. -/
theorem wellFoundedPart_flip_of_sim {r₁ : α → α → Prop} {r₂ : β → β → Prop} (f : α → β)
    (hsim : ∀ x y, r₁ x y → TransGen r₂ (f x) (f y)) {a : α}
    (ha : f a ∈ wellFoundedPart (flip r₂)) : a ∈ wellFoundedPart (flip r₁) := by
  have hacc : Acc (flip (TransGen r₂)) (f a) :=
    mem_wellFoundedPart_iff.mp (wellFoundedPart_flip_iff_transGen.mp ha)
  exact mem_wellFoundedPart_iff.mpr
    (Subrelation.accessible (fun {y x} hxy ↦ hsim x y hxy) (InvImage.accessible f hacc))

private theorem mem_of_reflTransGen_of_inv {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) {a b : α} (ha : a ∈ S) (hab : ReflTransGen r a b) :
    b ∈ S := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact hS ih hbc

private theorem reflTransGen_subtype_of_mem {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hab : ReflTransGen r a b) :
    ReflTransGen (fun x y : S ↦ r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | refl => exact .refl
  | @tail c d hac hcd ih =>
    have hc : c ∈ S := mem_of_reflTransGen_of_inv hS ha hac
    exact (ih hc).tail hcd

/-- Restriction of a diamond relation to an `r`-invariant subset `S` retains the diamond
property. -/
theorem isDiamond_subtype_of {r : α → α → Prop} (hD : IsDiamond r) {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) : IsDiamond (fun x y : S ↦ r x.1 y.1) := by
  rw [isDiamond_iff]
  intro a b c hab hac
  rcases isDiamond_iff.mp hD a.1 b.1 c.1 hab hac with hbc | ⟨d, hbd, hcd⟩
  · exact Or.inl (Subtype.ext hbc)
  · exact Or.inr ⟨⟨d, hS b.2 hbd⟩, hbd, hcd⟩

/-- Restriction of a locally confluent relation to an `r`-invariant subset `S` remains locally
confluent. -/
theorem isLocallyConfluent_subtype_of {r : α → α → Prop} (hloc : IsLocallyConfluent r)
    {S : Set α} (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) :
    IsLocallyConfluent (fun x y : S ↦ r x.1 y.1) := by
  intro a b c hab hac
  rcases hloc a.1 b.1 c.1 hab hac with ⟨d, hbd, hcd⟩
  have hd : d ∈ S := mem_of_reflTransGen_of_inv hS b.2 hbd
  exact ⟨⟨d, hd⟩, reflTransGen_subtype_of_mem hS b.2 hd hbd,
    reflTransGen_subtype_of_mem hS c.2 hd hcd⟩

/-- Accessibility of `flip r` at `a : S` agrees with accessibility in the subtype restriction
whenever `S` is `r`-invariant. -/
theorem wellFoundedPart_flip_subtype_iff {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) {a : S} :
    a.1 ∈ wellFoundedPart (flip r) ↔
      a ∈ wellFoundedPart (flip fun x y : S ↦ r x.1 y.1) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · exact mem_wellFoundedPart_iff.mpr
      (InvImage.accessible Subtype.val (mem_wellFoundedPart_iff.mp ha))
  · have hmain : ∀ x : S, Acc (flip fun u v : S ↦ r u.1 v.1) x → Acc (flip r) x.1 := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        refine Acc.intro x.1 fun y hxy ↦ ?_
        exact ih ⟨y, hS x.2 hxy⟩ hxy
    exact mem_wellFoundedPart_iff.mpr (hmain a (mem_wellFoundedPart_iff.mp ha))

/-- If every element of `S` lies in `wellFoundedPart (flip r)`, then the restriction of `r` to `S`
is terminating. -/
theorem isTerminating_subtype_of_forall_mem {r : α → α → Prop} {S : Set α}
    (hWF : ∀ a ∈ S, a ∈ wellFoundedPart (flip r)) :
    IsTerminating (fun x y : S ↦ r x.1 y.1) :=
  WellFounded.intro fun a ↦ InvImage.accessible Subtype.val
    (mem_wellFoundedPart_iff.mp (hWF a.1 a.2))

/-- Monotone safety-step operator on `Set α` whose greatest fixed point captures all states whose
reachable `r`-reducts satisfy `P`. -/
def invariantOp (P : α → Prop) (r : α → α → Prop) : Set α →o Set α where
  toFun S := {a | P a ∧ ∀ b, r a b → b ∈ S}
  monotone' _ _ hST _ h := ⟨h.1, fun b hab ↦ hST (h.2 b hab)⟩

/-- Definitional expansion of `Relation.invariantOp`. -/
theorem invariantOp_def (P : α → Prop) (r : α → α → Prop) :
    invariantOp P r =
      ⟨fun S ↦ {a | P a ∧ ∀ b, r a b → b ∈ S},
        fun _ _ hST _ h ↦ ⟨h.1, fun b hab ↦ hST (h.2 b hab)⟩⟩ := by
  rfl

/-- Application formula for `Relation.invariantOp`. -/
theorem invariantOp_apply (P : α → Prop) (r : α → α → Prop) (S : Set α) :
    invariantOp P r S = {a | P a ∧ ∀ b, r a b → b ∈ S} := by
  rfl

/-- Membership characterization of `Relation.invariantOp`. -/
@[simp, grind =]
theorem mem_invariantOp_iff {P : α → Prop} {r : α → α → Prop} {S : Set α} {a : α} :
    a ∈ invariantOp P r S ↔ P a ∧ ∀ b, r a b → b ∈ S := by
  rfl

/-- The greatest coinductive `P`-invariant for `r`, defined via `OrderHom.gfp`. -/
def CoindInvariant (P : α → Prop) (r : α → α → Prop) : Set α :=
  (invariantOp P r).gfp

/-- Definitional expansion of `Relation.CoindInvariant`. -/
theorem coindInvariant_def (P : α → Prop) (r : α → α → Prop) :
    CoindInvariant P r = (invariantOp P r).gfp := by
  rfl

/-- Fixed-point equation for `Relation.CoindInvariant`. -/
theorem coindInvariant_eq_invariantOp (P : α → Prop) (r : α → α → Prop) :
    invariantOp P r (CoindInvariant P r) = CoindInvariant P r :=
  (invariantOp P r).map_gfp

/-- One-step unfolding of membership in `Relation.CoindInvariant`. -/
theorem mem_coindInvariant_iff {P : α → Prop} {r : α → α → Prop} {a : α} :
    a ∈ CoindInvariant P r ↔ P a ∧ ∀ b, r a b → b ∈ CoindInvariant P r := by
  nth_rw 1 [← coindInvariant_eq_invariantOp P r]
  rw [mem_invariantOp_iff]

/-- Coinduction principle for `Relation.CoindInvariant`: any `r`-closed subset contained in `P`
is contained in `CoindInvariant P r`. -/
theorem coindInvariant_coind {P : α → Prop} {r : α → α → Prop} {Q : Set α}
    (hP : ∀ a ∈ Q, P a) (hstep : ∀ a b, a ∈ Q → r a b → b ∈ Q) :
    Q ⊆ CoindInvariant P r :=
  (invariantOp P r).le_gfp fun a ha ↦ ⟨hP a ha, fun b hab ↦ hstep a b ha hab⟩

/-- Step invariance of `Relation.CoindInvariant`: any one-step reduct of a member remains in
`CoindInvariant P r`. -/
theorem coindInvariant_step {P : α → Prop} {r : α → α → Prop} {a b : α}
    (ha : a ∈ CoindInvariant P r) (hab : r a b) : b ∈ CoindInvariant P r :=
  (mem_coindInvariant_iff.mp ha).2 b hab

/-- Characterization of `Relation.CoindInvariant P r` as the set of states all of whose
multi-step `r`-reducts satisfy `P`. -/
theorem coindInvariant_iff_forall_reflTransGen {P : α → Prop} {r : α → α → Prop} {a : α} :
    a ∈ CoindInvariant P r ↔ ∀ b, ReflTransGen r a b → P b := by
  refine ⟨fun ha b hab ↦ ?_, fun ha ↦ ?_⟩
  · have hmem : ∀ {x y : α}, ReflTransGen r x y → x ∈ CoindInvariant P r →
        y ∈ CoindInvariant P r := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | tail _ hbc ih => exact coindInvariant_step ih hbc
    exact (mem_coindInvariant_iff.mp (hmem hab ha)).1
  · let Q : Set α := {x | ∀ b, ReflTransGen r x b → P b}
    have hsub : Q ⊆ CoindInvariant P r :=
      coindInvariant_coind (fun x hx ↦ hx x .refl)
        (fun x y hx hxy b hyb ↦ hx b (.head hxy hyb))
    exact hsub ha

end NormalizationTransferAndCoinduction

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 4`: the diamond `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`
has genuine branching, satisfies `IsDiamond`, is uniformly normalizing, and satisfies random
descent. -/
theorem exists_isDiamond_uniformlyNormalizing_hasRandomDescent_fin4 :
    ∃ r : Fin 4 → Fin 4 → Prop,
      (∃ a b c, b ≠ c ∧ r a b ∧ r a c) ∧
        IsDiamond r ∧ IsUniformlyNormalizing r ∧ HasRandomDescent r := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦
    (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)
  have hD : IsDiamond r := by
    rw [isDiamond_iff]
    intro a b c hab hac
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
      rcases hac with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      try exact absurd h0 (by decide)
    · rcases h1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨3, Or.inr ⟨Or.inl rfl, rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩⟩
    · rcases h1 with rfl | rfl
      · exact Or.inr ⟨3, Or.inr ⟨Or.inr rfl, rfl⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩
      · exact Or.inl rfl
    · exact Or.inl h1.symm
    · exact Or.inl h1.symm
  exact ⟨r, ⟨0, 1, 2, by decide, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩,
    hD, hD.isUniformlyNormalizing, hD.hasRandomDescent⟩

/-- Sharpness witness on `Fin 4`: the relation `0 → 1`, `1 → 2`, `2 → 3`, `0 → 3` is
locally confluent (in fact confluent and terminating) yet fails `HasRandomDescent` and
`IsDiamond`. -/
theorem exists_isLocallyConfluent_not_hasRandomDescent_fin4 :
    ∃ r : Fin 4 → Fin 4 → Prop,
      IsLocallyConfluent r ∧ ¬ HasRandomDescent r ∧ ¬ IsDiamond r := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦
    (x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  have h01 : r 0 1 := Or.inl ⟨rfl, Or.inl rfl⟩
  have h03 : r 0 3 := Or.inl ⟨rfl, Or.inr rfl⟩
  have h12 : r 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h23 : r 2 3 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hloc : IsLocallyConfluent r := by
    intro a b c hab hac
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hac with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      try exact absurd h0 (by decide)
    · rcases h1 with rfl | rfl
      · exact .refl r 1
      · exact ⟨3, .head h12 (.single h23), .refl⟩
    · rcases h1 with rfl | rfl
      · exact ⟨3, .refl, .head h12 (.single h23)⟩
      · exact .refl r 3
    · subst h1; exact .refl r 2
    · subst h1; exact .refl r 3
  have hn3 : IsNormalForm r 3 := fun _ h ↦ by
    rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ <;> revert h3 <;> decide
  have hnot : ¬ HasRandomDescent r := by
    intro hrd
    have h3 : HasNormalFormN r 3 0 3 := ⟨.succ h01 (.succ h12 (.single h23)), hn3⟩
    have h1 : HasNormalFormN r 1 0 3 := ⟨.single h03, hn3⟩
    have heq := (hrd 0 3 3 3 1 h3 h1).1
    omega
  exact ⟨r, hloc, hnot, fun hD ↦ hnot hD.hasRandomDescent⟩

/-- Negative sharpness witness on `Bool`: a relation where `true` admits normal form `false`
yet has a self-loop `true → true`, failing `IsUniformlyNormalizing`. -/
theorem exists_not_isUniformlyNormalizing_bool :
    ∃ r : Bool → Bool → Prop, ¬ IsUniformlyNormalizing r := by
  let r : Bool → Bool → Prop := fun x _ ↦ x = true
  have hn : IsNormalForm r false := fun _ h ↦ Bool.noConfusion h
  refine ⟨r, fun hun ↦ ?_⟩
  have hacc : Acc (flip r) true := mem_wellFoundedPart_iff.mp (hun true ⟨false, .single rfl, hn⟩)
  have hloop : ∀ b : Bool, Acc (flip r) b → b = true → False := by
    intro b hb; induction hb with | intro x _ ih => exact fun hx ↦ ih x hx hx
  exact hloop true hacc rfl

/-- Positive non-vacuity witness on `Fin 3`: a nontrivial strong bisimulation equivalence `e`
identifying `0` and `1` with steps `0 → 2`, `1 → 2` preserves membership in
`wellFoundedPart (flip r)`. -/
theorem exists_isStrongBisimulation_fin3 :
    ∃ (e r : Fin 3 → Fin 3 → Prop),
      (∃ a b, a ≠ b ∧ e a b) ∧ (∃ a b, r a b) ∧
        IsStrongBisimulation e r ∧
        0 ∈ wellFoundedPart (flip r) ∧ 1 ∈ wellFoundedPart (flip r) := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 0 ∨ x = 1) ∧ y = 2
  let e : Fin 3 → Fin 3 → Prop := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  have hbisim : IsStrongBisimulation e r := by
    rw [isStrongBisimulation_iff]
    refine ⟨?_, ?_⟩
    · intro a b a' hab haa'
      rcases haa' with ⟨ha01, rfl⟩
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2, ⟨ha01, rfl⟩, Or.inl rfl⟩
      · exact ⟨2, ⟨Or.inr rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨2, ⟨Or.inl rfl, rfl⟩, Or.inl rfl⟩
    · intro a b b' hab hbb'
      rcases hbb' with ⟨hb01, rfl⟩
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2, ⟨hb01, rfl⟩, Or.inl rfl⟩
      · exact ⟨2, ⟨Or.inl rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨2, ⟨Or.inr rfl, rfl⟩, Or.inl rfl⟩
  have hn2 : IsNormalForm r 2 := fun _ ⟨h2, _⟩ ↦ by rcases h2 with h | h <;> revert h <;> decide
  have h0 : (0 : Fin 3) ∈ wellFoundedPart (flip r) :=
    mem_wellFoundedPart_iff.mpr (Acc.intro 0 fun y ⟨_, hy⟩ ↦
      hy ▸ mem_wellFoundedPart_iff.mpr (Acc.intro 2 fun z hz ↦ False.elim (hn2 z hz)))
  exact ⟨e, r, ⟨0, 1, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 2, Or.inl rfl, rfl⟩, hbisim, h0, hbisim.acc_converse_left (Or.inr (Or.inl ⟨rfl, rfl⟩)) h0⟩

/-- Non-vacuity and strictness witness on `Fin 3` for `CoindInvariant`: under `0 → 0`, `1 → 2`
and `P x ↔ x ≠ 2`, `0` belongs to `CoindInvariant P r` whereas `1` satisfies `P 1` yet fails
`CoindInvariant P r`. -/
theorem exists_coindInvariant_fin3 :
    ∃ (P : Fin 3 → Prop) (r : Fin 3 → Fin 3 → Prop),
      0 ∈ CoindInvariant P r ∧ P 1 ∧ 1 ∉ CoindInvariant P r ∧ 2 ∉ CoindInvariant P r := by
  let P : Fin 3 → Prop := fun x ↦ x ≠ 2
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2)
  have h0 : (0 : Fin 3) ∈ CoindInvariant P r := by
    refine coindInvariant_coind (Q := ({0} : Set (Fin 3))) ?_ ?_ (Set.mem_singleton 0)
    · rintro x rfl; decide
    · rintro x y rfl hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact Set.mem_singleton 0
      · exact absurd h1 (by decide)
  have h1not : (1 : Fin 3) ∉ CoindInvariant P r := by
    intro h1
    have h2 : (2 : Fin 3) ∈ CoindInvariant P r := coindInvariant_step h1 (Or.inr ⟨rfl, rfl⟩)
    exact (mem_coindInvariant_iff.mp h2).1 rfl
  have h2not : (2 : Fin 3) ∉ CoindInvariant P r :=
    fun h2 ↦ (mem_coindInvariant_iff.mp h2).1 rfl
  exact ⟨P, r, h0, by decide, h1not, h2not⟩

end Witnesses

end Relation
