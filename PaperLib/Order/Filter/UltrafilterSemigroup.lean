/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Topology.Algebra.CompactRightTopological
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.PNat.Prime

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth

/-!
# Ultrafilter Algebra, Compact Right-Topological Semigroups, and Center of $\beta\mathbb{N}_+$

This module extends arbitrary binary operations to ultrafilters (`Ultrafilter.extendOp`) and
develops the algebraic-topological structure of ultrafilter semigroups $(\beta M, \odot)$ under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bivariate operation extension**: `Ultrafilter.extendOp`, its membership, eventuality, and
   Fubini-product pushforward formulas, principal-ultrafilter evaluations, map compatibility, and
   left continuity (`Ultrafilter.continuous_extendOp_left`).
2. **Ultrafilter semigroup $(\beta M, \odot)$**: scoped instance registration
   (`scoped[Ultrafilter.Algebra]`) for Mathlib's `Ultrafilter.mul` and `Ultrafilter.semigroup`
   together with `IsRightTopologicalSemigroup (Ultrafilter M)`, alongside the explicit unbundled
   operation `Ultrafilter.mulOp` so downstream consumers may work either with explicit `mulOp` or
   with `*` under `open scoped Ultrafilter.Algebra`.
3. **Free ultrafilters and Ellis–Numakura idempotents**: preservation of `Ultrafilter.IsFree`
   under right multiplication in left-cancellative magmas and left multiplication in
   right-cancellative magmas, closedness and left-ideal closure of `{u | u.IsFree}`, existence of
   free idempotents (`Ultrafilter.exists_isFree_mulOp_idempotent`), and existence of minimal
   idempotents in `{u | u.IsFree}`.
4. **Hindman–Strauss Theorem 6.10**: greatest prime factor `PNat.maxPrimeFactor` on $\mathbb{N}_+$
   and the theorem that the algebraic center of $(\beta\mathbb{N}_+, \odot)$ consists precisely of
   the principal ultrafilters $\mathbb{N}_+$.

## Main definitions

- `Ultrafilter.extendOp`: extension of a binary operation `α → β → γ` to ultrafilters.
- `Ultrafilter.mulOp`: explicit unbundled ultrafilter multiplication extending `· * ·`.
- `Ultrafilter.Algebra.instIsRightTopologicalSemigroup`: compact Hausdorff right-topological
  semigroup structure on `Ultrafilter M` under `open scoped Ultrafilter.Algebra`.
- `PNat.maxPrimeFactor`: greatest prime factor on $\mathbb{N}_+$ (with value `1` at `1`).

## Main results

- `Ultrafilter.continuous_extendOp_left`, `Ultrafilter.mulOp_assoc`,
  `Ultrafilter.pure_mulOp_comm`, `Ultrafilter.continuous_mulOp_left`: continuity and semigroup
  laws for ultrafilter operation extensions.
- `Ultrafilter.isFree_mulOp_of_right`, `Ultrafilter.isFree_mulOp_of_left`,
  `Ultrafilter.isClosed_isFree`, `Ultrafilter.isLeftIdeal_isFree`,
  `Ultrafilter.exists_isFree_mulOp_idempotent`,
  `Ultrafilter.exists_isFree_isMinimalIdempotentElem`: free ultrafilter ideals and Ellis–Numakura
  idempotents.
- `Ultrafilter.exists_isFree_mulOp_ne_mulOp_comm`,
  `Ultrafilter.forall_mulOp_comm_iff_not_isFree`,
  `Ultrafilter.forall_mulOp_comm_iff_exists_pure`,
  `Ultrafilter.forall_mul_comm_iff_exists_pure`: Hindman–Strauss characterization of the center
  of $(\beta\mathbb{N}_+, \odot)$.

## References

- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Grundlehren der mathematischen
  Wissenschaften 211, Springer, Berlin, 1974, ISBN 3-540-06604-7,
  doi:10.1007/978-3-642-65780-1.
- R. Ellis, *Distal transformation groups*, Pacific J. Math. 8 (1958), 401–405,
  doi:10.2140/pjm.1958.8.401.
- N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification: Theory and
  Applications*, 2nd ed., De Gruyter, Berlin, 2012, ISBN 978-3-11-025835-6,
  doi:10.1515/9783110258356.
- K. Numakura, *On bicompact semigroups*, Math. J. Okayama Univ. 1 (1952), 99–108,
  doi:10.18926/mjou/33720.

## Tags

ultrafilter, Stone-Cech compactification, right-topological semigroup, Ellis-Numakura,
Hindman-Strauss, idempotent
-/

public section

open Filter Set Topology

namespace Ultrafilter

section ExtendOp

variable {α β γ δ : Type*}

/-- Extension of an arbitrary binary operation `op : α → β → γ` to ultrafilters
`p : Ultrafilter α` and `q : Ultrafilter β`, defined via
`A ∈ extendOp op p q ↔ {a | {b | op a b ∈ A} ∈ q} ∈ p`. -/
@[expose] def extendOp (op : α → β → γ) (p : Ultrafilter α) (q : Ultrafilter β) : Ultrafilter γ :=
  p.bind fun a ↦ q.map (op a)

/-- Definitional unfolding of `Ultrafilter.extendOp` in terms of `Ultrafilter.bind` and
`Ultrafilter.map`. -/
theorem extendOp_def (op : α → β → γ) (p : Ultrafilter α) (q : Ultrafilter β) :
    extendOp op p q = p.bind (fun a ↦ q.map (op a)) :=
  rfl

/-- Membership characterization for `Ultrafilter.extendOp`. -/
@[simp, grind =]
theorem mem_extendOp_iff {op : α → β → γ} {p : Ultrafilter α} {q : Ultrafilter β} {S : Set γ} :
    S ∈ extendOp op p q ↔ {a : α | {b : β | op a b ∈ S} ∈ q} ∈ p :=
  Iff.rfl

/-- Eventuality characterization for `Ultrafilter.extendOp`. -/
@[simp, grind =]
theorem eventually_extendOp {op : α → β → γ} {p : Ultrafilter α} {q : Ultrafilter β}
    {P : γ → Prop} :
    (∀ᶠ z in (extendOp op p q : Filter γ), P z) ↔
      ∀ᶠ a in (p : Filter α), ∀ᶠ b in (q : Filter β), P (op a b) :=
  Iff.rfl

/-- `Ultrafilter.extendOp` is the pushforward of the Fubini product `p.fubiniProd q` along
`Function.uncurry op`. -/
theorem extendOp_eq_map_fubiniProd (op : α → β → γ) (p : Ultrafilter α) (q : Ultrafilter β) :
    extendOp op p q = (p.fubiniProd q).map (Function.uncurry op) := by
  ext S
  rw [mem_extendOp_iff, Ultrafilter.mem_map, mem_fubiniProd_iff]
  rfl

/-- Evaluating `Ultrafilter.extendOp` at a left principal ultrafilter `pure a` pushes `q` forward
along `op a`. -/
@[simp, grind =]
theorem pure_extendOp (op : α → β → γ) (a : α) (q : Ultrafilter β) :
    extendOp op (pure a) q = q.map (op a) := by
  ext S
  rw [mem_extendOp_iff, Ultrafilter.mem_pure, Ultrafilter.mem_map]
  rfl

/-- Evaluating `Ultrafilter.extendOp` at a right principal ultrafilter `pure b` pushes `p` forward
along `fun a ↦ op a b`. -/
@[simp, grind =]
theorem extendOp_pure (op : α → β → γ) (p : Ultrafilter α) (b : β) :
    extendOp op p (pure b) = p.map (fun a ↦ op a b) := by
  ext S
  rw [mem_extendOp_iff, Ultrafilter.mem_map]
  simp only [Ultrafilter.mem_pure]
  rfl

/-- Pushing forward `extendOp op p q` along `f` agrees with `extendOp (fun a b ↦ f (op a b)) p q`.
-/
theorem map_extendOp (f : γ → δ) (op : α → β → γ) (p : Ultrafilter α) (q : Ultrafilter β) :
    (extendOp op p q).map f = extendOp (fun a b ↦ f (op a b)) p q := by
  ext S
  rw [Ultrafilter.mem_map, mem_extendOp_iff, mem_extendOp_iff]
  rfl

/-- Pushing forward the left factor `p` along `f` in `extendOp`. -/
theorem extendOp_map_left (op : β → γ → δ) (f : α → β) (p : Ultrafilter α) (q : Ultrafilter γ) :
    extendOp op (p.map f) q = extendOp (fun x c ↦ op (f x) c) p q := by
  ext S
  rw [mem_extendOp_iff, mem_extendOp_iff, Ultrafilter.mem_map]
  rfl

/-- Pushing forward the right factor `q` along `g` in `extendOp`. -/
theorem extendOp_map_right (op : α → γ → δ) (g : β → γ) (p : Ultrafilter α) (q : Ultrafilter β) :
    extendOp op p (q.map g) = extendOp (fun a y ↦ op a (g y)) p q := by
  ext S
  rw [mem_extendOp_iff, mem_extendOp_iff]
  simp only [Ultrafilter.mem_map]
  rfl

/-- For every fixed `q : Ultrafilter β`, the left-variable map `p ↦ extendOp op p q` is
continuous in the Stone–Čech topology on `Ultrafilter α`. -/
@[continuity, fun_prop]
theorem continuous_extendOp_left (op : α → β → γ) (q : Ultrafilter β) :
    Continuous (fun p : Ultrafilter α ↦ extendOp op p q) :=
  ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic {a : α | ∀ᶠ b in (q : Filter β), op a b ∈ s}

end ExtendOp

section ScopedAlgebra

namespace Algebra

attribute [scoped instance] Ultrafilter.mul Ultrafilter.semigroup

/-- For any semigroup `M`, `Ultrafilter M` equipped with Mathlib's `Ultrafilter.semigroup`
multiplication is a right topological semigroup. -/
scoped instance instIsRightTopologicalSemigroup {M : Type*} [Semigroup M] :
    IsRightTopologicalSemigroup (Ultrafilter M) where
  continuous_mul_right := Ultrafilter.continuous_mul_left

end Algebra

end ScopedAlgebra

section MulOp

/-- Explicit unbundled multiplication on `Ultrafilter M` extending `· * ·` on a multiplicative
carrier `M`, matching `p * q` under `open scoped Ultrafilter.Algebra`. -/
@[expose] def mulOp {M : Type*} [Mul M] (p q : Ultrafilter M) : Ultrafilter M :=
  extendOp (· * ·) p q

/-- Definitional unfolding of `Ultrafilter.mulOp` as `Ultrafilter.extendOp (· * ·)`. -/
theorem mulOp_def {M : Type*} [Mul M] (p q : Ultrafilter M) :
    mulOp p q = extendOp (· * ·) p q :=
  rfl

/-- Membership characterization for `Ultrafilter.mulOp`. -/
@[simp, grind =]
theorem mem_mulOp_iff {M : Type*} [Mul M] {p q : Ultrafilter M} {S : Set M} :
    S ∈ mulOp p q ↔ {a : M | {b : M | a * b ∈ S} ∈ q} ∈ p :=
  Iff.rfl

/-- Eventuality characterization for `Ultrafilter.mulOp`. -/
@[simp, grind =]
theorem eventually_mulOp {M : Type*} [Mul M] {p q : Ultrafilter M} {P : M → Prop} :
    (∀ᶠ z in (mulOp p q : Filter M), P z) ↔
      ∀ᶠ a in (p : Filter M), ∀ᶠ b in (q : Filter M), P (a * b) :=
  Iff.rfl

open scoped Ultrafilter.Algebra in
/-- Under `open scoped Ultrafilter.Algebra`, explicit `Ultrafilter.mulOp p q` agrees with `p * q`.
-/
theorem mulOp_eq_mul {M : Type*} [Mul M] (p q : Ultrafilter M) :
    mulOp p q = p * q :=
  Ultrafilter.coe_inj.mp <| Filter.ext' fun _ ↦
    eventually_mulOp.trans (Ultrafilter.eventually_mul p q _).symm

/-- Associativity of `Ultrafilter.mulOp` for any semigroup `M`. -/
theorem mulOp_assoc {M : Type*} [Semigroup M] (p q r : Ultrafilter M) :
    mulOp (mulOp p q) r = mulOp p (mulOp q r) := by
  ext S
  simp only [mem_mulOp_iff, Set.mem_ofPred_eq, mul_assoc]

/-- Left principal multiplication formula for `Ultrafilter.mulOp`. -/
@[simp, grind =]
theorem pure_mulOp {M : Type*} [Mul M] (a : M) (q : Ultrafilter M) :
    mulOp (pure a) q = q.map (a * ·) :=
  pure_extendOp (· * ·) a q

/-- Right principal multiplication formula for `Ultrafilter.mulOp`. -/
@[simp, grind =]
theorem mulOp_pure {M : Type*} [Mul M] (p : Ultrafilter M) (b : M) :
    mulOp p (pure b) = p.map (· * b) :=
  extendOp_pure (· * ·) p b

/-- In a commutative magma `M`, principal ultrafilters are central under `Ultrafilter.mulOp`. -/
theorem pure_mulOp_comm {M : Type*} [CommMagma M] (a : M) (q : Ultrafilter M) :
    mulOp (pure a) q = mulOp q (pure a) := by
  rw [pure_mulOp, mulOp_pure]
  ext S
  simp only [Ultrafilter.mem_map, mul_comm]

/-- Left-variable continuity of `Ultrafilter.mulOp`: for every fixed `q : Ultrafilter M`,
`p ↦ mulOp p q` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mulOp_left {M : Type*} [Mul M] (q : Ultrafilter M) :
    Continuous (fun p : Ultrafilter M ↦ mulOp p q) :=
  continuous_extendOp_left (· * ·) q

end MulOp

section FreeAndIdempotents

/-- Pushing forward a free ultrafilter along an injective map yields a free ultrafilter. -/
theorem IsFree.map {α β : Type*} {p : Ultrafilter α} (hp : p.IsFree) {f : α → β}
    (hf : Function.Injective f) : (p.map f).IsFree := by
  rw [isFree_iff_compl_mem_of_finite] at hp ⊢
  intro s hs
  rw [Ultrafilter.mem_map]
  simpa only [Set.preimage_compl] using hp (f ⁻¹' s) (hs.preimage hf.injOn)

/-- An ultrafilter fails to be free if and only if it is principal (`pure a`). -/
theorem not_isFree_iff_exists_pure {α : Type*} (q : Ultrafilter α) :
    ¬ q.IsFree ↔ ∃ a : α, q = pure a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (Ultrafilter.le_cofinite_or_eq_pure q).resolve_left fun hle ↦
      h ((isFree_iff q).mpr hle)
  · rintro ⟨a, rfl⟩
    exact not_isFree_pure a

/-- In a left-cancellative magma, if `q` is free then `mulOp p q` is free for every `p`. -/
theorem isFree_mulOp_of_right {M : Type*} [Mul M] [IsLeftCancelMul M] (p : Ultrafilter M)
    {q : Ultrafilter M} (hq : q.IsFree) : (mulOp p q).IsFree := by
  rw [isFree_iff_compl_mem_of_finite] at hq ⊢
  intro F hF
  rw [mem_mulOp_iff]
  have huniv : {a : M | {b : M | a * b ∈ Fᶜ} ∈ q} = Set.univ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hpre : ((a * ·) ⁻¹' F).Finite := hF.preimage (mul_right_injective a).injOn
    exact hq ((a * ·) ⁻¹' F) hpre
  rw [huniv]
  exact Filter.univ_mem

/-- In a right-cancellative magma, if `p` is free then `mulOp p q` is free for every `q`. -/
theorem isFree_mulOp_of_left {M : Type*} [Mul M] [IsRightCancelMul M] {p : Ultrafilter M}
    (hp : p.IsFree) (q : Ultrafilter M) : (mulOp p q).IsFree := by
  classical
  rw [isFree_iff_notMem_of_finite]
  intro F hF hmem
  rw [mem_mulOp_iff] at hmem
  have hA_inf : ({a : M | {b : M | a * b ∈ F} ∈ q}).Infinite := fun hA_fin ↦
    (isFree_iff_notMem_of_finite p).mp hp _ hA_fin hmem
  obtain ⟨S, hSA, hScard⟩ := hA_inf.exists_subset_card_eq (hF.toFinset.card + 1)
  have hq_inter : (⋂ a ∈ S, {b : M | a * b ∈ F}) ∈ (q : Filter M) :=
    (Filter.biInter_mem S.finite_toSet).mpr fun a ha ↦ Set.mem_ofPred_eq.mp (hSA ha)
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem hq_inter
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hb
  have hsub : S.image (· * b) ⊆ hF.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, haS, rfl⟩
    exact hF.mem_toFinset.mpr (hb a haS)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S (mul_left_injective b), hScard] at hle
  omega

/-- The set `{u : Ultrafilter α | u.IsFree}` of free ultrafilters is closed in the Stone–Čech
topology on `Ultrafilter α`. -/
theorem isClosed_isFree {α : Type*} : IsClosed {u : Ultrafilter α | u.IsFree} := by
  have heq : {u : Ultrafilter α | u.IsFree} =
      ⋂ (s : Set α) (_ : s.Finite), {u : Ultrafilter α | sᶜ ∈ u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isFree_iff_compl_mem_of_finite]
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic sᶜ

open scoped Ultrafilter.Algebra in
/-- In any infinite left-cancellative semigroup `M`, the free ultrafilters form a closed left ideal
of `(Ultrafilter M, *)`. -/
theorem isLeftIdeal_isFree {M : Type*} [Semigroup M] [IsLeftCancelMul M] [Infinite M] :
    Semigroup.IsLeftIdeal (Ultrafilter M) {u : Ultrafilter M | u.IsFree} :=
  ⟨⟨Filter.hyperfilter M, isFree_hyperfilter M⟩, fun p _ hq ↦
    mulOp_eq_mul p _ ▸ isFree_mulOp_of_right p hq⟩

open scoped Ultrafilter.Algebra in
/-- Every infinite left-cancellative semigroup `M` admits a free minimal idempotent in
`(Ultrafilter M, *)`. -/
theorem exists_isFree_isMinimalIdempotentElem {M : Type*} [Semigroup M] [IsLeftCancelMul M]
    [Infinite M] :
    ∃ u : Ultrafilter M, u.IsFree ∧ Semigroup.IsMinimalIdempotentElem u := by
  obtain ⟨J, hJI, hJcl⟩ := Semigroup.exists_isMinimalClosedLeftIdeal_subset
    (isLeftIdeal_isFree (M := M)) isClosed_isFree
  have hJ : Semigroup.IsMinimalLeftIdeal (Ultrafilter M) J :=
    Semigroup.isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mpr hJcl
  obtain ⟨u, huJ, hu_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hJ
  exact ⟨u, hJI huJ, Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hJ huJ hu_idem⟩

open scoped Ultrafilter.Algebra in
/-- **Ellis–Numakura theorem for free ultrafilters**: every infinite left-cancellative semigroup `M`
admits a free idempotent ultrafilter (`u.IsFree` and `mulOp u u = u`). -/
theorem exists_isFree_mulOp_idempotent {M : Type*} [Semigroup M] [IsLeftCancelMul M] [Infinite M] :
    ∃ u : Ultrafilter M, u.IsFree ∧ mulOp u u = u := by
  obtain ⟨u, hu, hmin⟩ := exists_isFree_isMinimalIdempotentElem (M := M)
  exact ⟨u, hu, (mulOp_eq_mul u u).trans hmin.isIdempotentElem⟩

end FreeAndIdempotents

end Ultrafilter

section PNatMaxPrimeFactor

namespace PNat

/-- The largest prime factor of `n : ℕ+` when `1 < n`, and `1` when `n = 1`. -/
@[expose] def maxPrimeFactor (n : ℕ+) : ℕ+ :=
  ⟨Nat.maxPrimeFac n, Nat.one_le_maxPrimeFac_iff.mpr n.pos⟩

/-- Coercing `PNat.maxPrimeFactor n` to `ℕ` recovers `Nat.maxPrimeFac n`. -/
@[simp]
theorem coe_maxPrimeFactor (n : ℕ+) : (maxPrimeFactor n : ℕ) = Nat.maxPrimeFac n :=
  rfl

/-- `PNat.maxPrimeFactor 1 = 1`. -/
@[simp]
theorem maxPrimeFactor_one : maxPrimeFactor 1 = 1 :=
  PNat.coe_inj.mp Nat.maxPrimeFac_one

/-- For every `1 < n`, `PNat.maxPrimeFactor n` is prime. -/
theorem maxPrimeFactor_prime {n : ℕ+} (hn : 1 < n) : (maxPrimeFactor n).Prime :=
  Nat.prime_maxPrimeFac_of_one_lt hn

/-- The greatest prime factor of a prime `p : ℕ+` is `p` itself. -/
@[simp]
theorem maxPrimeFactor_eq_self {p : ℕ+} (hp : p.Prime) : maxPrimeFactor p = p :=
  PNat.coe_inj.mp hp.maxPrimeFac_eq_self

/-- `PNat.maxPrimeFactor n` divides `n`. -/
theorem maxPrimeFactor_dvd (n : ℕ+) : maxPrimeFactor n ∣ n :=
  PNat.dvd_iff.mpr Nat.maxPrimeFac_dvd

/-- Every prime divisor `p` of `n` satisfies `p ≤ PNat.maxPrimeFactor n`. -/
theorem le_maxPrimeFactor_of_prime_dvd {n p : ℕ+} (hp : p.Prime) (hdvd : p ∣ n) :
    p ≤ maxPrimeFactor n :=
  Nat.le_maxPrimeFac n.pos.ne' hp (PNat.dvd_iff.mp hdvd)

/-- No prime strictly greater than `PNat.maxPrimeFactor n` divides `n`. -/
theorem not_dvd_of_maxPrimeFactor_lt {n p : ℕ+} (hp : p.Prime)
    (hlt : maxPrimeFactor n < p) : ¬ p ∣ n :=
  fun hdvd ↦ hlt.not_ge (le_maxPrimeFactor_of_prime_dvd hp hdvd)

/-- The greatest prime factor of a product `a * b` in `ℕ+` is the maximum of the greatest prime
factors of `a` and `b`. -/
theorem maxPrimeFactor_mul (a b : ℕ+) :
    maxPrimeFactor (a * b) = max (maxPrimeFactor a) (maxPrimeFactor b) := by
  apply PNat.coe_inj.mp
  change Nat.maxPrimeFac ((a : ℕ) * (b : ℕ)) =
    ((max (maxPrimeFactor a) (maxPrimeFactor b) : ℕ+) : ℕ)
  rw [Nat.maxPrimeFac_mul a.pos.ne' b.pos.ne']
  change max (maxPrimeFactor a : ℕ) (maxPrimeFactor b : ℕ) = _
  rcases le_total (maxPrimeFactor a) (maxPrimeFactor b) with h | h
  · have hnat : (maxPrimeFactor a : ℕ) ≤ (maxPrimeFactor b : ℕ) := h
    rw [max_eq_right hnat, max_eq_right h]
  · have hnat : (maxPrimeFactor b : ℕ) ≤ (maxPrimeFactor a : ℕ) := h
    rw [max_eq_left hnat, max_eq_left h]

/-- The greatest prime factor of a nonzero power `n ^ k` equals `PNat.maxPrimeFactor n`. -/
@[simp]
theorem maxPrimeFactor_pow (n : ℕ+) {k : ℕ} (hk : k ≠ 0) :
    maxPrimeFactor (n ^ k) = maxPrimeFactor n := by
  apply PNat.coe_inj.mp
  exact Nat.maxPrimeFac_pow hk n

end PNat

end PNatMaxPrimeFactor

namespace Ultrafilter

section PNatCenter

private theorem pnat_infinite : Infinite ℕ+ :=
  Infinite.of_injective Nat.succPNat Nat.succPNat_injective

private theorem pnat_le_finite (x : ℕ+) : {y : ℕ+ | y ≤ x}.Finite :=
  (Set.finite_le_nat (x : ℕ)).preimage Subtype.coe_injective.injOn

private theorem pnat_lt_finite (x : ℕ+) : {y : ℕ+ | y < x}.Finite :=
  (pnat_le_finite x).subset fun _ hy ↦ le_of_lt (Set.mem_ofPred_eq.mp hy)

private theorem exists_free_ultrafilter_of_infinite {α : Type*} {S : Set α} (hS : S.Infinite) :
    ∃ u : Ultrafilter α, u.IsFree ∧ S ∈ u := by
  have : Filter.NeBot (Filter.cofinite ⊓ Filter.principal S) := by
    rw [Filter.inf_principal_neBot_iff]
    intro A hA
    rw [Filter.mem_cofinite] at hA
    obtain ⟨x, hxS, hxA⟩ := (hS.sdiff hA).nonempty
    exact ⟨x, not_not.mp hxA, hxS⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (Filter.cofinite ⊓ Filter.principal S)
  refine ⟨u, (isFree_iff u).mpr (hu.trans inf_le_left), ?_⟩
  exact (hu.trans inf_le_right) (Filter.mem_principal_self S)

private def pnatPrimeParitySet (r : ℕ) : Set ℕ+ :=
  {p : ℕ+ | ∃ k : ℕ, (p : ℕ) = Nat.nth Nat.Prime (2 * k + r)}

private lemma pnatPrimeParitySet_prime {r : ℕ} {p : ℕ+} (hp : p ∈ pnatPrimeParitySet r) :
    p.Prime := by
  rcases hp with ⟨k, hk⟩
  change (p : ℕ).Prime
  rw [hk]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * k + r)

private lemma pnatPrimeParitySet_infinite (r : ℕ) : (pnatPrimeParitySet r).Infinite := by
  have hP_inf : {n : ℕ | n.Prime}.Infinite := Nat.infinite_setOfPred_prime
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦
    (⟨Nat.nth Nat.Prime (2 * k + r),
      (Nat.nth_mem_of_infinite hP_inf (2 * k + r)).pos⟩ : ℕ+)) ?_ (fun k ↦ ⟨k, rfl⟩)
  intro a b hab
  have hval : Nat.nth Nat.Prime (2 * a + r) = Nat.nth Nat.Prime (2 * b + r) :=
    congrArg (fun z : ℕ+ ↦ (z : ℕ)) hab
  have := Nat.nth_injective hP_inf hval
  omega

private theorem pnat_center_case_free_maxPrimeFactor {q : Ultrafilter ℕ+} (hq : q.IsFree)
    (hqf : (q.map PNat.maxPrimeFactor).IsFree) :
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧ mulOp u q ≠ mulOp q u := by
  classical
  -- Step 1: Partition the primes into even- and odd-indexed sets and pick `Qset ∈ P^+_* q`
  -- disjoint from the remaining infinite prime set `Uset`.
  let P₀ : Set ℕ+ := pnatPrimeParitySet 0
  let P₁ : Set ℕ+ := pnatPrimeParitySet 1
  have hP_inf : {n : ℕ | n.Prime}.Infinite := Nat.infinite_setOfPred_prime
  have hdisj : Disjoint P₀ P₁ := by
    rw [Set.disjoint_left]
    rintro p ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hinj := (Nat.nth_injective hP_inf) (hk₁.symm.trans hk₂)
    omega
  have hprime_mem : {p : ℕ+ | p.Prime} ∈ q.map PNat.maxPrimeFactor := by
    rw [Ultrafilter.mem_map]
    have hgt1 : {n : ℕ+ | 1 < n} ∈ q := by
      have hc := (isFree_iff_compl_mem_of_finite q).mp hq ({1} : Set ℕ+) (Set.finite_singleton 1)
      refine Filter.mem_of_superset hc fun n hn ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
      exact lt_of_le_of_ne n.pos (Ne.symm hn)
    exact Filter.mem_of_superset hgt1 fun n hn ↦ PNat.maxPrimeFactor_prime hn
  have hcov : {p : ℕ+ | p.Prime} ⊆ P₀ ∪ P₁ := by
    intro p hp
    have hr : (p : ℕ) ∈ Set.range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite hP_inf]
      exact hp
    rcases hr with ⟨m, hm⟩
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by simpa using hm.symm⟩
    · exact Or.inr ⟨k, hm.symm⟩
  have hunion : P₀ ∪ P₁ ∈ q.map PNat.maxPrimeFactor :=
    Filter.mem_of_superset hprime_mem hcov
  have hmem_choice :
      ∃ Qset Uset : Set ℕ+, Qset ∈ q.map PNat.maxPrimeFactor ∧ Uset.Infinite ∧
        Disjoint Qset Uset ∧ ∀ p ∈ Uset, p.Prime := by
    rcases union_mem_iff.mp hunion with hP₀ | hP₁
    · exact ⟨P₀, P₁, hP₀, pnatPrimeParitySet_infinite 1, hdisj,
        fun _ hp ↦ pnatPrimeParitySet_prime hp⟩
    · exact ⟨P₁, P₀, hP₁, pnatPrimeParitySet_infinite 0, hdisj.symm,
        fun _ hp ↦ pnatPrimeParitySet_prime hp⟩
  rcases hmem_choice with ⟨Qset, Uset, hQmem, hUinf, hQUdisj, hUprime⟩
  obtain ⟨u, hu_free, hu_mem⟩ := exists_free_ultrafilter_of_infinite hUinf
  refine ⟨u, hu_free, ?_⟩
  let S : Set ℕ+ := PNat.maxPrimeFactor ⁻¹' Uset
  -- Step 2: Show `S ∈ mulOp q u`, since for each `x`, `u`-eventually `y ∈ Uset` exceeds `P^+(x)`.
  have hS_qu : S ∈ mulOp q u := by
    rw [mem_mulOp_iff]
    have huniv : {x : ℕ+ | {y : ℕ+ | x * y ∈ S} ∈ u} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hgt : {y : ℕ+ | PNat.maxPrimeFactor x < y} ∈ u := by
        filter_upwards [(isFree_iff_compl_mem_of_finite u).mp hu_free _
          (pnat_le_finite (PNat.maxPrimeFactor x))] with y hy
        exact lt_of_not_ge hy
      refine Filter.mem_of_superset (Filter.inter_mem hu_mem hgt) fun y ⟨hyU, hylt⟩ ↦ ?_
      change PNat.maxPrimeFactor (x * y) ∈ Uset
      rw [PNat.maxPrimeFactor_mul, PNat.maxPrimeFactor_eq_self (hUprime y hyU),
        max_eq_right hylt.le]
      exact hyU
    rw [huniv]
    exact Filter.univ_mem
  -- Step 3: Show `S ∉ mulOp u q`, since for `x ∈ Uset`, `q`-eventually `P^+(y) > x` lies in `Qset`.
  have hS_uq : S ∉ mulOp u q := by
    rw [mem_mulOp_iff]
    intro hmem
    have hsub : {x : ℕ+ | {y : ℕ+ | x * y ∈ S} ∈ q} ⊆ Usetᶜ := by
      intro x hx hxU
      have hx_prime : PNat.maxPrimeFactor x = x := PNat.maxPrimeFactor_eq_self (hUprime x hxU)
      have hq_gt : {y : ℕ+ | x < PNat.maxPrimeFactor y} ∈ q := by
        change {p : ℕ+ | x < p} ∈ q.map PNat.maxPrimeFactor
        filter_upwards [(isFree_iff_compl_mem_of_finite (q.map PNat.maxPrimeFactor)).mp hqf _
          (pnat_le_finite x)] with p hp
        exact lt_of_not_ge hp
      have hq_Q : PNat.maxPrimeFactor ⁻¹' Qset ∈ q := by
        rwa [← Ultrafilter.mem_map]
      obtain ⟨y, hyS, hylt, hyQ⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem hx (Filter.inter_mem hq_gt hq_Q))
      have hmax : PNat.maxPrimeFactor (x * y) = PNat.maxPrimeFactor y := by
        rw [PNat.maxPrimeFactor_mul, hx_prime, max_eq_right hylt.le]
      have hyU : PNat.maxPrimeFactor y ∈ Uset := by
        change PNat.maxPrimeFactor (x * y) ∈ Uset at hyS
        rwa [hmax] at hyS
      exact (Set.disjoint_left.mp hQUdisj) hyQ hyU
    have hcompl : Usetᶜ ∈ u := Filter.mem_of_superset hmem hsub
    exact (compl_mem_iff_notMem.mp hcompl) hu_mem
  intro heq
  exact hS_uq (heq ▸ hS_qu)

private theorem pnat_center_case_pure_maxPrimeFactor {q : Ultrafilter ℕ+} (hq : q.IsFree)
    {M : ℕ+} (hqM : q.map PNat.maxPrimeFactor = pure M) :
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧ mulOp u q ≠ mulOp q u := by
  have : Infinite ℕ+ := pnat_infinite
  -- Step 1: Choose a prime `r > M` and push the hyperfilter forward along `k ↦ r^k`.
  obtain ⟨r₀, hr₀_ge, hr₀_prime⟩ := Nat.exists_infinite_primes ((M : ℕ) + 1)
  let r : ℕ+ := ⟨r₀, hr₀_prime.pos⟩
  have hr_prime : r.Prime := hr₀_prime
  have hMr : M < r := Nat.lt_of_succ_le hr₀_ge
  let fpow : ℕ+ → ℕ+ := fun k ↦ r ^ (k : ℕ)
  have hfpow_inj : Function.Injective fpow := by
    intro a b hab
    have hval : (r : ℕ) ^ (a : ℕ) = (r : ℕ) ^ (b : ℕ) :=
      congrArg (fun z : ℕ+ ↦ (z : ℕ)) hab
    exact PNat.coe_inj.mp ((Nat.pow_right_injective hr₀_prime.two_le) hval)
  let u : Ultrafilter ℕ+ := (Filter.hyperfilter ℕ+).map fpow
  have hu_free : u.IsFree := (isFree_hyperfilter ℕ+).map hfpow_inj
  refine ⟨u, hu_free, ?_⟩
  let S : Set ℕ+ :=
    {z : ℕ+ | (r : ℕ) ^ ((z : ℕ).factorization (r : ℕ)) < ordCompl[(r : ℕ)] (z : ℕ)}
  have hq_M : {y : ℕ+ | PNat.maxPrimeFactor y = M} ∈ q := by
    change PNat.maxPrimeFactor ⁻¹' ({M} : Set ℕ+) ∈ q
    rw [← Ultrafilter.mem_map, hqM]
    exact Ultrafilter.mem_pure.mpr rfl
  have hndvd_of_max : ∀ y : ℕ+, PNat.maxPrimeFactor y = M → ¬ (r : ℕ) ∣ (y : ℕ) := fun y hyM hd ↦
    PNat.not_dvd_of_maxPrimeFactor_lt hr_prime (hyM.symm ▸ hMr) (PNat.dvd_iff.mpr hd)
  have hprod_eval : ∀ (k y : ℕ+), ¬ (r : ℕ) ∣ (y : ℕ) →
      (r : ℕ) ^ (((fpow k * y : ℕ+) : ℕ).factorization (r : ℕ)) = (fpow k : ℕ) ∧
        ordCompl[(r : ℕ)] ((fpow k * y : ℕ+) : ℕ) = (y : ℕ) := by
    intro k y hy_ndvd
    have hmul_val : ((fpow k * y : ℕ+) : ℕ) = (r : ℕ) ^ (k : ℕ) * (y : ℕ) := rfl
    have hpow_ne : (r : ℕ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hr₀_prime.ne_zero
    have hfac : ((fpow k * y : ℕ+) : ℕ).factorization (r : ℕ) = (k : ℕ) := by
      rw [hmul_val, Nat.factorization_mul hpow_ne y.pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self hr_prime, mul_one,
        Nat.factorization_eq_zero_of_not_dvd hy_ndvd, add_zero]
    refine ⟨?_, ?_⟩
    · rw [hfac]
      rfl
    · rw [hmul_val]
      exact Nat.ordCompl_pow_mul_of_not_dvd (k : ℕ) hr₀_prime hy_ndvd
  -- Step 2: Show `S ∈ mulOp u q`, since for fixed `x = r^k`, `q`-eventually `y > r^k` and `r ∤ y`.
  have hS_uq : S ∈ mulOp u q := by
    rw [mem_mulOp_iff]
    have hrng : Set.range fpow ∈ u := by
      rw [Ultrafilter.mem_map, Set.preimage_range]
      exact Filter.univ_mem
    refine Filter.mem_of_superset hrng ?_
    rintro _ ⟨k, rfl⟩
    have hq_gt : {y : ℕ+ | fpow k < y} ∈ q := by
      filter_upwards [(isFree_iff_compl_mem_of_finite q).mp hq _ (pnat_le_finite (fpow k))] with
        y hy
      exact lt_of_not_ge hy
    refine Filter.mem_of_superset (Filter.inter_mem hq_M hq_gt) fun y ⟨hyM, hylt⟩ ↦ ?_
    obtain ⟨h1, h2⟩ := hprod_eval k y (hndvd_of_max y hyM)
    change (r : ℕ) ^ (((fpow k * y : ℕ+) : ℕ).factorization (r : ℕ)) <
      ordCompl[(r : ℕ)] ((fpow k * y : ℕ+) : ℕ)
    rw [h2, h1]
    exact hylt
  -- Step 3: Show `S ∉ mulOp q u`, since for `P^+(y) = M`, `u`-eventually `x = r^k ≥ y`.
  have hS_qu : S ∉ mulOp q u := by
    rw [mem_mulOp_iff]
    intro hmem
    have hsub : {y : ℕ+ | {x : ℕ+ | y * x ∈ S} ∈ u} ⊆ {y : ℕ+ | PNat.maxPrimeFactor y = M}ᶜ := by
      intro y hy hyM
      have hu_ge : {x : ℕ+ | y ≤ x} ∈ u := by
        filter_upwards [(isFree_iff_compl_mem_of_finite u).mp hu_free _ (pnat_lt_finite y)] with
          x hx
        exact le_of_not_gt hx
      have hu_mem : fpow ⁻¹' ({x : ℕ+ | y * x ∈ S} ∩ {x : ℕ+ | y ≤ x}) ∈ Filter.hyperfilter ℕ+ :=
        Filter.inter_mem hy hu_ge
      obtain ⟨k, hkS, hkge⟩ := Filter.nonempty_of_mem hu_mem
      have hcomm : y * fpow k = fpow k * y := mul_comm y (fpow k)
      obtain ⟨h1, h2⟩ := hprod_eval k y (hndvd_of_max y hyM)
      change (r : ℕ) ^ (((y * fpow k : ℕ+) : ℕ).factorization (r : ℕ)) <
        ordCompl[(r : ℕ)] ((y * fpow k : ℕ+) : ℕ) at hkS
      rw [hcomm, h2, h1] at hkS
      exact hkS.not_ge hkge
    have hcompl : {y : ℕ+ | PNat.maxPrimeFactor y = M}ᶜ ∈ q := Filter.mem_of_superset hmem hsub
    exact (compl_mem_iff_notMem.mp hcompl) hq_M
  intro heq
  exact hS_qu (heq ▸ hS_uq)

/-- **Hindman–Strauss Theorem 6.10 (non-centrality of free ultrafilters on $\mathbb{N}_+$)**:
every free ultrafilter `q : Ultrafilter ℕ+` fails to commute with some free ultrafilter
`u : Ultrafilter ℕ+` under `Ultrafilter.mulOp`. -/
theorem exists_isFree_mulOp_ne_mulOp_comm (q : Ultrafilter ℕ+) (hq : q.IsFree) :
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧ mulOp u q ≠ mulOp q u := by
  by_cases hqf : (q.map PNat.maxPrimeFactor).IsFree
  · exact pnat_center_case_free_maxPrimeFactor hq hqf
  · obtain ⟨M, hqM⟩ := (not_isFree_iff_exists_pure (q.map PNat.maxPrimeFactor)).mp hqf
    exact pnat_center_case_pure_maxPrimeFactor hq hqM

/-- **Center of $(\beta\mathbb{N}_+, \odot)$ (Hindman–Strauss Theorem 6.10)**: an ultrafilter
`q : Ultrafilter ℕ+` commutes with every ultrafilter under `Ultrafilter.mulOp` if and only if `q`
is not free. -/
theorem forall_mulOp_comm_iff_not_isFree (q : Ultrafilter ℕ+) :
    (∀ u : Ultrafilter ℕ+, mulOp u q = mulOp q u) ↔ ¬ q.IsFree := by
  refine ⟨fun hcomm hfree ↦ ?_, fun hnotfree u ↦ ?_⟩
  · obtain ⟨u, _, hne⟩ := exists_isFree_mulOp_ne_mulOp_comm q hfree
    exact hne (hcomm u)
  · obtain ⟨n, rfl⟩ := (not_isFree_iff_exists_pure q).mp hnotfree
    exact (pure_mulOp_comm n u).symm

/-- Equivalence characterizing central elements of $(\beta\mathbb{N}_+, \odot)$ as principal
ultrafilters `pure n` for `n : ℕ+`. -/
theorem forall_mulOp_comm_iff_exists_pure (q : Ultrafilter ℕ+) :
    (∀ u : Ultrafilter ℕ+, mulOp u q = mulOp q u) ↔ ∃ n : ℕ+, q = pure n :=
  (forall_mulOp_comm_iff_not_isFree q).trans (not_isFree_iff_exists_pure q)

open scoped Ultrafilter.Algebra in
/-- Scoped-multiplication form of the Hindman–Strauss center characterization on
`Ultrafilter ℕ+`. -/
theorem forall_mul_comm_iff_exists_pure (q : Ultrafilter ℕ+) :
    (∀ u : Ultrafilter ℕ+, u * q = q * u) ↔ ∃ n : ℕ+, q = pure n := by
  simpa only [← mulOp_eq_mul] using forall_mulOp_comm_iff_exists_pure q

/-- Concrete positive central witness on `ℕ+`: `pure 2` commutes with every ultrafilter under
`Ultrafilter.mulOp`. -/
theorem pure_two_mulOp_comm (u : Ultrafilter ℕ+) :
    mulOp u (pure (2 : ℕ+)) = mulOp (pure (2 : ℕ+)) u :=
  (pure_mulOp_comm (2 : ℕ+) u).symm

/-- Concrete negative non-central witness on `ℕ+`: `Filter.hyperfilter ℕ+` fails to commute with
some free ultrafilter under `Ultrafilter.mulOp`. -/
theorem exists_mulOp_ne_comm_hyperfilter_pnat :
    let _ : Infinite ℕ+ := Infinite.of_injective Nat.succPNat Nat.succPNat_injective
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧
      mulOp u (Filter.hyperfilter ℕ+) ≠ mulOp (Filter.hyperfilter ℕ+) u := by
  let _ : Infinite ℕ+ := Infinite.of_injective Nat.succPNat Nat.succPNat_injective
  exact exists_isFree_mulOp_ne_mulOp_comm (Filter.hyperfilter ℕ+) (isFree_hyperfilter ℕ+)

/-- `[Nontrivial]` separation witness for the center of `(Ultrafilter M, mulOp)` on `ℕ+`:
exhibits a nontrivial cancellative commutative monoid `M` together with central (`pure 2`) and
non-central (`Filter.hyperfilter ℕ+`) ultrafilters. -/
theorem exists_nontrivial_mulOp_comm_witnesses :
    ∃ (M : Type) (_ : CommMonoid M) (_ : IsCancelMul M) (_ : Nontrivial M)
      (p q : Ultrafilter M),
      (∀ u : Ultrafilter M, mulOp u p = mulOp p u) ∧
      ∃ u : Ultrafilter M, mulOp u q ≠ mulOp q u := by
  have : Infinite ℕ+ := pnat_infinite
  obtain ⟨u, _, hu⟩ := exists_mulOp_ne_comm_hyperfilter_pnat
  exact ⟨ℕ+, inferInstance, inferInstance, inferInstance, pure 2, Filter.hyperfilter ℕ+,
    pure_two_mulOp_comm, u, hu⟩

end PNatCenter

end Ultrafilter
