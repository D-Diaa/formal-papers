module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Submonoid.Operations
public import PaperLib.Computability.FormalLanguage.ParikhGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic

/-!
# Finite Monoid Pseudovarieties $\mathbf{A}$, $\mathbf{DA}$, $\mathbf{DO}$, and $\mathbf{DS}$

This module develops the finite-monoid pseudovarieties $\mathbf{A}$ (aperiodic monoids),
$\mathbf{DA}$ (monoids whose regular $\mathcal{D}$-classes are aperiodic semigroups), $\mathbf{DO}$
(monoids whose regular $\mathcal{D}$-classes are orthodox semigroups), and $\mathbf{DS}$ (monoids
whose regular $\mathcal{D}$-classes are subsemigroups), defined by their canonical $\omega$-power
equations, together with deterministic semiautomata and their transition monoids, under standard
Lean axioms.

## Main definitions

* `PaperLib.Monoid.IsAperiodicMonoid`: finite monoids satisfying `x ^ (ω + 1) = x ^ ω`.
* `PaperLib.Monoid.IsInDA`: finite monoids satisfying `(x * y) ^ ω * x * (x * y) ^ ω = (x * y) ^ ω`.
* `PaperLib.Monoid.IsInDO`: finite monoids satisfying
  `(x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω = (x * y) ^ ω`.
* `PaperLib.Monoid.IsInDS`: finite monoids satisfying
  `((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω = (x * y) ^ ω`.
* `PaperLib.Monoid.jAbove`: the $\mathcal{J}$-upper set `{s : M | ∃ u v, u * s * v = e}` of `e : M`.
* `PaperLib.Monoid.Semiautomaton`: deterministic semiautomata `(Q, A, δ)` with transition monoid
  `TransitionMonoid` and counter-freeness predicate `IsCounterFree`.

## Main results

* `PaperLib.Monoid.IsInDA.isAperiodicMonoid`, `PaperLib.Monoid.IsInDA.isInDO`,
  `PaperLib.Monoid.IsInDO.isInDS`: the inclusions $\mathbf{DA} \subseteq \mathbf{A}$ and
  $\mathbf{DA} \subseteq \mathbf{DO} \subseteq \mathbf{DS}$.
* `PaperLib.Monoid.isInDS_and_isAperiodic_iff_isInDA`,
  `PaperLib.Monoid.isInDO_and_isAperiodic_iff_isInDA`: collapse under aperiodicity
  ($\mathbf{DS} \cap \mathbf{A} = \mathbf{DO} \cap \mathbf{A} = \mathbf{DA}$).
* `PaperLib.Monoid.IsInDA.idem_sandwich`, `PaperLib.Monoid.IsInDA.idem_sandwich_mul`: local
  idempotent absorption in $\mathbf{DA}$.
* `PaperLib.Monoid.IsInDO.sandwich_mul`, `PaperLib.Monoid.IsInDO.idem_sandwich_idem`: orthodox
  sandwich homomorphism into the maximal subgroup $H_e$ in $\mathbf{DO}$.
* `PaperLib.Monoid.Semiautomaton.isCounterFree_iff_isAperiodicMonoid`: McNaughton--Papert
  equivalence between counter-free semiautomata and aperiodic transition monoids.
* `PaperLib.Monoid.Semiautomaton.not_isInDA_iff_forbiddenPattern`: 5-state forbidden-pattern
  characterization of deterministic semiautomata whose transition monoid lies outside $\mathbf{DA}$.

## References

* M. P. Schützenberger, "Sur le produit de concaténation non ambigu", *Semigroup Forum* 13
  (1976), 47--75, doi:10.1007/BF02194922.
* J. Almeida, *Finite Semigroups and Universal Algebra*, World Scientific, 1994,
  ISBN 978-981-02-1895-9, Chapter 8.
* R. McNaughton and S. A. Papert, *Counter-Free Automata*, MIT Press, 1971,
  ISBN 978-0-262-13076-9.
* P. Tesson and D. Thérien, "Diamonds are forever: the variety DA", in *Semigroups, Algorithms,
  Automata and Languages*, World Scientific, 2002, 475--499, doi:10.1142/9789812776884_0020.

## Tags

finite monoid, pseudovariety, aperiodic monoid, variety DA, variety DO, variety DS, semiautomaton
-/

public section

namespace PaperLib

namespace Monoid

section Pseudovarieties

variable {M N : Type*}

/-- A monoid `M` is *aperiodic* (in the pseudovariety $\mathbf{A}$) if `x ^ (ω + 1) = x ^ ω`
for some (equivalently, every) positive idempotent power `ω` of `M`. -/
@[expose]
def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ ω : ℕ, IsIdempotentPower M ω ∧ ∀ x : M, x ^ (ω + 1) = x ^ ω

/-- A monoid `M` belongs to the pseudovariety $\mathbf{DA}$ if
`(x * y) ^ ω * x * (x * y) ^ ω = (x * y) ^ ω` for all `x, y : M`. -/
@[expose]
def IsInDA (M : Type*) [Monoid M] : Prop :=
  ∃ ω : ℕ, IsIdempotentPower M ω ∧ ∀ x y : M, (x * y) ^ ω * x * (x * y) ^ ω = (x * y) ^ ω

/-- A monoid `M` belongs to the pseudovariety $\mathbf{DO}$ if
`(x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω = (x * y) ^ ω` for all `x, y : M`. -/
@[expose]
def IsInDO (M : Type*) [Monoid M] : Prop :=
  ∃ ω : ℕ, IsIdempotentPower M ω ∧
    ∀ x y : M, (x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω = (x * y) ^ ω

/-- A monoid `M` belongs to the pseudovariety $\mathbf{DS}$ if
`((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω = (x * y) ^ ω` for all `x, y : M`. -/
@[expose]
def IsInDS (M : Type*) [Monoid M] : Prop :=
  ∃ ω : ℕ, IsIdempotentPower M ω ∧
    ∀ x y : M, ((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω = (x * y) ^ ω

/-- An aperiodic monoid satisfies `x ^ (ω + 1) = x ^ ω` for *every* idempotent power `ω`. -/
theorem IsAperiodicMonoid.eq_of_isIdempotentPower [Monoid M]
    (hM : IsAperiodicMonoid M) {ω : ℕ} (hω : IsIdempotentPower M ω) (x : M) :
    x ^ (ω + 1) = x ^ ω := by
  obtain ⟨ω₀, hω₀, h⟩ := hM
  rw [pow_succ, hω.pow_eq hω₀ x, ← pow_succ, h x]

/-- A monoid in `DA` satisfies `(x * y) ^ ω * x * (x * y) ^ ω = (x * y) ^ ω` for *every* idempotent
power `ω`. -/
theorem IsInDA.eq_of_isIdempotentPower [Monoid M]
    (hM : IsInDA M) {ω : ℕ} (hω : IsIdempotentPower M ω) (x y : M) :
    (x * y) ^ ω * x * (x * y) ^ ω = (x * y) ^ ω := by
  obtain ⟨ω₀, hω₀, h⟩ := hM
  rw [hω.pow_eq hω₀ (x * y), h x y]

/-- A monoid in `DO` satisfies `(x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω = (x * y) ^ ω` for *every*
idempotent power `ω`. -/
theorem IsInDO.eq_of_isIdempotentPower [Monoid M]
    (hM : IsInDO M) {ω : ℕ} (hω : IsIdempotentPower M ω) (x y : M) :
    (x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω = (x * y) ^ ω := by
  obtain ⟨ω₀, hω₀, h⟩ := hM
  rw [hω.pow_eq hω₀ (x * y), hω.pow_eq hω₀ (y * x), h x y]

/-- A monoid in `DS` satisfies `((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω = (x * y) ^ ω` for
*every* idempotent power `ω`. -/
theorem IsInDS.eq_of_isIdempotentPower [Monoid M]
    (hM : IsInDS M) {ω : ℕ} (hω : IsIdempotentPower M ω) (x y : M) :
    ((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω = (x * y) ^ ω := by
  obtain ⟨ω₀, hω₀, h⟩ := hM
  rw [hω.pow_eq hω₀ (x * y), hω.pow_eq hω₀ (y * x), hω.pow_eq hω₀ _, h x y]

/-- Every monoid in `DA` is aperiodic ($\mathbf{DA} \subseteq \mathbf{A}$). -/
theorem IsInDA.isAperiodicMonoid [Monoid M] (hM : IsInDA M) :
    IsAperiodicMonoid M := by
  obtain ⟨ω, hω, h⟩ := hM
  refine ⟨ω, hω, fun x ↦ ?_⟩
  have h1 := h x 1
  simp only [mul_one] at h1
  calc
    x ^ (ω + 1) = x ^ ω * x := pow_succ x ω
    _ = x ^ (2 * ω) * x := by rw [hω.pow_two_mul x]
    _ = x ^ ω * (x ^ ω * x) := by rw [two_mul, pow_add, mul_assoc]
    _ = x ^ ω * x * x ^ ω := by conv_lhs => rw [pow_mul_comm' x ω]; rw [← mul_assoc]
    _ = x ^ ω := h1

/-- Right-symmetric form of the `DA` identity: `(x * y) ^ ω * y * (x * y) ^ ω = (x * y) ^ ω`. -/
theorem IsInDA.eq_right [Monoid M] (hM : IsInDA M) {ω : ℕ}
    (hω : IsIdempotentPower M ω) (x y : M) :
    (x * y) ^ ω * y * (x * y) ^ ω = (x * y) ^ ω := by
  have shift : ∀ k : ℕ, x * (y * x) ^ k = (x * y) ^ k * x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
  have shift' : ∀ k : ℕ, (y * x) ^ k * y = y * (x * y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, pow_succ']; simp only [mul_assoc]
  have hap := hM.isAperiodicMonoid.eq_of_isIdempotentPower hω (x * y)
  have hyx : x * ((y * x) ^ ω * y * (y * x) ^ ω) * y = x * (y * x) ^ ω * y :=
    congrArg (fun z ↦ x * z * y) (hM.eq_of_isIdempotentPower hω y x)
  have hlhs : x * ((y * x) ^ ω * y * (y * x) ^ ω) * y = (x * y) ^ ω * y * (x * y) ^ ω := by
    calc
      x * ((y * x) ^ ω * y * (y * x) ^ ω) * y
          = (x * (y * x) ^ ω) * y * ((y * x) ^ ω * y) := by simp only [mul_assoc]
      _ = ((x * y) ^ ω * x * y) * (y * (x * y) ^ ω) := by
          rw [shift ω, shift' ω]
      _ = (x * y) ^ (ω + 1) * y * (x * y) ^ ω := by rw [pow_succ]; simp only [mul_assoc]
      _ = (x * y) ^ ω * y * (x * y) ^ ω := by rw [hap]
  have hrhs : x * (y * x) ^ ω * y = (x * y) ^ ω := by
    rw [shift ω, mul_assoc, ← pow_succ, hap]
  exact hlhs.symm.trans (hyx.trans hrhs)

/-- The $\mathcal{J}$-upper set of `e : M`: all elements `s : M` dividing `e` (`e ∈ M * s * M`). -/
@[expose]
def jAbove [Monoid M] (e : M) : Set M :=
  {s : M | ∃ u v : M, u * s * v = e}

theorem one_mem_jAbove [Monoid M] {e : M} (he : e * e = e) : (1 : M) ∈ jAbove e :=
  ⟨e, e, by simp [he]⟩

theorem self_mem_jAbove [Monoid M] (e : M) : e ∈ jAbove e :=
  ⟨1, 1, by simp⟩

theorem mem_jAbove_of_mul_left [Monoid M] {e s t : M} (h : s * t ∈ jAbove e) :
    s ∈ jAbove e := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, t * v, by simpa [mul_assoc] using huv⟩

theorem mem_jAbove_of_mul_right [Monoid M] {e s t : M} (h : s * t ∈ jAbove e) :
    t ∈ jAbove e := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * s, v, by simpa [mul_assoc] using huv⟩

/-- In a monoid in `DA`, if `e` is idempotent and `s ∈ jAbove e`, then `e * s * e = e`. -/
theorem IsInDA.idem_sandwich [Monoid M] [Finite M] (hM : IsInDA M) {e s : M}
    (he : e * e = e) (hs : s ∈ jAbove e) : e * s * e = e := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  have heω : e ^ ω = e := hω.pow_of_idem he
  obtain ⟨u₀, v₀, huv₀⟩ := hs
  let u := e * u₀
  let v := v₀ * e
  have huv : u * (s * v) = e := by
    calc
      e * u₀ * (s * (v₀ * e)) = e * (u₀ * s * v₀) * e := by simp only [mul_assoc]
      _ = e * e * e := by rw [huv₀]
      _ = e := by rw [he, he]
  have hesv : e * s * v = e := by
    have hr := hM.eq_right hω u (s * v)
    rw [huv, heω] at hr
    calc
      e * s * v = e * (s * (v₀ * e)) := by simp only [v, mul_assoc]
      _ = e * (s * v) * e := by simp only [v, he, mul_assoc]
      _ = e := hr
  have hl := hM.eq_of_isIdempotentPower hω (e * s) v
  rw [hesv, heω] at hl
  calc
    e * s * e = e * (e * s) * e := by rw [← mul_assoc, he]
    _ = e := hl

/-- In a monoid in `DA`, for every idempotent `e`, `{s : M | e * s * e = e}` is closed under
multiplication. -/
theorem IsInDA.idem_sandwich_mul [Monoid M] [Finite M] (hM : IsInDA M) {e s t : M}
    (he : e * e = e) (hs : e * s * e = e) (ht : e * t * e = e) :
    e * (s * t) * e = e := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  let x := t * e * s
  have hex : e * (x * e) = e := by
    calc
      e * (t * e * s * e) = (e * t * e) * s * e := by simp only [mul_assoc]
      _ = e * s * e := by rw [ht]
      _ = e := hs
  have hex_pow : ∀ k : ℕ, 1 ≤ k → e * (x * e) ^ k = e := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hex
      | succ k => rw [pow_succ', ← mul_assoc, hex, ih (Nat.succ_pos k)]
  have hda : e * ((x * e) ^ ω * x * (x * e) ^ ω) = e * (x * e) ^ ω :=
    congrArg (e * ·) (hM.eq_of_isIdempotentPower hω x e)
  rw [← mul_assoc, ← mul_assoc, hex_pow ω hω.pos] at hda
  have hst : s * t ∈ jAbove e := by
    refine ⟨e, e * s * e * (x * e) ^ (ω - 1), ?_⟩
    have hωs : ω = 1 + (ω - 1) := by have := hω.pos; omega
    calc
      e * (s * t) * (e * s * e * (x * e) ^ (ω - 1))
          = (e * t * e) * s * (t * e * s * e) * (x * e) ^ (ω - 1) := by
            rw [ht]; simp only [mul_assoc]
      _ = e * x * ((x * e) ^ 1 * (x * e) ^ (ω - 1)) := by
            rw [pow_one]; simp only [x, mul_assoc]
      _ = e * x * (x * e) ^ ω := by rw [← pow_add, ← hωs]
      _ = e := hda
  exact hM.idem_sandwich he hst

/-- Helper: `(y * x) ^ ω ∈ jAbove ((x * y) ^ ω)` for every idempotent power `ω` and `x, y : M`. -/
private theorem yx_pow_mem_jAbove_xy_pow [Monoid M] {ω : ℕ} (hω : IsIdempotentPower M ω)
    (x y : M) : (y * x) ^ ω ∈ jAbove ((x * y) ^ ω) := by
  have shift : ∀ k : ℕ, x * (y * x) ^ k = (x * y) ^ k * x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
  refine ⟨x, y * (x * y) ^ (ω - 1), ?_⟩
  have hωs : 1 + (ω - 1) = ω := by have := hω.pos; omega
  calc
    x * (y * x) ^ ω * (y * (x * y) ^ (ω - 1))
        = (x * y) ^ ω * ((x * y) ^ 1 * (x * y) ^ (ω - 1)) := by
          rw [shift ω, pow_one]; simp only [mul_assoc]
    _ = (x * y) ^ ω * (x * y) ^ ω := by rw [← pow_add, hωs]
    _ = (x * y) ^ ω := hω.mul_self (x * y)

/-- Every finite monoid in `DA` belongs to `DO` ($\mathbf{DA} \subseteq \mathbf{DO}$). -/
theorem IsInDA.isInDO [Monoid M] [Finite M] (hM : IsInDA M) : IsInDO M := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  exact ⟨ω, hω, fun x y ↦
    hM.idem_sandwich (hω.mul_self (x * y)) (yx_pow_mem_jAbove_xy_pow hω x y)⟩

/-- Every monoid in `DO` belongs to `DS` ($\mathbf{DO} \subseteq \mathbf{DS}$). -/
theorem IsInDO.isInDS [Monoid M] (hM : IsInDO M) : IsInDS M := by
  obtain ⟨ω, hω, h⟩ := hM
  refine ⟨ω, hω, fun x y ↦ ?_⟩
  rw [h x y, hω.pow_of_idem (hω.mul_self (x * y))]

/-- Every finite group belongs to `DO`. -/
theorem isInDO_of_group (G : Type*) [Group G] [Finite G] : IsInDO G := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower G
  refine ⟨ω, hω, fun x y ↦ ?_⟩
  simp [hω.pow_eq_one_of_group]

/-- **Local unit stability**: in any finite monoid `M` with idempotent `e` and idempotent power
`ω`, any element `z ∈ e M e` satisfying `z ∈ jAbove e` satisfies `z ^ ω = e` (i.e., lies in the
maximal subgroup $H_e$ around `e`). -/
theorem pow_idem_eq_of_mem_jAbove [Monoid M] [Finite M] {ω : ℕ} (hω : IsIdempotentPower M ω)
    {e z : M} (he : e * e = e) (hzl : e * z = z) (hzr : z * e = z) (hz : z ∈ jAbove e) :
    z ^ ω = e := by
  classical
  cases nonempty_fintype M
  obtain ⟨p₀, q₀, hpq₀⟩ := hz
  let E := {m : M // e * m = m ∧ m * e = m}
  let p : M := e * p₀ * e
  let q : M := e * q₀ * e
  have hpzq : p * z * q = e := by
    calc
      (e * p₀ * e) * z * (e * q₀ * e)
          = e * (p₀ * (e * z * e) * q₀) * e := by simp only [mul_assoc]
      _ = e * (p₀ * z * q₀) * e := by rw [hzl, hzr]
      _ = e * e * e := by rw [hpq₀]
      _ = e := by rw [he, he]
  let mulZ : E → E := fun m ↦ ⟨z * m.1, by rw [← mul_assoc, hzl], by rw [mul_assoc, m.2.2]⟩
  have hsurj : Function.Surjective mulZ := by
    let back : Set.range mulZ → E := fun y ↦
      ⟨p * y.1.1, by simp only [p, ← mul_assoc, he], by rw [mul_assoc, y.1.2.2]⟩
    have hback : Function.Surjective back := by
      intro m
      let qm : E := ⟨q * m.1, by simp only [q, ← mul_assoc, he], by rw [mul_assoc, m.2.2]⟩
      refine ⟨⟨mulZ qm, qm, rfl⟩, Subtype.ext ?_⟩
      change p * (z * (q * m.1)) = m.1
      rw [← mul_assoc, ← mul_assoc, hpzq, m.2.1]
    have hcard : Fintype.card (Set.range mulZ) = Fintype.card E :=
      le_antisymm (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
        (Fintype.card_le_of_surjective back hback)
    intro m
    let Rfin : Finset E := Finset.univ.map ⟨(Subtype.val : Set.range mulZ → E),
      Subtype.val_injective⟩
    have hrange : Rfin = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_map, Finset.card_univ, Finset.card_univ, hcard])
    have hm : m ∈ Rfin := hrange ▸ Finset.mem_univ m
    obtain ⟨⟨_, x, rfl⟩, -, rfl⟩ := Finset.mem_map.mp hm
    exact ⟨x, rfl⟩
  obtain ⟨⟨r, hrl, _⟩, hzr_eq⟩ := hsurj ⟨e, he, he⟩
  have hzr1 : z * r = e := congrArg Subtype.val hzr_eq
  have hcancel : ∀ k : ℕ, 1 ≤ k → z ^ k * r ^ k = e := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hzr1
      | succ k =>
        calc
          z ^ (k + 2) * r ^ (k + 2) = z ^ (k + 1) * (z * r) * r ^ (k + 1) := by
            rw [pow_succ z (k + 1), pow_succ' r (k + 1)]; simp only [mul_assoc]
          _ = z ^ (k + 1) * (e * (r * r ^ k)) := by rw [hzr1, pow_succ' r k, mul_assoc]
          _ = z ^ (k + 1) * r ^ (k + 1) := by rw [← mul_assoc e r, hrl, ← pow_succ' r k]
          _ = e := ih (Nat.succ_pos k)
  have hzωe : z ^ ω * e = z ^ ω := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hω.pos.ne'
    rw [pow_succ, mul_assoc, hzr]
  calc
    z ^ ω = z ^ ω * e := hzωe.symm
    _ = z ^ ω * (z ^ ω * r ^ ω) := by rw [hcancel ω hω.pos]
    _ = z ^ (2 * ω) * r ^ ω := by rw [← mul_assoc, ← pow_add, two_mul]
    _ = z ^ ω * r ^ ω := by rw [hω.pow_two_mul z]
    _ = e := hcancel ω hω.pos

/-- Explicit two-sided inverse `z ^ (2 * ω - 1)` in the maximal subgroup $H_e$ for any `z ∈ e M e`
satisfying `z ^ ω = e`. -/
theorem localGroup_mul_inv [Monoid M] {ω : ℕ} (hω : IsIdempotentPower M ω) {e z : M}
    (hz : z ^ ω = e) :
    z * z ^ (2 * ω - 1) = e ∧ z ^ (2 * ω - 1) * z = e := by
  have h2 : (2 * ω - 1) + 1 = 2 * ω := by have := hω.pos; omega
  exact ⟨by rw [← pow_succ', h2, hω.pow_two_mul z, hz],
    by rw [← pow_succ, h2, hω.pow_two_mul z, hz]⟩

/-- The maximal subgroup $H_e = \{z \in e M e \mid z^\omega = e\}$ is closed under
multiplication. -/
theorem localGroup_mul [Monoid M] [Finite M] {ω : ℕ} (hω : IsIdempotentPower M ω)
    {e z₁ z₂ : M} (he : e * e = e)
    (h1l : e * z₁ = z₁) (h1r : z₁ * e = z₁) (h1 : z₁ ^ ω = e)
    (_h2l : e * z₂ = z₂) (h2r : z₂ * e = z₂) (h2 : z₂ ^ ω = e) :
    (z₁ * z₂) ^ ω = e := by
  refine pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, h1l]) (by rw [mul_assoc, h2r]) ?_
  refine ⟨1, z₂ ^ (2 * ω - 1) * z₁ ^ (2 * ω - 1), ?_⟩
  rw [one_mul, mul_assoc z₁, ← mul_assoc z₂, (localGroup_mul_inv hω h2).1, ← mul_assoc z₁, h1r,
    (localGroup_mul_inv hω h1).1]

/-- In a monoid in `DS`, if `e` is idempotent and `s ∈ jAbove e`, then `e * s * e ∈ jAbove e`
(and hence `(e * s * e) ^ ω = e`). -/
theorem IsInDS.sandwich_mem_jAbove [Monoid M] (hM : IsInDS M) {e s : M}
    (he : e * e = e) (hs : s ∈ jAbove e) : e * s * e ∈ jAbove e := by
  obtain ⟨ω, hω, hds⟩ := hM
  have heω : e ^ ω = e := hω.pow_of_idem he
  have hω2 : (ω - 1) + 1 = ω := by have := hω.pos; omega
  obtain ⟨u₀, v₀, huv₀⟩ := hs
  let u := e * u₀
  let v := v₀ * e
  have huv : u * (s * v) = e := by
    calc
      e * u₀ * (s * (v₀ * e)) = e * (u₀ * s * v₀) * e := by simp only [mul_assoc]
      _ = e := by rw [huv₀, he, he]
  have hes : e * s ∈ jAbove e := by
    have h1 := hds u (s * v)
    rw [huv, heω] at h1
    have hfactor : e * (s * v * u) ^ ω * e ∈ jAbove e := by
      refine ⟨1, (e * (s * v * u) ^ ω * e) ^ (ω - 1), ?_⟩
      rw [one_mul, ← pow_succ', hω2, h1]
    obtain ⟨p, q, hpq⟩ := hfactor
    refine ⟨p, v * u * (s * v * u) ^ (ω - 1) * e * q, ?_⟩
    have hsplit : (s * v * u) ^ ω = s * v * u * (s * v * u) ^ (ω - 1) := by
      conv_lhs => rw [← hω2, pow_succ']
    rw [hsplit] at hpq
    simpa only [mul_assoc] using hpq
  obtain ⟨u₁, v₁, huv₁⟩ := hes
  let a := e * u₁ * (e * s)
  let b := v₁ * e
  have hab : a * b = e := by
    calc
      e * u₁ * (e * s) * (v₁ * e) = e * (u₁ * (e * s) * v₁) * e := by simp only [mul_assoc]
      _ = e := by rw [huv₁, he, he]
  have h2 := hds a b
  rw [hab, heω] at h2
  have hfactor2 : e * (b * a) ^ ω * e ∈ jAbove e := by
    refine ⟨1, (e * (b * a) ^ ω * e) ^ (ω - 1), ?_⟩
    rw [one_mul, ← pow_succ', hω2, h2]
  obtain ⟨p, q, hpq⟩ := hfactor2
  refine ⟨p * e * (b * a) ^ (ω - 1) * b * e * u₁, q, ?_⟩
  have hsplit : (b * a) ^ ω = (b * a) ^ (ω - 1) * (b * a) := by
    conv_lhs => rw [← hω2, pow_succ]
  rw [hsplit] at hpq
  simpa only [a, mul_assoc] using hpq

/-- In a finite monoid in `DS`, for every idempotent `e`, `jAbove e` is closed under
multiplication (regular $\mathcal{J}$-classes are subsemigroups). -/
theorem IsInDS.jAbove_mul [Monoid M] [Finite M] (hM : IsInDS M) {e s t : M}
    (he : e * e = e) (hs : s ∈ jAbove e) (ht : t ∈ jAbove e) :
    s * t ∈ jAbove e := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  have hds := hM.eq_of_isIdempotentPower hω
  have hω2 : (ω - 1) + 1 = ω := by have := hω.pos; omega
  have hse : (e * s * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hM.sandwich_mem_jAbove he hs)
  have hte : (e * t * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hM.sandwich_mem_jAbove he ht)
  let is := (e * s * e) ^ (2 * ω - 1)
  let it := (e * t * e) ^ (2 * ω - 1)
  have his_r : is * (e * s * e) = e := (localGroup_mul_inv hω hse).2
  have hit_l : (e * t * e) * it = e := (localGroup_mul_inv hω hte).1
  have hit_e : e * it = it := by
    have : 2 * ω - 1 = 1 + (2 * ω - 2) := by have := hω.pos; omega
    simp only [it, this, pow_add, pow_one, ← mul_assoc, he]
  have hite : it * e = it := by
    have : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
    simp only [it, this, pow_add, pow_one, mul_assoc, he]
  let h : M := it * is
  have hmid1 : (e * t * e) * h * (e * s * e) = e := by
    calc
      (e * t * e) * (it * is) * (e * s * e)
          = ((e * t * e) * it) * (is * (e * s * e)) := by simp only [mul_assoc]
      _ = e := by rw [hit_l, his_r, he]
  have hmid2 : h * (e * s * e) * (e * t * e) * h = h := by
    calc
      it * is * (e * s * e) * (e * t * e) * (it * is)
          = it * (is * (e * s * e)) * ((e * t * e) * it) * is := by simp only [mul_assoc]
      _ = it * is := by rw [his_r, hit_l, hite, hite]
  let x : M := t * e * h * e * s
  let xy : M := x * e
  have hxy_idem : xy * xy = xy := by
    have h1 : xy = t * e * h * e * s * (e * e) := by rw [he]
    calc
      xy * xy = (t * e * h * e * s * (e * e)) * (t * e * h * e * s * e) := congrArg (· * xy) h1
      _ = t * e * (h * (e * s * e) * (e * t * e) * h) * e * s * e := by simp only [mul_assoc]
      _ = xy := by rw [hmid2]
  have hexy : e * xy = e := by
    calc
      e * (t * e * h * e * s * e) = (e * t * e) * h * (e * s * e) := by
        simp only [mul_assoc]
      _ = e := hmid1
  have hxy_pow : xy ^ ω = xy := hω.pow_of_idem hxy_idem
  have heq := hds x e
  change (xy ^ ω * (e * x) ^ ω * xy ^ ω) ^ ω = xy ^ ω at heq
  rw [hxy_pow] at heq
  have hinner : xy * (e * x) ^ ω * xy ∈ jAbove e := by
    refine ⟨e, (xy * (e * x) ^ ω * xy) ^ (ω - 1), ?_⟩
    rw [mul_assoc, ← pow_succ', hω2, heq, hexy]
  obtain ⟨p, q, hpq⟩ := hinner
  refine ⟨p * xy * (e * x) ^ (ω - 1) * e * t * e * h * e, e * h * e * s * e * q, ?_⟩
  have hsplit : (e * x) ^ ω = (e * x) ^ (ω - 1) * (e * x) := by
    conv_lhs => rw [← hω2, pow_succ]
  rw [hsplit] at hpq
  simpa only [x, xy, mul_assoc] using hpq

/-- Structural characterization of `DS`: `M ∈ DS` iff for every idempotent `e : M`, `s ∈ jAbove e`
implies `e * s * e ∈ jAbove e` and `jAbove e` is closed under multiplication. -/
theorem isInDS_iff_forall_idem [Monoid M] [Finite M] :
    IsInDS M ↔ ∀ e : M, e * e = e →
      (∀ s ∈ jAbove e, e * s * e ∈ jAbove e) ∧
      (∀ s ∈ jAbove e, ∀ t ∈ jAbove e, s * t ∈ jAbove e) := by
  constructor
  · intro hM e he
    exact ⟨fun s hs ↦ hM.sandwich_mem_jAbove he hs,
      fun s hs t ht ↦ hM.jAbove_mul he hs ht⟩
  · intro h
    obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
    refine ⟨ω, hω, fun x y ↦ ?_⟩
    let e := (x * y) ^ ω
    have he : e * e = e := hω.mul_self (x * y)
    have hmem : e * (y * x) ^ ω * e ∈ jAbove e :=
      (h e he).1 _ (yx_pow_mem_jAbove_xy_pow hω x y)
    exact pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) hmem

/-- Collapse of `DS` under aperiodicity: $\mathbf{DS} \cap \mathbf{A} = \mathbf{DA}$. -/
theorem isInDS_and_isAperiodic_iff_isInDA [Monoid M] [Finite M] :
    IsInDS M ∧ IsAperiodicMonoid M ↔ IsInDA M := by
  refine ⟨?_, fun h ↦ ⟨h.isInDO.isInDS, h.isAperiodicMonoid⟩⟩
  rintro ⟨hDS, hA⟩
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  refine ⟨ω, hω, fun x y ↦ ?_⟩
  let e := (x * y) ^ ω
  have he : e * e = e := hω.mul_self (x * y)
  have hx : x ∈ jAbove e := by
    refine ⟨1, y * (x * y) ^ (ω - 1), ?_⟩
    have hω2 : (ω - 1) + 1 = ω := by have := hω.pos; omega
    rw [one_mul, ← mul_assoc, ← pow_succ', hω2]
  have hpow : (e * x * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hDS.sandwich_mem_jAbove he hx)
  calc
    e * x * e = e * (e * x * e) := by rw [← mul_assoc, ← mul_assoc, he]
    _ = (e * x * e) ^ ω * (e * x * e) := by rw [hpow]
    _ = (e * x * e) ^ (ω + 1) := (pow_succ _ _).symm
    _ = (e * x * e) ^ ω := hA.eq_of_isIdempotentPower hω _
    _ = e := hpow

/-- Collapse of `DO` under aperiodicity: $\mathbf{DO} \cap \mathbf{A} = \mathbf{DA}$. -/
theorem isInDO_and_isAperiodic_iff_isInDA [Monoid M] [Finite M] :
    IsInDO M ∧ IsAperiodicMonoid M ↔ IsInDA M :=
  ⟨fun ⟨hDO, hA⟩ ↦ isInDS_and_isAperiodic_iff_isInDA.mp ⟨hDO.isInDS, hA⟩,
    fun hDA ↦ ⟨hDA.isInDO, hDA.isAperiodicMonoid⟩⟩

/-- **Orthodox sandwich homomorphism in `DO`**: if `M ∈ DO`, `e * e = e`, and `s, t ∈ jAbove e`,
then `e * (s * t) * e = (e * s * e) * (e * t * e)`. -/
theorem IsInDO.sandwich_mul [Monoid M] [Finite M] (hM : IsInDO M) {e s t : M}
    (he : e * e = e) (hs : s ∈ jAbove e) (ht : t ∈ jAbove e) :
    e * (s * t) * e = (e * s * e) * (e * t * e) := by
  obtain ⟨ω, hω, hdo⟩ := hM
  have hDS : IsInDS M := ⟨ω, hω, fun x y ↦ by
    rw [hdo x y, hω.pow_of_idem (hω.mul_self (x * y))]⟩
  have hse : (e * s * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hDS.sandwich_mem_jAbove he hs)
  have hte : (e * t * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hDS.sandwich_mem_jAbove he ht)
  have hste : (e * (s * t) * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hDS.sandwich_mem_jAbove he (hDS.jAbove_mul he hs ht))
  let hs_inv := (e * s * e) ^ (2 * ω - 1)
  let ht_inv := (e * t * e) ^ (2 * ω - 1)
  have hsinv_e : e * hs_inv = hs_inv ∧ hs_inv * e = hs_inv := by
    have h1 : 2 * ω - 1 = 1 + (2 * ω - 2) := by have := hω.pos; omega
    have h2 : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
    exact ⟨by simp only [hs_inv, h1, pow_add, pow_one, ← mul_assoc, he],
      by simp only [hs_inv, h2, pow_add, pow_one, mul_assoc, he]⟩
  have htinv_e : e * ht_inv = ht_inv ∧ ht_inv * e = ht_inv := by
    have h1 : 2 * ω - 1 = 1 + (2 * ω - 2) := by have := hω.pos; omega
    have h2 : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
    exact ⟨by simp only [ht_inv, h1, pow_add, pow_one, ← mul_assoc, he],
      by simp only [ht_inv, h2, pow_add, pow_one, mul_assoc, he]⟩
  let u : M := t * ht_inv * e
  let v : M := e * hs_inv * s
  have heu : e * u = e := by
    calc
      e * (t * ht_inv * e) = (e * t * e) * ht_inv * e := by
        conv_lhs => rw [← htinv_e.1]
        simp only [mul_assoc]
      _ = e := by rw [(localGroup_mul_inv hω hte).1, he]
  have hve : v * e = e := by
    calc
      e * hs_inv * s * e = e * (hs_inv * (e * s * e)) := by
        conv_lhs => rw [← hsinv_e.2]
        simp only [mul_assoc]
      _ = e := by rw [(localGroup_mul_inv hω hse).2, he]
  have hvu_eq : v * u = hs_inv * (e * (s * t) * e) * ht_inv := by
    calc
      (e * hs_inv * s) * (t * ht_inv * e)
          = (e * hs_inv) * (s * t) * (ht_inv * e) := by simp only [mul_assoc]
      _ = hs_inv * (s * t) * ht_inv := by rw [hsinv_e.1, htinv_e.2]
      _ = (hs_inv * e) * (s * t) * (e * ht_inv) := by rw [hsinv_e.2, htinv_e.1]
      _ = hs_inv * (e * (s * t) * e) * ht_inv := by simp only [mul_assoc]
  have hvu_l : e * (v * u) = v * u := by simp only [v, ← mul_assoc, he]
  have hvu_r : (v * u) * e = v * u := by simp only [u, mul_assoc, he]
  have hvu_pow : (v * u) ^ ω = e := by
    rw [hvu_eq]
    have h1pow : hs_inv ^ ω = e :=
      pow_idem_eq_of_mem_jAbove hω he hsinv_e.1 hsinv_e.2
        ⟨e * s * e, 1, by rw [mul_one, (localGroup_mul_inv hω hse).1]⟩
    have h2pow : ht_inv ^ ω = e :=
      pow_idem_eq_of_mem_jAbove hω he htinv_e.1 htinv_e.2
        ⟨e * t * e, 1, by rw [mul_one, (localGroup_mul_inv hω hte).1]⟩
    have h12 : (hs_inv * (e * (s * t) * e)) ^ ω = e :=
      localGroup_mul hω he hsinv_e.1 hsinv_e.2 h1pow
        (by rw [← mul_assoc, ← mul_assoc, he]) (by rw [mul_assoc, he]) hste
    exact localGroup_mul hω he (by rw [← mul_assoc, hsinv_e.1])
      (by simp only [mul_assoc, he]) h12 htinv_e.1 htinv_e.2 h2pow
  have huv_pow : ∀ k : ℕ, 1 ≤ k → (u * v) ^ k = u * (v * u) ^ (k - 1) * v := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        calc
          (u * v) ^ (k + 2) = (u * v) ^ (k + 1) * (u * v) := pow_succ _ _
          _ = u * (v * u) ^ k * v * (u * v) := by simpa using congrArg (· * (u * v)) (ih (by omega))
          _ = u * ((v * u) ^ k * (v * u)) * v := by simp only [mul_assoc]
          _ = u * (v * u) ^ (k + 1) * v := by rw [pow_succ]
  have heuve : e * (u * v) ^ ω * e = e * (v * u) ^ (ω - 1) * e := by
    rw [huv_pow ω hω.pos]
    calc
      e * (u * (v * u) ^ (ω - 1) * v) * e = (e * u) * (v * u) ^ (ω - 1) * (v * e) := by
        simp only [mul_assoc]
      _ = e * (v * u) ^ (ω - 1) * e := by rw [heu, hve]
  have hdo_uv : e * ((u * v) ^ ω * (v * u) ^ ω * (u * v) ^ ω) * e = e * (u * v) ^ ω * e :=
    congrArg (fun z ↦ e * z * e) (hdo u v)
  rw [hvu_pow] at hdo_uv
  have hlhs : e * ((u * v) ^ ω * e * (u * v) ^ ω) * e =
      (e * (v * u) ^ (ω - 1) * e) * (e * (v * u) ^ (ω - 1) * e) := by
    calc
      e * ((u * v) ^ ω * e * (u * v) ^ ω) * e
          = (e * (u * v) ^ ω * e) * (e * (u * v) ^ ω * e) := by
            conv_lhs => rw [show (u * v) ^ ω * e * (u * v) ^ ω =
              (u * v) ^ ω * (e * e) * (u * v) ^ ω by rw [he]]
            simp only [mul_assoc]
      _ = (e * (v * u) ^ (ω - 1) * e) * (e * (v * u) ^ (ω - 1) * e) := by rw [heuve]
  rw [hlhs, heuve] at hdo_uv
  have hvu_one : v * u = e := by
    have hω1 : (ω - 1) + 1 = ω := by have := hω.pos; omega
    have hmul_r : (e * (v * u) ^ (ω - 1) * e) * (v * u) = e := by
      rw [mul_assoc, hvu_l, mul_assoc, ← pow_succ, hω1, hvu_pow, he]
    have hmul_l : (v * u) * (e * (v * u) ^ (ω - 1) * e) = e := by
      rw [← mul_assoc, ← mul_assoc, hvu_r, ← pow_succ', hω1, hvu_pow, he]
    have step : (v * u) * ((e * (v * u) ^ (ω - 1) * e) * (e * (v * u) ^ (ω - 1) * e)) * (v * u) =
        (v * u) * (e * (v * u) ^ (ω - 1) * e) * (v * u) :=
      congrArg (fun z ↦ (v * u) * z * (v * u)) hdo_uv
    have s1 : (v * u) * ((e * (v * u) ^ (ω - 1) * e) * (e * (v * u) ^ (ω - 1) * e)) * (v * u) =
        e := by
      calc
        (v * u) * ((e * (v * u) ^ (ω - 1) * e) * (e * (v * u) ^ (ω - 1) * e)) * (v * u)
            = ((v * u) * (e * (v * u) ^ (ω - 1) * e)) *
                ((e * (v * u) ^ (ω - 1) * e) * (v * u)) := by simp only [mul_assoc]
        _ = e * e := by rw [hmul_l, hmul_r]
        _ = e := he
    have s2 : (v * u) * (e * (v * u) ^ (ω - 1) * e) * (v * u) = v * u := by
      rw [hmul_l, hvu_l]
    exact s2.symm.trans (step.symm.trans s1)
  rw [hvu_eq] at hvu_one
  calc
    e * (s * t) * e = (e * e) * (s * t) * (e * e) := by rw [he]
    _ = e * (e * (s * t) * e) * e := by simp only [mul_assoc]
    _ = ((e * s * e) * hs_inv) * (e * (s * t) * e) * (ht_inv * (e * t * e)) := by
        rw [(localGroup_mul_inv hω hse).1, (localGroup_mul_inv hω hte).2]
    _ = (e * s * e) * (hs_inv * (e * (s * t) * e) * ht_inv) * (e * t * e) := by
        simp only [mul_assoc]
    _ = (e * s * e) * e * (e * t * e) := by rw [hvu_one]
    _ = (e * s * e) * (e * t * e) := by simp only [he, mul_assoc]

/-- In a monoid in `DO`, every idempotent `f ∈ jAbove e` (for an idempotent `e`) satisfies
`e * f * e = e`. -/
theorem IsInDO.idem_sandwich_idem [Monoid M] [Finite M] (hM : IsInDO M) {e f : M}
    (he : e * e = e) (hf : f * f = f) (hfe : f ∈ jAbove e) :
    e * f * e = e := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  have hpow : (e * f * e) ^ ω = e :=
    pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
      (by rw [mul_assoc, he]) (hM.isInDS.sandwich_mem_jAbove he hfe)
  have hsq : (e * f * e) * (e * f * e) = e * f * e := by
    rw [← hM.sandwich_mul he hfe hfe, hf]
  calc
    e * f * e = e * (e * f * e) := by rw [← mul_assoc, ← mul_assoc, he]
    _ = ((e * f * e) ^ (2 * ω - 1) * (e * f * e)) * (e * f * e) := by
        rw [(localGroup_mul_inv hω hpow).2]
    _ = (e * f * e) ^ (2 * ω - 1) * (e * f * e) := by rw [mul_assoc, hsq]
    _ = e := (localGroup_mul_inv hω hpow).2

/-! ### Closure under products, submonoids, and surjective quotients -/

theorem IsInDA.prod [Monoid M] [Finite M] [Monoid N] [Finite N]
    (hM : IsInDA M) (hN : IsInDA N) : IsInDA (M × N) := by
  obtain ⟨ω₁, hω₁⟩ := exists_isIdempotentPower M
  obtain ⟨ω₂, hω₂⟩ := exists_isIdempotentPower N
  have h1 : IsIdempotentPower M (ω₁ * ω₂) := hω₁.mul_right hω₂.pos
  have h2 : IsIdempotentPower N (ω₁ * ω₂) := by
    rw [mul_comm]; exact hω₂.mul_right hω₁.pos
  have hω : IsIdempotentPower (M × N) (ω₁ * ω₂) :=
    ⟨Nat.mul_pos hω₁.pos hω₂.pos, fun p ↦ Prod.ext (h1.pow_two_mul p.1) (h2.pow_two_mul p.2)⟩
  refine ⟨ω₁ * ω₂, hω, fun p q ↦ Prod.ext
    (hM.eq_of_isIdempotentPower h1 p.1 q.1) (hN.eq_of_isIdempotentPower h2 p.2 q.2)⟩

theorem IsInDO.prod [Monoid M] [Finite M] [Monoid N] [Finite N]
    (hM : IsInDO M) (hN : IsInDO N) : IsInDO (M × N) := by
  obtain ⟨ω₁, hω₁⟩ := exists_isIdempotentPower M
  obtain ⟨ω₂, hω₂⟩ := exists_isIdempotentPower N
  have h1 : IsIdempotentPower M (ω₁ * ω₂) := hω₁.mul_right hω₂.pos
  have h2 : IsIdempotentPower N (ω₁ * ω₂) := by
    rw [mul_comm]; exact hω₂.mul_right hω₁.pos
  have hω : IsIdempotentPower (M × N) (ω₁ * ω₂) :=
    ⟨Nat.mul_pos hω₁.pos hω₂.pos, fun p ↦ Prod.ext (h1.pow_two_mul p.1) (h2.pow_two_mul p.2)⟩
  refine ⟨ω₁ * ω₂, hω, fun p q ↦ Prod.ext
    (hM.eq_of_isIdempotentPower h1 p.1 q.1) (hN.eq_of_isIdempotentPower h2 p.2 q.2)⟩

theorem isInDA_punit : IsInDA PUnit :=
  ⟨1, ⟨Nat.one_pos, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem isInDO_punit : IsInDO PUnit :=
  isInDA_punit.isInDO

end Pseudovarieties

section Semiautomaton

/-- A deterministic semiautomaton `(Q, A, δ)` consists of a transition function `δ : Q → A → Q`
without designated initial or final states. -/
@[ext]
structure Semiautomaton (Q A : Type*) where
  /-- Single-letter transition function. -/
  step : Q → A → Q

namespace Semiautomaton

variable {Q A : Type*}

/-- Word-level transition function extending `S.step` via left fold: `eval S q [] = q` and
`eval S q (a :: u) = eval S (step S q a) u`. -/
def eval (S : Semiautomaton Q A) (q : Q) (u : List A) : Q :=
  u.foldl S.step q

@[simp]
theorem eval_nil (S : Semiautomaton Q A) (q : Q) : S.eval q [] = q := by
  rfl

@[simp]
theorem eval_cons (S : Semiautomaton Q A) (q : Q) (a : A) (u : List A) :
    S.eval q (a :: u) = S.eval (S.step q a) u := by
  rfl

/-- Evaluating a semiautomaton on a single-letter word `[a]` equals `S.step q a`. -/
theorem eval_singleton (S : Semiautomaton Q A) (q : Q) (a : A) :
    S.eval q [a] = S.step q a := by
  rfl

@[simp]
theorem eval_append (S : Semiautomaton Q A) (q : Q) (u v : List A) :
    S.eval q (u ++ v) = S.eval (S.eval q u) v :=
  List.foldl_append

/-- Left-to-right endomorphism monoid `(Function.End Q)ᵐᵒᵖ` so that `f * g` applies `f` first,
then `g` (`(f * g)(q) = g(f(q))`). -/
def transAction (S : Semiautomaton Q A) : FreeMonoid A →* MulOpposite (Function.End Q) :=
  FreeMonoid.lift fun a ↦ MulOpposite.op fun q ↦ S.step q a

theorem unop_transAction_ofList (S : Semiautomaton Q A) (u : List A) (q : Q) :
    (MulOpposite.unop (S.transAction (FreeMonoid.ofList u))) q = S.eval q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons, map_mul, MulOpposite.unop_mul]
    exact ih (S.step q a)

/-- The transition monoid `T(S)` of a semiautomaton `S`, consisting of all state transformations
`Q → Q` realized by finite words over `A`, with left-to-right composition. -/
def transitionSubmonoid (S : Semiautomaton Q A) : Submonoid (MulOpposite (Function.End Q)) :=
  MonoidHom.mrange S.transAction

/-- Carrier type of the transition monoid `T(S)`. -/
abbrev TransitionMonoid (S : Semiautomaton Q A) : Type _ :=
  S.transitionSubmonoid

instance instFiniteTransitionMonoid [Finite Q] (S : Semiautomaton Q A) :
    Finite S.TransitionMonoid := by
  have : Finite (Function.End Q) := Pi.finite
  have : Finite (MulOpposite (Function.End Q)) :=
    Finite.of_surjective MulOpposite.op MulOpposite.op_surjective
  exact Subtype.finite

/-- The canonical surjective transition morphism `η : FreeMonoid A →* T(S)`. -/
def transitionHom (S : Semiautomaton Q A) : FreeMonoid A →* S.TransitionMonoid :=
  MonoidHom.mrangeRestrict S.transAction

/-- The transition morphism `S.transitionHom` is surjective. -/
theorem transitionHom_surjective (S : Semiautomaton Q A) :
    Function.Surjective S.transitionHom :=
  MonoidHom.mrangeRestrict_surjective S.transAction

/-- Apply an element `f : S.TransitionMonoid` to a state `q : Q`. -/
def applyTrans {S : Semiautomaton Q A} (f : S.TransitionMonoid) (q : Q) : Q :=
  MulOpposite.unop f.val q

@[simp]
theorem applyTrans_one (S : Semiautomaton Q A) (q : Q) :
    applyTrans (1 : S.TransitionMonoid) q = q := by
  rfl

@[simp]
theorem applyTrans_mul {S : Semiautomaton Q A} (f g : S.TransitionMonoid) (q : Q) :
    applyTrans (f * g) q = applyTrans g (applyTrans f q) := by
  rfl

@[simp]
theorem applyTrans_transitionHom (S : Semiautomaton Q A) (u : List A) (q : Q) :
    applyTrans (S.transitionHom (FreeMonoid.ofList u)) q = S.eval q u :=
  S.unop_transAction_ofList u q

theorem transitionMonoid_ext {S : Semiautomaton Q A} {f g : S.TransitionMonoid}
    (h : ∀ q : Q, applyTrans f q = applyTrans g q) : f = g :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

theorem applyTrans_pow_fix {S : Semiautomaton Q A} {f : S.TransitionMonoid} {q : Q}
    (hq : applyTrans f q = q) : ∀ k : ℕ, applyTrans (f ^ k) q = q
  | 0 => rfl
  | k + 1 => by rw [pow_succ, applyTrans_mul, applyTrans_pow_fix hq k, hq]

/-- A semiautomaton `S` is *counter-free* if whenever iterating a word `u` `n > 1` times fixes a
state `q`, reading `u` once already fixes `q`. -/
def IsCounterFree (S : Semiautomaton Q A) : Prop :=
  ∀ (q : Q) (u : List A) (n : ℕ), 1 < n →
    S.eval q (List.replicate n u).flatten = q → S.eval q u = q

/-- **McNaughton–Papert theorem**: a finite semiautomaton `S` is counter-free if and only if its
transition monoid `T(S)` is aperiodic. -/
theorem isCounterFree_iff_isAperiodicMonoid [Finite Q] (S : Semiautomaton Q A) :
    S.IsCounterFree ↔ IsAperiodicMonoid S.TransitionMonoid := by
  have hrep : ∀ (u : List A) (n : ℕ),
      S.transitionHom (FreeMonoid.ofList (List.replicate n u).flatten) =
        S.transitionHom (FreeMonoid.ofList u) ^ n := by
    intro u n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
  constructor
  · intro hcf
    obtain ⟨ω, hω⟩ := exists_isIdempotentPower S.TransitionMonoid
    refine ⟨ω, hω, fun f ↦ ?_⟩
    obtain ⟨w, rfl⟩ := S.transitionHom_surjective f
    let u := FreeMonoid.toList w
    have hwu : FreeMonoid.ofList u = w := FreeMonoid.ofList_toList w
    rw [← hwu]
    apply transitionMonoid_ext
    intro q
    let g := S.transitionHom (FreeMonoid.ofList u)
    let p := applyTrans (g ^ ω) q
    have hfix : S.eval p (List.replicate (2 * ω) u).flatten = p := by
      have : S.eval p (List.replicate (2 * ω) u).flatten = applyTrans (g ^ (2 * ω)) p := by
        rw [← applyTrans_transitionHom, hrep]
      rw [this, hω.pow_two_mul g]
      change applyTrans (g ^ ω) (applyTrans (g ^ ω) q) = applyTrans (g ^ ω) q
      rw [← applyTrans_mul, hω.mul_self g]
    have h2ω : 1 < 2 * ω := by have := hω.pos; omega
    have h1 : S.eval p u = p := hcf p u (2 * ω) h2ω hfix
    change applyTrans (g ^ (ω + 1)) q = p
    rw [pow_succ, applyTrans_mul]
    simpa [g, p] using h1
  · intro hA q u n hn hfix
    obtain ⟨ω, hω, hap⟩ := hA
    let g := S.transitionHom (FreeMonoid.ofList u)
    have hgn : applyTrans (g ^ n) q = q := by
      rw [← hrep u n, applyTrans_transitionHom]
      exact hfix
    have hgnk : ∀ k : ℕ, applyTrans (g ^ (n * k)) q = q := by
      intro k
      rw [pow_mul]
      exact applyTrans_pow_fix hgn k
    have hap_add : ∀ k : ℕ, g ^ (ω + k) = g ^ ω := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hap g]
    have hge : ω ≤ n * ω := by
      have : 1 * ω ≤ n * ω := Nat.mul_le_mul_right ω (by omega)
      simpa using this
    have hgω_eq : g ^ (n * ω) = g ^ ω := by
      rw [show n * ω = ω + (n * ω - ω) by omega]
      exact hap_add (n * ω - ω)
    have hgωq : applyTrans (g ^ ω) q = q := by rw [← hgω_eq]; exact hgnk ω
    calc
      S.eval q u = applyTrans g q := (S.applyTrans_transitionHom u q).symm
      _ = applyTrans g (applyTrans (g ^ ω) q) := by rw [hgωq]
      _ = applyTrans (g ^ (ω + 1)) q := by rw [pow_succ, applyTrans_mul]
      _ = applyTrans (g ^ ω) q := by rw [hap g]
      _ = q := hgωq

/-- **Five-state forbidden-pattern characterization of $\mathbf{DA}$ for semiautomata**: for any
finite semiautomaton `S = (Q, A, δ)`, `T(S) ∉ DA` if and only if there exist states
`p₀, p₁, p₂, r₁, r₂ : Q` with `p₀ ≠ p₂` and words `u, v : List A` mapping
`(p₀, p₁, p₂) ↦ (p₁, r₁, r₂)` under `u` and `(p₁, r₁, r₂) ↦ (p₀, p₂, p₂)` under `v`. -/
theorem not_isInDA_iff_forbiddenPattern [Finite Q] (S : Semiautomaton Q A) :
    ¬ IsInDA S.TransitionMonoid ↔
      ∃ p₀ p₁ p₂ r₁ r₂ : Q, p₀ ≠ p₂ ∧
        (∃ u : List A, S.eval p₀ u = p₁ ∧ S.eval p₁ u = r₁ ∧ S.eval p₂ u = r₂) ∧
        (∃ v : List A, S.eval p₁ v = p₀ ∧ S.eval r₁ v = p₂ ∧ S.eval r₂ v = p₂) := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower S.TransitionMonoid
  constructor
  · intro hnot
    have hex : ∃ x y : S.TransitionMonoid, (x * y) ^ ω * x * (x * y) ^ ω ≠ (x * y) ^ ω := by
      by_contra hall
      push Not at hall
      exact hnot ⟨ω, hω, hall⟩
    obtain ⟨x, y, hne⟩ := hex
    have hex_q : ∃ q : Q,
        applyTrans ((x * y) ^ ω * x * (x * y) ^ ω) q ≠ applyTrans ((x * y) ^ ω) q := by
      by_contra hq
      push Not at hq
      exact hne (transitionMonoid_ext hq)
    obtain ⟨q, hq⟩ := hex_q
    let e := (x * y) ^ ω
    have hee : e * e = e := hω.mul_self (x * y)
    let a := e * x
    let b := y * (x * y) ^ (ω - 1)
    have hab : a * b = e := by
      have hω1 : (ω - 1) + 1 = ω := by have := hω.pos; omega
      calc
        e * x * (y * (x * y) ^ (ω - 1)) = e * ((x * y) * (x * y) ^ (ω - 1)) := by
          simp only [mul_assoc]
        _ = e * e := by rw [← pow_succ', hω1]
        _ = e := hee
    obtain ⟨wu, hwu⟩ := S.transitionHom_surjective a
    obtain ⟨wv, hwv⟩ := S.transitionHom_surjective b
    let u := FreeMonoid.toList wu
    let v := FreeMonoid.toList wv
    have hu : ∀ s : Q, S.eval s u = applyTrans a s := fun s ↦ by
      rw [← applyTrans_transitionHom, FreeMonoid.ofList_toList, hwu]
    have hv : ∀ s : Q, S.eval s v = applyTrans b s := fun s ↦ by
      rw [← applyTrans_transitionHom, FreeMonoid.ofList_toList, hwv]
    let p₀ := applyTrans e q
    let p₁ := applyTrans a p₀
    let p₂ := applyTrans e p₁
    let r₁ := applyTrans a p₁
    let r₂ := applyTrans a p₂
    have hep₀ : applyTrans e p₀ = p₀ := by
      change applyTrans e (applyTrans e q) = applyTrans e q
      rw [← applyTrans_mul, hee]
    have hep₂ : applyTrans e p₂ = p₂ := by
      change applyTrans e (applyTrans e p₁) = applyTrans e p₁
      rw [← applyTrans_mul, hee]
    have hp₂_eq : p₂ = applyTrans (e * x * e) q := by
      change applyTrans e (applyTrans (e * x) (applyTrans e q)) = applyTrans (e * x * e) q
      rw [← applyTrans_mul, ← applyTrans_mul, ← mul_assoc e (e * x), ← mul_assoc e e, hee]
    refine ⟨p₀, p₁, p₂, r₁, r₂, fun h02 ↦ hq (hp₂_eq.symm.trans h02.symm),
      ⟨u, hu p₀, hu p₁, hu p₂⟩, ⟨v, ?_, ?_, ?_⟩⟩
    · rw [hv p₁]; change applyTrans b (applyTrans a p₀) = p₀; rw [← applyTrans_mul, hab, hep₀]
    · rw [hv r₁]; change applyTrans b (applyTrans a p₁) = p₂; rw [← applyTrans_mul, hab]
    · rw [hv r₂]; change applyTrans b (applyTrans a p₂) = p₂; rw [← applyTrans_mul, hab, hep₂]
  · rintro ⟨p₀, p₁, p₂, r₁, r₂, hne, ⟨u, hu₀, hu₁, hu₂⟩, ⟨v, hv₁, hvr₁, hvr₂⟩⟩ hDA
    let x := S.transitionHom (FreeMonoid.ofList u)
    let y := S.transitionHom (FreeMonoid.ofList v)
    have hxy0 : applyTrans (x * y) p₀ = p₀ := by
      simp [x, y, hu₀, hv₁]
    have hxy2 : applyTrans (x * y) p₂ = p₂ := by
      simp [x, y, hu₂, hvr₂]
    have hxy1 : applyTrans (x * y) p₁ = p₂ := by
      simp [x, y, hu₁, hvr₁]
    have hpow0 : applyTrans ((x * y) ^ ω) p₀ = p₀ := applyTrans_pow_fix hxy0 ω
    have hpow1 : applyTrans ((x * y) ^ ω) p₁ = p₂ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hω.pos.ne'
      rw [pow_succ', applyTrans_mul, hxy1, applyTrans_pow_fix hxy2 k]
    have heq : applyTrans ((x * y) ^ ω * x * (x * y) ^ ω) p₀ = applyTrans ((x * y) ^ ω) p₀ :=
      congrArg (fun f ↦ applyTrans f p₀) (hDA.eq_of_isIdempotentPower hω x y)
    rw [applyTrans_mul, applyTrans_mul, hpow0] at heq
    have hxp0 : applyTrans x p₀ = p₁ := by simp [x, hu₀]
    rw [hxp0, hpow1] at heq
    exact hne heq.symm

end Semiautomaton

end Semiautomaton

end Monoid

end PaperLib
