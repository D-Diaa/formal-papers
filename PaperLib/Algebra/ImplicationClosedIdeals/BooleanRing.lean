module

public import PaperLib.Algebra.ImplicationClosedIdeals.Deductive
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Order.PrimeIdeal
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Algebraic Detachment in Unital Rings and the Boole–Stone Ideal Isomorphism

Every associative unital ring `R` carries a polynomial co-implication analog `x * (1 - y)`, linking
`x`, `y`, and `x * (1 - y)` via the linear identity `x = x * (1 - y) + x * y`. This module studies
subsets of `R` closed under implication detachment (`y ∈ s` and `x * (1 - y) ∈ s` imply `x ∈ s`)
and establishes the full Boole–Stone dictionary between ring ideals of a Boolean ring `R` and order
ideals of its associated Boolean algebra `AsBoolAlg R`:

- Implication-detachment closure (`Ring.IsImpDetachmentClosed`) in associative unital rings, its
  stability under intersections, directed unions, and unital ring homomorphic preimages,
  universal necessity for left ideals (`Ideal.isImpDetachmentClosed`), unit collapse at `1`, and
  multiplicative absorption for idempotent-like pairs `x * y = x`.
- The explicit non-Boolean counterexample `{(0 : ℤ), 3} ⊆ ℤ`, which contains `0` and is closed
  under implication detachment yet fails additive and scalar closure and hence is not the
  underlying set of any ideal of `ℤ` (`Ring.exists_zero_mem_isImpDetachmentClosed_not_ideal_int`).
- Equivalence of implication-detachment closure in a Boolean ring `R` with co-implication
  detachment closure in `AsBoolAlg R` (`BooleanRing.isCoimpClosed_preimage_ofBoolAlg_iff`,
  `BooleanRing.isImpDetachmentClosed_preimage_toBoolAlg_iff`), together with the characterization
  and explicit constructor of ideals in `R` from `0`-membership and implication-detachment closure
  (`BooleanRing.idealOfImpDetachmentClosed`, `BooleanRing.exists_ideal_coe_eq_iff`).
- The explicit Boole–Stone order isomorphism
  `BooleanRing.idealOrderIso R : Ideal R ≃o Order.Ideal (AsBoolAlg R)` preserving lattice bounds,
  meets, joins, principal ideals, properness, primality, and maximality, the equivalence of prime
  and maximal ideals in Boolean rings (`BooleanRing.isPrime_iff_isMaximal`), the negation dichotomy
  `I ⊔ Ideal.span {a} = ⊤ ↔ 1 - a ∈ I` (`BooleanRing.sup_span_singleton_eq_top_iff`), and a
  nontrivial separation witness on `Bool × Bool`
  (`BooleanRing.exists_proper_prime_and_nonprime_ideal_boolProd`).

## Main declarations

- `Ring.IsImpDetachmentClosed`: detachment closure predicate `y ∈ s → x * (1 - y) ∈ s → x ∈ s` on
  subsets of an associative unital ring.
- `Ideal.isImpDetachmentClosed`, `Ring.IsImpDetachmentClosed.eq_univ_of_zero_mem_of_one_mem`,
  `Ring.IsImpDetachmentClosed.mem_of_mul_eq_self`: universal necessity for left ideals, unit
  collapse, and absorption under `x * y = x`.
- `Ring.isImpDetachmentClosed_zero_three_int`, `Ring.not_exists_ideal_int_coe_eq_zero_three`,
  `Ring.exists_zero_mem_isImpDetachmentClosed_not_ideal_int`: arithmetic counterexample over `ℤ`.
- `BooleanRing.isCoimpClosed_preimage_ofBoolAlg_iff`,
  `BooleanRing.isImpDetachmentClosed_preimage_toBoolAlg_iff`,
  `BooleanRing.idealOfImpDetachmentClosed`, `BooleanRing.exists_ideal_coe_eq_iff`: detachment
  characterization and constructor for ideals in Boolean rings.
- `BooleanRing.idealOrderIso`, `BooleanRing.idealOrderIso_span_singleton`,
  `BooleanRing.idealOrderIso_isProper_iff`, `BooleanRing.idealOrderIso_isPrime_iff`,
  `BooleanRing.idealOrderIso_isMaximal_iff`, `BooleanRing.isPrime_iff_isMaximal`,
  `BooleanRing.sup_span_singleton_eq_top_iff`: Boole–Stone ideal order isomorphism, prime-maximal
  dictionary, and negation dichotomy.
- `Prod.instBooleanRing`, `BooleanRing.isPrime_span_true_false_boolProd`,
  `BooleanRing.not_isPrime_bot_boolProd`,
  `BooleanRing.exists_proper_prime_and_nonprime_ideal_boolProd`: product `BooleanRing` instance and
  concrete separation witnesses on `Bool × Bool`.
-/

@[expose] public section

namespace Ring

section UnitalRing

variable {R : Type*} [Ring R]

/-- A subset `s` of an associative unital ring `R` is implication-detachment-closed if whenever
`y ∈ s` and `x * (1 - y) ∈ s`, one also has `x ∈ s`. -/
def IsImpDetachmentClosed (s : Set R) : Prop :=
  ∀ ⦃x y : R⦄, y ∈ s → x * (1 - y) ∈ s → x ∈ s

/-- Definitional equality for `Ring.IsImpDetachmentClosed`. -/
lemma isImpDetachmentClosed_def (s : Set R) :
    IsImpDetachmentClosed s = (∀ ⦃x y : R⦄, y ∈ s → x * (1 - y) ∈ s → x ∈ s) :=
  rfl

/-- Unfolding equivalence for `Ring.IsImpDetachmentClosed`. -/
lemma isImpDetachmentClosed_iff {s : Set R} :
    IsImpDetachmentClosed s ↔ ∀ ⦃x y : R⦄, y ∈ s → x * (1 - y) ∈ s → x ∈ s :=
  Iff.rfl

/-- The empty set in an associative unital ring is implication-detachment-closed. -/
@[simp]
theorem isImpDetachmentClosed_empty : IsImpDetachmentClosed (∅ : Set R) :=
  fun _ _ hy _ ↦ False.elim hy

/-- The universal set in an associative unital ring is implication-detachment-closed. -/
@[simp]
theorem isImpDetachmentClosed_univ : IsImpDetachmentClosed (Set.univ : Set R) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Binary intersection preserves implication-detachment closure in an associative unital ring. -/
theorem IsImpDetachmentClosed.inter {s t : Set R} (hs : IsImpDetachmentClosed s)
    (ht : IsImpDetachmentClosed t) : IsImpDetachmentClosed (s ∩ t) :=
  fun _ _ hy hxy ↦ ⟨hs hy.1 hxy.1, ht hy.2 hxy.2⟩

/-- Arbitrary set-system intersection preserves implication-detachment closure in an associative
unital ring. -/
theorem isImpDetachmentClosed_sInter {S : Set (Set R)}
    (hS : ∀ s ∈ S, IsImpDetachmentClosed s) : IsImpDetachmentClosed (⋂₀ S) :=
  fun _ _ hy hxy s hs ↦ hS s hs (hy s hs) (hxy s hs)

/-- Indexed intersection preserves implication-detachment closure in an associative unital ring. -/
theorem isImpDetachmentClosed_iInter {ι : Sort*} {f : ι → Set R}
    (hf : ∀ i, IsImpDetachmentClosed (f i)) : IsImpDetachmentClosed (⋂ i, f i) :=
  isImpDetachmentClosed_sInter <| Set.forall_mem_range.2 hf

/-- A directed union of implication-detachment-closed subsets of `R` is
implication-detachment-closed. -/
theorem isImpDetachmentClosed_iUnion_of_directed {ι : Sort*} {f : ι → Set R}
    (hdir : Directed (· ≤ ·) f) (hf : ∀ i, IsImpDetachmentClosed (f i)) :
    IsImpDetachmentClosed (⋃ i, f i) := by
  intro x y hy hxy
  rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
  rcases Set.mem_iUnion.1 hxy with ⟨j, hxyj⟩
  rcases hdir i j with ⟨k, hik, hjk⟩
  exact Set.mem_iUnion.2 ⟨k, hf k (hik hyi) (hjk hxyj)⟩

/-- Preimage under a unital ring homomorphism preserves implication-detachment closure. -/
theorem IsImpDetachmentClosed.preimage_ringHom {R' : Type*} [Ring R'] {t : Set R'}
    (ht : IsImpDetachmentClosed t) (f : R →+* R') : IsImpDetachmentClosed (f ⁻¹' t) := by
  intro x y hy hxy
  rw [Set.mem_preimage, map_mul, map_sub, map_one] at hxy
  exact ht hy hxy

/-- If an implication-detachment-closed subset `s` of an associative unital ring contains both `0`
and `1`, then `s` equals the entire ring `Set.univ`. -/
theorem IsImpDetachmentClosed.eq_univ_of_zero_mem_of_one_mem {s : Set R} (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hs : IsImpDetachmentClosed s) : s = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ hs h1 ?_
  simpa only [sub_self, mul_zero] using h0

/-- If `s` contains `0` and is implication-detachment-closed in an associative unital ring, then
`y ∈ s` and `x * y = x` imply `x ∈ s`. -/
theorem IsImpDetachmentClosed.mem_of_mul_eq_self {s : Set R} (h0 : 0 ∈ s)
    (hs : IsImpDetachmentClosed s) {x y : R} (hy : y ∈ s) (hxy : x * y = x) : x ∈ s := by
  refine hs hy ?_
  rw [mul_sub, mul_one, hxy, sub_self]
  exact h0

end UnitalRing

end Ring

/-- Every left ideal of an associative unital ring is implication-detachment-closed. -/
theorem Ideal.isImpDetachmentClosed {R : Type*} [Ring R] (I : Ideal R) :
    Ring.IsImpDetachmentClosed (I : Set R) := by
  intro x y hy hxy
  have hmul : x * y ∈ I := by
    simpa only [smul_eq_mul] using I.smul_mem x hy
  have hsum : x * (1 - y) + x * y ∈ I := I.add_mem hxy hmul
  rwa [mul_sub, mul_one, sub_add_cancel] at hsum

namespace Ring

section IntCounterexample

/-- Over `ℤ`, the two-element subset `{0, 3}` is implication-detachment-closed because `y = 3`
forces `x * (1 - 3) = -2 * x ∈ {0, 3}`, which has only the integer solution `x = 0`. -/
theorem isImpDetachmentClosed_zero_three_int :
    IsImpDetachmentClosed ({(0 : ℤ), 3} : Set ℤ) := by
  intro x y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hxy ⊢
  rcases hy with rfl | rfl
  · simpa using hxy
  · omega

/-- The two-element subset `{0, 3} ⊆ ℤ` is not the underlying set of any ideal of `ℤ` because
`3 + 3 = 6 ∉ {0, 3}`. -/
theorem not_exists_ideal_int_coe_eq_zero_three :
    ¬ ∃ I : Ideal ℤ, (I : Set ℤ) = {(0 : ℤ), 3} := by
  rintro ⟨I, hI⟩
  have h3 : (3 : ℤ) ∈ I := by
    rw [← SetLike.mem_coe, hI]
    simp
  have h6 : (3 : ℤ) + 3 ∈ ({(0 : ℤ), 3} : Set ℤ) := by
    rw [← hI]
    exact I.add_mem h3 h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h6
  omega

/-- Over the non-Boolean commutative ring `ℤ`, there exists a subset containing `0` that is closed
under implication detachment yet is not the underlying set of any ideal of `ℤ`. -/
theorem exists_zero_mem_isImpDetachmentClosed_not_ideal_int :
    ∃ s : Set ℤ, 0 ∈ s ∧ IsImpDetachmentClosed s ∧ ¬ ∃ I : Ideal ℤ, (I : Set ℤ) = s :=
  ⟨{(0 : ℤ), 3}, by simp, isImpDetachmentClosed_zero_three_int,
    not_exists_ideal_int_coe_eq_zero_three⟩

end IntCounterexample

end Ring

namespace Prod

/-- The Cartesian product of two Boolean rings is a Boolean ring under coordinatewise operations. -/
instance instBooleanRing {R S : Type*} [BooleanRing R] [BooleanRing S] :
    BooleanRing (R × S) where
  isIdempotentElem x := Prod.ext (BooleanRing.mul_self x.1) (BooleanRing.mul_self x.2)

end Prod

namespace BooleanRing

section DetachmentIdeals

variable {R : Type*} [BooleanRing R]

/-- For a Boolean ring `R`, co-implication detachment closure of `ofBoolAlg ⁻¹' s` in the
associated Boolean algebra `AsBoolAlg R` is equivalent to implication-detachment closure of `s` in
`R`. -/
@[simp]
theorem isCoimpClosed_preimage_ofBoolAlg_iff {s : Set R} :
    (ofBoolAlg ⁻¹' s).IsCoimpClosed ↔ Ring.IsImpDetachmentClosed s := by
  rw [Set.isCoimpClosed_iff, Ring.isImpDetachmentClosed_iff]
  refine ⟨fun h x y hy hxy ↦ ?_, fun h x y hy hxy ↦ ?_⟩
  · refine h (x := toBoolAlg x) (y := toBoolAlg y) hy ?_
    simpa only [Set.mem_preimage, ofBoolAlg_sdiff, ofBoolAlg_toBoolAlg, ← sub_eq_add] using hxy
  · refine h (x := ofBoolAlg x) (y := ofBoolAlg y) hy ?_
    simpa only [Set.mem_preimage, ofBoolAlg_sdiff, ← sub_eq_add] using hxy

/-- For a Boolean ring `R`, implication-detachment closure of `toBoolAlg ⁻¹' t` in `R` is
equivalent to co-implication detachment closure of `t` in `AsBoolAlg R`. -/
@[simp]
theorem isImpDetachmentClosed_preimage_toBoolAlg_iff {t : Set (AsBoolAlg R)} :
    Ring.IsImpDetachmentClosed (toBoolAlg ⁻¹' t) ↔ t.IsCoimpClosed := by
  rw [← isCoimpClosed_preimage_ofBoolAlg_iff]
  rfl

/-- Construct a ring ideal of a Boolean ring `R` from `0`-membership and implication-detachment
closure. -/
def idealOfImpDetachmentClosed {s : Set R} (h0 : 0 ∈ s) (hs : Ring.IsImpDetachmentClosed s) :
    Ideal R where
  carrier := s
  zero_mem' := h0
  smul_mem' r y hy := by
    rw [smul_eq_mul]
    refine hs.mem_of_mul_eq_self h0 hy ?_
    rw [mul_assoc, mul_self]
  add_mem' {x y} hx hy := by
    have hcoimp : (ofBoolAlg ⁻¹' s).IsCoimpClosed := isCoimpClosed_preimage_ofBoolAlg_iff.2 hs
    have hsup : toBoolAlg x ⊔ toBoolAlg y ∈ ofBoolAlg ⁻¹' s :=
      (hcoimp.supClosed_of_bot_mem h0) hx hy
    have hjoin : x + y + x * y ∈ s := by
      simpa only [Set.mem_preimage, ofBoolAlg_sup, ofBoolAlg_toBoolAlg] using hsup
    refine hs.mem_of_mul_eq_self h0 hjoin ?_
    calc
      (x + y) * (x + y + x * y)
        = x * x + y * y + (x * y + x * (x * y)) + (y * x + y * (x * y)) := by ring
      _ = x + y + (x * y + x * y) + (x * y + x * y) := by
          rw [mul_self, mul_self, ← mul_assoc, mul_self, mul_comm y x, ← mul_assoc,
            mul_comm y x, mul_assoc, mul_self]
      _ = x + y := by simp only [add_self, add_zero]

/-- Definitional equality for `BooleanRing.idealOfImpDetachmentClosed`. -/
lemma idealOfImpDetachmentClosed_def {s : Set R} (h0 : 0 ∈ s)
    (hs : Ring.IsImpDetachmentClosed s) :
    idealOfImpDetachmentClosed h0 hs =
      { carrier := s
        zero_mem' := h0
        smul_mem' := (idealOfImpDetachmentClosed h0 hs).smul_mem'
        add_mem' := (idealOfImpDetachmentClosed h0 hs).add_mem' } :=
  rfl

/-- Membership in `BooleanRing.idealOfImpDetachmentClosed` coincides with membership in the
underlying set `s`. -/
@[simp, grind =]
lemma mem_idealOfImpDetachmentClosed {s : Set R} (h0 : 0 ∈ s) (hs : Ring.IsImpDetachmentClosed s)
    {x : R} : x ∈ idealOfImpDetachmentClosed h0 hs ↔ x ∈ s :=
  Iff.rfl

/-- Coercing `BooleanRing.idealOfImpDetachmentClosed` to `Set R` recovers the underlying set `s`. -/
@[simp]
lemma coe_idealOfImpDetachmentClosed {s : Set R} (h0 : 0 ∈ s)
    (hs : Ring.IsImpDetachmentClosed s) :
    (idealOfImpDetachmentClosed h0 hs : Set R) = s :=
  rfl

/-- In a Boolean ring `R`, a subset `s ⊆ R` is the underlying set of an ideal if and only if
`0 ∈ s` and `s` is implication-detachment-closed. -/
theorem exists_ideal_coe_eq_iff (s : Set R) :
    (∃ I : Ideal R, (I : Set R) = s) ↔ 0 ∈ s ∧ Ring.IsImpDetachmentClosed s :=
  ⟨fun ⟨I, hI⟩ ↦ hI ▸ ⟨I.zero_mem, I.isImpDetachmentClosed⟩,
    fun ⟨h0, hs⟩ ↦ ⟨idealOfImpDetachmentClosed h0 hs, rfl⟩⟩

end DetachmentIdeals

section BooleStoneIdealOrderIso

/-- The explicit Boole–Stone order isomorphism between the lattice of ring ideals of a
Boolean ring `R` and the lattice of order ideals of its associated Boolean algebra `AsBoolAlg R`,
acting as the identity on underlying subsets. -/
def idealOrderIso (R : Type*) [BooleanRing R] : Ideal R ≃o Order.Ideal (AsBoolAlg R) where
  toFun I :=
    Order.Ideal.ofCoimpClosed (s := ofBoolAlg ⁻¹' (I : Set R)) I.zero_mem
      (isCoimpClosed_preimage_ofBoolAlg_iff.2 I.isImpDetachmentClosed)
  invFun J :=
    idealOfImpDetachmentClosed (s := toBoolAlg ⁻¹' (J : Set (AsBoolAlg R))) J.bot_mem
      (isImpDetachmentClosed_preimage_toBoolAlg_iff.2 J.isCoimpClosed)
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

variable {R : Type*} [BooleanRing R]

/-- Definitional characterization of `BooleanRing.idealOrderIso` on underlying sets. -/
lemma idealOrderIso_def (I : Ideal R) :
    (idealOrderIso R I : Set (AsBoolAlg R)) = ofBoolAlg ⁻¹' (I : Set R) :=
  rfl

/-- An element `x : AsBoolAlg R` belongs to `BooleanRing.idealOrderIso R I` if and only if
`ofBoolAlg x ∈ I`. -/
@[simp, grind =]
theorem mem_idealOrderIso_iff {I : Ideal R} {x : AsBoolAlg R} :
    x ∈ idealOrderIso R I ↔ ofBoolAlg x ∈ I :=
  Iff.rfl

/-- An element `r : R` belongs to `(BooleanRing.idealOrderIso R).symm J` if and only if
`toBoolAlg r ∈ J`. -/
@[simp, grind =]
theorem mem_idealOrderIso_symm_iff {J : Order.Ideal (AsBoolAlg R)} {r : R} :
    r ∈ (idealOrderIso R).symm J ↔ toBoolAlg r ∈ J :=
  Iff.rfl

/-- The Boole–Stone ideal order isomorphism preserves the bottom ideal. -/
theorem idealOrderIso_bot : idealOrderIso R (⊥ : Ideal R) = ⊥ :=
  map_bot (idealOrderIso R)

/-- The Boole–Stone ideal order isomorphism preserves the top ideal. -/
theorem idealOrderIso_top : idealOrderIso R (⊤ : Ideal R) = ⊤ :=
  map_top (idealOrderIso R)

/-- The Boole–Stone ideal order isomorphism preserves binary meets (intersections). -/
theorem idealOrderIso_inf (I J : Ideal R) :
    idealOrderIso R (I ⊓ J) = idealOrderIso R I ⊓ idealOrderIso R J :=
  map_inf (idealOrderIso R) I J

/-- The Boole–Stone ideal order isomorphism preserves binary joins (ideal sums). -/
theorem idealOrderIso_sup (I J : Ideal R) :
    idealOrderIso R (I ⊔ J) = idealOrderIso R I ⊔ idealOrderIso R J :=
  map_sup (idealOrderIso R) I J

/-- The Boole–Stone ideal order isomorphism carries every principal ring ideal `Ideal.span {a}` to
the principal order ideal `Order.Ideal.principal (toBoolAlg a)`. -/
@[simp]
theorem idealOrderIso_span_singleton (a : R) :
    idealOrderIso R (Ideal.span {a}) = Order.Ideal.principal (toBoolAlg a) := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_idealOrderIso_iff, Ideal.mem_span_singleton, Order.Ideal.mem_principal,
    ← ofBoolAlg_mul_ofBoolAlg_eq_left_iff, ofBoolAlg_toBoolAlg]
  refine ⟨?_, fun h ↦ ⟨ofBoolAlg x, by rw [mul_comm, h]⟩⟩
  rintro ⟨r, hr⟩
  calc
    ofBoolAlg x * a = (a * r) * a := by rw [hr]
    _ = a * a * r := by ring
    _ = a * r := by rw [mul_self]
    _ = ofBoolAlg x := hr.symm

/-- Under `BooleanRing.idealOrderIso`, proper order ideals correspond to proper ring ideals
(`I ≠ ⊤`). -/
theorem idealOrderIso_isProper_iff {I : Ideal R} :
    (idealOrderIso R I).IsProper ↔ I ≠ ⊤ := by
  rw [Order.Ideal.isProper_iff_ne_top, ne_eq, map_eq_top_iff]

/-- Under `BooleanRing.idealOrderIso`, prime order ideals of `AsBoolAlg R` correspond to prime ring
ideals of `R`. -/
theorem idealOrderIso_isPrime_iff {I : Ideal R} :
    (idealOrderIso R I).IsPrime ↔ I.IsPrime := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨idealOrderIso_isProper_iff.1 h.toIsProper, fun {x y} hxy ↦ ?_⟩
    have hinf : toBoolAlg x ⊓ toBoolAlg y ∈ idealOrderIso R I := by
      simpa only [mem_idealOrderIso_iff, ofBoolAlg_inf, ofBoolAlg_toBoolAlg] using hxy
    exact h.mem_or_mem hinf
  · have hprop : (idealOrderIso R I).IsProper := idealOrderIso_isProper_iff.2 h.ne_top
    refine Order.Ideal.IsPrime.of_mem_or_mem fun {x y} hxy ↦ ?_
    rw [mem_idealOrderIso_iff, ofBoolAlg_inf] at hxy
    exact h.mem_or_mem hxy

/-- Under `BooleanRing.idealOrderIso`, maximal order ideals of `AsBoolAlg R` correspond to maximal
ring ideals of `R`. -/
theorem idealOrderIso_isMaximal_iff {I : Ideal R} :
    (idealOrderIso R I).IsMaximal ↔ I.IsMaximal := by
  rw [Order.Ideal.isMaximal_iff_isCoatom, Ideal.isMaximal_def, OrderIso.isCoatom_iff]

/-- In any Boolean ring `R`, an ideal is prime if and only if it is maximal. -/
theorem isPrime_iff_isMaximal {I : Ideal R} : I.IsPrime ↔ I.IsMaximal := by
  rw [← idealOrderIso_isPrime_iff, ← idealOrderIso_isMaximal_iff]
  exact ⟨fun h ↦ @Order.Ideal.IsPrime.isMaximal _ _ _ h,
    fun h ↦ @Order.Ideal.IsMaximal.isPrime _ _ _ h⟩

/-- Negation dichotomy in a Boolean ring `R`: adjoining `a` to an ideal `I` collapses to the
improper ideal `⊤` if and only if `1 - a ∈ I`. -/
theorem sup_span_singleton_eq_top_iff {I : Ideal R} {a : R} :
    I ⊔ Ideal.span {a} = ⊤ ↔ 1 - a ∈ I := by
  rw [← map_eq_top_iff (idealOrderIso R), map_sup, idealOrderIso_span_singleton,
    Order.Ideal.sup_principal_eq_top_iff_hnot_mem, hnot_eq_compl, mem_idealOrderIso_iff,
    ofBoolAlg_compl, ofBoolAlg_toBoolAlg, ← sub_eq_add]

end BooleStoneIdealOrderIso

section BoolProdWitnesses

/-- In the 4-element Boolean ring `Bool × Bool`, the principal ideal generated by `(true, false)`
is prime (and hence proper and maximal). -/
theorem isPrime_span_true_false_boolProd :
    (Ideal.span {((true, false) : Bool × Bool)}).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : ((true, true) : Bool × Bool) ∈ Ideal.span {((true, false) : Bool × Bool)} :=
      (Ideal.eq_top_iff_one _).mp htop
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨⟨r₁, r₂⟩, hr⟩
    have hr₂ := congrArg Prod.snd hr
    simp [Bool.mul_eq_and] at hr₂
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
    rw [Ideal.mem_span_singleton] at hxy ⊢
    rw [Ideal.mem_span_singleton]
    rcases hxy with ⟨⟨r₁, r₂⟩, hr⟩
    have hr₂ : (x₂ && y₂) = false := by
      simpa [Bool.mul_eq_and] using (congrArg Prod.snd hr).symm
    cases x₂ <;> cases y₂
    · left
      exact ⟨(x₁, false), by ext <;> simp [Bool.mul_eq_and]⟩
    · left
      exact ⟨(x₁, false), by ext <;> simp [Bool.mul_eq_and]⟩
    · right
      exact ⟨(y₁, false), by ext <;> simp [Bool.mul_eq_and]⟩
    · simp at hr₂

/-- In the 4-element Boolean ring `Bool × Bool`, the bottom ideal `⊥` is not prime because
`(true, false) * (false, true) = 0 ∈ ⊥` while neither factor belongs to `⊥`. -/
theorem not_isPrime_bot_boolProd : ¬ (⊥ : Ideal (Bool × Bool)).IsPrime := by
  intro hbot
  have hmul : ((true, false) : Bool × Bool) * (false, true) ∈ (⊥ : Ideal (Bool × Bool)) := by
    have hz : ((true, false) : Bool × Bool) * (false, true) = 0 := by
      ext <;> rfl
    rw [hz]
    exact Submodule.zero_mem ⊥
  rcases hbot.mem_or_mem hmul with h1 | h2
  · rw [Submodule.mem_bot] at h1
    exact Bool.noConfusion (congrArg Prod.fst h1)
  · rw [Submodule.mem_bot] at h2
    exact Bool.noConfusion (congrArg Prod.snd h2)

/-- Concrete nontrivial separation witness in the 4-element Boolean ring `Bool × Bool`: the
principal ideal generated by `(true, false)` is proper, prime, and maximal, whereas the bottom ideal
`⊥` is proper (`⊥ ≠ ⊤`) but neither prime nor maximal. -/
theorem exists_proper_prime_and_nonprime_ideal_boolProd :
    ∃ P Q : Ideal (Bool × Bool),
      P ≠ ⊤ ∧ P.IsPrime ∧ P.IsMaximal ∧ Q ≠ ⊤ ∧ ¬ Q.IsPrime ∧ ¬ Q.IsMaximal :=
  ⟨Ideal.span {((true, false) : Bool × Bool)}, ⊥,
    isPrime_span_true_false_boolProd.ne_top,
    isPrime_span_true_false_boolProd,
    isPrime_iff_isMaximal.mp isPrime_span_true_false_boolProd,
    bot_ne_top,
    not_isPrime_bot_boolProd,
    mt isPrime_iff_isMaximal.mpr not_isPrime_bot_boolProd⟩

end BoolProdWitnesses

end BooleanRing
