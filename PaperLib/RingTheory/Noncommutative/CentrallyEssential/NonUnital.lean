module

public import PaperLib.RingTheory.Noncommutative.CentrallyEssential.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import TauCeti.Algebra.Module.Submodule.Essential

/-!
# Non-Unital Centrally Essential Rings

This module develops the general theory of associative (not necessarily unital)
*centrally essential* rings, bridging to the unital theory in
`PaperLib.RingTheory.Noncommutative.CentrallyEssential.Basic`:

- **Definition and structural closure (`PaperLib.NonUnitalRing.IsCentrallyEssential`)**: an
  associative ring `R` is centrally essential if every non-central element
  `a ∉ NonUnitalSubring.center R` satisfies `a * x = y` for some nonzero central elements
  `x, y ∈ NonUnitalSubring.center R`; equivalently, either `R` is commutative or every non-central
  element admits such a right central multiple.
- **Unital essential-extension characterization and bridge**: over a unital associative ring `R`,
  `PaperLib.NonUnitalRing.IsCentrallyEssential R` is equivalent to
  `PaperLib.NonUnitalRing.centerSubmodule R` being an essential `(Subring.center R)`-submodule of
  `R` (`TauCeti.IsEssential`). When `[Nontrivial R]`, this coincides with
  `PaperLib.Ring.IsCentrallyEssential R`.
- **Zero-divisors and idempotents**: in any (possibly non-unital) centrally essential ring,
  one-sided zero-divisors are two-sided, and every idempotent element is central.
- **Commutativity of semiprime centrally essential rings**: every (possibly non-unital)
  semiprime centrally essential ring is commutative (`NonUnitalSubring.center R = ⊤`).

## Main definitions

* `PaperLib.NonUnitalRing.IsCentrallyEssential`, `PaperLib.NonUnitalRing.centerSubmodule`.

## Main results

* `PaperLib.NonUnitalRing.isCentrallyEssential_iff`,
  `PaperLib.NonUnitalRing.isCentrallyEssential_iff_comm_or_exists`,
  `PaperLib.RingEquiv.nonUnitalIsCentrallyEssential_iff`,
  `PaperLib.NonUnitalRing.IsCentrallyEssential.prod`.
* `PaperLib.NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero`,
  `PaperLib.NonUnitalRing.isCentrallyEssential_iff_isEssential_centerSubmodule`,
  `PaperLib.NonUnitalRing.isCentrallyEssential_iff_ring`,
  `PaperLib.NonUnitalRing.isCentrallyEssential_iff_isEssential_one`.
* `PaperLib.NonUnitalRing.IsCentrallyEssential.nonZeroDivisorsLeft_eq_right`,
  `PaperLib.NonUnitalRing.IsCentrallyEssential.isIdempotentElem_mem_center`,
  `PaperLib.NonUnitalRing.IsCentrallyEssential.mul_comm_of_isSemiprimeRing`,
  `PaperLib.NonUnitalRing.IsCentrallyEssential.center_eq_top_of_isSemiprimeRing`.

## References

* V. T. Markov and A. A. Tuganbaev, *Centrally essential rings*, Discrete Math. Appl. **29**
  (2019), 189–194.
* O. V. Lyubimtsev and A. A. Tuganbaev, *Centrally essential rings and semigroup algebras*,
  Lobachevskii J. Math. (2020).
-/

public section

namespace PaperLib

/-! ### 1. Definition, basic API, isomorphism invariance, and product closure -/

namespace NonUnitalRing

section DefinitionAndClosure

/-- An associative (possibly non-unital) ring `R` is *centrally essential* if every non-central
element `a ∉ NonUnitalSubring.center R` satisfies `a * x = y` for some nonzero central elements
`x, y ∈ NonUnitalSubring.center R`. -/
class IsCentrallyEssential (R : Type*) [NonUnitalRing R] : Prop where
  /-- Every non-central element `a` admits nonzero central elements `x, y` with `a * x = y`. -/
  exists_mul_mem_center' :
    ∀ a : R, a ∉ NonUnitalSubring.center R →
      ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
        x ≠ 0 ∧ y ≠ 0 ∧ a * x = y

section BasicAPI

variable {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]

/-- Definitional expansion of `PaperLib.NonUnitalRing.IsCentrallyEssential R`. -/
theorem isCentrallyEssential_def :
    IsCentrallyEssential R ↔
      ∀ a : R, a ∉ NonUnitalSubring.center R →
        ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
          x ≠ 0 ∧ y ≠ 0 ∧ a * x = y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `PaperLib.NonUnitalRing.IsCentrallyEssential R`. -/
@[grind =]
theorem isCentrallyEssential_iff :
    IsCentrallyEssential R ↔
      ∀ a : R, a ∉ NonUnitalSubring.center R →
        ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
          x ≠ 0 ∧ y ≠ 0 ∧ a * x = y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Disjunctive characterization of `NonUnitalRing.IsCentrallyEssential R`: either `R` is
commutative or every non-central element has a nonzero central right multiple lying in the
center. -/
theorem isCentrallyEssential_iff_comm_or_exists :
    IsCentrallyEssential R ↔
      (∀ a b : R, a * b = b * a) ∨
        ∀ a : R, a ∉ NonUnitalSubring.center R →
          ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
            x ≠ 0 ∧ y ≠ 0 ∧ a * x = y := by
  rw [isCentrallyEssential_iff]
  refine ⟨fun h ↦ Or.inr h, fun h a ha ↦ ?_⟩
  rcases h with hcomm | hex
  · exact False.elim (ha (NonUnitalSubring.mem_center_iff.mpr fun g ↦ hcomm g a))
  · exact hex a ha

/-- In a centrally essential ring `R`, every non-central element `a` admits nonzero central
elements `x, y ∈ NonUnitalSubring.center R` with `a * x = y`. -/
theorem IsCentrallyEssential.exists_mul_mem_center [hR : IsCentrallyEssential R] {a : R}
    (ha : a ∉ NonUnitalSubring.center R) :
    ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
      x ≠ 0 ∧ y ≠ 0 ∧ a * x = y :=
  hR.exists_mul_mem_center' a ha

/-- Constructor for `NonUnitalRing.IsCentrallyEssential R` from commutativity or the non-central
right central-multiple condition. -/
theorem IsCentrallyEssential.of_comm_or_exists
    (h : (∀ a b : R, a * b = b * a) ∨
      ∀ a : R, a ∉ NonUnitalSubring.center R →
        ∃ x ∈ NonUnitalSubring.center R, ∃ y ∈ NonUnitalSubring.center R,
          x ≠ 0 ∧ y ≠ 0 ∧ a * x = y) :
    IsCentrallyEssential R :=
  isCentrallyEssential_iff_comm_or_exists.mpr h

/-- Every commutative associative (possibly non-unital) ring is centrally essential. -/
instance (priority := 100) IsCentrallyEssential.of_nonUnitalCommRing
    {A : Type*} [NonUnitalCommRing A] : IsCentrallyEssential A where
  exists_mul_mem_center' a ha :=
    False.elim (ha (NonUnitalSubring.mem_center_iff.mpr fun g ↦ mul_comm g a))

/-- Every subsingleton associative (possibly non-unital) ring is centrally essential. -/
theorem IsCentrallyEssential.of_subsingleton {A : Type*} [NonUnitalRing A] [Subsingleton A] :
    IsCentrallyEssential A :=
  IsCentrallyEssential.of_comm_or_exists (Or.inl fun _ _ ↦ Subsingleton.elim _ _)

/-- The product of two centrally essential rings is centrally essential. -/
instance IsCentrallyEssential.prod [IsCentrallyEssential R] [IsCentrallyEssential S] :
    IsCentrallyEssential (R × S) := by
  rw [isCentrallyEssential_iff]
  rintro ⟨a, b⟩ hab
  rw [NonUnitalSubring.center_prod, NonUnitalSubring.mem_prod, not_and_or] at hab
  rcases hab with ha | hb
  · obtain ⟨x, hxZ, y, hyZ, hx0, hy0, hxy⟩ := IsCentrallyEssential.exists_mul_mem_center ha
    refine ⟨(x, 0), ?_, (y, 0), ?_, ?_, ?_, ?_⟩
    · rw [NonUnitalSubring.center_prod, NonUnitalSubring.mem_prod]
      exact ⟨hxZ, (NonUnitalSubring.center S).zero_mem⟩
    · rw [NonUnitalSubring.center_prod, NonUnitalSubring.mem_prod]
      exact ⟨hyZ, (NonUnitalSubring.center S).zero_mem⟩
    · intro h
      exact hx0 (congrArg Prod.fst h)
    · intro h
      exact hy0 (congrArg Prod.fst h)
    · ext <;> simp [hxy]
  · obtain ⟨x, hxZ, y, hyZ, hx0, hy0, hxy⟩ := IsCentrallyEssential.exists_mul_mem_center hb
    refine ⟨(0, x), ?_, (0, y), ?_, ?_, ?_, ?_⟩
    · rw [NonUnitalSubring.center_prod, NonUnitalSubring.mem_prod]
      exact ⟨(NonUnitalSubring.center R).zero_mem, hxZ⟩
    · rw [NonUnitalSubring.center_prod, NonUnitalSubring.mem_prod]
      exact ⟨(NonUnitalSubring.center R).zero_mem, hyZ⟩
    · intro h
      exact hx0 (congrArg Prod.snd h)
    · intro h
      exact hy0 (congrArg Prod.snd h)
    · ext <;> simp [hxy]

end BasicAPI

end DefinitionAndClosure

end NonUnitalRing

namespace RingEquiv

variable {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]

/-- Non-unital central essentiality is preserved along ring isomorphisms. -/
protected theorem nonUnitalIsCentrallyEssential (e : R ≃+* S)
    [NonUnitalRing.IsCentrallyEssential R] :
    NonUnitalRing.IsCentrallyEssential S := by
  rw [NonUnitalRing.isCentrallyEssential_iff]
  intro b hb
  have ha : e.symm b ∉ NonUnitalSubring.center R := by
    intro hmem
    apply hb
    rw [NonUnitalSubring.mem_center_iff]
    intro g
    calc
      g * b = e (e.symm g * e.symm b) := by simp
      _ = e (e.symm b * e.symm g) := by
        rw [NonUnitalSubring.mem_center_iff.mp hmem (e.symm g)]
      _ = b * g := by simp
  obtain ⟨x, hxZ, y, hyZ, hx0, hy0, hxy⟩ :=
    NonUnitalRing.IsCentrallyEssential.exists_mul_mem_center ha
  refine ⟨e x, ?_, e y, ?_, ?_, ?_, ?_⟩
  · rw [NonUnitalSubring.mem_center_iff]
    intro g
    calc
      g * e x = e (e.symm g * x) := by simp
      _ = e (x * e.symm g) := by rw [NonUnitalSubring.mem_center_iff.mp hxZ (e.symm g)]
      _ = e x * g := by simp
  · rw [NonUnitalSubring.mem_center_iff]
    intro g
    calc
      g * e y = e (e.symm g * y) := by simp
      _ = e (y * e.symm g) := by rw [NonUnitalSubring.mem_center_iff.mp hyZ (e.symm g)]
      _ = e y * g := by simp
  · intro h
    exact hx0 (e.injective (h.trans (map_zero e).symm))
  · intro h
    exact hy0 (e.injective (h.trans (map_zero e).symm))
  · calc
      b * e x = e (e.symm b * x) := by simp
      _ = e y := congrArg e hxy

/-- Ring isomorphisms preserve and reflect `PaperLib.NonUnitalRing.IsCentrallyEssential`. -/
theorem nonUnitalIsCentrallyEssential_iff (e : R ≃+* S) :
    NonUnitalRing.IsCentrallyEssential R ↔ NonUnitalRing.IsCentrallyEssential S :=
  ⟨fun _ ↦ RingEquiv.nonUnitalIsCentrallyEssential e,
    fun _ ↦ RingEquiv.nonUnitalIsCentrallyEssential e.symm⟩

end RingEquiv

/-! ### 2. Unital essential-extension characterization and bridge -/

namespace Subring

/-- For any unital non-associative ring `R`, forgetting `1` identifies `Subring.center R` with
`NonUnitalSubring.center R`. -/
theorem toNonUnitalSubring_center (R : Type*) [NonAssocRing R] :
    (Subring.center R).toNonUnitalSubring = NonUnitalSubring.center R :=
  SetLike.coe_injective rfl

end Subring

namespace NonUnitalRing

section UnitalEssential

variable (R : Type*) [Ring R]

/-- Over a unital associative ring `R`, the center `Subring.center R` viewed as a
`(Subring.center R)`-submodule of `R`. -/
@[expose] def centerSubmodule : Submodule (Subring.center R) R where
  carrier := (Subring.center R : Set R)
  add_mem' := Subring.add_mem _
  zero_mem' := Subring.zero_mem _
  smul_mem' c _ hx := Subring.mul_mem _ c.2 hx

variable {R}

/-- Definitional expansion of `NonUnitalRing.centerSubmodule R`. -/
theorem centerSubmodule_def :
    centerSubmodule R =
      { carrier := (Subring.center R : Set R)
        add_mem' := fun hx hy ↦ Subring.add_mem _ hx hy
        zero_mem' := Subring.zero_mem _
        smul_mem' := fun c _ hx ↦ Subring.mul_mem _ c.2 hx } :=
  rfl

/-- An element `x : R` belongs to `NonUnitalRing.centerSubmodule R` iff `x ∈ Subring.center R`. -/
@[simp]
theorem mem_centerSubmodule_iff {x : R} :
    x ∈ centerSubmodule R ↔ x ∈ Subring.center R :=
  Iff.rfl

/-- A unital associative ring `R` is centrally essential iff every nonzero element `a ≠ 0`
admits a central element `x ∈ Subring.center R` such that `a * x ∈ Subring.center R` and
`a * x ≠ 0`. -/
theorem isCentrallyEssential_iff_forall_ne_zero :
    IsCentrallyEssential R ↔
      ∀ a : R, a ≠ 0 → ∃ x ∈ Subring.center R, a * x ∈ Subring.center R ∧ a * x ≠ 0 := by
  rw [isCentrallyEssential_iff]
  refine ⟨fun h a ha0 ↦ ?_, fun h a haZ ↦ ?_⟩
  · by_cases haZ : a ∈ NonUnitalSubring.center R
    · refine ⟨1, Subring.one_mem _, ?_, ?_⟩
      · rw [mul_one]; exact haZ
      · simpa [mul_one] using ha0
    · obtain ⟨x, hxZ, y, hyZ, _, hy0, hxy⟩ := h a haZ
      exact ⟨x, hxZ, hxy ▸ hyZ, hxy ▸ hy0⟩
  · have ha0 : a ≠ 0 := fun h0 ↦ haZ (h0 ▸ (NonUnitalSubring.center R).zero_mem)
    obtain ⟨x, hxZ, haxZ, hax0⟩ := h a ha0
    have hx0 : x ≠ 0 := fun h0 ↦ hax0 (by rw [h0, mul_zero])
    exact ⟨x, hxZ, a * x, haxZ, hx0, hax0, rfl⟩

/-- A unital associative ring `R` is centrally essential iff `NonUnitalRing.centerSubmodule R` is
an essential `(Subring.center R)`-submodule of `R` (`TauCeti.IsEssential`). -/
theorem isCentrallyEssential_iff_isEssential_centerSubmodule :
    IsCentrallyEssential R ↔ TauCeti.IsEssential (centerSubmodule R) := by
  rw [isCentrallyEssential_iff_forall_ne_zero, TauCeti.isEssential_iff_forall_exists_smul]
  refine ⟨fun h a ha0 ↦ ?_, fun h a ha0 ↦ ?_⟩
  · obtain ⟨x, hxZ, haxZ, hax0⟩ := h a ha0
    have hsmul : (⟨x, hxZ⟩ : Subring.center R) • a = a * x := by
      change x * a = a * x
      exact (Subring.mem_center_iff.mp hxZ a).symm
    exact ⟨⟨x, hxZ⟩, hsmul ▸ haxZ, hsmul ▸ hax0⟩
  · obtain ⟨⟨x, hxZ⟩, hmem, hne⟩ := h a ha0
    have hsmul : a * x = (⟨x, hxZ⟩ : Subring.center R) • a := by
      change a * x = x * a
      exact Subring.mem_center_iff.mp hxZ a
    exact ⟨x, hxZ, hsmul ▸ hmem, hsmul ▸ hne⟩

/-- Every unital ring satisfying `Ring.IsCentrallyEssential R` also satisfies
`NonUnitalRing.IsCentrallyEssential R`. -/
theorem IsCentrallyEssential.of_ring [Ring.IsCentrallyEssential R] :
    IsCentrallyEssential R := by
  rw [isCentrallyEssential_iff_forall_ne_zero]
  intro a ha0
  obtain ⟨x, hxZ, _, haxZ, hax0⟩ := Ring.IsCentrallyEssential.exists_mul_mem_center ha0
  exact ⟨x, hxZ, haxZ, hax0⟩

/-- A nontrivial unital ring satisfying `NonUnitalRing.IsCentrallyEssential R` satisfies
`Ring.IsCentrallyEssential R`. -/
theorem IsCentrallyEssential.toRing [Nontrivial R] [IsCentrallyEssential R] :
    Ring.IsCentrallyEssential R where
  nontrivial' := inferInstance
  exists_mul_mem_center' a ha := by
    obtain ⟨x, hxZ, haxZ, hax0⟩ := isCentrallyEssential_iff_forall_ne_zero.mp ‹_› a ha
    have hx0 : x ≠ 0 := fun h0 ↦ hax0 (by rw [h0, mul_zero])
    exact ⟨x, hxZ, hx0, haxZ, hax0⟩

/-- On any nontrivial unital associative ring `R`, `NonUnitalRing.IsCentrallyEssential R` is
equivalent to `Ring.IsCentrallyEssential R`. -/
theorem isCentrallyEssential_iff_ring [Nontrivial R] :
    IsCentrallyEssential R ↔ Ring.IsCentrallyEssential R :=
  ⟨fun _ ↦ IsCentrallyEssential.toRing, fun _ ↦ IsCentrallyEssential.of_ring⟩

/-- On any nontrivial unital associative ring `R`, `NonUnitalRing.IsCentrallyEssential R` holds if
and only if `(1 : Submodule (Subring.center R) R)` is an essential `(Subring.center R)`-submodule
of `R`. -/
theorem isCentrallyEssential_iff_isEssential_one [Nontrivial R] :
    IsCentrallyEssential R ↔ TauCeti.IsEssential (1 : Submodule (Subring.center R) R) := by
  rw [isCentrallyEssential_iff_ring, Ring.isCentrallyEssential_iff_isEssential_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

end UnitalEssential

/-! ### 3. Zero-divisors and idempotents in centrally essential rings -/

section ZeroDivisorsAndIdempotents

section NonUnital

variable {R : Type*} [NonUnitalRing R] [IsCentrallyEssential R]

/-- In a centrally essential ring, every left factor of zero with a nonzero right factor is also
a right factor of zero with a nonzero left factor: `a * b = 0` and `b ≠ 0` yield `c ≠ 0` with
`c * a = 0`. -/
theorem IsCentrallyEssential.exists_mul_eq_zero_of_mul_eq_zero {a b : R}
    (hab : a * b = 0) (hb : b ≠ 0) : ∃ c : R, c ≠ 0 ∧ c * a = 0 := by
  by_cases hbZ : b ∈ NonUnitalSubring.center R
  · exact ⟨b, hb, (NonUnitalSubring.mem_center_iff.mp hbZ a).symm.trans hab⟩
  · obtain ⟨x, _, y, hyZ, _, hy0, hbx⟩ := IsCentrallyEssential.exists_mul_mem_center hbZ
    refine ⟨y, hy0, ?_⟩
    calc
      y * a = a * y := (NonUnitalSubring.mem_center_iff.mp hyZ a).symm
      _ = a * (b * x) := by rw [hbx]
      _ = (a * b) * x := (mul_assoc a b x).symm
      _ = 0 := by rw [hab, zero_mul]

/-- In a centrally essential ring, every right factor of zero with a nonzero left factor is also
a left factor of zero with a nonzero right factor: `b * a = 0` and `b ≠ 0` yield `c ≠ 0` with
`a * c = 0`. -/
theorem IsCentrallyEssential.exists_mul_left_eq_zero_of_mul_eq_zero {a b : R}
    (hba : b * a = 0) (hb : b ≠ 0) : ∃ c : R, c ≠ 0 ∧ a * c = 0 := by
  by_cases hbZ : b ∈ NonUnitalSubring.center R
  · exact ⟨b, hb, (NonUnitalSubring.mem_center_iff.mp hbZ a).trans hba⟩
  · obtain ⟨x, hxZ, y, hyZ, _, hy0, hbx⟩ := IsCentrallyEssential.exists_mul_mem_center hbZ
    refine ⟨y, hy0, ?_⟩
    calc
      a * y = y * a := NonUnitalSubring.mem_center_iff.mp hyZ a
      _ = (b * x) * a := by rw [hbx]
      _ = b * (x * a) := mul_assoc b x a
      _ = b * (a * x) := by rw [NonUnitalSubring.mem_center_iff.mp hxZ a]
      _ = (b * a) * x := (mul_assoc b a x).symm
      _ = 0 := by rw [hba, zero_mul]

private lemma eq_zero_of_mul_eq_self_of_mul_eq_zero {e z : R}
    (hez : e * z = z) (hze : z * e = 0) : z = 0 := by
  by_cases hzZ : z ∈ NonUnitalSubring.center R
  · calc
      z = e * z := hez.symm
      _ = z * e := NonUnitalSubring.mem_center_iff.mp hzZ e
      _ = 0 := hze
  · obtain ⟨x, hxZ, y, hyZ, _, hy0, hzx⟩ := IsCentrallyEssential.exists_mul_mem_center hzZ
    have hey : e * y = y := by
      calc
        e * y = e * (z * x) := by rw [hzx]
        _ = (e * z) * x := (mul_assoc e z x).symm
        _ = z * x := by rw [hez]
        _ = y := hzx
    have hye : y * e = 0 := by
      calc
        y * e = (z * x) * e := by rw [hzx]
        _ = z * (x * e) := mul_assoc z x e
        _ = z * (e * x) := by rw [NonUnitalSubring.mem_center_iff.mp hxZ e]
        _ = (z * e) * x := (mul_assoc z e x).symm
        _ = 0 := by rw [hze, zero_mul]
    exfalso
    exact hy0 <| calc
      y = e * y := hey.symm
      _ = y * e := NonUnitalSubring.mem_center_iff.mp hyZ e
      _ = 0 := hye

private lemma eq_zero_of_self_mul_eq_of_mul_eq_zero {e z : R}
    (hze : z * e = z) (hez : e * z = 0) : z = 0 := by
  by_cases hzZ : z ∈ NonUnitalSubring.center R
  · calc
      z = z * e := hze.symm
      _ = e * z := (NonUnitalSubring.mem_center_iff.mp hzZ e).symm
      _ = 0 := hez
  · obtain ⟨x, hxZ, y, hyZ, _, hy0, hzx⟩ := IsCentrallyEssential.exists_mul_mem_center hzZ
    have hye : y * e = y := by
      calc
        y * e = (z * x) * e := by rw [hzx]
        _ = z * (x * e) := mul_assoc z x e
        _ = z * (e * x) := by rw [NonUnitalSubring.mem_center_iff.mp hxZ e]
        _ = (z * e) * x := (mul_assoc z e x).symm
        _ = z * x := by rw [hze]
        _ = y := hzx
    have hey : e * y = 0 := by
      calc
        e * y = e * (z * x) := by rw [hzx]
        _ = (e * z) * x := (mul_assoc e z x).symm
        _ = 0 := by rw [hez, zero_mul]
    exfalso
    exact hy0 <| calc
      y = y * e := hye.symm
      _ = e * y := (NonUnitalSubring.mem_center_iff.mp hyZ e).symm
      _ = 0 := hey

/-- Every idempotent element of a (possibly non-unital) centrally essential ring is central. -/
theorem IsCentrallyEssential.isIdempotentElem_mem_center {e : R} (he : IsIdempotentElem e) :
    e ∈ NonUnitalSubring.center R := by
  rw [NonUnitalSubring.mem_center_iff]
  intro r
  have ha0 : e * r - e * r * e = 0 := by
    refine eq_zero_of_mul_eq_self_of_mul_eq_zero (e := e) ?_ ?_
    · rw [mul_sub, ← mul_assoc e e r, he.eq, ← mul_assoc e (e * r) e, ← mul_assoc e e r, he.eq]
    · rw [sub_mul, mul_assoc (e * r) e e, he.eq, sub_self]
  have hb0 : r * e - e * r * e = 0 := by
    refine eq_zero_of_self_mul_eq_of_mul_eq_zero (e := e) ?_ ?_
    · rw [sub_mul, mul_assoc r e e, mul_assoc (e * r) e e, he.eq]
    · rw [mul_sub, ← mul_assoc e r e, ← mul_assoc e (e * r) e, ← mul_assoc e e r, he.eq,
        sub_self]
  exact (sub_eq_zero.mp hb0).trans (sub_eq_zero.mp ha0).symm

end NonUnital

section Unital

variable {R : Type*} [Ring R] [IsCentrallyEssential R]

/-- In a unital centrally essential ring, left and right non-zero-divisors coincide elementwise. -/
theorem IsCentrallyEssential.mem_nonZeroDivisorsLeft_iff {a : R} :
    a ∈ nonZeroDivisorsLeft R ↔ a ∈ nonZeroDivisorsRight R := by
  rw [_root_.mem_nonZeroDivisorsLeft_iff, _root_.mem_nonZeroDivisorsRight_iff]
  refine ⟨fun h b hba ↦ ?_, fun h b hab ↦ ?_⟩
  · by_contra hb
    obtain ⟨c, hc0, hac⟩ := IsCentrallyEssential.exists_mul_left_eq_zero_of_mul_eq_zero hba hb
    exact hc0 (h c hac)
  · by_contra hb
    obtain ⟨c, hc0, hca⟩ := IsCentrallyEssential.exists_mul_eq_zero_of_mul_eq_zero hab hb
    exact hc0 (h c hca)

/-- In a unital centrally essential ring, the submonoids of left and right non-zero-divisors
coincide: `nonZeroDivisorsLeft R = nonZeroDivisorsRight R`. -/
theorem IsCentrallyEssential.nonZeroDivisorsLeft_eq_right :
    nonZeroDivisorsLeft R = nonZeroDivisorsRight R :=
  SetLike.ext fun _ ↦ IsCentrallyEssential.mem_nonZeroDivisorsLeft_iff

/-- In a unital centrally essential ring, `a ∈ nonZeroDivisors R` iff
`a ∈ nonZeroDivisorsLeft R`. -/
theorem IsCentrallyEssential.mem_nonZeroDivisors_iff_left {a : R} :
    a ∈ nonZeroDivisors R ↔ a ∈ nonZeroDivisorsLeft R := by
  rw [mem_nonZeroDivisors_iff', IsCentrallyEssential.mem_nonZeroDivisorsLeft_iff, and_self]

/-- In a unital centrally essential ring, `a ∈ nonZeroDivisors R` iff
`a ∈ nonZeroDivisorsRight R`. -/
theorem IsCentrallyEssential.mem_nonZeroDivisors_iff_right {a : R} :
    a ∈ nonZeroDivisors R ↔ a ∈ nonZeroDivisorsRight R := by
  rw [mem_nonZeroDivisors_iff', ← IsCentrallyEssential.mem_nonZeroDivisorsLeft_iff, and_self]

end Unital

end ZeroDivisorsAndIdempotents

/-! ### 4. Semiprime centrally essential rings are commutative -/

section SemiprimeCommutative

private lemma eq_zero_of_mem_center_of_mul_self_eq_zero {R : Type*} [NonUnitalRing R]
    [IsSemiprimeRing R] {d : R} (hdZ : d ∈ NonUnitalSubring.center R) (hdd : d * d = 0) :
    d = 0 := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.span {d}
  have hd_mul : ∀ y ∈ I, d * y = 0 := by
    intro y hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      rw [hz, hdd]
    | zero => exact mul_zero d
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | neg x _ hx => rw [mul_neg, hx, neg_zero]
    | left_absorb r x _ hx =>
      calc
        d * (r * x) = (d * r) * x := (mul_assoc d r x).symm
        _ = (r * d) * x := by rw [(NonUnitalSubring.mem_center_iff.mp hdZ r).symm]
        _ = r * (d * x) := mul_assoc r d x
        _ = 0 := by rw [hx, mul_zero]
    | right_absorb r x _ hx =>
      calc
        d * (x * r) = (d * x) * r := (mul_assoc d x r).symm
        _ = 0 := by rw [hx, zero_mul]
  have hmul_zero : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
    intro x hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem z hz =>
      intro y hy
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hd_mul y hy
    | zero => intro y _; exact zero_mul y
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      intro y hy
      rw [add_mul, hx₁ y hy, hx₂ y hy, add_zero]
    | neg x _ hx =>
      intro y hy
      rw [neg_mul, hx y hy, neg_zero]
    | left_absorb r x _ hx =>
      intro y hy
      rw [mul_assoc, hx y hy, mul_zero]
    | right_absorb r x _ hx =>
      intro y hy
      rw [mul_assoc]
      exact hx (r * y) (I.mul_mem_left r y hy)
  have hII : I * I ≤ (⊥ : TwoSidedIdeal R) :=
    TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ (TwoSidedIdeal.mem_bot R).mpr (hmul_zero x hx y hy)
  have hbot : I ≤ (⊥ : TwoSidedIdeal R) :=
    (isSemiprimeRing_iff_isSemiprime_bot.mp inferInstance).le_of_mul_self_le hII
  exact (TwoSidedIdeal.mem_bot R).mp (hbot (TwoSidedIdeal.subset_span rfl))

variable {R : Type*} [NonUnitalRing R] [IsCentrallyEssential R] [IsSemiprimeRing R]

/-- Every element of a (possibly non-unital) semiprime centrally essential ring lies in the
center `NonUnitalSubring.center R`. -/
theorem IsCentrallyEssential.mem_center_of_isSemiprimeRing (a : R) :
    a ∈ NonUnitalSubring.center R := by
  let J : Set R := {j : R | j ∈ NonUnitalSubring.center R ∧ a * j ∈ NonUnitalSubring.center R}
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {y : R | ∀ j ∈ J, y * j = 0}
    (fun _ _ ↦ zero_mul _)
    (fun hy₁ hy₂ j hj ↦ by rw [add_mul, hy₁ j hj, hy₂ j hj, add_zero])
    (fun hy j hj ↦ by rw [neg_mul, hy j hj, neg_zero])
    (fun {r y} hy j hj ↦ by rw [mul_assoc, hy j hj, mul_zero])
    (fun {y r} hy j hj ↦ by
      rw [mul_assoc, NonUnitalSubring.mem_center_iff.mp hj.1 r, ← mul_assoc, hy j hj, zero_mul])
  have hK_eq_bot : ∀ k ∈ K, k = 0 := by
    intro k hk
    by_contra hk0
    have hk_mem : ∀ j ∈ J, k * j = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ k).mp hk
    obtain ⟨d, hdK, hdZ, hd0⟩ : ∃ d ∈ K, d ∈ NonUnitalSubring.center R ∧ d ≠ 0 := by
      by_cases hkZ : k ∈ NonUnitalSubring.center R
      · exact ⟨k, hk, hkZ, hk0⟩
      · obtain ⟨x, _, y, hyZ, _, hy0, hkx⟩ := IsCentrallyEssential.exists_mul_mem_center hkZ
        refine ⟨y, hkx ▸ K.mul_mem_right k x hk, hyZ, hy0⟩
    have hd_mem : ∀ j ∈ J, d * j = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ d).mp hdK
    by_cases hdaZ : d * a ∈ NonUnitalSubring.center R
    · have hadZ : a * d ∈ NonUnitalSubring.center R := by
        rwa [NonUnitalSubring.mem_center_iff.mp hdZ a]
      have hdJ : d ∈ J := ⟨hdZ, hadZ⟩
      exact hd0 (eq_zero_of_mem_center_of_mul_self_eq_zero hdZ (hd_mem d hdJ))
    · obtain ⟨x, hxZ, y, hyZ, _, hy0, hdax⟩ := IsCentrallyEssential.exists_mul_mem_center hdaZ
      let d' : R := d * x
      have hd'K : d' ∈ K := K.mul_mem_right d x hdK
      have hd'Z : d' ∈ NonUnitalSubring.center R := (NonUnitalSubring.center R).mul_mem hdZ hxZ
      have had' : a * d' = y := by
        calc
          a * (d * x) = (a * d) * x := (mul_assoc a d x).symm
          _ = (d * a) * x := by rw [NonUnitalSubring.mem_center_iff.mp hdZ a]
          _ = y := hdax
      have hd'J : d' ∈ J := ⟨hd'Z, had' ▸ hyZ⟩
      have hd'0 : d' = 0 := by
        refine eq_zero_of_mem_center_of_mul_self_eq_zero hd'Z ?_
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ d').mp hd'K d' hd'J
      exact hy0 (by rw [← had', hd'0, mul_zero])
  rw [NonUnitalSubring.mem_center_iff]
  intro r
  have hcomm_mem : a * r - r * a ∈ K := by
    rw [TwoSidedIdeal.mem_mk']
    intro j hj
    rw [sub_mul, mul_assoc a r j, NonUnitalSubring.mem_center_iff.mp hj.1 r, ← mul_assoc a j r,
      mul_assoc r a j, ← NonUnitalSubring.mem_center_iff.mp hj.2 r, sub_self]
  exact (sub_eq_zero.mp (hK_eq_bot (a * r - r * a) hcomm_mem)).symm

/-- Every (possibly non-unital) semiprime centrally essential ring is commutative. -/
theorem IsCentrallyEssential.mul_comm_of_isSemiprimeRing (a b : R) : a * b = b * a :=
  (NonUnitalSubring.mem_center_iff.mp (IsCentrallyEssential.mem_center_of_isSemiprimeRing b) a)

/-- In a (possibly non-unital) semiprime centrally essential ring `R`, the center equals `⊤`. -/
theorem IsCentrallyEssential.center_eq_top_of_isSemiprimeRing :
    NonUnitalSubring.center R = ⊤ :=
  NonUnitalSubring.ext fun a ↦
    ⟨fun _ ↦ NonUnitalSubring.mem_top a,
     fun _ ↦ IsCentrallyEssential.mem_center_of_isSemiprimeRing a⟩

end SemiprimeCommutative

/-! ### 5. Positive and negative witnesses -/

section Witnesses

private def ceUpperSixMat (p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    let (α, a, b, d, e, f) := p
    if i = 0 then
      if j = 0 then α else if j = 1 then a else if j = 2 then b
      else if j = 3 then d else if j = 4 then e else f
    else if i = 1 then if j = 1 then α else if j = 5 then b + d else 0
    else if i = 2 then if j = 2 then α else if j = 5 then e else 0
    else if i = 3 then if j = 3 then α else if j = 5 then a else 0
    else if i = 4 then if j = 4 then α else if j = 5 then b else 0
    else if j = 5 then α else 0

private lemma ceUpperSixMat_mul (p q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    ceUpperSixMat p * ceUpperSixMat q =
      ceUpperSixMat
        (p.1 * q.1,
         p.1 * q.2.1 + p.2.1 * q.1,
         p.1 * q.2.2.1 + p.2.2.1 * q.1,
         p.1 * q.2.2.2.1 + p.2.2.2.1 * q.1,
         p.1 * q.2.2.2.2.1 + p.2.2.2.2.1 * q.1,
         p.1 * q.2.2.2.2.2 + p.2.1 * (q.2.2.1 + q.2.2.2.1) + p.2.2.1 * q.2.2.2.2.1 +
           p.2.2.2.1 * q.2.1 + p.2.2.2.2.1 * q.2.2.1 + p.2.2.2.2.2 * q.1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ceUpperSixMat, Matrix.mul_apply, Fin.sum_univ_six]; ring

private def ceUpperSixSubring : Subring (Matrix (Fin 6) (Fin 6) ℤ) where
  carrier := Set.range ceUpperSixMat
  zero_mem' := ⟨(0, 0, 0, 0, 0, 0), by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceUpperSixMat]⟩
  one_mem' := ⟨(1, 0, 0, 0, 0, 0), by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceUpperSixMat]⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨(p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2.1 + q.2.2.2.1,
      p.2.2.2.2.1 + q.2.2.2.2.1, p.2.2.2.2.2 + q.2.2.2.2.2), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceUpperSixMat]; ring
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(-p.1, -p.2.1, -p.2.2.1, -p.2.2.2.1, -p.2.2.2.2.1, -p.2.2.2.2.2), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceUpperSixMat]; ring
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨_, (ceUpperSixMat_mul p q).symm⟩

private lemma ceUpperSixMat_eq_zero_iff (p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    ceUpperSixMat p = 0 ↔ p = (0, 0, 0, 0, 0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; ext i j; fin_cases i <;> fin_cases j <;> simp [ceUpperSixMat]⟩
  have h00 : (ceUpperSixMat p) 0 0 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 0) h
  have h01 : (ceUpperSixMat p) 0 1 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 1) h
  have h02 : (ceUpperSixMat p) 0 2 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 2) h
  have h03 : (ceUpperSixMat p) 0 3 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 3) h
  have h04 : (ceUpperSixMat p) 0 4 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 4) h
  have h05 : (ceUpperSixMat p) 0 5 = 0 := congrArg (fun M : Matrix _ _ _ ↦ M 0 5) h
  rcases p with ⟨α, a, b, d, e, f⟩
  simp only [ceUpperSixMat, Matrix.of_apply] at h00 h01 h02 h03 h04 h05
  norm_num at h00 h01 h02 h03 h04 h05
  simp [h00, h01, h02, h03, h04, h05]

private lemma ceUpperSixSubring_ne_zero {p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ}
    (hp : p ≠ (0, 0, 0, 0, 0, 0)) :
    (⟨ceUpperSixMat p, ⟨_, rfl⟩⟩ : ceUpperSixSubring) ≠ 0 := by
  intro h
  have hval : ceUpperSixMat p = 0 := congrArg Subtype.val h
  exact hp ((ceUpperSixMat_eq_zero_iff p).mp hval)

private lemma ceUpperSixSubring_mem_center_of_eq_zero {p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ}
    (hp : ceUpperSixMat p ∈ ceUpperSixSubring) (ha : p.2.1 = 0) (hb : p.2.2.1 = 0) :
    (⟨ceUpperSixMat p, hp⟩ : ceUpperSixSubring) ∈ NonUnitalSubring.center ceUpperSixSubring := by
  rw [NonUnitalSubring.mem_center_iff]
  rintro ⟨_, q, rfl⟩
  ext1
  change ceUpperSixMat q * ceUpperSixMat p = ceUpperSixMat p * ceUpperSixMat q
  rw [ceUpperSixMat_mul, ceUpperSixMat_mul, ha, hb]
  congr 1
  ext <;> simp <;> ring

private lemma ceUpperSixSubring_isCentrallyEssential :
    IsCentrallyEssential ceUpperSixSubring := by
  rw [isCentrallyEssential_iff]
  rintro ⟨_, ⟨⟨α, a, b, d, e, f⟩, rfl⟩⟩ hz
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hzero
    exact hz (ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ hzero.1 hzero.2)
  by_cases hα : α ≠ 0
  · refine ⟨⟨ceUpperSixMat (0, 0, 0, 0, 0, 1), ⟨_, rfl⟩⟩,
      ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
      ⟨ceUpperSixMat (0, 0, 0, 0, 0, α), ⟨_, rfl⟩⟩,
      ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
      ceUpperSixSubring_ne_zero (by simp),
      ceUpperSixSubring_ne_zero (by simp [hα]), ?_⟩
    ext1
    change ceUpperSixMat (α, a, b, d, e, f) * ceUpperSixMat (0, 0, 0, 0, 0, 1) =
      ceUpperSixMat (0, 0, 0, 0, 0, α)
    rw [ceUpperSixMat_mul]
    simp
  · push Not at hα
    subst hα
    rcases hab with ha | hb
    · refine ⟨⟨ceUpperSixMat (0, 0, 0, 1, 0, 0), ⟨_, rfl⟩⟩,
        ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
        ⟨ceUpperSixMat (0, 0, 0, 0, 0, a), ⟨_, rfl⟩⟩,
        ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
        ceUpperSixSubring_ne_zero (by simp),
        ceUpperSixSubring_ne_zero (by simp [ha]), ?_⟩
      ext1
      change ceUpperSixMat (0, a, b, d, e, f) * ceUpperSixMat (0, 0, 0, 1, 0, 0) =
        ceUpperSixMat (0, 0, 0, 0, 0, a)
      rw [ceUpperSixMat_mul]
      simp
    · refine ⟨⟨ceUpperSixMat (0, 0, 0, 0, 1, 0), ⟨_, rfl⟩⟩,
        ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
        ⟨ceUpperSixMat (0, 0, 0, 0, 0, b), ⟨_, rfl⟩⟩,
        ceUpperSixSubring_mem_center_of_eq_zero ⟨_, rfl⟩ rfl rfl,
        ceUpperSixSubring_ne_zero (by simp),
        ceUpperSixSubring_ne_zero (by simp [hb]), ?_⟩
      ext1
      change ceUpperSixMat (0, a, b, d, e, f) * ceUpperSixMat (0, 0, 0, 0, 1, 0) =
        ceUpperSixMat (0, 0, 0, 0, 0, b)
      rw [ceUpperSixMat_mul]
      simp

/-- Positive nontrivial witness: `ℤ` is a nontrivial centrally essential unital ring. -/
theorem exists_isCentrallyEssential_nontrivial :
    ∃ (R : Type) (_ : Ring R), Nontrivial R ∧ IsCentrallyEssential R :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance⟩

/-- Sharp noncommutative positive witness: there exists a nontrivial noncommutative unital
centrally essential ring (realized concretely as a `6`-dimensional upper-triangular subring of
`Matrix (Fin 6) (Fin 6) ℤ`). -/
theorem exists_isCentrallyEssential_noncommutative :
    ∃ (R : Type) (_ : Ring R),
      Nontrivial R ∧ IsCentrallyEssential R ∧ ∃ a b : R, a * b ≠ b * a := by
  refine ⟨ceUpperSixSubring, inferInstance, inferInstance,
    ceUpperSixSubring_isCentrallyEssential,
    ⟨ceUpperSixMat (0, 1, 0, 0, 0, 0), ⟨_, rfl⟩⟩,
    ⟨ceUpperSixMat (0, 0, 1, 0, 0, 0), ⟨_, rfl⟩⟩, fun h ↦ ?_⟩
  have hval : ceUpperSixMat (0, 1, 0, 0, 0, 0) * ceUpperSixMat (0, 0, 1, 0, 0, 0) =
      ceUpperSixMat (0, 0, 1, 0, 0, 0) * ceUpperSixMat (0, 1, 0, 0, 0, 0) :=
    congrArg Subtype.val h
  rw [ceUpperSixMat_mul, ceUpperSixMat_mul] at hval
  have h05 : (ceUpperSixMat (0, 0, 0, 0, 0, 1)) 0 5 =
      (ceUpperSixMat (0, 0, 0, 0, 0, 0)) 0 5 := by
    have hval05 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ ↦ M 0 5) hval
    simpa using hval05
  simp [ceUpperSixMat] at h05

/-- Negative witness: `Matrix (Fin 2) (Fin 2) ℚ` is a prime noncommutative ring, hence **not**
centrally essential. -/
theorem not_isCentrallyEssential_matrix_fin_two_rat :
    ¬ IsCentrallyEssential (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hce
  have hprime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    isPrimeRing_iff_isPrime_bot.mpr TwoSidedIdeal.isPrime_bot_matrix_rat
  have hsp : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ) := IsPrimeRing.toIsSemiprimeRing
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have hcomm : e₀₁ * e₁₀ = e₁₀ * e₀₁ :=
    IsCentrallyEssential.mul_comm_of_isSemiprimeRing e₀₁ e₁₀
  have h00 : (e₀₁ * e₁₀) 0 0 = (e₁₀ * e₀₁) 0 0 := congrArg (fun M ↦ M 0 0) hcomm
  simp [e₀₁, e₁₀, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Existence of a nontrivial unital ring that is not centrally essential. -/
theorem exists_not_isCentrallyEssential :
    ∃ (R : Type) (_ : Ring R), Nontrivial R ∧ ¬ IsCentrallyEssential R :=
  ⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance,
    not_isCentrallyEssential_matrix_fin_two_rat⟩

end Witnesses

end NonUnitalRing

end PaperLib
