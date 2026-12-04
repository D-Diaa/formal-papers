module

public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism

/-!
# Amalgamated and Bi-Amalgamated Rings Along Two-Sided Ideals

This module defines the ring-theoretic amalgamation and bi-amalgamation constructions along
two-sided ideals over arbitrary associative unital rings `A`, `B`, and `C` (without commutativity
assumptions), together with their canonical projections, sections, kernel identifications, and
elementary boundary equivalences:

1. **Amalgamated range `PaperLib.RingHom.amalgamatedRange`**: for `f : A →+* B` and
   `J : TwoSidedIdeal B`, the subring `f(A) + J = {b : B | ∃ a j, j ∈ J ∧ f a + j = b}` of `B`,
   its canonical two-sided ideal `PaperLib.RingHom.amalgamatedRangeIdeal` cut out by `J`, and the
   lifted homomorphism `PaperLib.RingHom.amalgamatedRangeLift : A →+* amalgamatedRange f J`.
2. **Amalgamated algebra `PaperLib.RingHom.twoSidedAmalgamation`**: the subring
   `{(a, f a + j) | a ∈ A, j ∈ J} ≤ A × B`, equipped with surjective projections
   `PaperLib.RingHom.twoSidedAmalgamationFst : twoSidedAmalgamation f J →+* A` and
   `PaperLib.RingHom.twoSidedAmalgamationSnd : twoSidedAmalgamation f J →+* amalgamatedRange f J`,
   the section `PaperLib.RingHom.twoSidedAmalgamationSection`, the amalgamated duplication
   `PaperLib.RingHom.amalgamationDup`, and the canonical isomorphisms at `⊤`, `⊥`, and when
   `J.comap f.toNonUnitalRingHom = ⊥`.
3. **Bi-amalgamated algebra `PaperLib.RingHom.biAmalgamation`**: for `f : A →+* B`, `g : A →+* C`,
   `J : TwoSidedIdeal B`, and `J' : TwoSidedIdeal C`, the subring
   `{(f a + j, g a + j') | a ∈ A, j ∈ J, j' ∈ J'} ≤ B × C`, its surjective coordinate projections
   `PaperLib.RingHom.biAmalgamationFst` and `PaperLib.RingHom.biAmalgamationSnd`, sharp kernel
   identifications with `{0} × J'` and `J × {0}` under the compatibility condition
   `J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, and First Isomorphism
   identifications of the quotients.

## Main definitions

* `PaperLib.RingHom.amalgamatedRange`, `PaperLib.RingHom.amalgamatedRangeBotEquiv`,
  `PaperLib.RingHom.amalgamatedRangeIdeal`, `PaperLib.RingHom.amalgamatedRangeLift`.
* `PaperLib.RingHom.twoSidedAmalgamation`, `PaperLib.RingHom.twoSidedAmalgamationFst`,
  `PaperLib.RingHom.twoSidedAmalgamationSnd`, `PaperLib.RingHom.twoSidedAmalgamationSection`,
  `PaperLib.RingHom.amalgamationDup`, `PaperLib.RingHom.twoSidedAmalgamationTopEquiv`,
  `PaperLib.RingHom.twoSidedAmalgamationOfComapEqBotEquiv`,
  `PaperLib.RingHom.twoSidedAmalgamationBotEquiv`.
* `PaperLib.RingHom.biAmalgamation`, `PaperLib.RingHom.biAmalgamationIdBotEquiv`,
  `PaperLib.RingHom.biAmalgamationFst`, `PaperLib.RingHom.biAmalgamationSnd`,
  `PaperLib.RingHom.biAmalgamationZeroProdIdeal`, `PaperLib.RingHom.biAmalgamationProdZeroIdeal`,
  `PaperLib.RingHom.quotientKerBiAmalgamationFstEquiv`,
  `PaperLib.RingHom.quotientKerBiAmalgamationSndEquiv`,
  `PaperLib.RingHom.biAmalgamationQuotientZeroProdEquiv`,
  `PaperLib.RingHom.biAmalgamationQuotientProdZeroEquiv`.

## Main results

* `PaperLib.RingHom.amalgamatedRange_top`, `PaperLib.RingHom.amalgamatedRange_bot`,
  `PaperLib.RingHom.comap_amalgamatedRangeIdeal_amalgamatedRangeLift`.
* `PaperLib.RingHom.mem_twoSidedAmalgamation_iff_sub_mem`,
  `PaperLib.RingHom.twoSidedAmalgamationFst_surjective`,
  `PaperLib.RingHom.twoSidedAmalgamationSnd_surjective`,
  `PaperLib.RingHom.twoSidedAmalgamationSnd_injective_iff`.
* `PaperLib.RingHom.biAmalgamation_id_bot`, `PaperLib.RingHom.biAmalgamationFst_surjective`,
  `PaperLib.RingHom.biAmalgamationSnd_surjective`,
  `PaperLib.RingHom.ker_biAmalgamationFst_eq_iff`,
  `PaperLib.RingHom.ker_biAmalgamationSnd_eq_iff`,
  `PaperLib.RingHom.ker_biAmalgamationFst`, `PaperLib.RingHom.ker_biAmalgamationSnd`.

## References

* Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172.
  DOI: `10.1515/9783110213188.155`.
* Samir Kabbaj, Khalid Louartiti, and Mohammed Tamekkante, *Bi-amalgamated algebras along ideals*,
  Journal of Commutative Algebra **9** (2017), no. 1, 65–87.
  DOI: `10.1216/jca-2017-9-1-65`.
-/

public section

namespace PaperLib.RingHom

/-! ### 1. Amalgamated range subring `f(A) + J` -/

section AmalgamatedRange

variable {A B : Type*} [Ring A] [Ring B]

/-- For a unital ring homomorphism `f : A →+* B` and a two-sided ideal `J : TwoSidedIdeal B`, the
amalgamated range `amalgamatedRange f J` is the subring `f(A) + J` of `B`. -/
def amalgamatedRange (f : A →+* B) (J : TwoSidedIdeal B) : Subring B where
  carrier := {b | ∃ a j, j ∈ J ∧ f a + j = b}
  zero_mem' := ⟨0, 0, J.zero_mem, by simp⟩
  one_mem' := ⟨1, 0, J.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, j₁, hj₁, rfl⟩ ⟨a₂, j₂, hj₂, rfl⟩
    refine ⟨a₁ + a₂, j₁ + j₂, J.add_mem hj₁ hj₂, ?_⟩
    rw [map_add]
    abel
  neg_mem' := by
    rintro _ ⟨a, j, hj, rfl⟩
    refine ⟨-a, -j, J.neg_mem hj, ?_⟩
    rw [map_neg]
    abel
  mul_mem' := by
    rintro _ _ ⟨a₁, j₁, hj₁, rfl⟩ ⟨a₂, j₂, hj₂, rfl⟩
    refine ⟨a₁ * a₂, f a₁ * j₂ + j₁ * f a₂ + j₁ * j₂,
      J.add_mem (J.add_mem (J.mul_mem_left _ _ hj₂) (J.mul_mem_right _ _ hj₁))
        (J.mul_mem_left _ _ hj₂), ?_⟩
    rw [map_mul, mul_add, add_mul, add_mul]
    abel

/-- Definitional underlying set of `PaperLib.RingHom.amalgamatedRange`. -/
theorem amalgamatedRange_def (f : A →+* B) (J : TwoSidedIdeal B) :
    (amalgamatedRange f J : Set B) = {b | ∃ a j, j ∈ J ∧ f a + j = b} := by rfl

/-- Elementwise membership in `amalgamatedRange f J`. -/
@[simp, grind =]
theorem mem_amalgamatedRange (f : A →+* B) (J : TwoSidedIdeal B) {b : B} :
    b ∈ amalgamatedRange f J ↔ ∃ a j, j ∈ J ∧ f a + j = b := Iff.rfl

/-- Every value `f a` belongs to `amalgamatedRange f J`. -/
theorem map_mem_amalgamatedRange (f : A →+* B) (J : TwoSidedIdeal B) (a : A) :
    f a ∈ amalgamatedRange f J :=
  ⟨a, 0, J.zero_mem, add_zero (f a)⟩

/-- Every element of `J` belongs to `amalgamatedRange f J`. -/
theorem ideal_mem_amalgamatedRange (f : A →+* B) (J : TwoSidedIdeal B) {j : B} (hj : j ∈ J) :
    j ∈ amalgamatedRange f J :=
  ⟨0, j, hj, by rw [map_zero, zero_add]⟩

/-- The range of `f` is contained in `amalgamatedRange f J`. -/
theorem range_le_amalgamatedRange (f : A →+* B) (J : TwoSidedIdeal B) :
    f.range ≤ amalgamatedRange f J := by
  rintro _ ⟨a, rfl⟩
  exact map_mem_amalgamatedRange f J a

/-- Monotonicity of `amalgamatedRange f` in the two-sided ideal `J`. -/
theorem amalgamatedRange_mono (f : A →+* B) {J₁ J₂ : TwoSidedIdeal B} (h : J₁ ≤ J₂) :
    amalgamatedRange f J₁ ≤ amalgamatedRange f J₂ := by
  rintro b ⟨a, j, hj, rfl⟩
  exact ⟨a, j, h hj, rfl⟩

/-- The amalgamated range along the improper ideal `⊤` is all of `B`. -/
@[simp]
theorem amalgamatedRange_top (f : A →+* B) : amalgamatedRange f ⊤ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ ideal_mem_amalgamatedRange f ⊤ (TwoSidedIdeal.mem_top B)

/-- The amalgamated range along the zero ideal `⊥` coincides with `f.range`. -/
@[simp]
theorem amalgamatedRange_bot (f : A →+* B) : amalgamatedRange f ⊥ = f.range := by
  ext b
  simp only [mem_amalgamatedRange, TwoSidedIdeal.mem_bot, _root_.RingHom.mem_range]
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨a, 0, rfl, by simpa using ha⟩⟩
  rintro ⟨a, j, rfl, rfl⟩
  exact ⟨a, (add_zero (f a)).symm⟩

/-- Ring equivalence identifying `amalgamatedRange f ⊥` with `f.range`. -/
def amalgamatedRangeBotEquiv (f : A →+* B) : amalgamatedRange f ⊥ ≃+* f.range :=
  RingEquiv.subringCongr (amalgamatedRange_bot f)

/-- Coercion to `B` of `amalgamatedRangeBotEquiv f x`. -/
@[simp, grind =]
theorem coe_amalgamatedRangeBotEquiv (f : A →+* B) (x : amalgamatedRange f ⊥) :
    (amalgamatedRangeBotEquiv f x : B) = x := by rfl

/-- Coercion to `B` of `(amalgamatedRangeBotEquiv f).symm x`. -/
@[simp, grind =]
theorem coe_amalgamatedRangeBotEquiv_symm (f : A →+* B) (x : f.range) :
    ((amalgamatedRangeBotEquiv f).symm x : B) = x := by rfl

/-- The two-sided ideal `J` viewed inside `amalgamatedRange f J` via preimage along the subring
inclusion. -/
def amalgamatedRangeIdeal (f : A →+* B) (J : TwoSidedIdeal B) :
    TwoSidedIdeal (amalgamatedRange f J) :=
  J.comap (amalgamatedRange f J).subtype.toNonUnitalRingHom

/-- Definitional formula for `PaperLib.RingHom.amalgamatedRangeIdeal`. -/
theorem amalgamatedRangeIdeal_def (f : A →+* B) (J : TwoSidedIdeal B) :
    amalgamatedRangeIdeal f J = J.comap (amalgamatedRange f J).subtype.toNonUnitalRingHom := by rfl

/-- Membership in `amalgamatedRangeIdeal f J` is membership of the underlying element in `J`. -/
@[simp, grind =]
theorem mem_amalgamatedRangeIdeal (f : A →+* B) (J : TwoSidedIdeal B)
    {x : amalgamatedRange f J} :
    x ∈ amalgamatedRangeIdeal f J ↔ (x : B) ∈ J := by
  rw [amalgamatedRangeIdeal_def, TwoSidedIdeal.mem_comap]
  rfl

/-- Canonical lift of `f : A →+* B` into the amalgamated range `amalgamatedRange f J`. -/
def amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B) :
    A →+* amalgamatedRange f J :=
  f.codRestrict (amalgamatedRange f J) (map_mem_amalgamatedRange f J)

/-- Definitional formula for `PaperLib.RingHom.amalgamatedRangeLift`. -/
theorem amalgamatedRangeLift_def (f : A →+* B) (J : TwoSidedIdeal B) :
    amalgamatedRangeLift f J =
      f.codRestrict (amalgamatedRange f J) (map_mem_amalgamatedRange f J) := by rfl

/-- Coercion to `B` of `amalgamatedRangeLift f J a` equals `f a`. -/
@[simp, grind =]
theorem coe_amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B) (a : A) :
    (amalgamatedRangeLift f J a : B) = f a := by rfl

/-- Composing `amalgamatedRangeLift f J` with the subring inclusion recovers `f`. -/
@[simp]
theorem subtype_comp_amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B) :
    (amalgamatedRange f J).subtype.comp (amalgamatedRangeLift f J) = f := by
  ext a
  simp

/-- Pulling `amalgamatedRangeIdeal f J` back along `amalgamatedRangeLift f J` recovers
`J.comap f.toNonUnitalRingHom`. -/
@[simp]
theorem comap_amalgamatedRangeIdeal_amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B) :
    (amalgamatedRangeIdeal f J).comap (amalgamatedRangeLift f J).toNonUnitalRingHom =
      J.comap f.toNonUnitalRingHom := by
  ext a
  rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_comap]
  change (amalgamatedRangeLift f J a) ∈ amalgamatedRangeIdeal f J ↔ f a ∈ J
  simp

end AmalgamatedRange

/-! ### 2. Amalgamated algebra `A ⋈^f J` -/

section Amalgamation

variable {A B : Type*} [Ring A] [Ring B]

/-- For a unital ring homomorphism `f : A →+* B` and a two-sided ideal `J : TwoSidedIdeal B`, the
amalgamation of `A` and `B` along `J` with respect to `f` is the subring
`{(a, f a + j) | a ∈ A, j ∈ J} ≤ A × B`. -/
def twoSidedAmalgamation (f : A →+* B) (J : TwoSidedIdeal B) : Subring (A × B) where
  carrier := {p | ∃ j ∈ J, p.2 = f p.1 + j}
  zero_mem' := ⟨0, J.zero_mem, by simp⟩
  one_mem' := ⟨0, J.zero_mem, by simp⟩
  add_mem' := by
    rintro p q ⟨j₁, hj₁, hp⟩ ⟨j₂, hj₂, hq⟩
    refine ⟨j₁ + j₂, J.add_mem hj₁ hj₂, ?_⟩
    change p.2 + q.2 = f (p.1 + q.1) + (j₁ + j₂)
    rw [hp, hq, map_add]
    abel
  neg_mem' := by
    rintro p ⟨j, hj, hp⟩
    refine ⟨-j, J.neg_mem hj, ?_⟩
    change -p.2 = f (-p.1) + -j
    rw [hp, map_neg]
    abel
  mul_mem' := by
    rintro p q ⟨j₁, hj₁, hp⟩ ⟨j₂, hj₂, hq⟩
    refine ⟨f p.1 * j₂ + j₁ * f q.1 + j₁ * j₂,
      J.add_mem (J.add_mem (J.mul_mem_left _ _ hj₂) (J.mul_mem_right _ _ hj₁))
        (J.mul_mem_left _ _ hj₂), ?_⟩
    change p.2 * q.2 = f (p.1 * q.1) + (f p.1 * j₂ + j₁ * f q.1 + j₁ * j₂)
    rw [hp, hq, map_mul, mul_add, add_mul, add_mul]
    abel

/-- Definitional underlying set of `PaperLib.RingHom.twoSidedAmalgamation`. -/
theorem twoSidedAmalgamation_def (f : A →+* B) (J : TwoSidedIdeal B) :
    (twoSidedAmalgamation f J : Set (A × B)) = {p | ∃ j ∈ J, p.2 = f p.1 + j} := by rfl

/-- Elementwise membership in `twoSidedAmalgamation f J`. -/
@[simp, grind =]
theorem mem_twoSidedAmalgamation (f : A →+* B) (J : TwoSidedIdeal B) {p : A × B} :
    p ∈ twoSidedAmalgamation f J ↔ ∃ j ∈ J, p.2 = f p.1 + j := Iff.rfl

/-- Difference criterion for membership in `twoSidedAmalgamation f J`:
`p ∈ twoSidedAmalgamation f J` if and only if `p.2 - f p.1 ∈ J`. -/
theorem mem_twoSidedAmalgamation_iff_sub_mem (f : A →+* B) (J : TwoSidedIdeal B) {p : A × B} :
    p ∈ twoSidedAmalgamation f J ↔ p.2 - f p.1 ∈ J := by
  rw [mem_twoSidedAmalgamation]
  refine ⟨?_, fun h ↦ ⟨p.2 - f p.1, h, by abel⟩⟩
  rintro ⟨j, hj, h⟩
  simpa [h] using hj

/-- Monotonicity of `twoSidedAmalgamation f` in the two-sided ideal `J`. -/
theorem twoSidedAmalgamation_mono (f : A →+* B) {J₁ J₂ : TwoSidedIdeal B} (h : J₁ ≤ J₂) :
    twoSidedAmalgamation f J₁ ≤ twoSidedAmalgamation f J₂ := by
  rintro p ⟨j, hj, hp⟩
  exact ⟨j, h hj, hp⟩

/-- First projection `twoSidedAmalgamation f J →+* A` sending `(a, f a + j)` to `a`. -/
def twoSidedAmalgamationFst (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamation f J →+* A :=
  (_root_.RingHom.fst A B).comp (twoSidedAmalgamation f J).subtype

/-- Definitional formula for `PaperLib.RingHom.twoSidedAmalgamationFst`. -/
theorem twoSidedAmalgamationFst_def (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamationFst f J =
      (_root_.RingHom.fst A B).comp (twoSidedAmalgamation f J).subtype := by rfl

/-- Evaluation of `twoSidedAmalgamationFst f J`. -/
@[simp, grind =]
theorem twoSidedAmalgamationFst_apply (f : A →+* B) (J : TwoSidedIdeal B)
    (x : twoSidedAmalgamation f J) :
    twoSidedAmalgamationFst f J x = x.1.1 := by rfl

/-- The first projection `twoSidedAmalgamationFst f J` is surjective onto `A`. -/
theorem twoSidedAmalgamationFst_surjective (f : A →+* B) (J : TwoSidedIdeal B) :
    Function.Surjective (twoSidedAmalgamationFst f J) :=
  fun a ↦ ⟨⟨(a, f a), 0, J.zero_mem, (add_zero (f a)).symm⟩, rfl⟩

/-- Kernel membership for `twoSidedAmalgamationFst f J`. -/
@[simp, grind =]
theorem mem_ker_twoSidedAmalgamationFst (f : A →+* B) (J : TwoSidedIdeal B)
    {x : twoSidedAmalgamation f J} :
    x ∈ TwoSidedIdeal.ker (twoSidedAmalgamationFst f J) ↔ x.1.1 = 0 := by
  rw [TwoSidedIdeal.mem_ker, twoSidedAmalgamationFst_apply]

/-- Every element in the kernel of `twoSidedAmalgamationFst f J` has second coordinate in `J`. -/
theorem snd_mem_of_mem_ker_twoSidedAmalgamationFst (f : A →+* B) (J : TwoSidedIdeal B)
    {x : twoSidedAmalgamation f J} (hx : x ∈ TwoSidedIdeal.ker (twoSidedAmalgamationFst f J)) :
    x.1.2 ∈ J := by
  have hx1 : x.1.1 = 0 := (mem_ker_twoSidedAmalgamationFst f J).mp hx
  obtain ⟨j, hj, hjeq⟩ := (mem_twoSidedAmalgamation f J).mp x.2
  rw [hjeq, hx1, map_zero, zero_add]
  exact hj

/-- Second projection `twoSidedAmalgamation f J →+* amalgamatedRange f J` sending `(a, f a + j)`
to `f a + j`. -/
def twoSidedAmalgamationSnd (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamation f J →+* amalgamatedRange f J :=
  ((_root_.RingHom.snd A B).comp (twoSidedAmalgamation f J).subtype).codRestrict
    (amalgamatedRange f J)
    fun x ↦ (mem_amalgamatedRange f J).mpr
      (let ⟨j, hj, h⟩ := (mem_twoSidedAmalgamation f J).mp x.2;
        ⟨x.1.1, j, hj, by simpa using h.symm⟩)

/-- Definitional formula for `PaperLib.RingHom.twoSidedAmalgamationSnd`. -/
theorem twoSidedAmalgamationSnd_def (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamationSnd f J =
      ((_root_.RingHom.snd A B).comp (twoSidedAmalgamation f J).subtype).codRestrict
        (amalgamatedRange f J)
        fun x ↦ (mem_amalgamatedRange f J).mpr
          (let ⟨j, hj, h⟩ := (mem_twoSidedAmalgamation f J).mp x.2;
            ⟨x.1.1, j, hj, by simpa using h.symm⟩) := by rfl

/-- Coercion to `B` of `twoSidedAmalgamationSnd f J x`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationSnd (f : A →+* B) (J : TwoSidedIdeal B)
    (x : twoSidedAmalgamation f J) :
    (twoSidedAmalgamationSnd f J x : B) = x.1.2 := by rfl

/-- The second projection `twoSidedAmalgamationSnd f J` is surjective onto
`amalgamatedRange f J`. -/
theorem twoSidedAmalgamationSnd_surjective (f : A →+* B) (J : TwoSidedIdeal B) :
    Function.Surjective (twoSidedAmalgamationSnd f J) := by
  rintro ⟨b, a, j, hj, rfl⟩
  exact ⟨⟨(a, f a + j), j, hj, rfl⟩, Subtype.ext rfl⟩

/-- Kernel membership for `twoSidedAmalgamationSnd f J`. -/
@[simp, grind =]
theorem mem_ker_twoSidedAmalgamationSnd (f : A →+* B) (J : TwoSidedIdeal B)
    {x : twoSidedAmalgamation f J} :
    x ∈ TwoSidedIdeal.ker (twoSidedAmalgamationSnd f J) ↔ x.1.2 = 0 := by
  rw [TwoSidedIdeal.mem_ker, ← Subtype.coe_inj, coe_twoSidedAmalgamationSnd, Subring.coe_zero]

/-- Every element in the kernel of `twoSidedAmalgamationSnd f J` has first coordinate in
`J.comap f.toNonUnitalRingHom`. -/
theorem fst_mem_comap_of_mem_ker_twoSidedAmalgamationSnd (f : A →+* B) (J : TwoSidedIdeal B)
    {x : twoSidedAmalgamation f J} (hx : x ∈ TwoSidedIdeal.ker (twoSidedAmalgamationSnd f J)) :
    x.1.1 ∈ J.comap f.toNonUnitalRingHom := by
  rw [TwoSidedIdeal.mem_comap]
  have hx2 : x.1.2 = 0 := (mem_ker_twoSidedAmalgamationSnd f J).mp hx
  have hsub : x.1.2 - f x.1.1 ∈ J := (mem_twoSidedAmalgamation_iff_sub_mem f J).mp x.2
  rw [hx2, zero_sub, neg_mem_iff] at hsub
  exact hsub

/-- Diagonal section `A →+* twoSidedAmalgamation f J` sending `a` to `(a, f a)`. -/
def twoSidedAmalgamationSection (f : A →+* B) (J : TwoSidedIdeal B) :
    A →+* twoSidedAmalgamation f J :=
  ((_root_.RingHom.id A).prod f).codRestrict (twoSidedAmalgamation f J) fun a ↦
    (mem_twoSidedAmalgamation f J).mpr ⟨0, J.zero_mem, by simp⟩

/-- Definitional formula for `PaperLib.RingHom.twoSidedAmalgamationSection`. -/
theorem twoSidedAmalgamationSection_def (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamationSection f J =
      ((_root_.RingHom.id A).prod f).codRestrict (twoSidedAmalgamation f J) fun a ↦
        (mem_twoSidedAmalgamation f J).mpr ⟨0, J.zero_mem, by simp⟩ := by rfl

/-- Coercion to `A × B` of `twoSidedAmalgamationSection f J a`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationSection (f : A →+* B) (J : TwoSidedIdeal B) (a : A) :
    (twoSidedAmalgamationSection f J a : A × B) = (a, f a) := by rfl

/-- `twoSidedAmalgamationSection` is a right inverse to `twoSidedAmalgamationFst`. -/
@[simp]
theorem twoSidedAmalgamationFst_comp_twoSidedAmalgamationSection (f : A →+* B)
    (J : TwoSidedIdeal B) :
    (twoSidedAmalgamationFst f J).comp (twoSidedAmalgamationSection f J) =
      _root_.RingHom.id A := by
  ext a
  simp

/-- Composing `twoSidedAmalgamationSnd` with `twoSidedAmalgamationSection` yields
`amalgamatedRangeLift`. -/
@[simp]
theorem twoSidedAmalgamationSnd_comp_twoSidedAmalgamationSection (f : A →+* B)
    (J : TwoSidedIdeal B) :
    (twoSidedAmalgamationSnd f J).comp (twoSidedAmalgamationSection f J) =
      amalgamatedRangeLift f J := by
  ext a
  simp

/-- Amalgamation along the improper ideal `⊤` equals `⊤ : Subring (A × B)`. -/
@[simp]
theorem twoSidedAmalgamation_top (f : A →+* B) : twoSidedAmalgamation f ⊤ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_twoSidedAmalgamation_iff_sub_mem f ⊤).mpr (TwoSidedIdeal.mem_top B)

/-- Ring equivalence identifying `twoSidedAmalgamation f ⊤` with `A × B`. -/
def twoSidedAmalgamationTopEquiv (f : A →+* B) : twoSidedAmalgamation f ⊤ ≃+* A × B :=
  (RingEquiv.subringCongr (twoSidedAmalgamation_top f)).trans Subring.topEquiv

/-- Evaluating `twoSidedAmalgamationTopEquiv f x` returns the underlying pair `x.1`. -/
@[simp, grind =]
theorem twoSidedAmalgamationTopEquiv_apply (f : A →+* B) (x : twoSidedAmalgamation f ⊤) :
    twoSidedAmalgamationTopEquiv f x = x.1 := by rfl

/-- Coercion to `A × B` of `(twoSidedAmalgamationTopEquiv f).symm p`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationTopEquiv_symm (f : A →+* B) (p : A × B) :
    ((twoSidedAmalgamationTopEquiv f).symm p : A × B) = p := by rfl

/-- The second projection `twoSidedAmalgamationSnd f J` is injective if and only if
`J.comap f.toNonUnitalRingHom = ⊥`. -/
theorem twoSidedAmalgamationSnd_injective_iff (f : A →+* B) (J : TwoSidedIdeal B) :
    Function.Injective (twoSidedAmalgamationSnd f J) ↔ J.comap f.toNonUnitalRingHom = ⊥ := by
  rw [← TwoSidedIdeal.ker_eq_bot (twoSidedAmalgamationSnd f J)]
  constructor
  · intro hker
    refine le_bot_iff.mp fun a ha ↦ ?_
    rw [TwoSidedIdeal.mem_comap] at ha
    have hmem : (a, (0 : B)) ∈ twoSidedAmalgamation f J :=
      (mem_twoSidedAmalgamation_iff_sub_mem f J).mpr
        (by change (0 : B) - f a ∈ J; rw [zero_sub]; exact J.neg_mem ha)
    have hxker : (⟨(a, 0), hmem⟩ : twoSidedAmalgamation f J) ∈
        TwoSidedIdeal.ker (twoSidedAmalgamationSnd f J) :=
      (mem_ker_twoSidedAmalgamationSnd f J).mpr rfl
    rw [hker, TwoSidedIdeal.mem_bot] at hxker
    exact congrArg (fun z : twoSidedAmalgamation f J ↦ z.1.1) hxker
  · intro hbot
    refine le_bot_iff.mp fun x hx ↦ ?_
    have hx1 : x.1.1 ∈ J.comap f.toNonUnitalRingHom :=
      fst_mem_comap_of_mem_ker_twoSidedAmalgamationSnd f J hx
    rw [hbot, TwoSidedIdeal.mem_bot] at hx1
    have hx2 : x.1.2 = 0 := (mem_ker_twoSidedAmalgamationSnd f J).mp hx
    exact Subtype.ext (Prod.ext hx1 hx2)

/-- When `J.comap f.toNonUnitalRingHom = ⊥`, `twoSidedAmalgamationSnd f J` induces a ring
isomorphism `twoSidedAmalgamation f J ≃+* amalgamatedRange f J`. -/
noncomputable def twoSidedAmalgamationOfComapEqBotEquiv (f : A →+* B) {J : TwoSidedIdeal B}
    (h : J.comap f.toNonUnitalRingHom = ⊥) :
    twoSidedAmalgamation f J ≃+* amalgamatedRange f J :=
  RingEquiv.ofBijective (twoSidedAmalgamationSnd f J)
    ⟨(twoSidedAmalgamationSnd_injective_iff f J).mpr h, twoSidedAmalgamationSnd_surjective f J⟩

/-- Evaluating `twoSidedAmalgamationOfComapEqBotEquiv f h` equals
`twoSidedAmalgamationSnd f J`. -/
@[simp, grind =]
theorem twoSidedAmalgamationOfComapEqBotEquiv_apply (f : A →+* B) {J : TwoSidedIdeal B}
    (h : J.comap f.toNonUnitalRingHom = ⊥) (x : twoSidedAmalgamation f J) :
    twoSidedAmalgamationOfComapEqBotEquiv f h x = twoSidedAmalgamationSnd f J x := by rfl

/-- The second coordinate of `(twoSidedAmalgamationOfComapEqBotEquiv f h).symm y` is `y`. -/
@[simp, grind =]
theorem twoSidedAmalgamationOfComapEqBotEquiv_symm_snd (f : A →+* B) {J : TwoSidedIdeal B}
    (h : J.comap f.toNonUnitalRingHom = ⊥) (y : amalgamatedRange f J) :
    ((twoSidedAmalgamationOfComapEqBotEquiv f h).symm y : A × B).2 = y := by
  have hy := (twoSidedAmalgamationOfComapEqBotEquiv f h).apply_symm_apply y
  rw [twoSidedAmalgamationOfComapEqBotEquiv_apply] at hy
  exact congrArg Subtype.val hy

/-- Applying `(twoSidedAmalgamationOfComapEqBotEquiv f h).symm` to `twoSidedAmalgamationSnd f J x`
returns `x`. -/
@[simp]
theorem twoSidedAmalgamationOfComapEqBotEquiv_symm_apply (f : A →+* B) {J : TwoSidedIdeal B}
    (h : J.comap f.toNonUnitalRingHom = ⊥) (x : twoSidedAmalgamation f J) :
    (twoSidedAmalgamationOfComapEqBotEquiv f h).symm (twoSidedAmalgamationSnd f J x) = x :=
  (twoSidedAmalgamationOfComapEqBotEquiv f h).symm_apply_apply x

/-- Ring equivalence identifying `twoSidedAmalgamation f ⊥` with `A`. -/
def twoSidedAmalgamationBotEquiv (f : A →+* B) : twoSidedAmalgamation f ⊥ ≃+* A :=
  RingEquiv.ofRingHom (twoSidedAmalgamationFst f ⊥) (twoSidedAmalgamationSection f ⊥)
    (twoSidedAmalgamationFst_comp_twoSidedAmalgamationSection f ⊥)
    (by
      ext x
      · rfl
      · obtain ⟨j, hj, hp⟩ := (mem_twoSidedAmalgamation f ⊥).mp x.2
        rw [TwoSidedIdeal.mem_bot] at hj
        simp [hp, hj])

/-- Evaluating `twoSidedAmalgamationBotEquiv f x` returns `x.1.1`. -/
@[simp, grind =]
theorem twoSidedAmalgamationBotEquiv_apply (f : A →+* B) (x : twoSidedAmalgamation f ⊥) :
    twoSidedAmalgamationBotEquiv f x = x.1.1 := by rfl

/-- Evaluating `(twoSidedAmalgamationBotEquiv f).symm a` returns
`twoSidedAmalgamationSection f ⊥ a`. -/
@[simp, grind =]
theorem twoSidedAmalgamationBotEquiv_symm_apply (f : A →+* B) (a : A) :
    (twoSidedAmalgamationBotEquiv f).symm a = twoSidedAmalgamationSection f ⊥ a := by rfl

end Amalgamation

section AmalgamationDup

/-- Amalgamated duplication of a ring `A` along a two-sided ideal `I : TwoSidedIdeal A`,
defined as `twoSidedAmalgamation (_root_.RingHom.id A) I ≤ A × A`. -/
def amalgamationDup (A : Type*) [Ring A] (I : TwoSidedIdeal A) : Subring (A × A) :=
  twoSidedAmalgamation (_root_.RingHom.id A) I

/-- Definitional formula for `PaperLib.RingHom.amalgamationDup`. -/
theorem amalgamationDup_def (A : Type*) [Ring A] (I : TwoSidedIdeal A) :
    amalgamationDup A I = twoSidedAmalgamation (_root_.RingHom.id A) I := by rfl

/-- Elementwise membership in `amalgamationDup A I`. -/
@[simp, grind =]
theorem mem_amalgamationDup (A : Type*) [Ring A] (I : TwoSidedIdeal A) {p : A × A} :
    p ∈ amalgamationDup A I ↔ ∃ i ∈ I, p.2 = p.1 + i := by
  rw [amalgamationDup_def, mem_twoSidedAmalgamation, _root_.RingHom.id_apply]

/-- For the identity homomorphism on `A`, the amalgamated range along any ideal `I` is `⊤`. -/
@[simp]
theorem amalgamatedRange_id (A : Type*) [Ring A] (I : TwoSidedIdeal A) :
    amalgamatedRange (_root_.RingHom.id A) I = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ map_mem_amalgamatedRange (_root_.RingHom.id A) I a

end AmalgamationDup

/-! ### 3. Bi-amalgamated algebra `A ⋈^{f, g} (J, J')` -/

section BiAmalgamation

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- For unital ring homomorphisms `f : A →+* B`, `g : A →+* C` and two-sided ideals
`J : TwoSidedIdeal B`, `J' : TwoSidedIdeal C`, the bi-amalgamation `biAmalgamation f g J J'` is
the subring `{(f a + j, g a + j') | a ∈ A, j ∈ J, j' ∈ J'} ≤ B × C`. -/
def biAmalgamation (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) : Subring (B × C) where
  carrier := {p | ∃ a j j', j ∈ J ∧ j' ∈ J' ∧ p = (f a + j, g a + j')}
  zero_mem' := ⟨0, 0, 0, J.zero_mem, J'.zero_mem, Prod.ext (by simp) (by simp)⟩
  one_mem' := ⟨1, 0, 0, J.zero_mem, J'.zero_mem, Prod.ext (by simp) (by simp)⟩
  add_mem' := by
    rintro p q ⟨a₁, j₁, j₁', hj₁, hj₁', hp⟩ ⟨a₂, j₂, j₂', hj₂, hj₂', hq⟩
    refine ⟨a₁ + a₂, j₁ + j₂, j₁' + j₂', J.add_mem hj₁ hj₂, J'.add_mem hj₁' hj₂', ?_⟩
    rw [hp, hq, Prod.mk_add_mk, map_add, map_add, Prod.mk.injEq]
    exact ⟨add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _⟩
  neg_mem' := by
    rintro p ⟨a, j, j', hj, hj', hp⟩
    refine ⟨-a, -j, -j', J.neg_mem hj, J'.neg_mem hj', ?_⟩
    rw [hp, Prod.neg_mk, map_neg, map_neg, Prod.mk.injEq]
    exact ⟨neg_add _ _, neg_add _ _⟩
  mul_mem' := by
    rintro p q ⟨a₁, j₁, j₁', hj₁, hj₁', hp⟩ ⟨a₂, j₂, j₂', hj₂, hj₂', hq⟩
    refine ⟨a₁ * a₂,
      f a₁ * j₂ + j₁ * f a₂ + j₁ * j₂,
      g a₁ * j₂' + j₁' * g a₂ + j₁' * j₂',
      J.add_mem (J.add_mem (J.mul_mem_left _ _ hj₂) (J.mul_mem_right _ _ hj₁))
        (J.mul_mem_left _ _ hj₂),
      J'.add_mem (J'.add_mem (J'.mul_mem_left _ _ hj₂') (J'.mul_mem_right _ _ hj₁'))
        (J'.mul_mem_left _ _ hj₂'), ?_⟩
    rw [hp, hq, Prod.mk_mul_mk, map_mul, map_mul, Prod.mk.injEq]
    constructor
    · rw [add_mul, mul_add, mul_add, add_assoc, ← add_assoc (f a₁ * j₂)]
    · rw [add_mul, mul_add, mul_add, add_assoc, ← add_assoc (g a₁ * j₂')]

/-- Definitional underlying set of `PaperLib.RingHom.biAmalgamation`. -/
theorem biAmalgamation_def (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    (biAmalgamation f g J J' : Set (B × C)) =
      {p | ∃ a j j', j ∈ J ∧ j' ∈ J' ∧ p = (f a + j, g a + j')} := by rfl

/-- Elementwise membership in `biAmalgamation f g J J'`. -/
@[simp, grind =]
theorem mem_biAmalgamation (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) {p : B × C} :
    p ∈ biAmalgamation f g J J' ↔
      ∃ a j j', j ∈ J ∧ j' ∈ J' ∧ p = (f a + j, g a + j') := Iff.rfl

/-- `biAmalgamation f g J J'` is contained in the product subring
`(amalgamatedRange f J).prod (amalgamatedRange g J')`. -/
theorem biAmalgamation_le_prod (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamation f g J J' ≤ (amalgamatedRange f J).prod (amalgamatedRange g J') := by
  rintro p ⟨a, j, j', hj, hj', rfl⟩
  exact ⟨⟨a, j, hj, rfl⟩, ⟨a, j', hj', rfl⟩⟩

/-- Bi-amalgamation along `(_root_.RingHom.id A, f)` and `(⊥, J)` coincides with
`twoSidedAmalgamation f J`. -/
theorem biAmalgamation_id_bot (f : A →+* B) (J : TwoSidedIdeal B) :
    biAmalgamation (_root_.RingHom.id A) f ⊥ J = twoSidedAmalgamation f J := by
  ext ⟨a, b⟩
  simp only [mem_biAmalgamation, TwoSidedIdeal.mem_bot, _root_.RingHom.id_apply,
    mem_twoSidedAmalgamation]
  constructor
  · rintro ⟨a', j, j', rfl, hj', h⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    simp only [add_zero] at ha
    exact ⟨j', hj', by rw [hb, ← ha]⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨a, 0, j, rfl, hj, Prod.ext (add_zero a).symm hb⟩

/-- Ring equivalence identifying `biAmalgamation (_root_.RingHom.id A) f ⊥ J` with
`twoSidedAmalgamation f J`. -/
def biAmalgamationIdBotEquiv (f : A →+* B) (J : TwoSidedIdeal B) :
    biAmalgamation (_root_.RingHom.id A) f ⊥ J ≃+* twoSidedAmalgamation f J :=
  RingEquiv.subringCongr (biAmalgamation_id_bot f J)

/-- Coercion to `A × B` of `biAmalgamationIdBotEquiv f J x`. -/
@[simp, grind =]
theorem coe_biAmalgamationIdBotEquiv (f : A →+* B) (J : TwoSidedIdeal B)
    (x : biAmalgamation (_root_.RingHom.id A) f ⊥ J) :
    (biAmalgamationIdBotEquiv f J x : A × B) = x := by rfl

/-- First projection `biAmalgamation f g J J' →+* amalgamatedRange f J`. -/
def biAmalgamationFst (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamation f g J J' →+* amalgamatedRange f J :=
  ((_root_.RingHom.fst B C).comp (biAmalgamation f g J J').subtype).codRestrict
    (amalgamatedRange f J)
    fun x ↦ (mem_amalgamatedRange f J).mpr
      (by
        obtain ⟨a, j, _, hj, _, h⟩ := (mem_biAmalgamation f g J J').mp x.2
        exact ⟨a, j, hj, by simpa using (congrArg Prod.fst h).symm⟩)

/-- Definitional formula for `PaperLib.RingHom.biAmalgamationFst`. -/
theorem biAmalgamationFst_def (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamationFst f g J J' =
      ((_root_.RingHom.fst B C).comp (biAmalgamation f g J J').subtype).codRestrict
        (amalgamatedRange f J)
        fun x ↦ (mem_amalgamatedRange f J).mpr
          (by
            obtain ⟨a, j, _, hj, _, h⟩ := (mem_biAmalgamation f g J J').mp x.2
            exact ⟨a, j, hj, by simpa using (congrArg Prod.fst h).symm⟩) := by rfl

/-- Coercion to `B` of `biAmalgamationFst f g J J' x`. -/
@[simp, grind =]
theorem coe_biAmalgamationFst (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    (biAmalgamationFst f g J J' x : B) = x.1.1 := by rfl

/-- The first projection `biAmalgamationFst f g J J'` is surjective onto
`amalgamatedRange f J`. -/
theorem biAmalgamationFst_surjective (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    Function.Surjective (biAmalgamationFst f g J J') := by
  rintro ⟨b, a, j, hj, rfl⟩
  refine ⟨⟨(f a + j, g a), a, j, 0, hj, J'.zero_mem, ?_⟩, Subtype.ext rfl⟩
  simp

/-- Second projection `biAmalgamation f g J J' →+* amalgamatedRange g J'`. -/
def biAmalgamationSnd (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamation f g J J' →+* amalgamatedRange g J' :=
  ((_root_.RingHom.snd B C).comp (biAmalgamation f g J J').subtype).codRestrict
    (amalgamatedRange g J')
    fun x ↦ (mem_amalgamatedRange g J').mpr
      (by
        obtain ⟨a, _, j', _, hj', h⟩ := (mem_biAmalgamation f g J J').mp x.2
        exact ⟨a, j', hj', by simpa using (congrArg Prod.snd h).symm⟩)

/-- Definitional formula for `PaperLib.RingHom.biAmalgamationSnd`. -/
theorem biAmalgamationSnd_def (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamationSnd f g J J' =
      ((_root_.RingHom.snd B C).comp (biAmalgamation f g J J').subtype).codRestrict
        (amalgamatedRange g J')
        fun x ↦ (mem_amalgamatedRange g J').mpr
          (by
            obtain ⟨a, _, j', _, hj', h⟩ := (mem_biAmalgamation f g J J').mp x.2
            exact ⟨a, j', hj', by simpa using (congrArg Prod.snd h).symm⟩) := by rfl

/-- Coercion to `C` of `biAmalgamationSnd f g J J' x`. -/
@[simp, grind =]
theorem coe_biAmalgamationSnd (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    (biAmalgamationSnd f g J J' x : C) = x.1.2 := by rfl

/-- The second projection `biAmalgamationSnd f g J J'` is surjective onto
`amalgamatedRange g J'`. -/
theorem biAmalgamationSnd_surjective (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    Function.Surjective (biAmalgamationSnd f g J J') := by
  rintro ⟨c, a, j', hj', rfl⟩
  refine ⟨⟨(f a, g a + j'), a, 0, j', J.zero_mem, hj', ?_⟩, Subtype.ext rfl⟩
  simp

/-- The canonical two-sided ideal `{0} × J'` inside `biAmalgamation f g J J'`. -/
def biAmalgamationZeroProdIdeal (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    TwoSidedIdeal (biAmalgamation f g J J') :=
  TwoSidedIdeal.ker (biAmalgamationFst f g J J') ⊓
    (amalgamatedRangeIdeal g J').comap (biAmalgamationSnd f g J J').toNonUnitalRingHom

/-- Membership in `biAmalgamationZeroProdIdeal f g J J'` means `x.1.1 = 0` and `x.1.2 ∈ J'`. -/
@[simp, grind =]
theorem mem_biAmalgamationZeroProdIdeal (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) {x : biAmalgamation f g J J'} :
    x ∈ biAmalgamationZeroProdIdeal f g J J' ↔ x.1.1 = 0 ∧ x.1.2 ∈ J' := by
  rw [biAmalgamationZeroProdIdeal, TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_ker,
    TwoSidedIdeal.mem_comap, ← Subtype.coe_inj, coe_biAmalgamationFst, Subring.coe_zero]
  change x.1.1 = 0 ∧ (biAmalgamationSnd f g J J' x) ∈ amalgamatedRangeIdeal g J' ↔ _
  simp

/-- The canonical two-sided ideal `J × {0}` inside `biAmalgamation f g J J'`. -/
def biAmalgamationProdZeroIdeal (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    TwoSidedIdeal (biAmalgamation f g J J') :=
  (amalgamatedRangeIdeal f J).comap (biAmalgamationFst f g J J').toNonUnitalRingHom ⊓
    TwoSidedIdeal.ker (biAmalgamationSnd f g J J')

/-- Membership in `biAmalgamationProdZeroIdeal f g J J'` means `x.1.1 ∈ J` and `x.1.2 = 0`. -/
@[simp, grind =]
theorem mem_biAmalgamationProdZeroIdeal (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) {x : biAmalgamation f g J J'} :
    x ∈ biAmalgamationProdZeroIdeal f g J J' ↔ x.1.1 ∈ J ∧ x.1.2 = 0 := by
  rw [biAmalgamationProdZeroIdeal, TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_ker,
    TwoSidedIdeal.mem_comap, ← Subtype.coe_inj, coe_biAmalgamationSnd, Subring.coe_zero]
  change (biAmalgamationFst f g J J' x) ∈ amalgamatedRangeIdeal f J ∧ x.1.2 = 0 ↔ _
  simp

/-- Exact characterization of when `TwoSidedIdeal.ker (biAmalgamationFst f g J J')` coincides with
`{0} × J'`. -/
theorem ker_biAmalgamationFst_eq_iff (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    TwoSidedIdeal.ker (biAmalgamationFst f g J J') = biAmalgamationZeroProdIdeal f g J J' ↔
      J.comap f.toNonUnitalRingHom ≤ J'.comap g.toNonUnitalRingHom := by
  constructor
  · intro hker a ha
    rw [TwoSidedIdeal.mem_comap] at ha ⊢
    have hfa : f a ∈ J := ha
    have hxmem : (0, g a) ∈ biAmalgamation f g J J' :=
      ⟨a, -f a, 0, J.neg_mem hfa, J'.zero_mem,
        Prod.ext (add_neg_cancel (f a)).symm (add_zero (g a)).symm⟩
    have hxker : (⟨(0, g a), hxmem⟩ : biAmalgamation f g J J') ∈
        TwoSidedIdeal.ker (biAmalgamationFst f g J J') := by
      rw [TwoSidedIdeal.mem_ker, ← Subtype.coe_inj, coe_biAmalgamationFst, Subring.coe_zero]
    rw [hker, mem_biAmalgamationZeroProdIdeal] at hxker
    exact hxker.2
  · intro hle
    ext x
    rw [TwoSidedIdeal.mem_ker, ← Subtype.coe_inj, coe_biAmalgamationFst, Subring.coe_zero,
      mem_biAmalgamationZeroProdIdeal]
    refine ⟨fun hx1 ↦ ⟨hx1, ?_⟩, And.left⟩
    obtain ⟨a, j, j', hj, hj', hpair⟩ := (mem_biAmalgamation f g J J').mp x.2
    have hfa : f a + j = 0 := by
      have hfst : x.1.1 = f a + j := congrArg Prod.fst hpair
      rw [← hfst, hx1]
    have haJ : a ∈ J.comap f.toNonUnitalRingHom := by
      rw [TwoSidedIdeal.mem_comap]
      change f a ∈ J
      rw [eq_neg_of_add_eq_zero_left hfa]
      exact J.neg_mem hj
    have haJ' : g a ∈ J' := (TwoSidedIdeal.mem_comap g.toNonUnitalRingHom).mp (hle haJ)
    have hc : x.1.2 = g a + j' := congrArg Prod.snd hpair
    rw [hc]
    exact J'.add_mem haJ' hj'

/-- Exact characterization of when `TwoSidedIdeal.ker (biAmalgamationSnd f g J J')` coincides with
`J × {0}`. -/
theorem ker_biAmalgamationSnd_eq_iff (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    TwoSidedIdeal.ker (biAmalgamationSnd f g J J') = biAmalgamationProdZeroIdeal f g J J' ↔
      J'.comap g.toNonUnitalRingHom ≤ J.comap f.toNonUnitalRingHom := by
  constructor
  · intro hker a ha
    rw [TwoSidedIdeal.mem_comap] at ha ⊢
    have hga : g a ∈ J' := ha
    have hxmem : (f a, 0) ∈ biAmalgamation f g J J' :=
      ⟨a, 0, -g a, J.zero_mem, J'.neg_mem hga,
        Prod.ext (add_zero (f a)).symm (add_neg_cancel (g a)).symm⟩
    have hxker : (⟨(f a, 0), hxmem⟩ : biAmalgamation f g J J') ∈
        TwoSidedIdeal.ker (biAmalgamationSnd f g J J') := by
      rw [TwoSidedIdeal.mem_ker, ← Subtype.coe_inj, coe_biAmalgamationSnd, Subring.coe_zero]
    rw [hker, mem_biAmalgamationProdZeroIdeal] at hxker
    exact hxker.1
  · intro hle
    ext x
    rw [TwoSidedIdeal.mem_ker, ← Subtype.coe_inj, coe_biAmalgamationSnd, Subring.coe_zero,
      mem_biAmalgamationProdZeroIdeal]
    refine ⟨fun hx2 ↦ ⟨?_, hx2⟩, And.right⟩
    obtain ⟨a, j, j', hj, hj', hpair⟩ := (mem_biAmalgamation f g J J').mp x.2
    have hga : g a + j' = 0 := by
      have hsnd : x.1.2 = g a + j' := congrArg Prod.snd hpair
      rw [← hsnd, hx2]
    have haJ' : a ∈ J'.comap g.toNonUnitalRingHom := by
      rw [TwoSidedIdeal.mem_comap]
      change g a ∈ J'
      rw [eq_neg_of_add_eq_zero_left hga]
      exact J'.neg_mem hj'
    have haJ : f a ∈ J := (TwoSidedIdeal.mem_comap f.toNonUnitalRingHom).mp (hle haJ')
    have hb : x.1.1 = f a + j := congrArg Prod.fst hpair
    rw [hb]
    exact J.add_mem haJ hj

/-- Under `J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, the kernel of
`biAmalgamationFst f g J J'` is `{0} × J'`. -/
theorem ker_biAmalgamationFst (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    TwoSidedIdeal.ker (biAmalgamationFst f g J J') = biAmalgamationZeroProdIdeal f g J J' :=
  (ker_biAmalgamationFst_eq_iff f g J J').mpr hI.le

/-- Under `J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, the kernel of
`biAmalgamationSnd f g J J'` is `J × {0}`. -/
theorem ker_biAmalgamationSnd (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    TwoSidedIdeal.ker (biAmalgamationSnd f g J J') = biAmalgamationProdZeroIdeal f g J J' :=
  (ker_biAmalgamationSnd_eq_iff f g J J').mpr hI.ge

/-- Elementwise kernel membership for `biAmalgamationFst` under
`J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`. -/
theorem mem_ker_biAmalgamationFst (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {x : biAmalgamation f g J J'} :
    x ∈ TwoSidedIdeal.ker (biAmalgamationFst f g J J') ↔ x.1.1 = 0 ∧ x.1.2 ∈ J' := by
  rw [ker_biAmalgamationFst f g hI, mem_biAmalgamationZeroProdIdeal]

/-- Elementwise kernel membership for `biAmalgamationSnd` under
`J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`. -/
theorem mem_ker_biAmalgamationSnd (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {x : biAmalgamation f g J J'} :
    x ∈ TwoSidedIdeal.ker (biAmalgamationSnd f g J J') ↔ x.1.1 ∈ J ∧ x.1.2 = 0 := by
  rw [ker_biAmalgamationSnd f g hI, mem_biAmalgamationProdZeroIdeal]

/-- First Isomorphism Theorem for `biAmalgamationFst`:
`biAmalgamation f g J J' ⧸ TwoSidedIdeal.ker (biAmalgamationFst f g J J') ≃+*`
`amalgamatedRange f J`. -/
noncomputable def quotientKerBiAmalgamationFstEquiv (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamation f g J J' ⧸ TwoSidedIdeal.ker (biAmalgamationFst f g J J') ≃+*
      amalgamatedRange f J :=
  (TwoSidedIdeal.quotEquivOfEq (by
    ext x
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker]
    rfl)).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (biAmalgamationFst f g J J').toNonUnitalRingHom
      (biAmalgamationFst_surjective f g J J'))

/-- Evaluating `quotientKerBiAmalgamationFstEquiv` on a coset yields `biAmalgamationFst`. -/
@[simp, grind =]
theorem quotientKerBiAmalgamationFstEquiv_mk (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    quotientKerBiAmalgamationFstEquiv f g J J'
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (biAmalgamationFst f g J J')) x) =
      biAmalgamationFst f g J J' x := by
  rw [quotientKerBiAmalgamationFstEquiv, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
  rfl

/-- Applying `(quotientKerBiAmalgamationFstEquiv f g J J').symm` to `biAmalgamationFst f g J J' x`
yields the coset of `x`. -/
@[simp]
theorem quotientKerBiAmalgamationFstEquiv_symm_apply (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    (quotientKerBiAmalgamationFstEquiv f g J J').symm (biAmalgamationFst f g J J' x) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (biAmalgamationFst f g J J')) x := by
  apply (quotientKerBiAmalgamationFstEquiv f g J J').injective
  simp

/-- First Isomorphism Theorem for `biAmalgamationSnd`:
`biAmalgamation f g J J' ⧸ TwoSidedIdeal.ker (biAmalgamationSnd f g J J') ≃+*`
`amalgamatedRange g J'`. -/
noncomputable def quotientKerBiAmalgamationSndEquiv (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) :
    biAmalgamation f g J J' ⧸ TwoSidedIdeal.ker (biAmalgamationSnd f g J J') ≃+*
      amalgamatedRange g J' :=
  (TwoSidedIdeal.quotEquivOfEq (by
    ext x
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker]
    rfl)).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (biAmalgamationSnd f g J J').toNonUnitalRingHom
      (biAmalgamationSnd_surjective f g J J'))

/-- Evaluating `quotientKerBiAmalgamationSndEquiv` on a coset yields `biAmalgamationSnd`. -/
@[simp, grind =]
theorem quotientKerBiAmalgamationSndEquiv_mk (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    quotientKerBiAmalgamationSndEquiv f g J J'
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (biAmalgamationSnd f g J J')) x) =
      biAmalgamationSnd f g J J' x := by
  rw [quotientKerBiAmalgamationSndEquiv, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
  rfl

/-- Applying `(quotientKerBiAmalgamationSndEquiv f g J J').symm` to `biAmalgamationSnd f g J J' x`
yields the coset of `x`. -/
@[simp]
theorem quotientKerBiAmalgamationSndEquiv_symm_apply (f : A →+* B) (g : A →+* C)
    (J : TwoSidedIdeal B) (J' : TwoSidedIdeal C) (x : biAmalgamation f g J J') :
    (quotientKerBiAmalgamationSndEquiv f g J J').symm (biAmalgamationSnd f g J J' x) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (biAmalgamationSnd f g J J')) x := by
  apply (quotientKerBiAmalgamationSndEquiv f g J J').injective
  simp

/-- Under `J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, quotienting
`biAmalgamation f g J J'` by `{0} × J'` yields `amalgamatedRange f J`. -/
noncomputable def biAmalgamationQuotientZeroProdEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    biAmalgamation f g J J' ⧸ biAmalgamationZeroProdIdeal f g J J' ≃+*
      amalgamatedRange f J :=
  (TwoSidedIdeal.quotEquivOfEq (ker_biAmalgamationFst f g hI).symm).trans
    (quotientKerBiAmalgamationFstEquiv f g J J')

/-- Evaluating `biAmalgamationQuotientZeroProdEquiv` on a coset yields `biAmalgamationFst`. -/
@[simp, grind =]
theorem biAmalgamationQuotientZeroProdEquiv_mk (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (x : biAmalgamation f g J J') :
    biAmalgamationQuotientZeroProdEquiv f g hI
      (TwoSidedIdeal.Quotient.mk (biAmalgamationZeroProdIdeal f g J J') x) =
      biAmalgamationFst f g J J' x := by
  rw [biAmalgamationQuotientZeroProdEquiv, RingEquiv.trans_apply,
    TwoSidedIdeal.quotEquivOfEq_mk, quotientKerBiAmalgamationFstEquiv_mk]

/-- Applying `(biAmalgamationQuotientZeroProdEquiv f g hI).symm` to `biAmalgamationFst f g J J' x`
yields the coset of `x`. -/
@[simp]
theorem biAmalgamationQuotientZeroProdEquiv_symm_apply (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (x : biAmalgamation f g J J') :
    (biAmalgamationQuotientZeroProdEquiv f g hI).symm (biAmalgamationFst f g J J' x) =
      TwoSidedIdeal.Quotient.mk (biAmalgamationZeroProdIdeal f g J J') x := by
  apply (biAmalgamationQuotientZeroProdEquiv f g hI).injective
  simp

/-- Under `J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, quotienting
`biAmalgamation f g J J'` by `J × {0}` yields `amalgamatedRange g J'`. -/
noncomputable def biAmalgamationQuotientProdZeroEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    biAmalgamation f g J J' ⧸ biAmalgamationProdZeroIdeal f g J J' ≃+*
      amalgamatedRange g J' :=
  (TwoSidedIdeal.quotEquivOfEq (ker_biAmalgamationSnd f g hI).symm).trans
    (quotientKerBiAmalgamationSndEquiv f g J J')

/-- Evaluating `biAmalgamationQuotientProdZeroEquiv` on a coset yields `biAmalgamationSnd`. -/
@[simp, grind =]
theorem biAmalgamationQuotientProdZeroEquiv_mk (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (x : biAmalgamation f g J J') :
    biAmalgamationQuotientProdZeroEquiv f g hI
      (TwoSidedIdeal.Quotient.mk (biAmalgamationProdZeroIdeal f g J J') x) =
      biAmalgamationSnd f g J J' x := by
  rw [biAmalgamationQuotientProdZeroEquiv, RingEquiv.trans_apply,
    TwoSidedIdeal.quotEquivOfEq_mk, quotientKerBiAmalgamationSndEquiv_mk]

/-- Applying `(biAmalgamationQuotientProdZeroEquiv f g hI).symm` to `biAmalgamationSnd f g J J' x`
yields the coset of `x`. -/
@[simp]
theorem biAmalgamationQuotientProdZeroEquiv_symm_apply (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (x : biAmalgamation f g J J') :
    (biAmalgamationQuotientProdZeroEquiv f g hI).symm (biAmalgamationSnd f g J J' x) =
      TwoSidedIdeal.Quotient.mk (biAmalgamationProdZeroIdeal f g J J') x := by
  apply (biAmalgamationQuotientProdZeroEquiv f g hI).injective
  simp

end BiAmalgamation

end PaperLib.RingHom
