module

public import PaperLib.Algebra.Hyperstructure.NAry.Hyperideal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Quotient Krasner $(m, n)$-Hyperrings, Primality via Domains, and Ideal Correspondence

This module develops the quotient theory of commutative unital Krasner $(m, n)$-hyperrings
(`m, n ≥ 2`) modulo a hyperideal `I : Hyperideal R m n`, following Mirvakili--Davvaz and
Ameri--Norouzi.

## Main declarations
1. **Cosets and quotient congruence (`Hyperideal.coset`, `Hyperideal.quotientRel`,
   `Hyperideal.quotientSetoid`)**: the coset `I.coset r := ⋃ a ∈ I, add2 r a` (equivalently
   single-slot lifting of `haddN`), the congruence relation `I.quotientRel r₁ r₂`, its
   characterizations via `add2 r₁ (-r₂)` and coset equality, and its equivalence proof.
2. **Quotient carrier and `CommKrasnerNAryHyperring` structure (`QuotientHyperring`)**: the
   quotient `Quotient I.quotientSetoid` equipped directly with `Zero`, `One`, `Neg`,
   `HasNAryHyperAdd`, `HasNAryMul`, and `CommKrasnerNAryHyperring` instances (exposing no global
   binary `HyperAdd` or `Mul` instances), evaluation laws (`zero_eq_mk`, `one_eq_mk`, `neg_mk`,
   `add2_mk`, `mul2_mk`, `haddN_mk`, `mulN_mk`), kernel characterization (`mk_eq_zero_iff`), and
   nontriviality (`nontrivial_iff`).
3. **Canonical quotient morphism, universal lifting, primality, and ideal correspondence**:
   - `QuotientHyperring.mkHom`: canonical surjective quotient homomorphism.
   - `QuotientHyperring.liftHom`: universal factorization of homomorphisms vanishing on `I`.
   - `Hyperideal.isPrime_iff_quotient_domain`: `I` is prime iff `I ≠ ⊤` and the quotient
     `QuotientHyperring R m n I` is an `n`-ary hyperintegral domain.
   - `Hyperideal.mapQuotient` and `Hyperideal.IsPrime.mapQuotient`: pushing hyperideals `P ≥ I`
     forward to `QuotientHyperring R m n I` while preserving primality.
-/

public section

namespace NAryHyperstructure

/-! ### Section 1: Cosets and Congruence Relation -/

namespace Hyperideal
section QuotientRel
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- The additive coset `r ⊕ I := ⋃ a ∈ I, add2 r a` of a hyperideal `I` in a commutative unital
Krasner `(m, n)`-hyperring. -/
def coset (I : Hyperideal R m n) (r : R) : Set R :=
  ⋃ a ∈ I, add2 (m := m) r a

/-- Definitional unfolding of `Hyperideal.coset`. -/
lemma coset_def (I : Hyperideal R m n) (r : R) :
    I.coset r = ⋃ a ∈ I, add2 (m := m) r a := by rfl

/-- Membership in `I.coset r` holds iff `x ∈ add2 r a` for some `a ∈ I`. -/
@[simp, grind =] theorem mem_coset_iff {I : Hyperideal R m n} {r x : R} :
    x ∈ I.coset r ↔ ∃ a ∈ I, x ∈ add2 (m := m) r a := by
  simp [coset_def]

/-- Every element `r` lies in its own coset `I.coset r`. -/
theorem self_mem_coset (I : Hyperideal R m n) (r : R) : r ∈ I.coset r :=
  mem_coset_iff.mpr ⟨0, I.zero_mem, by simp⟩

/-- The coset `I.coset r` coincides with single-slot lifting of `haddN` at slot `1` on
`(r, 0, …, 0)` against `(I : Set R)`. -/
theorem coset_eq_liftSlot (I : Hyperideal R m n) (r : R) :
    I.coset r =
      NAryHyperop.liftSlot (HasNAryHyperAdd.haddN (H := R) (m := m))
        ⟨1, by have := CanonicalNAryHypergroup.two_le (H := R) (m := m); omega⟩
        (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := R) (m := m)) r 0 0)
        (I : Set R) := by
  ext x
  simp only [mem_coset_iff, NAryHyperop.mem_liftSlot_iff, SetLike.mem_coe,
    NAryTuple.update_pair_one, add2_def]

/-- The quotient congruence relation modulo a hyperideal `I`: `r₁ ~ r₂` iff `r₁ ∈ add2 r₂ a` for
some `a ∈ I`. -/
def quotientRel (I : Hyperideal R m n) (r₁ r₂ : R) : Prop :=
  ∃ a ∈ I, r₁ ∈ add2 (m := m) r₂ a

/-- Definitional unfolding of `Hyperideal.quotientRel`. -/
lemma quotientRel_def (I : Hyperideal R m n) (r₁ r₂ : R) :
    I.quotientRel r₁ r₂ = ∃ a ∈ I, r₁ ∈ add2 (m := m) r₂ a := by rfl

/-- Characterization of `quotientRel` via coset membership: `I.quotientRel r₁ r₂ ↔ r₁ ∈ I.coset r₂`.
-/
theorem quotientRel_iff_mem_coset {I : Hyperideal R m n} {r₁ r₂ : R} :
    I.quotientRel r₁ r₂ ↔ r₁ ∈ I.coset r₂ := by
  rw [quotientRel_def, mem_coset_iff]

/-- Difference characterization of `quotientRel`: `I.quotientRel r₁ r₂` holds iff `add2 r₁ (-r₂)`
intersects `I`. -/
theorem quotientRel_iff_add2_neg {I : Hyperideal R m n} {r₁ r₂ : R} :
    I.quotientRel r₁ r₂ ↔ ∃ a ∈ I, a ∈ add2 (m := m) r₁ (-r₂) := by
  constructor
  · rintro ⟨a, haI, hr₁⟩
    exact ⟨a, haI, add2_comm (m := m) (-r₂) r₁ ▸ (mem_add2_rev (m := m) hr₁).2⟩
  · rintro ⟨a, haI, ha⟩
    have h := (mem_add2_rev (m := m) ha).1
    rw [CanonicalNAryHypergroup.neg_neg (H := R) (m := m), add2_comm (m := m) a r₂] at h
    exact ⟨a, haI, h⟩

private lemma coset_subset_of_quotientRel {I : Hyperideal R m n} {r₁ r₂ : R}
    (h : I.quotientRel r₁ r₂) : I.coset r₁ ⊆ I.coset r₂ := by
  rintro x hx
  obtain ⟨a, haI, hr₁⟩ := h
  obtain ⟨b, hbI, hx₁⟩ := mem_coset_iff.mp hx
  have hx_assoc : x ∈ ⋃ w ∈ add2 (m := m) r₂ a, add2 (m := m) w b :=
    Set.mem_iUnion₂.mpr ⟨r₁, hr₁, hx₁⟩
  rw [add2_assoc] at hx_assoc
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx_assoc
  exact mem_coset_iff.mpr ⟨c, I.add2_mem haI hbI hc, hxc⟩

private lemma quotientRel_symm {I : Hyperideal R m n} {r₁ r₂ : R}
    (h : I.quotientRel r₁ r₂) : I.quotientRel r₂ r₁ := by
  obtain ⟨a, haI, hr₁⟩ := h
  exact ⟨-a, I.neg_mem haI, (mem_add2_rev (m := m) hr₁).1⟩

/-- Coset equality characterization of `quotientRel`:
`I.quotientRel r₁ r₂ ↔ I.coset r₁ = I.coset r₂`. -/
theorem quotientRel_iff_coset_eq {I : Hyperideal R m n} {r₁ r₂ : R} :
    I.quotientRel r₁ r₂ ↔ I.coset r₁ = I.coset r₂ := by
  constructor
  · intro h
    exact Set.Subset.antisymm (coset_subset_of_quotientRel h)
      (coset_subset_of_quotientRel (quotientRel_symm h))
  · intro heq
    exact quotientRel_iff_mem_coset.mpr (heq ▸ I.self_mem_coset r₁)

/-- `I.quotientRel` is an equivalence relation on `R`. -/
theorem quotientRel_equivalence (I : Hyperideal R m n) : Equivalence I.quotientRel where
  refl r := quotientRel_iff_mem_coset.mpr (I.self_mem_coset r)
  symm h := quotientRel_symm h
  trans h₁₂ h₂₃ :=
    quotientRel_iff_coset_eq.mpr
      ((quotientRel_iff_coset_eq.mp h₁₂).trans (quotientRel_iff_coset_eq.mp h₂₃))

/-- The setoid on `R` induced by `I.quotientRel`. -/
def quotientSetoid (I : Hyperideal R m n) : Setoid R where
  r := I.quotientRel
  iseqv := I.quotientRel_equivalence

/-- Definitional characterization of equivalence in `I.quotientSetoid`. -/
@[simp] theorem quotientSetoid_r (I : Hyperideal R m n) (r₁ r₂ : R) :
    I.quotientSetoid.r r₁ r₂ ↔ I.quotientRel r₁ r₂ := by exact Iff.rfl

end QuotientRel
end Hyperideal

/-! ### Section 2: Quotient Carrier and `CommKrasnerNAryHyperring` Structure -/

/-- The quotient of a commutative unital Krasner `(m, n)`-hyperring `R` by a hyperideal `I`,
defined as the quotient of `R` by `I.quotientSetoid`. -/
@[expose] def QuotientHyperring (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n]
    (I : Hyperideal R m n) : Type _ :=
  Quotient I.quotientSetoid

namespace QuotientHyperring
section Core
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Canonical projection `R → QuotientHyperring R m n I`. -/
def mk (I : Hyperideal R m n) (r : R) : QuotientHyperring R m n I :=
  Quotient.mk I.quotientSetoid r

/-- Surjectivity of `QuotientHyperring.mk I`. -/
theorem mk_surjective (I : Hyperideal R m n) : Function.Surjective (mk I) :=
  Quotient.mk_surjective

/-- Induction principle on `QuotientHyperring R m n I`. -/
theorem ind {I : Hyperideal R m n} {p : QuotientHyperring R m n I → Prop}
    (h : ∀ r : R, p (mk I r)) (q : QuotientHyperring R m n I) : p q :=
  Quotient.ind h q

/-- Binary induction principle on `QuotientHyperring R m n I`. -/
theorem ind₂ {I : Hyperideal R m n}
    {p : QuotientHyperring R m n I → QuotientHyperring R m n I → Prop}
    (h : ∀ r₁ r₂ : R, p (mk I r₁) (mk I r₂)) (q₁ q₂ : QuotientHyperring R m n I) : p q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- Equality of quotient classes holds iff representatives are related by `I.quotientRel`. -/
theorem mk_eq_iff {I : Hyperideal R m n} {r₁ r₂ : R} :
    mk I r₁ = mk I r₂ ↔ I.quotientRel r₁ r₂ :=
  Quotient.eq (r := I.quotientSetoid)

/-- Equality of quotient classes holds iff their cosets coincide. -/
theorem mk_eq_iff_coset_eq {I : Hyperideal R m n} {r₁ r₂ : R} :
    mk I r₁ = mk I r₂ ↔ I.coset r₁ = I.coset r₂ :=
  mk_eq_iff.trans Hyperideal.quotientRel_iff_coset_eq

/-- Zero element of `QuotientHyperring R m n I`. -/
instance instZero (I : Hyperideal R m n) : Zero (QuotientHyperring R m n I) where
  zero := mk I 0

/-- Multiplicative identity of `QuotientHyperring R m n I`. -/
instance instOne (I : Hyperideal R m n) : One (QuotientHyperring R m n I) where
  one := mk I 1

/-- Unary negation on `QuotientHyperring R m n I`. -/
instance instNeg (I : Hyperideal R m n) : Neg (QuotientHyperring R m n I) where
  neg := Quotient.map (sa := I.quotientSetoid) (sb := I.quotientSetoid) (- ·) fun r₁ r₂ h ↦ by
    obtain ⟨a, haI, ha⟩ := Hyperideal.quotientRel_iff_add2_neg.mp
      ((Hyperideal.quotientSetoid_r I r₁ r₂).mp h)
    refine (Hyperideal.quotientSetoid_r I (-r₁) (-r₂)).mpr
      (Hyperideal.quotientRel_iff_add2_neg.mpr ⟨-a, I.neg_mem haI, ?_⟩)
    have hneg1 : ∀ u : R, mul2 (m := m) (n := n) (-1) u = -u := fun u ↦ by
      rw [neg_mul2, one_mul2]
    have hmem : mul2 (m := m) (n := n) (-1) a ∈
        add2 (m := m) (mul2 (m := m) (n := n) (-1) r₁)
          (mul2 (m := m) (n := n) (-1) (-r₂)) := by
      rw [← mul2_add2 (m := m) (n := n) (-1) r₁ (-r₂)]
      exact ⟨a, ha, rfl⟩
    simpa only [hneg1] using hmem

/-- `m`-ary hyperaddition on `QuotientHyperring R m n I`. -/
instance instHasNAryHyperAdd (I : Hyperideal R m n) :
    HasNAryHyperAdd (QuotientHyperring R m n I) m where
  haddN q :=
    {z | ∃ x : Fin m → R, (∀ i, mk I (x i) = q i) ∧ z ∈ mk I '' HasNAryHyperAdd.haddN x}

/-- `n`-ary multiplication on `QuotientHyperring R m n I`. -/
instance instHasNAryMul (I : Hyperideal R m n) :
    HasNAryMul (QuotientHyperring R m n I) n where
  mulN q :=
    (List.ofFn q).foldl
      (Quotient.lift₂ (s₁ := I.quotientSetoid) (s₂ := I.quotientSetoid)
        (fun a b ↦ mk I (mul2 (m := m) (n := n) a b)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
        obtain ⟨a, haI, hx₁⟩ := (Hyperideal.quotientSetoid_r I x₁ x₂).mp hx
        obtain ⟨b, hbI, hy₁⟩ := (Hyperideal.quotientSetoid_r I y₁ y₂).mp hy
        refine mk_eq_iff.mpr (I.quotientRel_equivalence.trans
          (y := mul2 (m := m) (n := n) x₂ y₁) ?_ ?_)
        · refine ⟨mul2 (m := m) (n := n) a y₁, I.mul2_mem_right y₁ haI, ?_⟩
          rw [← add2_mul2 (m := m) (n := n) x₂ a y₁]
          exact ⟨x₁, hx₁, rfl⟩
        · refine ⟨mul2 (m := m) (n := n) x₂ b, I.mul2_mem_left x₂ hbI, ?_⟩
          rw [← mul2_add2 (m := m) (n := n) x₂ y₂ b]
          exact ⟨y₁, hy₁, rfl⟩)
      (mk I 1)

/-- Zero in `QuotientHyperring R m n I` is `mk I 0`. -/
theorem zero_eq_mk (I : Hyperideal R m n) :
    (0 : QuotientHyperring R m n I) = mk I 0 := by rfl

/-- One in `QuotientHyperring R m n I` is `mk I 1`. -/
theorem one_eq_mk (I : Hyperideal R m n) :
    (1 : QuotientHyperring R m n I) = mk I 1 := by rfl

/-- Negation commutes with `QuotientHyperring.mk I`. -/
@[simp] theorem neg_mk (I : Hyperideal R m n) (r : R) :
    -(mk I r) = mk I (-r) := by rfl

/-- Kernel characterization: `mk I r = 0` in `QuotientHyperring R m n I` iff `r ∈ I`. -/
@[simp] theorem mk_eq_zero_iff {I : Hyperideal R m n} {r : R} :
    mk I r = 0 ↔ r ∈ I := by
  rw [zero_eq_mk, mk_eq_iff, Hyperideal.quotientRel_def]
  constructor
  · rintro ⟨a, haI, hr⟩
    rw [zero_add2, Set.mem_singleton_iff] at hr
    exact hr ▸ haI
  · intro hr
    exact ⟨r, hr, by simp⟩

private lemma image_mk_add2_congr {I : Hyperideal R m n} {x₁ x₂ y₁ y₂ : R}
    (hx : I.quotientRel x₁ x₂) (hy : I.quotientRel y₁ y₂) :
    mk I '' add2 (m := m) x₁ y₁ = mk I '' add2 (m := m) x₂ y₂ := by
  have hsub : ∀ {u₁ u₂ v₁ v₂ : R}, I.quotientRel u₁ u₂ → I.quotientRel v₁ v₂ →
      mk I '' add2 (m := m) u₁ v₁ ⊆ mk I '' add2 (m := m) u₂ v₂ := by
    rintro u₁ u₂ v₁ v₂ ⟨a, haI, hu⟩ ⟨b, hbI, hv⟩ _ ⟨z, hz, rfl⟩
    let U₂ : Set (BinarySlice R m n) := {BinarySlice.mk (m := m) (n := n) u₂}
    let A : Set (BinarySlice R m n) := {BinarySlice.mk (m := m) (n := n) a}
    let V₂ : Set (BinarySlice R m n) := {BinarySlice.mk (m := m) (n := n) v₂}
    let B : Set (BinarySlice R m n) := {BinarySlice.mk (m := m) (n := n) b}
    have hz' : BinarySlice.mk (m := m) (n := n) z ∈ haddSet (haddSet U₂ V₂) (haddSet A B) := by
      rw [← AddMartyHypergroup.haddSet_assoc, AddMartyHypergroup.haddSet_assoc U₂ V₂ A,
        AddCanonicalHypergroup.haddSet_comm V₂ A, ← AddMartyHypergroup.haddSet_assoc,
        AddMartyHypergroup.haddSet_assoc]
      exact Hyperop.mem_hopSet_iff.mpr
        ⟨⟨u₁⟩, by simpa [U₂, A, BinarySlice.mem_hadd_iff] using hu,
         ⟨v₁⟩, by simpa [V₂, B, BinarySlice.mem_hadd_iff] using hv,
         BinarySlice.mem_hadd_iff.mpr hz⟩
    obtain ⟨w, hw, c, hc, hzwc⟩ := Hyperop.mem_hopSet_iff.mp hz'
    have hw' : w.val ∈ add2 (m := m) u₂ v₂ := by simpa [U₂, V₂, BinarySlice.mem_hadd_iff] using hw
    have hc' : c.val ∈ add2 (m := m) a b := by simpa [A, B, BinarySlice.mem_hadd_iff] using hc
    have hzc' : z ∈ add2 (m := m) w.val c.val := BinarySlice.mem_hadd_iff.mp hzwc
    exact ⟨w.val, hw', (mk_eq_iff.mpr ⟨c.val, I.add2_mem haI hbI hc', hzc'⟩).symm⟩
  exact Set.Subset.antisymm (hsub hx hy)
    (hsub (I.quotientRel_equivalence.symm hx) (I.quotientRel_equivalence.symm hy))

private lemma image_mk_haddList_congr {I : Hyperideal R m n} :
    ∀ {l₁ l₂ : List (BinarySlice R m n)},
      List.Forall₂ (fun a b ↦ I.quotientRel a.val b.val) l₁ l₂ →
        (fun a : BinarySlice R m n ↦ mk I a.val) '' haddList l₁ =
          (fun a : BinarySlice R m n ↦ mk I a.val) '' haddList l₂
  | [], [], _ => rfl
  | a₁ :: t₁, a₂ :: t₂, h => by
    obtain ⟨ha, ht⟩ := List.forall₂_cons.mp h
    have ih := image_mk_haddList_congr ht
    have hstep : ∀ (u₁ u₂ : BinarySlice R m n) (S₁ S₂ : Set (BinarySlice R m n)),
        I.quotientRel u₁.val u₂.val →
        (fun a : BinarySlice R m n ↦ mk I a.val) '' S₁ =
          (fun a : BinarySlice R m n ↦ mk I a.val) '' S₂ →
        (fun a : BinarySlice R m n ↦ mk I a.val) '' haddLeft u₁ S₁ ⊆
          (fun a : BinarySlice R m n ↦ mk I a.val) '' haddLeft u₂ S₂ := by
      rintro u₁ u₂ S₁ S₂ hu hS _ ⟨z, hz, rfl⟩
      obtain ⟨v₁, hv₁, hzv₁⟩ := mem_haddLeft_iff.mp hz
      have hv₁_im : mk I v₁.val ∈ (fun a : BinarySlice R m n ↦ mk I a.val) '' S₂ :=
        hS ▸ ⟨v₁, hv₁, rfl⟩
      obtain ⟨v₂, hv₂, hv₁₂⟩ := hv₁_im
      have hcongr := image_mk_add2_congr hu (mk_eq_iff.mp hv₁₂.symm)
      have hz_im : mk I z.val ∈ mk I '' add2 (m := m) u₂.val v₂.val :=
        hcongr ▸ ⟨z.val, BinarySlice.mem_hadd_iff.mp hzv₁, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hz_im
      exact ⟨⟨w⟩, mem_haddLeft_iff.mpr ⟨v₂, hv₂, BinarySlice.mem_hadd_iff.mpr hw⟩, hwz⟩
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons]
    exact Set.Subset.antisymm (hstep a₁ a₂ _ _ ha ih)
      (hstep a₂ a₁ _ _ (I.quotientRel_equivalence.symm ha) ih.symm)

private lemma forall₂_ofFn {α β : Type*} {r : α → β → Prop} :
    ∀ {k : ℕ} {f : Fin k → α} {g : Fin k → β},
      (∀ i, r (f i) (g i)) → List.Forall₂ r (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => List.Forall₂.nil
  | _ + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn fun i ↦ h i.succ)

private lemma image_mk_haddN_congr {I : Hyperideal R m n} {x y : Fin m → R}
    (h : ∀ i : Fin m, I.quotientRel (x i) (y i)) :
    mk I '' HasNAryHyperAdd.haddN x = mk I '' HasNAryHyperAdd.haddN y := by
  rw [haddN_eq_haddList (R := R) (m := m) (n := n) x,
    haddN_eq_haddList (R := R) (m := m) (n := n) y, ← Set.image_comp, ← Set.image_comp]
  exact image_mk_haddList_congr (forall₂_ofFn h)

/-- `m`-ary hyperaddition on `QuotientHyperring R m n I` is the image of `haddN`. -/
@[simp] theorem haddN_mk (I : Hyperideal R m n) (x : Fin m → R) :
    HasNAryHyperAdd.haddN (fun i : Fin m ↦ mk I (x i)) = mk I '' HasNAryHyperAdd.haddN x := by
  ext z
  change (∃ y : Fin m → R, (∀ i, mk I (y i) = mk I (x i)) ∧ z ∈ mk I '' HasNAryHyperAdd.haddN y) ↔ _
  constructor
  · rintro ⟨y, hy, hz⟩
    rwa [← image_mk_haddN_congr fun i ↦ mk_eq_iff.mp (hy i)]
  · intro hz
    exact ⟨x, fun _ ↦ rfl, hz⟩

private lemma foldl_mul2_mk (I : Hyperideal R m n)
    (f : QuotientHyperring R m n I → QuotientHyperring R m n I → QuotientHyperring R m n I)
    (hf : ∀ a b : R, f (mk I a) (mk I b) = mk I (mul2 (m := m) (n := n) a b)) :
    ∀ (l : List (BinarySlice R m n)) (acc : BinarySlice R m n),
      (l.map fun u ↦ mk I u.val).foldl f (mk I acc.val) = mk I (acc * l.prod).val
  | [], acc => by simp
  | u :: us, acc => by
    simp only [List.map_cons, List.foldl_cons, List.prod_cons, hf, ← BinarySlice.val_mul,
      foldl_mul2_mk I f hf us (acc * u), mul_assoc]

private lemma list_ofFn_prod_eq_finset_prod {M : Type*} [CommMonoid M] :
    ∀ {k : ℕ} (v : Fin k → M), (List.ofFn v).prod = ∏ i : Fin k, v i
  | 0, _ => by simp
  | k + 1, v => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_ofFn_prod_eq_finset_prod]

/-- `n`-ary multiplication on `QuotientHyperring R m n I` is induced by `mulN`. -/
@[simp] theorem mulN_mk (I : Hyperideal R m n) (x : Fin n → R) :
    HasNAryMul.mulN (fun i : Fin n ↦ mk I (x i)) = mk I (HasNAryMul.mulN x) := by
  rw [mulN_eq_finset_prod (R := R) (m := m) (n := n) x, ← list_ofFn_prod_eq_finset_prod]
  have hmap : List.ofFn (fun i : Fin n ↦ mk I (x i)) =
      (List.ofFn (fun i : Fin n ↦ BinarySlice.mk (m := m) (n := n) (x i))).map
        (fun u ↦ mk I u.val) := by
    rw [List.map_ofFn]; rfl
  change (List.ofFn (fun i : Fin n ↦ mk I (x i))).foldl _ (mk I 1) = _
  rw [hmap]
  simpa using foldl_mul2_mk I _ (fun _ _ ↦ rfl)
    (List.ofFn (fun i : Fin n ↦ BinarySlice.mk (m := m) (n := n) (x i))) 1

/-- Commutative unital Krasner `(m, n)`-hyperring structure on `QuotientHyperring R m n I`. -/
instance instCommKrasnerNAryHyperring (I : Hyperideal R m n) :
    CommKrasnerNAryHyperring (QuotientHyperring R m n I) m n :=
  @CommKrasnerNAryHyperring.mkOfZeroSlot (QuotientHyperring R m n I) m n
    (CanonicalNAryHypergroup.mkOfAxioms (QuotientHyperring R m n I) m
      (CanonicalNAryHypergroup.two_le (H := R) (m := m))
      (NAryHyperop.isTotal_iff.mpr fun q ↦ by
        choose x hx using fun i ↦ mk_surjective I (q i)
        have hq : q = fun i ↦ mk I (x i) := funext fun i ↦ (hx i).symm
        rw [hq, haddN_mk]
        exact (NAryHyperop.isTotal_iff.mp
          (CanonicalNAryHypergroup.haddN_nonempty (H := R) (m := m)) x).image (mk I))
      (NAryHyperop.isAssoc_iff.mpr fun q i j ↦ by
        choose x hx using fun k ↦ mk_surjective I (q k)
        have hq : q = fun k ↦ mk I (x k) := funext fun k ↦ (hx k).symm
        have heval : ∀ a : Fin m,
            NAryHyperop.assocEval (HasNAryHyperAdd.haddN (H := QuotientHyperring R m n I) (m := m))
              q a = mk I '' NAryHyperop.assocEval (HasNAryHyperAdd.haddN (H := R) (m := m)) x a :=
          fun a ↦ by
            have hinner : NAryTuple.innerSlice q a = fun k ↦ mk I (NAryTuple.innerSlice x a k) := by
              funext k; simp [hq]
            have houter : ∀ w : R,
                NAryTuple.outerTuple q a (mk I w) = fun k ↦ mk I (NAryTuple.outerTuple x a w k) :=
              fun w ↦ by rw [hq]; exact (NAryTuple.map_outerTuple (mk I) x a w).symm
            ext z
            simp only [NAryHyperop.mem_assocEval_iff, Set.mem_image]
            constructor
            · rintro ⟨y, hy, hzy⟩
              rw [hinner, haddN_mk] at hy
              obtain ⟨w, hw, rfl⟩ := hy
              rw [houter w, haddN_mk] at hzy
              obtain ⟨u, hu, rfl⟩ := hzy
              exact ⟨u, ⟨w, hw, hu⟩, rfl⟩
            · rintro ⟨u, ⟨w, hw, hu⟩, rfl⟩
              refine ⟨mk I w, ?_, ?_⟩
              · rw [hinner, haddN_mk]; exact ⟨w, hw, rfl⟩
              · rw [houter w, haddN_mk]; exact ⟨u, hu, rfl⟩
        rw [heval i, heval j,
          NAryHyperop.isAssoc_iff.mp (CanonicalNAryHypergroup.haddN_assoc (H := R) (m := m)) x i j])
      (NAryHyperop.isComm_iff.mpr fun σ q ↦ by
        choose x hx using fun i ↦ mk_surjective I (q i)
        have hq : q = fun i ↦ mk I (x i) := funext fun i ↦ (hx i).symm
        rw [hq]
        change HasNAryHyperAdd.haddN (fun i ↦ mk I ((x ∘ σ) i)) = _
        rw [haddN_mk, haddN_mk,
          NAryHyperop.isComm_iff.mp (CanonicalNAryHypergroup.haddN_comm (H := R) (m := m)) σ x])
      (fun q ↦ by
        induction q using ind with
        | h r =>
          have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
          have hsingle : NAryTuple.single hm (mk I r) (0 : QuotientHyperring R m n I) =
              fun i ↦ mk I (NAryTuple.single hm r 0 i) := by
            rw [zero_eq_mk]; exact (NAryTuple.map_single (mk I) hm r 0).symm
          rw [hsingle, haddN_mk, CanonicalNAryHypergroup.haddN_zero, Set.image_singleton])
      (fun q ↦ by
        induction q using ind with
        | h r =>
          have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
          have hpair : NAryTuple.pair hm (mk I r) (-(mk I r)) (0 : QuotientHyperring R m n I) =
              fun i ↦ mk I (NAryTuple.pair hm r (-r) 0 i) := by
            rw [neg_mk, zero_eq_mk]; exact (NAryTuple.map_pair (mk I) hm r (-r) 0).symm
          rw [hpair, haddN_mk, zero_eq_mk]
          exact ⟨0, CanonicalNAryHypergroup.zero_mem_haddN_neg r, rfl⟩)
      (fun {q₁ q₂} h ↦ by
        induction q₁, q₂ using ind₂ with
        | h r₁ r₂ =>
          have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
          have hpair : NAryTuple.pair hm (mk I r₁) (mk I r₂) (0 : QuotientHyperring R m n I) =
              fun i ↦ mk I (NAryTuple.pair hm r₁ r₂ 0 i) := by
            rw [zero_eq_mk]; exact (NAryTuple.map_pair (mk I) hm r₁ r₂ 0).symm
          rw [hpair, haddN_mk] at h
          obtain ⟨a, ha, ha0⟩ := h
          have haI : a ∈ I := mk_eq_zero_iff.mp ha0
          have hr₂ : r₂ ∈ add2 (m := m) (-r₁) a :=
            (mem_add2_rev (m := m) (add2_def (m := m) r₁ r₂ ▸ ha)).2
          rw [neg_mk]
          exact mk_eq_iff.mpr ⟨a, haI, hr₂⟩)
      (fun {z q} i hz ↦ by
        choose x hx using fun j ↦ mk_surjective I (q j)
        have hq : q = fun j ↦ mk I (x j) := funext fun j ↦ (hx j).symm
        rw [hq, haddN_mk] at hz
        obtain ⟨w, hw, hwz⟩ := hz
        have hupd : Function.update (fun j ↦ -(q j)) i z =
            fun j ↦ mk I (Function.update (fun j ↦ -(x j)) i w j) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hwz]
          · simp [hj, hq]
        rw [hupd, haddN_mk, hq]
        exact ⟨x i, CanonicalNAryHypergroup.reversible (H := R) (m := m) i hw, rfl⟩))
    (instHasNAryMul I) (instOne I)
    (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n))
    (NAryOp.isAssoc_iff.mpr fun q i j ↦ by
      choose x hx using fun k ↦ mk_surjective I (q k)
      have hq : q = fun k ↦ mk I (x k) := funext fun k ↦ (hx k).symm
      have heval : ∀ a : Fin n,
          HasNAryMul.mulN
              (NAryTuple.outerTuple q a (HasNAryMul.mulN (NAryTuple.innerSlice q a))) =
            mk I (HasNAryMul.mulN
              (NAryTuple.outerTuple x a (HasNAryMul.mulN (NAryTuple.innerSlice x a)))) := by
        intro a
        have hinner : NAryTuple.innerSlice q a = fun k ↦ mk I (NAryTuple.innerSlice x a k) := by
          funext k; simp [hq]
        rw [hinner, mulN_mk]
        have houter :
            NAryTuple.outerTuple q a (mk I (HasNAryMul.mulN (NAryTuple.innerSlice x a))) =
              fun k ↦ mk I (NAryTuple.outerTuple x a
                (HasNAryMul.mulN (NAryTuple.innerSlice x a)) k) := by
          rw [hq]; exact (NAryTuple.map_outerTuple (mk I) x a _).symm
        rw [houter, mulN_mk]
      rw [heval i, heval j,
        NAryOp.isAssoc_iff.mp (KrasnerNAryHyperring.mulN_assoc (R := R) (m := m) (n := n)) x i j])
    (NAryOp.isComm_iff.mpr fun σ q ↦ by
      choose x hx using fun i ↦ mk_surjective I (q i)
      have hq : q = fun i ↦ mk I (x i) := funext fun i ↦ (hx i).symm
      rw [hq]
      change HasNAryMul.mulN (fun i ↦ mk I ((x ∘ σ) i)) = _
      rw [mulN_mk, mulN_mk, CommKrasnerNAryHyperring.mulN_comp_perm])
    (fun a q ↦ by
      have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
      let i0 : Fin n := ⟨0, by omega⟩
      choose a' ha' using fun k ↦ mk_surjective I (a k)
      choose x hx using fun j ↦ mk_surjective I (q j)
      have ha : a = fun k ↦ mk I (a' k) := funext fun k ↦ (ha' k).symm
      have hq : q = fun j ↦ mk I (x j) := funext fun j ↦ (hx j).symm
      have hupd : ∀ y : R,
          Function.update a i0 (mk I y) = fun k ↦ mk I (Function.update a' i0 y k) := fun y ↦ by
        funext k; by_cases hk : k = i0 <;> simp [hk, ha]
      have hmul_upd : ∀ y : R,
          HasNAryMul.mulN (Function.update a i0 (mk I y)) =
            mk I (HasNAryMul.mulN (Function.update a' i0 y)) := fun y ↦ by
        rw [hupd y, mulN_mk]
      rw [hq, haddN_mk, ← Set.image_comp]
      have hcomp :
          ((fun y ↦ HasNAryMul.mulN (Function.update a i0 y)) ∘ mk I) =
            mk I ∘ fun y ↦ HasNAryMul.mulN (Function.update a' i0 y) := funext hmul_upd
      rw [hcomp, Set.image_comp,
        NAryHyperop.isDistributive_iff.mp
          (KrasnerNAryHyperring.mulN_haddN (R := R) (m := m) (n := n)) i0 a' x,
        ← haddN_mk]
      congr 1; funext j; exact (hmul_upd (x j)).symm)
    (fun a ↦ by
      have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
      let i0 : Fin n := ⟨0, by omega⟩
      choose a' ha' using fun k ↦ mk_surjective I (a k)
      have ha : a = fun k ↦ mk I (a' k) := funext fun k ↦ (ha' k).symm
      have hupd : Function.update a i0 (0 : QuotientHyperring R m n I) =
          fun k ↦ mk I (Function.update a' i0 0 k) := by
        funext k; by_cases hk : k = i0 <;> simp [hk, ha, zero_eq_mk]
      rw [hupd, mulN_mk,
        NAryOp.isZero_iff.mp (KrasnerNAryHyperring.mulN_zero (R := R) (m := m) (n := n)) i0 a',
        zero_eq_mk])
    (fun q ↦ by
      induction q using ind with
      | h r =>
        have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
        let i0 : Fin n := ⟨0, by omega⟩
        have hupd : Function.update (fun _ : Fin n ↦ (1 : QuotientHyperring R m n I)) i0 (mk I r) =
            fun k ↦ mk I (Function.update (fun _ : Fin n ↦ (1 : R)) i0 r k) := by
          funext k; by_cases hk : k = i0 <;> simp [hk, one_eq_mk]
        rw [hupd, mulN_mk,
          NAryOp.isScalarId_iff.mp (KrasnerNAryHyperring.mulN_one (R := R) (m := m) (n := n)) i0 r])

/-- Binary slice hyperaddition on `QuotientHyperring R m n I` is the image of `add2`. -/
@[simp] theorem add2_mk (I : Hyperideal R m n) (r₁ r₂ : R) :
    add2 (m := m) (mk I r₁) (mk I r₂) = mk I '' add2 (m := m) r₁ r₂ := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  rw [add2_def, add2_def]
  have hpair : NAryTuple.pair hm (mk I r₁) (mk I r₂) (0 : QuotientHyperring R m n I) =
      fun i ↦ mk I (NAryTuple.pair hm r₁ r₂ 0 i) := by
    rw [zero_eq_mk]; exact (NAryTuple.map_pair (mk I) hm r₁ r₂ 0).symm
  rw [hpair, haddN_mk]

/-- Binary slice multiplication on `QuotientHyperring R m n I` is induced by `mul2`. -/
@[simp] theorem mul2_mk (I : Hyperideal R m n) (r₁ r₂ : R) :
    mul2 (m := m) (n := n) (mk I r₁) (mk I r₂) = mk I (mul2 (m := m) (n := n) r₁ r₂) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [mul2_def, mul2_def]
  have hpair : NAryTuple.pair hn (mk I r₁) (mk I r₂) (1 : QuotientHyperring R m n I) =
      fun i ↦ mk I (NAryTuple.pair hn r₁ r₂ 1 i) := by
    rw [one_eq_mk]; exact (NAryTuple.map_pair (mk I) hn r₁ r₂ 1).symm
  rw [hpair, mulN_mk]

/-- `QuotientHyperring R m n I` is nontrivial if and only if `I ≠ ⊤`. -/
theorem nontrivial_iff {I : Hyperideal R m n} :
    Nontrivial (QuotientHyperring R m n I) ↔ I ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem]
  constructor
  · intro hnt h1I
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne (QuotientHyperring R m n I)
    induction q₁, q₂ using ind₂ with
    | h r₁ r₂ =>
      apply hne
      have h10 : mk I (1 : R) = 0 := mk_eq_zero_iff.mpr h1I
      have hzero : ∀ r : R, mk I r = 0 := fun r ↦ by
        rw [← mul2_one (m := m) (n := n) r, ← mul2_mk, h10, mul2_zero]
      rw [hzero r₁, hzero r₂]
  · intro h1I
    exact ⟨⟨1, 0, fun h ↦ h1I (mk_eq_zero_iff.mp (one_eq_mk I ▸ h))⟩⟩

/-! ### Section 3: Canonical Homomorphism, Universal Lifting, Primality, and Correspondence -/

/-- Canonical surjective quotient homomorphism `R → QuotientHyperring R m n I`. -/
def mkHom (I : Hyperideal R m n) : NAryHyperringHom R (QuotientHyperring R m n I) m n where
  toFun := mk I
  map_haddN' x := (haddN_mk I x).symm
  map_mulN' x := (mulN_mk I x).symm

/-- Evaluation of `mkHom I` on an element `r : R`. -/
@[simp] lemma mkHom_apply (I : Hyperideal R m n) (r : R) : mkHom I r = mk I r := by rfl

/-- `mkHom I` maps `0` to `0`. -/
lemma mkHom_zero (I : Hyperideal R m n) : mkHom I 0 = 0 := by rfl

/-- `mkHom I` maps `1` to `1`. -/
lemma mkHom_one (I : Hyperideal R m n) : mkHom I 1 = 1 := by rfl

/-- Surjectivity of `mkHom I`. -/
theorem mkHom_surjective (I : Hyperideal R m n) : Function.Surjective (mkHom I) :=
  mk_surjective I

private lemma liftHom_respects {R' : Type*} [CommKrasnerNAryHyperring R' m n]
    (I : Hyperideal R m n) (k : NAryHyperringHom R R' m n) (hk0 : k 0 = 0)
    (hI : ∀ a ∈ I, k a = 0) {r₁ r₂ : R} (h : I.quotientRel r₁ r₂) : k r₁ = k r₂ := by
  obtain ⟨a, haI, hr₁⟩ := h
  have hmem : k r₁ ∈ add2 (m := m) (k r₂) (k a) := by
    rw [← k.map_add2_of_map_zero hk0 r₂ a]
    exact ⟨r₁, hr₁, rfl⟩
  rw [hI a haI, add2_zero, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Universal lifting of a homomorphism `k : R → R'` satisfying `k 0 = 0` and vanishing on `I` to
a homomorphism `QuotientHyperring R m n I → R'`. -/
def liftHom {R' : Type*} [CommKrasnerNAryHyperring R' m n] (I : Hyperideal R m n)
    (k : NAryHyperringHom R R' m n) (hk0 : k 0 = 0) (hI : ∀ a ∈ I, k a = 0) :
    NAryHyperringHom (QuotientHyperring R m n I) R' m n where
  toFun := (Quotient.lift (s := I.quotientSetoid) k fun _ _ h ↦
    liftHom_respects I k hk0 hI ((Hyperideal.quotientSetoid_r I _ _).mp h) :
      QuotientHyperring R m n I → R')
  map_haddN' q := by
    let f : QuotientHyperring R m n I → R' :=
      Quotient.lift (s := I.quotientSetoid) k fun _ _ h ↦
        liftHom_respects I k hk0 hI ((Hyperideal.quotientSetoid_r I _ _).mp h)
    choose r hr using fun i ↦ mk_surjective I (q i)
    have hq : q = fun i ↦ mk I (r i) := funext fun i ↦ (hr i).symm
    change f '' HasNAryHyperAdd.haddN q = HasNAryHyperAdd.haddN (f ∘ q)
    rw [hq, haddN_mk I r, ← Set.image_comp]
    have hcomp : f ∘ mk I = k := funext fun _ ↦ rfl
    rw [hcomp, k.map_haddN]
    rfl
  map_mulN' q := by
    let f : QuotientHyperring R m n I → R' :=
      Quotient.lift (s := I.quotientSetoid) k fun _ _ h ↦
        liftHom_respects I k hk0 hI ((Hyperideal.quotientSetoid_r I _ _).mp h)
    choose r hr using fun i ↦ mk_surjective I (q i)
    have hq : q = fun i ↦ mk I (r i) := funext fun i ↦ (hr i).symm
    change f (HasNAryMul.mulN q) = HasNAryMul.mulN (f ∘ q)
    rw [hq, mulN_mk I r]
    change k (HasNAryMul.mulN r) = _
    rw [k.map_mulN]
    rfl

/-- Evaluation of `liftHom` on a quotient class `mk I r`. -/
@[simp] theorem liftHom_mk {R' : Type*} [CommKrasnerNAryHyperring R' m n] (I : Hyperideal R m n)
    (k : NAryHyperringHom R R' m n) (hk0 : k 0 = 0) (hI : ∀ a ∈ I, k a = 0) (r : R) :
    liftHom I k hk0 hI (mk I r) = k r := by rfl

/-- Factorization law: `(liftHom I k hk0 hI).comp (mkHom I) = k`. -/
theorem liftHom_comp_mkHom {R' : Type*} [CommKrasnerNAryHyperring R' m n] (I : Hyperideal R m n)
    (k : NAryHyperringHom R R' m n) (hk0 : k 0 = 0) (hI : ∀ a ∈ I, k a = 0) :
    (liftHom I k hk0 hI).comp (mkHom I) = k :=
  NAryHyperringHom.ext fun _ ↦ by simp

end Core
end QuotientHyperring

namespace Hyperideal
section QuotientTheory
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- A hyperideal `I` of a commutative unital Krasner `(m, n)`-hyperring `R` is prime if and only if
`I ≠ ⊤` and the quotient `QuotientHyperring R m n I` is an `n`-ary hyperintegral domain. -/
theorem isPrime_iff_quotient_domain (I : Hyperideal R m n) :
    I.IsPrime ↔ I ≠ ⊤ ∧ IsHyperIntegralDomain (QuotientHyperring R m n I) m n := by
  rw [isPrime_iff_mul2, isHyperIntegralDomain_iff_mul2]
  constructor
  · rintro ⟨hI, hprime⟩
    refine ⟨hI, fun q₁ q₂ hmul ↦ ?_⟩
    induction q₁, q₂ using QuotientHyperring.ind₂ with
    | h r₁ r₂ =>
      rw [QuotientHyperring.mul2_mk, QuotientHyperring.mk_eq_zero_iff] at hmul
      exact (hprime r₁ r₂ hmul).imp QuotientHyperring.mk_eq_zero_iff.mpr
        QuotientHyperring.mk_eq_zero_iff.mpr
  · rintro ⟨hI, hdom⟩
    refine ⟨hI, fun a b hab ↦ ?_⟩
    have hq : mul2 (m := m) (n := n) (QuotientHyperring.mk I a) (QuotientHyperring.mk I b) = 0 := by
      rw [QuotientHyperring.mul2_mk, QuotientHyperring.mk_eq_zero_iff]; exact hab
    exact (hdom _ _ hq).imp QuotientHyperring.mk_eq_zero_iff.mp QuotientHyperring.mk_eq_zero_iff.mp

/-- Pushforward of a hyperideal `P ≥ I` to `QuotientHyperring R m n I`, consisting of all classes
`mk I r` with `r ∈ P`. -/
def mapQuotient (P : Hyperideal R m n) {I : Hyperideal R m n} (hIP : I ≤ P) :
    Hyperideal (QuotientHyperring R m n I) m n where
  carrier := QuotientHyperring.mk I '' (P : Set R)
  zero_mem' := ⟨0, P.zero_mem, rfl⟩
  haddN_mem' q hq := by
    choose r hrP hrq using hq
    have hq_eq : q = fun i ↦ QuotientHyperring.mk I (r i) := funext fun i ↦ (hrq i).symm
    rw [hq_eq, QuotientHyperring.haddN_mk]
    exact Set.image_mono (P.haddN_mem hrP)
  neg_mem' := by
    rintro _ ⟨r, hrP, rfl⟩
    exact ⟨-r, P.neg_mem hrP, rfl⟩
  mulN_mem' i q hqi := by
    choose r hr using fun j ↦ QuotientHyperring.mk_surjective I (q j)
    obtain ⟨p, hpP, hpq⟩ := hqi
    have hrel : I.quotientRel (r i) p := QuotientHyperring.mk_eq_iff.mp ((hr i).trans hpq.symm)
    obtain ⟨a, haI, hri⟩ := hrel
    have hriP : r i ∈ P := P.add2_mem hpP (hIP haI) hri
    have hq_eq : q = fun j ↦ QuotientHyperring.mk I (r j) := funext fun j ↦ (hr j).symm
    rw [hq_eq, QuotientHyperring.mulN_mk]
    exact ⟨HasNAryMul.mulN r, P.mulN_mem i r hriP, rfl⟩

/-- Membership of a quotient class `mk I r` in `P.mapQuotient hIP` holds iff `r ∈ P`. -/
@[simp] theorem mem_mapQuotient_mk {I : Hyperideal R m n} (P : Hyperideal R m n) (hIP : I ≤ P)
    {r : R} : QuotientHyperring.mk I r ∈ P.mapQuotient hIP ↔ r ∈ P := by
  constructor
  · rintro ⟨p, hpP, hpr⟩
    obtain ⟨a, haI, hra⟩ := QuotientHyperring.mk_eq_iff.mp hpr.symm
    exact P.add2_mem hpP (hIP haI) hra
  · intro hrP
    exact ⟨r, hrP, rfl⟩

/-- Pushing a prime hyperideal `P ≥ I` forward to `QuotientHyperring R m n I` preserves primality.
-/
theorem IsPrime.mapQuotient {I P : Hyperideal R m n} (hIP : I ≤ P) (hP : P.IsPrime) :
    (P.mapQuotient hIP).IsPrime := by
  obtain ⟨hPne, hPmul⟩ := isPrime_iff_mul2.mp hP
  rw [isPrime_iff_mul2]
  refine ⟨ne_top_iff_one_not_mem.mpr fun h1 ↦
      ne_top_iff_one_not_mem.mp hPne ((mem_mapQuotient_mk P hIP).mp h1),
    fun q₁ q₂ hmul ↦ ?_⟩
  induction q₁, q₂ using QuotientHyperring.ind₂ with
  | h r₁ r₂ =>
    rw [QuotientHyperring.mul2_mk, mem_mapQuotient_mk] at hmul
    exact (hPmul r₁ r₂ hmul).imp (mem_mapQuotient_mk P hIP).mpr (mem_mapQuotient_mk P hIP).mpr

end QuotientTheory
end Hyperideal

end NAryHyperstructure

end
