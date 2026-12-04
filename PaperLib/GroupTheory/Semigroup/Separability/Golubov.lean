module

public import PaperLib.GroupTheory.Semigroup.Separability.Basic
public import Mathlib.Algebra.Free

import PaperLib.GroupTheory.Semigroup.ReesQuotient
import Mathlib.Data.Set.Finite.List

/-!
# Golubov's Theorem, Direct Products, and Free Semigroup Complete Separability

This module develops the two-sided sandwich action (`Semigroup.sandwich`), Golubov syntactic
context sets (`Semigroup.golubovContext`), and the associated syntactic congruence
(`Semigroup.golubovCon`), and applies them to establish:

1. Golubov's finiteness characterization of complete separability
   (`Semigroup.isCompletelySeparable_iff_finite_range_golubovContext`).
2. Complete separability of direct products (`Semigroup.IsCompletelySeparable.prod`,
   `Semigroup.IsCompletelySeparable.of_prod_left`,
   `Semigroup.IsCompletelySeparable.of_prod_right`, `Semigroup.isCompletelySeparable_prod_iff`,
   `Semigroup.isCompletelySeparable_prod_iff_isEmpty_or`), together with the equivalence
   `Semigroup.isCSPreserving_iff_isCompletelySeparable`.
3. A general finite-factor criterion for complete separability via Rees quotients
   (`Semigroup.isCompletelySeparable_of_finite_factors`), yielding complete separability of
   `Multiplicative ℕ+` (`Semigroup.isCompletelySeparable_multiplicative_pnat`) and of every free
   semigroup `FreeSemigroup α` (`Semigroup.isCompletelySeparable_freeSemigroup`), together with the
   length homomorphism `Semigroup.freeSemigroupLengthHom` and `[Nontrivial]` witnesses.

## Main declarations

- `Semigroup.sandwich`, `Semigroup.coe_sandwich`: two-sided `WithOne S` action on `S`.
- `Semigroup.golubovContext`, `Semigroup.golubovCon`: Golubov syntactic contexts $[a : b]$ and the
  syntactic congruence separating $a$ from $\{a\}^c$.
- `Semigroup.isCompletelySeparable_iff_finite_range_golubovContext`: Golubov's theorem (1970).
- `Semigroup.IsCompletelySeparable.prod`, `Semigroup.IsCompletelySeparable.of_prod_left`,
  `Semigroup.IsCompletelySeparable.of_prod_right`, `Semigroup.isCompletelySeparable_prod_iff`,
  `Semigroup.isCompletelySeparable_prod_iff_isEmpty_or`,
  `Semigroup.isCSPreserving_iff_isCompletelySeparable`: direct products and CS-preservation.
- `Semigroup.isCompletelySeparable_of_finite_factors`,
  `Semigroup.isCompletelySeparable_multiplicative_pnat`,
  `Semigroup.isCompletelySeparable_freeSemigroup`, `Semigroup.freeSemigroupLengthHom`,
  `Semigroup.freeSemigroupLengthHom_surjective`: finite-factor criterion and canonical examples.
- `Semigroup.exists_nontrivial_infinite_isCompletelySeparable`,
  `Semigroup.exists_nontrivial_not_isCompletelySeparable`: `[Nontrivial]` positive and negative
  witnesses.
-/

@[expose] public section

namespace Semigroup

universe u v

/-! ### 1. Two-Sided Sandwich Action and Golubov Syntactic Contexts -/

section GolubovContexts

variable {S : Type u} [Semigroup S]

/-- Two-sided multiplication action `u * b * v` of `u, v ∈ WithOne S` on an element `b ∈ S`. -/
def sandwich (u : WithOne S) (b : S) (v : WithOne S) : S :=
  WithOne.recOneCoe (WithOne.recOneCoe b (fun s₂ ↦ b * s₂) v)
    (fun s₁ ↦ WithOne.recOneCoe (s₁ * b) (fun s₂ ↦ s₁ * b * s₂) v) u

lemma sandwich_def (u : WithOne S) (b : S) (v : WithOne S) :
    sandwich u b v =
      WithOne.recOneCoe (WithOne.recOneCoe b (fun s₂ ↦ b * s₂) v)
        (fun s₁ ↦ WithOne.recOneCoe (s₁ * b) (fun s₂ ↦ s₁ * b * s₂) v) u := rfl

@[simp, grind =] theorem sandwich_one_one (b : S) : sandwich 1 b 1 = b := rfl

@[simp, grind =] theorem sandwich_coe_one (s₁ b : S) : sandwich (s₁ : WithOne S) b 1 = s₁ * b := rfl

@[simp, grind =] theorem sandwich_one_coe (b s₂ : S) : sandwich 1 b (s₂ : WithOne S) = b * s₂ := rfl

@[simp, grind =] theorem sandwich_coe_coe (s₁ b s₂ : S) :
    sandwich (s₁ : WithOne S) b (s₂ : WithOne S) = s₁ * b * s₂ := rfl

@[simp, grind =] theorem coe_sandwich (u : WithOne S) (b : S) (v : WithOne S) :
    ((sandwich u b v : S) : WithOne S) = u * (b : WithOne S) * v := by
  induction u using WithOne.cases_on <;> induction v using WithOne.cases_on <;>
    simp only [sandwich_one_one, sandwich_coe_one, sandwich_one_coe, sandwich_coe_coe,
      one_mul, mul_one, WithOne.coe_mul]

/-- Left associativity of `Semigroup.sandwich`: `u (x * b) v = (u x) b v`. -/
theorem sandwich_mul_left (u : WithOne S) (x b : S) (v : WithOne S) :
    sandwich u (x * b) v = sandwich (u * (x : WithOne S)) b v :=
  WithOne.coe_inj.mp (by rw [coe_sandwich, coe_sandwich, WithOne.coe_mul, ← mul_assoc u])

/-- Right associativity of `Semigroup.sandwich`: `u (b * y) v = u b (y v)`. -/
theorem sandwich_mul_right (u : WithOne S) (b y : S) (v : WithOne S) :
    sandwich u (b * y) v = sandwich u b ((y : WithOne S) * v) :=
  WithOne.coe_inj.mp (by rw [coe_sandwich, coe_sandwich, WithOne.coe_mul, ← mul_assoc u, mul_assoc])

/-- Golubov's two-sided syntactic context $[a : b] = \{(u, v) \in S^1 \times S^1 \mid u b v = a\}$.
-/
def golubovContext (a b : S) : Set (WithOne S × WithOne S) :=
  {p | sandwich p.1 b p.2 = a}

lemma golubovContext_def (a b : S) :
    golubovContext a b = {p | sandwich p.1 b p.2 = a} := rfl

@[simp, grind =] theorem mem_golubovContext_iff {a b : S} {p : WithOne S × WithOne S} :
    p ∈ golubovContext a b ↔ sandwich p.1 b p.2 = a := Iff.rfl

/-- Characterization of `Semigroup.golubovContext` by multiplication in `WithOne S`. -/
theorem mem_golubovContext_iff_mul_eq {a b : S} {p : WithOne S × WithOne S} :
    p ∈ golubovContext a b ↔ p.1 * (b : WithOne S) * p.2 = (a : WithOne S) := by
  rw [mem_golubovContext_iff, ← WithOne.coe_inj, coe_sandwich]

/-- Explicit set-builder formula for `Semigroup.golubovContext` in `WithOne S`. -/
theorem golubovContext_eq_setOf_mul_eq (a b : S) :
    golubovContext a b =
      {p : WithOne S × WithOne S | p.1 * (b : WithOne S) * p.2 = (a : WithOne S)} :=
  Set.ext fun _ ↦ mem_golubovContext_iff_mul_eq

/-- For every `a : S`, the trivial context `(1, 1)` lies in `golubovContext a a`. -/
theorem one_one_mem_golubovContext_self (a : S) : (1, 1) ∈ golubovContext a a := rfl

/-- The trivial context `(1, 1)` belongs to `golubovContext a b` if and only if `b = a`. -/
theorem one_one_mem_golubovContext_iff {a b : S} :
    (1, 1) ∈ golubovContext a b ↔ b = a := Iff.rfl

/-- Syntactic congruence `b ~ c ↔ [a : b] = [a : c]` associated to `a : S`. -/
def golubovCon (a : S) : Con S where
  r b c := golubovContext a b = golubovContext a c
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' := fun {w x y z} hwx hyz ↦ by
    ext ⟨u, v⟩
    simp only [mem_golubovContext_iff]
    calc
      sandwich u (w * y) v = a ↔ sandwich u w ((y : WithOne S) * v) = a := by
        rw [sandwich_mul_right]
      _ ↔ sandwich u x ((y : WithOne S) * v) = a := by
        simpa only [mem_golubovContext_iff] using Set.ext_iff.mp hwx (u, (y : WithOne S) * v)
      _ ↔ sandwich (u * (x : WithOne S)) y v = a := by
        rw [← sandwich_mul_right, sandwich_mul_left]
      _ ↔ sandwich (u * (x : WithOne S)) z v = a := by
        simpa only [mem_golubovContext_iff] using Set.ext_iff.mp hyz (u * (x : WithOne S), v)
      _ ↔ sandwich u (x * z) v = a := by
        rw [← sandwich_mul_left]

lemma golubovCon_def (a b c : S) :
    golubovCon a b c = (golubovContext a b = golubovContext a c) := rfl

@[simp, grind =] theorem golubovCon_iff {a b c : S} :
    golubovCon a b c ↔ golubovContext a b = golubovContext a c := Iff.rfl

/-- The syntactic congruence `Semigroup.golubovCon a` separates `a` from `{a}ᶜ`. -/
theorem separatesHom_golubovCon_mkMulHom (a : S) :
    SeparatesHom (golubovCon a).mkMulHom a {a}ᶜ :=
  separatesHom_iff.mpr fun y hy hEq ↦ by
    have hctx : golubovContext a a = golubovContext a y :=
      golubovCon_iff.mp ((Con.eq (golubovCon a)).mp hEq)
    have hya : y = a := one_one_mem_golubovContext_iff.mp (hctx ▸ one_one_mem_golubovContext_self a)
    exact hy (Set.mem_singleton_iff.mpr hya)

/-- The quotient of `Semigroup.golubovCon a` is finite if and only if the range of
`Semigroup.golubovContext a` is finite. -/
theorem finite_golubovCon_quotient_iff (a : S) :
    Finite (golubovCon a).Quotient ↔ (Set.range (golubovContext a)).Finite := by
  let f : (golubovCon a).Quotient → Set.range (golubovContext a) :=
    fun q ↦ Con.liftOn q (fun b ↦ ⟨golubovContext a b, ⟨b, rfl⟩⟩) fun _ _ h ↦ Subtype.ext h
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, ?_⟩
    · refine Quotient.inductionOn₂ q₁ q₂ (fun b c hbc ↦ ?_) hq
      exact (Con.eq (golubovCon a)).mpr (congrArg Subtype.val hbc)
    · rintro ⟨_, b, rfl⟩
      exact ⟨(golubovCon a).mkMulHom b, rfl⟩
  rw [← Set.finite_coe_iff]
  exact ⟨fun _ ↦ Finite.of_surjective f hf_bij.2, fun _ ↦ Finite.of_injective f hf_bij.1⟩

/-- If a congruence `c` separates `a` from `{a}ᶜ`, then `c ≤ golubovCon a`. -/
theorem le_golubovCon_of_separatesHom_mkMulHom {a : S} {c : Con S}
    (hc : SeparatesHom c.mkMulHom a {a}ᶜ) : c ≤ golubovCon a := by
  intro b d hbd
  have hctx : ∀ {x y : S}, c x y → golubovContext a x ⊆ golubovContext a y := by
    intro x y hxy ⟨u, v⟩ huxv
    have h_eq : c (sandwich u x v) (sandwich u y v) := by
      induction u using WithOne.cases_on <;> induction v using WithOne.cases_on
      · simpa only [sandwich_one_one] using hxy
      · simpa only [sandwich_one_coe] using c.mul hxy (c.refl _)
      · simpa only [sandwich_coe_one] using c.mul (c.refl _) hxy
      · simpa only [sandwich_coe_coe] using c.mul (c.mul (c.refl _) hxy) (c.refl _)
    rw [mem_golubovContext_iff] at huxv ⊢
    rw [huxv] at h_eq
    by_contra hne
    exact separatesHom_iff.mp hc (sandwich u y v) hne ((Con.eq c).mpr h_eq)
  exact Set.Subset.antisymm (hctx hbd) (hctx (c.symm hbd))

end GolubovContexts

/-! ### 2. Golubov's Theorem -/

section GolubovTheorem

variable {S : Type u} [Semigroup S]

/-- Golubov's theorem (1970): a semigroup `S` is completely separable if and only if for every
`a : S`, the family `Set.range (golubovContext a)` of Golubov contexts is finite. -/
theorem isCompletelySeparable_iff_finite_range_golubovContext :
    IsCompletelySeparable S ↔ ∀ a : S, (Set.range (golubovContext a)).Finite := by
  rw [isCompletelySeparable_iff_compl]
  refine forall_congr' fun a ↦ ?_
  rw [isSeparableFrom_iff_exists_con]
  refine ⟨fun ⟨c, hcFin, hcSep⟩ ↦ ?_, fun hFin ↦ ?_⟩
  · have hle : c ≤ golubovCon a :=
      le_golubovCon_of_separatesHom_mkMulHom (separatesHom_iff.mpr hcSep)
    let qMap : c.Quotient → (golubovCon a).Quotient :=
      fun q ↦ Con.liftOn q (golubovCon a).mkMulHom fun _ _ h ↦ (Con.eq (golubovCon a)).mpr (hle h)
    have hsurj : Function.Surjective qMap := fun q ↦
      Quotient.inductionOn q fun b ↦ ⟨c.mkMulHom b, rfl⟩
    have : Finite c.Quotient := hcFin
    exact (finite_golubovCon_quotient_iff a).mp (Finite.of_surjective qMap hsurj)
  · exact ⟨golubovCon a, (finite_golubovCon_quotient_iff a).mpr hFin,
      separatesHom_iff.mp (separatesHom_golubovCon_mkMulHom a)⟩

end GolubovTheorem

/-! ### 3. Complete Separability of Direct Products -/

section DirectProducts

variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

/-- Direct product of two completely separable semigroups is completely separable
(Golubov 1972; O'Reilly--Quick--Ruškuc). -/
theorem IsCompletelySeparable.prod (hS : IsCompletelySeparable S) (hT : IsCompletelySeparable T) :
    IsCompletelySeparable (S × T) := by
  rw [isCompletelySeparable_iff_compl] at hS hT ⊢
  rintro ⟨s, t⟩
  obtain ⟨U, _, finU, φ, hφ⟩ := hS s
  obtain ⟨V, _, finV, ψ, hψ⟩ := hT t
  have : Finite U := finU
  have : Finite V := finV
  refine ⟨U × V, inferInstance, inferInstance,
    ⟨fun p ↦ (φ p.1, ψ p.2), fun p q ↦ Prod.ext (map_mul φ p.1 q.1) (map_mul ψ p.2 q.2)⟩,
    separatesHom_iff.mpr fun ⟨x, y⟩ hne hEq ↦ hne ?_⟩
  have hx : x = s := by
    by_contra hxs
    exact separatesHom_iff.mp hφ x hxs (congrArg Prod.fst hEq)
  have hy : y = t := by
    by_contra hyt
    exact separatesHom_iff.mp hψ y hyt (congrArg Prod.snd hEq)
  exact Prod.ext hx hy

/-- If `S × T` is completely separable and `T` is nonempty, then `S` is completely separable. -/
theorem IsCompletelySeparable.of_prod_left [Nonempty T]
    (hST : IsCompletelySeparable (S × T)) : IsCompletelySeparable S := by
  obtain ⟨t⟩ := ‹Nonempty T›
  by_contra hS
  rw [isCompletelySeparable_iff_finite_range_golubovContext] at hS
  push Not at hS
  obtain ⟨a, haInf⟩ := hS
  have hsep := isCompletelySeparable_iff_compl.mp hST (a, t * t * t)
  obtain ⟨c, hcFin, hcSep⟩ := isSeparableFrom_iff_exists_con.mp hsep
  have : Finite c.Quotient := hcFin
  let sig : S → c.Quotient × c.Quotient :=
    fun x ↦ (c.mkMulHom (x, t), c.mkMulHom (x, t * t * t))
  have hnotInj : ¬ Function.Injective
      (fun C : Set.range (golubovContext a) ↦ sig C.2.choose) := by
    intro hinj
    have : Finite (Set.range (golubovContext a)) := Finite.of_injective _ hinj
    exact haInf (Set.finite_coe_iff.mp this)
  rw [Function.Injective] at hnotInj
  push Not at hnotInj
  obtain ⟨C₁, C₂, hEq, hne⟩ := hnotInj
  let b : S := C₁.2.choose
  let d : S := C₂.2.choose
  have hbd_t : c (b, t) (d, t) := (Con.eq c).mp (congrArg Prod.fst hEq)
  have hbd_t3 : c (b, t * t * t) (d, t * t * t) := (Con.eq c).mp (congrArg Prod.snd hEq)
  have hctx_ne : golubovContext a b ≠ golubovContext a d := fun h ↦
    hne (Subtype.ext (C₁.2.choose_spec.symm.trans (h.trans C₂.2.choose_spec)))
  have hstep : ∀ {x y : S}, c (x, t) (y, t) → c (x, t * t * t) (y, t * t * t) →
      ∀ u v : WithOne S, sandwich u x v = a → sandwich u y v ≠ a → False := by
    intro x y hxy1 hxy3 u v huxa huya
    have hrel : c (sandwich u x v, t * t * t) (sandwich u y v, t * t * t) := by
      induction u using WithOne.cases_on <;> induction v using WithOne.cases_on
      · simpa only [sandwich_one_one] using hxy3
      · rename_i s₂
        have hmul := c.mul hxy1 (c.refl (s₂, t * t))
        simpa only [sandwich_one_coe, Prod.mk_mul_mk, mul_assoc] using hmul
      · rename_i s₁
        have hmul := c.mul (c.refl (s₁, t * t)) hxy1
        simpa only [sandwich_coe_one, Prod.mk_mul_mk] using hmul
      · rename_i s₁ s₂
        have hmul := c.mul (c.mul (c.refl (s₁, t)) hxy1) (c.refl (s₂, t))
        simpa only [sandwich_coe_coe, Prod.mk_mul_mk] using hmul
    rw [huxa] at hrel
    exact hcSep (sandwich u y v, t * t * t)
      (fun h ↦ huya (congrArg Prod.fst h)) ((Con.eq c).mpr hrel)
  have hdiff : ∃ p : WithOne S × WithOne S,
      (p ∈ golubovContext a b ∧ p ∉ golubovContext a d) ∨
      (p ∈ golubovContext a d ∧ p ∉ golubovContext a b) := by
    by_contra hall
    push Not at hall
    exact hctx_ne (Set.ext fun p ↦ ⟨(hall p).1, (hall p).2⟩)
  obtain ⟨⟨u, v⟩, hcase⟩ := hdiff
  rcases hcase with ⟨hb, hd⟩ | ⟨hd, hb⟩
  · exact hstep hbd_t hbd_t3 u v (mem_golubovContext_iff.mp hb) (mem_golubovContext_iff.not.mp hd)
  · exact hstep (c.symm hbd_t) (c.symm hbd_t3) u v (mem_golubovContext_iff.mp hd)
      (mem_golubovContext_iff.not.mp hb)

/-- If `S × T` is completely separable and `S` is nonempty, then `T` is completely separable. -/
theorem IsCompletelySeparable.of_prod_right [Nonempty S]
    (hST : IsCompletelySeparable (S × T)) : IsCompletelySeparable T :=
  ((isCompletelySeparable_congr { Equiv.prodComm S T with map_mul' := fun _ _ ↦ rfl }).mp
    hST).of_prod_left

/-- For nonempty semigroups `S` and `T`, `S × T` is completely separable if and only if both `S`
and `T` are completely separable. -/
theorem isCompletelySeparable_prod_iff [Nonempty S] [Nonempty T] :
    IsCompletelySeparable (S × T) ↔ IsCompletelySeparable S ∧ IsCompletelySeparable T :=
  ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hS, hT⟩ ↦ hS.prod hT⟩

/-- Over arbitrary (possibly empty) semigroups `S` and `T`, `S × T` is completely separable if and
only if `S` is empty, `T` is empty, or both `S` and `T` are completely separable. -/
theorem isCompletelySeparable_prod_iff_isEmpty_or :
    IsCompletelySeparable (S × T) ↔
      IsEmpty S ∨ IsEmpty T ∨ (IsCompletelySeparable S ∧ IsCompletelySeparable T) := by
  by_cases hS0 : IsEmpty S
  · have : IsEmpty (S × T) := isEmpty_prod.mpr (Or.inl hS0)
    exact ⟨fun _ ↦ Or.inl hS0, fun _ ↦ IsCompletelySeparable.of_finite⟩
  · have : Nonempty S := not_isEmpty_iff.mp hS0
    by_cases hT0 : IsEmpty T
    · have : IsEmpty (S × T) := isEmpty_prod.mpr (Or.inr hT0)
      exact ⟨fun _ ↦ Or.inr (Or.inl hT0), fun _ ↦ IsCompletelySeparable.of_finite⟩
    · have : Nonempty T := not_isEmpty_iff.mp hT0
      rw [isCompletelySeparable_prod_iff]
      exact ⟨fun h ↦ Or.inr (Or.inr h), fun h ↦ h.elim (False.elim ∘ hS0)
        fun h' ↦ h'.elim (False.elim ∘ hT0) id⟩

/-- A semigroup `T` is CS-preserving in direct products (`Semigroup.IsCSPreserving T`) if and only
if `T` is completely separable. -/
theorem isCSPreserving_iff_isCompletelySeparable :
    IsCSPreserving T ↔ IsCompletelySeparable T :=
  ⟨IsCSPreserving.isCompletelySeparable, fun hT _ _ hS ↦ hS.prod hT⟩

end DirectProducts

/-! ### 4. Finite-Factor Criterion and Canonical Completely Separable Semigroups -/

section FiniteFactorCriterion

/-- Finite-factor criterion for complete separability: if every element `a : S` has only finitely
many two-sided factors `b : S` with `(golubovContext a b).Nonempty`, then `S` is completely
separable. -/
theorem isCompletelySeparable_of_finite_factors {S : Type u} [Semigroup S]
    (hfin : ∀ a : S, {b : S | (golubovContext a b).Nonempty}.Finite) :
    IsCompletelySeparable S := by
  rw [isCompletelySeparable_iff_compl]
  intro a
  let I : Set S := {b : S | golubovContext a b = ∅}
  have hI : IsTwoSidedIdeal I := by
    refine ⟨fun s b hb ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ huv ↦ ?_,
      fun b s hb ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ huv ↦ ?_⟩
    · have hmem : (u * (s : WithOne S), v) ∈ golubovContext a b := by
        rw [mem_golubovContext_iff, ← sandwich_mul_left]
        exact mem_golubovContext_iff.mp huv
      rw [hb] at hmem
      exact hmem
    · have hmem : (u, (s : WithOne S) * v) ∈ golubovContext a b := by
        rw [mem_golubovContext_iff, ← sandwich_mul_right]
        exact mem_golubovContext_iff.mp huv
      rw [hb] at hmem
      exact hmem
  have hcompl : (Iᶜ : Set S) = {b : S | (golubovContext a b).Nonempty} := by
    ext b
    exact Set.nonempty_iff_ne_empty.symm
  have hfinQ : Finite (ReesQuotient hI) :=
    finite_reesQuotient_of_compl_finite hI (hcompl ▸ hfin a)
  have ha_notMem : a ∉ I := by
    intro haI
    have hmem : (1, 1) ∈ golubovContext a a := one_one_mem_golubovContext_self a
    rw [haI] at hmem
    exact hmem
  exact isSeparableFrom_iff_exists_hom.{u, u}.mpr
    ⟨ReesQuotient hI, inferInstance, hfinQ, reesMk hI, separatesHom_iff.mpr fun y hy hEq ↦
      hy ((reesMk_eq_iff_of_notMem ha_notMem).mp hEq).symm⟩

/-- `Multiplicative ℕ+` is completely separable. -/
theorem isCompletelySeparable_multiplicative_pnat :
    IsCompletelySeparable (Multiplicative ℕ+) := by
  refine isCompletelySeparable_of_finite_factors fun a ↦ ?_
  let f : Multiplicative ℕ+ → ℕ := fun x ↦ ((Multiplicative.toAdd x : ℕ+) : ℕ)
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Multiplicative.toAdd.injective (PNat.coe_injective hxy)
  refine ((Set.finite_le_nat (f a)).preimage hf_inj.injOn).subset fun b ⟨⟨u, v⟩, huv⟩ ↦ ?_
  rw [mem_golubovContext_iff] at huv
  change f b ≤ f a
  have hmul : ∀ x y : Multiplicative ℕ+, f (x * y) = f x + f y := fun x y ↦ by
    simp only [f, toAdd_mul, PNat.add_coe]
  induction u using WithOne.cases_on <;> induction v using WithOne.cases_on
  · simp only [sandwich_one_one] at huv; rw [huv]
  · simp only [sandwich_one_coe] at huv; rw [← huv, hmul]; omega
  · simp only [sandwich_coe_one] at huv; rw [← huv, hmul]; omega
  · simp only [sandwich_coe_coe] at huv; rw [← huv, hmul, hmul]; omega

/-- Length homomorphism `FreeSemigroup α →ₙ* Multiplicative ℕ+` sending a word `w` to its
positive length `w.length`. -/
def freeSemigroupLengthHom (α : Type u) : FreeSemigroup α →ₙ* Multiplicative ℕ+ where
  toFun w := Multiplicative.ofAdd (⟨w.length, Nat.succ_pos _⟩ : ℕ+)
  map_mul' u v := by
    change Multiplicative.ofAdd (⟨(u * v).length, Nat.succ_pos _⟩ : ℕ+) =
      Multiplicative.ofAdd (⟨u.length, Nat.succ_pos _⟩ : ℕ+) *
        Multiplicative.ofAdd (⟨v.length, Nat.succ_pos _⟩ : ℕ+)
    rw [← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (PNat.eq (FreeSemigroup.length_mul u v))

lemma freeSemigroupLengthHom_def (α : Type u) (w : FreeSemigroup α) :
    freeSemigroupLengthHom α w = Multiplicative.ofAdd (⟨w.length, Nat.succ_pos _⟩ : ℕ+) := rfl

@[simp, grind =] theorem freeSemigroupLengthHom_apply (α : Type u) (w : FreeSemigroup α) :
    ((Multiplicative.toAdd (freeSemigroupLengthHom α w) : ℕ+) : ℕ) = w.length := rfl

/-- When `α` is nonempty, `Semigroup.freeSemigroupLengthHom α` is surjective onto
`Multiplicative ℕ+`. -/
theorem freeSemigroupLengthHom_surjective (α : Type u) [Nonempty α] :
    Function.Surjective (freeSemigroupLengthHom α) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  intro n
  refine ⟨ppow (FreeSemigroup.of x₀) (Multiplicative.toAdd n), ?_⟩
  apply Multiplicative.toAdd.injective
  apply PNat.coe_injective
  rw [freeSemigroupLengthHom_apply]
  have hlen : ∀ k : ℕ+, (ppow (FreeSemigroup.of x₀) k).length = (k : ℕ) := fun k ↦ by
    induction k using PNat.recOn with
    | one => rfl
    | succ k ih =>
      rw [ppow_succ, FreeSemigroup.length_mul, ih, FreeSemigroup.length_of, PNat.add_coe,
        PNat.one_coe]
  exact hlen (Multiplicative.toAdd n)

private lemma freeSemigroup_toList_mul {α : Type u} (x y : FreeSemigroup α) :
    (x * y).head :: (x * y).tail = (x.head :: x.tail) ++ (y.head :: y.tail) := rfl

/-- Every free semigroup `FreeSemigroup α` (for arbitrary alphabet `α : Type u`) is completely
separable. -/
theorem isCompletelySeparable_freeSemigroup (α : Type u) :
    IsCompletelySeparable (FreeSemigroup α) := by
  refine isCompletelySeparable_of_finite_factors fun a ↦ ?_
  let L : List α := a.head :: a.tail
  let A : Set α := {x | x ∈ L}
  have hA_fin : A.Finite := L.finite_toSet
  have : Finite A := hA_fin.to_subtype
  let S₀ : Set (List α) :=
    (List.map Subtype.val) '' {l : List A | l.length ≤ L.length}
  have hS₀_fin : S₀.Finite := (List.finite_length_le A L.length).image _
  have hsub : {b : FreeSemigroup α | (golubovContext a b).Nonempty} ⊆
      (fun b : FreeSemigroup α ↦ b.head :: b.tail) ⁻¹' S₀ := by
    rintro b ⟨⟨u, v⟩, huv⟩
    rw [mem_golubovContext_iff] at huv
    have hsublist :
        (b.head :: b.tail) <+: L ∨ ∃ p q : List α, p ++ (b.head :: b.tail) ++ q = L := by
      induction u using WithOne.cases_on <;> induction v using WithOne.cases_on
      · simp only [sandwich_one_one] at huv
        exact Or.inl (huv ▸ List.prefix_rfl)
      · rename_i s₂
        simp only [sandwich_one_coe] at huv
        refine Or.inr ⟨[], s₂.head :: s₂.tail, ?_⟩
        rw [List.nil_append, ← freeSemigroup_toList_mul, huv]
      · rename_i s₁
        simp only [sandwich_coe_one] at huv
        refine Or.inr ⟨s₁.head :: s₁.tail, [], ?_⟩
        rw [List.append_nil, ← freeSemigroup_toList_mul, huv]
      · rename_i s₁ s₂
        simp only [sandwich_coe_coe] at huv
        refine Or.inr ⟨s₁.head :: s₁.tail, s₂.head :: s₂.tail, ?_⟩
        rw [← freeSemigroup_toList_mul, ← freeSemigroup_toList_mul, huv]
    have hprops : (b.head :: b.tail).length ≤ L.length ∧ ∀ x ∈ b.head :: b.tail, x ∈ A := by
      rcases hsublist with hpref | ⟨p, q, hpq⟩
      · exact ⟨hpref.length_le, fun x hx ↦ hpref.subset hx⟩
      · refine ⟨?_, fun x hx ↦ ?_⟩
        · have := congrArg List.length hpq
          simp only [List.length_append] at this
          omega
        · change x ∈ L
          rw [← hpq]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
    refine ⟨(b.head :: b.tail).pmap (fun x hx ↦ ⟨x, hx⟩) hprops.2, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, List.length_pmap]
      exact hprops.1
    · rw [List.map_pmap]
      exact List.pmap_eq_self.mpr fun _ _ ↦ rfl
  have hinj : Function.Injective (fun b : FreeSemigroup α ↦ b.head :: b.tail) := by
    rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ h
    simp only [List.cons.injEq] at h
    exact FreeSemigroup.ext h.1 h.2
  exact (hS₀_fin.preimage hinj.injOn).subset hsub

end FiniteFactorCriterion

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Non-vacuity witness: `Multiplicative ℕ+` is a nontrivial infinite completely separable
semigroup. -/
theorem exists_nontrivial_infinite_isCompletelySeparable :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (_ : Infinite S),
      IsCompletelySeparable S :=
  ⟨Multiplicative ℕ+, inferInstance,
    ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, by decide⟩⟩,
    Infinite.of_injective (fun n : ℕ ↦ Multiplicative.ofAdd (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
      fun m n h ↦ by
        have hv : m + 1 = n + 1 :=
          congrArg (fun x : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd x : ℕ+) : ℕ)) h
        exact Nat.add_right_cancel hv,
    isCompletelySeparable_multiplicative_pnat⟩

/-- Non-tautology witness: `Multiplicative ℤ` is a nontrivial semigroup that fails complete
separability (and hence has a Golubov context family of infinite range). -/
theorem exists_nontrivial_not_isCompletelySeparable :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S),
      ¬ IsCompletelySeparable S ∧ ∃ a : S, ¬ (Set.range (golubovContext a)).Finite := by
  refine ⟨Multiplicative ℤ, inferInstance, inferInstance,
    not_isCompletelySeparable_multiplicative_int, ?_⟩
  have hnot := not_isCompletelySeparable_multiplicative_int
  rw [isCompletelySeparable_iff_finite_range_golubovContext] at hnot
  push Not at hnot
  exact hnot

end Witnesses

end Semigroup
