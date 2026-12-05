/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.Ideal
public import PaperLib.Algebra.NonAssociative.IdealQuotient
public import PaperLib.Algebra.NonAssociative.Semidirect

/-!
# Verbal Ideals, Free Variety Algebras, Degree-3 Stability, and Inclusion-Exclusion Filtering

This module develops verbal ideals (`T`-ideals) and free variety algebras for non-unital
non-associative varieties over commutative rings, together with the polynomial-identity tools used
in the characterization of action accessible homogeneous varieties:

1. **Verbal ideals and free `I`-algebras**: `verbalGenerators`, `verbalIdeal`, `FreeVarietyAlg`,
   `freeVarietyMk`, universal property (`freeVarietyLift`), endomorphism invariance
   (`map_mem_verbalIdeal`), and identity membership criterion
   (`mem_verbalIdeal_iff_satisfiesIdentity_freeVarietyAlg`).
2. **Degree-`1` degeneration over a field**: if a homogeneous identity family `I` over a field `F`
   contains a nonzero polynomial of degree `1`, every `F`-algebra satisfying `I` is trivial
   (`subsingleton_or_two_le_deg_of_isHomogeneousSet`).
3. **Degree-`3` stability of the verbal ideal**: for homogeneous `I` supported in degrees `≥ 2`,
   every `u ∈ verbalIdeal R I S` has vanishing degree-`1` component and degree-`2` and degree-`3`
   components in `verbalIdeal R I S` (`homogeneousProj_mem_verbalIdeal_le_three`).
4. **Inclusion-exclusion `(1, 1, 1)`-extraction on `F_R([3])`**: the filter `inclExclFilter R`
   extracts multilinear degree-`3` components while preserving `verbalIdeal R I (Fin 3)` and
   `kerFin3ProjTwoIdeal R` (`homogeneousProj_three_inclExclFilter_eq_sum_lambdaMuBasisTerm`).

## References

- X. García-Martínez, M. Tsishyn, T. Van der Linden, and C. Vienne, *Algebras with representable
  representations*, Proc. Edinb. Math. Soc. (2) 64 (2021), 555–573.
- G. Birkhoff, *On the structure of abstract algebras*, Math. Proc. Cambridge Philos. Soc. 31
  (1935), 433–454, doi:10.1017/s0305004100013463.
- K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov, *Rings That Are Nearly
  Associative*, Academic Press, New York (1982).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open _root_.FreeNonUnitalNonAssocAlgebra
open scoped MonoidAlgebra

namespace PaperLib.NonAssocVariety

/-! ### 1. Verbal Ideals and Free Variety Algebras -/

section VerbalIdeal

universe u w

variable (R : Type u) [CommRing R]
  (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)))

/-- Generating set `{eval a x.2 | x ∈ I, a : Fin x.1 → F_R(S)}` of the verbal ideal of `I`
on `S`. -/
def verbalGenerators (S : Type w) : Set (FreeNonUnitalNonAssocAlgebra R S) :=
  {q : FreeNonUnitalNonAssocAlgebra R S |
    ∃ x ∈ I, ∃ a : Fin x.1 → FreeNonUnitalNonAssocAlgebra R S, eval a x.2 = q}

/-- Verbal ideal (`T`-ideal) `J_I(S) ⊆ F_R(S)` of an identity family `I` on `S`. -/
@[expose] noncomputable def verbalIdeal (S : Type w) :
    NonAssocIdeal R (FreeNonUnitalNonAssocAlgebra R S) :=
  NonAssocIdeal.span R (verbalGenerators R I S)

/-- Free `I`-algebra `F_R(S) ⧸ J_I(S)` on `S` in the variety `I`. -/
abbrev FreeVarietyAlg (S : Type w) : Type (max u w) :=
  FreeNonUnitalNonAssocAlgebra R S ⧸ verbalIdeal R I S

/-- Canonical quotient homomorphism `F_R(S) →ₙₐ[R] FreeVarietyAlg R I S`. -/
@[expose] noncomputable def freeVarietyMk (S : Type w) :
    FreeNonUnitalNonAssocAlgebra R S →ₙₐ[R] FreeVarietyAlg R I S :=
  NonAssocIdeal.Quotient.mk (verbalIdeal R I S)

theorem freeVarietyMk_surjective (S : Type w) : Function.Surjective (freeVarietyMk R I S) :=
  NonAssocIdeal.Quotient.mk_surjective (verbalIdeal R I S)

@[simp, grind =]
theorem freeVarietyMk_eq_zero_iff (S : Type w) {p : FreeNonUnitalNonAssocAlgebra R S} :
    freeVarietyMk R I S p = 0 ↔ p ∈ verbalIdeal R I S :=
  NonAssocIdeal.Quotient.mk_eq_zero_iff

/-- The free `I`-algebra `FreeVarietyAlg R I S` satisfies the identity family `I`. -/
theorem satisfiesIdentities_freeVarietyAlg (S : Type w) :
    SatisfiesIdentities I (FreeVarietyAlg R I S) := by
  intro x hx b
  choose a ha using fun i : Fin x.1 ↦ freeVarietyMk_surjective R I S (b i)
  have hba : freeVarietyMk R I S ∘ a = b := funext ha
  rw [← hba, ← map_eval (freeVarietyMk R I S) a x.2, freeVarietyMk_eq_zero_iff]
  exact NonAssocIdeal.subset_span ⟨x, hx, a, rfl⟩

/-- Universal property of `FreeVarietyAlg R I S`: any map `a : S → A` into an `R`-algebra `A`
satisfying `I` lifts to `FreeVarietyAlg R I S →ₙₐ[R] A`. -/
@[expose] noncomputable def freeVarietyLift {S : Type w} {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (a : S → A) (hA : SatisfiesIdentities I A) : FreeVarietyAlg R I S →ₙₐ[R] A :=
  NonAssocIdeal.Quotient.lift (verbalIdeal R I S) (lift R a) <| by
    intro q hq
    change q ∈ NonAssocIdeal.ker (lift R a)
    revert q hq
    change verbalIdeal R I S ≤ NonAssocIdeal.ker (lift R a)
    rw [verbalIdeal, NonAssocIdeal.span_le]
    rintro _ ⟨x, hx, c, rfl⟩
    change (lift R a) (eval c x.2) = 0
    rw [map_eval (lift R a) c x.2]
    exact hA x hx _

@[simp]
theorem freeVarietyLift_freeVarietyMk {S : Type w} {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (a : S → A) (hA : SatisfiesIdentities I A) (p : FreeNonUnitalNonAssocAlgebra R S) :
    freeVarietyLift R I a hA (freeVarietyMk R I S p) = eval a p := rfl

theorem freeVarietyLift_unique {S : Type w} {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (a : S → A) (hA : SatisfiesIdentities I A) (φ : FreeVarietyAlg R I S →ₙₐ[R] A)
    (hφ : ∀ p : FreeNonUnitalNonAssocAlgebra R S, φ (freeVarietyMk R I S p) = eval a p) :
    φ = freeVarietyLift R I a hA :=
  NonAssocIdeal.Quotient.nonUnitalAlgHom_ext fun p ↦ (hφ p).trans rfl

/-- Any homomorphism `φ : F_R(S) →ₙₐ[R] F_R(S')` maps `verbalIdeal R I S` into
`verbalIdeal R I S'`. -/
theorem map_mem_verbalIdeal {S : Type w} {S' : Type*}
    (φ : FreeNonUnitalNonAssocAlgebra R S →ₙₐ[R] FreeNonUnitalNonAssocAlgebra R S')
    {p : FreeNonUnitalNonAssocAlgebra R S} (hp : p ∈ verbalIdeal R I S) :
    φ p ∈ verbalIdeal R I S' := by
  change p ∈ (verbalIdeal R I S').comap φ
  revert p hp
  change verbalIdeal R I S ≤ (verbalIdeal R I S').comap φ
  rw [verbalIdeal, NonAssocIdeal.span_le]
  rintro _ ⟨x, hx, a, rfl⟩
  exact NonAssocIdeal.subset_span ⟨x, hx, φ ∘ a, (map_eval φ a x.2).symm⟩

/-- Every polynomial in `verbalIdeal R I S` vanishes identically in any `R`-algebra satisfying
`I`. -/
theorem satisfiesIdentity_of_mem_verbalIdeal {S : Type w} {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hA : SatisfiesIdentities I A) {q : FreeNonUnitalNonAssocAlgebra R S}
    (hq : q ∈ verbalIdeal R I S) : SatisfiesIdentity q A := fun a ↦ by
  rw [← freeVarietyLift_freeVarietyMk R I a hA q,
    (freeVarietyMk_eq_zero_iff R I S).mpr hq, map_zero]

/-- `q ∈ verbalIdeal R I S` holds iff `q` vanishes identically in `FreeVarietyAlg R I S`. -/
theorem mem_verbalIdeal_iff_satisfiesIdentity_freeVarietyAlg (S : Type w)
    (q : FreeNonUnitalNonAssocAlgebra R S) :
    q ∈ verbalIdeal R I S ↔ SatisfiesIdentity q (FreeVarietyAlg R I S) := by
  refine ⟨satisfiesIdentity_of_mem_verbalIdeal R I (satisfiesIdentities_freeVarietyAlg R I S),
    fun hq ↦ ?_⟩
  rw [← freeVarietyMk_eq_zero_iff R I S]
  have hev : eval (freeVarietyMk R I S ∘ of R) q = freeVarietyMk R I S q := by
    change (lift R (freeVarietyMk R I S ∘ of R)) q = freeVarietyMk R I S q
    congr 1
    exact FreeNonUnitalNonAssocAlgebra.hom_ext R fun s ↦ by
      change (lift R (freeVarietyMk R I S ∘ of R)) (of R s) = freeVarietyMk R I S (of R s)
      simp
  rw [← hev]
  exact hq _

/-- For `S : Type w`, `q ∈ verbalIdeal R I S` holds iff `q` is satisfied identically by every
`R`-algebra in `Type (max u w)` satisfying `I`. -/
theorem mem_verbalIdeal_iff_forall_satisfiesIdentity (S : Type w)
    (q : FreeNonUnitalNonAssocAlgebra R S) :
    q ∈ verbalIdeal R I S ↔
      ∀ (A : Type (max u w)) [NonUnitalNonAssocRing A] [Module R A]
        [IsScalarTower R A A] [SMulCommClass R A A],
        SatisfiesIdentities I A → SatisfiesIdentity q A :=
  ⟨fun hq _ _ _ _ _ hA ↦ satisfiesIdentity_of_mem_verbalIdeal R I hA hq, fun hq ↦
    (mem_verbalIdeal_iff_satisfiesIdentity_freeVarietyAlg R I S q).mpr
      (hq (FreeVarietyAlg R I S) (satisfiesIdentities_freeVarietyAlg R I S))⟩

end VerbalIdeal

/-! ### 2. Degree-`1` Degeneration and Degree-`3` Stability -/

section Deg1AndDeg3

private lemma of_eq_single' {R S : Type*} [CommRing R] (s : S) :
    (of R s : FreeNonUnitalNonAssocAlgebra R S) = MonoidAlgebra.single (FreeMagma.of s) 1 := rfl

private lemma freeMagma_eq_of_of_degree_eq_one {S : Type*} {w : FreeMagma S}
    (hw : w.degree = 1) : ∃ s : S, w = FreeMagma.of s := by
  cases w with
  | of s => exact ⟨s, rfl⟩
  | mul w₁ w₂ =>
      have h1 := w₁.degree_pos
      have h2 := w₂.degree_pos
      change (w₁ * w₂).degree = 1 at hw
      rw [FreeMagma.degree_mul] at hw
      omega

private lemma freeMagma_eq_mul_of_degree_eq_two {S : Type*} {w : FreeMagma S}
    (hw : w.degree = 2) : ∃ i j : S, w = FreeMagma.of i * FreeMagma.of j := by
  cases w with
  | of s => simp at hw
  | mul w₁ w₂ =>
      have h1 := w₁.degree_pos
      have h2 := w₂.degree_pos
      change (w₁ * w₂).degree = 2 at hw
      rw [FreeMagma.degree_mul] at hw
      have hw₁ : w₁.degree = 1 := by omega
      have hw₂ : w₂.degree = 1 := by omega
      obtain ⟨i, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hw₁
      obtain ⟨j, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hw₂
      exact ⟨i, j, rfl⟩

/-- **Degree-`1` degeneration over a field**: if a homogeneous identity family `I` over a field `F`
contains a nonzero polynomial of degree `1`, then every `F`-algebra satisfying `I` is trivial. -/
theorem subsingleton_of_mem_isHomogeneous_deg_one {F : Type*} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))} (hI : IsHomogeneousSet I)
    {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra F (Fin k)} (hpI : ⟨k, p⟩ ∈ I)
    (hp0 : p ≠ 0) (hpdeg : degree p = 1) :
    ∀ (A : Type*) [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
      [SMulCommClass F A A], SatisfiesIdentities I A → Subsingleton A := by
  obtain ⟨τ, hτ⟩ := hI ⟨k, p⟩ hpI
  obtain ⟨w₀, hw₀⟩ := support_nonempty_iff.mpr hp0
  have hw₀deg_le : w₀.degree ≤ 1 := hpdeg ▸ Finset.le_sup (f := FreeMagma.degree) hw₀
  have hw₀deg : w₀.degree = 1 := le_antisymm hw₀deg_le w₀.degree_pos
  obtain ⟨i₀, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hw₀deg
  have hτeq : τ = Finsupp.single i₀ 1 := (hτ (FreeMagma.of i₀) hw₀).symm
  have hsupp : p.support = {FreeMagma.of i₀} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨FreeMagma.of i₀, hw₀⟩, fun w hw ↦ ?_⟩
    have hwt : w.wordType = Finsupp.single i₀ 1 := (hτ w hw).trans hτeq
    have hwdeg : w.degree = 1 := by
      rw [← w.sum_varCount_eq_degree]
      have hvc : ∀ i : Fin k, w.varCount i = if i = i₀ then 1 else 0 := fun i ↦ by
        rw [FreeMagma.varCount_def, hwt]
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      simp [hvc]
    obtain ⟨j, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hwdeg
    have hvc : (FreeMagma.of j).varCount i₀ = 1 := by
      rw [FreeMagma.varCount_def, hwt, Finsupp.single_eq_same]
    by_cases hj : j = i₀
    · rw [hj]
    · simp [FreeMagma.varCount_of_ne hj] at hvc
  have hc : p.coeff (FreeMagma.of i₀) ≠ 0 := mem_support_iff.mp hw₀
  have hp_eq : p = p.coeff (FreeMagma.of i₀) • of F i₀ := by
    refine MonoidAlgebra.coeff_inj.mp ?_
    ext w
    by_cases hw : w = FreeMagma.of i₀
    · subst hw; simp [of_eq_single']
    · have hnot : w ∉ p.support := by simp [hsupp, hw]
      rw [Finsupp.notMem_support_iff.mp hnot, of_eq_single', MonoidAlgebra.coeff_smul,
        MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_eq_of_ne hw, smul_zero]
  intro A _ _ _ _ hA
  refine ⟨fun a b ↦ ?_⟩
  have hzero (x : A) : x = 0 := by
    have hev : eval (fun _ : Fin k ↦ x) p = 0 := hA ⟨k, p⟩ hpI _
    rw [hp_eq, eval_smul, eval_of] at hev
    exact (smul_eq_zero.mp hev).resolve_left hc
  rw [hzero a, hzero b]

/-- Over a field `F`, for any homogeneous identity family `I`, either every `F`-algebra in any fixed
universe satisfying `I` is subsingleton, or every polynomial in `I` is supported exclusively in
degrees `≥ 2`. -/
theorem subsingleton_or_two_le_deg_of_isHomogeneousSet {F : Type*} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))} (hI : IsHomogeneousSet I) :
    (∀ (A : Type*) [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A]
      [SMulCommClass F A A], SatisfiesIdentities I A → Subsingleton A) ∨
    (∀ x ∈ I, ∀ w ∈ x.2.support, 2 ≤ w.degree) := by
  by_cases h2 : ∀ x ∈ I, ∀ w ∈ x.2.support, 2 ≤ w.degree
  · exact Or.inr h2
  · left
    push Not at h2
    obtain ⟨⟨k, p⟩, hpI, w₀, hw₀, hw₀lt⟩ := h2
    have hw₀deg : w₀.degree = 1 := Nat.le_antisymm (by omega) w₀.degree_pos
    obtain ⟨τ, hτ⟩ := hI ⟨k, p⟩ hpI
    have hp0 : p ≠ 0 := support_nonempty_iff.mp ⟨w₀, hw₀⟩
    have hpdeg : degree p = 1 := by
      rw [degree_def]
      refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) ?_
      · have hwt : w.wordType = w₀.wordType := (hτ w hw).trans (hτ w₀ hw₀).symm
        have : w.degree = w₀.degree := by
          rw [← w.sum_varCount_eq_degree, ← w₀.sum_varCount_eq_degree]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [FreeMagma.varCount_def, hwt]; rfl
        omega
      · exact hw₀deg ▸ Finset.le_sup (f := FreeMagma.degree) hw₀
    exact subsingleton_of_mem_isHomogeneous_deg_one hI hpI hp0 hpdeg

section Deg3Stability

private noncomputable abbrev hProj (R S : Type*) [CommRing R] (d : ℕ) :=
  PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R S d

variable {R : Type*} [CommRing R]

private lemma homogeneousProj_lift_eq_zero_of_lt {k : ℕ} {S : Type*}
    (a : Fin k → FreeNonUnitalNonAssocAlgebra R S) :
    ∀ {d : ℕ} (w : FreeMagma (Fin k)), d < w.degree →
      hProj R S d (FreeMagma.lift a w) = 0
  | d, .of i, hd => by
      have hd0 : d = 0 := by simp at hd; omega
      subst hd0
      simp [hProj]
  | d, .mul w₁ w₂, hd => by
      change hProj R S d (FreeMagma.lift a (w₁ * w₂)) = 0
      rw [map_mul (FreeMagma.lift a),
        PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      change d < (w₁ * w₂).degree at hd
      rw [FreeMagma.degree_mul] at hd
      rcases lt_or_ge i w₁.degree with hi1 | hi1
      · rw [homogeneousProj_lift_eq_zero_of_lt a w₁ hi1, zero_mul]
      · have hd2 : d - i < w₂.degree := by omega
        rw [homogeneousProj_lift_eq_zero_of_lt a w₂ hd2, mul_zero]

private lemma homogeneousProj_lift_degree {k : ℕ} {S : Type*}
    (a : Fin k → FreeNonUnitalNonAssocAlgebra R S) :
    ∀ w : FreeMagma (Fin k),
      hProj R S w.degree (FreeMagma.lift a w) =
        FreeMagma.lift (fun i ↦ hProj R S 1 (a i)) w
  | .of i => by simp
  | .mul w₁ w₂ => by
      change hProj R S (w₁ * w₂).degree (FreeMagma.lift a (w₁ * w₂)) =
        FreeMagma.lift (fun i ↦ hProj R S 1 (a i)) (w₁ * w₂)
      rw [FreeMagma.degree_mul, map_mul (FreeMagma.lift a),
        map_mul (FreeMagma.lift fun i ↦ hProj R S 1 (a i)),
        PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul]
      have hmem : w₁.degree ∈ Finset.range (w₁.degree + w₂.degree + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single w₁.degree]
      · simp [homogeneousProj_lift_degree a w₁, homogeneousProj_lift_degree a w₂]
      · intro i hi hne
        have hi_le : i ≤ w₁.degree + w₂.degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases lt_or_ge i w₁.degree with hlt | hge
        · rw [homogeneousProj_lift_eq_zero_of_lt a w₁ hlt, zero_mul]
        · have hlt2 : w₁.degree + w₂.degree - i < w₂.degree := by omega
          rw [homogeneousProj_lift_eq_zero_of_lt a w₂ hlt2, mul_zero]
      · intro hnot; exact absurd hmem hnot

private lemma homogeneousProj_three_mul {S : Type*}
    (p q : FreeNonUnitalNonAssocAlgebra R S) :
    hProj R S 3 (p * q) =
      hProj R S 1 p * hProj R S 2 q + hProj R S 2 p * hProj R S 1 q := by
  rw [hProj, PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp [PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_zero_deg]

private lemma homogeneousProj_two_mul {S : Type*}
    (p q : FreeNonUnitalNonAssocAlgebra R S) :
    hProj R S 2 (p * q) = hProj R S 1 p * hProj R S 1 q := by
  rw [hProj, PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp [PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_zero_deg]

private lemma homogeneousProj_one_mul {S : Type*}
    (p q : FreeNonUnitalNonAssocAlgebra R S) :
    hProj R S 1 (p * q) = 0 := by
  rw [hProj, PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp

private lemma homogeneousProj_three_lift_of_deg_two {k : ℕ} {S : Type*}
    (a : Fin k → FreeNonUnitalNonAssocAlgebra R S) {w : FreeMagma (Fin k)} (hw : w.degree = 2) :
    hProj R S 3 (FreeMagma.lift a w) =
      FreeMagma.lift (fun i ↦ hProj R S 1 (a i) + hProj R S 2 (a i)) w -
      FreeMagma.lift (fun i ↦ hProj R S 1 (a i)) w -
      FreeMagma.lift (fun i ↦ hProj R S 2 (a i)) w := by
  obtain ⟨i, j, rfl⟩ := freeMagma_eq_mul_of_degree_eq_two hw
  rw [map_mul (FreeMagma.lift a), FreeMagma.lift_of, FreeMagma.lift_of, homogeneousProj_three_mul]
  simp only [map_mul, FreeMagma.lift_of, add_mul, mul_add]
  abel

/-- **Degree-`3` stability of the verbal ideal**: if `I` is homogeneous and every word in every
identity of `I` has degree `≥ 2`, then every `u ∈ verbalIdeal R I S` has vanishing degree-`1`
part and degree-`2` and degree-`3` parts inside `verbalIdeal R I S`. -/
theorem homogeneousProj_mem_verbalIdeal_le_three (S : Type*)
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))} (hI : IsHomogeneousSet I)
    (hdeg : ∀ x ∈ I, ∀ w ∈ x.2.support, 2 ≤ w.degree)
    {u : FreeNonUnitalNonAssocAlgebra R S} (hu : u ∈ verbalIdeal R I S) :
    PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R S 1 u = 0 ∧
    PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R S 2 u ∈ verbalIdeal R I S ∧
    PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R S 3 u ∈ verbalIdeal R I S := by
  let H : NonAssocIdeal R (FreeNonUnitalNonAssocAlgebra R S) :=
    { carrier := {v : FreeNonUnitalNonAssocAlgebra R S |
        v ∈ verbalIdeal R I S ∧ hProj R S 1 v = 0 ∧
        hProj R S 2 v ∈ verbalIdeal R I S ∧ hProj R S 3 v ∈ verbalIdeal R I S}
      zero_mem' := by simp [(verbalIdeal R I S).zero_mem]
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦
        ⟨(verbalIdeal R I S).add_mem hv₁.1 hv₂.1,
         by rw [map_add, hv₁.2.1, hv₂.2.1, add_zero],
         by rw [map_add]; exact (verbalIdeal R I S).add_mem hv₁.2.2.1 hv₂.2.2.1,
         by rw [map_add]; exact (verbalIdeal R I S).add_mem hv₁.2.2.2 hv₂.2.2.2⟩
      smul_mem' := fun c {v} hv ↦
        ⟨(verbalIdeal R I S).smul_mem c hv.1,
         by rw [map_smul, hv.2.1, smul_zero],
         by rw [map_smul]; exact (verbalIdeal R I S).smul_mem c hv.2.2.1,
         by rw [map_smul]; exact (verbalIdeal R I S).smul_mem c hv.2.2.2⟩
      mul_mem_left' := fun h {v} hv ↦
        ⟨(verbalIdeal R I S).mul_mem_left h hv.1,
         homogeneousProj_one_mul h v,
         by
           rw [homogeneousProj_two_mul, hv.2.1, mul_zero]
           exact (verbalIdeal R I S).zero_mem,
         by
           rw [homogeneousProj_three_mul, hv.2.1, mul_zero, add_zero]
           exact (verbalIdeal R I S).mul_mem_left _ hv.2.2.1⟩
      mul_mem_right' := fun {v} h hv ↦
        ⟨(verbalIdeal R I S).mul_mem_right h hv.1,
         homogeneousProj_one_mul v h,
         by
           rw [homogeneousProj_two_mul, hv.2.1, zero_mul]
           exact (verbalIdeal R I S).zero_mem,
         by
           rw [homogeneousProj_three_mul, hv.2.1, zero_mul, zero_add]
           exact (verbalIdeal R I S).mul_mem_right _ hv.2.2.1⟩ }
  have hle : verbalIdeal R I S ≤ H := by
    rw [verbalIdeal, NonAssocIdeal.span_le]
    rintro _ ⟨⟨k, p⟩, hpI, a, rfl⟩
    refine ⟨NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, a, rfl⟩, ?_⟩
    by_cases hp0 : p = 0
    · subst hp0; simp [(verbalIdeal R I S).zero_mem]
    · obtain ⟨w₀, hw₀⟩ := support_nonempty_iff.mpr hp0
      obtain ⟨τ, hτ⟩ := hI ⟨k, p⟩ hpI
      have hdeg_eq : ∀ w ∈ p.support, w.degree = w₀.degree := fun w hw ↦ by
        rw [← w.sum_varCount_eq_degree, ← w₀.sum_varCount_eq_degree]
        have hwt : w.wordType = w₀.wordType := (hτ w hw).trans (hτ w₀ hw₀).symm
        exact Finset.sum_congr rfl fun i _ ↦ by rw [FreeMagma.varCount_def, hwt]; rfl
      have hw₀_ge2 : 2 ≤ w₀.degree := hdeg ⟨k, p⟩ hpI w₀ hw₀
      have h1 : hProj R S 1 (eval a p) = 0 := by
        rw [eval_eq_sum_support, map_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [map_smul, homogeneousProj_lift_eq_zero_of_lt a w (by have := hdeg_eq w hw; omega),
          smul_zero]
      have h2 : hProj R S 2 (eval a p) ∈ verbalIdeal R I S := by
        rcases eq_or_lt_of_le hw₀_ge2 with hd2 | hd3
        · have heq : hProj R S 2 (eval a p) = eval (fun i ↦ hProj R S 1 (a i)) p := by
            rw [eval_eq_sum_support, eval_eq_sum_support, map_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [map_smul, ← (hdeg_eq w hw).trans hd2.symm, homogeneousProj_lift_degree]
          rw [heq]
          exact NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, _, rfl⟩
        · have heq : hProj R S 2 (eval a p) = 0 := by
            rw [eval_eq_sum_support, map_sum]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            rw [map_smul, homogeneousProj_lift_eq_zero_of_lt a w (by have := hdeg_eq w hw; omega),
              smul_zero]
          rw [heq]; exact (verbalIdeal R I S).zero_mem
      have h3 : hProj R S 3 (eval a p) ∈ verbalIdeal R I S := by
        rcases lt_trichotomy w₀.degree 3 with hd_lt | hd3 | hd_gt
        · have hd2 : w₀.degree = 2 := by omega
          have heq : hProj R S 3 (eval a p) =
              eval (fun i ↦ hProj R S 1 (a i) + hProj R S 2 (a i)) p -
              eval (fun i ↦ hProj R S 1 (a i)) p -
              eval (fun i ↦ hProj R S 2 (a i)) p := by
            rw [eval_eq_sum_support, eval_eq_sum_support, eval_eq_sum_support,
              eval_eq_sum_support, map_sum]
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [map_smul, homogeneousProj_three_lift_of_deg_two a ((hdeg_eq w hw).trans hd2),
              smul_sub, smul_sub]
          rw [heq]
          exact (verbalIdeal R I S).sub_mem
            ((verbalIdeal R I S).sub_mem
              (NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, _, rfl⟩)
              (NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, _, rfl⟩))
            (NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, _, rfl⟩)
        · have heq : hProj R S 3 (eval a p) = eval (fun i ↦ hProj R S 1 (a i)) p := by
            rw [eval_eq_sum_support, eval_eq_sum_support, map_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [map_smul, ← (hdeg_eq w hw).trans hd3, homogeneousProj_lift_degree]
          rw [heq]
          exact NonAssocIdeal.subset_span ⟨⟨k, p⟩, hpI, _, rfl⟩
        · have heq : hProj R S 3 (eval a p) = 0 := by
            rw [eval_eq_sum_support, map_sum]
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            rw [map_smul, homogeneousProj_lift_eq_zero_of_lt a w (by have := hdeg_eq w hw; omega),
              smul_zero]
          rw [heq]; exact (verbalIdeal R I S).zero_mem
      exact ⟨h1, h2, h3⟩
  exact (hle hu).2

end Deg3Stability

end Deg1AndDeg3

/-! ### 3. Inclusion-Exclusion Filter on `F_R([3])` -/

section InclusionExclusion

variable (R : Type*) [CommRing R]

/-- Projection homomorphism `f₀ : F_R([3]) →ₙₐ[R] F_R([2])` sending `x₀ ↦ 0`, `x₁ ↦ x₀`,
`x₂ ↦ x₁`. -/
noncomputable def fin3ProjTwoHom :
    FreeNonUnitalNonAssocAlgebra R (Fin 3) →ₙₐ[R] FreeNonUnitalNonAssocAlgebra R (Fin 2) :=
  lift R ![0, of R 0, of R 1]

@[simp] theorem fin3ProjTwoHom_of_zero :
    fin3ProjTwoHom R (of R (0 : Fin 3)) = 0 := by
  rw [fin3ProjTwoHom]; simp

@[simp] theorem fin3ProjTwoHom_of_one :
    fin3ProjTwoHom R (of R (1 : Fin 3)) = of R (0 : Fin 2) := by
  rw [fin3ProjTwoHom]; simp

@[simp] theorem fin3ProjTwoHom_of_two :
    fin3ProjTwoHom R (of R (2 : Fin 3)) = of R (1 : Fin 2) := by
  rw [fin3ProjTwoHom]; simp

/-- Two-sided ideal `K̃₀ ⊆ F_R([3])` generated by `⟨x₁⟩ * ker(f₀)` and `ker(f₀) * ⟨x₁⟩`. -/
@[expose] noncomputable def kerFin3ProjTwoIdeal :
    NonAssocIdeal R (FreeNonUnitalNonAssocAlgebra R (Fin 3)) :=
  NonAssocIdeal.span R
    {q : FreeNonUnitalNonAssocAlgebra R (Fin 3) |
      ∃ w ∈ NonUnitalAlgebra.adjoin R ({of R (1 : Fin 3)} :
        Set (FreeNonUnitalNonAssocAlgebra R (Fin 3))),
      ∃ u ∈ NonAssocIdeal.ker (fin3ProjTwoHom R), q = w * u ∨ q = u * w}

/-- Every element of `kerFin3ProjTwoIdeal R` lies in `ker (fin3ProjTwoHom R)`. -/
theorem fin3ProjTwoHom_eq_zero_of_mem_kerFin3ProjTwoIdeal
    {g : FreeNonUnitalNonAssocAlgebra R (Fin 3)} (hg : g ∈ kerFin3ProjTwoIdeal R) :
    fin3ProjTwoHom R g = 0 := by
  change g ∈ NonAssocIdeal.ker (fin3ProjTwoHom R)
  revert g hg
  change kerFin3ProjTwoIdeal R ≤ NonAssocIdeal.ker (fin3ProjTwoHom R)
  rw [kerFin3ProjTwoIdeal, NonAssocIdeal.span_le]
  rintro _ ⟨w, _, u, hu, rfl | rfl⟩
  · change fin3ProjTwoHom R (w * u) = 0
    rw [map_mul, NonAssocIdeal.mem_ker.mp hu, mul_zero]
  · change fin3ProjTwoHom R (u * w) = 0
    rw [map_mul, NonAssocIdeal.mem_ker.mp hu, zero_mul]

/-- Endomorphism `e_T` of `F_R([3])` keeping variables in `T : Finset (Fin 3)` and killing
variables outside `T`. -/
noncomputable def finsetProjEnd (T : Finset (Fin 3)) :
    FreeNonUnitalNonAssocAlgebra R (Fin 3) →ₙₐ[R] FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  lift R fun i ↦ if i ∈ T then of R i else 0

/-- Inclusion-exclusion `(1, 1, 1)`-filter `Ψ(h) = ∑ T, (-1)^{3 - |T|} e_T(h)` on `F_R([3])`. -/
noncomputable def inclExclFilter :
    FreeNonUnitalNonAssocAlgebra R (Fin 3) →ₗ[R] FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  ∑ T : Finset (Fin 3), ((-1 : R) ^ (3 - T.card)) • (finsetProjEnd R T :
    FreeNonUnitalNonAssocAlgebra R (Fin 3) →ₗ[R] FreeNonUnitalNonAssocAlgebra R (Fin 3))

private def fin3BasisWord : Fin 8 → FreeMagma (Fin 3)
  | 0 => (FreeMagma.of 0 * FreeMagma.of 1) * FreeMagma.of 2
  | 1 => (FreeMagma.of 1 * FreeMagma.of 0) * FreeMagma.of 2
  | 2 => FreeMagma.of 2 * (FreeMagma.of 0 * FreeMagma.of 1)
  | 3 => FreeMagma.of 2 * (FreeMagma.of 1 * FreeMagma.of 0)
  | 4 => (FreeMagma.of 0 * FreeMagma.of 2) * FreeMagma.of 1
  | 5 => (FreeMagma.of 2 * FreeMagma.of 0) * FreeMagma.of 1
  | 6 => FreeMagma.of 1 * (FreeMagma.of 0 * FreeMagma.of 2)
  | 7 => FreeMagma.of 1 * (FreeMagma.of 2 * FreeMagma.of 0)

private lemma single_one_mul_single_one (w₁ w₂ : FreeMagma (Fin 3)) :
    (MonoidAlgebra.single (w₁ * w₂) (1 : R) : FreeNonUnitalNonAssocAlgebra R (Fin 3)) =
      MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul]

private lemma single_fin3BasisWord (j : Fin 8) :
    (MonoidAlgebra.single (fin3BasisWord j) (1 : R) :
      FreeNonUnitalNonAssocAlgebra R (Fin 3)) = lambdaMuBasisTerm R j := by
  fin_cases j
  all_goals
    dsimp [fin3BasisWord]
    rw [single_one_mul_single_one, single_one_mul_single_one,
      ← of_eq_single', ← of_eq_single', ← of_eq_single']
    rfl

private lemma fin3BasisWord_injective : Function.Injective fin3BasisWord := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private lemma coeff_sum_apply {ι S : Type*} (s : Finset ι)
    (f : ι → FreeNonUnitalNonAssocAlgebra R S) (w : FreeMagma S) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_cons, ih]

private lemma coeff_single_apply {S : Type*} (w v : FreeMagma S) (c : R) :
    (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra R S).coeff v =
      @ite R (w = v) (Classical.propDecidable _) c 0 := by
  classical
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : w = v <;> simp [h]

private lemma eq_sum_single_support {S : Type*} (p : FreeNonUnitalNonAssocAlgebra R S) :
    p = ∑ u ∈ p.support, MonoidAlgebra.single u (p.coeff u) := by
  classical
  refine MonoidAlgebra.coeff_inj.mp ?_
  ext w
  rw [coeff_sum_apply]
  simp_rw [coeff_single_apply]
  by_cases hw : w ∈ p.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; split_ifs with h
      · exact absurd h hne
      · rfl
    · intro hnot; exact absurd hw hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hw]
    intro u hu
    have hne : u ≠ w := fun heq ↦ hw (heq ▸ hu)
    split_ifs with h
    · exact absurd h hne
    · rfl

private lemma finsetProjEnd_lift_word (T : Finset (Fin 3)) :
    ∀ u : FreeMagma (Fin 3),
      FreeMagma.lift (fun i ↦ if i ∈ T then of R i else 0) u =
        if ∀ i : Fin 3, 1 ≤ u.varCount i → i ∈ T then
          (MonoidAlgebra.single u 1 : FreeNonUnitalNonAssocAlgebra R (Fin 3))
        else 0
  | .of s => by
      rw [FreeMagma.lift_of]
      split_ifs with hs hvar hvar
      · exact of_eq_single' s
      · exfalso; refine hvar fun i hi ↦ ?_
        rw [FreeMagma.varCount_of] at hi
        split_ifs at hi with hsi
        · subst hsi; exact hs
        · omega
      · exact absurd (hvar s (by simp)) hs
      · rfl
  | .mul u₁ u₂ => by
      change FreeMagma.lift (fun i ↦ if i ∈ T then of R i else 0) (u₁ * u₂) = _
      have hiff : (∀ i : Fin 3, 1 ≤ (u₁ * u₂).varCount i → i ∈ T) ↔
          (∀ i : Fin 3, 1 ≤ u₁.varCount i → i ∈ T) ∧
          (∀ i : Fin 3, 1 ≤ u₂.varCount i → i ∈ T) := by
        refine ⟨fun h ↦ ⟨fun i hi ↦ h i (by simp; omega),
            fun i hi ↦ h i (by simp; omega)⟩,
          fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        change 1 ≤ (u₁ * u₂).varCount i at hi
        rw [FreeMagma.varCount_mul] at hi
        rcases Nat.lt_or_ge 0 (u₁.varCount i) with hu1 | hu1
        · exact h1 i hu1
        · exact h2 i (by omega)
      rw [map_mul, finsetProjEnd_lift_word T u₁, finsetProjEnd_lift_word T u₂]
      change (if ∀ i : Fin 3, 1 ≤ u₁.varCount i → i ∈ T then
          (MonoidAlgebra.single u₁ 1 : FreeNonUnitalNonAssocAlgebra R (Fin 3)) else 0) *
          (if ∀ i : Fin 3, 1 ≤ u₂.varCount i → i ∈ T then
            (MonoidAlgebra.single u₂ 1 : FreeNonUnitalNonAssocAlgebra R (Fin 3)) else 0) =
        if ∀ i : Fin 3, 1 ≤ (u₁ * u₂).varCount i → i ∈ T then
          (MonoidAlgebra.single (u₁ * u₂) 1 : FreeNonUnitalNonAssocAlgebra R (Fin 3)) else 0
      by_cases h1 : ∀ i : Fin 3, 1 ≤ u₁.varCount i → i ∈ T <;>
        by_cases h2 : ∀ i : Fin 3, 1 ≤ u₂.varCount i → i ∈ T
      · have h12 := hiff.mpr ⟨h1, h2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true h12), MonoidAlgebra.single_mul_single, one_mul]
      · have h12 : ¬ ∀ i : Fin 3, 1 ≤ (u₁ * u₂).varCount i → i ∈ T := fun h ↦ h2 (hiff.mp h).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false h12), mul_zero]
      · have h12 : ¬ ∀ i : Fin 3, 1 ≤ (u₁ * u₂).varCount i → i ∈ T := fun h ↦ h1 (hiff.mp h).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_right_of_eq_false _ _ (eq_false h12), zero_mul]
      · have h12 : ¬ ∀ i : Fin 3, 1 ≤ (u₁ * u₂).varCount i → i ∈ T := fun h ↦ h1 (hiff.mp h).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false h12), zero_mul]

private lemma finsetProjEnd_single (T : Finset (Fin 3)) (w : FreeMagma (Fin 3)) (c : R) :
    finsetProjEnd R T (MonoidAlgebra.single w c) =
      if ∀ i : Fin 3, 1 ≤ w.varCount i → i ∈ T then MonoidAlgebra.single w c else 0 := by
  change eval (fun i ↦ if i ∈ T then of R i else 0) (MonoidAlgebra.single w c) = _
  rw [eval_single, finsetProjEnd_lift_word R T w]
  split_ifs
  · rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · rw [smul_zero]

private lemma sum_pow_neg_one_powerset {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ U ∈ S.powerset, (-1 : R) ^ (S.card - U.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ h ↦ by
          have h1 : a ∉ U₁ := fun hm ↦ ha (Finset.mem_powerset.mp hU₁ hm)
          have h2 : a ∉ U₂ := fun hm ↦ ha (Finset.mem_powerset.mp hU₂ hm)
          rw [← Finset.erase_insert h1, h, Finset.erase_insert h2])]
        rw [Finset.card_insert_of_notMem ha]
        have hsum1 : ∑ U ∈ S.powerset, (-1 : R) ^ (S.card + 1 - U.card) =
            - ∑ U ∈ S.powerset, (-1 : R) ^ (S.card - U.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hle : U.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
          rw [show S.card + 1 - U.card = (S.card - U.card) + 1 by omega, pow_succ, mul_neg_one]
        have hsum2 : ∑ U ∈ S.powerset, (-1 : R) ^ (S.card + 1 - (insert a U).card) =
            ∑ U ∈ S.powerset, (-1 : R) ^ (S.card - U.card) := by
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hna : a ∉ U := fun hm ↦ ha (Finset.mem_powerset.mp hU hm)
          rw [Finset.card_insert_of_notMem hna, Nat.add_sub_add_right]
        rw [hsum1, hsum2, neg_add_cancel]
        split_ifs with h
        · exact absurd h (Finset.insert_ne_empty a S)
        · rfl
      · refine Finset.disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU₂
        exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a V))

/-- Action of `inclExclFilter R` on a single-word polynomial `MonoidAlgebra.single w c`: it fixes
words containing all three variables `0, 1, 2` and annihilates all other words. -/
theorem inclExclFilter_single (w : FreeMagma (Fin 3)) (c : R) :
    inclExclFilter R (MonoidAlgebra.single w c) =
      if ∀ i : Fin 3, 1 ≤ w.varCount i then MonoidAlgebra.single w c else 0 := by
  rw [inclExclFilter, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.coe_ofClass]
  change ∑ T : Finset (Fin 3), (-1 : R) ^ (3 - T.card) •
    finsetProjEnd R T (MonoidAlgebra.single w c) = _
  simp_rw [finsetProjEnd_single]
  let V : Finset (Fin 3) := Finset.univ.filter fun i ↦ 1 ≤ w.varCount i
  have hiff : ∀ T : Finset (Fin 3), (∀ i : Fin 3, 1 ≤ w.varCount i → i ∈ T) ↔ V ⊆ T :=
    fun T ↦ ⟨fun h i hi ↦ h i (Finset.mem_filter.mp hi).2,
      fun h i hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  simp_rw [hiff, smul_ite, smul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_smul]
  let S : Finset (Fin 3) := Finset.univ \ V
  have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 3) ↦ V ⊆ T),
      (-1 : R) ^ (3 - T.card) =
      ∑ U ∈ S.powerset, (-1 : R) ^ (S.card - U.card) := by
    refine Finset.sum_bij (fun T _ ↦ T \ V) ?_ ?_ ?_ ?_
    · intro T _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl
    · intro T₁ hT₁ T₂ hT₂ h
      have h1 := (Finset.mem_filter.mp hT₁).2
      have h2 := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h1, h, Finset.union_sdiff_of_subset h2]
    · intro U hU
      refine ⟨V ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      have hdisj : Disjoint V U := Finset.disjoint_left.mpr fun x hxV hxU ↦
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2 hxV
      rw [Finset.union_sdiff_cancel_left hdisj]
    · intro T hT
      have hVT : V ⊆ T := (Finset.mem_filter.mp hT).2
      have hSc : S.card = 3 - V.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin]
      have hTc : T.card = V.card + (T \ V).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hVT]
      congr 1; omega
  rw [hbij, sum_pow_neg_one_powerset]
  have hV : S = ∅ ↔ ∀ i : Fin 3, 1 ≤ w.varCount i := by
    simp only [S, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, Finset.mem_univ,
      Finset.mem_filter, true_and, forall_const, V]
  split_ifs with hS hvar hvar
  · rw [one_smul]
  · exact absurd (hV.mp hS) hvar
  · exact absurd (hV.mpr hvar) hS
  · rw [zero_smul]

/-- Every word in the support of `homogeneousProj R (Fin 3) 3 (inclExclFilter R h)` is
multilinear (has multi-degree `(1, 1, 1)`). -/
theorem isMultilinear_of_mem_support_homogeneousProj_three_inclExclFilter
    (h : FreeNonUnitalNonAssocAlgebra R (Fin 3)) {w : FreeMagma (Fin 3)}
    (hw : w ∈ (PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R (Fin 3) 3
      (inclExclFilter R h)).support) : w.IsMultilinear := by
  rw [mem_support_iff, PaperLib.FreeNonUnitalNonAssocAlgebra.coeff_homogeneousProj] at hw
  split_ifs at hw with hdeg
  · have hw' : w ∈ (inclExclFilter R h).support := mem_support_iff.mpr hw
    have hvar : ∀ i : Fin 3, 1 ≤ w.varCount i := by
      classical
      by_contra hnot
      have hcoeff0 : (inclExclFilter R h).coeff w = 0 := by
        conv_lhs => rw [eq_sum_single_support R h, map_sum]
        rw [coeff_sum_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [inclExclFilter_single]
        split_ifs with hu
        · rw [coeff_single_apply]
          split_ifs with heq
          · exact absurd (heq ▸ hu) hnot
          · rfl
        · rfl
      exact (mem_support_iff.mp hw') hcoeff0
    intro i
    have hsum : ∑ j : Fin 3, w.varCount j = 3 := w.sum_varCount_eq_degree.trans hdeg
    rw [Fin.sum_univ_three] at hsum
    have h0 := hvar 0; have h1 := hvar 1; have h2 := hvar 2
    fin_cases i
    · change w.varCount 0 = 1; omega
    · change w.varCount 1 = 1; omega
    · change w.varCount 2 = 1; omega
  · exact absurd rfl hw

/-- Every `finsetProjEnd R T` preserves `verbalIdeal R I (Fin 3)`. -/
theorem finsetProjEnd_mem_verbalIdeal
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
    (T : Finset (Fin 3)) {u : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    (hu : u ∈ verbalIdeal R I (Fin 3)) :
    finsetProjEnd R T u ∈ verbalIdeal R I (Fin 3) :=
  map_mem_verbalIdeal R I (finsetProjEnd R T) hu

/-- `inclExclFilter R` preserves `verbalIdeal R I (Fin 3)`. -/
theorem inclExclFilter_mem_verbalIdeal
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
    {u : FreeNonUnitalNonAssocAlgebra R (Fin 3)} (hu : u ∈ verbalIdeal R I (Fin 3)) :
    inclExclFilter R u ∈ verbalIdeal R I (Fin 3) := by
  rw [inclExclFilter, LinearMap.sum_apply]
  refine (verbalIdeal R I (Fin 3)).toSubmodule.sum_mem fun T _ ↦ ?_
  exact (verbalIdeal R I (Fin 3)).smul_mem _ (finsetProjEnd_mem_verbalIdeal R T hu)

private lemma finsetProjEnd_adjoin_of_one (T : Finset (Fin 3))
    {w : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    (hw : w ∈ NonUnitalAlgebra.adjoin R ({of R (1 : Fin 3)} :
      Set (FreeNonUnitalNonAssocAlgebra R (Fin 3)))) :
    finsetProjEnd R T w = if (1 : Fin 3) ∈ T then w else 0 := by
  induction hw using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      simp [finsetProjEnd]
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [map_add, ihx, ihy]
      split_ifs <;> simp
  | smul c x _ ih =>
      rw [map_smul, ih]
      split_ifs <;> simp
  | mul x y _ _ ihx ihy =>
      rw [map_mul, ihx, ihy]
      split_ifs <;> simp

private lemma finsetProjEnd_mem_ker_fin3ProjTwoHom (T : Finset (Fin 3))
    {u : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    (hu : u ∈ NonAssocIdeal.ker (fin3ProjTwoHom R)) :
    finsetProjEnd R T u ∈ NonAssocIdeal.ker (fin3ProjTwoHom R) := by
  let eBar : FreeNonUnitalNonAssocAlgebra R (Fin 2) →ₙₐ[R]
      FreeNonUnitalNonAssocAlgebra R (Fin 2) :=
    lift R ![if (1 : Fin 3) ∈ T then of R 0 else 0, if (2 : Fin 3) ∈ T then of R 1 else 0]
  have hcomm : (fin3ProjTwoHom R).comp (finsetProjEnd R T) = eBar.comp (fin3ProjTwoHom R) := by
    refine FreeNonUnitalNonAssocAlgebra.hom_ext R fun i ↦ ?_
    fin_cases i <;> by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
      by_cases h2 : (2 : Fin 3) ∈ T <;> simp [fin3ProjTwoHom, finsetProjEnd, eBar, h0, h1, h2]
  rw [NonAssocIdeal.mem_ker] at hu ⊢
  change ((fin3ProjTwoHom R).comp (finsetProjEnd R T)) u = 0
  rw [hcomm]; simp [hu]

/-- Every `finsetProjEnd R T` preserves `kerFin3ProjTwoIdeal R`. -/
theorem finsetProjEnd_mem_kerFin3ProjTwoIdeal (T : Finset (Fin 3))
    {g : FreeNonUnitalNonAssocAlgebra R (Fin 3)} (hg : g ∈ kerFin3ProjTwoIdeal R) :
    finsetProjEnd R T g ∈ kerFin3ProjTwoIdeal R := by
  change g ∈ (kerFin3ProjTwoIdeal R).comap (finsetProjEnd R T)
  revert g hg
  change kerFin3ProjTwoIdeal R ≤ (kerFin3ProjTwoIdeal R).comap (finsetProjEnd R T)
  rw [kerFin3ProjTwoIdeal, NonAssocIdeal.span_le]
  rintro _ ⟨w, hw, u, hu, rfl | rfl⟩
  · change finsetProjEnd R T (w * u) ∈ kerFin3ProjTwoIdeal R
    rw [map_mul, finsetProjEnd_adjoin_of_one R T hw]
    split_ifs with h1
    · exact NonAssocIdeal.subset_span
        ⟨w, hw, finsetProjEnd R T u, finsetProjEnd_mem_ker_fin3ProjTwoHom R T hu, Or.inl rfl⟩
    · rw [zero_mul]; exact (kerFin3ProjTwoIdeal R).zero_mem
  · change finsetProjEnd R T (u * w) ∈ kerFin3ProjTwoIdeal R
    rw [map_mul, finsetProjEnd_adjoin_of_one R T hw]
    split_ifs with h1
    · exact NonAssocIdeal.subset_span
        ⟨w, hw, finsetProjEnd R T u, finsetProjEnd_mem_ker_fin3ProjTwoHom R T hu, Or.inr rfl⟩
    · rw [mul_zero]; exact (kerFin3ProjTwoIdeal R).zero_mem

/-- `inclExclFilter R` preserves `kerFin3ProjTwoIdeal R`. -/
theorem inclExclFilter_mem_kerFin3ProjTwoIdeal
    {g : FreeNonUnitalNonAssocAlgebra R (Fin 3)} (hg : g ∈ kerFin3ProjTwoIdeal R) :
    inclExclFilter R g ∈ kerFin3ProjTwoIdeal R := by
  rw [inclExclFilter, LinearMap.sum_apply]
  refine (kerFin3ProjTwoIdeal R).toSubmodule.sum_mem fun T _ ↦ ?_
  exact (kerFin3ProjTwoIdeal R).smul_mem _ (finsetProjEnd_mem_kerFin3ProjTwoIdeal R T hg)

private lemma mem_support_mul {S : Type*} {p q : FreeNonUnitalNonAssocAlgebra R S}
    {v : FreeMagma S} (hv : v ∈ (p * q).support) :
    ∃ v₁ ∈ p.support, ∃ v₂ ∈ q.support, v = v₁ * v₂ := by
  classical
  by_contra hnot
  push Not at hnot
  have hcoeff : (p * q).coeff v = 0 := by
    conv_lhs =>
      rw [eq_sum_single_support R p, eq_sum_single_support R q, Finset.sum_mul]
    rw [coeff_sum_apply]
    refine Finset.sum_eq_zero fun v₁ hv₁ ↦ ?_
    rw [Finset.mul_sum, coeff_sum_apply]
    refine Finset.sum_eq_zero fun v₂ hv₂ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, coeff_single_apply]
    split_ifs with h
    · exact absurd h.symm (hnot v₁ hv₁ v₂ hv₂)
    · rfl
  exact (mem_support_iff.mp hv) hcoeff

private lemma adjoin_of_one_varCount {w : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    (hw : w ∈ NonUnitalAlgebra.adjoin R ({of R (1 : Fin 3)} :
      Set (FreeNonUnitalNonAssocAlgebra R (Fin 3))))
    {v : FreeMagma (Fin 3)} (hv : v ∈ w.support) :
    1 ≤ v.varCount 1 ∧ v.varCount 0 = 0 ∧ v.varCount 2 = 0 := by
  induction hw using NonUnitalAlgebra.adjoin_induction generalizing v with
  | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      have hv' : v ∈ (of R (1 : Fin 3)).support := hv
      rw [mem_support_iff, of_eq_single', coeff_single_apply] at hv'
      have hv1 : v = FreeMagma.of 1 := by
        by_contra hne
        apply hv'
        split_ifs with h
        · exact absurd h.symm hne
        · rfl
      subst hv1
      simp
  | zero => simp at hv
  | add x y _ _ ihx ihy =>
      rcases mem_support_add hv with hvx | hvy
      · exact ihx hvx
      · exact ihy hvy
  | smul c x _ ih =>
      exact ih (Finsupp.support_smul hv)
  | mul x y _ _ ihx ihy =>
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_support_mul R hv
      have h1 := ihx hv₁
      have h2 := ihy hv₂
      simp only [FreeMagma.varCount_mul]
      omega

private lemma fin3ProjTwoHom_single_eq_zero_of_varCount_zero_pos :
    ∀ w : FreeMagma (Fin 3), 1 ≤ w.varCount 0 →
      fin3ProjTwoHom R (MonoidAlgebra.single w (1 : R)) = 0
  | .of i, hw => by
      fin_cases i
      · rw [← of_eq_single']; simp [fin3ProjTwoHom]
      · simp at hw
      · simp at hw
  | .mul w₁ w₂, hw => by
      change fin3ProjTwoHom R (MonoidAlgebra.single (w₁ * w₂) (1 : R)) = 0
      rw [← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, map_mul]
      change 1 ≤ (w₁ * w₂).varCount 0 at hw
      simp only [FreeMagma.varCount_mul] at hw
      rcases Nat.lt_or_ge 0 (w₁.varCount 0) with h1 | h1
      · rw [fin3ProjTwoHom_single_eq_zero_of_varCount_zero_pos w₁ h1, zero_mul]
      · rw [fin3ProjTwoHom_single_eq_zero_of_varCount_zero_pos w₂ (by omega), mul_zero]

private lemma fin3ProjTwoHom_section_single_of_varCount_zero_eq_zero
    (s₀ : FreeNonUnitalNonAssocAlgebra R (Fin 2) →ₙₐ[R] FreeNonUnitalNonAssocAlgebra R (Fin 3))
    (hs₀ : s₀ = lift R ![of R 1, of R 2]) :
    ∀ w : FreeMagma (Fin 3), w.varCount 0 = 0 →
      s₀ (fin3ProjTwoHom R (MonoidAlgebra.single w (1 : R))) = MonoidAlgebra.single w 1
  | .of i, hw => by
      fin_cases i
      · simp at hw
      · change s₀ (fin3ProjTwoHom R (MonoidAlgebra.single (FreeMagma.of 1) (1 : R))) =
          MonoidAlgebra.single (FreeMagma.of 1) 1
        rw [← of_eq_single']; simp [fin3ProjTwoHom, hs₀]
      · change s₀ (fin3ProjTwoHom R (MonoidAlgebra.single (FreeMagma.of 2) (1 : R))) =
          MonoidAlgebra.single (FreeMagma.of 2) 1
        rw [← of_eq_single']; simp [fin3ProjTwoHom, hs₀]
  | .mul w₁ w₂, hw => by
      change s₀ (fin3ProjTwoHom R (MonoidAlgebra.single (w₁ * w₂) (1 : R))) =
        MonoidAlgebra.single (w₁ * w₂) 1
      rw [← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, map_mul, map_mul]
      change (w₁ * w₂).varCount 0 = 0 at hw
      simp only [FreeMagma.varCount_mul] at hw
      rw [fin3ProjTwoHom_section_single_of_varCount_zero_eq_zero s₀ hs₀ w₁ (by omega),
        fin3ProjTwoHom_section_single_of_varCount_zero_eq_zero s₀ hs₀ w₂ (by omega),
        MonoidAlgebra.single_mul_single, one_mul]

private lemma ker_fin3ProjTwoHom_varCount {u : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    (hu : u ∈ NonAssocIdeal.ker (fin3ProjTwoHom R)) {v : FreeMagma (Fin 3)} (hv : v ∈ u.support) :
    1 ≤ v.varCount 0 := by
  classical
  let s₀ : FreeNonUnitalNonAssocAlgebra R (Fin 2) →ₙₐ[R] FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
    lift R ![of R 1, of R 2]
  let u₀ : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
    ∑ w ∈ u.support.filter (fun w : FreeMagma (Fin 3) ↦ w.varCount 0 = 0),
      MonoidAlgebra.single w (u.coeff w)
  let u₁ : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
    ∑ w ∈ u.support.filter (fun w : FreeMagma (Fin 3) ↦ 1 ≤ w.varCount 0),
      MonoidAlgebra.single w (u.coeff w)
  have hu_eq : u = u₀ + u₁ := by
    refine MonoidAlgebra.coeff_inj.mp ?_; ext w
    change u.coeff w = (u₀ + u₁).coeff w
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    dsimp [u₀, u₁]
    rw [coeff_sum_apply, coeff_sum_apply]
    simp_rw [coeff_single_apply]
    by_cases hw : w ∈ u.support
    · by_cases h0 : w.varCount 0 = 0
      · rw [Finset.sum_eq_single w, Finset.sum_eq_zero, add_zero]
        · simp
        · intro x hx
          have hx1 := (Finset.mem_filter.mp hx).2
          have hne : x ≠ w := fun heq ↦ by rw [heq] at hx1; omega
          split_ifs with h
          · exact absurd h hne
          · rfl
        · intro x _ hne
          split_ifs with h
          · exact absurd h hne
          · rfl
        · intro hna; exact absurd (Finset.mem_filter.mpr ⟨hw, h0⟩) hna
      · rw [Finset.sum_eq_zero, Finset.sum_eq_single w, zero_add]
        · simp
        · intro x _ hne
          split_ifs with h
          · exact absurd h hne
          · rfl
        · intro hna; exact absurd (Finset.mem_filter.mpr ⟨hw, by omega⟩) hna
        · intro x hx
          have hx0 := (Finset.mem_filter.mp hx).2
          have hne : x ≠ w := fun heq ↦ by rw [heq] at hx0; omega
          split_ifs with h
          · exact absurd h hne
          · rfl
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, Finsupp.notMem_support_iff.mp hw]
      · intro x hx
        have hne : x ≠ w := fun heq ↦ hw (heq ▸ (Finset.mem_filter.mp hx).1)
        split_ifs with h
        · exact absurd h hne
        · rfl
      · intro x hx
        have hne : x ≠ w := fun heq ↦ hw (heq ▸ (Finset.mem_filter.mp hx).1)
        split_ifs with h
        · exact absurd h hne
        · rfl
  have hsingle_smul : ∀ (w : FreeMagma (Fin 3)) (c : R),
      MonoidAlgebra.single w c = c • (MonoidAlgebra.single w (1 : R) :
        FreeNonUnitalNonAssocAlgebra R (Fin 3)) := fun w c ↦ by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hfu₁ : fin3ProjTwoHom R u₁ = 0 := by
    simp only [u₁, map_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hsingle_smul, map_smul, fin3ProjTwoHom_single_eq_zero_of_varCount_zero_pos R w
      (Finset.mem_filter.mp hw).2, smul_zero]
  have hsu₀ : s₀ (fin3ProjTwoHom R u₀) = u₀ := by
    simp only [u₀, map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hsingle_smul, map_smul, map_smul,
      fin3ProjTwoHom_section_single_of_varCount_zero_eq_zero R s₀ rfl w
        (Finset.mem_filter.mp hw).2, ← hsingle_smul]
  have hfu : fin3ProjTwoHom R u = 0 := NonAssocIdeal.mem_ker.mp hu
  have hu₀_zero : u₀ = 0 := by
    rw [← hsu₀]
    have : fin3ProjTwoHom R u₀ = 0 := by
      have := congr_arg (fin3ProjTwoHom R) hu_eq
      rw [hfu, map_add, hfu₁, add_zero] at this
      exact this.symm
    rw [this, map_zero]
  rw [hu_eq, hu₀_zero, zero_add] at hv
  by_contra hnot
  have hcoeff0 : u₁.coeff v = 0 := by
    dsimp [u₁]
    rw [coeff_sum_apply]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [coeff_single_apply]
    have hw1 := (Finset.mem_filter.mp hw).2
    have hne : w ≠ v := fun heq ↦ hnot (heq ▸ hw1)
    split_ifs with h
    · exact absurd h hne
    · rfl
  exact (mem_support_iff.mp hv) hcoeff0

private lemma freeMagma_fin3_deg_two_of_varCount {v : FreeMagma (Fin 3)}
    (h0 : v.varCount 0 = 1) (h1 : v.varCount 1 = 1) (h2 : v.varCount 2 = 0) :
    v = FreeMagma.of 0 * FreeMagma.of 1 ∨ v = FreeMagma.of 1 * FreeMagma.of 0 := by
  have hdeg : v.degree = 2 := by
    rw [← v.sum_varCount_eq_degree, Fin.sum_univ_three, h0, h1, h2]
  obtain ⟨i, j, rfl⟩ := freeMagma_eq_mul_of_degree_eq_two hdeg
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢

private lemma freeMagma_fin3_deg_two_of_varCount_02 {v : FreeMagma (Fin 3)}
    (h0 : v.varCount 0 = 1) (h1 : v.varCount 1 = 0) (h2 : v.varCount 2 = 1) :
    v = FreeMagma.of 0 * FreeMagma.of 2 ∨ v = FreeMagma.of 2 * FreeMagma.of 0 := by
  have hdeg : v.degree = 2 := by
    rw [← v.sum_varCount_eq_degree, Fin.sum_univ_three, h0, h1, h2]
  obtain ⟨i, j, rfl⟩ := freeMagma_eq_mul_of_degree_eq_two hdeg
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢

/-- Every `g ∈ kerFin3ProjTwoIdeal R` has `homogeneousProj R (Fin 3) 3 (inclExclFilter R g)`
lying in the `R`-linear span of the eight `λ/μ` basis monomials. -/
theorem homogeneousProj_three_inclExclFilter_eq_sum_lambdaMuBasisTerm
    {g : FreeNonUnitalNonAssocAlgebra R (Fin 3)} (hg : g ∈ kerFin3ProjTwoIdeal R) :
    ∃ c : Fin 8 → R,
      PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R (Fin 3) 3 (inclExclFilter R g) =
        ∑ j : Fin 8, c j • lambdaMuBasisTerm R j := by
  let M₀ : NonAssocIdeal R (FreeNonUnitalNonAssocAlgebra R (Fin 3)) :=
    { carrier := {q : FreeNonUnitalNonAssocAlgebra R (Fin 3) |
        ∀ v ∈ q.support, 1 ≤ v.varCount 0 ∧ 1 ≤ v.varCount 1 ∧
          (v.IsMultilinear → ∃ j : Fin 8, v = fin3BasisWord j)}
      zero_mem' := fun _ hv ↦ by simp at hv
      add_mem' := fun {q₁ q₂} hq₁ hq₂ v hv ↦
        (mem_support_add hv).elim (hq₁ v) (hq₂ v)
      smul_mem' := fun c {q} hq v hv ↦ hq v (Finsupp.support_smul hv)
      mul_mem_left' := fun h {q} hq v hv ↦ by
        obtain ⟨v₁, _, v₂, hv₂, rfl⟩ := mem_support_mul R hv
        have ⟨h20, h21, _⟩ := hq v₂ hv₂
        refine ⟨by simp only [FreeMagma.varCount_mul]; omega,
          by simp only [FreeMagma.varCount_mul]; omega, fun hml ↦ ?_⟩
        have hml0 : v₁.varCount 0 + v₂.varCount 0 = 1 := hml 0
        have hml1 : v₁.varCount 1 + v₂.varCount 1 = 1 := hml 1
        have hml2 : v₁.varCount 2 + v₂.varCount 2 = 1 := hml 2
        have hv₂_deg : 2 ≤ v₂.degree := by
          rw [← v₂.sum_varCount_eq_degree, Fin.sum_univ_three]; omega
        have hv₁_deg_le : v₁.degree ≤ 1 := by
          have := (v₁ * v₂).sum_varCount_eq_degree
          rw [FreeMagma.degree_mul, Fin.sum_univ_three, hml 0, hml 1, hml 2] at this
          omega
        have hv₁_deg : v₁.degree = 1 := le_antisymm hv₁_deg_le v₁.degree_pos
        obtain ⟨i₁, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hv₁_deg
        have hi₁ : i₁ = 2 := by
          fin_cases i₁
          · simp [FreeMagma.varCount_of_self] at hml0; omega
          · simp [FreeMagma.varCount_of_self] at hml1; omega
          · rfl
        subst hi₁
        have hv₂' : v₂ = FreeMagma.of 0 * FreeMagma.of 1 ∨
            v₂ = FreeMagma.of 1 * FreeMagma.of 0 :=
          freeMagma_fin3_deg_two_of_varCount (by simp at hml0; omega) (by simp at hml1; omega)
            (by simp [FreeMagma.varCount_of_self] at hml2; omega)
        rcases hv₂' with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      mul_mem_right' := fun {q} h hq v hv ↦ by
        obtain ⟨v₁, hv₁, v₂, _, rfl⟩ := mem_support_mul R hv
        have ⟨h10, h11, _⟩ := hq v₁ hv₁
        refine ⟨by simp only [FreeMagma.varCount_mul]; omega,
          by simp only [FreeMagma.varCount_mul]; omega, fun hml ↦ ?_⟩
        have hml0 : v₁.varCount 0 + v₂.varCount 0 = 1 := hml 0
        have hml1 : v₁.varCount 1 + v₂.varCount 1 = 1 := hml 1
        have hml2 : v₁.varCount 2 + v₂.varCount 2 = 1 := hml 2
        have hv₁_deg : 2 ≤ v₁.degree := by
          rw [← v₁.sum_varCount_eq_degree, Fin.sum_univ_three]; omega
        have hv₂_deg_le : v₂.degree ≤ 1 := by
          have := (v₁ * v₂).sum_varCount_eq_degree
          rw [FreeMagma.degree_mul, Fin.sum_univ_three, hml 0, hml 1, hml 2] at this
          omega
        have hv₂_deg : v₂.degree = 1 := le_antisymm hv₂_deg_le v₂.degree_pos
        obtain ⟨i₂, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hv₂_deg
        have hi₂ : i₂ = 2 := by
          fin_cases i₂
          · simp [FreeMagma.varCount_of_self] at hml0; omega
          · simp [FreeMagma.varCount_of_self] at hml1; omega
          · rfl
        subst hi₂
        have hv₁' : v₁ = FreeMagma.of 0 * FreeMagma.of 1 ∨
            v₁ = FreeMagma.of 1 * FreeMagma.of 0 :=
          freeMagma_fin3_deg_two_of_varCount (by simp at hml0; omega) (by simp at hml1; omega)
            (by simp [FreeMagma.varCount_of_self] at hml2; omega)
        rcases hv₁' with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩ }
  have hle : kerFin3ProjTwoIdeal R ≤ M₀ := by
    rw [kerFin3ProjTwoIdeal, NonAssocIdeal.span_le]
    rintro _ ⟨w, hw, u, hu, rfl | rfl⟩
    · intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_support_mul R hv
      obtain ⟨hv11, hv10, hv12⟩ := adjoin_of_one_varCount R hw hv₁
      have hv20 := ker_fin3ProjTwoHom_varCount R hu hv₂
      refine ⟨by simp only [FreeMagma.varCount_mul]; omega,
        by simp only [FreeMagma.varCount_mul]; omega, fun hml ↦ ?_⟩
      have hml0 : v₁.varCount 0 + v₂.varCount 0 = 1 := hml 0
      have hml1 : v₁.varCount 1 + v₂.varCount 1 = 1 := hml 1
      have hml2 : v₁.varCount 2 + v₂.varCount 2 = 1 := hml 2
      have hv11' : v₁.varCount 1 = 1 := by omega
      have hv₁_deg : v₁.degree = 1 := by
        rw [← v₁.sum_varCount_eq_degree, Fin.sum_univ_three, hv10, hv11', hv12]
      obtain ⟨i₁, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hv₁_deg
      have hi₁ : i₁ = 1 := by
        fin_cases i₁
        · simp [FreeMagma.varCount_of_self] at hv10
        · rfl
        · simp [FreeMagma.varCount_of_self] at hv12
      subst hi₁
      have hv₂' : v₂ = FreeMagma.of 0 * FreeMagma.of 2 ∨
          v₂ = FreeMagma.of 2 * FreeMagma.of 0 :=
        freeMagma_fin3_deg_two_of_varCount_02 (by simp at hml0; omega)
          (by simp [FreeMagma.varCount_of_self] at hml1; omega) (by simp at hml2; omega)
      rcases hv₂' with rfl | rfl
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
    · intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_support_mul R hv
      have hv10 := ker_fin3ProjTwoHom_varCount R hu hv₁
      obtain ⟨hv21, hv20, hv22⟩ := adjoin_of_one_varCount R hw hv₂
      refine ⟨by simp only [FreeMagma.varCount_mul]; omega,
        by simp only [FreeMagma.varCount_mul]; omega, fun hml ↦ ?_⟩
      have hml0 : v₁.varCount 0 + v₂.varCount 0 = 1 := hml 0
      have hml1 : v₁.varCount 1 + v₂.varCount 1 = 1 := hml 1
      have hml2 : v₁.varCount 2 + v₂.varCount 2 = 1 := hml 2
      have hv21' : v₂.varCount 1 = 1 := by omega
      have hv₂_deg : v₂.degree = 1 := by
        rw [← v₂.sum_varCount_eq_degree, Fin.sum_univ_three, hv20, hv21', hv22]
      obtain ⟨i₂, rfl⟩ := freeMagma_eq_of_of_degree_eq_one hv₂_deg
      have hi₂ : i₂ = 1 := by
        fin_cases i₂
        · simp [FreeMagma.varCount_of_self] at hv20
        · rfl
        · simp [FreeMagma.varCount_of_self] at hv22
      subst hi₂
      have hv₁' : v₁ = FreeMagma.of 0 * FreeMagma.of 2 ∨
          v₁ = FreeMagma.of 2 * FreeMagma.of 0 :=
        freeMagma_fin3_deg_two_of_varCount_02 (by simp at hml0; omega)
          (by simp [FreeMagma.varCount_of_self] at hml1; omega) (by simp at hml2; omega)
      rcases hv₁' with rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  let q := PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj R (Fin 3) 3 (inclExclFilter R g)
  have hpsi : inclExclFilter R g ∈ kerFin3ProjTwoIdeal R :=
    inclExclFilter_mem_kerFin3ProjTwoIdeal R hg
  refine ⟨fun j ↦ q.coeff (fin3BasisWord j), MonoidAlgebra.coeff_inj.mp ?_⟩
  ext w
  rw [coeff_sum_apply]
  simp_rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, ← single_fin3BasisWord,
    coeff_single_apply, smul_eq_mul]
  by_cases hw : ∃ j : Fin 8, w = fin3BasisWord j
  · obtain ⟨j₀, rfl⟩ := hw
    rw [Finset.sum_eq_single j₀]
    · split_ifs with h
      · exact (mul_one _).symm
      · exact absurd rfl h
    · intro j _ hne
      have hne' : fin3BasisWord j ≠ fin3BasisWord j₀ := fin3BasisWord_injective.ne hne
      split_ifs with h
      · exact absurd h hne'
      · exact mul_zero _
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  · have hq0 : q.coeff w = 0 := by
      by_contra hne
      have hw_supp : w ∈ q.support := mem_support_iff.mpr hne
      have hml := isMultilinear_of_mem_support_homogeneousProj_three_inclExclFilter R g hw_supp
      have hw_psi : w ∈ (inclExclFilter R g).support := by
        dsimp [q] at hw_supp
        rw [mem_support_iff, PaperLib.FreeNonUnitalNonAssocAlgebra.coeff_homogeneousProj] at hw_supp
        split_ifs at hw_supp
        · exact mem_support_iff.mpr hw_supp
        · exact absurd rfl hw_supp
      exact hw ((hle hpsi w hw_psi).2.2 hml)
    rw [hq0]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne' : fin3BasisWord j ≠ w := fun h ↦ hw ⟨j, h.symm⟩
    split_ifs with h
    · exact absurd h hne'
    · exact mul_zero _

end InclusionExclusion

end PaperLib.NonAssocVariety
