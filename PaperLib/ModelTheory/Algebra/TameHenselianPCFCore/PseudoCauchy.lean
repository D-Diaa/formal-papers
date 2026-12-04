module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

import PaperLib.RingTheory.HahnSeries.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot

/-!
# Kaplansky Pseudo-Cauchy Sequences, Gauss Valuations, and Immediate Extensions

Kaplansky's theory of pseudo-Cauchy sequences in valued fields `(K, A)` (using Mathlib's
multiplicative `ValuationSubring.valuation`, where `x ∈ A ↔ A.valuation x ≤ 1`), polynomial
stabilization via algebraic-closure factorization, transcendental-type uniqueness, algebraic
maximality of Henselian defectless valued fields (in particular equal characteristic zero),
residue-transcendental and value-group Gauss valuations, and the immediate-extension criterion,
proved under standard Lean axioms.
-/

public section

universe u v w

open Polynomial IsLocalRing

open ValuationSubring

namespace PaperLib.ValuationSubring

/-! ### 1. Valuation Comparison, Residue Map, and Transcendental Field Isomorphisms -/

section ValuationHelpers

variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- Pulling back a valuation subring along a ring homomorphism preserves valuation `≤`. -/
theorem valuation_le_iff_of_comap_eq {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) {x y : K} :
    A.valuation x ≤ A.valuation y ↔ B.valuation (f x) ≤ B.valuation (f y) := by
  by_cases hy : y = 0; · subst hy; simp [map_zero]
  have hvy : 0 < A.valuation y := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hy)
  have hvfy : 0 < B.valuation (f y) :=
    zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero f).mpr hy))
  rw [← div_le_one₀ hvy, ← div_le_one₀ hvfy, ← map_div₀, ← map_div₀,
    valuation_le_one_iff, valuation_le_one_iff, ← h, mem_comap, map_div₀]

/-- Pulling back a valuation subring along a ring homomorphism preserves valuation `<`. -/
theorem valuation_lt_iff_of_comap_eq {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) {x y : K} :
    A.valuation x < A.valuation y ↔ B.valuation (f x) < B.valuation (f y) := by
  rw [← not_le, ← not_le, valuation_le_iff_of_comap_eq h]

/-- Pulling back a valuation subring along a ring homomorphism preserves valuation `=`. -/
theorem valuation_eq_iff_of_comap_eq {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) {x y : K} :
    A.valuation x = A.valuation y ↔ B.valuation (f x) = B.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_of_comap_eq h,
    valuation_le_iff_of_comap_eq h]

private def comapRestrictHom {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) : A →+* B where
  toFun x := ⟨f x.1, (SetLike.ext_iff.mp h x.1).mpr x.2⟩
  map_one' := Subtype.ext (map_one f); map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_zero' := Subtype.ext (map_zero f); map_add' x y := Subtype.ext (map_add f x.1 y.1)

private lemma isLocalHom_comapRestrictHom {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) : IsLocalHom (comapRestrictHom h) :=
  ⟨fun x hx ↦ by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hx
    have hmul : f (x : K) * (u : L) = 1 := congrArg Subtype.val hu
    have hx0 : (x : K) ≠ 0 := fun h0 ↦ by simp [h0] at hmul
    have hinv : (x : K)⁻¹ ∈ A := (SetLike.ext_iff.mp h (x : K)⁻¹).mp
      (by rw [mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_right hmul]; exact u.2)
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩⟩

/-- The canonical residue-field ring homomorphism `ResidueField A →+* ResidueField B` induced by
a ring homomorphism `f : K →+* L` satisfying `B.comap f = A`. -/
noncomputable def residueMapOfComap {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) : ResidueField A →+* ResidueField B :=
  have _ : IsLocalHom (comapRestrictHom h) := isLocalHom_comapRestrictHom h
  ResidueField.map (comapRestrictHom h)

/-- Action of `ValuationSubring.residueMapOfComap` on residues of elements of `A`. -/
@[simp] theorem residueMapOfComap_residue {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) (x : A) :
    residueMapOfComap h (residue A x) =
      residue B ⟨f x.1, (SetLike.ext_iff.mp h x.1).mpr x.2⟩ := by
  have _ : IsLocalHom (comapRestrictHom h) := isLocalHom_comapRestrictHom h
  exact ResidueField.map_residue (comapRestrictHom h) x

private lemma valuation_sub_eq_left_of_lt {A : ValuationSubring K} {x y : K}
    (h : A.valuation y < A.valuation x) : A.valuation (x - y) = A.valuation x := by
  rw [sub_eq_add_neg]; exact A.valuation.map_add_eq_of_lt_left (by rwa [Valuation.map_neg])

private lemma valuation_sub_eq_right_of_lt {A : ValuationSubring K} {x y : K}
    (h : A.valuation x < A.valuation y) : A.valuation (x - y) = A.valuation y := by
  rw [sub_eq_add_neg]
  have h' : A.valuation x < A.valuation (-y) := by rwa [Valuation.map_neg]
  simpa [Valuation.map_neg] using A.valuation.map_add_eq_of_lt_right h'

private lemma valuation_prod_sub_one_lt_one {B : ValuationSubring L} (s : Multiset L)
    (hs : ∀ u ∈ s, B.valuation (u - 1) < 1) : B.valuation (s.prod - 1) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u t ih =>
    have hu := hs u (Multiset.mem_cons_self u t)
    have ht := ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
    have ht_le : B.valuation t.prod ≤ 1 := by
      rw [show t.prod = 1 + (t.prod - 1) by ring]
      exact (B.valuation.map_add 1 (t.prod - 1)).trans (max_le (by simp) ht.le)
    rw [show (u ::ₘ t).prod - 1 = (u - 1) * t.prod + (t.prod - 1) by rw [Multiset.prod_cons]; ring]
    refine (B.valuation.map_add _ _).trans_lt (max_lt ?_ ht)
    rw [map_mul]; exact (mul_le_mul' le_rfl ht_le).trans_lt (by simpa using hu)

end ValuationHelpers

section TranscendentalIso

private lemma aeval_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (P : K[X]) : Polynomial.aeval x P ∈ IntermediateField.adjoin K ({x} : Set L) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (IntermediateField.adjoin K {x}).add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (IntermediateField.adjoin K {x}).mul_mem (IntermediateField.algebraMap_mem _ c)
      (pow_mem (IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)) n)

private lemma exists_aeval_div_of_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x z : L} (hz : z ∈ IntermediateField.adjoin K ({x} : Set L)) :
    ∃ P Q : K[X], Polynomial.aeval x Q ≠ 0 ∧ z = Polynomial.aeval x P / Polynomial.aeval x Q := by
  let S : IntermediateField K L :=
    { carrier := {w : L | ∃ P Q : K[X], Polynomial.aeval x Q ≠ 0 ∧
        w = Polynomial.aeval x P / Polynomial.aeval x Q}
      mul_mem' := by rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩; exact ⟨P₁ * P₂, Q₁ * Q₂,
        by simp [h₁, h₂], by simp [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩; exact ⟨P₁ * Q₂ + Q₁ * P₂,
        Q₁ * Q₂, by simp [h₁, h₂], by rw [map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ h₁ h₂]⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : Polynomial.aeval x P = 0
        · exact ⟨0, 1, by simp, by simp [hP]⟩
        · exact ⟨Q, P, hP, by rw [inv_div]⟩
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  exact (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (show x ∈ S from ⟨Polynomial.X, 1, by simp, by simp⟩))) hz

private lemma aeval_map_ne_zero {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (f : K →+* K') {x : L} {y : L'} (hy : Transcendental K' y)
    {Q : K[X]} (hQ : Polynomial.aeval x Q ≠ 0) : Polynomial.aeval y (Q.map f) ≠ 0 :=
  fun h0 ↦ hy ⟨Q.map f, Polynomial.map_ne_zero (f := f) (fun h ↦ hQ (by simp [h])), h0⟩

private lemma map_div_well_defined {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (f : K →+* K')
    {x : L} {y : L'} (hx : Transcendental K x) (hy : Transcendental K' y)
    {P₁ Q₁ P₂ Q₂ : K[X]} (hQ₁ : Polynomial.aeval x Q₁ ≠ 0) (hQ₂ : Polynomial.aeval x Q₂ ≠ 0)
    (heq : Polynomial.aeval x P₁ / Polynomial.aeval x Q₁ =
      Polynomial.aeval x P₂ / Polynomial.aeval x Q₂) :
    Polynomial.aeval y (P₁.map f) / Polynomial.aeval y (Q₁.map f) =
      Polynomial.aeval y (P₂.map f) / Polynomial.aeval y (Q₂.map f) := by
  have hpoly : P₁ * Q₂ = P₂ * Q₁ := by
    by_contra hne
    exact hx ⟨P₁ * Q₂ - P₂ * Q₁, sub_ne_zero.mpr hne, by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]; exact (div_eq_div_iff hQ₁ hQ₂).mp heq⟩
  rw [div_eq_div_iff (aeval_map_ne_zero f hy hQ₁) (aeval_map_ne_zero f hy hQ₂), ← map_mul,
    ← map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul, hpoly]

private noncomputable def ringHomAdjoinOfTranscendental
    {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (f : K →+* K')
    {x : L} {y : L'} (hx : Transcendental K x) (hy : Transcendental K' y) :
    IntermediateField.adjoin K ({x} : Set L) →+* IntermediateField.adjoin K' ({y} : Set L') := by
  let toFun : IntermediateField.adjoin K ({x} : Set L) →
      IntermediateField.adjoin K' ({y} : Set L') := fun z ↦
    let h := exists_aeval_div_of_mem_adjoin z.2
    let P := Classical.choose h; let Q := Classical.choose (Classical.choose_spec h)
    ⟨Polynomial.aeval y (P.map f) / Polynomial.aeval y (Q.map f),
      (IntermediateField.adjoin K' {y}).div_mem
        (aeval_mem_adjoin y (P.map f)) (aeval_mem_adjoin y (Q.map f))⟩
  have hto : ∀ (z : IntermediateField.adjoin K ({x} : Set L)) (P Q : K[X]),
      Polynomial.aeval x Q ≠ 0 → (z : L) = Polynomial.aeval x P / Polynomial.aeval x Q →
      (toFun z : L') = Polynomial.aeval y (P.map f) / Polynomial.aeval y (Q.map f) :=
    fun z P Q hQ hz ↦
      let hs := Classical.choose_spec (Classical.choose_spec (exists_aeval_div_of_mem_adjoin z.2))
      map_div_well_defined f hx hy hs.1 hQ (hs.2.symm.trans hz)
  refine
    { toFun := toFun
      map_one' := Subtype.ext (by simpa using hto 1 1 1 (by simp) (by simp))
      map_zero' := Subtype.ext (by simpa using hto 0 0 1 (by simp) (by simp))
      map_mul' := fun z₁ z₂ ↦ Subtype.ext ?_
      map_add' := fun z₁ z₂ ↦ Subtype.ext ?_ }
  · obtain ⟨P₁, Q₁, h₁, hz₁⟩ := exists_aeval_div_of_mem_adjoin z₁.2
    obtain ⟨P₂, Q₂, h₂, hz₂⟩ := exists_aeval_div_of_mem_adjoin z₂.2
    rw [hto (z₁ * z₂) (P₁ * P₂) (Q₁ * Q₂) (by simp [h₁, h₂])
      (by change (z₁ : L) * (z₂ : L) = _; rw [hz₁, hz₂, map_mul, map_mul, div_mul_div_comm])]
    change _ = (toFun z₁ : L') * (toFun z₂ : L')
    rw [hto z₁ P₁ Q₁ h₁ hz₁, hto z₂ P₂ Q₂ h₂ hz₂, Polynomial.map_mul, Polynomial.map_mul,
      map_mul, map_mul, div_mul_div_comm]
  · obtain ⟨P₁, Q₁, h₁, hz₁⟩ := exists_aeval_div_of_mem_adjoin z₁.2
    obtain ⟨P₂, Q₂, h₂, hz₂⟩ := exists_aeval_div_of_mem_adjoin z₂.2
    rw [hto (z₁ + z₂) (P₁ * Q₂ + Q₁ * P₂) (Q₁ * Q₂) (by simp [h₁, h₂])
      (by change (z₁ : L) + (z₂ : L) = _
          rw [hz₁, hz₂, map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂])]
    change _ = (toFun z₁ : L') + (toFun z₂ : L')
    rw [hto z₁ P₁ Q₁ h₁ hz₁, hto z₂ P₂ Q₂ h₂ hz₂, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ (aeval_map_ne_zero f hy h₁) (aeval_map_ne_zero f hy h₂)]

private lemma ringHomAdjoinOfTranscendental_div
    {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (f : K →+* K')
    {x : L} {y : L'} (hx : Transcendental K x) (hy : Transcendental K' y)
    (z : IntermediateField.adjoin K ({x} : Set L)) (P Q : K[X]) (hQ : Polynomial.aeval x Q ≠ 0)
    (hz : (z : L) = Polynomial.aeval x P / Polynomial.aeval x Q) :
    ((ringHomAdjoinOfTranscendental f hx hy z :
      IntermediateField.adjoin K' ({y} : Set L')) : L') =
      Polynomial.aeval y (P.map f) / Polynomial.aeval y (Q.map f) :=
  let hs := Classical.choose_spec (Classical.choose_spec (exists_aeval_div_of_mem_adjoin z.2))
  map_div_well_defined f hx hy hs.1 hQ (hs.2.symm.trans hz)

private lemma exists_ringEquiv_adjoin_of_aeval_le_iff
    {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] {B : ValuationSubring L} {B' : ValuationSubring L'}
    (f : K ≃+* K') {x : L} {y : L'} (hx : Transcendental K x) (hy : Transcendental K' y)
    (hval : ∀ P Q : K[X], P ≠ 0 → Q ≠ 0 →
      (B.valuation (Polynomial.aeval x P) ≤ B.valuation (Polynomial.aeval x Q) ↔
        B'.valuation (Polynomial.aeval y (P.map f.toRingHom)) ≤
          B'.valuation (Polynomial.aeval y (Q.map f.toRingHom)))) :
    ∃ g : IntermediateField.adjoin K ({x} : Set L) ≃+*
        IntermediateField.adjoin K' ({y} : Set L'),
      (∀ c : K, (g ⟨algebraMap K L c, IntermediateField.algebraMap_mem _ c⟩ : L') =
        algebraMap K' L' (f c)) ∧
      (g ⟨x, IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)⟩ : L') = y ∧
      (∀ z : IntermediateField.adjoin K ({x} : Set L), (z : L) ∈ B ↔ (g z : L') ∈ B') := by
  let g₁ := ringHomAdjoinOfTranscendental f.toRingHom hx hy
  let g₂ := ringHomAdjoinOfTranscendental f.symm.toRingHom hy hx
  have hcomp₁ : f.symm.toRingHom.comp f.toRingHom = RingHom.id K := by
    ext c; exact f.symm_apply_apply c
  have hcomp₂ : f.toRingHom.comp f.symm.toRingHom = RingHom.id K' := by
    ext c; exact f.apply_symm_apply c
  let g : IntermediateField.adjoin K ({x} : Set L) ≃+* IntermediateField.adjoin K' ({y} : Set L') :=
    { toFun := g₁, invFun := g₂, map_mul' := g₁.map_mul, map_add' := g₁.map_add
      left_inv := fun z ↦ Subtype.ext <| by
        obtain ⟨P, Q, hQ, hz⟩ := exists_aeval_div_of_mem_adjoin z.2
        have h2 := ringHomAdjoinOfTranscendental_div f.symm.toRingHom hy hx (g₁ z)
          (P.map f.toRingHom) (Q.map f.toRingHom) (aeval_map_ne_zero f.toRingHom hy hQ)
          (ringHomAdjoinOfTranscendental_div f.toRingHom hx hy z P Q hQ hz)
        dsimp only [g₂]; simpa [Polynomial.map_map, hcomp₁, ← hz] using h2
      right_inv := fun z ↦ Subtype.ext <| by
        obtain ⟨P, Q, hQ, hz⟩ := exists_aeval_div_of_mem_adjoin z.2
        have h2 := ringHomAdjoinOfTranscendental_div f.toRingHom hx hy (g₂ z)
          (P.map f.symm.toRingHom) (Q.map f.symm.toRingHom)
            (aeval_map_ne_zero f.symm.toRingHom hx hQ)
          (ringHomAdjoinOfTranscendental_div f.symm.toRingHom hy hx z P Q hQ hz)
        dsimp only [g₁]; simpa [Polynomial.map_map, hcomp₂, ← hz] using h2 }
  refine ⟨g, ?_, ?_, fun z ↦ ?_⟩
  · intro c
    simpa [g, g₁] using ringHomAdjoinOfTranscendental_div f.toRingHom hx hy
      ⟨algebraMap K L c, IntermediateField.algebraMap_mem _ c⟩
      (Polynomial.C c) 1 (by simp) (by simp)
  · simpa [g, g₁] using ringHomAdjoinOfTranscendental_div f.toRingHom hx hy
      ⟨x, IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)⟩
      Polynomial.X 1 (by simp) (by simp)
  obtain ⟨P, Q, hQx, hz⟩ := exists_aeval_div_of_mem_adjoin z.2
  have hQ0 : Q ≠ 0 := fun h ↦ hQx (by simp [h])
  have hgz := ringHomAdjoinOfTranscendental_div f.toRingHom hx hy z P Q hQx hz
  change (z : L) ∈ B ↔ (g₁ z : L') ∈ B'
  by_cases hP0 : P = 0
  · subst hP0; dsimp only [g₁]; rw [hz, hgz]; simp
  · rw [← B.valuation_le_one_iff, ← B'.valuation_le_one_iff, hz, hgz, map_div₀, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hQx)),
      div_le_one₀ (zero_lt_iff.mpr (B'.valuation.ne_zero_iff.mpr
        (aeval_map_ne_zero f.toRingHom hy hQx)))]
    exact hval P Q hP0 hQ0

end TranscendentalIso

/-! ### 2. Kaplansky Pseudo-Cauchy Sequences and Pseudo-Limits -/

section PseudoCauchyBasic

variable {K : Type u} [Field K]

/-- A sequence `a : ι → K` is **pseudo-Cauchy** for `A` if
`A.valuation (a τ - a σ) < A.valuation (a σ - a ρ)` whenever `ρ < σ < τ`. -/
@[expose] def IsPseudoCauchy (A : ValuationSubring K) {ι : Type v} [LinearOrder ι] (a : ι → K) :
    Prop := ∀ ⦃ρ σ τ : ι⦄, ρ < σ → σ < τ → A.valuation (a τ - a σ) < A.valuation (a σ - a ρ)

/-- Definitional unfolding of `ValuationSubring.IsPseudoCauchy`. -/
theorem isPseudoCauchy_def (A : ValuationSubring K) {ι : Type v} [LinearOrder ι] (a : ι → K) :
    IsPseudoCauchy A a =
      (∀ ⦃ρ σ τ : ι⦄, ρ < σ → σ < τ → A.valuation (a τ - a σ) < A.valuation (a σ - a ρ)) := rfl

/-- Characterization of `ValuationSubring.IsPseudoCauchy`. -/
theorem isPseudoCauchy_iff {A : ValuationSubring K} {ι : Type v} [LinearOrder ι]
    {a : ι → K} : IsPseudoCauchy A a ↔
      ∀ ⦃ρ σ τ : ι⦄, ρ < σ → σ < τ → A.valuation (a τ - a σ) < A.valuation (a σ - a ρ) := Iff.rfl

/-- An element `x : K` is a **pseudo-limit** of `a : ι → K` for `A` if
`A.valuation (x - a σ) < A.valuation (x - a ρ)` whenever `ρ < σ`. -/
@[expose] def IsPseudoLimit (A : ValuationSubring K) {ι : Type v} [LinearOrder ι]
    (a : ι → K) (x : K) : Prop :=
  ∀ ⦃ρ σ : ι⦄, ρ < σ → A.valuation (x - a σ) < A.valuation (x - a ρ)

/-- Definitional unfolding of `ValuationSubring.IsPseudoLimit`. -/
theorem isPseudoLimit_def (A : ValuationSubring K) {ι : Type v} [LinearOrder ι] (a : ι → K)
    (x : K) : IsPseudoLimit A a x =
      (∀ ⦃ρ σ : ι⦄, ρ < σ → A.valuation (x - a σ) < A.valuation (x - a ρ)) := rfl

/-- Characterization of `ValuationSubring.IsPseudoLimit`. -/
theorem isPseudoLimit_iff {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] {a : ι → K}
    {x : K} : IsPseudoLimit A a x ↔
      ∀ ⦃ρ σ : ι⦄, ρ < σ → A.valuation (x - a σ) < A.valuation (x - a ρ) := Iff.rfl

/-- Pushing forward a pseudo-Cauchy sequence along a valuation-preserving ring hom. -/
theorem IsPseudoCauchy.map {L : Type w} [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) {ι : Type v} [LinearOrder ι] {a : ι → K}
    (ha : IsPseudoCauchy A a) : IsPseudoCauchy B (f ∘ a) := fun ρ σ τ hρσ hστ ↦ by
  change B.valuation (f (a τ) - f (a σ)) < B.valuation (f (a σ) - f (a ρ))
  rw [← map_sub f, ← map_sub f, ← valuation_lt_iff_of_comap_eq h]; exact ha hρσ hστ

/-- Pushing forward a pseudo-limit along a valuation-preserving ring hom. -/
theorem IsPseudoLimit.map {L : Type w} [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (h : B.comap f = A) {ι : Type v} [LinearOrder ι] {a : ι → K} {x : K}
    (hx : IsPseudoLimit A a x) : IsPseudoLimit B (f ∘ a) (f x) := fun ρ σ hρσ ↦ by
  change B.valuation (f x - f (a σ)) < B.valuation (f x - f (a ρ))
  rw [← map_sub f, ← map_sub f, ← valuation_lt_iff_of_comap_eq h]; exact hx hρσ

/-- For a pseudo-Cauchy sequence `a`, `A.valuation (a σ - a ρ)` is independent of `σ > ρ`. -/
theorem IsPseudoCauchy.valuation_sub_eq_of_lt {A : ValuationSubring K} {ι : Type v} [LinearOrder ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {ρ σ τ : ι} (hρσ : ρ < σ) (hρτ : ρ < τ) :
    A.valuation (a σ - a ρ) = A.valuation (a τ - a ρ) := by
  rcases lt_trichotomy σ τ with hlt | rfl | hgt
  · rw [show a τ - a ρ = (a σ - a ρ) + (a τ - a σ) by ring,
      A.valuation.map_add_eq_of_lt_left (ha hρσ hlt)]
  · rfl
  · rw [show a σ - a ρ = (a τ - a ρ) + (a σ - a τ) by ring,
      A.valuation.map_add_eq_of_lt_left (ha hρτ hgt)]

/-- For a pseudo-Cauchy sequence on `NoMaxOrder ι`, `A.valuation (a σ - a ρ) > 0` for `ρ < σ`. -/
theorem IsPseudoCauchy.valuation_sub_pos {A : ValuationSubring K} {ι : Type v} [LinearOrder ι]
    [NoMaxOrder ι] {a : ι → K} (ha : IsPseudoCauchy A a) {ρ σ : ι} (hρσ : ρ < σ) :
    0 < A.valuation (a σ - a ρ) := by
  obtain ⟨τ, hστ⟩ := exists_gt σ
  exact lt_of_le_of_lt (zero_le (a := A.valuation (a τ - a σ))) (ha hρσ hστ)

/-- For a pseudo-Cauchy sequence on `NoMaxOrder ι`, every `x : K` either has
`A.valuation (x - a ρ)` eventually constant (and strictly larger than the gap valuation) or is
a pseudo-limit of `a`. -/
theorem IsPseudoCauchy.eventually_valuation_sub_const_or_isPseudoLimit
    {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] [NoMaxOrder ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (x : K) :
    (∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
      A.valuation (x - a ρ) = A.valuation (x - a ρ₀) ∧
        ∀ ⦃σ : ι⦄, ρ < σ → A.valuation (a σ - a ρ) < A.valuation (x - a ρ)) ∨
    IsPseudoLimit A a x := by
  by_cases hgt : ∃ ρ₀ σ₀ : ι, ρ₀ < σ₀ ∧ A.valuation (a σ₀ - a ρ₀) < A.valuation (x - a ρ₀)
  · left; obtain ⟨ρ₀, σ₀, hρ₀σ₀, hlt⟩ := hgt; refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    have hval_eq : A.valuation (x - a ρ) = A.valuation (x - a ρ₀) := by
      rcases eq_or_lt_of_le hρ with rfl | hρ₀ρ
      · rfl
      · rw [show x - a ρ = (x - a ρ₀) - (a ρ - a ρ₀) by ring,
          valuation_sub_eq_left_of_lt ((ha.valuation_sub_eq_of_lt hρ₀ρ hρ₀σ₀).symm ▸ hlt)]
    refine ⟨hval_eq, fun σ hρσ ↦ ?_⟩; rw [hval_eq]
    rcases eq_or_lt_of_le hρ with rfl | hρ₀ρ
    · rwa [ha.valuation_sub_eq_of_lt hρσ hρ₀σ₀]
    · exact (ha hρ₀ρ hρσ).trans ((ha.valuation_sub_eq_of_lt hρ₀ρ hρ₀σ₀).symm ▸ hlt)
  · push Not at hgt
    by_cases hlt : ∃ ρ₀ σ₀ : ι, ρ₀ < σ₀ ∧ A.valuation (x - a ρ₀) < A.valuation (a σ₀ - a ρ₀)
    · left; obtain ⟨ρ₀, σ₀, hρ₀σ₀, hstrict⟩ := hlt; refine ⟨σ₀, fun ρ hρ ↦ ?_⟩
      have hρ₀ρ : ρ₀ < ρ := lt_of_lt_of_le hρ₀σ₀ hρ
      have hval_eq : ∀ {τ : ι}, ρ₀ < τ → A.valuation (x - a τ) = A.valuation (a σ₀ - a ρ₀) :=
        fun {τ} hρ₀τ ↦ by
          have hgap := ha.valuation_sub_eq_of_lt hρ₀τ hρ₀σ₀
          rw [show x - a τ = (x - a ρ₀) - (a τ - a ρ₀) by ring,
            valuation_sub_eq_right_of_lt (hgap.symm ▸ hstrict), hgap]
      refine ⟨(hval_eq hρ₀ρ).trans (hval_eq hρ₀σ₀).symm, fun σ hρσ ↦ ?_⟩
      rw [hval_eq hρ₀ρ]; exact (ha hρ₀ρ hρσ).trans_eq (ha.valuation_sub_eq_of_lt hρ₀ρ hρ₀σ₀)
    · push Not at hlt; right; intro ρ σ hρσ; obtain ⟨τ, hστ⟩ := exists_gt σ
      rw [le_antisymm (hgt σ τ hστ) (hlt σ τ hστ), le_antisymm (hgt ρ σ hρσ) (hlt ρ σ hρσ)]
      exact ha hρσ hστ

/-- For a pseudo-Cauchy sequence on `NoMaxOrder ι`, `x` is a pseudo-limit iff `A.valuation (x - a ρ)
= A.valuation (a σ - a ρ)` for all `ρ < σ`. -/
theorem IsPseudoCauchy.isPseudoLimit_iff_valuation_sub_eq
    {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] [NoMaxOrder ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {x : K} :
    IsPseudoLimit A a x ↔ ∀ ⦃ρ σ : ι⦄, ρ < σ → A.valuation (x - a ρ) = A.valuation (a σ - a ρ) :=
  ⟨fun hx ρ σ hρσ ↦ by rw [show a σ - a ρ = (x - a ρ) - (x - a σ) by ring,
      valuation_sub_eq_left_of_lt (hx hρσ)],
   fun heq ρ σ hρσ ↦ by obtain ⟨τ, hστ⟩ := exists_gt σ; rw [heq hρσ, heq hστ]; exact ha hρσ hστ⟩

/-- For a pseudo-Cauchy sequence on a nonempty linear order with `NoMaxOrder`, `x` is a
pseudo-limit iff `A.valuation (x - a ρ)` is eventually strictly decreasing. -/
theorem IsPseudoCauchy.isPseudoLimit_iff_eventually
    {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {x : K} :
    IsPseudoLimit A a x ↔
      ∃ ρ₀ : ι, ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ → A.valuation (x - a σ) < A.valuation (x - a ρ) := by
  refine ⟨fun hx ↦ ⟨Classical.arbitrary ι, fun _ _ _ h ↦ hx h⟩, fun ⟨ρ₀, hev⟩ ↦ ?_⟩
  rcases ha.eventually_valuation_sub_const_or_isPseudoLimit x with ⟨ρ₁, hc⟩ | hlim
  · exfalso; obtain ⟨σ, hρσ⟩ := exists_gt (max ρ₀ ρ₁); have h1 := hev (le_max_left ρ₀ ρ₁) hρσ
    rw [(hc (le_max_right ρ₀ ρ₁)).1, (hc ((le_max_right ρ₀ ρ₁).trans hρσ.le)).1] at h1
    exact lt_irrefl _ h1
  · exact hlim

end PseudoCauchyBasic

/-! ### 3. Eventual Stabilization of Polynomials and Kaplansky's Dichotomy -/

section PolynomialStabilization

variable {K : Type u} [Field K]

/-- A pseudo-Cauchy sequence `a : ι → K` has **transcendental type** if `A.valuation (P.eval (a ρ))`
is eventually constant for every nonzero polynomial `P : K[X]`. -/
@[expose] def IsPseudoCauchy.IsTranscendentalType (A : ValuationSubring K)
    {ι : Type v} [LinearOrder ι] (a : ι → K) : Prop :=
  ∀ P : K[X], P ≠ 0 →
    ∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ → A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀))

/-- Definitional unfolding of `ValuationSubring.IsPseudoCauchy.IsTranscendentalType`. -/
theorem IsPseudoCauchy.isTranscendentalType_def (A : ValuationSubring K)
    {ι : Type v} [LinearOrder ι] (a : ι → K) : IsPseudoCauchy.IsTranscendentalType A a =
      (∀ P : K[X], P ≠ 0 → ∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
        A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀))) := rfl

/-- Characterization of `ValuationSubring.IsPseudoCauchy.IsTranscendentalType`. -/
theorem IsPseudoCauchy.isTranscendentalType_iff {A : ValuationSubring K}
    {ι : Type v} [LinearOrder ι] {a : ι → K} : IsPseudoCauchy.IsTranscendentalType A a ↔
      ∀ P : K[X], P ≠ 0 → ∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
        A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀)) := Iff.rfl

/-- A pseudo-Cauchy sequence `a : ι → K` has **algebraic type** if there exists a nonzero
polynomial `P : K[X]` for which `A.valuation (P.eval (a ρ))` is eventually strictly decreasing. -/
@[expose] def IsPseudoCauchy.IsAlgebraicType (A : ValuationSubring K)
    {ι : Type v} [LinearOrder ι] (a : ι → K) : Prop :=
  ∃ P : K[X], P ≠ 0 ∧ ∃ ρ₀ : ι, ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ →
    A.valuation (P.eval (a σ)) < A.valuation (P.eval (a ρ))

/-- Definitional unfolding of `ValuationSubring.IsPseudoCauchy.IsAlgebraicType`. -/
theorem IsPseudoCauchy.isAlgebraicType_def (A : ValuationSubring K)
    {ι : Type v} [LinearOrder ι] (a : ι → K) : IsPseudoCauchy.IsAlgebraicType A a =
      (∃ P : K[X], P ≠ 0 ∧ ∃ ρ₀ : ι, ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ →
        A.valuation (P.eval (a σ)) < A.valuation (P.eval (a ρ))) := rfl

/-- Characterization of `ValuationSubring.IsPseudoCauchy.IsAlgebraicType`. -/
theorem IsPseudoCauchy.isAlgebraicType_iff {A : ValuationSubring K}
    {ι : Type v} [LinearOrder ι] {a : ι → K} : IsPseudoCauchy.IsAlgebraicType A a ↔
      ∃ P : K[X], P ≠ 0 ∧ ∃ ρ₀ : ι, ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ →
        A.valuation (P.eval (a σ)) < A.valuation (P.eval (a ρ)) := Iff.rfl

private lemma algebraMap_eval_eq_eval_map {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (P : F[X]) (x : F) :
    algebraMap F Ω (P.eval x) = (P.map (algebraMap F Ω)).eval (algebraMap F Ω x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma multiset_eval_dichotomy {Ω : Type*} [Field Ω] {B : ValuationSubring Ω}
    {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {b : ι → Ω} (hb : IsPseudoCauchy B b) (s : Multiset Ω) :
    ∃ ρ₀ : ι,
      (∀ r ∈ s, ¬ IsPseudoLimit B b r → ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
        B.valuation (b ρ - r) = B.valuation (b ρ₀ - r) ∧
          ∀ ⦃σ : ι⦄, ρ < σ → B.valuation (b σ - b ρ) < B.valuation (b ρ - r)) ∧
      (∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ → (∀ r ∈ s, ¬ IsPseudoLimit B b r) →
        B.valuation ((s.map fun r ↦ b ρ - r).prod) =
          B.valuation ((s.map fun r ↦ b ρ₀ - r).prod) ∧
        0 < B.valuation ((s.map fun r ↦ b ρ - r).prod)) ∧
      (∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ → (∃ r ∈ s, IsPseudoLimit B b r) →
        B.valuation ((s.map fun r ↦ b σ - r).prod) <
          B.valuation ((s.map fun r ↦ b ρ - r).prod)) := by
  classical
  have hchoice : ∀ r : Ω, ∃ ρ_r : ι, ¬ IsPseudoLimit B b r → ∀ ⦃ρ : ι⦄, ρ_r ≤ ρ →
      B.valuation (b ρ - r) = B.valuation (b ρ_r - r) ∧
        ∀ ⦃σ : ι⦄, ρ < σ → B.valuation (b σ - b ρ) < B.valuation (b ρ - r) := fun r ↦ by
    rcases hb.eventually_valuation_sub_const_or_isPseudoLimit r with ⟨ρ_r, hconst⟩ | hlim
    · refine ⟨ρ_r, fun _ ρ hρ ↦ ?_⟩; have h1 := hconst hρ
      rwa [← Valuation.map_neg, neg_sub, ← Valuation.map_neg (x := r - b ρ_r), neg_sub] at h1
    · exact ⟨Classical.arbitrary ι, fun hnot ↦ absurd hlim hnot⟩
  let fρ : Ω → ι := fun r ↦ Classical.choose (hchoice r)
  let t : Finset ι := insert (Classical.arbitrary ι) (s.toFinset.image fρ)
  let ρ_max : ι := t.max' (Finset.insert_nonempty _ _)
  have hfρ_le : ∀ r ∈ s, fρ r ≤ ρ_max := fun r hr ↦ Finset.le_max' t (fρ r)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem fρ (Multiset.mem_toFinset.mpr hr)))
  have hconst_r : ∀ r ∈ s, ¬ IsPseudoLimit B b r → ∀ ⦃ρ : ι⦄, ρ_max ≤ ρ →
      B.valuation (b ρ - r) = B.valuation (b ρ_max - r) ∧
        ∀ ⦃σ : ι⦄, ρ < σ → B.valuation (b σ - b ρ) < B.valuation (b ρ - r) :=
    fun r hr hnl ρ hρ ↦
      ⟨(Classical.choose_spec (hchoice r) hnl ((hfρ_le r hr).trans hρ)).1.trans
        (Classical.choose_spec (hchoice r) hnl (hfρ_le r hr)).1.symm,
       (Classical.choose_spec (hchoice r) hnl ((hfρ_le r hr).trans hρ)).2⟩
  refine ⟨ρ_max, hconst_r, fun ρ hρ hnone ↦ ?_, fun ρ σ hρ hρσ hsome ↦ ?_⟩
  · suffices ∀ u : Multiset Ω, (∀ r ∈ u, r ∈ s) →
        B.valuation ((u.map fun r ↦ b ρ - r).prod) =
          B.valuation ((u.map fun r ↦ b ρ_max - r).prod) ∧
        0 < B.valuation ((u.map fun r ↦ b ρ - r).prod) from this s fun _ h ↦ h
    intro u hu; induction u using Multiset.induction_on with
    | empty => simp
    | cons r u' ih =>
      have hr := hu r (Multiset.mem_cons_self r u')
      obtain ⟨heq', hpos'⟩ := ih fun w hw ↦ hu w (Multiset.mem_cons_of_mem hw)
      have hrc := hconst_r r hr (hnone r hr) hρ; obtain ⟨σ, hρσ⟩ := exists_gt ρ
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
      exact ⟨by rw [hrc.1, heq'], mul_pos ((hb.valuation_sub_pos hρσ).trans (hrc.2 hρσ)) hpos'⟩
  · suffices ∀ u : Multiset Ω, (∀ r ∈ u, r ∈ s) →
        B.valuation ((u.map fun r ↦ b σ - r).prod) ≤ B.valuation ((u.map fun r ↦ b ρ - r).prod) ∧
        0 < B.valuation ((u.map fun r ↦ b ρ - r).prod) ∧
        ((∃ r ∈ u, IsPseudoLimit B b r) → B.valuation ((u.map fun r ↦ b σ - r).prod) <
            B.valuation ((u.map fun r ↦ b ρ - r).prod)) from (this s fun _ h ↦ h).2.2 hsome
    intro u hu; induction u using Multiset.induction_on with
    | empty => exact ⟨le_rfl, by simp, fun ⟨_, hr, _⟩ ↦ (Multiset.notMem_zero _ hr).elim⟩
    | cons r u' ih =>
      have hr := hu r (Multiset.mem_cons_self r u')
      obtain ⟨hle', hpos', hlt'⟩ := ih fun w hw ↦ hu w (Multiset.mem_cons_of_mem hw)
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
      by_cases hrlim : IsPseudoLimit B b r
      · have hrlt : B.valuation (b σ - r) < B.valuation (b ρ - r) := by
          have := hrlim hρσ
          rwa [← Valuation.map_neg, neg_sub, ← Valuation.map_neg (x := r - b ρ), neg_sub] at this
        exact ⟨mul_le_mul' hrlt.le hle',
          mul_pos (lt_of_le_of_lt (zero_le (a := B.valuation (b σ - r))) hrlt) hpos', fun _ ↦
            (mul_le_mul' le_rfl hle').trans_lt (mul_lt_mul_of_pos_right hrlt hpos')⟩
      · have hrc := hconst_r r hr hrlim hρ
        have hrpos := (hb.valuation_sub_pos hρσ).trans (hrc.2 hρσ)
        rw [(hconst_r r hr hrlim (hρ.trans hρσ.le)).1.trans hrc.1.symm]
        refine ⟨mul_le_mul' le_rfl hle', mul_pos hrpos hpos', fun ⟨w, hw, hwlim⟩ ↦ ?_⟩
        rcases Multiset.mem_cons.mp hw with rfl | hw'
        · exact absurd hwlim hrlim
        · exact mul_lt_mul_of_pos_left (hlt' ⟨w, hw', hwlim⟩) hrpos

/-- **Eventual stabilization of polynomials along a pseudo-Cauchy sequence**: for every nonzero
polynomial `P : K[X]` and pseudo-Cauchy sequence `a : ι → K` (on a nonempty linear order with no
maximum), `A.valuation (P.eval (a ρ))` is either eventually constant or eventually strictly
decreasing. -/
theorem IsPseudoCauchy.eventually_valuation_eval_eq_or_strictAnti
    {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {P : K[X]} (hP : P ≠ 0) :
    (∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
      A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀))) ∨
    (∃ ρ₀ : ι, ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ →
      A.valuation (P.eval (a σ)) < A.valuation (P.eval (a ρ))) := by
  classical
  let Ω := AlgebraicClosure K; obtain ⟨B, hBA⟩ := ValuationSubring.exists_comap_eq (L := Ω) A
  let b : ι → Ω := algebraMap K Ω ∘ a; let PΩ : Ω[X] := P.map (algebraMap K Ω)
  have hsplits : PΩ.Splits := IsAlgClosed.splits PΩ
  have hlead_pos : 0 < B.valuation PΩ.leadingCoeff := zero_lt_iff.mpr
    (B.valuation.ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hP)))
  have heval : ∀ ρ : ι, B.valuation (algebraMap K Ω (P.eval (a ρ))) =
      B.valuation PΩ.leadingCoeff * B.valuation ((PΩ.roots.map fun r ↦ b ρ - r).prod) :=
    fun ρ ↦ by rw [algebraMap_eval_eq_eval_map, hsplits.eval_eq_prod_roots, map_mul]; rfl
  obtain ⟨ρ₀, -, hconst, hstrict⟩ := multiset_eval_dichotomy (ha.map hBA) PΩ.roots
  by_cases hlim : ∃ r ∈ PΩ.roots, IsPseudoLimit B b r
  · right; refine ⟨ρ₀, fun ρ σ hρ hρσ ↦ ?_⟩
    rw [valuation_lt_iff_of_comap_eq hBA, heval σ, heval ρ]
    exact mul_lt_mul_of_pos_left (hstrict hρ hρσ hlim) hlead_pos
  · left; push Not at hlim; refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    rw [valuation_eq_iff_of_comap_eq hBA, heval ρ, heval ρ₀, (hconst hρ hlim).1]

/-- A pseudo-Cauchy sequence on a nonempty linear order with no maximum has transcendental type
if and only if it does not have algebraic type. -/
theorem IsPseudoCauchy.isTranscendentalType_iff_not_isAlgebraicType
    {A : ValuationSubring K} {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) :
    IsPseudoCauchy.IsTranscendentalType A a ↔ ¬ IsPseudoCauchy.IsAlgebraicType A a :=
  ⟨fun htr ⟨P, hP, ρ₁, hstr⟩ ↦ by
      obtain ⟨ρ₀, hconst⟩ := htr P hP; obtain ⟨σ, hρσ⟩ := exists_gt (max ρ₀ ρ₁)
      have hlt := hstr (le_max_right ρ₀ ρ₁) hρσ
      rw [hconst (le_max_left ρ₀ ρ₁), hconst ((le_max_left ρ₀ ρ₁).trans hρσ.le)] at hlt
      exact lt_irrefl _ hlt,
   fun hnot P hP ↦ (ha.eventually_valuation_eval_eq_or_strictAnti hP).resolve_right
      fun hstr ↦ hnot ⟨P, hP, hstr⟩⟩

/-- **Valuation-and-residue stabilization at a pseudo-limit**: if `x ∈ L` is a pseudo-limit of
`algebraMap K L ∘ a` in `(L, B)` extending `(K, A)` and `A.valuation (P.eval (a ρ))` is eventually
constant for `P ≠ 0`, then eventually
`B.valuation (aeval x P -
  algebraMap K L (P.eval (a ρ))) < B.valuation (algebraMap K L (P.eval (a ρ)))`. -/
theorem IsPseudoCauchy.eventually_valuation_aeval_sub_lt_of_eventually_const
    {L : Type w} [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A)
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {x : L}
    (hx : IsPseudoLimit B (algebraMap K L ∘ a) x) {P : K[X]} (hP : P ≠ 0)
    (hconst : ∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
      A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀))) :
    ∃ ρ₁ : ι, ∀ ⦃ρ : ι⦄, ρ₁ ≤ ρ →
      B.valuation (Polynomial.aeval x P - algebraMap K L (P.eval (a ρ))) <
        B.valuation (algebraMap K L (P.eval (a ρ))) := by
  classical
  let Ω := AlgebraicClosure L; obtain ⟨BΩ, hBΩ⟩ := ValuationSubring.exists_comap_eq (L := Ω) B
  have hAΩ : BΩ.comap (algebraMap K Ω) = A := by
    rw [IsScalarTower.algebraMap_eq K L Ω, ← comap_comap, hBΩ, hBA]
  let b : ι → Ω := algebraMap K Ω ∘ a; have hb : IsPseudoCauchy BΩ b := ha.map hAΩ
  have hxΩ : IsPseudoLimit BΩ b (algebraMap L Ω x) := by
    have hcomp : algebraMap L Ω ∘ (algebraMap K L ∘ a) = b := by
      ext ρ; simp [b, IsScalarTower.algebraMap_apply K L Ω]
    simpa [hcomp] using hx.map hBΩ
  let PΩ : Ω[X] := P.map (algebraMap K Ω); have hPΩ_ne : PΩ ≠ 0 := Polynomial.map_ne_zero hP
  have hsplits : PΩ.Splits := IsAlgClosed.splits PΩ
  obtain ⟨ρ₁, hconst_r, hprod_const, hprod_strict⟩ := multiset_eval_dichotomy hb PΩ.roots
  have hno_lim : ∀ r ∈ PΩ.roots, ¬ IsPseudoLimit BΩ b r := fun r hr hrlim ↦ by
    obtain ⟨ρ₀, hPconst⟩ := hconst; obtain ⟨σ, hρσ⟩ := exists_gt (max ρ₀ ρ₁)
    have hlead_pos : 0 < BΩ.valuation PΩ.leadingCoeff :=
      zero_lt_iff.mpr (BΩ.valuation.ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPΩ_ne))
    have heval : ∀ τ : ι, BΩ.valuation (algebraMap K Ω (P.eval (a τ))) =
        BΩ.valuation PΩ.leadingCoeff * BΩ.valuation ((PΩ.roots.map fun r ↦ b τ - r).prod) :=
      fun τ ↦ by rw [algebraMap_eval_eq_eval_map, hsplits.eval_eq_prod_roots, map_mul]; rfl
    have hlt := mul_lt_mul_of_pos_left (hprod_strict (le_max_right ρ₀ ρ₁) hρσ ⟨r, hr, hrlim⟩)
      hlead_pos
    have hPe := (valuation_eq_iff_of_comap_eq hAΩ).mp
      ((hPconst ((le_max_left ρ₀ ρ₁).trans hρσ.le)).trans (hPconst (le_max_left ρ₀ ρ₁)).symm)
    rw [← heval σ, ← heval (max ρ₀ ρ₁), hPe] at hlt; exact lt_irrefl _ hlt
  refine ⟨ρ₁, fun ρ hρ ↦ ?_⟩
  rw [valuation_lt_iff_of_comap_eq hBΩ, _root_.map_sub (algebraMap L Ω),
    show algebraMap L Ω (algebraMap K L (P.eval (a ρ))) = PΩ.eval (b ρ) by
      rw [← IsScalarTower.algebraMap_apply K L Ω, algebraMap_eval_eq_eval_map]; rfl,
    show algebraMap L Ω (Polynomial.aeval x P) = PΩ.eval (algebraMap L Ω x) by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq K L Ω,
        ← Polynomial.eval_map]]
  have hPa_ne : PΩ.eval (b ρ) ≠ 0 := by
    rw [hsplits.eval_eq_prod_roots]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPΩ_ne)
      (BΩ.valuation.ne_zero_iff.mp (hprod_const hρ hno_lim).2.ne')
  let ratios : Multiset Ω := PΩ.roots.map fun r ↦ (algebraMap L Ω x - r) / (b ρ - r)
  have hprod_lt : BΩ.valuation (ratios.prod - 1) < 1 := by
    refine valuation_prod_sub_one_lt_one ratios fun u hu ↦ ?_
    rcases Multiset.mem_map.mp hu with ⟨r, hr, rfl⟩; obtain ⟨σ, hρσ⟩ := exists_gt ρ
    have hrc := (hconst_r r hr (hno_lim r hr) hρ).2 hρσ
    have hbr_pos := (hb.valuation_sub_pos hρσ).trans hrc
    have hbr_ne : b ρ - r ≠ 0 := BΩ.valuation.ne_zero_iff.mp hbr_pos.ne'
    rw [show (algebraMap L Ω x - r) / (b ρ - r) - 1 = (algebraMap L Ω x - b ρ) / (b ρ - r) by
      field_simp [hbr_ne]; ring, map_div₀, div_lt_one₀ hbr_pos]
    exact ((hb.isPseudoLimit_iff_valuation_sub_eq.mp hxΩ) hρσ).symm ▸ hrc
  have hdiv_eq : PΩ.eval (algebraMap L Ω x) / PΩ.eval (b ρ) = ratios.prod := by
    rw [hsplits.eval_eq_prod_roots (algebraMap L Ω x), hsplits.eval_eq_prod_roots (b ρ),
      mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hPΩ_ne)]
    suffices ∀ s : Multiset Ω, (s.map fun r ↦ algebraMap L Ω x - r).prod /
        (s.map fun r ↦ b ρ - r).prod = (s.map fun r ↦ (algebraMap L Ω x - r) / (b ρ - r)).prod
      from this PΩ.roots
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | cons r s' ih => simp only [Multiset.map_cons, Multiset.prod_cons, ← div_mul_div_comm, ih]
  rw [show PΩ.eval (algebraMap L Ω x) - PΩ.eval (b ρ) = (ratios.prod - 1) * PΩ.eval (b ρ) by
    rw [← hdiv_eq]; field_simp [hPa_ne], map_mul]
  simpa using mul_lt_mul_of_pos_right hprod_lt
    (zero_lt_iff.mpr (BΩ.valuation.ne_zero_iff.mpr hPa_ne))

/-- Under the hypotheses of `eventually_valuation_aeval_sub_lt_of_eventually_const`, eventually
`B.valuation (aeval x P) = B.valuation (algebraMap K L (P.eval (a ρ)))`. -/
theorem IsPseudoCauchy.eventually_valuation_aeval_eq_of_eventually_const
    {L : Type w} [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A)
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) {x : L}
    (hx : IsPseudoLimit B (algebraMap K L ∘ a) x) {P : K[X]} (hP : P ≠ 0)
    (hconst : ∃ ρ₀ : ι, ∀ ⦃ρ : ι⦄, ρ₀ ≤ ρ →
      A.valuation (P.eval (a ρ)) = A.valuation (P.eval (a ρ₀))) :
    ∃ ρ₁ : ι, ∀ ⦃ρ : ι⦄, ρ₁ ≤ ρ →
      B.valuation (Polynomial.aeval x P) = B.valuation (algebraMap K L (P.eval (a ρ))) := by
  obtain ⟨ρ₁, hlt⟩ := ha.eventually_valuation_aeval_sub_lt_of_eventually_const hBA hx hP hconst
  refine ⟨ρ₁, fun ρ hρ ↦ ?_⟩
  rw [show Polynomial.aeval x P =
      algebraMap K L (P.eval (a ρ)) + (Polynomial.aeval x P - algebraMap K L (P.eval (a ρ))) by
        ring, B.valuation.map_add_eq_of_lt_left (hlt hρ)]

/-- Every pseudo-limit `x ∈ L` of a transcendental-type pseudo-Cauchy sequence in `(K, A)` is
transcendental over `K`. -/
theorem IsPseudoCauchy.transcendental_of_isTranscendentalType
    {L : Type w} [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A)
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (htr : IsPseudoCauchy.IsTranscendentalType A a)
    {x : L} (hx : IsPseudoLimit B (algebraMap K L ∘ a) x) : Transcendental K x := by
  rintro ⟨P, hP, hPx⟩
  obtain ⟨ρ₁, hlt⟩ := ha.eventually_valuation_aeval_sub_lt_of_eventually_const hBA hx hP (htr P hP)
  have hs := hlt le_rfl; rw [hPx, zero_sub, Valuation.map_neg] at hs; exact lt_irrefl _ hs

/-- Value-group immediacy of a transcendental-type pseudo-limit extension `K(x) / K`. -/
theorem IsPseudoCauchy.exists_valuation_eq_of_isTranscendentalType
    {L : Type w} [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A)
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (htr : IsPseudoCauchy.IsTranscendentalType A a)
    {x : L} (hx : IsPseudoLimit B (algebraMap K L ∘ a) x)
    {z : L} (hz : z ∈ IntermediateField.adjoin K ({x} : Set L)) :
    ∃ c : K, B.valuation z = B.valuation (algebraMap K L c) := by
  obtain ⟨P, Q, hQx, rfl⟩ := exists_aeval_div_of_mem_adjoin hz
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  · have hQ : Q ≠ 0 := fun h0 ↦ hQx (by simp [h0])
    obtain ⟨ρ₁, h1⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hP (htr P hP)
    obtain ⟨ρ₂, h2⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hQ (htr Q hQ)
    exact ⟨P.eval (a (max ρ₁ ρ₂)) / Q.eval (a (max ρ₁ ρ₂)), by
      rw [map_div₀, map_div₀, map_div₀, h1 (le_max_left _ _), h2 (le_max_right _ _)]⟩

/-- Residue-field immediacy of a transcendental-type pseudo-limit extension `K(x) / K`. -/
theorem IsPseudoCauchy.exists_residue_eq_of_isTranscendentalType
    {L : Type w} [Field L] [Algebra K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (htr : IsPseudoCauchy.IsTranscendentalType A a)
    {x : L} (hx : IsPseudoLimit B (algebraMap K L ∘ a) x)
    {z : L} (hz : z ∈ IntermediateField.adjoin K ({x} : Set L)) (hzB : z ∈ B) :
    ∃ c : K, c ∈ A ∧ B.valuation (z - algebraMap K L c) < 1 := by
  by_cases hz_lt : B.valuation z < 1; · exact ⟨0, A.zero_mem, by simpa using hz_lt⟩
  have hz_eq1 : B.valuation z = 1 :=
    le_antisymm ((B.valuation_le_one_iff z).mpr hzB) (not_lt.mp hz_lt)
  obtain ⟨P, Q, hQx, hz_div⟩ := exists_aeval_div_of_mem_adjoin hz
  have hP : P ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hz_div; simp [hz_div] at hz_eq1
  have hQ : Q ≠ 0 := fun h0 ↦ hQx (by simp [h0])
  obtain ⟨ρ₁, hPs⟩ := ha.eventually_valuation_aeval_sub_lt_of_eventually_const hBA hx hP (htr P hP)
  obtain ⟨ρ₂, hQs⟩ := ha.eventually_valuation_aeval_sub_lt_of_eventually_const hBA hx hQ (htr Q hQ)
  obtain ⟨ρ₃, hPv⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hP (htr P hP)
  obtain ⟨ρ₄, hQv⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hQ (htr Q hQ)
  let ρ := max (max ρ₁ ρ₂) (max ρ₃ ρ₄)
  have h1 := hPs (ρ := ρ) ((le_max_left ρ₁ ρ₂).trans (le_max_left (max ρ₁ ρ₂) (max ρ₃ ρ₄)))
  have h2 := hQs (ρ := ρ) ((le_max_right ρ₁ ρ₂).trans (le_max_left (max ρ₁ ρ₂) (max ρ₃ ρ₄)))
  have h3 := hPv (ρ := ρ) ((le_max_left ρ₃ ρ₄).trans (le_max_right (max ρ₁ ρ₂) (max ρ₃ ρ₄)))
  have h4 := hQv (ρ := ρ) ((le_max_right ρ₃ ρ₄).trans (le_max_right (max ρ₁ ρ₂) (max ρ₃ ρ₄)))
  let c : K := P.eval (a ρ) / Q.eval (a ρ)
  have hval_c : B.valuation (algebraMap K L c) = 1 := by
    rw [map_div₀, map_div₀, ← h3, ← h4, ← map_div₀, ← hz_div, hz_eq1]
  have hQa_ne : algebraMap K L (Q.eval (a ρ)) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at h4; exact hQx (B.valuation.zero_iff.mp h4)
  have hPa_eq_Qa : B.valuation (algebraMap K L (P.eval (a ρ))) =
      B.valuation (algebraMap K L (Q.eval (a ρ))) := by
    rw [← h3, ← h4]
    exact (div_eq_one_iff_eq (B.valuation.ne_zero_iff.mpr hQx)).mp
      (by rw [← map_div₀, ← hz_div, hz_eq1])
  refine ⟨c, by rw [← hBA, mem_comap, ← B.valuation_le_one_iff, hval_c], ?_⟩
  have hQa_pos := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hQa_ne)
  rw [show z - algebraMap K L c =
      ((Polynomial.aeval x P - algebraMap K L (P.eval (a ρ))) * algebraMap K L (Q.eval (a ρ)) -
        algebraMap K L (P.eval (a ρ)) * (Polynomial.aeval x Q - algebraMap K L (Q.eval (a ρ)))) /
        (Polynomial.aeval x Q * algebraMap K L (Q.eval (a ρ))) by
      rw [hz_div, show algebraMap K L c = algebraMap K L (P.eval (a ρ)) /
        algebraMap K L (Q.eval (a ρ)) from map_div₀ _ _ _]; field_simp [hQx, hQa_ne]; ring,
    map_div₀, div_lt_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr
      (mul_ne_zero hQx hQa_ne))), map_mul, h4]
  refine (B.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact (mul_lt_mul_of_pos_right h1 hQa_pos).trans_eq (by rw [hPa_eq_Qa])
  · rw [map_mul, hPa_eq_Qa]; exact mul_lt_mul_of_pos_left h2 hQa_pos

/-- **Transcendental-type uniqueness**: if `f : (K, A) ≃ (K', A')`, `a : ι → K` has transcendental
type, `x ∈ L` is a pseudo-limit of `a`, and `y ∈ L'` is a pseudo-limit of `f ∘ a`, then `f`
extends to a valued-field isomorphism `K(x) ≃ K'(y)` sending `x ↦ y`. -/
theorem IsPseudoCauchy.exists_ringEquiv_adjoin_of_isTranscendentalType
    {K' L L' : Type*} [Field K'] [Field L] [Field L'] [Algebra K L] [Algebra K' L']
    {A : ValuationSubring K} {A' : ValuationSubring K'}
    {B : ValuationSubring L} {B' : ValuationSubring L'}
    (hBA : B.comap (algebraMap K L) = A) (hB'A' : B'.comap (algebraMap K' L') = A')
    (f : K ≃+* K') (hf : A'.comap f.toRingHom = A) {ι : Type*} [LinearOrder ι] [NoMaxOrder ι]
    [Nonempty ι] {a : ι → K} (ha : IsPseudoCauchy A a)
    (htr : IsPseudoCauchy.IsTranscendentalType A a)
    {x : L} (hx : IsPseudoLimit B (algebraMap K L ∘ a) x)
    {y : L'} (hy : IsPseudoLimit B' (algebraMap K' L' ∘ (f ∘ a)) y) :
    ∃ g : IntermediateField.adjoin K ({x} : Set L) ≃+*
        IntermediateField.adjoin K' ({y} : Set L'),
      (∀ c : K, (g ⟨algebraMap K L c, IntermediateField.algebraMap_mem _ c⟩ : L') =
        algebraMap K' L' (f c)) ∧
      (g ⟨x, IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)⟩ : L') = y ∧
      (∀ z : IntermediateField.adjoin K ({x} : Set L), (z : L) ∈ B ↔ (g z : L') ∈ B') := by
  have ha' : IsPseudoCauchy A' (f ∘ a) := ha.map hf
  have htr' : IsPseudoCauchy.IsTranscendentalType A' (f ∘ a) := fun P' hP' ↦ by
    obtain ⟨ρ₀, hconst⟩ := htr (P'.map f.symm.toRingHom) (Polynomial.map_ne_zero hP')
    refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    have hmap : ∀ τ, f.toRingHom ((P'.map f.symm.toRingHom).eval (a τ)) = P'.eval (f (a τ)) :=
      fun τ ↦ by rw [Polynomial.eval_map, Polynomial.hom_eval₂]; simp
    change A'.valuation (P'.eval (f (a ρ))) = A'.valuation (P'.eval (f (a ρ₀)))
    rw [← hmap ρ, ← hmap ρ₀, ← valuation_eq_iff_of_comap_eq hf]; exact hconst hρ
  refine exists_ringEquiv_adjoin_of_aeval_le_iff f
    (ha.transcendental_of_isTranscendentalType hBA htr hx)
    (ha'.transcendental_of_isTranscendentalType hB'A' htr' hy) fun P Q hP0 hQ0 ↦ ?_
  have hPf0 := Polynomial.map_ne_zero (f := f.toRingHom) hP0
  have hQf0 := Polynomial.map_ne_zero (f := f.toRingHom) hQ0
  obtain ⟨ρ₁, h1⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hP0 (htr P hP0)
  obtain ⟨ρ₂, h2⟩ := ha.eventually_valuation_aeval_eq_of_eventually_const hBA hx hQ0 (htr Q hQ0)
  obtain ⟨ρ₃, h3⟩ :=
    ha'.eventually_valuation_aeval_eq_of_eventually_const hB'A' hy hPf0 (htr' _ hPf0)
  obtain ⟨ρ₄, h4⟩ :=
    ha'.eventually_valuation_aeval_eq_of_eventually_const hB'A' hy hQf0 (htr' _ hQf0)
  let ρ := max (max ρ₁ ρ₂) (max ρ₃ ρ₄)
  have hρ₁ : ρ₁ ≤ ρ := (le_max_left ρ₁ ρ₂).trans (le_max_left (max ρ₁ ρ₂) (max ρ₃ ρ₄))
  have hρ₂ : ρ₂ ≤ ρ := (le_max_right ρ₁ ρ₂).trans (le_max_left (max ρ₁ ρ₂) (max ρ₃ ρ₄))
  have hρ₃ : ρ₃ ≤ ρ := (le_max_left ρ₃ ρ₄).trans (le_max_right (max ρ₁ ρ₂) (max ρ₃ ρ₄))
  have hρ₄ : ρ₄ ≤ ρ := (le_max_right ρ₃ ρ₄).trans (le_max_right (max ρ₁ ρ₂) (max ρ₃ ρ₄))
  rw [h1 hρ₁, h2 hρ₂, h3 hρ₃, h4 hρ₄,
    ← valuation_le_iff_of_comap_eq hBA, ← valuation_le_iff_of_comap_eq hB'A']
  have hmap : ∀ R : K[X], (R.map f.toRingHom).eval (f (a ρ)) = f.toRingHom (R.eval (a ρ)) :=
    fun R ↦ by change (R.map f.toRingHom).eval (f.toRingHom (a ρ)) = _; rw [Polynomial.eval_map,
      Polynomial.eval₂_at_apply]
  change A.valuation (P.eval (a ρ)) ≤ A.valuation (Q.eval (a ρ)) ↔
    A'.valuation ((P.map f.toRingHom).eval (f (a ρ))) ≤
      A'.valuation ((Q.map f.toRingHom).eval (f (a ρ)))
  rw [hmap P, hmap Q, ← valuation_le_iff_of_comap_eq hf]

/-- **Kaplansky's Theorem (Defectless Henselian ⇒ Algebraically Maximal)**:
in a Henselian, defectless valued field `(K, A)`, every pseudo-Cauchy sequence with no
pseudo-limit in `K` has transcendental type. -/
theorem IsPseudoCauchy.isTranscendentalType_of_no_pseudoLimit_of_isDefectless
    {A : ValuationSubring K} [HenselianLocalRing A] (hdef : A.IsDefectless)
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (hnolim : ∀ c : K, ¬ IsPseudoLimit A a c) :
    IsPseudoCauchy.IsTranscendentalType A a := by
  classical
  rw [ha.isTranscendentalType_iff_not_isAlgebraicType]; intro ⟨P₀, hP₀, hP₀str⟩
  have hex : ∃ n : ℕ, ∃ P : K[X], P ≠ 0 ∧ P.natDegree = n ∧ ∃ ρ₀ : ι,
      ∀ ⦃ρ σ : ι⦄, ρ₀ ≤ ρ → ρ < σ → A.valuation (P.eval (a σ)) < A.valuation (P.eval (a ρ)) :=
    ⟨P₀.natDegree, P₀, hP₀, rfl, hP₀str⟩
  let d := Nat.find hex; obtain ⟨P, hP, hPdeg, ρ₀, hPstr⟩ := Nat.find_spec hex
  have hmin : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < d → ∃ ρ₁ : ι, ∀ ⦃ρ : ι⦄, ρ₁ ≤ ρ →
      A.valuation (Q.eval (a ρ)) = A.valuation (Q.eval (a ρ₁)) := fun Q hQ hQd ↦
    (ha.eventually_valuation_eval_eq_or_strictAnti hQ).resolve_right
      fun hstr ↦ Nat.find_min hex hQd ⟨Q, hQ, rfl, hstr⟩
  have hd_gt_one : 1 < d := by
    by_contra hle; rcases show d = 0 ∨ d = 1 by omega with hd0 | hd1
    · obtain ⟨σ, hσ⟩ := exists_gt ρ₀; have hlt := hPstr le_rfl hσ
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hPdeg.trans hd0)] at hlt; simp at hlt
    · have hPdeg1 : P.natDegree = 1 := hPdeg.trans hd1
      let lc := P.leadingCoeff; let c0 := P.coeff 0; let r := -c0 / lc
      have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hPform : ∀ t : K, P.eval t = lc * (t - r) := fun t ↦ by
        have h1 : P = Polynomial.C lc * Polynomial.X + Polynomial.C c0 := by
          ext k; rcases k with _ | _ | k
          · simp [c0]
          · simp [lc, Polynomial.leadingCoeff, hPdeg1]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < k + 2 by omega)]
        rw [h1]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r, sub_eq_add_neg, neg_div, neg_neg, mul_add, mul_div_cancel₀ _ hlc]
      refine hnolim r ((ha.isPseudoLimit_iff_eventually).mpr ⟨ρ₀, fun ρ σ hρ hρσ ↦ ?_⟩)
      have hlt := hPstr hρ hρσ; rw [hPform (a σ), hPform (a ρ), map_mul, map_mul] at hlt
      have hlt' := lt_of_mul_lt_mul_left hlt (zero_le (a := A.valuation lc))
      rwa [← Valuation.map_neg, neg_sub, ← Valuation.map_neg (x := a ρ - r), neg_sub] at hlt'
  have hPirr : Irreducible P :=
    ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun Q R hPQR ↦ by
      by_contra hboth; push Not at hboth
      have hQ0 : Q ≠ 0 := fun h0 ↦ hP (by simp [hPQR, h0])
      have hR0 : R ≠ 0 := fun h0 ↦ hP (by simp [hPQR, h0])
      have hQd0 : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hboth.1
        (Polynomial.isUnit_iff_degree_eq_zero.mpr ((Polynomial.degree_eq_natDegree hQ0).trans
          (by simp [h0])))
      have hRd0 : 0 < R.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hboth.2
        (Polynomial.isUnit_iff_degree_eq_zero.mpr ((Polynomial.degree_eq_natDegree hR0).trans
          (by simp [h0])))
      have hsum : Q.natDegree + R.natDegree = d := by
        dsimp only [d]; rw [← hPdeg, hPQR, Polynomial.natDegree_mul hQ0 hR0]
      obtain ⟨ρ₁, hQc⟩ := hmin Q hQ0 (by omega); obtain ⟨ρ₂, hRc⟩ := hmin R hR0 (by omega)
      obtain ⟨σ, hρσ⟩ := exists_gt (max ρ₀ (max ρ₁ ρ₂)); have hlt := hPstr (le_max_left _ _) hρσ
      rw [hPQR, Polynomial.eval_mul, Polynomial.eval_mul, map_mul, map_mul,
        (hQc ((le_max_left ρ₁ ρ₂).trans ((le_max_right _ _).trans hρσ.le))).trans
          (hQc ((le_max_left ρ₁ ρ₂).trans (le_max_right _ _))).symm,
        (hRc ((le_max_right ρ₁ ρ₂).trans ((le_max_right _ _).trans hρσ.le))).trans
          (hRc ((le_max_right ρ₁ ρ₂).trans (le_max_right _ _))).symm] at hlt
      exact lt_irrefl _ hlt⟩
  let Ω := AlgebraicClosure K; obtain ⟨BΩ, hBΩA⟩ := ValuationSubring.exists_comap_eq (L := Ω) A
  let b : ι → Ω := algebraMap K Ω ∘ a; let PΩ : Ω[X] := P.map (algebraMap K Ω)
  have hsplits : PΩ.Splits := IsAlgClosed.splits PΩ
  obtain ⟨ρ₁, -, hprod_const, -⟩ := multiset_eval_dichotomy (ha.map hBΩA) PΩ.roots
  have hex_root : ∃ α ∈ PΩ.roots, IsPseudoLimit BΩ b α := by
    by_contra hnone; push Not at hnone; obtain ⟨σ, hρσ⟩ := exists_gt (max ρ₀ ρ₁)
    have hlt := (valuation_lt_iff_of_comap_eq hBΩA).mp (hPstr (le_max_left _ _) hρσ)
    have heval : ∀ τ, BΩ.valuation (algebraMap K Ω (P.eval (a τ))) =
        BΩ.valuation PΩ.leadingCoeff * BΩ.valuation ((PΩ.roots.map fun r ↦ b τ - r).prod) :=
      fun τ ↦ by rw [algebraMap_eval_eq_eval_map, hsplits.eval_eq_prod_roots, map_mul]; rfl
    rw [heval σ, heval (max ρ₀ ρ₁), (hprod_const (le_max_right _ _) hnone).1,
      (hprod_const ((le_max_right _ _).trans hρσ.le) hnone).1] at hlt; exact lt_irrefl _ hlt
  obtain ⟨α, hα_mem, hα_lim⟩ := hex_root
  have hα_root : Polynomial.aeval α P = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hP)).mp hα_mem
  have _ : Fact (Irreducible P) := ⟨hPirr⟩; let L := AdjoinRoot P
  have _ : FiniteDimensional K L := Module.Finite.of_basis (AdjoinRoot.powerBasis hP).basis
  let emb : L →ₐ[K] Ω := AdjoinRoot.liftAlgHom P (Algebra.ofId K Ω) α hα_root
  let B : ValuationSubring L := A.algebraicExtension L
  have hB_eq : BΩ.comap emb.toRingHom = B := ValuationSubring.eq_of_comap_eq A
    (by rw [comap_comap, show emb.toRingHom.comp (algebraMap K L) = algebraMap K Ω by
      ext c; exact emb.commutes c]; exact hBΩA) (A.comap_algebraicExtension (L := L))
  have hroot_lim : IsPseudoLimit B (algebraMap K L ∘ a) (AdjoinRoot.root P) := fun ρ σ hρσ ↦ by
    change B.valuation (AdjoinRoot.root P - algebraMap K L (a σ)) <
      B.valuation (AdjoinRoot.root P - algebraMap K L (a ρ))
    rw [valuation_lt_iff_of_comap_eq hB_eq, _root_.map_sub emb.toRingHom,
      _root_.map_sub emb.toRingHom,
      show emb.toRingHom (AdjoinRoot.root P) = α from AdjoinRoot.liftAlgHom_root ..]
    have h2 : ∀ τ, emb.toRingHom (algebraMap K L (a τ)) = b τ := fun τ ↦ emb.commutes (a τ)
    rw [h2 σ, h2 ρ]; exact hα_lim hρσ
  have hBA : B.comap (algebraMap K L) = A := A.comap_algebraicExtension
  have hrepr : ∀ x : L, x ≠ 0 → ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree < d ∧
      x = Polynomial.aeval (AdjoinRoot.root P) Q := fun x hx0 ↦ by
    obtain ⟨Q₀, rfl⟩ := AdjoinRoot.mk_surjective x; let Q := Q₀ % P
    have hQeq : AdjoinRoot.mk P Q₀ = Polynomial.aeval (AdjoinRoot.root P) Q := by
      rw [AdjoinRoot.aeval_eq]; conv_lhs => rw [← EuclideanDomain.div_add_mod Q₀ P]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add]
    have hQ0 : Q ≠ 0 := fun h0 ↦ hx0 (hQeq.trans (by simp [h0]))
    have hlt := Polynomial.degree_mod_lt Q₀ hP
    rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hP, Nat.cast_lt] at hlt
    exact ⟨Q, hQ0, by omega, hQeq⟩
  have he1 : A.ramificationIndex B = 1 := by
    rw [A.ramificationIndex_eq_one_iff]; ext g; simp only [Subgroup.mem_top, iff_true]
    obtain ⟨x, hx⟩ := B.valuation_surjective (g : B.ValueGroup)
    have hx0 : x ≠ 0 := by rintro rfl; exact g.ne_zero (by simpa using hx.symm)
    obtain ⟨Q, hQ0, hQd, rfl⟩ := hrepr x hx0
    obtain ⟨ρ₂, hQval⟩ :=
      ha.eventually_valuation_aeval_eq_of_eventually_const hBA hroot_lim hQ0 (hmin Q hQ0 hQd)
    rw [mem_valueGroupSubgroup_iff]
    exact ⟨Q.eval (a ρ₂), fun h0 ↦ hx0 (B.valuation.zero_iff.mp (by rw [hQval le_rfl, h0]; simp)),
      by rw [← hQval le_rfl, hx]⟩
  have hf1 : A.residueDegree B = 1 := by
    have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
      A.finiteDimensional_residueField B
    rw [A.residueDegree_eq_one_iff_surjective]; intro r; obtain ⟨b₀, rfl⟩ := residue_surjective r
    by_cases hbmax : b₀ ∈ maximalIdeal B
    · exact ⟨0, by rw [map_zero, (residue_eq_zero_iff _).mpr hbmax]⟩
    · have hb_val1 : B.valuation (b₀ : L) = 1 := le_antisymm ((B.valuation_le_one_iff _).mpr b₀.2)
        (not_lt.mp fun hlt ↦ hbmax (coe_mem_nonunits_iff.mp ((B.mem_nonunits_iff).mpr hlt)))
      obtain ⟨Q, hQ0, hQd, hbQ⟩ := hrepr (b₀ : L) fun h0 ↦ by simp [h0] at hb_val1
      obtain ⟨ρ₂, hQsub⟩ :=
        ha.eventually_valuation_aeval_sub_lt_of_eventually_const hBA hroot_lim hQ0 (hmin Q hQ0 hQd)
      obtain ⟨ρ₃, hQval⟩ :=
        ha.eventually_valuation_aeval_eq_of_eventually_const hBA hroot_lim hQ0 (hmin Q hQ0 hQd)
      have hval_c : B.valuation (algebraMap K L (Q.eval (a (max ρ₂ ρ₃)))) = 1 := by
        rw [← hQval (le_max_right _ _), ← hbQ, hb_val1]
      refine ⟨residue A ⟨Q.eval (a (max ρ₂ ρ₃)),
        by rw [← hBA, mem_comap, ← B.valuation_le_one_iff, hval_c]⟩, ?_⟩
      rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        ← coe_mem_nonunits_iff]
      change (algebraMap K L (Q.eval (a (max ρ₂ ρ₃))) - (b₀ : L)) ∈ B.nonunits
      rw [B.mem_nonunits_iff, ← Valuation.map_neg, neg_sub, hbQ]
      exact (hQsub (le_max_left _ _)).trans_eq hval_c
  have hprod := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq A).mp hdef L
  rw [he1, hf1, one_mul, (AdjoinRoot.powerBasis hP).finrank, AdjoinRoot.powerBasis_dim, hPdeg]
    at hprod; omega

/-- In a Henselian valued field `(K, A)` with residue characteristic zero, every pseudo-Cauchy
sequence with no pseudo-limit in `K` has transcendental type. -/
theorem IsPseudoCauchy.isTranscendentalType_of_no_pseudoLimit_of_charZero_residueField
    {A : ValuationSubring K} [HenselianLocalRing A] [CharZero (ResidueField A)]
    {ι : Type v} [LinearOrder ι] [NoMaxOrder ι] [Nonempty ι]
    {a : ι → K} (ha : IsPseudoCauchy A a) (hnolim : ∀ c : K, ¬ IsPseudoLimit A a c) :
    IsPseudoCauchy.IsTranscendentalType A a :=
  ha.isTranscendentalType_of_no_pseudoLimit_of_isDefectless
    (isDefectless_of_charZero_residueField A) hnolim

end PolynomialStabilization

/-! ### 4. Gauss Valuations (Residue-Transcendental and Value-Group Monomial) -/

section GaussValuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- **Residue-transcendental Gauss valuation**: if `B.comap (algebraMap K L) = A`, `t ∈ B`, and
`residue B ⟨t, ht⟩` is transcendental over `ResidueField A` (via `residueMapOfComap hBA`), then
`B.valuation (aeval t P) = P.support.sup (fun i ↦ B.valuation (algebraMap K L (P.coeff i)))`. -/
theorem valuation_aeval_eq_sup_of_residue_transcendental
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {t : L} (ht : t ∈ B)
    (htr : ∀ Q : (ResidueField A)[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap hBA) (residue B ⟨t, ht⟩) ≠ 0) (P : K[X]) :
    B.valuation (Polynomial.aeval t P) =
      P.support.sup (fun i ↦ B.valuation (algebraMap K L (P.coeff i))) := by
  classical
  by_cases hP : P = 0; · subst hP; simp; rfl
  obtain ⟨j₀, hj₀, hmax⟩ := P.support.exists_max_image
    (fun i ↦ B.valuation (algebraMap K L (P.coeff i))) (Polynomial.support_nonempty.mpr hP)
  rw [le_antisymm (Finset.sup_le hmax)
    (Finset.le_sup (f := fun i ↦ B.valuation (algebraMap K L (P.coeff i))) hj₀)]
  have hc0 := Polynomial.mem_support_iff.mp hj₀
  have hc0L : algebraMap K L (P.coeff j₀) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have hle : B.valuation (Polynomial.aeval t P) ≤ B.valuation (algebraMap K L (P.coeff j₀)) := by
    rw [Polynomial.aeval_eq_sum_range]; refine B.valuation.map_sum_le fun i _ ↦ ?_
    by_cases hic : P.coeff i = 0; · simp [hic]
    rw [Algebra.smul_def, map_mul, map_pow]
    exact (mul_le_mul' le_rfl (pow_le_one' ((B.valuation_le_one_iff t).mpr ht) i)).trans
      (by simpa using hmax i (Polynomial.mem_support_iff.mpr hic))
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  let Q : K[X] := Polynomial.C (P.coeff j₀)⁻¹ * P
  have hQ_mem : ∀ i : ℕ, Q.coeff i ∈ A := fun i ↦ by
    rw [Polynomial.coeff_C_mul, ← hBA, mem_comap, ← B.valuation_le_one_iff, map_mul, map_mul,
      map_inv₀, map_inv₀]
    by_cases hic : P.coeff i = 0; · simp [hic]
    rw [inv_mul_le_iff₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hc0L)), mul_one]
    exact hmax i (Polynomial.mem_support_iff.mpr hic)
  let Qbar : (ResidueField A)[X] :=
    ∑ i ∈ P.support, Polynomial.C (residue A ⟨Q.coeff i, hQ_mem i⟩) * Polynomial.X ^ i
  have hQbar_ne : Qbar ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : (ResidueField A)[X] ↦ R.coeff j₀) h0
    simp only [Qbar, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j₀ (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun hm ↦ absurd hj₀ hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show (⟨Q.coeff j₀, hQ_mem j₀⟩ : A) = 1 from Subtype.ext
        (show Q.coeff j₀ = 1 by rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc0]), map_one] at hc
    exact one_ne_zero hc
  refine htr Qbar hQbar_ne ?_
  have hQa_lt : B.valuation (Polynomial.aeval t Q) < 1 := by
    rw [map_mul, Polynomial.aeval_C, map_mul, map_inv₀, map_inv₀]
    rwa [inv_mul_lt_iff₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hc0L)), mul_one]
  have hQa_mem : Polynomial.aeval t Q ∈ B := (B.valuation_le_one_iff _).mp hQa_lt.le
  have hres0 : residue B ⟨Polynomial.aeval t Q, hQa_mem⟩ = 0 := by
    rw [residue_eq_zero_iff, ← coe_mem_nonunits_iff]; exact (B.mem_nonunits_iff).mpr hQa_lt
  have hsum : (⟨Polynomial.aeval t Q, hQa_mem⟩ : B) =
      ∑ i ∈ P.support, (⟨algebraMap K L (Q.coeff i),
        by rw [← hBA] at hQ_mem; exact hQ_mem i⟩ : B) * (⟨t, ht⟩ : B) ^ i := by
    apply Subtype.ext; push_cast
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
    · rw [Polynomial.mem_support_iff] at hi ⊢
      exact fun h0 ↦ hi (by rw [Polynomial.coeff_C_mul, h0, mul_zero])
    · rw [Polynomial.mem_support_iff] at hi; push Not at hi; simp [hi]
  rw [← hres0, hsum, map_sum]
  change Polynomial.eval₂RingHom (residueMapOfComap hBA) (residue B ⟨t, ht⟩) Qbar = _
  simp only [Qbar, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, residueMapOfComap_residue]

/-- If `residue B ⟨t, ht⟩` is transcendental over `ResidueField A`, then `t` is transcendental
over `K`. -/
theorem transcendental_of_residue_transcendental
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {t : L} (ht : t ∈ B)
    (htr : ∀ Q : (ResidueField A)[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap hBA) (residue B ⟨t, ht⟩) ≠ 0) : Transcendental K t := by
  rintro ⟨P, hP, hPt⟩
  have hsup := valuation_aeval_eq_sup_of_residue_transcendental hBA ht htr P
  rw [hPt, map_zero] at hsup; obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
  exact Polynomial.mem_support_iff.mp hi ((map_eq_zero_iff (algebraMap K L)
    (algebraMap K L).injective).mp (B.valuation.zero_iff.mp (le_antisymm (hsup ▸ Finset.le_sup
      (f := fun k ↦ B.valuation (algebraMap K L (P.coeff k))) hi) (zero_le (a := _)))))

/-- Every element of a residue-transcendental extension `K(t)` has the same valuation as some
element of `K`. -/
theorem exists_valuation_eq_of_residue_transcendental
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {t : L} (ht : t ∈ B)
    (htr : ∀ Q : (ResidueField A)[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap hBA) (residue B ⟨t, ht⟩) ≠ 0)
    {z : L} (hz : z ∈ IntermediateField.adjoin K ({t} : Set L)) :
    ∃ c : K, B.valuation z = B.valuation (algebraMap K L c) := by
  classical
  obtain ⟨P, Q, hQt, rfl⟩ := exists_aeval_div_of_mem_adjoin hz
  by_cases hP : P = 0; · exact ⟨0, by simp [hP]⟩
  have hQ : Q ≠ 0 := fun h0 ↦ hQt (by simp [h0])
  obtain ⟨i, hi, hmaxi⟩ := P.support.exists_max_image
    (fun k ↦ B.valuation (algebraMap K L (P.coeff k))) (Polynomial.support_nonempty.mpr hP)
  obtain ⟨j, hj, hmaxj⟩ := Q.support.exists_max_image
    (fun k ↦ B.valuation (algebraMap K L (Q.coeff k))) (Polynomial.support_nonempty.mpr hQ)
  exact ⟨P.coeff i / Q.coeff j, by
    rw [map_div₀, map_div₀, map_div₀,
      valuation_aeval_eq_sup_of_residue_transcendental hBA ht htr P,
      valuation_aeval_eq_sup_of_residue_transcendental hBA ht htr Q,
      le_antisymm (Finset.sup_le hmaxi)
        (Finset.le_sup (f := fun k ↦ B.valuation (algebraMap K L (P.coeff k))) hi),
      le_antisymm (Finset.sup_le hmaxj)
        (Finset.le_sup (f := fun k ↦ B.valuation (algebraMap K L (Q.coeff k))) hj)]⟩

/-- **Uniqueness of residue-transcendental Gauss extensions**: given `f : (K, A) ≃ (K', A')` and
elements `t ∈ B`, `t' ∈ B'` whose residues are transcendental over `k_A` and `k_{A'}`, `f` extends
to a valued-field isomorphism `K(t) ≃ K'(t')` sending `t ↦ t'`. -/
theorem exists_ringEquiv_adjoin_of_residue_transcendental
    {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    {A : ValuationSubring K} {A' : ValuationSubring K'}
    {B : ValuationSubring L} {B' : ValuationSubring L'}
    (hBA : B.comap (algebraMap K L) = A) (hB'A' : B'.comap (algebraMap K' L') = A')
    (f : K ≃+* K') (hf : A'.comap f.toRingHom = A) {t : L} (ht : t ∈ B)
    (htr : ∀ Q : (ResidueField A)[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap hBA) (residue B ⟨t, ht⟩) ≠ 0)
    {t' : L'} (ht' : t' ∈ B')
    (htr' : ∀ Q : (ResidueField A')[X], Q ≠ 0 →
      Q.eval₂ (residueMapOfComap hB'A') (residue B' ⟨t', ht'⟩) ≠ 0) :
    ∃ g : IntermediateField.adjoin K ({t} : Set L) ≃+*
        IntermediateField.adjoin K' ({t'} : Set L'),
      (∀ c : K, (g ⟨algebraMap K L c, IntermediateField.algebraMap_mem _ c⟩ : L') =
        algebraMap K' L' (f c)) ∧
      (g ⟨t, IntermediateField.subset_adjoin K ({t} : Set L) (Set.mem_singleton t)⟩ : L') = t' ∧
      (∀ z : IntermediateField.adjoin K ({t} : Set L), (z : L) ∈ B ↔ (g z : L') ∈ B') := by
  classical
  refine exists_ringEquiv_adjoin_of_aeval_le_iff f
    (transcendental_of_residue_transcendental hBA ht htr)
    (transcendental_of_residue_transcendental hB'A' ht' htr') fun P Q hP0 hQ0 ↦ ?_
  have hmax_eval : ∀ R : K[X], R ≠ 0 → ∃ k ∈ R.support,
      B.valuation (Polynomial.aeval t R) = B.valuation (algebraMap K L (R.coeff k)) ∧
      B'.valuation (Polynomial.aeval t' (R.map f.toRingHom)) =
        B'.valuation (algebraMap K' L' (f (R.coeff k))) := fun R hR ↦ by
    obtain ⟨k, hk, hmax⟩ := R.support.exists_max_image
      (fun i ↦ A.valuation (R.coeff i)) (Polynomial.support_nonempty.mpr hR)
    refine ⟨k, hk, ?_, ?_⟩
    · rw [valuation_aeval_eq_sup_of_residue_transcendental hBA ht htr R]
      exact le_antisymm (Finset.sup_le fun i hi ↦ (valuation_le_iff_of_comap_eq hBA).mp (hmax i hi))
        (Finset.le_sup (f := fun i ↦ B.valuation (algebraMap K L (R.coeff i))) hk)
    · rw [valuation_aeval_eq_sup_of_residue_transcendental hB'A' ht' htr' (R.map f.toRingHom),
        Polynomial.support_map_of_injective R f.injective]
      refine le_antisymm (Finset.sup_le fun i hi ↦ by
        rw [Polynomial.coeff_map, ← valuation_le_iff_of_comap_eq hB'A']
        exact (valuation_le_iff_of_comap_eq hf).mp (hmax i hi)) ?_
      simpa [Polynomial.coeff_map] using Finset.le_sup
        (f := fun i ↦ B'.valuation (algebraMap K' L' ((R.map f.toRingHom).coeff i))) hk
  obtain ⟨i, -, hP1, hP2⟩ := hmax_eval P hP0; obtain ⟨j, -, hQ1, hQ2⟩ := hmax_eval Q hQ0
  rw [hP1, hQ1, hP2, hQ2, ← valuation_le_iff_of_comap_eq hBA, ← valuation_le_iff_of_comap_eq hB'A']
  exact valuation_le_iff_of_comap_eq hf

private lemma monomial_val_ne_of_torsionFree {B : ValuationSubring L} {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c))
    {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {i j : ℕ} (hij : i ≠ j) :
    B.valuation (algebraMap K L c₁) * B.valuation t ^ i ≠
      B.valuation (algebraMap K L c₂) * B.valuation t ^ j := by
  intro heq; have hvt := B.valuation.ne_zero_iff.mpr ht0
  wlog hlt : i < j generalizing i j c₁ c₂
  · exact this hc₂ hc₁ hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  rw [show B.valuation t ^ j = B.valuation t ^ i * B.valuation t ^ (j - i) by
    rw [← pow_add, Nat.add_sub_of_le hlt.le], ← mul_assoc] at heq
  have hcancel : B.valuation (algebraMap K L c₁) =
      B.valuation (algebraMap K L c₂) * B.valuation t ^ (j - i) :=
    mul_right_cancel₀ (pow_ne_zero i hvt) (by rw [mul_right_comm]; exact heq)
  exact htf (j - i) (Nat.sub_pos_of_lt hlt) (c₁ / c₂) (by
    rw [map_div₀, map_div₀]
    exact eq_div_of_mul_eq
      (B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hc₂))
      (by rw [mul_comm]; exact hcancel.symm))

private lemma exists_dominant_monomial_of_torsionFree {B : ValuationSubring L} {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c))
    {P : K[X]} (hP : P ≠ 0) :
    ∃ k ∈ P.support,
      P.support.sup (fun i ↦ B.valuation (algebraMap K L (P.coeff i)) * B.valuation t ^ i) =
        B.valuation (algebraMap K L (P.coeff k)) * B.valuation t ^ k ∧
      B.valuation (Polynomial.aeval t P - algebraMap K L (P.coeff k) * t ^ k) <
        B.valuation (algebraMap K L (P.coeff k)) * B.valuation t ^ k ∧
      B.valuation (Polynomial.aeval t P) =
        B.valuation (algebraMap K L (P.coeff k)) * B.valuation t ^ k := by
  classical
  obtain ⟨k, hk, hmax⟩ := P.support.exists_max_image
    (fun i ↦ B.valuation (algebraMap K L (P.coeff i)) * B.valuation t ^ i)
    (Polynomial.support_nonempty.mpr hP)
  have hsub : B.valuation (Polynomial.aeval t P - algebraMap K L (P.coeff k) * t ^ k) <
      B.valuation (algebraMap K L (P.coeff k)) * B.valuation t ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ hk, add_sub_cancel_left]
    have hpos : 0 < B.valuation (algebraMap K L (P.coeff k)) * B.valuation t ^ k :=
      mul_pos (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr
        ((_root_.map_ne_zero (algebraMap K L)).mpr (Polynomial.mem_support_iff.mp hk))))
        (zero_lt_iff.mpr (pow_ne_zero k (B.valuation.ne_zero_iff.mpr ht0)))
    refine Valuation.map_sum_lt B.valuation hpos.ne' fun i hi ↦ ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi))
      (monomial_val_ne_of_torsionFree ht0 htf
        (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
        (Polynomial.mem_support_iff.mp hk) (Finset.ne_of_mem_erase hi))
  refine ⟨k, hk, le_antisymm (Finset.sup_le hmax)
    (Finset.le_sup (f := fun i ↦ B.valuation (algebraMap K L (P.coeff i)) * B.valuation t ^ i) hk),
    hsub, ?_⟩
  rw [show Polynomial.aeval t P = algebraMap K L (P.coeff k) * t ^ k +
      (Polynomial.aeval t P - algebraMap K L (P.coeff k) * t ^ k) by ring,
    B.valuation.map_add_eq_of_lt_left (by simpa [map_mul, map_pow] using hsub), map_mul, map_pow]

/-- **Value-group Gauss valuation**: if `B.comap (algebraMap K L) = A`, `t ≠ 0`, and
`B.valuation t` is torsion-free modulo `Γ_K`, then `B.valuation (aeval t P)` equals the supremum
of its monomial valuations. -/
theorem valuation_aeval_eq_sup_of_valueGroup_torsionFree
    {A : ValuationSubring K} {B : ValuationSubring L}
    (_hBA : B.comap (algebraMap K L) = A) {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c))
    (P : K[X]) :
    B.valuation (Polynomial.aeval t P) =
      P.support.sup (fun i ↦ B.valuation (algebraMap K L (P.coeff i)) * B.valuation t ^ i) := by
  by_cases hP : P = 0; · subst hP; simp; rfl
  obtain ⟨_, _, hsup, _, heq⟩ := exists_dominant_monomial_of_torsionFree ht0 htf hP
  exact heq.trans hsup.symm

/-- If `B.valuation t` is torsion-free modulo `Γ_K`, then `t` is transcendental over `K`. -/
theorem transcendental_of_valueGroup_torsionFree
    {A : ValuationSubring K} {B : ValuationSubring L}
    (_hBA : B.comap (algebraMap K L) = A) {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c)) :
    Transcendental K t := by
  rintro ⟨P, hP, hPt⟩
  obtain ⟨k, hk, -, -, heq⟩ := exists_dominant_monomial_of_torsionFree ht0 htf hP
  rw [hPt, map_zero] at heq; rcases mul_eq_zero.mp heq.symm with hci | hti
  · exact Polynomial.mem_support_iff.mp hk ((map_eq_zero_iff (algebraMap K L)
      (algebraMap K L).injective).mp (B.valuation.zero_iff.mp hci))
  · exact pow_ne_zero k (B.valuation.ne_zero_iff.mpr ht0) hti

/-- Residue-field invariance for a value-group Gauss extension `K(t) / K`. -/
theorem exists_residue_eq_of_valueGroup_torsionFree
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c))
    {z : L} (hz : z ∈ IntermediateField.adjoin K ({t} : Set L)) (hzB : z ∈ B) :
    ∃ c : K, c ∈ A ∧ B.valuation (z - algebraMap K L c) < 1 := by
  by_cases hz_lt : B.valuation z < 1; · exact ⟨0, A.zero_mem, by simpa using hz_lt⟩
  have hz_eq1 : B.valuation z = 1 :=
    le_antisymm ((B.valuation_le_one_iff z).mpr hzB) (not_lt.mp hz_lt)
  obtain ⟨P, Q, hQt, hz_div⟩ := exists_aeval_div_of_mem_adjoin hz
  have hP : P ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hz_div; simp [hz_div] at hz_eq1
  have hQ : Q ≠ 0 := fun h0 ↦ hQt (by simp [h0])
  have hvt := B.valuation.ne_zero_iff.mpr ht0
  obtain ⟨i, hi, -, hPsub, hPval⟩ := exists_dominant_monomial_of_torsionFree ht0 htf hP
  obtain ⟨j, hj, -, hQsub, hQval⟩ := exists_dominant_monomial_of_torsionFree ht0 htf hQ
  have hPQ_eq : B.valuation (algebraMap K L (P.coeff i)) * B.valuation t ^ i =
      B.valuation (algebraMap K L (Q.coeff j)) * B.valuation t ^ j := by
    rw [← hPval, ← hQval]
    exact (div_eq_one_iff_eq (B.valuation.ne_zero_iff.mpr hQt)).mp
      (by rw [← map_div₀, ← hz_div, hz_eq1])
  have hij : i = j := by_contra fun hne ↦ monomial_val_ne_of_torsionFree ht0 htf
    (Polynomial.mem_support_iff.mp hi) (Polynomial.mem_support_iff.mp hj) hne hPQ_eq
  subst hij; let c : K := P.coeff i / Q.coeff i; have hQj_ne := Polynomial.mem_support_iff.mp hj
  have hPi_val : B.valuation (algebraMap K L (P.coeff i)) =
      B.valuation (algebraMap K L (Q.coeff i)) := mul_right_cancel₀ (pow_ne_zero i hvt) hPQ_eq
  have hc_val1 : B.valuation (algebraMap K L c) = 1 := by
    rw [map_div₀, map_div₀, hPi_val,
      div_self (B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hQj_ne))]
  refine ⟨c, by rw [← hBA, mem_comap, ← B.valuation_le_one_iff, hc_val1], ?_⟩
  have hmul_c : algebraMap K L c * algebraMap K L (Q.coeff i) = algebraMap K L (P.coeff i) := by
    rw [← map_mul, div_mul_cancel₀ _ hQj_ne]
  rw [show z - algebraMap K L c =
      ((Polynomial.aeval t P - algebraMap K L (P.coeff i) * t ^ i) -
        algebraMap K L c * (Polynomial.aeval t Q - algebraMap K L (Q.coeff i) * t ^ i)) /
        Polynomial.aeval t Q by
      rw [hz_div, div_sub' hQt]; congr 1
      have h1 : Polynomial.aeval t P - Polynomial.aeval t Q * algebraMap K L c =
          (Polynomial.aeval t P - algebraMap K L (P.coeff i) * t ^ i) -
            algebraMap K L c * (Polynomial.aeval t Q - algebraMap K L (Q.coeff i) * t ^ i) +
            (algebraMap K L (P.coeff i) - algebraMap K L c * algebraMap K L (Q.coeff i)) *
              t ^ i := by ring
      rw [h1, hmul_c, sub_self, zero_mul, add_zero],
    map_div₀, div_lt_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hQt))]
  refine (B.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [hQval, ← hPi_val]; exact hPsub
  · rw [map_mul, hc_val1, one_mul, hQval]; exact hQsub

/-- **Uniqueness of value-group Gauss extensions**: if `f : (K, A) ≃ (K', A')` and `t ∈ Lˣ`,
`t' ∈ L'ˣ` are torsion-free modulo `Γ_K, Γ_{K'}` and realize the same order-cut, then `f` extends
to a valued-field isomorphism `K(t) ≃ K'(t')` sending `t ↦ t'`. -/
theorem exists_ringEquiv_adjoin_of_valueGroup_cut
    {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    {A : ValuationSubring K} {A' : ValuationSubring K'}
    {B : ValuationSubring L} {B' : ValuationSubring L'}
    (hBA : B.comap (algebraMap K L) = A) (hB'A' : B'.comap (algebraMap K' L') = A')
    (f : K ≃+* K') (hf : A'.comap f.toRingHom = A) {t : L} (ht0 : t ≠ 0)
    (htf : ∀ n : ℕ, 0 < n → ∀ c : K, B.valuation t ^ n ≠ B.valuation (algebraMap K L c))
    {t' : L'} (ht'0 : t' ≠ 0)
    (htf' : ∀ n : ℕ, 0 < n → ∀ c' : K', B'.valuation t' ^ n ≠ B'.valuation (algebraMap K' L' c'))
    (hcut : ∀ (n : ℕ), 0 < n → ∀ c : K,
      B.valuation (algebraMap K L c) < B.valuation t ^ n ↔
        B'.valuation (algebraMap K' L' (f c)) < B'.valuation t' ^ n) :
    ∃ g : IntermediateField.adjoin K ({t} : Set L) ≃+*
        IntermediateField.adjoin K' ({t'} : Set L'),
      (∀ c : K, (g ⟨algebraMap K L c, IntermediateField.algebraMap_mem _ c⟩ : L') =
        algebraMap K' L' (f c)) ∧
      (g ⟨t, IntermediateField.subset_adjoin K ({t} : Set L) (Set.mem_singleton t)⟩ : L') = t' ∧
      (∀ z : IntermediateField.adjoin K ({t} : Set L), (z : L) ∈ B ↔ (g z : L') ∈ B') := by
  classical
  have hvt : 0 < B.valuation t := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr ht0)
  have hvt' : 0 < B'.valuation t' := zero_lt_iff.mpr (B'.valuation.ne_zero_iff.mpr ht'0)
  have hlt_iff : ∀ (c₁ c₂ : K) (i j : ℕ), c₁ ≠ 0 → c₂ ≠ 0 → i < j →
      (B.valuation (algebraMap K L c₁) * B.valuation t ^ i <
        B.valuation (algebraMap K L c₂) * B.valuation t ^ j ↔
      B'.valuation (algebraMap K' L' (f c₁)) * B'.valuation t' ^ i <
        B'.valuation (algebraMap K' L' (f c₂)) * B'.valuation t' ^ j) :=
    fun c₁ c₂ i j _ hc₂ hlt ↦ by
      have hc₂L : 0 < B.valuation (algebraMap K L c₂) := zero_lt_iff.mpr
        (B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hc₂))
      have hc₂L' : 0 < B'.valuation (algebraMap K' L' (f c₂)) := zero_lt_iff.mpr
        (B'.valuation.ne_zero_iff.mpr
          ((_root_.map_ne_zero (algebraMap K' L')).mpr ((_root_.map_ne_zero f).mpr hc₂)))
      rw [show B.valuation t ^ j = B.valuation t ^ i * B.valuation t ^ (j - i) by
          rw [← pow_add, Nat.add_sub_of_le hlt.le],
        show B'.valuation t' ^ j = B'.valuation t' ^ i * B'.valuation t' ^ (j - i) by
          rw [← pow_add, Nat.add_sub_of_le hlt.le],
        ← mul_assoc, ← mul_assoc, mul_right_comm (B.valuation (algebraMap K L c₂)),
        mul_right_comm (B'.valuation (algebraMap K' L' (f c₂))),
        mul_lt_mul_iff_left₀ (pow_pos hvt i), mul_lt_mul_iff_left₀ (pow_pos hvt' i),
        ← div_lt_iff₀' hc₂L, ← div_lt_iff₀' hc₂L', ← map_div₀ B.valuation,
        ← map_div₀ (algebraMap K L), ← map_div₀ B'.valuation, ← map_div₀ (algebraMap K' L'),
        ← map_div₀ f]
      exact hcut (j - i) (Nat.sub_pos_of_lt hlt) (c₁ / c₂)
  have hmono_le : ∀ (c₁ c₂ : K) (i j : ℕ),
      B.valuation (algebraMap K L c₁) * B.valuation t ^ i ≤
        B.valuation (algebraMap K L c₂) * B.valuation t ^ j ↔
      B'.valuation (algebraMap K' L' (f c₁)) * B'.valuation t' ^ i ≤
        B'.valuation (algebraMap K' L' (f c₂)) * B'.valuation t' ^ j := fun c₁ c₂ i j ↦ by
    by_cases hc₁ : c₁ = 0; · subst hc₁; simp
    by_cases hc₂ : c₂ = 0
    · subst hc₂
      have hp1 := mul_pos (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr
        ((_root_.map_ne_zero (algebraMap K L)).mpr hc₁))) (pow_pos hvt i)
      have hp2 := mul_pos (zero_lt_iff.mpr (B'.valuation.ne_zero_iff.mpr
        ((_root_.map_ne_zero (algebraMap K' L')).mpr ((_root_.map_ne_zero f).mpr hc₁))))
        (pow_pos hvt' i)
      simp [not_le_of_gt hp1, not_le_of_gt hp2]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [le_iff_lt_or_eq, le_iff_lt_or_eq,
        or_iff_left (monomial_val_ne_of_torsionFree ht0 htf hc₁ hc₂ hlt.ne),
        or_iff_left (monomial_val_ne_of_torsionFree ht'0 htf' ((_root_.map_ne_zero f).mpr hc₁)
          ((_root_.map_ne_zero f).mpr hc₂) hlt.ne)]
      exact hlt_iff c₁ c₂ i j hc₁ hc₂ hlt
    · rw [mul_le_mul_iff_left₀ (pow_pos hvt i), mul_le_mul_iff_left₀ (pow_pos hvt' i),
        ← valuation_le_iff_of_comap_eq hBA, ← valuation_le_iff_of_comap_eq hB'A']
      exact valuation_le_iff_of_comap_eq hf
    · rw [← not_lt, ← not_lt]; exact not_congr (hlt_iff c₂ c₁ j i hc₂ hc₁ hgt)
  refine exists_ringEquiv_adjoin_of_aeval_le_iff f
    (transcendental_of_valueGroup_torsionFree hBA ht0 htf)
    (transcendental_of_valueGroup_torsionFree hB'A' ht'0 htf') fun P Q hP0 hQ0 ↦ ?_
  have hmax_eval : ∀ R : K[X], R ≠ 0 → ∃ k ∈ R.support,
      B.valuation (Polynomial.aeval t R) =
        B.valuation (algebraMap K L (R.coeff k)) * B.valuation t ^ k ∧
      B'.valuation (Polynomial.aeval t' (R.map f.toRingHom)) =
        B'.valuation (algebraMap K' L' (f (R.coeff k))) * B'.valuation t' ^ k := fun R hR ↦ by
    obtain ⟨k, hk, hmax⟩ := R.support.exists_max_image
      (fun i ↦ B.valuation (algebraMap K L (R.coeff i)) * B.valuation t ^ i)
      (Polynomial.support_nonempty.mpr hR)
    refine ⟨k, hk, ?_, ?_⟩
    · rw [valuation_aeval_eq_sup_of_valueGroup_torsionFree hBA ht0 htf R]
      exact le_antisymm (Finset.sup_le hmax)
        (Finset.le_sup (f := fun i ↦ B.valuation (algebraMap K L (R.coeff i)) * B.valuation t ^ i)
          hk)
    · rw [valuation_aeval_eq_sup_of_valueGroup_torsionFree hB'A' ht'0 htf' (R.map f.toRingHom),
        Polynomial.support_map_of_injective R f.injective]
      refine le_antisymm (Finset.sup_le fun i hi ↦ by
        rw [Polynomial.coeff_map]; exact (hmono_le (R.coeff i) (R.coeff k) i k).mp (hmax i hi)) ?_
      simpa [Polynomial.coeff_map] using Finset.le_sup (f := fun i ↦
        B'.valuation (algebraMap K' L' ((R.map f.toRingHom).coeff i)) * B'.valuation t' ^ i) hk
  obtain ⟨i, -, hP1, hP2⟩ := hmax_eval P hP0; obtain ⟨j, -, hQ1, hQ2⟩ := hmax_eval Q hQ0
  rw [hP1, hQ1, hP2, hQ2]; exact hmono_le (P.coeff i) (Q.coeff j) i j

end GaussValuations

/-! ### 5. Immediate-Extension Criterion and Concrete Witnesses -/

section ImmediateCriterion

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- **Immediate-extension criterion (no minimum distance)**: if `x ∈ L \ K` generates an immediate
extension `K(x) / K`, then for every `c : K` there exists `c' : K` with
`B.valuation (x - algebraMap K L c') < B.valuation (x - algebraMap K L c)`. -/
theorem not_exists_min_valuation_sub_of_immediate
    {A : ValuationSubring K} {B : ValuationSubring L} (_hBA : B.comap (algebraMap K L) = A)
    {x : L} (hx_not : x ∉ Set.range (algebraMap K L))
    (hvg : ∀ z ∈ IntermediateField.adjoin K ({x} : Set L),
      z ≠ 0 → ∃ d : K, B.valuation z = B.valuation (algebraMap K L d))
    (hres : ∀ z ∈ IntermediateField.adjoin K ({x} : Set L),
      z ∈ B → ∃ e : K, e ∈ A ∧ B.valuation (z - algebraMap K L e) < 1) (c : K) :
    ∃ c' : K, B.valuation (x - algebraMap K L c') < B.valuation (x - algebraMap K L c) := by
  have hdiff_ne : x - algebraMap K L c ≠ 0 := fun h0 ↦ hx_not ⟨c, (sub_eq_zero.mp h0).symm⟩
  have hdiff_mem : x - algebraMap K L c ∈ IntermediateField.adjoin K ({x} : Set L) :=
    sub_mem (IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x))
      (IntermediateField.algebraMap_mem _ c)
  obtain ⟨d, hd⟩ := hvg (x - algebraMap K L c) hdiff_mem hdiff_ne
  have hd_ne : d ≠ 0 := by
    rintro rfl; simp only [map_zero] at hd; exact hdiff_ne (B.valuation.zero_iff.mp hd)
  have hdL_ne : algebraMap K L d ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hd_ne
  let u : L := (x - algebraMap K L c) / algebraMap K L d
  have hu_val : B.valuation u = 1 := by
    rw [map_div₀, hd, div_self (B.valuation.ne_zero_iff.mpr hdL_ne)]
  obtain ⟨e, -, he⟩ := hres u (div_mem hdiff_mem (IntermediateField.algebraMap_mem _ d))
    ((B.valuation_le_one_iff u).mp hu_val.le)
  refine ⟨c + d * e, ?_⟩
  rw [show x - algebraMap K L (c + d * e) = (u - algebraMap K L e) * algebraMap K L d by
      simp only [u, map_add, map_mul]; field_simp [hdL_ne]; ring, map_mul, hd]
  simpa using mul_lt_mul_of_pos_right he (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hdL_ne))

/-- **Countable immediate-extension pseudo-Cauchy sequence**: if `K` is countable and `x ∈ L \ K`
generates an immediate extension `K(x) / K`, then there exists a pseudo-Cauchy sequence `a : ℕ → K`
with pseudo-limit `x` in `(L, B)` and no pseudo-limit in `K`. -/
theorem exists_pseudoCauchy_of_immediate_countable
    [Countable K] {A : ValuationSubring K} {B : ValuationSubring L}
    (hBA : B.comap (algebraMap K L) = A) {x : L} (hx_not : x ∉ Set.range (algebraMap K L))
    (hvg : ∀ z ∈ IntermediateField.adjoin K ({x} : Set L),
      z ≠ 0 → ∃ d : K, B.valuation z = B.valuation (algebraMap K L d))
    (hres : ∀ z ∈ IntermediateField.adjoin K ({x} : Set L),
      z ∈ B → ∃ e : K, e ∈ A ∧ B.valuation (z - algebraMap K L e) < 1) :
    ∃ a : ℕ → K, IsPseudoCauchy A a ∧ IsPseudoLimit B (algebraMap K L ∘ a) x ∧
      ∀ c : K, ¬ IsPseudoLimit A a c := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat K
  have hstep : ∀ (n : ℕ) (prev : K), ∃ nxt : K,
      B.valuation (x - algebraMap K L nxt) < B.valuation (x - algebraMap K L prev) ∧
      B.valuation (x - algebraMap K L nxt) < B.valuation (x - algebraMap K L (enum n)) :=
        fun n prev ↦ by
    by_cases hle : B.valuation (x - algebraMap K L prev) ≤ B.valuation (x - algebraMap K L (enum n))
    · obtain ⟨nxt, hlt⟩ := not_exists_min_valuation_sub_of_immediate hBA hx_not hvg hres prev
      exact ⟨nxt, hlt, hlt.trans_le hle⟩
    · obtain ⟨nxt, hlt⟩ := not_exists_min_valuation_sub_of_immediate hBA hx_not hvg hres (enum n)
      exact ⟨nxt, hlt.trans (not_le.mp hle), hlt⟩
  let a : ℕ → K := Nat.rec (enum 0) fun n prev ↦ Classical.choose (hstep n prev)
  have ha_succ : ∀ n : ℕ,
      B.valuation (x - algebraMap K L (a (n + 1))) < B.valuation (x - algebraMap K L (a n)) ∧
      B.valuation (x - algebraMap K L (a (n + 1))) < B.valuation (x - algebraMap K L (enum n)) :=
    fun n ↦ Classical.choose_spec (hstep n (a n))
  have hx_lim : IsPseudoLimit B (algebraMap K L ∘ a) x := fun _ _ h ↦
    strictAnti_nat_of_succ_lt (f := fun n ↦ B.valuation (x - algebraMap K L (a n)))
      (fun n ↦ (ha_succ n).1) h
  have ha_pc : IsPseudoCauchy A a := fun ρ σ τ hρσ hστ ↦ by
    have hlt1 : B.valuation (x - algebraMap K L (a τ)) < B.valuation (x - algebraMap K L (a σ)) :=
      hx_lim hστ
    have hlt2 : B.valuation (x - algebraMap K L (a σ)) < B.valuation (x - algebraMap K L (a ρ)) :=
      hx_lim hρσ
    rw [valuation_lt_iff_of_comap_eq hBA, _root_.map_sub (algebraMap K L),
      _root_.map_sub (algebraMap K L),
      show algebraMap K L (a τ) - algebraMap K L (a σ) =
        (x - algebraMap K L (a σ)) - (x - algebraMap K L (a τ)) by ring,
      valuation_sub_eq_left_of_lt hlt1,
      show algebraMap K L (a σ) - algebraMap K L (a ρ) =
        (x - algebraMap K L (a ρ)) - (x - algebraMap K L (a σ)) by ring,
      valuation_sub_eq_left_of_lt hlt2]
    exact hlt2
  refine ⟨a, ha_pc, hx_lim, fun c hclim ↦ ?_⟩
  obtain ⟨n, hn⟩ := henum c; have hpc_L := ha_pc.map hBA
  have heq_x := (hpc_L.isPseudoLimit_iff_valuation_sub_eq.mp hx_lim) (Nat.lt_succ_self (n + 1))
  have heq_c :=
    (hpc_L.isPseudoLimit_iff_valuation_sub_eq.mp (hclim.map hBA)) (Nat.lt_succ_self (n + 1))
  have hxc_le : B.valuation (x - algebraMap K L c) ≤
    B.valuation (x - algebraMap K L (a (n + 1))) := by
    rw [show x - algebraMap K L c =
      (x - algebraMap K L (a (n + 1))) - (algebraMap K L c - algebraMap K L (a (n + 1))) by ring]
    exact (B.valuation.map_sub _ _).trans (max_le le_rfl (heq_c.trans heq_x.symm).le)
  exact not_lt_of_ge hxc_le (hn ▸ (ha_succ n).2)

end ImmediateCriterion

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: in `HahnSeries ℚ ℚ`, the monomial sequence `n ↦ single (n : ℚ) 1` is
pseudo-Cauchy with pseudo-limit `0` for `(HahnSeries.valuation ℚ ℚ).valuationSubring`. -/
theorem isPseudoCauchy_hahnSeries_single :
    let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
    let a : ℕ → HahnSeries ℚ ℚ := fun n ↦ HahnSeries.single (n : ℚ) (1 : ℚ)
    IsPseudoCauchy A a ∧ IsPseudoLimit A a 0 := by
  let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
  let a : ℕ → HahnSeries ℚ ℚ := fun n ↦ HahnSeries.single (n : ℚ) (1 : ℚ)
  have hlt_single : ∀ {m n : ℕ}, m < n → A.valuation (a n) < A.valuation (a m) := fun {m n} hmn ↦ by
    have hm0 : a m ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hdiv : a n / a m = HahnSeries.single ((n : ℚ) - (m : ℚ)) (1 : ℚ) :=
      div_eq_of_eq_mul hm0 (by dsimp only [a]; rw [HahnSeries.single_mul_single, sub_add_cancel,
        mul_one])
    have hinv_eq : (HahnSeries.single ((n : ℚ) - (m : ℚ)) (1 : ℚ))⁻¹ =
        HahnSeries.single ((m : ℚ) - (n : ℚ)) (1 : ℚ) := inv_eq_of_mul_eq_one_right (by
      rw [HahnSeries.single_mul_single, sub_add_sub_cancel, sub_self, mul_one]
      exact HahnSeries.single_zero_one)
    have hinv_not : (a n / a m)⁻¹ ∉ A := by
      rw [hdiv, hinv_eq, HahnSeries.mem_valuation_valuationSubring_iff,
        HahnSeries.orderTop_single one_ne_zero]
      change ¬ ((0 : ℚ) : WithTop ℚ) ≤ (((m : ℚ) - (n : ℚ) : ℚ) : WithTop ℚ)
      rw [WithTop.coe_le_coe]; have : (m : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hmn; linarith
    rw [← div_lt_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hm0)), ← map_div₀]
    refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr
      ((A.mem_or_inv_mem (a n / a m)).resolve_right hinv_not)) fun h1 ↦ hinv_not ?_
    rw [← A.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨fun ρ σ τ hρσ hστ ↦ ?_, fun ρ σ hρσ ↦ by simpa [Valuation.map_neg] using hlt_single hρσ⟩
  rw [valuation_sub_eq_right_of_lt (hlt_single hστ), valuation_sub_eq_right_of_lt (hlt_single hρσ)]
  exact hlt_single hρσ

/-- **Negative witness**: a constant sequence is never pseudo-Cauchy for any valuation subring
of `ℚ`. -/
theorem not_isPseudoCauchy_const_rat (A : ValuationSubring ℚ) (c : ℚ) :
    ¬ IsPseudoCauchy A (fun _ : ℕ ↦ c) := fun h ↦ by
  have hlt := h (show (0 : ℕ) < 1 by decide) (show (1 : ℕ) < 2 by decide); simp at hlt

end Witnesses

end PaperLib.ValuationSubring
