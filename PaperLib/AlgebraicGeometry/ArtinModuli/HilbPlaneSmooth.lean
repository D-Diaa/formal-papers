/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPlaneStaircase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Smoothness of the Hilbert scheme of `m` points on the affine plane

We prove that over an algebraically closed field `K`, the Hilbert scheme `Hilb^m(𝔸²_K)` is smooth
of relative dimension `2 * m` over `Spec K`.

The proof combines:
1. A greedy lexicographic monomial basis `lexBasisFinset I` of `K[X, Y] ⧸ I` for any colength-`m`
   ideal `I`, forming a staircase `monomialBox d m`.
2. A one-parameter weighted matrix deformation over `K[T]` whose `T = 1` fiber classifies `I` and
   whose `T = 0` fiber classifies `staircaseIdeal K d hd` (which lies in `smoothDimLocus (2 * m)`
   by `mem_smoothDimLocus_staircaseIdeal`).
3. An explicit scaling chart automorphism `τ_c` of `HilbChartRing K K[X, Y] m cB` sending a
   general nonzero fiber `T = c` (which lies in the open locus `smoothDimLocus (2 * m)` since `K`
   is infinite) to the `T = 1` fiber classifying `I`.

## Main declarations

- `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_hilbToSpec_mvPolynomial_fin2`:
  for an algebraically closed field `K` and `m : ℕ`, `hilbToSpec K (MvPolynomial (Fin 2) K) m` is
  smooth of relative dimension `2 * m`.
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

section LexStaircaseBasis

variable {K : Type u} [Field K]

/-- Strict lexicographic order on `ℕ × ℕ`. -/
private def lexLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private lemma lexLt_trans {p q r : ℕ × ℕ} (hpq : lexLt p q) (hqr : lexLt q r) : lexLt p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

private lemma lexLt_trichotomy (p q : ℕ × ℕ) : lexLt p q ∨ p = q ∨ lexLt q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private lemma wellFounded_lexLt : WellFounded lexLt := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  induction a using Nat.strongRecOn generalizing b with
  | ind a iha =>
    induction b using Nat.strongRecOn with
    | ind b ihb =>
      refine Acc.intro (a, b) fun ⟨a', b'⟩ h ↦ ?_
      rcases h with h1 | ⟨rfl, h2⟩
      · exact iha a' h1 b'
      · exact ihb b' h2

private lemma exists_lexMax (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s, q ≠ p → lexLt q p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨a, Finset.mem_singleton_self a, fun q hq hne ↦ ?_⟩
      exact absurd (Finset.mem_singleton.1 hq) hne
    · obtain ⟨p, hp, hmax⟩ := ih ht
      rcases lexLt_trichotomy a p with hlt | rfl | hgt
      · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq hne ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqt
        · exact hlt
        · exact hmax q hqt hne
      · exact absurd hp ha
      · refine ⟨a, Finset.mem_insert_self a t, fun q hq hne ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqt
        · exact absurd rfl hne
        · by_cases hqp : q = p
          · exact hqp ▸ hgt
          · exact lexLt_trans (hmax q hqt hqp) hgt

/-- Submodule of `K[X, Y] ⧸ I` spanned by monomials strictly lex-smaller than `p`. -/
private noncomputable def lexSpan (I : Ideal (MvPolynomial (Fin 2) K)) (p : ℕ × ℕ) :
    Submodule K (MvPolynomial (Fin 2) K ⧸ I) :=
  Submodule.span K
    ((fun q : ℕ × ℕ ↦ Ideal.Quotient.mk I (planeMonom K q.1 q.2)) '' {q | lexLt q p})

/-- `p = (a, b)` belongs to the greedy lex basis of `K[X, Y] ⧸ I` when `X^a Y^b mod I` is not a
linear combination of strictly lex-smaller monomials. -/
private def inLexBasis (I : Ideal (MvPolynomial (Fin 2) K)) (p : ℕ × ℕ) : Prop :=
  Ideal.Quotient.mk I (planeMonom K p.1 p.2) ∉ lexSpan I p

private lemma mul_X_mem_lexSpan (I : Ideal (MvPolynomial (Fin 2) K)) {a b : ℕ}
    (h : Ideal.Quotient.mk I (planeMonom K a b) ∈ lexSpan I (a, b)) :
    Ideal.Quotient.mk I (planeMonom K (a + 1) b) ∈ lexSpan I (a + 1, b) := by
  let L : MvPolynomial (Fin 2) K ⧸ I →ₗ[K] MvPolynomial (Fin 2) K ⧸ I :=
    LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 0))
  have h1 : Ideal.Quotient.mk I (planeMonom K (a + 1) b) =
      L (Ideal.Quotient.mk I (planeMonom K a b)) := by
    change Ideal.Quotient.mk I (planeMonom K (a + 1) b) =
      Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (planeMonom K a b)
    rw [← map_mul, planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ', mul_assoc]
  rw [h1]
  have hmem : L (Ideal.Quotient.mk I (planeMonom K a b)) ∈ (lexSpan I (a, b)).map L :=
    Submodule.mem_map_of_mem h
  refine Submodule.map_le_iff_le_comap.2 ?_ hmem
  rw [lexSpan, Submodule.span_le]
  rintro _ ⟨⟨a', b'⟩, hlt, rfl⟩
  change Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (planeMonom K a' b') ∈
    lexSpan I (a + 1, b)
  rw [← map_mul, planeMonom_eq_X_pow, ← mul_assoc, ← pow_succ', ← planeMonom_eq_X_pow]
  refine Submodule.subset_span ⟨(a' + 1, b'), ?_, rfl⟩
  rcases hlt with hlt1 | ⟨rfl, hlt2⟩
  · exact Or.inl (Nat.add_lt_add_right hlt1 1)
  · exact Or.inr ⟨rfl, hlt2⟩

private lemma mul_Y_mem_lexSpan (I : Ideal (MvPolynomial (Fin 2) K)) {a b : ℕ}
    (h : Ideal.Quotient.mk I (planeMonom K a b) ∈ lexSpan I (a, b)) :
    Ideal.Quotient.mk I (planeMonom K a (b + 1)) ∈ lexSpan I (a, b + 1) := by
  let L : MvPolynomial (Fin 2) K ⧸ I →ₗ[K] MvPolynomial (Fin 2) K ⧸ I :=
    LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 1))
  have h1 : Ideal.Quotient.mk I (planeMonom K a (b + 1)) =
      L (Ideal.Quotient.mk I (planeMonom K a b)) := by
    change Ideal.Quotient.mk I (planeMonom K a (b + 1)) =
      Ideal.Quotient.mk I (MvPolynomial.X 1) * Ideal.Quotient.mk I (planeMonom K a b)
    rw [← map_mul]
    congr 1
    rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ']
    ring
  rw [h1]
  have hmem : L (Ideal.Quotient.mk I (planeMonom K a b)) ∈ (lexSpan I (a, b)).map L :=
    Submodule.mem_map_of_mem h
  refine Submodule.map_le_iff_le_comap.2 ?_ hmem
  rw [lexSpan, Submodule.span_le]
  rintro _ ⟨⟨a', b'⟩, hlt, rfl⟩
  change Ideal.Quotient.mk I (MvPolynomial.X 1) * Ideal.Quotient.mk I (planeMonom K a' b') ∈
    lexSpan I (a, b + 1)
  have heq : MvPolynomial.X 1 * planeMonom K a' b' = planeMonom K a' (b' + 1) := by
    rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ']; ring
  rw [← map_mul, heq]
  refine Submodule.subset_span ⟨(a', b' + 1), ?_, rfl⟩
  rcases hlt with hlt1 | ⟨rfl, hlt2⟩
  · exact Or.inl hlt1
  · exact Or.inr ⟨rfl, Nat.add_lt_add_right hlt2 1⟩

private lemma inLexBasis_down_left {I : Ideal (MvPolynomial (Fin 2) K)} {a b : ℕ}
    (h : inLexBasis I (a + 1, b)) : inLexBasis I (a, b) :=
  fun hmem ↦ h (mul_X_mem_lexSpan I hmem)

private lemma inLexBasis_down_right {I : Ideal (MvPolynomial (Fin 2) K)} {a b : ℕ}
    (h : inLexBasis I (a, b + 1)) : inLexBasis I (a, b) :=
  fun hmem ↦ h (mul_Y_mem_lexSpan I hmem)

private lemma inLexBasis_mono_left {I : Ideal (MvPolynomial (Fin 2) K)} {a' a b : ℕ}
    (hle : a' ≤ a) (h : inLexBasis I (a, b)) : inLexBasis I (a', b) := by
  induction hle with
  | refl => exact h
  | @step k _ ih => exact ih (inLexBasis_down_left h)

private lemma inLexBasis_mono_right {I : Ideal (MvPolynomial (Fin 2) K)} {a b' b : ℕ}
    (hle : b' ≤ b) (h : inLexBasis I (a, b)) : inLexBasis I (a, b') := by
  induction hle with
  | refl => exact h
  | @step k _ ih => exact ih (inLexBasis_down_right h)

private lemma linearIndependent_lexBasis (I : Ideal (MvPolynomial (Fin 2) K))
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, inLexBasis I p) :
    LinearIndependent K (fun p : S ↦ Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hsupp : (Finset.univ.filter fun p : S ↦ g p ≠ 0).Nonempty := by
    obtain ⟨p, hp⟩ : ∃ p : S, g p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne hall
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
  let T : Finset (ℕ × ℕ) := (Finset.univ.filter fun p : S ↦ g p ≠ 0).image Subtype.val
  have hTne : T.Nonempty := hsupp.image _
  obtain ⟨p₀, hp₀T, hmax⟩ := exists_lexMax T hTne
  obtain ⟨p₀', hp₀'f, rfl⟩ := Finset.mem_image.1 hp₀T
  have hgp₀ : g p₀' ≠ 0 := (Finset.mem_filter.1 hp₀'f).2
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : S ↦ g p ≠ 0),
      g p • Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2) = 0 := by
    rw [← hg]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    have : g p = 0 := by
      by_contra h0
      exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h0⟩)
    rw [this, zero_smul]
  have hsplit := Finset.add_sum_erase (Finset.univ.filter fun p : S ↦ g p ≠ 0)
    (fun p : S ↦ g p • Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2)) hp₀'f
  rw [hsum] at hsplit
  have heq : Ideal.Quotient.mk I (planeMonom K p₀'.1.1 p₀'.1.2) =
      (-(g p₀')⁻¹) • ∑ p ∈ (Finset.univ.filter fun p : S ↦ g p ≠ 0).erase p₀',
        g p • Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2) := by
    have h1 : g p₀' • Ideal.Quotient.mk I (planeMonom K p₀'.1.1 p₀'.1.2) =
        -(∑ p ∈ (Finset.univ.filter fun p : S ↦ g p ≠ 0).erase p₀',
          g p • Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2)) :=
      eq_neg_of_add_eq_zero_left hsplit
    calc Ideal.Quotient.mk I (planeMonom K p₀'.1.1 p₀'.1.2)
        = (g p₀')⁻¹ • (g p₀' • Ideal.Quotient.mk I (planeMonom K p₀'.1.1 p₀'.1.2)) := by
          rw [smul_smul, inv_mul_cancel₀ hgp₀, one_smul]
      _ = (-(g p₀')⁻¹) • _ := by rw [h1, smul_neg, neg_smul]
  apply hS p₀'.1 p₀'.2
  rw [heq]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_)
  have hpne : p.1 ≠ p₀'.1 := fun h ↦ (Finset.mem_erase.1 hp).1 (Subtype.ext h)
  have hpT : p.1 ∈ T := Finset.mem_image.2 ⟨p, (Finset.mem_erase.1 hp).2, rfl⟩
  exact Submodule.subset_span ⟨p.1, hmax p.1 hpT hpne, rfl⟩

private lemma lt_of_inLexBasis (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] {a b : ℕ} (h : inLexBasis I (a, b)) :
    a < Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) ∧
      b < Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) := by
  have ha0 : inLexBasis I (a, 0) := inLexBasis_mono_right (Nat.zero_le b) h
  have h0b : inLexBasis I (0, b) := inLexBasis_mono_left (Nat.zero_le a) h
  constructor
  · let Sa : Finset (ℕ × ℕ) := (Finset.range (a + 1)).image fun j ↦ (j, 0)
    have hSa : ∀ p ∈ Sa, inLexBasis I p := by
      rintro _ hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      exact inLexBasis_mono_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) ha0
    have hli := linearIndependent_lexBasis I Sa hSa
    have hcard : Sa.card = a + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, hcard] at hle
    omega
  · let Sb : Finset (ℕ × ℕ) := (Finset.range (b + 1)).image fun j ↦ (0, j)
    have hSb : ∀ p ∈ Sb, inLexBasis I p := by
      rintro _ hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      exact inLexBasis_mono_right (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) h0b
    have hli := linearIndependent_lexBasis I Sb hSb
    have hcard : Sb.card = b + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, hcard] at hle
    omega

/-- The finite set of exponent pairs forming the greedy lex basis of `K[X, Y] ⧸ I`. -/
private noncomputable def lexBasisFinset (I : Ideal (MvPolynomial (Fin 2) K)) :
    Finset (ℕ × ℕ) :=
  let m := Module.finrank K (MvPolynomial (Fin 2) K ⧸ I)
  @Finset.filter _ (inLexBasis I) (Classical.decPred _) (Finset.range m ×ˢ Finset.range m)

private lemma mem_lexBasisFinset_iff (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] (p : ℕ × ℕ) :
    p ∈ lexBasisFinset I ↔ inLexBasis I p := by
  simp only [lexBasisFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_inLexBasis I h, h⟩⟩

private lemma mk_planeMonom_mem_span_lexBasis_le (I : Ideal (MvPolynomial (Fin 2) K))
    (p : ℕ × ℕ) :
    Ideal.Quotient.mk I (planeMonom K p.1 p.2) ∈
      Submodule.span K ((fun q : ℕ × ℕ ↦ Ideal.Quotient.mk I (planeMonom K q.1 q.2)) ''
        {q | inLexBasis I q ∧ (q = p ∨ lexLt q p)}) := by
  induction p using wellFounded_lexLt.induction with
  | h p ih =>
    by_cases hp : inLexBasis I p
    · exact Submodule.subset_span ⟨p, ⟨hp, Or.inl rfl⟩, rfl⟩
    · have hmem : Ideal.Quotient.mk I (planeMonom K p.1 p.2) ∈ lexSpan I p := by
        simpa only [inLexBasis, not_not] using hp
      refine Submodule.span_le.2 ?_ hmem
      rintro _ ⟨q, hqp, rfl⟩
      refine Submodule.span_mono ?_ (ih q hqp)
      rintro _ ⟨r, ⟨hr, rfl | hrq⟩, rfl⟩
      · exact ⟨r, ⟨hr, Or.inr hqp⟩, rfl⟩
      · exact ⟨r, ⟨hr, Or.inr (lexLt_trans hrq hqp)⟩, rfl⟩

private lemma mk_planeMonom_mem_span_lexBasis_lt (I : Ideal (MvPolynomial (Fin 2) K))
    {p : ℕ × ℕ} (hp : ¬ inLexBasis I p) :
    Ideal.Quotient.mk I (planeMonom K p.1 p.2) ∈
      Submodule.span K ((fun q : ℕ × ℕ ↦ Ideal.Quotient.mk I (planeMonom K q.1 q.2)) ''
        {q | inLexBasis I q ∧ lexLt q p}) := by
  have hmem : Ideal.Quotient.mk I (planeMonom K p.1 p.2) ∈ lexSpan I p := by
    simpa only [inLexBasis, not_not] using hp
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨q, hqp, rfl⟩
  refine Submodule.span_mono ?_ (mk_planeMonom_mem_span_lexBasis_le I q)
  rintro _ ⟨r, ⟨hr, rfl | hrq⟩, rfl⟩
  · exact ⟨r, ⟨hr, hqp⟩, rfl⟩
  · exact ⟨r, ⟨hr, lexLt_trans hrq hqp⟩, rfl⟩

private lemma monomial_eq_smul_planeMonom (e : Fin 2 →₀ ℕ) (c : K) :
    MvPolynomial.monomial e c = c • planeMonom K (e 0) (e 1) := by
  rw [planeMonom_eq_X_pow, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, MvPolynomial.C_mul']

private lemma span_lexBasisFinset_eq_top (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] :
    Submodule.span K
      (Set.range fun p : lexBasisFinset I ↦ Ideal.Quotient.mk I (planeMonom K p.1.1 p.1.2)) =
      ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [monomial_eq_smul_planeMonom e c]
    have hsm : Ideal.Quotient.mk I (c • planeMonom K (e 0) (e 1)) =
        c • Ideal.Quotient.mk I (planeMonom K (e 0) (e 1)) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk K I, map_smul]
    rw [hsm]
    refine Submodule.smul_mem _ c ?_
    refine Submodule.span_mono ?_ (mk_planeMonom_mem_span_lexBasis_le I (e 0, e 1))
    rintro _ ⟨q, ⟨hq, _⟩, rfl⟩
    exact ⟨⟨q, (mem_lexBasisFinset_iff I q).2 hq⟩, rfl⟩
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg

/-- The staircase height function `d a` associated to `lexBasisFinset I`. -/
private noncomputable def lexStaircase (I : Ideal (MvPolynomial (Fin 2) K)) (a : ℕ) : ℕ :=
  let m := Module.finrank K (MvPolynomial (Fin 2) K ⧸ I)
  (@Finset.filter _ (fun b ↦ inLexBasis I (a, b)) (Classical.decPred _) (Finset.range m)).card

private lemma mem_lexBasis_iff_lt_lexStaircase (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] (a b : ℕ) :
    inLexBasis I (a, b) ↔ b < lexStaircase I a := by
  let m := Module.finrank K (MvPolynomial (Fin 2) K ⧸ I)
  let s : Finset ℕ :=
    @Finset.filter _ (fun j ↦ inLexBasis I (a, j)) (Classical.decPred _) (Finset.range m)
  have hs_down : ∀ {j k : ℕ}, j ≤ k → k ∈ s → j ∈ s := by
    intro j k hjk hk
    simp only [s, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨lt_of_le_of_lt hjk hk.1, inLexBasis_mono_right hjk hk.2⟩
  have hs_eq : s = Finset.range s.card := by
    have hsub : ∀ n : ℕ, n ∈ s → Finset.range (n + 1) ⊆ s := fun n hn j hj ↦
      hs_down (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hn
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_range]
      have hcard := Finset.card_le_card (hsub j hj)
      rw [Finset.card_range] at hcard
      omega
    · rw [Finset.card_range]
  have hmem : b ∈ s ↔ inLexBasis I (a, b) := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(lt_of_inLexBasis I h).2, h⟩⟩
  rw [← hmem, hs_eq, Finset.mem_range]
  rfl

private lemma antitone_lexStaircase (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] :
    Antitone (lexStaircase I) := by
  intro a₁ a₂ ha
  by_contra hlt
  push Not at hlt
  have h2 : inLexBasis I (a₂, lexStaircase I a₁) :=
    (mem_lexBasis_iff_lt_lexStaircase I a₂ _).2 hlt
  have h1 : inLexBasis I (a₁, lexStaircase I a₁) := inLexBasis_mono_left ha h2
  exact lt_irrefl _ ((mem_lexBasis_iff_lt_lexStaircase I a₁ _).1 h1)

private lemma lexStaircase_eq_zero_of_le (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] {a : ℕ}
    (ha : Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤ a) :
    lexStaircase I a = 0 := by
  by_contra hne
  have h0 : inLexBasis I (a, 0) :=
    (mem_lexBasis_iff_lt_lexStaircase I a 0).2 (Nat.pos_of_ne_zero hne)
  exact absurd (lt_of_inLexBasis I h0).1 (not_lt_of_ge ha)

private lemma lexBasisFinset_eq_monomialBox (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] :
    lexBasisFinset I =
      monomialBox (lexStaircase I) (Module.finrank K (MvPolynomial (Fin 2) K ⧸ I)) := by
  ext ⟨a, b⟩
  rw [mem_lexBasisFinset_iff,
    mem_monomialBox_iff (antitone_lexStaircase I) (fun _ ha ↦ lexStaircase_eq_zero_of_le I ha),
    mem_lexBasis_iff_lt_lexStaircase]

private lemma card_lexBasisFinset (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] :
    (lexBasisFinset I).card = Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) := by
  have hli := linearIndependent_lexBasis I (lexBasisFinset I)
    (fun p hp ↦ (mem_lexBasisFinset_iff I p).1 hp)
  have hsp := span_lexBasisFinset_eq_top I
  let b := Module.Basis.mk hli (le_of_eq hsp.symm)
  simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis b).symm

end LexStaircaseBasis

section ChartScaling

variable {K : Type u} [Field K]

private noncomputable def hilbChartScaleHom {S A : Type u} [CommRing S] [CommRing A]
    [Algebra K S] [Algebra K A] {m : ℕ} (u : Fin m → Kˣ) (c : Fin m → S)
    (g : HilbChartRing K S m c →ₐ[K] A) :
    HilbChartRing K S m (fun i ↦ (u i : K) • c i) →ₐ[K] A := by
  let c' : Fin m → S := fun i ↦ (u i : K) • c i
  let Ng := hilbChartHomEquiv K S m c A g
  let Lg : A ⊗[K] S →ₗ[A] Fin m → A :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[K] c i) ⟨Ng.1, Ng.2.1⟩).1
  let Dinv : (Fin m → A) →ₗ[A] (Fin m → A) :=
    { toFun := fun v i ↦ ((u i)⁻¹ : K) • v i
      map_add' := fun v w ↦ funext fun i ↦ smul_add _ _ _
      map_smul' := fun a v ↦ funext fun i ↦ smul_comm ((u i)⁻¹ : K) a (v i) }
  let L' : A ⊗[K] S →ₗ[A] Fin m → A := Dinv.comp Lg
  have hL'_self : ∀ i, L' ((1 : A) ⊗ₜ[K] c' i) = Pi.single i 1 := fun i ↦ by
    have hself := chartEquiv_apply_apply_self (fun j ↦ (1 : A) ⊗ₜ[K] c j) ⟨Ng.1, Ng.2.1⟩ i
    funext j
    change ((u j)⁻¹ : K) • Lg ((1 : A) ⊗ₜ[K] ((u i : K) • c i)) j =
      (Pi.single i (1 : A) : Fin m → A) j
    rw [TensorProduct.tmul_smul, ← algebraMap_smul A (u i : K), map_smul, Pi.smul_apply,
      algebraMap_smul, hself, smul_smul]
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hji]
  let N' : chart A (fun i ↦ (1 : A) ⊗ₜ[K] c' i) :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[K] c' i)).symm ⟨L', hL'_self⟩
  have hN'_eq : N'.1 = Ng.1 := by
    ext z
    rw [toSubmodule_chartEquiv_symm_apply, ← ker_chartEquiv_apply _ ⟨Ng.1, Ng.2.1⟩,
      LinearMap.mem_ker, LinearMap.mem_ker]
    change Dinv (Lg z) = 0 ↔ Lg z = 0
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change ((u i)⁻¹ : K) • Lg z i = 0 at hi
      calc Lg z i = (u i : K) • (((u i)⁻¹ : K) • Lg z i) := by
            rw [smul_smul, mul_inv_cancel₀ (u i).ne_zero, one_smul]
        _ = 0 := by rw [hi, smul_zero]
    · intro h
      rw [h, map_zero]
  exact (hilbChartHomEquiv K S m c' A).symm ⟨N'.1, N'.2, hN'_eq ▸ Ng.2.2⟩

private lemma hilbChartScaleHom_apply_mk {S A : Type u} [CommRing S] [CommRing A]
    [Algebra K S] [Algebra K A] {m : ℕ} (u : Fin m → Kˣ) (c : Fin m → S)
    (g : HilbChartRing K S m c →ₐ[K] A) (s : S) (i : Fin m) :
    hilbChartScaleHom u c g
      (hilbChartMk K S m (fun j ↦ (u j : K) • c j)
        (ChartAlgebra.universalLinearMap K (fun j ↦ (u j : K) • c j) s i)) =
      ((u i)⁻¹ : K) • g (hilbChartMk K S m c (ChartAlgebra.universalLinearMap K c s i)) := by
  let c' : Fin m → S := fun j ↦ (u j : K) • c j
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c'
    ((hilbChartScaleHom u c g).comp (hilbChartMk K S m c')) s i
  have h2 : chartHomEquiv K c' A ((hilbChartScaleHom u c g).comp (hilbChartMk K S m c')) =
      ⟨(hilbChartHomEquiv K S m c' A (hilbChartScaleHom u c g)).1,
       (hilbChartHomEquiv K S m c' A (hilbChartScaleHom u c g)).2.1⟩ :=
    (chart_hilbChartHomEquiv_eq _ _).symm
  change ((hilbChartScaleHom u c g).comp (hilbChartMk K S m c'))
      (ChartAlgebra.universalLinearMap K c' s i) = _
  rw [← h1, h2]
  have hsub : (⟨(hilbChartHomEquiv K S m c' A (hilbChartScaleHom u c g)).1,
      (hilbChartHomEquiv K S m c' A (hilbChartScaleHom u c g)).2.1⟩ :
      chart A (fun j ↦ (1 : A) ⊗ₜ[K] c' j)) =
      (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[K] c' j)).symm
        ⟨({ toFun := fun v j ↦ ((u j)⁻¹ : K) • v j
            map_add' := fun v w ↦ funext fun j ↦ smul_add _ _ _
            map_smul' := fun a v ↦ funext fun j ↦ smul_comm ((u j)⁻¹ : K) a (v j) } :
            (Fin m → A) →ₗ[A] (Fin m → A)).comp
          (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[K] c j)
            ⟨(hilbChartHomEquiv K S m c A g).1, (hilbChartHomEquiv K S m c A g).2.1⟩).1,
        by
          intro k
          have hself := chartEquiv_apply_apply_self (fun j ↦ (1 : A) ⊗ₜ[K] c j)
            ⟨(hilbChartHomEquiv K S m c A g).1, (hilbChartHomEquiv K S m c A g).2.1⟩ k
          funext j
          change ((u j)⁻¹ : K) • (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[K] c j)
            ⟨(hilbChartHomEquiv K S m c A g).1, (hilbChartHomEquiv K S m c A g).2.1⟩).1
            ((1 : A) ⊗ₜ[K] ((u k : K) • c k)) j = (Pi.single k (1 : A) : Fin m → A) j
          rw [TensorProduct.tmul_smul, ← algebraMap_smul A (u k : K), map_smul, Pi.smul_apply,
            algebraMap_smul, hself, smul_smul]
          by_cases hjk : j = k
          · subst hjk; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hjk]⟩ := by
    apply Subtype.ext
    dsimp only [hilbChartScaleHom]
    rw [Equiv.apply_symm_apply]
  rw [hsub, Equiv.apply_symm_apply]
  change ((u i)⁻¹ : K) • (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[K] c j)
    ⟨(hilbChartHomEquiv K S m c A g).1, (hilbChartHomEquiv K S m c A g).2.1⟩).1
      ((1 : A) ⊗ₜ[K] s) i = _
  rw [chart_hilbChartHomEquiv_eq,
    chartEquiv_chartHomEquiv_apply_tmul c (g.comp (hilbChartMk K S m c)) s i]
  rfl

/-- Scaling each basis element `c i` by a unit `u i : Kˣ` induces a `K`-algebra isomorphism on
`HilbChartRing`. -/
private noncomputable def hilbChartRingScaleEquiv {S : Type u} [CommRing S] [Algebra K S]
    {m : ℕ} (u : Fin m → Kˣ) (c : Fin m → S) :
    HilbChartRing K S m (fun i ↦ (u i : K) • c i) ≃ₐ[K] HilbChartRing K S m c := by
  let c' : Fin m → S := fun i ↦ (u i : K) • c i
  have hc_back : (fun i ↦ ((((u i)⁻¹ : Kˣ) : K)) • c' i) = c := by
    funext i
    simp [c', smul_smul]
  let toMap : HilbChartRing K S m c' →ₐ[K] HilbChartRing K S m c :=
    hilbChartScaleHom u c (AlgHom.id K _)
  let invMap : HilbChartRing K S m c →ₐ[K] HilbChartRing K S m c' :=
    (hilbChartScaleHom (fun i ↦ (u i)⁻¹) c' (AlgHom.id K _)).comp
      (hilbChartRingEqEquiv K hc_back.symm).toAlgHom
  refine AlgEquiv.ofAlgHom toMap invMap ?_ ?_
  · refine Ideal.Quotient.algHom_ext K <| ChartAlgebra.hom_ext K c fun s i ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, ← hilbChartMk_eq,
      invMap, toMap]
    rw [hilbChartRingEqEquiv_apply_mk, hilbChartScaleHom_apply_mk, AlgHom.id_apply, map_smul,
      hilbChartScaleHom_apply_mk, AlgHom.id_apply, smul_smul]
    simp
  · refine Ideal.Quotient.algHom_ext K <| ChartAlgebra.hom_ext K c' fun s i ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, ← hilbChartMk_eq,
      invMap, toMap]
    rw [hilbChartScaleHom_apply_mk, AlgHom.id_apply, map_smul, hilbChartRingEqEquiv_apply_mk,
      map_smul, hilbChartScaleHom_apply_mk, AlgHom.id_apply, smul_smul]
    simp
    rfl

private lemma hilbChartRingScaleEquiv_apply_mk {S : Type u} [CommRing S] [Algebra K S]
    {m : ℕ} (u : Fin m → Kˣ) (c : Fin m → S) (s : S) (i : Fin m) :
    hilbChartRingScaleEquiv u c
      (hilbChartMk K S m (fun j ↦ (u j : K) • c j)
        (ChartAlgebra.universalLinearMap K (fun j ↦ (u j : K) • c j) s i)) =
      ((u i)⁻¹ : K) • hilbChartMk K S m c (ChartAlgebra.universalLinearMap K c s i) := by
  change hilbChartScaleHom u c (AlgHom.id K _) _ = _
  rw [hilbChartScaleHom_apply_mk, AlgHom.id_apply]

/-- Weighted dilation `X ↦ c^{m+1} X`, `Y ↦ c Y` on `K[X, Y]`. -/
private noncomputable def weightedScaleHom (m : ℕ) (c : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    if i = 0 then (c ^ (m + 1)) • MvPolynomial.X 0 else c • MvPolynomial.X 1

private lemma weightedScaleHom_planeMonom (m : ℕ) (c : K) (a b : ℕ) :
    weightedScaleHom m c (planeMonom K a b) =
      (c ^ ((m + 1) * a + b)) • planeMonom K a b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [planeMonom_eq_X_pow, map_mul, map_pow, map_pow]
  simp only [weightedScaleHom, MvPolynomial.aeval_X, ↓reduceIte, h10, smul_pow,
    smul_mul_smul_comm, ← pow_mul, ← pow_add]

/-- Weighted dilation automorphism `X ↦ c^{m+1} X`, `Y ↦ c Y` for `c : Kˣ`. -/
private noncomputable def weightedScaleEquiv (m : ℕ) (c : Kˣ) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (weightedScaleHom m (c : K)) (weightedScaleHom m ((c⁻¹ : Kˣ) : K))
    (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [weightedScaleHom, map_smul, smul_smul])
    (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [weightedScaleHom, map_smul, smul_smul])

end ChartScaling

section WeightedDeformation

variable {K : Type u} [Field K]

private lemma evalMat_conj_diagonal {m : ℕ} (c : Kˣ) (w : Fin m → ℕ)
    (MX MY : Matrix (Fin m) (Fin m) K) (p : MvPolynomial (Fin 2) K) :
    let D : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i ↦ (c : K) ^ w i
    let Dinv : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i ↦ ((c : K) ^ w i)⁻¹
    evalMat (Dinv * (((c : K) ^ (m + 1)) • MX) * D) (Dinv * ((c : K) • MY) * D) p =
      Dinv * evalMat MX MY (weightedScaleHom m (c : K) p) * D := by
  intro D Dinv
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (pow_ne_zero _ c.ne_zero)
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (pow_ne_zero _ c.ne_zero)
  have hpow : ∀ (A : Matrix (Fin m) (Fin m) K) (n : ℕ),
      (Dinv * A * D) ^ n = Dinv * A ^ n * D := by
    intro A n
    induction n with
    | zero => simp [hDinvD]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc Dinv * A ^ n * D * (Dinv * A * D)
          = Dinv * A ^ n * (D * Dinv) * A * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * (A ^ n * A) * D := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [monomial_eq_smul_planeMonom e r, map_smul, weightedScaleHom_planeMonom, evalMat_smul,
      evalMat_smul, evalMat_smul, evalMat_planeMonom, evalMat_planeMonom, hpow, hpow, smul_pow,
      smul_pow]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, ← pow_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dinv, hDDinv, Matrix.one_mul, ← pow_add, Nat.add_comm (e 1)]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, evalMat_add, evalMat_add, h₁, h₂, Matrix.mul_add, Matrix.add_mul]

private lemma evalMat_mulLeft_eq {m : ℕ} (I : Ideal (MvPolynomial (Fin 2) K))
    (bQ : Module.Basis (Fin m) K (MvPolynomial (Fin 2) K ⧸ I)) (q : MvPolynomial (Fin 2) K) :
    evalMat
        (LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 0))))
        (LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 1))))
        q =
      LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I q)) := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Matrix (Fin m) (Fin m) K :=
    (LinearMap.toMatrixAlgEquiv bQ).toAlgHom.comp
      ((Algebra.lmul K (MvPolynomial (Fin 2) K ⧸ I)).comp (Ideal.Quotient.mkₐ K I))
  have hφ : ∀ p : MvPolynomial (Fin 2) K,
      φ p = LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I p)) :=
    fun _ ↦ rfl
  rw [← hφ q]
  induction q using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [monomial_eq_smul_planeMonom e r, evalMat_smul, evalMat_planeMonom, map_smul,
      planeMonom_eq_X_pow, map_mul, map_pow, map_pow, hφ, hφ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  | add q₁ q₂ h₁ h₂ =>
    rw [evalMat_add, map_add, h₁, h₂]

/-- Core smoothness step: over an algebraically closed field `K`, for any ideal `I` of `K[X, Y]`
of finite colength `m ≥ 1`, its `K`-point `ev₁` in the lex-staircase chart belongs to
`smoothDimLocus` of relative dimension `2 * m`. -/
private theorem mem_smoothDimLocus_of_ideal [IsAlgClosed K]
    (I : Ideal (MvPolynomial (Fin 2) K)) [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)]
    (hm_pos : 0 < Module.finrank K (MvPolynomial (Fin 2) K ⧸ I)) :
    let P := MvPolynomial (Fin 2) K
    let m := Module.finrank K (P ⧸ I)
    let d := lexStaircase I
    let eB : Fin m ≃ monomialBox d m :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← lexBasisFinset_eq_monomialBox I, card_lexBasisFinset I])).symm
    let cB : Fin m → P := fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2
    ∃ ev₁ : HilbChartRing K P m cB →ₐ[K] K,
      ((hilbChartHomEquiv K P m cB K ev₁).1.hilbIdeal
        (hilbChartHomEquiv K P m cB K ev₁).2.2).map
        (Algebra.TensorProduct.lid K P).toRingHom = I ∧
      AlgHom.kernelPoint ev₁ ∈
        smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))))
          (2 * m) := by
  let P := MvPolynomial (Fin 2) K
  let m := Module.finrank K (P ⧸ I)
  let d := lexStaircase I
  have hd : Antitone d := antitone_lexStaircase I
  have hr : ∀ a, m ≤ a → d a = 0 := fun a ha ↦ lexStaircase_eq_zero_of_le I ha
  let eB : Fin m ≃ monomialBox d m :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, ← lexBasisFinset_eq_monomialBox I, card_lexBasisFinset I])).symm
  let cB : Fin m → P := fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2
  have hB_mem : ∀ i : Fin m, inLexBasis I (eB i).1 := fun i ↦
    (mem_lexBasisFinset_iff I (eB i).1).1 ((lexBasisFinset_eq_monomialBox I).symm ▸ (eB i).2)
  have hli : LinearIndependent K (fun i : Fin m ↦ Ideal.Quotient.mk I (cB i)) := by
    have h1 := linearIndependent_lexBasis I (lexBasisFinset I)
      (fun p hp ↦ (mem_lexBasisFinset_iff I p).1 hp)
    let e : Fin m ≃ lexBasisFinset I :=
      eB.trans (Equiv.subtypeEquivRight fun p ↦ by rw [lexBasisFinset_eq_monomialBox I])
    exact h1.comp e e.injective
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : Fin m ↦ Ideal.Quotient.mk I (cB i)) := by
    rw [← span_lexBasisFinset_eq_top I]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    let i := eB.symm ⟨p, (lexBasisFinset_eq_monomialBox I) ▸ hp⟩
    refine ⟨i, ?_⟩
    simp [cB, i]
  let bQ : Module.Basis (Fin m) K (P ⧸ I) := Module.Basis.mk hli hsp
  have hbQ_apply : ∀ i : Fin m, bQ i = Ideal.Quotient.mk I (cB i) := fun i ↦
    Module.Basis.mk_apply hli hsp i
  let MX : Matrix (Fin m) (Fin m) K :=
    LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 0)))
  let MY : Matrix (Fin m) (Fin m) K :=
    LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I (MvPolynomial.X 1)))
  have hMcomm : MX * MY = MY * MX := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1
    ext x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    ring
  have h00_mem : (0, 0) ∈ monomialBox d m := by
    rw [← lexBasisFinset_eq_monomialBox I, mem_lexBasisFinset_iff]
    by_contra h00
    have hall : ∀ p : ℕ × ℕ, ¬ inLexBasis I p := fun ⟨a, b⟩ h ↦
      h00 (inLexBasis_mono_left (Nat.zero_le a) (inLexBasis_mono_right (Nat.zero_le b) h))
    have hemp : lexBasisFinset I = ∅ := by
      ext p
      simp only [mem_lexBasisFinset_iff, Finset.notMem_empty, iff_false]
      exact hall p
    have h0 := card_lexBasisFinset I
    rw [hemp, Finset.card_empty] at h0
    exact absurd h0.symm (ne_of_gt hm_pos)
  let i₀ : Fin m := eB.symm ⟨(0, 0), h00_mem⟩
  have hi₀ : (eB i₀).1 = (0, 0) := congrArg Subtype.val (eB.apply_symm_apply ⟨(0, 0), h00_mem⟩)
  have hcB_i₀ : cB i₀ = 1 := by
    simp [cB, hi₀, planeMonom_eq_X_pow]
  let w : Fin m → ℕ := fun i ↦ (m + 1) * (eB i).1.1 + (eB i).1.2
  have hw_lt : ∀ (i : Fin m) (p : ℕ × ℕ), lexLt (eB i).1 p → w i < (m + 1) * p.1 + p.2 := by
    intro i p hlt
    have hb_lt : (eB i).1.2 < m := (lt_of_inLexBasis I (hB_mem i)).2
    rcases hlt with h1 | ⟨h1, h2⟩
    · have : (m + 1) * (eB i).1.1 + (eB i).1.2 < (m + 1) * ((eB i).1.1 + 1) := by
        rw [mul_add, mul_one]; omega
      exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_left (m + 1) h1) (Nat.le_add_right _ _))
    · dsimp only [w]
      rw [h1]
      omega
  have hMX_col_in : ∀ j k : Fin m, (eB k).1 = ((eB j).1.1 + 1, (eB j).1.2) →
      ∀ i : Fin m, MX i j = if i = k then 1 else 0 := by
    intro j k hk i
    have hmul : Ideal.Quotient.mk I (MvPolynomial.X 0) * bQ j = bQ k := by
      rw [hbQ_apply, hbQ_apply, ← map_mul]; congr 1; dsimp only [cB]
      rw [hk, planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ', mul_assoc]
    dsimp only [MX]
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hmul, bQ.repr_self,
      Finsupp.single_apply]
    simp [eq_comm]
  have hMY_col_in : ∀ j k : Fin m, (eB k).1 = ((eB j).1.1, (eB j).1.2 + 1) →
      ∀ i : Fin m, MY i j = if i = k then 1 else 0 := by
    intro j k hk i
    have hmul : Ideal.Quotient.mk I (MvPolynomial.X 1) * bQ j = bQ k := by
      rw [hbQ_apply, hbQ_apply, ← map_mul]; congr 1; dsimp only [cB]
      rw [hk, planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ']; ring
    dsimp only [MY]
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hmul, bQ.repr_self,
      Finsupp.single_apply]
    simp [eq_comm]
  have hMX_col_out : ∀ j : Fin m, ¬ inLexBasis I ((eB j).1.1 + 1, (eB j).1.2) →
      ∀ i : Fin m, MX i j ≠ 0 → w i < w j + (m + 1) := by
    intro j hout i hne
    have hmem := mk_planeMonom_mem_span_lexBasis_lt I hout
    have hmul : Ideal.Quotient.mk I (MvPolynomial.X 0) * bQ j =
        Ideal.Quotient.mk I (planeMonom K ((eB j).1.1 + 1) (eB j).1.2) := by
      rw [hbQ_apply, ← map_mul]; congr 1; dsimp only [cB]
      rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ', mul_assoc]
    have hsub : Submodule.span K ((fun q : ℕ × ℕ ↦ Ideal.Quotient.mk I (planeMonom K q.1 q.2)) ''
        {q | inLexBasis I q ∧ lexLt q ((eB j).1.1 + 1, (eB j).1.2)}) ≤
        Submodule.span K (bQ '' {k : Fin m | lexLt (eB k).1 ((eB j).1.1 + 1, (eB j).1.2)}) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, ⟨hq, hlt⟩, rfl⟩
      let k : Fin m := eB.symm ⟨q, by
        rw [← lexBasisFinset_eq_monomialBox I, mem_lexBasisFinset_iff]; exact hq⟩
      have hk : (eB k).1 = q := congrArg Subtype.val (eB.apply_symm_apply _)
      refine Submodule.subset_span ⟨k, show lexLt (eB k).1 _ from hk.symm ▸ hlt, ?_⟩
      rw [hbQ_apply]; simp [cB, hk]
    have hmem2 := hsub hmem
    rw [← hmul] at hmem2
    have hcoord : lexLt (eB i).1 ((eB j).1.1 + 1, (eB j).1.2) := by
      by_contra hnot
      have hzero : bQ.repr (Ideal.Quotient.mk I (MvPolynomial.X 0) * bQ j) i = 0 := by
        let f : P ⧸ I →ₗ[K] K := (Finsupp.lapply i).comp bQ.repr.toLinearMap
        have hle : Submodule.span K (bQ '' {k : Fin m |
            lexLt (eB k).1 ((eB j).1.1 + 1, (eB j).1.2)}) ≤ LinearMap.ker f := by
          rw [Submodule.span_le]
          rintro _ ⟨k, hk, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]
          change bQ.repr (bQ k) i = 0
          rw [bQ.repr_self, Finsupp.single_apply]
          have hki : k ≠ i := fun heq ↦ hnot (heq ▸ hk)
          simp [hki]
        exact hle hmem2
      exact hne (by
        dsimp only [MX]; rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]; exact hzero)
    have hlt := hw_lt i ((eB j).1.1 + 1, (eB j).1.2) hcoord
    dsimp only [w] at hlt ⊢
    rw [Nat.mul_add, Nat.mul_one] at hlt; omega
  have hMY_col_out : ∀ j : Fin m, ¬ inLexBasis I ((eB j).1.1, (eB j).1.2 + 1) →
      ∀ i : Fin m, MY i j ≠ 0 → w i < w j + 1 := by
    intro j hout i hne
    have hmem := mk_planeMonom_mem_span_lexBasis_lt I hout
    have hmul : Ideal.Quotient.mk I (MvPolynomial.X 1) * bQ j =
        Ideal.Quotient.mk I (planeMonom K (eB j).1.1 ((eB j).1.2 + 1)) := by
      rw [hbQ_apply, ← map_mul]; congr 1; dsimp only [cB]
      rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ']; ring
    have hsub : Submodule.span K ((fun q : ℕ × ℕ ↦ Ideal.Quotient.mk I (planeMonom K q.1 q.2)) ''
        {q | inLexBasis I q ∧ lexLt q ((eB j).1.1, (eB j).1.2 + 1)}) ≤
        Submodule.span K (bQ '' {k : Fin m | lexLt (eB k).1 ((eB j).1.1, (eB j).1.2 + 1)}) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, ⟨hq, hlt⟩, rfl⟩
      let k : Fin m := eB.symm ⟨q, by
        rw [← lexBasisFinset_eq_monomialBox I, mem_lexBasisFinset_iff]; exact hq⟩
      have hk : (eB k).1 = q := congrArg Subtype.val (eB.apply_symm_apply _)
      refine Submodule.subset_span ⟨k, show lexLt (eB k).1 _ from hk.symm ▸ hlt, ?_⟩
      rw [hbQ_apply]; simp [cB, hk]
    have hmem2 := hsub hmem
    rw [← hmul] at hmem2
    have hcoord : lexLt (eB i).1 ((eB j).1.1, (eB j).1.2 + 1) := by
      by_contra hnot
      have hzero : bQ.repr (Ideal.Quotient.mk I (MvPolynomial.X 1) * bQ j) i = 0 := by
        let f : P ⧸ I →ₗ[K] K := (Finsupp.lapply i).comp bQ.repr.toLinearMap
        have hle : Submodule.span K (bQ '' {k : Fin m |
            lexLt (eB k).1 ((eB j).1.1, (eB j).1.2 + 1)}) ≤ LinearMap.ker f := by
          rw [Submodule.span_le]
          rintro _ ⟨k, hk, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]
          change bQ.repr (bQ k) i = 0
          rw [bQ.repr_self, Finsupp.single_apply]
          have hki : k ≠ i := fun heq ↦ hnot (heq ▸ hk)
          simp [hki]
        exact hle hmem2
      exact hne (by
        dsimp only [MY]; rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]; exact hzero)
    have hlt := hw_lt i ((eB j).1.1, (eB j).1.2 + 1) hcoord
    dsimp only [w] at hlt ⊢; omega
  have hMX_wt : ∀ i j : Fin m, MX i j ≠ 0 → w i ≤ w j + (m + 1) := by
    intro i j hne
    by_cases hin : inLexBasis I ((eB j).1.1 + 1, (eB j).1.2)
    · let k : Fin m := eB.symm ⟨((eB j).1.1 + 1, (eB j).1.2),
        (Finset.ext_iff.1 (lexBasisFinset_eq_monomialBox I) _).1
          ((mem_lexBasisFinset_iff I _).2 hin)⟩
      have hk : (eB k).1 = ((eB j).1.1 + 1, (eB j).1.2) :=
        congrArg Subtype.val (eB.apply_symm_apply _)
      have hik : i = k := by
        by_contra hneq; exact hne (by simp [hMX_col_in j k hk i, hneq])
      subst hik; dsimp only [w]; rw [hk]; dsimp only; rw [Nat.mul_add, Nat.mul_one]; omega
    · exact le_of_lt (hMX_col_out j hin i hne)
  have hMY_wt : ∀ i j : Fin m, MY i j ≠ 0 → w i ≤ w j + 1 := by
    intro i j hne
    by_cases hin : inLexBasis I ((eB j).1.1, (eB j).1.2 + 1)
    · let k : Fin m := eB.symm ⟨((eB j).1.1, (eB j).1.2 + 1),
        (Finset.ext_iff.1 (lexBasisFinset_eq_monomialBox I) _).1
          ((mem_lexBasisFinset_iff I _).2 hin)⟩
      have hk : (eB k).1 = ((eB j).1.1, (eB j).1.2 + 1) :=
        congrArg Subtype.val (eB.apply_symm_apply _)
      have hik : i = k := by
        by_contra hneq; exact hne (by simp [hMY_col_in j k hk i, hneq])
      subst hik; dsimp only [w]; rw [hk]; dsimp only; omega
    · exact le_of_lt (hMY_col_out j hin i hne)
  let TX : Matrix (Fin m) (Fin m) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C (MX i j) * Polynomial.X ^ (w j + (m + 1) - w i)
  let TY : Matrix (Fin m) (Fin m) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C (MY i j) * Polynomial.X ^ (w j + 1 - w i)
  have hTcomm : TX * TY = TY * TX := by
    ext i k
    simp only [Matrix.mul_apply, TX, TY, Matrix.of_apply]
    have h1 : ∑ j : Fin m,
          (Polynomial.C (MX i j) * Polynomial.X ^ (w j + (m + 1) - w i)) *
          (Polynomial.C (MY j k) * Polynomial.X ^ (w k + 1 - w j)) =
        Polynomial.C ((MX * MY) i k) * Polynomial.X ^ (w k + (m + 2) - w i) := by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : MX i j = 0 ∨ MY j k = 0
      · rcases h0 with h | h <;> simp [h]
      · push Not at h0
        have hw1 := hMX_wt i j h0.1
        have hw2 := hMY_wt j k h0.2
        have hexp : (w j + (m + 1) - w i) + (w k + 1 - w j) = w k + (m + 2) - w i := by omega
        rw [map_mul]
        calc Polynomial.C (MX i j) * Polynomial.X ^ (w j + (m + 1) - w i) *
              (Polynomial.C (MY j k) * Polynomial.X ^ (w k + 1 - w j))
            = Polynomial.C (MX i j) * Polynomial.C (MY j k) *
              (Polynomial.X ^ (w j + (m + 1) - w i) * Polynomial.X ^ (w k + 1 - w j)) := by ring
          _ = _ := by rw [← pow_add, hexp]
    have h2 : ∑ j : Fin m,
          (Polynomial.C (MY i j) * Polynomial.X ^ (w j + 1 - w i)) *
          (Polynomial.C (MX j k) * Polynomial.X ^ (w k + (m + 1) - w j)) =
        Polynomial.C ((MY * MX) i k) * Polynomial.X ^ (w k + (m + 2) - w i) := by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : MY i j = 0 ∨ MX j k = 0
      · rcases h0 with h | h <;> simp [h]
      · push Not at h0
        have hw1 := hMY_wt i j h0.1
        have hw2 := hMX_wt j k h0.2
        have hexp : (w j + 1 - w i) + (w k + (m + 1) - w j) = w k + (m + 2) - w i := by omega
        rw [map_mul]
        calc Polynomial.C (MY i j) * Polynomial.X ^ (w j + 1 - w i) *
              (Polynomial.C (MX j k) * Polynomial.X ^ (w k + (m + 1) - w j))
            = Polynomial.C (MY i j) * Polynomial.C (MX j k) *
              (Polynomial.X ^ (w j + 1 - w i) * Polynomial.X ^ (w k + (m + 1) - w j)) := by ring
          _ = _ := by rw [← pow_add, hexp]
    rw [h1, h2, hMcomm]
  let v₀ : Fin m → Polynomial K := Pi.single i₀ 1
  have hTX_single : ∀ j k : Fin m, (eB k).1 = ((eB j).1.1 + 1, (eB j).1.2) →
      TX.mulVec (Pi.single j 1) = Pi.single k 1 := by
    intro j k hk
    funext i
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change Polynomial.C (MX i j) * Polynomial.X ^ (w j + (m + 1) - w i) =
      (Pi.single k (1 : Polynomial K) : Fin m → Polynomial K) i
    rw [hMX_col_in j k hk i]
    by_cases hik : i = k
    · subst hik
      have hw : w i = w j + (m + 1) := by
        dsimp only [w]; rw [hk]; dsimp only; rw [Nat.mul_add, Nat.mul_one]; omega
      simp [hw]
    · simp [hik]
  have hTY_single : ∀ j k : Fin m, (eB k).1 = ((eB j).1.1, (eB j).1.2 + 1) →
      TY.mulVec (Pi.single j 1) = Pi.single k 1 := by
    intro j k hk
    funext i
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change Polynomial.C (MY i j) * Polynomial.X ^ (w j + 1 - w i) =
      (Pi.single k (1 : Polynomial K) : Fin m → Polynomial K) i
    rw [hMY_col_in j k hk i]
    by_cases hik : i = k
    · subst hik
      have hw : w i = w j + 1 := by dsimp only [w]; rw [hk]; dsimp only; omega
      simp [hw]
    · simp [hik]
  have heval_box : ∀ (a b : ℕ) (hmem : (a, b) ∈ monomialBox d m),
      evalVec TX TY v₀ (planeMonom K a b) = Pi.single (eB.symm ⟨(a, b), hmem⟩) 1 := by
    intro a b
    induction a with
    | zero =>
      induction b with
      | zero =>
        intro hmem
        rw [evalVec_planeMonom, pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mulVec]
      | succ b ihb =>
        intro hmem
        have hmem' : (0, b) ∈ monomialBox d m :=
          (lexBasisFinset_eq_monomialBox I) ▸ (mem_lexBasisFinset_iff I _).2
            (inLexBasis_down_right ((mem_lexBasisFinset_iff I _).1
              ((lexBasisFinset_eq_monomialBox I).symm ▸ hmem)))
        have hstep : planeMonom K 0 (b + 1) = MvPolynomial.X 1 * planeMonom K 0 b := by
          rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_zero, one_mul, one_mul, pow_succ']
        rw [hstep, evalVec_mul hTcomm, ihb hmem']
        have hY : evalMat (K := K) TX TY (MvPolynomial.X 1) = TY := by
          have : MvPolynomial.X 1 = planeMonom K 0 1 := by simp [planeMonom_eq_X_pow]
          rw [this, evalMat_planeMonom, pow_zero, pow_one, Matrix.one_mul]
        rw [hY]; refine hTY_single _ _ ?_; simp
    | succ a iha =>
      intro hmem
      have hmem' : (a, b) ∈ monomialBox d m :=
        (lexBasisFinset_eq_monomialBox I) ▸ (mem_lexBasisFinset_iff I _).2
          (inLexBasis_down_left ((mem_lexBasisFinset_iff I _).1
            ((lexBasisFinset_eq_monomialBox I).symm ▸ hmem)))
      have hstep : planeMonom K (a + 1) b = MvPolynomial.X 0 * planeMonom K a b := by
        rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ', mul_assoc]
      rw [hstep, evalVec_mul hTcomm, iha hmem']
      have hX : evalMat (K := K) TX TY (MvPolynomial.X 0) = TX := by
        have : MvPolynomial.X 0 = planeMonom K 1 0 := by simp [planeMonom_eq_X_pow]
        rw [this, evalMat_planeMonom, pow_one, pow_zero, Matrix.mul_one]
      rw [hX]; refine hTX_single _ _ ?_; simp
  have hU_eq_one : evalBasisMatrix TX TY v₀ cB = 1 := by
    ext j i
    have hη : (⟨((eB i).1.1, (eB i).1.2), (eB i).2⟩ : monomialBox d m) = eB i := rfl
    simp only [evalBasisMatrix_apply, cB, heval_box (eB i).1.1 (eB i).1.2 (eB i).2, hη,
      Equiv.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
  have hU : IsUnit (evalBasisMatrix TX TY v₀ cB).det := by
    rw [hU_eq_one, Matrix.det_one]; exact isUnit_one
  let δ : HilbChartRing K P m cB →ₐ[K] Polynomial K :=
    hilbChartHomOfMatrices TX TY hTcomm v₀ cB hU
  have hcomm_eval : ∀ r : K,
      TX.map (Polynomial.aeval r) * TY.map (Polynomial.aeval r) =
        TY.map (Polynomial.aeval r) * TX.map (Polynomial.aeval r) := fun r ↦ by
    have h1 := ((Polynomial.aeval r).toRingHom.mapMatrix).map_mul TX TY
    have h2 := ((Polynomial.aeval r).toRingHom.mapMatrix).map_mul TY TX
    change (Polynomial.aeval r).toRingHom.mapMatrix TX *
        (Polynomial.aeval r).toRingHom.mapMatrix TY =
      (Polynomial.aeval r).toRingHom.mapMatrix TY * (Polynomial.aeval r).toRingHom.mapMatrix TX
    rw [← h1, ← h2, hTcomm]
  have hU_eval : ∀ r : K,
      evalBasisMatrix (TX.map (Polynomial.aeval r)) (TY.map (Polynomial.aeval r))
        ((Polynomial.aeval r) ∘ v₀) cB = 1 := fun r ↦ by
    rw [← evalBasisMatrix_map (Polynomial.aeval r), hU_eq_one]
    exact (Polynomial.aeval r).toRingHom.mapMatrix.map_one
  have hU_unit_eval : ∀ r : K,
      IsUnit (evalBasisMatrix (TX.map (Polynomial.aeval r)) (TY.map (Polynomial.aeval r))
        ((Polynomial.aeval r) ∘ v₀) cB).det := fun r ↦ by
    rw [hU_eval r, Matrix.det_one]; exact isUnit_one
  let ev₀ : HilbChartRing K P m cB →ₐ[K] K := (Polynomial.aeval (0 : K)).comp δ
  let ev₁ : HilbChartRing K P m cB →ₐ[K] K := (Polynomial.aeval (1 : K)).comp δ
  have hTX1 : TX.map (Polynomial.aeval (1 : K)) = MX := by ext i j; simp [TX]
  have hTY1 : TY.map (Polynomial.aeval (1 : K)) = MY := by ext i j; simp [TY]
  have hv1 : (Polynomial.aeval (1 : K)) ∘ v₀ = Pi.single i₀ (1 : K) := by
    funext i; by_cases h : i = i₀
    · subst h; simp [v₀]
    · simp [v₀, Pi.single_eq_of_ne h]
  have heval1 : ∀ p : P,
      evalVec (TX.map (Polynomial.aeval (1 : K))) (TY.map (Polynomial.aeval (1 : K)))
        ((Polynomial.aeval (1 : K)) ∘ v₀) p =
        bQ.repr (Ideal.Quotient.mk I p) := by
    intro p
    rw [hTX1, hTY1, hv1, evalVec_def, evalMat_mulLeft_eq I bQ p]
    have hv : (Pi.single i₀ (1 : K) : Fin m → K) = bQ.repr (1 : P ⧸ I) := by
      have h1 : (1 : P ⧸ I) = bQ i₀ := by rw [hbQ_apply, hcB_i₀, map_one]
      rw [h1, bQ.repr_self]
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi]
    rw [hv]
    change (LinearMap.toMatrix bQ bQ (LinearMap.mulLeft K (Ideal.Quotient.mk I p))).mulVec
      (bQ.repr (1 : P ⧸ I)) = bQ.repr (Ideal.Quotient.mk I p)
    rw [LinearMap.toMatrix_mulVec_repr]
    simp only [LinearMap.mulLeft_apply, mul_one]
  have hI1 : ((hilbChartHomEquiv K P m cB K ev₁).1.hilbIdeal
      (hilbChartHomEquiv K P m cB K ev₁).2.2).map
      (Algebra.TensorProduct.lid K P).toRingHom = I := by
    have hev1_eq : ev₁ = hilbChartHomOfMatrices (TX.map (Polynomial.aeval 1))
        (TY.map (Polynomial.aeval 1)) (hcomm_eval 1) ((Polynomial.aeval 1) ∘ v₀) cB
        (hU_unit_eval 1) :=
      comp_hilbChartHomOfMatrices (Polynomial.aeval 1) TX TY hTcomm v₀ cB hU
        (hcomm_eval 1) (hU_unit_eval 1)
    ext p
    rw [hev1_eq, mem_hilbIdeal_hilbChartHomOfMatrices_iff, heval1 p]
    constructor
    · intro h
      have h0 : Ideal.Quotient.mk I p = 0 := bQ.repr.injective (by
        ext i; exact (congrFun h i).trans (by simp))
      exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    · intro hp
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
      rfl
  have hI0 : ((hilbChartHomEquiv K P m cB K ev₀).1.hilbIdeal
      (hilbChartHomEquiv K P m cB K ev₀).2.2).map
      (Algebra.TensorProduct.lid K P).toRingHom = staircaseIdeal K d hd := by
    let TX0 := TX.map (Polynomial.aeval (0 : K))
    let TY0 := TY.map (Polynomial.aeval (0 : K))
    let v0K : Fin m → K := (Polynomial.aeval (0 : K)) ∘ v₀
    have hev0_eq : ev₀ = hilbChartHomOfMatrices TX0 TY0 (hcomm_eval 0) v0K cB (hU_unit_eval 0) :=
      comp_hilbChartHomOfMatrices (Polynomial.aeval 0) TX TY hTcomm v₀ cB hU
        (hcomm_eval 0) (hU_unit_eval 0)
    have hTX0_out : ∀ j : Fin m, ¬ inLexBasis I ((eB j).1.1 + 1, (eB j).1.2) →
        TX0.mulVec (Pi.single j 1) = 0 := fun j hout ↦ by
      funext i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        TX0, Matrix.map_apply, TX, Matrix.of_apply, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Pi.zero_apply]
      by_cases h0 : MX i j = 0
      · simp [h0]
      · have hlt := hMX_col_out j hout i h0
        have hpos : w j + (m + 1) - w i ≠ 0 := by omega
        simp [zero_pow hpos]
    have hTY0_out : ∀ j : Fin m, ¬ inLexBasis I ((eB j).1.1, (eB j).1.2 + 1) →
        TY0.mulVec (Pi.single j 1) = 0 := fun j hout ↦ by
      funext i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        TY0, Matrix.map_apply, TY, Matrix.of_apply, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Pi.zero_apply]
      by_cases h0 : MY i j = 0
      · simp [h0]
      · have hlt := hMY_col_out j hout i h0
        have hpos : w j + 1 - w i ≠ 0 := by omega
        simp [zero_pow hpos]
    have heval0_monom : ∀ a b : ℕ,
        evalVec TX0 TY0 v0K (planeMonom K a b) =
          if hmem : (a, b) ∈ monomialBox d m then Pi.single (eB.symm ⟨(a, b), hmem⟩) 1 else 0 := by
      intro a b
      by_cases hmem : (a, b) ∈ monomialBox d m
      · simp only [hmem, ↓reduceDIte]
        have hmap := (evalVec_map (Polynomial.aeval (0 : K)) TX TY v₀ (planeMonom K a b)).symm
        rw [heval_box a b hmem] at hmap
        rw [hmap]
        funext i
        by_cases h : i = eB.symm ⟨(a, b), hmem⟩
        · subst h; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h]
      · simp only [hmem, ↓reduceDIte]
        induction a generalizing b with
        | zero =>
          induction b with
          | zero => exact absurd h00_mem hmem
          | succ b ihb =>
            have hstep : planeMonom K 0 (b + 1) = MvPolynomial.X 1 * planeMonom K 0 b := by
              rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_zero, one_mul, one_mul, pow_succ']
            have hY0 : evalMat TX0 TY0 (MvPolynomial.X (R := K) 1) = TY0 := by
              have : MvPolynomial.X (R := K) 1 = planeMonom K 0 1 := by simp [planeMonom_eq_X_pow]
              rw [this, evalMat_planeMonom, pow_zero, pow_one, Matrix.one_mul]
            rw [hstep, evalVec_mul (hcomm_eval 0), hY0]
            by_cases hb : (0, b) ∈ monomialBox d m
            · have hprev : evalVec TX0 TY0 v0K (planeMonom K 0 b) =
                  Pi.single (eB.symm ⟨(0, b), hb⟩) 1 := by
                have hmap :=
                  (evalVec_map (Polynomial.aeval (0 : K)) TX TY v₀ (planeMonom K 0 b)).symm
                rw [heval_box 0 b hb] at hmap
                rw [hmap]
                funext i
                by_cases h : i = eB.symm ⟨(0, b), hb⟩
                · subst h; simp [Pi.single_eq_same]
                · simp [Pi.single_eq_of_ne h]
              rw [hprev]
              refine hTY0_out (eB.symm ⟨(0, b), hb⟩) ?_
              have heq : (eB (eB.symm ⟨(0, b), hb⟩)).1 = (0, b) :=
                congrArg Subtype.val (eB.apply_symm_apply _)
              rw [heq]
              intro hin
              exact hmem ((lexBasisFinset_eq_monomialBox I) ▸ (mem_lexBasisFinset_iff I _).2 hin)
            · rw [ihb hb, Matrix.mulVec_zero]
        | succ a iha =>
          have hstep : planeMonom K (a + 1) b = MvPolynomial.X 0 * planeMonom K a b := by
            rw [planeMonom_eq_X_pow, planeMonom_eq_X_pow, pow_succ', mul_assoc]
          have hX0 : evalMat TX0 TY0 (MvPolynomial.X (R := K) 0) = TX0 := by
            have : MvPolynomial.X (R := K) 0 = planeMonom K 1 0 := by simp [planeMonom_eq_X_pow]
            rw [this, evalMat_planeMonom, pow_one, pow_zero, Matrix.mul_one]
          rw [hstep, evalVec_mul (hcomm_eval 0), hX0]
          by_cases ha : (a, b) ∈ monomialBox d m
          · have hprev : evalVec TX0 TY0 v0K (planeMonom K a b) =
                Pi.single (eB.symm ⟨(a, b), ha⟩) 1 := by
              have hmap :=
                (evalVec_map (Polynomial.aeval (0 : K)) TX TY v₀ (planeMonom K a b)).symm
              rw [heval_box a b ha] at hmap
              rw [hmap]
              funext i
              by_cases h : i = eB.symm ⟨(a, b), ha⟩
              · subst h; simp [Pi.single_eq_same]
              · simp [Pi.single_eq_of_ne h]
            rw [hprev]
            refine hTX0_out (eB.symm ⟨(a, b), ha⟩) ?_
            have heq : (eB (eB.symm ⟨(a, b), ha⟩)).1 = (a, b) :=
              congrArg Subtype.val (eB.apply_symm_apply _)
            rw [heq]
            intro hin
            exact hmem ((lexBasisFinset_eq_monomialBox I) ▸ (mem_lexBasisFinset_iff I _).2 hin)
          · rw [iha b ha, Matrix.mulVec_zero]
    ext p
    rw [hev0_eq, mem_hilbIdeal_hilbChartHomOfMatrices_iff, mem_staircaseIdeal_iff]
    have hp_vec : ∀ i : Fin m, evalVec TX0 TY0 v0K p i =
        p.coeff (planeDeg (eB i).1.1 (eB i).1.2) := by
      intro i
      induction p using MvPolynomial.induction_on' with
      | monomial e r =>
        rw [monomial_eq_smul_planeMonom e r, evalVec_smul, Pi.smul_apply, Algebra.algebraMap_self,
          RingHom.id_apply, smul_eq_mul, heval0_monom, MvPolynomial.coeff_smul, smul_eq_mul,
          coeff_planeMonom]
        by_cases hmem : (e 0, e 1) ∈ monomialBox d m
        · simp only [hmem, ↓reduceDIte, Pi.single_apply]
          by_cases h : i = eB.symm ⟨(e 0, e 1), hmem⟩
          · subst h
            simp
          · have hne' : ¬ (e 0 = (eB i).1.1 ∧ e 1 = (eB i).1.2) := fun ⟨h0, h1⟩ ↦
              h (eB.injective (Subtype.ext (by simp [h0, h1])))
            simp [h, hne']
        · simp only [hmem, ↓reduceDIte, Pi.zero_apply, mul_zero]
          have hne' : ¬ (e 0 = (eB i).1.1 ∧ e 1 = (eB i).1.2) := fun ⟨h0, h1⟩ ↦
            hmem (by rw [h0, h1]; exact (eB i).2)
          simp [hne']
      | add p₁ p₂ h₁ h₂ =>
        rw [evalVec_add, Pi.add_apply, h₁, h₂]
        exact (map_add (MvPolynomial.lcoeff K _) p₁ p₂).symm
    constructor
    · intro h a b hb
      have hmem : (a, b) ∈ monomialBox d m := (mem_monomialBox_iff hd hr).2 hb
      let i := eB.symm ⟨(a, b), hmem⟩
      have hi := congrFun h i
      rw [hp_vec i] at hi
      simpa [i] using hi
    · intro h
      funext i
      rw [hp_vec i]
      exact h (eB i).1.1 (eB i).1.2 ((mem_monomialBox_iff hd hr).1 (eB i).2)
  have hmem0 : AlgHom.kernelPoint ev₀ ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))))
        (2 * m) :=
    mem_smoothDimLocus_staircaseIdeal hd hr eB ev₀ hI0
  let gδ : Spec (.of (Polynomial K)) ⟶ Spec (.of (HilbChartRing K P m cB)) :=
    Spec.map (CommRingCat.ofHom δ.toRingHom)
  let W : (Spec (.of (Polynomial K))).Opens :=
    gδ ⁻¹ᵁ smoothDimLocus
      (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m)
  have h0_mem_W : AlgHom.kernelPoint (Polynomial.aeval (0 : K)) ∈ W := by
    change gδ (AlgHom.kernelPoint (Polynomial.aeval (0 : K))) ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m)
    have hpt : gδ (AlgHom.kernelPoint (Polynomial.aeval (0 : K))) = AlgHom.kernelPoint ev₀ := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext x
      change δ x ∈ (AlgHom.kernelPoint (Polynomial.aeval (0 : K))).asIdeal ↔ ev₀ x = 0
      rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
      rfl
    rw [hpt]
    exact hmem0
  obtain ⟨f, hf_sub, hf_mem⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial K)).exists_subset_of_mem_open
      h0_mem_W W.isOpen
  obtain ⟨f_poly, rfl⟩ := hf_sub
  have hf_ne : f_poly ≠ 0 := by
    intro h0
    subst h0
    exact hf_mem.1 (Ideal.zero_mem _)
  have hfx_ne : f_poly * Polynomial.X ≠ 0 := mul_ne_zero hf_ne Polynomial.X_ne_zero
  have hroots_fin : { r : K | r ∈ (f_poly * Polynomial.X).roots }.Finite :=
    Multiset.finite_toSet _
  obtain ⟨c_val, -, hc_not_root⟩ := (Set.infinite_univ.sdiff hroots_fin).nonempty
  have hc_eval : (f_poly * Polynomial.X).eval c_val ≠ 0 := fun h0 ↦
    hc_not_root ((Polynomial.mem_roots hfx_ne).2 h0)
  have hf_eval_ne : f_poly.eval c_val ≠ 0 := fun h ↦ hc_eval (by simp [h])
  have hc_ne : c_val ≠ 0 := fun h ↦ hc_eval (by simp [h])
  let c : Kˣ := Units.mk0 c_val hc_ne
  let evc : HilbChartRing K P m cB →ₐ[K] K := (Polynomial.aeval (c : K)).comp δ
  have hmem_c : AlgHom.kernelPoint evc ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))))
        (2 * m) := by
    have hpt_W : AlgHom.kernelPoint (Polynomial.aeval (c : K)) ∈ W := by
      refine hf_mem.2 ?_
      change AlgHom.kernelPoint (Polynomial.aeval (c : K)) ∈ PrimeSpectrum.basicOpen f_poly
      rw [AlgHom.kernelPoint_mem_basicOpen_iff]
      simpa [c] using hf_eval_ne
    have hpt : gδ (AlgHom.kernelPoint (Polynomial.aeval (c : K))) = AlgHom.kernelPoint evc := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext x
      change δ x ∈ (AlgHom.kernelPoint (Polynomial.aeval (c : K))).asIdeal ↔ evc x = 0
      rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
      rfl
    exact hpt ▸ hpt_W
  have hscale_eq : (fun i ↦ weightedScaleEquiv m c (cB ((Equiv.refl (Fin m)).symm i))) =
      fun i ↦ ((c ^ w i : Kˣ) : K) • cB i := by
    funext i
    change weightedScaleHom m (c : K) (planeMonom K (eB i).1.1 (eB i).1.2) = _
    rw [weightedScaleHom_planeMonom]
    simp [cB, w]
  let τ : HilbChartRing K P m cB ≃ₐ[K] HilbChartRing K P m cB :=
    (hilbChartRingCongrEquiv K (weightedScaleEquiv m c) (Equiv.refl _) cB).trans
      ((hilbChartRingEqEquiv K hscale_eq).trans
        (hilbChartRingScaleEquiv (fun i ↦ c ^ w i) cB))
  have hcomp_τ : ev₁.comp τ.toAlgHom = evc := by
    have hev1_eq : ev₁ = hilbChartHomOfMatrices (TX.map (Polynomial.aeval 1))
        (TY.map (Polynomial.aeval 1)) (hcomm_eval 1) ((Polynomial.aeval 1) ∘ v₀) cB
        (hU_unit_eval 1) :=
      comp_hilbChartHomOfMatrices (Polynomial.aeval 1) TX TY hTcomm v₀ cB hU
        (hcomm_eval 1) (hU_unit_eval 1)
    have hevc_eq : evc = hilbChartHomOfMatrices (TX.map (Polynomial.aeval (c : K)))
        (TY.map (Polynomial.aeval (c : K))) (hcomm_eval (c : K))
        ((Polynomial.aeval (c : K)) ∘ v₀) cB (hU_unit_eval (c : K)) :=
      comp_hilbChartHomOfMatrices (Polynomial.aeval (c : K)) TX TY hTcomm v₀ cB hU
        (hcomm_eval (c : K)) (hU_unit_eval (c : K))
    let D : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i ↦ (c : K) ^ w i
    let Dinv : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i ↦ ((c : K) ^ w i)⁻¹
    have hTXc : TX.map (Polynomial.aeval (c : K)) = Dinv * (((c : K) ^ (m + 1)) • MX) * D := by
      ext i j
      simp only [Matrix.map_apply, TX, Matrix.of_apply, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
      by_cases h0 : MX i j = 0
      · simp [h0]
      · have hw := hMX_wt i j h0
        have hpow_eq : (c : K) ^ (w j + (m + 1) - w i) =
            ((c : K) ^ w i)⁻¹ * (c : K) ^ (m + 1) * (c : K) ^ w j := by
          rw [mul_assoc, ← pow_add, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ c.ne_zero), ← pow_add]
          congr 1; omega
        rw [hpow_eq]; ring
    have hTYc : TY.map (Polynomial.aeval (c : K)) = Dinv * ((c : K) • MY) * D := by
      ext i j
      simp only [Matrix.map_apply, TY, Matrix.of_apply, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
      by_cases h0 : MY i j = 0
      · simp [h0]
      · have hw := hMY_wt i j h0
        have hpow_eq : (c : K) ^ (w j + 1 - w i) =
            ((c : K) ^ w i)⁻¹ * (c : K) * (c : K) ^ w j := by
          rw [mul_assoc, ← pow_succ', eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ c.ne_zero), ← pow_add]
          congr 1; omega
        rw [hpow_eq]; ring
    have hvc : (Polynomial.aeval (c : K)) ∘ v₀ = Pi.single i₀ (1 : K) := by
      funext i
      by_cases h : i = i₀
      · subst h; simp [v₀]
      · simp [v₀, Pi.single_eq_of_ne h]
    have hDv0 : D.mulVec (Pi.single i₀ (1 : K)) = Pi.single i₀ (1 : K) := by
      funext i
      have hwi0 : w i₀ = 0 := by simp [w, hi₀]
      by_cases h : i = i₀
      · subst h; simp [D, Matrix.mulVec_diagonal, hwi0, Pi.single_eq_same]
      · simp [D, Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]
    refine Ideal.Quotient.algHom_ext K <| ChartAlgebra.hom_ext K cB fun p i ↦ ?_
    simp only [AlgHom.comp_apply, ← hilbChartMk_eq]
    change ev₁ (τ _) = evc _
    dsimp only [τ]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hilbChartRingCongrEquiv_apply_mk,
      hilbChartRingEqEquiv_apply_mk, hilbChartRingScaleEquiv_apply_mk, Equiv.refl_apply,
      map_smul, hev1_eq, hevc_eq, hilbChartHomOfMatrices_apply_mk,
      hilbChartHomOfMatrices_apply_mk, hU_eval 1, hU_eval (c : K), inv_one,
      Matrix.one_mulVec, Matrix.one_mulVec, hTX1, hTY1, hv1, hTXc, hTYc, hvc]
    change ((c : K) ^ w i)⁻¹ * evalVec MX MY (Pi.single i₀ 1) (weightedScaleHom m (c : K) p) i =
      evalVec (Dinv * (((c : K) ^ (m + 1)) • MX) * D) (Dinv * ((c : K) • MY) * D)
        (Pi.single i₀ 1) p i
    rw [evalVec_def, evalVec_def, evalMat_conj_diagonal c w MX MY p, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hDv0]
    simp [Matrix.mulVec_diagonal]
  let iso : Spec (.of (HilbChartRing K P m cB)) ≅ Spec (.of (HilbChartRing K P m cB)) :=
    Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op
  have hcomm_iso : iso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))) := by
    change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r; exact τ.commutes r
  have hpre := preimage_smoothDimLocus_eq iso
    (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m)
  rw [hcomm_iso] at hpre
  have himg : iso.hom (AlgHom.kernelPoint ev₁) = AlgHom.kernelPoint evc := by
    apply PrimeSpectrum.ext
    rw [AlgHom.kernelPoint_asIdeal]
    ext x
    change τ x ∈ (AlgHom.kernelPoint ev₁).asIdeal ↔ evc x = 0
    rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
    change ev₁ (τ.toAlgHom x) = 0 ↔ evc x = 0
    rw [← AlgHom.comp_apply (φ₁ := ev₁) (φ₂ := τ.toAlgHom), hcomp_τ]
  refine ⟨ev₁, hI1, ?_⟩
  have hmem_pre : AlgHom.kernelPoint ev₁ ∈
      iso.hom ⁻¹ᵁ smoothDimLocus
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m) := by
    change iso.hom (AlgHom.kernelPoint ev₁) ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m)
    rw [himg]
    exact hmem_c
  rwa [hpre] at hmem_pre

end WeightedDeformation

section MainTheorem

/-- **Smoothness of `Hilb^m(𝔸²_K)`**: over an algebraically closed field `K`, the Hilbert scheme
of `m` points on the affine plane `𝔸²_K = Spec K[X, Y]` is smooth of relative dimension `2 * m`
over `Spec K`. -/
theorem smoothOfRelativeDimension_hilbToSpec_mvPolynomial_fin2 (K : Type u) [Field K]
    [IsAlgClosed K] (m : ℕ) :
    SmoothOfRelativeDimension (2 * m) (hilbToSpec K (MvPolynomial (Fin 2) K) m) := by
  let P := MvPolynomial (Fin 2) K
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0 : SmoothOfRelativeDimension 0 (hilbToSpec K P 0) := inferInstance
    simpa only [Nat.mul_zero] using h0
  · refine smoothOfRelativeDimension_of_forall_closedPoints_mem_smoothDimLocus
      (hilbToSpec K P m) (2 * m) fun z hz ↦ ?_
    let pt : Spec (.of K) ⟶ hilbScheme K P m := pointOfClosedPoint (hilbToSpec K P m) z hz
    have hpt_comp : pt ≫ hilbToSpec K P m = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
      simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
        pointOfClosedPoint_comp (hilbToSpec K P m) z hz
    let Nsub := (schemeHilbIdealLocusHomEquiv K P m K).symm ⟨pt, hpt_comp⟩
    have hNsub_pt : (schemeHilbIdealLocusHomEquiv K P m K Nsub).1 = pt :=
      congrArg Subtype.val ((schemeHilbIdealLocusHomEquiv K P m K).apply_symm_apply ⟨pt, hpt_comp⟩)
    let eLid := Algebra.TensorProduct.lid K P
    let I : Ideal P := (Nsub.1.hilbIdeal Nsub.2).map eLid.toRingHom
    let eQuot : ((K ⊗[K] P) ⧸ Nsub.1.hilbIdeal Nsub.2) ≃ₗ[K] (P ⧸ I) :=
      (Ideal.quotientEquivAlg (I := Nsub.1.hilbIdeal Nsub.2) (J := I) eLid rfl).toLinearEquiv
    have hfin_ten : Module.Finite K ((K ⊗[K] P) ⧸ Nsub.1.hilbIdeal Nsub.2) :=
      inferInstance
    have hfin_I : Module.Finite K (P ⧸ I) := Module.Finite.equiv eQuot
    have hrank_ten : Module.finrank K ((K ⊗[K] P) ⧸ Nsub.1.hilbIdeal Nsub.2) = m := by
      have hr := rankAtStalk_quotient_hilbIdeal Nsub.1 Nsub.2 (IsLocalRing.closedPoint K)
      rw [Module.rankAtStalk_eq_finrank_of_free] at hr
      exact hr
    have hrank_I : Module.finrank K (P ⧸ I) = m :=
      (LinearEquiv.finrank_eq eQuot).symm.trans hrank_ten
    obtain ⟨ev₁, hI1, hmem_ev1⟩ := mem_smoothDimLocus_of_ideal I (hrank_I ▸ hm_pos)
    let d := lexStaircase I
    let eB : Fin (Module.finrank K (P ⧸ I)) ≃ monomialBox d (Module.finrank K (P ⧸ I)) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← lexBasisFinset_eq_monomialBox I, card_lexBasisFinset I])).symm
    let cB : Fin (Module.finrank K (P ⧸ I)) → P := fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2
    let eIdx : Fin (Module.finrank K (P ⧸ I)) ≃ Fin m := finCongr hrank_I
    let cBm : Fin m → P := fun i ↦ cB (eIdx.symm i)
    have hceq : (fun j ↦ (AlgEquiv.refl (R := K) (A₁ := P)) (cB (eIdx.symm j))) = cBm := rfl
    let eChart : HilbChartRing K P (Module.finrank K (P ⧸ I)) cB ≃ₐ[K] HilbChartRing K P m cBm :=
      (hilbChartRingCongrEquiv K AlgEquiv.refl eIdx cB).trans (hilbChartRingEqEquiv K hceq)
    let evm : HilbChartRing K P m cBm →ₐ[K] K := ev₁.comp eChart.symm.toAlgHom
    have hIm : ((hilbChartHomEquiv K P m cBm K evm).1.hilbIdeal
        (hilbChartHomEquiv K P m cBm K evm).2.2).map eLid.toRingHom = I := by
      have hId_eq : (hilbChartHomEquiv K P m cBm K evm).1.hilbIdeal
            (hilbChartHomEquiv K P m cBm K evm).2.2 =
          (hilbChartHomEquiv K P (Module.finrank K (P ⧸ I)) cB K ev₁).1.hilbIdeal
            (hilbChartHomEquiv K P (Module.finrank K (P ⧸ I)) cB K ev₁).2.2 := by
        ext w
        rw [mem_hilbIdeal, mem_hilbIdeal,
          ← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K P m cBm K evm).1,
            (hilbChartHomEquiv K P m cBm K evm).2.1⟩,
          ← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K P _ cB K ev₁).1,
            (hilbChartHomEquiv K P _ cB K ev₁).2.1⟩,
          LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
        have hw : w = (1 : K) ⊗ₜ[K] eLid w := eLid.injective (by simp [eLid])
        have hcoord : ∀ j : Fin m,
            (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] cBm i)
              ⟨(hilbChartHomEquiv K P m cBm K evm).1,
               (hilbChartHomEquiv K P m cBm K evm).2.1⟩).1 w j =
            (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] cB i)
              ⟨(hilbChartHomEquiv K P _ cB K ev₁).1,
               (hilbChartHomEquiv K P _ cB K ev₁).2.1⟩).1 w (eIdx.symm j) := fun j ↦ by
          rw [hw, chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
            chartEquiv_chartHomEquiv_apply_tmul cBm (evm.comp (hilbChartMk K P m cBm)) (eLid w) j,
            chartEquiv_chartHomEquiv_apply_tmul cB (ev₁.comp (hilbChartMk K P _ cB))
              (eLid w) (eIdx.symm j)]
          simp only [AlgHom.comp_apply, evm]
          congr 1
          apply eChart.injective
          change eChart (eChart.symm _) = _
          rw [eChart.apply_symm_apply]
          dsimp only [eChart, AlgEquiv.trans_apply]
          rw [hilbChartRingCongrEquiv_apply_mk, hilbChartRingEqEquiv_apply_mk]
          simp [eIdx]
        exact ⟨fun h i ↦ by
          have hi := h (eIdx i)
          rw [hcoord, Equiv.symm_apply_apply] at hi
          exact hi, fun h j ↦ (hcoord j).trans (h _)⟩
      rw [hId_eq, hI1]
    have hmem_evm : AlgHom.kernelPoint evm ∈
        smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cBm))))
          (2 * m) := by
      let iso : Spec (.of (HilbChartRing K P m cBm)) ≅
          Spec (.of (HilbChartRing K P (Module.finrank K (P ⧸ I)) cB)) :=
        Scheme.Spec.mapIso eChart.toRingEquiv.toCommRingCatIso.op
      have hcomm : iso.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P _ cB))) =
          Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cBm))) := by
        change Spec.map (CommRingCat.ofHom eChart.toRingHom) ≫ _ = _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext r; exact eChart.commutes r
      have hpre := preimage_smoothDimLocus_eq iso
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P _ cB)))) (2 * m)
      rw [hcomm] at hpre
      rw [← hpre]
      have himg : iso.hom (AlgHom.kernelPoint evm) = AlgHom.kernelPoint ev₁ := by
        apply PrimeSpectrum.ext
        rw [AlgHom.kernelPoint_asIdeal]
        ext x
        change eChart x ∈ (AlgHom.kernelPoint evm).asIdeal ↔ ev₁ x = 0
        rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
        change evm (eChart x) = 0 ↔ ev₁ x = 0
        simp [evm]
      change iso.hom (AlgHom.kernelPoint evm) ∈
        smoothDimLocus (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P _ cB))))
          (2 * m)
      rw [himg, ← hrank_I]
      exact hmem_ev1
    have hN_eq : (hilbChartHomEquiv K P m cBm K evm).1 = Nsub.1 := by
      ext w
      rw [← mem_hilbIdeal _ (hilbChartHomEquiv K P m cBm K evm).2.2, ← mem_hilbIdeal _ Nsub.2]
      have h1 : w ∈ (hilbChartHomEquiv K P m cBm K evm).1.hilbIdeal
            (hilbChartHomEquiv K P m cBm K evm).2.2 ↔
          eLid w ∈ ((hilbChartHomEquiv K P m cBm K evm).1.hilbIdeal
            (hilbChartHomEquiv K P m cBm K evm).2.2).map eLid.toRingHom := by
        rw [Ideal.mem_map_iff_of_surjective eLid.toRingEquiv.toRingHom eLid.surjective]
        exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨w', hw', heq⟩ ↦ eLid.injective heq ▸ hw'⟩
      have h2 : w ∈ Nsub.1.hilbIdeal Nsub.2 ↔
          eLid w ∈ (Nsub.1.hilbIdeal Nsub.2).map eLid.toRingHom := by
        rw [Ideal.mem_map_iff_of_surjective eLid.toRingEquiv.toRingHom eLid.surjective]
        exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨w', hw', heq⟩ ↦ eLid.injective heq ▸ hw'⟩
      rw [h1, h2, hIm]
    have hmap_eq : Spec.map (CommRingCat.ofHom (evm : HilbChartRing K P m cBm →+* K)) ≫
        hilbChartι K P m cBm = pt := by
      rw [specMap_comp_hilbChartι (R := K) (S := P) (k := m) cBm evm, ← hNsub_pt]
      exact congrArg (fun x ↦ (schemeHilbIdealLocusHomEquiv K P m K x).1) (Subtype.ext hN_eq)
    have hpt_z : hilbChartι K P m cBm (AlgHom.kernelPoint evm) = z := by
      have h0 := congrArg (fun f : Spec (.of K) ⟶ hilbScheme K P m ↦
        f (IsLocalRing.closedPoint K)) hmap_eq
      have hev_pt : Spec.map (CommRingCat.ofHom (evm : HilbChartRing K P m cBm →+* K))
          (IsLocalRing.closedPoint K) = AlgHom.kernelPoint evm := by
        apply PrimeSpectrum.ext
        rw [AlgHom.kernelPoint_asIdeal]
        ext x
        change evm x ∈ IsLocalRing.maximalIdeal K ↔ evm x = 0
        rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
      rw [← hev_pt]
      exact h0.trans (pointOfClosedPoint_apply (hilbToSpec K P m) z hz _)
    rw [← hpt_z]
    have hmem_comp : AlgHom.kernelPoint evm ∈
        smoothDimLocus (hilbChartι K P m cBm ≫ hilbToSpec K P m) (2 * m) := by
      rwa [hilbChartι_comp_hilbToSpec cBm]
    exact mem_smoothDimLocus_of_isOpenImmersion (hilbChartι K P m cBm) (hilbToSpec K P m)
      (2 * m) hmem_comp

end MainTheorem

end TauCeti.AlgebraicGeometry
