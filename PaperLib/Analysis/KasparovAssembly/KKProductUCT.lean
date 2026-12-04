/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.KKGroup
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Regular

/-!
# Kasparov Intersection Product, Bott Periodicity, Reduced Descent, and Rosenberg–Schochet UCT

Canonical `megatheorem` pillars for Kasparov's associative equivariant intersection product
(together with 2-fold complex Bott periodicity, 8-fold Real Bott periodicity, and reduced descent
`j_r^G` on `TauCeti.CStarAction.regularAlgebra`) and the Rosenberg–Schochet Universal Coefficient
and Künneth theorems on the bootstrap class `𝒩`, together with proved `@[megatheorem_corollary]`
consequences, base-case witnesses, and hypothesis-sharpness counterexamples in Lean with
standard axioms.

## Main declarations

* `PaperLib.cliffordTwoEmbed`, `PaperLib.isEquivariantDegreeZeroStarHom_cliffordTwoEmbed`,
  `PaperLib.separableSpace_cliffordOneTensor`, `PaperLib.KKProductFamily`,
  `PaperLib.IsKasparovProduct`, `PaperLib.ungradedKKProduct`, `PaperLib.ungradedKKOne`,
  `PaperLib.kTheoryMapOfKKZero`, `PaperLib.uctIndexMap`, `PaperLib.uctExtMapRight`,
  `PaperLib.uctExtMapLeft`, `PaperLib.SatisfiesUCT`, `PaperLib.IsKasparovInvertible`,
  `PaperLib.IsKKEquivalent`.
* `PaperLib.kasparov_intersection_product` (canonical `megatheorem`).
* `PaperLib.rosenberg_schochet_uct_kunneth` (canonical `megatheorem`).
* UCT consequences under standard Lean axioms (conditional on `SatisfiesUCT`):
  `PaperLib.exists_kasparovInverse_of_kTheory_equiv`,
  `PaperLib.isKasparovInvertible_iff_bijective_kTheoryMap`,
  `PaperLib.bijective_uctIndexMap_of_projective_kTheory`.
* `@[megatheorem_corollary]` theorems: `PaperLib.isKKEquivalent_of_kTheory_equiv`,
  `PaperLib.kk_contractible_iff_subsingleton_kTheory`,
  `PaperLib.exists_bijective_kunneth_of_isTorsionFree`.
* Base cases and sharpness witnesses: `PaperLib.kk_base_witnesses_pureZFC`,
  `PaperLib.sharpness_nonsplit_ext_zmod_two_pureZFC`,
  `PaperLib.sharpness_sigmaUnital_discreteReal_pureZFC`,
  `PaperLib.sharpness_equivariance_and_tensor_pureZFC`.

## Source correspondence

* `thm:w2m012-kasparov-product` — `PaperLib.kasparov_intersection_product`.
* `thm:w2m012-rosenberg-schochet-uct` — `PaperLib.rosenberg_schochet_uct_kunneth`.
* `cor:w2m012-kk-equivalence-criterion` — `PaperLib.exists_kasparovInverse_of_kTheory_equiv`,
  `PaperLib.isKasparovInvertible_iff_bijective_kTheoryMap`,
  `PaperLib.isKKEquivalent_of_kTheory_equiv`,
  `PaperLib.kk_contractible_iff_subsingleton_kTheory`.
* `cor:w2m012-kunneth-torsion-free` — `PaperLib.exists_bijective_kunneth_of_isTorsionFree`.
-/

@[expose] public section

open MeasureTheory TensorProduct
open scoped CompactlySupported ComplexOrder ZeroAtInfty

open TauCeti

namespace PaperLib

universe u v

/-! ### 1. Kasparov Product, UCT Index Map, and `KK`-Equivalence API -/

section KasparovProductAPI

/-- Transport `KasparovKKDeg` along an equality of degrees in `Fin 2`. -/
noncomputable def kasparovKKDegCast {G : Type v} {A B : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : GradedCStarAction G A} {β : GradedCStarAction G B} {i j : Fin 2} (h : i = j) :
    KasparovKKDeg i α β ≃+ KasparovKKDeg j α β :=
  h ▸ AddEquiv.refl _

@[simp] lemma kasparovKKDegCast_rfl {G : Type v} {A B : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : GradedCStarAction G A} {β : GradedCStarAction G B} {i : Fin 2}
    (x : KasparovKKDeg i α β) : kasparovKKDegCast (rfl : i = i) x = x := rfl

@[simp] lemma kasparovKKDegCast_symm_apply {G : Type v} {A B : Type u} [Group G]
    [TopologicalSpace G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {α : GradedCStarAction G A} {β : GradedCStarAction G B} {i j : Fin 2}
    (h : i = j) (x : KasparovKKDeg i α β) :
    kasparovKKDegCast h.symm (kasparovKKDegCast h x) = x := by
  subst h; rfl

@[simp] lemma kasparovKKDegCast_trans {G : Type v} {A B : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : GradedCStarAction G A} {β : GradedCStarAction G B} {i j k : Fin 2} (h₁ : i = j)
    (h₂ : j = k) (x : KasparovKKDeg i α β) :
    kasparovKKDegCast h₂ (kasparovKKDegCast h₁ x) = kasparovKKDegCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Type of graded bilinear equivariant Kasparov product families on a topological group `G`. -/
abbrev KKProductFamily.{u', v'} (G : Type v') [Group G] [TopologicalSpace G] :=
  ∀ {A D B : Type u'} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (α : GradedCStarAction G A) (δ : GradedCStarAction G D) (β : GradedCStarAction G B)
    (i j : Fin 2),
    KasparovKKDeg i α δ →+ KasparovKKDeg j δ β →+ KasparovKKDeg (i + j) α β

/-- Non-equivariant ungraded Kasparov product from a `PUnit`-equivariant product family. -/
noncomputable def ungradedKKProduct (prod : KKProductFamily.{u, 0} PUnit.{1}) {A D B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (i j : Fin 2) :
    UngradedKK i A D →+ UngradedKK j D B →+ UngradedKK (i + j) A B :=
  prod (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup D)
    (GradedCStarAction.trivialGroup B) i j

/-- Degree-`0` non-equivariant Kasparov product with literal codomain `UngradedKK 0 A B`. -/
noncomputable def ungradedKKMulZero (prod : KKProductFamily.{u, 0} PUnit.{1}) {A D B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    UngradedKK 0 A D →+ UngradedKK 0 D B →+ UngradedKK 0 A B :=
  ungradedKKProduct prod 0 0

/-- Unit class `1_A ∈ KK_0(A, A)` for a `σ`-unital ungraded `C*`-algebra `A`. -/
noncomputable def ungradedKKOne {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsSigmaUnitalCStarAlgebra A) : UngradedKK 0 A A :=
  KasparovKK.idClass (GradedCStarAction.trivialGroup A) hA

/-- Scalar table for the canonical rank-`1` even self-adjoint projection
`p_+ = (1 + i F_1 F_2) / 2` realizing the `ℤ/2ℤ`-graded Bott embedding
`κ_α : A →⋆ₙₐ[ℂ] A ⊗̂ ℂℓ_2`. -/
def cliffordTwoSign (i j r s : Fin 2) : ℂ :=
  match i, j, r, s with
  | 0, 0, 0, 0 | 0, 0, 1, 1 | 1, 1, 0, 0 | 1, 1, 1, 1 => 1
  | 0, 1, 0, 1 | 0, 1, 1, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 => 1
  | 0, 0, 1, 0 | 0, 1, 1, 1 | 1, 0, 0, 0 | 1, 1, 0, 1 => Complex.I
  | 0, 0, 0, 1 | 0, 1, 0, 0 | 1, 0, 1, 1 | 1, 1, 1, 0 => -Complex.I

private lemma cliffordDiagSign_eq_ite (i j : Fin 2) :
    cliffordDiagSign i j = if i = j then 1 else -1 := rfl

private lemma cliffordSwapFin2_eq_add_one (i : Fin 2) :
    cliffordSwapFin2 i = i + 1 := rfl

private lemma cliffordTwoSign_inner_grading (i j r s : Fin 2) :
    cliffordDiagSign r s * cliffordTwoSign i j (cliffordSwapFin2 r) (cliffordSwapFin2 s) =
      cliffordDiagSign i j * cliffordTwoSign i j r s := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [cliffordDiagSign_eq_ite, cliffordSwapFin2_eq_add_one, cliffordTwoSign]

private lemma cliffordTwoSign_outer_grading (i j r s : Fin 2) :
    cliffordDiagSign i j * cliffordTwoSign (cliffordSwapFin2 i) (cliffordSwapFin2 j) r s =
      cliffordDiagSign r s * cliffordTwoSign i j r s := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [cliffordDiagSign_eq_ite, cliffordSwapFin2_eq_add_one, cliffordTwoSign]

private lemma cliffordTwoSign_star (i j r s : Fin 2) :
    star (cliffordTwoSign j i s r) = cliffordTwoSign i j r s := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [cliffordTwoSign]

private lemma cliffordTwoSign_mul_sum (i j r s t : Fin 2) :
    ∑ k : Fin 2, ((2 : ℂ)⁻¹ * cliffordTwoSign i k r t) *
        ((2 : ℂ)⁻¹ * cliffordTwoSign k j t s) =
      (2 : ℂ)⁻¹ * cliffordTwoSign i j r s := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> fin_cases t <;>
    simp only [Fin.sum_univ_two, cliffordTwoSign, neg_mul, mul_neg] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Even (`r = s`) or odd (`r ≠ s`) graded component `(a ± γ(a)) / 2` of `a : A`. -/
noncomputable def cliffordGradedPart {A : Type u} [NonUnitalCStarAlgebra A] (γ : A ≃⋆ₐ[ℂ] A)
    (r s : Fin 2) (a : A) : A :=
  (2 : ℂ)⁻¹ • (a + cliffordDiagSign r s • γ a)

private lemma cliffordGradedPart_grading {A : Type u} [NonUnitalCStarAlgebra A]
    {γ : A ≃⋆ₐ[ℂ] A} (hγ : ∀ a, γ (γ a) = a) (r s : Fin 2) (a : A) :
    γ (cliffordGradedPart γ r s a) = cliffordDiagSign r s • cliffordGradedPart γ r s a := by
  have hsq : cliffordDiagSign r s * cliffordDiagSign r s = 1 := by
    fin_cases r <;> fin_cases s <;> simp [cliffordDiagSign_eq_ite]
  calc γ (cliffordGradedPart γ r s a)
      = (2 : ℂ)⁻¹ • (γ a + cliffordDiagSign r s • a) := by
        simp only [cliffordGradedPart, map_smul, map_add, hγ]
    _ = (2 : ℂ)⁻¹ • (cliffordDiagSign r s • a +
          (cliffordDiagSign r s * cliffordDiagSign r s) • γ a) := by
        rw [hsq, one_smul, add_comm]
    _ = (2 : ℂ)⁻¹ • (cliffordDiagSign r s • (a + cliffordDiagSign r s • γ a)) := by
        rw [smul_add (cliffordDiagSign r s), smul_smul (cliffordDiagSign r s)]
    _ = cliffordDiagSign r s • cliffordGradedPart γ r s a := by
        rw [smul_comm]; rfl

private lemma cliffordGradedPart_swap {A : Type u} [NonUnitalCStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) (r s : Fin 2) (a : A) :
    cliffordGradedPart γ (cliffordSwapFin2 r) (cliffordSwapFin2 s) a =
      cliffordGradedPart γ r s a := by
  have h : cliffordDiagSign (cliffordSwapFin2 r) (cliffordSwapFin2 s) = cliffordDiagSign r s := by
    fin_cases r <;> fin_cases s <;> simp [cliffordDiagSign_eq_ite, cliffordSwapFin2_eq_add_one]
  simp only [cliffordGradedPart, h]

private lemma cliffordGradedPart_star {A : Type u} [NonUnitalCStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) (r s : Fin 2) (a : A) :
    star (cliffordGradedPart γ s r a) = cliffordGradedPart γ r s (star a) := by
  have hstar : star (cliffordDiagSign s r) = cliffordDiagSign r s := by
    fin_cases r <;> fin_cases s <;> simp [cliffordDiagSign_eq_ite]
  have hinv : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  simp only [cliffordGradedPart, star_smul, star_add, map_star, hstar, hinv]

private lemma cliffordGradedPart_mul_sum {A : Type u} [NonUnitalCStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) (r s : Fin 2) (a b : A) :
    ∑ t : Fin 2, cliffordGradedPart γ r t a * cliffordGradedPart γ t s b =
      cliffordGradedPart γ r s (a * b) := by
  have hsumL : cliffordDiagSign r 0 + cliffordDiagSign r 1 = 0 := by
    fin_cases r <;> simp [cliffordDiagSign_eq_ite]
  have hsumR : cliffordDiagSign 0 s + cliffordDiagSign 1 s = 0 := by
    fin_cases s <;> simp [cliffordDiagSign_eq_ite]
  have hmul : ∀ t : Fin 2, cliffordDiagSign r t * cliffordDiagSign t s = cliffordDiagSign r s :=
    fun t ↦ by fin_cases r <;> fin_cases s <;> fin_cases t <;> simp [cliffordDiagSign_eq_ite]
  have hterm : ∀ t : Fin 2, cliffordGradedPart γ r t a * cliffordGradedPart γ t s b =
      (4 : ℂ)⁻¹ • (a * b + cliffordDiagSign t s • (a * γ b) +
        cliffordDiagSign r t • (γ a * b) + cliffordDiagSign r s • γ (a * b)) := fun t ↦ by
    have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    simp only [cliffordGradedPart, smul_mul_smul_comm, h4]
    congr 1
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, map_mul]
    rw [mul_comm (cliffordDiagSign t s), hmul t]
    abel
  rw [Fin.sum_univ_two, hterm 0, hterm 1, ← smul_add]
  have hcomb : (a * b + cliffordDiagSign 0 s • (a * γ b) +
        cliffordDiagSign r 0 • (γ a * b) + cliffordDiagSign r s • γ (a * b)) +
      (a * b + cliffordDiagSign 1 s • (a * γ b) +
        cliffordDiagSign r 1 • (γ a * b) + cliffordDiagSign r s • γ (a * b)) =
      (2 : ℂ) • (a * b + cliffordDiagSign r s • γ (a * b)) := by
    have h2 : ∀ x : A, (2 : ℂ) • x = x + x := fun x ↦ by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    have hR0 : cliffordDiagSign 0 s • (a * γ b) + cliffordDiagSign 1 s • (a * γ b) = 0 := by
      rw [← add_smul, hsumR, zero_smul]
    have hL0 : cliffordDiagSign r 0 • (γ a * b) + cliffordDiagSign r 1 • (γ a * b) = 0 := by
      rw [← add_smul, hsumL, zero_smul]
    calc _ = (a * b + a * b) +
          (cliffordDiagSign 0 s • (a * γ b) + cliffordDiagSign 1 s • (a * γ b)) +
          (cliffordDiagSign r 0 • (γ a * b) + cliffordDiagSign r 1 • (γ a * b)) +
          (cliffordDiagSign r s • γ (a * b) + cliffordDiagSign r s • γ (a * b)) := by abel
      _ = (a * b + cliffordDiagSign r s • γ (a * b)) +
          (a * b + cliffordDiagSign r s • γ (a * b)) := by
        rw [hR0, hL0, add_zero, add_zero]; abel
      _ = (2 : ℂ) • (a * b + cliffordDiagSign r s • γ (a * b)) := (h2 _).symm
  rw [hcomb, smul_smul, show (4 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ by norm_num]
  rfl

/-- Inner `2 × 2` block in `A ⊗̂ ℂℓ_1` for the canonical Clifford 2-periodicity embedding. -/
noncomputable def cliffordTwoEmbedBlock {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : GradedCStarAction G A) (i j : Fin 2) (a : A) :
    CliffordOneTensor α.grading :=
  ⟨CStarMatrix.ofMatrix (fun r s ↦
      ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s a),
    (mem_cliffordOneSubalgebra_iff α.grading).mpr fun r s ↦ by
      change α.grading (((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
          cliffordGradedPart α.grading r s a) =
        cliffordDiagSign r s • (((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
          cliffordGradedPart α.grading r s a)
      rw [map_smul, cliffordGradedPart_grading α.grading_involutive, smul_comm]⟩

private lemma cliffordTwoEmbedBlock_apply {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : GradedCStarAction G A) (i j r s : Fin 2) (a : A) :
    (cliffordTwoEmbedBlock α i j a).1 r s =
      ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s a := rfl

/-- Canonical `G`-equivariant degree-`0` `⋆`-homomorphism
`κ_α : A →⋆ₙₐ[ℂ] A ⊗̂ ℂℓ_2` given by `a ↦ ι_2(a) · p_+` (`p_+ = (1 + i F_1 F_2) / 2`),
whose class `[κ_α] ∈ KK_0^G(A, A ⊗̂ ℂℓ_2) = KK_1^G(A, A ⊗̂ ℂℓ_1)` realizes complex 2-fold
Clifford Bott periodicity. -/
noncomputable def cliffordTwoEmbed {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : GradedCStarAction G A) : A →⋆ₙₐ[ℂ] CliffordPowTensor 2 α where
  toFun a :=
    ⟨CStarMatrix.ofMatrix (fun i j ↦ cliffordTwoEmbedBlock α i j a),
      (mem_cliffordOneSubalgebra_iff (cliffordOneAction α).grading).mpr fun i j ↦
        Subtype.ext <| CStarMatrix.ext fun r s ↦ by
          change (cliffordOneGradingEquiv α.grading (cliffordTwoEmbedBlock α i j a)).1 r s =
            cliffordDiagSign i j • (cliffordTwoEmbedBlock α i j a).1 r s
          rw [cliffordOneGradingEquiv_apply]
          change cliffordDiagSign r s • (((2 : ℂ)⁻¹ *
              cliffordTwoSign i j (cliffordSwapFin2 r) (cliffordSwapFin2 s)) •
                cliffordGradedPart α.grading (cliffordSwapFin2 r) (cliffordSwapFin2 s) a) =
            cliffordDiagSign i j • (((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
              cliffordGradedPart α.grading r s a)
          rw [cliffordGradedPart_swap, smul_smul, smul_smul]
          congr 1
          calc cliffordDiagSign r s * ((2 : ℂ)⁻¹ *
                  cliffordTwoSign i j (cliffordSwapFin2 r) (cliffordSwapFin2 s))
              = (2 : ℂ)⁻¹ * (cliffordDiagSign r s *
                  cliffordTwoSign i j (cliffordSwapFin2 r) (cliffordSwapFin2 s)) := by ring
            _ = (2 : ℂ)⁻¹ * (cliffordDiagSign i j * cliffordTwoSign i j r s) := by
                  rw [cliffordTwoSign_inner_grading]
            _ = cliffordDiagSign i j * ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) := by ring⟩
  map_zero' := Subtype.ext <| CStarMatrix.ext fun i j ↦ Subtype.ext <| CStarMatrix.ext fun r s ↦ by
    change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s 0 = 0
    simp [cliffordGradedPart]
  map_add' a b := Subtype.ext <| CStarMatrix.ext fun i j ↦
    Subtype.ext <| CStarMatrix.ext fun r s ↦ by
      change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (a + b) =
        ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s a +
        ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s b
      simp only [cliffordGradedPart, map_add, smul_add]
      abel
  map_smul' c a := Subtype.ext <| CStarMatrix.ext fun i j ↦
    Subtype.ext <| CStarMatrix.ext fun r s ↦ by
      change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (c • a) =
        c • (((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s a)
      simp only [cliffordGradedPart, map_smul]
      rw [smul_comm (cliffordDiagSign r s) c, ← smul_add, smul_comm ((2 : ℂ)⁻¹) c,
        smul_comm ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) c]
  map_mul' a b := Subtype.ext <| CStarMatrix.ext fun i j ↦
    Subtype.ext <| CStarMatrix.ext fun r s ↦ by
      change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (a * b) =
        (∑ k : Fin 2, cliffordTwoEmbedBlock α i k a * cliffordTwoEmbedBlock α k j b).1 r s
      have hsum : (∑ k : Fin 2,
          cliffordTwoEmbedBlock α i k a * cliffordTwoEmbedBlock α k j b).1 r s =
          ∑ k : Fin 2, ∑ t : Fin 2,
            (((2 : ℂ)⁻¹ * cliffordTwoSign i k r t) * ((2 : ℂ)⁻¹ * cliffordTwoSign k j t s)) •
              (cliffordGradedPart α.grading r t a * cliffordGradedPart α.grading t s b) := by
        simp only [Fin.sum_univ_two, NonUnitalStarSubalgebra.coe_add, CStarMatrix.add_apply,
          NonUnitalStarSubalgebra.coe_mul, CStarMatrix.mul_apply, cliffordTwoEmbedBlock_apply,
          smul_mul_smul_comm]
      rw [hsum, Finset.sum_comm]
      calc ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (a * b)
          = ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
              ∑ t : Fin 2, cliffordGradedPart α.grading r t a *
                cliffordGradedPart α.grading t s b := by
            rw [cliffordGradedPart_mul_sum]
        _ = ∑ t : Fin 2, ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
              (cliffordGradedPart α.grading r t a * cliffordGradedPart α.grading t s b) :=
            Finset.smul_sum
        _ = ∑ t : Fin 2, ∑ k : Fin 2,
              (((2 : ℂ)⁻¹ * cliffordTwoSign i k r t) * ((2 : ℂ)⁻¹ * cliffordTwoSign k j t s)) •
                (cliffordGradedPart α.grading r t a * cliffordGradedPart α.grading t s b) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_smul, cliffordTwoSign_mul_sum]
  map_star' a := Subtype.ext <| CStarMatrix.ext fun i j ↦
    Subtype.ext <| CStarMatrix.ext fun r s ↦ by
      change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (star a) =
        star (((2 : ℂ)⁻¹ * cliffordTwoSign j i s r) • cliffordGradedPart α.grading s r a)
      have hinv : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [star_smul, star_mul', cliffordTwoSign_star, hinv, mul_comm, cliffordGradedPart_star]

/-- The canonical Clifford 2-periodicity embedding `cliffordTwoEmbed α` is `G`-equivariant and
preserves the `ℤ/2ℤ`-grading. -/
theorem isEquivariantDegreeZeroStarHom_cliffordTwoEmbed {G : Type v} {A : Type u} [Group G]
    [TopologicalSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : GradedCStarAction G A) :
    IsEquivariantDegreeZeroStarHom α (cliffordPowAction 2 α) (cliffordTwoEmbed α) := by
  refine ⟨fun a ↦ Subtype.ext <| CStarMatrix.ext fun i j ↦
      Subtype.ext <| CStarMatrix.ext fun r s ↦ ?_,
    fun g a ↦ Subtype.ext <| CStarMatrix.ext fun i j ↦
      Subtype.ext <| CStarMatrix.ext fun r s ↦ ?_⟩
  · change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) • cliffordGradedPart α.grading r s (α.grading a) =
      cliffordDiagSign i j • (((2 : ℂ)⁻¹ *
        cliffordTwoSign (cliffordSwapFin2 i) (cliffordSwapFin2 j) r s) •
          cliffordGradedPart α.grading r s a)
    have hgr : cliffordGradedPart α.grading r s (α.grading a) =
        cliffordDiagSign r s • cliffordGradedPart α.grading r s a := by
      have h := cliffordGradedPart_grading α.grading_involutive r s a
      rw [← h]
      simp only [cliffordGradedPart, map_smul, map_add]
    rw [hgr, smul_smul, smul_smul]
    congr 1
    calc (2 : ℂ)⁻¹ * cliffordTwoSign i j r s * cliffordDiagSign r s
        = (2 : ℂ)⁻¹ * (cliffordDiagSign r s * cliffordTwoSign i j r s) := by ring
      _ = (2 : ℂ)⁻¹ * (cliffordDiagSign i j *
            cliffordTwoSign (cliffordSwapFin2 i) (cliffordSwapFin2 j) r s) := by
          rw [cliffordTwoSign_outer_grading]
      _ = cliffordDiagSign i j * ((2 : ℂ)⁻¹ *
            cliffordTwoSign (cliffordSwapFin2 i) (cliffordSwapFin2 j) r s) := by ring
  · change ((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
        cliffordGradedPart α.grading r s (α.toCStarAction g a) =
      α.toCStarAction g (((2 : ℂ)⁻¹ * cliffordTwoSign i j r s) •
        cliffordGradedPart α.grading r s a)
    simp only [cliffordGradedPart, map_smul, map_add, α.grading_comm g a]

/-- `A ⊗̂ ℂℓ_1` is separable whenever `A` is separable. -/
theorem separableSpace_cliffordOneTensor {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] (γ : A ≃⋆ₐ[ℂ] A) :
    TopologicalSpace.SeparableSpace (CliffordOneTensor γ) := by
  let _ : NonUnitalCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) A) :=
    CStarMatrix.instNonUnitalCStarAlgebra
  have : TopologicalSpace.SeparableSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin 2 → Fin 2 → A))
  let e := (CStarMatrix.ofMatrixL (m := Fin 2) (n := Fin 2) (A := A)).toHomeomorph
  have : TopologicalSpace.SeparableSpace (CStarMatrix (Fin 2) (Fin 2) A) :=
    e.surjective.denseRange.separableSpace e.continuous
  have : SecondCountableTopology (CStarMatrix (Fin 2) (Fin 2) A) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

/-- Predicate asserting that `prod` satisfies Kasparov's unitality, graded associativity,
left `⋆`-homomorphism naturality, and Clifford 2-periodicity degree-`(1, 1)` unit laws. -/
def IsKasparovProduct {G : Type v} [Group G] [TopologicalSpace G]
    (prod : KKProductFamily.{u, v} G) : Prop :=
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] (α : GradedCStarAction G A) (β : GradedCStarAction G B)
      (hA : IsSigmaUnitalCStarAlgebra A), IsSigmaUnitalCStarAlgebra B →
      ∀ (j : Fin 2) (x : KasparovKKDeg j α β),
      kasparovKKDegCast (zero_add j) (prod α α β 0 j (KasparovKK.idClass α hA) x) = x) ∧
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] (α : GradedCStarAction G A) (β : GradedCStarAction G B)
      (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2) (x : KasparovKKDeg i α β),
      kasparovKKDegCast (add_zero i) (prod α β β i 0 x (KasparovKK.idClass β hB)) = x) ∧
  (∀ {A D₁ D₂ B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D₁] [PartialOrder D₁]
      [StarOrderedRing D₁] [TopologicalSpace.SeparableSpace D₁] [NonUnitalCStarAlgebra D₂]
      [PartialOrder D₂] [StarOrderedRing D₂] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] (α : GradedCStarAction G A) (δ₁ : GradedCStarAction G D₁)
      (δ₂ : GradedCStarAction G D₂) (β : GradedCStarAction G B),
      IsSigmaUnitalCStarAlgebra D₁ → IsSigmaUnitalCStarAlgebra D₂ →
      IsSigmaUnitalCStarAlgebra B →
      ∀ (i j k : Fin 2) (x : KasparovKKDeg i α δ₁) (y : KasparovKKDeg j δ₁ δ₂)
        (z : KasparovKKDeg k δ₂ β),
      kasparovKKDegCast (add_assoc i j k) (prod α δ₂ β (i + j) k (prod α δ₁ δ₂ i j x y) z) =
        prod α δ₁ β i (j + k) x (prod δ₁ δ₂ β j k y z)) ∧
  (∀ {A' A D B : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
      [TopologicalSpace.SeparableSpace A'] [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D]
      [PartialOrder D] [StarOrderedRing D] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] (α' : GradedCStarAction G A') (α : GradedCStarAction G A)
      (δ : GradedCStarAction G D) (β : GradedCStarAction G B)
      (hA : IsSigmaUnitalCStarAlgebra A),
      IsSigmaUnitalCStarAlgebra D → IsSigmaUnitalCStarAlgebra B →
      ∀ {f : A' →⋆ₙₐ[ℂ] A} (hf : IsEquivariantDegreeZeroStarHom α' α f) (i j : Fin 2)
        (x : KasparovKKDeg i α δ) (y : KasparovKKDeg j δ β) (w : KasparovKKDeg j α β),
      kasparovKKDegCast (zero_add j) (prod α' α β 0 j (KasparovKK.ofStarHom hA hf) w) =
        kasparovKKDegComapLeft j hf w ∧
      kasparovKKDegComapLeft (i + j) hf (prod α δ β i j x y) =
        prod α' δ β i j (kasparovKKDegComapLeft i hf x) y) ∧
  (∀ {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] (α : GradedCStarAction G A)
      (hA : IsSigmaUnitalCStarAlgebra A)
      (hA₁ : IsSigmaUnitalCStarAlgebra (CliffordOneTensor α.grading))
      (hA₂ : IsSigmaUnitalCStarAlgebra (CliffordPowTensor 2 α)),
      prod α (cliffordOneAction α) α 1 1
        (KasparovKK.ofStarHom hA₂ (isEquivariantDegreeZeroStarHom_cliffordTwoEmbed α))
        (KasparovKK.idClass (cliffordOneAction α) hA₁) =
        KasparovKK.idClass α hA ∧
      prod (cliffordOneAction α) α (cliffordOneAction α) 1 1
        (KasparovKK.idClass (cliffordOneAction α) hA₁)
        (KasparovKK.ofStarHom hA₂ (isEquivariantDegreeZeroStarHom_cliffordTwoEmbed α)) =
        KasparovKK.idClass (cliffordOneAction α) hA₁)

lemma isKasparovProduct_def {G : Type v} [Group G] [TopologicalSpace G]
    (prod : KKProductFamily.{u, v} G) :
    IsKasparovProduct prod =
      ((∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
          [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
          [StarOrderedRing B] (α : GradedCStarAction G A) (β : GradedCStarAction G B)
          (hA : IsSigmaUnitalCStarAlgebra A), IsSigmaUnitalCStarAlgebra B →
          ∀ (j : Fin 2) (x : KasparovKKDeg j α β),
          kasparovKKDegCast (zero_add j) (prod α α β 0 j (KasparovKK.idClass α hA) x) = x) ∧
      (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
          [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
          [StarOrderedRing B] (α : GradedCStarAction G A) (β : GradedCStarAction G B)
          (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2) (x : KasparovKKDeg i α β),
          kasparovKKDegCast (add_zero i) (prod α β β i 0 x (KasparovKK.idClass β hB)) = x) ∧
      (∀ {A D₁ D₂ B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
          [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D₁] [PartialOrder D₁]
          [StarOrderedRing D₁] [TopologicalSpace.SeparableSpace D₁] [NonUnitalCStarAlgebra D₂]
          [PartialOrder D₂] [StarOrderedRing D₂] [NonUnitalCStarAlgebra B] [PartialOrder B]
          [StarOrderedRing B] (α : GradedCStarAction G A) (δ₁ : GradedCStarAction G D₁)
          (δ₂ : GradedCStarAction G D₂) (β : GradedCStarAction G B),
          IsSigmaUnitalCStarAlgebra D₁ → IsSigmaUnitalCStarAlgebra D₂ →
          IsSigmaUnitalCStarAlgebra B →
          ∀ (i j k : Fin 2) (x : KasparovKKDeg i α δ₁) (y : KasparovKKDeg j δ₁ δ₂)
            (z : KasparovKKDeg k δ₂ β),
          kasparovKKDegCast (add_assoc i j k) (prod α δ₂ β (i + j) k (prod α δ₁ δ₂ i j x y) z) =
            prod α δ₁ β i (j + k) x (prod δ₁ δ₂ β j k y z)) ∧
      (∀ {A' A D B : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
          [TopologicalSpace.SeparableSpace A'] [NonUnitalCStarAlgebra A] [PartialOrder A]
          [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D]
          [PartialOrder D] [StarOrderedRing D] [NonUnitalCStarAlgebra B] [PartialOrder B]
          [StarOrderedRing B] (α' : GradedCStarAction G A') (α : GradedCStarAction G A)
          (δ : GradedCStarAction G D) (β : GradedCStarAction G B)
          (hA : IsSigmaUnitalCStarAlgebra A),
          IsSigmaUnitalCStarAlgebra D → IsSigmaUnitalCStarAlgebra B →
          ∀ {f : A' →⋆ₙₐ[ℂ] A} (hf : IsEquivariantDegreeZeroStarHom α' α f) (i j : Fin 2)
            (x : KasparovKKDeg i α δ) (y : KasparovKKDeg j δ β) (w : KasparovKKDeg j α β),
          kasparovKKDegCast (zero_add j) (prod α' α β 0 j (KasparovKK.ofStarHom hA hf) w) =
            kasparovKKDegComapLeft j hf w ∧
          kasparovKKDegComapLeft (i + j) hf (prod α δ β i j x y) =
            prod α' δ β i j (kasparovKKDegComapLeft i hf x) y) ∧
      (∀ {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
          [TopologicalSpace.SeparableSpace A] (α : GradedCStarAction G A)
          (hA : IsSigmaUnitalCStarAlgebra A)
          (hA₁ : IsSigmaUnitalCStarAlgebra (CliffordOneTensor α.grading))
          (hA₂ : IsSigmaUnitalCStarAlgebra (CliffordPowTensor 2 α)),
          prod α (cliffordOneAction α) α 1 1
            (KasparovKK.ofStarHom hA₂ (isEquivariantDegreeZeroStarHom_cliffordTwoEmbed α))
            (KasparovKK.idClass (cliffordOneAction α) hA₁) =
            KasparovKK.idClass α hA ∧
          prod (cliffordOneAction α) α (cliffordOneAction α) 1 1
            (KasparovKK.idClass (cliffordOneAction α) hA₁)
            (KasparovKK.ofStarHom hA₂ (isEquivariantDegreeZeroStarHom_cliffordTwoEmbed α)) =
            KasparovKK.idClass (cliffordOneAction α) hA₁)) := rfl

/-- Left unit law `1_A ⊗ x = x` for the degree-`0` non-equivariant Kasparov product. -/
lemma IsKasparovProduct.ungraded_one_left {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hA : IsSigmaUnitalCStarAlgebra A)
    (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A B) :
    ungradedKKMulZero prod (ungradedKKOne hA) x = x :=
  hprod.1 (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup B) hA hB 0 x

/-- Right unit law `x ⊗ 1_B = x` for the graded non-equivariant Kasparov product. -/
lemma IsKasparovProduct.ungraded_one_right {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2)
    (x : UngradedKK i A B) :
    kasparovKKDegCast (add_zero i) (ungradedKKProduct prod i 0 x (ungradedKKOne hB)) = x :=
  hprod.2.1 (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup B) hB i x

/-- Right unit law `x ⊗ 1_B = x` for the degree-`0` non-equivariant Kasparov product. -/
lemma IsKasparovProduct.ungraded_one_right_zero {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hB : IsSigmaUnitalCStarAlgebra B)
    (x : UngradedKK 0 A B) :
    ungradedKKMulZero prod x (ungradedKKOne hB) = x :=
  hprod.ungraded_one_right hB 0 x

/-- Associativity `(x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)` for the degree-`0` ungraded Kasparov product. -/
lemma IsKasparovProduct.ungraded_assoc_zero {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A D₁ D₂ B : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A]
    [NonUnitalCStarAlgebra D₁] [PartialOrder D₁] [StarOrderedRing D₁]
    [TopologicalSpace.SeparableSpace D₁]
    [NonUnitalCStarAlgebra D₂] [PartialOrder D₂] [StarOrderedRing D₂]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hD₁ : IsSigmaUnitalCStarAlgebra D₁) (hD₂ : IsSigmaUnitalCStarAlgebra D₂)
    (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A D₁) (y : UngradedKK 0 D₁ D₂)
    (z : UngradedKK 0 D₂ B) :
    ungradedKKMulZero prod (ungradedKKMulZero prod x y) z =
      ungradedKKMulZero prod x (ungradedKKMulZero prod y z) :=
  hprod.2.2.1 (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup D₁)
    (GradedCStarAction.trivialGroup D₂) (GradedCStarAction.trivialGroup B) hD₁ hD₂ hB 0 0 0 x y z

/-- Coordinate `(p, i)` of the UCT index pairing `KK_i(A, B) →+ (K_p(A) →+ K_{p + i}(B))`. -/
noncomputable def uctIndexCoord (prod : KKProductFamily.{u, 0} PUnit.{1}) (p i : Fin 2)
    (A B : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    UngradedKK i A B →+ (OperatorKTheory p A →+ OperatorKTheory (p + i) B) :=
  AddMonoidHom.flip (ungradedKKProduct prod (A := PUnitComplex.{u}) (D := A) (B := B) p i)

/-- Degree-`p` `K`-theory homomorphism `K_p(A) →+ K_p(B)` induced by `x ∈ KK_0(A, B)`. -/
noncomputable def kTheoryMapOfKKZero (prod : KKProductFamily.{u, 0} PUnit.{1}) (p : Fin 2)
    {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : UngradedKK 0 A B) :
    OperatorKTheory p A →+ OperatorKTheory p B :=
  (kasparovKKDegCast (add_zero p)).toAddMonoidHom.comp (uctIndexCoord prod p 0 A B x)

@[simp] lemma kTheoryMapOfKKZero_apply (prod : KKProductFamily.{u, 0} PUnit.{1}) (p : Fin 2)
    {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : UngradedKK 0 A B)
    (z : OperatorKTheory p A) :
    kTheoryMapOfKKZero prod p x z =
      kasparovKKDegCast (add_zero p) (ungradedKKProduct prod p 0 z x) := rfl

/-- The unit class `1_A ∈ KK_0(A, A)` induces the identity map on `K_p(A)`. -/
lemma kTheoryMapOfKKZero_one {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) (p : Fin 2) {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hA : IsSigmaUnitalCStarAlgebra A) :
    kTheoryMapOfKKZero prod p (ungradedKKOne hA) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun z ↦ hprod.ungraded_one_right hA p z

/-- The induced `K_p`-map is covariant with respect to degree-`0` Kasparov composition. -/
lemma kTheoryMapOfKKZero_mul {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) (p : Fin 2) {A D B : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hA : IsSigmaUnitalCStarAlgebra A)
    (hD : IsSigmaUnitalCStarAlgebra D) (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A D)
    (y : UngradedKK 0 D B) :
    kTheoryMapOfKKZero prod p (ungradedKKMulZero prod x y) =
      (kTheoryMapOfKKZero prod p y).comp (kTheoryMapOfKKZero prod p x) := by
  refine AddMonoidHom.ext fun z ↦ ?_
  fin_cases p
  · exact (hprod.2.2.1 (GradedCStarAction.trivialGroup PUnitComplex.{u})
      (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup D)
      (GradedCStarAction.trivialGroup B) hA hD hB 0 0 0 z x y).symm
  · exact (hprod.2.2.1 (GradedCStarAction.trivialGroup PUnitComplex.{u})
      (GradedCStarAction.trivialGroup A) (GradedCStarAction.trivialGroup D)
      (GradedCStarAction.trivialGroup B) hA hD hB 1 0 0 z x y).symm

/-- The Rosenberg–Schochet UCT index homomorphism
`γ_{A, B} : KK_i(A, B) →+ Hom(K_0(A), K_i(B)) × Hom(K_1(A), K_{i + 1}(B))`. -/
noncomputable def uctIndexMap (prod : KKProductFamily.{u, 0} PUnit.{1}) (i : Fin 2) (A B : Type u)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    UngradedKK i A B →+
      (OperatorKTheory 0 A →+ OperatorKTheory i B) ×
        (OperatorKTheory 1 A →+ OperatorKTheory (i + 1) B) :=
  AddMonoidHom.prod
    ((AddMonoidHom.compHom (kasparovKKDegCast (zero_add i)).toAddMonoidHom).comp
      (uctIndexCoord prod 0 i A B))
    ((AddMonoidHom.compHom (kasparovKKDegCast (add_comm 1 i)).toAddMonoidHom).comp
      (uctIndexCoord prod 1 i A B))

/-- The first component of the degree-`0` UCT index map is `kTheoryMapOfKKZero prod 0`. -/
lemma uctIndexMap_zero_fst (prod : KKProductFamily.{u, 0} PUnit.{1}) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : UngradedKK 0 A B) :
    (uctIndexMap prod 0 A B x).1 = kTheoryMapOfKKZero prod 0 x := rfl

/-- The second component of the degree-`0` UCT index map is `kTheoryMapOfKKZero prod 1`. -/
lemma uctIndexMap_zero_snd (prod : KKProductFamily.{u, 0} PUnit.{1}) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : UngradedKK 0 A B) :
    (uctIndexMap prod 0 A B x).2 = kTheoryMapOfKKZero prod 1 x := rfl

/-- Identity law: the UCT index map sends `1_A` to `(id_{K_0(A)}, id_{K_1(A)})`. -/
theorem uctIndexMap_one {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsSigmaUnitalCStarAlgebra A) :
    uctIndexMap prod 0 A A (ungradedKKOne hA) = (AddMonoidHom.id _, AddMonoidHom.id _) :=
  Prod.ext (kTheoryMapOfKKZero_one hprod 0 hA) (kTheoryMapOfKKZero_one hprod 1 hA)

/-- Multiplicativity of the degree-`0` UCT index map along Kasparov composition. -/
theorem uctIndexMap_mul_zero {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A D B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (hA : IsSigmaUnitalCStarAlgebra A) (hD : IsSigmaUnitalCStarAlgebra D)
    (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A D) (y : UngradedKK 0 D B) :
    uctIndexMap prod 0 A B (ungradedKKMulZero prod x y) =
      ((uctIndexMap prod 0 D B y).1.comp (uctIndexMap prod 0 A D x).1,
       (uctIndexMap prod 0 D B y).2.comp (uctIndexMap prod 0 A D x).2) :=
  Prod.ext (kTheoryMapOfKKZero_mul hprod 0 hA hD hB x y)
    (kTheoryMapOfKKZero_mul hprod 1 hA hD hB x y)

/-- If `x ∈ KK_0(A, B)` has vanishing UCT index map, then `kTheoryMapOfKKZero prod p x = 0`
for every `p : Fin 2`. -/
lemma kTheoryMapOfKKZero_eq_zero_of_uctIndexMap_eq_zero {prod : KKProductFamily.{u, 0} PUnit.{1}}
    {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {x : UngradedKK 0 A B}
    (hx : uctIndexMap prod 0 A B x = 0) (p : Fin 2) : kTheoryMapOfKKZero prod p x = 0 := by
  fin_cases p
  · exact congrArg Prod.fst hx
  · exact congrArg Prod.snd hx

/-- Covariant `Ext¹` functoriality induced on the UCT kernel by `y ∈ KK_0(B₁, B₂)`. -/
noncomputable def uctExtMapRight (prod : KKProductFamily.{u, 0} PUnit.{1}) (i : Fin 2)
    (A B₁ B₂ : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂] (y : UngradedKK 0 B₁ B₂) :
    (AbelianGroupExtOne (OperatorKTheory 0 A) (OperatorKTheory (i + 1) B₁) ×
      AbelianGroupExtOne (OperatorKTheory 1 A) (OperatorKTheory i B₁)) →+
    (AbelianGroupExtOne (OperatorKTheory 0 A) (OperatorKTheory (i + 1) B₂) ×
      AbelianGroupExtOne (OperatorKTheory 1 A) (OperatorKTheory i B₂)) :=
  AddMonoidHom.prodMap
    (abelianGroupExtOneMapRight (kTheoryMapOfKKZero prod (i + 1) y))
    (abelianGroupExtOneMapRight (kTheoryMapOfKKZero prod i y))

/-- Contravariant `Ext¹` functoriality induced on the UCT kernel by `x ∈ KK_0(A₁, A₂)`. -/
noncomputable def uctExtMapLeft (prod : KKProductFamily.{u, 0} PUnit.{1}) (i : Fin 2)
    (A₁ A₂ B : Type u) [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : UngradedKK 0 A₁ A₂) :
    (AbelianGroupExtOne (OperatorKTheory 0 A₂) (OperatorKTheory (i + 1) B) ×
      AbelianGroupExtOne (OperatorKTheory 1 A₂) (OperatorKTheory i B)) →+
    (AbelianGroupExtOne (OperatorKTheory 0 A₁) (OperatorKTheory (i + 1) B) ×
      AbelianGroupExtOne (OperatorKTheory 1 A₁) (OperatorKTheory i B)) :=
  AddMonoidHom.prodMap
    (abelianGroupExtOneMapLeft (kTheoryMapOfKKZero prod 0 x))
    (abelianGroupExtOneMapLeft (kTheoryMapOfKKZero prod 1 x))

/-- If `y ∈ KK_0(B₁, B₂)` has vanishing UCT index map, then the induced right `Ext¹` map
`uctExtMapRight prod i A B₁ B₂ y` is zero. -/
lemma uctExtMapRight_eq_zero_of_uctIndexMap_eq_zero {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (i : Fin 2) {A B₁ B₂ : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂] {y : UngradedKK 0 B₁ B₂}
    (hy : uctIndexMap prod 0 B₁ B₂ y = 0) :
    uctExtMapRight prod i A B₁ B₂ y = 0 := by
  ext e <;> simp [uctExtMapRight, kTheoryMapOfKKZero_eq_zero_of_uctIndexMap_eq_zero hy]

/-- Predicate asserting that a non-equivariant Kasparov product family `prod` satisfies
the Rosenberg–Schochet Universal Coefficient Theorem: for all `A ∈ InBootstrapClass`, `σ`-unital
`B`, and `i : Fin 2`, there is a split short exact sequence
`0 → Ext¹_ℤ(K_0(A), K_{i + 1}(B)) × Ext¹_ℤ(K_1(A), K_i(B)) → KK_i(A, B) →
  Hom(K_0(A), K_i(B)) × Hom(K_1(A), K_{i + 1}(B)) → 0`
whose kernel inclusion `κ` is natural in both variables along degree-`0` Kasparov products. -/
def SatisfiesUCT (prod : KKProductFamily.{u, 0} PUnit.{1}) : Prop :=
  ∃ κ : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      InBootstrapClass A → IsSigmaUnitalCStarAlgebra B → (i : Fin 2) →
      (AbelianGroupExtOne (OperatorKTheory 0 A) (OperatorKTheory (i + 1) B) ×
        AbelianGroupExtOne (OperatorKTheory 1 A) (OperatorKTheory i B)) →+ UngradedKK i A B,
    (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (hA : InBootstrapClass A) (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2),
        IsSplitAddShortExact (κ hA hB i) (uctIndexMap prod i A B)) ∧
    (∀ {A B₁ B₂ : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
        [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
        (hA : InBootstrapClass A) (hB₁ : IsSigmaUnitalCStarAlgebra B₁)
        (hB₂ : IsSigmaUnitalCStarAlgebra B₂) (i : Fin 2) (y : UngradedKK 0 B₁ B₂) (e),
        kasparovKKDegCast (add_zero i) (ungradedKKProduct prod i 0 (κ hA hB₁ i e) y) =
          κ hA hB₂ i (uctExtMapRight prod i A B₁ B₂ y e)) ∧
    (∀ {A₁ A₂ B : Type u} [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
        [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
        [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (hA₁ : InBootstrapClass A₁) (hA₂ : InBootstrapClass A₂)
        (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2) (x : UngradedKK 0 A₁ A₂) (e),
        kasparovKKDegCast (zero_add i) (ungradedKKProduct prod 0 i x (κ hA₂ hB i e)) =
          κ hA₁ hB i (uctExtMapLeft prod i A₁ A₂ B x e))

lemma satisfiesUCT_def (prod : KKProductFamily.{u, 0} PUnit.{1}) :
    SatisfiesUCT prod =
      (∃ κ : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
          [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
          InBootstrapClass A → IsSigmaUnitalCStarAlgebra B → (i : Fin 2) →
          (AbelianGroupExtOne (OperatorKTheory 0 A) (OperatorKTheory (i + 1) B) ×
            AbelianGroupExtOne (OperatorKTheory 1 A) (OperatorKTheory i B)) →+ UngradedKK i A B,
        (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
            [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
            (hA : InBootstrapClass A) (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2),
            IsSplitAddShortExact (κ hA hB i) (uctIndexMap prod i A B)) ∧
        (∀ {A B₁ B₂ : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
            [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
            [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
            (hA : InBootstrapClass A) (hB₁ : IsSigmaUnitalCStarAlgebra B₁)
            (hB₂ : IsSigmaUnitalCStarAlgebra B₂) (i : Fin 2) (y : UngradedKK 0 B₁ B₂) (e),
            kasparovKKDegCast (add_zero i) (ungradedKKProduct prod i 0 (κ hA hB₁ i e) y) =
              κ hA hB₂ i (uctExtMapRight prod i A B₁ B₂ y e)) ∧
        (∀ {A₁ A₂ B : Type u} [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
            [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
            [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
            (hA₁ : InBootstrapClass A₁) (hA₂ : InBootstrapClass A₂)
            (hB : IsSigmaUnitalCStarAlgebra B) (i : Fin 2) (x : UngradedKK 0 A₁ A₂) (e),
            kasparovKKDegCast (zero_add i) (ungradedKKProduct prod 0 i x (κ hA₂ hB i e)) =
              κ hA₁ hB i (uctExtMapLeft prod i A₁ A₂ B x e))) := rfl

/-- Predicate that `x ∈ KK_0(A, B)` is two-sided invertible under `prod`. -/
def IsKasparovInvertible (prod : KKProductFamily.{u, 0} PUnit.{1}) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsSigmaUnitalCStarAlgebra A) (hB : IsSigmaUnitalCStarAlgebra B)
    (x : UngradedKK 0 A B) : Prop :=
  ∃ y : UngradedKK 0 B A,
    ungradedKKMulZero prod x y = ungradedKKOne hA ∧
    ungradedKKMulZero prod y x = ungradedKKOne hB

lemma isKasparovInvertible_def (prod : KKProductFamily.{u, 0} PUnit.{1}) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsSigmaUnitalCStarAlgebra A) (hB : IsSigmaUnitalCStarAlgebra B)
    (x : UngradedKK 0 A B) :
    IsKasparovInvertible prod hA hB x =
      (∃ y : UngradedKK 0 B A,
        ungradedKKMulZero prod x y = ungradedKKOne hA ∧
        ungradedKKMulZero prod y x = ungradedKKOne hB) := rfl

@[simp, grind =] lemma isKasparovInvertible_iff (prod : KKProductFamily.{u, 0} PUnit.{1})
    {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsSigmaUnitalCStarAlgebra A) (hB : IsSigmaUnitalCStarAlgebra B)
    (x : UngradedKK 0 A B) :
    IsKasparovInvertible prod hA hB x ↔
      ∃ y : UngradedKK 0 B A,
        ungradedKKMulZero prod x y = ungradedKKOne hA ∧
        ungradedKKMulZero prod y x = ungradedKKOne hB := Iff.rfl

/-- Forward direction: a `KK`-invertible element between separable `C*`-algebras induces
bijections on `K_0` and `K_1`. -/
theorem IsKasparovInvertible.bijective_kTheoryMap {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
    {hA : IsSigmaUnitalCStarAlgebra A} {hB : IsSigmaUnitalCStarAlgebra B} {x : UngradedKK 0 A B}
    (hx : IsKasparovInvertible prod hA hB x) (p : Fin 2) :
    Function.Bijective (kTheoryMapOfKKZero prod p x) := by
  obtain ⟨y, hxy, hyx⟩ := hx
  have hL : (kTheoryMapOfKKZero prod p y).comp (kTheoryMapOfKKZero prod p x) = AddMonoidHom.id _ :=
    by rw [← kTheoryMapOfKKZero_mul hprod p hA hB hA x y, hxy, kTheoryMapOfKKZero_one hprod p hA]
  have hR : (kTheoryMapOfKKZero prod p x).comp (kTheoryMapOfKKZero prod p y) = AddMonoidHom.id _ :=
    by rw [← kTheoryMapOfKKZero_mul hprod p hB hA hB y x, hyx, kTheoryMapOfKKZero_one hprod p hB]
  exact ⟨Function.LeftInverse.injective (g := kTheoryMapOfKKZero prod p y) (DFunLike.congr_fun hL),
    Function.RightInverse.surjective (g := kTheoryMapOfKKZero prod p y) (DFunLike.congr_fun hR)⟩

/-- Predicate asserting that `A` and `B` are `KK`-equivalent. -/
def IsKKEquivalent (A B : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : Prop :=
  ∃ (prod : KKProductFamily.{u, 0} PUnit.{1}) (hA : IsSigmaUnitalCStarAlgebra A)
    (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A B),
    IsKasparovProduct prod ∧ IsKasparovInvertible prod hA hB x

lemma isKKEquivalent_def (A B : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    IsKKEquivalent A B =
      (∃ (prod : KKProductFamily.{u, 0} PUnit.{1}) (hA : IsSigmaUnitalCStarAlgebra A)
        (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A B),
        IsKasparovProduct prod ∧ IsKasparovInvertible prod hA hB x) := rfl

@[simp, grind =] lemma isKKEquivalent_iff (A B : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    IsKKEquivalent A B ↔
      ∃ (prod : KKProductFamily.{u, 0} PUnit.{1}) (hA : IsSigmaUnitalCStarAlgebra A)
        (hB : IsSigmaUnitalCStarAlgebra B) (x : UngradedKK 0 A B),
        IsKasparovProduct prod ∧ IsKasparovInvertible prod hA hB x := Iff.rfl

end KasparovProductAPI

/-! ### 2. Canonical Proved Megatheorem Pillars -/

section Megatheorems

/-- Type of reduced descent homomorphism families
`j_r^G : KK_i^G(A, B) →+ KK_i(A ⋊_r G, B ⋊_r G)` on `TauCeti.CStarAction.regularAlgebra`. -/
abbrev ReducedDescentFamily.{u', v'} (G : Type v') [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :=
  ∀ {A B : Type u'} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
    (α : CStarAction G A) (β : CStarAction G B)
    {HA HB : Type u'} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB)),
    Function.Injective ρA → Function.Injective ρB → ∀ (i : Fin 2),
    KasparovKKDeg i (GradedCStarAction.ofCStarAction α)
      (GradedCStarAction.ofCStarAction β) →+
      @UngradedKK.{max u' v'} i (CStarAction.regularAlgebra α ρA μ)
        (CStarAction.regularAlgebra β ρB μ) _ _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)

/-- Diagonal element `diag(b 0, b 1)` in `B ⊗̂ ℂℓ_1` for the trivial grading `StarAlgEquiv.refl`.
Every element of `CliffordOneTensor (.refl ℂ B)` has this form since its off-diagonal entries
satisfy `x = -x`, hence vanish. -/
noncomputable def cliffordOneTrivialDiag {B : Type*} [NonUnitalCStarAlgebra B] (b : Fin 2 → B) :
    CliffordOneTensor (StarAlgEquiv.refl ℂ B) :=
  ⟨CStarMatrix.ofMatrix fun p q ↦ if p = q then b p else 0,
    (mem_cliffordOneSubalgebra_iff _).mpr fun p q ↦ by
      change (if p = q then b p else 0) = cliffordDiagSign p q • (if p = q then b p else 0)
      by_cases h : p = q <;> simp [cliffordDiagSign, h]⟩

/-- Cycle-level characterization of Kasparov's canonical degree-`0` reduced descent
`(E, γ_E, U, φ, F) ↦ (E ⋊_r G, γ_E ⋊_r G, φ ⋊_r U, F ⋊_r G)` (Kasparov 1988, *Invent. Math.* 91,
§3.8 & Theorem 3.11): `cr` contains a dense linear image `ι : C_c(G, E) →ₗ[ℂ] cr.carrier` on which
the `(B ⋊_r G)`-valued inner product, right `(B ⋊_r G)`-action, `ℤ/2ℤ`-grading, integrated left
`(A ⋊_r G)`-representation, and Fredholm operator are given by Kasparov's explicit twisted
convolution formulas, pinning down `cr` uniquely up to unitary equivalence of Kasparov cycles. -/
def IsCanonicalReducedDescentCycle {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (α : CStarAction G A) (β : CStarAction G B)
    {HA HB : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
    (c : EquivariantKasparovCycle (GradedCStarAction.ofCStarAction α)
      (GradedCStarAction.ofCStarAction β))
    (cr : @EquivariantKasparovCycle.{max u v, 0} PUnit.{1}
      (CStarAction.regularAlgebra α ρA μ) (CStarAction.regularAlgebra β ρB μ) _ _ _ _
      (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
      (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
      (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra β ρB μ) _)) : Prop :=
  let _ : PartialOrder (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrderedRing _
  ∃ ι : C_c(G, c.carrier) →ₗ[ℂ] cr.carrier,
    DenseRange ι ∧
    (∀ ξ η : C_c(G, c.carrier), ∃ k : CStarAction.ConvolutionAlgebra β μ,
      (∀ s : G, k.ofConv s =
        ∫ t : G, β t⁻¹ (MulOpposite.unop (inner Bᵐᵒᵖ (ξ t) (η (t * s)))) ∂μ) ∧
      MulOpposite.unop (inner (CStarAction.regularAlgebra β ρB μ)ᵐᵒᵖ (ι ξ) (ι η)) =
        CStarAction.RegularCrossedProduct.of β ρB μ k) ∧
    (∀ (ξ : C_c(G, c.carrier)) (b : CStarAction.ConvolutionAlgebra β μ),
      ∃ ζ : C_c(G, c.carrier),
        (∀ s : G, ζ s = ∫ t : G, MulOpposite.op (β t (b.ofConv (t⁻¹ * s))) • ξ t ∂μ) ∧
        MulOpposite.op (CStarAction.RegularCrossedProduct.of β ρB μ b) • ι ξ = ι ζ) ∧
    (∀ ξ : C_c(G, c.carrier), ∃ ζ : C_c(G, c.carrier),
      (∀ s : G, ζ s = c.grading (ξ s)) ∧ cr.grading (ι ξ) = ι ζ) ∧
    (∀ (a : CStarAction.ConvolutionAlgebra α μ) (ξ : C_c(G, c.carrier)),
      ∃ ζ : C_c(G, c.carrier),
        (∀ s : G, ζ s = ∫ r : G, c.rep (a.ofConv r) (c.groupAction r (ξ (r⁻¹ * s))) ∂μ) ∧
        cr.rep (CStarAction.RegularCrossedProduct.of α ρA μ a) (ι ξ) = ι ζ) ∧
    (∀ ξ : C_c(G, c.carrier), ∃ ζ : C_c(G, c.carrier),
      (∀ s : G, ζ s = c.operator (ξ s)) ∧ cr.operator (ι ξ) = ι ζ)

/-- Cycle-level characterization of Kasparov's canonical degree-`1` reduced descent on
`KK_1^G(A, B) = KK^G(A, B ⊗̂ ℂℓ_1)` (via the canonical identification
`(B ⊗̂ ℂℓ_1) ⋊_r G ≅ (B ⋊_r G) ⊗̂ ℂℓ_1` on `cliffordOneTrivialDiag`), pinning down `cr` uniquely
up to unitary equivalence of Kasparov cycles. -/
def IsCanonicalReducedDescentCycleOne {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (α : CStarAction G A) (β : CStarAction G B)
    {HA HB : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
    (c : EquivariantKasparovCycle (GradedCStarAction.ofCStarAction α)
      (cliffordOneAction (GradedCStarAction.ofCStarAction β)))
    (cr :
      let _ : PartialOrder (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (CStarAction.regularAlgebra β ρB μ) :=
        CStarAlgebra.spectralOrderedRing _
      EquivariantKasparovCycle
        (GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ))
        (cliffordOneAction
          (GradedCStarAction.trivialGroup (CStarAction.regularAlgebra β ρB μ)))) : Prop :=
  let _ : PartialOrder (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrderedRing _
  let B₁ := CliffordOneTensor (GradedCStarAction.ofCStarAction β).grading
  let Br₁ := CliffordOneTensor
    (GradedCStarAction.trivialGroup (CStarAction.regularAlgebra β ρB μ)).grading
  ∃ ι : C_c(G, c.carrier) →ₗ[ℂ] cr.carrier,
    DenseRange ι ∧
    (∀ ξ η : C_c(G, c.carrier), ∃ k : Fin 2 → CStarAction.ConvolutionAlgebra β μ,
      (∀ (d : Fin 2) (s : G), (k d).ofConv s =
        ∫ t : G, β t⁻¹ ((MulOpposite.unop (inner B₁ᵐᵒᵖ (ξ t) (η (t * s)))).1 d d) ∂μ) ∧
      MulOpposite.unop (inner Br₁ᵐᵒᵖ (ι ξ) (ι η)) =
        cliffordOneTrivialDiag (fun d ↦ CStarAction.RegularCrossedProduct.of β ρB μ (k d))) ∧
    (∀ (ξ : C_c(G, c.carrier)) (b : Fin 2 → CStarAction.ConvolutionAlgebra β μ),
      ∃ ζ : C_c(G, c.carrier),
        (∀ s : G, ζ s = ∫ t : G,
          MulOpposite.op
            (show B₁ from cliffordOneTrivialDiag (fun d ↦ β t ((b d).ofConv (t⁻¹ * s)))) •
            ξ t ∂μ) ∧
        MulOpposite.op
          (show Br₁ from
            cliffordOneTrivialDiag (fun d ↦ CStarAction.RegularCrossedProduct.of β ρB μ (b d))) •
          ι ξ = ι ζ) ∧
    (∀ ξ : C_c(G, c.carrier), ∃ ζ : C_c(G, c.carrier),
      (∀ s : G, ζ s = c.grading (ξ s)) ∧ cr.grading (ι ξ) = ι ζ) ∧
    (∀ (a : CStarAction.ConvolutionAlgebra α μ) (ξ : C_c(G, c.carrier)),
      ∃ ζ : C_c(G, c.carrier),
        (∀ s : G, ζ s = ∫ r : G, c.rep (a.ofConv r) (c.groupAction r (ξ (r⁻¹ * s))) ∂μ) ∧
        cr.rep (CStarAction.RegularCrossedProduct.of α ρA μ a) (ι ξ) = ι ζ) ∧
    (∀ ξ : C_c(G, c.carrier), ∃ ζ : C_c(G, c.carrier),
      (∀ s : G, ζ s = c.operator (ξ s)) ∧ cr.operator (ι ξ) = ι ζ)

/-- Predicate characterizing Kasparov's canonical reduced descent family `j_r^G`
(Kasparov 1988, *Invent. Math.* 91, Theorem 3.11): unitality on `idClass`, graded
multiplicativity intertwining `prod` and `prod_r`, and exact agreement on every equivariant
Kasparov cycle in degrees `0` and `1` with the concrete Hilbert-module reduced crossed product
`(E, γ_E, U, φ, F) ↦ (E ⋊_r G, γ_E ⋊_r G, φ ⋊_r U, F ⋊_r G)`. -/
def IsReducedDescent {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (prod : KKProductFamily.{u, v} G) (prod_r : KKProductFamily.{max u v, 0} PUnit.{1})
    (jr : ReducedDescentFamily.{u, v} G μ) : Prop :=
  (∀ {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] (α : CStarAction G A)
      {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
      (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA)
      (hA : IsSigmaUnitalCStarAlgebra A),
      ∃ hAr : @IsSigmaUnitalCStarAlgebra (CStarAction.regularAlgebra α ρA μ) _
          (CStarAlgebra.spectralOrder _),
        jr α α ρA ρA hρA hρA 0
          (KasparovKK.idClass (GradedCStarAction.ofCStarAction α) hA) =
          @ungradedKKOne.{max u v} (CStarAction.regularAlgebra α ρA μ) _
            (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) hAr) ∧
  (∀ {A D B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra D] [PartialOrder D]
      [StarOrderedRing D] [TopologicalSpace.SeparableSpace D] [NonUnitalCStarAlgebra B]
      [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
      (α : CStarAction G A) (δ : CStarAction G D) (β : CStarAction G B)
      {HA HD HB : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
      [CompleteSpace HA] [NormedAddCommGroup HD] [InnerProductSpace ℂ HD]
      [CompleteSpace HD] [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
      [CompleteSpace HB] (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA))
      (ρD : D →⋆ₙₐ[ℂ] (HD →L[ℂ] HD)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
      (hρA : Function.Injective ρA) (hρD : Function.Injective ρD)
      (hρB : Function.Injective ρB) (i j : Fin 2)
      (x : KasparovKKDeg i (GradedCStarAction.ofCStarAction α)
        (GradedCStarAction.ofCStarAction δ))
      (y : KasparovKKDeg j (GradedCStarAction.ofCStarAction δ)
        (GradedCStarAction.ofCStarAction β)),
      jr α β ρA ρB hρA hρB (i + j)
        (prod (GradedCStarAction.ofCStarAction α) (GradedCStarAction.ofCStarAction δ)
          (GradedCStarAction.ofCStarAction β) i j x y) =
        @ungradedKKProduct.{max u v} prod_r (CStarAction.regularAlgebra α ρA μ)
          (CStarAction.regularAlgebra δ ρD μ) (CStarAction.regularAlgebra β ρB μ)
          _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
          _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
          _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
          i j (jr α δ ρA ρD hρA hρD i x) (jr δ β ρD ρB hρD hρB j y)) ∧
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
      (α : CStarAction G A) (β : CStarAction G B)
      {HA HB : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
      [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
      (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
      (hρA : Function.Injective ρA) (hρB : Function.Injective ρB)
      (c : EquivariantKasparovCycle (GradedCStarAction.ofCStarAction α)
        (GradedCStarAction.ofCStarAction β)),
      ∃ cr, IsCanonicalReducedDescentCycle μ α β ρA ρB c cr ∧
        jr α β ρA ρB hρA hρB 0 (KasparovKK.mk c) =
          @KasparovKK.mk.{max u v, 0} PUnit.{1}
            (CStarAction.regularAlgebra α ρA μ) (CStarAction.regularAlgebra β ρB μ) _ _ _ _
            (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
            (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
            (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra β ρB μ) _) cr) ∧
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
      (α : CStarAction G A) (β : CStarAction G B)
      {HA HB : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
      [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
      (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (ρB : B →⋆ₙₐ[ℂ] (HB →L[ℂ] HB))
      (hρA : Function.Injective ρA) (hρB : Function.Injective ρB)
      (c : EquivariantKasparovCycle (GradedCStarAction.ofCStarAction α)
        (cliffordOneAction (GradedCStarAction.ofCStarAction β))),
      let _ : PartialOrder (CStarAction.regularAlgebra β ρB μ) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (CStarAction.regularAlgebra β ρB μ) :=
        CStarAlgebra.spectralOrderedRing _
      ∃ cr, IsCanonicalReducedDescentCycleOne μ α β ρA ρB c cr ∧
        jr α β ρA ρB hρA hρB 1 (KasparovKK.mk c) = KasparovKK.mk cr)

end Megatheorems

/-! ### 3. UCT Consequences and Standard `@[megatheorem_corollary]` Theorems -/

section Corollaries

/-- Algebraic step (under standard Lean axioms): if `x ∈ KK_0(A, B)` and `y ∈ KK_0(B, A)` satisfy
`(1_A - x ⊗ y)^2 = 0` and `(1_B - y ⊗ x)^2 = 0`, then `x` is two-sided `KK`-invertible. -/
private lemma isKasparovInvertible_of_sq_zero_defects {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace B]
    {hAσ : IsSigmaUnitalCStarAlgebra A} {hBσ : IsSigmaUnitalCStarAlgebra B}
    {x : UngradedKK 0 A B} (y : UngradedKK 0 B A)
    (hu2 : ungradedKKMulZero prod (ungradedKKOne hAσ - ungradedKKMulZero prod x y)
      (ungradedKKOne hAσ - ungradedKKMulZero prod x y) = 0)
    (hv2 : ungradedKKMulZero prod (ungradedKKOne hBσ - ungradedKKMulZero prod y x)
      (ungradedKKOne hBσ - ungradedKKMulZero prod y x) = 0) :
    IsKasparovInvertible prod hAσ hBσ x := by
  set u : UngradedKK 0 A A := ungradedKKOne hAσ - ungradedKKMulZero prod x y
  set v : UngradedKK 0 B B := ungradedKKOne hBσ - ungradedKKMulZero prod y x
  let yR : UngradedKK 0 B A := ungradedKKMulZero prod y (ungradedKKOne hAσ + u)
  let yL : UngradedKK 0 B A := ungradedKKMulZero prod (ungradedKKOne hBσ + v) y
  have hxyR : ungradedKKMulZero prod x yR = ungradedKKOne hAσ := by
    have hxy_eq : ungradedKKMulZero prod x y = ungradedKKOne hAσ - u :=
      (sub_sub_cancel _ _).symm
    calc ungradedKKMulZero prod x yR
        = ungradedKKMulZero prod (ungradedKKMulZero prod x y) (ungradedKKOne hAσ + u) :=
          (hprod.ungraded_assoc_zero hBσ hAσ hAσ x y _).symm
      _ = ungradedKKMulZero prod (ungradedKKOne hAσ - u) (ungradedKKOne hAσ + u) := by
          rw [hxy_eq]
      _ = ungradedKKOne hAσ - ungradedKKMulZero prod u u := by
          simp only [map_sub, map_add, AddMonoidHom.sub_apply,
            hprod.ungraded_one_left hAσ hAσ, hprod.ungraded_one_right_zero hAσ]; abel
      _ = ungradedKKOne hAσ := by rw [hu2, sub_zero]
  have hyLx : ungradedKKMulZero prod yL x = ungradedKKOne hBσ := by
    have hyx_eq : ungradedKKMulZero prod y x = ungradedKKOne hBσ - v :=
      (sub_sub_cancel _ _).symm
    calc ungradedKKMulZero prod yL x
        = ungradedKKMulZero prod (ungradedKKOne hBσ + v) (ungradedKKMulZero prod y x) :=
          hprod.ungraded_assoc_zero hBσ hAσ hBσ _ y x
      _ = ungradedKKMulZero prod (ungradedKKOne hBσ + v) (ungradedKKOne hBσ - v) := by
          rw [hyx_eq]
      _ = ungradedKKOne hBσ - ungradedKKMulZero prod v v := by
          simp only [map_add, map_sub, AddMonoidHom.add_apply,
            hprod.ungraded_one_left hBσ hBσ, hprod.ungraded_one_right_zero hBσ]; abel
      _ = ungradedKKOne hBσ := by rw [hv2, sub_zero]
  have hyEq : yL = yR := calc
    yL = ungradedKKMulZero prod yL (ungradedKKOne hAσ) :=
          (hprod.ungraded_one_right_zero hAσ yL).symm
    _ = ungradedKKMulZero prod yL (ungradedKKMulZero prod x yR) := by rw [hxyR]
    _ = ungradedKKMulZero prod (ungradedKKMulZero prod yL x) yR :=
          (hprod.ungraded_assoc_zero hAσ hBσ hAσ yL x yR).symm
    _ = ungradedKKMulZero prod (ungradedKKOne hBσ) yR := by rw [hyLx]
    _ = yR := hprod.ungraded_one_left hBσ hAσ yR
  exact ⟨yR, hxyR, hyEq ▸ hyLx⟩

/-- **KK-Equivalence Criterion in `𝒩` (`cor:w2m012-kk-equivalence-criterion`).**
Given a Kasparov product `prod` satisfying `SatisfiesUCT prod`, `A, B ∈ 𝒩`, and group isomorphisms
`ψ₀ : K_0(A) ≃+ K_0(B)` and `ψ₁ : K_1(A) ≃+ K_1(B)`, there exists a two-sided `KK`-invertible
element `x ∈ KK_0(A, B)` lifting `(ψ₀, ψ₁)`. -/
theorem exists_kasparovInverse_of_kTheory_equiv {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) (huct : SatisfiesUCT prod) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hA : InBootstrapClass A) (hB : InBootstrapClass B)
    (ψ₀ : OperatorKTheory 0 A ≃+ OperatorKTheory 0 B)
    (ψ₁ : OperatorKTheory 1 A ≃+ OperatorKTheory 1 B) :
    ∃ x : UngradedKK 0 A B,
      uctIndexMap prod 0 A B x = (ψ₀.toAddMonoidHom, ψ₁.toAddMonoidHom) ∧
      IsKasparovInvertible prod hA.isSigmaUnital hB.isSigmaUnital x := by
  have : TopologicalSpace.SeparableSpace A := hA.separableSpace
  have : TopologicalSpace.SeparableSpace B := hB.separableSpace
  obtain ⟨κ, hsex, hnatR, -⟩ := huct
  have hAσ := hA.isSigmaUnital
  have hBσ := hB.isSigmaUnital
  obtain ⟨x, hx⟩ := (hsex hA hBσ 0).1.2.1 (ψ₀.toAddMonoidHom, ψ₁.toAddMonoidHom)
  obtain ⟨y, hy⟩ := (hsex hB hAσ 0).1.2.1 (ψ₀.symm.toAddMonoidHom, ψ₁.symm.toAddMonoidHom)
  have hsqZero : ∀ {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      (hC : InBootstrapClass C) (w : UngradedKK 0 C C),
      uctIndexMap prod 0 C C w = 0 → ungradedKKMulZero prod w w = 0 := by
    intro C _ _ _ hC w hw
    obtain ⟨e, he⟩ := ((hsex hC hC.isSigmaUnital 0).1.2.2 w).mp hw
    rw [← he]
    have hnat := hnatR hC hC.isSigmaUnital hC.isSigmaUnital 0 (κ hC hC.isSigmaUnital 0 e) e
    have hR0 : uctExtMapRight prod 0 C C C (κ hC hC.isSigmaUnital 0 e) = 0 :=
      uctExtMapRight_eq_zero_of_uctIndexMap_eq_zero 0 (he.symm ▸ hw)
    simpa [ungradedKKMulZero, hR0] using hnat
  have hu0 : uctIndexMap prod 0 A A (ungradedKKOne hAσ - ungradedKKMulZero prod x y) = 0 := by
    rw [map_sub, uctIndexMap_one hprod A hAσ, uctIndexMap_mul_zero hprod hAσ hBσ hAσ x y, hx, hy,
      show ψ₀.symm.toAddMonoidHom.comp ψ₀.toAddMonoidHom = AddMonoidHom.id _ from
        AddMonoidHom.ext ψ₀.left_inv,
      show ψ₁.symm.toAddMonoidHom.comp ψ₁.toAddMonoidHom = AddMonoidHom.id _ from
        AddMonoidHom.ext ψ₁.left_inv, sub_self]
  have hv0 : uctIndexMap prod 0 B B (ungradedKKOne hBσ - ungradedKKMulZero prod y x) = 0 := by
    rw [map_sub, uctIndexMap_one hprod B hBσ, uctIndexMap_mul_zero hprod hBσ hAσ hBσ y x, hx, hy,
      show ψ₀.toAddMonoidHom.comp ψ₀.symm.toAddMonoidHom = AddMonoidHom.id _ from
        AddMonoidHom.ext ψ₀.right_inv,
      show ψ₁.toAddMonoidHom.comp ψ₁.symm.toAddMonoidHom = AddMonoidHom.id _ from
        AddMonoidHom.ext ψ₁.right_inv, sub_self]
  exact ⟨x, hx, isKasparovInvertible_of_sq_zero_defects hprod y
    (hsqZero hA _ hu0) (hsqZero hB _ hv0)⟩

/-- In the bootstrap class `𝒩`, for a Kasparov product `prod` satisfying `SatisfiesUCT prod`,
`x ∈ KK_0(A, B)` is `KK`-invertible if and only if `x` induces bijections on both `K_0` and
`K_1`. -/
theorem isKasparovInvertible_iff_bijective_kTheoryMap {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) (huct : SatisfiesUCT prod) {A B : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (hA : InBootstrapClass A) (hB : InBootstrapClass B)
    (x : UngradedKK 0 A B) :
    IsKasparovInvertible prod hA.isSigmaUnital hB.isSigmaUnital x ↔
      Function.Bijective (kTheoryMapOfKKZero prod 0 x) ∧
      Function.Bijective (kTheoryMapOfKKZero prod 1 x) := by
  have : TopologicalSpace.SeparableSpace A := hA.separableSpace
  have : TopologicalSpace.SeparableSpace B := hB.separableSpace
  refine ⟨fun hx ↦ ⟨hx.bijective_kTheoryMap hprod 0, hx.bijective_kTheoryMap hprod 1⟩, ?_⟩
  rintro ⟨h0, h1⟩
  obtain ⟨x', hx', y', hx'y', hy'x'⟩ := exists_kasparovInverse_of_kTheory_equiv hprod huct hA hB
    (AddEquiv.ofBijective _ h0) (AddEquiv.ofBijective _ h1)
  obtain ⟨κ, hsex, hnatR, -⟩ := huct
  have hAσ := hA.isSigmaUnital
  have hBσ := hB.isSigmaUnital
  have hxx' : uctIndexMap prod 0 A B x = uctIndexMap prod 0 A B x' := by
    rw [hx']; exact Prod.ext rfl rfl
  have hsqZero : ∀ {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      (hC : InBootstrapClass C) (w : UngradedKK 0 C C),
      uctIndexMap prod 0 C C w = 0 → ungradedKKMulZero prod w w = 0 := by
    intro C _ _ _ hC w hw
    obtain ⟨e, he⟩ := ((hsex hC hC.isSigmaUnital 0).1.2.2 w).mp hw
    rw [← he]
    have hR0 : uctExtMapRight prod 0 C C C (κ hC hC.isSigmaUnital 0 e) = 0 :=
      uctExtMapRight_eq_zero_of_uctIndexMap_eq_zero 0 (he.symm ▸ hw)
    simpa [ungradedKKMulZero, hR0] using
      hnatR hC hC.isSigmaUnital hC.isSigmaUnital 0 (κ hC hC.isSigmaUnital 0 e) e
  have hu0 : uctIndexMap prod 0 A A (ungradedKKOne hAσ - ungradedKKMulZero prod x y') = 0 := by
    rw [map_sub, uctIndexMap_one hprod A hAσ, uctIndexMap_mul_zero hprod hAσ hBσ hAσ x y',
      hxx', ← uctIndexMap_mul_zero hprod hAσ hBσ hAσ x' y', hx'y', uctIndexMap_one hprod A hAσ,
      sub_self]
  have hv0 : uctIndexMap prod 0 B B (ungradedKKOne hBσ - ungradedKKMulZero prod y' x) = 0 := by
    rw [map_sub, uctIndexMap_one hprod B hBσ, uctIndexMap_mul_zero hprod hBσ hAσ hBσ y' x,
      hxx', ← uctIndexMap_mul_zero hprod hBσ hAσ hBσ y' x', hy'x', uctIndexMap_one hprod B hBσ,
      sub_self]
  exact isKasparovInvertible_of_sq_zero_defects hprod y' (hsqZero hA _ hu0) (hsqZero hB _ hv0)

/-- Helper lemma: any two-sided `KK`-invertible element under a Kasparov product witnesses
`IsKKEquivalent A B`. -/
theorem IsKasparovInvertible.isKKEquivalent {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (hprod : IsKasparovProduct prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {hAσ : IsSigmaUnitalCStarAlgebra A} {hBσ : IsSigmaUnitalCStarAlgebra B}
    {x : UngradedKK 0 A B} (hx : IsKasparovInvertible prod hAσ hBσ x) :
    IsKKEquivalent A B :=
  ⟨prod, hAσ, hBσ, x, hprod, hx⟩

/-- When `prod` satisfies `SatisfiesUCT prod` and `K_0(A)`, `K_1(A)` are projective (in particular,
free) `ℤ`-modules, `uctIndexMap prod i A B` is an isomorphism. -/
theorem bijective_uctIndexMap_of_projective_kTheory {prod : KKProductFamily.{u, 0} PUnit.{1}}
    (huct : SatisfiesUCT prod) {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : InBootstrapClass A) (hB : IsSigmaUnitalCStarAlgebra B)
    [Module.Projective ℤ (OperatorKTheory 0 A)] [Module.Projective ℤ (OperatorKTheory 1 A)]
    (i : Fin 2) : Function.Bijective (uctIndexMap prod i A B) := by
  obtain ⟨κ, hsex, -, -⟩ := huct
  have : Subsingleton (AbelianGroupExtOne (OperatorKTheory 0 A) (OperatorKTheory (i + 1) B)) :=
    subsingleton_abelianGroupExtOne_of_projective _ _
  have : Subsingleton (AbelianGroupExtOne (OperatorKTheory 1 A) (OperatorKTheory i B)) :=
    subsingleton_abelianGroupExtOne_of_projective _ _
  exact bijective_right_of_isAddShortExact_subsingleton_left (hsex hA hB i).1

end Corollaries

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCaseWitnesses

/-- Base cases: `σ`-unitality for unital and separable `C*`-algebras, split
short exactness of `0 → ℤ → ℤ × ℤ → ℤ → 0`, spatial tensor product `ℂ ⊗_min ℂ ≅ ℂ`, bootstrap
membership of `PUnitComplex`, genuine noncommutativity of `ℂ ⊗̂ ℂℓ_2 ≃⋆ₐ[ℂ] M₂(ℂ)`, inverse cycles
`[c] + [c.opposite] = 0`, and `γ(1_A) = (id, id)`. -/
theorem kk_base_witnesses_pureZFC :
    IsSigmaUnitalCStarAlgebra ℂ ∧
    IsSigmaUnitalCStarAlgebra PUnitComplex.{u} ∧
    IsSplitAddShortExact (AddMonoidHom.inl ℤ ℤ) (AddMonoidHom.snd ℤ ℤ) ∧
    IsSpatialCStarTensorProduct ℂ ℂ ℂ (LinearMap.mul ℂ ℂ) ∧
    InBootstrapClass PUnitComplex.{u} ∧
    (∃ x y : CliffordPowTensor 2 (GradedCStarAction.trivialGroup ℂ), x * y ≠ y * x) ∧
    (∀ (c : EquivariantKasparovCycle (GradedCStarAction.trivialGroup ℂ)
        (GradedCStarAction.trivialGroup ℂ)),
      KasparovKK.mk c + KasparovKK.mk c.opposite = 0) ∧
    (∀ (prod : KKProductFamily.{u, 0} PUnit.{1}), IsKasparovProduct prod →
      uctIndexMap prod 0 PUnitComplex.{u} PUnitComplex.{u}
        (ungradedKKOne inBootstrapClass_punitComplex.isSigmaUnital) =
        (AddMonoidHom.id _, AddMonoidHom.id _)) :=
  ⟨isSigmaUnitalCStarAlgebra_of_unital ℂ,
   isSigmaUnitalCStarAlgebra_of_separableSpace PUnitComplex.{u},
   isSplitAddShortExact_inl_snd_int,
   isSpatialCStarTensorProduct_complex,
   inBootstrapClass_punitComplex,
   not_commutative_cliffordTwoComplex,
   fun c ↦ KasparovKK.mk_add_opposite c,
   fun _ hprod ↦ uctIndexMap_one hprod PUnitComplex.{u} inBootstrapClass_punitComplex.isSigmaUnital⟩

/-- Sharpness witness: `0 → ℤ →×2 ℤ → ℤ/2ℤ → 0` is short exact but fails to
split additively, witnessing why `Ext¹_ℤ` is genuinely nontrivial in the UCT. -/
theorem sharpness_nonsplit_ext_zmod_two_pureZFC :
    IsAddShortExact (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ) (Int.castAddHom (ZMod 2)) ∧
    ¬ IsSplitAddShortExact (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ) (Int.castAddHom (ZMod 2)) :=
  ⟨isAddShortExact_zmod_two, not_isSplitAddShortExact_zmod_two⟩

/-- Sharpness witness: `C₀(DiscreteReal, ℂ)` is not `σ`-unital, showing the
`σ`-unitality hypothesis in Kasparov's product and the UCT is non-vacuous. -/
theorem sharpness_sigmaUnital_discreteReal_pureZFC :
    ¬ IsSigmaUnitalCStarAlgebra C₀(DiscreteReal, ℂ) :=
  not_isSigmaUnitalCStarAlgebra_zeroAtInfty_discreteReal

/-- Sharpness witnesses (under standard Lean axioms): grading preservation on `ℂ ⊗̂ ℂℓ_1`, Real
conjugate-linearity, and spatial tensor product faithfulness/density are all nontrivial. -/
theorem sharpness_equivariance_and_tensor_pureZFC :
    ¬ IsEquivariantDegreeZeroStarHom (cliffordOneAction (GradedCStarAction.trivialGroup ℂ))
        (GradedCStarAction.trivialGroup ℂ) (cliffordOneTopLeftHom (A := ℂ)) ∧
    ¬ (∀ (c z : ℂ), (id : ℂ → ℂ) (c • z) = star c • id z) ∧
    ¬ IsSpatialCStarTensorProduct ℂ ℂ ℂ 0 :=
  ⟨not_isEquivariantDegreeZeroStarHom_cliffordOneTopLeftHom,
   not_isRealConjLinear_id_complex,
   not_isSpatialCStarTensorProduct_zero⟩

end BaseCaseWitnesses

end PaperLib
