module

public import PaperLib.Algebra.NonAssociative.Structurable.Simple
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Meta.Megatheorem

/-!
# Smirnov's Classification and Decomposition of Structurable Algebras

Canonical external pillar megatheorem formalizing O. N. Smirnov's (1990) unified structure and
classification theorem for finite-dimensional semisimple structurable algebras over an algebraically
closed field $K$ of characteristic $p \ne 2, 3, 5$ (extending B. N. Allison's 1978 classification in
characteristic $0$), together with `@[megatheorem_corollary]` proofs of both the Allison–Smirnov
simple classification and Smirnov's Wedderburn-type finite direct-product decomposition, as well as
invariance, base-case, and hypothesis-sharpness results proved under standard Lean axioms.

## Main definitions

- `PaperLib.StructurableAlgebra.piStarRingOfNonAssoc`: coordinatewise `StarRing` instance on a
  dependent product `∀ i, B i` of nonassociative star-rings.

## Main results

- **Canonical megatheorem**:
  - `PaperLib.StructurableAlgebra.smirnov_semisimple_classification`: over an algebraically closed
    field `K` with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `(5 : K) ≠ 0`, every finite-dimensional
    semisimple structurable `K`-algebra is isomorphic via a multiplicative `K`-linear
    star-equivalence to a nonempty finite direct product `∀ i : Fin n, B i` of finite-dimensional
    simple structurable `K`-algebras, each belonging to Smirnov's six classes `S1`--`S6`
    (`IsSmirnovSimple K (B i)`).
- **Derived `@[megatheorem_corollary]` theorems and ergonomic interfaces**:
  - `PaperLib.StructurableAlgebra.smirnov_simple_classification`: proved from
    `PaperLib.StructurableAlgebra.smirnov_semisimple_classification` by showing simplicity forces a
    single factor (`n = 1`) and transporting `IsSmirnovSimple` along multiplicative
    star-equivalences.
  - `PaperLib.StructurableAlgebra.smirnov_semisimple_decomposition`: proved directly from
    `PaperLib.StructurableAlgebra.smirnov_semisimple_classification`.
  - `PaperLib.StructurableAlgebra.IsSimple.isSmirnovSimple`,
    `PaperLib.StructurableAlgebra.IsSimple.isSmirnovSimple_of_charP`
  - `PaperLib.StructurableAlgebra.IsSemisimple.exists_directProduct_isSimple`,
    `PaperLib.StructurableAlgebra.IsSemisimple.exists_directProduct_isSimple_of_charP`
  - `PaperLib.StructurableAlgebra.IsSemisimple.isSmirnovSemisimple`,
    `PaperLib.StructurableAlgebra.IsSemisimple.isSmirnovSemisimple_of_charP`
- **Invariance, base cases, and hypothesis-sharpness theorems (under standard Lean axioms)**:
  - `PaperLib.StructurableAlgebra.two_ne_zero_of_charP`,
    `PaperLib.StructurableAlgebra.three_ne_zero_of_charP`,
    `PaperLib.StructurableAlgebra.five_ne_zero_of_charP`
  - `PaperLib.StructurableAlgebra.IsMulStarEquiv.isSmirnovSimple_iff`: invariance of Smirnov's six
    simple classes under any multiplicative `K`-linear star-equivalence.
  - `PaperLib.StructurableAlgebra.isSimple_and_isSmirnovSimple_of_finrank_eq_one`: 1-dimensional
    base case proved unconditionally under standard Lean axioms over any field `K` (without
    algebraic closure or characteristic restrictions).
  - `PaperLib.StructurableAlgebra.IsMulStarEquiv.isStarIdeal_map`,
    `PaperLib.StructurableAlgebra.IsMulStarEquiv.derivedSeries_map`,
    `PaperLib.StructurableAlgebra.IsMulStarEquiv.isSemisimple_iff`,
    `PaperLib.StructurableAlgebra.isSemisimple_pi_of_isSimple`: standard Lean axioms invariance
    and product converse showing every nonempty direct product of simple unital star-algebras is
    semisimple, together with the 2-dimensional non-semisimple sharpness witness
    `PaperLib.StructurableAlgebra.not_exists_directProduct_isSimple_hermitianZero`.
  - `PaperLib.StructurableAlgebra.isSemisimple_nat_pi_field`,
    `PaperLib.StructurableAlgebra.not_finiteDimensional_nat_pi`,
    `PaperLib.StructurableAlgebra.not_exists_finite_directProduct_nat_pi`: sharpness (under
    standard Lean axioms) of `[FiniteDimensional K A]` over any field `K` (in particular
    algebraically closed fields of characteristic `0`), showing `ℕ → K` is a unital structurable
    semisimple `K`-algebra that cannot decompose into finitely many finite-dimensional factors.

## References

- B. N. Allison, *A class of nonassociative algebras with involution containing the class of
  Jordan algebras*, *Math. Ann.* **237** (1978), no. 2, 133--156, DOI `10.1007/BF01351677`.
- O. N. Smirnov, *Simple and semisimple structurable algebras*, *Algebra and Logic* **29** (1990),
  no. 5, 377--394 (transl. of *Algebra i Logika* **29** (1990), no. 5, 571--596),
  Theorems 2.9 and 3.7 and Corollary 2.10, DOI `10.1007/BF02215286`.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics **22**,
  Academic Press, New York, 1966, ISBN `978-0-12-622150-3`.
-/

public section

universe u

namespace PaperLib.StructurableAlgebra

open _root_.StructurableAlgebra

/-! ### 0. Invariance of `IsSmirnovSimple` and unified Smirnov structure megatheorem -/

private lemma isSmirnovSimple_of_isMulStarEquiv {K A B : Type u} [Field K]
    [NonAssocRing A] [StarRing A] [Module K A]
    [NonAssocRing B] [StarRing B] [Module K B]
    {e : A ≃ₗ[K] B} (he : IsMulStarEquiv e) (hB : IsSmirnovSimple K B) :
    IsSmirnovSimple K A := by
  have hnt : Nontrivial A :=
    ⟨⟨e.symm (Classical.choose hB.1.exists_pair_ne),
      e.symm (Classical.choose (Classical.choose_spec hB.1.exists_pair_ne)),
      fun h ↦ (Classical.choose_spec (Classical.choose_spec hB.1.exists_pair_ne))
        (e.symm.injective h)⟩⟩
  refine ⟨hnt, ?_⟩
  rcases hB.2 with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨C, _, _, _, _, _, _, f, hC, hf⟩ := h1
    exact Or.inl ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, e.trans f, hC, he.trans hf⟩
  · obtain ⟨J, _, _, _, _, _, _, _, f, hJ, hf⟩ := h2
    exact Or.inr <| Or.inl ⟨J, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, e.trans f, hJ, he.trans hf⟩
  · obtain ⟨E, W, _, _, _, _, _, _, _, _, _, _, _, h, f, hE, hZ, hnd, hH, hf⟩ := h3
    exact Or.inr <| Or.inr <| Or.inl ⟨E, W, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, h, e.trans f, hE, hZ, hnd, hH, he.trans hf⟩
  · obtain ⟨G₁, G₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f, hsimpleB, hfmul, hfstar⟩ := h4
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨G₁, G₂, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      e.trans f, he.isSimple_iff.mpr hsimpleB, fun x y ↦ ?_, fun g₁ g₂ ↦ ?_⟩
    · simp only [LinearEquiv.trans_apply, he.1, hfmul]
    · simp only [LinearEquiv.symm_trans_apply, hfstar, he.symm.2]
  · obtain ⟨_, J, J', _, _, _, _, t, f, ht, hf⟩ := h5
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨inferInstance, J, J', inferInstance,
      inferInstance, inferInstance, inferInstance, t, e.trans f, ht, he.trans hf⟩
  · obtain ⟨_, f, hf⟩ := h6
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨inferInstance, e.trans f, he.trans hf⟩

/-- Invariance of Smirnov's six simple classes `IsSmirnovSimple K` under any multiplicative
`K`-linear star-equivalence (under standard Lean axioms). -/
theorem IsMulStarEquiv.isSmirnovSimple_iff {K A B : Type u} [Field K]
    [NonAssocRing A] [StarRing A] [Module K A]
    [NonAssocRing B] [StarRing B] [Module K B]
    {e : A ≃ₗ[K] B} (he : IsMulStarEquiv e) :
    IsSmirnovSimple K A ↔ IsSmirnovSimple K B :=
  ⟨isSmirnovSimple_of_isMulStarEquiv he.symm, isSmirnovSimple_of_isMulStarEquiv he⟩

/-- **Smirnov's Structure and Classification Theorem for Semisimple Structurable Algebras**: over
an algebraically closed field `K` with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `(5 : K) ≠ 0`, every
finite-dimensional semisimple structurable `K`-algebra is isomorphic via a multiplicative
`K`-linear star-equivalence to a nonempty finite direct product `∀ i : Fin n, B i` of
finite-dimensional simple structurable `K`-algebras, each belonging to Smirnov's six canonical
simple families `S1`--`S6` (`IsSmirnovSimple K (B i)`).

References:
- O. N. Smirnov, *Simple and semisimple structurable algebras*, *Algebra and Logic* **29** (1990),
  no. 5, 377--394 (transl. of *Algebra i Logika* **29** (1990), no. 5, 571--596),
  Theorems 2.9 and 3.7 and Corollary 2.10, DOI `10.1007/BF02215286`.
- B. N. Allison, *A class of nonassociative algebras with involution containing the class of
  Jordan algebras*, *Math. Ann.* **237** (1978), no. 2, 133--156, DOI `10.1007/BF01351677`. -/
megatheorem smirnov_semisimple_classification
    {K A : Type u} [Field K] [IsAlgClosed K]
    [NonAssocRing A] [StarRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [IsStructurable K A] [FiniteDimensional K A]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
      (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i))
      (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, IsStructurable K (B i))
      (_ : ∀ i, FiniteDimensional K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)),
      0 < n ∧ (∀ i, IsSimple K (B i)) ∧ (∀ i, IsSmirnovSimple K (B i)) ∧ IsMulStarEquiv e

/-! ### 1. Characteristic conversion helpers (standard Lean axioms only) -/

section CharHelpers

/-- Over a field `K` of characteristic `p ≠ 2`, `(2 : K) ≠ 0`. -/
theorem two_ne_zero_of_charP {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
  · exact absurd (zero_dvd_iff.mp hdvd) (by decide)

/-- Over a field `K` of characteristic `p ≠ 3`, `(3 : K) ≠ 0`. -/
theorem three_ne_zero_of_charP {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp3 : p ≠ 3) :
    (3 : K) ≠ 0 := by
  intro h3
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by exact_mod_cast h3)
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hp.ne_one)
  · exact absurd (zero_dvd_iff.mp hdvd) (by decide)

/-- Over a field `K` of characteristic `p ≠ 5`, `(5 : K) ≠ 0`. -/
theorem five_ne_zero_of_charP {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp5 : p ≠ 5) :
    (5 : K) ≠ 0 := by
  intro h5
  have hdvd : p ∣ 5 := (CharP.cast_eq_zero_iff K p 5).mp (by exact_mod_cast h5)
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · exact hp5 (((Nat.dvd_prime Nat.prime_five).mp hdvd).resolve_left hp.ne_one)
  · exact absurd (zero_dvd_iff.mp hdvd) (by decide)

end CharHelpers

/-! ### 2. Allison–Smirnov simple classification and Smirnov semisimple decomposition -/

private lemma eq_one_of_isSimple_isMulStarEquiv_pi {K A : Type u} [Field K]
    [NonAssocRing A] [StarRing A] [Module K A]
    {n : ℕ} {B : Fin n → Type u} [∀ i, NonAssocRing (B i)] [∀ i, StarRing (B i)]
    [∀ i, Module K (B i)] {e : A ≃ₗ[K] (∀ i : Fin n, B i)}
    (hsimple : IsSimple K A) (hn : 0 < n) (hB : ∀ i, IsSimple K (B i)) (he : IsMulStarEquiv e) :
    n = 1 := by
  classical
  by_contra hne
  have h2 : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨1, h2⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let J : Submodule K (∀ i : Fin n, B i) :=
    { carrier := {f : ∀ i : Fin n, B i | f i₀ = 0}
      zero_mem' := rfl
      add_mem' := fun {f g} hf hg ↦ by change f i₀ + g i₀ = 0; rw [hf, hg, add_zero]
      smul_mem' := fun c {f} hf ↦ by change c • f i₀ = 0; rw [hf, smul_zero] }
  let I : Submodule K A := J.map e.symm.toLinearMap
  have hI_star : IsStarIdeal K I := by
    refine ⟨fun a _ hx ↦ ?_, fun _ hx a ↦ ?_, fun _ hx ↦ ?_⟩
    · rcases hx with ⟨f, hf, rfl⟩
      refine ⟨e a * f, ?_, ?_⟩
      · change (e a) i₀ * f i₀ = 0; rw [hf, mul_zero]
      · simp only [LinearEquiv.coe_coe, he.symm.1, LinearEquiv.symm_apply_apply]
    · rcases hx with ⟨f, hf, rfl⟩
      refine ⟨f * e a, ?_, ?_⟩
      · change f i₀ * (e a) i₀ = 0; rw [hf, zero_mul]
      · simp only [LinearEquiv.coe_coe, he.symm.1, LinearEquiv.symm_apply_apply]
    · rcases hx with ⟨f, hf, rfl⟩
      refine ⟨star f, ?_, ?_⟩
      · change star (f i₀) = 0; rw [hf, star_zero]
      · simp only [LinearEquiv.coe_coe, he.symm.2]
  rcases hsimple.2 I hI_star with hbot | htop
  · let _ : Nontrivial (B i₁) := (hB i₁).nontrivial
    let g₁ : ∀ i : Fin n, B i := Pi.single i₁ (1 : B i₁)
    have hg₁J : g₁ ∈ J := Pi.single_eq_of_ne hi₀₁ (1 : B i₁)
    have hg₁0 : e.symm g₁ = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨g₁, hg₁J, rfl⟩)
    have hval : g₁ = 0 := e.symm.map_eq_zero_iff.mp hg₁0
    exact (one_ne_zero : (1 : B i₁) ≠ 0) (by simpa [g₁] using congrFun hval i₁)
  · let _ : Nontrivial (B i₀) := (hB i₀).nontrivial
    let g₀ : ∀ i : Fin n, B i := Pi.single i₀ (1 : B i₀)
    have hmem : e.symm g₀ ∈ I := htop ▸ Submodule.mem_top
    rcases hmem with ⟨f, hf, hfeq⟩
    have hf_eq : f = g₀ := e.symm.injective hfeq
    have h10 : (1 : B i₀) = 0 := by
      have h0 : g₀ i₀ = 0 := hf_eq ▸ hf
      simp [g₀] at h0
    exact (one_ne_zero : (1 : B i₀) ≠ 0) h10

/-- **Allison–Smirnov Classification of Simple Structurable Algebras**: over an algebraically closed
field `K` with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `(5 : K) ≠ 0`, every finite-dimensional simple
structurable `K`-algebra belongs to Smirnov's six-family simple classification
(`IsSmirnovSimple K A`).

References:
- B. N. Allison, *A class of nonassociative algebras with involution containing the class of
  Jordan algebras*, *Math. Ann.* **237** (1978), no. 2, 133--156, DOI `10.1007/BF01351677`.
- O. N. Smirnov, *Simple and semisimple structurable algebras*, *Algebra and Logic* **29** (1990),
  no. 5, 377--394, Theorem 3.7, DOI `10.1007/BF02215286`. -/
@[megatheorem_corollary]
theorem smirnov_simple_classification
    {K A : Type u} [Field K] [IsAlgClosed K]
    [NonAssocRing A] [StarRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [IsStructurable K A] [FiniteDimensional K A]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hsimple : IsSimple K A) :
    IsSmirnovSimple K A := by
  obtain ⟨n, B, _, _, _, _, _, _, _, e, hn, hB, hsmir, he⟩ :=
    smirnov_semisimple_classification h2 h3 h5 hsimple.isSemisimple
  have hn1 : n = 1 := eq_one_of_isSimple_isMulStarEquiv_pi hsimple hn hB he
  subst hn1
  let eval0 : (∀ i : Fin 1, B i) ≃ₗ[K] B 0 :=
    { toFun := fun f ↦ f 0
      invFun := fun b i ↦ (Fin.eq_zero i).symm ▸ b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let e' : A ≃ₗ[K] B 0 := e.trans eval0
  have he' : IsMulStarEquiv e' :=
    ⟨fun x y ↦ congrFun (he.1 x y) 0, fun x ↦ congrFun (he.2 x) 0⟩
  exact (IsMulStarEquiv.isSmirnovSimple_iff he').mpr (hsmir 0)

/-- **Smirnov's Semisimple Direct-Product Decomposition**: over an algebraically closed field `K`
with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `(5 : K) ≠ 0`, every finite-dimensional semisimple
structurable `K`-algebra is isomorphic via a multiplicative `K`-linear star-equivalence to a
nonempty finite direct product `∀ i : Fin n, B i` of finite-dimensional simple structurable
`K`-algebras.

Reference:
- O. N. Smirnov, *Simple and semisimple structurable algebras*, *Algebra and Logic* **29** (1990),
  no. 5, 377--394, Theorem 2.9 and Corollary 2.10, DOI `10.1007/BF02215286`. -/
@[megatheorem_corollary]
theorem smirnov_semisimple_decomposition
    {K A : Type u} [Field K] [IsAlgClosed K]
    [NonAssocRing A] [StarRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [IsStructurable K A] [FiniteDimensional K A]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
      (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i))
      (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, IsStructurable K (B i))
      (_ : ∀ i, FiniteDimensional K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)),
      0 < n ∧ (∀ i, IsSimple K (B i)) ∧ IsMulStarEquiv e := by
  obtain ⟨n, B, _, _, _, _, _, _, _, e, hn, hB, _, he⟩ :=
    smirnov_semisimple_classification h2 h3 h5 hss
  exact ⟨n, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, e, hn, hB, he⟩

/-! ### 3. Ergonomic `@[megatheorem_corollary]` interfaces -/

section MegatheoremCorollaries

variable {K A : Type u} [Field K] [IsAlgClosed K]
  [NonAssocRing A] [StarRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]
  [IsStructurable K A] [FiniteDimensional K A]

/-- Dot-notation wrapper for `smirnov_simple_classification`: over an algebraically closed field
`K` with `2, 3, 5 ≠ 0`, every finite-dimensional simple structurable `K`-algebra satisfies
`IsSmirnovSimple K A`. -/
@[megatheorem_corollary]
theorem IsSimple.isSmirnovSimple (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hsimple : IsSimple K A) : IsSmirnovSimple K A :=
  smirnov_simple_classification h2 h3 h5 hsimple

/-- `CharP` wrapper for `smirnov_simple_classification`: over an algebraically closed field `K` of
characteristic `p ≠ 2, 3, 5`, every finite-dimensional simple structurable `K`-algebra satisfies
`IsSmirnovSimple K A`. -/
@[megatheorem_corollary]
theorem IsSimple.isSmirnovSimple_of_charP (p : ℕ) [CharP K p]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hsimple : IsSimple K A) :
    IsSmirnovSimple K A :=
  smirnov_simple_classification (two_ne_zero_of_charP p hp2) (three_ne_zero_of_charP p hp3)
    (five_ne_zero_of_charP p hp5) hsimple

/-- Dot-notation wrapper for `smirnov_semisimple_decomposition`. -/
@[megatheorem_corollary]
theorem IsSemisimple.exists_directProduct_isSimple
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
      (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i))
      (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, IsStructurable K (B i))
      (_ : ∀ i, FiniteDimensional K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)),
      0 < n ∧ (∀ i, IsSimple K (B i)) ∧ IsMulStarEquiv e :=
  smirnov_semisimple_decomposition h2 h3 h5 hss

/-- `CharP` wrapper for `smirnov_semisimple_decomposition`. -/
@[megatheorem_corollary]
theorem IsSemisimple.exists_directProduct_isSimple_of_charP (p : ℕ) [CharP K p]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hss : IsSemisimple K A) :
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
      (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i))
      (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, IsStructurable K (B i))
      (_ : ∀ i, FiniteDimensional K (B i))
      (e : A ≃ₗ[K] (∀ i : Fin n, B i)),
      0 < n ∧ (∀ i, IsSimple K (B i)) ∧ IsMulStarEquiv e :=
  smirnov_semisimple_decomposition (two_ne_zero_of_charP p hp2) (three_ne_zero_of_charP p hp3)
    (five_ne_zero_of_charP p hp5) hss

/-- Combined Smirnov decomposition and classification: over an algebraically closed field `K` with
`2, 3, 5 ≠ 0`, every finite-dimensional semisimple structurable `K`-algebra satisfies
`IsSmirnovSemisimple K A`. -/
@[megatheorem_corollary]
theorem IsSemisimple.isSmirnovSemisimple
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hss : IsSemisimple K A) :
    IsSmirnovSemisimple K A := by
  obtain ⟨n, B, _, _, _, _, _, _, _, e, _, _, hsmir, he⟩ :=
    smirnov_semisimple_classification h2 h3 h5 hss
  exact ⟨hss.1, n, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i ↦ inferInstance, e, hsmir, he⟩

/-- `CharP` combined Smirnov decomposition and classification: over an algebraically closed field
`K` of characteristic `p ≠ 2, 3, 5`, every finite-dimensional semisimple structurable `K`-algebra
satisfies `IsSmirnovSemisimple K A`. -/
@[megatheorem_corollary]
theorem IsSemisimple.isSmirnovSemisimple_of_charP (p : ℕ) [CharP K p]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hss : IsSemisimple K A) :
    IsSmirnovSemisimple K A :=
  hss.isSmirnovSemisimple (two_ne_zero_of_charP p hp2) (three_ne_zero_of_charP p hp3)
    (five_ne_zero_of_charP p hp5)

end MegatheoremCorollaries

/-! ### 4. Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms) -/

section StandardLeanAxiomsBaseAndSharpness

/-- **1-dimensional base case (under standard Lean axioms)**: over *any* field `K` (without
algebraic closure or characteristic restrictions), every `1`-dimensional unital `K`-algebra `A`
with `K`-linear involution is isomorphic via a multiplicative `K`-linear star-equivalence to `K`
(equipped with `TrivialStar K`), and therefore satisfies both `IsSimple K A` and
`IsSmirnovSimple K A` (via `IsSmirnovAssociative K A`). -/
theorem isSimple_and_isSmirnovSimple_of_finrank_eq_one
    (K A : Type u) [Field K] [NonAssocRing A] [StarRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] [IsLinearStar K A]
    (hdim : Module.finrank K A = 1) :
    IsSimple K A ∧ IsSmirnovSimple K A := by
  have hnt : Nontrivial A := Module.nontrivial_of_finrank_eq_succ hdim
  have : FiniteDimensional K A :=
    Module.finite_of_finrank_pos (hdim ▸ Nat.one_pos)
  have h1 : (1 : A) ≠ 0 := one_ne_zero
  have hspan : Submodule.span K ({(1 : A)} : Set A) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton h1).trans hdim.symm)
  have heq_smul : ∀ x : A, ∃ α : K, x = α • (1 : A) := fun x ↦ by
    have hx : x ∈ Submodule.span K ({(1 : A)} : Set A) := hspan ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    exact ⟨α, rfl⟩
  let toScalar : A →ₗ[K] K :=
    { toFun := fun x ↦ Classical.choose (heq_smul x)
      map_add' := fun x y ↦ by
        have hx := Classical.choose_spec (heq_smul x)
        have hy := Classical.choose_spec (heq_smul y)
        have hxy := Classical.choose_spec (heq_smul (x + y))
        have heq : Classical.choose (heq_smul (x + y)) • (1 : A) =
            (Classical.choose (heq_smul x) + Classical.choose (heq_smul y)) • (1 : A) := by
          rw [add_smul, ← hx, ← hy, ← hxy]
        exact smul_left_injective K h1 heq
      map_smul' := fun r x ↦ by
        have hx := Classical.choose_spec (heq_smul x)
        have hrx := Classical.choose_spec (heq_smul (r • x))
        have heq : Classical.choose (heq_smul (r • x)) • (1 : A) =
            (r * Classical.choose (heq_smul x)) • (1 : A) := by
          rw [← smul_smul, ← hx, ← hrx]
        simpa only [RingHom.id_apply, smul_eq_mul] using smul_left_injective K h1 heq }
  let e : A ≃ₗ[K] K :=
    { __ := toScalar
      invFun := fun α ↦ α • (1 : A)
      left_inv := fun x ↦ (Classical.choose_spec (heq_smul x)).symm
      right_inv := fun α ↦
        smul_left_injective K h1 (Classical.choose_spec (heq_smul (α • (1 : A)))).symm }
  let _ : StarRing K :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm, star_add := fun _ _ ↦ rfl }
  let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
  have he : IsMulStarEquiv e := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · apply e.symm.injective
      change e.symm (e (x * y)) = e.symm (e x * e y)
      rw [LinearEquiv.symm_apply_apply]
      have hx : x = e x • (1 : A) := (e.symm_apply_apply x).symm
      have hy : y = e y • (1 : A) := (e.symm_apply_apply y).symm
      change x * y = (e x * e y) • (1 : A)
      conv_lhs => rw [hx, hy]
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    · apply e.symm.injective
      have hsymm : e.symm (star (e x)) = e x • (1 : A) := rfl
      rw [LinearEquiv.symm_apply_apply, hsymm]
      have hx : x = e x • (1 : A) := (e.symm_apply_apply x).symm
      conv_lhs => rw [hx]
      rw [IsLinearStar.star_smul, star_one]
  have hsimple : IsSimple K A := by
    refine ⟨hasNonZeroMul_of_nontrivial A, fun I _ ↦ ?_⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
      obtain ⟨α, rfl⟩ := heq_smul x
      have hα : α ≠ 0 := fun h0 ↦ hx0 (by rw [h0, zero_smul])
      have h1I : (1 : A) ∈ I := by simpa [inv_smul_smul₀ hα] using I.smul_mem α⁻¹ hxI
      rw [eq_top_iff]
      intro y _
      obtain ⟨β, rfl⟩ := heq_smul y
      exact I.smul_mem β h1I
  exact ⟨hsimple, hnt, Or.inl ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, e, isSimple_field K, he⟩⟩

/-- Transport of `IsStarIdeal` along a multiplicative `R`-linear star-equivalence. -/
theorem IsMulStarEquiv.isStarIdeal_map {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) {I : Submodule R A} (hI : IsStarIdeal R I) :
    IsStarIdeal R (I.map e.toLinearMap) := by
  refine ⟨fun b _ hx ↦ ?_, fun _ hx a ↦ ?_, fun _ hx ↦ ?_⟩
  · rcases hx with ⟨x, hx, rfl⟩
    exact ⟨e.symm b * x, hI.1 (e.symm b) x hx, by simp [he.1]⟩
  · rcases hx with ⟨x, hx, rfl⟩
    exact ⟨x * e.symm a, hI.2.1 x hx (e.symm a), by simp [he.1]⟩
  · rcases hx with ⟨x, hx, rfl⟩
    exact ⟨star x, hI.2.2 x hx, by simp [he.2]⟩

/-- Transport of `derivedSeries` along a multiplicative `R`-linear equivalence. -/
theorem IsMulStarEquiv.derivedSeries_map {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) (I : Submodule R A) (n : ℕ) :
    derivedSeries R (I.map e.toLinearMap) n = (derivedSeries R I n).map e.toLinearMap := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [derivedSeries_succ, derivedSeries_succ, ih, prodSubmodule_def, prodSubmodule_def,
      Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, by simp only [LinearEquiv.coe_coe, he.1]⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, by simp only [LinearEquiv.coe_coe, he.1]⟩

private lemma isSemisimple_of_isMulStarEquiv {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) (hB : IsSemisimple R B) : IsSemisimple R A := by
  refine ⟨⟨⟨e.symm (Classical.choose hB.1.exists_pair_ne),
      e.symm (Classical.choose (Classical.choose_spec hB.1.exists_pair_ne)),
      fun h ↦ (Classical.choose_spec (Classical.choose_spec hB.1.exists_pair_ne))
        (e.symm.injective h)⟩⟩,
    fun I ⟨hI, n, hn⟩ ↦ ?_⟩
  have hsolv : IsSolvableStarIdeal R (I.map e.toLinearMap) :=
    ⟨he.isStarIdeal_map hI, n, by rw [he.derivedSeries_map, hn, Submodule.map_bot]⟩
  have hmap0 := hB.2 _ hsolv
  rw [eq_bot_iff]
  intro x hx
  have hfx : e x ∈ (⊥ : Submodule R B) := hmap0 ▸ ⟨x, hx, rfl⟩
  exact e.map_eq_zero_iff.mp ((Submodule.mem_bot R).mp hfx)

/-- Invariance of `IsSemisimple` under any multiplicative `R`-linear star-equivalence. -/
theorem IsMulStarEquiv.isSemisimple_iff {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [StarRing A] [Module R A]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B]
    {e : A ≃ₗ[R] B} (he : IsMulStarEquiv e) :
    IsSemisimple R A ↔ IsSemisimple R B :=
  ⟨isSemisimple_of_isMulStarEquiv he.symm, isSemisimple_of_isMulStarEquiv he⟩

/-- Coordinatewise `StarRing` structure on a dependent product `∀ i, B i` of nonassociative star
rings. -/
@[expose, instance_reducible] def piStarRingOfNonAssoc {ι : Type*} {B : ι → Type*}
    [∀ i, NonUnitalNonAssocRing (B i)] [∀ i, StarRing (B i)] : StarRing (∀ i, B i) where
  star f i := star (f i)
  star_involutive f := funext fun i ↦ star_involutive (f i)
  star_mul f g := funext fun i ↦ star_mul (f i) (g i)
  star_add f g := funext fun i ↦ star_add (f i) (g i)

/-- **Converse to Smirnov's semisimple decomposition (under standard Lean axioms)**: over *any*
commutative ring `R`, any nonempty direct product `∀ i : ι, B i` of unital `R`-algebras with
`StarRing` involutions satisfying `IsSimple R (B i)` is semisimple
(`IsSemisimple R (∀ i, B i)`). -/
theorem isSemisimple_pi_of_isSimple {R ι : Type*} [CommRing R] [Nonempty ι]
    {B : ι → Type*} [∀ i, NonAssocRing (B i)] [∀ i, StarRing (B i)] [∀ i, Module R (B i)]
    (hB : ∀ i, IsSimple R (B i)) :
    let _ : StarRing (∀ i, B i) := piStarRingOfNonAssoc
    IsSemisimple R (∀ i : ι, B i) := by
  classical
  let _ : StarRing (∀ i, B i) := piStarRingOfNonAssoc
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let _ : Nontrivial (B i₀) := (hB i₀).nontrivial
  have hnt : Nontrivial (∀ i : ι, B i) :=
    ⟨⟨Pi.single i₀ (1 : B i₀), 0, fun h ↦
      (one_ne_zero : (1 : B i₀) ≠ 0) (by simpa using congrFun h i₀)⟩⟩
  refine ⟨hnt, fun I ⟨hI, n, hn⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hne
  have hex : ∃ i : ι, f i ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (funext hall)
  obtain ⟨i, hfi⟩ := hex
  let Ji : Submodule R (B i) :=
    { carrier := {x : B i | Pi.single i x ∈ I}
      zero_mem' := by simp [I.zero_mem]
      add_mem' := fun {x y} hx hy ↦ by simpa [Pi.single_add] using I.add_mem hx hy
      smul_mem' := fun r {x} hx ↦ by simpa [Pi.single_smul] using I.smul_mem r hx }
  have hsingle_mul_left : ∀ (a x : B i),
      (Pi.single i a : ∀ j, B j) * Pi.single i x = Pi.single i (a * x) := fun a x ↦ by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hJi_star : IsStarIdeal R Ji := by
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_, fun x hx ↦ ?_⟩
    · change Pi.single i (a * x) ∈ I
      rw [← hsingle_mul_left]; exact hI.1 (Pi.single i a) _ hx
    · change Pi.single i (x * a) ∈ I
      rw [← hsingle_mul_left]; exact hI.2.1 _ hx (Pi.single i a)
    · change Pi.single i (star x) ∈ I
      have hst : @star (∀ j, B j) piStarRingOfNonAssoc.toStar (Pi.single i x) =
          Pi.single i (star x) := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [← hst]; exact hI.2.2 _ hx
  have hfi_mem : f i ∈ Ji := by
    change Pi.single i (f i) ∈ I
    have hmul : (Pi.single i (1 : B i) : ∀ j, B j) * f = Pi.single i (f i) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [← hmul]; exact hI.1 (Pi.single i (1 : B i)) f hfI
  have hJi_ne : Ji ≠ ⊥ := fun hbot ↦ hfi ((Submodule.mem_bot R).mp (hbot ▸ hfi_mem))
  have hJi_top : Ji = ⊤ := (hB i).2 Ji hJi_star |>.resolve_left hJi_ne
  have he_mem : (Pi.single i (1 : B i) : ∀ j, B j) ∈ I :=
    show (1 : B i) ∈ Ji from hJi_top ▸ Submodule.mem_top
  have hidem : ∀ k : ℕ, (Pi.single i (1 : B i) : ∀ j, B j) ∈ derivedSeries R I k := by
    intro k; induction k with
    | zero => exact he_mem
    | succ k ih =>
      rw [derivedSeries_succ]
      have hsq : (Pi.single i (1 : B i) : ∀ j, B j) * Pi.single i (1 : B i) =
          Pi.single i (1 : B i) := by
        rw [hsingle_mul_left, mul_one]
      rw [← hsq]; exact mul_mem_prodSubmodule ih ih
  have hzero : (Pi.single i (1 : B i) : ∀ j, B j) = 0 :=
    (Submodule.mem_bot R).mp (hn ▸ hidem n)
  let _ : Nontrivial (B i) := (hB i).nontrivial
  exact (one_ne_zero : (1 : B i) ≠ 0) (by simpa using congrFun hzero i)

/-- **Sharpness (under standard Lean axioms) of `IsSemisimple` in
`smirnov_semisimple_decomposition`**: over *any* field `K` (including algebraically closed fields of
characteristic `0`), the `2`-dimensional degenerate Hermitian structurable algebra
`HermitianAlgebra (0 : AssocHermitianForm K K)` is finite-dimensional and structurable over `K`,
yet fails `IsSemisimple K` and cannot decompose via `IsMulStarEquiv` into a nonempty finite direct
product of simple unital star-algebras. -/
theorem not_exists_directProduct_isSimple_hermitianZero (K : Type u) [Field K] :
    let _ : StarRing K :=
      { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
        star_add := fun _ _ ↦ rfl }
    let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
    IsStructurable K (HermitianAlgebra (0 : AssocHermitianForm K K)) ∧
      ¬ IsSemisimple K (HermitianAlgebra (0 : AssocHermitianForm K K)) ∧
      ¬ ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
          (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
          (_ : ∀ i, SMulCommClass K (B i) (B i))
          (_ : ∀ i, IsScalarTower K (B i) (B i))
          (_ : ∀ i, IsLinearStar K (B i))
          (e : HermitianAlgebra (0 : AssocHermitianForm K K) ≃ₗ[K] (∀ i : Fin n, B i)),
          0 < n ∧ (∀ i, IsSimple K (B i)) ∧ IsMulStarEquiv e := by
  let _ : StarRing K :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
      star_add := fun _ _ ↦ rfl }
  let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
  let h0 : AssocHermitianForm K K := 0
  have hnot_ss : ¬ IsSemisimple K (HermitianAlgebra h0) := by
    intro hss
    let I : Submodule K (HermitianAlgebra h0) := LinearMap.range (HermitianAlgebra.inr K h0)
    have hI : IsStarIdeal K I :=
      ⟨fun a _ ⟨w, hw⟩ ↦ ⟨star a.fst • w, by subst hw; ext <;> simp [h0]⟩,
       fun _ ⟨w, hw⟩ a ↦ ⟨a.fst • w, by subst hw; ext <;> simp [h0]⟩,
       fun _ ⟨w, hw⟩ ↦ ⟨w, by subst hw; ext <;> simp⟩⟩
    have hsolv : IsSolvableStarIdeal K I := by
      refine ⟨hI, 1, eq_bot_iff.mpr ?_⟩
      rw [derivedSeries_succ, derivedSeries_zero, prodSubmodule_def, Submodule.span_le]
      rintro z ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, rfl⟩
      have hmul0 : HermitianAlgebra.inr K h0 w₁ * HermitianAlgebra.inr K h0 w₂ = 0 := by
        ext <;> simp [h0]
      simp [hmul0]
    have h1 : HermitianAlgebra.inr K h0 1 ∈ (⊥ : Submodule K (HermitianAlgebra h0)) :=
      hss.2 I hsolv ▸ ⟨1, rfl⟩
    exact one_ne_zero (congrArg HermitianAlgebra.snd ((Submodule.mem_bot K).mp h1))
  refine ⟨inferInstance, hnot_ss, ?_⟩
  rintro ⟨n, B, _, _, _, _, _, _, e, hn, hsimple, he⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : StarRing (∀ i, B i) := piStarRingOfNonAssoc
  have he' : @IsMulStarEquiv K (HermitianAlgebra h0) (∀ i, B i) _ _ _ _ _
      piStarRingOfNonAssoc.toStar _ e := ⟨he.1, he.2⟩
  exact hnot_ss ((IsMulStarEquiv.isSemisimple_iff he').mpr (isSemisimple_pi_of_isSimple hsimple))

/-- Over any field `K` with `StarRing K`, the countable product `ℕ → K` is a semisimple unital
associative star-algebra (`IsSemisimple K (ℕ → K)`). -/
theorem isSemisimple_nat_pi_field (K : Type*) [Field K] [StarRing K] :
    IsSemisimple K (ℕ → K) := by
  refine ⟨Function.nontrivial, fun I ⟨hI, n, hn⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hne
  have hex : ∃ k : ℕ, f k ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (funext hall)
  obtain ⟨k, hfk⟩ := hex
  have hek : (Pi.single k (1 : K) : ℕ → K) ∈ I := by
    have hmul : (Pi.single k (f k)⁻¹ : ℕ → K) * f = Pi.single k (1 : K) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [inv_mul_cancel₀ hfk]
      · simp [hj]
    rw [← hmul]; exact hI.1 (Pi.single k (f k)⁻¹) f hfI
  have hidem : ∀ m : ℕ, (Pi.single k (1 : K) : ℕ → K) ∈ derivedSeries K I m := by
    intro m; induction m with
    | zero => exact hek
    | succ m ih =>
      rw [derivedSeries_succ]
      have hsq : (Pi.single k (1 : K) : ℕ → K) * Pi.single k (1 : K) = Pi.single k (1 : K) := by
        funext j; by_cases hj : j = k <;> simp [hj]
      rw [← hsq]; exact mul_mem_prodSubmodule ih ih
  have hzero : (Pi.single k (1 : K) : ℕ → K) = 0 := (Submodule.mem_bot K).mp (hn ▸ hidem n)
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hzero k)

/-- Over any field `K`, the countable product `ℕ → K` is not finite-dimensional. -/
theorem not_finiteDimensional_nat_pi (K : Type*) [Field K] :
    ¬ FiniteDimensional K (ℕ → K) := by
  intro hfd
  have hli : LinearIndependent K (fun k : ℕ ↦ (Pi.single k (1 : K) : ℕ → K)) :=
    Pi.linearIndependent_single_one ℕ K
  exact @Finite.false ℕ inferInstance hli.finite

/-- **Sharpness (under standard Lean axioms) of `[FiniteDimensional K A]` in
`smirnov_semisimple_decomposition`**: over *any* field `K` (in particular any algebraically closed
field of characteristic `0`), `ℕ → K` (with `TrivialStar`) is a unital structurable semisimple
`K`-algebra that fails `FiniteDimensional K (ℕ → K)` and admits no `K`-linear equivalence to a
finite direct product `∀ i : Fin n, B i` of finite-dimensional `K`-spaces. -/
theorem not_exists_finite_directProduct_nat_pi (K : Type u) [Field K] :
    let _ : StarRing K :=
      { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
        star_add := fun _ _ ↦ rfl }
    let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
    IsStructurable K (ℕ → K) ∧
      IsSemisimple K (ℕ → K) ∧
      ¬ FiniteDimensional K (ℕ → K) ∧
      ¬ ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, AddCommGroup (B i))
          (_ : ∀ i, Module K (B i)) (_ : ∀ i, FiniteDimensional K (B i)),
          Nonempty ((ℕ → K) ≃ₗ[K] (∀ i : Fin n, B i)) := by
  let _ : StarRing K :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
      star_add := fun _ _ ↦ rfl }
  let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
  refine ⟨inferInstance, isSemisimple_nat_pi_field K, not_finiteDimensional_nat_pi K, ?_⟩
  rintro ⟨n, B, _, _, _, ⟨e⟩⟩
  exact not_finiteDimensional_nat_pi K (Module.Finite.equiv e.symm)

/-- Unconditional two-factor semisimple base case (`K × K` with trivial involution, `n = 2`) for
`PaperLib.StructurableAlgebra.smirnov_semisimple_classification` under standard Lean axioms. -/
private theorem smirnov_semisimple_classification_prod_base_case (K : Type u) [Field K] :
    let _ : StarRing K :=
      { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
        star_add := fun _ _ ↦ rfl }
    let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, NonAssocRing (B i))
      (_ : ∀ i, StarRing (B i)) (_ : ∀ i, Module K (B i))
      (_ : ∀ i, SMulCommClass K (B i) (B i))
      (_ : ∀ i, IsScalarTower K (B i) (B i))
      (_ : ∀ i, IsStructurable K (B i))
      (_ : ∀ i, FiniteDimensional K (B i))
      (e : (K × K) ≃ₗ[K] (∀ i : Fin n, B i)),
      0 < n ∧ (∀ i, IsSimple K (B i)) ∧ (∀ i, IsSmirnovSimple K (B i)) ∧ IsMulStarEquiv e := by
  let _ : StarRing K :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := mul_comm,
      star_add := fun _ _ ↦ rfl }
  let _ : TrivialStar K := ⟨fun _ ↦ rfl⟩
  let e : (K × K) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun p i ↦ Fin.cases p.1 (fun _ ↦ p.2) i
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl }
  exact ⟨2, fun _ ↦ K, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    e, by decide, fun _ ↦ isSimple_field K,
    fun _ ↦ ⟨inferInstance, Or.inl (isSmirnovAssociative_of_ring K K (isSimple_field K))⟩,
    ⟨fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl,
     fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩⟩

/-- Unconditional degenerate-carrier check: `PUnit` cannot satisfy `IsSemisimple K`. -/
private theorem not_isSemisimple_punit (K : Type u) [Field K] :
    let _ : NonAssocRing (PUnit : Type u) :=
      { zero := PUnit.unit, one := PUnit.unit, add := fun _ _ ↦ PUnit.unit,
        mul := fun _ _ ↦ PUnit.unit, neg := fun _ ↦ PUnit.unit, sub := fun _ _ ↦ PUnit.unit,
        nsmul := fun _ _ ↦ PUnit.unit, zsmul := fun _ _ ↦ PUnit.unit,
        add_assoc := fun _ _ _ ↦ rfl, zero_add := fun _ ↦ rfl, add_zero := fun _ ↦ rfl,
        add_comm := fun _ _ ↦ rfl, neg_add_cancel := fun _ ↦ rfl,
        left_distrib := fun _ _ _ ↦ rfl, right_distrib := fun _ _ _ ↦ rfl,
        zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl,
        one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl }
    let _ : StarRing (PUnit : Type u) :=
      { star := fun _ ↦ PUnit.unit, star_involutive := fun _ ↦ rfl,
        star_mul := fun _ _ ↦ rfl, star_add := fun _ _ ↦ rfl }
    let _ : Module K (PUnit : Type u) :=
      { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
        smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl,
        add_smul := fun _ _ _ ↦ rfl, zero_smul := fun _ ↦ rfl }
    ¬ IsSemisimple K (PUnit : Type u) := fun h ↦ not_nontrivial PUnit h.1

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.StructurableAlgebra
