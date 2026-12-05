module

public import PaperLib.Algebra.Lie.Filippov.Basic

/-!
# Matched Pairs of $3$-Lie Algebras, Reflexive Coadjoint Actions, and $3$-Lie Coalgebras

Coordinate-free theory of matched pairs of Filippov $3$-Lie algebras, characteristic-free bicrossed
sums, reflexive coadjoint actions, multilinear $3$-fold/$5$-fold tensor evaluation pairings,
slot/switching operators, and $3$-Lie coalgebra–algebra duality over any commutative ring `R`:
1. **Matched pairs & bicrossed sums** (`PaperLib.LinearMap.IsThreeLieMatchedPair`,
   `PaperLib.LinearMap.matchedPairThreeLie`,
   `PaperLib.LinearMap.isThreeLieBracket_matchedPairThreeLie_iff`).
2. **Reflexive coadjoint action** (`PaperLib.LinearMap.IsThreeLieRep.conj`,
   `PaperLib.LinearMap.evalThreeLieCoadjoint`, `PaperLib.LinearMap.pair_evalThreeLieCoadjoint`,
   `PaperLib.LinearMap.IsThreeLieBracket.isThreeLieRep_evalThreeLieCoadjoint`).
3. **Tensor pairings, switching maps & $3$-Lie coalgebras** (`PaperLib.TensorProduct.evalPair₃`,
   `PaperLib.TensorProduct.ext_of_evalPair₃`, `PaperLib.TensorProduct.mapTensor₃₁`,
   `PaperLib.TensorProduct.mapTensor₃₂`, `PaperLib.TensorProduct.mapTensor₃₃`,
   `PaperLib.TensorProduct.tau₃₁₂`, `PaperLib.TensorProduct.tau₃₂₃`,
   `PaperLib.TensorProduct.evalPair₅`, `PaperLib.TensorProduct.ext_of_evalPair₅`,
   `PaperLib.LinearMap.IsThreeLieCoskew`, `PaperLib.LinearMap.IsCoFilippovJacobi`,
   `PaperLib.LinearMap.IsThreeLieCoalgebra`, `PaperLib.LinearMap.dualThreeLieBracket`,
   `PaperLib.LinearMap.isThreeLieBracket_dualThreeLieBracket_iff`,
   `PaperLib.LinearMap.isThreeLieCoalgebra_iff_dualThreeLieBracket`).

## Main definitions

- `PaperLib.LinearMap.IsThreeLieMatchedPair`, `PaperLib.LinearMap.matchedPairThreeLie`:
  matched pairs of $3$-Lie algebras and bicrossed-sum brackets on `A × B`.
- `PaperLib.LinearMap.evalThreeLieCoadjoint`: reflexive coadjoint action of a dual trilinear
  operation on a reflexive module `A`.
- `PaperLib.TensorProduct.evalPair₃`, `PaperLib.TensorProduct.mapTensor₃₁`,
  `PaperLib.TensorProduct.mapTensor₃₂`, `PaperLib.TensorProduct.mapTensor₃₃`,
  `PaperLib.TensorProduct.tau₃₁₂`, `PaperLib.TensorProduct.tau₃₂₃`,
  `PaperLib.TensorProduct.evalPair₅`, `PaperLib.TensorProduct.reassoc₅₂`,
  `PaperLib.TensorProduct.reassoc₅₃`, `PaperLib.TensorProduct.tau₅₁₂`,
  `PaperLib.TensorProduct.tau₅₂₃`, `PaperLib.TensorProduct.tau₅₁₃`,
  `PaperLib.TensorProduct.tau₅₂₄`: multilinear evaluation pairings, slot endomorphisms,
  reassociations, and switching maps on $A^{\otimes 3}$ and $A^{\otimes 5}$.
- `PaperLib.LinearMap.IsThreeLieCoskew`, `PaperLib.LinearMap.cobracketTensor₃₁`,
  `PaperLib.LinearMap.cobracketTensor₃₂`, `PaperLib.LinearMap.cobracketTensor₃₃`,
  `PaperLib.LinearMap.IsCoFilippovJacobi`, `PaperLib.LinearMap.IsThreeLieCoalgebra`,
  `PaperLib.LinearMap.dualThreeLieBracket`: $3$-Lie coalgebras and dual trilinear brackets.

## Main results

- `PaperLib.LinearMap.IsThreeLieMatchedPair.symm`,
  `PaperLib.LinearMap.IsThreeLieMatchedPair.isThreeLieBracket_matchedPairThreeLie`,
  `PaperLib.LinearMap.isThreeLieBracket_matchedPairThreeLie_iff`: characteristic-free bicrossed-sum
  characterization of matched pairs of $3$-Lie algebras.
- `PaperLib.LinearMap.IsThreeLieRep.conj`,
  `PaperLib.LinearMap.IsThreeLieBracket.isThreeLieRep_evalThreeLieCoadjoint`: conjugation invariance
  of Kasymov representations and the reflexive coadjoint representation theorem.
- `PaperLib.TensorProduct.ext_of_evalPair₃`, `PaperLib.TensorProduct.ext_of_evalPair₅`: separation
  of $3$-fold and $5$-fold tensors over free modules by dual functionals.
- `PaperLib.LinearMap.isThreeLieBracket_dualThreeLieBracket_iff`,
  `PaperLib.LinearMap.isThreeLieBracket_of_dual_iff`,
  `PaperLib.LinearMap.IsThreeLieBracket.isThreeLieCoalgebra_of_dual`,
  `PaperLib.LinearMap.IsThreeLieCoalgebra.isThreeLieBracket_dualThreeLieBracket`,
  `PaperLib.LinearMap.isThreeLieCoalgebra_iff_dualThreeLieBracket`,
  `PaperLib.LinearMap.isThreeLieCoalgebra_iff_of_dual`: $3$-Lie coalgebra–algebra duality.

## References

- C. Bai, L. Guo, and Y. Sheng, *Bialgebras, the classical Yang–Baxter equation and Manin triples
  for 3-Lie algebras*, Adv. Theor. Math. Phys. **23** (2019), no. 1,
  DOI `10.4310/atmp.2019.v23.n1.a2`.
- C. Du, C. Bai, and L. Guo, *3-Lie bialgebras and 3-Lie classical Yang–Baxter equations in low
  dimensions*, Linear Multilinear Algebra **66** (2018), no. 8, 1633–1658,
  DOI `10.1080/03081087.2017.1366413`.
- Sh. M. Kasymov, *Theory of n-Lie algebras*, Algebra and Logic **26** (1987), no. 3, 155–166,
  DOI `10.1007/bf02009328`.
- C. Kassel, *Quantum Groups*, Springer, 1995, ISBN `0-387-94370-6`,
  DOI `10.1007/978-1-4612-0783-2`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer, 2012, ISBN `978-3-642-30361-6`,
  DOI `10.1007/978-3-642-30362-3`.
-/

public section

open scoped TensorProduct

namespace PaperLib.LinearMap

/-! ### 1. Matched Pairs of $3$-Lie Algebras and Bicrossed Sums -/

section MatchedPair
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private lemma bilinear_skew_of_self_eq_zero {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] M →ₗ[R] N} (hf : ∀ m : M, f m m = 0) (m₁ m₂ : M) :
    f m₁ m₂ = -f m₂ m₁ := by
  have h := hf (m₁ + m₂)
  simp only [map_add, _root_.LinearMap.add_apply, hf, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The quadruple `(A, B, ρA, ρB)` is a *matched pair of $3$-Lie algebras* with respect to curried
trilinear brackets `BA` on `A` and `BB` on `B` if `ρA` and `ρB` are Kasymov representations of `BA`
and `BB` satisfying the six Bai–Guo–Sheng compatibility identities. -/
def IsThreeLieMatchedPair (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) : Prop :=
  IsThreeLieRep BA ρA ∧ IsThreeLieRep BB ρB ∧
    (∀ x₁ x₂ x₃ : A, ∀ y₄ y₅ : B, ρB y₄ y₅ (BA x₁ x₂ x₃) =
      BA (ρB y₄ y₅ x₁) x₂ x₃ + BA x₁ (ρB y₄ y₅ x₂) x₃ + BA x₁ x₂ (ρB y₄ y₅ x₃)) ∧
    (∀ x₁ x₂ x₄ : A, ∀ y₃ y₅ : B, -ρB (ρA x₁ x₂ y₃) y₅ x₄ =
      -ρB (ρA x₁ x₄ y₅) y₃ x₂ + ρB (ρA x₂ x₄ y₅) y₃ x₁ - BA x₁ x₂ (ρB y₃ y₅ x₄)) ∧
    (∀ x₁ x₄ x₅ : A, ∀ y₂ y₃ : B, BA (ρB y₂ y₃ x₁) x₄ x₅ =
      ρB y₂ y₃ (BA x₁ x₄ x₅) + ρB (ρA x₄ x₅ y₂) y₃ x₁ + ρB y₂ (ρA x₄ x₅ y₃) x₁) ∧
    (∀ x₄ x₅ : A, ∀ y₁ y₂ y₃ : B, ρA x₄ x₅ (BB y₁ y₂ y₃) =
      BB (ρA x₄ x₅ y₁) y₂ y₃ + BB y₁ (ρA x₄ x₅ y₂) y₃ + BB y₁ y₂ (ρA x₄ x₅ y₃)) ∧
    (∀ x₃ x₅ : A, ∀ y₁ y₂ y₄ : B, -ρA (ρB y₁ y₂ x₃) x₅ y₄ =
      -ρA (ρB y₁ y₄ x₅) x₃ y₂ + ρA (ρB y₂ y₄ x₅) x₃ y₁ - BB y₁ y₂ (ρA x₃ x₅ y₄)) ∧
    (∀ x₂ x₃ : A, ∀ y₁ y₄ y₅ : B, BB (ρA x₂ x₃ y₁) y₄ y₅ =
      ρA x₂ x₃ (BB y₁ y₄ y₅) + ρA (ρB y₄ y₅ x₂) x₃ y₁ + ρA x₂ (ρB y₄ y₅ x₃) y₁)

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieMatchedPair`. -/
theorem isThreeLieMatchedPair_def (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) (ρA : A →ₗ[R] A →ₗ[R] Module.End R B)
    (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) :
    IsThreeLieMatchedPair BA BB ρA ρB = (IsThreeLieRep BA ρA ∧ IsThreeLieRep BB ρB ∧
      (∀ x₁ x₂ x₃ : A, ∀ y₄ y₅ : B, ρB y₄ y₅ (BA x₁ x₂ x₃) =
        BA (ρB y₄ y₅ x₁) x₂ x₃ + BA x₁ (ρB y₄ y₅ x₂) x₃ + BA x₁ x₂ (ρB y₄ y₅ x₃)) ∧
      (∀ x₁ x₂ x₄ : A, ∀ y₃ y₅ : B, -ρB (ρA x₁ x₂ y₃) y₅ x₄ =
        -ρB (ρA x₁ x₄ y₅) y₃ x₂ + ρB (ρA x₂ x₄ y₅) y₃ x₁ - BA x₁ x₂ (ρB y₃ y₅ x₄)) ∧
      (∀ x₁ x₄ x₅ : A, ∀ y₂ y₃ : B, BA (ρB y₂ y₃ x₁) x₄ x₅ =
        ρB y₂ y₃ (BA x₁ x₄ x₅) + ρB (ρA x₄ x₅ y₂) y₃ x₁ + ρB y₂ (ρA x₄ x₅ y₃) x₁) ∧
      (∀ x₄ x₅ : A, ∀ y₁ y₂ y₃ : B, ρA x₄ x₅ (BB y₁ y₂ y₃) =
        BB (ρA x₄ x₅ y₁) y₂ y₃ + BB y₁ (ρA x₄ x₅ y₂) y₃ + BB y₁ y₂ (ρA x₄ x₅ y₃)) ∧
      (∀ x₃ x₅ : A, ∀ y₁ y₂ y₄ : B, -ρA (ρB y₁ y₂ x₃) x₅ y₄ =
        -ρA (ρB y₁ y₄ x₅) x₃ y₂ + ρA (ρB y₂ y₄ x₅) x₃ y₁ - BB y₁ y₂ (ρA x₃ x₅ y₄)) ∧
      (∀ x₂ x₃ : A, ∀ y₁ y₄ y₅ : B, BB (ρA x₂ x₃ y₁) y₄ y₅ =
        ρA x₂ x₃ (BB y₁ y₄ y₅) + ρA (ρB y₄ y₅ x₂) x₃ y₁ + ρA x₂ (ρB y₄ y₅ x₃) y₁)) := by rfl

/-- Trivial zero actions always form a matched pair of $3$-Lie algebras. -/
theorem isThreeLieMatchedPair_zero (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) : IsThreeLieMatchedPair BA BB 0 0 :=
  ⟨isThreeLieRep_zero BA, isThreeLieRep_zero BB,
    fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

/-- The *bicrossed sum* curried `R`-trilinear map `A ⋈ B` on `A × B`. -/
def matchedPairThreeLie (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) →ₗ[R] A × B where
  toFun p₁ := _root_.LinearMap.mk₂ R (fun p₂ p₃ ↦
      (BA p₁.1 p₂.1 p₃.1 + ρB p₁.2 p₂.2 p₃.1 - ρB p₁.2 p₃.2 p₂.1 + ρB p₂.2 p₃.2 p₁.1,
       BB p₁.2 p₂.2 p₃.2 + ρA p₁.1 p₂.1 p₃.2 - ρA p₁.1 p₃.1 p₂.2 + ρA p₂.1 p₃.1 p₁.2))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add]))
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    Prod.ext (by simp; abel) (by simp; abel)
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add])

/-- Definitional unfolding of `PaperLib.LinearMap.matchedPairThreeLie`. -/
theorem matchedPairThreeLie_def (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B)
    (ρA : A →ₗ[R] A →ₗ[R] Module.End R B) (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) :
    matchedPairThreeLie BA BB ρA ρB =
      { toFun := fun p₁ ↦ _root_.LinearMap.mk₂ R (fun p₂ p₃ ↦
            (BA p₁.1 p₂.1 p₃.1 + ρB p₁.2 p₂.2 p₃.1 - ρB p₁.2 p₃.2 p₂.1 + ρB p₂.2 p₃.2 p₁.1,
             BB p₁.2 p₂.2 p₃.2 + ρA p₁.1 p₂.1 p₃.2 - ρA p₁.1 p₃.1 p₂.2 + ρA p₂.1 p₃.1 p₁.2))
          (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
          (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add]))
          (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
          (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add]))
        map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
          Prod.ext (by simp; abel) (by simp; abel)
        map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
          Prod.ext (by simp [smul_sub, smul_add]) (by simp [smul_sub, smul_add]) } := by rfl

@[simp, grind =] theorem matchedPairThreeLie_apply (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) (ρA : A →ₗ[R] A →ₗ[R] Module.End R B)
    (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) (p₁ p₂ p₃ : A × B) :
    matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₃ =
      (BA p₁.1 p₂.1 p₃.1 + ρB p₁.2 p₂.2 p₃.1 - ρB p₁.2 p₃.2 p₂.1 + ρB p₂.2 p₃.2 p₁.1,
       BB p₁.2 p₂.2 p₃.2 + ρA p₁.1 p₂.1 p₃.2 - ρA p₁.1 p₃.1 p₂.2 + ρA p₂.1 p₃.1 p₁.2) := by rfl

/-- When `ρA` and `ρB` are alternating, `-ρB y₁ y₃ x₂` and `-ρA x₁ x₃ y₂` in `matchedPairThreeLie`
rewrite as `+ρB y₃ y₁ x₂` and `+ρA x₃ x₁ y₂`. -/
theorem matchedPairThreeLie_apply_skew (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) (ρA : A →ₗ[R] A →ₗ[R] Module.End R B)
    (ρB : B →ₗ[R] B →ₗ[R] Module.End R A) (hρA : ∀ x : A, ρA x x = 0)
    (hρB : ∀ y : B, ρB y y = 0) (p₁ p₂ p₃ : A × B) :
    matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₃ =
      (BA p₁.1 p₂.1 p₃.1 + ρB p₁.2 p₂.2 p₃.1 + ρB p₃.2 p₁.2 p₂.1 + ρB p₂.2 p₃.2 p₁.1,
       BB p₁.2 p₂.2 p₃.2 + ρA p₁.1 p₂.1 p₃.2 + ρA p₃.1 p₁.1 p₂.2 + ρA p₂.1 p₃.1 p₁.2) := by
  rw [matchedPairThreeLie_apply, bilinear_skew_of_self_eq_zero hρB p₁.2 p₃.2,
    bilinear_skew_of_self_eq_zero hρA p₁.1 p₃.1]
  ext <;> simp

/-- With zero mutual actions, `matchedPairThreeLie` reduces to `prodThreeLieBracket`. -/
theorem matchedPairThreeLie_zero_zero (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) :
    matchedPairThreeLie BA BB 0 0 = prodThreeLieBracket BA BB := by ext p₁ p₂ p₃ <;> simp

/-- When `BB = 0` and `ρB = 0`, `matchedPairThreeLie` reduces to `semidirectThreeLie BA ρA`. -/
theorem matchedPairThreeLie_zero_right (BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (ρA : A →ₗ[R] A →ₗ[R] Module.End R B) :
    matchedPairThreeLie BA 0 ρA 0 = semidirectThreeLie BA ρA := by ext p₁ p₂ p₃ <;> simp

section ImplicitMP
variable {BA : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {BB : B →ₗ[R] B →ₗ[R] B →ₗ[R] B}
  {ρA : A →ₗ[R] A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] B →ₗ[R] Module.End R A}

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieMatchedPair`. -/
@[grind =] theorem isThreeLieMatchedPair_iff :
    IsThreeLieMatchedPair BA BB ρA ρB ↔ IsThreeLieRep BA ρA ∧ IsThreeLieRep BB ρB ∧
      (∀ x₁ x₂ x₃ : A, ∀ y₄ y₅ : B, ρB y₄ y₅ (BA x₁ x₂ x₃) =
        BA (ρB y₄ y₅ x₁) x₂ x₃ + BA x₁ (ρB y₄ y₅ x₂) x₃ + BA x₁ x₂ (ρB y₄ y₅ x₃)) ∧
      (∀ x₁ x₂ x₄ : A, ∀ y₃ y₅ : B, -ρB (ρA x₁ x₂ y₃) y₅ x₄ =
        -ρB (ρA x₁ x₄ y₅) y₃ x₂ + ρB (ρA x₂ x₄ y₅) y₃ x₁ - BA x₁ x₂ (ρB y₃ y₅ x₄)) ∧
      (∀ x₁ x₄ x₅ : A, ∀ y₂ y₃ : B, BA (ρB y₂ y₃ x₁) x₄ x₅ =
        ρB y₂ y₃ (BA x₁ x₄ x₅) + ρB (ρA x₄ x₅ y₂) y₃ x₁ + ρB y₂ (ρA x₄ x₅ y₃) x₁) ∧
      (∀ x₄ x₅ : A, ∀ y₁ y₂ y₃ : B, ρA x₄ x₅ (BB y₁ y₂ y₃) =
        BB (ρA x₄ x₅ y₁) y₂ y₃ + BB y₁ (ρA x₄ x₅ y₂) y₃ + BB y₁ y₂ (ρA x₄ x₅ y₃)) ∧
      (∀ x₃ x₅ : A, ∀ y₁ y₂ y₄ : B, -ρA (ρB y₁ y₂ x₃) x₅ y₄ =
        -ρA (ρB y₁ y₄ x₅) x₃ y₂ + ρA (ρB y₂ y₄ x₅) x₃ y₁ - BB y₁ y₂ (ρA x₃ x₅ y₄)) ∧
      (∀ x₂ x₃ : A, ∀ y₁ y₄ y₅ : B, BB (ρA x₂ x₃ y₁) y₄ y₅ =
        ρA x₂ x₃ (BB y₁ y₄ y₅) + ρA (ρB y₄ y₅ x₂) x₃ y₁ + ρA x₂ (ρB y₄ y₅ x₃) y₁) := by
  exact Iff.rfl

/-- Kasymov representation property of `ρA` extracted from `IsThreeLieMatchedPair`. -/
theorem IsThreeLieMatchedPair.rep_left (h : IsThreeLieMatchedPair BA BB ρA ρB) :
    IsThreeLieRep BA ρA := h.1

/-- Kasymov representation property of `ρB` extracted from `IsThreeLieMatchedPair`. -/
theorem IsThreeLieMatchedPair.rep_right (h : IsThreeLieMatchedPair BA BB ρA ρB) :
    IsThreeLieRep BB ρB := h.2.1

/-- First matched-pair compatibility identity (`ρB y₄ y₅` acting as a derivation on `BA`). -/
theorem IsThreeLieMatchedPair.compat₁ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₁ x₂ x₃ : A) (y₄ y₅ : B) : ρB y₄ y₅ (BA x₁ x₂ x₃) =
      BA (ρB y₄ y₅ x₁) x₂ x₃ + BA x₁ (ρB y₄ y₅ x₂) x₃ + BA x₁ x₂ (ρB y₄ y₅ x₃) :=
  h.2.2.1 x₁ x₂ x₃ y₄ y₅

/-- Second matched-pair compatibility identity. -/
theorem IsThreeLieMatchedPair.compat₂ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₁ x₂ x₄ : A) (y₃ y₅ : B) : -ρB (ρA x₁ x₂ y₃) y₅ x₄ =
      -ρB (ρA x₁ x₄ y₅) y₃ x₂ + ρB (ρA x₂ x₄ y₅) y₃ x₁ - BA x₁ x₂ (ρB y₃ y₅ x₄) :=
  h.2.2.2.1 x₁ x₂ x₄ y₃ y₅

/-- Third matched-pair compatibility identity. -/
theorem IsThreeLieMatchedPair.compat₃ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₁ x₄ x₅ : A) (y₂ y₃ : B) : BA (ρB y₂ y₃ x₁) x₄ x₅ =
      ρB y₂ y₃ (BA x₁ x₄ x₅) + ρB (ρA x₄ x₅ y₂) y₃ x₁ + ρB y₂ (ρA x₄ x₅ y₃) x₁ :=
  h.2.2.2.2.1 x₁ x₄ x₅ y₂ y₃

/-- Fourth matched-pair compatibility identity (`ρA x₄ x₅` acting as a derivation on `BB`). -/
theorem IsThreeLieMatchedPair.compat₄ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₄ x₅ : A) (y₁ y₂ y₃ : B) : ρA x₄ x₅ (BB y₁ y₂ y₃) =
      BB (ρA x₄ x₅ y₁) y₂ y₃ + BB y₁ (ρA x₄ x₅ y₂) y₃ + BB y₁ y₂ (ρA x₄ x₅ y₃) :=
  h.2.2.2.2.2.1 x₄ x₅ y₁ y₂ y₃

/-- Fifth matched-pair compatibility identity. -/
theorem IsThreeLieMatchedPair.compat₅ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₃ x₅ : A) (y₁ y₂ y₄ : B) : -ρA (ρB y₁ y₂ x₃) x₅ y₄ =
      -ρA (ρB y₁ y₄ x₅) x₃ y₂ + ρA (ρB y₂ y₄ x₅) x₃ y₁ - BB y₁ y₂ (ρA x₃ x₅ y₄) :=
  h.2.2.2.2.2.2.1 x₃ x₅ y₁ y₂ y₄

/-- Sixth matched-pair compatibility identity. -/
theorem IsThreeLieMatchedPair.compat₆ (h : IsThreeLieMatchedPair BA BB ρA ρB)
    (x₂ x₃ : A) (y₁ y₄ y₅ : B) : BB (ρA x₂ x₃ y₁) y₄ y₅ =
      ρA x₂ x₃ (BB y₁ y₄ y₅) + ρA (ρB y₄ y₅ x₂) x₃ y₁ + ρA x₂ (ρB y₄ y₅ x₃) y₁ :=
  h.2.2.2.2.2.2.2 x₂ x₃ y₁ y₄ y₅

/-- Swapping `(A, BA, ρA)` and `(B, BB, ρB)` preserves `IsThreeLieMatchedPair`. -/
theorem IsThreeLieMatchedPair.symm (h : IsThreeLieMatchedPair BA BB ρA ρB) :
    IsThreeLieMatchedPair BB BA ρB ρA :=
  ⟨h.rep_right, h.rep_left, fun y₁ y₂ y₃ x₄ x₅ ↦ h.compat₄ x₄ x₅ y₁ y₂ y₃,
    fun y₁ y₂ y₄ x₃ x₅ ↦ h.compat₅ x₃ x₅ y₁ y₂ y₄,
    fun y₁ y₄ y₅ x₂ x₃ ↦ h.compat₆ x₂ x₃ y₁ y₄ y₅,
    fun x₄ x₅ y₁ y₂ y₃ ↦ h.compat₁ y₁ y₂ y₃ x₄ x₅,
    fun x₃ x₅ y₁ y₂ y₄ ↦ h.compat₂ y₁ y₂ y₄ x₃ x₅,
    fun x₂ x₃ y₁ y₄ y₅ ↦ h.compat₃ y₁ y₄ y₅ x₂ x₃⟩

/-- Given skew-trilinear brackets `BA` and `BB`, `matchedPairThreeLie BA BB ρA ρB` is
skew-trilinear if and only if both `ρA` and `ρB` are alternating. -/
theorem isSkewTrilinear_matchedPairThreeLie_iff
    (hBA : IsSkewTrilinear BA) (hBB : IsSkewTrilinear BB) :
    IsSkewTrilinear (matchedPairThreeLie BA BB ρA ρB) ↔
      (∀ x : A, ρA x x = 0) ∧ (∀ y : B, ρB y y = 0) :=
  ⟨fun hS ↦ ⟨fun x ↦ _root_.LinearMap.ext fun y ↦ by
        simpa using congrArg Prod.snd (hS.apply_self₁₂ (x, 0) (0, y)),
      fun y ↦ _root_.LinearMap.ext fun x ↦ by
        simpa using congrArg Prod.fst (hS.apply_self₁₂ (0, y) (x, 0))⟩,
    fun ⟨hρA, hρB⟩ ↦ isSkewTrilinear_iff.mpr
      ⟨fun p q ↦ Prod.ext (by simp [hBA.apply_self₁₂, hρB p.2])
          (by simp [hBB.apply_self₁₂, hρA p.1]),
        fun p q ↦ Prod.ext (by simp [hBA.apply_self₂₃, hρB q.2])
          (by simp [hBB.apply_self₂₃, hρA q.1])⟩⟩

private lemma matchedPairThreeLie_filippov_jacobi_fst
    (hBA : IsThreeLieBracket BA) (hmp : IsThreeLieMatchedPair BA BB ρA ρB)
    (p₁ p₂ p₃ p₄ p₅ : A × B) :
    (matchedPairThreeLie BA BB ρA ρB p₁ p₂ (matchedPairThreeLie BA BB ρA ρB p₃ p₄ p₅)).1 =
    (matchedPairThreeLie BA BB ρA ρB (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₃) p₄ p₅ +
      matchedPairThreeLie BA BB ρA ρB p₃ (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₄) p₅ +
      matchedPairThreeLie BA BB ρA ρB p₃ p₄ (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₅)).1 := by
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩; rcases p₃ with ⟨x₃, y₃⟩
  rcases p₄ with ⟨x₄, y₄⟩; rcases p₅ with ⟨x₅, y₅⟩
  have hBA_ρB : ∀ (u v : B) (w : A), BA x₁ x₂ (ρB u v w) =
      ρB u v (BA x₁ x₂ w) + ρB (ρA x₁ x₂ u) v w + ρB u (ρA x₁ x₂ v) w := fun u v w ↦ by
    rw [hBA.isSkewTrilinear.cyclic' x₁ x₂ (ρB u v w), hmp.compat₃ w x₁ x₂ u v,
      hBA.isSkewTrilinear.cyclic w x₁ x₂]
  have hρB_inner : ∀ (u v : B) (w : A), ρB y₁ y₂ (ρB u v w) =
      ρB u v (ρB y₁ y₂ w) + ρB (BB y₁ y₂ u) v w + ρB u (BB y₁ y₂ v) w := fun u v w ↦ by
    have h := hmp.rep_right.comm_apply y₁ y₂ u v w
    rw [hmp.rep_right.skew u (BB y₁ y₂ v), _root_.LinearMap.neg_apply]
    exact eq_of_sub_eq_zero (by rw [sub_eq_iff_eq_add.mp h]; abel)
  have hρB_outer : ∀ (y : B) (w : A), ρB y (BB y₃ y₄ y₅) w =
      ρB y₄ y₅ (ρB y y₃ w) - ρB y₃ y₅ (ρB y y₄ w) + ρB y₃ y₄ (ρB y y₅ w) := fun y w ↦ by
    have h := hmp.rep_right.map_bracket_apply y₃ y₄ y₅ y w
    rw [hmp.rep_right.skew y₃ y₅, hmp.rep_right.skew y y₃, hmp.rep_right.skew y y₄,
      hmp.rep_right.skew y y₅, hmp.rep_right.skew y (BB y₃ y₄ y₅)]
    simp only [_root_.LinearMap.neg_apply, map_neg]
    rw [h, hmp.rep_right.skew y₅ y₃, _root_.LinearMap.neg_apply]; abel
  have hρB_ρA : ∀ (y c : B) (a b w : A), ρB y (ρA a b c) w =
      ρB (ρA w a y) c b - ρB (ρA w b y) c a + BA a b (ρB y c w) := fun y c a b w ↦ by
    rw [hmp.rep_right.skew y (ρA a b c), _root_.LinearMap.neg_apply, hmp.compat₂ a b w c y,
      hmp.rep_left.skew a w, hmp.rep_left.skew b w, hmp.rep_right.skew c y]
    simp only [_root_.LinearMap.neg_apply, map_neg]; abel
  simp only [matchedPairThreeLie_apply, Prod.fst_add, map_add, map_sub,
    _root_.LinearMap.add_apply, _root_.LinearMap.sub_apply]
  rw [hBA.filippov_jacobi x₁ x₂ x₃ x₄ x₅, hmp.compat₁ x₃ x₄ x₅ y₁ y₂,
    hBA_ρB y₃ y₄ x₅, hBA_ρB y₃ y₅ x₄, hBA_ρB y₄ y₅ x₃,
    hρB_inner y₃ y₄ x₅, hρB_inner y₃ y₅ x₄, hρB_inner y₄ y₅ x₃,
    hρB_outer y₁ x₂, hρB_outer y₂ x₁,
    hρB_ρA y₁ y₅ x₃ x₄ x₂, hρB_ρA y₁ y₄ x₃ x₅ x₂, hρB_ρA y₁ y₃ x₄ x₅ x₂,
    hρB_ρA y₂ y₅ x₃ x₄ x₁, hρB_ρA y₂ y₄ x₃ x₅ x₁, hρB_ρA y₂ y₃ x₄ x₅ x₁,
    hBA.isSkewTrilinear.cyclic (ρB y₁ y₃ x₂) x₄ x₅,
    hBA.isSkewTrilinear.cyclic (ρB y₂ y₃ x₁) x₄ x₅,
    hBA.isSkewTrilinear.skew₂₃ x₃ (ρB y₁ y₄ x₂) x₅,
    hBA.isSkewTrilinear.skew₂₃ x₃ (ρB y₂ y₄ x₁) x₅,
    hmp.rep_right.skew y₃ (ρA x₁ x₄ y₂), hmp.rep_right.skew y₃ (ρA x₂ x₄ y₁),
    hmp.rep_right.skew y₃ (ρA x₁ x₅ y₂), hmp.rep_right.skew y₃ (ρA x₂ x₅ y₁),
    hmp.rep_right.skew y₄ (ρA x₁ x₅ y₂), hmp.rep_right.skew y₄ (ρA x₂ x₅ y₁)]
  simp only [_root_.LinearMap.neg_apply]; abel

/-- If `(A, B, ρA, ρB)` is a matched pair of $3$-Lie algebras, `matchedPairThreeLie BA BB ρA ρB` is
a $3$-Lie bracket on `A × B`. -/
theorem IsThreeLieMatchedPair.isThreeLieBracket_matchedPairThreeLie
    (hBA : IsThreeLieBracket BA) (hBB : IsThreeLieBracket BB)
    (hmp : IsThreeLieMatchedPair BA BB ρA ρB) :
    IsThreeLieBracket (matchedPairThreeLie BA BB ρA ρB) := by
  have hswap : ∀ q₁ q₂ q₃ : A × B, (matchedPairThreeLie BA BB ρA ρB q₁ q₂ q₃).swap =
      matchedPairThreeLie BB BA ρB ρA q₁.swap q₂.swap q₃.swap := fun _ _ _ ↦ rfl
  refine isThreeLieBracket_iff.mpr
    ⟨(isSkewTrilinear_matchedPairThreeLie_iff hBA.isSkewTrilinear hBB.isSkewTrilinear).mpr
        ⟨hmp.rep_left.apply_self, hmp.rep_right.apply_self⟩,
      fun p₁ p₂ p₃ p₄ p₅ ↦ Prod.ext (matchedPairThreeLie_filippov_jacobi_fst hBA hmp p₁ p₂ p₃ p₄ p₅)
        ?_⟩
  change ((matchedPairThreeLie BA BB ρA ρB p₁ p₂
      (matchedPairThreeLie BA BB ρA ρB p₃ p₄ p₅)).swap).1 =
    ((matchedPairThreeLie BA BB ρA ρB (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₃) p₄ p₅).swap +
      (matchedPairThreeLie BA BB ρA ρB p₃ (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₄) p₅).swap +
      (matchedPairThreeLie BA BB ρA ρB p₃ p₄ (matchedPairThreeLie BA BB ρA ρB p₁ p₂ p₅)).swap).1
  simp only [hswap]
  exact matchedPairThreeLie_filippov_jacobi_fst hBB hmp.symm
    p₁.swap p₂.swap p₃.swap p₄.swap p₅.swap

private lemma matchedPair_left_sector (hBA : IsThreeLieBracket BA) (hBB : IsThreeLieBracket BB)
    (hM : IsThreeLieBracket (matchedPairThreeLie BA BB ρA ρB)) : IsThreeLieRep BA ρA ∧
      (∀ x₁ x₂ x₃ : A, ∀ y₄ y₅ : B, ρB y₄ y₅ (BA x₁ x₂ x₃) =
        BA (ρB y₄ y₅ x₁) x₂ x₃ + BA x₁ (ρB y₄ y₅ x₂) x₃ + BA x₁ x₂ (ρB y₄ y₅ x₃)) ∧
      (∀ x₁ x₂ x₄ : A, ∀ y₃ y₅ : B, -ρB (ρA x₁ x₂ y₃) y₅ x₄ =
        -ρB (ρA x₁ x₄ y₅) y₃ x₂ + ρB (ρA x₂ x₄ y₅) y₃ x₁ - BA x₁ x₂ (ρB y₃ y₅ x₄)) ∧
      (∀ x₁ x₄ x₅ : A, ∀ y₂ y₃ : B, BA (ρB y₂ y₃ x₁) x₄ x₅ =
        ρB y₂ y₃ (BA x₁ x₄ x₅) + ρB (ρA x₄ x₅ y₂) y₃ x₁ + ρB y₂ (ρA x₄ x₅ y₃) x₁) := by
  obtain ⟨hselfA, hselfB⟩ :=
    (isSkewTrilinear_matchedPairThreeLie_iff hBA.isSkewTrilinear hBB.isSkewTrilinear).mp
      hM.isSkewTrilinear
  have hskewA := bilinear_skew_of_self_eq_zero hselfA
  have hskewB := bilinear_skew_of_self_eq_zero hselfB
  refine ⟨isThreeLieRep_iff.mpr ⟨hselfA, fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun y ↦ ?_,
      fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun y ↦ ?_⟩,
    fun x₁ x₂ x₃ y₄ y₅ ↦ ?_, fun x₁ x₂ x₄ y₃ y₅ ↦ ?_, fun x₁ x₄ x₅ y₂ y₃ ↦ ?_⟩
  · have hj := congrArg Prod.snd (hM.filippov_jacobi (x₁, 0) (x₂, 0) (x₃, 0) (x₄, 0) (0, y))
    simp only [matchedPairThreeLie_apply, Prod.snd_add, map_zero, _root_.LinearMap.zero_apply,
      sub_zero, add_zero, zero_add] at hj
    rw [hskewA x₃ (BA x₁ x₂ x₄), _root_.LinearMap.neg_apply] at hj
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply]
    exact sub_eq_of_eq_add' (by rw [hj]; abel)
  · have hj := congrArg Prod.snd (hM.filippov_jacobi (0, y) (x₄, 0) (x₁, 0) (x₂, 0) (x₃, 0))
    simp only [matchedPairThreeLie_apply, Prod.snd_add, map_zero, _root_.LinearMap.zero_apply,
      sub_zero, add_zero, zero_add] at hj
    rw [hskewA x₄ (BA x₁ x₂ x₃), hskewA x₄ x₁, hskewA x₄ x₂, hskewA x₄ x₃, hskewA x₁ x₃] at hj
    simp only [_root_.LinearMap.neg_apply, map_neg, _root_.LinearMap.add_apply,
      _root_.LinearMap.comp_apply] at hj ⊢
    rw [← neg_neg (ρA (BA x₁ x₂ x₃) x₄ y), hj]; abel
  · simpa using congrArg Prod.fst (hM.filippov_jacobi (0, y₄) (0, y₅) (x₁, 0) (x₂, 0) (x₃, 0))
  · have hj := congrArg Prod.fst (hM.filippov_jacobi (0, y₅) (x₄, 0) (x₁, 0) (x₂, 0) (0, y₃))
    simp only [matchedPairThreeLie_apply, Prod.fst_add, map_zero, _root_.LinearMap.zero_apply,
      sub_zero, zero_sub, add_zero, zero_add, map_neg] at hj
    rw [hskewB y₅ (ρA x₁ x₂ y₃), hskewA x₄ x₁, hskewA x₄ x₂, hskewB y₅ y₃] at hj
    simp only [_root_.LinearMap.neg_apply, map_neg, neg_neg] at hj
    rw [hj]; abel
  · have hj := congrArg Prod.fst (hM.filippov_jacobi (x₄, 0) (x₅, 0) (0, y₂) (x₁, 0) (0, y₃))
    simp only [matchedPairThreeLie_apply, Prod.fst_add, map_zero, _root_.LinearMap.zero_apply,
      sub_zero, zero_sub, add_zero, zero_add, map_neg, neg_zero] at hj
    rw [hBA.isSkewTrilinear.cyclic' x₄ x₅ (ρB y₂ y₃ x₁), hBA.isSkewTrilinear.cyclic' x₄ x₅ x₁] at hj
    rw [← neg_neg (BA (ρB y₂ y₃ x₁) x₄ x₅), hj]; abel

/-- Characteristic-free bicrossed sum characterization of matched pairs of $3$-Lie algebras:
given $3$-Lie brackets `BA` on `A` and `BB` on `B`, `matchedPairThreeLie BA BB ρA ρB` is a $3$-Lie
bracket on `A × B` if and only if `(A, B, ρA, ρB)` is a matched pair of $3$-Lie algebras. -/
theorem isThreeLieBracket_matchedPairThreeLie_iff
    (hBA : IsThreeLieBracket BA) (hBB : IsThreeLieBracket BB) :
    IsThreeLieBracket (matchedPairThreeLie BA BB ρA ρB) ↔
      IsThreeLieMatchedPair BA BB ρA ρB := by
  refine ⟨fun hM ↦ ?_, fun hmp ↦ hmp.isThreeLieBracket_matchedPairThreeLie hBA hBB⟩
  have hM' : IsThreeLieBracket (matchedPairThreeLie BB BA ρB ρA) := by
    have hswap : ∀ q₁ q₂ q₃ : B × A, matchedPairThreeLie BB BA ρB ρA q₁ q₂ q₃ =
        (matchedPairThreeLie BA BB ρA ρB q₁.swap q₂.swap q₃.swap).swap := fun _ _ _ ↦ rfl
    refine isThreeLieBracket_iff.mpr
      ⟨isSkewTrilinear_iff.mpr
          ⟨fun p q ↦ by rw [hswap, hM.isSkewTrilinear.apply_self₁₂]; rfl,
            fun p q ↦ by rw [hswap, hM.isSkewTrilinear.apply_self₂₃]; rfl⟩,
        fun p₁ p₂ p₃ p₄ p₅ ↦ ?_⟩
    simp only [hswap, Prod.swap_swap]
    exact Prod.swap_inj.mpr (hM.filippov_jacobi p₁.swap p₂.swap p₃.swap p₄.swap p₅.swap)
  obtain ⟨hρA, hc₁, hc₂, hc₃⟩ := matchedPair_left_sector hBA hBB hM
  obtain ⟨hρB, hc₄, hc₅, hc₆⟩ := matchedPair_left_sector hBB hBA hM'
  exact ⟨hρA, hρB, hc₁, hc₂, hc₃, fun x₄ x₅ y₁ y₂ y₃ ↦ hc₄ y₁ y₂ y₃ x₄ x₅,
    fun x₃ x₅ y₁ y₂ y₄ ↦ hc₅ y₁ y₂ y₄ x₃ x₅, fun x₂ x₃ y₁ y₄ y₅ ↦ hc₆ y₁ y₄ y₅ x₂ x₃⟩
end ImplicitMP
end MatchedPair

/-! ### 2. Conjugation of Kasymov Representations and Reflexive Coadjoint Action -/

section ReflexiveCoadjoint
variable {R A V W : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Conjugating a Kasymov representation `ρ` by `e : V ≃ₗ[R] W` yields a Kasymov representation. -/
theorem IsThreeLieRep.conj {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    {ρ : A →ₗ[R] A →ₗ[R] Module.End R V} (hρ : IsThreeLieRep B ρ) (e : V ≃ₗ[R] W) :
    IsThreeLieRep B (ρ.compr₂ e.conj.toLinearMap) := by
  refine isThreeLieRep_iff.mpr ⟨fun x ↦ by ext w; simp [LinearEquiv.conj_apply, hρ.apply_self x],
    fun x₁ x₂ x₃ x₄ ↦ ?_, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  · ext w
    simp only [_root_.LinearMap.compr₂_apply, LinearEquiv.coe_coe, _root_.LinearMap.sub_apply,
      _root_.LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.symm_apply_apply]
    rw [← map_sub, hρ.comm_apply, map_sub]
  · ext w
    simp only [_root_.LinearMap.compr₂_apply, LinearEquiv.coe_coe, _root_.LinearMap.add_apply,
      _root_.LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.symm_apply_apply]
    rw [← map_add, ← map_add, hρ.map_bracket_apply]

/-- Reflexive coadjoint action `Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.End R A` of a
dual trilinear operation `BDual`, transporting `threeLieCoadjoint BDual` along `evalEquiv.symm`. -/
noncomputable def evalThreeLieCoadjoint [Module.IsReflexive R A]
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.End R A :=
  (threeLieCoadjoint BDual).compr₂ (Module.evalEquiv R A).symm.conj.toLinearMap

/-- Definitional unfolding of `PaperLib.LinearMap.evalThreeLieCoadjoint`. -/
theorem evalThreeLieCoadjoint_def [Module.IsReflexive R A]
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalThreeLieCoadjoint BDual =
      (threeLieCoadjoint BDual).compr₂ (Module.evalEquiv R A).symm.conj.toLinearMap := by rfl

@[simp, grind =] theorem pair_evalThreeLieCoadjoint [Module.IsReflexive R A]
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (ξ η ζ : Module.Dual R A) (x : A) :
    ζ (evalThreeLieCoadjoint BDual ξ η x) = -BDual ξ η ζ x := by
  have hev : ∀ y : A, ζ y = Module.evalEquiv R A y ζ := fun _ ↦ rfl
  rw [hev, evalThreeLieCoadjoint_def]; simp [LinearEquiv.conj_apply]

variable (R) in
private lemma eq_of_forall_dual_apply_eq [Module.IsReflexive R A] {x₁ x₂ : A}
    (h : ∀ ζ : Module.Dual R A, ζ x₁ = ζ x₂) : x₁ = x₂ :=
  (Module.evalEquiv R A).injective (_root_.LinearMap.ext h)

@[simp, grind =] theorem evalThreeLieCoadjoint_zero [Module.IsReflexive R A] :
    evalThreeLieCoadjoint
      (0 : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) =
      0 := by ext ξ η x; exact eq_of_forall_dual_apply_eq R fun ζ ↦ by simp

@[simp, grind =] theorem evalThreeLieCoadjoint_add [Module.IsReflexive R A]
    (B₁ B₂ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalThreeLieCoadjoint (B₁ + B₂) = evalThreeLieCoadjoint B₁ + evalThreeLieCoadjoint B₂ := by
  ext ξ η x; exact eq_of_forall_dual_apply_eq R fun ζ ↦ by simp; abel

@[simp, grind =] theorem evalThreeLieCoadjoint_neg [Module.IsReflexive R A]
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalThreeLieCoadjoint (-BDual) = -evalThreeLieCoadjoint BDual := by
  ext ξ η x; exact eq_of_forall_dual_apply_eq R fun ζ ↦ by simp

@[simp, grind =] theorem evalThreeLieCoadjoint_smul [Module.IsReflexive R A] (c : R)
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalThreeLieCoadjoint (c • BDual) = c • evalThreeLieCoadjoint BDual := by
  ext ξ η x; exact eq_of_forall_dual_apply_eq R fun ζ ↦ by simp

/-- When `BDual` is a $3$-Lie bracket on `Module.Dual R A` and `A` is reflexive,
`evalThreeLieCoadjoint BDual` is a Kasymov representation of `BDual` on `A`. -/
theorem IsThreeLieBracket.isThreeLieRep_evalThreeLieCoadjoint [Module.IsReflexive R A]
    {BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hBDual : IsThreeLieBracket BDual) : IsThreeLieRep BDual (evalThreeLieCoadjoint BDual) :=
  hBDual.isThreeLieRep_threeLieCoadjoint.conj (Module.evalEquiv R A).symm
end ReflexiveCoadjoint
end PaperLib.LinearMap

/-! ### 3. Multilinear Tensor Evaluation Pairings, Slot Endomorphisms, and Switching Maps -/

namespace PaperLib.TensorProduct

section TensorPairingsAndSwaps
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[elab_as_elim]
private lemma induction_tmul₃ {P : A ⊗[R] A ⊗[R] A → Prop} (t : A ⊗[R] A ⊗[R] A)
    (htmul : ∀ a b c : A, P (a ⊗ₜ[R] b ⊗ₜ[R] c)) (hadd : ∀ x y, P x → P y → P (x + y)) : P t :=
  _root_.TensorProduct.inductionOn t
    (fun z c ↦ _root_.TensorProduct.inductionOn z (fun a b ↦ htmul a b c)
      fun x y hx hy ↦ by rw [_root_.TensorProduct.add_tmul]; exact hadd _ _ hx hy)
    hadd

/-- Trilinear evaluation pairing `(A*)^3 → (A^{\otimes 3} →ₗ[R] R)` sending `ξ₁, ξ₂, ξ₃` and
`x₁ ⊗ₜ x₂ ⊗ₜ x₃` to `ξ₁ x₁ * ξ₂ x₂ * ξ₃ x₃`. -/
def evalPair₃ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R]
    A ⊗[R] A ⊗[R] A →ₗ[R] R where
  toFun ξ₁ := _root_.LinearMap.mk₂ R (fun ξ₂ ξ₃ ↦ _root_.TensorProduct.lift
      ((_root_.LinearMap.mul R R).compl₁₂
        (_root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂ ξ₁ ξ₂)) ξ₃))
    (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring) (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring)
    (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring) (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring)
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by ext x₁ x₂ x₃; simp
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    ext x₁ x₂ x₃; simp; ring

/-- Definitional unfolding of `PaperLib.TensorProduct.evalPair₃`. -/
theorem evalPair₃_def : evalPair₃ (R := R) (A := A) =
    { toFun := fun ξ₁ ↦ _root_.LinearMap.mk₂ R (fun ξ₂ ξ₃ ↦ _root_.TensorProduct.lift
          ((_root_.LinearMap.mul R R).compl₁₂
            (_root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂ ξ₁ ξ₂)) ξ₃))
        (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring) (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring)
        (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring) (fun _ _ _ ↦ by ext x₁ x₂ x₃; simp; ring)
      map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
        ext x₁ x₂ x₃; simp
      map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
        ext x₁ x₂ x₃; simp; ring } := by rfl

@[simp, grind =] theorem evalPair₃_tmul (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x₁ x₂ x₃ : A) :
    evalPair₃ ξ₁ ξ₂ ξ₃ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = ξ₁ x₁ * ξ₂ x₂ * ξ₃ x₃ := by rfl

/-- Over a free `R`-module `A`, `evalPair₃ ξ₁ ξ₂ ξ₃` separates points of `A ⊗[R] A ⊗[R] A`. -/
theorem ext_of_evalPair₃ [Module.Free R A] {t₁ t₂ : A ⊗[R] A ⊗[R] A}
    (h : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual R A, evalPair₃ ξ₁ ξ₂ ξ₃ t₁ = evalPair₃ ξ₁ ξ₂ ξ₃ t₂) :
    t₁ = t₂ := by
  let b := Module.Free.chooseBasis R A
  let b₃ := (b.tensorProduct b).tensorProduct b
  have hcoord : ∀ i j k, b₃.coord ((i, j), k) = evalPair₃ (b.coord i) (b.coord j) (b.coord k) :=
    fun i j k ↦ _root_.TensorProduct.ext_threefold fun x₁ x₂ x₃ ↦ by
      change ((b.tensorProduct b).tensorProduct b).coord ((i, j), k) (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = _
      rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        Module.Basis.tensorProduct_repr_tmul_apply]
      simp only [evalPair₃_tmul, Module.Basis.coord_apply, smul_eq_mul]; ring
  refine b₃.ext_elem fun ⟨⟨i, j⟩, k⟩ ↦ ?_
  change b₃.coord ((i, j), k) t₁ = b₃.coord ((i, j), k) t₂
  rw [hcoord i j k, h]

/-- First-slot endomorphism `f ⊗ 1 ⊗ 1` on `A ⊗[R] A ⊗[R] A`. -/
def mapTensor₃₁ : (A →ₗ[R] A) →ₗ[R] (A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  { toFun := fun f ↦ (f.rTensor A).rTensor A, map_add' := fun _ _ ↦ by ext; simp,
    map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.smul_tmul'] }

/-- Definitional unfolding of `PaperLib.TensorProduct.mapTensor₃₁`. -/
theorem mapTensor₃₁_def : mapTensor₃₁ (R := R) (A := A) =
    { toFun := fun f ↦ (f.rTensor A).rTensor A, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.smul_tmul'] } := by rfl

@[simp, grind =] theorem mapTensor₃₁_tmul (f : A →ₗ[R] A) (x₁ x₂ x₃ : A) :
    mapTensor₃₁ f (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = f x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ := by rfl

@[simp] theorem mapTensor₃₁_id :
    mapTensor₃₁ (_root_.LinearMap.id : A →ₗ[R] A) = _root_.LinearMap.id := by ext x₁ x₂ x₃; rfl

/-- Second-slot endomorphism `1 ⊗ f ⊗ 1` on `A ⊗[R] A ⊗[R] A`. -/
def mapTensor₃₂ : (A →ₗ[R] A) →ₗ[R] (A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  { toFun := fun f ↦ (f.lTensor A).rTensor A, map_add' := fun _ _ ↦ by ext; simp,
    map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.smul_tmul'] }

/-- Definitional unfolding of `PaperLib.TensorProduct.mapTensor₃₂`. -/
theorem mapTensor₃₂_def : mapTensor₃₂ (R := R) (A := A) =
    { toFun := fun f ↦ (f.lTensor A).rTensor A, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.smul_tmul'] } := by rfl

@[simp, grind =] theorem mapTensor₃₂_tmul (f : A →ₗ[R] A) (x₁ x₂ x₃ : A) :
    mapTensor₃₂ f (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = x₁ ⊗ₜ[R] f x₂ ⊗ₜ[R] x₃ := by rfl

@[simp] theorem mapTensor₃₂_id :
    mapTensor₃₂ (_root_.LinearMap.id : A →ₗ[R] A) = _root_.LinearMap.id := by ext x₁ x₂ x₃; rfl

/-- Third-slot endomorphism `1 ⊗ 1 ⊗ f` on `A ⊗[R] A ⊗[R] A`. -/
def mapTensor₃₃ : (A →ₗ[R] A) →ₗ[R] (A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  { toFun := fun f ↦ f.lTensor (A ⊗[R] A), map_add' := fun _ _ ↦ by ext; simp,
    map_smul' := fun _ _ ↦ by ext; simp }

/-- Definitional unfolding of `PaperLib.TensorProduct.mapTensor₃₃`. -/
theorem mapTensor₃₃_def : mapTensor₃₃ (R := R) (A := A) =
    { toFun := fun f ↦ f.lTensor (A ⊗[R] A), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp } := by rfl

@[simp, grind =] theorem mapTensor₃₃_tmul (f : A →ₗ[R] A) (x₁ x₂ x₃ : A) :
    mapTensor₃₃ f (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] f x₃ := by rfl

@[simp] theorem mapTensor₃₃_id :
    mapTensor₃₃ (_root_.LinearMap.id : A →ₗ[R] A) = _root_.LinearMap.id := by ext x₁ x₂ x₃; rfl

/-- Pairing `ξ₁, ξ₂, ξ₃` against `mapTensor₃₁ f t` pulls `ξ₁` back along `f`. -/
@[grind =] theorem evalPair₃_mapTensor₃₁ (f : A →ₗ[R] A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) : evalPair₃ ξ₁ ξ₂ ξ₃ (mapTensor₃₁ f t) = evalPair₃ (ξ₁ ∘ₗ f) ξ₂ ξ₃ t :=
  induction_tmul₃ t (fun _ _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Pairing `ξ₁, ξ₂, ξ₃` against `mapTensor₃₂ f t` pulls `ξ₂` back along `f`. -/
@[grind =] theorem evalPair₃_mapTensor₃₂ (f : A →ₗ[R] A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) : evalPair₃ ξ₁ ξ₂ ξ₃ (mapTensor₃₂ f t) = evalPair₃ ξ₁ (ξ₂ ∘ₗ f) ξ₃ t :=
  induction_tmul₃ t (fun _ _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Pairing `ξ₁, ξ₂, ξ₃` against `mapTensor₃₃ f t` pulls `ξ₃` back along `f`. -/
@[grind =] theorem evalPair₃_mapTensor₃₃ (f : A →ₗ[R] A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) : evalPair₃ ξ₁ ξ₂ ξ₃ (mapTensor₃₃ f t) = evalPair₃ ξ₁ ξ₂ (ξ₃ ∘ₗ f) t :=
  induction_tmul₃ t (fun _ _ _ ↦ rfl) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Tensor switching map `τ₁₂` on `A ⊗[R] A ⊗[R] A` transposing slots `1` and `2`. -/
def tau₃₁₂ : A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A :=
  (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₃₁₂`. -/
theorem tau₃₁₂_def : tau₃₁₂ (R := R) (A := A) =
    (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A := by rfl

@[simp, grind =] theorem tau₃₁₂_tmul (x₁ x₂ x₃ : A) :
    tau₃₁₂ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = x₂ ⊗ₜ[R] x₁ ⊗ₜ[R] x₃ := by rfl

@[simp] theorem tau₃₁₂_comp_tau₃₁₂ :
    (tau₃₁₂ (R := R) (A := A)) ∘ₗ tau₃₁₂ = _root_.LinearMap.id := by ext x₁ x₂ x₃; rfl

@[simp, grind =] theorem tau₃₁₂_tau₃₁₂ (t : A ⊗[R] A ⊗[R] A) : tau₃₁₂ (tau₃₁₂ t) = t :=
  DFunLike.congr_fun tau₃₁₂_comp_tau₃₁₂ t

/-- Tensor switching map `τ₂₃` on `A ⊗[R] A ⊗[R] A` transposing slots `2` and `3`. -/
def tau₃₂₃ : A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A :=
  (_root_.TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
    (_root_.TensorProduct.assoc R A A A).toLinearMap

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₃₂₃`. -/
theorem tau₃₂₃_def : tau₃₂₃ (R := R) (A := A) =
    (_root_.TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
    (_root_.TensorProduct.assoc R A A A).toLinearMap := by rfl

@[simp, grind =] theorem tau₃₂₃_tmul (x₁ x₂ x₃ : A) :
    tau₃₂₃ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃) = x₁ ⊗ₜ[R] x₃ ⊗ₜ[R] x₂ := by rfl

@[simp] theorem tau₃₂₃_comp_tau₃₂₃ :
    (tau₃₂₃ (R := R) (A := A)) ∘ₗ tau₃₂₃ = _root_.LinearMap.id := by ext x₁ x₂ x₃; rfl

@[simp, grind =] theorem tau₃₂₃_tau₃₂₃ (t : A ⊗[R] A ⊗[R] A) : tau₃₂₃ (tau₃₂₃ t) = t :=
  DFunLike.congr_fun tau₃₂₃_comp_tau₃₂₃ t

/-- Pairing `ξ₁, ξ₂, ξ₃` against `tau₃₁₂ t` swaps `ξ₁` and `ξ₂`. -/
@[grind =] theorem evalPair₃_tau₃₁₂ (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (t : A ⊗[R] A ⊗[R] A) :
    evalPair₃ ξ₁ ξ₂ ξ₃ (tau₃₁₂ t) = evalPair₃ ξ₂ ξ₁ ξ₃ t :=
  induction_tmul₃ t (fun _ _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Pairing `ξ₁, ξ₂, ξ₃` against `tau₃₂₃ t` swaps `ξ₂` and `ξ₃`. -/
@[grind =] theorem evalPair₃_tau₃₂₃ (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (t : A ⊗[R] A ⊗[R] A) :
    evalPair₃ ξ₁ ξ₂ ξ₃ (tau₃₂₃ t) = evalPair₃ ξ₁ ξ₃ ξ₂ t :=
  induction_tmul₃ t (fun _ _ _ ↦ by simp [mul_right_comm])
    fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Five-fold multilinear evaluation pairing `(A*)^5 → (A^{\otimes 5} →ₗ[R] R)`. -/
def evalPair₅ (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A) : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A →ₗ[R] R :=
  _root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂
    (_root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂ (evalPair₃ ξ₁ ξ₂ ξ₃) ξ₄)) ξ₅)

/-- Definitional unfolding of `PaperLib.TensorProduct.evalPair₅`. -/
theorem evalPair₅_def (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A) :
    evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ = _root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂
      (_root_.TensorProduct.lift ((_root_.LinearMap.mul R R).compl₁₂ (evalPair₃ ξ₁ ξ₂ ξ₃) ξ₄))
      ξ₅) := by rfl

@[simp, grind =] theorem evalPair₅_tmul (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A) (x₁ x₂ x₃ x₄ x₅ : A) :
    evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
      ξ₁ x₁ * ξ₂ x₂ * ξ₃ x₃ * ξ₄ x₄ * ξ₅ x₅ := by rfl

/-- Over a free `R`-module `A`, `evalPair₅` separates points of `A^{\otimes 5}`. -/
theorem ext_of_evalPair₅ [Module.Free R A] {w₁ w₂ : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A}
    (h : ∀ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A,
      evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ w₁ = evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ w₂) : w₁ = w₂ := by
  let b := Module.Free.chooseBasis R A
  let b₅ := (((b.tensorProduct b).tensorProduct b).tensorProduct b).tensorProduct b
  have hcoord : ∀ i₁ i₂ i₃ i₄ i₅, b₅.coord ((((i₁, i₂), i₃), i₄), i₅) =
      evalPair₅ (b.coord i₁) (b.coord i₂) (b.coord i₃) (b.coord i₄) (b.coord i₅) :=
    fun i₁ i₂ i₃ i₄ i₅ ↦ _root_.TensorProduct.ext' fun u x₅ ↦
      (_root_.TensorProduct.ext_fourfold fun x₁ x₂ x₃ x₄ ↦ by
        change ((((b.tensorProduct b).tensorProduct b).tensorProduct b).tensorProduct b).coord
            ((((i₁, i₂), i₃), i₄), i₅) (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
          evalPair₅ (b.coord i₁) (b.coord i₂) (b.coord i₃) (b.coord i₄) (b.coord i₅)
            (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅)
        rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
          Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
          Module.Basis.tensorProduct_repr_tmul_apply]
        simp only [evalPair₅_tmul, Module.Basis.coord_apply, smul_eq_mul]; ring :
        (b₅.coord ((((i₁, i₂), i₃), i₄), i₅)).comp (_root_.TensorProduct.mk R _ A |>.flip x₅) =
          (evalPair₅ (b.coord i₁) (b.coord i₂) (b.coord i₃) (b.coord i₄) (b.coord i₅)).comp
            (_root_.TensorProduct.mk R _ A |>.flip x₅)) |> fun heq ↦ DFunLike.congr_fun heq u
  refine b₅.ext_elem fun ⟨⟨⟨⟨i₁, i₂⟩, i₃⟩, i₄⟩, i₅⟩ ↦ ?_
  change b₅.coord ((((i₁, i₂), i₃), i₄), i₅) w₁ = b₅.coord ((((i₁, i₂), i₃), i₄), i₅) w₂
  rw [hcoord i₁ i₂ i₃ i₄ i₅, h]

/-- Canonical reassociation `A ⊗ (A ⊗ A ⊗ A) ⊗ A →ₗ[R] A^{\otimes 5}`. -/
def reassoc₅₂ : A ⊗[R] (A ⊗[R] A ⊗[R] A) ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.rTensor A) ∘ₗ
    (_root_.TensorProduct.assoc R A (A ⊗[R] A) A).symm.toLinearMap).rTensor A

/-- Definitional unfolding of `PaperLib.TensorProduct.reassoc₅₂`. -/
theorem reassoc₅₂_def : reassoc₅₂ (R := R) (A := A) =
    (((_root_.TensorProduct.assoc R A A A).symm.toLinearMap.rTensor A) ∘ₗ
      (_root_.TensorProduct.assoc R A (A ⊗[R] A) A).symm.toLinearMap).rTensor A := by rfl

@[simp, grind =] theorem reassoc₅₂_tmul (u₁ a b c u₃ : A) :
    reassoc₅₂ (u₁ ⊗ₜ[R] (a ⊗ₜ[R] b ⊗ₜ[R] c) ⊗ₜ[R] u₃) =
      u₁ ⊗ₜ[R] a ⊗ₜ[R] b ⊗ₜ[R] c ⊗ₜ[R] u₃ := by rfl

/-- Canonical reassociation `(A ⊗ A) ⊗ (A ⊗ A ⊗ A) →ₗ[R] A^{\otimes 5}`. -/
def reassoc₅₃ : (A ⊗[R] A) ⊗[R] (A ⊗[R] A ⊗[R] A) →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  (_root_.TensorProduct.assoc R (A ⊗[R] A ⊗[R] A) A A).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.assoc R (A ⊗[R] A) A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.assoc R A A A).toLinearMap.lTensor (A ⊗[R] A)

/-- Definitional unfolding of `PaperLib.TensorProduct.reassoc₅₃`. -/
theorem reassoc₅₃_def : reassoc₅₃ (R := R) (A := A) =
    (_root_.TensorProduct.assoc R (A ⊗[R] A ⊗[R] A) A A).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc R (A ⊗[R] A) A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc R A A A).toLinearMap.lTensor (A ⊗[R] A) := by rfl

@[simp, grind =] theorem reassoc₅₃_tmul (u₁ u₂ a b c : A) :
    reassoc₅₃ ((u₁ ⊗ₜ[R] u₂) ⊗ₜ[R] (a ⊗ₜ[R] b ⊗ₜ[R] c)) =
      u₁ ⊗ₜ[R] u₂ ⊗ₜ[R] a ⊗ₜ[R] b ⊗ₜ[R] c := by rfl

/-- Switching map `τ₁₂` on `A^{\otimes 5}` transposing tensor factors `1` and `2`. -/
def tau₅₁₂ : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  ((tau₃₁₂ (R := R) (A := A)).rTensor A).rTensor A

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₅₁₂`. -/
theorem tau₅₁₂_def : tau₅₁₂ (R := R) (A := A) =
    ((tau₃₁₂ (R := R) (A := A)).rTensor A).rTensor A := by rfl

@[simp, grind =] theorem tau₅₁₂_tmul (x₁ x₂ x₃ x₄ x₅ : A) :
    tau₅₁₂ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
      x₂ ⊗ₜ[R] x₁ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅ := by rfl

/-- Switching map `τ₂₃` on `A^{\otimes 5}` transposing tensor factors `2` and `3`. -/
def tau₅₂₃ : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  ((tau₃₂₃ (R := R) (A := A)).rTensor A).rTensor A

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₅₂₃`. -/
theorem tau₅₂₃_def : tau₅₂₃ (R := R) (A := A) =
    ((tau₃₂₃ (R := R) (A := A)).rTensor A).rTensor A := by rfl

@[simp, grind =] theorem tau₅₂₃_tmul (x₁ x₂ x₃ x₄ x₅ : A) :
    tau₅₂₃ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
      x₁ ⊗ₜ[R] x₃ ⊗ₜ[R] x₂ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅ := by rfl

/-- Switching map `τ₁₃` on `A^{\otimes 5}` transposing tensor factors `1` and `3`. -/
def tau₅₁₃ : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  tau₅₁₂ ∘ₗ tau₅₂₃ ∘ₗ tau₅₁₂

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₅₁₃`. -/
theorem tau₅₁₃_def : tau₅₁₃ (R := R) (A := A) = tau₅₁₂ ∘ₗ tau₅₂₃ ∘ₗ tau₅₁₂ := by rfl

@[simp, grind =] theorem tau₅₁₃_tmul (x₁ x₂ x₃ x₄ x₅ : A) :
    tau₅₁₃ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
      x₃ ⊗ₜ[R] x₂ ⊗ₜ[R] x₁ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅ := by rfl

/-- Switching map `τ₂₄` on `A^{\otimes 5}` transposing tensor factors `2` and `4`. -/
def tau₅₂₄ : A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  tau₅₂₃ ∘ₗ ((_root_.TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.comm R A A).toLinearMap.lTensor (A ⊗[R] A) ∘ₗ
    (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap).rTensor A ∘ₗ tau₅₂₃

/-- Definitional unfolding of `PaperLib.TensorProduct.tau₅₂₄`. -/
theorem tau₅₂₄_def : tau₅₂₄ (R := R) (A := A) =
    tau₅₂₃ ∘ₗ ((_root_.TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R A A).toLinearMap.lTensor (A ⊗[R] A) ∘ₗ
      (_root_.TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap).rTensor A ∘ₗ tau₅₂₃ := by rfl

@[simp, grind =] theorem tau₅₂₄_tmul (x₁ x₂ x₃ x₄ x₅ : A) :
    tau₅₂₄ (x₁ ⊗ₜ[R] x₂ ⊗ₜ[R] x₃ ⊗ₜ[R] x₄ ⊗ₜ[R] x₅) =
      x₁ ⊗ₜ[R] x₄ ⊗ₜ[R] x₃ ⊗ₜ[R] x₂ ⊗ₜ[R] x₅ := by rfl
end TensorPairingsAndSwaps
end PaperLib.TensorProduct

/-! ### 4. $3$-Lie Coalgebras and $3$-Lie Coalgebra–Algebra Duality -/

namespace PaperLib.LinearMap

section ThreeLieCoalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[elab_as_elim]
private lemma induction_tmul₃' {P : A ⊗[R] A ⊗[R] A → Prop} (t : A ⊗[R] A ⊗[R] A)
    (htmul : ∀ a b c : A, P (a ⊗ₜ[R] b ⊗ₜ[R] c)) (hadd : ∀ x y, P x → P y → P (x + y)) : P t :=
  _root_.TensorProduct.inductionOn t
    (fun z c ↦ _root_.TensorProduct.inductionOn z (fun a b ↦ htmul a b c)
      fun x y hx hy ↦ by rw [_root_.TensorProduct.add_tmul]; exact hadd _ _ hx hy)
    hadd

/-- A cobracket `δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` is *$3$-Lie coskew* if `τ₁₂(δ x) = -δ x = τ₂₃(δ x)`.
-/
def IsThreeLieCoskew (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) : Prop :=
  (∀ x : A, PaperLib.TensorProduct.tau₃₁₂ (δ x) = -δ x) ∧
    (∀ x : A, PaperLib.TensorProduct.tau₃₂₃ (δ x) = -δ x)

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieCoskew`. -/
theorem isThreeLieCoskew_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    IsThreeLieCoskew δ = ((∀ x : A, PaperLib.TensorProduct.tau₃₁₂ (δ x) = -δ x) ∧
      (∀ x : A, PaperLib.TensorProduct.tau₃₂₃ (δ x) = -δ x)) := by rfl

/-- The zero cobracket `0 : A →ₗ[R] A ⊗[R] A ⊗[R] A` is $3$-Lie coskew. -/
theorem isThreeLieCoskew_zero : IsThreeLieCoskew (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- First-slot cobracket extension `δ ⊗ 1 ⊗ 1 : A^{\otimes 3} →ₗ[R] A^{\otimes 5}`. -/
def cobracketTensor₃₁ (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A := (δ.rTensor A).rTensor A

/-- Definitional unfolding of `PaperLib.LinearMap.cobracketTensor₃₁`. -/
theorem cobracketTensor₃₁_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₁ δ = (δ.rTensor A).rTensor A := by rfl

@[simp, grind =] theorem cobracketTensor₃₁_tmul (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (u₁ u₂ u₃ : A) :
    cobracketTensor₃₁ δ (u₁ ⊗ₜ[R] u₂ ⊗ₜ[R] u₃) = δ u₁ ⊗ₜ[R] u₂ ⊗ₜ[R] u₃ := by rfl

@[simp] theorem cobracketTensor₃₁_zero :
    cobracketTensor₃₁ (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) = 0 := by ext u₁ u₂ u₃; simp

/-- Second-slot cobracket extension `1 ⊗ δ ⊗ 1 : A^{\otimes 3} →ₗ[R] A^{\otimes 5}`. -/
def cobracketTensor₃₂ (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  PaperLib.TensorProduct.reassoc₅₂ ∘ₗ (δ.lTensor A).rTensor A

/-- Definitional unfolding of `PaperLib.LinearMap.cobracketTensor₃₂`. -/
theorem cobracketTensor₃₂_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₂ δ = PaperLib.TensorProduct.reassoc₅₂ ∘ₗ (δ.lTensor A).rTensor A := by rfl

@[simp, grind =] theorem cobracketTensor₃₂_tmul (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (u₁ u₂ u₃ : A) :
    cobracketTensor₃₂ δ (u₁ ⊗ₜ[R] u₂ ⊗ₜ[R] u₃) =
      PaperLib.TensorProduct.reassoc₅₂ (u₁ ⊗ₜ[R] δ u₂ ⊗ₜ[R] u₃) := by rfl

@[simp] theorem cobracketTensor₃₂_zero :
    cobracketTensor₃₂ (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) = 0 := by ext u₁ u₂ u₃; simp

/-- Third-slot cobracket extension `1 ⊗ 1 ⊗ δ : A^{\otimes 3} →ₗ[R] A^{\otimes 5}`. -/
def cobracketTensor₃₃ (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    A ⊗[R] A ⊗[R] A →ₗ[R] A ⊗[R] A ⊗[R] A ⊗[R] A ⊗[R] A :=
  PaperLib.TensorProduct.reassoc₅₃ ∘ₗ δ.lTensor (A ⊗[R] A)

/-- Definitional unfolding of `PaperLib.LinearMap.cobracketTensor₃₃`. -/
theorem cobracketTensor₃₃_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₃ δ = PaperLib.TensorProduct.reassoc₅₃ ∘ₗ δ.lTensor (A ⊗[R] A) := by rfl

@[simp, grind =] theorem cobracketTensor₃₃_tmul (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (u₁ u₂ u₃ : A) :
    cobracketTensor₃₃ δ (u₁ ⊗ₜ[R] u₂ ⊗ₜ[R] u₃) =
      PaperLib.TensorProduct.reassoc₅₃ ((u₁ ⊗ₜ[R] u₂) ⊗ₜ[R] δ u₃) := by rfl

@[simp] theorem cobracketTensor₃₃_zero :
    cobracketTensor₃₃ (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) = 0 := by ext u₁ u₂ u₃; simp

/-- A linear map `δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` satisfies the *co-Filippov–Jacobi identity* if
`(δ ⊗ 1 ⊗ 1)(δ x) + τ₂₃ τ₁₂((1 ⊗ δ ⊗ 1)(δ x)) + τ₁₃ τ₂₄((1 ⊗ 1 ⊗ δ)(δ x)) = (1 ⊗ 1 ⊗ δ)(δ x)`
holds in `A^{\otimes 5}` for every `x : A`. -/
def IsCoFilippovJacobi (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) : Prop :=
  ∀ x : A, cobracketTensor₃₁ δ (δ x) +
    PaperLib.TensorProduct.tau₅₂₃ (PaperLib.TensorProduct.tau₅₁₂ (cobracketTensor₃₂ δ (δ x))) +
    PaperLib.TensorProduct.tau₅₁₃ (PaperLib.TensorProduct.tau₅₂₄ (cobracketTensor₃₃ δ (δ x))) =
    cobracketTensor₃₃ δ (δ x)

/-- Definitional unfolding of `PaperLib.LinearMap.IsCoFilippovJacobi`. -/
theorem isCoFilippovJacobi_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    IsCoFilippovJacobi δ = (∀ x : A, cobracketTensor₃₁ δ (δ x) +
      PaperLib.TensorProduct.tau₅₂₃ (PaperLib.TensorProduct.tau₅₁₂ (cobracketTensor₃₂ δ (δ x))) +
      PaperLib.TensorProduct.tau₅₁₃ (PaperLib.TensorProduct.tau₅₂₄ (cobracketTensor₃₃ δ (δ x))) =
      cobracketTensor₃₃ δ (δ x)) := by rfl

/-- The zero cobracket satisfies `IsCoFilippovJacobi`. -/
theorem isCoFilippovJacobi_zero : IsCoFilippovJacobi (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  fun _ ↦ by simp

/-- A linear map `δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` defines a *$3$-Lie coalgebra* on `A` if it is both
$3$-Lie coskew and satisfies the co-Filippov–Jacobi identity. -/
def IsThreeLieCoalgebra (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) : Prop :=
  IsThreeLieCoskew δ ∧ IsCoFilippovJacobi δ

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieCoalgebra`. -/
theorem isThreeLieCoalgebra_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    IsThreeLieCoalgebra δ = (IsThreeLieCoskew δ ∧ IsCoFilippovJacobi δ) := by rfl

/-- The zero cobracket `0 : A →ₗ[R] A ⊗[R] A ⊗[R] A` defines a $3$-Lie coalgebra. -/
theorem isThreeLieCoalgebra_zero : IsThreeLieCoalgebra (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  ⟨isThreeLieCoskew_zero, isCoFilippovJacobi_zero⟩

/-- Dual curried `R`-trilinear bracket `δ*` on `Module.Dual R A` induced by `δ`. -/
def dualThreeLieBracket (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  { toFun := fun ξ₁ ↦
      (PaperLib.TensorProduct.evalPair₃ (R := R) (A := A) ξ₁).compr₂ (Module.Dual.transpose δ)
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }

/-- Definitional unfolding of `PaperLib.LinearMap.dualThreeLieBracket`. -/
theorem dualThreeLieBracket_def (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) : dualThreeLieBracket δ =
    { toFun := fun ξ₁ ↦
        (PaperLib.TensorProduct.evalPair₃ (R := R) (A := A) ξ₁).compr₂ (Module.Dual.transpose δ)
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } := by rfl

@[simp, grind =] theorem dualThreeLieBracket_apply (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    dualThreeLieBracket δ ξ₁ ξ₂ ξ₃ x = PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) := by rfl

@[simp, grind =] theorem dualThreeLieBracket_zero :
    dualThreeLieBracket (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) = 0 := by ext; simp

@[simp, grind =] theorem dualThreeLieBracket_add (δ₁ δ₂ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    dualThreeLieBracket (δ₁ + δ₂) = dualThreeLieBracket δ₁ + dualThreeLieBracket δ₂ := by ext; simp

@[simp, grind =] theorem dualThreeLieBracket_neg (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    dualThreeLieBracket (-δ) = -dualThreeLieBracket δ := by ext; simp

@[simp, grind =] theorem dualThreeLieBracket_smul (c : R) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    dualThreeLieBracket (c • δ) = c • dualThreeLieBracket δ := by ext; simp

section ImplicitDelta
variable {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieCoskew`. -/
@[grind =] theorem isThreeLieCoskew_iff :
    IsThreeLieCoskew δ ↔ (∀ x : A, PaperLib.TensorProduct.tau₃₁₂ (δ x) = -δ x) ∧
      (∀ x : A, PaperLib.TensorProduct.tau₃₂₃ (δ x) = -δ x) := by exact Iff.rfl

/-- Swap-negation `τ₁₂ (δ x) = -δ x` of a $3$-Lie coskew map. -/
theorem IsThreeLieCoskew.tau₃₁₂_eq (h : IsThreeLieCoskew δ) (x : A) :
    PaperLib.TensorProduct.tau₃₁₂ (δ x) = -δ x := h.1 x

/-- Swap-negation `τ₂₃ (δ x) = -δ x` of a $3$-Lie coskew map. -/
theorem IsThreeLieCoskew.tau₃₂₃_eq (h : IsThreeLieCoskew δ) (x : A) :
    PaperLib.TensorProduct.tau₃₂₃ (δ x) = -δ x := h.2 x

/-- Cyclic invariance `τ₁₂ (τ₂₃ (δ x)) = δ x` of a $3$-Lie coskew map. -/
theorem IsThreeLieCoskew.tau₃₁₂_tau₃₂₃ (h : IsThreeLieCoskew δ) (x : A) :
    PaperLib.TensorProduct.tau₃₁₂ (PaperLib.TensorProduct.tau₃₂₃ (δ x)) = δ x := by
  rw [h.tau₃₂₃_eq x, map_neg, h.tau₃₁₂_eq x, neg_neg]

/-- Inverse cyclic invariance `τ₂₃ (τ₁₂ (δ x)) = δ x` of a $3$-Lie coskew map. -/
theorem IsThreeLieCoskew.tau₃₂₃_tau₃₁₂ (h : IsThreeLieCoskew δ) (x : A) :
    PaperLib.TensorProduct.tau₃₂₃ (PaperLib.TensorProduct.tau₃₁₂ (δ x)) = δ x := by
  rw [h.tau₃₁₂_eq x, map_neg, h.tau₃₂₃_eq x, neg_neg]

/-- Pairing `evalPair₃` against a $3$-Lie coskew cobracket negates under swapping slots `1 ↔ 2`. -/
theorem IsThreeLieCoskew.evalPair₃_swap₁₂ (h : IsThreeLieCoskew δ)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) =
      -PaperLib.TensorProduct.evalPair₃ ξ₂ ξ₁ ξ₃ (δ x) := by
  rw [← PaperLib.TensorProduct.evalPair₃_tau₃₁₂, h.tau₃₁₂_eq x, map_neg]

/-- Pairing `evalPair₃` against a $3$-Lie coskew cobracket negates under swapping slots `2 ↔ 3`. -/
theorem IsThreeLieCoskew.evalPair₃_swap₂₃ (h : IsThreeLieCoskew δ)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) =
      -PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₃ ξ₂ (δ x) := by
  rw [← PaperLib.TensorProduct.evalPair₃_tau₃₂₃, h.tau₃₂₃_eq x, map_neg]

/-- Cyclic invariance `evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) = evalPair₃ ξ₂ ξ₃ ξ₁ (δ x)` for coskew `δ`. -/
theorem IsThreeLieCoskew.evalPair₃_cyclic (h : IsThreeLieCoskew δ)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) =
      PaperLib.TensorProduct.evalPair₃ ξ₂ ξ₃ ξ₁ (δ x) := by
  rw [h.evalPair₃_swap₁₂ ξ₁ ξ₂ ξ₃ x, h.evalPair₃_swap₂₃ ξ₂ ξ₁ ξ₃ x, neg_neg]

/-- Inverse cyclic invariance of `evalPair₃` for a $3$-Lie coskew cobracket `δ`. -/
theorem IsThreeLieCoskew.evalPair₃_cyclic' (h : IsThreeLieCoskew δ)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) =
      PaperLib.TensorProduct.evalPair₃ ξ₃ ξ₁ ξ₂ (δ x) := by
  rw [h.evalPair₃_cyclic ξ₁ ξ₂ ξ₃ x, h.evalPair₃_cyclic ξ₂ ξ₃ ξ₁ x]

/-- Pairing `evalPair₃` against a $3$-Lie coskew cobracket negates under swapping slots `1 ↔ 3`. -/
theorem IsThreeLieCoskew.evalPair₃_swap₁₃ (h : IsThreeLieCoskew δ)
    (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x) =
      -PaperLib.TensorProduct.evalPair₃ ξ₃ ξ₂ ξ₁ (δ x) := by
  rw [h.evalPair₃_cyclic ξ₁ ξ₂ ξ₃ x, h.evalPair₃_swap₁₂ ξ₂ ξ₃ ξ₁ x]

/-- $3$-Lie coskew maps are closed under scalar multiplication. -/
theorem IsThreeLieCoskew.smul (h : IsThreeLieCoskew δ) (r : R) : IsThreeLieCoskew (r • δ) :=
  ⟨fun x ↦ by simp [h.tau₃₁₂_eq x], fun x ↦ by simp [h.tau₃₂₃_eq x]⟩

/-- $3$-Lie coskew maps are closed under negation. -/
theorem IsThreeLieCoskew.neg (h : IsThreeLieCoskew δ) : IsThreeLieCoskew (-δ) := by
  simpa using h.smul (-1 : R)

/-- Pointwise characterization of `PaperLib.LinearMap.IsCoFilippovJacobi`. -/
@[grind =] theorem isCoFilippovJacobi_iff :
    IsCoFilippovJacobi δ ↔ ∀ x : A, cobracketTensor₃₁ δ (δ x) +
      PaperLib.TensorProduct.tau₅₂₃ (PaperLib.TensorProduct.tau₅₁₂ (cobracketTensor₃₂ δ (δ x))) +
      PaperLib.TensorProduct.tau₅₁₃ (PaperLib.TensorProduct.tau₅₂₄ (cobracketTensor₃₃ δ (δ x))) =
      cobracketTensor₃₃ δ (δ x) := by exact Iff.rfl

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieCoalgebra`. -/
@[grind =] theorem isThreeLieCoalgebra_iff :
    IsThreeLieCoalgebra δ ↔ IsThreeLieCoskew δ ∧ IsCoFilippovJacobi δ := by exact Iff.rfl

/-- Underlying $3$-Lie coskewness of a $3$-Lie coalgebra cobracket. -/
theorem IsThreeLieCoalgebra.isThreeLieCoskew (h : IsThreeLieCoalgebra δ) : IsThreeLieCoskew δ := h.1

/-- Underlying co-Filippov–Jacobi identity of a $3$-Lie coalgebra cobracket. -/
theorem IsThreeLieCoalgebra.isCoFilippovJacobi (h : IsThreeLieCoalgebra δ) :
    IsCoFilippovJacobi δ := h.2

private lemma evalPair₅_cobracketTensor₃₁ (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) :
    PaperLib.TensorProduct.evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ (cobracketTensor₃₁ δ t) =
      PaperLib.TensorProduct.evalPair₃ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₃) ξ₄ ξ₅ t := by
  refine induction_tmul₃' t (fun u₁ u₂ u₃ ↦ ?_) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  simp only [cobracketTensor₃₁_tmul, PaperLib.TensorProduct.evalPair₃_tmul,
    dualThreeLieBracket_apply]
  exact induction_tmul₃' (δ u₁) (fun _ _ _ ↦ rfl) fun _ _ hx hy ↦ by
    simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, hx, hy]

private lemma evalPair₅_tau_cobracketTensor₃₂ (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) : PaperLib.TensorProduct.evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      (PaperLib.TensorProduct.tau₅₂₃ (PaperLib.TensorProduct.tau₅₁₂ (cobracketTensor₃₂ δ t))) =
      PaperLib.TensorProduct.evalPair₃ ξ₃ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₄) ξ₅ t := by
  refine induction_tmul₃' t (fun u₁ u₂ u₃ ↦ ?_) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  simp only [cobracketTensor₃₂_tmul, PaperLib.TensorProduct.evalPair₃_tmul,
    dualThreeLieBracket_apply]
  exact induction_tmul₃' (δ u₂) (fun _ _ _ ↦ by
      simp only [PaperLib.TensorProduct.reassoc₅₂_tmul, PaperLib.TensorProduct.tau₅₁₂_tmul,
        PaperLib.TensorProduct.tau₅₂₃_tmul, PaperLib.TensorProduct.evalPair₅_tmul,
        PaperLib.TensorProduct.evalPair₃_tmul]; ring)
    fun _ _ hx hy ↦ by
      simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add, mul_add,
        add_mul, hx, hy]

private lemma evalPair₅_tau_cobracketTensor₃₃ (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) : PaperLib.TensorProduct.evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅
      (PaperLib.TensorProduct.tau₅₁₃ (PaperLib.TensorProduct.tau₅₂₄ (cobracketTensor₃₃ δ t))) =
      PaperLib.TensorProduct.evalPair₃ ξ₃ ξ₄ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₅) t := by
  refine induction_tmul₃' t (fun u₁ u₂ u₃ ↦ ?_) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  simp only [cobracketTensor₃₃_tmul, PaperLib.TensorProduct.evalPair₃_tmul,
    dualThreeLieBracket_apply]
  exact induction_tmul₃' (δ u₃) (fun _ _ _ ↦ by
      simp only [PaperLib.TensorProduct.reassoc₅₃_tmul, PaperLib.TensorProduct.tau₅₂₄_tmul,
        PaperLib.TensorProduct.tau₅₁₃_tmul, PaperLib.TensorProduct.evalPair₅_tmul,
        PaperLib.TensorProduct.evalPair₃_tmul]; ring)
    fun _ _ hx hy ↦ by
      simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, hx, hy]

private lemma evalPair₅_cobracketTensor₃₃ (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A)
    (t : A ⊗[R] A ⊗[R] A) :
    PaperLib.TensorProduct.evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ (cobracketTensor₃₃ δ t) =
      PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ (dualThreeLieBracket δ ξ₃ ξ₄ ξ₅) t := by
  refine induction_tmul₃' t (fun u₁ u₂ u₃ ↦ ?_) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  simp only [cobracketTensor₃₃_tmul, PaperLib.TensorProduct.evalPair₃_tmul,
    dualThreeLieBracket_apply]
  exact induction_tmul₃' (δ u₃) (fun _ _ _ ↦ by
      simp only [PaperLib.TensorProduct.reassoc₅₃_tmul, PaperLib.TensorProduct.evalPair₅_tmul,
        PaperLib.TensorProduct.evalPair₃_tmul]; ring)
    fun _ _ hx hy ↦ by simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, hx, hy]

private lemma dualThreeLieBracket_filippov_jacobi_of_isCoFilippovJacobi
    (hJ : IsCoFilippovJacobi δ) (ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : Module.Dual R A) :
    dualThreeLieBracket δ ξ₁ ξ₂ (dualThreeLieBracket δ ξ₃ ξ₄ ξ₅) =
      dualThreeLieBracket δ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₃) ξ₄ ξ₅ +
        dualThreeLieBracket δ ξ₃ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₄) ξ₅ +
        dualThreeLieBracket δ ξ₃ ξ₄ (dualThreeLieBracket δ ξ₁ ξ₂ ξ₅) := by
  ext x; have hx := congrArg (PaperLib.TensorProduct.evalPair₅ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅) (hJ x)
  simpa only [map_add, evalPair₅_cobracketTensor₃₁, evalPair₅_tau_cobracketTensor₃₂,
    evalPair₅_tau_cobracketTensor₃₃, evalPair₅_cobracketTensor₃₃,
    _root_.LinearMap.add_apply, dualThreeLieBracket_apply] using hx.symm

/-- Over a free `R`-module `A`, `dualThreeLieBracket δ` is a $3$-Lie bracket on `Module.Dual R A`
iff `dualThreeLieBracket δ` is skew-trilinear and `δ` satisfies `IsCoFilippovJacobi`. -/
theorem isThreeLieBracket_dualThreeLieBracket_iff [Module.Free R A] :
    IsThreeLieBracket (dualThreeLieBracket δ) ↔
      IsSkewTrilinear (dualThreeLieBracket δ) ∧ IsCoFilippovJacobi δ := by
  rw [isThreeLieBracket_iff]
  refine and_congr_right fun _ ↦
    ⟨fun hJ x ↦ PaperLib.TensorProduct.ext_of_evalPair₅ fun ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ↦ ?_,
      dualThreeLieBracket_filippov_jacobi_of_isCoFilippovJacobi⟩
  have hx := DFunLike.congr_fun (hJ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅) x
  simpa only [map_add, evalPair₅_cobracketTensor₃₁, evalPair₅_tau_cobracketTensor₃₂,
    evalPair₅_tau_cobracketTensor₃₃, evalPair₅_cobracketTensor₃₃,
    _root_.LinearMap.add_apply, dualThreeLieBracket_apply] using hx.symm

/-- Over a free `R`-module `A`, for any `δDual` satisfying
`δDual ξ₁ ξ₂ ξ₃ x = PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x)`, `δDual` is a $3$-Lie
bracket iff `δDual` is skew-trilinear and `δ` satisfies `IsCoFilippovJacobi`. -/
theorem isThreeLieBracket_of_dual_iff [Module.Free R A]
    {δDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hδDual : ∀ (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A),
      δDual ξ₁ ξ₂ ξ₃ x = PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x)) :
    IsThreeLieBracket δDual ↔ IsSkewTrilinear δDual ∧ IsCoFilippovJacobi δ := by
  have heq : δDual = dualThreeLieBracket δ := by ext ξ₁ ξ₂ ξ₃ x; exact hδDual ξ₁ ξ₂ ξ₃ x
  rw [heq, isThreeLieBracket_dualThreeLieBracket_iff]

/-- Over a free `R`-module `A`, if `dualThreeLieBracket δ` is a $3$-Lie bracket on
`Module.Dual R A`, then `(A, δ)` is a $3$-Lie coalgebra. -/
theorem IsThreeLieBracket.isThreeLieCoalgebra_of_dual [Module.Free R A]
    (h : IsThreeLieBracket (dualThreeLieBracket δ)) : IsThreeLieCoalgebra δ := by
  obtain ⟨hskew, hJ⟩ := isThreeLieBracket_dualThreeLieBracket_iff.mp h
  refine ⟨⟨fun x ↦ PaperLib.TensorProduct.ext_of_evalPair₃ fun ξ₁ ξ₂ ξ₃ ↦ ?_,
    fun x ↦ PaperLib.TensorProduct.ext_of_evalPair₃ fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩, hJ⟩
  · rw [PaperLib.TensorProduct.evalPair₃_tau₃₁₂, map_neg, ← dualThreeLieBracket_apply,
      ← dualThreeLieBracket_apply, hskew.skew₁₂ ξ₂ ξ₁ ξ₃, _root_.LinearMap.neg_apply]
  · rw [PaperLib.TensorProduct.evalPair₃_tau₃₂₃, map_neg, ← dualThreeLieBracket_apply,
      ← dualThreeLieBracket_apply, hskew.skew₂₃ ξ₁ ξ₃ ξ₂, _root_.LinearMap.neg_apply]

/-- When `Module.Dual R A` is `2`-torsion-free, every $3$-Lie coalgebra `(A, δ)` induces a $3$-Lie
bracket `dualThreeLieBracket δ` on `Module.Dual R A`. -/
theorem IsThreeLieCoalgebra.isThreeLieBracket_dualThreeLieBracket
    [NoZeroSMulDivisors ℕ (Module.Dual R A)] (h : IsThreeLieCoalgebra δ) :
    IsThreeLieBracket (dualThreeLieBracket δ) := by
  refine isThreeLieBracket_iff.mpr
    ⟨isSkewTrilinear_iff_swap.mpr ⟨fun ξ₁ ξ₂ ξ₃ ↦ ?_, fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩,
      dualThreeLieBracket_filippov_jacobi_of_isCoFilippovJacobi h.isCoFilippovJacobi⟩
  · ext x; exact h.isThreeLieCoskew.evalPair₃_swap₁₂ ξ₁ ξ₂ ξ₃ x
  · ext x; exact h.isThreeLieCoskew.evalPair₃_swap₂₃ ξ₁ ξ₂ ξ₃ x

/-- Over a free `R`-module `A` with `2`-torsion-free dual `Module.Dual R A`, `(A, δ)` is a $3$-Lie
coalgebra if and only if `dualThreeLieBracket δ` is a $3$-Lie bracket on `Module.Dual R A`. -/
theorem isThreeLieCoalgebra_iff_dualThreeLieBracket
    [Module.Free R A] [NoZeroSMulDivisors ℕ (Module.Dual R A)] :
    IsThreeLieCoalgebra δ ↔ IsThreeLieBracket (dualThreeLieBracket δ) :=
  ⟨IsThreeLieCoalgebra.isThreeLieBracket_dualThreeLieBracket,
    IsThreeLieBracket.isThreeLieCoalgebra_of_dual⟩

/-- Over a free `R`-module `A` with `2`-torsion-free dual, for any `δDual` satisfying
`δDual ξ₁ ξ₂ ξ₃ x = PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x)`, `(A, δ)` is a $3$-Lie
coalgebra iff `δDual` is a $3$-Lie bracket. -/
theorem isThreeLieCoalgebra_iff_of_dual [Module.Free R A] [NoZeroSMulDivisors ℕ (Module.Dual R A)]
    {δDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hδDual : ∀ (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x : A),
      δDual ξ₁ ξ₂ ξ₃ x = PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃ (δ x)) :
    IsThreeLieCoalgebra δ ↔ IsThreeLieBracket δDual := by
  have heq : δDual = dualThreeLieBracket δ := by ext ξ₁ ξ₂ ξ₃ x; exact hδDual ξ₁ ξ₂ ξ₃ x
  rw [heq, isThreeLieCoalgebra_iff_dualThreeLieBracket]
end ImplicitDelta
end ThreeLieCoalgebra
end PaperLib.LinearMap
