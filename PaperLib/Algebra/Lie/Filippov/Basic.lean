module

public import PaperLib.RingTheory.Poisson.Polynomial.Jacobian

/-!
# Filippov $n$-Lie and $3$-Lie Algebras, Kasymov Representations, and Nambu–Jacobian Brackets

Coordinate-free theory of Filippov $n$-Lie and $3$-Lie brackets, Kasymov representations,
contragredient duals, semi-direct products, and polynomial/nilpotent realizations over any
commutative ring `R`:
1. **Filippov $n$-Lie brackets** (`PaperLib.MultilinearMap.IsNLieBracket`) via `Fin.snoc`, swap
   skew-symmetry (`map_swap`), and scalar/negation closure.
2. **Curried $3$-Lie brackets** (`PaperLib.LinearMap.IsSkewTrilinear`,
   `PaperLib.LinearMap.IsThreeLieBracket`), characteristic-free left Filippov–Jacobi
   (`filippov_jacobi_left`), multilinear bridge (`PaperLib.LinearMap.toMultilinearThree`), direct
   sums (`PaperLib.LinearMap.prodThreeLieBracket`), and derivations
   (`PaperLib.LinearMap.IsThreeLieDerivation`, `PaperLib.LinearMap.threeLieAd`).
3. **Kasymov representations, duals & semi-direct products** (`PaperLib.LinearMap.IsThreeLieRep`,
   `reverse_cyclic_comp`, `PaperLib.LinearMap.threeLieDualRep`,
   `PaperLib.LinearMap.threeLieCoadjoint`, `PaperLib.LinearMap.semidirectThreeLie`,
   `PaperLib.LinearMap.isThreeLieBracket_semidirectThreeLie_iff`).
4. **Nambu–Jacobian & $4$-dimensional witnesses** (`PaperLib.MvPolynomial.nambuJacobianThreeLie`,
   `PaperLib.LinearMap.heisenbergThreeLie`, `PaperLib.LinearMap.nonJacobiSkewTrilinear`).

## Main definitions

- `PaperLib.MultilinearMap.IsNLieBracket`: Filippov $(m + 1)$-Lie bracket on a multilinear map.
- `PaperLib.LinearMap.IsSkewTrilinear`, `PaperLib.LinearMap.IsThreeLieBracket`: curried
  skew-trilinear maps and Filippov $3$-Lie brackets.
- `PaperLib.LinearMap.toMultilinearThree`: canonical `R`-linear equivalence between curried
  trilinear maps and `3`-ary multilinear maps.
- `PaperLib.LinearMap.prodThreeLieBracket`: componentwise direct-sum trilinear bracket on
  `A₁ × A₂`.
- `PaperLib.LinearMap.IsThreeLieDerivation`, `PaperLib.LinearMap.threeLieAd`: $3$-Lie derivations
  and fundamental adjoint operators.
- `PaperLib.LinearMap.IsThreeLieRep`, `PaperLib.LinearMap.threeLieDualRep`,
  `PaperLib.LinearMap.threeLieCoadjoint`, `PaperLib.LinearMap.semidirectThreeLie`: Kasymov
  representations, contragredient duals, coadjoint actions, and semi-direct product brackets.
- `PaperLib.MvPolynomial.nambuJacobianThreeLie`, `PaperLib.LinearMap.finFourMinorThree`,
  `PaperLib.LinearMap.heisenbergThreeLie`, `PaperLib.LinearMap.nonJacobiSkewTrilinear`:
  Nambu–Jacobian polynomial bracket and $4$-dimensional concrete witnesses.

## Main results

- `PaperLib.MultilinearMap.IsNLieBracket.map_swap`: swap skew-symmetry for Filippov $n$-Lie
  brackets.
- `PaperLib.LinearMap.isSkewTrilinear_iff_swap_of_two_torsion_free`,
  `PaperLib.LinearMap.isSkewTrilinear_iff_swap`: equivalence of alternating and swap skew-symmetry
  without $2$-torsion.
- `PaperLib.LinearMap.IsThreeLieBracket.filippov_jacobi_left`: characteristic-free left cyclic
  Filippov–Jacobi identity.
- `PaperLib.LinearMap.isNLieBracket_toMultilinearThree_iff`,
  `PaperLib.LinearMap.isThreeLieBracket_prodThreeLieBracket_iff`: multilinear bridge and direct-sum
  characterization of $3$-Lie brackets.
- `PaperLib.LinearMap.IsThreeLieRep.reverse_cyclic_comp`,
  `PaperLib.LinearMap.IsThreeLieRep.dual`,
  `PaperLib.LinearMap.IsThreeLieBracket.isThreeLieRep_threeLieAd`,
  `PaperLib.LinearMap.IsThreeLieBracket.isThreeLieRep_threeLieCoadjoint`,
  `PaperLib.LinearMap.isThreeLieBracket_semidirectThreeLie_iff`: contragredient duality, adjoint
  and coadjoint representations, and semi-direct product characterization.
- `PaperLib.MvPolynomial.isThreeLieBracket_nambuJacobianThreeLie`,
  `PaperLib.LinearMap.isThreeLieBracket_heisenbergThreeLie`,
  `PaperLib.LinearMap.span_range_heisenbergThreeLie_eq_span_single_zero`,
  `PaperLib.LinearMap.not_isThreeLieBracket_nonJacobiSkewTrilinear`: Takhtajan's theorem on the
  $3$-variable Nambu–Jacobian bracket, nilpotent Heisenberg $3$-Lie algebra, and sharpness witness.

## References

- V. T. Filippov, *n-Lie algebras*, Siberian Math. J. **26** (1985), no. 6, 879–891,
  DOI `10.1007/bf00969110`.
- Sh. M. Kasymov, *Theory of n-Lie algebras*, Algebra and Logic **26** (1987), no. 3, 155–166,
  DOI `10.1007/bf02009328`.
- J. A. de Azcárraga and J. M. Izquierdo, *n-ary algebras: a review with applications*, J. Phys. A:
  Math. Theor. **43** (2010), no. 29, 293001, DOI `10.1088/1751-8113/43/29/293001`.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  ISBN `0-387-90053-5`, DOI `10.1007/978-1-4612-6398-2`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer, 2012,
  ISBN `978-3-642-30361-6`, DOI `10.1007/978-3-642-30362-3`.
-/

public section

namespace PaperLib.MultilinearMap

/-! ### 1. Filippov $n$-Lie Brackets on Multilinear Maps -/

section NLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {m : ℕ}

/-- A multilinear map `B : (Fin (m + 1) → A) →ₘₗ[R] A` is a Filippov
`((m + 1))`-Lie bracket if it is alternating (`B v = 0` whenever two distinct coordinates coincide)
and satisfies `B (Fin.snoc x (B y)) = ∑ i, B (Function.update y i (B (Fin.snoc x (y i))))`. -/
def IsNLieBracket (B : (Fin (m + 1) → A) →ₘₗ[R] A) : Prop :=
  (∀ (v : Fin (m + 1) → A) (i j : Fin (m + 1)), i ≠ j → v i = v j → B v = 0) ∧
    (∀ (x : Fin m → A) (y : Fin (m + 1) → A),
      B (Fin.snoc x (B y)) = ∑ i : Fin (m + 1), B (Function.update y i (B (Fin.snoc x (y i)))))

/-- Definitional unfolding of `PaperLib.MultilinearMap.IsNLieBracket`. -/
theorem isNLieBracket_def (B : (Fin (m + 1) → A) →ₘₗ[R] A) :
    IsNLieBracket B = ((∀ v i j, i ≠ j → v i = v j → B v = 0) ∧ ∀ x y,
      B (Fin.snoc x (B y)) = ∑ i, B (Function.update y i (B (Fin.snoc x (y i))))) := by rfl

/-- The zero `(m + 1)`-multilinear map is an `n`-Lie bracket. -/
theorem isNLieBracket_zero : IsNLieBracket (0 : (Fin (m + 1) → A) →ₘₗ[R] A) :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩

section ImplicitB
variable {B : (Fin (m + 1) → A) →ₘₗ[R] A}

/-- Pointwise characterization of `PaperLib.MultilinearMap.IsNLieBracket`. -/
@[grind =] theorem isNLieBracket_iff :
    IsNLieBracket B ↔ (∀ v i j, i ≠ j → v i = v j → B v = 0) ∧ ∀ x y,
      B (Fin.snoc x (B y)) = ∑ i, B (Function.update y i (B (Fin.snoc x (y i)))) := Iff.rfl

/-- Alternating vanishing of an `n`-Lie bracket on tuples with repeated distinct entries. -/
theorem IsNLieBracket.map_eq_zero_of_eq (hB : IsNLieBracket B) {v : Fin (m + 1) → A}
    {i j : Fin (m + 1)} (hij : i ≠ j) (hv : v i = v j) : B v = 0 := hB.1 v i j hij hv

/-- The Filippov–Jacobi identity for an `n`-Lie bracket. -/
theorem IsNLieBracket.filippov_jacobi (hB : IsNLieBracket B) (x : Fin m → A)
    (y : Fin (m + 1) → A) :
    B (Fin.snoc x (B y)) = ∑ i, B (Function.update y i (B (Fin.snoc x (y i)))) := hB.2 x y

private def toAlternatingMapOfNLie (hB : IsNLieBracket B) : A [⋀^Fin (m + 1)]→ₗ[R] A :=
  { B with map_eq_zero_of_eq' := fun _ _ _ hv hij ↦ hB.map_eq_zero_of_eq hij hv }

/-- Swap skew-symmetry of an `n`-Lie bracket under transposing distinct coordinates. -/
theorem IsNLieBracket.map_swap (hB : IsNLieBracket B) (v : Fin (m + 1) → A)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    B (v ∘ Equiv.swap i j) = -B v := (toAlternatingMapOfNLie hB).map_swap v hij

/-- Scalar multiples of an `n`-Lie bracket remain `n`-Lie brackets. -/
theorem IsNLieBracket.smul (hB : IsNLieBracket B) (r : R) : IsNLieBracket (r • B) := by
  refine ⟨fun v i j hij hv ↦ by simp [hB.map_eq_zero_of_eq hij hv], fun x y ↦ ?_⟩
  let u : Fin (m + 1) → A := Fin.snoc x (B y)
  have hsnoc : (Fin.snoc x (r • B y) : Fin (m + 1) → A) =
      Function.update u (Fin.last m) (r • B y) := by
    ext k; exact Fin.lastCases (by simp [u]) (fun i ↦ by simp [u, Fin.castSucc_ne_last]) k
  have hu : Function.update u (Fin.last m) (B y) = u :=
    Function.update_eq_self_iff.mpr (Fin.snoc_last (α := fun _ ↦ A) (B y) x).symm
  simp only [smul_apply]
  rw [hsnoc, B.map_update_smul, hu, hB.filippov_jacobi x y, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [B.map_update_smul]

/-- Negation of an `n`-Lie bracket is an `n`-Lie bracket. -/
theorem IsNLieBracket.neg (hB : IsNLieBracket B) : IsNLieBracket (-B) := by
  simpa using hB.smul (-1 : R)
end ImplicitB
end NLie
end PaperLib.MultilinearMap

namespace PaperLib.LinearMap

open _root_.LinearMap (mk₂ mk₂_apply)

/-! ### 2. Skew-Trilinear Maps, Curried $3$-Lie Brackets, Multilinear Bridge, and Derivations -/

section Vec3Helpers
variable {α : Type*}
private lemma vec3_eq_update₀ (x' x y z : α) :
    (![x', y, z] : Fin 3 → α) = Function.update (![x, y, z] : Fin 3 → α) 0 x' := by
  ext ⟨_ | _ | _ | k, hk⟩ <;> simp [Function.update]

private lemma vec3_eq_update₁ (x y' y z : α) :
    (![x, y', z] : Fin 3 → α) = Function.update (![x, y, z] : Fin 3 → α) 1 y' := by
  ext ⟨_ | _ | _ | k, hk⟩ <;> simp [Function.update]

private lemma vec3_eq_update₂ (x y z' z : α) :
    (![x, y, z'] : Fin 3 → α) = Function.update (![x, y, z] : Fin 3 → α) 2 z' := by
  ext ⟨_ | _ | _ | k, hk⟩ <;> simp [Function.update]; omega
end Vec3Helpers

section SkewAndThreeLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A curried `R`-trilinear map `B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A` is *skew-trilinear* (alternating)
if `B x x y = 0` and `B x y y = 0` for all `x, y : A`. -/
def IsSkewTrilinear (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, B x x y = 0) ∧ (∀ x y : A, B x y y = 0)

/-- Definitional unfolding of `PaperLib.LinearMap.IsSkewTrilinear`. -/
theorem isSkewTrilinear_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsSkewTrilinear B = ((∀ x y : A, B x x y = 0) ∧ (∀ x y : A, B x y y = 0)) := by rfl

/-- The zero trilinear map is skew-trilinear. -/
theorem isSkewTrilinear_zero : IsSkewTrilinear (0 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A curried `R`-trilinear map `B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A` is a *Filippov $3$-Lie bracket*
if it is skew-trilinear and satisfies the Filippov–Jacobi identity
`B x₁ x₂ (B x₃ x₄ x₅) = B (B x₁ x₂ x₃) x₄ x₅ + B x₃ (B x₁ x₂ x₄) x₅ + B x₃ x₄ (B x₁ x₂ x₅)`. -/
def IsThreeLieBracket (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsSkewTrilinear B ∧ ∀ x₁ x₂ x₃ x₄ x₅ : A,
    B x₁ x₂ (B x₃ x₄ x₅) = B (B x₁ x₂ x₃) x₄ x₅ + B x₃ (B x₁ x₂ x₄) x₅ + B x₃ x₄ (B x₁ x₂ x₅)

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieBracket`. -/
theorem isThreeLieBracket_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsThreeLieBracket B = (IsSkewTrilinear B ∧ ∀ x₁ x₂ x₃ x₄ x₅ : A, B x₁ x₂ (B x₃ x₄ x₅) =
      B (B x₁ x₂ x₃) x₄ x₅ + B x₃ (B x₁ x₂ x₄) x₅ + B x₃ x₄ (B x₁ x₂ x₅)) := by rfl

/-- The zero curried `R`-trilinear map is a $3$-Lie bracket. -/
theorem isThreeLieBracket_zero : IsThreeLieBracket (0 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :=
  ⟨isSkewTrilinear_zero, fun _ _ _ _ _ ↦ by simp⟩

section ImplicitB
variable {B B₁ B₂ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}

/-- Pointwise characterization of `PaperLib.LinearMap.IsSkewTrilinear`. -/
@[grind =] theorem isSkewTrilinear_iff :
    IsSkewTrilinear B ↔ (∀ x y : A, B x x y = 0) ∧ (∀ x y : A, B x y y = 0) := Iff.rfl

/-- Vanishing `B x x y = 0` in the first two slots of a skew-trilinear map. -/
theorem IsSkewTrilinear.apply_self₁₂ (hB : IsSkewTrilinear B) (x y : A) : B x x y = 0 := hB.1 x y

/-- Vanishing `B x y y = 0` in the last two slots of a skew-trilinear map. -/
theorem IsSkewTrilinear.apply_self₂₃ (hB : IsSkewTrilinear B) (x y : A) : B x y y = 0 := hB.2 x y

/-- Skew-symmetry `B x y z = -B y x z` in the first two arguments of a skew-trilinear map. -/
theorem IsSkewTrilinear.skew₁₂ (hB : IsSkewTrilinear B) (x y z : A) : B x y z = -B y x z := by
  have h := hB.apply_self₁₂ (x + y) z
  simp only [map_add, _root_.LinearMap.add_apply, hB.apply_self₁₂, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Skew-symmetry `B x y z = -B x z y` in the last two arguments of a skew-trilinear map. -/
theorem IsSkewTrilinear.skew₂₃ (hB : IsSkewTrilinear B) (x y z : A) : B x y z = -B x z y := by
  have h := hB.apply_self₂₃ x (y + z)
  simp only [map_add, _root_.LinearMap.add_apply, hB.apply_self₂₃, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Cyclic invariance `B x y z = B y z x` of a skew-trilinear map. -/
theorem IsSkewTrilinear.cyclic (hB : IsSkewTrilinear B) (x y z : A) : B x y z = B y z x := by
  rw [hB.skew₁₂ x y z, hB.skew₂₃ y x z, neg_neg]

/-- Inverse cyclic invariance `B x y z = B z x y` of a skew-trilinear map. -/
theorem IsSkewTrilinear.cyclic' (hB : IsSkewTrilinear B) (x y z : A) : B x y z = B z x y := by
  rw [hB.cyclic x y z, hB.cyclic y z x]

/-- Characteristic-free vanishing `B x y x = 0` in the outer slots of a skew-trilinear map. -/
theorem IsSkewTrilinear.apply_self₁₃ (hB : IsSkewTrilinear B) (x y : A) : B x y x = 0 := by
  rw [hB.cyclic x y x, hB.apply_self₂₃]

/-- Skew-symmetry `B x y z = -B z y x` in the outer arguments of a skew-trilinear map. -/
theorem IsSkewTrilinear.skew₁₃ (hB : IsSkewTrilinear B) (x y z : A) : B x y z = -B z y x := by
  rw [hB.cyclic x y z, hB.skew₁₂ y z x]

/-- Skew-trilinear maps are closed under addition. -/
theorem IsSkewTrilinear.add (h₁ : IsSkewTrilinear B₁) (h₂ : IsSkewTrilinear B₂) :
    IsSkewTrilinear (B₁ + B₂) :=
  ⟨fun x y ↦ by simp [h₁.apply_self₁₂ x y, h₂.apply_self₁₂ x y],
    fun x y ↦ by simp [h₁.apply_self₂₃ x y, h₂.apply_self₂₃ x y]⟩

/-- Skew-trilinear maps are closed under negation. -/
theorem IsSkewTrilinear.neg (hB : IsSkewTrilinear B) : IsSkewTrilinear (-B) :=
  ⟨fun x y ↦ by simp [hB.apply_self₁₂ x y], fun x y ↦ by simp [hB.apply_self₂₃ x y]⟩

/-- Skew-trilinear maps are closed under subtraction. -/
theorem IsSkewTrilinear.sub (h₁ : IsSkewTrilinear B₁) (h₂ : IsSkewTrilinear B₂) :
    IsSkewTrilinear (B₁ - B₂) := sub_eq_add_neg B₁ B₂ ▸ h₁.add h₂.neg

/-- Skew-trilinear maps are closed under scalar multiplication. -/
theorem IsSkewTrilinear.smul (hB : IsSkewTrilinear B) (r : R) : IsSkewTrilinear (r • B) :=
  ⟨fun x y ↦ by simp [hB.apply_self₁₂ x y], fun x y ↦ by simp [hB.apply_self₂₃ x y]⟩

/-- On any `2`-torsion-free module (`∀ u : A, (2 : ℕ) • u = 0 → u = 0`), `IsSkewTrilinear` is
equivalent to swap skew-symmetry in the first two and last two arguments. -/
theorem isSkewTrilinear_iff_swap_of_two_torsion_free (h2 : ∀ u : A, (2 : ℕ) • u = 0 → u = 0) :
    IsSkewTrilinear B ↔
      (∀ x y z : A, B x y z = -B y x z) ∧ (∀ x y z : A, B x y z = -B x z y) := by
  refine ⟨fun hB ↦ ⟨hB.skew₁₂, hB.skew₂₃⟩, fun ⟨h₁₂, h₂₃⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · exact h2 (B x x y) ((two_nsmul (B x x y)).trans (eq_neg_iff_add_eq_zero.mp (h₁₂ x x y)))
  · exact h2 (B x y y) ((two_nsmul (B x y y)).trans (eq_neg_iff_add_eq_zero.mp (h₂₃ x y y)))

/-- On a torsion-free module (`[NoZeroSMulDivisors ℕ A]`), `IsSkewTrilinear` is equivalent to
swap skew-symmetry in the first two and last two arguments. -/
theorem isSkewTrilinear_iff_swap [NoZeroSMulDivisors ℕ A] :
    IsSkewTrilinear B ↔
      (∀ x y z : A, B x y z = -B y x z) ∧ (∀ x y z : A, B x y z = -B x z y) :=
  isSkewTrilinear_iff_swap_of_two_torsion_free fun _ hu ↦
    (smul_eq_zero.mp hu).resolve_left (by decide)

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieBracket`. -/
@[grind =] theorem isThreeLieBracket_iff :
    IsThreeLieBracket B ↔ IsSkewTrilinear B ∧ ∀ x₁ x₂ x₃ x₄ x₅ : A, B x₁ x₂ (B x₃ x₄ x₅) =
      B (B x₁ x₂ x₃) x₄ x₅ + B x₃ (B x₁ x₂ x₄) x₅ + B x₃ x₄ (B x₁ x₂ x₅) := Iff.rfl

/-- Underlying skew-trilinearity of a $3$-Lie bracket. -/
theorem IsThreeLieBracket.isSkewTrilinear (hB : IsThreeLieBracket B) : IsSkewTrilinear B := hB.1

/-- Right Filippov–Jacobi identity for a $3$-Lie bracket. -/
theorem IsThreeLieBracket.filippov_jacobi (hB : IsThreeLieBracket B) (x₁ x₂ x₃ x₄ x₅ : A) :
    B x₁ x₂ (B x₃ x₄ x₅) = B (B x₁ x₂ x₃) x₄ x₅ + B x₃ (B x₁ x₂ x₄) x₅ + B x₃ x₄ (B x₁ x₂ x₅) :=
  hB.2 x₁ x₂ x₃ x₄ x₅

/-- Characteristic-free left cyclic Filippov–Jacobi identity:
`B (B x₁ x₂ x₃) x₄ x₅ = B x₁ x₂ (B x₃ x₄ x₅) + B x₂ x₃ (B x₁ x₄ x₅) + B x₃ x₁ (B x₂ x₄ x₅)`. -/
theorem IsThreeLieBracket.filippov_jacobi_left (hB : IsThreeLieBracket B) (x₁ x₂ x₃ x₄ x₅ : A) :
    B (B x₁ x₂ x₃) x₄ x₅ =
      B x₁ x₂ (B x₃ x₄ x₅) + B x₂ x₃ (B x₁ x₄ x₅) + B x₃ x₁ (B x₂ x₄ x₅) := by
  have hs := hB.isSkewTrilinear
  calc
    B (B x₁ x₂ x₃) x₄ x₅ = B x₄ x₅ (B x₁ x₂ x₃) := hs.cyclic (B x₁ x₂ x₃) x₄ x₅
    _ = B (B x₄ x₅ x₁) x₂ x₃ + B x₁ (B x₄ x₅ x₂) x₃ + B x₁ x₂ (B x₄ x₅ x₃) :=
        hB.filippov_jacobi x₄ x₅ x₁ x₂ x₃
    _ = B x₂ x₃ (B x₁ x₄ x₅) + B x₃ x₁ (B x₂ x₄ x₅) + B x₁ x₂ (B x₃ x₄ x₅) := by
        rw [hs.cyclic (B x₄ x₅ x₁) x₂ x₃, hs.cyclic' x₄ x₅ x₁,
          hs.cyclic' x₁ (B x₄ x₅ x₂) x₃, hs.cyclic' x₄ x₅ x₂, hs.cyclic' x₄ x₅ x₃]
    _ = B x₁ x₂ (B x₃ x₄ x₅) + B x₂ x₃ (B x₁ x₄ x₅) + B x₃ x₁ (B x₂ x₄ x₅) := by abel

/-- Scalar multiples of a $3$-Lie bracket remain $3$-Lie brackets. -/
theorem IsThreeLieBracket.smul (hB : IsThreeLieBracket B) (r : R) :
    IsThreeLieBracket (r • B) := by
  refine ⟨hB.1.smul r, fun x₁ x₂ x₃ x₄ x₅ ↦ ?_⟩
  simp only [_root_.LinearMap.smul_apply, map_smul]
  rw [hB.filippov_jacobi x₁ x₂ x₃ x₄ x₅, smul_add, smul_add, smul_add, smul_add]

/-- Negation of a $3$-Lie bracket is a $3$-Lie bracket. -/
theorem IsThreeLieBracket.neg (hB : IsThreeLieBracket B) : IsThreeLieBracket (-B) := by
  simpa using hB.smul (-1 : R)
end ImplicitB

/-- Canonical `R`-linear equivalence between curried `R`-trilinear maps
`A →ₗ[R] A →ₗ[R] A →ₗ[R] A` and `3`-ary multilinear maps
`(Fin 3 → A) →ₘₗ[R] A`. -/
def toMultilinearThree :
    (A →ₗ[R] A →ₗ[R] A →ₗ[R] A) ≃ₗ[R] ((Fin 3 → A) →ₘₗ[R] A) where
  toFun B :=
    { toFun := fun v ↦ B (v 0) (v 1) (v 2)
      map_update_add' := fun v ⟨i, hi⟩ x y ↦ by
        match i, hi with
        | 0, h0 =>
          rw [show (⟨0, h0⟩ : Fin 3) = 0 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (2 : Fin 3) ≠ 0),
            map_add, _root_.LinearMap.add_apply]
        | 1, h1 =>
          rw [show (⟨1, h1⟩ : Fin 3) = 1 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (2 : Fin 3) ≠ 1),
            map_add, _root_.LinearMap.add_apply]
        | 2, h2 =>
          rw [show (⟨2, h2⟩ : Fin 3) = 2 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (1 : Fin 3) ≠ 2), map_add]
      map_update_smul' := fun v ⟨i, hi⟩ c x ↦ by
        match i, hi with
        | 0, h0 =>
          rw [show (⟨0, h0⟩ : Fin 3) = 0 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (2 : Fin 3) ≠ 0),
            map_smul, _root_.LinearMap.smul_apply, RingHom.id_apply]
        | 1, h1 =>
          rw [show (⟨1, h1⟩ : Fin 3) = 1 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (2 : Fin 3) ≠ 1),
            map_smul, _root_.LinearMap.smul_apply, RingHom.id_apply]
        | 2, h2 =>
          rw [show (⟨2, h2⟩ : Fin 3) = 2 from rfl]
          simp only [Function.update_self,
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (fun h ↦ nomatch Fin.val_eq_of_eq h : (1 : Fin 3) ≠ 2),
            map_smul, RingHom.id_apply] }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun M :=
    { toFun := fun x ↦ mk₂ R (fun y z ↦ M ![x, y, z])
        (fun y₁ y₂ z ↦ by rw [vec3_eq_update₁ x (y₁ + y₂) y₁ z, M.map_update_add,
          ← vec3_eq_update₁, ← vec3_eq_update₁])
        (fun c y z ↦ by rw [vec3_eq_update₁ x (c • y) y z, M.map_update_smul, RingHom.id_apply,
          ← vec3_eq_update₁])
        (fun y z₁ z₂ ↦ by rw [vec3_eq_update₂ x y (z₁ + z₂) z₁, M.map_update_add,
          ← vec3_eq_update₂, ← vec3_eq_update₂])
        (fun c y z ↦ by rw [vec3_eq_update₂ x y (c • z) z, M.map_update_smul, RingHom.id_apply,
          ← vec3_eq_update₂])
      map_add' := fun x₁ x₂ ↦ _root_.LinearMap.ext fun y ↦ _root_.LinearMap.ext fun z ↦ by
        simp only [_root_.LinearMap.add_apply, mk₂_apply]
        rw [vec3_eq_update₀ (x₁ + x₂) x₁ y z, M.map_update_add, ← vec3_eq_update₀,
          ← vec3_eq_update₀]
      map_smul' := fun c x ↦ _root_.LinearMap.ext fun y ↦ _root_.LinearMap.ext fun z ↦ by
        simp only [RingHom.id_apply, _root_.LinearMap.smul_apply, mk₂_apply]
        rw [vec3_eq_update₀ (c • x) x y z, M.map_update_smul, RingHom.id_apply,
          ← vec3_eq_update₀] }
  left_inv _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    _root_.LinearMap.ext fun _ ↦ rfl
  right_inv M := _root_.MultilinearMap.ext fun v ↦ congrArg M <| funext fun ⟨i, hi⟩ ↦ by
    match i, hi with | 0, _ | 1, _ | 2, _ => rfl

@[simp, grind =] theorem toMultilinearThree_apply
    (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (v : Fin 3 → A) :
    toMultilinearThree B v = B (v 0) (v 1) (v 2) := by rfl

@[simp, grind =] theorem toMultilinearThree_symm_apply
    (M : (Fin 3 → A) →ₘₗ[R] A) (x y z : A) :
    toMultilinearThree.symm M x y z = M ![x, y, z] := by rfl

/-- Skew-trilinearity of `B` is equivalent to the alternating property of `toMultilinearThree B`. -/
theorem isSkewTrilinear_iff_alternating_toMultilinearThree {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} :
    IsSkewTrilinear B ↔ ∀ v i j, i ≠ j → v i = v j → toMultilinearThree B v = 0 := by
  refine ⟨fun hB v i j hij hv ↦ ?_, fun h ↦
    ⟨fun x y ↦ h ![x, x, y] 0 1 (by decide) rfl, fun x y ↦ h ![x, y, y] 1 2 (by decide) rfl⟩⟩
  rw [toMultilinearThree_apply]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp at hv; rw [hv]; exact hB.apply_self₁₂ _ _
  · dsimp at hv; rw [hv]; exact hB.apply_self₁₃ _ _
  · dsimp at hv; rw [hv]; exact hB.apply_self₁₂ _ _
  · exact absurd rfl hij
  · dsimp at hv; rw [hv]; exact hB.apply_self₂₃ _ _
  · dsimp at hv; rw [← hv]; exact hB.apply_self₁₃ _ _
  · dsimp at hv; rw [← hv]; exact hB.apply_self₂₃ _ _
  · exact absurd rfl hij

/-- Equivalence between `PaperLib.MultilinearMap.IsNLieBracket (toMultilinearThree B)` and
`IsThreeLieBracket B`. -/
@[grind =] theorem isNLieBracket_toMultilinearThree_iff {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} :
    PaperLib.MultilinearMap.IsNLieBracket (toMultilinearThree B) ↔ IsThreeLieBracket B := by
  rw [PaperLib.MultilinearMap.isNLieBracket_iff, isThreeLieBracket_iff,
    ← isSkewTrilinear_iff_alternating_toMultilinearThree]
  refine and_congr_right fun _ ↦ ⟨fun h x₁ x₂ x₃ x₄ x₅ ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h ![x₁, x₂] ![x₃, x₄, x₅]
    rw [Fin.sum_univ_three] at hxy
    have hsnoc : ∀ a : A, toMultilinearThree B (Fin.snoc ![x₁, x₂] a) = B x₁ x₂ a := fun _ ↦ rfl
    simpa [hsnoc, Function.update] using hxy
  · rw [Fin.sum_univ_three]
    have hsnoc : ∀ a : A, toMultilinearThree B (Fin.snoc x a) = B (x 0) (x 1) a := fun a ↦ by
      have h0 : (Fin.snoc x a : Fin 3 → A) 0 = x 0 := Fin.snoc_castSucc (α := fun _ ↦ A) a x 0
      have h1 : (Fin.snoc x a : Fin 3 → A) 1 = x 1 := Fin.snoc_castSucc (α := fun _ ↦ A) a x 1
      have h2 : (Fin.snoc x a : Fin 3 → A) 2 = a := Fin.snoc_last (α := fun _ ↦ A) a x
      rw [toMultilinearThree_apply, h0, h1, h2]
    simpa [hsnoc, Function.update] using h (x 0) (x 1) (y 0) (y 1) (y 2)

/-- Equivalence between `IsThreeLieBracket (toMultilinearThree.symm M)` and
`PaperLib.MultilinearMap.IsNLieBracket M`. -/
@[grind =] theorem isThreeLieBracket_toMultilinearThree_symm_iff
    {M : (Fin 3 → A) →ₘₗ[R] A} :
    IsThreeLieBracket (toMultilinearThree.symm M) ↔ PaperLib.MultilinearMap.IsNLieBracket M := by
  rw [← isNLieBracket_toMultilinearThree_iff, LinearEquiv.apply_symm_apply]
end SkewAndThreeLie

section ProdThreeLie
variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂]

/-- Componentwise direct-sum curried `R`-trilinear map on `A₁ × A₂` built from `B₁` and `B₂`. -/
def prodThreeLieBracket (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) :=
  mk₂ R (fun p₁ p₂ ↦ _root_.LinearMap.prodMap (B₁ p₁.1 p₂.1) (B₂ p₁.2 p₂.2))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

/-- Definitional unfolding of `PaperLib.LinearMap.prodThreeLieBracket`. -/
theorem prodThreeLieBracket_def (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    prodThreeLieBracket B₁ B₂ =
      mk₂ R (fun p₁ p₂ ↦ _root_.LinearMap.prodMap (B₁ p₁.1 p₂.1) (B₂ p₁.2 p₂.2))
        (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
        (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp) := by rfl

@[simp, grind =] theorem prodThreeLieBracket_apply (B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂) (p₁ p₂ p₃ : A₁ × A₂) :
    prodThreeLieBracket B₁ B₂ p₁ p₂ p₃ = (B₁ p₁.1 p₂.1 p₃.1, B₂ p₁.2 p₂.2 p₃.2) := by rfl

/-- `prodThreeLieBracket B₁ B₂` is skew-trilinear iff both `B₁` and `B₂` are skew-trilinear. -/
@[grind =] theorem isSkewTrilinear_prodThreeLieBracket_iff
    {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁} {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂} :
    IsSkewTrilinear (prodThreeLieBracket B₁ B₂) ↔ IsSkewTrilinear B₁ ∧ IsSkewTrilinear B₂ :=
  ⟨fun h ↦ ⟨⟨fun x y ↦ congrArg Prod.fst (h.apply_self₁₂ (x, 0) (y, 0)),
      fun x y ↦ congrArg Prod.fst (h.apply_self₂₃ (x, 0) (y, 0))⟩,
    ⟨fun x y ↦ congrArg Prod.snd (h.apply_self₁₂ (0, x) (0, y)),
      fun x y ↦ congrArg Prod.snd (h.apply_self₂₃ (0, x) (0, y))⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ ↦ Prod.ext (h₁.apply_self₁₂ _ _) (h₂.apply_self₁₂ _ _),
      fun _ _ ↦ Prod.ext (h₁.apply_self₂₃ _ _) (h₂.apply_self₂₃ _ _)⟩⟩

/-- The direct sum of two $3$-Lie brackets is a $3$-Lie bracket. -/
theorem IsThreeLieBracket.prod
    {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁} {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsThreeLieBracket B₁) (h₂ : IsThreeLieBracket B₂) :
    IsThreeLieBracket (prodThreeLieBracket B₁ B₂) :=
  ⟨isSkewTrilinear_prodThreeLieBracket_iff.mpr ⟨h₁.1, h₂.1⟩, fun p₁ p₂ p₃ p₄ p₅ ↦
    Prod.ext (h₁.filippov_jacobi p₁.1 p₂.1 p₃.1 p₄.1 p₅.1)
      (h₂.filippov_jacobi p₁.2 p₂.2 p₃.2 p₄.2 p₅.2)⟩

/-- `prodThreeLieBracket B₁ B₂` is a $3$-Lie bracket iff both `B₁` and `B₂` are $3$-Lie brackets. -/
@[grind =] theorem isThreeLieBracket_prodThreeLieBracket_iff
    {B₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁ →ₗ[R] A₁} {B₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂ →ₗ[R] A₂} :
    IsThreeLieBracket (prodThreeLieBracket B₁ B₂) ↔
      IsThreeLieBracket B₁ ∧ IsThreeLieBracket B₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩
  obtain ⟨hs₁, hs₂⟩ := isSkewTrilinear_prodThreeLieBracket_iff.mp h.1
  exact ⟨⟨hs₁, fun x₁ x₂ x₃ x₄ x₅ ↦
      congrArg Prod.fst (h.filippov_jacobi (x₁, 0) (x₂, 0) (x₃, 0) (x₄, 0) (x₅, 0))⟩,
    ⟨hs₂, fun y₁ y₂ y₃ y₄ y₅ ↦
      congrArg Prod.snd (h.filippov_jacobi (0, y₁) (0, y₂) (0, y₃) (0, y₄) (0, y₅))⟩⟩
end ProdThreeLie

section Derivations
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-linear endomorphism `D : A →ₗ[R] A` is a *$3$-Lie derivation* of `B` if
`D (B x y z) = B (D x) y z + B x (D y) z + B x y (D z)` for all `x, y, z : A`. -/
def IsThreeLieDerivation (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  ∀ x y z : A, D (B x y z) = B (D x) y z + B x (D y) z + B x y (D z)

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieDerivation`. -/
theorem isThreeLieDerivation_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsThreeLieDerivation B D =
      ∀ x y z, D (B x y z) = B (D x) y z + B x (D y) z + B x y (D z) := by
  rfl

/-- The zero endomorphism is a $3$-Lie derivation. -/
theorem isThreeLieDerivation_zero (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsThreeLieDerivation B 0 :=
  fun _ _ _ ↦ by simp

/-- The fundamental adjoint operator `threeLieAd B x₁ x₂ : Module.End R A` acting by `B x₁ x₂`. -/
def threeLieAd (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] Module.End R A := B

/-- Definitional unfolding of `PaperLib.LinearMap.threeLieAd`. -/
theorem threeLieAd_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : threeLieAd B = B := by rfl

@[simp, grind =] theorem threeLieAd_apply (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x₁ x₂ x : A) :
    threeLieAd B x₁ x₂ x = B x₁ x₂ x := by rfl

section ImplicitBD
variable {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {D D₁ D₂ : A →ₗ[R] A}

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieDerivation`. -/
@[grind =] theorem isThreeLieDerivation_iff :
    IsThreeLieDerivation B D ↔
      ∀ x y z, D (B x y z) = B (D x) y z + B x (D y) z + B x y (D z) :=
  Iff.rfl

/-- $3$-Lie derivations are closed under addition. -/
theorem IsThreeLieDerivation.add (h₁ : IsThreeLieDerivation B D₁)
    (h₂ : IsThreeLieDerivation B D₂) : IsThreeLieDerivation B (D₁ + D₂) :=
  fun x y z ↦ by simp only [_root_.LinearMap.add_apply, map_add, h₁ x y z, h₂ x y z]; abel

/-- $3$-Lie derivations are closed under negation. -/
theorem IsThreeLieDerivation.neg (hD : IsThreeLieDerivation B D) :
    IsThreeLieDerivation B (-D) :=
  fun x y z ↦ by simp only [_root_.LinearMap.neg_apply, map_neg, hD x y z]; abel

/-- $3$-Lie derivations are closed under scalar multiplication. -/
theorem IsThreeLieDerivation.smul (hD : IsThreeLieDerivation B D) (r : R) :
    IsThreeLieDerivation B (r • D) :=
  fun x y z ↦ by simp only [_root_.LinearMap.smul_apply, map_smul, hD x y z, smul_add]

/-- Every fundamental adjoint operator `threeLieAd B x₁ x₂` of a $3$-Lie bracket is a
$3$-Lie derivation of `B`. -/
theorem IsThreeLieBracket.isThreeLieDerivation_threeLieAd (hB : IsThreeLieBracket B) (x₁ x₂ : A) :
    IsThreeLieDerivation B (threeLieAd B x₁ x₂) :=
  fun x₃ x₄ x₅ ↦ hB.filippov_jacobi x₁ x₂ x₃ x₄ x₅
end ImplicitBD
end Derivations

/-! ### 3. Kasymov Representations, Contragredient Duals, and Semi-Direct Products -/

section KasymovRep
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- A bilinear map `ρ : A →ₗ[R] A →ₗ[R] Module.End R V` is a *Kasymov representation* of `B` on `V`
if it is alternating (`ρ x x = 0`) and satisfies the two Kasymov fundamental identities. -/
def IsThreeLieRep (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) : Prop :=
  (∀ x : A, ρ x x = 0) ∧
    (∀ x₁ x₂ x₃ x₄ : A,
      ρ x₁ x₂ ∘ₗ ρ x₃ x₄ - ρ x₃ x₄ ∘ₗ ρ x₁ x₂ = ρ (B x₁ x₂ x₃) x₄ - ρ (B x₁ x₂ x₄) x₃) ∧
    (∀ x₁ x₂ x₃ x₄ : A,
      ρ (B x₁ x₂ x₃) x₄ = ρ x₁ x₂ ∘ₗ ρ x₃ x₄ + ρ x₂ x₃ ∘ₗ ρ x₁ x₄ + ρ x₃ x₁ ∘ₗ ρ x₂ x₄)

/-- Definitional unfolding of `PaperLib.LinearMap.IsThreeLieRep`. -/
theorem isThreeLieRep_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) :
    IsThreeLieRep B ρ = ((∀ x, ρ x x = 0) ∧
      (∀ x₁ x₂ x₃ x₄,
        ρ x₁ x₂ ∘ₗ ρ x₃ x₄ - ρ x₃ x₄ ∘ₗ ρ x₁ x₂ = ρ (B x₁ x₂ x₃) x₄ - ρ (B x₁ x₂ x₄) x₃) ∧
      (∀ x₁ x₂ x₃ x₄,
        ρ (B x₁ x₂ x₃) x₄ = ρ x₁ x₂ ∘ₗ ρ x₃ x₄ + ρ x₂ x₃ ∘ₗ ρ x₁ x₄ + ρ x₃ x₁ ∘ₗ ρ x₂ x₄)) := by rfl

/-- The zero bilinear map into `Module.End R V` is a Kasymov representation of any `B`. -/
theorem isThreeLieRep_zero (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsThreeLieRep B (0 : A →ₗ[R] A →ₗ[R] Module.End R V) :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- The contragredient dual action `threeLieDualRep ρ` on `Module.Dual R V`, defined by
`(threeLieDualRep ρ x₁ x₂ ξ) v = -ξ (ρ x₁ x₂ v)`. -/
def threeLieDualRep (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) :
    A →ₗ[R] A →ₗ[R] Module.End R (Module.Dual R V) :=
  mk₂ R (fun x₁ x₂ ↦ -(ρ x₁ x₂).dualMap)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `PaperLib.LinearMap.threeLieDualRep`. -/
theorem threeLieDualRep_def (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) :
    threeLieDualRep ρ = mk₂ R (fun x₁ x₂ ↦ -(ρ x₁ x₂).dualMap)
      (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp) := by rfl

@[simp, grind =] theorem threeLieDualRep_apply (ρ : A →ₗ[R] A →ₗ[R] Module.End R V)
    (x₁ x₂ : A) (ξ : Module.Dual R V) (v : V) :
    threeLieDualRep ρ x₁ x₂ ξ v = -ξ (ρ x₁ x₂ v) := by rfl

/-- The *coadjoint representation* `threeLieCoadjoint B` on `Module.Dual R A`. -/
def threeLieCoadjoint (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] Module.End R (Module.Dual R A) := threeLieDualRep (threeLieAd B)

/-- Definitional unfolding of `PaperLib.LinearMap.threeLieCoadjoint`. -/
theorem threeLieCoadjoint_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    threeLieCoadjoint B = threeLieDualRep (threeLieAd B) := by rfl

@[simp, grind =] theorem threeLieCoadjoint_apply (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (x₁ x₂ : A) (ξ : Module.Dual R A) (x : A) :
    threeLieCoadjoint B x₁ x₂ ξ x = -ξ (B x₁ x₂ x) := by rfl

/-- The semi-direct product curried `R`-trilinear map `semidirectThreeLie B ρ` on `A × V` given by
`(B p₁.1 p₂.1 p₃.1, ρ p₁.1 p₂.1 p₃.2 - ρ p₁.1 p₃.1 p₂.2 + ρ p₂.1 p₃.1 p₁.2)`. -/
def semidirectThreeLie (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun p₁ := mk₂ R
    (fun p₂ p₃ ↦ (B p₁.1 p₂.1 p₃.1, ρ p₁.1 p₂.1 p₃.2 - ρ p₁.1 p₃.1 p₂.2 + ρ p₂.1 p₃.1 p₁.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    Prod.ext (by simp) (by simp; abel)
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
    Prod.ext (by simp) (by simp [smul_sub, smul_add])

/-- Definitional unfolding of `PaperLib.LinearMap.semidirectThreeLie`. -/
theorem semidirectThreeLie_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) :
    semidirectThreeLie B ρ =
      { toFun := fun p₁ ↦ mk₂ R
          (fun p₂ p₃ ↦ (B p₁.1 p₂.1 p₃.1, ρ p₁.1 p₂.1 p₃.2 - ρ p₁.1 p₃.1 p₂.2 + ρ p₂.1 p₃.1 p₁.2))
          (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
          (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))
          (fun _ _ _ ↦ Prod.ext (by simp) (by simp; abel))
          (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_sub, smul_add]))
        map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
          Prod.ext (by simp) (by simp; abel)
        map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦
          Prod.ext (by simp) (by simp [smul_sub, smul_add]) } := by rfl

@[simp, grind =] theorem semidirectThreeLie_apply (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (ρ : A →ₗ[R] A →ₗ[R] Module.End R V) (p₁ p₂ p₃ : A × V) :
    semidirectThreeLie B ρ p₁ p₂ p₃ =
      (B p₁.1 p₂.1 p₃.1, ρ p₁.1 p₂.1 p₃.2 - ρ p₁.1 p₃.1 p₂.2 + ρ p₂.1 p₃.1 p₁.2) := by rfl

section ImplicitBρ
variable {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {ρ : A →ₗ[R] A →ₗ[R] Module.End R V}

/-- Pointwise characterization of `PaperLib.LinearMap.IsThreeLieRep`. -/
@[grind =] theorem isThreeLieRep_iff :
    IsThreeLieRep B ρ ↔ (∀ x, ρ x x = 0) ∧
      (∀ x₁ x₂ x₃ x₄,
        ρ x₁ x₂ ∘ₗ ρ x₃ x₄ - ρ x₃ x₄ ∘ₗ ρ x₁ x₂ = ρ (B x₁ x₂ x₃) x₄ - ρ (B x₁ x₂ x₄) x₃) ∧
      (∀ x₁ x₂ x₃ x₄,
        ρ (B x₁ x₂ x₃) x₄ = ρ x₁ x₂ ∘ₗ ρ x₃ x₄ + ρ x₂ x₃ ∘ₗ ρ x₁ x₄ + ρ x₃ x₁ ∘ₗ ρ x₂ x₄) :=
  Iff.rfl

/-- Alternating vanishing `ρ x x = 0` of a Kasymov representation. -/
theorem IsThreeLieRep.apply_self (hρ : IsThreeLieRep B ρ) (x : A) : ρ x x = 0 := hρ.1 x

/-- Skew-symmetry `ρ x y = -ρ y x` of a Kasymov representation. -/
theorem IsThreeLieRep.skew (hρ : IsThreeLieRep B ρ) (x y : A) : ρ x y = -ρ y x := by
  have h := hρ.apply_self (x + y)
  simp only [map_add, _root_.LinearMap.add_apply, hρ.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Commutator identity of a Kasymov representation. -/
theorem IsThreeLieRep.comm_eq (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) :
    ρ x₁ x₂ ∘ₗ ρ x₃ x₄ - ρ x₃ x₄ ∘ₗ ρ x₁ x₂ = ρ (B x₁ x₂ x₃) x₄ - ρ (B x₁ x₂ x₄) x₃ :=
  hρ.2.1 x₁ x₂ x₃ x₄

/-- Pointwise commutator identity of a Kasymov representation. -/
theorem IsThreeLieRep.comm_apply (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) (v : V) :
    ρ x₁ x₂ (ρ x₃ x₄ v) - ρ x₃ x₄ (ρ x₁ x₂ v) = ρ (B x₁ x₂ x₃) x₄ v - ρ (B x₁ x₂ x₄) x₃ v :=
  DFunLike.congr_fun (hρ.comm_eq x₁ x₂ x₃ x₄) v

/-- Cyclic bracket-expansion identity of a Kasymov representation. -/
theorem IsThreeLieRep.map_bracket (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) :
    ρ (B x₁ x₂ x₃) x₄ = ρ x₁ x₂ ∘ₗ ρ x₃ x₄ + ρ x₂ x₃ ∘ₗ ρ x₁ x₄ + ρ x₃ x₁ ∘ₗ ρ x₂ x₄ :=
  hρ.2.2 x₁ x₂ x₃ x₄

/-- Pointwise cyclic bracket-expansion identity of a Kasymov representation. -/
theorem IsThreeLieRep.map_bracket_apply (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) (v : V) :
    ρ (B x₁ x₂ x₃) x₄ v = ρ x₁ x₂ (ρ x₃ x₄ v) + ρ x₂ x₃ (ρ x₁ x₄ v) + ρ x₃ x₁ (ρ x₂ x₄ v) :=
  DFunLike.congr_fun (hρ.map_bracket x₁ x₂ x₃ x₄) v

/-- Characteristic-free reverse-cyclic composition identity for a Kasymov representation:
`ρ x₃ x₄ ∘ₗ ρ x₁ x₂ + ρ x₁ x₄ ∘ₗ ρ x₂ x₃ + ρ x₂ x₄ ∘ₗ ρ x₃ x₁ = -ρ (B x₁ x₂ x₃) x₄`. -/
theorem IsThreeLieRep.reverse_cyclic_comp (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) :
    ρ x₃ x₄ ∘ₗ ρ x₁ x₂ + ρ x₁ x₄ ∘ₗ ρ x₂ x₃ + ρ x₂ x₄ ∘ₗ ρ x₃ x₁ = -ρ (B x₁ x₂ x₃) x₄ := by
  apply add_right_cancel (b := ρ (B x₁ x₂ x₄) x₃)
  have hexp : ρ (B x₁ x₂ x₄) x₃ =
      -(ρ x₁ x₂ ∘ₗ ρ x₃ x₄) - ρ x₂ x₄ ∘ₗ ρ x₃ x₁ - ρ x₁ x₄ ∘ₗ ρ x₂ x₃ := by
    rw [hρ.map_bracket x₁ x₂ x₄ x₃, hρ.skew x₄ x₃, hρ.skew x₁ x₃, hρ.skew x₄ x₁]
    simp only [_root_.LinearMap.comp_neg, _root_.LinearMap.neg_comp]; abel
  calc
    (ρ x₃ x₄ ∘ₗ ρ x₁ x₂ + ρ x₁ x₄ ∘ₗ ρ x₂ x₃ + ρ x₂ x₄ ∘ₗ ρ x₃ x₁) + ρ (B x₁ x₂ x₄) x₃
      = -(ρ x₁ x₂ ∘ₗ ρ x₃ x₄ - ρ x₃ x₄ ∘ₗ ρ x₁ x₂) := by rw [hexp]; abel
    _ = -(ρ (B x₁ x₂ x₃) x₄ - ρ (B x₁ x₂ x₄) x₃) := by rw [hρ.comm_eq x₁ x₂ x₃ x₄]
    _ = -ρ (B x₁ x₂ x₃) x₄ + ρ (B x₁ x₂ x₄) x₃ := by abel

/-- Pointwise reverse-cyclic composition identity for a Kasymov representation. -/
theorem IsThreeLieRep.reverse_cyclic_apply (hρ : IsThreeLieRep B ρ) (x₁ x₂ x₃ x₄ : A) (v : V) :
    ρ x₃ x₄ (ρ x₁ x₂ v) + ρ x₁ x₄ (ρ x₂ x₃ v) + ρ x₂ x₄ (ρ x₃ x₁ v) = -ρ (B x₁ x₂ x₃) x₄ v :=
  DFunLike.congr_fun (hρ.reverse_cyclic_comp x₁ x₂ x₃ x₄) v

/-- Characteristic-free contragredient duality: if `ρ` is a Kasymov representation of `B` on `V`,
then `threeLieDualRep ρ` is a Kasymov representation of `B` on `Module.Dual R V`. -/
theorem IsThreeLieRep.dual (hρ : IsThreeLieRep B ρ) : IsThreeLieRep B (threeLieDualRep ρ) := by
  refine ⟨fun x ↦ by ext; simp [hρ.apply_self x], fun x₁ x₂ x₃ x₄ ↦ ?_, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  · ext ξ v
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply, threeLieDualRep_apply,
      neg_neg]
    have hcomm := congrArg (fun u ↦ -ξ u) (hρ.comm_apply x₁ x₂ x₃ x₄ v)
    simp only [map_sub] at hcomm
    exact (by abel : ξ (ρ x₃ x₄ (ρ x₁ x₂ v)) - ξ (ρ x₁ x₂ (ρ x₃ x₄ v)) =
      -(ξ (ρ x₁ x₂ (ρ x₃ x₄ v)) - ξ (ρ x₃ x₄ (ρ x₁ x₂ v)))).trans (hcomm.trans (by abel))
  · ext ξ v
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, threeLieDualRep_apply,
      neg_neg]
    have hrev := congrArg ξ (hρ.reverse_cyclic_apply x₁ x₂ x₃ x₄ v)
    simp only [map_add, map_neg] at hrev
    exact hrev.symm

/-- Given a skew-trilinear map `B`, `semidirectThreeLie B ρ` is skew-trilinear if and only if
`ρ x x = 0` for all `x : A`. -/
theorem isSkewTrilinear_semidirectThreeLie_iff (hB : IsSkewTrilinear B) :
    IsSkewTrilinear (semidirectThreeLie B ρ) ↔ ∀ x : A, ρ x x = 0 :=
  ⟨fun hS x ↦ _root_.LinearMap.ext fun v ↦ by
      simpa using congrArg Prod.snd (hS.apply_self₁₂ (x, 0) (0, v)),
    fun hρ ↦ ⟨fun p q ↦ Prod.ext (hB.apply_self₁₂ p.1 q.1) (by simp [hρ p.1]),
      fun p q ↦ Prod.ext (hB.apply_self₂₃ p.1 q.1) (by simp [hρ q.1])⟩⟩

/-- Characteristic-free semi-direct product characterization: for any $3$-Lie bracket `B` on `A`,
`semidirectThreeLie B ρ` is a $3$-Lie bracket on `A × V` if and only if `ρ` is a Kasymov
representation of `B` on `V`. -/
theorem isThreeLieBracket_semidirectThreeLie_iff (hB : IsThreeLieBracket B) :
    IsThreeLieBracket (semidirectThreeLie B ρ) ↔ IsThreeLieRep B ρ := by
  refine ⟨fun hS ↦ ?_, fun hρ ↦ ?_⟩
  · have hself : ∀ x : A, ρ x x = 0 :=
      (isSkewTrilinear_semidirectThreeLie_iff hB.isSkewTrilinear).mp hS.isSkewTrilinear
    have hskew : ∀ x y : A, ρ x y = -ρ y x := fun x y ↦ by
      have h := hself (x + y)
      simp only [map_add, _root_.LinearMap.add_apply, hself, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨hself, fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun v ↦ ?_,
      fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun v ↦ ?_⟩
    · have hj := congrArg Prod.snd (hS.filippov_jacobi (x₁, 0) (x₂, 0) (x₃, 0) (x₄, 0) (0, v))
      simp only [semidirectThreeLie_apply, Prod.snd_add, map_zero, sub_zero, add_zero] at hj
      rw [hskew x₃ (B x₁ x₂ x₄), _root_.LinearMap.neg_apply] at hj
      simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply]
      exact sub_eq_of_eq_add' (by rw [hj]; abel)
    · have hj := congrArg Prod.snd (hS.filippov_jacobi (0, v) (x₄, 0) (x₁, 0) (x₂, 0) (x₃, 0))
      simp only [semidirectThreeLie_apply, Prod.snd_add, map_zero, _root_.LinearMap.zero_apply,
        sub_zero, add_zero, zero_add] at hj
      rw [hskew x₄ (B x₁ x₂ x₃), hskew x₄ x₁, hskew x₄ x₂, hskew x₄ x₃, hskew x₁ x₃] at hj
      simp only [_root_.LinearMap.neg_apply, map_neg, _root_.LinearMap.add_apply,
        _root_.LinearMap.comp_apply] at hj ⊢
      have hneg := congrArg Neg.neg hj
      simp only [neg_add_rev, neg_sub, neg_neg] at hneg
      rw [hneg]; abel
  · refine ⟨(isSkewTrilinear_semidirectThreeLie_iff hB.isSkewTrilinear).mpr hρ.apply_self,
      fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ ⟨x₃, u₃⟩ ⟨x₄, u₄⟩ ⟨x₅, u₅⟩ ↦
        Prod.ext (hB.filippov_jacobi x₁ x₂ x₃ x₄ x₅) ?_⟩
    simp only [semidirectThreeLie_apply, Prod.snd_add, map_add, map_sub]
    have houter : ∀ (y : A) (u : V), ρ y (B x₃ x₄ x₅) u =
        ρ x₄ x₅ (ρ y x₃ u) - ρ x₃ x₅ (ρ y x₄ u) + ρ x₃ x₄ (ρ y x₅ u) := fun y u ↦ by
      have h := hρ.map_bracket_apply x₃ x₄ x₅ y u
      rw [hρ.skew x₃ x₅, hρ.skew y x₃, hρ.skew y x₄, hρ.skew y x₅, hρ.skew y (B x₃ x₄ x₅)]
      simp only [_root_.LinearMap.neg_apply, map_neg]
      rw [h, hρ.skew x₅ x₃, _root_.LinearMap.neg_apply]; abel
    have hinner : ∀ (a b : A) (u : V), ρ x₁ x₂ (ρ a b u) =
        ρ a b (ρ x₁ x₂ u) + ρ (B x₁ x₂ a) b u + ρ a (B x₁ x₂ b) u := fun a b u ↦ by
      have h := hρ.comm_apply x₁ x₂ a b u
      rw [hρ.skew a (B x₁ x₂ b), _root_.LinearMap.neg_apply]
      exact eq_of_sub_eq_zero (by rw [sub_eq_iff_eq_add.mp h]; abel)
    rw [houter x₂ u₁, houter x₁ u₂, hinner x₄ x₅ u₃, hinner x₃ x₅ u₄, hinner x₃ x₄ u₅]; abel
end ImplicitBρ

/-- The adjoint map `threeLieAd B` of any $3$-Lie bracket `B` is a Kasymov representation of `B`. -/
theorem IsThreeLieBracket.isThreeLieRep_threeLieAd
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} (hB : IsThreeLieBracket B) :
    IsThreeLieRep B (threeLieAd B) := by
  refine ⟨fun x ↦ _root_.LinearMap.ext fun v ↦ hB.isSkewTrilinear.apply_self₁₂ x v,
    fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun v ↦ ?_,
    fun x₁ x₂ x₃ x₄ ↦ _root_.LinearMap.ext fun v ↦ hB.filippov_jacobi_left x₁ x₂ x₃ x₄ v⟩
  simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply, threeLieAd_apply]
  rw [hB.filippov_jacobi x₁ x₂ x₃ x₄ v, hB.isSkewTrilinear.skew₁₂ x₃ (B x₁ x₂ x₄) v]; abel

/-- Characteristic-free coadjoint representation theorem for any $3$-Lie bracket `B`. -/
theorem IsThreeLieBracket.isThreeLieRep_threeLieCoadjoint
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} (hB : IsThreeLieBracket B) :
    IsThreeLieRep B (threeLieCoadjoint B) := hB.isThreeLieRep_threeLieAd.dual
end KasymovRep
end PaperLib.LinearMap

/-! ### 4. Nambu–Jacobian Polynomial $3$-Lie Bracket and Concrete $4$-Dimensional Witnesses -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial (X C_mul' pderiv pderiv_mul pderiv_C pderiv_X_self pderiv_comm
  jacobianBracket jacobianBracket_apply jacobianBracket_apply_eq_det jacobianBracket_X_one_X_two)

section NambuJacobian
variable {R : Type*} [CommRing R]

variable (R) in
/-- The $3$-variable *Nambu–Jacobian polynomial $3$-Lie bracket* on `MvPolynomial (Fin 3) R`,
wrapping `MvPolynomial.jacobianBracket` as `f₁ ↦ f₂ ↦ f₃ ↦ det [∇f₁; ∇f₂; ∇f₃]`. -/
noncomputable def nambuJacobianThreeLie :
    _root_.MvPolynomial (Fin 3) R →ₗ[R] _root_.MvPolynomial (Fin 3) R →ₗ[R]
      _root_.MvPolynomial (Fin 3) R →ₗ[R] _root_.MvPolynomial (Fin 3) R where
  toFun := jacobianBracket
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.add_apply, jacobianBracket_apply, map_add]; ring
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [RingHom.id_apply, _root_.LinearMap.smul_apply, jacobianBracket_apply, ← C_mul',
      pderiv_mul, pderiv_C]; ring

variable (R) in
/-- Definitional unfolding of `PaperLib.MvPolynomial.nambuJacobianThreeLie`. -/
theorem nambuJacobianThreeLie_def :
    nambuJacobianThreeLie R =
      { toFun := jacobianBracket
        map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
          simp only [_root_.LinearMap.add_apply, jacobianBracket_apply, map_add]; ring
        map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
          simp only [RingHom.id_apply, _root_.LinearMap.smul_apply, jacobianBracket_apply,
            ← C_mul', pderiv_mul, pderiv_C]; ring } := by rfl

@[simp, grind =] theorem nambuJacobianThreeLie_apply (f₁ f₂ f₃ : _root_.MvPolynomial (Fin 3) R) :
    nambuJacobianThreeLie R f₁ f₂ f₃ = jacobianBracket f₁ f₂ f₃ := by rfl

/-- Explicit partial-derivative cofactor expansion of `nambuJacobianThreeLie R f₁ f₂ f₃`. -/
theorem nambuJacobianThreeLie_apply_eq_pderiv (f₁ f₂ f₃ : _root_.MvPolynomial (Fin 3) R) :
    nambuJacobianThreeLie R f₁ f₂ f₃ =
      pderiv 0 f₁ * (pderiv 1 f₂ * pderiv 2 f₃ - pderiv 2 f₂ * pderiv 1 f₃) +
        pderiv 1 f₁ * (pderiv 2 f₂ * pderiv 0 f₃ - pderiv 0 f₂ * pderiv 2 f₃) +
        pderiv 2 f₁ * (pderiv 0 f₂ * pderiv 1 f₃ - pderiv 1 f₂ * pderiv 0 f₃) :=
  jacobianBracket_apply f₁ f₂ f₃

/-- $3 \times 3$ Jacobian determinant representation of `nambuJacobianThreeLie R f₁ f₂ f₃`. -/
theorem nambuJacobianThreeLie_apply_eq_det (f₁ f₂ f₃ : _root_.MvPolynomial (Fin 3) R) :
    nambuJacobianThreeLie R f₁ f₂ f₃ =
      (Matrix.of ![![pderiv 0 f₁, pderiv 1 f₁, pderiv 2 f₁],
        ![pderiv 0 f₂, pderiv 1 f₂, pderiv 2 f₂],
        ![pderiv 0 f₃, pderiv 1 f₃, pderiv 2 f₃]]).det :=
  jacobianBracket_apply_eq_det f₁ f₂ f₃

/-- Evaluation `[X 0, X 1, X 2] = 1` of the Nambu–Jacobian $3$-Lie bracket. -/
@[grind =] theorem nambuJacobianThreeLie_X_zero_X_one_X_two :
    nambuJacobianThreeLie R (X 0) (X 1) (X 2) = 1 := by
  rw [nambuJacobianThreeLie_apply, jacobianBracket_X_one_X_two, pderiv_X_self]

/-- Left Nambu–Leibniz derivation rule for `nambuJacobianThreeLie R`. -/
theorem nambuJacobianThreeLie_mul_left (f g f₂ f₃ : _root_.MvPolynomial (Fin 3) R) :
    nambuJacobianThreeLie R (f * g) f₂ f₃ =
      f * nambuJacobianThreeLie R g f₂ f₃ + g * nambuJacobianThreeLie R f f₂ f₃ := by
  simp only [nambuJacobianThreeLie_apply_eq_pderiv, pderiv_mul]; ring

/-- Skew-trilinearity of `nambuJacobianThreeLie R`. -/
theorem isSkewTrilinear_nambuJacobianThreeLie :
    PaperLib.LinearMap.IsSkewTrilinear (nambuJacobianThreeLie R) :=
  ⟨fun _ _ ↦ by rw [nambuJacobianThreeLie_apply_eq_pderiv]; ring,
    fun _ _ ↦ by rw [nambuJacobianThreeLie_apply_eq_pderiv]; ring⟩

private lemma isThreeLieDerivation_nambuJacobianThreeLie_of_div_eq_zero
    {a₀ a₁ a₂ : _root_.MvPolynomial (Fin 3) R}
    (hdiv : pderiv 0 a₀ + pderiv 1 a₁ + pderiv 2 a₂ = 0) :
    let D : _root_.MvPolynomial (Fin 3) R →ₗ[R] _root_.MvPolynomial (Fin 3) R :=
      a₀ • (pderiv 0).toLinearMap + a₁ • (pderiv 1).toLinearMap + a₂ • (pderiv 2).toLinearMap
    PaperLib.LinearMap.IsThreeLieDerivation (nambuJacobianThreeLie R) D := by
  intro D f₃ f₄ f₅
  have hD : ∀ h, D h = a₀ * pderiv 0 h + a₁ * pderiv 1 h + a₂ * pderiv 2 h := fun h ↦ by
    simp [D, smul_eq_mul]
  have hpD : ∀ (i : Fin 3) (h : _root_.MvPolynomial (Fin 3) R), pderiv i (D h) = D (pderiv i h) +
      (pderiv i a₀ * pderiv 0 h + pderiv i a₁ * pderiv 1 h + pderiv i a₂ * pderiv 2 h) := by
    intro i h; rw [hD h, hD (pderiv i h)]; simp only [map_add, pderiv_mul]
    rw [pderiv_comm i 0, pderiv_comm i 1, pderiv_comm i 2]; ring
  have hDmul : ∀ u v, D (u * v) = u * D v + D u * v := fun u v ↦ by simp only [hD, pderiv_mul]; ring
  have hdiff : (nambuJacobianThreeLie R (D f₃) f₄ f₅ + nambuJacobianThreeLie R f₃ (D f₄) f₅ +
      nambuJacobianThreeLie R f₃ f₄ (D f₅)) - D (nambuJacobianThreeLie R f₃ f₄ f₅) =
      (pderiv 0 a₀ + pderiv 1 a₁ + pderiv 2 a₂) * nambuJacobianThreeLie R f₃ f₄ f₅ := by
    simp only [nambuJacobianThreeLie_apply_eq_pderiv, map_add, map_sub, hDmul, hpD]; ring
  rw [hdiv, zero_mul, sub_eq_zero] at hdiff; exact hdiff.symm

/-- **Takhtajan's Theorem**: over any commutative ring `R`,
`PaperLib.MvPolynomial.nambuJacobianThreeLie R` is a Filippov $3$-Lie bracket on
`MvPolynomial (Fin 3) R`. -/
theorem isThreeLieBracket_nambuJacobianThreeLie :
    PaperLib.LinearMap.IsThreeLieBracket (nambuJacobianThreeLie R) := by
  refine ⟨isSkewTrilinear_nambuJacobianThreeLie, fun f₁ f₂ f₃ f₄ f₅ ↦ ?_⟩
  let a₀ : _root_.MvPolynomial (Fin 3) R := pderiv 1 f₁ * pderiv 2 f₂ - pderiv 2 f₁ * pderiv 1 f₂
  let a₁ : _root_.MvPolynomial (Fin 3) R := pderiv 2 f₁ * pderiv 0 f₂ - pderiv 0 f₁ * pderiv 2 f₂
  let a₂ : _root_.MvPolynomial (Fin 3) R := pderiv 0 f₁ * pderiv 1 f₂ - pderiv 1 f₁ * pderiv 0 f₂
  have hdiv : pderiv 0 a₀ + pderiv 1 a₁ + pderiv 2 a₂ = 0 := by
    simp only [a₀, a₁, a₂, map_sub, pderiv_mul,
      pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1]; ring
  let D : _root_.MvPolynomial (Fin 3) R →ₗ[R] _root_.MvPolynomial (Fin 3) R :=
    a₀ • (pderiv 0).toLinearMap + a₁ • (pderiv 1).toLinearMap + a₂ • (pderiv 2).toLinearMap
  have hDeq : ∀ h, nambuJacobianThreeLie R f₁ f₂ h = D h := fun h ↦ by
    simp only [D, a₀, a₁, a₂, nambuJacobianThreeLie_apply_eq_pderiv, _root_.LinearMap.add_apply,
      _root_.LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul]; ring
  rw [hDeq (nambuJacobianThreeLie R f₃ f₄ f₅), hDeq f₃, hDeq f₄, hDeq f₅]
  exact isThreeLieDerivation_nambuJacobianThreeLie_of_div_eq_zero hdiv f₃ f₄ f₅

/-- Over any nontrivial commutative ring `R`, `PaperLib.MvPolynomial.nambuJacobianThreeLie R` is
nonzero. -/
theorem nambuJacobianThreeLie_ne_zero [Nontrivial R] : nambuJacobianThreeLie R ≠ 0 := by
  intro h0
  have h1 : nambuJacobianThreeLie R (X 0) (X 1) (X 2) = 0 := by simp [h0]
  rw [nambuJacobianThreeLie_X_zero_X_one_X_two] at h1
  exact one_ne_zero h1
end NambuJacobian
end PaperLib.MvPolynomial

namespace PaperLib.LinearMap

open _root_.LinearMap (mk₂ mk₂_apply)

section FourDimWitnesses
variable {R : Type*} [CommRing R]

variable (R) in
/-- Elementary skew-trilinear `3 × 3` minor bracket `(eᵢ* ∧ eⱼ* ∧ eₖ*) ⊗ eₗ` on `Fin 4 → R`. -/
def finFourMinorThree (i j k l : Fin 4) :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v₁ := mk₂ R
    (fun v₂ v₃ ↦ (v₁ i * (v₂ j * v₃ k - v₂ k * v₃ j) - v₁ j * (v₂ i * v₃ k - v₂ k * v₃ i) +
      v₁ k * (v₂ i * v₃ j - v₂ j * v₃ i)) • Pi.single l 1)
    (fun _ _ _ ↦ by ext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    ext
    simp only [_root_.LinearMap.add_apply, mk₂_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    ext
    simp only [RingHom.id_apply, _root_.LinearMap.smul_apply, mk₂_apply, Pi.smul_apply, smul_eq_mul]
    ring

variable (R) in
/-- Definitional unfolding of `PaperLib.LinearMap.finFourMinorThree`. -/
theorem finFourMinorThree_def (i j k l : Fin 4) :
    finFourMinorThree R i j k l =
      { toFun := fun v₁ ↦ mk₂ R
          (fun v₂ v₃ ↦ (v₁ i * (v₂ j * v₃ k - v₂ k * v₃ j) - v₁ j * (v₂ i * v₃ k - v₂ k * v₃ i) +
            v₁ k * (v₂ i * v₃ j - v₂ j * v₃ i)) • Pi.single l 1)
          (fun _ _ _ ↦ by ext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ ↦ by ext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply, smul_eq_mul]; ring)
        map_add' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
          ext
          simp only [_root_.LinearMap.add_apply, mk₂_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        map_smul' := fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
          ext
          simp only [RingHom.id_apply, _root_.LinearMap.smul_apply, mk₂_apply, Pi.smul_apply,
            smul_eq_mul]
          ring } := by rfl

@[simp, grind =] theorem finFourMinorThree_apply (i j k l : Fin 4) (v₁ v₂ v₃ : Fin 4 → R) :
    finFourMinorThree R i j k l v₁ v₂ v₃ =
      (v₁ i * (v₂ j * v₃ k - v₂ k * v₃ j) - v₁ j * (v₂ i * v₃ k - v₂ k * v₃ i) +
        v₁ k * (v₂ i * v₃ j - v₂ j * v₃ i)) • Pi.single l 1 := by rfl

/-- Every elementary minor trilinear map `finFourMinorThree R i j k l` is skew-trilinear. -/
theorem isSkewTrilinear_finFourMinorThree (i j k l : Fin 4) :
    IsSkewTrilinear (finFourMinorThree R i j k l) :=
  ⟨fun _ _ ↦ by
      ext; simp only [finFourMinorThree_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring,
    fun _ _ ↦ by
      ext; simp only [finFourMinorThree_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring⟩

variable (R) in
/-- The $4$-dimensional nilpotent Filippov $3$-Lie bracket on `Fin 4 → R` (`[e₁, e₂, e₃] = e₀`). -/
def heisenbergThreeLie : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  finFourMinorThree R 1 2 3 0

variable (R) in
/-- Definitional unfolding of `PaperLib.LinearMap.heisenbergThreeLie`. -/
theorem heisenbergThreeLie_def : heisenbergThreeLie R = finFourMinorThree R 1 2 3 0 := by rfl

@[simp, grind =] theorem heisenbergThreeLie_apply (v₁ v₂ v₃ : Fin 4 → R) :
    heisenbergThreeLie R v₁ v₂ v₃ =
      (v₁ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1) +
        v₁ 3 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1)) • Pi.single 0 1 := by rfl

/-- Evaluation `[e₁, e₂, e₃] = e₀` of `PaperLib.LinearMap.heisenbergThreeLie R` on standard basis
vectors. -/
@[grind =] theorem heisenbergThreeLie_single_one_two_three :
    heisenbergThreeLie R (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) = Pi.single 0 1 := by
  ext m; fin_cases m <;> simp [heisenbergThreeLie_apply]

/-- Skew-trilinearity of `PaperLib.LinearMap.heisenbergThreeLie R`. -/
theorem isSkewTrilinear_heisenbergThreeLie : IsSkewTrilinear (heisenbergThreeLie R) :=
  isSkewTrilinear_finFourMinorThree 1 2 3 0

/-- `PaperLib.LinearMap.heisenbergThreeLie R` is a Filippov $3$-Lie bracket over any commutative
ring `R`. -/
theorem isThreeLieBracket_heisenbergThreeLie : IsThreeLieBracket (heisenbergThreeLie R) := by
  refine ⟨isSkewTrilinear_heisenbergThreeLie, fun v₁ v₂ v₃ v₄ v₅ ↦ ?_⟩
  have hr : ∀ a b u x y, heisenbergThreeLie R a b (heisenbergThreeLie R u x y) = 0 :=
    fun _ _ _ _ _ ↦ by ext m; simp [heisenbergThreeLie_apply]
  have hm : ∀ a u x y b, heisenbergThreeLie R a (heisenbergThreeLie R u x y) b = 0 :=
    fun _ _ _ _ _ ↦ by ext m; simp [heisenbergThreeLie_apply]
  have hl : ∀ u x y a b, heisenbergThreeLie R (heisenbergThreeLie R u x y) a b = 0 :=
    fun _ _ _ _ _ ↦ by ext m; simp [heisenbergThreeLie_apply]
  rw [hr, hl, hm, hr, add_zero, add_zero]

/-- Over any nontrivial commutative ring `R`, `PaperLib.LinearMap.heisenbergThreeLie R` is
nonzero. -/
theorem heisenbergThreeLie_ne_zero [Nontrivial R] : heisenbergThreeLie R ≠ 0 := by
  intro h0
  have h1 : heisenbergThreeLie R (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) 0 = 0 := by
    simp [h0]
  rw [heisenbergThreeLie_single_one_two_three, Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- Centrality of `e₀ = Pi.single 0 1` in the first slot of
`PaperLib.LinearMap.heisenbergThreeLie R`. -/
@[grind =] theorem heisenbergThreeLie_single_zero_left (v₂ v₃ : Fin 4 → R) :
    heisenbergThreeLie R (Pi.single 0 1) v₂ v₃ = 0 := by
  ext m; simp [heisenbergThreeLie_apply]

/-- Centrality of `e₀ = Pi.single 0 1` in the second slot of
`PaperLib.LinearMap.heisenbergThreeLie R`. -/
@[grind =] theorem heisenbergThreeLie_single_zero_mid (v₁ v₃ : Fin 4 → R) :
    heisenbergThreeLie R v₁ (Pi.single 0 1) v₃ = 0 := by
  ext m; simp [heisenbergThreeLie_apply]

/-- Centrality of `e₀ = Pi.single 0 1` in the third slot of
`PaperLib.LinearMap.heisenbergThreeLie R`. -/
@[grind =] theorem heisenbergThreeLie_single_zero_right (v₁ v₂ : Fin 4 → R) :
    heisenbergThreeLie R v₁ v₂ (Pi.single 0 1) = 0 := by
  ext m; simp [heisenbergThreeLie_apply]

/-- Every value of `PaperLib.LinearMap.heisenbergThreeLie R` lies in the `R`-span of
`e₀ = Pi.single 0 1`. -/
theorem heisenbergThreeLie_mem_span_single_zero (v₁ v₂ v₃ : Fin 4 → R) :
    heisenbergThreeLie R v₁ v₂ v₃ ∈ Submodule.span R {(Pi.single 0 1 : Fin 4 → R)} := by
  rw [heisenbergThreeLie_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The derived `R`-span `[A, A, A]` of `PaperLib.LinearMap.heisenbergThreeLie R` equals
`R · e₀`. -/
theorem span_range_heisenbergThreeLie_eq_span_single_zero :
    Submodule.span R {w : Fin 4 → R | ∃ v₁ v₂ v₃, heisenbergThreeLie R v₁ v₂ v₃ = w} =
      Submodule.span R {(Pi.single 0 1 : Fin 4 → R)} := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v₁, v₂, v₃, rfl⟩
    exact heisenbergThreeLie_mem_span_single_zero v₁ v₂ v₃
  · refine Submodule.span_le.mpr ?_
    rw [Set.singleton_subset_iff]
    exact Submodule.subset_span
      ⟨Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, heisenbergThreeLie_single_one_two_three⟩

variable (R) in
/-- Skew-symmetric `R`-trilinear map on `Fin 4 → R` with `[e₀, e₁, e₂] = e₀` and
`[e₁, e₂, e₃] = e₁`, providing a characteristic-free counterexample to `IsThreeLieBracket`. -/
def nonJacobiSkewTrilinear : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  finFourMinorThree R 0 1 2 0 + finFourMinorThree R 1 2 3 1

variable (R) in
/-- Definitional unfolding of `PaperLib.LinearMap.nonJacobiSkewTrilinear`. -/
theorem nonJacobiSkewTrilinear_def :
    nonJacobiSkewTrilinear R = finFourMinorThree R 0 1 2 0 + finFourMinorThree R 1 2 3 1 := by rfl

@[simp, grind =] theorem nonJacobiSkewTrilinear_apply (v₁ v₂ v₃ : Fin 4 → R) :
    nonJacobiSkewTrilinear R v₁ v₂ v₃ =
      (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) - v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
        v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0)) • Pi.single 0 1 +
      (v₁ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1) +
        v₁ 3 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1)) • Pi.single 1 1 := by rfl

/-- `PaperLib.LinearMap.nonJacobiSkewTrilinear R` is skew-trilinear over any commutative
ring `R`. -/
theorem isSkewTrilinear_nonJacobiSkewTrilinear : IsSkewTrilinear (nonJacobiSkewTrilinear R) :=
  (isSkewTrilinear_finFourMinorThree 0 1 2 0).add (isSkewTrilinear_finFourMinorThree 1 2 3 1)

/-- Over `[Nontrivial R]`, `PaperLib.LinearMap.nonJacobiSkewTrilinear R` fails
`IsThreeLieBracket`. -/
theorem not_isThreeLieBracket_nonJacobiSkewTrilinear [Nontrivial R] :
    ¬ IsThreeLieBracket (nonJacobiSkewTrilinear R) := by
  intro hB
  let e₀ : Fin 4 → R := Pi.single 0 1; let e₁ : Fin 4 → R := Pi.single 1 1
  let e₂ : Fin 4 → R := Pi.single 2 1; let e₃ : Fin 4 → R := Pi.single 3 1
  have hb012 : nonJacobiSkewTrilinear R e₀ e₁ e₂ = e₀ := by ext m; fin_cases m <;> simp [e₀, e₁, e₂]
  have hb230 : nonJacobiSkewTrilinear R e₂ e₃ e₀ = 0 := by ext m; fin_cases m <;> simp [e₀, e₂, e₃]
  have hb231 : nonJacobiSkewTrilinear R e₂ e₃ e₁ = e₁ := by ext m; fin_cases m <;> simp [e₁, e₂, e₃]
  have hb232 : nonJacobiSkewTrilinear R e₂ e₃ e₂ = 0 :=
    isSkewTrilinear_nonJacobiSkewTrilinear.apply_self₁₃ e₂ e₃
  have hj := hB.filippov_jacobi e₂ e₃ e₀ e₁ e₂
  rw [hb012, hb230, hb231, hb232, hb012] at hj
  simp only [map_zero, _root_.LinearMap.zero_apply, zero_add, add_zero] at hj
  have h01 : (0 : R) = 1 := by simpa [e₀] using congrFun hj 0
  exact zero_ne_one h01
end FourDimWitnesses
end PaperLib.LinearMap
