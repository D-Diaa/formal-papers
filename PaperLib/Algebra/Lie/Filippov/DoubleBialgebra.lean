module

public import PaperLib.Algebra.Lie.Filippov.MatchedPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Double Construction $3$-Lie Bialgebras and Coadjoint Matched Pairs

Coordinate-free theory of Bai–Guo–Sheng double construction $3$-Lie bialgebras, their equivalence
with coadjoint matched pairs over finitely generated free `R`-modules, the induced bicrossed-sum
double $3$-Lie algebra on `A × Module.Dual R A`, and the Du–Bai–Guo four-dimensional non-trivial
witness over any commutative ring `R`:
1. **Scalar/negation closure of $3$-Lie coalgebras & double construction $3$-Lie bialgebras**
   (`PaperLib.LinearMap.IsCoFilippovJacobi.smul`, `PaperLib.LinearMap.IsThreeLieCoalgebra.smul`,
   `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`, projections, zero witnesses, and scalar/negation
   invariance).
2. **Coordinate-free Bai–Guo–Sheng equivalence & double $3$-Lie algebra**
   (`PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair`,
   `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_coalgebra`,
   `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_dual`,
   `PaperLib.LinearMap.doubleThreeLieBracket`,
   `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieBracket_doubleThreeLieBracket`).
3. **Du–Bai–Guo $4$-dimensional witness** (`PaperLib.LinearMap.duThreeLieCobracket`,
   `PaperLib.LinearMap.isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket`,
   `PaperLib.LinearMap.isThreeLieCoalgebra_duThreeLieCobracket`,
   `PaperLib.LinearMap.dualThreeLieBracket_duThreeLieCobracket_proj`,
   `PaperLib.LinearMap.isDoubleThreeLieBialgebra_heisenberg_du`,
   `PaperLib.LinearMap.duThreeLieCobracket_ne_zero`).

## Main definitions

- `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`: Bai–Guo–Sheng double construction $3$-Lie
  bialgebra compatibility between a $3$-Lie bracket `B` and cobracket `δ`.
- `PaperLib.LinearMap.doubleThreeLieBracket`: bicrossed-sum double $3$-Lie bracket on
  `A × Module.Dual R A`.
- `PaperLib.LinearMap.duThreeLieCobracket`: four-dimensional Du–Bai–Guo $3$-Lie cobracket on
  `Fin 4 → R`.

## Main results

- `PaperLib.LinearMap.IsCoFilippovJacobi.smul`, `PaperLib.LinearMap.IsThreeLieCoalgebra.smul`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_zero`,
  `PaperLib.LinearMap.IsThreeLieBracket.isDoubleThreeLieBialgebra_zero`,
  `PaperLib.LinearMap.IsThreeLieCoalgebra.isDoubleThreeLieBialgebra_zero`: basic closure
  properties and zero witnesses for $3$-Lie coalgebras and double construction $3$-Lie bialgebras.
- `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_coalgebra`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_dual`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieBracket_doubleThreeLieBracket`:
  coordinate-free Bai–Guo–Sheng equivalence between double construction $3$-Lie bialgebras,
  coadjoint matched pairs, and the bicrossed-sum double $3$-Lie bracket.
- `PaperLib.LinearMap.isThreeLieCoalgebra_duThreeLieCobracket`,
  `PaperLib.LinearMap.isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket`,
  `PaperLib.LinearMap.dualThreeLieBracket_duThreeLieCobracket_proj`,
  `PaperLib.LinearMap.isDoubleThreeLieBialgebra_heisenberg_du`,
  `PaperLib.LinearMap.isThreeLieMatchedPair_heisenberg_du`,
  `PaperLib.LinearMap.isThreeLieBracket_doubleThreeLieBracket_heisenberg_du`,
  `PaperLib.LinearMap.duThreeLieCobracket_ne_zero`: Du–Bai–Guo four-dimensional non-trivial
  witness over any commutative ring `R`.

## References

- C. Bai, L. Guo, and Y. Sheng, *Bialgebras, the classical Yang–Baxter equation and Manin triples
  for 3-Lie algebras*, Adv. Theor. Math. Phys. **23** (2019), no. 1,
  DOI `10.4310/atmp.2019.v23.n1.a2`.
- C. Du, C. Bai, and L. Guo, *3-Lie bialgebras and 3-Lie classical Yang–Baxter equations in low
  dimensions*, Linear Multilinear Algebra **66** (2018), no. 8, 1633–1658,
  DOI `10.1080/03081087.2017.1366413`.
- V. T. Filippov, *n-Lie algebras*, Siberian Math. J. **26** (1985), no. 6, 879–891,
  DOI `10.1007/bf00969110`.
- C. Kassel, *Quantum Groups*, Springer, 1995, ISBN `0-387-94370-6`,
  DOI `10.1007/978-1-4612-0783-2`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer, 2012, ISBN `978-3-642-30361-6`,
  DOI `10.1007/978-3-642-30362-3`.
-/

public section

open scoped TensorProduct

namespace PaperLib.LinearMap

/-! ### 1. Double Construction $3$-Lie Bialgebras and Basic Closure Properties -/

section DoubleBialgebraDefs
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[simp, grind =] theorem cobracketTensor₃₁_smul (r : R) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₁ (r • δ) = r • cobracketTensor₃₁ δ :=
  _root_.TensorProduct.ext_threefold fun u₁ u₂ u₃ ↦ by
    rw [cobracketTensor₃₁_tmul, _root_.LinearMap.smul_apply, ← _root_.TensorProduct.smul_tmul',
      ← _root_.TensorProduct.smul_tmul', ← cobracketTensor₃₁_tmul, ← _root_.LinearMap.smul_apply]

@[simp, grind =] theorem cobracketTensor₃₂_smul (r : R) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₂ (r • δ) = r • cobracketTensor₃₂ δ :=
  _root_.TensorProduct.ext_threefold fun u₁ u₂ u₃ ↦ by
    rw [cobracketTensor₃₂_tmul, _root_.LinearMap.smul_apply, _root_.TensorProduct.tmul_smul,
      ← _root_.TensorProduct.smul_tmul', _root_.LinearMap.map_smul, ← cobracketTensor₃₂_tmul,
      ← _root_.LinearMap.smul_apply]

@[simp, grind =] theorem cobracketTensor₃₃_smul (r : R) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    cobracketTensor₃₃ (r • δ) = r • cobracketTensor₃₃ δ :=
  _root_.TensorProduct.ext_threefold fun u₁ u₂ u₃ ↦ by
    rw [cobracketTensor₃₃_tmul, _root_.LinearMap.smul_apply, _root_.TensorProduct.tmul_smul,
      _root_.LinearMap.map_smul, ← cobracketTensor₃₃_tmul, ← _root_.LinearMap.smul_apply]

/-- Scalar multiples of a cobracket satisfying `IsCoFilippovJacobi` satisfy
`IsCoFilippovJacobi`. -/
theorem IsCoFilippovJacobi.smul {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A} (hJ : IsCoFilippovJacobi δ)
    (r : R) : IsCoFilippovJacobi (r • δ) := isCoFilippovJacobi_iff.mpr fun x ↦ by
  simp only [cobracketTensor₃₁_smul, cobracketTensor₃₂_smul, cobracketTensor₃₃_smul,
    _root_.LinearMap.smul_apply, map_smul, smul_smul]
  rw [← smul_add, ← smul_add, isCoFilippovJacobi_iff.mp hJ x]

/-- Negating a cobracket preserves `IsCoFilippovJacobi`. -/
theorem IsCoFilippovJacobi.neg {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A} (hJ : IsCoFilippovJacobi δ) :
    IsCoFilippovJacobi (-δ) := by simpa using hJ.smul (-1 : R)

/-- Scalar multiples of a $3$-Lie coalgebra cobracket remain $3$-Lie coalgebra cobrackets. -/
theorem IsThreeLieCoalgebra.smul {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A} (hδ : IsThreeLieCoalgebra δ)
    (r : R) : IsThreeLieCoalgebra (r • δ) :=
  isThreeLieCoalgebra_iff.mpr ⟨hδ.isThreeLieCoskew.smul r, hδ.isCoFilippovJacobi.smul r⟩

/-- Negating a $3$-Lie coalgebra cobracket preserves `IsThreeLieCoalgebra`. -/
theorem IsThreeLieCoalgebra.neg {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A} (hδ : IsThreeLieCoalgebra δ) :
    IsThreeLieCoalgebra (-δ) := by simpa using hδ.smul (-1 : R)

/-- Following Bai, Guo, and Sheng, a curried trilinear bracket `B` and a linear cobracket
`δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` form a *double construction $3$-Lie bialgebra* on `A` if `B` is a
Filippov $3$-Lie bracket, `δ` defines a $3$-Lie coalgebra, and `δ (B x y z)` satisfies both the
cyclic third-slot compatibility law and the three-slot inner-derivation compatibility law. -/
def IsDoubleThreeLieBialgebra (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) : Prop :=
  IsThreeLieBracket B ∧ IsThreeLieCoalgebra δ ∧
    (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B z x) (δ y) +
      PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B x y) (δ z)) ∧
    (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd B y z) (δ x))

/-- Definitional unfolding of `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
theorem isDoubleThreeLieBialgebra_def (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    IsDoubleThreeLieBialgebra B δ = (IsThreeLieBracket B ∧ IsThreeLieCoalgebra δ ∧
      (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B z x) (δ y) +
        PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B x y) (δ z)) ∧
      (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd B y z) (δ x))) := by rfl

/-- The zero bracket and zero cobracket form a double construction $3$-Lie bialgebra. -/
theorem isDoubleThreeLieBialgebra_zero :
    IsDoubleThreeLieBialgebra (0 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
      (0 : A →ₗ[R] A ⊗[R] A ⊗[R] A) :=
  ⟨isThreeLieBracket_zero, isThreeLieCoalgebra_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

section ImplicitBDelta
variable {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}

/-- Pointwise characterization of `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
@[grind =] theorem isDoubleThreeLieBialgebra_iff :
    IsDoubleThreeLieBialgebra B δ ↔ IsThreeLieBracket B ∧ IsThreeLieCoalgebra δ ∧
      (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B z x) (δ y) +
        PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B x y) (δ z)) ∧
      (∀ x y z : A, δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd B y z) (δ x) +
        PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd B y z) (δ x)) := by exact Iff.rfl

/-- Underlying $3$-Lie bracket property from `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.isThreeLieBracket (h : IsDoubleThreeLieBialgebra B δ) :
    IsThreeLieBracket B := h.1

/-- Underlying $3$-Lie coalgebra property from `PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.isThreeLieCoalgebra (h : IsDoubleThreeLieBialgebra B δ) :
    IsThreeLieCoalgebra δ := h.2.1

/-- Cyclic third-slot cobracket–bracket compatibility from
`PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.cobracket_bracket_cyclic (h : IsDoubleThreeLieBialgebra B δ)
    (x y z : A) :
    δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B z x) (δ y) +
      PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B x y) (δ z) := h.2.2.1 x y z

/-- Three-slot inner-derivation cobracket–bracket compatibility from
`PaperLib.LinearMap.IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.cobracket_bracket_derivation (h : IsDoubleThreeLieBialgebra B δ)
    (x y z : A) :
    δ (B x y z) = PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd B y z) (δ x) +
      PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd B y z) (δ x) := h.2.2.2 x y z

/-- Any $3$-Lie bracket `B` forms a double construction $3$-Lie bialgebra with the zero
cobracket `0`. -/
theorem IsThreeLieBracket.isDoubleThreeLieBialgebra_zero (hB : IsThreeLieBracket B) :
    IsDoubleThreeLieBialgebra B 0 :=
  ⟨hB, isThreeLieCoalgebra_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Any $3$-Lie coalgebra `(A, δ)` forms a double construction $3$-Lie bialgebra with the zero
bracket `0`. -/
theorem IsThreeLieCoalgebra.isDoubleThreeLieBialgebra_zero (hδ : IsThreeLieCoalgebra δ) :
    IsDoubleThreeLieBialgebra 0 δ := by
  have had : ∀ y z : A, threeLieAd (0 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) y z = 0 := fun _ _ ↦ by
    rw [threeLieAd_def]; rfl
  exact ⟨isThreeLieBracket_zero, hδ, fun _ _ _ ↦ by simp [had], fun _ _ _ ↦ by simp [had]⟩

/-- Rescaling the $3$-Lie bracket `B` by `r : R` preserves `IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.smul_left (h : IsDoubleThreeLieBialgebra B δ) (r : R) :
    IsDoubleThreeLieBialgebra (r • B) δ := by
  have had : ∀ y z : A, threeLieAd (r • B) y z = r • threeLieAd B y z := fun _ _ ↦ by
    rw [threeLieAd_def, threeLieAd_def]; rfl
  refine ⟨h.isThreeLieBracket.smul r, h.isThreeLieCoalgebra, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [_root_.LinearMap.smul_apply, _root_.LinearMap.smul_apply, _root_.LinearMap.smul_apply,
      map_smul, h.cobracket_bracket_cyclic x y z, smul_add, smul_add]
    simp only [had, map_smul, _root_.LinearMap.smul_apply]
  · rw [_root_.LinearMap.smul_apply, _root_.LinearMap.smul_apply, _root_.LinearMap.smul_apply,
      map_smul, h.cobracket_bracket_derivation x y z, smul_add, smul_add]
    simp only [had, map_smul, _root_.LinearMap.smul_apply]

/-- Rescaling the $3$-Lie cobracket `δ` by `r : R` preserves `IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.smul_right (h : IsDoubleThreeLieBialgebra B δ) (r : R) :
    IsDoubleThreeLieBialgebra B (r • δ) := by
  refine ⟨h.isThreeLieBracket, h.isThreeLieCoalgebra.smul r, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [_root_.LinearMap.smul_apply, h.cobracket_bracket_cyclic x y z, smul_add, smul_add]
    simp only [_root_.LinearMap.smul_apply, map_smul]
  · rw [_root_.LinearMap.smul_apply, h.cobracket_bracket_derivation x y z, smul_add, smul_add]
    simp only [_root_.LinearMap.smul_apply, map_smul]

/-- Independent scalar rescaling of `B` and `δ` preserves `IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.smul (h : IsDoubleThreeLieBialgebra B δ) (r s : R) :
    IsDoubleThreeLieBialgebra (r • B) (s • δ) := (h.smul_left r).smul_right s

/-- Negating the $3$-Lie bracket `B` preserves `IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.neg_left (h : IsDoubleThreeLieBialgebra B δ) :
    IsDoubleThreeLieBialgebra (-B) δ := by simpa using h.smul_left (-1 : R)

/-- Negating the $3$-Lie cobracket `δ` preserves `IsDoubleThreeLieBialgebra`. -/
theorem IsDoubleThreeLieBialgebra.neg_right (h : IsDoubleThreeLieBialgebra B δ) :
    IsDoubleThreeLieBialgebra B (-δ) := by simpa using h.smul_right (-1 : R)
end ImplicitBDelta
end DoubleBialgebraDefs

/-! ### 2. Coordinate-Free Bai–Guo–Sheng Equivalence and Double $3$-Lie Bracket -/

section BaiGuoShengEquivalence
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma threeLieCoadjoint_eq_neg_comp (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (y z : A) (ξ : Module.Dual R A) :
    ξ ∘ₗ threeLieAd B y z = -threeLieCoadjoint B y z ξ := by ext u; simp

private lemma evalPair₃_mapTensor₃₁_threeLieAd (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (y z x : A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃
        (PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd B y z) (δ x)) =
      -dualThreeLieBracket δ (threeLieCoadjoint B y z ξ₁) ξ₂ ξ₃ x := by
  rw [PaperLib.TensorProduct.evalPair₃_mapTensor₃₁, threeLieCoadjoint_eq_neg_comp, map_neg,
    _root_.LinearMap.neg_apply, _root_.LinearMap.neg_apply, _root_.LinearMap.neg_apply,
    dualThreeLieBracket_apply]

private lemma evalPair₃_mapTensor₃₂_threeLieAd (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (y z x : A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃
        (PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd B y z) (δ x)) =
      -dualThreeLieBracket δ ξ₁ (threeLieCoadjoint B y z ξ₂) ξ₃ x := by
  rw [PaperLib.TensorProduct.evalPair₃_mapTensor₃₂, threeLieCoadjoint_eq_neg_comp, map_neg,
    _root_.LinearMap.neg_apply, _root_.LinearMap.neg_apply, dualThreeLieBracket_apply]

private lemma evalPair₃_mapTensor₃₃_threeLieAd (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) (y z x : A) (ξ₁ ξ₂ ξ₃ : Module.Dual R A) :
    PaperLib.TensorProduct.evalPair₃ ξ₁ ξ₂ ξ₃
        (PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd B y z) (δ x)) =
      -dualThreeLieBracket δ ξ₁ ξ₂ (threeLieCoadjoint B y z ξ₃) x := by
  rw [PaperLib.TensorProduct.evalPair₃_mapTensor₃₃, threeLieCoadjoint_eq_neg_comp, map_neg,
    _root_.LinearMap.neg_apply, dualThreeLieBracket_apply]

variable (R) in
private lemma eq_of_forall_dual_eq [Module.IsReflexive R A] {x₁ x₂ : A}
    (h : ∀ ζ : Module.Dual R A, ζ x₁ = ζ x₂) : x₁ = x₂ :=
  (Module.evalEquiv R A).injective (_root_.LinearMap.ext h)

private lemma pair_bracket_evalThreeLieCoadjoint [Module.IsReflexive R A]
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} (hB : IsSkewTrilinear B)
    (BDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (η₁ η₂ ζ : Module.Dual R A) (x y z : A) :
    ζ (B (evalThreeLieCoadjoint BDual η₁ η₂ x) y z) =
      BDual η₁ η₂ (threeLieCoadjoint B y z ζ) x := by
  rw [hB.cyclic (evalThreeLieCoadjoint BDual η₁ η₂ x) y z,
    ← neg_neg (ζ (B y z (evalThreeLieCoadjoint BDual η₁ η₂ x))), ← threeLieCoadjoint_apply,
    pair_evalThreeLieCoadjoint, neg_neg]

/-- The bicrossed-sum *double $3$-Lie bracket* `A ⋈ A*` on `A × Module.Dual R A` built from a
trilinear operation `B` on `A` and a cobracket `δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` via the coadjoint
action `threeLieCoadjoint B` and the reflexive coadjoint action
`evalThreeLieCoadjoint (dualThreeLieBracket δ)`. -/
noncomputable def doubleThreeLieBracket [Module.IsReflexive R A]
    (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R]
      (A × Module.Dual R A) →ₗ[R] A × Module.Dual R A :=
  matchedPairThreeLie B (dualThreeLieBracket δ) (threeLieCoadjoint B)
    (evalThreeLieCoadjoint (dualThreeLieBracket δ))

/-- Definitional unfolding of `PaperLib.LinearMap.doubleThreeLieBracket`. -/
theorem doubleThreeLieBracket_def [Module.IsReflexive R A]
    (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A) :
    doubleThreeLieBracket B δ =
      matchedPairThreeLie B (dualThreeLieBracket δ) (threeLieCoadjoint B)
        (evalThreeLieCoadjoint (dualThreeLieBracket δ)) := by rfl

@[simp, grind =] theorem doubleThreeLieBracket_apply [Module.IsReflexive R A]
    (B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A ⊗[R] A)
    (p₁ p₂ p₃ : A × Module.Dual R A) :
    doubleThreeLieBracket B δ p₁ p₂ p₃ =
      (B p₁.1 p₂.1 p₃.1 + evalThreeLieCoadjoint (dualThreeLieBracket δ) p₁.2 p₂.2 p₃.1 -
          evalThreeLieCoadjoint (dualThreeLieBracket δ) p₁.2 p₃.2 p₂.1 +
          evalThreeLieCoadjoint (dualThreeLieBracket δ) p₂.2 p₃.2 p₁.1,
        dualThreeLieBracket δ p₁.2 p₂.2 p₃.2 + threeLieCoadjoint B p₁.1 p₂.1 p₃.2 -
          threeLieCoadjoint B p₁.1 p₃.1 p₂.2 + threeLieCoadjoint B p₂.1 p₃.1 p₁.2) := by
  simp only [doubleThreeLieBracket, matchedPairThreeLie_apply]

section FreeFinite
variable [Module.Free R A] [Module.Finite R A]

private lemma bialgebra_matchedPair_compat₂
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hB : IsThreeLieBracket B) (hδ_dual : IsThreeLieBracket (dualThreeLieBracket δ))
    (hbi : IsDoubleThreeLieBialgebra B δ) (x₁ x₂ x₄ : A) (η₃ η₅ : Module.Dual R A) :
    -evalThreeLieCoadjoint (dualThreeLieBracket δ) (threeLieCoadjoint B x₁ x₂ η₃) η₅ x₄ =
      -evalThreeLieCoadjoint (dualThreeLieBracket δ) (threeLieCoadjoint B x₁ x₄ η₅) η₃ x₂ +
        evalThreeLieCoadjoint (dualThreeLieBracket δ) (threeLieCoadjoint B x₂ x₄ η₅) η₃ x₁ -
        B x₁ x₂ (evalThreeLieCoadjoint (dualThreeLieBracket δ) η₃ η₅ x₄) := by
  have hs := hB.isSkewTrilinear; have hs_dual := hδ_dual.isSkewTrilinear
  have hρA_skew := hB.isThreeLieRep_threeLieCoadjoint.skew
  refine eq_of_forall_dual_eq R fun ζ ↦ ?_
  simp only [map_sub, map_add, map_neg, pair_evalThreeLieCoadjoint, neg_neg,
    hs.cyclic' x₁ x₂ (evalThreeLieCoadjoint (dualThreeLieBracket δ) η₃ η₅ x₄),
    pair_bracket_evalThreeLieCoadjoint hs (dualThreeLieBracket δ)]
  have hII := congrArg (PaperLib.TensorProduct.evalPair₃ η₃ η₅ ζ)
    (hbi.cobracket_bracket_derivation x₄ x₁ x₂)
  rw [hs.cyclic x₄ x₁ x₂, map_add, map_add, evalPair₃_mapTensor₃₃_threeLieAd,
    evalPair₃_mapTensor₃₂_threeLieAd, evalPair₃_mapTensor₃₁_threeLieAd,
    ← dualThreeLieBracket_apply] at hII
  have hI := congrArg (fun t ↦ -PaperLib.TensorProduct.evalPair₃ η₃ ζ η₅ t)
    (hbi.cobracket_bracket_cyclic x₁ x₂ x₄)
  simp only [map_add, evalPair₃_mapTensor₃₃_threeLieAd, ← dualThreeLieBracket_apply,
    hs_dual.skew₂₃ η₃ ζ η₅, _root_.LinearMap.neg_apply, neg_neg, neg_add_rev] at hI
  have hdiff := hII.symm.trans hI
  rw [hs_dual.skew₂₃ η₃ ζ (threeLieCoadjoint B x₁ x₂ η₅),
    hs_dual.cyclic' η₃ ζ (threeLieCoadjoint B x₂ x₄ η₅),
    hs_dual.cyclic' η₃ ζ (threeLieCoadjoint B x₄ x₁ η₅), hρA_skew x₄ x₁] at hdiff
  simp only [_root_.LinearMap.neg_apply, map_neg] at hdiff
  exact eq_of_sub_eq_zero (by linear_combination -hdiff)

private lemma bialgebra_matchedPair_compat₅
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hB : IsThreeLieBracket B) (hδ_dual : IsThreeLieBracket (dualThreeLieBracket δ))
    (hbi : IsDoubleThreeLieBialgebra B δ) (x₃ x₅ : A) (η₁ η₂ η₄ : Module.Dual R A) :
    -threeLieCoadjoint B (evalThreeLieCoadjoint (dualThreeLieBracket δ) η₁ η₂ x₃) x₅ η₄ =
      -threeLieCoadjoint B (evalThreeLieCoadjoint (dualThreeLieBracket δ) η₁ η₄ x₅) x₃ η₂ +
        threeLieCoadjoint B (evalThreeLieCoadjoint (dualThreeLieBracket δ) η₂ η₄ x₅) x₃ η₁ -
        dualThreeLieBracket δ η₁ η₂ (threeLieCoadjoint B x₃ x₅ η₄) := by
  have hs := hB.isSkewTrilinear; have hs_dual := hδ_dual.isSkewTrilinear
  have hρA_skew := hB.isThreeLieRep_threeLieCoadjoint.skew
  ext x₁
  simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.add_apply, _root_.LinearMap.neg_apply,
    threeLieCoadjoint_apply, neg_neg, pair_bracket_evalThreeLieCoadjoint hs (dualThreeLieBracket δ)]
  have hII := congrArg (PaperLib.TensorProduct.evalPair₃ η₁ η₂ η₄)
    (hbi.cobracket_bracket_derivation x₅ x₃ x₁)
  rw [map_add, map_add, evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₂_threeLieAd,
    evalPair₃_mapTensor₃₁_threeLieAd, ← dualThreeLieBracket_apply] at hII
  have hI := congrArg (PaperLib.TensorProduct.evalPair₃ η₁ η₂ η₄)
    (hbi.cobracket_bracket_cyclic x₅ x₃ x₁)
  rw [map_add, map_add, evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₃_threeLieAd,
    evalPair₃_mapTensor₃₃_threeLieAd, ← dualThreeLieBracket_apply] at hI
  have hdiff := hII.symm.trans hI
  rw [hs_dual.cyclic (threeLieCoadjoint B x₃ x₁ η₁) η₂ η₄,
    hs_dual.skew₂₃ η₁ (threeLieCoadjoint B x₃ x₁ η₂) η₄,
    hρA_skew x₁ x₅, hρA_skew x₅ x₃] at hdiff
  simp only [_root_.LinearMap.neg_apply, map_neg, neg_neg] at hdiff
  exact eq_of_sub_eq_zero (by linear_combination -hdiff)

/-- **Bai–Guo–Sheng Equivalence**: over a finitely generated free `R`-module `A`, given a
Filippov $3$-Lie bracket `B` on `A` and a cobracket `δ : A →ₗ[R] A ⊗[R] A ⊗[R] A` whose dual
bracket `dualThreeLieBracket δ` is a $3$-Lie bracket on `Module.Dual R A`, `(A, B, δ)` is a double
construction $3$-Lie bialgebra if and only if
`(A, Module.Dual R A, threeLieCoadjoint B, evalThreeLieCoadjoint (dualThreeLieBracket δ))` is a
matched pair of $3$-Lie algebras. -/
theorem isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hB : IsThreeLieBracket B) (hδ_dual : IsThreeLieBracket (dualThreeLieBracket δ)) :
    IsDoubleThreeLieBialgebra B δ ↔
      IsThreeLieMatchedPair B (dualThreeLieBracket δ) (threeLieCoadjoint B)
        (evalThreeLieCoadjoint (dualThreeLieBracket δ)) := by
  let ρB := evalThreeLieCoadjoint (dualThreeLieBracket δ)
  have hs := hB.isSkewTrilinear; have hs_dual := hδ_dual.isSkewTrilinear
  refine ⟨fun hbi ↦ isThreeLieMatchedPair_iff.mpr ⟨hB.isThreeLieRep_threeLieCoadjoint,
      hδ_dual.isThreeLieRep_evalThreeLieCoadjoint,
      fun x₁ x₂ x₃ η₄ η₅ ↦ ?_, bialgebra_matchedPair_compat₂ hB hδ_dual hbi,
      fun x₁ x₄ x₅ η₂ η₃ ↦ ?_, fun x₄ x₅ η₁ η₂ η₃ ↦ ?_,
      bialgebra_matchedPair_compat₅ hB hδ_dual hbi, fun x₂ x₃ η₁ η₄ η₅ ↦ ?_⟩,
    fun hmp ↦ ⟨hB, hδ_dual.isThreeLieCoalgebra_of_dual,
      fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₄ x₅ ↦ ?_⟩⟩
  · refine eq_of_forall_dual_eq R fun ζ ↦ ?_
    rw [map_add, map_add, hs.cyclic x₁ (ρB η₄ η₅ x₂) x₃, hs.cyclic' x₁ x₂ (ρB η₄ η₅ x₃),
      pair_evalThreeLieCoadjoint, pair_bracket_evalThreeLieCoadjoint hs,
      pair_bracket_evalThreeLieCoadjoint hs, pair_bracket_evalThreeLieCoadjoint hs,
      dualThreeLieBracket_apply δ η₄ η₅ ζ (B x₁ x₂ x₃),
      hbi.cobracket_bracket_cyclic x₁ x₂ x₃, map_add, map_add,
      evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₃_threeLieAd,
      evalPair₃_mapTensor₃₃_threeLieAd]; abel
  · refine eq_of_forall_dual_eq R fun ζ ↦ ?_
    rw [map_add, map_add, pair_bracket_evalThreeLieCoadjoint hs, pair_evalThreeLieCoadjoint,
      pair_evalThreeLieCoadjoint, pair_evalThreeLieCoadjoint,
      dualThreeLieBracket_apply δ η₂ η₃ ζ (B x₁ x₄ x₅),
      hbi.cobracket_bracket_derivation x₁ x₄ x₅, map_add, map_add,
      evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₂_threeLieAd,
      evalPair₃_mapTensor₃₁_threeLieAd]; abel
  · ext x₁; simp only [_root_.LinearMap.add_apply, threeLieCoadjoint_apply]
    rw [hs.cyclic' x₄ x₅ x₁, dualThreeLieBracket_apply δ η₁ η₂ η₃ (B x₁ x₄ x₅),
      hbi.cobracket_bracket_derivation x₁ x₄ x₅, map_add, map_add,
      evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₂_threeLieAd,
      evalPair₃_mapTensor₃₁_threeLieAd]; abel
  · ext x₁; simp only [_root_.LinearMap.add_apply, threeLieCoadjoint_apply]
    rw [hs_dual.cyclic (threeLieCoadjoint B x₂ x₃ η₁) η₄ η₅,
      hs_dual.cyclic η₁ η₄ η₅, hs.cyclic' x₂ x₃ x₁, hs.cyclic x₂ (ρB η₄ η₅ x₃) x₁,
      pair_bracket_evalThreeLieCoadjoint hs, pair_bracket_evalThreeLieCoadjoint hs,
      dualThreeLieBracket_apply δ η₄ η₅ η₁ (B x₁ x₂ x₃),
      hbi.cobracket_bracket_cyclic x₁ x₂ x₃, map_add, map_add,
      evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₃_threeLieAd,
      evalPair₃_mapTensor₃₃_threeLieAd]; abel
  · refine PaperLib.TensorProduct.ext_of_evalPair₃ fun η₄ η₅ ζ ↦ ?_
    have h₁ := congrArg ζ (hmp.compat₁ x₁ x₂ x₃ η₄ η₅)
    rw [map_add, map_add, hs.cyclic x₁ (ρB η₄ η₅ x₂) x₃, hs.cyclic' x₁ x₂ (ρB η₄ η₅ x₃),
      pair_evalThreeLieCoadjoint, pair_bracket_evalThreeLieCoadjoint hs,
      pair_bracket_evalThreeLieCoadjoint hs, pair_bracket_evalThreeLieCoadjoint hs,
      dualThreeLieBracket_apply δ η₄ η₅ ζ (B x₁ x₂ x₃)] at h₁
    rw [map_add, map_add, evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₃_threeLieAd,
      evalPair₃_mapTensor₃₃_threeLieAd]
    exact eq_of_sub_eq_zero (by linear_combination -h₁)
  · refine PaperLib.TensorProduct.ext_of_evalPair₃ fun η₂ η₃ ζ ↦ ?_
    have h₃ := congrArg ζ (hmp.compat₃ x₁ x₄ x₅ η₂ η₃)
    rw [map_add, map_add, pair_bracket_evalThreeLieCoadjoint hs, pair_evalThreeLieCoadjoint,
      pair_evalThreeLieCoadjoint, pair_evalThreeLieCoadjoint,
      dualThreeLieBracket_apply δ η₂ η₃ ζ (B x₁ x₄ x₅)] at h₃
    rw [map_add, map_add, evalPair₃_mapTensor₃₃_threeLieAd, evalPair₃_mapTensor₃₂_threeLieAd,
      evalPair₃_mapTensor₃₁_threeLieAd]
    exact eq_of_sub_eq_zero (by linear_combination h₃)

/-- Forward projection of `isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair`: a double
construction $3$-Lie bialgebra whose dual operation is a $3$-Lie bracket yields a coadjoint
matched pair. -/
theorem IsDoubleThreeLieBialgebra.isThreeLieMatchedPair
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hbi : IsDoubleThreeLieBialgebra B δ) (hδ_dual : IsThreeLieBracket (dualThreeLieBracket δ)) :
    IsThreeLieMatchedPair B (dualThreeLieBracket δ) (threeLieCoadjoint B)
      (evalThreeLieCoadjoint (dualThreeLieBracket δ)) :=
  (isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair hbi.isThreeLieBracket hδ_dual).mp hbi

/-- Over a finitely generated free `R`-module `A` with `2`-torsion-free dual `Module.Dual R A`,
given a $3$-Lie bracket `B` and a $3$-Lie coalgebra cobracket `δ` on `A`, `(A, B, δ)` is a double
construction $3$-Lie bialgebra if and only if
`(A, Module.Dual R A, threeLieCoadjoint B, evalThreeLieCoadjoint (dualThreeLieBracket δ))` is a
matched pair of $3$-Lie algebras. -/
theorem isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_coalgebra
    [NoZeroSMulDivisors ℕ (Module.Dual R A)]
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hB : IsThreeLieBracket B) (hδ : IsThreeLieCoalgebra δ) :
    IsDoubleThreeLieBialgebra B δ ↔
      IsThreeLieMatchedPair B (dualThreeLieBracket δ) (threeLieCoadjoint B)
        (evalThreeLieCoadjoint (dualThreeLieBracket δ)) :=
  isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair hB hδ.isThreeLieBracket_dualThreeLieBracket

/-- Over a finitely generated free `R`-module `A` with `2`-torsion-free dual `Module.Dual R A`,
every double construction $3$-Lie bialgebra `(A, B, δ)` induces a coadjoint matched pair of
$3$-Lie algebras. -/
theorem IsDoubleThreeLieBialgebra.isThreeLieMatchedPair_of_coalgebra
    [NoZeroSMulDivisors ℕ (Module.Dual R A)]
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hbi : IsDoubleThreeLieBialgebra B δ) :
    IsThreeLieMatchedPair B (dualThreeLieBracket δ) (threeLieCoadjoint B)
      (evalThreeLieCoadjoint (dualThreeLieBracket δ)) :=
  hbi.isThreeLieMatchedPair hbi.isThreeLieCoalgebra.isThreeLieBracket_dualThreeLieBracket

/-- Variant of `PaperLib.LinearMap.isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair` for any dual
$3$-Lie bracket `Bdual` satisfying
`∀ ξ η ζ x, Bdual ξ η ζ x = PaperLib.TensorProduct.evalPair₃ ξ η ζ (δ x)`. -/
theorem isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair_of_dual
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    {Bdual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hB : IsThreeLieBracket B) (hBdual : IsThreeLieBracket Bdual)
    (hBdual_eq : ∀ (ξ η ζ : Module.Dual R A) (x : A),
      Bdual ξ η ζ x = PaperLib.TensorProduct.evalPair₃ ξ η ζ (δ x)) :
    IsDoubleThreeLieBialgebra B δ ↔
      IsThreeLieMatchedPair B Bdual (threeLieCoadjoint B) (evalThreeLieCoadjoint Bdual) := by
  have heq : Bdual = dualThreeLieBracket δ := by
    ext ξ η ζ x; rw [dualThreeLieBracket_apply]; exact hBdual_eq ξ η ζ x
  rw [heq] at hBdual ⊢
  exact isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair hB hBdual

/-- Over a finitely generated free `R`-module `A`, given a $3$-Lie bracket `B` on `A` and a
cobracket `δ` whose dual bracket `dualThreeLieBracket δ` is a $3$-Lie bracket, `(A, B, δ)` is a
double construction $3$-Lie bialgebra if and only if `doubleThreeLieBracket B δ` is a $3$-Lie
bracket on `A × Module.Dual R A`. -/
theorem isDoubleThreeLieBialgebra_iff_isThreeLieBracket_doubleThreeLieBracket
    {B : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {δ : A →ₗ[R] A ⊗[R] A ⊗[R] A}
    (hB : IsThreeLieBracket B) (hδ_dual : IsThreeLieBracket (dualThreeLieBracket δ)) :
    IsDoubleThreeLieBialgebra B δ ↔ IsThreeLieBracket (doubleThreeLieBracket B δ) := by
  rw [isDoubleThreeLieBialgebra_iff_isThreeLieMatchedPair hB hδ_dual, doubleThreeLieBracket_def,
    isThreeLieBracket_matchedPairThreeLie_iff hB hδ_dual]
end FreeFinite
end BaiGuoShengEquivalence

/-! ### 3. Du–Bai–Guo Four-Dimensional Double Construction $3$-Lie Bialgebra Witness -/

section DuFourDimWitness
variable (R : Type*) [CommRing R]

/-- The Du–Bai–Guo $4$-dimensional $3$-Lie cobracket on `Fin 4 → R`, mapping `v` to
`v 1 • (e₀ ∧ e₂ ∧ e₃)` where `eᵢ = Pi.single i 1` and
`e₀ ∧ e₂ ∧ e₃ = e₀ ⊗ₜ e₂ ⊗ₜ e₃ + e₂ ⊗ₜ e₃ ⊗ₜ e₀ + e₃ ⊗ₜ e₀ ⊗ₜ e₂ - e₂ ⊗ₜ e₀ ⊗ₜ e₃ -
e₀ ⊗ₜ e₃ ⊗ₜ e₂ - e₃ ⊗ₜ e₂ ⊗ₜ e₀`. -/
def duThreeLieCobracket :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) :=
  _root_.LinearMap.toSpanSingleton R _
    (Pi.single 0 (1 : R) ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 +
      Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 +
      Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 2 1 -
      Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 -
      Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 -
      Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1) ∘ₗ _root_.LinearMap.proj 1

/-- Definitional unfolding of `PaperLib.LinearMap.duThreeLieCobracket`. -/
theorem duThreeLieCobracket_def :
    duThreeLieCobracket R =
      _root_.LinearMap.toSpanSingleton R _
        (Pi.single 0 (1 : R) ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 +
          Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 +
          Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 2 1 -
          Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 -
          Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 -
          Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1) ∘ₗ _root_.LinearMap.proj 1 := by
  rfl

@[simp, grind =] theorem duThreeLieCobracket_apply (v : Fin 4 → R) :
    duThreeLieCobracket R v =
      v 1 • (Pi.single 0 (1 : R) ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 +
        Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 +
        Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 2 1 -
        Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 -
        Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 -
        Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1) := by rfl

/-- Evaluation of `duThreeLieCobracket R` on `Pi.single 1 1` yields `e₀ ∧ e₂ ∧ e₃`. -/
@[grind =] theorem duThreeLieCobracket_single_one :
    duThreeLieCobracket R (Pi.single 1 1) =
      Pi.single 0 (1 : R) ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 +
        Pi.single 2 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 +
        Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 2 1 -
        Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 -
        Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 -
        Pi.single 3 1 ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 := by
  rw [duThreeLieCobracket_apply, Pi.single_eq_same, one_smul]

/-- `duThreeLieCobracket R` vanishes on `Pi.single i r` whenever `i ≠ 1`. -/
theorem duThreeLieCobracket_single_of_ne {i : Fin 4} (hi : i ≠ 1) (r : R) :
    duThreeLieCobracket R (Pi.single i r) = 0 := by
  rw [duThreeLieCobracket_apply, Pi.single_eq_of_ne hi.symm, zero_smul]

/-- `duThreeLieCobracket R` vanishes on `e₀ = Pi.single 0 1`. -/
@[grind =] theorem duThreeLieCobracket_single_zero :
    duThreeLieCobracket R (Pi.single 0 1) = 0 :=
  duThreeLieCobracket_single_of_ne R (by decide) 1

/-- `duThreeLieCobracket R` vanishes on `e₂ = Pi.single 2 1`. -/
@[grind =] theorem duThreeLieCobracket_single_two :
    duThreeLieCobracket R (Pi.single 2 1) = 0 :=
  duThreeLieCobracket_single_of_ne R (by decide) 1

/-- `duThreeLieCobracket R` vanishes on `e₃ = Pi.single 3 1`. -/
@[grind =] theorem duThreeLieCobracket_single_three :
    duThreeLieCobracket R (Pi.single 3 1) = 0 :=
  duThreeLieCobracket_single_of_ne R (by decide) 1

/-- The dual operation `dualThreeLieBracket (duThreeLieCobracket R)` is a Filippov $3$-Lie bracket
on `Module.Dual R (Fin 4 → R)` over any commutative ring `R`. -/
theorem isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket :
    IsThreeLieBracket (dualThreeLieBracket (duThreeLieCobracket R)) := by
  have hvan : ∀ (α β γ : Module.Dual R (Fin 4 → R)) (i : Fin 4), i ≠ 1 →
      dualThreeLieBracket (duThreeLieCobracket R) α β γ (Pi.single i 1) = 0 :=
    fun α β γ _ hi ↦ by
      rw [dualThreeLieBracket_apply, duThreeLieCobracket_single_of_ne R hi, map_zero]
  have h0 : (0 : Fin 4) ≠ 1 := by decide
  have h2 : (2 : Fin 4) ≠ 1 := by decide
  have h3 : (3 : Fin 4) ≠ 1 := by decide
  refine isThreeLieBracket_iff.mpr ⟨isSkewTrilinear_iff.mpr
      ⟨fun ξ η ↦ _root_.LinearMap.ext fun v ↦ ?_, fun ξ η ↦ _root_.LinearMap.ext fun v ↦ ?_⟩,
    fun ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ↦ _root_.LinearMap.ext fun v ↦ ?_⟩
  · simp only [dualThreeLieBracket_apply, duThreeLieCobracket_apply, _root_.LinearMap.zero_apply,
      map_smul, map_sub, map_add, PaperLib.TensorProduct.evalPair₃_tmul, smul_eq_mul]; ring
  · simp only [dualThreeLieBracket_apply, duThreeLieCobracket_apply, _root_.LinearMap.zero_apply,
      map_smul, map_sub, map_add, PaperLib.TensorProduct.evalPair₃_tmul, smul_eq_mul]; ring
  · simp only [_root_.LinearMap.add_apply, dualThreeLieBracket_apply, duThreeLieCobracket_apply,
      map_smul, map_sub, map_add, PaperLib.TensorProduct.evalPair₃_tmul, smul_eq_mul,
      hvan _ _ _ 0 h0, hvan _ _ _ 2 h2, hvan _ _ _ 3 h3]; ring

/-- `duThreeLieCobracket R` defines a $3$-Lie coalgebra on `Fin 4 → R` over any commutative ring
`R`. -/
theorem isThreeLieCoalgebra_duThreeLieCobracket : IsThreeLieCoalgebra (duThreeLieCobracket R) :=
  (isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket R).isThreeLieCoalgebra_of_dual

/-- Dual basis evaluation `[e₀*, e₂*, e₃*]* = e₁*` for `duThreeLieCobracket R` on coordinate
projections `_root_.LinearMap.proj i`. -/
@[grind =] theorem dualThreeLieBracket_duThreeLieCobracket_proj :
    dualThreeLieBracket (duThreeLieCobracket R)
      (_root_.LinearMap.proj 0) (_root_.LinearMap.proj 2) (_root_.LinearMap.proj 3) =
        _root_.LinearMap.proj 1 := by
  refine _root_.LinearMap.ext fun v ↦ ?_
  simp only [dualThreeLieBracket_apply, duThreeLieCobracket_apply, map_smul, map_sub, map_add,
    PaperLib.TensorProduct.evalPair₃_tmul, _root_.LinearMap.proj_apply, smul_eq_mul]
  have h00 : (Pi.single 0 (1 : R) : Fin 4 → R) 0 = 1 := Pi.single_eq_same 0 1
  have h22 : (Pi.single 2 (1 : R) : Fin 4 → R) 2 = 1 := Pi.single_eq_same 2 1
  have h33 : (Pi.single 3 (1 : R) : Fin 4 → R) 3 = 1 := Pi.single_eq_same 3 1
  have h20 : (Pi.single 2 (1 : R) : Fin 4 → R) 0 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h30 : (Pi.single 3 (1 : R) : Fin 4 → R) 0 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h02 : (Pi.single 0 (1 : R) : Fin 4 → R) 2 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h32 : (Pi.single 3 (1 : R) : Fin 4 → R) 2 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h03 : (Pi.single 0 (1 : R) : Fin 4 → R) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h23 : (Pi.single 2 (1 : R) : Fin 4 → R) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
  rw [h00, h22, h33, h20, h30, h02, h32, h03, h23]; ring

private lemma heisenbergThreeLie_ad_single_zero (y z : Fin 4 → R) :
    threeLieAd (heisenbergThreeLie R) y z (Pi.single 0 1) = 0 := by
  have h1 : (Pi.single 0 (1 : R) : Fin 4 → R) 1 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h2 : (Pi.single 0 (1 : R) : Fin 4 → R) 2 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h3 : (Pi.single 0 (1 : R) : Fin 4 → R) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
  have hc : y 1 * (z 2 * 0 - z 3 * 0) - y 2 * (z 1 * 0 - z 3 * 0) +
      y 3 * (z 1 * 0 - z 2 * 0) = 0 := by ring
  rw [threeLieAd_apply, heisenbergThreeLie_apply, h1, h2, h3, hc, zero_smul]

private lemma heisenbergThreeLie_ad_single_two (y z : Fin 4 → R) :
    threeLieAd (heisenbergThreeLie R) y z (Pi.single 2 1) =
      (y 3 * z 1 - y 1 * z 3) • Pi.single 0 1 := by
  have h1 : (Pi.single 2 (1 : R) : Fin 4 → R) 1 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h2 : (Pi.single 2 (1 : R) : Fin 4 → R) 2 = 1 := Pi.single_eq_same 2 1
  have h3 : (Pi.single 2 (1 : R) : Fin 4 → R) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
  rw [threeLieAd_apply, heisenbergThreeLie_apply, h1, h2, h3]; congr 1; ring

private lemma heisenbergThreeLie_ad_single_three (y z : Fin 4 → R) :
    threeLieAd (heisenbergThreeLie R) y z (Pi.single 3 1) =
      (y 1 * z 2 - y 2 * z 1) • Pi.single 0 1 := by
  have h1 : (Pi.single 3 (1 : R) : Fin 4 → R) 1 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h2 : (Pi.single 3 (1 : R) : Fin 4 → R) 2 = 0 := Pi.single_eq_of_ne (by decide) 1
  have h3 : (Pi.single 3 (1 : R) : Fin 4 → R) 3 = 1 := Pi.single_eq_same 3 1
  rw [threeLieAd_apply, heisenbergThreeLie_apply, h1, h2, h3]; congr 1; ring

/-- **Du–Bai–Guo Theorem**: on `Fin 4 → R`, the nilpotent Filippov $3$-Lie bracket
`heisenbergThreeLie R` (`[e₁, e₂, e₃] = e₀`) and `duThreeLieCobracket R`
(`δ(e₁) = e₀ ∧ e₂ ∧ e₃`) form a double construction $3$-Lie bialgebra over any commutative ring
`R`. -/
theorem isDoubleThreeLieBialgebra_heisenberg_du :
    IsDoubleThreeLieBialgebra (heisenbergThreeLie R) (duThreeLieCobracket R) := by
  let w := duThreeLieCobracket R (Pi.single 1 1)
  have hw : ∀ v : Fin 4 → R, duThreeLieCobracket R v = v 1 • w := fun v ↦ by
    dsimp only [w]; rw [duThreeLieCobracket_single_one, duThreeLieCobracket_apply]
  let t₁ : (Fin 4 → R) ⊗[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) :=
    Pi.single 0 (1 : R) ⊗ₜ[R] Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 -
      Pi.single 2 1 ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 0 1
  let t₂ : (Fin 4 → R) ⊗[R] (Fin 4 → R) ⊗[R] (Fin 4 → R) :=
    Pi.single 3 (1 : R) ⊗ₜ[R] Pi.single 0 1 ⊗ₜ[R] Pi.single 0 1 -
      Pi.single 0 1 ⊗ₜ[R] Pi.single 3 1 ⊗ₜ[R] Pi.single 0 1
  have hδB : ∀ x y z : Fin 4 → R, duThreeLieCobracket R (heisenbergThreeLie R x y z) = 0 :=
    fun x y z ↦ by
      rw [heisenbergThreeLie_apply, map_smul, duThreeLieCobracket_single_zero, smul_zero]
  have hmap₃₃ : ∀ y z : Fin 4 → R,
      PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd (heisenbergThreeLie R) y z) w =
        (y 1 * z 2 - y 2 * z 1) • t₁ + (y 3 * z 1 - y 1 * z 3) • t₂ := fun y z ↦ by
    dsimp only [w, t₁, t₂]; rw [duThreeLieCobracket_single_one]
    simp only [map_sub, map_add, PaperLib.TensorProduct.mapTensor₃₃_tmul,
      heisenbergThreeLie_ad_single_zero R y z, heisenbergThreeLie_ad_single_two R y z,
      heisenbergThreeLie_ad_single_three R y z, _root_.TensorProduct.tmul_zero,
      _root_.TensorProduct.tmul_smul, smul_sub]; abel
  refine ⟨isThreeLieBracket_heisenbergThreeLie, isThreeLieCoalgebra_duThreeLieCobracket R,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hδB x y z, hw x, hw y, hw z, map_smul, map_smul, map_smul,
      hmap₃₃ y z, hmap₃₃ z x, hmap₃₃ x y]
    simp only [smul_add, smul_smul]
    have hc₁ : x 1 * (y 1 * z 2 - y 2 * z 1) + y 1 * (z 1 * x 2 - z 2 * x 1) +
        z 1 * (x 1 * y 2 - x 2 * y 1) = 0 := by ring
    have hc₂ : x 1 * (y 3 * z 1 - y 1 * z 3) + y 1 * (z 3 * x 1 - z 1 * x 3) +
        z 1 * (x 3 * y 1 - x 1 * y 3) = 0 := by ring
    symm
    calc _ = (x 1 * (y 1 * z 2 - y 2 * z 1) + y 1 * (z 1 * x 2 - z 2 * x 1) +
          z 1 * (x 1 * y 2 - x 2 * y 1)) • t₁ +
        (x 1 * (y 3 * z 1 - y 1 * z 3) + y 1 * (z 3 * x 1 - z 1 * x 3) +
          z 1 * (x 3 * y 1 - x 1 * y 3)) • t₂ := by simp only [add_smul]; abel
      _ = 0 := by rw [hc₁, hc₂, zero_smul, zero_smul, add_zero]
  · rw [hδB x y z, hw x, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
    suffices h0 :
        PaperLib.TensorProduct.mapTensor₃₃ (threeLieAd (heisenbergThreeLie R) y z) w +
          PaperLib.TensorProduct.mapTensor₃₂ (threeLieAd (heisenbergThreeLie R) y z) w +
          PaperLib.TensorProduct.mapTensor₃₁ (threeLieAd (heisenbergThreeLie R) y z) w = 0 by
      rw [h0, smul_zero]
    dsimp only [w]; rw [duThreeLieCobracket_single_one]
    simp only [map_sub, map_add, PaperLib.TensorProduct.mapTensor₃₃_tmul,
      PaperLib.TensorProduct.mapTensor₃₂_tmul, PaperLib.TensorProduct.mapTensor₃₁_tmul,
      heisenbergThreeLie_ad_single_zero R y z, heisenbergThreeLie_ad_single_two R y z,
      heisenbergThreeLie_ad_single_three R y z, _root_.TensorProduct.tmul_zero,
      _root_.TensorProduct.zero_tmul, _root_.TensorProduct.tmul_smul,
      _root_.TensorProduct.smul_tmul']; abel

/-- Coadjoint matched-pair witness on `Fin 4 → R` and `Module.Dual R (Fin 4 → R)` induced by
`(heisenbergThreeLie R, duThreeLieCobracket R)`. -/
theorem isThreeLieMatchedPair_heisenberg_du :
    IsThreeLieMatchedPair (heisenbergThreeLie R) (dualThreeLieBracket (duThreeLieCobracket R))
      (threeLieCoadjoint (heisenbergThreeLie R))
      (evalThreeLieCoadjoint (dualThreeLieBracket (duThreeLieCobracket R))) :=
  (isDoubleThreeLieBialgebra_heisenberg_du R).isThreeLieMatchedPair
    (isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket R)

/-- Eight-dimensional bicrossed-sum $3$-Lie bracket witness on
`(Fin 4 → R) × Module.Dual R (Fin 4 → R)` built from `(heisenbergThreeLie R, duThreeLieCobracket R)`
over any commutative ring `R`. -/
theorem isThreeLieBracket_doubleThreeLieBracket_heisenberg_du :
    IsThreeLieBracket (doubleThreeLieBracket (heisenbergThreeLie R) (duThreeLieCobracket R)) :=
  (isDoubleThreeLieBialgebra_iff_isThreeLieBracket_doubleThreeLieBracket
    isThreeLieBracket_heisenbergThreeLie
    (isThreeLieBracket_dualThreeLieBracket_duThreeLieCobracket R)).mp
    (isDoubleThreeLieBialgebra_heisenberg_du R)

/-- Over any nontrivial commutative ring `R`, `duThreeLieCobracket R` is nonzero. -/
theorem duThreeLieCobracket_ne_zero [Nontrivial R] : duThreeLieCobracket R ≠ 0 := by
  intro h0
  have hproj : dualThreeLieBracket (duThreeLieCobracket R)
      (_root_.LinearMap.proj 0) (_root_.LinearMap.proj 2) (_root_.LinearMap.proj 3)
        (Pi.single 1 1) = 0 := by
    rw [h0, dualThreeLieBracket_zero, _root_.LinearMap.zero_apply, _root_.LinearMap.zero_apply,
      _root_.LinearMap.zero_apply, _root_.LinearMap.zero_apply]
  rw [dualThreeLieBracket_duThreeLieCobracket_proj, _root_.LinearMap.proj_apply,
    Pi.single_eq_same] at hproj
  exact one_ne_zero hproj
end DuFourDimWitness
end PaperLib.LinearMap
