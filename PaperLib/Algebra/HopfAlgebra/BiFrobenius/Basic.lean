module

public import PaperLib.Algebra.HopfAlgebra.BiFrobenius.FrobeniusCoalgebra
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Bi-Frobenius Algebras, Antipode Bijectivity, and Doi's Criterion

Formalizes Doi and Takeuchi's theory of bi-Frobenius algebras over a field `k` under standard Lean
axioms: the canonical antipode endomorphism
$S(a) = \sum \phi(t_{(1)} a)\, t_{(2)} = t \leftharpoonup (a \rightharpoonup \phi)$, the
`PaperLib.BiFrobeniusAlgebra` structure and `PaperLib.BiFrobeniusAlgHom` /
`PaperLib.BiFrobeniusAlgEquiv` morphisms, bijectivity of the antipode, the pairing normalization
$\phi(t a) = \varepsilon(a)$ and $\phi(t) = 1$, identification of $t$ and $\phi$ as basis
generators of the right integral and right cointegral spaces, scalar rescaling
$(A, c\phi, c^{-1}t, S)$ and uniqueness up to a nonzero scalar, invariance of primitive dimension
under bi-Frobenius isomorphisms, Haim's equivalence between Hopf algebras and bialgebraic
bi-Frobenius algebras, and Doi's bijective-antipode criterion
`PaperLib.BiFrobeniusAlgebra.ofBijectiveAntipode`.

## Main definitions

- `PaperLib.BiFrobeniusAlgebra.canonicalAntipode`: the canonical $k$-linear map
  $S(a) = t \leftharpoonup (a \rightharpoonup \phi) = \sum \phi(t_{(1)} a)\, t_{(2)}$.
- `PaperLib.BiFrobeniusAlgebra`: structure on a finite-dimensional $k$-algebra and $k$-coalgebra
  `A` carrying a Frobenius functional `frobeniusFunctional` ($\phi$), a Frobenius cointegral
  element `cointegralElem` ($t$), compatibility of `1` and `ε`, and anti-homomorphism axioms for
  `PaperLib.BiFrobeniusAlgebra.antipode`.
- `PaperLib.BiFrobeniusAlgebra.antipode`, `PaperLib.BiFrobeniusAlgebra.counitAlgHom`,
  `PaperLib.BiFrobeniusAlgebra.smul`, `PaperLib.BiFrobeniusAlgebra.ofBijectiveAntipode`,
  `PaperLib.BiFrobeniusAlgebra.hopfAlgebraOfBialgebra`.
- `PaperLib.BiFrobeniusAlgHom`, `PaperLib.BiFrobeniusAlgEquiv`: morphisms and isomorphisms of
  bi-Frobenius algebras (Doi 2002).

## Main results

- `PaperLib.BiFrobeniusAlgebra.antipode_bijective`,
  `PaperLib.BiFrobeniusAlgebra.frobeniusFunctional_cointegralElem_mul`,
  `PaperLib.BiFrobeniusAlgebra.frobeniusFunctional_cointegralElem`,
  `PaperLib.BiFrobeniusAlgebra.cointegralElem_isRightIntegral`,
  `PaperLib.BiFrobeniusAlgebra.rightIntegralsFor_eq_span`,
  `PaperLib.BiFrobeniusAlgebra.frobeniusFunctional_isRightCointegral`,
  `PaperLib.BiFrobeniusAlgebra.rightCointegralsFor_eq_span`,
  `PaperLib.BiFrobeniusAlgebra.unique_params`: core structural theorems of Doi and Takeuchi (2000).
- `PaperLib.BiFrobeniusAlgEquiv.finrank_primitiveSubmodule_eq`: invariance of primitive dimension
  under bi-Frobenius isomorphisms.
- `PaperLib.BiFrobeniusAlgebra.mul_antipode_rTensor_comul_apply`: left convolution antipode
  identity for bialgebraic bi-Frobenius algebras (Haim 2007).

## References

- Y. Doi and M. Takeuchi, *Bi-Frobenius algebras*, Contemp. Math. **267** (2000), 67–97,
  doi:10.1090/conm/267/04265.
- Y. Doi, *Substructures of bi-Frobenius algebras*, J. Algebra **256** (2002), 568–582,
  doi:10.1016/S0021-8693(02)00143-6.
- M. Haim, *Group-like algebras and Hadamard products of Hopf algebras*, Int. J. Math. Math. Sci.
  (2007), Art. ID 23764, doi:10.1155/2007/23764.
- R. G. Larson and M. E. Sweedler, *An associative orthogonal bilinear form for Hopf algebras*,
  Amer. J. Math. **91** (1969), 75–94, doi:10.2307/2373270.
- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS **82**, AMS, 1993,
  doi:10.1090/cbms/082.
- D. E. Radford, *Hopf Algebras*, World Scientific, 2011, doi:10.1142/8055.
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Canonical antipode and bi-Frobenius algebra structure -/

namespace PaperLib

namespace BiFrobeniusAlgebra

section LeftAct

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- The left dual hit action of `a : A` on a linear functional `φ : A →ₗ[k] k`, given by
`(leftActFunctional φ a) x = φ (x * a)`. -/
def leftActFunctional (φ : A →ₗ[k] k) : A →ₗ[k] Module.Dual k A where
  toFun a := φ.comp (LinearMap.mulRight k a)
  map_add' a b := by
    ext x
    simp [mul_add]
  map_smul' r a := by
    ext x
    simp

@[simp, grind =]
theorem leftActFunctional_apply (φ : A →ₗ[k] k) (a x : A) :
    leftActFunctional φ a x = φ (x * a) := by
  rfl

end LeftAct

section CanonicalAntipode

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Coalgebra k A]

/-- The canonical endomorphism `S(a) = t leftharpoonup (a ⇀ φ) = ∑ φ(t_{(1)} a) t_{(2)}`
associated with a linear functional `φ : A →ₗ[k] k` and an element `t : A`. -/
noncomputable def canonicalAntipode (φ : A →ₗ[k] k) (t : A) : A →ₗ[k] A :=
  (Coalgebra.rightHitLinearMap (k := k) t).comp (leftActFunctional φ)

/-- Definitional unfolding of `PaperLib.BiFrobeniusAlgebra.canonicalAntipode`. -/
theorem canonicalAntipode_def (φ : A →ₗ[k] k) (t a : A) :
    canonicalAntipode φ t a = Coalgebra.rightHit t (leftActFunctional φ a) := by
  simp [canonicalAntipode]

@[simp, grind =]
theorem canonicalAntipode_apply (φ : A →ₗ[k] k) (t a : A) :
    canonicalAntipode φ t a = Coalgebra.rightHit t (leftActFunctional φ a) := by
  simp [canonicalAntipode]

/-- Sweedler-sum evaluation of `canonicalAntipode` in any finite representation of `Δ(t)`. -/
theorem canonicalAntipode_eq_sum (φ : A →ₗ[k] k) {t : A} {ι : Type*}
    (r : _root_.Coalgebra.Repr k t ι) (a : A) :
    canonicalAntipode φ t a = ∑ i ∈ r.index, φ (r.left i * a) • r.right i := by
  simp [Coalgebra.rightHit_eq_sum r]

end CanonicalAntipode

end BiFrobeniusAlgebra

/-- A **bi-Frobenius algebra** structure `(A, φ, t, S)` over a field `k` on a finite-dimensional
`k`-algebra and `k`-coalgebra `A` consists of a Frobenius functional `frobeniusFunctional` (`φ`)
and a Frobenius cointegral element `cointegralElem` (`t`) such that `ε` is an algebra homomorphism,
`1` is group-like, and the canonical map `S(a) = ∑ φ(t_{(1)} a) t_{(2)}` is both an algebra
anti-homomorphism and a coalgebra anti-homomorphism. -/
structure BiFrobeniusAlgebra (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Coalgebra k A] where
  /-- The Frobenius functional `φ : A →ₗ[k] k`. -/
  frobeniusFunctional : A →ₗ[k] k
  /-- The Frobenius cointegral element `t : A`. -/
  cointegralElem : A
  /-- The counit maps `1` to `1`. -/
  counit_one : Coalgebra.counit (R := k) (1 : A) = 1
  /-- The counit is multiplicative. -/
  counit_mul :
    ∀ a b : A, Coalgebra.counit (R := k) (a * b) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b
  /-- The multiplicative identity `1 : A` is group-like. -/
  comul_one : Coalgebra.comul (R := k) (1 : A) = (1 : A) ⊗ₜ[k] (1 : A)
  /-- `(A, φ)` is a Frobenius algebra. -/
  isFrobeniusFunctional : frobeniusFunctional.IsFrobeniusFunctional
  /-- `(A, t)` is a Frobenius coalgebra. -/
  isFrobeniusCointegralElem : Coalgebra.IsFrobeniusCointegralElem k cointegralElem
  /-- The canonical antipode preserves `1`. -/
  antipode_one :
    BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem 1 = 1
  /-- The canonical antipode is an algebra anti-homomorphism. -/
  antipode_mul :
    ∀ a b : A,
      BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem (a * b) =
        BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem b *
          BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem a
  /-- The canonical antipode preserves the counit. -/
  counit_antipode :
    ∀ a : A,
      Coalgebra.counit (R := k)
          (BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem a) =
        Coalgebra.counit (R := k) a
  /-- The canonical antipode reverses the comultiplication. -/
  comul_antipode :
    ∀ a : A,
      Coalgebra.comul (R := k)
          (BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem a) =
        _root_.TensorProduct.comm k A A
          (_root_.TensorProduct.map
            (BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem)
            (BiFrobeniusAlgebra.canonicalAntipode frobeniusFunctional cointegralElem)
            (Coalgebra.comul (R := k) a))

namespace BiFrobeniusAlgebra

section StructureTheory

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Coalgebra k A]

/-- The antipode endomorphism `S(a) = ∑ φ(t_{(1)} a) t_{(2)}` of a bi-Frobenius algebra. -/
noncomputable def antipode (B : BiFrobeniusAlgebra k A) : A →ₗ[k] A :=
  canonicalAntipode B.frobeniusFunctional B.cointegralElem

/-- Definitional unfolding of `BiFrobeniusAlgebra.antipode`. -/
theorem antipode_def (B : BiFrobeniusAlgebra k A) :
    B.antipode = canonicalAntipode B.frobeniusFunctional B.cointegralElem := by
  rfl

@[simp, grind =]
theorem antipode_apply (B : BiFrobeniusAlgebra k A) (a : A) :
    B.antipode a = canonicalAntipode B.frobeniusFunctional B.cointegralElem a := by
  rfl

/-- The counit of a bi-Frobenius algebra bundled as a `k`-algebra augmentation `A →ₐ[k] k`. -/
def counitAlgHom (B : BiFrobeniusAlgebra k A) : A →ₐ[k] k where
  toFun := Coalgebra.counit (R := k)
  map_one' := B.counit_one
  map_mul' := B.counit_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, B.counit_one]

@[simp, grind =]
theorem counitAlgHom_apply (B : BiFrobeniusAlgebra k A) (a : A) :
    B.counitAlgHom a = Coalgebra.counit (R := k) a := by
  rfl

/-- The multiplicative identity `1 : A` is group-like in a bi-Frobenius algebra. -/
theorem one_isGroupLikeElem (B : BiFrobeniusAlgebra k A) :
    IsGroupLikeElem k (1 : A) where
  counit_eq_one := B.counit_one
  comul_eq_tmul_self := B.comul_one

omit [Coalgebra k A] in
/-- For a Frobenius functional `φ`, the left action map `a ↦ (x ↦ φ (x * a))` is bijective. -/
private theorem leftActFunctional_bijective {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    Function.Bijective (leftActFunctional φ) := by
  have hfin : Module.finrank k A = Module.finrank k (Module.Dual k A) :=
    (Subspace.dual_finrank_eq (K := k) (V := A)).symm
  have hinj : Function.Injective (leftActFunctional φ) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hφ.eq_zero_of_forall_right
    intro x
    exact DFunLike.congr_fun ha x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **Bijectivity of the antipode.** The antipode `B.antipode` of any bi-Frobenius algebra over
a field is bijective. -/
theorem antipode_bijective (B : BiFrobeniusAlgebra k A) : Function.Bijective B.antipode :=
  (Coalgebra.isFrobeniusCointegralElem_iff_bijective_rightHit.mp
    B.isFrobeniusCointegralElem).comp (leftActFunctional_bijective B.isFrobeniusFunctional)

/-- **Pairing normalization:** `φ(t * a) = ε(a)` for every `a : A` in a bi-Frobenius algebra. -/
theorem frobeniusFunctional_cointegralElem_mul (B : BiFrobeniusAlgebra k A) (a : A) :
    B.frobeniusFunctional (B.cointegralElem * a) = Coalgebra.counit (R := k) a := by
  let r := Coalgebra.Repr.arbitrary k B.cointegralElem
  have h1 : Coalgebra.counit (R := k) (B.antipode a) = Coalgebra.counit (R := k) a :=
    B.counit_antipode a
  rw [antipode_apply, canonicalAntipode_eq_sum B.frobeniusFunctional r a, map_sum] at h1
  have hcounit_t :
      ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = B.cointegralElem := by
    have hlt := Coalgebra.lTensor_counit_comul (R := k) B.cointegralElem
    rw [← r.eq, map_sum] at hlt
    have hrid := congrArg (⇑(_root_.TensorProduct.rid k A)) hlt
    simp only [map_sum, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, one_smul] at hrid
    exact hrid
  have hsum :
      ∑ i ∈ r.index, Coalgebra.counit (R := k) (B.frobeniusFunctional (r.left i * a) • r.right i) =
        B.frobeniusFunctional (B.cointegralElem * a) := by
    calc
      ∑ i ∈ r.index, Coalgebra.counit (R := k) (B.frobeniusFunctional (r.left i * a) • r.right i)
        = ∑ i ∈ r.index, B.frobeniusFunctional (r.left i * a) *
            Coalgebra.counit (R := k) (r.right i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
      _ = B.frobeniusFunctional
            ((∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i) * a) := by
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      _ = B.frobeniusFunctional (B.cointegralElem * a) := by rw [hcounit_t]
  exact hsum.symm.trans h1

/-- Normalization `φ(t) = 1` in any bi-Frobenius algebra. -/
@[simp]
theorem frobeniusFunctional_cointegralElem (B : BiFrobeniusAlgebra k A) :
    B.frobeniusFunctional B.cointegralElem = 1 := by
  simpa [B.counit_one] using B.frobeniusFunctional_cointegralElem_mul 1

/-- In any bi-Frobenius algebra, `t` is nonzero. -/
theorem cointegralElem_ne_zero (B : BiFrobeniusAlgebra k A) : B.cointegralElem ≠ 0 := by
  intro h0
  have := B.frobeniusFunctional_cointegralElem
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- In any bi-Frobenius algebra, `φ` is nonzero. -/
theorem frobeniusFunctional_ne_zero (B : BiFrobeniusAlgebra k A) : B.frobeniusFunctional ≠ 0 := by
  intro h0
  have := B.frobeniusFunctional_cointegralElem
  rw [h0, LinearMap.zero_apply] at this
  exact zero_ne_one this

/-- In any bi-Frobenius algebra, `t` is a right integral relative to `B.counitAlgHom`. -/
theorem cointegralElem_isRightIntegral (B : BiFrobeniusAlgebra k A) :
    Algebra.IsRightIntegralFor B.counitAlgHom B.cointegralElem := by
  rw [Algebra.isRightIntegralFor_iff]
  intro x
  apply sub_eq_zero.mp
  apply B.isFrobeniusFunctional.eq_zero_of_forall_left
  intro y
  simp [sub_mul, mul_assoc, B.frobeniusFunctional_cointegralElem_mul, B.counit_mul]

/-- The right integral space of `(A, ε)` is spanned by `B.cointegralElem`. -/
theorem rightIntegralsFor_eq_span (B : BiFrobeniusAlgebra k A) :
    Algebra.rightIntegralsFor B.counitAlgHom = Submodule.span k {B.cointegralElem} :=
  PaperLib.LinearMap.IsFrobeniusFunctional.rightIntegralsFor_eq_span_of_ne_zero
    B.isFrobeniusFunctional B.cointegralElem_isRightIntegral B.cointegralElem_ne_zero

/-- In any bi-Frobenius algebra, `φ` is a right cointegral relative to `1 : A`. -/
theorem frobeniusFunctional_isRightCointegral (B : BiFrobeniusAlgebra k A) :
    Coalgebra.IsRightCointegralFor (1 : A) B.frobeniusFunctional := by
  have h1 : Coalgebra.rightHit B.cointegralElem B.frobeniusFunctional = 1 := by
    have h := B.antipode_one
    rw [canonicalAntipode_apply] at h
    have hleft1 : leftActFunctional B.frobeniusFunctional 1 = B.frobeniusFunctional := by
      ext y; simp
    rwa [hleft1] at h
  have hdim : Module.finrank k (Coalgebra.rightCointegralsFor k A 1) = 1 :=
    B.isFrobeniusCointegralElem.finrank_rightCointegralsFor_eq_one B.one_isGroupLikeElem
  have hne : Coalgebra.rightCointegralsFor k A 1 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  obtain ⟨ψ, hψ_mem, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hψ_rc : Coalgebra.IsRightCointegralFor (1 : A) ψ :=
    Coalgebra.mem_rightCointegralsFor_iff.mp hψ_mem
  have hψ_hit : Coalgebra.rightHit B.cointegralElem ψ = ψ B.cointegralElem • (1 : A) :=
    (Coalgebra.isRightCointegralFor_iff.mp hψ_rc) B.cointegralElem
  have hψt_ne : ψ B.cointegralElem ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hψ_hit
    have hinj :=
      (Coalgebra.isFrobeniusCointegralElem_iff_injective_rightHit.mp B.isFrobeniusCointegralElem)
    exact hψ0 (hinj (by simpa using hψ_hit))
  let ψ₀ : Module.Dual k A := (ψ B.cointegralElem)⁻¹ • ψ
  have hψ₀_rc : Coalgebra.IsRightCointegralFor (1 : A) ψ₀ :=
    Coalgebra.isRightCointegralFor_iff.mpr fun x ↦ by
      simp [ψ₀, Coalgebra.rightHit_smul_right,
        (Coalgebra.isRightCointegralFor_iff.mp hψ_rc) x, smul_smul]
  have hψ₀_hit : Coalgebra.rightHit B.cointegralElem ψ₀ = 1 := by
    rw [(Coalgebra.isRightCointegralFor_iff.mp hψ₀_rc) B.cointegralElem]
    simp [ψ₀, inv_mul_cancel₀ hψt_ne]
  have heq : B.frobeniusFunctional = ψ₀ :=
    (Coalgebra.isFrobeniusCointegralElem_iff_injective_rightHit.mp B.isFrobeniusCointegralElem)
      (by simpa using h1.trans hψ₀_hit.symm)
  rwa [heq]

/-- The right cointegral space relative to `1 : A` is spanned by `B.frobeniusFunctional`. -/
theorem rightCointegralsFor_eq_span (B : BiFrobeniusAlgebra k A) :
    Coalgebra.rightCointegralsFor k A 1 = Submodule.span k {B.frobeniusFunctional} :=
  B.isFrobeniusCointegralElem.rightCointegralsFor_eq_span_of_ne_zero
    B.one_isGroupLikeElem B.frobeniusFunctional_isRightCointegral B.frobeniusFunctional_ne_zero

omit [FiniteDimensional k A] in
private theorem canonicalAntipode_smul (φ : A →ₗ[k] k) (t : A) {c : k} (hc : c ≠ 0) (a : A) :
    canonicalAntipode (c • φ) (c⁻¹ • t) a = canonicalAntipode φ t a := by
  have hl : leftActFunctional (c • φ) a = c • leftActFunctional φ a := by ext x; simp
  rw [canonicalAntipode_apply, hl, Coalgebra.rightHit_smul_left,
    Coalgebra.rightHit_smul_right, smul_smul, inv_mul_cancel₀ hc, one_smul,
    ← canonicalAntipode_apply]

/-- **Scalar rescaling:** For any nonzero `c : k`, `(A, c • φ, c⁻¹ • t, S)` is again a
bi-Frobenius algebra with the exact same antipode `S`. -/
noncomputable def smul (B : BiFrobeniusAlgebra k A) {c : k} (hc : c ≠ 0) :
    BiFrobeniusAlgebra k A where
  frobeniusFunctional := c • B.frobeniusFunctional
  cointegralElem := c⁻¹ • B.cointegralElem
  counit_one := B.counit_one
  counit_mul := B.counit_mul
  comul_one := B.comul_one
  isFrobeniusFunctional := LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ by
    apply B.isFrobeniusFunctional.eq_zero_of_forall_left
    intro b
    have h0 : (c • B.frobeniusFunctional) (a * b) = 0 := ha b
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at h0
    exact h0
  isFrobeniusCointegralElem :=
    (Coalgebra.isFrobeniusCointegralElem_smul_iff (inv_ne_zero hc)).mpr B.isFrobeniusCointegralElem
  antipode_one := by
    simpa [canonicalAntipode_smul _ _ hc] using B.antipode_one
  antipode_mul a b := by
    simpa [canonicalAntipode_smul _ _ hc] using B.antipode_mul a b
  counit_antipode a := by
    simpa [canonicalAntipode_smul _ _ hc] using B.counit_antipode a
  comul_antipode a := by
    have hmap : canonicalAntipode (c • B.frobeniusFunctional) (c⁻¹ • B.cointegralElem) =
        B.antipode := LinearMap.ext fun x ↦ canonicalAntipode_smul _ _ hc x
    rw [hmap]
    exact B.comul_antipode a

/-- **Uniqueness up to nonzero scalar:** Any two bi-Frobenius algebra structures on the same
underlying algebra and coalgebra differ only by rescaling `(φ, t) ↦ (c • φ, c⁻¹ • t)` and
share the exact same antipode. -/
theorem unique_params (B₁ B₂ : BiFrobeniusAlgebra k A) :
    ∃ c : k, c ≠ 0 ∧
      B₂.frobeniusFunctional = c • B₁.frobeniusFunctional ∧
      B₂.cointegralElem = c⁻¹ • B₁.cointegralElem ∧
      B₂.antipode = B₁.antipode := by
  have hφ_mem : B₂.frobeniusFunctional ∈ Submodule.span k {B₁.frobeniusFunctional} := by
    rw [← B₁.rightCointegralsFor_eq_span, Coalgebra.mem_rightCointegralsFor_iff]
    exact B₂.frobeniusFunctional_isRightCointegral
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hφ_mem
  have ht_mem : B₂.cointegralElem ∈ Submodule.span k {B₁.cointegralElem} := by
    have hcounit : B₂.counitAlgHom = B₁.counitAlgHom := by ext x; rfl
    rw [← B₁.rightIntegralsFor_eq_span, Algebra.mem_rightIntegralsFor_iff]
    simpa [hcounit] using B₂.cointegralElem_isRightIntegral
  obtain ⟨d, hd_eq⟩ := Submodule.mem_span_singleton.mp ht_mem
  have hcd : c * d = 1 := by
    have h1 := B₂.frobeniusFunctional_cointegralElem
    rw [← hc_eq, ← hd_eq, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      B₁.frobeniusFunctional_cointegralElem, mul_one] at h1
    exact h1
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcd
  have hd_inv : d = c⁻¹ := eq_inv_of_mul_eq_one_right hcd
  refine ⟨c, hc0, hc_eq.symm, ?_, ?_⟩
  · rw [← hd_eq, hd_inv]
  · ext a
    rw [antipode_apply, ← hc_eq, ← hd_eq, hd_inv, canonicalAntipode_smul _ _ hc0, ← antipode_apply]

/-- **Doi's bijective-antipode criterion:** If `A` satisfies condition `(i)` (`ε` is an algebra
homomorphism and `1` is group-like) and the canonical map `S(a) = ∑ φ(t_{(1)} a) t_{(2)}` is
bijective, an algebra anti-homomorphism, and a coalgebra anti-homomorphism, then
`(A, φ, t, S)` is a bi-Frobenius algebra. -/
noncomputable def ofBijectiveAntipode
    (hcounit_one : Coalgebra.counit (R := k) (1 : A) = 1)
    (hcounit_mul :
      ∀ a b : A, Coalgebra.counit (R := k) (a * b) =
        Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b)
    (hcomul_one : Coalgebra.comul (R := k) (1 : A) = (1 : A) ⊗ₜ[k] (1 : A))
    (φ : A →ₗ[k] k) (t : A)
    (hS_bij : Function.Bijective (canonicalAntipode φ t))
    (hS_one : canonicalAntipode φ t 1 = 1)
    (hS_mul : ∀ a b : A, canonicalAntipode φ t (a * b) =
      canonicalAntipode φ t b * canonicalAntipode φ t a)
    (hS_counit : ∀ a : A, Coalgebra.counit (R := k) (canonicalAntipode φ t a) =
      Coalgebra.counit (R := k) a)
    (hS_comul : ∀ a : A, Coalgebra.comul (R := k) (canonicalAntipode φ t a) =
      _root_.TensorProduct.comm k A A
        (_root_.TensorProduct.map (canonicalAntipode φ t) (canonicalAntipode φ t)
          (Coalgebra.comul (R := k) a))) :
    BiFrobeniusAlgebra k A where
  frobeniusFunctional := φ
  cointegralElem := t
  counit_one := hcounit_one
  counit_mul := hcounit_mul
  comul_one := hcomul_one
  isFrobeniusFunctional := by
    have hinj : Function.Injective (leftActFunctional φ) :=
      Function.Injective.of_comp (f := Coalgebra.rightHitLinearMap (k := k) t) hS_bij.1
    refine LinearMap.IsFrobeniusFunctional.of_right fun a ha ↦ ?_
    have h0 : leftActFunctional φ a = 0 := by ext x; exact ha x
    exact hinj (h0.trans (map_zero _).symm)
  isFrobeniusCointegralElem :=
    Coalgebra.isFrobeniusCointegralElem_iff.mpr
      (Function.Surjective.of_comp (g := leftActFunctional φ) hS_bij.2)
  antipode_one := hS_one
  antipode_mul := hS_mul
  counit_antipode := hS_counit
  comul_antipode := hS_comul

end StructureTheory

section HaimHopf

variable {k A : Type*} [Field k] [Ring A] [Bialgebra k A] [FiniteDimensional k A]

/-- Left convolution identity `∑ S(a_{(1)}) a_{(2)} = ε(a) • 1` for a bi-Frobenius algebra
whose underlying structure is a bialgebra. -/
theorem mul_antipode_rTensor_comul_apply (B : BiFrobeniusAlgebra k A) (a : A) :
    LinearMap.mul' k A ((B.antipode).rTensor A (Coalgebra.comul (R := k) a)) =
      Coalgebra.counit (R := k) a • (1 : A) := by
  have ht_int : B.cointegralElem * a = Coalgebra.counit (R := k) a • B.cointegralElem := by
    simpa using (Algebra.isRightIntegralFor_iff.mp B.cointegralElem_isRightIntegral) a
  have h1 : Coalgebra.rightHit B.cointegralElem B.frobeniusFunctional = 1 := by
    have h := B.antipode_one
    rw [canonicalAntipode_apply] at h
    have hleft1 : leftActFunctional B.frobeniusFunctional 1 = B.frobeniusFunctional := by
      ext y; simp
    rwa [hleft1] at h
  let r := Coalgebra.Repr.arbitrary k B.cointegralElem
  let ra := Coalgebra.Repr.arbitrary k a
  have hcomul_mul :
      Coalgebra.comul (R := k) (B.cointegralElem * a) =
        ∑ i ∈ r.index, ∑ j ∈ ra.index,
          (r.left i * ra.left j) ⊗ₜ[k] (r.right i * ra.right j) := by
    rw [Bialgebra.comul_mul, ← r.eq, ← ra.eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [_root_.Algebra.TensorProduct.tmul_mul_tmul]
  have hphi_l :
      (_root_.TensorProduct.lid k A)
          ((B.frobeniusFunctional).rTensor A (Coalgebra.comul (R := k) (B.cointegralElem * a))) =
        Coalgebra.counit (R := k) a • (1 : A) := by
    rw [ht_int, map_smul, map_smul, map_smul, ← Coalgebra.rightHit_def, h1]
  rw [hcomul_mul] at hphi_l
  simp only [map_sum, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul] at hphi_l
  rw [← hphi_l, Finset.sum_comm]
  conv_lhs => rw [← ra.eq]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [antipode_apply, canonicalAntipode_eq_sum B.frobeniusFunctional r (ra.left j), Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- **Haim's bialgebra–Hopf algebra theorem:** A bi-Frobenius algebra whose underlying algebra and
coalgebra form a `Bialgebra k A` is a `HopfAlgebra k A` with antipode `B.antipode`. -/
@[instance_reducible]
noncomputable def hopfAlgebraOfBialgebra (B : BiFrobeniusAlgebra k A) : HopfAlgebra k A where
  antipode := B.antipode
  mul_antipode_rTensor_comul := LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact mul_antipode_rTensor_comul_apply B a
  mul_antipode_lTensor_comul := LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    obtain ⟨b, rfl⟩ := B.antipode_bijective.2 a
    let rb := Coalgebra.Repr.arbitrary k b
    have hcomul_Sb :
        Coalgebra.comul (R := k) (B.antipode b) =
          ∑ j ∈ rb.index, B.antipode (rb.right j) ⊗ₜ[k] B.antipode (rb.left j) := by
      have hc := B.comul_antipode b
      rw [← antipode_apply] at hc
      rw [hc, ← rb.eq]
      simp [map_sum]
    have hleft := mul_antipode_rTensor_comul_apply B b
    rw [← rb.eq] at hleft
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at hleft
    rw [hcomul_Sb]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    calc
      ∑ j ∈ rb.index, B.antipode (rb.right j) * B.antipode (B.antipode (rb.left j))
        = ∑ j ∈ rb.index, B.antipode (B.antipode (rb.left j) * rb.right j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hm := B.antipode_mul (B.antipode (rb.left j)) (rb.right j)
            rw [← antipode_apply] at hm
            exact hm.symm
      _ = B.antipode (∑ j ∈ rb.index, B.antipode (rb.left j) * rb.right j) :=
            (map_sum B.antipode _ _).symm
      _ = B.antipode (Coalgebra.counit (R := k) b • (1 : A)) := by rw [hleft]
      _ = Coalgebra.counit (R := k) (B.antipode b) • (1 : A) := by
            have h1 := B.antipode_one
            have hc := B.counit_antipode b
            rw [← antipode_apply] at h1 hc
            rw [map_smul, h1, hc]

end HaimHopf

end BiFrobeniusAlgebra

/-! ### 2. Morphisms and isomorphisms of bi-Frobenius algebras -/

/-- A **homomorphism of bi-Frobenius algebras** `B₁ → B₂` over `k` is a `k`-algebra and
`k`-coalgebra homomorphism commuting with the antipodes (`f ∘ S₁ = S₂ ∘ f`). -/
structure BiFrobeniusAlgHom {k A A' : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Coalgebra k A] [Ring A'] [Algebra k A']
    [FiniteDimensional k A'] [Coalgebra k A']
    (B : BiFrobeniusAlgebra k A) (B' : BiFrobeniusAlgebra k A') extends A →ₐc[k] A' where
  /-- Compatibility with the bi-Frobenius antipodes. -/
  map_antipode' : ∀ a : A, toFun (B.antipode a) = B'.antipode (toFun a)

/-- An **isomorphism of bi-Frobenius algebras** `B₁ ≃ B₂` over `k` is a bijective
`k`-algebra and `k`-coalgebra homomorphism commuting with the antipodes. -/
structure BiFrobeniusAlgEquiv {k A A' : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Coalgebra k A] [Ring A'] [Algebra k A']
    [FiniteDimensional k A'] [Coalgebra k A']
    (B : BiFrobeniusAlgebra k A) (B' : BiFrobeniusAlgebra k A') extends A ≃ₐc[k] A' where
  /-- Compatibility with the bi-Frobenius antipodes. -/
  map_antipode' : ∀ a : A, toFun (B.antipode a) = B'.antipode (toFun a)

namespace BiFrobeniusAlgEquiv

section Invariance

variable {k A A' : Type*} [Field k] [Ring A] [Algebra k A]
  [FiniteDimensional k A] [Coalgebra k A] [Ring A'] [Algebra k A']
  [FiniteDimensional k A'] [Coalgebra k A']

/-- Any isomorphism of bi-Frobenius algebras preserves the `finrank` of the primitive
submodule `Coalgebra.primitiveSubmodule`. -/
theorem finrank_primitiveSubmodule_eq {B : BiFrobeniusAlgebra k A}
    {B' : BiFrobeniusAlgebra k A'} (e : BiFrobeniusAlgEquiv B B') :
    Module.finrank k (Coalgebra.primitiveSubmodule k A) =
      Module.finrank k (Coalgebra.primitiveSubmodule k A') :=
  Coalgebra.finrank_primitiveSubmodule_eq_of_coalgEquiv
    e.toBialgEquiv.toCoalgEquiv (map_one e.toBialgEquiv)

end Invariance

end BiFrobeniusAlgEquiv

end PaperLib
