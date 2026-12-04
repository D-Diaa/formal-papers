module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.OrbitalMinorBounds
public import Mathlib.Basic.Complex.Basic

/-!
# The Spherical Hecke Convolution Algebra and Cartan Basis

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2`, fraction field
`F`, and uniformizer `ϖ`, this module constructs the spherical Hecke convolution algebra
`SphericalHeckeAlgebra 𝒪 F n` of bi-`GL_n(𝒪)`-invariant complex-valued functions on `GL_n(F)`
supported on finitely many left `GL_n(𝒪)`-cosets, defines double-coset indicator operators, the
Cartan basis `cartanHecke`, miniscule operators `minisculeHecke`, and central shifts
`centralHecke` / `centralInvHecke`, proves the finite Cartan basis expansion `eq_sum_cartanHecke`
and central invertibility `T_n * T_n⁻¹ = 1`, and exhibits concrete rank-`2` `2`-adic and `3`-adic
miniscule operators under standard Lean axioms.

## Main declarations

* `SphericalHecke.SphericalHeckeAlgebra`: bi-`GL_n(𝒪)`-invariant finitely supported functions.
* `SphericalHecke.doubleCosetIndicator`, `SphericalHecke.cartanHecke`,
  `SphericalHecke.minisculeHecke`, `SphericalHecke.centralHecke`,
  `SphericalHecke.centralInvHecke`: indicator and standard Hecke operators.
* `SphericalHecke.minisculeHecke_self_mul_centralInvHecke`,
  `SphericalHecke.centralInvHecke_mul_minisculeHecke_self`: invertibility of `T_n`.
* `SphericalHecke.eq_sum_cartanHecke`: finite Cartan basis decomposition.
* `SphericalHecke.padicTwoMinisculeHecke`, `SphericalHecke.padicThreeMinisculeHecke`:
  closed concrete rank-`2` `2`-adic and `3`-adic miniscule Hecke operators.
-/

@[expose] public section

noncomputable section

namespace SphericalHecke

/-! ### 1. Carrier and Convolution Algebra Structure -/

/-- The `ℂ`-submodule of finitely supported functions on left `GL_n(𝒪)`-cosets that are left
`GL_n(𝒪)`-invariant under coset translation. -/
def sphericalHeckeSubmodule (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    (n : ℕ) : Submodule ℂ ((GL (Fin n) F ⧸ integralGL 𝒪 F n) →₀ ℂ) where
  carrier := {φ |
    ∀ k ∈ integralGL 𝒪 F n, ∀ q : GL (Fin n) F ⧸ integralGL 𝒪 F n, φ (k • q) = φ q}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ k hk q := by simp [h₁ k hk q, h₂ k hk q]
  smul_mem' _ _ h k hk q := by simp [h k hk q]

/-- The spherical Hecke algebra `ℋ(GL_n(F), GL_n(𝒪))` of bi-`GL_n(𝒪)`-invariant complex-valued
functions on `GL_n(F)` supported on finitely many left `GL_n(𝒪)`-cosets. -/
def SphericalHeckeAlgebra (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ) :
    Type _ :=
  ↥(sphericalHeckeSubmodule 𝒪 F n)

/-- Underlying finitely supported function on left `GL_n(𝒪)`-cosets. -/
def SphericalHeckeAlgebra.toCosetFinsupp {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) :
    (GL (Fin n) F ⧸ integralGL 𝒪 F n) →₀ ℂ :=
  f.1

/-- Left `GL_n(𝒪)`-invariance of `f.toCosetFinsupp` on `GL_n(F) ⧸ GL_n(𝒪)`. -/
theorem SphericalHeckeAlgebra.left_invariant' {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) :
    ∀ k ∈ integralGL 𝒪 F n, ∀ q : GL (Fin n) F ⧸ integralGL 𝒪 F n,
      f.toCosetFinsupp (k • q) = f.toCosetFinsupp q :=
  f.2

/-- Evaluation of a spherical Hecke element on `GL_n(F)` via its left `GL_n(𝒪)`-coset. -/
scoped instance instFunLikeSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} :
    FunLike (SphericalHeckeAlgebra 𝒪 F n) (GL (Fin n) F) ℂ where
  coe f g := f.toCosetFinsupp (QuotientGroup.mk g)
  coe_injective f₁ f₂ h := Subtype.ext <| by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrFun h g

/-- Evaluating `f : SphericalHeckeAlgebra 𝒪 F n` at `g` reads `f.toCosetFinsupp` at `g K_n`. -/
@[scoped simp]
theorem SphericalHeckeAlgebra.apply_eq_toCosetFinsupp {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) (g : GL (Fin n) F) :
    f g = f.toCosetFinsupp (QuotientGroup.mk g) :=
  rfl

/-- Extensionality of elements in `SphericalHeckeAlgebra 𝒪 F n` by values on `GL_n(F)`. -/
theorem SphericalHeckeAlgebra.ext {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    {f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n} (h : ∀ g : GL (Fin n) F, f₁ g = f₂ g) :
    f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Extensionality of elements in `SphericalHeckeAlgebra 𝒪 F n` on `GL_n(F) ⧸ GL_n(𝒪)`. -/
theorem SphericalHeckeAlgebra.ext_coset {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {n : ℕ} {f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n}
    (h : ∀ q : GL (Fin n) F ⧸ integralGL 𝒪 F n, f₁.toCosetFinsupp q = f₂.toCosetFinsupp q) :
    f₁ = f₂ := by
  apply SphericalHeckeAlgebra.ext
  intro g
  exact h (QuotientGroup.mk g)

/-- Right `GL_n(𝒪)`-invariance of any element of `SphericalHeckeAlgebra 𝒪 F n`. -/
theorem SphericalHeckeAlgebra.apply_mul_right_of_mem_integralGL {𝒪 F : Type*} [CommRing 𝒪]
    [CommRing F] [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) (g : GL (Fin n) F)
    {k : GL (Fin n) F} (hk : k ∈ integralGL 𝒪 F n) :
    f (g * k) = f g := by
  simp only [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp]
  congr 1
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using hk

/-- Left `GL_n(𝒪)`-invariance of any element of `SphericalHeckeAlgebra 𝒪 F n`. -/
theorem SphericalHeckeAlgebra.apply_mul_left_of_mem_integralGL {𝒪 F : Type*} [CommRing 𝒪]
    [CommRing F] [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) {k : GL (Fin n) F}
    (hk : k ∈ integralGL 𝒪 F n) (g : GL (Fin n) F) :
    f (k * g) = f g :=
  f.left_invariant' k hk (QuotientGroup.mk g)

/-- Every element of `SphericalHeckeAlgebra` is constant on `GL_n(𝒪)`-double cosets. -/
theorem SphericalHeckeAlgebra.apply_eq_of_mem_doubleCoset {𝒪 F : Type*} [CommRing 𝒪]
    [CommRing F] [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) {x g : GL (Fin n) F}
    (hx : x ∈ glDoubleCoset 𝒪 F g) :
    f x = f g := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  rw [f.apply_mul_right_of_mem_integralGL (k₁ * g) hk₂,
    f.apply_mul_left_of_mem_integralGL hk₁ g]

/-- Representative-independence of `f.toCosetFinsupp (y⁻¹ • q)` with respect to `y K_n = p`. -/
theorem SphericalHeckeAlgebra.toCosetFinsupp_inv_smul_eq {𝒪 F : Type*} [CommRing 𝒪]
    [CommRing F] [Algebra 𝒪 F] {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n)
    {y : GL (Fin n) F} {p : GL (Fin n) F ⧸ integralGL 𝒪 F n}
    (hy : QuotientGroup.mk y = p) (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) :
    f.toCosetFinsupp (y⁻¹ • q) = f.toCosetFinsupp ((Quotient.out p)⁻¹ • q) := by
  have hout : QuotientGroup.mk (Quotient.out p) = p := Quotient.out_eq p
  have hrel : y⁻¹ * Quotient.out p ∈ integralGL 𝒪 F n :=
    QuotientGroup.eq.mp (hy.trans hout.symm)
  have hsmul : y⁻¹ • q = (y⁻¹ * Quotient.out p) • ((Quotient.out p)⁻¹ • q) := by
    rw [mul_smul]
    simp [smul_smul]
  rw [hsmul, f.left_invariant' _ hrel]

/-- Zero element of `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instZeroSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Zero (SphericalHeckeAlgebra 𝒪 F n) where
  zero := ⟨0, fun _ _ _ ↦ rfl⟩

/-- Addition on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instAddSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Add (SphericalHeckeAlgebra 𝒪 F n) where
  add f₁ f₂ :=
    ⟨f₁.toCosetFinsupp + f₂.toCosetFinsupp, fun k hk q ↦ by
      simp [f₁.left_invariant' k hk q, f₂.left_invariant' k hk q]⟩

/-- Negation on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instNegSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Neg (SphericalHeckeAlgebra 𝒪 F n) where
  neg f := ⟨-f.toCosetFinsupp, fun k hk q ↦ by simp [f.left_invariant' k hk q]⟩

/-- Subtraction on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instSubSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Sub (SphericalHeckeAlgebra 𝒪 F n) where
  sub f₁ f₂ :=
    ⟨f₁.toCosetFinsupp - f₂.toCosetFinsupp, fun k hk q ↦ by
      simp [f₁.left_invariant' k hk q, f₂.left_invariant' k hk q]⟩

/-- Scalar multiplication by `ℂ` on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instSMulComplexSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : SMul ℂ (SphericalHeckeAlgebra 𝒪 F n) where
  smul c f := ⟨c • f.toCosetFinsupp, fun k hk q ↦ by simp [f.left_invariant' k hk q]⟩

/-- Additive commutative group structure on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instAddCommGroupSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : AddCommGroup (SphericalHeckeAlgebra 𝒪 F n) where
  add_assoc _ _ _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ add_assoc _ _ _
  zero_add _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ zero_add _
  add_zero _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ add_zero _
  nsmul m f := ⟨m • f.toCosetFinsupp, fun k hk q ↦ by simp [f.left_invariant' k hk q]⟩
  nsmul_zero _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ zero_nsmul _
  nsmul_succ m _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ succ_nsmul _ m
  zsmul m f := ⟨m • f.toCosetFinsupp, fun k hk q ↦ by simp [f.left_invariant' k hk q]⟩
  zsmul_zero' _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ zero_zsmul _
  zsmul_succ' m _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ SubNegMonoid.zsmul_neg' m _
  neg_add_cancel _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ neg_add_cancel _
  add_comm _ _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ sub_eq_add_neg _ _

@[scoped simp]
theorem SphericalHeckeAlgebra.toCosetFinsupp_zero {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} :
    (0 : SphericalHeckeAlgebra 𝒪 F n).toCosetFinsupp = 0 :=
  rfl

@[scoped simp]
theorem SphericalHeckeAlgebra.toCosetFinsupp_add {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n) :
    (f₁ + f₂).toCosetFinsupp = f₁.toCosetFinsupp + f₂.toCosetFinsupp :=
  rfl

@[scoped simp]
theorem SphericalHeckeAlgebra.toCosetFinsupp_sub {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n) :
    (f₁ - f₂).toCosetFinsupp = f₁.toCosetFinsupp - f₂.toCosetFinsupp :=
  rfl

@[scoped simp]
theorem SphericalHeckeAlgebra.toCosetFinsupp_smul {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (c : ℂ) (f : SphericalHeckeAlgebra 𝒪 F n) :
    (c • f).toCosetFinsupp = c • f.toCosetFinsupp :=
  rfl

/-- Multiplicative identity `1 = 1_{K_n}` in `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instOneSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : One (SphericalHeckeAlgebra 𝒪 F n) where
  one :=
    ⟨Finsupp.single (QuotientGroup.mk 1) 1, fun k hk q ↦ by
      have hk0 :
          k • (QuotientGroup.mk 1 : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk 1 := by
        change QuotientGroup.mk (k * 1) = QuotientGroup.mk 1
        rw [QuotientGroup.eq]
        simpa using (integralGL 𝒪 F n).inv_mem hk
      have hk_inv0 :
          k⁻¹ • (QuotientGroup.mk 1 : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk 1 := by
        change QuotientGroup.mk (k⁻¹ * 1) = QuotientGroup.mk 1
        rw [QuotientGroup.eq]
        simpa using hk
      have heq_iff : k • q = QuotientGroup.mk 1 ↔ q = QuotientGroup.mk 1 := by
        constructor
        · intro h
          calc
            q = k⁻¹ • (k • q) := by simp [smul_smul]
            _ = k⁻¹ • QuotientGroup.mk 1 := by rw [h]
            _ = QuotientGroup.mk 1 := hk_inv0
        · rintro rfl
          exact hk0
      by_cases hq : q = QuotientGroup.mk 1
      · rw [hq, hk0]
      · have hkq : k • q ≠ QuotientGroup.mk 1 := fun h ↦ hq (heq_iff.mp h)
        rw [Finsupp.single_eq_of_ne hkq, Finsupp.single_eq_of_ne hq]⟩

@[scoped simp]
theorem SphericalHeckeAlgebra.toCosetFinsupp_one {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} :
    (1 : SphericalHeckeAlgebra 𝒪 F n).toCosetFinsupp = Finsupp.single (QuotientGroup.mk 1) 1 :=
  rfl

/-- Haar-normalized coset convolution `f₁ * f₂` on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instMulSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Mul (SphericalHeckeAlgebra 𝒪 F n) where
  mul f₁ f₂ :=
    ⟨f₁.toCosetFinsupp.sum fun p c ↦
        c • Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p)) f₂.toCosetFinsupp,
      fun k hk q ↦ by
        simp only [Finsupp.sum_apply, Finsupp.smul_apply, Finsupp.equivMapDomain_apply,
          MulAction.toPerm_symm_apply, smul_eq_mul]
        have hf₁_eq :
            Finsupp.equivMapDomain (MulAction.toPerm k) f₁.toCosetFinsupp =
              f₁.toCosetFinsupp := by
          ext p
          simp only [Finsupp.equivMapDomain_apply, MulAction.toPerm_symm_apply]
          exact f₁.left_invariant' k⁻¹ ((integralGL 𝒪 F n).inv_mem hk) p
        conv_lhs => rw [← hf₁_eq]
        rw [Finsupp.sum_equivMapDomain]
        refine Finsupp.sum_congr fun p _ ↦ ?_
        congr 1
        have hout_p : QuotientGroup.mk (Quotient.out p) = p := Quotient.out_eq p
        have hmk : QuotientGroup.mk (k * Quotient.out p) = (MulAction.toPerm k) p := by
          change k • QuotientGroup.mk (Quotient.out p) = k • p
          rw [hout_p]
        rw [← f₂.toCosetFinsupp_inv_smul_eq hmk (k • q)]
        simp [mul_inv_rev, mul_smul]⟩

/-- Explicit finite-sum formula for `(f₁ * f₂).toCosetFinsupp q`. -/
theorem SphericalHeckeAlgebra.toCosetFinsupp_mul_apply {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} (f₁ f₂ : SphericalHeckeAlgebra 𝒪 F n)
    (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) :
    (f₁ * f₂).toCosetFinsupp q =
      f₁.toCosetFinsupp.sum fun p c ↦ c * f₂.toCosetFinsupp ((Quotient.out p)⁻¹ • q) := by
  change (f₁.toCosetFinsupp.sum fun p c ↦
      c • Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p)) f₂.toCosetFinsupp) q = _
  simp [Finsupp.sum_apply]

/-- Associative unital ring structure on `SphericalHeckeAlgebra 𝒪 F n` under coset convolution. -/
scoped instance instRingSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Ring (SphericalHeckeAlgebra 𝒪 F n) where
  __ := instAddCommGroupSphericalHeckeAlgebra
  __ := instOneSphericalHeckeAlgebra
  __ := instMulSphericalHeckeAlgebra
  left_distrib f₁ f₂ f₃ := SphericalHeckeAlgebra.ext_coset fun q ↦ by
    simp only [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
      SphericalHeckeAlgebra.toCosetFinsupp_add, Finsupp.add_apply, mul_add]
    exact Finsupp.sum_add
  right_distrib f₁ f₂ f₃ := SphericalHeckeAlgebra.ext_coset fun q ↦ by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
      SphericalHeckeAlgebra.toCosetFinsupp_add,
      SphericalHeckeAlgebra.toCosetFinsupp_add, Finsupp.add_apply,
      SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
      SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  zero_mul _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply, SphericalHeckeAlgebra.toCosetFinsupp_zero,
      Finsupp.sum_zero_index, Finsupp.zero_apply]
  mul_zero f := SphericalHeckeAlgebra.ext_coset fun _ ↦ by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply, SphericalHeckeAlgebra.toCosetFinsupp_zero]
    simp
  one_mul f := SphericalHeckeAlgebra.ext_coset fun q ↦ by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply, SphericalHeckeAlgebra.toCosetFinsupp_one,
      Finsupp.sum_single_index (zero_mul _), one_mul]
    have h1 : QuotientGroup.mk (1 : GL (Fin n) F) = (QuotientGroup.mk 1 :
        GL (Fin n) F ⧸ integralGL 𝒪 F n) := rfl
    rw [← f.toCosetFinsupp_inv_smul_eq h1 q]
    simp
  mul_one f := SphericalHeckeAlgebra.ext_coset fun q ↦ by
    classical
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply, SphericalHeckeAlgebra.toCosetFinsupp_one]
    have hsingle : ∀ p : GL (Fin n) F ⧸ integralGL 𝒪 F n,
        (Finsupp.single (QuotientGroup.mk 1) (1 : ℂ)) ((Quotient.out p)⁻¹ • q) =
          if p = q then 1 else 0 := by
      intro p
      have hout_p : QuotientGroup.mk (Quotient.out p) = p := Quotient.out_eq p
      have hiff : (Quotient.out p)⁻¹ • q = QuotientGroup.mk 1 ↔ p = q := by
        constructor
        · intro h
          have hp :
              Quotient.out p • (QuotientGroup.mk 1 : GL (Fin n) F ⧸ integralGL 𝒪 F n) = p := by
            change QuotientGroup.mk (Quotient.out p * 1) = p
            rw [mul_one, hout_p]
          calc
            p = Quotient.out p • QuotientGroup.mk 1 := hp.symm
            _ = Quotient.out p • ((Quotient.out p)⁻¹ • q) := by rw [h]
            _ = q := by simp [smul_smul]
        · rintro rfl
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
          change QuotientGroup.mk ((Quotient.out (QuotientGroup.mk x))⁻¹ * x) = QuotientGroup.mk 1
          rw [QuotientGroup.eq, mul_one]
          exact (integralGL 𝒪 F n).inv_mem
            (QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk x)))
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, hiff.mpr hpq, Finsupp.single_eq_same]
      · rw [ite_eq_right hpq, Finsupp.single_eq_of_ne (mt hiff.mp hpq)]
    simp_rw [hsingle, mul_ite, mul_one, mul_zero]
    by_cases hq : q ∈ f.toCosetFinsupp.support
    · rw [Finsupp.sum, Finset.sum_ite_eq' f.toCosetFinsupp.support q, ite_eq_left hq]
    · rw [Finsupp.sum, Finset.sum_ite_eq' f.toCosetFinsupp.support q, ite_eq_right hq]
      exact (Finsupp.notMem_support_iff.mp hq).symm
  mul_assoc f₁ f₂ f₃ := SphericalHeckeAlgebra.ext_coset fun q ↦ by
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
      SphericalHeckeAlgebra.toCosetFinsupp_mul_apply]
    have hlhs :
        (f₁ * f₂).toCosetFinsupp.sum
          (fun z c ↦ c * f₃.toCosetFinsupp ((Quotient.out z)⁻¹ • q)) =
        f₁.toCosetFinsupp.sum fun p c₁ ↦
          c₁ * f₂.toCosetFinsupp.sum fun w c₂ ↦
            c₂ * f₃.toCosetFinsupp ((Quotient.out w)⁻¹ • ((Quotient.out p)⁻¹ • q)) := by
      change (f₁.toCosetFinsupp.sum fun p c₁ ↦
          c₁ • Finsupp.equivMapDomain (MulAction.toPerm (Quotient.out p))
            f₂.toCosetFinsupp).sum
          (fun z c ↦ c * f₃.toCosetFinsupp ((Quotient.out z)⁻¹ • q)) = _
      rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
      simp_rw [smul_eq_mul, mul_assoc]
      rw [← Finsupp.mul_sum, Finsupp.sum_equivMapDomain]
      congr 1
      refine Finsupp.sum_congr fun w _ ↦ ?_
      congr 1
      have hout_w : QuotientGroup.mk (Quotient.out w) = w := Quotient.out_eq w
      have hmk :
          QuotientGroup.mk (Quotient.out p * Quotient.out w) =
            (MulAction.toPerm (Quotient.out p)) w := by
        change Quotient.out p • QuotientGroup.mk (Quotient.out w) = Quotient.out p • w
        rw [hout_w]
      rw [← f₃.toCosetFinsupp_inv_smul_eq hmk q]
      simp [mul_inv_rev, mul_smul]
    rw [hlhs]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply]

/-- `ℂ`-vector space structure on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instModuleComplexSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Module ℂ (SphericalHeckeAlgebra 𝒪 F n) where
  one_smul _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ one_smul ℂ _
  mul_smul a b _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ mul_smul a b _
  smul_zero a := SphericalHeckeAlgebra.ext_coset fun _ ↦ smul_zero a
  smul_add a _ _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ smul_add a _ _
  add_smul a b _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ add_smul a b _
  zero_smul _ := SphericalHeckeAlgebra.ext_coset fun _ ↦ zero_smul ℂ _

/-- `ℂ`-algebra structure on `SphericalHeckeAlgebra 𝒪 F n`. -/
scoped instance instAlgebraComplexSphericalHeckeAlgebra {𝒪 F : Type*} [CommRing 𝒪] [CommRing F]
    [Algebra 𝒪 F] {n : ℕ} : Algebra ℂ (SphericalHeckeAlgebra 𝒪 F n) :=
  Algebra.ofModule
    (fun c f₁ f₂ ↦ SphericalHeckeAlgebra.ext_coset fun q ↦ by
      rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
        SphericalHeckeAlgebra.toCosetFinsupp_smul, SphericalHeckeAlgebra.toCosetFinsupp_smul,
        Finsupp.smul_apply, smul_eq_mul, SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
        Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      simp only [smul_eq_mul]
      ring)
    (fun c f₁ f₂ ↦ SphericalHeckeAlgebra.ext_coset fun q ↦ by
      rw [SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
        SphericalHeckeAlgebra.toCosetFinsupp_smul, SphericalHeckeAlgebra.toCosetFinsupp_smul,
        Finsupp.smul_apply, smul_eq_mul, SphericalHeckeAlgebra.toCosetFinsupp_mul_apply,
        Finsupp.mul_sum]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      ring)

/-! ### 2. Double-Coset Indicators, Cartan Basis, and Miniscule Operators -/

/-- Indicator function `1_{K_n g K_n} ∈ SphericalHeckeAlgebra 𝒪 F n` of a double coset. -/
def doubleCosetIndicator (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {n : ℕ} (g : GL (Fin n) F) : SphericalHeckeAlgebra 𝒪 F n := by
  classical
  exact
    ⟨Finsupp.onFinset (finite_leftCosets_of_doubleCoset g).toFinset
        (fun q ↦ if ∃ x : GL (Fin n) F, QuotientGroup.mk x = q ∧ x ∈ glDoubleCoset 𝒪 F g
          then 1 else 0)
        (fun q hne ↦ by
          rw [Set.Finite.mem_toFinset]
          by_contra hnot
          exact hne (ite_eq_right hnot)),
      fun k hk q ↦ by
        simp only [Finsupp.onFinset_apply]
        congr 1
        apply propext
        constructor
        · rintro ⟨x, hx_q, hx_dc⟩
          refine ⟨k⁻¹ * x, ?_, ?_⟩
          · have h1 := congrArg (fun z ↦ k⁻¹ • z) hx_q
            simpa using h1
          · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx_dc
            exact DoubleCoset.mem_doubleCoset.mpr
              ⟨k⁻¹ * k₁, (integralGL 𝒪 F n).mul_mem ((integralGL 𝒪 F n).inv_mem hk) hk₁,
                k₂, hk₂, by simp [mul_assoc]⟩
        · rintro ⟨x, rfl, hx_dc⟩
          refine ⟨k * x, rfl, ?_⟩
          obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx_dc
          exact DoubleCoset.mem_doubleCoset.mpr
            ⟨k * k₁, (integralGL 𝒪 F n).mul_mem hk hk₁, k₂, hk₂, by simp [mul_assoc]⟩⟩

/-- Pointwise evaluation of `doubleCosetIndicator 𝒪 F g` on `GL_n(F)`. -/
@[scoped simp]
theorem doubleCosetIndicator_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (g x : GL (Fin n) F) [Decidable (x ∈ glDoubleCoset 𝒪 F g)] :
    doubleCosetIndicator 𝒪 F g x = if x ∈ glDoubleCoset 𝒪 F g then 1 else 0 := by
  classical
  change (doubleCosetIndicator 𝒪 F g).toCosetFinsupp (QuotientGroup.mk x) = _
  simp only [doubleCosetIndicator, SphericalHeckeAlgebra.toCosetFinsupp, Finsupp.onFinset_apply]
  have hiff :
      (∃ y : GL (Fin n) F,
        QuotientGroup.mk y = (QuotientGroup.mk x : GL (Fin n) F ⧸ integralGL 𝒪 F n) ∧
          y ∈ glDoubleCoset 𝒪 F g) ↔ x ∈ glDoubleCoset 𝒪 F g := by
    constructor
    · rintro ⟨y, hyx, hy_dc⟩
      have hk : y⁻¹ * x ∈ integralGL 𝒪 F n := QuotientGroup.eq.mp hyx
      obtain ⟨k₁, hk₁, k₂, hk₂, hy_eq⟩ := DoubleCoset.mem_doubleCoset.mp hy_dc
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨k₁, hk₁, k₂ * (y⁻¹ * x), (integralGL 𝒪 F n).mul_mem hk₂ hk, ?_⟩
      calc
        x = y * (y⁻¹ * x) := by simp
        _ = (k₁ * g * k₂) * (y⁻¹ * x) := by rw [hy_eq]
        _ = k₁ * g * (k₂ * (y⁻¹ * x)) := by simp [mul_assoc]
    · intro hx_dc
      exact ⟨x, rfl, hx_dc⟩
  by_cases hx : x ∈ glDoubleCoset 𝒪 F g
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

/-- At `g = 1`, `doubleCosetIndicator 𝒪 F 1` is the multiplicative identity `1`. -/
@[scoped simp]
theorem doubleCosetIndicator_one (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} :
    doubleCosetIndicator 𝒪 F (1 : GL (Fin n) F) = 1 := by
  classical
  apply SphericalHeckeAlgebra.ext
  intro x
  rw [doubleCosetIndicator_apply]
  have hmem : x ∈ glDoubleCoset 𝒪 F (1 : GL (Fin n) F) ↔ x ∈ integralGL 𝒪 F n := by
    constructor
    · intro hx
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      rw [mul_one]
      exact (integralGL 𝒪 F n).mul_mem hk₁ hk₂
    · intro hx
      exact DoubleCoset.mem_doubleCoset.mpr ⟨x, hx, 1, (integralGL 𝒪 F n).one_mem, by simp⟩
  have hq :
      (QuotientGroup.mk x : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk 1 ↔
        x ∈ integralGL 𝒪 F n := by
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  change (if x ∈ glDoubleCoset 𝒪 F (1 : GL (Fin n) F) then (1 : ℂ) else 0) =
    (Finsupp.single (QuotientGroup.mk 1) 1) (QuotientGroup.mk x)
  by_cases hx : x ∈ integralGL 𝒪 F n
  · rw [ite_eq_left (hmem.mpr hx), hq.mpr hx, Finsupp.single_eq_same]
  · rw [ite_eq_right (mt hmem.mp hx), Finsupp.single_eq_of_ne (mt hq.mp hx)]

/-- Cartan basis operator `1_{K_n ϖ^λ K_n} ∈ SphericalHeckeAlgebra 𝒪 F n`. -/
def cartanHecke {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (lam : Fin n → ℤ) :
    SphericalHeckeAlgebra 𝒪 F n :=
  doubleCosetIndicator 𝒪 F (uniformizerDiag F hϖ lam)

/-- Definitional unfolding of `cartanHecke`. -/
theorem cartanHecke_def {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (lam : Fin n → ℤ) :
    cartanHecke F hϖ lam = doubleCosetIndicator 𝒪 F (uniformizerDiag F hϖ lam) :=
  rfl

/-- The `k`-th miniscule Hecke operator `T_k = 1_{K_n ϖ^(ω_k) K_n}`. -/
def minisculeHecke {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n k : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n :=
  cartanHecke F hϖ (minisculeCoweight n k)

/-- Definitional unfolding of `minisculeHecke`. -/
theorem minisculeHecke_def {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n k : ℕ) :
    minisculeHecke F hϖ n k = cartanHecke F hϖ (minisculeCoweight n k) :=
  rfl

/-- Central scalar Hecke operator `1_{K_n ϖ^(m, ..., m) K_n}`. -/
def centralHecke {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) (m : ℤ) :
    SphericalHeckeAlgebra 𝒪 F n :=
  cartanHecke F hϖ (fun _ ↦ m)

/-- Inverse central Hecke operator `T_n⁻¹ = 1_{K_n ϖ^(-1, ..., -1) K_n}`. -/
def centralInvHecke {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n :=
  centralHecke F hϖ n (-1)

/-- Definitional unfolding of `centralInvHecke`. -/
theorem centralInvHecke_def {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    centralInvHecke F hϖ n = centralHecke F hϖ n (-1) :=
  rfl

@[scoped simp]
theorem minisculeHecke_zero {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    minisculeHecke F hϖ n 0 = 1 := by
  simp [minisculeHecke, cartanHecke]

/-- Right convolution with `centralHecke F hϖ n m` shifts evaluation by `ϖ^(-m, ..., -m)`. -/
theorem mul_centralHecke_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) (m : ℤ)
    (x : GL (Fin n) F) :
    (f * centralHecke F hϖ n m) x = f (x * uniformizerDiag F hϖ (fun _ ↦ -m)) := by
  classical
  let z_m : GL (Fin n) F := uniformizerDiag F hϖ (fun _ ↦ m)
  have hz_inv : z_m⁻¹ = uniformizerDiag F hϖ (fun _ ↦ -m) := uniformizerDiag_neg F hϖ _
  rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp,
    SphericalHeckeAlgebra.toCosetFinsupp_mul_apply]
  have hdc_iff : ∀ y : GL (Fin n) F,
      y ∈ glDoubleCoset 𝒪 F z_m ↔
        (QuotientGroup.mk y : GL (Fin n) F ⧸ integralGL 𝒪 F n) = QuotientGroup.mk z_m := by
    intro y
    constructor
    · intro hy
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
      symm
      rw [QuotientGroup.eq]
      have hcomm := uniformizerDiag_const_mul_comm F hϖ m k₁
      have heq : z_m⁻¹ * (k₁ * z_m * k₂) = k₁ * k₂ := by
        calc
          z_m⁻¹ * (k₁ * z_m * k₂) = z_m⁻¹ * (z_m * k₁ * k₂) := by
            rw [← hcomm]
          _ = k₁ * k₂ := by simp [mul_assoc]
      rw [heq]
      exact (integralGL 𝒪 F n).mul_mem hk₁ hk₂
    · intro hq
      have hk : z_m⁻¹ * y ∈ integralGL 𝒪 F n := QuotientGroup.eq.mp hq.symm
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨1, (integralGL 𝒪 F n).one_mem, z_m⁻¹ * y, hk, by simp⟩
  let q_target : GL (Fin n) F ⧸ integralGL 𝒪 F n := QuotientGroup.mk (x * z_m⁻¹)
  have hval_p : ∀ p : GL (Fin n) F ⧸ integralGL 𝒪 F n,
      (centralHecke F hϖ n m).toCosetFinsupp ((Quotient.out p)⁻¹ • QuotientGroup.mk x) =
        if p = q_target then 1 else 0 := by
    intro p
    change (doubleCosetIndicator 𝒪 F z_m) ((Quotient.out p)⁻¹ * x) = _
    rw [doubleCosetIndicator_apply]
    have hp_iff :
        (Quotient.out p)⁻¹ * x ∈ glDoubleCoset 𝒪 F z_m ↔ p = q_target := by
      rw [hdc_iff]
      constructor
      · intro h
        have hk : z_m⁻¹ * ((Quotient.out p)⁻¹ * x) ∈ integralGL 𝒪 F n :=
          QuotientGroup.eq.mp h.symm
        have hcomm := uniformizerDiag_const_mul_comm F hϖ (-m) (Quotient.out p)⁻¹
        rw [← hz_inv] at hcomm
        have hk' : (Quotient.out p)⁻¹ * (x * z_m⁻¹) ∈ integralGL 𝒪 F n := by
          have hcomm_x := uniformizerDiag_const_mul_comm F hϖ (-m) x
          rw [← hz_inv] at hcomm_x
          have heq : (Quotient.out p)⁻¹ * (x * z_m⁻¹) = z_m⁻¹ * ((Quotient.out p)⁻¹ * x) := by
            calc
              (Quotient.out p)⁻¹ * (x * z_m⁻¹) = (Quotient.out p)⁻¹ * (z_m⁻¹ * x) := by
                rw [hcomm_x]
              _ = ((Quotient.out p)⁻¹ * z_m⁻¹) * x := (mul_assoc _ _ _).symm
              _ = (z_m⁻¹ * (Quotient.out p)⁻¹) * x := by rw [hcomm]
              _ = z_m⁻¹ * ((Quotient.out p)⁻¹ * x) := mul_assoc _ _ _
          rwa [heq]
        have hout_p : QuotientGroup.mk (Quotient.out p) = p := Quotient.out_eq p
        rw [← hout_p]
        exact QuotientGroup.eq.mpr hk'
      · rintro rfl
        have hk : (Quotient.out q_target)⁻¹ * (x * z_m⁻¹) ∈ integralGL 𝒪 F n :=
          QuotientGroup.eq.mp (Quotient.out_eq q_target)
        have hcomm := uniformizerDiag_const_mul_comm F hϖ (-m) (Quotient.out q_target)⁻¹
        have hcomm_x := uniformizerDiag_const_mul_comm F hϖ (-m) x
        rw [← hz_inv] at hcomm hcomm_x
        have hk' : z_m⁻¹ * ((Quotient.out q_target)⁻¹ * x) ∈ integralGL 𝒪 F n := by
          have heq : z_m⁻¹ * ((Quotient.out q_target)⁻¹ * x) =
              (Quotient.out q_target)⁻¹ * (x * z_m⁻¹) := by
            calc
              z_m⁻¹ * ((Quotient.out q_target)⁻¹ * x) =
                  (z_m⁻¹ * (Quotient.out q_target)⁻¹) * x := (mul_assoc _ _ _).symm
              _ = ((Quotient.out q_target)⁻¹ * z_m⁻¹) * x := by rw [hcomm]
              _ = (Quotient.out q_target)⁻¹ * (z_m⁻¹ * x) := mul_assoc _ _ _
              _ = (Quotient.out q_target)⁻¹ * (x * z_m⁻¹) := by rw [hcomm_x]
          rwa [heq]
        exact (QuotientGroup.eq.mpr hk').symm
    by_cases hp : p = q_target
    · rw [ite_eq_left (hp_iff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (mt hp_iff.mp hp), ite_eq_right hp]
  simp_rw [hval_p, mul_ite, mul_one, mul_zero]
  rw [← hz_inv]
  change (f.toCosetFinsupp.support.sum fun p ↦
    if p = q_target then f.toCosetFinsupp p else 0) = f.toCosetFinsupp q_target
  by_cases hq : q_target ∈ f.toCosetFinsupp.support
  · rw [Finset.sum_ite_eq' f.toCosetFinsupp.support q_target, ite_eq_left hq]
  · rw [Finset.sum_ite_eq' f.toCosetFinsupp.support q_target, ite_eq_right hq]
    exact (Finsupp.notMem_support_iff.mp hq).symm

/-- Convolution of `cartanHecke F hϖ lam` with `centralHecke F hϖ n m` shifts `lam` by `m`. -/
theorem cartanHecke_mul_centralHecke {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (lam : Fin n → ℤ) (m : ℤ) :
    cartanHecke F hϖ lam * centralHecke F hϖ n m =
      cartanHecke F hϖ (lam + fun _ ↦ m) := by
  classical
  apply SphericalHeckeAlgebra.ext
  intro x
  rw [mul_centralHecke_apply, cartanHecke, cartanHecke, doubleCosetIndicator_apply,
    doubleCosetIndicator_apply]
  have hneg_pos : ((fun _ : Fin n ↦ -m) + fun _ ↦ m) = 0 := by
    ext _
    simp
  have hpos_neg : ((fun _ : Fin n ↦ m) + fun _ ↦ -m) = 0 := by
    ext _
    simp
  have hiff :
      x * uniformizerDiag F hϖ (fun _ ↦ -m) ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) ↔
        x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (lam + fun _ ↦ m)) := by
    constructor
    · intro hx
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hx
      refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
      have hm := congrArg (fun g ↦ g * uniformizerDiag F hϖ (fun _ ↦ m)) heq
      have hcomm := uniformizerDiag_const_mul_comm F hϖ m k₂
      calc
        x = x * uniformizerDiag F hϖ (fun _ ↦ -m) * uniformizerDiag F hϖ (fun _ ↦ m) := by
          rw [mul_assoc, ← uniformizerDiag_add, hneg_pos, uniformizerDiag_zero, mul_one]
        _ = k₁ * uniformizerDiag F hϖ lam * k₂ * uniformizerDiag F hϖ (fun _ ↦ m) := hm
        _ = k₁ * uniformizerDiag F hϖ (lam + fun _ ↦ m) * k₂ := by
          rw [uniformizerDiag_add]
          calc
            k₁ * uniformizerDiag F hϖ lam * k₂ * uniformizerDiag F hϖ (fun _ ↦ m) =
                k₁ * uniformizerDiag F hϖ lam * (k₂ * uniformizerDiag F hϖ (fun _ ↦ m)) :=
              mul_assoc _ _ _
            _ = k₁ * uniformizerDiag F hϖ lam * (uniformizerDiag F hϖ (fun _ ↦ m) * k₂) := by
              rw [hcomm]
            _ = k₁ * (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ m)) * k₂ := by
              simp [mul_assoc]
    · intro hx
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
      have hcomm := uniformizerDiag_const_mul_comm F hϖ (-m) k₂
      rw [uniformizerDiag_add]
      calc
        k₁ * (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ m)) * k₂ *
            uniformizerDiag F hϖ (fun _ ↦ -m)
          = k₁ * (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ m)) *
              (k₂ * uniformizerDiag F hϖ (fun _ ↦ -m)) := mul_assoc _ _ _
        _ = k₁ * (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ m)) *
              (uniformizerDiag F hϖ (fun _ ↦ -m) * k₂) := by rw [hcomm]
        _ = k₁ * uniformizerDiag F hϖ lam *
              (uniformizerDiag F hϖ (fun _ ↦ m) * uniformizerDiag F hϖ (fun _ ↦ -m)) * k₂ := by
            simp [mul_assoc]
        _ = k₁ * uniformizerDiag F hϖ lam * k₂ := by
            rw [← uniformizerDiag_add, hpos_neg, uniformizerDiag_zero, mul_one]
  by_cases hx : x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (lam + fun _ ↦ m))
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

/-- Right invertibility `T_n * T_n⁻¹ = 1` of the central miniscule Hecke operator. -/
theorem minisculeHecke_self_mul_centralInvHecke {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    minisculeHecke F hϖ n n * centralInvHecke F hϖ n = 1 := by
  rw [minisculeHecke, minisculeCoweight_self, centralInvHecke, cartanHecke_mul_centralHecke]
  have h0 : ((fun _ : Fin n ↦ (1 : ℤ)) + fun _ ↦ (-1 : ℤ)) = 0 := by
    ext _
    simp
  rw [h0, cartanHecke, uniformizerDiag_zero, doubleCosetIndicator_one]

/-- Left invertibility `T_n⁻¹ * T_n = 1` of the central miniscule Hecke operator. -/
theorem centralInvHecke_mul_minisculeHecke_self {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    centralInvHecke F hϖ n * minisculeHecke F hϖ n n = 1 := by
  have heq : minisculeHecke F hϖ n n = centralHecke F hϖ n 1 := by
    rw [minisculeHecke, minisculeCoweight_self, centralHecke]
  rw [heq, centralInvHecke, centralHecke, cartanHecke_mul_centralHecke]
  have h0 : ((fun _ : Fin n ↦ (-1 : ℤ)) + fun _ ↦ (1 : ℤ)) = 0 := by
    ext _
    simp
  rw [h0, cartanHecke, uniformizerDiag_zero, doubleCosetIndicator_one]

/-- Finite Cartan basis expansion: every `f : SphericalHeckeAlgebra 𝒪 F n` decomposes over the
finite set of antitone coweights `λ` where `f(ϖ^λ) ≠ 0`. -/
theorem eq_sum_cartanHecke {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (f : SphericalHeckeAlgebra 𝒪 F n) :
    ∃ S_c : Finset (Fin n → ℤ),
      (∀ lam ∈ S_c, Antitone lam ∧ f (uniformizerDiag F hϖ lam) ≠ 0) ∧
        f = ∑ lam ∈ S_c, f (uniformizerDiag F hϖ lam) • cartanHecke F hϖ lam := by
  classical
  let Raw : Finset (Fin n → ℤ) :=
    f.toCosetFinsupp.support.image fun q ↦ cartanWeight F hϖ (Quotient.out q)
  let S_c : Finset (Fin n → ℤ) := Raw.filter fun lam ↦ f (uniformizerDiag F hϖ lam) ≠ 0
  refine ⟨S_c, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨hmem_raw, hne⟩ := Finset.mem_filter.mp hlam
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem_raw
    exact ⟨(cartanWeight_spec F hϖ (Quotient.out q)).1, hne⟩
  · apply SphericalHeckeAlgebra.ext
    intro x
    let lam_x := cartanWeight F hϖ x
    obtain ⟨hanti_x, hx_dc⟩ := cartanWeight_spec F hϖ x
    have hfx_eq : f x = f (uniformizerDiag F hϖ lam_x) := f.apply_eq_of_mem_doubleCoset hx_dc
    have hsum_apply : ∀ (s : Finset (Fin n → ℤ))
        (h : (Fin n → ℤ) → SphericalHeckeAlgebra 𝒪 F n)
        (q : GL (Fin n) F ⧸ integralGL 𝒪 F n),
        (∑ a ∈ s, h a).toCosetFinsupp q = ∑ a ∈ s, (h a).toCosetFinsupp q := by
      intro s h q
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          SphericalHeckeAlgebra.toCosetFinsupp_add, Finsupp.add_apply, ih]
    have hrhs_apply :
        (∑ lam ∈ S_c, f (uniformizerDiag F hϖ lam) • cartanHecke F hϖ lam) x =
          ∑ lam ∈ S_c,
            f (uniformizerDiag F hϖ lam) *
              (if x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) then 1 else 0) := by
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, hsum_apply]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [SphericalHeckeAlgebra.toCosetFinsupp_smul, Finsupp.smul_apply, smul_eq_mul]
      congr 1
      exact doubleCosetIndicator_apply (uniformizerDiag F hϖ lam) x
    rw [hrhs_apply]
    have hterm : ∀ lam ∈ S_c,
        f (uniformizerDiag F hϖ lam) *
          (if x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) then (1 : ℂ) else 0) =
        if lam = lam_x then f (uniformizerDiag F hϖ lam_x) else 0 := by
      intro lam hlam
      have hanti_lam : Antitone lam := by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hlam).1
        exact (cartanWeight_spec F hϖ (Quotient.out q)).1
      by_cases heq : lam = lam_x
      · subst heq
        rw [ite_eq_left hx_dc, ite_eq_left rfl, mul_one]
      · have hnot_dc : x ∉ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) := by
          intro hmem_dc
          have hdc_eq :
              glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam_x) =
                glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) :=
            DoubleCoset.eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨x, hx_dc, hmem_dc⟩)
          have hmem_lam :
              uniformizerDiag F hϖ lam_x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) := by
            rw [← hdc_eq]
            exact DoubleCoset.mem_doubleCoset_self _ _ _
          exact heq (eq_of_antitone_doubleCoset_eq hϖ hanti_x hanti_lam hmem_lam).symm
        rw [ite_eq_right hnot_dc, ite_eq_right heq, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hfx0 : f x = 0
    · rw [hfx0]
      have hnot_mem : lam_x ∉ S_c := by
        intro hm
        exact (Finset.mem_filter.mp hm).2 (hfx_eq ▸ hfx0)
      rw [Finset.sum_ite_eq' S_c lam_x, ite_eq_right hnot_mem]
    · have hmem_S : lam_x ∈ S_c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨QuotientGroup.mk x, ?_, ?_⟩, ?_⟩
        · exact Finsupp.mem_support_iff.mpr hfx0
        · let q_x : GL (Fin n) F ⧸ integralGL 𝒪 F n := QuotientGroup.mk x
          obtain ⟨hanti_out, hout_dc⟩ := cartanWeight_spec F hϖ (Quotient.out q_x)
          have hk : (Quotient.out q_x)⁻¹ * x ∈ integralGL 𝒪 F n :=
            QuotientGroup.eq.mp (Quotient.out_eq q_x)
          obtain ⟨k₁, hk₁, k₂, hk₂, hout_eq⟩ := DoubleCoset.mem_doubleCoset.mp hout_dc
          have hx_out_dc :
              x ∈ glDoubleCoset 𝒪 F
                (uniformizerDiag F hϖ (cartanWeight F hϖ (Quotient.out q_x))) := by
            refine DoubleCoset.mem_doubleCoset.mpr
              ⟨k₁, hk₁, k₂ * ((Quotient.out q_x)⁻¹ * x),
                (integralGL 𝒪 F n).mul_mem hk₂ hk, ?_⟩
            calc
              x = Quotient.out q_x * ((Quotient.out q_x)⁻¹ * x) := by simp
              _ = (k₁ * uniformizerDiag F hϖ (cartanWeight F hϖ (Quotient.out q_x)) * k₂) *
                    ((Quotient.out q_x)⁻¹ * x) :=
                congrArg (fun a ↦ a * ((Quotient.out q_x)⁻¹ * x)) hout_eq
              _ = k₁ * uniformizerDiag F hϖ (cartanWeight F hϖ (Quotient.out q_x)) *
                    (k₂ * ((Quotient.out q_x)⁻¹ * x)) := by simp [mul_assoc]
          have hdc_eq :
              glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam_x) =
                glDoubleCoset 𝒪 F
                  (uniformizerDiag F hϖ (cartanWeight F hϖ (Quotient.out q_x))) :=
            DoubleCoset.eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨x, hx_dc, hx_out_dc⟩)
          have hmem_diag :
              uniformizerDiag F hϖ lam_x ∈
                glDoubleCoset 𝒪 F
                  (uniformizerDiag F hϖ (cartanWeight F hϖ (Quotient.out q_x))) := by
            rw [← hdc_eq]
            exact DoubleCoset.mem_doubleCoset_self _ _ _
          exact (eq_of_antitone_doubleCoset_eq hϖ hanti_x hanti_out hmem_diag).symm
        · rwa [← hfx_eq]
      rw [Finset.sum_ite_eq' S_c lam_x, ite_eq_left hmem_S, hfx_eq]

/-! ### 3. Concrete Rank-`2` `p`-Adic Ground Producers -/

/-- Closed concrete `2`-adic rank-`2` miniscule Hecke operator
`T_1 ∈ SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2`. -/
def padicTwoMinisculeHecke : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2 :=
  let hPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let finInst : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    Finite.of_equiv (ZMod 2) (@PadicInt.residueField 2 hPrime).symm.toEquiv
  @minisculeHecke ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ _ (@PadicInt.irreducible_p 2 hPrime) 2 1

/-- Closed concrete `3`-adic rank-`2` miniscule Hecke operator
`T_1 ∈ SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2`. -/
def padicThreeMinisculeHecke : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2 :=
  let hPrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let finInst : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
    Finite.of_equiv (ZMod 3) (@PadicInt.residueField 3 hPrime).symm.toEquiv
  @minisculeHecke ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ _ (@PadicInt.irreducible_p 3 hPrime) 2 1

/-- Non-degeneracy of `padicTwoMinisculeHecke`: it is nonzero and distinct from `1`. -/
theorem padicTwoMinisculeHecke_ne_zero_and_ne_one :
    padicTwoMinisculeHecke ≠ 0 ∧ padicTwoMinisculeHecke ≠ 1 := by
  classical
  have hPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let finInst : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    Finite.of_equiv (ZMod 2) (@PadicInt.residueField 2 hPrime).symm.toEquiv
  let g₁ : GL (Fin 2) ℚ_[2] :=
    uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 hPrime) (minisculeCoweight 2 1)
  have hmin_eq : minisculeCoweight 2 1 = fun i : Fin 2 ↦ if i.val = 0 then (1 : ℤ) else 0 := by
    funext i
    dsimp only [minisculeCoweight_def]
    omega
  refine ⟨?_, ?_⟩
  · intro h0
    have hval := congrArg (fun f : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2 ↦ f g₁) h0
    have hself : g₁ ∈ glDoubleCoset ℤ_[2] ℚ_[2] g₁ := DoubleCoset.mem_doubleCoset_self _ _ _
    have hlhs : padicTwoMinisculeHecke g₁ = 1 := by
      change @doubleCosetIndicator ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 g₁ g₁ = 1
      rw [@doubleCosetIndicator_apply ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 g₁ g₁,
        ite_eq_left hself]
    have hrhs : (0 : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2) g₁ = 0 := rfl
    rw [hlhs, hrhs] at hval
    exact one_ne_zero hval
  · intro h1
    have hval := congrArg (fun f : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2 ↦ f 1) h1
    have hnot_dc : (1 : GL (Fin 2) ℚ_[2]) ∉ glDoubleCoset ℤ_[2] ℚ_[2] g₁ := by
      intro hmem
      have h_eq : glDoubleCoset ℤ_[2] ℚ_[2] (1 : GL (Fin 2) ℚ_[2]) =
          glDoubleCoset ℤ_[2] ℚ_[2] g₁ :=
        DoubleCoset.eq_of_not_disjoint
          (Set.not_disjoint_iff.mpr ⟨1, DoubleCoset.mem_doubleCoset_self _ _ _, hmem⟩)
      dsimp only [g₁] at h_eq
      rw [hmin_eq] at h_eq
      exact padicTwo_cartan_doubleCoset_ne.2 h_eq
    have hlhs : padicTwoMinisculeHecke 1 = 0 := by
      change @doubleCosetIndicator ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 g₁ 1 = 0
      rw [@doubleCosetIndicator_apply ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ 2 g₁ 1, ite_eq_right hnot_dc]
    have hrhs : (1 : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2) 1 = 1 := by
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, SphericalHeckeAlgebra.toCosetFinsupp_one,
        Finsupp.single_eq_same]
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval

/-- Non-degeneracy of `padicThreeMinisculeHecke`: it is nonzero and distinct from `1`. -/
theorem padicThreeMinisculeHecke_ne_zero_and_ne_one :
    padicThreeMinisculeHecke ≠ 0 ∧ padicThreeMinisculeHecke ≠ 1 := by
  classical
  have hPrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let finInst : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
    Finite.of_equiv (ZMod 3) (@PadicInt.residueField 3 hPrime).symm.toEquiv
  let g₁ : GL (Fin 2) ℚ_[3] :=
    uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 hPrime) (minisculeCoweight 2 1)
  have hmin_eq : minisculeCoweight 2 1 = fun i : Fin 2 ↦ if i.val = 0 then (1 : ℤ) else 0 := by
    funext i
    dsimp only [minisculeCoweight_def]
    omega
  refine ⟨?_, ?_⟩
  · intro h0
    have hval := congrArg (fun f : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2 ↦ f g₁) h0
    have hself : g₁ ∈ glDoubleCoset ℤ_[3] ℚ_[3] g₁ := DoubleCoset.mem_doubleCoset_self _ _ _
    have hlhs : padicThreeMinisculeHecke g₁ = 1 := by
      change @doubleCosetIndicator ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 g₁ g₁ = 1
      rw [@doubleCosetIndicator_apply ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 g₁ g₁,
        ite_eq_left hself]
    have hrhs : (0 : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2) g₁ = 0 := rfl
    rw [hlhs, hrhs] at hval
    exact one_ne_zero hval
  · intro h1
    have hval := congrArg (fun f : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2 ↦ f 1) h1
    have hnot_dc : (1 : GL (Fin 2) ℚ_[3]) ∉ glDoubleCoset ℤ_[3] ℚ_[3] g₁ := by
      intro hmem
      have h_eq : glDoubleCoset ℤ_[3] ℚ_[3] (1 : GL (Fin 2) ℚ_[3]) =
          glDoubleCoset ℤ_[3] ℚ_[3] g₁ :=
        DoubleCoset.eq_of_not_disjoint
          (Set.not_disjoint_iff.mpr ⟨1, DoubleCoset.mem_doubleCoset_self _ _ _, hmem⟩)
      dsimp only [g₁] at h_eq
      rw [hmin_eq] at h_eq
      exact padicThree_cartan_doubleCoset_ne.2 h_eq
    have hlhs : padicThreeMinisculeHecke 1 = 0 := by
      change @doubleCosetIndicator ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 g₁ 1 = 0
      rw [@doubleCosetIndicator_apply ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ 2 g₁ 1, ite_eq_right hnot_dc]
    have hrhs : (1 : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2) 1 = 1 := by
      rw [SphericalHeckeAlgebra.apply_eq_toCosetFinsupp, SphericalHeckeAlgebra.toCosetFinsupp_one,
        Finsupp.single_eq_same]
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval

end SphericalHecke
