module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Lubin–Tate–Dieudonné Formal Deformation Rings and Ordinary Block Displays

This module develops the algebraic core of classical Serre–Tate and Lubin–Tate–Dieudonné formal
deformation theory for ordinary $p$-divisible groups and ordinary abelian varieties (Lubin, Serre,
and Tate, Woods Hole Summer Institute Lecture Notes, 1964, and Gross, *Invent. Math.* 84 (1986),
321–326) alongside Zink's normal block display theory and Henselian slope splitting (Zink,
*Astérisque* 278 (2002), 127–248), proved unconditionally under standard Lean axioms:

1. **Covariant Dieudonné $(F, V)$-crystals and Witt-vector displays**: semilinear Frobenius and
   twisted Verschiebung operators satisfying $F V = V F = p$, prime-power iterates, direct sums,
   the canonical Witt-vector crystal on `WittVector p k` in characteristic $p$, and explicit
   rank-$d$ multiplicative and rank-$c$ étale matrix crystals.
2. **Zink ordinary block displays and Henselian contraction**: $(d + c) \times (d + c)$ block
   displays `OrdinaryBlockDisplay` with invertible diagonal blocks in `Matrix.GeneralLinearGroup`,
   ideal-power contraction of the nonlinear Riccati slope-splitting operator
   $\mathcal{T}(U) = (B + \pi A U^\sigma + A U^\sigma C U^\sigma) D^{-1}$, unique fixed-point
   existence across nilpotent thickening ideals, and upper-triangular block-display intertwining.
3. **Formal multiplicative group law and principal units**: the multiplicative formal group law
   $X +_{\widehat{\mathbb{G}}_m} Y = X + Y + X Y$ on elements and in `MvPowerSeries (Fin 2) R`, the
   principal unit subgroup $1 + \mathfrak{m} \le R^\times$ of a local ring $(R, \mathfrak{m})$, and
   its canonical bijection with $\mathfrak{m}$.
4. **Serre–Tate bilinear pairings, Baer sum, Cartier duality, and universal coordinates**:
   classification of $\mathbb{Z}$-bi-multiplicative pairings on $\mathbb{Z}^d \times \mathbb{Z}^c$
   by $d \times c$ matrices, the Baer-sum group law on `OrdinaryDeformation` matching entrywise
   multiplication of Serre–Tate $q$-coordinates, Cartier duality transpose symmetry, and
   pro-representability of adically continuous $R_0$-algebra morphisms out of
   `MvPowerSeries (Fin d × Fin c) R₀` with universal coordinates $1 + X_{i,j}$.
5. **Concrete ground producers and sharpness counterexamples**: rank-$(1, 1)$ Lubin–Tate elliptic
   displays and non-canonical deformations over `ZMod (p ^ n)`, higher-rank universal block
   displays over `MvPowerSeries`, supersingular slope-splitting failure (both non-existence and
   non-uniqueness when $D$ is non-invertible), and non-polarized Cartier asymmetry.

## Main declarations

* `AlgebraicGeometry.AbelianVarieties.DieudonneCrystal`,
  `AlgebraicGeometry.AbelianVarieties.DieudonneCrystalHom`,
  `AlgebraicGeometry.AbelianVarieties.wittDieudonneCrystal`,
  `AlgebraicGeometry.AbelianVarieties.multiplicativeRankCrystal`,
  `AlgebraicGeometry.AbelianVarieties.etaleRankCrystal`
* `AlgebraicGeometry.AbelianVarieties.OrdinaryBlockDisplay`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryBlockDisplay.zinkStep`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryBlockDisplay.zinkStep_sub_mem_pow_succ`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryBlockDisplay.existsUnique_zinkFixedPoint`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryBlockDisplay.blockUpperTriangular_mul_slopeGraph`
* `AlgebraicGeometry.AbelianVarieties.formalGmAdd`,
  `AlgebraicGeometry.AbelianVarieties.formalGmSeries`,
  `AlgebraicGeometry.AbelianVarieties.principalUnitSubgroup`,
  `AlgebraicGeometry.AbelianVarieties.principalUnitOfMaximal`,
  `AlgebraicGeometry.AbelianVarieties.principalUnitEquivMaximal`
* `AlgebraicGeometry.AbelianVarieties.SerreTatePairing`,
  `AlgebraicGeometry.AbelianVarieties.serreTatePairingMulEquivMatrix`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryDeformation`,
  `AlgebraicGeometry.AbelianVarieties.ordinaryDeformationMulEquivPairing`,
  `AlgebraicGeometry.AbelianVarieties.OrdinaryDeformation.pairing_cartierDual`,
  `AlgebraicGeometry.AbelianVarieties.universalQCoordUnit`,
  `AlgebraicGeometry.AbelianVarieties.aevalNilpotentIdeal`,
  `AlgebraicGeometry.AbelianVarieties.universalDeformationClassifyingEquiv`
* `AlgebraicGeometry.AbelianVarieties.lubinTateEllipticDisplayZMod`,
  `AlgebraicGeometry.AbelianVarieties.lubinTateEllipticDeformationZMod_nontrivial`,
  `AlgebraicGeometry.AbelianVarieties.supersingularSlopeEquation_inconsistent`,
  `AlgebraicGeometry.AbelianVarieties.supersingularSlopeEquation_nonunique`,
  `AlgebraicGeometry.AbelianVarieties.exists_asymmetric_surface_deformation`
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties

/-! ### Covariant Dieudonné Crystals and Witt-Vector Operators -/

/-- A covariant Dieudonné crystal over `(R, σ, p)` on an `R`-module `M`, equipped with a
`σ`-semilinear Frobenius operator `frob` and a `σ`-twisted Verschiebung operator `verschiebung`
whose both compositions equal multiplication by `p`. -/
structure DieudonneCrystal {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The Frobenius additive endomorphism `F : M →+ M`. -/
  frob : M →+ M
  /-- The Verschiebung additive endomorphism `V : M →+ M`. -/
  verschiebung : M →+ M
  /-- `σ`-semilinearity of Frobenius: `F (r • m) = σ r • F m`. -/
  frob_smul : ∀ (r : R) (m : M), frob (r • m) = σ r • frob m
  /-- `σ`-twisted scalar rule for Verschiebung: `V (σ r • m) = r • V m`. -/
  verschiebung_smul : ∀ (r : R) (m : M), verschiebung (σ r • m) = r • verschiebung m
  /-- Composite identity `F (V m) = (p : R) • m`. -/
  frob_verschiebung : ∀ m : M, frob (verschiebung m) = (p : R) • m
  /-- Composite identity `V (F m) = (p : R) • m`. -/
  verschiebung_frob : ∀ m : M, verschiebung (frob m) = (p : R) • m

/-- An `R`-linear morphism between two covariant Dieudonné crystals commuting with both Frobenius
and Verschiebung. -/
structure DieudonneCrystalHom {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (C₁ : DieudonneCrystal σ p M₁) (C₂ : DieudonneCrystal σ p M₂) where
  /-- Underlying `R`-linear homomorphism `M₁ →ₗ[R] M₂`. -/
  toLinearMap : M₁ →ₗ[R] M₂
  /-- Intertwining with Frobenius: `φ (F₁ m) = F₂ (φ m)`. -/
  map_frob : ∀ m : M₁, toLinearMap (C₁.frob m) = C₂.frob (toLinearMap m)
  /-- Intertwining with Verschiebung: `φ (V₁ m) = V₂ (φ m)`. -/
  map_verschiebung : ∀ m : M₁, toLinearMap (C₁.verschiebung m) = C₂.verschiebung (toLinearMap m)

namespace DieudonneCrystalHom

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Extensionality for morphisms of covariant Dieudonné crystals. -/
theorem ext {C₁ : DieudonneCrystal σ p M₁} {C₂ : DieudonneCrystal σ p M₂}
    {f g : DieudonneCrystalHom C₁ C₂} (h : ∀ m, f.toLinearMap m = g.toLinearMap m) : f = g := by
  cases f
  cases g
  congr
  exact LinearMap.ext h

/-- The identity morphism of a covariant Dieudonné crystal. -/
def id (C : DieudonneCrystal σ p M₁) : DieudonneCrystalHom C C where
  toLinearMap := LinearMap.id
  map_frob _ := rfl
  map_verschiebung _ := rfl

/-- Composition of morphisms of covariant Dieudonné crystals. -/
def comp {C₁ : DieudonneCrystal σ p M₁} {C₂ : DieudonneCrystal σ p M₂}
    {C₃ : DieudonneCrystal σ p M₃}
    (g : DieudonneCrystalHom C₂ C₃) (f : DieudonneCrystalHom C₁ C₂) :
    DieudonneCrystalHom C₁ C₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_frob m := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [f.map_frob, g.map_frob]
  map_verschiebung m := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [f.map_verschiebung, g.map_verschiebung]

/-- Evaluating a composed crystal morphism applies the two linear maps sequentially. -/
@[scoped simp]
theorem comp_toLinearMap {C₁ : DieudonneCrystal σ p M₁} {C₂ : DieudonneCrystal σ p M₂}
    {C₃ : DieudonneCrystal σ p M₃}
    (g : DieudonneCrystalHom C₂ C₃) (f : DieudonneCrystalHom C₁ C₂) (m : M₁) :
    (g.comp f).toLinearMap m = g.toLinearMap (f.toLinearMap m) := rfl

/-- Evaluating the identity crystal morphism returns the input element. -/
@[scoped simp]
theorem id_toLinearMap (C : DieudonneCrystal σ p M₁) (m : M₁) :
    (id C).toLinearMap m = m := rfl

end DieudonneCrystalHom

/-- Pointwise additive group structure on morphisms between covariant Dieudonné crystals. -/
scoped instance instAddCommGroupDieudonneCrystalHom {R : Type*} [CommRing R] {σ : R →+* R}
    {p : ℕ} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {C₁ : DieudonneCrystal σ p M₁} {C₂ : DieudonneCrystal σ p M₂} :
    AddCommGroup (DieudonneCrystalHom C₁ C₂) where
  zero := ⟨0, fun _ => by simp, fun _ => by simp⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap,
    fun m => by simp only [LinearMap.add_apply, map_add, f.map_frob, g.map_frob],
    fun m => by simp only [LinearMap.add_apply, map_add, f.map_verschiebung, g.map_verschiebung]⟩
  neg f := ⟨-f.toLinearMap,
    fun m => by simp only [LinearMap.neg_apply, map_neg, f.map_frob],
    fun m => by simp only [LinearMap.neg_apply, map_neg, f.map_verschiebung]⟩
  nsmul n f := ⟨n • f.toLinearMap,
    fun m => by simp only [LinearMap.smul_apply, map_nsmul, f.map_frob],
    fun m => by simp only [LinearMap.smul_apply, map_nsmul, f.map_verschiebung]⟩
  zsmul n f := ⟨n • f.toLinearMap,
    fun m => by simp only [LinearMap.smul_apply, map_zsmul, f.map_frob],
    fun m => by simp only [LinearMap.smul_apply, map_zsmul, f.map_verschiebung]⟩
  add_assoc f g h := DieudonneCrystalHom.ext fun m =>
    add_assoc (f.toLinearMap m) (g.toLinearMap m) (h.toLinearMap m)
  zero_add f := DieudonneCrystalHom.ext fun m => zero_add (f.toLinearMap m)
  add_zero f := DieudonneCrystalHom.ext fun m => add_zero (f.toLinearMap m)
  nsmul_zero f := DieudonneCrystalHom.ext fun m => zero_nsmul (f.toLinearMap m)
  nsmul_succ n f := DieudonneCrystalHom.ext fun m => succ_nsmul (f.toLinearMap m) n
  zsmul_zero' f := DieudonneCrystalHom.ext fun m => zero_zsmul (f.toLinearMap m)
  zsmul_succ' n f := DieudonneCrystalHom.ext fun m =>
    SubNegMonoid.zsmul_succ' n (f.toLinearMap m)
  zsmul_neg' n f := DieudonneCrystalHom.ext fun m =>
    SubNegMonoid.zsmul_neg' n (f.toLinearMap m)
  neg_add_cancel f := DieudonneCrystalHom.ext fun m => neg_add_cancel (f.toLinearMap m)
  add_comm f g := DieudonneCrystalHom.ext fun m => add_comm (f.toLinearMap m) (g.toLinearMap m)

namespace DieudonneCrystal

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Applying Frobenius after Verschiebung scales by `(p : R)`. -/
@[scoped simp]
theorem frob_verschiebung_apply (C : DieudonneCrystal σ p M) (m : M) :
    C.frob (C.verschiebung m) = (p : R) • m :=
  C.frob_verschiebung m

/-- Applying Verschiebung after Frobenius scales by `(p : R)`. -/
@[scoped simp]
theorem verschiebung_frob_apply (C : DieudonneCrystal σ p M) (m : M) :
    C.verschiebung (C.frob m) = (p : R) • m :=
  C.verschiebung_frob m

/-- Iterated composite identity `F^[n] (V^[n] m) = ((p ^ n : ℕ) : R) • m`. -/
theorem frob_iterate_verschiebung_iterate (C : DieudonneCrystal σ p M) (n : ℕ) (m : M) :
    (C.frob : M → M)^[n] ((C.verschiebung : M → M)^[n] m) = ((p ^ n : ℕ) : R) • m := by
  induction n generalizing m with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    rw [ih (C.verschiebung m), C.frob_smul, map_natCast, C.frob_verschiebung]
    rw [smul_smul, Nat.pow_succ, Nat.cast_mul, mul_comm]

/-- Iterated composite identity `V^[n] (F^[n] m) = ((p ^ n : ℕ) : R) • m`. -/
theorem verschiebung_iterate_frob_iterate (C : DieudonneCrystal σ p M) (n : ℕ) (m : M) :
    (C.verschiebung : M → M)^[n] ((C.frob : M → M)^[n] m) = ((p ^ n : ℕ) : R) • m := by
  induction n generalizing m with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (C.frob m)]
    have hcast : (((p ^ n : ℕ) : R) • C.frob m) = σ ((p ^ n : ℕ) : R) • C.frob m := by
      rw [map_natCast]
    rw [hcast, C.verschiebung_smul, C.verschiebung_frob]
    rw [smul_smul, Nat.pow_succ, Nat.cast_mul, mul_comm]

end DieudonneCrystal

/-- Direct sum (Cartesian product) of two covariant Dieudonné crystals over `(R, σ, p)`. -/
def prodDieudonneCrystal {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (C₁ : DieudonneCrystal σ p M₁) (C₂ : DieudonneCrystal σ p M₂) :
    DieudonneCrystal σ p (M₁ × M₂) where
  frob := ⟨⟨fun x => (C₁.frob x.1, C₂.frob x.2), by simp⟩, fun _ _ => by simp⟩
  verschiebung := ⟨⟨fun x => (C₁.verschiebung x.1, C₂.verschiebung x.2), by simp⟩,
    fun _ _ => by simp⟩
  frob_smul r x := Prod.ext (C₁.frob_smul r x.1) (C₂.frob_smul r x.2)
  verschiebung_smul r x := Prod.ext (C₁.verschiebung_smul r x.1) (C₂.verschiebung_smul r x.2)
  frob_verschiebung x := Prod.ext (C₁.frob_verschiebung x.1) (C₂.frob_verschiebung x.2)
  verschiebung_frob x := Prod.ext (C₁.verschiebung_frob x.1) (C₂.verschiebung_frob x.2)

/-- Canonical ground covariant Dieudonné crystal on the ring of `p`-typical Witt vectors
`WittVector p k` over a characteristic-`p` commutative ring `k`. -/
noncomputable def wittDieudonneCrystal (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] :
    DieudonneCrystal (WittVector.frobenius (p := p) (R := k)) p (WittVector p k) where
  frob := (WittVector.frobenius (p := p) (R := k)).toAddMonoidHom
  verschiebung := WittVector.verschiebung
  frob_smul r m := by
    change WittVector.frobenius (r * m) = WittVector.frobenius r * WittVector.frobenius m
    exact map_mul _ r m
  verschiebung_smul r m := by
    change WittVector.verschiebung (WittVector.frobenius r * m) = r * WittVector.verschiebung m
    rw [mul_comm (WittVector.frobenius r) m, WittVector.verschiebung_mul_frobenius, mul_comm]
  frob_verschiebung m := by
    change WittVector.frobenius (WittVector.verschiebung m) = (p : WittVector p k) * m
    rw [WittVector.frobenius_verschiebung, mul_comm]
  verschiebung_frob m := by
    change WittVector.verschiebung (WittVector.frobenius m) = (p : WittVector p k) * m
    rw [WittVector.verschiebung_frobenius, mul_comm]

/-- Canonical rank-`d` multiplicative crystal on `Fin d → R` over `(R, id, p)` associated to
`A ∈ GL_d(R)`, with invertible Verschiebung `V x = A⁻¹ *ᵥ x` and Frobenius `F x = p • (A *ᵥ x)`. -/
def multiplicativeRankCrystal {R : Type*} [CommRing R] (p d : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin d) R) :
    DieudonneCrystal (RingHom.id R) p (Fin d → R) where
  frob := ⟨⟨fun x => (p : R) • A.val.mulVec x, by simp⟩,
    fun x y => by simp [Matrix.mulVec_add, smul_add]⟩
  verschiebung := ⟨⟨fun x => (A⁻¹).val.mulVec x, by simp⟩,
    fun x y => by simp [Matrix.mulVec_add]⟩
  frob_smul r x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply]
    rw [Matrix.mulVec_smul, smul_comm]
  verschiebung_smul r x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply, Matrix.mulVec_smul]
  frob_verschiebung x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  verschiebung_frob x := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Canonical rank-`c` étale crystal on `Fin c → R` over `(R, id, p)` associated to
`D ∈ GL_c(R)`, with invertible Frobenius `F y = D *ᵥ y` and Verschiebung `V y = p • (D⁻¹ *ᵥ y)`. -/
def etaleRankCrystal {R : Type*} [CommRing R] (p c : ℕ)
    (D : Matrix.GeneralLinearGroup (Fin c) R) :
    DieudonneCrystal (RingHom.id R) p (Fin c → R) where
  frob := ⟨⟨fun y => D.val.mulVec y, by simp⟩, fun x y => by simp [Matrix.mulVec_add]⟩
  verschiebung := ⟨⟨fun y => (p : R) • (D⁻¹).val.mulVec y, by simp⟩,
    fun x y => by simp [Matrix.mulVec_add, smul_add]⟩
  frob_smul r y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply, Matrix.mulVec_smul]
  verschiebung_smul r y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply]
    rw [Matrix.mulVec_smul, smul_comm]
  frob_verschiebung y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  verschiebung_frob y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-! ### Zink Ordinary Block Displays and Henselian Slope Splitting -/

/-- A ring endomorphism preserving an ideal `I` preserves every power `I ^ k`. -/
theorem sigma_mem_ideal_pow {R : Type*} [CommRing R] (σ : R →+* R) (I : Ideal R)
    (hσ : ∀ r ∈ I, σ r ∈ I) (k : ℕ) {r : R} (hr : r ∈ I ^ k) : σ r ∈ I ^ k := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih hx) (hσ y hy)
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

private lemma matrix_mul_mem_ideal_left {R : Type*} [CommRing R] {m n l : Type*} [Fintype n]
    (I : Ideal R) {X : Matrix m n R} (hX : ∀ i j, X i j ∈ I) (Y : Matrix n l R)
    (i : m) (j : l) : (X * Y) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem I fun k _ => Ideal.mul_mem_right (Y k j) I (hX i k)

private lemma matrix_mul_mem_ideal_right {R : Type*} [CommRing R] {m n l : Type*} [Fintype n]
    (I : Ideal R) (X : Matrix m n R) {Y : Matrix n l R} (hY : ∀ i j, Y i j ∈ I)
    (i : m) (j : l) : (X * Y) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem I fun k _ => Ideal.mul_mem_left I (X i k) (hY k j)

private lemma matrix_mul_mem_ideal_mul {R : Type*} [CommRing R] {m n l : Type*} [Fintype n]
    (I J : Ideal R) {X : Matrix m n R} {Y : Matrix n l R}
    (hX : ∀ i j, X i j ∈ I) (hY : ∀ i j, Y i j ∈ J) (i : m) (j : l) :
    (X * Y) i j ∈ I * J := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem (I * J) fun k _ => Ideal.mul_mem_mul (hX i k) (hY k j)

/-- An ordinary block display of connected multiplicative dimension `d` and étale rank `c` over a
commutative ring `R` (Zink, *Astérisque* 278 (2002), Section 1), consisting of invertible diagonal
blocks `A ∈ GL_d(R)` and `D ∈ GL_c(R)` together with off-diagonal blocks `B` and `C`. -/
structure OrdinaryBlockDisplay (d c : ℕ) (R : Type*) [CommRing R] where
  /-- Invertible connected-multiplicative diagonal block `A ∈ GL_d(R)`. -/
  connBlock : Matrix.GeneralLinearGroup (Fin d) R
  /-- Upper-right extension deformation block `B ∈ Mat_{d × c}(R)`. -/
  extBlock : Matrix (Fin d) (Fin c) R
  /-- Lower-left nilpotent coupling block `C ∈ Mat_{c × d}(R)`. -/
  lowerBlock : Matrix (Fin c) (Fin d) R
  /-- Invertible étale diagonal block `D ∈ GL_c(R)`. -/
  etaleBlock : Matrix.GeneralLinearGroup (Fin c) R

namespace OrdinaryBlockDisplay

variable {d c : ℕ} {R : Type*} [CommRing R]

/-- The `(d + c) × (d + c)` normal-form block matrix `fromBlocks A B C D` of an ordinary block
display. -/
def toBlockMatrix (P : OrdinaryBlockDisplay d c R) :
    Matrix (Fin d ⊕ Fin c) (Fin d ⊕ Fin c) R :=
  Matrix.fromBlocks P.connBlock.val P.extBlock P.lowerBlock P.etaleBlock.val

/-- Upper-left block of `toBlockMatrix` recovers `connBlock`. -/
@[scoped simp]
theorem toBlockMatrix_inl_inl (P : OrdinaryBlockDisplay d c R) (i j : Fin d) :
    P.toBlockMatrix (Sum.inl i) (Sum.inl j) = P.connBlock.val i j :=
  rfl

/-- Upper-right block of `toBlockMatrix` recovers `extBlock`. -/
@[scoped simp]
theorem toBlockMatrix_inl_inr (P : OrdinaryBlockDisplay d c R) (i : Fin d) (j : Fin c) :
    P.toBlockMatrix (Sum.inl i) (Sum.inr j) = P.extBlock i j :=
  rfl

/-- Zink's nonlinear Riccati slope-splitting operator
`T(U) = (B + π • (A * U^σ) + A * U^σ * C * U^σ) * D⁻¹` on `Mat_{d × c}(R)`. -/
def zinkStep (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (U : Matrix (Fin d) (Fin c) R) : Matrix (Fin d) (Fin c) R :=
  let Uσ : Matrix (Fin d) (Fin c) R := U.map σ
  let Dinv : Matrix (Fin c) (Fin c) R := (P.etaleBlock⁻¹).val
  (P.extBlock + π • (P.connBlock.val * Uσ) +
      P.connBlock.val * Uσ * P.lowerBlock * Uσ) * Dinv

/-- Ideal-power contraction of Zink's Riccati operator: if `U - V` has entries in `I ^ k`, then
`zinkStep P σ π U - zinkStep P σ π V` has entries in `I ^ (k + 1)`. -/
theorem zinkStep_sub_mem_pow_succ (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (I : Ideal R) (hσ : ∀ r ∈ I, σ r ∈ I) (hπ : π ∈ I) (hC : ∀ i j, P.lowerBlock i j ∈ I)
    {k : ℕ} {U V : Matrix (Fin d) (Fin c) R} (hUV : ∀ i j, (U - V) i j ∈ I ^ k)
    (i : Fin d) (j : Fin c) :
    (P.zinkStep σ π U - P.zinkStep σ π V) i j ∈ I ^ (k + 1) := by
  let Uσ : Matrix (Fin d) (Fin c) R := U.map σ
  let Vσ : Matrix (Fin d) (Fin c) R := V.map σ
  let Δ : Matrix (Fin d) (Fin c) R := Uσ - Vσ
  let Dinv : Matrix (Fin c) (Fin c) R := (P.etaleBlock⁻¹).val
  have hΔ : ∀ a b, Δ a b ∈ I ^ k := by
    intro a b
    change σ (U a b) - σ (V a b) ∈ I ^ k
    rw [← map_sub]
    exact sigma_mem_ideal_pow σ I hσ k (hUV a b)
  have hdiff :
      P.zinkStep σ π U - P.zinkStep σ π V =
        (π • (P.connBlock.val * Δ) +
            (P.connBlock.val * (Δ * P.lowerBlock * Uσ) +
              P.connBlock.val * (Vσ * (P.lowerBlock * Δ)))) * Dinv := by
    dsimp [zinkStep, Uσ, Vσ, Δ, Dinv]
    rw [← Matrix.sub_mul]
    congr 1
    have hquad :
        P.connBlock.val * U.map σ * P.lowerBlock * U.map σ -
            P.connBlock.val * V.map σ * P.lowerBlock * V.map σ =
          P.connBlock.val * ((U.map σ - V.map σ) * P.lowerBlock * U.map σ) +
            P.connBlock.val * (V.map σ * (P.lowerBlock * (U.map σ - V.map σ))) := by
      calc
        P.connBlock.val * U.map σ * P.lowerBlock * U.map σ -
            P.connBlock.val * V.map σ * P.lowerBlock * V.map σ
          = (P.connBlock.val * U.map σ * P.lowerBlock * U.map σ -
              P.connBlock.val * V.map σ * P.lowerBlock * U.map σ) +
            (P.connBlock.val * V.map σ * P.lowerBlock * U.map σ -
              P.connBlock.val * V.map σ * P.lowerBlock * V.map σ) := by
            abel
        _ = P.connBlock.val * ((U.map σ - V.map σ) * P.lowerBlock * U.map σ) +
              P.connBlock.val * (V.map σ * (P.lowerBlock * (U.map σ - V.map σ))) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hlin :
        π • (P.connBlock.val * U.map σ) - π • (P.connBlock.val * V.map σ) =
          π • (P.connBlock.val * (U.map σ - V.map σ)) := by
      rw [← smul_sub, Matrix.mul_sub]
    calc
      (P.extBlock + π • (P.connBlock.val * U.map σ) +
            P.connBlock.val * U.map σ * P.lowerBlock * U.map σ) -
          (P.extBlock + π • (P.connBlock.val * V.map σ) +
            P.connBlock.val * V.map σ * P.lowerBlock * V.map σ)
        = (π • (P.connBlock.val * U.map σ) - π • (P.connBlock.val * V.map σ)) +
          (P.connBlock.val * U.map σ * P.lowerBlock * U.map σ -
            P.connBlock.val * V.map σ * P.lowerBlock * V.map σ) := by
          abel
      _ = _ := by rw [hlin, hquad]
  rw [hdiff]
  refine matrix_mul_mem_ideal_left (I ^ (k + 1)) ?_ Dinv i j
  intro a b
  rw [Matrix.add_apply, Matrix.add_apply]
  apply Submodule.add_mem (I ^ (k + 1))
  · rw [Matrix.smul_apply, smul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hπ (matrix_mul_mem_ideal_right (I ^ k) P.connBlock.val hΔ a b)
  · apply Submodule.add_mem (I ^ (k + 1))
    · rw [pow_succ]
      have hΔC := matrix_mul_mem_ideal_mul (I ^ k) I hΔ hC
      have hΔCU := matrix_mul_mem_ideal_left (I ^ k * I) hΔC Uσ
      exact matrix_mul_mem_ideal_right (I ^ k * I) P.connBlock.val hΔCU a b
    · rw [pow_succ']
      have hCΔ := matrix_mul_mem_ideal_mul I (I ^ k) hC hΔ
      have hVCΔ := matrix_mul_mem_ideal_right (I * I ^ k) Vσ hCΔ
      exact matrix_mul_mem_ideal_right (I * I ^ k) P.connBlock.val hVCΔ a b

/-- If the extension block `B` has entries in `I`, every positive Picard iterate
`(zinkStep P σ π)^[m] 0` (`m ≥ 1`) also has entries in `I`. -/
theorem zinkStep_iterate_mem_ideal (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (I : Ideal R) (hπ : π ∈ I) (hB : ∀ i j, P.extBlock i j ∈ I)
    (hC : ∀ i j, P.lowerBlock i j ∈ I) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin d) (j : Fin c) :
    ((P.zinkStep σ π)^[m] 0) i j ∈ I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, Function.iterate_succ_apply']
  let W : Matrix (Fin d) (Fin c) R := (P.zinkStep σ π)^[k] 0
  change (P.zinkStep σ π W) i j ∈ I
  dsimp [zinkStep]
  refine matrix_mul_mem_ideal_left I ?_ (P.etaleBlock⁻¹).val i j
  intro a b
  rw [Matrix.add_apply, Matrix.add_apply]
  apply Submodule.add_mem I
  · apply Submodule.add_mem I (hB a b)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ I hπ
  · have hCW := matrix_mul_mem_ideal_left I hC (W.map σ)
    rw [Matrix.mul_assoc]
    exact matrix_mul_mem_ideal_right I (P.connBlock.val * W.map σ) hCW a b

/-- Explicit Picard fixed-point formula for Zink's Riccati operator: across any `σ`-stable
nilpotent ideal `I` (`I ^ n = ⊥`) containing `π` and the entries of `C`, the `n`-th iterate
`(P.zinkStep σ π)^[n] 0` is a fixed point of `P.zinkStep σ π`. -/
theorem zinkStep_iterate_fixedPoint (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (I : Ideal R) (hσ : ∀ r ∈ I, σ r ∈ I) (hπ : π ∈ I) (hC : ∀ i j, P.lowerBlock i j ∈ I)
    {n : ℕ} (hIn : I ^ n = ⊥) :
    P.zinkStep σ π ((P.zinkStep σ π)^[n] 0) = (P.zinkStep σ π)^[n] 0 := by
  have hstep : ∀ m : ℕ, ∀ i j,
      ((P.zinkStep σ π)^[m + 1] 0 - (P.zinkStep σ π)^[m] 0) i j ∈ I ^ m := by
    intro m
    induction m with
    | zero => exact fun _ _ => by simp
    | succ m ih =>
      intro i j
      have heq :
          (P.zinkStep σ π)^[m + 1 + 1] 0 - (P.zinkStep σ π)^[m + 1] 0 =
            P.zinkStep σ π ((P.zinkStep σ π)^[m + 1] 0) -
              P.zinkStep σ π ((P.zinkStep σ π)^[m] 0) := by
        congr 1
        · exact Function.iterate_succ_apply' (P.zinkStep σ π) (m + 1) 0
        · exact Function.iterate_succ_apply' (P.zinkStep σ π) m 0
      rw [heq]
      exact P.zinkStep_sub_mem_pow_succ σ π I hσ hπ hC ih i j
  ext i j
  have hmem := hstep n i j
  rw [Function.iterate_succ_apply', hIn, Submodule.mem_bot, Matrix.sub_apply, sub_eq_zero] at hmem
  exact hmem

/-- **Zink's Henselian Unique Slope-Splitting Theorem**: across any `σ`-stable nilpotent ideal `I`
(`I ^ n = ⊥`) containing `π` and the entries of `C`, the Riccati fixed-point equation
`P.zinkStep σ π U = U` admits a unique solution in `Mat_{d × c}(R)`, given constructively by the
`n`-th iterate `(P.zinkStep σ π)^[n] 0`. -/
theorem existsUnique_zinkFixedPoint (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (I : Ideal R) (hσ : ∀ r ∈ I, σ r ∈ I) (hπ : π ∈ I) (hC : ∀ i j, P.lowerBlock i j ∈ I)
    {n : ℕ} (hIn : I ^ n = ⊥) :
    ∃! U : Matrix (Fin d) (Fin c) R, P.zinkStep σ π U = U := by
  have hfixed := P.zinkStep_iterate_fixedPoint σ π I hσ hπ hC hIn
  refine ⟨(P.zinkStep σ π)^[n] 0, hfixed, ?_⟩
  intro V hV
  have hdiff_pow : ∀ k : ℕ, ∀ i j, (V - (P.zinkStep σ π)^[n] 0) i j ∈ I ^ k := by
    intro k
    induction k with
    | zero => exact fun _ _ => by simp
    | succ k ih =>
      intro i j
      rw [← hV, ← hfixed]
      exact P.zinkStep_sub_mem_pow_succ σ π I hσ hπ hC ih i j
  ext i j
  have hbot := hdiff_pow n i j
  rw [hIn, Submodule.mem_bot, Matrix.sub_apply, sub_eq_zero] at hbot
  exact hbot

/-- When the extension block `B = 0` vanishes (split special fiber), the unique Zink fixed point is
`U = 0`. -/
theorem zinkFixedPoint_eq_zero_of_split (P : OrdinaryBlockDisplay d c R) (σ : R →+* R) (π : R)
    (I : Ideal R) (hσ : ∀ r ∈ I, σ r ∈ I) (hπ : π ∈ I) (hC : ∀ i j, P.lowerBlock i j ∈ I)
    {n : ℕ} (hIn : I ^ n = ⊥) (hB : P.extBlock = 0) {U : Matrix (Fin d) (Fin c) R}
    (hU : P.zinkStep σ π U = U) : U = 0 := by
  have hzero : P.zinkStep σ π 0 = 0 := by
    have hmap0 : (0 : Matrix (Fin d) (Fin c) R).map σ = 0 := by
      ext i j
      exact map_zero σ
    dsimp [zinkStep]
    rw [hB, hmap0]
    simp
  exact (P.existsUnique_zinkFixedPoint σ π I hσ hπ hC hIn).unique hU hzero

/-- When `C = 0`, solving `P.zinkStep σ π U = U` is equivalent to the exact block-display slope
graph intertwining identity. -/
theorem blockUpperTriangular_mul_slopeGraph (P : OrdinaryBlockDisplay d c R) (σ : R →+* R)
    (π : R) (hC : P.lowerBlock = 0) (U : Matrix (Fin d) (Fin c) R) :
    P.zinkStep σ π U = U ↔
      Matrix.fromBlocks (π • P.connBlock.val) P.extBlock 0 P.etaleBlock.val *
          Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) R) (U.map σ)
            0 (1 : Matrix (Fin c) (Fin c) R) =
        Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) R) U
            0 (1 : Matrix (Fin c) (Fin c) R) *
          Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) R) 0 0 P.etaleBlock.val := by
  have hstep_simp :
      P.zinkStep σ π U =
        (P.extBlock + π • (P.connBlock.val * U.map σ)) * (P.etaleBlock⁻¹).val := by
    dsimp [zinkStep]
    rw [hC, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [hstep_simp, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  constructor
  · intro hU
    have hUD : (π • P.connBlock.val) * U.map σ + P.extBlock = U * P.etaleBlock.val := by
      calc
        (π • P.connBlock.val) * U.map σ + P.extBlock
          = P.extBlock + π • (P.connBlock.val * U.map σ) := by
            rw [Matrix.smul_mul, add_comm]
        _ = ((P.extBlock + π • (P.connBlock.val * U.map σ)) * (P.etaleBlock⁻¹).val) *
              P.etaleBlock.val := by
            rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = U * P.etaleBlock.val := by
            rw [hU]
    rw [hUD]
  · intro hblk
    have hUD : (π • P.connBlock.val) * U.map σ + P.extBlock = U * P.etaleBlock.val := by
      ext i j
      exact congr_fun (congr_fun hblk (Sum.inl i)) (Sum.inr j)
    calc
      (P.extBlock + π • (P.connBlock.val * U.map σ)) * (P.etaleBlock⁻¹).val
        = ((π • P.connBlock.val) * U.map σ + P.extBlock) * (P.etaleBlock⁻¹).val := by
          rw [Matrix.smul_mul, add_comm]
      _ = (U * P.etaleBlock.val) * (P.etaleBlock⁻¹).val := by
          rw [hUD]
      _ = U := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end OrdinaryBlockDisplay

/-! ### Formal Multiplicative Group Law and Principal Deformation Units -/

/-- The one-dimensional multiplicative formal group operation `x +_Gm y = x + y + x * y`. -/
def formalGmAdd {R : Type*} [CommRing R] (x y : R) : R := x + y + x * y

/-- Right neutral element identity `x +_Gm 0 = x`. -/
@[scoped simp]
theorem formalGmAdd_zero_right {R : Type*} [CommRing R] (x : R) : formalGmAdd x 0 = x := by
  dsimp [formalGmAdd]
  ring

/-- Left neutral element identity `0 +_Gm y = y`. -/
@[scoped simp]
theorem formalGmAdd_zero_left {R : Type*} [CommRing R] (y : R) : formalGmAdd 0 y = y := by
  dsimp [formalGmAdd]
  ring

/-- Commutativity of the multiplicative formal group law. -/
theorem formalGmAdd_comm {R : Type*} [CommRing R] (x y : R) :
    formalGmAdd x y = formalGmAdd y x := by
  dsimp [formalGmAdd]
  ring

/-- Associativity of the multiplicative formal group law. -/
theorem formalGmAdd_assoc {R : Type*} [CommRing R] (x y z : R) :
    formalGmAdd (formalGmAdd x y) z = formalGmAdd x (formalGmAdd y z) := by
  dsimp [formalGmAdd]
  ring

/-- Multiplicative shifting identity `1 + (x +_Gm y) = (1 + x) * (1 + y)`. -/
theorem one_add_formalGmAdd {R : Type*} [CommRing R] (x y : R) :
    1 + formalGmAdd x y = (1 + x) * (1 + y) := by
  dsimp [formalGmAdd]
  ring

/-- The universal bivariate multiplicative formal group law
`X_0 + X_1 + X_0 * X_1 ∈ MvPowerSeries (Fin 2) R`. -/
noncomputable def formalGmSeries (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1

/-- Universal multiplicative formal group identity `1 + F_Gm(X_0, X_1) = (1 + X_0)(1 + X_1)` in
`MvPowerSeries (Fin 2) R`. -/
theorem one_add_formalGmSeries (R : Type*) [CommRing R] :
    1 + formalGmSeries R =
      (1 + MvPowerSeries.X (0 : Fin 2)) * (1 + MvPowerSeries.X (1 : Fin 2)) := by
  dsimp [formalGmSeries]
  ring

/-- Constant coefficient of `formalGmSeries R` vanishes. -/
@[scoped simp]
theorem constantCoeff_formalGmSeries (R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (formalGmSeries R) = 0 := by
  simp [formalGmSeries]

/-- In any commutative local ring `(R, m)`, every `1 + t` with `t ∈ m` is a unit. -/
theorem ltUnit_one_add_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 + t) := by
  by_contra hnot
  have hmem : 1 + t ∈ IsLocalRing.maximalIdeal R := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have hsub := Submodule.sub_mem (IsLocalRing.maximalIdeal R) hmem ht
    rwa [add_sub_cancel_right] at hsub
  have hnot1 : ¬ IsUnit (1 : R) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hone
  exact hnot1 isUnit_one

/-- The subgroup `U_1(R) = 1 + m ≤ Rˣ` of principal units congruent to `1` modulo the maximal
ideal of a commutative local ring `R`. -/
def principalUnitSubgroup (R : Type*) [CommRing R] [IsLocalRing R] : Subgroup Rˣ where
  carrier := {u : Rˣ | (u : R) - 1 ∈ IsLocalRing.maximalIdeal R}
  one_mem' := by
    change ((1 : Rˣ) : R) - 1 ∈ IsLocalRing.maximalIdeal R
    rw [Units.val_one, sub_self]
    exact Submodule.zero_mem _
  mul_mem' {u v} hu hv := by
    change ((u * v : Rˣ) : R) - 1 ∈ IsLocalRing.maximalIdeal R
    have hdecomp :
        ((u * v : Rˣ) : R) - 1 =
          ((u : R) - 1) * ((v : R) - 1) + (((u : R) - 1) + ((v : R) - 1)) := by
      push_cast
      ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ hu) (Submodule.add_mem _ hu hv)
  inv_mem' {u} hu := by
    change ((u⁻¹ : Rˣ) : R) - 1 ∈ IsLocalRing.maximalIdeal R
    have hdecomp : ((u⁻¹ : Rˣ) : R) - 1 = -(↑u⁻¹ : R) * ((u : R) - 1) := by
      calc
        ((u⁻¹ : Rˣ) : R) - 1 = (↑u⁻¹ : R) - (↑u⁻¹ : R) * (u : R) := by
          rw [Units.inv_mul]
        _ = -(↑u⁻¹ : R) * ((u : R) - 1) := by ring
    rw [hdecomp]
    exact Ideal.mul_mem_left _ _ hu

/-- Canonical constructor sending `t ∈ maximalIdeal R` to the principal unit `1 + t ∈ U_1(R)`. -/
noncomputable def principalUnitOfMaximal {R : Type*} [CommRing R] [IsLocalRing R]
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R) : principalUnitSubgroup R :=
  ⟨(ltUnit_one_add_of_mem_maximalIdeal ht).unit, by
    change ((ltUnit_one_add_of_mem_maximalIdeal ht).unit : R) - 1 ∈ IsLocalRing.maximalIdeal R
    rw [IsUnit.unit_spec, add_sub_cancel_left]
    exact ht⟩

/-- Underlying ring value of `principalUnitOfMaximal t ht` is `1 + t`. -/
@[scoped simp]
theorem coe_principalUnitOfMaximal {R : Type*} [CommRing R] [IsLocalRing R]
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R) :
    (((principalUnitOfMaximal t ht : principalUnitSubgroup R) : Rˣ) : R) = 1 + t :=
  IsUnit.unit_spec (ltUnit_one_add_of_mem_maximalIdeal ht)

/-- At `t = 0`, `principalUnitOfMaximal` produces the identity unit `1`. -/
@[scoped simp]
theorem principalUnitOfMaximal_zero (R : Type*) [CommRing R] [IsLocalRing R] :
    principalUnitOfMaximal (0 : R) (Submodule.zero_mem (IsLocalRing.maximalIdeal R)) = 1 := by
  ext
  simp [coe_principalUnitOfMaximal]

/-- If `s, t ∈ maximalIdeal R`, then `s +_Gm t ∈ maximalIdeal R`. -/
theorem formalGmAdd_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {s t : R} (hs : s ∈ IsLocalRing.maximalIdeal R) (ht : t ∈ IsLocalRing.maximalIdeal R) :
    formalGmAdd s t ∈ IsLocalRing.maximalIdeal R := by
  dsimp [formalGmAdd]
  exact Submodule.add_mem _ (Submodule.add_mem _ hs ht) (Ideal.mul_mem_right t _ hs)

/-- The formal multiplicative group law on `maximalIdeal R` corresponds to multiplication in
`principalUnitSubgroup R`. -/
theorem principalUnitOfMaximal_formalGmAdd {R : Type*} [CommRing R] [IsLocalRing R]
    {s t : R} (hs : s ∈ IsLocalRing.maximalIdeal R) (ht : t ∈ IsLocalRing.maximalIdeal R) :
    principalUnitOfMaximal (formalGmAdd s t) (formalGmAdd_mem_maximalIdeal hs ht) =
      principalUnitOfMaximal s hs * principalUnitOfMaximal t ht := by
  ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_principalUnitOfMaximal]
  exact one_add_formalGmAdd s t

/-- Canonical bijection between `IsLocalRing.maximalIdeal R` and `principalUnitSubgroup R` sending
`t ↦ 1 + t` and `u ↦ u - 1`. -/
noncomputable def principalUnitEquivMaximal (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing.maximalIdeal R ≃ principalUnitSubgroup R where
  toFun x := principalUnitOfMaximal x.1 x.2
  invFun u := ⟨((u : Rˣ) : R) - 1, u.2⟩
  left_inv x := by
    ext
    simp [coe_principalUnitOfMaximal]
  right_inv u := by
    ext
    simp [coe_principalUnitOfMaximal]

/-! ### Serre–Tate Bilinear Pairings, Baer Sum, Cartier Duality, and Universal Coordinates -/

/-- A `ℤ`-bi-multiplicative Serre–Tate pairing `(Fin d → ℤ) × (Fin c → ℤ) → G` valued in an
abelian group `G`. -/
structure SerreTatePairing (d c : ℕ) (G : Type*) [CommGroup G] where
  /-- Underlying pairing map `(Fin d → ℤ) → (Fin c → ℤ) → G`. -/
  toFun : (Fin d → ℤ) → (Fin c → ℤ) → G
  /-- Multiplicativity in the left lattice argument. -/
  map_add_left : ∀ (x₁ x₂ : Fin d → ℤ) (y : Fin c → ℤ),
    toFun (x₁ + x₂) y = toFun x₁ y * toFun x₂ y
  /-- Multiplicativity in the right lattice argument. -/
  map_add_right : ∀ (x : Fin d → ℤ) (y₁ y₂ : Fin c → ℤ),
    toFun x (y₁ + y₂) = toFun x y₁ * toFun x y₂

namespace SerreTatePairing

variable {d c : ℕ} {G : Type*} [CommGroup G]

/-- Extensionality for `SerreTatePairing`. -/
theorem ext {q₁ q₂ : SerreTatePairing d c G}
    (h : ∀ x y, q₁.toFun x y = q₂.toFun x y) : q₁ = q₂ := by
  cases q₁
  cases q₂
  congr
  funext x y
  exact h x y

/-- Left evaluation at `0` yields `1`. -/
@[scoped simp]
theorem map_zero_left (q : SerreTatePairing d c G) (y : Fin c → ℤ) :
    q.toFun 0 y = 1 := by
  have h := q.map_add_left 0 0 y
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one (q.toFun 0 y)).symm)

/-- Right evaluation at `0` yields `1`. -/
@[scoped simp]
theorem map_zero_right (q : SerreTatePairing d c G) (x : Fin d → ℤ) :
    q.toFun x 0 = 1 := by
  have h := q.map_add_right x 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one (q.toFun x 0)).symm)

/-- Left group homomorphism `x ↦ q(x, y)` on `Multiplicative (Fin d → ℤ)`. -/
def leftAddHom (q : SerreTatePairing d c G) (y : Fin c → ℤ) :
    Multiplicative (Fin d → ℤ) →* G where
  toFun x := q.toFun (Multiplicative.toAdd x) y
  map_one' := q.map_zero_left y
  map_mul' x₁ x₂ := q.map_add_left (Multiplicative.toAdd x₁) (Multiplicative.toAdd x₂) y

/-- Right group homomorphism `y ↦ q(x, y)` on `Multiplicative (Fin c → ℤ)`. -/
def rightAddHom (q : SerreTatePairing d c G) (x : Fin d → ℤ) :
    Multiplicative (Fin c → ℤ) →* G where
  toFun y := q.toFun x (Multiplicative.toAdd y)
  map_one' := q.map_zero_right x
  map_mul' y₁ y₂ := q.map_add_right x (Multiplicative.toAdd y₁) (Multiplicative.toAdd y₂)

/-- Left `ℤ`-linearity `q(n • x, y) = q(x, y) ^ n`. -/
theorem map_zsmul_left (q : SerreTatePairing d c G) (n : ℤ) (x : Fin d → ℤ) (y : Fin c → ℤ) :
    q.toFun (n • x) y = (q.toFun x y) ^ n := by
  simpa [leftAddHom] using map_zpow (q.leftAddHom y) (Multiplicative.ofAdd x) n

/-- Right `ℤ`-linearity `q(x, n • y) = q(x, y) ^ n`. -/
theorem map_zsmul_right (q : SerreTatePairing d c G) (x : Fin d → ℤ) (n : ℤ) (y : Fin c → ℤ) :
    q.toFun x (n • y) = (q.toFun x y) ^ n := by
  simpa [rightAddHom] using map_zpow (q.rightAddHom x) (Multiplicative.ofAdd y) n

/-- Finite sum expansion in the left argument of `SerreTatePairing`. -/
theorem map_sum_left {ι : Type*} (q : SerreTatePairing d c G) (s : Finset ι)
    (f : ι → (Fin d → ℤ)) (y : Fin c → ℤ) :
    q.toFun (∑ i ∈ s, f i) y = ∏ i ∈ s, q.toFun (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [q.map_zero_left]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, q.map_add_left, ih, Finset.prod_insert hat]

/-- Finite sum expansion in the right argument of `SerreTatePairing`. -/
theorem map_sum_right {ι : Type*} (q : SerreTatePairing d c G) (x : Fin d → ℤ) (s : Finset ι)
    (g : ι → (Fin c → ℤ)) :
    q.toFun x (∑ j ∈ s, g j) = ∏ j ∈ s, q.toFun x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [q.map_zero_right]
  | @insert b t hbt ih =>
    rw [Finset.sum_insert hbt, q.map_add_right, ih, Finset.prod_insert hbt]

/-- Construct a `SerreTatePairing` from a `d × c` coordinate table `Q : Fin d → Fin c → G` via
`q_Q(x, y) = ∏ i, ∏ j, (Q i j) ^ (x i * y j)`. -/
def ofMatrix (Q : Fin d → Fin c → G) : SerreTatePairing d c G where
  toFun x y := ∏ i : Fin d, ∏ j : Fin c, (Q i j) ^ (x i * y j)
  map_add_left x₁ x₂ y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.add_apply, add_mul, zpow_add]
  map_add_right x y₁ y₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.add_apply, mul_add, zpow_add]

/-- Explicit evaluation formula for `SerreTatePairing.ofMatrix Q` at `(x, y)`. -/
theorem ofMatrix_apply (Q : Fin d → Fin c → G) (x : Fin d → ℤ) (y : Fin c → ℤ) :
    (ofMatrix Q).toFun x y = ∏ i : Fin d, ∏ j : Fin c, (Q i j) ^ (x i * y j) := rfl

/-- Extract the `d × c` basis table `Q_{i,j} = q(e_i, f_j)` of a `SerreTatePairing`. -/
def toMatrix (q : SerreTatePairing d c G) : Fin d → Fin c → G := fun i j =>
  q.toFun (Pi.single i 1) (Pi.single j 1)

/-- Evaluating `ofMatrix Q` on the standard basis pair `(e_i, f_j)` recovers `Q i j`. -/
@[scoped simp]
theorem ofMatrix_single_single (Q : Fin d → Fin c → G) (i : Fin d) (j : Fin c) :
    (ofMatrix Q).toFun (Pi.single i 1) (Pi.single j 1) = Q i j := by
  dsimp [ofMatrix]
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp
    · exact fun b _ hb => by simp [Pi.single_eq_of_ne hb]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  · exact fun a _ ha => Finset.prod_eq_one fun b _ => by simp [Pi.single_eq_of_ne ha]
  · exact fun hi => absurd (Finset.mem_univ i) hi

end SerreTatePairing

/-- Pointwise commutative group structure on `SerreTatePairing d c G`. -/
scoped instance instCommGroupSerreTatePairing {d c : ℕ} {G : Type*} [CommGroup G] :
    CommGroup (SerreTatePairing d c G) where
  one := ⟨fun _ _ => 1, fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  mul q₁ q₂ := ⟨fun x y => q₁.toFun x y * q₂.toFun x y,
    fun x₁ x₂ y => by rw [q₁.map_add_left, q₂.map_add_left, mul_mul_mul_comm],
    fun x y₁ y₂ => by rw [q₁.map_add_right, q₂.map_add_right, mul_mul_mul_comm]⟩
  inv q := ⟨fun x y => (q.toFun x y)⁻¹,
    fun x₁ x₂ y => by rw [q.map_add_left, mul_inv],
    fun x y₁ y₂ => by rw [q.map_add_right, mul_inv]⟩
  mul_assoc _ _ _ := SerreTatePairing.ext fun _ _ => mul_assoc _ _ _
  one_mul _ := SerreTatePairing.ext fun _ _ => one_mul _
  mul_one _ := SerreTatePairing.ext fun _ _ => mul_one _
  inv_mul_cancel _ := SerreTatePairing.ext fun _ _ => inv_mul_cancel _
  mul_comm _ _ := SerreTatePairing.ext fun _ _ => mul_comm _ _

/-- Canonical multiplicative group isomorphism between `SerreTatePairing d c G` and the entrywise
product group `Fin d → Fin c → G`. -/
def serreTatePairingMulEquivMatrix (d c : ℕ) (G : Type*) [CommGroup G] :
    SerreTatePairing d c G ≃* (Fin d → Fin c → G) where
  toFun := SerreTatePairing.toMatrix
  invFun := SerreTatePairing.ofMatrix
  left_inv q := by
    apply SerreTatePairing.ext
    intro x y
    symm
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℤ) := by
      ext k
      simp [Pi.single_apply]
    have hy : y = ∑ j : Fin c, y j • Pi.single j (1 : ℤ) := by
      ext l
      simp [Pi.single_apply]
    conv_lhs => rw [hx, hy]
    rw [q.map_sum_left]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [q.map_zsmul_left, q.map_sum_right, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [q.map_zsmul_right, ← zpow_mul, mul_comm (y j) (x i)]
    rfl
  right_inv Q := funext fun i => funext fun j => SerreTatePairing.ofMatrix_single_single Q i j
  map_mul' _ _ := rfl

/-- An ordinary formal deformation of connected dimension `d` and étale rank `c` over a
commutative local ring `(R, m)`, parameterized by a `d × c` matrix `param` with entries in
`IsLocalRing.maximalIdeal R`. -/
structure OrdinaryDeformation (d c : ℕ) (R : Type*) [CommRing R] [IsLocalRing R] where
  /-- Formal parameter matrix `T ∈ Mat_{d × c}(R)` with entries in the maximal ideal. -/
  param : Matrix (Fin d) (Fin c) R
  /-- Every coordinate entry `T i j` belongs to `IsLocalRing.maximalIdeal R`. -/
  param_mem_maximal : ∀ (i : Fin d) (j : Fin c), param i j ∈ IsLocalRing.maximalIdeal R

namespace OrdinaryDeformation

/-- The canonical lift deformation `T_can = 0` (`q_{i,j} = 1`). -/
def canonical (d c : ℕ) (R : Type*) [CommRing R] [IsLocalRing R] : OrdinaryDeformation d c R :=
  ⟨0, fun _ _ => Submodule.zero_mem (IsLocalRing.maximalIdeal R)⟩

variable {d c : ℕ} {R : Type*} [CommRing R] [IsLocalRing R]

/-- Extensionality for `OrdinaryDeformation`. -/
theorem ext {D₁ D₂ : OrdinaryDeformation d c R}
    (h : ∀ i j, D₁.param i j = D₂.param i j) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  ext i j
  exact h i j

/-- The `(i, j)` Serre–Tate principal-unit coordinate `q_{i,j}(D) = 1 + T_{i,j} ∈ U_1(R)`. -/
noncomputable def qCoord (D : OrdinaryDeformation d c R) (i : Fin d) (j : Fin c) :
    principalUnitSubgroup R :=
  principalUnitOfMaximal (D.param i j) (D.param_mem_maximal i j)

/-- The `d × c` matrix of `Rˣ`-valued Serre–Tate `q`-coordinates of `D`. -/
noncomputable def qUnitMatrix (D : OrdinaryDeformation d c R) : Matrix (Fin d) (Fin c) Rˣ :=
  fun i j => (D.qCoord i j : Rˣ)

/-- The Serre–Tate bilinear pairing `(Fin d → ℤ) × (Fin c → ℤ) → principalUnitSubgroup R`
attached to an ordinary deformation `D`. -/
noncomputable def pairing (D : OrdinaryDeformation d c R) :
    SerreTatePairing d c (principalUnitSubgroup R) :=
  SerreTatePairing.ofMatrix (fun i j => D.qCoord i j)

/-- Baer sum of two ordinary formal deformations via entrywise `formalGmAdd`. -/
def baerSum (D₁ D₂ : OrdinaryDeformation d c R) : OrdinaryDeformation d c R where
  param := fun i j => formalGmAdd (D₁.param i j) (D₂.param i j)
  param_mem_maximal i j :=
    formalGmAdd_mem_maximalIdeal (D₁.param_mem_maximal i j) (D₂.param_mem_maximal i j)

/-- Baer inverse of an ordinary formal deformation, corresponding to `(1 + T_{i,j})⁻¹ - 1`. -/
noncomputable def baerInv (D : OrdinaryDeformation d c R) : OrdinaryDeformation d c R where
  param := fun i j => ((((D.qCoord i j)⁻¹ : principalUnitSubgroup R) : Rˣ) : R) - 1
  param_mem_maximal i j := ((D.qCoord i j)⁻¹).2

/-- Cartier dual ordinary formal deformation of type `(c, d)` given by transposing `T`. -/
def cartierDual (D : OrdinaryDeformation d c R) : OrdinaryDeformation c d R where
  param := D.param.transpose
  param_mem_maximal j i := D.param_mem_maximal i j

/-- Serre–Tate `q`-coordinates of the canonical lift equal `1`. -/
@[scoped simp]
theorem qCoord_canonical (i : Fin d) (j : Fin c) :
    (canonical d c R).qCoord i j = 1 :=
  principalUnitOfMaximal_zero R

/-- Baer sum multiplies Serre–Tate `q`-coordinates entrywise:
`q_{i,j}(D₁ ⋆ D₂) = q_{i,j}(D₁) * q_{i,j}(D₂)`. -/
@[scoped simp]
theorem qCoord_baerSum (D₁ D₂ : OrdinaryDeformation d c R) (i : Fin d) (j : Fin c) :
    (D₁.baerSum D₂).qCoord i j = D₁.qCoord i j * D₂.qCoord i j :=
  principalUnitOfMaximal_formalGmAdd (D₁.param_mem_maximal i j) (D₂.param_mem_maximal i j)

/-- Serre–Tate `q`-coordinates determine an ordinary deformation uniquely. -/
theorem eq_of_qCoord_eq {D₁ D₂ : OrdinaryDeformation d c R}
    (h : ∀ i j, D₁.qCoord i j = D₂.qCoord i j) : D₁ = D₂ := by
  apply ext
  intro i j
  have hval :
      (((D₁.qCoord i j : principalUnitSubgroup R) : Rˣ) : R) =
        (((D₂.qCoord i j : principalUnitSubgroup R) : Rˣ) : R) := by
    rw [h i j]
  dsimp [qCoord] at hval
  rw [coe_principalUnitOfMaximal, coe_principalUnitOfMaximal] at hval
  exact add_left_cancel hval

/-- Left Baer inverse law `baerSum (baerInv D) D = canonical d c R`. -/
theorem baerSum_baerInv_left (D : OrdinaryDeformation d c R) :
    D.baerInv.baerSum D = canonical d c R := by
  apply eq_of_qCoord_eq
  intro i j
  rw [qCoord_baerSum, qCoord_canonical]
  have hinv : D.baerInv.qCoord i j = (D.qCoord i j)⁻¹ := by
    ext
    dsimp [baerInv, qCoord]
    rw [coe_principalUnitOfMaximal]
    ring
  rw [hinv, inv_mul_cancel]

/-- Double Cartier duality is the identity. -/
@[scoped simp]
theorem cartierDual_cartierDual (D : OrdinaryDeformation d c R) :
    D.cartierDual.cartierDual = D :=
  ext fun _ _ => rfl

/-- Cartier duality transpose symmetry on Serre–Tate pairings:
`q_{D^D}(y, x) = q_D(x, y)` for all `x ∈ ℤ^d` and `y ∈ ℤ^c`. -/
theorem pairing_cartierDual (D : OrdinaryDeformation d c R)
    (x : Fin d → ℤ) (y : Fin c → ℤ) :
    D.cartierDual.pairing.toFun y x = D.pairing.toFun x y := by
  dsimp [pairing, SerreTatePairing.ofMatrix, cartierDual, qCoord]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm (y j) (x i)]

/-- Principal-polarization symmetry criterion (`d = c = g`): `D^D = D` holds if and only if the
Serre–Tate pairing `q_D` is symmetric (`q_D(x, y) = q_D(y, x)` for all `x, y`). -/
theorem isSymmetric_iff_pairing_symm {g : ℕ} (D : OrdinaryDeformation g g R) :
    D.cartierDual = D ↔ ∀ x y : Fin g → ℤ, D.pairing.toFun x y = D.pairing.toFun y x := by
  constructor
  · intro hsym x y
    calc
      D.pairing.toFun x y = D.cartierDual.pairing.toFun y x := (D.pairing_cartierDual x y).symm
      _ = D.pairing.toFun y x := by rw [hsym]
  · intro hsym
    apply eq_of_qCoord_eq
    intro i j
    have hpair := hsym (Pi.single j 1) (Pi.single i 1)
    have hl : D.pairing.toFun (Pi.single j 1) (Pi.single i 1) = D.qCoord j i :=
      SerreTatePairing.ofMatrix_single_single (fun a b => D.qCoord a b) j i
    have hr : D.pairing.toFun (Pi.single i 1) (Pi.single j 1) = D.qCoord i j :=
      SerreTatePairing.ofMatrix_single_single (fun a b => D.qCoord a b) i j
    rw [hl, hr] at hpair
    exact hpair

end OrdinaryDeformation

/-- Commutative group structure on `OrdinaryDeformation d c R` under the Baer sum, with neutral
element `OrdinaryDeformation.canonical d c R`. -/
noncomputable scoped instance instCommGroupOrdinaryDeformation {d c : ℕ} {R : Type*}
    [CommRing R] [IsLocalRing R] : CommGroup (OrdinaryDeformation d c R) where
  one := OrdinaryDeformation.canonical d c R
  mul := OrdinaryDeformation.baerSum
  inv := OrdinaryDeformation.baerInv
  mul_assoc _ _ _ := OrdinaryDeformation.ext fun _ _ => formalGmAdd_assoc _ _ _
  one_mul _ := OrdinaryDeformation.ext fun _ _ => formalGmAdd_zero_left _
  mul_one _ := OrdinaryDeformation.ext fun _ _ => formalGmAdd_zero_right _
  inv_mul_cancel := OrdinaryDeformation.baerSum_baerInv_left
  mul_comm _ _ := OrdinaryDeformation.ext fun _ _ => formalGmAdd_comm _ _

/-- Canonical multiplicative group isomorphism between `OrdinaryDeformation d c R` (under Baer
sum) and `SerreTatePairing d c (principalUnitSubgroup R)`. -/
noncomputable def ordinaryDeformationMulEquivPairing (d c : ℕ) (R : Type*) [CommRing R]
    [IsLocalRing R] :
    OrdinaryDeformation d c R ≃* SerreTatePairing d c (principalUnitSubgroup R) where
  toFun := OrdinaryDeformation.pairing
  invFun q :=
    { param := fun i j => ((principalUnitEquivMaximal R).symm (q.toMatrix i j)).1
      param_mem_maximal := fun i j => ((principalUnitEquivMaximal R).symm (q.toMatrix i j)).2 }
  left_inv D := by
    apply OrdinaryDeformation.ext
    intro i j
    have hmat : D.pairing.toMatrix i j = D.qCoord i j :=
      SerreTatePairing.ofMatrix_single_single (fun a b => D.qCoord a b) i j
    change ((principalUnitEquivMaximal R).symm (D.pairing.toMatrix i j)).1 = D.param i j
    rw [hmat]
    change ((principalUnitEquivMaximal R).symm
        (principalUnitEquivMaximal R ⟨D.param i j, D.param_mem_maximal i j⟩)).1 = D.param i j
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    apply (serreTatePairingMulEquivMatrix d c (principalUnitSubgroup R)).injective
    funext i j
    change (SerreTatePairing.ofMatrix _).toFun (Pi.single i 1) (Pi.single j 1) = q.toMatrix i j
    rw [SerreTatePairing.ofMatrix_single_single]
    exact (principalUnitEquivMaximal R).apply_symm_apply (q.toMatrix i j)
  map_mul' D₁ D₂ := by
    apply SerreTatePairing.ext
    intro x y
    change (∏ i : Fin d, ∏ j : Fin c,
        ((D₁.baerSum D₂).qCoord i j) ^ (x i * y j)) =
      (∏ i : Fin d, ∏ j : Fin c, (D₁.qCoord i j) ^ (x i * y j)) *
        (∏ i : Fin d, ∏ j : Fin c, (D₂.qCoord i j) ^ (x i * y j))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [OrdinaryDeformation.qCoord_baerSum, mul_zpow]

/-- Each formal series `1 + X_{(i,j)}` is a unit in `MvPowerSeries (Fin d × Fin c) R₀`. -/
theorem isUnit_one_add_X_series {d c : ℕ} (R₀ : Type*) [CommRing R₀]
    (i : Fin d) (j : Fin c) :
    IsUnit ((1 : MvPowerSeries (Fin d × Fin c) R₀) + MvPowerSeries.X (i, j)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, MvPowerSeries.constantCoeff_X,
    add_zero]
  exact isUnit_one

/-- The universal `(i, j)` Serre–Tate `q`-coordinate unit
`1 + X_{(i,j)} ∈ (MvPowerSeries (Fin d × Fin c) R₀)ˣ`. -/
noncomputable def universalQCoordUnit {d c : ℕ} (R₀ : Type*) [CommRing R₀]
    (i : Fin d) (j : Fin c) : (MvPowerSeries (Fin d × Fin c) R₀)ˣ :=
  (isUnit_one_add_X_series R₀ i j).unit

/-- Underlying formal power series of `universalQCoordUnit R₀ i j` is `1 + X_{(i,j)}`. -/
@[scoped simp]
theorem coe_universalQCoordUnit {d c : ℕ} (R₀ : Type*) [CommRing R₀] (i : Fin d) (j : Fin c) :
    ((universalQCoordUnit R₀ i j : (MvPowerSeries (Fin d × Fin c) R₀)ˣ) :
      MvPowerSeries (Fin d × Fin c) R₀) = 1 + MvPowerSeries.X (i, j) :=
  (isUnit_one_add_X_series R₀ i j).unit_spec

/-- The universal Lubin–Tate–Dieudonné formal deformation over
`MvPowerSeries (Fin d × Fin c) R₀` when `R₀` is a local ring. -/
noncomputable def universalDeformation (d c : ℕ) (R₀ : Type*) [CommRing R₀] [IsLocalRing R₀] :
    OrdinaryDeformation d c (MvPowerSeries (Fin d × Fin c) R₀) where
  param := fun i j => MvPowerSeries.X (i, j)
  param_mem_maximal i j := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero

private lemma aeval_monomial_eq_zero_of_le_degree {σ R₀ S : Type*}
    [CommRing R₀] [CommRing S] [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hIn : I ^ n = ⊥)
    (a : σ → S) (ha : ∀ s, a s ∈ I) (m : σ →₀ ℕ) (hm : n ≤ m.degree) (r : R₀) :
    MvPolynomial.aeval a (MvPolynomial.monomial m r) = 0 := by
  rw [MvPolynomial.aeval_monomial]
  have hprod : (m.prod fun s k => a s ^ k) ∈ I ^ m.degree := by
    classical
    refine Finsupp.induction m ?_ ?_
    · rw [Finsupp.prod_zero_index, map_zero, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · intro s k m' _ _ ih
      have hsingle : ((Finsupp.single s k).prod fun x e => a x ^ e) = a s ^ k :=
        Finsupp.prod_single_index (pow_zero (a s))
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [hsingle, map_add, Finsupp.degree_single, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha s) k) ih
  have hbot : (m.prod fun s k => a s ^ k) ∈ (⊥ : Ideal S) := by
    rw [← hIn]
    exact Ideal.pow_le_pow_right hm hprod
  rw [Submodule.mem_bot] at hbot
  rw [hbot, mul_zero]

private lemma aeval_eq_of_coeff_lt_degree {σ R₀ S : Type*}
    [CommRing R₀] [CommRing S] [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hIn : I ^ n = ⊥)
    (a : σ → S) (ha : ∀ s, a s ∈ I) (p q : MvPolynomial σ R₀)
    (hc : ∀ m : σ →₀ ℕ, m.degree < n → p.coeff m = q.coeff m) :
    MvPolynomial.aeval a p = MvPolynomial.aeval a q := by
  suffices h0 : ∀ g : MvPolynomial σ R₀,
      (∀ m : σ →₀ ℕ, m.degree < n → g.coeff m = 0) → MvPolynomial.aeval a g = 0 by
    have hsub : MvPolynomial.aeval a (p - q) = 0 :=
      h0 (p - q) fun m hm => by rw [MvPolynomial.coeff_sub, hc m hm, sub_self]
    rwa [map_sub, sub_eq_zero] at hsub
  intro g hg
  classical
  rw [g.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hlt : m.degree < n
  · rw [hg m hlt, MvPolynomial.monomial_zero, map_zero]
  · exact aeval_monomial_eq_zero_of_le_degree I hIn a ha m (not_lt.mp hlt) (g.coeff m)

/-- Canonical `R₀`-algebra evaluation morphism `MvPowerSeries (Fin d × Fin c) R₀ →ₐ[R₀] S`
associated to a matrix `T ∈ Mat_{d × c}(S)` with entries in a nilpotent ideal `I` (`I ^ n = ⊥`,
`1 ≤ n`). -/
noncomputable def aevalNilpotentIdeal {d c : ℕ} (R₀ : Type*) {S : Type*} [CommRing R₀]
    [CommRing S] [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hn : 1 ≤ n) (hIn : I ^ n = ⊥)
    (T : Matrix (Fin d) (Fin c) S) (hT : ∀ i j, T i j ∈ I) :
    MvPowerSeries (Fin d × Fin c) R₀ →ₐ[R₀] S where
  toFun f := MvPolynomial.aeval (fun p : Fin d × Fin c => T p.1 p.2) (f.truncTotal n)
  map_one' := by rw [MvPowerSeries.truncTotal_one (Nat.ne_of_gt hn), map_one]
  map_mul' f g := by
    rw [← map_mul]
    apply aeval_eq_of_coeff_lt_degree I hIn (fun p : Fin d × Fin c => T p.1 p.2)
      (fun p => hT p.1 p.2)
    intro m hm
    rw [MvPowerSeries.coeff_truncTotal _ hm]
    exact (MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul f g hm).symm
  map_zero' := by simp only [map_zero]
  map_add' _ _ := by simp only [map_add]
  commutes' r := by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.truncTotal, MvPowerSeries.truncFinset_C]
    · exact MvPolynomial.aeval_C _ r
    · simp [Nat.pos_of_ne_zero (Nat.ne_of_gt hn)]

/-- Evaluating `aevalNilpotentIdeal` at `X_{(i,j)}` yields `T i j`. -/
@[scoped simp]
theorem aevalNilpotentIdeal_X {d c : ℕ} (R₀ : Type*) {S : Type*} [CommRing R₀] [CommRing S]
    [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hn : 1 ≤ n) (hIn : I ^ n = ⊥)
    (T : Matrix (Fin d) (Fin c) S) (hT : ∀ i j, T i j ∈ I) (i : Fin d) (j : Fin c) :
    aevalNilpotentIdeal R₀ I hn hIn T hT (MvPowerSeries.X (i, j)) = T i j := by
  change MvPolynomial.aeval (fun p : Fin d × Fin c => T p.1 p.2)
      ((MvPowerSeries.X (i, j)).truncTotal n) = T i j
  rw [aeval_eq_of_coeff_lt_degree I hIn (fun p : Fin d × Fin c => T p.1 p.2)
    (fun p => hT p.1 p.2) ((MvPowerSeries.X (i, j)).truncTotal n) (MvPolynomial.X (i, j))]
  · exact MvPolynomial.aeval_X _ (i, j)
  · intro m hm
    rw [MvPowerSeries.coeff_truncTotal _ hm, ← MvPolynomial.coe_X, MvPolynomial.coeff_coe]

/-- The classifying morphism `aevalNilpotentIdeal` maps the universal Serre–Tate coordinate
`1 + X_{(i,j)}` to `1 + T i j`. -/
theorem aevalNilpotentIdeal_universalQCoord {d c : ℕ} (R₀ : Type*) {S : Type*} [CommRing R₀]
    [CommRing S] [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hn : 1 ≤ n) (hIn : I ^ n = ⊥)
    (T : Matrix (Fin d) (Fin c) S) (hT : ∀ i j, T i j ∈ I) (i : Fin d) (j : Fin c) :
    aevalNilpotentIdeal R₀ I hn hIn T hT ((universalQCoordUnit R₀ i j : _) : _) = 1 + T i j := by
  rw [coe_universalQCoordUnit, map_add, map_one, aevalNilpotentIdeal_X]

/-- An `R₀`-algebra morphism `ε : MvPowerSeries σ R₀ →ₐ[R₀] S` is adically continuous of order `n`
if it agrees with its restriction to total-degree-`n` polynomial truncations. -/
def IsAdicallyContinuous {σ R₀ S : Type*} [Finite σ] [CommRing R₀] [CommRing S] [Algebra R₀ S]
    (n : ℕ) (ε : MvPowerSeries σ R₀ →ₐ[R₀] S) : Prop :=
  ∀ f : MvPowerSeries σ R₀, ε f = ε (f.truncTotal n : MvPowerSeries σ R₀)

/-- **Universal Pro-Representability of Lubin–Tate–Dieudonné Formal Coordinates**: over any
commutative `R₀`-algebra `S` with nilpotent ideal `I` (`I ^ n = ⊥`, `1 ≤ n`), order-`n` adically
continuous `R₀`-algebra homomorphisms `ε : MvPowerSeries (Fin d × Fin c) R₀ →ₐ[R₀] S` sending
`X_{(i,j)}` into `I` stand in canonical bijection with matrices `T ∈ Mat_{d × c}(S)` having
entries in `I`. -/
noncomputable def universalDeformationClassifyingEquiv (d c : ℕ) (R₀ : Type*) {S : Type*}
    [CommRing R₀] [CommRing S] [Algebra R₀ S] (I : Ideal S) {n : ℕ} (hn : 1 ≤ n)
    (hIn : I ^ n = ⊥) :
    {ε : MvPowerSeries (Fin d × Fin c) R₀ →ₐ[R₀] S //
        IsAdicallyContinuous n ε ∧ ∀ i j, ε (MvPowerSeries.X (i, j)) ∈ I} ≃
      {T : Matrix (Fin d) (Fin c) S // ∀ i j, T i j ∈ I} where
  toFun ε := ⟨fun i j => ε.1 (MvPowerSeries.X (i, j)), ε.2.2⟩
  invFun T :=
    ⟨aevalNilpotentIdeal R₀ I hn hIn T.1 T.2,
      ⟨fun f => by
        have hidem :
            ((f.truncTotal n : MvPolynomial (Fin d × Fin c) R₀) :
              MvPowerSeries (Fin d × Fin c) R₀).truncTotal n = f.truncTotal n :=
          (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.ne_of_gt hn)).mpr
            (MvPowerSeries.totalDegree_truncTotal_lt f (Nat.ne_of_gt hn))
        exact congrArg (MvPolynomial.aeval fun p : Fin d × Fin c => T.1 p.1 p.2) hidem.symm,
       fun i j => by
        rw [aevalNilpotentIdeal_X]
        exact T.2 i j⟩⟩
  left_inv ε := by
    apply Subtype.ext
    apply AlgHom.ext
    intro f
    rw [ε.2.1 f]
    let polyHom : MvPolynomial (Fin d × Fin c) R₀ →ₐ[R₀] S :=
      ε.1.comp (MvPolynomial.coeToMvPowerSeries.algHom R₀)
    have hpoly :
        polyHom = MvPolynomial.aeval (fun p : Fin d × Fin c => ε.1 (MvPowerSeries.X p)) := by
      apply MvPolynomial.algHom_ext
      intro p
      simp [polyHom, MvPolynomial.coe_X]
    exact congrFun (congrArg DFunLike.coe hpoly.symm) (f.truncTotal n)
  right_inv T := by
    apply Subtype.ext
    funext i j
    exact aevalNilpotentIdeal_X R₀ I hn hIn T.1 T.2 i j

/-! ### Concrete Ground Displays and Sharpness Counterexamples -/

/-- Ground Producer 1: Rank-`(1, 1)` Lubin–Tate elliptic ordinary block display `(1, (p), 0, 1)`
over the local Artinian ring `ZMod (p ^ n)`. -/
def lubinTateEllipticDisplayZMod (p n : ℕ) : OrdinaryBlockDisplay 1 1 (ZMod (p ^ n)) where
  connBlock := 1
  extBlock := fun _ _ => (p : ZMod (p ^ n))
  lowerBlock := 0
  etaleBlock := 1

/-- Ground Producer 1b: Non-trivial rank-`(1, 1)` Lubin–Tate formal deformation `T = (p)` over the
local ring `ZMod (p ^ n)` (`p` prime, `n ≥ 1`). -/
def lubinTateEllipticDeformationZMod (p n : ℕ) [hp : Fact p.Prime] [hn : NeZero n] :
    OrdinaryDeformation 1 1 (ZMod (p ^ n)) where
  param := fun _ _ => (p : ZMod (p ^ n))
  param_mem_maximal _ _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ZMod.prime_natCast_not_isUnit_pow hp.out (Nat.pos_of_ne_zero hn.out)

/-- For `n ≥ 2`, the Lubin–Tate elliptic deformation over `ZMod (p ^ n)` is strictly non-canonical:
its Serre–Tate `q`-coordinate `1 + p` is not equal to `1`. -/
theorem lubinTateEllipticDeformationZMod_nontrivial (p n : ℕ) [hp : Fact p.Prime] [NeZero n]
    (hn2 : 2 ≤ n) :
    (lubinTateEllipticDeformationZMod p n).qCoord 0 0 ≠ 1 := by
  intro h1
  have hval :
      ((((lubinTateEllipticDeformationZMod p n).qCoord 0 0 :
        principalUnitSubgroup (ZMod (p ^ n))) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 := by
    rw [h1]
    rfl
  dsimp [lubinTateEllipticDeformationZMod, OrdinaryDeformation.qCoord] at hval
  rw [coe_principalUnitOfMaximal] at hval
  have hp0 : (p : ZMod (p ^ n)) = 0 := by
    have hadd : (1 : ZMod (p ^ n)) + (p : ZMod (p ^ n)) = 1 + 0 := by
      simpa using hval
    exact add_left_cancel hadd
  have hdvd : p ^ n ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ n)).mp hp0
  have hle : p ^ n ≤ p := Nat.le_of_dvd hp.out.pos hdvd
  have hlt : p < p ^ n := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ n := Nat.pow_lt_pow_right hp.out.one_lt hn2
  exact Nat.not_lt.mpr hle hlt

/-- Ground Producer 2: Higher-rank `(d, c)` universal ordinary block display over
`MvPowerSeries (Fin d × Fin c) R₀`. -/
noncomputable def universalOrdinaryBlockDisplay (d c : ℕ) (R₀ : Type*) [CommRing R₀] :
    OrdinaryBlockDisplay d c (MvPowerSeries (Fin d × Fin c) R₀) where
  connBlock := 1
  extBlock := fun i j => MvPowerSeries.X (i, j)
  lowerBlock := 0
  etaleBlock := 1

/-- Sharpness Counterexample 1a (Supersingular Non-Existence): if the étale block `D` is replaced
by the non-invertible supersingular block `0` over `ZMod p` (`p` prime), the slope-splitting
equation `U * D = B` has no solution when `B = 1`. -/
theorem supersingularSlopeEquation_inconsistent (p : ℕ) [Fact p.Prime] :
    ¬ ∃ U : Matrix (Fin 1) (Fin 1) (ZMod p),
        U * (0 : Matrix (Fin 1) (Fin 1) (ZMod p)) = (1 : Matrix (Fin 1) (Fin 1) (ZMod p)) := by
  rintro ⟨U, hU⟩
  rw [Matrix.mul_zero] at hU
  exact zero_ne_one (congr_fun (congr_fun hU 0) 0)

/-- Sharpness Counterexample 1b (Supersingular Non-Uniqueness): if `D = 0` over `ZMod p` (`p`
prime), the homogeneous slope-splitting equation `U * D = 0` admits at least two distinct solutions
`U = 0` and `U = 1`. -/
theorem supersingularSlopeEquation_nonunique (p : ℕ) [Fact p.Prime] :
    ∃ U₁ U₂ : Matrix (Fin 1) (Fin 1) (ZMod p),
      U₁ ≠ U₂ ∧
        U₁ * (0 : Matrix (Fin 1) (Fin 1) (ZMod p)) = 0 ∧
        U₂ * (0 : Matrix (Fin 1) (Fin 1) (ZMod p)) = 0 := by
  refine ⟨0, 1, ?_, Matrix.mul_zero 0, Matrix.mul_zero 1⟩
  intro h01
  exact zero_ne_one (congr_fun (congr_fun h01 0) 0)

/-- Sharpness Counterexample 2 (Non-Polarized Cartier Asymmetry): over `ZMod (p ^ 2)` (`p` prime),
there exists a valid ordinary abelian surface deformation `D ∈ Def_{2,2}(ZMod (p ^ 2))` whose
Cartier dual `D^D ≠ D` is distinct from `D` and whose Serre–Tate pairing is asymmetric. -/
theorem exists_asymmetric_surface_deformation (p : ℕ) [hp : Fact p.Prime] :
    ∃ D : OrdinaryDeformation 2 2 (ZMod (p ^ 2)),
      D.cartierDual ≠ D ∧
        D.pairing.toFun (Pi.single 0 1) (Pi.single 1 1) ≠
          D.pairing.toFun (Pi.single 1 1) (Pi.single 0 1) := by
  have hp_mem : (p : ZMod (p ^ 2)) ∈ IsLocalRing.maximalIdeal (ZMod (p ^ 2)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ZMod.prime_natCast_not_isUnit_pow hp.out (by decide : 0 < 2)
  let D : OrdinaryDeformation 2 2 (ZMod (p ^ 2)) :=
    { param := fun i j => if i = 0 ∧ j = 1 then (p : ZMod (p ^ 2)) else 0
      param_mem_maximal := fun i j => by
        split_ifs
        · exact hp_mem
        · exact Submodule.zero_mem _ }
  have hp_ne : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro hp0
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hdvd
    have hlt : p < p ^ 2 := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by decide : 1 < 2)
    exact Nat.not_lt.mpr hle hlt
  refine ⟨D, ?_, ?_⟩
  · intro hsym
    have hent : D.cartierDual.param 1 0 = D.param 1 0 := by rw [hsym]
    have hl : D.cartierDual.param 1 0 = (p : ZMod (p ^ 2)) := by
      change D.param 0 1 = (p : ZMod (p ^ 2))
      simp [D]
    have hr : D.param 1 0 = 0 := by simp [D]
    rw [hl, hr] at hent
    exact hp_ne hent
  · change (SerreTatePairing.ofMatrix (fun a b => D.qCoord a b)).toFun
          (Pi.single 0 1) (Pi.single 1 1) ≠
        (SerreTatePairing.ofMatrix (fun a b => D.qCoord a b)).toFun
          (Pi.single 1 1) (Pi.single 0 1)
    rw [SerreTatePairing.ofMatrix_single_single, SerreTatePairing.ofMatrix_single_single]
    intro hq
    have hval :
        (((D.qCoord 0 1 : principalUnitSubgroup (ZMod (p ^ 2))) : (ZMod (p ^ 2))ˣ) :
          ZMod (p ^ 2)) =
          (((D.qCoord 1 0 : principalUnitSubgroup (ZMod (p ^ 2))) : (ZMod (p ^ 2))ˣ) :
            ZMod (p ^ 2)) := by
      rw [hq]
    dsimp [OrdinaryDeformation.qCoord] at hval
    rw [coe_principalUnitOfMaximal, coe_principalUnitOfMaximal] at hval
    have hl : D.param 0 1 = (p : ZMod (p ^ 2)) := by simp [D]
    have hr : D.param 1 0 = 0 := by simp [D]
    rw [hl, hr, add_zero] at hval
    have hadd : (1 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) = 1 + 0 := by simpa using hval
    exact hp_ne (add_left_cancel hadd)

end AlgebraicGeometry.AbelianVarieties
