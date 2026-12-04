/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal
public import PaperLib.LinearAlgebra.Grassmannian.Decomposable

/-!
# Plücker Quadratic Exchange Relations and the Klein Quadric on `Gr(2, 4)`

This module develops Plücker coordinate extraction on exterior powers `⋀[R]^k M`, alternating
signed Plücker coordinate evaluations, the homogeneous Grassmann–Plücker quadratic exchange
relations for decomposable `k`-vectors and Grassmannian subspaces, and the single Klein quadric
characterization of `Gr(2, 4)` together with principal generation of its Plücker ideal over any
commutative ring. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Flag.Plucker.basisPluckerCoords`: Plücker coordinate vector
  `Set.powersetCard ι k → R` of an exterior `k`-vector `z : ⋀[R]^k M` with respect to an ordered
  basis `b : Module.Basis ι R M`.
* `PaperLib.LinearAlgebra.Flag.Plucker.signedPluckerCoord`: alternating signed Plücker coordinate
  evaluation `p_σ` of `p : Set.powersetCard ι k → R` at an arbitrary `k`-tuple `σ : Fin k → ι`.
* `PaperLib.LinearAlgebra.Flag.Plucker.orderedPair`: the `2`-element subset `{a, b}` of a linearly
  ordered index type `ι` packaged as `Set.powersetCard ι 2` for `a < b`.

## Main results

* `PaperLib.LinearAlgebra.Flag.Plucker.basisPluckerCoords_iotaMulti`,
  `PaperLib.LinearAlgebra.Flag.Plucker.basisPluckerCoords_mapEquiv`: identification of basis
  Plücker coordinates on pure wedges with maximal minors `TauCeti.plucker`, and functorial
  invariance under linear equivalences.
* `PaperLib.LinearAlgebra.Flag.Plucker.pluckerCoords_satisfy_grassmannPluckerQuad`,
  `PaperLib.LinearAlgebra.Flag.Plucker.grassmannian_pluckerCoords_satisfy_pluckerQuadric`:
  homogeneous Grassmann–Plücker quadratic exchange relations for decomposable exterior vectors and
  Grassmannian points.
* `PaperLib.LinearAlgebra.Flag.Plucker.kleinQuadric_eq`,
  `PaperLib.LinearAlgebra.Flag.Plucker.isDecomposable_iff_kleinQuadric_fin_four`: explicit
  expansion of the Klein quadric `X_{01} X_{23} - X_{02} X_{13} + X_{03} X_{12}` and
  characterization of nonzero decomposable `2`-vectors in `⋀[K]^2 (Fin 4 → K)` over any field `K`.
* `PaperLib.LinearAlgebra.Flag.Plucker.pluckerIdeal_fin_four_eq_span_kleinQuadric`: principal
  generation of `Module.Grassmannian.pluckerIdeal R (Fin 4) 1` by the single Klein quadric over
  any commutative ring `R`.

## References

* William Fulton, *Young Tableaux*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511626241.
* William Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, Berlin, 1998,
  ISBN 978-3-540-62046-4, doi:10.1007/978-1-4612-1700-8.
* Nicolas Bourbaki, *Algebra I, Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  ISBN 3-540-64243-9.

## Tags

Plücker coordinates, Grassmannian, Grassmann–Plücker relations, Klein quadric, exterior power
-/

public section

namespace PaperLib.LinearAlgebra.Flag.Plucker

/-! ### 1. Plücker Coordinates and Grassmann–Plücker Quadratic Relations -/

section PluckerCoordinates

/-- The Plücker coordinate vector `Set.powersetCard ι k → R` of an exterior `k`-vector
`z : ⋀[R]^k M` with respect to an ordered `R`-basis `b : Module.Basis ι R M`. -/
noncomputable def basisPluckerCoords {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z : ⋀[R]^k M) :
    Set.powersetCard ι k → R :=
  ⇑((b.exteriorPower k).repr z)

/-- Definitional unfolding of `basisPluckerCoords`. -/
theorem basisPluckerCoords_def {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z : ⋀[R]^k M) :
    basisPluckerCoords b z = ⇑((b.exteriorPower k).repr z) := by
  rfl

/-- Applying `basisPluckerCoords b z` at a `k`-element subset `s` evaluates the exterior-power
basis representation `(b.exteriorPower k).repr z s`. -/
theorem basisPluckerCoords_apply {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z : ⋀[R]^k M)
    (s : Set.powersetCard ι k) :
    basisPluckerCoords b z s = (b.exteriorPower k).repr z s := by
  rfl

/-- The Plücker coordinates of `0` vanish identically. -/
@[simp]
theorem basisPluckerCoords_zero {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) :
    basisPluckerCoords b (0 : ⋀[R]^k M) = 0 := by
  ext s
  simp [basisPluckerCoords_apply]

/-- Additivity of `basisPluckerCoords`. -/
@[simp]
theorem basisPluckerCoords_add {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z₁ z₂ : ⋀[R]^k M) :
    basisPluckerCoords b (z₁ + z₂) = basisPluckerCoords b z₁ + basisPluckerCoords b z₂ := by
  ext s
  simp [basisPluckerCoords_apply]

/-- Negation linearity of `basisPluckerCoords`. -/
@[simp]
theorem basisPluckerCoords_neg {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z : ⋀[R]^k M) :
    basisPluckerCoords b (-z) = -basisPluckerCoords b z := by
  ext s
  simp [basisPluckerCoords_apply]

/-- Subtraction linearity of `basisPluckerCoords`. -/
@[simp]
theorem basisPluckerCoords_sub {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (z₁ z₂ : ⋀[R]^k M) :
    basisPluckerCoords b (z₁ - z₂) = basisPluckerCoords b z₁ - basisPluckerCoords b z₂ := by
  ext s
  simp [basisPluckerCoords_apply]

/-- Scalar-multiplication linearity of `basisPluckerCoords`. -/
@[simp]
theorem basisPluckerCoords_smul {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (c : R) (z : ⋀[R]^k M) :
    basisPluckerCoords b (c • z) = c • basisPluckerCoords b z := by
  ext s
  simp [basisPluckerCoords_apply]

/-- Two exterior `k`-vectors are equal if and only if their Plücker coordinate vectors agree. -/
theorem basisPluckerCoords_inj {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) {z₁ z₂ : ⋀[R]^k M} :
    basisPluckerCoords b z₁ = basisPluckerCoords b z₂ ↔ z₁ = z₂ := by
  refine ⟨fun h ↦ (b.exteriorPower k).repr.injective ?_, fun h ↦ by rw [h]⟩
  ext s
  exact congr_fun h s

/-- An exterior `k`-vector is zero if and only if all its Plücker coordinates vanish. -/
theorem basisPluckerCoords_eq_zero_iff {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) {z : ⋀[R]^k M} :
    basisPluckerCoords b z = 0 ↔ z = 0 := by
  simpa only [basisPluckerCoords_zero] using basisPluckerCoords_inj b (z₁ := z) (z₂ := 0)

/-- On a pure exterior product `exteriorPower.ιMulti R k v`, `basisPluckerCoords b` recovers the
maximal minors `TauCeti.plucker` of the coefficient matrix `fun i j ↦ b.coord j (v i)`. -/
@[simp]
theorem basisPluckerCoords_iotaMulti {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M) (v : Fin k → M) :
    basisPluckerCoords b (exteriorPower.ιMulti R k v) =
      TauCeti.plucker (fun i j ↦ b.coord j (v i)) := by
  ext s
  rw [basisPluckerCoords_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, TauCeti.plucker_apply]

/-- For the standard basis `Pi.basisFun R ι` on `ι → R`, `basisPluckerCoords` on a pure wedge
equals `TauCeti.plucker`. -/
theorem basisPluckerCoords_piBasisFun_iotaMulti {R ι : Type*} [CommRing R] [Finite ι]
    [LinearOrder ι] {k : ℕ} (x : Fin k → ι → R) :
    basisPluckerCoords (Pi.basisFun R ι) (exteriorPower.ιMulti R k x) = TauCeti.plucker x := by
  let := Fintype.ofFinite ι
  ext s
  rw [basisPluckerCoords_apply, ← TauCeti.plucker_eq_repr_ιMulti]

/-- Functorial invariance of `basisPluckerCoords` under a linear equivalence `e : M ≃ₗ[R] N`. -/
theorem basisPluckerCoords_mapEquiv {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [LinearOrder ι] {k : ℕ} (b : Module.Basis ι R M)
    (e : M ≃ₗ[R] N) (z : ⋀[R]^k M) :
    basisPluckerCoords (b.map e) (e.exteriorPower k z) = basisPluckerCoords b z := by
  have hz : z ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R k)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    change basisPluckerCoords (b.map e) (exteriorPower.map k e.toLinearMap
      (exteriorPower.ιMulti R k v)) = _
    rw [exteriorPower.map_apply_ιMulti, basisPluckerCoords_iotaMulti,
      basisPluckerCoords_iotaMulti]
    ext s
    simp [TauCeti.plucker_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- Signed alternating Plücker coordinate evaluation `p_σ` of `p : Set.powersetCard ι k → R` at
an arbitrary index tuple `σ : Fin k → ι`, defined via `Module.Grassmannian.signedPluckerVar`. -/
noncomputable def signedPluckerCoord {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) (σ : Fin k → ι) : R :=
  MvPolynomial.aeval p (Module.Grassmannian.signedPluckerVar R σ)

/-- Definitional unfolding of `signedPluckerCoord`. -/
theorem signedPluckerCoord_def {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) (σ : Fin k → ι) :
    signedPluckerCoord p σ = MvPolynomial.aeval p (Module.Grassmannian.signedPluckerVar R σ) := by
  rfl

/-- Explicit piecewise formula for `signedPluckerCoord p σ`. -/
theorem signedPluckerCoord_eq_if {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) (σ : Fin k → ι) [Decidable (Function.Injective σ)] :
    signedPluckerCoord p σ =
      if h : Function.Injective σ then
        (Equiv.Perm.sign (Module.Grassmannian.pluckerSortingPerm h) : ℤ) •
          p (Set.powersetCard.ofFinEmb k ι ⟨σ, h⟩)
      else 0 := by
  rw [signedPluckerCoord_def, Module.Grassmannian.signedPluckerVar_def]
  split_ifs with h <;> simp

/-- `signedPluckerCoord` vanishes when `σ` is not injective. -/
@[simp]
theorem signedPluckerCoord_of_not_injective {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) {σ : Fin k → ι} (h : ¬ Function.Injective σ) :
    signedPluckerCoord p σ = 0 := by
  rw [signedPluckerCoord_def, Module.Grassmannian.signedPluckerVar_of_not_injective R h, map_zero]

/-- On a strictly increasing tuple `σ : Fin k → ι`, `signedPluckerCoord p σ` equals `p` on the
image subset. -/
@[simp]
theorem signedPluckerCoord_of_strictMono {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) {σ : Fin k → ι} (hσ : StrictMono σ) :
    signedPluckerCoord p σ = p (Set.powersetCard.ofFinEmb k ι ⟨σ, hσ.injective⟩) := by
  rw [signedPluckerCoord_def, Module.Grassmannian.signedPluckerVar_of_strictMono R hσ,
    MvPolynomial.aeval_X]

/-- Evaluating `signedPluckerCoord p` on the canonical increasing enumeration of `I` recovers
`p I`. -/
@[simp]
theorem signedPluckerCoord_ofFinEmbEquiv_symm {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) (I : Set.powersetCard ι k) :
    signedPluckerCoord p ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) = p I := by
  rw [signedPluckerCoord_def, Module.Grassmannian.signedPluckerVar_ofFinEmbEquiv_symm,
    MvPolynomial.aeval_X]

/-- Alternating symmetry of `signedPluckerCoord` under permutations of `Fin k`. -/
theorem signedPluckerCoord_comp_perm {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (p : Set.powersetCard ι k → R) (σ : Fin k → ι) (ρ : Equiv.Perm (Fin k)) :
    signedPluckerCoord p (σ ∘ ⇑ρ) = (Equiv.Perm.sign ρ : ℤ) • signedPluckerCoord p σ := by
  rw [signedPluckerCoord_def, signedPluckerCoord_def,
    Module.Grassmannian.signedPluckerVar_comp_perm, map_zsmul]

/-- `signedPluckerCoord` evaluated on `TauCeti.plucker x` recovers the `(k × k)` minor on
columns `σ`. -/
@[simp]
theorem signedPluckerCoord_plucker {R ι : Type*} [CommRing R] [LinearOrder ι] {k : ℕ}
    (x : Fin k → ι → R) (σ : Fin k → ι) :
    signedPluckerCoord (TauCeti.plucker x) σ = (Matrix.of fun i j ↦ x i (σ j)).det := by
  rw [signedPluckerCoord_def, Module.Grassmannian.aeval_plucker_signedPluckerVar]

/-- Expansion of `MvPolynomial.aeval p (Module.Grassmannian.pluckerQuadric R A B)` as an
alternating sum of quadratic products in `signedPluckerCoord p`. -/
theorem aeval_pluckerQuadric_eq_sum {R ι : Type*} [CommRing R] [LinearOrder ι] {m : ℕ}
    (p : Set.powersetCard ι (m + 1) → R) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval p (Module.Grassmannian.pluckerQuadric R A B) =
      ∑ r : Fin (m + 2),
        (-1 : R) ^ (r : ℕ) * signedPluckerCoord p (Fin.snoc A (B r)) *
          signedPluckerCoord p (B ∘ r.succAbove) := by
  rw [Module.Grassmannian.pluckerQuadric_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, signedPluckerCoord_def]

/-- Over any commutative ring `R` and `R`-algebra `S`, the Plücker coordinates `TauCeti.plucker x`
of any matrix `x : Fin (m + 1) → ι → S` satisfy all quadratic Plücker relations. -/
theorem plucker_satisfy_grassmannPluckerQuad {R S ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [LinearOrder ι] {m : ℕ} (x : Fin (m + 1) → ι → S) (A : Fin m → ι)
    (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (TauCeti.plucker x) (Module.Grassmannian.pluckerQuadric R A B) = 0 ∧
      (∑ r : Fin (m + 2),
        (-1 : S) ^ (r : ℕ) * signedPluckerCoord (TauCeti.plucker x) (Fin.snoc A (B r)) *
          signedPluckerCoord (TauCeti.plucker x) (B ∘ r.succAbove) = 0) := by
  refine ⟨Module.Grassmannian.aeval_plucker_pluckerQuadric x A B, ?_⟩
  rw [← aeval_pluckerQuadric_eq_sum]
  exact Module.Grassmannian.aeval_plucker_pluckerQuadric (R := S) x A B

/-- Over any commutative ring `R`, the `basisPluckerCoords` of any pure exterior product
`exteriorPower.ιMulti R (m + 1) v` satisfy all Grassmann–Plücker quadratic relations. -/
theorem basisPluckerCoords_iotaMulti_satisfy_pluckerQuadric {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [LinearOrder ι] {m : ℕ} (b : Module.Basis ι R M)
    (v : Fin (m + 1) → M) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (basisPluckerCoords b (exteriorPower.ιMulti R (m + 1) v))
        (Module.Grassmannian.pluckerQuadric R A B) = 0 ∧
      Module.Grassmannian.pluckerIdeal R ι m ≤
        RingHom.ker (MvPolynomial.aeval
          (basisPluckerCoords b (exteriorPower.ιMulti R (m + 1) v))).toRingHom := by
  rw [basisPluckerCoords_iotaMulti]
  exact ⟨Module.Grassmannian.aeval_plucker_pluckerQuadric _ A B,
    Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker _⟩

/-- **Grassmann–Plücker quadratic exchange theorem**: for any field `K`, any ordered basis
`b : Module.Basis ι K V`, and any decomposable `(m + 1)`-vector `z : ⋀[K]^(m + 1) V`
(`exteriorPower.IsDecomposable z`), the Plücker coordinates `basisPluckerCoords b z` annihilate
every `Module.Grassmannian.pluckerQuadric K A B`, satisfy the alternating quadratic exchange
identity, and vanish on `Module.Grassmannian.pluckerIdeal K ι m`. -/
theorem pluckerCoords_satisfy_grassmannPluckerQuad {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [LinearOrder ι] {m : ℕ} (b : Module.Basis ι K V) {z : ⋀[K]^(m + 1) V}
    (hz : exteriorPower.IsDecomposable z) (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (basisPluckerCoords b z)
        (Module.Grassmannian.pluckerQuadric K A B) = 0 ∧
      (∑ r : Fin (m + 2),
        (-1 : K) ^ (r : ℕ) *
          signedPluckerCoord (basisPluckerCoords b z) (Fin.snoc A (B r)) *
          signedPluckerCoord (basisPluckerCoords b z) (B ∘ r.succAbove) = 0) ∧
      Module.Grassmannian.pluckerIdeal K ι m ≤
        RingHom.ker (MvPolynomial.aeval (basisPluckerCoords b z)).toRingHom := by
  obtain ⟨v, -, rfl⟩ := hz.exists_linearIndependent
  obtain ⟨hq, hideal⟩ := basisPluckerCoords_iotaMulti_satisfy_pluckerQuadric b v A B
  refine ⟨hq, ?_, hideal⟩
  rwa [← aeval_pluckerQuadric_eq_sum]

/-- `R`-algebra base-change variant of `pluckerCoords_satisfy_grassmannPluckerQuad`. -/
theorem pluckerCoords_satisfy_grassmannPluckerQuad_alg {R K V ι : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup V] [Module K V] [LinearOrder ι] {m : ℕ}
    (b : Module.Basis ι K V) {z : ⋀[K]^(m + 1) V} (hz : exteriorPower.IsDecomposable z)
    (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    MvPolynomial.aeval (basisPluckerCoords b z)
        (Module.Grassmannian.pluckerQuadric R A B) = 0 ∧
      Module.Grassmannian.pluckerIdeal R ι m ≤
        RingHom.ker (MvPolynomial.aeval (basisPluckerCoords b z)).toRingHom := by
  obtain ⟨v, -, rfl⟩ := hz.exists_linearIndependent
  rw [basisPluckerCoords_iotaMulti]
  exact ⟨Module.Grassmannian.aeval_plucker_pluckerQuadric _ A B,
    Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker _⟩

/-- Every `(m + 1)`-plane `U : Grassmannian K (m + 1) V` satisfies the Grassmann–Plücker
quadratic relations on the exterior product of any `K`-basis of `U.submodule`. -/
theorem grassmannian_pluckerCoords_satisfy_pluckerQuadric {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder ι] {m : ℕ} (b : Module.Basis ι K V)
    (U : Grassmannian K (m + 1) V) (u : Module.Basis (Fin (m + 1)) K U.submodule)
    (A : Fin m → ι) (B : Fin (m + 2) → ι) :
    let z : ⋀[K]^(m + 1) V := exteriorPower.ιMulti K (m + 1) (fun i ↦ (u i : V))
    exteriorPower.IsDecomposable z ∧
      MvPolynomial.aeval (basisPluckerCoords b z)
        (Module.Grassmannian.pluckerQuadric K A B) = 0 := by
  intro z
  have hz : exteriorPower.IsDecomposable z :=
    exteriorPower.isDecomposable_ιMulti_of_linearIndependent
      (u.linearIndependent.map' U.submodule.subtype (Submodule.ker_subtype U.submodule))
  exact ⟨hz, (pluckerCoords_satisfy_grassmannPluckerQuad b hz A B).1⟩

end PluckerCoordinates

/-! ### 2. Single Klein Quadric Characterization of `Gr(2, 4)` and Concrete Witnesses -/

section KleinQuadricAndWitnesses

/-- The `2`-element subset `{a, b}` of `ι` packaged as `Set.powersetCard ι 2` for `a < b`. -/
def orderedPair {ι : Type*} [LinearOrder ι] {a b : ι} (hab : a < b) :
    Set.powersetCard ι 2 :=
  Set.powersetCard.ofFinEmb 2 ι ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab.ne
    · exact absurd hij.symm hab.ne
    · rfl⟩

/-- Definitional unfolding of `orderedPair`. -/
theorem orderedPair_def {ι : Type*} [LinearOrder ι] {a b : ι} (hab : a < b) :
    orderedPair hab = Set.powersetCard.ofFinEmb 2 ι ⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hab.ne
      · exact absurd hij.symm hab.ne
      · rfl⟩ := by
  rfl

/-- Strict-monotone evaluation of `signedPluckerVar` on `![a, b]` (`a < b`). -/
@[simp]
theorem signedPluckerVar_pair {R ι : Type*} [CommRing R] [LinearOrder ι] {a b : ι}
    (hab : a < b) :
    Module.Grassmannian.signedPluckerVar R ![a, b] = MvPolynomial.X (orderedPair hab) := by
  have hsm : StrictMono (![a, b] : Fin 2 → ι) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl 0)
    · exact hab
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl 1)
  simpa only [orderedPair_def] using Module.Grassmannian.signedPluckerVar_of_strictMono R hsm

/-- Evaluating `signedPluckerCoord p` at `![a, b]` (`a < b`) recovers `p (orderedPair hab)`. -/
@[simp]
theorem signedPluckerCoord_pair {R ι : Type*} [CommRing R] [LinearOrder ι]
    (p : Set.powersetCard ι 2 → R) {a b : ι} (hab : a < b) :
    signedPluckerCoord p ![a, b] = p (orderedPair hab) := by
  rw [signedPluckerCoord_def, signedPluckerVar_pair, MvPolynomial.aeval_X]

/-- For a pure `2`-vector `ιMulti R 2 ![u, v]` in `⋀[R]^2 (ι → R)`, the coordinate at `{a, b}`
(`a < b`) is the `2 × 2` minor `u a * v b - u b * v a`. -/
theorem basisPluckerCoords_piBasisFun_pair_iotaMulti {R ι : Type*} [CommRing R] [Finite ι]
    [LinearOrder ι] (u v : ι → R) {a b : ι} (hab : a < b) :
    basisPluckerCoords (Pi.basisFun R ι) (exteriorPower.ιMulti R 2 ![u, v]) (orderedPair hab) =
      u a * v b - u b * v a := by
  rw [basisPluckerCoords_piBasisFun_iotaMulti,
    ← signedPluckerCoord_pair (TauCeti.plucker ![u, v]) hab,
    signedPluckerCoord_plucker, Matrix.det_fin_two]
  rfl

private lemma pluckerQuadric_fin_four_expand (R : Type*) [CommRing R] (a b₀ b₁ b₂ : Fin 4) :
    Module.Grassmannian.pluckerQuadric R ![a] ![b₀, b₁, b₂] =
      Module.Grassmannian.signedPluckerVar R ![a, b₀] *
          Module.Grassmannian.signedPluckerVar R ![b₁, b₂] -
        Module.Grassmannian.signedPluckerVar R ![a, b₁] *
          Module.Grassmannian.signedPluckerVar R ![b₀, b₂] +
        Module.Grassmannian.signedPluckerVar R ![a, b₂] *
          Module.Grassmannian.signedPluckerVar R ![b₀, b₁] := by
  rw [Module.Grassmannian.pluckerQuadric_def, Fin.sum_univ_three]
  have h0a : Fin.snoc (![a] : Fin 1 → Fin 4) (![b₀, b₁, b₂] 0) = ![a, b₀] := by
    ext i; fin_cases i <;> rfl
  have h0b : (![b₀, b₁, b₂] : Fin 3 → Fin 4) ∘ (0 : Fin 3).succAbove = ![b₁, b₂] := by
    ext i; fin_cases i <;> rfl
  have h1a : Fin.snoc (![a] : Fin 1 → Fin 4) (![b₀, b₁, b₂] 1) = ![a, b₁] := by
    ext i; fin_cases i <;> rfl
  have h1b : (![b₀, b₁, b₂] : Fin 3 → Fin 4) ∘ (1 : Fin 3).succAbove = ![b₀, b₂] := by
    ext i; fin_cases i <;> rfl
  have h2a : Fin.snoc (![a] : Fin 1 → Fin 4) (![b₀, b₁, b₂] 2) = ![a, b₂] := by
    ext i; fin_cases i <;> rfl
  have h2b : (![b₀, b₁, b₂] : Fin 3 → Fin 4) ∘ (2 : Fin 3).succAbove = ![b₀, b₁] := by
    ext i; fin_cases i <;> rfl
  rw [h0a, h0b, h1a, h1b, h2a, h2b]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  ring

/-- Explicit polynomial expansion of the Klein quadric `pluckerQuadric R ![0] ![1, 2, 3]` as
`X_{01} X_{23} - X_{02} X_{13} + X_{03} X_{12}`. -/
theorem kleinQuadric_eq (R : Type*) [CommRing R] :
    Module.Grassmannian.pluckerQuadric R (![0] : Fin 1 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4) =
      MvPolynomial.X (orderedPair (by decide : (0 : Fin 4) < 1)) *
          MvPolynomial.X (orderedPair (by decide : (2 : Fin 4) < 3)) -
        MvPolynomial.X (orderedPair (by decide : (0 : Fin 4) < 2)) *
          MvPolynomial.X (orderedPair (by decide : (1 : Fin 4) < 3)) +
        MvPolynomial.X (orderedPair (by decide : (0 : Fin 4) < 3)) *
          MvPolynomial.X (orderedPair (by decide : (1 : Fin 4) < 2)) := by
  rw [pluckerQuadric_fin_four_expand,
    signedPluckerVar_pair (by decide : (0 : Fin 4) < 1),
    signedPluckerVar_pair (by decide : (2 : Fin 4) < 3),
    signedPluckerVar_pair (by decide : (0 : Fin 4) < 2),
    signedPluckerVar_pair (by decide : (1 : Fin 4) < 3),
    signedPluckerVar_pair (by decide : (0 : Fin 4) < 3),
    signedPluckerVar_pair (by decide : (1 : Fin 4) < 2)]

/-- Evaluation formula for the Klein quadric `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12}`. -/
@[simp]
theorem aeval_kleinQuadric {R : Type*} [CommRing R] (p : Set.powersetCard (Fin 4) 2 → R) :
    MvPolynomial.aeval p
        (Module.Grassmannian.pluckerQuadric R (![0] : Fin 1 → Fin 4)
          (![1, 2, 3] : Fin 3 → Fin 4)) =
      p (orderedPair (by decide : (0 : Fin 4) < 1)) *
          p (orderedPair (by decide : (2 : Fin 4) < 3)) -
        p (orderedPair (by decide : (0 : Fin 4) < 2)) *
          p (orderedPair (by decide : (1 : Fin 4) < 3)) +
        p (orderedPair (by decide : (0 : Fin 4) < 3)) *
          p (orderedPair (by decide : (1 : Fin 4) < 2)) := by
  rw [kleinQuadric_eq]
  simp

private lemma orderedPair_ofFinEmbEquiv_symm (s : Set.powersetCard (Fin 4) 2) :
    orderedPair ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
      (by decide : (0 : Fin 2) < 1)) = s := by
  apply SetLike.ext
  intro x
  rw [orderedPair_def, Set.powersetCard.mem_ofFinEmb_iff_mem_range,
    ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

private lemma eq_of_basisPluckerCoords_orderedPair_eq {K : Type*} [Field K]
    {z₁ z₂ : ⋀[K]^2 (Fin 4 → K)}
    (h : ∀ {a b : Fin 4} (hab : a < b),
      basisPluckerCoords (Pi.basisFun K (Fin 4)) z₁ (orderedPair hab) =
        basisPluckerCoords (Pi.basisFun K (Fin 4)) z₂ (orderedPair hab)) :
    z₁ = z₂ := by
  refine (basisPluckerCoords_inj (Pi.basisFun K (Fin 4))).mp (funext fun s ↦ ?_)
  rw [← orderedPair_ofFinEmbEquiv_symm s]
  exact h _

private lemma exists_orderedPair_coord_ne_zero {K : Type*} [Field K]
    {z : ⋀[K]^2 (Fin 4 → K)} (hz : z ≠ 0) :
    ∃ a b : Fin 4, ∃ hab : a < b,
      basisPluckerCoords (Pi.basisFun K (Fin 4)) z (orderedPair hab) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hz
  refine eq_of_basisPluckerCoords_orderedPair_eq fun hab ↦ ?_
  rw [basisPluckerCoords_zero]
  exact hnone _ _ hab

private lemma exists_orderedPair_six_ne_zero {K : Type*} [Field K]
    {z : ⋀[K]^2 (Fin 4 → K)} (hz : z ≠ 0) :
    let c := basisPluckerCoords (Pi.basisFun K (Fin 4)) z
    c (orderedPair (by decide : (0 : Fin 4) < 1)) ≠ 0 ∨
    c (orderedPair (by decide : (0 : Fin 4) < 2)) ≠ 0 ∨
    c (orderedPair (by decide : (0 : Fin 4) < 3)) ≠ 0 ∨
    c (orderedPair (by decide : (1 : Fin 4) < 2)) ≠ 0 ∨
    c (orderedPair (by decide : (1 : Fin 4) < 3)) ≠ 0 ∨
    c (orderedPair (by decide : (2 : Fin 4) < 3)) ≠ 0 := by
  obtain ⟨a, b, hab, hne⟩ := exists_orderedPair_coord_ne_zero hz
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  · exact Or.inl hne
  · exact Or.inr (Or.inl hne)
  · exact Or.inr (Or.inr (Or.inl hne))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hne)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hne))))

/-- **Characterization of $\mathrm{Gr}(2, 4)$ by a single Klein quadric**: over any field `K`,
a nonzero `2`-vector `z : ⋀[K]^2 (Fin 4 → K)` is decomposable if and only if its Plücker
coordinates satisfy `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0`. -/
theorem isDecomposable_iff_kleinQuadric_fin_four {K : Type*} [Field K]
    {z : ⋀[K]^2 (Fin 4 → K)} (hz0 : z ≠ 0) :
    exteriorPower.IsDecomposable z ↔
      MvPolynomial.aeval (basisPluckerCoords (Pi.basisFun K (Fin 4)) z)
        (Module.Grassmannian.pluckerQuadric K (![0] : Fin 1 → Fin 4)
          (![1, 2, 3] : Fin 3 → Fin 4)) = 0 := by
  refine ⟨fun hz ↦ (pluckerCoords_satisfy_grassmannPluckerQuad (Pi.basisFun K (Fin 4)) hz _ _).1,
    fun hq ↦ ?_⟩
  rw [aeval_kleinQuadric] at hq
  set c := basisPluckerCoords (Pi.basisFun K (Fin 4)) z
  set p01 := c (orderedPair (by decide : (0 : Fin 4) < 1))
  set p02 := c (orderedPair (by decide : (0 : Fin 4) < 2))
  set p03 := c (orderedPair (by decide : (0 : Fin 4) < 3))
  set p12 := c (orderedPair (by decide : (1 : Fin 4) < 2))
  set p13 := c (orderedPair (by decide : (1 : Fin 4) < 3))
  set p23 := c (orderedPair (by decide : (2 : Fin 4) < 3))
  suffices hι : ∃ u v : Fin 4 → K, exteriorPower.ιMulti K 2 ![u, v] = z by
    obtain ⟨u, v, huv⟩ := hι
    exact exteriorPower.isDecomposable_iff.mpr ⟨hz0, ![u, v], huv⟩
  -- Step 1: Reduce `u ∧ v = z` to matching all six `2 × 2` Plücker minors.
  have hmatch : ∀ (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : K),
      u₀ * v₁ - u₁ * v₀ = p01 → u₀ * v₂ - u₂ * v₀ = p02 →
      u₀ * v₃ - u₃ * v₀ = p03 → u₁ * v₂ - u₂ * v₁ = p12 →
      u₁ * v₃ - u₃ * v₁ = p13 → u₂ * v₃ - u₃ * v₂ = p23 →
      exteriorPower.ιMulti K 2 ![![u₀, u₁, u₂, u₃], ![v₀, v₁, v₂, v₃]] = z := by
    intro u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
    refine eq_of_basisPluckerCoords_orderedPair_eq fun {a b} hab ↦ ?_
    rw [basisPluckerCoords_piBasisFun_pair_iotaMulti]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · exact h01
    · exact h02
    · exact h03
    · exact h12
    · exact h13
    · exact h23
  -- Step 2: Pick a nonzero coordinate chart and construct explicit spanning vectors `u, v`.
  rcases exists_orderedPair_six_ne_zero hz0 with hp01 | hp02 | hp03 | hp12 | hp13 | hp23
  · change p01 ≠ 0 at hp01
    exact ⟨![1, 0, -p12 / p01, -p13 / p01], ![0, p01, p02, p03], hmatch _ _ _ _ _ _ _ _
      (by ring) (by ring) (by ring) (by field_simp; ring) (by field_simp; ring)
      (by field_simp; linear_combination -hq)⟩
  · change p02 ≠ 0 at hp02
    exact ⟨![1, p12 / p02, 0, -p23 / p02], ![0, p01, p02, p03], hmatch _ _ _ _ _ _ _ _
      (by ring) (by ring) (by ring) (by field_simp; ring)
      (by field_simp; linear_combination hq) (by field_simp; ring)⟩
  · change p03 ≠ 0 at hp03
    exact ⟨![1, p13 / p03, p23 / p03, 0], ![0, p01, p02, p03], hmatch _ _ _ _ _ _ _ _
      (by ring) (by ring) (by ring) (by field_simp; linear_combination -hq)
      (by field_simp; ring) (by field_simp; ring)⟩
  · change p12 ≠ 0 at hp12
    exact ⟨![p02 / p12, 1, 0, -p23 / p12], ![-p01, 0, p12, p13], hmatch _ _ _ _ _ _ _ _
      (by ring) (by field_simp; ring) (by field_simp; linear_combination -hq)
      (by ring) (by ring) (by field_simp; ring)⟩
  · change p13 ≠ 0 at hp13
    exact ⟨![p03 / p13, 1, p23 / p13, 0], ![-p01, 0, p12, p13], hmatch _ _ _ _ _ _ _ _
      (by ring) (by field_simp; linear_combination hq) (by field_simp; ring)
      (by ring) (by ring) (by field_simp; ring)⟩
  · change p23 ≠ 0 at hp23
    exact ⟨![p03 / p23, p13 / p23, 1, 0], ![-p02, -p12, 0, p23], hmatch _ _ _ _ _ _ _ _
      (by field_simp; linear_combination -hq) (by ring) (by field_simp; ring)
      (by ring) (by field_simp; ring) (by ring)⟩

private lemma signedPluckerVar_pair_self (R : Type*) [CommRing R] (x : Fin 4) :
    Module.Grassmannian.signedPluckerVar R ![x, x] = 0 :=
  Module.Grassmannian.signedPluckerVar_eq_zero_of_eq R (by decide : (0 : Fin 2) ≠ 1) rfl

private lemma signedPluckerVar_pair_swap (R : Type*) [CommRing R] (x y : Fin 4) :
    Module.Grassmannian.signedPluckerVar R ![y, x] =
      -Module.Grassmannian.signedPluckerVar R ![x, y] := by
  have hcomp : (![y, x] : Fin 2 → Fin 4) = ![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
    ext i; fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
  rw [hcomp, Module.Grassmannian.signedPluckerVar_comp_perm, hsign]
  simp

private lemma signedPluckerVar_fin_four_quad_mem_span (R : Type*) [CommRing R]
    (a b₀ b₁ b₂ : Fin 4) :
    Module.Grassmannian.pluckerQuadric R ![a] ![b₀, b₁, b₂] ∈
      Ideal.span ({(Module.Grassmannian.pluckerQuadric R (![0] : Fin 1 → Fin 4)
        (![1, 2, 3] : Fin 3 → Fin 4))} : Set _) := by
  let I₀ : Ideal (MvPolynomial (Set.powersetCard (Fin 4) 2) R) :=
    Ideal.span ({(Module.Grassmannian.pluckerQuadric R (![0] : Fin 1 → Fin 4)
      (![1, 2, 3] : Fin 3 → Fin 4))} : Set _)
  let InSpan (x₀ x₁ x₂ x₃ : Fin 4) : Prop :=
    Module.Grassmannian.pluckerQuadric R ![x₀] ![x₁, x₂, x₃] ∈ I₀
  have hneg : ∀ {p q : MvPolynomial (Set.powersetCard (Fin 4) 2) R},
      p = -q → q ∈ I₀ → p ∈ I₀ := fun hp hq ↦ hp ▸ I₀.neg_mem hq
  have hzero : ∀ {p : MvPolynomial (Set.powersetCard (Fin 4) 2) R},
      p = 0 → p ∈ I₀ := fun hp ↦ hp ▸ I₀.zero_mem
  -- Step 1: Antisymmetry of `pluckerQuadric R ![x₀] ![x₁, x₂, x₃]` under adjacent transpositions.
  have hswap01 : ∀ {x₀ x₁ x₂ x₃}, InSpan x₁ x₀ x₂ x₃ → InSpan x₀ x₁ x₂ x₃ := fun {x₀ x₁ x₂ x₃} h ↦
    hneg (by rw [pluckerQuadric_fin_four_expand, pluckerQuadric_fin_four_expand,
      signedPluckerVar_pair_swap R x₀ x₁]; ring) h
  have hswap12 : ∀ {x₀ x₁ x₂ x₃}, InSpan x₀ x₂ x₁ x₃ → InSpan x₀ x₁ x₂ x₃ := fun {x₀ x₁ x₂ x₃} h ↦
    hneg (by rw [pluckerQuadric_fin_four_expand, pluckerQuadric_fin_four_expand,
      signedPluckerVar_pair_swap R x₁ x₂]; ring) h
  have hswap23 : ∀ {x₀ x₁ x₂ x₃}, InSpan x₀ x₁ x₃ x₂ → InSpan x₀ x₁ x₂ x₃ := fun {x₀ x₁ x₂ x₃} h ↦
    hneg (by rw [pluckerQuadric_fin_four_expand, pluckerQuadric_fin_four_expand,
      signedPluckerVar_pair_swap R x₂ x₃]; ring) h
  -- Step 2: Vanishing whenever two adjacent indices coincide.
  have heq01 : ∀ {x₀ x₁ x₂ x₃}, x₀ = x₁ → InSpan x₀ x₁ x₂ x₃ := by
    rintro x₀ x₁ x₂ x₃ rfl
    exact hzero (by rw [pluckerQuadric_fin_four_expand, signedPluckerVar_pair_self]; ring)
  have heq12 : ∀ {x₀ x₁ x₂ x₃}, x₁ = x₂ → InSpan x₀ x₁ x₂ x₃ := by
    rintro x₀ x₁ x₂ x₃ rfl
    exact hzero (by rw [pluckerQuadric_fin_four_expand, signedPluckerVar_pair_self]; ring)
  have heq23 : ∀ {x₀ x₁ x₂ x₃}, x₂ = x₃ → InSpan x₀ x₁ x₂ x₃ := by
    rintro x₀ x₁ x₂ x₃ rfl
    exact hzero (by rw [pluckerQuadric_fin_four_expand, signedPluckerVar_pair_self]; ring)
  -- Step 3: Sorted tuples either repeat an index or equal `(0, 1, 2, 3)`.
  have hsorted : ∀ {x₀ x₁ x₂ x₃ : Fin 4},
      x₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → InSpan x₀ x₁ x₂ x₃ := by
    intro x₀ x₁ x₂ x₃ h01 h12 h23
    by_cases e01 : x₀ = x₁; · exact heq01 e01
    by_cases e12 : x₁ = x₂; · exact heq12 e12
    by_cases e23 : x₂ = x₃; · exact heq23 e23
    have ha := Fin.lt_def.mp (lt_of_le_of_ne h01 e01)
    have hb := Fin.lt_def.mp (lt_of_le_of_ne h12 e12)
    have hc := Fin.lt_def.mp (lt_of_le_of_ne h23 e23)
    have hd := x₃.isLt
    obtain ⟨rfl, rfl, rfl, rfl⟩ : x₀ = 0 ∧ x₁ = 1 ∧ x₂ = 2 ∧ x₃ = 3 :=
      ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    exact Ideal.subset_span rfl
  -- Step 4: Insertion-sort `(a, b₀, b₁, b₂)` using adjacent transpositions.
  have hle23 : ∀ {x₀ x₁ x₂ x₃ : Fin 4}, x₀ ≤ x₁ → x₁ ≤ x₂ → InSpan x₀ x₁ x₂ x₃ := by
    intro x₀ x₁ x₂ x₃ h01 h12
    by_cases h23 : x₂ ≤ x₃; · exact hsorted h01 h12 h23
    refine hswap23 ?_
    by_cases h13 : x₁ ≤ x₃; · exact hsorted h01 h13 (le_of_not_ge h23)
    refine hswap12 ?_
    by_cases h03 : x₀ ≤ x₃; · exact hsorted h03 (le_of_not_ge h13) h12
    exact hswap01 (hsorted (le_of_not_ge h03) h01 h12)
  have hle12 : ∀ {x₀ x₁ x₂ x₃ : Fin 4}, x₀ ≤ x₁ → InSpan x₀ x₁ x₂ x₃ := by
    intro x₀ x₁ x₂ x₃ h01
    by_cases h12 : x₁ ≤ x₂; · exact hle23 h01 h12
    refine hswap12 ?_
    by_cases h02 : x₀ ≤ x₂; · exact hle23 h02 (le_of_not_ge h12)
    exact hswap01 (hle23 (le_of_not_ge h02) h01)
  change InSpan a b₀ b₁ b₂
  by_cases h01 : a ≤ b₀
  · exact hle12 h01
  · exact hswap01 (hle12 (le_of_not_ge h01))

/-- Over any commutative ring `R`, the Plücker ideal of `Gr(2, 4)` is generated by the single
Klein quadric `pluckerQuadric R ![0] ![1, 2, 3]`. -/
theorem pluckerIdeal_fin_four_eq_span_kleinQuadric (R : Type*) [CommRing R] :
    Module.Grassmannian.pluckerIdeal R (Fin 4) 1 =
      Ideal.span ({(Module.Grassmannian.pluckerQuadric R (![0] : Fin 1 → Fin 4)
        (![1, 2, 3] : Fin 3 → Fin 4))} : Set _) := by
  refine le_antisymm ?_ ?_
  · rw [Module.Grassmannian.pluckerIdeal_le_iff]
    intro A B
    have hA : A = ![A 0] := by ext i; fin_cases i; rfl
    have hB : B = ![B 0, B 1, B 2] := by ext i; fin_cases i <;> rfl
    rw [hA, hB]
    exact signedPluckerVar_fin_four_quad_mem_span R (A 0) (B 0) (B 1) (B 2)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Module.Grassmannian.pluckerQuadric_mem_pluckerIdeal _ _

private lemma linearIndependent_rowEchelon24 {K : Type*} [Field K] (a b c d : K) :
    LinearIndependent K (![![1, 0, a, b], ![0, 1, c, d]] : Fin 2 → Fin 4 → K) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h0 := congr_fun hf 0
  have h1 := congr_fun hf 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  fin_cases i <;> assumption

private lemma aeval_kleinQuadric_stdIndecomposable24 (K : Type*) [Field K] :
    MvPolynomial.aeval
        (basisPluckerCoords (Pi.basisFun K (Fin 4)) (exteriorPower.stdIndecomposable24 K))
        (Module.Grassmannian.pluckerQuadric K (![0] : Fin 1 → Fin 4)
          (![1, 2, 3] : Fin 3 → Fin 4)) = 1 := by
  rw [aeval_kleinQuadric, exteriorPower.stdIndecomposable24_def, basisPluckerCoords_add]
  simp only [Pi.add_apply, basisPluckerCoords_piBasisFun_pair_iotaMulti,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  ring

private theorem grassmannianGr24_singlePluckerQuad_witness :
    Module.Grassmannian.pluckerIdeal ℚ (Fin 4) 1 =
        Ideal.span ({(Module.Grassmannian.pluckerQuadric ℚ (![0] : Fin 1 → Fin 4)
          (![1, 2, 3] : Fin 3 → Fin 4))} : Set _) ∧
      (∃ (U : Grassmannian ℚ 2 (Fin 4 → ℚ)) (u : Fin 2 → Fin 4 → ℚ),
        Submodule.span ℚ (Set.range u) = U.submodule ∧
          (∀ s : Set.powersetCard (Fin 4) 2, TauCeti.plucker u s ≠ 0) ∧
          TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 1)) *
              TauCeti.plucker u (orderedPair (by decide : (2 : Fin 4) < 3)) -
            TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 2)) *
              TauCeti.plucker u (orderedPair (by decide : (1 : Fin 4) < 3)) +
            TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 3)) *
              TauCeti.plucker u (orderedPair (by decide : (1 : Fin 4) < 2)) = 0) ∧
      (exteriorPower.IsDecomposable (exteriorPower.stdDecomposable24 ℚ) ∧
        MvPolynomial.aeval
          (basisPluckerCoords (Pi.basisFun ℚ (Fin 4)) (exteriorPower.stdDecomposable24 ℚ))
          (Module.Grassmannian.pluckerQuadric ℚ (![0] : Fin 1 → Fin 4)
            (![1, 2, 3] : Fin 3 → Fin 4)) = 0) ∧
      (exteriorPower.stdIndecomposable24 ℚ ≠ 0 ∧
        ¬ exteriorPower.IsDecomposable (exteriorPower.stdIndecomposable24 ℚ) ∧
        MvPolynomial.aeval
          (basisPluckerCoords (Pi.basisFun ℚ (Fin 4)) (exteriorPower.stdIndecomposable24 ℚ))
          (Module.Grassmannian.pluckerQuadric ℚ (![0] : Fin 1 → Fin 4)
            (![1, 2, 3] : Fin 3 → Fin 4)) = 1) := by
  let u : Fin 2 → Fin 4 → ℚ := ![![1, 0, 1, 2], ![0, 1, 3, 5]]
  have hu : LinearIndependent ℚ u := linearIndependent_rowEchelon24 1 2 3 5
  let U : Grassmannian ℚ 2 (Fin 4 → ℚ) :=
    ⟨Submodule.span ℚ (Set.range u), inferInstance, by
      rw [finrank_span_eq_card hu, Fintype.card_fin]⟩
  have hu_eta : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
  have hminor : ∀ {a b : Fin 4} (hab : a < b),
      TauCeti.plucker u (orderedPair hab) = u 0 a * u 1 b - u 0 b * u 1 a := by
    intro a b hab
    rw [← basisPluckerCoords_piBasisFun_iotaMulti, ← hu_eta]
    exact basisPluckerCoords_piBasisFun_pair_iotaMulti (u 0) (u 1) hab
  have hne : ∀ s : Set.powersetCard (Fin 4) 2, TauCeti.plucker u s ≠ 0 := by
    intro s
    rw [← orderedPair_ofFinEmbEquiv_symm s, hminor]
    generalize Set.powersetCard.ofFinEmbEquiv.symm s = τ
    have hτ : τ 0 < τ 1 := τ.strictMono (by decide : (0 : Fin 2) < 1)
    obtain ⟨a, ha⟩ : ∃ a : Fin 4, τ 0 = a := ⟨τ 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 4, τ 1 = b := ⟨τ 1, rfl⟩
    rw [ha, hb] at hτ ⊢
    fin_cases a <;> fin_cases b <;> try exact absurd hτ (by decide)
    all_goals dsimp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]; norm_num
  have hklein_u :
      TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 1)) *
          TauCeti.plucker u (orderedPair (by decide : (2 : Fin 4) < 3)) -
        TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 2)) *
          TauCeti.plucker u (orderedPair (by decide : (1 : Fin 4) < 3)) +
        TauCeti.plucker u (orderedPair (by decide : (0 : Fin 4) < 3)) *
          TauCeti.plucker u (orderedPair (by decide : (1 : Fin 4) < 2)) = 0 := by
    rw [hminor, hminor, hminor, hminor, hminor, hminor]
    dsimp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    norm_num
  exact ⟨pluckerIdeal_fin_four_eq_span_kleinQuadric ℚ, ⟨U, u, rfl, hne, hklein_u⟩,
    ⟨exteriorPower.isDecomposable_stdDecomposable24 ℚ,
      (pluckerCoords_satisfy_grassmannPluckerQuad (Pi.basisFun ℚ (Fin 4))
        (exteriorPower.isDecomposable_stdDecomposable24 ℚ) _ _).1⟩,
    ⟨exteriorPower.stdIndecomposable24_ne_zero ℚ,
      exteriorPower.not_isDecomposable_stdIndecomposable24 ℚ,
      aeval_kleinQuadric_stdIndecomposable24 ℚ⟩⟩

private theorem kleinQuadric_zmod_two_witness :
    Module.Grassmannian.pluckerIdeal (ZMod 2) (Fin 4) 1 =
        Ideal.span ({(Module.Grassmannian.pluckerQuadric (ZMod 2) (![0] : Fin 1 → Fin 4)
          (![1, 2, 3] : Fin 3 → Fin 4))} : Set _) ∧
      (∃ (U : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) (u : Fin 2 → Fin 4 → ZMod 2),
        Submodule.span (ZMod 2) (Set.range u) = U.submodule ∧
          MvPolynomial.aeval (TauCeti.plucker u)
            (Module.Grassmannian.pluckerQuadric (ZMod 2) (![0] : Fin 1 → Fin 4)
              (![1, 2, 3] : Fin 3 → Fin 4)) = 0) ∧
      (¬ exteriorPower.IsDecomposable (exteriorPower.stdIndecomposable24 (ZMod 2)) ∧
        MvPolynomial.aeval
          (basisPluckerCoords (Pi.basisFun (ZMod 2) (Fin 4))
            (exteriorPower.stdIndecomposable24 (ZMod 2)))
          (Module.Grassmannian.pluckerQuadric (ZMod 2) (![0] : Fin 1 → Fin 4)
            (![1, 2, 3] : Fin 3 → Fin 4)) = 1) := by
  let u : Fin 2 → Fin 4 → ZMod 2 := ![![1, 0, 1, 1], ![0, 1, 1, 0]]
  let U : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) :=
    ⟨Submodule.span (ZMod 2) (Set.range u), inferInstance, by
      rw [finrank_span_eq_card (linearIndependent_rowEchelon24 1 1 1 0), Fintype.card_fin]⟩
  exact ⟨pluckerIdeal_fin_four_eq_span_kleinQuadric (ZMod 2),
    ⟨U, u, rfl, Module.Grassmannian.aeval_plucker_pluckerQuadric u _ _⟩,
    ⟨exteriorPower.not_isDecomposable_stdIndecomposable24 (ZMod 2),
      aeval_kleinQuadric_stdIndecomposable24 (ZMod 2)⟩⟩

end KleinQuadricAndWitnesses

end PaperLib.LinearAlgebra.Flag.Plucker
