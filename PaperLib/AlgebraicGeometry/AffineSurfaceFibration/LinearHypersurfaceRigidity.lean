module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.AbhyankarMohSuzuki
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.CuspidalObstruction

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearRigidityProof
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity Theorem

This module proves the **Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity Theorem**
(Gupta 2014, *Compos. Math.* 150, 979–998; Ghosh–Gupta 2023, *Adv. Math.* 428, 109166) under
standard Lean axioms over arbitrary infinite fields of any characteristic, deduces all
unconditional elimination theorems (across arbitrary finite index types, quotient isomorphisms,
ambient isomorphisms, geometric irreducibility, polynomial-algebra quotients, Jacobian smoothness,
and the Russell–Sathaye coordinate bridge), establishes Gupta–Asanuma non-triviality
contrapositives for both the cuspidal cubic in arbitrary characteristic and the characteristic-2
Segre–Nagata threefold family, and provides unconditional base-case witnesses under standard Lean
axioms (complementing the sharpness counterexamples for $a_i \neq 0$, $r_i \ge 1$, and $r_i \ge 2$
in `CuspidalObstruction`).

## Main declarations

All declarations below live in `namespace MvPolynomial`:

* `isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface`:
  Makar–Limanov rigidity dichotomy over any infinite field `K` of arbitrary characteristic.
* `isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface`: linearizability over `K`
  when `f` remains irreducible over an algebraically closed extension `L / K`.
* `isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype`,
  `isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype`,
  `isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fin_succ`,
  `isLinearizable_of_algEquiv_monomialLinearHypersurface`,
  `isLinearizable_of_ambient_algEquiv_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fin_succ`,
  `isCoprimeLinearizable_of_algEquiv_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_ambient_algEquiv_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_isPolynomialAlgebra_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_algEquiv_isPolynomialAlgebra_monomialLinearHypersurface`,
  `isCoprimeLinearizable_of_ambient_isPolynomialAlgebra_monomialLinearHypersurface`,
  `span_self_pderiv_eq_top_of_isPolynomialAlgebra_monomialLinearHypersurface`,
  `irreducible_and_isCoprimeLinearizable_of_poly_monomialLinearHypersurface`:
  unconditional elimination theorems.
* `isCoordinate_of_isPolynomialAlgebra_monomialLinearHypersurface_baseChange`,
  `not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_cuspidalCubic`,
  `not_isPolynomialAlgebra_quotient_monomialLinearHypersurface_cuspidalCubic`,
  `not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_segreNagataPoly`,
  `not_isPolynomialAlgebra_quotient_monomialLinearHypersurface_segreNagataPoly`:
  Russell–Sathaye coordinate bridge and Gupta–Asanuma non-triviality contrapositives in arbitrary
  characteristic and characteristic `2`.
* `exists_ghoshGuptaPal_baseCase_linear`, `exists_ghoshGuptaPal_baseCase_parabola`: proved under
  standard Lean axioms, linear and nonlinear parabolic base-case witnesses over `ℚ`.
-/

public section

universe u

namespace MvPolynomial

open PaperLib.MvPolynomial

/-! ### 1. Ghosh–Gupta–Pal rigidity dichotomy and linearizability theorem -/

section Pillar

private lemma isUnit_of_isUnit_map_rigidity {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    {g : MvPolynomial σ K} (hu : IsUnit (MvPolynomial.map (algebraMap K L) g)) : IsUnit g := by
  rcases hu with ⟨u, hu⟩
  have hdeg := congr_arg totalDegree (Units.mul_inv u)
  rw [totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹), totalDegree_one] at hdeg
  have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg)
  set c : L := (u : MvPolynomial σ L).coeff 0
  have hc : MvPolynomial.map (algebraMap K L) g = C c := hu.symm ▸ hC
  have hc_val : constantCoeff (MvPolynomial.map (algebraMap K L) g) = c := by
    rw [hc, constantCoeff_C]
  have h1 : MvPolynomial.map (algebraMap K L) (C (constantCoeff g) : MvPolynomial σ K) = C c := by
    rw [map_C, ← hc_val, constantCoeff_map]
  have hg_eq : g = C (constantCoeff g) :=
    MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (hc.trans h1.symm)
  have hg0 : constantCoeff g ≠ 0 := fun h0 ↦
    Units.ne_zero u (by rw [hu, hc, ← h1, h0, C_0, map_zero])
  exact hg_eq ▸ (isUnit_iff_ne_zero.mpr hg0).map C

private lemma irreducible_of_irreducible_map_rigidity {K L σ : Type*} [Field K] [Field L]
    [Algebra K L] {f : MvPolynomial σ K}
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f)) : Irreducible f :=
  ⟨fun hu ↦ hirr.not_isUnit (hu.map (MvPolynomial.map (algebraMap K L))),
    fun g₁ g₂ hg ↦
      (hirr.isUnit_or_isUnit (by rw [hg, map_mul])).imp
        isUnit_of_isUnit_map_rigidity isUnit_of_isUnit_map_rigidity⟩

/-- **Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity Dichotomy**
(Gupta 2014, *Compos. Math.* 150, 979–998; Ghosh–Gupta 2023, *Adv. Math.* 428, 109166): over
any infinite field `K` of arbitrary characteristic, if `∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`,
`f ∈ K[Z_0, Z_1]` is irreducible, and the monomial linear hypersurface quotient
`K[X_0, ..., X_{m-1}, Y, Z_0, Z_1] / (G_{r, a, f, i₀})` is Makar–Limanov trivial over `K`, then
either `f` is linearizable over `K` or `f ∈ K[u]` for some coordinate `u` of `K[Z_0, Z_1]`. -/
theorem isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface
    {K : Type u} [Field K] [Infinite K] {m : ℕ} (i₀ : Fin m)
    (r : Fin m → ℕ) (a : Fin m → Polynomial K) {f : MvPolynomial (Fin 2) K}
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) (hf : Irreducible f)
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) :=
  isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_proof
    i₀ r a hr ha hf hML

/-- **Ghosh–Gupta–Pal Linear Hypersurface Makar–Limanov Rigidity Theorem**
(Gupta 2014, *Compos. Math.* 150, 979–998; Ghosh–Gupta 2023, *Adv. Math.* 428, 109166): over
any infinite field `K` of arbitrary characteristic, if `∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`,
`f ∈ K[Z_0, Z_1]` remains irreducible over an algebraically closed extension `L / K`, and the
monomial linear hypersurface quotient `K[X_0, ..., X_{m-1}, Y, Z_0, Z_1] / (G_{r, a, f, i₀})`
is Makar–Limanov trivial over `K`, then `f` is linearizable over `K`. -/
theorem isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
    {K : Type u} [Field K] [Infinite K] {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {m : ℕ} (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial K)
    {f : MvPolynomial (Fin 2) K} (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsLinearizable f := by
  have hf : Irreducible f := irreducible_of_irreducible_map_rigidity hirr
  rcases isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface
      i₀ r a hr ha hf hML with hlin | ⟨u, hu, hf_mem⟩
  · exact hlin
  · exact IsCoordinate.isLinearizable
      (isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map hu hf_mem hirr)

end Pillar

/-! ### 2. Unconditional elimination corollaries -/

section Eliminations

variable {K : Type u} [Field K] [Infinite K] {σ : Type*} [Fintype σ] {f : MvPolynomial (Fin 2) K}

/-- Ghosh–Gupta–Pal dichotomy over an arbitrary finite index type `σ`: if `∀ i, 2 ≤ r i`,
`∀ i, a i ≠ 0`, `f ∈ K[Z_0, Z_1]` is irreducible, and the monomial linear hypersurface quotient
over `σ` is Makar–Limanov trivial over `K`, then either `f` is linearizable over `K` or
`f ∈ K[u]` for some coordinate `u` of `K[Z_0, Z_1]`. -/
theorem isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) (hf : Irreducible f)
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let eqv := monomialLinearHypersurfaceQuotientAlgEquiv e r a f i₀
  exact isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface
    (e i₀) (r ∘ e.symm) (a ∘ e.symm) (fun k ↦ hr (e.symm k)) (fun k ↦ ha (e.symm k)) hf
    (eqv.isMakarLimanovTrivial_iff.mp hML)

/-- Ghosh–Gupta–Pal linearizability over an arbitrary finite index type `σ`: if `∀ i, 2 ≤ r i`,
`∀ i, a i ≠ 0`, `f ∈ K[Z_0, Z_1]` remains irreducible over an algebraically closed extension
`L / K`, and the monomial linear hypersurface quotient over `σ` is Makar–Limanov trivial over `K`,
then `f` is linearizable over `K`. -/
theorem isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsLinearizable f := by
  have hf : Irreducible f := irreducible_of_irreducible_map_rigidity hirr
  rcases isLinearizable_or_adjoin_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
      i₀ r a hr ha hf hML with hlin | ⟨u, hu, hf_mem⟩
  · exact hlin
  · exact IsCoordinate.isLinearizable
      (isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map hu hf_mem hirr)

/-- Specialization of Ghosh–Gupta–Pal linearizability to `Fin (n + 1)` with distinguished final
coordinate `Fin.last n`. -/
theorem isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fin_succ
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {n : ℕ} (r : Fin (n + 1) → ℕ) (a : Fin (n + 1) → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (Fin (n + 1) ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f (Fin.last n)})) :
    IsLinearizable f :=
  isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
    (Fin.last n) r a hr ha hirr hML

/-- Ghosh–Gupta–Pal linearizability transferred across a `K`-algebra isomorphism `e` from any
Makar–Limanov trivial `K`-algebra `A` to the monomial linear hypersurface quotient. -/
theorem isLinearizable_of_algEquiv_monomialLinearHypersurface
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {A : Type*} [CommRing A] [Algebra K A] (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (e : A ≃ₐ[K]
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀}))
    (hML : Algebra.IsMakarLimanovTrivial K A) :
    IsLinearizable f :=
  isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
    i₀ r a hr ha hirr (e.isMakarLimanovTrivial_iff.mp hML)

/-- Ghosh–Gupta–Pal linearizability transferred across an ambient `K`-algebra isomorphism
`e : P ≃ₐ[K] K[X_σ, Y, Z_0, Z_1]` sending `G` to `monomialLinearHypersurface r a f i₀`. -/
theorem isLinearizable_of_ambient_algEquiv_monomialLinearHypersurface
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {P : Type*} [CommRing P] [Algebra K P] (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    {G : P} (e : P ≃ₐ[K] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K)
    (heG : e G = monomialLinearHypersurface r a f i₀)
    (hML : Algebra.IsMakarLimanovTrivial K (P ⧸ Ideal.span {G})) :
    IsLinearizable f :=
  isLinearizable_of_algEquiv_monomialLinearHypersurface i₀ r a hr ha hirr
    (Ideal.quotientEquivAlg _ _ e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congr_arg (fun p ↦ Ideal.span {p}) heG.symm))
    hML

/-- Geometric-irreducibility coprime-linearizability elimination over a finite index type `σ`:
if `f` remains irreducible over an algebraically closed extension `L / K` and the monomial linear
hypersurface quotient is Makar–Limanov trivial over `K`, then `f` is coprime linearizable over
`K`. -/
theorem isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsCoprimeLinearizable f :=
  (isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
    i₀ r a hr ha hirr hML).isCoprimeLinearizable_of_irreducible_map hirr

/-- Specialization of geometric-irreducibility coprime-linearizability elimination to `Fin (n + 1)`
with distinguished final coordinate `Fin.last n`. -/
theorem isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fin_succ
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {n : ℕ} (r : Fin (n + 1) → ℕ) (a : Fin (n + 1) → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (hML : Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (Fin (n + 1) ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f (Fin.last n)})) :
    IsCoprimeLinearizable f :=
  isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
    (Fin.last n) r a hr ha hirr hML

/-- Geometric-irreducibility coprime-linearizability elimination transferred across a `K`-algebra
isomorphism `e` from any Makar–Limanov trivial `K`-algebra `A` to the monomial linear hypersurface
quotient. -/
theorem isCoprimeLinearizable_of_algEquiv_monomialLinearHypersurface
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {A : Type*} [CommRing A] [Algebra K A]
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    (e : A ≃ₐ[K]
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀}))
    (hML : Algebra.IsMakarLimanovTrivial K A) :
    IsCoprimeLinearizable f :=
  isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
    i₀ r a hr ha hirr (e.isMakarLimanovTrivial_iff.mp hML)

/-- Geometric-irreducibility coprime-linearizability elimination transferred across an ambient
`K`-algebra isomorphism `e : P ≃ₐ[K] K[X_σ, Y, Z_0, Z_1]` sending `G` to
`monomialLinearHypersurface r a f i₀`. -/
theorem isCoprimeLinearizable_of_ambient_algEquiv_monomialLinearHypersurface
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {P : Type*} [CommRing P] [Algebra K P]
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K L) f))
    {G : P} (e : P ≃ₐ[K] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K)
    (heG : e G = monomialLinearHypersurface r a f i₀)
    (hML : Algebra.IsMakarLimanovTrivial K (P ⧸ Ideal.span {G})) :
    IsCoprimeLinearizable f :=
  isCoprimeLinearizable_of_algEquiv_monomialLinearHypersurface i₀ r a hr ha hirr
    (Ideal.quotientEquivAlg _ _ e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congr_arg (fun p ↦ Ideal.span {p}) heG.symm))
    hML

/-- Bundled polynomial-quotient elimination: over an infinite field `K`, if `∀ i, 2 ≤ r i`,
`∀ i, a i ≠ 0`, and `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, f, i₀}) ≃_K K^{[d]}`, then `f` is
unconditionally irreducible, coprime linearizable over `K`, and satisfies
`(f, ∂_0 f, ∂_1 f) = K[Z_0, Z_1]`. -/
theorem irreducible_and_isCoprimeLinearizable_of_poly_monomialLinearHypersurface
    {d : ℕ} (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    Irreducible f ∧ IsCoprimeLinearizable f ∧ Ideal.span {f, pderiv 0 f, pderiv 1 f} = ⊤ := by
  have hirr : Irreducible f :=
    irreducible_of_isPolynomialAlgebra_quotient_monomialLinearHypersurface
      (Nat.le_trans (by decide) (hr i₀)) ha hQ
  have hirr_alg :
      Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f) :=
    irreducible_map_of_isPolynomialAlgebra_quotient_monomialLinearHypersurface
      (Nat.le_trans (by decide) (hr i₀)) ha hQ
  have hcop : IsCoprimeLinearizable f :=
    isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
      (L := AlgebraicClosure K) i₀ r a hr ha hirr_alg hQ.isMakarLimanovTrivial
  exact ⟨hirr, hcop, hcop.span_self_pderiv_eq_top⟩

/-- Unconditional coprime linearizability from polynomiality of the quotient (with no external
irreducibility assumption on `f`): over an infinite field `K`, if `∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`,
and `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, f, i₀}) ≃_K K^{[d]}`, then `f` is coprime linearizable over
`K`. -/
theorem isCoprimeLinearizable_of_isPolynomialAlgebra_monomialLinearHypersurface
    {d : ℕ} (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    IsCoprimeLinearizable f :=
  (irreducible_and_isCoprimeLinearizable_of_poly_monomialLinearHypersurface i₀ r a hr ha hQ).2.1

/-- Unconditional coprime linearizability transferred across a `K`-algebra isomorphism from a
polynomial algebra `A ≃_K K^{[d]}` to the monomial linear hypersurface quotient. -/
theorem isCoprimeLinearizable_of_algEquiv_isPolynomialAlgebra_monomialLinearHypersurface
    {A : Type*} [CommRing A] [Algebra K A] {d : ℕ}
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (e : A ≃ₐ[K]
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀}))
    (hQ : Algebra.IsPolynomialAlgebra K d A) :
    IsCoprimeLinearizable f :=
  isCoprimeLinearizable_of_isPolynomialAlgebra_monomialLinearHypersurface i₀ r a hr ha
    (hQ.of_algEquiv e)

/-- Unconditional coprime linearizability transferred across an ambient `K`-algebra isomorphism
`e : P ≃ₐ[K] K[X_σ, Y, Z_0, Z_1]` sending `G` to `monomialLinearHypersurface r a f i₀` when
`P / (G) ≃_K K^{[d]}`. -/
theorem isCoprimeLinearizable_of_ambient_isPolynomialAlgebra_monomialLinearHypersurface
    {P : Type*} [CommRing P] [Algebra K P] {d : ℕ}
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    {G : P} (e : P ≃ₐ[K] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K)
    (heG : e G = monomialLinearHypersurface r a f i₀)
    (hQ : Algebra.IsPolynomialAlgebra K d (P ⧸ Ideal.span {G})) :
    IsCoprimeLinearizable f :=
  isCoprimeLinearizable_of_algEquiv_isPolynomialAlgebra_monomialLinearHypersurface i₀ r a hr ha
    (Ideal.quotientEquivAlg _ _ e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congr_arg (fun p ↦ Ideal.span {p}) heG.symm))
    hQ

/-- Jacobian smoothness elimination: over an infinite field `K`, if `∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`,
and `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, f, i₀}) ≃_K K^{[d]}`, then `f` and its partial derivatives
generate the unit ideal `(f, ∂_0 f, ∂_1 f) = K[Z_0, Z_1]`. -/
theorem span_self_pderiv_eq_top_of_isPolynomialAlgebra_monomialLinearHypersurface
    {d : ℕ} (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀})) :
    Ideal.span {f, pderiv 0 f, pderiv 1 f} = ⊤ :=
  (irreducible_and_isCoprimeLinearizable_of_poly_monomialLinearHypersurface i₀ r a hr ha hQ).2.2

end Eliminations

/-! ### 3. Russell–Sathaye coordinate bridge and Gupta–Asanuma non-triviality contrapositives -/

section BridgeAndContrapositives

private noncomputable def polynomialFinOneEquiv (R : Type*) [CommSemiring R] :
    Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (X 0)) (aeval fun _ ↦ Polynomial.X)
    (algHom_ext fun i ↦ by fin_cases i; simp) (Polynomial.algHom_ext (by simp))

private lemma isPrime_span_of_quotient_algEquiv {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] {f : A}
    (e : (A ⧸ Ideal.span {f}) ≃ₐ[K] B) : (Ideal.span {f}).IsPrime := by
  let φ : A →ₐ[K] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ideal.span {f}))
  have hker : RingHom.ker φ.toRingHom = Ideal.span {f} := by
    ext p
    change e (Ideal.Quotient.mk (Ideal.span {f}) p) = 0 ↔ p ∈ Ideal.span {f}
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  exact RingHom.ker_isPrime φ.toRingHom

private lemma irreducible_segreNagataPoly {L : Type*} [Field L] [CharP L 2] :
    Irreducible (segreNagataPoly L) := by
  have hprime : (Ideal.span {segreNagataPoly L}).IsPrime :=
    isPrime_span_of_quotient_algEquiv (quotientSegreNagataAlgEquiv L)
  have hne : segreNagataPoly L ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (eval (![0, 1] : Fin 2 → L)) h0
    simp [segreNagataPoly_def] at hev
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

variable {K : Type u} [Field K] [Infinite K] {σ : Type*} [Fintype σ]

/-- **Russell–Sathaye + Ghosh–Gupta–Pal coordinate bridge**: over an infinite field `K` and a
field extension `L / K`, if `∀ i, 2 ≤ r i`, `∀ i, a i ≠ 0`, the monomial linear hypersurface
quotient is a polynomial algebra `K^{[d]}`, and `L[Z_0, Z_1] / (f_L) ≃_L L^{[1]}`, then `f` is a
polynomial coordinate of `K[Z_0, Z_1]`. -/
theorem isCoordinate_of_isPolynomialAlgebra_monomialLinearHypersurface_baseChange
    {L : Type*} [Field L] [Algebra K L] {d : ℕ}
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K) {f : MvPolynomial (Fin 2) K}
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0)
    (hQ : Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a f i₀}))
    (hBase : Algebra.IsPolynomialAlgebra L 1
      (MvPolynomial (Fin 2) L ⧸ Ideal.span {MvPolynomial.map (algebraMap K L) f})) :
    f.IsCoordinate :=
  (isCoprimeLinearizable_of_isPolynomialAlgebra_monomialLinearHypersurface i₀ r a hr ha
    hQ).isCoordinate_of_quotient_baseChange hBase

/-- **Cuspidal Makar–Limanov non-triviality**: over any infinite field `K` of arbitrary
characteristic, whenever `∀ i, 2 ≤ r i` and `∀ i, a i ≠ 0`, the cuspidal monomial linear
hypersurface quotient `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, Z_0^2 - Z_1^3, i₀})` is NOT Makar–Limanov
trivial over `K`. -/
theorem not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_cuspidalCubic
    (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) :
    ¬ Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a (cuspidalCubic K) i₀}) :=
  fun hML ↦ not_isLinearizable_cuspidalCubic <|
    isLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface_fintype
      (L := AlgebraicClosure K) i₀ r a hr ha
      (by simpa only [map_cuspidalCubic] using
        (irreducible_cuspidalCubic (R := AlgebraicClosure K)))
      hML

/-- **Cuspidal non-polynomiality**: over any infinite field `K` of arbitrary characteristic,
whenever `∀ i, 2 ≤ r i` and `∀ i, a i ≠ 0`, the cuspidal monomial linear hypersurface quotient
`K[X_σ, Y, Z_0, Z_1] / (G_{r, a, Z_0^2 - Z_1^3, i₀})` is NOT isomorphic to `K^{[d]}` for any
`d : ℕ`. -/
theorem not_isPolynomialAlgebra_quotient_monomialLinearHypersurface_cuspidalCubic
    {d : ℕ} (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) :
    ¬ Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a (cuspidalCubic K) i₀}) :=
  fun hQ ↦ not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_cuspidalCubic
    i₀ r a hr ha hQ.isMakarLimanovTrivial

/-- **Gupta's characteristic-2 threefold rigidity**: over any infinite field `K` of characteristic
`2`, whenever `∀ i, 2 ≤ r i` and `∀ i, a i ≠ 0`, the Segre–Nagata monomial linear hypersurface
quotient `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, Z_1^4 + Z_0^6 + Z_0, i₀})` is NOT Makar–Limanov trivial
over `K`. -/
theorem not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_segreNagataPoly
    [CharP K 2] (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) :
    ¬ Algebra.IsMakarLimanovTrivial K
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a (segreNagataPoly K) i₀}) := by
  intro hML
  have : CharP (AlgebraicClosure K) 2 := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)),
      map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective,
      CharP.cast_eq_zero_iff K 2]⟩
  have hirr : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (segreNagataPoly K)) := by
    rw [map_segreNagataPoly]
    exact irreducible_segreNagataPoly
  have hcop : IsCoprimeLinearizable (segreNagataPoly K) :=
    isCoprimeLinearizable_of_isMakarLimanovTrivial_monomialLinearHypersurface
      (L := AlgebraicClosure K) i₀ r a hr ha hirr hML
  have hBase : Algebra.IsPolynomialAlgebra K 1
      (MvPolynomial (Fin 2) K ⧸
        Ideal.span {MvPolynomial.map (algebraMap K K) (segreNagataPoly K)}) := by
    rw [map_segreNagataPoly]
    exact ⟨(quotientSegreNagataAlgEquiv K).trans (polynomialFinOneEquiv K)⟩
  exact not_isCoordinate_segreNagataPoly (hcop.isCoordinate_of_quotient_baseChange hBase)

/-- **Gupta's characteristic-2 non-polynomiality**: over any infinite field `K` of characteristic
`2`, whenever `∀ i, 2 ≤ r i` and `∀ i, a i ≠ 0`, the Segre–Nagata monomial linear hypersurface
quotient `K[X_σ, Y, Z_0, Z_1] / (G_{r, a, Z_1^4 + Z_0^6 + Z_0, i₀})` is NOT isomorphic to
`K^{[d]}` for any `d : ℕ`. -/
theorem not_isPolynomialAlgebra_quotient_monomialLinearHypersurface_segreNagataPoly
    [CharP K 2] {d : ℕ} (i₀ : σ) (r : σ → ℕ) (a : σ → Polynomial K)
    (hr : ∀ i, 2 ≤ r i) (ha : ∀ i, a i ≠ 0) :
    ¬ Algebra.IsPolynomialAlgebra K d
      (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {monomialLinearHypersurface r a (segreNagataPoly K) i₀}) :=
  fun hQ ↦ not_isMakarLimanovTrivial_quotient_monomialLinearHypersurface_segreNagataPoly
    i₀ r a hr ha hQ.isMakarLimanovTrivial

end BridgeAndContrapositives

/-! ### 4. Base-case (under standard Lean axioms) witnesses -/

section BaseCaseWitnesses

private lemma irreducible_of_isCoordinate {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}
    (hf : f.IsCoordinate) : Irreducible f := by
  obtain ⟨e⟩ := hf.nonempty_quotient_algEquiv
  have hprime : (Ideal.span {f}).IsPrime := isPrime_span_of_quotient_algEquiv e
  have hne : f ≠ 0 := by
    rcases hf with ⟨i, σ, rfl⟩
    exact fun h0 ↦ X_ne_zero i (σ.injective (h0.trans (map_zero σ).symm))
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

/-- Under standard Lean axioms, linear base-case witness over `ℚ`: for `m = 1`, `i₀ = 0`,
`r = fun _ ↦ 2`, `a = fun _ ↦ 1`, and `f = X 0`, all hypotheses and the linearizability conclusion
of Ghosh–Gupta–Pal rigidity hold unconditionally under standard Lean axioms. -/
theorem exists_ghoshGuptaPal_baseCase_linear :
    ∃ (m : ℕ) (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial ℚ)
      (f : MvPolynomial (Fin 2) ℚ),
      (∀ i, 2 ≤ r i) ∧ (∀ i, a i ≠ 0) ∧ Irreducible f ∧
      Algebra.IsMakarLimanovTrivial ℚ
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) ℚ ⧸
          Ideal.span {monomialLinearHypersurface r a f i₀}) ∧
      IsLinearizable f ∧ m = 1 ∧ f.totalDegree = 1 :=
  ⟨1, 0, fun _ ↦ 2, fun _ ↦ 1, X 0, fun _ ↦ le_rfl, fun _ ↦ one_ne_zero,
    irreducible_of_isCoordinate (isCoordinate_X 0),
    isMakarLimanovTrivial_quotient_linearHypersurface _ (isCoordinate_X 0) (X 0),
    isLinearizable_X 0, rfl, totalDegree_X 0⟩

/-- Under standard Lean axioms, nonlinear parabolic base-case witness over `ℚ`: for `m = 2`,
`i₀ = 1`, `r = ![2, 3]`, `a = ![Polynomial.X + 1, 1]`, and `f = X 1 + X 0 ^ 2`, all hypotheses
and the linearizability conclusion of Ghosh–Gupta–Pal rigidity hold unconditionally under standard
Lean axioms. -/
theorem exists_ghoshGuptaPal_baseCase_parabola :
    ∃ (m : ℕ) (i₀ : Fin m) (r : Fin m → ℕ) (a : Fin m → Polynomial ℚ)
      (f : MvPolynomial (Fin 2) ℚ),
      (∀ i, 2 ≤ r i) ∧ (∀ i, a i ≠ 0) ∧ Irreducible f ∧
      Algebra.IsMakarLimanovTrivial ℚ
        (MvPolynomial (Fin m ⊕ Unit ⊕ Fin 2) ℚ ⧸
          Ideal.span {monomialLinearHypersurface r a f i₀}) ∧
      IsLinearizable f ∧ m = 2 ∧ f.totalDegree = 2 := by
  let f : MvPolynomial (Fin 2) ℚ := X 1 + X 0 ^ 2
  have hf_coord : f.IsCoordinate :=
    isCoordinate_of_algEquiv_aeval_add_units_mul_X AlgEquiv.refl (Polynomial.X ^ 2) (1 : ℚˣ)
      (by simp [f, add_comm])
  have hdeg : f.totalDegree = 2 := by
    apply le_antisymm
    · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · rw [totalDegree_X]; decide
      · exact le_trans (totalDegree_pow (X 0) 2) (by rw [totalDegree_X])
    · have hne_single : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
        simpa using DFunLike.congr_fun h 1
      have hcoeff : f.coeff (Finsupp.single (0 : Fin 2) 2) = 1 := by
        simp [f, X_pow_eq_monomial, coeff_X, coeff_monomial, hne_single]
      have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
      simpa using hle
  refine ⟨2, 1, ![2, 3], ![Polynomial.X + 1, 1], f, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ ?_, irreducible_of_isCoordinate hf_coord,
    isMakarLimanovTrivial_quotient_linearHypersurface _ hf_coord (X 1),
    IsCoordinate.isLinearizable hf_coord, rfl, hdeg⟩
  fin_cases i
  · intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    norm_num at hev
  · exact one_ne_zero

end BaseCaseWitnesses

end MvPolynomial
