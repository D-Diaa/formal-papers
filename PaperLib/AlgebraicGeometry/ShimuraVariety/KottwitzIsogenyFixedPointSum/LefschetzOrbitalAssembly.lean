module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.MinusculeSatakeTransform
public import PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.PelIsogenyTriple

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Lefschetz Trace Formula Building Blocks: Minuscule Test Functions and Twisted Orbital Integrals

This module provides the local nonarchimedean and orbital-integral building blocks for Kottwitz's
point-counting formula on PEL Shimura varieties of Kottwitz--Harris--Taylor type:

1. **Minuscule test functions and Satake transform evaluation**: defining the minuscule spherical
   Hecke operator $\phi_r = T_\varpi^{(1)} \in \mathcal{H}(\mathrm{GL}_n(L_m), K_0; R)$ and its
   contragredient partner, and proving the explicit Satake evaluation
   $S(\phi_r)(x_0, \dots, x_{n-1}) = q^{r(n-1)/2} \sum_{i=0}^{n-1} x_i$ (and the general $e_j$
   and contragredient evaluations).
2. **Standard $\mathcal{O}_F$-lattices and Cartan--Dieudonné classification**: defining the
   standard $\mathcal{O}_F$-lattice $M_0 = \mathcal{O}_F^n \subset F^n$ and the
   $\mathrm{GL}_n(F)$-action on $\mathcal{O}_F$-submodules, proving $\mathrm{Stab}(M_0) = K_0$,
   and establishing the exact equivalence between double-coset membership
   $g \in K_0 \mathrm{diag}(\varpi^{(j)}, 1^{(n-j)}) K_0$ and the minuscule lattice sandwich
   $\varpi M_0 \subseteq g M_0 \subseteq M_0$ with $\mathrm{val}(\det g) = j$.
3. **Frobenius-twisted lattice condition and twisted orbital integrals**: showing that for an
   $\mathcal{O}_F$-preserving field automorphism $\sigma_F$, the twisted double-coset condition
   $g^{-1} \delta \sigma(g) \in K_0 \varpi^{(j)} K_0$ is equivalent to the Dieudonné lattice
   condition $\varpi M \subseteq \delta \sigma(M) \subseteq M$ on $M = g M_0$, and proving
   $\sigma$-conjugacy invariance (`rightSigmaConj`) and lattice-count evaluation of twisted
   orbital sums $\mathrm{TO}_{\delta\sigma}(\phi)$.

## Main definitions

* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.satakeParamHom`,
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.satakeParamEval`:
  evaluation of the spherical Satake algebra at Satake parameters `x : Fin n → Rˣ`.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.khtMinusculeHecke`,
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.khtContragredientHecke`:
  the $(1, n-1)$ minuscule spherical Hecke element and its contragredient.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.standardLattice`,
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.latticeAct`,
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.uniformizerSubLattice`:
  the standard $\mathcal{O}_F$-lattice in $F^n$ and its $\mathrm{GL}_n(F)$-action.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.frobLatticeMap`,
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.twistedOrbitalSum`:
  Frobenius action on lattices and finite-quotient twisted orbital sums.

## Main results

* `PaperLib...KottwitzIsogenyFixedPointSum.satakeEval_khtMinusculeHecke_pow`:
  $S(\phi_r)(x) = q^{r(n-1)/2} \sum_i x_i$.
* `PaperLib...KottwitzIsogenyFixedPointSum.latticeAct_standardLattice_eq_self_iff`:
  $\mathrm{Stab}_{\mathrm{GL}_n(F)}(M_0) = K_0$.
* `PaperLib...KottwitzIsogenyFixedPointSum.mem_doubleCoset_minusculeDiag_iff_lattice`:
  Cartan double cosets of minuscule coweights equal minuscule $\mathcal{O}_F$-lattices.
* `PaperLib...KottwitzIsogenyFixedPointSum.mem_doubleCoset_minusculeDiag_twisted_iff_lattice`:
  Dieudonné lattice characterization of $g^{-1}\delta\sigma(g) \in K_0 \varpi^{(j)} K_0$.
* `PaperLib...KottwitzIsogenyFixedPointSum.twistedOrbitalSum_rightSigmaConj`:
  invariance of twisted orbital sums under `rightSigmaConj`.

## References

* R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. Amer. Math. Soc.
  **5** (1992), no. 2, 373--444. DOI: `10.1090/s0894-0347-1992-1124982-1`.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton Univ. Press, 2001.
-/

public section

open Finset Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum

section MinusculeSatakeEvaluation

/-- Group homomorphism `Multiplicative (Fin n → ℤ) →* Rˣ` evaluating a coweight `lam` at
Satake parameters `x : Fin n → Rˣ`. -/
@[expose] def satakeParamHom {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → Rˣ) :
    Multiplicative (Fin n → ℤ) →* Rˣ where
  toFun lam := ∏ i : Fin n, x i ^ (Multiplicative.toAdd lam i)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact _root_.zpow_add (x i) (Multiplicative.toAdd a i) (Multiplicative.toAdd b i)

@[simp, grind =]
theorem satakeParamHom_apply {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → Rˣ)
    (lam : Multiplicative (Fin n → ℤ)) :
    satakeParamHom n x lam = ∏ i : Fin n, x i ^ (Multiplicative.toAdd lam i) :=
  rfl

/-- Algebra homomorphism evaluating `MonoidAlgebra R (Multiplicative (Fin n → ℤ))` at
Satake parameters `x : Fin n → Rˣ`. -/
@[expose] noncomputable def satakeParamEval {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → Rˣ) :
    MonoidAlgebra R (Multiplicative (Fin n → ℤ)) →ₐ[R] R :=
  MonoidAlgebra.lift R R (Multiplicative (Fin n → ℤ))
    ((Units.coeHom R).comp (satakeParamHom n x))

@[simp, grind =]
theorem satakeParamEval_single {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → Rˣ)
    (lam : Multiplicative (Fin n → ℤ)) (c : R) :
    satakeParamEval n x (MonoidAlgebra.single lam c) =
      c * ((satakeParamHom n x lam : Rˣ) : R) := by
  rw [satakeParamEval, MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
    Algebra.smul_def, Algebra.algebraMap_self_apply]

private lemma prod_single_ofAdd_eq (R : Type*) [CommRing R] {n : ℕ} (a : ℤ)
    (T : Finset (Fin n)) :
    T.prod (fun i : Fin n ↦
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i a)) (1 : R)) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd fun i : Fin n ↦ if i ∈ T then a else 0) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [MonoidAlgebra.one_def]; rfl
  | insert x T hx ih =>
    rw [Finset.prod_insert hx, ih, MonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext k
    by_cases hkx : k = x
    · subst hkx; simp [hx]
    · simp [hkx]

theorem satakeParamEval_elemSymmMonoid {R : Type*} [CommRing R] (n j : ℕ) (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.elemSymmMonoid R n j) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ S, (x i : R) := by
  rw [Matrix.GeneralLinearGroup.elemSymmMonoid_eq_esymm, Finset.esymm_map_val, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_single_ofAdd_eq R 1 S, satakeParamEval_single, one_mul, satakeParamHom_apply]
  have hpow : (∏ i : Fin n, x i ^ (if i ∈ S then (1 : ℤ) else 0)) = ∏ i ∈ S, x i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S),
        x i ^ (if i ∈ S then (1 : ℤ) else 0) = ∏ i ∈ S, x i := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S),
        x i ^ (if i ∈ S then (1 : ℤ) else 0) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [h1, h2, mul_one]
  change ((∏ i : Fin n, x i ^ (if i ∈ S then (1 : ℤ) else 0) : Rˣ) : R) = _
  rw [hpow]
  push_cast
  rfl

theorem satakeParamEval_elemSymmMonoid_one {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.elemSymmMonoid R n 1) =
      ∑ i : Fin n, (x i : R) := by
  rw [satakeParamEval_elemSymmMonoid, Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem satakeParamEval_elemSymmInvMonoid {R : Type*} [CommRing R] (n j : ℕ) (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.elemSymmInvMonoid R n j) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∏ i ∈ S, (((x i)⁻¹ : Rˣ) : R) := by
  rw [Matrix.GeneralLinearGroup.elemSymmInvMonoid_eq_esymm, Finset.esymm_map_val, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_single_ofAdd_eq R (-1) S, satakeParamEval_single, one_mul, satakeParamHom_apply]
  have hpow : (∏ i : Fin n, x i ^ (if i ∈ S then (-1 : ℤ) else 0)) = ∏ i ∈ S, (x i)⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ S),
        x i ^ (if i ∈ S then (-1 : ℤ) else 0) = ∏ i ∈ S, (x i)⁻¹ := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S),
        x i ^ (if i ∈ S then (-1 : ℤ) else 0) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [h1, h2, mul_one]
  change ((∏ i : Fin n, x i ^ (if i ∈ S then (-1 : ℤ) else 0) : Rˣ) : R) = _
  rw [hpow, ← Units.coeHom_apply, map_prod]
  rfl

theorem satakeParamEval_elemSymmInvMonoid_one {R : Type*} [CommRing R] (n : ℕ)
    (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.elemSymmInvMonoid R n 1) =
      ∑ i : Fin n, (((x i)⁻¹ : Rˣ) : R) := by
  rw [satakeParamEval_elemSymmInvMonoid, Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The Kottwitz--Harris--Taylor minuscule spherical Hecke test function `T_ϖ^{(1)}` for
signature `(1, n - 1)` in `𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)`. -/
@[expose] noncomputable def khtMinusculeHecke (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)) R :=
  Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := n) ϖ 1

/-- The contragredient minuscule spherical Hecke operator `(T_ϖ^{(n)})⁻¹ * T_ϖ^{(n - 1)}` for
signature `(1, n - 1)`. -/
@[expose] noncomputable def khtContragredientHecke (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)) R :=
  Matrix.GeneralLinearGroup.minusculeHeckeElemTopInv F R (n := n) ϖ *
    Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := n) ϖ (n - 1)

/-- Satake transform of `khtMinusculeHecke` in `MonoidAlgebra R (Multiplicative (Fin n → ℤ))`. -/
theorem satakeTransform_khtMinusculeHecke {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n : ℕ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    Matrix.GeneralLinearGroup.glSphericalSatakeTransform F R n sqrtQ
        (khtMinusculeHecke F R ϖ) =
      ((sqrtQ : R) ^ (n - 1)) • Matrix.GeneralLinearGroup.elemSymmMonoid R n 1 := by
  simpa [khtMinusculeHecke, one_mul] using
    Matrix.GeneralLinearGroup.satakeTransform_minusculeHeckeElem F R hϖ sqrtQ hsqrt (n := n) 1

/-- Evaluation of the Satake transform of `khtMinusculeHecke` at Satake parameters `x`. -/
theorem satakeEval_khtMinusculeHecke {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n : ℕ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F R n sqrtQ
        (khtMinusculeHecke F R ϖ)) =
      (sqrtQ : R) ^ (n - 1) * ∑ i : Fin n, (x i : R) := by
  rw [satakeTransform_khtMinusculeHecke R hϖ sqrtQ hsqrt, map_smul,
    satakeParamEval_elemSymmMonoid_one, smul_eq_mul]

/-- **Kottwitz Satake Evaluation Formula for `φ_r`** (Kottwitz 1992, §7): when the residue field
of `F = L_m` has cardinality `q^r` and `qHalf^2 = q`, the Satake transform of `khtMinusculeHecke`
evaluates at Satake parameters `x` to `q^{r(n-1)/2} (x_0 + ⋯ + x_{n-1})`. -/
theorem satakeEval_khtMinusculeHecke_pow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n r : ℕ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (qHalf : Rˣ) (q : R)
    (hqHalf : (qHalf : R) ^ 2 = q) (hq : (Nat.card 𝓀[F] : R) = q ^ r)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F R n (qHalf ^ r)
        (khtMinusculeHecke F R ϖ)) =
      (qHalf : R) ^ (r * (n - 1)) * ∑ i : Fin n, (x i : R) := by
  have hsqrt : ((qHalf ^ r : Rˣ) : R) ^ 2 = (Nat.card 𝓀[F] : R) := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm r 2, pow_mul, hqHalf, hq]
  rw [satakeEval_khtMinusculeHecke R hϖ (qHalf ^ r) hsqrt x, Units.val_pow_eq_pow_val, ← pow_mul]

/-- **Contragredient Kottwitz Satake Evaluation Formula for `φ_r^∨`**: for `1 ≤ n`, the
contragredient minuscule Hecke element evaluates at Satake parameters `x` to
`q^{r(n-1)/2} (x_0⁻¹ + ⋯ + x_{n-1}⁻¹)`. -/
theorem satakeEval_khtContragredientHecke_pow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n r : ℕ}
    (hn : 1 ≤ n) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (qHalf : Rˣ) (q : R)
    (hqHalf : (qHalf : R) ^ 2 = q) (hq : (Nat.card 𝓀[F] : R) = q ^ r)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (x : Fin n → Rˣ) :
    satakeParamEval n x (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F R n (qHalf ^ r)
        (khtContragredientHecke F R ϖ)) =
      (qHalf : R) ^ (r * (n - 1)) * ∑ i : Fin n, (((x i)⁻¹ : Rˣ) : R) := by
  have hsqrt : ((qHalf ^ r : Rˣ) : R) ^ 2 = (Nat.card 𝓀[F] : R) := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm r 2, pow_mul, hqHalf, hq]
  have hcontra :=
    (Matrix.GeneralLinearGroup.satakeTransform_contragredient_minusculeHeckeElem
      F R hn hϖ (qHalf ^ r) hsqrt).2
  rw [show khtContragredientHecke F R ϖ =
      Matrix.GeneralLinearGroup.minusculeHeckeElemTopInv F R (n := n) ϖ *
        Matrix.GeneralLinearGroup.minusculeHeckeElem F R (n := n) ϖ (n - 1) from rfl,
    hcontra, one_mul, map_smul, satakeParamEval_elemSymmInvMonoid_one, smul_eq_mul,
    Units.val_pow_eq_pow_val, ← pow_mul]

end MinusculeSatakeEvaluation

section LatticesAndCartanClassification

/-- The standard `𝒪[F]`-lattice `𝒪[F]^n` inside `Fin n → F`. -/
@[expose] def standardLattice (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Submodule (𝒪[F] : Type _) (Fin n → F) where
  carrier := {v : Fin n → F | ∀ i : Fin n, v i ∈ (𝒪[F] : Subring F)}
  add_mem' ha hb i := (𝒪[F] : Subring F).add_mem (ha i) (hb i)
  zero_mem' _ := (𝒪[F] : Subring F).zero_mem
  smul_mem' c _ hv i := (𝒪[F] : Subring F).mul_mem c.2 (hv i)

variable {F : Type*} [Field F] [ValuativeRel F]

@[grind =]
theorem mem_standardLattice_iff {n : ℕ} {v : Fin n → F} :
    v ∈ standardLattice F n ↔ ∀ i : Fin n, v i ∈ (𝒪[F] : Subring F) :=
  Iff.rfl

/-- Left action of `GL (Fin n) F` on `𝒪[F]`-submodules of `Fin n → F`. -/
@[expose] noncomputable def latticeAct {n : ℕ} (g : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    Submodule (𝒪[F] : Type _) (Fin n → F) :=
  M.map ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)).restrictScalars (𝒪[F] : Type _))

theorem mem_latticeAct_iff {n : ℕ} (g : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) (v : Fin n → F) :
    v ∈ latticeAct g M ↔ ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v) ∈ M := by
  simp only [latticeAct, Submodule.mem_map, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    exact hw
  · intro hv
    refine ⟨(↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v, hv, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem mulVec_mem_latticeAct_iff {n : ℕ} (g : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) (v : Fin n → F) :
    ((g : Matrix (Fin n) (Fin n) F) *ᵥ v) ∈ latticeAct g M ↔ v ∈ M := by
  rw [mem_latticeAct_iff, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec]

@[simp, grind =]
theorem latticeAct_one {n : ℕ} (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    latticeAct (1 : GL (Fin n) F) M = M := by
  ext v
  simp [mem_latticeAct_iff]

theorem latticeAct_mul {n : ℕ} (g₁ g₂ : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    latticeAct (g₁ * g₂) M = latticeAct g₁ (latticeAct g₂ M) := by
  ext v
  simp only [mem_latticeAct_iff, _root_.mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]

theorem latticeAct_inv_latticeAct {n : ℕ} (g : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    latticeAct g⁻¹ (latticeAct g M) = M := by
  rw [← latticeAct_mul, inv_mul_cancel, latticeAct_one]

theorem latticeAct_latticeAct_inv {n : ℕ} (g : GL (Fin n) F)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    latticeAct g (latticeAct g⁻¹ M) = M := by
  rw [← latticeAct_mul, mul_inv_cancel, latticeAct_one]

theorem latticeAct_monotone {n : ℕ} (g : GL (Fin n) F)
    {M₁ M₂ : Submodule (𝒪[F] : Type _) (Fin n → F)} (h : M₁ ≤ M₂) :
    latticeAct g M₁ ≤ latticeAct g M₂ := by
  intro v hv
  rw [mem_latticeAct_iff] at hv ⊢
  exact h hv

@[simp]
theorem latticeAct_le_latticeAct_iff {n : ℕ} (g : GL (Fin n) F)
    {M₁ M₂ : Submodule (𝒪[F] : Type _) (Fin n → F)} :
    latticeAct g M₁ ≤ latticeAct g M₂ ↔ M₁ ≤ M₂ :=
  ⟨fun h ↦ by
    simpa [latticeAct_inv_latticeAct] using latticeAct_monotone g⁻¹ h,
   latticeAct_monotone g⟩

@[simp]
theorem latticeAct_eq_latticeAct_iff {n : ℕ} (g : GL (Fin n) F)
    {M₁ M₂ : Submodule (𝒪[F] : Type _) (Fin n → F)} :
    latticeAct g M₁ = latticeAct g M₂ ↔ M₁ = M₂ :=
  ⟨fun h ↦ by
    simpa [latticeAct_inv_latticeAct] using congrArg (latticeAct g⁻¹) h,
   congrArg (latticeAct g)⟩

/-- Scaling a lattice `M` by a nonzero scalar `c : Fˣ`, realized via `scalar (Fin n) c`. -/
@[expose] noncomputable def uniformizerSubLattice {n : ℕ} (c : Fˣ)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    Submodule (𝒪[F] : Type _) (Fin n → F) :=
  latticeAct (Matrix.GeneralLinearGroup.scalar (Fin n) c) M

theorem mem_uniformizerSubLattice_iff {n : ℕ} (c : Fˣ)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) (v : Fin n → F) :
    v ∈ uniformizerSubLattice c M ↔ ((c : F)⁻¹ • v) ∈ M := by
  rw [uniformizerSubLattice, mem_latticeAct_iff]
  have hmul : (↑(Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v =
      (c : F)⁻¹ • v := by
    ext i
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      ← Units.val_inv_eq_inv_val]
  rw [hmul]

theorem latticeAct_uniformizerSubLattice {n : ℕ} (g : GL (Fin n) F) (c : Fˣ)
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    latticeAct g (uniformizerSubLattice c M) = uniformizerSubLattice c (latticeAct g M) := by
  rw [uniformizerSubLattice, uniformizerSubLattice, ← latticeAct_mul, ← latticeAct_mul]
  have hcomm : g * Matrix.GeneralLinearGroup.scalar (Fin n) c =
      Matrix.GeneralLinearGroup.scalar (Fin n) c * g := by
    ext i j
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
  rw [hcomm]

@[simp]
theorem uniformizerSubLattice_le_iff {n : ℕ} (c : Fˣ)
    {M₁ M₂ : Submodule (𝒪[F] : Type _) (Fin n → F)} :
    uniformizerSubLattice c M₁ ≤ uniformizerSubLattice c M₂ ↔ M₁ ≤ M₂ :=
  latticeAct_le_latticeAct_iff _

/-- The stabilizer in `GL (Fin n) F` of `standardLattice F n` is `integralSubgroup (Fin n) 𝒪[F]`. -/
theorem latticeAct_standardLattice_eq_self_iff {n : ℕ} (g : GL (Fin n) F) :
    latticeAct g (standardLattice F n) = standardLattice F n ↔
      g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [Matrix.GeneralLinearGroup.mem_integralSubgroup_iff]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hej : (Pi.single j (1 : F)) ∈ standardLattice F n := by
        intro k
        by_cases hkj : k = j <;> simp [hkj]
      have hmul : (g : Matrix (Fin n) (Fin n) F) *ᵥ (Pi.single j (1 : F)) ∈
          standardLattice F n := by
        rw [← h, mulVec_mem_latticeAct_iff]
        exact hej
      have hcol : ((g : Matrix (Fin n) (Fin n) F) *ᵥ Pi.single j (1 : F)) i =
          (g : Matrix (Fin n) (Fin n) F) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol]
      exact hmul i
    · have hej : (Pi.single j (1 : F)) ∈ latticeAct g (standardLattice F n) := by
        rw [h]
        intro k
        by_cases hkj : k = j <;> simp [hkj]
      rw [mem_latticeAct_iff] at hej
      have hcol : ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ Pi.single j (1 : F)) i =
          (↑g⁻¹ : Matrix (Fin n) (Fin n) F) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol]
      exact hej i
  · rintro ⟨hg, hginv⟩
    ext v
    rw [mem_latticeAct_iff, mem_standardLattice_iff, mem_standardLattice_iff]
    constructor
    · intro hv i
      have hmul :
          (g : Matrix (Fin n) (Fin n) F) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      rw [← hmul, Matrix.mulVec]
      exact sum_mem fun k _ ↦ (𝒪[F] : Subring F).mul_mem (hg i k) (hv k)
    · intro hv i
      rw [Matrix.mulVec]
      exact sum_mem fun k _ ↦ (𝒪[F] : Subring F).mul_mem (hginv i k) (hv k)

/-- Equality of two `standardLattice F n` translates `g₁ M₀ = g₂ M₀` characterizes
`g₂⁻¹ g₁ ∈ K₀`. -/
theorem latticeAct_standardLattice_eq_iff {n : ℕ} {g₁ g₂ : GL (Fin n) F} :
    latticeAct g₁ (standardLattice F n) = latticeAct g₂ (standardLattice F n) ↔
      g₂⁻¹ * g₁ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [← latticeAct_standardLattice_eq_self_iff, latticeAct_mul]
  conv_rhs => rw [← latticeAct_eq_latticeAct_iff g₂, latticeAct_latticeAct_inv]

private lemma cartanDiag_lattice_sandwich_iff
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight n) :
    (uniformizerSubLattice π (standardLattice F n) ≤
        latticeAct (Matrix.GeneralLinearGroup.cartanDiag π lam.val) (standardLattice F n) ∧
      latticeAct (Matrix.GeneralLinearGroup.cartanDiag π lam.val) (standardLattice F n) ≤
        standardLattice F n) ↔
      ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i ∧ Multiplicative.toAdd lam.val i ≤ 1 := by
  have hdet_mulVec : ∀ (v : Fin n → F) (μ : Multiplicative (Fin n → ℤ)) (i : Fin n),
      ((Matrix.GeneralLinearGroup.cartanDiag π μ : Matrix (Fin n) (Fin n) F) *ᵥ v) i =
        (π : F) ^ (Multiplicative.toAdd μ i) * v i := fun v μ i ↦ by
    rw [Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨hlow, hhigh⟩ i
    have hbasis_mem : (Pi.single i (1 : F)) ∈ standardLattice F n := fun k ↦ by
      by_cases hki : k = i <;> simp [hki]
    have h1 : (π : F) ^ (Multiplicative.toAdd lam.val i) ∈ (𝒪[F] : Subring F) := by
      have hm : ((Matrix.GeneralLinearGroup.cartanDiag π lam.val :
          Matrix (Fin n) (Fin n) F) *ᵥ Pi.single i (1 : F)) ∈ standardLattice F n := by
        apply hhigh
        rw [mulVec_mem_latticeAct_iff]
        exact hbasis_mem
      have hcoord := hm i
      rw [hdet_mulVec] at hcoord
      simpa using hcoord
    have h2 : (π : F) ^ (1 - Multiplicative.toAdd lam.val i) ∈ (𝒪[F] : Subring F) := by
      have hm : ((Matrix.GeneralLinearGroup.scalar (Fin n) π :
          Matrix (Fin n) (Fin n) F) *ᵥ Pi.single i (1 : F)) ∈
          latticeAct (Matrix.GeneralLinearGroup.cartanDiag π lam.val) (standardLattice F n) := by
        apply hlow
        rw [uniformizerSubLattice, mulVec_mem_latticeAct_iff]
        exact hbasis_mem
      rw [mem_latticeAct_iff, Matrix.GeneralLinearGroup.cartanDiag_inv,
        mem_standardLattice_iff] at hm
      have hcoord := hm i
      rw [hdet_mulVec] at hcoord
      have hs : ((Matrix.GeneralLinearGroup.scalar (Fin n) π :
          Matrix (Fin n) (Fin n) F) *ᵥ Pi.single i (1 : F)) i = (π : F) := by
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
      rw [hs, toAdd_inv, Pi.neg_apply, _root_.zpow_neg] at hcoord
      rw [_root_.zpow_sub₀ π.ne_zero, zpow_one, div_eq_mul_inv, mul_comm]
      exact hcoord
    rw [← Units.val_zpow_eq_zpow_val, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      mul_one] at h1 h2
    omega
  · intro hlam
    constructor
    · intro v hv
      rw [mem_uniformizerSubLattice_iff, mem_standardLattice_iff] at hv
      rw [mem_latticeAct_iff, Matrix.GeneralLinearGroup.cartanDiag_inv, mem_standardLattice_iff]
      intro i
      rw [hdet_mulVec, toAdd_inv, Pi.neg_apply]
      have hsub : (π : F) ^ (-Multiplicative.toAdd lam.val i) * v i =
          (π : F) ^ (1 - Multiplicative.toAdd lam.val i) * ((π : F)⁻¹ * v i) := by
        rw [_root_.zpow_sub₀ π.ne_zero, zpow_one, _root_.zpow_neg, div_eq_mul_inv]
        have hmul : (π : F) * ((π : F) ^ Multiplicative.toAdd lam.val i)⁻¹ * ((π : F)⁻¹ * v i) =
            ((π : F) * (π : F)⁻¹) * (((π : F) ^ Multiplicative.toAdd lam.val i)⁻¹ * v i) := by
          ring
        rw [hmul, mul_inv_cancel₀ π.ne_zero, one_mul]
      rw [hsub]
      refine (𝒪[F] : Subring F).mul_mem ?_ (hv i)
      rw [← Units.val_zpow_eq_zpow_val, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        mul_one]
      have := (hlam i).2
      omega
    · intro v hv
      rw [mem_latticeAct_iff, Matrix.GeneralLinearGroup.cartanDiag_inv,
        mem_standardLattice_iff] at hv
      rw [mem_standardLattice_iff]
      intro i
      have hmul : v i = (π : F) ^ (Multiplicative.toAdd lam.val i) *
          ((π : F) ^ (-Multiplicative.toAdd lam.val i) * v i) := by
        rw [← mul_assoc, ← _root_.zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]
      rw [hmul]
      refine (𝒪[F] : Subring F).mul_mem ?_ ?_
      · rw [← Units.val_zpow_eq_zpow_val, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
          mul_one]
        exact (hlam i).1
      · have hvi := hv i
        rw [hdet_mulVec, toAdd_inv, Pi.neg_apply] at hvi
        exact hvi

private lemma dominant_zero_one_sum_eq_minuscule {n j : ℕ} (hj : j ≤ n)
    (lam : HeckeCosetModule.DominantCoweight n)
    (h01 : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i ∧ Multiplicative.toAdd lam.val i ≤ 1)
    (hsum : ∑ i : Fin n, Multiplicative.toAdd lam.val i = (j : ℤ)) :
    lam.val = Matrix.GeneralLinearGroup.minusculeCoweight n j := by
  have hval : ∀ i : Fin n, Multiplicative.toAdd lam.val i = 0 ∨
      Multiplicative.toAdd lam.val i = 1 := fun i ↦ by
    have := h01 i
    omega
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd lam.val i = 1
  have hScard : S.card = j := by
    have hsum1 : ∑ i : Fin n, Multiplicative.toAdd lam.val i = (S.card : ℤ) := by
      have hpt : ∀ i : Fin n, Multiplicative.toAdd lam.val i = if i ∈ S then (1 : ℤ) else 0 := by
        intro i
        rcases hval i with hi | hi
        · simp [S, hi]
        · simp [S, hi]
      simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  have hprefix : ∀ i : Fin n, i ∈ S ↔ (i : ℕ) < j := by
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hant := lam.antitone hab
      have := h01 a
      omega
    have hcard_lt : ∀ a : Fin n, a ∉ S → j ≤ (a : ℕ) := by
      intro a ha
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (a : ℕ)) := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        exact ha (hdown a i (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hle)) hi)
      have hle := Finset.card_le_card hsub
      have hcard_filter : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (a : ℕ))).card = a.1 := by
        trans (Finset.range a.1).card
        · exact Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, Nat.lt_trans (Finset.mem_range.mp hk) a.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        · exact Finset.card_range a.1
      rw [hScard, hcard_filter] at hle
      exact hle
    intro i
    constructor
    · intro hi
      by_contra hge
      have hnot : ∀ b : Fin n, (b : ℕ) < j → b ∈ S := fun b hb ↦ by
        by_contra hbS
        have := hcard_lt b hbS
        omega
      have hdisj : insert i (Finset.univ.filter (fun b : Fin n ↦ (b : ℕ) < j)) ⊆ S := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hi
        · exact hnot b (Finset.mem_filter.mp hb').2
      have hlt_card := Finset.card_le_card hdisj
      have hni : i ∉ Finset.univ.filter (fun b : Fin n ↦ (b : ℕ) < j) := by
        simp [hge]
      have hcard_j : (Finset.univ.filter (fun b : Fin n ↦ (b : ℕ) < j)).card = j := by
        trans (Finset.range j).card
        · exact Finset.card_bij (fun b _ ↦ b.1)
            (fun b hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        · exact Finset.card_range j
      rw [Finset.card_insert_of_notMem hni, hcard_j, hScard] at hlt_card
      omega
    · intro hi
      by_contra hiS
      have := hcard_lt i hiS
      omega
  apply Multiplicative.toAdd.injective
  ext i
  rw [Matrix.GeneralLinearGroup.toAdd_minusculeCoweight_apply]
  rcases hval i with hi | hi
  · have hiS : i ∉ S := by simp [S, hi]
    have hij : ¬ ((i : ℕ) < j) := fun h ↦ hiS ((hprefix i).mpr h)
    simp [hi, hij]
  · have hiS : i ∈ S := by simp [S, hi]
    have hij : (i : ℕ) < j := (hprefix i).mp hiS
    simp [hi, hij]

private lemma toAdd_normalizedValuation_det_integral_eq_zero
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)) :
    Multiplicative.toAdd (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k)) = 0 := by
  have hk_mem := Matrix.GeneralLinearGroup.mem_integralSubgroup_iff.mp hk
  have hdetO : (Matrix.GeneralLinearGroup.det k : F) ∈ (𝒪[F] : Subring F) := by
    change (k : Matrix (Fin n) (Fin n) F).det ∈ (𝒪[F] : Subring F)
    rw [Matrix.det_apply']
    refine sum_mem fun σ _ ↦ ?_
    simpa only [zsmul_eq_mul] using
      (𝒪[F] : Subring F).zsmul_mem (prod_mem fun i _ ↦ hk_mem.1 (σ i) i) (σ.sign : ℤ)
  have hdetInvO : (((Matrix.GeneralLinearGroup.det k)⁻¹ : Fˣ) : F) ∈ (𝒪[F] : Subring F) := by
    have hinv_eq : (((Matrix.GeneralLinearGroup.det k)⁻¹ : Fˣ) : F) =
        ((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det := by
      change ((Matrix.GeneralLinearGroup.det k⁻¹ : Fˣ) : F) = _
      rfl
    rw [hinv_eq, Matrix.det_apply']
    refine sum_mem fun σ _ ↦ ?_
    simpa only [zsmul_eq_mul] using
      (𝒪[F] : Subring F).zsmul_mem (prod_mem fun i _ ↦ hk_mem.2 (σ i) i) (σ.sign : ℤ)
  have h1 : 0 ≤ Multiplicative.toAdd
      (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k)) :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hdetO
  have h2 : 0 ≤ Multiplicative.toAdd
      (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k)⁻¹) :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hdetInvO
  rw [map_inv, toAdd_inv] at h2
  change 0 ≤ -Multiplicative.toAdd
      (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k)) at h2
  omega

/-- **Cartan--Dieudonné Minuscule Lattice Classification**: for a uniformizer `ϖ : Fˣ` and `j ≤ n`,
an element `g : GL (Fin n) F` belongs to the minuscule double coset `K₀ diag(ϖ^(j), 1^(n-j)) K₀`
if and only if `M = g • M₀` satisfies `ϖ M₀ ≤ M ≤ M₀` and `val(det g) = j`. -/
theorem mem_doubleCoset_minusculeDiag_iff_lattice
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n j : ℕ} (hj : j ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (g : GL (Fin n) F) :
    g ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.minusculeDiag ϖ j : GL (Fin n) F)
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)) ↔
      uniformizerSubLattice ϖ (standardLattice F n) ≤ latticeAct g (standardLattice F n) ∧
      latticeAct g (standardLattice F n) ≤ standardLattice F n ∧
      Multiplicative.toAdd (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det g)) =
        (j : ℤ) := by
  have hdet_minuscule : Multiplicative.toAdd
      (TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.minusculeDiag (n := n) ϖ j))) =
      (j : ℤ) := by
    have hdet_prod : Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.minusculeDiag (n := n) ϖ j) =
        ∏ i : Fin n, if (i : ℕ) < j then ϖ else 1 := by
      apply Units.ext
      change (Matrix.GeneralLinearGroup.minusculeDiag (n := n) ϖ j : Matrix (Fin n) (Fin n) F).det =
        (Units.coeHom F) (∏ i : Fin n, if (i : ℕ) < j then ϖ else 1)
      rw [Matrix.GeneralLinearGroup.coe_minusculeDiag, Matrix.det_diagonal, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hdet_prod, map_prod, toAdd_prod]
    have hpt : ∀ i : Fin n,
        Multiplicative.toAdd (TauCeti.normalizedValuation F (if (i : ℕ) < j then ϖ else 1)) =
          if (i : ℕ) < j then (1 : ℤ) else 0 := fun i ↦ by
      split_ifs
      · rw [(TauCeti.isUniformizer_def ϖ).mp hϖ]; rfl
      · simp
    simp_rw [hpt, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j).card = j := by
      trans (Finset.range j).card
      · exact Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      · exact Finset.card_range j
    rw [hcard]
  have hdet_cartan : ∀ lam : HeckeCosetModule.DominantCoweight n,
      Multiplicative.toAdd (TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val))) =
      ∑ i : Fin n, Multiplicative.toAdd lam.val i := fun lam ↦ by
    have hd : Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val) =
        ∏ i : Fin n, ϖ ^ (Multiplicative.toAdd lam.val i) := by
      apply Units.ext
      change (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val : Matrix (Fin n) (Fin n) F).det =
        (Units.coeHom F) (∏ i : Fin n, ϖ ^ (Multiplicative.toAdd lam.val i))
      rw [Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.det_diagonal, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hd, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd, smul_eq_mul,
      mul_one]
  constructor
  · intro hg
    obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hk₁_stab : latticeAct k₁ (standardLattice F n) = standardLattice F n :=
      (latticeAct_standardLattice_eq_self_iff k₁).mpr hk₁
    have hk₂_stab : latticeAct k₂ (standardLattice F n) = standardLattice F n :=
      (latticeAct_standardLattice_eq_self_iff k₂).mpr hk₂
    have hact_eq : latticeAct g (standardLattice F n) =
        latticeAct k₁ (latticeAct (Matrix.GeneralLinearGroup.minusculeDiag ϖ j)
          (standardLattice F n)) := by
      rw [hmul, latticeAct_mul, latticeAct_mul, hk₂_stab]
    let lamMin : HeckeCosetModule.DominantCoweight n :=
      ⟨Matrix.GeneralLinearGroup.minusculeCoweight n j, fun a b hab ↦ by
        simp only [Matrix.GeneralLinearGroup.toAdd_minusculeCoweight_apply]
        have := Fin.mk_le_mk.mp hab
        split_ifs <;> omega⟩
    have hsand := (cartanDiag_lattice_sandwich_iff hϖ lamMin).mpr (fun i ↦ by
      simp only [lamMin, Matrix.GeneralLinearGroup.toAdd_minusculeCoweight_apply]
      split_ifs <;> omega)
    have hmin_eq : Matrix.GeneralLinearGroup.minusculeDiag (n := n) ϖ j =
        Matrix.GeneralLinearGroup.cartanDiag ϖ lamMin.val := rfl
    rw [← hmin_eq] at hsand
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [← hk₁_stab, ← latticeAct_uniformizerSubLattice]
      rw [hact_eq, latticeAct_le_latticeAct_iff]
      exact hsand.1
    · conv_rhs => rw [← hk₁_stab]
      rw [hact_eq, latticeAct_le_latticeAct_iff]
      exact hsand.2
    · rw [hmul]
      simp only [map_mul, toAdd_mul, toAdd_normalizedValuation_det_integral_eq_zero hk₁,
        toAdd_normalizedValuation_det_integral_eq_zero hk₂, hdet_minuscule, zero_add, add_zero]
  · rintro ⟨hlow, hhigh, hdetg⟩
    obtain ⟨lam, hcartan⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hϖ g
    obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := DoubleCoset.mem_doubleCoset.mp hcartan
    have hk₁_stab : latticeAct k₁ (standardLattice F n) = standardLattice F n :=
      (latticeAct_standardLattice_eq_self_iff k₁).mpr hk₁
    have hk₂_stab : latticeAct k₂ (standardLattice F n) = standardLattice F n :=
      (latticeAct_standardLattice_eq_self_iff k₂).mpr hk₂
    have hact_eq : latticeAct g (standardLattice F n) =
        latticeAct k₁ (latticeAct (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val)
          (standardLattice F n)) := by
      rw [hmul, latticeAct_mul, latticeAct_mul, hk₂_stab]
    rw [hact_eq] at hlow hhigh
    have hlow' : uniformizerSubLattice ϖ (standardLattice F n) ≤
        latticeAct (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val) (standardLattice F n) := by
      rw [← latticeAct_le_latticeAct_iff k₁, latticeAct_uniformizerSubLattice, hk₁_stab]
      exact hlow
    have hhigh' : latticeAct (Matrix.GeneralLinearGroup.cartanDiag ϖ lam.val)
        (standardLattice F n) ≤ standardLattice F n := by
      rw [← latticeAct_le_latticeAct_iff k₁, hk₁_stab]
      exact hhigh
    have h01 := (cartanDiag_lattice_sandwich_iff hϖ lam).mp ⟨hlow', hhigh'⟩
    have hsum : ∑ i : Fin n, Multiplicative.toAdd lam.val i = (j : ℤ) := by
      rw [← hdet_cartan lam, ← hdetg, hmul]
      simp only [map_mul, toAdd_mul, toAdd_normalizedValuation_det_integral_eq_zero hk₁,
        toAdd_normalizedValuation_det_integral_eq_zero hk₂, zero_add, add_zero]
    have hlam_eq := dominant_zero_one_sum_eq_minuscule hj lam h01 hsum
    rw [Matrix.GeneralLinearGroup.minusculeDiag_def, ← hlam_eq]
    exact hcartan

end LatticesAndCartanClassification

section FrobeniusAndTwistedOrbital

/-- Group automorphism of `GL (Fin n) F` induced entrywise by `σF : F ≃+* F`. -/
@[expose] def ringEquivMapGL {F : Type*} [Field F] {n : ℕ} (σF : F ≃+* F) :
    GL (Fin n) F ≃* GL (Fin n) F :=
  Units.mapEquiv (RingEquiv.mapMatrix σF).toMulEquiv

@[simp, grind =]
theorem ringEquivMapGL_apply_val {F : Type*} [Field F] {n : ℕ} (σF : F ≃+* F)
    (g : GL (Fin n) F) (i j : Fin n) :
    ((ringEquivMapGL σF g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      σF ((g : Matrix (Fin n) (Fin n) F) i j) :=
  rfl

@[simp, grind =]
theorem ringEquivMapGL_symm {F : Type*} [Field F] {n : ℕ} (σF : F ≃+* F) :
    (ringEquivMapGL (n := n) σF).symm = ringEquivMapGL σF.symm :=
  rfl

section ValuativeFrobenius

variable {F : Type*} [Field F] [ValuativeRel F]

theorem ringEquivMapGL_mem_integralSubgroup_iff {n : ℕ} (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (g : GL (Fin n) F) :
    ringEquivMapGL σF g ∈
        Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F) ↔
      g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  simp only [Matrix.GeneralLinearGroup.mem_integralSubgroup_iff]
  constructor
  · rintro ⟨hg, hginv⟩
    refine ⟨fun i j ↦ (hσO _).mp (hg i j), fun i j ↦ ?_⟩
    have hinv := hginv i j
    change σF ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) i j) ∈ (𝒪[F] : Subring F) at hinv
    exact (hσO _).mp hinv
  · rintro ⟨hg, hginv⟩
    refine ⟨fun i j ↦ (hσO _).mpr (hg i j), fun i j ↦ ?_⟩
    change σF ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) i j) ∈ (𝒪[F] : Subring F)
    exact (hσO _).mpr (hginv i j)

/-- Image of an `𝒪[F]`-lattice `M ⊂ F^n` under entrywise application of an `𝒪[F]`-preserving
field automorphism `σF : F ≃+* F`. -/
@[expose] def frobLatticeMap {n : ℕ} (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    Submodule (𝒪[F] : Type _) (Fin n → F) where
  carrier := {w : Fin n → F | (fun i ↦ σF.symm (w i)) ∈ M}
  add_mem' {a b} ha hb := by
    change (fun i ↦ σF.symm (a i + b i)) ∈ M
    have hsum : (fun i ↦ σF.symm (a i + b i)) =
        (fun i ↦ σF.symm (a i)) + (fun i ↦ σF.symm (b i)) := by
      ext i; exact map_add σF.symm (a i) (b i)
    rw [hsum]
    exact M.add_mem ha hb
  zero_mem' := by
    change (fun _ ↦ σF.symm 0) ∈ M
    have hz : (fun _ : Fin n ↦ σF.symm 0) = 0 := by ext _; exact map_zero σF.symm
    rw [hz]
    exact M.zero_mem
  smul_mem' c x hx := by
    change (fun i ↦ σF.symm ((c : F) * x i)) ∈ M
    have hc : σF.symm (c : F) ∈ (𝒪[F] : Subring F) := by
      rw [← hσO (σF.symm (c : F)), σF.apply_symm_apply]
      exact c.2
    have hsmul : (fun i ↦ σF.symm ((c : F) * x i)) =
        (⟨σF.symm (c : F), hc⟩ : (𝒪[F] : Type _)) • (fun i ↦ σF.symm (x i)) := by
      ext i
      exact map_mul σF.symm (c : F) (x i)
    rw [hsmul]
    exact M.smul_mem _ hx

@[simp, grind =]
theorem mem_frobLatticeMap_iff {n : ℕ} (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (M : Submodule (𝒪[F] : Type _) (Fin n → F)) (w : Fin n → F) :
    w ∈ frobLatticeMap σF hσO M ↔ (fun i ↦ σF.symm (w i)) ∈ M :=
  Iff.rfl

theorem frobLatticeMap_standardLattice {n : ℕ} (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F)) :
    frobLatticeMap σF hσO (standardLattice F n) = standardLattice F n := by
  ext w
  rw [mem_frobLatticeMap_iff, mem_standardLattice_iff, mem_standardLattice_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← hσO (σF.symm (w i)), σF.apply_symm_apply]

theorem frobLatticeMap_latticeAct {n : ℕ} (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (g : GL (Fin n) F) (M : Submodule (𝒪[F] : Type _) (Fin n → F)) :
    frobLatticeMap σF hσO (latticeAct g M) =
      latticeAct (ringEquivMapGL σF g) (frobLatticeMap σF hσO M) := by
  ext w
  rw [mem_frobLatticeMap_iff, mem_latticeAct_iff, mem_latticeAct_iff, mem_frobLatticeMap_iff]
  have heq : (fun i ↦ σF.symm (((↑(ringEquivMapGL σF g)⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ w) i)) =
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ fun i ↦ σF.symm (w i)) := by
    ext i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    congr 1
    change σF.symm (((ringEquivMapGL σF g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) = _
    rw [ringEquivMapGL_apply_val, σF.symm_apply_apply]
  rw [heq]

/-- **Dieudonné Lattice Criterion for Twisted Double Cosets**: for `j ≤ n`, uniformizer `ϖ`,
`𝒪[F]`-preserving field automorphism `σF`, and `δ, g : GL (Fin n) F` with `M = g • M₀` and
`M' = δ • σ(M)`, `g⁻¹ δ σ(g) ∈ K₀ diag(ϖ^(j), 1^(n-j)) K₀` iff `ϖ M ≤ M' ≤ M` and
`val(det(g⁻¹ δ σ(g))) = j`. -/
theorem mem_doubleCoset_minusculeDiag_twisted_iff_lattice
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n j : ℕ} (hj : j ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (δ g : GL (Fin n) F) :
    g⁻¹ * δ * ringEquivMapGL σF g ∈
        DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.minusculeDiag ϖ j : GL (Fin n) F)
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)) ↔
      uniformizerSubLattice ϖ (latticeAct g (standardLattice F n)) ≤
        latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ∧
      latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ≤
        latticeAct g (standardLattice F n) ∧
      Multiplicative.toAdd (TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det (g⁻¹ * δ * ringEquivMapGL σF g))) = (j : ℤ) := by
  rw [mem_doubleCoset_minusculeDiag_iff_lattice hj hϖ]
  have hprod : g * (g⁻¹ * δ * ringEquivMapGL σF g) = δ * ringEquivMapGL σF g := by group
  have hM1 : uniformizerSubLattice ϖ (standardLattice F n) ≤
      latticeAct (g⁻¹ * δ * ringEquivMapGL σF g) (standardLattice F n) ↔
      uniformizerSubLattice ϖ (latticeAct g (standardLattice F n)) ≤
        latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) := by
    rw [← latticeAct_le_latticeAct_iff g, ← latticeAct_uniformizerSubLattice,
      ← latticeAct_mul, hprod, latticeAct_mul, frobLatticeMap_latticeAct,
      frobLatticeMap_standardLattice]
  have hM2 : latticeAct (g⁻¹ * δ * ringEquivMapGL σF g) (standardLattice F n) ≤
      standardLattice F n ↔
      latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ≤
        latticeAct g (standardLattice F n) := by
    rw [← latticeAct_le_latticeAct_iff g, ← latticeAct_mul, hprod, latticeAct_mul,
      frobLatticeMap_latticeAct, frobLatticeMap_standardLattice]
  rw [hM1, hM2]

end ValuativeFrobenius

/-- Finite-quotient twisted orbital sum `∑ x ∈ Y, w x * φ (x⁻¹ * δ * σ x)` for a group
endomorphism `σ : G →* G` and test function `φ : G → R`. -/
@[expose] def twistedOrbitalSum {G R : Type*} [Group G] [AddCommMonoid R] [Mul R]
    (σ : G →* G) (φ : G → R) (Y : Finset G) (w : G → R) (δ : G) : R :=
  ∑ x ∈ Y, w x * φ (x⁻¹ * δ * σ x)

theorem twistedOrbitalSum_def {G R : Type*} [Group G] [AddCommMonoid R] [Mul R]
    (σ : G →* G) (φ : G → R) (Y : Finset G) (w : G → R) (δ : G) :
    twistedOrbitalSum σ φ Y w δ = ∑ x ∈ Y, w x * φ (x⁻¹ * δ * σ x) :=
  rfl

/-- **Right `σ`-conjugacy invariance of twisted orbital sums**: replacing `δ` by
`rightSigmaConj σ k δ = k⁻¹ * δ * σ k` and translating the domain `Y` by `x ↦ k⁻¹ * x` leaves the
twisted orbital sum invariant. -/
theorem twistedOrbitalSum_rightSigmaConj {G R : Type*} [Group G] [DecidableEq G]
    [AddCommMonoid R] [Mul R] (σ : G →* G) (φ : G → R) (Y : Finset G) (w : G → R) (k δ : G) :
    twistedOrbitalSum σ φ (Y.image (fun x ↦ k⁻¹ * x)) (fun y ↦ w (k * y))
        (rightSigmaConj σ k δ) =
      twistedOrbitalSum σ φ Y w δ := by
  unfold twistedOrbitalSum
  rw [Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change w (k * (k⁻¹ * x)) * φ (rightSigmaConj σ (k⁻¹ * x) (rightSigmaConj σ k δ)) =
    w x * φ (rightSigmaConj σ x δ)
  rw [mul_inv_cancel_left, ← rightSigmaConj_mul, mul_inv_cancel_left]

/-- Lattice-counting evaluation of `twistedOrbitalSum` when `φ` is the indicator of the minuscule
double coset `K₀ diag(ϖ^(j), 1^(n-j)) K₀` over a finite set `S` of representatives. -/
theorem twistedOrbitalSum_minusculeIndicator_eq_card {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n j : ℕ} (hj : j ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (σF : F ≃+* F)
    (hσO : ∀ x : F, σF x ∈ (𝒪[F] : Subring F) ↔ x ∈ (𝒪[F] : Subring F))
    (R : Type*) [CommSemiring R] (S : Finset (GL (Fin n) F)) (δ : GL (Fin n) F) :
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F)
    let _ : DecidablePred (· ∈ DoubleCoset.doubleCoset
      (Matrix.GeneralLinearGroup.minusculeDiag ϖ j : GL (Fin n) F) (K₀ : Set (GL (Fin n) F)) K₀) :=
      Classical.decPred _
    let _ : DecidablePred (fun g : GL (Fin n) F ↦
      uniformizerSubLattice ϖ (latticeAct g (standardLattice F n)) ≤
        latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ∧
      latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ≤
        latticeAct g (standardLattice F n) ∧
      Multiplicative.toAdd (TauCeti.normalizedValuation F
        (Matrix.GeneralLinearGroup.det (g⁻¹ * δ * ringEquivMapGL σF g))) = (j : ℤ)) :=
      Classical.decPred _
    twistedOrbitalSum (ringEquivMapGL σF).toMonoidHom
      (fun x ↦ if x ∈ DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.minusculeDiag ϖ j : GL (Fin n) F)
        (K₀ : Set (GL (Fin n) F)) K₀ then (1 : R) else 0)
      S (fun _ ↦ (1 : R)) δ =
      ((S.filter fun g ↦
        uniformizerSubLattice ϖ (latticeAct g (standardLattice F n)) ≤
          latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ∧
        latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ≤
          latticeAct g (standardLattice F n) ∧
        Multiplicative.toAdd (TauCeti.normalizedValuation F
          (Matrix.GeneralLinearGroup.det
            (g⁻¹ * δ * ringEquivMapGL σF g))) = (j : ℤ)).card : R) := by
  classical
  simp only [twistedOrbitalSum]
  have hfilt : ∀ g : GL (Fin n) F,
      (1 : R) * (if g⁻¹ * δ * (ringEquivMapGL σF).toMonoidHom g ∈
          DoubleCoset.doubleCoset
            (Matrix.GeneralLinearGroup.minusculeDiag ϖ j : GL (Fin n) F)
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F) :
              Set (GL (Fin n) F))
            (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) (𝒪[F] : Subring F))
        then (1 : R) else 0) =
      (if uniformizerSubLattice ϖ (latticeAct g (standardLattice F n)) ≤
            latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ∧
          latticeAct δ (frobLatticeMap σF hσO (latticeAct g (standardLattice F n))) ≤
            latticeAct g (standardLattice F n) ∧
          Multiplicative.toAdd (TauCeti.normalizedValuation F
            (Matrix.GeneralLinearGroup.det (g⁻¹ * δ * ringEquivMapGL σF g))) = (j : ℤ)
        then (1 : R) else 0) := fun g ↦ by
    rw [one_mul]
    congr 1
    exact propext (mem_doubleCoset_minusculeDiag_twisted_iff_lattice hj hϖ σF hσO δ g)
  rw [Finset.sum_congr rfl fun g _ ↦ hfilt g]
  convert Finset.sum_boole (R := R) _ S

end FrobeniusAndTwistedOrbital

section NonVacuityExamples

/- Non-vacuity witness on `GL_3(ℚ_[5])`: minuscule lattice sandwich
`5 M₀ ≤ diag(5,1,1) M₀ ≤ M₀` with determinant valuation `1`, and a `twistedOrbitalSum` count
of `1`. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ : ℚ_[5]ˣ := Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])
    let _ : DecidablePred (· ∈ DoubleCoset.doubleCoset
      (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1 : GL (Fin 3) ℚ_[5])
      (K₀ : Set (GL (Fin 3) ℚ_[5])) K₀) :=
      Classical.decPred _
    let M₁ := latticeAct (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1)
      (standardLattice ℚ_[5] 3)
    uniformizerSubLattice ϖ (standardLattice ℚ_[5] 3) ≤ M₁ ∧
      M₁ ≤ standardLattice ℚ_[5] 3 ∧
      Multiplicative.toAdd (TauCeti.normalizedValuation ℚ_[5]
        (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1))) =
        (1 : ℤ) ∧
      twistedOrbitalSum (MonoidHom.id (GL (Fin 3) ℚ_[5]))
        (fun x ↦ if x ∈ DoubleCoset.doubleCoset
          (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1 : GL (Fin 3) ℚ_[5])
          (K₀ : Set (GL (Fin 3) ℚ_[5])) K₀
          then (1 : ℚ) else 0)
        {1} (fun _ ↦ (1 : ℚ))
        (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1) = 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ϖ : ℚ_[5]ˣ := Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
  have hϖ : TauCeti.IsUniformizer ℚ_[5] ϖ := TauCeti.Padic.isUniformizer_natCast_self (p := 5)
  have hmem : Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1 ∈
      DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1 : GL (Fin 3) ℚ_[5])
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]) :
          Set (GL (Fin 3) ℚ_[5]))
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
    DoubleCoset.mem_doubleCoset_self _ _ _
  have hlat := (mem_doubleCoset_minusculeDiag_iff_lattice (n := 3) (j := 1) (by omega) hϖ
    (Matrix.GeneralLinearGroup.minusculeDiag (n := 3) ϖ 1)).mp hmem
  refine ⟨hlat.1, hlat.2.1, hlat.2.2, ?_⟩
  rw [twistedOrbitalSum, Finset.sum_singleton, inv_one, one_mul, MonoidHom.id_apply, mul_one,
    one_mul]
  convert ite_eq_left_iff.mpr fun h ↦ absurd hmem h

/- Explicit Satake evaluation witness for `(n = 3, q = 5, r = 2)` over `ℝ` (`qHalf = √5`),
verifying `satakeParamEval 3 x (S(φ_2)) = 25 * (x 0 + x 1 + x 2)`. -/
example {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (hq : (Nat.card 𝓀[F] : ℝ) = (5 : ℝ) ^ 2) (x : Fin 3 → ℝˣ) :
    let qHalf : ℝˣ := Units.mk0 (Real.sqrt 5) (by positivity)
    satakeParamEval 3 x (Matrix.GeneralLinearGroup.glSphericalSatakeTransform F ℝ 3
        (qHalf ^ 2) (khtMinusculeHecke F ℝ (n := 3) ϖ)) =
      (25 : ℝ) * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) := by
  let qHalf : ℝˣ := Units.mk0 (Real.sqrt 5) (by positivity)
  have hqHalf : (qHalf : ℝ) ^ 2 = 5 := by
    change (Real.sqrt 5) ^ 2 = 5
    norm_num
  have h := satakeEval_khtMinusculeHecke_pow ℝ (n := 3) (r := 2) hϖ qHalf 5 hqHalf hq x
  have hpow : (qHalf : ℝ) ^ (2 * (3 - 1)) = 25 := by
    calc (qHalf : ℝ) ^ (2 * (3 - 1))
        = ((qHalf : ℝ) ^ 2) ^ 2 := by ring
      _ = (5 : ℝ) ^ 2 := by rw [hqHalf]
      _ = 25 := by norm_num
  rw [hpow, Fin.sum_univ_three] at h
  simpa [add_assoc] using h

end NonVacuityExamples

end PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum
