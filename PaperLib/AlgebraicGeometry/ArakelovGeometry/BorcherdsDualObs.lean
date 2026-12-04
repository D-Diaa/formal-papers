module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Tactic

/-!
# Borcherds Principal-Part Obstruction Criterion and Serre-Dual Modularity

In *The Gross-Kohnen-Zagier theorem in higher dimensions* (Duke Math. J. **97** (1999), no. 2,
219--233, Theorem 3.1), R. E. Borcherds proved an exact Serre-duality criterion characterizing
when a formal series $\sum_{m \ge 0} \sum_{\gamma \in D} c(m, \gamma)\,q^m\,\mathfrak{e}_\gamma$
with coefficients in an arbitrary vector space $A$ over a field $K$ (such as $\mathrm{CH}^k(X)_K$
or $\widehat{\mathrm{CH}}^1(\mathcal{X})_K$ on an orthogonal Shimura variety) lies in
$M_k(\rho_L^*) \otimes_K A$: this holds if and only if every weakly holomorphic principal part
$P = \sum_{m \ge 0} P_m q^{-m} \in \mathrm{pp}(M_{2-k}^!(\rho_L))$ satisfies
$\sum_{m \ge 0} \sum_{\gamma \in D} P_m(\gamma)\,c(m, \gamma) = 0$ in $A$.

This module develops Borcherds's obstruction theory over an arbitrary field `K`, finite
discriminant coset index `D`, and arbitrary (possibly infinite-dimensional) `K`-vector space `A`:

1. **Coset pairings and finitely-supported principal-part obstructions**: `stdCosetPair`,
   `dualCosetPair`, bilateral nondegeneracy `IsNondegenPair`, `PrincipalPart`, `FormalVecQSeries`,
   `pairedScalarRes`, `borcherdsScalarRes`, `borcherdsVecObs`, truncation invariance, and exact
   commutation with `φ : Module.Dual K A` (`apply_borcherdsVecObs`).
2. **Truncated double-orthogonal duality and weak-star closure**: `truncDualEquiv`,
   `finrank_add_truncAnnihilator`, `truncAnnihilator_idem`, positive Sturm bounds
   (`exists_hasSturmBound_of_finDim`), biorthogonal principal parts (`exists_biorthogonal_parts`),
   and unconditional double-annihilator closure `seriesAnnihilator (fullPrincipalAnnihilator M) = M`
   (`seriesAnnihilator_full_eq`, `isExactBorcherdsDual_canonical`).
3. **Borcherds's Theorem 3.1, tensor equivalence, and reconstruction**: `modularTensorSubmodule`,
   `modularTensorEquiv`, `mem_modularTensorSubmodule_iff_dual`, `eq_sum_pureVecQSeries_obs`,
   `borcherds_thm_3_1_iff`, `borcherds_modularity_iff_obstruction_zero`, and `specialCycleSeries`.
4. **Closed finite-field realizations and sharpness counterexamples**: closed `0`-binder
   `BorcherdsDualSpace` realizations `dualSpaceMod11` (`ZMod 11`, `D = ZMod 2`) and
   `dualSpaceMod13` (`ZMod 13`, `D = ZMod 3`), modularity and coefficient extraction in
   `Fin 2 → ZMod 11` and `Fin 2 → ZMod 13`, and four sharpness counterexamples.

## Main declarations

* `stdCosetPair`, `dualCosetPair`, `borcherdsScalarRes`, `borcherdsVecObs`,
  `apply_borcherdsVecObs`: coset pairings, residue obstructions, and dual commutation.
* `truncAnnihilator`, `finrank_add_truncAnnihilator`, `truncAnnihilator_idem`: truncated
  orthogonal complement, dimension formula, and double-annihilator duality.
* `BorcherdsDualSpace`, `IsExactBorcherdsDual`, `fullPrincipalAnnihilator`,
  `seriesAnnihilator_full_eq`, `isExactBorcherdsDual_canonical`: Serre-dual space datum and
  unconditional weak-star closure of finite-dimensional modular subspaces.
* `modularTensorSubmodule`, `modularTensorEquiv`, `mem_modularTensorSubmodule_iff_dual`,
  `eq_sum_pureVecQSeries_obs`, `borcherds_thm_3_1_iff`,
  `borcherds_modularity_iff_obstruction_zero`, `specialCycleSeries_modular_iff`: tensor
  equivalence, reconstruction, Borcherds's Theorem 3.1, and special-cycle modularity.
* `dualSpaceMod11`, `dualSpaceMod13`, `sharpness_single_obs_nonmodular`,
  `sharpness_strict_subannihilator`, `sharpness_bounded_trunc_tail`,
  `sharpness_cusp_sturm_zero`: finite-field realizations and sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.BorcherdsDualObs

/-! ### 1. Finite Discriminant Coset Pairings and Exact Principal-Part Obstructions -/

section CosetPairings

/-- Bilateral nondegeneracy of a `K`-bilinear pairing on `D → K`. -/
def IsNondegenPair {K D : Type*} [Field K] (pair : (D → K) →ₗ[K] (D → K) →ₗ[K] K) : Prop :=
  (∀ u : D → K, (∀ v : D → K, pair u v = 0) → u = 0) ∧
    (∀ v : D → K, (∀ u : D → K, pair u v = 0) → v = 0)

/-- Standard dot bilinear pairing on finite coset functions `D → K`. -/
def stdCosetPair (K D : Type*) [Field K] [Fintype D] : (D → K) →ₗ[K] (D → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ ∑ γ : D, u γ * v γ)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[scoped simp]
theorem stdCosetPair_apply {K D : Type*} [Field K] [Fintype D] (u v : D → K) :
    stdCosetPair K D u v = ∑ γ : D, u γ * v γ := rfl

/-- Symmetry of the standard coset pairing `stdCosetPair`. -/
theorem stdCosetPair_symm {K D : Type*} [Field K] [Fintype D] (u v : D → K) :
    stdCosetPair K D u v = stdCosetPair K D v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left evaluation of `stdCosetPair` against a single basis vector `Pi.single γ c`. -/
theorem stdCosetPair_single_left {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (γ : D) (c : K) (v : D → K) : stdCosetPair K D (Pi.single γ c) v = c * v γ := by
  rw [stdCosetPair_apply, Finset.sum_eq_single γ]
  · simp only [Pi.single_eq_same]
  · exact fun δ _ hδ ↦ by simp only [Pi.single_eq_of_ne hδ, zero_mul]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ γ))

/-- Right evaluation of `stdCosetPair` against a single basis vector `Pi.single γ c`. -/
theorem stdCosetPair_single_right {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (u : D → K) (γ : D) (c : K) : stdCosetPair K D u (Pi.single γ c) = u γ * c := by
  rw [stdCosetPair_symm, stdCosetPair_single_left, mul_comm]

/-- The standard coset pairing `stdCosetPair K D` is bilaterally nondegenerate. -/
theorem isNondegenPair_stdCosetPair (K D : Type*) [Field K] [Fintype D] :
    IsNondegenPair (stdCosetPair K D) := by
  classical
  refine ⟨fun u hu ↦ funext fun γ ↦ ?_, fun v hv ↦ funext fun γ ↦ ?_⟩
  · simpa only [stdCosetPair_single_right, mul_one, Pi.zero_apply] using hu (Pi.single γ 1)
  · simpa only [stdCosetPair_single_left, one_mul, Pi.zero_apply] using hv (Pi.single γ 1)

/-- Involution-twisted coset pairing on `D → K` sending `(u, v)` to `∑ γ : D, u γ * v (invD γ)`. -/
def dualCosetPair (K : Type*) {D : Type*} [Field K] [Fintype D] (invD : D → D) :
    (D → K) →ₗ[K] (D → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ ∑ γ : D, u γ * v (invD γ))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[scoped simp]
theorem dualCosetPair_apply {K D : Type*} [Field K] [Fintype D] (invD : D → D) (u v : D → K) :
    dualCosetPair K invD u v = ∑ γ : D, u γ * v (invD γ) := rfl

/-- At the identity map `id : D → D`, `dualCosetPair` specializes to `stdCosetPair`. -/
theorem dualCosetPair_id_eq_std (K D : Type*) [Field K] [Fintype D] :
    dualCosetPair K (id : D → D) = stdCosetPair K D := LinearMap.ext₂ fun _ _ ↦ rfl

/-- Left evaluation of `dualCosetPair` on a coset basis vector `Pi.single γ c`. -/
theorem dualCosetPair_single_left {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (invD : D → D) (γ : D) (c : K) (v : D → K) :
    dualCosetPair K invD (Pi.single γ c) v = c * v (invD γ) := by
  rw [dualCosetPair_apply, Finset.sum_eq_single γ]
  · simp only [Pi.single_eq_same]
  · exact fun δ _ hδ ↦ by simp only [Pi.single_eq_of_ne hδ, zero_mul]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ γ))

/-- Symmetry of `dualCosetPair K invD` when `invD : D → D` is an involution. -/
theorem dualCosetPair_symm_of_involutive {K D : Type*} [Field K] [Fintype D] {invD : D → D}
    (hInv : Function.Involutive invD) (u v : D → K) :
    dualCosetPair K invD u v = dualCosetPair K invD v u := by
  simp only [dualCosetPair_apply, ← Equiv.sum_comp hInv.toPerm (fun γ ↦ u γ * v (invD γ))]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  change u (invD γ) * v (invD (invD γ)) = v γ * u (invD γ)
  rw [hInv γ, mul_comm]

/-- Right evaluation of `dualCosetPair` against `Pi.single δ c` when `invD` is involutive. -/
theorem dualCosetPair_single_right {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    {invD : D → D} (hInv : Function.Involutive invD) (u : D → K) (δ : D) (c : K) :
    dualCosetPair K invD u (Pi.single δ c) = u (invD δ) * c := by
  rw [dualCosetPair_symm_of_involutive hInv, dualCosetPair_single_left, mul_comm]

/-- When `invD : D → D` is an involution, `dualCosetPair K invD` is bilaterally nondegenerate. -/
theorem isNondegenPair_dualCosetPair {K D : Type*} [Field K] [Fintype D]
    {invD : D → D} (hInv : Function.Involutive invD) :
    IsNondegenPair (dualCosetPair K invD) := by
  classical
  refine ⟨fun u hu ↦ funext fun γ ↦ ?_, fun v hv ↦ funext fun δ ↦ ?_⟩
  · simpa only [dualCosetPair_single_right hInv, hInv γ, mul_one, Pi.zero_apply] using
      hu (Pi.single (invD γ) 1)
  · simpa only [dualCosetPair_single_left, hInv δ, one_mul, Pi.zero_apply] using
      hv (Pi.single (invD δ) 1)

end CosetPairings

section PrincipalPartObstruction

/-- Finitely-supported principal part $\sum_{m \ge 0} P_m q^{-m}$, represented as `ℕ →₀ (D → K)`. -/
def PrincipalPart (D K : Type*) [Field K] : Type _ := ℕ →₀ (D → K)

/-- Formal holomorphic vector-valued $q$-series `ℕ → D → A`. -/
def FormalVecQSeries (D A : Type*) : Type _ := ℕ → D → A

/-- Scoped additive group structure on `PrincipalPart D K`. -/
noncomputable scoped instance instGroupPrincipal {D K : Type*} [Field K] :
    AddCommGroup (PrincipalPart D K) := inferInstanceAs (AddCommGroup (ℕ →₀ (D → K)))
/-- Scoped `K`-module structure on `PrincipalPart D K`. -/
noncomputable scoped instance instModulePrincipal {D K : Type*} [Field K] :
    Module K (PrincipalPart D K) := inferInstanceAs (Module K (ℕ →₀ (D → K)))
/-- Scoped additive group structure on `FormalVecQSeries D A`. -/
scoped instance instGroupSeries {D A : Type*} [AddCommGroup A] :
    AddCommGroup (FormalVecQSeries D A) := inferInstanceAs (AddCommGroup (ℕ → D → A))
/-- Scoped `K`-module structure on `FormalVecQSeries D A`. -/
scoped instance instModuleSeries {K D A : Type*} [Field K] [AddCommGroup A] [Module K A] :
    Module K (FormalVecQSeries D A) := inferInstanceAs (Module K (ℕ → D → A))

/-- Canonical `K`-linear equivalence identifying `PrincipalPart D K` with `ℕ →₀ (D → K)`. -/
noncomputable def principalEquiv (D K : Type*) [Field K] :
    PrincipalPart D K ≃ₗ[K] (ℕ →₀ (D → K)) := LinearEquiv.refl K (ℕ →₀ (D → K))
/-- Canonical `K`-linear equivalence identifying `FormalVecQSeries D A` with `ℕ → D → A`. -/
def seriesEquiv (K D A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    FormalVecQSeries D A ≃ₗ[K] (ℕ → D → A) := LinearEquiv.refl K (ℕ → D → A)

@[scoped simp]
theorem principalEquiv_symm_zero (D K : Type*) [Field K] :
    (principalEquiv D K).symm 0 = (0 : PrincipalPart D K) := rfl
@[scoped simp]
theorem seriesEquiv_symm_zero (K D A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    (seriesEquiv K D A).symm 0 = (0 : FormalVecQSeries D A) := rfl

/-- Elementary monomial principal part $x\,q^{-m}\,\mathfrak{e}_\gamma$ at `(m, γ)`. -/
noncomputable def monomialPart {K D : Type*} [Field K] [DecidableEq D]
    (m : ℕ) (γ : D) (x : K) : ℕ →₀ (D → K) := Finsupp.single m (Pi.single γ x)

/-- Scalar residue pairing associated with an arbitrary coset bilinear map `pair`. -/
noncomputable def pairedScalarRes {K D : Type*} [Field K]
    (pair : (D → K) →ₗ[K] (D → K) →ₗ[K] K) : (ℕ →₀ (D → K)) →ₗ[K] (ℕ → D → K) →ₗ[K] K :=
  Finsupp.lsum K fun m ↦
    { toFun := fun v ↦ (pair v).comp (LinearMap.proj m)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp only [map_add, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.proj_apply]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp only [map_smul, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, RingHom.id_apply] }

@[scoped simp]
theorem pairedScalarRes_apply {K D : Type*} [Field K]
    (pair : (D → K) →ₗ[K] (D → K) →ₗ[K] K) (P : ℕ →₀ (D → K)) (g : ℕ → D → K) :
    pairedScalarRes pair P g = P.sum (fun m v ↦ pair v (g m)) := by
  simp only [pairedScalarRes, Finsupp.lsum_apply]
  rw [Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- Standard scalar Borcherds constant-term residue pairing on `(ℕ →₀ (D → K)) × (ℕ → D → K)`. -/
noncomputable def borcherdsScalarRes (K D : Type*) [Field K] [Fintype D] :
    (ℕ →₀ (D → K)) →ₗ[K] (ℕ → D → K) →ₗ[K] K := pairedScalarRes (stdCosetPair K D)

@[scoped simp]
theorem borcherdsScalarRes_apply {K D : Type*} [Field K] [Fintype D]
    (P : ℕ →₀ (D → K)) (g : ℕ → D → K) :
    borcherdsScalarRes K D P g = P.sum (fun m v ↦ ∑ γ : D, v γ * g m γ) := by
  rw [borcherdsScalarRes, pairedScalarRes_apply]
  rfl

@[scoped simp]
theorem borcherdsScalarRes_single {K D : Type*} [Field K] [Fintype D]
    (m : ℕ) (v : D → K) (g : ℕ → D → K) :
    borcherdsScalarRes K D (Finsupp.single m v) g = ∑ γ : D, v γ * g m γ := by
  rw [borcherdsScalarRes_apply, Finsupp.sum_single_index]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

@[scoped simp]
theorem borcherdsScalarRes_monomialPart {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (m : ℕ) (γ : D) (x : K) (g : ℕ → D → K) :
    borcherdsScalarRes K D (monomialPart m γ x) g = x * g m γ := by
  rw [monomialPart, borcherdsScalarRes_single, ← stdCosetPair_apply, stdCosetPair_single_left]

/-- Vector-valued Borcherds principal-part obstruction pairing valued in `A`. -/
noncomputable def borcherdsVecObs (K D A : Type*) [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] : (ℕ →₀ (D → K)) →ₗ[K] (ℕ → D → A) →ₗ[K] A :=
  Finsupp.lsum K fun m ↦
    { toFun := fun v ↦
        { toFun := fun c ↦ ∑ γ : D, v γ • c m γ
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }

@[scoped simp]
theorem borcherdsVecObs_apply {K D A : Type*} [Field K] [Fintype D] [AddCommGroup A] [Module K A]
    (P : ℕ →₀ (D → K)) (c : ℕ → D → A) :
    borcherdsVecObs K D A P c = P.sum (fun m v ↦ ∑ γ : D, v γ • c m γ) := by
  simp only [borcherdsVecObs, Finsupp.lsum_apply]
  rw [Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  rfl

@[scoped simp]
theorem borcherdsVecObs_single {K D A : Type*} [Field K] [Fintype D] [AddCommGroup A] [Module K A]
    (m : ℕ) (v : D → K) (c : ℕ → D → A) :
    borcherdsVecObs K D A (Finsupp.single m v) c = ∑ γ : D, v γ • c m γ := by
  rw [borcherdsVecObs_apply, Finsupp.sum_single_index]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

@[scoped simp]
theorem borcherdsVecObs_monomialPart {K D A : Type*} [Field K] [Fintype D] [DecidableEq D]
    [AddCommGroup A] [Module K A] (m : ℕ) (γ : D) (x : K) (c : ℕ → D → A) :
    borcherdsVecObs K D A (monomialPart m γ x) c = x • c m γ := by
  rw [monomialPart, borcherdsVecObs_single, Finset.sum_eq_single γ]
  · simp only [Pi.single_eq_same]
  · exact fun δ _ hδ ↦ by simp only [Pi.single_eq_of_ne hδ, zero_smul]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ γ))

/-- When `A = K`, `borcherdsVecObs K D K` coincides identically with `borcherdsScalarRes K D`. -/
theorem borcherdsVecObs_scalar_eq {K D : Type*} [Field K] [Fintype D]
    (P : ℕ →₀ (D → K)) (g : ℕ → D → K) :
    borcherdsVecObs K D K P g = borcherdsScalarRes K D P g := by
  simp only [borcherdsVecObs_apply, borcherdsScalarRes_apply, smul_eq_mul]

/-- Finite-range expansion of `borcherdsVecObs K D A P c` whenever `P.support` lies in
`{0, ..., B}`. -/
theorem borcherdsVecObs_eq_sum_range {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] {P : ℕ →₀ (D → K)} {B : ℕ}
    (hSupp : ∀ m ∈ P.support, m ≤ B) (c : ℕ → D → A) :
    borcherdsVecObs K D A P c = ∑ m ∈ Finset.range (B + 1), ∑ γ : D, P m γ • c m γ := by
  rw [borcherdsVecObs_apply]
  refine Finsupp.sum_of_support_subset P (fun m hm ↦ ?_) _ (fun _ _ ↦ ?_)
  · have hmle := hSupp m hm
    exact Finset.mem_range.mpr (by omega)
  · simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Truncation invariance of `borcherdsVecObs`: if `P` has polar order at most `B` and `c₁, c₂`
agree up to `q^B`, their Borcherds obstructions against `P` coincide. -/
theorem borcherdsVecObs_congr_trunc {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] {P : ℕ →₀ (D → K)} {B : ℕ}
    (hSupp : ∀ m ∈ P.support, m ≤ B) {c₁ c₂ : ℕ → D → A} (hEq : ∀ m ≤ B, c₁ m = c₂ m) :
    borcherdsVecObs K D A P c₁ = borcherdsVecObs K D A P c₂ := by
  rw [borcherdsVecObs_eq_sum_range hSupp c₁, borcherdsVecObs_eq_sum_range hSupp c₂]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [hEq m (by omega)]

/-- Exact commutation of `borcherdsVecObs` with every linear functional `φ : Module.Dual K A`. -/
theorem apply_borcherdsVecObs {K D A : Type*} [Field K] [Fintype D] [AddCommGroup A] [Module K A]
    (φ : Module.Dual K A) (P : ℕ →₀ (D → K)) (c : ℕ → D → A) :
    φ (borcherdsVecObs K D A P c) = borcherdsScalarRes K D P (fun m γ ↦ φ (c m γ)) := by
  rw [borcherdsVecObs_apply, borcherdsScalarRes_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_smul, smul_eq_mul]

/-- Dual-separation vanishing criterion: `borcherdsVecObs K D A P c = 0` in `A` if and only if the
scalar residue vanishes on `fun m γ => φ (c m γ)` for every `φ : Module.Dual K A`. -/
theorem borcherdsVecObs_eq_zero_iff_dual {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] (P : ℕ →₀ (D → K)) (c : ℕ → D → A) :
    borcherdsVecObs K D A P c = 0 ↔
      ∀ φ : Module.Dual K A, borcherdsScalarRes K D P (fun m γ ↦ φ (c m γ)) = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff K (borcherdsVecObs K D A P c)]
  exact forall_congr' fun φ ↦ by rw [apply_borcherdsVecObs]

end PrincipalPartObstruction

/-! ### 2. Truncated Double-Orthogonal Duality and Weak-Star Closure of Modular Subspaces -/

section TruncatedDuality

/-- Nondegenerate symmetric `K`-bilinear pairing on `Fin (B + 1) → D → K`. -/
def truncPair (K D : Type*) [Field K] [Fintype D] (B : ℕ) :
    (Fin (B + 1) → D → K) →ₗ[K] (Fin (B + 1) → D → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ ∑ m : Fin (B + 1), ∑ γ : D, u m γ * v m γ)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

@[scoped simp]
theorem truncPair_apply {K D : Type*} [Field K] [Fintype D] (B : ℕ)
    (u v : Fin (B + 1) → D → K) :
    truncPair K D B u v = ∑ m : Fin (B + 1), ∑ γ : D, u m γ * v m γ := rfl

/-- Symmetry of the truncated pairing `truncPair`. -/
theorem truncPair_symm {K D : Type*} [Field K] [Fintype D] (B : ℕ)
    (u v : Fin (B + 1) → D → K) : truncPair K D B u v = truncPair K D B v u := by
  rw [truncPair_apply, truncPair_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem truncPair_single_right {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (B : ℕ) (u : Fin (B + 1) → D → K) (m : Fin (B + 1)) (γ : D) :
    truncPair K D B u (Pi.single m (Pi.single γ 1)) = u m γ := by
  rw [truncPair_apply, Finset.sum_eq_single m]
  · rw [Pi.single_eq_same, Finset.sum_eq_single γ]
    · rw [Pi.single_eq_same, mul_one]
    · exact fun δ _ hδ ↦ by rw [Pi.single_eq_of_ne hδ, mul_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ γ))
  · intro n _ hn
    rw [Pi.single_eq_of_ne hn]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ m))

private theorem trunc_basis_decomp {K D : Type*} [Field K] [Fintype D] [DecidableEq D] (B : ℕ)
    (v : Fin (B + 1) → D → K) :
    v = ∑ m : Fin (B + 1), ∑ γ : D, v m γ • Pi.single m (Pi.single γ (1 : K)) := by
  ext m₀ γ₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single m₀]
  · rw [Finset.sum_eq_single γ₀]
    · simp only [Pi.single_eq_same, mul_one]
    · intro δ _ hδ
      have hEval : (Pi.single m₀ (Pi.single δ (1 : K)) : Fin (B + 1) → D → K) m₀ γ₀ = 0 := by
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hδ)]
      rw [hEval, mul_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ γ₀))
  · exact fun m _ hm ↦ Finset.sum_eq_zero fun γ _ ↦ by
      rw [Pi.single_eq_of_ne (Ne.symm hm), Pi.zero_apply, mul_zero]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ m₀))

/-- Explicit self-duality linear equivalence on `Fin (B + 1) → D → K` via `truncPair`. -/
def truncDualEquiv (K D : Type*) [Field K] [Fintype D] [DecidableEq D] (B : ℕ) :
    (Fin (B + 1) → D → K) ≃ₗ[K] Module.Dual K (Fin (B + 1) → D → K) :=
  { truncPair K D B with
    invFun := fun φ m γ ↦ φ (Pi.single m (Pi.single γ 1))
    left_inv := fun u ↦ by
      ext m γ
      exact truncPair_single_right B u m γ
    right_inv := fun φ ↦ LinearMap.ext fun v ↦ by
      change truncPair K D B (fun m γ ↦ φ (Pi.single m (Pi.single γ 1))) v = φ v
      rw [truncPair_apply]
      conv_rhs => rw [trunc_basis_decomp B v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm] }

@[scoped simp]
theorem truncDualEquiv_symm_apply {K D : Type*} [Field K] [Fintype D] [DecidableEq D] (B : ℕ)
    (φ : Module.Dual K (Fin (B + 1) → D → K)) (m : Fin (B + 1)) (γ : D) :
    (truncDualEquiv K D B).symm φ m γ = φ (Pi.single m (Pi.single γ 1)) := rfl

/-- Orthogonal annihilator of `W ≤ (Fin (B + 1) → D → K)` under `truncPair K D B`. -/
def truncAnnihilator {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    (W : Submodule K (Fin (B + 1) → D → K)) : Submodule K (Fin (B + 1) → D → K) :=
  W.dualAnnihilator.comap (truncPair K D B)

@[scoped simp]
theorem mem_truncAnnihilator_iff {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    (W : Submodule K (Fin (B + 1) → D → K)) (u : Fin (B + 1) → D → K) :
    u ∈ truncAnnihilator W ↔ ∀ w ∈ W, truncPair K D B u w = 0 := by
  rw [truncAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator]

/-- Antitonicity of `truncAnnihilator`: larger subspaces have smaller orthogonal complements. -/
theorem truncAnnihilator_anti {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    {W₁ W₂ : Submodule K (Fin (B + 1) → D → K)} (hW : W₁ ≤ W₂) :
    truncAnnihilator W₂ ≤ truncAnnihilator W₁ := by
  intro u hu
  rw [mem_truncAnnihilator_iff] at hu ⊢
  exact fun w hw ↦ hu w (hW hw)

/-- Explicit dimension formula for `truncAnnihilator W`:
`Module.finrank K W + Module.finrank K (truncAnnihilator W) = (B + 1) * Fintype.card D`. -/
theorem finrank_add_truncAnnihilator {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    (W : Submodule K (Fin (B + 1) → D → K)) :
    Module.finrank K W + Module.finrank K (truncAnnihilator W) = (B + 1) * Fintype.card D := by
  classical
  let eSymm := (truncDualEquiv K D B).symm
  have hEq : truncAnnihilator W = W.dualAnnihilator.map eSymm.toLinearMap := by
    ext u
    simp only [mem_truncAnnihilator_iff, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hu ↦ ⟨truncDualEquiv K D B u, ?_, (truncDualEquiv K D B).symm_apply_apply u⟩, ?_⟩
    · rw [Submodule.mem_dualAnnihilator]
      exact hu
    · rintro ⟨φ, hφ, rfl⟩ w hw
      rw [Submodule.mem_dualAnnihilator] at hφ
      have hApp : truncPair K D B (eSymm φ) w = φ w := by
        have h1 : truncDualEquiv K D B (eSymm φ) = φ := (truncDualEquiv K D B).apply_symm_apply φ
        exact LinearMap.congr_fun h1 w
      rw [hApp]
      exact hφ w hw
  have hRankAnn : Module.finrank K (truncAnnihilator W) = Module.finrank K W.dualAnnihilator := by
    rw [hEq]
    exact LinearEquiv.finrank_map_eq eSymm W.dualAnnihilator
  rw [hRankAnn, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_pi]

/-- Finite-dimensional double-annihilator theorem on `Fin (B + 1) → D → K`:
`truncAnnihilator (truncAnnihilator W) = W`. -/
theorem truncAnnihilator_idem {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    (W : Submodule K (Fin (B + 1) → D → K)) :
    truncAnnihilator (truncAnnihilator W) = W := by
  have hLe : W ≤ truncAnnihilator (truncAnnihilator W) := fun w hw ↦ by
    rw [mem_truncAnnihilator_iff]
    intro u hu
    rw [truncPair_symm]
    exact (mem_truncAnnihilator_iff W u).mp hu w hw
  have hDim₁ := finrank_add_truncAnnihilator W
  have hDim₂ := finrank_add_truncAnnihilator (truncAnnihilator W)
  have hEqRank :
      Module.finrank K W = Module.finrank K (truncAnnihilator (truncAnnihilator W)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hLe hEqRank).symm

end TruncatedDuality

section SturmAndDualSpace

/-- Linear projection truncating a formal series `g : ℕ → D → M` to `Fin (B + 1) → D → M`. -/
def truncSeries (K D M : Type*) [Field K] [AddCommGroup M] [Module K M] (B : ℕ) :
    (ℕ → D → M) →ₗ[K] (Fin (B + 1) → D → M) :=
  { toFun := fun g m γ ↦ g m.val γ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[scoped simp]
theorem truncSeries_apply {K D M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (B : ℕ) (g : ℕ → D → M) (m : Fin (B + 1)) (γ : D) :
    truncSeries K D M B g m γ = g m.val γ := rfl

/-- Linear lift embedding `u : Fin (B + 1) → D → K` as a principal part up to order `B`. -/
noncomputable def liftTruncPart (K D : Type*) [Field K] (B : ℕ) :
    (Fin (B + 1) → D → K) →ₗ[K] (ℕ →₀ (D → K)) where
  toFun u := ∑ m : Fin (B + 1), Finsupp.single m.val (u m)
  map_add' _ _ := by simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, RingHom.id_apply, Finsupp.smul_single,
    Finset.smul_sum]

/-- Support bound: every index in `(liftTruncPart K D B u).support` is at most `B`. -/
theorem support_liftTruncPart_le {K D : Type*} [Field K] {B : ℕ}
    (u : Fin (B + 1) → D → K) {m : ℕ} (hm : m ∈ (liftTruncPart K D B u).support) : m ≤ B := by
  by_contra hGt
  apply Finsupp.mem_support_iff.mp hm
  let ev : (ℕ →₀ (D → K)) →+ (D → K) :=
    { toFun := fun P ↦ P m, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  change ev (∑ n : Fin (B + 1), Finsupp.single n.val (u n)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnLt : n.val < B + 1 := n.isLt
  exact Finsupp.single_eq_of_ne (by omega)

/-- Pairing `liftTruncPart K D B u` against `g` via `borcherdsScalarRes` agrees with `truncPair`. -/
theorem borcherdsScalarRes_liftTruncPart {K D : Type*} [Field K] [Fintype D] {B : ℕ}
    (u : Fin (B + 1) → D → K) (g : ℕ → D → K) :
    borcherdsScalarRes K D (liftTruncPart K D B u) g =
      truncPair K D B u (truncSeries K D K B g) := by
  change (borcherdsScalarRes K D (∑ m : Fin (B + 1), Finsupp.single m.val (u m))) g = _
  rw [map_sum, LinearMap.sum_apply, truncPair_apply]
  exact Finset.sum_congr rfl fun m _ ↦ borcherdsScalarRes_single m (u m) g

/-- Sturm injectivity predicate: `B ≥ 1` and every `g ∈ M` vanishing up to order `B` is `0`. -/
def HasSturmBound {K D : Type*} [Field K] (M : Submodule K (ℕ → D → K)) (B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ g ∈ M, truncSeries K D K B g = 0 → g = 0

/-- Monotonicity of `HasSturmBound` in the truncation order `B`. -/
theorem hasSturmBound_mono {K D : Type*} [Field K] {M : Submodule K (ℕ → D → K)} {B B' : ℕ}
    (hS : HasSturmBound M B) (hLe : B ≤ B') : HasSturmBound M B' := by
  refine ⟨le_trans hS.1 hLe, fun g hg hZero ↦ hS.2 g hg ?_⟩
  ext m γ
  have hmLt : m.val < B + 1 := m.isLt
  exact congr_fun (congr_fun hZero ⟨m.val, by omega⟩) γ

private theorem truncSeries_comp_subtype_inj {K D : Type*} [Field K]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) :
    Function.Injective ((truncSeries K D K B).comp M.subtype) := fun x y hxy ↦
  Subtype.ext (sub_eq_zero.mp (hS.2 (x.1 - y.1) (M.sub_mem x.2 y.2) (by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy)))

/-- Every Sturm-bounded subspace `M ≤ (ℕ → D → K)` is finite-dimensional over `K`. -/
theorem finiteDimensional_of_hasSturmBound {K D : Type*} [Field K] [Finite D]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) :
    FiniteDimensional K ↥M :=
  FiniteDimensional.of_injective _ (truncSeries_comp_subtype_inj hS)

/-- Explicit Sturm dimension upper bound: `Module.finrank K ↥M ≤ (B + 1) * Fintype.card D`. -/
theorem finrank_le_of_hasSturmBound {K D : Type*} [Field K] [Fintype D]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) :
    Module.finrank K ↥M ≤ (B + 1) * Fintype.card D := by
  have hBound := LinearMap.finrank_le_finrank_of_injective (truncSeries_comp_subtype_inj hS)
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_pi] at hBound

private def evalCoeff (K D : Type*) [Field K] (m : ℕ) (γ : D) : (ℕ → D → K) →ₗ[K] K :=
  { toFun := fun g ↦ g m γ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem hasSturmBound_of_finrank_aux {K D : Type*} [Field K] :
    ∀ (r : ℕ) (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M],
      Module.finrank K ↥M ≤ r → ∃ B : ℕ, HasSturmBound M B
  | 0, M, _, hr => ⟨1, le_rfl, fun g hg _ ↦ by
      have hBot : M = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
      rwa [hBot, Submodule.mem_bot] at hg⟩
  | r + 1, M, _, hr => by
      by_cases hBot : M = ⊥
      · exact ⟨1, le_rfl, fun g hg _ ↦ by rwa [hBot, Submodule.mem_bot] at hg⟩
      · obtain ⟨g₀, hg₀M, hg₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
        have hExCoeff : ∃ m₀ : ℕ, ∃ γ₀ : D, g₀ m₀ γ₀ ≠ 0 := by
          by_contra hAllZero
          push Not at hAllZero
          exact hg₀Ne (funext fun m ↦ funext fun γ ↦ hAllZero m γ)
        rcases hExCoeff with ⟨m₀, γ₀, hg₀Coeff⟩
        let M' : Submodule K (ℕ → D → K) := M ⊓ LinearMap.ker (evalCoeff K D m₀ γ₀)
        have hLt : M' < M := lt_of_le_of_ne inf_le_left fun hEq ↦ hg₀Coeff (hEq ▸ hg₀M).2
        have hFinM' : FiniteDimensional K ↥M' :=
          FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
            (Submodule.inclusion_injective inf_le_left)
        have hRankLt : Module.finrank K ↥M' < Module.finrank K ↥M :=
          Submodule.finrank_lt_finrank_of_lt hLt
        obtain ⟨B', hSB'⟩ := @hasSturmBound_of_finrank_aux K D _ r M' hFinM' (by omega)
        refine ⟨max B' (m₀ + 1), le_trans (by omega) (le_max_right B' (m₀ + 1)), fun g hg hTr ↦ ?_⟩
        have hgCoeff : g m₀ γ₀ = 0 := congr_fun (congr_fun hTr ⟨m₀, by omega⟩) γ₀
        refine hSB'.2 g ⟨hg, hgCoeff⟩ (funext fun n ↦ funext fun δ ↦ ?_)
        have hb : B' ≤ max B' (m₀ + 1) := le_max_left B' (m₀ + 1)
        exact congr_fun (congr_fun hTr ⟨n.val, by omega⟩) δ

/-- Every finite-dimensional subspace `M ≤ (ℕ → D → K)` admits a positive Sturm bound `B ≥ 1`. -/
theorem exists_hasSturmBound_of_finDim {K D : Type*} [Field K]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M] : ∃ B : ℕ, HasSturmBound M B :=
  hasSturmBound_of_finrank_aux (Module.finrank K ↥M) M le_rfl

/-- Every linear functional `ℓ : Module.Dual K ↥M` on a Sturm-bounded subspace `M` is represented
by `borcherdsScalarRes` against a principal part supported in `{0, ..., B}`. -/
theorem exists_principalPart_representing_dual {K D : Type*} [Field K] [Fintype D]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) (ℓ : Module.Dual K ↥M) :
    ∃ u : Fin (B + 1) → D → K,
      ∀ g : ↥M, borcherdsScalarRes K D (liftTruncPart K D B u) g.1 = ℓ g := by
  classical
  let e : ↥M →ₗ[K] (Fin (B + 1) → D → K) := (truncSeries K D K B).comp M.subtype
  have hKer : LinearMap.ker e = ⊥ := LinearMap.ker_eq_bot.mpr (truncSeries_comp_subtype_inj hS)
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective hKer
  let Φ : Module.Dual K (Fin (B + 1) → D → K) := ℓ.comp r
  refine ⟨(truncDualEquiv K D B).symm Φ, fun g ↦ ?_⟩
  rw [borcherdsScalarRes_liftTruncPart]
  change truncPair K D B ((truncDualEquiv K D B).symm Φ) (e g) = ℓ g
  have hApp : truncPair K D B ((truncDualEquiv K D B).symm Φ) (e g) = Φ (e g) :=
    LinearMap.congr_fun ((truncDualEquiv K D B).apply_symm_apply Φ) (e g)
  rw [hApp]
  exact congr_arg ℓ (LinearMap.congr_fun hr g)

/-- Existence of biorthogonal finitely-supported principal parts for any finite basis of `↥M`. -/
theorem exists_biorthogonal_parts {K D ι : Type*} [Field K] [Fintype D] [DecidableEq ι]
    {M : Submodule K (ℕ → D → K)} [FiniteDimensional K ↥M] (b : Module.Basis ι K ↥M) :
    ∃ ξ : ι → (ℕ →₀ (D → K)),
      ∀ i j : ι, borcherdsScalarRes K D (ξ i) (b j).1 = if i = j then 1 else 0 := by
  obtain ⟨B, hS⟩ := exists_hasSturmBound_of_finDim M
  have hEach : ∀ i : ι, ∃ P : ℕ →₀ (D → K),
      ∀ j : ι, borcherdsScalarRes K D P (b j).1 = if i = j then 1 else 0 := fun i ↦ by
    obtain ⟨u, hu⟩ := exists_principalPart_representing_dual hS (b.coord i)
    refine ⟨liftTruncPart K D B u, fun j ↦ ?_⟩
    rw [hu (b j), Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
  choose ξ hξ using hEach
  exact ⟨ξ, hξ⟩

/-- Full principal-part orthogonal annihilator of a subspace `M ≤ (ℕ → D → K)`. -/
noncomputable def fullPrincipalAnnihilator {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) : Submodule K (ℕ →₀ (D → K)) :=
  ⨅ g ∈ M, LinearMap.ker ((borcherdsScalarRes K D).flip g)

@[scoped simp]
theorem mem_fullPrincipalAnnihilator_iff {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) (P : ℕ →₀ (D → K)) :
    P ∈ fullPrincipalAnnihilator M ↔ ∀ g ∈ M, borcherdsScalarRes K D P g = 0 := by
  simp only [fullPrincipalAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]

/-- Formal-series orthogonal annihilator of a principal-part subspace `W ≤ (ℕ →₀ (D → K))`. -/
noncomputable def seriesAnnihilator {K D : Type*} [Field K] [Fintype D]
    (W : Submodule K (ℕ →₀ (D → K))) : Submodule K (ℕ → D → K) :=
  ⨅ P ∈ W, LinearMap.ker (borcherdsScalarRes K D P)

@[scoped simp]
theorem mem_seriesAnnihilator_iff {K D : Type*} [Field K] [Fintype D]
    (W : Submodule K (ℕ →₀ (D → K))) (g : ℕ → D → K) :
    g ∈ seriesAnnihilator W ↔ ∀ P ∈ W, borcherdsScalarRes K D P g = 0 := by
  simp only [seriesAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Antitonicity of `seriesAnnihilator`: shrinking the principal-part space enlarges its
annihilator. -/
theorem seriesAnnihilator_anti {K D : Type*} [Field K] [Fintype D]
    {W₁ W₂ : Submodule K (ℕ →₀ (D → K))} (hW : W₁ ≤ W₂) :
    seriesAnnihilator W₂ ≤ seriesAnnihilator W₁ := by
  intro g hg
  rw [mem_seriesAnnihilator_iff] at hg ⊢
  exact fun P hP ↦ hg P (hW hP)

/-- Exact double-annihilator theorem on `ℕ → D → K` for any Sturm-bounded subspace `M`:
`seriesAnnihilator (fullPrincipalAnnihilator M) = M`. -/
theorem seriesAnnihilator_sturm_eq {K D : Type*} [Field K] [Fintype D]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) :
    seriesAnnihilator (fullPrincipalAnnihilator M) = M := by
  classical
  apply le_antisymm
  · intro h hh
    rw [mem_seriesAnnihilator_iff] at hh
    let W : Submodule K (Fin (B + 1) → D → K) := M.map (truncSeries K D K B)
    have hTruncMem : truncSeries K D K B h ∈ truncAnnihilator (truncAnnihilator W) := by
      rw [mem_truncAnnihilator_iff]
      intro u hu
      rw [truncPair_symm]
      have hLiftMem : liftTruncPart K D B u ∈ fullPrincipalAnnihilator M := by
        rw [mem_fullPrincipalAnnihilator_iff]
        intro g hg
        rw [borcherdsScalarRes_liftTruncPart]
        exact (mem_truncAnnihilator_iff W u).mp hu (truncSeries K D K B g) ⟨g, hg, rfl⟩
      rw [← borcherdsScalarRes_liftTruncPart]
      exact hh (liftTruncPart K D B u) hLiftMem
    rw [truncAnnihilator_idem] at hTruncMem
    rcases hTruncMem with ⟨g₀, hg₀M, hg₀Trunc⟩
    have hDiffZero : h - g₀ = 0 := by
      ext m γ
      simp only [Pi.sub_apply, Pi.zero_apply]
      obtain ⟨u, hu⟩ :=
        exists_principalPart_representing_dual hS ((evalCoeff K D m γ).comp M.subtype)
      let P : ℕ →₀ (D → K) := monomialPart m γ 1 - liftTruncPart K D B u
      have hPMem : P ∈ fullPrincipalAnnihilator M := by
        rw [mem_fullPrincipalAnnihilator_iff]
        intro g hg
        rw [map_sub, LinearMap.sub_apply, borcherdsScalarRes_monomialPart, one_mul, hu ⟨g, hg⟩]
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, evalCoeff, LinearMap.coe_mk,
          AddHom.coe_mk, sub_self]
      have hdAnn : borcherdsScalarRes K D P (h - g₀) = 0 := by
        rw [(borcherdsScalarRes K D P).map_sub, hh P hPMem,
          (mem_fullPrincipalAnnihilator_iff M P).mp hPMem g₀ hg₀M, sub_self]
      change borcherdsScalarRes K D (monomialPart m γ 1 - liftTruncPart K D B u)
        (h - g₀) = 0 at hdAnn
      rw [(borcherdsScalarRes K D).map_sub, LinearMap.sub_apply, borcherdsScalarRes_monomialPart,
        one_mul, borcherdsScalarRes_liftTruncPart] at hdAnn
      have hTruncDiff : truncSeries K D K B (h - g₀) = 0 := by rw [map_sub, hg₀Trunc, sub_self]
      rw [hTruncDiff, map_zero, sub_zero, Pi.sub_apply] at hdAnn
      exact hdAnn
    exact sub_eq_zero.mp hDiffZero ▸ hg₀M
  · intro g hg
    rw [mem_seriesAnnihilator_iff]
    exact fun P hP ↦ (mem_fullPrincipalAnnihilator_iff M P).mp hP g hg

/-- Unconditional weak-star closure theorem on `ℕ → D → K`: every finite-dimensional subspace
`M ≤ (ℕ → D → K)` equals `seriesAnnihilator (fullPrincipalAnnihilator M)`. -/
theorem seriesAnnihilator_full_eq {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M] :
    seriesAnnihilator (fullPrincipalAnnihilator M) = M := by
  obtain ⟨B, hS⟩ := exists_hasSturmBound_of_finDim M
  exact seriesAnnihilator_sturm_eq hS

/-- Data of a Borcherds Serre-dual modular space over a field `K` and finite discriminant coset
index `D`, packaging `holoSpace`, `sturmBound`, and `weaklyHoloPP`. -/
structure BorcherdsDualSpace (K D : Type*) [Field K] where
  /-- Subspace of holomorphic modular-form formal $q$-expansions $M_k(\rho_L^*)$. -/
  holoSpace : Submodule K (ℕ → D → K)
  /-- Positive Sturm injectivity bound for `holoSpace`. -/
  sturmBound : ℕ
  /-- Subspace of weakly holomorphic principal parts $\mathrm{pp}(M_{2-k}^!(\rho_L))$. -/
  weaklyHoloPP : Submodule K (ℕ →₀ (D → K))

/-- Serre / Mittag-Leffler exactness predicate for `S : BorcherdsDualSpace K D`. -/
def IsExactBorcherdsDual {K D : Type*} [Field K] [Fintype D]
    (S : BorcherdsDualSpace K D) : Prop :=
  HasSturmBound S.holoSpace S.sturmBound ∧
    ∀ g : ℕ → D → K, g ∈ S.holoSpace ↔ ∀ P ∈ S.weaklyHoloPP, borcherdsScalarRes K D P g = 0

/-- Canonical `BorcherdsDualSpace` attached to any Sturm-bounded subspace `M ≤ (ℕ → D → K)` via
`fullPrincipalAnnihilator M`. -/
noncomputable def canonicalDualSpace {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) (B : ℕ) : BorcherdsDualSpace K D :=
  { holoSpace := M, sturmBound := B, weaklyHoloPP := fullPrincipalAnnihilator M }

@[scoped simp]
theorem canonicalDualSpace_holoSpace {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) (B : ℕ) : (canonicalDualSpace M B).holoSpace = M := rfl
@[scoped simp]
theorem canonicalDualSpace_sturmBound {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) (B : ℕ) : (canonicalDualSpace M B).sturmBound = B := rfl
@[scoped simp]
theorem canonicalDualSpace_weaklyHoloPP {K D : Type*} [Field K] [Fintype D]
    (M : Submodule K (ℕ → D → K)) (B : ℕ) :
    (canonicalDualSpace M B).weaklyHoloPP = fullPrincipalAnnihilator M := rfl

/-- Canonical exactness theorem: for every Sturm-bounded subspace `M ≤ (ℕ → D → K)`,
`canonicalDualSpace M B` satisfies `IsExactBorcherdsDual`. -/
theorem isExactBorcherdsDual_canonical {K D : Type*} [Field K] [Fintype D]
    {M : Submodule K (ℕ → D → K)} {B : ℕ} (hS : HasSturmBound M B) :
    IsExactBorcherdsDual (canonicalDualSpace M B) := by
  refine ⟨hS, fun g ↦ ?_⟩
  simp only [canonicalDualSpace_holoSpace, canonicalDualSpace_weaklyHoloPP]
  rw [← mem_seriesAnnihilator_iff, seriesAnnihilator_sturm_eq hS]

/-- Every exact `BorcherdsDualSpace` has a finite-dimensional holomorphic modular subspace. -/
theorem finiteDimensional_holoSpace_of_exact {K D : Type*} [Field K] [Fintype D]
    {S : BorcherdsDualSpace K D} (hExact : IsExactBorcherdsDual S) :
    FiniteDimensional K ↥S.holoSpace := finiteDimensional_of_hasSturmBound hExact.1

end SturmAndDualSpace

/-! ### 3. Borcherds's Theorem 3.1, Tensor Equivalence, and Biorthogonal Reconstruction -/

section BorcherdsTheorem31

/-- Bilinear map forming the elementary vector-valued formal $q$-series `fun m γ => g m γ • a`. -/
def pureVecQSeries (K D A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    (ℕ → D → K) →ₗ[K] A →ₗ[K] (ℕ → D → A) :=
  LinearMap.mk₂ K (fun g a m γ ↦ g m γ • a)
    (fun _ _ _ ↦ funext fun _ ↦ funext fun _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ funext fun _ ↦ mul_smul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ funext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ funext fun _ ↦ smul_comm _ _ _)

@[scoped simp]
theorem pureVecQSeries_apply {K D A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (g : ℕ → D → K) (a : A) (m : ℕ) (γ : D) :
    pureVecQSeries K D A g a m γ = g m γ • a := rfl

/-- Evaluating `borcherdsVecObs` on `pureVecQSeries K D A g a` factors as
`(borcherdsScalarRes K D P g) • a`. -/
theorem borcherdsVecObs_pureVecQSeries {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] (P : ℕ →₀ (D → K)) (g : ℕ → D → K) (a : A) :
    borcherdsVecObs K D A P (pureVecQSeries K D A g a) = borcherdsScalarRes K D P g • a := by
  rw [borcherdsVecObs_apply, borcherdsScalarRes_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [pureVecQSeries_apply, mul_smul]

/-- Concrete submodule of `ℕ → D → A` spanned by elementary modular series
`pureVecQSeries K D A g a` with `g ∈ M` and `a : A`. -/
def modularTensorSubmodule {K D : Type*} [Field K]
    (M : Submodule K (ℕ → D → K)) (A : Type*) [AddCommGroup A] [Module K A] :
    Submodule K (ℕ → D → A) :=
  Submodule.span K {c : ℕ → D → A | ∃ g ∈ M, ∃ a : A, pureVecQSeries K D A g a = c}

/-- Every elementary series `pureVecQSeries K D A g a` with `g ∈ M` lies in
`modularTensorSubmodule M A`. -/
theorem pureVecQSeries_mem_modular {K D : Type*} [Field K]
    {M : Submodule K (ℕ → D → K)} {A : Type*} [AddCommGroup A] [Module K A]
    {g : ℕ → D → K} (hg : g ∈ M) (a : A) :
    pureVecQSeries K D A g a ∈ modularTensorSubmodule M A :=
  Submodule.subset_span ⟨g, hg, a, rfl⟩

/-- Canonical `K`-linear lift `TensorProduct K ↥M A →ₗ[K] (ℕ → D → A)` from `pureVecQSeries`. -/
noncomputable def modularTensorLift {K D : Type*} [Field K]
    (M : Submodule K (ℕ → D → K)) (A : Type*) [AddCommGroup A] [Module K A] :
    TensorProduct K ↥M A →ₗ[K] (ℕ → D → A) :=
  TensorProduct.lift ((pureVecQSeries K D A).comp M.subtype)

@[scoped simp]
theorem modularTensorLift_tmul {K D : Type*} [Field K]
    (M : Submodule K (ℕ → D → K)) (A : Type*) [AddCommGroup A] [Module K A] (g : ↥M) (a : A) :
    modularTensorLift M A (TensorProduct.tmul K g a) = pureVecQSeries K D A g.1 a :=
  TensorProduct.lift.tmul g a

/-- The image of `modularTensorLift M A` equals `modularTensorSubmodule M A`. -/
theorem range_modularTensorLift {K D : Type*} [Field K]
    (M : Submodule K (ℕ → D → K)) (A : Type*) [AddCommGroup A] [Module K A] :
    LinearMap.range (modularTensorLift M A) = modularTensorSubmodule M A := by
  refine le_antisymm ?_ (by
    rw [modularTensorSubmodule, Submodule.span_le]
    rintro c ⟨g, hg, a, rfl⟩
    exact ⟨TensorProduct.tmul K ⟨g, hg⟩ a, modularTensorLift_tmul M A ⟨g, hg⟩ a⟩)
  rintro _ ⟨t, rfl⟩
  exact TensorProduct.inductionOn t
    (fun g a ↦ (modularTensorLift_tmul M A g a).symm ▸ pureVecQSeries_mem_modular g.2 a)
    (fun x y hx hy ↦ (map_add (modularTensorLift M A) x y).symm ▸ Submodule.add_mem _ hx hy)

private theorem biorthogonal_coord_eq {K D ι : Type*} [Field K] [Fintype D]
    [Finite ι] [DecidableEq ι] {M : Submodule K (ℕ → D → K)} (b : Module.Basis ι K ↥M)
    {ξ : ι → (ℕ →₀ (D → K))}
    (hξ : ∀ i j : ι, borcherdsScalarRes K D (ξ i) (b j).1 = if i = j then 1 else 0)
    (g : ↥M) (i : ι) : borcherdsScalarRes K D (ξ i) g.1 = b.repr g i := by
  cases nonempty_fintype ι
  have hg : g = ∑ j : ι, b.repr g j • b j := (b.sum_repr g).symm
  have hgCoe : g.1 = ∑ j : ι, b.repr g j • (b j).1 := by
    conv_lhs => rw [hg]
    exact Submodule.coe_sum _ _ _
  rw [hgCoe, map_sum]
  calc
    ∑ j : ι, borcherdsScalarRes K D (ξ i) (b.repr g j • (b j).1)
      = ∑ j : ι, b.repr g j * (if i = j then (1 : K) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hξ i j]
    _ = b.repr g i := by
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one]
          · exact fun j _ hj ↦ by simp only [Ne.symm hj, ↓reduceIte, mul_zero]
          · exact fun habs ↦ False.elim (habs (Finset.mem_univ i))

/-- Injectivity of `modularTensorLift M A` for every `K`-vector space `A` whenever `M` is
finite-dimensional over `K`, proved via biorthogonal principal-part retraction. -/
theorem modularTensorLift_injective {K D : Type*} [Field K] [Finite D]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M]
    (A : Type*) [AddCommGroup A] [Module K A] :
    Function.Injective (modularTensorLift M A) := by
  cases nonempty_fintype D
  let b : Module.Basis (Fin (Module.finrank K ↥M)) K ↥M := Module.finBasis K ↥M
  obtain ⟨ξ, hξ⟩ := exists_biorthogonal_parts b
  let retr : (ℕ → D → A) →ₗ[K] TensorProduct K ↥M A :=
    ∑ i : Fin (Module.finrank K ↥M),
      (TensorProduct.mk K ↥M A (b i)).comp (borcherdsVecObs K D A (ξ i))
  have hLeftInv : retr.comp (modularTensorLift M A) = LinearMap.id := by
    refine TensorProduct.ext' fun g a ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, modularTensorLift_tmul]
    simp only [retr, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
    calc
      ∑ i : Fin (Module.finrank K ↥M),
          TensorProduct.tmul K (b i) (borcherdsVecObs K D A (ξ i) (pureVecQSeries K D A g.1 a))
        = ∑ i : Fin (Module.finrank K ↥M), TensorProduct.tmul K (b.repr g i • b i) a := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [borcherdsVecObs_pureVecQSeries, biorthogonal_coord_eq b hξ g i,
              TensorProduct.smul_tmul]
      _ = TensorProduct.tmul K (∑ i : Fin (Module.finrank K ↥M), b.repr g i • b i) a := by
            rw [← TensorProduct.sum_tmul]
      _ = TensorProduct.tmul K g a := by rw [b.sum_repr g]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hLeftInv)

/-- Canonical `K`-linear equivalence `TensorProduct K ↥M A ≃ₗ[K] ↥(modularTensorSubmodule M A)`
for any finite-dimensional modular subspace `M ≤ (ℕ → D → K)` and any `K`-vector space `A`. -/
noncomputable def modularTensorEquiv {K D : Type*} [Field K] [Finite D]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M]
    (A : Type*) [AddCommGroup A] [Module K A] :
    TensorProduct K ↥M A ≃ₗ[K] ↥(modularTensorSubmodule M A) :=
  (LinearEquiv.ofInjective (modularTensorLift M A) (modularTensorLift_injective M A)).trans
    (LinearEquiv.ofEq _ _ (range_modularTensorLift M A))

/-- Underlying formal series of `modularTensorEquiv M A (g ⊗ₜ[K] a)` equals
`pureVecQSeries K D A g.1 a`. -/
@[scoped simp]
theorem modularTensorEquiv_tmul_coe {K D : Type*} [Field K] [Finite D]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M]
    (A : Type*) [AddCommGroup A] [Module K A] (g : ↥M) (a : A) :
    (modularTensorEquiv M A (TensorProduct.tmul K g a)).1 = pureVecQSeries K D A g.1 a := rfl

private def mapSeries {K D A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (φ : Module.Dual K A) : (ℕ → D → A) →ₗ[K] (ℕ → D → K) where
  toFun c m γ := φ (c m γ)
  map_add' c₁ c₂ := funext fun m ↦ funext fun γ ↦ map_add φ (c₁ m γ) (c₂ m γ)
  map_smul' r c := funext fun m ↦ funext fun γ ↦ map_smul φ r (c m γ)

/-- Applying any linear functional `φ : Module.Dual K A` coefficientwise sends elements of
`modularTensorSubmodule M A` into `M`. -/
theorem dual_comp_mem_of_mem_modular {K D A : Type*} [Field K]
    {M : Submodule K (ℕ → D → K)} [AddCommGroup A] [Module K A]
    {c : ℕ → D → A} (hc : c ∈ modularTensorSubmodule M A) (φ : Module.Dual K A) :
    (fun m γ ↦ φ (c m γ)) ∈ M := by
  have hLe : modularTensorSubmodule M A ≤ M.comap (mapSeries φ) := by
    rw [modularTensorSubmodule, Submodule.span_le]
    rintro _ ⟨g, hg, a, rfl⟩
    have hEq : mapSeries φ (pureVecQSeries K D A g a) = φ a • g :=
      funext fun m ↦ funext fun γ ↦ by
        change φ (g m γ • a) = φ a * g m γ
        rw [map_smul, smul_eq_mul, mul_comm]
    change mapSeries φ (pureVecQSeries K D A g a) ∈ M
    rw [hEq]
    exact M.smul_mem (φ a) hg
  exact hLe hc

/-- Explicit biorthogonal reconstruction formula: if every dual projection `fun m γ => φ (c m γ)`
lies in `M`, then for any finite basis `b` of `↥M` and biorthogonal principal-part family `ξ`,
`c = ∑ i, pureVecQSeries K D A (b i).1 (borcherdsVecObs K D A (ξ i) c)`. -/
theorem eq_sum_pureVecQSeries_obs {K D A ι : Type*} [Field K] [Fintype D]
    [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module K A]
    {M : Submodule K (ℕ → D → K)} (b : Module.Basis ι K ↥M) {ξ : ι → (ℕ →₀ (D → K))}
    (hξ : ∀ i j : ι, borcherdsScalarRes K D (ξ i) (b j).1 = if i = j then 1 else 0)
    {c : ℕ → D → A} (hDual : ∀ φ : Module.Dual K A, (fun m γ ↦ φ (c m γ)) ∈ M) :
    c = ∑ i : ι, pureVecQSeries K D A (b i).1 (borcherdsVecObs K D A (ξ i) c) := by
  ext m γ
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  rw [map_sub, sub_eq_zero]
  let gφ : ↥M := ⟨fun n δ ↦ φ (c n δ), hDual φ⟩
  have hPoint : (∑ i : ι, pureVecQSeries K D A (b i).1 (borcherdsVecObs K D A (ξ i) c)) m γ =
      ∑ i : ι, (b i).1 m γ • borcherdsVecObs K D A (ξ i) c := by
    simp only [Finset.sum_apply, pureVecQSeries_apply]
  rw [hPoint, map_sum]
  have hTerms : ∑ i : ι, φ ((b i).1 m γ • borcherdsVecObs K D A (ξ i) c) =
      ∑ i : ι, b.repr gφ i * (b i).1 m γ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, apply_borcherdsVecObs, biorthogonal_coord_eq b hξ gφ i, mul_comm]
  rw [hTerms]
  have hgφSum : gφ = ∑ i : ι, b.repr gφ i • b i := (b.sum_repr gφ).symm
  conv_lhs => change gφ.1 m γ
  conv_lhs => rw [hgφSum]
  rw [Submodule.coe_sum]
  simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

/-- Dual-functional characterization of modularity over an arbitrary `K`-vector space `A`: for a
finite-dimensional subspace `M ≤ (ℕ → D → K)`, `c ∈ modularTensorSubmodule M A` if and only if
`fun m γ => φ (c m γ) ∈ M` for every `φ : Module.Dual K A`. -/
theorem mem_modularTensorSubmodule_iff_dual {K D A : Type*} [Field K] [Finite D]
    [AddCommGroup A] [Module K A] (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M]
    (c : ℕ → D → A) :
    c ∈ modularTensorSubmodule M A ↔ ∀ φ : Module.Dual K A, (fun m γ ↦ φ (c m γ)) ∈ M := by
  cases nonempty_fintype D
  refine ⟨fun hc φ ↦ dual_comp_mem_of_mem_modular hc φ, fun hDual ↦ ?_⟩
  let b : Module.Basis (Fin (Module.finrank K ↥M)) K ↥M := Module.finBasis K ↥M
  obtain ⟨ξ, hξ⟩ := exists_biorthogonal_parts b
  rw [eq_sum_pureVecQSeries_obs b hξ hDual]
  exact Submodule.sum_mem (modularTensorSubmodule M A) fun i _ ↦
    pureVecQSeries_mem_modular (b i).2 (borcherdsVecObs K D A (ξ i) c)

/-- **Borcherds's Theorem 3.1** for an exact Serre-dual space `S : BorcherdsDualSpace K D` and an
arbitrary `K`-vector space `A`: `c ∈ modularTensorSubmodule S.holoSpace A` if and only if
`borcherdsVecObs K D A P c = 0` for every `P ∈ S.weaklyHoloPP`. -/
theorem borcherds_thm_3_1_iff {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] {S : BorcherdsDualSpace K D} (hExact : IsExactBorcherdsDual S)
    (c : ℕ → D → A) :
    c ∈ modularTensorSubmodule S.holoSpace A ↔
      ∀ P ∈ S.weaklyHoloPP, borcherdsVecObs K D A P c = 0 := by
  have hFin : FiniteDimensional K ↥S.holoSpace := finiteDimensional_holoSpace_of_exact hExact
  rw [@mem_modularTensorSubmodule_iff_dual K D A _ _ _ _ S.holoSpace hFin c]
  calc
    (∀ φ : Module.Dual K A, (fun m γ ↦ φ (c m γ)) ∈ S.holoSpace)
      ↔ ∀ φ : Module.Dual K A, ∀ P ∈ S.weaklyHoloPP,
          borcherdsScalarRes K D P (fun m γ ↦ φ (c m γ)) = 0 :=
            forall_congr' fun φ ↦ hExact.2 (fun m γ ↦ φ (c m γ))
    _ ↔ ∀ P ∈ S.weaklyHoloPP, ∀ φ : Module.Dual K A,
          borcherdsScalarRes K D P (fun m γ ↦ φ (c m γ)) = 0 :=
            ⟨fun h P hP φ ↦ h φ P hP, fun h φ P hP ↦ h P hP φ⟩
    _ ↔ ∀ P ∈ S.weaklyHoloPP, borcherdsVecObs K D A P c = 0 :=
            forall_congr' fun P ↦ imp_congr_right fun _ ↦
              (borcherdsVecObs_eq_zero_iff_dual P c).symm

/-- **Unconditional Borcherds Modularity Obstruction Criterion**: for any finite-dimensional
subspace `M ≤ (ℕ → D → K)` and any `K`-vector space `A`, `c ∈ modularTensorSubmodule M A` if and
only if `borcherdsVecObs K D A P c = 0` for all `P ∈ fullPrincipalAnnihilator M`. -/
theorem borcherds_modularity_iff_obstruction_zero {K D A : Type*} [Field K]
    [Fintype D] [AddCommGroup A] [Module K A]
    (M : Submodule K (ℕ → D → K)) [FiniteDimensional K ↥M] (c : ℕ → D → A) :
    c ∈ modularTensorSubmodule M A ↔
      ∀ P ∈ fullPrincipalAnnihilator M, borcherdsVecObs K D A P c = 0 := by
  obtain ⟨B, hS⟩ := exists_hasSturmBound_of_finDim M
  exact borcherds_thm_3_1_iff (isExactBorcherdsDual_canonical hS) c

/-- Kernel intersection presentation of `modularTensorSubmodule S.holoSpace A`. -/
theorem modularTensorSubmodule_eq_iInf_ker {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] {S : BorcherdsDualSpace K D} (hExact : IsExactBorcherdsDual S) :
    modularTensorSubmodule S.holoSpace A =
      ⨅ P ∈ S.weaklyHoloPP, LinearMap.ker (borcherdsVecObs K D A P) := by
  ext c
  rw [borcherds_thm_3_1_iff hExact]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

/-- Special-cycle / Heegner-divisor formal generating series combining a constant-term line-bundle
coset class `c₀ : D → A` at `m = 0` with special cycle classes `Z m γ ∈ A` for `m ≥ 1`. -/
def specialCycleSeries {D A : Type*} (c₀ : D → A) (Z : ℕ → D → A) : ℕ → D → A
  | 0, γ => c₀ γ
  | m + 1, γ => Z (m + 1) γ

/-- Decomposition of `borcherdsVecObs` on `specialCycleSeries c₀ Z` into the constant-term bundle
contribution at `m = 0` plus the positive-index Heegner divisor sum over `P.erase 0`. -/
theorem borcherdsVecObs_specialCycleSeries {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] (P : ℕ →₀ (D → K)) (c₀ : D → A) (Z : ℕ → D → A) :
    borcherdsVecObs K D A P (specialCycleSeries c₀ Z) =
      (∑ γ : D, P 0 γ • c₀ γ) + (P.erase 0).sum (fun m v ↦ ∑ γ : D, v γ • Z m γ) := by
  rw [borcherdsVecObs_apply, ← Finsupp.add_sum_erase' P 0
    (fun m v ↦ ∑ γ : D, v γ • specialCycleSeries c₀ Z m γ)]
  · congr 1
    refine Finsupp.sum_congr fun m hm ↦ ?_
    rw [Finsupp.support_erase] at hm
    have hmNe : m ≠ 0 := Finset.ne_of_mem_erase hm
    cases m with
    | zero => exact False.elim (hmNe rfl)
    | succ n => rfl
  · intro _
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Borcherds modularity criterion for a special-cycle generating series `specialCycleSeries c₀ Z`:
modularity holds if and only if for every `P ∈ S.weaklyHoloPP`, the positive-polar-order special
cycle combination equals `- ∑ γ : D, P 0 γ • c₀ γ` in `A`. -/
theorem specialCycleSeries_modular_iff {K D A : Type*} [Field K] [Fintype D]
    [AddCommGroup A] [Module K A] {S : BorcherdsDualSpace K D} (hExact : IsExactBorcherdsDual S)
    (c₀ : D → A) (Z : ℕ → D → A) :
    specialCycleSeries c₀ Z ∈ modularTensorSubmodule S.holoSpace A ↔
      ∀ P ∈ S.weaklyHoloPP,
        (P.erase 0).sum (fun m v ↦ ∑ γ : D, v γ • Z m γ) = - ∑ γ : D, P 0 γ • c₀ γ := by
  rw [borcherds_thm_3_1_iff hExact]
  refine forall_congr' fun P ↦ imp_congr_right fun _ ↦ ?_
  rw [borcherdsVecObs_specialCycleSeries, add_comm, add_eq_zero_iff_eq_neg]

end BorcherdsTheorem31

/-! ### 4. Closed Finite-Field Realizations and Genuine Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Primality instance equipping `ZMod 11` with its field structure via arithmetic normalization. -/
scoped instance instPrimeEleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- Primality instance equipping `ZMod 13` with its field structure via arithmetic normalization. -/
scoped instance instPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- First holomorphic basis $q$-series over `ZMod 11` on `D = ZMod 2`, normalized by `(1, 0)`. -/
def genElevenA (m : ℕ) (γ : ZMod 2) : ZMod 11 :=
  if ZMod.val γ = 0 then 1 + 2 * (m : ZMod 11) else 3 * (m : ZMod 11)
/-- Second holomorphic basis $q$-series over `ZMod 11` on `D = ZMod 2`, normalized by `(0, 1)`. -/
def genElevenB (m : ℕ) (γ : ZMod 2) : ZMod 11 :=
  if ZMod.val γ = 0 then 4 * (m : ZMod 11) else 1 + 5 * (m : ZMod 11)
/-- Two-dimensional holomorphic modular $q$-expansion subspace over `ZMod 11` and `D = ZMod 2`. -/
def holoMod11 : Submodule (ZMod 11) (ℕ → ZMod 2 → ZMod 11) :=
  Submodule.span (ZMod 11) {genElevenA, genElevenB}
/-- Closed `0`-binder `BorcherdsDualSpace` realization over `ZMod 11` and `D = ZMod 2`. -/
noncomputable def dualSpaceMod11 : BorcherdsDualSpace (ZMod 11) (ZMod 2) :=
  canonicalDualSpace holoMod11 1
/-- Explicit principal-part relation $q^{-1}\mathfrak{e}_0 - 3\mathfrak{e}_0 - 4\mathfrak{e}_1$. -/
noncomputable def relEleven : ℕ →₀ (ZMod 2 → ZMod 11) :=
  monomialPart 1 0 1 - monomialPart 0 0 3 - monomialPart 0 1 4
/-- Companion principal-part relation $q^{-1}\mathfrak{e}_1 - 3\mathfrak{e}_0 - 6\mathfrak{e}_1$. -/
noncomputable def relElevenAlt : ℕ →₀ (ZMod 2 → ZMod 11) :=
  monomialPart 1 1 1 - monomialPart 0 0 3 - monomialPart 0 1 6
/-- Closed `0`-binder modular vector-valued $q$-series over `ZMod 11` in `Fin 2 → ZMod 11`. -/
def vecSeriesEleven : ℕ → ZMod 2 → (Fin 2 → ZMod 11) :=
  pureVecQSeries (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) genElevenA
      (fun i ↦ if i.val = 0 then 2 else 5) +
    pureVecQSeries (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) genElevenB
      (fun i ↦ if i.val = 0 then 7 else 4)

private theorem mem_holoMod11_decomp {g : ℕ → ZMod 2 → ZMod 11} (hg : g ∈ holoMod11) :
    ∃ a b : ZMod 11, g = a • genElevenA + b • genElevenB := by
  rw [holoMod11, Submodule.mem_span_pair] at hg
  rcases hg with ⟨a, b, rfl⟩
  exact ⟨a, b, rfl⟩

/-- Membership and normalized coset-`(0, 1)` calibration of `genElevenB` in `holoMod11`. -/
theorem genElevenB_mem_and_norm :
    genElevenB ∈ holoMod11 ∧ genElevenB 0 0 = 0 ∧ genElevenB 0 1 = 1 := by
  refine ⟨Submodule.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    or_true]), ?_, ?_⟩
  · simp only [genElevenB, ZMod.val_zero]
    norm_num
  · simp only [genElevenB, ZMod.val_one]
    norm_num

/-- Sturm bound verification `HasSturmBound holoMod11 1` for the `ZMod 11` ground space. -/
theorem hasSturmBound_holoMod11 : HasSturmBound holoMod11 1 := by
  refine ⟨le_rfl, fun g hg hTrunc ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_holoMod11_decomp hg
  have h00 := congr_fun (congr_fun hTrunc ⟨0, by omega⟩) 0
  have h01 := congr_fun (congr_fun hTrunc ⟨0, by omega⟩) 1
  simp only [truncSeries_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, genElevenA,
    genElevenB, ZMod.val_zero, ZMod.val_one] at h00 h01
  norm_num at h00 h01
  rw [h00, h01, zero_smul, zero_smul, add_zero]

/-- Closed `0`-binder exactness theorem for `dualSpaceMod11`. -/
theorem isExact_dualSpaceMod11 : IsExactBorcherdsDual dualSpaceMod11 :=
  isExactBorcherdsDual_canonical hasSturmBound_holoMod11

/-- Both explicit polar-order-`1` relations `relEleven` and `relElevenAlt` lie in
`dualSpaceMod11.weaklyHoloPP`. -/
theorem relEleven_mem_weaklyHoloPP :
    relEleven ∈ dualSpaceMod11.weaklyHoloPP ∧ relElevenAlt ∈ dualSpaceMod11.weaklyHoloPP := by
  simp only [dualSpaceMod11, canonicalDualSpace_weaklyHoloPP, mem_fullPrincipalAnnihilator_iff]
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := mem_holoMod11_decomp hg
    simp only [relEleven, map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      borcherdsScalarRes_monomialPart, genElevenA, genElevenB, ZMod.val_zero, ZMod.val_one]
    norm_num
  · obtain ⟨a, b, rfl⟩ := mem_holoMod11_decomp hg
    simp only [relElevenAlt, map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      borcherdsScalarRes_monomialPart, genElevenA, genElevenB, ZMod.val_zero, ZMod.val_one]
    norm_num

/-- Closed `0`-binder modularity and biorthogonal coefficient extraction for `vecSeriesEleven`. -/
theorem vecSeriesEleven_modularity_and_coeffs :
    vecSeriesEleven ∈ modularTensorSubmodule dualSpaceMod11.holoSpace (Fin 2 → ZMod 11) ∧
      (∀ P ∈ dualSpaceMod11.weaklyHoloPP,
        borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) P vecSeriesEleven = 0) ∧
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) (monomialPart 0 0 1)
        vecSeriesEleven 0 = 2 ∧
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) (monomialPart 0 1 1)
        vecSeriesEleven 1 = 4 := by
  have hGenA : genElevenA ∈ dualSpaceMod11.holoSpace :=
    Submodule.subset_span (by simp only [Set.mem_insert_iff, true_or])
  have hMem : vecSeriesEleven ∈
      modularTensorSubmodule dualSpaceMod11.holoSpace (Fin 2 → ZMod 11) :=
    Submodule.add_mem _ (pureVecQSeries_mem_modular hGenA _)
      (pureVecQSeries_mem_modular genElevenB_mem_and_norm.1 _)
  refine ⟨hMem, (borcherds_thm_3_1_iff isExact_dualSpaceMod11 vecSeriesEleven).mp hMem, ?_, ?_⟩
  · simp only [borcherdsVecObs_monomialPart, vecSeriesEleven, Pi.add_apply,
      pureVecQSeries_apply, Pi.smul_apply, smul_eq_mul, genElevenA, genElevenB, ZMod.val_zero]
    norm_num
  · simp only [borcherdsVecObs_monomialPart, vecSeriesEleven, Pi.add_apply,
      pureVecQSeries_apply, Pi.smul_apply, smul_eq_mul, genElevenA, genElevenB, ZMod.val_one]
    norm_num

/-- Cusp-like generator over `ZMod 13` on `D = ZMod 3`, vanishing at `m = 0`. -/
def genThirteenA (m : ℕ) (γ : ZMod 3) : ZMod 13 :=
  if m = 0 then 0
  else if ZMod.val γ = 0 then (m : ZMod 13)
  else if ZMod.val γ = 1 then 2 * (m : ZMod 13) else 5 * (m : ZMod 13)
/-- Eisenstein-like generator over `ZMod 13` on `D = ZMod 3`, normalized at `(m = 0, γ = 0)`. -/
def genThirteenB (m : ℕ) (γ : ZMod 3) : ZMod 13 :=
  if m = 0 then (if ZMod.val γ = 0 then 1 else 0)
  else if m = 1 then (if ZMod.val γ = 0 then 0 else 3) else 4 * (m : ZMod 13)
/-- Two-dimensional holomorphic modular subspace over `ZMod 13` and `D = ZMod 3`. -/
def holoMod13 : Submodule (ZMod 13) (ℕ → ZMod 3 → ZMod 13) :=
  Submodule.span (ZMod 13) {genThirteenA, genThirteenB}
/-- Second closed `0`-binder `BorcherdsDualSpace` realization over `ZMod 13` and `D = ZMod 3`. -/
noncomputable def dualSpaceMod13 : BorcherdsDualSpace (ZMod 13) (ZMod 3) :=
  canonicalDualSpace holoMod13 2
/-- Closed `0`-binder modular vector-valued $q$-series over `ZMod 13` in `Fin 2 → ZMod 13`. -/
def vecSeriesThirteen : ℕ → ZMod 3 → (Fin 2 → ZMod 13) :=
  pureVecQSeries (ZMod 13) (ZMod 3) (Fin 2 → ZMod 13) genThirteenA
      (fun i ↦ if i.val = 0 then 6 else 9) +
    pureVecQSeries (ZMod 13) (ZMod 3) (Fin 2 → ZMod 13) genThirteenB
      (fun i ↦ if i.val = 0 then 11 else 3)

private theorem mem_holoMod13_decomp {g : ℕ → ZMod 3 → ZMod 13} (hg : g ∈ holoMod13) :
    ∃ a b : ZMod 13, g = a • genThirteenA + b • genThirteenB := by
  rw [holoMod13, Submodule.mem_span_pair] at hg
  rcases hg with ⟨a, b, rfl⟩
  exact ⟨a, b, rfl⟩

/-- Eisenstein constant-term calibration of `genThirteenB` in `holoMod13`, with nonzero order-`0`
truncation contrasting with the cusp generator `genThirteenA`. -/
theorem genThirteenB_mem_and_constTerm :
    genThirteenB ∈ holoMod13 ∧ genThirteenB 0 0 = 1 ∧
      truncSeries (ZMod 13) (ZMod 3) (ZMod 13) 0 genThirteenB ≠ 0 := by
  refine ⟨Submodule.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    or_true]), ?_, fun hZero ↦ ?_⟩
  · simp only [genThirteenB, ZMod.val_zero, ↓reduceIte]
  · have h00 := congr_fun (congr_fun hZero ⟨0, by omega⟩) 0
    simp only [truncSeries_apply, genThirteenB, ZMod.val_zero, ↓reduceIte, Pi.zero_apply] at h00
    norm_num at h00

/-- Sturm bound verification `HasSturmBound holoMod13 2` over `ZMod 13` and `D = ZMod 3`. -/
theorem hasSturmBound_holoMod13 : HasSturmBound holoMod13 2 := by
  refine ⟨by omega, fun g hg hTrunc ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_holoMod13_decomp hg
  have h00 := congr_fun (congr_fun hTrunc ⟨0, by omega⟩) 0
  have h10 := congr_fun (congr_fun hTrunc ⟨1, by omega⟩) 0
  simp only [truncSeries_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, genThirteenA,
    genThirteenB, ZMod.val_zero] at h00 h10
  norm_num at h00 h10
  rw [h10, h00, zero_smul, zero_smul, add_zero]

/-- Closed `0`-binder exactness theorem for `dualSpaceMod13`. -/
theorem isExact_dualSpaceMod13 : IsExactBorcherdsDual dualSpaceMod13 :=
  isExactBorcherdsDual_canonical hasSturmBound_holoMod13

/-- Closed `0`-binder modularity, cusp/Eisenstein coefficient extraction, and separation of
`dualCosetPair (ZMod 13) (- ·)` from `stdCosetPair` on `D = ZMod 3`. -/
theorem vecSeriesThirteen_modularity_and_dualPair :
    vecSeriesThirteen ∈ modularTensorSubmodule dualSpaceMod13.holoSpace (Fin 2 → ZMod 13) ∧
      borcherdsVecObs (ZMod 13) (ZMod 3) (Fin 2 → ZMod 13) (monomialPart 1 0 1)
        vecSeriesThirteen 0 = 6 ∧
      borcherdsVecObs (ZMod 13) (ZMod 3) (Fin 2 → ZMod 13) (monomialPart 0 0 1)
        vecSeriesThirteen 0 = 11 ∧
      dualCosetPair (ZMod 13) (fun γ : ZMod 3 ↦ -γ) ≠ stdCosetPair (ZMod 13) (ZMod 3) := by
  have hGenA : genThirteenA ∈ dualSpaceMod13.holoSpace :=
    Submodule.subset_span (by simp only [Set.mem_insert_iff, true_or])
  have hMem : vecSeriesThirteen ∈
      modularTensorSubmodule dualSpaceMod13.holoSpace (Fin 2 → ZMod 13) :=
    Submodule.add_mem _ (pureVecQSeries_mem_modular hGenA _)
      (pureVecQSeries_mem_modular genThirteenB_mem_and_constTerm.1 _)
  refine ⟨hMem, ?_, ?_, ?_⟩
  · simp only [borcherdsVecObs_monomialPart, vecSeriesThirteen, Pi.add_apply,
      pureVecQSeries_apply, Pi.smul_apply, smul_eq_mul, genThirteenA, genThirteenB, ZMod.val_zero]
    norm_num
  · simp only [borcherdsVecObs_monomialPart, vecSeriesThirteen, Pi.add_apply,
      pureVecQSeries_apply, Pi.smul_apply, smul_eq_mul, genThirteenA, genThirteenB, ZMod.val_zero]
    norm_num
  · intro hEq
    have hEval := LinearMap.congr_fun (LinearMap.congr_fun hEq (Pi.single 1 1)) (Pi.single 1 1)
    rw [dualCosetPair_single_left, stdCosetPair_single_left, one_mul, one_mul] at hEval
    have hNegNe : (-(1 : ZMod 3)) ≠ 1 := fun hC ↦ by
      have hv := congr_arg ZMod.val hC
      change (2 : ℕ) = 1 at hv
      omega
    rw [Pi.single_eq_of_ne hNegNe, Pi.single_eq_same] at hEval
    have hv13 := congr_arg ZMod.val hEval
    simp only [ZMod.val_zero, ZMod.val_one] at hv13
    omega

/-- Explicit formal vector-valued $q$-series over `ZMod 11` perturbed at `(m = 1, γ = 0)` so that
`relEleven` detects its non-modularity while `relElevenAlt` vanishes on it. -/
def nonModSeries11 : ℕ → ZMod 2 → (Fin 2 → ZMod 11) :=
  vecSeriesEleven + fun m γ i ↦ if m = 1 ∧ ZMod.val γ = 0 ∧ i.val = 0 then 1 else 0

/-- **Sharpness Counterexample S1 (Single Principal-Part Obstruction Detects Non-Modularity)**:
`relEleven ∈ dualSpaceMod11.weaklyHoloPP` evaluates to a nonzero vector on `nonModSeries11`,
certifying `nonModSeries11 ∉ modularTensorSubmodule dualSpaceMod11.holoSpace (Fin 2 → ZMod 11)`. -/
theorem sharpness_single_obs_nonmodular :
    relEleven ∈ dualSpaceMod11.weaklyHoloPP ∧
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) relEleven nonModSeries11 ≠ 0 ∧
      nonModSeries11 ∉ modularTensorSubmodule dualSpaceMod11.holoSpace (Fin 2 → ZMod 11) := by
  have hRel : relEleven ∈ dualSpaceMod11.weaklyHoloPP := relEleven_mem_weaklyHoloPP.1
  have hObsNe :
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) relEleven nonModSeries11 ≠ 0 := by
    intro hZero
    have hVecZero := vecSeriesEleven_modularity_and_coeffs.2.1 relEleven hRel
    rw [nonModSeries11, map_add, hVecZero, zero_add] at hZero
    have hCoord := congr_fun hZero 0
    simp only [relEleven, map_sub, LinearMap.sub_apply, borcherdsVecObs_monomialPart,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_zero, ZMod.val_one, Fin.val_zero,
      Pi.zero_apply] at hCoord
    norm_num at hCoord
  refine ⟨hRel, hObsNe, fun hMem ↦ ?_⟩
  have hAll := (borcherds_thm_3_1_iff isExact_dualSpaceMod11 nonModSeries11).mp hMem
  exact hObsNe (hAll relEleven hRel)

/-- Strict nonzero principal-part subspace spanned by `relElevenAlt` inside
`dualSpaceMod11.weaklyHoloPP`, omitting `relEleven`. -/
noncomputable def strictSubPP11 : Submodule (ZMod 11) (ℕ →₀ (ZMod 2 → ZMod 11)) :=
  Submodule.span (ZMod 11) {relElevenAlt}

/-- **Sharpness Counterexample S2 (Strict Sub-Annihilator Admits Spurious Non-Modular Series)**:
`strictSubPP11` is a nonzero strict subspace of `dualSpaceMod11.weaklyHoloPP` annihilating
`nonModSeries11`, yet `nonModSeries11` is not modular. -/
theorem sharpness_strict_subannihilator :
    strictSubPP11 ≠ ⊥ ∧ strictSubPP11 < dualSpaceMod11.weaklyHoloPP ∧
      (∀ P ∈ strictSubPP11,
        borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) P nonModSeries11 = 0) ∧
      nonModSeries11 ∉ modularTensorSubmodule dualSpaceMod11.holoSpace (Fin 2 → ZMod 11) := by
  have hAltMem : relElevenAlt ∈ dualSpaceMod11.weaklyHoloPP := relEleven_mem_weaklyHoloPP.2
  have hLe : strictSubPP11 ≤ dualSpaceMod11.weaklyHoloPP :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hAltMem
  have hNeBot : strictSubPP11 ≠ ⊥ := fun hBot ↦ by
    have hMemAlt : relElevenAlt ∈ strictSubPP11 := Submodule.mem_span_singleton_self relElevenAlt
    rw [hBot, Submodule.mem_bot] at hMemAlt
    have hTest := LinearMap.congr_fun
      (congr_arg (borcherdsScalarRes (ZMod 11) (ZMod 2)) hMemAlt)
      (fun m γ ↦ if m = 1 ∧ ZMod.val γ = 1 then (1 : ZMod 11) else 0)
    simp only [relElevenAlt, map_sub, LinearMap.sub_apply, borcherdsScalarRes_monomialPart,
      ZMod.val_zero, ZMod.val_one] at hTest
    norm_num at hTest
  have hVanishAlt :
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) relElevenAlt nonModSeries11 = 0 := by
    rw [nonModSeries11, map_add, vecSeriesEleven_modularity_and_coeffs.2.1 relElevenAlt hAltMem,
      zero_add]
    ext i
    simp only [relElevenAlt, map_sub, LinearMap.sub_apply, borcherdsVecObs_monomialPart,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_zero, ZMod.val_one, Pi.zero_apply]
    norm_num
  have hVanishAll : ∀ P ∈ strictSubPP11,
      borcherdsVecObs (ZMod 11) (ZMod 2) (Fin 2 → ZMod 11) P nonModSeries11 = 0 := fun P hP ↦ by
    rcases Submodule.mem_span_singleton.mp hP with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, hVanishAlt, smul_zero]
  refine ⟨hNeBot, lt_of_le_of_ne hLe fun hEq ↦ ?_, hVanishAll, sharpness_single_obs_nonmodular.2.2⟩
  have hRelIn : relEleven ∈ strictSubPP11 := hEq ▸ relEleven_mem_weaklyHoloPP.1
  exact sharpness_single_obs_nonmodular.2.1 (hVanishAll relEleven hRelIn)

/-- Formal scalar series matching `genElevenA` up to `m ≤ 1` and deviating at `(2, 0)`. -/
def tailPerturb11 (m : ℕ) (γ : ZMod 2) : ZMod 11 :=
  genElevenA m γ + if m = 2 ∧ ZMod.val γ = 0 then 1 else 0
/-- Degree-`2` tail relation $q^{-2}\mathfrak{e}_0 - 5\mathfrak{e}_0 - 8\mathfrak{e}_1$. -/
noncomputable def tailRel11 : ℕ →₀ (ZMod 2 → ZMod 11) :=
  monomialPart 2 0 1 - monomialPart 0 0 5 - monomialPart 0 1 8

/-- **Sharpness Counterexample S3 (Failure of Bounded-Truncation Orthogonality Without Tail
Principal Parts $m > B$)**: `tailPerturb11` agrees with `genElevenA ∈ dualSpaceMod11.holoSpace`
up to `B = 1` and annihilates all principal parts supported in `{0, 1}`, yet `tailRel11` detects
`tailPerturb11 ∉ dualSpaceMod11.holoSpace`. -/
theorem sharpness_bounded_trunc_tail :
    truncSeries (ZMod 11) (ZMod 2) (ZMod 11) 1 tailPerturb11 =
        truncSeries (ZMod 11) (ZMod 2) (ZMod 11) 1 genElevenA ∧
      (∀ P ∈ dualSpaceMod11.weaklyHoloPP, (∀ m ∈ P.support, m ≤ 1) →
        borcherdsScalarRes (ZMod 11) (ZMod 2) P tailPerturb11 = 0) ∧
      tailRel11 ∈ dualSpaceMod11.weaklyHoloPP ∧
      tailPerturb11 ∉ dualSpaceMod11.holoSpace := by
  have hGenA : genElevenA ∈ dualSpaceMod11.holoSpace :=
    Submodule.subset_span (by simp only [Set.mem_insert_iff, true_or])
  have hAgree : ∀ m ≤ 1, tailPerturb11 m = genElevenA m := fun m hm ↦ funext fun γ ↦ by
    have hmNe : m ≠ 2 := by omega
    simp only [tailPerturb11, hmNe, false_and, ↓reduceIte, add_zero]
  have hTruncEq : truncSeries (ZMod 11) (ZMod 2) (ZMod 11) 1 tailPerturb11 =
      truncSeries (ZMod 11) (ZMod 2) (ZMod 11) 1 genElevenA :=
    funext fun m ↦ funext fun γ ↦ congr_fun (hAgree m.val (by omega)) γ
  have hBoundedZero : ∀ P ∈ dualSpaceMod11.weaklyHoloPP, (∀ m ∈ P.support, m ≤ 1) →
      borcherdsScalarRes (ZMod 11) (ZMod 2) P tailPerturb11 = 0 := fun P hP hSupp ↦ by
    rw [← borcherdsVecObs_scalar_eq, borcherdsVecObs_congr_trunc hSupp hAgree,
      borcherdsVecObs_scalar_eq]
    exact (mem_fullPrincipalAnnihilator_iff holoMod11 P).mp hP genElevenA hGenA
  have hTailMem : tailRel11 ∈ dualSpaceMod11.weaklyHoloPP := by
    rw [dualSpaceMod11, canonicalDualSpace_weaklyHoloPP, mem_fullPrincipalAnnihilator_iff]
    intro g hg
    obtain ⟨a, b, rfl⟩ := mem_holoMod11_decomp hg
    simp only [tailRel11, map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      borcherdsScalarRes_monomialPart, genElevenA, genElevenB, ZMod.val_zero, ZMod.val_one]
    norm_num
  have hTailVal : borcherdsScalarRes (ZMod 11) (ZMod 2) tailRel11 tailPerturb11 = 1 := by
    have hBase : borcherdsScalarRes (ZMod 11) (ZMod 2) tailRel11 genElevenA = 0 :=
      (mem_fullPrincipalAnnihilator_iff holoMod11 tailRel11).mp hTailMem genElevenA hGenA
    have hDecomp :
        tailPerturb11 = genElevenA + fun m γ ↦ if m = 2 ∧ ZMod.val γ = 0 then 1 else 0 := rfl
    rw [hDecomp, map_add, hBase, zero_add]
    simp only [tailRel11, map_sub, LinearMap.sub_apply, borcherdsScalarRes_monomialPart,
      ZMod.val_zero, ZMod.val_one]
    norm_num
  refine ⟨hTruncEq, hBoundedZero, hTailMem, fun hMem ↦ ?_⟩
  have hZero :=
    (mem_fullPrincipalAnnihilator_iff holoMod11 tailRel11).mp hTailMem tailPerturb11 hMem
  rw [hTailVal] at hZero
  have hv := congr_arg ZMod.val hZero
  simp only [ZMod.val_one, ZMod.val_zero] at hv
  omega

/-- **Sharpness Counterexample S4 (Necessity of Positive Sturm Bound on Cusp-Form Subspaces)**:
`genThirteenA` is a nonzero element of `holoMod13` whose order-`0` truncation vanishes. -/
theorem sharpness_cusp_sturm_zero :
    genThirteenA ∈ holoMod13 ∧ genThirteenA ≠ 0 ∧
      truncSeries (ZMod 13) (ZMod 3) (ZMod 13) 0 genThirteenA = 0 := by
  refine ⟨Submodule.subset_span (by simp only [Set.mem_insert_iff, true_or]), fun hZero ↦ ?_,
    funext fun m ↦ funext fun γ ↦ ?_⟩
  · have h10 := congr_fun (congr_fun hZero 1) 0
    simp only [genThirteenA, ZMod.val_zero, Pi.zero_apply] at h10
    norm_num at h10
  · have hm : m.val = 0 := by omega
    simp only [truncSeries_apply, hm, genThirteenA, ↓reduceIte, Pi.zero_apply]

end GroundRealizationsAndSharpness

end AlgebraicGeometry.ArakelovGeometry.BorcherdsDualObs
