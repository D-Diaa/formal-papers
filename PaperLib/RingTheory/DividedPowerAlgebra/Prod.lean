module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading

import TauCeti.RingTheory.PowerSeries.DividedPowerSequence

/-!
# Direct Sums and the Exponential Isomorphism for Divided Power Algebras

Over an arbitrary commutative semiring `R`, Roby's binomial addition relation
`dp R n (x + y) = ∑ p ∈ Finset.antidiagonal n, dp R p.1 x * dp R p.2 y` turns module addition into
Cauchy multiplication of divided power series. Consequently, the universal divided power algebra
functor `M ↦ DividedPowerAlgebra R M` carries finite direct sums of `R`-modules to tensor products
of commutative `R`-algebras without any negation, freeness, flatness, or characteristic assumptions:

1. **Subsingleton modules**: when `Subsingleton M`, `DividedPowerAlgebra.subsingletonEquiv R M`
   identifies `DividedPowerAlgebra R M ≃ₐ[R] R` via `augmentation R M` and `Algebra.ofId R _`, and
   every positive homogeneous piece `homogeneousSubmodule d` (`d ≠ 0`) vanishes.
2. **Binary products (exponential isomorphism)**: `DividedPowerAlgebra.prodEquiv R M N` establishes
   the canonical `R`-algebra isomorphism
   `DividedPowerAlgebra R (M × N) ≃ₐ[R] DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N`
   sending `dp R n (x, y)` to `∑ p ∈ Finset.antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 y`, with
   inverse `Algebra.TensorProduct.productMap (map R (inl R M N)) (map R (inr R M N))`, naturality,
   uniqueness, augmentation compatibility, and symmetry under `LinearEquiv.prodComm`.
3. **Homogeneous Künneth decomposition**: for each degree `d : ℕ`,
   `DividedPowerAlgebra.homogeneousProdEquiv R M N d` assembles the homogeneous multiplication maps
   `homogeneousProdMul R M N a b` along `Finset.antidiagonal d` into an `R`-linear equivalence
   `(⨁ p : Finset.antidiagonal d, Γ_R^{p.1.1}(M) ⊗[R] Γ_R^{p.1.2}(N)) ≃ₗ[R] Γ_R^d(M × N)`.
4. **Coproduct universal property on finite direct sums and products**: for a finite family
   `M : ι → Type*` (`[Fintype ι]`), `DividedPowerAlgebra.directSumAlgHomEquiv` and
   `DividedPowerAlgebra.piAlgHomEquiv` identify `R`-algebra homomorphisms out of
   `DividedPowerAlgebra R (⨁ i, M i)` (respectively `DividedPowerAlgebra R (∀ i, M i)`) into any
   commutative `R`-algebra `A` with indexed families `∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A`.

## Main declarations

* `DividedPowerAlgebra.subsingletonEquiv`,
  `DividedPowerAlgebra.homogeneousSubmodule_eq_bot_of_ne_zero`,
  `DividedPowerAlgebra.subsingleton_homogeneousSubmodule_of_ne_zero`.
* `DividedPowerAlgebra.prodEquiv`, `DividedPowerAlgebra.prodEquiv_dp`,
  `DividedPowerAlgebra.prodEquiv_dp_inl`, `DividedPowerAlgebra.prodEquiv_dp_inr`,
  `DividedPowerAlgebra.prodEquiv_embed`, `DividedPowerAlgebra.prodEquiv_symm_tmul`,
  `DividedPowerAlgebra.prodEquiv_symm_includeLeft`,
  `DividedPowerAlgebra.prodEquiv_symm_includeRight`,
  `DividedPowerAlgebra.eq_prodEquiv_of_apply_dp`,
  `DividedPowerAlgebra.prodEquiv_map_prodMap`,
  `DividedPowerAlgebra.augmentation_prodEquiv`,
  `DividedPowerAlgebra.comm_prodEquiv`.
* `DividedPowerAlgebra.homogeneousProdEquiv`,
  `DividedPowerAlgebra.homogeneousProdEquiv_lof_tmul`,
  `DividedPowerAlgebra.homogeneousProdEquiv_symm_dp`.
* `DividedPowerAlgebra.piAlgHomEquiv`, `DividedPowerAlgebra.directSumAlgHomEquiv`,
  `DividedPowerAlgebra.prodEquiv_int_dp_two_one_one`,
  `DividedPowerAlgebra.prodEquiv_int_dp_two_one_one_ne_add`.
-/

public section

noncomputable section

open Finset PowerSeries TensorProduct
open scoped DirectSum

namespace DividedPowerAlgebra

/-! ### 1. Subsingleton modules -/

section Subsingleton

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Subsingleton M]

/-- When `M` is a subsingleton `R`-module over a commutative semiring `R`, the augmentation
`augmentation R M : DividedPowerAlgebra R M →ₐ[R] R` and the algebra structure map
`Algebra.ofId R (DividedPowerAlgebra R M)` are mutually inverse `R`-algebra isomorphisms. -/
def subsingletonEquiv : DividedPowerAlgebra R M ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (augmentation R M)
    (Algebra.ofId R (DividedPowerAlgebra R M))
    (AlgHom.ext fun r ↦ AlgHom.commutes (augmentation R M) r)
    (by
      refine algHom_ext fun n m ↦ ?_
      rw [Subsingleton.elim m 0, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply,
        augmentation_dp, dp_null]
      split_ifs <;> simp)

/-- Defining equation for `(DividedPowerAlgebra.subsingletonEquiv R M).toAlgHom`. -/
theorem subsingletonEquiv_def :
    (subsingletonEquiv R M).toAlgHom = augmentation R M :=
  AlgEquiv.toAlgHom_ofAlgHom ..

variable {R M} in
@[simp, grind =]
theorem subsingletonEquiv_apply (x : DividedPowerAlgebra R M) :
    subsingletonEquiv R M x = augmentation R M x :=
  AlgHom.congr_fun (subsingletonEquiv_def R M) x

variable {R M} in
@[simp, grind =]
theorem subsingletonEquiv_symm_apply (r : R) :
    (subsingletonEquiv R M).symm r = algebraMap R (DividedPowerAlgebra R M) r := by
  rw [subsingletonEquiv, AlgEquiv.ofAlgHom_symm]
  exact AlgHom.congr_fun (AlgEquiv.toAlgHom_ofAlgHom ..) r

variable {R M} in
/-- Over a subsingleton `R`-module `M`, every positive homogeneous submodule (`d ≠ 0`) of
`DividedPowerAlgebra R M` is `⊥`. -/
theorem homogeneousSubmodule_eq_bot_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    homogeneousSubmodule (R := R) (M := M) d = ⊥ := by
  rw [eq_bot_iff, homogeneousSubmodule_le_iff]
  intro l hl
  induction l generalizing d with
  | nil => exact absurd hl.symm hd
  | cons nm tl ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Submodule.mem_bot] at hl ⊢
    rcases eq_or_ne nm.1 0 with h0 | hne
    · rw [h0, zero_add] at hl
      rw [ih hd hl, mul_zero]
    · rw [Subsingleton.elim nm.2 0, dp_null_of_ne_zero hne, zero_mul]

variable {R M} in
/-- Over a subsingleton `R`-module `M`, every positive homogeneous piece (`d ≠ 0`) of
`DividedPowerAlgebra R M` is a subsingleton. -/
theorem subsingleton_homogeneousSubmodule_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    Subsingleton (homogeneousSubmodule (R := R) (M := M) d) := by
  rw [homogeneousSubmodule_eq_bot_of_ne_zero hd]
  infer_instance

end Subsingleton

/-! ### 2. Divided-power generating series for algebra homomorphisms -/

section DPSeries

variable {R P A : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]
  [CommSemiring A] [Algebra R A]

private def dpSeries (ψ : DividedPowerAlgebra R P →ₐ[R] A) (p : P) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ψ (dp R n p)

private theorem coeff_dpSeries (ψ : DividedPowerAlgebra R P →ₐ[R] A) (p : P) (n : ℕ) :
    coeff (R := A) n (dpSeries ψ p) = ψ (dp R n p) :=
  coeff_mk n _

private theorem constantCoeff_dpSeries (ψ : DividedPowerAlgebra R P →ₐ[R] A) (p : P) :
    constantCoeff (dpSeries ψ p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dpSeries, dp_zero, map_one]

private theorem dpSeries_zero (ψ : DividedPowerAlgebra R P →ₐ[R] A) :
    dpSeries ψ (0 : P) = 1 := by
  ext n
  rw [coeff_dpSeries, coeff_one, dp_null]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

private theorem dpSeries_smul (ψ : DividedPowerAlgebra R P →ₐ[R] A) (r : R) (p : P) :
    dpSeries ψ (r • p) = rescale (algebraMap R A r) (dpSeries ψ p) := by
  ext n
  rw [coeff_dpSeries, dp_smul, map_smul, coeff_rescale, coeff_dpSeries, ← map_pow,
    Algebra.smul_def]

private theorem coeff_dpSeries_mul (ψ : DividedPowerAlgebra R P →ₐ[R] A) (p : P) (m n : ℕ) :
    coeff m (dpSeries ψ p) * coeff n (dpSeries ψ p) =
      (m + n).choose m • coeff (m + n) (dpSeries ψ p) := by
  rw [coeff_dpSeries, coeff_dpSeries, coeff_dpSeries, ← map_mul, dp_mul, map_nsmul]

private theorem dpSeries_add (ψ : DividedPowerAlgebra R P →ₐ[R] A) (p q : P) :
    dpSeries ψ (p + q) = dpSeries ψ p * dpSeries ψ q := by
  ext n
  rw [coeff_dpSeries, dp_add, map_sum, coeff_mul]
  exact sum_congr rfl fun _ _ ↦ by rw [map_mul, coeff_dpSeries, coeff_dpSeries]

private theorem dpSeries_sum {ι : Type*} (ψ : DividedPowerAlgebra R P →ₐ[R] A)
    (s : Finset ι) (x : ι → P) :
    dpSeries ψ (∑ i ∈ s, x i) = ∏ i ∈ s, dpSeries ψ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, dpSeries_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, dpSeries_add, ih]

private theorem coeff_prod_dpSeries_mul {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A) (s : Finset ι) (x : ∀ i, M i) (m n : ℕ) :
    coeff m (∏ i ∈ s, dpSeries (φ i) (x i)) * coeff n (∏ i ∈ s, dpSeries (φ i) (x i)) =
      (m + n).choose m • coeff (m + n) (∏ i ∈ s, dpSeries (φ i) (x i)) := by
  classical
  induction s using Finset.induction_on generalizing m n with
  | empty =>
    rw [prod_empty, coeff_one, coeff_one, coeff_one]
    rcases eq_or_ne m 0 with rfl | hm
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
    · simp [hm]
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact coeff_mul_coeff_mul_eq_choose_nsmul (coeff_dpSeries_mul (φ i) (x i)) ih m n

end DPSeries

/-! ### 3. Exponential isomorphism for binary products -/

section ProdEquiv

variable (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private def prodLeftSeries (m : M) :
    (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)⟦X⟧ :=
  dpSeries (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)
    Algebra.TensorProduct.includeLeft m

private def prodRightSeries (y : N) :
    (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)⟦X⟧ :=
  dpSeries (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)
    Algebra.TensorProduct.includeRight y

private theorem coeff_prodLeftSeries_mul_prodRightSeries (n : ℕ) (x : M × N) :
    coeff (R := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) n
        (prodLeftSeries R M N x.1 * prodRightSeries R M N x.2) =
      ∑ p ∈ antidiagonal n, dp R p.1 x.1 ⊗ₜ[R] dp R p.2 x.2 := by
  rw [coeff_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [prodLeftSeries, prodRightSeries,
    coeff_dpSeries (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N),
    coeff_dpSeries (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N),
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def prodForward :
    DividedPowerAlgebra R (M × N) →ₐ[R]
      DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N :=
  lift'
    (f := fun nx : ℕ × (M × N) ↦
      ∑ p ∈ antidiagonal nx.1, dp R p.1 nx.2.1 ⊗ₜ[R] dp R p.2 nx.2.2)
    (fun _ ↦ by simp [dp_zero, Algebra.TensorProduct.one_def])
    (fun n r x ↦ by
      rw [smul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [Prod.smul_fst, Prod.smul_snd, dp_smul, dp_smul, smul_tmul_smul, ← pow_add,
        mem_antidiagonal.mp hp])
    (fun m n x ↦ by
      simp only [← coeff_prodLeftSeries_mul_prodRightSeries]
      have h := coeff_mul_coeff_mul_eq_choose_nsmul
        (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)
        (f := prodLeftSeries R M N x.1) (g := prodRightSeries R M N x.2)
      exact h (coeff_dpSeries_mul _ x.1) (coeff_dpSeries_mul _ x.2) m n)
    (fun n u v ↦ by
      dsimp only
      simp only [← coeff_prodLeftSeries_mul_prodRightSeries]
      rw [Prod.fst_add, Prod.snd_add, ← coeff_mul]
      unfold prodLeftSeries prodRightSeries
      rw [dpSeries_add, dpSeries_add]
      exact congrArg (coeff n)
        (@mul_mul_mul_comm ((DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)⟦X⟧) _ _ _ _ _))

private theorem prodForward_dp_inl (n : ℕ) (m : M) :
    prodForward R M N (dp R n (m, 0)) = dp R n m ⊗ₜ[R] 1 := by
  rw [prodForward, lift'_apply_dp, sum_eq_single (n, 0)]
  · simp [dp_zero]
  · intro p hp hne
    have hp2 : p.2 ≠ 0 := fun h0 ↦
      hne (Prod.ext (by have := mem_antidiagonal.mp hp; omega) h0)
    rw [dp_null_of_ne_zero hp2, tmul_zero]
  · exact fun h ↦ absurd (mem_antidiagonal.mpr (add_zero n)) h

private theorem prodForward_dp_inr (n : ℕ) (y : N) :
    prodForward R M N (dp R n (0, y)) = 1 ⊗ₜ[R] dp R n y := by
  rw [prodForward, lift'_apply_dp, sum_eq_single (0, n)]
  · simp [dp_zero]
  · intro p hp hne
    have hp1 : p.1 ≠ 0 := fun h0 ↦
      hne (Prod.ext h0 (by have := mem_antidiagonal.mp hp; omega))
    rw [dp_null_of_ne_zero hp1, zero_tmul]
  · exact fun h ↦ absurd (mem_antidiagonal.mpr (zero_add n)) h

/-- **Exponential isomorphism for divided power algebras of binary products**: for any `R`-modules
`M` and `N` over a commutative semiring `R`, `DividedPowerAlgebra R (M × N)` is canonically
isomorphic as an `R`-algebra to `DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N`, sending
`dp R n (x, y)` to `∑ p ∈ Finset.antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 y` and with inverse
`u ⊗ₜ v ↦ map R (inl R M N) u * map R (inr R M N) v`. -/
def prodEquiv :
    DividedPowerAlgebra R (M × N) ≃ₐ[R]
      DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N :=
  AlgEquiv.ofAlgHom
    (prodForward R M N)
    (Algebra.TensorProduct.productMap (map R (LinearMap.inl R M N))
      (map R (LinearMap.inr R M N)))
    (by
      apply Algebra.TensorProduct.ext
      · refine algHom_ext (R := R) (M := M)
          (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) fun n m ↦ ?_
        simp [prodForward_dp_inl]
      · refine algHom_ext (R := R) (M := N)
          (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) fun n y ↦ ?_
        simp [prodForward_dp_inr])
    (by
      refine algHom_ext fun n x ↦ ?_
      simp only [prodForward, AlgHom.comp_apply, lift'_apply_dp, map_sum,
        Algebra.TensorProduct.productMap_apply_tmul, map_apply_dp, LinearMap.inl_apply,
        LinearMap.inr_apply, AlgHom.id_apply]
      rw [← dp_add, Prod.mk_add_mk, add_zero, zero_add])

private theorem prodEquiv_toAlgHom :
    (prodEquiv R M N).toAlgHom = prodForward R M N :=
  AlgEquiv.toAlgHom_ofAlgHom ..

/-- Explicit `AlgHom` characterization of `(DividedPowerAlgebra.prodEquiv R M N).symm`. -/
theorem prodEquiv_symm_toAlgHom :
    (prodEquiv R M N).symm.toAlgHom =
      Algebra.TensorProduct.productMap (map R (LinearMap.inl R M N))
        (map R (LinearMap.inr R M N)) := by
  rw [prodEquiv, AlgEquiv.ofAlgHom_symm]; exact AlgEquiv.toAlgHom_ofAlgHom ..

/-- Explicit characterization of `DividedPowerAlgebra.prodEquiv` on polynomial representatives via
`MvPolynomial.aeval`. -/
theorem prodEquiv_def (p : MvPolynomial (ℕ × (M × N)) R) :
    prodEquiv R M N ↑p =
      MvPolynomial.aeval
        (fun nx : ℕ × (M × N) ↦
          ∑ q ∈ antidiagonal nx.1, dp R q.1 nx.2.1 ⊗ₜ[R] dp R q.2 nx.2.2) p :=
  (AlgHom.congr_fun (prodEquiv_toAlgHom R M N) ↑p).trans (lift'_apply ..)

variable {R M N}

@[simp, grind =]
theorem prodEquiv_dp (n : ℕ) (x : M × N) :
    prodEquiv R M N (dp R n x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x.1 ⊗ₜ[R] dp R p.2 x.2 :=
  (AlgHom.congr_fun (prodEquiv_toAlgHom R M N) (dp R n x)).trans (lift'_apply_dp ..)

@[simp high, grind =]
theorem prodEquiv_dp_inl (n : ℕ) (m : M) :
    prodEquiv R M N (dp R n (m, 0)) = dp R n m ⊗ₜ[R] 1 :=
  (AlgHom.congr_fun (prodEquiv_toAlgHom R M N) _).trans (prodForward_dp_inl R M N n m)

@[simp high, grind =]
theorem prodEquiv_dp_inr (n : ℕ) (y : N) :
    prodEquiv R M N (dp R n (0, y)) = 1 ⊗ₜ[R] dp R n y :=
  (AlgHom.congr_fun (prodEquiv_toAlgHom R M N) _).trans (prodForward_dp_inr R M N n y)

@[simp, grind =]
theorem prodEquiv_embed (x : M × N) :
    prodEquiv R M N (embed R (M × N) x) =
      embed R M x.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] embed R N x.2 := by
  rw [embed_def, embed_def, embed_def, prodEquiv_dp]
  simp [Nat.antidiagonal_succ, dp_zero, add_comm]

@[simp, grind =]
theorem prodEquiv_map_inl (u : DividedPowerAlgebra R M) :
    prodEquiv R M N (map R (LinearMap.inl R M N) u) = u ⊗ₜ[R] 1 := by
  have h : (prodEquiv R M N).toAlgHom.comp (map R (LinearMap.inl R M N)) =
      Algebra.TensorProduct.includeLeft :=
    algHom_ext (R := R) (M := M)
      (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) fun n m ↦ by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_apply_dp, LinearMap.inl_apply,
          prodEquiv_dp_inl, Algebra.TensorProduct.includeLeft_apply]
  exact AlgHom.congr_fun h u

@[simp, grind =]
theorem prodEquiv_map_inr (v : DividedPowerAlgebra R N) :
    prodEquiv R M N (map R (LinearMap.inr R M N) v) = 1 ⊗ₜ[R] v := by
  have h : (prodEquiv R M N).toAlgHom.comp (map R (LinearMap.inr R M N)) =
      Algebra.TensorProduct.includeRight :=
    algHom_ext (R := R) (M := N)
      (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) fun n y ↦ by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_apply_dp, LinearMap.inr_apply,
          prodEquiv_dp_inr, Algebra.TensorProduct.includeRight_apply]
  exact AlgHom.congr_fun h v

@[simp, grind =]
theorem prodEquiv_symm_tmul (u : DividedPowerAlgebra R M) (v : DividedPowerAlgebra R N) :
    (prodEquiv R M N).symm (u ⊗ₜ[R] v) =
      map R (LinearMap.inl R M N) u * map R (LinearMap.inr R M N) v :=
  (AlgHom.congr_fun (prodEquiv_symm_toAlgHom R M N) (u ⊗ₜ[R] v)).trans
    (Algebra.TensorProduct.productMap_apply_tmul ..)

@[simp, grind =]
theorem prodEquiv_symm_includeLeft :
    (prodEquiv R M N).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft =
      map R (LinearMap.inl R M N) := by
  rw [prodEquiv_symm_toAlgHom, Algebra.TensorProduct.productMap_left]

@[simp, grind =]
theorem prodEquiv_symm_includeRight :
    (prodEquiv R M N).symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
      map R (LinearMap.inr R M N) := by
  rw [prodEquiv_symm_toAlgHom, Algebra.TensorProduct.productMap_right]

/-- Uniqueness of `DividedPowerAlgebra.prodEquiv`: any `R`-algebra homomorphism out of
`DividedPowerAlgebra R (M × N)` with the Cauchy formula on `dp R n x` equals `prodEquiv R M N`. -/
theorem eq_prodEquiv_of_apply_dp
    {φ : DividedPowerAlgebra R (M × N) →ₐ[R]
      DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N}
    (hφ : ∀ (n : ℕ) (x : M × N),
      φ (dp R n x) = ∑ p ∈ antidiagonal n, dp R p.1 x.1 ⊗ₜ[R] dp R p.2 x.2) :
    φ = (prodEquiv R M N).toAlgHom :=
  algHom_ext (R := R) (M := M × N)
    (A := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) fun n x ↦ by
      rw [hφ, AlgEquiv.toAlgHom_apply, prodEquiv_dp]

/-- Naturality of `DividedPowerAlgebra.prodEquiv` as an `R`-algebra homomorphism equality for a
product of `R`-linear maps `f : M →ₗ[R] M'` and `g : N →ₗ[R] N'`. -/
theorem prodEquiv_comp_map_prodMap {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (prodEquiv R M' N').toAlgHom.comp (map R (f.prodMap g)) =
      (Algebra.TensorProduct.map (map R f) (map R g)).comp (prodEquiv R M N).toAlgHom :=
  algHom_ext (R := R) (M := M × N)
    (A := DividedPowerAlgebra R M' ⊗[R] DividedPowerAlgebra R N') fun n x ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_apply_dp,
        LinearMap.prodMap_apply, prodEquiv_dp, map_sum, Algebra.TensorProduct.map_tmul]

@[simp, grind =]
theorem prodEquiv_map_prodMap {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (z : DividedPowerAlgebra R (M × N)) :
    prodEquiv R M' N' (map R (f.prodMap g) z) =
      Algebra.TensorProduct.map (map R f) (map R g) (prodEquiv R M N z) :=
  AlgHom.congr_fun (prodEquiv_comp_map_prodMap f g) z

/-- `DividedPowerAlgebra.prodEquiv` commutes with the canonical augmentations:
`productMap (augmentation R M) (augmentation R N)` composed with `prodEquiv R M N` equals
`augmentation R (M × N)`. -/
@[simp, grind =]
theorem augmentation_prodEquiv (z : DividedPowerAlgebra R (M × N)) :
    Algebra.TensorProduct.productMap (augmentation R M) (augmentation R N)
        (prodEquiv R M N z) =
      augmentation R (M × N) z := by
  have h : (Algebra.TensorProduct.productMap (augmentation R M) (augmentation R N)).comp
      (prodEquiv R M N).toAlgHom = augmentation R (M × N) := by
    refine algHom_ext (R := R) (M := M × N) (A := R) fun n x ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, prodEquiv_dp, map_sum,
      Algebra.TensorProduct.productMap_apply_tmul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dp_zero]
    · rw [augmentation_dp_of_ne_zero hn, sum_eq_zero]
      intro p hp
      have hsum := mem_antidiagonal.mp hp
      rcases eq_or_ne p.1 0 with hp1 | hp1
      · have hp2 : p.2 ≠ 0 := by omega
        rw [augmentation_dp_of_ne_zero hp2, mul_zero]
      · rw [augmentation_dp_of_ne_zero hp1, zero_mul]
  exact AlgHom.congr_fun h z

/-- Symmetry of `DividedPowerAlgebra.prodEquiv`: `Algebra.TensorProduct.comm` intertwines
`prodEquiv R M N` with `mapEquiv (LinearEquiv.prodComm R M N)`. -/
@[simp, grind =]
theorem comm_prodEquiv (z : DividedPowerAlgebra R (M × N)) :
    Algebra.TensorProduct.comm R (DividedPowerAlgebra R M) (DividedPowerAlgebra R N)
        (prodEquiv R M N z) =
      prodEquiv R N M (mapEquiv (LinearEquiv.prodComm R M N) z) := by
  have h : (Algebra.TensorProduct.comm R
        (DividedPowerAlgebra R M) (DividedPowerAlgebra R N)).toAlgHom.comp
      (prodEquiv R M N).toAlgHom =
      (prodEquiv R N M).toAlgHom.comp (map R (LinearEquiv.prodComm R M N).toLinearMap) := by
    refine algHom_ext (R := R) (M := M × N)
      (A := DividedPowerAlgebra R N ⊗[R] DividedPowerAlgebra R M) fun n x ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, prodEquiv_dp, map_sum,
      Algebra.TensorProduct.comm_tmul, map_apply_dp, LinearEquiv.coe_coe,
      LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ dp R p.1 x.2 ⊗ₜ[R] dp R p.2 x.1)
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, mapEquiv_apply] using
    AlgHom.congr_fun h z

/-- Bundled `AlgEquiv.trans` symmetry for `DividedPowerAlgebra.prodEquiv`. -/
theorem prodEquiv_trans_comm :
    (prodEquiv R M N).trans
        (Algebra.TensorProduct.comm R (DividedPowerAlgebra R M) (DividedPowerAlgebra R N)) =
      (mapEquiv (LinearEquiv.prodComm R M N)).trans (prodEquiv R N M) :=
  AlgEquiv.ext comm_prodEquiv

end ProdEquiv

/-! ### 4. Homogeneous Künneth decomposition -/

section HomogeneousProdEquiv

variable (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private theorem homogeneousProj_of_mem_same {P : Type*} [AddCommMonoid P] [Module R P]
    {a : ℕ} {u : DividedPowerAlgebra R P} (hu : u ∈ homogeneousSubmodule (R := R) (M := P) a) :
    homogeneousProj R P a u = ⟨u, hu⟩ :=
  Subtype.ext <| (congrArg Subtype.val (homogeneousProj_apply a u)).trans
    (DirectSum.decompose_of_mem_same _ hu)

private theorem homogeneousProj_of_mem_ne {P : Type*} [AddCommMonoid P] [Module R P]
    {a b : ℕ} {u : DividedPowerAlgebra R P} (hu : u ∈ homogeneousSubmodule (R := R) (M := P) a)
    (hab : b ≠ a) :
    homogeneousProj R P b u = 0 :=
  Subtype.ext <| (congrArg Subtype.val (homogeneousProj_apply b u)).trans
    (DirectSum.decompose_of_mem_ne _ hu (Ne.symm hab))

private def homogeneousProdSummand (d : ℕ) (p : antidiagonal d) :
    homogeneousSubmodule (R := R) (M := M) p.1.1 ⊗[R]
      homogeneousSubmodule (R := R) (M := N) p.1.2 →ₗ[R]
        homogeneousSubmodule (R := R) (M := M × N) d :=
  LinearMap.codRestrict (homogeneousSubmodule (R := R) (M := M × N) d)
    ((homogeneousSubmodule (R := R) (M := M × N) (p.1.1 + p.1.2)).subtype ∘ₗ
      homogeneousProdMul R M N p.1.1 p.1.2)
    fun z ↦ SetLike.mem_of_subset
      (by rw [mem_antidiagonal.mp p.2]) (homogeneousProdMul R M N p.1.1 p.1.2 z).2

private def homogeneousProdForward (d : ℕ) :
    (⨁ p : antidiagonal d,
      homogeneousSubmodule (R := R) (M := M) p.1.1 ⊗[R]
        homogeneousSubmodule (R := R) (M := N) p.1.2) →ₗ[R]
      homogeneousSubmodule (R := R) (M := M × N) d :=
  DirectSum.toModule R (antidiagonal d) (homogeneousSubmodule (R := R) (M := M × N) d)
    (homogeneousProdSummand R M N d)

private def homogeneousProdInverse (d : ℕ) :
    homogeneousSubmodule (R := R) (M := M × N) d →ₗ[R]
      ⨁ p : antidiagonal d,
        homogeneousSubmodule (R := R) (M := M) p.1.1 ⊗[R]
          homogeneousSubmodule (R := R) (M := N) p.1.2 :=
  (∑ p : antidiagonal d,
    DirectSum.lof R (antidiagonal d)
      (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
        homogeneousSubmodule (R := R) (M := N) q.1.2) p ∘ₗ
      TensorProduct.map (homogeneousProj R M p.1.1) (homogeneousProj R N p.1.2)) ∘ₗ
    (prodEquiv R M N).toLinearMap ∘ₗ
    (homogeneousSubmodule (R := R) (M := M × N) d).subtype

private def kuennethSpan (d : ℕ) :
    Submodule R (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) :=
  Submodule.span R
    {w | ∃ (a b : ℕ) (_ : a + b = d) (u : DividedPowerAlgebra R M) (v : DividedPowerAlgebra R N),
      u ∈ homogeneousSubmodule (R := R) (M := M) a ∧
      v ∈ homogeneousSubmodule (R := R) (M := N) b ∧
      w = u ⊗ₜ[R] v}

private theorem mul_mem_kuennethSpan {d₁ d₂ : ℕ}
    {w₁ w₂ : DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N}
    (hw₁ : w₁ ∈ kuennethSpan R M N d₁) (hw₂ : w₂ ∈ kuennethSpan R M N d₂) :
    w₁ * w₂ ∈ kuennethSpan R M N (d₁ + d₂) := by
  induction hw₁ using Submodule.span_induction with
  | mem w₁ hw₁ =>
    obtain ⟨a₁, b₁, hd₁, u₁, v₁, hu₁, hv₁, rfl⟩ := hw₁
    induction hw₂ using Submodule.span_induction with
    | mem w₂ hw₂ =>
      obtain ⟨a₂, b₂, hd₂, u₂, v₂, hu₂, hv₂, rfl⟩ := hw₂
      refine Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, by omega, u₁ * u₂, v₁ * v₂,
        mul_mem_homogeneousSubmodule hu₁ hu₂, mul_mem_homogeneousSubmodule hv₁ hv₂, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

private theorem prodEquiv_mem_kuennethSpan {d : ℕ} {x : DividedPowerAlgebra R (M × N)}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := M × N) d) :
    prodEquiv R M N x ∈ kuennethSpan R M N d := by
  induction hx using homogeneousSubmodule_induction with
  | prod_dp l hl =>
    subst hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
      exact Submodule.subset_span ⟨0, 0, rfl, 1, 1, one_mem_homogeneousSubmodule,
        one_mem_homogeneousSubmodule, Algebra.TensorProduct.one_def⟩
    | cons nx tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, prodEquiv_dp]
      refine mul_mem_kuennethSpan R M N (Submodule.sum_mem _ fun p hp ↦ ?_) ih
      exact Submodule.subset_span ⟨p.1, p.2, mem_antidiagonal.mp hp, dp R p.1 nx.2.1,
        dp R p.2 nx.2.2, dp_mem_homogeneousSubmodule p.1 nx.2.1,
        dp_mem_homogeneousSubmodule p.2 nx.2.2, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

private theorem tmul_homogeneousProj_eq_zero_of_ne {d a b : ℕ} (p : antidiagonal d)
    {u : DividedPowerAlgebra R M} {v : DividedPowerAlgebra R N}
    (hu : u ∈ homogeneousSubmodule (R := R) (M := M) a)
    (hv : v ∈ homogeneousSubmodule (R := R) (M := N) b)
    (hne : p.1 ≠ (a, b)) :
    homogeneousProj R M p.1.1 u ⊗ₜ[R] homogeneousProj R N p.1.2 v = 0 := by
  rcases eq_or_ne p.1.1 a with ha | ha
  · rw [homogeneousProj_of_mem_ne R hv (fun hb ↦ hne (Prod.ext ha hb)), tmul_zero]
  · rw [homogeneousProj_of_mem_ne R hu ha, zero_tmul]

private theorem sum_proj_tmul_of_mem {d a b : ℕ} (hab : a + b = d)
    {u : DividedPowerAlgebra R M} {v : DividedPowerAlgebra R N}
    (hu : u ∈ homogeneousSubmodule (R := R) (M := M) a)
    (hv : v ∈ homogeneousSubmodule (R := R) (M := N) b) :
    (∑ p : antidiagonal d,
        (homogeneousProdForward R M N d
          (DirectSum.lof R (antidiagonal d)
            (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
              homogeneousSubmodule (R := R) (M := N) q.1.2) p
            (homogeneousProj R M p.1.1 u ⊗ₜ[R] homogeneousProj R N p.1.2 v)) :
          DividedPowerAlgebra R (M × N))) =
      (prodEquiv R M N).symm (u ⊗ₜ[R] v) := by
  let p₀ : antidiagonal d := ⟨(a, b), mem_antidiagonal.mpr hab⟩
  rw [sum_eq_single p₀]
  · simp only [homogeneousProdForward, DirectSum.toModule_lof, homogeneousProdSummand,
      LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      coe_homogeneousProdMul_tmul, p₀]
    rw [homogeneousProj_of_mem_same R hu, homogeneousProj_of_mem_same R hv, prodEquiv_symm_tmul]
  · intro p _ hne
    rw [tmul_homogeneousProj_eq_zero_of_ne R M N p hu hv (Subtype.coe_ne_coe.mpr hne), map_zero,
      map_zero, ZeroMemClass.coe_zero]
  · exact fun hmem ↦ absurd (mem_univ p₀) hmem

/-- **Homogeneous Künneth decomposition of divided power algebras**: for every degree `d : ℕ`,
assembling `DividedPowerAlgebra.homogeneousProdMul R M N a b` over `(a, b) ∈ Finset.antidiagonal d`
yields a canonical `R`-linear isomorphism
`(⨁ p : Finset.antidiagonal d, Γ_R^{p.1.1}(M) ⊗[R] Γ_R^{p.1.2}(N)) ≃ₗ[R] Γ_R^d(M × N)`. -/
def homogeneousProdEquiv (d : ℕ) :
    (⨁ p : antidiagonal d,
      homogeneousSubmodule (R := R) (M := M) p.1.1 ⊗[R]
        homogeneousSubmodule (R := R) (M := N) p.1.2) ≃ₗ[R]
      homogeneousSubmodule (R := R) (M := M × N) d :=
  LinearEquiv.ofLinearMap
    (homogeneousProdForward R M N d)
    (homogeneousProdInverse R M N d)
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      let F : DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N →ₗ[R]
          DividedPowerAlgebra R (M × N) :=
        (homogeneousSubmodule (R := R) (M := M × N) d).subtype ∘ₗ
          homogeneousProdForward R M N d ∘ₗ
          ∑ p : antidiagonal d,
            DirectSum.lof R (antidiagonal d)
              (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
                homogeneousSubmodule (R := R) (M := N) q.1.2) p ∘ₗ
              TensorProduct.map (homogeneousProj R M p.1.1) (homogeneousProj R N p.1.2)
      change F (prodEquiv R M N z.1) = z.1
      suffices hF : ∀ w ∈ kuennethSpan R M N d, F w = (prodEquiv R M N).symm w by
        rw [hF _ (prodEquiv_mem_kuennethSpan R M N z.2), AlgEquiv.symm_apply_apply]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, b, hab, u, v, hu, hv, rfl⟩ := hw
        simp only [F, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
          Submodule.subtype_apply, TensorProduct.map_tmul]
        exact sum_proj_tmul_of_mem R M N hab hu hv
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul r x _ hx => rw [map_smul, map_smul, hx])
    (DirectSum.linearMap_ext R fun p ↦ TensorProduct.ext' fun u v ↦ by
      simp only [homogeneousProdInverse, homogeneousProdForward, LinearMap.comp_apply,
        DirectSum.toModule_lof, homogeneousProdSummand, LinearMap.codRestrict_apply,
        Submodule.subtype_apply, coe_homogeneousProdMul_tmul, AlgEquiv.toLinearMap_apply,
        LinearMap.sum_apply, LinearMap.id_apply]
      rw [(prodEquiv_symm_tmul u.1 v.1).symm, AlgEquiv.apply_symm_apply, sum_eq_single p]
      · simp only [TensorProduct.map_tmul]
        rw [homogeneousProj_of_mem_same R u.2, homogeneousProj_of_mem_same R v.2]
      · intro q _ hne
        simp only [TensorProduct.map_tmul]
        rw [tmul_homogeneousProj_eq_zero_of_ne R M N q u.2 v.2 (Subtype.coe_ne_coe.mpr hne),
          map_zero]
      · exact fun hmem ↦ absurd (mem_univ p) hmem)

variable {R M N}

/-- Coercion to `DividedPowerAlgebra R (M × N)` of `homogeneousProdEquiv R M N d` on a summand
`DirectSum.lof ... p t` agrees with `homogeneousProdMul R M N p.1.1 p.1.2 t`. -/
theorem coe_homogeneousProdEquiv_lof (d : ℕ) (p : antidiagonal d)
    (t : homogeneousSubmodule (R := R) (M := M) p.1.1 ⊗[R]
      homogeneousSubmodule (R := R) (M := N) p.1.2) :
    (homogeneousProdEquiv R M N d
        (DirectSum.lof R (antidiagonal d)
          (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
            homogeneousSubmodule (R := R) (M := N) q.1.2) p t) :
      DividedPowerAlgebra R (M × N)) =
      (homogeneousProdMul R M N p.1.1 p.1.2 t : DividedPowerAlgebra R (M × N)) := by
  change (homogeneousProdForward R M N d _ : DividedPowerAlgebra R (M × N)) = _
  simp [homogeneousProdForward, homogeneousProdSummand]

@[simp, grind =]
theorem homogeneousProdEquiv_lof_tmul (d : ℕ) (p : antidiagonal d)
    (u : homogeneousSubmodule (R := R) (M := M) p.1.1)
    (v : homogeneousSubmodule (R := R) (M := N) p.1.2) :
    homogeneousProdEquiv R M N d
        (DirectSum.lof R (antidiagonal d)
          (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
            homogeneousSubmodule (R := R) (M := N) q.1.2) p (u ⊗ₜ[R] v)) =
      ⟨map R (LinearMap.inl R M N) u.1 * map R (LinearMap.inr R M N) v.1, by
        have hmem : map R (LinearMap.inl R M N) u.1 * map R (LinearMap.inr R M N) v.1 ∈
            homogeneousSubmodule (R := R) (M := M × N) (p.1.1 + p.1.2) :=
          mul_mem_homogeneousSubmodule (map_mem_homogeneousSubmodule (S := R) _ u.2)
            (map_mem_homogeneousSubmodule (S := R) _ v.2)
        rwa [mem_antidiagonal.mp p.2] at hmem⟩ := by
  ext
  rw [coe_homogeneousProdEquiv_lof, coe_homogeneousProdMul_tmul]

@[simp, grind =]
theorem homogeneousProdEquiv_symm_dp (d : ℕ) (m : M) (y : N) :
    (homogeneousProdEquiv R M N d).symm
        ⟨dp R d (m, y), dp_mem_homogeneousSubmodule d (m, y)⟩ =
      ∑ p : antidiagonal d,
        DirectSum.lof R (antidiagonal d)
          (fun q ↦ homogeneousSubmodule (R := R) (M := M) q.1.1 ⊗[R]
            homogeneousSubmodule (R := R) (M := N) q.1.2) p
          (⟨dp R p.1.1 m, dp_mem_homogeneousSubmodule p.1.1 m⟩ ⊗ₜ[R]
            ⟨dp R p.1.2 y, dp_mem_homogeneousSubmodule p.1.2 y⟩) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp only [map_sum, Submodule.coe_sum, homogeneousProdEquiv_lof_tmul, map_apply_dp,
    LinearMap.inl_apply, LinearMap.inr_apply]
  rw [sum_coe_sort (antidiagonal d) (fun p ↦ dp R p.1 (m, 0) * dp R p.2 (0, y)), ← dp_add,
    Prod.mk_add_mk, add_zero, zero_add]

end HomogeneousProdEquiv

/-! ### 5. Coproduct universal property on finite direct sums and products -/

section DirectSumCoproduct

variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [Fintype ι]
  (A : Type*) [CommSemiring A] [Algebra R A]

private def piLift (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A) :
    DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A :=
  lift'
    (f := fun nx : ℕ × (∀ i, M i) ↦ coeff nx.1 (∏ i : ι, dpSeries (φ i) (nx.2 i)))
    (fun x ↦ by
      rw [coeff_zero_eq_constantCoeff_apply, map_prod]
      exact prod_eq_one fun i _ ↦ constantCoeff_dpSeries (φ i) (x i))
    (fun n r x ↦ by
      have hresc : (∏ i : ι, dpSeries (φ i) ((r • x) i)) =
          rescale (algebraMap R A r) (∏ i : ι, dpSeries (φ i) (x i)) := by
        rw [map_prod]; exact prod_congr rfl fun i _ ↦ dpSeries_smul (φ i) r (x i)
      rw [hresc, coeff_rescale, ← map_pow, Algebra.smul_def])
    (fun m n x ↦ coeff_prod_dpSeries_mul φ univ x m n)
    (fun n u v ↦ by
      have hadd : (∏ i : ι, dpSeries (φ i) ((u + v) i)) =
          (∏ i : ι, dpSeries (φ i) (u i)) * (∏ i : ι, dpSeries (φ i) (v i)) := by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ dpSeries_add (φ i) (u i) (v i)
      rw [hadd, coeff_mul])

private theorem piLift_dp_single [DecidableEq ι] (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A)
    (i : ι) (n : ℕ) (m : M i) :
    piLift R M A φ (dp R n (Pi.single i m)) = φ i (dp R n m) := by
  rw [piLift, lift'_apply_dp]; dsimp only
  rw [prod_eq_single i]
  · rw [Pi.single_eq_same, coeff_dpSeries]
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, dpSeries_zero]
  · exact fun hi ↦ absurd (mem_univ i) hi

section Decidable

variable [DecidableEq ι]

/-- Coproduct universal property of `DividedPowerAlgebra` on a finite product `∀ i, M i`:
precomposing with `DividedPowerAlgebra.map R (LinearMap.single R M i)` defines a bijection between
`R`-algebra homomorphisms `DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A` into any commutative
`R`-algebra `A` and indexed families `∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A`. -/
def piAlgHomEquiv :
    (DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A) ≃
      ∀ i, (DividedPowerAlgebra R (M i) →ₐ[R] A) where
  toFun Φ i := Φ.comp (map R (LinearMap.single R M i))
  invFun := piLift R M A
  left_inv Φ := by
    refine algHom_ext fun n x ↦ ?_
    rw [piLift, lift'_apply_dp]
    have hx : x = ∑ i : ι, Pi.single i (x i) := (univ_sum_single x).symm
    have hser : dpSeries Φ x =
        ∏ i : ι, dpSeries (Φ.comp (map R (LinearMap.single R M i))) (x i) := by
      conv_lhs => rw [hx, dpSeries_sum]
      refine prod_congr rfl fun i _ ↦ ?_
      ext k
      rw [coeff_dpSeries, coeff_dpSeries, AlgHom.comp_apply, map_apply_dp, LinearMap.single_apply]
    dsimp only; rw [← hser, coeff_dpSeries]
  right_inv φ := funext fun i ↦ algHom_ext fun n m ↦ by
    rw [AlgHom.comp_apply, map_apply_dp, LinearMap.single_apply, piLift_dp_single]

/-- Defining equation for `DividedPowerAlgebra.piAlgHomEquiv` on an `R`-algebra morphism `Φ`. -/
theorem piAlgHomEquiv_def (Φ : DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A) :
    piAlgHomEquiv R M A Φ = fun i ↦ Φ.comp (map R (LinearMap.single R M i)) := by rfl

variable {R M A} in
@[simp, grind =]
theorem piAlgHomEquiv_apply (Φ : DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A) (i : ι) :
    piAlgHomEquiv R M A Φ i = Φ.comp (map R (LinearMap.single R M i)) := by rfl

variable {R M A} in
/-- Multinomial Cauchy expansion of `(piAlgHomEquiv R M A).symm φ` on `dp R n x`. -/
@[grind =]
theorem piAlgHomEquiv_symm_apply_dp (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A)
    (n : ℕ) (x : ∀ i, M i) :
    (piAlgHomEquiv R M A).symm φ (dp R n x) =
      ∑ l ∈ (univ : Finset ι).finsuppAntidiag n, ∏ i : ι, φ i (dp R (l i) (x i)) := by
  change piLift R M A φ (dp R n x) = _
  rw [piLift, lift'_apply_dp, coeff_prod]
  exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ coeff_dpSeries _ _ _

variable {R M A} in
@[simp, grind =]
theorem piAlgHomEquiv_symm_apply_dp_single
    (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A) (i : ι) (n : ℕ) (m : M i) :
    (piAlgHomEquiv R M A).symm φ (dp R n (Pi.single i m)) = φ i (dp R n m) :=
  piLift_dp_single R M A φ i n m

/-- Coproduct universal property of `DividedPowerAlgebra` on a finite direct sum `⨁ i, M i`:
precomposing with `DividedPowerAlgebra.map R (DirectSum.lof R ι M i)` defines a bijection between
`R`-algebra homomorphisms `DividedPowerAlgebra R (⨁ i, M i) →ₐ[R] A` into any commutative
`R`-algebra `A` and indexed families `∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A`. -/
def directSumAlgHomEquiv :
    (DividedPowerAlgebra R (⨁ i, M i) →ₐ[R] A) ≃
      ∀ i, (DividedPowerAlgebra R (M i) →ₐ[R] A) where
  toFun Φ i := Φ.comp (map R (DirectSum.lof R ι M i))
  invFun φ := (piLift R M A φ).comp (map R (DirectSum.linearEquivFunOnFintype R ι M).toLinearMap)
  left_inv Φ := by
    let ψ : DividedPowerAlgebra R (∀ i, M i) →ₐ[R] A :=
      Φ.comp (map R (DirectSum.linearEquivFunOnFintype R ι M).symm.toLinearMap)
    have hcomp : (fun i ↦ Φ.comp (map R (DirectSum.lof R ι M i))) =
        piAlgHomEquiv R M A ψ := funext fun i ↦ algHom_ext fun n m ↦ by simp [ψ, piAlgHomEquiv]
    refine algHom_ext fun n x ↦ ?_
    change piLift R M A (fun i ↦ Φ.comp (map R (DirectSum.lof R ι M i)))
        (map R (DirectSum.linearEquivFunOnFintype R ι M).toLinearMap (dp R n x)) = Φ (dp R n x)
    have hleft : piLift R M A (piAlgHomEquiv R M A ψ) = ψ := (piAlgHomEquiv R M A).left_inv ψ
    rw [hcomp, hleft, map_apply_dp]; simp [ψ]
  right_inv φ := funext fun i ↦ algHom_ext fun n m ↦ by
    change piLift R M A φ
        (map R (DirectSum.linearEquivFunOnFintype R ι M).toLinearMap
          (map R (DirectSum.lof R ι M i) (dp R n m))) = φ i (dp R n m)
    rw [map_apply_dp, map_apply_dp, LinearEquiv.coe_coe, DirectSum.linearEquivFunOnFintype_lof,
      piLift_dp_single]

/-- Defining equation for `DividedPowerAlgebra.directSumAlgHomEquiv` on an `R`-algebra morphism
`Φ`. -/
theorem directSumAlgHomEquiv_def (Φ : DividedPowerAlgebra R (⨁ i, M i) →ₐ[R] A) :
    directSumAlgHomEquiv R M A Φ = fun i ↦ Φ.comp (map R (DirectSum.lof R ι M i)) := by rfl

variable {R M A} in
@[simp, grind =]
theorem directSumAlgHomEquiv_apply (Φ : DividedPowerAlgebra R (⨁ i, M i) →ₐ[R] A) (i : ι) :
    directSumAlgHomEquiv R M A Φ i = Φ.comp (map R (DirectSum.lof R ι M i)) := by rfl

variable {R M A} in
/-- Multinomial Cauchy expansion of `(directSumAlgHomEquiv R M A).symm φ` on `dp R n x`. -/
@[grind =]
theorem directSumAlgHomEquiv_symm_apply_dp (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A)
    (n : ℕ) (x : ⨁ i, M i) :
    (directSumAlgHomEquiv R M A).symm φ (dp R n x) =
      ∑ l ∈ (univ : Finset ι).finsuppAntidiag n, ∏ i : ι, φ i (dp R (l i) (x i)) := by
  change (piLift R M A φ)
      (map R (DirectSum.linearEquivFunOnFintype R ι M).toLinearMap (dp R n x)) = _
  rw [map_apply_dp]
  exact piAlgHomEquiv_symm_apply_dp φ n (DirectSum.linearEquivFunOnFintype R ι M x)

variable {R M A} in
@[simp, grind =]
theorem directSumAlgHomEquiv_symm_apply_dp_lof
    (φ : ∀ i, DividedPowerAlgebra R (M i) →ₐ[R] A) (i : ι) (n : ℕ) (m : M i) :
    (directSumAlgHomEquiv R M A).symm φ (dp R n (DirectSum.lof R ι M i m)) =
      φ i (dp R n m) := by
  change (piLift R M A φ)
      (map R (DirectSum.linearEquivFunOnFintype R ι M).toLinearMap
        (dp R n (DirectSum.lof R ι M i m))) = _
  rw [map_apply_dp, LinearEquiv.coe_coe, DirectSum.linearEquivFunOnFintype_lof, piLift_dp_single]

end Decidable

end DirectSumCoproduct

/-! ### 6. Non-vacuity and non-tautology witnesses over `ℤ` -/

section NonVacuity

/-- Explicit degree-two expansion of `prodEquiv ℤ ℤ ℤ` at `(1, 1) ∈ ℤ × ℤ`, exhibiting all three
Cauchy terms `dp ℤ 2 1 ⊗ₜ 1 + dp ℤ 1 1 ⊗ₜ dp ℤ 1 1 + 1 ⊗ₜ dp ℤ 2 1`. -/
theorem prodEquiv_int_dp_two_one_one :
    prodEquiv ℤ ℤ ℤ (dp ℤ 2 (1, 1)) =
      dp ℤ 2 1 ⊗ₜ[ℤ] 1 + dp ℤ 1 1 ⊗ₜ[ℤ] dp ℤ 1 1 + 1 ⊗ₜ[ℤ] dp ℤ 2 1 := by
  have hant : (antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  have hdisj1 : ((0, 2) : ℕ × ℕ) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  have hdisj2 : ((1, 1) : ℕ × ℕ) ∉ ({(2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [prodEquiv_dp, hant, sum_insert hdisj1, sum_insert hdisj2, sum_singleton]
  dsimp only
  rw [dp_zero]
  abel

private def intDegOneFun (nm : ℕ × ℤ) : TrivSqZeroExt ℤ ℤ :=
  match nm.1 with
  | 0 => 1
  | 1 => TrivSqZeroExt.inr nm.2
  | _ + 2 => 0

private theorem intDegOneFun_zero (m : ℤ) : intDegOneFun (0, m) = 1 := rfl

private theorem intDegOneFun_smul (n : ℕ) (r m : ℤ) :
    intDegOneFun (n, r • m) = r ^ n • intDegOneFun (n, m) := by
  match n with
  | 0 | _ + 2 => simp [intDegOneFun]
  | 1 => ext <;> simp [intDegOneFun]

private theorem intDegOneFun_mul (n p : ℕ) (m : ℤ) :
    intDegOneFun (n, m) * intDegOneFun (p, m) =
      (n + p).choose n • intDegOneFun (n + p, m) := by
  match n, p with
  | 0, _ | _ + 1, 0 | 1, 1 => simp [intDegOneFun]
  | 1, p + 2 => rw [show 1 + (p + 2) = (p + 1) + 2 by omega]; simp [intDegOneFun]
  | n + 2, p + 1 => rw [show n + 2 + (p + 1) = (n + p + 1) + 2 by omega]; simp [intDegOneFun]

private theorem intDegOneFun_add (n : ℕ) (u v : ℤ) :
    intDegOneFun (n, u + v) =
      ∑ kl ∈ antidiagonal n, intDegOneFun (kl.1, u) * intDegOneFun (kl.2, v) := by
  match n with
  | 0 => simp [intDegOneFun]
  | 1 => ext <;> simp [intDegOneFun, Nat.antidiagonal_succ, add_comm]
  | n + 2 =>
    rw [eq_comm]
    refine sum_eq_zero fun kl hkl ↦ ?_
    have hsum := mem_antidiagonal.mp hkl
    match kl with
    | (0, l) =>
      obtain rfl : l = n + 2 := by omega
      simp [intDegOneFun]
    | (k + 1, 0) =>
      obtain rfl : k = n + 1 := by omega
      simp [intDegOneFun]
    | (1, 1) | (1, _ + 2) | (_ + 2, _ + 1) => simp [intDegOneFun]

private def intDegOneAlgHom : DividedPowerAlgebra ℤ ℤ →ₐ[ℤ] TrivSqZeroExt ℤ ℤ :=
  lift' (f := intDegOneFun) intDegOneFun_zero intDegOneFun_smul intDegOneFun_mul intDegOneFun_add

private theorem intDegOneAlgHom_dp (n : ℕ) (m : ℤ) :
    intDegOneAlgHom (dp ℤ n m) = intDegOneFun (n, m) :=
  lift'_apply_dp ..

/-- Non-tautology witness over `ℤ`: the cross term `dp ℤ 1 1 ⊗ₜ[ℤ] dp ℤ 1 1` is nonzero, so
`prodEquiv ℤ ℤ ℤ (dp ℤ 2 (1, 1))` is strictly distinct from the unmixed sum
`dp ℤ 2 1 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] dp ℤ 2 1`. -/
theorem prodEquiv_int_dp_two_one_one_ne_add :
    prodEquiv ℤ ℤ ℤ (dp ℤ 2 (1, 1)) ≠ dp ℤ 2 1 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] dp ℤ 2 1 := by
  have h0 : (intDegOneAlgHom (1 : DividedPowerAlgebra ℤ ℤ)).snd = 0 := by
    rw [map_one]; exact TrivSqZeroExt.snd_one
  have h1 : (intDegOneAlgHom (dp ℤ 1 1)).snd = 1 := by rw [intDegOneAlgHom_dp]; rfl
  have h2 : (intDegOneAlgHom (dp ℤ 2 1)).snd = 0 := by rw [intDegOneAlgHom_dp]; rfl
  let π₁ : DividedPowerAlgebra ℤ ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun u ↦ (intDegOneAlgHom u).snd
      map_add' := fun u v ↦ by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r u ↦ by rw [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply] }
  let B : DividedPowerAlgebra ℤ ℤ ⊗[ℤ] DividedPowerAlgebra ℤ ℤ →ₗ[ℤ] ℤ :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun u v ↦ π₁ u * π₁ v)
      (fun u₁ u₂ v ↦ by rw [map_add, add_mul])
      (fun r u v ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun u v₁ v₂ ↦ by rw [map_add, mul_add])
      (fun r u v ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))
  intro h
  have hB := congrArg B h
  rw [prodEquiv_int_dp_two_one_one, map_add, map_add, map_add] at hB
  have ht20 : B (dp ℤ 2 1 ⊗ₜ[ℤ] 1) = 0 := by
    change (intDegOneAlgHom (dp ℤ 2 1)).snd * (intDegOneAlgHom 1).snd = 0
    rw [h2, h0, mul_zero]
  have ht11 : B (dp ℤ 1 1 ⊗ₜ[ℤ] dp ℤ 1 1) = 1 := by
    change (intDegOneAlgHom (dp ℤ 1 1)).snd * (intDegOneAlgHom (dp ℤ 1 1)).snd = 1
    rw [h1, mul_one]
  have ht02 : B (1 ⊗ₜ[ℤ] dp ℤ 2 1) = 0 := by
    change (intDegOneAlgHom 1).snd * (intDegOneAlgHom (dp ℤ 2 1)).snd = 0
    rw [h0, h2, zero_mul]
  rw [ht20, ht11, ht02] at hB
  omega

end NonVacuity

end DividedPowerAlgebra
