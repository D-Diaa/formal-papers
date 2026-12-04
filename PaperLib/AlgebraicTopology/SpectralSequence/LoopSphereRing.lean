module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.RingTheory.DividedPowerAlgebra.Init

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower
import TauCeti.RingTheory.DividedPowers.Associative

/-!
# Transgression Derivations and Divided-Power Cohomology Rings of Loop Spheres

This module develops graded transgression derivations and the divided-power and
exterior--divided-power algebra structure of the cohomology rings of loop spheres $\Omega S^{2m+1}$
and $\Omega S^{2m}$, together with the characteristic-zero versus prime-characteristic dichotomy:

1. **Graded transgression derivations**: `DividedPowerAlgebra.IsTransgressionDerivation` packages
   degree-$(-s)$ $R$-linear maps satisfying the Koszul graded Leibniz rule on $\mathbb{N}$-graded
   $R$-algebras, together with positive and negative `[Nontrivial R]` witnesses on $\Lambda_R(R)$.
2. **Odd-sphere divided-power law ($S^{2m+1}$)**: even-step ($s = 2m$) transgression derivations
   injective in positive multiples of $2m$ force $y_1 y_k = (k + 1) y_{k+1}$, $y_1^k = k!\, y_k$,
   and $y_k y_l = \binom{k+l}{k} y_{k+l}$, inducing $\Gamma_R(R) \simeq_R A$.
3. **Even-sphere exterior--divided-power law ($S^{2m}$)**: odd-step ($s = 2m - 1$) transgression
   derivations force $e_1 e_{2k} = e_{2k+1}$, $e_1 e_{2k+1} = 0$, and $e_{2k} e_{2l} =
   \binom{k+l}{k} e_{2(k+l)}$, inducing $\Lambda_R(R) \otimes_R \Gamma_R(R) \simeq_R A$.
4. **Rational polynomial equivalence versus modular nilpotence**: $R[X] \simeq_R \Gamma_R(R)$ over
   $\mathbb{Q}$-algebras, whereas $\gamma_1(1)^p = 0 \neq \gamma_p(1)$ in prime characteristic $p$.

## Main declarations

- **Transgression derivations**: `DividedPowerAlgebra.IsTransgressionDerivation`,
  `isTransgressionDerivation_iff`, `IsTransgressionDerivation.map_one`,
  `IsTransgressionDerivation.map_algebraMap`, `exists_nontrivial_isTransgressionDerivation`,
  `exists_nontrivial_not_isTransgressionDerivation`.
- **Odd-sphere divided-power ring**: `DividedPowerAlgebra.evenTransgression_one_mul_eq_succ_nsmul`,
  `evenTransgression_one_pow_eq_factorial_nsmul`, `evenTransgression_mul_eq_choose_nsmul`,
  `evenTransgressionAlgEquiv`, `evenTransgressionAlgEquiv_dp`.
- **Even-sphere exterior--divided-power ring**:
  `DividedPowerAlgebra.oddTransgression_sq_eq_zero_of_koszul`, `mem_center_of_koszul_even`,
  `oddTransgression_mul_even_eq_succ`, `oddTransgression_mul_odd_eq_zero`,
  `oddTransgression_even_mul_even_eq_choose_nsmul`, `oddTransgression_two_mul_even_eq_succ_nsmul`,
  `oddTransgressionAlgEquiv`, `oddTransgressionAlgEquiv_tmul_ι_one`,
  `oddTransgressionAlgEquiv_one_tmul_dp`.
- **Characteristic dichotomy**: `DividedPowerAlgebra.polynomialAlgEquivDividedPowerAlgebra`,
  `polynomialAlgEquivDividedPowerAlgebra_X`, `dp_one_pow_charP_eq_zero`, `dp_one_ne_zero`.
-/

public section
noncomputable section

/-! ## Multiplicative Transgression Derivations and Divided-Power Cohomology Rings -/

namespace DividedPowerAlgebra

section Transgression

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A graded transgression derivation of step $s \in \mathbb{N}$ on an $\mathbb{N}$-graded
$R$-algebra $A = \bigoplus_{n \in \mathbb{N}} \mathcal{A}_n$ is an $R$-linear map
$\tau : A \to_R A$ vanishing below degree $s$, lowering degree by $s$ in degrees $\ge s$, and
satisfying $\tau(ab) = \tau(a) b + (-1)^p a \tau(b)$ for $a \in \mathcal{A}_p$. -/
class IsTransgressionDerivation (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (s : ℕ)
    (τ : A →ₗ[R] A) : Prop where
  /-- Vanishing in degrees strictly below the step `s`. -/
  map_eq_zero_of_lt {n : ℕ} : n < s → ∀ {a : A}, a ∈ 𝒜 n → τ a = 0
  /-- Degree shift by `-s` in degrees `n ≥ s`. -/
  map_mem_sub {n : ℕ} : s ≤ n → ∀ {a : A}, a ∈ 𝒜 n → τ a ∈ 𝒜 (n - s)
  /-- Koszul graded Leibniz rule on homogeneous left factors. -/
  map_mul_of_mem {p : ℕ} {a : A} :
    a ∈ 𝒜 p → ∀ b : A, τ (a * b) = τ a * b + ((-1 : ℤ) ^ p) • (a * τ b)

/-- Explicit characterization of `IsTransgressionDerivation`. -/
@[simp, grind =]
theorem isTransgressionDerivation_iff (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (s : ℕ)
    (τ : A →ₗ[R] A) :
    IsTransgressionDerivation 𝒜 s τ ↔
      (∀ {n : ℕ}, n < s → ∀ {a : A}, a ∈ 𝒜 n → τ a = 0) ∧
      (∀ {n : ℕ}, s ≤ n → ∀ {a : A}, a ∈ 𝒜 n → τ a ∈ 𝒜 (n - s)) ∧
      (∀ {p : ℕ} {a : A}, a ∈ 𝒜 p → ∀ b : A,
        τ (a * b) = τ a * b + ((-1 : ℤ) ^ p) • (a * τ b)) :=
  ⟨fun h ↦ ⟨fun hn _ ha ↦ h.map_eq_zero_of_lt hn ha,
    fun hn _ ha ↦ h.map_mem_sub hn ha, fun ha b ↦ h.map_mul_of_mem ha b⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsTransgressionDerivation

/-- Every transgression derivation vanishes on $1$. -/
theorem map_one (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (s : ℕ) (τ : A →ₗ[R] A)
    [h : IsTransgressionDerivation 𝒜 s τ] : τ 1 = 0 := by
  simpa using (h.map_mul_of_mem (SetLike.one_mem_graded 𝒜) (1 : A)).symm

/-- Every transgression derivation vanishes on $\mathrm{algebraMap}_R^A(r)$. -/
theorem map_algebraMap (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (s : ℕ) (τ : A →ₗ[R] A)
    [IsTransgressionDerivation 𝒜 s τ] (r : R) : τ (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, τ.map_smul, map_one 𝒜 s τ, smul_zero]

end IsTransgressionDerivation
end Transgression

section BasisAndWitnesses

private def finTwoEquivFinsetUnit : Fin 2 ≃ Finset Unit where
  toFun i := if i = 0 then ∅ else {()}
  invFun s := if () ∈ s then 1 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv s := by ext u; cases u; by_cases h : () ∈ s <;> simp [h]

private def exteriorOneBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 2) R (ExteriorAlgebra R R) :=
  ((Module.Basis.singleton Unit R).ExteriorAlgebra).reindex finTwoEquivFinsetUnit.symm

private lemma exteriorOneBasis_zero (R : Type*) [CommRing R] : exteriorOneBasis R 0 = 1 := by
  rw [exteriorOneBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  change (Module.Basis.singleton Unit R).ExteriorAlgebra ∅ = 1
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Module.Basis.singleton Unit R) (n := 0) (by simp)]
  rfl

private lemma exteriorOneBasis_one (R : Type*) [CommRing R] :
    exteriorOneBasis R 1 = ExteriorAlgebra.ι R 1 := by
  rw [exteriorOneBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  change (Module.Basis.singleton Unit R).ExteriorAlgebra {()} = ExteriorAlgebra.ι R 1
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Module.Basis.singleton Unit R) (n := 1) (by simp)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]

private lemma exteriorPower_eq_bot_of_two_le (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (⋀[R]^n R : Submodule R (ExteriorAlgebra R R)) = ⊥ := by
  rw [ExteriorAlgebra.exteriorPower]; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    rw [zero_add, pow_two, eq_bot_iff, Submodule.mul_le]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [show x = x • (1 : R) from (mul_one x).symm, show y = y • (1 : R) from (mul_one y).symm,
      map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
    exact Submodule.zero_mem ⊥
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, ih (by omega), Submodule.bot_mul]

/-- Non-vacuity witness: over any nontrivial commutative ring $R$, $\Lambda_R(R)$ admits a nonzero
transgression derivation of step $1$. -/
theorem exists_nontrivial_isTransgressionDerivation (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ τ : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R,
      τ ≠ 0 ∧ IsTransgressionDerivation (fun i : ℕ ↦ (⋀[R]^i R)) 1 τ := by
  let b := exteriorOneBasis R
  let τ : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R :=
    b.constr R (fun i : Fin 2 ↦ if i = 0 then (0 : ExteriorAlgebra R R) else 1)
  have hτ0 : τ 1 = 0 := by rw [← exteriorOneBasis_zero R]; simp [τ, b]
  have hτ1 : τ (ExteriorAlgebra.ι R 1) = 1 := by rw [← exteriorOneBasis_one R]; simp [τ, b]
  refine ⟨τ, fun h0 ↦ one_ne_zero (hτ1.symm.trans (by simp [h0])), ⟨?_, ?_, ?_⟩⟩
  · intro n hn a ha; obtain rfl : n = 0 := by omega
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at ha; obtain ⟨r, rfl⟩ := ha
    rw [Algebra.algebraMap_eq_smul_one, τ.map_smul, hτ0, smul_zero]
  · intro n _ a ha
    by_cases hn1 : n = 1
    · subst hn1; rw [ExteriorAlgebra.exteriorPower, pow_one] at ha; obtain ⟨r, rfl⟩ := ha
      rw [show r = r • (1 : R) from (mul_one r).symm, map_smul, τ.map_smul, hτ1, Nat.sub_self,
        ← Algebra.algebraMap_eq_smul_one]
      exact SetLike.algebraMap_mem_graded (fun i : ℕ ↦ (⋀[R]^i R)) r
    · rw [exteriorPower_eq_bot_of_two_le R (by omega), Submodule.mem_bot] at ha
      rw [ha, map_zero]; exact Submodule.zero_mem _
  · intro p a ha x
    rw [show x = b.repr x 0 • (1 : ExteriorAlgebra R R) + b.repr x 1 • ExteriorAlgebra.ι R 1 by
      conv_lhs => rw [← b.sum_repr x]
      rw [Fin.sum_univ_two, exteriorOneBasis_zero, exteriorOneBasis_one]]
    by_cases hp0 : p = 0
    · subst hp0; rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at ha
      obtain ⟨r, rfl⟩ := ha
      simp [Algebra.algebraMap_eq_smul_one, smul_add, hτ0, hτ1, smul_smul, mul_comm]
    · by_cases hp1 : p = 1
      · subst hp1; rw [ExteriorAlgebra.exteriorPower, pow_one] at ha; obtain ⟨r, rfl⟩ := ha
        rw [show r = r • (1 : R) from (mul_one r).symm, map_smul]; simp [mul_add, hτ0, hτ1]
      · rw [exteriorPower_eq_bot_of_two_le R (by omega), Submodule.mem_bot] at ha; simp [ha]

/-- Negative witness: on $\Lambda_R(R)$ over any nontrivial commutative ring $R$, the identity map
is nonzero and is *not* a transgression derivation of step $1$. -/
theorem exists_nontrivial_not_isTransgressionDerivation (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ τ : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R,
      τ ≠ 0 ∧ ¬ IsTransgressionDerivation (fun i : ℕ ↦ (⋀[R]^i R)) 1 τ := by
  refine ⟨LinearMap.id, fun h0 ↦ ?_, fun _ ↦
    one_ne_zero (IsTransgressionDerivation.map_one (fun i : ℕ ↦ (⋀[R]^i R)) 1 LinearMap.id)⟩
  have h1 : (1 : ExteriorAlgebra R R) = 0 := by
    simpa using LinearMap.congr_fun h0 (1 : ExteriorAlgebra R R)
  exact one_ne_zero h1

private def dpCoord (R : Type*) [CommRing R] (k : ℕ) : DividedPowerAlgebra R R →ₗ[R] R :=
  (PiTensorProduct.lift (MultilinearMap.mkPiRing R (Fin k) (1 : R))).comp
    ((toTensorPower k).comp (homogeneousProj R R k))

private lemma dpCoord_dp_one (R : Type*) [CommRing R] (k n : ℕ) :
    dpCoord R k (dp R n (1 : R)) = if n = k then 1 else 0 := by
  dsimp only [dpCoord, LinearMap.comp_apply]
  by_cases hnk : n = k
  · subst hnk; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [show homogeneousProj R R n (dp R n (1 : R)) =
      ⟨dp R n (1 : R), dp_mem_homogeneousSubmodule n (1 : R)⟩ by simp, toTensorPower_dp]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hnk h).elim,
      show homogeneousProj R R k (dp R n (1 : R)) = 0 by
        simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)], map_zero, map_zero]

private def dpOneBasis (R : Type*) [CommRing R] : Module.Basis ℕ R (DividedPowerAlgebra R R) :=
  Module.Basis.mk
    (linearIndependent_iff'.2 fun s g hg i hi ↦ by
      have h := congrArg (dpCoord R i) hg; rw [map_sum, map_zero] at h
      refine (?_ : ∑ j ∈ s, dpCoord R i (g j • dp R j (1 : R)) = g i).symm.trans h
      calc ∑ j ∈ s, dpCoord R i (g j • dp R j (1 : R))
          = ∑ j ∈ s, if j = i then g j else 0 := Finset.sum_congr rfl fun j _ ↦ by
              rw [map_smul, dpCoord_dp_one]; by_cases hji : j = i <;> simp [hji]
        _ = g i := by simp [hi])
    (by
      let S : Submodule R (DividedPowerAlgebra R R) :=
        Submodule.span R (Set.range fun j : ℕ ↦ dp R j (1 : R))
      change ⊤ ≤ S
      have hmem : ∀ x : DividedPowerAlgebra R R, x ∈ S := fun x ↦ by
        induction x using DividedPowerAlgebra.induction_on with
        | C r =>
          rw [show algebraMap R (DividedPowerAlgebra R R) r = r • dp R 0 (1 : R) by
            rw [dp_zero, Algebra.algebraMap_eq_smul_one]]
          exact Submodule.smul_mem S r (Submodule.subset_span ⟨0, rfl⟩)
        | add _ _ hf hg => exact Submodule.add_mem S hf hg
        | dp f n r hf =>
          rw [show r = r • (1 : R) from (mul_one r).symm, dp_smul, mul_smul_comm]
          refine Submodule.smul_mem S (r ^ n) ?_
          refine Submodule.span_induction (p := fun z _ ↦ z * dp R n (1 : R) ∈ S)
            (fun _ hz ↦ ?_) (by simp)
            (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem S ha hb)
            (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem S c ha) hf
          obtain ⟨k, rfl⟩ := hz; rw [dp_mul]
          exact nsmul_mem
            (Submodule.subset_span (s := Set.range fun j : ℕ ↦ dp R j (1 : R)) ⟨k + n, rfl⟩) _
      exact fun x _ ↦ hmem x)

private lemma dpOneBasis_apply (R : Type*) [CommRing R] (k : ℕ) :
    dpOneBasis R k = dp R k (1 : R) := Module.Basis.mk_apply _ _ k

private def gradedStepBasis {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {s : ℕ} (hs : 1 ≤ s)
    (b : ∀ k : ℕ, Module.Basis Unit R (𝒜 (s * k))) (hbot : ∀ n : ℕ, ¬ (s ∣ n) → 𝒜 n = ⊥) :
    Module.Basis ℕ R A := by
  let b_deg : ∀ n : ℕ, Module.Basis {k : ℕ // s * k = n} R (𝒜 n) := fun n ↦
    if hdvd : s ∣ n then
      let k₀ : {k : ℕ // s * k = n} := ⟨n / s, Nat.mul_div_cancel' hdvd⟩
      ((b k₀.1).map (LinearEquiv.ofEq _ _ (congrArg 𝒜 k₀.2))).reindex
        { toFun := fun _ ↦ k₀, invFun := fun _ ↦ ()
          left_inv := fun u ↦ by cases u; rfl
          right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext
            (Nat.eq_of_mul_eq_mul_left (by omega) (hk.trans k₀.2.symm)).symm }
    else
      have : IsEmpty {k : ℕ // s * k = n} := ⟨fun ⟨k, hk⟩ ↦ hdvd ⟨k, hk.symm⟩⟩
      Module.Basis.mk (v := isEmptyElim) linearIndependent_empty_type (by
        rintro ⟨x, hx⟩ -; have hx' : x ∈ (⊥ : Submodule R A) := hbot n hdvd ▸ hx
        rw [Submodule.mem_bot] at hx'; subst hx'; exact Submodule.zero_mem _)
  exact ((DirectSum.Decomposition.isInternal 𝒜).collectedBasis b_deg).reindex
    { toFun := fun p ↦ p.2.1, invFun := fun k ↦ ⟨s * k, ⟨k, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hk⟩⟩ ↦ by subst hk; rfl, right_inv := fun _ ↦ rfl }

private lemma gradedStepBasis_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {s : ℕ} (hs : 1 ≤ s)
    (b : ∀ k : ℕ, Module.Basis Unit R (𝒜 (s * k)))
    (hbot : ∀ n : ℕ, ¬ (s ∣ n) → 𝒜 n = ⊥) (k : ℕ) :
    gradedStepBasis 𝒜 hs b hbot k = (b k () : A) := by
  have hdvd : s ∣ s * k := dvd_mul_right s k
  simp only [gradedStepBasis, Module.Basis.reindex_apply, Equiv.coe_fn_symm_mk,
    DirectSum.IsInternal.collectedBasis_coe, hdvd, ↓reduceDIte, Module.Basis.map_apply]
  change (b (s * k / s) () : A) = (b k () : A); rw [Nat.mul_div_right k (by omega)]

private def liftDividedPowerComm (R : Type*) {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (y : ℕ → B) (hy0 : y 0 = 1)
    (hymul : ∀ k l : ℕ, y k * y l = (Nat.choose (k + l) k) • y (k + l)) :
    DividedPowerAlgebra R R →ₐ[R] B :=
  lift' (f := fun nm ↦ nm.2 ^ nm.1 • y nm.1) (fun _ ↦ by simp [hy0])
    (fun n r s ↦ by
      change (r • s) ^ n • y n = r ^ n • (s ^ n • y n); rw [smul_eq_mul, mul_pow, mul_smul])
    (fun n p _ ↦ by rw [smul_mul_smul_comm, hymul n p, ← pow_add, smul_comm])
    (fun n u v ↦ by
      dsimp only; rw [add_pow, Finset.sum_smul, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ (u ^ k * v ^ l * (n.choose k : R)) • y n)]
      refine Finset.sum_congr rfl fun ⟨k, l⟩ hk ↦ ?_
      have hkl := Finset.mem_antidiagonal.mp hk; subst hkl; dsimp only
      rw [smul_mul_smul_comm, hymul k l, mul_smul, Nat.cast_smul_eq_nsmul])

private lemma bijective_of_basis_map_eq {R B C : Type*} [CommRing R] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] (bB : Module.Basis ℕ R B) (bC : Module.Basis ℕ R C)
    (φ : B →ₐ[R] C) (hφ : ∀ k : ℕ, φ (bB k) = bC k) : Function.Bijective φ := by
  have heq : φ.toLinearMap = (bB.equiv bC (Equiv.refl ℕ)).toLinearMap :=
    bB.ext fun k ↦ by simp [hφ k]
  rw [show (φ : B → C) = bB.equiv bC (Equiv.refl ℕ) from congrArg DFunLike.coe heq]
  exact (bB.equiv bC (Equiv.refl ℕ)).bijective

end BasisAndWitnesses

section EvenStep

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {m : ℕ} {τ : A →ₗ[R] A} [hτ : IsTransgressionDerivation 𝒜 (2 * m) τ]
  (hinj : ∀ k : ℕ, 1 ≤ k → Set.InjOn τ (𝒜 (2 * m * k)))
  (y : ℕ → A) (hy_mem : ∀ k : ℕ, y k ∈ 𝒜 (2 * m * k))
  (hy_zero : y 0 = 1) (hy_step : ∀ k : ℕ, τ (y (k + 1)) = y k)

include hinj hy_mem hy_zero hy_step

/-- In an even-step transgression system ($s = 2m$) with $\tau(y_{k+1}) = y_k$ and $y_0 = 1$,
injectivity of $\tau$ in positive multiples of $2m$ forces $y_1 y_k = (k + 1) y_{k+1}$. -/
theorem evenTransgression_one_mul_eq_succ_nsmul (k : ℕ) :
    y 1 * y k = (k + 1) • y (k + 1) := by
  induction k with
  | zero => rw [hy_zero, mul_one, zero_add, one_nsmul]
  | succ k ih =>
    have hdeg : 2 * m * 1 + 2 * m * (k + 1) = 2 * m * (k + 2) := by ring
    refine hinj (k + 2) (by omega) (hdeg ▸ SetLike.mul_mem_graded (hy_mem 1) (hy_mem (k + 1)))
      (nsmul_mem (hy_mem (k + 2)) (k + 2)) ?_
    have hsign : ((-1 : ℤ) ^ (2 * m * 1)) = 1 := by rw [mul_one, pow_mul, neg_one_sq, one_pow]
    rw [hτ.map_mul_of_mem (hy_mem 1), hsign, one_zsmul, (hy_step 0).trans hy_zero, one_mul,
      hy_step k, ih, map_nsmul, hy_step (k + 1), add_nsmul (m := k + 1) (n := 1),
      one_nsmul, add_comm]

/-- In an even-step transgression system, $y_1^k = k! \, y_k$ for every $k \in \mathbb{N}$. -/
theorem evenTransgression_one_pow_eq_factorial_nsmul (k : ℕ) :
    y 1 ^ k = k.factorial • y k := by
  induction k with
  | zero => simp [hy_zero]
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm,
      evenTransgression_one_mul_eq_succ_nsmul hinj y hy_mem hy_zero hy_step k,
      ← mul_nsmul', Nat.mul_comm, Nat.factorial_succ]

/-- Even-step divided-power law: $y_k y_l = \binom{k+l}{k} y_{k+l}$. -/
theorem evenTransgression_mul_eq_choose_nsmul (k l : ℕ) :
    y k * y l = (Nat.choose (k + l) k) • y (k + l) := by
  induction k generalizing l with
  | zero => simp [hy_zero]
  | succ k ih =>
    induction l with
    | zero => simp [hy_zero]
    | succ l ihl =>
      have hdeg : 2 * m * (k + 1) + 2 * m * (l + 1) = 2 * m * (k + 1 + (l + 1)) := by ring
      refine hinj (k + 1 + (l + 1)) (by omega)
        (hdeg ▸ SetLike.mul_mem_graded (hy_mem (k + 1)) (hy_mem (l + 1)))
        (nsmul_mem (hy_mem _) _) ?_
      have hsign : ((-1 : ℤ) ^ (2 * m * (k + 1))) = 1 := by
        rw [mul_assoc, pow_mul, neg_one_sq, one_pow]
      rw [hτ.map_mul_of_mem (hy_mem (k + 1)), hsign, one_zsmul, hy_step k, hy_step l,
        ih (l + 1), ihl, map_nsmul, show k + 1 + (l + 1) = (k + l + 1) + 1 by omega,
        hy_step (k + l + 1), show k + (l + 1) = k + l + 1 by omega,
        show k + 1 + l = k + l + 1 by omega, ← add_nsmul, ← Nat.choose_succ_succ (k + l + 1) k]

end EvenStep

section EvenEquiv

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {m : ℕ} (hm : 1 ≤ m) {τ : A →ₗ[R] A} [IsTransgressionDerivation 𝒜 (2 * m) τ]
  (hinj : ∀ k : ℕ, 1 ≤ k → Set.InjOn τ (𝒜 (2 * m * k)))
  (y : ℕ → A) (hy_mem : ∀ k : ℕ, y k ∈ 𝒜 (2 * m * k))
  (hy_zero : y 0 = 1) (hy_step : ∀ k : ℕ, τ (y (k + 1)) = y k)
  (b : ∀ k : ℕ, Module.Basis Unit R (𝒜 (2 * m * k))) (hb : ∀ k : ℕ, (b k () : A) = y k)
  (hbot : ∀ n : ℕ, ¬ (2 * m ∣ n) → 𝒜 n = ⊥)

/-- Odd-sphere divided-power theorem: an even-step transgression system ($s = 2m$, $m \ge 1$) with
graded rank-one basis $\{y_k\}$ in degrees $2mk$ induces $\Gamma_R(R) \simeq_R A$ sending
$\gamma_k(r) \mapsto r^k y_k$. -/
def evenTransgressionAlgEquiv : DividedPowerAlgebra R R ≃ₐ[R] A :=
  AlgEquiv.ofBijective
    (liftDividedPowerComm R y hy_zero
      (evenTransgression_mul_eq_choose_nsmul (𝒜 := 𝒜) (m := m) (τ := τ)
        hinj y hy_mem hy_zero hy_step))
    (bijective_of_basis_map_eq (dpOneBasis R) (gradedStepBasis 𝒜 (s := 2 * m) (by omega) b hbot) _
      fun k ↦ by
        rw [dpOneBasis_apply, gradedStepBasis_apply, hb, liftDividedPowerComm, lift'_apply_dp]
        simp)

/-- Evaluation of `evenTransgressionAlgEquiv` on the divided-power generator $\gamma_k(r)$. -/
@[simp]
lemma evenTransgressionAlgEquiv_dp (k : ℕ) (r : R) :
    evenTransgressionAlgEquiv hm hinj y hy_mem hy_zero hy_step b hb hbot (dp R k r) =
      r ^ k • y k := by
  rw [evenTransgressionAlgEquiv, AlgEquiv.ofBijective_apply, liftDividedPowerComm, lift'_apply_dp]

end EvenEquiv

section OddStep

/-- In any $2$-torsion-free Koszul graded-commutative algebra, every homogeneous element of odd
degree squares to zero. -/
theorem oddTransgression_sq_eq_zero_of_koszul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    (hkoszul : ∀ {p q : ℕ} {x y : A}, x ∈ 𝒜 p → y ∈ 𝒜 q →
      x * y = ((-1 : ℤ) ^ (p * q)) • (y * x))
    (htors : ∀ z : A, (2 : ℕ) • z = 0 → z = 0) {p : ℕ} (hp : Odd p) {x : A} (hx : x ∈ 𝒜 p) :
    x * x = 0 := by
  obtain ⟨t, ht⟩ := hp.mul hp; have hcomm := hkoszul hx hx
  rw [ht, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_zsmul] at hcomm
  exact htors (x * x) (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp hcomm)

/-- In a Koszul graded-commutative $\mathbb{N}$-graded $R$-algebra, every homogeneous element of
even degree lies in $\mathrm{Z}_R(A)$. -/
theorem mem_center_of_koszul_even {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (hkoszul : ∀ {p q : ℕ} {x y : A}, x ∈ 𝒜 p → y ∈ 𝒜 q →
      x * y = ((-1 : ℤ) ^ (p * q)) • (y * x)) {p : ℕ} (hp : Even p) {x : A} (hx : x ∈ 𝒜 p) :
    x ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]; intro y
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | @homogeneous q z =>
    obtain ⟨t, rfl⟩ := hp; have hcomm := hkoszul hx z.2
    rw [show (t + t) * q = 2 * (t * q) by ring, pow_mul, neg_one_sq, one_pow, one_zsmul] at hcomm
    exact hcomm.symm

section OddRelations

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {m : ℕ} (hm : 1 ≤ m) {τ : A →ₗ[R] A} [hτ : IsTransgressionDerivation 𝒜 (2 * m - 1) τ]
  (hinj : ∀ r : ℕ, 1 ≤ r → Set.InjOn τ (𝒜 ((2 * m - 1) * r)))
  (e : ℕ → A) (he_mem : ∀ r : ℕ, e r ∈ 𝒜 ((2 * m - 1) * r))
  (he_zero : e 0 = 1) (he_step : ∀ r : ℕ, τ (e (r + 1)) = e r) (he_sq : e 1 * e 1 = 0)

include hm hinj he_mem he_zero he_step he_sq

private theorem oddTransgression_mul_even_and_odd (k : ℕ) :
    e 1 * e (2 * k) = e (2 * k + 1) ∧ e 1 * e (2 * k + 1) = 0 := by
  have hsign1 : ((-1 : ℤ) ^ ((2 * m - 1) * 1)) = -1 := by
    obtain ⟨t, ht⟩ : Odd ((2 * m - 1) * 1) := ⟨m - 1, by omega⟩
    rw [ht, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
  induction k with
  | zero => exact ⟨by simp [he_zero], he_sq⟩
  | succ k ih =>
    have h1 : e 1 * e (2 * (k + 1)) = e (2 * (k + 1) + 1) := by
      have hdeg : (2 * m - 1) * 1 + (2 * m - 1) * (2 * (k + 1)) =
          (2 * m - 1) * (2 * (k + 1) + 1) := by ring
      refine hinj (2 * (k + 1) + 1) (by omega)
        (hdeg ▸ SetLike.mul_mem_graded (he_mem 1) (he_mem (2 * (k + 1)))) (he_mem _) ?_
      rw [hτ.map_mul_of_mem (he_mem 1), hsign1, neg_one_zsmul, (he_step 0).trans he_zero, one_mul,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, he_step (2 * k + 1), ih.2, neg_zero, add_zero,
        he_step (2 * k + 1 + 1)]
    exact ⟨h1, by rw [← h1, ← mul_assoc, he_sq, zero_mul]⟩

/-- In an odd-step transgression system ($s = 2m - 1$, $m \ge 1$) with $e_1^2 = 0$,
$e_1 e_{2k} = e_{2k+1}$ for all $k \in \mathbb{N}$. -/
theorem oddTransgression_mul_even_eq_succ (k : ℕ) : e 1 * e (2 * k) = e (2 * k + 1) :=
  (oddTransgression_mul_even_and_odd hm hinj e he_mem he_zero he_step he_sq k).1

/-- In an odd-step transgression system ($s = 2m - 1$, $m \ge 1$) with $e_1^2 = 0$,
$e_1 e_{2k+1} = 0$ for all $k \in \mathbb{N}$. -/
theorem oddTransgression_mul_odd_eq_zero (k : ℕ) : e 1 * e (2 * k + 1) = 0 :=
  (oddTransgression_mul_even_and_odd hm hinj e he_mem he_zero he_step he_sq k).2

/-- Divided-power multiplication on even-indexed elements in an odd-step transgression system:
$e_{2k} e_{2l} = \binom{k+l}{k} e_{2(k+l)}$ whenever each $e_{2k}$ commutes with $e_1$. -/
theorem oddTransgression_even_mul_even_eq_choose_nsmul
    (hcomm : ∀ k : ℕ, Commute (e (2 * k)) (e 1)) (k l : ℕ) :
    e (2 * k) * e (2 * l) = (Nat.choose (k + l) k) • e (2 * (k + l)) := by
  induction k generalizing l with
  | zero => simp [he_zero]
  | succ k ih =>
    induction l with
    | zero => simp [he_zero]
    | succ l ihl =>
      have hdeg : (2 * m - 1) * (2 * (k + 1)) + (2 * m - 1) * (2 * (l + 1)) =
          (2 * m - 1) * (2 * (k + 1 + (l + 1))) := by ring
      refine hinj (2 * (k + 1 + (l + 1))) (by omega)
        (hdeg ▸ SetLike.mul_mem_graded (he_mem (2 * (k + 1))) (he_mem (2 * (l + 1))))
        (nsmul_mem (he_mem _) _) ?_
      have hsign : ((-1 : ℤ) ^ ((2 * m - 1) * (2 * (k + 1)))) = 1 := by
        rw [show (2 * m - 1) * (2 * (k + 1)) = 2 * ((2 * m - 1) * (k + 1)) by ring,
          pow_mul, neg_one_sq, one_pow]
      have hk_pred : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hl_pred : 2 * (l + 1) = (2 * l + 1) + 1 := by omega
      have hm1 := oddTransgression_mul_even_eq_succ hm hinj e he_mem he_zero he_step he_sq
      have hterm1 : e (2 * k + 1) * e (2 * (l + 1)) =
          (Nat.choose (k + l + 1) k) • e (2 * (k + l + 1) + 1) := by
        rw [← hm1 k, mul_assoc, ih (l + 1), mul_smul_comm, hm1,
          show k + (l + 1) = k + l + 1 by omega]
      have hterm2 : e (2 * (k + 1)) * e (2 * l + 1) =
          (Nat.choose (k + l + 1) (k + 1)) • e (2 * (k + l + 1) + 1) := by
        rw [← hm1 l, ← mul_assoc, (hcomm (k + 1)).eq, mul_assoc, ihl, mul_smul_comm, hm1,
          show k + 1 + l = k + l + 1 by omega]
      rw [hτ.map_mul_of_mem (he_mem (2 * (k + 1))), hsign, one_zsmul,
        hk_pred, he_step (2 * k + 1), ← hk_pred, hl_pred, he_step (2 * l + 1), ← hl_pred,
        hterm1, hterm2, map_nsmul,
        show 2 * (k + 1 + (l + 1)) = (2 * (k + l + 1) + 1) + 1 by omega,
        he_step (2 * (k + l + 1) + 1), show k + 1 + (l + 1) = (k + l + 1) + 1 by omega,
        ← add_nsmul, ← Nat.choose_succ_succ (k + l + 1) k]

/-- Special case $k = 1$: $e_2 e_{2k} = (k + 1) e_{2k+2}$. -/
theorem oddTransgression_two_mul_even_eq_succ_nsmul
    (hcomm : ∀ k : ℕ, Commute (e (2 * k)) (e 1)) (k : ℕ) :
    e 2 * e (2 * k) = (k + 1) • e (2 * k + 2) := by
  simpa [add_comm 1 k, mul_add] using oddTransgression_even_mul_even_eq_choose_nsmul
    hm hinj e he_mem he_zero he_step he_sq hcomm 1 k

end OddRelations

section OddEquiv

open scoped TensorProduct

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {m : ℕ} (hm : 1 ≤ m) {τ : A →ₗ[R] A} [IsTransgressionDerivation 𝒜 (2 * m - 1) τ]
  (hinj : ∀ r : ℕ, 1 ≤ r → Set.InjOn τ (𝒜 ((2 * m - 1) * r)))
  (e : ℕ → A) (he_mem : ∀ r : ℕ, e r ∈ 𝒜 ((2 * m - 1) * r))
  (he_zero : e 0 = 1) (he_step : ∀ r : ℕ, τ (e (r + 1)) = e r)
  (he_sq : e 1 * e 1 = 0) (hcenter : ∀ k : ℕ, e (2 * k) ∈ Subalgebra.center R A)

private def oddTransgressionAlgHom :
    (ExteriorAlgebra R R ⊗[R] DividedPowerAlgebra R R) →ₐ[R] A := by
  have hcomm1 : ∀ k : ℕ, Commute (e (2 * k)) (e 1) := fun k ↦
    show Commute (e (2 * k)) (e 1) from (Subalgebra.mem_center_iff.mp (hcenter k) (e 1)).symm
  let z : ℕ → Subalgebra.center R A := fun k ↦ ⟨e (2 * k), hcenter k⟩
  have hz0 : z 0 = 1 := Subtype.ext he_zero
  have hzmul : ∀ k l : ℕ, z k * z l = (Nat.choose (k + l) k) • z (k + l) := fun k l ↦
    Subtype.ext (oddTransgression_even_mul_even_eq_choose_nsmul
      hm hinj e he_mem he_zero he_step he_sq hcomm1 k l)
  let φ_ext : ExteriorAlgebra R R →ₐ[R] A :=
    ExteriorAlgebra.lift R ⟨Algebra.linearMap R A |>.smulRight (e 1), fun r ↦ by
      change (algebraMap R A r * e 1) * (algebraMap R A r * e 1) = 0
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_smul_comm,
        he_sq, smul_zero]⟩
  exact Algebra.TensorProduct.lift φ_ext
    ((Subalgebra.val (Subalgebra.center R A)).comp (liftDividedPowerComm R z hz0 hzmul))
    fun x y ↦ show Commute (φ_ext x) _ from
      Subalgebra.mem_center_iff.mp ((liftDividedPowerComm R z hz0 hzmul y).2) (φ_ext x)

private lemma oddTransgressionAlgHom_tmul_ι_one :
    oddTransgressionAlgHom hm hinj e he_mem he_zero he_step he_sq hcenter
      (ExteriorAlgebra.ι R 1 ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) = e 1 := by
  dsimp only [oddTransgressionAlgHom]
  rw [Algebra.TensorProduct.lift_tmul, ExteriorAlgebra.lift_ι_apply]; simp

private lemma oddTransgressionAlgHom_one_tmul_dp (k : ℕ) (r : R) :
    oddTransgressionAlgHom hm hinj e he_mem he_zero he_step he_sq hcenter
      ((1 : ExteriorAlgebra R R) ⊗ₜ[R] dp R k r) = r ^ k • e (2 * k) := by
  simp [oddTransgressionAlgHom, liftDividedPowerComm, lift'_apply_dp]

/-- Even-sphere exterior--divided-power theorem: an odd-step transgression system ($s = 2m - 1$,
$m \ge 1$) with $e_1^2 = 0$, $e_{2k} \in \mathrm{Z}_R(A)$, and graded rank-one basis $\{e_r\}$ in
degrees $(2m - 1)r$ induces $\Lambda_R(R) \otimes_R \Gamma_R(R) \simeq_R A$. -/
def oddTransgressionAlgEquiv
    (b : ∀ r : ℕ, Module.Basis Unit R (𝒜 ((2 * m - 1) * r))) (hb : ∀ r : ℕ, (b r () : A) = e r)
    (hbot : ∀ n : ℕ, ¬ (2 * m - 1 ∣ n) → 𝒜 n = ⊥) :
    (ExteriorAlgebra R R ⊗[R] DividedPowerAlgebra R R) ≃ₐ[R] A := by
  let Φ := oddTransgressionAlgHom hm hinj e he_mem he_zero he_step he_sq hcenter
  let pairEquiv : Fin 2 × ℕ ≃ ℕ :=
    { toFun := fun p ↦ 2 * p.2 + p.1.1, invFun := fun r ↦ (⟨r % 2, Nat.mod_lt r (by omega)⟩, r / 2)
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [Nat.mul_add_div]
      right_inv := fun r ↦ Nat.div_add_mod r 2 }
  let bSrc := ((exteriorOneBasis R).tensorProduct (dpOneBasis R)).reindex pairEquiv
  refine AlgEquiv.ofBijective Φ (bijective_of_basis_map_eq bSrc
    (gradedStepBasis 𝒜 (s := 2 * m - 1) (by omega) b hbot) Φ fun r ↦ ?_)
  obtain ⟨i, k, rfl⟩ : ∃ (i : Fin 2) (k : ℕ), r = pairEquiv (i, k) :=
    ⟨(pairEquiv.symm r).1, (pairEquiv.symm r).2, (pairEquiv.apply_symm_apply r).symm⟩
  rw [show bSrc (pairEquiv (i, k)) = exteriorOneBasis R i ⊗ₜ[R] dp R k (1 : R) by
    simp [bSrc, dpOneBasis_apply], gradedStepBasis_apply, hb]
  fin_cases i
  · change Φ (exteriorOneBasis R 0 ⊗ₜ[R] dp R k 1) = e (2 * k + 0)
    rw [exteriorOneBasis_zero, add_zero]
    simpa [Φ] using oddTransgressionAlgHom_one_tmul_dp hm hinj e he_mem he_zero he_step
      he_sq hcenter k 1
  · change Φ (exteriorOneBasis R 1 ⊗ₜ[R] dp R k 1) = e (2 * k + 1)
    rw [exteriorOneBasis_one, show (ExteriorAlgebra.ι R 1 ⊗ₜ[R] dp R k (1 : R)) =
      (ExteriorAlgebra.ι R 1 ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) *
      ((1 : ExteriorAlgebra R R) ⊗ₜ[R] dp R k (1 : R)) by simp, map_mul,
      oddTransgressionAlgHom_tmul_ι_one hm hinj e he_mem he_zero he_step he_sq hcenter,
      oddTransgressionAlgHom_one_tmul_dp hm hinj e he_mem he_zero he_step he_sq hcenter k 1,
      one_pow, one_smul]
    exact oddTransgression_mul_even_eq_succ hm hinj e he_mem he_zero he_step he_sq k

/-- Evaluation of `oddTransgressionAlgEquiv` on the exterior generator $\iota(1) \otimes 1$. -/
@[simp]
lemma oddTransgressionAlgEquiv_tmul_ι_one
    (b : ∀ r : ℕ, Module.Basis Unit R (𝒜 ((2 * m - 1) * r))) (hb : ∀ r : ℕ, (b r () : A) = e r)
    (hbot : ∀ n : ℕ, ¬ (2 * m - 1 ∣ n) → 𝒜 n = ⊥) :
    oddTransgressionAlgEquiv hm hinj e he_mem he_zero he_step he_sq hcenter b hb hbot
      (ExteriorAlgebra.ι R 1 ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) = e 1 := by
  rw [oddTransgressionAlgEquiv, AlgEquiv.ofBijective_apply]
  exact oddTransgressionAlgHom_tmul_ι_one hm hinj e he_mem he_zero he_step he_sq hcenter

/-- Evaluation of `oddTransgressionAlgEquiv` on the divided-power generator
$1 \otimes \gamma_k(r)$. -/
@[simp]
lemma oddTransgressionAlgEquiv_one_tmul_dp
    (b : ∀ r : ℕ, Module.Basis Unit R (𝒜 ((2 * m - 1) * r))) (hb : ∀ r : ℕ, (b r () : A) = e r)
    (hbot : ∀ n : ℕ, ¬ (2 * m - 1 ∣ n) → 𝒜 n = ⊥) (k : ℕ) (r : R) :
    oddTransgressionAlgEquiv hm hinj e he_mem he_zero he_step he_sq hcenter b hb hbot
      ((1 : ExteriorAlgebra R R) ⊗ₜ[R] dp R k r) = r ^ k • e (2 * k) := by
  rw [oddTransgressionAlgEquiv, AlgEquiv.ofBijective_apply]
  exact oddTransgressionAlgHom_one_tmul_dp hm hinj e he_mem he_zero he_step he_sq hcenter k r

end OddEquiv
end OddStep

section Dichotomy

private lemma dp_one_pow_eq_factorial_nsmul (R : Type*) [CommRing R] (n : ℕ) :
    (dp R 1 (1 : R)) ^ n = n.factorial • dp R n (1 : R) := by
  induction n with
  | zero => simp [dp_zero]
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, dp_mul, Nat.add_comm 1 n, Nat.choose_one_right,
      ← mul_nsmul', Nat.mul_comm, Nat.factorial_succ]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, $R[X] \simeq_R \Gamma_R(R)$ via
$X \mapsto \gamma_1(1)$ and $\gamma_n(r) \mapsto (n!)^{-1} r^n X^n$. -/
def polynomialAlgEquivDividedPowerAlgebra (R : Type*) [CommRing R] [Algebra ℚ R] :
    Polynomial R ≃ₐ[R] DividedPowerAlgebra R R := by
  let toDP : Polynomial R →ₐ[R] DividedPowerAlgebra R R := Polynomial.aeval (dp R 1 (1 : R))
  let fromDP : DividedPowerAlgebra R R →ₐ[R] Polynomial R :=
    liftDividedPowerComm R (fun n ↦ TauCeti.Associative.dividedPower n Polynomial.X)
      (TauCeti.Associative.dividedPower_zero _)
      (fun k l ↦ TauCeti.Associative.mul_dividedPower k l Polynomial.X)
  refine AlgEquiv.ofAlgHom toDP fromDP ?_ (Polynomial.algHom_ext
    (by simp [toDP, fromDP, liftDividedPowerComm, lift'_apply_dp]))
  apply DividedPowerAlgebra.algHom_ext; intro n r
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fromDP, toDP]
  conv_rhs => rw [show r = r • (1 : R) from (mul_one r).symm, dp_smul]
  rw [liftDividedPowerComm, lift'_apply_dp, map_smul, TauCeti.Associative.dividedPower_def,
    ← IsScalarTower.algebraMap_smul R (n.factorial : ℚ)⁻¹ (Polynomial.X ^ n), map_smul, map_pow,
    Polynomial.aeval_X, dp_one_pow_eq_factorial_nsmul R n, ← Nat.cast_smul_eq_nsmul ℚ,
    ← IsScalarTower.algebraMap_smul R (n.factorial : ℚ) (dp R n 1),
    ← mul_smul ((algebraMap ℚ R) (n.factorial : ℚ)⁻¹), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_smul]

/-- Evaluation of `polynomialAlgEquivDividedPowerAlgebra` on the polynomial indeterminate $X$. -/
@[simp]
lemma polynomialAlgEquivDividedPowerAlgebra_X (R : Type*) [CommRing R] [Algebra ℚ R] :
    polynomialAlgEquivDividedPowerAlgebra R Polynomial.X = dp R 1 (1 : R) :=
  Polynomial.aeval_X _

/-- In prime characteristic $p$, $\gamma_1(1)^p = 0$ in $\Gamma_R(R)$. -/
theorem dp_one_pow_charP_eq_zero (R : Type*) [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] : (dp R 1 (1 : R)) ^ p = 0 := by
  rw [dp_one_pow_eq_factorial_nsmul, ← Nat.cast_smul_eq_nsmul R,
    (CharP.cast_eq_zero_iff R p p.factorial).mpr (Nat.dvd_factorial hp.out.pos le_rfl), zero_smul]

/-- Over any nontrivial commutative ring $R$, $\gamma_n(1) \neq 0$ in $\Gamma_R(R)$. -/
theorem dp_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    dp R n (1 : R) ≠ 0 := fun h0 ↦ by
  have h1 : (1 : R) = 0 := by simpa [dpCoord_dp_one] using congrArg (dpCoord R n) h0
  exact one_ne_zero h1

end Dichotomy
end DividedPowerAlgebra
