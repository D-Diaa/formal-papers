module

public import PaperLib.Algebra.KTheory.AdamsProjector.FactorialLocalization
public import PaperLib.Algebra.KTheory.AdamsProjector.GradedAlgebraCompat
public import PaperLib.Algebra.KTheory.AdamsProjector.MultiplierIndependence
public import PaperLib.Algebra.KTheory.SpecialLambda.FilteredGamma

import Mathlib.Tactic.Abel

/-!
# Polynomial Adams Algebras, Projective-Space $K$-Algebras, and the Chern Character Bridge

This module develops complete orthogonal Adams projector families and internal `GradedAlgebra`
structures on polynomial Adams modules and algebras over `ℤ[1/N!]`, the base-changed Grothendieck
algebra $K_0(\mathbb{P}^N) \otimes_{\mathbb{Z}} R \simeq R[u] / (u^{N+1})$, its length-$(N + 1)$
nilpotent Adams filtration, the Adams-equivariant rational Chern character into
$\mathbb{Q}[z] / (z^{N+1})$ with explicit logarithmic inverses, and integral-localized Chern weight
classes for $\mathbb{P}^1$ and $\mathbb{P}^2$, following C. Kratzer (*Opérations d'Adams et
représentations de groupes*, Comment. Math. Helv. 55 (1980), 233–254, §§4–5) and C. Soulé
(*Opérations en $K$-théorie algébrique*, Canad. J. Math. 37 (1985), 488–550, §§1.4–1.5).

All results are proved under standard Lean axioms.

## Main declarations

* **Polynomial Adams Projector Families, Exactness, and Graded Algebras**:
  `polyToModuleAction`, `factorialLinearHom_map_proj`, `exact_factorialWeightSubmodule_of_exact`,
  `projective_weightSubmodule_of_isUnit_factorial`, `modWeightSpace_eq_bot_of_gt`,
  `factorialProjectorFamily`, `PolynomialAdamsAlgebra`, `factorialAlgebraProjectorFamily`,
  `factorialGradedAlgebra`, `factorialWeightProj_mul_eq_cauchy`,
  `injective_algebraMap_factorialInvRing`, `ringHom_fixes_factorialInvRing`, `ringHom_fixes_rat`.
* **Base-Changed Projective-Space Grothendieck Algebras $K_0(\mathbb{P}^N) \otimes R$**:
  `projSpaceTruncIdeal`, `ProjSpaceAlgebra`, `projSpaceClassU`, `projSpaceLineBundle`,
  `projSpaceCoord`, `projSpaceClassU_pow_ne_zero_of_le`, `projSpaceMap`, `projSpaceBaseChange`.
* **Unipotent Polynomial Adams Action and Nilpotent Filtration**:
  `polyUnipotentAdamsHom`, `projSpaceAdamsAlgebraAction`, `projSpaceMap_comm_psi`,
  `projSpaceBaseChange_comm_psi`, `projSpaceIdeal`, `projSpaceFilteredModule`.
* **Rational Chern Character and Truncated Logarithm Isomorphisms**:
  `chernCharacterHom`, `chernCharacterHom_comm_psi`, `chernCharacterHom_lineBundle_pow`,
  `chernCharacterHom_maps_weightSpace`, `chernLogHomOne`, `chernCharacterAlgEquivOne`,
  `chernLogHomTwo`, `chernCharacterAlgEquivTwo`.
* **Explicit Low-Dimensional Integral-Localized Chern Weight Classes**:
  `projSpaceOne_lineBundle_weight_decomp`, `projSpaceTwoChernOne`, `projSpaceTwoChernTwo`,
  `projSpaceTwoChernOne_ne_zero`, `projSpaceTwoChernTwo_ne_zero`,
  `projSpaceTwo_lineBundle_weight_decomp`.
-/

public section

namespace PaperLib.KTheory.AdamsProjector.ChernBridge

open Polynomial
open KTheory.AdamsProjector.FactorialLocalization
open KTheory.AdamsProjector.GradedAlgebraCompat
open KTheory.AdamsProjector.MultiplierIndependence
open KTheory.SpecialLambda.FilteredGamma

/-! ### 1. Factorial Weight Projector Families, Exactness, and Graded Algebras -/

section FactorialModuleProjectors

variable {R M₁ M₂ M₃ : Type*} [CommRing R]
variable [AddCommGroup M₁] [Module R M₁]
variable [AddCommGroup M₂] [Module R M₂]
variable [AddCommGroup M₃] [Module R M₃]
variable {N : ℕ}

/-- Underlying `AdamsModuleAction R M₁` of a degree-`≤ N` `PolynomialAdamsModule R N M₁`. -/
def polyToModuleAction (A : PolynomialAdamsModule R N M₁) :
    AdamsModuleAction R M₁ where
  psi := A.psi
  psi_one := A.psi_one
  psi_mul hk hm := A.psi_mul hk hm

@[simp]
theorem polyToModuleAction_psi (A : PolynomialAdamsModule R N M₁) (k : ℕ) :
    (polyToModuleAction A).psi k = A.psi k := by rfl

/-- Every `AdamsLinearHom` between degree-`≤ N` `PolynomialAdamsModule`s over a ring with
`IsUnit (N.factorial : R)` commutes with `factorialWeightProj` (no torsion-freeness needed). -/
theorem factorialLinearHom_map_proj (hUnit : IsUnit ((N.factorial : R)))
    {A₁ : PolynomialAdamsModule R N M₁} {A₂ : PolynomialAdamsModule R N M₂}
    (f : AdamsLinearHom (polyToModuleAction A₁) (polyToModuleAction A₂))
    (j : Fin (N + 1)) (x : M₁) :
    f.toLinearMap (factorialWeightProj hUnit A₁ j x) =
      factorialWeightProj hUnit A₂ j (f.toLinearMap x) := by
  rw [factorialWeightProj_eq_inv_smul_integralScaledWeightProj,
    factorialWeightProj_eq_inv_smul_integralScaledWeightProj,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    integralScaledWeightProj_apply, integralScaledWeightProj_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  exact congr_arg _ (f.comm_psi (Nat.succ_le_succ (Nat.zero_le i.val)) x)

/-- Exactness preservation on `Fin (N + 1)` weight eigenspaces over *any* commutative ring `R`
with `IsUnit (N.factorial : R)` (valid even on torsion modules). -/
theorem exact_factorialWeightSubmodule_of_exact (hUnit : IsUnit ((N.factorial : R)))
    {A₁ : PolynomialAdamsModule R N M₁} {A₂ : PolynomialAdamsModule R N M₂}
    {A₃ : PolynomialAdamsModule R N M₃}
    (f : AdamsLinearHom (polyToModuleAction A₁) (polyToModuleAction A₂))
    (g : AdamsLinearHom (polyToModuleAction A₂) (polyToModuleAction A₃))
    (hexact : Function.Exact f.toLinearMap g.toLinearMap) (j : Fin (N + 1)) :
    Function.Exact (f.restrictWeight j.val) (g.restrictWeight j.val) := by
  intro y
  refine ⟨fun hgy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hexact (y : M₂)).mp (congr_arg Subtype.val hgy)
    refine ⟨⟨factorialWeightProj hUnit A₁ j x,
        factorialWeightProj_mem_weightSubmodule hUnit A₁ j x⟩, Subtype.ext ?_⟩
    change f.toLinearMap (factorialWeightProj hUnit A₁ j x) = (y : M₂)
    rw [factorialLinearHom_map_proj hUnit f j x, hx,
      factorialWeightProj_of_mem_weightSubmodule hUnit A₂ j j y.2]
    simp
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (hexact.apply_apply_eq_zero (x : M₁))

/-- Projectivity inheritance: over any commutative ring `R` with `IsUnit (N.factorial : R)`, every
weight eigenspace `weightSubmodule A.psi j.val` of a projective `PolynomialAdamsModule` is
projective. -/
theorem projective_weightSubmodule_of_isUnit_factorial [Module.Projective R M₁]
    (hUnit : IsUnit ((N.factorial : R))) (A : PolynomialAdamsModule R N M₁) (j : Fin (N + 1)) :
    Module.Projective R (weightSubmodule A.psi j.val) :=
  Module.Projective.of_split (weightSubmodule A.psi j.val).subtype
    (factorialWeightSubmoduleProj hUnit A j) <| by
      ext ⟨x, hx⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype,
        coe_factorialWeightSubmoduleProj_apply, LinearMap.id_apply]
      simpa using factorialWeightProj_of_mem_weightSubmodule hUnit A j j hx

end FactorialModuleProjectors

section TorsionFreeProjectorFamily

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [NoZeroSMulDivisors ℕ M]

/-- Distinct powers of `2` separate `ℕ`-torsion-free module elements: if `2^a • y = 2^b • y` for
`a ≠ b`, then `y = 0`. -/
theorem eq_zero_of_two_pow_smul_eq {a b : ℕ} (hab : a ≠ b) {y : M}
    (h : ((2 : ℕ) : R) ^ a • y = ((2 : ℕ) : R) ^ b • y) : y = 0 := by
  have hnat : (2 ^ a : ℕ) • y = (2 ^ b : ℕ) • y := by
    have ha : ((2 : ℕ) : R) ^ a • y = (2 ^ a : ℕ) • y := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have hb : ((2 : ℕ) : R) ^ b • y = (2 ^ b : ℕ) • y := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [← ha, ← hb]
    exact h
  have cancel_lt : ∀ {u v : ℕ}, u < v → (2 ^ u : ℕ) • y = (2 ^ v : ℕ) • y → y = 0 := by
    intro u v huv heq
    have hlt : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by decide : 1 < 2) huv
    have hadd : (2 ^ v - 2 ^ u) • y + (2 ^ u) • y = 0 + (2 ^ u) • y := by
      rw [← add_smul, Nat.sub_add_cancel (Nat.le_of_lt hlt), ← heq, zero_add]
    rcases eq_zero_or_eq_zero_of_smul_eq_zero (add_right_cancel hadd) with hbad | hy
    · omega
    · exact hy
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact cancel_lt hlt hnat
  · exact False.elim (hab rfl)
  · exact cancel_lt hgt hnat.symm

/-- On an `ℕ`-torsion-free degree-`≤ N` `PolynomialAdamsModule` with `IsUnit (N.factorial : R)`,
every weight eigenspace `M^{(j)}` above degree `N` (`N < j`) vanishes identically. -/
theorem modWeightSpace_eq_bot_of_gt {N : ℕ} (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {j : ℕ} (hj : N < j) :
    modWeightSpace (polyToModuleAction A) j = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← sum_factorialWeightProj_apply hUnit A x]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : factorialWeightProj hUnit A i (A.psi 2 x) =
      ((2 : ℕ) : R) ^ i.val • factorialWeightProj hUnit A i x := by
    simpa only [coe_factorialAdamsSplittingEquiv_apply] using
      factorialAdamsSplittingEquiv_psi hUnit A (by decide : 1 ≤ 2) x i
  have hx2 : A.psi 2 x = ((2 : ℕ) : R) ^ j • x := hx 2 (by decide : 1 ≤ 2)
  have h2 : factorialWeightProj hUnit A i (A.psi 2 x) =
      ((2 : ℕ) : R) ^ j • factorialWeightProj hUnit A i x := by
    rw [hx2, map_smul]
  exact eq_zero_of_two_pow_smul_eq (by omega : i.val ≠ j) (h1.symm.trans h2)

/-- Complete all-`ℕ` `GradedAlgebraCompat.AdamsProjectorFamily` induced by `factorialWeightProj`
on any `ℕ`-torsion-free `PolynomialAdamsModule R N M` with `IsUnit (N.factorial : R)`. -/
noncomputable def factorialProjectorFamily {N : ℕ} (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) :
    AdamsProjectorFamily (polyToModuleAction A) where
  proj j := if hj : j < N + 1 then factorialWeightProj hUnit A ⟨j, hj⟩ else 0
  proj_mem j x := by
    split_ifs with hj
    · exact factorialWeightProj_mem_weightSubmodule hUnit A ⟨j, hj⟩ x
    · simp only [LinearMap.zero_apply]
      exact (modWeightSpace (polyToModuleAction A) j).zero_mem
  proj_id_on_weight {j x} hx := by
    split_ifs with hj
    · simpa using factorialWeightProj_of_mem_weightSubmodule hUnit A ⟨j, hj⟩ ⟨j, hj⟩ hx
    · rw [modWeightSpace_eq_bot_of_gt hUnit A (by omega : N < j), Submodule.mem_bot] at hx
      simp [hx]
  proj_orthog_on_weight {i j x} hij hx := by
    split_ifs with hj
    · by_cases hi : i < N + 1
      · have hne : (⟨j, hj⟩ : Fin (N + 1)) ≠ ⟨i, hi⟩ :=
          fun h ↦ hij (congr_arg Fin.val h).symm
        simpa [hne] using factorialWeightProj_of_mem_weightSubmodule hUnit A ⟨j, hj⟩ ⟨i, hi⟩ hx
      · rw [modWeightSpace_eq_bot_of_gt hUnit A (by omega : N < i), Submodule.mem_bot] at hx
        rw [hx, map_zero]
    · rfl
  complete x := by
    refine ⟨N, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : (∑ j : Fin (N + 1),
          (if hj : j.val < N + 1 then factorialWeightProj hUnit A ⟨j.val, hj⟩ else 0) x) =
        ∑ j : Fin (N + 1), factorialWeightProj hUnit A j x :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hcongr, sum_factorialWeightProj_apply]

@[simp]
theorem factorialProjectorFamily_proj_of_lt {N : ℕ} (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {j : ℕ} (hj : j < N + 1) :
    (factorialProjectorFamily hUnit A).proj j = factorialWeightProj hUnit A ⟨j, hj⟩ := by
  simp only [factorialProjectorFamily, hj, ↓reduceDIte]

@[simp]
theorem factorialProjectorFamily_proj_of_gt {N : ℕ} (hUnit : IsUnit ((N.factorial : R)))
    (A : PolynomialAdamsModule R N M) {j : ℕ} (hj : N < j) :
    (factorialProjectorFamily hUnit A).proj j = 0 := by
  have hnot : ¬ j < N + 1 := by omega
  simp only [factorialProjectorFamily, hnot, ↓reduceDIte]

end TorsionFreeProjectorFamily

section PolynomialAdamsAlgebras

/-- A commutative `R`-algebra `A` equipped with multiplicative Adams `R`-algebra endomorphisms
`ψ^k : A →ₐ[R] A` admitting a polynomial expansion of degree at most `N` on every element. -/
structure PolynomialAdamsAlgebra (R : Type*) [CommRing R] (N : ℕ)
    (A : Type*) [CommRing A] [Algebra R A] extends AdamsAlgebraAction R A where
  /-- Degree-`≤ N` polynomial expansion `ψ^k(x) = ∑_{j = 0}^N k^j • c_j` for all `k ≥ 1`. -/
  poly_sum : ∀ x : A, ∃ c : Fin (N + 1) → A,
    ∀ {k : ℕ}, 1 ≤ k → psi k x = ∑ j : Fin (N + 1), ((k : R) ^ j.val) • c j

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {N : ℕ}

/-- Underlying `PolynomialAdamsModule R N A` of a `PolynomialAdamsAlgebra R N A`. -/
def PolynomialAdamsAlgebra.toPolynomialAdamsModule (B : PolynomialAdamsAlgebra R N A) :
    PolynomialAdamsModule R N A where
  psi k := (B.psi k).toLinearMap
  psi_one := LinearMap.ext fun x ↦ B.toAdamsAlgebraAction.psi_one_apply x
  psi_mul hk hm := LinearMap.ext fun x ↦ B.toAdamsAlgebraAction.psi_comp_apply hk hm x
  poly_sum := B.poly_sum

@[simp]
theorem PolynomialAdamsAlgebra.toPolynomialAdamsModule_psi_apply
    (B : PolynomialAdamsAlgebra R N A) (k : ℕ) (x : A) :
    B.toPolynomialAdamsModule.psi k x = B.psi k x := by rfl

/-- Exact identification between `GradedAlgebraCompat.algWeightSpace` and
`FactorialLocalization.weightSubmodule` on any `PolynomialAdamsAlgebra`. -/
theorem algWeightSpace_eq_weightSubmodule (B : PolynomialAdamsAlgebra R N A) (j : ℕ) :
    algWeightSpace B.toAdamsAlgebraAction j = weightSubmodule B.toPolynomialAdamsModule.psi j := by
  rfl

/-- The multiplicative identity `1 : A` lies in the weight-zero subalgebra of `B`. -/
theorem one_mem_polynomialAdamsAlgebra_weightZero (B : PolynomialAdamsAlgebra R N A) :
    (1 : A) ∈ weightZeroSubalgebra B.toAdamsAlgebraAction :=
  (mem_weightZeroSubalgebra_iff B.toAdamsAlgebraAction 1).mpr fun k _ ↦ map_one (B.psi k)

/-- Every scalar `algebraMap R A r` lies in weight `0` of `B`. -/
theorem algebraMap_mem_polynomialAdamsAlgebra_weightZero (B : PolynomialAdamsAlgebra R N A)
    (r : R) :
    algebraMap R A r ∈ algWeightSpace B.toAdamsAlgebraAction 0 :=
  algebraMap_mem_algWeightSpace_zero B.toAdamsAlgebraAction r

/-- Multiplicative grading `A^{(i)} · A^{(j)} ⊆ A^{(i + j)}` on a `PolynomialAdamsAlgebra`. -/
theorem mul_mem_polynomialAdamsAlgebra_weightAdd (B : PolynomialAdamsAlgebra R N A)
    {i j : ℕ} {x y : A}
    (hx : x ∈ algWeightSpace B.toAdamsAlgebraAction i)
    (hy : y ∈ algWeightSpace B.toAdamsAlgebraAction j) :
    x * y ∈ algWeightSpace B.toAdamsAlgebraAction (i + j) :=
  mul_mem_algWeightSpace_add B.toAdamsAlgebraAction hx hy

/-- Power grading `(A^{(j)})^m ⊆ A^{(m * j)}` on a `PolynomialAdamsAlgebra`. -/
theorem pow_mem_polynomialAdamsAlgebra_weightMul (B : PolynomialAdamsAlgebra R N A)
    {j : ℕ} {x : A} (hx : x ∈ algWeightSpace B.toAdamsAlgebraAction j) (m : ℕ) :
    x ^ m ∈ algWeightSpace B.toAdamsAlgebraAction (m * j) :=
  pow_mem_algWeightSpace_mul B.toAdamsAlgebraAction hx m

/-- Complete `AdamsProjectorFamily` on an `ℕ`-torsion-free `PolynomialAdamsAlgebra` with
`IsUnit (N.factorial : R)`. -/
noncomputable def factorialAlgebraProjectorFamily [NoZeroSMulDivisors ℕ A]
    (hUnit : IsUnit ((N.factorial : R))) (B : PolynomialAdamsAlgebra R N A) :
    AdamsProjectorFamily B.toAdamsAlgebraAction.toModuleAction :=
  factorialProjectorFamily hUnit B.toPolynomialAdamsModule

/-- Internal `GradedAlgebra` structure `A ≃ₐ[R] ⨁ j, A^{(j)}` on any `ℕ`-torsion-free
`PolynomialAdamsAlgebra R N A` with `IsUnit (N.factorial : R)`. -/
@[instance_reducible]
noncomputable def factorialGradedAlgebra [NoZeroSMulDivisors ℕ A]
    (hUnit : IsUnit ((N.factorial : R))) (B : PolynomialAdamsAlgebra R N A) :
    GradedAlgebra (algWeightSpace B.toAdamsAlgebraAction) :=
  gradedAlgebraOfProjectorFamily (factorialAlgebraProjectorFamily hUnit B)

/-- Internal direct-sum decomposition of `algWeightSpace B.toAdamsAlgebraAction` carried by
`factorialGradedAlgebra`. -/
theorem factorialGradedAlgebra_isInternal [NoZeroSMulDivisors ℕ A]
    (hUnit : IsUnit ((N.factorial : R))) (B : PolynomialAdamsAlgebra R N A) :
    DirectSum.IsInternal (algWeightSpace B.toAdamsAlgebraAction) :=
  let _ := factorialGradedAlgebra hUnit B
  DirectSum.Decomposition.isInternal (algWeightSpace B.toAdamsAlgebraAction)

/-- Multiplicative Cauchy convolution of `factorialAlgebraProjectorFamily` on products `x * y`:
`P_w(x * y) = ∑_{(i, j) ∈ antidiagonal w} P_i(x) * P_j(y)`. -/
theorem factorialWeightProj_mul_eq_cauchy [NoZeroSMulDivisors ℕ A]
    (hUnit : IsUnit ((N.factorial : R))) (B : PolynomialAdamsAlgebra R N A)
    (x y : A) (w : ℕ) :
    (factorialAlgebraProjectorFamily hUnit B).proj w (x * y) =
      ∑ p ∈ Finset.antidiagonal w,
        (factorialAlgebraProjectorFamily hUnit B).proj p.1 x *
          (factorialAlgebraProjectorFamily hUnit B).proj p.2 y :=
  proj_bilin_eq_cauchyWeightComponent
    (factorialAlgebraProjectorFamily hUnit B)
    (factorialAlgebraProjectorFamily hUnit B)
    (factorialAlgebraProjectorFamily hUnit B)
    B.toAdamsAlgebraAction.mulBilinearHom x y w

end PolynomialAdamsAlgebras

section ScalarRigidity

/-- `algebraMap ℤ (FactorialInvRing N)` is injective because `(N.factorial : ℤ)` is a
non-zero-divisor in the integral domain `ℤ`. -/
theorem injective_algebraMap_factorialInvRing (N : ℕ) :
    Function.Injective (algebraMap ℤ (FactorialInvRing N)) :=
  IsLocalization.injective (FactorialInvRing N) <| by
    rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_ne_zero]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)

/-- `FactorialInvRing N = Localization.Away (N.factorial : ℤ)` has characteristic zero. -/
scoped instance instCharZeroFactorialInvRing (N : ℕ) : CharZero (FactorialInvRing N) :=
  ⟨fun a b hab ↦ Int.ofNat.inj <| injective_algebraMap_factorialInvRing N <| by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, map_natCast, map_natCast]
    exact hab⟩

/-- Every `FactorialInvRing N`-module without `FactorialInvRing N`-torsion is `ℕ`-torsion-free. -/
theorem noZeroSMulDivisors_nat_of_factorialInvRing (N : ℕ) (M : Type*) [AddCommGroup M]
    [Module (FactorialInvRing N) M] [NoZeroSMulDivisors (FactorialInvRing N) M] :
    NoZeroSMulDivisors ℕ M :=
  ⟨fun {c x} hcx ↦ by
    have hcast : ((c : FactorialInvRing N)) • x = 0 := by
      rwa [Nat.cast_smul_eq_nsmul]
    rcases eq_zero_or_eq_zero_of_smul_eq_zero hcast with hc0 | hx0
    · exact Or.inl (Nat.cast_eq_zero.mp hc0)
    · exact Or.inr hx0⟩

/-- Every ring endomorphism `f : A →+* A` automatically fixes `algebraMap (FactorialInvRing N) A`
for any `FactorialInvRing N`-algebra `A`. -/
theorem ringHom_fixes_factorialInvRing {N : ℕ} {A : Type*} [CommRing A]
    [Algebra (FactorialInvRing N) A] (f : A →+* A) (s : FactorialInvRing N) :
    f (algebraMap (FactorialInvRing N) A s) = algebraMap (FactorialInvRing N) A s := by
  have heq : f.comp (algebraMap (FactorialInvRing N) A) = algebraMap (FactorialInvRing N) A :=
    IsLocalization.ringHom_ext (Submonoid.powers (N.factorial : ℤ))
      (RingHom.ext fun z ↦ by simp)
  exact RingHom.congr_fun heq s

/-- Every ring endomorphism `f : A →+* A` automatically fixes `algebraMap ℚ A` for any
`ℚ`-algebra `A`. -/
theorem ringHom_fixes_rat {A : Type*} [CommRing A] [Algebra ℚ A] (f : A →+* A) (q : ℚ) :
    f (algebraMap ℚ A q) = algebraMap ℚ A q := by
  let d : ℚ := (q.den : ℚ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have huA : IsUnit (algebraMap ℚ A d) := (isUnit_iff_ne_zero.mpr hd).map (algebraMap ℚ A)
  apply huA.mul_right_cancel
  have hfix_d : f (algebraMap ℚ A d) = algebraMap ℚ A d := by
    change f (algebraMap ℚ A (q.den : ℚ)) = algebraMap ℚ A (q.den : ℚ)
    rw [map_natCast, map_natCast]
  have hqd : q * d = (q.num : ℚ) :=
    (congr_arg (· * d) (Rat.num_div_den q).symm).trans (div_mul_cancel₀ (q.num : ℚ) hd)
  calc
    f (algebraMap ℚ A q) * algebraMap ℚ A d
        = f (algebraMap ℚ A q) * f (algebraMap ℚ A d) := by rw [hfix_d]
    _ = f (algebraMap ℚ A (q * d)) := by rw [← map_mul, ← map_mul]
    _ = algebraMap ℚ A (q * d) := by rw [hqd, map_intCast, map_intCast]
    _ = algebraMap ℚ A q * algebraMap ℚ A d := map_mul (algebraMap ℚ A) q d

end ScalarRigidity

/-! ### 2. Base-Changed Projective-Space Grothendieck Algebras $K_0(\mathbb{P}^N) \otimes R$ -/

section ProjectiveSpaceAlgebras

/-- Truncation ideal `(X^{N+1}) ⊆ R[X]` defining $K_0(\mathbb{P}^N) \otimes_{\mathbb{Z}} R$. -/
noncomputable def projSpaceTruncIdeal (R : Type*) [CommRing R] (N : ℕ) : Ideal R[X] :=
  Ideal.span ({(X : R[X]) ^ (N + 1)} : Set R[X])

/-- Base-changed projective-space Grothendieck `R`-algebra `R[u] / (u^{N+1})` modeling
$K_0(\mathbb{P}^N) \otimes_{\mathbb{Z}} R$. -/
abbrev ProjSpaceAlgebra (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  R[X] ⧸ projSpaceTruncIdeal R N

/-- Over `ℤ`, `ProjSpaceAlgebra ℤ N` coincides definitionally with `FilteredGamma.ProjSpaceRing N`.
-/
theorem projSpaceAlgebra_int_eq (N : ℕ) : ProjSpaceAlgebra ℤ N = ProjSpaceRing N := by rfl

/-- Rank-zero hyperplane class `u = [X] = [𝒪(1)] - 1` inside `ProjSpaceAlgebra R N`. -/
noncomputable def projSpaceClassU (R : Type*) [CommRing R] (N : ℕ) : ProjSpaceAlgebra R N :=
  Ideal.Quotient.mk (projSpaceTruncIdeal R N) X

/-- Tautological line-bundle class `[𝒪(1)] = 1 + u` inside `ProjSpaceAlgebra R N`. -/
noncomputable def projSpaceLineBundle (R : Type*) [CommRing R] (N : ℕ) : ProjSpaceAlgebra R N :=
  1 + projSpaceClassU R N

theorem projSpaceLineBundle_def (R : Type*) [CommRing R] (N : ℕ) :
    projSpaceLineBundle R N = 1 + projSpaceClassU R N := by rfl

/-- Fundamental nilpotency relation `u^{N+1} = 0` in `ProjSpaceAlgebra R N`. -/
@[simp]
theorem projSpaceClassU_pow_succ (R : Type*) [CommRing R] (N : ℕ) :
    projSpaceClassU R N ^ (N + 1) = 0 := by
  rw [projSpaceClassU, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, projSpaceTruncIdeal]
  exact Ideal.subset_span rfl

/-- Higher nilpotency `u^m = 0` for all `m > N` in `ProjSpaceAlgebra R N`. -/
theorem projSpaceClassU_pow_eq_zero_of_gt (R : Type*) [CommRing R] (N : ℕ) {m : ℕ} (hm : N < m) :
    projSpaceClassU R N ^ m = 0 := by
  have hm_split : m = (N + 1) + (m - (N + 1)) := by omega
  rw [hm_split, pow_add, projSpaceClassU_pow_succ, zero_mul]

/-- Well-defined `j`-th monomial coordinate functional `ProjSpaceAlgebra R N →ₗ[R] R` extracting
the coefficient of `u^j` for `j ≤ N` (and `0` for `j > N`). -/
noncomputable def projSpaceCoord (R : Type*) [CommRing R] (N j : ℕ) :
    ProjSpaceAlgebra R N →ₗ[R] R :=
  if hj : j ≤ N then
    Submodule.liftQ ((projSpaceTruncIdeal R N).restrictScalars R) (Polynomial.lcoeff R j) <| by
      intro p hp
      change p ∈ projSpaceTruncIdeal R N at hp
      rw [projSpaceTruncIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change (X ^ (N + 1) * q).coeff j = 0
      rw [mul_comm, coeff_mul_X_pow']
      split_ifs with hle
      · omega
      · rfl
  else 0

@[simp]
theorem projSpaceCoord_mk_of_le (R : Type*) [CommRing R] (N : ℕ) {j : ℕ} (hj : j ≤ N)
    (p : R[X]) :
    projSpaceCoord R N j (Ideal.Quotient.mk (projSpaceTruncIdeal R N) p) = p.coeff j := by
  simp only [projSpaceCoord, hj, ↓reduceDIte]
  rfl

@[simp]
theorem projSpaceCoord_of_gt (R : Type*) [CommRing R] (N : ℕ) {j : ℕ} (hj : N < j)
    (x : ProjSpaceAlgebra R N) :
    projSpaceCoord R N j x = 0 := by
  have hnot : ¬ j ≤ N := by omega
  simp only [projSpaceCoord, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- Evaluation of `projSpaceCoord R N i` on monomials `u^j` for `i ≤ N`. -/
@[simp]
theorem projSpaceCoord_classU_pow_of_le (R : Type*) [CommRing R] (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (j : ℕ) :
    projSpaceCoord R N i (projSpaceClassU R N ^ j) = if i = j then 1 else 0 := by
  rw [projSpaceClassU, ← map_pow, projSpaceCoord_mk_of_le R N hi, coeff_X_pow]

/-- Non-vanishing of truncated powers `u^j ≠ 0` (`j ≤ N`) over any nontrivial commutative ring. -/
theorem projSpaceClassU_pow_ne_zero_of_le (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ)
    {j : ℕ} (hj : j ≤ N) :
    projSpaceClassU R N ^ j ≠ 0 := by
  intro hzero
  have hc := congr_arg (projSpaceCoord R N j) hzero
  rw [projSpaceCoord_classU_pow_of_le R N hj j, map_zero] at hc
  simp only [↓reduceIte] at hc
  exact one_ne_zero hc

/-- Functorial ring homomorphism `ProjSpaceAlgebra R N →+* ProjSpaceAlgebra S N` induced by a
commutative ring homomorphism `φ : R →+* S`. -/
noncomputable def projSpaceMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    ProjSpaceAlgebra R N →+* ProjSpaceAlgebra S N :=
  Ideal.Quotient.lift (projSpaceTruncIdeal R N)
    ((Ideal.Quotient.mk (projSpaceTruncIdeal S N)).comp (Polynomial.mapRingHom φ))
    fun _ hp ↦ by
      rw [projSpaceTruncIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, coe_mapRingHom,
        Polynomial.map_X, projSpaceTruncIdeal]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

@[simp]
theorem projSpaceMap_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (p : R[X]) :
    projSpaceMap φ N (Ideal.Quotient.mk (projSpaceTruncIdeal R N) p) =
      Ideal.Quotient.mk (projSpaceTruncIdeal S N) (p.map φ) := by
  rw [projSpaceMap, Ideal.Quotient.lift_mk, RingHom.comp_apply, coe_mapRingHom]

@[simp]
theorem projSpaceMap_classU {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    projSpaceMap φ N (projSpaceClassU R N) = projSpaceClassU S N := by
  rw [projSpaceClassU, projSpaceMap_mk, Polynomial.map_X]
  rfl

@[simp]
theorem projSpaceMap_lineBundle {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    projSpaceMap φ N (projSpaceLineBundle R N) = projSpaceLineBundle S N := by
  rw [projSpaceLineBundle_def, map_add, map_one, projSpaceMap_classU, projSpaceLineBundle_def]

@[simp]
theorem projSpaceMap_algebraMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (r : R) :
    projSpaceMap φ N (algebraMap R (ProjSpaceAlgebra R N) r) =
      algebraMap S (ProjSpaceAlgebra S N) (φ r) := by
  change projSpaceMap φ N (Ideal.Quotient.mk (projSpaceTruncIdeal R N) (C r)) =
    Ideal.Quotient.mk (projSpaceTruncIdeal S N) (C (φ r))
  rw [projSpaceMap_mk, Polynomial.map_C]

/-- Semilinear compatibility `projSpaceMap φ N (r • x) = φ r • projSpaceMap φ N x`. -/
theorem projSpaceMap_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (r : R) (x : ProjSpaceAlgebra R N) :
    projSpaceMap φ N (r • x) = φ r • projSpaceMap φ N x := by
  rw [Algebra.smul_def, map_mul, projSpaceMap_algebraMap, ← Algebra.smul_def]

/-- Canonical base-change ring homomorphism `ProjSpaceRing N →+* ProjSpaceAlgebra R N` from the
integral projective-space Grothendieck ring of `FilteredGamma`. -/
noncomputable def projSpaceBaseChange (R : Type*) [CommRing R] (N : ℕ) :
    ProjSpaceRing N →+* ProjSpaceAlgebra R N :=
  projSpaceMap (Int.castRingHom R) N

@[simp]
theorem projSpaceBaseChange_gen (R : Type*) [CommRing R] (N : ℕ) :
    projSpaceBaseChange R N (projSpaceGen N) = projSpaceClassU R N :=
  projSpaceMap_classU (Int.castRingHom R) N

@[simp]
theorem projSpaceBaseChange_line (R : Type*) [CommRing R] (N : ℕ) :
    projSpaceBaseChange R N (projSpaceLine N) = projSpaceLineBundle R N :=
  projSpaceMap_lineBundle (Int.castRingHom R) N

end ProjectiveSpaceAlgebras

/-! ### 3. Unipotent Polynomial Adams Action and Nilpotent Filtration on $K_0(\mathbb{P}^N)$ -/

section ProjectiveSpaceAdamsFiltration

/-- Untruncated unipotent Adams `R`-algebra endomorphism `X ↦ (1 + X)^k - 1` on `R[X]`. -/
noncomputable def polyUnipotentAdamsHom (R : Type*) [CommRing R] (k : ℕ) : R[X] →ₐ[R] R[X] :=
  aeval ((1 + (X : R[X])) ^ k - 1)

@[simp]
theorem polyUnipotentAdamsHom_X (R : Type*) [CommRing R] (k : ℕ) :
    polyUnipotentAdamsHom R k X = (1 + X) ^ k - 1 := by
  simp [polyUnipotentAdamsHom]

@[simp]
theorem polyUnipotentAdamsHom_C (R : Type*) [CommRing R] (k : ℕ) (r : R) :
    polyUnipotentAdamsHom R k (C r) = C r :=
  aeval_C _ r

/-- Normalization `polyUnipotentAdamsHom R 1 = id` on `R[X]`. -/
theorem polyUnipotentAdamsHom_one (R : Type*) [CommRing R] :
    polyUnipotentAdamsHom R 1 = AlgHom.id R R[X] := by
  apply Polynomial.algHom_ext
  rw [polyUnipotentAdamsHom_X, pow_one, add_sub_cancel_left]
  rfl

/-- Semigroup composition `(polyUnipotentAdamsHom R k) ∘ (polyUnipotentAdamsHom R m) =
polyUnipotentAdamsHom R (k * m)` on `R[X]`. -/
theorem polyUnipotentAdamsHom_comp (R : Type*) [CommRing R] (k m : ℕ) :
    (polyUnipotentAdamsHom R k).comp (polyUnipotentAdamsHom R m) =
      polyUnipotentAdamsHom R (k * m) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, polyUnipotentAdamsHom_X, map_sub, map_pow, map_add, map_one,
    add_sub_cancel, ← pow_mul]

/-- Augmentation-ideal preservation `X ∣ ((1 + X)^k - 1)` in `R[X]`. -/
theorem X_dvd_polyUnipotentAdamsHom_X (R : Type*) [CommRing R] (k : ℕ) :
    (X : R[X]) ∣ polyUnipotentAdamsHom R k X := by
  rw [polyUnipotentAdamsHom_X]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + (X : R[X])) ^ (k + 1) - 1 =
        ((1 + X) ^ k - 1) * (1 + X) + X := by ring
    exact hstep ▸ dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

/-- Constant-term preservation `X ∣ (polyUnipotentAdamsHom R k p - p)` for all `p ∈ R[X]`. -/
theorem X_dvd_polyUnipotentAdamsHom_sub_self (R : Type*) [CommRing R] (k : ℕ) (p : R[X]) :
    (X : R[X]) ∣ (polyUnipotentAdamsHom R k p - p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd : polyUnipotentAdamsHom R k (p + q) - (p + q) =
        (polyUnipotentAdamsHom R k p - p) + (polyUnipotentAdamsHom R k q - q) := by
      rw [map_add]
      ring
    exact hadd ▸ dvd_add ihp ihq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polyUnipotentAdamsHom_C, ← mul_sub]
    have hdvd_diff : (X : R[X]) ∣ (polyUnipotentAdamsHom R k X - X) :=
      dvd_sub (X_dvd_polyUnipotentAdamsHom_X R k) dvd_rfl
    exact dvd_mul_of_dvd_right
      (dvd_trans hdvd_diff (sub_dvd_pow_sub_pow (polyUnipotentAdamsHom R k X) X n)) (C a)

/-- First-order linear approximation `X^2 ∣ ((1 + X)^k - 1 - k • X)` in `R[X]`. -/
theorem X_sq_dvd_polyUnipotentAdamsHom_X_sub (R : Type*) [CommRing R] (k : ℕ) :
    (X : R[X]) ^ 2 ∣ (polyUnipotentAdamsHom R k X - (k : R) • X) := by
  rw [polyUnipotentAdamsHom_X]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + (X : R[X])) ^ (k + 1) - 1 - ((k + 1 : ℕ) : R) • X =
        ((1 + X) ^ k - 1 - (k : R) • X) * (1 + X) + C (k : R) * X ^ 2 := by
      rw [smul_eq_C_mul, smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    exact hstep ▸ dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left (X ^ 2) (C (k : R)))

/-- Multiplicative Adams `R`-algebra action on `ProjSpaceAlgebra R N = R[u] / (u^{N+1})`
characterized by `ψ^k([𝒪(1)]) = [𝒪(k)] = (1 + u)^k`. -/
noncomputable def projSpaceAdamsAlgebraAction (R : Type*) [CommRing R] (N : ℕ) :
    AdamsAlgebraAction R (ProjSpaceAlgebra R N) where
  psi k := Ideal.quotientMapₐ (projSpaceTruncIdeal R N) (polyUnipotentAdamsHom R k) <| by
    rw [projSpaceTruncIdeal, Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    change polyUnipotentAdamsHom R k (X ^ (N + 1)) ∈ projSpaceTruncIdeal R N
    rw [map_pow, projSpaceTruncIdeal, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd (X_dvd_polyUnipotentAdamsHom_X R k) (N + 1)
  psi_one := AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [Ideal.Quotient.mkₐ_eq_mk, polyUnipotentAdamsHom_one]
  psi_mul _ _ := AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [AlgHom.comp_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
    rw [← AlgHom.comp_apply, polyUnipotentAdamsHom_comp]

@[simp]
theorem projSpaceAdamsAlgebraAction_mk (R : Type*) [CommRing R] (N k : ℕ) (p : R[X]) :
    (projSpaceAdamsAlgebraAction R N).psi k (Ideal.Quotient.mk (projSpaceTruncIdeal R N) p) =
      Ideal.Quotient.mk (projSpaceTruncIdeal R N) (polyUnipotentAdamsHom R k p) := by rfl

@[simp]
theorem projSpaceAdamsAlgebraAction_classU (R : Type*) [CommRing R] (N k : ℕ) :
    (projSpaceAdamsAlgebraAction R N).psi k (projSpaceClassU R N) =
      (1 + projSpaceClassU R N) ^ k - 1 := by
  rw [projSpaceClassU, projSpaceAdamsAlgebraAction_mk, polyUnipotentAdamsHom_X, map_sub, map_pow,
    map_add, map_one]

@[simp]
theorem projSpaceAdamsAlgebraAction_lineBundle (R : Type*) [CommRing R] (N k : ℕ) :
    (projSpaceAdamsAlgebraAction R N).psi k (projSpaceLineBundle R N) =
      projSpaceLineBundle R N ^ k := by
  rw [projSpaceLineBundle_def, map_add, map_one, projSpaceAdamsAlgebraAction_classU]
  ring

/-- Functorial Adams equivariance of `projSpaceMap φ N` along any ring homomorphism `φ : R →+* S`.
-/
theorem projSpaceMap_comm_psi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N k : ℕ)
    (x : ProjSpaceAlgebra R N) :
    projSpaceMap φ N ((projSpaceAdamsAlgebraAction R N).psi k x) =
      (projSpaceAdamsAlgebraAction S N).psi k (projSpaceMap φ N x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projSpaceAdamsAlgebraAction_mk, projSpaceMap_mk, projSpaceMap_mk,
    projSpaceAdamsAlgebraAction_mk]
  congr 1
  have hring : (Polynomial.mapRingHom φ).comp (polyUnipotentAdamsHom R k).toRingHom =
      (polyUnipotentAdamsHom S k).toRingHom.comp (Polynomial.mapRingHom φ) := by
    apply Polynomial.ringHom_ext'
    · ext r
      simp [polyUnipotentAdamsHom_C]
    · simp [polyUnipotentAdamsHom_X]
  exact RingHom.congr_fun hring p

/-- Base-change equivariance of `projSpaceBaseChange R N` with `FilteredGamma.projSpaceAdamsHom`. -/
theorem projSpaceBaseChange_comm_psi (R : Type*) [CommRing R] (N k : ℕ) (x : ProjSpaceRing N) :
    projSpaceBaseChange R N (projSpaceAdamsHom N k x) =
      (projSpaceAdamsAlgebraAction R N).psi k (projSpaceBaseChange R N x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpoly : polyAdamsHom k = (polyUnipotentAdamsHom ℤ k).toRingHom := by
    apply Polynomial.ringHom_ext'
    · ext z
      simp
    · simp [polyAdamsHom_X, polyUnipotentAdamsHom_X]
  have hmk : projSpaceAdamsHom N k (Ideal.Quotient.mk _ p) =
      (projSpaceAdamsAlgebraAction ℤ N).psi k (Ideal.Quotient.mk (projSpaceTruncIdeal ℤ N) p) := by
    rw [projSpaceAdamsHom_mk, projSpaceAdamsAlgebraAction_mk, RingHom.congr_fun hpoly p]
    rfl
  rw [hmk]
  exact projSpaceMap_comm_psi (Int.castRingHom R) N k
    (Ideal.Quotient.mk (projSpaceTruncIdeal ℤ N) p)

/-- Principal $\gamma$-filtration ideal `(u^j) ⊆ ProjSpaceAlgebra R N`. -/
noncomputable def projSpaceIdeal (R : Type*) [CommRing R] (N j : ℕ) :
    Ideal (ProjSpaceAlgebra R N) :=
  Ideal.span ({projSpaceClassU R N ^ j} : Set (ProjSpaceAlgebra R N))

/-- Augmentation-ideal stability `ψ^k(u) ∈ (u)` in `ProjSpaceAlgebra R N`. -/
theorem projSpace_psi_u_mem_ideal_one (R : Type*) [CommRing R] (N k : ℕ) :
    (projSpaceAdamsAlgebraAction R N).psi k (projSpaceClassU R N) ∈ projSpaceIdeal R N 1 := by
  obtain ⟨q, hq⟩ := X_dvd_polyUnipotentAdamsHom_X R k
  rw [projSpaceIdeal, pow_one, Ideal.mem_span_singleton]
  refine ⟨Ideal.Quotient.mk (projSpaceTruncIdeal R N) q, ?_⟩
  rw [projSpaceClassU, projSpaceAdamsAlgebraAction_mk, hq, map_mul]

/-- Associated-graded eigenvalue congruence `ψ^k(u^j) - k^j • u^j ∈ (u^{j+1})` in
`ProjSpaceAlgebra R N`. -/
theorem projSpace_psi_u_pow_sub_mem (R : Type*) [CommRing R] (N k j : ℕ) :
    (projSpaceAdamsAlgebraAction R N).psi k (projSpaceClassU R N ^ j) -
        ((k ^ j : ℕ) : R) • (projSpaceClassU R N ^ j) ∈
      projSpaceIdeal R N (j + 1) := by
  let u := projSpaceClassU R N
  let ψ := (projSpaceAdamsAlgebraAction R N).psi k
  induction j with
  | zero =>
    change ψ (u ^ 0) - ((k ^ 0 : ℕ) : R) • (u ^ 0) ∈ projSpaceIdeal R N 1
    simp
  | succ m ihm =>
    have h1 : ψ u - (k : R) • u ∈ projSpaceIdeal R N 2 := by
      obtain ⟨q, hq⟩ := X_sq_dvd_polyUnipotentAdamsHom_X_sub R k
      rw [projSpaceIdeal, Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk (projSpaceTruncIdeal R N) q, ?_⟩
      change ψ (Ideal.Quotient.mk (projSpaceTruncIdeal R N) X) -
          (k : R) • Ideal.Quotient.mk (projSpaceTruncIdeal R N) X =
        (Ideal.Quotient.mk (projSpaceTruncIdeal R N) X) ^ 2 *
          Ideal.Quotient.mk (projSpaceTruncIdeal R N) q
      rw [projSpaceAdamsAlgebraAction_mk, ← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, ← map_sub,
        Ideal.Quotient.mkₐ_eq_mk, hq, map_mul, map_pow]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ihm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (projSpace_psi_u_mem_ideal_one R N k)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    change ψ (u ^ m) - ((k ^ m : ℕ) : R) • u ^ m = u ^ (m + 1) * a at ha
    change ψ u = u ^ 1 * b at hb
    rw [projSpaceIdeal, Ideal.mem_span_singleton]
    refine ⟨a * b + ((k ^ m : ℕ) : R) • c, ?_⟩
    have hid : ψ (u ^ (m + 1)) - ((k ^ (m + 1) : ℕ) : R) • u ^ (m + 1) =
        (ψ (u ^ m) - ((k ^ m : ℕ) : R) • u ^ m) * ψ u +
          ((k ^ m : ℕ) : R) • (u ^ m * (ψ u - (k : R) • u)) := by
      rw [pow_succ, pow_succ, map_mul]
      simp only [Algebra.smul_def, Nat.cast_mul, map_mul]
      ring
    change ψ (u ^ (m + 1)) - ((k ^ (m + 1) : ℕ) : R) • u ^ (m + 1) =
      u ^ (m + 2) * (a * b + ((k ^ m : ℕ) : R) • c)
    rw [hid, ha, hc, hb]
    simp only [Algebra.smul_def]
    ring

/-- **Projective-Space Filtered Adams Module Theorem**: for every commutative ring `R` and `N : ℕ`,
`ProjSpaceAlgebra R N = R[u] / (u^{N+1})` carries a canonical `FilteredAdamsModule` structure of
filtration length `N + 1` via the principal ideals `(u^j)`. -/
noncomputable def projSpaceFilteredModule (R : Type*) [CommRing R] (N : ℕ) :
    FilteredAdamsModule R (ProjSpaceAlgebra R N) N where
  psi k := ((projSpaceAdamsAlgebraAction R N).psi k).toLinearMap
  psi_one := LinearMap.ext fun x ↦ (projSpaceAdamsAlgebraAction R N).psi_one_apply x
  psi_mul _ _ hk hm := LinearMap.ext fun x ↦
    (projSpaceAdamsAlgebraAction R N).psi_comp_apply hk hm x
  filt j := (projSpaceIdeal R N j).restrictScalars R
  filt_zero := Submodule.ext fun x ↦ by
    change x ∈ projSpaceIdeal R N 0 ↔ x ∈ (⊤ : Submodule R (ProjSpaceAlgebra R N))
    simp [projSpaceIdeal]
  filt_succ_le j _ hx :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (projSpaceClassU R N) (Nat.le_succ j))
      hx
  filt_top_vanish := Submodule.ext fun x ↦ by
    change x ∈ projSpaceIdeal R N (N + 1) ↔ x ∈ (⊥ : Submodule R (ProjSpaceAlgebra R N))
    rw [projSpaceIdeal, projSpaceClassU_pow_succ]
    simp
  psi_sub_pow_mem_filt_succ k _ j _ x hx := by
    change x ∈ projSpaceIdeal R N j at hx
    rw [projSpaceIdeal] at hx
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let u := projSpaceClassU R N
    let ψ := (projSpaceAdamsAlgebraAction R N).psi k
    let qbar : ProjSpaceAlgebra R N := Ideal.Quotient.mk (projSpaceTruncIdeal R N) p
    have hq_diff : ψ qbar - qbar ∈ projSpaceIdeal R N 1 := by
      obtain ⟨s, hs⟩ := X_dvd_polyUnipotentAdamsHom_sub_self R k p
      rw [projSpaceIdeal, pow_one, Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk (projSpaceTruncIdeal R N) s, ?_⟩
      change ψ (Ideal.Quotient.mk (projSpaceTruncIdeal R N) p) -
          Ideal.Quotient.mk (projSpaceTruncIdeal R N) p = _
      rw [projSpaceAdamsAlgebraAction_mk, ← map_sub, hs, map_mul]
      rfl
    obtain ⟨d₁, hd₁⟩ := Ideal.mem_span_singleton.mp hq_diff
    obtain ⟨d₂, hd₂⟩ := Ideal.mem_span_singleton.mp (projSpace_psi_u_mem_ideal_one R N k)
    obtain ⟨d₃, hd₃⟩ := Ideal.mem_span_singleton.mp (projSpace_psi_u_pow_sub_mem R N k j)
    change ψ qbar - qbar = u ^ 1 * d₁ at hd₁
    change ψ u = u ^ 1 * d₂ at hd₂
    change ψ (u ^ j) - ((k ^ j : ℕ) : R) • u ^ j = u ^ (j + 1) * d₃ at hd₃
    change ψ (u ^ j * qbar) - ((k ^ j : ℕ) : R) • (u ^ j * qbar) ∈ projSpaceIdeal R N (j + 1)
    rw [projSpaceIdeal, Ideal.mem_span_singleton]
    refine ⟨d₁ * d₂ ^ j + qbar * d₃, ?_⟩
    have hpow_u : ψ (u ^ j) = u ^ j * d₂ ^ j := by
      rw [map_pow, hd₂, pow_one, mul_pow]
    have hid : ψ (u ^ j * qbar) - ((k ^ j : ℕ) : R) • (u ^ j * qbar) =
        (ψ qbar - qbar) * ψ (u ^ j) + qbar * (ψ (u ^ j) - ((k ^ j : ℕ) : R) • u ^ j) := by
      rw [map_mul]
      simp only [Algebra.smul_def]
      ring
    rw [hid, hd₁, hd₃, hpow_u]
    ring

@[simp]
theorem projSpaceFilteredModule_psi_apply (R : Type*) [CommRing R] (N k : ℕ)
    (x : ProjSpaceAlgebra R N) :
    (projSpaceFilteredModule R N).psi k x = (projSpaceAdamsAlgebraAction R N).psi k x := by rfl

end ProjectiveSpaceAdamsFiltration

/-! ### 4. Rational Chern Character and Truncated Logarithm Isomorphisms -/

section RationalChernCharacter

/-- **Rational Chern-Character Homomorphism**: the `ℚ`-algebra homomorphism
`ch : ProjSpaceAlgebra ℚ N →ₐ[ℚ] TruncatedChernAlgebra N` sending `[𝒪(1)] = 1 + u` to
`exp_N(z) = ∑_{j=0}^N (z^j / j!)`. -/
noncomputable def chernCharacterHom (N : ℕ) :
    ProjSpaceAlgebra ℚ N →ₐ[ℚ] TruncatedChernAlgebra N :=
  Ideal.Quotient.liftₐ (projSpaceTruncIdeal ℚ N)
    (aeval (unipotentExpClass N - 1)) <| fun p hp ↦ by
      rw [projSpaceTruncIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_pow, aeval_X]
      have hexp_sub : unipotentExpClass N - 1 =
          chernGen N * ∑ m ∈ Finset.range N,
            ((1 : ℚ) / (Nat.factorial (m + 1) : ℚ)) • chernGen N ^ m := by
        change (∑ j ∈ Finset.range (N + 1),
            ((1 : ℚ) ^ j / (Nat.factorial j : ℚ)) • chernGen N ^ j) - 1 = _
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
          one_smul, add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [one_pow, Algebra.mul_smul_comm, ← pow_succ']
      rw [hexp_sub, mul_pow, chernGen_pow_eq_zero_of_gt N (Nat.lt_succ_self N), zero_mul, zero_mul]

@[simp]
theorem chernCharacterHom_mk (N : ℕ) (p : ℚ[X]) :
    chernCharacterHom N (Ideal.Quotient.mk (projSpaceTruncIdeal ℚ N) p) =
      aeval (unipotentExpClass N - 1) p := by rfl

@[simp]
theorem chernCharacterHom_classU (N : ℕ) :
    chernCharacterHom N (projSpaceClassU ℚ N) = unipotentExpClass N - 1 := by
  rw [projSpaceClassU, chernCharacterHom_mk, aeval_X]

@[simp]
theorem chernCharacterHom_lineBundle (N : ℕ) :
    chernCharacterHom N (projSpaceLineBundle ℚ N) = unipotentExpClass N := by
  rw [projSpaceLineBundle_def, map_add, map_one, chernCharacterHom_classU, add_sub_cancel]

/-- **Adams Equivariance of the Rational Chern Character**: `chernCharacterHom N` intertwines
`projSpaceAdamsAlgebraAction ℚ N` (`1 + u ↦ (1 + u)^k`) with `truncatedChernAction N`
(`z ↦ k • z`) for all `k : ℕ`. -/
theorem chernCharacterHom_comm_psi (N k : ℕ) (x : ProjSpaceAlgebra ℚ N) :
    chernCharacterHom N ((projSpaceAdamsAlgebraAction ℚ N).psi k x) =
      (truncatedChernAction N).psi k (chernCharacterHom N x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projSpaceAdamsAlgebraAction_mk, chernCharacterHom_mk, chernCharacterHom_mk]
  have halg : (aeval (unipotentExpClass N - 1)).comp (polyUnipotentAdamsHom ℚ k) =
      ((truncatedChernAction N).psi k).comp (aeval (unipotentExpClass N - 1)) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, polyUnipotentAdamsHom_X, map_sub, map_pow, map_add, map_one,
      aeval_X, add_sub_cancel, psi_unipotentExpClass_eq_pow]
  exact AlgHom.congr_fun halg p

/-- Exponential tensor-power formula `ch([𝒪(m)]) = ch((1 + u)^m) = exp_N(m z)` for all `m : ℕ`. -/
theorem chernCharacterHom_lineBundle_pow (N m : ℕ) :
    chernCharacterHom N (projSpaceLineBundle ℚ N ^ m) = truncatedExp N (m : ℚ) := by
  induction m with
  | zero =>
    rw [pow_zero, map_one, Nat.cast_zero, truncatedExp_zero]
  | succ m ihm =>
    rw [pow_succ, map_mul, ihm, chernCharacterHom_lineBundle]
    change truncatedExp N (m : ℚ) * truncatedExp N 1 = truncatedExp N ((m + 1 : ℕ) : ℚ)
    rw [truncatedExp_mul, Nat.cast_add, Nat.cast_one]

/-- `chernCharacterHom N` maps the `j`-th Adams weight eigenspace of `ProjSpaceAlgebra ℚ N` into
the `j`-th weight eigenspace of `TruncatedChernAlgebra N`. -/
theorem chernCharacterHom_maps_weightSpace (N j : ℕ) {x : ProjSpaceAlgebra ℚ N}
    (hx : x ∈ algWeightSpace (projSpaceAdamsAlgebraAction ℚ N) j) :
    chernCharacterHom N x ∈ algWeightSpace (truncatedChernAction N) j := fun k hk ↦ by
  rw [← chernCharacterHom_comm_psi N k x, hx k hk, AlgHom.map_smul_of_tower]

/-- Truncated logarithmic inverse `ℚ`-algebra homomorphism `TruncatedChernAlgebra 1 →ₐ[ℚ]
ProjSpaceAlgebra ℚ 1` sending `z ↦ u` for $\mathbb{P}^1$. -/
noncomputable def chernLogHomOne : TruncatedChernAlgebra 1 →ₐ[ℚ] ProjSpaceAlgebra ℚ 1 :=
  Ideal.Quotient.liftₐ (chernIdeal 1) (aeval (projSpaceClassU ℚ 1)) <| fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, map_pow, aeval_X, projSpaceClassU_pow_succ, zero_mul]

/-- **Rational Chern-Character Algebra Isomorphism for $\mathbb{P}^1$**:
`ProjSpaceAlgebra ℚ 1 ≃ₐ[ℚ] TruncatedChernAlgebra 1`. -/
noncomputable def chernCharacterAlgEquivOne :
    ProjSpaceAlgebra ℚ 1 ≃ₐ[ℚ] TruncatedChernAlgebra 1 := by
  have hexp1 : unipotentExpClass 1 - 1 = chernGen 1 := by
    change (∑ j ∈ Finset.range 2, ((1 : ℚ) ^ j / (Nat.factorial j : ℚ)) • chernGen 1 ^ j) - 1 =
      chernGen 1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  refine AlgEquiv.ofAlgHom (chernCharacterHom 1) chernLogHomOne ?_ ?_
  · exact AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have halg : (chernCharacterHom 1).comp (aeval (projSpaceClassU ℚ 1)) =
          Ideal.Quotient.mkₐ ℚ (chernIdeal 1) := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, aeval_X, chernCharacterHom_classU, hexp1]
        rfl
      exact AlgHom.congr_fun halg p
  · exact AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have halg : chernLogHomOne.comp (aeval (unipotentExpClass 1 - 1)) =
          Ideal.Quotient.mkₐ ℚ (projSpaceTruncIdeal ℚ 1) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, hexp1]
        exact aeval_X (projSpaceClassU ℚ 1)
      exact AlgHom.congr_fun halg p

@[simp]
theorem chernCharacterAlgEquivOne_apply (x : ProjSpaceAlgebra ℚ 1) :
    chernCharacterAlgEquivOne x = chernCharacterHom 1 x := by rfl

/-- Truncated logarithmic inverse `ℚ`-algebra homomorphism `TruncatedChernAlgebra 2 →ₐ[ℚ]
ProjSpaceAlgebra ℚ 2` sending `z ↦ log_2(1 + u) = u - (1/2) u^2` for $\mathbb{P}^2$. -/
noncomputable def chernLogHomTwo : TruncatedChernAlgebra 2 →ₐ[ℚ] ProjSpaceAlgebra ℚ 2 :=
  Ideal.Quotient.liftₐ (chernIdeal 2)
    (aeval (projSpaceClassU ℚ 2 - (1 / 2 : ℚ) • projSpaceClassU ℚ 2 ^ 2)) <| fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, map_pow, aeval_X]
      let u := projSpaceClassU ℚ 2
      have hfac : u - (1 / 2 : ℚ) • u ^ 2 = u * (1 - (1 / 2 : ℚ) • u) := by
        simp only [Algebra.smul_def]
        ring
      change (u - (1 / 2 : ℚ) • u ^ 2) ^ 3 * _ = 0
      rw [hfac, mul_pow, projSpaceClassU_pow_succ, zero_mul, zero_mul]

@[simp]
theorem chernLogHomTwo_chernGen :
    chernLogHomTwo (chernGen 2) =
      projSpaceClassU ℚ 2 - (1 / 2 : ℚ) • projSpaceClassU ℚ 2 ^ 2 :=
  aeval_X _

/-- **Rational Chern-Character Algebra Isomorphism for $\mathbb{P}^2$**:
`ProjSpaceAlgebra ℚ 2 ≃ₐ[ℚ] TruncatedChernAlgebra 2` with explicit inverse `z ↦ u - u^2 / 2`. -/
noncomputable def chernCharacterAlgEquivTwo :
    ProjSpaceAlgebra ℚ 2 ≃ₐ[ℚ] TruncatedChernAlgebra 2 := by
  let u := projSpaceClassU ℚ 2
  let z := chernGen 2
  have hu3 : u ^ 3 = 0 := projSpaceClassU_pow_succ ℚ 2
  have hu4 : u ^ 4 = 0 := projSpaceClassU_pow_eq_zero_of_gt ℚ 2 (by decide : 2 < 4)
  have hz3 : z ^ 3 = 0 := chernGen_pow_eq_zero_of_gt 2 (by decide : 2 < 3)
  have hz4 : z ^ 4 = 0 := chernGen_pow_eq_zero_of_gt 2 (by decide : 2 < 4)
  have hexp2 : unipotentExpClass 2 - 1 = z + (1 / 2 : ℚ) • z ^ 2 := by
    change (∑ j ∈ Finset.range 3, ((1 : ℚ) ^ j / (Nat.factorial j : ℚ)) • z ^ j) - 1 =
      z + (1 / 2 : ℚ) • z ^ 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ((1 : ℚ) ^ 0 / (Nat.factorial 0 : ℚ)) = 1 := by norm_num
    have h1 : ((1 : ℚ) ^ 1 / (Nat.factorial 1 : ℚ)) = 1 := by norm_num
    have h2 : ((1 : ℚ) ^ 2 / (Nat.factorial 2 : ℚ)) = 1 / 2 := by norm_num
    rw [h0, h1, h2, pow_zero, pow_one, one_smul, one_smul]
    abel
  have hsq_z : (z + (1 / 2 : ℚ) • z ^ 2) ^ 2 = z ^ 2 := by
    have hexp_z : (z + (1 / 2 : ℚ) • z ^ 2) ^ 2 =
        z ^ 2 + (1 / 2 : ℚ) • z ^ 3 + (1 / 2 : ℚ) • z ^ 3 + ((1 / 2 : ℚ) ^ 2) • z ^ 4 := by
      simp only [Algebra.smul_def, map_pow]
      ring
    rw [hexp_z, hz3, hz4, smul_zero, smul_zero, add_zero, add_zero, add_zero]
  have hsq_u : (u - (1 / 2 : ℚ) • u ^ 2) ^ 2 = u ^ 2 := by
    have hexp_u : (u - (1 / 2 : ℚ) • u ^ 2) ^ 2 =
        u ^ 2 - (1 / 2 : ℚ) • u ^ 3 - (1 / 2 : ℚ) • u ^ 3 + ((1 / 2 : ℚ) ^ 2) • u ^ 4 := by
      simp only [Algebra.smul_def, map_pow]
      ring
    rw [hexp_u, hu3, hu4, smul_zero, smul_zero, sub_zero, sub_zero, add_zero]
  refine AlgEquiv.ofAlgHom (chernCharacterHom 2) chernLogHomTwo ?_ ?_
  · exact AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have halg : (chernCharacterHom 2).comp
          (aeval (u - (1 / 2 : ℚ) • u ^ 2)) = Ideal.Quotient.mkₐ ℚ (chernIdeal 2) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, map_sub, AlgHom.map_smul_of_tower, map_pow,
          chernCharacterHom_classU, hexp2, hsq_z]
        exact add_sub_cancel_right z ((1 / 2 : ℚ) • z ^ 2)
      exact AlgHom.congr_fun halg p
  · exact AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have halg : chernLogHomTwo.comp (aeval (unipotentExpClass 2 - 1)) =
          Ideal.Quotient.mkₐ ℚ (projSpaceTruncIdeal ℚ 2) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, hexp2, map_add, AlgHom.map_smul_of_tower, map_pow,
          chernLogHomTwo_chernGen, hsq_u]
        exact sub_add_cancel u ((1 / 2 : ℚ) • u ^ 2)
      exact AlgHom.congr_fun halg p

@[simp]
theorem chernCharacterAlgEquivTwo_apply (x : ProjSpaceAlgebra ℚ 2) :
    chernCharacterAlgEquivTwo x = chernCharacterHom 2 x := by rfl

end RationalChernCharacter

/-! ### 5. Explicit Integral-Localized Chern Weight Classes for $\mathbb{P}^1$ and $\mathbb{P}^2$ -/

section ExplicitLowDimChernClasses

/-- Explicit weight decomposition of `[𝒪(1)] = 1 + u` in `ProjSpaceAlgebra R 1 = R[u] / (u^2)`
valid over *every* commutative ring `R` (since `1! = 1` is already invertible over `ℤ`). -/
theorem projSpaceOne_lineBundle_weight_decomp (R : Type*) [CommRing R] :
    projSpaceLineBundle R 1 = 1 + projSpaceClassU R 1 ∧
      (1 : ProjSpaceAlgebra R 1) ∈ algWeightSpace (projSpaceAdamsAlgebraAction R 1) 0 ∧
      projSpaceClassU R 1 ∈ algWeightSpace (projSpaceAdamsAlgebraAction R 1) 1 := by
  refine ⟨rfl, one_mem_algWeightSpace_zero _, fun k _ ↦ ?_⟩
  rw [projSpaceAdamsAlgebraAction_classU, pow_one]
  have hu2 : projSpaceClassU R 1 ^ 2 = 0 := projSpaceClassU_pow_succ R 1
  have hpow : ∀ m : ℕ, (1 + projSpaceClassU R 1) ^ m = 1 + (m : R) • projSpaceClassU R 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, ihm, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have hmul : (1 + (m : R) • projSpaceClassU R 1) * (1 + projSpaceClassU R 1) =
          1 + ((m : R) • projSpaceClassU R 1 + projSpaceClassU R 1) +
            (m : R) • projSpaceClassU R 1 ^ 2 := by
        simp only [Algebra.smul_def]
        ring
      rw [hmul, hu2, smul_zero, add_zero]
  rw [hpow k, add_sub_cancel_left]

section ProjSpaceTwo

variable {R : Type*} [CommRing R]

/-- Truncated binomial expansion `(1 + u)^k = 1 + k • u + C(k, 2) • u^2` in
`ProjSpaceAlgebra R 2 = R[u] / (u^3)`. -/
theorem projSpaceTwo_lineBundle_pow (k : ℕ) :
    (1 + projSpaceClassU R 2) ^ k =
      1 + (k : R) • projSpaceClassU R 2 + (Nat.choose k 2 : R) • projSpaceClassU R 2 ^ 2 := by
  let u := projSpaceClassU R 2
  have hu3 : u ^ 3 = 0 := projSpaceClassU_pow_succ R 2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm k (k.choose 2)]
    have hmul : (1 + (k : R) • u + (Nat.choose k 2 : R) • u ^ 2) * (1 + u) =
        1 + ((k + 1 : ℕ) : R) • u + ((Nat.choose k 2 + k : ℕ) : R) • u ^ 2 +
          (Nat.choose k 2 : R) • u ^ 3 := by
      simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    rw [hmul, hu3, smul_zero, add_zero]

/-- Elementary identity `2 * Nat.choose n 2 = n * (n - 1)` for all `n : ℕ`. -/
theorem two_mul_choose_two_nat (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases d with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring

/-- First integral-localized Chern-character weight-`1` class `c₁ = u - (2!)⁻¹ • u^2` in
`ProjSpaceAlgebra R 2 = R[u] / (u^3)` whenever `(Nat.factorial 2 : R)` is a unit. -/
noncomputable def projSpaceTwoChernOne (hfac : IsUnit ((Nat.factorial 2 : R))) :
    ProjSpaceAlgebra R 2 :=
  projSpaceClassU R 2 - (↑hfac.unit⁻¹ : R) • projSpaceClassU R 2 ^ 2

/-- Second integral-localized Chern-character weight-`2` class `c₂ = (2!)⁻¹ • u^2` in
`ProjSpaceAlgebra R 2 = R[u] / (u^3)` whenever `(Nat.factorial 2 : R)` is a unit. -/
noncomputable def projSpaceTwoChernTwo (hfac : IsUnit ((Nat.factorial 2 : R))) :
    ProjSpaceAlgebra R 2 :=
  (↑hfac.unit⁻¹ : R) • projSpaceClassU R 2 ^ 2

theorem projSpaceTwoChernOne_def (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceTwoChernOne hfac =
      projSpaceClassU R 2 - (↑hfac.unit⁻¹ : R) • projSpaceClassU R 2 ^ 2 := by rfl

theorem projSpaceTwoChernTwo_def (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceTwoChernTwo hfac = (↑hfac.unit⁻¹ : R) • projSpaceClassU R 2 ^ 2 := by rfl

/-- First monomial coordinate `projSpaceCoord R 2 1 (projSpaceTwoChernOne hfac) = 1`. -/
@[simp]
theorem projSpaceCoord_projSpaceTwoChernOne (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceCoord R 2 1 (projSpaceTwoChernOne hfac) = 1 := by
  rw [projSpaceTwoChernOne_def, map_sub, map_smul]
  have h1 : projSpaceCoord R 2 1 (projSpaceClassU R 2) = 1 := by
    rw [← pow_one (projSpaceClassU R 2), projSpaceCoord_classU_pow_of_le R 2 (by decide : 1 ≤ 2) 1]
    rfl
  have h2 : projSpaceCoord R 2 1 (projSpaceClassU R 2 ^ 2) = 0 := by
    rw [projSpaceCoord_classU_pow_of_le R 2 (by decide : 1 ≤ 2) 2]
    rfl
  rw [h1, h2, smul_zero, sub_zero]

/-- Second monomial coordinate `projSpaceCoord R 2 2 (projSpaceTwoChernTwo hfac) = (2!)⁻¹`. -/
@[simp]
theorem projSpaceCoord_projSpaceTwoChernTwo (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceCoord R 2 2 (projSpaceTwoChernTwo hfac) = (↑hfac.unit⁻¹ : R) := by
  rw [projSpaceTwoChernTwo_def, map_smul]
  have h2 : projSpaceCoord R 2 2 (projSpaceClassU R 2 ^ 2) = 1 := by
    rw [projSpaceCoord_classU_pow_of_le R 2 (le_refl 2) 2]
    rfl
  rw [h2, smul_eq_mul, mul_one]

/-- `projSpaceTwoChernOne hfac ≠ 0` over every nontrivial commutative ring `R`. -/
theorem projSpaceTwoChernOne_ne_zero [Nontrivial R] (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceTwoChernOne hfac ≠ 0 := by
  intro hzero
  have hc := congr_arg (projSpaceCoord R 2 1) hzero
  rw [projSpaceCoord_projSpaceTwoChernOne, map_zero] at hc
  exact one_ne_zero hc

/-- `projSpaceTwoChernTwo hfac ≠ 0` over every nontrivial commutative ring `R`. -/
theorem projSpaceTwoChernTwo_ne_zero [Nontrivial R] (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceTwoChernTwo hfac ≠ 0 := by
  intro hzero
  have hc := congr_arg (projSpaceCoord R 2 2) hzero
  rw [projSpaceCoord_projSpaceTwoChernTwo, map_zero] at hc
  exact Units.ne_zero hfac.unit⁻¹ hc

/-- **Explicit Integral-Localized Chern Decomposition of $[\mathcal{O}(1)]$ on $\mathbb{P}^2$**:
over any commutative ring `R` in which `2! = 2` is invertible, `[𝒪(1)] = 1 + u` decomposes as
`1 + (u - u^2/2) + u^2/2` into simultaneous Adams weight-`0, 1, 2` eigenvectors satisfying the
cup-product relation `(u - u^2/2)^2 = u^2`. -/
theorem projSpaceTwo_lineBundle_weight_decomp (hfac : IsUnit ((Nat.factorial 2 : R))) :
    projSpaceLineBundle R 2 =
        1 + projSpaceTwoChernOne hfac + projSpaceTwoChernTwo hfac ∧
      (1 : ProjSpaceAlgebra R 2) ∈ algWeightSpace (projSpaceAdamsAlgebraAction R 2) 0 ∧
      projSpaceTwoChernOne hfac ∈ algWeightSpace (projSpaceAdamsAlgebraAction R 2) 1 ∧
      projSpaceTwoChernTwo hfac ∈ algWeightSpace (projSpaceAdamsAlgebraAction R 2) 2 ∧
      (projSpaceTwoChernOne hfac) ^ 2 = projSpaceClassU R 2 ^ 2 := by
  let u := projSpaceClassU R 2
  let inv2 : R := ↑hfac.unit⁻¹
  have hinv2_mul : inv2 * (2 : R) = 1 := by
    have hcast : (2 : R) = (Nat.factorial 2 : R) := by norm_num [Nat.factorial]
    rw [hcast]
    exact hfac.val_inv_mul
  have hu3 : u ^ 3 = 0 := projSpaceClassU_pow_succ R 2
  have hu4 : u ^ 4 = 0 := projSpaceClassU_pow_eq_zero_of_gt R 2 (by decide : 2 < 4)
  have hpsi_u : ∀ k : ℕ, (projSpaceAdamsAlgebraAction R 2).psi k u =
      (k : R) • u + (Nat.choose k 2 : R) • u ^ 2 := fun k ↦ by
    rw [projSpaceAdamsAlgebraAction_classU, projSpaceTwo_lineBundle_pow]
    abel
  have hpsi_u2 : ∀ k : ℕ, (projSpaceAdamsAlgebraAction R 2).psi k (u ^ 2) =
      (k : R) ^ 2 • u ^ 2 := fun k ↦ by
    rw [map_pow, hpsi_u k]
    have hsq : ((k : R) • u + (Nat.choose k 2 : R) • u ^ 2) ^ 2 =
        (k : R) ^ 2 • u ^ 2 + ((2 : R) * (k : R) * (Nat.choose k 2 : R)) • u ^ 3 +
          (Nat.choose k 2 : R) ^ 2 • u ^ 4 := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
      ring
    rw [hsq, hu3, hu4, smul_zero, smul_zero, add_zero, add_zero]
  refine ⟨?_, one_mem_algWeightSpace_zero _, fun k hk ↦ ?_, fun k _ ↦ ?_, ?_⟩
  · change 1 + u = 1 + (u - inv2 • u ^ 2) + inv2 • u ^ 2
    abel
  · have hchoose : (Nat.choose k 2 : R) = inv2 * ((k : R) ^ 2 - (k : R)) := by
      rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
      have hnat := congr_arg (Nat.castRingHom R) (two_mul_choose_two_nat (1 + d))
      simp only [map_mul, eq_natCast, Nat.cast_ofNat, Nat.add_sub_cancel_left] at hnat
      have hsub : (2 : R) * (Nat.choose (1 + d) 2 : R) =
          ((1 + d : ℕ) : R) ^ 2 - ((1 + d : ℕ) : R) := by
        rw [hnat]
        push_cast
        ring
      calc
        (Nat.choose (1 + d) 2 : R) = (inv2 * (2 : R)) * (Nat.choose (1 + d) 2 : R) := by
              rw [hinv2_mul, one_mul]
        _ = inv2 * ((2 : R) * (Nat.choose (1 + d) 2 : R)) := by ring
        _ = inv2 * (((1 + d : ℕ) : R) ^ 2 - ((1 + d : ℕ) : R)) := by rw [hsub]
    change (projSpaceAdamsAlgebraAction R 2).psi k (u - inv2 • u ^ 2) =
      (k : R) ^ 1 • (u - inv2 • u ^ 2)
    rw [map_sub, AlgHom.map_smul_of_tower, hpsi_u k, hpsi_u2 k, hchoose, pow_one]
    simp only [Algebra.smul_def, map_mul, map_sub]
    ring
  · change (projSpaceAdamsAlgebraAction R 2).psi k (inv2 • u ^ 2) =
      (k : R) ^ 2 • (inv2 • u ^ 2)
    rw [AlgHom.map_smul_of_tower, hpsi_u2 k, smul_comm]
  · change (u - inv2 • u ^ 2) ^ 2 = u ^ 2
    have hexp : (u - inv2 • u ^ 2) ^ 2 =
        u ^ 2 - ((2 : R) * inv2) • u ^ 3 + (inv2 ^ 2) • u ^ 4 := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp, hu3, hu4, smul_zero, smul_zero, sub_zero, add_zero]

end ProjSpaceTwo

end ExplicitLowDimChernClasses

end PaperLib.KTheory.AdamsProjector.ChernBridge
