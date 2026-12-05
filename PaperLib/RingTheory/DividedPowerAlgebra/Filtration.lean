module

public import PaperLib.RingTheory.DividedPowerAlgebra.DividedPowers
public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
public import TauCeti.RingTheory.DividedPowerAlgebra.RobyAlgebra

import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Coplethysm, Plethysm, Divided Power Filtration, and Roby Algebras

Over commutative semirings and commutative rings `R`, we establish universal `coplethysm` and
`plethysm`, the decreasing divided power filtration `dpFiltration` on `DividedPowerAlgebra R M`
with its graded pieces `dpFiltrationGradedPieceEquiv`, divided-power degree rules
(`dpow_mem_homogeneousSubmodule`, `dpow_mem_dpFiltration`, `isSubDPIdeal_dpFiltration`), rational
augmentation-power equality, and `ZMod 2` separation, together with ring, commutativity
(`homogeneousMul_comm`), functoriality (`map`, `mapEquiv`), and base-change (`baseChangeEquiv`)
enhancements of `RobyAlgebra`.

## Main declarations

* `DividedPowerAlgebra.coplethysm`, `DividedPowerAlgebra.plethysm`,
  `DividedPowerAlgebra.plethysm_dp`, `DividedPowerAlgebra.plethysm_coplethysm_dp`,
  `DividedPowerAlgebra.baseChangeHomogeneousEquiv_toPolynomialLaw_plethysm_comp_gamma_toFun`,
  `DividedPowerAlgebra.eq_plethysm_of_baseChange`,
  `DividedPowerAlgebra.mapHomogeneousSubmodule_comp_plethysm`
* `DividedPowerAlgebra.dpFiltration`, `DividedPowerAlgebra.dpFiltrationGradedPieceEquiv`,
  `DividedPowerAlgebra.dpow_mem_homogeneousSubmodule`, `DividedPowerAlgebra.dpow_mem_dpFiltration`,
  `DividedPowerAlgebra.isSubDPIdeal_dpFiltration`,
  `DividedPowerAlgebra.dpFiltration_eq_augmentationIdeal_pow`,
  `DividedPowerAlgebra.augmentationIdeal_sq_lt_dpFiltration_two_zmod_two`
* `DividedPowerAlgebra.homogeneousMul_comm`, `DividedPowerAlgebra.RobyAlgebra.instRing`,
  `DividedPowerAlgebra.RobyAlgebra.instCommSemiring`,
  `DividedPowerAlgebra.RobyAlgebra.instCommRing`,
  `DividedPowerAlgebra.RobyAlgebra.map`, `DividedPowerAlgebra.RobyAlgebra.mapEquiv`,
  `DividedPowerAlgebra.RobyAlgebra.baseChangeEquiv`
-/

public section
noncomputable section
universe u
open Finset MvPolynomial TensorProduct
open scoped DirectSum

namespace DividedPowerAlgebra

section Coplethysm
variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] (d e : ℕ)
/-- **Universal coplethysm**: the unique `R`-linear map `Γ_R^{d * e}(M) →ₗ[R] Γ_R^d(Γ_R^e(M))`
classifying `gamma R (Γ_R^e(M)) d ∘ gamma R M e`, sending `dp R (d * e) m` to `dp R d (dp R e m)`.
-/
def coplethysm :
    homogeneousSubmodule (R := R) (M := M) (d * e) →ₗ[R]
      homogeneousSubmodule (R := R) (M := homogeneousSubmodule (R := R) (M := M) e) d :=
  (homogeneousLawEquiv R M _ (d * e)).symm
    ⟨(gamma R (homogeneousSubmodule (R := R) (M := M) e) d).comp (gamma R M e),
      by simpa [mul_comm] using
        (isHomogeneousOfDegree_gamma (R := R)
          (M := homogeneousSubmodule (R := R) (M := M) e) d).comp
          (isHomogeneousOfDegree_gamma (R := R) (M := M) e)⟩

theorem coplethysm_def :
    coplethysm R M d e = (homogeneousLawEquiv R M _ (d * e)).symm
      ⟨(gamma R (homogeneousSubmodule (R := R) (M := M) e) d).comp (gamma R M e),
        by simpa [mul_comm] using
          (isHomogeneousOfDegree_gamma (R := R)
            (M := homogeneousSubmodule (R := R) (M := M) e) d).comp
            (isHomogeneousOfDegree_gamma (R := R) (M := M) e)⟩ := by rfl
variable {R M d e}
@[simp, grind =] theorem toPolynomialLaw_coplethysm_comp_gamma :
    (coplethysm R M d e).toPolynomialLaw.comp (gamma R M (d * e)) =
      (gamma R (homogeneousSubmodule (R := R) (M := M) e) d).comp (gamma R M e) := by
  rw [← coe_homogeneousLawMap_apply, ← homogeneousLawEquiv_apply, coplethysm_def,
    LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem coplethysm_dp (d e : ℕ) (m : M) :
    coplethysm R M d e ⟨dp R (d * e) m, dp_mem_homogeneousSubmodule (d * e) m⟩ =
      ⟨dp R d ⟨dp R e m, dp_mem_homogeneousSubmodule e m⟩, dp_mem_homogeneousSubmodule d _⟩ := by
  rw [coplethysm_def, homogeneousLawEquiv_symm_apply_dp]; dsimp only
  rw [PolynomialLaw.ground_apply, PolynomialLaw.comp_toFun', Function.comp_apply,
    PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun, gamma_toFun_tmul, one_pow,
    gamma_toFun_tmul, one_pow, TensorProduct.lid_tmul, one_smul]

/-- Naturality of `DividedPowerAlgebra.coplethysm` with respect to `f : M →ₗ[R] N`. -/
theorem coplethysm_comp_mapHomogeneousSubmodule {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (d e : ℕ) :
    mapHomogeneousSubmodule (mapHomogeneousSubmodule f e) d ∘ₗ coplethysm R M d e =
      coplethysm R N d e ∘ₗ mapHomogeneousSubmodule f (d * e) := by
  symm
  rw [coplethysm_def, coplethysm_def, homogeneousLawEquiv_symm_comp_mapHomogeneousSubmodule_eq_iff]
  dsimp only; rw [← PolynomialLaw.comp_assoc, gamma_comp_toPolynomialLaw, PolynomialLaw.comp_assoc,
    gamma_comp_toPolynomialLaw, ← PolynomialLaw.comp_assoc]
end Coplethysm

section Filtration
variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
private def dpFiltrationSubmodule (n : ℕ) : Submodule R (DividedPowerAlgebra R M) :=
  ⨆ (d : ℕ) (_ : n ≤ d), homogeneousSubmodule (R := R) (M := M) d

private theorem homogeneousSubmodule_le_dpFiltrationSubmodule {n d : ℕ} (hnd : n ≤ d) :
    homogeneousSubmodule (R := R) (M := M) d ≤ dpFiltrationSubmodule R M n :=
  le_iSup₂ (f := fun (k : ℕ) (_ : n ≤ k) ↦ homogeneousSubmodule (R := R) (M := M) k) d hnd

private theorem mem_dpFiltrationSubmodule_iff {n : ℕ} {z : DividedPowerAlgebra R M} :
    z ∈ dpFiltrationSubmodule R M n ↔ ∀ d < n, homogeneousProj R M d z = 0 := by
  classical
  refine ⟨fun hz d hd ↦ (iSup₂_le (fun k _ x hx ↦ ?_) :
      dpFiltrationSubmodule R M n ≤ LinearMap.ker (homogeneousProj R M d)) hz, fun hz ↦ ?_⟩
  · rw [LinearMap.mem_ker, homogeneousProj_apply, DirectSum.decompose_of_mem _ hx,
      DirectSum.of_eq_of_ne _ _ _ (by omega)]
  · let dec := DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) z
    have hsum : (∑ d ∈ dec.support, (dec d : DividedPowerAlgebra R M)) = z := by
      simpa [dec] using DirectSum.sum_support_decompose (homogeneousSubmodule (R := R) (M := M)) z
    rw [← hsum]; refine Submodule.sum_mem _ fun d _ ↦ ?_
    rcases lt_or_ge d n with hdn | hnd
    · have h0 : dec d = 0 := by simpa [dec, homogeneousProj_apply] using hz d hdn
      rw [h0, ZeroMemClass.coe_zero]; exact Submodule.zero_mem _
    · exact homogeneousSubmodule_le_dpFiltrationSubmodule R M hnd (dec d).2

/-- **Decreasing divided power filtration** `Γ_R^{≥ n}(M)` on `DividedPowerAlgebra R M`, the ideal
whose underlying `R`-submodule is `⨆ (d : ℕ) (_ : n ≤ d), homogeneousSubmodule d`. -/
def dpFiltration (n : ℕ) : Ideal (DividedPowerAlgebra R M) where
  __ := dpFiltrationSubmodule R M n
  smul_mem' a {x} hx := by
    classical
    change a * x ∈ dpFiltrationSubmodule R M n
    let dec := DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) a
    have ha : (∑ k ∈ dec.support, (dec k : DividedPowerAlgebra R M)) = a := by
      simpa [dec] using DirectSum.sum_support_decompose (homogeneousSubmodule (R := R) (M := M)) a
    rw [← ha, sum_mul]; refine Submodule.sum_mem _ fun k _ ↦ (iSup₂_le (fun d _ y hy ↦
      homogeneousSubmodule_le_dpFiltrationSubmodule R M (by omega : n ≤ k + d)
        (mul_mem_homogeneousSubmodule (dec k).2 hy)) : dpFiltrationSubmodule R M n ≤
      (dpFiltrationSubmodule R M n).comap (LinearMap.mulLeft R (dec k : DividedPowerAlgebra R M)))
      hx

/-- The underlying `R`-submodule of `dpFiltration R M n` is the supremum of
`homogeneousSubmodule d` over all degrees `d ≥ n`. -/
theorem toSubmodule_dpFiltration (n : ℕ) :
    (dpFiltration R M n).restrictScalars R =
      ⨆ (d : ℕ) (_ : n ≤ d), homogeneousSubmodule (R := R) (M := M) d := by rfl
variable {R M}
@[simp, grind =] theorem mem_dpFiltration_iff {n : ℕ} {z : DividedPowerAlgebra R M} :
    z ∈ dpFiltration R M n ↔ ∀ d < n, homogeneousProj R M d z = 0 :=
  mem_dpFiltrationSubmodule_iff R M

/-- Every homogeneous piece of degree `d ≥ n` lies inside `dpFiltration R M n`. -/
theorem homogeneousSubmodule_le_dpFiltration {n d : ℕ} (hnd : n ≤ d) :
    homogeneousSubmodule (R := R) (M := M) d ≤ (dpFiltration R M n).restrictScalars R :=
  homogeneousSubmodule_le_dpFiltrationSubmodule R M hnd

/-- Every divided-power generator `dp R d m` of degree `d ≥ n` belongs to `dpFiltration R M n`. -/
theorem dp_mem_dpFiltration {n d : ℕ} (hnd : n ≤ d) (m : M) : dp R d m ∈ dpFiltration R M n :=
  homogeneousSubmodule_le_dpFiltration hnd (dp_mem_homogeneousSubmodule d m)

variable (R M) in
@[simp, grind =] theorem dpFiltration_zero : dpFiltration R M 0 = ⊤ := by ext z; simp

variable (R M) in
@[simp, grind =] theorem dpFiltration_one : dpFiltration R M 1 = augmentationIdeal R M := by
  ext z; rw [mem_dpFiltration_iff, mem_augmentationIdeal]; refine ⟨fun h ↦ ?_, fun hz d hd ↦ ?_⟩
  · have h0 := congrArg Subtype.val (h 0 (by omega))
    rw [ZeroMemClass.coe_zero, homogeneousProj_apply, coe_decompose_apply_zero] at h0
    simpa using congrArg (augmentation R M) h0
  · obtain rfl : d = 0 := by omega
    exact Subtype.ext <| by
      rw [ZeroMemClass.coe_zero, homogeneousProj_apply, coe_decompose_apply_zero, hz, map_zero]

variable (R M) in
/-- `DividedPowerAlgebra.dpFiltration R M` is antitone. -/
theorem dpFiltration_antitone : Antitone (dpFiltration R M) := fun _ _ hmn _ hz ↦
  mem_dpFiltration_iff.mpr fun d hd ↦ mem_dpFiltration_iff.mp hz d (lt_of_lt_of_le hd hmn)

variable (R M) in
/-- Multiplicativity: `dpFiltration R M m * dpFiltration R M n ≤ dpFiltration R M (m + n)`. -/
theorem dpFiltration_mul_le (m n : ℕ) :
    dpFiltration R M m * dpFiltration R M n ≤ dpFiltration R M (m + n) := by
  rw [Ideal.mul_le]; intro x hx y hy
  refine (iSup₂_le (fun a _ u hu ↦ (iSup₂_le (fun b _ v hv ↦
    homogeneousSubmodule_le_dpFiltration (by omega : m + n ≤ a + b)
      (mul_mem_homogeneousSubmodule hu hv)) : dpFiltrationSubmodule R M n ≤
    ((dpFiltration R M (m + n)).restrictScalars R).comap (LinearMap.mulLeft R u)) hy) :
    dpFiltrationSubmodule R M m ≤
      ((dpFiltration R M (m + n)).restrictScalars R).comap (LinearMap.mulRight R y)) hx

variable (R M) in
@[simp, grind =] theorem iInf_dpFiltration : (⨅ n : ℕ, dpFiltration R M n) = ⊥ := by
  ext z; rw [Ideal.mem_iInf, Ideal.mem_bot]; simp only [mem_dpFiltration_iff]
  refine ⟨fun h ↦ (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M))).injective ?_, ?_⟩
  · rw [DirectSum.decompose_zero]; ext d; have hd := h (d + 1) d (by omega)
    rw [homogeneousProj_apply] at hd; rw [hd, DirectSum.zero_apply]
  · rintro rfl _ d _; exact map_zero _

variable (R M) in
/-- Every `n`-th power of the augmentation ideal lies in `dpFiltration R M n`. -/
theorem augmentationIdeal_pow_le_dpFiltration (n : ℕ) :
    augmentationIdeal R M ^ n ≤ dpFiltration R M n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Submodule.pow_succ]
    exact (Ideal.mul_mono ih (dpFiltration_one R M).symm.le).trans (dpFiltration_mul_le R M k 1)
end Filtration

section RatFiltration
variable (R M : Type*) [CommSemiring R] [Algebra ℚ R] [AddCommMonoid M] [Module R M]
/-- Over any commutative `ℚ`-algebra `R`, `dpFiltration R M n = augmentationIdeal R M ^ n`. -/
theorem dpFiltration_eq_augmentationIdeal_pow (n : ℕ) :
    dpFiltration R M n = augmentationIdeal R M ^ n := by
  refine le_antisymm ?_ (augmentationIdeal_pow_le_dpFiltration R M n)
  change (dpFiltration R M n).restrictScalars R ≤ (augmentationIdeal R M ^ n).restrictScalars R
  rw [toSubmodule_dpFiltration]
  refine iSup₂_le fun d hnd ↦ homogeneousSubmodule_le_iff.mpr fun l hl ↦ ?_
  have hprod : ∀ l' : List (ℕ × M), (l'.map fun nm ↦ dp R nm.1 nm.2).prod ∈
      augmentationIdeal R M ^ (l'.map Prod.fst).sum := fun l' ↦ by
    induction l' with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | cons nm tail ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]; rcases eq_or_ne nm.1 0 with h0 | _
      · rw [h0, dp_zero, one_mul, zero_add]; exact ih
      · have hdp : dp R nm.1 nm.2 = Ring.inverse (nm.1.factorial : R) • (dp R 1 nm.2 ^ nm.1) := by
          rw [← natFactorial_mul_dp_eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
            Ring.inverse_mul_cancel _ (IsUnit.natCast_factorial_of_algebra ℚ nm.1), one_smul]
        have hhead : dp R nm.1 nm.2 ∈ augmentationIdeal R M ^ nm.1 := by
          rw [hdp, Algebra.smul_def]
          exact Ideal.mul_mem_left _ _
            (Ideal.pow_mem_pow (dp_mem_augmentationIdeal one_ne_zero nm.2) _)
        rcases eq_or_ne (tail.map Prod.fst).sum 0 with htail0 | htail_pos
        · rw [htail0, add_zero]; exact Ideal.mul_mem_right _ _ hhead
        · rw [Submodule.pow_add _ htail_pos]; exact Ideal.mul_mem_mul hhead ih
  exact Ideal.pow_le_pow_right hnd (hl ▸ hprod l)
end RatFiltration

section CharTwoFiltration
/-- Over `ZMod 2`, `dp (ZMod 2) 2 1` lies in `dpFiltration (ZMod 2) (ZMod 2) 2`. -/
theorem dp_two_one_mem_dpFiltration_two_zmod_two :
    dp (ZMod 2) 2 (1 : ZMod 2) ∈ dpFiltration (ZMod 2) (ZMod 2) 2 :=
  dp_mem_dpFiltration le_rfl (1 : ZMod 2)

/-- Over `ZMod 2`, `dp (ZMod 2) 2 1 ∉ augmentationIdeal (ZMod 2) (ZMod 2) ^ 2`. -/
theorem dp_two_one_notMem_augmentationIdeal_sq_zmod_two :
    dp (ZMod 2) 2 (1 : ZMod 2) ∉ augmentationIdeal (ZMod 2) (ZMod 2) ^ 2 := by
  obtain ⟨f, hf⟩ := exists_algHom_trivSqZeroExt_dp; intro hmem
  have haug : augmentationIdeal (ZMod 2) (ZMod 2) ≤
      Ideal.comap f.toRingHom (Ideal.span {TrivSqZeroExt.inr (1 : ZMod 2)}) := by
    rw [augmentationIdeal_eq_span, Ideal.span_le]; rintro _ ⟨n, a, hn, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf,
      ite_eq_right hn]; split_ifs
    · rw [show TrivSqZeroExt.inr (R := ZMod 2) a =
          (TrivSqZeroExt.inl a : TrivSqZeroExt (ZMod 2) (ZMod 2)) * TrivSqZeroExt.inr 1 by
        rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.zero_mem _
  have hsq : augmentationIdeal (ZMod 2) (ZMod 2) ^ 2 ≤ RingHom.ker f.toRingHom := by
    rw [sq]; refine (Ideal.mul_mono haug haug).trans (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx hy
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    have h0 : Ideal.span ({TrivSqZeroExt.inr (1 : ZMod 2)} :
        Set (TrivSqZeroExt (ZMod 2) (ZMod 2))) * Ideal.span {TrivSqZeroExt.inr 1} = ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton, TrivSqZeroExt.inr_mul_inr,
        Ideal.span_singleton_zero]
    exact Ideal.mem_bot.mp (h0 ▸ Ideal.mul_mem_mul hx hy)
  have hf2 : f (dp (ZMod 2) 2 (1 : ZMod 2)) = 0 := hsq hmem
  rw [hf] at hf2; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hf2
  exact one_ne_zero (TrivSqZeroExt.inr_injective (R := ZMod 2)
    (hf2.trans (TrivSqZeroExt.inr_zero (R := ZMod 2)).symm))

/-- Over `ZMod 2`, `augmentationIdeal ^ 2` is strictly smaller than `dpFiltration 2`. -/
theorem augmentationIdeal_sq_lt_dpFiltration_two_zmod_two :
    augmentationIdeal (ZMod 2) (ZMod 2) ^ 2 < dpFiltration (ZMod 2) (ZMod 2) 2 :=
  lt_of_le_of_ne (augmentationIdeal_pow_le_dpFiltration (ZMod 2) (ZMod 2) 2) fun heq ↦
    dp_two_one_notMem_augmentationIdeal_sq_zmod_two
      (heq ▸ dp_two_one_mem_dpFiltration_two_zmod_two)
end CharTwoFiltration

section GradedPiece
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
/-- Typeclass shortcut helping `Submodule.hasQuotient` synthesize `CommRing` on
`DividedPowerAlgebra R M`. -/
instance instCommRingDividedPowerAlgebra : CommRing (DividedPowerAlgebra R M) :=
  RingCon.instCommRingQuotient (ringCon R M)

/-- **Associated graded piece isomorphism** of the divided power filtration: over any commutative
ring `R`, `homogeneousProj R M n` induces
`(dpFiltration R M n ⧸ dpFiltration R M (n + 1)) ≃ₗ[R] Γ_R^n(M)`. -/
def dpFiltrationGradedPieceEquiv (n : ℕ) :
    (↥(dpFiltration R M n) ⧸
      Submodule.comap (dpFiltration R M n).subtype (dpFiltration R M (n + 1))) ≃ₗ[R]
      homogeneousSubmodule (R := R) (M := M) n := by
  let K : Submodule (DividedPowerAlgebra R M) ↥(dpFiltration R M n) :=
    Submodule.comap (dpFiltration R M n).subtype (dpFiltration R M (n + 1))
  let p : dpFiltration R M n →ₗ[R] homogeneousSubmodule (R := R) (M := M) n :=
    homogeneousProj R M n ∘ₗ ((dpFiltration R M n).restrictScalars R).subtype
  let fwd : (↥(dpFiltration R M n) ⧸ K) →ₗ[R] homogeneousSubmodule (R := R) (M := M) n :=
    { toFun := Quotient.lift p fun a b hab ↦ sub_eq_zero.mp <| (map_sub p a b).symm.trans <|
        mem_dpFiltration_iff.mp (Submodule.mem_comap.mp ((Submodule.quotientRel_def K).mp hab)) n
          (Nat.lt_succ_self n)
      map_add' := fun x y ↦ by
        rcases Quotient.exists_rep x with ⟨a, rfl⟩; rcases Quotient.exists_rep y with ⟨b, rfl⟩
        exact map_add p a b
      map_smul' := fun r x ↦ by rcases Quotient.exists_rep x with ⟨a, rfl⟩; exact map_smul p r a }
  let inv : homogeneousSubmodule (R := R) (M := M) n →ₗ[R] (↥(dpFiltration R M n) ⧸ K) :=
    ⟨⟨fun x ↦ Submodule.Quotient.mk ⟨x.1, homogeneousSubmodule_le_dpFiltration le_rfl x.2⟩,
      fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x ↦ Subtype.ext <|
    congrArg Subtype.val (LinearMap.congr_fun (homogeneousProj_comp_subtype (R := R) (M := M) n) x))
    (LinearMap.ext fun x ↦ ?_)
  rcases Quotient.exists_rep x with ⟨⟨z, hz⟩, rfl⟩
  change (Submodule.Quotient.mk (p := K) ⟨(homogeneousProj R M n z : DividedPowerAlgebra R M),
      homogeneousSubmodule_le_dpFiltration le_rfl (homogeneousProj R M n z).2⟩ :
      ↥(dpFiltration R M n) ⧸ K) = Submodule.Quotient.mk (p := K) ⟨z, hz⟩
  rw [Submodule.Quotient.eq]
  change (homogeneousProj R M n z : DividedPowerAlgebra R M) - z ∈ dpFiltration R M (n + 1)
  rw [mem_dpFiltration_iff]; intro d hd; rw [map_sub, sub_eq_zero]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
  · rw [mem_dpFiltration_iff.mp hz d hlt, homogeneousProj_apply,
      DirectSum.decompose_of_mem _ (homogeneousProj R M n z).2,
      DirectSum.of_eq_of_ne _ _ _ (by omega)]
  · exact Subtype.ext <| by
      rw [homogeneousProj_apply, DirectSum.decompose_of_mem_same _ (homogeneousProj R M d z).2]
variable {R M}
@[simp, grind =] theorem dpFiltrationGradedPieceEquiv_mk (n : ℕ) (x : ↥(dpFiltration R M n)) :
    dpFiltrationGradedPieceEquiv R M n (Submodule.Quotient.mk x) = homogeneousProj R M n x.1 := by
  rw [dpFiltrationGradedPieceEquiv]; rfl

@[simp, grind =] theorem dpFiltrationGradedPieceEquiv_symm_apply (n : ℕ)
    (x : homogeneousSubmodule (R := R) (M := M) n) :
    (dpFiltrationGradedPieceEquiv R M n).symm x =
      Submodule.Quotient.mk ⟨x.1, homogeneousSubmodule_le_dpFiltration le_rfl x.2⟩ := by
  rw [dpFiltrationGradedPieceEquiv]; rfl

private theorem homogeneousSubmodule_le_augmentationIdeal {e : ℕ} (he : e ≠ 0) :
    homogeneousSubmodule (R := R) (M := M) e ≤ (augmentationIdeal R M).restrictScalars R := by
  rw [← dpFiltration_one]; exact homogeneousSubmodule_le_dpFiltration (by omega)

/-- Homogeneous degree rule for canonical divided powers (`e ≠ 0`): if `z` is homogeneous of
positive degree `e`, then `(dividedPowers R M).dpow k z` is homogeneous of degree `k * e`. -/
theorem dpow_mem_homogeneousSubmodule {e : ℕ} (he : e ≠ 0) (k : ℕ) {z : DividedPowerAlgebra R M}
    (hz : z ∈ homogeneousSubmodule (R := R) (M := M) e) :
    (dividedPowers R M).dpow k z ∈ homogeneousSubmodule (R := R) (M := M) (k * e) := by
  induction hz using homogeneousSubmodule_induction generalizing k with
  | prod_dp l hl =>
    have hex : ∃ nm ∈ l, nm.1 ≠ 0 := by
      by_contra! h0; exact he (hl.symm.trans (List.sum_eq_zero fun x hx ↦ by
        obtain ⟨nm, hnm, rfl⟩ := List.mem_map.mp hx; exact h0 nm hnm))
    obtain ⟨nm, hnm, hne⟩ := hex; obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hnm
    have hcomm : ((l₁ ++ nm :: l₂).map fun p : ℕ × M ↦ dp R p.1 p.2).prod =
        ((l₁ ++ l₂).map fun p : ℕ × M ↦ dp R p.1 p.2).prod * dp R nm.1 nm.2 := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
    have hsum : k * ((l₁ ++ l₂).map Prod.fst).sum + k * nm.1 = k * e := by
      rw [← mul_add, ← hl]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
    have hpow : ((l₁ ++ l₂).map fun p : ℕ × M ↦ dp R p.1 p.2).prod ^ k ∈
        homogeneousSubmodule (R := R) (M := M) (k * ((l₁ ++ l₂).map Prod.fst).sum) := by
      simpa [smul_eq_mul] using SetLike.pow_mem_graded k
        (prod_dp_mem_homogeneousSubmodule (R := R) (l₁ ++ l₂))
    rw [hcomm, (dividedPowers R M).dpow_mul (dp_mem_augmentationIdeal hne nm.2), dpow_dp hne]
    exact hsum ▸ mul_mem_homogeneousSubmodule hpow
      (nsmul_mem (dp_mem_homogeneousSubmodule (k * nm.1) nm.2) _)
  | zero =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [zero_mul, (dividedPowers R M).dpow_zero (augmentationIdeal R M).zero_mem]
      exact one_mem_homogeneousSubmodule
    · rw [(dividedPowers R M).dpow_eval_zero hk]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [(dividedPowers R M).dpow_add (homogeneousSubmodule_le_augmentationIdeal he hx)
      (homogeneousSubmodule_le_augmentationIdeal he hy)]
    exact Submodule.sum_mem _ fun pq hpq ↦
      (by rw [← add_mul, Finset.mem_antidiagonal.mp hpq] : pq.1 * e + pq.2 * e = k * e) ▸
        mul_mem_homogeneousSubmodule (ihx pq.1) (ihy pq.2)
  | smul r x hx ihx =>
    rw [Algebra.smul_def, (dividedPowers R M).dpow_mul
      (homogeneousSubmodule_le_augmentationIdeal he hx), ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (r ^ k) (ihx k)

/-- Filtration degree rule for canonical divided powers (`n ≠ 0`): if `z ∈ dpFiltration R M n`,
then `(dividedPowers R M).dpow k z ∈ dpFiltration R M (k * n)` for all `k : ℕ`. -/
theorem dpow_mem_dpFiltration {n : ℕ} (hn : n ≠ 0) (k : ℕ) {z : DividedPowerAlgebra R M}
    (hz : z ∈ dpFiltration R M n) :
    (dividedPowers R M).dpow k z ∈ dpFiltration R M (k * n) := by
  classical
  let dec := DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) z
  have hsum : (∑ d ∈ dec.support, (dec d : DividedPowerAlgebra R M)) = z := by
    simpa [dec] using DirectSum.sum_support_decompose (homogeneousSubmodule (R := R) (M := M)) z
  have hmem : ∀ d ∈ dec.support, n ≤ d := fun d hd ↦ by
    by_contra hlt; have h0 := mem_dpFiltration_iff.mp hz d (Nat.lt_of_not_ge hlt)
    rw [homogeneousProj_apply] at h0; exact (DFinsupp.mem_support_iff.mp hd) h0
  have hind : ∀ s : Finset ℕ, (∀ d ∈ s, n ≤ d) → ∀ m : ℕ,
      (dividedPowers R M).dpow m (∑ d ∈ s, (dec d : DividedPowerAlgebra R M)) ∈
        dpFiltration R M (m * n) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro _ m; rw [Finset.sum_empty]; rcases eq_or_ne m 0 with rfl | hm
      · rw [zero_mul, mem_dpFiltration_iff]; intro _ hd; omega
      · rw [(dividedPowers R M).dpow_eval_zero hm]; exact Submodule.zero_mem _
    | insert a s has ih =>
      intro hs m
      have han : n ≤ a := hs a (Finset.mem_insert_self a s)
      have hsn : ∀ d ∈ s, n ≤ d := fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)
      have hza : (dec a : DividedPowerAlgebra R M) ∈ augmentationIdeal R M :=
        homogeneousSubmodule_le_augmentationIdeal (by omega) (dec a).2
      have hzs : (∑ d ∈ s, (dec d : DividedPowerAlgebra R M)) ∈ augmentationIdeal R M :=
        Submodule.sum_mem _ fun d hd ↦ homogeneousSubmodule_le_augmentationIdeal
          (by have := hsn d hd; omega) (dec d).2
      rw [Finset.sum_insert has, (dividedPowers R M).dpow_add hza hzs]
      refine Submodule.sum_mem _ fun pq hpq ↦ ?_
      have hp := homogeneousSubmodule_le_dpFiltration (Nat.mul_le_mul_left pq.1 han)
        (dpow_mem_homogeneousSubmodule (by omega) pq.1 (dec a).2)
      exact (by rw [← add_mul, Finset.mem_antidiagonal.mp hpq] : pq.1 * n + pq.2 * n = m * n) ▸
        dpFiltration_mul_le R M _ _ (Ideal.mul_mem_mul hp (ih hsn pq.2))
  exact hsum ▸ hind dec.support hmem k

/-- Every positive filtration stage `dpFiltration R M n` (`n ≠ 0`) is a sub-divided-power ideal of
`dividedPowers R M`. -/
theorem isSubDPIdeal_dpFiltration {n : ℕ} (hn : n ≠ 0) :
    (dividedPowers R M).IsSubDPIdeal (dpFiltration R M n) :=
  ⟨dpFiltration_one R M ▸ dpFiltration_antitone R M (Nat.one_le_iff_ne_zero.mpr hn),
    fun k hk _ hz ↦ dpFiltration_antitone R M (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk))
      (dpow_mem_dpFiltration hn k hz)⟩
end GradedPiece

section Plethysm
variable (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (d : ℕ) {e : ℕ}
@[instance_reducible]
private def commRingOfAlgebra (S : Type*) [CommSemiring S] [Algebra R S] : CommRing S :=
  let g : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  { (inferInstance : CommSemiring S), g with
    intCast := fun z ↦ algebraMap R S z, intCast_ofNat := by simp
    intCast_negSucc := fun n ↦ by rw [Int.cast_negSucc, map_neg, map_natCast] }

private theorem commRingOfAlgebra_eq (S : Type*) [inst : CommRing S] [Algebra R S] :
    commRingOfAlgebra R S = inst := by
  have hn (x : S) : (-1 : R) • x = -x := by rw [neg_smul, one_smul]
  have hs (x y : S) : x + (-1 : R) • y = x - y := by rw [hn, ← sub_eq_add_neg]
  have hz (z : ℤ) (x : S) : (z : R) • x = z • x := by
    rw [Algebra.smul_def, map_intCast, zsmul_eq_mul]
  have hi (z : ℤ) : algebraMap R S z = (z : S) := map_intCast (algebraMap R S) z
  let g : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  change @CommRing.mk S (@Ring.mk S inst.toCommSemiring.toSemiring g.toNeg g.toSub g.toZSMul
      _ _ _ _ _ { intCast := fun z ↦ algebraMap R S z } _ _) _ = inst
  cases inst with | @mk r _ => cases r with | @mk _ n sb zs _ _ _ _ _ ic _ _ =>
    have : g.toNeg = n := congrArg Neg.mk (funext hn)
    have : g.toSub = sb := congrArg Sub.mk (funext₂ hs)
    have : g.toZSMul = zs := congrArg ZSMul.mk (funext₂ hz)
    have : ({ intCast := fun z ↦ algebraMap R S z } : IntCast S) = ic :=
      congrArg IntCast.mk (funext hi); congr

section ScalarExtHelper
variable {R M} {S S' : Type*} [CommSemiring S] [Algebra R S] [CommSemiring S'] [Algebra R S']
private def mapScalarExtLin (φ : S →ₐ[R] S') :
    @LinearMap S S _ _ (RingHom.id S) (S ⊗[R] M) (S' ⊗[R] M) _ _ _
      (Module.compHom (S' ⊗[R] M) φ.toRingHom) :=
  @LinearMap.mk S S _ _ (RingHom.id S) (S ⊗[R] M) (S' ⊗[R] M) _ _ _
    (Module.compHom (S' ⊗[R] M) φ.toRingHom) ⟨φ.toLinearMap.rTensor M, map_add _⟩ fun s x ↦ by
      change φ.toLinearMap.rTensor M (s • x) = φ s • φ.toLinearMap.rTensor M x
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp [smul_tmul', smul_eq_mul, map_mul]
      | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private def mapScalarExt (φ : S →ₐ[R] S') :
    DividedPowerAlgebra S (S ⊗[R] M) →+* DividedPowerAlgebra S' (S' ⊗[R] M) :=
  let alg : Algebra S S' := φ.toRingHom.toAlgebra
  (@map S (S ⊗[R] M) _ _ _ S' _ (S' ⊗[R] M) _ (Module.compHom _ φ.toRingHom) _
    (mapScalarExtLin φ) alg ⟨fun s s' x ↦ mul_smul (φ s) s' x⟩).toRingHom

private theorem baseChangeEquiv_rTensor (φ : S →ₐ[R] S') (x : S ⊗[R] DividedPowerAlgebra R M) :
    baseChangeEquiv R M S' (φ.toLinearMap.rTensor _ x) =
      mapScalarExt (M := M) φ (baseChangeEquiv R M S x) := by
  let alg : Algebra S S' := φ.toRingHom.toAlgebra
  have halg (s : S) : mapScalarExt (M := M) φ (algebraMap S _ s) = algebraMap S' _ (φ s) :=
    (@map S (S ⊗[R] M) _ _ _ S' _ (S' ⊗[R] M) _ (Module.compHom _ φ.toRingHom) _
      (mapScalarExtLin φ) alg ⟨fun s₁ s₂ y ↦ mul_smul (φ s₁) s₂ y⟩).commutes s
  have hdp (n : ℕ) (y : S ⊗[R] M) :
      mapScalarExt (M := M) φ (dp S n y) = dp S' n (φ.toLinearMap.rTensor M y) :=
    @map_apply_dp S (S ⊗[R] M) _ _ _ S' _ (S' ⊗[R] M) _ (Module.compHom _ φ.toRingHom) _
      (mapScalarExtLin φ) alg ⟨fun s₁ s₂ w ↦ mul_smul (φ s₁) s₂ w⟩ n y
  induction x using TensorProduct.inductionOn with
  | tmul s z =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, baseChangeEquiv_tmul,
      baseChangeEquiv_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, halg]; congr 1
    induction z using DividedPowerAlgebra.induction_on with
    | C r =>
      rw [AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R S' (DividedPowerAlgebra S' (S' ⊗[R] M)),
        IsScalarTower.algebraMap_apply R S (DividedPowerAlgebra S (S ⊗[R] M)), halg, φ.commutes]
    | add _ _ hx hy => rw [map_add, hx, hy, map_add, map_add]
    | dp x n m hx =>
      change map S' (TensorProduct.mk R S' M 1) (x * dp R n m) =
        mapScalarExt (M := M) φ (map S (TensorProduct.mk R S M 1) (x * dp R n m))
      rw [map_mul, map_mul, map_mul, hx, map_apply_dp, map_apply_dp, hdp]; congr 2; simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
end ScalarExtHelper

private def plethysmFun (he : e ≠ 0) (S : Type*) [CommSemiring S] [Algebra R S]
    (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e) :
    S ⊗[R] homogeneousSubmodule (R := R) (M := M) (d * e) :=
  let _ : CommRing S := commRingOfAlgebra R S
  (baseChangeHomogeneousEquiv R M S (d * e)).symm
    ⟨(dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1,
      dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M S e u).2⟩

private theorem plethysmFun_rTensor (he : e ≠ 0) {S S' : Type*} [CommSemiring S] [Algebra R S]
    [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e) :
    φ.toLinearMap.rTensor _ (plethysmFun R M d he S u) =
      plethysmFun R M d he S' (φ.toLinearMap.rTensor _ u) := by
  let _ : CommRing S := commRingOfAlgebra R S; let _ : CommRing S' := commRingOfAlgebra R S'
  let alg : Algebra S S' := φ.toRingHom.toAlgebra
  apply (baseChangeHomogeneousEquiv R M S' (d * e)).injective; apply Subtype.ext
  have hc (k : ℕ) (w : S ⊗[R] homogeneousSubmodule (R := R) (M := M) k) :
      (baseChangeHomogeneousEquiv R M S' k (φ.toLinearMap.rTensor _ w)).1 =
        mapScalarExt (M := M) φ (baseChangeHomogeneousEquiv R M S k w).1 := by
    rw [coe_baseChangeHomogeneousEquiv_apply, coe_baseChangeHomogeneousEquiv_apply,
      ← baseChangeEquiv_rTensor]; congr 1; induction w using TensorProduct.inductionOn <;> simp_all
  have h1 : (baseChangeHomogeneousEquiv R M S' (d * e)
      (plethysmFun R M d he S' (φ.toLinearMap.rTensor _ u))).1 =
      (dividedPowers S' (S' ⊗[R] M)).dpow d
        (baseChangeHomogeneousEquiv R M S' e (φ.toLinearMap.rTensor _ u)).1 := by
    rw [plethysmFun, LinearEquiv.apply_symm_apply]
  have h2 : (baseChangeHomogeneousEquiv R M S (d * e) (plethysmFun R M d he S u)).1 =
      (dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1 := by
    rw [plethysmFun, LinearEquiv.apply_symm_apply]
  rw [hc (d * e), h2, h1, hc e]
  exact ((@isDPMorphism_map S (S ⊗[R] M) _ _ _ S' (S' ⊗[R] M) _ alg _
    (Module.compHom _ φ.toRingHom) _ ⟨fun s₁ s₂ x ↦ mul_smul (φ s₁) s₂ x⟩
    (mapScalarExtLin φ)).dpow_comp _
    (homogeneousSubmodule_le_augmentationIdeal he (baseChangeHomogeneousEquiv R M S e u).2)).symm

private theorem plethysmFun_smul (he : e ≠ 0) {S : Type*} [CommSemiring S] [Algebra R S]
    (s : S) (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e) :
    plethysmFun R M d he S (s • u) = s ^ d • plethysmFun R M d he S u := by
  let _ : CommRing S := commRingOfAlgebra R S
  apply (baseChangeHomogeneousEquiv R M S (d * e)).injective; apply Subtype.ext
  have h1 : (baseChangeHomogeneousEquiv R M S (d * e) (plethysmFun R M d he S (s • u))).1 =
      (dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e (s • u)).1 := by
    rw [plethysmFun, LinearEquiv.apply_symm_apply]
  have h2 : (baseChangeHomogeneousEquiv R M S (d * e) (s ^ d • plethysmFun R M d he S u)).1 =
      s ^ d • (dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1 := by
    rw [map_smul, plethysmFun, LinearEquiv.apply_symm_apply, Submodule.coe_smul]
  rw [h1, h2, map_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_pow]
  exact (dividedPowers S (S ⊗[R] M)).dpow_mul
    (homogeneousSubmodule_le_augmentationIdeal he (baseChangeHomogeneousEquiv R M S e u).2)

private def plethysmLaw (he : e ≠ 0) :
    PolynomialLaw.homogeneousSubmodule R (homogeneousSubmodule (R := R) (M := M) e)
      (homogeneousSubmodule (R := R) (M := M) (d * e)) d :=
  ⟨{ toFun' S _ _ := plethysmFun R M d he S
     isCompat' φ := funext fun u ↦ plethysmFun_rTensor R M d he φ u },
   PolynomialLaw.mem_homogeneousSubmodule.mpr <|
     PolynomialLaw.isHomogeneousOfDegree_iff.mpr fun _ _ _ s u ↦ plethysmFun_smul R M d he s u⟩

private theorem plethysmLaw_toFun (he : e ≠ 0) (S : Type*) [CommRing S] [Algebra R S]
    (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e) :
    (plethysmLaw R M d he).1.toFun S u =
      (baseChangeHomogeneousEquiv R M S (d * e)).symm
        ⟨(dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1,
          dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M S e u).2⟩ := by
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift u
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun]
  change ψ.toLinearMap.rTensor _ (plethysmFun R M d he (MvPolynomial (Fin n) R) p) = _
  rw [plethysmFun_rTensor]; dsimp only [plethysmFun]
  have hcr : commRingOfAlgebra R S = (inferInstance : CommRing S) := commRingOfAlgebra_eq R S
  congr!

/-- **Universal plethysm**: over any commutative ring `R` and `e ≠ 0`, the unique `R`-linear
homomorphism `Π_{d, e} : Γ_R^d(Γ_R^e(M)) →ₗ[R] Γ_R^{d * e}(M)` whose associated degree-`d`
homogeneous polynomial law agrees after every scalar extension `S` with
`(dividedPowers S (S ⊗[R] M)).dpow d` transported across `baseChangeHomogeneousEquiv`. -/
def plethysm (he : e ≠ 0) :
    homogeneousSubmodule (R := R) (M := homogeneousSubmodule (R := R) (M := M) e) d →ₗ[R]
      homogeneousSubmodule (R := R) (M := M) (d * e) :=
  (homogeneousLawEquiv R (homogeneousSubmodule (R := R) (M := M) e)
    (homogeneousSubmodule (R := R) (M := M) (d * e)) d).symm (plethysmLaw R M d he)

theorem plethysm_def (he : e ≠ 0) :
    plethysm R M d he = (homogeneousLawEquiv R (homogeneousSubmodule (R := R) (M := M) e)
      (homogeneousSubmodule (R := R) (M := M) (d * e)) d).symm
      ⟨{ toFun' S _ _ u :=
           let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
           let _ : CommRing S :=
             { (inferInstance : CommSemiring S), (inferInstance : AddCommGroup S) with
               intCast := fun z ↦ algebraMap R S z, intCast_ofNat := by simp
               intCast_negSucc := fun n ↦ by rw [Int.cast_negSucc, map_neg, map_natCast] }
           (baseChangeHomogeneousEquiv R M S (d * e)).symm
             ⟨(dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1,
               dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M S e u).2⟩
         isCompat' φ := by exact funext fun u ↦ plethysmFun_rTensor R M d he φ u },
       by exact (plethysmLaw R M d he).2⟩ := by rfl

private theorem plethysm_eq_symm_plethysmLaw (he : e ≠ 0) :
    plethysm R M d he = (homogeneousLawEquiv R (homogeneousSubmodule (R := R) (M := M) e)
      (homogeneousSubmodule (R := R) (M := M) (d * e)) d).symm (plethysmLaw R M d he) := rfl
variable {R M d}

/-- Scalar-extension characterization of `DividedPowerAlgebra.plethysm` along any `[CommRing S]`. -/
theorem baseChangeHomogeneousEquiv_toPolynomialLaw_plethysm_comp_gamma_toFun
    (he : e ≠ 0) (S : Type*) [CommRing S] [Algebra R S]
    (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e) :
    baseChangeHomogeneousEquiv R M S (d * e)
        (((plethysm R M d he).toPolynomialLaw.comp
          (gamma R (homogeneousSubmodule (R := R) (M := M) e) d)).toFun S u) =
      ⟨(dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1,
        dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M S e u).2⟩ := by
  have hlaw : (plethysm R M d he).toPolynomialLaw.comp
      (gamma R (homogeneousSubmodule (R := R) (M := M) e) d) = (plethysmLaw R M d he).1 := by
    rw [← coe_homogeneousLawMap_apply, ← homogeneousLawEquiv_apply, plethysm_eq_symm_plethysmLaw,
      LinearEquiv.apply_symm_apply]
  rw [hlaw, plethysmLaw_toFun R M d he S u, LinearEquiv.apply_symm_apply]

/-- Uniqueness of `DividedPowerAlgebra.plethysm`: any `R`-linear map agreeing with canonical divided
powers after every scalar extension `S` equals `plethysm R M d he`. -/
theorem eq_plethysm_of_baseChange (he : e ≠ 0)
    (P : homogeneousSubmodule (R := R) (M := homogeneousSubmodule (R := R) (M := M) e) d →ₗ[R]
      homogeneousSubmodule (R := R) (M := M) (d * e))
    (hP : ∀ (S : Type u) [CommRing S] [Algebra R S]
      (u : S ⊗[R] homogeneousSubmodule (R := R) (M := M) e),
      baseChangeHomogeneousEquiv R M S (d * e)
          ((P.toPolynomialLaw.comp
            (gamma R (homogeneousSubmodule (R := R) (M := M) e) d)).toFun S u) =
        ⟨(dividedPowers S (S ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M S e u).1,
          dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M S e u).2⟩) :
    P = plethysm R M d he := by
  apply homogeneousLawMap_injective d; apply Subtype.ext; ext S _ _ u
  let _ : CommRing S := commRingOfAlgebra R S
  rw [coe_homogeneousLawMap_apply, coe_homogeneousLawMap_apply,
    PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  apply (baseChangeHomogeneousEquiv R M S (d * e)).injective
  rw [hP S u, baseChangeHomogeneousEquiv_toPolynomialLaw_plethysm_comp_gamma_toFun he S u]

@[simp, grind =] theorem plethysm_dp (he : e ≠ 0) (z : homogeneousSubmodule (R := R) (M := M) e) :
    plethysm R M d he ⟨dp R d z, dp_mem_homogeneousSubmodule d z⟩ =
      ⟨(dividedPowers R M).dpow d z.1, dpow_mem_homogeneousSubmodule he d z.2⟩ := by
  rw [plethysm_eq_symm_plethysmLaw, homogeneousLawEquiv_symm_apply_dp, PolynomialLaw.ground_apply,
    PolynomialLaw.toFun'_eq_toFun, plethysmLaw_toFun R M d he R (1 ⊗ₜ[R] z)]
  suffices h : (baseChangeHomogeneousEquiv R M R (d * e)).symm
      ⟨(dividedPowers R (R ⊗[R] M)).dpow d (baseChangeHomogeneousEquiv R M R e (1 ⊗ₜ[R] z)).1,
        dpow_mem_homogeneousSubmodule he d (baseChangeHomogeneousEquiv R M R e (1 ⊗ₜ[R] z)).2⟩ =
      1 ⊗ₜ[R] ⟨(dividedPowers R M).dpow d z.1, dpow_mem_homogeneousSubmodule he d z.2⟩ by
    rw [h, TensorProduct.lid_tmul, one_smul]
  rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext
  have hbc (k : ℕ) (v : homogeneousSubmodule (R := R) (M := M) k) :
      (baseChangeHomogeneousEquiv R M R k (1 ⊗ₜ[R] v)).1 =
        map R (TensorProduct.mk R R M (1 : R)) v.1 := by
    rw [coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
      baseChangeEquiv_tmul, one_smul]
  have hdp := (isDPMorphism_map (S := R) (TensorProduct.mk R R M (1 : R))).dpow_comp
    (n := d) z.1 (homogeneousSubmodule_le_augmentationIdeal he z.2)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hdp
  exact (congrArg ((dividedPowers R (R ⊗[R] M)).dpow d) (hbc e z)).trans
    (hdp.trans (hbc (d * e) ⟨(dividedPowers R M).dpow d z.1,
      dpow_mem_homogeneousSubmodule he d z.2⟩).symm)

/-- Composite of `coplethysm` and `plethysm` on `dp R (d * e) m` (`e ≠ 0`). -/
@[grind =] theorem plethysm_coplethysm_dp (he : e ≠ 0) (m : M) :
    plethysm R M d he
        (coplethysm R M d e ⟨dp R (d * e) m, dp_mem_homogeneousSubmodule (d * e) m⟩) =
      Nat.uniformBell d e • ⟨dp R (d * e) m, dp_mem_homogeneousSubmodule (d * e) m⟩ := by
  rw [coplethysm_dp, plethysm_dp]; ext; simp [dpow_dp he]

/-- Naturality of `DividedPowerAlgebra.plethysm` with respect to `f : M →ₗ[R] N`. -/
theorem mapHomogeneousSubmodule_comp_plethysm {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (he : e ≠ 0) :
    mapHomogeneousSubmodule f (d * e) ∘ₗ plethysm R M d he =
      plethysm R N d he ∘ₗ mapHomogeneousSubmodule (mapHomogeneousSubmodule f e) d := by
  symm
  rw [plethysm_eq_symm_plethysmLaw, plethysm_eq_symm_plethysmLaw,
    homogeneousLawEquiv_symm_comp_mapHomogeneousSubmodule_eq_iff]
  ext S _ _ u; let _ : CommRing S := commRingOfAlgebra R S
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, PolynomialLaw.comp_toFun',
    Function.comp_apply, LinearMap.toPolynomialLaw_toFun', LinearMap.toPolynomialLaw_toFun',
    PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun, plethysmLaw_toFun,
    plethysmLaw_toFun]
  apply (baseChangeHomogeneousEquiv R N S (d * e)).injective; rw [LinearEquiv.apply_symm_apply]
  have hnat (k : ℕ) (w : S ⊗[R] homogeneousSubmodule (R := R) (M := M) k) :
      (baseChangeHomogeneousEquiv R N S k ((mapHomogeneousSubmodule f k).baseChange S w)).1 =
        map S (f.baseChange S) (baseChangeHomogeneousEquiv R M S k w).1 := by
    induction w using TensorProduct.inductionOn with
    | tmul s x =>
      rw [LinearMap.baseChange_tmul, coe_baseChangeHomogeneousEquiv_apply,
        coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, Submodule.subtype_apply, coe_mapHomogeneousSubmodule_apply,
        baseChangeEquiv_tmul, baseChangeEquiv_tmul, AlgHom.map_smul_of_tower]
      exact congrArg (s • ·) (AlgHom.congr_fun (algHom_ext fun _ _ ↦ by simp :
        (map S (TensorProduct.mk R S N (1 : S))).comp (map R f) =
          ((map S (f.baseChange S)).restrictScalars R).comp
            (map S (TensorProduct.mk R S M (1 : S)))) x.1)
    | add _ _ hx hy =>
      rw [map_add, map_add, Submodule.coe_add, hx, hy, ← map_add, ← Submodule.coe_add, ← map_add]
  apply Subtype.ext
  have hdp := (isDPMorphism_map (S := S) (f.baseChange S)).dpow_comp
    (n := d) (baseChangeHomogeneousEquiv R M S e u).1
    (homogeneousSubmodule_le_augmentationIdeal he (baseChangeHomogeneousEquiv R M S e u).2)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hdp
  change (dividedPowers S (S ⊗[R] N)).dpow d
      (baseChangeHomogeneousEquiv R N S e ((mapHomogeneousSubmodule f e).baseChange S u)).1 =
    (baseChangeHomogeneousEquiv R N S (d * e)
      ((mapHomogeneousSubmodule f (d * e)).baseChange S _)).1
  rw [hnat (d * e), LinearEquiv.apply_symm_apply, hnat e]; exact hdp
end Plethysm

section CommMul
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
private theorem bilinMap_baseChange_flip {M P S : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module R P] [CommSemiring S] [Algebra R S]
    (B : LinearMap.BilinMap R M P) (x y : S ⊗[R] M) :
    LinearMap.BilinMap.baseChange S B.flip x y = LinearMap.BilinMap.baseChange S B y x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul _ _ =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | tmul _ _ => simp [mul_comm]

/-- When `A` is a commutative `R`-algebra, `homogeneousMul R A d` is commutative. -/
theorem homogeneousMul_comm (d : ℕ) (x y : homogeneousSubmodule (R := R) (M := A) d) :
    homogeneousMul R A d x y = homogeneousMul R A d y x :=
  LinearMap.congr_fun₂ (bilinMap_ext_gamma d fun p q m n ↦ by
    rw [bilinMap_baseChange_flip, homogeneousMul_baseChange_gamma,
      homogeneousMul_baseChange_gamma, mul_comm] :
    homogeneousMul R A d = (homogeneousMul R A d).flip) x y
end CommMul

namespace RobyAlgebra

section Ring
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {d : ℕ}
/-- Additive abelian group structure on `RobyAlgebra R A d` over a commutative ring `R`. -/
instance instAddCommGroup : AddCommGroup (RobyAlgebra R A d) :=
  Module.addCommMonoidToAddCommGroup R

/-- Associative ring structure on `RobyAlgebra R A d` over a commutative ring `R`. -/
instance instRing : Ring (RobyAlgebra R A d) :=
  let s : Semiring (RobyAlgebra R A d) := inferInstance
  let g : AddCommGroup (RobyAlgebra R A d) := inferInstance
  { s, g with
    intCast z := algebraMap R (RobyAlgebra R A d) z, intCast_ofNat n := by simp
    intCast_negSucc n := by rw [Int.cast_negSucc, map_neg, map_natCast] }
end Ring

section CommSemiring
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {d : ℕ}
/-- Commutative semiring structure on `RobyAlgebra R A d` when `A` is commutative. -/
instance instCommSemiring : CommSemiring (RobyAlgebra R A d) :=
  let s : Semiring (RobyAlgebra R A d) := inferInstance
  { s with
    mul_comm x y := (linearEquiv R A d).injective <| by
      rw [linearEquiv_mul, linearEquiv_mul, ← homogeneousMul_apply, ← homogeneousMul_apply,
        homogeneousMul_comm] }
end CommSemiring

section CommRing
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}
/-- Commutative ring structure on `RobyAlgebra R A d` when `R` and `A` are commutative rings. -/
instance instCommRing : CommRing (RobyAlgebra R A d) :=
  let r : Ring (RobyAlgebra R A d) := inferInstance
  let c : CommSemiring (RobyAlgebra R A d) := inferInstance
  { r, c with }
end CommRing

section Functoriality
variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
/-- Functorial `R`-algebra homomorphism `RobyAlgebra R A d →ₐ[R] RobyAlgebra R B d` induced by
`f : A →ₐ[R] B`, classifying `(gamma R B d).comp f.toPolynomialLaw`. -/
def map (d : ℕ) (f : A →ₐ[R] B) : RobyAlgebra R A d →ₐ[R] RobyAlgebra R B d :=
  (algHomEquiv R A d (RobyAlgebra R B d)).symm
    ⟨(gamma R B d).comp f.toLinearMap.toPolynomialLaw,
      by simpa using
        isHomogeneousOfDegree_gamma.comp f.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw,
      isMultiplicative_gamma.comp f.isMultiplicative_toPolynomialLaw⟩

theorem map_def (d : ℕ) (f : A →ₐ[R] B) :
    map d f = (algHomEquiv R A d (RobyAlgebra R B d)).symm
      ⟨(gamma R B d).comp f.toLinearMap.toPolynomialLaw,
        by simpa using
          isHomogeneousOfDegree_gamma.comp f.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw,
        isMultiplicative_gamma.comp f.isMultiplicative_toPolynomialLaw⟩ := by rfl

@[simp, grind =] theorem linearEquiv_map_apply (d : ℕ) (f : A →ₐ[R] B) (x : RobyAlgebra R A d) :
    linearEquiv R B d (map d f x) =
      mapHomogeneousSubmodule f.toLinearMap d (linearEquiv R A d x) := by
  let h1 := (map d f).toLinearMap ∘ₗ (linearEquiv R A d).symm.toLinearMap
  let h2 := (linearEquiv R B d).symm.toLinearMap ∘ₗ mapHomogeneousSubmodule f.toLinearMap d
  suffices hh : h1 = h2 by
    have hx := LinearMap.congr_fun hh (linearEquiv R A d x)
    simp only [h1, h2, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at hx; rw [hx, LinearEquiv.apply_symm_apply]
  apply homogeneousLawMap_injective d; apply Subtype.ext
  rw [coe_homogeneousLawMap_apply, coe_homogeneousLawMap_apply]; ext T _ _ u; simp only [h1, h2]
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun,
    PolynomialLaw.toFun_comp_apply, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_comp, LinearMap.comp_apply, ← gamma_toFun,
    ← LinearMap.toPolynomialLaw_toFun, ← PolynomialLaw.toFun_comp_apply,
    ← coe_algHomEquiv_apply, map_def, Equiv.apply_symm_apply]; dsimp only
  rw [PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun, gamma_toFun,
    LinearMap.baseChange_comp, LinearMap.comp_apply,
    ← LinearMap.toPolynomialLaw_toFun f.toLinearMap, ← PolynomialLaw.toFun_comp_apply,
    DividedPowerAlgebra.gamma_comp_toPolynomialLaw, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun]

@[simp, grind =] theorem map_ground_gamma (d : ℕ) (f : A →ₐ[R] B) (a : A) :
    map d f ((gamma R A d).ground a) = (gamma R B d).ground (f a) := by
  rw [map_def, algHomEquiv_symm_apply_ground_gamma]; simp [PolynomialLaw.ground_apply]

@[simp, grind =] theorem map_id (d : ℕ) : map d (AlgHom.id R A) = AlgHom.id R (RobyAlgebra R A d) :=
  AlgHom.ext fun x ↦ (linearEquiv R A d).injective <| by
    rw [linearEquiv_map_apply, AlgHom.toLinearMap_id, mapHomogeneousSubmodule_id,
      LinearMap.id_apply, AlgHom.id_apply]

/-- `RobyAlgebra.map` respects composition of `R`-algebra homomorphisms. -/
theorem map_comp (d : ℕ) (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    map d (g.comp f) = (map d g).comp (map d f) :=
  AlgHom.ext fun x ↦ (linearEquiv R C d).injective <| by
    rw [linearEquiv_map_apply, AlgHom.comp_apply, linearEquiv_map_apply, linearEquiv_map_apply,
      AlgHom.comp_toLinearMap, ← mapHomogeneousSubmodule_comp, LinearMap.comp_apply]

/-- Functorial `R`-algebra equivalence `RobyAlgebra R A d ≃ₐ[R] RobyAlgebra R B d` induced by
`e : A ≃ₐ[R] B`. -/
def mapEquiv (d : ℕ) (e : A ≃ₐ[R] B) : RobyAlgebra R A d ≃ₐ[R] RobyAlgebra R B d :=
  AlgEquiv.ofAlgHom (map d e.toAlgHom) (map d e.symm.toAlgHom)
    (by rw [← map_comp, AlgEquiv.comp_symm, map_id])
    (by rw [← map_comp, AlgEquiv.symm_comp, map_id])

theorem mapEquiv_def (d : ℕ) (e : A ≃ₐ[R] B) : (mapEquiv d e).toAlgHom = map d e.toAlgHom :=
  AlgEquiv.toAlgHom_ofAlgHom ..

@[simp, grind =] theorem mapEquiv_apply (d : ℕ) (e : A ≃ₐ[R] B) (x : RobyAlgebra R A d) :
    mapEquiv d e x = map d e.toAlgHom x := AlgHom.congr_fun (mapEquiv_def d e) x

@[simp, grind =] theorem mapEquiv_symm (d : ℕ) (e : A ≃ₐ[R] B) :
    (mapEquiv d e).symm = mapEquiv d e.symm := by rw [mapEquiv, AlgEquiv.ofAlgHom_symm]; rfl

@[simp, grind =] theorem mapEquiv_refl (d : ℕ) :
    mapEquiv d (AlgEquiv.refl : A ≃ₐ[R] A) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by
    rw [mapEquiv_apply, AlgEquiv.refl_toAlgHom, map_id, AlgHom.id_apply, AlgEquiv.coe_refl, id_eq]

/-- `RobyAlgebra.mapEquiv` commutes with `AlgEquiv.trans`. -/
theorem mapEquiv_trans (d : ℕ) (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    (mapEquiv d e₁).trans (mapEquiv d e₂) = mapEquiv d (e₁.trans e₂) :=
  AlgEquiv.ext fun x ↦ by
    rw [AlgEquiv.trans_apply, mapEquiv_apply, mapEquiv_apply, mapEquiv_apply, ← AlgHom.comp_apply,
      ← map_comp]; rfl
end Functoriality

section BaseChange
variable (R A S : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S] (d : ℕ)
private def baseChangeLinearEquiv : S ⊗[R] RobyAlgebra R A d ≃ₗ[S] RobyAlgebra S (S ⊗[R] A) d :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) (linearEquiv R A d)).trans
    ((baseChangeHomogeneousEquiv R A S d).trans (linearEquiv S (S ⊗[R] A) d).symm)

private theorem linearEquiv_baseChangeLinearEquiv (z : S ⊗[R] RobyAlgebra R A d) :
    linearEquiv S (S ⊗[R] A) d (baseChangeLinearEquiv R A S d z) =
      baseChangeHomogeneousEquiv R A S d ((linearEquiv R A d).toLinearMap.baseChange S z) := by
  rw [baseChangeLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]; rfl

private theorem coe_homogeneousMul_prod_dp {T : Type*} [CommSemiring T] {B : Type*}
    [Semiring B] [Algebra T B] {p q : ℕ} (m : Fin p → B) (n : Fin q → B)
    (a : Fin p →₀ ℕ) (b : Fin q →₀ ℕ) (ha : ∑ i, a i = d) (hb : ∑ j, b j = d) :
    (homogeneousMul T B d
        ⟨∏ i, dp T (a i) (m i), prod_dp_mem_homogeneousSubmodule_of_sum_eq m a ha⟩
        ⟨∏ j, dp T (b j) (n j), prod_dp_mem_homogeneousSubmodule_of_sum_eq n b hb⟩ :
        DividedPowerAlgebra T B) =
      ∑ l ∈ Finset.univ.finsuppAntidiag d,
        (∏ ij : Fin p × Fin q,
            (X (Sum.inl ij.1) * X (Sum.inr ij.2) : MvPolynomial (Fin p ⊕ Fin q) T) ^ l ij).coeff
          (Finsupp.sumElim a b) • (∏ ij : Fin p × Fin q, dp T (l ij) (m ij.1 * n ij.2)) := by
  classical
  let eT := (TensorProduct.lid T (homogeneousSubmodule (R := T) (M := B) d)).toLinearMap
  have h1 : eT ((lcoeff T (Finsupp.sumElim a b)).rTensor _
        ((DividedPowerAlgebra.gamma T B d).toFun (MvPolynomial (Fin p ⊕ Fin q) T)
          ((∑ i, X (Sum.inl i) ⊗ₜ[T] m i) * ∑ j, X (Sum.inr j) ⊗ₜ[T] n j))) =
      homogeneousMul T B d
        ⟨∏ i, dp T (a i) (m i), prod_dp_mem_homogeneousSubmodule_of_sum_eq m a ha⟩
        ⟨∏ j, dp T (b j) (n j), prod_dp_mem_homogeneousSubmodule_of_sum_eq n b hb⟩ := by
    rw [← homogeneousMul_baseChange_gamma]
    have hca (a' : Fin p →₀ ℕ) : (∀ i, a' i = (Finsupp.sumElim a b) (Sum.inl i)) ↔ a' = a := by
      simp [Finsupp.ext_iff]
    have hcb (b' : Fin q →₀ ℕ) : (∀ j, b' j = (Finsupp.sumElim a b) (Sum.inr j)) ↔ b' = b := by
      simp [Finsupp.ext_iff]
    simp only [eT, gamma_toFun_sum_tmul, map_sum, LinearMap.sum_apply,
      LinearMap.BilinMap.baseChange_tmul, LinearMap.rTensor_tmul, lcoeff_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, coeff_prod_X_pow_mul_prod_X_pow, hca, hcb,
      ite_and, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_finsuppAntidiag, ha,
      hb, Finset.subset_univ, and_self, ite_true]
    rw [decompose_prod_dp m a ha, decompose_prod_dp n b hb]
  have hprod : ((∑ i : Fin p, (X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin q) T) ⊗ₜ[T] m i) *
      ∑ j : Fin q, X (Sum.inr j) ⊗ₜ[T] n j) =
      ∑ ij : Fin p × Fin q, (X (Sum.inl ij.1) * X (Sum.inr ij.2)) ⊗ₜ[T] (m ij.1 * n ij.2) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']; simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← h1, hprod, gamma_toFun_sum_tmul]
  simp only [eT, map_sum, LinearMap.rTensor_tmul, lcoeff_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [decompose_prod_dp (fun ij : Fin p × Fin q ↦ m ij.1 * n ij.2) l
      (Finset.mem_finsuppAntidiag.mp hl).1]

private theorem baseChangeHomogeneousEquiv_one_tmul_homogeneousMul
    (u v : homogeneousSubmodule (R := R) (M := A) d) :
    baseChangeHomogeneousEquiv R A S d (1 ⊗ₜ[R] homogeneousMul R A d u v) =
      homogeneousMul S (S ⊗[R] A) d (baseChangeHomogeneousEquiv R A S d (1 ⊗ₜ[R] u))
        (baseChangeHomogeneousEquiv R A S d (1 ⊗ₜ[R] v)) := by
  let _ : SMul R (homogeneousSubmodule (R := S) (M := S ⊗[R] A) d) :=
    ⟨fun r w ↦ algebraMap R S r • w⟩
  have hsmul (r : R) (w : homogeneousSubmodule (R := S) (M := S ⊗[R] A) d) :
      r • w = algebraMap R S r • w := rfl
  let _ : Module R (homogeneousSubmodule (R := S) (M := S ⊗[R] A) d) :=
    Module.compHom _ (algebraMap R S)
  let φ : homogeneousSubmodule (R := R) (M := A) d →ₗ[R]
      homogeneousSubmodule (R := S) (M := S ⊗[R] A) d :=
    { toFun := fun w ↦ baseChangeHomogeneousEquiv R A S d (1 ⊗ₜ[R] w)
      map_add' := fun _ _ ↦ by rw [tmul_add, map_add]
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply, hsmul, ← map_smul, smul_tmul', smul_eq_mul, mul_one,
          ← smul_tmul, Algebra.smul_def, mul_one] }
  let B₂ : LinearMap.BilinMap R (homogeneousSubmodule (R := R) (M := A) d)
      (homogeneousSubmodule (R := S) (M := S ⊗[R] A) d) :=
    LinearMap.mk₂ R (fun x y ↦ homogeneousMul S (S ⊗[R] A) d (φ x) (φ y))
      (fun _ _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by rw [map_smul, hsmul, hsmul, map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by rw [map_add, map_add]) (fun _ _ _ ↦ by rw [map_smul, hsmul, hsmul, map_smul])
  suffices hB : (homogeneousMul R A d).compr₂ φ = B₂ from LinearMap.congr_fun₂ hB u v
  refine homogeneousSubmodule_ext_prod_dp fun p m a ha ↦
    homogeneousSubmodule_ext_prod_dp fun q n b hb ↦ Subtype.ext ?_
  let a₀ : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let b₀ : Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm b
  have ha₀ : ∑ i, a₀ i = d := by simpa [a₀] using ha
  have hb₀ : ∑ j, b₀ j = d := by simpa [b₀] using hb
  have hφ {r : ℕ} (v' : Fin r → A) (k : Fin r →₀ ℕ) (hk : ∑ i, k i = d) :
      φ ⟨∏ i, dp R (k i) (v' i), prod_dp_mem_homogeneousSubmodule_of_sum_eq v' k hk⟩ =
        ⟨∏ i, dp S (k i) (1 ⊗ₜ[R] v' i),
          prod_dp_mem_homogeneousSubmodule_of_sum_eq (fun i ↦ (1 : S) ⊗ₜ[R] v' i) k hk⟩ :=
    Subtype.ext <| by
      change (baseChangeHomogeneousEquiv R A S d _ : DividedPowerAlgebra S (S ⊗[R] A)) = _
      rw [coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
        baseChangeEquiv_tmul, one_smul, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [map_apply_dp, TensorProduct.mk_apply]
  change (φ (homogeneousMul R A d
      ⟨_, prod_dp_mem_homogeneousSubmodule_of_sum_eq m a₀ ha₀⟩
      ⟨_, prod_dp_mem_homogeneousSubmodule_of_sum_eq n b₀ hb₀⟩) : DividedPowerAlgebra S (S ⊗[R] A))
    = (homogeneousMul S (S ⊗[R] A) d (φ ⟨_, prod_dp_mem_homogeneousSubmodule_of_sum_eq m a₀ ha₀⟩)
        (φ ⟨_, prod_dp_mem_homogeneousSubmodule_of_sum_eq n b₀ hb₀⟩) :
      DividedPowerAlgebra S (S ⊗[R] A))
  rw [hφ m a₀ ha₀, hφ n b₀ hb₀]
  change (baseChangeHomogeneousEquiv R A S d _ : DividedPowerAlgebra S (S ⊗[R] A)) = _
  rw [coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
    baseChangeEquiv_tmul, one_smul, coe_homogeneousMul_prod_dp d m n a₀ b₀ ha₀ hb₀,
    coe_homogeneousMul_prod_dp d (fun i ↦ (1 : S) ⊗ₜ[R] m i) (fun j ↦ (1 : S) ⊗ₜ[R] n j) a₀ b₀
      ha₀ hb₀, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcoeff : algebraMap R S
      ((∏ ij : Fin p × Fin q,
          (X (Sum.inl ij.1) * X (Sum.inr ij.2) : MvPolynomial (Fin p ⊕ Fin q) R) ^ l ij).coeff
        (Finsupp.sumElim a₀ b₀)) =
      (∏ ij : Fin p × Fin q,
          (X (Sum.inl ij.1) * X (Sum.inr ij.2) : MvPolynomial (Fin p ⊕ Fin q) S) ^ l ij).coeff
        (Finsupp.sumElim a₀ b₀) := by rw [← coeff_map, map_prod]; congr 2; ext ij; simp
  rw [AlgHom.map_smul_of_tower, ← algebraMap_smul S, hcoeff, Algebra.smul_def, Algebra.smul_def,
    map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun ij _ ↦ by
    rw [map_apply_dp, TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul])

/-- **Base change of Roby algebras**: `baseChangeHomogeneousEquiv R A S d` upgrades to a canonical
`S`-algebra isomorphism `S ⊗[R] RobyAlgebra R A d ≃ₐ[S] RobyAlgebra S (S ⊗[R] A) d`. -/
def baseChangeEquiv : S ⊗[R] RobyAlgebra R A d ≃ₐ[S] RobyAlgebra S (S ⊗[R] A) d :=
  AlgEquiv.ofLinearEquiv (baseChangeLinearEquiv R A S d)
    ((linearEquiv S (S ⊗[R] A) d).injective <| by
      rw [linearEquiv_baseChangeLinearEquiv, Algebra.TensorProduct.one_def,
        LinearMap.baseChange_tmul, LinearEquiv.coe_coe, linearEquiv_one,
        baseChangeHomogeneousEquiv_one_tmul_dp, ← Algebra.TensorProduct.one_def, linearEquiv_one])
    (fun z₁ z₂ ↦ LinearMap.map_mul_of_map_mul_tmul (fun s₁ s₂ x₁ x₂ ↦
      (linearEquiv S (S ⊗[R] A) d).injective <| by
        change linearEquiv S (S ⊗[R] A) d
            (baseChangeLinearEquiv R A S d ((s₁ * s₂) ⊗ₜ[R] (x₁ * x₂))) =
          linearEquiv S (S ⊗[R] A) d (baseChangeLinearEquiv R A S d (s₁ ⊗ₜ[R] x₁) *
            baseChangeLinearEquiv R A S d (s₂ ⊗ₜ[R] x₂))
        rw [linearEquiv_mul, ← homogeneousMul_apply, linearEquiv_baseChangeLinearEquiv,
          linearEquiv_baseChangeLinearEquiv, linearEquiv_baseChangeLinearEquiv,
          LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, linearEquiv_mul, ← homogeneousMul_apply]
        have hs (s : S) (u : homogeneousSubmodule (R := R) (M := A) d) :
            s ⊗ₜ[R] u = s • (1 ⊗ₜ[R] u) := by rw [smul_tmul', smul_eq_mul, mul_one]
        rw [hs (s₁ * s₂), hs s₁, hs s₂, map_smul, map_smul, map_smul, map_smul,
          LinearMap.smul_apply, map_smul, smul_smul,
          baseChangeHomogeneousEquiv_one_tmul_homogeneousMul]) z₁ z₂)
variable {R A S d}
@[simp, grind =] theorem linearEquiv_baseChangeEquiv (z : S ⊗[R] RobyAlgebra R A d) :
    linearEquiv S (S ⊗[R] A) d (baseChangeEquiv R A S d z) =
      baseChangeHomogeneousEquiv R A S d ((linearEquiv R A d).toLinearMap.baseChange S z) := by
  rw [baseChangeEquiv, AlgEquiv.ofLinearEquiv_apply, linearEquiv_baseChangeLinearEquiv]

/-- Evaluation of `RobyAlgebra.baseChangeEquiv` on a pure tensor `s ⊗ₜ[R] x`. -/
@[grind =] theorem baseChangeEquiv_tmul (s : S) (x : RobyAlgebra R A d) :
    baseChangeEquiv R A S d (s ⊗ₜ[R] x) =
      (linearEquiv S (S ⊗[R] A) d).symm
        (baseChangeHomogeneousEquiv R A S d (s ⊗ₜ[R] linearEquiv R A d x)) :=
  (linearEquiv S (S ⊗[R] A) d).injective <| by
    rw [linearEquiv_baseChangeEquiv, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem baseChangeEquiv_one_tmul_ground_gamma (a : A) :
    baseChangeEquiv R A S d (1 ⊗ₜ[R] (gamma R A d).ground a) =
      (gamma S (S ⊗[R] A) d).ground (1 ⊗ₜ[R] a) := by
  rw [baseChangeEquiv_tmul, ground_gamma_apply, LinearEquiv.apply_symm_apply,
    baseChangeHomogeneousEquiv_one_tmul_dp, ground_gamma_apply]

@[simp, grind =] theorem baseChangeEquiv_symm_ground_gamma_tmul (s : S) (a : A) :
    (baseChangeEquiv R A S d).symm ((gamma S (S ⊗[R] A) d).ground (s ⊗ₜ[R] a)) =
      (s ^ d) ⊗ₜ[R] (gamma R A d).ground a :=
  (baseChangeEquiv R A S d).injective <| by
    rw [AlgEquiv.apply_symm_apply]; apply (linearEquiv S (S ⊗[R] A) d).injective
    rw [linearEquiv_baseChangeEquiv, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      ground_gamma_apply, LinearEquiv.apply_symm_apply, ground_gamma_apply,
      LinearEquiv.apply_symm_apply]
    exact (LinearEquiv.symm_apply_eq (baseChangeHomogeneousEquiv R A S d)).mp
      (baseChangeHomogeneousEquiv_symm_dp_tmul R A S d s a)
end BaseChange

end RobyAlgebra

end DividedPowerAlgebra
