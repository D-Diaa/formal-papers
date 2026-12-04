/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SolvableBaseChange
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PotentialDiagonalLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ChenevierDeterminantLift
public import PaperLib.NumberTheory.GaloisDeformation.TaylorWilesPatching
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Module

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Solvable Base-Change Descent and Taylor--Wiles--Kisin Component-Propagation Patching

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
cyclic solvable base-change descent and Taylor--Wiles--Kisin component-propagation patching
(Arthur--Clozel 1989 Ch. 3; Clozel--Harris--Taylor 2008 §4; Thorne 2012; BLGGT 2014 §§2.1--2.2):
1. Cyclic prime-degree quotients and exact character-twist ambiguity (`IsCyclicQuotientGen`,
   `existsUnique_cyclicCharTwist_of_eq_on_normal`, `existsUnique_cyclicCharTwist_of_conj_on_normal`,
   `charpolyRev_trace_det_charTwistGLHom`, `continuousCharPolyLaw_eq_twist_of_conj_on_normal`,
   `not_exists_extension_of_trace_conj_ne`).
2. Polarized cyclic descent compatibility and odd-order rigidity (`polarizedDualTwistGLHom`,
   `existsUnique_cyclicPolarizedObstruction`, `existsUnique_oddOrder_polarizedCyclicTwist`,
   `cyclicCharTwist_eq_one_of_polarized_odd_aut`).
3. Iterated solvable-tower descent (`SolvableCyclicTower`, `frobenius_pow_satake_compat`,
   `oddPolarized_charPolyLaw_descent`).
4. Patching support, component-propagation transfer, and synthesis (`PatchedAutomorphicSupport`,
   `UnibranchComponentChain`, `connectsToLift_and_potDiag_transfer`,
   `solvable_cm_tower_patching_satake_descent`).
5. Concrete rank-$2$ ($q = 2, 3$) and $2$-component ($K[X, Y]/(X Y)$) examples and sharpness.
-/

public section

open GaloisDeformation PaperLib.GaloisDeformation IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open ConjugateDual PolarizedPairing SimilitudeShimura
open PaperLib.GaloisRep PaperLib.GaloisRepresentation
open scoped BigOperators MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

universe u

section MatrixGLHelpers
variable {G R K : Type*} [Group G] [CommRing R] [Field K] {n : ℕ}
private lemma gl_val_ne_zero [NeZero n] (g : GL (Fin n) K) : g.val ≠ 0 := fun h0 ↦ by
  have h1 := congrFun (congrFun g.val_inv 0) 0; rw [h0, Matrix.zero_mul] at h1; simp at h1
private lemma scalar_gl_inj [NeZero n] {u v : Rˣ}
    (h : GeneralLinearGroup.scalar (Fin n) u = GeneralLinearGroup.scalar (Fin n) v) : u = v :=
  Units.ext <| by
    have h0 := congrFun (congrFun
      (congrArg (fun M : GL (Fin n) R ↦ (M : Matrix (Fin n) (Fin n) R)) h) 0) 0
    simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h0
private lemma scalar_mul_eq_self [NeZero n] {u : Rˣ} {A : GL (Fin n) R}
    (h : GeneralLinearGroup.scalar (Fin n) u * A = A) : u = 1 :=
  scalar_gl_inj (mul_right_cancel (h.trans (by rw [map_one, one_mul])))
private lemma scalar_gl_mul_pow (u : Rˣ) (A : GL (Fin n) R) (k : ℕ) :
    (GeneralLinearGroup.scalar (Fin n) u * A) ^ k =
      GeneralLinearGroup.scalar (Fin n) (u ^ k) * A ^ k := by
  rw [Commute.mul_pow (GeneralLinearGroup.scalar_commute u A) k, map_pow]
private lemma gl_val_inv_mul_val (g : GL (Fin n) R) : (g⁻¹).val * g.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
private lemma gl_val_mul_inv_val (g : GL (Fin n) R) : g.val * (g⁻¹).val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private lemma charTwist_apply (ψ : G →* Rˣ) (ρ : G →* GL (Fin n) R) (g : G) :
    charTwistGLHom ψ ρ g = GeneralLinearGroup.scalar (Fin n) (ψ g) * ρ g := rfl
private lemma conjGlRep_apply (P : GL (Fin n) R) (ρ : G →* GL (Fin n) R) (g : G) :
    conjGlRep P ρ g = P * ρ g * P⁻¹ := rfl
private lemma mk_eq_one_of_mem {H : Subgroup G} [H.Normal] {h : G} (hh : h ∈ H) :
    (QuotientGroup.mk h : G ⧸ H) = 1 := by rwa [QuotientGroup.eq_one_iff]
private lemma hom_pow_apply_eq_one {A B : Type*} [Group A] [CommGroup B] {f : A →* B} {q : ℕ}
    (hf : f ^ q = 1) (x : A) : f x ^ q = 1 := DFunLike.congr_fun hf x
private lemma odd_eq_one_of_sq_and_pow {M : Type*} [Group M] {q : ℕ} (hodd : Odd q) {x : M}
    (h2 : x ^ 2 = 1) (hq : x ^ q = 1) : x = 1 := by
  obtain ⟨k, rfl⟩ := hodd; have hs : x ^ (2 * k) * x = 1 := by rwa [← pow_succ]
  rwa [pow_mul, h2, one_pow, one_mul] at hs
private lemma gl_pol_twist_rhs (u v : Rˣ) (J A : GL (Fin n) R) :
    GeneralLinearGroup.scalar (Fin n) v * J *
        glInvTranspose (Fin n) R (GeneralLinearGroup.scalar (Fin n) u * A) * J⁻¹ =
      GeneralLinearGroup.scalar (Fin n) u⁻¹ *
        (GeneralLinearGroup.scalar (Fin n) v * J * glInvTranspose (Fin n) R A * J⁻¹) := by
  rw [map_mul (glInvTranspose (Fin n) R), glInvTranspose_scalar]
  have h1 := GeneralLinearGroup.scalar_commute u⁻¹ J
  have h2 := GeneralLinearGroup.scalar_commute u⁻¹ (GeneralLinearGroup.scalar (Fin n) v)
  calc _ = GeneralLinearGroup.scalar (Fin n) v * (J * GeneralLinearGroup.scalar (Fin n) u⁻¹) *
        glInvTranspose (Fin n) R A * J⁻¹ := by group
    _ = _ := by rw [← h1, ← mul_assoc _ _ J, ← h2]; group
private lemma matrixToLinRep_equiv_of_conjGlRep {ρ₁ ρ₂ : G →* GL (Fin n) K} (P : GL (Fin n) K)
    (hconj : ρ₂ = conjGlRep P ρ₁) : Nonempty ((matrixToLinRep ρ₂).Equiv (matrixToLinRep ρ₁)) := by
  let eP : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofLinearMap (Matrix.toLin' P⁻¹.val)
    (Matrix.toLin' P.val)
    (LinearMap.ext fun _ ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec])
    (LinearMap.ext fun _ ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec])
  refine ⟨Representation.Equiv.mk eP fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  change P⁻¹.val *ᵥ ((ρ₂ g).val *ᵥ v) = (ρ₁ g).val *ᵥ (P⁻¹.val *ᵥ v)
  rw [congrArg Units.val (DFunLike.congr_fun hconj g), conjGlRep_apply, Units.val_mul,
    Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc P⁻¹.val,
    ← Matrix.mul_assoc P⁻¹.val, gl_val_inv_mul_val P, Matrix.one_mul]
private lemma charpolyRev_eq_of_conjGlRep {ρ₁ ρ₂ : G →* GL (Fin n) R} (P : GL (Fin n) R)
    (hconj : ρ₂ = conjGlRep P ρ₁) (g : G) : (ρ₂ g).val.charpolyRev = (ρ₁ g).val.charpolyRev := by
  rw [congrArg Units.val (DFunLike.congr_fun hconj g), conjGlRep_apply, Units.val_mul,
    Units.val_mul, Matrix.charpolyRev_mul_comm, ← Matrix.mul_assoc, gl_val_inv_mul_val P,
    Matrix.one_mul]
private lemma charpolyRev_polarized_eq (u : Rˣ) (J A : GL (Fin n) R) :
    (GeneralLinearGroup.scalar (Fin n) u * J * glInvTranspose (Fin n) R A * J⁻¹).val.charpolyRev =
      (A⁻¹).val.charpolyRev.comp (C (u : R) * X) := by
  have hsc : (GeneralLinearGroup.scalar (Fin n) u * J * glInvTranspose (Fin n) R A * J⁻¹).val =
      J.val * ((u : R) • (A⁻¹).valᵀ) * J⁻¹.val := by
    rw [GeneralLinearGroup.scalar_commute u J, mul_assoc J, Units.val_mul, Units.val_mul,
      Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, val_glInvTranspose]
    congr 2; ext i j; simp [Matrix.diagonal_mul]
  rw [hsc, Matrix.charpolyRev_mul_comm, ← Matrix.mul_assoc, gl_val_inv_mul_val J, Matrix.one_mul,
    ← Matrix.transpose_smul, Matrix.charpolyRev_transpose, charpolyRev_comp, Matrix.charpolyRev]
  congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_mul]; rw [mul_left_comm, mul_assoc]
private lemma pow_mk_inj_of_orderOf {M : Type*} [Group M] {q : ℕ} {x : M} (hord : orderOf x = q) :
    Function.Injective (fun r : Fin q ↦ x ^ (r : ℕ)) := by
  have hle : ∀ a b : Fin q, (a : ℕ) ≤ (b : ℕ) → x ^ (a : ℕ) = x ^ (b : ℕ) → a = b :=
    fun a b hab hEq ↦ Fin.ext <| by
      have hp : x ^ ((b : ℕ) - (a : ℕ)) = 1 :=
        mul_left_cancel (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hEq])
      have hd : q ∣ (b : ℕ) - (a : ℕ) := by
        have h1 := orderOf_dvd_of_pow_eq_one hp; rwa [hord] at h1
      have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
  exact fun r₁ r₂ hr ↦ (le_total (r₁ : ℕ) (r₂ : ℕ)).elim (fun h ↦ hle r₁ r₂ h hr)
    fun h ↦ (hle r₂ r₁ h hr.symm).symm
end MatrixGLHelpers

/-! ### 1. Cyclic Prime-Degree Quotients and Exact Character-Twist Ambiguity -/

section CyclicPrimeDescent
variable {G R K : Type*} [Group G] [CommRing R] [Field K] {n : ℕ}
/-- A normal $H \trianglelefteq G$ has **cyclic quotient of order $q > 0$ generated by
$\gamma H$** if `orderOf (mk γ) = q` and every coset in `G ⧸ H` is `(mk γ) ^ r` (`r : Fin q`). -/
@[expose] def IsCyclicQuotientGen (H : Subgroup G) [H.Normal] (q : ℕ) (γ : G) : Prop :=
  0 < q ∧ orderOf (QuotientGroup.mk γ : G ⧸ H) = q ∧
    ∀ x : G ⧸ H, ∃ r : Fin q, x = (QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ)
namespace IsCyclicQuotientGen
variable {H : Subgroup G} [H.Normal] {q : ℕ} {γ : G}
/-- The $q$-th power of the coset generator $\gamma$ lies in $H$. -/
theorem pow_mem (hcyc : IsCyclicQuotientGen H q γ) : γ ^ q ∈ H := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcyc.2.1, pow_orderOf_eq_one]
/-- Distinct exponents `r₁, r₂ : Fin q` give distinct powers of `QuotientGroup.mk γ`. -/
theorem pow_mk_injective (hcyc : IsCyclicQuotientGen H q γ) :
    Function.Injective (fun r : Fin q ↦ (QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ)) :=
  pow_mk_inj_of_orderOf hcyc.2.1
/-- Canonical bijection `Fin q ≃ G ⧸ H` sending `r ↦ (γ H)^r`. -/
@[expose] noncomputable def quotientEquiv (hcyc : IsCyclicQuotientGen H q γ) : Fin q ≃ G ⧸ H :=
  Equiv.ofBijective (fun r : Fin q ↦ (QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ))
    ⟨hcyc.pow_mk_injective, fun x ↦ let ⟨r, hr⟩ := hcyc.2.2 x; ⟨r, hr.symm⟩⟩
/-- Evaluation of `hcyc.quotientEquiv` at `r : Fin q`. -/
@[simp] theorem quotientEquiv_apply (hcyc : IsCyclicQuotientGen H q γ) (r : Fin q) :
    hcyc.quotientEquiv r = (QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ) := rfl
/-- The subgroup index `[G : H]` equals `q`. -/
theorem index_eq (hcyc : IsCyclicQuotientGen H q γ) : H.index = q := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr hcyc.quotientEquiv, Nat.card_fin]
/-- Unique coset factorization: every `g : G` writes uniquely as `γ ^ r * h` (`r : Fin q`). -/
theorem existsUnique_mul (hcyc : IsCyclicQuotientGen H q γ) (g : G) :
    ∃! p : Fin q × H, g = γ ^ (p.1 : ℕ) * p.2.1 := by
  obtain ⟨r, hr⟩ := hcyc.2.2 (QuotientGroup.mk g)
  have hm : (γ ^ (r : ℕ))⁻¹ * g ∈ H := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow]; exact hr.symm
  refine ⟨(r, ⟨(γ ^ (r : ℕ))⁻¹ * g, hm⟩), by simp, fun ⟨r', h'⟩ hg ↦ ?_⟩
  obtain rfl := hcyc.pow_mk_injective
    (show (QuotientGroup.mk γ : G ⧸ H) ^ (r' : ℕ) = (QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ) by
      rw [← hr, hg, QuotientGroup.mk_mul, QuotientGroup.mk_pow, mk_eq_one_of_mem h'.2, mul_one])
  exact Prod.ext rfl (Subtype.ext (by simp [hg]))
end IsCyclicQuotientGen

variable {H : Subgroup G} [H.Normal] {q : ℕ} {γ : G}
/-- Any normal $H \trianglelefteq G$ of prime index $q$ is generated by every $\gamma \notin H$. -/
theorem isCyclicQuotientGen_of_prime_index_of_notMem (hq : q.Prime) (hidx : H.index = q)
    (hγ : γ ∉ H) : IsCyclicQuotientGen H q γ := by
  have hcard : Nat.card (G ⧸ H) = q := by rwa [← Subgroup.index_eq_card]
  have _ : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hfcard : Fintype.card (G ⧸ H) = q := by rwa [← Nat.card_eq_fintype_card]
  have hord : orderOf (QuotientGroup.mk γ : G ⧸ H) = q :=
    (hq.eq_one_or_self_of_dvd _ (hfcard ▸ orderOf_dvd_card)).resolve_left fun h1 ↦
      hγ (by rwa [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff])
  exact ⟨hq.pos, hord, fun x ↦ let ⟨r, hr⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨pow_mk_inj_of_orderOf hord, by rw [Fintype.card_fin, hfcard]⟩).2 x; ⟨r, hr.symm⟩⟩
/-- Canonical quotient character `(G ⧸ H) →* Rˣ` sending `γ H ↦ ζ` for `ζ ^ q = 1`. -/
@[expose] noncomputable def cyclicQuotientChar (hcyc : IsCyclicQuotientGen H q γ) (ζ : Rˣ)
    (hζ : ζ ^ q = 1) : (G ⧸ H) →* Rˣ where
  toFun x := ζ ^ ((hcyc.quotientEquiv.symm x : Fin q) : ℕ)
  map_one' := by rw [show hcyc.quotientEquiv.symm 1 = ⟨0, hcyc.1⟩ from
    hcyc.quotientEquiv.symm_apply_eq.mpr (by simp)]; simp
  map_mul' x y := by
    set a := hcyc.quotientEquiv.symm x; set b := hcyc.quotientEquiv.symm y
    have hγq : (QuotientGroup.mk γ : G ⧸ H) ^ q = 1 := by rw [← hcyc.2.1, pow_orderOf_eq_one]
    let r : Fin q := ⟨((a : ℕ) + (b : ℕ)) % q, Nat.mod_lt _ hcyc.1⟩
    have hdiv : (a : ℕ) + (b : ℕ) = q * (((a : ℕ) + (b : ℕ)) / q) + (r : ℕ) :=
      (Nat.div_add_mod _ q).symm
    have hxy : x * y = hcyc.quotientEquiv r := by
      rw [← hcyc.quotientEquiv.apply_symm_apply x, ← hcyc.quotientEquiv.apply_symm_apply y,
        hcyc.quotientEquiv_apply, hcyc.quotientEquiv_apply, ← pow_add, hdiv, pow_add, pow_mul,
        hγq, one_pow, one_mul, hcyc.quotientEquiv_apply]
    rw [hcyc.quotientEquiv.symm_apply_eq.mpr hxy, ← pow_add, hdiv, pow_add, pow_mul, hζ, one_pow,
      one_mul]
/-- `cyclicQuotientChar hcyc ζ hζ` evaluates to `ζ` on `QuotientGroup.mk γ`. -/
@[simp] theorem cyclicQuotientChar_mk_gen (hcyc : IsCyclicQuotientGen H q γ) (ζ : Rˣ)
    (hζ : ζ ^ q = 1) : cyclicQuotientChar hcyc ζ hζ (QuotientGroup.mk γ) = ζ := by
  by_cases hq1 : q = 1
  · have hγq : (QuotientGroup.mk γ : G ⧸ H) ^ q = 1 := by rw [← hcyc.2.1, pow_orderOf_eq_one]
    rw [show (QuotientGroup.mk γ : G ⧸ H) = 1 by simpa [hq1] using hγq, map_one,
      show ζ = 1 by simpa [hq1] using hζ]
  · change ζ ^ ((hcyc.quotientEquiv.symm (QuotientGroup.mk γ) : Fin q) : ℕ) = ζ
    rw [show hcyc.quotientEquiv.symm (QuotientGroup.mk γ) = ⟨1, by have := hcyc.1; omega⟩ from
      hcyc.quotientEquiv.symm_apply_eq.mpr (by simp)]; simp
/-- Every quotient character `χ : (G ⧸ H) →* Rˣ` satisfies `χ ^ q = 1`. -/
theorem cyclicQuotient_char_pow_eq_one (hcyc : IsCyclicQuotientGen H q γ) (χ : (G ⧸ H) →* Rˣ) :
    χ ^ q = 1 := MonoidHom.ext fun x ↦ by
  obtain ⟨r, rfl⟩ := hcyc.2.2 x
  have hγq : (QuotientGroup.mk γ : G ⧸ H) ^ q = 1 := by rw [← hcyc.2.1, pow_orderOf_eq_one]
  change χ ((QuotientGroup.mk γ : G ⧸ H) ^ (r : ℕ)) ^ q = 1
  rw [← map_pow, ← pow_mul, mul_comm (r : ℕ) q, pow_mul, hγq, one_pow, map_one]
/-- Evaluation of `(χ.comp (QuotientGroup.mk' H)) (γ ^ r * h)` equals `χ (mk γ) ^ r`. -/
theorem cyclicQuotient_char_apply_pow_mul (χ : (G ⧸ H) →* Rˣ) (γ : G) (r : ℕ) (h : H) :
    χ.comp (QuotientGroup.mk' H) (γ ^ r * h.1) = χ (QuotientGroup.mk γ) ^ r := by
  rw [MonoidHom.comp_apply, map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    mk_eq_one_of_mem h.2, mul_one, QuotientGroup.mk_pow, map_pow]
/-- Canonical bijection between `(G ⧸ H) →* Rˣ` and $q$-th roots of unity in `Rˣ`. -/
@[expose] noncomputable def cyclicQuotientCharEquiv (hcyc : IsCyclicQuotientGen H q γ) :
    ((G ⧸ H) →* Rˣ) ≃ {ζ : Rˣ // ζ ^ q = 1} where
  toFun χ := ⟨χ (QuotientGroup.mk γ), by rw [← map_pow, ← hcyc.2.1, pow_orderOf_eq_one, map_one]⟩
  invFun ζ := cyclicQuotientChar hcyc ζ.1 ζ.2
  left_inv χ := MonoidHom.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := hcyc.2.2 x; rw [map_pow, map_pow, cyclicQuotientChar_mk_gen]
  right_inv ζ := Subtype.ext (cyclicQuotientChar_mk_gen hcyc ζ.1 ζ.2)
/-- Pulling back `χ : (G ⧸ H) →* Rˣ` along an open normal $H \trianglelefteq G$ is continuous. -/
theorem continuous_comp_mk'_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace R] (hopen : IsOpen (H : Set G)) (χ : (G ⧸ H) →* Rˣ) :
    Continuous (χ.comp (QuotientGroup.mk' H)) := continuous_iff_continuousAt.mpr fun g ↦
  (continuousAt_const (y := χ (QuotientGroup.mk g))).congr (Filter.eventually_of_mem
    ((hopen.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show g⁻¹ * g ∈ H by rw [inv_mul_cancel]; exact H.one_mem))
    fun _ hx ↦ congrArg χ (QuotientGroup.eq.mpr hx))
/-- **Converse Cyclic Character-Twist Formula**: twisting $\rho$ by $\chi : (G / H) \to R^\times$
preserves $\rho|_H$ and scales `charpolyRev`, trace, and determinant at $\gamma^r h$ by
$\chi(\gamma H)^r$. -/
theorem charpolyRev_trace_det_charTwistGLHom (χ : (G ⧸ H) →* Rˣ) (ρ : G →* GL (Fin n) R) (γ : G) :
    let χG := χ.comp (QuotientGroup.mk' H)
    (charTwistGLHom χG ρ).comp H.subtype = ρ.comp H.subtype ∧ ∀ (r : ℕ) (h : H),
      (charTwistGLHom χG ρ (γ ^ r * h.1)).val.charpolyRev =
          (ρ (γ ^ r * h.1)).val.charpolyRev.comp (C ((χ (QuotientGroup.mk γ) : R) ^ r) * X) ∧
        Matrix.trace (charTwistGLHom χG ρ (γ ^ r * h.1)).val =
          (χ (QuotientGroup.mk γ) : R) ^ r * Matrix.trace (ρ (γ ^ r * h.1)).val ∧
        Matrix.det (charTwistGLHom χG ρ (γ ^ r * h.1)).val =
          ((χ (QuotientGroup.mk γ) : R) ^ r) ^ n * Matrix.det (ρ (γ ^ r * h.1)).val := by
  intro χG
  have hval : ∀ g : G, (charTwistGLHom χG ρ g).val = (χG g : R) • (ρ g).val := fun g ↦ by
    rw [charTwist_apply]; ext i j; simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  refine ⟨MonoidHom.ext fun h ↦ by rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, charTwist_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    mk_eq_one_of_mem h.2, map_one, map_one, one_mul], fun r h ↦ ?_⟩
  have hc : (χG (γ ^ r * h.1) : R) = (χ (QuotientGroup.mk γ) : R) ^ r := by
    rw [cyclicQuotient_char_apply_pow_mul χ γ r h, Units.val_pow_eq_pow_val]
  refine ⟨?_, by rw [hval, hc, Matrix.trace_smul, smul_eq_mul],
    by rw [hval, hc, Matrix.det_smul, Fintype.card_fin]⟩
  rw [hval, hc, charpolyRev_comp, Matrix.charpolyRev]; congr 1; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
  rw [mul_left_comm, mul_assoc]
/-- Distinct quotient characters yield distinct twists of $\rho : G \to \mathrm{GL}_n(R)$. -/
theorem charTwistGLHom_cyclicQuotient_injective [NeZero n] (ρ : G →* GL (Fin n) R) :
    Function.Injective (fun χ : (G ⧸ H) →* Rˣ ↦
      charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ) := fun χ₁ χ₂ hEq ↦
  MonoidHom.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg := DFunLike.congr_fun hEq g; rw [charTwist_apply, charTwist_apply] at hg
    exact scalar_gl_inj (mul_right_cancel hg)
/-- `HasScalarCentralizer` is invariant under $\mathrm{GL}_n(K)$-conjugation. -/
theorem hasScalarCentralizer_conjGlRep_iff (P : GL (Fin n) K) (τ : G →* GL (Fin n) K) :
    HasScalarCentralizer (conjGlRep P τ) ↔ HasScalarCentralizer τ := by
  have hfwd : ∀ (Q : GL (Fin n) K) (σ : G →* GL (Fin n) K),
      HasScalarCentralizer σ → HasScalarCentralizer (conjGlRep Q σ) := fun Q σ hscal ↦ by
    rw [hasScalarCentralizer_iff] at hscal ⊢; intro X hX
    obtain ⟨c, hc⟩ := hscal (Q⁻¹.val * X * Q.val) fun h ↦ by
      have hh : (Q.val * (σ h).val * Q⁻¹.val) * X = X * (Q.val * (σ h).val * Q⁻¹.val) := hX h
      simpa only [Matrix.mul_assoc, gl_val_inv_mul_val Q, gl_val_mul_inv_val Q, Matrix.one_mul,
        Matrix.mul_one, ← Matrix.mul_assoc Q⁻¹.val Q.val] using
          congrArg (fun M ↦ Q⁻¹.val * M * Q.val) hh
    exact ⟨c, by
      rw [show X = Q.val * (Q⁻¹.val * X * Q.val) * Q⁻¹.val by simp only [Matrix.mul_assoc,
        gl_val_mul_inv_val Q, Matrix.mul_one, ← Matrix.mul_assoc Q.val Q⁻¹.val, Matrix.one_mul], hc,
        ← Matrix.scalar_comm c (Commute.all c) Q.val, Matrix.mul_assoc, gl_val_mul_inv_val Q,
        Matrix.mul_one]⟩
  exact ⟨fun h ↦ (show τ = conjGlRep P⁻¹ (conjGlRep P τ) from MonoidHom.ext fun g ↦ by
    rw [conjGlRep_apply, conjGlRep_apply]; group) ▸ hfwd P⁻¹ _ h, hfwd P τ⟩
/-- **Exact Cyclic Character-Twist Ambiguity (Agreement on $H$)**: if `ρ₁|_H` has scalar
centralizer and `ρ₂|_H = ρ₁|_H` on cyclic-quotient $H \trianglelefteq G$ of order $q$, then a
unique $\chi : (G / H) \to K^\times$ ($\chi^q = 1$) gives $\rho_2 = (\chi \circ \pi) \otimes
\rho_1$. -/
theorem existsUnique_cyclicCharTwist_of_eq_on_normal [NeZero n] (hcyc : IsCyclicQuotientGen H q γ)
    {ρ₁ ρ₂ : G →* GL (Fin n) K} (hscal : HasScalarCentralizer (ρ₁.comp H.subtype))
    (heqH : ∀ h : H, ρ₂ h.1 = ρ₁ h.1) :
    ∃! χ : (G ⧸ H) →* Kˣ, χ ^ q = 1 ∧ ρ₂ = charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁ := by
  let C : GL (Fin n) K := ρ₂ γ * (ρ₁ γ)⁻¹
  have hcomm : ∀ h : H, (ρ₁ h.1).val * C.val = C.val * (ρ₁ h.1).val := fun h ↦ by
    let h' : H := (normalConjAut H γ).symm h
    have hconj : γ * h'.1 * γ⁻¹ = h.1 := by
      have h1 := normalConjAut_apply_coe H γ h'
      rw [(normalConjAut H γ).apply_symm_apply h] at h1; exact h1.symm
    exact congrArg Units.val <|
      calc ρ₁ h.1 * C = ρ₂ (γ * h'.1 * γ⁻¹) * (ρ₂ γ * (ρ₁ γ)⁻¹) := by rw [hconj, heqH h]
        _ = ρ₂ γ * ρ₁ h'.1 * (ρ₁ γ)⁻¹ := by rw [map_mul, map_mul, map_inv, heqH h']; group
        _ = C * (ρ₁ γ * ρ₁ h'.1 * (ρ₁ γ)⁻¹) := by dsimp only [C]; group
        _ = C * ρ₁ h.1 := by rw [← map_inv, ← map_mul, ← map_mul, hconj]
  obtain ⟨ζ₀, hζ₀⟩ := hasScalarCentralizer_iff.mp hscal C.val hcomm
  let ζ : Kˣ := Units.mk0 ζ₀ fun h0 ↦ gl_val_ne_zero C (by rw [hζ₀, h0, map_zero])
  have hγ : ρ₂ γ = GeneralLinearGroup.scalar (Fin n) ζ * ρ₁ γ := by
    rw [← (Units.ext hζ₀ : C = GeneralLinearGroup.scalar (Fin n) ζ)]; dsimp only [C]; group
  have hζpow : ζ ^ q = 1 := scalar_mul_eq_self <| by
    have hp : ρ₂ (γ ^ q) = GeneralLinearGroup.scalar (Fin n) (ζ ^ q) * ρ₁ (γ ^ q) := by
      rw [map_pow, hγ, scalar_gl_mul_pow, ← map_pow]
    rw [heqH ⟨γ ^ q, hcyc.pow_mem⟩] at hp; exact hp.symm
  let χ := cyclicQuotientChar hcyc ζ hζpow
  have htwist : ρ₂ = charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁ := MonoidHom.ext fun g ↦ by
    obtain ⟨⟨r, h⟩, rfl, _⟩ := hcyc.existsUnique_mul g
    rw [charTwist_apply, cyclicQuotient_char_apply_pow_mul χ γ (r : ℕ) h,
      cyclicQuotientChar_mk_gen, map_mul ρ₂, map_mul ρ₁, map_pow ρ₂, hγ, scalar_gl_mul_pow,
      ← map_pow ρ₁, heqH h, mul_assoc]
  exact ⟨χ, ⟨cyclicQuotient_char_pow_eq_one hcyc χ, htwist⟩, fun χ' ⟨_, hEq'⟩ ↦
    charTwistGLHom_cyclicQuotient_injective ρ₁ (hEq'.symm.trans htwist)⟩
/-- **Exact Cyclic Character-Twist Ambiguity (`H`-Conjugate Form)**: if `P` conjugates `ρ₁|_H` to
`ρ₂|_H` with scalar centralizer, then a unique $\chi : (G / H) \to K^\times$ ($\chi^q = 1$) gives
$\rho_2 = P((\chi \circ \pi) \otimes \rho_1)P^{-1}$ and $\rho_2 \cong (\chi \circ \pi) \otimes
\rho_1$, with strict equality when $P$ commutes with $\rho_1(H)$. -/
theorem existsUnique_cyclicCharTwist_of_conj_on_normal [NeZero n]
    (hcyc : IsCyclicQuotientGen H q γ) {ρ₁ ρ₂ : G →* GL (Fin n) K} (P : GL (Fin n) K)
    (hscal : HasScalarCentralizer (ρ₁.comp H.subtype))
    (hconjH : ∀ h : H, P * ρ₁ h.1 * P⁻¹ = ρ₂ h.1) :
    ∃! χ : (G ⧸ H) →* Kˣ, χ ^ q = 1 ∧
      ρ₂ = conjGlRep P (charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁) ∧
      Nonempty ((matrixToLinRep ρ₂).Equiv
        (matrixToLinRep (charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁))) ∧
      ((∀ h : H, P * ρ₁ h.1 = ρ₁ h.1 * P) →
        ρ₂ = charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁) := by
  have hscalP : HasScalarCentralizer ((conjGlRep P ρ₁).comp H.subtype) := by
    rw [show (conjGlRep P ρ₁).comp H.subtype = conjGlRep P (ρ₁.comp H.subtype) from rfl,
      hasScalarCentralizer_conjGlRep_iff]; exact hscal
  obtain ⟨χ, ⟨hχpow, hχeq⟩, huniq⟩ := existsUnique_cyclicCharTwist_of_eq_on_normal hcyc hscalP
    fun h ↦ (hconjH h).symm
  have hcc : ∀ ψ : G →* Kˣ, charTwistGLHom ψ (conjGlRep P ρ₁) = conjGlRep P (charTwistGLHom ψ ρ₁) :=
    fun ψ ↦ MonoidHom.ext fun g ↦ by
      rw [charTwist_apply, conjGlRep_apply, conjGlRep_apply, charTwist_apply, ← mul_assoc,
        ← mul_assoc (GeneralLinearGroup.scalar (Fin n) (ψ g)),
        GeneralLinearGroup.scalar_commute (ψ g) P, mul_assoc P]
  refine ⟨χ, ⟨hχpow, hχeq.trans (hcc _), matrixToLinRep_equiv_of_conjGlRep P (hχeq.trans (hcc _)),
    fun hPc ↦ ?_⟩, fun χ' ⟨hpow', hconj', _, _⟩ ↦ huniq χ' ⟨hpow', hconj'.trans (hcc _).symm⟩⟩
  obtain ⟨s, hs⟩ := hasScalarCentralizer_iff.mp hscal P.val fun h ↦
    (congrArg Units.val (hPc h)).symm
  let su : Kˣ := Units.mk0 s fun h0 ↦ gl_val_ne_zero P (by rw [hs, h0, map_zero])
  rw [hχeq.trans (hcc _), (Units.ext hs : P = GeneralLinearGroup.scalar (Fin n) su)]
  exact MonoidHom.ext fun g ↦ by
    rw [conjGlRep_apply, GeneralLinearGroup.scalar_commute su, mul_inv_cancel_right]
/-- **Continuous Characteristic-Polynomial Law Descent on a Cyclic Quotient**: for open normal
$H \trianglelefteq G$ and continuous $\rho_1, \rho_2$ conjugate on $H$ with scalar centralizer,
`ofGLRep ρ₂` equals the twist of `ofGLRep ρ₁` by the unique continuous quotient character. -/
theorem continuousCharPolyLaw_eq_twist_of_conj_on_normal [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [IsTopologicalRing K] [NeZero n] (hopen : IsOpen (H : Set G))
    (hcyc : IsCyclicQuotientGen H q γ) {ρ₁ ρ₂ : G →* GL (Fin n) K}
    (hcont₁ : Continuous fun g ↦ (ρ₁ g).val) (hcont₂ : Continuous fun g ↦ (ρ₂ g).val)
    (P : GL (Fin n) K) (hscal : HasScalarCentralizer (ρ₁.comp H.subtype))
    (hconjH : ∀ h : H, P * ρ₁ h.1 * P⁻¹ = ρ₂ h.1) :
    ∃! χ : (G ⧸ H) →* Kˣ, χ ^ q = 1 ∧
      ρ₂ = conjGlRep P (charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁) ∧
      ContinuousCharPolyLaw.ofGLRep ρ₂ hcont₂ =
        (ContinuousCharPolyLaw.ofGLRep ρ₁ hcont₁).twist (χ.comp (QuotientGroup.mk' H))
          (continuous_comp_mk'_of_isOpen hopen χ) := by
  obtain ⟨χ, ⟨hpow, hconj, _, _⟩, _⟩ :=
    existsUnique_cyclicCharTwist_of_conj_on_normal hcyc P hscal hconjH
  refine ⟨χ, ⟨hpow, hconj, ContinuousCharPolyLaw.ext fun g ↦ ?_⟩, fun χ' ⟨_, hconj', _⟩ ↦
    charTwistGLHom_cyclicQuotient_injective ρ₁ (MonoidHom.ext fun g ↦ by
      have hg := DFunLike.congr_fun (hconj'.symm.trans hconj) g
      rw [conjGlRep_apply, conjGlRep_apply] at hg; exact mul_left_cancel (mul_right_cancel hg))⟩
  change (ρ₂ g).val.charpolyRev =
    ((ρ₁ g).val.charpolyRev).comp (C ((χ.comp (QuotientGroup.mk' H) g : Kˣ) : K) * X)
  rw [charpolyRev_eq_of_conjGlRep P hconj g]; obtain ⟨⟨r, h⟩, rfl, _⟩ := hcyc.existsUnique_mul g
  rw [(charpolyRev_trace_det_charTwistGLHom χ ρ₁ γ).2 (r : ℕ) h |>.1,
    cyclicQuotient_char_apply_pow_mul χ γ (r : ℕ) h, Units.val_pow_eq_pow_val]
/-- **Necessity of $\gamma$-Conjugation Invariance**: unequal traces at $h$ and $\gamma h
\gamma^{-1}$ obstruct extending $\tau : H \to \mathrm{GL}_n(R)$ to $G$. -/
theorem not_exists_extension_of_trace_conj_ne (γ : G) (τ : H →* GL (Fin n) R) (h : H)
    (hne : Matrix.trace (τ (normalConjAut H γ h)).val ≠ Matrix.trace (τ h).val) :
    ¬ ∃ ρ : G →* GL (Fin n) R, ρ.comp H.subtype = τ := fun ⟨ρ, hρ⟩ ↦ hne <| by
  subst hρ; have hc := conjSubgroupRep_restrict_intertwined H ρ γ h
  rw [conjSubgroupRep_apply] at hc
  rw [← hc, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    gl_val_inv_mul_val (ρ γ), Matrix.one_mul]
end CyclicPrimeDescent

/-! ### 2. Polarized Cyclic Descent Compatibility and Odd-Order Rigidity -/

section PolarizedCyclicDescent
variable {G Gp R K : Type*} [Group G] [Group Gp] [CommRing R] [Field K] {n : ℕ}
/-- The `J`-conjugated dual twisted representation $g \mapsto \mu(g) J \rho(g)^{-T} J^{-1}$. -/
@[expose] def polarizedDualTwistGLHom (μ : G →* Rˣ) (J : GL (Fin n) R) (ρ : G →* GL (Fin n) R) :
    G →* GL (Fin n) R := charTwistGLHom μ (conjGlRep J (dualGLHom ρ))
/-- Pointwise evaluation of `polarizedDualTwistGLHom μ J ρ`. -/
@[simp] theorem polarizedDualTwistGLHom_apply (μ : G →* Rˣ) (J : GL (Fin n) R)
    (ρ : G →* GL (Fin n) R) (g : G) :
    polarizedDualTwistGLHom μ J ρ g =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J * glInvTranspose (Fin n) R (ρ g) * J⁻¹ := by
  rw [polarizedDualTwistGLHom, charTwist_apply, conjGlRep_apply]; simp only [mul_assoc]; rfl
private lemma aut_triv_on_quot (θ : G ≃* G) {H : Subgroup G} [H.Normal] {q : ℕ} {γ : G}
    (hcyc : IsCyclicQuotientGen H q γ) (hθH : ∀ h : H, θ h.1 ∈ H) (hθγ : θ γ * γ⁻¹ ∈ H) (g : G) :
    (QuotientGroup.mk (θ g) : G ⧸ H) = QuotientGroup.mk g := by
  obtain ⟨⟨r, h⟩, rfl, _⟩ := hcyc.existsUnique_mul g
  have hγeq : (QuotientGroup.mk (θ γ) : G ⧸ H) = QuotientGroup.mk γ :=
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using ‹H.Normal›.conj_mem _ (H.inv_mem hθγ) γ⁻¹)
  rw [map_mul, map_pow, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
    QuotientGroup.mk_pow, mk_eq_one_of_mem (hθH h), mk_eq_one_of_mem h.2, hγeq, mul_one]
private lemma hasScalarCentralizer_conjByIndexTwo_of_stable {G : Subgroup Gp} (hG : G.index = 2)
    (c : Gp) {H : Subgroup G} [H.Normal] (hcH : ∀ h : H, conjByIndexTwo G hG c h.1 ∈ H)
    {ρ : G →* GL (Fin n) K} (hscal : HasScalarCentralizer (ρ.comp H.subtype)) :
    HasScalarCentralizer ((ρ.comp (conjByIndexTwo G hG c).toMonoidHom).comp H.subtype) := by
  have hc_inv : ∀ h : H, (conjByIndexTwo G hG c).symm h.1 ∈ H := fun h ↦ by
    let c2 : G := ⟨c * c, indexTwo_mul_self_mem hG c⟩
    rw [show (conjByIndexTwo G hG c).symm h.1 = conjByIndexTwo G hG c (c2⁻¹ * h.1 * c2) from
      Subtype.ext (by change c⁻¹ * h.1.1 * c = c * ((c * c)⁻¹ * h.1.1 * (c * c)) * c⁻¹; group)]
    exact hcH ⟨c2⁻¹ * h.1 * c2, by simpa [inv_inv] using ‹H.Normal›.conj_mem h.1 h.2 c2⁻¹⟩
  rw [hasScalarCentralizer_iff] at hscal ⊢
  exact fun X hX ↦ hscal X fun h ↦ by
    simpa [(conjByIndexTwo G hG c).apply_symm_apply h.1] using
      hX ⟨(conjByIndexTwo G hG c).symm h.1, hc_inv h⟩
/-- **Polarized Cyclic Descent Compatibility**: on a $c$-stable cyclic normal $H \trianglelefteq G$
of order $q$, polarization on $H$ with scalar centralizer descends to $G$ up to a unique cyclic
character $\eta : (G / H) \to K^\times$ ($\eta^q = 1$). -/
theorem existsUnique_cyclicPolarizedObstruction [NeZero n] {G : Subgroup Gp} (hG : G.index = 2)
    (c : Gp) {H : Subgroup G} [H.Normal] {q : ℕ} {γ : G} (hcyc : IsCyclicQuotientGen H q γ)
    (hcH : ∀ h : H, conjByIndexTwo G hG c h.1 ∈ H) (μ : G →* Kˣ) (J : GL (Fin n) K)
    (ρ : G →* GL (Fin n) K) (hscal : HasScalarCentralizer (ρ.comp H.subtype))
    (hpolH : ∀ h : H, ρ (conjByIndexTwo G hG c h.1) =
      GeneralLinearGroup.scalar (Fin n) (μ h.1) * J * glInvTranspose (Fin n) K (ρ h.1) * J⁻¹) :
    ∃! η : (G ⧸ H) →* Kˣ, η ^ q = 1 ∧ ∀ g : G, ρ (conjByIndexTwo G hG c g) =
      GeneralLinearGroup.scalar (Fin n) (η (QuotientGroup.mk g) * μ g) * J *
        glInvTranspose (Fin n) K (ρ g) * J⁻¹ := by
  obtain ⟨η₀, ⟨hη₀pow, hη₀eq⟩, huniq₀⟩ := existsUnique_cyclicCharTwist_of_eq_on_normal hcyc
    (hasScalarCentralizer_conjByIndexTwo_of_stable hG c hcH hscal)
    (ρ₂ := polarizedDualTwistGLHom μ J ρ) fun h ↦ by
      rw [polarizedDualTwistGLHom_apply]; exact (hpolH h).symm
  refine ⟨η₀⁻¹, ⟨MonoidHom.ext fun x ↦ by
      change (η₀ x)⁻¹ ^ q = 1; rw [inv_pow, hom_pow_apply_eq_one hη₀pow x, inv_one], fun g ↦ by
    have hg := DFunLike.congr_fun hη₀eq g
    rw [polarizedDualTwistGLHom_apply, charTwist_apply, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply] at hg
    have hm := congrArg (GeneralLinearGroup.scalar (Fin n) (η₀⁻¹ (QuotientGroup.mk g)) * ·) hg
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      show η₀⁻¹ (QuotientGroup.mk g) * η₀ (QuotientGroup.mk g) = 1 from inv_mul_cancel _,
      map_one, one_mul] at hm; exact hm.symm⟩, fun η' ⟨hpow', hpolG'⟩ ↦ ?_⟩
  rw [← inv_inv η', huniq₀ η'⁻¹ ⟨MonoidHom.ext fun x ↦ by
      change (η' x)⁻¹ ^ q = 1; rw [inv_pow, hom_pow_apply_eq_one hpow' x, inv_one],
    MonoidHom.ext fun g ↦ by
      rw [polarizedDualTwistGLHom_apply, charTwist_apply, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply]
      have hm := congrArg (GeneralLinearGroup.scalar (Fin n) (η' (QuotientGroup.mk g))⁻¹ * ·)
        (hpolG' g)
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← mul_assoc, inv_mul_cancel,
        one_mul] at hm; exact hm.symm⟩]
/-- **Odd-Order Square-Root Twist Trivialization & Global CHT Extension Descent**: for odd $q$ and
trivial $c$-action on $G / H$, a unique $\chi : (G / H) \to K^\times$ makes
$\rho' = (\chi \circ \pi) \otimes \rho$ globally polarized on $G$, yielding `chtHomOfPolarized`
when $\rho'(c^2)$ satisfies the polarization square condition. -/
theorem existsUnique_oddOrder_polarizedCyclicTwist [NeZero n] {G : Subgroup Gp} (hG : G.index = 2)
    {c : Gp} (hc : c ∉ G) {H : Subgroup G} [H.Normal] {q : ℕ} {γ : G}
    (hcyc : IsCyclicQuotientGen H q γ) (hodd : Odd q)
    (hcH : ∀ h : H, conjByIndexTwo G hG c h.1 ∈ H) (hcγ : conjByIndexTwo G hG c γ * γ⁻¹ ∈ H)
    (ν : Gp →* Kˣ) (ε : Kˣ) (J : GL (Fin n) K) (ρ : G →* GL (Fin n) K)
    (hscal : HasScalarCentralizer (ρ.comp H.subtype))
    (hpolH : ∀ h : H, ρ (conjByIndexTwo G hG c h.1) =
      GeneralLinearGroup.scalar (Fin n) (ν h.1.1) * J * glInvTranspose (Fin n) K (ρ h.1) * J⁻¹) :
    ∃! χ : (G ⧸ H) →* Kˣ, let ρ' := charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ
      ρ'.comp H.subtype = ρ.comp H.subtype ∧
      (∀ g : G, ρ' (conjByIndexTwo G hG c g) =
        GeneralLinearGroup.scalar (Fin n) (ν g.1) * J * glInvTranspose (Fin n) K (ρ' g) * J⁻¹) ∧
      ((ε = 1 ∨ ε = -1) → ρ' ⟨c * c, indexTwo_mul_self_mem hG c⟩ =
          GeneralLinearGroup.scalar (Fin n) (-(ε * ν c)) * J * glInvTranspose (Fin n) K J →
        ∃ hpol : IsPolarizedMatrixExtension G hG c ν ε ρ' J,
          evenSubgroup (chtHomOfPolarized G hG hc ν ε ρ' J hpol) = G) := by
  have hc_triv := aut_triv_on_quot (conjByIndexTwo G hG c) hcyc hcH hcγ
  obtain ⟨η, ⟨hηpow, hpolG₀⟩, _⟩ :=
    existsUnique_cyclicPolarizedObstruction hG c hcyc hcH (ν.comp G.subtype) J ρ hscal hpolH
  have hpolG : ∀ g : G, ρ (conjByIndexTwo G hG c g) =
      GeneralLinearGroup.scalar (Fin n) (η (QuotientGroup.mk g) * ν g.1) * J *
        glInvTranspose (Fin n) K (ρ g) * J⁻¹ := hpolG₀
  obtain ⟨k, hq⟩ := hodd; let χ := η ^ k
  have hχsq : ∀ x : G ⧸ H, χ x * χ x * η x = 1 := fun x ↦ by
    change η x ^ k * η x ^ k * η x = 1
    rw [← pow_add, ← pow_succ, ← two_mul, ← hq]; exact hom_pow_apply_eq_one hηpow x
  have hpol_iff : ∀ ψ : (G ⧸ H) →* Kˣ,
      (∀ g : G, charTwistGLHom (ψ.comp (QuotientGroup.mk' H)) ρ (conjByIndexTwo G hG c g) =
        GeneralLinearGroup.scalar (Fin n) (ν g.1) * J *
          glInvTranspose (Fin n) K (charTwistGLHom (ψ.comp (QuotientGroup.mk' H)) ρ g) * J⁻¹) ↔
      (∀ x : G ⧸ H, ψ x * ψ x * η x = 1) := fun ψ ↦ ⟨fun hψ x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; have hg := hψ g
    rw [charTwist_apply, charTwist_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, hc_triv g, hpolG g, gl_pol_twist_rhs] at hg
    rw [show GeneralLinearGroup.scalar (Fin n) (ψ (QuotientGroup.mk g)) *
      (GeneralLinearGroup.scalar (Fin n) (η (QuotientGroup.mk g) * ν g.1) * J *
        glInvTranspose (Fin n) K (ρ g) * J⁻¹) = GeneralLinearGroup.scalar (Fin n)
        (ψ (QuotientGroup.mk g) * η (QuotientGroup.mk g)) * (GeneralLinearGroup.scalar (Fin n)
          (ν g.1) * J * glInvTranspose (Fin n) K (ρ g) * J⁻¹) by
      simp only [← mul_assoc, ← map_mul]] at hg
    rw [mul_assoc, scalar_gl_inj (mul_right_cancel hg), mul_inv_cancel], fun hψ g ↦ by
      rw [charTwist_apply, charTwist_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, hc_triv g, hpolG g, gl_pol_twist_rhs]
      have hinv : ψ (QuotientGroup.mk g) * η (QuotientGroup.mk g) = (ψ (QuotientGroup.mk g))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact hψ (QuotientGroup.mk g))
      simp only [← mul_assoc, ← map_mul, hinv]⟩
  refine ⟨χ, ⟨(charpolyRev_trace_det_charTwistGLHom χ ρ γ).1, (hpol_iff χ).mpr hχsq,
    fun hε hsq ↦ ⟨⟨hε, (hpol_iff χ).mpr hχsq, hsq⟩,
      chtHomOfPolarized_evenSubgroup G hG hc ν ε _ J _⟩⟩,
    fun ψ ⟨_, hψpol, _⟩ ↦ MonoidHom.ext fun x ↦ mul_inv_eq_one.mp (odd_eq_one_of_sq_and_pow ⟨k, hq⟩
      (by rw [pow_two, mul_mul_mul_comm, ← _root_.mul_inv_rev,
        eq_inv_of_mul_eq_one_left ((hpol_iff ψ).mp hψpol x), eq_inv_of_mul_eq_one_left (hχsq x),
        mul_inv_cancel])
      (by rw [mul_pow, inv_pow, hom_pow_apply_eq_one (cyclicQuotient_char_pow_eq_one hcyc ψ) x,
        hom_pow_apply_eq_one (cyclicQuotient_char_pow_eq_one hcyc χ) x, inv_one, one_mul]))⟩
/-- **Odd-Order Polarized Twist Rigidity**: if $\theta \in \mathrm{Aut}(G)$ stabilizes
$H \trianglelefteq G$ and acts trivially on odd-order cyclic $G / H$, then two $\theta$-polarized
representations with the same multiplier $\mu$, scalar centralizer on $H$, and
`P * ρ₁|_H * P⁻¹ = ρ₂|_H` satisfy $\rho_2 = P \rho_1 P^{-1}$ globally on $G$. -/
theorem cyclicCharTwist_eq_one_of_polarized_odd_aut [NeZero n] (θ : G ≃* G) {H : Subgroup G}
    [H.Normal] {q : ℕ} {γ : G} (hcyc : IsCyclicQuotientGen H q γ) (hodd : Odd q)
    (hθH : ∀ h : H, θ h.1 ∈ H) (hθγ : θ γ * γ⁻¹ ∈ H) (μ : G →* Kˣ)
    {ρ₁ ρ₂ : G →* GL (Fin n) K} {J₁ J₂ : GL (Fin n) K} (P : GL (Fin n) K)
    (hscal : HasScalarCentralizer (ρ₁.comp H.subtype))
    (hconjH : ∀ h : H, P * ρ₁ h.1 * P⁻¹ = ρ₂ h.1)
    (hpol₁ : ∀ g : G, ρ₁ (θ g) =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J₁ * glInvTranspose (Fin n) K (ρ₁ g) * J₁⁻¹)
    (hpol₂ : ∀ g : G, ρ₂ (θ g) =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J₂ * glInvTranspose (Fin n) K (ρ₂ g) * J₂⁻¹) :
    ρ₂ = conjGlRep P ρ₁ := by
  obtain ⟨χ, ⟨hχpow, hχconj, _, _⟩, _⟩ :=
    existsUnique_cyclicCharTwist_of_conj_on_normal hcyc P hscal hconjH
  have hθ_triv := aut_triv_on_quot θ hcyc hθH hθγ
  let ρ₁' := conjGlRep P ρ₁; let J₁' := P * J₁ * (glInvTranspose (Fin n) K P)⁻¹
  have hρ₂_eq : ρ₂ = charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ₁' := by
    rw [hχconj]; exact MonoidHom.ext fun g ↦ by
      rw [conjGlRep_apply, charTwist_apply, charTwist_apply, conjGlRep_apply,
        ← mul_assoc P, ← GeneralLinearGroup.scalar_commute _ P]; group
  have hpol₁' : ∀ g : G, ρ₁' (θ g) =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J₁' * glInvTranspose (Fin n) K (ρ₁' g) * J₁'⁻¹ :=
    fun g ↦ by
      rw [conjGlRep_apply, conjGlRep_apply, hpol₁ g, map_mul, map_mul, map_inv]
      dsimp only [J₁']; rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
      have hs := (GeneralLinearGroup.scalar_commute (μ g) P).symm
      rw [show P * (GeneralLinearGroup.scalar (Fin n) (μ g) * J₁ * glInvTranspose (Fin n) K (ρ₁ g)
        * J₁⁻¹) * P⁻¹ = (P * GeneralLinearGroup.scalar (Fin n) (μ g)) * J₁ *
          glInvTranspose (Fin n) K (ρ₁ g) * J₁⁻¹ * P⁻¹ by group, hs]; group
  have hscal₂ : HasScalarCentralizer (ρ₂.comp H.subtype) := by
    rw [show ρ₂.comp H.subtype = conjGlRep P (ρ₁.comp H.subtype) from
      MonoidHom.ext fun h ↦ (hconjH h).symm, hasScalarCentralizer_conjGlRep_iff]; exact hscal
  have hcomm_J : ∀ h : H, (ρ₂ h.1).val * (J₂ * J₁'⁻¹).val = (J₂ * J₁'⁻¹).val * (ρ₂ h.1).val := by
    intro h; let τ := θ.symm h.1; have hτ : θ τ = h.1 := θ.apply_symm_apply h.1
    have hτ1 : (QuotientGroup.mk τ : G ⧸ H) = 1 := by
      have h1 := hθ_triv τ; rwa [hτ, mk_eq_one_of_mem h.2, eq_comm] at h1
    have heq_τ : ρ₁' τ = ρ₂ τ := by
      have h2 := DFunLike.congr_fun hρ₂_eq τ
      rw [charTwist_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, hτ1, map_one, map_one,
        one_mul] at h2; exact h2.symm
    have h1 := hpol₁' τ; have h2 := hpol₂ τ
    rw [hτ, heq_τ, show ρ₁' h.1 = ρ₂ h.1 from hconjH h] at h1; rw [hτ] at h2
    have hJ : ∀ A : GL (Fin n) K, ρ₂ h.1 = GeneralLinearGroup.scalar (Fin n) (μ τ) * A *
        glInvTranspose (Fin n) K (ρ₂ τ) * A⁻¹ → A⁻¹ * ρ₂ h.1 * A =
        GeneralLinearGroup.scalar (Fin n) (μ τ) * glInvTranspose (Fin n) K (ρ₂ τ) := fun A hA ↦ by
      rw [hA, GeneralLinearGroup.scalar_commute (μ τ) A]; group
    have hm := congrArg (fun u ↦ J₂ * u * J₁'⁻¹) ((hJ J₁' h1).trans (hJ J₂ h2).symm)
    exact congrArg Units.val ((by group : ρ₂ h.1 * (J₂ * J₁'⁻¹) =
      J₂ * (J₂⁻¹ * ρ₂ h.1 * J₂) * J₁'⁻¹).trans (hm.symm.trans
        (by group : J₂ * (J₁'⁻¹ * ρ₂ h.1 * J₁') * J₁'⁻¹ = (J₂ * J₁'⁻¹) * ρ₂ h.1)))
  obtain ⟨lam₀, hlam₀⟩ := hasScalarCentralizer_iff.mp hscal₂ (J₂ * J₁'⁻¹).val hcomm_J
  let lam : Kˣ := Units.mk0 lam₀ fun h0 ↦ gl_val_ne_zero (J₂ * J₁'⁻¹) (by rw [hlam₀, h0, map_zero])
  have hJ2 : J₂ = GeneralLinearGroup.scalar (Fin n) lam * J₁' := by
    rw [← (Units.ext hlam₀ : J₂ * J₁'⁻¹ = GeneralLinearGroup.scalar (Fin n) lam)]; group
  have hχ1 : χ = 1 := MonoidHom.ext fun x ↦ odd_eq_one_of_sq_and_pow hodd (by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg1 := DFunLike.congr_fun hρ₂_eq (θ g); have hg2 := DFunLike.congr_fun hρ₂_eq g
    rw [charTwist_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hg1 hg2
    have hR : ρ₂ (θ g) = GeneralLinearGroup.scalar (Fin n) (μ g) * J₁' *
        glInvTranspose (Fin n) K (ρ₂ g) * J₁'⁻¹ := by
      rw [hpol₂ g, hJ2, _root_.mul_inv_rev]
      have hs := GeneralLinearGroup.scalar_commute lam
        (J₁' * glInvTranspose (Fin n) K (ρ₂ g) * J₁'⁻¹)
      rw [show GeneralLinearGroup.scalar (Fin n) (μ g) * (GeneralLinearGroup.scalar (Fin n) lam *
        J₁') * glInvTranspose (Fin n) K (ρ₂ g) * (J₁'⁻¹ * (GeneralLinearGroup.scalar (Fin n) lam)⁻¹)
          = GeneralLinearGroup.scalar (Fin n) (μ g) * (GeneralLinearGroup.scalar (Fin n) lam *
            (J₁' * glInvTranspose (Fin n) K (ρ₂ g) * J₁'⁻¹)) *
            (GeneralLinearGroup.scalar (Fin n) lam)⁻¹ by group, hs]; group
    have htw := gl_pol_twist_rhs (χ (QuotientGroup.mk g)) (μ g) J₁' (ρ₁' g); rw [← hg2] at htw
    have hL : GeneralLinearGroup.scalar (Fin n) (χ (QuotientGroup.mk g) ^ 2) *
        (GeneralLinearGroup.scalar (Fin n) (μ g) * J₁' * glInvTranspose (Fin n) K (ρ₂ g) * J₁'⁻¹) =
        ρ₂ (θ g) := by
      rw [pow_two, htw, ← mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel, mul_one,
        hg1, hθ_triv g, hpol₁' g]
    rw [hR] at hL; exact scalar_mul_eq_self hL) (hom_pow_apply_eq_one hχpow x)
  rw [hχconj, hχ1]; exact MonoidHom.ext fun g ↦ by
    rw [conjGlRep_apply, conjGlRep_apply, charTwist_apply]; simp
end PolarizedCyclicDescent

/-! ### 3. Iterated Solvable-Tower Descent and Frobenius / Chenevier Law Invariance -/

section SolvableCyclicTowerSection
/-- A finite **subnormal cyclic prime-degree tower**
$H_0 \trianglelefteq H_1 \trianglelefteq \dots \trianglelefteq H_m = G$ with prime step degrees
$q_i = [H_{i+1} : H_i]$. -/
structure SolvableCyclicTower (G : Type*) [Group G] where
  /-- Length $m$ of the subnormal chain. -/
  length : ℕ
  /-- Subgroups $H_0 \le H_1 \le \dots \le H_m$ of $G$. -/
  step : Fin (length + 1) → Subgroup G
  /-- Top subgroup $H_m = \top$. -/
  top_eq : step (Fin.last length) = ⊤
  /-- Inclusion $H_i \le H_{i+1}$. -/
  mono : ∀ i : Fin length, step i.castSucc ≤ step i.succ
  /-- Normality of $H_i$ in $H_{i+1}$. -/
  normal : ∀ i : Fin length, ((step i.castSucc).subgroupOf (step i.succ)).Normal
  /-- Prime step degree $q_i = [H_{i+1} : H_i]$. -/
  primeDeg : Fin length → ℕ
  /-- Primality of every step degree $q_i$. -/
  primeDeg_prime : ∀ i : Fin length, Nat.Prime (primeDeg i)
  /-- Exact relative index $[H_{i+1} : H_i] = q_i$. -/
  index_eq : ∀ i : Fin length, ((step i.castSucc).subgroupOf (step i.succ)).index = primeDeg i

namespace SolvableCyclicTower
variable {G : Type*} [Group G] (T : SolvableCyclicTower G)
/-- Bottom subgroup $H_0$ of the solvable tower `T`. -/
@[expose] def bottom : Subgroup G := T.step 0
/-- Total degree $\prod_{i=0}^{m-1} q_i$ of the solvable tower `T`. -/
@[expose] def totalDegree : ℕ := ∏ i : Fin T.length, T.primeDeg i
private def tailProd (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin T.length ↦ T.length - k ≤ i.1), T.primeDeg i
private lemma tailProd_succ {k : ℕ} (hk : k + 1 ≤ T.length) :
    T.tailProd (k + 1) = T.primeDeg ⟨T.length - (k + 1), by omega⟩ * T.tailProd k := by
  let j : Fin T.length := ⟨T.length - (k + 1), by omega⟩
  have hf : Finset.univ.filter (fun i : Fin T.length ↦ T.length - (k + 1) ≤ i.1) =
      insert j (Finset.univ.filter fun i : Fin T.length ↦ T.length - k ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j]; omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin T.length ↦ T.length - k ≤ i.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
  rw [tailProd, hf, Finset.prod_insert hnot]; rfl
private lemma tailProd_full : T.tailProd T.length = T.totalDegree := by
  rw [tailProd, Finset.filter_eq_self.mpr (fun i _ ↦ by omega)]; rfl
/-- Monotonicity `T.step i ≤ T.step j` whenever `i ≤ j`. -/
theorem step_mono {i j : Fin (T.length + 1)} (hij : i ≤ j) : T.step i ≤ T.step j := by
  obtain ⟨a, ha⟩ := i; obtain ⟨b, hb⟩ := j; change a ≤ b at hij
  induction b with
  | zero =>
    exact (show (⟨a, ha⟩ : Fin _) = ⟨0, hb⟩ from Fin.ext (Nat.eq_zero_of_le_zero hij)) ▸ le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt)).trans (T.mono ⟨b, by omega⟩)
/-- The bottom subgroup `T.bottom` is contained in every step `T.step i`. -/
theorem bottom_le_step (i : Fin (T.length + 1)) : T.bottom ≤ T.step i := T.step_mono (Fin.zero_le i)
/-- The total degree `T.totalDegree` is strictly positive. -/
theorem totalDegree_pos : 0 < T.totalDegree := Finset.prod_pos fun i _ ↦ (T.primeDeg_prime i).pos
/-- Existence of a cyclic coset generator `γ : T.step i.succ` at every prime-degree step `i`. -/
theorem exists_step_cyclicQuotientGen (i : Fin T.length) : let _ := T.normal i
    ∃ γ : T.step i.succ,
      IsCyclicQuotientGen ((T.step i.castSucc).subgroupOf (T.step i.succ)) (T.primeDeg i) γ := by
  intro
  have hne : ¬ ∀ x : T.step i.succ, x ∈ (T.step i.castSucc).subgroupOf (T.step i.succ) := fun h ↦
    (T.primeDeg_prime i).ne_one <| by
      have h1 := T.index_eq i
      rw [show (T.step i.castSucc).subgroupOf (T.step i.succ) = ⊤ from
        eq_top_iff.mpr fun x _ ↦ h x, Subgroup.index_top] at h1; exact h1.symm
  push Not at hne; obtain ⟨γ, hγ⟩ := hne
  exact ⟨γ, isCyclicQuotientGen_of_prime_index_of_notMem (T.primeDeg_prime i) (T.index_eq i) hγ⟩
/-- The exact subgroup index `[G : T.bottom]` equals `T.totalDegree`. -/
theorem index_bottom_eq_totalDegree : T.bottom.index = T.totalDegree := by
  suffices h : ∀ k (hk : k ≤ T.length), (T.step ⟨T.length - k, by omega⟩).index = T.tailProd k by
    have hf := h T.length le_rfl
    rwa [show (⟨T.length - T.length, by omega⟩ : Fin (T.length + 1)) = 0 from
      Fin.ext (Nat.sub_self _), T.tailProd_full] at hf
  intro k; induction k with
  | zero => intro _; rw [tailProd, Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by omega),
      Finset.prod_empty, show (⟨T.length - 0, by omega⟩ : Fin (T.length + 1)) = Fin.last _ from
      Fin.ext (by simp), T.top_eq, Subgroup.index_top]
  | succ k ih =>
    intro hk; let j : Fin T.length := ⟨T.length - (k + 1), by omega⟩; have hprev := ih (by omega)
    rw [show (⟨T.length - k, by omega⟩ : Fin (T.length + 1)) = j.succ from
      Fin.ext (by dsimp [j]; omega)] at hprev
    have hrel : (T.step j.castSucc).relIndex (T.step j.succ) = T.primeDeg j := T.index_eq j
    rw [show (⟨T.length - (k + 1), by omega⟩ : Fin (T.length + 1)) = j.castSucc from Fin.ext rfl,
      ← Subgroup.relIndex_mul_index (T.mono j), hrel, hprev, T.tailProd_succ hk]
/-- For every `g : G`, raising `g` to `T.totalDegree` lands inside `T.bottom`. -/
theorem pow_totalDegree_mem_bottom (g : G) : g ^ T.totalDegree ∈ T.bottom := by
  suffices h : ∀ k (hk : k ≤ T.length), g ^ T.tailProd k ∈ T.step ⟨T.length - k, by omega⟩ by
    have hf := h T.length le_rfl
    rwa [show (⟨T.length - T.length, by omega⟩ : Fin (T.length + 1)) = 0 from
      Fin.ext (Nat.sub_self _), T.tailProd_full] at hf
  intro k; induction k with
  | zero => intro _; rw [show (⟨T.length - 0, by omega⟩ : Fin (T.length + 1)) = Fin.last _ from
      Fin.ext (by simp), T.top_eq]; trivial
  | succ k ih =>
    intro hk; let j : Fin T.length := ⟨T.length - (k + 1), by omega⟩; have hprev := ih (by omega)
    rw [show (⟨T.length - k, by omega⟩ : Fin (T.length + 1)) = j.succ from
      Fin.ext (by dsimp [j]; omega)] at hprev
    rw [T.tailProd_succ hk, mul_comm, pow_mul,
      show (⟨T.length - (k + 1), by omega⟩ : Fin (T.length + 1)) = j.castSucc from Fin.ext rfl]
    have _ := T.normal j; obtain ⟨γ, hcyc⟩ := T.exists_step_cyclicQuotientGen j
    obtain ⟨r, hr⟩ := hcyc.2.2 (QuotientGroup.mk (⟨_, hprev⟩ : T.step j.succ))
    have hγq : (QuotientGroup.mk γ :
        T.step j.succ ⧸ (T.step j.castSucc).subgroupOf (T.step j.succ)) ^ T.primeDeg j = 1 := by
      rw [← hcyc.2.1, pow_orderOf_eq_one]
    have hp : (QuotientGroup.mk (⟨_, hprev⟩ : T.step j.succ) :
        T.step j.succ ⧸ (T.step j.castSucc).subgroupOf (T.step j.succ)) ^ T.primeDeg j = 1 := by
      rw [hr, ← pow_mul, mul_comm, pow_mul, hγq, one_pow]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hp; exact hp
/-- **Solvable-Tower Unramified Frobenius Power Compatibility**: connects `SolvableCyclicTower`
to `SolvableBaseChange.padic_frobenius_pow_charpolyRev_and_trace_of_satake` at split and inert
places via `frob_v ^ T.totalDegree ∈ T.bottom`. -/
theorem frobenius_pow_satake_compat (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X], P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (ρ : G →* GL (Fin n) (PadicAlgCl ℓ)) (frob_v : G)
    (hchar : (glRepresentation ρ frob_v).projectiveCharpolyRev =
      (satakeRationalPoly i_inf β).map j) :
    (glRepresentation (ρ.comp T.bottom.subtype)
        ⟨frob_v ^ T.totalDegree, T.pow_totalDegree_mem_bottom frob_v⟩).projectiveCharpolyRev =
        (satakeRationalPoly i_inf (fun k ↦ β k ^ T.totalDegree)).map j ∧
      Matrix.trace (ρ.comp T.bottom.subtype
          ⟨frob_v ^ T.totalDegree, T.pow_totalDegree_mem_bottom frob_v⟩).val =
        j (satakeRationalTrace i_inf (fun k ↦ β k ^ T.totalDegree)) ∧
      (∀ hsplit : frob_v ∈ T.bottom,
        (glRepresentation (ρ.comp T.bottom.subtype) ⟨frob_v, hsplit⟩).projectiveCharpolyRev =
          (satakeRationalPoly i_inf β).map j) := by
  have hpow := padic_frobenius_pow_charpolyRev_and_trace_of_satake ℓ i_inf j hβ ρ frob_v
    T.totalDegree hchar
  refine ⟨?_, hpow.2, fun _ ↦ ?_⟩
  · have h1 := hpow.1; rw [projectiveCharpolyRev_glRepresentation] at h1 ⊢; exact h1
  · rw [projectiveCharpolyRev_glRepresentation] at hchar ⊢; exact hchar
/-- **Iterated Odd-Degree Polarized `ContinuousCharPolyLaw` Descent**: across a $\theta$-stable
odd-prime tower $H_0 \trianglelefteq \dots \trianglelefteq H_m = G$ with $\theta$ trivial on every
$H_{i+1} / H_i$, two continuous $\theta$-polarized representations with the same multiplier $\mu$,
scalar centralizer on $H_0$, and conjugacy on $H_0$ are globally conjugate with identical laws. -/
theorem oddPolarized_charPolyLaw_descent {K : Type*} [Field K] [TopologicalSpace G]
    [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ} [NeZero n] (θ : G ≃* G)
    (hodd : ∀ i : Fin T.length, Odd (T.primeDeg i))
    (hθ_stab : ∀ (i : Fin (T.length + 1)) (g : G), θ g ∈ T.step i ↔ g ∈ T.step i)
    (hθ_triv : ∀ (i : Fin T.length) (x : T.step i.succ), θ x.1 * x.1⁻¹ ∈ T.step i.castSucc)
    (μ : G →* Kˣ) {ρ₁ ρ₂ : G →* GL (Fin n) K} {J₁ J₂ : GL (Fin n) K}
    (hcont₁ : Continuous fun g : G ↦ (ρ₁ g).val) (hcont₂ : Continuous fun g : G ↦ (ρ₂ g).val)
    (P : GL (Fin n) K) (hscal : HasScalarCentralizer (ρ₁.comp T.bottom.subtype))
    (hconj0 : ∀ h : T.bottom, P * ρ₁ h.1 * P⁻¹ = ρ₂ h.1)
    (hpol₁ : ∀ g : G, ρ₁ (θ g) =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J₁ * glInvTranspose (Fin n) K (ρ₁ g) * J₁⁻¹)
    (hpol₂ : ∀ g : G, ρ₂ (θ g) =
      GeneralLinearGroup.scalar (Fin n) (μ g) * J₂ * glInvTranspose (Fin n) K (ρ₂ g) * J₂⁻¹) :
    ρ₂ = conjGlRep P ρ₁ ∧
      ContinuousCharPolyLaw.ofGLRep ρ₂ hcont₂ = ContinuousCharPolyLaw.ofGLRep ρ₁ hcont₁ := by
  have hind : ∀ k (hk : k < T.length + 1) (h : T.step ⟨k, hk⟩), P * ρ₁ h.1 * P⁻¹ = ρ₂ h.1 := by
    intro k; induction k with
    | zero => intro _ h; exact hconj0 h
    | succ k ih =>
      intro hk; let i : Fin T.length := ⟨k, by omega⟩; have _ := T.normal i
      obtain ⟨γ, hcyc⟩ := T.exists_step_cyclicQuotientGen i
      let θi : T.step i.succ ≃* T.step i.succ :=
        { toFun := fun x ↦ ⟨θ x.1, (hθ_stab i.succ x.1).mpr x.2⟩
          invFun := fun x ↦ ⟨θ.symm x.1, (hθ_stab i.succ _).mp (by
            rw [θ.apply_symm_apply]; exact x.2)⟩
          left_inv := fun x ↦ Subtype.ext (θ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (θ.apply_symm_apply x.1)
          map_mul' := fun x y ↦ Subtype.ext (map_mul θ x.1 y.1) }
      have hscal_i : HasScalarCentralizer ((ρ₁.comp (T.step i.succ).subtype).comp
          ((T.step i.castSucc).subgroupOf (T.step i.succ)).subtype) :=
        hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp hscal X fun h ↦
          hX ⟨⟨h.1, T.bottom_le_step i.succ h.2⟩, T.bottom_le_step i.castSucc h.2⟩
      exact fun x ↦ (DFunLike.congr_fun (cyclicCharTwist_eq_one_of_polarized_odd_aut
        (ρ₁ := ρ₁.comp (T.step i.succ).subtype) (ρ₂ := ρ₂.comp (T.step i.succ).subtype)
        θi hcyc (hodd i) (fun h ↦ (hθ_stab i.castSucc h.1.1).mpr h.2) (hθ_triv i γ)
        (μ.comp (T.step i.succ).subtype) P hscal_i
        (fun h ↦ ih (by omega) ⟨h.1.1, h.2⟩) (fun y ↦ hpol₁ y.1) (fun y ↦ hpol₂ y.1)) x).symm
  have hconjG : ρ₂ = conjGlRep P ρ₁ := MonoidHom.ext fun g ↦ (hind T.length (Nat.lt_succ_self _)
    ⟨g, by change g ∈ T.step (Fin.last T.length); rw [T.top_eq]; trivial⟩).symm
  exact ⟨hconjG, ContinuousCharPolyLaw.ext fun g ↦ charpolyRev_eq_of_conjGlRep P hconjG g⟩
end SolvableCyclicTower
end SolvableCyclicTowerSection

/-! ### 4. Taylor--Wiles--Kisin Patching Support, Component-Propagation, and Synthesis -/

section PatchingSupportAndPropagation
/-- For a finitely generated $R$-module $M$ and prime $\mathfrak{q} \triangleleft R$,
$M_{\mathfrak{q}}$ is nontrivial iff $\mathrm{ann}_R(M) \subseteq \mathfrak{q}$. -/
theorem localizedModule_nontrivial_iff_annihilator_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (q : Ideal R) [q.IsPrime] :
    Nontrivial (LocalizedModule q.primeCompl M) ↔ Module.annihilator R M ≤ q := by
  refine ⟨fun ⟨x, y, hxy⟩ a ha ↦ by_contra fun haq ↦ hxy ?_, fun hann ↦ by_contra fun hnot ↦ ?_⟩
  · have h0 : ∀ z : LocalizedModule q.primeCompl M, z = 0 := LocalizedModule.induction_on fun m _ ↦
      by rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]; exact ⟨⟨a, haq⟩, by
        simp only [one_smul, smul_zero]; exact Module.mem_annihilator.mp ha m⟩
    exact (h0 x).trans (h0 y).symm
  · have _ := not_nontrivial_iff_subsingleton.mp hnot
    obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite R M›
    have hkill : ∀ m : s, ∃ u : q.primeCompl, u.1 • m.1 = 0 := fun m ↦ by
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (Subsingleton.elim
        (LocalizedModule.mk m.1 (1 : q.primeCompl)) (LocalizedModule.mk 0 1))
      exact ⟨u, by simpa [Submonoid.smul_def] using hu⟩
    choose u hu using hkill; let U : q.primeCompl := ∏ m : s, u m
    refine U.2 (hann (Module.mem_annihilator.mpr fun m ↦ Submodule.span_induction (fun x hx ↦ ?_)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_comm, hx, smul_zero]) (hs.symm ▸ Submodule.mem_top : m ∈ _)))
    obtain ⟨c, hc⟩ : (u ⟨x, hx⟩).1 ∣ U.1 := by
      simpa [U] using Finset.dvd_prod_of_mem (fun k : s ↦ (u k).1) (Finset.mem_univ ⟨x, hx⟩)
    rw [hc, mul_comm, mul_smul, hu ⟨x, hx⟩, smul_zero]
/-- An ideal $I \triangleleft R$ cuts out a **union of irreducible components** of
$\mathrm{Spec}\,R$ when `I.minimalPrimes ⊆ minimalPrimes R`. -/
@[expose] def IsUnionOfIrredComponents {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  I.minimalPrimes ⊆ minimalPrimes R
/-- Pointwise prime characterization of `IsUnionOfIrredComponents I`. -/
theorem isUnionOfIrredComponents_iff_exists_minimalPrime {R : Type*} [CommRing R] (I : Ideal R) :
    IsUnionOfIrredComponents I ↔
      ∀ q : Ideal R, q.IsPrime → I ≤ q → ∃ p ∈ minimalPrimes R, I ≤ p ∧ p ≤ q :=
  ⟨fun hU q _ hIq ↦ let ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := q) hIq
    ⟨p, hU hp, hp.1.2, hpq⟩,
   fun h q hq ↦ let ⟨_, hp, hIp, hpq⟩ := h q hq.1.1 hq.1.2
    (le_antisymm hpq (hq.2 ⟨hp.1.1, hIp⟩ hpq)) ▸ hp⟩
/-- Any ideal contained in `nilradical R` cuts out a union of irreducible components. -/
theorem isUnionOfIrredComponents_of_le_nilradical {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ nilradical R) : IsUnionOfIrredComponents I :=
  (isUnionOfIrredComponents_iff_exists_minimalPrime I).mpr fun q _ _ ↦
    let ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := q) bot_le
    ⟨p, hp, fun _ hx ↦ let ⟨k, hk⟩ := mem_nilradical.mp (hI hx)
      hp.1.1.mem_of_pow_mem k (hk.symm ▸ p.zero_mem), hpq⟩
/-- **Patched Automorphic Support Interface (Taylor 2008 / Kisin 2009 / BLGGT Thm. 2.1)**:
surjective patching presentation $\pi_0 : R_\infty \twoheadrightarrow R_0$, Galois-to-Hecke
surjection $\varphi_0 : R_0 \twoheadrightarrow \mathbb{T}_0$ onto a reduced Hecke algebra, finitely
generated patched module $M_\infty$ with injective equivariant coinvariant map into a faithful
$\mathbb{T}_0$-module $M_0$, and `IsUnionOfIrredComponents (Module.annihilator R_inf M_inf)`. -/
structure PatchedAutomorphicSupport (O : Type*) [CommRing O] (R_inf R₀ T₀ M_inf M₀ : Type*)
    [CommRing R_inf] [Algebra O R_inf] [CommRing R₀] [Algebra O R₀] [CommRing T₀] [Algebra O T₀]
    [AddCommGroup M_inf] [Module R_inf M_inf] [AddCommGroup M₀] [Module T₀ M₀] where
  /-- Finite generation of $M_\infty$ over $R_\infty$. -/
  finite_M_inf : Module.Finite R_inf M_inf
  /-- Reducedness of $\mathbb{T}_0$. -/
  reduced_T₀ : IsReduced T₀
  /-- Faithfulness of $M_0$ over $\mathbb{T}_0$. -/
  faithful_M₀ : FaithfulSMul T₀ M₀
  /-- Surjective patching specialization $\pi_0 : R_\infty \twoheadrightarrow R_0$. -/
  π₀ : R_inf →ₐ[O] R₀
  /-- Surjectivity of $\pi_0$. -/
  π₀_surjective : Function.Surjective π₀
  /-- Surjective Galois-to-Hecke map $\varphi_0 : R_0 \twoheadrightarrow \mathbb{T}_0$. -/
  φ₀ : R₀ →ₐ[O] T₀
  /-- Surjectivity of $\varphi_0$. -/
  φ₀_surjective : Function.Surjective φ₀
  /-- Coinvariant embedding $M_\infty / \ker(\pi_0) M_\infty \hookrightarrow M_0$. -/
  coinvHom : (M_inf ⧸ (RingHom.ker π₀.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₀
  /-- Injectivity of `coinvHom`. -/
  coinvHom_injective : Function.Injective coinvHom
  /-- Hecke equivariance of `coinvHom` along $\varphi_0 \circ \pi_0$. -/
  coinvHom_intertwine : ∀ (x : R_inf) (m : M_inf),
    coinvHom (Submodule.Quotient.mk (x • m)) = φ₀ (π₀ x) • coinvHom (Submodule.Quotient.mk m)
  /-- Full-depth patching: $\mathrm{Supp}(M_\infty)$ is a union of irreducible components. -/
  support_union_irred : IsUnionOfIrredComponents (Module.annihilator R_inf M_inf)
/-- A single unibranch irreducible-component step on $\mathrm{Spec}\,R$. -/
@[expose] def UnibranchStep {R L : Type*} [CommRing R] [Field L] (φ₁ φ₂ : R →+* L) : Prop :=
  (∃! p : Ideal R, p ∈ minimalPrimes R ∧ p ≤ RingHom.ker φ₁) ∧ SameIrredComponent φ₁ φ₂
/-- Finite unibranch irreducible-component chain connecting $\varphi_1$ to $\varphi_2$. -/
@[expose] def UnibranchComponentChain {R L : Type*} [CommRing R] [Field L]
    (φ₁ φ₂ : R →+* L) : Prop := Relation.ReflTransGen UnibranchStep φ₁ φ₂

namespace PatchedAutomorphicSupport
section General
variable {O R_inf R₀ T₀ M_inf M₀ L : Type*} [CommRing O] [CommRing R_inf] [Algebra O R_inf]
  [CommRing R₀] [Algebra O R₀] [CommRing T₀] [Algebra O T₀]
  [AddCommGroup M_inf] [Module R_inf M_inf] [AddCommGroup M₀] [Module T₀ M₀]
  [Field L] [Algebra O L]
/-- Canonical construction of `PatchedAutomorphicSupport` from a `DiamondPatchingModule`. -/
def ofDiamondPatchingModule {q : ℕ} [Module (MvPowerSeries (Fin q) O) M_inf] [IsReduced T₀]
    (D : DiamondPatchingModule O q R_inf R₀ T₀ M_inf M₀)
    (hsupp : IsUnionOfIrredComponents (Module.annihilator R_inf M_inf)) :
    PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀ where
  finite_M_inf := D.moduleFinite_R_inf; reduced_T₀ := inferInstance; faithful_M₀ := D.faithful_M₀
  π₀ := D.π₀; π₀_surjective := D.π₀_surjective; φ₀ := D.φ₀; φ₀_surjective := D.φ₀_surjective
  coinvHom := D.coinvHom; coinvHom_injective := D.coinvHom_injective
  coinvHom_intertwine := D.coinvHom_intertwine; support_union_irred := hsupp
/-- Membership of `x : R₀ →ₐ[O] L` in $\mathrm{Supp}(M_\infty)$ (`ann M_inf ≤ ker (x ∘ π₀)`). -/
@[expose] def InSupport (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀)
    (x : R₀ →ₐ[O] L) : Prop := Module.annihilator R_inf M_inf ≤ RingHom.ker (x.comp S.π₀).toRingHom
/-- `S.InSupport x` iff $(M_\infty)_{\ker(x \circ \pi_0)}$ is nontrivial. -/
theorem inSupport_iff_localizedModule_nontrivial
    (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀) (x : R₀ →ₐ[O] L) :
    S.InSupport x ↔ Nontrivial (LocalizedModule
      (@Ideal.primeCompl R_inf _ (RingHom.ker (x.comp S.π₀).toRingHom) (RingHom.ker_isPrime _))
      M_inf) :=
  (@localizedModule_nontrivial_iff_annihilator_le R_inf M_inf _ _ _ S.finite_M_inf _
    (RingHom.ker_isPrime _)).symm
/-- **Cayley--Hamilton Kernel Descent**: `ker φ₀ ≤ ker x` for every `x` in `S.InSupport`. -/
theorem ker_φ₀_le_ker_of_inSupport (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀)
    {x : R₀ →ₐ[O] L} (hx : S.InSupport x) :
    RingHom.ker S.φ₀.toRingHom ≤ RingHom.ker x.toRingHom := by
  have _ := S.finite_M_inf; intro r hr; obtain ⟨z, rfl⟩ := S.π₀_surjective r
  obtain ⟨k, a, ha_ann, haz⟩ := Module.exists_mem_annihilator_and_sub_pow_mem
    (RingHom.ker S.π₀.toRingHom) fun m : M_inf ↦ (Submodule.Quotient.mk_eq_zero _).mp <|
      S.coinvHom_injective (by
        rw [S.coinvHom_intertwine z m, show S.φ₀ (S.π₀ z) = 0 from hr, zero_smul, map_zero])
  have hπeq : S.π₀ a = (S.π₀ z) ^ k := sub_eq_zero.mp (by simpa [map_sub, map_pow] using haz)
  exact eq_zero_of_pow_eq_zero (n := k) (by rw [← map_pow, ← hπeq]; exact hx ha_ann)
/-- **Hecke Eigensystem Specialization**: every `x` in `S.InSupport` factors uniquely through
`θ : T₀ →ₐ[O] L` with `θ.comp S.φ₀ = x`. -/
theorem existsUnique_heckeSpec_of_inSupport (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀)
    {x : R₀ →ₐ[O] L} (hx : S.InSupport x) : ∃! θ : T₀ →ₐ[O] L, θ.comp S.φ₀ = x := by
  let eT := Ideal.quotientKerAlgEquivOfSurjective S.φ₀_surjective
  let xBar := Ideal.Quotient.liftₐ _ x fun _ hr ↦ S.ker_φ₀_le_ker_of_inSupport hx hr
  have hmk : ∀ r : R₀, eT.symm (S.φ₀ r) = Ideal.Quotient.mk _ r := fun _ ↦ eT.symm_apply_eq.mpr rfl
  refine ⟨xBar.comp eT.symm.toAlgHom, AlgHom.ext fun r ↦ by
    change xBar (eT.symm (S.φ₀ r)) = x r; rw [hmk]; rfl, fun θ' hθ' ↦ AlgHom.ext fun t ↦ by
    obtain ⟨r, rfl⟩ := S.φ₀_surjective t; rw [show θ' (S.φ₀ r) = x r from AlgHom.congr_fun hθ' r]
    change _ = xBar (eT.symm (S.φ₀ r)); rw [hmk]; rfl⟩
/-- Specialization along `x = θ ∘ φ₀` maps Frobenius reversed characteristic polynomials from
`T₀[X]` to `L[X]` along `θ`. -/
theorem charpolyRev_hecke_specialization {G : Type*} [Group G] {n : ℕ}
    (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀) (ρ_univ : G →* GL (Fin n) R₀)
    {x : R₀ →ₐ[O] L} {θ : T₀ →ₐ[O] L} (hθ : θ.comp S.φ₀ = x) (g : G) (P_hecke : T₀[X])
    (hmatch : (ρ_univ g).val.charpolyRev.map S.φ₀.toRingHom = P_hecke) :
    (GeneralLinearGroup.map x.toRingHom (ρ_univ g)).val.charpolyRev = P_hecke.map θ.toRingHom := by
  change ((ρ_univ g).val.map x.toRingHom).charpolyRev = P_hecke.map θ.toRingHom
  rw [Matrix.charpolyRev_map, ← hmatch, Polynomial.map_map]
  congr 1; exact congrArg AlgHom.toRingHom hθ.symm
/-- **Component-Propagation Automorphy Transfer (Finite Chain)**: support propagates along any
`UnibranchComponentChain` on $\mathrm{Spec}\,R_\infty$. -/
theorem inSupport_of_unibranchComponentChain
    (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀) {x₀ x : R₀ →ₐ[O] L}
    (hx₀ : S.InSupport x₀)
    (hchain : UnibranchComponentChain (x₀.comp S.π₀).toRingHom (x.comp S.π₀).toRingHom) :
    S.InSupport x ∧ ∃! θ : T₀ →ₐ[O] L, θ.comp S.φ₀ = x := by
  have hs : ∀ {φ : R_inf →+* L}, UnibranchComponentChain (x₀.comp S.π₀).toRingHom φ →
      Module.annihilator R_inf M_inf ≤ RingHom.ker φ := fun hch ↦ by
    induction hch with
    | refl => exact hx₀
    | @tail φ₁ φ₂ _ hstep ih =>
      obtain ⟨_, hp₀, hann, hp₀1⟩ := (isUnionOfIrredComponents_iff_exists_minimalPrime _).mp
        S.support_union_irred _ (RingHom.ker_isPrime φ₁) ih
      obtain ⟨_, hp, hp1, hp2⟩ := hstep.2
      exact hann.trans (hstep.1.unique ⟨hp, hp1⟩ ⟨hp₀, hp₀1⟩ ▸ hp2)
  exact ⟨hs hchain, S.existsUnique_heckeSpec_of_inSupport (hs hchain)⟩
/-- **Component-Propagation Automorphy Transfer (Single Step, BLGGT Thm. 2.1)**: unibranch
`x₀ ∈ Supp(M_inf)` transfers support and unique Hecke specialization across `SameIrredComponent`. -/
theorem inSupport_of_sameIrredComponent_of_unibranch
    (S : PatchedAutomorphicSupport O R_inf R₀ T₀ M_inf M₀) {x₀ x : R₀ →ₐ[O] L}
    (hx₀ : S.InSupport x₀)
    (huniq : ∃! p : Ideal R_inf, p ∈ minimalPrimes R_inf ∧ p ≤ RingHom.ker (x₀.comp S.π₀).toRingHom)
    (hsame : SameIrredComponent (x₀.comp S.π₀).toRingHom (x.comp S.π₀).toRingHom) :
    S.InSupport x ∧ ∃! θ : T₀ →ₐ[O] L, θ.comp S.φ₀ = x :=
  S.inSupport_of_unibranchComponentChain hx₀ (Relation.ReflTransGen.single ⟨huniq, hsame⟩)
end General
/-- **`ConnectsToLift` and `IsPotentiallyDiagonalizable` Transfer Bridge** from a unibranch
supported potentially diagonalizable point `x₀` across `SameIrredComponent` on `Spec R_inf`. -/
theorem connectsToLift_and_potDiag_transfer {L : Type u} [Field L] {H : Type*} [Group H] {n : ℕ}
    {C₀ : LiftRepClass H L n} {C : SubgroupLiftClass H L n}
    (hres : ∀ (H' : Subgroup H) [H'.FiniteIndex] (R : Type u) [CommRing R] [Algebra L R]
      (τ : H →* GL (Fin n) R), C₀ R τ → C H' R (τ.comp H'.subtype))
    {R_inf R₀ T₀ M_inf M₀ : Type u} [CommRing R_inf] [Algebra L R_inf] [CommRing R₀] [Algebra L R₀]
    [CommRing T₀] [Algebra L T₀] [AddCommGroup M_inf] [Module R_inf M_inf] [AddCommGroup M₀]
    [Module T₀ M₀] (S : PatchedAutomorphicSupport L R_inf R₀ T₀ M_inf M₀)
    (ρ_inf : H →* GL (Fin n) R_inf) (ρ_univ : H →* GL (Fin n) R₀)
    (hlift : (GeneralLinearGroup.map S.π₀.toRingHom).comp ρ_inf = ρ_univ)
    (hC_inf : C₀ R_inf ρ_inf) {x₀ x : R₀ →ₐ[L] L} (hx₀ : S.InSupport x₀)
    (hC_x : C₀ L ((GeneralLinearGroup.map x.toRingHom).comp ρ_univ))
    (huniq : ∃! p : Ideal R_inf, p ∈ minimalPrimes R_inf ∧ p ≤ RingHom.ker (x₀.comp S.π₀).toRingHom)
    (hsame : SameIrredComponent (x₀.comp S.π₀).toRingHom (x.comp S.π₀).toRingHom)
    (hpot₀ : IsPotentiallyDiagonalizable C ((GeneralLinearGroup.map x₀.toRingHom).comp ρ_univ)) :
    S.InSupport x ∧ (∃! θ : T₀ →ₐ[L] L, θ.comp S.φ₀ = x) ∧
      ConnectsToLift C₀ ((GeneralLinearGroup.map x.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map x₀.toRingHom).comp ρ_univ) ∧
      IsPotentiallyDiagonalizable C ((GeneralLinearGroup.map x.toRingHom).comp ρ_univ) := by
  obtain ⟨hx, hθ⟩ := S.inSupport_of_sameIrredComponent_of_unibranch hx₀ huniq hsame
  have hc : ∀ y : R₀ →ₐ[L] L, (GeneralLinearGroup.map (y.comp S.π₀).toRingHom).comp ρ_inf =
      (GeneralLinearGroup.map y.toRingHom).comp ρ_univ := fun y ↦ by rw [← hlift]; ext σ i j; rfl
  have hconn : ConnectsToLift C₀ _ _ := Relation.ReflTransGen.single
    ⟨R_inf, inferInstance, inferInstance, ρ_inf, x.comp S.π₀, x₀.comp S.π₀, hC_inf,
      sameIrredComponent_symm hsame, hc x, hc x₀⟩
  exact ⟨hx, hθ, hconn, hpot₀.of_connectsToLift hres hC_x hconn⟩
end PatchedAutomorphicSupport

/-- **Master Synthesis (Solvable CM Base-Change + Patching + Satake & Polarized Chenevier
Descent)**: for a CM field $E$, finite Galois $E'/E$ with `T.bottom = galoisFixingSubgroup E'`,
and continuous $\rho : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ patched on the same
component as unibranch potentially diagonalizable $x_0$, transfers `InSupport`, Hecke Frobenius
specialization, `IsPotentiallyDiagonalizable`, Satake Frobenius power descent across `T`, cyclic
quotient Chenevier law descent, and (over odd CM-stable towers) global conjugacy, Chenevier law
equality, and CM Tate-twist polarization $\rho^c \cong \rho^\vee(m_{\mathrm{pol}})$. -/
theorem solvable_cm_tower_patching_satake_descent {E V : Type*} [Field E] [NumberField E]
    [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} [NeZero n] (m_pol : ℤ)
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (T : SolvableCyclicTower (Field.absoluteGaloisGroup E))
    (hbot : T.bottom = galoisFixingSubgroup E') {R_inf R₀ T₀ M_inf M₀ : Type}
    [CommRing R_inf] [Algebra (PadicAlgCl ℓ) R_inf] [CommRing R₀] [Algebra (PadicAlgCl ℓ) R₀]
    [CommRing T₀] [Algebra (PadicAlgCl ℓ) T₀] [AddCommGroup M_inf] [Module R_inf M_inf]
    [AddCommGroup M₀] [Module T₀ M₀]
    (S_pat : PatchedAutomorphicSupport (PadicAlgCl ℓ) R_inf R₀ T₀ M_inf M₀)
    (ρ_inf : galoisFixingSubgroup E' →* GL (Fin n) R_inf)
    (ρ_univ : galoisFixingSubgroup E' →* GL (Fin n) R₀)
    {C₀ : LiftRepClass (galoisFixingSubgroup E') (PadicAlgCl ℓ) n}
    {C_sub : SubgroupLiftClass (galoisFixingSubgroup E') (PadicAlgCl ℓ) n}
    (hres : ∀ (H' : Subgroup (galoisFixingSubgroup E')) [H'.FiniteIndex] (R : Type)
      [CommRing R] [Algebra (PadicAlgCl ℓ) R]
      (τ : galoisFixingSubgroup E' →* GL (Fin n) R), C₀ R τ → C_sub H' R (τ.comp H'.subtype))
    (hlift : (GeneralLinearGroup.map S_pat.π₀.toRingHom).comp ρ_inf = ρ_univ)
    (hC_inf : C₀ R_inf ρ_inf)
    (frob : V → galoisFixingSubgroup E') (P_hecke : V → T₀[X])
    (hhecke : ∀ v : V, (ρ_univ (frob v)).val.charpolyRev.map S_pat.φ₀.toRingHom = P_hecke v)
    {x₀ x : R₀ →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ} (hx₀ : S_pat.InSupport x₀)
    (hC_x : C₀ (PadicAlgCl ℓ) ((GeneralLinearGroup.map x.toRingHom).comp ρ_univ))
    (huniq : ∃! p, p ∈ minimalPrimes R_inf ∧ p ≤ RingHom.ker (x₀.comp S_pat.π₀).toRingHom)
    (hsame : SameIrredComponent (x₀.comp S_pat.π₀).toRingHom (x.comp S_pat.π₀).toRingHom)
    (hpot₀ : IsPotentiallyDiagonalizable C_sub ((GeneralLinearGroup.map x₀.toRingHom).comp ρ_univ))
    {ρ ρ_aut : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont : Continuous fun σ ↦ (ρ σ).val) (hcont_aut : Continuous fun σ ↦ (ρ_aut σ).val)
    (hspec : (GeneralLinearGroup.map x.toRingHom).comp ρ_univ =
      ρ.comp (galoisFixingSubgroup E').subtype)
    (hsemi :
      (glRepresentation (ρ.comp (galoisFixingSubgroup E').subtype)).IsSemisimpleRepresentation)
    (hsemi_aut :
      (glRepresentation (ρ_aut.comp (galoisFixingSubgroup E').subtype)).IsSemisimpleRepresentation)
    (hscal : HasScalarCentralizer (ρ_aut.comp (galoisFixingSubgroup E').subtype))
    {S_bad : Set (HeightOneSpectrum (𝓞 E))} (hS_bad : S_bad.Finite)
    (htr : ∀ g ∈ (galoisFixingSubgroup E' : Set _) ∩ arithFrobSet E S_bad,
      Matrix.trace (ρ_aut g).val = Matrix.trace (ρ g).val) :
    S_pat.InSupport x ∧ (∃! θ : T₀ →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ, θ.comp S_pat.φ₀ = x ∧
        ∀ v : V, (ρ (frob v).1).val.charpolyRev = (P_hecke v).map θ.toRingHom) ∧
      IsPotentiallyDiagonalizable C_sub (ρ.comp (galoisFixingSubgroup E').subtype) ∧
      (∀ (i_inf : AlgebraicClosure ℚ →+* ℂ) (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
        (β : Fin n → ℂ), (∃ P : (AlgebraicClosure ℚ)[X],
          P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) →
        ∀ frob_v : Field.absoluteGaloisGroup E,
          (glRepresentation ρ frob_v).projectiveCharpolyRev = (satakeRationalPoly i_inf β).map j →
          (glRepresentation (ρ.comp T.bottom.subtype)
            ⟨frob_v ^ T.totalDegree, T.pow_totalDegree_mem_bottom frob_v⟩).projectiveCharpolyRev =
            (satakeRationalPoly i_inf (fun k ↦ β k ^ T.totalDegree)).map j ∧
          Matrix.trace (ρ.comp T.bottom.subtype
            ⟨frob_v ^ T.totalDegree, T.pow_totalDegree_mem_bottom frob_v⟩).val =
            j (satakeRationalTrace i_inf (fun k ↦ β k ^ T.totalDegree))) ∧
      (let H := galoisFixingSubgroup E'
       ∀ [H.Normal] {q : ℕ} {γ : Field.absoluteGaloisGroup E}
         (hopen : IsOpen (H : Set (Field.absoluteGaloisGroup E))),
         IsCyclicQuotientGen H q γ → ∃ P : GL (Fin n) (PadicAlgCl ℓ),
         ∃! χ : (Field.absoluteGaloisGroup E ⧸ H) →* (PadicAlgCl ℓ)ˣ, χ ^ q = 1 ∧
           ρ = conjGlRep P (charTwistGLHom (χ.comp (QuotientGroup.mk' H)) ρ_aut) ∧
           ContinuousCharPolyLaw.ofGLRep ρ hcont = (ContinuousCharPolyLaw.ofGLRep ρ_aut
             hcont_aut).twist (χ.comp (QuotientGroup.mk' H))
             (continuous_comp_mk'_of_isOpen hopen χ)) ∧
      (let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
       let μℓ := TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol
       (∀ i : Fin T.length, Odd (T.primeDeg i)) →
       (∀ i g, cmEquiv g ∈ T.step i ↔ g ∈ T.step i) →
       (∀ (i : Fin T.length) (g : T.step i.succ), cmEquiv g.1 * g.1⁻¹ ∈ T.step i.castSucc) →
       (matrixToLinRep ρ).IsSemisimpleRepresentation → ∀ J J_aut : GL (Fin n) (PadicAlgCl ℓ),
         (∀ g, ρ (cmEquiv g) = GeneralLinearGroup.scalar (Fin n) (μℓ g) * J *
           glInvTranspose (Fin n) (PadicAlgCl ℓ) (ρ g) * J⁻¹) →
         (∀ g, ρ_aut (cmEquiv g) = GeneralLinearGroup.scalar (Fin n) (μℓ g) * J_aut *
           glInvTranspose (Fin n) (PadicAlgCl ℓ) (ρ_aut g) * J_aut⁻¹) →
         (∃ P, ρ = conjGlRep P ρ_aut) ∧ ContinuousCharPolyLaw.ofGLRep ρ hcont =
           ContinuousCharPolyLaw.ofGLRep ρ_aut hcont_aut ∧ Nonempty ((matrixToLinRep
           (ρ.comp cmEquiv.toMonoidHom)).Equiv (Representation.tateTwist ℓ m_pol
             (matrixToLinRep ρ).dual))) := by
  obtain ⟨hx, ⟨θ, hθeq, hθuniq⟩, _, hpot⟩ :=
    S_pat.connectsToLift_and_potDiag_transfer hres ρ_inf ρ_univ hlift hC_inf hx₀ hC_x huniq
      hsame hpot₀
  rw [hspec] at hpot
  obtain ⟨P, hP⟩ := exists_conj_gl_on_fixingSubgroup_of_semisimple E' ℓ hS_bad hcont_aut hcont
    hsemi_aut hsemi htr
  refine ⟨hx, ⟨θ, ⟨hθeq, fun v ↦ by
    have hf := S_pat.charpolyRev_hecke_specialization ρ_univ hθeq (frob v) (P_hecke v) (hhecke v)
    rwa [show GeneralLinearGroup.map x.toRingHom (ρ_univ (frob v)) = ρ (frob v).1 from
      DFunLike.congr_fun hspec (frob v)] at hf⟩, fun θ' ⟨hθ', _⟩ ↦ hθuniq θ' hθ'⟩, hpot,
    fun i_inf j β hβ frob_v hchar ↦
      ⟨(T.frobenius_pow_satake_compat ℓ i_inf j hβ ρ frob_v hchar).1,
       (T.frobenius_pow_satake_compat ℓ i_inf j hβ ρ frob_v hchar).2.1⟩,
    fun hopen hcyc ↦ ⟨P, continuousCharPolyLaw_eq_twist_of_conj_on_normal hopen hcyc
      hcont_aut hcont P hscal hP⟩,
    fun hodd hcm_stab hcm_triv hssG J J_aut hpol hpol_aut ↦ ?_⟩
  let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
  let μℓ := TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol
  have hscal_bot : HasScalarCentralizer (ρ_aut.comp T.bottom.subtype) :=
    hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp hscal X fun h ↦
      hX ⟨h.1, hbot.symm ▸ h.2⟩
  obtain ⟨hconjG, hlawG⟩ := T.oddPolarized_charPolyLaw_descent cmEquiv hodd hcm_stab hcm_triv μℓ
    hcont_aut hcont P hscal_bot (fun h ↦ hP ⟨h.1, hbot ▸ h.2⟩) hpol_aut hpol
  have hpol_law : (ContinuousCharPolyLaw.ofGLRep ρ hcont).IsPolarized cmEquiv.toMonoidHom
      cmEquiv.continuous μℓ (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ)
        (continuous_padicInt_to_padicAlgCl ℓ) m_pol) := ContinuousCharPolyLaw.ext fun g ↦ by
    change (ρ (cmEquiv g)).val.charpolyRev = ((ρ g⁻¹).val.charpolyRev).comp (C (μℓ g).val * X)
    rw [hpol g, map_inv, charpolyRev_polarized_eq]
  exact ⟨⟨P, hconjG⟩, hlawG, (isPolarized_ofGLRep_tateTwist_iff ℓ m_pol hcont hssG).mp hpol_law⟩
end PatchingSupportAndPropagation

/-! ### 5. Concrete Non-Vacuous Examples and Sharpness Counterexamples -/

section ConcreteExamplesAndSharpness

section TwoAxisRing
variable (K : Type*) [Field K]
/-- Ideal $(X Y) \triangleleft K[X, Y]$ cutting out the union of the two coordinate axes. -/
@[expose] noncomputable def twoAxisIdeal : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) * MvPolynomial.X 1}
/-- The $2$-component coordinate ring $K[X, Y] / (X Y)$. -/
abbrev twoAxisRing : Type _ := MvPolynomial (Fin 2) K ⧸ twoAxisIdeal K
/-- Coordinate generator $\bar X \in K[X, Y] / (X Y)$. -/
@[expose] noncomputable def axisX : twoAxisRing K :=
  Ideal.Quotient.mk (twoAxisIdeal K) (MvPolynomial.X 0)
/-- Coordinate generator $\bar Y \in K[X, Y] / (X Y)$. -/
@[expose] noncomputable def axisY : twoAxisRing K :=
  Ideal.Quotient.mk (twoAxisIdeal K) (MvPolynomial.X 1)
/-- The relation $\bar X \cdot \bar Y = 0$ in `twoAxisRing K`. -/
@[simp] theorem axisX_mul_axisY : axisX K * axisY K = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
/-- Prime ideal $(\bar X)$ defining $V(X) \subset \mathrm{Spec}(K[X, Y]/(X Y))$. -/
@[expose] noncomputable def axisPrimeX : Ideal (twoAxisRing K) := Ideal.span {axisX K}
/-- Prime ideal $(\bar Y)$ defining $V(Y) \subset \mathrm{Spec}(K[X, Y]/(X Y))$. -/
@[expose] noncomputable def axisPrimeY : Ideal (twoAxisRing K) := Ideal.span {axisY K}
/-- Point evaluation `twoAxisRing K →ₐ[K] K` at $(a, b) \in K^2$ with $a b = 0$. -/
@[expose] noncomputable def twoAxisEval (a b : K) (hab : a * b = 0) : twoAxisRing K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (twoAxisIdeal K) (MvPolynomial.aeval ![a, b]) fun _ hf ↦ by
    rw [twoAxisIdeal, Ideal.mem_span_singleton] at hf; obtain ⟨g, rfl⟩ := hf; simp [hab]
private noncomputable def twoAxisProj (v : Fin 2 → Polynomial K) (hv : v 0 * v 1 = 0) :
    twoAxisRing K →ₐ[K] Polynomial K :=
  Ideal.Quotient.liftₐ (twoAxisIdeal K) (MvPolynomial.aeval v) fun _ hf ↦ by
    rw [twoAxisIdeal, Ideal.mem_span_singleton] at hf; obtain ⟨g, rfl⟩ := hf; simp [hv]
private lemma ker_twoAxisProj (i j : Fin 2) (hij : i ≠ j) (v : Fin 2 → Polynomial K)
    (hv : v 0 * v 1 = 0) (hvi : v i = Polynomial.X) (hvj : v j = 0) :
    RingHom.ker (twoAxisProj K v hv).toRingHom =
      Ideal.span {Ideal.Quotient.mk (twoAxisIdeal K) (MvPolynomial.X j)} := by
  let ι : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X i)
  have hdec : ∀ f : MvPolynomial (Fin 2) K, ∃ p q, f = ι p + MvPolynomial.X j * q := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, 0, by simp [ι]⟩
    | add _ _ h₁ h₂ => obtain ⟨p₁, q₁, rfl⟩ := h₁; obtain ⟨p₂, q₂, rfl⟩ := h₂; exact
        ⟨p₁ + p₂, q₁ + q₂, by rw [map_add]; ring⟩
    | mul_X _ k hf =>
      obtain ⟨p, q, rfl⟩ := hf
      rcases (by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all : k = i ∨ k = j) with
        rfl | rfl
      · exact ⟨p * Polynomial.X, q * MvPolynomial.X k, by rw [map_mul, Polynomial.aeval_X]; ring⟩
      · exact ⟨0, ι p + MvPolynomial.X k * q, by simp [mul_comm]⟩
  have haev : ∀ r : Polynomial K, MvPolynomial.aeval v (ι r) = r := fun r ↦ by
    induction r using Polynomial.induction_on with
    | C _ => simp [ι] | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | monomial _ _ _ => simp [ι, map_mul, map_pow, hvi]
  ext z; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z; obtain ⟨p, q, rfl⟩ := hdec f
  have hval : twoAxisProj K v hv (Ideal.Quotient.mk _ (ι p + MvPolynomial.X j * q)) = p := by
    change MvPolynomial.aeval v (ι p + MvPolynomial.X j * q) = p
    rw [map_add, haev, map_mul, MvPolynomial.aeval_X, hvj, zero_mul, add_zero]
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hval,
    Ideal.mem_span_singleton]
  exact ⟨fun hp ↦ hp ▸ ⟨Ideal.Quotient.mk _ q, by simp⟩, fun ⟨_, hw⟩ ↦ by
    have h0 := congrArg (twoAxisProj K v hv) hw
    rw [hval, map_mul, show twoAxisProj K v hv (Ideal.Quotient.mk _ (MvPolynomial.X j)) = 0 by
      change MvPolynomial.aeval v (MvPolynomial.X j) = 0; simp [hvj], zero_mul] at h0; exact h0⟩
private lemma ker_twoAxisProjX :
    RingHom.ker (twoAxisProj K ![Polynomial.X, 0] (by simp)).toRingHom = axisPrimeY K :=
  ker_twoAxisProj K 0 1 (by decide) ![Polynomial.X, 0] (by simp) rfl rfl
private lemma ker_twoAxisProjY :
    RingHom.ker (twoAxisProj K ![0, Polynomial.X] (by simp)).toRingHom = axisPrimeX K :=
  ker_twoAxisProj K 1 0 (by decide) ![0, Polynomial.X] (by simp) rfl rfl
/-- Exact minimal-prime decomposition `minimalPrimes (twoAxisRing K) = {axisPrimeX K, axisPrimeY K}`
with distinct irreducible components. -/
theorem minimalPrimes_twoAxisRing :
    minimalPrimes (twoAxisRing K) = {axisPrimeX K, axisPrimeY K} ∧ axisPrimeX K ≠ axisPrimeY K := by
  have hpX : (axisPrimeX K).IsPrime := ker_twoAxisProjY K ▸ RingHom.ker_isPrime _
  have hpY : (axisPrimeY K).IsPrime := ker_twoAxisProjX K ▸ RingHom.ker_isPrime _
  have hXY : axisX K ∉ axisPrimeY K := by
    rw [← ker_twoAxisProjX K, RingHom.mem_ker]
    change MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] (MvPolynomial.X 0) ≠ 0; simp
  have hYX : axisY K ∉ axisPrimeX K := by
    rw [← ker_twoAxisProjY K, RingHom.mem_ker]
    change MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] (MvPolynomial.X 1) ≠ 0; simp
  have hcov : ∀ p : Ideal (twoAxisRing K), p.IsPrime → axisPrimeX K ≤ p ∨ axisPrimeY K ≤ p :=
    fun p hp ↦ (hp.mem_or_mem (by rw [axisX_mul_axisY]; exact p.zero_mem)).elim
      (fun h ↦ Or.inl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)))
      (fun h ↦ Or.inr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)))
  have hminX : axisPrimeX K ∈ minimalPrimes (twoAxisRing K) := ⟨⟨hpX, bot_le⟩, fun p ⟨hp, _⟩ hle ↦
    (hcov p hp).elim id fun hY ↦ False.elim (hYX (hle (hY (Ideal.subset_span rfl))))⟩
  have hminY : axisPrimeY K ∈ minimalPrimes (twoAxisRing K) := ⟨⟨hpY, bot_le⟩, fun p ⟨hp, _⟩ hle ↦
    (hcov p hp).elim (fun hX ↦ False.elim (hXY (hle (hX (Ideal.subset_span rfl))))) id⟩
  exact ⟨Set.ext fun p ↦ ⟨fun hp ↦ (hcov p hp.1.1).elim
      (fun hX ↦ Or.inl (le_antisymm (hp.2 ⟨hpX, bot_le⟩ hX) hX))
      (fun hY ↦ Or.inr (le_antisymm (hp.2 ⟨hpY, bot_le⟩ hY) hY)),
    fun hp ↦ by rcases hp with rfl | rfl <;> assumption⟩,
    fun hEq ↦ hXY (hEq ▸ Ideal.subset_span rfl)⟩
private lemma ann_twoAxis_mod_X :
    Module.annihilator (twoAxisRing K) (twoAxisRing K ⧸ axisPrimeX K) = axisPrimeX K := by
  ext r; rw [Module.mem_annihilator]; refine ⟨fun hr ↦ ?_, fun hr m ↦ ?_⟩
  · have h1 := hr (Ideal.Quotient.mk (axisPrimeX K) 1)
    change Ideal.Quotient.mk (axisPrimeX K) (r * 1) = 0 at h1
    rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((axisPrimeX K).mul_mem_right a hr)
/-- Concrete $2$-component `PatchedAutomorphicSupport` over $K[X, Y] / (X Y)$ with patched module
$M_\infty = M_0 = \mathbb{T}_0 = K[X, Y] / (X)$ supported strictly on $V(X)$. -/
@[expose] noncomputable def twoAxisPatchedSupport :
    PatchedAutomorphicSupport K (twoAxisRing K) (twoAxisRing K) (twoAxisRing K ⧸ axisPrimeX K)
      (twoAxisRing K ⧸ axisPrimeX K) (twoAxisRing K ⧸ axisPrimeX K) where
  finite_M_inf := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  reduced_T₀ := ⟨fun x ⟨k, hk⟩ ↦ by
    have hp : (axisPrimeX K).IsPrime := ker_twoAxisProjY K ▸ RingHom.ker_isPrime _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [← map_pow] at hk
    rw [Ideal.Quotient.eq_zero_iff_mem] at hk ⊢; exact hp.mem_of_pow_mem k hk⟩
  faithful_M₀ := inferInstance; π₀ := AlgHom.id K _; π₀_surjective := Function.surjective_id
  φ₀ := Ideal.Quotient.mkₐ K _; φ₀_surjective := Ideal.Quotient.mk_surjective
  coinvHom := QuotientAddGroup.lift _ (AddMonoidHom.id _) fun _ hm ↦ by
    rw [show RingHom.ker (AlgHom.id K (twoAxisRing K)).toRingHom = ⊥ from Ideal.ext fun _ ↦ by simp,
      Submodule.bot_smul] at hm; exact hm
  coinvHom_injective := fun x y hxy ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ y; exact congrArg _ hxy
  coinvHom_intertwine _ _ := rfl
  support_union_irred := by
    rw [ann_twoAxis_mod_X K, isUnionOfIrredComponents_iff_exists_minimalPrime]
    exact fun _ _ hXq ↦ ⟨axisPrimeX K, (minimalPrimes_twoAxisRing K).1.symm ▸ Or.inl rfl,
      le_rfl, hXq⟩
/-- **Concrete $2$-Component Patching Propagation and Distinct-Component / Crossing-Point
Sharpness**: in `twoAxisPatchedSupport K` over $K[X, Y] / (X Y)$, unibranch $x_0 = (0, 1) \in V(X)$
transfers support and unique Hecke specialization to every $(0, b) \in V(X)$, while $x_0$ and
$x_X = (1, 0) \in V(Y)$ fail `SameIrredComponent`, $x_X$ fails both `InSupport` and Hecke
factorization, and crossing point $x_{00} = (0, 0)$ satisfies `InSupport` and
`SameIrredComponent x₀₀ x_X` without transferring support to $x_X$. -/
theorem twoAxis_componentPropagation_and_sharpness :
    let S := twoAxisPatchedSupport K; let x₀ := twoAxisEval K 0 1 (by simp)
    let xX := twoAxisEval K 1 0 (by simp); let x00 := twoAxisEval K 0 0 (by simp)
    S.InSupport x₀ ∧ (∃! p, p ∈ minimalPrimes (twoAxisRing K) ∧
        p ≤ RingHom.ker (x₀.comp S.π₀).toRingHom) ∧
      (∀ b : K, let xb := twoAxisEval K 0 b (by simp)
        SameIrredComponent (x₀.comp S.π₀).toRingHom (xb.comp S.π₀).toRingHom ∧
        S.InSupport xb ∧ ∃! θ : (twoAxisRing K ⧸ axisPrimeX K) →ₐ[K] K, θ.comp S.φ₀ = xb) ∧
      ¬ SameIrredComponent x₀.toRingHom xX.toRingHom ∧ ¬ S.InSupport xX ∧
      (¬ ∃ θ : (twoAxisRing K ⧸ axisPrimeX K) →ₐ[K] K, θ.comp S.φ₀ = xX) ∧
      S.InSupport x00 ∧ SameIrredComponent x00.toRingHom xX.toRingHom := by
  intro S x₀ xX x00
  have hXk : ∀ b : K, axisPrimeX K ≤
      RingHom.ker ((twoAxisEval K 0 b (by simp)).comp S.π₀).toRingHom := fun b ↦
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      change twoAxisEval K 0 b (by simp) (axisX K) = 0; simp [twoAxisEval, axisX]))
  have hx₀ : S.InSupport x₀ := by
    rw [PatchedAutomorphicSupport.InSupport, ann_twoAxis_mod_X K]; exact hXk 1
  have hminX : axisPrimeX K ∈ minimalPrimes (twoAxisRing K) :=
    (minimalPrimes_twoAxisRing K).1.symm ▸ Or.inl rfl
  have huniq : ∃! p, p ∈ minimalPrimes (twoAxisRing K) ∧ p ≤ RingHom.ker (x₀.comp S.π₀).toRingHom :=
    ⟨axisPrimeX K, ⟨hminX, hXk 1⟩, fun p ⟨hpmin, hple⟩ ↦ by
      rw [(minimalPrimes_twoAxisRing K).1] at hpmin; rcases hpmin with rfl | rfl
      · rfl
      · have hY : axisY K ∈ RingHom.ker (x₀.comp S.π₀).toRingHom := hple (Ideal.subset_span rfl)
        simp [S, x₀, twoAxisPatchedSupport, twoAxisEval, axisY] at hY⟩
  have hprop : ∀ b : K, let xb := twoAxisEval K 0 b (by simp)
      SameIrredComponent (x₀.comp S.π₀).toRingHom (xb.comp S.π₀).toRingHom ∧
      S.InSupport xb ∧ ∃! θ : (twoAxisRing K ⧸ axisPrimeX K) →ₐ[K] K, θ.comp S.φ₀ = xb :=
    fun b ↦ let hs : SameIrredComponent _ _ := ⟨axisPrimeX K, hminX, hXk 1, hXk b⟩
      ⟨hs, S.inSupport_of_sameIrredComponent_of_unibranch hx₀ huniq hs⟩
  have hno_hecke : ¬ ∃ θ : (twoAxisRing K ⧸ axisPrimeX K) →ₐ[K] K, θ.comp S.φ₀ = xX := by
    rintro ⟨θ, hθ⟩; have h0 := AlgHom.congr_fun hθ (axisX K)
    rw [AlgHom.comp_apply, show S.φ₀ (axisX K) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero] at h0
    simp [xX, twoAxisEval, axisX] at h0
  have hnot_same : ¬ SameIrredComponent x₀.toRingHom xX.toRingHom := fun ⟨p, hpmin, hleY, hleX⟩ ↦ by
    rw [(minimalPrimes_twoAxisRing K).1] at hpmin; rcases hpmin with rfl | rfl
    · have h1 : axisX K ∈ RingHom.ker xX.toRingHom := hleX (Ideal.subset_span rfl)
      simp [xX, twoAxisEval, axisX] at h1
    · have h1 : axisY K ∈ RingHom.ker x₀.toRingHom := hleY (Ideal.subset_span rfl)
      simp [x₀, twoAxisEval, axisY] at h1
  exact ⟨hx₀, huniq, hprop, hnot_same,
    (fun hs ↦ let ⟨θ, hθ, _⟩ := S.existsUnique_heckeSpec_of_inSupport hs; hno_hecke ⟨θ, hθ⟩),
    hno_hecke, (hprop 0).2.1,
    ⟨axisPrimeY K, (minimalPrimes_twoAxisRing K).1.symm ▸ Or.inr rfl,
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change x00 (axisY K) = 0; simp [x00, twoAxisEval, axisY])),
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change xX (axisY K) = 0; simp [xX, twoAxisEval, axisY]))⟩⟩
end TwoAxisRing
private lemma prod_snd_ker_cyclicQuotientGen (A : Type*) [Group A] (q : ℕ) (hq : q.Prime) :
    let H : Subgroup (A × Multiplicative (ZMod q)) :=
      (MonoidHom.snd A (Multiplicative (ZMod q))).ker
    let _ : H.Normal := (MonoidHom.snd A (Multiplicative (ZMod q))).normal_ker
    IsCyclicQuotientGen H q (1, Multiplicative.ofAdd (1 : ZMod q)) := by
  intro H _; have _ : NeZero q := ⟨hq.ne_zero⟩; have _ : Fact q.Prime := ⟨hq⟩
  have hind : H.index = q := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (MonoidHom.snd A (Multiplicative (ZMod q))) fun b ↦ ⟨(1, b), rfl⟩).toEquiv,
      Nat.card_eq_fintype_card, ← Fintype.card_of_bijective Multiplicative.ofAdd.bijective,
      ZMod.card q]
  exact isCyclicQuotientGen_of_prime_index_of_notMem hq hind fun h ↦ one_ne_zero
    (Multiplicative.ofAdd.injective (show Multiplicative.ofAdd (1 : ZMod q) = _ from h))
private lemma card_units_pow_eq_one {p q k : ℕ} [Fact p.Prime]
    (h : (Finset.univ.filter (fun z : ZMod p ↦ z ≠ 0 ∧ z ^ q = 1)).card = k) :
    Nat.card {ζ : (ZMod p)ˣ // ζ ^ q = 1} = k := by
  let e : {ζ : (ZMod p)ˣ // ζ ^ q = 1} ≃ {z : ZMod p // z ≠ 0 ∧ z ^ q = 1} :=
    { toFun := fun ζ ↦ ⟨ζ.1.1, ζ.1.ne_zero, by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ζ.2⟩
      invFun := fun z ↦ ⟨Units.mk0 z.1 z.2.1, Units.ext (by
        simp [Units.val_pow_eq_pow_val, z.2.2])⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h
attribute [local instance] factPrimeFive
private lemma factPrimeSevenLocal : Fact (Nat.Prime 7) := ⟨by decide⟩
attribute [local instance] factPrimeSevenLocal

/-- **Concrete Rank-$2$ Cyclic Quadratic ($q = 2$) Descent over $\mathbb{F}_5$**: on
$G_2 = D_8 \times (\mathbb{Z}/2\mathbb{Z})$, there are `2` distinct cyclic character twists
agreeing on $H_2$, scaling `charpolyRev` at $\gamma$ from $(1 - X)^2$ to $(1 + X)^2$ while matching
at $\gamma^2 \in H_2$. -/
theorem cyclicQuadratic_rankTwo_descent_modFive :
    let G₂ := dihedralSubgroupModFive × Multiplicative (ZMod 2)
    let H₂ : Subgroup G₂ := (MonoidHom.snd dihedralSubgroupModFive (Multiplicative (ZMod 2))).ker
    let γ₂ : G₂ := (1, Multiplicative.ofAdd 1)
    let ρ₂ : G₂ →* GL (Fin 2) (ZMod 5) := dihedralSubgroupModFive.subtype.comp (MonoidHom.fst _ _)
    let _ : H₂.Normal :=
      (MonoidHom.snd dihedralSubgroupModFive (Multiplicative (ZMod 2))).normal_ker
    IsCyclicQuotientGen H₂ 2 γ₂ ∧ HasScalarCentralizer (ρ₂.comp H₂.subtype) ∧
      Nat.card ((G₂ ⧸ H₂) →* (ZMod 5)ˣ) = 2 ∧ ∃ χ : (G₂ ⧸ H₂) →* (ZMod 5)ˣ,
        let ρ₂' := charTwistGLHom (χ.comp (QuotientGroup.mk' H₂)) ρ₂
        ρ₂'.comp H₂.subtype = ρ₂.comp H₂.subtype ∧ ρ₂' ≠ ρ₂ ∧
        (ρ₂ γ₂).val.charpolyRev = (1 - X) ^ 2 ∧ (ρ₂' γ₂).val.charpolyRev = (1 + X) ^ 2 ∧
        (ρ₂' (γ₂ ^ 2)).val.charpolyRev = (ρ₂ (γ₂ ^ 2)).val.charpolyRev := by
  intro G₂ H₂ γ₂ ρ₂ _
  have hcyc := prod_snd_ker_cyclicQuotientGen dihedralSubgroupModFive 2 Nat.prime_two
  let χ := cyclicQuotientChar hcyc (-1 : (ZMod 5)ˣ) (by decide)
  have hχγ : χ (QuotientGroup.mk γ₂) = -1 := cyclicQuotientChar_mk_gen hcyc (-1) (by decide)
  have hchar1 : (ρ₂ γ₂).val.charpolyRev = (1 - X) ^ 2 := by
    rw [show ρ₂ γ₂ = 1 from rfl, Units.val_one, charpolyRev_one, Fin.prod_univ_two, pow_two]
  refine ⟨hcyc, hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp
      isAdequateRep_dihedralSubgroupModFive.hasScalarCentralizer X fun d ↦ hX ⟨(d, 1), rfl⟩,
    by rw [Nat.card_congr (cyclicQuotientCharEquiv hcyc)]
       exact card_units_pow_eq_one (p := 5) (q := 2) (by decide), χ,
    (charpolyRev_trace_det_charTwistGLHom χ ρ₂ γ₂).1, fun hEq ↦ ?_, hchar1, ?_, ?_⟩
  · have h1 : charTwistGLHom ((1 : (G₂ ⧸ H₂) →* (ZMod 5)ˣ).comp (QuotientGroup.mk' H₂)) ρ₂ = ρ₂ :=
      MonoidHom.ext fun _ ↦ by rw [charTwist_apply]; simp
    have hval := DFunLike.congr_fun (charTwistGLHom_cyclicQuotient_injective ρ₂ (hEq.trans h1.symm))
      (QuotientGroup.mk γ₂); rw [hχγ] at hval; exact absurd hval (by decide)
  · have htw := (charpolyRev_trace_det_charTwistGLHom χ ρ₂ γ₂).2 1 1 |>.1
    rw [pow_one, pow_one, Subgroup.coe_one, mul_one, hχγ, hchar1] at htw
    rw [htw, Units.val_neg, Units.val_one, map_neg, map_one, neg_one_mul, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, sub_neg_eq_add]
  · have hs := DFunLike.congr_fun (charpolyRev_trace_det_charTwistGLHom χ ρ₂ γ₂).1
      ⟨γ₂ ^ 2, hcyc.pow_mem⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype] at hs; rw [hs]

/-- First orthogonal generator `!![0, -1; 1, 0]` of the mod-$7$ rank-$2$ orthogonal subgroup. -/
@[expose] def cubicOrthGenA : GL (Fin 2) (ZMod 7) where
  val := !![0, 6; 1, 0]; inv := !![0, 1; 6, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Second orthogonal generator `!![1, 0; 0, -1]` of the mod-$7$ rank-$2$ orthogonal subgroup. -/
@[expose] def cubicOrthGenB : GL (Fin 2) (ZMod 7) where
  val := !![1, 0; 0, 6]; inv := !![1, 0; 0, 6]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Rank-$2$ orthogonal dihedral subgroup of $\mathrm{GL}_2(\mathbb{F}_7)$. -/
@[expose] def cubicOrthGroup : Subgroup (GL (Fin 2) (ZMod 7)) :=
  Subgroup.closure {cubicOrthGenA, cubicOrthGenB}

/-- **Concrete Rank-$2$ Cyclic Cubic ($q = 3$) Descent over $\mathbb{F}_7$**: on
$G_3 = H_{\mathrm{orth}} \times (\mathbb{Z}/3\mathbb{Z})$, there are `3` distinct cyclic character
twists agreeing on $H_3$, with explicit $q = 3$ Frobenius polynomial scaling (`1 - 4 X^2` vs
`1 - X^2`) and cube-power matching at $g^3 \in H_3$. -/
theorem cyclicCubic_rankTwo_descent_modSeven :
    let G₃ := cubicOrthGroup × Multiplicative (ZMod 3)
    let H₃ : Subgroup G₃ := (MonoidHom.snd cubicOrthGroup (Multiplicative (ZMod 3))).ker
    let γ₃ : G₃ := (1, Multiplicative.ofAdd 1)
    let ρ₃ : G₃ →* GL (Fin 2) (ZMod 7) := cubicOrthGroup.subtype.comp (MonoidHom.fst _ _)
    let _ : H₃.Normal := (MonoidHom.snd cubicOrthGroup (Multiplicative (ZMod 3))).normal_ker
    IsCyclicQuotientGen H₃ 3 γ₃ ∧ HasScalarCentralizer (ρ₃.comp H₃.subtype) ∧
      Nat.card ((G₃ ⧸ H₃) →* (ZMod 7)ˣ) = 3 ∧ ∃ (χ : (G₃ ⧸ H₃) →* (ZMod 7)ˣ) (g : G₃),
        let ρ₃' := charTwistGLHom (χ.comp (QuotientGroup.mk' H₃)) ρ₃
        ρ₃'.comp H₃.subtype = ρ₃.comp H₃.subtype ∧ (ρ₃ g).val.charpolyRev = 1 - X ^ 2 ∧
        (ρ₃' g).val.charpolyRev = 1 - C (4 : ZMod 7) * X ^ 2 ∧
        (ρ₃' (g ^ 3)).val.charpolyRev = (ρ₃ (g ^ 3)).val.charpolyRev := by
  intro G₃ H₃ γ₃ ρ₃ _
  have hcyc := prod_snd_ker_cyclicQuotientGen cubicOrthGroup 3 (by decide)
  have hA : cubicOrthGenA ∈ cubicOrthGroup := Subgroup.subset_closure (Set.mem_insert _ _)
  have hB : cubicOrthGenB ∈ cubicOrthGroup := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hscal : HasScalarCentralizer (ρ₃.comp H₃.subtype) :=
    hasScalarCentralizer_iff.mpr fun X hX ↦ by
      have hB' : cubicOrthGenB.val * X = X * cubicOrthGenB.val := hX ⟨(⟨cubicOrthGenB, hB⟩, 1), rfl⟩
      have hA' : cubicOrthGenA.val * X = X * cubicOrthGenA.val := hX ⟨(⟨cubicOrthGenA, hA⟩, 1), rfl⟩
      have h01 := congrFun (congrFun hB' 0) 1; have h10 := congrFun (congrFun hB' 1) 0
      have h01A := congrFun (congrFun hA' 0) 1
      simp only [cubicOrthGenB, cubicOrthGenA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01 h10 h01A
      rw [show (6 : ZMod 7) = -1 by decide] at h01 h10 h01A
      have hX01 : X 0 1 = 0 := (mul_eq_zero.mp
        (by linear_combination h01 : (2 : ZMod 7) * X 0 1 = 0)).resolve_left (by decide)
      have hX10 : X 1 0 = 0 := (mul_eq_zero.mp
        (by linear_combination -h10 : (2 : ZMod 7) * X 1 0 = 0)).resolve_left (by decide)
      exact ⟨X 0 0, Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hX01, hX10,
          (by linear_combination h01A : X 0 0 = X 1 1)]⟩
  let χ := cyclicQuotientChar hcyc (Units.mk0 (2 : ZMod 7) (by decide)) (Units.ext (by decide))
  let g : G₃ := (⟨cubicOrthGenB, hB⟩, Multiplicative.ofAdd 1)
  have hcharB : (ρ₃ g).val.charpolyRev = 1 - X ^ 2 := by
    change cubicOrthGenB.val.charpolyRev = 1 - X ^ 2; rw [Matrix.charpolyRev, Matrix.det_fin_two]
    have h00 : cubicOrthGenB.val 0 0 = 1 := by decide
    have h11 : cubicOrthGenB.val 1 1 = -1 := by decide
    have h01 : cubicOrthGenB.val 0 1 = 0 := by decide
    have h10 : cubicOrthGenB.val 1 0 = 0 := by decide
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      h00, h11, h01, h10, map_one, map_neg, map_zero, mul_zero, sub_zero]
    ring
  refine ⟨hcyc, hscal, by
    rw [Nat.card_congr (cyclicQuotientCharEquiv hcyc)]
    exact card_units_pow_eq_one (p := 7) (q := 3) (by decide), χ, g,
    (charpolyRev_trace_det_charTwistGLHom χ ρ₃ γ₃).1, hcharB, ?_, ?_⟩
  · have htw :=
      (charpolyRev_trace_det_charTwistGLHom χ ρ₃ γ₃).2 1 ⟨(⟨cubicOrthGenB, hB⟩, 1), rfl⟩ |>.1
    rw [show γ₃ ^ 1 * (⟨(⟨cubicOrthGenB, hB⟩, 1), rfl⟩ : H₃).1 = g by
      rw [pow_one]; exact Prod.ext (one_mul _) (mul_one _), hcharB, pow_one,
      cyclicQuotientChar_mk_gen] at htw
    rw [htw, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← map_pow]; change 1 - C ((2 : ZMod 7) ^ 2) * X ^ 2 = _; norm_num
  · have hg3 : g ^ 3 ∈ H₃ := by
      change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1; rw [← ofAdd_nsmul]; exact ofAdd_zero
    have hs := DFunLike.congr_fun (charpolyRev_trace_det_charTwistGLHom χ ρ₃ γ₃).1 ⟨g ^ 3, hg3⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype] at hs; rw [hs]

/-- **Sharpness Counterexample (a) (Non-$\gamma$-Conjugation-Invariant Representation Cannot
Extend)**: on $A_3 \trianglelefteq S_3$, $\tau : A_3 \to \mathrm{GL}_2(\mathbb{F}_7)$ mapping
$\sigma = (0\,1\,2) \mapsto \mathrm{diag}(2, 1)$ has
$\mathrm{tr}(\tau(s \sigma s^{-1})) = 5 \ne 3 = \mathrm{tr}(\tau(\sigma))$ for $s = (0\,1)$, so
$\tau$ cannot extend to $S_3$. -/
theorem not_exists_extension_nonConjInvariant_sharpness :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    ∃ (τ : H →* GL (Fin 2) (ZMod 7)) (σ : H), s ∉ H ∧
      Matrix.trace (τ (normalConjAut H s σ)).val ≠ Matrix.trace (τ σ).val ∧
      ¬ ∃ ρ : Equiv.Perm (Fin 3) →* GL (Fin 2) (ZMod 7), ρ.comp H.subtype = τ := by
  intro H s; let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ0 ∈ H := by
    change Equiv.Perm.sign σ0 = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  let σ : H := ⟨σ0, hσ0⟩
  let chi3 : H →* (ZMod 7)ˣ :=
    { toFun := fun h ↦ Units.mk0 (![(1 : ZMod 7), 2, 4] (h.1 0)) (by
        generalize h.1 0 = i; fin_cases i <;> decide)
      map_one' := Units.ext (by decide)
      map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Units.ext (by
        simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0]; revert a ha b hb; decide) }
  let τ : H →* GL (Fin 2) (ZMod 7) := diagCharGL ![chi3, 1]
  have htr_σ : Matrix.trace (τ σ).val = 3 := by
    rw [(diagCharGL_charpoly_det_trace _ σ).2.2.2.2, Fin.sum_univ_two]
    change (![(1 : ZMod 7), 2, 4] (σ0 0)) + 1 = 3
    rw [show σ0 0 = 1 by decide]; decide
  have htr_c : Matrix.trace (τ (normalConjAut H s σ)).val = 5 := by
    rw [(diagCharGL_charpoly_det_trace _ _).2.2.2.2, Fin.sum_univ_two]
    change (![(1 : ZMod 7), 2, 4] ((normalConjAut H s σ).1 0)) + 1 = 5
    rw [show (normalConjAut H s σ).1 0 = 2 by
      rw [normalConjAut_apply_coe]; change (s * σ0 * s⁻¹) 0 = 2; decide]; decide
  have hne : Matrix.trace (τ (normalConjAut H s σ)).val ≠ Matrix.trace (τ σ).val := by
    rw [htr_c, htr_σ]; decide
  exact ⟨τ, σ, by change Equiv.Perm.sign s ≠ 1; rw [Equiv.Perm.sign_swap (by decide)]; decide, hne,
    not_exists_extension_of_trace_conj_ne s τ σ hne⟩
end ConcreteExamplesAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
