/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
/-!
# Differential $(\varphi, \Gamma)$-Modules, Automatic Nilpotency, and $B_{\mathrm{st}}(c)$

This module establishes the foundational algebraic and $p$-adic period-ring layers of Berger's
monodromy architecture:
1. Differential $(\varphi, \Gamma)$-rings, $(\varphi, \Gamma, \nabla)$-modules,
   $(\varphi, \partial)$-modules, and Berger's pole-removal construction (`bergerDiffModule`).
2. Fontaine's automatic nilpotency theorem for finite-order semilinear Frobenius actions
   (`isNilpotent_of_semilinear_frob_comm`).
3. Fontaine's period element $t \in B_{\max}$, cyclotomic $1$-cocycles, the semistable period ring
   $B_{\mathrm{st}}(c) = B_{\max}[u]$, the invariant field $B_{\max}^\Gamma$ with finite-order
   Frobenius automorphism, Fontaine's invariant theorem (`bstMax_fixed_eq_C`), and the unconditional
   existence of non-crystalline cyclotomic $1$-cocycles (`exists_nonCrystalline_cyclotomicCocycle`).
4. Concrete ground witnesses and drop-one sharpness counterexamples.
-/
public section
noncomputable section
open Filter Module PadicHodge Polynomial Submodule TensorProduct
open scoped BigOperators Polynomial Topology
namespace PaperLib.BergerPotSemistable
section PrivateHelpers
private lemma coeff_polyShiftAct {B : Type*} [CommRing B] (g : B →+* B) (c : B) (P : B[X])
    (m : ℕ) : (polyShiftAct g c P).coeff m =
      ∑ k ∈ Finset.range (P.natDegree + 1), g (P.coeff k) * (c ^ (k - m) * (k.choose m : B)) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, polyShiftAct_C, polyShiftAct_X, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
end PrivateHelpers
/-! ### 1. Differential $(\varphi, \Gamma)$-Rings and Berger's Pole-Removal Theorem -/
section DiffPhiGamma
/-- A commutative **differential $(\varphi, \Gamma)$-ring** with regular period $t$. -/
@[ext] structure DiffPhiGammaRing (A Γ : Type*) [CommRing A] [Group Γ] [MulSemiringAction Γ A]
    (p : ℕ) where
  /-- Frobenius ring endomorphism $\varphi_A : A \to A$. -/
  frobenius : A →+* A
  frobenius_comm_smul : ∀ (γ : Γ) (a : A), frobenius (γ • a) = γ • frobenius a
  /-- Cyclotomic character $\chi : \Gamma \to A^\times$. -/
  chi : Γ →* Aˣ
  frob_chi : ∀ γ : Γ, frobenius (chi γ : A) = (chi γ : A)
  smul_chi : ∀ γ₁ γ₂ : Γ, γ₁ • (chi γ₂ : A) = (chi γ₂ : A)
  /-- Regular Fontaine period element $t \in A$. -/
  periodT : A
  periodT_reg : IsRegular periodT
  frob_periodT : frobenius periodT = (p : A) * periodT
  smul_periodT : ∀ γ : Γ, γ • periodT = (chi γ : A) * periodT
  /-- Base derivation $\partial_A : A \to A$. -/
  deriv : A →+ A
  deriv_mul : ∀ a b : A, deriv (a * b) = deriv a * b + a * deriv b
  nabla_comm_frob : ∀ a : A, periodT * deriv (frobenius a) = frobenius (periodT * deriv a)
  nabla_comm_smul : ∀ (γ : Γ) (a : A), periodT * deriv (γ • a) = γ • (periodT * deriv a)
namespace DiffPhiGammaRing
variable {A Γ : Type*} [CommRing A] [Group Γ] [MulSemiringAction Γ A] {p : ℕ}
/-- Lie-algebra differential operator $\nabla_A(a) = t \cdot \partial_A(a)$. -/
@[expose] def nabla (R : DiffPhiGammaRing A Γ p) : A →+ A :=
  { toFun := fun a ↦ R.periodT * R.deriv a, map_zero' := by rw [map_zero, mul_zero]
    map_add' := fun _ _ ↦ by rw [map_add, mul_add] }
/-- Evaluation of `DiffPhiGammaRing.nabla`. -/
@[simp] theorem nabla_apply (R : DiffPhiGammaRing A Γ p) (a : A) :
    R.nabla a = R.periodT * R.deriv a := rfl
/-- Frobenius-derivation commutation $\partial_A(\varphi(a)) = p \cdot \varphi(\partial_A(a))$. -/
theorem deriv_frob (R : DiffPhiGammaRing A Γ p) (a : A) :
    R.deriv (R.frobenius a) = (p : A) * R.frobenius (R.deriv a) :=
  R.periodT_reg.left <| by dsimp only; rw [R.nabla_comm_frob, map_mul, R.frob_periodT]; ring
/-- Galois-derivation commutation $\partial_A(\gamma a) = \chi(\gamma) \gamma \partial_A(a)$. -/
theorem deriv_smul (R : DiffPhiGammaRing A Γ p) (γ : Γ) (a : A) :
    R.deriv (γ • a) = (R.chi γ : A) * (γ • R.deriv a) :=
  R.periodT_reg.left <| by dsimp only; rw [R.nabla_comm_smul, smul_mul', R.smul_periodT]; ring
end DiffPhiGammaRing
/-- A **$(\varphi, \Gamma, \nabla)$-module** over a differential $(\varphi, \Gamma)$-ring `R`. -/
@[ext] structure PhiGammaNablaModule {A Γ : Type*} [CommRing A] [Group Γ] [MulSemiringAction Γ A]
    {p : ℕ} (R : DiffPhiGammaRing A Γ p) (D : Type*) [AddCommGroup D] [Module A D] where
  /-- Semilinear Frobenius endomorphism $\varphi_D$. -/
  frobenius : D →ₛₗ[R.frobenius] D
  /-- Semilinear $\Gamma$-action on $D$. -/
  gammaAct : Γ →* AddMonoid.End D
  gammaAct_smul : ∀ (γ : Γ) (a : A) (x : D), gammaAct γ (a • x) = (γ • a) • gammaAct γ x
  frobenius_comm_gammaAct : ∀ (γ : Γ) (x : D), frobenius (gammaAct γ x) = gammaAct γ (frobenius x)
  /-- Lie-algebra differential operator $\nabla_D : D \to D$. -/
  nabla : D →+ D
  nabla_smul : ∀ (a : A) (x : D), nabla (a • x) = R.nabla a • x + a • nabla x
  nabla_frob : ∀ x : D, nabla (frobenius x) = frobenius (nabla x)
  nabla_gamma : ∀ (γ : Γ) (x : D), nabla (gammaAct γ x) = gammaAct γ (nabla x)
/-- A **$p$-adic differential equation with Frobenius structure** ($(\varphi, \partial)$-module). -/
@[ext] structure PhiDiffModule (A : Type*) [CommRing A] (p : ℕ) (φ : A →+* A) (dA : A →+ A)
    (N : Type*) [AddCommGroup N] [Module A N] where
  /-- Semilinear Frobenius endomorphism $\varphi_N$. -/
  frobenius : N →ₛₗ[φ] N
  /-- Connection $\partial_N : N \to N$. -/
  conn : N →+ N
  conn_smul : ∀ (a : A) (x : N), conn (a • x) = dA a • x + a • conn x
  conn_frob : ∀ x : N, conn (frobenius x) = (p : A) • frobenius (conn x)
section BergerPoleRemoval
variable {A Γ D : Type*} [CommRing A] [Group Γ] [MulSemiringAction Γ A] {p : ℕ}
  {R : DiffPhiGammaRing A Γ p} [AddCommGroup D] [Module A D]
/-- **Berger's Pole-Removal Construction**: divides $\nabla_D$ by the regular period $t$. -/
@[expose] def bergerDiffModule (M : PhiGammaNablaModule R D)
    (ht : ∀ x y : D, R.periodT • x = R.periodT • y → x = y)
    (hreg : ∀ x : D, ∃ y : D, M.nabla x = R.periodT • y) :
    PhiDiffModule A p R.frobenius R.deriv D where
  frobenius := M.frobenius
  conn := { toFun := fun x ↦ (hreg x).choose
            map_zero' := ht _ _ <| by rw [← (hreg 0).choose_spec, map_zero, smul_zero]
            map_add' := fun x y ↦ ht _ _ <| by
              rw [smul_add, ← (hreg x).choose_spec, ← (hreg y).choose_spec,
                ← (hreg (x + y)).choose_spec, map_add] }
  conn_smul a x := ht _ _ <| by
    change R.periodT • (hreg (a • x)).choose = R.periodT • (R.deriv a • x + a • (hreg x).choose)
    rw [← (hreg (a • x)).choose_spec, M.nabla_smul, smul_add, smul_smul,
      smul_comm R.periodT a, ← (hreg x).choose_spec]; rfl
  conn_frob x := ht _ _ <| by
    change R.periodT • (hreg (M.frobenius x)).choose = _
    rw [← (hreg (M.frobenius x)).choose_spec, M.nabla_frob, (hreg x).choose_spec, map_smulₛₗ,
      R.frob_periodT, mul_comm (p : A), mul_smul]; rfl
/-- Defining relation $t \cdot \partial_D(x) = \nabla_D(x)$ for `bergerDiffModule`. -/
theorem bergerDiffModule_periodT_smul (M : PhiGammaNablaModule R D)
    (ht : ∀ x y : D, R.periodT • x = R.periodT • y → x = y)
    (hreg : ∀ x : D, ∃ y : D, M.nabla x = R.periodT • y) (x : D) :
    R.periodT • (bergerDiffModule M ht hreg).conn x = M.nabla x := (hreg x).choose_spec.symm
/-- Galois equivariance $\partial_D(\gamma \cdot x) = \chi(\gamma) \gamma \cdot \partial_D(x)$. -/
theorem bergerDiffModule_conn_gamma (M : PhiGammaNablaModule R D)
    (ht : ∀ x y : D, R.periodT • x = R.periodT • y → x = y)
    (hreg : ∀ x : D, ∃ y : D, M.nabla x = R.periodT • y) (γ : Γ) (x : D) :
    (bergerDiffModule M ht hreg).conn (M.gammaAct γ x) =
      (R.chi γ : A) • M.gammaAct γ ((bergerDiffModule M ht hreg).conn x) := ht _ _ <| by
  rw [bergerDiffModule_periodT_smul, M.nabla_gamma, ← bergerDiffModule_periodT_smul M ht hreg x,
    M.gammaAct_smul, R.smul_periodT, mul_comm (R.chi γ : A), mul_smul]
end BergerPoleRemoval
end DiffPhiGamma
/-! ### 2. Fontaine's Automatic Nilpotency Theorem -/
section AutoNilpotency
/-- **Fontaine's Automatic Nilpotency**: $N\varphi = p\varphi N$ ($p \ge 2$) implies nilpotency. -/
theorem isNilpotent_of_semilinear_frob_comm {K₀ W : Type*} [Field K₀] [CharZero K₀]
    [AddCommGroup W] [Module K₀ W] [FiniteDimensional K₀ W]
    {σ : K₀ ≃+* K₀} {f : ℕ} (hf : 0 < f) (hσf : ∀ c : K₀, (σ^[f]) c = c)
    (φ : W ≃ₛₗ[σ.toRingHom] W) {p : ℕ} (hp : 2 ≤ p)
    (N : W →ₗ[K₀] W) (hcomm : ∀ w : W, N (φ w) = (p : K₀) • φ (N w)) : IsNilpotent N := by
  have hsm (k c w) : (φ^[k]) (c • w) = ((σ^[k]) c) • (φ^[k]) w := Nat.rec (fun _ _ ↦ rfl)
    (fun _ ih c w ↦ by simp only [Function.iterate_succ_apply']; rw [ih, map_smulₛₗ]; rfl) k c w
  have hadd (k w₁ w₂) : (φ^[k]) (w₁ + w₂) = (φ^[k]) w₁ + (φ^[k]) w₂ := Nat.rec (fun _ _ ↦ rfl)
    (fun _ ih _ _ ↦ by simp only [Function.iterate_succ_apply']; rw [ih, map_add]) k w₁ w₂
  have hcm (k w) : N ((φ^[k]) w) = ((p : K₀) ^ k) • (φ^[k]) (N w) := Nat.rec (fun _ ↦ by simp)
    (fun _ ih w ↦ by simp only [Function.iterate_succ_apply']
                     rw [hcomm, ih, map_smulₛₗ, map_pow, map_natCast, smul_smul, pow_succ']) k w
  let A : W ≃ₗ[K₀] W := LinearEquiv.ofBijective
    { toFun := φ^[f], map_add' := hadd f, map_smul' := fun c w ↦ by rw [hsm, hσf]; rfl }
    (φ.bijective.iterate f)
  let q : K₀ := (p : K₀) ^ f; have hq0 : q ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.mpr (by omega))
  let conjA : (W →ₗ[K₀] W) →ₐ[K₀] (W →ₗ[K₀] W) :=
    { toFun := A.conj, map_one' := by ext w; simp [LinearEquiv.conj_apply]
      map_mul' := fun _ _ ↦ by ext w; simp [LinearEquiv.conj_apply]
      map_zero' := map_zero _, map_add' := map_add _
      commutes' := fun c ↦ by ext w; simp [LinearEquiv.conj_apply, Algebra.algebraMap_eq_smul_one] }
  have hconj : conjA (q • N) = N := by
    ext w; change A (q • N (A.symm w)) = N w
    rw [map_smul, show A (N (A.symm w)) = (φ^[f]) (N (A.symm w)) from rfl, ← hcm f]
    exact congrArg N (A.apply_symm_apply w)
  let P : K₀[X] := minpoly K₀ N
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral N)
  let d : ℕ := P.natDegree; let Q : K₀[X] := Polynomial.C (q⁻¹ ^ d) * P.comp (Polynomial.C q * X)
  have hQc (k : ℕ) : Q.coeff k = q⁻¹ ^ d * q ^ k * P.coeff k := by
    have hc (R : K₀[X]) : (R.comp (Polynomial.C q * X)).coeff k = q ^ k * R.coeff k := by
      induction R using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂, mul_add]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hkm <;> [ (subst hkm; ring); simp ]
    dsimp only [Q]; rw [Polynomial.coeff_C_mul, hc, mul_assoc]
  have hQa : Polynomial.aeval N Q = 0 := by
    have hqP : Polynomial.aeval (q • N) P = 0 := A.conj.injective <| by
      change conjA (Polynomial.aeval (q • N) P) = conjA 0
      rw [← Polynomial.aeval_algHom_apply, hconj, minpoly.aeval, map_zero]
    simp [Q, Polynomial.aeval_comp, ← Algebra.smul_def, hqP]
  have hQl : Q.coeff d = 1 := by
    rw [hQc, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hq0), one_mul]; exact hPm.coeff_natDegree
  have hQd : Q.natDegree = d := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun k hk ↦ by rw [hQc, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero])
    (Polynomial.le_natDegree_of_ne_zero (by rw [hQl]; exact one_ne_zero))
  have hPQ : P = Q := by
    obtain ⟨S, hS⟩ := minpoly.dvd K₀ N hQa
    have hSm : S.Monic := hPm.of_mul_monic_left
      (hS ▸ (by rw [Polynomial.Monic, Polynomial.leadingCoeff, hQd, hQl]))
    have hSd : S.natDegree = 0 := by have := hPm.natDegree_mul hSm; rw [← hS, hQd] at this; omega
    rw [hS, Polynomial.eq_C_of_natDegree_eq_zero hSd,
      show S.coeff 0 = 1 by simpa [hSd] using hSm.coeff_natDegree, map_one, mul_one]
  have hPeq : P = X ^ d := by
    ext k; rw [Polynomial.coeff_X_pow]; split_ifs with hkd
    · subst hkd; exact hPm.coeff_natDegree
    · by_cases hlt : k < d
      · have hck : P.coeff k = q⁻¹ ^ d * q ^ k * P.coeff k := by rw [← hQc, ← hPQ]
        have hsub : (q ^ (d - k) - 1) * P.coeff k = 0 := mul_left_cancel₀ (pow_ne_zero k hq0) <| by
          have h1 : q ^ d * q⁻¹ ^ d = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero d hq0)]
          rw [mul_zero, ← mul_assoc, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
          linear_combination (q ^ d) * hck + (q ^ k * P.coeff k) * h1
        refine (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ?_)
        dsimp only [q]; rw [← pow_mul]
        exact_mod_cast (one_lt_pow₀ (by omega) (Nat.mul_ne_zero hf.ne' (by omega))).ne'
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨d, by have h0 : Polynomial.aeval N P = 0 := minpoly.aeval K₀ N
               rwa [hPeq, map_pow, Polynomial.aeval_X] at h0⟩
end AutoNilpotency
/-! ### 3. Fontaine's Period Element $t$, $B_{\mathrm{st}}(c) = B_{\max}[u]$, and Invariants -/
section FontaineBstAndInvariants
section NonCrystallineExistence
private def compatPow (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) : ℕ → PadicAlgCl p
  | 0 => algebraMap ℚ_[p] (PadicAlgCl p) a
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (compatPow p a n) (Fact.out : p.Prime).pos).choose
private lemma compatPow_succ_pow (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) (n : ℕ) :
    compatPow p a (n + 1) ^ p = compatPow p a n :=
  (IsAlgClosed.exists_pow_nat_eq (compatPow p a n) (Fact.out : p.Prime).pos).choose_spec
private lemma compatPow_pow (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) (n : ℕ) :
    compatPow p a n ^ (p ^ n) = algebraMap ℚ_[p] (PadicAlgCl p) a :=
  Nat.rec (by simp [compatPow]) (fun m ih ↦ by rw [pow_succ', pow_mul, compatPow_succ_pow, ih]) n
private lemma compatPow_ne_zero (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) (n : ℕ) :
    compatPow p a n ≠ 0 := fun h0 ↦
  (map_ne_zero_iff _ (algebraMap ℚ_[p] (PadicAlgCl p)).injective).mpr a.ne_zero
    (by rw [← compatPow_pow p a n, h0, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)])
end NonCrystallineExistence
end FontaineBstAndInvariants
/-! ### 4. Ground Witnesses and Drop-One Sharpness Counterexamples -/
section PhiGammaAndBstWitnesses
@[instance_reducible] private def polyMulZAction : MulSemiringAction (Multiplicative ℤ) ℚ[X] where
  smul γ a := polyFrob (RingHom.id ℚ) ((2 : ℚ) ^ Multiplicative.toAdd γ) a
  one_smul a := by
    ext n; change (polyFrob (RingHom.id ℚ) ((2 : ℚ) ^ (0 : ℤ)) a).coeff n = a.coeff n
    rw [polyFrob_coeff]; simp
  mul_smul g₁ g₂ a := by
    ext n; change (polyFrob (RingHom.id ℚ) ((2 : ℚ) ^ (Multiplicative.toAdd g₁ +
      Multiplicative.toAdd g₂)) a).coeff n = (polyFrob (RingHom.id ℚ) _ (polyFrob _ _ a)).coeff n
    rw [polyFrob_coeff, polyFrob_coeff, polyFrob_coeff, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0),
      mul_pow]; simp; ring
  smul_zero _ := map_zero _; smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _; smul_mul _ _ _ := map_mul _ _ _
private lemma polyFrob_nabla_comm (c : ℚ) (a : ℚ[X]) :
    Polynomial.X * Polynomial.derivative (polyFrob (RingHom.id ℚ) c a) =
      polyFrob (RingHom.id ℚ) c (Polynomial.X * Polynomial.derivative a) := by
  ext n; cases n with
  | zero => simp [polyFrob_coeff]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, polyFrob_coeff, polyFrob_coeff,
      Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; simp; ring
private lemma polyU2_val (n : ℤ) :
    (((Units.map Polynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) ^ n : (ℚ[X])ˣ) : ℚ[X])) =
      Polynomial.C ((2 : ℚ) ^ n) := by
  rw [← map_zpow (Units.map Polynomial.C.toMonoidHom), Units.coe_map]
  change Polynomial.C (((Units.mk0 (2 : ℚ) two_ne_zero ^ n : ℚˣ) : ℚ)) = _
  rw [Units.val_zpow_eq_zpow_val]; rfl
private def polyDiffPhiGammaRing :
    let _ := polyMulZAction
    DiffPhiGammaRing ℚ[X] (Multiplicative ℤ) 3 :=
  let _ := polyMulZAction
  let u2 : (ℚ[X])ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)
  { frobenius := polyFrob (RingHom.id ℚ) (3 : ℚ)
    frobenius_comm_smul := fun _ a ↦ by
      ext n
      change (polyFrob _ _ (polyFrob _ _ a)).coeff n = (polyFrob _ _ (polyFrob _ _ a)).coeff n
      rw [polyFrob_coeff, polyFrob_coeff, polyFrob_coeff, polyFrob_coeff]; simp; ring
    chi := { toFun := fun γ ↦ u2 ^ Multiplicative.toAdd γ
             map_one' := by simp, map_mul' := fun _ _ ↦ zpow_add .. }
    frob_chi := fun γ ↦ by
      change polyFrob (RingHom.id ℚ) (3 : ℚ) ((u2 ^ Multiplicative.toAdd γ : (ℚ[X])ˣ) : ℚ[X]) =
        ((u2 ^ Multiplicative.toAdd γ : (ℚ[X])ˣ) : ℚ[X])
      rw [polyU2_val, polyFrob_C]; rfl
    smul_chi := fun _ γ₂ ↦ by
      change polyFrob (RingHom.id ℚ) _ ((u2 ^ Multiplicative.toAdd γ₂ : (ℚ[X])ˣ) : ℚ[X]) =
        ((u2 ^ Multiplicative.toAdd γ₂ : (ℚ[X])ˣ) : ℚ[X])
      rw [polyU2_val, polyFrob_C]; rfl
    periodT := Polynomial.X, periodT_reg := isRegular_iff_ne_zero.mpr Polynomial.X_ne_zero
    frob_periodT := by simp [polyFrob_X, map_ofNat Polynomial.C 3]
    smul_periodT := fun γ ↦ by
      change polyFrob (RingHom.id ℚ) _ Polynomial.X =
        ((u2 ^ Multiplicative.toAdd γ : (ℚ[X])ˣ) : ℚ[X]) * Polynomial.X
      rw [polyU2_val, polyFrob_X]
    deriv := Polynomial.derivative.toAddMonoidHom
    deriv_mul := fun _ _ ↦ by simp [Polynomial.derivative_mul, add_comm]
    nabla_comm_frob := polyFrob_nabla_comm 3
    nabla_comm_smul := fun γ a ↦ polyFrob_nabla_comm ((2 : ℚ) ^ Multiplicative.toAdd γ) a }
/-- Concrete `p = 3` ground witness for `bergerDiffModule` with nontrivial $\Gamma = \mathbb{Z}$
scaling $X \mapsto 2^n X$ and $\chi(1) = 2 \neq 1$. -/
theorem ground_witness_berger_pole_removal :
    ∃ (_ : MulSemiringAction (Multiplicative ℤ) ℚ[X])
      (R : DiffPhiGammaRing ℚ[X] (Multiplicative ℤ) 3) (M : PhiGammaNablaModule R (ℚ[X] × ℚ[X]))
      (ht : ∀ x y, R.periodT • x = R.periodT • y → x = y)
      (hreg : ∀ x, ∃ y, M.nabla x = R.periodT • y),
      (R.chi (Multiplicative.ofAdd 1) : ℚ[X]) ≠ 1 ∧
        (bergerDiffModule M ht hreg).conn (0, 1) = (1, 0) ∧
        (bergerDiffModule M ht hreg).conn (1, 0) = (0, 0) := by
  let _ := polyMulZAction
  let R : DiffPhiGammaRing ℚ[X] (Multiplicative ℤ) 3 := polyDiffPhiGammaRing
  have hchi_eq (γ : Multiplicative ℤ) :
      (R.chi γ : ℚ[X]) = Polynomial.C ((2 : ℚ) ^ Multiplicative.toAdd γ) := polyU2_val _
  let M : PhiGammaNablaModule R (ℚ[X] × ℚ[X]) :=
    { frobenius := { toFun := fun x ↦ (R.frobenius x.1, 3 * R.frobenius x.2)
                     map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (by simp [map_add, mul_add])
                     map_smul' := fun _ _ ↦ Prod.ext (map_mul _ _ _) (by simp [map_mul]; ring) }
      gammaAct :=
        { toFun := fun γ ↦
            { toFun := fun x ↦ (γ • x.1, (R.chi γ : ℚ[X]) * (γ • x.2))
              map_zero' := by simp
              map_add' := fun _ _ ↦ Prod.ext (smul_add ..) (by simp [mul_add]) }
          map_one' := AddMonoidHom.ext fun x ↦ Prod.ext (one_smul ..) (by
            change (R.chi 1 : ℚ[X]) * ((1 : Multiplicative ℤ) • x.2) = x.2; simp)
          map_mul' := fun g₁ g₂ ↦ AddMonoidHom.ext fun x ↦ Prod.ext (mul_smul ..) (by
            change (R.chi (g₁ * g₂) : ℚ[X]) * ((g₁ * g₂) • x.2) =
              (R.chi g₁ : ℚ[X]) * (g₁ • ((R.chi g₂ : ℚ[X]) * (g₂ • x.2)))
            rw [map_mul, Units.val_mul, smul_mul', R.smul_chi, mul_smul, mul_assoc]) }
      gammaAct_smul := fun γ a x ↦ Prod.ext (smul_mul' ..) (by
        change (R.chi γ : ℚ[X]) * (γ • (a * x.2)) = (γ • a) * ((R.chi γ : ℚ[X]) * (γ • x.2))
        rw [smul_mul']; ring)
      frobenius_comm_gammaAct := fun γ x ↦ Prod.ext (R.frobenius_comm_smul γ x.1) (by
        change 3 * R.frobenius ((R.chi γ : ℚ[X]) * (γ • x.2)) =
          (R.chi γ : ℚ[X]) * (γ • (3 * R.frobenius x.2))
        rw [map_mul, R.frob_chi, R.frobenius_comm_smul, smul_mul',
          show γ • (3 : ℚ[X]) = 3 from by
            change polyFrob (RingHom.id ℚ) _ (Polynomial.C (3 : ℚ)) = _; rw [polyFrob_C]; rfl]
        ring)
      nabla := { toFun := fun x ↦ (R.nabla x.1 + R.periodT * x.2, R.nabla x.2), map_zero' := by simp
                 map_add' := fun _ _ ↦ Prod.ext (by simp [mul_add]; ring) (map_add ..) }
      nabla_smul := fun a x ↦ Prod.ext
        (by change R.periodT * R.deriv (a * x.1) + R.periodT * (a * x.2) =
              R.periodT * R.deriv a * x.1 + a * (R.periodT * R.deriv x.1 + R.periodT * x.2)
            rw [R.deriv_mul]; ring)
        (by change R.periodT * R.deriv (a * x.2) =
              R.periodT * R.deriv a * x.2 + a * (R.periodT * R.deriv x.2); rw [R.deriv_mul]; ring)
      nabla_frob := fun x ↦ Prod.ext
        (by change R.periodT * R.deriv (R.frobenius x.1) + R.periodT * (3 * R.frobenius x.2) =
              R.frobenius (R.periodT * R.deriv x.1 + R.periodT * x.2)
            rw [map_add, ← R.nabla_comm_frob, map_mul, R.frob_periodT]; ring)
        (by change R.periodT * Polynomial.derivative (3 * R.frobenius x.2) =
              3 * R.frobenius (R.periodT * R.deriv x.2)
            rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add]
            change R.periodT * (3 * R.deriv (R.frobenius x.2)) = _; rw [← R.nabla_comm_frob]; ring)
      nabla_gamma := fun γ x ↦ Prod.ext
        (by change R.periodT * R.deriv (γ • x.1) + R.periodT * ((R.chi γ : ℚ[X]) * (γ • x.2)) =
              γ • (R.periodT * R.deriv x.1 + R.periodT * x.2)
            rw [smul_add, ← R.nabla_comm_smul, smul_mul', R.smul_periodT]; ring)
        (by change R.periodT * Polynomial.derivative ((R.chi γ : ℚ[X]) * (γ • x.2)) =
              (R.chi γ : ℚ[X]) * (γ • (R.periodT * R.deriv x.2))
            rw [hchi_eq, Polynomial.derivative_C_mul, ← hchi_eq]
            change R.periodT * ((R.chi γ : ℚ[X]) * R.deriv (γ • x.2)) = _
            rw [← R.nabla_comm_smul]; ring) }
  have ht : ∀ x y : ℚ[X] × ℚ[X], R.periodT • x = R.periodT • y → x = y := fun _ _ h ↦
    Prod.ext (mul_left_cancel₀ Polynomial.X_ne_zero (congrArg Prod.fst h))
      (mul_left_cancel₀ Polynomial.X_ne_zero (congrArg Prod.snd h))
  have hreg : ∀ x, ∃ y, M.nabla x = R.periodT • y := fun x ↦
    ⟨(R.deriv x.1 + x.2, R.deriv x.2),
      Prod.ext (by change R.periodT * R.deriv x.1 + R.periodT * x.2 =
        R.periodT * (R.deriv x.1 + x.2); ring) rfl⟩
  exact ⟨polyMulZAction, R, M, ht, hreg,
    fun h ↦ by rw [hchi_eq] at h; have := congrArg (Polynomial.eval 0) h; norm_num at this,
    ht _ _ (by rw [bergerDiffModule_periodT_smul]; simp [M, R, polyDiffPhiGammaRing]),
    ht _ _ (by rw [bergerDiffModule_periodT_smul]; simp [M, R, polyDiffPhiGammaRing])⟩
/-- Concrete `p = 3` ground witness for `isNilpotent_of_semilinear_frob_comm` on $\mathbb{Q}^2$. -/
theorem ground_witness_auto_nilpotency_rankTwo :
    ∃ (φ : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)) (N : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)),
      (∀ w, N (φ w) = (3 : ℚ) • φ (N w)) ∧ IsNilpotent N ∧ N ≠ 0 ∧ N ^ 2 = 0 := by
  let φ : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.1, 3 * x.2), invFun := fun x ↦ (x.1, x.2 / 3)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp; ring
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp [mul_add])
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp; ring) }
  let N : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.2, 0), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hcomm : ∀ w, N (φ w) = (3 : ℚ) • φ (N w) := fun ⟨_, _⟩ ↦
    Prod.ext rfl (by change (0 : ℚ) = 3 * (3 * 0); norm_num)
  exact ⟨φ, N, hcomm, isNilpotent_of_semilinear_frob_comm (σ := RingEquiv.refl ℚ) (f := 1) one_pos
    (fun _ ↦ rfl) φ (p := 3) (by omega) N hcomm,
    fun h ↦ by have := congrArg Prod.fst (DFunLike.congr_fun h (0, 1)); simp [N] at this,
    LinearMap.ext fun ⟨_, _⟩ ↦ by simp [N, pow_two]⟩
/-- **Sharpness (Sec. 1)**: actual `PhiGammaNablaModule` over $\mathbb{Q}[X]$ with Sen weight $1$
where `ht` holds yet $\nabla(1) = 1$ fails divisibility by $t = X$. -/
theorem not_hasRegularConnection_of_nonzero_sen_weight :
    ∃ (_ : MulSemiringAction (Multiplicative ℤ) ℚ[X])
      (R : DiffPhiGammaRing ℚ[X] (Multiplicative ℤ) 3) (M : PhiGammaNablaModule R ℚ[X]),
      (∀ x y : ℚ[X], R.periodT • x = R.periodT • y → x = y) ∧
      ¬ (∀ x : ℚ[X], ∃ y : ℚ[X], M.nabla x = R.periodT • y) := by
  let _ := polyMulZAction
  let R : DiffPhiGammaRing ℚ[X] (Multiplicative ℤ) 3 := polyDiffPhiGammaRing
  let M : PhiGammaNablaModule R ℚ[X] :=
    { frobenius := { toFun := R.frobenius, map_add' := map_add _, map_smul' := map_mul _ }
      gammaAct :=
        { toFun := fun γ ↦ { toFun := (γ • ·), map_zero' := smul_zero _, map_add' := smul_add _ }
          map_one' := AddMonoidHom.ext fun _ ↦ one_smul ..
          map_mul' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ mul_smul .. }
      gammaAct_smul := smul_mul', frobenius_comm_gammaAct := R.frobenius_comm_smul
      nabla := { toFun := fun x ↦ R.nabla x + x, map_zero' := by simp
                 map_add' := fun _ _ ↦ by simp [map_add]; ring }
      nabla_smul := fun a x ↦ by
        change R.periodT * R.deriv (a * x) + a * x =
          R.periodT * R.deriv a * x + a * (R.periodT * R.deriv x + x); rw [R.deriv_mul]; ring
      nabla_frob := fun x ↦ by
        change R.periodT * R.deriv (R.frobenius x) + R.frobenius x =
          R.frobenius (R.periodT * R.deriv x + x); rw [map_add, ← R.nabla_comm_frob]
      nabla_gamma := fun γ x ↦ by
        change R.periodT * R.deriv (γ • x) + γ • x = γ • (R.periodT * R.deriv x + x)
        rw [smul_add, ← R.nabla_comm_smul] }
  refine ⟨polyMulZAction, R, M, fun _ _ h ↦ mul_left_cancel₀ Polynomial.X_ne_zero h, fun hreg ↦ ?_⟩
  obtain ⟨y, hy⟩ := hreg 1; have h0 := congrArg (Polynomial.eval 0) hy
  simp [M, R, polyDiffPhiGammaRing] at h0
/-- **Sharpness (Sec. 2)**: at $p = 1$, $N = \mathrm{id}$ commutes with $\varphi = \mathrm{id}$
yet is not nilpotent. -/
theorem not_isNilpotent_of_p_eq_one :
    let φ : ℚ ≃ₗ[ℚ] ℚ := LinearEquiv.refl ℚ ℚ
    (∀ w : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (φ w) = (1 : ℚ) • φ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ) w)) ∧
      ¬ IsNilpotent (LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  ⟨fun w ↦ by change w = (1 : ℚ) • w; simp, fun ⟨n, hn⟩ ↦ one_ne_zero (by
    rw [show (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 1 from rfl, one_pow] at hn
    exact DFunLike.congr_fun hn (1 : ℚ))⟩
end PhiGammaAndBstWitnesses
end PaperLib.BergerPotSemistable
end
