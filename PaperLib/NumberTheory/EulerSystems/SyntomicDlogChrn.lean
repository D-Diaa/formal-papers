/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
/-!
# Syntomic Logarithmic Differentials, Cup Products, and $K_2$ Chern Symbols
Fontaine--Messing syntomic cohomology in degrees $1$ and $2$ (Fontaine--Messing 1987, Sec. II--III)
and Kato's multiplicative syntomic $K_2$ Chern symbol and Soulé étale comparison (Kato 2004,
Astérisque **295**, Sec. 12.2--12.4).
-/
@[expose] public section
noncomputable section
namespace PaperLib.NumberTheory.EulerSystems.SyntomicDlogChrn
universe u v w t u' v' w'
/-! ### Section 1: Logarithmic Differentials and Exterior Wedge Calculus -/
section LogarithmicDifferential
variable {R : Type u} {A : Type v} {Ω : Type w} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup Ω] [Module R Ω] [Module A Ω]
/-- Logarithmic differential $\mathrm{dlog}_D(u) = u^{-1} D(u)$ of a unit $u \in A^\times$. -/
def dlog (D : Derivation R A Ω) (u : Aˣ) : Ω := (↑u⁻¹ : A) • D (↑u : A)
/-- The logarithmic differential of $1 \in A^\times$ vanishes. -/
@[scoped simp] theorem dlog_one (D : Derivation R A Ω) : dlog D 1 = 0 := by
  unfold dlog
  rw [inv_one, Units.val_one, D.map_one_eq_zero, smul_zero]
/-- Multiplicative law $\mathrm{dlog}_D(uv) = \mathrm{dlog}_D(u) + \mathrm{dlog}_D(v)$. -/
theorem dlog_mul (D : Derivation R A Ω) (u v : Aˣ) : dlog D (u * v) = dlog D u + dlog D v := by
  unfold dlog
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, D.leibniz, smul_add, smul_smul, smul_smul]
  have hu : (↑v⁻¹ : A) * (↑u⁻¹ : A) * (↑u : A) = (↑v⁻¹ : A) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hv : (↑v⁻¹ : A) * (↑u⁻¹ : A) * (↑v : A) = (↑u⁻¹ : A) := by
    calc
      (↑v⁻¹ : A) * (↑u⁻¹ : A) * (↑v : A) = (↑u⁻¹ : A) * ((↑v⁻¹ : A) * (↑v : A)) := by ring
      _ = (↑u⁻¹ : A) := by rw [Units.inv_mul, mul_one]
  rw [hu, hv, add_comm]
/-- Bundled additive homomorphism $\mathrm{dlog}_D : \mathrm{Additive}(A^\times) \to^+ \Omega$. -/
def dlogHom (D : Derivation R A Ω) : Additive Aˣ →+ Ω :=
  ⟨⟨fun u ↦ dlog D (Additive.toMul u), dlog_one D⟩, fun u v ↦
    dlog_mul D (Additive.toMul u) (Additive.toMul v)⟩
/-- Evaluation of `dlogHom D` on `Additive.ofMul u`. -/
@[scoped simp] theorem dlogHom_ofMul (D : Derivation R A Ω) (u : Aˣ) :
    dlogHom D (Additive.ofMul u) = dlog D u := rfl
/-- Inversion rule $\mathrm{dlog}_D(u^{-1}) = -\mathrm{dlog}_D(u)$. -/
@[scoped simp] theorem dlog_inv (D : Derivation R A Ω) (u : Aˣ) : dlog D u⁻¹ = -dlog D u :=
  map_neg (dlogHom D) (Additive.ofMul u)
/-- Natural-power rule $\mathrm{dlog}_D(u^n) = n \cdot \mathrm{dlog}_D(u)$. -/
@[scoped simp] theorem dlog_pow (D : Derivation R A Ω) (u : Aˣ) (n : ℕ) :
    dlog D (u ^ n) = n • dlog D u := map_nsmul (dlogHom D) n (Additive.ofMul u)
end LogarithmicDifferential
private theorem update_twoPair_zero {Ω : Type w} (ω₁ ω₂ x : Ω) :
    Function.update (fun i : Fin 2 ↦ if i = 0 then ω₁ else ω₂) 0 x =
      (fun i : Fin 2 ↦ if i = 0 then x else ω₂) :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ Subsingleton.elim j 0 ▸ rfl) i
private theorem update_twoPair_one {Ω : Type w} (ω₁ ω₂ y : Ω) :
    Function.update (fun i : Fin 2 ↦ if i = 0 then ω₁ else ω₂) 1 y =
      (fun i : Fin 2 ↦ if i = 0 then ω₁ else y) :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ Subsingleton.elim j 0 ▸ rfl) i
private theorem twoPair_comp_swap {Ω : Type w} (ω₁ ω₂ : Ω) :
    (fun i : Fin 2 ↦ if i = 0 then ω₁ else ω₂) ∘ Equiv.swap (0 : Fin 2) 1 =
      (fun i : Fin 2 ↦ if i = 0 then ω₂ else ω₁) :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ Subsingleton.elim j 0 ▸ rfl) i
section ExteriorWedge
variable {A : Type u} {Ω₁ : Type v} {Ω₂ : Type w} [CommRing A]
variable [AddCommGroup Ω₁] [Module A Ω₁] [AddCommGroup Ω₂] [Module A Ω₂]
/-- Binary exterior wedge $\omega_1 \wedge_W \omega_2$ of an alternating $2$-form map $W$. -/
def wedgeTwo (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω₁ ω₂ : Ω₁) : Ω₂ :=
  W (fun i : Fin 2 ↦ if i = 0 then ω₁ else ω₂)
/-- Alternating self-annihilation $\omega \wedge_W \omega = 0$. -/
@[scoped simp] theorem wedgeTwo_self (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω : Ω₁) : wedgeTwo W ω ω = 0 :=
  W.map_eq_zero_of_eq (fun i : Fin 2 ↦ if i = 0 then ω else ω) (i := 0) (j := 1)
    rfl Fin.zero_ne_one
/-- Left additivity of `wedgeTwo`. -/
theorem wedgeTwo_add_left (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω₁ ω₂ η : Ω₁) :
    wedgeTwo W (ω₁ + ω₂) η = wedgeTwo W ω₁ η + wedgeTwo W ω₂ η := by
  simpa [wedgeTwo, update_twoPair_zero] using
    W.map_update_add (fun i ↦ if i = 0 then 0 else η) 0 ω₁ ω₂
/-- Right additivity of `wedgeTwo`. -/
theorem wedgeTwo_add_right (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω η₁ η₂ : Ω₁) :
    wedgeTwo W ω (η₁ + η₂) = wedgeTwo W ω η₁ + wedgeTwo W ω η₂ := by
  simpa [wedgeTwo, update_twoPair_one] using
    W.map_update_add (fun i ↦ if i = 0 then ω else 0) 1 η₁ η₂
/-- Left $A$-linearity of `wedgeTwo`. -/
theorem wedgeTwo_smul_left (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (a : A) (ω η : Ω₁) :
    wedgeTwo W (a • ω) η = a • wedgeTwo W ω η := by
  simpa [wedgeTwo, update_twoPair_zero] using
    W.map_update_smul (fun i ↦ if i = 0 then 0 else η) 0 a ω
/-- Right $A$-linearity of `wedgeTwo`. -/
theorem wedgeTwo_smul_right (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (a : A) (ω η : Ω₁) :
    wedgeTwo W ω (a • η) = a • wedgeTwo W ω η := by
  simpa [wedgeTwo, update_twoPair_one] using
    W.map_update_smul (fun i ↦ if i = 0 then ω else 0) 1 a η
private theorem wedgeTwo_neg_left (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω η : Ω₁) :
    wedgeTwo W (-ω) η = -wedgeTwo W ω η := by
  simpa [wedgeTwo, update_twoPair_zero] using W.map_update_neg (fun i ↦ if i = 0 then 0 else η) 0 ω
private theorem wedgeTwo_neg_right (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω η : Ω₁) :
    wedgeTwo W ω (-η) = -wedgeTwo W ω η := by
  simpa [wedgeTwo, update_twoPair_one] using W.map_update_neg (fun i ↦ if i = 0 then ω else 0) 1 η
private theorem wedgeTwo_sub_left (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω₁ ω₂ η : Ω₁) :
    wedgeTwo W (ω₁ - ω₂) η = wedgeTwo W ω₁ η - wedgeTwo W ω₂ η := by
  rw [sub_eq_add_neg, wedgeTwo_add_left, wedgeTwo_neg_left, ← sub_eq_add_neg]
private theorem wedgeTwo_sub_right (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω η₁ η₂ : Ω₁) :
    wedgeTwo W ω (η₁ - η₂) = wedgeTwo W ω η₁ - wedgeTwo W ω η₂ := by
  rw [sub_eq_add_neg, wedgeTwo_add_right, wedgeTwo_neg_right, ← sub_eq_add_neg]
/-- Skew-symmetry cancellation $\omega_1 \wedge_W \omega_2 + \omega_2 \wedge_W \omega_1 = 0$. -/
theorem wedgeTwo_add_swap (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (ω₁ ω₂ : Ω₁) :
    wedgeTwo W ω₁ ω₂ + wedgeTwo W ω₂ ω₁ = 0 := by
  simpa [wedgeTwo, twoPair_comp_swap] using
    W.map_add_swap (fun i ↦ if i = 0 then ω₁ else ω₂) Fin.zero_ne_one
end ExteriorWedge
section DlogWedge
variable {R : Type u} {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t} [CommRing R] [CommRing A]
variable [Algebra R A] [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁] [AddCommGroup Ω₂] [Module A Ω₂]
/-- Exterior wedge vanishing $\mathrm{dlog}_D(u) \wedge_W \mathrm{dlog}_D(u^k) = 0$. -/
theorem wedgeTwo_dlog_pow (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂) (D : Derivation R A Ω₁) (u : Aˣ) (k : ℕ) :
    wedgeTwo W (dlog D u) (dlog D (u ^ k)) = 0 := by
  rw [dlog_pow, ← Nat.cast_smul_eq_nsmul A, wedgeTwo_smul_right, wedgeTwo_self, smul_zero]
/-- Differential Steinberg $2$-form identity when $u + v = 1$. -/
theorem wedgeTwo_dlog_eq_zero_of_add_eq_one (W : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂)
    (D : Derivation R A Ω₁) {u v : Aˣ} (huv : (u : A) + (v : A) = 1) :
    wedgeTwo W (dlog D u) (dlog D v) = 0 := by
  have hdv : D (v : A) = -D (u : A) := by
    have hsum : D ((u : A) + (v : A)) = 0 := by rw [huv, D.map_one_eq_zero]
    rw [D.map_add] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hdlog : dlog D v = -(((↑v⁻¹ : A) * (u : A)) • dlog D u) := by
    unfold dlog
    rw [hdv, smul_neg, smul_smul, mul_assoc, Units.mul_inv, mul_one]
  rw [hdlog, wedgeTwo_neg_right, wedgeTwo_smul_right, wedgeTwo_self, smul_zero, neg_zero]
end DlogWedge
/-- Skew-symmetry predicate $B(x, y) = -B(y, x)$ for an $R$-bilinear map. -/
def IsSkewSymmetricBilinear {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) : Prop := ∀ x y : M, B x y = -B y x
/-- When $2 \in R^\times$, skew-symmetry $B(x, y) = -B(y, x)$ forces $B(x, x) = 0$. -/
theorem skew_self_eq_zero_of_invertible_two {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h2 : IsUnit (2 : R)) {B : M →ₗ[R] M →ₗ[R] N} (hB : IsSkewSymmetricBilinear B)
    (x : M) : B x x = 0 := by
  rcases h2 with ⟨u2, hu2⟩
  have htwo : (2 : R) • B x x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hB x x)
  calc
    B x x = (↑u2⁻¹ : R) • ((2 : R) • B x x) := by
      rw [← mul_smul, ← hu2, Units.inv_mul, one_smul]
    _ = 0 := by rw [htwo, smul_zero]
/-- Promotion of an $R$-bilinear map $B$ with $B(x, x) = 0$ to an `AlternatingMap` on `Fin 2`. -/
def alternatingOfDiagZeroBilinear {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hdiag : ∀ x : M, B x x = 0) : M [⋀^Fin 2]→ₗ[R] N where
  toFun v := B (v 0) (v 1)
  map_update_add' m i x y :=
    (fun (u0 : ∀ z, B (Function.update m 0 z 0) (Function.update m 0 z 1) = B z (m 1))
        (u1 : ∀ z, B (Function.update m (Fin.succ 0) z 0)
          (Function.update m (Fin.succ 0) z 1) = B (m 0) z) ↦
      Fin.cases
        ((u0 (x + y)).trans ((LinearMap.congr_fun (B.map_add x y) (m 1)).trans
          (congrArg₂ (· + ·) (u0 x).symm (u0 y).symm)))
        (fun j ↦ Subsingleton.elim j 0 ▸ ((u1 (x + y)).trans
          (((B (m 0)).map_add x y).trans (congrArg₂ (· + ·) (u1 x).symm (u1 y).symm)))) i)
      (fun z ↦ congrArg₂ (fun a b ↦ B a b) (Function.update_self 0 z m)
        (Function.update_of_ne (Fin.succ_ne_zero 0) z m))
      (fun z ↦ congrArg₂ (fun a b ↦ B a b)
        (Function.update_of_ne (Fin.succ_ne_zero 0).symm z m)
        (Function.update_self (Fin.succ 0) z m))
  map_update_smul' m i c x :=
    (fun (u0 : ∀ z, B (Function.update m 0 z 0) (Function.update m 0 z 1) = B z (m 1))
        (u1 : ∀ z, B (Function.update m (Fin.succ 0) z 0)
          (Function.update m (Fin.succ 0) z 1) = B (m 0) z) ↦
      Fin.cases
        ((u0 (c • x)).trans ((LinearMap.congr_fun (B.map_smul c x) (m 1)).trans
          (congrArg (c • ·) (u0 x).symm)))
        (fun j ↦ Subsingleton.elim j 0 ▸ ((u1 (c • x)).trans
          (((B (m 0)).map_smul c x).trans (congrArg (c • ·) (u1 x).symm)))) i)
      (fun z ↦ congrArg₂ (fun a b ↦ B a b) (Function.update_self 0 z m)
        (Function.update_of_ne (Fin.succ_ne_zero 0) z m))
      (fun z ↦ congrArg₂ (fun a b ↦ B a b)
        (Function.update_of_ne (Fin.succ_ne_zero 0).symm z m)
        (Function.update_self (Fin.succ 0) z m))
  map_eq_zero_of_eq' v i j :=
    Fin.cases
      (Fin.cases (fun _ hij ↦ (hij rfl).elim)
        (fun k ↦ Subsingleton.elim k 0 ▸ fun hv _ ↦
          (congrArg (fun a ↦ B a (v (Fin.succ 0))) hv).trans (hdiag (v (Fin.succ 0)))))
      (fun i₀ ↦ Subsingleton.elim i₀ 0 ▸
        Fin.cases
          (fun hv _ ↦ (congrArg (B (v 0)) hv).trans (hdiag (v 0)))
          (fun j₀ ↦ Subsingleton.elim j₀ 0 ▸ fun _ hij ↦ (hij rfl).elim))
      i j
/-- Evaluation of `wedgeTwo` on `alternatingOfDiagZeroBilinear`. -/
@[scoped simp] theorem wedgeTwo_alternatingOfDiagZero {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hdiag : ∀ x : M, B x x = 0) (x y : M) :
    wedgeTwo (alternatingOfDiagZeroBilinear B hdiag) x y = B x y := rfl
/-- Promotion of a skew-symmetric $R$-bilinear map to an `AlternatingMap` when $2 \in R^\times$. -/
def alternatingOfSkewBilinear {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h2 : IsUnit (2 : R)) (B : M →ₗ[R] M →ₗ[R] N)
    (hB : IsSkewSymmetricBilinear B) : M [⋀^Fin 2]→ₗ[R] N :=
  alternatingOfDiagZeroBilinear B (skew_self_eq_zero_of_invertible_two h2 hB)
/-- Evaluation of `wedgeTwo` on `alternatingOfSkewBilinear`. -/
@[scoped simp] theorem wedgeTwo_alternatingOfSkewBilinear {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h2 : IsUnit (2 : R)) (B : M →ₗ[R] M →ₗ[R] N) (hB : IsSkewSymmetricBilinear B) (x y : M) :
    wedgeTwo (alternatingOfSkewBilinear h2 B hB) x y = B x y := rfl
/-- Determinant $2 \times 2$ bilinear form $(x, y) \mapsto x_1 y_2 - x_2 y_1$ on $A \times A$. -/
def bivectorBilinear (A : Type u) [CommRing A] : (A × A) →ₗ[A] (A × A) →ₗ[A] A :=
  (LinearMap.lcomp A A (LinearMap.snd A A A) ∘ₗ LinearMap.mul A A ∘ₗ LinearMap.fst A A A) -
    (LinearMap.lcomp A A (LinearMap.fst A A A) ∘ₗ LinearMap.mul A A ∘ₗ LinearMap.snd A A A)
/-- `bivectorBilinear` is skew-symmetric over any commutative ring $A$. -/
theorem bivectorBilinear_isSkewSymmetric (A : Type u) [CommRing A] :
    IsSkewSymmetricBilinear (bivectorBilinear A) := fun x y ↦ by
  change x.1 * y.2 - x.2 * y.1 = -(y.1 * x.2 - y.2 * x.1)
  ring
/-- Canonical alternating $2$-form map $(x, y) \mapsto x_1 y_2 - x_2 y_1$ on $A \times A$. -/
def bivectorAltMap (A : Type u) [CommRing A] : (A × A) [⋀^Fin 2]→ₗ[A] A :=
  alternatingOfDiagZeroBilinear (bivectorBilinear A) (fun x ↦ sub_eq_zero.mpr (mul_comm x.1 x.2))
/-- Explicit evaluation of `wedgeTwo (bivectorAltMap A)` on pairs in $A \times A$. -/
@[scoped simp] theorem wedgeTwo_bivectorAltMap {A : Type u} [CommRing A] (x y : A × A) :
    wedgeTwo (bivectorAltMap A) x y = x.1 * y.2 - x.2 * y.1 := rfl
/-! ### Section 2: Fontaine--Messing Filtered Frobenius Syntomic Cocycles and Cup Product -/
/-- Truncated degree-$2$ Fontaine--Messing filtered Frobenius complex over an $R$-algebra $A$. -/
structure FilteredFrobeniusComplex (R : Type u) (A : Type v) (Ω₁ : Type w) (Ω₂ : Type t)
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁]
    [AddCommGroup Ω₂] [Module R Ω₂] [Module A Ω₂] where
  /-- Degree-$0$ exterior derivation $d^0 : A \to \Omega_1$. -/
  der₁ : Derivation R A Ω₁
  /-- Degree-$1$ exterior differential $d^1 : \Omega_1 \to_R \Omega_2$. -/
  der₂ : Ω₁ →ₗ[R] Ω₂
  /-- Exterior $2$-form wedge pairing $\wedge : \Omega_1 \times \Omega_1 \to \Omega_2$. -/
  wedge : Ω₁ [⋀^Fin 2]→ₗ[A] Ω₂
  /-- Ring Frobenius lift $\varphi_0 : A \to_R A$. -/
  frob₀ : A →ₐ[R] A
  /-- Weight-$1$ divided Frobenius operator $\varphi_1 : \Omega_1 \to_R \Omega_1$. -/
  frob₁ : Ω₁ →ₗ[R] Ω₁
  /-- Weight-$2$ divided Frobenius operator $\varphi_2 : \Omega_2 \to_R \Omega_2$. -/
  frob₂ : Ω₂ →ₗ[R] Ω₂
  /-- Underlying rational prime $p$ of the Frobenius lift. -/
  primeExp : ℕ
/-- Weight-$1$ syntomic $1$-cochain $(x_{\mathrm{dR}}, x_{\mathrm{cris}}) \in \Omega_1 \oplus A$. -/
structure SyntomicOneCochain (Ω₁ : Type w) (A : Type v) where
  /-- Filtered Hodge/de Rham $1$-form component $x_{\mathrm{dR}} \in \Omega_1$. -/
  drForm : Ω₁
  /-- Crystalline Frobenius-defect potential $x_{\mathrm{cris}} \in A$. -/
  crisPot : A
/-- Componentwise additive monoid structure on `SyntomicOneCochain Ω₁ A`. -/
scoped instance instAddZeroClassSyntomicOneCochain {Ω₁ : Type w} {A : Type v}
    [AddZeroClass Ω₁] [AddZeroClass A] : AddZeroClass (SyntomicOneCochain Ω₁ A) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.1 + y.1, x.2 + y.2⟩
  zero_add a := congrArg₂ SyntomicOneCochain.mk (zero_add a.1) (zero_add a.2)
  add_zero a := congrArg₂ SyntomicOneCochain.mk (add_zero a.1) (add_zero a.2)
/-- Weight-$2$ syntomic $2$-cochain $(w_{\mathrm{dR}}, w_{\mathrm{cris}})$ in degree $2$. -/
structure SyntomicTwoCochain (Ω₂ : Type t) (Ω₁ : Type w) where
  /-- Filtered Hodge/crystalline $2$-form component $w_{\mathrm{dR}} \in \Omega_2$. -/
  drTwoForm : Ω₂
  /-- Secondary $1$-form primitive component $w_{\mathrm{cris}} \in \Omega_1$. -/
  crisOneForm : Ω₁
/-- Componentwise additive group structure on `SyntomicTwoCochain Ω₂ Ω₁`. -/
scoped instance instAddCommGroupSyntomicTwoCochain {Ω₂ : Type t} {Ω₁ : Type w}
    [AddCommGroup Ω₂] [AddCommGroup Ω₁] : AddCommGroup (SyntomicTwoCochain Ω₂ Ω₁) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.1 + y.1, x.2 + y.2⟩
  neg x := ⟨-x.1, -x.2⟩
  sub x y := ⟨x.1 - y.1, x.2 - y.2⟩
  nsmul n x := ⟨n • x.1, n • x.2⟩
  zsmul n x := ⟨n • x.1, n • x.2⟩
  add_assoc a b c := congrArg₂ SyntomicTwoCochain.mk (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  zero_add a := congrArg₂ SyntomicTwoCochain.mk (zero_add a.1) (zero_add a.2)
  add_zero a := congrArg₂ SyntomicTwoCochain.mk (add_zero a.1) (add_zero a.2)
  nsmul_zero a := congrArg₂ SyntomicTwoCochain.mk (zero_smul ℕ a.1) (zero_smul ℕ a.2)
  nsmul_succ n a := congrArg₂ SyntomicTwoCochain.mk (succ_nsmul a.1 n) (succ_nsmul a.2 n)
  sub_eq_add_neg a b :=
    congrArg₂ SyntomicTwoCochain.mk (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)
  zsmul_zero' a := congrArg₂ SyntomicTwoCochain.mk (zero_zsmul a.1) (zero_zsmul a.2)
  zsmul_succ' n a := congrArg₂ SyntomicTwoCochain.mk
    (SubNegMonoid.zsmul_succ' n a.1) (SubNegMonoid.zsmul_succ' n a.2)
  zsmul_neg' n a := congrArg₂ SyntomicTwoCochain.mk
    (SubNegMonoid.zsmul_neg' n a.1) (SubNegMonoid.zsmul_neg' n a.2)
  neg_add_cancel a := congrArg₂ SyntomicTwoCochain.mk (neg_add_cancel a.1) (neg_add_cancel a.2)
  add_comm a b := congrArg₂ SyntomicTwoCochain.mk (add_comm a.1 b.1) (add_comm a.2 b.2)
/-- Invertible element $u \in A^\times$ with Frobenius ratio defect $\theta_u$ and $\delta_u$. -/
structure SyntomicUnitLift (A : Type v) [CommRing A] where
  /-- Underlying multiplicative unit $u \in A^\times$. -/
  unitVal : Aˣ
  /-- Multiplicative Frobenius defect $\theta_u$ in $\varphi_0(u) = u^p(1 + p\theta_u)$. -/
  frobRatioDefect : A
  /-- Logarithmic potential $\delta_u$ in $(1 - \varphi_1)\mathrm{dlog}(u) = d^0(\delta_u)$. -/
  logDefect : A
/-- Multiplication of Frobenius-lifted units at prime exponent $p$. -/
def syntomicUnitLiftMul {A : Type v} [CommRing A] (p : ℕ)
    (u v : SyntomicUnitLift A) : SyntomicUnitLift A :=
  ⟨u.unitVal * v.unitVal,
    u.frobRatioDefect + v.frobRatioDefect + (p : A) * u.frobRatioDefect * v.frobRatioDefect,
    u.logDefect + v.logDefect⟩
/-- Crystalline $2$-form projection $\pi_{\mathrm{cris}}(w_{\mathrm{dR}}, w_{\mathrm{cris}})$. -/
def crystallineProj {Ω₂ : Type t} {Ω₁ : Type w} [AddCommGroup Ω₂] [AddCommGroup Ω₁] :
    SyntomicTwoCochain Ω₂ Ω₁ →+ Ω₂ where
  toFun w := w.drTwoForm
  map_zero' := rfl
  map_add' w₁ w₂ := Eq.refl (w₁.drTwoForm + w₂.drTwoForm)
section SyntomicComplex
variable {R : Type u} {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t} [CommRing R] [CommRing A]
variable [Algebra R A] [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁] [AddCommGroup Ω₂]
variable [Module R Ω₂] [Module A Ω₂]
/-- Exterior differential axioms $d^1 \circ d^0 = 0$ and the graded Leibniz rule. -/
def IsDeRhamExteriorComplex (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : Prop :=
  (∀ a : A, C.der₂ (C.der₁ a) = 0) ∧
  (∀ (a : A) (ω : Ω₁), C.der₂ (a • ω) = wedgeTwo C.wedge (C.der₁ a) ω + a • C.der₂ ω)
/-- Divided Frobenius compatibility on `FilteredFrobeniusComplex`. -/
def IsFrobeniusWedgeCompatible (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : Prop :=
  Nat.Prime C.primeExp ∧ (∀ (a : A) (ω : Ω₁), C.frob₁ (a • ω) = C.frob₀ a • C.frob₁ ω) ∧
  (∀ ω₁ ω₂ : Ω₁, C.frob₂ (wedgeTwo C.wedge ω₁ ω₂) = wedgeTwo C.wedge (C.frob₁ ω₁) (C.frob₁ ω₂))
/-- Full Fontaine--Messing coherence predicate on `FilteredFrobeniusComplex`. -/
def IsFilteredFrobeniusComplex (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : Prop :=
  IsDeRhamExteriorComplex C ∧ IsFrobeniusWedgeCompatible C
/-- Every logarithmic differential $\mathrm{dlog}_{d^0}(u)$ is closed under $d^1$. -/
theorem der₂_dlog_eq_zero {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hDR : IsDeRhamExteriorComplex C) (u : Aˣ) : C.der₂ (dlog C.der₁ u) = 0 := by
  have hInvDer : C.der₁ (↑u⁻¹ : A) = -(((↑u⁻¹ : A) * (↑u⁻¹ : A)) • C.der₁ (u : A)) := by
    have hone : C.der₁ ((u : A) * (↑u⁻¹ : A)) = 0 := by rw [Units.mul_inv, C.der₁.map_one_eq_zero]
    rw [C.der₁.leibniz] at hone
    have hmul : (↑u⁻¹ : A) • ((u : A) • C.der₁ (↑u⁻¹ : A) + (↑u⁻¹ : A) • C.der₁ (u : A)) = 0 := by
      rw [hone, smul_zero]
    rw [smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  unfold dlog
  rw [hDR.2 (↑u⁻¹ : A) (C.der₁ (u : A)), hDR.1 (u : A), smul_zero, add_zero]
  rw [hInvDer, wedgeTwo_neg_left, wedgeTwo_smul_left, wedgeTwo_self, smul_zero, neg_zero]
/-- Syntomic $1$-cocycle predicate: $d^1(x_{\mathrm{dR}}) = 0$ and Frobenius-potential match. -/
def IsSyntomicOneCocycle (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (x : SyntomicOneCochain Ω₁ A) : Prop :=
  C.der₂ x.drForm = 0 ∧ x.drForm - C.frob₁ x.drForm = C.der₁ x.crisPot
/-- Syntomic $2$-cocycle predicate: $(1 - \varphi_2)(w_{\mathrm{dR}}) = d^1(w_{\mathrm{cris}})$. -/
def IsSyntomicTwoCocycle (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (w : SyntomicTwoCochain Ω₂ Ω₁) : Prop :=
  w.drTwoForm - C.frob₂ w.drTwoForm = C.der₂ w.crisOneForm
/-- Syntomic $1$-cocycles are closed under addition. -/
theorem isSyntomicOneCocycle_add {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {x y : SyntomicOneCochain Ω₁ A}
    (hx : IsSyntomicOneCocycle C x) (hy : IsSyntomicOneCocycle C y) :
    IsSyntomicOneCocycle C (x + y) := by
  refine ⟨by
    change C.der₂ (x.drForm + y.drForm) = 0
    rw [map_add, hx.1, hy.1, add_zero], ?_⟩
  change (x.drForm + y.drForm) - C.frob₁ (x.drForm + y.drForm) = C.der₁ (x.crisPot + y.crisPot)
  rw [map_add, C.der₁.map_add, ← hx.2, ← hy.2]
  abel
/-- Syntomic $2$-cocycles are closed under addition. -/
theorem isSyntomicTwoCocycle_add {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {w₁ w₂ : SyntomicTwoCochain Ω₂ Ω₁}
    (hw₁ : IsSyntomicTwoCocycle C w₁) (hw₂ : IsSyntomicTwoCocycle C w₂) :
    IsSyntomicTwoCocycle C (w₁ + w₂) := by
  change (w₁.drTwoForm + w₂.drTwoForm) - C.frob₂ (w₁.drTwoForm + w₂.drTwoForm) =
    C.der₂ (w₁.crisOneForm + w₂.crisOneForm)
  rw [map_add, map_add, ← hw₁, ← hw₂]
  abel
/-- Coherence predicate linking a `SyntomicUnitLift` to $(\varphi_0, \varphi_1, d^0, p)$. -/
def IsSyntomicUnitLift (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u : SyntomicUnitLift A) : Prop :=
  C.frob₀ (u.unitVal : A) =
    (u.unitVal : A) ^ C.primeExp * (1 + (C.primeExp : A) * u.frobRatioDefect) ∧
  dlog C.der₁ u.unitVal - C.frob₁ (dlog C.der₁ u.unitVal) = C.der₁ u.logDefect
/-- `syntomicUnitLiftMul` preserves `IsSyntomicUnitLift`. -/
theorem isSyntomicUnitLift_mul {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {u v : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) (hv : IsSyntomicUnitLift C v) :
    IsSyntomicUnitLift C (syntomicUnitLiftMul C.primeExp u v) := by
  refine ⟨by
    simp only [syntomicUnitLiftMul, Units.val_mul, map_mul, hu.1, hv.1, mul_pow]
    ring, ?_⟩
  simp only [syntomicUnitLiftMul, dlog_mul, map_add, C.der₁.map_add, ← hu.2, ← hv.2]
  abel
/-- First syntomic Chern cochain $c_1^{\mathrm{syn}}(u) = (\mathrm{dlog}(u), \delta_u)$. -/
def firstSyntomicChern (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u : SyntomicUnitLift A) :
    SyntomicOneCochain Ω₁ A := ⟨dlog C.der₁ u.unitVal, u.logDefect⟩
/-- Additivity $c_1^{\mathrm{syn}}(u \cdot v) = c_1^{\mathrm{syn}}(u) + c_1^{\mathrm{syn}}(v)$. -/
theorem firstSyntomicChern_mul (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u v : SyntomicUnitLift A) :
    firstSyntomicChern C (syntomicUnitLiftMul C.primeExp u v) =
      firstSyntomicChern C u + firstSyntomicChern C v :=
  congrArg₂ SyntomicOneCochain.mk (dlog_mul C.der₁ u.unitVal v.unitVal) rfl
/-- $c_1^{\mathrm{syn}}(u)$ is a syntomic $1$-cocycle for every coherent Frobenius-lifted unit. -/
theorem firstSyntomicChern_isOneCocycle {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hDR : IsDeRhamExteriorComplex C) {u : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) :
    IsSyntomicOneCocycle C (firstSyntomicChern C u) := ⟨der₂_dlog_eq_zero hDR u.unitVal, hu.2⟩
/-- Syntomic cup product $x \cup_{\mathrm{syn}} y$ into `SyntomicTwoCochain Ω₂ Ω₁`. -/
def syntomicCup (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (x y : SyntomicOneCochain Ω₁ A) : SyntomicTwoCochain Ω₂ Ω₁ :=
  ⟨wedgeTwo C.wedge x.drForm y.drForm, x.crisPot • y.drForm - y.crisPot • C.frob₁ x.drForm⟩
/-- Cochain-level crystalline projection of cup products of first syntomic Chern cochains. -/
theorem crystallineProj_cup_firstSyntomicChern
    (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u v : SyntomicUnitLift A) :
    crystallineProj (syntomicCup C (firstSyntomicChern C u) (firstSyntomicChern C v)) =
      wedgeTwo C.wedge (dlog C.der₁ u.unitVal) (dlog C.der₁ v.unitVal) := rfl
/-- Left additivity of `syntomicCup`. -/
theorem syntomicCup_add_left (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (x₁ x₂ y : SyntomicOneCochain Ω₁ A) :
    syntomicCup C (x₁ + x₂) y = syntomicCup C x₁ y + syntomicCup C x₂ y := by
  refine congrArg₂ SyntomicTwoCochain.mk
    (wedgeTwo_add_left C.wedge x₁.drForm x₂.drForm y.drForm) ?_
  change (x₁.crisPot + x₂.crisPot) • y.drForm - y.crisPot • C.frob₁ (x₁.drForm + x₂.drForm) =
    (x₁.crisPot • y.drForm - y.crisPot • C.frob₁ x₁.drForm) +
      (x₂.crisPot • y.drForm - y.crisPot • C.frob₁ x₂.drForm)
  rw [add_smul, map_add, smul_add]
  abel
/-- Right additivity of `syntomicCup`. -/
theorem syntomicCup_add_right (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (x y₁ y₂ : SyntomicOneCochain Ω₁ A) :
    syntomicCup C x (y₁ + y₂) = syntomicCup C x y₁ + syntomicCup C x y₂ := by
  refine congrArg₂ SyntomicTwoCochain.mk
    (wedgeTwo_add_right C.wedge x.drForm y₁.drForm y₂.drForm) ?_
  change x.crisPot • (y₁.drForm + y₂.drForm) - (y₁.crisPot + y₂.crisPot) • C.frob₁ x.drForm =
    (x.crisPot • y₁.drForm - y₁.crisPot • C.frob₁ x.drForm) +
      (x.crisPot • y₂.drForm - y₂.crisPot • C.frob₁ x.drForm)
  rw [smul_add, add_smul]
  abel
/-- `syntomicCup` maps pairs of syntomic $1$-cocycles into syntomic $2$-cocycles. -/
theorem syntomicCup_isTwoCocycle {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hC : IsFilteredFrobeniusComplex C) {x y : SyntomicOneCochain Ω₁ A}
    (hx : IsSyntomicOneCocycle C x) (hy : IsSyntomicOneCocycle C y) :
    IsSyntomicTwoCocycle C (syntomicCup C x y) := by
  unfold IsSyntomicTwoCocycle syntomicCup
  dsimp only
  have hdfrobx : C.der₂ (C.frob₁ x.drForm) = 0 := by
    have hsub : C.der₂ (x.drForm - C.frob₁ x.drForm) = 0 := by rw [hx.2, hC.1.1 x.crisPot]
    rw [map_sub, hx.1, zero_sub, neg_eq_zero] at hsub
    exact hsub
  rw [map_sub, hC.1.2 x.crisPot y.drForm, hy.1, smul_zero, add_zero]
  rw [hC.1.2 y.crisPot (C.frob₁ x.drForm), hdfrobx, smul_zero, add_zero]
  rw [hC.2.2.2 x.drForm y.drForm, ← hx.2, ← hy.2]
  have hswap := eq_neg_of_add_eq_zero_right
    (wedgeTwo_add_swap C.wedge (C.frob₁ x.drForm) (y.drForm - C.frob₁ y.drForm))
  have htel : wedgeTwo C.wedge (x.drForm - C.frob₁ x.drForm) y.drForm -
      wedgeTwo C.wedge (y.drForm - C.frob₁ y.drForm) (C.frob₁ x.drForm) =
      wedgeTwo C.wedge x.drForm y.drForm -
      wedgeTwo C.wedge (C.frob₁ x.drForm) (C.frob₁ y.drForm) := by
    rw [wedgeTwo_sub_left, hswap, sub_neg_eq_add, wedgeTwo_sub_right]
    abel
  exact htel.symm
/-- Graded skew-symmetry coboundary formula for `syntomicCup` on $1$-cocycles. -/
theorem syntomicCup_add_swap_eq_coboundary {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {x y : SyntomicOneCochain Ω₁ A}
    (hx : IsSyntomicOneCocycle C x) (hy : IsSyntomicOneCocycle C y) :
    syntomicCup C x y + syntomicCup C y x = ⟨0, C.der₁ (x.crisPot * y.crisPot)⟩ := by
  refine congrArg₂ SyntomicTwoCochain.mk (wedgeTwo_add_swap C.wedge x.drForm y.drForm) ?_
  change (x.crisPot • y.drForm - y.crisPot • C.frob₁ x.drForm) +
      (y.crisPot • x.drForm - x.crisPot • C.frob₁ y.drForm) = C.der₁ (x.crisPot * y.crisPot)
  have hrearr : (x.crisPot • y.drForm - y.crisPot • C.frob₁ x.drForm) +
      (y.crisPot • x.drForm - x.crisPot • C.frob₁ y.drForm) =
      x.crisPot • (y.drForm - C.frob₁ y.drForm) + y.crisPot • (x.drForm - C.frob₁ x.drForm) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hrearr, hx.2, hy.2, C.der₁.leibniz]
/-! ### Section 3: Multiplicative Syntomic $K_2$ Symbol and Étale Period Compatibility -/
/-- Weight-$2$ syntomic coboundary map $\partial_{\mathrm{syn},2}^1(a) = (0, d^0(a))$. -/
def syntomicCoboundaryHom (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    A →+ SyntomicTwoCochain Ω₂ Ω₁ where
  toFun a := ⟨0, C.der₁ a⟩
  map_zero' := congrArg₂ SyntomicTwoCochain.mk rfl C.der₁.map_zero
  map_add' a b := congrArg₂ SyntomicTwoCochain.mk (zero_add (0 : Ω₂)).symm (C.der₁.map_add a b)
/-- Every weight-$2$ coboundary $(0, d^0(a))$ is a syntomic $2$-cocycle. -/
theorem syntomicCoboundary_isTwoCocycle {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hDR : IsDeRhamExteriorComplex C) (a : A) :
    IsSyntomicTwoCocycle C (syntomicCoboundaryHom C a) := by
  change (0 : Ω₂) - C.frob₂ 0 = C.der₂ (C.der₁ a)
  rw [map_zero, sub_zero, hDR.1 a]
/-- Degree-$2$ syntomic quotient group $H^2_{\mathrm{syn}}(C)$ modulo coboundaries. -/
def SyntomicH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : Type (max t w) :=
  SyntomicTwoCochain Ω₂ Ω₁ ⧸ (syntomicCoboundaryHom C).range
/-- Quotient abelian group structure on `SyntomicH2 C`. -/
scoped instance instAddCommGroupSyntomicH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    AddCommGroup (SyntomicH2 C) :=
  QuotientAddGroup.Quotient.addCommGroup (syntomicCoboundaryHom C).range
/-- Quotient map $[-]_{\mathrm{syn}} : \Omega_2 \oplus \Omega_1 \to^+ H^2_{\mathrm{syn}}(C)$. -/
def toSyntomicH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    SyntomicTwoCochain Ω₂ Ω₁ →+ SyntomicH2 C := QuotientAddGroup.mk' (syntomicCoboundaryHom C).range
/-- Coboundaries vanish in `SyntomicH2 C`. -/
@[scoped simp] theorem toSyntomicH2_coboundary (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (a : A) :
    toSyntomicH2 C (syntomicCoboundaryHom C a) = 0 := by
  unfold toSyntomicH2 SyntomicH2
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨a, rfl⟩
/-- Cohomological crystalline projection $H^2_{\mathrm{syn}}(C) \to^+ \Omega_2$. -/
def crystallineProjH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : SyntomicH2 C →+ Ω₂ :=
  QuotientAddGroup.lift (syntomicCoboundaryHom C).range crystallineProj (fun _ ⟨_, ha⟩ ↦ ha ▸ rfl)
/-- Kato's multiplicative syntomic Chern symbol $\{u, v\}_{\mathrm{syn}}$. -/
def syntomicSymbol (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u v : SyntomicUnitLift A) :
    SyntomicH2 C := toSyntomicH2 C (syntomicCup C (firstSyntomicChern C u) (firstSyntomicChern C v))
/-- Cohomological crystalline projection of $\{u, v\}_{\mathrm{syn}}$. -/
@[scoped simp] theorem crystallineProjH2_syntomicSymbol (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (u v : SyntomicUnitLift A) : crystallineProjH2 C (syntomicSymbol C u v) =
      wedgeTwo C.wedge (dlog C.der₁ u.unitVal) (dlog C.der₁ v.unitVal) := rfl
/-- Left bimultiplicativity of `syntomicSymbol`. -/
theorem syntomicSymbol_mul_left (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (u₁ u₂ v : SyntomicUnitLift A) : syntomicSymbol C (syntomicUnitLiftMul C.primeExp u₁ u₂) v =
      syntomicSymbol C u₁ v + syntomicSymbol C u₂ v := by
  unfold syntomicSymbol
  rw [firstSyntomicChern_mul, syntomicCup_add_left, map_add]
/-- Right bimultiplicativity of `syntomicSymbol`. -/
theorem syntomicSymbol_mul_right (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (u v₁ v₂ : SyntomicUnitLift A) : syntomicSymbol C u (syntomicUnitLiftMul C.primeExp v₁ v₂) =
      syntomicSymbol C u v₁ + syntomicSymbol C u v₂ := by
  unfold syntomicSymbol
  rw [firstSyntomicChern_mul, syntomicCup_add_right, map_add]
/-- Graded skew-symmetry $\{u, v\}_{\mathrm{syn}} + \{v, u\}_{\mathrm{syn}} = 0$. -/
theorem syntomicSymbol_add_swap {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hDR : IsDeRhamExteriorComplex C) {u v : SyntomicUnitLift A}
    (hu : IsSyntomicUnitLift C u) (hv : IsSyntomicUnitLift C v) :
    syntomicSymbol C u v + syntomicSymbol C v u = 0 := by
  unfold syntomicSymbol
  rw [← map_add, syntomicCup_add_swap_eq_coboundary (firstSyntomicChern_isOneCocycle hDR hu)
    (firstSyntomicChern_isOneCocycle hDR hv)]
  exact toSyntomicH2_coboundary C (u.logDefect * v.logDefect)
/-- Under $2 \in A^\times$, $\{u, u\}_{\mathrm{syn}} = 0$ in $H^2_{\mathrm{syn}}(C)$. -/
theorem syntomicSymbol_self_eq_zero {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (h2 : IsUnit (2 : A)) {u : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) :
    syntomicSymbol C u u = 0 := by
  rcases h2 with ⟨u2, hu2⟩
  unfold syntomicSymbol firstSyntomicChern syntomicCup
  have hconst : C.der₁ (↑u2⁻¹ : A) = 0 := by
    have htwo : C.der₁ ((2 : A) * (↑u2⁻¹ : A)) = 0 := by
      rw [← hu2, Units.mul_inv, C.der₁.map_one_eq_zero]
    have hcast : C.der₁ (2 : A) = 0 := by
      have h11 : (2 : A) = 1 + 1 := by norm_num
      rw [h11, C.der₁.map_add, C.der₁.map_one_eq_zero, add_zero]
    rw [C.der₁.leibniz, hcast, smul_zero, add_zero] at htwo
    calc
      C.der₁ (↑u2⁻¹ : A) = (↑u2⁻¹ : A) • ((2 : A) • C.der₁ (↑u2⁻¹ : A)) := by
        rw [← mul_smul, ← hu2, Units.inv_mul, one_smul]
      _ = 0 := by rw [htwo, smul_zero]
  have hpot : u.logDefect • dlog C.der₁ u.unitVal - u.logDefect • C.frob₁ (dlog C.der₁ u.unitVal) =
      C.der₁ ((↑u2⁻¹ : A) * (u.logDefect * u.logDefect)) := by
    rw [C.der₁.leibniz, hconst, smul_zero, add_zero, C.der₁.leibniz, ← two_smul A]
    rw [smul_smul, ← hu2, Units.inv_mul, one_smul, ← hu.2, smul_sub]
  rw [congrArg₂ SyntomicTwoCochain.mk (wedgeTwo_self C.wedge (dlog C.der₁ u.unitVal)) hpot]
  exact toSyntomicH2_coboundary C ((↑u2⁻¹ : A) * (u.logDefect * u.logDefect))
/-- Steinberg pair predicate: $u + v = 1$ with a Coleman dilogarithm potential $r \in A$. -/
def IsSteinbergUnitPair (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (u v : SyntomicUnitLift A) : Prop :=
  (u.unitVal : A) + (v.unitVal : A) = 1 ∧
  ∃ r : A, u.logDefect • dlog C.der₁ v.unitVal - v.logDefect • C.frob₁ (dlog C.der₁ u.unitVal) =
    C.der₁ r
/-- Degree-$1$ Poincaré exactness yields `IsSteinbergUnitPair` whenever $u + v = 1$. -/
theorem isSteinbergUnitPair_of_poincareExact {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (hC : IsFilteredFrobeniusComplex C) (hExact : ∀ ω : Ω₁, C.der₂ ω = 0 → ∃ r : A, C.der₁ r = ω)
    {u v : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) (hv : IsSyntomicUnitLift C v)
    (huv : (u.unitVal : A) + (v.unitVal : A) = 1) : IsSteinbergUnitPair C u v := by
  refine ⟨huv, ?_⟩
  have hcup := syntomicCup_isTwoCocycle hC
    (firstSyntomicChern_isOneCocycle hC.1 hu) (firstSyntomicChern_isOneCocycle hC.1 hv)
  unfold IsSyntomicTwoCocycle syntomicCup firstSyntomicChern at hcup
  dsimp only at hcup
  rw [wedgeTwo_dlog_eq_zero_of_add_eq_one C.wedge C.der₁ huv, map_zero, sub_zero] at hcup
  obtain ⟨r, hr⟩ := hExact _ hcup.symm
  exact ⟨r, hr.symm⟩
/-- Kato's Steinberg vanishing theorem: $\{u, v\}_{\mathrm{syn}} = 0$ in $H^2_{\mathrm{syn}}(C)$. -/
theorem syntomicSymbol_eq_zero_of_steinberg {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {u v : SyntomicUnitLift A} (hSt : IsSteinbergUnitPair C u v) : syntomicSymbol C u v = 0 := by
  rcases hSt with ⟨huv, ⟨r, hr⟩⟩
  unfold syntomicSymbol syntomicCup firstSyntomicChern
  rw [congrArg₂ SyntomicTwoCochain.mk (wedgeTwo_dlog_eq_zero_of_add_eq_one C.wedge C.der₁ huv) hr]
  exact toSyntomicH2_coboundary C r
/-- Formal Milnor $K_2$ relator set on pairs of Frobenius-lifted units of $C$. -/
def milnorRelatorSet (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    Set ((SyntomicUnitLift A × SyntomicUnitLift A) →₀ ℤ) :=
  {z | ∃ u₁ u₂ v : SyntomicUnitLift A,
      z = Finsupp.single (syntomicUnitLiftMul C.primeExp u₁ u₂, v) 1 -
        Finsupp.single (u₁, v) 1 - Finsupp.single (u₂, v) 1} ∪
  {z | ∃ u v₁ v₂ : SyntomicUnitLift A,
      z = Finsupp.single (u, syntomicUnitLiftMul C.primeExp v₁ v₂) 1 -
        Finsupp.single (u, v₁) 1 - Finsupp.single (u, v₂) 1} ∪
  {z | ∃ u v : SyntomicUnitLift A, IsSyntomicUnitLift C u ∧ IsSyntomicUnitLift C v ∧
      z = Finsupp.single (u, v) 1 + Finsupp.single (v, u) 1} ∪
  {z | ∃ u v : SyntomicUnitLift A, IsSteinbergUnitPair C u v ∧ z = Finsupp.single (u, v) 1}
/-- Every Steinberg unit pair defines a formal relator in `milnorRelatorSet C`. -/
theorem steinberg_mem_milnorRelatorSet {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {u v : SyntomicUnitLift A} (hSt : IsSteinbergUnitPair C u v) :
    Finsupp.single (u, v) 1 ∈ milnorRelatorSet C := Or.inr ⟨u, v, hSt, rfl⟩
/-- Quotient group of formal unit-pair symbols modulo Milnor $K_2$ relations. -/
def SyntomicMilnorK2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) : Type v :=
  ((SyntomicUnitLift A × SyntomicUnitLift A) →₀ ℤ) ⧸ AddSubgroup.closure (milnorRelatorSet C)
/-- Quotient abelian group structure on `SyntomicMilnorK2 C`. -/
scoped instance instAddCommGroupSyntomicMilnorK2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    AddCommGroup (SyntomicMilnorK2 C) :=
  QuotientAddGroup.Quotient.addCommGroup (AddSubgroup.closure (milnorRelatorSet C))
/-- Formal Milnor $K_2$ symbol generator $\{u, v\}_{K_2} \in \mathrm{SyntomicMilnorK2}(C)$. -/
def milnorSymbol (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (u v : SyntomicUnitLift A) :
    SyntomicMilnorK2 C :=
  QuotientAddGroup.mk' (AddSubgroup.closure (milnorRelatorSet C)) (Finsupp.single (u, v) 1)
/-- Linear extension of `syntomicSymbol C` to free formal symbol chains. -/
def freeSymbolToSyntomicH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) :
    ((SyntomicUnitLift A × SyntomicUnitLift A) →₀ ℤ) →+ SyntomicH2 C :=
  Finsupp.liftAddHom fun uv ↦ AddMonoidHom.mk' (fun m : ℤ ↦ m • syntomicSymbol C uv.1 uv.2)
    (fun m n ↦ add_zsmul (syntomicSymbol C uv.1 uv.2) m n)
/-- Evaluation of `freeSymbolToSyntomicH2 C` on a single generator `Finsupp.single (u, v) 1`. -/
@[scoped simp] theorem freeSymbolToSyntomicH2_single (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (u v : SyntomicUnitLift A) :
    freeSymbolToSyntomicH2 C (Finsupp.single (u, v) 1) = syntomicSymbol C u v := by
  simp [freeSymbolToSyntomicH2]
/-- Universal Milnor $K_2$ syntomic Chern homomorphism into $H^2_{\mathrm{syn}}(C)$. -/
def milnorSyntomicChernHom (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (hDR : IsDeRhamExteriorComplex C) : SyntomicMilnorK2 C →+ SyntomicH2 C :=
  QuotientAddGroup.lift (AddSubgroup.closure (milnorRelatorSet C)) (freeSymbolToSyntomicH2 C)
    (fun _ hz ↦
      (AddSubgroup.closure_le (k := milnorRelatorSet C) (K := (freeSymbolToSyntomicH2 C).ker)).2
        (fun _ hw ↦ Or.elim hw
          (fun h123 ↦ Or.elim h123
            (fun h12 ↦ Or.elim h12
              (fun ⟨u₁, u₂, v, h⟩ ↦ h ▸
                (((map_sub (freeSymbolToSyntomicH2 C) _ _).trans (congrArg₂ (· - ·)
                  ((map_sub (freeSymbolToSyntomicH2 C) _ _).trans (congrArg₂ (· - ·)
                    ((freeSymbolToSyntomicH2_single C _ v).trans
                      (syntomicSymbol_mul_left C u₁ u₂ v))
                    (freeSymbolToSyntomicH2_single C u₁ v)))
                  (freeSymbolToSyntomicH2_single C u₂ v))).trans
                  ((congrArg (· - syntomicSymbol C u₂ v)
                    (add_sub_cancel_left (syntomicSymbol C u₁ v) (syntomicSymbol C u₂ v))).trans
                    (sub_self (syntomicSymbol C u₂ v)))))
              (fun ⟨u, v₁, v₂, h⟩ ↦ h ▸
                (((map_sub (freeSymbolToSyntomicH2 C) _ _).trans (congrArg₂ (· - ·)
                  ((map_sub (freeSymbolToSyntomicH2 C) _ _).trans (congrArg₂ (· - ·)
                    ((freeSymbolToSyntomicH2_single C u _).trans
                      (syntomicSymbol_mul_right C u v₁ v₂))
                    (freeSymbolToSyntomicH2_single C u v₁)))
                  (freeSymbolToSyntomicH2_single C u v₂))).trans
                  ((congrArg (· - syntomicSymbol C u v₂)
                    (add_sub_cancel_left (syntomicSymbol C u v₁) (syntomicSymbol C u v₂))).trans
                    (sub_self (syntomicSymbol C u v₂))))))
            (fun ⟨u, v, hu, hv, h⟩ ↦ h ▸
              (((map_add (freeSymbolToSyntomicH2 C) _ _).trans
                (congrArg₂ (· + ·) (freeSymbolToSyntomicH2_single C u v)
                  (freeSymbolToSyntomicH2_single C v u))).trans
                (syntomicSymbol_add_swap hDR hu hv))))
          (fun ⟨u, v, hSt, h⟩ ↦ h ▸
            (freeSymbolToSyntomicH2_single C u v).trans (syntomicSymbol_eq_zero_of_steinberg hSt)))
        hz)
/-- Universal descent evaluation sending $\{u, v\}_{K_2}$ to $\{u, v\}_{\mathrm{syn}}$. -/
@[scoped simp] theorem milnorSyntomicChernHom_symbol (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (hDR : IsDeRhamExteriorComplex C) (u v : SyntomicUnitLift A) :
    milnorSyntomicChernHom C hDR (milnorSymbol C u v) = syntomicSymbol C u v :=
  freeSymbolToSyntomicH2_single C u v
end SyntomicComplex
/-- Morphism of filtered Frobenius complexes over a common base ring $R$. -/
structure SyntomicComplexHom {R : Type u}
    {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t} {A' : Type v'} {Ω₁' : Type w'} {Ω₂' : Type u'}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁]
    [AddCommGroup Ω₂] [Module R Ω₂] [Module A Ω₂] [CommRing A'] [Algebra R A']
    [AddCommGroup Ω₁'] [Module R Ω₁'] [Module A' Ω₁'] [AddCommGroup Ω₂'] [Module R Ω₂']
    [Module A' Ω₂'] (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (C' : FilteredFrobeniusComplex R A' Ω₁' Ω₂') where
  /-- Underlying $R$-algebra homomorphism $A \to_R A'$. -/
  algMap : A →ₐ[R] A'
  /-- Degree-$1$ differential map $\Omega_1 \to_R \Omega_1'$. -/
  formOneMap : Ω₁ →ₗ[R] Ω₁'
  /-- Degree-$2$ differential map $\Omega_2 \to_R \Omega_2'$. -/
  formTwoMap : Ω₂ →ₗ[R] Ω₂'
section Functoriality
variable {R : Type u} {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t}
variable {A' : Type v'} {Ω₁' : Type w'} {Ω₂' : Type u'} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁] [AddCommGroup Ω₂] [Module R Ω₂] [Module A Ω₂]
variable [CommRing A'] [Algebra R A'] [AddCommGroup Ω₁'] [Module R Ω₁'] [Module A' Ω₁']
variable [AddCommGroup Ω₂'] [Module R Ω₂'] [Module A' Ω₂']
/-- Compatibility predicate for `SyntomicComplexHom C C'`. -/
def IsSyntomicComplexHom {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {C' : FilteredFrobeniusComplex R A' Ω₁' Ω₂'} (F : SyntomicComplexHom C C') : Prop :=
  C.primeExp = C'.primeExp ∧ (∀ a : A, F.formOneMap (C.der₁ a) = C'.der₁ (F.algMap a)) ∧
  (∀ (a : A) (ω : Ω₁), F.formOneMap (a • ω) = F.algMap a • F.formOneMap ω) ∧
  (∀ ω₁ ω₂ : Ω₁, F.formTwoMap (wedgeTwo C.wedge ω₁ ω₂) =
    wedgeTwo C'.wedge (F.formOneMap ω₁) (F.formOneMap ω₂))
/-- Pushforward of a Frobenius-lifted unit along `SyntomicComplexHom`. -/
def mapSyntomicUnitLift {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {C' : FilteredFrobeniusComplex R A' Ω₁' Ω₂'}
    (F : SyntomicComplexHom C C') (u : SyntomicUnitLift A) : SyntomicUnitLift A' :=
  ⟨Units.map F.algMap.toRingHom.toMonoidHom u.unitVal, F.algMap u.frobRatioDefect,
    F.algMap u.logDefect⟩
/-- Functoriality of logarithmic differentials along `SyntomicComplexHom`. -/
theorem formOneMap_dlog {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {C' : FilteredFrobeniusComplex R A' Ω₁' Ω₂'}
    {F : SyntomicComplexHom C C'} (hF : IsSyntomicComplexHom F) (u : Aˣ) :
    F.formOneMap (dlog C.der₁ u) = dlog C'.der₁ (Units.map F.algMap.toRingHom.toMonoidHom u) := by
  unfold dlog
  rw [hF.2.2.1 (↑u⁻¹ : A) (C.der₁ (u : A)), hF.2.1 (u : A)]
  rfl
/-- Functoriality of the crystalline $K_2$ projection along `SyntomicComplexHom`. -/
theorem crystallineProjH2_map_syntomicSymbol {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    {C' : FilteredFrobeniusComplex R A' Ω₁' Ω₂'}
    {F : SyntomicComplexHom C C'} (hF : IsSyntomicComplexHom F) (u v : SyntomicUnitLift A) :
    crystallineProjH2 C' (syntomicSymbol C' (mapSyntomicUnitLift F u) (mapSyntomicUnitLift F v)) =
      F.formTwoMap (crystallineProjH2 C (syntomicSymbol C u v)) := by
  rw [crystallineProjH2_syntomicSymbol, crystallineProjH2_syntomicSymbol, hF.2.2.2]
  rw [formOneMap_dlog hF u.unitVal, formOneMap_dlog hF v.unitVal]
  rfl
end Functoriality
/-- Fontaine--Messing syntomic-to-étale period morphism $\rho_{\mathrm{FM}}$ into $(E_1, E_2)$. -/
structure FontaineMessingPeriodMorphism {R : Type u} {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁]
    [AddCommGroup Ω₂] [Module R Ω₂] [Module A Ω₂] (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (E₁ : Type u') (E₂ : Type v') [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    where
  /-- Degree-$1$ syntomic-to-étale period map $\Omega_1 \oplus A \to^+ E_1$. -/
  periodOne : SyntomicOneCochain Ω₁ A →+ E₁
  /-- Degree-$2$ syntomic-to-étale period map $\Omega_2 \oplus \Omega_1 \to^+ E_2$. -/
  periodTwo : SyntomicTwoCochain Ω₂ Ω₁ →+ E₂
  /-- Étale Kummer cup-product pairing $E_1 \times E_1 \to E_2$. -/
  etaleWedge : E₁ [⋀^Fin 2]→ₗ[R] E₂
  /-- Degree-$1$ étale Kummer character $\kappa_1^{\mathrm{et}}$ on Frobenius-lifted units. -/
  kummerOne : SyntomicUnitLift A → E₁
section PeriodComparison
variable {R : Type u} {A : Type v} {Ω₁ : Type w} {Ω₂ : Type t} {E₁ : Type u'} {E₂ : Type v'}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup Ω₁] [Module R Ω₁] [Module A Ω₁] [AddCommGroup Ω₂] [Module R Ω₂] [Module A Ω₂]
variable [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
/-- Compatibility axioms for `FontaineMessingPeriodMorphism`. -/
def IsFontaineMessingPeriodMorphism (C : FilteredFrobeniusComplex R A Ω₁ Ω₂)
    (P : FontaineMessingPeriodMorphism C E₁ E₂) : Prop :=
  (∀ a : A, P.periodTwo (syntomicCoboundaryHom C a) = 0) ∧
  (∀ u : SyntomicUnitLift A, IsSyntomicUnitLift C u →
    P.periodOne (firstSyntomicChern C u) = P.kummerOne u) ∧
  (∀ x y : SyntomicOneCochain Ω₁ A, IsSyntomicOneCocycle C x → IsSyntomicOneCocycle C y →
    P.periodTwo (syntomicCup C x y) = wedgeTwo P.etaleWedge (P.periodOne x) (P.periodOne y))
/-- Soulé's Kummer étale $K_2$ symbol $\kappa_1^{\mathrm{et}}(u) \cup \kappa_1^{\mathrm{et}}(v)$. -/
def souleEtaleSymbol {C : FilteredFrobeniusComplex R A Ω₁ Ω₂}
    (P : FontaineMessingPeriodMorphism C E₁ E₂) (u v : SyntomicUnitLift A) : E₂ :=
  wedgeTwo P.etaleWedge (P.kummerOne u) (P.kummerOne v)
/-- Cohomological Fontaine--Messing period homomorphism $H^2_{\mathrm{syn}}(C) \to^+ E_2$. -/
def periodTwoH2 (C : FilteredFrobeniusComplex R A Ω₁ Ω₂) (P : FontaineMessingPeriodMorphism C E₁ E₂)
    (hP : IsFontaineMessingPeriodMorphism C P) : SyntomicH2 C →+ E₂ :=
  QuotientAddGroup.lift (syntomicCoboundaryHom C).range P.periodTwo (fun _ ⟨a, ha⟩ ↦ ha ▸ hP.1 a)
/-- Fontaine--Messing--Kato--Soulé period comparison on syntomic Chern symbols. -/
theorem periodTwoH2_syntomicSymbol_eq_souleEtaleSymbol
    {C : FilteredFrobeniusComplex R A Ω₁ Ω₂} (hDR : IsDeRhamExteriorComplex C)
    {P : FontaineMessingPeriodMorphism C E₁ E₂} (hP : IsFontaineMessingPeriodMorphism C P)
    {u v : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) (hv : IsSyntomicUnitLift C v) :
    periodTwoH2 C P hP (syntomicSymbol C u v) = souleEtaleSymbol P u v := by
  change P.periodTwo (syntomicCup C (firstSyntomicChern C u) (firstSyntomicChern C v)) =
    souleEtaleSymbol P u v
  rw [hP.2.2 _ _ (firstSyntomicChern_isOneCocycle hDR hu)
    (firstSyntomicChern_isOneCocycle hDR hv), hP.2.1 u hu, hP.2.1 v hv]
  rfl
/-- Universal Milnor $K_2$ compatibility with Soulé's Kummer étale symbol. -/
theorem periodTwoH2_milnorSyntomicChernHom_symbol
    {C : FilteredFrobeniusComplex R A Ω₁ Ω₂} (hDR : IsDeRhamExteriorComplex C)
    {P : FontaineMessingPeriodMorphism C E₁ E₂} (hP : IsFontaineMessingPeriodMorphism C P)
    {u v : SyntomicUnitLift A} (hu : IsSyntomicUnitLift C u) (hv : IsSyntomicUnitLift C v) :
    periodTwoH2 C P hP (milnorSyntomicChernHom C hDR (milnorSymbol C u v)) =
      souleEtaleSymbol P u v := by
  rw [milnorSyntomicChernHom_symbol]
  exact periodTwoH2_syntomicSymbol_eq_souleEtaleSymbol hDR hP hu hv
end PeriodComparison
end PaperLib.NumberTheory.EulerSystems.SyntomicDlogChrn
