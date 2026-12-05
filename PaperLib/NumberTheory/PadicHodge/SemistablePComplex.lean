/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semistable $P$-Complexes, Bloch–Kato Exponentials, Trace Isomorphisms, and Bézout Convolutions

Reusable (under standard Lean axioms) infrastructure for the semistable $P$-complex $C_{\mathrm{st},
P}(M)$ of a
filtered $(\varphi, N)$-module (Nekovář–Nizioł, Besser–Loeffler–Zerbes), its Bloch–Kato
exponential isomorphism for convenient modules, the canonical trace isomorphism for $K_0(1)$ and
its polynomial-divisibility compatibility, the convenient de Rham duality pairing, and Besser's
polynomial convolution and Bézout decompositions.

## Main declarations

* `PadicHodge.scalePoly`, `PadicHodge.aeval_scalePoly`, `FilteredPhiNModule.frobEndF`,
  `FilteredPhiNModule.monodromyEndF`, `FilteredPhiNModule.evalFrob`,
  `FilteredPhiNModule.monodromyEndF_comp_evalFrob`: scaling & $N P(\varphi) = P(p\varphi) N$.
* `FilteredPhiNModule.stDiff0`, `FilteredPhiNModule.stDiff1`,
  `FilteredPhiNModule.stDiff1_comp_stDiff0`, `FilteredPhiNModule.H0St`, `FilteredPhiNModule.Z1St`,
  `FilteredPhiNModule.B1St`, `FilteredPhiNModule.H1St`, `FilteredPhiNModule.H2St`,
  `FilteredPhiNModule.changePolyDeg1`, `FilteredPhiNModule.changePolyDeg2`,
  `FilteredPhiNModule.changePolyH1`: semistable $P$-complex and functoriality in $P \mid Q$.
* `FilteredPhiNModule.IsConvenient`, `FilteredPhiNModule.H0St_eq_bot_of_isConvenient`,
  `FilteredPhiNModule.subsingleton_H2St_of_isConvenient`, `FilteredPhiNModule.bkExpEquiv`:
  convenience and the Bloch–Kato exponential isomorphism.
* `PadicHodge.evalSigma`, `PadicHodge.HasNoBadRoots`, `FilteredPhiNModule.tateTwistOne`,
  `FilteredPhiNModule.traceStPEquiv`, `FilteredPhiNModule.traceStPEquiv_changePolyH1`,
  `FilteredPhiNModule.cupStPairing`, `FilteredPhiNModule.traceStPEquiv_cupStPairing_eq_deRham`:
  canonical trace isomorphism on $K_0(1)$ and convenient duality pairing.
* `PadicHodge.polyConvLinear`, `PadicHodge.bezoutLinearCofactor`,
  `PadicHodge.polyConvLinear_bezout`, `PadicHodge.bezout_quadratic_linear`,
  `PadicHodge.bezout_linear_linear`: Besser polynomial convolution and Bézout identities.
* `FilteredPhiNModule.exists_traceStPEquiv_rat_witness`,
  `FilteredPhiNModule.exists_not_hasNoBadRoots_rat_witness`,
  `FilteredPhiNModule.exists_isConvenient_rat_witness`,
  `FilteredPhiNModule.exists_not_isConvenient_rat_witness`: concrete rational witnesses.
-/

@[expose] public section

open scoped Polynomial TensorProduct

/-! ### 1. Polynomial scaling and Frobenius–monodromy commutation -/

namespace PadicHodge

section ScalePoly
variable {R : Type*} [CommSemiring R]

/-- Scalar rescaling $P(X) \mapsto P(c X)$ over a commutative semiring $R$. -/
noncomputable def scalePoly (c : R) (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.C c * Polynomial.X)

theorem scalePoly_def (c : R) (P : Polynomial R) :
    scalePoly c P = P.comp (Polynomial.C c * Polynomial.X) := rfl

@[simp, grind =] theorem scalePoly_zero_poly (c : R) : scalePoly c (0 : Polynomial R) = 0 :=
  Polynomial.zero_comp

@[simp, grind =] theorem scalePoly_one_poly (c : R) : scalePoly c (1 : Polynomial R) = 1 :=
  Polynomial.one_comp

@[simp, grind =] theorem scalePoly_C (c a : R) : scalePoly c (Polynomial.C a) = Polynomial.C a :=
  Polynomial.C_comp

@[simp, grind =] theorem scalePoly_X (c : R) :
    scalePoly c Polynomial.X = Polynomial.C c * Polynomial.X := Polynomial.X_comp

@[simp, grind =] theorem scalePoly_one (P : Polynomial R) : scalePoly (1 : R) P = P := by
  simp [scalePoly_def]

@[simp, grind =] theorem scalePoly_add (c : R) (P Q : Polynomial R) :
    scalePoly c (P + Q) = scalePoly c P + scalePoly c Q := Polynomial.add_comp

@[simp, grind =] theorem scalePoly_mul (c : R) (P Q : Polynomial R) :
    scalePoly c (P * Q) = scalePoly c P * scalePoly c Q := Polynomial.mul_comp P Q _

@[simp, grind =] theorem eval_scalePoly (c x : R) (P : Polynomial R) :
    (scalePoly c P).eval x = P.eval (c * x) := by simp [scalePoly_def, Polynomial.eval_comp]

@[simp, grind =] theorem coeff_zero_scalePoly (c : R) (P : Polynomial R) :
    (scalePoly c P).coeff 0 = P.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_scalePoly, mul_zero,
    ← Polynomial.coeff_zero_eq_eval_zero]

/-- Composition law for polynomial rescaling: $(P(c_2 X))(c_1 X) = P(c_1 c_2 X)$. -/
theorem scalePoly_comp (c₁ c₂ : R) (P : Polynomial R) :
    scalePoly c₁ (scalePoly c₂ P) = scalePoly (c₁ * c₂) P := by
  rw [scalePoly_def, scalePoly_def, scalePoly_def, Polynomial.comp_assoc]
  congr 1; rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← map_mul, mul_comm c₂ c₁]

/-- Evaluating `scalePoly c P` at $a$ in an $R$-algebra equals evaluating $P$ at $c \cdot a$. -/
theorem aeval_scalePoly {A : Type*} [Semiring A] [Algebra R A] (c : R) (a : A)
    (P : Polynomial R) : Polynomial.aeval a (scalePoly c P) = Polynomial.aeval (c • a) P := by
  rw [scalePoly_def, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.smul_def]

end ScalePoly

@[simp, grind =] theorem scalePoly_sub {R : Type*} [CommRing R] (c : R) (P Q : Polynomial R) :
    scalePoly c (P - Q) = scalePoly c P - scalePoly c Q := Polynomial.sub_comp

end PadicHodge

namespace FilteredPhiNModule
open PadicHodge

section FrobMonodromy
variable {p : ℕ} {F K₀ K D : Type*}
  [Field F] [Field K₀] [Algebra F K₀] {σ : K₀ ≃+* K₀} [Field K] [Algebra K₀ K]
  [AddCommGroup D] [Module K₀ D] [Module F D] [IsScalarTower F K₀ D]

/-- The $F$-linear monodromy endomorphism obtained by restricting scalars on `M.monodromy`. -/
def monodromyEndF (M : FilteredPhiNModule p K₀ σ K D) : Module.End F D :=
  M.monodromy.restrictScalars F

theorem monodromyEndF_def (M : FilteredPhiNModule p K₀ σ K D) :
    M.monodromyEndF (F := F) = M.monodromy.restrictScalars F := rfl

@[simp, grind =] theorem monodromyEndF_apply (M : FilteredPhiNModule p K₀ σ K D) (x : D) :
    M.monodromyEndF (F := F) x = M.monodromy x := rfl

section WithSigma
variable (M : FilteredPhiNModule p K₀ σ K D)
  (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a)

/-- The $F$-linear Frobenius endomorphism induced by `M.frobenius` when $\sigma$ fixes $F$. -/
def frobEndF : Module.End F D where
  toFun := M.frobenius
  map_add' := M.frobenius.map_add
  map_smul' a x := by
    rw [← algebraMap_smul K₀ a x, map_smulₛₗ, RingHom.id_apply]
    change σ (algebraMap F K₀ a) • M.frobenius x = a • M.frobenius x
    rw [hσ a, algebraMap_smul]

@[simp, grind =] theorem frobEndF_apply (x : D) : M.frobEndF hσ x = M.frobenius x := rfl

/-- Polynomial evaluation $P(\varphi) \in \mathrm{End}_F(D)$ at `M.frobEndF hσ`. -/
noncomputable def evalFrob (P : Polynomial F) : Module.End F D :=
  Polynomial.aeval (M.frobEndF hσ) P

theorem evalFrob_def (P : Polynomial F) :
    M.evalFrob hσ P = Polynomial.aeval (M.frobEndF hσ) P := rfl

@[simp, grind =] theorem evalFrob_one : M.evalFrob hσ 1 = 1 := map_one _

@[simp, grind =] theorem evalFrob_X : M.evalFrob hσ Polynomial.X = M.frobEndF hσ :=
  Polynomial.aeval_X _

@[simp, grind =] theorem evalFrob_mul (P Q : Polynomial F) :
    M.evalFrob hσ (P * Q) = M.evalFrob hσ P ∘ₗ M.evalFrob hσ Q := map_mul _ P Q

@[simp] theorem evalFrob_one_sub_X : M.evalFrob hσ (1 - Polynomial.X) = 1 - M.frobEndF hσ := by
  rw [evalFrob_def, map_sub, map_one, Polynomial.aeval_X]

theorem evalFrob_scalePoly_one_sub_X (c : F) :
    M.evalFrob hσ (scalePoly c (1 - Polynomial.X)) = 1 - c • M.frobEndF hσ := by
  rw [evalFrob_def, aeval_scalePoly, map_sub, map_one, Polynomial.aeval_X]

/-- Degree-$2$ cochain map $C^2_{\mathrm{st}, P}(M) \to C^2_{\mathrm{st}, P R}(M)$,
$y \mapsto R(p \varphi) y$. -/
noncomputable def changePolyDeg2 (R : Polynomial F) : Module.End F D :=
  M.evalFrob hσ (scalePoly (p : F) R)

@[simp, grind =] theorem changePolyDeg2_apply (R : Polynomial F) (y : D) :
    M.changePolyDeg2 hσ R y = M.evalFrob hσ (scalePoly (p : F) R) y := rfl

/-- Base Frobenius–monodromy commutation: $N \circ \varphi = (p \cdot \varphi) \circ N$. -/
theorem monodromyEndF_comp_frobEndF :
    M.monodromyEndF ∘ₗ M.frobEndF hσ = ((p : F) • M.frobEndF hσ) ∘ₗ M.monodromyEndF := by
  ext x
  change M.monodromy (M.frobenius x) = (p : F) • M.frobenius (M.monodromy x)
  rw [M.monodromy_frobenius x, ← algebraMap_smul K₀ (p : F), map_natCast]

/-- Fundamental polynomial Frobenius–monodromy commutation:
$N \circ P(\varphi) = P(p \varphi) \circ N$. -/
theorem monodromyEndF_comp_evalFrob (P : Polynomial F) :
    M.monodromyEndF ∘ₗ M.evalFrob hσ P =
      M.evalFrob hσ (scalePoly (p : F) P) ∘ₗ M.monodromyEndF := by
  have hpow : ∀ n : ℕ, M.monodromyEndF ∘ₗ (M.frobEndF hσ) ^ n =
      (((p : F) • M.frobEndF hσ) ^ n) ∘ₗ M.monodromyEndF := fun n ↦ by
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, M.monodromyEndF_comp_frobEndF hσ, LinearMap.comp_assoc, ih,
        ← LinearMap.comp_assoc]
  rw [evalFrob_def, evalFrob_def, aeval_scalePoly]
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ihP, ihQ]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp, hpow n]

/-- A filtered $(\varphi, N)$-module $M$ is **convenient** over $F$ if $N = 0$ and both
$1 - \varphi$ and $1 - p \varphi$ are bijective on $D$. -/
def IsConvenient : Prop :=
  M.monodromy = 0 ∧ Function.Bijective ((1 : Module.End F D) - M.frobEndF hσ) ∧
    Function.Bijective ((1 : Module.End F D) - (p : F) • M.frobEndF hσ)

theorem isConvenient_def :
    M.IsConvenient hσ =
      (M.monodromy = 0 ∧ Function.Bijective ((1 : Module.End F D) - M.frobEndF hσ) ∧
        Function.Bijective ((1 : Module.End F D) - (p : F) • M.frobEndF hσ)) := rfl

end WithSigma

@[simp, grind =] theorem isConvenient_iff {M : FilteredPhiNModule p K₀ σ K D}
    {hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a} :
    M.IsConvenient hσ ↔
      M.monodromy = 0 ∧ Function.Bijective ((1 : Module.End F D) - M.frobEndF hσ) ∧
        Function.Bijective ((1 : Module.End F D) - (p : F) • M.frobEndF hσ) := Iff.rfl

end FrobMonodromy

/-! ### 2. The semistable $P$-complex and polynomial functoriality -/

section SemistablePComplex
variable {p : ℕ} {F K₀ K D : Type*}
  [Field F] [Field K₀] [Algebra F K₀] {σ : K₀ ≃+* K₀}
  [Field K] [Algebra K₀ K] [Algebra F K] [IsScalarTower F K₀ K]
  [AddCommGroup D] [Module K₀ D] [Module F D] [IsScalarTower F K₀ D]

/-- Canonical $F$-linear inclusion $D \to K \otimes_{K_0} D$, $x \mapsto 1 \otimes x$. -/
noncomputable def baseChangeEmbedF : D →ₗ[F] (K ⊗[K₀] D) where
  toFun x := (1 : K) ⊗ₜ[K₀] x
  map_add' x y := TensorProduct.tmul_add 1 x y
  map_smul' a x := by
    rw [← algebraMap_smul K₀ a x, TensorProduct.tmul_smul, RingHom.id_apply, algebraMap_smul]

@[simp, grind =] theorem baseChangeEmbedF_apply (x : D) :
    baseChangeEmbedF (F := F) (K₀ := K₀) (K := K) x = (1 : K) ⊗ₜ[K₀] x := rfl

/-- Canonical $F$-linear projection $D \to (K \otimes_{K_0} D) / \mathrm{Fil}^0(M)$. -/
noncomputable def toFilQuot (M : FilteredPhiNModule p K₀ σ K D) :
    D →ₗ[F] ((K ⊗[K₀] D) ⧸ M.filtration 0) :=
  ((M.filtration 0).mkQ.restrictScalars F).comp (baseChangeEmbedF (F := F) (K₀ := K₀) (K := K))

@[simp, grind =] theorem toFilQuot_apply (M : FilteredPhiNModule p K₀ σ K D) (x : D) :
    M.toFilQuot (F := F) x = (M.filtration 0).mkQ ((1 : K) ⊗ₜ[K₀] x) := rfl

section ComplexOps
variable (M : FilteredPhiNModule p K₀ σ K D)
  (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a)

/-- Degree-$0$ differential $d^0_P(x) = (P(\varphi) x, N x, (1 \otimes x) \bmod \mathrm{Fil}^0)$
of $C_{\mathrm{st}, P}(M)$. -/
noncomputable def stDiff0 (P : Polynomial F) :
    D →ₗ[F] D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0) :=
  (M.evalFrob hσ P).prod ((M.monodromyEndF (F := F)).prod (M.toFilQuot (F := F)))

@[simp, grind =] theorem stDiff0_apply (P : Polynomial F) (x : D) :
    M.stDiff0 hσ P x =
      (M.evalFrob hσ P x, M.monodromy x, (M.filtration 0).mkQ ((1 : K) ⊗ₜ[K₀] x)) := rfl

/-- Degree-$1$ differential $d^1_P(u, v, w) = N u - P(p \varphi) v$ of $C_{\mathrm{st}, P}(M)$. -/
noncomputable def stDiff1 (P : Polynomial F) :
    D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0) →ₗ[F] D :=
  (M.monodromyEndF (F := F)).comp (LinearMap.fst F D _) -
    (M.evalFrob hσ (scalePoly (p : F) P)).comp
      ((LinearMap.fst F D _).comp (LinearMap.snd F D _))

@[simp, grind =] theorem stDiff1_apply (P : Polynomial F)
    (u v : D) (w : (K ⊗[K₀] D) ⧸ M.filtration 0) :
    M.stDiff1 hσ P (u, v, w) = M.monodromy u - M.evalFrob hσ (scalePoly (p : F) P) v := rfl

/-- Cochain condition $d^1_P \circ d^0_P = 0$ for $C_{\mathrm{st}, P}(M)$. -/
theorem stDiff1_comp_stDiff0 (P : Polynomial F) : M.stDiff1 hσ P ∘ₗ M.stDiff0 hσ P = 0 := by
  ext x
  have hcomm := LinearMap.congr_fun (M.monodromyEndF_comp_evalFrob hσ P) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, stDiff0_apply, stDiff1_apply,
    monodromyEndF_apply] at hcomm ⊢
  rw [hcomm, sub_self]

/-- Zeroth cohomology $H^0_{\mathrm{st}, P}(M) = \ker(d^0_P)$. -/
noncomputable def H0St (P : Polynomial F) : Submodule F D := LinearMap.ker (M.stDiff0 hσ P)

theorem H0St_def (P : Polynomial F) : M.H0St hσ P = LinearMap.ker (M.stDiff0 hσ P) := rfl

@[simp, grind =] theorem mem_H0St_iff (P : Polynomial F) (x : D) :
    x ∈ M.H0St hσ P ↔
      M.evalFrob hσ P x = 0 ∧ M.monodromy x = 0 ∧ (1 : K) ⊗ₜ[K₀] x ∈ M.filtration 0 := by
  simp [H0St_def, Prod.ext_iff, Submodule.Quotient.mk_eq_zero]

/-- Degree-$1$ cocycles $Z^1_{\mathrm{st}, P}(M) = \ker(d^1_P)$. -/
noncomputable def Z1St (P : Polynomial F) :
    Submodule F (D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0)) := LinearMap.ker (M.stDiff1 hσ P)

theorem Z1St_def (P : Polynomial F) : M.Z1St hσ P = LinearMap.ker (M.stDiff1 hσ P) := rfl

@[simp, grind =] theorem mem_Z1St_iff (P : Polynomial F)
    (z : D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0)) :
    z ∈ M.Z1St hσ P ↔ M.monodromy z.1 = M.evalFrob hσ (scalePoly (p : F) P) z.2.1 := by
  rcases z with ⟨u, v, w⟩; rw [Z1St_def, LinearMap.mem_ker, stDiff1_apply, sub_eq_zero]

/-- Degree-$1$ coboundaries $B^1_{\mathrm{st}, P}(M) \le Z^1_{\mathrm{st}, P}(M)$. -/
noncomputable def B1St (P : Polynomial F) : Submodule F (M.Z1St hσ P) :=
  (LinearMap.range (M.stDiff0 hσ P)).comap (M.Z1St hσ P).subtype

theorem B1St_def (P : Polynomial F) :
    M.B1St hσ P = (LinearMap.range (M.stDiff0 hσ P)).comap (M.Z1St hσ P).subtype := rfl

@[simp, grind =] theorem mem_B1St_iff (P : Polynomial F) (z : M.Z1St hσ P) :
    z ∈ M.B1St hσ P ↔ ∃ x : D, M.stDiff0 hσ P x = z.1 := Iff.rfl

/-- First cohomology
$H^1_{\mathrm{st}, P}(M) = Z^1_{\mathrm{st}, P}(M) / B^1_{\mathrm{st}, P}(M)$. -/
abbrev H1St (P : Polynomial F) : Type _ := (M.Z1St hσ P) ⧸ (M.B1St hσ P)

/-- Second cohomology $H^2_{\mathrm{st}, P}(M) = D / \mathrm{im}(d^1_P)$. -/
abbrev H2St (P : Polynomial F) : Type _ := D ⧸ LinearMap.range (M.stDiff1 hσ P)

/-- Canonical map $(K \otimes_{K_0} D) / \mathrm{Fil}^0(M) \to H^1_{\mathrm{st}, P}(M)$,
$w \mapsto [(0, 0, w)]$. -/
noncomputable def filQuotToH1 (P : Polynomial F) :
    ((K ⊗[K₀] D) ⧸ M.filtration 0) →ₗ[F] M.H1St hσ P where
  toFun w := Submodule.Quotient.mk ⟨(0, 0, w), by simp⟩
  map_add' _ _ := by rw [← Submodule.Quotient.mk_add]; congr 1; ext <;> simp
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; ext <;> simp

theorem filQuotToH1_apply (P : Polynomial F) (w : (K ⊗[K₀] D) ⧸ M.filtration 0) :
    M.filQuotToH1 hσ P w = Submodule.Quotient.mk ⟨(0, 0, w), by simp⟩ := rfl

/-- Degree-$1$ cochain map $C^1_{\mathrm{st}, P}(M) \to C^1_{\mathrm{st}, P R}(M)$,
sending $(u, v, w) \mapsto (R(\varphi) u, v, w)$. -/
noncomputable def changePolyDeg1 (R : Polynomial F) :
    D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0) →ₗ[F]
      D × D × ((K ⊗[K₀] D) ⧸ M.filtration 0) :=
  ((M.evalFrob hσ R).comp (LinearMap.fst F D _)).prod (LinearMap.snd F D _)

@[simp, grind =] theorem changePolyDeg1_apply (R : Polynomial F)
    (u v : D) (w : (K ⊗[K₀] D) ⧸ M.filtration 0) :
    M.changePolyDeg1 hσ R (u, v, w) = (M.evalFrob hσ R u, v, w) := rfl

/-- Cochain commutativity in degree $0 \to 1$: $f^1_R \circ d^0_P = d^0_{P R}$. -/
theorem changePolyDeg1_comp_stDiff0 (P R : Polynomial F) :
    M.changePolyDeg1 hσ R ∘ₗ M.stDiff0 hσ P = M.stDiff0 hσ (P * R) :=
  LinearMap.ext fun x ↦ Prod.ext (by simp [mul_comm P R]) rfl

/-- Cochain commutativity in degree $1 \to 2$: $d^1_{P R} \circ f^1_R = f^2_R \circ d^1_P$. -/
theorem stDiff1_comp_changePolyDeg1 (P R : Polynomial F) :
    M.stDiff1 hσ (P * R) ∘ₗ M.changePolyDeg1 hσ R =
      M.changePolyDeg2 hσ R ∘ₗ M.stDiff1 hσ P := by
  refine LinearMap.ext fun ⟨u, v, w⟩ ↦ ?_
  have hcomm := LinearMap.congr_fun (M.monodromyEndF_comp_evalFrob hσ R) u
  simp only [LinearMap.comp_apply, changePolyDeg1_apply, stDiff1_apply, changePolyDeg2_apply,
    monodromyEndF_apply] at hcomm ⊢
  rw [map_sub, hcomm, scalePoly_mul, mul_comm (scalePoly (p : F) P), evalFrob_mul,
    LinearMap.comp_apply]

/-- Induced change-of-polynomial map $H^1_{\mathrm{st}, P}(M) \to H^1_{\mathrm{st}, P R}(M)$. -/
noncomputable def changePolyH1 (P R : Polynomial F) :
    M.H1St hσ P →ₗ[F] M.H1St hσ (P * R) :=
  Submodule.mapQ (M.B1St hσ P) (M.B1St hσ (P * R))
    (((M.changePolyDeg1 hσ R).comp (M.Z1St hσ P).subtype).codRestrict (M.Z1St hσ (P * R))
      fun ⟨z, hz⟩ ↦ by
        rw [Z1St_def, LinearMap.mem_ker] at hz ⊢
        have h := LinearMap.congr_fun (M.stDiff1_comp_changePolyDeg1 hσ P R) z
        simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h ⊢; rw [h, hz, map_zero])
    (fun ⟨z, hz⟩ ⟨x, hx⟩ ↦ ⟨x, by
      dsimp only [Submodule.coe_subtype] at hx
      change M.stDiff0 hσ (P * R) x = M.changePolyDeg1 hσ R z
      rw [← hx]; exact (LinearMap.congr_fun (M.changePolyDeg1_comp_stDiff0 hσ P R) x).symm⟩)

/-- Action of `changePolyH1` on a cohomology class. -/
theorem changePolyH1_mk (P R : Polynomial F) (z : M.Z1St hσ P) :
    M.changePolyH1 hσ P R (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨M.changePolyDeg1 hσ R z.1, by
        rw [Z1St_def, LinearMap.mem_ker]
        have h := LinearMap.congr_fun (M.stDiff1_comp_changePolyDeg1 hσ P R) z.1
        simp only [LinearMap.comp_apply] at h; rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  rw [changePolyH1]; exact Submodule.mapQ_apply _ _ _ _

/-! ### 3. Convenience and the Bloch–Kato exponential isomorphism -/

/-- For a convenient module $M$, $H^0_{\mathrm{st}}(M) = 0$. -/
theorem H0St_eq_bot_of_isConvenient (hconv : M.IsConvenient hσ) :
    M.H0St hσ (1 - Polynomial.X) = ⊥ := by
  ext x; simp only [mem_H0St_iff, evalFrob_one_sub_X, Submodule.mem_bot]
  exact ⟨fun hx ↦ hconv.2.1.1 (by simpa [map_zero] using hx.1),
    fun hx ↦ by subst hx; simp [map_zero]⟩

/-- For a convenient module $M$, $H^2_{\mathrm{st}}(M)$ is trivial (`Subsingleton`). -/
theorem subsingleton_H2St_of_isConvenient (hconv : M.IsConvenient hσ) :
    Subsingleton (M.H2St hσ (1 - Polynomial.X)) := by
  have htop : LinearMap.range (M.stDiff1 hσ (1 - Polynomial.X)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨v, hv⟩ := hconv.2.2.2 (-y)
    refine ⟨(0, v, 0), ?_⟩
    rw [stDiff1_apply, map_zero, zero_sub, evalFrob_scalePoly_one_sub_X, hv, neg_neg]
  refine ⟨fun a b ↦ ?_⟩
  induction a using Submodule.Quotient.induction_on with | H x =>
  induction b using Submodule.Quotient.induction_on with | H y =>
    rw [Submodule.Quotient.eq, htop]; trivial

/-- The **Bloch–Kato exponential isomorphism**
$(K \otimes_{K_0} D) / \mathrm{Fil}^0(M) \xrightarrow{\sim} H^1_{\mathrm{st}}(M)$ for a convenient
module $M$, sending $w \mapsto [(0, 0, w)]$ with explicit inverse
$[(u, v, w)] \mapsto w - ((1 \otimes (1 - \varphi)^{-1} u) \bmod \mathrm{Fil}^0)$. -/
noncomputable def bkExpEquiv (hconv : M.IsConvenient hσ) :
    ((K ⊗[K₀] D) ⧸ M.filtration 0) ≃ₗ[F] M.H1St hσ (1 - Polynomial.X) :=
  let e₁ : D ≃ₗ[F] D :=
    LinearEquiv.ofBijective ((1 : Module.End F D) - M.frobEndF hσ) hconv.2.1
  let invZ1 : M.Z1St hσ (1 - Polynomial.X) →ₗ[F] ((K ⊗[K₀] D) ⧸ M.filtration 0) :=
    (LinearMap.snd F D _).comp
      ((LinearMap.snd F D _).comp (M.Z1St hσ (1 - Polynomial.X)).subtype) -
      (M.toFilQuot (F := F)).comp
        (e₁.symm.toLinearMap.comp
          ((LinearMap.fst F D _).comp (M.Z1St hσ (1 - Polynomial.X)).subtype))
  let invH1 : M.H1St hσ (1 - Polynomial.X) →ₗ[F] ((K ⊗[K₀] D) ⧸ M.filtration 0) :=
    Submodule.liftQ (M.B1St hσ (1 - Polynomial.X)) invZ1 (fun ⟨z, hz⟩ ⟨x, hx⟩ ↦ by
      rw [LinearMap.mem_ker]
      have h1 : z.1 = e₁ x := by
        simpa [e₁, stDiff0_apply, evalFrob_one_sub_X] using congrArg Prod.fst hx.symm
      have h3 : z.2.2 = M.toFilQuot (F := F) x := by
        simpa [stDiff0_apply] using congrArg (fun t ↦ t.2.2) hx.symm
      change z.2.2 - M.toFilQuot (F := F) (e₁.symm z.1) = 0
      rw [h1, h3, e₁.symm_apply_apply, sub_self])
  LinearEquiv.ofLinearMap (M.filQuotToH1 hσ (1 - Polynomial.X)) invH1
    (by
      ext ⟨⟨u, v, w⟩, hz⟩
      have hv0 : v = 0 := by
        rw [mem_Z1St_iff, hconv.1, LinearMap.zero_apply, evalFrob_scalePoly_one_sub_X] at hz
        exact hconv.2.2.1 (by simpa [map_zero] using hz.symm)
      change M.filQuotToH1 hσ (1 - Polynomial.X) (w - M.toFilQuot (F := F) (e₁.symm u)) =
        Submodule.Quotient.mk ⟨(u, v, w), hz⟩
      rw [filQuotToH1_apply, Submodule.Quotient.eq]
      refine ⟨-e₁.symm u, ?_⟩; ext
      · change M.evalFrob hσ (1 - Polynomial.X) (-e₁.symm u) = 0 - u
        rw [map_neg, evalFrob_one_sub_X,
          show ((1 : Module.End F D) - M.frobEndF hσ) (e₁.symm u) = e₁ (e₁.symm u) from rfl,
          e₁.apply_symm_apply, zero_sub]
      · simp [hconv.1, hv0]
      · change M.toFilQuot (F := F) (-e₁.symm u) = w - M.toFilQuot (F := F) (e₁.symm u) - w
        rw [map_neg, sub_sub_cancel_left])
    (by ext w; change w - M.toFilQuot (F := F) (e₁.symm 0) = w; simp)

@[simp] theorem bkExpEquiv_apply (hconv : M.IsConvenient hσ)
    (w : (K ⊗[K₀] D) ⧸ M.filtration 0) :
    M.bkExpEquiv hσ hconv w = M.filQuotToH1 hσ (1 - Polynomial.X) w := rfl

/-- Explicit inverse formula for `FilteredPhiNModule.bkExpEquiv` on a cohomology class. -/
theorem bkExpEquiv_symm_mk (hconv : M.IsConvenient hσ) (z : M.Z1St hσ (1 - Polynomial.X)) :
    (M.bkExpEquiv hσ hconv).symm (Submodule.Quotient.mk z) =
      z.1.2.2 - M.toFilQuot (F := F)
        ((LinearEquiv.ofBijective ((1 : Module.End F D) - M.frobEndF hσ) hconv.2.1).symm z.1.1) :=
  rfl

end ComplexOps
end SemistablePComplex
end FilteredPhiNModule

/-! ### 4. Canonical trace isomorphism for $K_0(1)$ and convenient duality pairing -/

namespace PadicHodge

section NoBadRoots
variable {F K₀ : Type*} [Field F] [Field K₀] [Algebra F K₀]
  (σ : K₀ ≃+* K₀) (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a)

/-- The $F$-linear endomorphism of $K_0$ induced by a field automorphism $\sigma$ fixing $F$. -/
def sigmaEndF : Module.End F K₀ where
  toFun := σ
  map_add' := σ.map_add
  map_smul' a x := by simp only [Algebra.smul_def, map_mul, hσ a, RingHom.id_apply]

@[simp, grind =] theorem sigmaEndF_apply (x : K₀) : sigmaEndF σ hσ x = σ x := rfl

/-- Polynomial evaluation $P(\sigma) \in \mathrm{End}_F(K_0)$ of $P \in F[X]$ at $\sigma$. -/
noncomputable def evalSigma (P : Polynomial F) : Module.End F K₀ :=
  Polynomial.aeval (sigmaEndF σ hσ) P

theorem evalSigma_def (P : Polynomial F) :
    evalSigma σ hσ P = Polynomial.aeval (sigmaEndF σ hσ) P := rfl

@[simp, grind =] theorem evalSigma_mul (P Q : Polynomial F) :
    evalSigma σ hσ (P * Q) = evalSigma σ hσ P ∘ₗ evalSigma σ hσ Q := map_mul _ P Q

/-- A polynomial $P \in F[X]$ has **no bad roots** relative to $(p, \sigma)$ if both $P(\sigma)$
and $P(p^{-1} \sigma)$ are bijective as $F$-linear endomorphisms of $K_0$. -/
def HasNoBadRoots (p : ℕ) (P : Polynomial F) : Prop :=
  Function.Bijective (evalSigma σ hσ P) ∧
    Function.Bijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ P))

theorem hasNoBadRoots_def (p : ℕ) (P : Polynomial F) :
    HasNoBadRoots σ hσ p P =
      (Function.Bijective (evalSigma σ hσ P) ∧
        Function.Bijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ P))) := rfl

@[simp, grind =] theorem hasNoBadRoots_iff {p : ℕ} {σ : K₀ ≃+* K₀}
    {hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a} {P : Polynomial F} :
    HasNoBadRoots σ hσ p P ↔
      Function.Bijective (evalSigma σ hσ P) ∧
        Function.Bijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ P)) := Iff.rfl

/-- Having no bad roots is closed under polynomial multiplication. -/
theorem HasNoBadRoots.mul {p : ℕ} {σ : K₀ ≃+* K₀}
    {hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a} {P R : Polynomial F}
    (hP : HasNoBadRoots σ hσ p P) (hR : HasNoBadRoots σ hσ p R) :
    HasNoBadRoots σ hσ p (P * R) :=
  ⟨by rw [evalSigma_mul]; exact hP.1.comp hR.1,
   by rw [scalePoly_mul, evalSigma_mul]; exact hP.2.comp hR.2⟩

end NoBadRoots
end PadicHodge

namespace FilteredPhiNModule
open PadicHodge

section TateTwist

/-- The rank-$1$ Tate-twist filtered $(\varphi, N)$-module $K_0(1)$ on $K_0$ with
$\varphi(x) = p^{-1} \sigma(x)$, $N = 0$, and Hodge filtration concentrated in degree $-1$
($\mathrm{Fil}^i = \top$ for $i \le -1$, $\bot$ for $i \ge 0$). -/
noncomputable def tateTwistOne (p : ℕ) (K₀ : Type*) [Field K₀] (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (hp : (p : K₀) ≠ 0) :
    FilteredPhiNModule p K₀ σ K K₀ where
  frobenius :=
    { toFun := fun x ↦ (p : K₀)⁻¹ * σ x
      invFun := fun x ↦ σ.symm ((p : K₀) * x)
      left_inv := fun x ↦ by simp [mul_inv_cancel_left₀ hp]
      right_inv := fun x ↦ by simp [inv_mul_cancel_left₀ hp]
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun c x ↦ by
        simp only [smul_eq_mul, map_mul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]; ring }
  monodromy := 0
  filtration := Submodule.stepZFiltration K (K ⊗[K₀] K₀) (-1)
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius := fun _ ↦ by change 0 = (p : K₀) • ((p : K₀)⁻¹ * σ 0); simp
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration (-1)

@[simp, grind =] theorem tateTwistOne_frobenius_apply {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] (hp : (p : K₀) ≠ 0) (x : K₀) :
    (tateTwistOne p K₀ σ K hp).frobenius x = (p : K₀)⁻¹ * σ x := rfl

@[simp, grind =] theorem tateTwistOne_monodromy {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] (hp : (p : K₀) ≠ 0) :
    (tateTwistOne p K₀ σ K hp).monodromy = 0 := rfl

@[simp, grind =] theorem tateTwistOne_filtration_zero {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] (hp : (p : K₀) ≠ 0) :
    (tateTwistOne p K₀ σ K hp).filtration 0 = ⊥ := by
  change Submodule.stepZFiltration K (K ⊗[K₀] K₀) (-1) 0 = ⊥
  exact Submodule.stepZFiltration_of_gt (by decide)
end TateTwist

section TraceIsomorphism
variable {p : ℕ} {F K₀ K : Type*}
  [Field F] [Field K₀] [Algebra F K₀] {σ : K₀ ≃+* K₀}
  [Field K] [Algebra K₀ K] [Algebra F K] [IsScalarTower F K₀ K] (hp : (p : K₀) ≠ 0)

/-- Canonical $F$-linear equivalence
$((K \otimes_{K_0} K_0) / \mathrm{Fil}^0 K_0(1)) \simeq_F K$. -/
noncomputable def tateTwistOneFilQuotEquiv :
    ((K ⊗[K₀] K₀) ⧸ (tateTwistOne p K₀ σ K hp).filtration 0) ≃ₗ[F] K :=
  ((Submodule.quotEquivOfEqBot _ (tateTwistOne_filtration_zero hp)).trans
    (TensorProduct.AlgebraTensorModule.rid K₀ K K)).restrictScalars F

@[simp, grind =] theorem tateTwistOneFilQuotEquiv_mk (c : K) (a : K₀) :
    tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp
      (Submodule.Quotient.mk (p := (tateTwistOne p K₀ σ K hp).filtration 0) (c ⊗ₜ[K₀] a)) =
        c * algebraMap K₀ K a := by
  change (TensorProduct.AlgebraTensorModule.rid K₀ K K) (c ⊗ₜ[K₀] a) = c * algebraMap K₀ K a
  simp [Algebra.smul_def, mul_comm]

theorem tateTwistOneFilQuotEquiv_toFilQuot (a : K₀) :
    tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp
      ((tateTwistOne p K₀ σ K hp).toFilQuot (F := F) a) = algebraMap K₀ K a := by
  rw [toFilQuot_apply, Submodule.mkQ_apply, tateTwistOneFilQuotEquiv_mk, one_mul]

section WithSigmaTrace
variable (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a)

omit [Algebra F K] [IsScalarTower F K₀ K] in
/-- On $K_0(1)$, `frobEndF` equals $p^{-1} \cdot \sigma$. -/
theorem frobEndF_tateTwistOne :
    (tateTwistOne p K₀ σ K hp).frobEndF hσ = (p : F)⁻¹ • sigmaEndF σ hσ := by
  ext x; rw [frobEndF_apply, tateTwistOne_frobenius_apply, LinearMap.smul_apply, sigmaEndF_apply,
    Algebra.smul_def, map_inv₀, map_natCast]

omit [Algebra F K] [IsScalarTower F K₀ K] in
/-- On $K_0(1)$, evaluating $P$ at $\varphi = p^{-1}\sigma$ gives
`evalSigma (scalePoly p⁻¹ P)`. -/
theorem evalFrob_tateTwistOne (P : Polynomial F) :
    (tateTwistOne p K₀ σ K hp).evalFrob hσ P = evalSigma σ hσ (scalePoly (p : F)⁻¹ P) := by
  rw [evalFrob_def, frobEndF_tateTwistOne hp hσ, evalSigma_def, aeval_scalePoly]

omit [Algebra F K] [IsScalarTower F K₀ K] in
/-- On $K_0(1)$, evaluating $P(p X)$ at $\varphi = p^{-1}\sigma$ recovers $P(\sigma)$. -/
theorem evalFrob_tateTwistOne_scalePoly (P : Polynomial F) :
    (tateTwistOne p K₀ σ K hp).evalFrob hσ (scalePoly (p : F) P) = evalSigma σ hσ P := by
  have hpF : (p : F) ≠ 0 := fun h ↦ hp (by simpa using congrArg (algebraMap F K₀) h)
  rw [evalFrob_tateTwistOne hp hσ, scalePoly_comp, inv_mul_cancel₀ hpF, scalePoly_one]

/-- The **canonical trace isomorphism** $\mathrm{tr}_{\mathrm{st}, P} :
H^1_{\mathrm{st}, P}(K_0(1)) \xrightarrow{\sim} K$ for any $P \in F[X]$ with no bad roots,
sending $[(x, y, z)] \mapsto z - P(p^{-1}\sigma)^{-1}(x)$. -/
noncomputable def traceStPEquiv {P : Polynomial F} (hP : HasNoBadRoots σ hσ p P) :
    (tateTwistOne p K₀ σ K hp).H1St hσ P ≃ₗ[F] K :=
  let M₁ := tateTwistOne p K₀ σ K hp
  let qEquiv := tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp
  let ePhi := LinearEquiv.ofBijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ P)) hP.2
  let trZ1 : M₁.Z1St hσ P →ₗ[F] K :=
    qEquiv.toLinearMap.comp
      ((LinearMap.snd F K₀ _).comp ((LinearMap.snd F K₀ _).comp (M₁.Z1St hσ P).subtype)) -
    ((Algebra.linearMap K₀ K).restrictScalars F).comp
      (ePhi.symm.toLinearMap.comp ((LinearMap.fst F K₀ _).comp (M₁.Z1St hσ P).subtype))
  let trH1 : M₁.H1St hσ P →ₗ[F] K :=
    Submodule.liftQ (M₁.B1St hσ P) trZ1 (fun ⟨z, hz⟩ ⟨t, ht⟩ ↦ by
      rw [LinearMap.mem_ker]
      have h1 : z.1 = ePhi t := by
        simpa [ePhi, M₁, stDiff0_apply, evalFrob_tateTwistOne hp hσ] using congrArg Prod.fst ht.symm
      have h3 : z.2.2 = M₁.toFilQuot (F := F) t := by
        simpa [stDiff0_apply] using congrArg (fun u ↦ u.2.2) ht.symm
      change qEquiv z.2.2 - algebraMap K₀ K (ePhi.symm z.1) = 0
      rw [h1, h3, ePhi.symm_apply_apply, tateTwistOneFilQuotEquiv_toFilQuot, sub_self])
  LinearEquiv.ofLinearMap trH1 ((M₁.filQuotToH1 hσ P).comp qEquiv.symm.toLinearMap)
    (by ext c; change qEquiv (qEquiv.symm c) - algebraMap K₀ K (ePhi.symm 0) = c; simp)
    (by
      ext ⟨⟨x, y, z⟩, hz⟩
      have hy0 : y = 0 := by
        rw [mem_Z1St_iff, tateTwistOne_monodromy, LinearMap.zero_apply,
          evalFrob_tateTwistOne_scalePoly hp hσ] at hz
        exact hP.1.1 (by simpa [map_zero] using hz.symm)
      change M₁.filQuotToH1 hσ P (qEquiv.symm (qEquiv z - algebraMap K₀ K (ePhi.symm x))) =
        Submodule.Quotient.mk ⟨(x, y, z), hz⟩
      rw [filQuotToH1_apply, Submodule.Quotient.eq]; refine ⟨-ePhi.symm x, ?_⟩; ext
      · change M₁.evalFrob hσ P (-ePhi.symm x) = 0 - x
        rw [map_neg, evalFrob_tateTwistOne hp hσ,
          show evalSigma σ hσ (scalePoly (p : F)⁻¹ P) (ePhi.symm x) = ePhi (ePhi.symm x) from rfl,
          ePhi.apply_symm_apply, zero_sub]
      · simp [M₁, hy0]
      · apply qEquiv.injective
        change qEquiv (M₁.toFilQuot (F := F) (-ePhi.symm x)) =
          qEquiv (qEquiv.symm (qEquiv z - algebraMap K₀ K (ePhi.symm x)) - z)
        rw [map_neg, map_neg, tateTwistOneFilQuotEquiv_toFilQuot, map_sub, qEquiv.apply_symm_apply,
          sub_sub_cancel_left])

/-- Explicit formula for `traceStPEquiv` on a cohomology class. -/
theorem traceStPEquiv_mk {P : Polynomial F} (hP : HasNoBadRoots σ hσ p P)
    (z : (tateTwistOne p K₀ σ K hp).Z1St hσ P) :
    traceStPEquiv hp hσ hP (Submodule.Quotient.mk z) =
      tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp z.1.2.2 -
        algebraMap K₀ K ((LinearEquiv.ofBijective
          (evalSigma σ hσ (scalePoly (p : F)⁻¹ P)) hP.2).symm z.1.1) := rfl

/-- Explicit inverse formula for `traceStPEquiv`. -/
theorem traceStPEquiv_symm_apply {P : Polynomial F} (hP : HasNoBadRoots σ hσ p P) (c : K) :
    (traceStPEquiv hp hσ hP).symm c =
      (tateTwistOne p K₀ σ K hp).filQuotToH1 hσ P
        ((tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp).symm c) := rfl

/-- Compatibility of `traceStPEquiv` with change-of-polynomial maps $P \mapsto P R$. -/
theorem traceStPEquiv_changePolyH1 {P R : Polynomial F} (hP : HasNoBadRoots σ hσ p P)
    (hPR : HasNoBadRoots σ hσ p (P * R)) (c : (tateTwistOne p K₀ σ K hp).H1St hσ P) :
    traceStPEquiv hp hσ hPR ((tateTwistOne p K₀ σ K hp).changePolyH1 hσ P R c) =
      traceStPEquiv hp hσ hP c := by
  induction c using Submodule.Quotient.induction_on with | H z =>
  rw [changePolyH1_mk, traceStPEquiv_mk, traceStPEquiv_mk]
  rcases z with ⟨⟨x, y, w⟩, hz⟩; simp only [changePolyDeg1_apply]; congr 2
  let eP := LinearEquiv.ofBijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ P)) hP.2
  let ePR := LinearEquiv.ofBijective (evalSigma σ hσ (scalePoly (p : F)⁻¹ (P * R))) hPR.2
  change ePR.symm ((tateTwistOne p K₀ σ K hp).evalFrob hσ R x) = eP.symm x
  apply ePR.injective
  rw [ePR.apply_symm_apply, evalFrob_tateTwistOne hp hσ]
  change evalSigma σ hσ (scalePoly (p : F)⁻¹ R) x =
    evalSigma σ hσ (scalePoly (p : F)⁻¹ (P * R)) (eP.symm x)
  rw [mul_comm P R, scalePoly_mul, evalSigma_mul, LinearMap.comp_apply]
  exact congrArg _ (eP.apply_symm_apply x).symm

end WithSigmaTrace
end TraceIsomorphism

section CupFrobSection
variable {p : ℕ} {F K₀ K D D' : Type*}
  [Field F] [Field K₀] [Algebra F K₀] {σ : K₀ ≃+* K₀} [Field K] [Algebra K₀ K]
  [AddCommGroup D] [Module K₀ D] [Module F D] [IsScalarTower F K₀ D]
  [AddCommGroup D'] [Module K₀ D'] [Module F D'] [IsScalarTower F K₀ D']
  (M : FilteredPhiNModule p K₀ σ K D) (M' : FilteredPhiNModule p K₀ σ K D')
  (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a) (B : D →ₗ[K₀] D' →ₗ[K₀] K₀)

/-- Polynomial Frobenius difference pairing
$\kappa_P(B)(x, u') = -\sum_n c_n \sum_{k=0}^{n-1} B(\varphi_M^n x, \varphi_{M'}^k u')$. -/
noncomputable def cupFrobDiff (P : Polynomial F) : D →ₗ[F] D' →ₗ[F] K₀ :=
  let bilinF : D →ₗ[F] D' →ₗ[F] K₀ :=
    { toFun := fun x ↦ (B x).restrictScalars F
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun a x ↦ by
        ext y; change B (a • x) y = a • B x y
        rw [← algebraMap_smul K₀ a x, map_smul, LinearMap.smul_apply, algebraMap_smul] }
  P.sum fun n c ↦
    -(c • (∑ k ∈ Finset.range n,
      bilinF.compl₁₂ ((M.frobEndF hσ) ^ n) ((M'.frobEndF hσ) ^ k)))

private lemma aeval_apply_eq_sum_support {E : Type*} [AddCommGroup E] [Module F E]
    (f : Module.End F E) (P : Polynomial F) (v : E) :
    Polynomial.aeval f P v = ∑ n ∈ P.support, P.coeff n • (f ^ n) v := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp [Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply]

/-- Telescoping coboundary identity for `cupFrobDiff`:
$\kappa_P(B)(x, (1 - \varphi_{M'}) y') = P(\varphi_{K_0(1)}) B(x, y') - B(P(\varphi_M) x, y')$. -/
theorem cupFrobDiff_one_sub_frob (hp : (p : K₀) ≠ 0)
    (hφ : ∀ x y, B (M.frobenius x) (M'.frobenius y) = (p : K₀)⁻¹ * σ (B x y))
    (P : Polynomial F) (x : D) (y : D') :
    cupFrobDiff M M' hσ B P x (((1 : Module.End F D') - M'.frobEndF hσ) y) =
      (tateTwistOne p K₀ σ K hp).evalFrob hσ P (B x y) - B (M.evalFrob hσ P x) y := by
  have hpow : ∀ n : ℕ, B ((M.frobEndF hσ ^ n) x) ((M'.frobEndF hσ ^ n) y) =
      ((tateTwistOne p K₀ σ K hp).frobEndF hσ ^ n) (B x y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        frobEndF_apply, frobEndF_apply, frobEndF_apply, tateTwistOne_frobenius_apply, hφ, ih]
  have hsumL : cupFrobDiff M M' hσ B P x (((1 : Module.End F D') - M'.frobEndF hσ) y) =
      ∑ n ∈ P.support, -(P.coeff n • ∑ k ∈ Finset.range n, B ((M.frobEndF hσ ^ n) x)
          ((M'.frobEndF hσ ^ k) (((1 : Module.End F D') - M'.frobEndF hσ) y))) := by
    simp [cupFrobDiff, Polynomial.sum_def, LinearMap.sum_apply]
  rw [hsumL, evalFrob_def, evalFrob_def, aeval_apply_eq_sum_support, aeval_apply_eq_sum_support,
    map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [show ∀ k : ℕ, B ((M.frobEndF hσ ^ n) x)
      ((M'.frobEndF hσ ^ k) (((1 : Module.End F D') - M'.frobEndF hσ) y)) =
      B ((M.frobEndF hσ ^ n) x) ((M'.frobEndF hσ ^ k) y) -
      B ((M.frobEndF hσ ^ n) x) ((M'.frobEndF hσ ^ (k + 1)) y) from fun k ↦ by
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, map_sub, pow_succ, mul_apply_eq_comp]]
  rw [Finset.sum_range_sub' (fun k ↦ B ((M.frobEndF hσ ^ n) x) ((M'.frobEndF hσ ^ k) y)) n,
    pow_zero, one_apply_eq_self, hpow n, smul_sub, neg_sub,
    ← algebraMap_smul K₀ (P.coeff n) ((M.frobEndF hσ ^ n) x), map_smul, LinearMap.smul_apply,
    algebraMap_smul]

end CupFrobSection

section ConvenientDuality
variable {p : ℕ} {F K₀ K D D' : Type*}
  [Field F] [Field K₀] [Algebra F K₀] {σ : K₀ ≃+* K₀}
  [Field K] [Algebra K₀ K] [Algebra F K] [IsScalarTower F K₀ K]
  [AddCommGroup D] [Module K₀ D] [Module F D] [IsScalarTower F K₀ D]
  [AddCommGroup D'] [Module K₀ D'] [Module F D'] [IsScalarTower F K₀ D']

/-- Scalar extension of a $K_0$-bilinear pairing $B : D \times D' \to K_0$ to a $K$-bilinear
pairing $B_K : (K \otimes_{K_0} D) \times (K \otimes_{K_0} D') \to K$. -/
noncomputable def baseChangePairing (B : D →ₗ[K₀] D' →ₗ[K₀] K₀) :
    (K ⊗[K₀] D) →ₗ[K] (K ⊗[K₀] D') →ₗ[K] K :=
  let rightMap (c₁ : K) (x : D) : (K ⊗[K₀] D') →ₗ[K] K :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c₂ ↦
          { toFun := fun y ↦ (c₁ * c₂) * algebraMap K₀ K (B x y)
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by
              simp only [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring }
        map_add' := fun _ _ ↦ by ext y; simp [mul_add, add_mul]
        map_smul' := fun _ _ ↦ by
          ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c₁ ↦
        { toFun := fun x ↦ rightMap c₁ x
          map_add' := fun x₁ x₂ ↦ LinearMap.restrictScalars_injective K₀ <|
            TensorProduct.ext' fun c₂ y ↦ by
              change (c₁ * c₂) * algebraMap K₀ K (B (x₁ + x₂) y) =
                (c₁ * c₂) * algebraMap K₀ K (B x₁ y) + (c₁ * c₂) * algebraMap K₀ K (B x₂ y)
              simp [mul_add]
          map_smul' := fun a x ↦ LinearMap.restrictScalars_injective K₀ <|
            TensorProduct.ext' fun c₂ y ↦ by
              change (c₁ * c₂) * algebraMap K₀ K (B (a • x) y) =
                a • ((c₁ * c₂) * algebraMap K₀ K (B x y))
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
              ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ LinearMap.restrictScalars_injective K₀ <|
        TensorProduct.ext' fun d y ↦ by
          change ((c₁ + c₂) * d) * algebraMap K₀ K (B x y) =
            (c₁ * d) * algebraMap K₀ K (B x y) + (c₂ * d) * algebraMap K₀ K (B x y)
          ring
      map_smul' := fun r c₁ ↦ LinearMap.ext fun x ↦ LinearMap.restrictScalars_injective K₀ <|
        TensorProduct.ext' fun d y ↦ by
          change ((r * c₁) * d) * algebraMap K₀ K (B x y) =
            r * ((c₁ * d) * algebraMap K₀ K (B x y))
          ring }

@[simp, grind =] theorem baseChangePairing_tmul (B : D →ₗ[K₀] D' →ₗ[K₀] K₀)
    (c₁ c₂ : K) (x : D) (y : D') :
    baseChangePairing (K := K) B (c₁ ⊗ₜ[K₀] x) (c₂ ⊗ₜ[K₀] y) =
      (c₁ * c₂) * algebraMap K₀ K (B x y) := by simp [baseChangePairing]

/-- The natural de Rham duality pairing
$\mathrm{Fil}^0(K \otimes_{K_0} D) \times ((K \otimes_{K_0} D') / \mathrm{Fil}^0) \to K$. -/
noncomputable def deRhamDualityPairing (M : FilteredPhiNModule p K₀ σ K D)
    (M' : FilteredPhiNModule p K₀ σ K D') (B : D →ₗ[K₀] D' →ₗ[K₀] K₀)
    (hfil : ∀ z ∈ M.filtration 0, ∀ w ∈ M'.filtration 0, baseChangePairing B z w = 0) :
    M.filtration 0 →ₗ[K] ((K ⊗[K₀] D') ⧸ M'.filtration 0) →ₗ[K] K where
  toFun z := Submodule.liftQ (M'.filtration 0) (baseChangePairing B z.1) fun w hw ↦
    LinearMap.mem_ker.mpr (hfil z.1 z.2 w hw)
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

@[simp, grind =] theorem deRhamDualityPairing_mk (M : FilteredPhiNModule p K₀ σ K D)
    (M' : FilteredPhiNModule p K₀ σ K D') (B : D →ₗ[K₀] D' →ₗ[K₀] K₀)
    (hfil : ∀ z ∈ M.filtration 0, ∀ w ∈ M'.filtration 0, baseChangePairing B z w = 0)
    (z : M.filtration 0) (y : K ⊗[K₀] D') :
    deRhamDualityPairing M M' B hfil z (Submodule.Quotient.mk (p := M'.filtration 0) y) =
      baseChangePairing B z.1 y := rfl

section CupProduct
variable (M : FilteredPhiNModule p K₀ σ K D) (M' : FilteredPhiNModule p K₀ σ K D')
  (hσ : ∀ a : F, σ (algebraMap F K₀ a) = algebraMap F K₀ a)
  (B : D →ₗ[K₀] D' →ₗ[K₀] K₀)

/-- The cohomological cup-product pairing
$H^0_{\mathrm{st}, P}(M) \times H^1_{\mathrm{st}}(M') \to H^1_{\mathrm{st}, P}(K_0(1))$
induced by a $(\varphi, \mathrm{Fil}^0)$-compatible bilinear pairing $B : D \times D' \to K_0$. -/
noncomputable def cupStPairing (hp : (p : K₀) ≠ 0)
    (hφ : ∀ x y, B (M.frobenius x) (M'.frobenius y) = (p : K₀)⁻¹ * σ (B x y))
    (hfil : ∀ z ∈ M.filtration 0, ∀ w ∈ M'.filtration 0, baseChangePairing B z w = 0)
    (P : Polynomial F) :
    M.H0St hσ P →ₗ[F] M'.H1St hσ (1 - Polynomial.X) →ₗ[F]
      (tateTwistOne p K₀ σ K hp).H1St hσ P :=
  let M₁ := tateTwistOne p K₀ σ K hp
  let qEquiv := tateTwistOneFilQuotEquiv (F := F) (σ := σ) hp
  { toFun := fun x ↦
      let hx := (M.mem_H0St_iff hσ P x.1).mp x.2
      let onZ1 : M'.Z1St hσ (1 - Polynomial.X) →ₗ[F] M₁.H1St hσ P :=
        { toFun := fun z' ↦ Submodule.Quotient.mk ⟨(cupFrobDiff M M' hσ B P x.1 z'.1.1, 0,
            qEquiv.symm (deRhamDualityPairing M M' B hfil ⟨(1 : K) ⊗ₜ[K₀] x.1, hx.2.2⟩
              z'.1.2.2)), by simp [M₁]⟩
          map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; congr 1; ext <;> simp
          map_smul' := fun _ _ ↦ by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; ext <;> simp }
      Submodule.liftQ (M'.B1St hσ (1 - Polynomial.X)) onZ1 (fun ⟨z', hz'⟩ ⟨y', hy'⟩ ↦ by
        rw [LinearMap.mem_ker]
        have h1 : z'.1 = ((1 : Module.End F D') - M'.frobEndF hσ) y' := by
          simpa [stDiff0_apply, evalFrob_one_sub_X] using congrArg Prod.fst hy'.symm
        have h3 : z'.2.2 = M'.toFilQuot (F := F) y' := by
          simpa [stDiff0_apply] using congrArg (fun u ↦ u.2.2) hy'.symm
        change Submodule.Quotient.mk _ = (0 : M₁.H1St hσ P)
        rw [Submodule.Quotient.mk_eq_zero]; refine ⟨B x.1 y', ?_⟩; ext
        · change M₁.evalFrob hσ P (B x.1 y') = cupFrobDiff M M' hσ B P x.1 z'.1
          rw [h1, cupFrobDiff_one_sub_frob M M' hσ B hp hφ P x.1 y', hx.1, map_zero,
            LinearMap.zero_apply, sub_zero]
        · simp [M₁]
        · apply qEquiv.injective
          change qEquiv (M₁.toFilQuot (F := F) (B x.1 y')) =
            qEquiv (qEquiv.symm (deRhamDualityPairing M M' B hfil
              ⟨(1 : K) ⊗ₜ[K₀] x.1, hx.2.2⟩ z'.2.2))
          rw [tateTwistOneFilQuotEquiv_toFilQuot, qEquiv.apply_symm_apply, h3, toFilQuot_apply,
            Submodule.mkQ_apply, deRhamDualityPairing_mk, baseChangePairing_tmul, one_mul,
            one_mul])
    map_add' := fun x₁ x₂ ↦ by
      ext z'; simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Submodule.Quotient.mk_add]; congr 1; ext
      · simp
      · simp
      · simp only [Submodule.coe_add, AddMemClass.mk_add_mk, Prod.mk_add_mk, ← map_add]
        congr 1
        have hadd : ∀ (h12 : (1 : K) ⊗ₜ[K₀] (x₁.1 + x₂.1) ∈ M.filtration 0)
            (h1 : (1 : K) ⊗ₜ[K₀] x₁.1 ∈ M.filtration 0)
            (h2 : (1 : K) ⊗ₜ[K₀] x₂.1 ∈ M.filtration 0),
            (⟨(1 : K) ⊗ₜ[K₀] (x₁.1 + x₂.1), h12⟩ : M.filtration 0) =
              ⟨(1 : K) ⊗ₜ[K₀] x₁.1, h1⟩ + ⟨(1 : K) ⊗ₜ[K₀] x₂.1, h2⟩ := fun _ _ _ ↦ by
          ext; exact TensorProduct.tmul_add 1 x₁.1 x₂.1
        rw [hadd, map_add, LinearMap.add_apply]
    map_smul' := fun a x ↦ by
      ext z'; simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
      rw [← Submodule.Quotient.mk_smul]; congr 1; ext
      · simp
      · simp
      · simp only [SetLike.val_smul, TensorProduct.tmul_smul, SetLike.mk_smul_mk, Prod.smul_mk,
          ← map_smul]
        congr 1
        have hsm : ∀ (ha : a • ((1 : K) ⊗ₜ[K₀] x.1) ∈ M.filtration 0)
            (hx0 : (1 : K) ⊗ₜ[K₀] x.1 ∈ M.filtration 0),
            (⟨a • ((1 : K) ⊗ₜ[K₀] x.1), ha⟩ : M.filtration 0) =
              algebraMap F K a • ⟨(1 : K) ⊗ₜ[K₀] x.1, hx0⟩ := fun _ _ ↦ by
          ext; exact (algebraMap_smul K a _).symm
        rw [hsm, map_smul, LinearMap.smul_apply, algebraMap_smul] }

/-- Evaluating `traceStPEquiv` on the cup product with `bkExpEquiv` recovers the natural de Rham
duality pairing on `Fil^0(D_K) × (D'_K / Fil^0)`. -/
theorem traceStPEquiv_cupStPairing_bkExpEquiv (hp : (p : K₀) ≠ 0)
    (hφ : ∀ x y, B (M.frobenius x) (M'.frobenius y) = (p : K₀)⁻¹ * σ (B x y))
    (hfil : ∀ z ∈ M.filtration 0, ∀ w ∈ M'.filtration 0, baseChangePairing B z w = 0)
    {P : Polynomial F} (hP : HasNoBadRoots σ hσ p P) (hconv' : M'.IsConvenient hσ)
    (x : M.H0St hσ P) (w' : (K ⊗[K₀] D') ⧸ M'.filtration 0) :
    traceStPEquiv hp hσ hP
      (cupStPairing M M' hσ B hp hφ hfil P x (M'.bkExpEquiv hσ hconv' w')) =
      deRhamDualityPairing M M' B hfil
        ⟨(1 : K) ⊗ₜ[K₀] x.1, ((M.mem_H0St_iff hσ P x.1).mp x.2).2.2⟩ w' := by
  rw [bkExpEquiv_apply, filQuotToH1_apply]
  change traceStPEquiv hp hσ hP (Submodule.Quotient.mk _) = _
  rw [traceStPEquiv_mk]; simp

/-- **Convenient duality pairing**: when $M'$ is convenient and $P$ has no bad roots, the composite
pairing $H^0_{\mathrm{st}, P}(M) \times H^1_{\mathrm{st}}(M') \to H^1_{\mathrm{st}, P}(K_0(1))
\xrightarrow{\sim} K$ equals the natural de Rham duality pairing evaluated at `bkExpEquiv.symm`. -/
theorem traceStPEquiv_cupStPairing_eq_deRham (hp : (p : K₀) ≠ 0)
    (hφ : ∀ x y, B (M.frobenius x) (M'.frobenius y) = (p : K₀)⁻¹ * σ (B x y))
    (hfil : ∀ z ∈ M.filtration 0, ∀ w ∈ M'.filtration 0, baseChangePairing B z w = 0)
    {P : Polynomial F} (hP : HasNoBadRoots σ hσ p P) (hconv' : M'.IsConvenient hσ)
    (x : M.H0St hσ P) (c' : M'.H1St hσ (1 - Polynomial.X)) :
    traceStPEquiv hp hσ hP (cupStPairing M M' hσ B hp hφ hfil P x c') =
      deRhamDualityPairing M M' B hfil
        ⟨(1 : K) ⊗ₜ[K₀] x.1, ((M.mem_H0St_iff hσ P x.1).mp x.2).2.2⟩
        ((M'.bkExpEquiv hσ hconv').symm c') := by
  have hc := ((M'.bkExpEquiv hσ hconv').apply_symm_apply c').symm
  conv_lhs => rw [hc]
  exact traceStPEquiv_cupStPairing_bkExpEquiv M M' hσ B hp hφ hfil hP hconv' x _

end CupProduct
end ConvenientDuality
end FilteredPhiNModule

/-! ### 5. Besser polynomial convolution and Bézout decompositions -/

namespace PadicHodge

section ConvolutionBezout
variable {R : Type*} [CommRing R]

/-- Besser's **polynomial convolution** $Q \star (1 - a X) = Q(a X)$ of $Q \in R[X]$ with the
linear factor $1 - a X$ over a commutative ring $R$. -/
noncomputable def polyConvLinear (a : R) (Q : Polynomial R) : Polynomial R :=
  Q.comp (Polynomial.C a * Polynomial.X)

theorem polyConvLinear_def (a : R) (Q : Polynomial R) :
    polyConvLinear a Q = Q.comp (Polynomial.C a * Polynomial.X) := rfl

theorem polyConvLinear_eq_scalePoly (a : R) (Q : Polynomial R) :
    polyConvLinear a Q = scalePoly a Q := rfl

@[simp, grind =] theorem polyConvLinear_eval (a x : R) (Q : Polynomial R) :
    (polyConvLinear a Q).eval x = Q.eval (a * x) := eval_scalePoly a x Q

@[simp, grind =] theorem polyConvLinear_one (Q : Polynomial R) :
    polyConvLinear (1 : R) Q = Q := scalePoly_one Q

@[simp, grind =] theorem polyConvLinear_mul (a : R) (P Q : Polynomial R) :
    polyConvLinear a (P * Q) = polyConvLinear a P * polyConvLinear a Q := scalePoly_mul a P Q

/-- Explicit Bézout cofactor $b_Q(a, x, y)$ satisfying
$(Q \star (1 - a X))(x y) = (a y) Q(x) + b_Q(a, x, y) (1 - a y)$. -/
def bezoutLinearCofactor (Q : Polynomial R) (a x y : R) : R :=
  Q.coeff 0 - Q.sum fun n c ↦
    if 2 ≤ n then c * a * y * x ^ n * (∑ k ∈ Finset.range (n - 1), (a * y) ^ k) else 0

theorem bezoutLinearCofactor_def (Q : Polynomial R) (a x y : R) :
    bezoutLinearCofactor Q a x y = Q.coeff 0 - Q.sum fun n c ↦
      if 2 ≤ n then c * a * y * x ^ n * (∑ k ∈ Finset.range (n - 1), (a * y) ^ k) else 0 := rfl

/-- General **polynomial–linear Bézout decomposition**: for $Q \in R[X]$ and $a, x, y \in R$,
$(Q \star (1 - a X))(x y) = (a y) Q(x) + b_Q(a, x, y) (1 - a y)$. -/
theorem polyConvLinear_bezout (Q : Polynomial R) (a x y : R) :
    (polyConvLinear a Q).eval (x * y) =
      (a * y) * Q.eval x + bezoutLinearCofactor Q a x y * (1 - a * y) := by
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (a * y) ^ k) * (1 - a * y) =
      1 - (a * y) ^ m := fun m ↦ by
    rw [Finset.sum_mul]
    simp_rw [show ∀ k : ℕ, (a * y) ^ k * (1 - a * y) = (a * y) ^ k - (a * y) ^ (k + 1) from
      fun k ↦ by rw [mul_sub, mul_one, pow_succ]]
    rw [Finset.sum_range_sub' (fun k ↦ (a * y) ^ k) m, pow_zero]
  have hterm : ∀ n : ℕ, Q.coeff n * (a * (x * y)) ^ n - (a * y) * (Q.coeff n * x ^ n) =
      (if n = 0 then Q.coeff 0 else 0) * (1 - a * y) -
      (if 2 ≤ n then Q.coeff n * a * y * x ^ n *
        (∑ k ∈ Finset.range (n - 1), (a * y) ^ k) else 0) * (1 - a * y) := fun n ↦ by
    rcases n with _ | _ | k
    · simp; ring
    · simp; ring
    · have hne : k + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hge : 2 ≤ k + 1 + 1 := by omega
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      simp only [hne, ↓reduceIte, hge, hsub, zero_mul, zero_sub]
      rw [show a * (x * y) = (a * y) * x by ring, mul_pow]
      calc Q.coeff (k + 1 + 1) * ((a * y) ^ (k + 1 + 1) * x ^ (k + 1 + 1)) -
              a * y * (Q.coeff (k + 1 + 1) * x ^ (k + 1 + 1))
          = -(Q.coeff (k + 1 + 1) * a * y * x ^ (k + 1 + 1) * (1 - (a * y) ^ (k + 1))) := by
              rw [pow_succ (a * y) (k + 1)]; ring
        _ = -(Q.coeff (k + 1 + 1) * a * y * x ^ (k + 1 + 1) *
              (∑ j ∈ Finset.range (k + 1), (a * y) ^ j) * (1 - a * y)) := by
              rw [← hgeom (k + 1)]; ring
  have hzero : Q.coeff 0 * (1 - a * y) =
      ∑ n ∈ Q.support, (if n = 0 then Q.coeff 0 else 0) * (1 - a * y) := by
    by_cases h0 : (0 : ℕ) ∈ Q.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0 h
    · have hc0 : Q.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0
      rw [hc0, zero_mul, Finset.sum_eq_zero]; intro b _; split_ifs <;> simp
  rw [polyConvLinear_eval, Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def, bezoutLinearCofactor_def, sub_mul, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum, hzero, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ hterm n

/-- **Quadratic–linear Bézout identity**: for $P(X) = 1 + c_1 X + c_2 X^2 \in R[X]$,
$P(a x y) = (a y) P(x) + (1 - c_2 a x^2 y)(1 - a y)$. -/
theorem bezout_quadratic_linear (c₁ c₂ a x y : R) :
    (1 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2).eval (a * x * y) =
      (a * y) *
        (1 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2).eval x +
      (1 - c₂ * a * x ^ 2 * y) * (1 - a * y) := by
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]; ring

/-- **Linear–linear Bézout identity**:
$1 - a_1 a_2 x y = 1 \cdot (1 - a_1 x) + (a_1 x)(1 - a_2 y)$. -/
theorem bezout_linear_linear (a₁ a₂ x y : R) :
    1 - a₁ * a₂ * x * y = 1 * (1 - a₁ * x) + (a₁ * x) * (1 - a₂ * y) := by ring

end ConvolutionBezout
end PadicHodge

/-! ### 6. Concrete rational witnesses -/

namespace FilteredPhiNModule
open PadicHodge

section RationalWitnesses

private noncomputable def ratDiagFrob :
    (Fin 2 → ℚ) ≃ₛₗ[(RingEquiv.refl ℚ).toRingHom] (Fin 2 → ℚ) where
  toFun v i := if i = 0 then 2 * v 0 else 5 * v 1
  invFun v i := if i = 0 then (2 : ℚ)⁻¹ * v 0 else (5 : ℚ)⁻¹ * v 1
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

private noncomputable def ratConvenientModule :
    FilteredPhiNModule 3 ℚ (RingEquiv.refl ℚ) ℚ (Fin 2 → ℚ) where
  frobenius := ratDiagFrob
  monodromy := 0
  filtration := Submodule.stepZFiltration ℚ (ℚ ⊗[ℚ] (Fin 2 → ℚ)) (-1)
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius := fun _ ↦ by
    change (0 : Fin 2 → ℚ) = (3 : ℚ) • ratDiagFrob 0; rw [map_zero, smul_zero]
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration (-1)

private noncomputable def ratInconvenientModule :
    FilteredPhiNModule 3 ℚ (RingEquiv.refl ℚ) ℚ ℚ where
  frobenius :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  monodromy := 0
  filtration := Submodule.stepZFiltration ℚ (ℚ ⊗[ℚ] ℚ) (-1)
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius := fun _ ↦ by change (0 : ℚ) = (3 : ℚ) • (0 : ℚ); ring
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration (-1)

private lemma bijective_diag2_rat {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : (Fin 2 → ℚ) → (Fin 2 → ℚ))
    (h0 : ∀ v, f v 0 = a * v 0) (h1 : ∀ v, f v 1 = b * v 1) : Function.Bijective f :=
  ⟨fun u v huv ↦ by
      ext i; fin_cases i
      · exact mul_left_cancel₀ ha (by simpa [h0] using congrFun huv 0)
      · exact mul_left_cancel₀ hb (by simpa [h1] using congrFun huv 1),
   fun v ↦ ⟨fun i ↦ if i = 0 then a⁻¹ * v 0 else b⁻¹ * v 1, by
      ext i; fin_cases i
      · change f _ 0 = v 0; rw [h0]; simp [mul_inv_cancel_left₀ ha]
      · change f _ 1 = v 1; rw [h1]; simp [mul_inv_cancel_left₀ hb]⟩⟩

/-- Concrete rational witness for `HasNoBadRoots` and `traceStPEquiv`: over
$K_0 = K = F = \mathbb{Q}$ with $p = 3$ and $\sigma = \mathrm{id}$, $P = 1 - 2 X$ has no bad
roots and `traceStPEquiv` on $\mathbb{Q}(1)$ takes the nonzero value $1$. -/
theorem exists_traceStPEquiv_rat_witness :
    ∃ (P : Polynomial ℚ)
      (hP : HasNoBadRoots (RingEquiv.refl ℚ) (fun a : ℚ ↦ by rfl) 3 P)
      (c : (tateTwistOne 3 ℚ (RingEquiv.refl ℚ) ℚ (by norm_num)).H1St
        (fun a : ℚ ↦ by rfl) P),
      traceStPEquiv (by norm_num) (fun a : ℚ ↦ by rfl) hP c = 1 := by
  have hσ : ∀ a : ℚ, RingEquiv.refl ℚ (algebraMap ℚ ℚ a) = algebraMap ℚ ℚ a := fun _ ↦ rfl
  let P : Polynomial ℚ := 1 - Polynomial.C 2 * Polynomial.X
  have h1 : ∀ x : ℚ, evalSigma (RingEquiv.refl ℚ) hσ P x = -x := fun x ↦ by
    rw [evalSigma_def]; simp [P, one_apply_eq_self, mul_apply_eq_comp]; ring
  have h2 : ∀ x : ℚ, evalSigma (RingEquiv.refl ℚ) hσ (scalePoly ((3 : ℕ) : ℚ)⁻¹ P) x =
      (1 / 3 : ℚ) * x := fun x ↦ by
    rw [evalSigma_def, aeval_scalePoly]; simp [P, one_apply_eq_self, mul_apply_eq_comp]; ring
  have hP : HasNoBadRoots (RingEquiv.refl ℚ) hσ 3 P :=
    ⟨⟨fun x y hxy ↦ by rw [h1, h1] at hxy; linarith, fun y ↦ ⟨-y, by rw [h1]; ring⟩⟩,
     ⟨fun x y hxy ↦ by rw [h2, h2] at hxy; linarith, fun y ↦ ⟨3 * y, by rw [h2]; ring⟩⟩⟩
  exact ⟨P, hP, (traceStPEquiv (by norm_num) hσ hP).symm 1,
    (traceStPEquiv (by norm_num) hσ hP).apply_symm_apply 1⟩

/-- Negative rational witness for `HasNoBadRoots`: $P = 1 - X$ fails at $1$ over $\mathbb{Q}$. -/
theorem exists_not_hasNoBadRoots_rat_witness :
    ∃ P : Polynomial ℚ, ¬ HasNoBadRoots (RingEquiv.refl ℚ) (fun a : ℚ ↦ by rfl) 3 P := by
  have hσ : ∀ a : ℚ, RingEquiv.refl ℚ (algebraMap ℚ ℚ a) = algebraMap ℚ ℚ a := fun _ ↦ rfl
  refine ⟨1 - Polynomial.X, fun hP ↦
    zero_ne_one (hP.1.1 (a₁ := (0 : ℚ)) (a₂ := (1 : ℚ)) ?_)⟩
  change evalSigma (RingEquiv.refl ℚ) hσ (1 - Polynomial.X) 0 =
    evalSigma (RingEquiv.refl ℚ) hσ (1 - Polynomial.X) 1
  rw [evalSigma_def]; simp [one_apply_eq_self]

/-- Concrete rank-$2$ rational witness for `IsConvenient` and `bkExpEquiv`: on $D = \mathbb{Q}^2$
with $p = 3$, $\varphi = \mathrm{diag}(2, 5)$, and $N = 0$, the module is convenient, has
$H^0_{\mathrm{st}} = \bot$ and trivial $H^2_{\mathrm{st}}$, and `bkExpEquiv` is nontrivial. -/
theorem exists_isConvenient_rat_witness :
    ∃ (M : FilteredPhiNModule 3 ℚ (RingEquiv.refl ℚ) ℚ (Fin 2 → ℚ))
      (hconv : M.IsConvenient (fun a : ℚ ↦ by rfl)),
      M.H0St (fun a : ℚ ↦ by rfl) (1 - Polynomial.X) = ⊥ ∧
      Subsingleton (M.H2St (fun a : ℚ ↦ by rfl) (1 - Polynomial.X)) ∧
      ∃ w : (ℚ ⊗[ℚ] (Fin 2 → ℚ)) ⧸ M.filtration 0,
        M.bkExpEquiv (fun a : ℚ ↦ by rfl) hconv w ≠ 0 := by
  have hσ : ∀ a : ℚ, RingEquiv.refl ℚ (algebraMap ℚ ℚ a) = algebraMap ℚ ℚ a := fun _ ↦ rfl
  have hconv : ratConvenientModule.IsConvenient hσ :=
    ⟨rfl,
     bijective_diag2_rat (a := -1) (b := -4) (by norm_num) (by norm_num) _
       (fun v ↦ by change v 0 - 2 * v 0 = -1 * v 0; ring)
       (fun v ↦ by change v 1 - 5 * v 1 = -4 * v 1; ring),
     bijective_diag2_rat (a := -5) (b := -14) (by norm_num) (by norm_num) _
       (fun v ↦ by change v 0 - (3 : ℚ) * (2 * v 0) = -5 * v 0; ring)
       (fun v ↦ by change v 1 - (3 : ℚ) * (5 * v 1) = -14 * v 1; ring)⟩
  refine ⟨ratConvenientModule, hconv, ratConvenientModule.H0St_eq_bot_of_isConvenient hσ hconv,
    ratConvenientModule.subsingleton_H2St_of_isConvenient hσ hconv, ?_⟩
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let w : (ℚ ⊗[ℚ] (Fin 2 → ℚ)) ⧸ ratConvenientModule.filtration 0 :=
    (ratConvenientModule.filtration 0).mkQ ((1 : ℚ) ⊗ₜ[ℚ] e₀)
  refine ⟨w, fun h0 ↦ ?_⟩
  have hw0 : w = 0 := (ratConvenientModule.bkExpEquiv hσ hconv).injective (by simpa using h0)
  have hmem : (1 : ℚ) ⊗ₜ[ℚ] e₀ ∈ ratConvenientModule.filtration 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp hw0
  have hbot : ratConvenientModule.filtration 0 = ⊥ := by
    change Submodule.stepZFiltration ℚ (ℚ ⊗[ℚ] (Fin 2 → ℚ)) (-1) 0 = ⊥
    exact Submodule.stepZFiltration_of_gt (by decide)
  rw [hbot, Submodule.mem_bot] at hmem
  have he0 : e₀ = 0 := by simpa using congrArg (TensorProduct.lid ℚ (Fin 2 → ℚ)) hmem
  exact one_ne_zero (congrFun he0 0)

/-- Negative rational witness for `IsConvenient`: $\varphi = \mathrm{id}$ on $\mathbb{Q}$ fails
convenience since $1 - \varphi = 0$. -/
theorem exists_not_isConvenient_rat_witness :
    ∃ M : FilteredPhiNModule 3 ℚ (RingEquiv.refl ℚ) ℚ ℚ,
      ¬ M.IsConvenient (fun a : ℚ ↦ by rfl) :=
  ⟨ratInconvenientModule, fun hconv ↦ zero_ne_one
    (hconv.2.1.1 (a₁ := (0 : ℚ)) (a₂ := (1 : ℚ)) (by change (0 : ℚ) - 0 = (1 : ℚ) - 1; ring))⟩

end RationalWitnesses
end FilteredPhiNModule
