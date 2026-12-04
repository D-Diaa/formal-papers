/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKoecherBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSatakeStrata

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Siegel $\Phi$-Operator, Cusp Form Kernel, Hecke Compatibility, and Fourier--Jacobi Grading

Classical boundary theory of genus-$2$ Siegel modular forms $M_k(\Gamma_2)$ via their Fourier
expansions on the positive-semidefinite cone $\Lambda_2^+$: the algebraic and analytic Siegel
$\Phi$-operator $\Phi(f)(\tau) = \lim_{t \to \infty} f(\mathrm{diag}(\tau, i t))$ with
$(\Phi f)_n = a(\mathrm{diag}(n, 0))$, the exact sequence
$0 \to S_k(\Gamma_2) \to M_k(\Gamma_2) \xrightarrow{\Phi} M_k(\Gamma_1)$ characterizing cusp forms
as $\ker(\Phi)$, the genus-$2$ Hecke operators $T(p)$ and $T_1(p^2)$ on Fourier expansions with
exact commutation laws $\Phi \circ T(p) = (1 + p^{k-2}) T_1(p) \circ \Phi$ and
$\Phi \circ T_1(p^2) = p^{k-3} T_1(p^2) \circ \Phi + (p^{k-2} + p^{3k-6} - p^{2k-6}) \Phi$, and
the index-graded Fourier--Jacobi expansion $f(\tau, z, \tau') = \sum_{m \ge 0} \phi_m(\tau, z)
e^{2\pi i m \tau'}$, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `SiegelModularExp`, `EllipticModularExp`: formal Fourier expansion spaces for genus-$2$ Siegel
  modular forms of weight $k$ and genus-$1$ elliptic modular forms, with graded Cauchy
  multiplication and analytic evaluation on $\mathbb{H}_2$ and $\mathbb{H}_1$.
* `siegelPhiMap`: the Siegel $\Phi$-operator $M_k(\Gamma_2) \to M_k(\Gamma_1)$.
* `SiegelModularExp.IsCuspidal`, `siegelCuspSubmodule`: genus-$2$ cusp forms $S_k(\Gamma_2)$.
* `ellipticHeckeTp`, `ellipticHeckeTp2`, `heckeCosetMat`, `heckeIsoCount`, `siegelExpHeckeTp`,
  `siegelHeckeT1p2`: genus-$1$ and genus-$2$ Hecke operators at a prime $p$.
* `JacobiFourierExp`, `fourierJacobiProj`: index-$m$ Fourier--Jacobi expansion graded pieces.

## Main results

* `siegelPhiMap_mul`, `siegelPhiMap_eq_zero_of_odd`, `siegelPhi_tendsto_atTop`: multiplicativity,
  odd-weight vanishing, and analytic limit $\lim_{t \to \infty} f(\mathrm{diag}(\tau, i t)) =
  (\Phi f)(\tau)$.
* `isCuspidal_iff_siegelPhi_eq_zero`, `siegelCuspSubmodule_eq_ker_phi`,
  `siegelCusp_exact_at_middle`, `klingen_section_splitting`: exact sequence
  $0 \to S_k(\Gamma_2) \to M_k(\Gamma_2) \to M_k(\Gamma_1)$ and Klingen splitting.
* `ellipticHeckeTp_sq`, `siegelPhiMap_comp_heckeTp`, `siegelPhiMap_comp_heckeT1p2`,
  `siegelHeckeTp_mem_cusp`, `siegelHeckeT1p2_mem_cusp`: exact Hecke--$\Phi$ commutation laws and
  Hecke invariance of $S_k(\Gamma_2)$.
* `fourierJacobiProj_zero_eq_phi`, `fourierJacobiProj_mul`, `fourierJacobiProj_parity`,
  `fourierJacobiProj_elliptic_shift`, `fourierJacobiProj_injective`: Fourier--Jacobi grading
  structure and elliptic translation invariance.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin,
  1983, Ch. I--IV, doi:10.1007/978-3-642-68649-8.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced
  Mathematics **20**, Cambridge University Press, 1990, §§1--4, doi:10.1017/CBO9780511619878.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, Ch. 3--4, doi:10.1007/978-3-642-70341-6.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985, §6, doi:10.1007/978-1-4684-9162-3.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer, Berlin, 2008, Part 3, §§2--5, doi:10.1007/978-3-540-74119-0.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold
open scoped Matrix
/-! ### 1. Siegel and Elliptic Modular Fourier Expansion Spaces -/
section ModularExpansions
/-- Weight-$k$ genus-$2$ Siegel modular Fourier expansion over a commutative ring $R$, encoding
Koecher support on $\Lambda_2^+$ and weight-$k$ $\mathrm{GL}_2(\mathbb{Z})$-invariance. -/
@[ext]
structure SiegelModularExp (k : ℕ) (R : Type*) [CommRing R] where
  /-- Fourier coefficient $a(T)$ at half-integral symmetric matrix $T \in \Lambda_2$. -/
  coeff : KoecherSym2 → R
  /-- Koecher vanishing outside the positive-semidefinite cone $\Lambda_2^+$. -/
  support_psd : ∀ T : KoecherSym2, ¬ T.IsPosSemidef → coeff T = 0
  /-- Weight-$k$ unimodular invariance $a(U^T T U) = (\det U)^k a(T)$. -/
  gl2_inv : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2),
    coeff (T.unimodAct g.val) = (g.val.det : R) ^ k * coeff T
namespace SiegelModularExp
/-- Constant unit expansion $1 \in M_0(\Gamma_2)$ with $a(0) = 1$ and $a(T) = 0$ for $T \ne 0$. -/
def one (R : Type*) [CommRing R] : SiegelModularExp 0 R where
  coeff T := if T = 0 then 1 else 0
  support_psd T hT := by
    have hne : T ≠ 0 := fun h ↦ hT (h ▸ KoecherSym2.isPosSemidef_zero)
    simp [hne]
  gl2_inv g T := by
    simp only [pow_zero, one_mul]
    have hiff : T.unimodAct g.val = 0 ↔ T = 0 := by
      constructor
      · intro h
        have h' := congrArg (fun S ↦ S.unimodAct g⁻¹.val) h
        rwa [KoecherSym2.unimodAct_gl_inv_cancel, KoecherSym2.unimodAct_zero] at h'
      · rintro rfl; exact KoecherSym2.unimodAct_zero g.val
    by_cases hT : T = 0 <;> simp [hiff, hT]
@[simp] theorem one_coeff (R : Type*) [CommRing R] (T : KoecherSym2) :
    (one R).coeff T = if T = 0 then 1 else 0 := by rfl
variable {k k₁ k₂ : ℕ} {R : Type*} [CommRing R]
/-- Additive abelian group structure on `SiegelModularExp k R`. -/
instance instAddCommGroup : AddCommGroup (SiegelModularExp k R) where
  zero := ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  add f g := ⟨fun T ↦ f.coeff T + g.coeff T,
    fun T hT ↦ by rw [f.support_psd T hT, g.support_psd T hT, add_zero],
    fun U T ↦ by rw [f.gl2_inv U T, g.gl2_inv U T, mul_add]⟩
  neg f := ⟨fun T ↦ -f.coeff T, fun T hT ↦ by rw [f.support_psd T hT, neg_zero],
    fun U T ↦ by rw [f.gl2_inv U T, mul_neg]⟩
  sub f g := ⟨fun T ↦ f.coeff T - g.coeff T,
    fun T hT ↦ by rw [f.support_psd T hT, g.support_psd T hT, sub_zero],
    fun U T ↦ by rw [f.gl2_inv U T, g.gl2_inv U T, mul_sub]⟩
  nsmul n f := ⟨fun T ↦ (n : R) * f.coeff T,
    fun T hT ↦ by rw [f.support_psd T hT, mul_zero],
    fun U T ↦ by rw [f.gl2_inv U T]; ring⟩
  zsmul z f := ⟨fun T ↦ (z : R) * f.coeff T,
    fun T hT ↦ by rw [f.support_psd T hT, mul_zero],
    fun U T ↦ by rw [f.gl2_inv U T]; ring⟩
  add_assoc _ _ _ := by ext T; exact add_assoc _ _ _
  zero_add _ := by ext T; exact zero_add _
  add_zero _ := by ext T; exact add_zero _
  neg_add_cancel _ := by ext T; exact neg_add_cancel _
  add_comm _ _ := by ext T; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext T; exact sub_eq_add_neg _ _
  nsmul_zero f := by ext T; change ((0 : ℕ) : R) * _ = 0; simp
  nsmul_succ n f := by ext T; change ((n + 1 : ℕ) : R) * _ = (n : R) * _ + _; simp [add_mul]
  zsmul_zero' f := by ext T; change ((0 : ℤ) : R) * _ = 0; simp
  zsmul_succ' n f := by
    ext T; change ((Int.ofNat n.succ : ℤ) : R) * _ = ((Int.ofNat n : ℤ) : R) * _ + _
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring
  zsmul_neg' n f := by
    ext T; change ((Int.negSucc n : ℤ) : R) * _ = -(((Int.ofNat n.succ : ℤ) : R) * _)
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
      Int.cast_natCast]; ring
/-- $R$-module structure on `SiegelModularExp k R`. -/
instance instModule : Module R (SiegelModularExp k R) where
  smul c f := ⟨fun T ↦ c * f.coeff T, fun T hT ↦ by rw [f.support_psd T hT, mul_zero],
    fun U T ↦ by rw [f.gl2_inv U T]; ring⟩
  one_smul _ := by ext T; exact one_mul _
  mul_smul _ _ _ := by ext T; exact mul_assoc _ _ _
  smul_zero _ := by ext T; exact mul_zero _
  smul_add _ _ _ := by ext T; exact mul_add _ _ _
  add_smul _ _ _ := by ext T; exact add_mul _ _ _
  zero_smul _ := by ext T; exact zero_mul _
@[simp] theorem zero_coeff (T : KoecherSym2) : (0 : SiegelModularExp k R).coeff T = 0 := by rfl
@[simp] theorem add_coeff (f g : SiegelModularExp k R) (T : KoecherSym2) :
    (f + g).coeff T = f.coeff T + g.coeff T := by rfl
@[simp] theorem neg_coeff (f : SiegelModularExp k R) (T : KoecherSym2) :
    (-f).coeff T = -f.coeff T := by rfl
@[simp] theorem sub_coeff (f g : SiegelModularExp k R) (T : KoecherSym2) :
    (f - g).coeff T = f.coeff T - g.coeff T := by rfl
@[simp] theorem smul_coeff (c : R) (f : SiegelModularExp k R) (T : KoecherSym2) :
    (c • f).coeff T = c * f.coeff T := by rfl
/-- Reflection parity $a(n, -r, m) = (-1)^k a(n, r, m)$. -/
theorem coeff_flipOffDiag (f : SiegelModularExp k R) (T : KoecherSym2) :
    f.coeff T.flipOffDiag = (-1 : R) ^ k * f.coeff T :=
  gl2_inv_flipOffDiag k f.coeff f.gl2_inv T
/-- Weyl swap symmetry $a(m, -r, n) = a(n, r, m)$ (from $\det W = 1$). -/
theorem coeff_swap_neg (f : SiegelModularExp k R) (T : KoecherSym2) :
    f.coeff ⟨T.m, -T.r, T.n⟩ = f.coeff T :=
  gl2_inv_swap_neg k f.coeff f.gl2_inv T
/-- Diagonal-entry swap parity $a(m, r, n) = (-1)^k a(n, r, m)$. -/
theorem coeff_swap (f : SiegelModularExp k R) (T : KoecherSym2) :
    f.coeff T.swap = (-1 : R) ^ k * f.coeff T := by
  have h1 := f.coeff_flipOffDiag ⟨T.m, -T.r, T.n⟩
  have hEq : (⟨T.m, -T.r, T.n⟩ : KoecherSym2).flipOffDiag = T.swap := by ext <;> simp
  rw [hEq, f.coeff_swap_neg] at h1; exact h1
/-- Lower-shear invariance $a(n + s r + s^2 m, r + 2 s m, m) = a(n, r, m)$. -/
theorem coeff_lowerShear (f : SiegelModularExp k R) (s : ℤ) (T : KoecherSym2) :
    f.coeff ⟨T.n + s * T.r + s ^ 2 * T.m, T.r + 2 * s * T.m, T.m⟩ = f.coeff T := by
  have h := f.gl2_inv (Matrix.SpecialLinearGroup.toGL (KoecherSym2.lowerShear s)) T
  have hdet : (Matrix.SpecialLinearGroup.toGL (KoecherSym2.lowerShear s)).val.det = 1 :=
    (KoecherSym2.lowerShear s).prop
  rw [hdet, Int.cast_one, one_pow, one_mul] at h
  have hu : T.unimodAct (Matrix.SpecialLinearGroup.toGL (KoecherSym2.lowerShear s)).val =
      ⟨T.n + s * T.r + s ^ 2 * T.m, T.r + 2 * s * T.m, T.m⟩ :=
    (KoecherSym2.unimodAct_lowerShear s T).trans (by ext <;> dsimp <;> ring)
  rwa [hu] at h
/-- Graded Cauchy multiplication $M_{k_1}(\Gamma_2) \times M_{k_2}(\Gamma_2) \to
M_{k_1 + k_2}(\Gamma_2)$ via the finite decomposition finset `koecherDecompFinset`. -/
def mul (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    SiegelModularExp (k₁ + k₂) R where
  coeff T := ∑ S ∈ koecherDecompFinset T, f.coeff S * g.coeff (T - S)
  support_psd T hT := Finset.sum_eq_zero fun S hS ↦ by
    obtain ⟨hSpsd, hTSpsd⟩ := (mem_koecherDecompFinset_iff T S).mp hS
    have hTpsd : T.IsPosSemidef := by
      simpa [add_sub_cancel] using KoecherSym2.IsPosSemidef.add hSpsd hTSpsd
    exact absurd hTpsd hT
  gl2_inv U T := by
    have hsum : ∑ S ∈ koecherDecompFinset (T.unimodAct U.val), f.coeff S *
        g.coeff (T.unimodAct U.val - S) =
        ∑ S ∈ koecherDecompFinset T,
          f.coeff (S.unimodAct U.val) * g.coeff ((T - S).unimodAct U.val) := by
      refine Finset.sum_bij (fun S _ ↦ S.unimodAct U⁻¹.val) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hS1, hS2⟩ := (mem_koecherDecompFinset_iff _ S).mp hS
        rw [mem_koecherDecompFinset_iff]
        refine ⟨hS1.unimodAct U⁻¹.val, ?_⟩
        have hsub : T - S.unimodAct U⁻¹.val = (T.unimodAct U.val - S).unimodAct U⁻¹.val := by
          rw [KoecherSym2.unimodAct_sub, KoecherSym2.unimodAct_gl_inv_cancel]
        rw [hsub]; exact hS2.unimodAct U⁻¹.val
      · intro S₁ _ S₂ _ hEq
        have h := congrArg (fun X ↦ X.unimodAct U.val) hEq
        rwa [KoecherSym2.unimodAct_gl_cancel_inv, KoecherSym2.unimodAct_gl_cancel_inv] at h
      · intro S hS
        obtain ⟨hS1, hS2⟩ := (mem_koecherDecompFinset_iff T S).mp hS
        refine ⟨S.unimodAct U.val, (mem_koecherDecompFinset_iff _ _).mpr
          ⟨hS1.unimodAct U.val, ?_⟩, KoecherSym2.unimodAct_gl_inv_cancel U S⟩
        rw [← KoecherSym2.unimodAct_sub]; exact hS2.unimodAct U.val
      · intro S _
        have h1 : (S.unimodAct U⁻¹.val).unimodAct U.val = S :=
          KoecherSym2.unimodAct_gl_cancel_inv U S
        have h2 : (T - S.unimodAct U⁻¹.val).unimodAct U.val = T.unimodAct U.val - S := by
          rw [KoecherSym2.unimodAct_sub, h1]
        rw [h1, h2]
    rw [hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [f.gl2_inv U S, g.gl2_inv U (T - S), pow_add]; ring
/-- Explicit coefficient formula for `SiegelModularExp.mul`. -/
theorem mul_coeff (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) (T : KoecherSym2) :
    (f.mul g).coeff T = ∑ S ∈ koecherDecompFinset T, f.coeff S * g.coeff (T - S) := by rfl
/-- Left distributivity of graded multiplication. -/
theorem add_mul (f₁ f₂ : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    (f₁ + f₂).mul g = f₁.mul g + f₂.mul g := by
  ext T; simp only [mul_coeff, add_coeff, right_distrib, Finset.sum_add_distrib]
/-- Right distributivity of graded multiplication. -/
theorem mul_add (f : SiegelModularExp k₁ R) (g₁ g₂ : SiegelModularExp k₂ R) :
    f.mul (g₁ + g₂) = f.mul g₁ + f.mul g₂ := by
  ext T; simp only [mul_coeff, add_coeff, left_distrib, Finset.sum_add_distrib]
/-- Left scalar compatibility of graded multiplication. -/
theorem smul_mul (c : R) (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    (c • f).mul g = c • (f.mul g) := by
  ext T; simp only [mul_coeff, smul_coeff, mul_assoc, ← Finset.mul_sum]
/-- Right scalar compatibility of graded multiplication. -/
theorem mul_smul (c : R) (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    f.mul (c • g) = c • (f.mul g) := by
  ext T; simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by ring
/-- Graded commutativity of Fourier coefficients: `(f.mul g).coeff T = (g.mul f).coeff T`. -/
theorem mul_coeff_comm (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) (T : KoecherSym2) :
    (f.mul g).coeff T = (g.mul f).coeff T := by
  simp only [mul_coeff]
  refine Finset.sum_bij (fun S _ ↦ T - S) ?_ ?_ ?_ ?_
  · intro S hS; rw [mem_koecherDecompFinset_iff] at hS ⊢; exact ⟨hS.2, by simpa using hS.1⟩
  · intro S₁ _ S₂ _ hEq; exact sub_right_injective hEq
  · intro S hS; rw [mem_koecherDecompFinset_iff] at hS
    exact ⟨T - S, (mem_koecherDecompFinset_iff T _).mpr ⟨hS.2, by simpa using hS.1⟩,
      sub_sub_cancel T S⟩
  · intro S _; rw [sub_sub_cancel, mul_comm]
/-- Analytic Fourier series evaluation
$f(Z) = \sum_{T \in \Lambda_2} a(T) e^{2\pi i \mathrm{tr}(T Z)}$ on $\mathbb{H}_2$. -/
noncomputable def eval (f : SiegelModularExp k ℂ) (Z : SiegelUpperHalf2) : ℂ :=
  ∑' T : KoecherSym2, f.coeff T * koecherExp T Z
/-- Explicit series formula for `SiegelModularExp.eval`. -/
theorem eval_eq (f : SiegelModularExp k ℂ) (Z : SiegelUpperHalf2) :
    f.eval Z = ∑' T : KoecherSym2, f.coeff T * koecherExp T Z := by rfl
end SiegelModularExp
/-- Formal $q$-expansion space for genus-$1$ elliptic modular forms over a commutative ring $R$. -/
@[ext] structure EllipticModularExp (R : Type*) [CommRing R] where
  /-- $n$-th Fourier coefficient $c(n)$ of $\sum_{n \ge 0} c(n) q^n$. -/
  coeff : ℕ → R
namespace EllipticModularExp
variable {R : Type*} [CommRing R]
/-- Commutative ring structure on `EllipticModularExp R` under Cauchy product. -/
instance instCommRing : CommRing (EllipticModularExp R) where
  zero := ⟨0⟩
  one := ⟨fun n ↦ if n = 0 then 1 else 0⟩
  add f g := ⟨fun n ↦ f.coeff n + g.coeff n⟩
  neg f := ⟨fun n ↦ -f.coeff n⟩
  sub f g := ⟨fun n ↦ f.coeff n - g.coeff n⟩
  mul f g := ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2⟩
  nsmul m f := ⟨fun n ↦ (m : R) * f.coeff n⟩
  zsmul z f := ⟨fun n ↦ (z : R) * f.coeff n⟩
  add_assoc _ _ _ := by ext n; exact add_assoc _ _ _
  zero_add _ := by ext n; exact zero_add _
  add_zero _ := by ext n; exact add_zero _
  neg_add_cancel _ := by ext n; exact neg_add_cancel _
  add_comm _ _ := by ext n; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext n; exact sub_eq_add_neg _ _
  nsmul_zero f := by ext n; change ((0 : ℕ) : R) * _ = 0; simp
  nsmul_succ m f := by ext n; change ((m + 1 : ℕ) : R) * _ = (m : R) * _ + _; simp [add_mul]
  zsmul_zero' f := by ext n; change ((0 : ℤ) : R) * _ = 0; simp
  zsmul_succ' m f := by
    ext n; change ((Int.ofNat m.succ : ℤ) : R) * _ = ((Int.ofNat m : ℤ) : R) * _ + _
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring
  zsmul_neg' m f := by
    ext n; change ((Int.negSucc m : ℤ) : R) * _ = -(((Int.ofNat m.succ : ℤ) : R) * _)
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
      Int.cast_natCast]; ring
  left_distrib f g h := by
    ext n
    change ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * (g.coeff p.2 + h.coeff p.2) =
      (∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2) +
      ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * h.coeff p.2
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext n
    change ∑ p ∈ Finset.antidiagonal n, (f.coeff p.1 + g.coeff p.1) * h.coeff p.2 =
      (∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * h.coeff p.2) +
      ∑ p ∈ Finset.antidiagonal n, g.coeff p.1 * h.coeff p.2
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext n; change ∑ p ∈ Finset.antidiagonal n, (0 : R) * _ = 0; simp
  mul_zero _ := by ext n; change ∑ p ∈ Finset.antidiagonal n, _ * (0 : R) = 0; simp
  one_mul f := by
    ext n; change ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then (1 : R) else 0) * f.coeff p.2 = _
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [hp1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot
  mul_one f := by
    ext n; change ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * (if p.2 = 0 then (1 : R) else 0) = _
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      simp [hp2]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot
  mul_comm f g := by
    ext n; change ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 =
      ∑ p ∈ Finset.antidiagonal n, g.coeff p.1 * f.coeff p.2
    rw [← Finset.Nat.sum_antidiagonal_swap]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  mul_assoc f g h := by
    ext n
    change ∑ p ∈ Finset.antidiagonal n, (∑ q ∈ Finset.antidiagonal p.1,
        f.coeff q.1 * g.coeff q.2) * h.coeff p.2 =
      ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * (∑ q ∈ Finset.antidiagonal p.2,
        g.coeff q.1 * h.coeff q.2)
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma', mul_assoc]
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun z ↦ z.1.1) hEq
      have h2 : x₁.2.2 = x₂.2.2 := congrArg (fun z ↦ z.2.1) hEq
      have h3 : x₁.1.2 = x₂.1.2 := congrArg (fun z ↦ z.2.2) hEq
      exact Sigma.ext (Prod.ext (by omega) h3) (heq_of_eq (Prod.ext h1 h2))
    · intro y hy; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      refine ⟨⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]; exact ⟨by omega, trivial⟩
      · exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)
    · intro _ _; rfl
/-- $R$-module structure on `EllipticModularExp R`. -/
instance instModule : Module R (EllipticModularExp R) where
  smul c f := ⟨fun n ↦ c * f.coeff n⟩
  one_smul _ := by ext n; exact one_mul _
  mul_smul _ _ _ := by ext n; exact mul_assoc _ _ _
  smul_zero _ := by ext n; exact mul_zero _
  smul_add _ _ _ := by ext n; exact mul_add _ _ _
  add_smul _ _ _ := by ext n; exact add_mul _ _ _
  zero_smul _ := by ext n; exact zero_mul _
@[simp] theorem zero_coeff (n : ℕ) : (0 : EllipticModularExp R).coeff n = 0 := by rfl
@[simp] theorem one_coeff (n : ℕ) :
    (1 : EllipticModularExp R).coeff n = if n = 0 then 1 else 0 := by rfl
@[simp] theorem add_coeff (f g : EllipticModularExp R) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by rfl
@[simp] theorem neg_coeff (f : EllipticModularExp R) (n : ℕ) : (-f).coeff n = -f.coeff n := by rfl
@[simp] theorem sub_coeff (f g : EllipticModularExp R) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by rfl
@[simp] theorem smul_coeff (c : R) (f : EllipticModularExp R) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := by rfl
@[simp] theorem mul_coeff (f g : EllipticModularExp R) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 := by rfl
/-- Analytic Fourier series evaluation $g(\tau) = \sum_{n \ge 0} c(n) e^{2\pi i n \tau}$ on
$\mathbb{H}_1$. -/
noncomputable def eval (g : EllipticModularExp ℂ) (τ : ℂ) : ℂ :=
  ∑' n : ℕ, g.coeff n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * τ)
end EllipticModularExp
end ModularExpansions
/-! ### 2. Algebraic and Analytic Siegel $\Phi$-Operator -/
section SiegelPhiOperator
/-- Algebraic Siegel $\Phi$-operator $M_k(\Gamma_2) \to M_k(\Gamma_1)$, projecting Fourier
coefficients via $(\Phi f)_n = a(\mathrm{diag}(n, 0))$. -/
def siegelPhiMap (k : ℕ) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] EllipticModularExp R where
  toFun f := ⟨fun n ↦ f.coeff (KoecherSym2.diag (n : ℤ) 0)⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
/-- $\Phi$ maps the constant unit $1 \in M_0(\Gamma_2)$ to $1 \in M_0(\Gamma_1)$. -/
theorem siegelPhiMap_one (R : Type*) [CommRing R] :
    siegelPhiMap 0 R (SiegelModularExp.one R) = 1 := by
  ext n; simp only [siegelPhiMap, LinearMap.coe_mk, AddHom.coe_mk, EllipticModularExp.one_coeff,
    SiegelModularExp.one_coeff]
  by_cases hn : n = 0
  · subst hn; have h0 : KoecherSym2.diag 0 0 = 0 := by ext <;> simp
    simp [h0]
  · have hne : KoecherSym2.diag (n : ℤ) 0 ≠ 0 := fun h ↦ hn (by
      have h0 := congrArg KoecherSym2.n h
      rw [KoecherSym2.diag_n, KoecherSym2.zero_n] at h0
      exact Int.ofNat_eq_zero.mp h0)
    simp [hn, hne]
variable {k k₁ k₂ : ℕ} {R : Type*} [CommRing R]
@[simp] theorem siegelPhiMap_coeff (f : SiegelModularExp k R) (n : ℕ) :
    (siegelPhiMap k R f).coeff n = f.coeff (KoecherSym2.diag (n : ℤ) 0) := by rfl
/-- **Multiplicativity of Siegel $\Phi$**: $\Phi(f \cdot g) = \Phi(f) \cdot \Phi(g)$. -/
theorem siegelPhiMap_mul (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R) :
    siegelPhiMap (k₁ + k₂) R (f.mul g) = siegelPhiMap k₁ R f * siegelPhiMap k₂ R g := by
  ext n
  simp only [siegelPhiMap_coeff, SiegelModularExp.mul_coeff, EllipticModularExp.mul_coeff]
  refine Finset.sum_bij (fun S hS ↦ (S.n.toNat, n - S.n.toNat)) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨m, hmle, rfl⟩ := (mem_koecherDecompFinset_diag_zero_iff n S).mp hS
    simp only [Finset.mem_antidiagonal, KoecherSym2.diag_n, Int.toNat_natCast]; omega
  · intro S₁ hS₁ S₂ hS₂ hEq
    obtain ⟨m₁, _, rfl⟩ := (mem_koecherDecompFinset_diag_zero_iff n S₁).mp hS₁
    obtain ⟨m₂, _, rfl⟩ := (mem_koecherDecompFinset_diag_zero_iff n S₂).mp hS₂
    have hm : m₁ = m₂ := by simpa using congrArg Prod.fst hEq
    rw [hm]
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    refine ⟨KoecherSym2.diag (p.1 : ℤ) 0,
      (mem_koecherDecompFinset_diag_zero_iff n _).mpr ⟨p.1, by omega, rfl⟩,
      Prod.ext (by simp) (by simp; omega)⟩
  · intro S hS
    obtain ⟨m, hmle, rfl⟩ := (mem_koecherDecompFinset_diag_zero_iff n S).mp hS
    have hsub : KoecherSym2.diag (n : ℤ) 0 - KoecherSym2.diag (m : ℤ) 0 =
        KoecherSym2.diag ((n - m : ℕ) : ℤ) 0 := by ext <;> simp; omega
    simp only [KoecherSym2.diag_n, Int.toNat_natCast, hsub]
/-- **Odd-Weight Vanishing of $\Phi$**: if $k$ is odd and $2$ is a non-zero-divisor in $R$, then
$\Phi(f) = 0$ for every $f \in M_k(\Gamma_2)$. -/
theorem siegelPhiMap_eq_zero_of_odd (hk : Odd k) (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (f : SiegelModularExp k R) : siegelPhiMap k R f = 0 := by
  ext n; exact gl2_inv_diag_eq_zero_of_odd k hk h2 f.coeff f.gl2_inv n 0
/-- **Analytic Siegel $\Phi$ Limit Theorem**: for any $f \in M_k(\Gamma_2, \mathbb{C})$ with
summable Fourier majorant at $(\tau, i t_0)$,
$\lim_{t \to \infty} f(\mathrm{diag}(\tau, i t)) = (\Phi f)(\tau)$. -/
theorem siegelPhi_tendsto_atTop (f : SiegelModularExp k ℂ) (τ : ℂ) (hτ : 0 < τ.im)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hsumm : Summable fun T : KoecherSym2 ↦
      ‖f.coeff T‖ * Real.exp (-2 * Real.pi * ((T.n : ℝ) * τ.im + (T.m : ℝ) * t₀))) :
    Filter.Tendsto
      (fun t : ℝ ↦ if ht : 0 < t then
        f.eval (SiegelUpperHalf2.diag τ (Complex.I * (t : ℂ)) hτ (by simp [ht])) else 0)
      Filter.atTop (nhds ((siegelPhiMap k ℂ f).eval τ)) := by
  let g : KoecherSym2 → ℂ := fun T ↦
    if T.r = 0 ∧ T.m = 0 ∧ 0 ≤ T.n then
      f.coeff T * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.n : ℂ) * τ)
    else 0
  have hg_sum : ∑' T : KoecherSym2, g T = (siegelPhiMap k ℂ f).eval τ := by
    unfold EllipticModularExp.eval
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun n : Function.support (fun m : ℕ ↦ (siegelPhiMap k ℂ f).coeff m *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)) ↦
        KoecherSym2.diag (n.val : ℤ) 0) ?_ ?_ ?_
    · intro a b hab; apply Subtype.ext
      have h0 := congrArg KoecherSym2.n hab
      rw [KoecherSym2.diag_n, KoecherSym2.diag_n] at h0
      exact Int.ofNat.inj h0
    · intro T hTg
      simp only [Function.mem_support, ne_eq] at hTg
      have hcond : T.r = 0 ∧ T.m = 0 ∧ 0 ≤ T.n := by
        by_contra hnc; exact hTg (by simp [g, hnc])
      have hT_eq : KoecherSym2.diag (T.n.toNat : ℤ) 0 = T :=
        KoecherSym2.ext (by simp [Int.toNat_of_nonneg hcond.2.2]) (by simpa using hcond.1.symm)
          (by simpa using hcond.2.1.symm)
      refine ⟨⟨T.n.toNat, ?_⟩, hT_eq⟩
      simp only [Function.mem_support, ne_eq, siegelPhiMap_coeff, hT_eq]
      simpa [g, hcond, Int.toNat_of_nonneg hcond.2.2] using hTg
    · intro n
      simp only [g, KoecherSym2.diag_n, KoecherSym2.diag_r, KoecherSym2.diag_m,
        Int.natCast_nonneg, and_self, ↓reduceIte, siegelPhiMap_coeff, Int.cast_natCast]
  let F : ℝ → KoecherSym2 → ℂ := fun t T ↦
    f.coeff T * koecherExp T (SiegelUpperHalf2.diag τ (Complex.I * ((max t t₀ : ℝ) : ℂ)) hτ
      (by simp [lt_of_lt_of_le ht₀ (le_max_right t t₀)]))
  have hF_lim : Filter.Tendsto (fun t : ℝ ↦ ∑' T : KoecherSym2, F t T)
      Filter.atTop (nhds (∑' T : KoecherSym2, g T)) := by
    refine tendsto_tsum_of_dominated_convergence hsumm (fun T ↦ ?_) (Filter.Eventually.of_forall
      fun t T ↦ ?_)
    · by_cases hpsd : T.IsPosSemidef
      · rw [KoecherSym2.isPosSemidef_iff] at hpsd
        by_cases hm : T.m = 0
        · have hr : T.r = 0 := by
            have hd := hpsd.2.2; rw [KoecherSym2.disc_eq, hm, mul_zero, zero_sub] at hd
            exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg T.r))
          have hcond : T.r = 0 ∧ T.m = 0 ∧ 0 ≤ T.n := ⟨hr, hm, hpsd.1⟩
          have hconst : ∀ t : ℝ, F t T = g T := fun t ↦ by
            simp only [F, g, hcond, and_self, ↓reduceIte, koecherExp_diag, Int.cast_zero,
              mul_zero, zero_mul, Complex.exp_zero, mul_one]
          simp only [hconst]; exact tendsto_const_nhds
        · have hm_pos : (0 : ℝ) < (T.m : ℝ) := by
            have := hpsd.2.1; exact_mod_cast lt_of_le_of_ne this (Ne.symm hm)
          have hcond : ¬ (T.r = 0 ∧ T.m = 0 ∧ 0 ≤ T.n) := fun h ↦ hm h.2.1
          have hg0 : g T = 0 := by simp [g, hcond]
          rw [hg0, tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : ∀ t : ℝ, ‖F t T‖ = ‖f.coeff T‖ *
              Real.exp (-2 * Real.pi * ((T.n : ℝ) * τ.im + (T.m : ℝ) * max t t₀)) := fun t ↦ by
            simp only [F, norm_mul, norm_koecherExp, koecherTraceIm_diag,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              one_mul, mul_zero, zero_add]
          simp_rw [hnorm]
          have hlin : Filter.Tendsto
              (fun t : ℝ ↦ -2 * Real.pi * ((T.n : ℝ) * τ.im + (T.m : ℝ) * max t t₀))
              Filter.atTop Filter.atBot := by
            have hmax : Filter.Tendsto (fun t : ℝ ↦ max t t₀) Filter.atTop Filter.atTop :=
              Filter.tendsto_atTop_mono (fun t ↦ le_max_left t t₀) Filter.tendsto_id
            have h1 : Filter.Tendsto (fun t : ℝ ↦ (T.m : ℝ) * max t t₀)
                Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop hm_pos hmax
            have h2 : Filter.Tendsto (fun t : ℝ ↦ (T.n : ℝ) * τ.im + (T.m : ℝ) * max t t₀)
                Filter.atTop Filter.atTop := Filter.tendsto_atTop_add_const_left _ _ h1
            have hneg : -2 * Real.pi < 0 := by nlinarith [Real.pi_pos]
            exact Filter.Tendsto.const_mul_atTop_of_neg hneg h2
          simpa only [Function.comp_def, mul_zero] using
            (Real.tendsto_exp_atBot.comp hlin).const_mul ‖f.coeff T‖
      · have h0 : f.coeff T = 0 := f.support_psd T hpsd
        have hF0 : ∀ t : ℝ, F t T = 0 := fun t ↦ by simp [F, h0]
        have hg0 : g T = 0 := by simp [g, h0]
        simp only [hF0, hg0]; exact tendsto_const_nhds
    · by_cases hpsd : T.IsPosSemidef
      · rw [KoecherSym2.isPosSemidef_iff] at hpsd
        simp only [F, norm_mul, norm_koecherExp, koecherTraceIm_diag,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          one_mul, mul_zero, zero_add]
        have hm0 : (0 : ℝ) ≤ (T.m : ℝ) := by exact_mod_cast hpsd.2.1
        have hle : t₀ ≤ max t t₀ := le_max_right t t₀
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hle hm0])) (norm_nonneg _)
      · simp only [F, f.support_psd T hpsd, zero_mul, norm_zero]; positivity
  rw [← hg_sum]
  refine hF_lim.congr' (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  simp only [ht_pos, ↓reduceDIte, SiegelModularExp.eval, F, max_eq_left ht]
end SiegelPhiOperator
/-! ### 3. Cusp Forms $S_k(\Gamma_2)$ and Exact Sequence $0 \to S_k \to M_k \to M_k(\Gamma_1)$ -/
section CuspFormExactSequence
/-- Cuspidality predicate on $M_k(\Gamma_2)$: $f$ is a cusp form if $a(T) = 0$ for all non-positive
definite $T \in \Lambda_2$. -/
def SiegelModularExp.IsCuspidal {k : ℕ} {R : Type*} [CommRing R] (f : SiegelModularExp k R) :
    Prop :=
  ∀ T : KoecherSym2, ¬ T.IsPosDef → f.coeff T = 0
/-- **Cusp Kernel Characterization**: $f \in M_k(\Gamma_2)$ is cuspidal if and only if
$\Phi(f) = 0$. -/
theorem isCuspidal_iff_siegelPhi_eq_zero {k : ℕ} {R : Type*} [CommRing R]
    (f : SiegelModularExp k R) : f.IsCuspidal ↔ siegelPhiMap k R f = 0 := by
  constructor
  · intro hcusp; ext n
    exact hcusp (KoecherSym2.diag (n : ℤ) 0) (fun hpd ↦ by
      rw [KoecherSym2.isPosDef_diag_iff] at hpd; omega)
  · intro hphi T hnotpd
    by_cases hpsd : T.IsPosSemidef
    · have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
      have hd0 : T.disc = 0 := by
        have hge := hpsd'.2.2
        have hle : T.disc ≤ 0 := by
          by_contra hgt; push Not at hgt
          have hn0 : 0 < T.n := by
            rcases lt_or_eq_of_le hpsd'.1 with hlt | heq
            · exact hlt
            · rw [KoecherSym2.disc_eq, ← heq] at hgt; nlinarith [sq_nonneg T.r]
          exact hnotpd ((KoecherSym2.isPosDef_iff T).mpr ⟨hn0, hgt⟩)
        omega
      obtain ⟨U, d, hU⟩ := KoecherSym2.exists_sl2_diag_of_isPosSemidef_of_disc_zero T hpsd hd0
      have hinv := f.gl2_inv (Matrix.SpecialLinearGroup.toGL U) T
      have hdet : (Matrix.SpecialLinearGroup.toGL U).val.det = 1 := U.prop
      rw [hdet, Int.cast_one, one_pow, one_mul] at hinv
      have hact : T.unimodAct (Matrix.SpecialLinearGroup.toGL U).val = KoecherSym2.diag d 0 := hU
      rw [hact] at hinv
      have h0 : f.coeff (KoecherSym2.diag (d : ℤ) 0) = 0 := by
        simpa [siegelPhiMap_coeff] using congrArg (fun g ↦ g.coeff d) hphi
      exact hinv.symm.trans h0
    · exact f.support_psd T hpsd
/-- The $R$-submodule $S_k(\Gamma_2) \subseteq M_k(\Gamma_2)$ of Siegel cusp forms. -/
def siegelCuspSubmodule (k : ℕ) (R : Type*) [CommRing R] : Submodule R (SiegelModularExp k R) where
  carrier := {f | f.IsCuspidal}
  add_mem' {f g} hf hg T hT := by rw [SiegelModularExp.add_coeff, hf T hT, hg T hT, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf T hT := by rw [SiegelModularExp.smul_coeff, hf T hT, mul_zero]
/-- Exact identification $S_k(\Gamma_2) = \ker(\Phi)$. -/
theorem siegelCuspSubmodule_eq_ker_phi (k : ℕ) (R : Type*) [CommRing R] :
    siegelCuspSubmodule k R = LinearMap.ker (siegelPhiMap k R) := by
  ext f; exact isCuspidal_iff_siegelPhi_eq_zero f
/-- Injectivity of $S_k(\Gamma_2) \hookrightarrow M_k(\Gamma_2)$ in the exact sequence
$0 \to S_k(\Gamma_2) \to M_k(\Gamma_2) \xrightarrow{\Phi} M_k(\Gamma_1)$. -/
theorem siegelCusp_subtype_injective (k : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (siegelCuspSubmodule k R).subtype :=
  Subtype.val_injective
/-- Exactness at the middle term: $\mathrm{im}(S_k(\Gamma_2) \hookrightarrow M_k(\Gamma_2)) =
\ker(\Phi)$. -/
theorem siegelCusp_exact_at_middle (k : ℕ) (R : Type*) [CommRing R] :
    LinearMap.range (siegelCuspSubmodule k R).subtype = LinearMap.ker (siegelPhiMap k R) := by
  rw [Submodule.range_subtype, siegelCuspSubmodule_eq_ker_phi]
variable {k k₁ k₂ : ℕ} {R : Type*} [CommRing R]
/-- Left ideal closure: multiplying a cusp form by any Siegel modular form yields a cusp form. -/
theorem siegelCusp_mul_left {f : SiegelModularExp k₁ R} (hf : f ∈ siegelCuspSubmodule k₁ R)
    (g : SiegelModularExp k₂ R) : f.mul g ∈ siegelCuspSubmodule (k₁ + k₂) R := by
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hf ⊢
  rw [siegelPhiMap_mul, hf, zero_mul]
/-- Right ideal closure: multiplying any Siegel modular form by a cusp form yields a cusp form. -/
theorem siegelCusp_mul_right (f : SiegelModularExp k₁ R) {g : SiegelModularExp k₂ R}
    (hg : g ∈ siegelCuspSubmodule k₂ R) : f.mul g ∈ siegelCuspSubmodule (k₁ + k₂) R := by
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hg ⊢
  rw [siegelPhiMap_mul, hg, mul_zero]
/-- **Klingen Section Splitting**: any $R$-linear section $E : M_k(\Gamma_1) \to M_k(\Gamma_2)$
with $\Phi \circ E = \mathrm{id}$ yields the direct-sum decomposition
$M_k(\Gamma_2) = S_k(\Gamma_2) \oplus \mathrm{im}(E)$. -/
theorem klingen_section_splitting (E : EllipticModularExp R →ₗ[R] SiegelModularExp k R)
    (hsec : (siegelPhiMap k R).comp E = LinearMap.id) :
    IsCompl (siegelCuspSubmodule k R) (LinearMap.range E) ∧
      ∀ f : SiegelModularExp k R,
        ∃! p : SiegelModularExp k R × EllipticModularExp R,
          p.1 ∈ siegelCuspSubmodule k R ∧ f = p.1 + E p.2 := by
  have hE : ∀ g, siegelPhiMap k R (E g) = g := fun g ↦ LinearMap.congr_fun hsec g
  have hcompl : IsCompl (siegelCuspSubmodule k R) (LinearMap.range E) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, siegelCuspSubmodule_eq_ker_phi]
    constructor
    · rw [Submodule.eq_bot_iff]; rintro f ⟨hfker, ⟨g, rfl⟩⟩
      have hf0 : siegelPhiMap k R (E g) = 0 := hfker
      rw [hE] at hf0; rw [hf0, map_zero]
    · rw [Submodule.eq_top_iff']; intro f
      have hdecomp : f = (f - E (siegelPhiMap k R f)) + E (siegelPhiMap k R f) :=
        (sub_add_cancel f _).symm
      rw [hdecomp]
      exact Submodule.add_mem_sup (by rw [LinearMap.mem_ker, map_sub, hE, sub_self])
        ⟨siegelPhiMap k R f, rfl⟩
  refine ⟨hcompl, fun f ↦ ⟨(f - E (siegelPhiMap k R f), siegelPhiMap k R f),
    ⟨by rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker, map_sub, hE, sub_self],
      (sub_add_cancel f _).symm⟩, ?_⟩⟩
  rintro ⟨f₀, g⟩ ⟨hf₀, hEq⟩
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hf₀
  have hg : g = siegelPhiMap k R f := by rw [hEq, map_add, hf₀, zero_add, hE]
  exact Prod.ext (by rw [← hg, hEq, add_sub_cancel_right]) hg
/-- Boundary-stratum compatibility with `SiegelSatakeStrata`: vanishing along the $1$-dimensional
Klingen boundary stratum $\mathcal{A}_1$ ($\Phi f = 0$) automatically forces vanishing of the
$0$-dimensional Siegel cusp constant term $a(0)$ at $\mathcal{A}_0 < \mathcal{A}_1$. -/
theorem siegelPhi_zero_implies_siegelCuspA0_zero (f : SiegelModularExp k R)
    (h : siegelPhiMap k R f = 0) :
    SatakeCuspStratum.siegelCuspA0 < SatakeCuspStratum.klingenCuspA1 ∧ f.coeff 0 = 0 := by
  refine ⟨SatakeCuspStratum.siegelCuspA0_lt_klingenCuspA1, ?_⟩
  have h0 := congrArg (fun g ↦ g.coeff 0) h
  have hdiag : KoecherSym2.diag 0 0 = 0 := by ext <;> simp
  simpa [siegelPhiMap_coeff, hdiag] using h0
end CuspFormExactSequence
/-! ### 4. Hecke Operators $T(p)$, $T_1(p^2)$ and Exact Commutation with $\Phi$ -/
section HeckeOperators
/-- Genus-$1$ Hecke operator $T^{(1)}(p)$ on `EllipticModularExp R` of weight $k$. -/
def ellipticHeckeTp (k p : ℕ) (R : Type*) [CommRing R] :
    EllipticModularExp R →ₗ[R] EllipticModularExp R where
  toFun c := ⟨fun n ↦ c.coeff (p * n) +
    if p ∣ n then (p : R) ^ (k - 1) * c.coeff (n / p) else 0⟩
  map_add' c₁ c₂ := by ext n; simp only [EllipticModularExp.add_coeff]; split_ifs <;> ring
  map_smul' a c := by
    ext n; simp only [EllipticModularExp.smul_coeff, RingHom.id_apply]; split_ifs <;> ring
@[simp] theorem ellipticHeckeTp_coeff {R : Type*} [CommRing R] (k p : ℕ)
    (c : EllipticModularExp R) (n : ℕ) :
    (ellipticHeckeTp k p R c).coeff n =
      c.coeff (p * n) + if p ∣ n then (p : R) ^ (k - 1) * c.coeff (n / p) else 0 := by rfl
/-- Genus-$1$ Hecke operator $T^{(1)}(p^2)$ on `EllipticModularExp R` of weight $k$. -/
def ellipticHeckeTp2 (k p : ℕ) (R : Type*) [CommRing R] :
    EllipticModularExp R →ₗ[R] EllipticModularExp R where
  toFun c := ⟨fun n ↦ c.coeff (p ^ 2 * n) +
    (if p ∣ n then (p : R) ^ (k - 1) * c.coeff n else 0) +
    if p ^ 2 ∣ n then (p : R) ^ (2 * k - 2) * c.coeff (n / p ^ 2) else 0⟩
  map_add' c₁ c₂ := by ext n; simp only [EllipticModularExp.add_coeff]; split_ifs <;> ring
  map_smul' a c := by
    ext n; simp only [EllipticModularExp.smul_coeff, RingHom.id_apply]; split_ifs <;> ring
@[simp] theorem ellipticHeckeTp2_coeff {R : Type*} [CommRing R] (k p : ℕ)
    (c : EllipticModularExp R) (n : ℕ) :
    (ellipticHeckeTp2 k p R c).coeff n = c.coeff (p ^ 2 * n) +
      (if p ∣ n then (p : R) ^ (k - 1) * c.coeff n else 0) +
      if p ^ 2 ∣ n then (p : R) ^ (2 * k - 2) * c.coeff (n / p ^ 2) else 0 := by rfl
/-- Classical genus-$1$ Hecke quadratic relation $T^{(1)}(p)^2 = T^{(1)}(p^2) + p^{k-1} \mathrm{id}$
for prime $p$ and $k \ge 1$. -/
theorem ellipticHeckeTp_sq {k p : ℕ} {R : Type*} [CommRing R] (hp : p.Prime) (hk : 1 ≤ k)
    (c : EllipticModularExp R) :
    ellipticHeckeTp k p R (ellipticHeckeTp k p R c) =
      ellipticHeckeTp2 k p R c + (p : R) ^ (k - 1) • c := by
  ext n
  have hp_pos : 0 < p := hp.pos
  have hexp : k - 1 + (k - 1) = 2 * k - 2 := by omega
  simp only [ellipticHeckeTp_coeff, ellipticHeckeTp2_coeff, EllipticModularExp.add_coeff,
    EllipticModularExp.smul_coeff, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp_pos,
    show p * (p * n) = p ^ 2 * n by ring]
  by_cases hpn : p ∣ n
  · rcases hpn with ⟨m, rfl⟩
    have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp_pos
    have hmul : p * m = p * (p * m / p) := by rw [hdiv]
    have hdvd2 : p ^ 2 ∣ p * m ↔ p ∣ m := by
      rw [sq]; exact Nat.mul_dvd_mul_iff_left hp_pos
    by_cases hpm : p ∣ m
    · have hdiv2 : p * m / p ^ 2 = m / p := by
        rw [sq, ← Nat.div_div_eq_div_mul, hdiv]
      simp only [dvd_mul_right, hdiv, hpm, hdvd2.mpr hpm, hdiv2, ↓reduceIte]
      rw [← hexp, pow_add]; ring
    · simp only [dvd_mul_right, hdiv, hpm, hdvd2.not.mpr hpm, ↓reduceIte]; ring
  · have hnot2 : ¬ p ^ 2 ∣ n := fun h ↦ hpn (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h)
    simp only [hpn, hnot2, ↓reduceIte]; ring
/-- Standard $p + 1$ right-coset representatives for index-$p$ sublattices of $\mathbb{Z}^2$:
$U_\infty = \mathrm{diag}(p, 1)$ (`none`) and $U_j = \begin{pmatrix} 1 & 0 \\ j & p \end{pmatrix}$
(`some j`). -/
def heckeCosetMat (p : ℕ) : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (p : ℤ) else 0)
      else (if j = 0 then 0 else 1)
  | some a => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then (a.val : ℤ) else (p : ℤ))
/-- Determinant of every index-$p$ coset matrix equals $p$. -/
theorem det_heckeCosetMat (p : ℕ) (i : Option (Fin p)) : (heckeCosetMat p i).det = (p : ℤ) := by
  cases i <;> simp [heckeCosetMat, Matrix.det_fin_two]
/-- Exact divisibility predicate $d \mid T$ on half-integral symmetric $2 \times 2$ matrices. -/
def KoecherSym2.DvdBy (d : ℤ) (T : KoecherSym2) : Prop :=
  d ∣ T.n ∧ d ∣ T.r ∧ d ∣ T.m
/-- Decidability of `KoecherSym2.DvdBy`. -/
instance instDecidableDvdBy (d : ℤ) (T : KoecherSym2) : Decidable (T.DvdBy d) :=
  inferInstanceAs (Decidable (d ∣ T.n ∧ d ∣ T.r ∧ d ∣ T.m))
/-- Exact integer quotient $T / d$ entrywise on `KoecherSym2`. -/
def KoecherSym2.divInt (T : KoecherSym2) (d : ℤ) : KoecherSym2 :=
  ⟨T.n / d, T.r / d, T.m / d⟩
private theorem divInt_mul_cancel {d : ℤ} {T : KoecherSym2} (h : T.DvdBy d) :
    d • T.divInt d = T := by
  ext
  · exact Int.mul_ediv_cancel' h.1
  · exact Int.mul_ediv_cancel' h.2.1
  · exact Int.mul_ediv_cancel' h.2.2
private theorem dvdBy_unimodAct {d : ℤ} {T : KoecherSym2} (h : T.DvdBy d)
    (U : Matrix (Fin 2) (Fin 2) ℤ) : (T.unimodAct U).DvdBy d := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [KoecherSym2.unimodAct_n, ha, hb, hc]
    exact ⟨U 0 0 * U 0 0 * a + U 0 0 * U 1 0 * b + U 1 0 * U 1 0 * c, by ring⟩
  · rw [KoecherSym2.unimodAct_r, ha, hb, hc]
    exact ⟨2 * U 0 0 * U 0 1 * a + (U 0 0 * U 1 1 + U 1 0 * U 0 1) * b +
      2 * U 1 0 * U 1 1 * c, by ring⟩
  · rw [KoecherSym2.unimodAct_m, ha, hb, hc]
    exact ⟨U 0 1 * U 0 1 * a + U 0 1 * U 1 1 * b + U 1 1 * U 1 1 * c, by ring⟩
private theorem dvdBy_unimodAct_iff {d : ℤ} (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : KoecherSym2) : (T.unimodAct g.val).DvdBy d ↔ T.DvdBy d :=
  ⟨fun h ↦ by
    have h' := dvdBy_unimodAct h g⁻¹.val
    rwa [KoecherSym2.unimodAct_gl_inv_cancel] at h',
   fun h ↦ dvdBy_unimodAct h g.val⟩
private theorem divInt_unimodAct {d : ℤ} (hd : d ≠ 0) {T : KoecherSym2} (h : T.DvdBy d)
    (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (T.unimodAct U).divInt d = (T.divInt d).unimodAct U := by
  have h1 : d • (T.unimodAct U).divInt d = d • (T.divInt d).unimodAct U := by
    rw [divInt_mul_cancel (dvdBy_unimodAct h U), ← KoecherSym2.unimodAct_zsmul,
      divInt_mul_cancel h]
  ext
  · exact mul_left_cancel₀ hd (congrArg KoecherSym2.n h1)
  · exact mul_left_cancel₀ hd (congrArg KoecherSym2.r h1)
  · exact mul_left_cancel₀ hd (congrArg KoecherSym2.m h1)
private theorem isPosSemidef_zsmul_iff {d : ℤ} (hd : 0 < d) (T : KoecherSym2) :
    (d • T).IsPosSemidef ↔ T.IsPosSemidef := by
  have hd_disc : (d • T).disc = d ^ 2 * T.disc := by
    simp only [KoecherSym2.disc_eq, KoecherSym2.zsmul_n, KoecherSym2.zsmul_r, KoecherSym2.zsmul_m]
    ring
  rw [KoecherSym2.isPosSemidef_iff, KoecherSym2.isPosSemidef_iff]
  simp only [KoecherSym2.zsmul_n, KoecherSym2.zsmul_m, hd_disc]
  exact ⟨fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2.1],
      by nlinarith [h.2.2, sq_pos_of_pos hd]⟩,
    fun h ↦ ⟨mul_nonneg hd.le h.1, mul_nonneg hd.le h.2.1,
      mul_nonneg (sq_nonneg d) h.2.2⟩⟩
private theorem isPosSemidef_of_unimodAct_det_ne_zero {T : KoecherSym2}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hdet : U.det ≠ 0) (hU : (T.unimodAct U).IsPosSemidef) :
    T.IsPosSemidef := by
  rw [KoecherSym2.isPosSemidef_iff_quadForm_nonneg]; intro x y
  have hq := (KoecherSym2.isPosSemidef_iff_quadForm_nonneg _).mp hU
    (U 1 1 * x - U 0 1 * y) (-U 1 0 * x + U 0 0 * y)
  have hsq : U.det ^ 2 * T.quadForm x y =
      (T.unimodAct U).quadForm (U 1 1 * x - U 0 1 * y) (-U 1 0 * x + U 0 0 * y) := by
    simp only [KoecherSym2.quadForm_eq, KoecherSym2.unimodAct_n, KoecherSym2.unimodAct_r,
      KoecherSym2.unimodAct_m, Matrix.det_fin_two]; ring
  nlinarith [hsq, sq_pos_of_ne_zero hdet]
private def gl2OfDet (H : Matrix (Fin 2) (Fin 2) ℤ) (hdet : H.det = 1 ∨ H.det = -1) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  let s : ℤ := H.det
  let invH : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then s * H 1 1 else -s * H 0 1)
    else (if j = 0 then -s * H 1 0 else s * H 0 0)
  have hs2 : s * s = 1 := by rcases hdet with h | h <;> simp [s, h]
  have hdet' : H 0 0 * H 1 1 - H 0 1 * H 1 0 = s := by
    simpa [s] using (Matrix.det_fin_two H).symm
  ⟨H, invH,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [invH, Matrix.mul_apply, Fin.sum_univ_two]
       · linear_combination s * hdet' + hs2
       · ring
       · ring
       · linear_combination s * hdet' + hs2,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [invH, Matrix.mul_apply, Fin.sum_univ_two]
       · linear_combination s * hdet' + hs2
       · ring
       · ring
       · linear_combination s * hdet' + hs2⟩
private theorem mk_gl2_of_coset_mul {p : ℕ} (hp : p.Prime) {M Hmat : Matrix (Fin 2) (Fin 2) ℤ}
    (i : Option (Fin p)) (hmul : heckeCosetMat p i * Hmat = M)
    (hdet : M.det = (p : ℤ) ∨ M.det = -(p : ℤ)) :
    ∃ H : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      M = heckeCosetMat p i * H.val ∧ H.val.det = if M.det = (p : ℤ) then 1 else -1 := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hHdet_mul : (p : ℤ) * Hmat.det = M.det := by
    have := congrArg Matrix.det hmul; rwa [Matrix.det_mul, det_heckeCosetMat] at this
  have hHdet : Hmat.det = if M.det = (p : ℤ) then 1 else -1 := by
    rcases hdet with h | h
    · simp only [h, ↓reduceIte]; exact mul_left_cancel₀ hpZ (by linarith)
    · have hne : -(p : ℤ) ≠ (p : ℤ) := by have := hp.pos; omega
      simp only [h, hne, ↓reduceIte]; exact mul_left_cancel₀ hpZ (by linarith)
  have hpm : Hmat.det = 1 ∨ Hmat.det = -1 := by split_ifs at hHdet <;> simp [hHdet]
  exact ⟨gl2OfDet Hmat hpm, hmul.symm, hHdet⟩
private theorem exists_heckeCoset_factor {p : ℕ} (hp : p.Prime)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (p : ℤ) ∨ M.det = -(p : ℤ)) :
    ∃ (i : Option (Fin p)) (H : Matrix.GeneralLinearGroup (Fin 2) ℤ),
      M = heckeCosetMat p i * H.val ∧ H.val.det = if M.det = (p : ℤ) then 1 else -1 := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_det : (p : ℤ) ∣ M.det := by rcases hdet with h | h <;> simp [h]
  by_cases hrow0 : (p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1
  · let Hmat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 then M 0 j / (p : ℤ) else M 1 j
    obtain ⟨H, h1, h2⟩ := mk_gl2_of_coset_mul (Hmat := Hmat) hp none (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [heckeCosetMat, Hmat, Matrix.mul_apply, Fin.sum_univ_two,
          Int.mul_ediv_cancel' hrow0.1, Int.mul_ediv_cancel' hrow0.2]) hdet
    exact ⟨none, H, h1, h2⟩
  · have hsolve : ∀ (x y : ℤ), ¬ (p : ℤ) ∣ x → ∃ j : Fin p, (p : ℤ) ∣ y - (j.val : ℤ) * x := by
      intro x y hx
      have hcop : Int.gcd x (p : ℤ) = 1 := by
        have hdvd : (Int.gcd x (p : ℤ) : ℕ) ∣ p := by
          exact_mod_cast Int.gcd_dvd_right (a := x) (b := (p : ℤ))
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact h1
        · exfalso; apply hx; have := Int.gcd_dvd_left (a := x) (b := (p : ℤ)); rwa [hp'] at this
      have hbez : x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ) = 1 := by
        have := Int.gcd_eq_gcd_ab x (p : ℤ); rw [hcop, Nat.cast_one] at this; linarith
      let t : ℤ := (y * Int.gcdA x (p : ℤ)) % (p : ℤ)
      have ht0 : 0 ≤ t := Int.emod_nonneg _ hpZ
      have htp : t < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
      refine ⟨⟨t.toNat, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg ht0]
      have hmod : (p : ℤ) ∣ y * Int.gcdA x (p : ℤ) - t :=
        ⟨y * Int.gcdA x (p : ℤ) / (p : ℤ), by
          have := Int.mul_ediv_add_emod (y * Int.gcdA x (p : ℤ)) (p : ℤ); dsimp only [t]; linarith⟩
      rcases hmod with ⟨q, hq⟩
      exact ⟨y * Int.gcdB x (p : ℤ) + q * x, by
        calc y - t * x = y * (x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ)) - t * x :=
              by rw [hbez, mul_one]
          _ = (y * Int.gcdA x (p : ℤ) - t) * x + (p : ℤ) * (y * Int.gcdB x (p : ℤ)) := by ring
          _ = (p : ℤ) * (y * Int.gcdB x (p : ℤ) + q * x) := by rw [hq]; ring⟩
    have hexj : ∃ j : Fin p, (p : ℤ) ∣ M 1 0 - (j.val : ℤ) * M 0 0 ∧
        (p : ℤ) ∣ M 1 1 - (j.val : ℤ) * M 0 1 := by
      by_cases h00 : (p : ℤ) ∣ M 0 0
      · have h01 : ¬ (p : ℤ) ∣ M 0 1 := fun h ↦ hrow0 ⟨h00, h⟩
        obtain ⟨j, hj1⟩ := hsolve (M 0 1) (M 1 1) h01
        refine ⟨j, (hp_primeZ.dvd_or_dvd ?_).resolve_left h01, hj1⟩
        have hEq : M 0 1 * (M 1 0 - (j.val : ℤ) * M 0 0) =
            -M.det + M 0 0 * (M 1 1 - (j.val : ℤ) * M 0 1) := by rw [Matrix.det_fin_two]; ring
        rw [hEq]; exact dvd_add (dvd_neg.mpr hdvd_det) (dvd_mul_of_dvd_right hj1 _)
      · obtain ⟨j, hj0⟩ := hsolve (M 0 0) (M 1 0) h00
        refine ⟨j, hj0, (hp_primeZ.dvd_or_dvd ?_).resolve_left h00⟩
        have hEq : M 0 0 * (M 1 1 - (j.val : ℤ) * M 0 1) =
            M.det + M 0 1 * (M 1 0 - (j.val : ℤ) * M 0 0) := by rw [Matrix.det_fin_two]; ring
        rw [hEq]; exact dvd_add hdvd_det (dvd_mul_of_dvd_right hj0 _)
    obtain ⟨j, hj0, hj1⟩ := hexj
    let Hmat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i k ↦
      if i = 0 then M 0 k else (M 1 k - (j.val : ℤ) * M 0 k) / (p : ℤ)
    obtain ⟨H, h1, h2⟩ := mk_gl2_of_coset_mul (Hmat := Hmat) hp (some j) (by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [heckeCosetMat, Hmat, Matrix.mul_apply, Fin.sum_univ_two,
          Int.mul_ediv_cancel' hj0, Int.mul_ediv_cancel' hj1]) hdet
    exact ⟨some j, H, h1, h2⟩
private theorem heckeCoset_unique {p : ℕ} (hp : p.Prime) {i₁ i₂ : Option (Fin p)}
    {H₁ H₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hEq : heckeCosetMat p i₁ * H₁.val = heckeCosetMat p i₂ * H₂.val) : i₁ = i₂ := by
  have hnone_ne : ∀ (j : Fin p) (K : Matrix (Fin 2) (Fin 2) ℤ),
      heckeCosetMat p none * K ≠ heckeCosetMat p (some j) := fun j K hK ↦ by
    have h00 := congrFun (congrFun hK 0) 0
    simp only [heckeCosetMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
      zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide] at h00
    have hp1 : p ∣ 1 := Int.ofNat_dvd.mp ⟨K 0 0, h00.symm⟩
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  let K := (H₁ * H₂⁻¹).val
  have hK : heckeCosetMat p i₁ * K = heckeCosetMat p i₂ := by
    change heckeCosetMat p i₁ * (H₁.val * H₂⁻¹.val) = heckeCosetMat p i₂
    rw [← Matrix.mul_assoc, hEq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  cases i₁ with
  | none => cases i₂ with | none => rfl | some j₂ => exact absurd hK (hnone_ne j₂ K)
  | some j₁ =>
    cases i₂ with
    | none =>
      exact absurd (by
        change heckeCosetMat p none * (H₂.val * H₁⁻¹.val) = heckeCosetMat p (some j₁)
        rw [← Matrix.mul_assoc, ← hEq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
        (hnone_ne j₁ (H₂ * H₁⁻¹).val)
    | some j₂ =>
      have h00 := congrFun (congrFun hK 0) 0; have h10 := congrFun (congrFun hK 1) 0
      simp only [heckeCosetMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        ↓reduceIte, one_mul, zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide] at h00 h10
      rw [h00, mul_one] at h10
      rcases (⟨K 1 0, by linarith⟩ : (p : ℤ) ∣ (j₂.val : ℤ) - (j₁.val : ℤ)) with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith [j₁.isLt, j₂.isLt]
      rw [hq0, mul_zero] at hq
      exact congrArg some (Fin.ext (by omega))
private theorem exists_heckeCoset_perm {p : ℕ} (hp : p.Prime)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    ∃ σ : Option (Fin p) → Option (Fin p), Function.Bijective σ ∧
      ∀ i, ∃ H : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        g.val * heckeCosetMat p i = heckeCosetMat p (σ i) * H.val ∧ H.val.det = g.val.det := by
  have hfac : ∀ i : Option (Fin p),
      ∃ (j : Option (Fin p)) (H : Matrix.GeneralLinearGroup (Fin 2) ℤ),
        g.val * heckeCosetMat p i = heckeCosetMat p j * H.val ∧ H.val.det = g.val.det := fun i ↦ by
    have hdetM : (g.val * heckeCosetMat p i).det = (p : ℤ) ∨
        (g.val * heckeCosetMat p i).det = -(p : ℤ) := by
      rw [Matrix.det_mul, det_heckeCosetMat]
      rcases KoecherSym2.gl2_det_eq_one_or_neg_one g with hg | hg <;> simp [hg]
    obtain ⟨j, H, hmul, hHdet⟩ := exists_heckeCoset_factor hp (g.val * heckeCosetMat p i) hdetM
    refine ⟨j, H, hmul, ?_⟩
    rw [hHdet, Matrix.det_mul, det_heckeCosetMat]
    rcases KoecherSym2.gl2_det_eq_one_or_neg_one g with hg | hg
    · simp [hg]
    · have hp_ne : -(p : ℤ) ≠ (p : ℤ) := by have := hp.pos; omega
      simp [hg, hp_ne]
  let σ : Option (Fin p) → Option (Fin p) := fun i ↦ (hfac i).choose
  have hσ_spec : ∀ i, ∃ H : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      g.val * heckeCosetMat p i = heckeCosetMat p (σ i) * H.val ∧ H.val.det = g.val.det :=
    fun i ↦ (hfac i).choose_spec
  have hσ_inj : Function.Injective σ := fun i₁ i₂ hEq ↦ by
    obtain ⟨H₁, h₁, _⟩ := hσ_spec i₁; obtain ⟨H₂, h₂, _⟩ := hσ_spec i₂; rw [hEq] at h₁
    have h1' : g.val * (heckeCosetMat p i₁ * H₁⁻¹.val) = heckeCosetMat p (σ i₂) := by
      rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have h2' : g.val * (heckeCosetMat p i₂ * H₂⁻¹.val) = heckeCosetMat p (σ i₂) := by
      rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have h3 := congrArg (g⁻¹.val * ·) (h1'.trans h2'.symm)
    exact heckeCoset_unique hp
      (by simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using h3)
  exact ⟨σ, Finite.injective_iff_bijective.mp hσ_inj, hσ_spec⟩
private theorem heckeCoset_sum_gl2_inv {k p : ℕ} {R : Type*} [CommRing R] (hp : p.Prime)
    (d : ℤ) (hd : 0 < d) (f : SiegelModularExp k R)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (T : KoecherSym2) :
    (∑ i : Option (Fin p),
        if ((T.unimodAct g.val).unimodAct (heckeCosetMat p i)).DvdBy d then
          f.coeff (((T.unimodAct g.val).unimodAct (heckeCosetMat p i)).divInt d) else 0) =
      (g.val.det : R) ^ k * ∑ i : Option (Fin p),
        if (T.unimodAct (heckeCosetMat p i)).DvdBy d then
          f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt d) else 0 := by
  obtain ⟨σ, hσ_bij, hσ_spec⟩ := exists_heckeCoset_perm hp g
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ hσ_bij.1 h)
    (fun j _ ↦ by obtain ⟨i, hi⟩ := hσ_bij.2 j; exact ⟨i, Finset.mem_univ _, hi⟩) (fun i _ ↦ ?_)
  obtain ⟨H, hmul, hHdet⟩ := hσ_spec i
  rw [← KoecherSym2.unimodAct_mul, hmul, KoecherSym2.unimodAct_mul]
  simp only [dvdBy_unimodAct_iff]
  split_ifs with hdvd
  · rw [divInt_unimodAct (ne_of_gt hd) hdvd, f.gl2_inv H, hHdet]
  · simp
/-- Isotropic-line count $N_p(T) = \#\{i \in \mathbb{P}^1(\mathbb{F}_p) \mid p \mid U_i^T T U_i\}$
appearing in the genus-$2$ Hecke operator $T_1(p^2)$. -/
def heckeIsoCount (p : ℕ) (T : KoecherSym2) : ℕ :=
  (Finset.univ.filter fun i : Option (Fin p) ↦ (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ)).card
/-- $\mathrm{GL}_2(\mathbb{Z})$-invariance of the isotropic-line count $N_p(T)$. -/
theorem heckeIsoCount_unimodAct {p : ℕ} (hp : p.Prime) (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (T : KoecherSym2) : heckeIsoCount p (T.unimodAct g.val) = heckeIsoCount p T := by
  obtain ⟨σ, hσ_bij, hσ_spec⟩ := exists_heckeCoset_perm hp g
  unfold heckeIsoCount
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hσ_bij.1 h)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨H, hmul, _⟩ := hσ_spec i
    rwa [← KoecherSym2.unimodAct_mul, hmul, KoecherSym2.unimodAct_mul, dvdBy_unimodAct_iff] at hi
  · obtain ⟨i, rfl⟩ := hσ_bij.2 j; refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨H, hmul, _⟩ := hσ_spec i
    rwa [← KoecherSym2.unimodAct_mul, hmul, KoecherSym2.unimodAct_mul, dvdBy_unimodAct_iff]
/-- **Genus-$2$ Hecke Operator $T(p)$** on $M_k(\Gamma_2)$ for a prime $p$ ($k \ge 2$). -/
def siegelExpHeckeTp (k : ℕ) {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] SiegelModularExp k R where
  toFun f :=
    { coeff := fun T ↦
        f.coeff ((p : ℤ) • T) +
        (p : R) ^ (k - 2) * ∑ i : Option (Fin p),
          (if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
            f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0) +
        if T.DvdBy (p : ℤ) then (p : R) ^ (2 * k - 3) * f.coeff (T.divInt (p : ℤ)) else 0
      support_psd := fun T hT ↦ by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have h1 : f.coeff ((p : ℤ) • T) = 0 :=
          f.support_psd _ (fun h ↦ hT ((isPosSemidef_zsmul_iff hp_pos T).mp h))
        have h2 : ∀ i : Option (Fin p),
            (if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
              f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0) = 0 := fun i ↦ by
          split_ifs with hdvd
          · refine f.support_psd _ (fun hpsd ↦ hT (isPosSemidef_of_unimodAct_det_ne_zero
              (U := heckeCosetMat p i)
              (by rw [det_heckeCosetMat]; exact ne_of_gt hp_pos) ?_))
            rw [← divInt_mul_cancel hdvd]; exact (isPosSemidef_zsmul_iff hp_pos _).mpr hpsd
          · rfl
        have h3 : (if T.DvdBy (p : ℤ) then
            (p : R) ^ (2 * k - 3) * f.coeff (T.divInt (p : ℤ)) else 0) = 0 := by
          split_ifs with hdvd
          · rw [f.support_psd _ (fun hpsd ↦ hT (by
              rw [← divInt_mul_cancel hdvd]; exact (isPosSemidef_zsmul_iff hp_pos _).mpr hpsd)),
              mul_zero]
          · rfl
        rw [h1, Finset.sum_eq_zero (fun i _ ↦ h2 i), h3]; simp
      gl2_inv := fun g T ↦ by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have hterm1 : f.coeff ((p : ℤ) • T.unimodAct g.val) =
            (g.val.det : R) ^ k * f.coeff ((p : ℤ) • T) := by
          rw [← KoecherSym2.unimodAct_zsmul, f.gl2_inv g]
        have hterm2 := heckeCoset_sum_gl2_inv hp (p : ℤ) hp_pos f g T
        have hterm3 : (if (T.unimodAct g.val).DvdBy (p : ℤ) then
            (p : R) ^ (2 * k - 3) * f.coeff ((T.unimodAct g.val).divInt (p : ℤ)) else 0) =
            (g.val.det : R) ^ k * (if T.DvdBy (p : ℤ) then
              (p : R) ^ (2 * k - 3) * f.coeff (T.divInt (p : ℤ)) else 0) := by
          simp only [dvdBy_unimodAct_iff]; split_ifs with hdvd
          · rw [divInt_unimodAct (ne_of_gt hp_pos) hdvd, f.gl2_inv g]; ring
          · simp
        rw [hterm1, hterm2, hterm3]; ring }
  map_add' f₁ f₂ := by
    ext T; simp only [SiegelModularExp.add_coeff]
    have hsum : (∑ i : Option (Fin p),
        if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
          f₁.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) +
          f₂.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0) =
        (∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
          f₁.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0) +
        ∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
          f₂.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum]; split_ifs <;> ring
  map_smul' c f := by
    ext T; simp only [SiegelModularExp.smul_coeff, RingHom.id_apply]
    have hsum : (∑ i : Option (Fin p),
        if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
          c * f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0) =
        c * ∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
          f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt (p : ℤ)) else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum]; split_ifs <;> ring
/-- **Genus-$2$ Hecke Operator $T_1(p^2)$** on $M_k(\Gamma_2)$ for a prime $p$ ($k \ge 3$). -/
def siegelHeckeT1p2 (k : ℕ) {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] SiegelModularExp k R where
  toFun f :=
    { coeff := fun T ↦
        (p : R) ^ (k - 3) * ∑ i : Option (Fin p), f.coeff (T.unimodAct (heckeCosetMat p i)) +
        (p : R) ^ (2 * k - 6) * (((p : R) * (heckeIsoCount p T : R) - ((p : R) + 1)) * f.coeff T) +
        (p : R) ^ (3 * k - 6) * ∑ i : Option (Fin p),
          if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
            f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0
      support_psd := fun T hT ↦ by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
        have hnotU : ∀ i : Option (Fin p), ¬ (T.unimodAct (heckeCosetMat p i)).IsPosSemidef :=
          fun i hU ↦ hT (isPosSemidef_of_unimodAct_det_ne_zero
            (by rw [det_heckeCosetMat]; exact ne_of_gt hp_pos) hU)
        have h3 : ∀ i : Option (Fin p),
            (if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
              f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0) = 0 :=
          fun i ↦ by
            split_ifs with hdvd
            · refine f.support_psd _ (fun hpsd ↦ hnotU i ?_)
              rw [← divInt_mul_cancel hdvd]; exact (isPosSemidef_zsmul_iff hp2_pos _).mpr hpsd
            · rfl
        rw [Finset.sum_eq_zero (fun i _ ↦ f.support_psd _ (hnotU i)), f.support_psd T hT,
          Finset.sum_eq_zero (fun i _ ↦ h3 i)]; simp
      gl2_inv := fun g T ↦ by
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hp.pos)
        have hterm1 : (∑ i : Option (Fin p),
            f.coeff ((T.unimodAct g.val).unimodAct (heckeCosetMat p i))) =
            (g.val.det : R) ^ k * ∑ i : Option (Fin p),
              f.coeff (T.unimodAct (heckeCosetMat p i)) := by
          simpa only [KoecherSym2.DvdBy, one_dvd, and_self, ↓reduceIte, KoecherSym2.divInt,
            Int.ediv_one] using heckeCoset_sum_gl2_inv hp 1 zero_lt_one f g T
        have hterm3 := heckeCoset_sum_gl2_inv hp ((p : ℤ) ^ 2) hp2_pos f g T
        rw [hterm1, heckeIsoCount_unimodAct hp g T, f.gl2_inv g T, hterm3]; ring }
  map_add' f₁ f₂ := by
    ext T; simp only [SiegelModularExp.add_coeff]
    have hsum1 : (∑ i : Option (Fin p), (f₁.coeff (T.unimodAct (heckeCosetMat p i)) +
        f₂.coeff (T.unimodAct (heckeCosetMat p i)))) = _ := Finset.sum_add_distrib
    have hsum3 : (∑ i : Option (Fin p),
        if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
          f₁.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) +
          f₂.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0) =
        (∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
          f₁.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0) +
        ∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
          f₂.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum1, hsum3]; ring
  map_smul' c f := by
    ext T; simp only [SiegelModularExp.smul_coeff, RingHom.id_apply]
    have hsum1 : (∑ i : Option (Fin p), c * f.coeff (T.unimodAct (heckeCosetMat p i))) =
        c * ∑ i, f.coeff (T.unimodAct (heckeCosetMat p i)) := (Finset.mul_sum _ _ _).symm
    have hsum3 : (∑ i : Option (Fin p),
        if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
          c * f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0) =
        c * ∑ i : Option (Fin p), if (T.unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
          f.coeff ((T.unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2)) else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum1, hsum3]; ring
private theorem diag_zero_unimodAct_heckeCosetMat (p n : ℕ) (i : Option (Fin p)) :
    (KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i) =
      match i with
      | none => KoecherSym2.diag (((p ^ 2 * n : ℕ) : ℤ)) 0
      | some _ => KoecherSym2.diag (n : ℤ) 0 := by
  cases i <;> (ext <;> simp [KoecherSym2.unimodAct_n, KoecherSym2.unimodAct_r,
    KoecherSym2.unimodAct_m, heckeCosetMat, mul_comm])
private theorem diag_zero_dvdBy_iff (d n : ℕ) :
    (KoecherSym2.diag (n : ℤ) 0).DvdBy (d : ℤ) ↔ d ∣ n := by
  simp only [KoecherSym2.DvdBy, KoecherSym2.diag_n, KoecherSym2.diag_r, KoecherSym2.diag_m,
    dvd_zero, and_true]; exact Int.ofNat_dvd
private theorem diag_zero_divInt (d n : ℕ) :
    (KoecherSym2.diag (n : ℤ) 0).divInt (d : ℤ) = KoecherSym2.diag ((n / d : ℕ) : ℤ) 0 := by
  ext <;> simp [KoecherSym2.divInt]
variable {k : ℕ} {R : Type*} [CommRing R]
/-- **Exact Hecke--$\Phi$ Commutation for $T(p)$**:
$\Phi(T(p) f) = (1 + p^{k-2}) T^{(1)}(p)(\Phi f)$ for any prime $p$ and weight $k \ge 2$. -/
theorem siegelPhiMap_comp_heckeTp {p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (f : SiegelModularExp k R) :
    siegelPhiMap k R (siegelExpHeckeTp k hp R f) =
      (1 + (p : R) ^ (k - 2)) • ellipticHeckeTp k p R (siegelPhiMap k R f) := by
  ext n
  have hp_pos : 0 < p := hp.pos
  have h1 : (p : ℤ) • KoecherSym2.diag (n : ℤ) 0 = KoecherSym2.diag ((p * n : ℕ) : ℤ) 0 := by
    ext <;> simp
  have hdiv_pn : p ^ 2 * n / p = p * n := by
    rw [show p ^ 2 * n = p * (p * n) by ring, Nat.mul_div_cancel_left _ hp_pos]
  have hdvd_p2 : p ∣ p ^ 2 * n := ⟨p * n, by ring⟩
  have hsum : (∑ i : Option (Fin p),
      if ((KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i)).DvdBy (p : ℤ) then
        f.coeff (((KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i)).divInt (p : ℤ))
      else 0) =
      f.coeff (KoecherSym2.diag ((p * n : ℕ) : ℤ) 0) +
      (p : R) * (if p ∣ n then f.coeff (KoecherSym2.diag ((n / p : ℕ) : ℤ) 0) else 0) := by
    rw [Fintype.sum_option]
    simp only [diag_zero_unimodAct_heckeCosetMat, diag_zero_dvdBy_iff, diag_zero_divInt,
      hdvd_p2, hdiv_pn, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  change f.coeff ((p : ℤ) • KoecherSym2.diag (n : ℤ) 0) +
      (p : R) ^ (k - 2) * _ + (if (KoecherSym2.diag (n : ℤ) 0).DvdBy (p : ℤ) then _ else 0) = _
  rw [h1, hsum, diag_zero_divInt]
  simp only [diag_zero_dvdBy_iff, EllipticModularExp.smul_coeff, ellipticHeckeTp_coeff,
    siegelPhiMap_coeff]
  have hp1 : (p : R) ^ (k - 2) * (p : R) = (p : R) ^ (k - 1) := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have hp2 : (p : R) ^ (k - 2) * (p : R) ^ (k - 1) = (p : R) ^ (2 * k - 3) := by
    rw [← pow_add, show k - 2 + (k - 1) = 2 * k - 3 by omega]
  split_ifs with hpn
  · linear_combination (f.coeff (KoecherSym2.diag ((n / p : ℕ) : ℤ) 0)) * (hp1 - hp2)
  · ring
/-- **Exact Hecke--$\Phi$ Commutation for $T_1(p^2)$**:
$\Phi(T_1(p^2) f) = p^{k-3} T^{(1)}(p^2)(\Phi f) + (p^{k-2} + p^{3k-6} - p^{2k-6}) \Phi(f)$
for any prime $p$ and weight $k \ge 3$. -/
theorem siegelPhiMap_comp_heckeT1p2 {p : ℕ} (hp : p.Prime) (hk : 3 ≤ k)
    (f : SiegelModularExp k R) :
    siegelPhiMap k R (siegelHeckeT1p2 k hp R f) =
      (p : R) ^ (k - 3) • ellipticHeckeTp2 k p R (siegelPhiMap k R f) +
      ((p : R) ^ (k - 2) + (p : R) ^ (3 * k - 6) - (p : R) ^ (2 * k - 6)) •
        siegelPhiMap k R f := by
  ext n
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hdvd_p2 : p ∣ p ^ 2 * n := ⟨p * n, by ring⟩
  have hdiv_p2 : p ^ 2 * n / p ^ 2 = n := Nat.mul_div_cancel_left n hp2_pos
  have hsum1 : (∑ i : Option (Fin p),
      f.coeff ((KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i))) =
      f.coeff (KoecherSym2.diag ((p ^ 2 * n : ℕ) : ℤ) 0) +
      (p : R) * f.coeff (KoecherSym2.diag (n : ℤ) 0) := by
    rw [Fintype.sum_option]
    simp only [diag_zero_unimodAct_heckeCosetMat, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum3 : (∑ i : Option (Fin p),
      if ((KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i)).DvdBy ((p : ℤ) ^ 2) then
        f.coeff (((KoecherSym2.diag (n : ℤ) 0).unimodAct (heckeCosetMat p i)).divInt ((p : ℤ) ^ 2))
      else 0) =
      f.coeff (KoecherSym2.diag (n : ℤ) 0) +
      (p : R) * (if p ^ 2 ∣ n then f.coeff (KoecherSym2.diag ((n / p ^ 2 : ℕ) : ℤ) 0) else 0) := by
    rw [Fintype.sum_option]
    have hcast : ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [hcast, diag_zero_unimodAct_heckeCosetMat, diag_zero_dvdBy_iff, diag_zero_divInt,
      dvd_mul_right, hdiv_p2, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hN : heckeIsoCount p (KoecherSym2.diag (n : ℤ) 0) = if p ∣ n then p + 1 else 1 := by
    unfold heckeIsoCount
    have hcard : ∀ (P : Option (Fin p) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (if P none then 1 else 0) + (Finset.univ.filter fun j : Fin p ↦ P (some j)).card := by
      intro P _
      have h1 : (Finset.univ.filter P).card = ∑ i : Option (Fin p), if P i then 1 else 0 := by
        simp [Finset.sum_boole]
      have h2 : (Finset.univ.filter fun j : Fin p ↦ P (some j)).card =
          ∑ j : Fin p, if P (some j) then 1 else 0 := by simp [Finset.sum_boole]
      rw [h1, h2, Fintype.sum_option]
    rw [hcard]
    simp only [diag_zero_unimodAct_heckeCosetMat, diag_zero_dvdBy_iff, hdvd_p2, ↓reduceIte]
    split_ifs with hpn <;> simp [hpn, add_comm]
  change (p : R) ^ (k - 3) * _ + (p : R) ^ (2 * k - 6) * _ + (p : R) ^ (3 * k - 6) * _ = _
  rw [hsum1, hsum3, hN]
  simp only [EllipticModularExp.add_coeff, EllipticModularExp.smul_coeff, ellipticHeckeTp2_coeff,
    siegelPhiMap_coeff]
  have hp1 : (p : R) ^ (k - 3) * (p : R) = (p : R) ^ (k - 2) := by
    rw [← pow_succ, show k - 3 + 1 = k - 2 by omega]
  have hp2 : (p : R) ^ (k - 3) * (p : R) ^ (k - 1) = (p : R) ^ (2 * k - 6) * (p : R) ^ 2 := by
    rw [← pow_add, ← pow_add, show k - 3 + (k - 1) = 2 * k - 6 + 2 by omega]
  have hp3 : (p : R) ^ (k - 3) * (p : R) ^ (2 * k - 2) = (p : R) ^ (3 * k - 6) * (p : R) := by
    rw [← pow_add, ← pow_succ, show k - 3 + (2 * k - 2) = 3 * k - 6 + 1 by omega]
  by_cases hpn : p ∣ n
  · by_cases hp2n : p ^ 2 ∣ n
    · simp only [hpn, hp2n, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linear_combination (f.coeff (KoecherSym2.diag (n : ℤ) 0)) * (hp1 - hp2) -
        (f.coeff (KoecherSym2.diag ((n / p ^ 2 : ℕ) : ℤ) 0)) * hp3
    · simp only [hpn, hp2n, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linear_combination (f.coeff (KoecherSym2.diag (n : ℤ) 0)) * (hp1 - hp2)
  · have hp2n : ¬ p ^ 2 ∣ n := fun h ↦ hpn (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h)
    simp only [hpn, hp2n, ↓reduceIte, Nat.cast_one]
    linear_combination (f.coeff (KoecherSym2.diag (n : ℤ) 0)) * hp1
/-- $T(p)$ preserves the cusp form space $S_k(\Gamma_2)$ ($k \ge 2$). -/
theorem siegelHeckeTp_mem_cusp {p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {f : SiegelModularExp k R} (hf : f ∈ siegelCuspSubmodule k R) :
    siegelExpHeckeTp k hp R f ∈ siegelCuspSubmodule k R := by
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker, siegelPhiMap_comp_heckeTp hp hk]
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hf
  rw [hf, map_zero, smul_zero]
/-- $T_1(p^2)$ preserves the cusp form space $S_k(\Gamma_2)$ ($k \ge 3$). -/
theorem siegelHeckeT1p2_mem_cusp {p : ℕ} (hp : p.Prime) (hk : 3 ≤ k)
    {f : SiegelModularExp k R} (hf : f ∈ siegelCuspSubmodule k R) :
    siegelHeckeT1p2 k hp R f ∈ siegelCuspSubmodule k R := by
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker, siegelPhiMap_comp_heckeT1p2 hp hk]
  rw [siegelCuspSubmodule_eq_ker_phi, LinearMap.mem_ker] at hf
  rw [hf, map_zero, smul_zero, smul_zero, add_zero]
end HeckeOperators
/-! ### 5. Fourier--Jacobi Expansion Grading by Index $m \ge 0$ -/
section FourierJacobiGrading
/-- Index-$m$ Fourier--Jacobi coefficient expansion $\phi_m(\tau, z) = \sum_{4nm \ge r^2} c(n, r)
q^n \zeta^r$ over a commutative ring $R$. -/
@[ext]
structure JacobiFourierExp (m : ℕ) (R : Type*) [CommRing R] where
  /-- Fourier--Jacobi coefficient $c(n, r)$ at $(n, r) \in \mathbb{N} \times \mathbb{Z}$. -/
  coeff : ℕ → ℤ → R
  /-- Holomorphicity support condition $c(n, r) = 0$ whenever $r^2 > 4 n m$. -/
  support_disc : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → coeff n r = 0
namespace JacobiFourierExp
variable {m m₁ m₂ : ℕ} {R : Type*} [CommRing R]
/-- Additive abelian group structure on `JacobiFourierExp m R`. -/
instance instAddCommGroup : AddCommGroup (JacobiFourierExp m R) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl⟩
  add f g := ⟨fun n r ↦ f.coeff n r + g.coeff n r,
    fun n r h ↦ by rw [f.support_disc n r h, g.support_disc n r h, add_zero]⟩
  neg f := ⟨fun n r ↦ -f.coeff n r, fun n r h ↦ by rw [f.support_disc n r h, neg_zero]⟩
  sub f g := ⟨fun n r ↦ f.coeff n r - g.coeff n r,
    fun n r h ↦ by rw [f.support_disc n r h, g.support_disc n r h, sub_zero]⟩
  nsmul c f := ⟨fun n r ↦ (c : R) * f.coeff n r, fun n r h ↦ by rw [f.support_disc n r h, mul_zero]⟩
  zsmul c f := ⟨fun n r ↦ (c : R) * f.coeff n r, fun n r h ↦ by rw [f.support_disc n r h, mul_zero]⟩
  add_assoc _ _ _ := by ext n r; exact add_assoc _ _ _
  zero_add _ := by ext n r; exact zero_add _
  add_zero _ := by ext n r; exact add_zero _
  neg_add_cancel _ := by ext n r; exact neg_add_cancel _
  add_comm _ _ := by ext n r; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext n r; exact sub_eq_add_neg _ _
  nsmul_zero f := by ext n r; change ((0 : ℕ) : R) * _ = 0; simp
  nsmul_succ c f := by ext n r; change ((c + 1 : ℕ) : R) * _ = (c : R) * _ + _; simp [add_mul]
  zsmul_zero' f := by ext n r; change ((0 : ℤ) : R) * _ = 0; simp
  zsmul_succ' c f := by
    ext n r; change ((Int.ofNat c.succ : ℤ) : R) * _ = ((Int.ofNat c : ℤ) : R) * _ + _
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one, Int.cast_natCast]
    ring
  zsmul_neg' c f := by
    ext n r; change ((Int.negSucc c : ℤ) : R) * _ = -(((Int.ofNat c.succ : ℤ) : R) * _)
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
      Int.cast_natCast]; ring
/-- $R$-module structure on `JacobiFourierExp m R`. -/
instance instModule : Module R (JacobiFourierExp m R) where
  smul c f := ⟨fun n r ↦ c * f.coeff n r, fun n r h ↦ by rw [f.support_disc n r h, mul_zero]⟩
  one_smul _ := by ext n r; exact one_mul _
  mul_smul _ _ _ := by ext n r; exact mul_assoc _ _ _
  smul_zero _ := by ext n r; exact mul_zero _
  smul_add _ _ _ := by ext n r; exact mul_add _ _ _
  add_smul _ _ _ := by ext n r; exact add_mul _ _ _
  zero_smul _ := by ext n r; exact zero_mul _
@[simp] theorem zero_coeff (n : ℕ) (r : ℤ) : (0 : JacobiFourierExp m R).coeff n r = 0 := by rfl
@[simp] theorem add_coeff (f g : JacobiFourierExp m R) (n : ℕ) (r : ℤ) :
    (f + g).coeff n r = f.coeff n r + g.coeff n r := by rfl
@[simp] theorem smul_coeff (c : R) (f : JacobiFourierExp m R) (n : ℕ) (r : ℤ) :
    (c • f).coeff n r = c * f.coeff n r := by rfl
/-- Index-graded multiplication $J_{k_1, m_1} \times J_{k_2, m_2} \to J_{k_1+k_2, m_1+m_2}$. -/
def mul (φ : JacobiFourierExp m₁ R) (ψ : JacobiFourierExp m₂ R) :
    JacobiFourierExp (m₁ + m₂) R where
  coeff n r := ∑ p ∈ Finset.antidiagonal n,
    ∑ r₁ ∈ koecherOffDiagRange p.1 m₁, φ.coeff p.1 r₁ * ψ.coeff p.2 (r - r₁)
  support_disc n r hlt := Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun r₁ hr₁ ↦ by
    rw [Finset.mem_antidiagonal] at hp
    have hr1_le : r₁ ^ 2 ≤ 4 * (p.1 : ℤ) * (m₁ : ℤ) :=
      (mem_koecherOffDiagRange_iff p.1 m₁ r₁).mp hr₁
    have hr2_gt : 4 * (p.2 : ℤ) * (m₂ : ℤ) < (r - r₁) ^ 2 := by
      by_contra hle; push Not at hle
      have hT1 : (⟨(p.1 : ℤ), r₁, (m₁ : ℤ)⟩ : KoecherSym2).IsPosSemidef :=
        (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
          by rw [KoecherSym2.disc_eq]; linarith⟩
      have hT2 : (⟨(p.2 : ℤ), r - r₁, (m₂ : ℤ)⟩ : KoecherSym2).IsPosSemidef :=
        (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
          by rw [KoecherSym2.disc_eq]; linarith⟩
      have hsum := ((KoecherSym2.isPosSemidef_iff _).mp (KoecherSym2.IsPosSemidef.add hT1 hT2)).2.2
      simp only [KoecherSym2.disc_eq, KoecherSym2.add_n, KoecherSym2.add_r,
        KoecherSym2.add_m] at hsum
      have hcast : ((p.1 : ℤ) + (p.2 : ℤ)) = (n : ℤ) := by exact_mod_cast hp
      have hcastm : ((m₁ : ℤ) + (m₂ : ℤ)) = ((m₁ + m₂ : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hcastm, add_sub_cancel] at hsum; linarith
    rw [ψ.support_disc p.2 (r - r₁) hr2_gt, mul_zero]
@[simp] theorem mul_coeff (φ : JacobiFourierExp m₁ R) (ψ : JacobiFourierExp m₂ R)
    (n : ℕ) (r : ℤ) :
    (φ.mul ψ).coeff n r = ∑ p ∈ Finset.antidiagonal n,
      ∑ r₁ ∈ koecherOffDiagRange p.1 m₁, φ.coeff p.1 r₁ * ψ.coeff p.2 (r - r₁) := by rfl
end JacobiFourierExp
/-- Index-$m$ Fourier--Jacobi projection $f \mapsto \phi_m$ on $M_k(\Gamma_2)$. -/
def fourierJacobiProj (k m : ℕ) (R : Type*) [CommRing R] :
    SiegelModularExp k R →ₗ[R] JacobiFourierExp m R where
  toFun f :=
    { coeff := fun n r ↦ f.coeff ⟨(n : ℤ), r, (m : ℤ)⟩
      support_disc := fun n r hlt ↦ f.support_psd _ fun hpsd ↦ by
        have := ((KoecherSym2.isPosSemidef_iff _).mp hpsd).2.2
        rw [KoecherSym2.disc_eq] at this; linarith }
  map_add' _ _ := by ext n r; rfl
  map_smul' _ _ := by ext n r; rfl
variable {k k₁ k₂ : ℕ} {R : Type*} [CommRing R]
@[simp] theorem fourierJacobiProj_coeff (f : SiegelModularExp k R) (m n : ℕ) (r : ℤ) :
    (fourierJacobiProj k m R f).coeff n r = f.coeff ⟨(n : ℤ), r, (m : ℤ)⟩ := by rfl
/-- Index-$0$ Fourier--Jacobi coefficient recovers the Siegel $\Phi$-operator. -/
theorem fourierJacobiProj_zero_eq_phi (f : SiegelModularExp k R) (n : ℕ) :
    (fourierJacobiProj k 0 R f).coeff n 0 = (siegelPhiMap k R f).coeff n ∧
      ∀ r : ℤ, r ≠ 0 → (fourierJacobiProj k 0 R f).coeff n r = 0 := by
  refine ⟨by
    simp only [fourierJacobiProj_coeff, siegelPhiMap_coeff]; congr 1; ext <;> simp,
    fun r hr ↦ (fourierJacobiProj k 0 R f).support_disc n r ?_⟩
  simp only [Nat.cast_zero, mul_zero]; exact sq_pos_of_ne_zero hr
/-- **Fourier--Jacobi Graded Cauchy Product**:
$\phi_m(f \cdot g) = \sum_{m_1 + m_2 = m} \phi_{m_1}(f) \cdot \phi_{m_2}(g)$. -/
theorem fourierJacobiProj_mul (f : SiegelModularExp k₁ R) (g : SiegelModularExp k₂ R)
    (m n : ℕ) (r : ℤ) :
    (fourierJacobiProj (k₁ + k₂) m R (f.mul g)).coeff n r =
      ∑ q ∈ Finset.antidiagonal m,
        ((fourierJacobiProj k₁ q.1 R f).mul (fourierJacobiProj k₂ q.2 R g)).coeff n r := by
  simp only [fourierJacobiProj_coeff, SiegelModularExp.mul_coeff, JacobiFourierExp.mul_coeff]
  let T : KoecherSym2 := ⟨(n : ℤ), r, (m : ℤ)⟩
  change ∑ S ∈ koecherDecompFinset T, f.coeff S * g.coeff (T - S) = _
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun S _ _ ↦ ⟨⟨(S.m.toNat, m - S.m.toNat), (S.n.toNat, n - S.n.toNat)⟩, S.r⟩) ?_ ?_ ?_ ?_
  · intro S hS _
    obtain ⟨hS1, hS2⟩ := (mem_koecherDecompFinset_iff T S).mp hS
    rw [KoecherSym2.isPosSemidef_iff] at hS1 hS2
    have hm1 : 0 ≤ S.m := hS1.2.1; have hm2 : 0 ≤ (m : ℤ) - S.m := hS2.2.1
    have hn1 : 0 ≤ S.n := hS1.1; have hn2 : 0 ≤ (n : ℤ) - S.n := hS2.1
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_koecherOffDiagRange_iff]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hd := hS1.2.2; rw [KoecherSym2.disc_eq] at hd
    rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hm1]; linarith
  · intro S₁ hS₁ _ S₂ hS₂ _ hEq
    obtain ⟨h1, _⟩ := (mem_koecherDecompFinset_iff T S₁).mp hS₁
    obtain ⟨h2, _⟩ := (mem_koecherDecompFinset_iff T S₂).mp hS₂
    rw [KoecherSym2.isPosSemidef_iff] at h1 h2
    have hn : S₁.n.toNat = S₂.n.toNat := congrArg (fun x ↦ x.1.2.1) hEq
    have hm : S₁.m.toNat = S₂.m.toNat := congrArg (fun x ↦ x.1.1.1) hEq
    have hr : S₁.r = S₂.r := congrArg (fun x ↦ x.2) hEq
    have h1n := h1.1; have h1m := h1.2.1; have h2n := h2.1; have h2m := h2.2.1
    ext <;> omega
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_koecherOffDiagRange_iff] at hx
    let S : KoecherSym2 := ⟨(x.1.2.1 : ℤ), x.2, (x.1.1.1 : ℤ)⟩
    have hTS_eq : T - S = ⟨(x.1.2.2 : ℤ), r - x.2, (x.1.1.2 : ℤ)⟩ := by
      ext <;> simp [T, S] <;> omega
    have hTS : (T - S).IsPosSemidef := by
      by_contra hnot
      have hg0 : g.coeff (T - S) = 0 := g.support_psd _ hnot
      rw [hTS_eq] at hg0; exact hne (by simp [hg0])
    have hSpsd : S.IsPosSemidef :=
      (KoecherSym2.isPosSemidef_iff _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _,
        by rw [KoecherSym2.disc_eq]; simp only [S]; linarith [hx.2]⟩
    refine ⟨S, (mem_koecherDecompFinset_iff T S).mpr ⟨hSpsd, hTS⟩, by
      simpa only [S, hTS_eq] using hne, ?_⟩
    refine Sigma.ext (Sigma.ext
      (Prod.ext (Int.toNat_natCast _) (by dsimp only [S]; rw [Int.toNat_natCast]; omega))
      (heq_of_eq (Prod.ext (Int.toNat_natCast _)
        (by dsimp only [S]; rw [Int.toNat_natCast]; omega)))) (heq_of_eq rfl)
  · intro S hS _
    obtain ⟨hS1, hS2⟩ := (mem_koecherDecompFinset_iff T S).mp hS
    rw [KoecherSym2.isPosSemidef_iff] at hS1 hS2
    simp only [T, KoecherSym2.sub_n, KoecherSym2.sub_m] at hS2
    have hSn : (S.n.toNat : ℤ) = S.n := Int.toNat_of_nonneg hS1.1
    have hSm : (S.m.toNat : ℤ) = S.m := Int.toNat_of_nonneg hS1.2.1
    have hTSn : ((n - S.n.toNat : ℕ) : ℤ) = (n : ℤ) - S.n := by have := hS1.1; have := hS2.1; omega
    have hTSm : ((m - S.m.toNat : ℕ) : ℤ) = (m : ℤ) - S.m := by
      have := hS1.2.1; have := hS2.2.1; omega
    have hS_eq : (⟨(S.n.toNat : ℤ), S.r, (S.m.toNat : ℤ)⟩ : KoecherSym2) = S := by
      ext <;> simp [hSn, hSm]
    have hTS_eq : (⟨((n - S.n.toNat : ℕ) : ℤ), r - S.r, ((m - S.m.toNat : ℕ) : ℤ)⟩ : KoecherSym2) =
        T - S := by ext <;> simp [T, hTSn, hTSm]
    simp only [hS_eq, hTS_eq]
/-- Jacobi parity $c_m(n, -r) = (-1)^k c_m(n, r)$ from weight-$k$ unimodular reflection. -/
theorem fourierJacobiProj_parity (f : SiegelModularExp k R) (m n : ℕ) (r : ℤ) :
    (fourierJacobiProj k m R f).coeff n (-r) =
      (-1 : R) ^ k * (fourierJacobiProj k m R f).coeff n r := by
  have h := f.coeff_flipOffDiag ⟨(n : ℤ), r, (m : ℤ)⟩
  have hEq : (⟨(n : ℤ), r, (m : ℤ)⟩ : KoecherSym2).flipOffDiag = ⟨(n : ℤ), -r, (m : ℤ)⟩ := by
    ext <;> simp
  rwa [hEq] at h
/-- Elliptic translation invariance $c_m(n + s r + s^2 m, r + 2 s m) = c_m(n, r)$ for all
$s \in \mathbb{Z}$. -/
theorem fourierJacobiProj_elliptic_shift (f : SiegelModularExp k R) (m n : ℕ) (r s : ℤ)
    (hnn : 0 ≤ (n : ℤ) + s * r + s ^ 2 * (m : ℤ)) :
    (fourierJacobiProj k m R f).coeff ((n : ℤ) + s * r + s ^ 2 * (m : ℤ)).toNat
        (r + 2 * s * (m : ℤ)) =
      (fourierJacobiProj k m R f).coeff n r := by
  simp only [fourierJacobiProj_coeff, Int.toNat_of_nonneg hnn]
  exact f.coeff_lowerShear s ⟨(n : ℤ), r, (m : ℤ)⟩
/-- Cuspidality forces every Fourier--Jacobi piece $\phi_m$ to vanish on the discriminant-$0$
boundary $4 n m = r^2$. -/
theorem fourierJacobiProj_cuspidal_vanish_disc_zero {f : SiegelModularExp k R}
    (hf : f.IsCuspidal) (m n : ℕ) (r : ℤ) (hdisc : 4 * (n : ℤ) * (m : ℤ) = r ^ 2) :
    (fourierJacobiProj k m R f).coeff n r = 0 :=
  hf ⟨(n : ℤ), r, (m : ℤ)⟩ fun hpd ↦ by
    have := ((KoecherSym2.isPosDef_iff _).mp hpd).2
    rw [KoecherSym2.disc_eq] at this; linarith
/-- Injectivity of the complete Fourier--Jacobi expansion $f \mapsto (\phi_m(f))_{m \ge 0}$. -/
theorem fourierJacobiProj_injective {f g : SiegelModularExp k R}
    (h : ∀ m : ℕ, fourierJacobiProj k m R f = fourierJacobiProj k m R g) : f = g := by
  ext T
  by_cases hpsd : T.IsPosSemidef
  · have hpsd' := (KoecherSym2.isPosSemidef_iff T).mp hpsd
    have hEq : (⟨(T.n.toNat : ℤ), T.r, (T.m.toNat : ℤ)⟩ : KoecherSym2) = T :=
      KoecherSym2.ext (Int.toNat_of_nonneg hpsd'.1) rfl (Int.toNat_of_nonneg hpsd'.2.1)
    have hcoeff := congrArg (fun φ ↦ φ.coeff T.n.toNat T.r) (h T.m.toNat)
    simpa only [fourierJacobiProj_coeff, hEq] using hcoeff
  · rw [f.support_psd T hpsd, g.support_psd T hpsd]
end FourierJacobiGrading
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
