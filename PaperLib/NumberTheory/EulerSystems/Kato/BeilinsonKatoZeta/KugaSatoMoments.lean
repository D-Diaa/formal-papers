/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.SyntomicLogDifferential
public import PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology.LeraySymmetricPower
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.AugmentationControl
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.BirchModularSymbol
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.ColemanPerrinRiou
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.HeckeEulerPoly
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.KolyvaginDerivative
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.LambdaInvertedPid
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.RohrlichCyclotomic
public import PaperLib.NumberTheory.Iwasawa.ModularIwasawaSelmer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Kuga–Sato Symmetric-Power Projector, Soulé Critical Moments, and Neat Level Descent

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), formalizes the Scholl
projector $\varepsilon_{k-2}$, Weil/Poincaré duality on $\mathrm{Sym}^{k-2}(R^2)$, Kato's critical
moment / Soulé-twist projections ($1 \le j \le k - 1$), and neat auxiliary level descent for all
$N \ge 1$ (Deligne 1971; Soulé 1979; Scholl 1990 §1; Kato 2004 §§6, 8.4–8.12, 11.1–11.3). Mirrors
`KugaSatoMoments.tex` (`\label{sec:bkz-ksm-main}`).
-/
public noncomputable section
open Complex CongruenceSubgroup HeckeRing.GL2 Ideal IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum Matrix Matrix.GeneralLinearGroup ModularForm MvPolynomial
open NumberField Submodule TauCeti ValuativeRel
open PaperLib.NumberTheory.Iwasawa
open NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector NumberTheory.SiegelLogResidue
open NumberTheory.SiegelLogDifferential NumberTheory.SyntomicLogKernel
open NumberTheory.SyntomicModularDifferential
open scoped BigOperators Matrix MatrixGroups ModularForm NumberField Topology ZMod
open scoped NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector
namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KugaSatoMoments
open ModularTowerPushforward SchollMotiveCohomology ShimuraPeriods
private theorem nat_cast_mul_rat_inv {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : 0 < n) : (n : R) * algebraMap ℚ R ((n : ℚ)⁻¹) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    map_one]
/-! ### Section 1: Kuga–Sato Symmetry Group $\Gamma_r$ and Scholl Projector $\varepsilon_r$ -/
section SchollSymmetryAndProjector
/-- Kuga–Sato finite symmetry group $\Gamma_r = (\mu_2 \times \mu_2)^r \rtimes S_r$. -/
@[ext] structure KugaSatoSymmetryGroup (r : ℕ) where
  /-- Fiberwise $(\mu_2 \times \mu_2)$ signs across the $r$ elliptic fibers. -/
  signs : Fin r → ℤˣ × ℤˣ
  /-- Coordinate permutation in $S_r = \mathrm{Perm}(\mathrm{Fin}\, r)$. -/
  perm : Equiv.Perm (Fin r)
/-- Equivalence `KugaSatoSymmetryGroup r ≃ (Fin r → ℤˣ × ℤˣ) × Equiv.Perm (Fin r)`. -/
@[expose] def kugaSymEquiv (r : ℕ) :
    KugaSatoSymmetryGroup r ≃ (Fin r → ℤˣ × ℤˣ) × Equiv.Perm (Fin r) :=
  ⟨fun g ↦ (g.signs, g.perm), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
instance instDecidableEqKugaSatoSymmetryGroup (r : ℕ) : DecidableEq (KugaSatoSymmetryGroup r) :=
  Equiv.decidableEq (kugaSymEquiv r)
instance instFintypeKugaSatoSymmetryGroup (r : ℕ) : Fintype (KugaSatoSymmetryGroup r) :=
  Fintype.ofEquiv _ (kugaSymEquiv r).symm
instance instGroupKugaSatoSymmetryGroup (r : ℕ) : Group (KugaSatoSymmetryGroup r) where
  one := ⟨fun _ ↦ (1, 1), 1⟩
  mul g h := ⟨fun i ↦ ((g.signs i).1 * (h.signs (g.perm.symm i)).1,
    (g.signs i).2 * (h.signs (g.perm.symm i)).2), g.perm * h.perm⟩
  inv g := ⟨fun i ↦ ((g.signs (g.perm i)).1⁻¹, (g.signs (g.perm i)).2⁻¹), g.perm⁻¹⟩
  mul_assoc _ _ _ :=
    KugaSatoSymmetryGroup.ext (funext fun _ ↦ Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
      (mul_assoc _ _ _)
  one_mul _ :=
    KugaSatoSymmetryGroup.ext (funext fun _ ↦ Prod.ext (one_mul _) (one_mul _)) (one_mul _)
  mul_one _ :=
    KugaSatoSymmetryGroup.ext (funext fun _ ↦ Prod.ext (mul_one _) (mul_one _)) (mul_one _)
  inv_mul_cancel _ :=
    KugaSatoSymmetryGroup.ext (funext fun _ ↦ Prod.ext (inv_mul_cancel _) (inv_mul_cancel _))
      (inv_mul_cancel _)
/-- Permutation projection of `1 : KugaSatoSymmetryGroup r`. -/
@[simp] theorem KugaSatoSymmetryGroup.one_perm (r : ℕ) :
    (1 : KugaSatoSymmetryGroup r).perm = 1 := rfl
/-- Permutation projection of `g * h` in `KugaSatoSymmetryGroup r`. -/
@[simp] theorem KugaSatoSymmetryGroup.mul_perm {r : ℕ} (g h : KugaSatoSymmetryGroup r) :
    (g * h).perm = g.perm * h.perm := rfl
/-- Exact order $|\Gamma_r| = 4^r r!$ of `KugaSatoSymmetryGroup r`. -/
theorem card_kugaSatoSymmetryGroup (r : ℕ) :
    Fintype.card (KugaSatoSymmetryGroup r) = 4 ^ r * r.factorial := by
  rw [Fintype.card_congr (kugaSymEquiv r), Fintype.card_prod, Fintype.card_pi,
    Fintype.card_perm, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_units_int, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
/-- Quotient homomorphism $\Gamma_r \to \mathrm{SchollKugaGroup}\, r\, 1$. -/
@[expose] def toSchollKugaGroup1 (r : ℕ) : KugaSatoSymmetryGroup r →* SchollKugaGroup r 1 where
  toFun g := ⟨fun i ↦ ⟨0, (g.signs i).1⟩, g.perm⟩; map_one' := rfl
  map_mul' _ _ := SchollKugaGroup.ext (funext fun _ ↦
    FiberInversionGroup.ext (Subsingleton.elim _ _) rfl) rfl
/-- Permutation component of `toSchollKugaGroup1 r g`. -/
@[simp] theorem toSchollKugaGroup1_perm {r : ℕ} (g : KugaSatoSymmetryGroup r) :
    (toSchollKugaGroup1 r g).perm = g.perm := rfl
/-- Scholl's alternating character $\chi_{\mathrm{Scholl}} : \Gamma_r \to \{\pm 1\}$. -/
@[expose] def schollSignChar (r : ℕ) : KugaSatoSymmetryGroup r →* ℤˣ :=
  (schollCharacter r 1).comp (toSchollKugaGroup1 r)
/-- Permutation-only sign character on $\Gamma_r$ omitting fiberwise $[-1]_E$ signs. -/
@[expose] def permOnlySymChar (r : ℕ) : KugaSatoSymmetryGroup r →* ℤˣ where
  toFun g := Equiv.Perm.sign g.perm; map_one' := map_one _
  map_mul' g h := map_mul Equiv.Perm.sign g.perm h.perm
/-- Canonical unit representing $|\Gamma_r| = 4^r r!$ in any $\mathbb{Q}$-algebra $R$. -/
@[expose] def kugaSymCardUnit (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] : Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 ((4 ^ r * r.factorial : ℕ) : ℚ)
    (Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos (by norm_num) r) (Nat.factorial_pos r)).ne'))
/-- Canonical unit representing $|\mathrm{SchollKugaGroup}\, r\, 1| = 2^r r!$ in $R$. -/
@[expose] def schollOneCardUnit (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] : Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 ((2 ^ r * r.factorial : ℕ) : ℚ)
    (Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos (by norm_num) r) (Nat.factorial_pos r)).ne'))
/-- Coercion value of `kugaSymCardUnit r R`. -/
@[simp] theorem kugaSymCardUnit_val (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    (kugaSymCardUnit r R : R) = ((4 ^ r * r.factorial : ℕ) : R) := map_natCast (algebraMap ℚ R) _
/-- Coercion value of `schollOneCardUnit r R`. -/
@[simp] theorem schollOneCardUnit_val (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    (schollOneCardUnit r R : R) = ((2 ^ r * r.factorial : ℕ) : R) := map_natCast (algebraMap ℚ R) _
section ProjectorOps
variable (r : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [DistribMulAction (KugaSatoSymmetryGroup r) M] [SMulCommClass (KugaSatoSymmetryGroup r) R M]
/-- Unnormalized Scholl trace $\Sigma_r = \sum_{g \in \Gamma_r} \chi(g)^{-1} g$. -/
@[expose] def kugaSchollTraceOp : M →ₗ[R] M :=
  ∑ g : KugaSatoSymmetryGroup r, ((((intUnitCharToRing R (schollSignChar r) g)⁻¹ : Rˣ) : R) •
    ({ toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_comm g } : M →ₗ[R] M))
/-- Averaged Scholl projector $\varepsilon_r = u^{-1} \Sigma_r$ for any unit $u \in R^\times$. -/
@[expose] def kugaSchollUnitProjector (u : Rˣ) : M →ₗ[R] M :=
  charProjector (KugaSatoSymmetryGroup r) M u (intUnitCharToRing R (schollSignChar r))
/-- Canonical averaged Scholl projector $\varepsilon_r$ over any $\mathbb{Q}$-algebra $R$. -/
@[expose] def kugaSchollProjector [Algebra ℚ R] : M →ₗ[R] M :=
  kugaSchollUnitProjector r R M (kugaSymCardUnit r R)
/-- Factorization `kugaSchollUnitProjector r R M u = (u⁻¹ : R) • kugaSchollTraceOp r R M`. -/
theorem kugaSchollUnitProjector_eq_smul_traceOp (u : Rˣ) :
    kugaSchollUnitProjector r R M u = ((u⁻¹ : Rˣ) : R) • kugaSchollTraceOp r R M := by
  ext v; rw [kugaSchollUnitProjector, charProjector_apply, LinearMap.smul_apply,
    kugaSchollTraceOp, LinearMap.sum_apply]; rfl
/-- Unnormalized trace square law $\Sigma_r \circ \Sigma_r = |\Gamma_r| \cdot \Sigma_r$. -/
theorem kugaSchollTraceOp_comp_self [Algebra ℚ R] :
    kugaSchollTraceOp r R M ∘ₗ kugaSchollTraceOp r R M =
      ((4 ^ r * r.factorial : ℕ) : R) • kugaSchollTraceOp r R M := by
  let u := kugaSymCardUnit r R
  have hidem : kugaSchollUnitProjector r R M u ∘ₗ kugaSchollUnitProjector r R M u =
      kugaSchollUnitProjector r R M u :=
    charProjector_comp_self _ M u (by rw [card_kugaSatoSymmetryGroup, kugaSymCardUnit_val]) _
  rw [kugaSchollUnitProjector_eq_smul_traceOp] at hidem
  have hsc := congrArg (((u : R) * (u : R)) • ·) hidem
  rwa [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, smul_smul, smul_smul,
    show (u : R) * (u : R) * ((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) = 1 from by
      calc _ = ((u : R) * ((u⁻¹ : Rˣ) : R)) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
        _ = 1 := by rw [u.mul_inv, one_mul],
    one_smul, mul_assoc, u.mul_inv, mul_one, kugaSymCardUnit_val] at hsc
/-- **Scholl Projector Idempotency & Equivariant Commutation**. -/
theorem kugaSchollProjector_idempotent_and_commute [Algebra ℚ R] :
    kugaSchollProjector r R M ∘ₗ kugaSchollProjector r R M = kugaSchollProjector r R M ∧
      ∀ (T : M →ₗ[R] M), IsGroupEquivariant (KugaSatoSymmetryGroup r) T →
        T ∘ₗ kugaSchollProjector r R M = kugaSchollProjector r R M ∘ₗ T :=
  ⟨charProjector_comp_self _ M _ (by rw [card_kugaSatoSymmetryGroup, kugaSymCardUnit_val]) _,
   fun T hT ↦ commute_charProjector_of_equivariant _ M _ _ hT⟩
end ProjectorOps
/-- Graded $\Gamma_r$-action on `KugaCohomologySpace r R` via `toSchollKugaGroup1`. -/
instance instDistribMulActionKugaSym (r : ℕ) (R : Type*) [CommRing R] :
    DistribMulAction (KugaSatoSymmetryGroup r) (KugaCohomologySpace r R) :=
  DistribMulAction.compHom (KugaCohomologySpace r R) (toSchollKugaGroup1 r)
instance instSMulCommClassKugaSym (r : ℕ) (R : Type*) [CommRing R] :
    SMulCommClass (KugaSatoSymmetryGroup r) R (KugaCohomologySpace r R) where
  smul_comm g c v := smul_comm (toSchollKugaGroup1 r g) c v
/-- **Alignment with `SchollKugaProjector.schollProjector` at Level $1$**. -/
theorem kugaSchollProjector_eq_schollProjector_one (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    kugaSchollProjector r R (KugaCohomologySpace r R) =
      schollProjector r 1 (KugaCohomologySpace r R) (schollOneCardUnit r R) := by
  let eProd : KugaSatoSymmetryGroup r ≃ SchollKugaGroup r 1 × (Fin r → ℤˣ) :=
    ⟨fun g ↦ (toSchollKugaGroup1 r g, fun i ↦ (g.signs i).2),
     fun p ↦ ⟨fun i ↦ ((p.1.fibers i).inversion, p.2 i), p.1.perm⟩, fun _ ↦ rfl, fun _ ↦ Prod.ext
      (SchollKugaGroup.ext (funext fun _ ↦ FiberInversionGroup.ext (Subsingleton.elim _ _) rfl) rfl)
      rfl⟩
  let χK := intUnitCharToRing R (schollSignChar r)
  let χS := intUnitCharToRing R (schollCharacter r 1)
  ext v; refine KugaCohomologySpace.ext fun idx ↦ ?_
  change (charProjector _ _ (kugaSymCardUnit r R) χK v).coeff idx =
    (charProjector _ _ (schollOneCardUnit r R) χS v).coeff idx
  rw [charProjector_apply, charProjector_apply, KugaCohomologySpace.smul_coeff,
    KugaCohomologySpace.smul_coeff, KugaCohomologySpace.sum_coeff, KugaCohomologySpace.sum_coeff,
    ← Equiv.sum_comp eProd.symm, Fintype.sum_prod_type]
  have hsum : (∑ h : SchollKugaGroup r 1, ∑ t : Fin r → ℤˣ,
      ((((χK (eProd.symm (h, t)))⁻¹ : Rˣ) : R) • ((eProd.symm (h, t)) • v)).coeff idx) =
      ((2 ^ r : ℕ) : R) * ∑ h : SchollKugaGroup r 1,
        ((((χS h)⁻¹ : Rˣ) : R) • (h • v)).coeff idx := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hterm : ∀ t : Fin r → ℤˣ, ((((χK (eProd.symm (h, t)))⁻¹ : Rˣ) : R) •
        ((eProd.symm (h, t)) • v)).coeff idx = ((((χS h)⁻¹ : Rˣ) : R) • (h • v)).coeff idx := by
      intro t; have hto : toSchollKugaGroup1 r (eProd.symm (h, t)) = h :=
        congrArg Prod.fst (eProd.apply_symm_apply (h, t))
      have hsm : (eProd.symm (h, t)) • v = h • v := by
        change toSchollKugaGroup1 r _ • v = _; rw [hto]
      have hch : χK (eProd.symm (h, t)) = χS h :=
        congrArg (Units.map (Int.castRingHom R).toMonoidHom)
          (by rw [schollSignChar, MonoidHom.comp_apply, hto])
      rw [hch, hsm]
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_units_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc,
    show (((kugaSymCardUnit r R)⁻¹ : Rˣ) : R) = algebraMap ℚ R (((4 ^ r * r.factorial : ℕ) : ℚ)⁻¹)
      from rfl,
    show (((schollOneCardUnit r R)⁻¹ : Rˣ) : R) = algebraMap ℚ R (((2 ^ r * r.factorial : ℕ) : ℚ)⁻¹)
      from rfl, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1; rw [Nat.cast_mul, show ((4 ^ r : ℕ) : ℚ) = ((2 ^ r : ℕ) : ℚ) * ((2 ^ r : ℕ) : ℚ) by
      norm_cast; rw [← mul_pow]; norm_num,
    mul_assoc, mul_inv, mul_inv, mul_comm ((2 ^ r : ℕ) : ℚ)⁻¹, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero r (by norm_num))), mul_one, ← mul_inv,
    Nat.cast_mul]
/-- **Scholl Isotypic Image**: `range (kugaSchollProjector r R ...) = symmH1Submodule r R`. -/
theorem range_kugaSchollProjector_eq_symmH1Submodule (r : ℕ) (R : Type*)
    [CommRing R] [Algebra ℚ R] :
    LinearMap.range (kugaSchollProjector r R (KugaCohomologySpace r R)) = symmH1Submodule r R := by
  rw [kugaSchollProjector_eq_schollProjector_one,
    range_schollProjector_eq_symmH1Submodule r 1 (schollOneCardUnit r R)
      (by rw [card_schollKugaGroup, schollOneCardUnit_val]; norm_num)]
/-- **Exact Action of $\varepsilon_r$ on Künneth Monomials**: kills non-pure-$H^1$ tensors and
sends pure-$H^1$ monomials with `s = rightDeg1Count idx` to $\binom{r}{s}^{-1} b_s$. -/
theorem kugaSchollProjector_kugaBasisVector (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (idx : Fin r → FiberCohomologyBasis) :
    (¬ IsPureH1Index idx →
      kugaSchollProjector r R (KugaCohomologySpace r R) (kugaBasisVector r R idx) = 0) ∧
    (∀ _ : IsPureH1Index idx,
      let s : Fin (r + 1) := ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩
      kugaSchollProjector r R (KugaCohomologySpace r R) (kugaBasisVector r R idx) =
        algebraMap ℚ R (((r.choose s.1 : ℕ) : ℚ)⁻¹) • (symmH1Basis r R s).1) := by
  refine ⟨fun hnot ↦ ?_, fun hidx ↦ ?_⟩
  · rw [kugaSchollProjector_eq_schollProjector_one]
    exact schollProjector_eq_zero_of_mem_boundary r 1 (schollOneCardUnit r R)
      (fun out hout ↦ ite_eq_right (fun heq : out = idx ↦ hnot (heq ▸ hout)))
  · dsimp only; let s : Fin (r + 1) := ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩
    let v := kugaSchollProjector r R (KugaCohomologySpace r R) (kugaBasisVector r R idx)
    have hv_mem : v ∈ symmH1Submodule r R := by
      rw [← range_kugaSchollProjector_eq_symmH1Submodule r R]; exact ⟨_, rfl⟩
    let c : R := v.coeff (canonicalH1Index r s)
    have hbe : ∀ t : Fin (r + 1), (symmH1Basis r R s).1.coeff (canonicalH1Index r t) =
        if s = t then 1 else 0 := fun t ↦ by
      have h2 := congrArg (fun f : Fin (r + 1) →₀ R ↦ f t)
        (Module.Basis.repr_self (symmH1Basis r R) s)
      rw [Finsupp.single_apply] at h2; exact h2
    have hv_eq : v = c • (symmH1Basis r R s).1 :=
      congrArg Subtype.val <| (symmH1EquivFin r R).injective (a₁ := ⟨v, hv_mem⟩)
        (a₂ := c • symmH1Basis r R s) <| funext fun t ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change v.coeff _ = c * (symmH1Basis r R s).1.coeff (canonicalH1Index r t)
          rw [hbe]; by_cases hts : s = t
          · subst hts; rw [ite_eq_left rfl, mul_one]
          · rw [ite_eq_right hts, mul_zero]
            change (kugaSchollProjector r R (KugaCohomologySpace r R) _).coeff _ = 0
            rw [kugaSchollProjector_eq_schollProjector_one,
              schollProjector_coeff_of_pureH1 r 1 _ _ (isPureH1Index_canonicalH1Index r t),
              Finset.sum_eq_zero fun g _ ↦ ite_eq_right
                fun heq : (fun i ↦ canonicalH1Index r t (g.perm i)) = idx ↦ hts <| Fin.ext <| by
                  have hc := (rightDeg1Count_comp_perm (canonicalH1Index r t) g.perm).symm.trans
                    (congrArg rightDeg1Count heq)
                  rw [rightDeg1Count_canonicalH1Index] at hc; exact hc.symm, mul_zero]
    have hbc : ∀ out, (symmH1Basis r R s).1.coeff out =
        if IsPureH1Index out ∧ rightDeg1Count out = s.1 then (1 : R) else 0 := fun out ↦ by
      by_cases hout : IsPureH1Index out
      · let t : Fin (r + 1) := ⟨rightDeg1Count out, rightDeg1Count_lt_succ out⟩
        obtain ⟨σ, hσ⟩ := exists_perm_of_rightDeg1Count_eq hout (isPureH1Index_canonicalH1Index r t)
          (rightDeg1Count_canonicalH1Index r t).symm
        rw [show (symmH1Basis r R s).1.coeff out =
            (symmH1Basis r R s).1.coeff (canonicalH1Index r t) from
            hσ ▸ (symmH1Basis r R s).2.2 _ σ (isPureH1Index_canonicalH1Index r t), hbe]
        by_cases hst : s = t
        · rw [ite_eq_left hst, ite_eq_left ⟨hout, (congrArg Fin.val hst).symm⟩]
        · rw [ite_eq_right hst, ite_eq_right fun h ↦ hst (Fin.ext h.2.symm)]
      · rw [(symmH1Basis r R s).2.1 out hout, ite_eq_right fun h ↦ hout h.1]
    have hcard : (Finset.univ.filter fun out : Fin r → FiberCohomologyBasis ↦
        IsPureH1Index out ∧ rightDeg1Count out = s.1).card = r.choose s.1 := by
      rw [show r.choose s.1 = ((Finset.univ : Finset (Fin r)).powersetCard s.1).card by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
      have h1d : ∀ b : FiberCohomologyBasis, cohomDegree b = 1 → b ≠ .deg1Right → b = .deg1Left :=
        fun b hb hne ↦ by cases b <;> first | rfl | exact absurd rfl hne | cases hb
      refine Finset.card_bij (fun out _ ↦ Finset.univ.filter fun i : Fin r ↦ out i = .deg1Right)
        (fun _ ho ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp ho).2.2⟩)
        (fun o₁ h₁ o₂ h₂ heq ↦ funext fun i ↦ by
          have hi : o₁ i = .deg1Right ↔ o₂ i = .deg1Right := by simpa using Finset.ext_iff.mp heq i
          by_cases h : o₁ i = .deg1Right
          · rw [h, hi.mp h]
          · rw [h1d _ ((Finset.mem_filter.mp h₁).2.1 i) h,
                h1d _ ((Finset.mem_filter.mp h₂).2.1 i) (mt hi.mpr h)])
        (fun A hA ↦ by
          have hf : (Finset.univ.filter fun i : Fin r ↦
              (if i ∈ A then FiberCohomologyBasis.deg1Right else .deg1Left) = .deg1Right) = A :=
            Finset.ext fun i ↦ by by_cases hi : i ∈ A <;> simp [hi]
          exact ⟨fun i ↦ if i ∈ A then .deg1Right else .deg1Left, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i ↦ by dsimp only; split_ifs <;> rfl,
              by change (Finset.univ.filter _).card = _
                 rw [hf, (Finset.mem_powersetCard.mp hA).2]⟩, hf⟩)
    have hsum_rhs : (∑ out, v.coeff out) = c * ((r.choose s.1 : ℕ) : R) := by
      simp_rw [hv_eq, KugaCohomologySpace.smul_coeff, hbc, ← Finset.mul_sum, Finset.sum_boole,
        hcard]
    have hsum_lhs : (∑ out, v.coeff out) = 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsPureH1Index (fun out ↦ v.coeff out),
        Finset.sum_eq_zero (fun out ho ↦ hv_mem.1 out (Finset.mem_filter.mp ho).2), add_zero,
        Finset.sum_congr rfl fun out ho ↦ by
          change (kugaSchollProjector r R (KugaCohomologySpace r R) _).coeff out =
            (((schollOneCardUnit r R)⁻¹ : Rˣ) : R) * ∑ g : SchollKugaGroup r 1,
              (kugaBasisVector r R idx).coeff (fun i ↦ out (g.perm i))
          rw [kugaSchollProjector_eq_schollProjector_one,
            schollProjector_coeff_of_pureH1 r 1 _ _ (Finset.mem_filter.mp ho).2],
        ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ g : SchollKugaGroup r 1, (∑ out ∈ Finset.univ.filter IsPureH1Index,
          (kugaBasisVector r R idx).coeff (fun i ↦ out (g.perm i))) = (1 : R) := fun g ↦ by
        rw [Finset.sum_eq_single (fun i ↦ idx (g.perm.symm i))]
        · exact ite_eq_left (funext fun i ↦ congrArg idx (g.perm.symm_apply_apply i))
        · intro out _ hne
          exact ite_eq_right fun heq : (fun i ↦ out (g.perm i)) = idx ↦ hne <| funext fun i ↦ by
            have hcf := congrFun heq (g.perm.symm i)
            change out (g.perm (g.perm.symm i)) = _ at hcf; rwa [g.perm.apply_symm_apply] at hcf
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hidx _⟩) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [show (Fintype.card (SchollKugaGroup r 1) : R) = (schollOneCardUnit r R : R) by
        rw [card_schollKugaGroup, schollOneCardUnit_val]; norm_num, (schollOneCardUnit r R).inv_mul]
    have hinv := nat_cast_mul_rat_inv (R := R) (Nat.choose_pos (Nat.le_of_lt_succ s.2))
    exact hv_eq.trans <| by
      rw [show c = algebraMap ℚ R (((r.choose s.1 : ℕ) : ℚ)⁻¹) by
        simpa only [mul_assoc, hinv, mul_one, one_mul] using
          congrArg (· * algebraMap ℚ R (((r.choose s.1 : ℕ) : ℚ)⁻¹)) (hsum_rhs.symm.trans hsum_lhs)]
/-- **Exact Symmetric-Power Rank**: $\dim_E \mathrm{range}(\varepsilon_{k - 2}) = \dim_E
\mathrm{Sym}^{k - 2}(E^2) = k - 1$ for all $k \ge 2$. -/
theorem finrank_range_kugaSchollProjector_eq (E : Type*) [Field E] [CharZero E]
    {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank E (LinearMap.range (kugaSchollProjector (k - 2) E
        (KugaCohomologySpace (k - 2) E))) = k - 1 ∧
      Module.finrank E (SymPowTwo E (k - 2)) = k - 1 :=
  by rw [range_kugaSchollProjector_eq_symmH1Submodule, (symmH1EquivFin (k - 2) E).finrank_eq,
       Module.finrank_fin_fun, finrank_symPowTwo]; exact ⟨by omega, by omega⟩
/-- **Weight-$2$ Collapse** ($\mathrm{Sym}^0(E^2) \simeq E$, $\varepsilon_0 = \mathrm{id}$). -/
theorem weightTwo_scholl_collapse (E : Type*) [Field E] [CharZero E] :
    kugaSchollProjector 0 E (KugaCohomologySpace 0 E) = LinearMap.id ∧
      Nonempty (SymPowTwo E 0 ≃ₗ[E] E) ∧ Module.finrank E (SymPowTwo E 0) = 1 := by
  refine ⟨?_, ⟨(symPowTwoEquivFun E 0).trans (LinearEquiv.funUnique (Fin 1) E E)⟩,
    finrank_symPowTwo 0⟩
  ext v; refine KugaCohomologySpace.ext fun _ ↦ ?_
  rw [kugaSchollProjector_eq_schollProjector_one,
    schollProjector_coeff_of_pureH1 0 1 _ _ (fun i ↦ Fin.elim0 i),
    Finset.sum_eq_single (1 : SchollKugaGroup 0 1)
      (fun _ _ hg ↦ absurd (SchollKugaGroup.ext (funext fun i ↦ Fin.elim0 i)
        (Equiv.ext fun i ↦ Fin.elim0 i)) hg) (fun h ↦ absurd (Finset.mem_univ _) h),
    show (((schollOneCardUnit 0 E)⁻¹ : Eˣ) : E) = 1 by simp [schollOneCardUnit], one_mul]; rfl
end SchollSymmetryAndProjector
/-! ### Section 1B: Weil / Poincaré Twisted Duality on $\mathrm{Sym}^{k-2}$ & Hecke Descent -/
section WeilDualityAndHeckeDescent
/-- **Canonical Weil / Poincaré Twisted Duality Pairing on $\mathrm{Sym}^r(R^2)$**. -/
@[expose] def symPowTwoWeilPairing (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    SymPowTwo R r →ₗ[R] SymPowTwo R r →ₗ[R] R where
  toFun P :=
    { toFun := fun Q ↦ ∑ a : Fin (r + 1), (-1 : R) ^ a.1 *
        algebraMap ℚ R (((r.choose a.1 : ℕ) : ℚ)⁻¹) *
        (symPowTwoEquivFun R r P a * symPowTwoEquivFun R r Q ⟨r - a.1, by omega⟩)
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply,
      add_mul, mul_add, ← Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem symPowTwoEquivFun_monomial {R : Type*} [CommRing R] (r : ℕ) (x y : Fin (r + 1)) :
    symPowTwoEquivFun R r (symPowTwoMonomial R r x) y = if y = x then 1 else 0 := by
  let f : Fin (r + 1) → R := Pi.single x (1 : R)
  have h2 : (symPowTwoEquivFun R r).symm f = symPowTwoMonomial R r x := by
    change (∑ j, f j • symPowTwoMonomial R r j) = _
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp only [f, Pi.single_eq_of_ne h, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ x) h)]; simp only [f, Pi.single_eq_same, one_smul]
  rw [← h2, (symPowTwoEquivFun R r).apply_symm_apply f]; exact Pi.single_apply x (1 : R) y
/-- Exact monomial evaluation of `symPowTwoWeilPairing`. -/
theorem symPowTwoWeilPairing_monomial (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : Fin (r + 1)) :
    symPowTwoWeilPairing r R (symPowTwoMonomial R r a) (symPowTwoMonomial R r b) =
      if a.1 + b.1 = r then (-1 : R) ^ a.1 * algebraMap ℚ R (((r.choose a.1 : ℕ) : ℚ)⁻¹)
      else 0 := by
  change (∑ t, _ * (symPowTwoEquivFun R r _ t * symPowTwoEquivFun R r _ _)) = _
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by rw [symPowTwoEquivFun_monomial, ite_eq_right h,
      zero_mul, mul_zero]) (fun h ↦ absurd (Finset.mem_univ a) h),
    symPowTwoEquivFun_monomial, ite_eq_left rfl, one_mul, symPowTwoEquivFun_monomial]
  by_cases hab : a.1 + b.1 = r
  · rw [ite_eq_left (Fin.ext (by dsimp; omega)), mul_one, ite_eq_left hab]
  · rw [ite_eq_right (fun h ↦ hab (by have hv := congrArg Fin.val h; dsimp at hv; omega)),
      mul_zero, ite_eq_right hab]
/-- **Symmetry / Skew-Symmetry**: $\langle Q, P \rangle = (-1)^r \langle P, Q \rangle$. -/
theorem symPowTwoWeilPairing_symm (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (P Q : SymPowTwo R r) :
    symPowTwoWeilPairing r R Q P = (-1 : R) ^ r * symPowTwoWeilPairing r R P Q := by
  change (∑ a : Fin (r + 1), _) = (-1 : R) ^ r * ∑ b : Fin (r + 1), _
  let rev : Fin (r + 1) ≃ Fin (r + 1) := ⟨fun b ↦ ⟨r - b.1, by omega⟩, fun a ↦ ⟨r - a.1, by omega⟩,
    fun _ ↦ Fin.ext (by dsimp; omega), fun _ ↦ Fin.ext (by dsimp; omega)⟩
  rw [Finset.mul_sum, ← Equiv.sum_comp rev]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb_le : b.1 ≤ r := Nat.le_of_lt_succ b.2
  have hsgn : (-1 : R) ^ (rev b).1 = (-1 : R) ^ r * (-1 : R) ^ b.1 := by
    change (-1 : R) ^ (r - b.1) = _
    rw [show (-1 : R) ^ r = (-1 : R) ^ (r - b.1) * (-1 : R) ^ b.1 by
        rw [← pow_add, Nat.sub_add_cancel hb_le],
      mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [show (⟨r - (rev b).1, by omega⟩ : Fin (r + 1)) = b from Fin.ext (by dsimp [rev]; omega),
    show r.choose (rev b).1 = r.choose b.1 from Nat.choose_symm hb_le,
    show symPowTwoEquivFun R r Q (rev b) = symPowTwoEquivFun R r Q ⟨r - b.1, by omega⟩ from rfl,
    hsgn]; ring
private theorem symPowTwo_eq_sum_monomial {R : Type*} [CommRing R] {r : ℕ} (P : SymPowTwo R r) :
    P = ∑ x : Fin (r + 1), symPowTwoEquivFun R r P x • symPowTwoMonomial R r x :=
  ((symPowTwoEquivFun R r).symm_apply_apply P).symm
/-- Nondegenerate Weil/Poincaré duality $\mathrm{Sym}^r(E^2) \simeq_E \mathrm{Dual}_E$. -/
@[expose] def symPowTwoWeilDualEquiv (r : ℕ) (E : Type*) [Field E] [CharZero E] :
    SymPowTwo E r ≃ₗ[E] Module.Dual E (SymPowTwo E r) :=
  LinearEquiv.ofBijective (symPowTwoWeilPairing r E) <| by
    have hinj : Function.Injective (symPowTwoWeilPairing r E) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro P hP
      apply (symPowTwoEquivFun E r).injective; funext a
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hP)
        (symPowTwoMonomial E r ⟨r - a.1, by omega⟩)
      rw [show symPowTwoWeilPairing r E P (symPowTwoMonomial E r ⟨r - a.1, by omega⟩) =
          symPowTwoEquivFun E r P a * ((-1 : E) ^ a.1 *
            algebraMap ℚ E (((r.choose a.1 : ℕ) : ℚ)⁻¹)) from by
        conv_lhs => rw [symPowTwo_eq_sum_monomial P]
        rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single a (fun t _ hne ↦ by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, symPowTwoWeilPairing_monomial,
              ite_eq_right (fun h ↦ hne (Fin.ext (by dsimp at h; omega))), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ a) h), map_smul, LinearMap.smul_apply, smul_eq_mul,
          symPowTwoWeilPairing_monomial, ite_eq_left (by dsimp; omega)]] at h0
      exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (pow_ne_zero _ (by norm_num)) fun hz ↦
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ a.2)).ne')
          ((algebraMap ℚ E).injective (hz.trans (map_zero _).symm)))
    have hfin : FiniteDimensional E (SymPowTwo E r) :=
      Module.Finite.equiv (symPowTwoEquivFun E r).symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := E) (V := SymPowTwo E r)).symm).mp hinj⟩
private theorem symPowTwoMatEnd_monomial_eq {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) (s : Fin (r + 1)) :
    (symPowTwoMatEnd M (symPowTwoMonomial R r s)).1 =
      (C (M 1 1) * X (0 : Fin 2) + C (-M 0 1) * X (1 : Fin 2)) ^ (r - s.1) *
        (C (-M 1 0) * X (0 : Fin 2) + C (M 0 0) * X (1 : Fin 2)) ^ s.1 := by
  change matAdjSubst M (symPowTwoMonomial R r s).1 = _
  rw [symPowTwoMonomial_val, map_mul, map_pow, map_pow, matAdjSubst_X, matAdjSubst_X,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
/-- **Diagonal $\mathrm{GL}_2$-Twisted Invariance**: $\langle \mathrm{diag}(a, d) P,
\mathrm{diag}(a, d) Q \rangle = (a d)^r \langle P, Q \rangle$ (yielding star parity $(-1)^r$). -/
theorem symPowTwoWeilPairing_diag {r : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (a d : R) (P Q : SymPowTwo R r) :
    symPowTwoWeilPairing r R (symPowTwoMatEnd !![a, 0; 0, d] P)
        (symPowTwoMatEnd !![a, 0; 0, d] Q) = (a * d) ^ r * symPowTwoWeilPairing r R P Q := by
  have hdiag : ∀ s : Fin (r + 1), symPowTwoMatEnd !![a, 0; 0, d] (symPowTwoMonomial R r s) =
      (d ^ (r - s.1) * a ^ s.1) • symPowTwoMonomial R r s := fun s ↦ Subtype.ext <| by
    rw [symPowTwoMatEnd_monomial_eq, Submodule.coe_smul_of_tower, symPowTwoMonomial_val,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, map_zero,
      zero_mul, add_zero, zero_add, mul_pow, ← map_pow, map_mul]; ring
  rw [symPowTwo_eq_sum_monomial P, symPowTwo_eq_sum_monomial Q]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, hdiag]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [symPowTwoWeilPairing_monomial]; split_ifs with hxy
  · rw [mul_pow, show a ^ r = a ^ x.1 * a ^ y.1 by rw [← pow_add, hxy],
      show d ^ r = d ^ (r - x.1) * d ^ (r - y.1) by
        rw [← pow_add, show r - x.1 + (r - y.1) = r by omega]]; ring
  · ring
/-- **Weyl Involution $S$-Invariance** ($\langle S P, S Q \rangle = \langle P, Q \rangle$ for
$S = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr) \in \mathrm{SL}_2(R)$). -/
theorem symPowTwoWeilPairing_weylS {r : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (P Q : SymPowTwo R r) :
    symPowTwoWeilPairing r R (symPowTwoMatEnd !![(0 : R), -1; 1, 0] P)
        (symPowTwoMatEnd !![(0 : R), -1; 1, 0] Q) = symPowTwoWeilPairing r R P Q := by
  have hS : ∀ s : Fin (r + 1), symPowTwoMatEnd !![(0 : R), -1; 1, 0] (symPowTwoMonomial R r s) =
      (-1 : R) ^ s.1 • symPowTwoMonomial R r ⟨r - s.1, by omega⟩ := fun s ↦ Subtype.ext <| by
    rw [symPowTwoMatEnd_monomial_eq, Submodule.coe_smul_of_tower, symPowTwoMonomial_val,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul,
      zero_add, add_zero, neg_neg, map_one, one_mul, mul_pow, ← map_pow,
      Nat.sub_sub_self (Nat.le_of_lt_succ s.2)]; ring
  rw [symPowTwo_eq_sum_monomial P, symPowTwo_eq_sum_monomial Q]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, hS]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [symPowTwoWeilPairing_monomial, symPowTwoWeilPairing_monomial]
  by_cases hxy : x.1 + y.1 = r
  · rw [ite_eq_left (by dsimp; omega), ite_eq_left hxy, Nat.choose_symm (Nat.le_of_lt_succ x.2)]
    have hsgn : (-1 : R) ^ x.1 * (-1 : R) ^ y.1 * (-1 : R) ^ (r - x.1) = (-1 : R) ^ x.1 := by
      rw [show r - x.1 = y.1 by omega, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    linear_combination symPowTwoEquivFun R r Q y * symPowTwoEquivFun R r P x *
      algebraMap ℚ R (((r.choose x.1 : ℕ) : ℚ)⁻¹) * hsgn
  · rw [ite_eq_right (by dsimp; omega), ite_eq_right hxy, mul_zero, mul_zero, mul_zero]
end WeilDualityAndHeckeDescent
end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KugaSatoMoments
