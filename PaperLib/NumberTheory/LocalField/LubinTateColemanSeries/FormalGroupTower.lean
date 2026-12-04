module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.GaloisNorm
public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence

import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lubin--Tate Formal Groups, Logarithms, Frobenius, and Norm-Compatible Towers

Building on `EvaluationBridge`, `DivisionPolynomials`, `DivisionTower`, and `GaloisNorm`, this
module constructs under standard Lean axioms:

1. Pullback chain rules for formal group invariant differentials and invariant derivations along
   any `TauCeti.FormalGroupHom F G`.
2. The bundled Lubin--Tate formal group API `FormalGroupLubinTate`, its formal `A`-action, integral
   invariant differential and derivation, formal logarithm and exponential over `ℚ`-algebras, and
   cyclotomic specialization `𝔾ₘ`.
3. Galoisness and arithmetic Frobenius lifts for finite unramified local extensions `K / K₀`.
4. Division field monotonicity, Galois restriction compatibility of `lubinTateChar`, and the
   projective limit character `lubinTateTowerChar : (Ω ≃ₐ[K] Ω) →* 𝒪[K₀]ˣ`.
5. Norm-compatible integral and unit towers `NormCompatibleIntTower` and `NormCompatibleTower`,
   together with `levelOneNorm` and the Galois action `galoisAction`.

## Main definitions

* `PaperLib.LubinTate.FormalGroupLubinTate`: bundled Lubin--Tate formal group over `A` for a
  Frobenius series, with `action`, `invariantDifferential`, `invariantDerivation`, `log`, `exp`,
  and `cyclotomic`.
* `PaperLib.LubinTate.unramifiedFrobeniusAlg` and `PaperLib.LubinTate.unramifiedFrobenius`:
  arithmetic Frobenius automorphisms on `K` and `𝒪[K]` over `K₀` and `𝒪[K₀]`.
* `PaperLib.LubinTate.divisionFieldIncl`: canonical `K`-algebra inclusions `K_m →ₐ[K] K_n`.
* `PaperLib.LubinTate.lubinTateTowerChar`: projective limit Lubin--Tate character
  `(Ω ≃ₐ[K] Ω) →* 𝒪[K₀]ˣ`.
* `PaperLib.LubinTate.NormCompatibleIntTower` and `PaperLib.LubinTate.NormCompatibleTower`:
  norm-compatible integral and unit towers along the division tower, with `toIntTower`,
  `integerUnit`, `levelOneNorm`, and `galoisAction`.

## Main results

* `PaperLib.LubinTate.invariantDifferential_subst_mul_derivative` and
  `PaperLib.LubinTate.invariantDerivation_subst`: pullback chain rules along `FormalGroupHom`.
* `PaperLib.LubinTate.FormalGroupLubinTate.derivative_subst_exp` and
  `PaperLib.LubinTate.FormalGroupLubinTate.constantCoeff_iterate_invariantDerivation`: chain rules
  for `exp_F` and Taylor coefficients via iterated invariant derivations.
* `PaperLib.LubinTate.isGalois_of_isUnramified`,
  `PaperLib.LubinTate.unramifiedFrobenius_sub_pow_mem`, and
  `PaperLib.LubinTate.unramifiedFrobenius_self`: unramified Galois property and Frobenius laws.
* `PaperLib.LubinTate.divisionField_mono`, `PaperLib.LubinTate.coe_torsionPoint_add_pi_pow_mul`,
  `PaperLib.LubinTate.lubinTateChar_restrict`, and
  `PaperLib.LubinTate.lubinTateTowerChar_smul_torsionPoint`: tower inclusions, restriction
  compatibility, and Galois action of `lubinTateTowerChar`.
* `PaperLib.LubinTate.NormCompatibleTower.coe_levelOneNorm` and
  `PaperLib.LubinTate.NormCompatibleTower.coe_galoisAction_val`: level-`1` norm formula and
  Galois action on norm-compatible unit towers.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped IntermediateField PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. General formal group homomorphism differential and derivation chain rules -/

section FormalGroupDiffChain

open MvPowerSeries

/-- For any formal group homomorphism `φ : FormalGroupHom F G` over an arbitrary commutative
ring `R`, pulling back `G.invariantDifferential` along `φ` satisfies
`G.invariantDifferential(φ(T)) · φ'(T) = φ'(0) • F.invariantDifferential(T)`. -/
theorem invariantDifferential_subst_mul_derivative {R : Type*} [CommRing R]
    {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G) :
    PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
        PowerSeries.derivative φ.toPowerSeries =
      PowerSeries.coeff 1 φ.toPowerSeries • F.invariantDifferential := by
  have hhom := congrArg (MvPowerSeries.pderiv (0 : Fin 2)) φ.hom
  have hF : PowerSeries.HasSubst F.toPowerSeries :=
    .of_constantCoeff_zero F.zero_constantCoeff
  have hφ_pair : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ φ.toPowerSeries.toMvPowerSeries i) := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ ?_
    rw [PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
        φ.zero_constantCoeff]
  rw [PowerSeries.pderiv_subst hF, MvPowerSeries.pderiv_subst hφ_pair] at hhom
  have h0X : MvPowerSeries.HasSubst ![(0 : PowerSeries R), PowerSeries.X] :=
    PowerSeries.hasSubst_pair rfl PowerSeries.constantCoeff_X
  have hev := congrArg (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]) hhom
  have hF_mv : MvPowerSeries.HasSubst (fun _ : Unit ↦ F.toPowerSeries) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ F.zero_constantCoeff
  have hLHS : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
      (PowerSeries.subst F.toPowerSeries (PowerSeries.derivative φ.toPowerSeries) *
        pderiv 0 F.toPowerSeries) =
      PowerSeries.derivative φ.toPowerSeries *
        MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X] (pderiv 0 F.toPowerSeries) := by
    rw [← MvPowerSeries.coe_substAlgHom h0X, map_mul, MvPowerSeries.coe_substAlgHom,
      PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF_mv h0X,
      ← PowerSeries.subst_def]
    have hFX : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X] F.toPowerSeries =
        PowerSeries.X := by
      simpa using (FormalGroup.zero_add (F := F) PowerSeries.HasSubst.X')
    rw [hFX, PowerSeries.X_subst]
  have hRHS : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
      (∑ j : Fin 2,
        MvPowerSeries.subst (fun i ↦ φ.toPowerSeries.toMvPowerSeries i)
          (pderiv j G.toPowerSeries) *
          pderiv 0 (φ.toPowerSeries.toMvPowerSeries j)) =
      PowerSeries.subst φ.toPowerSeries
        (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
          (pderiv 0 G.toPowerSeries)) *
        (PowerSeries.coeff 1 φ.toPowerSeries • (1 : PowerSeries R)) := by
    rw [← MvPowerSeries.coe_substAlgHom h0X, map_sum, Fin.sum_univ_two, map_mul, map_mul]
    simp only [MvPowerSeries.coe_substAlgHom]
    have hp1 : pderiv (0 : Fin 2) (φ.toPowerSeries.toMvPowerSeries 1) = 0 := by
      rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.pderiv_subst (.X 1),
        MvPowerSeries.pderiv_X_of_ne (by decide), mul_zero]
    have hX0_mv : MvPowerSeries.HasSubst (fun _ : Unit ↦ (MvPowerSeries.X (0 : Fin 2) :
        MvPowerSeries (Fin 2) R)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X 0
    have hX1_mv : MvPowerSeries.HasSubst (fun _ : Unit ↦ (MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) R)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X 1
    have hp0 : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
        (pderiv (0 : Fin 2) (φ.toPowerSeries.toMvPowerSeries 0)) =
        PowerSeries.C (PowerSeries.coeff 1 φ.toPowerSeries) := by
      rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.pderiv_subst (.X 0),
        MvPowerSeries.pderiv_X_self, mul_one,
        PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX0_mv h0X,
        MvPowerSeries.subst_X h0X, ← PowerSeries.subst_def, Matrix.cons_val_zero,
        PowerSeries.subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply]
      have hderiv := PowerSeries.coeff_derivative φ.toPowerSeries 0
      simp only [Nat.cast_zero, zero_add, mul_one] at hderiv
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hderiv]
      rfl
    have hcomp : MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
        (MvPowerSeries.subst (fun i : Fin 2 ↦ φ.toPowerSeries.toMvPowerSeries i)
          (pderiv 0 G.toPowerSeries)) =
        PowerSeries.subst φ.toPowerSeries
          (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
            (pderiv 0 G.toPowerSeries)) := by
      have hφ_mv : MvPowerSeries.HasSubst (fun _ : Unit ↦ φ.toPowerSeries) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ φ.zero_constantCoeff
      rw [MvPowerSeries.subst_comp_subst_apply hφ_pair h0X, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply h0X hφ_mv]
      congr 1
      funext i
      fin_cases i
      · dsimp
        rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def,
          MvPowerSeries.subst_comp_subst_apply hX0_mv h0X, MvPowerSeries.subst_X h0X,
          ← PowerSeries.subst_def, Matrix.cons_val_zero,
          PowerSeries.subst_zero_of_constantCoeff_zero φ.zero_constantCoeff,
          ← MvPowerSeries.coe_substAlgHom hφ_mv, map_zero]
      · dsimp
        rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def,
          MvPowerSeries.subst_comp_subst_apply hX1_mv h0X, MvPowerSeries.subst_X h0X,
          ← PowerSeries.subst_def, Matrix.cons_val_one]
        change PowerSeries.subst PowerSeries.X φ.toPowerSeries =
          MvPowerSeries.subst (fun _ : Unit ↦ φ.toPowerSeries) (MvPowerSeries.X ())
        rw [PowerSeries.X_subst, MvPowerSeries.subst_X hφ_mv]
    have hz : MvPowerSeries.subst ![(0 : PowerSeries R),
      PowerSeries.X] (0 : MvPowerSeries (Fin 2) R) =
        (0 : PowerSeries R) := by
      rw [← MvPowerSeries.coe_substAlgHom h0X, map_zero]
    rw [hp1, hz, mul_zero, add_zero, hp0, hcomp]
    simp [Algebra.smul_def, PowerSeries.C_eq_algebraMap]
  rw [hLHS, hRHS] at hev
  have hmul := congrArg
    (fun s ↦ (PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
      F.invariantDifferential) * s) hev
  have hGinv : PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
      PowerSeries.subst φ.toPowerSeries
        (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
          (pderiv 0 G.toPowerSeries)) = 1 := by
    rw [← PowerSeries.subst_mul φ.hasSubst, G.invariantDifferential_mul_subst_pderiv,
      PowerSeries.subst_one]
  have hFinv : F.invariantDifferential *
      MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
        (pderiv 0 F.toPowerSeries) = 1 :=
    F.invariantDifferential_mul_subst_pderiv
  calc
    PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
        PowerSeries.derivative φ.toPowerSeries
      = PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
          (PowerSeries.derivative φ.toPowerSeries * 1) := by ring
    _ = PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
          (PowerSeries.derivative φ.toPowerSeries *
            (F.invariantDifferential *
              MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
                (pderiv 0 F.toPowerSeries))) := by rw [hFinv]
    _ = (PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
          F.invariantDifferential) *
          (PowerSeries.derivative φ.toPowerSeries *
            MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
              (pderiv 0 F.toPowerSeries)) := by ring
    _ = (PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
          F.invariantDifferential) *
          (PowerSeries.subst φ.toPowerSeries
            (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
              (pderiv 0 G.toPowerSeries)) *
            (PowerSeries.coeff 1 φ.toPowerSeries • (1 : PowerSeries R))) := hmul
    _ = (PowerSeries.subst φ.toPowerSeries G.invariantDifferential *
          PowerSeries.subst φ.toPowerSeries
            (MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
              (pderiv 0 G.toPowerSeries))) *
          (PowerSeries.coeff 1 φ.toPowerSeries • F.invariantDifferential) := by
          simp only [Algebra.smul_def]
          ring
    _ = PowerSeries.coeff 1 φ.toPowerSeries • F.invariantDifferential := by rw [hGinv, one_mul]

/-- The invariant derivation commutes with pullback along a formal group homomorphism up to the
tangent scalar: `F.invariantDerivation (h.subst φ) = φ'(0) • (G.invariantDerivation h).subst φ`.
-/
theorem invariantDerivation_subst {R : Type*} [CommRing R] {F G : FormalGroup R}
    (φ : TauCeti.FormalGroupHom F G) (h : PowerSeries R) :
    F.invariantDerivation (PowerSeries.subst φ.toPowerSeries h) =
      PowerSeries.coeff 1 φ.toPowerSeries •
        PowerSeries.subst φ.toPowerSeries (G.invariantDerivation h) := by
  have hunit : IsUnit F.invariantDifferential := by
    rw [PowerSeries.isUnit_iff_constantCoeff, F.constantCoeff_invariantDifferential]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  rw [F.invariantDifferential_mul_invariantDerivation, PowerSeries.derivative_subst φ.hasSubst,
    ← G.invariantDifferential_mul_invariantDerivation h,
    PowerSeries.subst_mul φ.hasSubst,
    mul_right_comm _ _ (PowerSeries.derivative φ.toPowerSeries),
    invariantDifferential_subst_mul_derivative φ]
  simp only [Algebra.smul_def]
  ring

end FormalGroupDiffChain

/-! ### 2. `FormalGroupLubinTate`, formal `A`-action, invariant differential, and logarithm -/

/-- A Lubin--Tate formal group over `A` for uniformizer `π` of parameters `(p, r)`, bundling a
Frobenius series `frobenius : FrobeniusSeries p r π` together with its formal group law,
formal `A`-action, integral invariant differential, and formal logarithm. -/
@[ext]
structure FormalGroupLubinTate (A : Type*) [CommRing A] (p r : ℕ) [Fact p.Prime]
    (π : A) [IsLubinTateUniformizer p r π] where
  /-- The underlying Frobenius series `f(T) ∈ A⟦T⟧` with `f'(0) = π` and `f(T) ≡ T^{p^r} mod π`. -/
  frobenius : FrobeniusSeries p r π

namespace FormalGroupLubinTate

section General

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A}
  [IsLubinTateUniformizer p r π]

/-- Construct a `FormalGroupLubinTate` from a `FrobeniusSeries`. -/
@[expose] def ofFrobeniusSeries (f : FrobeniusSeries p r π) :
    FormalGroupLubinTate A p r π := ⟨f⟩

/-- The underlying commutative formal group law `F_f(X, Y)` over `A`. -/
@[expose] noncomputable def toFormalGroup (L : FormalGroupLubinTate A p r π) : FormalGroup A :=
  L.frobenius.formalGroup

/-- Every Lubin--Tate formal group `L.toFormalGroup` is commutative. -/
instance instIsCommToFormalGroup (L : FormalGroupLubinTate A p r π) :
    L.toFormalGroup.IsComm :=
  inferInstanceAs L.frobenius.formalGroup.IsComm

/-- The formal `A`-action endomorphism `[a]_f` on `L.toFormalGroup`. -/
@[expose] noncomputable def action (L : FormalGroupLubinTate A p r π) (a : A) :
    TauCeti.FormalGroupHom L.toFormalGroup L.toFormalGroup :=
  L.frobenius.intertwineHom L.frobenius a

/-- The formal `A`-action of `0` is the zero power series. -/
@[simp] theorem action_zero (L : FormalGroupLubinTate A p r π) :
    (L.action 0).toPowerSeries = 0 :=
  L.frobenius.intertwineHom_zero L.frobenius

/-- The formal `A`-action of `1` is the identity formal group homomorphism. -/
@[simp] theorem action_one (L : FormalGroupLubinTate A p r π) :
    L.action 1 = TauCeti.FormalGroupHom.id L.toFormalGroup :=
  L.frobenius.intertwineHom_self_one

/-- Formal `A`-action additivity: `[a + b]_f(T) = F_f([a]_f(T), [b]_f(T))`. -/
theorem action_add (L : FormalGroupLubinTate A p r π) (a b : A) :
    (L.action (a + b)).toPowerSeries =
      L.toFormalGroup.toPowerSeries.subst
        ![(L.action a).toPowerSeries, (L.action b).toPowerSeries] :=
  L.frobenius.intertwineHom_add L.frobenius a b

/-- Formal `A`-action multiplicativity: `[a * b]_f = [a]_f ∘ [b]_f`. -/
theorem action_mul (L : FormalGroupLubinTate A p r π) (a b : A) :
    L.action (a * b) = (L.action a).comp (L.action b) :=
  (L.frobenius.intertwineHom_comp L.frobenius L.frobenius a b).symm

/-- The linear coefficient of `[a]_f(T)` equals `a`. -/
@[simp] theorem coeff_one_action (L : FormalGroupLubinTate A p r π) (a : A) :
    PowerSeries.coeff 1 (L.action a).toPowerSeries = a :=
  L.frobenius.coeff_one_intertwineHom L.frobenius a

/-- The integral invariant differential `ω_F(T) ∈ A⟦T⟧` of `L`. -/
@[expose] noncomputable def invariantDifferential (L : FormalGroupLubinTate A p r π) :
    PowerSeries A :=
  L.toFormalGroup.invariantDifferential

/-- The invariant derivation `D_F : Derivation A A⟦T⟧ A⟦T⟧` of `L`. -/
@[expose] noncomputable def invariantDerivation (L : FormalGroupLubinTate A p r π) :
    Derivation A (PowerSeries A) (PowerSeries A) :=
  L.toFormalGroup.invariantDerivation

/-- The formal logarithm `log_F(T) ∈ R⟦T⟧` of `L` over any `ℚ`-algebra `R` over `A`. -/
@[expose] noncomputable def log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] : PowerSeries R :=
  (L.toFormalGroup.map (algebraMap A R)).log

/-- The formal exponential `exp_F(Z) ∈ R⟦Z⟧` of `L` over any `ℚ`-algebra `R` over `A`. -/
@[expose] noncomputable def exp (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] : PowerSeries R :=
  (L.toFormalGroup.map (algebraMap A R)).exp

/-- The invariant differential `ω_F` has constant coefficient `1`. -/
theorem constantCoeff_invariantDifferential (L : FormalGroupLubinTate A p r π) :
    PowerSeries.constantCoeff L.invariantDifferential = 1 :=
  L.toFormalGroup.constantCoeff_invariantDifferential

/-- The invariant differential `ω_F` is a unit in `A⟦T⟧`. -/
theorem isUnit_invariantDifferential (L : FormalGroupLubinTate A p r π) :
    IsUnit L.invariantDifferential := by
  rw [PowerSeries.isUnit_iff_constantCoeff, L.constantCoeff_invariantDifferential]
  exact isUnit_one

/-- Multiplying `D_F g` by the invariant differential `ω_F` recovers `g'`. -/
theorem invariantDifferential_mul_invariantDerivation (L : FormalGroupLubinTate A p r π)
    (g : PowerSeries A) :
    L.invariantDifferential * L.invariantDerivation g = PowerSeries.derivative g :=
  L.toFormalGroup.invariantDifferential_mul_invariantDerivation g

/-- Pullback of `D_F` along `[a]_f`: `D_F(h([a]_f(T))) = a • (D_F h)([a]_f(T))`. -/
theorem invariantDerivation_subst_action (L : FormalGroupLubinTate A p r π)
    (a : A) (h : PowerSeries A) :
    L.invariantDerivation
        (PowerSeries.subst (L.action a).toPowerSeries h) =
      a • PowerSeries.subst (L.action a).toPowerSeries
        (L.invariantDerivation h) := by
  rw [invariantDerivation, invariantDerivation_subst (L.action a) h, coeff_one_action]

/-- The formal derivative of `log_F` is the base-changed invariant differential `ω_F`. -/
theorem derivative_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.derivative (L.log R) =
      PowerSeries.map (algebraMap A R) L.invariantDifferential := by
  rw [log, FormalGroup.derivative_log, ← FormalGroup.map_invariantDifferential]
  rfl

/-- The formal logarithm `log_F` has zero constant coefficient. -/
theorem constantCoeff_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (L.log R) = 0 := by
  rw [log]
  exact FormalGroup.constantCoeff_log _

/-- The formal logarithm `log_F` has linear coefficient `1`. -/
theorem coeff_one_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.coeff 1 (L.log R) = 1 := by
  rw [log]
  exact FormalGroup.coeff_one_log _

/-- The formal exponential `exp_F` has zero constant coefficient. -/
theorem constantCoeff_exp (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (L.exp R) = 0 := by
  rw [exp]
  exact FormalGroup.constantCoeff_exp _

/-- The formal exponential `exp_F` has linear coefficient `1`. -/
theorem coeff_one_exp (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.coeff 1 (L.exp R) = 1 := by
  rw [exp]
  exact FormalGroup.coeff_one_exp _

/-- The formal logarithm is additive along `F_f`: `log_F(F_f(X, Y)) = log_F(X) + log_F(Y)`. -/
theorem subst_toPowerSeries_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.subst (L.toFormalGroup.toPowerSeries.map (algebraMap A R)) (L.log R) =
      PowerSeries.subst (MvPowerSeries.X 0) (L.log R) +
        PowerSeries.subst (MvPowerSeries.X 1) (L.log R) := by
  simpa [log, FormalGroup.map_toPowerSeries] using
    (L.toFormalGroup.map (algebraMap A R)).subst_toPowerSeries_log

/-- The formal logarithm linearizes the `A`-action: `log_F([a]_f(T)) = a • log_F(T)`. -/
theorem subst_action_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] (a : A) :
    PowerSeries.subst ((L.action a).toPowerSeries.map (algebraMap A R))
        (L.log R) =
      algebraMap A R a • L.log R := by
  have h := TauCeti.FormalGroupHom.subst_log
    ((L.action a).map (algebraMap A R))
  rw [TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map,
    coeff_one_action] at h
  exact h

/-- Left inverse property: `log_F(exp_F(Z)) = Z`. -/
theorem subst_exp_log (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.subst (L.exp R) (L.log R) = PowerSeries.X := by
  rw [exp, log]
  exact FormalGroup.subst_exp_log _

/-- Right inverse property: `exp_F(log_F(T)) = T`. -/
theorem subst_log_exp (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    PowerSeries.subst (L.log R) (L.exp R) = PowerSeries.X := by
  rw [log, exp]
  exact FormalGroup.subst_log_exp _

/-- Chain rule for formal differentiation along the Lubin--Tate exponential `exp_F`:
`(h(exp_F(Z)))' = (D_F h)(exp_F(Z))`. -/
theorem derivative_subst_exp (L : FormalGroupLubinTate A p r π) (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] (h : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.subst (L.exp R) h) =
      PowerSeries.subst (L.exp R)
        ((L.toFormalGroup.map (algebraMap A R)).invariantDerivation h) := by
  have hexp : PowerSeries.HasSubst (L.exp R) :=
    .of_constantCoeff_zero (L.constantCoeff_exp R)
  rw [PowerSeries.derivative_subst hexp,
    FormalGroup.invariantDerivation_apply,
    PowerSeries.subst_mul hexp,
    exp,
    FormalGroup.derivative_exp,
    mul_comm]

/-- Iterated chain rule expressing `((D_F)^[n] h)(0)` as `n! • coeff_n (h(exp_F(Z)))`. -/
theorem constantCoeff_iterate_invariantDerivation (L : FormalGroupLubinTate A p r π)
    (R : Type*) [CommRing R] [Algebra A R] [Algebra ℚ R] (h : PowerSeries R) (n : ℕ) :
    PowerSeries.constantCoeff
        (((L.toFormalGroup.map (algebraMap A R)).invariantDerivation)^[n] h) =
      n.factorial • PowerSeries.coeff n (PowerSeries.subst (L.exp R) h) :=
  (PowerSeries.constantCoeff_iterate_of_derivative_subst
    (L.constantCoeff_exp R) (L.derivative_subst_exp R) h n).trans (nsmul_eq_mul _ _).symm

end General

section Cyclotomic

/-- The cyclotomic Lubin--Tate formal group `𝔾ₘ` over `A` when `(p : A)` is a Lubin--Tate
uniformizer of parameters `(p, 1)`. -/
@[expose] noncomputable def cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] : FormalGroupLubinTate A p 1 (p : A) :=
  ⟨FrobeniusSeries.cyclotomic A p⟩

/-- The underlying formal group of `cyclotomic A p` is the multiplicative formal group `𝔾ₘ`. -/
theorem toFormalGroup_cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] :
    (cyclotomic A p).toFormalGroup = FormalGroup.𝔾ₘ :=
  FrobeniusSeries.formalGroup_cyclotomic A p

/-- The invariant differential of `cyclotomic A p` is `∑ n, (-1)^n T^n = (1 + T)⁻¹`. -/
theorem invariantDifferential_cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] :
    (cyclotomic A p).invariantDifferential = PowerSeries.mk fun n ↦ (-1 : A) ^ n := by
  rw [invariantDifferential, toFormalGroup_cyclotomic, FormalGroup.invariantDifferential_𝔾ₘ]

/-- The formal logarithm of `cyclotomic A p` is `PowerSeries.log R`. -/
theorem log_cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    (cyclotomic A p).log R = PowerSeries.log R := by
  rw [log, toFormalGroup_cyclotomic, FormalGroup.map_𝔾ₘ, FormalGroup.log_𝔾ₘ]

/-- The formal exponential of `cyclotomic A p` is `PowerSeries.exp R - 1`. -/
theorem exp_cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] (R : Type*) [CommRing R]
    [Algebra A R] [Algebra ℚ R] :
    (cyclotomic A p).exp R = PowerSeries.exp R - 1 := by
  rw [exp, toFormalGroup_cyclotomic, FormalGroup.map_𝔾ₘ, FormalGroup.exp_𝔾ₘ]

end Cyclotomic

end FormalGroupLubinTate

/-! ### 3. Unramified local Frobenius automorphism -/

section UnramifiedFrobenius

/-- A finite unramified extension `K / K₀` of nonarchimedean local fields is automatically
Galois, since `K` equals the unramified extension `unramifiedExtension K₀ K [K : K₀]`. -/
theorem isGalois_of_isUnramified (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [TauCeti.IsUnramified K₀ K] :
    IsGalois K₀ K := by
  have htop :
      TauCeti.unramifiedExtension K₀ K (TauCeti.inertiaDegree K₀ K) = ⊤ :=
    TauCeti.IsUnramified.unramifiedExtension_inertiaDegree_eq_top K₀ K
  let E := TauCeti.unramifiedExtension K₀ K (TauCeti.inertiaDegree K₀ K)
  let e : E ≃ₐ[K₀] K := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have _ : IsGalois K₀ E :=
    TauCeti.isGalois_unramifiedExtension (K := K₀) (Ω := K) (TauCeti.inertiaDegree K₀ K)
  have _ : Normal K₀ K := Normal.of_algEquiv e
  have _ : Algebra.IsSeparable K₀ K := ⟨fun x ↦ by
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy : IsSeparable K₀ y := Algebra.IsSeparable.isSeparable K₀ y
    simpa [IsSeparable, minpoly.algEquiv_eq] using hy⟩
  exact ⟨⟩

/-- The arithmetic Frobenius automorphism on a finite unramified extension `K / K₀` of
nonarchimedean local fields. -/
@[expose] noncomputable def unramifiedFrobeniusAlg (K₀ K : Type*) [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    K ≃ₐ[K₀] K :=
  let _ : IsGalois K₀ K := isGalois_of_isUnramified K₀ K
  TauCeti.frobeniusAlgEquiv (K := K₀) (L := K)

/-- The arithmetic Frobenius automorphism on the ring of integers `𝒪[K]` over `𝒪[K₀]` for a
finite unramified extension `K / K₀`. -/
@[expose] noncomputable def unramifiedFrobenius (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] :
    𝒪[K] ≃ₐ[𝒪[K₀]] 𝒪[K] :=
  (unramifiedFrobeniusAlg K₀ K).integerRingEquiv

/-- Coercing `unramifiedFrobenius K₀ K x` to `K` agrees with `unramifiedFrobeniusAlg K₀ K`. -/
theorem coe_unramifiedFrobenius (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (x : 𝒪[K]) :
    ((unramifiedFrobenius K₀ K x : 𝒪[K]) : K) = unramifiedFrobeniusAlg K₀ K (x : K) :=
  AlgEquiv.coe_integerRingEquiv_apply (unramifiedFrobeniusAlg K₀ K) x

/-- Congruence characterization of `unramifiedFrobenius`: `φ(x) - x ^ (#𝓀[K₀]) ∈ 𝓂[K]`. -/
theorem unramifiedFrobenius_sub_pow_mem (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (x : 𝒪[K]) :
    unramifiedFrobenius K₀ K x - x ^ Nat.card 𝓀[K₀] ∈ 𝓂[K] := by
  let _ : IsGalois K₀ K := isGalois_of_isUnramified K₀ K
  have hv : valuation K ((unramifiedFrobenius K₀ K x - x ^ Nat.card 𝓀[K₀] : 𝒪[K]) : K) < 1 := by
    change valuation K (((unramifiedFrobenius K₀ K x : 𝒪[K]) : K) -
      (x : K) ^ Nat.card 𝓀[K₀]) < 1
    rw [coe_unramifiedFrobenius K₀ K]
    exact TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := K₀) (L := K) x
  exact (Valuation.mem_maximalIdeal_iff (v := valuation K)).2 hv

/-- `unramifiedFrobenius K₀ K` fixes elements of `𝒪[K₀]`. -/
theorem unramifiedFrobenius_algebraMap (K₀ K : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [ValuativeExtension K₀ K] [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K]
    (a : 𝒪[K₀]) :
    unramifiedFrobenius K₀ K (algebraMap 𝒪[K₀] 𝒪[K] a) = algebraMap 𝒪[K₀] 𝒪[K] a :=
  (unramifiedFrobenius K₀ K).commutes a

/-- On the trivial extension `K / K`, `unramifiedFrobenius K K` is the identity. -/
@[simp]
theorem unramifiedFrobenius_self (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [TauCeti.IsUnramified K K] :
    unramifiedFrobenius K K = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  rw [coe_unramifiedFrobenius K K]
  exact AlgEquiv.commutes (unramifiedFrobeniusAlg K K) (x : K)

end UnramifiedFrobenius

/-! ### 4. Division field monotonicity, Galois restriction, and limit character -/

section TowerInclusions

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
  [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
  [ValuativeExtension K Ω] (T : LubinTateTower f Ω)

/-- Division fields form an increasing tower: `m ≤ n → divisionField K T m ≤ divisionField K T n`.
-/
theorem divisionField_mono {m n : ℕ} (hmn : m ≤ n) :
    divisionField K T m ≤ divisionField K T n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih => exact (ih (Nat.le_add_right m k)).trans (divisionField_le_succ K T (m + k))

/-- Canonical `K`-algebra inclusion `divisionField K T m →ₐ[K] divisionField K T n` for `m ≤ n`.
-/
@[expose] noncomputable def divisionFieldIncl {m n : ℕ} (hmn : m ≤ n) :
    divisionField K T m →ₐ[K] divisionField K T n :=
  IntermediateField.inclusion (divisionField_mono K T hmn)

/-- Coercing `divisionFieldIncl K T hmn x` to `Ω` recovers `(x : Ω)`. -/
@[simp] theorem coe_divisionFieldIncl {m n : ℕ} (hmn : m ≤ n) (x : divisionField K T m) :
    ((divisionFieldIncl K T hmn x : divisionField K T n) : Ω) = (x : Ω) := rfl

/-- Scalar tower `K → divisionField K T m → divisionField K T n` along `divisionFieldIncl`. -/
theorem isScalarTower_divisionField {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (divisionField K T m) (divisionField K T n) :=
      (divisionFieldIncl K T hmn).toRingHom.toAlgebra
    IsScalarTower K (divisionField K T m) (divisionField K T n) := by
  intro _
  refine IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext ?_
  change (((divisionFieldIncl K T hmn) (algebraMap K (divisionField K T m) c) :
    divisionField K T n) : Ω) = ((algebraMap K (divisionField K T n) c : divisionField K T n) : Ω)
  rw [coe_divisionFieldIncl]
  rfl

/-- Scalar tower `divisionField K T m → divisionField K T n → Ω` along `divisionFieldIncl`. -/
theorem isScalarTower_divisionField_Omega {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (divisionField K T m) (divisionField K T n) :=
      (divisionFieldIncl K T hmn).toRingHom.toAlgebra
    IsScalarTower (divisionField K T m) (divisionField K T n) Ω := by
  intro _
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  change (x : Ω) = ((divisionFieldIncl K T hmn x : divisionField K T n) : Ω)
  rfl

end TowerInclusions

private noncomputable def withDivisionField {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
    [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    (T : LubinTateTower f Ω) (n : ℕ) {α : Sort*}
    (h : ∀ [ValuativeRel (divisionField K T n)] [TopologicalSpace (divisionField K T n)],
      [IsNonarchimedeanLocalField (divisionField K T n)] →
      [ValuativeExtension K (divisionField K T n)] →
      [ValuativeExtension K₀ (divisionField K T n)] → α) : α :=
  have _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω (divisionField K T n)
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω (divisionField K T n)
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω (divisionField K T n)
  have _ : ValuativeExtension K₀ (divisionField K T n) :=
    ValuativeExtension.trans K₀ K (divisionField K T n)
  h

section TowerGalois

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
  {f : FrobeniusSeries p r π}
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
  [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
  [ValuativeExtension K Ω] [IsLubinTateUniformizer p r π] (T : LubinTateTower f Ω)

omit [T2Space Ω] [ValuativeExtension K₀ K] [IsValuativeTopology Ω]
  [Algebra.IsAlgebraic K₀ Ω] [IsLubinTateUniformizer p r π] [Fact p.Prime]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K Ω] in
private lemma isScalarTower_K0_divisionField_Omega (n : ℕ) :
    IsScalarTower K₀ (divisionField K T n) Ω :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T n),
      IsScalarTower.algebraMap_apply K₀ K Ω,
      ← IsScalarTower.algebraMap_apply K (divisionField K T n) Ω]

omit [T2Space Ω] [ValuativeExtension K₀ K] in
private theorem hasSum_coe_torsionPoint (n : ℕ)
    [ValuativeRel ↥(divisionField K T n)]
    [TopologicalSpace ↥(divisionField K T n)]
    [IsNonarchimedeanLocalField ↥(divisionField K T n)]
    [ValuativeExtension K ↥(divisionField K T n)]
    [ValuativeExtension K₀ ↥(divisionField K T n)] (b : 𝒪[K₀]) :
    HasSum
      (fun k : ℕ ↦
        algebraMap 𝒪[K₀] Ω (PowerSeries.coeff k (f.intertwineHom f b).toPowerSeries) *
          (T.gen n : Ω) ^ k)
      ((torsionPoint f K T n b : 𝒪[divisionField K T n]) : Ω) := by
  let L := ↥(divisionField K T n)
  have _ : Module.Finite K L := finite_divisionField K T n
  have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have _ : IsScalarTower K₀ L Ω := isScalarTower_K0_divisionField_Omega K T n
  have _ : IsScalarTower 𝒪[K₀] L Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ω, IsScalarTower.algebraMap_apply K₀ L Ω,
      ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L]
  have _ : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L
  have _ : ValuativeExtension L Ω := ValuativeExtension.of_isScalarTower (K := K) (M := L) (N := Ω)
  have hcont : Continuous (algebraMap L Ω) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension L Ω
  have hs := (hasSum_evalAtHom (R := 𝒪[K₀]) (L := L)
    (divisionFieldGen_mem_maximalIdeal K T n)
    (f.intertwineHom f b).toPowerSeries).map (algebraMap L Ω).toAddMonoidHom hcont
  change HasSum
    (fun k : ℕ ↦ algebraMap L Ω
      (PowerSeries.coeff k (f.intertwineHom f b).toPowerSeries •
        ((divisionFieldGen K T n : 𝒪[L]) : L) ^ k))
    ((torsionPoint f K T n b : 𝒪[divisionField K T n]) : Ω) at hs
  refine hs.congr_fun fun k ↦ ?_
  symm
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply 𝒪[K₀] L Ω]
  have hgen : algebraMap L Ω ((divisionFieldGen K T n : 𝒪[L]) : L) = (T.gen n : Ω) :=
    coe_coe_divisionFieldGen K T n
  rw [hgen]

omit [T2Space Ω] in
private noncomputable def canonTorsionPointPair (n : ℕ) (b : 𝒪[K₀]) :
    { z : Ω // HasSum (fun k : ℕ ↦
      algebraMap 𝒪[K₀] Ω (PowerSeries.coeff k (f.intertwineHom f b).toPowerSeries) *
        (T.gen n : Ω) ^ k) z } :=
  withDivisionField K T n fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦
    ⟨_, hasSum_coe_torsionPoint K T n b⟩

private noncomputable def canonTorsionPoint (n : ℕ) (b : 𝒪[K₀]) : Ω :=
  (canonTorsionPointPair K T n b).1

private theorem coe_torsionPoint_eq_canon (n : ℕ)
    [ValuativeRel ↥(divisionField K T n)]
    [TopologicalSpace ↥(divisionField K T n)]
    [IsNonarchimedeanLocalField ↥(divisionField K T n)]
    [ValuativeExtension K ↥(divisionField K T n)]
    [ValuativeExtension K₀ ↥(divisionField K T n)] (b : 𝒪[K₀]) :
    ((torsionPoint f K T n b : 𝒪[divisionField K T n]) : Ω) =
      canonTorsionPoint K T n b :=
  (hasSum_coe_torsionPoint K T n b).unique (canonTorsionPointPair K T n b).2

private theorem canonTorsionPoint_succ_pi_mul (n : ℕ) (b : 𝒪[K₀]) :
    canonTorsionPoint K T (n + 1) (π * b) = canonTorsionPoint K T n b :=
  withDivisionField K T n fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦
    withDivisionField K T (n + 1) fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦ by
      rw [← coe_torsionPoint_eq_canon, ← coe_torsionPoint_eq_canon]
      exact coe_torsionPoint_succ_pi_mul f K T n b

private theorem canonTorsionPoint_add_pi_pow_mul (m d : ℕ) (b : 𝒪[K₀]) :
    canonTorsionPoint K T (m + d) (π ^ d * b) = canonTorsionPoint K T m b := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (canonTorsionPoint_succ_pi_mul K T (m + k) (π ^ k * b)).trans ih

/-- Iterated `π`-multiplication lowers the torsion level:
`[π^d]_f(v_{m+d, b}) = v_{m, b}` inside `Ω`. -/
theorem coe_torsionPoint_add_pi_pow_mul (m d : ℕ)
    [ValuativeRel ↥(divisionField K T m)]
    [TopologicalSpace ↥(divisionField K T m)]
    [IsNonarchimedeanLocalField ↥(divisionField K T m)]
    [ValuativeExtension K ↥(divisionField K T m)]
    [ValuativeExtension K₀ ↥(divisionField K T m)]
    [ValuativeRel ↥(divisionField K T (m + d))]
    [TopologicalSpace ↥(divisionField K T (m + d))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (m + d))]
    [ValuativeExtension K ↥(divisionField K T (m + d))]
    [ValuativeExtension K₀ ↥(divisionField K T (m + d))]
    (b : 𝒪[K₀]) :
    ((torsionPoint f K T (m + d) (π ^ d * b) : 𝒪[divisionField K T (m + d)]) : Ω) =
      ((torsionPoint f K T m b : 𝒪[divisionField K T m]) : Ω) := by
  rw [coe_torsionPoint_eq_canon, coe_torsionPoint_eq_canon]
  exact canonTorsionPoint_add_pi_pow_mul K T m d b

/-- Restriction of the Lubin--Tate character along `divisionField K T m ≤ divisionField K T n`
equals the canonical projection `(𝒪[K₀] / (π^n))ˣ →* (𝒪[K₀] / (π^m))ˣ`. -/
theorem lubinTateChar_restrict (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [TauCeti.IsUnramified K₀ K] {m n : ℕ} (hmn : m ≤ n)
    (σ : divisionField K T n ≃ₐ[K] divisionField K T n) :
    let _ : Algebra (divisionField K T m) (divisionField K T n) :=
      (divisionFieldIncl K T hmn).toRingHom.toAlgebra
    let _ : IsScalarTower K (divisionField K T m) (divisionField K T n) :=
      isScalarTower_divisionField K T hmn
    let _ : Normal K (divisionField K T m) :=
      (isGalois_divisionField hπ hchar hcard f K T m).to_normal
    let _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
    Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2
        (pow_dvd_pow π hmn))).toMonoidHom
      (lubinTateChar hπ hchar hcard f K T n σ) =
      lubinTateChar hπ hchar hcard f K T m
        (σ.restrictNormal (divisionField K T m)) := by
  intro _ _ _ _
  refine withDivisionField K T m fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦ ?_
  refine withDivisionField K T n fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦ ?_
  let Lm := divisionField K T m
  let Ln := divisionField K T n
  have _ : Module.Finite K Lm := finite_divisionField K T m
  have _ : Module.Finite K Ln := finite_divisionField K T n
  have _ : IsScalarTower K₀ Lm Ω := isScalarTower_K0_divisionField_Omega K T m
  have _ : IsScalarTower K₀ Ln Ω := isScalarTower_K0_divisionField_Omega K T n
  have _ : IsScalarTower Lm Ln Ω := isScalarTower_divisionField_Omega K T hmn
  have _ : Algebra.IsAlgebraic Lm Ω := Algebra.IsAlgebraic.tower_top (K := K₀) Lm
  have _ : Algebra.IsAlgebraic Ln Ω := Algebra.IsAlgebraic.tower_top (K := K₀) Ln
  have _ : ValuativeExtension Lm Ω := ValuativeExtension.of_isScalarTower (K := K) (M := Lm) (N :=
    Ω)
  have _ : ValuativeExtension Ln Ω := ValuativeExtension.of_isScalarTower (K := K) (M := Ln) (N :=
    Ω)
  have _ : ValuativeExtension Lm Ln := ⟨fun {a b} ↦ by
    rw [← (ValuativeExtension.vle_iff_vle (A := Ln) (B := Ω)),
      ← (ValuativeExtension.vle_iff_vle (A := Lm) (B := Ω))]
    rfl⟩
  let c : 𝒪[K₀] :=
    (lubinTateChar hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}).out
  let σm : Lm ≃ₐ[K] Lm := σ.restrictNormal Lm
  let cm : 𝒪[K₀] :=
    (lubinTateChar hπ hchar hcard f K T m σm : 𝒪[K₀] ⧸ Ideal.span {π ^ m}).out
  have hσm_spec := lubinTateChar_smul_divisionFieldGen hπ hchar hcard f K T m σm
  have hvm : ((divisionFieldGen K T m : 𝒪[Lm]) : Ω) =
      ((torsionPoint f K T n (π ^ (n - m)) : 𝒪[Ln]) : Ω) := by
    rw [coe_coe_divisionFieldGen]
    have hev := evalAtHom_iterSeries_divisionFieldGen K T (n - m) n (Nat.sub_le n m)
    rw [← FrobeniusSeries.intertwineHom_pi_pow_toPowerSeries f (n - m),
      Nat.sub_sub_self hmn] at hev
    exact hev.symm
  have hcomm : (algebraMap Lm Ln (σm (divisionFieldGen K T m : Lm)) : Ω) =
      (σ (algebraMap Lm Ln (divisionFieldGen K T m : Lm)) : Ω) :=
    congrArg (fun z : Ln ↦ (z : Ω))
      (AlgEquiv.restrictNormal_commutes σ Lm (divisionFieldGen K T m : Lm))
  have hLHS : (algebraMap Lm Ln (σm (divisionFieldGen K T m : Lm)) : Ω) =
      ((torsionPoint f K T m cm : 𝒪[Lm]) : Ω) := by
    change ((σm (divisionFieldGen K T m : Lm) : Lm) : Ω) = _
    rw [hσm_spec]
  have hRHS : (σ (algebraMap Lm Ln (divisionFieldGen K T m : Lm)) : Ω) =
      ((torsionPoint f K T m c : 𝒪[Lm]) : Ω) := by
    have heq_in : algebraMap Lm Ln (divisionFieldGen K T m : Lm) =
        (torsionPoint f K T n (π ^ (n - m)) : Ln) :=
      FaithfulSMul.algebraMap_injective Ln Ω hvm
    rw [heq_in, lubinTateChar_smul_torsionPoint hπ hchar hcard f K T n σ (π ^ (n - m))]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    have hd_sub : n - m = d := by omega
    subst hd
    simp only [hd_sub]
    exact coe_torsionPoint_add_pi_pow_mul K T m d c
  have htor : torsionPoint f K T m cm = torsionPoint f K T m c :=
    Subtype.ext <| Subtype.ext <| hLHS.symm.trans (hcomm.trans hRHS)
  have hdvd : π ^ m ∣ cm - c := (torsionPoint_eq_iff hπ f K T m cm c).1 htor
  have hq : Ideal.Quotient.mk (Ideal.span {π ^ m}) cm =
      Ideal.Quotient.mk (Ideal.span {π ^ m}) c :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hdvd)
  apply Units.ext
  change Ideal.Quotient.factor _
      (lubinTateChar hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}) =
    (lubinTateChar hπ hchar hcard f K T m σm : 𝒪[K₀] ⧸ Ideal.span {π ^ m})
  have hcout : Ideal.Quotient.mk (Ideal.span {π ^ n}) c =
      (lubinTateChar hπ hchar hcard f K T n σ : 𝒪[K₀] ⧸ Ideal.span {π ^ n}) :=
    Ideal.Quotient.mk_out _
  have hcmout : Ideal.Quotient.mk (Ideal.span {π ^ m}) cm =
      (lubinTateChar hπ hchar hcard f K T m σm : 𝒪[K₀] ⧸ Ideal.span {π ^ m}) :=
    Ideal.Quotient.mk_out _
  rw [← hcout, ← hcmout, Ideal.Quotient.factor_mk, hq]

omit [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
  [Algebra.IsAlgebraic K₀ Ω] in
private lemma eq_of_quotient_mk_eq (hπ : Irreducible π) {a b : 𝒪[K₀]}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (Ideal.span {π ^ n}) a =
      Ideal.Quotient.mk (Ideal.span {π ^ n}) b) : a = b := by
  have _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing (K₀ := K₀)
  have hm_span : 𝓂[K₀] = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  rw [IsHausdorff.eq_iff_smodEq (I := 𝓂[K₀])]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hm_span, Ideal.span_singleton_pow,
    ← Ideal.Quotient.eq]
  exact h n

private theorem existsUnique_of_compatible_quotient (hπ : Irreducible π)
    (u : ∀ n : ℕ, 𝒪[K₀] ⧸ Ideal.span {π ^ n})
    (hu : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow π hmn))
        (u n) = u m) :
    ∃! a : 𝒪[K₀], ∀ n : ℕ, Ideal.Quotient.mk (Ideal.span {π ^ n}) a = u n := by
  have _ : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := isAdicComplete_maximalIdeal_integerRing (K₀ := K₀)
  have hm_span : 𝓂[K₀] = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hsmod : ∀ x y : 𝒪[K₀], ∀ n : ℕ,
      (x ≡ y [SMOD (𝓂[K₀] ^ n • ⊤ : Submodule 𝒪[K₀] 𝒪[K₀])]) ↔
        x - y ∈ Ideal.span {π ^ n} := fun x y n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hm_span, Ideal.span_singleton_pow]
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      (u m).out ≡ (u n).out [SMOD (𝓂[K₀] ^ m • ⊤ : Submodule 𝒪[K₀] 𝒪[K₀])] := by
    intro m n hmn
    rw [hsmod, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    have hfac := hu hmn
    rw [← Ideal.Quotient.mk_out (u n), Ideal.Quotient.factor_mk] at hfac
    exact hfac.symm
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete 𝓂[K₀] 𝒪[K₀]) hcauchy
  refine ⟨L, fun n ↦ ?_, fun L' hL' ↦ ?_⟩
  · have hmem : (u n).out - L ∈ Ideal.span {π ^ n} := (hsmod _ _ n).1 (hL n)
    rw [← Ideal.Quotient.mk_out (u n), Ideal.Quotient.eq]
    exact (Ideal.neg_mem_iff _).1 (by simpa [neg_sub] using hmem)
  · refine eq_of_quotient_mk_eq hπ fun n ↦ ?_
    rw [hL' n, ← Ideal.Quotient.mk_out (u n), Ideal.Quotient.eq]
    exact (hsmod _ _ n).1 (hL n)

end TowerGalois

section LimitChar

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
  {f : FrobeniusSeries p r π}
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
  [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]

section PrivateLimitChar

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω]
  [ValuativeExtension K₀ K] [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
  (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
  [TauCeti.IsUnramified K₀ K] [IsLubinTateUniformizer p r π]

private noncomputable def lubinTateCharSeq (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ :=
  let _ : Normal K (divisionField K T n) :=
    (isGalois_divisionField hπ hchar hcard f K T n).to_normal
  lubinTateChar hπ hchar hcard f K T n (AlgEquiv.restrictNormalHom (divisionField K T n) σ)

private theorem lubinTateCharSeq_compat (σ : Ω ≃ₐ[K] Ω) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow π hmn))
      ((lubinTateCharSeq K T hπ hchar hcard σ n : 𝒪[K₀] ⧸ Ideal.span {π ^ n})) =
    (lubinTateCharSeq K T hπ hchar hcard σ m : 𝒪[K₀] ⧸ Ideal.span {π ^ m}) := by
  let _ : Algebra (divisionField K T m) (divisionField K T n) :=
    (divisionFieldIncl K T hmn).toRingHom.toAlgebra
  let _ : IsScalarTower K (divisionField K T m) (divisionField K T n) :=
    isScalarTower_divisionField K T hmn
  let _ : Normal K (divisionField K T m) :=
    (isGalois_divisionField hπ hchar hcard f K T m).to_normal
  let _ : Module.Finite K (divisionField K T n) := finite_divisionField K T n
  let _ : Normal K (divisionField K T n) :=
    (isGalois_divisionField hπ hchar hcard f K T n).to_normal
  let σn := AlgEquiv.restrictNormalHom (divisionField K T n) σ
  have hres := lubinTateChar_restrict K T hπ hchar hcard hmn σn
  have hrr : σn.restrictNormal (divisionField K T m) =
      AlgEquiv.restrictNormalHom (divisionField K T m) σ := by
    ext x
    rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
    have h1a : ((σn (algebraMap (divisionField K T m) (divisionField K T n) x) :
        divisionField K T n) : Ω) = σ (x : Ω) := by
      change (((AlgEquiv.restrictNormalHom (divisionField K T n) σ)
          (algebraMap (divisionField K T m) (divisionField K T n) x) :
          divisionField K T n) : Ω) = σ (x : Ω)
      rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
      exact AlgEquiv.restrictNormal_commutes σ (divisionField K T n)
        (algebraMap (divisionField K T m) (divisionField K T n) x)
    have h1b : ((algebraMap (divisionField K T m) (divisionField K T n)
        (σn.restrictNormal (divisionField K T m) x) : divisionField K T n) : Ω) =
        ((σn (algebraMap (divisionField K T m) (divisionField K T n) x) :
          divisionField K T n) : Ω) :=
      congrArg (fun z : divisionField K T n ↦ (z : Ω))
        (AlgEquiv.restrictNormal_commutes σn (divisionField K T m) x)
    have h1 : ((σn.restrictNormal (divisionField K T m) x : divisionField K T m) : Ω) =
        σ (x : Ω) := h1b.trans h1a
    exact h1.trans (AlgEquiv.restrictNormal_commutes σ (divisionField K T m) x).symm
  exact congrArg Units.val (hres.trans (congrArg (lubinTateChar hπ hchar hcard f K T m) hrr))

private theorem lubinTateCharSeq_inv_compat (σ : Ω ≃ₐ[K] Ω) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow π hmn))
      (((lubinTateCharSeq K T hπ hchar hcard σ n)⁻¹ : (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ) :
        𝒪[K₀] ⧸ Ideal.span {π ^ n}) =
    (((lubinTateCharSeq K T hπ hchar hcard σ m)⁻¹ : (𝒪[K₀] ⧸ Ideal.span {π ^ m})ˣ) :
      𝒪[K₀] ⧸ Ideal.span {π ^ m}) := by
  have hunit : Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2
      (pow_dvd_pow π hmn))).toMonoidHom (lubinTateCharSeq K T hπ hchar hcard σ n) =
    lubinTateCharSeq K T hπ hchar hcard σ m :=
    Units.ext (lubinTateCharSeq_compat K T hπ hchar hcard σ hmn)
  have hinv := congrArg Inv.inv hunit
  rw [← map_inv] at hinv
  exact congrArg Units.val hinv

private noncomputable def lubinTateTowerCharVal (σ : Ω ≃ₐ[K] Ω) : 𝒪[K₀]ˣ :=
  let ha_ex := existsUnique_of_compatible_quotient hπ
    (fun n ↦ (lubinTateCharSeq K T hπ hchar hcard σ n : _))
    (fun {m n} hmn ↦ lubinTateCharSeq_compat K T hπ hchar hcard σ hmn)
  let hb_ex := existsUnique_of_compatible_quotient hπ
    (fun n ↦ (((lubinTateCharSeq K T hπ hchar hcard σ n)⁻¹ : (𝒪[K₀] ⧸ Ideal.span {π ^ n})ˣ) :
      𝒪[K₀] ⧸ Ideal.span {π ^ n}))
    (fun {m n} hmn ↦ lubinTateCharSeq_inv_compat K T hπ hchar hcard σ hmn)
  have hab : ha_ex.choose * hb_ex.choose = 1 := eq_of_quotient_mk_eq hπ fun n ↦ by
    rw [map_mul, map_one, ha_ex.choose_spec.1 n, hb_ex.choose_spec.1 n]
    exact Units.mul_inv (lubinTateCharSeq K T hπ hchar hcard σ n)
  ⟨ha_ex.choose, hb_ex.choose, hab, mul_comm ha_ex.choose hb_ex.choose ▸ hab⟩

private theorem lubinTateTowerCharVal_quotient_eq (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {π ^ n})
      ((lubinTateTowerCharVal K T hπ hchar hcard σ : 𝒪[K₀]ˣ) : 𝒪[K₀]) =
    (lubinTateCharSeq K T hπ hchar hcard σ n : 𝒪[K₀] ⧸ Ideal.span {π ^ n}) := by
  dsimp only [lubinTateTowerCharVal]
  exact (existsUnique_of_compatible_quotient hπ
    (fun k ↦ (lubinTateCharSeq K T hπ hchar hcard σ k : _))
    (fun {m n} hmn ↦ lubinTateCharSeq_compat K T hπ hchar hcard σ hmn)).choose_spec.1 n

end PrivateLimitChar

/-- Projective limit of `lubinTateChar` along the division tower, defining the continuous
Lubin--Tate cyclotomic character `(Ω ≃ₐ[K] Ω) →* 𝒪[K₀]ˣ`. -/
noncomputable def lubinTateTowerChar
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [TauCeti.IsUnramified K₀ K]
    [IsLubinTateUniformizer p r π] :
    (Ω ≃ₐ[K] Ω) →* 𝒪[K₀]ˣ where
  toFun := lubinTateTowerCharVal K T hπ hchar hcard
  map_one' := Units.ext <| eq_of_quotient_mk_eq hπ fun n ↦ by
    rw [Units.val_one, map_one, lubinTateTowerCharVal_quotient_eq]
    let _ : Normal K (divisionField K T n) :=
      (isGalois_divisionField hπ hchar hcard f K T n).to_normal
    simp [lubinTateCharSeq]
  map_mul' σ τ := Units.ext <| eq_of_quotient_mk_eq hπ fun n ↦ by
    rw [Units.val_mul, map_mul, lubinTateTowerCharVal_quotient_eq,
      lubinTateTowerCharVal_quotient_eq, lubinTateTowerCharVal_quotient_eq]
    let _ : Normal K (divisionField K T n) :=
      (isGalois_divisionField hπ hchar hcard f K T n).to_normal
    simp [lubinTateCharSeq]

/-- Reducing `lubinTateTowerChar ... σ` modulo `π ^ n` gives `lubinTateChar` at level `n`. -/
@[simp]
theorem lubinTateTowerChar_quotient_eq
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [TauCeti.IsUnramified K₀ K]
    [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    let _ : Normal K (divisionField K T n) :=
      (isGalois_divisionField hπ hchar hcard f K T n).to_normal
    Units.map (Ideal.Quotient.mk (Ideal.span {π ^ n}) :
        𝒪[K₀] →+* 𝒪[K₀] ⧸ Ideal.span {π ^ n})
        (lubinTateTowerChar K T hπ hchar hcard σ) =
      lubinTateChar hπ hchar hcard f K T n (σ.restrictNormal (divisionField K T n)) := by
  intro _
  apply Units.ext
  change Ideal.Quotient.mk (Ideal.span {π ^ n})
      ((lubinTateTowerCharVal K T hπ hchar hcard σ : 𝒪[K₀]ˣ) : 𝒪[K₀]) = _
  rw [lubinTateTowerCharVal_quotient_eq]
  simp [lubinTateCharSeq, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]

/-- Action of `σ : Ω ≃ₐ[K] Ω` on `torsionPoint f K T n c` via `lubinTateTowerChar`. -/
theorem lubinTateTowerChar_smul_torsionPoint
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [TauCeti.IsUnramified K₀ K]
    [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T n)] [TopologicalSpace ↥(divisionField K T n)]
    [IsNonarchimedeanLocalField ↥(divisionField K T n)]
    [ValuativeExtension K ↥(divisionField K T n)]
    [ValuativeExtension K₀ ↥(divisionField K T n)] (c : 𝒪[K₀]) :
    σ ((torsionPoint f K T n c : 𝒪[divisionField K T n]) : Ω) =
      ((torsionPoint f K T n (c * (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀])) :
        𝒪[divisionField K T n]) : Ω) := by
  have _ : Normal K (divisionField K T n) :=
    (isGalois_divisionField hπ hchar hcard f K T n).to_normal
  have hcomm : (((σ.restrictNormal (divisionField K T n))
      (torsionPoint f K T n c : divisionField K T n) : divisionField K T n) : Ω) =
      σ ((torsionPoint f K T n c : divisionField K T n) : Ω) :=
    AlgEquiv.restrictNormal_commutes σ (divisionField K T n)
      (torsionPoint f K T n c : divisionField K T n)
  rw [← hcomm, lubinTateChar_smul_torsionPoint hπ hchar hcard f K T n
    (σ.restrictNormal (divisionField K T n)) c]
  have hq := lubinTateTowerChar_quotient_eq K T hπ hchar hcard σ n
  have hqval : Ideal.Quotient.mk (Ideal.span {π ^ n})
      (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀]) =
      (lubinTateChar hπ hchar hcard f K T n (σ.restrictNormal (divisionField K T n)) :
        𝒪[K₀] ⧸ Ideal.span {π ^ n}) :=
    congrArg Units.val hq
  have hdvd : π ^ n ∣
      c * Quotient.out (lubinTateChar hπ hchar hcard f K T n
        (σ.restrictNormal (divisionField K T n)) : 𝒪[K₀] ⧸ Ideal.span {π ^ n}) -
      c * (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀]) := by
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ c
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out, hqval]
  have htor := (torsionPoint_eq_iff hπ f K T n _ _).2 hdvd
  exact congrArg (fun z : 𝒪[divisionField K T n] ↦ ((z : divisionField K T n) : Ω)) htor

/-- Action of `σ : Ω ≃ₐ[K] Ω` on `divisionFieldGen K T n` via `lubinTateTowerChar`. -/
theorem lubinTateTowerChar_smul_divisionFieldGen
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    [ValuativeExtension K Ω] (T : LubinTateTower f Ω)
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [TauCeti.IsUnramified K₀ K]
    [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T n)] [TopologicalSpace ↥(divisionField K T n)]
    [IsNonarchimedeanLocalField ↥(divisionField K T n)]
    [ValuativeExtension K ↥(divisionField K T n)]
    [ValuativeExtension K₀ ↥(divisionField K T n)] :
    σ ((divisionFieldGen K T n : 𝒪[divisionField K T n]) : Ω) =
      ((torsionPoint f K T n (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀]) :
        𝒪[divisionField K T n]) : Ω) := by
  have hv := lubinTateTowerChar_smul_torsionPoint K T hπ hchar hcard σ n 1
  rw [one_mul] at hv
  simpa [torsionPoint_one] using hv

end LimitChar

/-! ### 5. Norm-compatible unit and integral towers -/

section NormCompatibleTowers

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} (f : FrobeniusSeries p r π)
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
  [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
  [ValuativeExtension K Ω] (T : LubinTateTower f Ω)

/-- A norm-compatible tower of algebraic integers `(u_{n+1})_{n ≥ 0}` with `u_{n+1} ∈ 𝒪[K_{n+1}]`
satisfying `N_{K_{n+2}/K_{n+1}}(u_{n+2}) = u_{n+1}` for all `n ≥ 0`. -/
@[ext]
structure NormCompatibleIntTower where
  /-- The `(n + 1)`-st level entry `u_{n+1} ∈ K_{n+1}`. -/
  val : (n : ℕ) → divisionField K T (n + 1)
  /-- Integrality of each entry in `𝒪[Ω]`. -/
  mem_integerRing : ∀ n : ℕ, (val n : Ω) ∈ 𝒪[Ω]
  /-- Norm compatibility `N_{K_{n+2}/K_{n+1}}(u_{n+2}) = u_{n+1}` for every `n : ℕ`. -/
  norm_succ : ∀ n : ℕ,
    let _ : Algebra (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
      (divisionFieldIncl K T (Nat.le_succ (n + 1))).toRingHom.toAlgebra
    Algebra.norm (divisionField K T (n + 1)) (val (n + 1)) = val n

namespace NormCompatibleIntTower

variable {f K T}

/-- Constant-`1` norm-compatible integral tower. -/
noncomputable instance instOne : One (NormCompatibleIntTower f K T) where
  one :=
    { val := fun _ ↦ 1
      mem_integerRing := fun _ ↦ one_mem _
      norm_succ := fun n ↦ by
        intro _
        exact map_one (Algebra.norm (divisionField K T (n + 1))) }

/-- The `n`-th component of the unit integral tower `1` is `1`. -/
@[simp] theorem one_val (n : ℕ) : (1 : NormCompatibleIntTower f K T).val n = 1 := rfl

/-- Componentwise multiplication on `NormCompatibleIntTower`. -/
noncomputable instance instMul : Mul (NormCompatibleIntTower f K T) where
  mul u v :=
    { val := fun n ↦ u.val n * v.val n
      mem_integerRing := fun n ↦ mul_mem (u.mem_integerRing n) (v.mem_integerRing n)
      norm_succ := fun n ↦ by
        intro _
        rw [map_mul, u.norm_succ n, v.norm_succ n] }

/-- Componentwise formula for multiplication in `NormCompatibleIntTower`. -/
@[simp] theorem mul_val (u v : NormCompatibleIntTower f K T) (n : ℕ) :
    (u * v).val n = u.val n * v.val n := rfl

/-- Commutative monoid structure on `NormCompatibleIntTower`. -/
noncomputable instance instCommMonoid : CommMonoid (NormCompatibleIntTower f K T) where
  mul_assoc a b c := by apply NormCompatibleIntTower.ext; funext n; exact mul_assoc _ _ _
  one_mul a := by apply NormCompatibleIntTower.ext; funext n; exact one_mul _
  mul_one a := by apply NormCompatibleIntTower.ext; funext n; exact mul_one _
  mul_comm a b := by apply NormCompatibleIntTower.ext; funext n; exact mul_comm _ _

end NormCompatibleIntTower

/-- A norm-compatible tower of local units `(u_{n+1})_{n ≥ 0}` with `u_{n+1} ∈ 𝒪[K_{n+1}]ˣ`
satisfying `N_{K_{n+2}/K_{n+1}}(u_{n+2}) = u_{n+1}` for all `n ≥ 0`. -/
@[ext]
structure NormCompatibleTower where
  /-- The `(n + 1)`-st unit entry `u_{n+1} ∈ K_{n+1}ˣ`. -/
  val : (n : ℕ) → (divisionField K T (n + 1))ˣ
  /-- Valuation `1` condition (`u_{n+1} ∈ 𝒪[K_{n+1}]ˣ`). -/
  valuation_eq_one : ∀ n : ℕ,
    ValuativeRel.valuation Ω ((val n : divisionField K T (n + 1)) : Ω) = 1
  /-- Norm compatibility `N_{K_{n+2}/K_{n+1}}(u_{n+2}) = u_{n+1}` for every `n : ℕ`. -/
  norm_succ : ∀ n : ℕ,
    let _ : Algebra (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
      (divisionFieldIncl K T (Nat.le_succ (n + 1))).toRingHom.toAlgebra
    Algebra.norm (divisionField K T (n + 1)) (val (n + 1) : divisionField K T (n + 2)) =
      (val n : divisionField K T (n + 1))

namespace NormCompatibleTower

variable {f K T}

/-- Every component of a norm-compatible unit tower lies in `𝒪[Ω]`. -/
theorem mem_integerRing (u : NormCompatibleTower f K T) (n : ℕ) :
    ((u.val n : divisionField K T (n + 1)) : Ω) ∈ 𝒪[Ω] := by
  change valuation Ω ((u.val n : divisionField K T (n + 1)) : Ω) ≤ 1
  rw [u.valuation_eq_one n]

/-- Constant-`1` norm-compatible unit tower. -/
noncomputable instance instOne : One (NormCompatibleTower f K T) where
  one :=
    { val := fun _ ↦ 1
      valuation_eq_one := fun _ ↦ by simp
      norm_succ := fun n ↦ by
        intro _
        exact map_one (Algebra.norm (divisionField K T (n + 1))) }

/-- The `n`-th component of the unit tower `1` is `1`. -/
@[simp] theorem one_val (n : ℕ) : (1 : NormCompatibleTower f K T).val n = 1 := rfl

/-- Componentwise multiplication on `NormCompatibleTower`. -/
noncomputable instance instMul : Mul (NormCompatibleTower f K T) where
  mul u v :=
    { val := fun n ↦ u.val n * v.val n
      valuation_eq_one := fun n ↦ by
        simp only [Units.val_mul, IntermediateField.coe_mul, map_mul,
          u.valuation_eq_one n, v.valuation_eq_one n, mul_one]
      norm_succ := fun n ↦ by
        intro _
        simp only [Units.val_mul, map_mul, u.norm_succ n, v.norm_succ n] }

/-- Componentwise formula for multiplication in `NormCompatibleTower`. -/
@[simp] theorem mul_val (u v : NormCompatibleTower f K T) (n : ℕ) :
    (u * v).val n = u.val n * v.val n := rfl

/-- Componentwise inversion on `NormCompatibleTower`. -/
noncomputable instance instInv : Inv (NormCompatibleTower f K T) where
  inv u :=
    { val := fun n ↦ (u.val n)⁻¹
      valuation_eq_one := fun n ↦ by
        simp only [Units.val_inv_eq_inv_val, IntermediateField.coe_inv, map_inv₀,
          u.valuation_eq_one n, inv_one]
      norm_succ := fun n ↦ by
        intro _
        have _ : Module.Finite (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
          let _ : Module.Finite K (divisionField K T (n + 2)) := finite_divisionField K T (n + 2)
          let _ : IsScalarTower K (divisionField K T (n + 1)) (divisionField K T (n + 2)) :=
            isScalarTower_divisionField K T (Nat.le_succ (n + 1))
          Module.Finite.right K (divisionField K T (n + 1)) (divisionField K T (n + 2))
        simp only [Units.val_inv_eq_inv_val, Algebra.norm_inv, u.norm_succ n] }

/-- Componentwise formula for inversion in `NormCompatibleTower`. -/
@[simp] theorem inv_val (u : NormCompatibleTower f K T) (n : ℕ) :
    (u⁻¹).val n = (u.val n)⁻¹ := rfl

/-- Commutative group structure on `NormCompatibleTower`. -/
noncomputable instance instCommGroup : CommGroup (NormCompatibleTower f K T) where
  mul_assoc a b c := by apply NormCompatibleTower.ext; funext n; exact mul_assoc _ _ _
  one_mul a := by apply NormCompatibleTower.ext; funext n; exact one_mul _
  mul_one a := by apply NormCompatibleTower.ext; funext n; exact mul_one _
  inv_mul_cancel a := by apply NormCompatibleTower.ext; funext n; exact inv_mul_cancel _
  mul_comm a b := by apply NormCompatibleTower.ext; funext n; exact mul_comm _ _

/-- Embedding of norm-compatible unit towers into norm-compatible integral towers. -/
@[expose] noncomputable def toIntTower :
    NormCompatibleTower f K T →* NormCompatibleIntTower f K T where
  toFun u :=
    { val := fun n ↦ (u.val n : divisionField K T (n + 1))
      mem_integerRing := u.mem_integerRing
      norm_succ := u.norm_succ }
  map_one' := by apply NormCompatibleIntTower.ext; funext n; rfl
  map_mul' u v := by apply NormCompatibleIntTower.ext; funext n; rfl

/-- Componentwise value of `toIntTower u`. -/
@[simp] theorem toIntTower_val (u : NormCompatibleTower f K T) (n : ℕ) :
    (toIntTower u).val n = (u.val n : divisionField K T (n + 1)) := rfl

/-- Extract the unit at level `n + 1` inside `𝒪[divisionField K T (n + 1)]ˣ`. -/
noncomputable def integerUnit (u : NormCompatibleTower f K T) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension (↥(divisionField K T (n + 1))) Ω] :
    𝒪[divisionField K T (n + 1)]ˣ :=
  TauCeti.unitFiltrationZeroEquivIntegerUnits
    ⟨u.val n, (TauCeti.mem_unitFiltration_zero (u.val n)).2 <| by
      have hle1 : valuation (↥(divisionField K T (n + 1)))
          (u.val n : divisionField K T (n + 1)) ≤ 1 :=
        (ValuativeExtension.valuation_algebraMap_le_one_iff
          (A := divisionField K T (n + 1)) (B := Ω)
          (u.val n : divisionField K T (n + 1))).1 <| by
          change valuation Ω ((u.val n : divisionField K T (n + 1)) : Ω) ≤ 1
          rw [u.valuation_eq_one n]
      have hle2 : valuation (↥(divisionField K T (n + 1)))
          ((u.val n)⁻¹ : divisionField K T (n + 1)) ≤ 1 :=
        (ValuativeExtension.valuation_algebraMap_le_one_iff
          (A := divisionField K T (n + 1)) (B := Ω)
          ((u.val n)⁻¹ : divisionField K T (n + 1))).1 <| by
          change valuation Ω (((u.val n)⁻¹ : divisionField K T (n + 1)) : Ω) ≤ 1
          rw [IntermediateField.coe_inv, map_inv₀, u.valuation_eq_one n, inv_one]
      have hle2' : (valuation (↥(divisionField K T (n + 1)))
          (u.val n : divisionField K T (n + 1)))⁻¹ ≤ 1 := by
        simpa [Units.val_inv_eq_inv_val, map_inv₀] using hle2
      have hpos : 0 < valuation (↥(divisionField K T (n + 1)))
          (u.val n : divisionField K T (n + 1)) := by
        simp [zero_lt_iff, Units.ne_zero]
      have hge1 : 1 ≤ valuation (↥(divisionField K T (n + 1)))
          (u.val n : divisionField K T (n + 1)) :=
        (inv_le_one_iff₀.1 hle2').resolve_left (not_le_of_gt hpos)
      exact le_antisymm hle1 hge1⟩

/-- Coercing `u.integerUnit n` to `divisionField K T (n + 1)` recovers `u.val n`. -/
theorem coe_integerUnit (u : NormCompatibleTower f K T) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension (↥(divisionField K T (n + 1))) Ω] :
    ((u.integerUnit n : 𝒪[divisionField K T (n + 1)]) : divisionField K T (n + 1)) =
      (u.val n : divisionField K T (n + 1)) :=
  TauCeti.coe_unitFiltrationZeroEquivIntegerUnits _

private noncomputable def levelOneNormVal (u : NormCompatibleTower f K T) : 𝒪[K]ˣ :=
  withDivisionField K T 1 fun [ValuativeRel _] [TopologicalSpace _] _ _ _ ↦
    have _ : Module.Finite K (divisionField K T 1) := finite_divisionField K T 1
    have _ : ValuativeExtension (↥(divisionField K T 1)) Ω :=
      ValuativeExtension.of_isScalarTower (K := K) (M := divisionField K T 1) (N := Ω)
    TauCeti.unitFiltrationZeroEquivIntegerUnits
      ⟨Units.map (Algebra.norm K : divisionField K T 1 →* K) (u.val 0), by
        rw [TauCeti.mem_unitFiltration_zero]
        let hu := u.integerUnit 0
        have hcoe : (u.val 0 : divisionField K T 1) = (hu : divisionField K T 1) :=
          (u.coe_integerUnit 0).symm
        change valuation K (Algebra.norm K (u.val 0 : divisionField K T 1)) = 1
        rw [hcoe, ← TauCeti.coe_norm_integerRing]
        have hunit : IsUnit (Algebra.norm 𝒪[K] (hu : 𝒪[divisionField K T 1])) := by
          rw [TauCeti.isUnit_norm_integerRing_iff]
          exact hu.isUnit
        exact (Valuation.integer.integers (valuation K)).valuation_unit hunit.unit⟩

private theorem coe_levelOneNormVal (u : NormCompatibleTower f K T) :
    ((levelOneNormVal u : 𝒪[K]ˣ) : K) =
      let _ : Module.Finite K (divisionField K T 1) := finite_divisionField K T 1
      Algebra.norm K (u.val 0 : divisionField K T 1) := by
  dsimp only [levelOneNormVal, withDivisionField]
  rw [TauCeti.coe_unitFiltrationZeroEquivIntegerUnits]
  rfl

/-- The norm `N_{K_1/K}(u_1) ∈ 𝒪[K]ˣ` of the first level of a norm-compatible unit tower. -/
noncomputable def levelOneNorm : NormCompatibleTower f K T →* 𝒪[K]ˣ where
  toFun := levelOneNormVal
  map_one' := Units.ext <| Subtype.ext <| by
    change ((levelOneNormVal (1 : NormCompatibleTower f K T) : 𝒪[K]ˣ) : K) = ((1 : 𝒪[K]ˣ) : K)
    rw [coe_levelOneNormVal]
    exact map_one (Algebra.norm K)
  map_mul' u v := Units.ext <| Subtype.ext <| by
    change ((levelOneNormVal (u * v) : 𝒪[K]ˣ) : K) =
      ((levelOneNormVal u * levelOneNormVal v : 𝒪[K]ˣ) : K)
    rw [Units.val_mul, Subring.coe_mul, coe_levelOneNormVal, coe_levelOneNormVal,
      coe_levelOneNormVal]
    exact map_mul (Algebra.norm K) _ _

/-- Coercing `u.levelOneNorm` to `K` equals `Algebra.norm K (u.val 0)`. -/
theorem coe_levelOneNorm (u : NormCompatibleTower f K T) :
    ((u.levelOneNorm : 𝒪[K]) : K) =
      let _ : Module.Finite K (divisionField K T 1) := finite_divisionField K T 1
      Algebra.norm K (u.val 0 : divisionField K T 1) :=
  coe_levelOneNormVal u

private noncomputable def galoisActTower [Fact p.Prime] (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (u : NormCompatibleTower f K T) : NormCompatibleTower f K T where
  val n :=
    have _ : Normal K (divisionField K T (n + 1)) :=
      (isGalois_divisionField hπ hchar hcard f K T (n + 1)).to_normal
    Units.map (AlgEquiv.restrictNormalHom (divisionField K T (n + 1)) σ :
      divisionField K T (n + 1) →* divisionField K T (n + 1)) (u.val n)
  valuation_eq_one n := by
    have _ : Normal K (divisionField K T (n + 1)) :=
      (isGalois_divisionField hπ hchar hcard f K T (n + 1)).to_normal
    have _ : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := K₀) K
    have hcomm : (((σ.restrictNormal (divisionField K T (n + 1)))
        (u.val n : divisionField K T (n + 1)) : divisionField K T (n + 1)) : Ω) =
        σ ((u.val n : divisionField K T (n + 1)) : Ω) :=
      AlgEquiv.restrictNormal_commutes σ (divisionField K T (n + 1))
        (u.val n : divisionField K T (n + 1))
    change valuation Ω (((AlgEquiv.restrictNormalHom (divisionField K T (n + 1)) σ)
        (u.val n : divisionField K T (n + 1)) : divisionField K T (n + 1)) : Ω) = 1
    rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, hcomm,
      AlgEquiv.valuation_eq σ, u.valuation_eq_one n]
  norm_succ n := by
    intro _
    have _ : Normal K (divisionField K T (n + 1)) :=
      (isGalois_divisionField hπ hchar hcard f K T (n + 1)).to_normal
    have _ : Normal K (divisionField K T (n + 2)) :=
      (isGalois_divisionField hπ hchar hcard f K T (n + 2)).to_normal
    let e₁ := (AlgEquiv.restrictNormalHom (divisionField K T (n + 1)) σ).toRingEquiv
    let e₂ := (AlgEquiv.restrictNormalHom (divisionField K T (n + 2)) σ).toRingEquiv
    have he : RingHom.comp (algebraMap (divisionField K T (n + 1))
        (divisionField K T (n + 2))) (e₁ : divisionField K T (n + 1) →+*
        divisionField K T (n + 1)) =
      RingHom.comp (e₂ : divisionField K T (n + 2) →+* divisionField K T (n + 2))
        (algebraMap (divisionField K T (n + 1)) (divisionField K T (n + 2))) := by
      ext x
      have h1 : ((σ.restrictNormal (divisionField K T (n + 1)) x :
          divisionField K T (n + 1)) : Ω) = σ (x : Ω) :=
        AlgEquiv.restrictNormal_commutes σ (divisionField K T (n + 1)) x
      have h2 : ((σ.restrictNormal (divisionField K T (n + 2))
          (algebraMap (divisionField K T (n + 1)) (divisionField K T (n + 2)) x) :
          divisionField K T (n + 2)) : Ω) = σ (x : Ω) :=
        AlgEquiv.restrictNormal_commutes σ (divisionField K T (n + 2))
          (algebraMap (divisionField K T (n + 1)) (divisionField K T (n + 2)) x)
      exact h1.trans h2.symm
    have hnorm := Algebra.norm_eq_of_equiv_equiv e₁ e₂ he
      (u.val (n + 1) : divisionField K T (n + 2))
    have hnorm' := congrArg e₁ hnorm
    rw [RingEquiv.apply_symm_apply] at hnorm'
    change Algebra.norm (divisionField K T (n + 1))
        (e₂ (u.val (n + 1) : divisionField K T (n + 2))) =
      e₁ (u.val n : divisionField K T (n + 1))
    rw [← hnorm', u.norm_succ n]

private theorem coe_galoisActTower_val [Fact p.Prime] (hπ : Irreducible π)
    (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (u : NormCompatibleTower f K T) (n : ℕ) :
    ((galoisActTower hπ hchar hcard σ u).val n : Ω) =
      σ ((u.val n : divisionField K T (n + 1)) : Ω) := by
  have _ : Normal K (divisionField K T (n + 1)) :=
    (isGalois_divisionField hπ hchar hcard f K T (n + 1)).to_normal
  change (((AlgEquiv.restrictNormalHom (divisionField K T (n + 1)) σ)
      (u.val n : divisionField K T (n + 1)) : divisionField K T (n + 1)) : Ω) = _
  rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
  exact AlgEquiv.restrictNormal_commutes σ (divisionField K T (n + 1))
    (u.val n : divisionField K T (n + 1))

/-- Continuous Galois action of `(Ω ≃ₐ[K] Ω)` on norm-compatible unit towers by componentwise
automorphism restriction `(σ • u)_n = σ|_{K_{n+1}}(u_n)`. -/
noncomputable def galoisAction [Fact p.Prime] (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π] :
    (Ω ≃ₐ[K] Ω) →* MulAut (NormCompatibleTower f K T) where
  toFun σ :=
    { toFun := galoisActTower hπ hchar hcard σ
      invFun := galoisActTower hπ hchar hcard σ⁻¹
      left_inv := fun u ↦ NormCompatibleTower.ext <| funext fun n ↦ Units.ext <| Subtype.ext <| by
        rw [coe_galoisActTower_val, coe_galoisActTower_val]
        simp [AlgEquiv.symm_apply_apply]
      right_inv := fun u ↦ NormCompatibleTower.ext <| funext fun n ↦ Units.ext <| Subtype.ext <| by
        rw [coe_galoisActTower_val, coe_galoisActTower_val]
        simp [AlgEquiv.apply_symm_apply]
      map_mul' := fun u v ↦ NormCompatibleTower.ext <| funext fun n ↦ Units.ext <| Subtype.ext <| by
        simp only [mul_val, Units.val_mul, IntermediateField.coe_mul,
          coe_galoisActTower_val, map_mul] }
  map_one' := by
    ext1 u
    exact NormCompatibleTower.ext <| funext fun n ↦ Units.ext <| Subtype.ext <|
      (coe_galoisActTower_val hπ hchar hcard 1 u n).trans (by simp)
  map_mul' σ τ := by
    ext1 u
    exact NormCompatibleTower.ext <| funext fun n ↦ Units.ext <| Subtype.ext <| by
      simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        coe_galoisActTower_val, AlgEquiv.mul_apply]

/-- Coercing `(galoisAction ... σ u).val n` to `Ω` equals `σ (u.val n)`. -/
theorem coe_galoisAction_val [Fact p.Prime] (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (σ : Ω ≃ₐ[K] Ω) (u : NormCompatibleTower f K T) (n : ℕ) :
    ((galoisAction hπ hchar hcard σ u).val n : Ω) =
      σ ((u.val n : divisionField K T (n + 1)) : Ω) :=
  coe_galoisActTower_val hπ hchar hcard σ u n

end NormCompatibleTower

end NormCompatibleTowers

end PaperLib.LubinTate
