/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.QuadraticForm.FourSquares.HurwitzShell
public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Periodic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.CosetSplitting
/-!
# Concrete Eichler–Brandt Quaternion Orders and Odd-Weight 4D Harmonic Coset Theta Series
Concrete Eichler orders `O_0(N_tr)` at odd `N_tr ≥ 1` in `B_{2,∞}`, finite right-ideal class
sets `Cl(O_0(N_tr))`, norm shells, Brandt–Hecke commutation (`p ∤ 2 N_tr`), 4D quaternionic
spherical harmonics `HarmonicPolySpace`, `Γ₀(level L)` Gauss-sum slash invariance for
`harmonicTheta4`, and the finite mod-`(2 + 2i)` Hurwitz quotient `HurwitzMod2Odd`, proved
strictly under standard Lean axioms.
References: Gross (1999), Miyake (2006), Voight (2021).
-/
public section
noncomputable section
open Complex Filter Function Module Submodule Topology Polynomial
open UpperHalfPlane (atImInfty IsZeroAtImInfty)
open Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti ZLattice
open MeasureTheory (MeasurePreserving volume Measure integral_prod_mul integral_const_mul)
open WithLp (toLp toLp_fst toLp_snd smul_fst smul_snd neg_fst neg_snd zero_fst zero_snd)
open scoped BigOperators ComplexConjugate FourierTransform Manifold MatrixGroups ModularForm
open scoped Pointwise Real RealInnerProductSpace SchwartzMap UpperHalfPlane
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.EndoscopicBrandtOrders
section ConcreteEichlerBrandt
open HurwitzQuaternion (normSq_def normSq_eq_zero_iff normSq_star isUnit_iff_normSq_eq_one
  star_mul_self a_mul b_mul c_mul d_mul a_intCast b_intCast c_intCast d_intCast normShell
  mem_normShell_iff CoordDvd coordDvd_iff_exists_mul card_normShell_of_odd_prime
  card_normShell_filter_coordDvd_mul_star)
private abbrev HQ := HurwitzQuaternion

/-! #### 1a. Mod-`N` Splitting of `HurwitzQuaternion` and Concrete `O_0(N_tr)` -/

/-- **Existence of `-1` as a Sum of Two Squares mod Odd `N`**: `∃ u v : ZMod N, u^2 + v^2 = -1`. -/
theorem exists_sq_add_sq_eq_neg_one_zmod (N : ℕ) (hodd : Odd N) :
    ∃ u v : ZMod N, u ^ 2 + v ^ 2 = -1 := by
  have hpp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
      ∃ u v : ℤ, ((p ^ k : ℕ) : ℤ) ∣ u ^ 2 + v ^ 2 + 1 := by
    have _ : NeZero p := ⟨hp.ne_zero⟩; let _ : Fact p.Prime := ⟨hp⟩
    induction k with
    | zero => exact ⟨0, 0, by simp⟩
    | succ k ih =>
      rcases k with _ | k
      · obtain ⟨u₀, v₀, huv⟩ := ZMod.sq_add_sq p (-1); refine ⟨u₀.val, v₀.val, ?_⟩
        rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        simp only [ZMod.natCast_zmod_val]; linear_combination huv
      · obtain ⟨u, v, m, hm⟩ := ih
        have h2ne : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 <| Nat.le_antisymm
          (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h)) hp.two_le
        have hst {a b : ℤ} (hd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 + 1)
            (hna : ¬ ((p : ℤ) ∣ a)) : ∃ a' : ℤ, ((p ^ (k + 2) : ℕ) : ℤ) ∣ a' ^ 2 + b ^ 2 + 1 := by
          rcases hd with ⟨q, hq⟩; let t : ℤ := ((-(q : ZMod p)) * (2 * (a : ZMod p))⁻¹).val
          have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ hna ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
          obtain ⟨r, hr⟩ : (p : ℤ) ∣ 2 * a * t + q := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [show (t : ZMod p) = (-(q : ZMod p)) * (2 * (a : ZMod p))⁻¹ by simp [t],
              mul_comm (-(q : ZMod p)), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h2ne ha0),
              one_mul, neg_add_cancel]
          exact ⟨a + t * (p ^ (k + 1) : ℕ), r + t ^ 2 * (p ^ k : ℕ), by
            push_cast at hq ⊢; linear_combination hq + (p : ℤ) ^ (k + 1) * hr⟩
        by_cases hu : (p : ℤ) ∣ u
        · have hv : ¬ (p : ℤ) ∣ v := fun hv ↦ hp.ne_one <| Nat.dvd_one.mp <|
            Int.natCast_dvd_natCast.mp <| (dvd_add_right (dvd_add (dvd_pow hu two_ne_zero)
              (dvd_pow hv two_ne_zero))).mp <| (dvd_pow_self (p : ℤ) k.succ_ne_zero).trans
                ⟨m, by push_cast at hm; exact hm⟩
          obtain ⟨v', hv'⟩ := hst (by rw [add_comm (v ^ 2)]; exact ⟨m, hm⟩) hv
          exact ⟨u, v', by rw [add_comm (u ^ 2)]; exact hv'⟩
        · obtain ⟨u', hu'⟩ := hst ⟨m, hm⟩ hu; exact ⟨u', v, hu'⟩
  induction N using Nat.strong_induction_on with | ind n ih =>
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  by_cases hn1 : n = 1; · subst hn1; exact ⟨0, 0, Subsingleton.elim _ _⟩
  set p := n.minFac; have hp : p.Prime := Nat.minFac_prime hn1
  have hp2 : p ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd n))
  set k := n.factorization p; set m := n / p ^ k
  have hm : n = p ^ k * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hm_lt : m < n := hm ▸ lt_mul_of_one_lt_left
    (Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [hm, h0, mul_zero]))
    (one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)).ne')
  obtain ⟨u₁, v₁, h1⟩ := hpp hp hp2 k
  obtain ⟨u₂, v₂, h2⟩ := ih m hm_lt (Nat.odd_mul.mp (hm ▸ hodd)).2
  let e := (ZMod.ringEquivCongr hm).trans
    (ZMod.chineseRemainder (Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp hn0)))
  refine ⟨e.symm ((u₁ : ZMod (p ^ k)), u₂), e.symm ((v₁ : ZMod (p ^ k)), v₂), e.injective ?_⟩
  rw [map_add, map_pow, map_pow, map_neg, map_one, e.apply_symm_apply, e.apply_symm_apply]
  refine Prod.ext ?_ h2
  have hz : ((u₁ : ZMod (p ^ k)) ^ 2 + (v₁ : ZMod (p ^ k)) ^ 2 + 1) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr h1
  change (u₁ : ZMod (p ^ k)) ^ 2 + (v₁ : ZMod (p ^ k)) ^ 2 = -1; linear_combination hz

/-- Canonical pair `(u, v) : ZMod N × ZMod N` satisfying `u^2 + v^2 = -1` for odd `N`. -/
@[expose] def eichlerSplitPair (N : ℕ) (hodd : Odd N) : ZMod N × ZMod N :=
  ((exists_sq_add_sq_eq_neg_one_zmod N hodd).choose,
   (exists_sq_add_sq_eq_neg_one_zmod N hodd).choose_spec.choose)

/-- Explicit `2⁻¹` in `ZMod N` for every odd `N`. -/
@[expose] def halfZMod (N : ℕ) (hodd : Odd N) : ZMod N :=
  have _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
  (((ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hodd)).unit⁻¹ : (ZMod N)ˣ)

theorem eichlerSplitPair_spec (N : ℕ) (hodd : Odd N) :
    (eichlerSplitPair N hodd).1 ^ 2 + (eichlerSplitPair N hodd).2 ^ 2 = -1 :=
  (exists_sq_add_sq_eq_neg_one_zmod N hodd).choose_spec.choose_spec

theorem two_mul_halfZMod (N : ℕ) (hodd : Odd N) : (2 : ZMod N) * halfZMod N hodd = 1 :=
  have _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
  ((ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hodd)).mul_val_inv

theorem four_mul_halfZMod_sq (N : ℕ) (hodd : Odd N) :
    (4 : ZMod N) * halfZMod N hodd ^ 2 = 1 := by
  linear_combination (2 * halfZMod N hodd + 1) * two_mul_halfZMod N hodd

/-- Explicit mod-`N` splitting homomorphism `HurwitzQuaternion →+* M₂(ZMod N)` for odd `N`. -/
@[expose] def hurwitzModMat (N : ℕ) (hodd : Odd N) :
    HurwitzQuaternion →+* Matrix (Fin 2) (Fin 2) (ZMod N) :=
  let u := (eichlerSplitPair N hodd).1; let v := (eichlerSplitPair N hodd).2
  let h := halfZMod N hodd
  let fA (z : HurwitzQuaternion) : ZMod N := 2 * z.a + z.d
  let fB (z : HurwitzQuaternion) : ZMod N := 2 * z.b + z.d
  let fC (z : HurwitzQuaternion) : ZMod N := 2 * z.c + z.d
  let fD (z : HurwitzQuaternion) : ZMod N := z.d
  let toM (z : HurwitzQuaternion) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    h • Matrix.of ![![fA z + fB z * u + fD z * v, fB z * v - fC z - fD z * u],
                    ![fB z * v + fC z - fD z * u, fA z - fB z * u - fD z * v]]
  have h2h : (2 : ZMod N) * h = 1 := two_mul_halfZMod N hodd
  have huv : u ^ 2 + v ^ 2 = -1 := eichlerSplitPair_spec N hodd
  { toFun := toM
    map_one' := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toM, fA, fB, fC, fD, mul_comm h 2, h2h]
    map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [toM, fA, fB, fC, fD]
    map_add' := fun _ _ ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toM, fA, fB, fC, fD] <;> ring
    map_mul' := fun x y ↦ by
      have hA : 2 * fA (x * y) = fA x * fA y - fB x * fB y - fC x * fC y - fD x * fD y := by
        simp [fA, fB, fC, fD, a_mul, d_mul]; ring
      have hB : 2 * fB (x * y) = fA x * fB y + fB x * fA y + fC x * fD y - fD x * fC y := by
        simp [fA, fB, fC, fD, b_mul, d_mul]; ring
      have hC : 2 * fC (x * y) = fA x * fC y - fB x * fD y + fC x * fA y + fD x * fB y := by
        simp [fA, fB, fC, fD, c_mul, d_mul]; ring
      have hD : 2 * fD (x * y) = fA x * fD y + fB x * fC y - fC x * fB y + fD x * fA y := by
        simp [fA, fB, fC, fD, d_mul]; ring
      ext i j; fin_cases i <;> fin_cases j <;> simp only [toM, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two]
      · linear_combination -h ^ 2 * (fB x * fB y + fD x * fD y) * huv + h ^ 2 * hA +
          h ^ 2 * u * hB + h ^ 2 * v * hD - h * (fA (x * y) + fB (x * y) * u + fD (x * y) * v) * h2h
      · linear_combination h ^ 2 * (fB x * fD y - fD x * fB y) * huv + h ^ 2 * v * hB -
          h ^ 2 * hC - h ^ 2 * u * hD - h * (fB (x * y) * v - fC (x * y) - fD (x * y) * u) * h2h
      · linear_combination -h ^ 2 * (fB x * fD y - fD x * fB y) * huv + h ^ 2 * v * hB +
          h ^ 2 * hC - h ^ 2 * u * hD - h * (fB (x * y) * v + fC (x * y) - fD (x * y) * u) * h2h
      · linear_combination -h ^ 2 * (fB x * fB y + fD x * fD y) * huv + h ^ 2 * hA -
          h ^ 2 * u * hB - h ^ 2 * v * hD -
          h * (fA (x * y) - fB (x * y) * u - fD (x * y) * v) * h2h }

theorem det_hurwitzModMat (N : ℕ) (hodd : Odd N) (x : HurwitzQuaternion) :
    (hurwitzModMat N hodd x).det = (x.normSq : ZMod N) := by
  rw [Matrix.det_fin_two, normSq_def]; simp only [hurwitzModMat, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_add, Int.cast_pow, Int.cast_mul]
  linear_combination -halfZMod N hodd ^ 2 * ((2 * (x.b : ZMod N) + x.d) ^ 2 + (x.d : ZMod N) ^ 2) *
      eichlerSplitPair_spec N hodd +
    ((x.a : ZMod N) ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 + x.a * x.d + x.b * x.d + x.c * x.d) *
      four_mul_halfZMod_sq N hodd

theorem hurwitzModMat_surjective (N : ℕ) (hodd : Odd N) :
    Function.Surjective (hurwitzModMat N hodd) := fun M ↦ by
  set u := (eichlerSplitPair N hodd).1; set v := (eichlerSplitPair N hodd).2
  set h := halfZMod N hodd; have _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
  let t1 := h * (M 0 0 - M 1 1); let t2 := h * (M 0 1 + M 1 0); let d0 := u * t2 - v * t1
  let x : HQ := ⟨(h * (M 0 0 + M 1 1) - d0).val, (-(u * t1 + v * t2) - d0).val,
    (h * (M 1 0 - M 0 1) - d0).val, 2 * d0.val⟩
  have hc (z : ZMod N) : ((z.val : ℤ) : ZMod N) = z := by simp
  refine ⟨x, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp only [hurwitzModMat, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, x, Int.cast_mul, Int.cast_ofNat, hc]
  · linear_combination -2 * h ^ 2 * (M 0 0 - M 1 1) * eichlerSplitPair_spec N hodd +
      M 0 0 * four_mul_halfZMod_sq N hodd
  · linear_combination -2 * h ^ 2 * (M 0 1 + M 1 0) * eichlerSplitPair_spec N hodd +
      M 0 1 * four_mul_halfZMod_sq N hodd
  · linear_combination -2 * h ^ 2 * (M 0 1 + M 1 0) * eichlerSplitPair_spec N hodd +
      M 1 0 * four_mul_halfZMod_sq N hodd
  · linear_combination 2 * h ^ 2 * (M 0 0 - M 1 1) * eichlerSplitPair_spec N hodd +
      M 1 1 * four_mul_halfZMod_sq N hodd

/-- Concrete Eichler quaternion order `O_0(N_tr) ⊆ HurwitzQuaternion` of odd level `N_tr`. -/
@[expose] def eichlerOrder (N : ℕ) (hodd : Odd N) : Subring HurwitzQuaternion where
  carrier := {x | hurwitzModMat N hodd x 1 0 = 0}
  one_mem' := by simp [map_one]
  zero_mem' := by simp
  mul_mem' {x y} hx hy := by
    change hurwitzModMat N hodd (x * y) 1 0 = 0
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, zero_mul, mul_zero, add_zero]
  add_mem' {x y} hx hy := by
    change hurwitzModMat N hodd (x + y) 1 0 = 0; rw [map_add, Matrix.add_apply, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change hurwitzModMat N hodd (-x) 1 0 = 0; rw [map_neg, Matrix.neg_apply, hx, neg_zero]

/-- Concrete Eichler order `O_0(N_tr)` embedded in `B_{2,∞} = QuaternionAlgebra ℚ (-1) 0 (-1)`. -/
@[expose] def eichlerOrderRat (N : ℕ) (hodd : Odd N) :
    Subring (QuaternionAlgebra ℚ (-1) 0 (-1)) :=
  (eichlerOrder N hodd).map HurwitzQuaternion.toRatQuaternion

/-- The additive index of `O_0(N_tr)` inside `HurwitzQuaternion` equals `N_tr`. -/
theorem eichlerOrder_additive_index (N : ℕ) (hodd : Odd N) :
    (eichlerOrder N hodd).toAddSubgroup.index = N := by
  let f : HQ →+ ZMod N := ⟨⟨fun x ↦ hurwitzModMat N hodd x 1 0, by simp⟩, fun x y ↦ by
    change hurwitzModMat N hodd (x + y) 1 0 = _; rw [map_add, Matrix.add_apply]⟩
  have hs : Function.Surjective f := fun c ↦ by
    obtain ⟨x, hx⟩ := hurwitzModMat_surjective N hodd (Matrix.of ![![0, 0], ![c, 0]])
    exact ⟨x, by change hurwitzModMat N hodd x 1 0 = c; rw [hx]; rfl⟩
  rw [show (eichlerOrder N hodd).toAddSubgroup = f.ker from rfl, AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv, Nat.card_zmod]

/-- Upper-triangular Borel subgroup `B_0(N)ˣ ≤ GL₂(ZMod N)`. -/
@[expose] def borelUnits (N : ℕ) : Subgroup (GL (Fin 2) (ZMod N)) where
  carrier := {M | M.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, zero_mul, mul_zero, add_zero]
  inv_mem' {A} hA := by
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ M 1 0) A.inv_val
    have hd := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, mul_zero, add_zero] at hm
    rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hd
    exact (isUnit_of_mul_isUnit_left hd).mul_left_eq_zero.mp (by simpa [mul_comm] using hm)

/-- Finite coset space `GL₂(ZMod N) / B_0(N)ˣ` parametrizing right `O_0(N)`-ideals. -/
abbrev EichlerRightCoset (N : ℕ) := GL (Fin 2) (ZMod N) ⧸ borelUnits N

/-- Group homomorphism `HurwitzQuaternionˣ →* GL₂(ZMod N)` induced by `hurwitzModMat`. -/
@[expose] def hurwitzUnitsModGL (N : ℕ) (hodd : Odd N) :
    HurwitzQuaternionˣ →* GL (Fin 2) (ZMod N) := Units.map (hurwitzModMat N hodd).toMonoidHom

/-- Left action of `HurwitzQuaternionˣ` on `EichlerRightCoset N`. -/
@[expose, instance_reducible] def hurwitzUnitsActionRightCoset (N : ℕ) (hodd : Odd N) :
    MulAction HurwitzQuaternionˣ (EichlerRightCoset N) :=
  MulAction.compHom (EichlerRightCoset N) (hurwitzUnitsModGL N hodd)

/-- Finite right-ideal class set `Cl(O_0(N)) = Hurwitzˣ \ GL₂(ZMod N) / B_0(N)ˣ`. -/
abbrev EichlerClassSet (N : ℕ) (hodd : Odd N) :=
  @Quotient (EichlerRightCoset N) (@MulAction.orbitRel HurwitzQuaternionˣ _ _
    (hurwitzUnitsActionRightCoset N hodd))

/-- Canonical projection `GL₂(ZMod N) → EichlerClassSet N hodd`. -/
@[expose] def mkEichlerClass (N : ℕ) (hodd : Odd N) (g : GL (Fin 2) (ZMod N)) :
    EichlerClassSet N hodd :=
  @Quotient.mk' _ (@MulAction.orbitRel HurwitzQuaternionˣ _ _
    (hurwitzUnitsActionRightCoset N hodd)) (g : EichlerRightCoset N)

/-- Canonical `GL₂(ZMod N)` representative of a class in `Cl(O_0(N))`. -/
@[expose] def eichlerClassRep (N : ℕ) (hodd : Odd N) (c : EichlerClassSet N hodd) :
    GL (Fin 2) (ZMod N) :=
  Quotient.out (@Quotient.out _ (@MulAction.orbitRel HurwitzQuaternionˣ _ _
    (hurwitzUnitsActionRightCoset N hodd)) c)

/-- Finiteness and nonemptiness of `Cl(O_0(N_tr))` for every odd `N_tr`. -/
theorem finite_and_nonempty_eichlerClassSet (N : ℕ) (hodd : Odd N) :
    Finite (EichlerClassSet N hodd) ∧ Nonempty (EichlerClassSet N hodd) :=
  have _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
  ⟨Quotient.finite _, ⟨mkEichlerClass N hodd 1⟩⟩

/-! #### 1b. Hurwitz Prime Factorizations and Brandt-Matrix Hecke Commutation -/
private lemma hurwitz_intCast_mul_comm (z : ℤ) (x : HQ) : (z : HQ) * x = x * (z : HQ) := by
  ext <;> simp <;> ring

theorem hurwitz_mul_left_cancel {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : a * x = a * y) : x = y := by
  have h1 := congrArg (star a * ·) h; rw [← mul_assoc, ← mul_assoc, star_mul_self] at h1
  have han : a.normSq ≠ 0 := fun h0 ↦ ha (normSq_eq_zero_iff.mp h0)
  exact HurwitzQuaternion.ext
    (mul_left_cancel₀ han (by simpa using congrArg HurwitzQuaternion.a h1))
    (mul_left_cancel₀ han (by simpa using congrArg HurwitzQuaternion.b h1))
    (mul_left_cancel₀ han (by simpa using congrArg HurwitzQuaternion.c h1))
    (mul_left_cancel₀ han (by simpa using congrArg HurwitzQuaternion.d h1))

theorem unit_normSq_eq_one (u : HurwitzQuaternionˣ) : (u : HurwitzQuaternion).normSq = 1 :=
  (isUnit_iff_normSq_eq_one _).mp u.isUnit

/-- **Exact Hurwitz Prime Factorization Multiplicity**: `24 * (p + 1)` if `p ∣ γ`, else `24`. -/
theorem card_hurwitz_prime_factorizations {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {γ : HurwitzQuaternion} (hγ : γ.normSq = (p * n : ℕ)) :
    ((normShell p ×ˢ normShell n).filter (fun ab ↦ ab.1 * ab.2 = γ)).card =
      if CoordDvd p γ then 24 * (p + 1) else 24 := by
  have hp_ne : ((p : ℤ) : HQ) ≠ 0 := fun h0 ↦ hp.ne_zero <| Int.ofNat.inj <| by
    have := congrArg HurwitzQuaternion.a h0; rwa [a_intCast, HurwitzQuaternion.a_zero] at this
  have hbij : ((normShell p ×ˢ normShell n).filter (fun ab ↦ ab.1 * ab.2 = γ)).card =
      ((normShell p).filter fun q ↦ CoordDvd p (star γ * star q)).card :=
    Finset.card_bij (fun ab _ ↦ star ab.1) (fun ab hab ↦ by
        rcases Finset.mem_filter.mp hab with ⟨hpr, hm⟩
        have hα := mem_normShell_iff.mp (Finset.mem_product.mp hpr).1
        refine Finset.mem_filter.mpr ⟨mem_normShell_iff.mpr (by simp [hα]),
          coordDvd_iff_exists_mul.mpr ⟨star ab.2, by
            rw [star_star, ← hm, star_mul, mul_assoc, star_mul_self, hα,
              hurwitz_intCast_mul_comm]⟩⟩)
      (fun ab₁ hab₁ ab₂ hab₂ h1 ↦ by
        have hα : ab₁.1 = ab₂.1 := by simpa using congrArg star h1
        have hα0 : ab₁.1 ≠ 0 := fun h0 ↦ hp.ne_zero <| by
          have h := mem_normShell_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab₁).1).1
          rw [h0, HurwitzQuaternion.normSq_zero] at h; exact_mod_cast h.symm
        exact Prod.ext hα (hurwitz_mul_left_cancel hα0 <| by
          rw [(Finset.mem_filter.mp hab₁).2, ← (Finset.mem_filter.mp hab₂).2, hα]))
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqs, hqd⟩; have hqn := mem_normShell_iff.mp hqs
        obtain ⟨y, hy⟩ := coordDvd_iff_exists_mul.mp hqd
        have hmul : star q * star y = γ := hurwitz_mul_left_cancel hp_ne <| by
          have hy' := congrArg star hy
          rw [star_mul, star_mul, star_star, star_star,
            show star ((p : ℤ) : HQ) = ((p : ℤ) : HQ) by ext <;> simp] at hy'
          rw [← mul_assoc, hurwitz_intCast_mul_comm, mul_assoc, hurwitz_intCast_mul_comm, ← hy',
            ← mul_assoc, star_mul_self, hqn]
        have hyn : (star y).normSq = n := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) <| by
          have h := congrArg HurwitzQuaternion.normSq hmul
          rw [HurwitzQuaternion.normSq_mul, normSq_star, hqn, hγ] at h; push_cast at h; linarith
        exact ⟨(star q, star y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_normShell_iff.mpr (by simp [hqn]), mem_normShell_iff.mpr hyn⟩, hmul⟩, star_star q⟩)
  rw [hbij]; split_ifs with hdvd
  · rw [Finset.filter_true_of_mem fun q _ ↦ hdvd.star.mul_right (star q),
      card_normShell_of_odd_prime hp (hp.odd_of_ne_two hp2)]
  · exact card_normShell_filter_coordDvd_mul_star hp ⟨n, by rw [normSq_star, hγ]; push_cast; rfl⟩
      (fun h ↦ hdvd (by simpa using h.star))

/-- **Distinct-Prime Hurwitz Norm-Shell Convolution**: exact multiplicity `24` for `p ≠ q` odd. -/
theorem sum_hurwitzNormShell_mul {M : Type*} [AddCommMonoid M] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hne : p ≠ q) (F : HurwitzQuaternion → M) :
    ∑ α ∈ normShell p, ∑ β ∈ normShell q, F (α * β) = 24 • ∑ γ ∈ normShell (p * q), F γ := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun ab ↦ ab.1 * ab.2)
    (t := normShell (p * q)) (fun ab hab ↦ mem_normShell_iff.mpr <| by
      rw [HurwitzQuaternion.normSq_mul, mem_normShell_iff.mp (Finset.mem_product.mp hab).1,
        mem_normShell_iff.mp (Finset.mem_product.mp hab).2]; push_cast; rfl), Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_; have hγn := mem_normShell_iff.mp hγ
  rw [Finset.sum_congr rfl (fun _ hab ↦ by rw [(Finset.mem_filter.mp hab).2]), Finset.sum_const]
  have hndvd : ¬ CoordDvd p γ := fun hc ↦ by
    obtain ⟨δ, hδ⟩ := coordDvd_iff_exists_mul.mp hc
    rw [hδ, HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast] at hγn
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨δ.normSq.toNat, by
      have h2 : (p : ℤ) * δ.normSq = (q : ℤ) := mul_left_cancel₀
        (Nat.cast_ne_zero.mpr hp.ne_zero) (by push_cast at hγn; linarith)
      zify; rw [Int.toNat_of_nonneg (HurwitzQuaternion.normSq_nonneg δ)]; linarith⟩)
  have h24 := card_hurwitz_prime_factorizations hp hp2 hγn
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd] at h24; rw [h24]

/-- Lifts any `α : HurwitzQuaternion` with `(α.normSq : ZMod N)` a unit to `GL₂(ZMod N)`. -/
@[expose] def hurwitzModGL (N : ℕ) (hodd : Odd N) (α : HurwitzQuaternion)
    (hu : IsUnit (α.normSq : ZMod N)) : GL (Fin 2) (ZMod N) :=
  Matrix.nonsingInvUnit (hurwitzModMat N hodd α) (by rwa [det_hurwitzModMat])

theorem isUnit_normSq_of_mem_normShell {N n : ℕ} (hodd : Odd N) (hcop : Nat.Coprime n N)
    {α : HurwitzQuaternion} (hα : α ∈ normShell n) : IsUnit (α.normSq : ZMod N) := by
  have _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
  rw [mem_normShell_iff.mp hα, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime n N).mpr hcop

/-- Indicator weight for a quaternion transition `g ↦ φ(α) g` landing in class `c₁`. -/
@[expose] def brandtInd (N : ℕ) (hodd : Odd N) (c₁ : EichlerClassSet N hodd)
    (g : GL (Fin 2) (ZMod N)) (α : HurwitzQuaternion) : ℚ :=
  let _ : DecidableEq (EichlerClassSet N hodd) := Classical.decEq _
  let _ : Decidable (IsUnit (α.normSq : ZMod N)) := Classical.propDecidable _
  if hu : IsUnit (α.normSq : ZMod N) then
    if mkEichlerClass N hodd (hurwitzModGL N hodd α hu * g) = c₁ then 1 else 0
  else 0

/-- Concrete Brandt matrix `B(p)` on `Cl(O_0(N))` for `p : ℕ`. -/
@[expose] def brandtMatrix (N : ℕ) (hodd : Odd N) (p : ℕ) :
    Matrix (EichlerClassSet N hodd) (EichlerClassSet N hodd) ℚ :=
  Matrix.of fun c₁ c₂ ↦ (∑ α ∈ normShell p, brandtInd N hodd c₁ (eichlerClassRep N hodd c₂) α) / 24

/-- **Brandt-Matrix Hecke Commutation** on `Cl(O_0(N))` for all primes `p, q ∤ 2 N`. -/
theorem brandtMatrix_mul_comm (N : ℕ) (hodd : Odd N) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcp : Nat.Coprime p (2 * N)) (hcq : Nat.Coprime q (2 * N)) :
    let _ : NeZero N := ⟨by rintro rfl; exact Nat.not_odd_zero hodd⟩
    let _ : Fintype (EichlerClassSet N hodd) := Fintype.ofFinite _
    brandtMatrix N hodd p * brandtMatrix N hodd q =
      brandtMatrix N hodd q * brandtMatrix N hodd p := by
  intro _ _; classical
  by_cases hpq : p = q; · subst hpq; rfl
  have hne2 {r : ℕ} (hcr : Nat.Coprime r (2 * N)) : r ≠ 2 := fun h ↦ by
    subst h; exact Nat.not_even_iff_odd.mpr (Nat.coprime_two_left.mp hcr) ⟨N, by omega⟩
  let S := @MulAction.orbitRel HQˣ _ _ (hurwitzUnitsActionRightCoset N hodd)
  let mk := mkEichlerClass N hodd; let rep := eichlerClassRep N hodd
  let bi := brandtInd N hodd; let gl := hurwitzModGL N hodd
  have hmk_rep (c : EichlerClassSet N hodd) : mk (rep c) = c :=
    (congrArg (@Quotient.mk' _ S) (Quotient.out_eq _)).trans (@Quotient.out_eq _ S c)
  have hbi (c₁ : EichlerClassSet N hodd) (g : GL (Fin 2) (ZMod N)) {α : HQ}
      (hu : IsUnit (α.normSq : ZMod N)) : bi c₁ g α = if mk (gl α hu * g) = c₁ then 1 else 0 := by
    simp only [bi, brandtInd, dite_eq_left_of_eq_true (eq_true hu)]; convert rfl
  have hrep_inv (r : ℕ) (c₁ : EichlerClassSet N hodd) {g₂ g₂' : GL (Fin 2) (ZMod N)}
      (heq : mk g₂ = mk g₂') : ∑ α ∈ normShell r, bi c₁ g₂ α = ∑ α ∈ normShell r, bi c₁ g₂' α := by
    obtain ⟨v, hv⟩ := Quotient.exact heq
    let b : borelUnits N := ⟨g₂⁻¹ * (hurwitzUnitsModGL N hodd v * g₂'), by
      simpa [mul_assoc, hurwitzUnitsActionRightCoset] using
        (borelUnits N).inv_mem (QuotientGroup.eq.mp hv)⟩
    refine Finset.sum_bij (fun α _ ↦ α * (v : HQ)) (fun α hα ↦ mem_normShell_iff.mpr <| by
        rw [HurwitzQuaternion.normSq_mul, mem_normShell_iff.mp hα, unit_normSq_eq_one v, mul_one])
      (fun _ _ _ _ h ↦ by simpa [mul_assoc] using congrArg (· * (v⁻¹ : HQˣ).1) h)
      (fun β hβ ↦ ⟨β * (v⁻¹ : HQˣ).1, mem_normShell_iff.mpr <| by
        rw [HurwitzQuaternion.normSq_mul, mem_normShell_iff.mp hβ, unit_normSq_eq_one v⁻¹, mul_one],
        by simp [mul_assoc]⟩) fun α _ ↦ by
        have hnorm : (α * (v : HQ)).normSq = α.normSq := by
          rw [HurwitzQuaternion.normSq_mul, unit_normSq_eq_one v, mul_one]
        by_cases hu : IsUnit (α.normSq : ZMod N)
        · have huv : IsUnit ((α * v).normSq : ZMod N) := hnorm.symm ▸ hu
          have hgl : gl (α * v) huv * g₂' = gl α hu * g₂ * b.1 := Units.ext <| by
            change hurwitzModMat N hodd (α * v) * g₂'.1 = _
            rw [map_mul, Matrix.mul_assoc, show hurwitzModMat N hodd v * g₂'.1 = g₂.1 * b.1.1 from
              congrArg Units.val (by simp [b] : hurwitzUnitsModGL N hodd v * g₂' = g₂ * b.1)]
            exact (Matrix.mul_assoc _ _ _).symm
          rw [hbi c₁ g₂ hu, hbi c₁ g₂' huv,
            show mk (gl α hu * g₂) = mk (gl (α * v) huv * g₂') from
              hgl ▸ @Quotient.sound _ S _ _ ⟨1, QuotientGroup.eq.mpr (by simp [mul_assoc])⟩]
        · simp only [bi, brandtInd, hnorm, dite_eq_right_of_eq_false (eq_false hu)]
  have hprod (r₁ r₂ : ℕ) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₁2 : r₁ ≠ 2) (hne : r₁ ≠ r₂)
      (hc₁ : Nat.Coprime r₁ N) (hc₂ : Nat.Coprime r₂ N) (c₁ c₂ : EichlerClassSet N hodd) :
      (brandtMatrix N hodd r₁ * brandtMatrix N hodd r₂) c₁ c₂ =
        (∑ γ ∈ normShell (r₁ * r₂), bi c₁ (rep c₂) γ) / 24 := by
    let g₂ := rep c₂; rw [Matrix.mul_apply]
    simp only [brandtMatrix, Matrix.of_apply, div_mul_div_comm, ← Finset.sum_div]
    rw [show ∑ c, (∑ α ∈ normShell r₁, bi c₁ (rep c) α) * (∑ β ∈ normShell r₂, bi c g₂ β) =
        24 * ∑ γ ∈ normShell (r₁ * r₂), bi c₁ g₂ γ by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hstep (β : HQ) (hβ : β ∈ normShell r₂) :
          ∑ c, (∑ α ∈ normShell r₁, bi c₁ (rep c) α) * bi c g₂ β =
            ∑ α ∈ normShell r₁, bi c₁ g₂ (α * β) := by
        have hβu := isUnit_normSq_of_mem_normShell hodd hc₂ hβ
        simp_rw [fun c ↦ hbi c g₂ hβu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [hrep_inv r₁ c₁ (hmk_rep _)]; refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hαu := isUnit_normSq_of_mem_normShell hodd hc₁ hα
        have hαβu : IsUnit ((α * β).normSq : ZMod N) := by
          rw [HurwitzQuaternion.normSq_mul, Int.cast_mul]; exact hαu.mul hβu
        rw [hbi c₁ _ hαu, hbi c₁ g₂ hαβu, show gl (α * β) hαβu * g₂ = gl α hαu * (gl β hβu * g₂)
          from Units.ext (by change hurwitzModMat N hodd (α * β) * g₂.1 = _
                             rw [map_mul, Matrix.mul_assoc]; rfl)]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm,
        sum_hurwitzNormShell_mul hr₁ hr₂ hr₁2 hne (bi c₁ g₂), nsmul_eq_mul,
        Nat.cast_ofNat, Finset.mul_sum]]; ring
  ext c₁ c₂
  rw [hprod p q hp hq (hne2 hcp) hpq (Nat.coprime_mul_iff_right.mp hcp).2
      (Nat.coprime_mul_iff_right.mp hcq).2 c₁ c₂,
    hprod q p hq hp (hne2 hcq) (Ne.symm hpq) (Nat.coprime_mul_iff_right.mp hcq).2
      (Nat.coprime_mul_iff_right.mp hcp).2 c₁ c₂, mul_comm q p]

/-! #### 1c. 4D Quaternionic Spherical Harmonics and 4D Harmonic Coset Theta Series -/
/-- Ambient 4D Euclidean quaternion space `ℂ × ℂ` equipped with the `L²` inner product. -/
abbrev QuatSpace4 := WithLp 2 (ℂ × ℂ)

private abbrev Q4 := QuatSpace4

private lemma q4_ext {p q : Q4} (h1 : p.fst.re = q.fst.re) (h2 : p.fst.im = q.fst.im)
    (h3 : p.snd.re = q.snd.re) (h4 : p.snd.im = q.snd.im) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4))

theorem finrank_quatSpace4 : Module.finrank ℝ QuatSpace4 = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]

/-- Norm-preserving embedding `HurwitzQuaternion → QuatSpace4` (`‖x‖² = normSq`). -/
@[expose] def hurwitzToC2 (x : HurwitzQuaternion) : QuatSpace4 :=
  toLp 2 ((((x.a : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) + (((x.b : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) * I,
          (((x.c : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) + (((x.d : ℝ) / 2 : ℝ) : ℂ) * I)

/-- Lattice-scaled embedding `hurwitzToLat x = √2 • hurwitzToC2 x` (`‖x‖² = 2 normSq`). -/
@[expose] def hurwitzToLat (x : HurwitzQuaternion) : QuatSpace4 := Real.sqrt 2 • hurwitzToC2 x

/-- Quaternion multiplication on `QuatSpace4 = ℂ ⊕ ℂ j`. -/
@[expose] def quatMul4 (p q : QuatSpace4) : QuatSpace4 :=
  toLp 2 (p.fst * q.fst - p.snd * conj q.snd, p.fst * q.snd + p.snd * conj q.fst)

/-- Standard `2 × 2` complex matrix representation of `QuatSpace4`. -/
@[expose] def quatToMat2C (p : QuatSpace4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![p.fst, p.snd], ![-conj p.snd, conj p.fst]]

/-- Vector-valued harmonic monomials `P_m(p)_r = p₁^(m-r) (-conj p₂)^r` on `QuatSpace4`. -/
@[expose] def quatHarmonicVec (m : ℕ) (p : QuatSpace4) : Fin (m + 1) → ℂ :=
  fun r ↦ p.fst ^ (m - r.1) * (-conj p.snd) ^ r.1

/-- Finite-dimensional `ℂ`-space of homogeneous degree-`m` polynomials on `ℂ × ℂ`. -/
@[expose] def HarmonicPolySpace (m : ℕ) : Submodule ℂ (ℂ × ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun r : Fin (m + 1) ↦ fun uv : ℂ × ℂ ↦ uv.1 ^ (m - r.1) * uv.2 ^ r.1)

/-- Evaluation of `P : HarmonicPolySpace m` on `QuatSpace4` via `q ↦ (q.fst, -conj q.snd)`. -/
@[expose] def evalHarmonic {m : ℕ} (P : HarmonicPolySpace m) (q : QuatSpace4) : ℂ :=
  P.1 (q.fst, -conj q.snd)

theorem quatToMat2C_mul (p q : QuatSpace4) :
    quatToMat2C (quatMul4 p q) = quatToMat2C p * quatToMat2C q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat2C, quatMul4, Matrix.mul_apply,
    Fin.sum_univ_two, map_sub, map_add, map_mul] <;> ring

theorem norm_sq_hurwitzToC2 (x : HurwitzQuaternion) : ‖hurwitzToC2 x‖ ^ 2 = (x.normSq : ℝ) := by
  rw [hurwitzToC2, WithLp.prod_norm_sq_eq_of_L2, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, normSq_def]
  simp only [toLp_fst, toLp_snd, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  push_cast; ring

theorem norm_sq_hurwitzToLat (x : HurwitzQuaternion) :
    ‖hurwitzToLat x‖ ^ 2 = 2 * (x.normSq : ℝ) := by
  rw [hurwitzToLat, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (by norm_num), norm_sq_hurwitzToC2]

theorem hurwitzToC2_mul (x y : HurwitzQuaternion) :
    hurwitzToC2 (x * y) = quatMul4 (hurwitzToC2 x) (hurwitzToC2 y) := by
  apply q4_ext <;> simp [hurwitzToC2, quatMul4, a_mul, b_mul, c_mul, d_mul, map_ofNat] <;> ring

@[simp] theorem hurwitzToC2_zero : hurwitzToC2 0 = 0 := by apply q4_ext <;> simp [hurwitzToC2]

theorem hurwitzToC2_add (x y : HurwitzQuaternion) :
    hurwitzToC2 (x + y) = hurwitzToC2 x + hurwitzToC2 y := by
  apply q4_ext <;> simp [hurwitzToC2] <;> ring

theorem hurwitzToC2_neg (x : HurwitzQuaternion) : hurwitzToC2 (-x) = -hurwitzToC2 x := by
  apply q4_ext <;> simp [hurwitzToC2] <;> ring

theorem hurwitzToC2_sub (x y : HurwitzQuaternion) :
    hurwitzToC2 (x - y) = hurwitzToC2 x - hurwitzToC2 y := by
  apply q4_ext <;> simp [hurwitzToC2] <;> ring

theorem hurwitzToC2_one : hurwitzToC2 1 = toLp 2 (1, 0) := by apply q4_ext <;> simp [hurwitzToC2]

theorem hurwitzToC2_natCast_mul (n : ℕ) (x : HurwitzQuaternion) :
    hurwitzToC2 ((n : HurwitzQuaternion) * x) = (n : ℝ) • hurwitzToC2 x := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, hurwitzToC2_zero, zero_smul]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hurwitzToC2_add, ih, Nat.cast_succ, add_smul, one_smul]

theorem hurwitzToC2_fst (x : HurwitzQuaternion) :
    (hurwitzToC2 x).fst =
      (((x.a : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) + (((x.b : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) * I := rfl

theorem hurwitzToC2_snd (x : HurwitzQuaternion) :
    (hurwitzToC2 x).snd =
      (((x.c : ℝ) + (x.d : ℝ) / 2 : ℝ) : ℂ) + (((x.d : ℝ) / 2 : ℝ) : ℂ) * I := rfl

theorem hurwitzToLat_eq (x : HurwitzQuaternion) : hurwitzToLat x = Real.sqrt 2 • hurwitzToC2 x :=
  rfl

theorem quatMul4_fst (p q : QuatSpace4) :
    (quatMul4 p q).fst = p.fst * q.fst - p.snd * conj q.snd := rfl

theorem quatMul4_snd (p q : QuatSpace4) :
    (quatMul4 p q).snd = p.fst * q.snd + p.snd * conj q.fst := rfl

theorem quatMul4_add_left (p₁ p₂ q : QuatSpace4) :
    quatMul4 (p₁ + p₂) q = quatMul4 p₁ q + quatMul4 p₂ q := by
  apply q4_ext <;> simp [quatMul4] <;> ring

theorem quatMul4_smul_left (r : ℝ) (p q : QuatSpace4) :
    quatMul4 (r • p) q = r • quatMul4 p q := by
  apply q4_ext <;> simp [quatMul4, Complex.real_smul] <;> ring

theorem harmonicPoly_coeffs {m : ℕ} (P : HarmonicPolySpace m) :
    ∃ cf : Fin (m + 1) → ℂ,
      P.1 = ∑ r : Fin (m + 1), cf r • fun uv : ℂ × ℂ ↦ uv.1 ^ (m - r.1) * uv.2 ^ r.1 :=
  Submodule.span_induction
    (fun _ ⟨r, hr⟩ ↦ ⟨Pi.single r 1, hr ▸ funext fun _ ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single r (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
        (fun h ↦ absurd (Finset.mem_univ r) h)]; simp⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ ↦ ⟨c₁ + c₂, by
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (add_smul _ _ _).symm⟩)
    (fun a _ _ ⟨c₁, h1⟩ ↦ ⟨a • c₁, by
      rw [h1, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_assoc _ _ _).symm⟩) P.2

theorem harmonicPolySpace_homog {m : ℕ} (P : HarmonicPolySpace m) (t u v : ℂ) :
    P.1 (t * u, t * v) = t ^ m * P.1 (u, v) := by
  obtain ⟨cf, hcf⟩ := harmonicPoly_coeffs P
  rw [hcf]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, mul_pow, show t ^ m = t ^ (m - r.1) * t ^ r.1 by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.2)]]; ring

/-- Pullback linear action of `M ∈ M₂(ℂ)` on `HarmonicPolySpace m`. -/
@[expose] def harmonicPolyAct (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    HarmonicPolySpace m →ₗ[ℂ] HarmonicPolySpace m where
  toFun P := ⟨fun uv ↦ P.1 (M 0 0 * uv.1 + M 0 1 * uv.2, M 1 0 * uv.1 + M 1 1 * uv.2),
    Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ hr ▸ by
        rw [show (fun uv : ℂ × ℂ ↦ (M 0 0 * uv.1 + M 0 1 * uv.2) ^ (m - r.1) *
              (M 1 0 * uv.1 + M 1 1 * uv.2) ^ r.1) =
            ∑ i ∈ Finset.range (m - r.1 + 1), ∑ j ∈ Finset.range (r.1 + 1),
              (M 0 0 ^ i * M 0 1 ^ (m - r.1 - i) * ((m - r.1).choose i : ℂ) *
                (M 1 0 ^ j * M 1 1 ^ (r.1 - j) * (r.1.choose j : ℂ))) •
                (fun uv : ℂ × ℂ ↦ uv.1 ^ (i + j) * uv.2 ^ (m - r.1 - i + (r.1 - j))) from by
          ext ⟨u, v⟩; rw [add_pow, add_pow, Finset.sum_mul]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_pow, pow_add]; ring]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ ?_
        have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        let k : Fin (m + 1) := ⟨m - r.1 - i + (r.1 - j), by omega⟩
        exact Submodule.subset_span ⟨k, funext fun ⟨_, _⟩ ↦ by
          dsimp only; rw [show m - k.1 = i + j by simp only [k]; omega]⟩)
      (HarmonicPolySpace m).zero_mem (fun _ _ _ _ ↦ (HarmonicPolySpace m).add_mem)
      (fun c _ _ ↦ (HarmonicPolySpace m).smul_mem c) P.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Left multiplicative action of `HurwitzQuaternion` on `HarmonicPolySpace m` via `star`. -/
@[expose] def hurwitzPolyAct (m : ℕ) (α : HurwitzQuaternion) :
    HarmonicPolySpace m →ₗ[ℂ] HarmonicPolySpace m :=
  harmonicPolyAct m (quatToMat2C (hurwitzToC2 (star α)))

@[simp] theorem hurwitzPolyAct_one (m : ℕ) (P : HarmonicPolySpace m) : hurwitzPolyAct m 1 P = P :=
  Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
    simp [hurwitzPolyAct, harmonicPolyAct, quatToMat2C, hurwitzToC2_one]

theorem hurwitzPolyAct_neg_one (m : ℕ) (P : HarmonicPolySpace m) :
    hurwitzPolyAct m (-1) P = (-1 : ℂ) ^ m • P := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  have hm1 : hurwitzToC2 (-1 : HQ) = toLp 2 (-1, 0) := by
    rw [hurwitzToC2_neg, hurwitzToC2_one]; apply q4_ext <;> simp
  have hst : star (-1 : HQ) = -1 := by ext <;> simp
  simp only [hurwitzPolyAct, harmonicPolyAct, LinearMap.coe_mk, AddHom.coe_mk, hst, hm1,
    quatToMat2C, toLp_fst, toLp_snd, map_zero, neg_zero, map_neg, map_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul, zero_mul, add_zero, zero_add,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  simpa using harmonicPolySpace_homog P (-1) u v

theorem hurwitzPolyAct_mul (m : ℕ) (α β : HurwitzQuaternion) (P : HarmonicPolySpace m) :
    hurwitzPolyAct m (α * β) P = hurwitzPolyAct m α (hurwitzPolyAct m β P) :=
  Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
    simp only [hurwitzPolyAct, harmonicPolyAct, LinearMap.coe_mk, AddHom.coe_mk, star_mul,
      hurwitzToC2_mul, quatToMat2C_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact congrArg P.1 (Prod.ext (by ring) (by ring))

@[simp] theorem evalHarmonic_zero {m : ℕ} (q : QuatSpace4) :
    evalHarmonic (0 : HarmonicPolySpace m) q = 0 := rfl

@[simp] theorem evalHarmonic_smul {m : ℕ} (a : ℂ) (P : HarmonicPolySpace m) (q : QuatSpace4) :
    evalHarmonic (a • P) q = a * evalHarmonic P q := rfl

theorem evalHarmonic_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HarmonicPolySpace m)
    (q : QuatSpace4) : evalHarmonic (∑ i ∈ s, f i) q = ∑ i ∈ s, evalHarmonic (f i) q := by
  simp only [evalHarmonic, Submodule.coe_sum, Finset.sum_apply]

theorem evalHarmonic_real_smul {m : ℕ} (P : HarmonicPolySpace m) (r : ℝ) (q : QuatSpace4) :
    evalHarmonic P (r • q) = (r : ℂ) ^ m * evalHarmonic P q := by
  simp only [evalHarmonic, smul_fst, smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
    neg_mul_eq_mul_neg, harmonicPolySpace_homog]

theorem evalHarmonic_hurwitzPolyAct_star {m : ℕ} (α : HurwitzQuaternion) (P : HarmonicPolySpace m)
    (q : QuatSpace4) :
    evalHarmonic (hurwitzPolyAct m (star α) P) q = evalHarmonic P (quatMul4 (hurwitzToC2 α) q) := by
  simp only [evalHarmonic, hurwitzPolyAct, harmonicPolyAct, LinearMap.coe_mk, AddHom.coe_mk,
    star_star, quatToMat2C, quatMul4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    toLp_fst, toLp_snd, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact congrArg P.1 (Prod.ext (by ring) (by ring))

theorem quatMul4_assoc (p q r : QuatSpace4) :
    quatMul4 (quatMul4 p q) r = quatMul4 p (quatMul4 q r) := by
  apply q4_ext <;> simp [quatMul4] <;> ring

theorem evalHarmonic_hurwitzPolyAct_unit {m : ℕ} {u : HurwitzQuaternion} (hu : u.normSq = 1)
    (P : HarmonicPolySpace m) (q : QuatSpace4) :
    evalHarmonic (hurwitzPolyAct m u P) (quatMul4 (hurwitzToC2 u) q) = evalHarmonic P q := by
  have hst : star u * u = 1 := by rw [star_mul_self, hu, Int.cast_one]
  rw [← star_star u, evalHarmonic_hurwitzPolyAct_star, star_star, ← quatMul4_assoc,
    ← hurwitzToC2_mul, hst, hurwitzToC2_one, show quatMul4 (toLp 2 (1, 0)) q = q by
      apply q4_ext <;> simp [quatMul4]]

theorem exists_unit_evalHarmonic_ne_zero {m : ℕ} (hm : 1 ≤ m) {P : HarmonicPolySpace m}
    (hP : P ≠ 0) : ∃ q₁ : QuatSpace4, ‖q₁‖ = 1 ∧ evalHarmonic P q₁ ≠ 0 := by
  have ⟨uv, huv⟩ : ∃ uv : ℂ × ℂ, P.1 uv ≠ 0 := by
    by_contra h; push Not at h; exact hP (Subtype.ext (funext h))
  let w : Q4 := toLp 2 (uv.1, -conj uv.2)
  have hw0 : w ≠ 0 := fun h0 ↦ huv <| by
    have h1 : uv.1 = 0 := by simpa [w] using congrArg WithLp.fst h0
    have h2 : uv.2 = 0 := by simpa [w] using congrArg (conj ∘ Neg.neg ∘ WithLp.snd) h0
    rw [show uv = (0 * 0, 0 * 0) from Prod.ext (by simp [h1]) (by simp [h2]),
      harmonicPolySpace_homog, zero_pow (by omega), zero_mul]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne'], ?_⟩
  simp only [evalHarmonic, smul_fst, smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
    neg_mul_eq_mul_neg, w, toLp_fst, toLp_snd, map_neg, neg_neg, Complex.conj_conj,
    harmonicPolySpace_homog]
  exact mul_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn.ne'))) huv

/-- Single summand `P_m(w)_r · exp(π i ‖w‖² z)` of the 4D harmonic theta series. -/
abbrev harmonicTheta4Term (m : ℕ) (r : Fin (m + 1)) (w : QuatSpace4) (z : ℂ) : ℂ :=
  quatHarmonicVec m w r * cexp (π * I * (‖w‖ ^ 2 : ℝ) * z)

/-- 4D spherical-harmonic coset theta series of degree `m` and component `r` on `L ⊆ QuatSpace4`. -/
@[expose] def harmonicTheta4 (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4)
    (m : ℕ) (r : Fin (m + 1)) (τ : ℍ) : ℂ :=
  ∑' v : L, quatHarmonicVec m (γ + (v : QuatSpace4)) r *
    cexp (π * I * (‖γ + (v : QuatSpace4)‖ ^ 2 : ℝ) * τ)

private lemma norm_harmonicTheta4Term_le (m : ℕ) (r : Fin (m + 1)) {y : ℝ} (hy : 0 < y) (w : Q4)
    {z : ℂ} (hz : y ≤ z.im) : ‖harmonicTheta4Term m r w z‖ ≤
      (1 + (m.factorial : ℝ) / (π * y / 2) ^ m) * Real.exp (-(π * y / 2) * ‖w‖ ^ 2) := by
  have hle {x : ℂ} (hx : ‖x‖ ^ 2 ≤ ‖w‖ ^ 2) : ‖x‖ ≤ ‖w‖ := by
    nlinarith [norm_nonneg x, norm_nonneg w]
  have hP : ‖quatHarmonicVec m w r‖ ≤ ‖w‖ ^ m := by
    rw [quatHarmonicVec, norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hle <| by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖]) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hle <| by
        rw [norm_neg, Complex.norm_conj, WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖w.fst‖]) _) (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (norm_nonneg _) _)).trans
      (le_of_eq (by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.2)]))
  set c : ℝ := π * y / 2; have hc : 0 < c := by positivity
  have h4 : ‖w‖ ^ m * Real.exp (-c * ‖w‖ ^ 2) ≤ 1 + (m.factorial : ℝ) / c ^ m := by
    rcases le_or_gt ‖w‖ 1 with hr1 | hr1
    · linarith [Real.exp_le_one_iff.mpr (by nlinarith : -c * ‖w‖ ^ 2 ≤ 0),
        mul_le_mul_of_nonneg_right (pow_le_one₀ (n := m) (norm_nonneg w) hr1)
          (Real.exp_pos (-c * ‖w‖ ^ 2)).le,
        div_nonneg (Nat.cast_nonneg m.factorial) (pow_nonneg hc.le m)]
    · have hb := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
        (Real.pow_div_factorial_le_exp (c * ‖w‖ ^ 2) (by positivity) m); rw [mul_pow] at hb
      have h3 : (‖w‖ ^ 2) ^ m * Real.exp (-c * ‖w‖ ^ 2) ≤ (m.factorial : ℝ) / c ^ m := by
        rw [show -c * ‖w‖ ^ 2 = -(c * ‖w‖ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]; linarith
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) (by nlinarith) m)
        (Real.exp_pos _).le).trans (h3.trans (le_add_of_nonneg_left zero_le_one))
  rw [harmonicTheta4Term, norm_mul]
  exact (mul_le_mul hP (Complex.norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hz)
    (norm_nonneg _) (pow_nonneg (norm_nonneg w) m)).trans <| (le_of_eq (by
      rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [c]; ring)).trans
    (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)

theorem summable_norm_harmonicTheta4 (L : Submodule ℤ QuatSpace4) [DiscreteTopology L]
    (γ : QuatSpace4) (m : ℕ) (r : Fin (m + 1)) (τ : ℍ) :
    Summable fun v : L ↦ ‖harmonicTheta4Term m r (γ + (v : QuatSpace4)) τ‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_harmonicTheta4Term_le m r τ.im_pos _ le_rfl)
    ((ZLattice.summable_exp_neg_mul_norm_add_sq L (c := π * τ.im / 2) (by positivity) γ).mul_left _)

theorem mdifferentiable_harmonicTheta4 (L : Submodule ℤ QuatSpace4) [DiscreteTopology L]
    (γ : QuatSpace4) (m : ℕ) (r : Fin (m + 1)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (harmonicTheta4 L γ m r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz; have hz' : 0 < z.im := hz
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  refine (((differentiableOn_tsum_of_summable_norm ((ZLattice.summable_exp_neg_mul_norm_add_sq L
      (c := π * (z.im / 2) / 2) (by positivity) γ).mul_left _)
    (fun _ ↦ ((differentiable_id.const_mul _).cexp.const_mul _).differentiableOn) hU
    fun v _ hw ↦ norm_harmonicTheta4Term_le m r (half_pos hz') (γ + (v : Q4)) (le_of_lt hw))
    z (half_lt_self hz')).differentiableAt (hU.mem_nhds (half_lt_self hz'))).congr_of_eventuallyEq
    (by filter_upwards [hU.mem_nhds (half_lt_self hz')] with w hw
        simp [harmonicTheta4, UpperHalfPlane.ofComplex_apply_of_im_pos
          (lt_trans (half_pos hz') hw)]) |>.differentiableWithinAt

private lemma fourier_quatHarmonic_mul_gaussian {b : ℂ} (hb : 0 < b.re) (m : ℕ) (r : Fin (m + 1))
    (ξ : Q4) : 𝓕 (fun p : Q4 ↦ quatHarmonicVec m p r * cexp (-b * (‖p‖ ^ 2 : ℝ))) ξ =
      (π / b) ^ (m + 2) * (-I) ^ m * quatHarmonicVec m ξ r * cexp (-π ^ 2 * (‖ξ‖ ^ 2 : ℝ) / b) := by
  have hexp (x : ℝ) : (Real.fourierChar (-x) : ℂ) = cexp (-2 * π * I * x) := by
    rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  have hneg (z : ℂ) : (-conj z) ^ r.1 = (-1 : ℂ) ^ r.1 * conj z ^ r.1 := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ℂ × ℂ)) volume volume :=
    WithLp.volume_preserving_toLp (U := ℂ) (V := ℂ)
  rw [Real.fourier_eq]; simp_rw [Circle.smul_def, smul_eq_mul, hexp]
  rw [← hmp.integral_comp' (g := fun p : Q4 ↦
    cexp (-2 * π * I * (⟪p, ξ⟫ : ℂ)) * (quatHarmonicVec m p r * cexp (-b * (‖p‖ ^ 2 : ℝ))))]
  let f₁ (z₁ : ℂ) := cexp (-2 * π * I * (⟪z₁, ξ.fst⟫ : ℂ)) * (z₁ ^ (m - r.1) * cexp (-b * ‖z₁‖ ^ 2))
  let f₂ (z₂ : ℂ) := (-1 : ℂ) ^ r.1 *
    (cexp (-2 * π * I * (⟪z₂, ξ.snd⟫ : ℂ)) * (conj z₂ ^ r.1 * cexp (-b * ‖z₂‖ ^ 2)))
  have hsp : (fun pq : ℂ × ℂ ↦ cexp (-2 * π * I * (⟪toLp 2 pq, ξ⟫ : ℂ)) *
      (quatHarmonicVec m (toLp 2 pq) r * cexp (-b * (‖toLp 2 pq‖ ^ 2 : ℝ)))) =
      fun pq ↦ f₁ pq.1 * f₂ pq.2 := funext fun ⟨z₁, z₂⟩ ↦ by
    dsimp only [f₁, f₂]; rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2, quatHarmonicVec]
    simp only [toLp_fst, toLp_snd, Complex.ofReal_add, Complex.ofReal_pow, mul_add, Complex.exp_add,
      hneg, show ξ.ofLp.1 = ξ.fst from rfl, show ξ.ofLp.2 = ξ.snd from rfl]; ring
  change ∫ pq : ℂ × ℂ, cexp (-2 * π * I * (⟪toLp 2 pq, ξ⟫ : ℂ)) *
    (quatHarmonicVec m (toLp 2 pq) r * cexp (-b * (‖toLp 2 pq‖ ^ 2 : ℝ))) = _
  rw [hsp, Measure.volume_eq_prod, integral_prod_mul (f := f₁) (g := f₂)]
  dsimp only [f₁, f₂]; rw [integral_const_mul]
  have h1 := TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq hb (m - r.1) ξ.fst
  have h2 := TauCeti.fourier_conj_pow_mul_cexp_neg_mul_norm_sq hb r.1 ξ.snd
  rw [Real.fourier_eq] at h1 h2; simp_rw [Circle.smul_def, smul_eq_mul, hexp] at h1 h2
  rw [h1, h2, WithLp.prod_norm_sq_eq_of_L2, quatHarmonicVec, hneg,
    show (-I : ℂ) ^ m = (-I) ^ (m - r.1) * (-I) ^ r.1 by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.2)],
    show ((π : ℂ) / b) ^ (m + 2) = ((π : ℂ) / b) ^ (m - r.1 + 1) * ((π : ℂ) / b) ^ (r.1 + 1) by
      rw [← pow_add, show m - r.1 + 1 + (r.1 + 1) = m + 2 by omega],
    show -π ^ 2 * ((‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 : ℝ) : ℂ) / b =
      (-π ^ 2 * ‖ξ.fst‖ ^ 2 / b) + (-π ^ 2 * ‖ξ.snd‖ ^ 2 / b) by push_cast; ring,
    Complex.exp_add]; ring

/-- **4D Harmonic Poisson Inversion** for odd degree `2 * e₀ + 1` (weight `2 * e₀ + 3`). -/
theorem harmonicTheta4_S_smul (L : Submodule ℤ QuatSpace4) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : QuatSpace4) (e₀ : ℕ) (r : Fin (2 * e₀ + 2)) (τ : ℍ) :
    harmonicTheta4 L v (2 * e₀ + 1) r (ModularGroup.S • τ) =
      (covolume L : ℂ)⁻¹ * (τ : ℂ) ^ (2 * e₀ + 3) *
        ∑' m : dual L, cexp (2 * π * I * ⟪v, (m : QuatSpace4)⟫) *
          quatHarmonicVec (2 * e₀ + 1) (m : QuatSpace4) r *
          cexp (π * I * (‖(m : QuatSpace4)‖ ^ 2 : ℝ) * τ) := by
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by rw [← hσ, UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  have htg : (fun p : Q4 ↦ quatHarmonicVec (2 * e₀ + 1) p r).HasTemperateGrowth := by
    let toP := (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
    exact (((ContinuousLinearMap.fst ℝ ℂ ℂ).comp toP).hasTemperateGrowth.pow _).mul <|
      ((-Complex.conjCLE.toContinuousLinearMap).comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp toP)).hasTemperateGrowth.pow _
  let Φ : 𝓢(Q4, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun p : Q4 ↦ quatHarmonicVec (2 * e₀ + 1) p r)
    (SchwartzMap.gaussian hb)
  have hΦ (p : Q4) : (Φ : Q4 → ℂ) p = quatHarmonicVec (2 * e₀ + 1) p r *
      cexp (-(-(π * I * (σ : ℂ))) * (‖p‖ ^ 2 : ℝ)) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.gaussian_apply, smul_eq_mul]
    simp [Complex.ofReal_pow]
  have hF (m : Q4) : 𝓕 (Φ : Q4 → ℂ) m = (τ : ℂ) ^ (2 * e₀ + 3) *
      harmonicTheta4Term (2 * e₀ + 1) r m τ := by
    rw [show (Φ : Q4 → ℂ) = _ from funext hΦ, fourier_quatHarmonic_mul_gaussian hb (2 * e₀ + 1) r m]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden : -(π * I * (σ : ℂ)) = π * I / (τ : ℂ) := by rw [hστ]; ring
    rw [show (π : ℂ) / (-(π * I * (σ : ℂ))) = -I * (τ : ℂ) by
        rw [hden, div_div_eq_mul_div, mul_div_mul_left _ _ hpi, div_eq_mul_inv, inv_I]; ring,
      show -(π : ℂ) ^ 2 * (‖m‖ ^ 2 : ℝ) / (-(π * I * (σ : ℂ))) = π * I * (‖m‖ ^ 2 : ℝ) * τ by
        rw [hden, div_div_eq_mul_div, div_eq_iff (mul_ne_zero hpi I_ne_zero)]
        linear_combination -(π : ℂ) ^ 2 * (‖m‖ ^ 2 : ℝ) * (τ : ℂ) * I_sq,
      mul_pow, harmonicTheta4Term]
    linear_combination (τ : ℂ) ^ (2 * e₀ + 3) * harmonicTheta4Term (2 * e₀ + 1) r m τ *
      (by rw [← pow_add, show 2 * e₀ + 3 + (2 * e₀ + 1) = 4 * (e₀ + 1) by omega, pow_mul,
            show (-I) ^ 4 = (1 : ℂ) by linear_combination ((-I) ^ 2 - 1) * I_sq, one_pow] :
        (-I) ^ (2 * e₀ + 3) * (-I) ^ (2 * e₀ + 1) = (1 : ℂ))
  rw [show harmonicTheta4 L v (2 * e₀ + 1) r σ = ∑' ℓ : L, (Φ : Q4 → ℂ) (v + ℓ) from
      tsum_congr fun ℓ ↦ by rw [hΦ, neg_neg]; congr 2; push_cast; ring,
    SchwartzMap.tsum_eq_tsum_dual_fourier, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [hF]; ring

private lemma harmonicTheta4_neg_odd (L : Submodule ℤ Q4) (γ : Q4) (e₀ : ℕ) (r : Fin (2 * e₀ + 2)) :
    harmonicTheta4 L (-γ) (2 * e₀ + 1) r = -harmonicTheta4 L γ (2 * e₀ + 1) r := by
  ext τ; rw [Pi.neg_apply, harmonicTheta4, harmonicTheta4, ← (Equiv.neg L).tsum_eq, ← tsum_neg]
  refine tsum_congr fun v ↦ ?_
  rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, norm_neg, quatHarmonicVec, quatHarmonicVec]
  simp only [neg_fst, neg_snd, map_neg, neg_neg, neg_eq_neg_one_mul (γ + v).fst, mul_pow]
  rw [show conj (γ + (v : Q4)).snd = (-1 : ℂ) * (-conj (γ + (v : Q4)).snd) by ring, mul_pow]
  linear_combination (γ + (v : Q4)).fst ^ (2 * e₀ + 1 - r.1) * (-conj (γ + (v : Q4)).snd) ^ r.1 *
    cexp (π * I * (‖γ + (v : Q4)‖ ^ 2 : ℝ) * τ) * (by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact Odd.neg_one_pow ⟨e₀, by omega⟩ :
      (-1 : ℂ) ^ (2 * e₀ + 1 - r.1) * (-1 : ℂ) ^ r.1 = -1)

private lemma harmonicTheta4_smul (L : Submodule ℤ Q4) {c : ℝ} (hc : c ≠ 0) (γ : Q4) (m : ℕ)
    (r : Fin (m + 1)) (τ : ℍ) : harmonicTheta4 (c • L) (c • γ) m r τ = (c : ℂ) ^ m *
      harmonicTheta4 L γ m r ((⟨c ^ 2, sq_pos_of_ne_zero hc⟩ : {r : ℝ // 0 < r}) • τ) := by
  let f := DistribSMul.toLinearMap ℤ Q4 c
  let e := Submodule.equivMapOfInjective f (smul_right_injective Q4 hc) L
  rw [Submodule.pointwise_smul_def, harmonicTheta4, harmonicTheta4, ← tsum_mul_left,
    ← e.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  rw [show ((e.toEquiv v : _) : Q4) = c • (v : Q4) from
      Submodule.coe_equivMapOfInjective_apply f (smul_right_injective Q4 hc) L v,
    ← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul, show quatHarmonicVec m (c • (γ + (v : Q4))) r =
      (c : ℂ) ^ m * quatHarmonicVec m (γ + (v : Q4)) r by
    simp only [quatHarmonicVec, smul_fst, smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_pow, neg_mul_eq_mul_neg]
    rw [show (c : ℂ) ^ m = (c : ℂ) ^ (m - r.1) * (c : ℂ) ^ r.1 by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.2)]]; ring, mul_assoc]
  congr 3; push_cast; ring

private lemma tsum_harmonicTheta4Term_fiber (L : Submodule ℤ Q4) {M : Submodule ℤ Q4} (hML : M ≤ L)
    (γ : Q4) (m : ℕ) (r : Fin (m + 1)) (y : L ⧸ M.submoduleOf L) (τ : ℍ) :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set L), harmonicTheta4Term m r (γ + ((b : L) : Q4)) τ =
      harmonicTheta4 M (γ + (Quotient.out y : L)) m r τ := by
  let f := (M.submoduleOf L).mkQ.toAddMonoidHom
  let e : M ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set L) :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp [f])).trans
        ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq (by ext; simp [f])))
  rw [harmonicTheta4, ← e.tsum_eq]; exact tsum_congr fun v ↦ by
    rw [show ((e v : L) : Q4) = ((Quotient.out y : L) : Q4) + v by
      simp [e, AddMonoidHom.fiberEquivKer_symm_apply]; rfl, add_assoc]

theorem harmonicTheta4_vadd_eq_mul (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4) (m : ℕ)
    (r : Fin (m + 1)) {t : ℝ} (h : ∀ v ∈ L, ∃ j : ℤ, (‖γ + v‖ ^ 2 - ‖γ‖ ^ 2) * t = 2 * j)
    (τ : ℍ) : harmonicTheta4 L γ m r (t +ᵥ τ) =
      cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) * harmonicTheta4 L γ m r τ := by
  rw [harmonicTheta4, harmonicTheta4, ← tsum_mul_left]; refine tsum_congr fun v ↦ ?_
  obtain ⟨j, hj⟩ := h v v.2
  rw [UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add,
    show cexp (π * I * (‖γ + (v : Q4)‖ ^ 2 : ℝ) * t) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) from
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨j, by
        linear_combination π * I * (by rw [← sub_mul]; exact_mod_cast hj :
          ((‖γ + (v : Q4)‖ ^ 2 : ℝ) : ℂ) * t - ((‖γ‖ ^ 2 : ℝ) : ℂ) * t = 2 * j)⟩]; ring

theorem tendsto_sum_zero {ι : Type*} {l : Filter ℍ} (s : Finset ι) {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun τ ↦ ∑ i ∈ s, f i τ) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa only [add_zero] using
      (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Cusp Vanishing at All Rational Cusps** for `harmonicTheta4` of odd degree `2 * e₀ + 1`. -/
theorem isZeroAt_harmonicTheta4 {L : Submodule ℤ QuatSpace4} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsEven L) {γ : QuatSpace4} (hγ : γ ∈ dual L) (e₀ : ℕ) (r : Fin (2 * e₀ + 2))
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt (harmonicTheta4 L γ (2 * e₀ + 1) r) ((2 * e₀ + 3 : ℕ) : ℤ) := by
  classical
  let _ := hL.isIntegral.finite_discriminantGroup; let _ := Fintype.ofFinite (DiscriminantGroup L)
  let Θ (v : Q4) := harmonicTheta4 L v (2 * e₀ + 1) r
  have hinf (γ' : Q4) : IsZeroAtImInfty (Θ γ') := by
    change Tendsto (Θ γ') atImInfty (𝓝 0); rw [← (tsum_zero : (∑' _v : L, (0 : ℂ)) = 0)]
    refine tendsto_tsum_of_dominated_convergence
      ((ZLattice.summable_exp_neg_mul_norm_add_sq L (c := π * 1 / 2) (by positivity) γ').mul_left _)
      (fun v ↦ ?_) <| by
        filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | (1 : ℝ) ≤ τ.im}).mpr
          ⟨1, fun _ h ↦ h⟩] with τ hτ v
        exact norm_harmonicTheta4Term_le (2 * e₀ + 1) r one_pos _ hτ
    by_cases hv : γ' + (v : Q4) = 0
    · simp only [hv, quatHarmonicVec, zero_fst, zero_snd, map_zero, neg_zero]
      by_cases hr0 : r.1 = 0 <;> simp [hr0]
    · rw [tendsto_zero_iff_norm_tendsto_zero, show (fun τ : ℍ ↦ ‖harmonicTheta4Term (2 * e₀ + 1) r
          (γ' + v) τ‖) = fun τ : ℍ ↦ ‖quatHarmonicVec (2 * e₀ + 1) (γ' + v) r‖ *
            Real.exp (-(π * ‖γ' + (v : Q4)‖ ^ 2) * τ.im) from funext fun τ ↦ by
          rw [harmonicTheta4Term, norm_mul, Complex.norm_exp_pi_mul_I_mul_ofReal_mul,
            UpperHalfPlane.coe_im], show (0 : ℝ) = _ * 0 by ring]
      exact tendsto_const_nhds.mul <| Real.tendsto_exp_atBot.comp <|
        (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
          (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
  suffices h : ∀ (A : SL(2, ℤ)) (γ' : dual L), IsZeroAtImInfty (Θ γ' ∣[((2 * e₀ + 3 : ℕ) : ℤ)] A)
      by rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]; exact fun A _ ↦ h A ⟨γ, hγ⟩
  intro A; induction A using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc0 _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc0 hd]; exact fun γ' ↦ by simpa using hinf _
  | hS B ih =>
    change SL(2, ℤ) at B; intro γ'
    let χd := hL.isIntegral.discriminantPairingChar (Submodule.Quotient.mk γ')
    have hS : Θ γ' ∣[((2 * e₀ + 3 : ℕ) : ℤ)] ModularGroup.S = (covolume L : ℂ)⁻¹ •
        ∑ δ : DiscriminantGroup L, χd δ • Θ (Quotient.out δ : dual L) := by
      ext τ; rw [ModularForm.SL_slash_apply, show Θ γ' (ModularGroup.S • τ) = _ from
          harmonicTheta4_S_smul L _ e₀ r τ, ModularGroup.denom_S, _root_.zpow_neg, zpow_natCast]
      have hsd : Summable fun m : dual L ↦ χd (Submodule.Quotient.mk m) *
          quatHarmonicVec (2 * e₀ + 1) (m : Q4) r * cexp (π * I * (‖(m : Q4)‖ ^ 2 : ℝ) * τ) :=
        (summable_norm_harmonicTheta4 (dual L) 0 (2 * e₀ + 1) r τ).of_norm_bounded fun m ↦ by
          simp only [harmonicTheta4Term, zero_add, norm_mul, χd,
            hL.isIntegral.norm_discriminantPairingChar, one_mul, le_refl]
      simp_rw [fun m : dual L ↦ (hL.isIntegral.discriminantPairingChar_mk_mk γ' m).symm]
      rw [← (hsd.hasSum.tsum_fiberwise
          (Submodule.Quotient.mk : dual L → DiscriminantGroup L)).tsum_eq, tsum_fintype]
      have hfib (δ : DiscriminantGroup L) : (∑' m : (Submodule.Quotient.mk ⁻¹' {δ} : Set (dual L)),
            χd (Submodule.Quotient.mk (m : dual L)) * quatHarmonicVec (2 * e₀ + 1)
              ((m : dual L) : Q4) r * cexp (π * I * (‖((m : dual L) : Q4)‖ ^ 2 : ℝ) * τ)) =
            χd δ * Θ (Quotient.out δ : dual L) τ := by
        dsimp only [Θ]; rw [← zero_add ((Quotient.out δ : dual L) : Q4),
          ← tsum_harmonicTheta4Term_fiber (dual L) (isIntegral_iff_le_dual.mp hL.isIntegral)
            0 (2 * e₀ + 1) r δ τ, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [congrArg χd m.2, zero_add, harmonicTheta4Term, mul_assoc]
      simp_rw [hfib]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      field_simp [τ.ne_zero]
    change Tendsto (Θ γ' ∣[_] (ModularGroup.S * B)) atImInfty (𝓝 0)
    rw [SlashAction.slash_mul, hS, ModularForm.SL_smul_slash, SlashAction.sum_slash, show
      ((covolume L volume : ℂ)⁻¹ • ∑ δ : DiscriminantGroup L,
        (χd δ • Θ (Quotient.out δ : dual L)) ∣[((2 * e₀ + 3 : ℕ) : ℤ)] B) = fun τ ↦
        (covolume L volume : ℂ)⁻¹ * ∑ δ : DiscriminantGroup L, χd δ * (Θ (Quotient.out δ : dual L)
          ∣[((2 * e₀ + 3 : ℕ) : ℤ)] B) τ from funext fun _ ↦ by
        simp only [Pi.smul_apply, Finset.sum_apply, ModularForm.SL_smul_slash, smul_eq_mul]]
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_sum_zero Finset.univ fun δ _ ↦
      by simpa only [mul_zero] using tendsto_const_nhds.mul (ih (Quotient.out δ)))
  | hT B ih =>
    change SL(2, ℤ) at B; intro γ'
    have hT : Θ γ' ∣[((2 * e₀ + 3 : ℕ) : ℤ)] ModularGroup.T =
        cexp (π * I * (‖(γ' : Q4)‖ ^ 2 : ℝ)) • Θ γ' := by
      ext τ; rw [show (ModularGroup.T : SL(2, ℤ)) = ModularGroup.T ^ (1 : ℤ) by simp,
        TauCeti.ModularForm.slash_T_zpow_apply]
      simpa using harmonicTheta4_vadd_eq_mul L (γ' : Q4) (2 * e₀ + 1) r (t := 1) (fun v hv ↦ by
        obtain ⟨j, hj⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq γ'.2 hv
        exact ⟨j, by rw [mul_one, hj]⟩) τ
    change Tendsto (Θ γ' ∣[_] (ModularGroup.T * B)) atImInfty (𝓝 0)
    rw [SlashAction.slash_mul, hT, ModularForm.SL_smul_slash]
    change Tendsto (fun τ ↦ cexp (π * I * (‖(γ' : Q4)‖ ^ 2 : ℝ)) * _) atImInfty (𝓝 0)
    simpa only [mul_zero] using tendsto_const_nhds.mul (ih γ')

private lemma harmonicTheta4_vadd_eq_sum {L : Submodule ℤ Q4} [DiscreteTopology L]
    (hL : ZLattice.IsEven L) (γ : dual L) (e₀ : ℕ) (r : Fin (2 * e₀ + 2)) (a : ℤ) {c : ℕ}
    [NeZero c] [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (τ : ℍ) :
    harmonicTheta4 L (γ : Q4) (2 * e₀ + 1) r (((a : ℝ) / c) +ᵥ τ) =
      ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
        cexp (2 * π * I * ((a * ‖(γ : Q4)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          gaussTerm L hL a c (a • γ) y *
          harmonicTheta4 ((c : ℝ) • L) ((γ : Q4) + (Quotient.out y : L)) (2 * e₀ + 1) r τ := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hle : (c : ℝ) • L ≤ L := fun _ ⟨v, hv, h⟩ ↦ by
    rw [← h]; change (c : ℝ) • v ∈ L; rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hv c
  rw [harmonicTheta4, ← ((summable_norm_harmonicTheta4 L (γ : Q4) (2 * e₀ + 1) r
    (((a : ℝ) / c) +ᵥ τ)).of_norm.hasSum.tsum_fiberwise
    (Submodule.Quotient.mk : L → L ⧸ ((c : ℝ) • L).submoduleOf L)).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tsum_harmonicTheta4Term_fiber L hle (γ : Q4) (2 * e₀ + 1) r y (((a : ℝ) / c) +ᵥ τ),
    harmonicTheta4_vadd_eq_mul ((c : ℝ) • L) ((γ : Q4) + (Quotient.out y : L)) (2 * e₀ + 1) r
      (t := (a : ℝ) / c) (fun _ ⟨w, hw, h⟩ ↦ by
        obtain ⟨j, hj⟩ := isEven_iff.mp hL w hw; obtain ⟨r', hr'⟩ := mem_dual.mp γ.2 w hw
        obtain ⟨s, hs⟩ := isIntegral_iff.mp hL.isIntegral _ (Quotient.out y).2 w hw
        refine ⟨a * (r' + s + c * j), ?_⟩
        rw [← h]; change (‖(γ : Q4) + (Quotient.out y : L) + (c : ℝ) • w‖ ^ 2 - _) * _ = _
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg c),
          mul_pow, inner_add_left, inner_smul_right, inner_smul_right, hr', hs, hj]
        field_simp [hcR]; push_cast; ring) τ]
  congr 1; generalize hv : Quotient.out y = v
  rw [← Submodule.Quotient.mk_out y, hv, gaussTerm_mk, ← Complex.exp_add]; congr 1
  rw [norm_add_sq_real, show ((a • γ : dual L) : Q4) = (a : ℝ) • (γ : Q4) by
      simp [Int.cast_smul_eq_zsmul], inner_smul_right, real_inner_comm (v : Q4)]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hcR]; ring

/-- **4D Harmonic Coset Splitting Under `Γ₀(level L)`** for weight `2 * e₀ + 3`. -/
theorem harmonicTheta4_slash_eq_gaussSum_smul {L : Submodule ℤ QuatSpace4} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ZLattice.IsEven L) (A : SL(2, ℤ)) {c : ℕ} [NeZero c]
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c) (hN : level L ∣ c)
    (γ : dual L) (e₀ : ℕ) (r : Fin (2 * e₀ + 2)) :
    harmonicTheta4 L (γ : QuatSpace4) (2 * e₀ + 1) r ∣[((2 * e₀ + 3 : ℕ) : ℤ)] A =
      ((-I) ^ 2 * ((c : ℂ) ^ 2)⁻¹ * (covolume L : ℂ)⁻¹ * ZLattice.gaussSum L hL (A 0 0) c *
        cexp (2 * π * I * ((A 0 0 * A 0 1 * ‖(γ : QuatSpace4)‖ ^ 2 / 2 : ℝ) : ℂ))) •
        harmonicTheta4 L (A 0 0 • (γ : QuatSpace4)) (2 * e₀ + 1) r := by
  have hc0 : c ≠ 0 := NeZero.ne c; have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let Θ (M : Submodule ℤ Q4) (v : Q4) := harmonicTheta4 M v (2 * e₀ + 1) r
  let Q := L ⧸ ((c : ℝ) • L).submoduleOf L
  let wy (y : Q) : Q4 := (c : ℝ)⁻¹ • ((γ : Q4) + (Quotient.out y : L))
  ext τ; set σ : ℍ := ((A 1 1 : ℝ) / c) +ᵥ τ with hσ
  set τ' : ℍ := (⟨((c : ℝ) ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_ne_zero hcR)⟩ : {r : ℝ // 0 < r}) •
    (ModularGroup.S • σ) with hτ'
  let e2 : ℝ → ℂ := fun x ↦ cexp (2 * π * I * (x : ℂ))
  let termE : dual L → ℂ := fun m ↦ e2 ((A 0 0 * ‖(γ : Q4)‖ ^ 2 / 2 + ⟪(γ : Q4), (m : Q4)⟫) / c) *
    gaussSumTwisted L hL (A 0 0) c (A 0 0 • γ + m) * e2 (A 1 1 * ‖(m : Q4)‖ ^ 2 / (2 * c)) *
    harmonicTheta4Term (2 * e₀ + 1) r m τ
  have hAτ : A • τ = ((A 0 0 : ℝ) / c) +ᵥ τ' := by
    have hA := congrArg UpperHalfPlane.coe
      (ModularGroup.sq_smul_smul_eq_vadd_S_smul_vadd A (by rw [hc]; exact_mod_cast hc0) τ)
    simp only [hc, Int.cast_natCast, UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd,
      Complex.real_smul] at hA
    rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_vadd, hτ', UpperHalfPlane.coe_pos_real_smul,
      Complex.real_smul]; dsimp only; push_cast at hA ⊢; field_simp; linear_combination hA
  have hclass (v : Q4) : Θ ((c : ℝ) • L) v τ' =
      (c : ℂ) ^ (2 * e₀ + 1) * Θ L ((c : ℝ)⁻¹ • v) (ModularGroup.S • σ) := by
    conv_lhs => rw [← smul_inv_smul₀ hcR v]
    rw [show Θ ((c : ℝ) • L) ((c : ℝ) • (c : ℝ)⁻¹ • v) τ' = _ from harmonicTheta4_smul L hcR ..]
    congr 2; rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_pos_real_smul, hτ',
      UpperHalfPlane.coe_pos_real_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hcR), one_smul]
  have hsum_m (v : Q4) : Summable fun m : dual L ↦
      e2 ⟪v, (m : Q4)⟫ * harmonicTheta4Term (2 * e₀ + 1) r m σ :=
    (summable_norm_harmonicTheta4 (dual L) 0 (2 * e₀ + 1) r σ).of_norm_bounded fun m ↦ by
      simp only [e2, zero_add, norm_mul, Complex.norm_exp]; simp
  have hden : UpperHalfPlane.denom A τ = c * (τ : ℂ) + A 1 1 := by
    rw [ModularGroup.denom_apply, hc]; push_cast; ring
  have hfac : (c : ℂ) ^ (2 * e₀ + 1) * (σ : ℂ) ^ (2 * e₀ + 3) *
      ((c : ℂ) * τ + A 1 1) ^ (-((2 * e₀ + 3 : ℕ) : ℤ)) = ((c : ℂ) ^ 2)⁻¹ := by
    have hden0 : (c : ℂ) * τ + A 1 1 ≠ 0 := hden ▸ UpperHalfPlane.denom_ne_zero A τ
    rw [show (σ : ℂ) = ((c : ℂ) * τ + A 1 1) / c by
        rw [hσ, UpperHalfPlane.coe_vadd]; push_cast; field_simp [hcC]; ring,
      div_pow, _root_.zpow_neg, zpow_natCast, show 2 * e₀ + 3 = (2 * e₀ + 1) + 2 by omega,
      pow_add (c : ℂ)]; field_simp [hcC, hden0]; ring
  have hterm (m : dual L) : termE m = ∑ y : Q, e2 (A 0 0 * ‖(γ : Q4)‖ ^ 2 / (2 * c)) *
      gaussTerm L hL (A 0 0) c (A 0 0 • γ) y *
        (e2 ⟪wy y, (m : Q4)⟫ * harmonicTheta4Term (2 * e₀ + 1) r m σ) := by
    simp only [termE, gaussSumTwisted_def, Finset.mul_sum, Finset.sum_mul, harmonicTheta4Term, wy]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; generalize hv : Quotient.out y = v
    rw [← Submodule.Quotient.mk_out y, hv, gaussTerm_mk, gaussTerm_mk, Submodule.coe_add,
      inner_add_right, hσ, UpperHalfPlane.coe_vadd, inner_smul_left, inner_add_left, conj_trivial]
    dsimp only [e2]
    have h1 (a b d e f : ℂ) : a * b * d * (e * f) = e * (a * b * d * f) := by ring
    have h2 (a b d e f : ℂ) : a * b * (d * (e * f)) = e * (a * b * d * f) := by ring
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    congr 1; simp only [← Complex.exp_add]; congr 1; push_cast; field_simp [hcC]; ring
  have hcollapse : ∑' m : dual L, termE m = (-I) ^ 2 * ZLattice.gaussSum L hL (A 0 0) c *
      e2 (A 0 0 * A 0 1 * ‖(γ : Q4)‖ ^ 2 / 2) * Θ L (A 0 0 • γ) τ := by
    have hdet : A 0 0 * A 1 1 - A 0 1 * c = 1 := by
      have h := A.det_coe; rwa [Matrix.det_fin_two, hc] at h
    have had : A 0 0 * A 1 1 ≡ 1 [ZMOD c] :=
      Int.modEq_iff_dvd.mpr ⟨-A 0 1, by linear_combination -hdet⟩
    have hLd : L ≤ dual L := isIntegral_iff_le_dual.mp hL.isIntegral
    let f : L → dual L := fun ℓ ↦ Submodule.inclusion hLd ℓ - A 0 0 • γ
    have hf : Function.Injective f := fun _ _ h ↦
      Submodule.inclusion_injective hLd (sub_left_injective h)
    have hneg : harmonicTheta4 L (-(A 0 0 • (γ : Q4))) (2 * e₀ + 1) r τ =
        (-I) ^ 2 * Θ L (A 0 0 • γ) τ := by
      rw [harmonicTheta4_neg_odd L _ e₀ r, Pi.neg_apply,
        show (-I : ℂ) ^ 2 = -1 by linear_combination I_sq, neg_one_mul]
    rw [← hf.tsum_eq, show (-I) ^ 2 * ZLattice.gaussSum L hL (A 0 0) c *
        e2 (A 0 0 * A 0 1 * ‖(γ : Q4)‖ ^ 2 / 2) * Θ L (A 0 0 • γ) τ =
        ZLattice.gaussSum L hL (A 0 0) c * e2 (A 0 0 * A 0 1 * ‖(γ : Q4)‖ ^ 2 / 2) *
          harmonicTheta4 L (-(A 0 0 • (γ : Q4))) (2 * e₀ + 1) r τ by rw [hneg]; ring,
      harmonicTheta4, ← tsum_mul_left]
    · refine tsum_congr fun ℓ ↦ ?_; dsimp only [termE, harmonicTheta4Term]
      obtain ⟨i, hi⟩ := mem_dual.mp γ.2 _ ℓ.2; obtain ⟨j, hj⟩ := isEven_iff.mp hL _ ℓ.2
      rw [show A 0 0 • γ + f ℓ = Submodule.inclusion hLd ℓ from add_sub_cancel _ _,
        gaussSumTwisted_eq_of_mem hL had ℓ.2,
        show ((f ℓ : dual L) : Q4) = -(A 0 0 • (γ : Q4)) + ℓ by simp [f, neg_add_eq_sub]]
      simp only [Submodule.coe_inclusion]
      have h1 (a b g d p q : ℂ) : a * (b * g) * d * (p * q) = (g * p * q) * (a * b * d) := by ring
      have h2 (g e p q : ℂ) : g * e * (p * q) = (g * p * q) * e := by ring
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      congr 1; simp only [e2, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(A 0 1 * i + A 0 1 * A 1 1 * j), ?_⟩
      simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_add_sq_real, norm_neg, norm_smul, inner_neg_left,
        inner_smul_left, conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hi, hj]; push_cast; linear_combination (norm := (field_simp; ring))
        (π * I * (A 0 0 * ‖(γ : Q4)‖ ^ 2 - 2 * i - 2 * A 1 1 * j) / c) *
          (by exact_mod_cast hdet : (A 0 0 : ℂ) * A 1 1 - A 0 1 * c = 1)
    · intro m hm; by_contra h; apply Function.mem_support.mp hm; dsimp only [termE]
      rw [gaussSumTwisted_eq_zero hL _ hN fun hmL ↦ h ⟨⟨_, hmL⟩, by ext; simp [f]⟩,
        mul_zero, zero_mul, zero_mul]
  rw [ModularForm.SL_slash_apply, hAτ, harmonicTheta4_vadd_eq_sum hL γ e₀ r (A 0 0) τ',
    hden, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ v, harmonicTheta4 ((c : ℝ) • L) v (2 * e₀ + 1) r τ' =
      (c : ℂ) ^ (2 * e₀ + 1) * Θ L ((c : ℝ)⁻¹ • v) (ModularGroup.S • σ) from hclass,
    show ∀ v, Θ L v (ModularGroup.S • σ) = _ from fun v ↦ harmonicTheta4_S_smul L v e₀ r σ]
  trans ((c : ℂ) ^ (2 * e₀ + 1) * (covolume L : ℂ)⁻¹ * (σ : ℂ) ^ (2 * e₀ + 3) *
      ∑' m : dual L, termE m) * ((c : ℂ) * τ + A 1 1) ^ (-((2 * e₀ + 3 : ℕ) : ℤ))
  · congr 1; rw [tsum_congr hterm, Summable.tsum_finsetSum (f := fun y (m : dual L) ↦
        e2 (A 0 0 * ‖(γ : Q4)‖ ^ 2 / (2 * c)) * gaussTerm L hL (A 0 0) c (A 0 0 • γ) y *
          (e2 ⟪wy y, (m : Q4)⟫ * harmonicTheta4Term (2 * e₀ + 1) r m σ)) fun y _ ↦
      (hsum_m (wy y)).mul_left _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [tsum_mul_left]; simp_rw [wy, harmonicTheta4Term, ← mul_assoc]; ring
  · rw [hcollapse]; linear_combination (covolume L : ℂ)⁻¹ * (-I) ^ 2 * ZLattice.gaussSum L hL
      (A 0 0) c * e2 (A 0 0 * A 0 1 * ‖(γ : Q4)‖ ^ 2 / 2) * Θ L (A 0 0 • γ) τ * hfac

/-- General harmonic-polynomial 4D coset theta series for `P : HarmonicPolySpace m`. -/
@[expose] def harmonicTheta4Poly (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4)
    (m : ℕ) (P : HarmonicPolySpace m) (τ : ℍ) : ℂ :=
  ∑' v : L, evalHarmonic P (γ + (v : QuatSpace4)) *
    cexp (π * I * (‖γ + (v : QuatSpace4)‖ ^ 2 : ℝ) * τ)

theorem harmonicTheta4Poly_apply (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4) (m : ℕ)
    (P : HarmonicPolySpace m) (τ : ℍ) :
    harmonicTheta4Poly L γ m P τ = ∑' v : L, evalHarmonic P (γ + (v : QuatSpace4)) *
      cexp (π * I * (‖γ + (v : QuatSpace4)‖ ^ 2 : ℝ) * τ) := rfl

@[simp] theorem harmonicTheta4Poly_zero (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4) (m : ℕ)
    (τ : ℍ) : harmonicTheta4Poly L γ m 0 τ = 0 := by simp [harmonicTheta4Poly]

theorem harmonicTheta4Poly_smul (L : Submodule ℤ QuatSpace4) (γ : QuatSpace4) (m : ℕ) (a : ℂ)
    (P : HarmonicPolySpace m) :
    harmonicTheta4Poly L γ m (a • P) = a • harmonicTheta4Poly L γ m P := by
  ext τ; rw [Pi.smul_apply, smul_eq_mul, harmonicTheta4Poly, harmonicTheta4Poly, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [evalHarmonic_smul, mul_assoc]

theorem harmonicTheta4Poly_translate (L : Submodule ℤ QuatSpace4) {γ δ : QuatSpace4}
    (hsub : γ - δ ∈ L) (m : ℕ) (P : HarmonicPolySpace m) :
    harmonicTheta4Poly L γ m P = harmonicTheta4Poly L δ m P := by
  ext τ; rw [harmonicTheta4Poly, harmonicTheta4Poly]
  let e : L ≃ L := Equiv.addRight ⟨δ - γ, by simpa [neg_sub] using L.neg_mem hsub⟩
  rw [← e.tsum_eq]; exact tsum_congr fun v ↦ by
    rw [show γ + ((e v : L) : Q4) = δ + (v : Q4) by change γ + ((v : Q4) + (δ - γ)) = _; abel]

theorem summable_harmonicTheta4Poly_term (L : Submodule ℤ QuatSpace4) [DiscreteTopology L]
    (γ : QuatSpace4) (m : ℕ) (P : HarmonicPolySpace m) (τ : ℍ) :
    Summable fun v : L ↦ evalHarmonic P (γ + (v : QuatSpace4)) *
      cexp (π * I * (‖γ + (v : QuatSpace4)‖ ^ 2 : ℝ) * τ) := by
  obtain ⟨cf, hcf⟩ := harmonicPoly_coeffs P
  rw [show (fun v : L ↦ evalHarmonic P (γ + (v : Q4)) *
      cexp (π * I * (‖γ + (v : Q4)‖ ^ 2 : ℝ) * τ)) = fun v : L ↦ ∑ r : Fin (m + 1),
        cf r * harmonicTheta4Term m r (γ + (v : Q4)) τ from funext fun v ↦ by
    rw [evalHarmonic, hcf]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [harmonicTheta4Term, quatHarmonicVec]; ring]
  exact summable_sum fun r _ ↦ ((summable_norm_harmonicTheta4 L γ m r τ).of_norm).mul_left _

theorem harmonicTheta4Poly_eq_sum (L : Submodule ℤ QuatSpace4) [DiscreteTopology L]
    (m : ℕ) (P : HarmonicPolySpace m) : ∃ cf : Fin (m + 1) → ℂ, ∀ γ τ,
      harmonicTheta4Poly L γ m P τ = ∑ r : Fin (m + 1), cf r * harmonicTheta4 L γ m r τ := by
  obtain ⟨cf, hcf⟩ := harmonicPoly_coeffs P; refine ⟨cf, fun γ τ ↦ ?_⟩
  rw [harmonicTheta4Poly, show (fun v : L ↦ evalHarmonic P (γ + (v : Q4)) *
      cexp (π * I * (‖γ + (v : Q4)‖ ^ 2 : ℝ) * τ)) = fun v : L ↦ ∑ r : Fin (m + 1),
        cf r * harmonicTheta4Term m r (γ + (v : Q4)) τ from funext fun v ↦ by
    rw [evalHarmonic, hcf]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [harmonicTheta4Term, quatHarmonicVec]; ring,
    Summable.tsum_finsetSum fun r _ ↦ ((summable_norm_harmonicTheta4 L γ m r τ).of_norm).mul_left _]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_mul_left

/-! #### 1d. Mod-`(2 + 2i)` Hurwitz Quotient `HurwitzMod2Odd` -/
/-- Two-sided ideal `I₂ = (2 + 2i) · HurwitzQuaternion` of index `64` and norm `8`. -/
@[expose] def hurwitzIdeal2 : AddSubgroup HurwitzQuaternion where
  carrier := Set.range fun y : HurwitzQuaternion ↦ (⟨2, 2, 0, 0⟩ : HurwitzQuaternion) * y
  zero_mem' := ⟨0, mul_zero _⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by dsimp only at ha hb ⊢; rw [mul_add, ha, hb]⟩
  neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by dsimp only at ha ⊢; rw [mul_neg, ha]⟩

private lemma hurwitzIdeal2_mul_right {z : HQ} (hz : z ∈ hurwitzIdeal2) (y : HQ) :
    z * y ∈ hurwitzIdeal2 := by rcases hz with ⟨w, rfl⟩; exact ⟨w * y, (mul_assoc _ _ _).symm⟩

/-- `hurwitzIdeal2` is closed under left multiplication by `HurwitzQuaternion`. -/
theorem hurwitzIdeal2_mul_left {z : HurwitzQuaternion} (hz : z ∈ hurwitzIdeal2)
    (y : HurwitzQuaternion) : y * z ∈ hurwitzIdeal2 := by
  rcases hz with ⟨w, rfl⟩
  refine ⟨⟨y.a + y.c + y.d, y.b + y.c + y.d, y.c + y.d, -2 * y.c - y.d⟩ * w, ?_⟩
  dsimp only; rw [← mul_assoc, ← mul_assoc]; congr 1
  ext <;> simp [a_mul, b_mul, c_mul, d_mul] <;> ring

/-- Every multiple `(4 : ℤ) • x` lies in `hurwitzIdeal2`. -/
theorem four_zsmul_mem_hurwitzIdeal2 (x : HurwitzQuaternion) : (4 : ℤ) • x ∈ hurwitzIdeal2 := by
  refine ⟨⟨1, -1, 0, 0⟩ * x, ?_⟩; dsimp only
  rw [← mul_assoc, show (⟨2, 2, 0, 0⟩ : HQ) * ⟨1, -1, 0, 0⟩ = ((4 : ℤ) : HQ) from by
    ext <;> simp only [a_mul, b_mul, c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast] <;>
      norm_num, zsmul_eq_mul]

/-- Coordinate divisibility criterion for membership in `hurwitzIdeal2`. -/
theorem mem_hurwitzIdeal2_of_coords {z : HurwitzQuaternion} (ha : 2 ∣ z.a) (hb : 2 ∣ z.b)
    (hc : 2 ∣ z.c)
    (hd : 4 ∣ z.d) (hs : 4 ∣ z.a + z.b + z.c) : z ∈ hurwitzIdeal2 := by
  rcases ha with ⟨a₁, ha⟩; rcases hb with ⟨b₁, hb⟩; rcases hc with ⟨c₁, hc⟩
  rcases hd with ⟨d₁, hd⟩; rcases hs with ⟨s, hs⟩
  refine ⟨⟨s + d₁, s - a₁, c₁ + d₁, -c₁⟩, ?_⟩
  dsimp only; ext <;> simp only [a_mul, b_mul, c_mul, d_mul] <;> omega

private lemma eight_dvd_normSq_of_mem_hurwitzIdeal2 {z : HQ} (hz : z ∈ hurwitzIdeal2) :
    8 ∣ z.normSq := by
  rcases hz with ⟨y, rfl⟩
  exact ⟨y.normSq, by dsimp only; rw [HurwitzQuaternion.normSq_mul, normSq_def]; norm_num⟩

/-- Adding an element of `hurwitzIdeal2` preserves `normSq` modulo `4`. -/
theorem normSq_add_mod4_of_mem_hurwitzIdeal2 {z : HurwitzQuaternion} (hz : z ∈ hurwitzIdeal2)
    (x : HurwitzQuaternion) :
    (x + z).normSq % 4 = x.normSq % 4 := by
  rcases hz with ⟨y, rfl⟩
  have h4 : 4 ∣ (x + (⟨2, 2, 0, 0⟩ : HQ) * y).normSq - x.normSq :=
    ⟨x.a * y.a - x.a * y.b + x.b * y.a + x.b * y.b + x.b * y.d + x.c * y.c + x.d * y.a +
      x.d * y.c + x.d * y.d + 2 * (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2 + y.a * y.d +
        y.b * y.d + y.c * y.d), by
      rw [normSq_def, normSq_def]; simp only [HurwitzQuaternion.a_add, HurwitzQuaternion.b_add,
        HurwitzQuaternion.c_add, HurwitzQuaternion.d_add, a_mul, b_mul, c_mul, d_mul]; ring⟩
  dsimp only; omega

/-- Finite quotient `HurwitzQuaternion ⧸ hurwitzIdeal2` of cardinality `64`. -/
abbrev HurwitzMod2 := HurwitzQuaternion ⧸ hurwitzIdeal2

/-- Canonical additive quotient projection `HurwitzQuaternion →+ HurwitzMod2`. -/
@[expose] def hurwitzMod2Mk : HurwitzQuaternion →+ HurwitzMod2 := QuotientAddGroup.mk' hurwitzIdeal2

/-- Ring multiplication induced on `HurwitzMod2`. -/
@[expose] def hurwitzMod2Mul : HurwitzMod2 → HurwitzMod2 → HurwitzMod2 :=
  Quotient.lift₂ (fun x y : HurwitzQuaternion ↦ hurwitzMod2Mk (x * y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
    have hx' : -x₁ + x₂ ∈ hurwitzIdeal2 := QuotientAddGroup.leftRel_apply.mp hx
    have hy' : -y₁ + y₂ ∈ hurwitzIdeal2 := QuotientAddGroup.leftRel_apply.mp hy
    rw [show -(x₁ * y₁) + x₂ * y₂ = (-x₁ + x₂) * y₁ + x₂ * (-y₁ + y₂) by
      rw [add_mul, neg_mul, mul_add, mul_neg]; abel]
    exact hurwitzIdeal2.add_mem (hurwitzIdeal2_mul_right hx' y₁) (hurwitzIdeal2_mul_left hy' x₂)

/-- Predicate selecting odd-norm residue classes in `HurwitzMod2`. -/
@[expose] def hurwitzMod2OddPred : HurwitzMod2 → Prop :=
  Quotient.lift (fun x : HurwitzQuaternion ↦ Odd x.normSq) fun x y h ↦ propext <| by
    have hm := normSq_add_mod4_of_mem_hurwitzIdeal2 (QuotientAddGroup.leftRel_apply.mp h) x
    rw [show x + (-x + y) = y by abel] at hm; simp only [Int.odd_iff]; omega

/-- Subtype of the `48` odd-norm classes in `HurwitzMod2`. -/
abbrev HurwitzMod2Odd := {c : HurwitzMod2 // hurwitzMod2OddPred c}

/-- Explicit norm-`7` involution `s = 1 + 2 ω ∈ HurwitzQuaternion` (`s² ≡ 1 mod I₂`). -/
@[expose] def hurwitzInvS : HurwitzQuaternion := ⟨1, 0, 0, 2⟩

private lemma hurwitzInvS_normSq : hurwitzInvS.normSq = 7 := by
  rw [hurwitzInvS, normSq_def]; norm_num

/-- `hurwitzInvS` squares to `1` modulo `hurwitzIdeal2`. -/
theorem hurwitzInvS_sq_sub_one : hurwitzInvS * hurwitzInvS - 1 ∈ hurwitzIdeal2 := by
  refine mem_hurwitzIdeal2_of_coords ?_ ?_ ?_ ?_ ?_ <;>
    simp [hurwitzInvS, a_mul, b_mul, c_mul, d_mul]

/-- Compatibility of `hurwitzMod2Mul` with `hurwitzMod2Mk`. -/
theorem hurwitzMod2Mul_mk (x y : HurwitzQuaternion) :
    hurwitzMod2Mul (hurwitzMod2Mk x) (hurwitzMod2Mk y) = hurwitzMod2Mk (x * y) := rfl

/-- Associativity of `hurwitzMod2Mul`. -/
theorem hurwitzMod2Mul_assoc (a b c : HurwitzMod2) :
    hurwitzMod2Mul (hurwitzMod2Mul a b) c = hurwitzMod2Mul a (hurwitzMod2Mul b c) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  change hurwitzMod2Mk (x * y * z) = hurwitzMod2Mk (x * (y * z)); rw [mul_assoc]

/-- Finiteness of the mod-`I₂` Hurwitz quotient `HurwitzMod2`. -/
theorem finite_hurwitzMod2 : Finite HurwitzMod2 := by
  refine Finite.of_surjective (fun t : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 ↦
      hurwitzMod2Mk ⟨t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val⟩) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  refine ⟨((x.a : ZMod 4), (x.b : ZMod 4), (x.c : ZMod 4), (x.d : ZMod 4)), ?_⟩
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
  have hd (z : ℤ) : ((4 : ℕ) : ℤ) ∣ -((z : ZMod 4).val : ℤ) + z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  rcases hd x.a with ⟨qa, ha⟩; rcases hd x.b with ⟨qb, hb⟩
  rcases hd x.c with ⟨qc, hc⟩; rcases hd x.d with ⟨qd, hd'⟩
  have heq : -(⟨(x.a : ZMod 4).val, (x.b : ZMod 4).val, (x.c : ZMod 4).val, (x.d : ZMod 4).val⟩ :
      HQ) + x = (4 : ℤ) • (⟨qa, qb, qc, qd⟩ : HQ) := by
    rw [zsmul_eq_mul]
    ext <;> simp only [HurwitzQuaternion.a_add, HurwitzQuaternion.b_add, HurwitzQuaternion.c_add,
      HurwitzQuaternion.d_add, HurwitzQuaternion.a_neg, HurwitzQuaternion.b_neg,
      HurwitzQuaternion.c_neg, HurwitzQuaternion.d_neg, a_mul, b_mul, c_mul, d_mul,
      a_intCast, b_intCast, c_intCast, d_intCast] <;> omega
  rw [heq]; exact four_zsmul_mem_hurwitzIdeal2 _

/-- Canonical `Finite` instance on `HurwitzMod2`. -/
instance instFiniteHurwitzMod2 : Finite HurwitzMod2 := finite_hurwitzMod2

/-- Canonical `Fintype` instance on `HurwitzMod2Odd`. -/
instance instFintypeHurwitzMod2Odd : Fintype HurwitzMod2Odd := Fintype.ofFinite _

/-- Left multiplication on `HurwitzMod2Odd` by an odd-norm Hurwitz quaternion `α`. -/
@[expose] def hurwitzMod2OddMulLeft (α : HurwitzQuaternion) (hα : Odd α.normSq)
    (c : HurwitzMod2Odd) : HurwitzMod2Odd :=
  ⟨hurwitzMod2Mul (hurwitzMod2Mk α) c.1, by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.1; have hc := c.2; rw [← hx] at hc ⊢
    change Odd (α * x).normSq; rw [HurwitzQuaternion.normSq_mul]; exact hα.mul hc⟩

/-- Right multiplication by the norm-`7` involution `hurwitzInvS` on `HurwitzMod2Odd`. -/
@[expose] def hurwitzMod2OddMulS (c : HurwitzMod2Odd) : HurwitzMod2Odd :=
  ⟨hurwitzMod2Mul c.1 (hurwitzMod2Mk hurwitzInvS), by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.1; have hc := c.2; rw [← hx] at hc ⊢
    change Odd (x * hurwitzInvS).normSq
    rw [HurwitzQuaternion.normSq_mul, hurwitzInvS_normSq]; exact hc.mul ⟨3, by norm_num⟩⟩

/-- Negation involution `c ↦ -c` on `HurwitzMod2Odd`. -/
@[expose] def hurwitzMod2OddNeg (c : HurwitzMod2Odd) : HurwitzMod2Odd :=
  ⟨-c.1, by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.1; have hc := c.2; rw [← hx] at hc ⊢
    change Odd (-x).normSq; rwa [HurwitzQuaternion.normSq_neg]⟩

/-- Every odd-norm class in `HurwitzMod2Odd` has a unique unit representative modulo `s`. -/
theorem hurwitzMod2Odd_unique_unit (c : HurwitzMod2Odd) :
    ∃! u : HurwitzQuaternionˣ,
      c.1 = hurwitzMod2Mk u.1 ∨ c.1 = hurwitzMod2Mk (u.1 * hurwitzInvS) := by
  have hun_inj {u₁ u₂ : HQˣ} (h : hurwitzMod2Mk u₁.1 = hurwitzMod2Mk u₂.1) : u₁ = u₂ := by
    have h8 := eight_dvd_normSq_of_mem_hurwitzIdeal2 (QuotientAddGroup.eq.mp h)
    have hle : ((-u₁.1 + u₂.1).normSq : ℝ) ≤ 4 := by
      have h1 : ‖hurwitzToC2 u₁.1‖ = 1 := by
        have := norm_sq_hurwitzToC2 u₁.1; rw [(isUnit_iff_normSq_eq_one _).mp u₁.isUnit] at this
        push_cast at this; nlinarith [norm_nonneg (hurwitzToC2 u₁.1)]
      have h2 : ‖hurwitzToC2 u₂.1‖ = 1 := by
        have := norm_sq_hurwitzToC2 u₂.1; rw [(isUnit_iff_normSq_eq_one _).mp u₂.isUnit] at this
        push_cast at this; nlinarith [norm_nonneg (hurwitzToC2 u₂.1)]
      rw [← norm_sq_hurwitzToC2, show hurwitzToC2 (-u₁.1 + u₂.1) =
          hurwitzToC2 u₂.1 - hurwitzToC2 u₁.1 from by
        rw [add_comm, hurwitzToC2_add, sub_eq_add_neg]; congr 1
        apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
          simp [hurwitzToC2] <;> ring]
      nlinarith [norm_sub_le (hurwitzToC2 u₂.1) (hurwitzToC2 u₁.1),
        norm_nonneg (hurwitzToC2 u₂.1 - hurwitzToC2 u₁.1)]
    have h0 : (-u₁.1 + u₂.1).normSq = 0 := by
      have hnn := HurwitzQuaternion.normSq_nonneg (-u₁.1 + u₂.1)
      have hleZ : (-u₁.1 + u₂.1).normSq ≤ 4 := by exact_mod_cast hle
      rcases h8 with ⟨k, hk⟩; omega
    exact Units.ext (neg_add_eq_zero.mp (normSq_eq_zero_iff.mp h0))
  have hdisj (u₁ u₂ : HQˣ) : hurwitzMod2Mk u₁.1 ≠ hurwitzMod2Mk (u₂.1 * hurwitzInvS) := fun h ↦ by
    have hm := normSq_add_mod4_of_mem_hurwitzIdeal2 (QuotientAddGroup.eq.mp h) u₁.1
    rw [show u₁.1 + (-u₁.1 + u₂.1 * hurwitzInvS) = u₂.1 * hurwitzInvS by abel,
      HurwitzQuaternion.normSq_mul, hurwitzInvS_normSq,
      (isUnit_iff_normSq_eq_one _).mp u₁.isUnit, (isUnit_iff_normSq_eq_one _).mp u₂.isUnit] at hm
    omega
  have hmulS (z : HQ) : hurwitzMod2Mk (z * hurwitzInvS * hurwitzInvS) = hurwitzMod2Mk z := by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
    rw [show -(z * hurwitzInvS * hurwitzInvS) + z =
      (-z) * (hurwitzInvS * hurwitzInvS - 1) by noncomm_ring]
    exact hurwitzIdeal2_mul_left hurwitzInvS_sq_sub_one (-z)
  have hex1 (y : HQ) (hy : y.normSq % 4 = 1) : ∃ u : HQˣ, hurwitzMod2Mk y = hurwitzMod2Mk u.1 := by
    have hcase1 (z : HQ) (hz : z.normSq % 4 = 1) (hd : z.d % 4 = 1) :
        ∃ u : HQˣ, hurwitzMod2Mk z = hurwitzMod2Mk u.1 := by
      let u0 : HQ := ⟨-(z.a % 2), -(z.b % 2), -(z.c % 2), 1⟩
      have hsq2 (n : ℤ) : (n % 2) ^ 2 = n % 2 := by
        rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]
      have hu1 : u0.normSq = 1 := by
        rw [normSq_def]; dsimp only [u0]; linear_combination hsq2 z.a + hsq2 z.b + hsq2 z.c
      refine ⟨((isUnit_iff_normSq_eq_one u0).mpr hu1).unit, ?_⟩
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
      have hsq (n : ℤ) : (n ^ 2 + n) % 4 = (n + n % 2) % 4 := by
        have hq : 2 * (n / 2) + n % 2 = n := by omega
        have h1 : n ^ 2 + n - (n + n % 2) = 4 * ((n / 2) ^ 2 + (n / 2) * (n % 2)) := by
          linear_combination (n + 2 * (n / 2) + n % 2) * hq.symm + hsq2 n
        omega
      have hsum4 : 4 ∣ (-z + u0).a + (-z + u0).b + (-z + u0).c := by
        have hlin : z.normSq = (z.a ^ 2 + z.a) + (z.b ^ 2 + z.b) + (z.c ^ 2 + z.c) +
            z.d ^ 2 + (z.d - 1) * (z.a + z.b + z.c) := by rw [normSq_def]; ring
        have hda := hsq z.a; have hdb := hsq z.b; have hdc := hsq z.c
        have hqd : 4 * (z.d / 4) + 1 = z.d := by omega
        have hdd : (z.d ^ 2) % 4 = 1 := by
          have h1 : z.d ^ 2 - 1 = 4 * (4 * (z.d / 4) ^ 2 + 2 * (z.d / 4)) := by
            linear_combination (z.d + 4 * (z.d / 4) + 1) * hqd.symm
          omega
        have hds : ((z.d - 1) * (z.a + z.b + z.c)) % 4 = 0 := by
          have h1 : (z.d - 1) * (z.a + z.b + z.c) = 4 * ((z.d / 4) * (z.a + z.b + z.c)) := by
            linear_combination (z.a + z.b + z.c) * hqd.symm
          omega
        simp only [HurwitzQuaternion.a_add, HurwitzQuaternion.b_add, HurwitzQuaternion.c_add,
          HurwitzQuaternion.a_neg, HurwitzQuaternion.b_neg, HurwitzQuaternion.c_neg, u0]
        omega
      exact mem_hurwitzIdeal2_of_coords (by simp [u0]; omega) (by simp [u0]; omega)
        (by simp [u0]; omega) (by simp [u0]; omega) hsum4
    have hsq2 (n : ℤ) : (n % 2) ^ 2 = n % 2 := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]
    have hmod : y.d % 4 = 0 ∨ y.d % 4 = 1 ∨ y.d % 4 = 2 ∨ y.d % 4 = 3 := by omega
    rcases hmod with hd0 | hd1 | hd2 | hd3
    · have hsq4 (n : ℤ) : (n ^ 2) % 4 = n % 2 := by
        have hq : 2 * (n / 2) + n % 2 = n := by omega
        have h1 : n ^ 2 - n % 2 = 4 * ((n / 2) ^ 2 + (n / 2) * (n % 2)) := by
          linear_combination (n + 2 * (n / 2) + n % 2) * hq.symm + hsq2 n
        omega
      have hy0 : (y.a % 2 + y.b % 2 + y.c % 2) % 4 = 1 := by
        have hlin : y.normSq = y.a ^ 2 + y.b ^ 2 + y.c ^ 2 +
            (y.d ^ 2 + y.d * (y.a + y.b + y.c)) := by rw [normSq_def]; ring
        have hqd : 4 * (y.d / 4) = y.d := by omega
        have ha := hsq4 y.a; have hb := hsq4 y.b; have hc := hsq4 y.c
        have hdd : (y.d ^ 2 + y.d * (y.a + y.b + y.c)) % 4 = 0 := by
          have : y.d ^ 2 + y.d * (y.a + y.b + y.c) =
              4 * (4 * (y.d / 4) ^ 2 + (y.d / 4) * (y.a + y.b + y.c)) := by
            linear_combination (y.d + 4 * (y.d / 4) + y.a + y.b + y.c) * hqd.symm
          omega
        omega
      let sgn : ℤ := if (y.a + y.b + y.c) % 4 = 1 then 1 else -1
      let u0 : HQ := if y.a % 2 = 1 then ⟨sgn, 0, 0, 0⟩
        else if y.b % 2 = 1 then ⟨0, sgn, 0, 0⟩ else ⟨0, 0, sgn, 0⟩
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hu1 : u0.normSq = 1 := by
        dsimp only [u0]; split_ifs <;> rw [normSq_def] <;> simp [hsgn_sq]
      refine ⟨((isUnit_iff_normSq_eq_one u0).mpr hu1).unit, ?_⟩
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
      dsimp only [u0, sgn]
      split_ifs <;> exact mem_hurwitzIdeal2_of_coords (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
    · exact hcase1 y hy hd1
    · have hsq4 (n : ℤ) : (n ^ 2 + 2 * n) % 4 = 3 * (n % 2) := by
        have hq : 2 * (n / 2) + n % 2 = n := by omega
        have h1 : n ^ 2 + 2 * n - 3 * (n % 2) =
            4 * ((n / 2) ^ 2 + (n / 2) * (n % 2) + n / 2) := by
          linear_combination (n + 2 * (n / 2) + n % 2 + 2) * hq.symm + hsq2 n
        omega
      have hall : y.a % 2 = 1 ∧ y.b % 2 = 1 ∧ y.c % 2 = 1 := by
        have hlin : y.normSq = (y.a ^ 2 + 2 * y.a) + (y.b ^ 2 + 2 * y.b) + (y.c ^ 2 + 2 * y.c) +
            (y.d ^ 2 + (y.d - 2) * (y.a + y.b + y.c)) := by rw [normSq_def]; ring
        have hqd : 4 * (y.d / 4) + 2 = y.d := by omega
        have ha := hsq4 y.a; have hb := hsq4 y.b; have hc := hsq4 y.c
        have hdd : (y.d ^ 2 + (y.d - 2) * (y.a + y.b + y.c)) % 4 = 0 := by
          have : y.d ^ 2 + (y.d - 2) * (y.a + y.b + y.c) =
              4 * ((4 * (y.d / 4) ^ 2 + 4 * (y.d / 4) + 1) + (y.d / 4) * (y.a + y.b + y.c)) := by
            linear_combination (y.d + 4 * (y.d / 4) + 2 + y.a + y.b + y.c) * hqd.symm
          omega
        omega
      let u0 : HQ := if (y.a + y.b + y.c) % 4 = 1 then ⟨-1, -1, -1, 2⟩ else ⟨1, 1, 1, -2⟩
      have hu1 : u0.normSq = 1 := by dsimp only [u0]; split_ifs <;> rw [normSq_def] <;> norm_num
      refine ⟨((isUnit_iff_normSq_eq_one u0).mpr hu1).unit, ?_⟩
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _; rw [QuotientAddGroup.eq]
      dsimp only [u0]
      split_ifs <;> exact mem_hurwitzIdeal2_of_coords (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (by simp; omega)
    · obtain ⟨u, hu⟩ := hcase1 (-y) (by rwa [HurwitzQuaternion.normSq_neg]) (by simp; omega)
      refine ⟨-u, ?_⟩
      rw [Units.val_neg, map_neg, ← hu, map_neg, neg_neg]
  obtain ⟨x, hx⟩ := Quotient.exists_rep c.1; have hodd := c.2; rw [← hx] at hodd ⊢
  change Odd x.normSq at hodd
  rcases (show x.normSq % 4 = 1 ∨ x.normSq % 4 = 3 by rcases hodd with ⟨k, hk⟩; omega) with h1 | h3
  · obtain ⟨u, hu⟩ := hex1 x h1
    refine ⟨u, Or.inl hu, fun v hv ↦ ?_⟩
    rcases hv with h | h
    · exact hun_inj (h.symm.trans hu)
    · exact (hdisj u v (hu.symm.trans h)).elim
  · obtain ⟨u, hu⟩ := hex1 (x * hurwitzInvS) (by
      rw [HurwitzQuaternion.normSq_mul, hurwitzInvS_normSq]; omega)
    have hxs : hurwitzMod2Mk x = hurwitzMod2Mk (u.1 * hurwitzInvS) := by
      have h := congrArg (fun q ↦ hurwitzMod2Mul q (hurwitzMod2Mk hurwitzInvS)) hu
      rw [hurwitzMod2Mul_mk, hurwitzMod2Mul_mk, hmulS] at h; exact h
    refine ⟨u, Or.inr hxs, fun v hv ↦ ?_⟩
    rcases hv with h | h
    · exact (hdisj v u (h.symm.trans hxs)).elim
    · have h' := congrArg (fun q ↦ hurwitzMod2Mul q (hurwitzMod2Mk hurwitzInvS)) (h.symm.trans hxs)
      rw [hurwitzMod2Mul_mk, hurwitzMod2Mul_mk, hmulS, hmulS] at h'; exact hun_inj h'

end ConcreteEichlerBrandt

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.EndoscopicBrandtOrders
