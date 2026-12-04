module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.FieldTheory.Separable.Regular
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import PaperLib.FieldTheory.Separable.MacLane
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral Closedness in Hahn Series, Regularity, and Absolutely Irreducible Generators

This module proves that every field $F$ is integrally closed in any Hahn series field
$F(\!(\Gamma)\!)$, that finitely generated subextensions of $F(\!(\Gamma)\!)$ over a perfect field
$F$ are regular, and that every regular finitely generated transcendental extension $L / F$ admits
a separating transcendence basis and a primitive generator whose minimal polynomial descends to an
absolutely irreducible monic hypersurface over $F$.

All results are proved under standard Lean axioms.

## Main declarations

- `HahnSeries.isIntegrallyClosedIn_self`: any field `F` is integrally closed in `HahnSeries Γ F`
  for any linearly ordered abelian group `Γ`.
- `HahnSeries.isRegularExtension_intermediateField_of_perfectField`: over a perfect field `F`, any
  intermediate field `L` of `HahnSeries Γ F / F` is a regular extension of `F`.
- `Field.isAbsolutelyIrreducible_of_regular_monic_minpoly`: a monic polynomial over
  `F[X_0, ..., X_{r-1}]` defining a regular extension `L / F` via a linear-basis generator is
  absolutely irreducible in `r + 1` variables.
- `Field.exists_monic_absIrred_generator`: clearing denominators of a primitive generator over
  `F(u)` in a regular extension yields a primitive generator with monic absolutely irreducible
  minimal polynomial over `F[u]`.
- `Field.exists_separating_monic_absIrred_generator_of_fg`: a finitely generated regular extension
  `L / F` either lies in `F` or admits a positive-length separating transcendence basis and a
  primitive generator with monic absolutely irreducible minimal polynomial over `F[u]`.
-/

public section

noncomputable section

universe u

open Polynomial MvPolynomial TensorProduct

/-! ### 1. Integral Closedness and Regularity in `HahnSeries Γ F` -/

open HahnSeries Field

namespace PaperLib.HahnSeries

private lemma orderTop_pow_eq_nsmul {Γ F : Type*} [LinearOrder Γ] [AddCommGroup Γ]
    [IsOrderedAddMonoid Γ] [Field F] (y : HahnSeries Γ F) :
    ∀ n : ℕ, (y ^ n).orderTop = n • y.orderTop
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, HahnSeries.orderTop_mul, orderTop_pow_eq_nsmul y n, succ_nsmul]

private lemma orderTop_C_mul_pow_ge {Γ F : Type*} [LinearOrder Γ] [AddCommGroup Γ]
    [IsOrderedAddMonoid Γ] [Field F] (c : F) (y : HahnSeries Γ F) (n : ℕ) :
    n • y.orderTop ≤ (HahnSeries.C c * y ^ n).orderTop := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc,
      WithTop.coe_zero, zero_add, orderTop_pow_eq_nsmul]

private lemma coeff_sum_eq_zero_of_lt_orderTop {Γ F : Type*} [LinearOrder Γ]
    [Field F] {ι : Type*} (s : Finset ι) (f : ι → HahnSeries Γ F) (g : Γ)
    (h : ∀ i ∈ s, (g : WithTop Γ) < (f i).orderTop) :
    (∑ i ∈ s, f i).coeff g = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (h a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi), add_zero]

/-- Every field `F` is integrally closed in the Hahn series field `HahnSeries Γ F` for any linearly
ordered abelian group `Γ`. -/
theorem isIntegrallyClosedIn_self (Γ F : Type*) [LinearOrder Γ] [AddCommGroup Γ]
    [IsOrderedAddMonoid Γ] [Field F] :
    IsIntegrallyClosedIn F (HahnSeries Γ F) := by
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
  intro x hx
  refine ⟨x.coeff 0, ?_⟩
  change HahnSeries.C (x.coeff 0) = x
  set y : HahnSeries Γ F := x - HahnSeries.C (x.coeff 0)
  suffices hy0 : y = 0 by exact (sub_eq_zero.mp hy0).symm
  by_contra hy_ne
  have hy_alg : IsAlgebraic F y := (hx.isIntegral.sub isIntegral_algebraMap).isAlgebraic
  have hy_int : IsIntegral F y := hy_alg.isIntegral
  set p : F[X] := minpoly F y
  have hp_mon : p.Monic := minpoly.monic hy_int
  have hp_irr : Irreducible p := minpoly.irreducible hy_int
  have hp_aeval : Polynomial.aeval y p = 0 := minpoly.aeval F y
  have hd_pos : 0 < p.natDegree := minpoly.natDegree_pos hy_int
  have hp0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q, hq⟩ := hX_dvd
    have hq_unit : IsUnit q := (hp_irr.isUnit_or_isUnit hq).resolve_left Polynomial.not_isUnit_X
    obtain ⟨c, hc0, rfl⟩ := Polynomial.isUnit_iff.mp hq_unit
    have hroot : y * HahnSeries.C c = 0 := by
      have h1 := congrArg (Polynomial.aeval y) hq
      rw [hp_aeval, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
      exact h1.symm
    exact hy_ne ((mul_eq_zero.mp hroot).resolve_right (by simpa using hc0))
  have hy_coeff0 : y.coeff 0 = 0 := by simp [y]
  have hy_supp : y.support.Nonempty := HahnSeries.support_nonempty_iff.mpr hy_ne
  set g : Γ := y.isPWO_support.isWF.min hy_supp
  have hy_ord_top : y.orderTop = (g : WithTop Γ) := HahnSeries.orderTop_of_ne_zero hy_ne
  have hy_coeff_g : y.coeff g ≠ 0 := y.isPWO_support.isWF.min_mem hy_supp
  have hy_ord_ne : g ≠ 0 := fun h0 ↦ hy_coeff_g (by rwa [h0])
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), HahnSeries.C (p.coeff i) * y ^ i = 0 := by
    simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hp_aeval
  rcases lt_or_gt_of_ne hy_ord_ne with hneg | hpos
  · set d := p.natDegree
    have hlt : ∀ i ∈ Finset.range d,
        ((d • g : Γ) : WithTop Γ) < (HahnSeries.C (p.coeff i) * y ^ i).orderTop := by
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have h1 : d • g < i • g := by
        have hsub : 0 < d - i := Nat.sub_pos_of_lt hid
        have hneg' : (d - i) • g < 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hsub.ne'
          rw [hk]; clear hid hsub hk
          induction k with
          | zero => simpa using hneg
          | succ m ih => rw [succ_nsmul]; exact add_neg ih hneg
        have hdecomp : d • g = i • g + (d - i) • g := by
          rw [← add_nsmul, Nat.add_sub_of_le hid.le]
        rw [hdecomp]; exact add_lt_of_lt_sub_left (by simpa using hneg')
      have h2 : ((d • g : Γ) : WithTop Γ) < i • y.orderTop := by
        rw [hy_ord_top, ← WithTop.coe_nsmul]; exact WithTop.coe_lt_coe.mpr h1
      exact h2.trans_le (orderTop_C_mul_pow_ge (p.coeff i) y i)
    rw [Finset.sum_range_succ] at hsum
    have hcoeff := congrArg (fun s : HahnSeries Γ F ↦ s.coeff (d • g)) hsum
    rw [HahnSeries.coeff_add, coeff_sum_eq_zero_of_lt_orderTop _ _ _ hlt, zero_add,
      hp_mon.coeff_natDegree, map_one, one_mul, HahnSeries.coeff_zero] at hcoeff
    have hpow_ne : y ^ d ≠ 0 := pow_ne_zero d hy_ne
    have hpow_supp : (y ^ d).support.Nonempty := HahnSeries.support_nonempty_iff.mpr hpow_ne
    have hpow_min : (y ^ d).isPWO_support.isWF.min hpow_supp = d • g := by
      have h1 := HahnSeries.orderTop_of_ne_zero hpow_ne
      rw [orderTop_pow_eq_nsmul, hy_ord_top, ← WithTop.coe_nsmul] at h1
      exact WithTop.coe_injective h1.symm
    exact ((y ^ d).isPWO_support.isWF.min_mem hpow_supp) (hpow_min.symm ▸ hcoeff)
  · rw [Finset.sum_range_succ'] at hsum
    have hlt : ∀ i ∈ Finset.range p.natDegree,
        ((0 : Γ) : WithTop Γ) < (HahnSeries.C (p.coeff (i + 1)) * y ^ (i + 1)).orderTop := by
      intro i _
      have hpos' : (0 : Γ) < (i + 1) • g := by
        clear * - hpos
        induction i with
        | zero => simpa using hpos
        | succ m ih => rw [succ_nsmul]; exact add_pos ih hpos
      have h2 : ((0 : Γ) : WithTop Γ) < (i + 1) • y.orderTop := by
        rw [hy_ord_top, ← WithTop.coe_nsmul]; exact WithTop.coe_lt_coe.mpr hpos'
      exact h2.trans_le (orderTop_C_mul_pow_ge (p.coeff (i + 1)) y (i + 1))
    have hcoeff := congrArg (fun s : HahnSeries Γ F ↦ s.coeff 0) hsum
    rw [HahnSeries.coeff_add, coeff_sum_eq_zero_of_lt_orderTop _ _ _ hlt, zero_add,
      pow_zero, mul_one, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_zero] at hcoeff
    exact hp0 hcoeff

/-- Over a perfect field `F`, every intermediate field `L` of `HahnSeries Γ F / F` is a regular
field extension of `F`. -/
theorem isRegularExtension_intermediateField_of_perfectField
    {Γ F : Type*} [LinearOrder Γ] [AddCommGroup Γ] [IsOrderedAddMonoid Γ]
    [Field F] [PerfectField F] (L : IntermediateField F (HahnSeries Γ F)) :
    Algebra.IsRegularExtension F L := by
  have hIC_H : IsIntegrallyClosedIn F (HahnSeries Γ F) := isIntegrallyClosedIn_self Γ F
  have hIC_L : IsIntegrallyClosedIn F L := by
    rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
    intro x hx
    obtain ⟨c, hc⟩ :=
      (TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hIC_H) x.1 (hx.algHom L.val)
    exact ⟨c, Subtype.ext hc⟩
  exact (Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField F L).mpr hIC_L

end PaperLib.HahnSeries

/-! ### 2. Absolute Irreducibility of Minimal Hypersurfaces in Regular Extensions -/

namespace PaperLib.Field

private lemma finSuccEquiv_map {k L : Type*} [CommSemiring k] [CommSemiring L] (f : k →+* L)
    (r : ℕ) (P : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial.finSuccEquiv L r (MvPolynomial.map f P) =
      (MvPolynomial.finSuccEquiv k r P).map (MvPolynomial.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, hp, Polynomial.map_mul]
      congr 1
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_symm_map {k L : Type*} [CommSemiring k] [CommSemiring L] (f : k →+* L)
    (r : ℕ) (Q : Polynomial (MvPolynomial (Fin r) k)) :
    MvPolynomial.map f ((MvPolynomial.finSuccEquiv k r).symm Q) =
      (MvPolynomial.finSuccEquiv L r).symm (Q.map (MvPolynomial.map f)) := by
  apply (MvPolynomial.finSuccEquiv L r).injective
  rw [finSuccEquiv_map, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private def mvPolyTensorEquiv (F Ω : Type u) [_root_.Field F] [_root_.Field Ω] [Algebra F Ω]
    (r : ℕ) : MvPolynomial (Fin r) Ω ≃+* MvPolynomial (Fin r) F ⊗[F] Ω :=
  let toF : MvPolynomial (Fin r) Ω →+* MvPolynomial (Fin r) F ⊗[F] Ω :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight : Ω →ₐ[F] MvPolynomial (Fin r) F ⊗[F] Ω).toRingHom
      (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin r) F) ⊗ₜ[F] (1 : Ω))
  let invF : (MvPolynomial (Fin r) F ⊗[F] Ω) →ₐ[F] MvPolynomial (Fin r) Ω :=
    Algebra.TensorProduct.lift
      (MvPolynomial.aeval (R := F) (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin r) Ω)))
      ((Algebra.ofId Ω (MvPolynomial (Fin r) Ω)).restrictScalars F)
      (fun _ _ ↦ Commute.all _ _)
  { toFun := toF
    invFun := invF
    left_inv := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C a =>
          simp [toF, invF, MvPolynomial.eval₂Hom_C, Algebra.TensorProduct.lift_tmul]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
          rw [map_mul, map_mul, hp]
          simp [toF, invF, MvPolynomial.eval₂Hom_X', Algebra.TensorProduct.lift_tmul]
    right_inv := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p z =>
          simp only [invF, Algebra.TensorProduct.lift_tmul, AlgHom.coe_restrictScalars',
            Algebra.ofId_apply]
          induction p using MvPolynomial.induction_on with
          | C c =>
              have h1 : (MvPolynomial.aeval (R := F)
                  (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin r) Ω))) (MvPolynomial.C c) *
                  (algebraMap Ω (MvPolynomial (Fin r) Ω)) z =
                  MvPolynomial.C (algebraMap F Ω c * z) := by
                rw [MvPolynomial.aeval_C,
                  IsScalarTower.algebraMap_apply F Ω (MvPolynomial (Fin r) Ω),
                  MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
              rw [h1]
              change toF (MvPolynomial.C (algebraMap F Ω c * z)) = MvPolynomial.C c ⊗ₜ[F] z
              have htoC : toF (MvPolynomial.C (algebraMap F Ω c * z)) =
                  (1 : MvPolynomial (Fin r) F) ⊗ₜ[F] (algebraMap F Ω c * z) := by
                change (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C _) = _
                rw [MvPolynomial.eval₂Hom_C]
                exact Algebra.TensorProduct.includeRight_apply _
              rw [htoC, ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
                MvPolynomial.algebraMap_eq]
          | add p₁ p₂ h₁ h₂ =>
              simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
          | mul_X p₁ j hp₁ =>
              rw [map_mul (MvPolynomial.aeval (R := F) _), MvPolynomial.aeval_X,
                mul_right_comm, map_mul, hp₁]
              have htoX : toF (MvPolynomial.X j) =
                  (MvPolynomial.X j : MvPolynomial (Fin r) F) ⊗ₜ[F] (1 : Ω) :=
                MvPolynomial.eval₂Hom_X' _ _ j
              rw [htoX, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    map_mul' := map_mul toF
    map_add' := map_add toF }

private lemma exists_clear_denom_fractionRing {R : Type*} [_root_.CommRing R] [IsDomain R]
    (P : Polynomial (FractionRing R)) :
    ∃ s : R, s ≠ 0 ∧ ∃ Q : Polynomial R,
      Q.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) s) * P := by
  classical
  let K := FractionRing R
  have hden : ∀ i ∈ P.support, ∃ s : R, s ≠ 0 ∧
      ∃ c : R, algebraMap R K c = algebraMap R K s * P.coeff i := fun i _ ↦ by
    obtain ⟨⟨c, ⟨s, hs⟩⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R) (P.coeff i)
    refine ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs, c, ?_⟩
    rw [mul_comm]; exact hcs.symm
  choose sf hsf cf hcf using hden
  let S : R := ∏ i ∈ P.support.attach, sf i.1 i.2
  have hS0 : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsf i.1 i.2
  let coeffQ (i : ℕ) : R :=
    if hi : i ∈ P.support then
      cf i hi * ∏ j ∈ P.support.attach.erase ⟨i, hi⟩, sf j.1 j.2
    else 0
  let Q : Polynomial R := ∑ i ∈ P.support, Polynomial.monomial i (coeffQ i)
  refine ⟨S, hS0, Q, ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  change (Q.map (algebraMap R K)).coeff i = (Polynomial.C (algebraMap R K S) * P).coeff i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hQ_coeff : Q.coeff i = ∑ j ∈ P.support, (Polynomial.monomial j (coeffQ j)).coeff i :=
    map_sum (Polynomial.lcoeff R i) _ _
  rw [hQ_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i
        (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ (hji h).elim)
        (fun h ↦ (h hi).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hcoeff_eq : coeffQ i =
        cf i hi * ∏ j ∈ P.support.attach.erase ⟨i, hi⟩, sf j.1 j.2 := by
      simp only [coeffQ, hi, ↓reduceDIte]
    rw [hcoeff_eq, map_mul, map_prod, hcf i hi]
    have hSsplit : S = sf i hi * ∏ j ∈ P.support.attach.erase ⟨i, hi⟩, sf j.1 j.2 :=
      (Finset.mul_prod_erase P.support.attach (fun j ↦ sf j.1 j.2)
        (Finset.mem_attach _ ⟨i, hi⟩)).symm
    rw [hSsplit, map_mul, map_prod]; ring
  · rw [Finset.sum_eq_zero
        (fun j hj ↦ ite_eq_right_iff.mpr fun (hji : j = i) ↦ (hi (hji ▸ hj)).elim),
      Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]

/-- Given a regular extension `L / F`, an algebraically independent tuple `u : Fin r → L`, and a
primitive element `w : L` over `K = F(u)` whose monic minimal polynomial over `K` descends to a
monic polynomial `H_poly ∈ F[X_0, ..., X_{r-1}][Y]` of degree `d = [L : K]`, the corresponding
`(r + 1)`-variable polynomial `H ∈ F[X_0, ..., X_r]` is absolutely irreducible over `F`. -/
theorem isAbsolutelyIrreducible_of_regular_monic_minpoly
    {F L : Type u} [_root_.Field F] [_root_.Field L] [Algebra F L]
    [Algebra.IsRegularExtension F L] {r : ℕ} (u : Fin r → L)
    (hu : AlgebraicIndependent F u)
    (w : L)
    (H_poly : Polynomial (MvPolynomial (Fin r) F))
    (hH_mon : H_poly.Monic) (hd_pos : 0 < H_poly.natDegree)
    (hH_root : (H_poly.map (MvPolynomial.aeval u).toRingHom).eval w = 0)
    (hbasis : LinearIndependent (IntermediateField.adjoin F (Set.range u))
      (fun i : Fin H_poly.natDegree ↦ w ^ (i : ℕ))) :
    ((MvPolynomial.finSuccEquiv F r).symm H_poly).IsAbsolutelyIrreducible := by
  classical
  let Ω := AlgebraicClosure F
  let R := MvPolynomial (Fin r) F
  let R_Ω := MvPolynomial (Fin r) Ω
  let K_Ω := FractionRing R_Ω
  let d := H_poly.natDegree
  rw [MvPolynomial.isAbsolutelyIrreducible_iff_of_isAlgClosed Ω, finSuccEquiv_symm_map]
  have heqv_irr : Irreducible ((MvPolynomial.finSuccEquiv Ω r).symm
      (H_poly.map (MvPolynomial.map (algebraMap F Ω)))) ↔
      Irreducible (H_poly.map (MvPolynomial.map (algebraMap F Ω))) :=
    MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv Ω r).symm.toMulEquiv
  rw [heqv_irr]
  set H_Ω : Polynomial R_Ω := H_poly.map (MvPolynomial.map (algebraMap F Ω))
  have hHΩ_mon : H_Ω.Monic := hH_mon.map _
  rw [hHΩ_mon.irreducible_iff_irreducible_map_fraction_map (K := K_Ω)]
  set H_KΩ : Polynomial K_Ω := H_Ω.map (algebraMap R_Ω K_Ω)
  have hHKΩ_mon : H_KΩ.Monic := hHΩ_mon.map _
  have hHKΩ_deg : H_KΩ.natDegree = d := by
    rw [hHΩ_mon.natDegree_map, hH_mon.natDegree_map]
  let φ_R : R →ₐ[F] L := MvPolynomial.aeval u
  have hφR_inj : Function.Injective φ_R := algebraicIndependent_iff_injective_aeval.mp hu
  let K := IntermediateField.adjoin F (Set.range u)
  let φ_K : R →ₐ[F] K := MvPolynomial.aeval (fun j ↦ (⟨u j, IntermediateField.subset_adjoin F _
    (Set.mem_range_self j)⟩ : K))
  have hφK_val : ∀ f : R, (φ_K f : L) = φ_R f := fun f ↦ by
    change K.val (φ_K f) = φ_R f
    have hcomp : K.val.comp φ_K = φ_R := by ext j; simp [φ_K, φ_R]
    exact AlgHom.congr_fun hcomp f
  have hφK_inj : Function.Injective φ_K := fun a b h ↦
    hφR_inj (by rw [← hφK_val, ← hφK_val, h])
  let G : (Fin d → R) →ₗ[F] L :=
    { toFun := fun f ↦ ∑ i : Fin d, φ_R (f i) * w ^ (i : ℕ)
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have hG_inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hsumK : ∑ i : Fin d, (φ_K (f i)) • (w ^ (i : ℕ)) = 0 := by
      simpa [G, Algebra.smul_def, hφK_val] using hf
    have hcoeff0 := Fintype.linearIndependent_iff.mp hbasis (fun i ↦ φ_K (f i)) hsumK
    funext i
    exact hφK_inj ((hcoeff0 i).trans (map_zero φ_K).symm)
  obtain ⟨rG, hrG⟩ := G.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hG_inj)
  have hGΩ_inj : Function.Injective (TensorProduct.map G (LinearMap.id : Ω →ₗ[F] Ω)) := by
    intro a b hab
    have h1 := congrArg (TensorProduct.map rG (LinearMap.id : Ω →ₗ[F] Ω)) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      hrG, LinearMap.id_comp, TensorProduct.map_id] at h1
    exact h1
  obtain ⟨rR, hrR⟩ := φ_R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hφR_inj)
  have hφRΩ_inj : Function.Injective
      (TensorProduct.map φ_R.toLinearMap (LinearMap.id : Ω →ₗ[F] Ω)) := by
    intro a b hab
    have h1 := congrArg (TensorProduct.map rR (LinearMap.id : Ω →ₗ[F] Ω)) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      hrR, LinearMap.id_comp, TensorProduct.map_id] at h1
    exact h1
  let ψ_R : R_Ω →+* (L ⊗[F] Ω) :=
    MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : Ω →ₐ[F] L ⊗[F] Ω).toRingHom
      (fun j ↦ (u j) ⊗ₜ[F] (1 : Ω))
  have hψR_factor : ∀ p : R_Ω, ψ_R p =
      TensorProduct.map φ_R.toLinearMap (LinearMap.id : Ω →ₗ[F] Ω)
        (mvPolyTensorEquiv F Ω r p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
        change (MvPolynomial.eval₂Hom
            (Algebra.TensorProduct.includeRight : Ω →ₐ[F] L ⊗[F] Ω).toRingHom
            (fun j ↦ (u j) ⊗ₜ[F] (1 : Ω))) (MvPolynomial.C a) =
          TensorProduct.map φ_R.toLinearMap (LinearMap.id : Ω →ₗ[F] Ω)
            ((MvPolynomial.eval₂Hom
              (Algebra.TensorProduct.includeRight : Ω →ₐ[F] R ⊗[F] Ω).toRingHom
              (fun j ↦ (MvPolynomial.X j : R) ⊗ₜ[F] (1 : Ω))) (MvPolynomial.C a))
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        simp [Algebra.TensorProduct.includeRight_apply]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        rw [map_mul, map_mul, hp]
        have h1 : ψ_R (MvPolynomial.X j) = (u j) ⊗ₜ[F] (1 : Ω) := MvPolynomial.eval₂Hom_X' _ _ j
        have h2 : mvPolyTensorEquiv F Ω r (MvPolynomial.X j) =
            (MvPolynomial.X j : R) ⊗ₜ[F] (1 : Ω) := MvPolynomial.eval₂Hom_X' _ _ j
        rw [h1, h2]
        generalize mvPolyTensorEquiv F Ω r p = t
        induction t using TensorProduct.inductionOn with
        | tmul a z =>
            simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul, φ_R]
            rw [MvPolynomial.aeval_X]
        | add x y hx hy => simp [add_mul, map_add, hx, hy]
  have hψR_inj : Function.Injective ψ_R := fun a b h ↦ by
    rw [hψR_factor, hψR_factor] at h
    exact (mvPolyTensorEquiv F Ω r).injective (hφRΩ_inj h)
  let FLΩ := FractionRing (L ⊗[F] Ω)
  have hψR_to_FLΩ_inj : Function.Injective
      ((algebraMap (L ⊗[F] Ω) FLΩ).comp ψ_R) :=
    (IsFractionRing.injective (L ⊗[F] Ω) FLΩ).comp hψR_inj
  let ψ_K : K_Ω →+* FLΩ := IsFractionRing.lift hψR_to_FLΩ_inj
  let Ψ : Polynomial K_Ω →+* FLΩ :=
    Polynomial.eval₂RingHom ψ_K (algebraMap (L ⊗[F] Ω) FLΩ (w ⊗ₜ[F] (1 : Ω)))
  have hΨ_map : ∀ Q : Polynomial R_Ω,
      Ψ (Q.map (algebraMap R_Ω K_Ω)) =
        algebraMap (L ⊗[F] Ω) FLΩ (Polynomial.eval₂ ψ_R (w ⊗ₜ[F] (1 : Ω)) Q) := by
    intro Q
    change Polynomial.eval₂ ψ_K (algebraMap (L ⊗[F] Ω) FLΩ (w ⊗ₜ[F] (1 : Ω)))
      (Q.map (algebraMap R_Ω K_Ω)) = _
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun p ↦ ?_
    simp [ψ_K, IsFractionRing.lift_algebraMap]
  have hΨ_H : Ψ H_KΩ = 0 := by
    rw [hΨ_map]
    suffices h0 : Polynomial.eval₂ ψ_R (w ⊗ₜ[F] (1 : Ω)) H_Ω = 0 by
      rw [h0, map_zero]
    rw [show H_Ω = H_poly.map (MvPolynomial.map (algebraMap F Ω)) from rfl, Polynomial.eval₂_map]
    let ιL : L →+* (L ⊗[F] Ω) := (Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] Ω).toRingHom
    have hcomp : ψ_R.comp (MvPolynomial.map (algebraMap F Ω)) =
        ιL.comp φ_R.toRingHom := by
      ext c
      · change ψ_R (MvPolynomial.map (algebraMap F Ω) (MvPolynomial.C c)) =
          ιL (φ_R (MvPolynomial.C c))
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
        have hψC : ψ_R (MvPolynomial.C (algebraMap F Ω c)) =
            (1 : L) ⊗ₜ[F] (algebraMap F Ω c) := by
          change (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C (algebraMap F Ω c)) = _
          rw [MvPolynomial.eval₂Hom_C]
          exact Algebra.TensorProduct.includeRight_apply _
        rw [hψC]
        change (1 : L) ⊗ₜ[F] (algebraMap F Ω c) = (algebraMap F L c) ⊗ₜ[F] (1 : Ω)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      · change ψ_R (MvPolynomial.map (algebraMap F Ω) (MvPolynomial.X c)) =
          ιL (φ_R (MvPolynomial.X c))
        rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
        exact MvPolynomial.eval₂Hom_X' _ _ c
    rw [hcomp, ← Polynomial.eval₂_map, show w ⊗ₜ[F] (1 : Ω) = ιL w from rfl]
    have hev := Polynomial.hom_eval₂ (H_poly.map φ_R.toRingHom) (RingHom.id L) ιL w
    have h0 : Polynomial.eval₂ (RingHom.id L) w (H_poly.map φ_R.toRingHom) = 0 := hH_root
    rw [RingHom.comp_id, h0, map_zero] at hev
    exact hev.symm
  have hno_low_deg : ∀ Q : Polynomial R_Ω, Q.natDegree < d →
      Polynomial.eval₂ ψ_R (w ⊗ₜ[F] (1 : Ω)) Q = 0 → Q = 0 := by
    intro Q hQdeg hQ0
    let ePi : (Fin d → (R ⊗[F] Ω)) ≃ₗ[F] ((Fin d → R) ⊗[F] Ω) :=
      (TensorProduct.piLeft (R := F) (N := Ω) (M := fun _ : Fin d ↦ R)).symm
    let v : (Fin d → R) ⊗[F] Ω := ePi (fun i ↦ mvPolyTensorEquiv F Ω r (Q.coeff i))
    have hGv : TensorProduct.map G (LinearMap.id : Ω →ₗ[F] Ω) v =
        Polynomial.eval₂ ψ_R (w ⊗ₜ[F] (1 : Ω)) Q := by
      rw [Polynomial.eval₂_eq_sum_range' (f := ψ_R) (x := w ⊗ₜ[F] (1 : Ω)) hQdeg,
        ← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ i : Fin d,
          TensorProduct.map G (LinearMap.id : Ω →ₗ[F] Ω)
            (ePi (Pi.single i (mvPolyTensorEquiv F Ω r (Q.coeff i)))) =
            ψ_R (Q.coeff i) * (w ⊗ₜ[F] (1 : Ω)) ^ (i : ℕ) := by
        intro i
        rw [hψR_factor]
        generalize mvPolyTensorEquiv F Ω r (Q.coeff i) = t
        induction t using TensorProduct.inductionOn with
        | add x y hx hy =>
            simp only [Pi.single_add, map_add, add_mul, hx, hy]
        | tmul a z =>
            have hePi : ePi (Pi.single i (a ⊗ₜ[F] z)) = (Pi.single i a) ⊗ₜ[F] z := by
              apply ePi.symm.injective
              rw [LinearEquiv.symm_apply_apply]
              ext j
              by_cases hji : j = i
              · subst hji; simp [ePi]
              · simp [ePi, Pi.single_eq_of_ne hji]
            rw [hePi, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            have hpow : (w ⊗ₜ[F] (1 : Ω)) ^ (i : ℕ) = (w ^ (i : ℕ)) ⊗ₜ[F] (1 : Ω) := by
              induction (i : ℕ) with
              | zero => rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
              | succ k ih => rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul,
                mul_one]
            rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            congr 1
            simp only [G, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hv_sum : v = ∑ i : Fin d, ePi (Pi.single i (mvPolyTensorEquiv F Ω r (Q.coeff i))) := by
        rw [← map_sum]
        apply congrArg ePi
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hv_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hv0 : v = 0 := hGΩ_inj (by rw [hGv, hQ0, map_zero])
    have hcoeff0 : ∀ i : Fin d, Q.coeff i = 0 := fun i ↦ by
      have hpi0 : (fun j : Fin d ↦ mvPolyTensorEquiv F Ω r (Q.coeff j)) = 0 :=
        ePi.injective (by simpa [v] using hv0)
      exact (mvPolyTensorEquiv F Ω r).injective (by simpa using congrFun hpi0 i)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    change Q.coeff n = (0 : Polynomial R_Ω).coeff n
    by_cases hn : n < d
    · simpa using hcoeff0 ⟨n, hn⟩
    · rw [Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQdeg (not_lt.mp hn))]
  refine ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun A B hAB ↦ ?_⟩
  have hA0 : A ≠ 0 := fun h0 ↦ hHKΩ_mon.ne_zero (by simp [hAB, h0])
  have hB0 : B ≠ 0 := fun h0 ↦ hHKΩ_mon.ne_zero (by simp [hAB, h0])
  have hdeg_sum : A.natDegree + B.natDegree = d := by
    rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hHKΩ_deg]
  by_contra hnot
  push Not at hnot
  have hA_pos : 0 < A.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hnot.1 <|
    Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hA0 ▸ by simp [h0])
  have hB_pos : 0 < B.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hnot.2 <|
    Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hB0 ▸ by simp [h0])
  have hmul0 : Ψ A * Ψ B = 0 := by rw [← map_mul, ← hAB, hΨ_H]
  have hkill : ∀ P : Polynomial K_Ω, P ≠ 0 → P.natDegree < d → Ψ P ≠ 0 := by
    intro P hP0 hPdeg hΨP
    obtain ⟨s, hs, Q, hQ⟩ := exists_clear_denom_fractionRing P
    have hs0 : algebraMap R_Ω K_Ω s ≠ 0 :=
      fun h ↦ hs ((IsFractionRing.injective R_Ω K_Ω) (h.trans (map_zero _).symm))
    have hQ0 : Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.map_zero] at hQ
      exact hP0 ((mul_eq_zero.mp hQ.symm).resolve_left (by simpa using hs0))
    have hQdeg : Q.natDegree < d := by
      have hmap_deg : (Q.map (algebraMap R_Ω K_Ω)).natDegree = Q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_Ω K_Ω) Q
      rw [← hmap_deg, hQ, Polynomial.natDegree_C_mul hs0]
      exact hPdeg
    have hQ_eval : Polynomial.eval₂ ψ_R (w ⊗ₜ[F] (1 : Ω)) Q = 0 := by
      apply IsFractionRing.injective (L ⊗[F] Ω) FLΩ
      rw [map_zero, ← hΨ_map, hQ, map_mul, hΨP, mul_zero]
    exact hQ0 (hno_low_deg Q hQdeg hQ_eval)
  rcases mul_eq_zero.mp hmul0 with hA | hB
  · exact hkill A hA0 (by omega) hA
  · exact hkill B hB0 (by omega) hB

/-! ### 3. Clearing Denominators and Separating Transcendence Bases -/

/-- Given a regular extension `L / F`, an algebraically independent tuple `u : Fin r → L`, and a
primitive element `w₀ : L` over `K = F(u)`, clearing denominators of `minpoly K w₀` produces a
primitive generator `w : L` whose minimal polynomial over `K` descends to a monic polynomial
`H_poly ∈ F[X_0, ..., X_{r-1}][Y]` of positive degree that is absolutely irreducible in `r + 1`
variables. -/
theorem exists_monic_absIrred_generator {F L : Type u} [_root_.Field F] [_root_.Field L]
    [Algebra F L] [Algebra.IsRegularExtension F L] {r : ℕ}
    (u : Fin r → L) (hu_indep : AlgebraicIndependent F u)
    (w₀ : L) (hw₀_top : IntermediateField.adjoin (IntermediateField.adjoin F (Set.range u))
      ({w₀} : Set L) = ⊤)
    [Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range u)) L] :
    let K := IntermediateField.adjoin F (Set.range u)
    let R := MvPolynomial (Fin r) F
    let φ_K : R →ₐ[F] K := MvPolynomial.aeval fun j ↦
      (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ : K)
    ∃ (w : L) (H_poly : Polynomial R),
      H_poly.Monic ∧ 0 < H_poly.natDegree ∧
      ((MvPolynomial.finSuccEquiv F r).symm H_poly).IsAbsolutelyIrreducible ∧
      IntermediateField.adjoin K ({w} : Set L) = ⊤ ∧
      H_poly.map φ_K.toRingHom = minpoly K w := by
  classical
  let K : IntermediateField F L := IntermediateField.adjoin F (Set.range u)
  let R := MvPolynomial (Fin r) F
  let φ_R : R →ₐ[F] L := MvPolynomial.aeval u
  have hφR_inj : Function.Injective φ_R := algebraicIndependent_iff_injective_aeval.mp hu_indep
  let φ_K : R →ₐ[F] K := MvPolynomial.aeval fun j ↦
    (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ : K)
  have hφK_val : ∀ f : R, (φ_K f : L) = φ_R f := fun f ↦ by
    have hcomp : K.val.comp φ_K = φ_R := by ext j; simp [φ_K, φ_R]
    exact AlgHom.congr_fun hcomp f
  have hφK_inj : Function.Injective φ_K := fun x y h ↦
    hφR_inj (by rw [← hφK_val, ← hφK_val, h])
  let liftK : FractionRing R →ₐ[F] L := IsFractionRing.liftAlgHom hφR_inj
  have hliftK_range : liftK.fieldRange = K := by
    rw [IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hφR_inj]
    exact MvPolynomial.aeval_range u
  let eK : FractionRing R ≃ₐ[F] K :=
    (AlgEquiv.ofInjectiveField liftK).trans (IntermediateField.equivOfEq hliftK_range)
  have heK_alg : ∀ f : R, eK (algebraMap R (FractionRing R) f) = φ_K f := fun f ↦
    Subtype.ext (by
      change liftK (algebraMap R (FractionRing R) f) = (φ_K f : L)
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap, hφK_val]; rfl)
  set m₀ := minpoly K w₀
  have hm₀_mon : m₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral w₀)
  have hd_pos : 0 < m₀.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral w₀)
  set d := m₀.natDegree
  have hden_m : ∀ i ∈ Finset.range d, ∃ s : R, s ≠ 0 ∧ ∃ c : R,
      eK.symm (m₀.coeff i) * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) c :=
    fun i _ ↦ by
      obtain ⟨⟨c, ⟨s, hs⟩⟩, hcs⟩ :=
        IsLocalization.surj (nonZeroDivisors R) (eK.symm (m₀.coeff i))
      exact ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs, c, hcs⟩
  choose sm hsm cm hcm using hden_m
  let q : R := ∏ i ∈ (Finset.range d).attach, sm i.1 i.2
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsm i.1 i.2
  have hq_clear : ∀ i (hi : i < d), ∃ c : R, φ_K c = φ_K q * m₀.coeff i := fun i hi ↦ by
    let c' : R := cm i (Finset.mem_range.mpr hi) *
      ∏ j ∈ (Finset.range d).attach.erase ⟨i, Finset.mem_range.mpr hi⟩, sm j.1 j.2
    refine ⟨c', ?_⟩
    apply eK.symm.injective
    dsimp only [c']
    rw [map_mul, map_mul, map_mul, ← heK_alg, ← heK_alg, ← heK_alg,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    have hqsplit : q = sm i (Finset.mem_range.mpr hi) *
        ∏ j ∈ (Finset.range d).attach.erase ⟨i, Finset.mem_range.mpr hi⟩, sm j.1 j.2 :=
      (Finset.mul_prod_erase (Finset.range d).attach (fun j ↦ sm j.1 j.2)
        (Finset.mem_attach _ ⟨i, Finset.mem_range.mpr hi⟩)).symm
    rw [hqsplit, map_mul, ← hcm i (Finset.mem_range.mpr hi),
      mul_comm (eK.symm (m₀.coeff i)), mul_assoc, mul_comm (eK.symm (m₀.coeff i)), ← mul_assoc]
  choose c_m hc_m using hq_clear
  let w : L := (φ_K q : L) * w₀
  let H_poly : Polynomial R :=
    Polynomial.X ^ d + ∑ i ∈ (Finset.range d).attach,
      Polynomial.monomial i.1 (q ^ (d - i.1 - 1) * c_m i.1 (Finset.mem_range.mp i.2))
  have hH_coeff_lt : ∀ i (hi : i < d),
      H_poly.coeff i = q ^ (d - i - 1) * c_m i hi := fun i hi ↦ by
    have hsum_c : (∑ j ∈ (Finset.range d).attach,
        Polynomial.monomial j.1
          (q ^ (d - j.1 - 1) * c_m j.1 (Finset.mem_range.mp j.2))).coeff i =
        ∑ j ∈ (Finset.range d).attach, (Polynomial.monomial j.1
          (q ^ (d - j.1 - 1) * c_m j.1 (Finset.mem_range.mp j.2))).coeff i :=
      map_sum (Polynomial.lcoeff R i) _ _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ (ne_of_lt hi h).elim, zero_add, hsum_c]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single ⟨i, Finset.mem_range.mpr hi⟩
      (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ (hji (Subtype.ext h)).elim)
      (fun h ↦ (h (Finset.mem_attach _ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hH_coeff_ge : ∀ i, d ≤ i → H_poly.coeff i = if i = d then 1 else 0 := fun i hi ↦ by
    have hsum_c : (∑ j ∈ (Finset.range d).attach,
        Polynomial.monomial j.1
          (q ^ (d - j.1 - 1) * c_m j.1 (Finset.mem_range.mp j.2))).coeff i =
        ∑ j ∈ (Finset.range d).attach, (Polynomial.monomial j.1
          (q ^ (d - j.1 - 1) * c_m j.1 (Finset.mem_range.mp j.2))).coeff i :=
      map_sum (Polynomial.lcoeff R i) _ _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_c]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun (h : j.1 = i) ↦
      (not_lt_of_ge hi (h ▸ Finset.mem_range.mp j.2)).elim, add_zero]
  have hH_deg : H_poly.natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hH_coeff_ge i hi.le, ite_eq_right_iff.mpr fun h ↦ (hi.ne' h).elim])
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [hH_coeff_ge d le_rfl, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact one_ne_zero))
  have hH_mon : H_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg, hH_coeff_ge d le_rfl,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hH_root : (H_poly.map φ_R.toRingHom).eval w = 0 := by
    have hlt : (H_poly.map φ_R.toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [hH_deg]; exact Nat.lt_succ_self d)
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ]
    have htop : (H_poly.map φ_R.toRingHom).coeff d * w ^ d = (φ_K q : L) ^ d * w₀ ^ d := by
      rw [Polynomial.coeff_map, hH_coeff_ge d le_rfl, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        map_one, one_mul, mul_pow]
    have hlow : ∑ i ∈ Finset.range d, (H_poly.map φ_R.toRingHom).coeff i * w ^ i =
        (φ_K q : L) ^ d * ∑ i ∈ Finset.range d, (m₀.coeff i : L) * w₀ ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < d := Finset.mem_range.mp hi
      rw [Polynomial.coeff_map, hH_coeff_lt i hi']
      change φ_R (q ^ (d - i - 1) * c_m i hi') * w ^ i = _
      rw [← hφK_val, map_mul, map_pow, hc_m i hi', IntermediateField.coe_mul,
        IntermediateField.coe_mul, IntermediateField.coe_pow]
      have hpow : (φ_K q : L) ^ (d - i - 1) * (φ_K q : L) * (φ_K q : L) ^ i =
          (φ_K q : L) ^ d := by
        rw [← pow_succ, ← pow_add, show d - i - 1 + 1 + i = d by omega]
      simp only [w, mul_pow]
      calc (φ_K q : L) ^ (d - i - 1) * ((φ_K q : L) * (m₀.coeff i : L)) *
            ((φ_K q : L) ^ i * w₀ ^ i)
          = ((φ_K q : L) ^ (d - i - 1) * (φ_K q : L) * (φ_K q : L) ^ i) *
              ((m₀.coeff i : L) * w₀ ^ i) := by ring
        _ = (φ_K q : L) ^ d * ((m₀.coeff i : L) * w₀ ^ i) := by rw [hpow]
    rw [htop, hlow, ← mul_add]
    have hm₀_sum : ∑ i ∈ Finset.range d, (m₀.coeff i : L) * w₀ ^ i + w₀ ^ d = 0 := by
      have h1 := minpoly.aeval K w₀
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm₀_mon.coeff_natDegree,
        one_smul] at h1
      simpa [Algebra.smul_def] using h1
    rw [hm₀_sum, mul_zero]
  have hφKq_ne : φ_K q ≠ 0 := fun h0 ↦ hq0 (hφK_inj (by simpa using h0))
  have hw_top : IntermediateField.adjoin K ({w} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hw₀_top, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hw0_eq : w₀ = (algebraMap K L (φ_K q)⁻¹) * w := by
      change w₀ = ((φ_K q)⁻¹ : K) * ((φ_K q : L) * w₀)
      rw [← mul_assoc, ← IntermediateField.coe_mul, inv_mul_cancel₀ hφKq_ne,
        IntermediateField.coe_one, one_mul]
    rw [hw0_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton w))
  have hH_K_eq : H_poly.map φ_K.toRingHom = minpoly K w := by
    have hrootK : Polynomial.aeval w (H_poly.map φ_K.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        show (algebraMap K L).comp φ_K.toRingHom = φ_R.toRingHom from RingHom.ext hφK_val,
        ← Polynomial.eval_map, hH_root]
    have hdvd : minpoly K w ∣ H_poly.map φ_K.toRingHom := minpoly.dvd K w hrootK
    let hpb_w := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) w)
    let hpb_w0 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) w₀)
    have hdeg_eq : (minpoly K w).natDegree = d := by
      have h1 : Module.finrank K L = (minpoly K w).natDegree := by
        rw [← IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := K) w),
          ← hpb_w.finrank]
        exact LinearEquiv.finrank_eq ((IntermediateField.equivOfEq hw_top).toLinearEquiv.trans
          IntermediateField.topEquiv.toLinearEquiv).symm
      have h2 : Module.finrank K L = d := by
        rw [show d = (minpoly K w₀).natDegree from rfl,
          ← IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := K) w₀),
          ← hpb_w0.finrank]
        exact LinearEquiv.finrank_eq ((IntermediateField.equivOfEq hw₀_top).toLinearEquiv.trans
          IntermediateField.topEquiv.toLinearEquiv).symm
      omega
    have hmonK : (H_poly.map φ_K.toRingHom).Monic := hH_mon.map _
    have hdegK : (H_poly.map φ_K.toRingHom).natDegree = (minpoly K w).natDegree := by
      rw [hH_mon.natDegree_map, hH_deg, hdeg_eq]
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := fun h0 ↦ hmonK.ne_zero (by rw [hc, h0, mul_zero])
    have hc_deg : c.natDegree = 0 := by
      have h1 := Polynomial.natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral w)) hc0
      rw [← hc, hdegK] at h1; omega
    have hlc := congrArg Polynomial.leadingCoeff hc
    rw [hmonK.leadingCoeff, Polynomial.leadingCoeff_mul,
      (minpoly.monic (Algebra.IsIntegral.isIntegral w)).leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hc_deg] at hlc
    rw [hc, Polynomial.eq_C_of_natDegree_eq_zero hc_deg, ← hlc, map_one, mul_one]
  have hbasis : LinearIndependent K (fun i : Fin H_poly.natDegree ↦ w ^ (i : ℕ)) := by
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) w)
    have hdim : pb.dim = H_poly.natDegree := by
      rw [IntermediateField.adjoin.powerBasis_dim, ← hH_K_eq, hH_mon.natDegree_map]
    have hli' : LinearIndependent K (fun i : Fin H_poly.natDegree ↦
        ((pb.basis (Fin.cast hdim.symm i) : IntermediateField.adjoin K {w}) : L)) := by
      have h1 : LinearIndependent K (fun i : Fin pb.dim ↦
          ((pb.basis i : IntermediateField.adjoin K {w}) : L)) := by
        rw [linearIndependent_iff']; intro t g hg
        have := pb.basis.linearIndependent; rw [linearIndependent_iff'] at this
        have hsum_val :
            ((∑ i ∈ t, g i • pb.basis i : IntermediateField.adjoin K {w}) : L) = 0 := by
          simpa [map_sum (IntermediateField.val _)] using hg
        exact this t g (Subtype.ext hsum_val)
      exact h1.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
    have heq : (fun i : Fin H_poly.natDegree ↦ w ^ (i : ℕ)) =
        (fun i : Fin H_poly.natDegree ↦
          ((pb.basis (Fin.cast hdim.symm i) : IntermediateField.adjoin K {w}) : L)) := by
      funext i
      simp only [pb, PowerBasis.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen,
        IntermediateField.coe_pow, Fin.val_cast]
      rfl
    rw [heq]; exact hli'
  exact ⟨w, H_poly, hH_mon, hH_deg.symm ▸ hd_pos,
    isAbsolutelyIrreducible_of_regular_monic_minpoly u hu_indep w H_poly hH_mon
      (hH_deg.symm ▸ hd_pos) hH_root hbasis,
    hw_top, hH_K_eq⟩

/-- Every finitely generated regular intermediate field `L / F` either consists solely of elements
of `F` (transcendence degree `0`) or admits a finite separating transcendence basis `u : Fin r → L`
(`r ≥ 1`) together with a primitive generator `w` of `L / F(u)` whose minimal polynomial descends
to a monic absolutely irreducible polynomial `H_poly ∈ F[X_0, ..., X_{r-1}][Y]`. -/
theorem exists_separating_monic_absIrred_generator_of_fg
    {F M : Type u} [_root_.Field F] [_root_.Field M] [Algebra F M]
    (L : IntermediateField F M) [Algebra.IsRegularExtension F L] (hL_fg : L.FG) :
    (∀ x : L, ∃ c : F, algebraMap F L c = x) ∨
      ∃ (r : ℕ), 1 ≤ r ∧
        ∃ (u : Fin r → L) (_ : AlgebraicIndependent F u) (w : L)
          (H_poly : Polynomial (MvPolynomial (Fin r) F)),
          H_poly.Monic ∧ 0 < H_poly.natDegree ∧
          ((MvPolynomial.finSuccEquiv F r).symm H_poly).IsAbsolutelyIrreducible ∧
          Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range u)) L ∧
          IntermediateField.adjoin
            (IntermediateField.adjoin F (Set.range u)) ({w} : Set L) = ⊤ ∧
          H_poly.map (MvPolynomial.aeval fun j ↦
            (⟨u j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩ :
              IntermediateField.adjoin F (Set.range u))).toRingHom =
            minpoly (IntermediateField.adjoin F (Set.range u)) w := by
  classical
  have _ : Algebra.EssFiniteType F L := IntermediateField.essFiniteType_iff.mpr hL_fg
  have _ : Algebra.IsSeparablyGenerated F L :=
    Algebra.IsTranscendentalSeparable.isSeparablyGenerated_of_essFiniteType F L
  obtain ⟨s, hs⟩ :=
    (Algebra.isSeparablyGenerated_iff_exists_finset_isSeparatingTranscendenceBasis F L).mp
      inferInstance
  obtain ⟨hs_tb, hs_sep⟩ := Algebra.isSeparatingTranscendenceBasis_iff.mp hs
  by_cases hs_empty : s = ∅
  · left
    have hbot : IntermediateField.adjoin F (Set.range (Subtype.val : ↥(s : Set L) → L)) = ⊥ := by
      rw [Subtype.range_coe, hs_empty, Finset.coe_empty, IntermediateField.adjoin_empty]
    have hL_alg : Algebra.IsAlgebraic F L := by
      have _ := hs_tb.isAlgebraic_field
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨q, hq0, hqroot⟩ := Algebra.IsAlgebraic.isAlgebraic
        (R := IntermediateField.adjoin F (Set.range (Subtype.val : ↥(s : Set L) → L))) x
      let eBot : IntermediateField.adjoin F (Set.range (Subtype.val : ↥(s : Set L) → L)) ≃ₐ[F] F :=
        (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv F L)
      refine ⟨q.map eBot.toRingHom, fun h0 ↦ hq0 (Polynomial.map_injective eBot.toRingHom
        eBot.injective (by simpa using h0)), ?_⟩
      have hcomm : (algebraMap F L).comp eBot.toRingHom =
          algebraMap
            (IntermediateField.adjoin F (Set.range (Subtype.val : ↥(s : Set L) → L))) L := by
        refine RingHom.ext fun y ↦ ?_
        have hy_bot : y.1 ∈ (⊥ : IntermediateField F L) := hbot ▸ y.2
        change algebraMap F L (IntermediateField.botEquiv F L ⟨y.1, hy_bot⟩) = y.1
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hy_bot
        have hyeq : (⟨y.1, hy_bot⟩ : (⊥ : IntermediateField F L)) = algebraMap F _ c :=
          Subtype.ext hc.symm
        rw [hyeq, AlgEquiv.commutes]; exact hc
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]
      exact hqroot
    exact fun x ↦ Algebra.IsRegularExtension.mem_range_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x)
  · right
    set r := s.card
    have hr : 1 ≤ r := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs_empty)
    let eS : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let u : Fin r → L := fun j ↦ (eS j).1
    have hu_range : Set.range u = (s : Set L) := by
      ext x; constructor
      · rintro ⟨j, rfl⟩; exact (eS j).2
      · intro hx; exact ⟨eS.symm ⟨x, hx⟩, by simp [u]⟩
    have hu_indep : AlgebraicIndependent F u := hs_tb.1.comp eS eS.injective
    let K : IntermediateField F L := IntermediateField.adjoin F (Set.range u)
    have hK_eq : K = IntermediateField.adjoin F (s : Set L) := by simp only [K, hu_range]
    have hKL_alg : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range u)) L := by
      have h1 := hs_tb.isAlgebraic_field
      have hrange : Set.range (Subtype.val : ↥(s : Set L) → L) = Set.range u := by
        rw [Subtype.range_coe, hu_range]
      exact hrange ▸ h1
    have _ : Algebra.IsSeparable K L := hK_eq.symm ▸ hs_sep
    obtain ⟨S, hS⟩ := hL_fg
    have hSL : ∀ x : S, x.1 ∈ L := fun x ↦
      hS ▸ IntermediateField.subset_adjoin F (S : Set M) x.2
    have hLK_fg : (⊤ : IntermediateField K L).FG := by
      refine ⟨S.attach.image fun x ↦ (⟨x.1, hSL x⟩ : L), ?_⟩
      rw [eq_top_iff]; intro x _
      let T : Set L := ((S.attach.image fun y ↦ (⟨y.1, hSL y⟩ : L)) : Finset L)
      let N : IntermediateField F L := (IntermediateField.adjoin K T).restrictScalars F
      have hsub : IntermediateField.adjoin F (S : Set M) ≤ N.map L.val := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        refine ⟨⟨y, hSL ⟨y, hy⟩⟩, IntermediateField.subset_adjoin K T ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
      have hx_mem : x.1 ∈ IntermediateField.adjoin F (S : Set M) := hS.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := hsub hx_mem
      have hy_eq : y = x := Subtype.ext hyx
      subst hy_eq
      exact hy
    have _ : FiniteDimensional K L := by
      obtain ⟨T, hT⟩ := hLK_fg
      have hfin : FiniteDimensional K (IntermediateField.adjoin K (T : Set L)) :=
        IntermediateField.finiteDimensional_adjoin fun x _ ↦
          (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
      exact Module.Finite.equiv ((IntermediateField.equivOfEq hT).toLinearEquiv.trans
        IntermediateField.topEquiv.toLinearEquiv)
    obtain ⟨w₀, hw₀_top⟩ := Field.exists_primitive_element K L
    obtain ⟨w, H_poly, hH_mon, hd_pos, hH_abs, hw_top, hH_K_eq⟩ :=
      exists_monic_absIrred_generator u hu_indep w₀ hw₀_top
    exact ⟨r, hr, u, hu_indep, w, H_poly, hH_mon, hd_pos, hH_abs, hKL_alg, hw_top, hH_K_eq⟩

end PaperLib.Field

end

end
