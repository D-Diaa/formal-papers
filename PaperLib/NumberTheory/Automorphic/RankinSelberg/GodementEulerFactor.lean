/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementMatrixZeta
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementUnfolding
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothSphericalVector
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalSatakeBounds
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

/-!
# Local-to-Global Congruence Semigroup Decomposition and Multi-Place Shell Sums

For a number field $F$, rank $n$, and a continuous representation $\pi$ of
$\mathrm{GL}_n(\mathbb{A}_F)$ with simultaneous spherical eigenvector $y_0 \in H_{\mathrm{fin}}$
outside a finite set $S$ of finite places, this module constructs factorized global matrix
Schwartz–Bruhat test functions `godementPureTest`, decomposes the finite-adelic congruence matrix
semigroup `godementFinSemigroup` into pairwise disjoint open compact right cosets of
`congruenceFinGL`, and evaluates multi-place determinant-shell operator sums on $y_0$ as products of
unramified standard Euler ideal terms `idealTerm F (partialStandardLIdealCoeff S α) s I`.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementFinSemigroup`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementPureTest`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementPureTest_apply_prod`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.glAdelicModulus_glOfAdicCompletion`

## Source correspondence

Godement–Jacquet (1972), §6 & §13: unramified non-archimedean local zeta evaluation on integral
determinant shells, principal congruence test-function factorization at ramified places, and
multi-place Euler factor assembly across prime-power factorizations of integral ideals.

## Source clarifications

Right-associative finite-adele translation by `g_fin⁻¹` inside `godementPureTest` reduces global
nonvanishing of a smooth cusp form directly to an archimedean basepoint `(m₁, g_fin)` without
invoking strong approximation for $\mathrm{SL}_n(F)$.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open Polynomial Set Topology TauCeti TauCeti.GlobalNumberFields
open PaperLib.GodementJacquet.MellinContinuation PaperLib.GodementJacquet.StandardL
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixGroups NNReal NumberField
open scoped NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise SchwartzMap
open scoped ValuativeRel WithZero nonZeroDivisors

namespace PaperLib

open AutomorphicForm.RankinSelberg AutomorphicForm.RankinSelberg.GodementZeta

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealGEF {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexGEF {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical decidable equality on height-one prime ideals of `𝓞 F`. -/
noncomputable local instance instDecidableEqPrimeGEF {F : Type*} [Field F] :
    DecidableEq (HeightOneSpectrum (𝓞 F)) :=
  Classical.typeDecidableEq _

/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGEF : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-! ### 1. Universal Spherical Shell Evaluation on `sphericalEigenspace` -/

section UniversalSphericalShell

private lemma normPower_one_gef (z : ℂ) : normPower 1 z = 1 := by
  change Complex.exp (z * (Real.log 1 : ℂ)) = 1
  rw [Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma normPower_mul_gef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    normPower (a * b) z = normPower a z * normPower b z := by
  change Complex.exp (z * (Real.log (a * b) : ℂ)) =
    Complex.exp (z * (Real.log a : ℂ)) * Complex.exp (z * (Real.log b : ℂ))
  rw [Real.log_mul ha.ne' hb.ne', Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma normPower_eq_cpow_gef {r : ℝ} (hr : 0 < r) (z : ℂ) :
    normPower r z = (r : ℂ) ^ z := by
  change Complex.exp (z * (Real.log r : ℂ)) = (r : ℂ) ^ z
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.ofReal_log hr.le, mul_comm]

private theorem matrixIntegralHeckeOp_eq_hsymm_smul_of_mem {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂˣ) {x₀ : H}
    (hx₀ : x₀ ∈ sphericalEigenspace n v π α) :
    ∃ hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀,
      ∀ m : ℕ, matrixIntegralHeckeOp π v x₀ hinv m =
        (((Ideal.absNorm v.asIdeal : ℂ) ^
          ((((m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
          MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
            (MvPolynomial.hsymm (Fin n) ℂ m)) • x₀ := by
  obtain ⟨hinv, heig_mem⟩ := mem_sphericalEigenspace_iff.mp hx₀
  have heig : ∀ (ϖ : (v.adicCompletion F)ˣ), IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1)) =
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀ := fun ϖ hϖ k ↦ by
    have hfin := AdelicRankinSelberg.QuotientHaar.finite_quotient_sphericalDoubleCosetStab
      (n := n) hϖ (k.1 + 1)
    exact ⟨hfin, heig_mem ϖ hϖ k hfin⟩
  refine ⟨hinv, fun m ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (v.adicCompletion F)
  let decEqQ : DecidableEq (GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v) :=
    Classical.decEq _
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rcases eq_or_ne n 0 with rfl | hn0
      · have hemp : integralDetShellCosets F 0 v m = ∅ := Finset.ext fun q ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          simp only [mem_integralDetShellCosets_mk_iff, isInIntegralDetShell_iff_valued,
            det_fin_zero, map_one, ← WithZero.exp_zero, WithZero.exp_inj, Finset.notMem_empty,
            iff_false, not_and]
          exact fun _ ↦ by omega
        have hhs0 : MvPolynomial.aeval (fun j : Fin 0 ↦ (α j : ℂ))
            (MvPolynomial.hsymm (Fin 0) ℂ m) = 0 := by
          simpa [hm0] using congrArg (PowerSeries.coeff m)
            (mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun j : Fin 0 ↦ (α j : ℂ)))
        rw [matrixIntegralHeckeOp_def, hemp, Finset.sum_empty, hhs0, mul_zero, zero_smul]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        let ftStab (r : ℕ) : Fintype (localHyperspecialSubgroup F n v ⧸
            sphericalDoubleCosetStab F n v ϖ r) :=
          @Fintype.ofFinite _
            (AdelicRankinSelberg.QuotientHaar.finite_quotient_sphericalDoubleCosetStab hϖ r)
        let sphSum (r : ℕ) : H := (@Finset.univ _ (ftStab r)).sum
          (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ r)
        have ht0 : fundamentalCoweightDiag (n := n) ϖ 0 = 1 :=
          Units.ext (by simp [coe_fundamentalCoweightDiag])
        have hsph_eval : ∀ r : ℕ, r ≤ n → sphSum r =
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ r)) • x₀ := fun r hrn ↦ by
          rcases eq_or_ne r 0 with rfl | hr0
          · have hrel : ∀ a : localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ 0, a = QuotientGroup.mk 1 := fun a ↦ by
              obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
              exact QuotientGroup.eq.mpr (by simp [mem_sphericalDoubleCosetStab_iff, ht0])
            have huniv : @Finset.univ _ (ftStab 0) = {QuotientGroup.mk 1} :=
              Finset.ext fun a ↦ by simp [hrel a]
            dsimp only [sphSum]
            rw [huniv, Finset.sum_singleton]
            change sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ 0
              (Quotient.mk (QuotientGroup.leftRel _) 1) = _
            simp only [sphericalCosetTerm_mk, Subgroup.coe_one, ht0, mul_one, map_one,
              Nat.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.cpow_zero,
              MvPolynomial.esymm_zero, one_smul]
            rfl
          · let k : Fin n := ⟨r - 1, by omega⟩
            have hk : k.1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0)
            obtain ⟨hfin_k, heig_k⟩ := heig ϖ hϖ k
            rw [show @Fintype.ofFinite _ hfin_k = ftStab (k.1 + 1) from Subsingleton.elim _ _,
              hk] at heig_k
            simpa only [hk] using heig_k
        have hsph_inv : ∀ r : ℕ, r ≤ n → ∀ k ∈ localHyperspecialSubgroup F n v,
            π (glOfAdicCompletion F n v k) (sphSum r) = sphSum r := fun r hrn k hk ↦ by
          rw [hsph_eval r hrn, ContinuousLinearMap.map_smul, hinv k hk]
        have hconv_fib : ∀ (r : ℕ) (hrn : r ≤ n) (_hrm : r ≤ m),
            matrixIntegralHeckeOp π v (sphSum r) (hsph_inv r hrn) (m - r) =
              ∑ q ∈ integralDetShellCosets F n v m,
                ((convFiber ϖ m r (@Finset.univ _ (ftStab r)) decEqQ q).card : ℂ) •
                  localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv q := fun r hrn _hrm ↦ by
          rw [matrixIntegralHeckeOp_def]
          have hterm : ∀ q₁ ∈ integralDetShellCosets F n v (m - r),
              localCosetTerm π (glOfAdicCompletion F n v) (sphSum r) (hsph_inv r hrn) q₁ =
                ∑ u ∈ @Finset.univ _ (ftStab r),
                  localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv
                    (QuotientGroup.mk
                      (q₁.out * u.out.1 * fundamentalCoweightDiag (n := n) ϖ r)) :=
            fun q₁ _ ↦ by
              rw [localCosetTerm_out, _root_.map_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              conv_lhs => rw [← QuotientGroup.out_eq' u]
              rw [sphericalCosetTerm_mk, localCosetTerm_mk, ← ContinuousLinearMap.comp_apply,
                ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_product']
          let instDecEqQ :
            DecidableEq (GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v) :=
            decEqQ
          rw [← Finset.sum_fiberwise_of_maps_to (t := integralDetShellCosets F n v m)
            (g := fun p ↦ (QuotientGroup.mk
              (p.1.out * p.2.out.1 * fundamentalCoweightDiag (n := n) ϖ r) :
              GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v))]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            change ∑ p ∈ convFiber ϖ m r (@Finset.univ _ (ftStab r)) decEqQ q,
              localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv
                (QuotientGroup.mk
                  (p.1.out * p.2.out.1 * fundamentalCoweightDiag (n := n) ϖ r)) = _
            rw [Finset.sum_congr rfl fun p hp ↦ by
              rw [((@Finset.mem_filter _ _ (fun _ ↦ decEqQ _ _) _ _).mp hp).2],
              Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
          · intro p hp
            rw [mem_integralDetShellCosets_mk_iff, isInIntegralDetShell_iff_valued]
            obtain ⟨hq₁_int, hq₁_det⟩ := isInIntegralDetShell_iff_valued.mp
              ((mem_integralDetShellCosets_iff p.1).mp (Finset.mem_product.mp hp).1)
            obtain ⟨hu_int, hu_det⟩ := (mem_localHyperspecialSubgroup_iff p.2.out.1).mp p.2.out.2
            obtain ⟨ht_int, ht_det⟩ := isInIntegralDetShell_iff_valued.mp
              (card_fin_lt_eq hrn ▸ isInIntegralDetShell_coweight (F := F) (n := n) hϖ r)
            have hu_int' : IsIntegralAdicGL F n v p.2.out.1 :=
              (isIntegralAdicGL_def F n v _).mpr fun i j ↦
                (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (hu_int i j)
            refine ⟨isIntegralAdicGL_mul (isIntegralAdicGL_mul hq₁_int hu_int') ht_int, ?_⟩
            change Valued.v (det (p.1.out.val * p.2.out.1.val *
              (fundamentalCoweightDiag (n := n) ϖ r).val)) = _
            rw [det_mul, det_mul, map_mul, map_mul, hq₁_det, hu_det, mul_one, ht_det,
              ← WithZero.exp_add]
            exact congrArg _ (by omega)
        let term (r : ℕ) : H :=
          if hr : r ≤ min n m then
            ((-1 : ℂ) ^ r * (Ideal.absNorm v.asIdeal : ℂ) ^ r.choose 2) •
              matrixIntegralHeckeOp π v (sphSum r)
                (hsph_inv r (hr.trans (min_le_left n m))) (m - r)
          else 0
        have halt_op : (∑ r ∈ Finset.range (min n m + 1), term r) = 0 := by
          have hrew : (∑ r ∈ Finset.range (min n m + 1), term r) =
              ∑ r ∈ Finset.range (min n m + 1), ∑ q ∈ integralDetShellCosets F n v m,
                ((-1 : ℂ) ^ r * (Ideal.absNorm v.asIdeal : ℂ) ^ r.choose 2 *
                  ((convFiber ϖ m r (@Finset.univ _ (ftStab r)) decEqQ q).card : ℂ)) •
                  localCosetTerm π (glOfAdicCompletion F n v) x₀ hinv q :=
            Finset.sum_congr rfl fun r hr_mem ↦ by
              have hr : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
              dsimp only [term]
              rw [dite_eq_left_of_eq_true (eq_true hr),
                hconv_fib r (hr.trans (min_le_left n m)) (hr.trans (min_le_right n m)),
                Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_assoc]
          rw [hrew, Finset.sum_comm]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          rw [← Finset.sum_smul,
            sum_alt_conv_fiber_eq_zero hϖ hm1 hq (fun r ↦ @Finset.univ _ (ftStab r))
              (fun r u ↦ @Finset.mem_univ _ (ftStab r) u) decEqQ,
            zero_smul]
        rw [Finset.sum_range_succ'] at halt_op
        have hr0_term : term 0 = matrixIntegralHeckeOp π v x₀ hinv m := by
          dsimp only [term]
          have hc0 : Nat.choose 0 2 = 0 := rfl
          rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _)), Nat.sub_zero,
            matrixIntegralHeckeOp_eq_smul π v (hsph_eval 0 (Nat.zero_le n)) hinv _ m, hc0]
          simp
        rw [hr0_term] at halt_op
        have htail : (∑ i ∈ Finset.range (min n m), term (i + 1)) =
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
              ∑ i ∈ Finset.range (min n m),
                (-1 : ℂ) ^ (i + 1) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (i + 1)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                    (MvPolynomial.hsymm (Fin n) ℂ (m - (i + 1)))) • x₀ := by
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          set r := i + 1
          have hr_min : r ≤ min n m := Finset.mem_range.mp hi
          have hrn : r ≤ n := hr_min.trans (min_le_left n m)
          have hrm : r ≤ m := hr_min.trans (min_le_right n m)
          dsimp only [term]
          rw [dite_eq_left_of_eq_true (eq_true hr_min),
            matrixIntegralHeckeOp_eq_smul π v (hsph_eval r hrn) hinv _ (m - r),
            ih (m - r) (by omega), smul_smul, smul_smul]
          congr 1
          have hexp_real : (r.choose 2 : ℝ) + (r : ℝ) * ((n - r : ℕ) : ℝ) / 2 +
              ((m - r : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 =
              (m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
            have h2r : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.choose_two_right r ▸
                Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd :
                2 * r.choose 2 = r * (r - 1))
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h2r
            have hch2 : (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by linarith
            rw [hch2, Nat.cast_sub hrn, Nat.cast_sub hrm, Nat.cast_sub hn1, Nat.cast_one]
            ring
          have hcpow_combine : ((Ideal.absNorm v.asIdeal : ℂ) ^ r.choose 2) *
              ((Ideal.absNorm v.asIdeal : ℂ) ^
                ((((r : ℝ) * ((n - r : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
              ((Ideal.absNorm v.asIdeal : ℂ) ^
                (((((m - r : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) =
              (Ideal.absNorm v.asIdeal : ℂ) ^
                ((((m : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) := by
            rw [← cpow_natCast, ← cpow_add _ _ v.natCast_absNorm_ne_zero,
              ← cpow_add _ _ v.natCast_absNorm_ne_zero]
            exact congrArg _ (by exact_mod_cast hexp_real)
          linear_combination ((-1 : ℂ) ^ r *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.hsymm (Fin n) ℂ (m - r))) * hcpow_combine
        have hnw := newton_wronski_esymm_hsymm hm1 (fun j : Fin n ↦ (α j : ℂ))
        rw [Finset.sum_range_succ'] at hnw
        simp only [pow_zero, MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero] at hnw
        rw [htail, eq_neg_of_add_eq_zero_left hnw, mul_neg, neg_smul, add_comm] at halt_op
        exact add_neg_eq_zero.mp halt_op

private theorem finSmoothRep_shell_sum_eq_idealTerm_smul {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {y₀ : finSmoothSubmodule π} (hy_sph : y₀.1 ∈ sphericalEigenspace n v π (α v))
    (m : ℕ) (s : ℂ) :
    (∑ q ∈ integralDetShellCosets F n v m,
      normPower ‖Matrix.det q.out.val‖ (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2) •
        finSmoothRep π (glOfAdicCompletion F n v q.out) y₀) =
      idealTerm F (partialStandardLIdealCoeff S α) s (v.primeIdealPow m) • y₀ := by
  obtain ⟨hinv, hm_op⟩ := matrixIntegralHeckeOp_eq_hsymm_smul_of_mem π v (α v) hy_sph
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_smul]
  have hterm : ∀ q ∈ integralDetShellCosets F n v m,
      (normPower ‖Matrix.det q.out.val‖ (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2) •
        finSmoothRep π (glOfAdicCompletion F n v q.out) y₀).1 =
        ((((Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) ^
          (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2)) •
          localCosetTerm π (glOfAdicCompletion F n v) y₀.1 hinv q := fun q hq ↦ by
    have hdet_eq := ((isInIntegralDetShell_def F n v m q.out).mp
      ((mem_integralDetShellCosets_iff q).mp hq)).2
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast zero_lt_two.trans_le (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hpos_N : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ)) := zpow_pos hN_pos _
    rw [Submodule.coe_smul, coe_finSmoothRep_apply, hdet_eq, normPower_eq_cpow_gef hpos_N,
      localCosetTerm_out]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← matrixIntegralHeckeOp_def, hm_op m,
    smul_smul, IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
    partialStandardLIdealCoeff_primeIdealPow_of_notMem α hv m]
  congr 1
  rw [← mul_assoc, det_norm_cpow_mul_half_shift, mul_comm]

end UniversalSphericalShell

/-! ### 2. Factorized Matrix Schwartz–Bruhat Test Functions and Congruence Semigroups -/

section FactorizedTestAndSemigroup

/-- Finite-adelic matrix semigroup $\Omega(S, m') \subseteq \mathrm{GL}_n(\mathbb{A}_{F, f})$
consisting of matrices congruent to $1 \pmod{\varpi_v^{m'}}$ at $v \in S$ and integral at
$v \notin S$. -/
def godementFinSemigroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ) :
    Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
  {k | (∀ v ∈ S, ∀ i j : Fin n,
      Valued.v (k.val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤
        WithZero.exp (-(m' : ℤ))) ∧
    (∀ v ∉ S, ∀ i j : Fin n, k.val i j v ∈ v.adicCompletionIntegers F)}

private def sIdempotentFinAdele {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : FiniteAdeleRing (𝓞 F) F :=
  RestrictedProduct.structureMap _ _ _ fun v ↦
    @ite _ (v ∈ S) (Classical.propDecidable _) (1 : v.adicCompletionIntegers F) 0

private lemma sIdempotentFinAdele_apply {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    sIdempotentFinAdele S v =
      @ite _ (v ∈ S) (Classical.propDecidable _) (1 : v.adicCompletion F) 0 := by
  change ((@ite _ (v ∈ S) (Classical.propDecidable _)
    (1 : v.adicCompletionIntegers F) 0 : v.adicCompletionIntegers F) : v.adicCompletion F) = _
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, ite_eq_left hv]; rfl
  · rw [ite_eq_right hv, ite_eq_right hv]; rfl

private def sCongruenceIdeal {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  ∏ v ∈ S, v.unitOfPrime F ^ (m' : ℤ)

private lemma count_sCongruenceIdeal {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ) (w : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F w
        ((sCongruenceIdeal S m' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      if w ∈ S then (m' : ℤ) else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    dsimp only [sCongruenceIdeal]
    rw [Finset.prod_empty, Units.val_one, FractionalIdeal.count_one,
      ite_eq_right (Finset.notMem_empty w)]
  | insert v₀ T hv₀ ih =>
    dsimp only [sCongruenceIdeal]
    rw [Finset.prod_insert hv₀, Units.val_mul,
      FractionalIdeal.count_mul F w (Units.ne_zero _) (Units.ne_zero _),
      show (∏ v ∈ T, v.unitOfPrime F ^ (m' : ℤ)) = sCongruenceIdeal T m' from rfl, ih,
      Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
      FractionalIdeal.count_zpow F w (m' : ℤ)]
    by_cases hwv : v₀ = w
    · subst hwv
      rw [FractionalIdeal.count_self, mul_one, ite_eq_right hv₀, add_zero,
        ite_eq_left (Finset.mem_insert_self v₀ T)]
    · rw [FractionalIdeal.count_maximal_coprime F w hwv, mul_zero, zero_add]
      by_cases hwT : w ∈ T
      · rw [ite_eq_left hwT, ite_eq_left (Finset.mem_insert_of_mem hwT)]
      · rw [ite_eq_right hwT,
          ite_eq_right (by simp [Finset.mem_insert, Ne.symm hwv, hwT])]

private lemma matToVec_finProdFinEquiv_gef {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : matToVec X (finProdFinEquiv (i, j)) = X i j := by
  rw [matToVec_apply, finProdFinEquiv.symm_apply_apply]

private def sDiagShiftVec {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Fin (n * n) → FiniteAdeleRing (𝓞 F) F :=
  matToVec (Matrix.diagonal fun _ : Fin n ↦ sIdempotentFinAdele S)

/-- Pure factorized global matrix Schwartz–Bruhat test function associated to an archimedean
Schwartz test `g_inf`, finite ramified set `S`, congruence depth `m'`, and finite-adele basepoint
`g_fin`. -/
def godementPureTest {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ)
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ)) :
    AdelicVecSchwartz F (n * n) :=
  (AdelicVecSchwartz.pureTensor g_inf (sCongruenceIdeal S m')
    (sDiagShiftVec S)).mulVecAction (matBimulGL (glOfFiniteAdele F n g_fin⁻¹) 1)

/-- Pointwise evaluation of `godementPureTest` along `adelicGLProdHomeomorph`. -/
theorem godementPureTest_apply_prod {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ)
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ))
    (m_inf : GL (Fin n) (InfiniteAdeleRing F))
    (h_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    godementPureTest S m' g_fin g_inf
        (matToVec (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n h_fin).val) =
      g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
        (godementFinSemigroup F n S m').indicator 1 (g_fin⁻¹ * h_fin) := by
  let k_fin := g_fin⁻¹ * h_fin
  have hmul_eq : (glOfFiniteAdele F n g_fin⁻¹).val *
      (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n h_fin).val *
      (1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val =
      (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin).val := by
    rw [Units.val_one, Matrix.mul_one, ← Units.val_mul, ← mul_assoc,
      ← glOfInfiniteAdele_comm_glOfFiniteAdele F m_inf g_fin⁻¹, mul_assoc, ← map_mul]
  rw [godementPureTest, AdelicVecSchwartz.mulVecAction_apply, vecMul_matBimulGL, hmul_eq,
    AdelicVecSchwartz.pureTensor_apply]
  have hprod_entry : ∀ i j : Fin n,
      (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin).val i j =
        (m_inf.val i j, k_fin.val i j) := fun i j ↦ by
    have h := glProdEquiv_val_apply (R₁ := InfiniteAdeleRing F)
      (R₂ := FiniteAdeleRing (𝓞 F) F) n (m_inf, k_fin) i j
    have heq : glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin =
        glProdEquiv n (m_inf, k_fin) := by
      rw [glOfInfiniteAdele_def, glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
        MonoidHom.inl_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom,
        ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [heq, h]
  have harch : (fun p : Fin (n * n) ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((matToVec (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin).val p).1)) =
      matToVec (Matrix.of (archInfToMixedMat m_inf)) := funext fun p ↦ by
    rw [matToVec_apply, matToVec_apply, Matrix.of_apply, hprod_entry,
      archInfToMixedMat_apply]
  rw [harch]; congr 1
  have hmem_iff : (fun p : Fin (n * n) ↦
      (matToVec (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin).val p).2) ∈
        Set.univ.pi (fun p ↦ sDiagShiftVec S p +ᵥ
          (finiteIdealSubgroup F (sCongruenceIdeal S m') : Set (FiniteAdeleRing (𝓞 F) F))) ↔
      k_fin ∈ godementFinSemigroup F n S m' := by
    have hfin_vec : (fun p : Fin (n * n) ↦
        (matToVec (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n k_fin).val p).2) =
        matToVec k_fin.val := funext fun p ↦ by
      rw [matToVec_apply, matToVec_apply, hprod_entry]
    rw [hfin_vec]
    have hpi : matToVec k_fin.val ∈ Set.univ.pi (fun p ↦ sDiagShiftVec S p +ᵥ
        (finiteIdealSubgroup F (sCongruenceIdeal S m') : Set (FiniteAdeleRing (𝓞 F) F))) ↔
        ∀ i j : Fin n, k_fin.val i j -
          (Matrix.diagonal fun _ : Fin n ↦ sIdempotentFinAdele S) i j ∈
            finiteIdealSubgroup F (sCongruenceIdeal S m') := by
      rw [Set.mem_univ_pi]
      refine ⟨fun h i j ↦ ?_, fun h p ↦ ?_⟩
      · obtain ⟨z, hz, hza⟩ := h (finProdFinEquiv (i, j))
        have h1 := matToVec_finProdFinEquiv_gef k_fin.val i j
        have h2 : sDiagShiftVec S (finProdFinEquiv (i, j)) =
            (Matrix.diagonal fun _ : Fin n ↦ sIdempotentFinAdele S) i j :=
          matToVec_finProdFinEquiv_gef _ i j
        dsimp only [vadd_eq_add] at hza
        rw [h1, h2] at hza
        rw [← hza, add_sub_cancel_left]; exact hz
      · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
        have h1 := matToVec_finProdFinEquiv_gef k_fin.val i j
        have h2 : sDiagShiftVec S (finProdFinEquiv (i, j)) =
            (Matrix.diagonal fun _ : Fin n ↦ sIdempotentFinAdele S) i j :=
          matToVec_finProdFinEquiv_gef _ i j
        refine ⟨_, SetLike.mem_coe.mpr (h i j), ?_⟩
        dsimp only [vadd_eq_add]
        rw [h1, h2, add_sub_cancel]
    rw [hpi]
    have hdiag_eval : ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin n),
        ((Matrix.diagonal fun _ : Fin n ↦ sIdempotentFinAdele S) i j) v =
          if v ∈ S then (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j else 0 :=
      fun v i j ↦ by
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sIdempotentFinAdele_apply]
          by_cases hv : v ∈ S
          · rw [ite_eq_left hv, ite_eq_left hv]
          · rw [ite_eq_right hv, ite_eq_right hv]
        · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, FiniteAdeleRing.zero_apply]
          by_cases hv : v ∈ S
          · rw [ite_eq_left hv]
          · rw [ite_eq_right hv]
    simp only [mem_finiteIdealSubgroup, FiniteAdeleRing.sub_apply, hdiag_eval,
      count_sCongruenceIdeal, godementFinSemigroup, Set.mem_ofPred_eq,
      HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F]
    constructor
    · intro h
      refine ⟨fun v hv i j ↦ ?_, fun v hv i j ↦ ?_⟩
      · have hij := h i j v
        rwa [ite_eq_left hv, ite_eq_left hv] at hij
      · have hij := h i j v
        rwa [ite_eq_right hv, ite_eq_right hv, sub_zero, neg_zero, WithZero.exp_zero] at hij
    · rintro ⟨hS, hnotS⟩ i j v
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv, ite_eq_left hv]; exact hS v hv i j
      · rw [ite_eq_right hv, ite_eq_right hv, sub_zero, neg_zero, WithZero.exp_zero]
        exact hnotS v hv i j
  by_cases hk : k_fin ∈ godementFinSemigroup F n S m'
  · rw [Set.indicator_of_mem (hmem_iff.mpr hk), Set.indicator_of_mem hk]; rfl
  · rw [Set.indicator_of_notMem (mt hmem_iff.mp hk), Set.indicator_of_notMem hk]

end FactorizedTestAndSemigroup

/-! ### 3. Disjoint Right-Coset Decomposition of `godementFinSemigroup` -/

section SemigroupCosetDecomposition

private lemma prod_sub_one_valued_lt_one {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, Valued.v (f i - 1) < 1) :
    Valued.v ((∏ i ∈ s, f i) - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, sub_self, map_zero]
    exact WithZero.zero_lt_coe _
  | insert a t ha ih =>
    have hfa_lt : Valued.v (f a - 1) < 1 := hf a (Finset.mem_insert_self a t)
    have hpt_lt : Valued.v ((∏ i ∈ t, f i) - 1) < 1 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt_le : Valued.v (∏ i ∈ t, f i) ≤ 1 := by
      rw [show (∏ i ∈ t, f i) = ((∏ i ∈ t, f i) - 1) + 1 by ring]
      exact Valuation.map_add_le _ hpt_lt.le (by rw [map_one])
    rw [Finset.prod_insert ha,
      show f a * (∏ i ∈ t, f i) - 1 = (f a - 1) * (∏ i ∈ t, f i) + ((∏ i ∈ t, f i) - 1) by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hpt_lt)
    rw [map_mul]
    exact (mul_le_of_le_one_right' hpt_le).trans_lt hfa_lt

private lemma sum_valued_lt_one_gef {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, Valued.v (f i) < 1) :
    Valued.v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact WithZero.zero_lt_coe _
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma mem_localHyperspecial_of_sub_one_le {F : Type*} [Field F] [NumberField F]
    {n m' : ℕ} (hm' : 1 ≤ m') {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin n) (v.adicCompletion F)}
    (hg : ∀ i j : Fin n,
      Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤
        WithZero.exp (-(m' : ℤ))) :
    g ∈ localHyperspecialSubgroup F n v := by
  have hexp_lt : WithZero.exp (-(m' : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hg_int : ∀ i j : Fin n, Valued.v (g.val i j) ≤ 1 := fun i j ↦ by
    rw [show g.val i j = (g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j) +
        (1 : Matrix (Fin n) (Fin n) _) i j by ring]
    exact Valuation.map_add_le _ ((hg i j).trans hexp_lt.le)
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        ((isIntegralAdicGL_def F n v 1).mp (isIntegralAdicGL_one F n v) i j))
  rw [mem_localHyperspecialSubgroup_iff]
  refine ⟨hg_int, ?_⟩
  have hdet_lt : Valued.v (Matrix.det g.val - 1) < 1 := by
    have hsplit : Matrix.det g.val - 1 =
        ((∏ i : Fin n, g.val i i) - 1) +
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, g.val (σ i) i := by
      rw [Matrix.det_apply',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
      ring
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · exact prod_sub_one_valued_lt_one Finset.univ fun i _ ↦ by
        simpa only [Matrix.one_apply_eq] using (hg i i).trans_lt hexp_lt
    · refine sum_valued_lt_one_gef _ fun σ hσ ↦ ?_
      have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex_ne : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
        by_contra hall
        push Not at hall
        exact hσ_ne (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex_ne
      have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion F) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [map_mul, hsign, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), map_mul]
      have hi₀_lt : Valued.v (g.val (σ i₀) i₀) < 1 := by
        have h0 := hg (σ i₀) i₀
        rw [Matrix.one_apply_ne hi₀, sub_zero] at h0
        exact h0.trans_lt hexp_lt
      have hrest_le : Valued.v (∏ i ∈ Finset.univ.erase i₀, g.val (σ i) i) ≤ 1 := by
        rw [map_prod]
        exact Finset.prod_le_one fun i _ ↦
          (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (hg_int (σ i) i)
      exact (mul_le_of_le_one_right' hrest_le).trans_lt hi₀_lt
  have hle1 : Valued.v (Matrix.det g.val) ≤ 1 := by
    rw [show Matrix.det g.val = (Matrix.det g.val - 1) + 1 by ring]
    exact Valuation.map_add_le _ hdet_lt.le (by rw [map_one])
  refine le_antisymm hle1 (not_lt.mp fun hlt1 ↦ ?_)
  have h1_lt : (1 : ℤᵐ⁰) < 1 := by
    calc (1 : ℤᵐ⁰) = Valued.v (1 : v.adicCompletion F) := (map_one _).symm
      _ = Valued.v (Matrix.det g.val - (Matrix.det g.val - 1)) := by ring_nf
      _ ≤ max (Valued.v (Matrix.det g.val)) (Valued.v (Matrix.det g.val - 1)) :=
        Valuation.map_sub _ _ _
      _ < 1 := max_lt hlt1 hdet_lt
  exact lt_irrefl 1 h1_lt

/-- Valuation exponent of a nonzero integral ideal `I` at a finite place `v`. -/
@[expose] def idealExp {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)).toNat

private lemma count_coeIdeal_nonneg_gef {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hne : ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero I)
  simpa only [FractionalIdeal.count_one] using
    FractionalIdeal.count_mono F v hne FractionalIdeal.coeIdeal_le_one

private lemma idealExp_cast_eq_count_gef {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (idealExp I v : ℤ) =
      FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
  Int.toNat_of_nonneg (count_coeIdeal_nonneg_gef I v)

private lemma finite_idealExp_ne_zero_gef {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) :
    {v : HeightOneSpectrum (𝓞 F) | idealExp I v ≠ 0}.Finite := by
  obtain ⟨x, rfl⟩ := FiniteAdeleRing.toIntegralIdeal_surjective (K := F) I
  refine (Filter.eventually_cofinite.mp
    (FiniteAdeleRing.eventually_adicOrd_eq_zero
      (x : (FiniteAdeleRing (𝓞 F) F)ˣ))).subset fun v hv h0 ↦ ?_
  have hc : FractionalIdeal.count F v
      ((FiniteAdeleRing.toIntegralIdeal x : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      FiniteAdeleRing.adicOrd (x : (FiniteAdeleRing (𝓞 F) F)ˣ) v := by
    rw [FiniteAdeleRing.coe_toIntegralIdeal, FiniteAdeleRing.count_coe_toFractionalIdeal]
  have hz : (idealExp (FiniteAdeleRing.toIntegralIdeal x) v : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr hv
  rw [idealExp_cast_eq_count_gef, hc] at hz
  exact hz h0

/-- Finite set of finite places dividing a nonzero integral ideal `I`. -/
def idealSupp {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (finite_idealExp_ne_zero_gef I).toFinset

lemma mem_idealSupp_iff_gef {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ idealSupp I ↔ idealExp I v ≠ 0 :=
  (finite_idealExp_ne_zero_gef I).mem_toFinset

lemma ideal_eq_prod_idealSupp_gef {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) :
    (I : Ideal (𝓞 F)) = ∏ v ∈ idealSupp I, v.asIdeal ^ idealExp I v := by
  obtain ⟨x, rfl⟩ := FiniteAdeleRing.toIntegralIdeal_surjective (K := F) I
  apply FractionalIdeal.coeIdeal_injective (K := F)
  dsimp only
  have hc : ∀ v : HeightOneSpectrum (𝓞 F),
      FiniteAdeleRing.adicOrd (x : (FiniteAdeleRing (𝓞 F) F)ˣ) v =
        (idealExp (FiniteAdeleRing.toIntegralIdeal x) v : ℤ) := fun v ↦ by
    rw [idealExp_cast_eq_count_gef, FiniteAdeleRing.coe_toIntegralIdeal,
      FiniteAdeleRing.count_coe_toFractionalIdeal]
  have hmap := (Units.coeHom (FractionalIdeal (𝓞 F)⁰ F)).map_finprod
    (FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd
      (x : (FiniteAdeleRing (𝓞 F) F)ˣ))
  simp only [Units.coeHom_apply] at hmap
  rw [FiniteAdeleRing.coe_toIntegralIdeal, FiniteAdeleRing.toFractionalIdeal_apply, hmap]
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      ((v.unitOfPrime F ^ FiniteAdeleRing.adicOrd (x : (FiniteAdeleRing (𝓞 F) F)ˣ) v :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) =
      ∏ v ∈ idealSupp (FiniteAdeleRing.toIntegralIdeal x),
        ((v.unitOfPrime F ^ FiniteAdeleRing.adicOrd (x : (FiniteAdeleRing (𝓞 F) F)ˣ) v :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    rw [Finset.mem_coe, mem_idealSupp_iff_gef]
    intro h0
    apply hv
    dsimp only
    rw [hc v, h0, Int.ofNat_zero, zpow_zero, Units.val_one]
  have hcoe_prod : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
      ((∏ v ∈ U, v.asIdeal ^ idealExp (FiniteAdeleRing.toIntegralIdeal x) v : Ideal (𝓞 F)) :
        FractionalIdeal (𝓞 F)⁰ F) =
      ∏ v ∈ U,
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
          idealExp (FiniteAdeleRing.toIntegralIdeal x) v := fun U ↦ by
    induction U using Finset.induction_on with
    | empty => simp
    | insert v R hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_pow, ih]
  rw [hfin, hcoe_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime, hc v, zpow_natCast]

/-- Nonzero integral ideals of `𝓞 F` coprime to a finite place set `S`. -/
abbrev GoodIdeal (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  {I : (Ideal (𝓞 F))⁰ // Disjoint (idealSupp I) S}

/-- Local determinant-shell cosets at a finite place `v` of valuation `e v`. -/
abbrev ShellFiber (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (v : HeightOneSpectrum (𝓞 F)) :=
  {q : GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v //
    q ∈ integralDetShellCosets F n v (e v)}

/-- Product of local determinant-shell coset fibers over a finite place set `T`. -/
abbrev ShellTuple (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) :=
  ∀ v : T, ShellFiber F n e v.1

/-- Dependent index type of `S`-coprime ideals paired with local shell tuples. -/
abbrev ShellSigma (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  Σ I : GoodIdeal F S, ShellTuple F n (idealSupp I.1) (idealExp I.1)

lemma countable_goodIdeal_gef (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Countable (GoodIdeal F S) := by
  have hcnt_all : Countable (Ideal (𝓞 F))⁰ := by
    have huniv : (Set.univ : Set (Ideal (𝓞 F))⁰) =
        ⋃ m : ℕ, {I : (Ideal (𝓞 F))⁰ | Ideal.absNorm (I : Ideal (𝓞 F)) = m} :=
      Set.ext fun I ↦ by simp
    have hset : (Set.univ : Set (Ideal (𝓞 F))⁰).Countable := by
      rw [huniv]
      exact Set.countable_iUnion fun m ↦ (finite_normFiber F m).countable
    exact Set.countable_univ_iff.mp hset
  exact Subtype.countable

private def finGLOfLocal_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (v.adicCompletion F)) :
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F) := by
  let M_entry (i j : Fin n) : FiniteAdeleRing (𝓞 F) F :=
    ⟨fun v ↦ (if v ∈ T then g v else 1).val i j,
      Filter.eventually_cofinite.mpr (T.finite_toSet.subset fun v hv ↦ by
        by_contra hmem
        rw [Finset.mem_coe] at hmem
        have hv' : (if v ∈ T then g v else 1).val i j ∉ v.adicCompletionIntegers F := hv
        rw [ite_eq_right hmem] at hv'
        exact hv' ((isIntegralAdicGL_def F n v 1).mp (isIntegralAdicGL_one F n v) i j))⟩
  let Minv_entry (i j : Fin n) : FiniteAdeleRing (𝓞 F) F :=
    ⟨fun v ↦ ((if v ∈ T then g v else 1)⁻¹).val i j,
      Filter.eventually_cofinite.mpr (T.finite_toSet.subset fun v hv ↦ by
        by_contra hmem
        rw [Finset.mem_coe] at hmem
        have hv' : ((if v ∈ T then g v else 1)⁻¹).val i j ∉ v.adicCompletionIntegers F := hv
        rw [ite_eq_right hmem, inv_one] at hv'
        exact hv' ((isIntegralAdicGL_def F n v 1).mp (isIntegralAdicGL_one F n v) i j))⟩
  let M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) := Matrix.of M_entry
  let Minv : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) := Matrix.of Minv_entry
  have hmul₁ : M * Minv = 1 := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F := RestrictedProduct.evalRingHom _ v
    change ev ((M * Minv) i j) = ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) v
    rw [Matrix.mul_apply, _root_.map_sum]
    have hsum : (∑ l : Fin n, ev (M i l * Minv l j)) =
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
      have hcongr : ∀ l : Fin n, ev (M i l * Minv l j) =
          (if v ∈ T then g v else 1).val i l * ((if v ∈ T then g v else 1)⁻¹).val l j :=
        fun _ ↦ rfl
      simp_rw [hcongr, ← Matrix.mul_apply, Units.mul_inv]
    refine hsum.trans ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hmul₂ : Minv * M = 1 := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F := RestrictedProduct.evalRingHom _ v
    change ev ((Minv * M) i j) = ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) v
    rw [Matrix.mul_apply, _root_.map_sum]
    have hsum : (∑ l : Fin n, ev (Minv i l * M l j)) =
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
      have hcongr : ∀ l : Fin n, ev (Minv i l * M l j) =
          ((if v ∈ T then g v else 1)⁻¹).val i l * (if v ∈ T then g v else 1).val l j :=
        fun _ ↦ rfl
      simp_rw [hcongr, ← Matrix.mul_apply, Units.inv_mul]
    refine hsum.trans ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  exact ⟨M, Minv, hmul₁, hmul₂⟩

private lemma finGLOfLocal_val_apply_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (v.adicCompletion F))
    (i j : Fin n) (v : HeightOneSpectrum (𝓞 F)) :
    (finGLOfLocal_gef T g).val i j v =
      (if v ∈ T then g v else 1).val i j := rfl

/-- Finite-adele matrix representative associated to a local shell tuple `q`. -/
def shellTupleRep {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (T : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (q : ShellTuple F n T e) : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
  finGLOfLocal_gef T fun v ↦
    if hv : v ∈ T then (q ⟨v, hv⟩).1.out else 1

private def finPlaceGL_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F) →* GL (Fin n) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom _ v)

private lemma finPlaceGL_val_apply_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) (i j : Fin n) :
    (finPlaceGL_gef v k).val i j = k.val i j v := rfl

private lemma finPlaceGL_shellTupleRep_of_mem_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {T : Finset (HeightOneSpectrum (𝓞 F))} {e : HeightOneSpectrum (𝓞 F) → ℕ}
    (q : ShellTuple F n T e) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ T) :
    finPlaceGL_gef v (shellTupleRep T e q) = (q ⟨v, hv⟩).1.out := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  rw [finPlaceGL_val_apply_gef, shellTupleRep, finGLOfLocal_val_apply_gef,
    ite_eq_left hv, dite_eq_left_of_eq_true (eq_true hv)]

private lemma finPlaceGL_shellTupleRep_of_notMem_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {T : Finset (HeightOneSpectrum (𝓞 F))} {e : HeightOneSpectrum (𝓞 F) → ℕ}
    (q : ShellTuple F n T e) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T) :
    finPlaceGL_gef v (shellTupleRep T e q) = 1 := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  rw [finPlaceGL_val_apply_gef, shellTupleRep, finGLOfLocal_val_apply_gef, ite_eq_right hv]

private lemma shellTupleRep_mem_semigroup_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (hTS : Disjoint T S)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (m' : ℕ) (q : ShellTuple F n T e) :
    shellTupleRep T e q ∈ godementFinSemigroup F n S m' := by
  refine ⟨fun v hvS i j ↦ ?_, fun v _ i j ↦ ?_⟩
  · have hvT : v ∉ T := Finset.disjoint_right.mp hTS hvS
    have h1 := congrArg (fun u : GL (Fin n) (v.adicCompletion F) ↦ u.val i j)
      (finPlaceGL_shellTupleRep_of_notMem_gef q hvT)
    rw [finPlaceGL_val_apply_gef, Units.val_one] at h1
    rw [h1, sub_self, map_zero]; exact zero_le
  · by_cases hvT : v ∈ T
    · have h1 := congrArg (fun u : GL (Fin n) (v.adicCompletion F) ↦ u.val i j)
        (finPlaceGL_shellTupleRep_of_mem_gef q hvT)
      rw [finPlaceGL_val_apply_gef] at h1; rw [h1]
      exact (isIntegralAdicGL_def F n v _).mp ((isInIntegralDetShell_def F n v (e v) _).mp
        ((mem_integralDetShellCosets_iff _).mp (q ⟨v, hvT⟩).2)).1 i j
    · have h1 := congrArg (fun u : GL (Fin n) (v.adicCompletion F) ↦ u.val i j)
        (finPlaceGL_shellTupleRep_of_notMem_gef q hvT)
      rw [finPlaceGL_val_apply_gef] at h1; rw [h1]
      exact (isIntegralAdicGL_def F n v 1).mp (isIntegralAdicGL_one F n v) i j

private lemma mul_congruenceFinGL_mem_semigroup_gef {F : Type*} [Field F] [NumberField F]
    {n m' : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {k u : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hk : k ∈ godementFinSemigroup F n S m') (hu : u ∈ congruenceFinGL F n S m') :
    k * u ∈ godementFinSemigroup F n S m' := by
  obtain ⟨hu_int, hu_S⟩ := mem_congruenceFinGL_iff.mp hu
  have hu_le1 := (mem_integralFinGL_iff.mp hu_int).1
  refine ⟨fun v hvS i j ↦ ?_, fun v hvS i j ↦ ?_⟩
  · let A := (finPlaceGL_gef v k).val
    let B := (finPlaceGL_gef v u).val
    have hmul : (k * u).val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j =
        ((A - 1) * B) i j + (B - 1) i j := by
      have hm : (finPlaceGL_gef v (k * u)).val = A * B := by rw [map_mul]; rfl
      have h1 := congrFun (congrFun hm i) j
      rw [finPlaceGL_val_apply_gef] at h1
      rw [h1]
      exact congrFun (congrFun (show A * B - 1 = (A - 1) * B + (B - 1) by noncomm_ring) i) j
    rw [hmul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ (hu_S v hvS i j))
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ ↦ ?_
    rw [map_mul]
    exact (mul_le_mul' (hk.1 v hvS i l)
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (FiniteAdeleRing.mem_integralAdeles.mp (hu_le1 l j) v))).trans_eq (mul_one _)
  · have hm : (finPlaceGL_gef v (k * u)).val =
        (finPlaceGL_gef v k).val * (finPlaceGL_gef v u).val := by rw [map_mul]; rfl
    have h1 := congrFun (congrFun hm i) j
    rw [finPlaceGL_val_apply_gef] at h1; rw [h1, Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (hk.2 v hvS i l)
      (FiniteAdeleRing.mem_integralAdeles.mp (hu_le1 l j) v)

private def detIntIdele_gef {F : Type*} [Field F] [NumberField F] {n m' : ℕ} (hm' : 1 ≤ m')
    {S : Finset (HeightOneSpectrum (𝓞 F))} {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hk : k ∈ godementFinSemigroup F n S m') :
    FiniteAdeleRing.integralFiniteIdeles (𝓞 F) F := by
  refine ⟨Matrix.GeneralLinearGroup.det k,
    FiniteAdeleRing.mem_integralFiniteIdeles.mpr
      (FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_)⟩
  have hdet_v : ((Matrix.GeneralLinearGroup.det k : (FiniteAdeleRing (𝓞 F) F)ˣ) :
      FiniteAdeleRing (𝓞 F) F) v = Matrix.det (finPlaceGL_gef v k).val :=
    RingHom.map_det (RestrictedProduct.evalRingHom _ v) k.val
  rw [hdet_v, HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v]
  by_cases hvS : v ∈ S
  · have hmem := mem_localHyperspecial_of_sub_one_le hm' (g := finPlaceGL_gef v k)
      (fun i j ↦ hk.1 v hvS i j)
    rw [(mem_localHyperspecialSubgroup_iff _).mp hmem |>.2]
  · rw [Matrix.det_apply']
    refine Valuation.map_sum_le _ fun σ _ ↦ ?_
    rw [map_mul, map_prod]
    exact mul_le_one'
      ((Int.units_eq_one_or (Equiv.Perm.sign σ)).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
      (Finset.prod_le_one fun i _ ↦
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (hk.2 v hvS (σ i) i))

private lemma det_val_eq_exp_idealExp_gef {F : Type*} [Field F] [NumberField F] {n m' : ℕ}
    (hm' : 1 ≤ m') {S : Finset (HeightOneSpectrum (𝓞 F))}
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hk : k ∈ godementFinSemigroup F n S m') (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (Matrix.det (finPlaceGL_gef v k).val) =
      WithZero.exp (-(idealExp (FiniteAdeleRing.toIntegralIdeal (detIntIdele_gef hm' hk)) v :
        ℤ)) := by
  let d := detIntIdele_gef hm' hk
  have hdet_v : ((d : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v =
      Matrix.det (finPlaceGL_gef v k).val :=
    RingHom.map_det (RestrictedProduct.evalRingHom _ v) k.val
  rw [idealExp_cast_eq_count_gef, FiniteAdeleRing.coe_toIntegralIdeal,
    FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_def, neg_neg, ← hdet_v]
  exact (WithZero.exp_log
    (FiniteAdeleRing.valued_coe_units_apply_ne_zero
      (detIntIdele_gef hm' hk : (FiniteAdeleRing (𝓞 F) F)ˣ) v)).symm

private def semigroupSigmaOfMem_gef {F : Type*} [Field F] [NumberField F] {n m' : ℕ}
    (hm' : 1 ≤ m') {S : Finset (HeightOneSpectrum (𝓞 F))}
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hk : k ∈ godementFinSemigroup F n S m') :
    ShellSigma F n S := by
  let I : (Ideal (𝓞 F))⁰ := FiniteAdeleRing.toIntegralIdeal (detIntIdele_gef hm' hk)
  have hdisj : Disjoint (idealSupp I) S := by
    rw [Finset.disjoint_left]
    intro v hvI hvS
    have hmem := mem_localHyperspecial_of_sub_one_le hm' (g := finPlaceGL_gef v k)
      (fun i j ↦ hk.1 v hvS i j)
    have hdet1 := ((mem_localHyperspecialSubgroup_iff _).mp hmem).2
    rw [det_val_eq_exp_idealExp_gef hm' hk v, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero,
      Int.natCast_eq_zero] at hdet1
    exact (mem_idealSupp_iff_gef I v).mp hvI hdet1
  refine ⟨⟨I, hdisj⟩, fun v ↦ ⟨QuotientGroup.mk (finPlaceGL_gef v.1 k), ?_⟩⟩
  rw [mem_integralDetShellCosets_mk_iff, isInIntegralDetShell_iff_valued]
  have hvS : v.1 ∉ S := Finset.disjoint_left.mp hdisj v.2
  exact ⟨(isIntegralAdicGL_def F n v.1 _).mpr fun i j ↦ hk.2 v.1 hvS i j,
    det_val_eq_exp_idealExp_gef hm' hk v.1⟩

private lemma shellSigma_ext_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {p₁ p₂ : ShellSigma F n S}
    (h1 : p₁.1 = p₂.1)
    (h2 : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv₁ : v ∈ idealSupp p₁.1.1)
      (hv₂ : v ∈ idealSupp p₂.1.1), (p₁.2 ⟨v, hv₁⟩).1 = (p₂.2 ⟨v, hv₂⟩).1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨I₁, q₁⟩
  rcases p₂ with ⟨I₂, q₂⟩
  dsimp only at h1 h2
  subst h1
  congr
  funext v
  exact Subtype.ext (h2 v.1 v.2 v.2)

/-- Congruence coset in `GL_n(𝔸_F^f)` indexed by a global shell element `idx`. -/
@[expose] def shellCosetSet {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ) (idx : ShellSigma F n S) :
    Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
  (shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2 * ·) ''
    (congruenceFinGL F n S m' : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))

/-- Membership characterization for `shellCosetSet`. -/
theorem mem_shellCosetSet_gef_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ) (idx : ShellSigma F n S)
    (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    k ∈ shellCosetSet S m' idx ↔
      ∃ u ∈ congruenceFinGL F n S m',
        shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2 * u = k :=
  Set.mem_image _ _ _

private lemma semigroupSigmaOfMem_eq_of_mem_coset_gef {F : Type*} [Field F] [NumberField F]
    {n m' : ℕ} (hm' : 1 ≤ m') {S : Finset (HeightOneSpectrum (𝓞 F))}
    (idx : ShellSigma F n S) {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hk_cos : k ∈ shellCosetSet S m' idx) :
    ∃ hk : k ∈ godementFinSemigroup F n S m', semigroupSigmaOfMem_gef hm' hk = idx := by
  obtain ⟨u, hu, rfl⟩ := hk_cos
  let r := shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2
  have hr_mem : r ∈ godementFinSemigroup F n S m' :=
    shellTupleRep_mem_semigroup_gef idx.1.2 (idealExp idx.1.1) m' idx.2
  have hk : r * u ∈ godementFinSemigroup F n S m' := mul_congruenceFinGL_mem_semigroup_gef hr_mem hu
  refine ⟨hk, ?_⟩
  have hu_hyp : ∀ v : HeightOneSpectrum (𝓞 F),
      finPlaceGL_gef v u ∈ localHyperspecialSubgroup F n v := fun v ↦ by
    obtain ⟨hu_i, hu_i_inv⟩ := mem_integralFinGL_iff.mp (mem_congruenceFinGL_iff.mp hu).1
    rw [AdelicRankinSelberg.QuotientHaar.localHyperspecialSubgroup_eq_glIntSubgroup]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact FiniteAdeleRing.mem_integralAdeles.mp (hu_i i j) v
    · rw [← map_inv, v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact FiniteAdeleRing.mem_integralAdeles.mp (hu_i_inv i j) v
  have hexp_eq : ∀ v : HeightOneSpectrum (𝓞 F),
      idealExp (semigroupSigmaOfMem_gef hm' hk).1.1 v = idealExp idx.1.1 v := fun v ↦ by
    have hdet_ru : Valued.v (Matrix.det (finPlaceGL_gef v (r * u)).val) =
        Valued.v (Matrix.det (finPlaceGL_gef v r).val) := by
      rw [map_mul, Units.val_mul, Matrix.det_mul, map_mul,
        ((mem_localHyperspecialSubgroup_iff _).mp (hu_hyp v)).2, mul_one]
    have hdet_r : Valued.v (Matrix.det (finPlaceGL_gef v r).val) =
        WithZero.exp (-(idealExp idx.1.1 v : ℤ)) := by
      by_cases hv : v ∈ idealSupp idx.1.1
      · rw [finPlaceGL_shellTupleRep_of_mem_gef idx.2 hv]
        exact ((isInIntegralDetShell_iff_valued.mp
          ((mem_integralDetShellCosets_iff _).mp (idx.2 ⟨v, hv⟩).2))).2
      · rw [finPlaceGL_shellTupleRep_of_notMem_gef idx.2 hv, Units.val_one, Matrix.det_one,
          map_one, not_not.mp ((not_iff_not.mpr (mem_idealSupp_iff_gef idx.1.1 v)).mp hv),
          Nat.cast_zero, neg_zero, WithZero.exp_zero]
    have hinj := det_val_eq_exp_idealExp_gef hm' hk v
    rw [hdet_ru, hdet_r, WithZero.exp_inj, neg_inj, Int.ofNat_inj] at hinj
    exact hinj.symm
  have hI_eq : (semigroupSigmaOfMem_gef hm' hk).1 = idx.1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [ideal_eq_prod_idealSupp_gef, ideal_eq_prod_idealSupp_gef]
    have hsupp_eq : idealSupp (semigroupSigmaOfMem_gef hm' hk).1.1 =
        idealSupp idx.1.1 := Finset.ext fun v ↦ by
      rw [mem_idealSupp_iff_gef, mem_idealSupp_iff_gef, hexp_eq v]
    rw [hsupp_eq]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [hexp_eq v]
  refine shellSigma_ext_gef hI_eq fun v hv₁ hv₂ ↦ ?_
  change QuotientGroup.mk (finPlaceGL_gef v (r * u)) = (idx.2 ⟨v, hv₂⟩).1
  rw [map_mul, finPlaceGL_shellTupleRep_of_mem_gef idx.2 hv₂]
  have hrel : QuotientGroup.mk ((idx.2 ⟨v, hv₂⟩).1.out * finPlaceGL_gef v u) =
      (QuotientGroup.mk (idx.2 ⟨v, hv₂⟩).1.out :
        GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v) := by
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hu_hyp v
  rw [hrel, QuotientGroup.out_eq']

lemma godementFinSemigroup_eq_iUnion_cosets_gef {F : Type*} [Field F] [NumberField F]
    {n m' : ℕ} (hm' : 1 ≤ m') (S : Finset (HeightOneSpectrum (𝓞 F))) :
    godementFinSemigroup F n S m' = ⋃ idx : ShellSigma F n S, shellCosetSet S m' idx ∧
    Pairwise (Disjoint on shellCosetSet (F := F) (n := n) S m') := by
  refine ⟨Set.ext fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩, fun idx₁ idx₂ hne ↦ ?_⟩
  · let idx := semigroupSigmaOfMem_gef hm' hk
    let r := shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2
    refine Set.mem_iUnion.mpr ⟨idx, r⁻¹ * k, SetLike.mem_coe.mpr ?_, mul_inv_cancel_left r k⟩
    rw [mem_congruenceFinGL_iff, mem_integralFinGL_iff]
    have hu_loc : ∀ v : HeightOneSpectrum (𝓞 F),
        finPlaceGL_gef v (r⁻¹ * k) ∈ localHyperspecialSubgroup F n v := fun v ↦ by
      rw [map_mul, map_inv]
      by_cases hv : v ∈ idealSupp idx.1.1
      · rw [finPlaceGL_shellTupleRep_of_mem_gef idx.2 hv]
        have hout := QuotientGroup.out_eq'
          (QuotientGroup.mk (finPlaceGL_gef v k) :
            GL (Fin n) (v.adicCompletion F) ⧸ localHyperspecialSubgroup F n v)
        exact QuotientGroup.leftRel_apply.mp (Quotient.exact hout)
      · rw [finPlaceGL_shellTupleRep_of_notMem_gef idx.2 hv, inv_one, one_mul]
        by_cases hvS : v ∈ S
        · exact mem_localHyperspecial_of_sub_one_le hm' fun i j ↦ hk.1 v hvS i j
        · rw [mem_localHyperspecialSubgroup_iff]
          have h0 : idealExp idx.1.1 v = 0 :=
            not_not.mp ((not_iff_not.mpr (mem_idealSupp_iff_gef idx.1.1 v)).mp hv)
          have hdet := det_val_eq_exp_idealExp_gef hm' hk v
          change Valued.v (Matrix.det (finPlaceGL_gef v k).val) =
            WithZero.exp (-(idealExp idx.1.1 v : ℤ)) at hdet
          rw [h0, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hdet
          exact ⟨fun i j ↦ hk.2 v hvS i j, hdet⟩
    refine ⟨⟨fun i j ↦ FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_,
      fun i j ↦ FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩, fun v hvS i j ↦ ?_⟩
    · exact ((mem_localHyperspecialSubgroup_iff _).mp (hu_loc v)).1 i j
    · exact ((mem_localHyperspecialSubgroup_iff _).mp
        (Subgroup.inv_mem _ (hu_loc v))).1 i j
    · have hv_not : v ∉ idealSupp idx.1.1 := Finset.disjoint_right.mp idx.1.2 hvS
      have hr1 : finPlaceGL_gef v (r⁻¹ * k) = finPlaceGL_gef v k := by
        rw [map_mul, map_inv, finPlaceGL_shellTupleRep_of_notMem_gef idx.2 hv_not, inv_one, one_mul]
      have hentry := congrArg (fun u : GL (Fin n) (v.adicCompletion F) ↦ u.val i j) hr1
      rw [finPlaceGL_val_apply_gef, finPlaceGL_val_apply_gef] at hentry
      rw [hentry]; exact hk.1 v hvS i j
  · obtain ⟨idx, hmem⟩ := Set.mem_iUnion.mp hk
    exact (semigroupSigmaOfMem_eq_of_mem_coset_gef hm' idx hmem).1
  · refine Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
    obtain ⟨_, heq₁⟩ := semigroupSigmaOfMem_eq_of_mem_coset_gef hm' idx₁ hk₁
    obtain ⟨_, heq₂⟩ := semigroupSigmaOfMem_eq_of_mem_coset_gef hm' idx₂ hk₂
    exact hne (heq₁.symm.trans heq₂)

end SemigroupCosetDecomposition

/-! ### 4. Modulus Identities and Multi-Place Shell Sums -/

section MultiPlaceShellSums

lemma glAdelicModulus_glOfFiniteAdele_of_mem_integralFinGL {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {u : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hu : u ∈ integralFinGL F n) :
    glAdelicModulus F (glOfFiniteAdele F n u) = 1 := by
  obtain ⟨hu_i, hu_i_inv⟩ := mem_integralFinGL_iff.mp hu
  let g := glOfFiniteAdele F n u
  have hfst : g.val.map Prod.fst = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply]
    change ((glOfFiniteAdele F n u).val i j).1 = _
    rw [glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply (R₁ := InfiniteAdeleRing F)
      (R₂ := FiniteAdeleRing (𝓞 F) F) n (1, u) i j]
    rfl
  have hz_fst : (Matrix.GeneralLinearGroup.det g : AdeleRing (𝓞 F) F).1 = 1 := by
    change (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) (Matrix.det g.val) = 1
    rw [RingHom.map_det]
    change Matrix.det (g.val.map Prod.fst) = 1
    rw [hfst, Matrix.det_one]
  have hsnd_eq : ∀ (h : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) (i j : Fin n),
      ((glOfFiniteAdele F n h).val i j).2 = h.val i j := fun h i j ↦ by
    rw [glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply (R₁ := InfiniteAdeleRing F)
      (R₂ := FiniteAdeleRing (𝓞 F) F) n (1, h) i j]
  have hmat_int : ∀ h : GL (Fin n) (FiniteAdeleRing (𝓞 F) F),
      (∀ i j, h.val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) →
      (Matrix.det (glOfFiniteAdele F n h).val).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
    fun h hh ↦ by
      change (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
        (Matrix.det (glOfFiniteAdele F n h).val) ∈ _
      rw [RingHom.map_det, Matrix.det_apply']
      refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun i _ ↦ ?_)
      change ((glOfFiniteAdele F n h).val (σ i) i).2 ∈ _
      rw [hsnd_eq h (σ i) i]; exact hh (σ i) i
  have hz_fin : IdeleGroup.toFiniteIdele (𝓞 F) F (Matrix.GeneralLinearGroup.det g) ∈
      FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers]
    have h1 := FiniteAdeleRing.mem_integralAdeles.mp (hmat_int u hu_i)
    have h2 := FiniteAdeleRing.mem_integralAdeles.mp (hmat_int u⁻¹ hu_i_inv)
    intro v
    refine ⟨by rw [IdeleGroup.coe_toFiniteIdele]; exact h1 v, ?_⟩
    have hinv_eq : (((IdeleGroup.toFiniteIdele (𝓞 F) F
        (Matrix.GeneralLinearGroup.det g))⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
        FiniteAdeleRing (𝓞 F) F) = (Matrix.det (glOfFiniteAdele F n u⁻¹).val).2 := by
      rw [← map_inv, IdeleGroup.coe_toFiniteIdele, map_inv]
      change ((Matrix.GeneralLinearGroup.det g⁻¹ : IdeleGroup (𝓞 F) F) :
        AdeleRing (𝓞 F) F).2 = _
      rw [show g⁻¹ = glOfFiniteAdele F n u⁻¹ from (map_inv _ u).symm]; rfl
    rw [hinv_eq]; exact h2 v
  have hnorm_eq := mixedEmbedding_norm_eq_ideleNorm hz_fin
  rw [hz_fst, map_one, map_one] at hnorm_eq
  rw [glAdelicModulus_def]
  exact hnorm_eq.symm

private lemma det_glOfAdicCompletion_eq_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (v.adicCompletion F)) :
    Matrix.GeneralLinearGroup.det (glOfAdicCompletion F n v g) =
      IdeleGroup.ofAdicCompletion (𝓞 F) F v (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  change Matrix.det (glOfAdicCompletion F n v g).val =
    AdeleRing.ofAdicCompletion (𝓞 F) F v (Matrix.det g.val)
  refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
  · change (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (Matrix.det (glOfAdicCompletion F n v g).val) =
      (AdeleRing.ofAdicCompletion (𝓞 F) F v (Matrix.det g.val)).1
    rw [RingHom.map_det]
    change Matrix.det ((glOfAdicCompletion F n v g).val.map Prod.fst) = _
    rw [(glOfAdicCompletion_def F n v g).1, Matrix.det_one]
    rfl
  · let ev : AdeleRing (𝓞 F) F →+* w.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
    change ev (Matrix.det (glOfAdicCompletion F n v g).val) =
      (AdeleRing.ofAdicCompletion (𝓞 F) F v (Matrix.det g.val)).2 w
    rw [RingHom.map_det]
    change Matrix.det ((glOfAdicCompletion F n v g).val.map (fun a ↦ a.2 w)) = _
    by_cases hw : w = v
    · subst hw
      rw [(glOfAdicCompletion_def F n w g).2]
      exact (@RestrictedProduct.mulSingle_eq_same _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
        (Classical.decEq _) _ _ w (Matrix.det g.val)).symm
    · rw [glOfAdicCompletion_val_snd_of_ne F n hw g, Matrix.det_one]
      exact (@RestrictedProduct.mulSingle_eq_of_ne _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
        (Classical.decEq _) _ _ v w (Matrix.det g.val) hw).symm

/-- Local determinant modulus identity: at a single finite place $v$, `glAdelicModulus` of
`glOfAdicCompletion F n v g` equals `‖Matrix.det g.val‖`. -/
@[simp]
theorem glAdelicModulus_glOfAdicCompletion {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin n) (v.adicCompletion F)) :
    glAdelicModulus F (glOfAdicCompletion F n v g) = ‖Matrix.det g.val‖ := by
  rw [glAdelicModulus_def, det_glOfAdicCompletion_eq_gef, coe_ideleNorm_ofAdicCompletion]
  rfl

private def shellTupleInsertEquiv_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v₀ : HeightOneSpectrum (𝓞 F)} {T₀ : Finset (HeightOneSpectrum (𝓞 F))} (hv₀ : v₀ ∉ T₀)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) :
    (ShellFiber F n e v₀ × ShellTuple F n T₀ e) ≃
      ShellTuple F n (insert v₀ T₀) e where
  toFun p v :=
    if h : v.1 = v₀ then
      cast (congrArg (ShellFiber F n e) h.symm) p.1
    else
      p.2 ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left h⟩
  invFun q :=
    (q ⟨v₀, Finset.mem_insert_self v₀ T₀⟩,
      fun v ↦ q ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
  left_inv p := by
    refine Prod.ext ?_ (funext fun v ↦ ?_)
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl), cast_eq]
    · have hne : v.1 ≠ v₀ := fun h ↦ hv₀ (h ▸ v.2)
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hne)]
  right_inv q := funext fun v ↦ by
    rcases v with ⟨w, hw⟩
    by_cases h : w = v₀
    · subst h
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl), cast_eq]
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma shellTupleInsertEquiv_same_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v₀ : HeightOneSpectrum (𝓞 F)} {T₀ : Finset (HeightOneSpectrum (𝓞 F))} (hv₀ : v₀ ∉ T₀)
    (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (q₀ : ShellFiber F n e v₀) (q' : ShellTuple F n T₀ e)
    (hv : v₀ ∈ insert v₀ T₀) :
    shellTupleInsertEquiv_gef hv₀ e (q₀, q') ⟨v₀, hv⟩ = q₀ := by
  change (if h : v₀ = v₀ then cast (congrArg (ShellFiber F n e) h.symm) q₀ else _) = q₀
  rw [dite_eq_left_of_eq_true (eq_true rfl), cast_eq]

private lemma shellTupleInsertEquiv_ne_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v₀ w : HeightOneSpectrum (𝓞 F)} {T₀ : Finset (HeightOneSpectrum (𝓞 F))} (hv₀ : v₀ ∉ T₀)
    (hwv₀ : w ≠ v₀) (hwT₀ : w ∈ T₀) (hw : w ∈ insert v₀ T₀)
    (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (q₀ : ShellFiber F n e v₀) (q' : ShellTuple F n T₀ e) :
    shellTupleInsertEquiv_gef hv₀ e (q₀, q') ⟨w, hw⟩ = q' ⟨w, hwT₀⟩ := by
  change (if h : w = v₀ then cast (congrArg (ShellFiber F n e) h.symm) q₀
    else q' ⟨w, (Finset.mem_insert.mp hw).resolve_left h⟩) = _
  rw [dite_eq_right_of_eq_false (eq_false hwv₀)]

private lemma glOfFiniteAdele_shellTupleRep_insert_gef {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v₀ : HeightOneSpectrum (𝓞 F)} {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hv₀ : v₀ ∉ T₀) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (q₀ : ShellFiber F n e v₀)
    (q' : ShellTuple F n T₀ e) :
    glOfFiniteAdele F n
        (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q'))) =
      glOfFiniteAdele F n (shellTupleRep T₀ e q') *
        glOfAdicCompletion F n v₀ q₀.1.out := by
  have hfst_fin : ∀ h : GL (Fin n) (FiniteAdeleRing (𝓞 F) F),
      (glOfFiniteAdele F n h).val.map Prod.fst = 1 ∧
      ∀ i j, ((glOfFiniteAdele F n h).val i j).2 = h.val i j := fun h ↦
    ⟨Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
          MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply (R₁ := InfiniteAdeleRing F)
          (R₂ := FiniteAdeleRing (𝓞 F) F) n (1, h) i j]
        rfl,
      fun i j ↦ by
        rw [glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
          MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply (R₁ := InfiniteAdeleRing F)
          (R₂ := FiniteAdeleRing (𝓞 F) F) n (1, h) i j]⟩
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
  · let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    change proj ((glOfFiniteAdele F n _).val i j) =
      proj ((glOfFiniteAdele F n (shellTupleRep T₀ e q') *
        glOfAdicCompletion F n v₀ q₀.1.out).val i j)
    have hlhs : ((glOfFiniteAdele F n
        (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q')))).val.map
        proj) = 1 := (hfst_fin _).1
    have hrhs : (((glOfFiniteAdele F n (shellTupleRep T₀ e q')).val *
        (glOfAdicCompletion F n v₀ q₀.1.out).val).map proj) = 1 := by
      change proj.mapMatrix _ = 1
      rw [map_mul]
      change ((glOfFiniteAdele F n (shellTupleRep T₀ e q')).val.map Prod.fst) *
        ((glOfAdicCompletion F n v₀ q₀.1.out).val.map Prod.fst) = 1
      rw [(hfst_fin _).1, (glOfAdicCompletion_def F n v₀ q₀.1.out).1, mul_one]
    exact (congrFun (congrFun hlhs i) j).trans (congrFun (congrFun hrhs i) j).symm
  · let ev : AdeleRing (𝓞 F) F →+* w.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
    change ev ((glOfFiniteAdele F n _).val i j) =
      ev (((glOfFiniteAdele F n (shellTupleRep T₀ e q')).val *
        (glOfAdicCompletion F n v₀ q₀.1.out).val) i j)
    have hmul_ev : ev (((glOfFiniteAdele F n (shellTupleRep T₀ e q')).val *
        (glOfAdicCompletion F n v₀ q₀.1.out).val) i j) =
        ((finPlaceGL_gef w (shellTupleRep T₀ e q')).val *
          ((glOfAdicCompletion F n v₀ q₀.1.out).val.map (fun a ↦ a.2 w))) i j := by
      rw [Matrix.mul_apply, _root_.map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, Matrix.map_apply]
      change (((glOfFiniteAdele F n (shellTupleRep T₀ e q')).val i l).2 w) * _ = _
      rw [(hfst_fin _).2]
      rfl
    have hlhs_ev : ev ((glOfFiniteAdele F n
        (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q')))).val i j) =
        (finPlaceGL_gef w
          (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q')))).val
          i j := by
      change (((glOfFiniteAdele F n _).val i j).2) w = _
      rw [(hfst_fin _).2]; rfl
    rw [hmul_ev, hlhs_ev]
    by_cases hwv₀ : w = v₀
    · subst hwv₀
      rw [finPlaceGL_shellTupleRep_of_mem_gef _ (Finset.mem_insert_self w T₀),
        finPlaceGL_shellTupleRep_of_notMem_gef q' hv₀, Units.val_one, Matrix.one_mul,
        (glOfAdicCompletion_def F n w q₀.1.out).2,
        shellTupleInsertEquiv_same_gef hv₀ e q₀ q']
    · rw [glOfAdicCompletion_val_snd_of_ne F n hwv₀ q₀.1.out, Matrix.mul_one]
      by_cases hwT₀ : w ∈ T₀
      · rw [finPlaceGL_shellTupleRep_of_mem_gef _ (Finset.mem_insert_of_mem hwT₀),
          finPlaceGL_shellTupleRep_of_mem_gef q' hwT₀,
          shellTupleInsertEquiv_ne_gef hv₀ hwv₀ hwT₀ _ e q₀ q']
      · have hnot : w ∉ insert v₀ T₀ := by simp [Finset.mem_insert, hwv₀, hwT₀]
        rw [finPlaceGL_shellTupleRep_of_notMem_gef _ hnot,
          finPlaceGL_shellTupleRep_of_notMem_gef q' hwT₀]

theorem sum_shellTuple_eq_prod_idealTerm_smul_gef {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {y₀ : finSmoothSubmodule π}
    (hy_sph : ∀ v ∉ S, y₀.1 ∈ sphericalEigenspace n v π (α v))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hTS : Disjoint T S)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (s : ℂ) :
    (∑ q : ShellTuple F n T e,
      normPower (glAdelicModulus F (glOfFiniteAdele F n (shellTupleRep T e q)))
        (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2) •
        finSmoothRep π (glOfFiniteAdele F n (shellTupleRep T e q)) y₀) =
      (∏ v ∈ T, idealTerm F (partialStandardLIdealCoeff S α) s (v.primeIdealPow (e v))) • y₀ := by
  revert hTS
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have huniq : Unique (ShellTuple F n ∅ e) :=
      ⟨⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩,
        fun q ↦ funext fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.prod_empty, one_smul]
    have hrep1 : shellTupleRep (F := F) (n := n) ∅ e default = 1 := by
      apply Units.ext; refine Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
      rw [shellTupleRep, finGLOfLocal_val_apply_gef, ite_eq_right (Finset.notMem_empty v)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [hrep1, map_one, glAdelicModulus_one, normPower_one_gef, one_smul, map_one]
    rfl
  | insert v₀ T₀ hv₀ ih =>
    intro hTS
    have hv₀S : v₀ ∉ S := Finset.disjoint_left.mp hTS (Finset.mem_insert_self v₀ T₀)
    have hT₀S : Disjoint T₀ S :=
      Finset.disjoint_of_subset_left (Finset.subset_insert v₀ T₀) hTS
    let z := s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2
    rw [← (shellTupleInsertEquiv_gef (F := F) (n := n) hv₀ e).sum_comp,
      Fintype.sum_prod_type_right]
    have hstep : ∀ q' : ShellTuple F n T₀ e,
        (∑ q₀ : ShellFiber F n e v₀,
          normPower (glAdelicModulus F (glOfFiniteAdele F n
            (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q'))))) z •
            finSmoothRep π (glOfFiniteAdele F n
              (shellTupleRep (insert v₀ T₀) e
                (shellTupleInsertEquiv_gef hv₀ e (q₀, q')))) y₀) =
          idealTerm F (partialStandardLIdealCoeff S α) s (v₀.primeIdealPow (e v₀)) •
            (normPower (glAdelicModulus F (glOfFiniteAdele F n (shellTupleRep T₀ e q'))) z •
              finSmoothRep π (glOfFiniteAdele F n (shellTupleRep T₀ e q')) y₀) := fun q' ↦ by
      let A := glOfFiniteAdele F n (shellTupleRep T₀ e q')
      have hterm : ∀ q₀ : ShellFiber F n e v₀,
          normPower (glAdelicModulus F (glOfFiniteAdele F n
            (shellTupleRep (insert v₀ T₀) e (shellTupleInsertEquiv_gef hv₀ e (q₀, q'))))) z •
            finSmoothRep π (glOfFiniteAdele F n
              (shellTupleRep (insert v₀ T₀) e
                (shellTupleInsertEquiv_gef hv₀ e (q₀, q')))) y₀ =
          normPower (glAdelicModulus F A) z •
            finSmoothRep π A
              (normPower ‖Matrix.det q₀.1.out.val‖ z •
                finSmoothRep π (glOfAdicCompletion F n v₀ q₀.1.out) y₀) := fun q₀ ↦ by
        rw [glOfFiniteAdele_shellTupleRep_insert_gef hv₀ e q₀ q', glAdelicModulus_mul,
          normPower_mul_gef (glAdelicModulus_pos F A) (glAdelicModulus_pos F _),
          glAdelicModulus_glOfAdicCompletion, map_mul, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_smul, smul_smul]
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← _root_.map_sum,
        Finset.sum_coe_sort (integralDetShellCosets F n v₀ (e v₀))
          (fun q₀ ↦ normPower ‖Matrix.det q₀.out.val‖ z •
            finSmoothRep π (glOfAdicCompletion F n v₀ q₀.out) y₀),
        finSmoothRep_shell_sum_eq_idealTerm_smul π S α hv₀S (hy_sph v₀ hv₀S) (e v₀) s,
        ContinuousLinearMap.map_smul, smul_comm]
    rw [Finset.sum_congr rfl fun q' _ ↦ hstep q', ← Finset.smul_sum, ih hT₀S, smul_smul,
      Finset.prod_insert hv₀]

end MultiPlaceShellSums

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
