module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.RankinSelbergEuler
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
public import TauCeti.NumberTheory.LSeries.Landau

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import TauCeti.NumberTheory.NumberField.Global.RayClass.MainTerm

/-!
# Rankin--Selberg Convergence, Landau Extension, Partial Dedekind Zeta, and Simple Poles

This module develops the global analytic continuation, Landau abscissa extension, partial
Dedekind zeta poles, and Petersson $L^2$ residue criteria for unramified partial Rankin--Selberg
Euler products over a number field `F`:

1. **Cauchy--Schwarz convergence & Landau extension**: ideal-term Cauchy--Schwarz comparison
   `sum_norm_idealTerm_sq_le_mul`, absolute convergence for $\mathrm{Re}(s) > 2$ under local Satake
   bounds $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$, exact global log-to-Euler identity
   `exp_tsum_globalRankinLogTerm_eq_partialRankinDirichlet`, Landau extension
   `abscissaOfAbsConv_self_le_one_of_differentiableOn` to $\mathrm{Re}(s) > 1$, mixed convergence
   `summable_unramifiedRankin_of_one_lt_re`, and the converse local bound
   `norm_satake_le_sqrt_of_one_lt_re_abscissa` ($\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$
   from $\sigma_a \le 1$).
2. **Partial Dedekind zeta simple pole and residue**: analytic continuation
   `dedekindZetaHalfPlane` and `partialDedekindZetaHalfPlane` on
   $\{s \in \mathbb{C} \mid 1 - 1/[F : \mathbb{Q}] < \mathrm{Re}(s)\}$, exact simple pole
   (`meromorphicOrderAt ... 1 = -1`) with positive residue `partialDedekindZetaResidue F S`, and
   full-plane rational specialization `partialDedekindZetaRat`.
3. **Petersson $L^2$ positivity, Schur orthogonality, and simple-pole characterization**:
   Hermitian symmetry and positivity of `AutomorphicForm.automorphicL2Inner`, Hecke--Schur
   orthogonality `automorphicL2Inner_eq_zero_of_distinct_hecke`, the pole-vs-holomorphy criterion
   `rankinSelberg_pole_iff_residue_ne_zero`, and self-dual residue positivity
   `residue_pos_of_meromorphicOrderAt_neg_one_of_self_dual`.
-/

public section

namespace JacquetShalika

open Complex Finset Filter IsDedekindDomain MeasureTheory MvPolynomial NumberField
open scoped BigOperators ComplexOrder NNReal Topology nonZeroDivisors

private def pnatFiberEquiv {α : Type*} (p : α) :
    ℕ+ ≃ ↥((Prod.fst : α × ℕ+ → α) ⁻¹' ({p} : Set α)) where
  toFun m := ⟨(p, m), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl

/-! ### Section 1: Cauchy--Schwarz Convergence, Log Identity, and Landau Extension -/

section ConvergenceAndLandau

/-- Cauchy--Schwarz comparison for partial Rankin--Selberg ideal terms on any `Finset`. -/
theorem sum_norm_idealTerm_sq_le_mul (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (J : Finset (Ideal (𝓞 F))⁰) :
    (∑ I ∈ J, ‖TauCeti.idealTerm F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s I‖) ^ 2 ≤
      (∑ I ∈ J, (TauCeti.idealTerm F
          (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
          (s.re : ℂ) I).re) *
        (∑ I ∈ J, (TauCeti.idealTerm F
          (unramifiedRankinEulerData F B (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction
          (s.re : ℂ) I).re) := by
  have hterm : ∀ I : (Ideal (𝓞 F))⁰,
      ‖TauCeti.idealTerm F (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s I‖ ≤
        Real.sqrt (TauCeti.idealTerm F
            (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
            (s.re : ℂ) I).re *
          Real.sqrt (TauCeti.idealTerm F
            (unramifiedRankinEulerData F B (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction
            (s.re : ℂ) I).re := by
    intro I
    have hpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
        (nonZeroDivisors.coe_ne_zero I)))
    have hre_of : ∀ {m : ℕ} (C : HeightOneSpectrum (𝓞 F) → Fin m → ℂ),
        (TauCeti.idealTerm F (unramifiedRankinEulerData F C (fun p j ↦ star (C p j))
          S).toIdealArithmeticFunction (s.re : ℂ) I).re =
          (unramifiedRankinEulerData F C (fun p j ↦ star (C p j)) S I).re /
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ s.re := fun C ↦ by
      rw [TauCeti.idealTerm_def, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le,
        Complex.div_ofReal_re]
    rw [TauCeti.norm_idealTerm, hre_of A, hre_of B]
    have hnnA : 0 ≤ (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S I).re := by
      simpa using (Complex.le_def.mp (unramifiedRankinEulerData_self_star_nonneg F A S I)).1
    have hden_pos : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ s.re := Real.rpow_pos_of_pos hpos _
    rw [← Real.sqrt_mul (div_nonneg hnnA hden_pos.le)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_mul_div_comm, ← sq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply,
      unramifiedRankinEulerData_apply]
    split_ifs
    · exact norm_unramifiedRSCoeff_sq_le A B I.1
    · simp
  have hsq_le := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_le_sum fun I (_ : I ∈ J) ↦ hterm I) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
    (fun I ↦ Real.sqrt (TauCeti.idealTerm F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction (s.re : ℂ) I).re)
    (fun I ↦ Real.sqrt (TauCeti.idealTerm F (unramifiedRankinEulerData F B
      (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction (s.re : ℂ) I).re)
  have hsq_of : ∀ {m : ℕ} (C : HeightOneSpectrum (𝓞 F) → Fin m → ℂ), ∀ I ∈ J,
      Real.sqrt (TauCeti.idealTerm F (unramifiedRankinEulerData F C
        (fun p j ↦ star (C p j)) S).toIdealArithmeticFunction (s.re : ℂ) I).re ^ 2 =
        (TauCeti.idealTerm F (unramifiedRankinEulerData F C
          (fun p j ↦ star (C p j)) S).toIdealArithmeticFunction (s.re : ℂ) I).re :=
    fun C I _ ↦ Real.sq_sqrt <| by
      simpa using (Complex.le_def.mp (TauCeti.idealTerm_nonneg F
        (unramifiedRankinEulerData_self_star_nonneg F C S I) s.re)).1
  calc (∑ I ∈ J, ‖TauCeti.idealTerm F
          (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s I‖) ^ 2
      ≤ (∑ I ∈ J, Real.sqrt _ * Real.sqrt _) ^ 2 := hsq_le
    _ ≤ (∑ I ∈ J, Real.sqrt _ ^ 2) * (∑ I ∈ J, Real.sqrt _ ^ 2) := hcs
    _ = _ := by rw [Finset.sum_congr rfl (hsq_of A), Finset.sum_congr rfl (hsq_of B)]

/-- Convergence and Cauchy--Schwarz norm bound for `partialRankinDirichlet F A B S s` whenever
both self-dual ideal series for `A` and `B` converge at `s.re`. -/
theorem summable_idealTerm_unramifiedRankin_of_self_summable (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (hA : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
      (s.re : ℂ)))
    (hB : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F B (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction
      (s.re : ℂ))) :
    Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s) ∧
      LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) s ∧
      ‖partialRankinDirichlet F A B S s‖ ^ 2 ≤
        (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (s.re : ℂ)).re *
          (partialRankinDirichlet F B (fun p j ↦ star (B p j)) S (s.re : ℂ)).re := by
  let DA := (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
  let DB := (unramifiedRankinEulerData F B (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction
  let DAB := (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction
  have hAre : Summable (fun I ↦ (TauCeti.idealTerm F DA (s.re : ℂ) I).re) :=
    Complex.reCLM.summable hA
  have hBre : Summable (fun I ↦ (TauCeti.idealTerm F DB (s.re : ℂ) I).re) :=
    Complex.reCLM.summable hB
  have hnnA : ∀ I, 0 ≤ (TauCeti.idealTerm F DA (s.re : ℂ) I).re := fun I ↦ by
    simpa [DA, RCLike.star_def] using (Complex.le_def.mp
      (TauCeti.idealTerm_nonneg F (unramifiedRankinEulerData_self_star_nonneg F A S I) s.re)).1
  have hnnB : ∀ I, 0 ≤ (TauCeti.idealTerm F DB (s.re : ℂ) I).re := fun I ↦ by
    simpa [DB, RCLike.star_def] using (Complex.le_def.mp
      (TauCeti.idealTerm_nonneg F (unramifiedRankinEulerData_self_star_nonneg F B S I) s.re)).1
  let SA : ℝ := ∑' I, (TauCeti.idealTerm F DA (s.re : ℂ) I).re
  let SB : ℝ := ∑' I, (TauCeti.idealTerm F DB (s.re : ℂ) I).re
  have hSA : 0 ≤ SA := tsum_nonneg hnnA
  have hSB : 0 ≤ SB := tsum_nonneg hnnB
  have hJ_le : ∀ J : Finset (Ideal (𝓞 F))⁰,
      ∑ I ∈ J, ‖TauCeti.idealTerm F DAB s I‖ ≤ Real.sqrt (SA * SB) := fun J ↦
    Real.le_sqrt_of_sq_le ((sum_norm_idealTerm_sq_le_mul F A B S s J).trans
      (mul_le_mul (hAre.sum_le_tsum J fun I _ ↦ hnnA I) (hBre.sum_le_tsum J fun I _ ↦ hnnB I)
        (Finset.sum_nonneg fun I _ ↦ hnnB I) hSA))
  have hnorm_summ : Summable (fun I ↦ ‖TauCeti.idealTerm F DAB s I‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hJ_le
  have hsAB : Summable (TauCeti.idealTerm F DAB s) := hnorm_summ.of_norm
  have hnorm_L : ‖partialRankinDirichlet F A B S s‖ ≤ Real.sqrt (SA * SB) := by
    rw [partialRankinDirichlet_def, TauCeti.LSeries_normCoeff F hsAB]
    exact (norm_tsum_le_tsum_norm hnorm_summ).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hJ_le)
  have hSA_eq : SA = (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (s.re : ℂ)).re := by
    rw [partialRankinDirichlet_def,
      TauCeti.LSeries_normCoeff F hA]; exact (Complex.reCLM.map_tsum hA).symm
  have hSB_eq : SB = (partialRankinDirichlet F B (fun p j ↦ star (B p j)) S (s.re : ℂ)).re := by
    rw [partialRankinDirichlet_def,
      TauCeti.LSeries_normCoeff F hB]; exact (Complex.reCLM.map_tsum hB).symm
  refine ⟨hsAB, TauCeti.LSeriesSummable_normCoeff F hsAB, ?_⟩
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_L 2
  rwa [Real.sq_sqrt (mul_nonneg hSA hSB), hSA_eq, hSB_eq] at hpow

/-- Absolute ideal-term summability of the self-dual series for $\mathrm{Re}(s) > 2$ under the
local Satake bound $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$. -/
theorem summable_idealTerm_self_of_two_lt_re (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : 2 < s.re) :
    Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction s) := by
  classical
  let D := unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S
  rw [TauCeti.summable_idealTerm_iff_of_re_eq_re F (s' := (s.re : ℂ)) (by simp)]
  have hlog_summ : Summable (globalSelfLogRealTerm F A S s.re) :=
    summable_globalSelfLogRealTerm_of_two_lt F A S hA hs
  let M : ℝ := Real.exp (∑' pm, globalSelfLogRealTerm F A S s.re pm)
  refine Summable.of_norm ?_
  refine summable_of_sum_le (c := M) (fun _ ↦ norm_nonneg _) fun J ↦ ?_
  let J' : Finset (Ideal (𝓞 F))⁰ :=
    J.filter (fun I ↦ Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F))))
  have hJ'_eq : ∑ I ∈ J, ‖TauCeti.idealTerm F D.toIdealArithmeticFunction (s.re : ℂ) I‖ =
      ∑ I ∈ J', ‖TauCeti.idealTerm F D.toIdealArithmeticFunction (s.re : ℂ) I‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not J
      (fun I ↦ Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F))))]
    have hzero : ∑ I ∈ J.filter (fun (I : (Ideal (𝓞 F))⁰) ↦
        ¬ Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))),
        ‖TauCeti.idealTerm F D.toIdealArithmeticFunction (s.re : ℂ) I‖ = 0 := by
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      have hnp := (Finset.mem_filter.mp hI).2
      rw [TauCeti.norm_idealTerm]
      dsimp only [D]
      rw [unramifiedRankinEulerData_apply, ite_eq_right hnp, norm_zero, zero_div]
    rw [hzero, add_zero]
  rw [hJ'_eq]
  let P0 : Finset (HeightOneSpectrum (𝓞 F)) := J'.biUnion fun I ↦ idealPrimeSupport I.1
  have hP0_notS : ∀ p ∈ P0, p ∉ S := by
    intro p hp hpS
    simp only [P0, Finset.mem_biUnion] at hp
    rcases hp with ⟨I, hI_mem, hpI⟩
    have hIprime := (Finset.mem_filter.mp hI_mem).2
    have hle : I.1 ≤ p.asIdeal :=
      (mem_idealPrimeSupport_iff_le (nonZeroDivisors.coe_ne_zero I) p).mp hpI
    exact (Ideal.isPrimeTo_iff.mp hIprime).2 p hpS (Ideal.dvd_iff_le.mpr hle)
  let K : ℕ := J'.sup fun I ↦ P0.sup fun p ↦ idealPrimeOrd I.1 p
  let toExp : (Ideal (𝓞 F))⁰ → (p : HeightOneSpectrum (𝓞 F)) → p ∈ P0 → ℕ :=
    fun I p _ ↦ idealPrimeOrd I.1 p
  have htoExp_inj : Set.InjOn toExp (J' : Set (Ideal (𝓞 F))⁰) := by
    intro I₁ hI₁ I₂ hI₂ heq
    apply Subtype.ext
    refine eq_of_idealPrimeOrd_eq (nonZeroDivisors.coe_ne_zero I₁)
      (nonZeroDivisors.coe_ne_zero I₂) fun p ↦ ?_
    by_cases hp : p ∈ P0
    · exact congrFun (congrFun heq p) hp
    · have hp₁ : p ∉ idealPrimeSupport I₁.1 := fun h ↦
        hp (Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_coe.mp hI₁, h⟩)
      have hp₂ : p ∉ idealPrimeSupport I₂.1 := fun h ↦
        hp (Finset.mem_biUnion.mpr ⟨I₂, Finset.mem_coe.mp hI₂, h⟩)
      rw [not_ne_iff.mp (mt (mem_idealPrimeSupport_iff I₁.1 p).mpr hp₁),
        not_ne_iff.mp (mt (mem_idealPrimeSupport_iff I₂.1 p).mpr hp₂)]
  let f : HeightOneSpectrum (𝓞 F) → ℕ → ℝ := fun p k ↦
    (unramifiedRSCoeff A (fun q j ↦ star (A q j)) (p.asIdeal ^ k)).re /
      (Ideal.absNorm p.asIdeal : ℝ) ^ (s.re * (k : ℝ))
  have hf_nn : ∀ p k, 0 ≤ f p k := fun p k ↦ by
    refine div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simpa using (Complex.le_def.mp (unramifiedRSCoeff_self_star_nonneg A (p.asIdeal ^ k))).1
  have hterm_eq : ∀ I ∈ J',
      ‖TauCeti.idealTerm F D.toIdealArithmeticFunction (s.re : ℂ) I‖ =
        ∏ p ∈ P0.attach, f p.1 (toExp I p.1 p.2) := by
    intro I hI
    have hIprime : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F))) :=
      (Finset.mem_filter.mp hI).2
    have hI_prod : (I : Ideal (𝓞 F)) = ∏ p ∈ P0, p.asIdeal ^ idealPrimeOrd I.1 p := by
      have hsub : idealPrimeSupport I.1 ⊆ P0 := fun p hp ↦
        Finset.mem_biUnion.mpr ⟨I, hI, hp⟩
      rw [← Finset.prod_subset hsub (fun p _ hp ↦ by
        have hp0 : idealPrimeOrd I.1 p = 0 :=
          not_ne_iff.mp (mt (mem_idealPrimeSupport_iff I.1 p).mpr hp)
        rw [hp0, pow_zero, Ideal.one_eq_top])]
      exact (prod_idealPrimeSupport_pow_idealPrimeOrd (nonZeroDivisors.coe_ne_zero I)).symm
    have hmult := (unramifiedRankinBaseData F A (fun p j ↦ star (A p j))).isMultiplicative
      |>.map_prod_pow P0 (idealPrimeOrd I.1) I hI_prod
    have habs : Ideal.absNorm (I : Ideal (𝓞 F)) =
        ∏ p ∈ P0, Ideal.absNorm p.asIdeal ^ idealPrimeOrd I.1 p := by
      conv_lhs => rw [hI_prod]
      rw [map_prod Ideal.absNorm]
      refine Finset.prod_congr rfl fun p _ ↦ map_pow Ideal.absNorm p.asIdeal _
    rw [TauCeti.norm_idealTerm, Complex.ofReal_re]
    dsimp only [D]
    rw [unramifiedRankinEulerData_apply]
    simp only [hIprime, ↓reduceIte]
    have hD_norm : ‖unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1‖ =
        (unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1).re := by
      have hnonneg : (0 : ℂ) ≤ unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1 := by
        simpa [RCLike.star_def] using unramifiedRSCoeff_self_star_nonneg A I.1
      have hle := Complex.le_def.mp hnonneg
      rw [Complex.norm_def, Complex.normSq_apply, ← hle.2, Complex.zero_im, mul_zero, add_zero,
        ← sq, Real.sqrt_sq (by simpa using hle.1)]
    rw [hD_norm]
    have hprod_re : (unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1).re =
        ∏ p ∈ P0, (unramifiedRSCoeff A (fun q j ↦ star (A q j))
          (p.asIdeal ^ idealPrimeOrd I.1 p)).re := by
      have hbase : (unramifiedRSCoeff A (fun p j ↦ star (A p j)) I.1).re =
          (unramifiedRankinBaseData F A (fun p j ↦ star (A p j)) I).re := by
        simp [unramifiedRankinBaseData_apply]
      rw [hbase, hmult]
      have hreal : ∀ p ∈ P0, (unramifiedRankinBaseData F A (fun q j ↦ star (A q j))
          ⟨p.asIdeal ^ idealPrimeOrd I.1 p,
            mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ p.ne_bot)⟩) =
          (((unramifiedRSCoeff A (fun q j ↦ star (A q j))
            (p.asIdeal ^ idealPrimeOrd I.1 p)).re : ℝ) : ℂ) := fun p _ ↦ by
        have hnonneg : (0 : ℂ) ≤ unramifiedRSCoeff A (fun q j ↦ star (A q j))
            (p.asIdeal ^ idealPrimeOrd I.1 p) := by
          simpa [RCLike.star_def] using
            unramifiedRSCoeff_self_star_nonneg A (p.asIdeal ^ idealPrimeOrd I.1 p)
        rw [unramifiedRankinBaseData_apply]
        exact Complex.ext rfl (by simpa using (Complex.le_def.mp hnonneg).2.symm)
      rw [Finset.prod_congr rfl hreal, ← Complex.ofReal_prod, Complex.ofReal_re]
    have habs_rpow : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ s.re =
        ∏ p ∈ P0, (Ideal.absNorm p.asIdeal : ℝ) ^ (s.re * (idealPrimeOrd I.1 p : ℝ)) := by
      rw [habs]
      push_cast
      have hprod_rpow : ∀ P : Finset (HeightOneSpectrum (𝓞 F)),
          (∏ p ∈ P, (Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I.1 p) ^ s.re =
            ∏ p ∈ P, ((Ideal.absNorm p.asIdeal : ℝ) ^ idealPrimeOrd I.1 p) ^ s.re := by
        intro P
        induction P using Finset.induction_on with
        | empty => simp [Real.one_rpow]
        | insert p P hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp, Real.mul_rpow (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ by positivity), ih]
      rw [hprod_rpow P0]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one
          (NumberField.HeightOneSpectrum.one_lt_absNorm p))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]
    rw [hprod_re, habs_rpow, ← Finset.prod_div_distrib, ← Finset.prod_attach P0]
  have hsum_J'_le : ∑ I ∈ J', ‖TauCeti.idealTerm F D.toIdealArithmeticFunction (s.re : ℂ) I‖ ≤
      ∏ p ∈ P0, ∑ k ∈ Finset.range (K + 1), f p k := by
    rw [Finset.sum_congr rfl hterm_eq,
      Finset.prod_sum P0 (fun _ ↦ Finset.range (K + 1)) f]
    refine Finset.sum_le_sum_of_injOn toExp htoExp_inj ?_ (fun _ _ ↦ le_rfl)
      (fun e _ _ ↦ Finset.prod_nonneg fun p _ ↦ hf_nn p.1 _)
    rw [Finset.image_subset_iff]
    intro I hI
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.le_sup (f := fun p ↦ idealPrimeOrd I.1 p) hp).trans
      (Finset.le_sup (f := fun I ↦ P0.sup fun p ↦ idealPrimeOrd I.1 p) hI)
  have hfac_le : ∀ p ∈ P0, ∑ k ∈ Finset.range (K + 1), f p k ≤
      Real.exp (∑' m : ℕ+, ‖satakePowerSum (A p) m.1‖ ^ 2 / (m.1 : ℝ) *
        ((Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)) ^ m.1) := by
    intro p hp
    have hpS := hP0_notS p hp
    have hp_pos : 0 < (Ideal.absNorm p.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
    let r : ℝ := (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hb_r : ∀ i j : Fin n, ‖A p i * star (A p j)‖ * r < 1 := by
      intro i j
      rw [norm_mul, norm_star]
      have hAi := hA p hpS i
      have hAj := hA p hpS j
      have hmul : ‖A p i‖ * ‖A p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        calc ‖A p i‖ * ‖A p j‖
            ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) *
                (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul hAi hAj (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
          _ = (Ideal.absNorm p.asIdeal : ℝ) := by
              rw [← Real.rpow_add hp_pos]; norm_num
      have hlt : (Ideal.absNorm p.asIdeal : ℝ) * r < 1 := by
        dsimp [r]
        rw [show (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) =
            (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + -s.re) by
              rw [Real.rpow_add hp_pos, Real.rpow_one]]
        exact Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p) (by linarith)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmul hr_nn) hlt
    have hHasSum_C := hasSum_hsymm_mul_pow_complex (A p) (fun j ↦ star (A p j))
      (z := (r : ℂ)) fun i j ↦ by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn] using hb_r i j
    have hf_eq : ∀ k : ℕ, ((f p k : ℝ) : ℂ) =
        aeval (fun q : Fin n × Fin n ↦ A p q.1 * star (A p q.2))
          (hsymm (Fin n × Fin n) ℂ k) * (r : ℂ) ^ k := by
      intro k
      rw [← unramifiedRSCoeff_prime_pow A (fun q j ↦ star (A q j)) p k]
      have hreal : unramifiedRSCoeff A (fun q j ↦ star (A q j)) (p.asIdeal ^ k) =
          ((unramifiedRSCoeff A (fun q j ↦ star (A q j)) (p.asIdeal ^ k)).re : ℂ) := by
        have hnonneg : (0 : ℂ) ≤ unramifiedRSCoeff A (fun q j ↦ star (A q j))
            (p.asIdeal ^ k) := by
          simpa [RCLike.star_def] using unramifiedRSCoeff_self_star_nonneg A (p.asIdeal ^ k)
        exact Complex.ext rfl (by simpa using (Complex.le_def.mp hnonneg).2.symm)
      rw [hreal]
      have hrk : (Ideal.absNorm p.asIdeal : ℝ) ^ (s.re * (k : ℝ)) = (r ^ k)⁻¹ := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
        congr 1; ring
      dsimp [f]
      rw [hrk, div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    have hHasSum_R : HasSum (f p) (localRSFactor (A p) (r : ℂ)).re := by
      have h1 : HasSum (fun k ↦ ((f p k : ℝ) : ℂ).re)
          (localRankinEulerFactor (A p) (fun j ↦ star (A p j)) (r : ℂ)).re :=
        Complex.hasSum_re (hHasSum_C.congr_fun fun k ↦ hf_eq k)
      simpa only [Complex.ofReal_re, localRankinEulerFactor_self_star] using h1
    have hsum_le : ∑ k ∈ Finset.range (K + 1), f p k ≤ (localRSFactor (A p) (r : ℂ)).re :=
      sum_le_hasSum (Finset.range (K + 1)) (fun k _ ↦ hf_nn p k) hHasSum_R
    have hlog := real_log_norm_localRSFactor (A p) hr_nn hb_r
    have hnorm_eq : (localRSFactor (A p) (r : ℂ)).re = ‖localRSFactor (A p) (r : ℂ)‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, hlog.2.2.1, mul_zero, add_zero, ← sq,
        Real.sqrt_sq (by linarith [hlog.2.1])]
    have hexp_eq : ‖localRSFactor (A p) (r : ℂ)‖ =
        Real.exp (∑' m : ℕ+, ‖satakePowerSum (A p) m.1‖ ^ 2 / (m.1 : ℝ) * r ^ m.1) := by
      rw [← hlog.2.2.2, Real.exp_log (by linarith [hlog.2.1, hnorm_eq])]
    rwa [hnorm_eq, hexp_eq] at hsum_le
  have hprod_le : ∏ p ∈ P0, ∑ k ∈ Finset.range (K + 1), f p k ≤ M := by
    have h1 := Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ hf_nn p k) hfac_le
    rw [← Real.exp_sum] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    let P0_sub : Finset {p : HeightOneSpectrum (𝓞 F) // p ∉ S} :=
      P0.attach.map
        { toFun := fun (p : ↥P0) ↦
            (⟨p.1, hP0_notS p.1 p.2⟩ : {q : HeightOneSpectrum (𝓞 F) // q ∉ S})
          inj' := fun {a b} h ↦ Subtype.ext
            (congrArg (Subtype.val : {q : HeightOneSpectrum (𝓞 F) // q ∉ S} → _) h) }
    have hsum_eq :
        ∑ p ∈ P0, (∑' m : ℕ+, ‖satakePowerSum (A p) m.1‖ ^ 2 / (m.1 : ℝ) *
          ((Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)) ^ m.1) =
          ∑ p ∈ P0_sub, ∑' m : ℕ+, globalSelfLogRealTerm F A S s.re (p, m) := by
      rw [Finset.sum_map, ← Finset.sum_attach P0]
      refine Finset.sum_congr rfl fun p _ ↦ tsum_congr fun m ↦ ?_
      exact (globalSelfLogRealTerm_def F A S s.re (⟨p.1, hP0_notS p.1 p.2⟩, m)).symm
    rw [hsum_eq]
    have hprod_hasSum :
        HasSum (fun p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} ↦
            ∑' m : ℕ+, globalSelfLogRealTerm F A S s.re (p, m))
          (∑' pm, globalSelfLogRealTerm F A S s.re pm) := by
      refine (hlog_summ.hasSum.tsum_fiberwise Prod.fst).congr_fun fun p ↦ ?_
      rw [← Equiv.tsum_eq (pnatFiberEquiv p) (fun b ↦ globalSelfLogRealTerm F A S s.re b.1)]
      exact tsum_congr fun _ ↦ rfl
    rw [← hprod_hasSum.tsum_eq]
    exact hprod_hasSum.summable.sum_le_tsum P0_sub (fun _ _ ↦ tsum_nonneg fun _ ↦
      globalSelfLogRealTerm_nonneg F A S s.re _)
  exact hsum_J'_le.trans hprod_le

/-- Convergence for $\mathrm{Re}(s) > 2$ of any mixed partial Rankin--Selberg Euler product under
the local Satake bound $\|A(\mathfrak{p})_i\|, \|B(\mathfrak{p})_j\| \le q_\mathfrak{p}^{1/2}$. -/
theorem summable_idealTerm_unramifiedRankin_of_two_lt_re (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n₁, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ p ∉ S, ∀ j : Fin n₂, ‖B p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : 2 < s.re) :
    Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s) ∧
      LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) s ∧
      ‖partialRankinDirichlet F A B S s‖ ^ 2 ≤
        (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (s.re : ℂ)).re *
          (partialRankinDirichlet F B (fun p j ↦ star (B p j)) S (s.re : ℂ)).re :=
  summable_idealTerm_unramifiedRankin_of_self_summable F A B S s
    (summable_idealTerm_self_of_two_lt_re F A S hA (by simpa using hs))
    (summable_idealTerm_self_of_two_lt_re F B S hB (by simpa using hs))

/-- Global log-to-Euler exponential identity connecting `globalRankinLogTerm`,
`partialRankinEulerProd`, and `partialRankinDirichlet` whenever the ideal and log series converge.
-/
theorem exp_tsum_globalRankinLogTerm_eq_partialRankinDirichlet
    (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {s : ℂ}
    (hs : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s))
    (hA_log : Summable (globalSelfLogRealTerm F A S s.re))
    (hB_log : Summable (globalSelfLogRealTerm F B S s.re))
    (hb : ∀ p ∉ S, ∀ i : Fin n₁, ∀ j : Fin n₂,
      ‖A p i * B p j * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1) :
    Complex.exp (∑' pm, globalRankinLogTerm F A B S s pm) = partialRankinDirichlet F A B S s ∧
      partialRankinEulerProd F A B S s = partialRankinDirichlet F A B S s ∧
      partialRankinDirichlet F A B S s ≠ 0 := by
  classical
  have hlog_summ : Summable (globalRankinLogTerm F A B S s) :=
    summable_globalRankinLogTerm_of_self_summable F A B S s hA_log hB_log
  let flog : HeightOneSpectrum (𝓞 F) → ℂ := fun p ↦
    @dite _ (p ∈ S) (Classical.dec _) (fun _ ↦ 0)
      (fun hp ↦ ∑' m : ℕ+, globalRankinLogTerm F A B S s (⟨p, hp⟩, m))
  have hsub_hasSum :
      HasSum (flog ∘ Subtype.val : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} → ℂ)
        (∑' pm, globalRankinLogTerm F A B S s pm) := by
    refine (hlog_summ.hasSum.tsum_fiberwise Prod.fst).congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, flog]
    rw [dite_eq_right p.2]
    exact (tsum_congr fun _ ↦ rfl).trans
      (Equiv.tsum_eq (pnatFiberEquiv p) (fun b ↦ globalRankinLogTerm F A B S s b.1))
  have hflog_zero : ∀ p : HeightOneSpectrum (𝓞 F),
      p ∉ Set.range (Subtype.val : {p // p ∉ S} → HeightOneSpectrum (𝓞 F)) → flog p = 0 := by
    intro p hp
    have hpS : p ∈ S := by_contra fun h ↦ hp ⟨⟨p, h⟩, rfl⟩
    exact dite_eq_left hpS
  have hflog_hasSum : HasSum flog (∑' pm, globalRankinLogTerm F A B S s pm) :=
    (Function.Injective.hasSum_iff Subtype.coe_injective hflog_zero).mp hsub_hasSum
  have hexp_prod : HasProd (Complex.exp ∘ flog)
      (Complex.exp (∑' pm, globalRankinLogTerm F A B S s pm)) := hflog_hasSum.cexp
  have hexp_eq : Complex.exp ∘ flog = fun p : HeightOneSpectrum (𝓞 F) ↦
      @ite _ (p ∈ S) (Classical.dec _) 1
        (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) := by
    ext p
    by_cases hp : p ∈ S
    · simp only [Function.comp_apply, flog, hp, ↓reduceDIte, ↓reduceIte, Complex.exp_zero]
    · simp only [Function.comp_apply, flog, hp, ↓reduceDIte, ↓reduceIte]
      have hzero : localRankinLogTerm (A p) (B p) 0 ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) = 0 :=
        localRankinLogTerm_zero _ _ _
      have htsum_eq : (∑' m : ℕ+, globalRankinLogTerm F A B S s (⟨p, hp⟩, m)) =
          ∑' m : ℕ, localRankinLogTerm (A p) (B p) m ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := by
        have hloc_sum : Summable (fun m : ℕ ↦
            localRankinLogTerm (A p) (B p) m ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) :=
          (hasSum_localRankinLogTerm (A p) (B p) (hb p hp)).summable
        rw [hloc_sum.tsum_eq_zero_add, hzero, zero_add, ← tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦
          localRankinLogTerm (A p) (B p) m ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))]
        exact tsum_congr fun m ↦ globalRankinLogTerm_def F A B S s (⟨p, hp⟩, m)
      rw [htsum_eq]
      exact exp_tsum_localRankinLogTerm_eq (A p) (B p) (hb p hp)
  have hprod_dir := hasProd_localRankinEulerFactor_eq_partialRankinDirichlet F A B S hs hb
  rw [hexp_eq] at hexp_prod
  have heq : Complex.exp (∑' pm, globalRankinLogTerm F A B S s pm) =
      partialRankinDirichlet F A B S s := hexp_prod.unique hprod_dir.1
  exact ⟨heq, hprod_dir.2, heq ▸ Complex.exp_ne_zero _⟩

/-- Self-dual abscissa of absolute convergence is at most $2$ whenever
$\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$ outside $S$. -/
theorem abscissaOfAbsConv_self_le_two (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤ 2 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    TauCeti.LSeriesSummable_normCoeff F
      (summable_idealTerm_self_of_two_lt_re F A S hA (by simpa using hy))

/-- **Landau Extension to $\mathrm{Re}(s) > 1$**: if the self-dual partial Rankin--Selberg series
for `A` extends holomorphically to `{s : ℂ | 1 < s.re}` and agrees with `partialRankinDirichlet`
for $\mathrm{Re}(s) > 2$, then its abscissa of absolute convergence is $\le 1$. -/
theorem abscissaOfAbsConv_self_le_one_of_differentiableOn (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L {s : ℂ | 1 < s.re})
    (hL_eq : ∀ s : ℂ, 2 < s.re → L s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s) :
    LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤
        1 := by
  let a := TauCeti.normCoeff F
    (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
  have ha : ∀ m : ℕ, 0 ≤ (a : ℕ → ℂ) m :=
    normCoeff_unramifiedRankinEulerData_self_star_nonneg F A S
  have hle2 : LSeries.abscissaOfAbsConv a ≤ 2 := abscissaOfAbsConv_self_le_two F A S hA
  have hfin : LSeries.abscissaOfAbsConv a ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle2
    exact not_le.mpr (EReal.coe_lt_top 2) hle2
  have hL_eq' : ∀ s : ℂ, 1 < s.re → LSeries.abscissaOfAbsConv a < s.re → L s = LSeries a s := by
    intro s hs1 hsab
    let U : Set ℂ := {z : ℂ | (1 : ℝ) < z.re ∧ LSeries.abscissaOfAbsConv a < (z.re : EReal)}
    let cut : ℝ := if LSeries.abscissaOfAbsConv a = ⊥ then 1
      else max 1 (LSeries.abscissaOfAbsConv a).toReal
    have hU_eq : U = {z : ℂ | cut < z.re} := by
      ext z
      simp only [U, Set.mem_ofPred_eq]
      by_cases hbot : LSeries.abscissaOfAbsConv a = ⊥
      · simp [cut, hbot]
      · have hcoe : ((LSeries.abscissaOfAbsConv a).toReal : EReal) = LSeries.abscissaOfAbsConv a :=
          EReal.coe_toReal hfin hbot
        have hcut : cut = max 1 (LSeries.abscissaOfAbsConv a).toReal := ite_eq_right hbot
        rw [hcut, max_lt_iff]
        constructor
        · rintro ⟨hz1, hzab⟩
          refine ⟨hz1, ?_⟩
          rw [← hcoe] at hzab
          exact EReal.coe_lt_coe_iff.mp hzab
        · intro hz
          refine ⟨hz.1, ?_⟩
          rw [← hcoe]
          exact EReal.coe_lt_coe_iff.mpr hz.2
    have hU_open : IsOpen U := by
      rw [hU_eq]
      exact isOpen_lt continuous_const Complex.continuous_re
    have hU_conv : Convex ℝ U := by
      rw [hU_eq]
      exact convex_halfSpace_gt (Complex.reCLM.isLinear) _
    have hL_an : AnalyticOnNhd ℂ L U :=
      (hL_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono
        fun z hz ↦ by simp only [U, Set.mem_ofPred_eq] at hz; exact hz.1
    have ha_an : AnalyticOnNhd ℂ (LSeries a) U :=
      ((LSeries_differentiableOn a).mono fun z hz ↦ by
        simp only [U, Set.mem_ofPred_eq] at hz; exact hz.2).analyticOnNhd hU_open
    have h3U : (3 : ℂ) ∈ U := by
      refine ⟨by norm_num, lt_of_le_of_lt hle2 ?_⟩
      exact EReal.coe_lt_coe_iff.mpr (by norm_num : (2 : ℝ) < 3)
    have hev3 : L =ᶠ[𝓝 (3 : ℂ)] LSeries a := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
      rw [hL_eq z hz, partialRankinDirichlet_def]
    exact hL_an.eqOn_of_preconnected_of_eventuallyEq ha_an hU_conv.isPreconnected h3U hev3
      ⟨hs1, hsab⟩
  exact TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha hfin hL_diff hL_eq'

/-- Under holomorphic extension of both self-dual series $L^S(s, A \times \overline{A})$ and
$L^S(s, B \times \overline{B})$ to $\mathrm{Re}(s) > 1$, the mixed partial Rankin--Selberg series
$L^S(s, A \times B)$ converges absolutely for all $\mathrm{Re}(s) > 1$. -/
theorem summable_unramifiedRankin_of_one_lt_re (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n₁, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ p ∉ S, ∀ j : Fin n₂, ‖B p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {LA LB : ℂ → ℂ}
    (hLA_diff : DifferentiableOn ℂ LA {s : ℂ | 1 < s.re})
    (hLA_eq : ∀ s : ℂ, 2 < s.re → LA s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s)
    (hLB_diff : DifferentiableOn ℂ LB {s : ℂ | 1 < s.re})
    (hLB_eq : ∀ s : ℂ, 2 < s.re → LB s = partialRankinDirichlet F B (fun p j ↦ star (B p j)) S s)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s) ∧
      LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) s ∧
      ‖partialRankinDirichlet F A B S s‖ ^ 2 ≤
        (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S (s.re : ℂ)).re *
          (partialRankinDirichlet F B (fun p j ↦ star (B p j)) S (s.re : ℂ)).re := by
  have habA := abscissaOfAbsConv_self_le_one_of_differentiableOn F A S hA hLA_diff hLA_eq
  have habB := abscissaOfAbsConv_self_le_one_of_differentiableOn F B S hB hLB_diff hLB_eq
  have hLA_sum : LSeriesSummable (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction)
      (s.re : ℂ) :=
    _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt habA (EReal.coe_lt_coe_iff.mpr (by simpa using hs)))
  have hLB_sum : LSeriesSummable (TauCeti.normCoeff F
      (unramifiedRankinEulerData F B (fun p j ↦ star (B p j)) S).toIdealArithmeticFunction)
      (s.re : ℂ) :=
    _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt habB (EReal.coe_lt_coe_iff.mpr (by simpa using hs)))
  exact summable_idealTerm_unramifiedRankin_of_self_summable F A B S s
    (TauCeti.summable_idealTerm_of_nonneg F _ (unramifiedRankinEulerData_self_star_nonneg F A S)
      hLA_sum)
    (TauCeti.summable_idealTerm_of_nonneg F _ (unramifiedRankinEulerData_self_star_nonneg F B S)
      hLB_sum)

private lemma sq_le_of_summable_localRSCauchyCoeff_aux {q : ℝ} (hq : 1 < q) {n : ℕ}
    (α : Fin n → ℂ) {σ : ℝ}
    (hsum : Summable (fun m : ℕ ↦ localRSCauchyCoeff n α m * (q ^ (-σ)) ^ m))
    (hn_pos : 1 ≤ n) (i₀ : Fin n) (hi₀ : ∀ j : Fin n, ‖α j‖ ≤ ‖α i₀‖)
    (R₀ M ε r : ℝ) (hR₀ : R₀ = ‖α i₀‖ ^ 2) (hR₀_gt : q ^ σ < R₀)
    (hM : M = ∑' m : ℕ, localRSCauchyCoeff n α m * (q ^ (-σ)) ^ m) (hM_nn : 0 ≤ M)
    (hε_pos : 0 < ε) (hε_lt1 : ε < 1)
    (hε_le : ε ≤ 1 / ((2 : ℝ) ^ (n ^ 2) * (M + 1) + 1))
    (hr : r = (1 - ε) * R₀⁻¹) : False := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (Real.rpow_pos_of_pos hq_pos σ).le hR₀_gt
  have hr_pos : 0 < r := hr ▸ mul_pos (sub_pos.mpr hε_lt1) (inv_pos.mpr hR₀_pos)
  have hR₀r : R₀ * r = 1 - ε := by
    rw [hr, mul_comm R₀ _, mul_assoc, inv_mul_cancel₀ hR₀_pos.ne', mul_one]
  have hr_le : r ≤ q ^ (-σ) := by
    have hinv : R₀⁻¹ < q ^ (-σ) := by
      rw [Real.rpow_neg hq_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hq_pos σ) hR₀_gt
    have hr_lt_inv : r < R₀⁻¹ := by
      rw [hr]
      exact mul_lt_of_lt_one_left (inv_pos.mpr hR₀_pos) (sub_lt_self 1 hε_pos)
    exact (hr_lt_inv.trans hinv).le
  have hmax_r : ∀ j k : Fin n, ‖α j * star (α k)‖ * r < 1 := fun j k ↦ by
    rw [norm_mul, norm_star]
    have hjk : ‖α j‖ * ‖α k‖ ≤ R₀ := by
      simpa [hR₀, sq] using mul_le_mul (hi₀ j) (hi₀ k) (norm_nonneg _) (norm_nonneg _)
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hjk hr_pos.le).trans_eq hR₀r)
      (sub_lt_self 1 hε_pos)
  have hRS := hasSum_localRSCauchyCoeff_mul_pow α hr_pos.le hmax_r
  have hfC_r : Summable (fun m : ℕ ↦ localRSCauchyCoeff n α m * r ^ m) :=
    hsum.of_nonneg_of_le
      (fun m ↦ mul_nonneg (localRSCauchyCoeff_nonneg n α m) (pow_nonneg hr_pos.le m))
      fun m ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le m)
        (localRSCauchyCoeff_nonneg n α m)
  have htsum_le_M : (∑' m : ℕ, localRSCauchyCoeff n α m * r ^ m) ≤ M :=
    hM ▸ hfC_r.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr_pos.le hr_le m) (localRSCauchyCoeff_nonneg n α m)) hsum
  have hRS_re : ‖localRSFactor α (r : ℂ)‖ =
      ∑' m : ℕ, localRSCauchyCoeff n α m * r ^ m := by
    have hlog := real_log_norm_localRSFactor α hr_pos.le hmax_r
    have hre' : (localRSFactor α (r : ℂ)).re =
        ∑' m : ℕ, localRSCauchyCoeff n α m * r ^ m := by
      simpa [← Complex.ofReal_pow, Complex.ofReal_re] using (Complex.hasSum_re hRS).tsum_eq.symm
    rw [← hre', Complex.norm_def, Complex.normSq_apply, hlog.2.2.1, mul_zero, add_zero, ← sq,
      Real.sqrt_sq (by linarith [hlog.2.1])]
  have hfactor_lb : ∀ j k : Fin n, (1 / 2 : ℝ) < ‖(1 - α j * star (α k) * (r : ℂ))⁻¹‖ := by
    intro j k
    have h1 : ‖α j * star (α k) * (r : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hmax_r j k
    have hnorm_lt : ‖1 - α j * star (α k) * (r : ℂ)‖ < 2 :=
      (norm_sub_le _ _).trans_lt (by rw [norm_one]; linarith)
    have hne : ‖1 - α j * star (α k) * (r : ℂ)‖ ≠ 0 := fun h0 ↦ by
      have : α j * star (α k) * (r : ℂ) = 1 := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      rw [this, norm_one] at h1; exact lt_irrefl 1 h1
    rw [norm_inv, one_div]
    exact inv_strictAnti₀ (lt_of_le_of_ne (norm_nonneg _) hne.symm) hnorm_lt
  have hi₀_val : ‖(1 - α i₀ * star (α i₀) * (r : ℂ))⁻¹‖ = ε⁻¹ := by
    have hprod : α i₀ * star (α i₀) * (r : ℂ) = ((1 - ε : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hR₀, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal hR₀r
    rw [hprod, ← Complex.ofReal_one, ← Complex.ofReal_sub, sub_sub_cancel, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
  have hprod_lb : ((1 / 2 : ℝ) ^ (n ^ 2)) * ε⁻¹ ≤ ‖localRSFactor α (r : ℂ)‖ := by
    rw [← localRankinEulerFactor_self_star, localRankinEulerFactor_def, norm_prod]
    simp_rw [norm_prod]
    have hrow_ge : ∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤
        ∏ k : Fin n, ‖(1 - α j * star (α k) * (r : ℂ))⁻¹‖ := fun j ↦
      (by simp : (1 / 2 : ℝ) ^ n = ∏ _k : Fin n, (1 / 2 : ℝ)).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k _ ↦ (hfactor_lb j k).le)
    have hi₀_row : (1 / 2 : ℝ) ^ n * ε⁻¹ ≤
        ∏ k : Fin n, ‖(1 - α i₀ * star (α k) * (r : ℂ))⁻¹‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi₀_val, mul_comm ε⁻¹]
      have herase : (1 / 2 : ℝ) ^ (n - 1) ≤
          ∏ k ∈ Finset.univ.erase i₀, ‖(1 - α i₀ * star (α k) * (r : ℂ))⁻¹‖ :=
        (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin] : (1 / 2 : ℝ) ^ (n - 1) = _).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k _ ↦ (hfactor_lb i₀ k).le)
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le n 1)).trans herase)
        (inv_nonneg.mpr hε_pos.le)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (1 / 2 : ℝ) ^ (n * (n - 1)) ≤
        ∏ j ∈ Finset.univ.erase i₀, ∏ k : Fin n, ‖(1 - α j * star (α k) * (r : ℂ))⁻¹‖ :=
      (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm] :
        (1 / 2 : ℝ) ^ (n * (n - 1)) = _).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hrow_ge j)
    have hsq_id : n + n * (n - 1) = n ^ 2 := by nlinarith [Nat.sub_add_cancel hn_pos]
    calc (1 / 2 : ℝ) ^ (n ^ 2) * ε⁻¹
        = ((1 / 2 : ℝ) ^ n * ε⁻¹) * (1 / 2 : ℝ) ^ (n * (n - 1)) := by
          rw [← hsq_id, pow_add]; ring
      _ ≤ _ := mul_le_mul hi₀_row hrest (by positivity)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hM_big : M + 1 < (1 / 2 : ℝ) ^ (n ^ 2) * ε⁻¹ := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2) := by positivity
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2) * (M + 1) + 1 := by positivity
    have hinv_ge : (2 : ℝ) ^ (n ^ 2) * (M + 1) + 1 ≤ ε⁻¹ :=
      (le_inv_comm₀ hε_pos hden_pos).mp (by simpa only [one_div] using hε_le)
    rw [one_div, inv_pow]
    calc M + 1 < (M + 1) + ((2 : ℝ) ^ (n ^ 2))⁻¹ := by linarith [inv_pos.mpr hpos2]
      _ = ((2 : ℝ) ^ (n ^ 2))⁻¹ * ((2 : ℝ) ^ (n ^ 2) * (M + 1) + 1) := by field_simp
      _ ≤ ((2 : ℝ) ^ (n ^ 2))⁻¹ * ε⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  exact not_lt_of_ge (hprod_lb.trans (hRS_re.symm ▸ htsum_le_M)) (lt_trans (lt_add_one M) hM_big)

private lemma sq_le_of_summable_localRSCauchyCoeff {q : ℝ} (hq : 1 < q) {n : ℕ}
    (α : Fin n → ℂ) {σ : ℝ}
    (hsum : Summable (fun m : ℕ ↦ localRSCauchyCoeff n α m * (q ^ (-σ)) ^ m))
    (i : Fin n) :
    ‖α i‖ ^ 2 ≤ q ^ σ := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  by_contra hlt; push Not at hlt
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j ↦ ‖α j‖)
      ⟨i, Finset.mem_univ i⟩ with ⟨i₀, _, hi₀⟩
  have hi₀_sq : q ^ σ < ‖α i₀‖ ^ 2 :=
    lt_of_lt_of_le hlt (pow_le_pow_left₀ (norm_nonneg _) (hi₀ i (Finset.mem_univ i)) 2)
  let R₀ : ℝ := ‖α i₀‖ ^ 2
  let M : ℝ := ∑' m : ℕ, localRSCauchyCoeff n α m * (q ^ (-σ)) ^ m
  have hM_nn : 0 ≤ M := tsum_nonneg fun m ↦
    mul_nonneg (localRSCauchyCoeff_nonneg n α m) (pow_nonneg (Real.rpow_nonneg hq_pos.le (-σ)) m)
  let ε : ℝ := min (1 / 2 : ℝ) (1 / ((2 : ℝ) ^ (n ^ 2) * (M + 1) + 1))
  exact sq_le_of_summable_localRSCauchyCoeff_aux hq α hsum
    (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)) i₀ (fun j ↦ hi₀ j (Finset.mem_univ j))
    R₀ M ε ((1 - ε) * R₀⁻¹) rfl hi₀_sq rfl hM_nn
    (lt_min (by norm_num) (by positivity)) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    (min_le_right _ _) rfl

/-- Local Rankin--Selberg converse bound: if the self-dual Dirichlet series
$L^S(s, A \times \overline{A})$ has abscissa of absolute convergence $\le 1$, then every
unramified Satake parameter satisfies $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$ (and
$q_{\mathfrak{p}}^{-1/2} \le \|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$ under
`IsHermitianSatakeTuple`). -/
theorem norm_satake_le_sqrt_of_one_lt_re_abscissa (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hAb : LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤ 1)
    {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ S) :
    (∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
      (IsHermitianSatakeTuple (A p) →
        ∀ i : Fin n, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖A p i‖) := by
  have hq : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := lt_trans zero_lt_one hq
  have hupper_sq : ∀ σ : ℝ, 1 < σ → ∀ i : Fin n,
      ‖A p i‖ ^ 2 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ σ := by
    intro σ hσ i
    have hLS : LSeriesSummable (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A (fun q j ↦ star (A q j)) S).toIdealArithmeticFunction)
        (σ : ℂ) :=
      _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt hAb (EReal.coe_lt_coe_iff.mpr (by simpa using hσ)))
    have hId : Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A (fun q j ↦ star (A q j)) S).toIdealArithmeticFunction
        (σ : ℂ)) :=
      TauCeti.summable_idealTerm_of_nonneg F _ (unramifiedRankinEulerData_self_star_nonneg F A S)
        hLS
    have hsub : Summable (fun m : ℕ ↦ TauCeti.idealTerm F
        (unramifiedRankinEulerData F A (fun q j ↦ star (A q j)) S).toIdealArithmeticFunction
        (σ : ℂ) (p.primeIdealPow m)) :=
      hId.comp_injective (HeightOneSpectrum.primeIdealPow_injective p)
    have hprimeTo : ∀ m : ℕ, Ideal.IsPrimeTo (p.primeIdealPow m : Ideal (𝓞 F))
        (S : Set (HeightOneSpectrum (𝓞 F))) := by
      intro m
      rw [Ideal.isPrimeTo_iff, HeightOneSpectrum.coe_primeIdealPow]
      refine ⟨pow_ne_zero m p.ne_bot, fun v hv hdvd ↦ ?_⟩
      have hpv : p.asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le (Ideal.dvd_iff_le.mp hdvd)
      exact hp ((HeightOneSpectrum.ext (p.isMaximal.eq_of_le v.isPrime.ne_top hpv)) ▸ hv)
    have hsub_eq : Summable (fun m : ℕ ↦
        localRSCauchyCoeff n (A p) m * ((Ideal.absNorm p.asIdeal : ℝ) ^ (-σ)) ^ m) := by
      refine (Complex.reCLM.summable hsub).congr fun m ↦ ?_
      rw [TauCeti.idealTerm_def, unramifiedRankinEulerData_apply]
      simp only [hprimeTo m, ↓reduceIte]
      rw [HeightOneSpectrum.coe_primeIdealPow,
        unramifiedRSCoeff_prime_pow A (fun q j ↦ star (A q j)) p m,
        ← coe_localRSCauchyCoeff_eq_aeval_hsymm,
        map_pow Ideal.absNorm p.asIdeal, Nat.cast_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_cpow (pow_nonneg hp_pos.le m),
        Complex.reCLM_apply, Complex.div_ofReal_re, Complex.ofReal_re, div_eq_mul_inv,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_neg hp_pos.le]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    exact sq_le_of_summable_localRSCauchyCoeff hq (A p) hsub_eq i
  have hupper : ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro i
    have hlim : Tendsto (fun k : ℕ ↦ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 : ℝ))) := by
      have hexp : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hp_pos.ne')).tendsto.comp
        hexp
    have hsq_le : ‖A p i‖ ^ 2 ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
      simpa [Real.rpow_one] using ge_of_tendsto hlim
        (Eventually.of_forall fun k ↦ hupper_sq (1 + 1 / ((k : ℝ) + 1))
          (lt_add_of_pos_right 1 (by positivity)) i)
    have hsq2 : ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (Ideal.absNorm p.asIdeal : ℝ) :=
      by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
    have h2_le : ‖A p i‖ ^ 2 ≤ ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rwa [hsq2]
    exact le_of_sq_le_sq h2_le (Real.rpow_nonneg hp_pos.le _)
  refine ⟨hupper, fun hHerm i ↦ ?_⟩
  have hmem : A p i ∈ (Finset.univ.val.map (A p)) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← hHerm.multiset_eq] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  have hnorm_eq : ‖A p i‖ = (‖A p j‖)⁻¹ := by rw [← hj, norm_inv, norm_star]
  have hj_pos : 0 < ‖A p j‖ := norm_pos_iff.mpr (hHerm.ne_zero j)
  rw [hnorm_eq, Real.rpow_neg hp_pos.le]
  exact inv_anti₀ hj_pos (hupper j)

end ConvergenceAndLandau

/-! ### Section 2: Partial Dedekind Zeta Analytic Continuation and Simple Pole -/

section PartialDedekindZeta

open TauCeti.GlobalNumberFields TauCeti.LFunctions

/-- Exact residue $\mathrm{Res}_{s=1} \zeta_F^S(s) = \kappa_F \prod_{\mathfrak{p} \in S}
(1 - q_{\mathfrak{p}}^{-1})$ of the partial Dedekind zeta function of `F` away from `S`. -/
noncomputable def partialDedekindZetaResidue (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  NumberField.dedekindZeta_residue F * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)

lemma partialDedekindZetaResidue_def (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    partialDedekindZetaResidue F S =
      NumberField.dedekindZeta_residue F * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := (rfl)

/-- Strict positivity $\kappa_F^S > 0$ of the partial Dedekind zeta residue. -/
theorem partialDedekindZetaResidue_pos (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < partialDedekindZetaResidue F S := by
  rw [partialDedekindZetaResidue_def]
  refine mul_pos (NumberField.dedekindZeta_residue_pos F) (Finset.prod_pos fun p _ ↦ ?_)
  have hp2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  rw [sub_pos, inv_lt_one_iff₀]
  right
  linarith

/-- Empty exclusion specialization $\kappa_F^\emptyset = \kappa_F$. -/
@[simp, grind =]
theorem partialDedekindZetaResidue_empty (F : Type*) [Field F] [NumberField F] :
    partialDedekindZetaResidue F ∅ = NumberField.dedekindZeta_residue F := by
  simp [partialDedekindZetaResidue_def]

/-- Rational evaluation $\kappa_{\mathbb{Q}}^S = \prod_{p \in S} (1 - p^{-1})$. -/
@[simp, grind =]
theorem partialDedekindZetaResidue_rat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    partialDedekindZetaResidue ℚ S = ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
  simp [partialDedekindZetaResidue_def, TauCeti.dedekindZeta_residue_rat]

private noncomputable def dedekindZetaHolomorphicPart (F : Type*) [Field F] [NumberField F]
    (s : ℂ) : ℂ :=
  let : Fintype (RayClassGroup (Modulus.one F)) := Fintype.ofFinite _
  ∑ c : RayClassGroup (Modulus.one F),
    (exists_differentiableOn_eq_LSeries_rayClassCoeff_sub (Modulus.one F) c).choose s

private lemma differentiableOn_dedekindZetaHolomorphicPart (F : Type*) [Field F] [NumberField F] :
    DifferentiableOn ℂ (dedekindZetaHolomorphicPart F)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re} := by
  let : Fintype (RayClassGroup (Modulus.one F)) := Fintype.ofFinite _
  refine DifferentiableOn.fun_sum fun c _ ↦ ?_
  exact (exists_differentiableOn_eq_LSeries_rayClassCoeff_sub (Modulus.one F) c).choose_spec.1

private lemma dedekindZetaHolomorphicPart_eq_sub (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaHolomorphicPart F s =
      NumberField.dedekindZeta F s - (NumberField.dedekindZeta_residue F : ℂ) / (s - 1) := by
  let : Fintype (RayClassGroup (Modulus.one F)) := Fintype.ofFinite _
  dsimp only [dedekindZetaHolomorphicPart]
  have hterm : ∀ c : RayClassGroup (Modulus.one F),
      (exists_differentiableOn_eq_LSeries_rayClassCoeff_sub (Modulus.one F) c).choose s =
        LSeries (TauCeti.normCoeff F (rayClassCoeff (Modulus.one F) c)) s -
          (rayClassIdealMainTerm (Modulus.one F) : ℂ) / (s - 1) :=
    fun c ↦ (exists_differentiableOn_eq_LSeries_rayClassCoeff_sub (Modulus.one F) c).choose_spec.2
      s hs
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_sub_distrib,
    sum_LSeries_rayClassCoeff_one hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, ← mul_div_assoc, ofReal_rayClassIdealMainTerm,
    finiteEulerCorrection_one, mul_one]
  have hcard_ne : (Nat.card (RayClassGroup (Modulus.one F)) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  field_simp

/-- Meromorphic continuation of $\zeta_F(s)$ to `{s : ℂ | 1 - 1 / [F : ℚ] < s.re}` with
explicit simple pole $\kappa_F / (s - 1)$ at `s = 1`. -/
noncomputable def dedekindZetaHalfPlane (F : Type*) [Field F] [NumberField F] (s : ℂ) : ℂ :=
  dedekindZetaHolomorphicPart F s + (NumberField.dedekindZeta_residue F : ℂ) / (s - 1)

/-- Agreement of `dedekindZetaHalfPlane F` with `NumberField.dedekindZeta F` on
$\mathrm{Re}(s) > 1$. -/
theorem dedekindZetaHalfPlane_eq_dedekindZeta (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaHalfPlane F s = NumberField.dedekindZeta F s := by
  rw [dedekindZetaHalfPlane, dedekindZetaHolomorphicPart_eq_sub F hs, sub_add_cancel]

/-- Holomorphicity of `dedekindZetaHalfPlane F` on $\{1 - 1/[F:\mathbb{Q}] < \mathrm{Re}(s)\}
\setminus \{1\}$. -/
theorem differentiableOn_dedekindZetaHalfPlane_compl (F : Type*) [Field F] [NumberField F] :
    DifferentiableOn ℂ (dedekindZetaHalfPlane F)
      ({s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re} \ {1}) := by
  refine (differentiableOn_dedekindZetaHolomorphicPart F |>.mono Set.sdiff_subset).add ?_
  intro s hs
  refine ((differentiableAt_const _).div
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
    (sub_ne_zero.mpr hs.2)).differentiableWithinAt

/-- Meromorphic continuation of the partial Dedekind zeta function $\zeta_F^S(s)$ to
`{s : ℂ | 1 - 1 / [F : ℚ] < s.re}`. -/
noncomputable def partialDedekindZetaHalfPlane (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  dedekindZetaHalfPlane F s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))

lemma partialDedekindZetaHalfPlane_def (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialDedekindZetaHalfPlane F S s =
      dedekindZetaHalfPlane F s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := (rfl)

private lemma unramifiedRSCoeff_one_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    unramifiedRSCoeff (fun _ (_ : Fin 1) ↦ (1 : ℂ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ)) I = 1 := by
  rw [unramifiedRSCoeff_of_ne_bot _ _ hI]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  rw [TauCeti.hsymm_eq_sum_piAntidiag ℂ (idealPrimeOrd I p), map_sum]
  have hsingle : Finset.piAntidiag (Finset.univ : Finset (Fin 1 × Fin 1)) (idealPrimeOrd I p) =
      {fun _ ↦ idealPrimeOrd I p} := by
    ext γ
    simp only [Finset.mem_piAntidiag, Finset.mem_singleton, Finset.mem_univ, implies_true,
      and_true]
    exact ⟨fun h ↦ by ext ⟨i, j⟩; fin_cases i; fin_cases j; exact h, fun h ↦ h ▸ rfl⟩
  rw [hsingle, Finset.sum_singleton, map_prod]
  simp

/-- Agreement of `partialDedekindZetaHalfPlane F S` with the rank-$1$ Rankin--Selberg series
$L^S_{\mathrm{Dir}}(s, \mathbf{1} \times \mathbf{1})$ for $\mathrm{Re}(s) > 1$. -/
theorem partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one
    (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZetaHalfPlane F S s =
      partialRankinDirichlet F (fun _ (_ : Fin 1) ↦ (1 : ℂ))
        (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s := by
  rw [partialDedekindZetaHalfPlane_def, dedekindZetaHalfPlane_eq_dedekindZeta F hs,
    ← TauCeti.LSeries_ofBadPrimes S hs, partialRankinDirichlet_def]
  refine congrArg
    (fun (f : TauCeti.IdealArithmeticFunction F) ↦ LSeries (TauCeti.normCoeff F f) s) ?_
  ext I
  rw [unramifiedRankinEulerData_apply,
    TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply]
  split_ifs with hI
  · exact (unramifiedRSCoeff_one_one (nonZeroDivisors.coe_ne_zero I)).symm
  · rfl

private lemma analytic_eulerCorrection (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))
      Set.univ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert p S hp ih =>
    have hp_ne : (Ideal.absNorm p.asIdeal : ℂ) ≠ 0 := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p)).ne'
    have hfac : AnalyticOnNhd ℂ (fun s : ℂ ↦ 1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) Set.univ :=
      ((Differentiable.differentiableOn ((differentiable_const 1).sub
        (Differentiable.const_cpow differentiable_id.neg (Or.inl hp_ne)))).analyticOnNhd
          isOpen_univ)
    simpa [Finset.prod_insert hp] using hfac.mul ih

/-- Holomorphicity of `partialDedekindZetaHalfPlane F S` on $\{1 - 1/[F:\mathbb{Q}] <
\mathrm{Re}(s)\} \setminus \{1\}$. -/
theorem differentiableOn_partialDedekindZetaHalfPlane_compl (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DifferentiableOn ℂ (partialDedekindZetaHalfPlane F S)
      ({s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re} \ {1}) :=
  (differentiableOn_dedekindZetaHalfPlane_compl F).mul
    ((analytic_eulerCorrection F S).differentiableOn.mono (Set.subset_univ _))

private lemma meromorphicOrderAt_const_div_sub_one {R : ℂ} (hR : R ≠ 0) :
    meromorphicOrderAt (fun s : ℂ ↦ R / (s - 1)) 1 = (-1 : ℤ) := by
  have hinv : meromorphicOrderAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 = (-1 : ℤ) := by
    change meromorphicOrderAt ((fun s : ℂ ↦ s - 1)⁻¹) 1 = (-1 : ℤ)
    rw [meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  change meromorphicOrderAt ((fun _ : ℂ ↦ R) * fun s ↦ (s - 1)⁻¹) 1 = (-1 : ℤ)
  rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hR, hinv]

/-- Simple-pole decomposition, `meromorphicOrderAt = -1`, and residue limit $\kappa_F^S$ of
`partialDedekindZetaHalfPlane F S` at $s = 1$. -/
theorem meromorphicAt_partialDedekindZetaHalfPlane_one (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re} ∧
        AnalyticAt ℂ G 1 ∧
        (partialDedekindZetaHalfPlane F S =ᶠ[𝓝[≠] 1]
          fun s ↦ (partialDedekindZetaResidue F S : ℂ) / (s - 1) + G s) ∧
        MeromorphicAt (partialDedekindZetaHalfPlane F S) 1 ∧
        meromorphicOrderAt (partialDedekindZetaHalfPlane F S) 1 = (-1 : ℤ) ∧
        Tendsto (fun s : ℂ ↦ (s - 1) * partialDedekindZetaHalfPlane F S s) (𝓝[≠] 1)
          (𝓝 (partialDedekindZetaResidue F S : ℂ)) := by
  let E : ℂ → ℂ := fun s ↦ ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))
  let Ω : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have h1Ω : (1 : ℂ) ∈ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, one_re, sub_lt_self_iff]
    exact one_div_pos.mpr (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have hE_an : AnalyticOnNhd ℂ E Set.univ := analytic_eulerCorrection F S
  have hslope_an : AnalyticOnNhd ℂ (dslope E 1) Set.univ := hE_an.dslope 1
  let G : ℂ → ℂ := fun s ↦
    dedekindZetaHolomorphicPart F s * E s + (NumberField.dedekindZeta_residue F : ℂ) * dslope E 1 s
  have hG_diff : DifferentiableOn ℂ G Ω :=
    ((differentiableOn_dedekindZetaHolomorphicPart F).mul
      (hE_an.differentiableOn.mono (Set.subset_univ _))).add
      ((differentiableOn_const _).mul (hslope_an.differentiableOn.mono (Set.subset_univ _)))
  have hG_an1 : AnalyticAt ℂ G 1 := hG_diff.analyticAt (hΩ_open.mem_nhds h1Ω)
  have hE1 : (partialDedekindZetaResidue F S : ℂ) =
      (NumberField.dedekindZeta_residue F : ℂ) * E 1 := by
    rw [partialDedekindZetaResidue_def, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv]
  have hev : partialDedekindZetaHalfPlane F S =ᶠ[𝓝[≠] 1]
      fun s ↦ (partialDedekindZetaResidue F S : ℂ) / (s - 1) + G s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hE_eq : E s = E 1 + (s - 1) * dslope E 1 s := by
      have hsl := sub_smul_dslope E 1 s; rw [smul_eq_mul] at hsl; rw [hsl, add_sub_cancel]
    rw [partialDedekindZetaHalfPlane_def]; change dedekindZetaHalfPlane F s * E s = _
    rw [dedekindZetaHalfPlane, add_mul]; conv_lhs => rhs; rw [hE_eq]
    dsimp [G]; rw [hE1]; field_simp; ring
  have hres_ne : (partialDedekindZetaResidue F S : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partialDedekindZetaResidue_pos F S).ne'
  have hpole_mer : MeromorphicAt (fun s : ℂ ↦ (partialDedekindZetaResidue F S : ℂ) / (s - 1)) 1 :=
    (analyticAt_const.meromorphicAt).div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  have hmer : MeromorphicAt (partialDedekindZetaHalfPlane F S) 1 :=
    (hpole_mer.add hG_an1.meromorphicAt).congr hev.symm
  have hpole_ord := meromorphicOrderAt_const_div_sub_one hres_ne
  have hord : meromorphicOrderAt (partialDedekindZetaHalfPlane F S) 1 = (-1 : ℤ) := by
    rw [meromorphicOrderAt_congr hev]
    change meromorphicOrderAt
      ((fun s : ℂ ↦ (partialDedekindZetaResidue F S : ℂ) / (s - 1)) + G) 1 = (-1 : ℤ)
    rw [meromorphicOrderAt_add_eq_left_of_lt hG_an1.meromorphicAt]
    · exact hpole_ord
    · rw [hpole_ord]
      exact lt_of_lt_of_le (by decide : ((-1 : ℤ) : WithTop ℤ) < (0 : WithTop ℤ))
        hG_an1.meromorphicOrderAt_nonneg
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * partialDedekindZetaHalfPlane F S s) (𝓝[≠] 1)
      (𝓝 (partialDedekindZetaResidue F S : ℂ)) := by
    have hG_tend : Tendsto (fun s : ℂ ↦ (s - 1) * G s) (𝓝[≠] 1) (𝓝 0) := by
      have hs_tend : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ((continuous_sub_right (1 : ℂ)).continuousWithinAt
          (x := (1 : ℂ)) (s := ({1}ᶜ : Set ℂ))).tendsto
      simpa using hs_tend.mul hG_an1.continuousAt.continuousWithinAt.tendsto
    have hsum_tend : Tendsto (fun s : ℂ ↦ (partialDedekindZetaResidue F S : ℂ) + (s - 1) * G s)
        (𝓝[≠] 1) (𝓝 (partialDedekindZetaResidue F S : ℂ)) := by
      simpa using tendsto_const_nhds.add hG_tend
    refine hsum_tend.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with s hs_eq hs1
    conv_rhs => rw [hs_eq, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  exact ⟨G, hG_diff, hG_an1, hev, hmer, hord, htend⟩

/-- Full-plane meromorphic specialization of the partial Dedekind zeta function over `ℚ`. -/
noncomputable def partialDedekindZetaRat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))

lemma partialDedekindZetaRat_def (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (s : ℂ) :
    partialDedekindZetaRat S s =
      riemannZeta s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := (rfl)

/-- Agreement of `partialDedekindZetaRat S` with `partialDedekindZetaHalfPlane ℚ S` on
$\mathrm{Re}(s) > 1$. -/
theorem partialDedekindZetaRat_eq_partialDedekindZetaHalfPlane
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZetaRat S s = partialDedekindZetaHalfPlane ℚ S s := by
  rw [partialDedekindZetaRat_def, partialDedekindZetaHalfPlane_def,
    dedekindZetaHalfPlane_eq_dedekindZeta ℚ hs, TauCeti.dedekindZeta_rat,
    LSeries_one_eq_riemannZeta hs]

/-- Identification of `partialDedekindZetaRat ∅ s` with canonical
`TauCeti.LFunctions.dedekindZetaC ℚ s` for every $s \neq 1$. -/
theorem partialDedekindZetaRat_empty_eq_dedekindZetaC {s : ℂ} (hs : s ≠ 1) :
    partialDedekindZetaRat ∅ s = TauCeti.LFunctions.dedekindZetaC ℚ s := by
  rw [partialDedekindZetaRat_def, Finset.prod_empty, mul_one,
    TauCeti.LFunctions.dedekindZetaC_def]
  have hga : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 1 < z.re} :=
    analyticOn_riemannZeta.mono fun z hz h1 ↦ by
      simp only [Set.mem_ofPred_eq] at hz
      rw [Set.mem_singleton_iff.mp h1, Complex.one_re] at hz; exact lt_irrefl _ hz
  have heq : Set.EqOn riemannZeta (NumberField.dedekindZeta ℚ) {z : ℂ | 1 < z.re} :=
    fun z hz ↦ by rw [TauCeti.dedekindZeta_rat, LSeries_one_eq_riemannZeta hz]
  exact (TauCeti.meromorphicContinuation_apply TauCeti.meromorphic_riemannZeta hga heq
    (analyticOn_riemannZeta s hs)).symm

/-- Exact simple pole (`meromorphicOrderAt = -1`) and residue $\kappa_{\mathbb{Q}}^S$ of
`partialDedekindZetaRat S` at $s = 1$. -/
theorem meromorphicOrderAt_partialDedekindZetaRat_one
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    MeromorphicAt (partialDedekindZetaRat S) 1 ∧
      meromorphicOrderAt (partialDedekindZetaRat S) 1 = (-1 : ℤ) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * partialDedekindZetaRat S s) (𝓝[≠] 1)
        (𝓝 (partialDedekindZetaResidue ℚ S : ℂ)) := by
  let E : ℂ → ℂ := fun s ↦ ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))
  have hE_an : AnalyticAt ℂ E 1 := (analytic_eulerCorrection ℚ S) 1 (Set.mem_univ _)
  have hE1 : (partialDedekindZetaResidue ℚ S : ℂ) = E 1 := by
    rw [partialDedekindZetaResidue_rat, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv]
  have hE_ne : E 1 ≠ 0 := hE1 ▸ Complex.ofReal_ne_zero.mpr (partialDedekindZetaResidue_pos ℚ S).ne'
  have hzeta_mer : MeromorphicAt riemannZeta 1 := TauCeti.meromorphic_riemannZeta 1
  have hmer : MeromorphicAt (partialDedekindZetaRat S) 1 :=
    (hzeta_mer.mul hE_an.meromorphicAt : MeromorphicAt (riemannZeta * E) 1)
  have hzeta_ne_top : meromorphicOrderAt riemannZeta 1 ≠ ⊤ := fun htop ↦ by
    have hev0 : riemannZeta =ᶠ[𝓝[≠] 1] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hg0 : Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [hev0] with s hs; simp [hs])
    exact one_ne_zero (tendsto_nhds_unique riemannZeta_residue_one hg0)
  have hzeta_ord : meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
    let k : ℤ := (meromorphicOrderAt riemannZeta 1).untop hzeta_ne_top
    have hk_eq : meromorphicOrderAt riemannZeta 1 = (k : WithTop ℤ) :=
      (WithTop.coe_untop _ hzeta_ne_top).symm
    have hsub_mer : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    let g : ℂ → ℂ := fun s ↦ (s - 1) * riemannZeta s
    have hg_mer : MeromorphicAt g 1 := hsub_mer.mul hzeta_mer
    have hg_ord : meromorphicOrderAt g 1 = ((1 + k : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt ((fun s : ℂ ↦ s - 1) * riemannZeta) 1 = _
      rw [meromorphicOrderAt_mul hsub_mer hzeta_mer, meromorphicOrderAt_id_sub_const, hk_eq]; rfl
    have hg_ne_top : meromorphicOrderAt g 1 ≠ ⊤ := by rw [hg_ord]; exact WithTop.coe_ne_top
    have hk_untop : (meromorphicOrderAt g 1).untop hg_ne_top = 1 + k := by
      rw [← WithTop.coe_inj, WithTop.coe_untop, hg_ord]
    have htheta : g =Θ[𝓝[≠] 1] fun s : ℂ ↦ (s - 1) ^ (1 + k) := by
      simpa only [hk_untop] using hg_mer.isTheta_pow_sub hg_ne_top
    have hk1 : 1 + k = 0 := by
      rcases lt_trichotomy (1 + k) 0 with hneg | hzero | hpos
      · exfalso
        rcases Asymptotics.isBigO_iff'.mp htheta.symm.isBigO with ⟨c, _, hbd⟩
        let m : ℕ := (-(1 + k)).toNat
        have hm_cast : (1 + k : ℤ) = -(m : ℤ) := by omega
        have htend_zero : Tendsto (fun s : ℂ ↦ c * (‖g s‖ * ‖s - 1‖ ^ m)) (𝓝[≠] 1) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℂ ↦ ‖g s‖) (𝓝[≠] 1) (𝓝 ‖(1 : ℂ)‖) :=
            continuous_norm.continuousAt.tendsto.comp riemannZeta_residue_one
          have hs0 : Tendsto (fun s : ℂ ↦ ‖s - 1‖) (𝓝[≠] 1) (𝓝 0) := by
            simpa using ((continuous_sub_right (1 : ℂ)).norm.continuousWithinAt
              (x := (1 : ℂ)) (s := ({1}ᶜ : Set ℂ))).tendsto
          have h2 : Tendsto (fun s : ℂ ↦ ‖s - 1‖ ^ m) (𝓝[≠] 1) (𝓝 0) := by
            simpa [zero_pow (by omega : m ≠ 0)] using hs0.pow m
          simpa using tendsto_const_nhds.mul (h1.mul h2)
        have hge_one : ∀ᶠ s in 𝓝[≠] 1, (1 : ℝ) ≤ c * (‖g s‖ * ‖s - 1‖ ^ m) := by
          filter_upwards [hbd, self_mem_nhdsWithin] with s hs_bd hs1
          have hpow : ‖(s - 1) ^ (1 + k)‖ = (‖s - 1‖ ^ m)⁻¹ := by
            rw [hm_cast, zpow_neg, zpow_natCast, norm_inv, norm_pow]
          rw [hpow] at hs_bd
          have hm_pos' : 0 < ‖s - 1‖ ^ m := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs1)) m
          calc (1 : ℝ) = (‖s - 1‖ ^ m)⁻¹ * ‖s - 1‖ ^ m := (inv_mul_cancel₀ hm_pos'.ne').symm
            _ ≤ (c * ‖g s‖) * ‖s - 1‖ ^ m := mul_le_mul_of_nonneg_right hs_bd hm_pos'.le
            _ = c * (‖g s‖ * ‖s - 1‖ ^ m) := by ring
        exact not_le_of_gt zero_lt_one (ge_of_tendsto htend_zero hge_one)
      · exact hzero
      · exfalso
        let m : ℕ := (1 + k).toNat
        have hm_cast : (1 + k : ℤ) = (m : ℤ) := by omega
        have htend_p : Tendsto (fun s : ℂ ↦ (s - 1) ^ (1 + k)) (𝓝[≠] 1) (𝓝 0) := by
          have hs0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
            simpa using ((continuous_sub_right (1 : ℂ)).continuousWithinAt
              (x := (1 : ℂ)) (s := ({1}ᶜ : Set ℂ))).tendsto
          simpa [zero_pow (by omega : m ≠ 0)] using (hs0.pow m).congr fun s ↦ by
            show (s - 1) ^ m = (s - 1) ^ (1 + k); rw [hm_cast, zpow_natCast]
        exact one_ne_zero (tendsto_nhds_unique riemannZeta_residue_one
          (Asymptotics.IsBigO.trans_tendsto htheta.isBigO htend_p))
    have hk_val : k = -1 := by omega
    rw [hk_eq, hk_val]
  have hord : meromorphicOrderAt (partialDedekindZetaRat S) 1 = (-1 : ℤ) := by
    change meromorphicOrderAt (riemannZeta * E) 1 = (-1 : ℤ)
    rw [mul_comm, meromorphicOrderAt_mul_of_ne_zero hE_an hE_ne, hzeta_ord]
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * partialDedekindZetaRat S s) (𝓝[≠] 1)
      (𝓝 (partialDedekindZetaResidue ℚ S : ℂ)) := by
    have hmul := riemannZeta_residue_one.mul hE_an.continuousAt.continuousWithinAt.tendsto
    rw [one_mul, ← hE1] at hmul
    exact hmul.congr fun s ↦ by rw [partialDedekindZetaRat_def]; ring
  exact ⟨hmer, hord, htend⟩

end PartialDedekindZeta

/-! ### Section 3: Petersson $L^2$ Inner Product and Rankin--Selberg Simple Poles -/

section PeterssonAndResidue

open AutomorphicForm

section Petersson

variable {R : Type*} {F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {n : ℕ}
  [MeasurableSpace (RightCosetQuotient (centralAutomorphicSubgroup R F n))]
  {μ : Measure (RightCosetQuotient (centralAutomorphicSubgroup R F n))}

omit [MeasurableSpace (RightCosetQuotient (centralAutomorphicSubgroup R F n))] in
private lemma leftCosetEval_smul_eq (c : ℂ) (f : GL (Fin n) (AdeleRing R F) → ℂ)
    (z : RightCosetQuotient (centralAutomorphicSubgroup R F n)) :
    leftCosetEval (centralAutomorphicSubgroup R F n) (c • f) z =
      c * leftCosetEval (centralAutomorphicSubgroup R F n) f z := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, leftCosetEval_zero, Pi.zero_apply, zero_mul]
  · induction z using Quotient.inductionOn with
    | h x =>
      by_cases hf : IsLeftSubgroupInvariant (centralAutomorphicSubgroup R F n) f
      · have hcf : IsLeftSubgroupInvariant (centralAutomorphicSubgroup R F n) (c • f) :=
          fun h hh g ↦ by simp [hf h hh g]
        rw [leftCosetEval_mk hcf x, leftCosetEval_mk hf x, Pi.smul_apply, smul_eq_mul]
      · have hncf : ¬ IsLeftSubgroupInvariant (centralAutomorphicSubgroup R F n) (c • f) := by
          intro hcf
          apply hf
          intro h hh g
          exact mul_left_cancel₀ hc (by simpa [Pi.smul_apply, smul_eq_mul] using hcf h hh g)
        rw [leftCosetEval_def, dite_eq_right hncf, leftCosetEval_def, dite_eq_right hf,
          Pi.zero_apply, mul_zero]

/-- Complex linearity in the first argument $\langle c f_1, f_2 \rangle_\mu = c \langle f_1,
f_2 \rangle_\mu$ of `AutomorphicForm.automorphicL2Inner`. -/
theorem automorphicL2Inner_smul_left (c : ℂ) (f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ (c • f₁) f₂ = c * automorphicL2Inner R F n μ f₁ f₂ := by
  rw [automorphicL2Inner_def, automorphicL2Inner_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [leftCosetEval_smul_eq, mul_assoc]

/-- Conjugate linearity in the second argument $\langle f_1, c f_2 \rangle_\mu =
\overline{c} \langle f_1, f_2 \rangle_\mu$ of `AutomorphicForm.automorphicL2Inner`. -/
theorem automorphicL2Inner_smul_right (c : ℂ) (f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ f₁ (c • f₂) =
      starRingEnd ℂ c * automorphicL2Inner R F n μ f₁ f₂ := by
  rw [automorphicL2Inner_def, automorphicL2Inner_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [leftCosetEval_smul_eq, map_mul, mul_left_comm]

/-- Hermitian symmetry $\langle f_2, f_1 \rangle_\mu = \overline{\langle f_1, f_2 \rangle_\mu}$
of `AutomorphicForm.automorphicL2Inner`. -/
theorem automorphicL2Inner_conj_symm (f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ f₂ f₁ = starRingEnd ℂ (automorphicL2Inner R F n μ f₁ f₂) := by
  rw [automorphicL2Inner_def, automorphicL2Inner_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [map_mul, mul_comm]

/-- Nonnegativity $0 \le \langle f, f \rangle_\mu$ of the Petersson $L^2$ norm squared. -/
theorem automorphicL2Inner_self_nonneg (f : GL (Fin n) (AdeleRing R F) → ℂ) :
    0 ≤ automorphicL2Inner R F n μ f f := by
  rw [automorphicL2Inner_def]
  have heq : (fun z ↦ leftCosetEval (centralAutomorphicSubgroup R F n) f z *
      starRingEnd ℂ (leftCosetEval (centralAutomorphicSubgroup R F n) f z)) =
      fun z ↦ ((‖leftCosetEval (centralAutomorphicSubgroup R F n) f z‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, integral_complex_ofReal, Complex.zero_le_real]
  exact integral_nonneg fun z ↦ sq_nonneg _

/-- Strict positivity $0 < \langle \varphi, \varphi \rangle_\mu$ for any nonzero square-integrable
automorphic form $\varphi \in L^2(\Gamma_Z \backslash \mathrm{GL}_n(\mathbb{A}_F), \mu)$. -/
theorem automorphicL2Inner_self_pos_of_ne_ae_zero {ω : IdeleGroup R F →* Circle}
    {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : IsSquareIntegrableAutomorphic R F n μ ω φ)
    (hne : ¬ (leftCosetEval (centralAutomorphicSubgroup R F n) φ =ᵐ[μ] 0)) :
    0 < automorphicL2Inner R F n μ φ φ := by
  have hint :
      Integrable (fun z ↦ ‖leftCosetEval (centralAutomorphicSubgroup R F n) φ z‖ ^ 2) μ := by
    have hC := (integrable_automorphicL2Inner hφ hφ).norm
    refine hC.congr (Eventually.of_forall fun z ↦ ?_)
    simp [← sq]
  have heq : automorphicL2Inner R F n μ φ φ =
      ((∫ z, ‖leftCosetEval (centralAutomorphicSubgroup R F n) φ z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [automorphicL2Inner_def]
    have hfun : (fun z ↦ leftCosetEval (centralAutomorphicSubgroup R F n) φ z *
        starRingEnd ℂ (leftCosetEval (centralAutomorphicSubgroup R F n) φ z)) =
        fun z ↦ ((‖leftCosetEval (centralAutomorphicSubgroup R F n) φ z‖ ^ 2 : ℝ) : ℂ) := by
      ext z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hfun, integral_complex_ofReal]
  rw [heq, Complex.zero_lt_real]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro h0
  replace h0 := h0.symm
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint] at h0
  refine hne ?_
  filter_upwards [h0] with z hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Hecke--Schur orthogonality: if an adjoint-paired operator $T$ acts on $\varphi_1, \varphi_2$
with eigenvalues $T\varphi_1 = c_1 \cdot \varphi_1$ and $T\varphi_2 = c_2 \cdot \varphi_2$
satisfying $c_1 \ne \overline{c_2}$, then $\langle \varphi_1, \varphi_2 \rangle_\mu = 0$. -/
theorem automorphicL2Inner_eq_zero_of_distinct_hecke
    (T : (GL (Fin n) (AdeleRing R F) → ℂ) → (GL (Fin n) (AdeleRing R F) → ℂ))
    {φ₁ φ₂ : GL (Fin n) (AdeleRing R F) → ℂ} {c₁ c₂ : ℂ}
    (hadj : automorphicL2Inner R F n μ (T φ₁) φ₂ = automorphicL2Inner R F n μ φ₁ (T φ₂))
    (h₁ : T φ₁ = c₁ • φ₁)
    (h₂ : T φ₂ = c₂ • φ₂)
    (hne : c₁ ≠ starRingEnd ℂ c₂) :
    automorphicL2Inner R F n μ φ₁ φ₂ = 0 := by
  have hmul : (c₁ - starRingEnd ℂ c₂) * automorphicL2Inner R F n μ φ₁ φ₂ = 0 := by
    rw [sub_mul, ← automorphicL2Inner_smul_left c₁ φ₁ φ₂, ← h₁, hadj, h₂,
      automorphicL2Inner_smul_right c₂ φ₁ φ₂, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

end Petersson

/-- **Rankin--Selberg Simple-Pole Criterion**: if `L` agrees on $\dot{U}(1)$ with
$R / (s - 1) + G(s)$ where $G$ is analytic at `1`, then `L` has a simple pole at `1` iff
$R \neq 0$, is holomorphic at `1` iff $R = 0$, and $(s - 1) L(s) \to R$ as $s \to 1$. -/
theorem rankinSelberg_pole_iff_residue_ne_zero {L G : ℂ → ℂ} {R : ℂ}
    (hG : AnalyticAt ℂ G 1)
    (hL : L =ᶠ[𝓝[≠] 1] fun s ↦ R / (s - 1) + G s) :
    MeromorphicAt L 1 ∧
      (meromorphicOrderAt L 1 = (-1 : ℤ) ↔ R ≠ 0) ∧
      ((0 : WithTop ℤ) ≤ meromorphicOrderAt L 1 ↔ R = 0) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * L s) (𝓝[≠] 1) (𝓝 R) := by
  have hmer_pole : MeromorphicAt (fun s : ℂ ↦ R / (s - 1)) 1 :=
    (analyticAt_const.meromorphicAt).div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  have hmer : MeromorphicAt L 1 := (hmer_pole.add hG.meromorphicAt).congr hL.symm
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * L s) (𝓝[≠] 1) (𝓝 R) := by
    have hG_tend : Tendsto (fun s : ℂ ↦ (s - 1) * G s) (𝓝[≠] 1) (𝓝 0) := by
      have hs : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ((continuous_sub_right (1 : ℂ)).continuousWithinAt
          (x := (1 : ℂ)) (s := ({1}ᶜ : Set ℂ))).tendsto
      simpa using hs.mul hG.continuousAt.continuousWithinAt.tendsto
    have hsum : Tendsto (fun s : ℂ ↦ R + (s - 1) * G s) (𝓝[≠] 1) (𝓝 R) := by
      simpa using tendsto_const_nhds.add hG_tend
    refine hsum.congr' ?_
    filter_upwards [hL, self_mem_nhdsWithin] with s hs_eq hs1
    conv_rhs => rw [hs_eq, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  have hord_of_ne : R ≠ 0 → meromorphicOrderAt L 1 = (-1 : ℤ) := by
    intro hR
    have hpole_ord := meromorphicOrderAt_const_div_sub_one hR
    rw [meromorphicOrderAt_congr hL]
    change meromorphicOrderAt ((fun s : ℂ ↦ R / (s - 1)) + G) 1 = (-1 : ℤ)
    rw [meromorphicOrderAt_add_eq_left_of_lt hG.meromorphicAt]
    · exact hpole_ord
    · rw [hpole_ord]
      exact lt_of_lt_of_le (by decide : ((-1 : ℤ) : WithTop ℤ) < 0) hG.meromorphicOrderAt_nonneg
  have hord_of_eq : R = 0 → (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
    rintro rfl
    have hev : L =ᶠ[𝓝[≠] 1] G := by
      filter_upwards [hL] with s hs
      simpa using hs
    rw [meromorphicOrderAt_congr hev]
    exact hG.meromorphicOrderAt_nonneg
  refine ⟨hmer, ?_, ?_, htend⟩
  · refine ⟨fun hneg hR ↦ ?_, hord_of_ne⟩
    have hge := hord_of_eq hR
    rw [hneg] at hge
    exact absurd hge (by decide)
  · refine ⟨fun hge ↦ ?_, hord_of_eq⟩
    by_contra hR
    have hneg := hord_of_ne hR
    rw [hneg] at hge
    exact absurd hge (by decide)

/-- Positivity of the simple-pole residue $R > 0$ when $L(1 + x) \ge 0$ for small $x > 0$
(such as self-dual partial Rankin--Selberg series $L^S(s, A \times \overline{A})$). -/
theorem residue_pos_of_meromorphicOrderAt_neg_one_of_self_dual {L : ℂ → ℂ} {R : ℂ}
    (hR : R ≠ 0) (htend : Tendsto (fun s : ℂ ↦ (s - 1) * L s) (𝓝[≠] 1) (𝓝 R))
    (hnonneg : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ L (1 + (x : ℂ))) :
    0 < R := by
  have hline : Tendsto (fun x : ℝ ↦ (x : ℂ) * L (1 + (x : ℂ))) (𝓝[>] 0) (𝓝 R) := by
    have hmap : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ)) (𝓝[>] 0) (𝓝 ((1 : ℂ) + (0 : ℂ))) :=
          tendsto_const_nhds.add (Complex.continuous_ofReal.continuousWithinAt.tendsto)
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with x hx
        intro h1
        have hx0 : (x : ℂ) = 0 := by simpa using sub_eq_zero.mpr h1
        exact hx.ne' (Complex.ofReal_eq_zero.mp hx0)
    exact (htend.comp hmap).congr fun x ↦ by simp [Function.comp_apply]
  have hre : Tendsto (fun x : ℝ ↦ ((x : ℂ) * L (1 + (x : ℂ))).re) (𝓝[>] 0) (𝓝 R.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hline
  have him : Tendsto (fun x : ℝ ↦ ((x : ℂ) * L (1 + (x : ℂ))).im) (𝓝[>] 0) (𝓝 R.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hline
  have hR_re : 0 ≤ R.re := by
    refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin, hnonneg] with x hx hLx
    have hx_le : (0 : ℂ) ≤ (x : ℂ) := Complex.zero_le_real.mpr hx.le
    simpa using (Complex.le_def.mp (mul_nonneg hx_le hLx)).1
  have hR_im : R.im = 0 := by
    refine tendsto_nhds_unique him ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnonneg] with x hLx
    have him0 : (L (1 + (x : ℂ))).im = 0 :=
      ((Complex.le_def.mp hLx).2).symm
    simp [Complex.mul_im, him0]
  rw [Complex.pos_iff]
  refine ⟨lt_of_le_of_ne hR_re ?_, hR_im.symm⟩
  intro h0
  exact hR (Complex.ext h0.symm hR_im)

end PeterssonAndResidue

end JacquetShalika
