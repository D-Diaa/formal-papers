module

public import PaperLib.Combinatorics.IPSet.NormDivergent
public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.KhintchineRecurrence
import PaperLib.Dynamics.Ergodic.PolynomialProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Polynomial Khintchine `IP*` Recurrence

This module proves the Bergelson–Furstenberg–McCutcheon polynomial Khintchine `IP*` recurrence
theorem on probability spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), derives its norm-divergent `IP*`, unrestricted zero-constant-term, univariate
`Polynomial ℤ`, and finite-intersection consequences, and proves two base cases (zero polynomial and
arbitrary multivariate linear forms) together with two hypothesis-sharpness counterexamples
(`eval 0 p ≠ 0` on `ZMod 2` and `ε = 0` on the bilateral Bernoulli shift `ℤ → Bool`).

## Main results

* `MeasureTheory.bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine`:
  for any invertible probability-preserving transformation `T : X ≃ᵐ X`, nonconstant multivariate
  integer polynomial `p : MvPolynomial (Fin d) ℤ` with `MvPolynomial.eval 0 p = 0`, measurable set
  `A : Set X`, and `0 < ε`, the polynomial Khintchine return-time set
  `{n : Fin d → ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}`
  is `Set.IsIPStar`.
* `MeasureTheory.bergelsonFurstenbergMcCutcheon_normDivIPStar_poly_khintchine`,
  `MeasureTheory.isIPStar_poly_khintchine_of_eval_zero`,
  `MeasureTheory.isIPStar_poly_khintchine_univariate`,
  `MeasureTheory.isIPStar_biInter_poly_khintchine`: norm-divergent `IP*`, unrestricted zero-constant
  polynomial, univariate `Polynomial ℤ`, and finite-intersection corollaries.
* `MeasureTheory.isIPStar_poly_khintchine_zero`,
  `MeasureTheory.isIP0Star_linear_khintchine`,
  `MeasureTheory.not_isNormDivIPStar_poly_khintchine_add_one`,
  `MeasureTheory.not_isNormDivIPStar_poly_khintchine_eps_zero`: base cases and sharpness witnesses.

## References

* V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
  Theory Dynam. Systems **16** (1996), no. 5, 963–974, doi:10.1017/S0143385700010142, Corollary 2.1.

## Tags

ergodic theory, polynomial recurrence, Khintchine recurrence, IP* set
-/

public section

universe u

open Filter PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Internal algebraic and Hindman pullback helpers -/

section PrivateHelpers

private lemma measureReal_sq_le_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set X) : (μ.real A) ^ 2 ≤ μ.real A := by
  have hnn : 0 ≤ μ.real A := measureReal_nonneg
  have hle1 : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  nlinarith

private lemma polyKhintchine_zero_eq_univ {d : ℕ} {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    {n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩
          (T.toEquiv ^ (-MvPolynomial.eval n (0 : MvPolynomial (Fin d) ℤ))) ⁻¹' A)} =
      Set.univ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, map_zero, neg_zero, zpow_zero,
    Equiv.Perm.coe_one, Set.preimage_id, Set.inter_self]
  linarith [measureReal_sq_le_self μ A]

private lemma isIPStar_preimage_addMonoidHom {G₁ G₂ : Type*} [AddCommMonoid G₁]
    [AddCommMonoid G₂] (f : G₁ →+ G₂) {E : Set G₂} (hE : E.IsIPStar) :
    (f ⁻¹' E).IsIPStar := by
  rw [Set.isIPStar_iff] at hE ⊢
  intro B hB
  obtain ⟨x, hx⟩ := Set.isIPSet_iff.mp hB
  obtain ⟨t, htE, htFS⟩ :=
    hE (Set.isIPSet_iff (A := {t : G₂ | Hindman.FS (x.map f) t}).mpr ⟨x.map f, fun _ ht ↦ ht⟩)
  obtain ⟨H, hH_ne, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp htFS
  have hsum_eq : ∑ k ∈ H, (x.map f).get k = f (∑ k ∈ H, x.get k) := by
    simp only [Stream'.get_map, map_sum]
  exact ⟨∑ k ∈ H, x.get k, by change f _ ∈ E; rwa [← hsum_eq],
    hx _ (Hindman.fs_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩)⟩

private lemma isIPrStar_preimage_addMonoidHom {G₁ G₂ : Type*} [AddCommMonoid G₁]
    [AddCommMonoid G₂] (f : G₁ →+ G₂) {r : ℕ} {E : Set G₂} (hE : E.IsIPrStar r) :
    (f ⁻¹' E).IsIPrStar r := by
  rw [Set.isIPrStar_iff] at hE ⊢
  intro B hB
  obtain ⟨x, hx⟩ := Set.isIPrSet_iff.mp hB
  obtain ⟨t, htE, htFS⟩ :=
    hE (Set.isIPrSet_iff (A := {t : G₂ | Hindman.FSFin (f ∘ x) t}).mpr ⟨f ∘ x, fun _ ht ↦ ht⟩)
  obtain ⟨H, hH_ne, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp htFS
  have hsum_eq : ∑ i ∈ H, (f ∘ x) i = f (∑ i ∈ H, x i) := by
    simp only [Function.comp_apply, map_sum]
  exact ⟨∑ i ∈ H, x i, by change f _ ∈ E; rwa [← hsum_eq],
    hx _ (Hindman.fsFin_iff_exists_finsetSum.mpr ⟨H, hH_ne, rfl⟩)⟩

private lemma eval_mvPolyOfPoly (p : Polynomial ℤ) (v : Fin 1 → ℤ) :
    MvPolynomial.eval v (p.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = p.eval (v 0) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.eval₂_add, map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Polynomial.eval_monomial]

end PrivateHelpers

/-! ### 2. Bergelson–Furstenberg–McCutcheon Polynomial Khintchine `IP*` Theorem -/

section PolynomialKhintchineTheorem

open scoped ComplexConjugate InnerProductSpace

private lemma compZPow_zero_eq_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ (0 : ℤ)))
      (measurePreserving_zpow_of_measurableEquiv hT 0)).toContinuousLinearMap =
      (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_zpow_of_measurableEquiv hT 0)] with x hx
  change (Lp.compMeasurePreserving (⇑(T.toEquiv ^ (0 : ℤ)))
    (measurePreserving_zpow_of_measurableEquiv hT 0) f) x = f x
  rw [hx, Function.comp_apply, zpow_zero, Equiv.Perm.coe_one, id_eq]

private lemma compZPow_add_eq_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (a b : ℤ) :
    ((Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ (a + b)))
      (measurePreserving_zpow_of_measurableEquiv hT (a + b))).toContinuousLinearMap :
        Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ a))
          (measurePreserving_zpow_of_measurableEquiv hT a)).toContinuousLinearMap *
        (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ b))
          (measurePreserving_zpow_of_measurableEquiv hT b)).toContinuousLinearMap := by
  ext1 f
  apply Lp.ext
  have hma := measurePreserving_zpow_of_measurableEquiv hT a
  have hmb := measurePreserving_zpow_of_measurableEquiv hT b
  have hmab := measurePreserving_zpow_of_measurableEquiv hT (a + b)
  let Ub_f : Lp ℂ 2 μ := Lp.compMeasurePreserving (⇑(T.toEquiv ^ b)) hmb f
  filter_upwards [Lp.coeFn_compMeasurePreserving f hmab,
    Lp.coeFn_compMeasurePreserving Ub_f hma,
    hma.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f hmb)] with x hxab hxa hxb
  change (Lp.compMeasurePreserving (⇑(T.toEquiv ^ (a + b))) hmab f) x =
    (Lp.compMeasurePreserving (⇑(T.toEquiv ^ a)) hma Ub_f) x
  rw [hxab, hxa, Function.comp_apply, hxb, Function.comp_apply, Function.comp_apply]
  have heq : (T.toEquiv ^ b) ((T.toEquiv ^ a) x) = (T.toEquiv ^ (a + b)) x := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  rw [heq]

private lemma compZPow_indicator_univ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (m : ℤ) :
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ m))
        (measurePreserving_zpow_of_measurableEquiv hT m)).toContinuousLinearMap
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)) =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) := by
  apply Lp.ext
  have hm := measurePreserving_zpow_of_measurableEquiv hT m
  let oneLp := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
  filter_upwards [Lp.coeFn_compMeasurePreserving oneLp hm,
    hm.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ _) (c := (1 : ℂ))),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with x h1 h2 h3
  change (Lp.compMeasurePreserving (⇑(T.toEquiv ^ m)) hm oneLp) x = oneLp x
  rw [h1, h2, h3]
  simp

private lemma inner_compZPow_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (m : ℤ) :
    ⟪(Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ m))
        (measurePreserving_zpow_of_measurableEquiv hT m)).toContinuousLinearMap
        (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)),
      indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)⟫_ℂ =
      (μ.real (A ∩ (T.toEquiv ^ m) ⁻¹' A) : ℂ) := by
  rw [L2.inner_def]
  have hm := measurePreserving_zpow_of_measurableEquiv hT m
  let f := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  have hae : (fun x ↦ inner ℂ
      ((Lp.compMeasurePreserving (⇑(T.toEquiv ^ m)) hm f) x) (f x)) =ᵐ[μ]
      (A ∩ (T.toEquiv ^ m) ⁻¹' A).indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f hm,
      hm.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A)
        (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℂ))),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : ℂ))] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Function.comp_apply, RCLike.inner_apply]
    by_cases h1 : x ∈ A <;> by_cases h2 : (T.toEquiv ^ m) x ∈ A <;> simp [h1, h2]
  have hm_inter : MeasurableSet (A ∩ (T.toEquiv ^ m) ⁻¹' A) :=
    hA.inter (hA.preimage (measurable_zpow_measurableEquiv T m))
  change ∫ a, inner ℂ ((Lp.compMeasurePreserving (⇑(T.toEquiv ^ m)) hm f) a) (f a) ∂μ = _
  rw [integral_congr_ae hae, integral_indicator hm_inter, setIntegral_const,
    Complex.real_smul, mul_one]

private lemma inner_indicator_univ_complex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ),
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)⟫_ℂ = (μ.real A : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℂ
      (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) x)
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) x)) =ᵐ[μ]
      A.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [integral_congr_ae hae, integral_indicator hA, setIntegral_const, Complex.real_smul, mul_one]

/-- **Bergelson–Furstenberg–McCutcheon polynomial Khintchine `IP*` recurrence theorem**:
for any probability space `(X, μ)`, invertible measure-preserving transformation `T : X ≃ᵐ X`,
nonconstant multivariate integer polynomial `p : MvPolynomial (Fin d) ℤ` with zero constant term
`MvPolynomial.eval 0 p = 0`, measurable subset `A : Set X`, and tolerance `0 < ε`, the polynomial
Khintchine return-time set
`{n : Fin d → ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}`
is an `IP*`-set in `Fin d → ℤ` (V. Bergelson, H. Furstenberg, and R. McCutcheon,
*IP-sets and polynomial recurrence*, *Ergodic Theory Dynam. Systems* **16** (1996), no. 5,
963–974, Corollary 2.1), proved under standard Lean axioms. -/
theorem bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine {d : ℕ}
    {X : Type u} [MeasurableSpace X] {mu : Measure X} [IsProbabilityMeasure mu]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T mu mu)
    {p : MvPolynomial (Fin d) ℤ} (_hp : ∀ c : ℤ, p ≠ MvPolynomial.C c)
    (hp0 : MvPolynomial.eval 0 p = 0)
    {A : Set X} (hA : MeasurableSet A) {eps : ℝ} (heps : 0 < eps) :
    ({n : Fin d → ℤ |
      (mu.real A) ^ 2 - eps <
        mu.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsIPStar := by
  rw [Set.isIPStar_iff]
  intro B hB
  obtain ⟨x, hx⟩ := Set.isIPSet_iff.mp hB
  let n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ) :=
    fun α ↦ ∑ k ∈ α.finset, x.get k
  have hn_mem : ∀ α : PartialSemigroup.NonemptyFinset ℕ, n α ∈ B := fun α ↦
    hx (n α) (Hindman.fs_iff_exists_finsetSum.mpr ⟨α.finset, α.nonempty, rfl⟩)
  have hn_add : ∀ {δ τ : PartialSemigroup.NonemptyFinset ℕ}
      (h : τ ∈ PartialSemigroup.phi δ), n (PartialSemigroup.pmulOfMemPhi h) = n δ + n τ := by
    intro δ τ h
    dsimp only [n]
    rw [PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset h,
      Finset.sum_union (PartialSemigroup.NonemptyFinset.disjoint_of_mem_phi h)]
  obtain ⟨q, hq_delta, hq_idem⟩ :=
    Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet
      (PartialSemigroup.NonemptyFinset ℕ)
  let U : ℤ → (Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu) := fun m ↦
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ m))
      (measurePreserving_zpow_of_measurableEquiv hT m)).toContinuousLinearMap
  have hU0 : U 0 = 1 := compZPow_zero_eq_one T hT
  have hU_add : ∀ a b : ℤ, U (a + b) = U a * U b := compZPow_add_eq_mul T hT
  have hU_iso : ∀ m : ℤ, ∀ g : Lp ℂ 2 mu, ‖U m g‖ = ‖g‖ := fun m g ↦
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑(T.toEquiv ^ m))
      (measurePreserving_zpow_of_measurableEquiv hT m)).norm_map g
  let pSub : MvPolynomial.zeroConstTotalDegLe d p.totalDegree :=
    ⟨p, MvPolynomial.mem_zeroConstTotalDegLe.mpr ⟨hp0, le_rfl⟩⟩
  obtain ⟨hP_star, _⟩ := (Dynamics.polyWotIPLim_isStarProjection_and_sub
    hU0 hU_add hU_iso hn_add hq_delta hq_idem p.totalDegree).1 pSub
  let P := Dynamics.polyWotIPLim U n q p
  let f : Lp ℂ 2 mu := indicatorConstLp 2 hA (measure_ne_top mu A) (1 : ℂ)
  let oneLp : Lp ℂ 2 mu := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top mu _) (1 : ℂ)
  have hP_one : P oneLp = oneLp := by
    dsimp only [P]
    rw [Dynamics.polyWotIPLim_def, Dynamics.wotIPLim_apply q ⟨1, fun α ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
      rw [hU_iso, one_mul]⟩ oneLp]
    dsimp only [U, oneLp]
    simp_rw [compZPow_indicator_univ T hT]
    exact Dynamics.weakIPLim_const q oneLp
  have hP_f_one : ⟪P f, oneLp⟫_ℂ = (mu.real A : ℂ) := by
    calc
      ⟪P f, oneLp⟫_ℂ = ⟪f, ContinuousLinearMap.adjoint P oneLp⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪f, P oneLp⟫_ℂ := by rw [hP_star.isSelfAdjoint.adjoint_eq]
      _ = ⟪f, oneLp⟫_ℂ := by rw [hP_one]
      _ = (mu.real A : ℂ) := inner_indicator_univ_complex hA
  have hone_norm : ‖oneLp‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [measureReal_def]
  have hmu_le_norm : mu.real A ≤ ‖P f‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (P f) oneLp
    rw [hP_f_one, hone_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg] at hcs
    exact hcs
  have hnorm_sq : ‖P f‖ ^ 2 = (⟪P f, f⟫_ℂ).re := by
    have h1 : (⟪P f, P f⟫_ℂ).re = ‖P f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
      simp [sq]
    have h2 : ⟪P f, P f⟫_ℂ = ⟪P f, f⟫_ℂ := by
      calc
        ⟪P f, P f⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P f), f⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪P (P f), f⟫_ℂ := by rw [hP_star.isSelfAdjoint.adjoint_eq]
        _ = ⟪P f, f⟫_ℂ := by
          have hidem : P (P f) = P f := ContinuousLinearMap.ext_iff.mp hP_star.isIdempotentElem.eq f
          rw [hidem]
    rw [← h1, h2]
  have hsq_le : (mu.real A) ^ 2 ≤ (⟪P f, f⟫_ℂ).re := by
    rw [← hnorm_sq]
    exact pow_le_pow_left₀ measureReal_nonneg hmu_le_norm 2
  have hinner_tend : Filter.Tendsto
      (fun α ↦ (⟪U (-MvPolynomial.eval (n α) p) f, f⟫_ℂ).re) q (𝓝 (⟪P f, f⟫_ℂ).re) := by
    have ht := Dynamics.tendsto_inner_wotIPLim q (V := fun α ↦ U (-MvPolynomial.eval (n α) p))
      ⟨1, fun α ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
        rw [hU_iso, one_mul]⟩ f f
    dsimp only [P]
    rw [Dynamics.polyWotIPLim_def]
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have hS_mem : {α : PartialSemigroup.NonemptyFinset ℕ |
      (mu.real A) ^ 2 - eps < (⟪U (-MvPolynomial.eval (n α) p) f, f⟫_ℂ).re} ∈ q :=
    hinner_tend (Ioi_mem_nhds (by linarith))
  obtain ⟨α, hα⟩ := q.nonempty_of_mem hS_mem
  refine ⟨n α, ?_, hn_mem α⟩
  dsimp only [Set.mem_ofPred_eq] at hα ⊢
  rwa [inner_compZPow_indicator T hT hA (-MvPolynomial.eval (n α) p), Complex.ofReal_re] at hα

end PolynomialKhintchineTheorem

/-! ### 3. Unconditional Consequences -/

section PolynomialKhintchineCorollaries

/-- **Norm-divergent `IP*` polynomial Khintchine recurrence**: under the hypotheses of
`bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine`, the polynomial Khintchine return-time
set is `Set.IsNormDivIPStar` in `Fin d → ℤ`. -/
theorem bergelsonFurstenbergMcCutcheon_normDivIPStar_poly_khintchine {d : ℕ}
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {p : MvPolynomial (Fin d) ℤ} (hp : ∀ c : ℤ, p ≠ MvPolynomial.C c)
    (hp0 : MvPolynomial.eval 0 p = 0)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ({n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsNormDivIPStar :=
  (bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine T hT hp hp0 hA hε).isNormDivIPStar

/-- **Unrestricted zero-constant-term polynomial Khintchine `IP*` recurrence**: for any
`p : MvPolynomial (Fin d) ℤ` with `MvPolynomial.eval 0 p = 0` (including the zero polynomial),
invertible probability-preserving `T : X ≃ᵐ X`, measurable `A : Set X`, and `0 < ε`, the
polynomial Khintchine return-time set is `Set.IsIPStar`. -/
theorem isIPStar_poly_khintchine_of_eval_zero {d : ℕ}
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {p : MvPolynomial (Fin d) ℤ} (hp0 : MvPolynomial.eval 0 p = 0)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ({n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsIPStar := by
  by_cases hp : ∀ c : ℤ, p ≠ MvPolynomial.C c
  · exact bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine T hT hp hp0 hA hε
  · push Not at hp
    obtain ⟨c, rfl⟩ := hp
    rw [MvPolynomial.eval_C] at hp0
    subst hp0
    rw [map_zero, polyKhintchine_zero_eq_univ T μ A hε]
    exact Set.isIPStar_univ

/-- **Univariate `Polynomial ℤ` Khintchine `IP*` recurrence**: for any invertible
probability-preserving transformation `T : X ≃ᵐ X`, univariate integer polynomial
`p : Polynomial ℤ` satisfying `p.eval 0 = 0`, measurable `A : Set X`, and `0 < ε`, the integer
return-time set `{n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}` is
`Set.IsIPStar`. -/
theorem isIPStar_poly_khintchine_univariate
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ({n : ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).IsIPStar := by
  let q : MvPolynomial (Fin 1) ℤ := p.eval₂ MvPolynomial.C (MvPolynomial.X 0)
  have hq0 : MvPolynomial.eval 0 q = 0 := by rw [eval_mvPolyOfPoly, Pi.zero_apply, hp0]
  let emb : ℤ →+ (Fin 1 → ℤ) :=
    { toFun := fun n _ ↦ n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  convert isIPStar_preimage_addMonoidHom emb
    (isIPStar_poly_khintchine_of_eval_zero T hT hq0 hA hε) using 1
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    q, eval_mvPolyOfPoly]

/-- **Finite intersection of polynomial Khintchine return-time sets**: for any finite index set
`s : Finset ι` and families of invertible probability-preserving transformations
`T : ι → X ≃ᵐ X`, multivariate polynomials `p : ι → MvPolynomial (Fin d) ℤ` with
`MvPolynomial.eval 0 (p i) = 0`, measurable sets `A : ι → Set X`, and positive tolerances
`ε : ι → ℝ` on `s`, the joint return-time intersection over `i ∈ s` is `Set.IsIPStar`. -/
theorem isIPStar_biInter_poly_khintchine {ι : Type*} {d : ℕ}
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Finset ι) (T : ι → X ≃ᵐ X) (hT : ∀ i ∈ s, MeasurePreserving (T i) μ μ)
    {p : ι → MvPolynomial (Fin d) ℤ} (hp0 : ∀ i ∈ s, MvPolynomial.eval 0 (p i) = 0)
    {A : ι → Set X} (hA : ∀ i ∈ s, MeasurableSet (A i))
    {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    (⋂ i ∈ s, {n : Fin d → ℤ |
      (μ.real (A i)) ^ 2 - ε i <
        μ.real (A i ∩ ((T i).toEquiv ^ (-MvPolynomial.eval n (p i))) ⁻¹' A i)}).IsIPStar := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Set.isIPStar_univ
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (isIPStar_poly_khintchine_of_eval_zero (T a)
      (hT a (Finset.mem_insert_self a s)) (hp0 a (Finset.mem_insert_self a s))
      (hA a (Finset.mem_insert_self a s)) (hε a (Finset.mem_insert_self a s))).inter
      (ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hε i (Finset.mem_insert_of_mem hi)))

end PolynomialKhintchineCorollaries

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- **Unconditional zero-polynomial base case**: for `p = 0 : MvPolynomial (Fin d) ℤ` and any
`0 < ε`, the polynomial Khintchine return-time set on any probability space `(X, μ)` equals
`Set.univ` and is both `Set.IsIPStar` and `Set.IsIP0Star`. -/
theorem isIPStar_poly_khintchine_zero (d : ℕ)
    {X : Type u} [MeasurableSpace X] (T : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    let R : Set (Fin d → ℤ) :=
      {n : Fin d → ℤ |
        (μ.real A) ^ 2 - ε <
          μ.real (A ∩
            (T.toEquiv ^ (-MvPolynomial.eval n (0 : MvPolynomial (Fin d) ℤ))) ⁻¹' A)}
    R = Set.univ ∧ R.IsIPStar ∧ R.IsIP0Star := by
  have huniv := polyKhintchine_zero_eq_univ (d := d) T μ A hε
  exact ⟨huniv, huniv ▸ Set.isIPStar_univ, huniv ▸ Set.isIP0Star_univ⟩

/-- **Unconditional multivariate linear-form Khintchine `IP_0*` recurrence**: for any coefficient
vector `a : Fin d → ℤ`, invertible probability-preserving transformation `T : X ≃ᵐ X`, measurable
subset `A : Set X`, and `0 < ε`, the linear Khintchine return-time set
`{n : Fin d → ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-∑ j, a j * n j)) ⁻¹' A)}`
is `Set.IsIP0Star` (and consequently `Set.IsIPStar` and `Set.IsNormDivIPStar`), proved under
standard Lean axioms via quantitative `Δ_r*` Khintchine recurrence. -/
theorem isIP0Star_linear_khintchine {d : ℕ}
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (a : Fin d → ℤ)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    let R : Set (Fin d → ℤ) :=
      {n : Fin d → ℤ |
        (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-∑ j : Fin d, a j * n j)) ⁻¹' A)}
    R.IsIP0Star ∧ R.IsIPStar ∧ R.IsNormDivIPStar := by
  have h0 : (0 : ℤ) ∈ khintchineReturnTimesStrict T μ A ε := by
    rw [mem_khintchineReturnTimesStrict_iff]
    simp only [neg_zero, zpow_zero, Equiv.Perm.coe_one, Set.preimage_id, Set.inter_self]
    linarith [measureReal_sq_le_self μ A]
  have hipr_int := ((khintchine_delta_r_star hT hA hε).1).isIPrStar h0
  let L : (Fin d → ℤ) →+ ℤ :=
    { toFun := fun n ↦ ∑ j : Fin d, a j * n j
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib] }
  have hipr := isIPrStar_preimage_addMonoidHom L hipr_int
  have hR_eq : {n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-∑ j : Fin d, a j * n j)) ⁻¹' A)} =
      L ⁻¹' khintchineReturnTimesStrict T μ A ε := by
    ext n; simp [L, mem_khintchineReturnTimesStrict_iff]
  dsimp only
  rw [hR_eq]
  exact ⟨hipr.isDistinctIPrStar.isIP0Star, hipr.isIPStar, hipr.isIPStar.isNormDivIPStar⟩

private lemma zmodTwo_addRight_zpow_apply (m : ℤ) (x : ZMod 2) :
    ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv ^ m) x = x + (m : ZMod 2) := by
  have hpos : ∀ (k : ℕ) (y : ZMod 2),
      ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv ^ k) y = y + (k : ZMod 2) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change y + (k : ZMod 2) + 1 = y + ((k + 1 : ℕ) : ZMod 2)
      push_cast; ring
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpos k x
  | negSucc k =>
    have hp : ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv ^ (k + 1))
        (x - ((k + 1 : ℕ) : ZMod 2)) = x := by rw [hpos (k + 1)]; ring
    have hinv := congrArg ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv ^
      (-((k + 1 : ℕ) : ℤ))) hp
    rw [← Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, inv_mul_cancel,
      Equiv.Perm.one_apply] at hinv
    rw [Int.negSucc_eq]
    simpa [sub_eq_add_neg] using hinv.symm

/-- **Sharpness of `MvPolynomial.eval 0 p = 0`**: on `ZMod 2` equipped with its uniform
probability measure `ZMod.uniformMeasure 2` and unit translation `MeasurableEquiv.addRight 1`
(`T.toEquiv = Equiv.addRight 1`), taking `d = 1`, `p = X 0 + 1`, `A = {0}`, and `ε = 1 / 8`
satisfies every hypothesis of `bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine` except
`MvPolynomial.eval 0 p = 0`, yet the return-time set equals `{n : Fin 1 → ℤ | Odd (n 0)}` and
fails `Set.IsNormDivIPStar` (and hence `Set.IsIPStar`). -/
theorem not_isNormDivIPStar_poly_khintchine_add_one :
    let μ : Measure (ZMod 2) := ZMod.uniformMeasure 2
    let T : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight 1
    let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 + 1
    let A : Set (ZMod 2) := {0}
    let ε : ℝ := 1 / 8
    let R : Set (Fin 1 → ℤ) :=
      {n : Fin 1 → ℤ |
        (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}
    T.toEquiv = Equiv.addRight 1 ∧
      MeasurePreserving T μ μ ∧
      (∀ c : ℤ, p ≠ MvPolynomial.C c) ∧
      MvPolynomial.eval 0 p ≠ 0 ∧
      MeasurableSet A ∧
      0 < ε ∧
      R = {n : Fin 1 → ℤ | Odd (n 0)} ∧
      ¬ R.IsNormDivIPStar ∧
      ¬ R.IsIPStar := by
  let μ : Measure (ZMod 2) := ZMod.uniformMeasure 2
  let T : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight 1
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 + 1
  let A : Set (ZMod 2) := {0}
  let ε : ℝ := 1 / 8
  let R : Set (Fin 1 → ℤ) :=
    {n : Fin 1 → ℤ |
      (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}
  have hp_nc : ∀ c : ℤ, p ≠ MvPolynomial.C c := fun c hc ↦ by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℤ)) hc
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ))) hc
    simp only [p, map_add, MvPolynomial.eval_X, map_one, Pi.zero_apply, MvPolynomial.eval_C]
      at h0 h1
    omega
  have hμA : μ.real A = 1 / 2 := by simp [μ, A]
  have hR_eq : R = {n : Fin 1 → ℤ | Odd (n 0)} := by
    ext n
    simp only [R, p, Set.mem_ofPred_eq, hμA, ε, map_add, MvPolynomial.eval_X, map_one]
    rw [show (1 / 2 : ℝ) ^ 2 - 1 / 8 = 1 / 8 by norm_num]
    have hpre : (T.toEquiv ^ (-(n 0 + 1))) ⁻¹' A = {((n 0 + 1 : ℤ) : ZMod 2)} := by
      ext x
      simp only [Set.mem_preimage, A, Set.mem_singleton_iff, T, zmodTwo_addRight_zpow_apply,
        Int.cast_neg]
      exact ⟨fun hx ↦ eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx),
        fun hx ↦ by rw [hx, add_neg_cancel]⟩
    rw [hpre]
    have hodd_iff : Odd (n 0) ↔ ((n 0 + 1 : ℤ) : ZMod 2) = 0 := by
      rw [← Int.not_even_iff_odd, Int.even_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun hne ↦ ⟨(n 0 + 1) / 2, by omega⟩, fun ⟨k, hk⟩ hev ↦ by omega⟩
    by_cases hz : ((n 0 + 1 : ℤ) : ZMod 2) = 0
    · simp only [A, hz, Set.inter_self, hμA, hodd_iff.mpr hz, iff_true]; norm_num
    · have hdisj : (A ∩ {((n 0 + 1 : ℤ) : ZMod 2)} : Set (ZMod 2)) = ∅ := by
        ext x
        simp only [A, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact Ne.symm hz
      simp only [hdisj, measureReal_empty, mt hodd_iff.mp hz, iff_false]; norm_num
  have hnot_nd : ¬ R.IsNormDivIPStar := by
    rw [hR_eq, Set.isNormDivIPStar_iff]
    intro hnd
    let x : Stream' (Fin 1 → ℤ) := fun k _ ↦ ((k : ℤ) + 1) + ((k : ℤ) + 1)
    have hx_tend : Tendsto (fun k ↦ ‖x.get k‖) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_ge B
      refine ⟨K, fun k hk ↦ ?_⟩
      have hle := norm_le_pi_norm (x.get k) 0
      have hval : ‖x.get k 0‖ = 2 * ((k : ℝ) + 1) := by
        dsimp only [x, Stream'.get]
        rw [Int.norm_eq_abs, abs_of_nonneg (by positivity)]
        push_cast; ring
      linarith [hK.trans (Nat.cast_le.mpr hk)]
    have hB : ({s : Fin 1 → ℤ | Even (s 0)}).IsNormDivIPSet := by
      refine ⟨x, hx_tend, fun s hs ↦ ?_⟩
      obtain ⟨H, _, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp hs
      simp only [Set.mem_ofPred_eq, Finset.sum_apply]
      exact ⟨∑ k ∈ H, ((k : ℤ) + 1), by dsimp only [x, Stream'.get]; rw [Finset.sum_add_distrib]⟩
    obtain ⟨s, hs_odd, hs_even⟩ := hnd hB
    exact (Int.not_even_iff_odd.mpr hs_odd) hs_even
  exact ⟨rfl, ZMod.measurePreserving_add_one 2, hp_nc, by simp, measurableSet_singleton 0,
    by norm_num, hR_eq, hnot_nd, fun hip ↦ hnot_nd hip.isNormDivIPStar⟩

private lemma bernoulliPiShift_zpow_apply (m : ℤ) (ω : ℤ → Bool) (i : ℤ) :
    (((MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool)
      (Equiv.addRight (-1 : ℤ))).toEquiv ^ m) ω) i = ω (i + m) := by
  let T : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (-1 : ℤ))
  have h1 : ∀ (η : ℤ → Bool) (j : ℤ), T η j = η (j + 1) := fun η j ↦ by
    change MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (-1 : ℤ)) η j =
      η (j + 1)
    conv_lhs => rw [← add_neg_cancel_right j (1 : ℤ)]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℤ ↦ Bool)
      (Equiv.addRight (-1 : ℤ)) η (j + 1)
  have hpos : ∀ (k : ℕ) (η : ℤ → Bool) (j : ℤ),
      ((T.toEquiv ^ k) η) j = η (j + (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => intro η j; simp
    | succ k ih =>
      intro η j
      rw [pow_succ', Equiv.Perm.mul_apply]
      change T ((T.toEquiv ^ k) η) j = η (j + ((k + 1 : ℕ) : ℤ))
      rw [h1, ih]
      congr 1; push_cast; ring
  cases m with
  | ofNat k => exact hpos k ω i
  | negSucc k =>
    rw [Int.negSucc_eq]
    let η : ℤ → Bool := fun j ↦ ω (j - ((k + 1 : ℕ) : ℤ))
    have hp : (T.toEquiv ^ (k + 1)) η = ω := by
      ext j; rw [hpos (k + 1)]; dsimp only [η]; congr 1; omega
    have hinv := congrArg (T.toEquiv ^ (-((k + 1 : ℕ) : ℤ))) hp
    rw [← Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, inv_mul_cancel,
      Equiv.Perm.one_apply] at hinv
    have hi := congrFun hinv.symm i
    dsimp only [T, η] at hi
    exact hi.trans (congrArg ω (by omega))

/-- **Sharpness of `0 < ε`**: on `ℤ → Bool` equipped with the fair Bernoulli product measure
`Measure.infinitePi (fun _ : ℤ ↦ uniformBoolMeasure)` and bilateral unit shift
`MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (-1 : ℤ))`, taking `d = 1`,
`p = MvPolynomial.X 0`, `A = {ω | ω 0 = true}`, and `ε = 0` satisfies every hypothesis of
`bergelsonFurstenbergMcCutcheon_ipStar_poly_khintchine` except `0 < ε`, yet the return-time set
equals `{(0 : Fin 1 → ℤ)}` and fails `Set.IsNormDivIPStar` (and hence `Set.IsIPStar`). -/
theorem not_isNormDivIPStar_poly_khintchine_eps_zero :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let T : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
      MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (-1 : ℤ))
    let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
    let A : Set (ℤ → Bool) := {ω | ω 0 = true}
    let R : Set (Fin 1 → ℤ) :=
      {n : Fin 1 → ℤ |
        (μ.real A) ^ 2 - 0 < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}
    MeasurePreserving T μ μ ∧
      (∀ c : ℤ, p ≠ MvPolynomial.C c) ∧
      MvPolynomial.eval 0 p = 0 ∧
      MeasurableSet A ∧
      R = {0} ∧
      ¬ R.IsNormDivIPStar ∧
      ¬ R.IsIPStar := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let T : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (-1 : ℤ))
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  let A : Set (ℤ → Bool) := {ω | ω 0 = true}
  let R : Set (Fin 1 → ℤ) :=
    {n : Fin 1 → ℤ |
      (μ.real A) ^ 2 - 0 < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}
  have hT_eq : (⇑T : (ℤ → Bool) → (ℤ → Bool)) = coordShift (· + (1 : ℤ)) := by
    ext ω i
    rw [coordShift_apply]
    conv_lhs => rw [← add_neg_cancel_right i (1 : ℤ)]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℤ ↦ Bool)
      (Equiv.addRight (-1 : ℤ)) ω (i + 1)
  have hT : MeasurePreserving T μ μ := by
    rw [hT_eq]
    exact measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ))
  have hp_nc : ∀ c : ℤ, p ≠ MvPolynomial.C c := fun c hc ↦ by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℤ)) hc
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ))) hc
    simp only [p, MvPolynomial.eval_X, Pi.zero_apply, MvPolynomial.eval_C] at h0 h1
    omega
  have hcoord_meas : ∀ j : ℤ, μ {ω : ℤ → Bool | ω j = true} = (2 : ℝ≥0∞)⁻¹ := fun j ↦ by
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ uniformBoolMeasure) j
    have hm : μ ((fun ω : ℤ → Bool ↦ ω j) ⁻¹' {true}) = uniformBoolMeasure {true} := by
      rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton true), hmap]
    rw [uniformBoolMeasure_singleton] at hm
    exact hm
  have hμA : μ.real A = 1 / 2 := by
    rw [measureReal_def, show A = {ω : ℤ → Bool | ω 0 = true} from rfl, hcoord_meas 0]; norm_num
  have hindep : iIndepFun (fun (j : ℤ) (ω : ℤ → Bool) ↦ ω j) μ := by
    simpa using iIndepFun_infinitePi (P := fun _ : ℤ ↦ uniformBoolMeasure)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hR_eq : R = {0} := by
    ext n
    simp only [R, p, Set.mem_ofPred_eq, Set.mem_singleton_iff, MvPolynomial.eval_X, sub_zero, hμA]
    by_cases hn0 : n 0 = 0
    · have hn_eq : n = 0 := funext fun i ↦ by rw [Subsingleton.elim i 0, Pi.zero_apply, hn0]
      rw [hn0, neg_zero, zpow_zero, Equiv.Perm.coe_one, Set.preimage_id, Set.inter_self, hμA]
      simp only [hn_eq, iff_true]; norm_num
    · have hn_ne : n ≠ 0 := fun h ↦ hn0 (congrFun h 0)
      have hpre : (T.toEquiv ^ (-n 0)) ⁻¹' A = {ω : ℤ → Bool | ω (-n 0) = true} := by
        ext ω
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, T, bernoulliPiShift_zpow_apply,
          zero_add]
      rw [hpre]
      have hind := hindep.indepFun (by omega : (0 : ℤ) ≠ -n 0)
      have hinter : μ (A ∩ {ω : ℤ → Bool | ω (-n 0) = true}) =
          (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        have hi := hind.measure_inter_preimage_eq_mul (s := {true}) (t := {true})
          (measurableSet_singleton true) (measurableSet_singleton true)
        calc μ (A ∩ {ω : ℤ → Bool | ω (-n 0) = true})
            = μ {ω : ℤ → Bool | ω 0 = true} * μ {ω : ℤ → Bool | ω (-n 0) = true} := hi
          _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by rw [hcoord_meas 0, hcoord_meas (-n 0)]
      have hreal : μ.real (A ∩ {ω : ℤ → Bool | ω (-n 0) = true}) = 1 / 4 := by
        rw [measureReal_def, hinter, ENNReal.toReal_mul]; norm_num
      simp only [hreal, hn_ne, iff_false]; norm_num
  have hnot_nd : ¬ R.IsNormDivIPStar := by
    rw [hR_eq, Set.isNormDivIPStar_iff]
    intro hnd
    let x : Stream' (Fin 1 → ℤ) := fun k _ ↦ (k : ℤ) + 1
    have hx_tend : Tendsto (fun k ↦ ‖x.get k‖) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_ge B
      refine ⟨K, fun k hk ↦ ?_⟩
      have hle := norm_le_pi_norm (x.get k) 0
      have hval : ‖x.get k 0‖ = (k : ℝ) + 1 := by
        dsimp only [x, Stream'.get]
        rw [Int.norm_eq_abs, abs_of_nonneg (by positivity)]
        push_cast; ring
      linarith [hK.trans (Nat.cast_le.mpr hk)]
    have hB : ({s : Fin 1 → ℤ | 0 < s 0}).IsNormDivIPSet := by
      refine ⟨x, hx_tend, fun s hs ↦ ?_⟩
      obtain ⟨H, ⟨k₀, hk₀⟩, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp hs
      simp only [Set.mem_ofPred_eq, Finset.sum_apply]
      exact lt_of_lt_of_le (by simp [x, Stream'.get])
        (Finset.single_le_sum (f := fun k ↦ x.get k 0)
          (fun k _ ↦ by dsimp only [x, Stream'.get]; positivity) hk₀)
    obtain ⟨s, hs0, hs_pos⟩ := hnd hB
    rw [Set.mem_singleton_iff] at hs0
    subst hs0
    exact lt_irrefl (0 : ℤ) hs_pos
  exact ⟨hT, hp_nc, by simp, (measurableSet_singleton true).preimage (measurable_pi_apply 0),
    hR_eq, hnot_nd, fun hip ↦ hnot_nd hip.isNormDivIPStar⟩

end BaseCasesAndSharpness

end MeasureTheory
