module

public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.ShintaniWhittakerCore
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mirabolic Inner Products, Plancherel Volume Factors, and Spherical Unfolding

This module builds on `ShintaniWhittakerCore` to establish the all-rank unramified
Whittaker--Plancherel unfolding bridge on
$\mathrm{U}(n)(F_v) \times \mathrm{U}(n + 1)(F_v) \simeq
\mathrm{GL}_n(F_v) \times \mathrm{GL}_{n + 1}(F_v)$ together with a first-principles Cartan-to-
Whittaker proof of Harris's local period identity for
$\mathrm{GL}_1(F_v) \hookrightarrow \mathrm{GL}_2(F_v)$.

## Main declarations

* `rankinSelbergCentral`, `rankinSelbergCentral_eq_nonnegDominant_tsum`:
  central Jacquet--Piatetski-Shapiro--Shalika Rankin--Selberg local zeta integral at $s = 1 / 2$
  and its all-rank reduction to $\Lambda_{n, \ge 0}^+$.
* `mirabolicWhittakerInner`, `mirabolicWhittakerInner_eq_nonnegDominant_tsum`,
  `mirabolicWhittakerInner_eq_one_sub_mul_cauchy`:
  mirabolic Whittaker inner-product integral on $N_{n + 1} \backslash P_{n + 1}$ and the all-rank
  Kondo--Jacquet--Shalika $(1 - q^{-(n + 1)})$ reduction to the Cauchy--Littlewood sum.
* `localRankinSelbergL`, `localBaseChangeRankinSelbergL`, `localUnitaryAdjointL`,
  `splitUnitaryVolumeFactor`, `ichinoIkedaUnramifiedRatio`, `whittakerPlancherelRatio`,
  `whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_eval`,
  `whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_cauchyLittlewood`:
  local Euler factors, split unitary volume factors $\Delta_{\mathrm{U}(m)}^{\mathrm{split}}(q)$,
  and the all-rank normalized Whittaker--Plancherel unfolding ratio theorem.
* `rankOne_rankinSelbergCentral_eq`, `rankTwo_cauchyLittlewood_hasSum`,
  `rankTwo_mirabolicWhittakerInner_eq`, `macdonaldSphericalGL2Pos`, `macdonaldSphericalGL2Diag`,
  `cartanMatrixIntegralGL2`, `cartanMatrixIntegralGL2_eq_ichinoIkedaRatio`,
  `cartanMatrixIntegralGL2_eq_whittakerPlancherelRatio`:
  first-principles proof of Harris's local Whittaker--Plancherel theorem on
  $\mathrm{GL}_1(F_v) \hookrightarrow \mathrm{GL}_2(F_v)$, concrete $n = 1, 2$ witnesses,
  large-$q$ compact-limit asymptotics, and mirabolic/Plancherel volume sharpness counterexamples.

## References

* A. Ichino and T. Ikeda, *Geom. Funct. Anal.* **19** (2010), 1378--1425.
* R. N. Harris, *Int. Math. Res. Not.* **2014** (2014), 303--389.
-/

@[expose] public section

open Finset Filter Topology

namespace UnitaryShimura.MacdonaldBesselIntegral.WhittakerUnfold

/-! ### All-rank Rankin--Selberg zeta, mirabolic inner product, and Plancherel unfolding ratio -/

section AllRankPlancherelBridge

/-- Unramified local Jacquet--Piatetski-Shapiro--Shalika Rankin--Selberg integral at $s = 1 / 2$
on $N_n(F_v) \backslash \mathrm{GL}_n(F_v)$. -/
noncomputable def rankinSelbergCentral {n : ℕ}
    (S_pi : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ)
    (S_sig : (Fin n → ℤ) → (Fin n → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) : ℂ :=
  ∑' lam : Fin n → ℤ,
    iwasawaTorusWeight (qHalf ^ 2) lam *
      shintaniWhittaker S_pi qHalf alpha (mirabolicExtend lam) *
      shintaniWhittaker S_sig qHalf beta lam

/-- **All-rank Rankin--Selberg reduction to $\Lambda_{n, \ge 0}^+$**: support vanishing and
`borelModulus_rankinSelberg_eq` reduce `rankinSelbergCentral` to the Cauchy--Littlewood series. -/
theorem rankinSelbergCentral_eq_nonnegDominant_tsum {n : ℕ}
    (S_pi : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ)
    (S_sig : (Fin n → ℤ) → (Fin n → ℂ) → ℂ)
    {qHalf : ℂ} (hq : qHalf ≠ 0) (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) :
    rankinSelbergCentral S_pi S_sig qHalf alpha beta =
      ∑' lam : nonnegDominantCone n,
        qHalf ^ (-coweightDegree lam.1) *
          S_pi (mirabolicExtend lam.1) alpha * S_sig lam.1 beta := by
  let g : (Fin n → ℤ) → ℂ := fun lam ↦
    qHalf ^ (-coweightDegree lam) * S_pi (mirabolicExtend lam) alpha * S_sig lam beta
  have hterm (lam : Fin n → ℤ) :
      iwasawaTorusWeight (qHalf ^ 2) lam *
          shintaniWhittaker S_pi qHalf alpha (mirabolicExtend lam) *
          shintaniWhittaker S_sig qHalf beta lam =
        (nonnegDominantCone n).indicator g lam := by
    by_cases hmem : lam ∈ nonnegDominantCone n
    · rw [Set.indicator_of_mem hmem,
        shintaniWhittaker_of_dominant _ _ _ (isDominantCoweight_mirabolicExtend_iff.mpr hmem),
        shintaniWhittaker_of_dominant _ _ _ hmem.1]
      linear_combination
        S_pi (mirabolicExtend lam) alpha * S_sig lam beta * borelModulus_rankinSelberg_eq hq lam
    · rw [Set.indicator_of_notMem hmem,
        shintaniWhittaker_mirabolicExtend_eq_zero_of_not_nonneg _ _ _ hmem, mul_zero, zero_mul]
  unfold rankinSelbergCentral
  simp_rw [hterm]
  exact (tsum_subtype (nonnegDominantCone n) g).symm

/-- Mirabolic Whittaker inner-product integral on
$N_{n + 1}(F_v) \backslash P_{n + 1}(F_v) \simeq N_n(F_v) \backslash \mathrm{GL}_n(F_v)$. -/
noncomputable def mirabolicWhittakerInner {n : ℕ}
    (S_pi : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ)
    (qHalf : ℂ) (alpha gamma : Fin (n + 1) → ℂ) : ℂ :=
  ∑' mu : Fin n → ℤ,
    iwasawaTorusWeight (qHalf ^ 2) mu *
      shintaniWhittaker S_pi qHalf alpha (mirabolicExtend mu) *
      shintaniWhittaker S_pi qHalf gamma (mirabolicExtend mu)

/-- **All-rank mirabolic inner-product reduction to $\Lambda_{n, \ge 0}^+$**. -/
theorem mirabolicWhittakerInner_eq_nonnegDominant_tsum {n : ℕ}
    (S_pi : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ)
    {qHalf : ℂ} (hq : qHalf ≠ 0) (alpha gamma : Fin (n + 1) → ℂ) :
    mirabolicWhittakerInner S_pi qHalf alpha gamma =
      ∑' mu : nonnegDominantCone n,
        (qHalf ^ 2) ^ (-coweightDegree mu.1) *
          S_pi (mirabolicExtend mu.1) alpha * S_pi (mirabolicExtend mu.1) gamma := by
  let g : (Fin n → ℤ) → ℂ := fun mu ↦
    (qHalf ^ 2) ^ (-coweightDegree mu) *
      S_pi (mirabolicExtend mu) alpha * S_pi (mirabolicExtend mu) gamma
  have hterm (mu : Fin n → ℤ) :
      iwasawaTorusWeight (qHalf ^ 2) mu *
          shintaniWhittaker S_pi qHalf alpha (mirabolicExtend mu) *
          shintaniWhittaker S_pi qHalf gamma (mirabolicExtend mu) =
        (nonnegDominantCone n).indicator g mu := by
    by_cases hmem : mu ∈ nonnegDominantCone n
    · have hmir : IsDominantCoweight (mirabolicExtend mu) :=
        isDominantCoweight_mirabolicExtend_iff.mpr hmem
      rw [Set.indicator_of_mem hmem, shintaniWhittaker_of_dominant _ _ _ hmir,
        shintaniWhittaker_of_dominant _ _ _ hmir]
      linear_combination S_pi (mirabolicExtend mu) alpha * S_pi (mirabolicExtend mu) gamma *
        borelModulus_mirabolic_eq hq mu
    · rw [Set.indicator_of_notMem hmem,
        shintaniWhittaker_mirabolicExtend_eq_zero_of_not_nonneg _ _ _ hmem, mul_zero, zero_mul]
  unfold mirabolicWhittakerInner
  simp_rw [hterm]
  exact (tsum_subtype (nonnegDominantCone n) g).symm

/-- At rank $0 \to 1$ ($P_1 = \{1\} \subset \mathrm{GL}_1$), `mirabolicWhittakerInner` equals $1$
whenever $S_0(\alpha) = 1$ and $S_0(\gamma) = 1$. -/
theorem mirabolicWhittakerInner_rank_zero
    (S_one : (Fin 1 → ℤ) → (Fin 1 → ℂ) → ℂ)
    (qHalf : ℂ) {alpha gamma : Fin 1 → ℂ}
    (ha : S_one 0 alpha = 1) (hg : S_one 0 gamma = 1) :
    mirabolicWhittakerInner (n := 0) S_one qHalf alpha gamma = 1 := by
  unfold mirabolicWhittakerInner
  have huniv : (univ : Finset (Fin 0 → ℤ)) = {0} := by
    ext x
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subsingleton.elim x 0
  rw [tsum_fintype, huniv, sum_singleton, iwasawaTorusWeight_zero, mirabolicExtend_zero,
    shintaniWhittaker_zero _ _ _ ha, shintaniWhittaker_zero _ _ _ hg, one_mul, one_mul]

/-- **All-rank Kondo--Jacquet--Shalika mirabolic shift identity**: for any central-shift
equivariant character family `S_pi` on $\mathrm{GL}_{n + 1}$ with $|q^{-1}| < 1$,
$J_{\mathrm{mir}}(W_\alpha^\circ, W_{\alpha^\vee}^\circ) =
 (1 - q^{-(n + 1)}) \sum_{\lambda \in \Lambda_{n + 1, \ge 0}^+}
 q^{-|\lambda|} S_\lambda(\alpha) S_\lambda(\alpha^\vee)$. -/
theorem mirabolicWhittakerInner_eq_one_sub_mul_cauchy {n : ℕ}
    (S_pi : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℂ) → ℂ)
    {qHalf : ℂ} (hq : qHalf ≠ 0) (hnorm : ‖(qHalf ^ 2)⁻¹‖ < 1)
    {alpha : Fin (n + 1) → ℂ} (halpha : ∀ i : Fin (n + 1), alpha i ≠ 0)
    (hshift : ∀ (c : ℤ) (lam : Fin (n + 1) → ℤ),
      S_pi (centralShift c lam) alpha = (∏ i : Fin (n + 1), alpha i) ^ c * S_pi lam alpha)
    (hshift_dual : ∀ (c : ℤ) (lam : Fin (n + 1) → ℤ),
      S_pi (centralShift c lam) (satakeDual alpha) =
        (∏ i : Fin (n + 1), satakeDual alpha i) ^ c * S_pi lam (satakeDual alpha))
    (hsum : Summable fun lam : nonnegDominantCone (n + 1) ↦
      (qHalf ^ 2) ^ (-coweightDegree lam.1) *
        S_pi lam.1 alpha * S_pi lam.1 (satakeDual alpha)) :
    mirabolicWhittakerInner S_pi qHalf alpha (satakeDual alpha) =
      (1 - ((qHalf ^ 2)⁻¹) ^ (n + 1)) *
        ∑' lam : nonnegDominantCone (n + 1),
          (qHalf ^ 2) ^ (-coweightDegree lam.1) *
            S_pi lam.1 alpha * S_pi lam.1 (satakeDual alpha) := by
  set q : ℂ := qHalf ^ 2
  have hq0 : q ≠ 0 := pow_ne_zero 2 hq
  have hprod_ne : (∏ i : Fin (n + 1), alpha i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ halpha i
  let F : nonnegDominantCone n → ℂ := fun mu ↦
    q ^ (-coweightDegree mu.1) *
      S_pi (mirabolicExtend mu.1) alpha * S_pi (mirabolicExtend mu.1) (satakeDual alpha)
  let u : ℂ := q⁻¹ ^ (n + 1)
  have hu_norm : ‖u‖ < 1 := by
    dsimp only [u]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hnorm (Nat.succ_ne_zero n)
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hu_norm
    exact lt_irrefl 1 hu_norm
  let H : nonnegDominantCone (n + 1) → ℂ := fun lam ↦
    q ^ (-coweightDegree lam.1) * S_pi lam.1 alpha * S_pi lam.1 (satakeDual alpha)
  have hrew (p : nonnegDominantCone n × ℕ) :
      H ((nonnegDominantEquivMirabolicProdNat n).symm p) = F p.1 * u ^ p.2 := by
    rcases p with ⟨mu, r⟩
    dsimp only [H, F, u]
    rw [coweightDegree_nonnegDominantEquivMirabolicProdNat_symm,
      coe_nonnegDominantEquivMirabolicProdNat_symm, hshift (r : ℤ), hshift_dual (r : ℤ),
      prod_satakeDual, inv_zpow, zpow_natCast,
      show -(coweightDegree mu.1 + ((n + 1 : ℕ) : ℤ) * (r : ℤ)) =
        -coweightDegree mu.1 + -(((n + 1 : ℕ) : ℤ) * (r : ℤ)) by ring,
      zpow_add₀ hq0]
    have hqpow : q ^ (-(((n + 1 : ℕ) : ℤ) * (r : ℤ))) = (q⁻¹ ^ (n + 1)) ^ r := by
      rw [zpow_neg, ← inv_zpow, zpow_mul, zpow_natCast, zpow_natCast]
    have hcancel : (∏ i : Fin (n + 1), alpha i) ^ r *
        ((∏ i : Fin (n + 1), alpha i) ^ r)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero r hprod_ne)
    rw [hqpow]
    linear_combination
      q ^ (-coweightDegree mu.1) * S_pi (mirabolicExtend mu.1) alpha *
        S_pi (mirabolicExtend mu.1) (satakeDual alpha) * (q⁻¹ ^ (n + 1)) ^ r * hcancel
  have hsum_prod : Summable (fun p : nonnegDominantCone n × ℕ ↦ F p.1 * u ^ p.2) :=
    (((nonnegDominantEquivMirabolicProdNat n).symm.summable_iff (f := H)).mpr hsum).congr hrew
  have hsumG : Summable (fun r : ℕ ↦ u ^ r) := summable_geometric_of_norm_lt_one hu_norm
  have htsum_eq : ∑' lam : nonnegDominantCone (n + 1), H lam =
      (∑' mu : nonnegDominantCone n, F mu) * (1 - u)⁻¹ := by
    rw [← (nonnegDominantEquivMirabolicProdNat n).symm.tsum_eq H, tsum_congr hrew,
      hsum_prod.tsum_prod' fun mu ↦ hsumG.mul_left (F mu)]
    simp_rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hu_norm]
    exact tsum_mul_right
  have hmir : mirabolicWhittakerInner S_pi qHalf alpha (satakeDual alpha) =
      ∑' mu : nonnegDominantCone n, F mu :=
    mirabolicWhittakerInner_eq_nonnegDominant_tsum S_pi hq alpha (satakeDual alpha)
  change mirabolicWhittakerInner S_pi qHalf alpha (satakeDual alpha) =
    (1 - u) * ∑' lam : nonnegDominantCone (n + 1), H lam
  rw [hmir, htsum_eq, mul_comm (1 - u), mul_assoc, inv_mul_cancel₀ h1u, mul_one]

/-- Unramified local Rankin--Selberg Euler factor
$L(t, \alpha \times \beta) = \prod_{i, j} (1 - t \alpha_i \beta_j)^{-1}$. -/
noncomputable def localRankinSelbergL {m n : ℕ}
    (alpha : Fin m → ℂ) (beta : Fin n → ℂ) (t : ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - t * alpha i * beta j)⁻¹

/-- Definitional expansion of `localRankinSelbergL`. -/
theorem localRankinSelbergL_def {m n : ℕ}
    (alpha : Fin m → ℂ) (beta : Fin n → ℂ) (t : ℂ) :
    localRankinSelbergL alpha beta t =
      ∏ i : Fin m, ∏ j : Fin n, (1 - t * alpha i * beta j)⁻¹ :=
  rfl

/-- Split base-change Rankin--Selberg central Euler factor
$L_v(1 / 2, \mathrm{BC}(\pi_v) \times \mathrm{BC}(\sigma_v))$. -/
noncomputable def localBaseChangeRankinSelbergL {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) (qHalf : ℂ) : ℂ :=
  localRankinSelbergL alpha beta qHalf⁻¹ *
    localRankinSelbergL (satakeDual alpha) (satakeDual beta) qHalf⁻¹

/-- Definitional expansion of `localBaseChangeRankinSelbergL`. -/
theorem localBaseChangeRankinSelbergL_def {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) (qHalf : ℂ) :
    localBaseChangeRankinSelbergL alpha beta qHalf =
      localRankinSelbergL alpha beta qHalf⁻¹ *
        localRankinSelbergL (satakeDual alpha) (satakeDual beta) qHalf⁻¹ :=
  rfl

/-- Split unitary adjoint local Euler factor
$L_v(1, \pi_v, \mathrm{Ad}_{\mathrm{U}(m)}) = L(q^{-1}, \alpha \times \alpha^\vee)$. -/
noncomputable def localUnitaryAdjointL {m : ℕ} (alpha : Fin m → ℂ) (q : ℂ) : ℂ :=
  localRankinSelbergL alpha (satakeDual alpha) q⁻¹

/-- Definitional expansion of `localUnitaryAdjointL`. -/
theorem localUnitaryAdjointL_def {m : ℕ} (alpha : Fin m → ℂ) (q : ℂ) :
    localUnitaryAdjointL alpha q = localRankinSelbergL alpha (satakeDual alpha) q⁻¹ :=
  rfl

/-- Split unitary $L$-value / Macdonald volume factor
$\Delta_{\mathrm{U}(m)}^{\mathrm{split}}(q) = \prod_{k = 1}^m (1 - q^{-k})^{-1}$. -/
noncomputable def splitUnitaryVolumeFactor (m : ℕ) (q : ℂ) : ℂ :=
  ∏ k ∈ Icc 1 m, (1 - q⁻¹ ^ k)⁻¹

/-- Definitional expansion of `splitUnitaryVolumeFactor`. -/
theorem splitUnitaryVolumeFactor_def (m : ℕ) (q : ℂ) :
    splitUnitaryVolumeFactor m q = ∏ k ∈ Icc 1 m, (1 - q⁻¹ ^ k)⁻¹ :=
  rfl

/-- At rank $0$, $\Delta_{\mathrm{U}(0)}^{\mathrm{split}}(q) = 1$. -/
@[simp] theorem splitUnitaryVolumeFactor_zero (q : ℂ) : splitUnitaryVolumeFactor 0 q = 1 := by
  simp [splitUnitaryVolumeFactor]

/-- Step recursion $\Delta_{\mathrm{U}(m + 1)}^{\mathrm{split}}(q) =
\Delta_{\mathrm{U}(m)}^{\mathrm{split}}(q) \cdot (1 - q^{-(m + 1)})^{-1}$. -/
theorem splitUnitaryVolumeFactor_succ (m : ℕ) (q : ℂ) :
    splitUnitaryVolumeFactor (m + 1) q =
      splitUnitaryVolumeFactor m q * (1 - q⁻¹ ^ (m + 1))⁻¹ := by
  unfold splitUnitaryVolumeFactor
  have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, prod_insert (by simp), mul_comm]

/-- **All-rank mirabolic-to-$\mathrm{GL}_{r + 1}$ volume factor identity** ($n = r + 1 \ge 1$). -/
theorem splitUnitaryVolumeFactor_div_mirabolic_factors (r : ℕ) (q : ℂ) :
    splitUnitaryVolumeFactor r q / ((1 - q⁻¹ ^ (r + 2)) * (1 - q⁻¹ ^ (r + 1))) =
      splitUnitaryVolumeFactor (r + 2) q := by
  rw [splitUnitaryVolumeFactor_succ (r + 1) q, splitUnitaryVolumeFactor_succ r q,
    div_eq_mul_inv, mul_inv]
  ring

/-- Unramified local Ichino--Ikeda period ratio on
$\mathrm{U}(n)(F_v) \times \mathrm{U}(n + 1)(F_v)$. -/
noncomputable def ichinoIkedaUnramifiedRatio {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) (qHalf : ℂ) : ℂ :=
  splitUnitaryVolumeFactor (n + 1) (qHalf ^ 2) *
    localBaseChangeRankinSelbergL alpha beta qHalf /
      (localUnitaryAdjointL alpha (qHalf ^ 2) * localUnitaryAdjointL beta (qHalf ^ 2))

/-- Definitional expansion of `ichinoIkedaUnramifiedRatio`. -/
theorem ichinoIkedaUnramifiedRatio_def {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) (qHalf : ℂ) :
    ichinoIkedaUnramifiedRatio alpha beta qHalf =
      splitUnitaryVolumeFactor (n + 1) (qHalf ^ 2) *
        localBaseChangeRankinSelbergL alpha beta qHalf /
          (localUnitaryAdjointL alpha (qHalf ^ 2) * localUnitaryAdjointL beta (qHalf ^ 2)) :=
  rfl

/-- Normalized local Whittaker--Plancherel unfolding ratio on
$\mathrm{GL}_{r + 1}(F_v) \hookrightarrow \mathrm{GL}_{r + 2}(F_v)$ ($n = r + 1 \ge 1$). -/
noncomputable def whittakerPlancherelRatio {r : ℕ}
    (S_pi : (Fin (r + 2) → ℤ) → (Fin (r + 2) → ℂ) → ℂ)
    (S_sig : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin (r + 2) → ℂ) (beta : Fin (r + 1) → ℂ) : ℂ :=
  splitUnitaryVolumeFactor r (qHalf ^ 2) *
    (rankinSelbergCentral S_pi S_sig qHalf alpha beta *
      rankinSelbergCentral S_pi S_sig qHalf (satakeDual alpha) (satakeDual beta)) /
    (mirabolicWhittakerInner S_pi qHalf alpha (satakeDual alpha) *
      mirabolicWhittakerInner S_sig qHalf beta (satakeDual beta))

/-- **All-rank Plancherel--Whittaker unfolding ratio theorem** ($n = r + 1 \ge 1$). -/
theorem whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_eval {r : ℕ}
    (S_pi : (Fin (r + 2) → ℤ) → (Fin (r + 2) → ℂ) → ℂ)
    (S_sig : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℂ) → ℂ)
    (qHalf : ℂ) (alpha : Fin (r + 2) → ℂ) (beta : Fin (r + 1) → ℂ)
    (hZ : rankinSelbergCentral S_pi S_sig qHalf alpha beta =
      localRankinSelbergL alpha beta qHalf⁻¹)
    (hZ_dual : rankinSelbergCentral S_pi S_sig qHalf (satakeDual alpha) (satakeDual beta) =
      localRankinSelbergL (satakeDual alpha) (satakeDual beta) qHalf⁻¹)
    (hJ_pi : mirabolicWhittakerInner S_pi qHalf alpha (satakeDual alpha) =
      (1 - ((qHalf ^ 2)⁻¹) ^ (r + 2)) * localUnitaryAdjointL alpha (qHalf ^ 2))
    (hJ_sig : mirabolicWhittakerInner S_sig qHalf beta (satakeDual beta) =
      (1 - ((qHalf ^ 2)⁻¹) ^ (r + 1)) * localUnitaryAdjointL beta (qHalf ^ 2)) :
    whittakerPlancherelRatio S_pi S_sig qHalf alpha beta =
      ichinoIkedaUnramifiedRatio alpha beta qHalf := by
  unfold whittakerPlancherelRatio ichinoIkedaUnramifiedRatio localBaseChangeRankinSelbergL
  rw [hZ, hZ_dual, hJ_pi, hJ_sig, ← splitUnitaryVolumeFactor_div_mirabolic_factors r (qHalf ^ 2)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Direct Cauchy--Littlewood-to-Ichino--Ikeda unfolding bridge** ($n = r + 1 \ge 1$): combines
`rankinSelbergCentral_eq_nonnegDominant_tsum`, `mirabolicWhittakerInner_eq_one_sub_mul_cauchy`, and
`whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_eval` so general-rank Cauchy--Littlewood directly
yields `whittakerPlancherelRatio = ichinoIkedaUnramifiedRatio`. -/
theorem whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_cauchyLittlewood {r : ℕ}
    (S_pi : (Fin (r + 2) → ℤ) → (Fin (r + 2) → ℂ) → ℂ)
    (S_sig : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℂ) → ℂ)
    {qHalf : ℂ} (hq : qHalf ≠ 0) (hnorm : ‖(qHalf ^ 2)⁻¹‖ < 1)
    {alpha : Fin (r + 2) → ℂ} (halpha : ∀ i, alpha i ≠ 0)
    {beta : Fin (r + 1) → ℂ} (hbeta : ∀ j, beta j ≠ 0)
    (hshift_pi : ∀ (c : ℤ) (lam : Fin (r + 2) → ℤ),
      S_pi (centralShift c lam) alpha = (∏ i, alpha i) ^ c * S_pi lam alpha)
    (hshift_pi_dual : ∀ (c : ℤ) (lam : Fin (r + 2) → ℤ),
      S_pi (centralShift c lam) (satakeDual alpha) =
        (∏ i, satakeDual alpha i) ^ c * S_pi lam (satakeDual alpha))
    (hshift_sig : ∀ (c : ℤ) (mu : Fin (r + 1) → ℤ),
      S_sig (centralShift c mu) beta = (∏ j, beta j) ^ c * S_sig mu beta)
    (hshift_sig_dual : ∀ (c : ℤ) (mu : Fin (r + 1) → ℤ),
      S_sig (centralShift c mu) (satakeDual beta) =
        (∏ j, satakeDual beta j) ^ c * S_sig mu (satakeDual beta))
    (hcl_rs : (∑' lam : nonnegDominantCone (r + 1),
        qHalf ^ (-coweightDegree lam.1) * S_pi (mirabolicExtend lam.1) alpha * S_sig lam.1 beta) =
      localRankinSelbergL alpha beta qHalf⁻¹)
    (hcl_rs_dual : (∑' lam : nonnegDominantCone (r + 1),
        qHalf ^ (-coweightDegree lam.1) *
          S_pi (mirabolicExtend lam.1) (satakeDual alpha) * S_sig lam.1 (satakeDual beta)) =
      localRankinSelbergL (satakeDual alpha) (satakeDual beta) qHalf⁻¹)
    (hsum_pi : Summable fun lam : nonnegDominantCone (r + 2) ↦
      (qHalf ^ 2) ^ (-coweightDegree lam.1) * S_pi lam.1 alpha * S_pi lam.1 (satakeDual alpha))
    (hcl_pi : (∑' lam : nonnegDominantCone (r + 2),
        (qHalf ^ 2) ^ (-coweightDegree lam.1) * S_pi lam.1 alpha * S_pi lam.1 (satakeDual alpha)) =
      localUnitaryAdjointL alpha (qHalf ^ 2))
    (hsum_sig : Summable fun mu : nonnegDominantCone (r + 1) ↦
      (qHalf ^ 2) ^ (-coweightDegree mu.1) * S_sig mu.1 beta * S_sig mu.1 (satakeDual beta))
    (hcl_sig : (∑' mu : nonnegDominantCone (r + 1),
        (qHalf ^ 2) ^ (-coweightDegree mu.1) * S_sig mu.1 beta * S_sig mu.1 (satakeDual beta)) =
      localUnitaryAdjointL beta (qHalf ^ 2)) :
    whittakerPlancherelRatio S_pi S_sig qHalf alpha beta =
      ichinoIkedaUnramifiedRatio alpha beta qHalf := by
  refine whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_eval S_pi S_sig qHalf alpha beta
    ((rankinSelbergCentral_eq_nonnegDominant_tsum S_pi S_sig hq alpha beta).trans hcl_rs)
    ((rankinSelbergCentral_eq_nonnegDominant_tsum S_pi S_sig hq
      (satakeDual alpha) (satakeDual beta)).trans hcl_rs_dual) ?_ ?_
  · rw [mirabolicWhittakerInner_eq_one_sub_mul_cauchy S_pi hq hnorm halpha
      hshift_pi hshift_pi_dual hsum_pi, hcl_pi]
  · rw [mirabolicWhittakerInner_eq_one_sub_mul_cauchy S_sig hq hnorm hbeta
      hshift_sig hshift_sig_dual hsum_sig, hcl_sig]

end AllRankPlancherelBridge

/-! ### First-principles Harris Whittaker--Plancherel unfolding for GL_1 -> GL_2 -/

section RankOneUnfolding

private theorem summable_norm_mul_prod {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable fun a ↦ ‖f a‖) (hg : Summable fun b ↦ ‖g b‖) :
    Summable fun p : α × β ↦ ‖f p.1 * g p.2‖ := by
  have hfn : Summable fun a ↦ ‖‖f a‖‖ := hf.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hgn : Summable fun b ↦ ‖‖g b‖‖ := hg.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  exact (summable_mul_of_summable_norm hfn hgn).congr fun p ↦ (norm_mul (f p.1) (g p.2)).symm

private theorem sigmaFin_ext {k₁ k₂ : ℕ} {x : Fin (k₁ + 1)} {y : Fin (k₂ + 1)}
    (hk : k₁ = k₂) (hx : (x : ℕ) = (y : ℕ)) :
    (⟨k₁, x⟩ : Σ k : ℕ, Fin (k + 1)) = ⟨k₂, y⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₁) (Fin.ext hx)

private def natPairEquivSigma : ℕ × ℕ ≃ Σ k : ℕ, Fin (k + 1) where
  toFun ab := ⟨ab.1 + ab.2, ⟨ab.1, by omega⟩⟩
  invFun s := ((s.2 : ℕ), s.1 - (s.2 : ℕ))
  left_inv ab := by
    rcases ab with ⟨a, b⟩
    refine Prod.ext rfl ?_
    dsimp only
    omega
  right_inv s := by
    rcases s with ⟨k, ⟨j, hj⟩⟩
    refine sigmaFin_ext ?_ rfl
    dsimp only
    omega

private theorem hasSum_pow_mul_homogSymTwo {x y w : ℂ} (hx : ‖w * x‖ < 1) (hy : ‖w * y‖ < 1) :
    HasSum (fun k : ℕ ↦ w ^ k * homogSymTwo k x y)
      ((1 - w * x)⁻¹ * (1 - w * y)⁻¹) := by
  have hnx : Summable (fun j : ℕ ↦ ‖(w * x) ^ j‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hx
  have hny : Summable (fun j : ℕ ↦ ‖(w * y) ^ j‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hy
  let P : ℕ × ℕ → ℂ := fun ab ↦ (w * x) ^ ab.1 * (w * y) ^ ab.2
  have hnP : Summable (fun ab ↦ ‖P ab‖) := summable_norm_mul_prod hnx hny
  have hsP : Summable P := summable_mul_of_summable_norm hnx hny
  have hsig : Summable (P ∘ natPairEquivSigma.symm) :=
    (natPairEquivSigma.symm.summable_iff (f := P)).mpr hsP
  have hnsig : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦ ‖P (natPairEquivSigma.symm s)‖) :=
    (natPairEquivSigma.symm.summable_iff (f := fun ab ↦ ‖P ab‖)).mpr hnP
  have hfiber (k : ℕ) :
      (∑' j : Fin (k + 1), P (natPairEquivSigma.symm ⟨k, j⟩)) = w ^ k * homogSymTwo k x y := by
    rw [tsum_fintype]
    simp only [P, natPairEquivSigma, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (w * x) ^ j * (w * y) ^ (k - j))]
    rw [homogSymTwo_def, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hwk : w ^ k = w ^ j * w ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hwk, mul_pow, mul_pow]
    ring
  have hsum_k : Summable (fun k : ℕ ↦ w ^ k * homogSymTwo k x y) := by
    refine Summable.of_norm_bounded
      (g := fun k ↦ ∑' j : Fin (k + 1), ‖P (natPairEquivSigma.symm ⟨k, j⟩)‖)
      (hnsig.sigma' fun _ ↦ (hasSum_fintype _).summable) fun k ↦ ?_
    rw [← hfiber k, tsum_fintype, tsum_fintype]
    exact norm_sum_le _ _
  have hval : (∑' k : ℕ, w ^ k * homogSymTwo k x y) = (1 - w * x)⁻¹ * (1 - w * y)⁻¹ := by
    calc
      (∑' k : ℕ, w ^ k * homogSymTwo k x y)
          = ∑' k : ℕ, ∑' j : Fin (k + 1), (P ∘ natPairEquivSigma.symm) ⟨k, j⟩ :=
            tsum_congr fun k ↦ (hfiber k).symm
      _ = ∑' s : Σ k : ℕ, Fin (k + 1), (P ∘ natPairEquivSigma.symm) s :=
            (hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
      _ = ∑' ab : ℕ × ℕ, P ab := natPairEquivSigma.symm.tsum_eq P
      _ = (1 - w * x)⁻¹ * (1 - w * y)⁻¹ := by
            rw [← tsum_mul_tsum_of_summable_norm hnx hny,
              tsum_geometric_of_norm_lt_one hx, tsum_geometric_of_norm_lt_one hy]
  exact hval ▸ hsum_k.hasSum

/-- **Exact $\mathrm{GL}_2 \times \mathrm{GL}_1$ Rankin--Selberg central evaluation**. -/
theorem rankOne_rankinSelbergCentral_eq {qHalf : ℂ} (hq : qHalf ≠ 0)
    {alpha : Fin 2 → ℂ} {beta : ℂ}
    (h0 : ‖qHalf⁻¹ * alpha 0 * beta‖ < 1) (h1 : ‖qHalf⁻¹ * alpha 1 * beta‖ < 1) :
    rankinSelbergCentral schurRankTwo schurRankOne qHalf alpha (![beta] : Fin 1 → ℂ) =
      localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ := by
  rw [rankinSelbergCentral_eq_nonnegDominant_tsum _ _ hq,
    ← nonnegDominantOneEquivNat.symm.tsum_eq]
  have h0' : ‖(qHalf⁻¹ * beta) * alpha 0‖ < 1 := by
    rwa [show (qHalf⁻¹ * beta) * alpha 0 = qHalf⁻¹ * alpha 0 * beta by ring]
  have h1' : ‖(qHalf⁻¹ * beta) * alpha 1‖ < 1 := by
    rwa [show (qHalf⁻¹ * beta) * alpha 1 = qHalf⁻¹ * alpha 1 * beta by ring]
  have hterm (k : ℕ) :
      qHalf ^ (-coweightDegree (nonnegDominantOneEquivNat.symm k).1) *
          schurRankTwo (mirabolicExtend (nonnegDominantOneEquivNat.symm k).1) alpha *
          schurRankOne (nonnegDominantOneEquivNat.symm k).1 (![beta] : Fin 1 → ℂ) =
        (qHalf⁻¹ * beta) ^ k * homogSymTwo k (alpha 0) (alpha 1) := by
    have hcoe : (nonnegDominantOneEquivNat.symm k).1 = ![(k : ℤ)] := rfl
    rw [hcoe, show coweightDegree (![(k : ℤ)] : Fin 1 → ℤ) = (k : ℤ) by simp [coweightDegree_def],
      schurRankTwo_mirabolic_nat, show schurRankOne (![(k : ℤ)] : Fin 1 → ℤ) (![beta]) = beta ^ k by
        simp [schurRankOne_def], zpow_neg, ← inv_zpow, zpow_natCast, mul_pow]
    ring
  rw [tsum_congr hterm, (hasSum_pow_mul_homogSymTwo h0' h1').tsum_eq]
  simp only [localRankinSelbergL, Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue,
    Matrix.cons_val_zero]
  ring

private theorem sigmaFinPair_ext {p q : ℕ × ℕ} {x : Fin (p.2 + 1) × Fin (p.2 + 1)}
    {y : Fin (q.2 + 1) × Fin (q.2 + 1)} (hp1 : p.1 = q.1) (hp2 : p.2 = q.2)
    (hx1 : (x.1 : ℕ) = (y.1 : ℕ)) (hx2 : (x.2 : ℕ) = (y.2 : ℕ)) :
    (⟨p, x⟩ : Σ r : ℕ × ℕ, Fin (r.2 + 1) × Fin (r.2 + 1)) = ⟨q, y⟩ := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  dsimp only at hp1 hp2
  subst hp1 hp2
  exact congrArg (Sigma.mk _) (Prod.ext (Fin.ext hx1) (Fin.ext hx2))

private def matTwoNatEquivSigma :
    (ℕ × ℕ) × (ℕ × ℕ) ≃ Σ p : ℕ × ℕ, Fin (p.2 + 1) × Fin (p.2 + 1) where
  toFun q :=
    let r := min q.1.1 q.2.2
    ⟨(r, (q.1.1 - r) + (q.2.2 - r) + q.1.2 + q.2.1),
      (⟨(q.1.1 - r) + q.1.2, by omega⟩, ⟨(q.1.1 - r) + q.2.1, by omega⟩)⟩
  invFun s :=
    if s.1.2 ≤ (s.2.1 : ℕ) + (s.2.2 : ℕ) then
      ((s.1.1 + ((s.2.1 : ℕ) + (s.2.2 : ℕ) - s.1.2), s.1.2 - (s.2.2 : ℕ)),
        (s.1.2 - (s.2.1 : ℕ), s.1.1))
    else
      ((s.1.1, (s.2.1 : ℕ)), ((s.2.2 : ℕ), s.1.1 + (s.1.2 - (s.2.1 : ℕ) - (s.2.2 : ℕ))))
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    dsimp only
    by_cases h : (a - min a d) + (d - min a d) + b + c ≤
        ((a - min a d) + b) + ((a - min a d) + c)
    · rw [ite_eq_left h]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
    · rw [ite_eq_right h]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
  right_inv s := by
    rcases s with ⟨⟨r, m⟩, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
    dsimp only
    by_cases h : m ≤ i + j
    · rw [ite_eq_left h]
      refine sigmaFinPair_ext ?_ ?_ ?_ ?_
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
    · rw [ite_eq_right h]
      refine sigmaFinPair_ext ?_ ?_ ?_ ?_
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega

/-- **Exact $\mathrm{GL}_2 \times \mathrm{GL}_2$ Cauchy--Littlewood identity** (valid for all
$\alpha, \gamma \in \mathbb{C}^2$, including $\alpha_0 = \alpha_1$). -/
theorem rankTwo_cauchyLittlewood_hasSum {t : ℂ} {alpha gamma : Fin 2 → ℂ}
    (h00 : ‖t * alpha 0 * gamma 0‖ < 1) (h01 : ‖t * alpha 0 * gamma 1‖ < 1)
    (h10 : ‖t * alpha 1 * gamma 0‖ < 1) (h11 : ‖t * alpha 1 * gamma 1‖ < 1) :
    Summable (fun lam : nonnegDominantCone 2 ↦
        t ^ (coweightDegree lam.1).toNat * schurRankTwo lam.1 alpha * schurRankTwo lam.1 gamma) ∧
      (∑' lam : nonnegDominantCone 2,
          t ^ (coweightDegree lam.1).toNat *
            schurRankTwo lam.1 alpha * schurRankTwo lam.1 gamma) =
        localRankinSelbergL alpha gamma t := by
  let z00 := t * alpha 0 * gamma 0
  let z01 := t * alpha 0 * gamma 1
  let z10 := t * alpha 1 * gamma 0
  let z11 := t * alpha 1 * gamma 1
  have hn00 : Summable (fun n : ℕ ↦ ‖z00 ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h00
  have hn01 : Summable (fun n : ℕ ↦ ‖z01 ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h01
  have hn10 : Summable (fun n : ℕ ↦ ‖z10 ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h10
  have hn11 : Summable (fun n : ℕ ↦ ‖z11 ^ n‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h11
  let P1 : ℕ × ℕ → ℂ := fun ab ↦ z00 ^ ab.1 * z01 ^ ab.2
  let P2 : ℕ × ℕ → ℂ := fun cd ↦ z10 ^ cd.1 * z11 ^ cd.2
  have hnP1 : Summable (fun ab ↦ ‖P1 ab‖) := summable_norm_mul_prod hn00 hn01
  have hnP2 : Summable (fun cd ↦ ‖P2 cd‖) := summable_norm_mul_prod hn10 hn11
  let M : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q ↦ P1 q.1 * P2 q.2
  have hsumM : Summable M := summable_mul_of_summable_norm hnP1 hnP2
  have htsumM : ∑' q : (ℕ × ℕ) × (ℕ × ℕ), M q = localRankinSelbergL alpha gamma t := by
    dsimp only [M, P1, P2]
    rw [← tsum_mul_tsum_of_summable_norm hnP1 hnP2,
      ← tsum_mul_tsum_of_summable_norm hn00 hn01,
      ← tsum_mul_tsum_of_summable_norm hn10 hn11,
      tsum_geometric_of_norm_lt_one h00, tsum_geometric_of_norm_lt_one h01,
      tsum_geometric_of_norm_lt_one h10, tsum_geometric_of_norm_lt_one h11]
    simp only [localRankinSelbergL, Fin.prod_univ_two]
  have hsum_sig : Summable (M ∘ matTwoNatEquivSigma.symm) :=
    (matTwoNatEquivSigma.symm.summable_iff (f := M)).mpr hsumM
  have hmon (s : Σ p : ℕ × ℕ, Fin (p.2 + 1) × Fin (p.2 + 1)) :
      M (matTwoNatEquivSigma.symm s) =
        t ^ (2 * s.1.1 + s.1.2) * (alpha 0 * alpha 1) ^ s.1.1 * (gamma 0 * gamma 1) ^ s.1.1 *
          ((alpha 0 ^ (s.2.1 : ℕ) * alpha 1 ^ (s.1.2 - (s.2.1 : ℕ))) *
            (gamma 0 ^ (s.2.2 : ℕ) * gamma 1 ^ (s.1.2 - (s.2.2 : ℕ)))) := by
    rcases s with ⟨⟨r, m⟩, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
    simp only [M, P1, P2, z00, z01, z10, z11, matTwoNatEquivSigma, Equiv.coe_fn_symm_mk]
    by_cases h : m ≤ i + j
    · rw [ite_eq_left h]
      dsimp only
      have ht : t ^ (r + (i + j - m)) * t ^ (m - j) * (t ^ (m - i) * t ^ r) = t ^ (2 * r + m) := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      have ha0 : alpha 0 ^ (r + (i + j - m)) * alpha 0 ^ (m - j) = alpha 0 ^ r * alpha 0 ^ i := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      have hg0 : gamma 0 ^ (r + (i + j - m)) * gamma 0 ^ (m - i) = gamma 0 ^ r * gamma 0 ^ j := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      simp only [mul_pow]
      linear_combination
        alpha 0 ^ (r + (i + j - m)) * alpha 0 ^ (m - j) * alpha 1 ^ (m - i) * alpha 1 ^ r *
          gamma 0 ^ (r + (i + j - m)) * gamma 0 ^ (m - i) * gamma 1 ^ (m - j) * gamma 1 ^ r * ht +
        t ^ (2 * r + m) * alpha 1 ^ (m - i) * alpha 1 ^ r *
          gamma 0 ^ (r + (i + j - m)) * gamma 0 ^ (m - i) * gamma 1 ^ (m - j) * gamma 1 ^ r * ha0 +
        t ^ (2 * r + m) * alpha 0 ^ r * alpha 0 ^ i * alpha 1 ^ (m - i) * alpha 1 ^ r *
          gamma 1 ^ (m - j) * gamma 1 ^ r * hg0
    · rw [ite_eq_right h]
      dsimp only
      have ht : t ^ r * t ^ i * (t ^ j * t ^ (r + (m - i - j))) = t ^ (2 * r + m) := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      have ha1 : alpha 1 ^ j * alpha 1 ^ (r + (m - i - j)) = alpha 1 ^ r * alpha 1 ^ (m - i) := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      have hg1 : gamma 1 ^ i * gamma 1 ^ (r + (m - i - j)) = gamma 1 ^ r * gamma 1 ^ (m - j) := by
        simp only [← pow_add]
        exact congrArg _ (by omega)
      simp only [mul_pow]
      linear_combination
        alpha 0 ^ r * alpha 0 ^ i * alpha 1 ^ j * alpha 1 ^ (r + (m - i - j)) *
          gamma 0 ^ r * gamma 0 ^ j * gamma 1 ^ i * gamma 1 ^ (r + (m - i - j)) * ht +
        t ^ (2 * r + m) * alpha 0 ^ r * alpha 0 ^ i *
          gamma 0 ^ r * gamma 0 ^ j * gamma 1 ^ i * gamma 1 ^ (r + (m - i - j)) * ha1 +
        t ^ (2 * r + m) * alpha 0 ^ r * alpha 0 ^ i * alpha 1 ^ r * alpha 1 ^ (m - i) *
          gamma 0 ^ r * gamma 0 ^ j * hg1
  let eqv2 : nonnegDominantCone 2 ≃ ℕ × ℕ :=
    (nonnegDominantEquivMirabolicProdNat 1).trans
      ((Equiv.prodCongr nonnegDominantOneEquivNat (Equiv.refl ℕ)).trans (Equiv.prodComm ℕ ℕ))
  let G : ℕ × ℕ → ℂ := fun p ↦
    t ^ (2 * p.1 + p.2) *
      ((alpha 0 * alpha 1) ^ p.1 * homogSymTwo p.2 (alpha 0) (alpha 1)) *
      ((gamma 0 * gamma 1) ^ p.1 * homogSymTwo p.2 (gamma 0) (gamma 1))
  have hfiber (p : ℕ × ℕ) :
      (∑' x : Fin (p.2 + 1) × Fin (p.2 + 1), M (matTwoNatEquivSigma.symm ⟨p, x⟩)) = G p := by
    rw [tsum_fintype]
    simp_rw [hmon, ← mul_sum]
    have hprod_sum :
        (∑ x : Fin (p.2 + 1) × Fin (p.2 + 1),
            (alpha 0 ^ (x.1 : ℕ) * alpha 1 ^ (p.2 - (x.1 : ℕ))) *
              (gamma 0 ^ (x.2 : ℕ) * gamma 1 ^ (p.2 - (x.2 : ℕ)))) =
          homogSymTwo p.2 (alpha 0) (alpha 1) * homogSymTwo p.2 (gamma 0) (gamma 1) := by
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [← mul_sum]
      rw [← sum_mul,
        Fin.sum_univ_eq_sum_range (fun j ↦ alpha 0 ^ j * alpha 1 ^ (p.2 - j)),
        Fin.sum_univ_eq_sum_range (fun j ↦ gamma 0 ^ j * gamma 1 ^ (p.2 - j))]
      rfl
    rw [hprod_sum]
    dsimp only [G]
    ring
  have hnorm_sig : Summable (fun s : Σ p : ℕ × ℕ, Fin (p.2 + 1) × Fin (p.2 + 1) ↦
      ‖M (matTwoNatEquivSigma.symm s)‖) :=
    (matTwoNatEquivSigma.symm.summable_iff (f := fun q ↦ ‖M q‖)).mpr
      (summable_norm_mul_prod hnP1 hnP2)
  have hsumG : Summable G := by
    refine Summable.of_norm_bounded (g := fun p ↦
        ∑' x : Fin (p.2 + 1) × Fin (p.2 + 1), ‖M (matTwoNatEquivSigma.symm ⟨p, x⟩)‖)
      (hnorm_sig.sigma' fun _ ↦ (hasSum_fintype _).summable) fun p ↦ ?_
    rw [← hfiber p, tsum_fintype, tsum_fintype]
    exact norm_sum_le _ _
  have hG_eq_lam (lam : nonnegDominantCone 2) :
      G (eqv2 lam) =
        t ^ (coweightDegree lam.1).toNat * schurRankTwo lam.1 alpha * schurRankTwo lam.1 gamma := by
    obtain ⟨⟨mu, r⟩, rfl⟩ := (nonnegDominantEquivMirabolicProdNat 1).symm.surjective lam
    obtain ⟨m, rfl⟩ := nonnegDominantOneEquivNat.symm.surjective mu
    have heqv : eqv2 ((nonnegDominantEquivMirabolicProdNat 1).symm
        (nonnegDominantOneEquivNat.symm m, r)) = (r, m) := by simp [eqv2]
    rw [heqv]
    have hlam_val : ((nonnegDominantEquivMirabolicProdNat 1).symm
        (nonnegDominantOneEquivNat.symm m, r)).1 = ![((m + r : ℕ) : ℤ), (r : ℤ)] := by
      ext i
      fin_cases i
      · change (m : ℤ) + (r : ℤ) = ((m + r : ℕ) : ℤ)
        push_cast
        rfl
      · change (0 : ℤ) + (r : ℤ) = (r : ℤ)
        exact zero_add (r : ℤ)
    rw [hlam_val]
    have hdeg : (coweightDegree (![((m + r : ℕ) : ℤ), (r : ℤ)] : Fin 2 → ℤ)).toNat =
        2 * r + m := by
      simp only [coweightDegree_def, Fin.sum_univ_two]
      change (((m + r : ℕ) : ℤ) + (r : ℤ)).toNat = 2 * r + m
      omega
    have hS (xi : Fin 2 → ℂ) :
        schurRankTwo (![((m + r : ℕ) : ℤ), (r : ℤ)] : Fin 2 → ℤ) xi =
          (xi 0 * xi 1) ^ r * homogSymTwo m (xi 0) (xi 1) := by
      rw [schurRankTwo_def]
      have hle : (r : ℤ) ≤ ((m + r : ℕ) : ℤ) := by omega
      have hsub : (((m + r : ℕ) : ℤ) - (r : ℤ)).toNat = m := by omega
      change (if (r : ℤ) ≤ ((m + r : ℕ) : ℤ) then
          (xi 0 * xi 1) ^ (r : ℤ) * homogSymTwo (((m + r : ℕ) : ℤ) - (r : ℤ)).toNat (xi 0) (xi 1)
        else 0) = _
      rw [ite_eq_left hle, hsub, zpow_natCast]
    rw [hdeg, hS alpha, hS gamma]
  refine ⟨((eqv2.summable_iff (f := G)).mpr hsumG).congr hG_eq_lam, ?_⟩
  calc
    (∑' lam : nonnegDominantCone 2,
        t ^ (coweightDegree lam.1).toNat * schurRankTwo lam.1 alpha * schurRankTwo lam.1 gamma)
        = ∑' lam : nonnegDominantCone 2, G (eqv2 lam) := tsum_congr fun l ↦ (hG_eq_lam l).symm
    _ = ∑' p : ℕ × ℕ, G p := eqv2.tsum_eq G
    _ = ∑' p : ℕ × ℕ, ∑' x : Fin (p.2 + 1) × Fin (p.2 + 1),
          (M ∘ matTwoNatEquivSigma.symm) ⟨p, x⟩ := tsum_congr fun p ↦ (hfiber p).symm
    _ = ∑' s : Σ p : ℕ × ℕ, Fin (p.2 + 1) × Fin (p.2 + 1), (M ∘ matTwoNatEquivSigma.symm) s :=
          (hsum_sig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
    _ = ∑' q : (ℕ × ℕ) × (ℕ × ℕ), M q := matTwoNatEquivSigma.symm.tsum_eq M
    _ = localRankinSelbergL alpha gamma t := htsumM

/-- **Exact $\mathrm{GL}_2$ mirabolic Whittaker inner product**:
$J_{\mathrm{mir}}(W_\alpha^\circ, W_{\alpha^\vee}^\circ) =
 (1 - q^{-2}) L_v(1, \pi_v, \mathrm{Ad}_{\mathrm{U}(2)})$. -/
theorem rankTwo_mirabolicWhittakerInner_eq {qHalf : ℂ} (hq : qHalf ≠ 0)
    {alpha : Fin 2 → ℂ} (ha0 : alpha 0 ≠ 0) (ha1 : alpha 1 ≠ 0)
    (hnorm : ‖(qHalf ^ 2)⁻¹‖ < 1)
    (h01 : ‖(qHalf ^ 2)⁻¹ * alpha 0 * (alpha 1)⁻¹‖ < 1)
    (h10 : ‖(qHalf ^ 2)⁻¹ * alpha 1 * (alpha 0)⁻¹‖ < 1) :
    mirabolicWhittakerInner schurRankTwo qHalf alpha (satakeDual alpha) =
      (1 - ((qHalf ^ 2)⁻¹) ^ 2) * localUnitaryAdjointL alpha (qHalf ^ 2) := by
  have h00 : ‖(qHalf ^ 2)⁻¹ * alpha 0 * satakeDual alpha 0‖ < 1 := by
    simpa [satakeDual_apply, mul_assoc, mul_inv_cancel₀ ha0] using hnorm
  have h11 : ‖(qHalf ^ 2)⁻¹ * alpha 1 * satakeDual alpha 1‖ < 1 := by
    simpa [satakeDual_apply, mul_assoc, mul_inv_cancel₀ ha1] using hnorm
  obtain ⟨hsum_nat, hval_nat⟩ := rankTwo_cauchyLittlewood_hasSum h00 h01 h10 h11
  have hterm_eq (lam : nonnegDominantCone 2) :
      ((qHalf ^ 2)⁻¹) ^ (coweightDegree lam.1).toNat *
          schurRankTwo lam.1 alpha * schurRankTwo lam.1 (satakeDual alpha) =
        (qHalf ^ 2) ^ (-coweightDegree lam.1) *
          schurRankTwo lam.1 alpha * schurRankTwo lam.1 (satakeDual alpha) := by
    have hpow : ((qHalf ^ 2)⁻¹) ^ (coweightDegree lam.1).toNat =
        (qHalf ^ 2) ^ (-coweightDegree lam.1) := by
      rw [← zpow_natCast (qHalf ^ 2)⁻¹, Int.toNat_of_nonneg (coweightDegree_nonneg lam.2),
        inv_zpow, zpow_neg]
    rw [hpow]
  have halpha : ∀ i : Fin 2, alpha i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ha0
    · exact ha1
  rw [mirabolicWhittakerInner_eq_one_sub_mul_cauchy schurRankTwo hq hnorm halpha
      (schurRankTwo_centralShift ha0 ha1)
      (schurRankTwo_centralShift (inv_ne_zero ha0) (inv_ne_zero ha1))
      (hsum_nat.congr hterm_eq),
    ← tsum_congr hterm_eq, hval_nat]
  rfl

/-- Positive-cone Macdonald spherical value on $\mathrm{GL}_2(F_v)$ at $\mathrm{diag}(\varpi^k, 1)$
($k \ge 1$), valid for all $\alpha_0, \alpha_1 \in \mathbb{C}$ (including $\alpha_0 = \alpha_1$). -/
noncomputable def macdonaldSphericalGL2Pos (alpha : Fin 2 → ℂ) (qHalf : ℂ) (k : ℕ) : ℂ :=
  (1 + (qHalf ^ 2)⁻¹)⁻¹ * (qHalf⁻¹) ^ k *
    (homogSymTwo k (alpha 0) (alpha 1) -
      if 2 ≤ k then (qHalf ^ 2)⁻¹ * (alpha 0 * alpha 1) * homogSymTwo (k - 2) (alpha 0) (alpha 1)
      else 0)

/-- **Macdonald spherical matrix coefficient** $\Omega_\alpha(\mathrm{diag}(\varpi^m, 1))$ on
$\mathrm{GL}_2(F_v)$ restricted to $\mathrm{diag}(\mathrm{GL}_1(F_v), 1)$ ($m \in \mathbb{Z}$). -/
noncomputable def macdonaldSphericalGL2Diag (alpha : Fin 2 → ℂ) (qHalf : ℂ) (m : ℤ) : ℂ :=
  if m = 0 then 1
  else if 0 < m then macdonaldSphericalGL2Pos alpha qHalf m.natAbs
  else macdonaldSphericalGL2Pos (satakeDual alpha) qHalf m.natAbs

/-- Normalization $\Omega_\alpha(I_2) = 1$ at $m = 0$. -/
@[simp] theorem macdonaldSphericalGL2Diag_zero (alpha : Fin 2 → ℂ) (qHalf : ℂ) :
    macdonaldSphericalGL2Diag alpha qHalf 0 = 1 := by
  simp [macdonaldSphericalGL2Diag]

/-- Contragredient inversion symmetry $\Omega_\alpha(\mathrm{diag}(\varpi^{-m}, 1)) =
\Omega_{\alpha^\vee}(\mathrm{diag}(\varpi^m, 1))$ for all $m \in \mathbb{Z}$. -/
theorem macdonaldSphericalGL2Diag_neg (alpha : Fin 2 → ℂ) (qHalf : ℂ) (m : ℤ) :
    macdonaldSphericalGL2Diag alpha qHalf (-m) =
      macdonaldSphericalGL2Diag (satakeDual alpha) qHalf m := by
  unfold macdonaldSphericalGL2Diag
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Int.natAbs_neg, satakeDual_satakeDual]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hgt, Int.natAbs_neg]

/-- Agreement with Macdonald's classical $c$-function formula when $\alpha_0 \ne \alpha_1$. -/
theorem macdonaldSphericalGL2Pos_eq_cFunction {alpha : Fin 2 → ℂ} (hne : alpha 0 ≠ alpha 1)
    (qHalf : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    macdonaldSphericalGL2Pos alpha qHalf k =
      (1 + (qHalf ^ 2)⁻¹)⁻¹ * (qHalf⁻¹) ^ k *
        (((alpha 0 - (qHalf ^ 2)⁻¹ * alpha 1) / (alpha 0 - alpha 1)) * alpha 0 ^ k +
          ((alpha 1 - (qHalf ^ 2)⁻¹ * alpha 0) / (alpha 1 - alpha 0)) * alpha 1 ^ k) := by
  have hsub0 : alpha 0 - alpha 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [show alpha 1 - alpha 0 = -(alpha 0 - alpha 1) by ring]
  unfold macdonaldSphericalGL2Pos
  congr 1
  apply mul_left_cancel₀ hsub0
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [ite_eq_right (by omega : ¬ 2 ≤ 1), sub_zero, homogSymTwo_one]
    field_simp [hsub0]
    ring
  · have hm := mul_sub_homogSymTwo (k - 2) (alpha 0) (alpha 1)
    rw [show k - 2 + 1 = k - 1 by omega] at hm
    have hmul2 : (alpha 0 - alpha 1) *
        ((qHalf ^ 2)⁻¹ * (alpha 0 * alpha 1) * homogSymTwo (k - 2) (alpha 0) (alpha 1)) =
        (qHalf ^ 2)⁻¹ * alpha 1 * (alpha 0 * alpha 0 ^ (k - 1)) -
          (qHalf ^ 2)⁻¹ * alpha 0 * (alpha 1 * alpha 1 ^ (k - 1)) := by
      linear_combination (qHalf ^ 2)⁻¹ * (alpha 0 * alpha 1) * hm
    have hp0 : alpha 0 * alpha 0 ^ (k - 1) = alpha 0 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hp1 : alpha 1 * alpha 1 ^ (k - 1) = alpha 1 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [ite_eq_left (by omega : 2 ≤ k), mul_sub, mul_sub_homogSymTwo, hmul2, hp0, hp1,
      pow_succ, pow_succ]
    field_simp [hsub0]
    ring

/-- Concrete evaluations of `macdonaldSphericalGL2Pos` and `macdonaldSphericalGL2Diag`. -/
theorem macdonaldSphericalGL2Diag_concrete_examples :
    macdonaldSphericalGL2Pos (![1, 1] : Fin 2 → ℂ) 3 1 = 3 / 5 ∧
      macdonaldSphericalGL2Pos (![1, 1] : Fin 2 → ℂ) 3 2 = 13 / 45 ∧
      macdonaldSphericalGL2Diag (![1, 1] : Fin 2 → ℂ) 3 1 = 3 / 5 ∧
      macdonaldSphericalGL2Diag (![1, 1] : Fin 2 → ℂ) 3 (-1) = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [macdonaldSphericalGL2Pos, homogSymTwo_one]
  · norm_num [macdonaldSphericalGL2Pos, homogSymTwo_def, sum_range_succ]
  · norm_num [macdonaldSphericalGL2Diag, macdonaldSphericalGL2Pos, homogSymTwo_one]
  · norm_num [macdonaldSphericalGL2Diag, macdonaldSphericalGL2Pos, satakeDual_apply,
      homogSymTwo_one]

private theorem hasSum_macdonaldSphericalGL2Pos {alpha : Fin 2 → ℂ} {beta qHalf : ℂ}
    (h0 : ‖qHalf⁻¹ * alpha 0 * beta‖ < 1) (h1 : ‖qHalf⁻¹ * alpha 1 * beta‖ < 1) :
    HasSum (fun n : ℕ ↦ macdonaldSphericalGL2Pos alpha qHalf (n + 1) * beta ^ (n + 1))
      ((1 + (qHalf ^ 2)⁻¹)⁻¹ *
        ((1 - ((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2) *
          localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ - 1)) := by
  have h0' : ‖(qHalf⁻¹ * beta) * alpha 0‖ < 1 := by
    rwa [show (qHalf⁻¹ * beta) * alpha 0 = qHalf⁻¹ * alpha 0 * beta by ring]
  have h1' : ‖(qHalf⁻¹ * beta) * alpha 1‖ < 1 := by
    rwa [show (qHalf⁻¹ * beta) * alpha 1 = qHalf⁻¹ * alpha 1 * beta by ring]
  have hbase : HasSum (fun k : ℕ ↦ (qHalf⁻¹ * beta) ^ k * homogSymTwo k (alpha 0) (alpha 1))
      (localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹) := by
    convert hasSum_pow_mul_homogSymTwo h0' h1' using 1
    simp only [localRankinSelbergL, Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    ring
  have hshift1 : HasSum
      (fun n : ℕ ↦ (qHalf⁻¹ * beta) ^ (n + 1) * homogSymTwo (n + 1) (alpha 0) (alpha 1))
      (localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ - 1) := by
    simpa [sum_range_one] using (hasSum_nat_add_iff' 1).mpr hbase
  let tail : ℕ → ℂ := fun n ↦
    if 2 ≤ n + 1 then
      (qHalf ^ 2)⁻¹ * (alpha 0 * alpha 1) * (qHalf⁻¹ * beta) ^ (n + 1) *
        homogSymTwo (n + 1 - 2) (alpha 0) (alpha 1)
    else 0
  have htail : HasSum tail
      (((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2 *
        localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    have hzero : ∑ i ∈ range 1, tail i = 0 := by simp [tail]
    rw [hzero, sub_zero]
    have heq : (fun j : ℕ ↦ tail (j + 1)) = fun j : ℕ ↦
        (((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2) *
          ((qHalf⁻¹ * beta) ^ j * homogSymTwo j (alpha 0) (alpha 1)) := by
      ext j
      dsimp only [tail]
      rw [ite_eq_left (by omega : 2 ≤ j + 1 + 1), show j + 1 + 1 - 2 = j by omega,
        show j + 1 + 1 = j + 2 by omega, pow_add, mul_pow, inv_pow]
      ring
    rw [heq]
    exact hbase.mul_left _
  have hcomb := (hshift1.sub htail).mul_left (1 + (qHalf ^ 2)⁻¹)⁻¹
  have hsum_eq : (1 + (qHalf ^ 2)⁻¹)⁻¹ *
      ((localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ - 1) -
        ((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2 *
          localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹) =
      (1 + (qHalf ^ 2)⁻¹)⁻¹ *
        ((1 - ((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2) *
          localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ - 1) := by ring
  rw [hsum_eq] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  dsimp only [tail]
  unfold macdonaldSphericalGL2Pos
  by_cases h2 : 2 ≤ n + 1
  · rw [ite_eq_left h2, ite_eq_left h2, mul_pow]
    ring
  · rw [ite_eq_right h2, ite_eq_right h2, mul_pow]
    ring

/-- Unramified local matrix-coefficient Cartan integral on
$\mathrm{GL}_1(F_v) \hookrightarrow \mathrm{GL}_2(F_v)$:
$I_v(\alpha, \beta) = \sum_{m \in \mathbb{Z}} \Omega_\alpha(\mathrm{diag}(\varpi^m, 1)) \beta^m$. -/
noncomputable def cartanMatrixIntegralGL2 (alpha : Fin 2 → ℂ) (beta qHalf : ℂ) : ℂ :=
  ∑' m : ℤ, macdonaldSphericalGL2Diag alpha qHalf m * beta ^ m

private theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz
    exact lt_irrefl 1 hz

/-- **Harris's local Whittaker--Plancherel theorem for $\mathrm{GL}_1(F_v) \hookrightarrow
\mathrm{GL}_2(F_v)$ (Euler-factor form)**: proved unconditionally from first principles without
assuming $\alpha_0 \ne \alpha_1$. -/
theorem cartanMatrixIntegralGL2_eq_ichinoIkedaRatio {qHalf : ℂ} (hq : qHalf ≠ 0)
    (h1q : 1 + (qHalf ^ 2)⁻¹ ≠ 0) (h1q_sub : 1 - (qHalf ^ 2)⁻¹ ≠ 0)
    {alpha : Fin 2 → ℂ} (ha0 : alpha 0 ≠ 0) (ha1 : alpha 1 ≠ 0)
    {beta : ℂ} (hb : beta ≠ 0)
    (hpos0 : ‖qHalf⁻¹ * alpha 0 * beta‖ < 1)
    (hpos1 : ‖qHalf⁻¹ * alpha 1 * beta‖ < 1)
    (hneg0 : ‖qHalf⁻¹ * (alpha 0)⁻¹ * beta⁻¹‖ < 1)
    (hneg1 : ‖qHalf⁻¹ * (alpha 1)⁻¹ * beta⁻¹‖ < 1)
    (had01 : 1 - (qHalf ^ 2)⁻¹ * alpha 0 * (alpha 1)⁻¹ ≠ 0)
    (had10 : 1 - (qHalf ^ 2)⁻¹ * alpha 1 * (alpha 0)⁻¹ ≠ 0) :
    cartanMatrixIntegralGL2 alpha beta qHalf =
      ichinoIkedaUnramifiedRatio alpha (![beta] : Fin 1 → ℂ) qHalf := by
  let f : ℤ → ℂ := fun m ↦ macdonaldSphericalGL2Diag alpha qHalf m * beta ^ m
  have hp := hasSum_macdonaldSphericalGL2Pos hpos0 hpos1
  have hn := hasSum_macdonaldSphericalGL2Pos (alpha := satakeDual alpha) (beta := beta⁻¹)
    (by simpa [satakeDual_apply] using hneg0) (by simpa [satakeDual_apply] using hneg1)
  have hf_nat : HasSum (fun n : ℕ ↦ f (n : ℤ))
      (1 + (1 + (qHalf ^ 2)⁻¹)⁻¹ *
        ((1 - ((qHalf ^ 2)⁻¹) ^ 2 * alpha 0 * alpha 1 * beta ^ 2) *
          localRankinSelbergL alpha (![beta] : Fin 1 → ℂ) qHalf⁻¹ - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    have hf0 : ∑ i ∈ range 1, f (i : ℤ) = 1 := by simp [f]
    rw [hf0, add_sub_cancel_left]
    refine hp.congr_fun fun n ↦ ?_
    dsimp only [f, macdonaldSphericalGL2Diag]
    rw [ite_eq_right (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0),
      ite_eq_left (by omega : (0 : ℤ) < ((n + 1 : ℕ) : ℤ)), Int.natAbs_natCast, zpow_natCast]
  have hf_neg : HasSum (fun n : ℕ ↦ f (-(n : ℤ) - 1))
      ((1 + (qHalf ^ 2)⁻¹)⁻¹ *
        ((1 - ((qHalf ^ 2)⁻¹) ^ 2 * (alpha 0)⁻¹ * (alpha 1)⁻¹ * (beta⁻¹) ^ 2) *
          localRankinSelbergL (satakeDual alpha) (![beta⁻¹] : Fin 1 → ℂ) qHalf⁻¹ - 1)) := by
    refine hn.congr_fun fun n ↦ ?_
    dsimp only [f, macdonaldSphericalGL2Diag]
    have hzpow : beta ^ (-(n : ℤ) - 1) = (beta⁻¹) ^ (n + 1) := by
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, ← inv_zpow, zpow_natCast]
    rw [ite_eq_right (by omega : -(n : ℤ) - 1 ≠ 0),
      ite_eq_right (by omega : ¬ (0 : ℤ) < -(n : ℤ) - 1),
      show (-(n : ℤ) - 1).natAbs = n + 1 by omega, hzpow]
  have hf_neg' : HasSum (fun n : ℕ ↦ f (-((n : ℤ) + 1))) _ :=
    hf_neg.congr_fun fun n ↦ by rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]
  unfold cartanMatrixIntegralGL2
  change ∑' m : ℤ, f m = _
  rw [(HasSum.of_nat_of_neg_add_one hf_nat hf_neg').tsum_eq]
  have hd_p0 := one_sub_ne_zero_of_norm_lt_one hpos0
  have hd_p1 := one_sub_ne_zero_of_norm_lt_one hpos1
  have hd_n0 := one_sub_ne_zero_of_norm_lt_one hneg0
  have hd_n1 := one_sub_ne_zero_of_norm_lt_one hneg1
  have hq2 : qHalf ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hp_1q : qHalf ^ 2 + 1 ≠ 0 := fun h ↦ h1q (by
    field_simp [hq]
    linear_combination h)
  have hp_1q_sub : qHalf ^ 2 - 1 ≠ 0 := fun h ↦ h1q_sub (by
    field_simp [hq]
    linear_combination h)
  have hp_1q4 : qHalf ^ 4 - 1 ≠ 0 := by
    rw [show qHalf ^ 4 - 1 = (qHalf ^ 2 - 1) * (qHalf ^ 2 + 1) by ring]
    exact mul_ne_zero hp_1q_sub hp_1q
  have hp_p0 : qHalf - alpha 0 * beta ≠ 0 := fun h ↦ hd_p0 (by
    field_simp [hq]
    linear_combination h)
  have hp_p1 : qHalf - alpha 1 * beta ≠ 0 := fun h ↦ hd_p1 (by
    field_simp [hq]
    linear_combination h)
  have hp_n0 : qHalf * alpha 0 * beta - 1 ≠ 0 := fun h ↦ hd_n0 (by
    field_simp [hq, ha0, hb]
    linear_combination h)
  have hp_n1 : qHalf * alpha 1 * beta - 1 ≠ 0 := fun h ↦ hd_n1 (by
    field_simp [hq, ha1, hb]
    linear_combination h)
  have hp_ad01 : qHalf ^ 2 * alpha 1 - alpha 0 ≠ 0 := fun h ↦ had01 (by
    field_simp [hq, ha1]
    linear_combination h)
  have hp_ad10 : qHalf ^ 2 * alpha 0 - alpha 1 ≠ 0 := fun h ↦ had10 (by
    field_simp [hq, ha0]
    linear_combination h)
  unfold ichinoIkedaUnramifiedRatio localBaseChangeRankinSelbergL localUnitaryAdjointL
    localRankinSelbergL
  rw [splitUnitaryVolumeFactor_succ 1, splitUnitaryVolumeFactor_succ 0,
    splitUnitaryVolumeFactor_zero]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue,
    Fin.succ_zero_eq_one, satakeDual_apply, Matrix.cons_val_zero]
  rw [mul_inv_cancel_right₀ ha0, mul_inv_cancel_right₀ ha1, mul_inv_cancel_right₀ hb]
  simp only [inv_pow, ← pow_mul]
  have hq4 : qHalf ^ 4 ≠ 0 := pow_ne_zero 4 hq
  field_simp [hq, hq2, hq4, ha0, ha1, hb, hp_1q, hp_1q_sub, hp_1q4,
    hp_p0, hp_p1, hp_n0, hp_n1, hp_ad01, hp_ad10]
  ring

/-- **Harris's local Whittaker--Plancherel theorem for $\mathrm{GL}_1(F_v) \hookrightarrow
\mathrm{GL}_2(F_v)$ (Whittaker integral form)**: the Cartan matrix-coefficient integral equals the
normalized Whittaker--Plancherel ratio from first principles. -/
theorem cartanMatrixIntegralGL2_eq_whittakerPlancherelRatio {qHalf : ℂ} (hq : qHalf ≠ 0)
    (hnorm : ‖(qHalf ^ 2)⁻¹‖ < 1)
    {alpha : Fin 2 → ℂ} (ha0 : alpha 0 ≠ 0) (ha1 : alpha 1 ≠ 0)
    {beta : ℂ} (hb : beta ≠ 0)
    (hpos0 : ‖qHalf⁻¹ * alpha 0 * beta‖ < 1)
    (hpos1 : ‖qHalf⁻¹ * alpha 1 * beta‖ < 1)
    (hneg0 : ‖qHalf⁻¹ * (alpha 0)⁻¹ * beta⁻¹‖ < 1)
    (hneg1 : ‖qHalf⁻¹ * (alpha 1)⁻¹ * beta⁻¹‖ < 1)
    (had01 : ‖(qHalf ^ 2)⁻¹ * alpha 0 * (alpha 1)⁻¹‖ < 1)
    (had10 : ‖(qHalf ^ 2)⁻¹ * alpha 1 * (alpha 0)⁻¹‖ < 1) :
    cartanMatrixIntegralGL2 alpha beta qHalf =
      whittakerPlancherelRatio schurRankTwo schurRankOne qHalf alpha (![beta] : Fin 1 → ℂ) := by
  have h1q : 1 + (qHalf ^ 2)⁻¹ ≠ 0 := fun h ↦ by
    have heq : (qHalf ^ 2)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    have hn1 : ‖(qHalf ^ 2)⁻¹‖ = 1 := by rw [heq, norm_neg, norm_one]
    linarith
  have h1q_sub := one_sub_ne_zero_of_norm_lt_one hnorm
  have had01_ne := one_sub_ne_zero_of_norm_lt_one had01
  have had10_ne := one_sub_ne_zero_of_norm_lt_one had10
  rw [cartanMatrixIntegralGL2_eq_ichinoIkedaRatio hq h1q h1q_sub ha0 ha1 hb
    hpos0 hpos1 hneg0 hneg1 had01_ne had10_ne]
  symm
  refine whittakerPlancherelRatio_eq_ichinoIkedaRatio_of_eval schurRankTwo schurRankOne qHalf
    alpha (![beta] : Fin 1 → ℂ) (rankOne_rankinSelbergCentral_eq hq hpos0 hpos1) ?_
    (rankTwo_mirabolicWhittakerInner_eq hq ha0 ha1 hnorm had01 had10) ?_
  · have hsat_b : satakeDual (![beta] : Fin 1 → ℂ) = ![beta⁻¹] := by
      ext i
      fin_cases i
      rfl
    rw [hsat_b]
    exact rankOne_rankinSelbergCentral_eq hq
      (by simpa [satakeDual_apply] using hneg0) (by simpa [satakeDual_apply] using hneg1)
  · rw [mirabolicWhittakerInner_rank_zero schurRankOne qHalf (schurRankOne_zero _)
      (schurRankOne_zero _)]
    unfold localUnitaryAdjointL localRankinSelbergL
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Fin.isValue, satakeDual_apply, Matrix.cons_val_zero, zero_add, pow_one]
    rw [mul_assoc ((qHalf ^ 2)⁻¹), mul_inv_cancel₀ hb, mul_one, mul_inv_cancel₀ h1q_sub]

end RankOneUnfolding

/-! ### Concrete witnesses ($n = 1, 2$), compact-limit asymptotics, and sharpness counterexamples -/

section WitnessesAndSharpness

/-- First concrete $n = 1$ witness ($q = 9, q^{1/2} = 3, \alpha = (1, 1), \beta = 1$):
$Z_v(1 / 2) = 9 / 4$, $J_{\mathrm{mir}}(\pi_v) = 405 / 256$, and all three period ratios equal
$16 / 5$. -/
theorem witness_rankOne_trivial_q9 :
    rankinSelbergCentral schurRankTwo schurRankOne 3 (![1, 1] : Fin 2 → ℂ)
        (![1] : Fin 1 → ℂ) = 9 / 4 ∧
      mirabolicWhittakerInner schurRankTwo 3 (![1, 1] : Fin 2 → ℂ)
        (satakeDual (![1, 1] : Fin 2 → ℂ)) = 405 / 256 ∧
      cartanMatrixIntegralGL2 (![1, 1] : Fin 2 → ℂ) 1 3 = 16 / 5 ∧
      whittakerPlancherelRatio schurRankTwo schurRankOne 3 (![1, 1] : Fin 2 → ℂ)
        (![1] : Fin 1 → ℂ) = 16 / 5 ∧
      ichinoIkedaUnramifiedRatio (![1, 1] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ) 3 = 16 / 5 := by
  have hn13 : ‖(3 : ℂ)⁻¹ * 1 * 1‖ < 1 := by norm_num
  have hn13_inv : ‖(3 : ℂ)⁻¹ * (1 : ℂ)⁻¹ * (1 : ℂ)⁻¹‖ < 1 := by norm_num
  have hn19 : ‖((3 : ℂ) ^ 2)⁻¹‖ < 1 := by norm_num
  have had : ‖((3 : ℂ) ^ 2)⁻¹ * 1 * (1 : ℂ)⁻¹‖ < 1 := by norm_num
  have hZ : rankinSelbergCentral schurRankTwo schurRankOne 3 (![1, 1] : Fin 2 → ℂ)
      (![1] : Fin 1 → ℂ) = 9 / 4 := by
    rw [rankOne_rankinSelbergCentral_eq (by norm_num) hn13 hn13]
    simp only [localRankinSelbergL, Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hJ : mirabolicWhittakerInner schurRankTwo 3 (![1, 1] : Fin 2 → ℂ)
      (satakeDual (![1, 1] : Fin 2 → ℂ)) = 405 / 256 := by
    rw [rankTwo_mirabolicWhittakerInner_eq (by norm_num) one_ne_zero one_ne_zero hn19 had had]
    simp only [localUnitaryAdjointL, localRankinSelbergL, satakeDual_apply, Fin.prod_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hII : ichinoIkedaUnramifiedRatio (![1, 1] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ) 3 = 16 / 5 := by
    rw [ichinoIkedaUnramifiedRatio, splitUnitaryVolumeFactor_succ 1,
      splitUnitaryVolumeFactor_succ 0, splitUnitaryVolumeFactor_zero]
    simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
      satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
  have hC := cartanMatrixIntegralGL2_eq_whittakerPlancherelRatio (alpha := ![1, 1]) (beta := 1)
    (by norm_num) hn19 one_ne_zero one_ne_zero one_ne_zero hn13 hn13 hn13_inv hn13_inv had had
  have hC_II : cartanMatrixIntegralGL2 (![1, 1] : Fin 2 → ℂ) 1 3 = 16 / 5 := by
    rw [cartanMatrixIntegralGL2_eq_ichinoIkedaRatio (alpha := ![1, 1]) (beta := 1)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero one_ne_zero one_ne_zero
      hn13 hn13 hn13_inv hn13_inv (by norm_num) (by norm_num), hII]
  exact ⟨hZ, hJ, hC_II, hC.symm.trans hC_II, hII⟩

/-- Second concrete $n = 1$ witness ($q = 9, q^{1/2} = 3, \alpha = (6 / 5, 5 / 6), \beta = 1$):
all three period ratios equal $644 / 195$. -/
theorem witness_rankOne_nontrivial_q9 :
    rankinSelbergCentral schurRankTwo schurRankOne 3 (![6 / 5, 5 / 6] : Fin 2 → ℂ)
        (![1] : Fin 1 → ℂ) = 30 / 13 ∧
      mirabolicWhittakerInner schurRankTwo 3 (![6 / 5, 5 / 6] : Fin 2 → ℂ)
        (satakeDual (![6 / 5, 5 / 6] : Fin 2 → ℂ)) = 3375 / 2093 ∧
      cartanMatrixIntegralGL2 (![6 / 5, 5 / 6] : Fin 2 → ℂ) 1 3 = 644 / 195 ∧
      whittakerPlancherelRatio schurRankTwo schurRankOne 3 (![6 / 5, 5 / 6] : Fin 2 → ℂ)
        (![1] : Fin 1 → ℂ) = 644 / 195 := by
  have hp0 : ‖(3 : ℂ)⁻¹ * (6 / 5 : ℂ) * 1‖ < 1 := by norm_num
  have hp1 : ‖(3 : ℂ)⁻¹ * (5 / 6 : ℂ) * 1‖ < 1 := by norm_num
  have hn0 : ‖(3 : ℂ)⁻¹ * (6 / 5 : ℂ)⁻¹ * (1 : ℂ)⁻¹‖ < 1 := by norm_num
  have hn1 : ‖(3 : ℂ)⁻¹ * (5 / 6 : ℂ)⁻¹ * (1 : ℂ)⁻¹‖ < 1 := by norm_num
  have hn19 : ‖((3 : ℂ) ^ 2)⁻¹‖ < 1 := by norm_num
  have had01 : ‖((3 : ℂ) ^ 2)⁻¹ * (6 / 5 : ℂ) * (5 / 6 : ℂ)⁻¹‖ < 1 := by norm_num
  have had10 : ‖((3 : ℂ) ^ 2)⁻¹ * (5 / 6 : ℂ) * (6 / 5 : ℂ)⁻¹‖ < 1 := by norm_num
  have hZ : rankinSelbergCentral schurRankTwo schurRankOne 3 (![6 / 5, 5 / 6] : Fin 2 → ℂ)
      (![1] : Fin 1 → ℂ) = 30 / 13 := by
    rw [rankOne_rankinSelbergCentral_eq (by norm_num) hp0 hp1]
    simp only [localRankinSelbergL, Fin.prod_univ_two, Fin.prod_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hJ : mirabolicWhittakerInner schurRankTwo 3 (![6 / 5, 5 / 6] : Fin 2 → ℂ)
      (satakeDual (![6 / 5, 5 / 6] : Fin 2 → ℂ)) = 3375 / 2093 := by
    rw [rankTwo_mirabolicWhittakerInner_eq (by norm_num) (by norm_num) (by norm_num)
      hn19 had01 had10]
    simp only [localUnitaryAdjointL, localRankinSelbergL, satakeDual_apply, Fin.prod_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hII : ichinoIkedaUnramifiedRatio (![6 / 5, 5 / 6] : Fin 2 → ℂ)
      (![1] : Fin 1 → ℂ) 3 = 644 / 195 := by
    rw [ichinoIkedaUnramifiedRatio, splitUnitaryVolumeFactor_succ 1,
      splitUnitaryVolumeFactor_succ 0, splitUnitaryVolumeFactor_zero]
    simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
      satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
  have hC : cartanMatrixIntegralGL2 (![6 / 5, 5 / 6] : Fin 2 → ℂ) 1 3 = 644 / 195 := by
    rw [cartanMatrixIntegralGL2_eq_ichinoIkedaRatio (alpha := ![6 / 5, 5 / 6]) (beta := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero
      hp0 hp1 hn0 hn1 (by norm_num) (by norm_num), hII]
  have hW : whittakerPlancherelRatio schurRankTwo schurRankOne 3
      (![6 / 5, 5 / 6] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ) = 644 / 195 := by
    rw [← cartanMatrixIntegralGL2_eq_whittakerPlancherelRatio (alpha := ![6 / 5, 5 / 6]) (beta := 1)
      (by norm_num) hn19 (by norm_num) (by norm_num) one_ne_zero hp0 hp1 hn0 hn1 had01 had10, hC]
  exact ⟨hZ, hJ, hC, hW⟩

/-- Concrete $n = 2$ ($\mathrm{GL}_2(F_v) \hookrightarrow \mathrm{GL}_3(F_v)$) witnesses at $q = 9$
and $q = 25$. -/
theorem witness_rankTwo_ichinoIkeda_q9_and_q25 :
    splitUnitaryVolumeFactor 3 9 = 531441 / 465920 ∧
      localBaseChangeRankinSelbergL (![1, 1, 1] : Fin 3 → ℂ) (![1, 1] : Fin 2 → ℂ) 3 =
        531441 / 4096 ∧
      localUnitaryAdjointL (![1, 1, 1] : Fin 3 → ℂ) 9 = 387420489 / 134217728 ∧
      ichinoIkedaUnramifiedRatio (![1, 1, 1] : Fin 3 → ℂ) (![1, 1] : Fin 2 → ℂ) 3 =
        131072 / 4095 ∧
      ichinoIkedaUnramifiedRatio (![1, 1, 1] : Fin 3 → ℂ) (![1, 1] : Fin 2 → ℂ) 5 =
        629856 / 70525 := by
  have hvol3 : splitUnitaryVolumeFactor 3 9 = 531441 / 465920 := by
    rw [splitUnitaryVolumeFactor_succ 2, splitUnitaryVolumeFactor_succ 1,
      splitUnitaryVolumeFactor_succ 0, splitUnitaryVolumeFactor_zero]
    norm_num
  have hvol5 : splitUnitaryVolumeFactor 3 25 = 244140625 / 233985024 := by
    rw [splitUnitaryVolumeFactor_succ 2, splitUnitaryVolumeFactor_succ 1,
      splitUnitaryVolumeFactor_succ 0, splitUnitaryVolumeFactor_zero]
    norm_num
  refine ⟨hvol3, ?_, ?_, ?_, ?_⟩
  · simp only [localBaseChangeRankinSelbergL, localRankinSelbergL, satakeDual_apply,
      Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · simp only [localUnitaryAdjointL, localRankinSelbergL, satakeDual_apply, Fin.prod_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [ichinoIkedaUnramifiedRatio, show (3 : ℂ) ^ 2 = 9 by norm_num, hvol3]
    simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
      satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [ichinoIkedaUnramifiedRatio, show (5 : ℂ) ^ 2 = 25 by norm_num, hvol5]
    simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
      satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

private theorem tendsto_finset_prod_one {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ ∏ i ∈ s, f i x) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact tendsto_const_nhds
  | @insert a t ha ih =>
    have hmul := (hf a (mem_insert_self a t)).mul
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
    rw [one_mul] at hmul
    exact hmul.congr fun x ↦ (prod_insert ha).symm

/-- **Compact-limit asymptotic ($q \to \infty$)**: for fixed Satake parameters $\alpha, \beta$, as
$q^{1/2} \to +\infty$, `ichinoIkedaUnramifiedRatio alpha beta (qHalf : ℂ)` converges to $1$. -/
theorem tendsto_ichinoIkedaUnramifiedRatio_atTop {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (beta : Fin n → ℂ) :
    Tendsto (fun x : ℝ ↦ ichinoIkedaUnramifiedRatio alpha beta (x : ℂ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ ((x : ℂ))⁻¹) atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rw [Complex.ofReal_zero] at hr
    exact hr.congr fun x ↦ Complex.ofReal_inv x
  have hsq_inv : Tendsto (fun x : ℝ ↦ (((x : ℂ) ^ 2))⁻¹) atTop (𝓝 0) := by
    have hp := hinv.pow 2
    rw [zero_pow (by omega : 2 ≠ 0)] at hp
    exact hp.congr fun x ↦ inv_pow (x : ℂ) 2
  have hL {m₁ m₂ : ℕ} (xi : Fin m₁ → ℂ) (eta : Fin m₂ → ℂ) {g : ℝ → ℂ}
      (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun x : ℝ ↦ localRankinSelbergL xi eta (g x)) atTop (𝓝 1) := by
    unfold localRankinSelbergL
    refine tendsto_finset_prod_one univ fun i _ ↦ tendsto_finset_prod_one univ fun j _ ↦ ?_
    have hm : Tendsto (fun x : ℝ ↦ g x * xi i * eta j) atTop (𝓝 0) := by
      have hm0 := (hg.mul_const (xi i)).mul_const (eta j)
      rwa [zero_mul, zero_mul] at hm0
    have hsub : Tendsto (fun x : ℝ ↦ 1 - g x * xi i * eta j) atTop (𝓝 1) := by
      have hs0 := (tendsto_const_nhds (x := (1 : ℂ))).sub hm
      rwa [sub_zero] at hs0
    have hinv1 := hsub.inv₀ one_ne_zero
    rwa [inv_one] at hinv1
  have hvol : Tendsto (fun x : ℝ ↦ splitUnitaryVolumeFactor (n + 1) ((x : ℂ) ^ 2))
      atTop (𝓝 1) := by
    unfold splitUnitaryVolumeFactor
    refine tendsto_finset_prod_one (Icc 1 (n + 1)) fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by
      have hk1 := (mem_Icc.mp hk).1
      omega
    have hpow : Tendsto (fun x : ℝ ↦ (((x : ℂ) ^ 2)⁻¹) ^ k) atTop (𝓝 0) := by
      have hp0 := hsq_inv.pow k
      rwa [zero_pow hk_ne] at hp0
    have hsub : Tendsto (fun x : ℝ ↦ 1 - (((x : ℂ) ^ 2)⁻¹) ^ k) atTop (𝓝 1) := by
      have hs0 := (tendsto_const_nhds (x := (1 : ℂ))).sub hpow
      rwa [sub_zero] at hs0
    have hinv1 := hsub.inv₀ one_ne_zero
    rwa [inv_one] at hinv1
  have hBC : Tendsto (fun x : ℝ ↦ localBaseChangeRankinSelbergL alpha beta (x : ℂ))
      atTop (𝓝 1) := by
    have hm := (hL alpha beta hinv).mul (hL (satakeDual alpha) (satakeDual beta) hinv)
    rwa [one_mul] at hm
  have hAd : Tendsto (fun x : ℝ ↦
      localUnitaryAdjointL alpha ((x : ℂ) ^ 2) * localUnitaryAdjointL beta ((x : ℂ) ^ 2))
      atTop (𝓝 1) := by
    have hm := (hL alpha (satakeDual alpha) hsq_inv).mul (hL beta (satakeDual beta) hsq_inv)
    rwa [one_mul] at hm
  have hnum := hvol.mul hBC
  rw [one_mul] at hnum
  have hdiv := hnum.div hAd one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- **Sharpness counterexample 1 (omitting the $(1 - q^{-(n + 1)})$ mirabolic factor)**: at $n = 1$,
$q = 9$ ($q^{1/2} = 3$), $\alpha = (1, 1)$, $\beta = 1$, omitting $(1 - q^{-2})$ yields
$256 / 81 \ne 16 / 5$, strictly breaking agreement with `cartanMatrixIntegralGL2`. -/
theorem mirabolicFactor_omission_breaks_cartanUnfolding :
    (1 - ((3 : ℂ) ^ 2)⁻¹)⁻¹ *
        localBaseChangeRankinSelbergL (![1, 1] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ) 3 /
        (localUnitaryAdjointL (![1, 1] : Fin 2 → ℂ) ((3 : ℂ) ^ 2) *
          localUnitaryAdjointL (![1] : Fin 1 → ℂ) ((3 : ℂ) ^ 2)) ≠
      cartanMatrixIntegralGL2 (![1, 1] : Fin 2 → ℂ) 1 3 := by
  rw [witness_rankOne_trivial_q9.2.2.1]
  simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
    satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- **Sharpness counterexample 2 (omitting the higher-rank Haar/Plancherel volume factor)**: at
$n = 2$, $q = 9$, $\alpha = (1, 1, 1)$, $\beta = (1, 1)$, omitting
$\Delta_{\mathrm{U}(1)}^{\mathrm{split}}(q) = (1 - q^{-1})^{-1}$ yields
$1048576 / 36855 \ne 131072 / 4095$, strictly disagreeing with `ichinoIkedaUnramifiedRatio`. -/
theorem plancherelVolumeFactor_omission_breaks_rankTwo :
    localBaseChangeRankinSelbergL (![1, 1, 1] : Fin 3 → ℂ) (![1, 1] : Fin 2 → ℂ) 3 /
        (((1 - (9 : ℂ)⁻¹ ^ 3) * localUnitaryAdjointL (![1, 1, 1] : Fin 3 → ℂ) 9) *
          ((1 - (9 : ℂ)⁻¹ ^ 2) * localUnitaryAdjointL (![1, 1] : Fin 2 → ℂ) 9)) ≠
      ichinoIkedaUnramifiedRatio (![1, 1, 1] : Fin 3 → ℂ) (![1, 1] : Fin 2 → ℂ) 3 := by
  rw [witness_rankTwo_ichinoIkeda_q9_and_q25.2.2.2.1]
  simp only [localBaseChangeRankinSelbergL, localUnitaryAdjointL, localRankinSelbergL,
    satakeDual_apply, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

end WitnessesAndSharpness

end UnitaryShimura.MacdonaldBesselIntegral.WhittakerUnfold
