module

public import Mathlib.Geometry.Manifold.Instances.Real
public import PaperLib.Geometry.Riemannian.LaplaceBeltramiSpectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Geometry.Riemannian.LaplaceBeltramiExistence
import PaperLib.Geometry.Riemannian.WeylEigenvalueBounds

/-!
# Spectral Resolution and Weyl's Asymptotic Formula for the Laplace–Beltrami Operator

This module proves the discrete spectral resolution of the Laplace–Beltrami operator, Weyl's
two-sided eigenvalue bounds $\lambda_k \asymp_M k^{2/d}$, and shell-multiplicity / linear
Christoffel bounds on connected compact smooth boundaryless Riemannian manifolds of dimension
$d \ge 1$ under standard Lean axioms.

## Main results

* `PaperLib.Riemannian.exists_shell_cutoff_le_linear`: shell-jump lemma under standard Lean axioms
  showing that for any non-decreasing sequence `lam : ℕ → ℝ` with `lam 0 = 0` and two-sided Weyl
  bounds $c_1 k^{2/d} \le \lambda_k \le c_2 k^{2/d}$ ($k \ge 1$), every $m \ge 1$ admits an index
  $N \ge m$ with $\lambda_{N-1} < \lambda_N$ and $N \le ((c_2 / c_1)^{d/2} + 1) m$.
* `PaperLib.Riemannian.LaplaceBeltramiSpectralResolution.eChristoffel_sq_le_linear_of_weyl`:
  linear Christoffel bound $\Lambda_m^2 \le ((c_2 / c_1)^{d/2} + 1) m$ on a compact homogeneous
  Riemannian manifold under Weyl eigenvalue bounds.
* `PaperLib.Riemannian.chavel_laplace_beltrami_spectral_resolution`: existence of
  `LaplaceBeltramiSpectralResolution (𝓡 d) M` on a connected compact smooth Riemannian $d$-manifold
  ($d \ge 1$), proved unconditionally under standard Lean axioms.
* `PaperLib.Riemannian.chavel_weyl_eigenvalue_asymptotics`: two-sided Weyl eigenvalue bounds
  $\lambda_k \asymp_M k^{2/d}$ ($k \ge 1$) on a connected compact smooth Riemannian $d$-manifold
  ($d \ge 1$), proved unconditionally under standard Lean axioms.
* `PaperLib.Riemannian.exists_homogeneous_spectral_weyl_christoffel`: combined spectral resolution,
  two-sided Weyl bounds, and linear Christoffel bound on compact homogeneous Riemannian manifolds.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, Chapters I, III, and VI, ISBN 978-0-12-170640-3.
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Manifold ContDiff

namespace PaperLib.Riemannian

/-! ### 1. Unconditional Weyl shell-cutoff and homogeneous Christoffel theorems -/

/-- **Unconditional Weyl shell-cutoff bound** (under standard Lean axioms): let `lam : ℕ → ℝ` be
monotone with `lam 0 = 0`, and suppose `0 < d` and `0 < c₁ ≤ c₂` satisfy
`c₁ * k ^ (2 / d) ≤ lam k ≤ c₂ * k ^ (2 / d)` for all `k ≥ 1`. Then for every `m ≥ 1`, there
exists `N : ℕ` such that `m ≤ N`, `lam (N - 1) < lam N`, and
`(N : ℝ) ≤ ((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)`. -/
theorem exists_shell_cutoff_le_linear {d : ℕ} (hd : 0 < d) {lam : ℕ → ℝ}
    (h0 : lam 0 = 0) (hmono : Monotone lam) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hweyl : ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam k ∧
        lam k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, m ≤ N ∧ lam (N - 1) < lam N ∧
      (N : ℝ) ≤ ((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- First show `∃ N ≥ m, lam (N - 1) < lam N` since `lam k ≥ c₁ * k^(2/d) → +∞`
  have hex : ∃ N : ℕ, m ≤ N ∧ lam (N - 1) < lam N := by
    by_contra hall
    push Not at hall
    have hconst : ∀ j : ℕ, lam (m - 1 + j) = lam (m - 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hle := hall (m + j) (by omega)
        have hge : lam (m + j - 1) ≤ lam (m + j) := hmono (by omega)
        have heq : lam (m + j) = lam (m + j - 1) := le_antisymm hle hge
        have hidx1 : m - 1 + (j + 1) = m + j := by omega
        have hidx2 : m + j - 1 = m - 1 + j := by omega
        rw [hidx1, heq, hidx2, ih]
    -- Pick `K ≥ 1` large enough that `c₁ * K^(2/d) > lam (m - 1)`
    let B := max (lam (m - 1) / c₁ + 1) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let K := max m (Nat.ceil (B ^ ((d : ℝ) / 2)) + 1)
    have hK_ge1 : 1 ≤ K := le_trans hm (le_max_left _ _)
    have hK_gtB : B ^ ((d : ℝ) / 2) < (K : ℝ) := by
      have h1 : Nat.ceil (B ^ ((d : ℝ) / 2)) < K := lt_of_lt_of_le (by omega) (le_max_right _ _)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    have hpow_gt : B < (K : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hK_gtB
        (div_pos two_pos hd_pos)
      rwa [← Real.rpow_mul hB_pos.le, div_mul_div_cancel₀ two_ne_zero,
        div_self hd_pos.ne', Real.rpow_one] at h
    have hlamK_eq : lam K = lam (m - 1) := by
      have hidx : K = m - 1 + (K - (m - 1)) := by
        have : m ≤ K := le_max_left _ _
        omega
      rw [hidx, hconst]
    have hlow := (hweyl K hK_ge1).1
    have hB_ge : lam (m - 1) / c₁ + 1 ≤ B := le_max_left _ _
    have hmul_gt : lam (m - 1) < c₁ * (K : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      have h1 : lam (m - 1) + c₁ ≤ c₁ * B := by
        have := mul_le_mul_of_nonneg_left hB_ge hc₁.le
        rwa [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_one] at this
      have h2 : c₁ * B < c₁ * (K : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
        mul_lt_mul_of_pos_left hpow_gt hc₁
      linarith
    linarith [hlamK_eq]
  -- Let `N := Nat.find hex` be the minimal cutoff `≥ m`
  let N := Nat.find hex
  have hN_spec := Nat.find_spec hex
  refine ⟨N, hN_spec.1, hN_spec.2, ?_⟩
  have hratio_nn : 0 ≤ (c₂ / c₁) ^ ((d : ℝ) / 2) :=
    Real.rpow_nonneg (div_nonneg (hc₁.le.trans hc₁₂) hc₁.le) _
  rcases eq_or_lt_of_le hm with rfl | hm_gt1
  · -- Case `m = 1`: `lam 0 = 0 < c₁ ≤ lam 1`, so `N = 1`!
    have h1_spec : 1 ≤ 1 ∧ lam (1 - 1) < lam 1 := by
      refine ⟨le_rfl, ?_⟩
      simp only [Nat.sub_self, h0]
      have hw1 := (hweyl 1 le_rfl).1
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at hw1
      exact lt_of_lt_of_le hc₁ hw1
    have hN_le1 : N ≤ 1 := Nat.find_min' hex h1_spec
    have hN_eq1 : N = 1 := le_antisymm hN_le1 hN_spec.1
    rw [hN_eq1]
    simp only [Nat.cast_one, mul_one]
    linarith
  · -- Case `m ≥ 2`: for `m ≤ j < N`, `lam j = lam (j - 1)`, so `lam (N - 1) = lam (m - 1)`
    have hlam_eq : lam (N - 1) = lam (m - 1) := by
      have hstep : ∀ t : ℕ, m + t ≤ N → lam (m - 1 + t) = lam (m - 1) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hlt_N : m + t < N := by omega
          have hnot := Nat.find_min hex hlt_N
          push Not at hnot
          have hle := hnot (by omega)
          have hge : lam (m + t - 1) ≤ lam (m + t) := hmono (by omega)
          have heq : lam (m + t) = lam (m + t - 1) := le_antisymm hle hge
          have hidx1 : m - 1 + (t + 1) = m + t := by omega
          have hidx2 : m + t - 1 = m - 1 + t := by omega
          rw [hidx1, heq, hidx2, ih (by omega)]
      have hN_idx : N - 1 = m - 1 + (N - m) := by omega
      rw [hN_idx, hstep (N - m) (by omega)]
    have hN1_ge1 : 1 ≤ N - 1 := by omega
    have hm1_ge1 : 1 ≤ m - 1 := by omega
    have hlow := (hweyl (N - 1) hN1_ge1).1
    have hhigh := (hweyl (m - 1) hm1_ge1).2
    rw [hlam_eq] at hlow
    have hineq : ((N - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
        (c₂ / c₁) * ((m - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      calc
        ((N - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))
            ≤ lam (m - 1) / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
        _ ≤ (c₂ * ((m - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) / c₁ :=
          div_le_div_of_nonneg_right hhigh hc₁.le
        _ = (c₂ / c₁) * ((m - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := mul_div_right_comm c₂ _ c₁
    have hrpow := Real.rpow_le_rpow (by positivity) hineq (div_nonneg hd_pos.le zero_le_two)
    have hexp_cancel : ((2 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by
      field_simp [hd_pos.ne']
    rw [← Real.rpow_mul (Nat.cast_nonneg (N - 1)), hexp_cancel, Real.rpow_one,
      Real.mul_rpow (div_nonneg (hc₁.le.trans hc₁₂) hc₁.le) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg (m - 1)), hexp_cancel, Real.rpow_one] at hrpow
    have hN_cast : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      have : N = (N - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    have hm_cast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := hN_cast
      _ ≤ (c₂ / c₁) ^ ((d : ℝ) / 2) * ((m - 1 : ℕ) : ℝ) + 1 := by linarith
      _ ≤ (c₂ / c₁) ^ ((d : ℝ) / 2) * (m : ℝ) + 1 * (m : ℝ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hm_cast hratio_nn) (by linarith)
      _ = ((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ) := by ring

/-- **Unconditional homogeneous Christoffel linear bound** (under standard Lean axioms):
if `S : LaplaceBeltramiSpectralResolution I M` on a nonempty compact homogeneous Riemannian
manifold satisfies Weyl's bounds `c₁ * k^(2/d) ≤ S.eigenval k ≤ c₂ * k^(2/d)` (`k ≥ 1`, `d ≥ 1`),
then for every `m ≥ 1`, both `eChristoffel` and `eSupChristoffel` of
`span {eigenfun 0, …, eigenfun (m - 1)}` satisfy
`Λ_m^2 ≤ ENNReal.ofReal (((c₂ / c₁) ^ (d / 2) + 1) * m)`. -/
theorem LaplaceBeltramiSpectralResolution.eChristoffel_sq_le_linear_of_weyl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MulAction.IsPretransitive (TauCeti.Isom I M) M]
    (S : LaplaceBeltramiSpectralResolution I M)
    {d : ℕ} (hd : 0 < d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hweyl : ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ S.eigenval k ∧
        S.eigenval k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
    {m : ℕ} (hm : 1 ≤ m) :
    eChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
        (normalizedRiemannianVolume I M) ^ 2 ≤
      ENNReal.ofReal (((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)) ∧
    eSupChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
        (normalizedRiemannianVolume I M) ^ 2 ≤
      ENNReal.ofReal (((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)) := by
  obtain ⟨N, hmN, hgap, hN_le⟩ :=
    exists_shell_cutoff_le_linear hd S.eigenval_zero S.eigenval_mono hc₁ hc₁₂ hweyl hm
  have hsup := S.eSupChristoffel_sq_le_shell hmN (fun _ ↦ hgap)
  have hN_ofReal : (N : ℝ≥0∞) ≤ ENNReal.ofReal (((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN_le
  have hsup_bound := hsup.trans hN_ofReal
  refine ⟨?_, hsup_bound⟩
  -- For continuous functions in `V_m`, `eChristoffel V_m μ ≤ eSupChristoffel V_m μ`
  have hchr_le : eChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
      (normalizedRiemannianVolume I M) ≤
      eSupChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
        (normalizedRiemannianVolume I M) := by
    refine iSup₂_mono fun f hf ↦ ?_
    split_ifs with hf0
    · exact le_rfl
    · refine ENNReal.div_le_div_right ?_ _
      have hf_cont : Continuous f := by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf
        obtain ⟨c, rfl⟩ := hf
        rw [Finsupp.sum_fintype c (fun k a ↦ a • S.eigenfun k.1) (fun _ ↦ zero_smul _ _)]
        have heq : (∑ k : Fin m, c k • S.eigenfun k.1) =
            fun x ↦ ∑ k ∈ Finset.univ, c k * S.eigenfun k.1 x := by
          ext x; simp [Finset.sum_apply]
        rw [heq]
        have := fun k : Fin m ↦ S.continuous_eigenfun k.1
        fun_prop
      rw [eLpNorm_exponent_top hf_cont.aestronglyMeasurable, eLpNormEssSup]
      exact essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ le_iSup (fun y ↦ ‖f y‖ₑ) x)
  exact (pow_le_pow_left' hchr_le 2).trans hsup_bound

/-! ### 2. Laplace–Beltrami spectral resolution and two-sided Weyl eigenvalue bounds -/

/-- **Laplace–Beltrami Spectral Resolution Theorem** (under standard Lean axioms; cf. I. Chavel,
*"Eigenvalues in Riemannian Geometry"*, Pure and Applied Mathematics, Vol. 115, Academic Press,
Orlando, FL, 1984, Chapter I, §I.3 and Chapter III, Theorem 1, ISBN 978-0-12-170640-3): every
nonempty compact boundaryless $C^\infty$ Riemannian manifold $M$ of dimension $d \ge 1$ admits a
complete $L_2$-orthonormal smooth eigenbasis of the Laplace–Beltrami operator
(`LaplaceBeltramiSpectralResolution (𝓡 d) M`). -/
theorem chavel_laplace_beltrami_spectral_resolution.{u}
    {d : ℕ} (hd : 0 < d)
    (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] :
    Nonempty (LaplaceBeltramiSpectralResolution (𝓡 d) M) :=
  exists_laplaceBeltramiSpectralResolution (I := 𝓡 d) (M := M)
    (by simpa [finrank_euclideanSpace_fin] using hd)

/-- **Two-sided Weyl Eigenvalue Bounds on Compact Riemannian Manifolds** (under standard Lean
axioms; cf. I. Chavel, *"Eigenvalues in Riemannian Geometry"*, Pure and Applied Mathematics,
Vol. 115, Academic Press, Orlando, FL, 1984, Chapter I, §I.3, p. 9, and Chapter VI, Theorem 1,
ISBN 978-0-12-170640-3): on any connected compact boundaryless $C^\infty$ Riemannian manifold $M$
of dimension $d \ge 1$, the Laplace–Beltrami eigenvalues of any
`S : LaplaceBeltramiSpectralResolution (𝓡 d) M` satisfy $\lambda_k \asymp_M k^{2/d}$ for all
$k \ge 1$. -/
theorem chavel_weyl_eigenvalue_asymptotics.{u}
    {d : ℕ} (hd : 0 < d)
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)]
    (S : LaplaceBeltramiSpectralResolution (𝓡 d) M) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ k : ℕ, 1 ≤ k →
        c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ S.eigenval k ∧
          S.eigenval k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  simpa [finrank_euclideanSpace_fin] using
    weyl_eigenvalue_bounds (I := 𝓡 d) (M := M) (by simpa [finrank_euclideanSpace_fin] using hd) S

/-- **Spectral, Weyl, and Christoffel package on compact homogeneous Riemannian manifolds** (under
standard Lean axioms): on any connected compact $C^\infty$ homogeneous Riemannian manifold `M` of
dimension `d ≥ 1`, there exist `S : LaplaceBeltramiSpectralResolution (𝓡 d) M` and constants
`0 < c₁ ≤ c₂` such that `c₁ * k^(2/d) ≤ S.eigenval k ≤ c₂ * k^(2/d)` for all `k ≥ 1` and
`eChristoffel V_m μ ^ 2 ≤ ENNReal.ofReal (((c₂ / c₁) ^ (d / 2) + 1) * m)` for all `m ≥ 1`. -/
theorem exists_homogeneous_spectral_weyl_christoffel.{u}
    {d : ℕ} (hd : 0 < d)
    (M : Type u) [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)]
    [MulAction.IsPretransitive (TauCeti.Isom (𝓡 d) M) M] :
    ∃ (S : LaplaceBeltramiSpectralResolution (𝓡 d) M) (c₁ c₂ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ k : ℕ, 1 ≤ k →
        c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ S.eigenval k ∧
          S.eigenval k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ∧
      ∀ m : ℕ, 1 ≤ m →
        eChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
            (normalizedRiemannianVolume (𝓡 d) M) ^ 2 ≤
          ENNReal.ofReal (((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)) ∧
        eSupChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ S.eigenfun k.1))
            (normalizedRiemannianVolume (𝓡 d) M) ^ 2 ≤
          ENNReal.ofReal (((c₂ / c₁) ^ ((d : ℝ) / 2) + 1) * (m : ℝ)) := by
  obtain ⟨S⟩ := chavel_laplace_beltrami_spectral_resolution hd M
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hweyl⟩ := chavel_weyl_eigenvalue_asymptotics hd S
  exact ⟨S, c₁, c₂, hc₁, hc₁₂, hweyl, fun m hm ↦
    S.eChristoffel_sq_le_linear_of_weyl hd hc₁ hc₁₂ hweyl hm⟩

end PaperLib.Riemannian
