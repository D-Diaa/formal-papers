/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DecoupleIndex
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import Mathlib.Data.Nat.Log

/-!
# Uniform Spectral and Heat-Kernel Bounds along Bounded Self-Adjoint Perturbations

For a self-adjoint operator `D` with orthonormal eigenbasis `(b, lam)`, finite kernel, and
`s₀`-summable eigenvalues (`s₀ ≥ 0`), and any bounded self-adjoint perturbation `V : H →L[ℂ] H`,
establishes uniform bounds along the path `D_s = D + s V` (`|s| ≤ 1`):

* Self-adjointness and compact resolvent of `perturbDirac D V s = (s • V) +ᵥ D`;
* Graph-norm equivalence `‖x‖² + ‖D x‖² ≤ (2 + 2 ‖V‖²) (‖x‖² + ‖D_s x‖²)`;
* Courant–Fischer eigenvalue counting bound for any orthonormal eigenbasis `(b', lam')` of `D_s`;
* Uniform dyadic-shell resolvent-trace bound
  `∑' j, (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤ B_unif`, independent of `s ∈ [-1, 1]`;
* Finite kernel, `(s₀ + 2)`-summability, and uniform nuclear-norm bounds for `heatOp` and
  `diracHeat` along `s ∈ [-1, 1]`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace TauCeti
namespace ConnesMoscovici

section PerturbBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded linear perturbation path `D_s = D + s V = (s • V) +ᵥ D`. -/
@[expose] def perturbDirac (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (s : ℝ) : H →ₗ.[ℂ] H :=
  ((s • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ D

omit [CompleteSpace H] in
theorem perturbDirac_def (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (s : ℝ) :
    perturbDirac D V s = ((s • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ D := rfl

omit [CompleteSpace H] in
@[simp] theorem perturbDirac_domain (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (s : ℝ) :
    (perturbDirac D V s).domain = D.domain := rfl

omit [CompleteSpace H] in
@[simp] theorem perturbDirac_apply (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (s : ℝ)
    (x : D.domain) :
    perturbDirac D V s x = s • V (x : H) + D x := by
  change (((s • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ D) x = _
  rw [LinearPMap.vadd_apply]
  simp

omit [CompleteSpace H] in
@[simp] theorem perturbDirac_zero (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) :
    perturbDirac D V 0 = D := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  simp [perturbDirac]

omit [CompleteSpace H] in
@[simp] theorem perturbDirac_one (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) :
    perturbDirac D V 1 = (V : H →ₗ[ℂ] H) +ᵥ D := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  simp [perturbDirac]

private lemma isSelfAdjoint_real_smul {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    IsSelfAdjoint (s • V) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hV.star_eq]

theorem isSelfAdjoint_perturbDirac {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    IsSelfAdjoint (perturbDirac D V s) :=
  LinearPMap.isSelfAdjoint_perturb_bounded hD (isSelfAdjoint_real_smul hV s)

theorem hasCompactResolvent_perturbDirac {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    (perturbDirac D V s).HasCompactResolvent := by
  have hDs := isSelfAdjoint_perturbDirac hD hV s
  rw [hDs.hasCompactResolvent_iff_isCompactOperator_resolvent (z := I) (by simp),
    perturbDirac, LinearPMap.resolvent_vadd_eq_resolvent_mul (s • V)
      hD.I_mem_resolventSet hDs.I_mem_resolventSet]
  exact (hcomp.isCompactOperator_resolvent hD.I_mem_resolventSet).mul_right _

theorem exists_eigenbasis_perturbDirac {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    ∃ (κ' : Type) (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ),
      ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
        perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j := by
  have hDs := isSelfAdjoint_perturbDirac hD hV s
  exact hDs.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    (hasCompactResolvent_perturbDirac hD hcomp hV s)

omit [CompleteSpace H] in
/-- Graph-norm comparison along `|s| ≤ 1`:
`‖x‖² + ‖D x‖² ≤ (2 + 2 ‖V‖²) (‖x‖² + ‖D_s x‖²)`. -/
theorem graphNorm_sq_le_perturbDirac {D : H →ₗ.[ℂ] H} {V : H →L[ℂ] H} {s : ℝ}
    (hs : |s| ≤ 1) (x : D.domain) :
    ‖(x : H)‖ ^ 2 + ‖D x‖ ^ 2 ≤
      (2 + 2 * ‖V‖ ^ 2) * (‖(x : H)‖ ^ 2 + ‖perturbDirac D V s x‖ ^ 2) := by
  have hsub : D x = perturbDirac D V s x - s • V (x : H) := by
    rw [perturbDirac_apply]; abel
  have hnorm_sV : ‖s • V (x : H)‖ ≤ ‖V‖ * ‖(x : H)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖V (x : H)‖ ≤ 1 * ‖V (x : H)‖ :=
          mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = ‖V (x : H)‖ := one_mul _
      _ ≤ ‖V‖ * ‖(x : H)‖ := V.le_opNorm (x : H)
  have hDx_le : ‖D x‖ ≤ ‖perturbDirac D V s x‖ + ‖V‖ * ‖(x : H)‖ := by
    rw [hsub]
    linarith [norm_sub_le (perturbDirac D V s x) (s • V (x : H)), hnorm_sV]
  have hDx_sq : ‖D x‖ ^ 2 ≤ 2 * ‖perturbDirac D V s x‖ ^ 2 + 2 * ‖V‖ ^ 2 * ‖(x : H)‖ ^ 2 := by
    have h1 : ‖D x‖ ^ 2 ≤ (‖perturbDirac D V s x‖ + ‖V‖ * ‖(x : H)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hDx_le 2
    nlinarith [sq_nonneg (‖perturbDirac D V s x‖ - ‖V‖ * ‖(x : H)‖)]
  nlinarith [sq_nonneg ‖(x : H)‖, sq_nonneg ‖perturbDirac D V s x‖, sq_nonneg ‖V‖]

/-- Finiteness of `{k | 1 + lam k ^ 2 ≤ M}` under finite kernel and `s₀`-summability (`s₀ ≥ 0`). -/
theorem finite_one_add_sq_le {κ : Type*} (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {M : ℝ} (hM : 1 ≤ M) :
    {k : κ | 1 + lam k ^ 2 ≤ M}.Finite := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hc_pos : 0 < M ^ (-s₀ / 2) := Real.rpow_pos_of_pos hMpos _
  have hev : ∀ᶠ k in cofinite,
      (if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) < M ^ (-s₀ / 2) :=
    hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds hc_pos)
  have hnz_fin : {k : κ | lam k ≠ 0 ∧ 1 + lam k ^ 2 ≤ M}.Finite := by
    refine (Filter.mem_cofinite.mp hev).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hk.1, ite_false]
    have hsq : |lam k| ^ 2 ≤ M := by
      rw [sq_abs]; linarith [hk.2]
    have habs_pos : 0 < |lam k| := abs_pos.mpr hk.1
    have hrpow : (|lam k| ^ 2) ^ (s₀ / 2) = |lam k| ^ s₀ := by
      rw [← Real.rpow_natCast |lam k| 2, ← Real.rpow_mul habs_pos.le]
      congr 1; push_cast; ring
    have hle1 : |lam k| ^ s₀ ≤ M ^ (s₀ / 2) := by
      rw [← hrpow]
      exact Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    rw [Real.rpow_neg habs_pos.le, neg_div, Real.rpow_neg hMpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos habs_pos _) hle1
  refine (hfin.union hnz_fin).subset fun k hk ↦ ?_
  by_cases h0 : lam k = 0
  · exact Or.inl h0
  · exact Or.inr ⟨h0, hk⟩

/-- Eigenvalue counting bound for the unperturbed spectrum:
for `M ≥ 1` and any finite `F` with `1 + lam k ^ 2 ≤ M` on `F`,
`#F ≤ N₀ + Z₀ * M ^ (s₀ / 2)`. -/
theorem card_le_of_one_add_sq_le {κ : Type*} (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {M : ℝ} (hM : 1 ≤ M) (F : Finset κ) (hF : ∀ k ∈ F, 1 + lam k ^ 2 ≤ M) :
    (F.card : ℝ) ≤ (hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) * M ^ (s₀ / 2) := by
  classical
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let F0 : Finset κ := F.filter (fun k ↦ lam k = 0)
  let F1 : Finset κ := F.filter (fun k ↦ lam k ≠ 0)
  have hcard : F.card = F0.card + F1.card := by
    have hdisj : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : F0 ∪ F1 = F := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, F0, F1]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hF0 : F0.card ≤ hfin.toFinset.card :=
    Finset.card_le_card fun k hk ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
  have hF1 : (F1.card : ℝ) * M ^ (-s₀ / 2) ≤
      ∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀) := by
    have hterm : ∀ k ∈ F1, M ^ (-s₀ / 2) ≤ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀) := by
      intro k hk
      have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
      have hknz : lam k ≠ 0 := (Finset.mem_filter.mp hk).2
      simp only [hknz, ite_false]
      have hsq : |lam k| ^ 2 ≤ M := by rw [sq_abs]; linarith [hF k hkF]
      have habs_pos : 0 < |lam k| := abs_pos.mpr hknz
      have hrpow : (|lam k| ^ 2) ^ (s₀ / 2) = |lam k| ^ s₀ := by
        rw [← Real.rpow_natCast |lam k| 2, ← Real.rpow_mul habs_pos.le]
        congr 1; push_cast; ring
      have hle1 : |lam k| ^ s₀ ≤ M ^ (s₀ / 2) := by
        rw [← hrpow]
        exact Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
      rw [Real.rpow_neg habs_pos.le, neg_div, Real.rpow_neg hMpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos habs_pos _) hle1
    calc (F1.card : ℝ) * M ^ (-s₀ / 2)
        = ∑ _k ∈ F1, M ^ (-s₀ / 2) := by simp
      _ ≤ ∑ k ∈ F1, (if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀) :=
          hsumm.sum_le_tsum F1 fun k _ ↦ by split_ifs <;> positivity
  have hF1_le : (F1.card : ℝ) ≤
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) * M ^ (s₀ / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hF1 (Real.rpow_pos_of_pos hMpos (s₀ / 2)).le
    rw [mul_assoc, ← Real.rpow_add hMpos, show -s₀ / 2 + s₀ / 2 = 0 by ring,
      Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hF0_r : (F0.card : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast hF0
  rw [hcard, Nat.cast_add]
  linarith

omit [CompleteSpace H] in
private lemma norm_sq_finset_sum_orthonormal {ι : Type*} (e : ι → H)
    (he : Orthonormal ℂ e) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ j ∈ F, c j • e j‖ ^ 2 = ∑ j ∈ F, ‖c j‖ ^ 2 := by
  have hinner : ⟪∑ j ∈ F, c j • e j, ∑ l ∈ F, c l • e l⟫_ℂ =
      ∑ j ∈ F, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 j,
        RCLike.ofReal_eq_complex_ofReal]
      simp only [Complex.ofReal_one, one_pow, mul_one]
      rw [RCLike.conj_mul]
      norm_cast
    · intro l _ hlj
      rw [inner_smul_left, inner_smul_right, he.2 (Ne.symm hlj), mul_zero, mul_zero]
    · intro hnot; exact absurd hj hnot
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.re_sum] at hre
  simpa only [Complex.ofReal_re] using hre

omit [CompleteSpace H] in
private lemma hasSum_norm_inner_sq {κ : Type*} (b : HilbertBasis κ ℂ H) (v : H) :
    HasSum (fun k : κ ↦ ‖⟪b k, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have hpar := b.repr.inner_map_map v v
  have htsum : HasSum (fun k : κ ↦ ⟪b.repr v k, b.repr v k⟫_ℂ) ⟪v, v⟫_ℂ := by
    rw [← hpar]
    exact lp.hasSum_inner (b.repr v) (b.repr v)
  have hre := Complex.reCLM.hasSum htsum
  rw [show Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 from by
    change (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]] at hre
  refine hre.congr_fun fun k ↦ ?_
  symm
  change (⟪b.repr v k, b.repr v k⟫_ℂ).re = ‖⟪b k, v⟫_ℂ‖ ^ 2
  rw [HilbertBasis.repr_apply_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Courant–Fischer eigenvalue counting bound** for bounded perturbations `D_s = D + s V`
(`|s| ≤ 1`): for ANY orthonormal eigenbasis `(b', lam')` of `D_s` and any `R ≥ 1`, every finite
set `F` of indices with `1 + lam' j ^ 2 ≤ R` has cardinality at most
`N₀ + Z₀ * ((2 + 2 ‖V‖²) * R) ^ (s₀ / 2)`. -/
theorem courant_fischer_card_le {κ κ' : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    {R : ℝ} (hR : 1 ≤ R) (F : Finset κ') (hF : ∀ j ∈ F, 1 + lam' j ^ 2 ≤ R) :
    (F.card : ℝ) ≤ (hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) *
        ((2 + 2 * ‖V‖ ^ 2) * R) ^ (s₀ / 2) := by
  classical
  set C₀ : ℝ := 2 + 2 * ‖V‖ ^ 2
  have hC₀ : 2 ≤ C₀ := by dsimp [C₀]; nlinarith [sq_nonneg ‖V‖]
  have hCR : 1 ≤ C₀ * R := by nlinarith
  have hSfin : {k : κ | 1 + lam k ^ 2 ≤ C₀ * R}.Finite :=
    finite_one_add_sq_le lam hfin hs₀ hsumm hCR
  set S : Finset κ := hSfin.toFinset
  suffices hcard : F.card ≤ S.card by
    have h1 : (F.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    exact h1.trans (card_le_of_one_add_sq_le lam hfin hs₀ hsumm hCR S
      fun k hk ↦ hSfin.mem_toFinset.mp hk)
  by_contra hlt
  push Not at hlt
  -- Rank-nullity: construct a nonzero `c : F → ℂ` whose vector `v = ∑ c j • b' j` is `⊥ b '' S`.
  let Φ : (F → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun c k ↦ ⟪b k.1, ∑ j ∈ F.attach, c j • b' j.1⟫_ℂ
      map_add' := fun c₁ c₂ ↦ by
        ext k; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun a c ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, inner_smul_right,
          RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let cExt : κ' → ℂ := fun j ↦ if h : j ∈ F then c ⟨j, h⟩ else 0
  let v : H := ∑ j ∈ F, cExt j • b' j
  have hv_eq : v = ∑ j ∈ F.attach, c j • b' j.1 := by
    dsimp only [v]
    rw [← Finset.sum_attach F (fun j ↦ cExt j • b' j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [cExt, j.2]
  have hv_orth : ∀ k ∈ S, ⟪b k, v⟫_ℂ = 0 := fun k hk ↦ by
    rw [hv_eq]
    exact congrFun (LinearMap.mem_ker.mp hc_ker) ⟨k, hk⟩
  have hv_dom : v ∈ D.domain :=
    Submodule.sum_mem _ fun j _ ↦ D.domain.smul_mem _ (heig' j).1
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ j ∈ F, ‖cExt j‖ ^ 2 :=
    norm_sq_finset_sum_orthonormal b' b'.orthonormal F cExt
  have hv_pos : 0 < ‖v‖ ^ 2 := by
    have hex : ∃ j : F, c j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hc_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    rw [hv_norm_sq]
    have hterm_pos : 0 < ‖cExt j₀.1‖ ^ 2 := by
      have : cExt j₀.1 = c j₀ := by simp [cExt, j₀.2]
      rw [this]; exact sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    have hle_sum : ‖cExt j₀.1‖ ^ 2 ≤ ∑ j ∈ F, ‖cExt j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖cExt j‖) j₀.2
    linarith
  -- Compute `‖D_s v‖²` and upper bound `‖v‖² + ‖D_s v‖² ≤ R * ‖v‖²`.
  have hDs_v : perturbDirac D V s ⟨v, hv_dom⟩ =
      ∑ j ∈ F, (cExt j * (lam' j : ℂ)) • b' j := by
    have hv_sub : (⟨v, hv_dom⟩ : (perturbDirac D V s).domain) =
        ∑ j ∈ F, cExt j • (⟨b' j, (heig' j).1⟩ : (perturbDirac D V s).domain) :=
      Subtype.ext (by rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul]; rfl)
    change (perturbDirac D V s).toFun ⟨v, hv_dom⟩ = _
    rw [hv_sub, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    change cExt j • perturbDirac D V s ⟨b' j, (heig' j).1⟩ = _
    rw [(heig' j).2, smul_smul]
  have hDs_norm_sq : ‖perturbDirac D V s ⟨v, hv_dom⟩‖ ^ 2 =
      ∑ j ∈ F, lam' j ^ 2 * ‖cExt j‖ ^ 2 := by
    rw [hDs_v, norm_sq_finset_sum_orthonormal b' b'.orthonormal F]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hupper : ‖v‖ ^ 2 + ‖perturbDirac D V s ⟨v, hv_dom⟩‖ ^ 2 ≤ R * ‖v‖ ^ 2 := by
    rw [hv_norm_sq, hDs_norm_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hle : 1 + lam' j ^ 2 ≤ R := hF j hj
    nlinarith [sq_nonneg ‖cExt j‖]
  -- Lower bound `C₀ * R * ‖v‖² < ‖v‖² + ‖D v‖²` via Parseval in `b`.
  have hs1 : HasSum (fun k : κ ↦ ‖⟪b k, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := hasSum_norm_inner_sq b v
  have hs2 : HasSum (fun k : κ ↦ lam k ^ 2 * ‖⟪b k, v⟫_ℂ‖ ^ 2) (‖D ⟨v, hv_dom⟩‖ ^ 2) := by
    refine (hasSum_norm_inner_sq b (D ⟨v, hv_dom⟩)).congr_fun fun k ↦ ?_
    obtain ⟨hbk, hek⟩ := heig k
    have hsym := hD.isFormalAdjoint ⟨b k, hbk⟩ ⟨v, hv_dom⟩
    rw [hek, inner_smul_left, Complex.conj_ofReal] at hsym
    rw [← hsym, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs_sum : HasSum (fun k : κ ↦ (1 + lam k ^ 2) * ‖⟪b k, v⟫_ℂ‖ ^ 2)
      (‖v‖ ^ 2 + ‖D ⟨v, hv_dom⟩‖ ^ 2) := by
    refine (hs1.add hs2).congr_fun fun k ↦ by ring
  have hs_CR : HasSum (fun k : κ ↦ (C₀ * R) * ‖⟪b k, v⟫_ℂ‖ ^ 2) ((C₀ * R) * ‖v‖ ^ 2) :=
    hs1.mul_left (C₀ * R)
  have hex_k₀ : ∃ k₀ : κ, ⟪b k₀, v⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hz : ∑' k : κ, ‖⟪b k, v⟫_ℂ‖ ^ 2 = 0 := by
      simp [hall]
    rw [hs1.tsum_eq] at hz
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  have hk₀_notS : k₀ ∉ S := fun hmem ↦ hk₀ (hv_orth k₀ hmem)
  have hk₀_gt : C₀ * R < 1 + lam k₀ ^ 2 :=
    lt_of_not_ge fun hle ↦ hk₀_notS (hSfin.mem_toFinset.mpr hle)
  have hstrict : (C₀ * R) * ‖v‖ ^ 2 < ‖v‖ ^ 2 + ‖D ⟨v, hv_dom⟩‖ ^ 2 := by
    rw [← hs_CR.tsum_eq, ← hs_sum.tsum_eq]
    refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_ hs_CR.summable hs_sum.summable
    · by_cases hkS : k ∈ S
      · simp [hv_orth k hkS]
      · have hgt : C₀ * R < 1 + lam k ^ 2 :=
          lt_of_not_ge fun hle ↦ hkS (hSfin.mem_toFinset.mpr hle)
        exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right hk₀_gt (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
  have hgraph := graphNorm_sq_le_perturbDirac (D := D) (V := V) hs ⟨v, hv_dom⟩
  have hfinal : (C₀ * R) * ‖v‖ ^ 2 < (C₀ * R) * ‖v‖ ^ 2 :=
    calc (C₀ * R) * ‖v‖ ^ 2 < ‖v‖ ^ 2 + ‖D ⟨v, hv_dom⟩‖ ^ 2 := hstrict
      _ ≤ C₀ * (‖v‖ ^ 2 + ‖perturbDirac D V s ⟨v, hv_dom⟩‖ ^ 2) := hgraph
      _ ≤ C₀ * (R * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hupper (by linarith)
      _ = (C₀ * R) * ‖v‖ ^ 2 := by ring
  exact lt_irrefl _ hfinal

/-- **Uniform dyadic-shell resolvent-trace bound along `|s| ≤ 1`**:
for any orthonormal eigenbasis `(b', lam')` of `D_s = D + s V` (`|s| ≤ 1`),
`j ↦ (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1))` is summable with `tsum` bounded by a constant
independent of `s ∈ [-1, 1]`. -/
theorem summable_and_tsum_inv_one_add_sq_perturbDirac {κ κ' : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j) :
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) *
        ((2 + 2 * ‖V‖ ^ 2) * 2) ^ (s₀ / 2))
    Summable (fun j : κ' ↦ (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1))) ∧
    ∑' j : κ', (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤ B := by
  classical
  set N₀ : ℝ := (hfin.toFinset.card : ℝ)
  set Z₀ : ℝ := ∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)
  set C₀ : ℝ := 2 + 2 * ‖V‖ ^ 2
  set A : ℝ := N₀ + Z₀ * (C₀ * 2) ^ (s₀ / 2)
  set B : ℝ := 2 * A
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; nlinarith [sq_nonneg ‖V‖]
  have hZ₀_nn : 0 ≤ Z₀ := tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hA_nn : 0 ≤ A := by dsimp [A, N₀]; positivity
  have hfin_bound : ∀ F : Finset κ',
      ∑ j ∈ F, (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤ B := by
    intro F
    let shell : κ' → ℕ := fun j ↦ Nat.log 2 (Nat.floor (1 + lam' j ^ 2))
    let K : ℕ := F.sup shell + 1
    have hmem_K : ∀ j ∈ F, shell j ∈ Finset.range K := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shell) hj))
    rw [← Finset.sum_fiberwise_of_maps_to hmem_K]
    have hshell_bd : ∀ n ∈ Finset.range K,
        ∑ j ∈ F.filter (fun j ↦ shell j = n), (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤
          A * ((1 / 2 : ℝ) ^ n) := by
      intro n _
      set Fn : Finset κ' := F.filter (fun j ↦ shell j = n)
      have hFn_bounds : ∀ j ∈ Fn,
          (2 ^ n : ℝ) ≤ 1 + lam' j ^ 2 ∧ 1 + lam' j ^ 2 ≤ (2 ^ (n + 1) : ℝ) := by
        intro j hj
        have hsh : Nat.log 2 (Nat.floor (1 + lam' j ^ 2)) = n := (Finset.mem_filter.mp hj).2
        have h1le : 1 ≤ 1 + lam' j ^ 2 := by nlinarith [sq_nonneg (lam' j)]
        have hfl_pos : 0 < Nat.floor (1 + lam' j ^ 2) := Nat.floor_pos.mpr h1le
        have hlo_nat : 2 ^ n ≤ Nat.floor (1 + lam' j ^ 2) := by
          rw [← hsh]; exact Nat.pow_log_le_self 2 hfl_pos.ne'
        have hhi_nat : Nat.floor (1 + lam' j ^ 2) + 1 ≤ 2 ^ (n + 1) := by
          rw [← hsh]
          exact Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
        have hlo : (2 ^ n : ℝ) ≤ 1 + lam' j ^ 2 := by
          have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (Nat.floor (1 + lam' j ^ 2) : ℝ) := by
            exact_mod_cast hlo_nat
          have h2 : (Nat.floor (1 + lam' j ^ 2) : ℝ) ≤ 1 + lam' j ^ 2 :=
            Nat.floor_le (by linarith)
          simpa using h1.trans h2
        have hhi : 1 + lam' j ^ 2 ≤ (2 ^ (n + 1) : ℝ) := by
          have h1 : 1 + lam' j ^ 2 < (Nat.floor (1 + lam' j ^ 2) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h2 : ((Nat.floor (1 + lam' j ^ 2) + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
            exact_mod_cast hhi_nat
          push_cast at h2
          linarith
        exact ⟨hlo, hhi⟩
      have hR1 : (1 : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by
        have : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast this
      have hcard_le : (Fn.card : ℝ) ≤ N₀ + Z₀ * (C₀ * (2 ^ (n + 1) : ℝ)) ^ (s₀ / 2) :=
        courant_fischer_card_le hD b lam heig hfin hs₀ hsumm hs b' lam' heig' hR1 Fn
          fun j hj ↦ (hFn_bounds j hj).2
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hterm_le : ∀ j ∈ Fn,
          (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤ (2 ^ n : ℝ) ^ (-(s₀ / 2 + 1)) := fun j hj ↦
        Real.rpow_le_rpow_of_nonpos h2n_pos (hFn_bounds j hj).1 (by linarith)
      have hsum_le : ∑ j ∈ Fn, (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤
          (Fn.card : ℝ) * (2 ^ n : ℝ) ^ (-(s₀ / 2 + 1)) := by
        simpa using Finset.sum_le_sum hterm_le
      have hpow_split : (2 ^ n : ℝ) ^ (-(s₀ / 2 + 1)) =
          (2 ^ n : ℝ) ^ (-(s₀ / 2)) * ((1 / 2 : ℝ) ^ n) := by
        rw [show -(s₀ / 2 + 1) = -(s₀ / 2) + (-1 : ℝ) by ring, Real.rpow_add h2n_pos,
          Real.rpow_neg_one, one_div, inv_pow]
      have hpow_le_one : (2 ^ n : ℝ) ^ (-(s₀ / 2)) ≤ 1 := by
        have h1le2n : (1 : ℝ) ≤ (2 ^ n : ℝ) := by
          have : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
          exact_mod_cast this
        exact Real.rpow_le_one_of_one_le_of_nonpos h1le2n (by linarith)
      have hpow_cancel : (C₀ * (2 ^ (n + 1) : ℝ)) ^ (s₀ / 2) * (2 ^ n : ℝ) ^ (-(s₀ / 2)) =
          (C₀ * 2) ^ (s₀ / 2) := by
        rw [show C₀ * (2 ^ (n + 1) : ℝ) = (C₀ * 2) * (2 ^ n : ℝ) by rw [pow_succ]; ring,
          Real.mul_rpow (by positivity) h2n_pos.le, mul_assoc, ← Real.rpow_add h2n_pos,
          add_neg_cancel, Real.rpow_zero, mul_one]
      have hN₀_nn : 0 ≤ N₀ := by dsimp [N₀]; positivity
      calc ∑ j ∈ Fn, (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1))
          ≤ (Fn.card : ℝ) * (2 ^ n : ℝ) ^ (-(s₀ / 2 + 1)) := hsum_le
        _ ≤ (N₀ + Z₀ * (C₀ * (2 ^ (n + 1) : ℝ)) ^ (s₀ / 2)) *
              ((2 ^ n : ℝ) ^ (-(s₀ / 2)) * ((1 / 2 : ℝ) ^ n)) := by
            rw [← hpow_split]
            exact mul_le_mul_of_nonneg_right hcard_le (Real.rpow_pos_of_pos h2n_pos _).le
        _ = (N₀ * (2 ^ n : ℝ) ^ (-(s₀ / 2)) +
              Z₀ * ((C₀ * (2 ^ (n + 1) : ℝ)) ^ (s₀ / 2) * (2 ^ n : ℝ) ^ (-(s₀ / 2)))) *
              ((1 / 2 : ℝ) ^ n) := by ring
        _ = (N₀ * (2 ^ n : ℝ) ^ (-(s₀ / 2)) + Z₀ * (C₀ * 2) ^ (s₀ / 2)) *
              ((1 / 2 : ℝ) ^ n) := by rw [hpow_cancel]
        _ ≤ A * ((1 / 2 : ℝ) ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [A]
            nlinarith [mul_le_of_le_one_right hN₀_nn hpow_le_one]
    have hgeom : ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n ≤ 2 := by
      have hgs := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) K
      rw [hgs]
      have hdiv : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith
    calc ∑ n ∈ Finset.range K,
            ∑ j ∈ F.filter (fun j ↦ shell j = n), (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1))
        ≤ ∑ n ∈ Finset.range K, A * ((1 / 2 : ℝ) ^ n) := Finset.sum_le_sum hshell_bd
      _ = A * ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n := by rw [Finset.mul_sum]
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left hgeom hA_nn
      _ = B := by dsimp [B]; ring
  have hnn : ∀ j : κ', 0 ≤ (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) := fun j ↦
    Real.rpow_nonneg (by nlinarith [sq_nonneg (lam' j)]) _
  have hsumm' : Summable (fun j : κ' ↦ (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1))) :=
    summable_of_sum_le hnn hfin_bound
  exact ⟨hsumm', hsumm'.tsum_le_of_sum_le hfin_bound⟩

/-- Finite kernel and `(s₀ + 2)`-summability of eigenvalues of `D_s = D + s V` (`|s| ≤ 1`). -/
theorem finite_ker_and_summable_perturbDirac {κ κ' : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j) :
    {j : κ' | lam' j = 0}.Finite ∧
    Summable (fun j : κ' ↦ if lam' j = 0 then (0 : ℝ) else |lam' j| ^ (-(s₀ + 2))) := by
  have hres := (summable_and_tsum_inv_one_add_sq_perturbDirac hD b lam heig hfin hs₀ hsumm
    hs b' lam' heig').1
  have hq_pos : 0 < s₀ / 2 + 1 := by linarith
  have hle2_fin : {j : κ' | 1 + lam' j ^ 2 ≤ 2}.Finite := by
    have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s₀ / 2 + 1)) := Real.rpow_pos_of_pos (by norm_num) _
    have hev := hres.tendsto_cofinite_zero.eventually (gt_mem_nhds hc_pos)
    refine (Filter.mem_cofinite.mp hev).subset fun j hj ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact Real.rpow_le_rpow_of_nonpos (by nlinarith [sq_nonneg (lam' j)]) hj (by linarith)
  have hker_fin : {j : κ' | lam' j = 0}.Finite :=
    hle2_fin.subset fun j hj ↦ by simp only [Set.mem_ofPred_eq] at hj ⊢; rw [hj]; norm_num
  refine ⟨hker_fin, ?_⟩
  let g1 : κ' → ℝ := fun j ↦
    if 1 + lam' j ^ 2 ≤ 2 then (if lam' j = 0 then 0 else |lam' j| ^ (-(s₀ + 2))) else 0
  let g2 : κ' → ℝ := fun j ↦
    if 1 + lam' j ^ 2 ≤ 2 then 0 else (if lam' j = 0 then 0 else |lam' j| ^ (-(s₀ + 2)))
  have hsplit : (fun j : κ' ↦ if lam' j = 0 then (0 : ℝ) else |lam' j| ^ (-(s₀ + 2))) =
      fun j ↦ g1 j + g2 j := by
    funext j; dsimp [g1, g2]; split_ifs <;> ring
  rw [hsplit]
  have hg1 : Summable g1 := by
    refine summable_of_ne_finset_zero (s := hle2_fin.toFinset) fun j hj ↦ ?_
    have hnot : ¬ (1 + lam' j ^ 2 ≤ 2) := fun h ↦ hj (hle2_fin.mem_toFinset.mpr h)
    simp [g1, hnot]
  have hg2 : Summable g2 := by
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp [g2]; split_ifs <;> positivity)
      (fun j ↦ ?_) (hres.mul_left ((2 : ℝ) ^ (s₀ / 2 + 1)))
    dsimp [g2]
    split_ifs with hle2 h0
    · positivity
    · positivity
    · have hge1 : 1 ≤ lam' j ^ 2 := by linarith
      have habs_pos : 0 < |lam' j| := abs_pos.mpr h0
      have h12 : 1 + lam' j ^ 2 ≤ 2 * lam' j ^ 2 := by linarith
      have hr1 : (2 * lam' j ^ 2) ^ (-(s₀ / 2 + 1)) ≤ (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h12 (by linarith)
      have hr2 : (2 * lam' j ^ 2) ^ (-(s₀ / 2 + 1)) =
          (2 : ℝ) ^ (-(s₀ / 2 + 1)) * |lam' j| ^ (-(s₀ + 2)) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← sq_abs (lam' j),
          ← Real.rpow_natCast |lam' j| 2, ← Real.rpow_mul habs_pos.le]
        congr 2; push_cast; ring
      rw [hr2] at hr1
      have hmul := mul_le_mul_of_nonneg_left hr1
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (s₀ / 2 + 1)).le
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
        Real.rpow_zero, one_mul] at hmul
      exact hmul
  exact hg1.add hg2

/-- Elementary bound `y^α e^{-u y} ≤ (1 + ⌈α⌉!) * u^{-α}` for `α ≥ 0`, `u > 0`, `y > 0`. -/
private lemma rpow_mul_exp_neg_scaled_le {α : ℝ} (hα : 0 ≤ α) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    y ^ α * Real.exp (-u * y) ≤ (1 + ((Nat.ceil α).factorial : ℝ)) * u ^ (-α) := by
  have hy_eq : y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt hy.le).symm
  have h1 := abs_rpow_mul_exp_neg_sq_le (α := 2 * α) (by linarith) hu (Real.sqrt y)
  have hsq : |Real.sqrt y| ^ (2 * α) = y ^ α := by
    rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le]
    congr 1; ring
  have h2 : (2 * α) / 2 = α := by ring
  have h3 : -(2 * α) / 2 = -α := by ring
  rw [hsq, ← hy_eq, h2, h3] at h1
  exact h1

/-- Uniform weighted heat-trace bound for `(b', lam')` along `|s| ≤ 1`:
for any `m : ℕ` and `u > 0`, `∑' j, |lam' j|^m e^{-u (lam' j)^2}` is uniformly bounded by
`C * exp u * u ^ (-(s₀ / 2 + 1 + m / 2))`. -/
theorem uniform_tsum_abs_pow_mul_exp_perturbDirac {κ κ' : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    (m : ℕ) {u : ℝ} (hu : 0 < u) :
    let q : ℝ := s₀ / 2 + 1 + (m : ℝ) / 2
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) *
        ((2 + 2 * ‖V‖ ^ 2) * 2) ^ (s₀ / 2))
    Summable (fun j : κ' ↦ |lam' j| ^ m * Real.exp (-u * lam' j ^ 2)) ∧
    ∑' j : κ', |lam' j| ^ m * Real.exp (-u * lam' j ^ 2) ≤
      (1 + ((Nat.ceil q).factorial : ℝ)) * B * Real.exp u * u ^ (-q) := by
  intro q B
  obtain ⟨hres, htsum⟩ :=
    summable_and_tsum_inv_one_add_sq_perturbDirac hD b lam heig hfin hs₀ hsumm hs b' lam' heig'
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  set C : ℝ := (1 + ((Nat.ceil q).factorial : ℝ)) * Real.exp u * u ^ (-q)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hpt : ∀ j : κ',
      |lam' j| ^ m * Real.exp (-u * lam' j ^ 2) ≤
        C * (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) := fun j ↦ by
    set y : ℝ := 1 + lam' j ^ 2
    have hy : 0 < y := by dsimp [y]; nlinarith [sq_nonneg (lam' j)]
    have hpow_le : |lam' j| ^ m ≤ y ^ ((m : ℝ) / 2) := by
      have hsq : |lam' j| ^ 2 ≤ y := by dsimp [y]; rw [sq_abs]; linarith
      calc |lam' j| ^ m = (|lam' j| ^ 2) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_natCast |lam' j| m, ← Real.rpow_natCast |lam' j| 2,
              ← Real.rpow_mul (abs_nonneg _)]
            congr 1; push_cast; ring
        _ ≤ y ^ ((m : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    have hexp_eq : Real.exp (-u * lam' j ^ 2) = Real.exp u * Real.exp (-u * y) := by
      rw [← Real.exp_add]; congr 1; dsimp [y]; ring
    have hsplit_y : y ^ ((m : ℝ) / 2) = y ^ q * y ^ (-(s₀ / 2 + 1)) := by
      rw [← Real.rpow_add hy]; congr 1; dsimp [q]; ring
    have hbd := rpow_mul_exp_neg_scaled_le hq_nn hu hy
    calc |lam' j| ^ m * Real.exp (-u * lam' j ^ 2)
        ≤ y ^ ((m : ℝ) / 2) * Real.exp (-u * lam' j ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = Real.exp u * (y ^ q * Real.exp (-u * y)) * y ^ (-(s₀ / 2 + 1)) := by
          rw [hexp_eq, hsplit_y]; ring
      _ ≤ Real.exp u * ((1 + ((Nat.ceil q).factorial : ℝ)) * u ^ (-q)) *
            y ^ (-(s₀ / 2 + 1)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le) (Real.rpow_nonneg hy.le _)
      _ = C * y ^ (-(s₀ / 2 + 1)) := by dsimp [C]; ring
  have hsumm_m : Summable (fun j : κ' ↦ |lam' j| ^ m * Real.exp (-u * lam' j ^ 2)) :=
    Summable.of_nonneg_of_le (fun j ↦ by positivity) hpt (hres.mul_left C)
  refine ⟨hsumm_m, ?_⟩
  calc ∑' j : κ', |lam' j| ^ m * Real.exp (-u * lam' j ^ 2)
      ≤ ∑' j : κ', C * (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) :=
        hsumm_m.tsum_le_tsum hpt (hres.mul_left C)
    _ = C * ∑' j : κ', (1 + lam' j ^ 2) ^ (-(s₀ / 2 + 1)) := tsum_mul_left
    _ ≤ C * B := mul_le_mul_of_nonneg_left htsum hC_nn
    _ = (1 + ((Nat.ceil q).factorial : ℝ)) * B * Real.exp u * u ^ (-q) := by dsimp [C]; ring

/-- Uniform nuclear-norm bound for `heatOp b' lam' u` along `|s| ≤ 1`, `u > 0`. -/
theorem uniform_nuclearENorm_heatOp_perturbDirac {κ κ' : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    {u : ℝ} (hu : 0 < u) :
    let q₀ : ℝ := s₀ / 2 + 1
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) *
        ((2 + 2 * ‖V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (heatOp b' lam' u) ∧
    (heatOp b' lam' u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp u * u ^ (-q₀) := by
  intro q₀ B
  obtain ⟨hsumm_e, hbd_e⟩ :=
    uniform_tsum_abs_pow_mul_exp_perturbDirac hD b lam heig hfin hs₀ hsumm hs b' lam' heig' 0 hu
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero] at hsumm_e hbd_e
  have hdiag : heatOp b' lam' u =
      hilbertDiag b' (mkLinfty (fun j ↦ ((Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) (M := 1)
        fun j ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam' j)])) :=
    ext_on_hilbertBasis b' fun j ↦ by
      rw [heatOp_apply_basis b' lam' hu.le, hilbertDiag_apply_basis, mkLinfty_apply]
  have hsumm_norm : Summable (fun j : κ' ↦
      ‖(mkLinfty (fun j ↦ ((Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) (M := 1) fun j ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam' j)])) j‖) := by
    refine hsumm_e.congr fun j ↦ ?_
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  obtain ⟨htc, hnuc, _⟩ := isTraceClass_hilbertDiag b' _ hsumm_norm
  rw [← hdiag] at htc hnuc
  refine ⟨htc, hnuc.trans ?_⟩
  have hts_eq : (∑' j : κ', ‖(mkLinfty (fun j ↦ ((Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) (M := 1)
      fun j ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam' j)])) j‖) =
      ∑' j : κ', Real.exp (-u * lam' j ^ 2) :=
    tsum_congr fun j ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hts_eq]
  exact hbd_e

/-- Uniform nuclear-norm bound for `diracHeat b' lam' u` along `|s| ≤ 1`, `u > 0`. -/
theorem uniform_nuclearENorm_diracHeat_perturbDirac {κ κ' : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {V : H →L[ℂ] H} {s : ℝ} (hs : |s| ≤ 1)
    (b' : HilbertBasis κ' ℂ H) (lam' : κ' → ℝ)
    (heig' : ∀ j, ∃ hj : b' j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨b' j, hj⟩ = (lam' j : ℂ) • b' j)
    {u : ℝ} (hu : 0 < u) :
    let q₁ : ℝ := s₀ / 2 + 1 + 1 / 2
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) *
        ((2 + 2 * ‖V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (diracHeat b' lam' u) ∧
    (diracHeat b' lam' u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp u * u ^ (-q₁) := by
  intro q₁ B
  obtain ⟨hsumm_e, hbd_e⟩ :=
    uniform_tsum_abs_pow_mul_exp_perturbDirac hD b lam heig hfin hs₀ hsumm hs b' lam' heig' 1 hu
  simp only [pow_one, Nat.cast_one] at hsumm_e hbd_e
  have hM : ∀ j : κ', ‖((lam' j * Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)‖ ≤
      (1 + ((Nat.ceil ((1 : ℝ) / 2)).factorial : ℝ)) * u ^ (-(1 : ℝ) / 2) := fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [Real.rpow_one] using abs_rpow_mul_exp_neg_sq_le (α := 1) zero_le_one hu (lam' j)
  have hdiag : diracHeat b' lam' u =
      hilbertDiag b' (mkLinfty (fun j ↦ ((lam' j * Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) hM) :=
    ext_on_hilbertBasis b' fun j ↦ by
      rw [diracHeat_apply_basis b' lam' hu, hilbertDiag_apply_basis, mkLinfty_apply]
  have hsumm_norm : Summable (fun j : κ' ↦
      ‖(mkLinfty (fun j ↦ ((lam' j * Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) hM) j‖) := by
    refine hsumm_e.congr fun j ↦ ?_
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  obtain ⟨htc, hnuc, _⟩ := isTraceClass_hilbertDiag b' _ hsumm_norm
  rw [← hdiag] at htc hnuc
  refine ⟨htc, hnuc.trans ?_⟩
  have hts_eq : (∑' j : κ',
      ‖(mkLinfty (fun j ↦ ((lam' j * Real.exp (-u * lam' j ^ 2) : ℝ) : ℂ)) hM) j‖) =
      ∑' j : κ', |lam' j| * Real.exp (-u * lam' j ^ 2) :=
    tsum_congr fun j ↦ by
      rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
  rw [hts_eq]
  exact hbd_e

end PerturbBounds

end ConnesMoscovici
end TauCeti
end
