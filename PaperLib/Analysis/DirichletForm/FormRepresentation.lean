/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.FormExtension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

/-!
# Radon Measure Representation of Positive Local Forms on Compactly Supported Continuous Functions

Five-way equivalence and Riesz–Markov–Kakutani Radon measure representation for positive local
bilinear forms on `C_c(X, ℝ)` and on uniformly dense sublattices `D ≤ C_c(X, ℝ)` over a locally
compact Hausdorff space `X`:

1. **Five-way characterization & measure representation**: equivalence of (i) positivity and
   locality, (ii) `0 ≤ f * g → 0 ≤ q f g`, (iii) `f' * g' ≤ f * g → q f' g' ≤ q f g`,
   (iv) monotonicity `|f| ≤ |g| → q f f ≤ q g g`, and (v) unique representation by a `Regular`
   Borel measure `μ` via `q f f = ∫ x, f x ^ 2 ∂μ` (and `q f g = ∫ x, f x * g x ∂μ`).
2. **Densely defined sublattice corollary**: unique `Regular` Borel measure representation for any
   positive local symmetric bilinear form on a uniformly dense sublattice `D ≤ C_c(X, ℝ)`.
3. **Nontrivial `[Nontrivial]` witnesses on `ℝ`**: Dirac point-mass form `diracBilin` and
   nonlocal positive pair form `nonlocalPairBilin`.

## Main declarations

* `CompactlySupportedContinuousMap.tfae_positive_local_monotone_measure`,
  `CompactlySupportedContinuousMap.existsUnique_regularMeasure_of_isPositiveBilin_isLocalBilin`,
  `CompactlySupportedContinuousMap.existsUnique_regularMeasure_of_isPositiveOn_isLocalOn`:
  five-way characterization and unique Radon measure representation theorems.
* `CompactlySupportedContinuousMap.diracBilin`,
  `CompactlySupportedContinuousMap.diracBilin_isPositive_isLocal_and_measure`,
  `CompactlySupportedContinuousMap.nonlocalPairBilin`,
  `CompactlySupportedContinuousMap.nonlocalPairBilin_positive_not_local_not_measure`: positive and
  negative witnesses on `ℝ`.

## Source correspondence

* Keller–Lenz–Schmidt–Schwarz–Wirth, *"Boundary representations of intermediate forms between a
  regular Dirichlet form and its active main part"* (`arxiv:2301.01035`), Appendix A:
  - Theorem A.2: `tfae_positive_local_monotone_measure`,
    `existsUnique_regularMeasure_of_isPositiveBilin_isLocalBilin`.
  - Corollary A.3 (`\label{coro:representation theorem}`):
    `existsUnique_regularMeasure_of_isPositiveOn_isLocalOn`.
-/

@[expose] public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported Topology ZeroAtInfty

namespace CompactlySupportedContinuousMap

/-! ### Section 3: Theorem A.2 & Corollary A.3 — Radon Measure Representation -/

private lemma tsupport_abs_subset {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) :
    tsupport ((|f| : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) isClosed_closure
  change |f x| = 0
  simp [h0]

private lemma tsupport_smul_cc_subset {X : Type*} [TopologicalSpace X] (c : ℝ) (f : C_c(X, ℝ)) :
    tsupport ((c • f : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_) isClosed_closure
  change c * f x = 0
  simp [h0]

section BilinBasic

variable {X : Type*} [TopologicalSpace X]

private lemma pairing_eqOn_one_indep {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ}
    (hloc : IsLocalBilin q) (f χ₁ χ₂ : C_c(X, ℝ))
    (h1 : EqOn χ₁ 1 (tsupport (f : X → ℝ))) (h2 : EqOn χ₂ 1 (tsupport (f : X → ℝ))) :
    q f χ₁ = q f χ₂ := by
  have hdisj : f * (χ₁ - χ₂) = 0 := by
    ext x
    simp only [coe_mul, Pi.mul_apply, coe_sub, Pi.sub_apply, coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ tsupport (f : X → ℝ)
    · rw [h1 hx, h2 hx, Pi.one_apply, sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  exact sub_eq_zero.mp ((map_sub (q f) χ₁ χ₂).symm.trans (hloc f (χ₁ - χ₂) hdisj))

private def restrictTopBilin (q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    (⊤ : Submodule ℝ C_c(X, ℝ)) →ₗ[ℝ] (⊤ : Submodule ℝ C_c(X, ℝ)) →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦ q a.1 b.1
      map_add' := fun b₁ b₂ ↦ map_add (q a.1) b₁.1 b₂.1
      map_smul' := fun c b ↦ map_smul (q a.1) c b.1 }
  map_add' a₁ a₂ := by ext b; simp
  map_smul' c a := by ext b; simp

private lemma orderMono_implies_positive_local_monotone
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f)
    (hord : ∀ f f' g g' : C_c(X, ℝ), f' * g' ≤ f * g → q f' g' ≤ q f g) :
    (IsPositiveBilin q ∧ IsLocalBilin q) ∧ IsMonotoneBilin q := by
  have hprod : ∀ f g : C_c(X, ℝ), 0 ≤ f * g → 0 ≤ q f g := fun f g hfg ↦ by
    simpa only [zero_mul, map_zero, LinearMap.zero_apply] using hord f 0 g 0 (by simpa using hfg)
  have hpos : IsPositiveBilin q := fun f g hf hg ↦ hprod f g fun x ↦ mul_nonneg (hf x) (hg x)
  have hloc : IsLocalBilin q := fun f g hfg ↦ by
    have h1 : 0 ≤ q f g := hprod f g (le_of_eq hfg.symm)
    have h2 : 0 ≤ q (-f) g := hprod (-f) g (le_of_eq (by rw [neg_mul, hfg, neg_zero]))
    rw [map_neg, LinearMap.neg_apply] at h2
    linarith
  have hmon : IsMonotoneBilin q := fun f g hfg ↦ by
    let qD := restrictTopBilin q
    have hD_symm : ∀ a b : (⊤ : Submodule ℝ C_c(X, ℝ)), qD a b = qD b a := fun a b ↦ hsymm a.1 b.1
    have hD_pos : IsPositiveOn qD := fun a b ha hb ↦ hpos a.1 b.1 ha hb
    have hD_loc : IsLocalOn qD := fun a b hab ↦ hloc a.1 b.1 hab
    exact ((isPositiveOn_and_isLocalOn_iff_isMonotoneOn hD_symm isSublattice_top).mp
      ⟨hD_pos, hD_loc⟩) ⟨f, trivial⟩ ⟨g, trivial⟩ hfg
  exact ⟨⟨hpos, hloc⟩, hmon⟩

private lemma isPositiveBilin_and_isLocalBilin_iff_isMonotoneBilin
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f) :
    (IsPositiveBilin q ∧ IsLocalBilin q) ↔ IsMonotoneBilin q := by
  let qD := restrictTopBilin q
  have hiff := isPositiveOn_and_isLocalOn_iff_isMonotoneOn (q := qD)
    (fun a b ↦ hsymm a.1 b.1) isSublattice_top
  refine ⟨fun ⟨hpos, hloc⟩ f g hfg ↦ ?_, fun hmon ↦ ?_⟩
  · exact (hiff.mp ⟨fun a b ha hb ↦ hpos a.1 b.1 ha hb, fun a b hab ↦ hloc a.1 b.1 hab⟩)
      ⟨f, trivial⟩ ⟨g, trivial⟩ hfg
  · obtain ⟨hposD, hlocD⟩ := hiff.mpr (fun a b hab ↦ hmon a.1 b.1 hab)
    exact ⟨fun f g hf hg ↦ hposD ⟨f, trivial⟩ ⟨g, trivial⟩ hf hg,
      fun f g hfg ↦ hlocD ⟨f, trivial⟩ ⟨g, trivial⟩ hfg⟩

private lemma isMonotoneBilin_iff_prod_nonneg
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f) :
    IsMonotoneBilin q ↔ ∀ f g : C_c(X, ℝ), 0 ≤ f * g → 0 ≤ q f g := by
  constructor
  · intro hmon f g hfg
    have hle : |f - g| ≤ |f + g| := fun x ↦ by
      have hmul : 0 ≤ f x * g x := by
        simpa [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using hfg x
      have hsq : (f x - g x) ^ 2 ≤ (f x + g x) ^ 2 := by linarith
      change |f x - g x| ≤ |f x + g x|
      nlinarith [sq_abs (f x - g x), sq_abs (f x + g x),
        abs_nonneg (f x - g x), abs_nonneg (f x + g x)]
    have hq := hmon (f - g) (f + g) hle
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hsymm g f] at hq
    linarith
  · intro hprod
    have hpos : IsPositiveBilin q := fun f g hf hg ↦ hprod f g fun x ↦ mul_nonneg (hf x) (hg x)
    have hloc : IsLocalBilin q := fun f g hfg ↦ by
      have h1 : 0 ≤ q f g := hprod f g (le_of_eq hfg.symm)
      have h2 : 0 ≤ q (-f) g := hprod (-f) g (le_of_eq (by rw [neg_mul, hfg, neg_zero]))
      rw [map_neg, LinearMap.neg_apply] at h2
      linarith
    exact (isPositiveBilin_and_isLocalBilin_iff_isMonotoneBilin hsymm).mp ⟨hpos, hloc⟩

private lemma bilin_eq_integral_of_sq_eq [MeasurableSpace X] [BorelSpace X]
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (hsq : ∀ f : C_c(X, ℝ), q f f = ∫ x, f x ^ 2 ∂μ)
    (a b : C_c(X, ℝ)) : q a b = ∫ x, a x * b x ∂μ := by
  have hq_pol : q a b = (q (a + b) (a + b) - q (a - b) (a - b)) / 4 := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm b a]
    ring
  have ha_int : Integrable (fun x ↦ (a + b) x ^ 2) μ := by
    have h := ((a + b) * (a + b)).continuous.integrable_of_hasCompactSupport (μ := μ)
      ((a + b) * (a + b)).hasCompactSupport
    have heq : (⇑((a + b) * (a + b)) : X → ℝ) = fun x ↦ (a + b) x ^ 2 := by
      ext x; simp [sq, coe_mul]
    rwa [← heq]
  have hs_int : Integrable (fun x ↦ (a - b) x ^ 2) μ := by
    have h := ((a - b) * (a - b)).continuous.integrable_of_hasCompactSupport (μ := μ)
      ((a - b) * (a - b)).hasCompactSupport
    have heq : (⇑((a - b) * (a - b)) : X → ℝ) = fun x ↦ (a - b) x ^ 2 := by
      ext x; simp [sq, coe_mul]
    rwa [← heq]
  rw [hq_pol, hsq (a + b), hsq (a - b), ← integral_sub ha_int hs_int, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [coe_add, Pi.add_apply, coe_sub, Pi.sub_apply]
  ring

end BilinBasic

section RepresentationTheorem

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma exists_cutoff_cc (f : C_c(X, ℝ)) :
    ∃ χ : C_c(X, ℝ), EqOn χ 1 (tsupport (f : X → ℝ)) ∧ ∀ x : X, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨χ, hχ1, hχcpt, -, hχIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen f.hasCompactSupport isOpen_univ
      (subset_univ _)
  exact ⟨⟨χ, hχcpt⟩, hχ1, hχIcc⟩

private lemma orderMono_of_isPositiveBilin_isLocalBilin
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f)
    (hpos : IsPositiveBilin q) (hloc : IsLocalBilin q) :
    ∀ f f' g g' : C_c(X, ℝ), f' * g' ≤ f * g → q f' g' ≤ q f g := by
  have hprod : ∀ u v : C_c(X, ℝ), 0 ≤ u * v → 0 ≤ q u v :=
    (isMonotoneBilin_iff_prod_nonneg hsymm).mp
      ((isPositiveBilin_and_isLocalBilin_iff_isMonotoneBilin hsymm).mp ⟨hpos, hloc⟩)
  have habs_q : ∀ u v : C_c(X, ℝ), |q u v| ≤ q |u| |v| := fun u v ↦ by
    exact abs_apply_le_abs_of_isPositiveOn (q := restrictTopBilin q) isSublattice_top
      (fun a b ha hb ↦ hpos a.1 b.1 ha hb) ⟨u, trivial⟩ ⟨v, trivial⟩
  intro f f' g g' hfg
  let K : Set X := ((tsupport (f : X → ℝ) ∪ tsupport (f' : X → ℝ)) ∪
    tsupport (g : X → ℝ)) ∪ tsupport (g' : X → ℝ)
  have hK_cpt : IsCompact K :=
    ((f.hasCompactSupport.union f'.hasCompactSupport).union g.hasCompactSupport).union
      g'.hasCompactSupport
  obtain ⟨η, hη1, hηcpt, -, hηIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt isOpen_univ (subset_univ _)
  let η₀ : C_c(X, ℝ) := ⟨η, hηcpt⟩
  have hη₀_nn : (0 : C_c(X, ℝ)) ≤ η₀ := fun x ↦ (hηIcc x).1
  let Ival : ℝ := q (|g| + |g'|) η₀
  have hI_nn : 0 ≤ Ival := hpos (|g| + |g'|) η₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hη₀_nn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hK_empty : K = ∅
  · have hf0 : f = 0 := by
      ext x
      have hx : x ∉ tsupport (f : X → ℝ) := by
        intro hmem
        have : x ∈ K := Or.inl (Or.inl (Or.inl hmem))
        rw [hK_empty] at this
        exact this
      exact image_eq_zero_of_notMem_tsupport hx
    have hf'0 : f' = 0 := by
      ext x
      have hx : x ∉ tsupport (f' : X → ℝ) := by
        intro hmem
        have : x ∈ K := Or.inl (Or.inl (Or.inr hmem))
        rw [hK_empty] at this
        exact this
      exact image_eq_zero_of_notMem_tsupport hx
    simp only [hf0, hf'0, map_zero, LinearMap.zero_apply, zero_add]
    exact hε.le
  · let ε₁ : ℝ := ε / (2 * (Ival + 1))
    have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
    let U : X → Set X := fun x ↦
      (f ⁻¹' Metric.ball (f x) ε₁) ∩ (f' ⁻¹' Metric.ball (f' x) ε₁)
    have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
      (Metric.isOpen_ball.preimage f.continuous).inter (Metric.isOpen_ball.preimage f'.continuous)
    have hK_cov : K ⊆ ⋃ x ∈ K, U x := fun x hx ↦
      mem_biUnion hx ⟨Metric.mem_ball_self hε₁, Metric.mem_ball_self hε₁⟩
    obtain ⟨t, htK, htfin, htcov⟩ :=
      hK_cpt.elim_finite_subcover_image (fun x _ ↦ hU_open x) hK_cov
    let tfin : Finset X := htfin.toFinset
    let N : ℕ := tfin.card
    let e : tfin ≃ Fin N := tfin.equivFin
    let ξ : Fin N → X := fun j ↦ (e.symm j).1
    have hK_fin : K ⊆ ⋃ j : Fin N, U (ξ j) := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (htcov hx)
      have hyf : y ∈ tfin := htfin.mem_toFinset.mpr hy
      exact mem_iUnion.mpr ⟨e ⟨y, hyf⟩, by simpa [ξ] using hyx⟩
    obtain ⟨χc, hχsub, hχsum, hχIcc, hχcpt⟩ :=
      exists_continuous_sum_one_of_isOpen_isCompact (fun j ↦ hU_open (ξ j)) hK_cpt hK_fin
    let χ : Fin N → C_c(X, ℝ) := fun j ↦ ⟨χc j, hχcpt j⟩
    have hχ_nonneg : ∀ j, (0 : C_c(X, ℝ)) ≤ χ j := fun j x ↦ (hχIcc j x).1
    have hf_decomp : f = ∑ j : Fin N, χ j * f := by
      ext x
      rw [coe_sum, Finset.sum_apply]
      by_cases hxK : x ∈ K
      · have hs1 : (∑ j : Fin N, χ j x) = 1 := by
          simpa [χ] using hχsum hxK
        calc f x = 1 * f x := (one_mul _).symm
          _ = (∑ j : Fin N, χ j x) * f x := by rw [hs1]
          _ = ∑ j : Fin N, (χ j * f) x := by simp [Finset.sum_mul, coe_mul]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hxK (Or.inl (Or.inl (Or.inl h)))
        simp [hfx, coe_mul]
    have hf'_decomp : f' = ∑ j : Fin N, χ j * f' := by
      ext x
      rw [coe_sum, Finset.sum_apply]
      by_cases hxK : x ∈ K
      · have hs1 : (∑ j : Fin N, χ j x) = 1 := by
          simpa [χ] using hχsum hxK
        calc f' x = 1 * f' x := (one_mul _).symm
          _ = (∑ j : Fin N, χ j x) * f' x := by rw [hs1]
          _ = ∑ j : Fin N, (χ j * f') x := by simp [Finset.sum_mul, coe_mul]
      · have hf'x : f' x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hxK (Or.inl (Or.inl (Or.inr h)))
        simp [hf'x, coe_mul]
    let ftilde : C_c(X, ℝ) := ∑ j : Fin N, f (ξ j) • χ j
    let f'tilde : C_c(X, ℝ) := ∑ j : Fin N, f' (ξ j) • χ j
    have hχ_sum_indep : ∀ φ : C_c(X, ℝ), tsupport (φ : X → ℝ) ⊆ K →
        q φ (∑ j : Fin N, χ j) = q φ η₀ := fun φ hφK ↦
      pairing_eqOn_one_indep hloc φ (∑ j : Fin N, χ j) η₀
        (fun x hx ↦ by simpa [coe_sum, χ] using hχsum (hφK hx))
        (fun x hx ↦ hη1 (hφK hx))
    have herr1 : |q f g - q ftilde g| ≤ ε₁ * q |g| η₀ := by
      have hdiff_eq : f - ftilde = ∑ j : Fin N, (χ j * f - f (ξ j) • χ j) := by
        conv_lhs => rw [hf_decomp]
        simp only [ftilde, ← Finset.sum_sub_distrib]
      have hsub_q : q f g - q ftilde g = q (f - ftilde) g := by
        simp only [map_sub, LinearMap.sub_apply]
      rw [hsub_q, hdiff_eq, map_sum, LinearMap.sum_apply]
      calc |∑ j : Fin N, q (χ j * f - f (ξ j) • χ j) g|
          ≤ ∑ j : Fin N, |q (χ j * f - f (ξ j) • χ j) g| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, q |χ j * f - f (ξ j) • χ j| |g| :=
            Finset.sum_le_sum fun j _ ↦ habs_q _ _
        _ ≤ ∑ j : Fin N, q (ε₁ • χ j) |g| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : |χ j * f - f (ξ j) • χ j| ≤ ε₁ • χ j := fun x ↦ by
              change |χ j x * f x - f (ξ j) * χ j x| ≤ ε₁ * χ j x
              have hfac : χ j x * f x - f (ξ j) * χ j x = χ j x * (f x - f (ξ j)) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (hχ_nonneg j x)]
              by_cases hx : x ∈ tsupport (χ j : X → ℝ)
              · have hxU : x ∈ U (ξ j) := hχsub j hx
                have hball : dist (f x) (f (ξ j)) < ε₁ := hxU.1
                rw [Real.dist_eq] at hball
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right hball.le (hχ_nonneg j x)
              · have h0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport hx
                rw [h0, zero_mul, mul_zero]
            have hsub0 : (0 : C_c(X, ℝ)) ≤ ε₁ • χ j - |χ j * f - f (ξ j) • χ j| :=
              sub_nonneg.mpr hle
            have hpos_diff := hpos (ε₁ • χ j - |χ j * f - f (ξ j) • χ j|) |g| hsub0 (abs_nonneg _)
            simp only [map_sub, LinearMap.sub_apply] at hpos_diff
            linarith
        _ = ε₁ * q (∑ j : Fin N, χ j) |g| := by
            simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              ← LinearMap.sum_apply, ← map_sum]
        _ = ε₁ * q |g| η₀ := by
            rw [hsymm (∑ j : Fin N, χ j) |g|, hχ_sum_indep |g|
              ((tsupport_abs_subset g).trans (subset_union_right.trans subset_union_left))]
    have herr2 : |q f' g' - q f'tilde g'| ≤ ε₁ * q |g'| η₀ := by
      have hdiff_eq : f' - f'tilde = ∑ j : Fin N, (χ j * f' - f' (ξ j) • χ j) := by
        conv_lhs => rw [hf'_decomp]
        simp only [f'tilde, ← Finset.sum_sub_distrib]
      have hsub_q : q f' g' - q f'tilde g' = q (f' - f'tilde) g' := by
        simp only [map_sub, LinearMap.sub_apply]
      rw [hsub_q, hdiff_eq, map_sum, LinearMap.sum_apply]
      calc |∑ j : Fin N, q (χ j * f' - f' (ξ j) • χ j) g'|
          ≤ ∑ j : Fin N, |q (χ j * f' - f' (ξ j) • χ j) g'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, q |χ j * f' - f' (ξ j) • χ j| |g'| :=
            Finset.sum_le_sum fun j _ ↦ habs_q _ _
        _ ≤ ∑ j : Fin N, q (ε₁ • χ j) |g'| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : |χ j * f' - f' (ξ j) • χ j| ≤ ε₁ • χ j := fun x ↦ by
              change |χ j x * f' x - f' (ξ j) * χ j x| ≤ ε₁ * χ j x
              have hfac : χ j x * f' x - f' (ξ j) * χ j x = χ j x * (f' x - f' (ξ j)) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (hχ_nonneg j x)]
              by_cases hx : x ∈ tsupport (χ j : X → ℝ)
              · have hxU : x ∈ U (ξ j) := hχsub j hx
                have hball : dist (f' x) (f' (ξ j)) < ε₁ := hxU.2
                rw [Real.dist_eq] at hball
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right hball.le (hχ_nonneg j x)
              · have h0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport hx
                rw [h0, zero_mul, mul_zero]
            have hsub0 : (0 : C_c(X, ℝ)) ≤ ε₁ • χ j - |χ j * f' - f' (ξ j) • χ j| :=
              sub_nonneg.mpr hle
            have hpos_diff :=
              hpos (ε₁ • χ j - |χ j * f' - f' (ξ j) • χ j|) |g'| hsub0 (abs_nonneg _)
            simp only [map_sub, LinearMap.sub_apply] at hpos_diff
            linarith
        _ = ε₁ * q (∑ j : Fin N, χ j) |g'| := by
            simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              ← LinearMap.sum_apply, ← map_sum]
        _ = ε₁ * q |g'| η₀ := by
            rw [hsymm (∑ j : Fin N, χ j) |g'|, hχ_sum_indep |g'|
              ((tsupport_abs_subset g').trans subset_union_right)]
    have hmain : q ftilde g - q f'tilde g' ≥ -ε₁ * Ival := by
      have hterm : ∀ j : Fin N,
          0 ≤ q (χ j) (f (ξ j) • g - f' (ξ j) • g' + ε₁ • (|g| + |g'|)) := fun j ↦ by
        refine hprod _ _ fun x ↦ ?_
        change 0 ≤ χ j x * (f (ξ j) * g x - f' (ξ j) * g' x + ε₁ * (|g x| + |g' x|))
        by_cases hx : x ∈ tsupport (χ j : X → ℝ)
        · have hxU : x ∈ U (ξ j) := hχsub j hx
          have hf_bd : |f x - f (ξ j)| < ε₁ := hxU.1
          have hf'_bd : |f' x - f' (ξ j)| < ε₁ := hxU.2
          have h1 : f x * g x - f (ξ j) * g x ≤ ε₁ * |g x| := by
            calc f x * g x - f (ξ j) * g x = (f x - f (ξ j)) * g x := by ring
              _ ≤ |f x - f (ξ j)| * |g x| := (le_abs_self _).trans (by rw [abs_mul])
              _ ≤ ε₁ * |g x| := mul_le_mul_of_nonneg_right hf_bd.le (abs_nonneg _)
          have h2 : f' (ξ j) * g' x - f' x * g' x ≤ ε₁ * |g' x| := by
            calc f' (ξ j) * g' x - f' x * g' x = -(f' x - f' (ξ j)) * g' x := by ring
              _ ≤ |f' x - f' (ξ j)| * |g' x| := (le_abs_self _).trans (by rw [abs_mul, abs_neg])
              _ ≤ ε₁ * |g' x| := mul_le_mul_of_nonneg_right hf'_bd.le (abs_nonneg _)
          have hfgx : f' x * g' x ≤ f x * g x := by
            simpa [coe_mul, Pi.mul_apply] using hfg x
          exact mul_nonneg (hχ_nonneg j x) (by linarith)
        · have h0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [h0, zero_mul]
      have hsum_nn : 0 ≤ ∑ j : Fin N,
          q (χ j) (f (ξ j) • g - f' (ξ j) • g' + ε₁ • (|g| + |g'|)) :=
        Finset.sum_nonneg fun j _ ↦ hterm j
      have hid_sum : ∑ j : Fin N, q (χ j) (f (ξ j) • g - f' (ξ j) • g' + ε₁ • (|g| + |g'|)) =
          q ftilde g - q f'tilde g' + ε₁ * q (∑ j : Fin N, χ j) (|g| + |g'|) := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul, ftilde, f'tilde, map_sum,
          LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hI_sum : q (∑ j : Fin N, χ j) (|g| + |g'|) = Ival := by
        rw [hsymm (∑ j : Fin N, χ j) (|g| + |g'|)]
        refine hχ_sum_indep (|g| + |g'|) ?_
        refine (tsupport_add (|g| : X → ℝ) |g'|).trans (union_subset ?_ ?_)
        · exact (tsupport_abs_subset g).trans (subset_union_right.trans subset_union_left)
        · exact (tsupport_abs_subset g').trans subset_union_right
      rw [hid_sum, hI_sum] at hsum_nn
      linarith
    have hI_split : Ival = q |g| η₀ + q |g'| η₀ := by
      simp only [Ival, map_add, LinearMap.add_apply]
    have hεI : ε₁ * Ival = ε₁ * q |g| η₀ + ε₁ * q |g'| η₀ := by rw [hI_split, mul_add]
    have he1 := (abs_le.mp herr1).1
    have he2 := (abs_le.mp herr2).2
    have hbound : q f' g' - q f g ≤ 2 * ε₁ * Ival := by linarith
    have h2ε₁ : 2 * ε₁ * Ival ≤ ε := by
      dsimp only [ε₁]
      have hden : (0 : ℝ) < Ival + 1 := by linarith
      calc 2 * (ε / (2 * (Ival + 1))) * Ival = ε * (Ival / (Ival + 1)) := by
            field_simp [hden.ne']
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    linarith

private lemma orderMono_implies_regularMeasure
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f)
    (hord : ∀ f f' g g' : C_c(X, ℝ), f' * g' ≤ f * g → q f' g' ≤ q f g)
    [MeasurableSpace X] [BorelSpace X] :
    ∃! μ : Measure X, μ.Regular ∧ ∀ f : C_c(X, ℝ), q f f = ∫ x, f x ^ 2 ∂μ := by
  have hindep : ∀ φ χ₁ χ₂ : C_c(X, ℝ),
      EqOn χ₁ 1 (tsupport (φ : X → ℝ)) → EqOn χ₂ 1 (tsupport (φ : X → ℝ)) →
      q χ₁ φ = q χ₂ φ := fun φ χ₁ χ₂ h1 h2 ↦ by
    have heq : χ₁ * φ = χ₂ * φ := by
      ext x
      simp only [coe_mul, Pi.mul_apply]
      by_cases hx : x ∈ tsupport (φ : X → ℝ)
      · rw [h1 hx, h2 hx, Pi.one_apply]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
    exact le_antisymm (hord χ₂ χ₁ φ φ (le_of_eq heq)) (hord χ₁ χ₂ φ φ (le_of_eq heq.symm))
  let χOf (φ : C_c(X, ℝ)) : C_c(X, ℝ) := (exists_cutoff_cc φ).choose
  have hχOf_eq : ∀ φ : C_c(X, ℝ), EqOn (χOf φ) 1 (tsupport (φ : X → ℝ)) :=
    fun φ ↦ (exists_cutoff_cc φ).choose_spec.1
  have hχOf_nn : ∀ φ : C_c(X, ℝ), (0 : C_c(X, ℝ)) ≤ χOf φ :=
    fun φ x ↦ ((exists_cutoff_cc φ).choose_spec.2 x).1
  let I : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun φ ↦ q (χOf φ) φ
        map_add' := fun φ₁ φ₂ ↦ by
          obtain ⟨χc, hχc1, hχccpt, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
            (φ₁.hasCompactSupport.union φ₂.hasCompactSupport) isOpen_univ (subset_univ _)
          let χ : C_c(X, ℝ) := ⟨χc, hχccpt⟩
          have h1 : EqOn χ 1 (tsupport (φ₁ : X → ℝ)) := fun x hx ↦ hχc1 (Or.inl hx)
          have h2 : EqOn χ 1 (tsupport (φ₂ : X → ℝ)) := fun x hx ↦ hχc1 (Or.inr hx)
          have h12 : EqOn χ 1 (tsupport ((φ₁ + φ₂ : C_c(X, ℝ)) : X → ℝ)) := fun x hx ↦
            hχc1 (tsupport_add (φ₁ : X → ℝ) φ₂ hx)
          rw [hindep (φ₁ + φ₂) (χOf (φ₁ + φ₂)) χ (hχOf_eq _) h12,
            hindep φ₁ (χOf φ₁) χ (hχOf_eq _) h1,
            hindep φ₂ (χOf φ₂) χ (hχOf_eq _) h2, map_add]
        map_smul' := fun c φ ↦ by
          have hc : EqOn (χOf φ) 1 (tsupport ((c • φ : C_c(X, ℝ)) : X → ℝ)) := fun x hx ↦
            hχOf_eq φ (tsupport_smul_cc_subset c φ hx)
          rw [hindep (c • φ) (χOf (c • φ)) (χOf φ) (hχOf_eq _) hc, map_smul, RingHom.id_apply] }
      fun φ hφ ↦ by
        have hmul0 : (0 : C_c(X, ℝ)) * 0 ≤ χOf φ * φ := fun x ↦ by
          change (0 : ℝ) * 0 ≤ χOf φ x * φ x
          rw [mul_zero]
          exact mul_nonneg (hχOf_nn φ x) (hφ x)
        have hq := hord (χOf φ) 0 φ 0 hmul0
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, LinearMap.zero_apply] using hq
  let μ : Measure X := RealRMK.rieszMeasure I
  have hI_val : ∀ (φ χ : C_c(X, ℝ)), EqOn χ 1 (tsupport (φ : X → ℝ)) → I φ = q χ φ :=
    fun φ χ hχ ↦ hindep φ (χOf φ) χ (hχOf_eq φ) hχ
  have hbilin : ∀ f g : C_c(X, ℝ), q f g = ∫ x, f x * g x ∂μ := fun f g ↦ by
    obtain ⟨χc, hχc1, hχccpt, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (f.hasCompactSupport.union g.hasCompactSupport) isOpen_univ (subset_univ _)
    let χ : C_c(X, ℝ) := ⟨χc, hχccpt⟩
    have hmul_eq : f * g = χ * (f * g) := by
      ext x
      simp only [coe_mul, Pi.mul_apply]
      by_cases hx : x ∈ tsupport (f : X → ℝ)
      · have hχx : χ x = 1 := hχc1 (Or.inl hx)
        rw [hχx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
    have h1 : EqOn χ 1 (tsupport ((f * g : C_c(X, ℝ)) : X → ℝ)) := fun x hx ↦ by
      have hx' : x ∈ tsupport (f : X → ℝ) :=
        tsupport_mul_subset_left (f := (f : X → ℝ)) (g := (g : X → ℝ)) hx
      exact hχc1 (Or.inl hx')
    have hq_eq : q f g = q χ (f * g) :=
      le_antisymm (hord χ f (f * g) g (by rw [← hmul_eq]))
        (hord f χ g (f * g) (by rw [← hmul_eq]))
    rw [hq_eq, ← hI_val (f * g) χ h1, ← RealRMK.integral_rieszMeasure I (f * g)]
    rfl
  refine ⟨μ, ⟨inferInstance, fun f ↦ by simpa only [sq] using hbilin f f⟩, ?_⟩
  rintro ν ⟨hν_reg, hν_sq⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨χ, hχ1, -⟩ := exists_cutoff_cc φ
  have hbilin_ν := bilin_eq_integral_of_sq_eq hsymm hν_sq
  have hmul_φ : ∀ x : X, φ x = χ x * φ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : X → ℝ)
    · rw [hχ1 hx, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  calc ∫ x, φ x ∂ν = ∫ x, χ x * φ x ∂ν := integral_congr_ae (ae_of_all _ hmul_φ)
    _ = q χ φ := (hbilin_ν χ φ).symm
    _ = ∫ x, χ x * φ x ∂μ := hbilin χ φ
    _ = ∫ x, φ x ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ (hmul_φ x).symm)

/-- **Theorem A.2 (Five-way characterization of Radon-measure-representable forms on `C_c(X, ℝ)`)**:
for a symmetric nonnegative bilinear form `q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ` on a locally
compact Hausdorff space `X`, the following five assertions are equivalent:
1. `q` is positive and local;
2. `0 ≤ f * g → 0 ≤ q f g` for all `f, g : C_c(X, ℝ)`;
3. `f' * g' ≤ f * g → q f' g' ≤ q f g` for all `f, f', g, g' : C_c(X, ℝ)`;
4. `q` is monotone (`|f| ≤ |g| → q f f ≤ q g g`);
5. there exists a unique `Regular` Borel measure `μ` on `X` such that `q f f = ∫ x, f x ^ 2 ∂μ`
   for all `f : C_c(X, ℝ)`. -/
theorem tfae_positive_local_monotone_measure [MeasurableSpace X] [BorelSpace X]
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f) :
    List.TFAE
      [ IsPositiveBilin q ∧ IsLocalBilin q,
        ∀ f g : C_c(X, ℝ), 0 ≤ f * g → 0 ≤ q f g,
        ∀ f f' g g' : C_c(X, ℝ), f' * g' ≤ f * g → q f' g' ≤ q f g,
        IsMonotoneBilin q,
        ∃! μ : Measure X, μ.Regular ∧ ∀ f : C_c(X, ℝ), q f f = ∫ x, f x ^ 2 ∂μ ] := by
  tfae_have 1 ↔ 4 := isPositiveBilin_and_isLocalBilin_iff_isMonotoneBilin hsymm
  tfae_have 4 ↔ 2 := isMonotoneBilin_iff_prod_nonneg hsymm
  tfae_have 1 → 3 := fun ⟨hpos, hloc⟩ ↦ orderMono_of_isPositiveBilin_isLocalBilin hsymm hpos hloc
  tfae_have 3 → 5 := fun hord ↦ orderMono_implies_regularMeasure hsymm hord
  tfae_have 5 → 1 := by
    rintro ⟨μ, ⟨_, hμ⟩, -⟩
    have hbilin := bilin_eq_integral_of_sq_eq hsymm hμ
    refine ⟨fun f g hf hg ↦ ?_, fun f g hfg ↦ ?_⟩
    · rw [hbilin]
      exact integral_nonneg fun x ↦ mul_nonneg (hf x) (hg x)
    · rw [hbilin]
      have h0 : ∀ x : X, f x * g x = 0 := fun x ↦ by
        simpa [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using DFunLike.congr_fun hfg x
      simp [h0]
  tfae_finish

/-- **Theorem A.2 (Direct measure representation)**: every positive and local symmetric bilinear
form `q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ` is represented by a unique `Regular` Borel measure
`μ` via `q f g = ∫ x, f x * g x ∂μ`. -/
theorem existsUnique_regularMeasure_of_isPositiveBilin_isLocalBilin
    [MeasurableSpace X] [BorelSpace X]
    {q : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ} (hsymm : ∀ f g, q f g = q g f)
    (hpos : IsPositiveBilin q) (hloc : IsLocalBilin q) :
    ∃! μ : Measure X, μ.Regular ∧ ∀ f g : C_c(X, ℝ), q f g = ∫ x, f x * g x ∂μ := by
  have hord := orderMono_of_isPositiveBilin_isLocalBilin hsymm hpos hloc
  obtain ⟨μ, ⟨hμ_reg, hμ_sq⟩, hμ_uniq⟩ := orderMono_implies_regularMeasure hsymm hord
  refine ⟨μ, ⟨hμ_reg, bilin_eq_integral_of_sq_eq hsymm hμ_sq⟩, ?_⟩
  rintro ν ⟨hν_reg, hν_bil⟩
  exact hμ_uniq ν ⟨hν_reg, fun f ↦ by simpa only [sq] using hν_bil f f⟩

/-- **Corollary A.3 (Measure representation on a uniformly dense sublattice)**: every positive and
local symmetric bilinear form `q` on a uniformly dense sublattice `D ≤ C_c(X, ℝ)` admits a unique
`Regular` Borel measure `μ` on `X` such that `q f f = ∫ x, f x ^ 2 ∂μ` (and
`q f g = ∫ x, f x * g x ∂μ`) for all `f, g ∈ D`. -/
theorem existsUnique_regularMeasure_of_isPositiveOn_isLocalOn
    [MeasurableSpace X] [BorelSpace X] {D : Submodule ℝ C_c(X, ℝ)}
    {q : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hsymm : ∀ f g : D, q f g = q g f)
    (hpos : IsPositiveOn q) (hloc : IsLocalOn q)
    (hlat : IsSublattice D) (hdense : IsUniformlyDense D) :
    ∃! μ : Measure X, μ.Regular ∧ ∀ f g : D, q f g = ∫ x, f.1 x * g.1 x ∂μ := by
  let qbar := extensionOfDenseSublattice q hsymm hpos hlat hdense
  have hbar_symm : ∀ f g, qbar f g = qbar g f :=
    extensionOfDenseSublattice_symm hsymm hpos hlat hdense
  have hbar_pos : IsPositiveBilin qbar :=
    isPositiveBilin_extensionOfDenseSublattice hsymm hpos hlat hdense
  have hbar_loc : IsLocalBilin qbar :=
    isLocalBilin_extensionOfDenseSublattice hsymm hpos hloc hlat hdense
  obtain ⟨μ, ⟨hμ_reg, hμ_bil⟩, hμ_uniq⟩ :=
    existsUnique_regularMeasure_of_isPositiveBilin_isLocalBilin hbar_symm hbar_pos hbar_loc
  refine ⟨μ, ⟨hμ_reg, fun f g ↦ ?_⟩, ?_⟩
  · rw [← extensionOfDenseSublattice_coe hsymm hpos hlat hdense f g]
    exact hμ_bil f.1 g.1
  · rintro ν ⟨hν_reg, hν_bil⟩
    let qν : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun a ↦
          { toFun := fun b ↦ ∫ x, a x * b x ∂ν
            map_add' := fun b₁ b₂ ↦ by
              have h1 : Integrable (fun x ↦ a x * b₁ x) ν :=
                (a * b₁).continuous.integrable_of_hasCompactSupport (a * b₁).hasCompactSupport
              have h2 : Integrable (fun x ↦ a x * b₂ x) ν :=
                (a * b₂).continuous.integrable_of_hasCompactSupport (a * b₂).hasCompactSupport
              simp_rw [coe_add, Pi.add_apply, mul_add]
              exact integral_add h1 h2
            map_smul' := fun c b ↦ by
              have hfun : (fun x ↦ a x * (c • b) x) = fun x ↦ c * (a x * b x) := by
                ext x; simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring
              change ∫ x, a x * (c • b) x ∂ν = c * ∫ x, a x * b x ∂ν
              rw [hfun, integral_const_mul] }
        map_add' := fun a₁ a₂ ↦ by
          ext b
          have h1 : Integrable (fun x ↦ a₁ x * b x) ν :=
            (a₁ * b).continuous.integrable_of_hasCompactSupport (a₁ * b).hasCompactSupport
          have h2 : Integrable (fun x ↦ a₂ x * b x) ν :=
            (a₂ * b).continuous.integrable_of_hasCompactSupport (a₂ * b).hasCompactSupport
          simp_rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, coe_add, Pi.add_apply,
            add_mul]
          exact integral_add h1 h2
        map_smul' := fun c a ↦ by
          ext b
          have hfun : (fun x ↦ (c • a) x * b x) = fun x ↦ c * (a x * b x) := by
            ext x; simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring
          change ∫ x, (c • a) x * b x ∂ν = c * ∫ x, a x * b x ∂ν
          rw [hfun, integral_const_mul] }
    have hqν_symm : ∀ a b, qν a b = qν b a := fun a b ↦
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hqν_pos : IsPositiveBilin qν := fun a b ha hb ↦
      integral_nonneg fun x ↦ mul_nonneg (ha x) (hb x)
    have hqν_eq : qν = qbar :=
      eq_extensionOfDenseSublattice_of_isPositiveBilin hsymm hpos hlat hdense
        hqν_symm hqν_pos fun f g ↦ (hν_bil f g).symm
    refine hμ_uniq ν ⟨hν_reg, fun a b ↦ ?_⟩
    exact (DFunLike.congr_fun (DFunLike.congr_fun hqν_eq a) b).symm

end RepresentationTheorem

/-! ### Section 4: Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Dirac point-mass bilinear form `(f, g) ↦ f 0 * g 0` on `C_c(ℝ, ℝ)`. -/
def diracBilin : C_c(ℝ, ℝ) →ₗ[ℝ] C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g ↦ f 0 * g 0)
    (fun _ _ _ ↦ by simp only [coe_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [coe_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

lemma diracBilin_def (f g : C_c(ℝ, ℝ)) : diracBilin f g = f 0 * g 0 := rfl

@[simp, grind =] lemma diracBilin_apply (f g : C_c(ℝ, ℝ)) : diracBilin f g = f 0 * g 0 := rfl

/-- Positive witness: `diracBilin` is positive, local, monotone, and represented by
`Measure.dirac 0`. -/
theorem diracBilin_isPositive_isLocal_and_measure :
    IsPositiveBilin diracBilin ∧ IsLocalBilin diracBilin ∧ IsMonotoneBilin diracBilin ∧
      ∀ f g : C_c(ℝ, ℝ), diracBilin f g = ∫ x, f x * g x ∂(Measure.dirac (0 : ℝ)) := by
  refine ⟨fun f g hf hg ↦ mul_nonneg (hf 0) (hg 0), fun f g hfg ↦ ?_, fun f g hfg ↦ ?_,
    fun f g ↦ ?_⟩
  · have h0 := DFunLike.congr_fun hfg 0
    simpa [diracBilin_apply] using h0
  · have h0 := hfg 0
    change |f 0| ≤ |g 0| at h0
    simp only [diracBilin_apply]
    nlinarith [sq_abs (f 0), sq_abs (g 0), abs_nonneg (f 0), abs_nonneg (g 0)]
  · rw [integral_dirac, diracBilin_apply]

/-- Nonlocal rank-one pair form `(f, g) ↦ (f 0 + f 1) * (g 0 + g 1)` on `C_c(ℝ, ℝ)`. -/
def nonlocalPairBilin : C_c(ℝ, ℝ) →ₗ[ℝ] C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g ↦ (f 0 + f 1) * (g 0 + g 1))
    (fun _ _ _ ↦ by simp only [coe_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [coe_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

lemma nonlocalPairBilin_def (f g : C_c(ℝ, ℝ)) :
    nonlocalPairBilin f g = (f 0 + f 1) * (g 0 + g 1) := rfl

@[simp, grind =] lemma nonlocalPairBilin_apply (f g : C_c(ℝ, ℝ)) :
    nonlocalPairBilin f g = (f 0 + f 1) * (g 0 + g 1) := rfl

/-- Negative/sharpness witness: `nonlocalPairBilin` is symmetric, nonnegative, and positive, yet
fails locality, fails monotonicity, and admits no representing Borel measure on `ℝ`. -/
theorem nonlocalPairBilin_positive_not_local_not_measure :
    IsPositiveBilin nonlocalPairBilin ∧ ¬ IsLocalBilin nonlocalPairBilin ∧
      ¬ IsMonotoneBilin nonlocalPairBilin ∧
      ¬ ∃ μ : Measure ℝ, ∀ f g : C_c(ℝ, ℝ), nonlocalPairBilin f g = ∫ x, f x * g x ∂μ := by
  have hpos : IsPositiveBilin nonlocalPairBilin := fun f g hf hg ↦
    mul_nonneg (add_nonneg (hf 0) (hf 1)) (add_nonneg (hg 0) (hg 1))
  obtain ⟨u₀c, hu₀_eq, hu₀_cpt, hu₀_supp, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := (0 : ℝ)))
      isOpen_Ioo (Set.singleton_subset_iff.mpr (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2)))
  obtain ⟨u₁c, hu₁_eq, hu₁_cpt, hu₁_supp, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := (1 : ℝ)))
      isOpen_Ioo (Set.singleton_subset_iff.mpr (by norm_num : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2)))
  let u₀ : C_c(ℝ, ℝ) := ⟨u₀c, hu₀_cpt⟩
  let u₁ : C_c(ℝ, ℝ) := ⟨u₁c, hu₁_cpt⟩
  have hu₀0 : u₀ 0 = 1 := hu₀_eq (Set.mem_singleton 0)
  have hu₁1 : u₁ 1 = 1 := hu₁_eq (Set.mem_singleton 1)
  have hu₀1 : u₀ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have := hu₀_supp h; norm_num at this
  have hu₁0 : u₁ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have := hu₁_supp h; norm_num at this
  have hdisj : u₀ * u₁ = 0 := by
    ext x
    simp only [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ tsupport (u₀ : ℝ → ℝ)
    · have hx1 : x < 1 / 2 := (hu₀_supp hx).2
      have hnot : x ∉ tsupport (u₁ : ℝ → ℝ) := fun h ↦ by linarith [(hu₁_supp h).1]
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hval : nonlocalPairBilin u₀ u₁ = 1 := by
    rw [nonlocalPairBilin_apply, hu₀0, hu₀1, hu₁0, hu₁1]; norm_num
  have hnot_loc : ¬ IsLocalBilin nonlocalPairBilin := fun hloc ↦ by
    have hz := hloc u₀ u₁ hdisj
    linarith
  have hnot_mon : ¬ IsMonotoneBilin nonlocalPairBilin := fun hmon ↦ hnot_loc <|
    ((isPositiveBilin_and_isLocalBilin_iff_isMonotoneBilin
      (fun f g ↦ by simp [nonlocalPairBilin_apply, mul_comm])).mpr hmon).2
  have hnot_meas :
      ¬ ∃ μ : Measure ℝ, ∀ f g : C_c(ℝ, ℝ), nonlocalPairBilin f g = ∫ x, f x * g x ∂μ := by
    rintro ⟨μ, hμ⟩
    have hz := hμ u₀ u₁
    have h0 : ∀ x : ℝ, u₀ x * u₁ x = 0 := fun x ↦ by
      simpa [coe_mul, Pi.mul_apply, coe_zero, Pi.zero_apply] using DFunLike.congr_fun hdisj x
    simp only [h0, integral_zero, hval] at hz
    norm_num at hz
  exact ⟨hpos, hnot_loc, hnot_mon, hnot_meas⟩

end Witnesses

end CompactlySupportedContinuousMap

