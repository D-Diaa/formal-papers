/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.Quadrature.Chebyshev.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.NumericalAnalysis.Quadrature.Chebyshev.IndexTheorem
import PaperLib.Topology.BorsukUlam.InvarianceDomain

/-!
# Principal Representations, Uniqueness, and Existence of GGQ and GGLQ

Lower bounds on weighted node index and distinct node cardinality, automatic strict positivity and
uniqueness of minimal-node exact quadrature rules, existence of generalized Gauss (`n`-node open)
and generalized Gauss--Lobatto (`(n + 1)`-node closed) quadrature rules via Brouwer's Invariance of
Domain, canonical node/weight selectors, and `[0, 1]` midpoint/trapezoidal and sharpness examples.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Quadrature.ggqMomentMap`, `PaperLib.Quadrature.gglqMomentMap`: global continuous
  moment maps on `EuclideanSpace ℝ (Fin (2 * n))` for `n`-point open (GGQ) and `(n + 1)`-point
  closed (GGLQ) quadrature configurations.
* `PaperLib.Quadrature.ggqNodes`, `PaperLib.Quadrature.ggqWeights`: canonical `n`-point open
  Generalized Gauss Quadrature nodes and weights.
* `PaperLib.Quadrature.gglqNodes`, `PaperLib.Quadrature.gglqWeights`: canonical `(n + 1)`-point
  closed Generalized Gauss--Lobatto Quadrature nodes and weights.

## Main results

* `PaperLib.Quadrature.nodeIndex_ge_of_weightedExactOn`, `PaperLib.Quadrature.ggq_card_le`,
  `PaperLib.Quadrature.gglq_card_le`: lower bounds on node index and distinct node count for
  exact quadrature rules on even-dimensional Chebyshev systems.
* `PaperLib.Quadrature.ggq_open_pos_of_exact`, `PaperLib.Quadrature.gglq_pos_of_exact`,
  `PaperLib.Quadrature.ggq_unique_of_exact`, `PaperLib.Quadrature.gglq_unique_of_exact`:
  automatic strict positivity (and openness for GGQ) and uniqueness of minimal exact rules.
* `PaperLib.Quadrature.existsUnique_ggq`, `PaperLib.Quadrature.existsUnique_gglq`: global
  existence and uniqueness of GGQ and GGLQ rules via Brouwer's Invariance of Domain, with
  `ggq_spec` / `ggq_eq` and `gglq_spec` / `gglq_eq` selector characterizations.
* `PaperLib.Quadrature.isChebyshevSystemOn_const_id`,
  `PaperLib.Quadrature.intervalIntegrable_const_id`, `PaperLib.Quadrature.ggqNodes_const_id_unit`,
  `PaperLib.Quadrature.ggqWeights_const_id_unit`, `PaperLib.Quadrature.gglqNodes_const_id_unit`,
  `PaperLib.Quadrature.gglqWeights_const_id_unit`,
  `PaperLib.Quadrature.not_exists_isWeightedExactOn_zero_const_id`,
  `PaperLib.Quadrature.not_exists_isClosedNodes_isWeightedExactOn_one_const_id`: `[0, 1]` midpoint
  GGQ and trapezoidal GGLQ identifications and minimal-node sharpness bounds.

## References

* H. Braß and K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs **178**,
  American Mathematical Society, 2011, `doi:10.1090/surv/178`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
* S. Karlin and W. J. Studden, *Tchebycheff Systems: With Applications in Analysis and
  Statistics*, Interscience, New York, 1966.
* J. Ma, V. Rokhlin, and S. Wandzura, *Generalized Gaussian Quadrature Rules for Systems of
  Arbitrary Functions*, SIAM J. Numer. Anal. **33** (1996), no. 3, 971--996,
  `doi:10.1137/0733048`.
* N. Yarvin and V. Rokhlin, *Generalized Gaussian Quadratures and Singular Value Decompositions of
  Integral Operators*, SIAM J. Sci. Comput. **20** (1998), no. 2, 699--718,
  `doi:10.1137/s1064827596310779`.

## Tags

Gaussian quadrature, Gauss-Lobatto quadrature, Chebyshev system, principal representation
-/

public section

namespace PaperLib.Quadrature

open Filter MeasureTheory _root_.Quadrature Set
open scoped Matrix Topology

/-! ### Lower Bounds, Automatic Positivity, and Uniqueness -/

section PositivityUniqueness

private lemma weightedMomentVec_eq_sum_of_exact {a b : ℝ} {m k : ℕ} {g : Fin m → ℝ → ℝ}
    {ω : ℝ → ℝ} {x w : Fin k → ℝ}
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    weightedMomentVec g ω a b = ∑ i : Fin k, w i • momentCurve g (x i) := by
  ext j
  simpa [weightedMomentVec_apply, Finset.sum_apply, momentCurve_apply, mul_comm] using
    (hexact.apply (Submodule.subset_span (Set.mem_range_self j))).symm

/-- Any quadrature rule on `[a, b]` exact for a `2n`-element Chebyshev system has weighted node
index at least `2n`. -/
theorem nodeIndex_ge_of_weightedExactOn {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {k : ℕ} {x w : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    2 * n ≤ nodeIndex a b (Finset.univ.image x) := by
  classical
  by_contra hlt
  push Not at hlt
  have hT : ((Finset.univ.image x : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hx i
  have hnot := notMem_interior_momentCone_of_nodeIndex_le hn hab hg hT (by omega)
    (w := w) fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [← weightedMomentVec_eq_sum_of_exact hexact] at hnot
  exact hnot (weightedMomentVec_mem_interior_momentCone hab hg hω hint)

/-- **GGQ node-count lower bound**: every exact rule on `[a, b]` for a `2n`-element Chebyshev
system uses at least `n` distinct nodes. -/
theorem ggq_card_le {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {k : ℕ} {x w : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    n ≤ (Finset.univ.image x).card := by
  have h1 := nodeIndex_ge_of_weightedExactOn hn hab hg hω hint hx hexact
  have h2 := nodeIndex_le_two_mul_card a b (Finset.univ.image x)
  omega

/-- **GGLQ node-count lower bound**: every closed exact rule on `[a, b]` for a `2n`-element
Chebyshev system uses at least `n + 1` distinct nodes. -/
theorem gglq_card_le {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {k : ℕ} {x w : Fin k → ℝ} (hx : IsClosedNodes a b x)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    n + 1 ≤ (Finset.univ.image x).card := by
  have h1 := nodeIndex_ge_of_weightedExactOn hn hab hg hω hint hx.mem_Icc hexact
  have hT : ((Finset.univ.image x : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hx.mem_Icc i
  have ha : a ∈ Finset.univ.image x :=
    Finset.mem_image.mpr ⟨⟨0, hx.pos⟩, Finset.mem_univ _, hx.left_eq⟩
  have hb : b ∈ Finset.univ.image x :=
    Finset.mem_image.mpr ⟨⟨k - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩, Finset.mem_univ _,
      hx.right_eq⟩
  have hclosed := nodeIndex_closed_eq hab hT ha hb
  omega

private lemma pos_weight_at_node_of_nodeIndex_erase_le {a b : ℝ} {n r : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {x w : Fin r → ℝ} (hx_inj : Function.Injective x) (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w)
    (k : Fin r) (hidx : nodeIndex a b ((Finset.univ.image x).erase (x k)) ≤ 2 * n - 1) :
    0 < w k := by
  classical
  let S : Finset ℝ := (Finset.univ.image x).erase (x k)
  have hS_Icc : (S : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    obtain ⟨_, hz_im⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hz)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
    exact hxIcc i
  obtain ⟨c, hc_ne, hc_nonneg, hc_zero⟩ :=
    hg.exists_nonneg_vanishing_of_nodeIndex_le hn hab hS_Icc hidx
  let f : ℝ → ℝ := fun t ↦ ∑ j, c j * g j t
  have hf_mem : f ∈ Submodule.span ℝ (Set.range g) := by
    have hf_eq : f = ∑ j : Fin (2 * n), c j • g j := by
      ext t
      simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hg.continuousOn j)
  have hf_pos : ∃ t₀ ∈ Set.Icc a b, f t₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp (hg.linearIndependentOn hab) c
      (by ext t; simpa [f, Finset.sum_apply, smul_eq_mul] using h0 t.1 t.2)))
  have hint_f : IntervalIntegrable (fun t ↦ f t * ω t) volume a b := by
    have heq : (fun t ↦ f t * ω t) = ∑ j, c j • fun t ↦ g j t * ω t := by
      ext t
      simp only [f, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint j).smul (c j)
  have hint_pos := integral_mul_pos_of_continuousOn_nonneg hab hf_cont hc_nonneg hf_pos hω hint_f
  have hsum_eq : ∑ i : Fin r, w i * f (x i) = w k * f (x k) := by
    refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    have hfi : f (x i) = 0 := hc_zero (x i) (Finset.mem_erase.mpr
      ⟨fun heq ↦ hik (hx_inj heq), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [hfi, mul_zero]
  have hprod_pos : 0 < w k * f (x k) := by
    rw [← hsum_eq, hexact.apply hf_mem]
    exact hint_pos
  have hfk_pos : 0 < f (x k) := lt_of_le_of_ne (hc_nonneg (x k) (hxIcc k))
    (fun h ↦ by rw [← h, mul_zero] at hprod_pos; exact lt_irrefl _ hprod_pos)
  exact pos_of_mul_pos_left hprod_pos hfk_pos.le

/-- **Automatic openness and strict positivity of GGQ**: every `n`-node exact rule on `[a, b]`
for a `2n`-element Chebyshev system automatically has open nodes `IsOpenNodes a b x` and
strictly positive weights `∀ k, 0 < w k`. -/
theorem ggq_open_pos_of_exact {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {x w : Fin n → ℝ} (hx : StrictMono x) (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    IsOpenNodes a b x ∧ ∀ k, 0 < w k := by
  classical
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by
    have hcard : ((Finset.univ.image x).erase (x k)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
    have h2 := nodeIndex_le_two_mul_card a b ((Finset.univ.image x).erase (x k))
    exact pos_weight_at_node_of_nodeIndex_erase_le hn hab hg hω hint hx.injective hxIcc
      hexact k (by omega)
  have hge := nodeIndex_ge_of_weightedExactOn hn hab hg hω hint hxIcc hexact
  have hcard_im : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
  have hno_end : ¬ (a ∈ Finset.univ.image x ∨ b ∈ Finset.univ.image x) := fun hend ↦ by
    have := nodeIndex_le_two_mul_sub_one_of_mem_endpoint hab hcard_im.le hend
    omega
  refine ⟨isOpenNodes_iff.mpr ⟨hx, fun k ↦ ?_⟩, hw_pos⟩
  have hxk := hxIcc k
  refine ⟨lt_of_le_of_ne hxk.1 fun h ↦ ?_, lt_of_le_of_ne hxk.2 fun h ↦ ?_⟩
  · exact hno_end (Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩))
  · exact hno_end (Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩))

/-- **Automatic strict positivity of GGLQ**: every `(n + 1)`-node closed exact rule on `[a, b]`
for a `2n`-element Chebyshev system automatically has strictly positive weights `∀ k, 0 < w k`. -/
theorem gglq_pos_of_exact {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {x w : Fin (n + 1) → ℝ} (hx : IsClosedNodes a b x)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    ∀ k, 0 < w k := fun k ↦ by
  classical
  let S := (Finset.univ.image x).erase (x k)
  have hS_card : S.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
    omega
  have ha_or_hb : a ∈ S ∨ b ∈ S := by
    by_cases hk0 : k = ⟨0, hx.pos⟩
    · have hmem_b : b ∈ Finset.univ.image x :=
        Finset.mem_image.mpr
          ⟨⟨n, Nat.sub_lt hx.pos Nat.zero_lt_one⟩, Finset.mem_univ _, hx.right_eq⟩
      refine Or.inr (Finset.mem_erase.mpr ⟨?_, hmem_b⟩)
      rw [hk0, hx.left_eq]
      exact hab.ne'
    · have hmem_a : a ∈ Finset.univ.image x :=
        Finset.mem_image.mpr ⟨⟨0, hx.pos⟩, Finset.mem_univ _, hx.left_eq⟩
      refine Or.inl (Finset.mem_erase.mpr ⟨?_, hmem_a⟩)
      exact fun h ↦ hk0 (hx.injective (h.symm.trans hx.left_eq.symm))
  exact pos_weight_at_node_of_nodeIndex_erase_le hn hab hg hω hint hx.injective hx.mem_Icc hexact k
    (nodeIndex_le_two_mul_sub_one_of_mem_endpoint hab hS_card.le ha_or_hb)

private lemma sum_extend_eq {r m : ℕ} {s : Fin m ↪o ℝ} {x w : Fin r → ℝ} (hx : StrictMono x)
    (hsub : ∀ i, x i ∈ Set.range s) (f : ℝ → ℝ) :
    ∑ k : Fin m, (if hz : ∃ i, x i = s k then w (Classical.choose hz) else 0) * f (s k) =
      ∑ i : Fin r, w i * f (x i) := by
  classical
  let φ : Fin r → Fin m := fun i ↦ Classical.choose (hsub i)
  have hφ_eq : ∀ i, s (φ i) = x i := fun i ↦ Classical.choose_spec (hsub i)
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ hx.injective <| by
    rw [← hφ_eq i₁, ← hφ_eq i₂, h]
  refine (Fintype.sum_of_injective φ hφ_inj (fun i ↦ w i * f (x i))
    (fun k ↦ (if hz : ∃ i, x i = s k then w (Classical.choose hz) else 0) * f (s k))
    (fun k hk ↦ ?_) (fun i ↦ ?_)).symm
  · have hno : ¬ ∃ i, x i = s k := fun ⟨i, hi⟩ ↦ hk ⟨i, s.injective (hi.symm ▸ hφ_eq i)⟩
    simp only [hno, ↓reduceDIte, zero_mul]
  · have hex : ∃ j, x j = s (φ i) := ⟨i, (hφ_eq i).symm⟩
    have hdite : (if hz : ∃ j, x j = s (φ i) then w (Classical.choose hz) else 0) =
        w (Classical.choose hex) := by simp only [hex, ↓reduceDIte]
    rw [hdite, hx.injective ((Classical.choose_spec hex).trans (hφ_eq i)), hφ_eq i]

private lemma eq_of_sum_eq_of_pos_of_card_union_le {a b : ℝ} {n r : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {x w y v : Fin r → ℝ} (hx : StrictMono x) (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    (hy : StrictMono y) (hyIcc : ∀ i, y i ∈ Set.Icc a b)
    (hw : ∀ i, 0 < w i)
    (hcard : ((Finset.univ.image x) ∪ (Finset.univ.image y)).card ≤ 2 * n)
    (hsum : ∀ j, ∑ i, w i * g j (x i) = ∑ i, v i * g j (y i)) :
    x = y ∧ w = v := by
  classical
  let Tx := Finset.univ.image x
  let Ty := Finset.univ.image y
  let U := Tx ∪ Ty
  have hU_le : U.card ≤ 2 * n := hcard
  have hU_Icc : (U : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact hxIcc i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact hyIcc i
  obtain ⟨E, hE_sub, hE_card⟩ :=
    ((Set.Icc_infinite hab).sdiff U.finite_toSet).exists_subset_card_eq (2 * n - U.card)
  have hdisj : Disjoint U E := Finset.disjoint_left.mpr fun z hzU hzE ↦ (hE_sub hzE).2 hzU
  let T := U ∪ E
  have hT_card : T.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, hE_card]
    omega
  have hT_Icc : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
    · exact hU_Icc h1
    · exact (hE_sub h2).1
  let s : Fin (2 * n) ↪o ℝ := T.orderEmbOfFin hT_card
  have hsIcc : ∀ i, s i ∈ Set.Icc a b := fun i ↦ hT_Icc (Finset.orderEmbOfFin_mem T hT_card i)
  let wx : ℝ → ℝ := fun z ↦ if hz : ∃ i, x i = z then w (Classical.choose hz) else 0
  let wy : ℝ → ℝ := fun z ↦ if hz : ∃ i, y i = z then v (Classical.choose hz) else 0
  have hwx_eq : ∀ i, wx (x i) = w i := fun i ↦ by
    have hex : ∃ k, x k = x i := ⟨i, rfl⟩
    simp only [wx, hex, ↓reduceDIte]
    rw [hx.injective (Classical.choose_spec hex)]
  have hwy_eq : ∀ i, wy (y i) = v i := fun i ↦ by
    have hex : ∃ k, y k = y i := ⟨i, rfl⟩
    simp only [wy, hex, ↓reduceDIte]
    rw [hy.injective (Classical.choose_spec hex)]
  have hx_s : ∀ i, x i ∈ Set.range s := fun i ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hy_s : ∀ i, y i ∈ Set.range s := fun i ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let d : Fin (2 * n) → ℝ := fun k ↦ wx (s k) - wy (s k)
  have hmul : ((collocationMatrix g s)ᵀ).mulVec d = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, collocationMatrix_apply,
      Pi.zero_apply, d, sub_mul, Finset.sum_sub_distrib, mul_comm (g j _)]
    rw [sum_extend_eq hx hx_s (g j), sum_extend_eq hy hy_s (g j), hsum j, sub_self]
  have hdet : ((collocationMatrix g s)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hg.det_ne_zero s.strictMono hsIcc
  have hd0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hTx_sub : Tx ⊆ Ty := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk⟩ := hx_s i
    have hdk : d k = 0 := congrFun hd0 k
    dsimp [d] at hdk
    rw [hk, hwx_eq i] at hdk
    by_contra hnot
    have hno : ¬ ∃ j, y j = x i := fun ⟨j, hj⟩ ↦
      hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp only [wy, hno, ↓reduceDIte, sub_zero] at hdk
    linarith [hw i]
  have hTx_eq_Ty : Tx = Ty := Finset.eq_of_subset_of_card_le hTx_sub (by
    rw [Finset.card_image_of_injective _ hx.injective,
      Finset.card_image_of_injective _ hy.injective])
  have hxy : x = y := by
    have hcard_x : Tx.card = r := by
      rw [Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
    have hx_emb := Finset.orderEmbOfFin_unique hcard_x
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hx
    have hy_emb := Finset.orderEmbOfFin_unique hcard_x
      (fun i ↦ by rw [hTx_eq_Ty]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hy
    exact hx_emb.trans hy_emb.symm
  subst hxy
  refine ⟨rfl, funext fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hx_s i
  have hdk : d k = 0 := congrFun hd0 k
  dsimp [d] at hdk
  rw [hk, hwx_eq i, hwy_eq i] at hdk
  linarith

private lemma card_union_le_two_mul_of_isClosedNodes {a b : ℝ} {n : ℕ} (hab : a < b)
    {x y : Fin (n + 1) → ℝ} (hx : IsClosedNodes a b x) (hy : IsClosedNodes a b y) :
    ((Finset.univ.image x) ∪ (Finset.univ.image y)).card ≤ 2 * n := by
  classical
  let Tx := Finset.univ.image x
  let Ty := Finset.univ.image y
  have ha_int : a ∈ Tx ∩ Ty := Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨⟨0, hx.pos⟩, Finset.mem_univ _, hx.left_eq⟩,
     Finset.mem_image.mpr ⟨⟨0, hy.pos⟩, Finset.mem_univ _, hy.left_eq⟩⟩
  have hb_int : b ∈ Tx ∩ Ty := Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr
      ⟨⟨n, Nat.sub_lt hx.pos Nat.zero_lt_one⟩, Finset.mem_univ _, hx.right_eq⟩,
     Finset.mem_image.mpr
      ⟨⟨n, Nat.sub_lt hy.pos Nat.zero_lt_one⟩, Finset.mem_univ _, hy.right_eq⟩⟩
  have h2_int : 2 ≤ (Tx ∩ Ty).card := by
    have := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨ha_int, Finset.singleton_subset_iff.mpr hb_int⟩)
    rwa [Finset.card_pair hab.ne] at this
  have huc := Finset.card_union_add_card_inter Tx Ty
  have hx_le : Tx.card ≤ n + 1 :=
    Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl])
  have hy_le : Ty.card ≤ n + 1 :=
    Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl])
  change (Tx ∪ Ty).card ≤ 2 * n
  omega

/-- **Uniqueness of GGQ**: any two `n`-node exact rules on `[a, b]` for a `2n`-element Chebyshev
system and a.e. positive weight `ω` must coincide in both nodes and weights. -/
theorem ggq_unique_of_exact {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {x w y v : Fin n → ℝ} (hx : StrictMono x) (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    (hy : StrictMono y) (hyIcc : ∀ i, y i ∈ Set.Icc a b)
    (hexact_x : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w)
    (hexact_y : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) y v) :
    x = y ∧ w = v := by
  have hx_op := (ggq_open_pos_of_exact hn hab hg hω hint hx hxIcc hexact_x).2
  have hcard : ((Finset.univ.image x) ∪ (Finset.univ.image y)).card ≤ 2 * n := by
    calc ((Finset.univ.image x) ∪ (Finset.univ.image y)).card
        ≤ (Finset.univ.image x).card + (Finset.univ.image y).card := Finset.card_union_le _ _
      _ ≤ n + n := add_le_add
          (Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl]))
          (Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl]))
      _ = 2 * n := by omega
  refine eq_of_sum_eq_of_pos_of_card_union_le hab hg hx hxIcc hy hyIcc hx_op hcard fun j ↦ ?_
  rw [hexact_x.apply (Submodule.subset_span (Set.mem_range_self j)),
    hexact_y.apply (Submodule.subset_span (Set.mem_range_self j))]

/-- **Uniqueness of GGLQ**: any two `(n + 1)`-node closed exact rules on `[a, b]` for a
`2n`-element Chebyshev system and a.e. positive weight `ω` must coincide in both nodes and
weights. -/
theorem gglq_unique_of_exact {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)
    {x w y v : Fin (n + 1) → ℝ} (hx : IsClosedNodes a b x) (hy : IsClosedNodes a b y)
    (hexact_x : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w)
    (hexact_y : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) y v) :
    x = y ∧ w = v := by
  have hw_pos := gglq_pos_of_exact hn hab hg hω hint hx hexact_x
  have hcard := card_union_le_two_mul_of_isClosedNodes hab hx hy
  refine eq_of_sum_eq_of_pos_of_card_union_le hab hg hx.strictMono hx.mem_Icc hy.strictMono
    hy.mem_Icc hw_pos hcard fun j ↦ ?_
  rw [hexact_x.apply (Submodule.subset_span (Set.mem_range_self j)),
    hexact_y.apply (Submodule.subset_span (Set.mem_range_self j))]

end PositivityUniqueness

/-! ### Existence via Brouwer's Invariance of Domain and Canonical Selectors -/

section Existence

private lemma exists_strictMono_Ioo_nodes {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ ∀ i, x i ∈ Set.Ioo a b := by
  let x : Fin m → ℝ := fun i ↦ a + (((i : ℝ) + 1) / ((m : ℝ) + 1)) * (b - a)
  refine ⟨x, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : ((i : ℝ) + 1) / ((m : ℝ) + 1) < ((j : ℝ) + 1) / ((m : ℝ) + 1) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hm
    linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos : 0 < ((i : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
    have hlt1 : ((i : ℝ) + 1) / ((m : ℝ) + 1) < 1 :=
      (div_lt_one hm).mpr (by exact_mod_cast Nat.add_lt_add_right i.isLt 1)
    exact ⟨by nlinarith [sub_pos.mpr hab], by nlinarith [sub_pos.mpr hab]⟩

private lemma image_eq_interior_momentCone_of_invariance {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {Φ : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n))}
    (hΦ_cont : Continuous Φ) (hΦ_inj : Set.InjOn Φ U)
    (hΦ_cone : Φ '' U ⊆ momentCone a b g)
    (hΦ_seqClosed : ∀ (u : ℕ → EuclideanSpace ℝ (Fin (2 * n))) (y : EuclideanSpace ℝ (Fin (2 * n))),
      (∀ k, u k ∈ U) → Tendsto (fun k ↦ Φ (u k)) atTop (𝓝 y) →
      y ∈ interior (momentCone a b g) → y ∈ Φ '' U) :
    Φ '' U = interior (momentCone a b g) := by
  have himg_open : IsOpen (Φ '' U) :=
    isOpen_image_of_continuousOn_injOn hU_open hΦ_cont.continuousOn hΦ_inj
  have himg_sub : Φ '' U ⊆ interior (momentCone a b g) := interior_maximal hΦ_cone himg_open
  have himg_ne : (interior (momentCone a b g) ∩ (Φ '' U)).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    exact ⟨Φ u₀, himg_sub ⟨u₀, hu₀, rfl⟩, ⟨u₀, hu₀, rfl⟩⟩
  have hcl_sub : closure (Φ '' U) ∩ interior (momentCone a b g) ⊆ Φ '' U := by
    rintro y ⟨hcl, hy⟩
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨s, hs_mem, hs_lim⟩ := hcl
    choose u hu_mem hu_eq using hs_mem
    exact hΦ_seqClosed u y hu_mem (hs_lim.congr fun k ↦ (hu_eq k).symm) hy
  have hconn : IsPreconnected (interior (momentCone a b g)) :=
    (convex_momentCone a b g).interior.isPreconnected
  exact himg_sub.antisymm (hconn.subset_of_closure_inter_subset himg_open himg_ne hcl_sub)

private lemma isOpen_nodeWeightDomain (a b : ℝ) {n k k' : ℕ} (hk : k + k' = 2 * n) :
    IsOpen {u : EuclideanSpace ℝ (Fin (2 * n)) |
      (∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩)} := by
  have h1 : IsOpen {u : EuclideanSpace ℝ (Fin (2 * n)) |
      ∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b} := by
    have heq : {u : EuclideanSpace ℝ (Fin (2 * n)) |
        ∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b} =
        ⋂ i : Fin k, {u | u ⟨i.1, by omega⟩ ∈ Set.Ioo a b} := by
      ext u; simp only [mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (⟨i.1, by omega⟩ : Fin (2 * n)))
  have h2 : IsOpen {u : EuclideanSpace ℝ (Fin (2 * n)) |
      ∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩} := by
    have heq : {u : EuclideanSpace ℝ (Fin (2 * n)) |
        ∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩} =
        ⋂ p : {p : Fin k × Fin k // p.1 < p.2},
          {u | u ⟨p.1.1.1, by omega⟩ < u ⟨p.1.2.1, by omega⟩} := by
      ext u
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    rw [heq]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_lt (PiLp.continuous_apply 2 _ _) (PiLp.continuous_apply 2 _ _)
  have h3 : IsOpen {u : EuclideanSpace ℝ (Fin (2 * n)) |
      ∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩} := by
    have heq : {u : EuclideanSpace ℝ (Fin (2 * n)) |
        ∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩} =
        ⋂ i : Fin k', {u | 0 < u ⟨k + i.1, by omega⟩} := by
      ext u; simp only [mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ (⟨k + i.1, by omega⟩ : Fin (2 * n)))
  have hinter : {u : EuclideanSpace ℝ (Fin (2 * n)) |
      (∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩)} =
      {u | ∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b} ∩
        ({u | ∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩} ∩
          {u | ∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩}) := by
    ext u; rfl
  rw [hinter]
  exact h1.inter (h2.inter h3)

private lemma nonempty_nodeWeightDomain {a b : ℝ} (hab : a < b) {n k k' : ℕ} (hk : k + k' = 2 * n) :
    {u : EuclideanSpace ℝ (Fin (2 * n)) |
      (∀ i : Fin k, u ⟨i.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin k, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ i : Fin k', 0 < u ⟨k + i.1, by omega⟩)}.Nonempty := by
  obtain ⟨x, hx, hxIoo⟩ := exists_strictMono_Ioo_nodes hab k
  refine ⟨WithLp.toLp 2 fun i ↦ if h : i.1 < k then x ⟨i.1, h⟩ else 1, ?_, ?_, ?_⟩
  · intro i
    simp only [Fin.isLt, ↓reduceDIte, hxIoo i]
  · intro i j hij
    simp only [Fin.isLt, ↓reduceDIte, hx hij]
  · intro i
    simp only [show ¬ (k + i.1 < k) by omega, ↓reduceDIte, zero_lt_one]

private lemma uniform_weight_bound_of_sum_tendsto {a b : ℝ} {n r : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {x : ℕ → Fin r → ℝ} {w : ℕ → Fin r → ℝ}
    (hx : ∀ m i, x m i ∈ Set.Icc a b) (hw : ∀ m i, 0 ≤ w m i)
    {y : EuclideanSpace ℝ (Fin (2 * n))}
    (hlim : Tendsto (fun m ↦ WithLp.toLp 2 fun j ↦ ∑ k : Fin r, w m k * g j (x m k))
      atTop (𝓝 y)) :
    ∃ B : ℝ, ∀ m k, w m k ≤ B := by
  obtain ⟨c, hc_pos⟩ := hg.exists_pos_linearComb_even hn hab
  let f : ℝ → ℝ := fun t ↦ ∑ j, c j * g j t
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hg.continuousOn j)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab.le⟩⟩ hf_cont
  have hδ : 0 < f t₀ := hc_pos t₀ ht₀
  let S : ℕ → ℝ := fun m ↦ ∑ j, c j * (WithLp.toLp 2 (fun j ↦ ∑ k : Fin r, w m k * g j (x m k))) j
  have hS_lim : Tendsto S atTop (𝓝 (∑ j, c j * y j)) :=
    tendsto_finsetSum _ fun j _ ↦ ((PiLp.continuous_apply 2 _ j).tendsto y |>.comp hlim).const_mul _
  obtain ⟨M, hM⟩ := hS_lim.bddAbove_range
  refine ⟨max 0 M / f t₀, fun m k ↦ ?_⟩
  have hk_le : f t₀ * w m k ≤ S m := calc
    f t₀ * w m k ≤ f (x m k) * w m k := mul_le_mul_of_nonneg_right (hmin (hx m k)) (hw m k)
    _ = w m k * f (x m k) := mul_comm _ _
    _ ≤ ∑ i : Fin r, w m i * f (x m i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw m i) (hc_pos _ (hx m i)).le)
          (Finset.mem_univ k)
    _ = S m := by
        simp only [S, f, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hSm : S m ≤ max 0 M := le_trans (hM ⟨m, rfl⟩) (le_max_right _ _)
  exact (le_div_iff₀ hδ).mpr (by linarith)

private lemma seq_extract_bounded_nodeWeight {a b : ℝ} {n k k' : ℕ} (hk : k + k' = 2 * n)
    {u : ℕ → EuclideanSpace ℝ (Fin (2 * n))}
    (hx_Icc : ∀ m (i : Fin k), u m ⟨i.1, by omega⟩ ∈ Set.Icc a b)
    (hw_nn : ∀ m (i : Fin k'), 0 ≤ u m ⟨k + i.1, by omega⟩)
    {B : ℝ} (hB : ∀ m (i : Fin k'), u m ⟨k + i.1, by omega⟩ ≤ B) :
    ∃ u' : EuclideanSpace ℝ (Fin (2 * n)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u') := by
  let R₀ := max (max |a| |b|) B
  have hR₀ : 0 ≤ R₀ := le_trans (abs_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hbdd : ∀ m i, |u m i| ≤ R₀ := fun m i ↦ by
    by_cases hi : i.1 < k
    · have hIcc := hx_Icc m ⟨i.1, hi⟩
      have habs : |u m i| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hIcc.1],
         by linarith [le_abs_self b, le_max_right |a| |b|, hIcc.2]⟩
      exact habs.trans (le_max_left _ _)
    · have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      have hw0 : 0 ≤ u m i := hidx ▸ hw_nn m ⟨i.1 - k, by omega⟩
      have hwB : u m i ≤ B := hidx ▸ hB m ⟨i.1 - k, by omega⟩
      rw [abs_of_nonneg hw0]
      exact hwB.trans (le_max_right _ _)
  let R := Real.sqrt ((2 * n : ℕ) : ℝ) * R₀
  have hmem : ∀ m, u m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u m‖ ^ 2 ≤ R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin (2 * n), ‖u m i‖ ^ 2
          ≤ ∑ _i : Fin (2 * n), R₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hR₀]; exact hbdd m i)
        _ = ((2 * n : ℕ) : ℝ) * R₀ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        _ = R ^ 2 := by dsimp [R]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) hR₀
    nlinarith [norm_nonneg (u m)]
  obtain ⟨u', _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R).isSeqCompact hmem
  exact ⟨u', φ, hφ_mono, hφ_lim⟩

private lemma max_min_eq_self_of_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    max a (min b t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma max_min_mem_Icc {a b t : ℝ} (hab : a ≤ b) : max a (min b t) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Global continuous moment map `(x, w) ↦ ∑ k, w k • momentCurve g (clamp x k)` on
`EuclideanSpace ℝ (Fin (2 * n))` for `n`-point generalized Gauss quadrature. -/
@[expose] noncomputable def ggqMomentMap (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun j ↦
    ∑ k : Fin n, u ⟨n + k.1, by omega⟩ * g j (max a (min b (u ⟨k.1, by omega⟩)))

/-- Coordinate evaluation of `ggqMomentMap`. -/
theorem ggqMomentMap_apply (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin (2 * n)) :
    ggqMomentMap a b g u j =
      ∑ k : Fin n, u ⟨n + k.1, by omega⟩ * g j (max a (min b (u ⟨k.1, by omega⟩))) := rfl

/-- Global continuous moment map `(x_int, w) ↦ ∑ k, w k • momentCurve g (node k)` on
`EuclideanSpace ℝ (Fin (2 * n))` for `(n + 1)`-point generalized Gauss--Lobatto quadrature. -/
@[expose] noncomputable def gglqMomentMap (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun j ↦ ∑ k : Fin (n + 1),
    (if h : n - 1 + k.1 < 2 * n then u ⟨n - 1 + k.1, h⟩ else 0) *
      g j (if k.1 = 0 then a else if k.1 = n then b
        else max a (min b (if h2 : k.1 - 1 < 2 * n then u ⟨k.1 - 1, h2⟩ else 0)))

/-- Coordinate evaluation of `gglqMomentMap`. -/
theorem gglqMomentMap_apply (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin (2 * n)) :
    gglqMomentMap a b g u j = ∑ k : Fin (n + 1),
      (if h : n - 1 + k.1 < 2 * n then u ⟨n - 1 + k.1, h⟩ else 0) *
        g j (if k.1 = 0 then a else if k.1 = n then b
          else max a (min b (if h2 : k.1 - 1 < 2 * n then u ⟨k.1 - 1, h2⟩ else 0))) := rfl

/-- Continuity of the clamped GGQ moment map `ggqMomentMap a b g` on
`EuclideanSpace ℝ (Fin (2 * n))`. -/
@[fun_prop]
theorem continuous_ggqMomentMap {a b : ℝ} {n : ℕ} (hab : a ≤ b) {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) : Continuous (ggqMomentMap a b g) := by
  change Continuous fun u : EuclideanSpace ℝ (Fin (2 * n)) ↦ WithLp.toLp 2 fun j ↦
    ∑ k : Fin n, u ⟨n + k.1, by omega⟩ * g j (max a (min b (u ⟨k.1, by omega⟩)))
  refine (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦ ?_)
  exact (PiLp.continuous_apply 2 _ _).mul ((hg.continuousOn j).comp_continuous
    (continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ _)))
    fun _ ↦ max_min_mem_Icc hab)

private lemma exists_nodeIndex_erase_weight_zero {a b : ℝ} {n r : ℕ}
    (hcard : r - 1 ≤ n - 1) {x w : Fin r → ℝ} (hx_Icc : ∀ k, x k ∈ Set.Icc a b)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_not_pos : ¬ ∀ k, 0 < w k) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Set.Icc a b ∧ nodeIndex a b T ≤ 2 * n - 1 ∧
      ∀ k, w k ≠ 0 → x k ∈ T := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, w k₀ = 0 := by
    by_contra h_all
    push Not at h_all
    exact hw_not_pos fun k ↦ lt_of_le_of_ne (hw_nn k) (Ne.symm (h_all k))
  let T := (Finset.univ.erase k₀).image x
  have hT_card : T.card ≤ n - 1 := Finset.card_image_le.trans
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]; exact hcard)
  have hT_sub : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hx_Icc k
  exact ⟨T, hT_sub, by have := nodeIndex_le_two_mul_card a b T; omega,
    fun k hwk ↦ Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr
      ⟨fun heq ↦ hwk (heq ▸ hk₀), Finset.mem_univ k⟩, rfl⟩⟩

private lemma exists_nodeIndex_coalesced_nodes {a b : ℝ} {n r : ℕ}
    (hcard : r - 1 ≤ n - 1) {x w : Fin r → ℝ} (hx_Icc : ∀ k, x k ∈ Set.Icc a b)
    (hx_mono : Monotone x) (hx_not_sm : ¬ StrictMono x) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Set.Icc a b ∧ nodeIndex a b T ≤ 2 * n - 1 ∧
      ∀ k, w k ≠ 0 → x k ∈ T := by
  classical
  obtain ⟨i, j, hij, hnot⟩ : ∃ i j, i < j ∧ ¬ x i < x j := by
    by_contra hsm
    push Not at hsm
    exact hx_not_sm hsm
  have heq : x i = x j := le_antisymm (hx_mono hij.le) (not_lt.mp hnot)
  let T := (Finset.univ.erase i).image x
  have hT_card : T.card ≤ n - 1 := Finset.card_image_le.trans
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; exact hcard)
  have hT_sub : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hx_Icc k
  refine ⟨T, hT_sub, by have := nodeIndex_le_two_mul_card a b T; omega, fun k _ ↦ ?_⟩
  by_cases hki : k = i
  · exact hki ▸ Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩, heq.symm⟩
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩

private lemma ggqMomentMap_seqClosed {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a < b)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsChebyshevSystemOn a b g)
    (hΦ_cont : Continuous (ggqMomentMap a b g)) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin (2 * n))) (y : EuclideanSpace ℝ (Fin (2 * n))),
      (∀ m, u m ∈ {u | (∀ k : Fin n, u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
        (∀ i j : Fin n, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
        (∀ k : Fin n, 0 < u ⟨n + k.1, by omega⟩)}) →
      Tendsto (fun m ↦ ggqMomentMap a b g (u m)) atTop (𝓝 y) →
      y ∈ interior (momentCone a b g) →
      y ∈ ggqMomentMap a b g '' {u | (∀ k : Fin n, u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
        (∀ i j : Fin n, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
        (∀ k : Fin n, 0 < u ⟨n + k.1, by omega⟩)} := by
  intro u y hu hlim hy_int
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
    {u | (∀ k : Fin n, u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin n, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ k : Fin n, 0 < u ⟨n + k.1, by omega⟩)}
  let xm : ℕ → Fin n → ℝ := fun m k ↦ u m ⟨k.1, by omega⟩
  let wm : ℕ → Fin n → ℝ := fun m k ↦ u m ⟨n + k.1, by omega⟩
  have hxm_Icc : ∀ m k, xm m k ∈ Set.Icc a b := fun m k ↦ Ioo_subset_Icc_self ((hu m).1 k)
  have hwm_nn : ∀ m k, 0 ≤ wm m k := fun m k ↦ ((hu m).2.2 k).le
  have hlim' : Tendsto (fun m ↦ WithLp.toLp 2 fun j ↦ ∑ k : Fin n, wm m k * g j (xm m k))
      atTop (𝓝 y) := hlim.congr fun m ↦ by
    ext j
    simp only [ggqMomentMap_apply, max_min_eq_self_of_mem_Icc (hxm_Icc m _), xm, wm]
  obtain ⟨B, hB⟩ := uniform_weight_bound_of_sum_tendsto hn hab hg hxm_Icc hwm_nn hlim'
  obtain ⟨u', φ, hφ_mono, hφ_lim⟩ :=
    seq_extract_bounded_nodeWeight (two_mul n).symm hxm_Icc hwm_nn hB
  have hy_eq : ggqMomentMap a b g u' = y :=
    tendsto_nhds_unique (hΦ_cont.continuousAt.tendsto.comp hφ_lim)
      (hlim.comp (StrictMono.tendsto_atTop hφ_mono))
  by_cases hu' : u' ∈ U
  · exact ⟨u', hu', hy_eq⟩
  · exfalso
    let x' : Fin n → ℝ := fun k ↦ u' ⟨k.1, by omega⟩
    let w' : Fin n → ℝ := fun k ↦ u' ⟨n + k.1, by omega⟩
    have hx'_Icc : ∀ k, x' k ∈ Set.Icc a b := fun k ↦ isClosed_Icc.mem_of_tendsto
      ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
      (Eventually.of_forall fun m ↦ hxm_Icc (φ m) k)
    have hx'_mono : Monotone x' := fun i j hij ↦ hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      le_of_tendsto_of_tendsto ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
        ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
        (Eventually.of_forall fun m ↦ ((hu (φ m)).2.1 i j hlt).le)
    have hw'_nn : ∀ k, 0 ≤ w' k := fun k ↦ ge_of_tendsto
      ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
      (Eventually.of_forall fun m ↦ hwm_nn (φ m) k)
    have hy_sum : y = ∑ k : Fin n, w' k • momentCurve g (x' k) := by
      rw [← hy_eq]
      ext j
      simp only [ggqMomentMap_apply, max_min_eq_self_of_mem_Icc (hx'_Icc _),
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, momentCurve_apply, x', w']
    have hex_idx : ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Set.Icc a b ∧ nodeIndex a b T ≤ 2 * n - 1 ∧
        ∀ k, w' k ≠ 0 → x' k ∈ T := by
      by_cases hw_pos : ∀ k, 0 < w' k
      · by_cases hx_sm : StrictMono x'
        · obtain ⟨k₀, hk₀⟩ : ∃ k, x' k ∉ Set.Ioo a b := by
            by_contra h_all
            push Not at h_all
            exact hu' ⟨h_all, hx_sm, hw_pos⟩
          let T := Finset.univ.image x'
          have ha_or_b : a ∈ T ∨ b ∈ T := by
            rcases eq_or_lt_of_le (hx'_Icc k₀).1 with ha | hax
            · exact Or.inl (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, ha.symm⟩)
            · rcases eq_or_lt_of_le (hx'_Icc k₀).2 with hb | hxb
              · exact Or.inr (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, hb⟩)
              · exact (hk₀ ⟨hax, hxb⟩).elim
          have hT_sub : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
            exact hx'_Icc k
          exact ⟨T, hT_sub, nodeIndex_le_two_mul_sub_one_of_mem_endpoint hab
            (Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl])) ha_or_b,
            fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        · exact exists_nodeIndex_coalesced_nodes le_rfl hx'_Icc hx'_mono hx_sm
      · exact exists_nodeIndex_erase_weight_zero le_rfl hx'_Icc hw'_nn hw_pos
    obtain ⟨T, hT_Icc, hidx, hmemT⟩ := hex_idx
    rw [hy_sum] at hy_int
    exact notMem_interior_momentCone_of_nodeIndex_le hn hab hg hT_Icc hidx hmemT hy_int

/-- **Existence and uniqueness of Generalized Gauss Quadrature (GGQ)**: for `1 ≤ n`, `a < b`, a
Chebyshev system `g : Fin (2 * n) → ℝ → ℝ` on `[a, b]`, and an a.e. positive integrable weight
`ω` on `(a, b]`, there exists a unique `n`-point open quadrature rule `(x, w)` with strictly
positive weights that is weighted exact on `Submodule.span ℝ (Set.range g)`. -/
theorem existsUnique_ggq {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ),
      IsOpenNodes a b p.1 ∧ (∀ k, 0 < p.2 k) ∧
        IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) p.1 p.2 := by
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
    {u | (∀ k : Fin n, u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin n, i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ k : Fin n, 0 < u ⟨n + k.1, by omega⟩)}
  -- Step 1: continuity and injectivity of the clamped moment map on `U`.
  have hΦ_cont : Continuous (ggqMomentMap a b g) := continuous_ggqMomentMap hab.le hg
  have hΦ_inj : Set.InjOn (ggqMomentMap a b g) U := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    let x₁ : Fin n → ℝ := fun k ↦ u₁ ⟨k.1, by omega⟩
    let w₁ : Fin n → ℝ := fun k ↦ u₁ ⟨n + k.1, by omega⟩
    let x₂ : Fin n → ℝ := fun k ↦ u₂ ⟨k.1, by omega⟩
    let w₂ : Fin n → ℝ := fun k ↦ u₂ ⟨n + k.1, by omega⟩
    have hcard : ((Finset.univ.image x₁) ∪ (Finset.univ.image x₂)).card ≤ 2 * n := by
      calc ((Finset.univ.image x₁) ∪ (Finset.univ.image x₂)).card
          ≤ (Finset.univ.image x₁).card + (Finset.univ.image x₂).card := Finset.card_union_le _ _
        _ ≤ n + n := add_le_add
            (Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl]))
            (Finset.card_image_le.trans (by simp only [Finset.card_fin, le_rfl]))
        _ = 2 * n := by omega
    have hsum : ∀ j, ∑ k, w₁ k * g j (x₁ k) = ∑ k, w₂ k * g j (x₂ k) := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) ↦ v j) heq
      simpa only [ggqMomentMap_apply, max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu₁.1 _)),
        max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu₂.1 _))] using hj
    obtain ⟨hx_eq, hw_eq⟩ := eq_of_sum_eq_of_pos_of_card_union_le hab hg hu₁.2.1
      (fun k ↦ Ioo_subset_Icc_self (hu₁.1 k)) hu₂.2.1 (fun k ↦ Ioo_subset_Icc_self (hu₂.1 k))
      hu₁.2.2 hcard hsum
    ext i
    by_cases hi : i.1 < n
    · exact congrFun hx_eq ⟨i.1, hi⟩
    · have hidx : (⟨n + (i.1 - n), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      simpa [w₁, w₂, hidx] using congrFun hw_eq ⟨i.1 - n, by omega⟩
  -- Step 2: image lies in `momentCone` and is closed relative to `interior (momentCone)`.
  have hΦ_cone : ggqMomentMap a b g '' U ⊆ momentCone a b g := by
    rintro _ ⟨u, hu, rfl⟩
    have heq : ggqMomentMap a b g u =
        ∑ k : Fin n, u ⟨n + k.1, by omega⟩ • momentCurve g (u ⟨k.1, by omega⟩) := by
      ext j
      simp only [ggqMomentMap_apply, max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu.1 _)),
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, momentCurve_apply]
    rw [heq]
    exact sum_smul_momentCurve_mem_momentCone hn g (fun k ↦ Ioo_subset_Icc_self (hu.1 k)) hu.2.2
  have hΦ_seqClosed := ggqMomentMap_seqClosed hn hab hg hΦ_cont
  -- Step 3: Invariance of Domain yields `ggqMomentMap a b g '' U = interior (momentCone a b g)`.
  have himg := image_eq_interior_momentCone_of_invariance
    (isOpen_nodeWeightDomain a b (two_mul n).symm) (nonempty_nodeWeightDomain hab (two_mul n).symm)
    hΦ_cont hΦ_inj hΦ_cone hΦ_seqClosed
  have hmom := weightedMomentVec_mem_interior_momentCone hab hg hω hint
  rw [← himg] at hmom
  -- Step 4: extract the rule and conclude uniqueness from `ggq_unique_of_exact`.
  obtain ⟨u, hu, hu_eq⟩ := hmom
  let x : Fin n → ℝ := fun k ↦ u ⟨k.1, by omega⟩
  let w : Fin n → ℝ := fun k ↦ u ⟨n + k.1, by omega⟩
  have hex : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w := by
    rw [isWeightedExactOn_span_iff (by rintro _ ⟨j, rfl⟩; exact hint j)]
    rintro _ ⟨j, rfl⟩
    simpa [ggqMomentMap_apply, max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu.1 _)),
      weightedMomentVec_apply, x, w] using
      congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) ↦ v j) hu_eq
  refine ⟨(x, w), ⟨isOpenNodes_iff.mpr ⟨hu.2.1, hu.1⟩, hu.2.2, hex⟩, ?_⟩
  rintro ⟨y, v⟩ ⟨hy_op, _, hy_ex⟩
  obtain ⟨h1, h2⟩ := ggq_unique_of_exact hn hab hg hω hint hy_op.strictMono hy_op.mem_Icc
    hu.2.1 (fun k ↦ Ioo_subset_Icc_self (hu.1 k)) hy_ex hex
  exact Prod.ext h1 h2

private noncomputable def gglqFullNodes (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin (2 * n)))
    (k : Fin (n + 1)) : ℝ :=
  if k.1 = 0 then a else if k.1 = n then b
    else max a (min b (if h : k.1 - 1 < 2 * n then u ⟨k.1 - 1, h⟩ else 0))

private lemma gglqFullNodes_mem_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (2 * n))) (k : Fin (n + 1)) :
    gglqFullNodes a b u k ∈ Set.Icc a b := by
  dsimp [gglqFullNodes]
  split_ifs
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact max_min_mem_Icc hab
  · exact max_min_mem_Icc hab

private lemma isClosedNodes_gglqFullNodes {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a < b)
    {u : EuclideanSpace ℝ (Fin (2 * n))}
    (hu_mem : ∀ k : Fin (n - 1), u ⟨k.1, by omega⟩ ∈ Set.Ioo a b)
    (hu_mono : ∀ i j : Fin (n - 1), i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) :
    IsClosedNodes a b (gglqFullNodes a b u) := by
  have hn_ne : n ≠ 0 := by omega
  refine isClosedNodes_iff.mpr
    ⟨by omega, ?_, by simp [gglqFullNodes], by simp [gglqFullNodes, hn_ne]⟩
  intro i j hij
  change i.1 < j.1 at hij
  by_cases hi0 : i.1 = 0
  · by_cases hj_n : j.1 = n
    · simp only [gglqFullNodes, hi0, ↓reduceIte, hj_n, hn_ne]; exact hab
    · have hmem := hu_mem ⟨j.1 - 1, by omega⟩
      have hk : j.1 - 1 < 2 * n := by omega
      simp only [gglqFullNodes, hi0, ↓reduceIte, show j.1 ≠ 0 by omega, hj_n, hk, ↓reduceDIte,
        max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self hmem)]
      exact hmem.1
  · by_cases hj_n : j.1 = n
    · have hmem := hu_mem ⟨i.1 - 1, by omega⟩
      have hk : i.1 - 1 < 2 * n := by omega
      simp only [gglqFullNodes, hi0, show i.1 ≠ n by omega, ↓reduceIte, hj_n, hn_ne, hk,
        ↓reduceDIte, max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self hmem)]
      exact hmem.2
    · have hi_m := hu_mem ⟨i.1 - 1, by omega⟩
      have hj_m := hu_mem ⟨j.1 - 1, by omega⟩
      have hk1 : i.1 - 1 < 2 * n := by omega
      have hk2 : j.1 - 1 < 2 * n := by omega
      simp only [gglqFullNodes, hi0, show i.1 ≠ n by omega, show j.1 ≠ 0 by omega, hj_n, ↓reduceIte,
        hk1, hk2, ↓reduceDIte, max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self hi_m),
        max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self hj_m)]
      exact hu_mono ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))

/-- Continuity of the clamped GGLQ moment map `gglqMomentMap a b g` on
`EuclideanSpace ℝ (Fin (2 * n))`. -/
@[fun_prop]
theorem continuous_gglqMomentMap {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a ≤ b)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsChebyshevSystemOn a b g) :
    Continuous (gglqMomentMap a b g) := by
  change Continuous fun u : EuclideanSpace ℝ (Fin (2 * n)) ↦ WithLp.toLp 2 fun j ↦
    ∑ k : Fin (n + 1),
      (if h : n - 1 + k.1 < 2 * n then u ⟨n - 1 + k.1, h⟩ else 0) *
        g j (if k.1 = 0 then a else if k.1 = n then b
          else max a (min b (if h2 : k.1 - 1 < 2 * n then u ⟨k.1 - 1, h2⟩ else 0)))
  refine (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦ ?_)
  have hk1 : n - 1 + k.1 < 2 * n := by omega
  simp only [hk1, ↓reduceDIte]
  refine (PiLp.continuous_apply 2 _ _).mul ?_
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, continuous_const]
  · by_cases hkn : k.1 = n
    · simp only [hkn, ↓reduceIte, continuous_const]
    · have hk2 : k.1 - 1 < 2 * n := by omega
      simp only [hk0, hkn, ↓reduceIte, hk2, ↓reduceDIte]
      exact (hg.continuousOn j).comp_continuous
        (continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ _)))
        fun _ ↦ max_min_mem_Icc hab

private lemma gglqMomentMap_seqClosed {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a < b)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsChebyshevSystemOn a b g)
    (hΦ_cont : Continuous (gglqMomentMap a b g)) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin (2 * n))) (y : EuclideanSpace ℝ (Fin (2 * n))),
      (∀ m, u m ∈ {u | (∀ k : Fin (n - 1), u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
        (∀ i j : Fin (n - 1), i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
        (∀ k : Fin (n + 1), 0 < u ⟨n - 1 + k.1, by omega⟩)}) →
      Tendsto (fun m ↦ gglqMomentMap a b g (u m)) atTop (𝓝 y) →
      y ∈ interior (momentCone a b g) →
      y ∈ gglqMomentMap a b g '' {u | (∀ k : Fin (n - 1), u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
        (∀ i j : Fin (n - 1), i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
        (∀ k : Fin (n + 1), 0 < u ⟨n - 1 + k.1, by omega⟩)} := by
  classical
  intro u y hu hlim hy_int
  have hn_ne : n ≠ 0 := by omega
  have hk_sum : (n - 1) + (n + 1) = 2 * n := by omega
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
    {u | (∀ k : Fin (n - 1), u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin (n - 1), i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ k : Fin (n + 1), 0 < u ⟨n - 1 + k.1, by omega⟩)}
  let xm : ℕ → Fin (n + 1) → ℝ := fun m k ↦ gglqFullNodes a b (u m) k
  let wm : ℕ → Fin (n + 1) → ℝ := fun m k ↦ u m ⟨n - 1 + k.1, by omega⟩
  have hxm_Icc : ∀ m k, xm m k ∈ Set.Icc a b := fun m k ↦ gglqFullNodes_mem_Icc hab.le (u m) k
  have hwm_nn : ∀ m k, 0 ≤ wm m k := fun m k ↦ ((hu m).2.2 k).le
  have hlim' : Tendsto (fun m ↦ WithLp.toLp 2 fun j ↦ ∑ k : Fin (n + 1), wm m k * g j (xm m k))
      atTop (𝓝 y) := hlim.congr fun m ↦ by
    ext j
    simp only [gglqMomentMap_apply, gglqFullNodes, xm, wm,
      show ∀ k : Fin (n + 1), n - 1 + k.1 < 2 * n from fun k ↦ by omega,
      show ∀ k : Fin (n + 1), k.1 - 1 < 2 * n from fun k ↦ by omega, ↓reduceDIte]
  obtain ⟨B, hB⟩ := uniform_weight_bound_of_sum_tendsto hn hab hg hxm_Icc hwm_nn hlim'
  obtain ⟨u', φ, hφ_mono, hφ_lim⟩ := seq_extract_bounded_nodeWeight hk_sum
    (fun m k ↦ Ioo_subset_Icc_self ((hu m).1 k)) hwm_nn hB
  have hy_eq : gglqMomentMap a b g u' = y :=
    tendsto_nhds_unique (hΦ_cont.continuousAt.tendsto.comp hφ_lim)
      (hlim.comp (StrictMono.tendsto_atTop hφ_mono))
  by_cases hu' : u' ∈ U
  · exact ⟨u', hu', hy_eq⟩
  · exfalso
    let x' : Fin (n + 1) → ℝ := gglqFullNodes a b u'
    let w' : Fin (n + 1) → ℝ := fun k ↦ u' ⟨n - 1 + k.1, by omega⟩
    have hz'_Icc : ∀ k : Fin (n - 1), u' ⟨k.1, by omega⟩ ∈ Set.Icc a b := fun k ↦
      isClosed_Icc.mem_of_tendsto ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
        (Eventually.of_forall fun m ↦ Ioo_subset_Icc_self ((hu (φ m)).1 k))
    have hx'_Icc : ∀ k, x' k ∈ Set.Icc a b := fun k ↦ gglqFullNodes_mem_Icc hab.le u' k
    have hx'_tend : ∀ k : Fin (n + 1), Tendsto (fun m ↦ xm (φ m) k) atTop (𝓝 (x' k)) := fun k ↦ by
      have hk2 : k.1 - 1 < 2 * n := by omega
      dsimp [xm, x', gglqFullNodes]
      simp only [hk2, ↓reduceDIte]
      split_ifs
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact (tendsto_const_nhds.max (tendsto_const_nhds.min
          ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim))).congr fun m ↦ rfl
    have hx'_mono : Monotone x' := fun i j hij ↦
      le_of_tendsto_of_tendsto (hx'_tend i) (hx'_tend j)
        (Eventually.of_forall fun m ↦
          (isClosedNodes_gglqFullNodes hn hab (hu (φ m)).1 (hu (φ m)).2.1).strictMono.monotone hij)
    have hw'_nn : ∀ k, 0 ≤ w' k := fun k ↦ ge_of_tendsto
      ((PiLp.continuous_apply 2 _ _).tendsto u' |>.comp hφ_lim)
      (Eventually.of_forall fun m ↦ hwm_nn (φ m) k)
    have hy_sum : y = ∑ k : Fin (n + 1), w' k • momentCurve g (x' k) := by
      rw [← hy_eq]
      ext j
      simp only [gglqMomentMap_apply, gglqFullNodes, x', w', WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, momentCurve_apply,
        show ∀ k : Fin (n + 1), n - 1 + k.1 < 2 * n from fun k ↦ by omega,
        show ∀ k : Fin (n + 1), k.1 - 1 < 2 * n from fun k ↦ by omega, ↓reduceDIte]
    have hex_idx : ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Set.Icc a b ∧ nodeIndex a b T ≤ 2 * n - 1 ∧
        ∀ k, w' k ≠ 0 → x' k ∈ T := by
      by_cases hw_pos : ∀ k, 0 < w' k
      · have hx_not_sm : ¬ StrictMono x' := by
          have hfn0 : x' ⟨0, by omega⟩ = a := by simp only [x', gglqFullNodes, ↓reduceIte]
          have hfnn : x' ⟨n, by omega⟩ = b := by simp only [x', gglqFullNodes, hn_ne, ↓reduceIte]
          have hfn_mid : ∀ k : Fin (n - 1), x' ⟨k.1 + 1, by omega⟩ = u' ⟨k.1, by omega⟩ :=
            fun k ↦ by
              have hk' : k.1 < 2 * n := by omega
              simp only [x', gglqFullNodes, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceIte, show k.1 + 1 ≠ n by omega, Nat.add_sub_cancel, hk', ↓reduceDIte,
                max_min_eq_self_of_mem_Icc (hz'_Icc k)]
          intro hx_sm
          apply hu'
          refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, hw_pos⟩
          · have h0lt := hx_sm (show (⟨0, by omega⟩ : Fin (n + 1)) < ⟨k.1 + 1, by omega⟩ from
              Fin.lt_def.mpr (by dsimp; omega))
            have hltn := hx_sm (show (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) < ⟨n, by omega⟩ from
              Fin.lt_def.mpr (by dsimp; omega))
            rw [hfn0, hfn_mid k] at h0lt
            rw [hfn_mid k, hfnn] at hltn
            exact ⟨h0lt, hltn⟩
          · have hlt := hx_sm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) < ⟨j.1 + 1, by omega⟩ from
              Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_right (Fin.lt_def.mp hij) 1))
            rwa [hfn_mid i, hfn_mid j] at hlt
        obtain ⟨i, j, hij, hnot⟩ : ∃ i j, i < j ∧ ¬ x' i < x' j := by
          by_contra hsm
          push Not at hsm
          exact hx_not_sm hsm
        have heq : x' i = x' j := le_antisymm (hx'_mono hij.le) (not_lt.mp hnot)
        let T := (Finset.univ.erase i).image x'
        have hT_Icc : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          exact hx'_Icc k
        have hT_card : T.card ≤ n := Finset.card_image_le.trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
        have haT : a ∈ T := by
          by_cases hi0 : i = ⟨0, by omega⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩,
              by rw [← heq, hi0]; simp only [x', gglqFullNodes, ↓reduceIte]⟩
          · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
              ⟨Ne.symm hi0, Finset.mem_univ _⟩, by simp only [x', gglqFullNodes, ↓reduceIte]⟩
        exact ⟨T, hT_Icc, nodeIndex_le_two_mul_sub_one_of_mem_endpoint hab hT_card (Or.inl haT),
          fun k _ ↦ by
            by_cases hki : k = i
            · exact hki ▸ Finset.mem_image.mpr
                ⟨j, Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩, heq.symm⟩
            · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩⟩
      · obtain ⟨k₀, hk₀⟩ : ∃ k₀, w' k₀ = 0 := by
          by_contra h_all
          push Not at h_all
          exact hw_pos fun k ↦ lt_of_le_of_ne (hw'_nn k) (Ne.symm (h_all k))
        let T := (Finset.univ.erase k₀).image x'
        have hT_Icc : (T : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          exact hx'_Icc k
        have hT_card : T.card ≤ n := Finset.card_image_le.trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]; omega)
        have ha_or_b : a ∈ T ∨ b ∈ T := by
          by_cases hk0 : k₀ = ⟨0, by omega⟩
          · refine Or.inr (Finset.mem_image.mpr ⟨⟨n, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h ↦ by have hv := congrArg Fin.val (h.trans hk0); dsimp at hv; omega,
              Finset.mem_univ _⟩, by simp only [x', gglqFullNodes, hn_ne, ↓reduceIte]⟩)
          · refine Or.inl (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
              ⟨Ne.symm hk0, Finset.mem_univ _⟩, by simp only [x', gglqFullNodes, ↓reduceIte]⟩)
        exact ⟨T, hT_Icc, nodeIndex_le_two_mul_sub_one_of_mem_endpoint hab hT_card ha_or_b,
          fun k hwk ↦ Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr
            ⟨fun heq ↦ hwk (heq ▸ hk₀), Finset.mem_univ k⟩, rfl⟩⟩
    obtain ⟨T, hT_Icc, hidx, hmemT⟩ := hex_idx
    rw [hy_sum] at hy_int
    exact notMem_interior_momentCone_of_nodeIndex_le hn hab hg hT_Icc hidx hmemT hy_int

/-- **Existence and uniqueness of Generalized Gauss--Lobatto Quadrature (GGLQ)**: for `1 ≤ n`,
`a < b`, a Chebyshev system `g : Fin (2 * n) → ℝ → ℝ` on `[a, b]`, and an a.e. positive
integrable weight `ω` on `(a, b]`, there exists a unique `(n + 1)`-point closed quadrature rule
`(x, w)` with strictly positive weights that is weighted exact on
`Submodule.span ℝ (Set.range g)`. -/
theorem existsUnique_gglq {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b) :
    ∃! p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      IsClosedNodes a b p.1 ∧ (∀ k, 0 < p.2 k) ∧
        IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) p.1 p.2 := by
  have hk_sum : (n - 1) + (n + 1) = 2 * n := by omega
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
    {u | (∀ k : Fin (n - 1), u ⟨k.1, by omega⟩ ∈ Set.Ioo a b) ∧
      (∀ i j : Fin (n - 1), i < j → u ⟨i.1, by omega⟩ < u ⟨j.1, by omega⟩) ∧
      (∀ k : Fin (n + 1), 0 < u ⟨n - 1 + k.1, by omega⟩)}
  -- Step 1: continuity and injectivity of `gglqMomentMap` on `U`.
  have hΦ_cont : Continuous (gglqMomentMap a b g) := continuous_gglqMomentMap hn hab.le hg
  have hΦ_inj : Set.InjOn (gglqMomentMap a b g) U := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    let w₁ : Fin (n + 1) → ℝ := fun k ↦ u₁ ⟨n - 1 + k.1, by omega⟩
    let w₂ : Fin (n + 1) → ℝ := fun k ↦ u₂ ⟨n - 1 + k.1, by omega⟩
    have hc₁ := isClosedNodes_gglqFullNodes hn hab hu₁.1 hu₁.2.1
    have hc₂ := isClosedNodes_gglqFullNodes hn hab hu₂.1 hu₂.2.1
    have hcard := card_union_le_two_mul_of_isClosedNodes hab hc₁ hc₂
    have hsum : ∀ j, ∑ k, w₁ k * g j (gglqFullNodes a b u₁ k) =
        ∑ k, w₂ k * g j (gglqFullNodes a b u₂ k) := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) ↦ v j) heq
      have h1 : ∀ k : Fin (n + 1), n - 1 + k.1 < 2 * n := fun k ↦ by omega
      have h2 : ∀ k : Fin (n + 1), k.1 - 1 < 2 * n := fun k ↦ by omega
      simpa only [gglqMomentMap_apply, gglqFullNodes, h1, h2, ↓reduceDIte] using hj
    obtain ⟨hx_eq, hw_eq⟩ := eq_of_sum_eq_of_pos_of_card_union_le hab hg hc₁.strictMono hc₁.mem_Icc
      hc₂.strictMono hc₂.mem_Icc hu₁.2.2 hcard hsum
    ext i
    by_cases hi : i.1 < n - 1
    · have hfn := congrFun hx_eq ⟨i.1 + 1, by omega⟩
      have hi' : i.1 < 2 * n := by omega
      simp only [gglqFullNodes, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≠ n by omega, ↓reduceIte,
        Nat.add_sub_cancel, hi', ↓reduceDIte,
        max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu₁.1 ⟨i.1, hi⟩)),
        max_min_eq_self_of_mem_Icc (Ioo_subset_Icc_self (hu₂.1 ⟨i.1, hi⟩))] at hfn
      exact hfn
    · have hidx : (⟨n - 1 + (i.1 - (n - 1)), by omega⟩ : Fin (2 * n)) = i :=
        Fin.ext (by dsimp; omega)
      simpa [w₁, w₂, hidx] using congrFun hw_eq ⟨i.1 - (n - 1), by omega⟩
  -- Step 2: image lies in `momentCone` and is sequentially closed inside `interior (momentCone)`.
  have hΦ_cone : gglqMomentMap a b g '' U ⊆ momentCone a b g := by
    rintro _ ⟨u, hu, rfl⟩
    have heq : gglqMomentMap a b g u =
        ∑ k : Fin (n + 1), u ⟨n - 1 + k.1, by omega⟩ • momentCurve g (gglqFullNodes a b u k) := by
      ext j
      simp only [gglqMomentMap_apply, gglqFullNodes, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, momentCurve_apply,
        show ∀ k : Fin (n + 1), n - 1 + k.1 < 2 * n from fun k ↦ by omega,
        show ∀ k : Fin (n + 1), k.1 - 1 < 2 * n from fun k ↦ by omega, ↓reduceDIte]
    rw [heq]
    exact sum_smul_momentCurve_mem_momentCone (by omega) g
      (isClosedNodes_gglqFullNodes hn hab hu.1 hu.2.1).mem_Icc hu.2.2
  have hΦ_seqClosed := gglqMomentMap_seqClosed hn hab hg hΦ_cont
  -- Step 3: Invariance of Domain yields `gglqMomentMap a b g '' U = interior (momentCone a b g)`.
  have himg := image_eq_interior_momentCone_of_invariance
    (isOpen_nodeWeightDomain a b hk_sum) (nonempty_nodeWeightDomain hab hk_sum)
    hΦ_cont hΦ_inj hΦ_cone hΦ_seqClosed
  have hmom := weightedMomentVec_mem_interior_momentCone hab hg hω hint
  rw [← himg] at hmom
  -- Step 4: extract the closed rule and conclude uniqueness from `gglq_unique_of_exact`.
  obtain ⟨u, hu, hu_eq⟩ := hmom
  let x : Fin (n + 1) → ℝ := gglqFullNodes a b u
  let w : Fin (n + 1) → ℝ := fun k ↦ u ⟨n - 1 + k.1, by omega⟩
  have hex : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w := by
    rw [isWeightedExactOn_span_iff (by rintro _ ⟨j, rfl⟩; exact hint j)]
    rintro _ ⟨j, rfl⟩
    simpa [gglqMomentMap_apply, gglqFullNodes, x, w,
      show ∀ k : Fin (n + 1), n - 1 + k.1 < 2 * n from fun k ↦ by omega,
      show ∀ k : Fin (n + 1), k.1 - 1 < 2 * n from fun k ↦ by omega] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) ↦ v j) hu_eq)
  refine ⟨(x, w), ⟨isClosedNodes_gglqFullNodes hn hab hu.1 hu.2.1, hu.2.2, hex⟩, ?_⟩
  rintro ⟨y, v⟩ ⟨hy_cl, _, hy_ex⟩
  obtain ⟨h1, h2⟩ := gglq_unique_of_exact hn hab hg hω hint hy_cl
    (isClosedNodes_gglqFullNodes hn hab hu.1 hu.2.1) hy_ex hex
  exact Prod.ext h1 h2

section CanonicalSelectors

variable {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
  (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
  {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
  (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b)

/-- Canonical `n`-point open Generalized Gauss Quadrature nodes for `(g, ω)` on `[a, b]`. -/
noncomputable def ggqNodes : Fin n → ℝ :=
  (Classical.choose (existsUnique_ggq hn hab hg hω hint).exists).1

/-- Canonical `n`-point Generalized Gauss Quadrature weights for `(g, ω)` on `[a, b]`. -/
noncomputable def ggqWeights : Fin n → ℝ :=
  (Classical.choose (existsUnique_ggq hn hab hg hω hint).exists).2

/-- Defining specification of `(ggqNodes, ggqWeights)`. -/
theorem ggq_spec :
    IsOpenNodes a b (ggqNodes hn hab hg hω hint) ∧
      (∀ k, 0 < ggqWeights hn hab hg hω hint k) ∧
      IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g))
        (ggqNodes hn hab hg hω hint) (ggqWeights hn hab hg hω hint) :=
  Classical.choose_spec (existsUnique_ggq hn hab hg hω hint).exists

/-- The canonical GGQ nodes form an open node configuration on `(a, b)`. -/
theorem ggqNodes_isOpenNodes : IsOpenNodes a b (ggqNodes hn hab hg hω hint) :=
  (ggq_spec hn hab hg hω hint).1

/-- The canonical GGQ weights are strictly positive. -/
theorem ggqWeights_pos (k : Fin n) : 0 < ggqWeights hn hab hg hω hint k :=
  (ggq_spec hn hab hg hω hint).2.1 k

/-- The canonical GGQ rule is weighted exact on `Submodule.span ℝ (Set.range g)`. -/
theorem isWeightedExactOn_ggq :
    IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g))
      (ggqNodes hn hab hg hω hint) (ggqWeights hn hab hg hω hint) :=
  (ggq_spec hn hab hg hω hint).2.2

/-- Uniqueness identification for `(ggqNodes, ggqWeights)`. -/
theorem ggq_eq {x w : Fin n → ℝ} (hx : IsOpenNodes a b x)
    (hex : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    x = ggqNodes hn hab hg hω hint ∧ w = ggqWeights hn hab hg hω hint :=
  ggq_unique_of_exact hn hab hg hω hint hx.strictMono hx.mem_Icc
    (ggqNodes_isOpenNodes hn hab hg hω hint).strictMono
    (ggqNodes_isOpenNodes hn hab hg hω hint).mem_Icc
    hex (isWeightedExactOn_ggq hn hab hg hω hint)

/-- Canonical `(n + 1)`-point closed Generalized Gauss--Lobatto Quadrature nodes for `(g, ω)` on
`[a, b]`. -/
noncomputable def gglqNodes : Fin (n + 1) → ℝ :=
  (Classical.choose (existsUnique_gglq hn hab hg hω hint).exists).1

/-- Canonical `(n + 1)`-point Generalized Gauss--Lobatto Quadrature weights for `(g, ω)` on
`[a, b]`. -/
noncomputable def gglqWeights : Fin (n + 1) → ℝ :=
  (Classical.choose (existsUnique_gglq hn hab hg hω hint).exists).2

/-- Defining specification of `(gglqNodes, gglqWeights)`. -/
theorem gglq_spec :
    IsClosedNodes a b (gglqNodes hn hab hg hω hint) ∧
      (∀ k, 0 < gglqWeights hn hab hg hω hint k) ∧
      IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g))
        (gglqNodes hn hab hg hω hint) (gglqWeights hn hab hg hω hint) :=
  Classical.choose_spec (existsUnique_gglq hn hab hg hω hint).exists

/-- The canonical GGLQ nodes form a closed node configuration on `[a, b]`. -/
theorem gglqNodes_isClosedNodes : IsClosedNodes a b (gglqNodes hn hab hg hω hint) :=
  (gglq_spec hn hab hg hω hint).1

/-- The leftmost canonical GGLQ node equals `a`. -/
@[simp]
theorem gglqNodes_zero : gglqNodes hn hab hg hω hint 0 = a :=
  (gglqNodes_isClosedNodes hn hab hg hω hint).left_eq

/-- The rightmost canonical GGLQ node equals `b`. -/
@[simp]
theorem gglqNodes_last : gglqNodes hn hab hg hω hint (Fin.last n) = b :=
  (gglqNodes_isClosedNodes hn hab hg hω hint).right_eq

/-- The canonical GGLQ weights are strictly positive. -/
theorem gglqWeights_pos (k : Fin (n + 1)) : 0 < gglqWeights hn hab hg hω hint k :=
  (gglq_spec hn hab hg hω hint).2.1 k

/-- The canonical GGLQ rule is weighted exact on `Submodule.span ℝ (Set.range g)`. -/
theorem isWeightedExactOn_gglq :
    IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g))
      (gglqNodes hn hab hg hω hint) (gglqWeights hn hab hg hω hint) :=
  (gglq_spec hn hab hg hω hint).2.2

/-- Uniqueness identification for `(gglqNodes, gglqWeights)`. -/
theorem gglq_eq {x w : Fin (n + 1) → ℝ} (hx : IsClosedNodes a b x)
    (hex : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    x = gglqNodes hn hab hg hω hint ∧ w = gglqWeights hn hab hg hω hint :=
  gglq_unique_of_exact hn hab hg hω hint hx (gglqNodes_isClosedNodes hn hab hg hω hint)
    hex (isWeightedExactOn_gglq hn hab hg hω hint)

end CanonicalSelectors

end Existence

/-! ### Concrete Unit-Interval Evaluations and Sharpness Bounds -/

section UnitEvaluations

/-- The affine basis `![fun _ ↦ 1, id]` forms a Chebyshev system on `[0, 1]`. -/
theorem isChebyshevSystemOn_const_id :
    IsChebyshevSystemOn (0 : ℝ) 1 ![fun _ ↦ 1, id] := by
  have heq : (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ) = fun (j : Fin 2) x ↦ x ^ (j : ℕ) := by
    ext j x
    fin_cases j <;> simp
  rw [heq]
  exact (isC1ChebyshevSystemOn_monomial 0 1 2).toIsChebyshevSystemOn

/-- Each basis function in `![fun _ ↦ 1, id]` is interval-integrable against weight `1` on
`[0, 1]`. -/
theorem intervalIntegrable_const_id (j : Fin 2) :
    IntervalIntegrable (fun t ↦ (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ) j t * (1 : ℝ)) volume 0 1 := by
  fin_cases j
  · simp [intervalIntegrable_const]
  · simp

private theorem exact_midpoint_const_id :
    IsWeightedExactOn (0 : ℝ) 1 (fun _ ↦ 1)
      (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ))) ![1 / 2] ![1] := by
  rw [isWeightedExactOn_span_iff]
  · rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro _ ⟨j, rfl⟩
    exact intervalIntegrable_const_id j

private theorem exact_trapezoidal_const_id :
    IsWeightedExactOn (0 : ℝ) 1 (fun _ ↦ 1)
      (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ)))
      ![0, 1] ![1 / 2, 1 / 2] := by
  rw [isWeightedExactOn_span_iff]
  · rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp; norm_num
  · rintro _ ⟨j, rfl⟩
    exact intervalIntegrable_const_id j

private lemma isOpenNodes_half_unit : IsOpenNodes (0 : ℝ) 1 ![1 / 2] :=
  isOpenNodes_iff.mpr ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun k ↦ by fin_cases k; exact ⟨by norm_num, by norm_num⟩⟩

private lemma isClosedNodes_zero_one : IsClosedNodes (0 : ℝ) 1 ![0, 1] :=
  isClosedNodes_iff.mpr ⟨le_rfl, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num,
    rfl, rfl⟩

/-- For `n = 1`, `[a, b] = [0, 1]`, `ω = 1`, and `{1, id}`, the canonical GGQ nodes are
`![1 / 2]`. -/
theorem ggqNodes_const_id_unit :
    ggqNodes (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
      (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id = ![1 / 2] :=
  (ggq_eq (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
    (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id
    isOpenNodes_half_unit exact_midpoint_const_id).1.symm

/-- For `n = 1`, `[a, b] = [0, 1]`, `ω = 1`, and `{1, id}`, the canonical GGQ weights are
`![1]`. -/
theorem ggqWeights_const_id_unit :
    ggqWeights (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
      (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id = ![1] :=
  (ggq_eq (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
    (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id
    isOpenNodes_half_unit exact_midpoint_const_id).2.symm

/-- For `n = 1`, `[a, b] = [0, 1]`, `ω = 1`, and `{1, id}`, the canonical GGLQ nodes are
`![0, 1]`. -/
theorem gglqNodes_const_id_unit :
    gglqNodes (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
      (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id = ![0, 1] :=
  (gglq_eq (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
    (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id
    isClosedNodes_zero_one exact_trapezoidal_const_id).1.symm

/-- For `n = 1`, `[a, b] = [0, 1]`, `ω = 1`, and `{1, id}`, the canonical GGLQ weights are
`![1 / 2, 1 / 2]`. -/
theorem gglqWeights_const_id_unit :
    gglqWeights (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
      (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id = ![1 / 2, 1 / 2] :=
  (gglq_eq (n := 1) le_rfl zero_lt_one isChebyshevSystemOn_const_id
    (Eventually.of_forall fun _ ↦ zero_lt_one) intervalIntegrable_const_id
    isClosedNodes_zero_one exact_trapezoidal_const_id).2.symm

/-- Sharpness bound: no `0`-node rule is exact for `span {1, id}` on `[0, 1]`. -/
theorem not_exists_isWeightedExactOn_zero_const_id :
    ¬ ∃ (x w : Fin 0 → ℝ), IsWeightedExactOn (0 : ℝ) 1 (fun _ ↦ 1)
      (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ))) x w := by
  rintro ⟨x, w, hex⟩
  have h1 := hex.apply (Submodule.subset_span (Set.mem_range_self 0))
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_ne_one] at h1

/-- Sharpness bound: no `1`-node closed rule is exact for `span {1, id}` on `[0, 1]`. -/
theorem not_exists_isClosedNodes_isWeightedExactOn_one_const_id :
    ¬ ∃ (x w : Fin 1 → ℝ), IsClosedNodes (0 : ℝ) 1 x ∧ IsWeightedExactOn (0 : ℝ) 1 (fun _ ↦ 1)
      (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ))) x w := by
  rintro ⟨x, _, hcl, _⟩
  have h2 := hcl.two_le
  omega

end UnitEvaluations

end PaperLib.Quadrature
