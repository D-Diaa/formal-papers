module

public import PaperLib.Analysis.Approximation.ChebyshevSpline
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Uniform Lattice Sampling for Chebyshevian and Exponential Splines

Schoenberg–Whitney lattice node selection on uniform integer knot grids, uniform compact-phase
$L^2$-sampling inequalities on `(0, L)` and on `ℝ` for real and complex Chebyshevian spline spaces
(including shift-invariant complex exponential splines), and concrete positive/negative witnesses.

## Main declarations

* `Real.exists_schoenbergWhitney_lattice_nodes`: Nyquist-density existence of Schoenberg–Whitney
  lattice nodes `θ + a * k i` on the uniform integer knot grid `0, 1, ..., L`.
* `Real.exists_uniform_chebyshevSpline_sampling_bound`,
  `Complex.exists_uniform_chebyshevSpline_sampling_bound`: phase-uniform $L^2$-sampling inequality
  on `(0, L)`.
* `Complex.exists_uniform_chebyshevSpline_sampling_bound_univ`,
  `Complex.exists_uniform_expSpline_sampling_bound_univ`: global phase-uniform $L^2$-sampling
  inequalities on `ℝ`.
* `Real.chebyshevSpline_exp_witness`, `Real.not_isChebyshevSplineOn_step_witness`: concrete
  positive and negative witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace Real

/-! ### 1. Uniform Lattice Node Selection and Compact-Phase $L^2$-Sampling -/

section Sampling

private lemma card_fin_filter_Ico {N : ℕ} {a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  rw [Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩, rfl⟩), Nat.card_Ico]

/-- On the uniform integer knot grid `0, 1, ..., L`, if the step size `a > 0` satisfies the
Nyquist-type density conditions `n - d < 1 / a` and `chebyshevSplineDim n L d < L / a`, then for
every phase `θ : ℝ` there exist `chebyshevSplineDim n L d` strictly increasing lattice points
`θ + a * k i` satisfying the Schoenberg–Whitney interlacing condition. -/
theorem exists_schoenbergWhitney_lattice_nodes {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {a : ℝ} (ha : 0 < a) (hstep : ((n - d : ℕ) : ℝ) < 1 / a)
    (hdim : (chebyshevSplineDim n L d : ℝ) < (L : ℝ) / a) (θ : ℝ) :
    ∃ k : Fin (chebyshevSplineDim n L d) → ℤ, StrictMono k ∧
      ∀ i : Fin (chebyshevSplineDim n L d),
        chebyshevSplineKnots (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) n d i.1 < θ + a * (k i : ℝ) ∧
        θ + a * (k i : ℝ) <
          chebyshevSplineKnots (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) n d (i.1 + n) := by
  classical
  let N := chebyshevSplineDim n L d
  let κ : Fin (L + 1) → ℝ := fun r ↦ (r.1 : ℝ)
  have hblk : ∀ (r s : ℝ) (K : ℕ), (K : ℝ) < s / a →
      ∀ j ∈ Finset.Ico (⌊(r - θ) / a⌋ + 1) (⌊(r - θ) / a⌋ + 1 + (K : ℤ)),
        r < θ + a * (j : ℝ) ∧ θ + a * (j : ℝ) < r + s := fun r s K hK j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have h1 : (r - θ) / a < (j : ℝ) :=
      lt_of_lt_of_le (Int.lt_floor_add_one _) (by exact_mod_cast hj1)
    have h2 : (j : ℝ) ≤ (r - θ) / a + (K : ℝ) := by
      have : (j : ℝ) ≤ (⌊(r - θ) / a⌋ : ℝ) + (K : ℝ) := by
        exact_mod_cast (by omega : j ≤ ⌊(r - θ) / a⌋ + (K : ℤ))
      linarith [Int.floor_le ((r - θ) / a)]
    have hKa : a * (K : ℝ) < s := by
      have := (mul_lt_mul_iff_right₀ ha).mpr hK; rwa [mul_div_cancel₀ _ ha.ne'] at this
    exact ⟨by have := (div_lt_iff₀ ha).mp h1; nlinarith,
      by have := mul_le_mul_of_nonneg_left h2 ha.le
         rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this; linarith⟩
  let U_r : Fin L → Finset ℤ := fun r ↦
    Finset.Ico (⌊((r.1 : ℝ) - θ) / a⌋ + 1) (⌊((r.1 : ℝ) - θ) / a⌋ + 1 + ((n - d : ℕ) : ℤ))
  have hU_mem : ∀ (r : Fin L) (j : ℤ), j ∈ U_r r →
      (r.1 : ℝ) < θ + a * (j : ℝ) ∧ θ + a * (j : ℝ) < (r.1 : ℝ) + 1 :=
    fun r j hj ↦ hblk (r.1 : ℝ) 1 (n - d) hstep j hj
  have hU_card : ∀ r : Fin L, (U_r r).card = n - d := fun r ↦ by simp [U_r, Int.card_Ico]
  have hU_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → Disjoint (U_r r₁) (U_r r₂) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := hU_mem r₁ j hj1; have h2 := hU_mem r₂ j hj2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · linarith [show (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) by exact_mod_cast hlt]
      · linarith [show (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) by exact_mod_cast hgt]
  let U : Finset ℤ := Finset.univ.biUnion U_r
  have hU_tot : U.card = L * (n - d) := by
    rw [Finset.card_biUnion fun r₁ _ r₂ _ h ↦ hU_disj r₁ r₂ h]; simp [hU_card]
  let Q : Finset ℤ := Finset.Ico (⌊(0 - θ) / a⌋ + 1) (⌊(0 - θ) / a⌋ + 1 + (N : ℤ))
  let P : Finset ℤ := U ∪ Q
  have hP_mem : ∀ j ∈ P, 0 < θ + a * (j : ℝ) ∧ θ + a * (j : ℝ) < (L : ℝ) := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hU | hQ
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hU; have hm := hU_mem r j hr
      have hrL : (r.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast r.isLt
      exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) hm.1, lt_of_lt_of_le hm.2 hrL⟩
    · simpa using hblk 0 (L : ℝ) N hdim j hQ
  have hUN : U.card ≤ N := by
    rw [hU_tot]; simp only [N, chebyshevSplineDim_def]
    have : L * (n - d) = (n - d) + (L - 1) * (n - d) := by
      conv_lhs => rw [show L = 1 + (L - 1) by omega, Nat.add_mul, one_mul]
    omega
  have hdiff : N - U.card ≤ (P \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_union_left : U ⊆ P)]
    have hNP : N ≤ P.card :=
      (by simp [Q, Int.card_Ico] : Q.card = N) ▸ Finset.card_le_card Finset.subset_union_right
    exact Nat.sub_le_sub_right hNP U.card
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff
  let S : Finset ℤ := U ∪ T
  have hS_card : S.card = N := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hT_sub), hT_card]; omega
  let k : Fin N ↪o ℤ := S.orderEmbOfFin hS_card
  have hk_mem : ∀ i : Fin N, k i ∈ P := fun i ↦
    Finset.union_subset Finset.subset_union_left (hT_sub.trans Finset.sdiff_subset)
      (Finset.orderEmbOfFin_mem S hS_card i)
  have hbi_card : ∀ (p q : ℕ), p ≤ q → q ≤ L →
      ((Finset.univ.filter fun r : Fin L ↦ p ≤ r.1 ∧ r.1 < q).biUnion U_r).card =
        (q - p) * (n - d) := fun p q _ hqL ↦ by
    rw [Finset.card_biUnion fun r₁ _ r₂ _ h ↦ hU_disj r₁ r₂ h]
    simp [hU_card, card_fin_filter_Ico hqL]
  refine ⟨k, k.strictMono, fun i ↦ ⟨?_, ?_⟩⟩
  · by_cases hi : i.1 < n
    · rw [chebyshevSplineKnots_of_lt κ hi]; simpa [κ] using (hP_mem _ (hk_mem i)).1
    · have hi_lt : i.1 < n + (L - 1) * (n - d) := i.2
      have hnd : 0 < n - d := by
        by_contra h0; push Not at h0
        have := i.2
        simp only [chebyshevSplineDim_def, Nat.le_zero.mp h0, mul_zero, add_zero] at this
        omega
      let q := (i.1 - n) / (n - d) + 1
      have hq_ge : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
      have hqL : q < L + 1 := by
        have := (Nat.div_lt_iff_lt_mul hnd).mpr (show i.1 - n < (L - 1) * (n - d) by omega)
        omega
      rw [chebyshevSplineKnots_mid κ (not_lt.mp hi) i.2 hqL]; dsimp only [κ]
      by_contra hle; push Not at hle
      let R := (Finset.univ.filter fun r : Fin L ↦ q ≤ r.1 ∧ r.1 < L).biUnion U_r
      have hR_sub : R ⊆ (Finset.univ.filter fun l : Fin N ↦ i.1 + 1 ≤ l.1 ∧ l.1 < N).image k := by
        intro j hj; obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hj
        have hjS : j ∈ S :=
          Finset.subset_union_left (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hjr⟩)
        obtain ⟨l, hl⟩ := (S.orderIsoOfFin hS_card).surjective ⟨j, hjS⟩
        have hkl : k l = j := congrArg Subtype.val hl
        refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, l.isLt⟩, hkl⟩
        have hrq : (q : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.1
        have hkj : (k l : ℝ) = (j : ℝ) := by exact_mod_cast hkl
        have hle' : θ + a * (k i : ℝ) ≤ (q : ℝ) := by simpa [q] using hle
        have hkl_gt : k i < k l := by
          exact_mod_cast (by nlinarith [(hU_mem r j hjr).1, hkj, hle', hrq, ha] :
            (k i : ℝ) < (k l : ℝ))
        exact k.strictMono.lt_iff_lt.mp hkl_gt
      have hle_c := Finset.card_le_card hR_sub
      rw [hbi_card q L (by omega) le_rfl, Finset.card_image_of_injective _ k.injective,
        card_fin_filter_Ico le_rfl] at hle_c
      have hdiv_le : (q - 1) * (n - d) ≤ i.1 - n := by
        simpa [q] using Nat.div_mul_le_self (i.1 - n) (n - d)
      have hmul : (L - 1) * (n - d) = (q - 1) * (n - d) + (L - q) * (n - d) := by
        rw [← Nat.add_mul]; congr 1; omega
      simp only [N, chebyshevSplineDim_def] at hle_c; omega
  · by_cases hi : N ≤ i.1 + n
    · rw [chebyshevSplineKnots_of_ge κ hi]; exact (hP_mem _ (hk_mem i)).2
    · push Not at hi
      have hnd : 0 < n - d := by
        by_contra h0; push Not at h0
        simp only [N, chebyshevSplineDim_def, Nat.le_zero.mp h0, mul_zero, add_zero] at hi; omega
      let q' := i.1 / (n - d) + 1
      have hq'L : q' < L + 1 := by
        have := (Nat.div_lt_iff_lt_mul hnd).mpr
          (show i.1 < (L - 1) * (n - d) by simp only [N, chebyshevSplineDim_def] at hi; omega)
        omega
      rw [chebyshevSplineKnots_mid κ (by omega) hi (by rw [Nat.add_sub_cancel]; exact hq'L)]
      simp only [Nat.add_sub_cancel]; dsimp only [κ]
      by_contra hge; push Not at hge
      let Ls := (Finset.univ.filter fun r : Fin L ↦ 0 ≤ r.1 ∧ r.1 < q').biUnion U_r
      have hLs_sub : Ls ⊆ (Finset.univ.filter fun l : Fin N ↦ 0 ≤ l.1 ∧ l.1 < i.1).image k := by
        intro j hj; obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hj
        have hjS : j ∈ S :=
          Finset.subset_union_left (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hjr⟩)
        obtain ⟨l, hl⟩ := (S.orderIsoOfFin hS_card).surjective ⟨j, hjS⟩
        have hkl : k l = j := congrArg Subtype.val hl
        refine Finset.mem_image.mpr
          ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩, hkl⟩
        have hrq : (r.1 : ℝ) + 1 ≤ (q' : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.2
        have hkj : (k l : ℝ) = (j : ℝ) := by exact_mod_cast hkl
        have hge' : (q' : ℝ) ≤ θ + a * (k i : ℝ) := by simpa [q'] using hge
        have hkl_lt : k l < k i := by
          exact_mod_cast (by nlinarith [(hU_mem r j hjr).2, hkj, hge', hrq, ha] :
            (k l : ℝ) < (k i : ℝ))
        exact k.strictMono.lt_iff_lt.mp hkl_lt
      have hle_c := Finset.card_le_card hLs_sub
      rw [hbi_card 0 q' (Nat.zero_le _) (by omega), Finset.card_image_of_injective _ k.injective,
        card_fin_filter_Ico i.isLt.le, Nat.sub_zero, Nat.sub_zero] at hle_c
      have hgt_i : i.1 < q' * (n - d) := by
        simpa [q', mul_comm] using Nat.lt_mul_div_succ i.1 hnd
      omega

private lemma ae_eq_biUnion_unit_Ioo (L : ℕ) :
    (⋃ r ∈ (Finset.univ : Finset (Fin L)), Ioo (r.1 : ℝ) ((r.1 : ℝ) + 1)) =ᵐ[volume]
      Ioo (0 : ℝ) (L : ℝ) := by
  have hsub : (⋃ r ∈ (Finset.univ : Finset (Fin L)), Ioo (r.1 : ℝ) ((r.1 : ℝ) + 1)) ⊆
      Ioo (0 : ℝ) (L : ℝ) := by
    intro x hx; obtain ⟨r, _, h1, h2⟩ := mem_iUnion₂.mp hx
    exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) h1,
      lt_of_lt_of_le h2 (by exact_mod_cast Nat.succ_le_of_lt r.isLt)⟩
  have hdiff : Ioo (0 : ℝ) (L : ℝ) \
      (⋃ r ∈ (Finset.univ : Finset (Fin L)), Ioo (r.1 : ℝ) ((r.1 : ℝ) + 1)) ⊆
      (Finset.univ.image fun r : Fin L ↦ (r.1 : ℝ) : Set ℝ) := by
    intro x ⟨hx, hnot⟩
    have hk_lt : ⌊x⌋₊ < L := (Nat.floor_lt hx.1.le).mpr hx.2
    have hxeq : x = (⌊x⌋₊ : ℝ) := by
      by_contra hne
      exact hnot (mem_iUnion₂.mpr ⟨⟨⌊x⌋₊, hk_lt⟩, Finset.mem_univ _,
        lt_of_le_of_ne (Nat.floor_le hx.1.le) (Ne.symm hne), Nat.lt_floor_add_one x⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨⌊x⌋₊, hk_lt⟩, Finset.mem_univ _, hxeq.symm⟩)
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty,
     measure_mono_null hdiff ((Finset.finite_toSet _).measure_zero volume)⟩

private lemma integrableOn_sq_of_isChebyshevSplineOn {n L d : ℕ} {u : Fin n → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) (Icc (0 : ℝ) (L : ℝ))) {f : ℝ → ℝ}
    (hf : IsChebyshevSplineOn u (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) d f) :
    IntegrableOn (fun x ↦ (f x) ^ 2) (Ioo (0 : ℝ) (L : ℝ)) := by
  rw [← integrableOn_congr_set_ae (ae_eq_biUnion_unit_Ioo L)]
  refine integrableOn_finset_iUnion.mpr fun r _ ↦ ?_
  obtain ⟨c, hc⟩ := hf.2 r
  have hcc : Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) ⊆ Icc (0 : ℝ) (L : ℝ) :=
    Icc_subset_Icc (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt r.isLt)
  have hcell : ContinuousOn (fun x ↦ (∑ i, c i * u i x) ^ 2) (Icc (r.1 : ℝ) ((r.1 : ℝ) + 1)) :=
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ((hcont i).mono hcc)).pow 2
  exact (hcell.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun x hx ↦ by rw [hc (by simpa using hx)]) measurableSet_Ioo

private lemma summable_lattice_Ioo {a L : ℝ} (ha : 0 < a) (θ : ℝ) (g : ℝ → ℝ) :
    Summable fun j : ℤ ↦ if θ + a * (j : ℝ) ∈ Ioo 0 L then g (θ + a * (j : ℝ)) else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.Icc ⌊-θ / a⌋ ⌈(L - θ) / a⌉) fun j hj ↦ ?_
  rw [ite_eq_right]; intro hmem; apply hj; rw [Finset.mem_Icc]
  exact ⟨(Int.floor_lt.mpr (by rw [div_lt_iff₀ ha]; linarith [hmem.1])).le,
    (Int.lt_ceil.mpr (by rw [lt_div_iff₀ ha]; linarith [hmem.2])).le⟩

/-- **Uniform compact-phase $L^2$-sampling inequality for real Chebyshevian splines**: on the
uniform integer knot grid `0, 1, ..., L`, under the Nyquist density conditions `n - d < 1 / a` and
`chebyshevSplineDim n L d < L / a`, there exists a phase-independent constant `C > 0` bounding
`∫ x in Ioo 0 L, (f x) ^ 2` by `C` times the sum of squared samples on `(θ + a ℤ) ∩ (0, L)`. -/
theorem exists_uniform_chebyshevSpline_sampling_bound {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {a : ℝ} (ha : 0 < a) (hstep : ((n - d : ℕ) : ℝ) < 1 / a)
    (hdim : (chebyshevSplineDim n L d : ℝ) < (L : ℝ) / a)
    {u : Fin n → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo (0 : ℝ) (L : ℝ)))
    (hcont : ∀ i, ContinuousOn (u i) (Icc (0 : ℝ) (L : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (f : ℝ → ℝ),
      IsChebyshevSplineOn u (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) d f →
      ∫ x in Ioo (0 : ℝ) (L : ℝ), (f x) ^ 2 ≤
        C * ∑' j : ℤ,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0 := by
  classical
  let N := chebyshevSplineDim n L d
  let κ : Fin (L + 1) → ℝ := fun r ↦ (r.1 : ℝ)
  have hκ : StrictMono κ := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hu' : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) := by
    simpa [κ] using hu
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by simp only [N, chebyshevSplineDim_def]; omega⟩, Finset.mem_univ _⟩
  have := chebyshevSplineSubspace_finiteDimensional hL hd hdn hκ hu'
  let b := Module.finBasisOfFinrankEq ℝ (chebyshevSplineSubspace u κ d)
    (chebyshevSplineSubspace_finrank hL hd hdn hκ hu')
  choose φ hφ_sp hφ_eq using fun l : Fin N ↦ (b l).2
  have hφ_int : ∀ l : Fin N, IntegrableOn (fun x ↦ (φ l x) ^ 2) (Ioo (0 : ℝ) (L : ℝ)) :=
    fun l ↦ integrableOn_sq_of_isChebyshevSplineOn hcont (hφ_sp l)
  have hrepr : ∀ (f : ℝ → ℝ) (hf : IsChebyshevSplineOn u κ d f) x
      (hx : x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)),
      f x = ∑ l : Fin N,
        b.repr ⟨fun t ↦ f t.1, hf.restrict_mem_chebyshevSplineSubspace⟩ l * φ l x :=
    fun f hf x hx ↦ by
      have hv := congrFun (congrArg Subtype.val
        (b.sum_repr ⟨fun t ↦ f t.1, hf.restrict_mem_chebyshevSplineSubspace⟩)) ⟨x, hx⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hφ_eq] at hv
      exact hv.symm
  let K : ℝ := (∑ l : Fin N, ∫ x in Ioo (0 : ℝ) (L : ℝ), (φ l x) ^ 2) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ l : Fin N, ∫ x in Ioo (0 : ℝ) (L : ℝ), (φ l x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hloc : ∀ θ₀ ∈ Icc (0 : ℝ) a, ∃ δ > 0, ∃ B : ℝ, 0 ≤ B ∧
      ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), ∀ (f : ℝ → ℝ) (hf : IsChebyshevSplineOn u κ d f),
        ∑ l : Fin N, (b.repr ⟨fun x ↦ f x.1, hf.restrict_mem_chebyshevSplineSubspace⟩ l) ^ 2 ≤
          B * ∑' j : ℤ,
            if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0 := by
    intro θ₀ _
    obtain ⟨k, hk_mono, hk_sw⟩ := exists_schoenbergWhitney_lattice_nodes hL hd hdn ha hstep hdim θ₀
    let gap : Fin N → ℝ := fun i ↦ min (θ₀ + a * (k i : ℝ) - chebyshevSplineKnots κ n d i.1)
      (chebyshevSplineKnots κ n d (i.1 + n) - (θ₀ + a * (k i : ℝ)))
    let δ : ℝ := (Finset.univ.inf' hne gap) / 2
    have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦
      lt_min (sub_pos.mpr (hk_sw i).1) (sub_pos.mpr (hk_sw i).2))
    have hsw_nbhd : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ i : Fin N,
        chebyshevSplineKnots κ n d i.1 < θ + a * (k i : ℝ) ∧
        θ + a * (k i : ℝ) < chebyshevSplineKnots κ n d (i.1 + n) := fun θ hθ i ↦ by
      have hle : 2 * δ ≤ gap i := by
        have := Finset.inf'_le gap (Finset.mem_univ i); dsimp [δ]; linarith
      exact ⟨by linarith [le_trans hle (min_le_left _ _), hθ.1],
        by linarith [le_trans hle (min_le_right _ _), hθ.2]⟩
    let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun θ i l ↦ φ l (θ + a * (k i : ℝ))
    have hM_cont : ∀ i l : Fin N, ContinuousOn (fun θ ↦ M θ i l) (Icc (θ₀ - δ) (θ₀ + δ)) :=
      fun i l ↦ ((hφ_sp l).1 hd).continuousOn.comp (continuousOn_id.add continuousOn_const)
        fun θ hθ ↦ mem_Ioo_of_schoenbergWhitney hd hdn hκ (hsw_nbhd θ hθ) i
    have hM_det : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), (M θ).det ≠ 0 := fun θ hθ hdet ↦ by
      obtain ⟨α, hα_ne, hα_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let g : ℝ → ℝ := ∑ l : Fin N, α l • φ l
      have hg_sp : IsChebyshevSplineOn u κ d g := by
        have : ∀ s : Finset (Fin N), IsChebyshevSplineOn u κ d (∑ l ∈ s, α l • φ l) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simpa using isChebyshevSplineOn_zero u κ d
          | insert x s hx ih => rw [Finset.sum_insert hx]; exact ((hφ_sp x).smul _).add ih
        exact this Finset.univ
      have hg_all := hu'.chebyshevSpline_eq_zero_of_eval_eq_zero hL hd hdn hκ
        (fun _ _ h ↦ by linarith [mul_lt_mul_of_pos_left (Int.cast_lt.mpr (hk_mono h)) ha])
        (hsw_nbhd θ hθ) hg_sp fun i ↦ by
          have hi := congrFun hα_zero i
          simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at hi
          simpa [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      have hlin : ∑ l : Fin N, α l • b l = 0 := by
        ext ⟨x, hx⟩; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, hφ_eq]
        simpa [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg_all x hx
      exact hα_ne (funext fun l ↦ by
        simpa [Finsupp.single_apply] using congrArg (fun v ↦ b.repr v l) hlin)
    have hdet_cont : ContinuousOn (fun θ ↦ (M θ).det) (Icc (θ₀ - δ) (θ₀ + δ)) := by
      simp_rw [Matrix.det_apply]
      exact continuousOn_finsetSum _ fun _ _ ↦
        (continuousOn_finsetProd _ fun _ _ ↦ hM_cont _ _).const_smul _
    have hadj_cont : ∀ l i : Fin N, ContinuousOn (fun θ ↦ (M θ).adjugate l i)
        (Icc (θ₀ - δ) (θ₀ + δ)) := fun l i ↦ by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuousOn_finsetSum _ fun σ _ ↦
        (continuousOn_finsetProd _ fun r _ ↦ ?_).const_smul _
      by_cases hr : σ r = i <;> [
        (simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact continuousOn_const);
        (simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hM_cont _ _)]
    let Sfn : ℝ → ℝ := fun θ ↦ ∑ l : Fin N, ∑ i : Fin N, ((M θ)⁻¹ l i) ^ 2
    have hS_cont : ContinuousOn Sfn (Icc (θ₀ - δ) (θ₀ + δ)) :=
      continuousOn_finsetSum _ fun l _ ↦ continuousOn_finsetSum _ fun i _ ↦
        (((hdet_cont.inv₀ hM_det).mul (hadj_cont l i)).congr fun θ _ ↦ by
          simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']).pow 2
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_cont
    refine ⟨δ, hδ_pos, max B 0, le_max_right _ _, fun θ hθ f hf ↦ ?_⟩
    have hθ_cc : θ ∈ Icc (θ₀ - δ) (θ₀ + δ) := Ioo_subset_Icc_self hθ
    let α : Fin N → ℝ := b.repr ⟨fun x ↦ f x.1, hf.restrict_mem_chebyshevSplineSubspace⟩
    have hα_eq : α = (M θ)⁻¹.mulVec (fun i ↦ f (θ + a * (k i : ℝ))) := by
      have hMα : (M θ).mulVec α = fun i ↦ f (θ + a * (k i : ℝ)) := funext fun i ↦ by
        rw [hrepr f hf _ (mem_Ioo_of_schoenbergWhitney hd hdn hκ (hsw_nbhd θ hθ_cc) i)]
        simp [Matrix.mulVec, dotProduct, M, α, mul_comm]
      rw [← hMα, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hM_det θ hθ_cc)), Matrix.one_mulVec]
    have hsum_α : ∑ l : Fin N, (α l) ^ 2 ≤ Sfn θ * ∑ i : Fin N, (f (θ + a * (k i : ℝ))) ^ 2 := by
      calc ∑ l : Fin N, (α l) ^ 2
          = ∑ l : Fin N, (∑ i : Fin N, (M θ)⁻¹ l i * f (θ + a * (k i : ℝ))) ^ 2 :=
            Finset.sum_congr rfl fun l _ ↦ by rw [congrFun hα_eq l]; rfl
        _ ≤ ∑ l : Fin N, (∑ i : Fin N, ((M θ)⁻¹ l i) ^ 2) *
              (∑ i : Fin N, (f (θ + a * (k i : ℝ))) ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = Sfn θ * ∑ i : Fin N, (f (θ + a * (k i : ℝ))) ^ 2 := by rw [← Finset.sum_mul]
    have hfin_le : ∑ i : Fin N, (f (θ + a * (k i : ℝ))) ^ 2 ≤
        ∑' j : ℤ,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0 := by
      have h1 : ∑ i : Fin N, (f (θ + a * (k i : ℝ))) ^ 2 = ∑ j ∈ Finset.univ.image k,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hk_mono.injective h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm : θ + a * (k i : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) := by
          simpa [κ] using mem_Ioo_of_schoenbergWhitney hd hdn hκ (hsw_nbhd θ hθ_cc) i
        simp [hm]
      rw [h1]; exact (summable_lattice_Ioo ha θ fun x ↦ (f x) ^ 2).sum_le_tsum _ fun j _ ↦ by
        split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    exact le_trans hsum_α (mul_le_mul
      (le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hB θ hθ_cc))
        (le_max_left _ _))
      hfin_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_max_right _ _))
  choose δ hδ B hB hB_bound using fun θ₀ : Icc (0 : ℝ) a ↦ hloc θ₀.1 θ₀.2
  obtain ⟨F, hF_sub, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun θ₀ ↦
    if h : θ₀ ∈ Icc (0 : ℝ) a then Ioo (θ₀ - δ ⟨θ₀, h⟩) (θ₀ + δ ⟨θ₀, h⟩) else ∅)
    fun θ₀ hθ₀ ↦ by
      rw [dite_eq_left hθ₀]
      exact Ioo_mem_nhds (by linarith [hδ ⟨θ₀, hθ₀⟩]) (by linarith [hδ ⟨θ₀, hθ₀⟩])
  let Bmax : ℝ := max 1 (∑ θ₀ ∈ F, if h : θ₀ ∈ Icc (0 : ℝ) a then B ⟨θ₀, h⟩ else 0)
  refine ⟨K * Bmax, mul_pos hK_pos (lt_of_lt_of_le one_pos (le_max_left _ _)), fun θ f hf ↦ ?_⟩
  let q : ℤ := ⌊θ / a⌋; let θ' : ℝ := θ - a * (q : ℝ)
  have hθ'_mem : θ' ∈ Icc (0 : ℝ) a := by
    have hm1 := (le_div_iff₀ ha).mp (Int.floor_le (θ / a))
    have hm2 := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (θ / a))
    exact ⟨by dsimp [θ', q]; nlinarith, by dsimp [θ', q]; nlinarith⟩
  obtain ⟨θ₀, hθ₀F, hθ'_in⟩ := mem_iUnion₂.mp (hF_cov hθ'_mem)
  have hθ₀_cc : θ₀ ∈ Icc (0 : ℝ) a := hF_sub θ₀ hθ₀F
  simp only [hθ₀_cc, ↓reduceDIte] at hθ'_in
  have hB_le : B ⟨θ₀, hθ₀_cc⟩ ≤ Bmax := le_trans (by
    simpa [hθ₀_cc] using Finset.single_le_sum
      (f := fun x ↦ if h : x ∈ Icc (0 : ℝ) a then B ⟨x, h⟩ else 0)
      (fun x _ ↦ by split_ifs with hx <;> [exact hB ⟨x, hx⟩; exact le_rfl]) hθ₀F) (le_max_right _ _)
  let α : Fin N → ℝ := b.repr ⟨fun x ↦ f x.1, hf.restrict_mem_chebyshevSplineSubspace⟩
  have hint_le : ∫ x in Ioo (0 : ℝ) (L : ℝ), (f x) ^ 2 ≤ K * ∑ l : Fin N, (α l) ^ 2 := by
    have hsum_int : IntegrableOn (fun x ↦ (∑ l : Fin N, (α l) ^ 2) * ∑ l : Fin N, (φ l x) ^ 2)
        (Ioo (0 : ℝ) (L : ℝ)) :=
      (integrable_finsetSum Finset.univ fun l _ ↦ hφ_int l).const_mul _
    calc ∫ x in Ioo (0 : ℝ) (L : ℝ), (f x) ^ 2
        ≤ ∫ x in Ioo (0 : ℝ) (L : ℝ), (∑ l : Fin N, (α l) ^ 2) * ∑ l : Fin N, (φ l x) ^ 2 :=
          setIntegral_mono_on (integrableOn_sq_of_isChebyshevSplineOn hcont hf) hsum_int
            measurableSet_Ioo fun x hx ↦ by
              rw [hrepr f hf x (by simpa [κ] using hx)]
              exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ l : Fin N, (α l) ^ 2) * ∑ l : Fin N, ∫ x in Ioo (0 : ℝ) (L : ℝ), (φ l x) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hφ_int l]
      _ ≤ K * ∑ l : Fin N, (α l) ^ 2 := by
          have : 0 ≤ ∑ l : Fin N, (α l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          dsimp [K]; nlinarith
  have htsum_eq : (∑' j : ℤ, if θ' + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ)
        then (f (θ' + a * (j : ℝ))) ^ 2 else 0) =
      ∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ)
        then (f (θ + a * (j : ℝ))) ^ 2 else 0 := by
    rw [← (Equiv.addRight q).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have heq : θ' + a * ((Equiv.addRight q j : ℤ) : ℝ) = θ + a * (j : ℝ) := by
      change θ - a * (q : ℝ) + a * ((j + q : ℤ) : ℝ) = θ + a * (j : ℝ)
      push_cast; ring
    rw [heq]
  have hα_bd := hB_bound ⟨θ₀, hθ₀_cc⟩ θ' hθ'_in f hf; rw [htsum_eq] at hα_bd
  have hts_nn : 0 ≤ ∑' j : ℤ,
      if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  calc ∫ x in Ioo (0 : ℝ) (L : ℝ), (f x) ^ 2
      ≤ K * ∑ l : Fin N, (α l) ^ 2 := hint_le
    _ ≤ K * (Bmax * ∑' j : ℤ,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then (f (θ + a * (j : ℝ))) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left
          (le_trans hα_bd (mul_le_mul_of_nonneg_right hB_le hts_nn)) hK_pos.le
    _ = (K * Bmax) * _ := by ring

end Sampling

end Real

/-! ### 2. Complex Chebyshevian Spline Sampling and Global Bounds on $\mathbb{R}$ -/

namespace Complex

/-- **Uniform compact-phase $L^2$-sampling inequality for complex Chebyshevian splines on
`(0, L)`**. -/
theorem exists_uniform_chebyshevSpline_sampling_bound {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {a : ℝ} (ha : 0 < a) (hstep : ((n - d : ℕ) : ℝ) < 1 / a)
    (hdim : (Real.chebyshevSplineDim n L d : ℝ) < (L : ℝ) / a)
    {u : Fin n → ℝ → ℝ} (hu : Real.HasNonvanishingWronskiansOn u (Ioo (0 : ℝ) (L : ℝ)))
    (hcont : ∀ i, ContinuousOn (u i) (Icc (0 : ℝ) (L : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (f : ℝ → ℂ),
      Complex.IsChebyshevSplineOn u (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) d f →
      ∫ x in Ioo (0 : ℝ) (L : ℝ), ‖f x‖ ^ 2 ≤
        C * ∑' j : ℤ,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    Real.exists_uniform_chebyshevSpline_sampling_bound hL hd hdn ha hstep hdim hu hcont
  refine ⟨C, hC_pos, fun θ f hf ↦ ?_⟩
  obtain ⟨hre, him⟩ := isChebyshevSplineOn_iff_re_im.mp hf
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  calc ∫ x in Ioo (0 : ℝ) (L : ℝ), ‖f x‖ ^ 2
      = (∫ x in Ioo (0 : ℝ) (L : ℝ), (f x).re ^ 2) +
          (∫ x in Ioo (0 : ℝ) (L : ℝ), (f x).im ^ 2) := by
        simp_rw [hnorm]
        exact integral_add (Real.integrableOn_sq_of_isChebyshevSplineOn hcont hre)
          (Real.integrableOn_sq_of_isChebyshevSplineOn hcont him)
    _ ≤ C * (∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ)
              then (f (θ + a * (j : ℝ))).re ^ 2 else 0) +
        C * (∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ)
              then (f (θ + a * (j : ℝ))).im ^ 2 else 0) := add_le_add (hC θ _ hre) (hC θ _ him)
    _ = C * ∑' j : ℤ,
          if θ + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0 := by
        rw [← mul_add, ← (Real.summable_lattice_Ioo ha θ fun x ↦ (f x).re ^ 2).tsum_add
          (Real.summable_lattice_Ioo ha θ fun x ↦ (f x).im ^ 2)]
        congr 1; exact tsum_congr fun j ↦ by split_ifs <;> [exact (hnorm _).symm; simp]

private lemma integral_Ioo_shift_eq (g : ℝ → ℝ) (a b c : ℝ) :
    ∫ x in Ioo (a + c) (b + c), g x = ∫ x in Ioo a b, g (x + c) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_add_right_eq_self _ c]
  congr 1; ext x; simp [Set.indicator, mem_Ioo]

private lemma integral_Ioo_int_add_nat {g : ℝ → ℝ} (hg : Integrable g) (m : ℤ) (K : ℕ) :
    ∫ x in Ioo (m : ℝ) ((m : ℝ) + (K : ℝ)), g x =
      ∑ r : Fin K, ∫ x in Ioo ((m : ℝ) + (r.1 : ℝ)) ((m : ℝ) + (r.1 : ℝ) + 1), g x := by
  have h1 : ∫ x in Ioo (m : ℝ) ((m : ℝ) + (K : ℝ)), g x =
      ∫ x in Ioo (0 : ℝ) (K : ℝ), g (x + (m : ℝ)) := by
    simpa [zero_add, add_comm] using integral_Ioo_shift_eq g 0 (K : ℝ) (m : ℝ)
  rw [h1, ← setIntegral_congr_set (Real.ae_eq_biUnion_unit_Ioo K),
    integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioo) (fun r₁ _ r₂ _ hne ↦
      disjoint_left.mpr fun x h1 h2 ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · linarith [show (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) by exact_mod_cast hlt, h1.2, h2.1]
        · linarith [show (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) by exact_mod_cast hgt, h2.2, h1.1])
    fun _ _ ↦ (hg.comp_add_right (m : ℝ)).integrableOn]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simpa [add_comm, add_left_comm, add_assoc] using
      (integral_Ioo_shift_eq g (r.1 : ℝ) ((r.1 : ℝ) + 1) (m : ℝ)).symm

/-- **Global $L^2$-sampling inequality on $\mathbb{R}$ for shift-invariant complex Chebyshevian
splines**: if every integer translate `x ↦ f (x + m)` belongs to the local spline space on
`(0, L)`, then under `n - d < 1 / a` and `chebyshevSplineDim n L d < L / a` there is a uniform
constant `C > 0` bounding `∫ x : ℝ, ‖f x‖ ^ 2` by `C * ∑' j : ℤ, ‖f (θ + a * j)‖ ^ 2`. -/
theorem exists_uniform_chebyshevSpline_sampling_bound_univ {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {a : ℝ} (ha : 0 < a) (hstep : ((n - d : ℕ) : ℝ) < 1 / a)
    (hdim : (Real.chebyshevSplineDim n L d : ℝ) < (L : ℝ) / a)
    {u : Fin n → ℝ → ℝ} (hu : Real.HasNonvanishingWronskiansOn u (Ioo (0 : ℝ) (L : ℝ)))
    (hcont : ∀ i, ContinuousOn (u i) (Icc (0 : ℝ) (L : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (f : ℝ → ℂ),
      (∀ m : ℤ, Complex.IsChebyshevSplineOn u (fun r : Fin (L + 1) ↦ (r.1 : ℝ)) d
        (fun x ↦ f (x + (m : ℝ)))) →
      Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) →
      Summable (fun j : ℤ ↦ ‖f (θ + a * (j : ℝ))‖ ^ 2) →
      ∫ x : ℝ, ‖f x‖ ^ 2 ≤ C * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_uniform_chebyshevSpline_sampling_bound hL hd hdn ha hstep hdim hu hcont
  refine ⟨C, hC_pos, fun θ f hf hint hsum ↦ ?_⟩
  have hfin : ∀ M : ℕ, L ≤ M →
      ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2 ≤
        C * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2 := fun M hLM ↦ by
    let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hpiece : ∀ m : ℤ, ∫ x in Ioo (m : ℝ) ((m : ℝ) + (L : ℝ)), ‖f x‖ ^ 2 ≤
        C * ∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ))
          then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0 := fun m ↦ by
      rw [show ∫ x in Ioo (m : ℝ) ((m : ℝ) + (L : ℝ)), ‖f x‖ ^ 2 =
        ∫ x in Ioo (0 : ℝ) (L : ℝ), ‖f (x + (m : ℝ))‖ ^ 2 by
          simpa [zero_add, add_comm] using integral_Ioo_shift_eq (fun t ↦ ‖f t‖ ^ 2) 0 (L : ℝ) m]
      refine (hC (θ - (m : ℝ)) _ (hf m)).trans_eq (congrArg (C * ·) (tsum_congr fun j ↦ ?_))
      have h1 : θ - (m : ℝ) + a * (j : ℝ) ∈ Ioo (0 : ℝ) (L : ℝ) ↔
          θ + a * (j : ℝ) ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ)) := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simp [h1, show θ - (m : ℝ) + a * (j : ℝ) + (m : ℝ) = θ + a * (j : ℝ) by ring]
    have hsum_lhs : (L : ℝ) * ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2 ≤
        ∑ m ∈ S, ∫ x in Ioo (m : ℝ) ((m : ℝ) + (L : ℝ)), ‖f x‖ ^ 2 := by
      have hbig : ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2 =
          ∑ k ∈ Finset.Ico (-(M : ℤ) + (L : ℤ)) (M : ℤ),
            ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ 2 := by
        have hEq : Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ) =
            Ioo ((-(M : ℤ) + (L : ℤ) : ℤ) : ℝ)
              (((-(M : ℤ) + (L : ℤ) : ℤ) : ℝ) + ((2 * M - L : ℕ) : ℝ)) := by
          congr 1
          · push_cast; rfl
          · push_cast [Nat.cast_sub (show L ≤ 2 * M by omega)]; ring
        rw [hEq, integral_Ioo_int_add_nat hint (-(M : ℤ) + (L : ℤ)) (2 * M - L)]
        exact Finset.sum_bij (fun r _ ↦ -(M : ℤ) + (L : ℤ) + (r.1 : ℤ))
          (fun r _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨(k - (-(M : ℤ) + (L : ℤ))).toNat, by
            have := Finset.mem_Ico.mp hk; omega⟩, Finset.mem_univ _, by
            have := Finset.mem_Ico.mp hk; dsimp only; omega⟩)
          fun r _ ↦ by push_cast; rfl
      simp_rw [integral_Ioo_int_add_nat hint _ L]; rw [hbig, Finset.sum_comm]
      rw [show (L : ℝ) = ∑ _r : Fin L, (1 : ℝ) by simp, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_; rw [one_mul]
      calc ∑ k ∈ Finset.Ico (-(M : ℤ) + (L : ℤ)) (M : ℤ),
              ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ 2
          = ∑ m ∈ Finset.Ico (-(M : ℤ) + (L : ℤ) - (r.1 : ℤ)) ((M : ℤ) - (r.1 : ℤ)),
              ∫ x in Ioo ((m : ℝ) + (r.1 : ℝ)) ((m : ℝ) + (r.1 : ℝ) + 1), ‖f x‖ ^ 2 :=
            Finset.sum_bij (fun k _ ↦ k - (r.1 : ℤ))
              (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
                by have := Finset.mem_Ico.mp hk; omega⟩) (fun _ _ _ _ h ↦ by omega)
              (fun m hm ↦ ⟨m + (r.1 : ℤ),
                Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
                  by have := Finset.mem_Ico.mp hm; omega⟩, by omega⟩)
              fun k _ ↦ by push_cast; ring_nf
        _ ≤ ∑ m ∈ S, ∫ x in Ioo ((m : ℝ) + (r.1 : ℝ)) ((m : ℝ) + (r.1 : ℝ) + 1), ‖f x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
              have := Finset.mem_Ico.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_rhs : (∑ m ∈ S, ∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ))
          then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0) ≤
        (L : ℝ) * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2 := by
      have hts : ∀ m ∈ S, Summable fun j : ℤ ↦
          if θ + a * (j : ℝ) ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ))
          then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0 := fun m _ ↦
        hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
          fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      rw [← Summable.tsum_finsetSum hts, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_sum hts) (hsum.mul_left _)
      let y := θ + a * (j : ℝ)
      have hsub : S.filter (fun m : ℤ ↦ y ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ))) ⊆
          Finset.Ico (⌈y⌉ - (L : ℤ)) ⌈y⌉ := fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := (Finset.mem_filter.mp hm).2
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          linarith [show (m : ℝ) + (L : ℝ) ≤ (⌈y⌉ : ℝ) - 1 by
            exact_mod_cast (by omega : m + L ≤ ⌈y⌉ - 1), Int.ceil_lt_add_one y]
        · by_contra hge; push Not at hge
          linarith [show (⌈y⌉ : ℝ) ≤ (m : ℝ) by exact_mod_cast hge, Int.le_ceil y]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (sq_nonneg _)) (by simp [Int.card_Ico])
    have hmul_le : (L : ℝ) * ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2 ≤
        (L : ℝ) * (C * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2) := by
      calc (L : ℝ) * ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2
          ≤ ∑ m ∈ S, ∫ x in Ioo (m : ℝ) ((m : ℝ) + (L : ℝ)), ‖f x‖ ^ 2 := hsum_lhs
        _ ≤ C * ∑ m ∈ S, ∑' j : ℤ, if θ + a * (j : ℝ) ∈ Ioo (m : ℝ) ((m : ℝ) + (L : ℝ))
              then ‖f (θ + a * (j : ℝ))‖ ^ 2 else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hpiece m
        _ ≤ (L : ℝ) * (C * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left hsum_rhs hC_pos.le]
    exact le_of_mul_le_mul_left hmul_le (Nat.cast_pos.mpr hL)
  have htend : Tendsto (fun M : ℕ ↦ ∫ x in Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ), ‖f x‖ ^ 2)
      atTop (𝓝 (∫ x : ℝ, ‖f x‖ ^ 2)) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo) hint
      (fun _ ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop (⌈|x| + (L : ℝ)⌉₊ + 1)] with M hM
    have hx_le : |x| + (L : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈|x| + (L : ℝ)⌉₊ < M))
    have hx_in : x ∈ Ioo (-(M : ℝ) + (L : ℝ)) (M : ℝ) :=
      ⟨by linarith [(abs_le.mp (le_refl |x|)).1], by linarith [(abs_le.mp (le_refl |x|)).2]⟩
    simp [Set.indicator, hx_in]
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨L, hfin⟩)

/-- **Uniform $L^2$-sampling inequality on $\mathbb{R}$ for complex exponential spline spaces**:
for strictly increasing exponents `μ : Fin n → ℝ`, smoothness `1 ≤ d ≤ n`, and step size `a > 0`
satisfying `n - d < 1 / a`, there is a phase-independent constant `C > 0` bounding
`∫ x : ℝ, ‖f x‖ ^ 2` by `C * ∑' j : ℤ, ‖f (θ + a * j)‖ ^ 2` for every `C^(d - 1)` function `f`
agreeing with a linear combination of `x ↦ exp (μ i * x)` on every unit cell `(k, k + 1)`. -/
theorem exists_uniform_expSpline_sampling_bound_univ {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {μ : Fin n → ℝ} (hμ : StrictMono μ) {a : ℝ} (ha : 0 < a)
    (hstep : ((n - d : ℕ) : ℝ) < 1 / a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (f : ℝ → ℂ),
      ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) f →
      (∀ k : ℤ, ∃ c : Fin n → ℂ,
        EqOn f (fun x ↦ ∑ i, c i * (Real.exp (μ i * x) : ℂ)) (Ioo (k : ℝ) ((k : ℝ) + 1))) →
      Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) →
      Summable (fun j : ℤ ↦ ‖f (θ + a * (j : ℝ))‖ ^ 2) →
      ∫ x : ℝ, ‖f x‖ ^ 2 ≤ C * ∑' j : ℤ, ‖f (θ + a * (j : ℝ))‖ ^ 2 := by
  let δ : ℝ := 1 / a - ((n - d : ℕ) : ℝ); have hδ : 0 < δ := sub_pos.mpr hstep
  let L : ℕ := ⌈(d : ℝ) / δ⌉₊ + 1
  have hdim : (Real.chebyshevSplineDim n L d : ℝ) < (L : ℝ) / a := by
    have hmul : (d : ℝ) < (L : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _))
    have hcast : (Real.chebyshevSplineDim n L d : ℝ) = (d : ℝ) + (L : ℝ) * ((n - d : ℕ) : ℝ) := by
      rw [Real.chebyshevSplineDim_def]
      exact_mod_cast (by
        have h1 : L * (n - d) = (n - d) + (L - 1) * (n - d) := by
          conv_lhs => rw [show L = 1 + (L - 1) by omega, Nat.add_mul, one_mul]
        omega : n + (L - 1) * (n - d) = d + L * (n - d))
    rw [hcast]; dsimp [δ] at hmul; linarith [show (L : ℝ) * (1 / a) = (L : ℝ) / a by ring]
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_chebyshevSpline_sampling_bound_univ (by omega : 1 ≤ L)
    hd hdn ha hstep hdim
    (Real.isECTSystemOn_exp hμ (Ioo (0 : ℝ) (L : ℝ))).hasNonvanishingWronskiansOn
    fun i ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨C, hC_pos, fun θ f hcd hcells hint hsum ↦ hC θ f (fun m ↦ ?_) hint hsum⟩
  refine ⟨fun _ ↦ (hcd.comp (ContDiff.add contDiff_id contDiff_const)).contDiffOn, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hcells (m + (r.1 : ℤ))
  refine ⟨fun i ↦ c i * (Real.exp (μ i * (m : ℝ)) : ℂ), fun x hx ↦ ?_⟩
  simp only [mem_Ioo, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx
  dsimp only
  rw [hc (by simp only [mem_Ioo, Int.cast_add, Int.cast_natCast]
             exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show μ i * (x + (m : ℝ)) =
      μ i * (m : ℝ) + μ i * x by ring]

end Complex

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Concrete positive witness: for the exponential ECT system `u = (1, e^x)` (`n = 2`), interior
continuity `d = 1`, and `L = 2` cells on `κ = ![0, 1, 2]`, the Chebyshevian spline space has
exact dimension `3` and Schoenberg–Whitney evaluation at `![1/2, 1, 3/2]` is injective. -/
theorem Real.chebyshevSpline_exp_witness :
    let u : Fin 2 → ℝ → ℝ := fun i x ↦ Real.exp ((i.1 : ℝ) * x)
    let κ : Fin 3 → ℝ := ![0, 1, 2]
    Module.finrank ℝ (Real.chebyshevSplineSubspace u κ 1) = 3 ∧
      ∀ f : ℝ → ℝ, Real.IsChebyshevSplineOn u κ 1 f →
        f (1 / 2) = 0 → f 1 = 0 → f (3 / 2) = 0 → ∀ x ∈ Ioo (0 : ℝ) 2, f x = 0 := by
  intro u κ
  have hκ : StrictMono κ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [κ]
  have hu : Real.HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨2, Nat.lt_succ_self 2⟩)) :=
    (Real.isECTSystemOn_exp (fun _ _ h ↦ Nat.cast_lt.mpr h) _).hasNonvanishingWronskiansOn
  have hdim : Module.finrank ℝ (Real.chebyshevSplineSubspace u κ 1) = 3 := by
    simpa [Real.chebyshevSplineDim_def] using
      Real.chebyshevSplineSubspace_finrank (n := 2) (L := 2) (d := 1) (by omega) le_rfl (by omega)
        hκ hu
  refine ⟨hdim, fun f hf h1 h2 h3 x hx ↦ ?_⟩
  let t : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [t]
  have hsw : ∀ i : Fin 3, Real.chebyshevSplineKnots κ 2 1 i.1 < t i ∧
      t i < Real.chebyshevSplineKnots κ 2 1 (i.1 + 2) := fun i ↦ by
    fin_cases i <;> norm_num [Real.chebyshevSplineKnots_def, κ, t]
  exact hu.chebyshevSpline_eq_zero_of_eval_eq_zero (n := 2) (L := 2) (d := 1) (by omega) le_rfl
    (by omega) hκ ht hsw hf (fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact h3]) x
    (by simpa [κ] using hx)

/-- Concrete negative witness: a jump-discontinuous step function at the interior knot `1` fails
`Real.IsChebyshevSplineOn u ![0, 1, 2] 1`. -/
theorem Real.not_isChebyshevSplineOn_step_witness :
    ¬ Real.IsChebyshevSplineOn (fun (i : Fin 2) x ↦ Real.exp ((i.1 : ℝ) * x))
      (![0, 1, 2] : Fin 3 → ℝ) 1 (fun x ↦ if x < 1 then 0 else 1) := by
  intro hf
  have hcont := (hf.1 le_rfl).continuousOn.continuousAt
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hL : Tendsto (fun x : ℝ ↦ if x < 1 then (0 : ℝ) else 1) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by
      simp [mem_Iio.mp hx])
  have hR : Tendsto (fun x : ℝ ↦ if x < 1 then (0 : ℝ) else 1) (𝓝[<] 1) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  exact zero_ne_one (tendsto_nhds_unique hL hR)

end Witnesses
