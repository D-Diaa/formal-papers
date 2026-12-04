/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lattice-Cone Gaussian Moment Asymptotics and Wall-Slice Bounds

Uniform one-dimensional and multivariate Gaussian moment asymptotics over positive lattice cones
$\Lambda = \sum_{j=1}^r \mathbb{N}\lambda_j$ in finite-dimensional real normed spaces, together
with global and tail summability bounds, wall-slice polynomial-Gaussian bounds, cone
exponential-polynomial summability, and `[Nontrivial]` sharpness witnesses.

## Main declarations

* `Asymptotics.natLatticeBall`, `Asymptotics.natLatticeAnnulus`: 1D natural-number windows with
  uniform two-sided Gaussian moment bounds (`exists_bounds_sum_nat_gauss_moment`,
  `exists_bounds_sum_nat_gauss_moment_ge_sqrt`), global integer upper bound
  (`exists_upper_tsum_int_gauss_moment`), and tail bound
  (`exists_upper_tsum_int_gauss_moment_tail`).
* `Asymptotics.latticePoint`, `Asymptotics.posLatticeCone`, `Asymptotics.posCone`,
  `Asymptotics.gaussianLatticeWindow`, `Asymptotics.gaussianLatticeAnnulus`: positive lattice cones
  and Gaussian windows associated to a basis `B : Module.Basis (Fin r) ℝ E`.
* `Asymptotics.exists_bounds_latticeGaussianSum`,
  `Asymptotics.exists_bounds_latticeGaussianAnnulusSum`,
  `Asymptotics.exists_upper_tsum_latticeGaussian`,
  `Asymptotics.exists_upper_tsum_latticeGaussian_tail`: uniform multivariate lattice-cone Gaussian
  moment asymptotics and tail bounds.
* `Asymptotics.exists_upper_tsum_latticeGaussian_coord_le`: wall-slice polynomial-Gaussian bound
  when a designated basis coordinate satisfies `(k j₀ : ℝ) ≤ R`.
* `Asymptotics.exists_upper_tsum_posLattice_exp_tail`,
  `Asymptotics.summable_posLattice_exp_mul_prod`,
  `Asymptotics.summable_posLattice_exp_neg_sq`: cone exponential tail bound and
  polynomial-exponential summability.
* `Asymptotics.neg_basis_not_mem_posCone`,
  `Asymptotics.gaussianLatticeWindow_eq_empty_of_neg_basis`,
  `Asymptotics.not_exists_lower_bound_latticeGaussianSum`,
  `Asymptotics.witness_mem_posCone_finTwo`,
  `Asymptotics.witness_not_mem_posCone_finTwo`: sharpness counterexample when `x₀ ∉ posCone B`
  and `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Finset

namespace Asymptotics

/-! ### 0. Elementary Summation, Shell Counting, and Exponential Helpers -/

private lemma tsum_comp_le_of_inj {α β : Type*} {f : β → ℝ} {i : α → β}
    (hi : Function.Injective i) (hf_nn : ∀ b, 0 ≤ f b) (hf : Summable f) :
    ∑' a : α, f (i a) ≤ ∑' b : β, f b := by
  classical
  refine (hf.comp_injective hi).tsum_le_of_sum_le fun s ↦ ?_
  calc ∑ a ∈ s, f (i a) = ∑ b ∈ s.image i, f b := (Finset.sum_image fun _ _ _ _ h ↦ hi h).symm
    _ ≤ ∑' b : β, f b := hf.sum_le_tsum _ fun b _ ↦ hf_nn b

private lemma sum_comp_le_tsum_of_inj {α β : Type*} {f : β → ℝ} {i : α → β} (s : Finset α)
    (hi : Function.Injective i) (hf_nn : ∀ b, 0 ≤ f b) (hf : Summable f) :
    ∑ a ∈ s, f (i a) ≤ ∑' b : β, f b := by
  classical
  calc ∑ a ∈ s, f (i a) = ∑ b ∈ s.image i, f b := (Finset.sum_image fun _ _ _ _ h ↦ hi h).symm
    _ ≤ ∑' b : β, f b := hf.sum_le_tsum _ fun b _ ↦ hf_nn b

private lemma summable_pi_prod_of_nonneg {r : ℕ} {α : Type*} {g : Fin r → α → ℝ}
    (hg_nn : ∀ j a, 0 ≤ g j a) (hg_sum : ∀ j, Summable (g j)) :
    Summable (fun k : Fin r → α ↦ ∏ j, g j (k j)) ∧
      (∑' k : Fin r → α, ∏ j, g j (k j)) = ∏ j, ∑' a : α, g j a := by
  induction r with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp [tsum_fintype, Subsingleton.elim _ (Fin.elim0 : Fin 0 → α)]
  | succ r ih =>
    obtain ⟨h_tail, h_tsum_tail⟩ := ih (fun j a ↦ hg_nn j.succ a) (fun j ↦ hg_sum j.succ)
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) := Fin.consEquiv (fun _ : Fin (r + 1) ↦ α)
    have hprod_eq : ∀ p : α × (Fin r → α),
        (∏ j : Fin (r + 1), g j (e p j)) = g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e]
    have hp_nn : ∀ p : α × (Fin r → α), 0 ≤ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) :=
      fun p ↦ mul_nonneg (hg_nn 0 p.1) (Finset.prod_nonneg fun j _ ↦ hg_nn j.succ (p.2 j))
    have hp_sum : Summable (fun p : α × (Fin r → α) ↦ g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j)) := by
      rw [summable_prod_of_nonneg hp_nn]
      refine ⟨fun a ↦ h_tail.mul_left (g 0 a), ?_⟩
      simp_rw [tsum_mul_left]; exact (hg_sum 0).mul_right _
    have h_sum_all : Summable (fun k : Fin (r + 1) → α ↦ ∏ j, g j (k j)) :=
      e.summable_iff.mp (hp_sum.congr fun p ↦ (hprod_eq p).symm)
    refine ⟨h_sum_all, ?_⟩
    rw [← e.tsum_eq, tsum_congr hprod_eq, ← (hg_sum 0).tsum_mul_tsum h_tail hp_sum,
      h_tsum_tail, Fin.prod_univ_succ]

private lemma card_int_in_interval_le {a : ℝ} {L : ℕ} (s : Finset ℤ)
    (hs : ∀ j ∈ s, a ≤ (j : ℝ) ∧ (j : ℝ) < a + (L : ℝ)) : s.card ≤ L := by
  by_cases hne : s.Nonempty
  · let j₀ : ℤ := s.min' hne
    have hj₀ : j₀ ∈ s := min'_mem s hne
    have hsub : s ⊆ (Finset.range L).image (fun k : ℕ ↦ j₀ + (k : ℤ)) := fun j hj ↦ by
      have hge : j₀ ≤ j := min'_le s j hj
      let k : ℕ := (j - j₀).toNat
      have hk_eq : j = j₀ + (k : ℤ) := by omega
      have hk_lt : (k : ℝ) < (L : ℝ) := by
        have : (j : ℝ) = (j₀ : ℝ) + (k : ℝ) := by exact_mod_cast hk_eq
        linarith [(hs j₀ hj₀).1, (hs j hj).2]
      exact mem_image.mpr ⟨k, mem_range.mpr (by exact_mod_cast hk_lt), hk_eq.symm⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le L

private lemma card_int_in_abs_shell {x a : ℝ} {L : ℕ} (hL : 1 ≤ L) (s : Finset ℤ)
    (hs : ∀ j ∈ s, a ≤ |(j : ℝ) - x| ∧ |(j : ℝ) - x| < a + (L : ℝ)) : s.card ≤ 2 * L + 1 := by
  classical
  let s_pos := s.filter fun j : ℤ ↦ 0 ≤ (j : ℝ) - x
  let s_neg := s.filter fun j : ℤ ↦ (j : ℝ) - x < 0
  have hunion : s = s_pos ∪ s_neg := by
    ext j; simp only [s_pos, s_neg, mem_union, mem_filter]
    exact ⟨fun hj ↦ (le_or_gt 0 ((j : ℝ) - x)).imp (⟨hj, ·⟩) (⟨hj, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hc_pos : s_pos.card ≤ L := by
    refine card_int_in_interval_le (a := x + max a 0) (L := L) s_pos fun j hj ↦ ?_
    simp only [s_pos, mem_filter] at hj
    obtain ⟨h1, h2⟩ := hs j hj.1
    rw [abs_of_nonneg hj.2] at h1 h2
    rcases le_total a 0 with ha0 | ha0 <;> simp only [max_eq_right, max_eq_left, ha0] <;>
      exact ⟨by linarith [hj.2], by linarith⟩
  have hc_neg : s_neg.card ≤ L + 1 := by
    refine card_int_in_interval_le (a := x - max a 0 - (L : ℝ)) (L := L + 1) s_neg fun j hj ↦ ?_
    simp only [s_neg, mem_filter] at hj
    obtain ⟨h1, h2⟩ := hs j hj.1
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    rw [abs_of_neg hj.2] at h1 h2; push_cast
    rcases le_total a 0 with ha0 | ha0 <;> simp only [max_eq_right, max_eq_left, ha0] <;>
      exact ⟨by linarith, by linarith [hj.2]⟩
  calc s.card = (s_pos ∪ s_neg).card := by rw [← hunion]
    _ ≤ s_pos.card + s_neg.card := card_union_le _ _
    _ ≤ L + (L + 1) := add_le_add hc_pos hc_neg
    _ = 2 * L + 1 := by omega

private lemma summable_add_one_pow_mul_geom (b : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ b * q ^ m := by
  have hpoly : ∀ k : ℕ, Summable fun m : ℕ ↦ (m : ℝ) ^ k * q ^ m := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq0])
  have hexp : ∀ m : ℕ, ((m : ℝ) + 1) ^ b * q ^ m =
      ∑ k ∈ range (b + 1), (b.choose k : ℝ) * ((m : ℝ) ^ k * q ^ m) := fun m ↦ by
    rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (summable_sum fun k _ ↦ (hpoly k).mul_left _).congr fun m ↦ (hexp m).symm

private lemma tsum_exp_tail_le {α : Type*} {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (p : ℝ)
    (hsum : Summable fun a ↦ Real.exp (-(c / 2) * g a)) :
    (Summable fun a : {a : α // p < g a} ↦ Real.exp (-c * g a.1)) ∧
      ∑' a : {a : α // p < g a}, Real.exp (-c * g a.1) ≤
        (∑' a : α, Real.exp (-(c / 2) * g a)) * Real.exp (-(c / 2) * p) := by
  have hdom : ∀ a : {a : α // p < g a},
      Real.exp (-c * g a.1) ≤ Real.exp (-(c / 2) * g a.1) * Real.exp (-(c / 2) * p) := fun a ↦ by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := a.2; nlinarith)
  have hmaj : Summable fun a : {a : α // p < g a} ↦
      Real.exp (-(c / 2) * g a.1) * Real.exp (-(c / 2) * p) :=
    (hsum.comp_injective Subtype.coe_injective).mul_right _
  have hsub : Summable fun a : {a : α // p < g a} ↦ Real.exp (-c * g a.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hdom hmaj
  refine ⟨hsub, (hsub.tsum_le_tsum hdom hmaj).trans ?_⟩
  rw [tsum_mul_right]
  gcongr
  exact tsum_comp_le_of_inj Subtype.coe_injective (fun _ ↦ (Real.exp_pos _).le) hsum

private lemma sqrt_pow_add_one_eq_rpow {n b : ℕ} :
    (Real.sqrt n) ^ (b + 1) = (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

/-! ### 1. One-Dimensional Lattice Windows and Moment Bounds -/

/-- The finite set of natural numbers $j \in \mathbb{N}$ within distance $R$ of $x \in \mathbb{R}$,
i.e., $\{j \in \mathbb{N} : |j - x| \le R\}$. -/
noncomputable def natLatticeBall (x R : ℝ) : Finset ℕ :=
  if R < 0 then ∅
  else (Finset.range (⌊x + R⌋₊ + 1)).filter fun j : ℕ ↦ |(j : ℝ) - x| ≤ R

/-- Definitional unfolding of `natLatticeBall`. -/
lemma natLatticeBall_def (x R : ℝ) :
    natLatticeBall x R =
      if R < 0 then ∅
      else (Finset.range (⌊x + R⌋₊ + 1)).filter fun j : ℕ ↦ |(j : ℝ) - x| ≤ R := rfl

@[simp, grind =]
lemma mem_natLatticeBall_iff {x R : ℝ} {j : ℕ} :
    j ∈ natLatticeBall x R ↔ |(j : ℝ) - x| ≤ R := by
  rw [natLatticeBall_def]; split_ifs with hR
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ not_lt_of_ge ((abs_nonneg _).trans h) hR
  · push Not at hR
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun hj ↦ Nat.lt_succ_of_le (Nat.le_floor (by linarith [(abs_le.mp hj).2]))

/-- The finite set of natural numbers $j \in \mathbb{N}$ in the closed annulus
$r_1 \le |j - x| \le R$. -/
noncomputable def natLatticeAnnulus (x r₁ R : ℝ) : Finset ℕ :=
  (natLatticeBall x R).filter fun j : ℕ ↦ r₁ ≤ |(j : ℝ) - x|

/-- Definitional unfolding of `natLatticeAnnulus`. -/
lemma natLatticeAnnulus_def (x r₁ R : ℝ) :
    natLatticeAnnulus x r₁ R =
      (natLatticeBall x R).filter fun j : ℕ ↦ r₁ ≤ |(j : ℝ) - x| := rfl

@[simp, grind =]
lemma mem_natLatticeAnnulus_iff {x r₁ R : ℝ} {j : ℕ} :
    j ∈ natLatticeAnnulus x r₁ R ↔ r₁ ≤ |(j : ℝ) - x| ∧ |(j : ℝ) - x| ≤ R := by
  rw [natLatticeAnnulus_def, mem_filter, mem_natLatticeBall_iff, and_comm]

/-- Every natural number in `natLatticeAnnulus x r₁ R` belongs to `natLatticeBall x R`. -/
lemma natLatticeAnnulus_subset_natLatticeBall (x r₁ R : ℝ) :
    natLatticeAnnulus x r₁ R ⊆ natLatticeBall x R :=
  filter_subset _ _

private lemma summable_and_tsum_int_gauss_moment_le {c : ℝ} (hc : 0 < c) (b : ℕ) (x : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j : ℤ ↦ |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n)) ∧
      (∑' j : ℤ, |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n)) ≤
        (5 * 2 ^ b * ∑' m : ℕ, ((m : ℝ) + 1) ^ b * Real.exp (-c) ^ m) *
          (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let q : ℝ := Real.exp (-c)
  have hgeom : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ b * q ^ m :=
    summable_add_one_pow_mul_geom b (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  let L : ℕ := ⌈Real.sqrt n⌉₊
  have hL_ge : Real.sqrt n ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by exact_mod_cast hsn_ge_one.trans hL_ge
  have hL_pos_r : 0 < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le : (L : ℝ) ≤ 2 * Real.sqrt n := by linarith [Nat.ceil_lt_add_one hsn_pos.le]
  have h2L1 : (2 * L + 1 : ℝ) ≤ 5 * Real.sqrt n := by linarith
  have hsum_le : ∀ s : Finset ℤ,
      ∑ j ∈ s, |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) ≤
        (5 * 2 ^ b * ∑' m : ℕ, ((m : ℝ) + 1) ^ b * q ^ m) *
          (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := fun s ↦ by
    classical
    by_cases hs : s.Nonempty
    · let sh : ℤ → ℕ := fun j ↦ ⌊|(j : ℝ) - x| / (L : ℝ)⌋₊
      let M : ℕ := s.sup' hs sh
      have hpart : ∑ j ∈ s, |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) ≤
          ∑ m ∈ range (M + 1), ∑ j ∈ s.filter (fun j ↦ sh j = m),
            |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) := by
        rw [← sum_biUnion]
        · refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
          simp only [mem_biUnion, mem_range, mem_filter]
          exact ⟨sh j, Nat.lt_succ_of_le (le_sup' sh hj), hj, rfl⟩
        · exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hshell : ∀ m : ℕ, ∑ j ∈ s.filter (fun j ↦ sh j = m),
            |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) ≤
          (5 * 2 ^ b * (((m : ℝ) + 1) ^ b * q ^ m)) * (Real.sqrt n) ^ (b + 1) := fun m ↦ by
        have hmem_bounds : ∀ j ∈ s.filter (fun j ↦ sh j = m),
            (m : ℝ) * (L : ℝ) ≤ |(j : ℝ) - x| ∧ |(j : ℝ) - x| < (m : ℝ) * (L : ℝ) + (L : ℝ) := by
          intro j hj; simp only [mem_filter, sh] at hj
          have h1 : (m : ℝ) ≤ |(j : ℝ) - x| / (L : ℝ) :=
            hj.2 ▸ Nat.floor_le (div_nonneg (abs_nonneg _) hL_pos_r.le)
          have h2 : |(j : ℝ) - x| / (L : ℝ) < (m : ℝ) + 1 := hj.2 ▸ Nat.lt_floor_add_one _
          exact ⟨(le_div_iff₀ hL_pos_r).mp h1, by linarith [(div_lt_iff₀ hL_pos_r).mp h2]⟩
        have hcard : (s.filter (fun j ↦ sh j = m)).card ≤ 2 * L + 1 :=
          card_int_in_abs_shell hL_pos _ hmem_bounds
        calc ∑ j ∈ s.filter (fun j ↦ sh j = m),
              |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n)
            ≤ ∑ _j ∈ s.filter (fun j ↦ sh j = m),
                (2 * ((m : ℝ) + 1) * Real.sqrt n) ^ b * q ^ m := sum_le_sum fun j hj ↦ by
              obtain ⟨hlo, hhi⟩ := hmem_bounds j hj
              have hhi' : |(j : ℝ) - x| ≤ 2 * ((m : ℝ) + 1) * Real.sqrt n := by
                nlinarith [hL_le, Nat.cast_nonneg (α := ℝ) m]
              refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhi' b) ?_
                (Real.exp_pos _).le (by positivity)
              dsimp only [q]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
              have hlo' : (m : ℝ) * Real.sqrt n ≤ |(j : ℝ) - x| := by
                nlinarith [hL_ge, Nat.cast_nonneg (α := ℝ) m]
              have hsq : (m : ℝ) ^ 2 * (n : ℝ) ≤ ((j : ℝ) - x) ^ 2 := by
                have := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) hsn_pos.le) hlo' 2
                rwa [mul_pow, Real.sq_sqrt hn_pos.le, sq_abs] at this
              have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
                rcases m with _ | m'
                · simp
                · have : (1 : ℝ) ≤ (m' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m'
                  nlinarith
              calc -c * ((j : ℝ) - x) ^ 2 / (n : ℝ)
                  ≤ -c * ((m : ℝ) ^ 2 * (n : ℝ)) / (n : ℝ) :=
                    div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
                _ = -c * (m : ℝ) ^ 2 := by field_simp [hn_pos.ne']
                _ ≤ (m : ℝ) * (-c) := by nlinarith
          _ = (s.filter (fun j ↦ sh j = m)).card *
                ((2 * ((m : ℝ) + 1) * Real.sqrt n) ^ b * q ^ m) := by simp
          _ ≤ (5 * Real.sqrt n) * ((2 * ((m : ℝ) + 1) * Real.sqrt n) ^ b * q ^ m) := by
              have hc_le : ((s.filter (fun j ↦ sh j = m)).card : ℝ) ≤ 5 * Real.sqrt n :=
                (by exact_mod_cast hcard : _ ≤ (2 * L + 1 : ℝ)).trans h2L1
              gcongr
          _ = (5 * 2 ^ b * (((m : ℝ) + 1) ^ b * q ^ m)) * (Real.sqrt n) ^ (b + 1) := by
              rw [mul_pow, mul_pow, pow_succ]; ring
      calc ∑ j ∈ s, |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n)
          ≤ ∑ m ∈ range (M + 1),
              (5 * 2 ^ b * (((m : ℝ) + 1) ^ b * q ^ m)) * (Real.sqrt n) ^ (b + 1) :=
            hpart.trans (sum_le_sum fun m _ ↦ hshell m)
        _ = (5 * 2 ^ b * ∑ m ∈ range (M + 1), ((m : ℝ) + 1) ^ b * q ^ m) *
              (Real.sqrt n) ^ (b + 1) := by rw [← sum_mul, ← mul_sum]
        _ ≤ (5 * 2 ^ b * ∑' m : ℕ, ((m : ℝ) + 1) ^ b * q ^ m) * (Real.sqrt n) ^ (b + 1) := by
            gcongr; exact hgeom.sum_le_tsum _ fun m _ ↦ by positivity
        _ = (5 * 2 ^ b * ∑' m : ℕ, ((m : ℝ) + 1) ^ b * q ^ m) *
              (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by rw [sqrt_pow_add_one_eq_rpow]
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsummable : Summable fun j : ℤ ↦
      |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) :=
    summable_of_sum_le (fun _ ↦ by positivity) hsum_le
  exact ⟨hsummable, hsummable.tsum_le_of_sum_le hsum_le⟩

/-- Summability of the 1D integer Gaussian moment series
$\sum_{j \in \mathbb{Z}} |j - x|^b \exp(-c (j - x)^2 / n)$ for $c > 0$ and $n \ge 1$. -/
theorem summable_int_gauss_moment {c : ℝ} (hc : 0 < c) (b : ℕ) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun j : ℤ ↦ |(j : ℝ) - x| ^ b * Real.exp (-c * ((j : ℝ) - x) ^ 2 / n) :=
  (summable_and_tsum_int_gauss_moment_le hc b x hn).1

/-- Uniform global upper bound for the 1D integer Gaussian moment series over all shifts
$x_0 \in \mathbb{R}$ and all $n \ge 1$. -/
theorem exists_upper_tsum_int_gauss_moment {c : ℝ} (hc : 0 < c) (b : ℕ) :
    ∃ C₂ > 0, ∀ x₀ : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∑' j : ℤ, |(j : ℝ) - (n : ℝ) * x₀| ^ b *
        Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n)) ≤
        C₂ * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by
  let S : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ b * Real.exp (-c) ^ m
  have hS_pos : 0 < S := by
    have hgeom := summable_add_one_pow_mul_geom b (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    have h0 : (1 : ℝ) ≤ ∑ m ∈ ({0} : Finset ℕ), ((m : ℝ) + 1) ^ b * Real.exp (-c) ^ m := by simp
    exact lt_of_lt_of_le zero_lt_one (h0.trans (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity))
  exact ⟨5 * 2 ^ b * S, by positivity,
    fun x₀ n hn ↦ (summable_and_tsum_int_gauss_moment_le hc b ((n : ℝ) * x₀) hn).2⟩

/-- Uniform 1D integer Gaussian tail bound for $|j - n x_0| > R$ with $R \ge 0$ and $n \ge 1$. -/
theorem exists_upper_tsum_int_gauss_moment_tail {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x₀ : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ n : ℕ, 1 ≤ n →
      (∑' j : {j : ℤ // R < |(j : ℝ) - (n : ℝ) * x₀|},
        Real.exp (-c * ((j.1 : ℝ) - (n : ℝ) * x₀) ^ 2 / n)) ≤
        C * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-(c / 2) * R ^ 2 / n) := by
  obtain ⟨C₂, hC₂, hbound⟩ := exists_upper_tsum_int_gauss_moment (half_pos hc) 0
  refine ⟨C₂, hC₂, fun x₀ R hR n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let g : ℤ → ℝ := fun j ↦ ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / (n : ℝ)
  have hsum_half : Summable fun j : ℤ ↦ Real.exp (-(c / 2) * g j) := by
    refine (summable_int_gauss_moment (half_pos hc) 0 ((n : ℝ) * x₀) hn).congr fun j ↦ ?_
    simp only [g, pow_zero, one_mul]; ring_nf
  have htsum_half : (∑' j : ℤ, Real.exp (-(c / 2) * g j)) ≤ C₂ * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := hbound x₀ n hn
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h
    exact (tsum_congr fun j ↦ by dsimp [g]; ring_nf).trans_le h
  let e : {j : ℤ // R < |(j : ℝ) - (n : ℝ) * x₀|} ≃ {j : ℤ // R ^ 2 / (n : ℝ) < g j} :=
    { toFun := fun j ↦ ⟨j.1, div_lt_div_of_pos_right
        (by simpa [sq_abs] using pow_lt_pow_left₀ j.2 hR two_ne_zero) hn_pos⟩
      invFun := fun j ↦ ⟨j.1, by
        have hsq : R ^ 2 < |(j.1 : ℝ) - (n : ℝ) * x₀| ^ 2 := by
          rw [sq_abs]; exact (div_lt_div_iff_of_pos_right hn_pos).mp j.2
        nlinarith [abs_nonneg ((j.1 : ℝ) - (n : ℝ) * x₀)]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc (∑' j : {j : ℤ // R < |(j : ℝ) - (n : ℝ) * x₀|},
          Real.exp (-c * ((j.1 : ℝ) - (n : ℝ) * x₀) ^ 2 / n))
      = ∑' j : {j : ℤ // R ^ 2 / (n : ℝ) < g j}, Real.exp (-c * g j.1) := by
        rw [← e.tsum_eq]; refine tsum_congr fun j ↦ ?_; dsimp [e, g]; ring_nf
    _ ≤ (∑' j : ℤ, Real.exp (-(c / 2) * g j)) * Real.exp (-(c / 2) * (R ^ 2 / (n : ℝ))) :=
        (tsum_exp_tail_le hc.le (R ^ 2 / (n : ℝ)) hsum_half).2
    _ ≤ C₂ * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-(c / 2) * R ^ 2 / n) := by
        rw [show -(c / 2) * (R ^ 2 / (n : ℝ)) = -(c / 2) * R ^ 2 / (n : ℝ) by ring]; gcongr

/-- Uniform two-sided 1D Gaussian moment bound on the outer annulus
$n^{1/2} \le |j - n x_0| \le a n^{1/2 + \gamma}$ for $x_0 \ge 0$. -/
theorem exists_bounds_sum_nat_gauss_moment_ge_sqrt {c a γ : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hγ : 0 < γ) (b : ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ x₀ : ℝ, 0 ≤ x₀ → ∀ n : ℕ, N₀ ≤ n →
      C₁ * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) ≤
        ∑ j ∈ natLatticeAnnulus ((n : ℝ) * x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
            (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(j : ℝ) - (n : ℝ) * x₀| ^ b * Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) ∧
      ∑ j ∈ natLatticeAnnulus ((n : ℝ) * x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
            (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(j : ℝ) - (n : ℝ) * x₀| ^ b * Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) ≤
        C₂ * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by
  obtain ⟨C₂, hC₂, hupper⟩ := exists_upper_tsum_int_gauss_moment hc b
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (htend.eventually_ge_atTop (2 / a)).exists_forall_of_atTop
  let N₀ : ℕ := max 9 N₁
  refine ⟨(1 / 3) * Real.exp (-4 * c), by positivity, C₂, hC₂, N₀, fun x₀ hx₀ n hn ↦ ?_⟩
  have hn9 : 9 ≤ n := (le_max_left 9 N₁).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  constructor
  · have hsn_eq : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt n := (Real.sqrt_eq_rpow n).symm
    have hsn3 : 3 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn9)
    have ha_ge : 2 ≤ a * (n : ℝ) ^ γ := (div_le_iff₀' ha).mp (hN₁ n ((le_max_right 9 N₁).trans hn))
    have hR_ge : 2 * Real.sqrt n ≤ a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
      rw [Real.rpow_add hn_pos, hsn_eq]
      calc 2 * Real.sqrt n ≤ (a * (n : ℝ) ^ γ) * Real.sqrt n := by gcongr
        _ = a * (Real.sqrt n * (n : ℝ) ^ γ) := by ring
    let lo : ℕ := ⌈(n : ℝ) * x₀ + Real.sqrt n⌉₊
    let hi : ℕ := ⌊(n : ℝ) * x₀ + 2 * Real.sqrt n⌋₊
    have h1 : (lo : ℝ) < (n : ℝ) * x₀ + Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (n : ℝ) * x₀ + 2 * Real.sqrt n - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
    have hlo_hi : lo ≤ hi :=
      Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (lo : ℝ) < (hi : ℝ) + 1))
    have hcard_ge : (Real.sqrt n) / 3 ≤ ((Finset.Icc lo hi).card : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
    have hsub : Finset.Icc lo hi ⊆ natLatticeAnnulus ((n : ℝ) * x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
        (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)) := fun j hj ↦ by
      rw [mem_Icc] at hj; rw [mem_natLatticeAnnulus_iff, hsn_eq]
      have hj_lo : (n : ℝ) * x₀ + Real.sqrt n ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hj.1)
      have hj_hi : (j : ℝ) ≤ (n : ℝ) * x₀ + 2 * Real.sqrt n :=
        (by exact_mod_cast hj.2 : (j : ℝ) ≤ hi).trans (Nat.floor_le (by positivity))
      rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    calc (1 / 3) * Real.exp (-4 * c) * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2)
        = ((Real.sqrt n) / 3) * ((Real.sqrt n) ^ b * Real.exp (-4 * c)) := by
          rw [← sqrt_pow_add_one_eq_rpow, pow_succ]; ring
      _ ≤ ((Finset.Icc lo hi).card : ℝ) * ((Real.sqrt n) ^ b * Real.exp (-4 * c)) := by gcongr
      _ = ∑ _j ∈ Finset.Icc lo hi, (Real.sqrt n) ^ b * Real.exp (-4 * c) := by simp
      _ ≤ ∑ j ∈ Finset.Icc lo hi, |(j : ℝ) - (n : ℝ) * x₀| ^ b *
            Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) := sum_le_sum fun j hj ↦ by
          rw [mem_Icc] at hj
          have hj_lo : (n : ℝ) * x₀ + Real.sqrt n ≤ (j : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hj.1)
          have hj_hi : (j : ℝ) ≤ (n : ℝ) * x₀ + 2 * Real.sqrt n :=
            (by exact_mod_cast hj.2 : (j : ℝ) ≤ hi).trans (Nat.floor_le (by positivity))
          have hd_lo : Real.sqrt n ≤ |(j : ℝ) - (n : ℝ) * x₀| := by
            rw [abs_of_nonneg (by linarith)]; linarith
          have hd_hi : |(j : ℝ) - (n : ℝ) * x₀| ≤ 2 * Real.sqrt n := by
            rw [abs_of_nonneg (by linarith)]; linarith
          refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg n) hd_lo b) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) b)
          have hsq : ((j : ℝ) - (n : ℝ) * x₀) ^ 2 ≤ 4 * (n : ℝ) := by
            have := pow_le_pow_left₀ (abs_nonneg _) hd_hi 2
            rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at this; linarith
          calc -4 * c = -c * (4 * (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
            _ ≤ -c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
      _ ≤ ∑ j ∈ natLatticeAnnulus ((n : ℝ) * x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
            (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)), |(j : ℝ) - (n : ℝ) * x₀| ^ b *
              Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  · exact (sum_comp_le_tsum_of_inj (i := Nat.cast) _ Nat.cast_injective (fun _ ↦ by positivity)
      (summable_int_gauss_moment hc b ((n : ℝ) * x₀) hn1)).trans (hupper x₀ n hn1)

/-- Uniform two-sided 1D Gaussian moment bound on the natural-number ball
$|j - n x_0| \le a n^{1/2 + \gamma}$ for $x_0 \ge 0$. -/
theorem exists_bounds_sum_nat_gauss_moment {c a γ : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hγ : 0 < γ) (b : ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ x₀ : ℝ, 0 ≤ x₀ → ∀ n : ℕ, N₀ ≤ n →
      C₁ * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) ≤
        ∑ j ∈ natLatticeBall ((n : ℝ) * x₀) (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(j : ℝ) - (n : ℝ) * x₀| ^ b * Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) ∧
      ∑ j ∈ natLatticeBall ((n : ℝ) * x₀) (a * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(j : ℝ) - (n : ℝ) * x₀| ^ b * Real.exp (-c * ((j : ℝ) - (n : ℝ) * x₀) ^ 2 / n) ≤
        C₂ * (n : ℝ) ^ (((1 : ℝ) + (b : ℝ)) / 2) := by
  obtain ⟨C₁, hC₁, C₂', _, N₀', h_ann⟩ := exists_bounds_sum_nat_gauss_moment_ge_sqrt hc ha hγ b
  obtain ⟨C₂, hC₂, h_int⟩ := exists_upper_tsum_int_gauss_moment hc b
  refine ⟨C₁, hC₁, C₂, hC₂, max 1 N₀', fun x₀ hx₀ n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀').trans hn
  refine ⟨(h_ann x₀ hx₀ n ((le_max_right 1 N₀').trans hn)).1.trans ?_, ?_⟩
  · exact sum_le_sum_of_subset_of_nonneg (natLatticeAnnulus_subset_natLatticeBall _ _ _)
      fun _ _ _ ↦ by positivity
  · exact (sum_comp_le_tsum_of_inj (i := Nat.cast) _ Nat.cast_injective
      (fun _ ↦ by positivity) (summable_int_gauss_moment hc b ((n : ℝ) * x₀) hn1)).trans
      (h_int x₀ n hn1)

/-! ### 2. Multivariate Positive Lattice Cones and Gaussian Moment Asymptotics -/

section LatticeBasic

variable {r : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The positive lattice point $\sum_{j=1}^r k_j b_j \in E$ associated to $k : \mathrm{Fin}\,r \to
\mathbb{N}$ and a basis $B$. -/
noncomputable def latticePoint (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ) : E :=
  ∑ j, (k j : ℝ) • B j

/-- Definitional unfolding of `latticePoint`. -/
lemma latticePoint_def (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ) :
    latticePoint B k = ∑ j, (k j : ℝ) • B j := rfl

@[simp, grind =]
lemma latticePoint_zero (B : Module.Basis (Fin r) ℝ E) : latticePoint B 0 = 0 := by
  simp [latticePoint_def]

/-- Coordinate functional `B.coord j` evaluated on `latticePoint B k`. -/
lemma coord_latticePoint (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ) (j : Fin r) :
    B.coord j (latticePoint B k) = (k j : ℝ) := by
  rw [latticePoint_def, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]
  · exact fun hj ↦ absurd (mem_univ j) hj

@[simp, grind =]
lemma repr_latticePoint (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ) (j : Fin r) :
    B.repr (latticePoint B k) j = (k j : ℝ) := by
  rw [← Module.Basis.coord_apply, coord_latticePoint]

/-- The map `latticePoint B` from natural-number multi-indices to $E$ is injective. -/
lemma latticePoint_injective (B : Module.Basis (Fin r) ℝ E) :
    Function.Injective (latticePoint B) := by
  intro k₁ k₂ h
  ext j
  have := congr_arg (B.coord j) h
  rw [coord_latticePoint, coord_latticePoint] at this
  exact_mod_cast this

/-- The positive lattice cone
$\Lambda = \{\sum_{j=1}^r k_j b_j : k \in \mathbb{N}^r\} \subseteq E$. -/
noncomputable def posLatticeCone (B : Module.Basis (Fin r) ℝ E) : Set E :=
  Set.range (latticePoint B)

/-- Definitional unfolding of `posLatticeCone`. -/
lemma posLatticeCone_def (B : Module.Basis (Fin r) ℝ E) :
    posLatticeCone B = Set.range (latticePoint B) := rfl

@[simp, grind =]
lemma mem_posLatticeCone_iff (B : Module.Basis (Fin r) ℝ E) {x : E} :
    x ∈ posLatticeCone B ↔ ∃ k : Fin r → ℕ, latticePoint B k = x := Iff.rfl

/-- The closed positive cone $S_0 = \{x \in E : \forall j,\, B.\mathrm{coord}\,j\,x \ge 0\}$. -/
def posCone (B : Module.Basis (Fin r) ℝ E) : Set E :=
  {x : E | ∀ j, 0 ≤ B.coord j x}

/-- Definitional unfolding of `posCone`. -/
lemma posCone_def (B : Module.Basis (Fin r) ℝ E) :
    posCone B = {x : E | ∀ j, 0 ≤ B.coord j x} := rfl

@[simp, grind =]
lemma mem_posCone_iff (B : Module.Basis (Fin r) ℝ E) {x : E} :
    x ∈ posCone B ↔ ∀ j, 0 ≤ B.coord j x := Iff.rfl

/-- Every positive lattice point belongs to `posCone B`. -/
lemma latticePoint_mem_posCone (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ) :
    latticePoint B k ∈ posCone B := fun j ↦ by
  rw [coord_latticePoint]; exact Nat.cast_nonneg (k j)

end LatticeBasic

section NormedBasic

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate functional `B.coord j` on a shifted lattice vector `latticePoint B k - a • x₀`. -/
lemma coord_latticePoint_sub_smul (B : Module.Basis (Fin r) ℝ E) (k : Fin r → ℕ)
    (a : ℝ) (x₀ : E) (j : Fin r) :
    B.coord j (latticePoint B k - a • x₀) = (k j : ℝ) - a * B.coord j x₀ := by
  rw [map_sub, coord_latticePoint, map_smul, smul_eq_mul]

private lemma norm_sub_smul_le_of_coord_le (B : Module.Basis (Fin r) ℝ E) {k : Fin r → ℕ}
    {a : ℝ} {x₀ : E} {M : ℝ} (hk : ∀ j, |(k j : ℝ) - a * B.coord j x₀| ≤ M) :
    ‖latticePoint B k - a • x₀‖ ≤ (∑ j, ‖B j‖) * M := by
  have hexp : latticePoint B k - a • x₀ = ∑ j, ((k j : ℝ) - a * B.coord j x₀) • B j := by
    conv_lhs => rw [← B.sum_repr x₀]
    rw [Finset.smul_sum, latticePoint_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, sub_smul, Module.Basis.coord_apply]
  rw [hexp]
  calc ‖∑ j, ((k j : ℝ) - a * B.coord j x₀) • B j‖
      ≤ ∑ j, ‖((k j : ℝ) - a * B.coord j x₀) • B j‖ := norm_sum_le _ _
    _ = ∑ j, |(k j : ℝ) - a * B.coord j x₀| * ‖B j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, M * ‖B j‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hk j) (norm_nonneg _)
    _ = (∑ j, ‖B j‖) * M := by rw [← Finset.mul_sum, mul_comm]

private lemma latticeGaussian_le_prod (B : Module.Basis (Fin r) ℝ E) {c κ₁ : ℝ}
    (hc : 0 ≤ c) (β : Fin r → ℕ) (x₀ : E) {n : ℕ} (hn : 1 ≤ n)
    (hlo : ∀ x : E, κ₁ * ∑ j, (B.coord j x) ^ 2 ≤ ‖x‖ ^ 2) (k : Fin r → ℕ) :
    (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
        Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) ≤
      ∏ j, |(k j : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
        Real.exp (-(c * κ₁) * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp_rw [coord_latticePoint_sub_smul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _)
  have h1 := hlo (latticePoint B k - (n : ℝ) • x₀)
  simp_rw [coord_latticePoint_sub_smul] at h1
  calc -c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / (n : ℝ)
      ≤ -c * (κ₁ * ∑ j, ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    _ = ∑ j, -(c * κ₁) * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / (n : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]; ring

private lemma prod_le_latticeGaussian (B : Module.Basis (Fin r) ℝ E) {c κ₂ : ℝ}
    (hc : 0 ≤ c) (β : Fin r → ℕ) (x₀ : E) {n : ℕ} (hn : 1 ≤ n)
    (hhi : ∀ x : E, ‖x‖ ^ 2 ≤ κ₂ * ∑ j, (B.coord j x) ^ 2) (k : Fin r → ℕ) :
    (∏ j, |(k j : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
        Real.exp (-(c * κ₂) * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n)) ≤
      (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
        Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp_rw [coord_latticePoint_sub_smul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _)
  have h2 := hhi (latticePoint B k - (n : ℝ) • x₀)
  simp_rw [coord_latticePoint_sub_smul] at h2
  calc ∑ j, -(c * κ₂) * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / (n : ℝ)
      = -c * (κ₂ * ∑ j, ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2) / (n : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]; ring
    _ ≤ -c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) hn_pos.le

end NormedBasic

section FiniteDimGaussian

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two-sided equivalence between the squared norm on $E$ and the sum of squared coordinates in a
finite basis $B : \mathrm{Module.Basis}\,(\mathrm{Fin}\,r)\,\mathbb{R}\,E$. -/
theorem exists_coord_sq_bounds_of_basis (B : Module.Basis (Fin r) ℝ E) :
    ∃ κ₁ > 0, ∃ κ₂ > 0, ∀ x : E,
      κ₁ * ∑ j, (B.coord j x) ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ κ₂ * ∑ j, (B.coord j x) ^ 2 := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (B.equivFun.trans (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  obtain ⟨c₁, hc₁, hle₁⟩ := L.toContinuousLinearMap.bound
  obtain ⟨c₂, hc₂, hle₂⟩ := L.symm.toContinuousLinearMap.bound
  have hnorm_L : ∀ x : E, ‖L x‖ ^ 2 = ∑ j, (B.coord j x) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [L, Real.norm_eq_abs, sq_abs, Module.Basis.coord_apply]
  refine ⟨((max c₁ 1) ^ 2)⁻¹, by positivity, (max c₂ 1) ^ 2, by positivity, fun x ↦ ?_⟩
  have h1 : ‖L x‖ ≤ max c₁ 1 * ‖x‖ :=
    (hle₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  have h2 : ‖x‖ ≤ max c₂ 1 * ‖L x‖ := by
    calc ‖x‖ = ‖L.symm (L x)‖ := by rw [L.symm_apply_apply]
      _ ≤ c₂ * ‖L x‖ := hle₂ (L x)
      _ ≤ max c₂ 1 * ‖L x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hc₁_pos : 0 < (max c₁ 1) ^ 2 := by positivity
  constructor
  · rw [← hnorm_L x, inv_mul_le_iff₀ hc₁_pos]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at this
  · rw [← hnorm_L x, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- Finiteness of the set of natural-number multi-indices $k \in \mathbb{N}^r$ satisfying
$\|\sum_j k_j b_j - n x_0\| \le n^{1/2 + \gamma}$. -/
lemma finite_gaussianLatticeWindow (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ) (n : ℕ) :
    {k : Fin r → ℕ | ‖latticePoint B k - (n : ℝ) • x₀‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + γ)}.Finite := by
  obtain ⟨κ₁, hκ₁, _, _, hbounds⟩ := exists_coord_sq_bounds_of_basis B
  let R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 + γ) / Real.sqrt κ₁
  refine (Set.Finite.pi fun j : Fin r ↦
    (natLatticeBall ((n : ℝ) * B.coord j x₀) R).finite_toSet).subset fun k hk ↦ ?_
  intro j _
  rw [mem_coe, mem_natLatticeBall_iff, le_div_iff₀ (Real.sqrt_pos.mpr hκ₁)]
  have hsq_j : ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 ≤
      ∑ i, (B.coord i (latticePoint B k - (n : ℝ) • x₀)) ^ 2 := by
    rw [← coord_latticePoint_sub_smul]
    exact Finset.single_le_sum (f := fun i ↦ (B.coord i (latticePoint B k - (n : ℝ) • x₀)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ j)
  have hsq : (|(k j : ℝ) - (n : ℝ) * B.coord j x₀| * Real.sqrt κ₁) ^ 2 ≤
      ((n : ℝ) ^ ((1 : ℝ) / 2 + γ)) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hκ₁.le, mul_comm]
    calc κ₁ * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2
        ≤ κ₁ * ∑ i, (B.coord i (latticePoint B k - (n : ℝ) • x₀)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_j hκ₁.le
      _ ≤ ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 := (hbounds _).1
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + γ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
  nlinarith [abs_nonneg ((k j : ℝ) - (n : ℝ) * B.coord j x₀), Real.sqrt_pos.mpr hκ₁,
    Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ((1 : ℝ) / 2 + γ)]

/-- The finite Gaussian lattice window
$\Lambda_n = \{k \in \mathbb{N}^r : \|\sum_j k_j b_j - n x_0\| \le n^{1/2 + \gamma}\}$. -/
noncomputable def gaussianLatticeWindow (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ)
    (n : ℕ) : Finset (Fin r → ℕ) :=
  (finite_gaussianLatticeWindow B x₀ γ n).toFinset

/-- Definitional unfolding of `gaussianLatticeWindow`. -/
lemma gaussianLatticeWindow_def (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ) (n : ℕ) :
    gaussianLatticeWindow B x₀ γ n = (finite_gaussianLatticeWindow B x₀ γ n).toFinset := rfl

@[simp, grind =]
lemma mem_gaussianLatticeWindow_iff (B : Module.Basis (Fin r) ℝ E) {x₀ : E} {γ : ℝ} {n : ℕ}
    {k : Fin r → ℕ} :
    k ∈ gaussianLatticeWindow B x₀ γ n ↔
      ‖latticePoint B k - (n : ℝ) • x₀‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
  rw [gaussianLatticeWindow_def, Set.Finite.mem_toFinset, Set.mem_ofPred]

/-- The finite Gaussian lattice annulus consisting of $k \in \Lambda_n$ with $\ell^\infty$
coordinate deviation $\max_j |k_j - n B.\mathrm{coord}\,j\,x_0| \ge n^{1/2}$. -/
noncomputable def gaussianLatticeAnnulus (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ)
    (n : ℕ) : Finset (Fin r → ℕ) :=
  (gaussianLatticeWindow B x₀ γ n).filter fun k ↦
    ∃ j, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ |(k j : ℝ) - (n : ℝ) * B.coord j x₀|

/-- Definitional unfolding of `gaussianLatticeAnnulus`. -/
lemma gaussianLatticeAnnulus_def (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ) (n : ℕ) :
    gaussianLatticeAnnulus B x₀ γ n =
      (gaussianLatticeWindow B x₀ γ n).filter fun k ↦
        ∃ j, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ |(k j : ℝ) - (n : ℝ) * B.coord j x₀| := rfl

@[simp, grind =]
lemma mem_gaussianLatticeAnnulus_iff (B : Module.Basis (Fin r) ℝ E) {x₀ : E} {γ : ℝ} {n : ℕ}
    {k : Fin r → ℕ} :
    k ∈ gaussianLatticeAnnulus B x₀ γ n ↔
      ‖latticePoint B k - (n : ℝ) • x₀‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        ∃ j, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ |(k j : ℝ) - (n : ℝ) * B.coord j x₀| := by
  rw [gaussianLatticeAnnulus_def, Finset.mem_filter, mem_gaussianLatticeWindow_iff]

/-- Every index in `gaussianLatticeAnnulus B x₀ γ n` lies in `gaussianLatticeWindow B x₀ γ n`. -/
lemma gaussianLatticeAnnulus_subset_window (B : Module.Basis (Fin r) ℝ E) (x₀ : E) (γ : ℝ)
    (n : ℕ) :
    gaussianLatticeAnnulus B x₀ γ n ⊆ gaussianLatticeWindow B x₀ γ n := by
  rw [gaussianLatticeAnnulus_def]; exact filter_subset _ _

private lemma prod_rpow_half_add {r : ℕ} (β : Fin r → ℕ) (n : ℕ) :
    (∏ j : Fin r, (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2)) =
      (n : ℝ) ^ (((r : ℝ) + ∑ j : Fin r, (β j : ℝ)) / 2) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  induction r with
  | zero => simp
  | succ r ih =>
    have hsum_nn : 0 ≤ ((r : ℝ) + ∑ j : Fin r, (β j.succ : ℝ)) / 2 :=
      div_nonneg (add_nonneg (Nat.cast_nonneg r)
        (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)) zero_le_two
    have h1_pos : 0 < ((1 : ℝ) + (β 0 : ℝ)) / 2 :=
      div_pos (add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _)) two_pos
    rw [Fin.prod_univ_succ, ih (fun j ↦ β j.succ), ← Real.rpow_add' hn (by linarith)]
    congr 1; rw [Fin.sum_univ_succ, Nat.cast_succ]; ring

/-- Summability of the multivariate lattice Gaussian moment series over $k \in \mathbb{N}^r$. -/
theorem summable_latticeGaussian (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (β : Fin r → ℕ) (x₀ : E) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : Fin r → ℕ ↦
      (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
        Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) := by
  obtain ⟨κ₁, hκ₁, _, _, hbounds⟩ := exists_coord_sq_bounds_of_basis B
  have h1d : ∀ j : Fin r, Summable fun m : ℕ ↦
      |(m : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
        Real.exp (-(c * κ₁) * ((m : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n) :=
    fun j ↦ (summable_int_gauss_moment (mul_pos hc hκ₁) (β j) ((n : ℝ) * B.coord j x₀) hn)
      |>.comp_injective Nat.cast_injective
  have hprod := (summable_pi_prod_of_nonneg (fun j m ↦ by positivity) h1d).1
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (latticeGaussian_le_prod B hc.le β x₀ hn fun x ↦ (hbounds x).1) hprod

/-- Uniform global upper bound for the multivariate lattice Gaussian moment series over all
$x_0 \in E$ and $n \ge 1$. -/
theorem exists_upper_tsum_latticeGaussian (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (β : Fin r → ℕ) :
    ∃ C₂ > 0, ∀ x₀ : E, ∀ n : ℕ, 1 ≤ n →
      (∑' k : Fin r → ℕ,
        (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
          Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n)) ≤
        C₂ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) := by
  obtain ⟨κ₁, hκ₁, _, _, hbounds⟩ := exists_coord_sq_bounds_of_basis B
  have h1d : ∀ j : Fin r, ∃ D > 0, ∀ y : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∑' m : ℤ, |(m : ℝ) - (n : ℝ) * y| ^ (β j) *
        Real.exp (-(c * κ₁) * ((m : ℝ) - (n : ℝ) * y) ^ 2 / n)) ≤
        D * (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2) :=
    fun j ↦ exists_upper_tsum_int_gauss_moment (mul_pos hc hκ₁) (β j)
  choose D hD_pos hD_bound using h1d
  refine ⟨∏ j, D j, Finset.prod_pos fun j _ ↦ hD_pos j, fun x₀ n hn ↦ ?_⟩
  let g : Fin r → ℕ → ℝ := fun j m ↦
    |(m : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
      Real.exp (-(c * κ₁) * ((m : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n)
  have hg_sum : ∀ j, Summable (g j) := fun j ↦
    (summable_int_gauss_moment (mul_pos hc hκ₁) (β j) ((n : ℝ) * B.coord j x₀) hn)
      |>.comp_injective Nat.cast_injective
  obtain ⟨hprod_sum, hprod_eq⟩ := summable_pi_prod_of_nonneg (fun j m ↦ by positivity) hg_sum
  calc (∑' k : Fin r → ℕ,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n))
      ≤ ∑' k : Fin r → ℕ, ∏ j, g j (k j) :=
        (summable_latticeGaussian B hc β x₀ hn).tsum_le_tsum
          (latticeGaussian_le_prod B hc.le β x₀ hn fun x ↦ (hbounds x).1) hprod_sum
    _ = ∏ j, ∑' m : ℕ, g j m := hprod_eq
    _ ≤ ∏ j, D j * (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ tsum_nonneg fun _ ↦ by positivity) fun j _ ↦ ?_
        exact (tsum_comp_le_of_inj (i := Nat.cast) Nat.cast_injective (fun _ ↦ by positivity)
          (summable_int_gauss_moment (mul_pos hc hκ₁) (β j) ((n : ℝ) * B.coord j x₀) hn)).trans
          (hD_bound j (B.coord j x₀) n hn)
    _ = (∏ j, D j) * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) := by
        rw [Finset.prod_mul_distrib, prod_rpow_half_add]

/-- Uniform multivariate Gaussian tail bound for $\|\sum_j k_j b_j - n x_0\| > R$ ($R \ge 0$). -/
theorem exists_upper_tsum_latticeGaussian_tail (B : Module.Basis (Fin r) ℝ E) {c : ℝ}
    (hc : 0 < c) :
    ∃ C > 0, ∀ x₀ : E, ∀ R : ℝ, 0 ≤ R → ∀ n : ℕ, 1 ≤ n →
      (∑' k : {k : Fin r → ℕ // R < ‖latticePoint B k - (n : ℝ) • x₀‖},
        Real.exp (-c * ‖latticePoint B k.1 - (n : ℝ) • x₀‖ ^ 2 / n)) ≤
        C * (n : ℝ) ^ ((r : ℝ) / 2) * Real.exp (-(c / 2) * R ^ 2 / n) := by
  obtain ⟨C₂, hC₂, hbound⟩ := exists_upper_tsum_latticeGaussian B (half_pos hc) 0
  refine ⟨C₂, hC₂, fun x₀ R hR n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let g : (Fin r → ℕ) → ℝ := fun k ↦ ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / (n : ℝ)
  have hsum_half : Summable fun k : Fin r → ℕ ↦ Real.exp (-(c / 2) * g k) := by
    refine (summable_latticeGaussian B (half_pos hc) 0 x₀ hn).congr fun k ↦ ?_
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, g]; ring_nf
  have htsum_half :
      (∑' k : Fin r → ℕ, Real.exp (-(c / 2) * g k)) ≤ C₂ * (n : ℝ) ^ ((r : ℝ) / 2) := by
    have h := hbound x₀ n hn
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, Nat.cast_zero,
      Finset.sum_const_zero, add_zero] at h
    exact (tsum_congr fun k ↦ by dsimp [g]; ring_nf).trans_le h
  let e : {k : Fin r → ℕ // R < ‖latticePoint B k - (n : ℝ) • x₀‖} ≃
      {k : Fin r → ℕ // R ^ 2 / (n : ℝ) < g k} :=
    { toFun := fun k ↦ ⟨k.1, div_lt_div_of_pos_right (pow_lt_pow_left₀ k.2 hR two_ne_zero) hn_pos⟩
      invFun := fun k ↦ ⟨k.1, by
        have := (div_lt_div_iff_of_pos_right hn_pos).mp k.2
        nlinarith [norm_nonneg (latticePoint B k.1 - (n : ℝ) • x₀)]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htail := (tsum_exp_tail_le hc.le (R ^ 2 / (n : ℝ)) hsum_half).2
  calc (∑' k : {k : Fin r → ℕ // R < ‖latticePoint B k - (n : ℝ) • x₀‖},
          Real.exp (-c * ‖latticePoint B k.1 - (n : ℝ) • x₀‖ ^ 2 / n))
      = ∑' k : {k : Fin r → ℕ // R ^ 2 / (n : ℝ) < g k}, Real.exp (-c * g k.1) := by
        rw [← e.tsum_eq]; refine tsum_congr fun k ↦ ?_; dsimp [e, g]; ring_nf
    _ ≤ (∑' k : Fin r → ℕ, Real.exp (-(c / 2) * g k)) *
          Real.exp (-(c / 2) * (R ^ 2 / (n : ℝ))) := htail
    _ ≤ (C₂ * (n : ℝ) ^ ((r : ℝ) / 2)) * Real.exp (-(c / 2) * R ^ 2 / n) := by
        rw [show -(c / 2) * (R ^ 2 / (n : ℝ)) = -(c / 2) * R ^ 2 / (n : ℝ) by ring]
        gcongr

private lemma exists_lower_piFinset_annulus (B : Module.Basis (Fin r) ℝ E) {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (β : Fin r → ℕ) :
    ∃ C₁ > 0, ∃ N₀ ≥ 1, ∀ x₀ ∈ posCone B, ∀ n : ℕ, N₀ ≤ n →
      let A : Fin r → Finset ℕ := fun j ↦
        natLatticeAnnulus ((n : ℝ) * B.coord j x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
          (((∑ i, ‖B i‖) + 1)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ))
      (Fintype.piFinset A ⊆ gaussianLatticeWindow B x₀ γ n) ∧
        C₁ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) ≤
          ∑ k ∈ Fintype.piFinset A,
            (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
              Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) := by
  obtain ⟨_, _, κ₂, hκ₂, hbounds⟩ := exists_coord_sq_bounds_of_basis B
  let S_norm : ℝ := (∑ j, ‖B j‖) + 1
  have hS_pos : 0 < S_norm := by
    have : 0 ≤ ∑ j, ‖B j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have ha : 0 < S_norm⁻¹ := inv_pos.mpr hS_pos
  have h1d : ∀ j : Fin r, ∃ d₁ > 0, ∃ d₂ > 0, ∃ M : ℕ, ∀ y : ℝ, 0 ≤ y → ∀ n : ℕ, M ≤ n →
      d₁ * (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2) ≤
        ∑ m ∈ natLatticeAnnulus ((n : ℝ) * y) ((n : ℝ) ^ ((1 : ℝ) / 2))
            (S_norm⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(m : ℝ) - (n : ℝ) * y| ^ (β j) *
            Real.exp (-(c * κ₂) * ((m : ℝ) - (n : ℝ) * y) ^ 2 / n) ∧
      ∑ m ∈ natLatticeAnnulus ((n : ℝ) * y) ((n : ℝ) ^ ((1 : ℝ) / 2))
            (S_norm⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)),
          |(m : ℝ) - (n : ℝ) * y| ^ (β j) *
            Real.exp (-(c * κ₂) * ((m : ℝ) - (n : ℝ) * y) ^ 2 / n) ≤
        d₂ * (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2) :=
    fun j ↦ exists_bounds_sum_nat_gauss_moment_ge_sqrt (mul_pos hc hκ₂) ha hγ (β j)
  choose d₁ hd₁ _ _ M hM using h1d
  let N₀ : ℕ := Finset.univ.sup M ⊔ 1
  refine ⟨∏ j, d₁ j, Finset.prod_pos fun j _ ↦ hd₁ j, N₀, le_sup_right, fun x₀ hx₀ n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_sup_right.trans hn
  intro A
  have hsub : Fintype.piFinset A ⊆ gaussianLatticeWindow B x₀ γ n := by
    intro k hk
    rw [Fintype.mem_piFinset] at hk
    rw [mem_gaussianLatticeWindow_iff]
    have hcoord : ∀ j, |(k j : ℝ) - (n : ℝ) * B.coord j x₀| ≤
        S_norm⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ) :=
      fun j ↦ (mem_natLatticeAnnulus_iff.mp (hk j)).2
    have hR_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + γ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc ‖latticePoint B k - (n : ℝ) • x₀‖
        ≤ (∑ j, ‖B j‖) * (S_norm⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)) :=
          norm_sub_smul_le_of_coord_le B hcoord
      _ ≤ S_norm * (S_norm⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ)) := by
          gcongr; dsimp [S_norm]; linarith
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + γ) := by rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
  refine ⟨hsub, ?_⟩
  calc (∏ j, d₁ j) * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2)
      = ∏ j, d₁ j * (n : ℝ) ^ (((1 : ℝ) + (β j : ℝ)) / 2) := by
        rw [Finset.prod_mul_distrib, prod_rpow_half_add]
    _ ≤ ∏ j, ∑ m ∈ A j, |(m : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
          Real.exp (-(c * κ₂) * ((m : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (hd₁ j).le
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun j _ ↦ ?_
        exact (hM j (B.coord j x₀) (hx₀ j) n
          ((Finset.le_sup (mem_univ j)).trans (le_sup_left.trans hn))).1
    _ = ∑ k ∈ Fintype.piFinset A, ∏ j, |(k j : ℝ) - (n : ℝ) * B.coord j x₀| ^ (β j) *
          Real.exp (-(c * κ₂) * ((k j : ℝ) - (n : ℝ) * B.coord j x₀) ^ 2 / n) :=
        Finset.prod_univ_sum _ _
    _ ≤ ∑ k ∈ Fintype.piFinset A,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) :=
        sum_le_sum fun k _ ↦ prod_le_latticeGaussian B hc.le β x₀ hn1 (fun x ↦ (hbounds x).2) k

/-- Uniform two-sided multivariate Gaussian moment bound over `gaussianLatticeWindow B x₀ γ n` for
all $x_0 \in \mathrm{posCone}\,B$. -/
theorem exists_bounds_latticeGaussianSum (B : Module.Basis (Fin r) ℝ E) {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (β : Fin r → ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ x₀ ∈ posCone B, ∀ n : ℕ, N₀ ≤ n →
      C₁ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) ≤
        ∑ k ∈ gaussianLatticeWindow B x₀ γ n,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) ∧
      ∑ k ∈ gaussianLatticeWindow B x₀ γ n,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) ≤
        C₂ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hlo⟩ := exists_lower_piFinset_annulus B hc hγ β
  obtain ⟨C₂, hC₂, hhi⟩ := exists_upper_tsum_latticeGaussian B hc β
  refine ⟨C₁, hC₁, C₂, hC₂, N₀, fun x₀ hx₀ n hn ↦ ?_⟩
  obtain ⟨hsub, hsum_lo⟩ := hlo x₀ hx₀ n hn
  have hn1 : 1 ≤ n := hN₀.trans hn
  refine ⟨hsum_lo.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity), ?_⟩
  exact ((summable_latticeGaussian B hc β x₀ hn1).sum_le_tsum _ fun _ _ ↦ by positivity).trans
    (hhi x₀ n hn1)

/-- Uniform two-sided multivariate Gaussian moment bound over `gaussianLatticeAnnulus B x₀ γ n` for
$r \ge 1$ and $x_0 \in \mathrm{posCone}\,B$. -/
theorem exists_bounds_latticeGaussianAnnulusSum (hr : 0 < r)
    (B : Module.Basis (Fin r) ℝ E) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (β : Fin r → ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ x₀ ∈ posCone B, ∀ n : ℕ, N₀ ≤ n →
      C₁ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) ≤
        ∑ k ∈ gaussianLatticeAnnulus B x₀ γ n,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) ∧
      ∑ k ∈ gaussianLatticeAnnulus B x₀ γ n,
          (∏ j, |B.coord j (latticePoint B k - (n : ℝ) • x₀)| ^ (β j)) *
            Real.exp (-c * ‖latticePoint B k - (n : ℝ) • x₀‖ ^ 2 / n) ≤
        C₂ * (n : ℝ) ^ (((r : ℝ) + ∑ j, (β j : ℝ)) / 2) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hlo⟩ := exists_lower_piFinset_annulus B hc hγ β
  obtain ⟨C₂, hC₂, hhi⟩ := exists_upper_tsum_latticeGaussian B hc β
  refine ⟨C₁, hC₁, C₂, hC₂, N₀, fun x₀ hx₀ n hn ↦ ?_⟩
  obtain ⟨hsub_win, hsum_lo⟩ := hlo x₀ hx₀ n hn
  have hn1 : 1 ≤ n := hN₀.trans hn
  have hsub_ann : Fintype.piFinset (fun j ↦
      natLatticeAnnulus ((n : ℝ) * B.coord j x₀) ((n : ℝ) ^ ((1 : ℝ) / 2))
        (((∑ i, ‖B i‖) + 1)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 2 + γ))) ⊆
      gaussianLatticeAnnulus B x₀ γ n := by
    intro k hk
    rw [mem_gaussianLatticeAnnulus_iff]
    refine ⟨mem_gaussianLatticeWindow_iff B |>.mp (hsub_win hk), ⟨0, hr⟩, ?_⟩
    exact (mem_natLatticeAnnulus_iff.mp (Fintype.mem_piFinset.mp hk ⟨0, hr⟩)).1
  refine ⟨hsum_lo.trans (sum_le_sum_of_subset_of_nonneg hsub_ann fun _ _ _ ↦ by positivity), ?_⟩
  exact ((summable_latticeGaussian B hc β x₀ hn1).sum_le_tsum _ fun _ _ ↦ by positivity).trans
    (hhi x₀ n hn1)

end FiniteDimGaussian

/-! ### 3. Wall-Slice Polynomial-Gaussian Bound -/

private lemma exists_linearMap_family_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (L : ι → (E →ₗ[ℝ] ℝ)) :
    ∃ M ≥ 1, ∀ i : ι, ∀ x : E, |L i x| ≤ M * ‖x‖ := by
  cases nonempty_fintype ι
  let S : NNReal := Finset.univ.sup fun i : ι ↦ ‖(L i).toContinuousLinearMap‖₊
  refine ⟨(S : ℝ) + 1, by linarith [NNReal.coe_nonneg S], fun i x ↦ ?_⟩
  have h1 : ‖L i x‖ ≤ (‖(L i).toContinuousLinearMap‖₊ : ℝ) * ‖x‖ :=
    (L i).toContinuousLinearMap.le_opNorm x
  have h2 : (‖(L i).toContinuousLinearMap‖₊ : ℝ) ≤ (S : ℝ) + 1 := by
    have : ‖(L i).toContinuousLinearMap‖₊ ≤ S :=
      Finset.le_sup (f := fun i' : ι ↦ ‖(L i').toContinuousLinearMap‖₊) (mem_univ i)
    exact (NNReal.coe_le_coe.mpr this).trans (by linarith)
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

private lemma one_add_sq_mul_exp_le {a : ℝ} (ha : 0 < a) (M x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 + M ^ 2 * x ^ 2) * Real.exp (-a * x ^ 2 / n) ≤
      (1 + 2 * M ^ 2 / a) * (n : ℝ) * Real.exp (-(a / 2) * x ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := a * x ^ 2 / (2 * (n : ℝ))
  have ht : 0 ≤ t := div_nonneg (mul_nonneg ha.le (sq_nonneg x)) (by positivity)
  have hexp_t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hx2 : x ^ 2 ≤ (2 * (n : ℝ) / a) * Real.exp t := by
    have : t ≤ Real.exp t := by linarith
    calc x ^ 2 = (2 * (n : ℝ) / a) * t := by dsimp [t]; field_simp [ha.ne', hn_pos.ne']
      _ ≤ (2 * (n : ℝ) / a) * Real.exp t :=
        mul_le_mul_of_nonneg_left this (div_nonneg (by positivity) ha.le)
  have hfac : 1 + M ^ 2 * x ^ 2 ≤ (1 + 2 * M ^ 2 / a) * (n : ℝ) * Real.exp t := by
    have he1 : (1 : ℝ) ≤ (n : ℝ) * Real.exp t := by nlinarith
    have hMx : M ^ 2 * x ^ 2 ≤ (2 * M ^ 2 / a) * (n : ℝ) * Real.exp t :=
      (mul_le_mul_of_nonneg_left hx2 (sq_nonneg M)).trans_eq (by ring)
    linarith
  calc (1 + M ^ 2 * x ^ 2) * Real.exp (-a * x ^ 2 / n)
      ≤ ((1 + 2 * M ^ 2 / a) * (n : ℝ) * Real.exp t) * Real.exp (-a * x ^ 2 / n) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = (1 + 2 * M ^ 2 / a) * (n : ℝ) * Real.exp (-(a / 2) * x ^ 2 / n) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [t]; ring

private lemma prod_one_add_sq_mul_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {L : ι → (E →ₗ[ℝ] ℝ)}
    {M : ℝ} (hM : ∀ i : ι, ∀ x : E, |L i x| ≤ M * ‖x‖) {c : ℝ} (hc : 0 < c) (x : E)
    {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ s, (1 + (L i x) ^ 2)) * Real.exp (-c * ‖x‖ ^ 2 / n) ≤
      (1 + 2 * M ^ 2 / (c / ((s.card : ℝ) + 1))) ^ s.card * (n : ℝ) ^ s.card *
        Real.exp (-(c / 2) * ‖x‖ ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let a : ℝ := c / ((s.card : ℝ) + 1)
  have hpos_den : 0 < (s.card : ℝ) + 1 := by positivity
  have ha : 0 < a := div_pos hc hpos_den
  have hprod : (∏ i ∈ s, (1 + (L i x) ^ 2)) * Real.exp ((s.card : ℝ) * (-a * ‖x‖ ^ 2 / n)) ≤
      ((1 + 2 * M ^ 2 / a) * (n : ℝ)) ^ s.card *
        Real.exp ((s.card : ℝ) * (-(a / 2) * ‖x‖ ^ 2 / n)) := by
    have hs1 : (s.card : ℝ) * (-a * ‖x‖ ^ 2 / n) = ∑ _i ∈ s, (-a * ‖x‖ ^ 2 / n) := by simp
    have hs2 : (s.card : ℝ) * (-(a / 2) * ‖x‖ ^ 2 / n) = ∑ _i ∈ s, (-(a / 2) * ‖x‖ ^ 2 / n) := by
      simp
    rw [hs1, hs2, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hLi : (L i x) ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hM i x) 2
      rwa [sq_abs, mul_pow] at this
    exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans
      (one_add_sq_mul_exp_le ha M ‖x‖ hn)
  have hexp_rem : -(c - (s.card : ℝ) * a) * ‖x‖ ^ 2 / (n : ℝ) ≤
      -((c / 2) - (s.card : ℝ) * (a / 2)) * ‖x‖ ^ 2 / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hdiff : 0 ≤ c - (s.card : ℝ) * a - ((c / 2) - (s.card : ℝ) * (a / 2)) := by
      have : c - (s.card : ℝ) * a - ((c / 2) - (s.card : ℝ) * (a / 2)) =
          c / (2 * ((s.card : ℝ) + 1)) := by dsimp [a]; field_simp [hpos_den.ne']; ring
      rw [this]; positivity
    nlinarith [sq_nonneg ‖x‖]
  calc (∏ i ∈ s, (1 + (L i x) ^ 2)) * Real.exp (-c * ‖x‖ ^ 2 / n)
      = ((∏ i ∈ s, (1 + (L i x) ^ 2)) * Real.exp ((s.card : ℝ) * (-a * ‖x‖ ^ 2 / n))) *
          Real.exp (-(c - (s.card : ℝ) * a) * ‖x‖ ^ 2 / n) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (((1 + 2 * M ^ 2 / a) * (n : ℝ)) ^ s.card *
          Real.exp ((s.card : ℝ) * (-(a / 2) * ‖x‖ ^ 2 / n))) *
          Real.exp (-((c / 2) - (s.card : ℝ) * (a / 2)) * ‖x‖ ^ 2 / n) :=
        mul_le_mul hprod (Real.exp_le_exp.mpr hexp_rem) (Real.exp_pos _).le (by positivity)
    _ = (1 + 2 * M ^ 2 / a) ^ s.card * (n : ℝ) ^ s.card *
          Real.exp (-(c / 2) * ‖x‖ ^ 2 / n) := by
        rw [mul_pow, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma sum_range_one_add_sq_le {R : ℝ} (hR : 0 ≤ R) :
    (∑ m ∈ Finset.range (⌊R⌋₊ + 1), (1 + (m : ℝ) ^ 2)) ≤ 4 * (1 + R ^ 3) := by
  let S : Finset ℕ := Finset.range (⌊R⌋₊ + 1)
  have hcard : (S.card : ℝ) ≤ R + 1 := by
    simp only [S, card_range, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hR]
  have hR1 : R ≤ 1 + R ^ 3 := by rcases le_or_gt R 1 with h | h <;> nlinarith [sq_nonneg R]
  have hR2 : R ^ 2 ≤ 1 + R ^ 3 := by
    rcases le_or_gt R 1 with h | h <;> nlinarith [sq_nonneg (R - 1)]
  calc ∑ m ∈ S, (1 + (m : ℝ) ^ 2)
      ≤ ∑ _m ∈ S, (1 + R ^ 2) := sum_le_sum fun m hm ↦ by
        have hm_le : (m : ℝ) ≤ R :=
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm) : (m : ℝ) ≤ ⌊R⌋₊).trans
            (Nat.floor_le hR)
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2]
    _ = (S.card : ℝ) * (1 + R ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R + 1) * (1 + R ^ 2) := by gcongr
    _ = 1 + R + R ^ 2 + R ^ 3 := by ring
    _ ≤ 4 * (1 + R ^ 3) := by linarith

section WallSlice

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Summability of the polynomial-Gaussian series on the wall slice
$(k_{j_0} : \mathbb{R}) \le R$. -/
theorem summable_latticeGaussian_coord_le (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (j₀ : Fin r) {ι : Type*} [Fintype ι] (L : ι → (E →ₗ[ℝ] ℝ)) (R : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : {k : Fin r → ℕ // (k j₀ : ℝ) ≤ R} ↦
      (∏ i : ι, (1 + (L i (latticePoint B k.1)) ^ 2)) *
        Real.exp (-c * ‖latticePoint B k.1‖ ^ 2 / n) := by
  obtain ⟨M, _, hM⟩ := exists_linearMap_family_bound L
  let K : ℝ := (1 + 2 * M ^ 2 / (c / (((Finset.univ : Finset ι).card : ℝ) + 1))) ^
    (Finset.univ : Finset ι).card * (n : ℝ) ^ (Finset.univ : Finset ι).card
  have hfull : Summable fun k : Fin r → ℕ ↦ K * Real.exp (-(c / 2) * ‖latticePoint B k‖ ^ 2 / n) :=
    ((summable_latticeGaussian B (half_pos hc) 0 0 hn).mul_left K).congr fun k ↦ by simp
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ prod_one_add_sq_mul_exp_le Finset.univ hM hc (latticePoint B k.1) hn)
    (hfull.comp_injective Subtype.coe_injective)

/-- Uniform wall-slice polynomial-Gaussian moment bound when a basis coordinate functional
$B.\mathrm{coord}\,j_0$ appears among a finite family $L : \iota \to (E \to_{\mathbb{R}}
\mathbb{R})$ and the slice condition $(k_{j_0} : \mathbb{R}) \le R$ holds. -/
theorem exists_upper_tsum_latticeGaussian_coord_le (B : Module.Basis (Fin r) ℝ E) {c : ℝ}
    (hc : 0 < c) (j₀ : Fin r) {ι : Type*} [Fintype ι] (L : ι → (E →ₗ[ℝ] ℝ)) (i₀ : ι)
    (hi₀ : L i₀ = B.coord j₀) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 ≤ R →
      (∑' k : {k : Fin r → ℕ // (k j₀ : ℝ) ≤ R},
        (∏ i : ι, (1 + (L i (latticePoint B k.1)) ^ 2)) *
          Real.exp (-c * ‖latticePoint B k.1‖ ^ 2 / n)) ≤
        C * (1 + R ^ 3) *
          (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / 2 + ((Fintype.card ι - 1 : ℕ) : ℝ)) := by
  classical
  cases r with
  | zero => exact Fin.elim0 j₀
  | succ r' =>
    obtain ⟨κ₁, hκ₁, _, _, hbounds⟩ := exists_coord_sq_bounds_of_basis B
    obtain ⟨M, _, hM⟩ := exists_linearMap_family_bound L
    let s_other : Finset ι := Finset.univ.erase i₀
    have hcard_other : s_other.card = Fintype.card ι - 1 := Finset.card_erase_of_mem (mem_univ i₀)
    let C_fac : ℝ := (1 + 2 * M ^ 2 / (c / ((s_other.card : ℝ) + 1))) ^ s_other.card
    have hC_fac_pos : 0 < C_fac := by
      have : 0 < c / ((s_other.card : ℝ) + 1) := div_pos hc (by positivity)
      positivity
    obtain ⟨D, hD, hD_bound⟩ := exists_upper_tsum_int_gauss_moment (mul_pos (half_pos hc) hκ₁) 0
    refine ⟨4 * C_fac * D ^ r', by positivity, fun n hn R hR ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let S : Finset ℕ := Finset.range (⌊R⌋₊ + 1)
    let g1 : S → ℝ := fun m ↦ 1 + (m.1 : ℝ) ^ 2
    let g2 : (Fin r' → ℕ) → ℝ := fun k' ↦
      ∏ j : Fin r', Real.exp (-((c / 2) * κ₁) * ((k' j : ℝ)) ^ 2 / n)
    let f_inj : {k : Fin (r' + 1) → ℕ // (k j₀ : ℝ) ≤ R} → S × (Fin r' → ℕ) :=
      fun k ↦ (⟨k.1 j₀, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor k.2))⟩, j₀.removeNth k.1)
    have hf_inj : Function.Injective f_inj := by
      intro k₁ k₂ h
      apply Subtype.ext
      have h0 : k₁.1 j₀ = k₂.1 j₀ := Subtype.mk.inj (Prod.mk.inj h).1
      have hrem : j₀.removeNth k₁.1 = j₀.removeNth k₂.1 := (Prod.mk.inj h).2
      ext i
      by_cases hi : i = j₀
      · subst hi; exact h0
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact congr_fun hrem j
    have hpoint : ∀ k : {k : Fin (r' + 1) → ℕ // (k j₀ : ℝ) ≤ R},
        (∏ i : ι, (1 + (L i (latticePoint B k.1)) ^ 2)) *
            Real.exp (-c * ‖latticePoint B k.1‖ ^ 2 / n) ≤
          C_fac * (n : ℝ) ^ s_other.card * (g1 (f_inj k).1 * g2 (f_inj k).2) := by
      intro k
      have hsplit : (∏ i : ι, (1 + (L i (latticePoint B k.1)) ^ 2)) =
          g1 (f_inj k).1 * ∏ i ∈ s_other, (1 + (L i (latticePoint B k.1)) ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ i₀), hi₀, coord_latticePoint]
      have hgauss_rem : Real.exp (-(c / 2) * ‖latticePoint B k.1‖ ^ 2 / n) ≤ g2 (f_inj k).2 := by
        dsimp only [g2, f_inj]
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        have h1 := (hbounds (latticePoint B k.1)).1
        simp_rw [coord_latticePoint] at h1
        have hsub_sum : ∑ j : Fin r', ((j₀.removeNth k.1 j : ℝ)) ^ 2 ≤
            ∑ j : Fin (r' + 1), (k.1 j : ℝ) ^ 2 := by
          rw [Fin.sum_univ_succAbove (fun j : Fin (r' + 1) ↦ (k.1 j : ℝ) ^ 2) j₀]
          have : (0 : ℝ) ≤ (k.1 j₀ : ℝ) ^ 2 := sq_nonneg _
          dsimp [Fin.removeNth]; linarith
        have hsq_all := (mul_le_mul_of_nonneg_left hsub_sum hκ₁.le).trans h1
        calc -(c / 2) * ‖latticePoint B k.1‖ ^ 2 / (n : ℝ)
            ≤ -(c / 2) * (κ₁ * ∑ j : Fin r', ((j₀.removeNth k.1 j : ℝ)) ^ 2) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
          _ = ∑ j : Fin r', -((c / 2) * κ₁) * ((j₀.removeNth k.1 j : ℝ)) ^ 2 / (n : ℝ) := by
              rw [← Finset.sum_div, ← Finset.mul_sum]; ring
      have hstep := prod_one_add_sq_mul_exp_le s_other hM hc (latticePoint B k.1) hn
      rw [hsplit, mul_assoc]
      have hg1_pos : 0 ≤ g1 (f_inj k).1 := add_nonneg zero_le_one (sq_nonneg _)
      calc g1 (f_inj k).1 *
              ((∏ i ∈ s_other, (1 + (L i (latticePoint B k.1)) ^ 2)) *
                Real.exp (-c * ‖latticePoint B k.1‖ ^ 2 / n))
          ≤ g1 (f_inj k).1 *
              (C_fac * (n : ℝ) ^ s_other.card *
                Real.exp (-(c / 2) * ‖latticePoint B k.1‖ ^ 2 / n)) :=
            mul_le_mul_of_nonneg_left hstep hg1_pos
        _ ≤ g1 (f_inj k).1 * (C_fac * (n : ℝ) ^ s_other.card * g2 (f_inj k).2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgauss_rem (by positivity)) hg1_pos
        _ = C_fac * (n : ℝ) ^ s_other.card * (g1 (f_inj k).1 * g2 (f_inj k).2) := by ring
    have hg1_sum : Summable g1 := (hasSum_fintype g1).summable
    have h1d_sum : Summable fun m : ℕ ↦ Real.exp (-((c / 2) * κ₁) * (m : ℝ) ^ 2 / n) :=
      ((summable_int_gauss_moment (mul_pos (half_pos hc) hκ₁) 0 0 hn).comp_injective
        Nat.cast_injective).congr fun _ ↦ by simp
    obtain ⟨hg2_sum, hg2_eq⟩ := summable_pi_prod_of_nonneg
      (g := fun _ : Fin r' ↦ fun m : ℕ ↦ Real.exp (-((c / 2) * κ₁) * (m : ℝ) ^ 2 / n))
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ h1d_sum)
    have hp_nn : ∀ p : S × (Fin r' → ℕ), 0 ≤ g1 p.1 * g2 p.2 :=
      fun p ↦ mul_nonneg (add_nonneg zero_le_one (sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hprod_g12 : Summable fun p : S × (Fin r' → ℕ) ↦ g1 p.1 * g2 p.2 := by
      rw [summable_prod_of_nonneg hp_nn]
      refine ⟨fun m ↦ hg2_sum.mul_left (g1 m), ?_⟩
      simp_rw [tsum_mul_left]
      exact hg1_sum.mul_right _
    have hg1_bound : (∑' m : S, g1 m) ≤ 4 * (1 + R ^ 3) := by
      rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach S (fun m ↦ 1 + (m : ℝ) ^ 2)]
      exact sum_range_one_add_sq_le hR
    have hg2_bound : (∑' k' : Fin r' → ℕ, g2 k') ≤ D ^ r' * (n : ℝ) ^ ((r' : ℝ) / 2) := by
      have h1d_le : (∑' m : ℕ, Real.exp (-((c / 2) * κ₁) * (m : ℝ) ^ 2 / n)) ≤
          D * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h := hD_bound 0 n hn
        simp only [mul_zero, sub_zero, pow_zero, one_mul, Nat.cast_zero, add_zero] at h
        exact (tsum_comp_le_of_inj (i := Nat.cast) Nat.cast_injective
          (fun _ ↦ (Real.exp_pos _).le)
          (by simpa using summable_int_gauss_moment (mul_pos (half_pos hc) hκ₁) 0 0 hn)).trans h
      rw [hg2_eq]
      calc (∏ _j : Fin r', ∑' m : ℕ, Real.exp (-((c / 2) * κ₁) * (m : ℝ) ^ 2 / n))
          ≤ ∏ _j : Fin r', (D * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
              fun _ _ ↦ h1d_le
        _ = D ^ r' * (n : ℝ) ^ ((r' : ℝ) / 2) := by
            rw [Finset.prod_const, Finset.card_fin, mul_pow,
              ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)),
              ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div]
    calc (∑' k : {k : Fin (r' + 1) → ℕ // (k j₀ : ℝ) ≤ R},
            (∏ i : ι, (1 + (L i (latticePoint B k.1)) ^ 2)) *
              Real.exp (-c * ‖latticePoint B k.1‖ ^ 2 / n))
        ≤ ∑' k : {k : Fin (r' + 1) → ℕ // (k j₀ : ℝ) ≤ R},
            C_fac * (n : ℝ) ^ s_other.card * (g1 (f_inj k).1 * g2 (f_inj k).2) :=
          (summable_latticeGaussian_coord_le B hc j₀ L R hn).tsum_le_tsum hpoint
            ((hprod_g12.comp_injective hf_inj).mul_left _)
      _ = C_fac * (n : ℝ) ^ s_other.card *
            ∑' k : {k : Fin (r' + 1) → ℕ // (k j₀ : ℝ) ≤ R}, g1 (f_inj k).1 * g2 (f_inj k).2 :=
          tsum_mul_left
      _ ≤ C_fac * (n : ℝ) ^ s_other.card * ∑' p : S × (Fin r' → ℕ), g1 p.1 * g2 p.2 := by
          gcongr
          exact tsum_comp_le_of_inj hf_inj hp_nn hprod_g12
      _ = C_fac * (n : ℝ) ^ s_other.card *
            ((∑' m : S, g1 m) * ∑' k' : Fin r' → ℕ, g2 k') := by
          rw [hg1_sum.tsum_mul_tsum hg2_sum hprod_g12]
      _ ≤ C_fac * (n : ℝ) ^ s_other.card *
            ((4 * (1 + R ^ 3)) * (D ^ r' * (n : ℝ) ^ ((r' : ℝ) / 2))) := by
          have hg1_nn : 0 ≤ ∑' m : S, g1 m :=
            tsum_nonneg fun _ ↦ add_nonneg zero_le_one (sq_nonneg _)
          gcongr
      _ = (4 * C_fac * D ^ r') * (1 + R ^ 3) *
            (n : ℝ) ^ (((r' + 1 - 1 : ℕ) : ℝ) / 2 + ((Fintype.card ι - 1 : ℕ) : ℝ)) := by
          rw [hcard_other, Nat.add_sub_cancel, Real.rpow_add hn_pos, Real.rpow_natCast]
          ring

end WallSlice

/-! ### 4. Cone Exponential Tail and Polynomial-Exponential Summability -/

section ConeSummability

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma summable_posLattice_exp (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c) :
    Summable fun k : Fin r → ℕ ↦ Real.exp (-c * ‖latticePoint B k‖) := by
  obtain ⟨κ₁, hκ₁, _, _, hbounds⟩ := exists_coord_sq_bounds_of_basis B
  let δ : ℝ := c * Real.sqrt κ₁ / ((r : ℝ) + 1)
  have hδ : 0 < δ := div_pos (mul_pos hc (Real.sqrt_pos.mpr hκ₁)) (by positivity)
  have h1d : Summable fun m : ℕ ↦ Real.exp (-δ) ^ m :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  have hprod := (summable_pi_prod_of_nonneg (g := fun _ : Fin r ↦ fun m : ℕ ↦ Real.exp (-δ) ^ m)
    (fun _ _ ↦ by positivity) (fun _ ↦ h1d)).1
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hprod
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hl1 : ∑ j : Fin r, (k j : ℝ) ≤ ((r : ℝ) + 1) / Real.sqrt κ₁ * ‖latticePoint B k‖ := by
    have hnorm_sq : κ₁ * ∑ j : Fin r, (k j : ℝ) ^ 2 ≤ ‖latticePoint B k‖ ^ 2 := by
      have h1 := (hbounds (latticePoint B k)).1
      simp_rw [coord_latticePoint] at h1
      exact h1
    have heach : ∀ j : Fin r, Real.sqrt κ₁ * (k j : ℝ) ≤ ‖latticePoint B k‖ := fun j ↦ by
      have hj_sq : (Real.sqrt κ₁ * (k j : ℝ)) ^ 2 ≤ ‖latticePoint B k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hκ₁.le]
        have hs : (k j : ℝ) ^ 2 ≤ ∑ i : Fin r, (k i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin r ↦ (k i : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
            (mem_univ j)
        exact (mul_le_mul_of_nonneg_left hs hκ₁.le).trans hnorm_sq
      have ha_nn : 0 ≤ Real.sqrt κ₁ * (k j : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      nlinarith [norm_nonneg (latticePoint B k), sq_nonneg (Real.sqrt κ₁ * (k j : ℝ) -
        ‖latticePoint B k‖)]
    have hsum : Real.sqrt κ₁ * ∑ j : Fin r, (k j : ℝ) ≤ ((r : ℝ) + 1) * ‖latticePoint B k‖ := by
      calc Real.sqrt κ₁ * ∑ j : Fin r, (k j : ℝ)
          = ∑ j : Fin r, Real.sqrt κ₁ * (k j : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _j : Fin r, ‖latticePoint B k‖ := Finset.sum_le_sum fun j _ ↦ heach j
        _ = (r : ℝ) * ‖latticePoint B k‖ := by simp
        _ ≤ ((r : ℝ) + 1) * ‖latticePoint B k‖ := by nlinarith [norm_nonneg (latticePoint B k)]
    rw [div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr hκ₁)]
    exact hsum
  calc -c * ‖latticePoint B k‖
      = -δ * (((r : ℝ) + 1) / Real.sqrt κ₁ * ‖latticePoint B k‖) := by
        dsimp [δ]; field_simp [(Real.sqrt_pos.mpr hκ₁).ne', (by positivity : (0 : ℝ) < r + 1).ne']
    _ ≤ -δ * ∑ j : Fin r, (k j : ℝ) := by nlinarith
    _ = ∑ j : Fin r, (k j : ℝ) * (-δ) := by rw [Finset.mul_sum]; congr 1; ext j; ring

/-- Summability of $\exp(-c \|\lambda_k\|) \prod_{i \in \iota} (1 + |L_i(\lambda_k)|)^p$ over the
positive lattice cone $k \in \mathbb{N}^r$ for every $c > 0$ and $p \in \mathbb{R}$. -/
theorem summable_posLattice_exp_mul_prod (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (p : ℝ) {ι : Type*} [Fintype ι] (L : ι → (E →ₗ[ℝ] ℝ)) :
    Summable fun k : Fin r → ℕ ↦
      Real.exp (-c * ‖latticePoint B k‖) * ∏ i : ι, (1 + |L i (latticePoint B k)|) ^ p := by
  let m : ℕ := ⌈max p 0⌉₊ * Fintype.card ι
  obtain ⟨M, hM1, hM⟩ := exists_linearMap_family_bound L
  have hM_bound : ∀ i : ι, ∀ x : E, 1 + |L i x| ≤ M * (1 + ‖x‖) := fun i x ↦ by
    have := hM i x; nlinarith [norm_nonneg x]
  let a : ℝ := c / 2
  have ha : 0 < a := half_pos hc
  let K : ℝ := M ^ m * (m.factorial : ℝ) / a ^ m * Real.exp a
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) p))
    (fun k ↦ ?_) ((summable_posLattice_exp B ha).mul_left K)
  let x : ℝ := ‖latticePoint B k‖
  have hp_le : p ≤ (⌈max p 0⌉₊ : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hprod_le : (∏ i : ι, (1 + |L i (latticePoint B k)|) ^ p) ≤ (M * (1 + x)) ^ m := by
    calc (∏ i : ι, (1 + |L i (latticePoint B k)|) ^ p)
        ≤ ∏ i : ι, (1 + |L i (latticePoint B k)|) ^ (⌈max p 0⌉₊ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) p) fun i _ ↦
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (L i (latticePoint B k))])
              hp_le
      _ ≤ ∏ _i : ι, (M * (1 + x)) ^ ⌈max p 0⌉₊ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            rw [Real.rpow_natCast]
            exact pow_le_pow_left₀ (by positivity) (hM_bound i (latticePoint B k)) _
      _ = (M * (1 + x)) ^ m := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  have hpoly_exp : (1 + x) ^ m ≤ ((m.factorial : ℝ) / a ^ m * Real.exp a) * Real.exp (a * x) := by
    have hfac := Real.pow_div_factorial_le_exp (a * (1 + x)) (by positivity) m
    have ha_pos : 0 < a ^ m := pow_pos ha m
    have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [mul_pow, div_le_iff₀ hfac_pos] at hfac
    calc (1 + x) ^ m = a ^ m * (1 + x) ^ m / a ^ m := (mul_div_cancel_left₀ _ ha_pos.ne').symm
      _ ≤ (Real.exp (a * (1 + x)) * (m.factorial : ℝ)) / a ^ m :=
          div_le_div_of_nonneg_right hfac ha_pos.le
      _ = ((m.factorial : ℝ) / a ^ m * Real.exp a) * Real.exp (a * x) := by
          rw [show a * (1 + x) = a + a * x by ring, Real.exp_add]; ring
  calc Real.exp (-c * x) * ∏ i : ι, (1 + |L i (latticePoint B k)|) ^ p
      ≤ Real.exp (-c * x) * (M * (1 + x)) ^ m :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = M ^ m * (1 + x) ^ m * Real.exp (-c * x) := by rw [mul_pow]; ring
    _ ≤ M ^ m * (((m.factorial : ℝ) / a ^ m * Real.exp a) * Real.exp (a * x)) *
          Real.exp (-c * x) := by gcongr
    _ = K * (Real.exp (a * x) * Real.exp (-c * x)) := by dsimp [K]; ring
    _ = K * Real.exp (-a * x) := by rw [← Real.exp_add]; congr 2; dsimp [a]; ring

/-- Summability of the shifted Gaussian series $\exp(-c \|\lambda_k - y\|^2 / n)$ over
$k \in \mathbb{N}^r$ for $c > 0$, $y \in E$, and $n \ge 1$. -/
theorem summable_posLattice_exp_neg_sq (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (y : E) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : Fin r → ℕ ↦ Real.exp (-c * ‖latticePoint B k - y‖ ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (summable_latticeGaussian B hc 0 ((n : ℝ)⁻¹ • y) hn).congr fun k ↦ ?_
  simp [smul_smul, mul_inv_cancel₀ hn_pos.ne']

/-- Summability of the cone exponential tail $\sum_{\|\lambda_k\| > R} \exp(-c \|\lambda_k\|)$. -/
theorem summable_posLattice_exp_tail (B : Module.Basis (Fin r) ℝ E) {c : ℝ} (hc : 0 < c)
    (R : ℝ) :
    Summable fun k : {k : Fin r → ℕ // R < ‖latticePoint B k‖} ↦
      Real.exp (-c * ‖latticePoint B k.1‖) :=
  (tsum_exp_tail_le hc.le R (summable_posLattice_exp B (half_pos hc))).1

/-- Uniform exponential tail bound $\sum_{\|\lambda_k\| > R} \exp(-c \|\lambda_k\|) \le
C \exp(-(c/2) R)$ over the positive lattice cone for all $R \ge 0$. -/
theorem exists_upper_tsum_posLattice_exp_tail (B : Module.Basis (Fin r) ℝ E) {c : ℝ}
    (hc : 0 < c) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R →
      (∑' k : {k : Fin r → ℕ // R < ‖latticePoint B k‖},
        Real.exp (-c * ‖latticePoint B k.1‖)) ≤
        C * Real.exp (-(c / 2) * R) := by
  have hsum := summable_posLattice_exp B (half_pos hc)
  have hpos : 0 < ∑' k : Fin r → ℕ, Real.exp (-(c / 2) * ‖latticePoint B k‖) := by
    have h0 : (1 : ℝ) ≤ ∑ k ∈ ({0} : Finset (Fin r → ℕ)),
        Real.exp (-(c / 2) * ‖latticePoint B k‖) := by simp
    exact lt_of_lt_of_le zero_lt_one (h0.trans (hsum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le))
  exact ⟨_, hpos, fun R _ ↦ (tsum_exp_tail_le hc.le R hsum).2⟩

end ConeSummability

/-! ### 5. Sharpness Counterexample Outside `posCone` and `[Nontrivial]` Witnesses -/

section Witnesses

/-- In dimension $1$, the negative basis vector $-b_0$ lies outside `posCone B`. -/
theorem neg_basis_not_mem_posCone :
    let B := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis;
    -B 0 ∉ posCone B := by
  intro B h
  have h0 := h 0
  simp [Module.Basis.coord_apply] at h0
  linarith

/-- For $x_0 = -b_0 \notin \mathrm{posCone}\,B$ on `EuclideanSpace ℝ (Fin 1)` and $\gamma = 1/4$,
the window `gaussianLatticeWindow B (-B 0) (1 / 4) n` is empty for every $n \ge 16$ (indeed for all
$n \ge 2$). -/
theorem gaussianLatticeWindow_eq_empty_of_neg_basis {n : ℕ} (hn : 16 ≤ n) :
    let B := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis;
    gaussianLatticeWindow B (-B 0) (1 / 4) n = ∅ := by
  intro B
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_gaussianLatticeWindow_iff] at hk
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hnorm_ge : (n : ℝ) ≤ ‖latticePoint B k - (n : ℝ) • (-B 0)‖ := by
    have hcoord : (k 0 : ℝ) + (n : ℝ) =
        B.coord 0 (latticePoint B k - (n : ℝ) • (-B 0)) := by
      rw [coord_latticePoint_sub_smul, map_neg, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same]
      ring
    have hnorm_sq := EuclideanSpace.norm_sq_eq (latticePoint B k - (n : ℝ) • (-B 0))
    rw [Fin.sum_univ_one] at hnorm_sq
    have hval : (latticePoint B k - (n : ℝ) • (-B 0)).ofLp 0 =
        B.coord 0 (latticePoint B k - (n : ℝ) • (-B 0)) := by
      simp [B, Module.Basis.coord_apply]
    rw [hval, ← hcoord, Real.norm_eq_abs, sq_abs] at hnorm_sq
    have hsq : (n : ℝ) ^ 2 ≤ ‖latticePoint B k - (n : ℝ) • (-B 0)‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [Nat.cast_nonneg (α := ℝ) (k 0)]
    nlinarith [norm_nonneg (latticePoint B k - (n : ℝ) • (-B 0))]
  have hrpow_lt : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) < (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  linarith

/-- Sharpness of `x₀ ∈ posCone B` in `exists_bounds_latticeGaussianSum`: at $x_0 = -b_0 \notin
\mathrm{posCone}\,B$, $\gamma = 1/4$, $c = 1$, $\beta = 0$, no positive lower bound of order
$n^{1/2}$ holds eventually. -/
theorem not_exists_lower_bound_latticeGaussianSum :
    let B := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis;
    ¬ ∃ C₁ > 0, ∀ᶠ n : ℕ in atTop,
      C₁ * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
        ∑ k ∈ gaussianLatticeWindow B (-B 0) (1 / 4) n,
          Real.exp (-‖latticePoint B k - (n : ℝ) • (-B 0)‖ ^ 2 / n) := by
  intro B ⟨C₁, hC₁, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let n : ℕ := max 16 N₀
  have hle := hN₀ n (le_max_right 16 N₀)
  rw [gaussianLatticeWindow_eq_empty_of_neg_basis (le_max_left 16 N₀), Finset.sum_empty] at hle
  have hpos : 0 < C₁ * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    mul_pos hC₁ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)
  linarith

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` that
$b_0 + b_1 \in \mathrm{posCone}\,B$. -/
theorem witness_mem_posCone_finTwo :
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis;
    B 0 + B 1 ∈ posCone B := by
  intro B j
  fin_cases j <;>
    simp [map_add, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` that
$-b_0 \notin \mathrm{posCone}\,B$. -/
theorem witness_not_mem_posCone_finTwo :
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis;
    -B 0 ∉ posCone B := by
  intro B h
  have h0 := h 0
  simp [Module.Basis.coord_apply] at h0
  linarith

end Witnesses

end Asymptotics
