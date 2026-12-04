module

public import PaperLib.Analysis.Quaternion.SliceRegular.CoefficientBounds

/-!
# Slice Starlike, Slice Convex, and Slice Close-to-Convex Functions

Quaternionic slice-normalized, slice-starlike, and slice-close-to-convex functions on the open
unit ball $B_{\mathbb{H}}(0, 1)$, together with the Xu--Ren coefficient bounds and sharpness
witnesses given by the slice Koebe and shifted slice geometric families, proved under standard
Lean axioms.

## Main declarations

- `Quaternion.IsSliceNormalized`, `Quaternion.IsSliceStarlike`,
  `Quaternion.IsSliceCloseToConvex`: canonical definitions on $B_{\mathbb{H}}(0, 1)$ with
  definitional unfolding and basic structural API.
- `Quaternion.IsSliceStarlike.norm_sliceTaylorCoeff_le`:
  Xu--Ren coefficient bound $\|p_k(f)\| \le k$ for slice-starlike functions ($k \ge 1$).
- `Quaternion.norm_sliceTaylorCoeff_le_one_of_isSliceStarlike_id_mul_sliceDeriv`:
  coefficient bound $\|p_k(f)\| \le 1$ when $q \mapsto q \partial_c f(q)$ is slice starlike
  ($k \ge 1$).
- `Quaternion.IsSliceCloseToConvex.norm_sliceTaylorCoeff_le`:
  Xu--Ren coefficient bound $\|p_k(f)\| \le k$ for slice-close-to-convex functions ($k \ge 1$).
- `Quaternion.isSliceStarlike_sliceKoebe`, `Quaternion.isSliceCloseToConvex_sliceKoebe`,
  `Quaternion.id_mul_sliceDeriv_id_mul_sliceGeometric`,
  `Quaternion.isSliceStarlike_id_mul_sliceDeriv_id_mul_sliceGeometric`:
  extremal and sharpness witnesses on the unit sphere $\|u\| = 1$.
-/

public section

open Filter Topology Metric Set PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

private lemma isSliceDomain_ball_zero {R : ℝ} (hR : 0 < R) : IsSliceDomain (ball (0 : ℍ) R) := by
  simpa using isSliceDomain_ball_coe_real (c := 0) hR

private lemma isAxiallySymmetric_ball_zero (R : ℝ) : IsAxiallySymmetric (ball (0 : ℍ) R) := by
  simpa using isAxiallySymmetric_ball_coe_real 0 R

private lemma sum_two_mul_add_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) * ((j : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-! ### 1. Slice-normalized, slice-starlike, and slice-close-to-convex classes -/

section Definitions

/-- A function $f : \mathbb{H} \to \mathbb{H}$ is *slice normalized* on $B_{\mathbb{H}}(0, 1)$
if it is left slice regular on $B_{\mathbb{H}}(0, 1)$, satisfies $f(0) = 0$ and
$\partial_c f(0) = 1$, and has no zeros on $B_{\mathbb{H}}(0, 1) \setminus \{0\}$. -/
def IsSliceNormalized (f : ℍ → ℍ) : Prop :=
  IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
    ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → f q ≠ 0

/-- Definitional unfolding of `Quaternion.IsSliceNormalized`. -/
theorem isSliceNormalized_def (f : ℍ → ℍ) :
    IsSliceNormalized f =
      (IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
        ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → f q ≠ 0) := by rfl

/-- Characterization of `Quaternion.IsSliceNormalized`. -/
theorem isSliceNormalized_iff {f : ℍ → ℍ} :
    IsSliceNormalized f ↔
      IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
        ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → f q ≠ 0 := by rfl

/-- A slice-normalized function is left slice regular on $B_{\mathbb{H}}(0, 1)$. -/
theorem IsSliceNormalized.isLeftSliceRegularOn {f : ℍ → ℍ} (hf : IsSliceNormalized f) :
    IsLeftSliceRegularOn f (ball (0 : ℍ) 1) := by exact hf.1

/-- A slice-normalized function vanishes at $0$. -/
theorem IsSliceNormalized.apply_zero {f : ℍ → ℍ} (hf : IsSliceNormalized f) : f 0 = 0 := by
  exact hf.2.1

/-- A slice-normalized function has unit slice derivative at $0$. -/
theorem IsSliceNormalized.sliceDeriv_zero {f : ℍ → ℍ} (hf : IsSliceNormalized f) :
    sliceDeriv f 0 = 1 := by exact hf.2.2.1

/-- A slice-normalized function has no zeros on $B_{\mathbb{H}}(0, 1) \setminus \{0\}$. -/
theorem IsSliceNormalized.ne_zero {f : ℍ → ℍ} (hf : IsSliceNormalized f) {q : ℍ}
    (hq : q ∈ ball (0 : ℍ) 1) (hq0 : q ≠ 0) : f q ≠ 0 := by exact hf.2.2.2 q hq hq0

/-- The $0$-th Maclaurin coefficient of a slice-normalized function is $0$. -/
theorem IsSliceNormalized.sliceTaylorCoeff_zero {f : ℍ → ℍ} (hf : IsSliceNormalized f) :
    sliceTaylorCoeff f 0 = 0 := by
  rw [Quaternion.sliceTaylorCoeff_zero, hf.apply_zero]

/-- The $1$-st Maclaurin coefficient of a slice-normalized function is $1$. -/
theorem IsSliceNormalized.sliceTaylorCoeff_one {f : ℍ → ℍ} (hf : IsSliceNormalized f) :
    sliceTaylorCoeff f 1 = 1 := by
  rw [Quaternion.sliceTaylorCoeff_one, hf.sliceDeriv_zero]

/-- A function $f : \mathbb{H} \to \mathbb{H}$ is *slice starlike* on $B_{\mathbb{H}}(0, 1)$ if it
is slice normalized and satisfies $\mathrm{Re}(f(q)^{-1} (q \partial_c f(q))) > 0$ for all
$q \in B_{\mathbb{H}}(0, 1) \setminus \{0\}$. -/
def IsSliceStarlike (f : ℍ → ℍ) : Prop :=
  IsSliceNormalized f ∧
    ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((f q)⁻¹ * (q * sliceDeriv f q)).re

/-- Definitional unfolding of `Quaternion.IsSliceStarlike`. -/
theorem isSliceStarlike_def (f : ℍ → ℍ) :
    IsSliceStarlike f =
      (IsSliceNormalized f ∧
        ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((f q)⁻¹ * (q * sliceDeriv f q)).re) := by rfl

/-- Characterization of `Quaternion.IsSliceStarlike`. -/
theorem isSliceStarlike_iff {f : ℍ → ℍ} :
    IsSliceStarlike f ↔
      IsSliceNormalized f ∧
        ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((f q)⁻¹ * (q * sliceDeriv f q)).re := by rfl

/-- Every slice-starlike function is slice normalized. -/
theorem IsSliceStarlike.isSliceNormalized {f : ℍ → ℍ} (hf : IsSliceStarlike f) :
    IsSliceNormalized f := by exact hf.1

/-- Positivity of $\mathrm{Re}(f(q)^{-1} (q \partial_c f(q)))$ for slice-starlike $f$. -/
theorem IsSliceStarlike.re_inv_mul_id_mul_sliceDeriv_pos {f : ℍ → ℍ} (hf : IsSliceStarlike f)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) (hq0 : q ≠ 0) :
    0 < ((f q)⁻¹ * (q * sliceDeriv f q)).re := by exact hf.2 q hq hq0

/-- A function $f : \mathbb{H} \to \mathbb{H}$ is *slice close-to-convex* on
$B_{\mathbb{H}}(0, 1)$ if it is left slice regular on $B_{\mathbb{H}}(0, 1)$ with $f(0) = 0$,
$\partial_c f(0) = 1$, and there exists a slice-starlike function $h$ such that
$\mathrm{Re}(h(q)^{-1} (q \partial_c f(q))) > 0$ on $B_{\mathbb{H}}(0, 1) \setminus \{0\}$. -/
def IsSliceCloseToConvex (f : ℍ → ℍ) : Prop :=
  IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
    ∃ h : ℍ → ℍ, IsSliceStarlike h ∧
      ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((h q)⁻¹ * (q * sliceDeriv f q)).re

/-- Definitional unfolding of `Quaternion.IsSliceCloseToConvex`. -/
theorem isSliceCloseToConvex_def (f : ℍ → ℍ) :
    IsSliceCloseToConvex f =
      (IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
        ∃ h : ℍ → ℍ, IsSliceStarlike h ∧
          ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((h q)⁻¹ * (q * sliceDeriv f q)).re) := by rfl

/-- Characterization of `Quaternion.IsSliceCloseToConvex`. -/
theorem isSliceCloseToConvex_iff {f : ℍ → ℍ} :
    IsSliceCloseToConvex f ↔
      IsLeftSliceRegularOn f (ball (0 : ℍ) 1) ∧ f 0 = 0 ∧ sliceDeriv f 0 = 1 ∧
        ∃ h : ℍ → ℍ, IsSliceStarlike h ∧
          ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((h q)⁻¹ * (q * sliceDeriv f q)).re := by rfl

/-- Every slice-starlike function is slice close-to-convex (with itself as reference). -/
theorem IsSliceStarlike.isSliceCloseToConvex {f : ℍ → ℍ} (hf : IsSliceStarlike f) :
    IsSliceCloseToConvex f := by
  exact ⟨hf.1.isLeftSliceRegularOn, hf.1.apply_zero, hf.1.sliceDeriv_zero, f, hf, hf.2⟩

/-- The identity map $q \mapsto q$ is slice starlike on $B_{\mathbb{H}}(0, 1)$. -/
theorem isSliceStarlike_id : IsSliceStarlike (fun q : ℍ ↦ q) := by
  refine ⟨⟨isLeftSliceRegularOn_id _, rfl, sliceDeriv_id 0, fun _ _ hq0 ↦ hq0⟩,
    fun q _ hq0 ↦ ?_⟩
  rw [sliceDeriv_id, mul_one, inv_mul_cancel₀ hq0, re_one]
  exact zero_lt_one

end Definitions

/-! ### 2. Xu--Ren coefficient bounds -/

section CoefficientBounds

private lemma factor_id_of_isSliceNormalized {h : ℍ → ℍ} (hh : IsSliceNormalized h) :
    ∃ g : ℍ → ℍ,
      IsLeftSliceRegularOn g (ball (0 : ℍ) 1) ∧
      g 0 = 1 ∧
      (∀ k : ℕ, sliceTaylorCoeff g k = sliceTaylorCoeff h (k + 1)) ∧
      (∀ q ∈ ball (0 : ℍ) 1, q * g q = h q) ∧
      (∀ q ∈ ball (0 : ℍ) 1, g q ≠ 0) := by
  have hconv : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ ‖sliceTaylorCoeff h (k + 1)‖ * r ^ k) := by
    intro r hr0 hr1
    set s : ℝ := (r + 1) / 2 with hs
    have hs0 : 0 < s := by linarith [hs]
    have hs1 : s < 1 := by linarith [hs]
    have hrs : r ≤ s := by linarith [hs]
    have hsum_s : Summable (fun k : ℕ ↦ ‖sliceTaylorCoeff h (k + 1)‖ * s ^ k) := by
      have hshift := ((summable_nat_add_iff 1).mpr
        (summable_norm_sliceTaylorCoeff_mul_pow zero_lt_one hh.isLeftSliceRegularOn
          hs0.le hs1)).mul_left s⁻¹
      refine hshift.congr fun k ↦ ?_
      rw [pow_succ]
      field_simp [hs0.ne']
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrs k) (norm_nonneg _)) hsum_s
  set g : ℍ → ℍ := fun q ↦ ∑' k : ℕ, q ^ k * sliceTaylorCoeff h (k + 1)
  have hg_reg : IsLeftSliceRegularOn g (ball (0 : ℍ) 1) :=
    isLeftSliceRegularOn_tsum_pow_mul_const hconv
  have hg_coeff : ∀ k : ℕ, sliceTaylorCoeff g k = sliceTaylorCoeff h (k + 1) :=
    sliceTaylorCoeff_tsum_pow_mul_const zero_lt_one hconv
  have hg0 : g 0 = 1 := by
    rw [← sliceTaylorCoeff_zero g, hg_coeff 0, hh.sliceTaylorCoeff_one]
  have hqg : EqOn (fun q : ℍ ↦ q * g q) h (ball (0 : ℍ) 1) := by
    refine eqOn_of_sliceTaylorCoeff_eq zero_lt_one (IsLeftSliceRegularOn.id_mul hg_reg)
      hh.isLeftSliceRegularOn fun k ↦ ?_
    cases k with
    | zero => rw [sliceTaylorCoeff_mul_id_zero, hh.sliceTaylorCoeff_zero]
    | succ k =>
      rw [sliceTaylorCoeff_mul_id_succ isOpen_ball (mem_ball_self zero_lt_one) hg_reg k,
        hg_coeff k]
  have hg_ne : ∀ q ∈ ball (0 : ℍ) 1, g q ≠ 0 := by
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0, hg0]; exact one_ne_zero
    · exact right_ne_zero_of_mul (hqg hq ▸ hh.ne_zero hq hq0)
  exact ⟨g, hg_reg, hg0, hg_coeff, fun q hq ↦ hqg hq, hg_ne⟩

private lemma exists_caratheodory_recurrence {h f : ℍ → ℍ} (hh : IsSliceNormalized h)
    (hf_reg : IsLeftSliceRegularOn f (ball (0 : ℍ) 1)) (hf1 : sliceDeriv f 0 = 1)
    (hpos : ∀ q ∈ ball (0 : ℍ) 1, q ≠ 0 → 0 < ((h q)⁻¹ * (q * sliceDeriv f q)).re) :
    ∃ p : ℍ → ℍ,
      sliceTaylorCoeff p 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖sliceTaylorCoeff p k‖ ≤ 2) ∧
      ∀ n : ℕ, ((n : ℝ) + 1) • sliceTaylorCoeff f (n + 1) =
        ∑ j ∈ Finset.range (n + 1), sliceTaylorCoeff h (j + 1) * sliceTaylorCoeff p (n - j) := by
  obtain ⟨g, hg_reg, hg0, hg_coeff, hqg, hg_ne⟩ := factor_id_of_isSliceNormalized hh
  have hdom := isSliceDomain_ball_zero zero_lt_one
  have hsym := isAxiallySymmetric_ball_zero 1
  set p : ℍ → ℍ := sliceMul (sliceInv g) (sliceDeriv f)
  have hp_reg : IsLeftSliceRegularOn p (ball (0 : ℍ) 1) :=
    IsLeftSliceRegularOn.sliceMul hdom hsym (IsLeftSliceRegularOn.sliceInv hdom hsym hg_reg hg_ne)
      (IsLeftSliceRegularOn.sliceDeriv isOpen_ball hf_reg)
  have hp0 : p 0 = 1 := by
    change sliceMul (sliceInv g) (sliceDeriv f) ((0 : ℝ) : ℍ) = 1
    rw [sliceMul_coe_real, sliceInv_coe_real, coe_zero, hg0, hf1, inv_one, mul_one]
  have hp_re : ∀ q ∈ ball (0 : ℍ) 1, 0 ≤ (p q).re := by
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0, hp0, re_one]; exact zero_le_one
    · have hgs : sliceSymmetrize g q ≠ 0 :=
        sliceSymmetrize_ne_zero hdom hsym hg_reg hq fun r hr ↦ hg_ne r (hsym hq hr)
      have hprod : regularConj g q * g (sliceQuotientMap g q) = sliceSymmetrize g q := by
        simpa [sliceMul_def, sliceQuotientMap_def] using
          sliceMul_regularConj_comm hdom hsym hg_reg hq
      have hgc : regularConj g q ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hgs)
      set w : ℍ := sliceQuotientMap g q
      have hw_sph : w ∈ sAxialSphere q := sliceQuotientMap_mem_sAxialSphere hgc
      have hw_ball : w ∈ ball (0 : ℍ) 1 := hsym hq hw_sph
      have hw_ne : w ≠ 0 :=
        norm_ne_zero_iff.mp ((mem_sAxialSphere_iff.mp hw_sph).2 ▸ norm_ne_zero_iff.mpr hq0)
      have hpq : p q = (h w)⁻¹ * (w * sliceDeriv f w) := by
        dsimp only [p]
        rw [sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap hdom hsym hg_reg (sliceDeriv f)
          hq hgs, ← hqg w hw_ball, mul_inv_rev, mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ hw_ne,
          one_mul]
      rw [hpq]
      exact (hpos w hw_ball hw_ne).le
  have hpk : ∀ k : ℕ, 1 ≤ k → ‖sliceTaylorCoeff p k‖ ≤ 2 := fun k hk ↦ by
    have hb := norm_sliceTaylorCoeff_le_two_mul_re_zero hp_reg hp_re hk
    rwa [hp0, re_one, mul_one] at hb
  have hgp : EqOn (sliceMul g p) (sliceDeriv f) (ball (0 : ℍ) 1) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
      (IsLeftSliceRegularOn.sliceMul hdom hsym hg_reg hp_reg)
      (IsLeftSliceRegularOn.sliceDeriv isOpen_ball hf_reg) fun t ht ↦ ?_
    change sliceMul g (sliceMul (sliceInv g) (sliceDeriv f)) (t : ℍ) = sliceDeriv f (t : ℍ)
    rw [sliceMul_coe_real, sliceMul_coe_real, sliceInv_coe_real, ← mul_assoc,
      mul_inv_cancel₀ (hg_ne _ ht), one_mul]
  refine ⟨p, by rw [sliceTaylorCoeff_zero, hp0], hpk, fun n ↦ ?_⟩
  have hcoeff := sliceTaylorCoeff_congr zero_lt_one hgp n
  rw [sliceTaylorCoeff_sliceMul zero_lt_one hg_reg hp_reg n, sliceTaylorCoeff_sliceDeriv,
    coe_mul_eq_smul] at hcoeff
  rw [← hcoeff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hg_coeff j]

/-- **Xu--Ren coefficient bound for slice-starlike functions**: if $f$ is slice starlike on
$B_{\mathbb{H}}(0, 1)$, then $\|p_k(f)\| \le k$ for every $k \ge 1$. -/
theorem IsSliceStarlike.norm_sliceTaylorCoeff_le {f : ℍ → ℍ} (hf : IsSliceStarlike f)
    (k : ℕ) (hk : 1 ≤ k) : ‖sliceTaylorCoeff f k‖ ≤ k := by
  obtain ⟨p, hp0, hpk, hrec⟩ := exists_caratheodory_recurrence hf.isSliceNormalized
    hf.isSliceNormalized.isLeftSliceRegularOn hf.isSliceNormalized.sliceDeriv_zero hf.2
  have hmain : ∀ m : ℕ, ‖sliceTaylorCoeff f (m + 1)‖ ≤ (m : ℝ) + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        rw [Nat.zero_add, hf.isSliceNormalized.sliceTaylorCoeff_one, norm_one]
        simp
      | succ n =>
        have hstep := hrec (n + 1)
        rw [Finset.sum_range_succ, Nat.sub_self, hp0, mul_one] at hstep
        have hdiff : (((n + 1 : ℕ) : ℝ)) • sliceTaylorCoeff f (n + 2) =
            ∑ j ∈ Finset.range (n + 1),
              sliceTaylorCoeff f (j + 1) * sliceTaylorCoeff p (n + 1 - j) := by
          have h1 : (((n + 1 : ℕ) : ℝ) + 1) • sliceTaylorCoeff f (n + 2) =
              (((n + 1 : ℕ) : ℝ)) • sliceTaylorCoeff f (n + 2) + sliceTaylorCoeff f (n + 2) := by
            rw [add_smul, one_smul]
          exact add_right_cancel (h1.symm.trans (by simpa [Nat.cast_add, Nat.cast_one] using hstep))
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hnorm : ((n + 1 : ℕ) : ℝ) * ‖sliceTaylorCoeff f (n + 2)‖ ≤
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) := by
          calc ((n + 1 : ℕ) : ℝ) * ‖sliceTaylorCoeff f (n + 2)‖
              = ‖(((n + 1 : ℕ) : ℝ)) • sliceTaylorCoeff f (n + 2)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hpos.le]
            _ = ‖∑ j ∈ Finset.range (n + 1),
                  sliceTaylorCoeff f (j + 1) * sliceTaylorCoeff p (n + 1 - j)‖ := by rw [hdiff]
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  ‖sliceTaylorCoeff f (j + 1) * sliceTaylorCoeff p (n + 1 - j)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (n + 1), (2 : ℝ) * ((j : ℝ) + 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjm : j < n + 1 := Finset.mem_range.mp hj
                rw [norm_mul, mul_comm (2 : ℝ)]
                exact mul_le_mul (ih j hjm) (hpk (n + 1 - j) (Nat.sub_pos_of_lt hjm))
                  (norm_nonneg _) (by positivity)
            _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) := sum_two_mul_add_one (n + 1)
        exact le_of_mul_le_mul_left hnorm hpos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  simpa [Nat.cast_add, Nat.cast_one] using hmain m

/-- **Xu--Ren coefficient bound for slice-convex functions**: if $f$ is left slice regular on
$B_{\mathbb{H}}(0, 1)$ and $q \mapsto q \partial_c f(q)$ is slice starlike, then
$\|p_k(f)\| \le 1$ for every $k \ge 1$. -/
theorem norm_sliceTaylorCoeff_le_one_of_isSliceStarlike_id_mul_sliceDeriv {f : ℍ → ℍ}
    (hreg : IsLeftSliceRegularOn f (ball (0 : ℍ) 1))
    (hstar : IsSliceStarlike (fun q ↦ q * sliceDeriv f q)) (k : ℕ) (hk : 1 ≤ k) :
    ‖sliceTaylorCoeff f k‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hcoeff : sliceTaylorCoeff (fun q : ℍ ↦ q * sliceDeriv f q) (n + 1) =
      ((n : ℝ) + 1) • sliceTaylorCoeff f (n + 1) := by
    rw [sliceTaylorCoeff_mul_id_succ isOpen_ball (mem_ball_self zero_lt_one)
      (IsLeftSliceRegularOn.sliceDeriv isOpen_ball hreg) n,
      sliceTaylorCoeff_sliceDeriv, coe_mul_eq_smul]
  have hbound := hstar.norm_sliceTaylorCoeff_le (n + 1) hk
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hcoeff, norm_smul, Real.norm_of_nonneg hpos.le, Nat.cast_add, Nat.cast_one] at hbound
  exact le_of_mul_le_mul_left (by simpa [mul_one] using hbound) hpos

/-- **Xu--Ren coefficient bound for slice-close-to-convex functions**: if $f$ is slice
close-to-convex on $B_{\mathbb{H}}(0, 1)$, then $\|p_k(f)\| \le k$ for every $k \ge 1$. -/
theorem IsSliceCloseToConvex.norm_sliceTaylorCoeff_le {f : ℍ → ℍ} (hf : IsSliceCloseToConvex f)
    (k : ℕ) (hk : 1 ≤ k) : ‖sliceTaylorCoeff f k‖ ≤ k := by
  obtain ⟨hf_reg, _, hf1, h, hh_star, hpos⟩ := hf
  obtain ⟨p, hp0, hpk, hrec⟩ := exists_caratheodory_recurrence hh_star.isSliceNormalized hf_reg hf1
    hpos
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hstep := hrec n
  rw [Finset.sum_range_succ, Nat.sub_self, hp0, mul_one] at hstep
  have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm : ((n : ℝ) + 1) * ‖sliceTaylorCoeff f (n + 1)‖ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
    calc ((n : ℝ) + 1) * ‖sliceTaylorCoeff f (n + 1)‖
        = ‖((n : ℝ) + 1) • sliceTaylorCoeff f (n + 1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos_n.le]
      _ = ‖(∑ j ∈ Finset.range n,
              sliceTaylorCoeff h (j + 1) * sliceTaylorCoeff p (n - j)) +
            sliceTaylorCoeff h (n + 1)‖ := by rw [hstep]
      _ ≤ ‖∑ j ∈ Finset.range n,
            sliceTaylorCoeff h (j + 1) * sliceTaylorCoeff p (n - j)‖ +
          ‖sliceTaylorCoeff h (n + 1)‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.range n,
            ‖sliceTaylorCoeff h (j + 1) * sliceTaylorCoeff p (n - j)‖) +
          ((n : ℝ) + 1) := by
          refine add_le_add (norm_sum_le _ _) ?_
          simpa [Nat.cast_add, Nat.cast_one] using
            hh_star.norm_sliceTaylorCoeff_le (n + 1) (Nat.succ_pos n)
      _ ≤ (∑ j ∈ Finset.range n, (2 : ℝ) * ((j : ℝ) + 1)) + ((n : ℝ) + 1) := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) le_rfl
          have hjn : j < n := Finset.mem_range.mp hj
          rw [norm_mul, mul_comm (2 : ℝ)]
          exact mul_le_mul
            (by simpa [Nat.cast_add, Nat.cast_one] using
              hh_star.norm_sliceTaylorCoeff_le (j + 1) (Nat.succ_pos j))
            (hpk (n - j) (Nat.sub_pos_of_lt hjn)) (norm_nonneg _) (by positivity)
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by rw [sum_two_mul_add_one n]; ring
  simpa [Nat.cast_add, Nat.cast_one] using le_of_mul_le_mul_left hnorm hpos_n

end CoefficientBounds

/-! ### 3. Extremal and sharpness witnesses -/

section ExtremalWitnesses

private lemma re_inv_one_sub_mul_one_add_pos {z : ℍ} (hz : ‖z‖ < 1) :
    0 < ((1 - z)⁻¹ * (1 + z)).re := by
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by
    have : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hre : ((1 - z)⁻¹ * (1 + z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [inv_def, smul_mul_assoc, re_smul, smul_eq_mul, inv_mul_eq_div,
      normSq_eq_norm_mul_self, ← sq]
    congr 1
    rw [show ‖z‖ ^ 2 = normSq z by rw [normSq_eq_norm_mul_self, sq], normSq_def']
    simp only [re_mul, re_star, re_sub, re_add, re_one, imI_star, imI_sub, imI_add, imI_one,
      imJ_star, imJ_sub, imJ_add, imJ_one, imK_star, imK_sub, imK_add, imK_one]
    ring
  rw [hre]
  exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr h1z))

private lemma sliceTaylorCoeff_one_add_mul_const (u : ℍ) (k : ℕ) :
    sliceTaylorCoeff (fun p : ℍ ↦ 1 + p * u) k =
      if k = 0 then 1 else if k = 1 then u else 0 := by
  have hadd := sliceTaylorCoeff_add isOpen_ball (mem_ball_self zero_lt_one)
    (isLeftSliceRegularOn_const 1 _) ((isLeftSliceRegularOn_id _).mul_const u) k
  rw [hadd, sliceTaylorCoeff_const,
    sliceTaylorCoeff_mul_const isOpen_ball (mem_ball_self zero_lt_one)
      (isLeftSliceRegularOn_id _) u k, sliceTaylorCoeff_id]
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ k => simp

/-- For every unit quaternion $u$ ($\|u\| = 1$), the slice Koebe function
`Quaternion.sliceKoebe u` is slice starlike on $B_{\mathbb{H}}(0, 1)$, witnessing sharpness of
`Quaternion.IsSliceStarlike.norm_sliceTaylorCoeff_le` at every order $k \ge 1$. -/
theorem isSliceStarlike_sliceKoebe {u : ℍ} (hu : ‖u‖ = 1) : IsSliceStarlike (sliceKoebe u) := by
  have hu_le : ‖u‖ ≤ 1 := hu.le
  have hdom := isSliceDomain_ball_zero zero_lt_one
  have hsym := isAxiallySymmetric_ball_zero 1
  set ℓ : ℍ → ℍ := fun p ↦ 1 - p * u
  have hℓ_reg : IsLeftSliceRegularOn ℓ (ball (0 : ℍ) 1) :=
    (isLeftSliceRegularOn_const 1 _).sub ((isLeftSliceRegularOn_id _).mul_const u)
  have hℓ_ne : ∀ q ∈ ball (0 : ℍ) 1, ℓ q ≠ 0 := by
    intro q hq h0
    have h1 : ‖q * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, hu, mul_one] at h1
    linarith [mem_ball_zero_iff.mp hq]
  have hgeo_reg : IsLeftSliceRegularOn (sliceGeometric u) (ball (0 : ℍ) 1) :=
    isLeftSliceRegularOn_sliceGeometric hu_le
  set g : ℍ → ℍ := sliceMul (sliceGeometric u) (sliceGeometric u)
  have hg_reg : IsLeftSliceRegularOn g (ball (0 : ℍ) 1) :=
    IsLeftSliceRegularOn.sliceMul hdom hsym hgeo_reg hgeo_reg
  have hinv_one : EqOn (sliceMul g (sliceMul ℓ ℓ)) (fun _ ↦ 1) (ball (0 : ℍ) 1) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
      (IsLeftSliceRegularOn.sliceMul hdom hsym hg_reg
        (IsLeftSliceRegularOn.sliceMul hdom hsym hℓ_reg hℓ_reg))
      (isLeftSliceRegularOn_const 1 _) fun t ht ↦ ?_
    change sliceMul (sliceMul (sliceGeometric u) (sliceGeometric u)) (sliceMul ℓ ℓ) (t : ℍ) = 1
    rw [sliceMul_coe_real, sliceMul_coe_real, sliceMul_coe_real, sliceGeometric_def,
      sliceInv_coe_real]
    dsimp only [ℓ]
    have hne : 1 - (t : ℍ) * u ≠ 0 := hℓ_ne (t : ℍ) ht
    rw [mul_assoc, ← mul_assoc (1 - (t : ℍ) * u)⁻¹ (1 - (t : ℍ) * u), inv_mul_cancel₀ hne,
      one_mul, inv_mul_cancel₀ hne]
  have hg_ne : ∀ q ∈ ball (0 : ℍ) 1, g q ≠ 0 := fun q hq h0 ↦ by
    have h1 := hinv_one hq
    rw [sliceMul_of_eq_zero h0] at h1
    exact zero_ne_one h1
  set h : ℍ → ℍ := sliceMul (sliceGeometric u) (fun p ↦ 1 + p * u)
  have h1p_reg : IsLeftSliceRegularOn (fun p : ℍ ↦ 1 + p * u) (ball (0 : ℍ) 1) :=
    (isLeftSliceRegularOn_const 1 _).add ((isLeftSliceRegularOn_id _).mul_const u)
  have hh_reg : IsLeftSliceRegularOn h (ball (0 : ℍ) 1) :=
    IsLeftSliceRegularOn.sliceMul hdom hsym hgeo_reg h1p_reg
  have hh_re : ∀ q ∈ ball (0 : ℍ) 1, 0 < (h q).re := by
    intro q hq
    have hℓs : sliceSymmetrize ℓ q ≠ 0 :=
      sliceSymmetrize_ne_zero hdom hsym hℓ_reg hq fun r hr ↦ hℓ_ne r (hsym hq hr)
    have hprod : regularConj ℓ q * ℓ (sliceQuotientMap ℓ q) = sliceSymmetrize ℓ q := by
      simpa [sliceMul_def, sliceQuotientMap_def] using
        sliceMul_regularConj_comm hdom hsym hℓ_reg hq
    have hℓc : regularConj ℓ q ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hℓs)
    set w : ℍ := sliceQuotientMap ℓ q
    have hw_norm : ‖w * u‖ < 1 := by
      rw [norm_mul, (mem_sAxialSphere_iff.mp (sliceQuotientMap_mem_sAxialSphere hℓc)).2, hu,
        mul_one]
      exact mem_ball_zero_iff.mp hq
    have hhq : h q = (1 - w * u)⁻¹ * (1 + w * u) := by
      dsimp only [h]
      rw [show sliceGeometric u = sliceInv ℓ from funext (sliceGeometric_def u)]
      exact sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap hdom hsym hℓ_reg _ hq hℓs
    rw [hhq]
    exact re_inv_one_sub_mul_one_add_pos hw_norm
  have hg_coeff : ∀ k : ℕ, sliceTaylorCoeff g k = ((k : ℝ) + 1) • u ^ k := by
    intro k
    rw [sliceTaylorCoeff_sliceMul zero_lt_one hgeo_reg hgeo_reg k]
    have hsum : ∑ j ∈ Finset.range (k + 1),
        sliceTaylorCoeff (sliceGeometric u) j * sliceTaylorCoeff (sliceGeometric u) (k - j) =
        ∑ _j ∈ Finset.range (k + 1), u ^ k :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [sliceTaylorCoeff_sliceGeometric hu_le j, sliceTaylorCoeff_sliceGeometric hu_le (k - j),
          ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hsum, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
      Nat.cast_one]
  have hh_coeff : ∀ k : ℕ, sliceTaylorCoeff h k = if k = 0 then 1 else (2 : ℝ) • u ^ k := by
    intro k
    rw [sliceTaylorCoeff_sliceMul zero_lt_one hgeo_reg h1p_reg k]
    cases k with
    | zero => simp [sliceTaylorCoeff_sliceGeometric hu_le]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ j ∈ Finset.range m,
          sliceTaylorCoeff (sliceGeometric u) j *
            sliceTaylorCoeff (fun p : ℍ ↦ 1 + p * u) (m + 1 - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjm : j < m := Finset.mem_range.mp hj
          have hge2 : 2 ≤ m + 1 - j := by omega
          rw [sliceTaylorCoeff_one_add_mul_const,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [hrest, zero_add, Nat.sub_self, show m + 1 - m = 1 by omega,
        sliceTaylorCoeff_sliceGeometric hu_le m, sliceTaylorCoeff_sliceGeometric hu_le (m + 1),
        sliceTaylorCoeff_one_add_mul_const, sliceTaylorCoeff_one_add_mul_const]
      simp only [Nat.one_ne_zero, ↓reduceIte, mul_one, ← pow_succ, two_smul]
  have hgh : EqOn (sliceMul g h) (sliceDeriv (sliceKoebe u)) (ball (0 : ℍ) 1) := by
    refine eqOn_of_sliceTaylorCoeff_eq zero_lt_one
      (IsLeftSliceRegularOn.sliceMul hdom hsym hg_reg hh_reg)
      (IsLeftSliceRegularOn.sliceDeriv isOpen_ball (isLeftSliceRegularOn_sliceKoebe hu_le))
      fun n ↦ ?_
    rw [sliceTaylorCoeff_sliceMul zero_lt_one hg_reg hh_reg n, sliceTaylorCoeff_sliceDeriv,
      sliceTaylorCoeff_sliceKoebe hu_le (n + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [coe_mul_eq_smul, smul_smul, Finset.sum_range_succ, Nat.sub_self, hg_coeff n, hh_coeff 0]
    simp only [↓reduceIte, mul_one]
    have hsum : ∑ j ∈ Finset.range n, sliceTaylorCoeff g j * sliceTaylorCoeff h (n - j) =
        ((n : ℝ) * ((n : ℝ) + 1)) • u ^ n := by
      have hterm : ∀ j ∈ Finset.range n,
          sliceTaylorCoeff g j * sliceTaylorCoeff h (n - j) =
            ((2 : ℝ) * ((j : ℝ) + 1)) • u ^ n := fun j hj ↦ by
        have hjn : j < n := Finset.mem_range.mp hj
        rw [hg_coeff j, hh_coeff (n - j), ite_eq_right_iff.mpr (by omega),
          smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hjn.le, mul_comm (2 : ℝ)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, sum_two_mul_add_one n]
    rw [hsum, ← add_smul]
    congr 1
    ring
  have hinv_gh : EqOn (sliceMul (sliceInv g) (sliceDeriv (sliceKoebe u))) h (ball (0 : ℍ) 1) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
      (IsLeftSliceRegularOn.sliceMul hdom hsym
        (IsLeftSliceRegularOn.sliceInv hdom hsym hg_reg hg_ne)
        (IsLeftSliceRegularOn.sliceDeriv isOpen_ball (isLeftSliceRegularOn_sliceKoebe hu_le)))
      hh_reg fun t ht ↦ ?_
    rw [sliceMul_coe_real, sliceInv_coe_real, ← hgh ht, sliceMul_coe_real,
      inv_mul_cancel_left₀ (hg_ne _ ht)]
  refine ⟨⟨isLeftSliceRegularOn_sliceKoebe hu_le, sliceKoebe_zero u, ?_,
    fun q hq hq0 ↦ by rw [sliceKoebe_def]; exact mul_ne_zero hq0 (hg_ne q hq)⟩,
    fun q hq hq0 ↦ ?_⟩
  · rw [← sliceTaylorCoeff_one, sliceTaylorCoeff_sliceKoebe hu_le 1]
    simp
  · have hgs : sliceSymmetrize g q ≠ 0 :=
      sliceSymmetrize_ne_zero hdom hsym hg_reg hq fun r hr ↦ hg_ne r (hsym hq hr)
    have hgcc : regularConj (regularConj g) q ≠ 0 := by
      rw [regularConj_regularConj hdom hsym hg_reg hq]; exact hg_ne q hq
    set w : ℍ := sliceQuotientMap (regularConj g) q
    have hw_ball : w ∈ ball (0 : ℍ) 1 := hsym hq (sliceQuotientMap_mem_sAxialSphere hgcc)
    have hgs_w : sliceSymmetrize g w ≠ 0 :=
      sliceSymmetrize_ne_zero hdom hsym hg_reg hw_ball fun r hr ↦ hg_ne r (hsym hw_ball hr)
    have hTw : sliceQuotientMap g w = q :=
      sliceQuotientMap_comp_regularConj hdom hsym hg_reg hq hgs
    have hval : (sliceKoebe u q)⁻¹ * (q * sliceDeriv (sliceKoebe u) q) = h w := by
      rw [← hinv_gh hw_ball,
        sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap hdom hsym hg_reg _ hw_ball hgs_w,
        hTw, sliceKoebe_def, mul_inv_rev, mul_assoc, ← mul_assoc q⁻¹, inv_mul_cancel₀ hq0, one_mul]
    rw [hval]
    exact hh_re w hw_ball

/-- For every unit quaternion $u$ ($\|u\| = 1$), the slice Koebe function
`Quaternion.sliceKoebe u` is slice close-to-convex on $B_{\mathbb{H}}(0, 1)$, witnessing sharpness
of `Quaternion.IsSliceCloseToConvex.norm_sliceTaylorCoeff_le` at every order $k \ge 1$. -/
theorem isSliceCloseToConvex_sliceKoebe {u : ℍ} (hu : ‖u‖ = 1) :
    IsSliceCloseToConvex (sliceKoebe u) :=
  (isSliceStarlike_sliceKoebe hu).isSliceCloseToConvex

/-- The Alexander-type differential relation
$q \partial_c(p \mapsto p (1 - p u)^{-\ast})(q) = K_u(q)$ on $B_{\mathbb{H}}(0, 1)$ for
$\|u\| \le 1$. -/
theorem id_mul_sliceDeriv_id_mul_sliceGeometric {u : ℍ} (hu : ‖u‖ ≤ 1)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) :
    q * sliceDeriv (fun p ↦ p * sliceGeometric u p) q = sliceKoebe u q := by
  have hgeo := isLeftSliceRegularOn_sliceGeometric hu
  have heq : EqOn (fun r : ℍ ↦ r * sliceDeriv (fun p ↦ p * sliceGeometric u p) r) (sliceKoebe u)
      (ball (0 : ℍ) 1) := by
    refine eqOn_of_sliceTaylorCoeff_eq zero_lt_one
      (IsLeftSliceRegularOn.id_mul
        (IsLeftSliceRegularOn.sliceDeriv isOpen_ball (IsLeftSliceRegularOn.id_mul hgeo)))
      (isLeftSliceRegularOn_sliceKoebe hu) fun k ↦ ?_
    cases k with
    | zero =>
      rw [sliceTaylorCoeff_mul_id_zero, sliceTaylorCoeff_sliceKoebe hu 0]
      simp
    | succ k =>
      rw [sliceTaylorCoeff_mul_id_succ isOpen_ball (mem_ball_self zero_lt_one)
        (IsLeftSliceRegularOn.sliceDeriv isOpen_ball (IsLeftSliceRegularOn.id_mul hgeo)) k,
        sliceTaylorCoeff_sliceDeriv,
        sliceTaylorCoeff_id_mul_sliceGeometric hu (k + 1), sliceTaylorCoeff_sliceKoebe hu (k + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [coe_mul_eq_smul]
  exact heq hq

/-- For every unit quaternion $u$ ($\|u\| = 1$), $q \mapsto q \partial_c(p \mapsto p g_u(p))(q)$
is slice starlike on $B_{\mathbb{H}}(0, 1)$, witnessing sharpness of
`Quaternion.norm_sliceTaylorCoeff_le_one_of_isSliceStarlike_id_mul_sliceDeriv`. -/
theorem isSliceStarlike_id_mul_sliceDeriv_id_mul_sliceGeometric {u : ℍ} (hu : ‖u‖ = 1) :
    IsSliceStarlike (fun q ↦ q * sliceDeriv (fun p ↦ p * sliceGeometric u p) q) := by
  have hkoebe := isSliceStarlike_sliceKoebe hu
  have heq : EqOn (fun q : ℍ ↦ q * sliceDeriv (fun p ↦ p * sliceGeometric u p) q) (sliceKoebe u)
      (ball (0 : ℍ) 1) := fun _ hq ↦ id_mul_sliceDeriv_id_mul_sliceGeometric hu.le hq
  have hderiv := sliceDeriv_congr isOpen_ball heq
  have h0 : (0 : ℍ) ∈ ball (0 : ℍ) 1 := mem_ball_self zero_lt_one
  refine ⟨⟨IsLeftSliceRegularOn.id_mul
      (IsLeftSliceRegularOn.sliceDeriv isOpen_ball
        (IsLeftSliceRegularOn.id_mul (isLeftSliceRegularOn_sliceGeometric hu.le))),
    by rw [heq h0, hkoebe.isSliceNormalized.apply_zero],
    by rw [hderiv h0, hkoebe.isSliceNormalized.sliceDeriv_zero],
    fun q hq hq0 ↦ by rw [heq hq]; exact hkoebe.isSliceNormalized.ne_zero hq hq0⟩,
    fun q hq hq0 ↦ ?_⟩
  rw [heq hq, hderiv hq]
  exact hkoebe.re_inv_mul_id_mul_sliceDeriv_pos hq hq0

end ExtremalWitnesses

end Quaternion
