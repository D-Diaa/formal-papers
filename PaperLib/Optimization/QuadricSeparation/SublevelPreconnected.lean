module

public import PaperLib.Optimization.QuadricSeparation.CanonicalForm

/-!
# Topological Preconnectedness of Canonical Quadric Sublevel Sets

For the affine canonical normal forms of real inhomogeneous quadratic functions on `Fin n → ℝ`
(`PaperLib.Optimization.QuadricSeparation.signedDiagQuad` and
`PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad` defined in
`PaperLib.Optimization.QuadricSeparation.CanonicalForm`), this module proves topological
preconnectedness (`IsPreconnected {x | f x < 0}`) for every canonical form except the single
negative-axis hyperbolic case `k = 1, 0 ≤ c`:

1. **Multi-negative-axis quadratic forms (`2 ≤ k ≤ m ≤ n`)**:
   `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_two_le`, via radial projection onto a
   sphere in the first `k` coordinates and spherical path-connectedness
   (`Matrix.joinedIn_negBlock_sphere`).
2. **Single-negative-axis hyperbolic form with negative constant (`k = 1, c < 0`)**:
   `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_neg_const`, via piecewise-linear paths
   through the origin.
3. **Positive semidefinite diagonal quadratic form (`k = 0`)**:
   `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_psd`, by convexity of `{x | f x < 0}`.
4. **Quadratic-plus-linear canonical form (`k ≤ m`, `m + 1 ≤ n`)**:
   `Matrix.isPreconnected_setOf_signedDiagLinearQuad_lt_zero`, by shifting the free linear
   coordinate `x_m` to a common negative level and interpolating linearly.

## Main declarations

- `Matrix.joinedIn_negBlock_sphere`: path-connectedness of Euclidean spheres in negative-axis
  coordinates when `2 ≤ k ≤ n`.
- `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_two_le`: preconnectedness of
  `{x | signedDiagQuad k m c x < 0}` for `2 ≤ k ≤ m ≤ n`.
- `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_neg_const`: preconnectedness of
  `{x | signedDiagQuad 1 m c x < 0}` for `1 ≤ m ≤ n` and `c < 0`.
- `Matrix.isPreconnected_setOf_signedDiagQuad_lt_zero_of_psd`: preconnectedness of
  `{x | signedDiagQuad 0 m c x < 0}`.
- `Matrix.isPreconnected_setOf_signedDiagLinearQuad_lt_zero`: preconnectedness of
  `{x | signedDiagLinearQuad k m x < 0}` for `k ≤ m` and `m + 1 ≤ n`.
-/

public section

open Set PaperLib.Optimization.QuadricSeparation
open scoped BigOperators

namespace Matrix

private lemma isPreconnected_of_forall_joinedIn {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isPreconnected_empty
  · have hpc : IsPathConnected S := ⟨x₀, hx₀, h x₀ hx₀⟩
    exact hpc.isConnected.isPreconnected

private lemma joinedIn_of_segment {n : ℕ} {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S)
    (hseg : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y ∈ S) :
    JoinedIn S x y := by
  refine ⟨
    { toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp },
    fun t ↦ ?_⟩
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0_pos
  · simp [← ht0, hx]
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1_lt
    · simp [ht1, hy]
    · exact hseg (t : ℝ) ht0_pos ht1_lt

private lemma sum_neg_block_nonneg {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_pos_block_nonneg {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_neg_block_point {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (R : ℝ) :
    ∃ e₀ : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (e₀ i) ^ 2) = R ^ 2 ∧
      ∀ i : Fin n, k ≤ i.val → e₀ i = 0 := by
  have h0n : 0 < n := lt_of_lt_of_le hk hkn
  let i₀ : Fin n := ⟨0, h0n⟩
  refine ⟨Pi.single i₀ R, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, show i₀.val < k from hk⟩) hnot
  · have hne : i ≠ i₀ := by intro hEq; subst hEq; simp [i₀] at hi; omega
    simp [hne]

/-- Path-connectedness of Euclidean spheres in negative-axis coordinates (`2 ≤ k ≤ n`). -/
theorem joinedIn_negBlock_sphere {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {R : ℝ} (hR : 0 < R) {S : Set (Fin n → ℝ)}
    (hS : ∀ x : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) = R ^ 2 →
      (∀ i : Fin n, k ≤ i.val → x i = 0) → x ∈ S)
    {u v : Fin n → ℝ}
    (hu_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (u i) ^ 2) = R ^ 2)
    (hu_tail : ∀ i : Fin n, k ≤ i.val → u i = 0)
    (hv_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (v i) ^ 2) = R ^ 2)
    (hv_tail : ∀ i : Fin n, k ≤ i.val → v i = 0) :
    JoinedIn S u v := by
  have hchord : ∀ a b : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (a i) ^ 2) = R ^ 2 →
      (∀ i : Fin n, k ≤ i.val → a i = 0) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (b i) ^ 2) = R ^ 2 →
      (∀ i : Fin n, k ≤ i.val → b i = 0) →
      b ≠ -a → JoinedIn S a b := by
    intro a b ha_sum ha_tail hb_sum hb_tail hne_neg
    let q : ℝ → ℝ := fun t ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), ((1 - t) * a i + t * b i) ^ 2
    have hq_cont : Continuous q := by fun_prop
    have hq_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < q t := by
      intro t ht0 ht1
      by_contra hle
      push Not at hle
      have h0 : q t = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm0 : ∀ i : Fin n, i.val < k → (1 - t) * a i + t * b i = 0 := by
        intro i hi
        have hsq0 : ((1 - t) * a i + t * b i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0 i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact sq_eq_zero_iff.mp hsq0
      let α : ℝ := (1 - t) / t
      have hα_pos : 0 < α := div_pos (sub_pos.mpr ht1) ht0
      have hb_eq : b = (-α) • a := by
        ext i
        by_cases hik : i.val < k
        · have hi0 := hterm0 i hik
          simp only [Pi.smul_apply, smul_eq_mul, α]
          have ht_ne : t ≠ 0 := ht0.ne'
          calc b i = -(((1 - t) / t) * a i) := by
                field_simp [ht_ne]
                linarith
            _ = -((1 - t) / t) * a i := by ring
        · push Not at hik
          simp [ha_tail i hik, hb_tail i hik]
      have hb_norm : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (b i) ^ 2) =
          α ^ 2 * R ^ 2 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (b i) ^ 2
            = α ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (a i) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hb_eq]; simp only [Pi.smul_apply, smul_eq_mul]; ring
          _ = α ^ 2 * R ^ 2 := by rw [ha_sum]
      rw [hb_sum] at hb_norm
      have hR2_ne : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hα_sq : α ^ 2 = 1 := by
        have h1 : (α ^ 2 - 1) * R ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hα1 | hR0
        · linarith
        · exact absurd hR0 hR2_ne
      have hα1 : α = 1 := by nlinarith
      apply hne_neg
      rw [hb_eq, hα1]
      ext i
      simp
    have hq_ne : ∀ t : Icc (0 : ℝ) 1, Real.sqrt (q (t : ℝ)) ≠ 0 := by
      intro t
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0_pos
      · have hq0 : q (t : ℝ) = R ^ 2 := by simpa [← ht0, q] using ha_sum
        rw [hq0, Real.sqrt_sq hR.le]
        exact hR.ne'
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1_lt
        · have hq1 : q (t : ℝ) = R ^ 2 := by simpa [ht1, q] using hb_sum
          rw [hq1, Real.sqrt_sq hR.le]
          exact hR.ne'
        · exact (Real.sqrt_pos.mpr (hq_pos (t : ℝ) ht0_pos ht1_lt)).ne'
    refine ⟨
      { toFun := fun t ↦
          (R / Real.sqrt (q (t : ℝ))) • ((1 - (t : ℝ)) • a + (t : ℝ) • b)
        continuous_toFun :=
          (continuous_const.div
            ((hq_cont.comp continuous_subtype_val).sqrt) hq_ne).smul
            (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const))
        source' := by
          have hq0 : q 0 = R ^ 2 := by simpa [q] using ha_sum
          ext i
          simp only [Set.Icc.coe_zero, sub_zero, zero_smul, one_smul, add_zero, hq0,
            Real.sqrt_sq hR.le, div_self hR.ne', Pi.smul_apply, smul_eq_mul, one_mul]
        target' := by
          have hq1 : q 1 = R ^ 2 := by simpa [q] using hb_sum
          ext i
          simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, hq1,
            Real.sqrt_sq hR.le, div_self hR.ne', Pi.smul_apply, smul_eq_mul, one_mul] },
      fun t ↦ hS _ ?_ ?_⟩
    · have hq_nn : 0 ≤ q (t : ℝ) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : Real.sqrt (q (t : ℝ)) ^ 2 = q (t : ℝ) := Real.sq_sqrt hq_nn
      have hne : q (t : ℝ) ≠ 0 := fun h0 ↦ hq_ne t (by simp [h0])
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
            (((R / Real.sqrt (q (t : ℝ))) • ((1 - (t : ℝ)) • a + (t : ℝ) • b)) i) ^ 2
          = (R ^ 2 / Real.sqrt (q (t : ℝ)) ^ 2) * q (t : ℝ) := by
            dsimp [q]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ((R / Real.sqrt (q (t : ℝ))) * ((1 - (t : ℝ)) * a i + (t : ℝ) * b i)) ^ 2 =
              (R ^ 2 / Real.sqrt (q (t : ℝ)) ^ 2) * ((1 - (t : ℝ)) * a i + (t : ℝ) * b i) ^ 2
            ring
        _ = R ^ 2 := by rw [hsq]; field_simp [hne]
    · intro i hi
      simp [ha_tail i hi, hb_tail i hi]
  by_cases huv : v ≠ -u
  · exact hchord u v hu_sum hu_tail hv_sum hv_tail huv
  · push Not at huv
    subst huv
    have h0n : 0 < n := by omega
    have h1n : 1 < n := by omega
    let i₀ : Fin n := ⟨0, h0n⟩
    let i₁ : Fin n := ⟨1, h1n⟩
    have hi₀_lt : i₀.val < k := by simp [i₀]; omega
    have hi₁_lt : i₁.val < k := by simp [i₁]; omega
    have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    let w : Fin n → ℝ :=
      if u i₀ = 0 ∧ u i₁ = 0 then (Pi.single i₀ R : Fin n → ℝ)
      else
        let r₀ : ℝ := Real.sqrt ((u i₀) ^ 2 + (u i₁) ^ 2)
        (R / r₀) • ((Pi.single i₀ (-u i₁) : Fin n → ℝ) + (Pi.single i₁ (u i₀) : Fin n → ℝ))
    have hw_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (w i) ^ 2) = R ^ 2 := by
      dsimp [w]
      split_ifs with h0
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_lt⟩) hnot
      · push Not at h0
        have hr0_sq_pos : 0 < (u i₀) ^ 2 + (u i₁) ^ 2 := by
          by_cases hu0 : u i₀ = 0
          · have hu1 := h0 hu0
            positivity
          · positivity
        let r₀ := Real.sqrt ((u i₀) ^ 2 + (u i₁) ^ 2)
        have hr0_sq : r₀ ^ 2 = (u i₀) ^ 2 + (u i₁) ^ 2 := Real.sq_sqrt hr0_sq_pos.le
        have hr0_ne : r₀ ^ 2 ≠ 0 := hr0_sq ▸ hr0_sq_pos.ne'
        let S₀ := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
        have hi₀_mem : i₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_lt⟩
        have hi₁_mem : i₁ ∈ S₀.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_lt⟩⟩
        have hsum2 : (∑ i ∈ S₀,
            (R / r₀ * ((Pi.single i₀ (-u i₁) : Fin n → ℝ) i +
              (Pi.single i₁ (u i₀) : Fin n → ℝ) i)) ^ 2) =
            (R / r₀ * (-u i₁)) ^ 2 + (R / r₀ * (u i₀)) ^ 2 := by
          rw [← Finset.add_sum_erase S₀ _ hi₀_mem, ← Finset.add_sum_erase (S₀.erase i₀) _ hi₁_mem]
          have hrest0 : ∑ j ∈ (S₀.erase i₀).erase i₁,
              (R / r₀ * ((Pi.single i₀ (-u i₁) : Fin n → ℝ) j +
                (Pi.single i₁ (u i₀) : Fin n → ℝ) j)) ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
              have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [hj0, hj1]
          rw [hrest0, add_zero]
          simp [hi₀₁, hi₀₁.symm]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [hsum2]
        calc (R / r₀ * -u i₁) ^ 2 + (R / r₀ * u i₀) ^ 2
            = (R ^ 2 / r₀ ^ 2) * ((u i₀) ^ 2 + (u i₁) ^ 2) := by ring
          _ = R ^ 2 := by rw [hr0_sq]; field_simp [hr0_ne]
    have hw_tail : ∀ i : Fin n, k ≤ i.val → w i = 0 := by
      intro i hi
      have hne0 : i ≠ i₀ := by intro hEq; subst hEq; omega
      have hne1 : i ≠ i₁ := by intro hEq; subst hEq; omega
      dsimp [w]
      split_ifs <;> simp [hne0, hne1]
    have huw_orth : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), u i * w i = 0 := by
      dsimp [w]
      split_ifs with h0
      · rw [Finset.sum_eq_single i₀]
        · simp [h0.1]
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_lt⟩) hnot
      · let S₀ := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
        have hi₀_mem : i₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_lt⟩
        have hi₁_mem : i₁ ∈ S₀.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_lt⟩⟩
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase S₀ _ hi₀_mem, ← Finset.add_sum_erase (S₀.erase i₀) _ hi₁_mem]
        have hrest0 : ∑ j ∈ (S₀.erase i₀).erase i₁,
            u j * (R / Real.sqrt ((u i₀) ^ 2 + (u i₁) ^ 2) *
              ((Pi.single i₀ (-u i₁) : Fin n → ℝ) j +
                (Pi.single i₁ (u i₀) : Fin n → ℝ) j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hj0, hj1]
        rw [hrest0, add_zero]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi₀₁, Pi.single_eq_of_ne hi₀₁.symm,
          add_zero, zero_add]
        ring
    have hw_ne_neg_u : w ≠ -u := by
      intro hEq
      have hdot : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), u i * w i = -(R ^ 2) := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), u i * w i
            = -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (u i) ^ 2) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hEq, Pi.neg_apply]; ring
          _ = -(R ^ 2) := by rw [hu_sum]
      linarith [sq_pos_of_pos hR]
    have hneg_u_ne_neg_w : -u ≠ -w := by
      intro hEq
      have huw : u = w := neg_injective hEq
      have hdot : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), u i * w i = R ^ 2 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), u i * w i
            = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (u i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← huw]; ring
          _ = R ^ 2 := hu_sum
      linarith [sq_pos_of_pos hR]
    exact (hchord u w hu_sum hu_tail hw_sum hw_tail hw_ne_neg_u).trans
      (hchord w (-u) hw_sum hw_tail hv_sum (fun i hi ↦ by simp [hu_tail i hi]) hneg_u_ne_neg_w)

/-- Strict sublevel set `{x | signedDiagQuad k m c x < 0}` is preconnected when `2 ≤ k ≤ m ≤ n`. -/
theorem isPreconnected_setOf_signedDiagQuad_lt_zero_of_two_le {n k m : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (c : ℝ) :
    IsPreconnected {x : Fin n → ℝ | signedDiagQuad k m c x < 0} := by
  refine isPreconnected_of_forall_joinedIn fun u hu v hv ↦ ?_
  let S := {x : Fin n → ℝ | signedDiagQuad k m c x < 0}
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := le_trans hkm hmn
  let R : ℝ := Real.sqrt (max c 0 + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by have := le_max_right c 0; linarith)
  have hR_sq : R ^ 2 = max c 0 + 1 := Real.sq_sqrt (by have := le_max_right c 0; linarith)
  have hc_lt_R2 : c < R ^ 2 := by have := le_max_left c 0; linarith
  have hS_sphere : ∀ x : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) = R ^ 2 →
      (∀ i : Fin n, k ≤ i.val → x i = 0) → x ∈ S := by
    intro x hx_sum hx_tail
    change signedDiagQuad k m c x < 0
    rw [signedDiagQuad_apply, hx_sum]
    have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
        (x i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hx_tail i (Finset.mem_filter.mp hi).2.1, sq, zero_mul]
    rw [hpos0]
    linarith
  have hreduce : ∀ x : Fin n → ℝ, x ∈ S →
      ∃ x' : Fin n → ℝ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x' i) ^ 2) = R ^ 2 ∧
        (∀ i : Fin n, k ≤ i.val → x' i = 0) ∧
        JoinedIn S x x' := by
    intro x hx
    have hx_lt : signedDiagQuad k m c x < 0 := hx
    rw [signedDiagQuad_apply] at hx_lt
    let A : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2
    let B : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2
    have hA_nn : 0 ≤ A := sum_neg_block_nonneg k x
    have hB_nn : 0 ≤ B := sum_pos_block_nonneg k m x
    by_cases hA0 : A = 0
    · have hc_neg : c < 0 := by linarith
      obtain ⟨e₀, he₀_sum, he₀_tail⟩ := exists_neg_block_point hk1 hkn R
      have h0_mem : (0 : Fin n → ℝ) ∈ S := by
        change signedDiagQuad k m c 0 < 0
        rw [signedDiagQuad_apply]
        simp [hc_neg]
      have hx0 : JoinedIn S x 0 := joinedIn_of_segment hx h0_mem fun t ht0 ht1 ↦ by
        change signedDiagQuad k m c ((1 - t) • x + t • 0) < 0
        rw [signedDiagQuad_apply]
        have h1t_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hsumA : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
            (((1 - t) • x + t • 0) i) ^ 2) = (1 - t) ^ 2 * A := by
          dsimp [A]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
        have hsumB : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
            (((1 - t) • x + t • 0) i) ^ 2) = (1 - t) ^ 2 * B := by
          dsimp [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
        rw [hsumA, hsumB, hA0, mul_zero]
        nlinarith
      have h0e₀ : JoinedIn S 0 e₀ :=
        joinedIn_of_segment h0_mem (hS_sphere e₀ he₀_sum he₀_tail) fun t ht0 ht1 ↦ by
          change signedDiagQuad k m c ((1 - t) • 0 + t • e₀) < 0
          rw [signedDiagQuad_apply]
          have hsumA : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
              (((1 - t) • 0 + t • e₀) i) ^ 2) = t ^ 2 * R ^ 2 := by
            rw [← he₀_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
          have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
              (((1 - t) • 0 + t • e₀) i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [he₀_tail i (Finset.mem_filter.mp hi).2.1]
          rw [hsumA, hpos0]
          nlinarith [sq_pos_of_pos ht0, sq_pos_of_pos hR_pos]
      exact ⟨e₀, he₀_sum, he₀_tail, hx0.trans h0e₀⟩
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let y : Fin n → ℝ := fun i ↦ if i.val < k then x i else 0
      have hy_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (y i) ^ 2) = A := by
        dsimp [A, y]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
      have hy_tail : ∀ i : Fin n, k ≤ i.val → y i = 0 := fun i hi ↦
        ite_eq_right fun h ↦ absurd h (not_lt.mpr hi)
      have hy_mem : y ∈ S := by
        change signedDiagQuad k m c y < 0
        rw [signedDiagQuad_apply, hy_sum]
        have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
            (y i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hy_tail i (Finset.mem_filter.mp hi).2.1, sq, zero_mul]
        rw [hpos0]
        linarith
      have hxy : JoinedIn S x y := joinedIn_of_segment hx hy_mem fun t ht0 ht1 ↦ by
        change signedDiagQuad k m c ((1 - t) • x + t • y) < 0
        rw [signedDiagQuad_apply]
        have hsumA : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
            (((1 - t) • x + t • y) i) ^ 2) = A := by
          dsimp [A, y]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
          ring
        have hsumB : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
            (((1 - t) • x + t • y) i) ^ 2) = (1 - t) ^ 2 * B := by
          dsimp [B, y]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hnotk : ¬ i.val < k := not_lt.mpr (Finset.mem_filter.mp hi).2.1
          simp [hnotk]
          ring
        have h1t_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
        rw [hsumA, hsumB]
        nlinarith
      let α : ℝ := R / Real.sqrt A
      have hα_pos : 0 < α := div_pos hR_pos (Real.sqrt_pos.mpr hA_pos)
      let x' : Fin n → ℝ := α • y
      have hx'_sum :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x' i) ^ 2) = R ^ 2 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x' i) ^ 2
            = α ^ 2 * A := by
              rw [← hy_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by simp [x']; ring
          _ = R ^ 2 := by
              dsimp [α]; rw [div_pow, Real.sq_sqrt hA_pos.le]; field_simp [hA_pos.ne']
      have hx'_tail : ∀ i : Fin n, k ≤ i.val → x' i = 0 :=
        fun i hi ↦ by simp [x', hy_tail i hi]
      have hyx' : JoinedIn S y x' :=
        joinedIn_of_segment hy_mem (hS_sphere x' hx'_sum hx'_tail) fun t ht0 ht1 ↦ by
          change signedDiagQuad k m c ((1 - t) • y + t • x') < 0
          rw [signedDiagQuad_apply]
          let s : ℝ := (1 - t) + t * α
          have hs_pos : 0 < s := by positivity
          have hsumA : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
              (((1 - t) • y + t • x') i) ^ 2) = s ^ 2 * A := by
            rw [← hy_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [x', s]; ring
          have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
              (((1 - t) • y + t • x') i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [x', hy_tail i (Finset.mem_filter.mp hi).2.1]
          rw [hsumA, hpos0, add_zero]
          have hc_lt_A : c < A := by linarith
          by_cases hα1 : α ≤ 1
          · have hs_ge : α ≤ s := by dsimp [s]; nlinarith
            have hA_ge : R ^ 2 ≤ s ^ 2 * A := by
              calc R ^ 2 = α ^ 2 * A := by
                    dsimp [α]; rw [div_pow, Real.sq_sqrt hA_pos.le]; field_simp [hA_pos.ne']
                _ ≤ s ^ 2 * A := mul_le_mul_of_nonneg_right (by nlinarith) hA_pos.le
            linarith
          · push Not at hα1
            have hs_ge : 1 ≤ s := by dsimp [s]; nlinarith
            have hA_ge : A ≤ s ^ 2 * A := le_mul_of_one_le_left hA_pos.le (by nlinarith)
            linarith
      exact ⟨x', hx'_sum, hx'_tail, hxy.trans hyx'⟩
  obtain ⟨u', hu'_sum, hu'_tail, huu'⟩ := hreduce u hu
  obtain ⟨v', hv'_sum, hv'_tail, hvv'⟩ := hreduce v hv
  exact (huu'.trans (joinedIn_negBlock_sphere hk2 hkn hR_pos hS_sphere
    hu'_sum hu'_tail hv'_sum hv'_tail)).trans hvv'.symm

/-- Strict sublevel set `{x | signedDiagQuad 1 m c x < 0}` is preconnected when `c < 0`. -/
theorem isPreconnected_setOf_signedDiagQuad_lt_zero_of_neg_const {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {c : ℝ} (hc : c < 0) :
    IsPreconnected {x : Fin n → ℝ | signedDiagQuad 1 m c x < 0} := by
  refine isPreconnected_of_forall_joinedIn fun u hu v hv ↦ ?_
  let S := {x : Fin n → ℝ | signedDiagQuad 1 m c x < 0}
  have h0n : 0 < n := lt_of_lt_of_le hm1 hmn
  let i₀ : Fin n := ⟨0, h0n⟩
  have h0_mem : (0 : Fin n → ℝ) ∈ S := by
    change signedDiagQuad 1 m c 0 < 0; rw [signedDiagQuad_apply]; simp [hc]
  have hto0 : ∀ x : Fin n → ℝ, x ∈ S → JoinedIn S x 0 := by
    intro x hx
    change signedDiagQuad 1 m c x < 0 at hx
    let px : Fin n → ℝ := Pi.single i₀ (x i₀)
    have hpx_mem : px ∈ S := by
      change signedDiagQuad 1 m c px < 0
      rw [signedDiagQuad_apply]
      have hneg : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (px i) ^ 2) =
          (x i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [px]
        · intro j _ hj; simp [px, hj]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [i₀]⟩) hnot
      have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (px i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ i₀ := by intro hEq; subst hEq; simp [i₀] at hi
          simp [px, hne]
      have hneg_x : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (x i) ^ 2) =
          (x i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne; exfalso
          have hlt := (Finset.mem_filter.mp hj).2
          apply hne; ext; simp [i₀]; omega
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [i₀]⟩) hnot
      rw [signedDiagQuad_apply, hneg_x] at hx
      have hB_nn := sum_pos_block_nonneg 1 m x
      rw [hneg, hpos]
      linarith
    have hx_px : JoinedIn S x px := joinedIn_of_segment hx hpx_mem fun t ht0 ht1 ↦ by
      change signedDiagQuad 1 m c ((1 - t) • x + t • px) < 0
      rw [signedDiagQuad_apply]
      have hneg : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
          (((1 - t) • x + t • px) i) ^ 2) = (x i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [px]; ring
        · intro j hj hne; exfalso
          have hlt := (Finset.mem_filter.mp hj).2
          apply hne; ext; simp [i₀]; omega
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [i₀]⟩) hnot
      have hpos : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (((1 - t) • x + t • px) i) ^ 2) =
          (1 - t) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
            (x i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := by intro hEq; subst hEq; simp [i₀] at hi
        simp [px, hne]; ring
      have hneg_x : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1), (x i) ^ 2) =
          (x i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · intro j hj hne; exfalso
          have hlt := (Finset.mem_filter.mp hj).2
          apply hne; ext; simp [i₀]; omega
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [i₀]⟩) hnot
      rw [signedDiagQuad_apply, hneg_x] at hx
      have hB_nn := sum_pos_block_nonneg 1 m x
      have h1t_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
      rw [hneg, hpos]
      nlinarith
    have hpx_0 : JoinedIn S px 0 := joinedIn_of_segment hpx_mem h0_mem fun t ht0 ht1 ↦ by
      change signedDiagQuad 1 m c ((1 - t) • px + t • 0) < 0
      rw [signedDiagQuad_apply]
      have hneg : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 1),
          (((1 - t) • px + t • 0) i) ^ 2) = (1 - t) ^ 2 * (x i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [px]; ring
        · intro j _ hj; simp [px, hj]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [i₀]⟩) hnot
      have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < m),
          (((1 - t) • px + t • 0) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ i₀ := by intro hEq; subst hEq; simp [i₀] at hi
          simp [px, hne]
      rw [hneg, hpos]
      nlinarith [sq_nonneg ((1 - t) * x i₀)]
    exact hx_px.trans hpx_0
  exact (hto0 u hu).trans (hto0 v hv).symm

/-- Strict sublevel set `{x | signedDiagQuad 0 m c x < 0}` is convex, hence preconnected. -/
theorem isPreconnected_setOf_signedDiagQuad_lt_zero_of_psd {n m : ℕ} (c : ℝ) :
    IsPreconnected {x : Fin n → ℝ | signedDiagQuad 0 m c x < 0} := by
  refine Convex.isPreconnected fun u hu v hv a b ha hb hab ↦ ?_
  change signedDiagQuad 0 m c (a • u + b • v) < 0
  change signedDiagQuad 0 m c u < 0 at hu
  change signedDiagQuad 0 m c v < 0 at hv
  rw [signedDiagQuad_apply] at hu hv ⊢
  have h0 : ∀ w : Fin n → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (w i) ^ 2) = 0 := fun _ ↦ by
    simp
  rw [h0] at hu hv ⊢
  have hconv_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m),
        ((a • u + b • v) i) ^ 2) ≤
      a * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m), (u i) ^ 2) +
      b * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m), (v i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : 0 ≤ a * b * (u i - v i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    nlinarith
  have hlin : a * c + b * c = c := by linear_combination c * hab
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hv
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hb0 : b = 0
    · subst hb0; simp only [add_zero] at hab; subst hab; simpa using hu
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith

/-- Strict sublevel set `{x | signedDiagLinearQuad k m x < 0}` is preconnected when `k ≤ m` and
`m + 1 ≤ n`. -/
theorem isPreconnected_setOf_signedDiagLinearQuad_lt_zero {n k m : ℕ}
    (hkm : k ≤ m) (hmn : m + 1 ≤ n) :
    IsPreconnected {x : Fin n → ℝ | signedDiagLinearQuad k m x < 0} := by
  refine isPreconnected_of_forall_joinedIn fun u hu v hv ↦ ?_
  let S := {x : Fin n → ℝ | signedDiagLinearQuad k m x < 0}
  have hm_lt : m < n := by omega
  let mFin : Fin n := ⟨m, hm_lt⟩
  let qPart : (Fin n → ℝ) → ℝ := fun x ↦ signedDiagQuad k m 0 x
  have hq_indep : ∀ (x : Fin n → ℝ) (r : ℝ), qPart (Function.update x mFin r) = qPart x := by
    intro x r
    dsimp [qPart]
    rw [signedDiagQuad_apply, signedDiagQuad_apply]
    congr 1; congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at hik; omega
      rw [Function.update_of_ne hne]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i.val < m := (Finset.mem_filter.mp hi).2.2
      have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
      rw [Function.update_of_ne hne]
  let B_bound : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (u i ^ 2 + v i ^ 2)
  have hB_nn : 0 ≤ B_bound := Finset.sum_nonneg fun _ _ ↦ by positivity
  let c : ℝ := min 0 (min (-qPart u) (-qPart v)) - B_bound - 1
  have hc_u : qPart u + c < 0 := by
    have h1 := min_le_right (0 : ℝ) (min (-qPart u) (-qPart v))
    have h2 := min_le_left (-qPart u) (-qPart v)
    dsimp [c]; linarith
  have hc_v : qPart v + c < 0 := by
    have h1 := min_le_right (0 : ℝ) (min (-qPart u) (-qPart v))
    have h2 := min_le_right (-qPart u) (-qPart v)
    dsimp [c]; linarith
  let u₁ : Fin n → ℝ := Function.update u mFin c
  let v₁ : Fin n → ℝ := Function.update v mFin c
  have hu₁_mem : u₁ ∈ S := by
    change signedDiagLinearQuad k m u₁ < 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    change qPart u₁ + u₁ mFin < 0
    simp only [hq_indep, u₁, Function.update_self]
    exact hc_u
  have hv₁_mem : v₁ ∈ S := by
    change signedDiagLinearQuad k m v₁ < 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    change qPart v₁ + v₁ mFin < 0
    simp only [hq_indep, v₁, Function.update_self]
    exact hc_v
  have hu_u₁ : JoinedIn S u u₁ := joinedIn_of_segment hu hu₁_mem fun t ht0 ht1 ↦ by
    change signedDiagLinearQuad k m ((1 - t) • u + t • u₁) < 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    have hq_eq : qPart ((1 - t) • u + t • u₁) = qPart u := by
      dsimp [qPart]
      rw [signedDiagQuad_apply, signedDiagQuad_apply]
      congr 1; congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at hik; omega
        simp [u₁, Function.update_of_ne hne]; ring
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i.val < m := (Finset.mem_filter.mp hi).2.2
        have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
        simp [u₁, Function.update_of_ne hne]; ring
    change qPart ((1 - t) • u + t • u₁) + ((1 - t) • u + t • u₁) mFin < 0
    rw [hq_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, Function.update_self]
    change signedDiagLinearQuad k m u < 0 at hu
    rw [signedDiagLinearQuad_apply] at hu
    simp only [hm_lt, ↓reduceDIte] at hu
    change qPart u + u mFin < 0 at hu
    nlinarith
  have hv_v₁ : JoinedIn S v v₁ := joinedIn_of_segment hv hv₁_mem fun t ht0 ht1 ↦ by
    change signedDiagLinearQuad k m ((1 - t) • v + t • v₁) < 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    have hq_eq : qPart ((1 - t) • v + t • v₁) = qPart v := by
      dsimp [qPart]
      rw [signedDiagQuad_apply, signedDiagQuad_apply]
      congr 1; congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at hik; omega
        simp [v₁, Function.update_of_ne hne]; ring
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i.val < m := (Finset.mem_filter.mp hi).2.2
        have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
        simp [v₁, Function.update_of_ne hne]; ring
    change qPart ((1 - t) • v + t • v₁) + ((1 - t) • v + t • v₁) mFin < 0
    rw [hq_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, Function.update_self]
    change signedDiagLinearQuad k m v < 0 at hv
    rw [signedDiagLinearQuad_apply] at hv
    simp only [hm_lt, ↓reduceDIte] at hv
    change qPart v + v mFin < 0 at hv
    nlinarith
  have hu₁_v₁ : JoinedIn S u₁ v₁ := joinedIn_of_segment hu₁_mem hv₁_mem fun t ht0 ht1 ↦ by
    change signedDiagLinearQuad k m ((1 - t) • u₁ + t • v₁) < 0
    rw [signedDiagLinearQuad_apply]
    simp only [hm_lt, ↓reduceDIte]
    have hm_coord : ((1 - t) • u₁ + t • v₁) mFin = c := by
      simp [u₁, v₁]; ring
    rw [hm_coord]
    have hwt : 0 ≤ t * (1 - t) := mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)
    have hneg_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        (((1 - t) • u₁ + t • v₁) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos_le : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
          (((1 - t) • u₁ + t • v₁) i) ^ 2) ≤ B_bound := by
      dsimp [B_bound]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i.val < m := (Finset.mem_filter.mp hi).2.2
      have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
      simp only [u₁, v₁, Function.update_of_ne hne]
      have hd_nn : 0 ≤ t * (1 - t) * (u i - v i) ^ 2 := mul_nonneg hwt (sq_nonneg _)
      have hconv : ((1 - t) * u i + t * v i) ^ 2 ≤ (1 - t) * u i ^ 2 + t * v i ^ 2 := by
        calc ((1 - t) * u i + t * v i) ^ 2
            ≤ ((1 - t) * u i + t * v i) ^ 2 + t * (1 - t) * (u i - v i) ^ 2 :=
              le_add_of_nonneg_right hd_nn
          _ = (1 - t) * u i ^ 2 + t * v i ^ 2 := by ring
      nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
    have hc_B : B_bound + c < 0 := by
      have hmin0 := min_le_left (0 : ℝ) (min (-qPart u) (-qPart v))
      dsimp [c]
      linarith
    rw [signedDiagQuad_apply]
    linarith
  exact (hu_u₁.trans hu₁_v₁).trans hv_v₁.symm

end Matrix
