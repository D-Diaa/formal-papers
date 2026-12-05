module

public import PaperLib.Algebra.VectorLattice.Means

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Mean Closure Implication, Biadditivity, and Separation Witnesses

Deep structural theorems connecting geometric and square means in Archimedean vector lattices
(`VectorLattice`), following Azouzi–Boulabiar–Buskes (Theorem 4.4 and Lemma 5.1), together with
nontrivial positive and negative separation witnesses:

1. **Azouzi–Boulabiar–Buskes Theorem 4.4**: every Archimedean geometric mean closed vector lattice
   is square mean closed (`IsGeomMeanClosed.toIsSqMeanClosed`), with explicit positive-cone formula
   `sqMean u v = geomMean ((u + v) + √2 • geomMean u v) ((u + v) - √2 • geomMean u v)`
   (`sqMean_eq_geomMean_of_nonneg`).
2. **Biadditivity of the geometric mean**: `geomMean_add_left` and `geomMean_add_right`, relating
   addition inside `geomMean` to `sqMean`.
3. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ` and `ℝ × ℝ`, and the
   nontrivial Archimedean vector lattice `VectorLattice.EventuallyAffineSeq` of eventually affine
   real sequences, which is neither geometric mean closed nor square mean closed.

## Main declarations

- `VectorLattice.IsGeomMeanClosed.isLUB_sqMeanPosSet_geomMean`,
  `VectorLattice.IsGeomMeanClosed.toIsSqMeanClosed`, `VectorLattice.sqMean_eq_geomMean_of_nonneg`
- `VectorLattice.geomMean_add_left`, `VectorLattice.geomMean_add_right`
- `VectorLattice.isGeomMeanClosed_real`, `VectorLattice.isGeomMeanClosed_real_prod`,
  `VectorLattice.isSqMeanClosed_real`, `VectorLattice.isSqMeanClosed_real_prod`
- `VectorLattice.EventuallyAffineSeq`, `VectorLattice.not_isSqMeanClosed_eventuallyAffineSeq`,
  `VectorLattice.not_isGeomMeanClosed_eventuallyAffineSeq`
-/

public section

namespace VectorLattice

private lemma smul_le_smul_right_of_nonneg {F : Type*} [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] {r s : ℝ} {u : F}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u :=
  sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrs) hu)

private lemma posPart_le_iff_le_of_nonneg {F : Type*} [AddCommGroup F] [Lattice F]
    {x y : F} (hy : 0 ≤ y) : x⁺ ≤ y ↔ x ≤ y :=
  ⟨(le_posPart x).trans, fun hxy ↦ sup_le hxy hy⟩

private lemma le_finset_inf_smul_zero {F : Type*} [AddCommGroup F] [Lattice F]
    [Module ℝ F] [PosSMulMono ℝ F] {N : ℕ} (hN : 0 < N)
    {p : ℕ → F} (hp0 : (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') p = 0)
    {z : F} {c : ℝ} (hc : 0 < c) (hz : ∀ k ∈ Finset.range N, z ≤ c • p k) : z ≤ 0 := by
  have hinv : (c⁻¹) • z ≤ (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') p :=
    Finset.le_inf' _ _ fun k hk ↦ by
      have hk' := smul_le_smul_of_nonneg_left (hz k hk) (inv_pos.mpr hc).le
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hk'
  rw [hp0] at hinv
  have hmul := smul_le_smul_of_nonneg_left hinv hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, smul_zero] at hmul

private lemma two_le_add_inv {t : ℝ} (ht : 0 < t) : 2 ≤ t + t⁻¹ := by
  have h := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (t - 1)] : 2 * t ≤ t ^ 2 + 1) ht.le
  rwa [mul_div_cancel_right₀ 2 ht.ne', show (t ^ 2 + 1) / t = t + t⁻¹ by field_simp] at h

private lemma two_lt_add_inv {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 2 < t + t⁻¹ := by
  have h := div_lt_div_of_pos_right
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)] : 2 * t < t ^ 2 + 1) ht
  rwa [mul_div_cancel_right₀ 2 ht.ne', show (t ^ 2 + 1) / t = t + t⁻¹ by field_simp] at h

private lemma cast_sub_one_sub {N k : ℕ} (hk : k < N) :
    ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]

private lemma partition_bounds {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] {u v w : F} (hw : u + v = w) {N k : ℕ} (hk : k < N) :
    let p_k : F := (((k : ℝ) / N) • w - u)⁺ ⊔ (u - (((k + 1 : ℝ) / N) • w))⁺
    ((k : ℝ) / N) • w - p_k ≤ u ∧ (((N - 1 - k : ℕ) : ℝ) / N) • w - p_k ≤ v := by
  intro p_k
  refine ⟨sub_le_iff_le_add.mpr (add_comm u p_k ▸ sub_le_iff_le_add.mp
    ((le_posPart _).trans le_sup_left)), ?_⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : u ≤ p_k + ((k + 1 : ℝ) / N) • w :=
    sub_le_iff_le_add.mp ((le_posPart _).trans le_sup_right)
  have h1m : 1 - (k + 1 : ℝ) / N = ((N - 1 - k : ℕ) : ℝ) / N := by
    rw [cast_sub_one_sub hk]; field_simp; ring
  calc (((N - 1 - k : ℕ) : ℝ) / N) • w - p_k
      = w - (p_k + ((k + 1 : ℝ) / N) • w) := by rw [← h1m, sub_smul, one_smul]; abel
    _ ≤ w - u := sub_le_sub_left hsub w
    _ = v := (eq_sub_of_add_eq' hw).symm

private lemma sqrt_sub_sqrt_le_sqrt_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  refine sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have hmul : 0 ≤ Real.sqrt b * Real.sqrt (a - b) := by positivity
  nlinarith [Real.sq_sqrt (hb.trans hba), Real.sq_sqrt hb, Real.sq_sqrt (sub_nonneg.mpr hba)]

private lemma tau_identities {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let m : ℝ := Real.sqrt (t * (1 - t))
    let r : ℝ := Real.sqrt (t ^ 2 + (1 - t) ^ 2)
    let τ : ℝ := Real.sqrt ((1 - Real.sqrt 2 * m) / (1 + Real.sqrt 2 * m))
    0 < τ ∧ 0 < r ∧ (τ + τ⁻¹) / 2 = 1 / r ∧
      Real.sqrt 2 * (τ⁻¹ - τ) / 2 = 2 * m / r ∧
      Real.sqrt 2 * (τ⁻¹ - τ) / 2 ≤ 2 := by
  intro m r τ
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (mul_pos ht0 h1t)
  have hm_sq : m ^ 2 = t * (1 - t) := Real.sq_sqrt (mul_pos ht0 h1t).le
  have hm_le : m ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  set x : ℝ := Real.sqrt 2 * m
  have hx_pos : 0 < x := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hm_pos
  have hx_lt1 : x < 1 := by
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [hm_pos, Real.sqrt_nonneg (2 : ℝ)]
  have hx_def : x ^ 2 = 2 * m ^ 2 := by dsimp [x]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hr_sq : r ^ 2 = 1 - x ^ 2 := by
    dsimp [r]; rw [Real.sq_sqrt (by positivity), hx_def, hm_sq]; ring
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos ht0, sq_nonneg (1 - t)])
  have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt1
  have h1px : 0 < 1 + x := by linarith
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (div_pos h1mx h1px)
  have hτ_sq : τ ^ 2 = (1 - x) / (1 + x) := Real.sq_sqrt (div_pos h1mx h1px).le
  have hτ_lt1 : τ < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one h1px]; linarith)
  have hsum_eq : (τ + τ⁻¹) / 2 = 1 / r := (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [div_pow, add_sq, inv_pow, hτ_sq, mul_assoc, mul_inv_cancel₀ hτ_pos.ne', mul_one]
    field_simp; rw [hr_sq]; ring
  have hdiff_eq : Real.sqrt 2 * (τ⁻¹ - τ) / 2 = 2 * m / r := by
    have hτ_diff_nonneg : 0 ≤ τ⁻¹ - τ :=
      sub_nonneg.mpr (hτ_lt1.trans ((one_lt_inv₀ hτ_pos).mpr hτ_lt1)).le
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sub_sq, inv_pow, hτ_sq,
      mul_assoc, inv_mul_cancel₀ hτ_pos.ne', mul_one]
    field_simp; rw [hr_sq]; nlinarith [hx_def]
  have hle2 : Real.sqrt 2 * (τ⁻¹ - τ) / 2 ≤ 2 := by
    rw [hdiff_eq, div_le_iff₀ hr_pos]
    have hr_ge : 1 / 2 ≤ r ^ 2 := by rw [hr_sq, hx_def, hm_sq]; nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith [sq_nonneg (r - 1 / 2)]
  exact ⟨hτ_pos, hr_pos, hsum_eq, hdiff_eq, hle2⟩

/-! ### Azouzi–Boulabiar–Buskes Theorem 4.4 -/

section GeomToSq

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsGeomMeanClosed F]

private lemma geomMean_band_lower_bound {u v w : F} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = w)
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k < N) :
    let p_k : F := (((k : ℝ) / N) • w - u)⁺ ⊔ (u - (((k + 1 : ℝ) / N) • w))⁺
    Real.sqrt (((k : ℝ) / N) * (((N - 1 - k : ℕ) : ℝ) / N)) • w - (N : ℝ) • p_k ≤
      geomMean u v := by
  intro p_k
  set n₁ : ℝ := (k : ℝ) / N
  set n₂ : ℝ := ((N - 1 - k : ℕ) : ℝ) / N
  have hw0 : 0 ≤ w := hw ▸ add_nonneg hu hv
  have hp0 : 0 ≤ p_k := le_sup_of_le_left (posPart_nonneg _)
  have hNpos : (0 : ℝ) < N := by positivity
  have h2 : (2 * Real.sqrt (n₁ * n₂)) • w - (2 * N : ℝ) • p_k ≤ (2 : ℝ) • geomMean u v := by
    refine (isGLB_geomMeanSet_two_smul_geomMean hu hv).2 ?_
    rintro _ ⟨α, hα, rfl⟩
    by_cases hzero : k = 0 ∨ k + 1 = N
    · have hprod0 : n₁ * n₂ = 0 := by rcases hzero with rfl | htop <;> simp [n₁, n₂, *]
      rw [hprod0, Real.sqrt_zero, mul_zero, zero_smul, zero_sub]
      exact (neg_nonpos.mpr (smul_nonneg (by positivity) hp0)).trans
        (add_nonneg (smul_nonneg hα.le hu) (smul_nonneg (inv_pos.mpr hα).le hv))
    · push Not at hzero
      have hn1_ge : (1 : ℝ) / N ≤ n₁ :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hzero.1) hNpos.le
      have hn2_ge : (1 : ℝ) / N ≤ n₂ :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ N - 1 - k)) hNpos.le
      have hsum_le : n₁ + n₂ ≤ 1 := by
        rw [show n₁ + n₂ = (k + ((N - 1 - k : ℕ) : ℝ)) / N from (add_div _ _ _).symm,
          cast_sub_one_sub hk]
        exact (div_le_one hNpos).mpr (by linarith)
      have h2sqrt_le : 2 * Real.sqrt (n₁ * n₂) ≤ 1 := by
        have hmul : Real.sqrt (n₁ * n₂) = Real.sqrt n₁ * Real.sqrt n₂ :=
          Real.sqrt_mul (by positivity) _
        nlinarith [sq_nonneg (Real.sqrt n₁ - Real.sqrt n₂),
          Real.sq_sqrt (by positivity : 0 ≤ n₁), Real.sq_sqrt (by positivity : 0 ≤ n₂)]
      obtain ⟨hu_lb, hv_lb⟩ := partition_bounds hw hk
      have hcomb : (2 * Real.sqrt (n₁ * n₂)) • w - (2 * N : ℝ) • p_k ≤ w - (N : ℝ) • p_k :=
        sub_le_sub ((smul_le_smul_right_of_nonneg h2sqrt_le hw0).trans_eq (one_smul _ _))
          (smul_le_smul_right_of_nonneg (by linarith) hp0)
      have hscale : ∀ {x : F} {n r : ℝ}, (1 : ℝ) / (N : ℝ) ≤ n → n • w - p_k ≤ x →
          0 ≤ x → (N : ℝ) ≤ r → w - (N : ℝ) • p_k ≤ r • x := fun hn hx hx0 hr ↦ by
        have hN_x := smul_le_smul_of_nonneg_left
          ((sub_le_sub_right (smul_le_smul_right_of_nonneg hn hw0) p_k).trans hx) hNpos.le
        rw [smul_sub, smul_smul, mul_one_div_cancel hNpos.ne', one_smul] at hN_x
        exact hN_x.trans (smul_le_smul_right_of_nonneg hr hx0)
      rcases lt_or_ge α (1 / (N : ℝ)) with hlow | hge_low
      · have hinv : (N : ℝ) ≤ α⁻¹ := by rw [le_inv_comm₀ hNpos hα, inv_eq_one_div]; exact hlow.le
        exact hcomb.trans ((hscale hn2_ge hv_lb hv hinv).trans
          (le_add_of_nonneg_left (smul_nonneg hα.le hu)))
      · rcases lt_or_ge (N : ℝ) α with hhigh | hle_high
        · exact hcomb.trans ((hscale hn1_ge hu_lb hu hhigh.le).trans
            (le_add_of_nonneg_right (smul_nonneg (inv_pos.mpr hα).le hv)))
        · have hinv_le : α⁻¹ ≤ (N : ℝ) := by
            rw [inv_le_comm₀ hα hNpos, inv_eq_one_div]; exact hge_low
          have hmid : ∀ {x : F} {n r : ℝ}, 0 ≤ r → r ≤ (N : ℝ) → n • w - p_k ≤ x →
              (r * n) • w - (N : ℝ) • p_k ≤ r • x := by
            intro x n r hr0 hrN hx
            refine (sub_le_sub_left (smul_le_smul_right_of_nonneg hrN hp0) _).trans ?_
            simpa [smul_sub, smul_smul] using smul_le_smul_of_nonneg_left hx hr0
          have hamgm : 2 * Real.sqrt (n₁ * n₂) ≤ α * n₁ + α⁻¹ * n₂ := by
            have hprod : Real.sqrt (α * n₁) * Real.sqrt (α⁻¹ * n₂) = Real.sqrt (n₁ * n₂) := by
              rw [← Real.sqrt_mul (by positivity), mul_mul_mul_comm,
                mul_inv_cancel₀ hα.ne', one_mul]
            nlinarith [sq_nonneg (Real.sqrt (α * n₁) - Real.sqrt (α⁻¹ * n₂)),
              Real.sq_sqrt (by positivity : 0 ≤ α * n₁),
              Real.sq_sqrt (by positivity : 0 ≤ α⁻¹ * n₂)]
          calc (2 * Real.sqrt (n₁ * n₂)) • w - (2 * N : ℝ) • p_k
              ≤ (α * n₁ + α⁻¹ * n₂) • w - (2 * N : ℝ) • p_k :=
                sub_le_sub_right (smul_le_smul_right_of_nonneg hamgm hw0) _
            _ = ((α * n₁) • w - (N : ℝ) • p_k) + ((α⁻¹ * n₂) • w - (N : ℝ) • p_k) := by
                rw [add_smul, show (2 * N : ℝ) = (N : ℝ) + N by ring, add_smul]; abel
            _ ≤ α • u + α⁻¹ • v :=
                add_le_add (hmid hα.le hle_high hu_lb) (hmid (inv_pos.mpr hα).le hinv_le hv_lb)
  have hhalf := smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf
  simpa [mul_assoc, show (2 : ℝ)⁻¹ * (2 * Real.sqrt (n₁ * n₂)) = Real.sqrt (n₁ * n₂) by ring,
    show (2 : ℝ)⁻¹ * (2 * (N : ℝ)) = N by ring] using hhalf

private lemma sqMean_geomMean_upper_bound {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) (θ : ℝ) :
    let p : F := (u + v) + Real.sqrt 2 • geomMean u v
    let q : F := (u + v) - Real.sqrt 2 • geomMean u v
    Real.cos θ • u + Real.sin θ • v ≤ geomMean p q := by
  intro p q
  have hgm0 : 0 ≤ geomMean u v := geomMean_nonneg hu hv
  have hpq_nonneg : 0 ≤ p ∧ 0 ≤ q := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2gm : (2 : ℝ) • geomMean u v ≤ u + v := by
      have havg := smul_le_smul_of_nonneg_left (geomMean_le_avg hu hv) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at havg
    exact ⟨add_nonneg (add_nonneg hu hv) (smul_nonneg (Real.sqrt_nonneg _) hgm0),
      sub_nonneg.mpr ((smul_le_smul_right_of_nonneg hsqrt2_le hgm0).trans h2gm)⟩
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h2 : (2 : ℝ) • (Real.cos θ • u + Real.sin θ • v) ≤ (2 : ℝ) • geomMean p q := by
    refine (isGLB_geomMeanSet_two_smul_geomMean hpq_nonneg.1 hpq_nonneg.2).2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have htp : t • p + t⁻¹ • q =
        (t + t⁻¹) • (u + v) + (Real.sqrt 2 * (t - t⁻¹)) • geomMean u v := by
      simp only [p, q, smul_add, smul_sub, add_smul, mul_sub, sub_smul, smul_smul]
      rw [mul_comm t (Real.sqrt 2), mul_comm t⁻¹ (Real.sqrt 2)]
      abel
    rw [htp]
    rcases le_or_gt 1 t with ht1 | ht1
    · have h2S : 2 ≤ t + t⁻¹ := two_le_add_inv ht
      have hterm0 : 0 ≤ (Real.sqrt 2 * (t - t⁻¹)) • geomMean u v :=
        smul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (sub_nonneg.mpr ((inv_le_one_of_one_le₀ ht1).trans ht1))) hgm0
      rw [smul_add, smul_smul, smul_smul, smul_add (t + t⁻¹)]
      exact (add_le_add (smul_le_smul_right_of_nonneg (by linarith) hu)
        (smul_le_smul_right_of_nonneg (by linarith) hv)).trans (le_add_of_nonneg_right hterm0)
    · set S : ℝ := t + t⁻¹
      set D : ℝ := t⁻¹ - t
      have hD_pos : 0 < D := sub_pos.mpr (ht1.trans ((one_lt_inv₀ ht).mpr ht1))
      have hS_gt2 : 2 < S := two_lt_add_inv ht ht1
      have hSc : 0 < S - 2 * Real.cos θ := by linarith
      have hD2 : D ^ 2 = S ^ 2 - 4 := by
        have hprod : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
        dsimp [D, S]; nlinarith [hprod]
      have halg : (1 / 2 : ℝ) * D ^ 2 ≤ (S - 2 * Real.cos θ) * (S - 2 * Real.sin θ) := by
        nlinarith [hD2, Real.cos_sq_add_sin_sq θ, sq_nonneg (S - 2 * (Real.cos θ + Real.sin θ))]
      set k : ℝ := (Real.sqrt 2 / 2) * D
      have hk_pos : 0 < k := mul_pos (by positivity) hD_pos
      have hk2 : k ^ 2 = (1 / 2 : ℝ) * D ^ 2 := by
        dsimp [k]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      set α : ℝ := (S - 2 * Real.cos θ) / k
      have hα_pos : 0 < α := div_pos hSc hk_pos
      have hkα_inv : k * α⁻¹ ≤ S - 2 * Real.sin θ := by
        rw [show α⁻¹ = k / (S - 2 * Real.cos θ) from inv_div _ _,
          show k * (k / (S - 2 * Real.cos θ)) = k ^ 2 / (S - 2 * Real.cos θ) by ring, hk2]
        exact (div_le_iff₀ hSc).mpr (by linarith)
      have hgm_bound : (2 : ℝ) • geomMean u v ≤ α • u + α⁻¹ • v := by
        have h := smul_le_smul_of_nonneg_left (geomMean_le_half_smul_add hu hv hα_pos)
          (by norm_num : (0 : ℝ) ≤ 2)
        rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h
      have hk_gm : (Real.sqrt 2 * D) • geomMean u v ≤
          (S - 2 * Real.cos θ) • u + (S - 2 * Real.sin θ) • v := by
        have hmul := smul_le_smul_of_nonneg_left hgm_bound hk_pos.le
        rw [smul_smul, smul_add, smul_smul, smul_smul,
          show k * 2 = Real.sqrt 2 * D by dsimp [k]; ring, mul_div_cancel₀ _ hk_pos.ne'] at hmul
        exact hmul.trans (add_le_add_right (smul_le_smul_right_of_nonneg hkα_inv hv) _)
      have hrearr : (2 : ℝ) • (Real.cos θ • u + Real.sin θ • v) +
          (Real.sqrt 2 * D) • geomMean u v ≤ S • (u + v) := by
        calc (2 : ℝ) • (Real.cos θ • u + Real.sin θ • v) + (Real.sqrt 2 * D) • geomMean u v
            ≤ (2 * Real.cos θ) • u + (2 * Real.sin θ) • v +
                ((S - 2 * Real.cos θ) • u + (S - 2 * Real.sin θ) • v) := by
              rw [smul_add, smul_smul, smul_smul]; exact add_le_add_right hk_gm _
          _ = S • (u + v) := by simp only [smul_add, sub_smul]; abel
      refine (le_sub_iff_add_le.mpr hrearr).trans_eq ?_
      rw [sub_eq_add_neg, ← neg_smul]; congr 2; dsimp [D]; ring
  exact (OrderIso.smulRight (by norm_num : (0 : ℝ) < 2)).le_iff_le.mp h2

omit [IsGeomMeanClosed F] in
private lemma sqMean_band_rk_le {u v b : F} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : b ∈ upperBounds (sqMeanPosSet u v)) {N k : ℕ} (hklt : k < N) :
    let w : F := u + v
    let p_k : F := (((k : ℝ) / N) • w - u)⁺ ⊔ (u - (((k + 1 : ℝ) / N) • w))⁺
    let t_k : ℝ := ((k : ℝ) + 1 / 2) / N
    Real.sqrt (t_k ^ 2 + (1 - t_k) ^ 2) • w ≤ b + ((1 : ℝ) / (N : ℝ)) • w + (2 : ℝ) • p_k := by
  intro w p_k t_k
  have hw0 : 0 ≤ w := add_nonneg hu hv
  have hp_k0 : 0 ≤ p_k := le_sup_of_le_left (posPart_nonneg _)
  have hNpos_r : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t_k := by positivity
  have ht1 : t_k < 1 := (div_lt_one hNpos_r).mpr (by
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hklt
    linarith)
  set r_k : ℝ := Real.sqrt (t_k ^ 2 + (1 - t_k) ^ 2)
  have hr_pos : 0 < r_k := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos ht0, sq_nonneg (1 - t_k)])
  have hr_sq : r_k ^ 2 = t_k ^ 2 + (1 - t_k) ^ 2 := Real.sq_sqrt (by positivity)
  set θ_k : ℝ := Real.arccos (t_k / r_k)
  have hcos_eq : Real.cos θ_k = t_k / r_k :=
    Real.cos_arccos (by linarith [div_nonneg ht0.le hr_pos.le])
      ((div_le_one hr_pos).mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))))
  have hsin_eq : Real.sin θ_k = (1 - t_k) / r_k := by
    rw [Real.sin_arccos, div_pow, one_sub_div (sq_pos_of_pos hr_pos).ne',
      show r_k ^ 2 - t_k ^ 2 = (1 - t_k) ^ 2 by rw [hr_sq]; ring, ← div_pow,
      Real.sqrt_sq (div_nonneg (sub_pos.mpr ht1).le hr_pos.le)]
  obtain ⟨hu_p, hv_p⟩ := partition_bounds (rfl : u + v = w) hklt
  have hu_lb : (t_k - 1 / (2 * (N : ℝ))) • w - p_k ≤ u := by
    rwa [show t_k - 1 / (2 * (N : ℝ)) = (k : ℝ) / N by dsimp [t_k]; field_simp; ring]
  have hv_lb : (1 - t_k - 1 / (2 * (N : ℝ))) • w - p_k ≤ v := by
    rwa [show 1 - t_k - 1 / (2 * (N : ℝ)) = ((N - 1 - k : ℕ) : ℝ) / N by
      dsimp [t_k]; rw [cast_sub_one_sub hklt]; field_simp; ring]
  have hcomb := (add_le_add
    (smul_le_smul_of_nonneg_left hu_lb (by rw [hcos_eq]; positivity))
    (smul_le_smul_of_nonneg_left hv_lb
      (by rw [hsin_eq]; exact div_nonneg (sub_pos.mpr ht1).le hr_pos.le))).trans
    (hb ⟨θ_k, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by positivity)⟩, rfl⟩)
  have hcoeff : Real.cos θ_k * t_k + Real.sin θ_k * (1 - t_k) = r_k := by
    rw [hcos_eq, hsin_eq, show (t_k / r_k) * t_k + ((1 - t_k) / r_k) * (1 - t_k) =
      (t_k ^ 2 + (1 - t_k) ^ 2) / r_k by ring, ← hr_sq, sq, mul_div_cancel_right₀ _ hr_pos.ne']
  have hrew : Real.cos θ_k • ((t_k - 1 / (2 * (N : ℝ))) • w - p_k) +
      Real.sin θ_k • ((1 - t_k - 1 / (2 * (N : ℝ))) • w - p_k) =
      r_k • w - ((Real.cos θ_k + Real.sin θ_k) / (2 * (N : ℝ))) • w -
        (Real.cos θ_k + Real.sin θ_k) • p_k := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, add_smul (Real.cos θ_k) (Real.sin θ_k) p_k]
    have hw_id : (Real.cos θ_k * (t_k - 1 / (2 * (N : ℝ)))) • w +
        (Real.sin θ_k * (1 - t_k - 1 / (2 * (N : ℝ)))) • w =
        r_k • w - ((Real.cos θ_k + Real.sin θ_k) / (2 * (N : ℝ))) • w := by
      rw [← add_smul, ← sub_smul]; congr 1; rw [← hcoeff]; ring
    rw [← hw_id]; abel
  rw [hrew] at hcomb
  have hcs2 : Real.cos θ_k + Real.sin θ_k ≤ 2 := by
    linarith [Real.cos_le_one θ_k, Real.sin_le_one θ_k]
  have hw_err : ((Real.cos θ_k + Real.sin θ_k) / (2 * (N : ℝ))) • w ≤ ((1 : ℝ) / (N : ℝ)) • w :=
    smul_le_smul_right_of_nonneg
      ((div_le_div_iff₀ (by positivity) hNpos_r).mpr (by nlinarith)) hw0
  have htot' := sub_le_iff_le_add.mp (sub_le_iff_le_add.mp
    ((sub_le_sub (sub_le_sub_left hw_err _)
      (smul_le_smul_right_of_nonneg hcs2 hp_k0)).trans hcomb))
  rwa [add_right_comm] at htot'

private lemma geomMean_sqMean_band_step {u v b : F} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : b ∈ upperBounds (sqMeanPosSet u v)) {N : ℕ} (hN2 : 2 ≤ N) {k : ℕ} (hklt : k < N) :
    let w : F := u + v
    let p : F := w + Real.sqrt 2 • geomMean u v
    let q : F := w - Real.sqrt 2 • geomMean u v
    let p_k : F := (((k : ℝ) / N) • w - u)⁺ ⊔ (u - (((k + 1 : ℝ) / N) • w))⁺
    (geomMean p q - b - (3 / Real.sqrt N) • w)⁺ ≤ (2 * N + 2 : ℝ) • p_k := by
  intro w p q p_k
  have hw0 : 0 ≤ w := add_nonneg hu hv
  have hgm0 : 0 ≤ geomMean u v := geomMean_nonneg hu hv
  have hp0 : 0 ≤ p := add_nonneg hw0 (smul_nonneg (Real.sqrt_nonneg _) hgm0)
  have hq0 : 0 ≤ q := by
    have havg := smul_le_smul_of_nonneg_left (geomMean_le_avg hu hv) (by norm_num : (0 : ℝ) ≤ 2)
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at havg
    exact sub_nonneg.mpr ((smul_le_smul_right_of_nonneg
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hgm0).trans havg)
  have hNpos_r : (0 : ℝ) < N := by positivity
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos_r
  have hp_k0 : 0 ≤ p_k := le_sup_of_le_left (posPart_nonneg _)
  refine (posPart_le_iff_le_of_nonneg (smul_nonneg (by positivity) hp_k0)).mpr ?_
  set t_k : ℝ := ((k : ℝ) + 1 / 2) / N
  have ht0 : 0 < t_k := by positivity
  have ht1 : t_k < 1 := (div_lt_one hNpos_r).mpr (by
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hklt
    linarith)
  set m_k : ℝ := Real.sqrt (t_k * (1 - t_k))
  set r_k : ℝ := Real.sqrt (t_k ^ 2 + (1 - t_k) ^ 2)
  set τ_k : ℝ := Real.sqrt ((1 - Real.sqrt 2 * m_k) / (1 + Real.sqrt 2 * m_k))
  obtain ⟨hτ_pos, hr_pos, hτ_sum, hτ_diff, hτ_le2⟩ := tau_identities ht0 ht1
  have hr_sq : r_k ^ 2 = t_k ^ 2 + (1 - t_k) ^ 2 := Real.sq_sqrt (by positivity)
  set n₁ : ℝ := (k : ℝ) / N
  set n₂ : ℝ := ((N - 1 - k : ℕ) : ℝ) / N
  have hgm_pq : geomMean p q ≤ ((τ_k + τ_k⁻¹) / 2) • w -
      (Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) • geomMean u v := by
    refine (geomMean_le_half_smul_add hp0 hq0 hτ_pos).trans_eq ?_
    have h1 : (2 : ℝ)⁻¹ • (τ_k • p + τ_k⁻¹ • q) =
        ((2 : ℝ)⁻¹ * τ_k + (2 : ℝ)⁻¹ * τ_k⁻¹) • w +
          ((2 : ℝ)⁻¹ * (τ_k * Real.sqrt 2) - (2 : ℝ)⁻¹ * (τ_k⁻¹ * Real.sqrt 2)) • geomMean u v := by
      simp only [p, q, smul_add, smul_sub, smul_smul, add_smul, sub_smul]; abel
    rw [h1, show (2 : ℝ)⁻¹ * τ_k + (2 : ℝ)⁻¹ * τ_k⁻¹ = (τ_k + τ_k⁻¹) / 2 by ring,
      show (2 : ℝ)⁻¹ * (τ_k * Real.sqrt 2) - (2 : ℝ)⁻¹ * (τ_k⁻¹ * Real.sqrt 2) =
        -(Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) by ring, neg_smul, ← sub_eq_add_neg]
  have hgm_w : geomMean p q ≤
      (1 / r_k - (2 * m_k / r_k) * Real.sqrt (n₁ * n₂)) • w + (2 * N : ℝ) • p_k := by
    have hsub_gm : -(Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) • geomMean u v ≤
        -(Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) • (Real.sqrt (n₁ * n₂) • w - (N : ℝ) • p_k) := by
      rw [neg_smul, neg_smul, neg_le_neg_iff]
      exact smul_le_smul_of_nonneg_left (geomMean_band_lower_bound hu hv rfl hN2 hklt)
        (by rw [hτ_diff]; positivity)
    have hgm_pq' : geomMean p q ≤
        ((τ_k + τ_k⁻¹) / 2) • w + -(Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) • geomMean u v := by
      simpa [sub_eq_add_neg, neg_smul] using hgm_pq
    have hstep := hgm_pq'.trans (add_le_add_right hsub_gm _)
    rw [show ((τ_k + τ_k⁻¹) / 2) • w +
        -(Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) • (Real.sqrt (n₁ * n₂) • w - (N : ℝ) • p_k) =
        (1 / r_k - (2 * m_k / r_k) * Real.sqrt (n₁ * n₂)) • w +
          ((Real.sqrt 2 * (τ_k⁻¹ - τ_k) / 2) * N) • p_k by
      rw [hτ_sum, hτ_diff, neg_smul, smul_sub, smul_smul, smul_smul, sub_smul]; abel] at hstep
    exact hstep.trans (add_le_add_right (smul_le_smul_right_of_nonneg
      (mul_le_mul_of_nonneg_right (hτ_diff ▸ hτ_le2) hNpos_r.le) hp_k0) _)
  have hm_diff : m_k - Real.sqrt (n₁ * n₂) ≤ 1 / Real.sqrt N := by
    have hdiff_eq : t_k * (1 - t_k) - n₁ * n₂ = (2 * (N : ℝ) - 1) / (4 * (N : ℝ) ^ 2) := by
      dsimp [t_k, n₁, n₂]; rw [cast_sub_one_sub hklt]; field_simp; ring
    have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hn_le : n₁ * n₂ ≤ t_k * (1 - t_k) :=
      sub_nonneg.mp (by rw [hdiff_eq]; exact div_nonneg (by linarith) (by positivity))
    have hprod_diff : t_k * (1 - t_k) - n₁ * n₂ ≤ 1 / N := by
      rw [hdiff_eq, div_le_div_iff₀ (by positivity) hNpos_r]; nlinarith
    exact (sqrt_sub_sqrt_le_sqrt_sub (by positivity) hn_le).trans
      ((Real.sqrt_le_sqrt hprod_diff).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]))
  have hcoeff_w : 1 / r_k - (2 * m_k / r_k) * Real.sqrt (n₁ * n₂) ≤ r_k + 2 / Real.sqrt N := by
    have h1 : 1 - 2 * m_k ^ 2 = r_k ^ 2 := by rw [Real.sq_sqrt (by positivity), hr_sq]; ring
    have h_id : 1 / r_k - (2 * m_k / r_k) * Real.sqrt (n₁ * n₂) =
        r_k + (2 * m_k / r_k) * (m_k - Real.sqrt (n₁ * n₂)) := by
      rw [show 1 / r_k - (2 * m_k / r_k) * Real.sqrt (n₁ * n₂) =
        (1 - 2 * m_k ^ 2) / r_k + (2 * m_k / r_k) * (m_k - Real.sqrt (n₁ * n₂)) by ring,
        h1, sq, mul_div_cancel_right₀ _ hr_pos.ne']
    rw [h_id]
    have h_err : (2 * m_k / r_k) * (m_k - Real.sqrt (n₁ * n₂)) ≤ 2 / Real.sqrt N := by
      rw [show (2 : ℝ) / Real.sqrt N = 2 * (1 / Real.sqrt N) by ring]
      rcases le_or_gt 0 (m_k - Real.sqrt (n₁ * n₂)) with hpos_d | hneg_d
      · exact mul_le_mul (hτ_diff ▸ hτ_le2) hm_diff hpos_d (by norm_num)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg_d.le).trans (by positivity)
    linarith
  have h1N_le : (1 : ℝ) / (N : ℝ) ≤ 1 / Real.sqrt N := by
    rw [div_le_div_iff₀ hNpos_r hsqrtN_pos, one_mul, one_mul]
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have htot : geomMean p q ≤ (b + ((1 : ℝ) / (N : ℝ)) • w + (2 : ℝ) • p_k) +
      (2 / Real.sqrt N) • w + (2 * N : ℝ) • p_k := by
    refine hgm_w.trans ((add_le_add_left (smul_le_smul_right_of_nonneg hcoeff_w hw0) _).trans ?_)
    rw [add_smul r_k]
    exact add_le_add_left (add_le_add_left (sqMean_band_rk_le hu hv hb hklt) _) _
  have hsum3 : (1 : ℝ) / (N : ℝ) + 2 / Real.sqrt N ≤ 3 / Real.sqrt N := by
    linarith [show (1 : ℝ) / Real.sqrt N + 2 / Real.sqrt N = 3 / Real.sqrt N by ring]
  have hbound : (b + ((1 : ℝ) / (N : ℝ)) • w + (2 : ℝ) • p_k) + (2 / Real.sqrt N) • w +
      (2 * N : ℝ) • p_k ≤ b + (3 / Real.sqrt N) • w + (2 * N + 2 : ℝ) • p_k := by
    have hL : (b + ((1 : ℝ) / (N : ℝ)) • w + (2 : ℝ) • p_k) + (2 / Real.sqrt N) • w +
        (2 * N : ℝ) • p_k =
        b + ((1 : ℝ) / (N : ℝ) + 2 / Real.sqrt N) • w + (2 * N + 2 : ℝ) • p_k := by
      rw [add_smul, show (2 * N + 2 : ℝ) = 2 + 2 * N by ring, add_smul]; abel
    rw [hL]
    exact add_le_add_left (add_le_add_right (smul_le_smul_right_of_nonneg hsum3 hw0) b) _
  exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ((htot.trans hbound).trans_eq (by abel)))

variable [IsArchimedeanLatticeGroup F]

/-- Explicit positive-cone geometric-mean representation of the square mean: for `0 ≤ u, v` in an
Archimedean geometric mean closed vector lattice, `geomMean p q` with
`p = (u + v) + √2 • geomMean u v` and `q = (u + v) - √2 • geomMean u v` is the least upper bound
of `sqMeanPosSet u v`. -/
theorem IsGeomMeanClosed.isLUB_sqMeanPosSet_geomMean {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB (sqMeanPosSet u v)
      (geomMean ((u + v) + Real.sqrt 2 • geomMean u v)
        ((u + v) - Real.sqrt 2 • geomMean u v)) := by
  set p : F := (u + v) + Real.sqrt 2 • geomMean u v
  set q : F := (u + v) - Real.sqrt 2 • geomMean u v
  set w : F := u + v
  have hw0 : 0 ≤ w := add_nonneg hu hv
  refine ⟨fun _ ⟨θ, _, hEq⟩ ↦ hEq ▸ sqMean_geomMean_upper_bound hu hv θ, fun b hb ↦ ?_⟩
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hw0 fun ε hε ↦ ?_
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 : ℝ) ((3 / ε) ^ 2))
  have hN2 : 2 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN_gt).le
  have hNpos : 0 < N := by omega
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
  have hinf0 : (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hNpos.ne')
      (fun k ↦ (((k : ℝ) / N) • w - u)⁺ ⊔ (u - (((k + 1 : ℝ) / N) • w))⁺) = 0 :=
    finset_inf_partition_eq_zero hu (le_add_of_nonneg_right hv) hNpos
  have hz_nonpos : (geomMean p q - b - (3 / Real.sqrt N) • w)⁺ ≤ 0 :=
    le_finset_inf_smul_zero hNpos hinf0 (by positivity) fun k hk ↦
      geomMean_sqMean_band_step hu hv hb hN2 (Finset.mem_range.mp hk)
  have hle_N : geomMean p q ≤ b + (3 / Real.sqrt N) • w :=
    sub_le_iff_le_add'.mp (by simpa using sub_le_iff_le_add.mp ((le_posPart _).trans hz_nonpos))
  have h3_lt : 3 / Real.sqrt N < ε := by
    have hlt_sqrt : 3 / ε < Real.sqrt N :=
      (Real.lt_sqrt (by positivity)).mpr (lt_of_le_of_lt (le_max_right _ _) hN_gt)
    exact (div_lt_iff₀ hsqrtN_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hlt_sqrt])
  exact hle_N.trans (add_le_add_right (smul_le_smul_right_of_nonneg h3_lt.le hw0) b)

/-- Every Archimedean geometric mean closed vector lattice is square mean closed. -/
instance IsGeomMeanClosed.toIsSqMeanClosed : IsSqMeanClosed F where
  exists_isLUB u v := ⟨_, (isLUB_sqMeanSet_abs_iff u v _).mpr
    (IsGeomMeanClosed.isLUB_sqMeanPosSet_geomMean (abs_nonneg u) (abs_nonneg v))⟩

/-- Explicit formula for `sqMean u v` in terms of `geomMean` on the positive cone of an
Archimedean geometric mean closed vector lattice. -/
theorem sqMean_eq_geomMean_of_nonneg {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sqMean u v = geomMean ((u + v) + Real.sqrt 2 • geomMean u v)
      ((u + v) - Real.sqrt 2 • geomMean u v) :=
  sqMean_eq_of_isLUB ((isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet hu hv).mpr
    (IsGeomMeanClosed.isLUB_sqMeanPosSet_geomMean hu hv))

end GeomToSq

/-! ### Biadditivity of the Geometric Mean (Azouzi–Boulabiar–Buskes Lemma 5.1) -/

section Biadditivity

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsGeomMeanClosed F]

private lemma geomMean_add_left_upper_bound {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos θ • geomMean a c + Real.sin θ • geomMean b c ≤ geomMean (a + b) c := by
  set cs : ℝ := Real.cos θ
  set sn : ℝ := Real.sin θ
  have hc0 : 0 ≤ cs := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs0 : 0 ≤ sn :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  have h2 : (2 : ℝ) • (cs • geomMean a c + sn • geomMean b c) ≤
      (2 : ℝ) • geomMean (a + b) c := by
    refine (isGLB_geomMeanSet_two_smul_geomMean (add_nonneg ha hb) hc).2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbd : ∀ {x : F} {r : ℝ}, 0 ≤ x → 0 ≤ r →
        (2 * r) • geomMean x c ≤ t • x + (r ^ 2 / t) • c := by
      intro x r hx hr
      rcases hr.eq_or_lt with rfl | hr_pos
      · simpa using smul_nonneg ht.le hx
      · have h := smul_le_smul_of_nonneg_left
          (geomMean_le_half_smul_add hx hc (div_pos ht hr_pos)) (by positivity : 0 ≤ 2 * r)
        rw [smul_smul, smul_add, smul_smul, smul_smul, inv_div] at h
        exact h.trans_eq (by congr 1 <;> (congr 1; field_simp))
    have hsum := add_le_add (hbd ha hc0) (hbd hb hs0)
    rw [← smul_smul, ← smul_smul, ← smul_add] at hsum
    refine hsum.trans_eq ?_
    rw [show (t • a + (cs ^ 2 / t) • c) + (t • b + (sn ^ 2 / t) • c) =
      (t • a + t • b) + ((cs ^ 2 / t) • c + (sn ^ 2 / t) • c) by abel,
      ← smul_add, ← add_smul, ← add_div, Real.cos_sq_add_sin_sq, one_div]
  exact (OrderIso.smulRight (by norm_num : (0 : ℝ) < 2)).le_iff_le.mp h2

variable [IsArchimedeanLatticeGroup F]

/-- **Biadditivity (left)**: `geomMean (a + b) c = sqMean (geomMean a c) (geomMean b c)` for
nonnegative elements `a, b, c` in an Archimedean geometric mean closed vector lattice. -/
theorem geomMean_add_left {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    geomMean (a + b) c = sqMean (geomMean a c) (geomMean b c) := by
  symm
  refine sqMean_eq_of_isLUB ((isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet (geomMean_nonneg ha hc)
    (geomMean_nonneg hb hc)).mpr
    ⟨fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ geomMean_add_left_upper_bound ha hb hc hθ, fun z hz ↦ ?_⟩)
  set w₁ : F := a + b
  have hw1_nonneg : 0 ≤ w₁ := add_nonneg ha hb
  have hgm_w0 : 0 ≤ geomMean w₁ c := geomMean_nonneg hw1_nonneg hc
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hgm_w0 fun ε hε ↦ ?_
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 : ℝ) (1 / ε))
  have hN2 : 2 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN_gt).le
  have hNpos : 0 < N := by omega
  have hNpos_r : (0 : ℝ) < N := by positivity
  set part : ℕ → F :=
    fun k ↦ (((k : ℝ) / N) • w₁ - a)⁺ ⊔ (a - (((k + 1 : ℝ) / N) • w₁))⁺
  have hinf0 : (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hNpos.ne') part = 0 :=
    finset_inf_partition_eq_zero ha (le_add_of_nonneg_right hb) hNpos
  set qN : ℝ := Real.sqrt ((N - 1 : ℝ) / N)
  have hN_sub1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hqN_le_z : qN • geomMean w₁ c ≤ z := by
    refine sub_nonpos.mp ((le_posPart _).trans
      (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hc fun δ hδ ↦ ?_))
    set θ : ℝ := δ⁻¹
    have hθ : 0 < θ := inv_pos.mpr hδ
    refine sub_nonpos.mp (le_finset_inf_smul_zero hNpos hinf0 hθ fun k hk ↦ ?_)
    have hklt : k < N := Finset.mem_range.mp hk
    set p_k : F := part k
    have hp_k0 : 0 ≤ p_k := le_sup_of_le_left (posPart_nonneg _)
    set t_k : ℝ := (k : ℝ) / N
    set s_k : ℝ := ((N - 1 - k : ℕ) : ℝ) / N
    have ht0 : 0 ≤ t_k := by positivity
    have hs0 : 0 ≤ s_k := by positivity
    have hts_sum : t_k + s_k = (N - 1 : ℝ) / N := by
      dsimp [t_k, s_k]; rw [cast_sub_one_sub hklt]; field_simp; ring
    have hS_pos : 0 < t_k + s_k := by rw [hts_sum]; exact div_pos hN_sub1_pos hNpos_r
    obtain ⟨ha_p, hb_p⟩ := partition_bounds (rfl : a + b = w₁) hklt
    have hgm_split : ∀ {u : F} {r : ℝ}, 0 ≤ u → 0 ≤ r → r • w₁ - p_k ≤ u →
        Real.sqrt r • geomMean w₁ c ≤ geomMean u c + geomMean p_k c := fun hu hr hle ↦ by
      rw [← geomMean_smul_left hr hw1_nonneg hc]
      exact (geomMean_mono (smul_nonneg hr hw1_nonneg) hc (sub_le_iff_le_add.mp hle) le_rfl).trans
        (geomMean_add_left_le hu hp_k0 hc)
    set x_k : ℝ := Real.sqrt (t_k / (t_k + s_k))
    have hx0 : 0 ≤ x_k := Real.sqrt_nonneg _
    have hx1 : x_k ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hS_pos).mpr (le_add_of_nonneg_right hs0))
    set θ_k : ℝ := Real.arccos x_k
    have hcos_eq : Real.cos θ_k = x_k := Real.cos_arccos (by linarith) hx1
    have hsin_eq : Real.sin θ_k = Real.sqrt (s_k / (t_k + s_k)) := by
      rw [Real.sin_arccos, Real.sq_sqrt (div_nonneg ht0 hS_pos.le),
        one_sub_div hS_pos.ne', add_sub_cancel_left]
    have hcomb_gm : qN • geomMean w₁ c ≤ z + (2 : ℝ) • geomMean p_k c := by
      have hcos0 : 0 ≤ Real.cos θ_k := by rw [hcos_eq]; exact hx0
      have hsin0 : 0 ≤ Real.sin θ_k := by rw [hsin_eq]; exact Real.sqrt_nonneg _
      have hsum := add_le_add
        (smul_le_smul_of_nonneg_left (hgm_split ha ht0 ha_p) hcos0)
        (smul_le_smul_of_nonneg_left (hgm_split hb hs0 hb_p) hsin0)
      have hcoeff : Real.cos θ_k * Real.sqrt t_k + Real.sin θ_k * Real.sqrt s_k = qN := by
        rw [hcos_eq, hsin_eq, show Real.sqrt (t_k / (t_k + s_k)) * Real.sqrt t_k =
            t_k / Real.sqrt (t_k + s_k) by
            rw [Real.sqrt_div ht0, div_mul_eq_mul_div, Real.mul_self_sqrt ht0],
          show Real.sqrt (s_k / (t_k + s_k)) * Real.sqrt s_k = s_k / Real.sqrt (t_k + s_k) by
            rw [Real.sqrt_div hs0, div_mul_eq_mul_div, Real.mul_self_sqrt hs0],
          ← add_div, Real.div_sqrt, hts_sum]
      calc qN • geomMean w₁ c
          = Real.cos θ_k • (Real.sqrt t_k • geomMean w₁ c) +
              Real.sin θ_k • (Real.sqrt s_k • geomMean w₁ c) := by
            rw [smul_smul, smul_smul, ← add_smul, hcoeff]
        _ ≤ (Real.cos θ_k • geomMean a c + Real.sin θ_k • geomMean b c) +
              (Real.cos θ_k + Real.sin θ_k) • geomMean p_k c := by
            refine hsum.trans_eq ?_; rw [smul_add, smul_add, add_smul]; abel
        _ ≤ z + (2 : ℝ) • geomMean p_k c :=
            add_le_add (hz ⟨θ_k, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hx0⟩, rfl⟩)
              (smul_le_smul_right_of_nonneg (by linarith [Real.cos_le_one θ_k, Real.sin_le_one θ_k])
                (geomMean_nonneg hp_k0 hc))
    have h2gm_le : (2 : ℝ) • geomMean p_k c ≤ θ • p_k + δ • c := by
      have h := smul_le_smul_of_nonneg_left (geomMean_le_half_smul_add hp_k0 hc hθ)
        (by norm_num : (0 : ℝ) ≤ 2)
      rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, show θ⁻¹ = δ by simp [θ]] at h
    exact sub_le_iff_le_add.mpr <|
      (posPart_le_iff_le_of_nonneg
        (add_nonneg (smul_nonneg hθ.le hp_k0) (smul_nonneg hδ.le hc))).mpr
        (sub_le_iff_le_add'.mpr (hcomb_gm.trans (add_le_add_right h2gm_le z)))
  have hqN_ge : ((N - 1 : ℝ) / N) ≤ qN :=
    Real.le_sqrt_of_sq_le (by
      have hle1 : (N - 1 : ℝ) / N ≤ 1 := (div_le_one hNpos_r).mpr (by linarith)
      nlinarith [div_nonneg hN_sub1_pos.le hNpos_r.le])
  have h1mqN : 1 - qN < ε := by
    have h1_lt : 1 / (N : ℝ) < ε := (div_lt_iff₀ hNpos_r).mpr <| by
      linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hN_gt)]
    have h1 : 1 - (N - 1 : ℝ) / N = 1 / N := by field_simp; ring
    linarith
  calc geomMean w₁ c = qN • geomMean w₁ c + (1 - qN) • geomMean w₁ c := by
        rw [← add_smul, add_sub_cancel, one_smul]
    _ ≤ z + ε • geomMean w₁ c :=
        add_le_add hqN_le_z (smul_le_smul_right_of_nonneg h1mqN.le hgm_w0)

/-- **Biadditivity (right)**: `geomMean a (b + c) = sqMean (geomMean a b) (geomMean a c)` for
nonnegative elements `a, b, c` in an Archimedean geometric mean closed vector lattice. -/
theorem geomMean_add_right {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    geomMean a (b + c) = sqMean (geomMean a b) (geomMean a c) := by
  rw [geomMean_comm a (b + c), geomMean_add_left hb hc ha, geomMean_comm b a, geomMean_comm c a]

end Biadditivity

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is a nontrivial Archimedean geometric mean closed vector lattice. -/
theorem isGeomMeanClosed_real : IsGeomMeanClosed ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is a nontrivial Archimedean geometric mean closed vector lattice. -/
theorem isGeomMeanClosed_real_prod : IsGeomMeanClosed (ℝ × ℝ) := inferInstance

/-- Positive witness: `ℝ` is a nontrivial Archimedean square mean closed vector lattice. -/
theorem isSqMeanClosed_real : IsSqMeanClosed ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is a nontrivial Archimedean square mean closed vector lattice. -/
theorem isSqMeanClosed_real_prod : IsSqMeanClosed (ℝ × ℝ) := inferInstance

/-- Real sequences `ℕ → ℝ` that are eventually affine: `f n = a * n + b` for all `n ≥ N`. -/
@[ext]
structure EventuallyAffineSeq where
  /-- Underlying sequence `ℕ → ℝ`. -/
  toFun : ℕ → ℝ
  /-- Eventual affine tail `∃ a b N, ∀ n ≥ N, toFun n = a * n + b`. -/
  eventually_affine : ∃ a b : ℝ, ∃ N : ℕ, ∀ n ≥ N, toFun n = a * (n : ℝ) + b

namespace EventuallyAffineSeq

/-- The underlying sequence map `EventuallyAffineSeq.toFun` is injective. -/
lemma toFun_injective : Function.Injective toFun := fun _ _ h ↦ EventuallyAffineSeq.ext h

private lemma eventually_affine_linear {f g : ℕ → ℝ} (c d : ℝ)
    (hf : ∃ a₁ b₁ : ℝ, ∃ N₁ : ℕ, ∀ n ≥ N₁, f n = a₁ * (n : ℝ) + b₁)
    (hg : ∃ a₂ b₂ : ℝ, ∃ N₂ : ℕ, ∀ n ≥ N₂, g n = a₂ * (n : ℝ) + b₂) :
    ∃ a b : ℝ, ∃ N : ℕ, ∀ n ≥ N, c * f n + d * g n = a * (n : ℝ) + b := by
  obtain ⟨a₁, b₁, N₁, h₁⟩ := hf; obtain ⟨a₂, b₂, N₂, h₂⟩ := hg
  exact ⟨c * a₁ + d * a₂, c * b₁ + d * b₂, max N₁ N₂, fun n hn ↦ by
    rw [h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)]; ring⟩

/-- Pointwise zero sequence. -/
instance instZero : Zero EventuallyAffineSeq := ⟨⟨0, ⟨0, 0, 0, fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise addition of eventually affine sequences. -/
instance instAdd : Add EventuallyAffineSeq := ⟨fun f g ↦ ⟨f.toFun + g.toFun, by
  simpa [Pi.add_apply] using eventually_affine_linear 1 1 f.eventually_affine g.eventually_affine⟩⟩

/-- Pointwise negation of eventually affine sequences. -/
instance instNeg : Neg EventuallyAffineSeq := ⟨fun f ↦ ⟨-f.toFun, by
  simpa [Pi.neg_apply] using
    eventually_affine_linear (-1) 0 f.eventually_affine f.eventually_affine⟩⟩

/-- Pointwise subtraction of eventually affine sequences. -/
instance instSub : Sub EventuallyAffineSeq := ⟨fun f g ↦ ⟨f.toFun - g.toFun, by
  simpa [Pi.sub_apply, sub_eq_add_neg] using
    eventually_affine_linear 1 (-1) f.eventually_affine g.eventually_affine⟩⟩

/-- Real scalar multiplication on `EventuallyAffineSeq`. -/
instance instSMulReal : SMul ℝ EventuallyAffineSeq := ⟨fun c f ↦ ⟨c • f.toFun, by
  simpa [Pi.smul_apply] using eventually_affine_linear c 0 f.eventually_affine f.eventually_affine⟩⟩

/-- Natural-number scalar multiplication on `EventuallyAffineSeq`. -/
instance instSMulNat : SMul ℕ EventuallyAffineSeq := ⟨fun k f ↦ (k : ℝ) • f⟩

/-- Integer scalar multiplication on `EventuallyAffineSeq`. -/
instance instSMulInt : SMul ℤ EventuallyAffineSeq := ⟨fun k f ↦ (k : ℝ) • f⟩

/-- Additive commutative group structure on `EventuallyAffineSeq`. -/
instance instAddCommGroup : AddCommGroup EventuallyAffineSeq :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f k ↦ by ext n; change (k : ℝ) * f.toFun n = k • f.toFun n; simp)
    (fun f k ↦ by ext n; change (k : ℝ) * f.toFun n = k • f.toFun n; simp)

/-- Real vector space structure on `EventuallyAffineSeq`. -/
instance instModuleReal : Module ℝ EventuallyAffineSeq :=
  toFun_injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp, grind =] lemma zero_toFun (n : ℕ) : (0 : EventuallyAffineSeq).toFun n = 0 := rfl

@[simp, grind =] lemma add_toFun (f g : EventuallyAffineSeq) (n : ℕ) :
    (f + g).toFun n = f.toFun n + g.toFun n := rfl

@[simp, grind =] lemma neg_toFun (f : EventuallyAffineSeq) (n : ℕ) :
    (-f).toFun n = -f.toFun n := rfl

@[simp, grind =] lemma sub_toFun (f g : EventuallyAffineSeq) (n : ℕ) :
    (f - g).toFun n = f.toFun n - g.toFun n := rfl

@[simp, grind =] lemma smul_toFun (c : ℝ) (f : EventuallyAffineSeq) (n : ℕ) :
    (c • f).toFun n = c * f.toFun n := rfl

@[simp, grind =] lemma nsmul_toFun (k : ℕ) (f : EventuallyAffineSeq) (n : ℕ) :
    (k • f).toFun n = (k : ℝ) * f.toFun n := rfl

private lemma eventually_affine_max_of_lt {f g : ℕ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} {N₁ N₂ : ℕ}
    (h₁ : ∀ n ≥ N₁, f n = a₁ * (n : ℝ) + b₁) (h₂ : ∀ n ≥ N₂, g n = a₂ * (n : ℝ) + b₂)
    (hlt : a₁ < a₂) :
    ∃ a b : ℝ, ∃ N : ℕ, ∀ n ≥ N, max (f n) (g n) = a * (n : ℝ) + b := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((b₁ - b₂) / (a₂ - a₁))
  refine ⟨a₂, b₂, max (max N₁ N₂) M, fun n hn ↦ ?_⟩
  have h1 := h₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have h2 := h₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hmul : b₁ - b₂ < (n : ℝ) * (a₂ - a₁) :=
    (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  rw [max_eq_right (by linarith), h2]

private lemma eventually_affine_max {f g : ℕ → ℝ}
    (hf : ∃ a₁ b₁ : ℝ, ∃ N₁ : ℕ, ∀ n ≥ N₁, f n = a₁ * (n : ℝ) + b₁)
    (hg : ∃ a₂ b₂ : ℝ, ∃ N₂ : ℕ, ∀ n ≥ N₂, g n = a₂ * (n : ℝ) + b₂) :
    ∃ a b : ℝ, ∃ N : ℕ, ∀ n ≥ N, max (f n) (g n) = a * (n : ℝ) + b := by
  obtain ⟨a₁, b₁, N₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, N₂, h₂⟩ := hg
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact eventually_affine_max_of_lt h₁ h₂ hlt
  · rcases le_total b₁ b₂ with hb | hb
    · exact ⟨a₁, b₂, max N₁ N₂, fun n hn ↦ by
        have h1 := h₁ n ((le_max_left _ _).trans hn)
        have h2 := h₂ n ((le_max_right _ _).trans hn)
        rw [max_eq_right (by linarith), h2]⟩
    · exact ⟨a₁, b₁, max N₁ N₂, fun n hn ↦ by
        have h1 := h₁ n ((le_max_left _ _).trans hn)
        have h2 := h₂ n ((le_max_right _ _).trans hn)
        rw [max_eq_left (by linarith), h1]⟩
  · simpa only [max_comm] using eventually_affine_max_of_lt h₂ h₁ hgt

/-- Pointwise join of eventually affine sequences. -/
instance instMax : Max EventuallyAffineSeq :=
  ⟨fun f g ↦ ⟨f.toFun ⊔ g.toFun,
    by exact eventually_affine_max f.eventually_affine g.eventually_affine⟩⟩

/-- Pointwise meet of eventually affine sequences. -/
instance instMin : Min EventuallyAffineSeq :=
  ⟨fun f g ↦ ⟨f.toFun ⊓ g.toFun, by
    obtain ⟨a, b, N, h⟩ := eventually_affine_max (-f).eventually_affine (-g).eventually_affine
    refine ⟨-a, -b, N, fun n hn ↦ ?_⟩
    have hmax : max (-f.toFun n) (-g.toFun n) = a * (n : ℝ) + b := h n hn
    change min (f.toFun n) (g.toFun n) = -a * (n : ℝ) + -b
    rw [show min (f.toFun n) (g.toFun n) = -max (-f.toFun n) (-g.toFun n) by
      rw [max_neg_neg, neg_neg], hmax]; ring⟩⟩

/-- Pointwise partial order on `EventuallyAffineSeq`. -/
instance instPartialOrder : PartialOrder EventuallyAffineSeq :=
  PartialOrder.lift toFun toFun_injective

/-- Pointwise lattice structure on `EventuallyAffineSeq`. -/
instance instLattice : Lattice EventuallyAffineSeq :=
  toFun_injective.lattice toFun .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] lemma sup_toFun (f g : EventuallyAffineSeq) (n : ℕ) :
    (f ⊔ g).toFun n = max (f.toFun n) (g.toFun n) := rfl

@[simp, grind =] lemma inf_toFun (f g : EventuallyAffineSeq) (n : ℕ) :
    (f ⊓ g).toFun n = min (f.toFun n) (g.toFun n) := rfl

lemma le_iff (f g : EventuallyAffineSeq) :
    f ≤ g ↔ ∀ n : ℕ, f.toFun n ≤ g.toFun n := Iff.rfl

/-- `EventuallyAffineSeq` is an ordered additive monoid. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid EventuallyAffineSeq where
  add_le_add_left _ _ h c n := add_le_add_left (h n) (c.toFun n)

/-- Nonnegative scalar multiplication is monotone on `EventuallyAffineSeq`. -/
instance instPosSMulMono : PosSMulMono ℝ EventuallyAffineSeq :=
  ⟨fun _ hr _ _ h n ↦ mul_le_mul_of_nonneg_left (h n) hr⟩

/-- `EventuallyAffineSeq` is Archimedean. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup EventuallyAffineSeq :=
  ⟨fun _ _ hx hy hbound ↦ by
    ext n
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hx n) (hy n) fun k ↦ by
      simpa [nsmul_eq_mul] using hbound k n⟩

/-- `EventuallyAffineSeq` is nontrivial. -/
instance instNontrivial : Nontrivial EventuallyAffineSeq :=
  ⟨⟨0, ⟨fun _ ↦ 1, ⟨0, 1, 0, fun _ _ ↦ by simp⟩⟩, fun h ↦ by
    have h0 := congrArg (fun f : EventuallyAffineSeq ↦ f.toFun 0) h; simp at h0⟩⟩

end EventuallyAffineSeq

/-- Negative witness: `EventuallyAffineSeq` is a nontrivial Archimedean vector lattice that is
not square mean closed. -/
theorem not_isSqMeanClosed_eventuallyAffineSeq : ¬ IsSqMeanClosed EventuallyAffineSeq := by
  intro hSMC
  let u : EventuallyAffineSeq := ⟨fun n ↦ (n : ℝ), ⟨1, 0, 0, fun _ _ ↦ by ring⟩⟩
  let v : EventuallyAffineSeq := ⟨fun _ ↦ 1, ⟨0, 1, 0, fun _ _ ↦ by ring⟩⟩
  obtain ⟨g, hg⟩ := hSMC.exists_isLUB u v
  obtain ⟨a, b, N, htail⟩ := g.eventually_affine
  have hn_le_g : ∀ n : ℕ, (n : ℝ) ≤ g.toFun n := fun n ↦ by
    simpa [u, v] using hg.1 ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩ n
  have ha_ge : 1 ≤ a := by
    by_contra ha_lt; push Not at ha_lt
    obtain ⟨M, hM⟩ := exists_nat_gt (b / (1 - a))
    have hmul : b < ((max N M : ℕ) : ℝ) * (1 - a) :=
      (div_lt_iff₀ (sub_pos.mpr ha_lt)).mp (hM.trans_le (Nat.cast_le.mpr (le_max_right N M)))
    linarith [htail (max N M) (le_max_left _ _), hn_le_g (max N M)]
  have hsplice : ∀ (a' b' : ℝ) (M : ℕ),
      (∀ n ≥ M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Real.cos θ * (n : ℝ) + Real.sin θ ≤ a' * (n : ℝ) + b') →
      g.toFun M ≤ a' * (M : ℝ) + b' := by
    intro a' b' M hbd
    let h : EventuallyAffineSeq := ⟨fun n ↦ if n < M then g.toFun n else a' * (n : ℝ) + b',
      ⟨a', b', M, fun n hn ↦ by simp [not_lt.mpr hn]⟩⟩
    have h_ub : h ∈ upperBounds (sqMeanSet u v) := by
      rintro _ ⟨θ, hθ, rfl⟩ n
      by_cases hn : n < M
      · simpa [h, hn] using hg.1 ⟨θ, hθ, rfl⟩ n
      · simpa [h, hn, u, v] using hbd n (not_lt.mp hn) θ hθ
    simpa [h] using hg.2 h_ub M
  rcases ha_ge.eq_or_lt with rfl | ha_gt
  · set n₀ : ℕ := max N 1
    have hn₀_pos : (0 : ℝ) < n₀ := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    set r₀ : ℝ := Real.sqrt ((n₀ : ℝ) ^ 2 + 1)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
    have hr₀_sq : r₀ ^ 2 = (n₀ : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    set θ₀ : ℝ := Real.arccos ((n₀ : ℝ) / r₀)
    have hcos0 : Real.cos θ₀ = (n₀ : ℝ) / r₀ :=
      Real.cos_arccos (by linarith [div_nonneg hn₀_pos.le hr₀_pos.le])
        ((div_le_one hr₀_pos).mpr (Real.le_sqrt_of_sq_le (by linarith)))
    have hsin0 : Real.sin θ₀ = 1 / r₀ := by
      rw [Real.sin_arccos, div_pow, one_sub_div (sq_pos_of_pos hr₀_pos).ne',
        show r₀ ^ 2 - (n₀ : ℝ) ^ 2 = 1 by rw [hr₀_sq]; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hr₀_pos.le]
    have hg_n0 : r₀ ≤ g.toFun n₀ := by
      have h : Real.cos θ₀ * (n₀ : ℝ) + Real.sin θ₀ * 1 ≤ g.toFun n₀ := by
        simpa [u, v] using hg.1 ⟨θ₀,
          ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩, rfl⟩ n₀
      rwa [hcos0, hsin0, show ((n₀ : ℝ) / r₀) * (n₀ : ℝ) + (1 / r₀) * 1 =
        ((n₀ : ℝ) ^ 2 + 1) / r₀ by ring, ← hr₀_sq, sq, mul_div_cancel_right₀ _ hr₀_pos.ne'] at h
    have hb_pos : 0 < b := by
      have hlt : (n₀ : ℝ) < r₀ := Real.lt_sqrt_of_sq_lt (by linarith)
      linarith [htail n₀ (le_max_left _ _)]
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / b)
    set M : ℕ := max (max N 1) M₀
    have hle := hsplice 1 (b / 2) M fun n hnM θ _ ↦ by
      have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
          ((le_max_right N 1).trans ((le_max_left _ _).trans hnM))
      have hsq_bnd : Real.cos θ * (n : ℝ) + Real.sin θ ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) :=
        Real.le_sqrt_of_sq_le (by
          nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ - Real.sin θ * (n : ℝ))])
      have hsqrt_le : Real.sqrt ((n : ℝ) ^ 2 + 1) ≤ (n : ℝ) + 1 / (2 * (n : ℝ)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [show ((n : ℝ) + 1 / (2 * (n : ℝ))) ^ 2 =
          (n : ℝ) ^ 2 + 1 + 1 / (4 * (n : ℝ) ^ 2) by field_simp; ring]
        linarith [show (0 : ℝ) ≤ 1 / (4 * (n : ℝ) ^ 2) by positivity]
      have herr : 1 / (2 * (n : ℝ)) ≤ b / 2 := by
        have hbn : 1 ≤ (n : ℝ) * b :=
          (div_le_iff₀ hb_pos).mp (hM₀.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hnM)))
        exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    linarith [htail M ((le_max_left _ _).trans (le_max_left _ _))]
  · set a' : ℝ := (1 + a) / 2
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((1 - b) / (a' - 1))
    set M : ℕ := max (max N 1) M₀
    have hle := hsplice a' b M fun n hnM θ _ ↦ by
      have htri : Real.cos θ * (n : ℝ) + Real.sin θ ≤ (n : ℝ) + 1 :=
        add_le_add (mul_le_of_le_one_left (Nat.cast_nonneg n) (Real.cos_le_one _))
          (Real.sin_le_one _)
      have hmul : 1 - b < (n : ℝ) * (a' - 1) :=
        (div_lt_iff₀ (by dsimp [a']; linarith)).mp
          (hM₀.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hnM)))
      linarith
    have hMpos : (0 : ℝ) < M := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans (le_max_left _ _))
    nlinarith [htail M ((le_max_left _ _).trans (le_max_left _ _)),
      show a' < a by dsimp [a']; linarith]

/-- Negative witness: `EventuallyAffineSeq` is a nontrivial Archimedean vector lattice that is
not geometric mean closed. -/
theorem not_isGeomMeanClosed_eventuallyAffineSeq : ¬ IsGeomMeanClosed EventuallyAffineSeq :=
  fun _ ↦ not_isSqMeanClosed_eventuallyAffineSeq IsGeomMeanClosed.toIsSqMeanClosed

end Witnesses

end VectorLattice
