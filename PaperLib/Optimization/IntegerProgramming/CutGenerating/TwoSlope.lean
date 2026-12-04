module

public import PaperLib.Analysis.Subadditive.TwoSlope
public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Basic

/-!
# Two-Slope Extremality for Pure-Integer Cut-Generating Functions

This module proves the Gomory–Johnson and Cornuéjols–Yıldız two-slope extremality theorems for
one-dimensional pure-integer cut-generating functions on affine lattices $b + \mathbb{Z}^1$ and
truncated affine lattices $b + \mathbb{Z}_+^1$ ($b \le 0$), together with the Hamel-basis
counterexamples refuting unconstrained `IsExtremeCGF` for two-slope strongly minimal functions:

1. **Two-slope property of the Gomory tent**: `isTwoSlope_gomoryTent`.
2. **Midpoint rigidity under local boundedness below on $[0, \delta_0]$**:
   `eq_of_isTwoSlope_midpoint_affineLattice_left`,
   `eq_of_isTwoSlope_midpoint_affineLattice_right`,
   `eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left`,
   `eq_of_isTwoSlope_midpoint_truncatedAffineLattice_right`.
3. **Gomory–Johnson 2-Slope Extremality** (`\label{thm:2slope}`):
   `isExtremeContinuousCGF_of_isTwoSlope_affineLattice`,
   `mem_extremePoints_nonneg_of_isTwoSlope_affineLattice`, and
   `exists_not_isExtremeCGF_isTwoSlope_affineLattice`.
4. **Cornuéjols–Yıldız 2-Slope Extremality** (`\label{thm:2slopeZP}`):
   `isExtremeContinuousCGF_of_isTwoSlope_truncatedAffineLattice`,
   `mem_extremePoints_nonnegOnNonneg_of_isTwoSlope_truncatedAffineLattice`, and
   `exists_not_isExtremeCGF_isTwoSlope_truncatedAffineLattice`.

## Main declarations

All declarations live in `namespace PaperLib.Optimization.CutGenerating`:

* `isTwoSlope_gomoryTent`
* `eq_of_isTwoSlope_midpoint_affineLattice_left`
* `eq_of_isTwoSlope_midpoint_affineLattice_right`
* `eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left`
* `eq_of_isTwoSlope_midpoint_truncatedAffineLattice_right`
* `isExtremeContinuousCGF_of_isTwoSlope_affineLattice`
* `mem_extremePoints_nonneg_of_isTwoSlope_affineLattice`
* `exists_not_isExtremeCGF_isTwoSlope_affineLattice`
* `isExtremeContinuousCGF_of_isTwoSlope_truncatedAffineLattice`
* `mem_extremePoints_nonnegOnNonneg_of_isTwoSlope_truncatedAffineLattice`
* `exists_not_isExtremeCGF_isTwoSlope_truncatedAffineLattice`
-/

public section

namespace PaperLib.Optimization.CutGenerating

open Set

/-! ### 1. Two-slope property of the Gomory tent -/

section GomoryTentTwoSlope

/-- The $1$-periodic Gomory tent function `gomoryTent` is two-slope piecewise affine with slopes
$2$ and $-2$. -/
theorem isTwoSlope_gomoryTent : Subadditive.IsTwoSlope 2 (-2) gomoryTent := by
  have h1 : Subadditive.IsTwoSlope 2 (-2) ((2 : ℝ) • abs) := by
    simpa only [mul_one, mul_neg] using Subadditive.isTwoSlope_abs.smul_pos two_pos
  have h2 : Subadditive.IsTwoSlope 2 (-2) (fun x : ℝ ↦ 1 - ((2 : ℝ) • abs) (1 / 2 - x)) :=
    h1.const_sub_comp_sub 1 (1 / 2)
  refine h2.of_periodic_eqOn_Icc zero_lt_one gomoryTent_periodic_one fun x hx ↦ ?_
  rw [gomoryTent_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · norm_num
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hx1⟩]
    rcases le_total x (1 / 2) with hle | hle
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring

end GomoryTentTwoSlope

/-! ### 2. Analytic helpers for two-slope midpoint rigidity -/

section MidpointHelpers

private lemma sub_le_mul_on_Icc_of_step {g : ℝ → ℝ} {a b C ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hstep : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → 0 ≤ v - u → v - u ≤ ε →
      g v - g u ≤ C * (v - u)) : g b - g a ≤ C * (b - a) := by
  let N : ℕ := ⌊(b - a) / ε⌋₊ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let h : ℝ := (b - a) / N
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  have hh_le : h ≤ ε := by
    have hlt : (b - a) / ε < N := by simpa [N] using Nat.lt_floor_add_one ((b - a) / ε)
    have hmul := (div_lt_iff₀ hε).mp hlt
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hind : ∀ k : ℕ, k ≤ N → g (a + (k : ℝ) * h) - g a ≤ C * ((k : ℝ) * h) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
      have hu_mem : a + (m : ℝ) * h ∈ Icc a b := by
        have h1 : (m : ℝ) ≤ N := by exact_mod_cast hm_le
        exact ⟨by nlinarith, by nlinarith⟩
      have hv_mem : a + ((m + 1 : ℕ) : ℝ) * h ∈ Icc a b := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)], by nlinarith⟩
      have hdiff : (a + ((m + 1 : ℕ) : ℝ) * h) - (a + (m : ℝ) * h) = h := by push_cast; ring
      have hst := hstep _ _ hu_mem hv_mem (by rw [hdiff]; exact hh_nn) (by rw [hdiff]; exact hh_le)
      rw [hdiff] at hst
      have hih := ih hm_le
      have hcast : C * (((m + 1 : ℕ) : ℝ) * h) = C * ((m : ℝ) * h) + C * h := by push_cast; ring
      linarith
  have hfinal := hind N le_rfl
  have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
  rwa [hNh, add_sub_cancel] at hfinal

private lemma linear_on_Icc_of_additive_of_bddBelow {g : ℝ → ℝ} {ε δ₀ M : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ₀)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ ε → g (x + y) = g x + g y)
    (hbdd : ∀ x ∈ Icc 0 δ₀, M ≤ g x) :
    ∃ c : ℝ, ∀ x ∈ Icc 0 ε, g x = c * x := by
  have hg0 : g 0 = 0 := by
    have h0 := hadd 0 0 le_rfl le_rfl (by linarith); rw [add_zero] at h0; linarith
  let δ : ℝ := min ε δ₀
  have hδ_pos : 0 < δ := lt_min hε hδ₀
  have hδ_le_ε : δ ≤ ε := min_le_left ε δ₀
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right ε δ₀
  let c : ℝ := g δ / δ
  let h : ℝ → ℝ := fun x ↦ g x - c * x
  have hhδ : h δ = 0 := by dsimp only [h, c]; rw [div_mul_cancel₀ _ hδ_pos.ne', sub_self]
  have hh_add : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ δ → h (x + y) = h x + h y :=
    fun x y hx hy hxy ↦ by
      dsimp only [h]; rw [hadd x y hx hy (hxy.trans hδ_le_ε)]; ring
  let B : ℝ := |M| + |c| * δ
  have hh_bdd : ∀ x ∈ Icc 0 δ, |h x| ≤ B := fun x hx ↦ by
    have hlo : ∀ y ∈ Icc 0 δ, -B ≤ h y := fun y hy ↦ by
      have hMy : M ≤ g y := hbdd y ⟨hy.1, hy.2.trans hδ_le_δ₀⟩
      have hcy : c * y ≤ |c| * δ := by
        calc c * y ≤ |c| * y := mul_le_mul_of_nonneg_right (le_abs_self c) hy.1
          _ ≤ |c| * δ := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg c)
      dsimp only [h, B]; linarith [neg_abs_le M]
    have hsym : h x + h (δ - x) = 0 := by
      rw [← hh_add x (δ - x) hx.1 (sub_nonneg.mpr hx.2) (by linarith), add_sub_cancel, hhδ]
    exact abs_le.mpr ⟨hlo x hx, by linarith [hlo (δ - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩]⟩
  let fracδ : ℝ → ℝ := fun t ↦ t - (⌊t / δ⌋ : ℝ) * δ
  have hfrac_mem : ∀ t : ℝ, fracδ t ∈ Ico 0 δ := fun t ↦ by
    dsimp only [fracδ]
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ))),
      by linarith [(div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (t / δ))]⟩
  have hfrac_eq : ∀ (r : ℝ) (k : ℤ), r ∈ Ico 0 δ → fracδ (r + (k : ℝ) * δ) = r :=
    fun r k hr ↦ by
      have hdiv : (r + (k : ℝ) * δ) / δ = r / δ + (k : ℝ) := by field_simp [hδ_pos.ne']
      have hfl : ⌊(r + (k : ℝ) * δ) / δ⌋ = k := by
        rw [hdiv, Int.floor_add_intCast,
          Int.floor_eq_zero_iff.mpr ⟨div_nonneg hr.1 hδ_pos.le, (div_lt_one hδ_pos).mpr hr.2⟩,
          zero_add]
      dsimp only [fracδ]; rw [hfl]; ring
  let H : ℝ → ℝ := fun t ↦ h (fracδ t)
  have hH_add : ∀ t₁ t₂ : ℝ, H (t₁ + t₂) = H t₁ + H t₂ := fun t₁ t₂ ↦ by
    set u := fracδ t₁; set v := fracδ t₂
    have hu := hfrac_mem t₁; have hv := hfrac_mem t₂
    have ht₁ : t₁ = u + (⌊t₁ / δ⌋ : ℝ) * δ := by dsimp only [u, fracδ]; ring
    have ht₂ : t₂ = v + (⌊t₂ / δ⌋ : ℝ) * δ := by dsimp only [v, fracδ]; ring
    dsimp only [H]
    rcases lt_or_ge (u + v) δ with huv | huv
    · have hsum : t₁ + t₂ = (u + v) + ((⌊t₁ / δ⌋ + ⌊t₂ / δ⌋ : ℤ) : ℝ) * δ := by
        conv_lhs => rw [ht₁, ht₂]
        push_cast; ring
      rw [hsum, hfrac_eq (u + v) (⌊t₁ / δ⌋ + ⌊t₂ / δ⌋) ⟨add_nonneg hu.1 hv.1, huv⟩]
      exact hh_add u v hu.1 hv.1 huv.le
    · let w := u + v - δ
      have hw : w ∈ Ico 0 δ := ⟨sub_nonneg.mpr huv, by dsimp only [w]; linarith [hu.2, hv.2]⟩
      have hsum : t₁ + t₂ = w + ((⌊t₁ / δ⌋ + ⌊t₂ / δ⌋ + 1 : ℤ) : ℝ) * δ := by
        dsimp only [w]; conv_lhs => rw [ht₁, ht₂]
        push_cast; ring
      rw [hsum, hfrac_eq w (⌊t₁ / δ⌋ + ⌊t₂ / δ⌋ + 1) hw]
      have hv_eq : h v = h (δ - u) + h w := by
        have h1 := hh_add (δ - u) w (sub_nonneg.mpr hu.2.le) hw.1
          (by dsimp only [w]; linarith [hv.2])
        rw [show δ - u + w = v by dsimp only [w]; ring] at h1; exact h1
      have hsym : h u + h (δ - u) = 0 := by
        rw [← hh_add u (δ - u) hu.1 (sub_nonneg.mpr hu.2.le) (by linarith), add_sub_cancel, hhδ]
      linarith
  have hH_nat : ∀ (n : ℕ) (t : ℝ), H ((n : ℝ) * t) = (n : ℝ) * H t := fun n t ↦ by
    induction n with
    | zero =>
      have h0 : H 0 = 0 := by have := hH_add 0 0; rw [add_zero] at this; linarith
      simp [h0]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t by push_cast; ring, hH_add, ih]
      push_cast; ring
  have hH_zero : ∀ t : ℝ, H t = 0 := fun t ↦ by
    by_contra hne
    have hpos : 0 < |H t| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (B / |H t|)
    have hbd_n : |H ((n : ℝ) * t)| ≤ B :=
      hh_bdd _ ⟨(hfrac_mem _).1, (hfrac_mem _).2.le⟩
    rw [hH_nat n t, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hbd_n
    linarith [(div_lt_iff₀ hpos).mp hn]
  have hg_δ : ∀ x ∈ Icc 0 δ, g x = c * x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · dsimp only [c]; rw [div_mul_cancel₀ _ hδ_pos.ne']
    · have hfx : fracδ x = x := by
        simpa only [Int.cast_zero, zero_mul, add_zero] using hfrac_eq x 0 ⟨hx.1, hlt⟩
      have hhx : h x = 0 := by simpa only [H, hfx] using hH_zero x
      dsimp only [h] at hhx; linarith
  refine ⟨c, fun x hx ↦ ?_⟩
  let N : ℕ := ⌊x / δ⌋₊ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let s : ℝ := x / N
  have hs_nn : 0 ≤ s := div_nonneg hx.1 hN_pos.le
  have hs_le : s ≤ δ := by
    have hlt : x / δ < N := by simpa [N] using Nat.lt_floor_add_one (x / δ)
    exact (div_le_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hlt])
  have hind : ∀ k : ℕ, k ≤ N → g ((k : ℝ) * s) = (k : ℝ) * g s := fun k hk ↦ by
    induction k with
    | zero => simp [hg0]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      have hle_x : (m : ℝ) * s + s ≤ ε := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        have h2 : (N : ℝ) * s = x := mul_div_cancel₀ _ hN_pos.ne'
        push_cast at h1; nlinarith [hx.2]
      rw [show ((m + 1 : ℕ) : ℝ) * s = (m : ℝ) * s + s by push_cast; ring,
        hadd _ _ (mul_nonneg (Nat.cast_nonneg m) hs_nn) hs_nn hle_x, ih hm_le]
      push_cast; ring
  have hN_eq : g x = (N : ℝ) * g s := by
    have := hind N le_rfl; rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
  rw [hN_eq, hg_δ s ⟨hs_nn, hs_le⟩]; dsimp only [s]; field_simp [hN_pos.ne']

private lemma exists_slopes_near_zero {sPos sNeg b : ℝ} {φ : ℝ → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ) (hφ_sub : Subadditive φ)
    (hφ0 : φ 0 = 0) (hφ_neg1 : φ (-1) = 0) (hφb : φ b = 1) :
    ∃ ε > 0, (∀ x ∈ Icc 0 ε, φ x = sPos * x) ∧ (∀ x ∈ Icc (-ε) 0, φ x = sNeg * x) := by
  obtain ⟨hs, hpart⟩ := Subadditive.isTwoSlope_iff_forall_Icc.mp hφ
  obtain ⟨k₁, t₁, hk₁, ht₁0, _, ht₁_step⟩ := hpart 0 1 zero_lt_one
  obtain ⟨ht₁_lt, mPos, cPos, hmPos, hmPos_eq⟩ := ht₁_step 0 hk₁
  rw [ht₁0] at ht₁_lt hmPos_eq
  have hcPos : cPos = 0 := by
    have := hmPos_eq 0 ⟨le_rfl, ht₁_lt.le⟩; rw [hφ0, mul_zero, zero_add] at this; exact this.symm
  obtain ⟨k₂, t₂, hk₂, _, ht₂k, ht₂_step⟩ := hpart (-1) 0 (by norm_num)
  obtain ⟨ht₂_lt, mNeg, cNeg, hmNeg, hmNeg_eq⟩ := ht₂_step (k₂ - 1) (Nat.sub_lt hk₂ Nat.zero_lt_one)
  rw [Nat.sub_add_cancel hk₂, ht₂k] at ht₂_lt hmNeg_eq
  have hcNeg : cNeg = 0 := by
    have := hmNeg_eq 0 ⟨ht₂_lt.le, le_rfl⟩; rw [hφ0, mul_zero, zero_add] at this; exact this.symm
  let ε : ℝ := min (t₁ 1) (-t₂ (k₂ - 1))
  have hε : 0 < ε := lt_min ht₁_lt (neg_pos.mpr ht₂_lt)
  have hpos_eq : ∀ x ∈ Icc 0 ε, φ x = mPos * x := fun x hx ↦ by
    have := hmPos_eq x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    rw [hcPos, add_zero] at this; exact this
  have hneg_eq : ∀ x ∈ Icc (-ε) 0, φ x = mNeg * x := fun x hx ↦ by
    have hle : t₂ (k₂ - 1) ≤ x := by linarith [hx.1, min_le_right (t₁ 1) (-t₂ (k₂ - 1))]
    have := hmNeg_eq x ⟨hle, hx.2⟩; rw [hcNeg, add_zero] at this; exact this
  have hm_le : mNeg ≤ mPos := by
    have h0 := hφ_sub ε (-ε); rw [add_neg_cancel, hφ0, hpos_eq ε ⟨hε.le, le_rfl⟩,
      hneg_eq (-ε) ⟨le_rfl, neg_nonpos.mpr hε.le⟩] at h0
    nlinarith
  have hnot_both_pos : ¬ (mPos = sPos ∧ mNeg = sPos) := by
    rintro ⟨_, hm2⟩
    have hlin_Icc : ∀ x y : ℝ, x ≤ y → φ y - φ x = sPos * (y - x) := fun x y hxy ↦
      le_antisymm (hφ.sub_le_sPos_mul_sub hxy) <| by
        have hstep := sub_le_mul_on_Icc_of_step (g := fun t ↦ -φ t) (C := -sPos) hxy hε
          fun u v _ _ hvu0 hvuε ↦ by
            have hsub := hφ_sub v (u - v); rw [add_sub_cancel] at hsub
            have hneg := hneg_eq (u - v) ⟨by linarith, by linarith⟩
            rw [hm2] at hneg; linarith
        linarith
    have hlin : ∀ r : ℝ, φ r = sPos * r := fun r ↦ by
      rcases le_total 0 r with hr | hr
      · have := hlin_Icc 0 r hr; rw [hφ0, sub_zero, sub_zero] at this; exact this
      · have := hlin_Icc r 0 hr; rw [hφ0, zero_sub, zero_sub] at this; linarith
    have hsPos0 : sPos = 0 := by have := hlin (-1); rw [hφ_neg1] at this; linarith
    have := hlin b; rw [hφb, hsPos0, zero_mul] at this; norm_num at this
  have hnot_both_neg : ¬ (mPos = sNeg ∧ mNeg = sNeg) := by
    rintro ⟨hm1, _⟩
    have hlin_Icc : ∀ x y : ℝ, x ≤ y → φ y - φ x = sNeg * (y - x) := fun x y hxy ↦
      le_antisymm (sub_le_mul_on_Icc_of_step hxy hε fun u v _ _ hvu0 hvuε ↦ by
        have hsub := hφ_sub u (v - u); rw [add_sub_cancel] at hsub
        have hpos := hpos_eq (v - u) ⟨hvu0, hvuε⟩
        rw [hm1] at hpos; linarith) (hφ.sNeg_mul_sub_le_sub hxy)
    have hlin : ∀ r : ℝ, φ r = sNeg * r := fun r ↦ by
      rcases le_total 0 r with hr | hr
      · have := hlin_Icc 0 r hr; rw [hφ0, sub_zero, sub_zero] at this; exact this
      · have := hlin_Icc r 0 hr; rw [hφ0, zero_sub, zero_sub] at this; linarith
    have hsNeg0 : sNeg = 0 := by have := hlin (-1); rw [hφ_neg1] at this; linarith
    have := hlin b; rw [hφb, hsNeg0, zero_mul] at this; norm_num at this
  rcases hmPos with rfl | rfl <;> rcases hmNeg with rfl | rfl
  · exact False.elim (hnot_both_pos ⟨rfl, rfl⟩)
  · exact ⟨ε, hε, hpos_eq, hneg_eq⟩
  · exact False.elim (not_lt_of_ge hm_le hs)
  · exact False.elim (hnot_both_neg ⟨rfl, rfl⟩)

private lemma eq_of_isTwoSlope_midpoint_core {sPos sNeg b : ℝ} {φ f₁ f₂ : ℝ → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ) (hφ_sub : Subadditive φ)
    (hφ0 : φ 0 = 0) (hφ_neg1 : φ (-1) = 0) (hφb : φ b = 1)
    (hsub₁ : Subadditive f₁) (hsub₂ : Subadditive f₂)
    (hf₁0 : f₁ 0 = 0) (hf₁_neg1 : f₁ (-1) = 0) (hf₁b : f₁ b = 1)
    (hmid : ∀ x, φ x = (f₁ x + f₂ x) / 2)
    (hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ f₁ x) : f₁ = φ := by
  obtain ⟨ε, hε, hpos_φ, hneg_φ⟩ := exists_slopes_near_zero hφ hφ_sub hφ0 hφ_neg1 hφb
  obtain ⟨δ₀, hδ₀, M, hM⟩ := hbdd
  have hadd_f₁_pos : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ ε → f₁ (x + y) = f₁ x + f₁ y :=
    fun x y hx hy hxy ↦ by
      have hφ_eq : φ (x + y) = φ x + φ y := by
        rw [hpos_φ (x + y) ⟨add_nonneg hx hy, hxy⟩, hpos_φ x ⟨hx, by linarith⟩,
          hpos_φ y ⟨hy, by linarith⟩]; ring
      linarith [hsub₁ x y, hsub₂ x y, hmid x, hmid y, hmid (x + y)]
  obtain ⟨cPos, hcPos⟩ := linear_on_Icc_of_additive_of_bddBelow hε hδ₀ hadd_f₁_pos hM
  have hadd_f₁_neg : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ ε → f₁ (-(x + y)) = f₁ (-x) + f₁ (-y) :=
    fun x y hx hy hxy ↦ by
      have hφ_eq : φ (-(x + y)) = φ (-x) + φ (-y) := by
        rw [hneg_φ (-(x + y)) ⟨by linarith, by linarith⟩, hneg_φ (-x) ⟨by linarith, by linarith⟩,
          hneg_φ (-y) ⟨by linarith, by linarith⟩]; ring
      have hs1 : f₁ (-(x + y)) ≤ f₁ (-x) + f₁ (-y) := by
        rw [show -(x + y) = -x + -y by ring]; exact hsub₁ (-x) (-y)
      have hs2 : f₂ (-(x + y)) ≤ f₂ (-x) + f₂ (-y) := by
        rw [show -(x + y) = -x + -y by ring]; exact hsub₂ (-x) (-y)
      linarith [hmid (-x), hmid (-y), hmid (-(x + y))]
  have hbdd_neg : ∀ x ∈ Icc 0 ε, -(|cPos| * ε) ≤ f₁ (-x) := fun x hx ↦ by
    have h0 := hsub₁ x (-x); rw [add_neg_cancel, hf₁0, hcPos x hx] at h0
    have hcx : cPos * x ≤ |cPos| * ε := by
      calc cPos * x ≤ |cPos| * x := mul_le_mul_of_nonneg_right (le_abs_self cPos) hx.1
        _ ≤ |cPos| * ε := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg cPos)
    linarith
  obtain ⟨cNeg', hcNeg'⟩ :=
    linear_on_Icc_of_additive_of_bddBelow (g := fun x ↦ f₁ (-x)) hε hε hadd_f₁_neg hbdd_neg
  let cNeg : ℝ := -cNeg'
  have hcNeg : ∀ x ∈ Icc 0 ε, f₁ (-x) = -cNeg * x := fun x hx ↦ by
    dsimp only [cNeg]; rw [neg_neg]; exact hcNeg' x hx
  have hpiece_pos : ∀ {a₁ b₁ c₀ : ℝ}, a₁ < b₁ → (∀ r ∈ Icc a₁ b₁, φ r = sPos * r + c₀) →
      f₁ b₁ - f₁ a₁ = cPos * (b₁ - a₁) := fun {a₁ b₁ c₀} hab haff ↦ by
    have hstep : ∀ u v, u ∈ Icc a₁ b₁ → v ∈ Icc a₁ b₁ → 0 ≤ v - u → v - u ≤ ε →
        f₁ v - f₁ u = cPos * (v - u) := fun u v hu hv h0 hvu ↦ by
      have hφ_eq : φ v = φ u + φ (v - u) := by
        rw [haff v hv, haff u hu, hpos_φ (v - u) ⟨h0, hvu⟩]; ring
      have hs1 : f₁ v ≤ f₁ u + f₁ (v - u) := by simpa only [add_sub_cancel] using hsub₁ u (v - u)
      have hs2 : f₂ v ≤ f₂ u + f₂ (v - u) := by simpa only [add_sub_cancel] using hsub₂ u (v - u)
      have heq : f₁ v = f₁ u + f₁ (v - u) := by linarith [hmid u, hmid v, hmid (v - u)]
      rw [heq, hcPos (v - u) ⟨h0, hvu⟩]; ring
    refine le_antisymm
      (sub_le_mul_on_Icc_of_step hab.le hε fun u v hu hv h0 hvu ↦ (hstep u v hu hv h0 hvu).le) ?_
    have hrev := sub_le_mul_on_Icc_of_step (g := fun t ↦ -f₁ t) (C := -cPos) hab.le hε
      fun u v hu hv h0 hvu ↦ by linarith [hstep u v hu hv h0 hvu]
    linarith
  have hpiece_neg : ∀ {a₁ b₁ c₀ : ℝ}, a₁ < b₁ → (∀ r ∈ Icc a₁ b₁, φ r = sNeg * r + c₀) →
      f₁ b₁ - f₁ a₁ = cNeg * (b₁ - a₁) := fun {a₁ b₁ c₀} hab haff ↦ by
    have hstep : ∀ u v, u ∈ Icc a₁ b₁ → v ∈ Icc a₁ b₁ → 0 ≤ v - u → v - u ≤ ε →
        f₁ v - f₁ u = cNeg * (v - u) := fun u v hu hv h0 hvu ↦ by
      have hφ_eq : φ u = φ v + φ (-(v - u)) := by
        rw [haff u hu, haff v hv, hneg_φ (-(v - u)) ⟨by linarith, by linarith⟩]; ring
      have huv : v + -(v - u) = u := by ring
      have hs1 := hsub₁ v (-(v - u)); rw [huv] at hs1
      have hs2 := hsub₂ v (-(v - u)); rw [huv] at hs2
      have heq : f₁ u = f₁ v + f₁ (-(v - u)) := by linarith [hmid u, hmid v, hmid (-(v - u))]
      rw [heq, hcNeg (v - u) ⟨h0, hvu⟩]; ring
    refine le_antisymm
      (sub_le_mul_on_Icc_of_step hab.le hε fun u v hu hv h0 hvu ↦ (hstep u v hu hv h0 hvu).le) ?_
    have hrev := sub_le_mul_on_Icc_of_step (g := fun t ↦ -f₁ t) (C := -cNeg) hab.le hε
      fun u v hu hv h0 hvu ↦ by linarith [hstep u v hu hv h0 hvu]
    linarith
  have hs_lt : sNeg < sPos := hφ.lt
  have hs_ne : sPos - sNeg ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
  let β : ℝ := (cPos - cNeg) / (sPos - sNeg)
  let α : ℝ := (cNeg * sPos - cPos * sNeg) / (sPos - sNeg)
  have hinc : ∀ x y : ℝ, x < y → f₁ y - f₁ x = β * (φ y - φ x) + α * (y - x) := fun x y hxy ↦ by
    rcases Subadditive.isTwoSlope_iff.mp hφ with ⟨B, hB⟩
    obtain ⟨k, t, _, ht0, htk, ht_step, hpos_sum, hneg_sum⟩ :=
      hB.exists_partition_twoSlopeLen_eq_sum hxy
    have htele : f₁ y - f₁ x = ∑ i ∈ Finset.range k, (f₁ (t (i + 1)) - f₁ (t i)) := by
      rw [Finset.sum_range_sub (fun i ↦ f₁ (t i)) k, htk, ht0]
    have hterm : ∀ i ∈ Finset.range k,
        f₁ (t (i + 1)) - f₁ (t i) =
          cPos * (if (φ (t (i + 1)) - φ (t i)) / (t (i + 1) - t i) = sPos
            then t (i + 1) - t i else 0) +
          cNeg * (if (φ (t (i + 1)) - φ (t i)) / (t (i + 1) - t i) = sNeg
            then t (i + 1) - t i else 0) := fun i hi ↦ by
      obtain ⟨hlt, m, c₀, hm, haff⟩ := ht_step i (Finset.mem_range.mp hi)
      have hφ_diff : φ (t (i + 1)) - φ (t i) = m * (t (i + 1) - t i) := by
        rw [haff (t (i + 1)) ⟨hlt.le, le_rfl⟩, haff (t i) ⟨le_rfl, hlt.le⟩]; ring
      have hsl : (φ (t (i + 1)) - φ (t i)) / (t (i + 1) - t i) = m := by
        rw [hφ_diff, mul_div_cancel_right₀ m (sub_ne_zero.mpr hlt.ne')]
      rw [hsl]
      rcases hm with rfl | rfl
      · simp only [↓reduceIte, hs_lt.ne', mul_zero, add_zero]; exact hpiece_pos hlt haff
      · simp only [hs_lt.ne, ↓reduceIte, mul_zero, zero_add]; exact hpiece_neg hlt haff
    rw [htele, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hpos_sum, ← hneg_sum, Subadditive.twoSlopePosLen_def,
      Subadditive.twoSlopeNegLen_def]
    dsimp only [β, α]; field_simp [hs_ne]; ring
  have hformula : ∀ r : ℝ, f₁ r = β * φ r + α * r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have := hinc r 0 hr; rw [hf₁0, hφ0] at this; linarith
    · simp [hf₁0, hφ0]
    · have := hinc 0 r hr; rw [hf₁0, hφ0] at this; linarith
  have hα0 : α = 0 := by have := hformula (-1); rw [hf₁_neg1, hφ_neg1] at this; linarith
  have hβ1 : β = 1 := by have := hformula b; rw [hf₁b, hφb, hα0] at this; linarith
  exact funext fun r ↦ by rw [hformula r, hβ1, hα0]; ring

private lemma map_neg_one_nonpos_of_isMinimalCGF {S : Set (Fin 1 → ℝ)} {π : (Fin 1 → ℝ) → ℝ}
    (hmin : IsMinimalCGF S π)
    (hshift : ∀ s ∈ S, ∀ m : ℕ, s - (m : ℝ) • scalarConst (-1) ∈ S) :
    π (scalarConst (-1)) ≤ 0 := by
  classical
  by_contra hpos; push Not at hpos
  let v : Fin 1 → ℝ := scalarConst (-1)
  let π' : (Fin 1 → ℝ) → ℝ := fun r ↦ if r = v then 0 else π r
  have hcgf' : IsCutGeneratingFunction S π' := isCutGeneratingFunction_iff.mpr fun k r y hy ↦ by
    let y' : Fin k → ℕ := fun i ↦ if r i = v then 0 else y i
    let m : ℕ := ∑ i ∈ Finset.univ.filter (fun i ↦ r i = v), y i
    have hsplit : (∑ i, (y i : ℝ) • r i) = (m : ℝ) • v + ∑ i, (y' i : ℝ) • r i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ r i = v)]
      congr 1
      · dsimp only [m]; rw [Nat.cast_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [y']; split_ifs <;> simp_all
    have hvec : (∑ i, (y' i : ℝ) • r i) = (∑ i, (y i : ℝ) • r i) - (m : ℝ) • v := by
      rw [hsplit, add_sub_cancel_left]
    have hval : (∑ i, (y' i : ℝ) * π (r i)) = ∑ i, (y i : ℝ) * π' (r i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [y', π']; split_ifs <;> simp
    rw [← hval]
    exact isCutGeneratingFunction_iff.mp hmin.isCutGeneratingFunction k r y'
      (by rw [mem_integerFeasibleSet_iff, hvec]
          exact hshift _ (mem_integerFeasibleSet_iff.mp hy) m)
  have heq := congrFun ((isMinimalCGF_iff.mp hmin).2 π' hcgf' fun r ↦ by
    dsimp only [π']; split_ifs with hr; exacts [hr ▸ hpos.le, le_rfl]) v
  simp only [π', ↓reduceIte] at heq; linarith

private lemma eq_scalarLift_eval {π : (Fin 1 → ℝ) → ℝ} :
    π = scalarLift (fun x ↦ π (scalarConst x)) :=
  funext fun r ↦ by
    rw [scalarLift_apply]
    exact congrArg π (funext fun i ↦ by fin_cases i; simp [scalarConst_apply])

private lemma mem_extremePoints_of_forall_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C)
    (hmid : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x = (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ → x₁ = x) :
    x ∈ Set.extremePoints ℝ C := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  rcases le_total a b with hle | hle
  · let q₁ : E := (2 * a) • x₁ + (1 - 2 * a) • x₂
    have hq₁ : q₁ ∈ C := hC hx₁ hx₂ (by linarith) (by linarith) (by linarith)
    have hx₂_eq : x₂ = x := hmid x₂ hx₂ q₁ hq₁ <| by
      dsimp only [q₁]; rw [add_comm, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      rw [← hcomb]; congr 1 <;> congr 1 <;> linarith
    have h1 : a • x₁ + b • x = x := by rwa [hx₂_eq] at hcomb
    have h2 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    exact smul_right_injective E ha.ne' (add_right_cancel (h1.trans h2.symm))
  · let q₂ : E := (1 - 2 * b) • x₁ + (2 * b) • x₂
    have hq₂ : q₂ ∈ C := hC hx₁ hx₂ (by linarith) (by linarith) (by linarith)
    exact hmid x₁ hx₁ q₂ hq₂ <| by
      dsimp only [q₂]; rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      rw [← hcomb]; congr 1 <;> congr 1 <;> linarith

private lemma neg_half_notMem_range_intCast : (-1 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hz2 : (2 : ℤ) * z = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = -1)
  omega

end MidpointHelpers

/-! ### 3. Midpoint rigidity on affine and truncated affine lattices -/

section MidpointRigidity

/-- Left midpoint rigidity for two-slope strongly minimal CGFs on $b + \mathbb{Z}^1$: if $\varphi$
is two-slope piecewise affine, `scalarLift φ` is strongly minimal for $b + \mathbb{Z}^1$,
`scalarLift φ = (1/2) • π₁ + (1/2) • π₂` with $\pi_1, \pi_2$ CGFs on $b + \mathbb{Z}^1$, and
$x \mapsto \pi_1(\mathrm{scalarConst}\, x)$ is bounded below on $[0, \delta_0]$ for some
$\delta_0 > 0$, then $\pi_1 = \mathrm{scalarLift}\, \varphi$. -/
theorem eq_of_isTwoSlope_midpoint_affineLattice_left {sPos sNeg b : ℝ} {φ : ℝ → ℝ}
    {π₁ π₂ : (Fin 1 → ℝ) → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ))
    (h₁ : IsCutGeneratingFunction (affineLattice (scalarConst b)) π₁)
    (h₂ : IsCutGeneratingFunction (affineLattice (scalarConst b)) π₂)
    (hmid : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂)
    (hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x)) :
    π₁ = scalarLift φ := by
  have hcont : Continuous (scalarLift φ) :=
    continuous_scalarLift_iff.mpr hφ.isPiecewiseAffine.continuous
  rcases (isStronglyMinimalCGF_affineLattice_iff hcont).mp hsm with ⟨_, hz, hsub, hsym⟩
  have hmid_pt : ∀ r, scalarLift φ r = (π₁ r + π₂ r) / 2 := fun r ↦ by
    have hr := congrFun hmid r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr; linarith
  have hmin₁ := hsm.isMinimalCGF.of_midpoint_left h₁ h₂ hmid_pt
  have hmin₂ := hsm.isMinimalCGF.of_midpoint_right h₁ h₂ hmid_pt
  have hshift : ∀ s ∈ affineLattice (scalarConst b), ∀ m : ℕ,
      s - (m : ℝ) • scalarConst (-1) ∈ affineLattice (scalarConst b) := fun _ hs m ↦ by
    rcases mem_affineLattice_iff.mp hs with ⟨z, hz_eq⟩
    exact mem_affineLattice_iff.mpr ⟨fun i ↦ z i + (m : ℤ), by
      ext i
      simp only [hz_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        scalarConst_apply, intCastVec_apply, Int.cast_add, Int.cast_natCast]
      ring⟩
  have hφ0 : φ 0 = 0 := by
    simpa only [scalarLift_apply, intCastVec_apply, Pi.zero_apply, Int.cast_zero] using hz 0
  have hφ_neg1 : φ (-1) = 0 := by
    simpa only [scalarLift_apply, intCastVec_apply, Int.cast_neg, Int.cast_one] using
      hz (fun _ ↦ -1)
  have hφb : φ b = 1 := by
    have := hsym 0; simp only [scalarLift_apply, Pi.zero_apply, sub_zero, scalarConst_apply] at this
    linarith
  have hf₁_neg1 : π₁ (scalarConst (-1)) = 0 := by
    have h1 := map_neg_one_nonpos_of_isMinimalCGF hmin₁ hshift
    have h2 := map_neg_one_nonpos_of_isMinimalCGF hmin₂ hshift
    have hm := hmid_pt (scalarConst (-1)); rw [scalarLift_scalarConst, hφ_neg1] at hm; linarith
  have hf₁b : π₁ (scalarConst b) = 1 := by
    have h1 := h₁.one_le_of_mem (self_mem_affineLattice (scalarConst b))
    have h2 := h₂.one_le_of_mem (self_mem_affineLattice (scalarConst b))
    have hm := hmid_pt (scalarConst b); rw [scalarLift_scalarConst, hφb] at hm; linarith
  have hsc_add : ∀ x y : ℝ, scalarConst (x + y) = scalarConst x + scalarConst y := fun x y ↦ by
    ext i; simp [scalarConst_apply]
  have hscalar : (fun x ↦ π₁ (scalarConst x)) = φ :=
    eq_of_isTwoSlope_midpoint_core hφ (subadditive_scalarLift_iff.mp hsub) hφ0 hφ_neg1 hφb
      (fun x y ↦ hsc_add x y ▸ hmin₁.subadditive (scalarConst x) (scalarConst y))
      (fun x y ↦ hsc_add x y ▸ hmin₂.subadditive (scalarConst x) (scalarConst y))
      (by simpa [show scalarConst 0 = (0 : Fin 1 → ℝ) by ext i; simp] using hmin₁.map_zero)
      hf₁_neg1 hf₁b (fun x ↦ by simpa using hmid_pt (scalarConst x)) hbdd
  rw [eq_scalarLift_eval (π := π₁), hscalar]

/-- Right midpoint rigidity for two-slope strongly minimal CGFs on $b + \mathbb{Z}^1$: under the
same local lower bound on $\pi_1$, the right midpoint factor also satisfies
$\pi_2 = \mathrm{scalarLift}\, \varphi$. -/
theorem eq_of_isTwoSlope_midpoint_affineLattice_right {sPos sNeg b : ℝ} {φ : ℝ → ℝ}
    {π₁ π₂ : (Fin 1 → ℝ) → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ))
    (h₁ : IsCutGeneratingFunction (affineLattice (scalarConst b)) π₁)
    (h₂ : IsCutGeneratingFunction (affineLattice (scalarConst b)) π₂)
    (hmid : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂)
    (hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x)) :
    π₂ = scalarLift φ := by
  have h1 := eq_of_isTwoSlope_midpoint_affineLattice_left hφ hsm h₁ h₂ hmid hbdd
  ext r; have hr := congrFun hmid r; have h1r := congrFun h1 r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr; linarith

/-- Left midpoint rigidity for two-slope strongly minimal CGFs on a truncated affine lattice
$b + \mathbb{Z}_+^1$ with $b \le 0$: if $\varphi$ is two-slope piecewise affine, `scalarLift φ` is
strongly minimal for $b + \mathbb{Z}_+^1$, `scalarLift φ = (1/2) • π₁ + (1/2) • π₂` with
$\pi_1, \pi_2$ CGFs on $b + \mathbb{Z}_+^1$, and $x \mapsto \pi_1(\mathrm{scalarConst}\, x)$ is
bounded below on $[0, \delta_0]$ for some $\delta_0 > 0$, then
$\pi_1 = \mathrm{scalarLift}\, \varphi$. -/
theorem eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left {sPos sNeg b : ℝ} (hb : b ≤ 0)
    {φ : ℝ → ℝ} {π₁ π₂ : (Fin 1 → ℝ) → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ))
    (h₁ : IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) π₁)
    (h₂ : IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) π₂)
    (hmid : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂)
    (hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x)) :
    π₁ = scalarLift φ := by
  have hcont : Continuous (scalarLift φ) :=
    continuous_scalarLift_iff.mpr hφ.isPiecewiseAffine.continuous
  rcases (isStronglyMinimalCGF_truncatedAffineLattice_iff
    (scalarConst_le_zero_iff.mpr hb) hcont).mp hsm with ⟨h0, he, hsub, hsym⟩
  have hmid_pt : ∀ r, scalarLift φ r = (π₁ r + π₂ r) / 2 := fun r ↦ by
    have hr := congrFun hmid r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr; linarith
  have hmin₁ := hsm.isMinimalCGF.of_midpoint_left h₁ h₂ hmid_pt
  have hmin₂ := hsm.isMinimalCGF.of_midpoint_right h₁ h₂ hmid_pt
  have hshift : ∀ s ∈ truncatedAffineLattice (scalarConst b), ∀ m : ℕ,
      s - (m : ℝ) • scalarConst (-1) ∈ truncatedAffineLattice (scalarConst b) := fun _ hs m ↦ by
    rcases mem_truncatedAffineLattice_iff.mp hs with ⟨z, hz_eq⟩
    exact mem_truncatedAffineLattice_iff.mpr ⟨fun i ↦ z i + m, by
      ext i
      simp only [hz_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        scalarConst_apply, natCastVec_apply, Nat.cast_add]
      ring⟩
  have hφ0 : φ 0 = 0 := by simpa only [scalarLift_apply, Pi.zero_apply] using h0
  have hφ_neg1 : φ (-1) = 0 := by
    simpa only [scalarLift_apply, Pi.neg_apply, Pi.single_eq_same] using he 0
  have hφb : φ b = 1 := by
    have := hsym 0; simp only [scalarLift_apply, Pi.zero_apply, sub_zero, scalarConst_apply] at this
    linarith
  have hf₁_neg1 : π₁ (scalarConst (-1)) = 0 := by
    have h1 := map_neg_one_nonpos_of_isMinimalCGF hmin₁ hshift
    have h2 := map_neg_one_nonpos_of_isMinimalCGF hmin₂ hshift
    have hm := hmid_pt (scalarConst (-1)); rw [scalarLift_scalarConst, hφ_neg1] at hm; linarith
  have hf₁b : π₁ (scalarConst b) = 1 := by
    have h1 := h₁.one_le_of_mem (self_mem_truncatedAffineLattice (scalarConst b))
    have h2 := h₂.one_le_of_mem (self_mem_truncatedAffineLattice (scalarConst b))
    have hm := hmid_pt (scalarConst b); rw [scalarLift_scalarConst, hφb] at hm; linarith
  have hsc_add : ∀ x y : ℝ, scalarConst (x + y) = scalarConst x + scalarConst y := fun x y ↦ by
    ext i; simp [scalarConst_apply]
  have hscalar : (fun x ↦ π₁ (scalarConst x)) = φ :=
    eq_of_isTwoSlope_midpoint_core hφ (subadditive_scalarLift_iff.mp hsub) hφ0 hφ_neg1 hφb
      (fun x y ↦ hsc_add x y ▸ hmin₁.subadditive (scalarConst x) (scalarConst y))
      (fun x y ↦ hsc_add x y ▸ hmin₂.subadditive (scalarConst x) (scalarConst y))
      (by simpa [show scalarConst 0 = (0 : Fin 1 → ℝ) by ext i; simp] using hmin₁.map_zero)
      hf₁_neg1 hf₁b (fun x ↦ by simpa using hmid_pt (scalarConst x)) hbdd
  rw [eq_scalarLift_eval (π := π₁), hscalar]

/-- Right midpoint rigidity for two-slope strongly minimal CGFs on $b + \mathbb{Z}_+^1$ with
$b \le 0$: under the same local lower bound on $\pi_1$, $\pi_2 = \mathrm{scalarLift}\, \varphi$. -/
theorem eq_of_isTwoSlope_midpoint_truncatedAffineLattice_right {sPos sNeg b : ℝ} (hb : b ≤ 0)
    {φ : ℝ → ℝ} {π₁ π₂ : (Fin 1 → ℝ) → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ))
    (h₁ : IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) π₁)
    (h₂ : IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) π₂)
    (hmid : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂)
    (hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x)) :
    π₂ = scalarLift φ := by
  have h1 := eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left hb hφ hsm h₁ h₂ hmid hbdd
  ext r; have hr := congrFun hmid r; have h1r := congrFun h1 r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr; linarith

end MidpointRigidity

/-! ### 4. Gomory–Johnson 2-Slope Extremality and Erratum 1 counterexample -/

section AffineLatticeTwoSlope

/-- **Gomory–Johnson 2-Slope Extremality Theorem** in the space of continuous CGFs: if $\varphi$ is
two-slope piecewise affine and `scalarLift φ` is strongly minimal for $b + \mathbb{Z}^1$, then
`scalarLift φ` is extreme in `IsExtremeContinuousCGF (affineLattice (scalarConst b))`. -/
theorem isExtremeContinuousCGF_of_isTwoSlope_affineLattice {sPos sNeg b : ℝ} {φ : ℝ → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ)) :
    IsExtremeContinuousCGF (affineLattice (scalarConst b)) (scalarLift φ) := by
  refine isExtremeContinuousCGF_iff.mpr
    ⟨continuous_scalarLift_iff.mpr hφ.isPiecewiseAffine.continuous,
     hsm.isCutGeneratingFunction, fun π₁ π₂ hc₁ _ h₁ h₂ hmid ↦ ?_⟩
  have hmid' : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂ := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmid r]
  have hc_sc : Continuous (fun x : ℝ ↦ π₁ (scalarConst x)) :=
    hc₁.comp (continuous_pi fun _ ↦ by simp only [scalarConst_apply]; exact continuous_id)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc_sc.continuousOn
  have hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x) :=
    ⟨1, zero_lt_one, π₁ (scalarConst x₀), fun x hx ↦ hx₀ hx⟩
  have h1 := eq_of_isTwoSlope_midpoint_affineLattice_left hφ hsm h₁ h₂ hmid' hbdd
  have h2 := eq_of_isTwoSlope_midpoint_affineLattice_right hφ hsm h₁ h₂ hmid' hbdd
  exact h1.trans h2.symm

/-- **Gomory–Johnson 2-Slope Extremality Theorem** in the cone of nonnegative CGFs: if $\varphi$ is
two-slope piecewise affine and `scalarLift φ` is strongly minimal for $b + \mathbb{Z}^1$, then
`scalarLift φ` is an extreme point of the cone of nonnegative CGFs for $b + \mathbb{Z}^1$. -/
theorem mem_extremePoints_nonneg_of_isTwoSlope_affineLattice {sPos sNeg b : ℝ} {φ : ℝ → ℝ}
    (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ)) :
    scalarLift φ ∈ Set.extremePoints ℝ
      {f | IsCutGeneratingFunction (affineLattice (scalarConst b)) f ∧ ∀ r, 0 ≤ f r} := by
  have hconv : Convex ℝ
      {f : (Fin 1 → ℝ) → ℝ |
        IsCutGeneratingFunction (affineLattice (scalarConst b)) f ∧ ∀ r, 0 ≤ f r} :=
    fun _ ⟨h₁c, h₁n⟩ _ ⟨h₂c, h₂n⟩ _ _ ha hb hab ↦
      ⟨convex_setOf_isCutGeneratingFunction _ h₁c h₂c ha hb hab,
       fun r ↦ add_nonneg (mul_nonneg ha (h₁n r)) (mul_nonneg hb (h₂n r))⟩
  have hcont : Continuous (scalarLift φ) :=
    continuous_scalarLift_iff.mpr hφ.isPiecewiseAffine.continuous
  refine mem_extremePoints_of_forall_midpoint hconv
    ⟨hsm.isCutGeneratingFunction, nonneg_of_isStronglyMinimalCGF_affineLattice hcont hsm⟩
    fun π₁ ⟨h₁c, h₁n⟩ π₂ ⟨h₂c, _⟩ hmid ↦ ?_
  exact eq_of_isTwoSlope_midpoint_affineLattice_left hφ hsm h₁c h₂c hmid
    ⟨1, zero_lt_one, 0, fun x _ ↦ h₁n (scalarConst x)⟩

/-- **Erratum 1 counterexample**: at $b = -1/2 \notin \mathbb{Z}$, `gomoryTent` is two-slope with
slopes $2$ and $-2$ and `scalarLift gomoryTent` is strongly minimal for $-1/2 + \mathbb{Z}^1$, yet
fails unconstrained `IsExtremeCGF`. -/
theorem exists_not_isExtremeCGF_isTwoSlope_affineLattice :
    ∃ (b sPos sNeg : ℝ) (φ : ℝ → ℝ),
      b ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      Subadditive.IsTwoSlope sPos sNeg φ ∧
      IsStronglyMinimalCGF (affineLattice (scalarConst b)) (scalarLift φ) ∧
      ¬ IsExtremeCGF (affineLattice (scalarConst b)) (scalarLift φ) :=
  ⟨-1 / 2, 2, -2, gomoryTent, neg_half_notMem_range_intCast, isTwoSlope_gomoryTent,
    isStronglyMinimalCGF_affineLattice_gomoryTent,
    not_isExtremeCGF_affineLattice _ _⟩

end AffineLatticeTwoSlope

/-! ### 5. Cornuéjols–Yıldız 2-Slope Extremality and Erratum 2 counterexample -/

section TruncatedAffineLatticeTwoSlope

/-- **Cornuéjols–Yıldız 2-Slope Extremality Theorem** in the space of continuous CGFs: for
$b \le 0$, if $\varphi$ is two-slope piecewise affine and `scalarLift φ` is strongly minimal for
$b + \mathbb{Z}_+^1$, then `scalarLift φ` is extreme in
`IsExtremeContinuousCGF (truncatedAffineLattice (scalarConst b))`. -/
theorem isExtremeContinuousCGF_of_isTwoSlope_truncatedAffineLattice {sPos sNeg b : ℝ}
    (hb : b ≤ 0) {φ : ℝ → ℝ} (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ)) :
    IsExtremeContinuousCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ) := by
  refine isExtremeContinuousCGF_iff.mpr
    ⟨continuous_scalarLift_iff.mpr hφ.isPiecewiseAffine.continuous,
     hsm.isCutGeneratingFunction, fun π₁ π₂ hc₁ _ h₁ h₂ hmid ↦ ?_⟩
  have hmid' : scalarLift φ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂ := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmid r]
  have hc_sc : Continuous (fun x : ℝ ↦ π₁ (scalarConst x)) :=
    hc₁.comp (continuous_pi fun _ ↦ by simp only [scalarConst_apply]; exact continuous_id)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc_sc.continuousOn
  have hbdd : ∃ δ₀ > 0, ∃ M, ∀ x ∈ Icc 0 δ₀, M ≤ π₁ (scalarConst x) :=
    ⟨1, zero_lt_one, π₁ (scalarConst x₀), fun x hx ↦ hx₀ hx⟩
  have h1 := eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left hb hφ hsm h₁ h₂ hmid' hbdd
  have h2 := eq_of_isTwoSlope_midpoint_truncatedAffineLattice_right hb hφ hsm h₁ h₂ hmid' hbdd
  exact h1.trans h2.symm

/-- **Cornuéjols–Yıldız 2-Slope Extremality Theorem** in the cone of $\mathbb{R}_+$-nonnegative
CGFs: for $b \le 0$, if $\varphi$ is two-slope piecewise affine, nonnegative on $[0, \infty)$, and
`scalarLift φ` is strongly minimal for $b + \mathbb{Z}_+^1$, then `scalarLift φ` is an extreme
point of the cone of CGFs for $b + \mathbb{Z}_+^1$ that are nonnegative on $\mathbb{R}_+^1$. -/
theorem mem_extremePoints_nonnegOnNonneg_of_isTwoSlope_truncatedAffineLattice {sPos sNeg b : ℝ}
    (hb : b ≤ 0) {φ : ℝ → ℝ} (hφ : Subadditive.IsTwoSlope sPos sNeg φ)
    (hnn : ∀ r ≥ 0, 0 ≤ φ r)
    (hsm : IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ)) :
    scalarLift φ ∈ Set.extremePoints ℝ
      {f | IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) f ∧
        ∀ r, (∀ i, 0 ≤ r i) → 0 ≤ f r} := by
  have hconv : Convex ℝ
      {f : (Fin 1 → ℝ) → ℝ |
        IsCutGeneratingFunction (truncatedAffineLattice (scalarConst b)) f ∧
          ∀ r, (∀ i, 0 ≤ r i) → 0 ≤ f r} :=
    fun _ ⟨h₁c, h₁n⟩ _ ⟨h₂c, h₂n⟩ _ _ ha hb_c hab ↦
      ⟨convex_setOf_isCutGeneratingFunction _ h₁c h₂c ha hb_c hab,
       fun r hr ↦ add_nonneg (mul_nonneg ha (h₁n r hr)) (mul_nonneg hb_c (h₂n r hr))⟩
  refine mem_extremePoints_of_forall_midpoint hconv
    ⟨hsm.isCutGeneratingFunction, fun r hr ↦ by rw [scalarLift_apply]; exact hnn (r 0) (hr 0)⟩
    fun π₁ ⟨h₁c, h₁n⟩ π₂ ⟨h₂c, _⟩ hmid ↦ ?_
  exact eq_of_isTwoSlope_midpoint_truncatedAffineLattice_left hb hφ hsm h₁c h₂c hmid
    ⟨1, zero_lt_one, 0, fun x hx ↦ h₁n (scalarConst x) fun _ ↦ by
      rw [scalarConst_apply]; exact hx.1⟩

/-- **Erratum 2 counterexample**: at $b = -1/2 \le 0$ ($b \notin \mathbb{Z}$), `gomoryTent` is
nonnegative on $[0, \infty)$ and two-slope with slopes $2$ and $-2$, and `scalarLift gomoryTent`
is strongly minimal for $-1/2 + \mathbb{Z}_+^1$, yet fails unconstrained `IsExtremeCGF`. -/
theorem exists_not_isExtremeCGF_isTwoSlope_truncatedAffineLattice :
    ∃ (b sPos sNeg : ℝ) (φ : ℝ → ℝ),
      b ≤ 0 ∧ b ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ φ r) ∧
      Subadditive.IsTwoSlope sPos sNeg φ ∧
      IsStronglyMinimalCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ) ∧
      ¬ IsExtremeCGF (truncatedAffineLattice (scalarConst b)) (scalarLift φ) :=
  ⟨-1 / 2, 2, -2, gomoryTent, by norm_num, neg_half_notMem_range_intCast,
    fun r _ ↦ gomoryTent_nonneg r, isTwoSlope_gomoryTent,
    isStronglyMinimalCGF_truncatedAffineLattice_gomoryTent,
    not_isExtremeCGF_truncatedAffineLattice _ _⟩

end TruncatedAffineLatticeTwoSlope

end PaperLib.Optimization.CutGenerating
