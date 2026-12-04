module

public import PaperLib.Analysis.ODE.ControlBarrier

import PaperLib.Dynamics.HybridSystem.Stability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kellett's Class-$\mathcal{K}$ Schröder Linearization Equations

This module develops Kellett's multiplicative Schröder linearization theorems for strictly expanding
and strictly contracting comparison functions on `[0, ∞)`:

1. **Expanding Schröder linearization (`ODE.IsClassKInf.exists_schroeder_mul_of_gt`)**: if
   $f \in \mathcal{K}_\infty$ satisfies $x < f(x)$ for all $x > 0$ and $\gamma > 1$, then there
   exists $g \in \mathcal{K}$ such that $g(f(x)) = \gamma g(x)$ for all $x \ge 0$.
2. **Contracting Schröder linearization (`ODE.IsClassK.exists_schroeder_mul_of_lt`)**: if
   $f \in \mathcal{K}$ (not necessarily unbounded) satisfies $f(x) < x$ for all $x > 0$ and
   $\lambda \in (0, 1)$, then there exists $g \in \mathcal{K}$ such that $g(f(x)) = \lambda g(x)$
   for all $x \ge 0$.
3. **Sharpness witness (`ODE.not_exists_schroeder_mul_of_fixed_pos`)**: if $f$ admits a positive
   fixed point $x_0 > 0$ and $\mu \ne 1$, no class-$\mathcal{K}$ function satisfies
   $g(f(x)) = \mu g(x)$ on `[0, ∞)`.

## Main declarations

- `ODE.IsClassKInf.exists_schroeder_mul_of_gt` (Kellett 2014, Lemma 25).
- `ODE.IsClassK.exists_schroeder_mul_of_lt` (Kellett 2014, Corollary 1).
- `ODE.not_exists_schroeder_mul_of_fixed_pos`.
-/

@[expose] public section

open Filter Set Topology

namespace ODE

section KellettSchroeder

/-- For a strictly expanding `f ∈ K_∞` (`∀ x > 0, x < f x`), the iterates `f^[n] 1` diverge to
`+∞`. -/
private lemma tendsto_iterate_atTop_of_gt {f : ℝ → ℝ} (hf : IsClassKInf f)
    (hgt : ∀ x > (0 : ℝ), x < f x) :
    Tendsto (fun n : ℕ ↦ f^[n] 1) atTop atTop := by
  have hpos : ∀ n : ℕ, 0 < f^[n] 1 := fun n ↦ by
    induction n with
    | zero => exact zero_lt_one
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hgt _ ih)
  have hmono : StrictMono (fun n : ℕ ↦ f^[n] 1) := strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']; exact hgt _ (hpos n)
  by_contra hnot
  have hbdd : BddAbove (range fun n : ℕ ↦ f^[n] 1) := by
    by_contra hunbdd
    rw [bddAbove_def] at hunbdd; push Not at hunbdd
    refine hnot (tendsto_atTop_atTop.mpr fun B ↦ ?_)
    obtain ⟨_, ⟨N, rfl⟩, hBN⟩ := hunbdd B
    exact ⟨N, fun n hn ↦ hBN.le.trans (hmono.monotone hn)⟩
  set L : ℝ := ⨆ n : ℕ, f^[n] 1
  have hlim : Tendsto (fun n : ℕ ↦ f^[n] 1) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono.monotone hbdd
  have hL_pos : 0 < L := lt_of_lt_of_le (hpos 0) (le_ciSup hbdd 0)
  have hlim_succ : Tendsto (fun n : ℕ ↦ f (f^[n] 1)) atTop (𝓝 (f L)) := by
    have hwithin : Tendsto (fun n : ℕ ↦ f^[n] 1) atTop (𝓝[Ici 0] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun n ↦ (hpos n).le)
    exact (hf.isClassK.continuousOn L hL_pos.le).tendsto.comp hwithin
  have hlim_shift : Tendsto (fun n : ℕ ↦ f (f^[n] 1)) atTop (𝓝 L) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ Function.iterate_succ_apply' f n 1
  have hfix : f L = L := tendsto_nhds_unique hlim_succ hlim_shift
  exact (hgt L hL_pos).ne' hfix

/-- For a strictly contracting `f ∈ K` (`∀ x > 0, f x < x`), the iterates `f^[n] x` converge to
`0` for every `x ≥ 0`. -/
private lemma tendsto_iterate_zero_of_lt {f : ℝ → ℝ} (hf : IsClassK f)
    (hlt : ∀ x > (0 : ℝ), f x < x) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ f^[n] x := fun n ↦ by
    induction n with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf.nonneg ih
  have hanti : Antitone (fun n : ℕ ↦ f^[n] x) := antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    rcases eq_or_lt_of_le (hnonneg n) with h0 | hpos
    · rw [← h0, hf.map_zero]
    · exact (hlt _ hpos).le
  have hbdd : BddBelow (range fun n : ℕ ↦ f^[n] x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  set L : ℝ := ⨅ n : ℕ, f^[n] x
  have hlim : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf hnonneg
  have hlim_succ : Tendsto (fun n : ℕ ↦ f (f^[n] x)) atTop (𝓝 (f L)) := by
    have hwithin : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝[Ici 0] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun n ↦ hnonneg n)
    exact (hf.continuousOn L hL_nonneg).tendsto.comp hwithin
  have hlim_shift : Tendsto (fun n : ℕ ↦ f (f^[n] x)) atTop (𝓝 L) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ Function.iterate_succ_apply' f n x
  have hfix : f L = L := tendsto_nhds_unique hlim_succ hlim_shift
  rcases eq_or_lt_of_le hL_nonneg with h0 | hpos
  · simpa [← h0] using hlim
  · exact absurd hfix (hlt L hpos).ne

/-- **Kellett's expanding Schröder linearization**: for any `γ > 1` and any
$f \in \mathcal{K}_\infty$ satisfying $x < f(x)$ for all $x > 0$, there exists
$g \in \mathcal{K}$ such that $g(f(x)) = \gamma g(x)$ for all $x \ge 0$. -/
theorem IsClassKInf.exists_schroeder_mul_of_gt {f : ℝ → ℝ} (hf : IsClassKInf f)
    {γ : ℝ} (hγ : 1 < γ) (hgt : ∀ x > (0 : ℝ), x < f x) :
    ∃ g : ℝ → ℝ, IsClassK g ∧ ∀ x ≥ (0 : ℝ), g (f x) = γ * g x := by
  classical
  let finv : ℝ → ℝ := Dynamics.invClassKInf f hf
  have hfinv : IsClassKInf finv := Dynamics.isClassKInf_invClassKInf hf
  have hfinv_apply : ∀ {x : ℝ}, 0 ≤ x → finv (f x) = x := fun hx ↦
    Dynamics.invClassKInf_apply hf hx
  have hf_finv : ∀ {x : ℝ}, 0 ≤ x → f (finv x) = x := fun hx ↦
    Dynamics.apply_invClassKInf hf hx
  have hfinv_lt : ∀ x > (0 : ℝ), finv x < x := fun x hx ↦ by
    have h1 : finv x < finv (f x) :=
      hfinv.isClassK.strictMonoOn hx.le (hx.trans (hgt x hx)).le (hgt x hx)
    rwa [hfinv_apply hx.le] at h1
  let a : ℤ → ℝ := fun k ↦
    match k with
    | Int.ofNat n => f^[n] 1
    | Int.negSucc n => finv^[n + 1] 1
  have ha_pos : ∀ k : ℤ, 0 < a k := fun k ↦ by
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact zero_lt_one
      | succ m ih =>
        change 0 < f^[m + 1] 1; rw [Function.iterate_succ_apply']; exact hf.isClassK.pos ih
    | negSucc n =>
      induction n with
      | zero => exact hfinv.isClassK.pos zero_lt_one
      | succ m ih =>
        change 0 < finv^[m + 2] 1; rw [Function.iterate_succ_apply']; exact hfinv.isClassK.pos ih
  have ha_succ : ∀ k : ℤ, f (a k) = a (k + 1) := fun k ↦ by
    cases k with
    | ofNat n =>
      change f (f^[n] 1) = f^[n + 1] 1
      rw [Function.iterate_succ_apply']
    | negSucc n =>
      cases n with
      | zero => exact hf_finv zero_le_one
      | succ m =>
        change f (finv^[m + 2] 1) = finv^[m + 1] 1
        rw [Function.iterate_succ_apply']
        exact hf_finv (ha_pos (Int.negSucc m)).le
  have ha_strict : StrictMono a := strictMono_int_of_lt_succ fun k ↦ by
    rw [← ha_succ k]; exact hgt (a k) (ha_pos k)
  let iterZ : ℤ → ℝ → ℝ := fun k x ↦
    match k with
    | Int.ofNat n => f^[n] x
    | Int.negSucc n => finv^[n + 1] x
  have hiterZ_nonneg : ∀ (k : ℤ) {x : ℝ}, 0 ≤ x → 0 ≤ iterZ k x := fun k x hx ↦ by
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact hx
      | succ m ih =>
        change 0 ≤ f^[m + 1] x; rw [Function.iterate_succ_apply']; exact hf.isClassK.nonneg ih
    | negSucc n =>
      induction n with
      | zero => exact hfinv.isClassK.nonneg hx
      | succ m ih =>
        change 0 ≤ finv^[m + 2] x
        rw [Function.iterate_succ_apply']
        exact hfinv.isClassK.nonneg ih
  have hiterZ_isClassKInf : ∀ k : ℤ, IsClassKInf (iterZ k) := fun k ↦ by
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact isClassKInf_id
      | succ m ih =>
        have hcomp : (fun x ↦ f^[m + 1] x) = f ∘ (fun x ↦ f^[m] x) := funext fun x ↦
          Function.iterate_succ_apply' f m x
        change IsClassKInf (fun x ↦ f^[m + 1] x)
        rw [hcomp]; exact hf.comp ih
    | negSucc n =>
      induction n with
      | zero => exact hfinv
      | succ m ih =>
        have hcomp : (fun x ↦ finv^[m + 2] x) = finv ∘ (fun x ↦ finv^[m + 1] x) := funext fun x ↦
          Function.iterate_succ_apply' finv (m + 1) x
        change IsClassKInf (fun x ↦ finv^[m + 2] x)
        rw [hcomp]; exact hfinv.comp ih
  have hiterZ_one : ∀ k : ℤ, iterZ k 1 = a k := fun k ↦ by cases k <;> rfl
  have hiterZ_add_one : ∀ (k : ℤ) {x : ℝ}, 0 ≤ x → f (iterZ k x) = iterZ (k + 1) x :=
    fun k x hx ↦ by
      cases k with
      | ofNat n => exact (Function.iterate_succ_apply' f n x).symm
      | negSucc n =>
        cases n with
        | zero => exact hf_finv hx
        | succ m =>
          change f (finv^[m + 2] x) = finv^[m + 1] x
          rw [Function.iterate_succ_apply']
          exact hf_finv (hiterZ_nonneg (Int.negSucc m) hx)
  have hiterZ_sub_one : ∀ (k : ℤ) {x : ℝ}, 0 ≤ x → finv (iterZ k x) = iterZ (k - 1) x :=
    fun k x hx ↦ by
      have h1 := hiterZ_add_one (k - 1) hx
      rw [sub_add_cancel] at h1
      rw [← h1, hfinv_apply (hiterZ_nonneg (k - 1) hx)]
  have hiterZ_add : ∀ (k m : ℤ) {x : ℝ}, 0 ≤ x → iterZ k (iterZ m x) = iterZ (k + m) x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro m x _; simp [iterZ]
    | succ n ih =>
      intro m x hx
      have h1 : iterZ ((n : ℤ) + 1) (iterZ m x) = f (iterZ (n : ℤ) (iterZ m x)) :=
        (hiterZ_add_one (n : ℤ) (hiterZ_nonneg m hx)).symm
      rw [h1, ih m hx, hiterZ_add_one ((n : ℤ) + m) hx]; congr 1; omega
    | pred n ih =>
      intro m x hx
      have h1 : iterZ (-(n : ℤ) - 1) (iterZ m x) = finv (iterZ (-(n : ℤ)) (iterZ m x)) :=
        (hiterZ_sub_one (-(n : ℤ)) (hiterZ_nonneg m hx)).symm
      rw [h1, ih m hx, hiterZ_sub_one (-(n : ℤ) + m) hx]; congr 1; omega
  have hiterZ_neg_apply : ∀ (k : ℤ) {x : ℝ}, 0 ≤ x → iterZ (-k) (iterZ k x) = x := fun k x hx ↦ by
    rw [hiterZ_add (-k) k hx, neg_add_cancel]; rfl
  have ha_unbdd_top : ∀ x : ℝ, ∃ k : ℤ, x < a k := fun x ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_iterate_atTop_of_gt hf hgt) (x + 1)
    exact ⟨Int.ofNat N, by linarith [hN N le_rfl]⟩
  have ha_unbdd_bot : ∀ {x : ℝ}, 0 < x → ∃ k : ℤ, a k ≤ x := fun {x} hx ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_iterate_zero_of_lt hfinv.isClassK hfinv_lt zero_le_one) x hx
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos (Int.negSucc N))] at h1
    exact ⟨Int.negSucc N, h1.le⟩
  have hex_cell : ∀ {x : ℝ}, 0 < x → ∃! k : ℤ, a k ≤ x ∧ x < a (k + 1) := fun {x} hx ↦ by
    obtain ⟨k₁, hk₁⟩ := ha_unbdd_bot hx
    obtain ⟨k₂, hk₂⟩ := ha_unbdd_top x
    have hk12 : k₁ < k₂ := ha_strict.lt_iff_lt.mp (hk₁.trans_lt hk₂)
    have hexN : ∃ m : ℕ, x < a (k₁ + (m : ℤ)) :=
      ⟨(k₂ - k₁).toNat, by
        have h : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by omega
        rwa [h]⟩
    let m := Nat.find hexN
    have hm_spec : x < a (k₁ + (m : ℤ)) := Nat.find_spec hexN
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exfalso; rw [h0, Int.ofNat_zero, add_zero] at hm_spec; linarith
      · exact hpos
    have hprev : a (k₁ + ((m - 1 : ℕ) : ℤ)) ≤ x := by
      have hnot := Nat.find_min hexN (Nat.sub_lt hm_pos zero_lt_one)
      exact not_lt.mp hnot
    have hstep : k₁ + ((m - 1 : ℕ) : ℤ) + 1 = k₁ + (m : ℤ) := by omega
    refine ⟨k₁ + ((m - 1 : ℕ) : ℤ), ⟨hprev, hstep ▸ hm_spec⟩, ?_⟩
    intro j ⟨hj1, hj2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hle : j + 1 ≤ k₁ + ((m - 1 : ℕ) : ℤ) := by omega
      linarith [ha_strict.monotone hle]
    · have hle : k₁ + ((m - 1 : ℕ) : ℤ) + 1 ≤ j := by omega
      rw [hstep] at hle
      linarith [ha_strict.monotone hle]
  have hf1_gt : 1 < f 1 := hgt 1 zero_lt_one
  let h : ℝ → ℝ := fun u ↦ 1 + (γ - 1) * (u - 1) / (f 1 - 1)
  have hh_cont : Continuous h := by fun_prop
  have hh_strict : StrictMono h := fun u v huv ↦ by
    dsimp only [h]
    have hden : 0 < f 1 - 1 := sub_pos.mpr hf1_gt
    have hnum : 0 < γ - 1 := sub_pos.mpr hγ
    have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right huv 1) hnum) hden
    linarith
  have hh_one : h 1 = 1 := by simp [h]
  have hh_f1 : h (f 1) = γ := by
    dsimp only [h]; field_simp [(sub_pos.mpr hf1_gt).ne']; ring
  let cell (x : ℝ) (hx : 0 < x) : ℤ := (hex_cell hx).choose
  have hcell_spec : ∀ {x : ℝ} (hx : 0 < x), a (cell x hx) ≤ x ∧ x < a (cell x hx + 1) :=
    fun hx ↦ (hex_cell hx).choose_spec.1
  have hcell_eq : ∀ {x : ℝ} (hx : 0 < x) {k : ℤ}, a k ≤ x → x < a (k + 1) → cell x hx = k :=
    fun hx _ h1 h2 ↦ ((hex_cell hx).choose_spec.2 _ ⟨h1, h2⟩).symm
  let g : ℝ → ℝ := fun x ↦ if hx : 0 < x then γ ^ (cell x hx) * h (iterZ (-cell x hx) x) else 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cell : ∀ {k : ℤ} {x : ℝ}, a k ≤ x → x ≤ a (k + 1) →
      g x = γ ^ k * h (iterZ (-k) x) := fun {k x} h1 h2 ↦ by
    have hx_pos : 0 < x := (ha_pos k).trans_le h1
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · have hc : cell (a (k + 1)) hx_pos = k + 1 :=
        hcell_eq hx_pos le_rfl (ha_strict (by omega))
      simp only [g, hx_pos, ↓reduceDIte, hc]
      have harg1 : iterZ (-(k + 1)) (a (k + 1)) = 1 := by
        rw [← hiterZ_one (k + 1), hiterZ_neg_apply (k + 1) zero_le_one]
      have harg2 : iterZ (-k) (a (k + 1)) = f 1 := by
        rw [← hiterZ_one (k + 1), hiterZ_add (-k) (k + 1) zero_le_one,
          show -k + (k + 1) = (1 : ℤ) by omega]
        simp [iterZ]
      rw [harg1, harg2, hh_one, hh_f1, mul_one, zpow_add_one₀ (by linarith)]
    · have hc : cell x hx_pos = k := hcell_eq hx_pos h1 hlt
      simp only [g, hx_pos, ↓reduceDIte, hc]
  have hg_cont : ContinuousOn g (Ici 0) := fun x₀ hx₀ ↦ by
    rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
    · rw [ContinuousWithinAt, hg0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hγ_pos : 0 < γ := by linarith
      have hpow_zero : Tendsto (fun n : ℕ ↦ (γ⁻¹) ^ n * γ) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hγ_pos.le)
            (inv_lt_one_of_one_lt₀ hγ)).mul_const γ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_zero ε hε
      let δ : ℝ := a (-(N : ℤ))
      refine ⟨δ, ha_pos _, fun x hx hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simpa [hg0] using hε
      · have hx_lt : x < a (-(N : ℤ)) := by
          have h1 : |x - 0| < δ := by simpa [Real.dist_eq] using hdist
          rwa [sub_zero, abs_of_pos hx_pos] at h1
        let k := cell x hx_pos
        have hkx := hcell_spec hx_pos
        have hk_lt : k < -(N : ℤ) := ha_strict.lt_iff_lt.mp (hkx.1.trans_lt hx_lt)
        have harg_lo : 1 ≤ iterZ (-k) x := by
          have h1 := (hiterZ_isClassKInf (-k)).isClassK.monotoneOn (ha_pos k).le hx_pos.le hkx.1
          rwa [← hiterZ_one k, hiterZ_neg_apply k zero_le_one] at h1
        have harg_hi : iterZ (-k) x ≤ f 1 := by
          have h1 := (hiterZ_isClassKInf (-k)).isClassK.monotoneOn hx_pos.le (ha_pos (k + 1)).le
            hkx.2.le
          have hrf : iterZ (-k) (a (k + 1)) = f 1 := by
            rw [← hiterZ_one (k + 1), hiterZ_add (-k) (k + 1) zero_le_one,
              show -k + (k + 1) = (1 : ℤ) by omega]; simp [iterZ]
          rwa [hrf] at h1
        have hg_pos : 0 < g x := by
          rw [hg_cell hkx.1 hkx.2.le]
          exact mul_pos (zpow_pos hγ_pos k) (by linarith [hh_strict.monotone harg_lo, hh_one])
        have hg_le : g x ≤ (γ⁻¹) ^ N * γ := by
          rw [hg_cell hkx.1 hkx.2.le]
          have hh_le : h (iterZ (-k) x) ≤ γ := hh_f1 ▸ hh_strict.monotone harg_hi
          have hzp : γ ^ k ≤ (γ⁻¹) ^ N := by
            rw [inv_pow, ← zpow_natCast, ← zpow_neg]
            exact zpow_le_zpow_right₀ hγ.le (by omega)
          exact mul_le_mul hzp hh_le (by linarith [hh_strict.monotone harg_lo, hh_one])
            (pow_nonneg (inv_nonneg.mpr hγ_pos.le) N)
        have hN_lt : (γ⁻¹) ^ N * γ < ε := by
          have h1 := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (pow_pos (inv_pos.mpr hγ_pos) N) hγ_pos)]
            at h1
          exact h1
        rw [Real.dist_eq, sub_zero, abs_of_pos hg_pos]
        exact hg_le.trans_lt hN_lt
    · let k := cell x₀ hx₀_pos
      have hk := hcell_spec hx₀_pos
      have hcell_cont : ∀ j : ℤ, ContinuousOn g (Icc (a j) (a (j + 1))) := fun j ↦ by
        have hcomp : ContinuousOn (fun x ↦ γ ^ j * h (iterZ (-j) x)) (Icc (a j) (a (j + 1))) :=
          continuousOn_const.mul (hh_cont.comp_continuousOn
            ((hiterZ_isClassKInf (-j)).isClassK.continuousOn.mono fun x hx ↦
              (ha_pos j).le.trans hx.1))
        exact hcomp.congr fun x hx ↦ hg_cell hx.1 hx.2
      rcases eq_or_lt_of_le hk.1 with hEq | hgt'
      · have hleft : ContinuousWithinAt g (Icc (a (k - 1)) (a k)) x₀ :=
          (hcell_cont (k - 1) x₀ ⟨(ha_strict (by omega)).le.trans hEq.le, by
            rw [sub_add_cancel]; exact hEq.symm.le⟩).mono fun x hx ↦ by
              simpa only [sub_add_cancel] using hx
        have hright : ContinuousWithinAt g (Icc (a k) (a (k + 1))) x₀ :=
          hcell_cont k x₀ ⟨hEq.le, hk.2.le⟩
        have hsub : Icc (a (k - 1)) (a (k + 1)) ⊆
            Icc (a (k - 1)) (a k) ∪ Icc (a k) (a (k + 1)) := by
          intro x hx; rcases le_total x (a k) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, hx.2⟩
        have hmem : Icc (a (k - 1)) (a (k + 1)) ∈ 𝓝[Ici 0] x₀ :=
          nhdsWithin_le_nhds (Icc_mem_nhds (hEq ▸ ha_strict (by omega)) hk.2)
        exact ((hleft.union hright).mono hsub).mono_of_mem_nhdsWithin hmem
      · have hmem : Icc (a k) (a (k + 1)) ∈ 𝓝[Ici 0] x₀ :=
          nhdsWithin_le_nhds (Icc_mem_nhds hgt' hk.2)
        exact (hcell_cont k x₀ ⟨hk.1, hk.2.le⟩).mono_of_mem_nhdsWithin hmem
  have hg_strict : StrictMonoOn g (Ici 0) := by
    have hγ_pos : 0 < γ := by linarith
    have hcell_strict : ∀ (j : ℤ) {u v : ℝ}, a j ≤ u → u < v → v ≤ a (j + 1) → g u < g v :=
      fun j u v h1 huv h2 ↦ by
        rw [hg_cell h1 (huv.le.trans h2), hg_cell (h1.trans huv.le) h2]
        exact mul_lt_mul_of_pos_left
          (hh_strict ((hiterZ_isClassKInf (-j)).isClassK.strictMonoOn
            ((ha_pos j).le.trans h1) ((ha_pos j).le.trans (h1.trans huv.le)) huv))
          (zpow_pos hγ_pos j)
    have hga : ∀ j : ℤ, g (a j) = γ ^ j := fun j ↦ by
      rw [hg_cell le_rfl (ha_strict (by omega)).le, ← hiterZ_one j,
        hiterZ_neg_apply j zero_le_one, hh_one, mul_one]
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hg0]
      let ky := cell y hxy
      have hky := hcell_spec hxy
      rw [hg_cell hky.1 hky.2.le]
      have harg : 1 ≤ iterZ (-ky) y := by
        have h1 := (hiterZ_isClassKInf (-ky)).isClassK.monotoneOn (ha_pos ky).le hxy.le hky.1
        rwa [← hiterZ_one ky, hiterZ_neg_apply ky zero_le_one] at h1
      exact mul_pos (zpow_pos hγ_pos ky) (by linarith [hh_strict.monotone harg, hh_one])
    · have hy_pos : 0 < y := hx_pos.trans hxy
      let kx := cell x hx_pos; let ky := cell y hy_pos
      have hkx := hcell_spec hx_pos; have hky := hcell_spec hy_pos
      have hkx_le : kx ≤ ky := by
        by_contra hnot; push Not at hnot
        have : ky + 1 ≤ kx := by omega
        linarith [ha_strict.monotone this]
      rcases eq_or_lt_of_le hkx_le with hEq | hlt
      · exact hcell_strict kx hkx.1 hxy (hEq ▸ hky.2.le)
      · have h1 : g x < g (a (kx + 1)) := hcell_strict kx hkx.1 hkx.2 le_rfl
        have h2 : g (a (kx + 1)) ≤ g (a ky) := by
          rw [hga, hga]; exact zpow_le_zpow_right₀ hγ.le (by omega)
        have h3 : g (a ky) ≤ g y := by
          rcases eq_or_lt_of_le hky.1 with hEq' | hlt'
          · rw [hEq']
          · exact (hcell_strict ky le_rfl hlt' hky.2.le).le
        exact lt_of_lt_of_le h1 (h2.trans h3)
  refine ⟨g, ⟨hg_cont, hg0, hg_strict⟩, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hf.isClassK.map_zero, hg0, mul_zero]
  · let k := cell x hx_pos
    have hk := hcell_spec hx_pos
    have hfx1 : a (k + 1) ≤ f x := by
      rw [← ha_succ k]
      exact hf.isClassK.monotoneOn (ha_pos k).le hx_pos.le hk.1
    have hfx2 : f x ≤ a ((k + 1) + 1) := by
      rw [← ha_succ (k + 1)]
      exact hf.isClassK.monotoneOn hx_pos.le (ha_pos (k + 1)).le hk.2.le
    rw [hg_cell hk.1 hk.2.le, hg_cell hfx1 hfx2]
    have harg : iterZ (-(k + 1)) (f x) = iterZ (-k) x := by
      have h1 : f x = iterZ (1 : ℤ) x := rfl
      rw [h1, hiterZ_add (-(k + 1)) 1 hx_pos.le]
      congr 1; omega
    rw [harg, zpow_add_one₀ (by linarith : γ ≠ 0)]; ring

/-- **Kellett's contracting Schröder linearization**: for any $\lambda \in (0, 1)$ and any
$f \in \mathcal{K}$ (not necessarily unbounded) satisfying $f(x) < x$ for all $x > 0$, there exists
$g \in \mathcal{K}$ such that $g(f(x)) = \lambda g(x)$ for all $x \ge 0$. -/
theorem IsClassK.exists_schroeder_mul_of_lt {f : ℝ → ℝ} (hf : IsClassK f)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlt : ∀ x > (0 : ℝ), f x < x) :
    ∃ g : ℝ → ℝ, IsClassK g ∧ ∀ x ≥ (0 : ℝ), g (f x) = lam * g x := by
  classical
  let fExt : ℝ → ℝ := fun x ↦ if x ≤ 1 then f x else f 1 + (x - 1) / 2
  have hf1_lt : f 1 < 1 := hlt 1 zero_lt_one
  have hfExt_eq : ∀ {x : ℝ}, x ≤ 1 → fExt x = f x := fun hx ↦ by simp [fExt, hx]
  have hfExt_gt : ∀ {x : ℝ}, 1 ≤ x → fExt x = f 1 + (x - 1) / 2 := fun hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [fExt]
    · simp [fExt, not_le.mpr hgt]
  have hfExt_kInf : IsClassKInf fExt := by
    refine ⟨⟨?_, by simp [fExt, hf.map_zero], ?_⟩, ?_⟩
    · intro x₀ hx₀
      have hleft : ContinuousOn fExt (Icc 0 1) :=
        (hf.continuousOn.mono Icc_subset_Ici_self).congr fun x hx ↦ hfExt_eq hx.2
      have hright : ContinuousOn fExt (Ici 1) :=
        (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ f 1 + (x - 1) / 2)).congr
          fun x hx ↦ hfExt_gt hx
      rcases lt_trichotomy x₀ 1 with hlt1 | rfl | hgt1
      · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] x₀ :=
          mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hlt1, fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
        exact (hleft x₀ ⟨hx₀, hlt1.le⟩).mono_of_mem_nhdsWithin hmem
      · have hunion := (hleft 1 ⟨zero_le_one, le_rfl⟩).union (hright 1 le_rfl)
        have hsub : Ici (0 : ℝ) ⊆ Icc 0 1 ∪ Ici 1 := fun x hx ↦ by
          rcases le_total x 1 with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
        exact hunion.mono hsub
      · have hmem : Ici (1 : ℝ) ∈ 𝓝[Ici 0] x₀ :=
          nhdsWithin_le_nhds (Ici_mem_nhds hgt1)
        exact (hright x₀ hgt1.le).mono_of_mem_nhdsWithin hmem
    · intro a ha b hb hab
      rcases le_total b 1 with hb1 | hb1
      · rw [hfExt_eq (hab.le.trans hb1), hfExt_eq hb1]
        exact hf.strictMonoOn ha hb hab
      · rcases le_total a 1 with ha1 | ha1
        · rw [hfExt_eq ha1, hfExt_gt hb1]
          rcases eq_or_lt_of_le ha1 with rfl | ha_lt
          · have : 1 < b := hab; linarith
          · linarith [hf.strictMonoOn ha zero_le_one ha_lt]
        · rw [hfExt_gt ha1, hfExt_gt hb1]; linarith
    · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max 1 (2 * (B - f 1) + 1), fun x hx ↦ ?_⟩
      rw [hfExt_gt ((le_max_left _ _).trans hx)]
      linarith [(le_max_right _ _).trans hx]
  have hfExt_lt : ∀ x > (0 : ℝ), fExt x < x := fun x hx ↦ by
    rcases le_total x 1 with hx1 | hx1
    · rw [hfExt_eq hx1]; exact hlt x hx
    · rw [hfExt_gt hx1]; linarith
  let finvExt : ℝ → ℝ := Dynamics.invClassKInf fExt hfExt_kInf
  have hfinvExt : IsClassKInf finvExt := Dynamics.isClassKInf_invClassKInf hfExt_kInf
  have hfinvExt_apply : ∀ {x : ℝ}, 0 ≤ x → finvExt (fExt x) = x := fun hx ↦
    Dynamics.invClassKInf_apply hfExt_kInf hx
  have hfinvExt_gt : ∀ x > (0 : ℝ), x < finvExt x := fun x hx ↦ by
    have h1 := hfinvExt.isClassK.strictMonoOn (hfExt_kInf.isClassK.nonneg hx.le) hx.le
      (hfExt_lt x hx)
    rwa [hfinvExt_apply hx.le] at h1
  obtain ⟨g₀, hg₀, hg₀_eq⟩ := hfinvExt.exists_schroeder_mul_of_gt (one_lt_inv₀ hlam0 |>.mpr hlam1)
    hfinvExt_gt
  have hg₀_f : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → g₀ (f x) = lam * g₀ x := fun {x} hx hx1 ↦ by
    have hfx : 0 ≤ f x := hf.nonneg hx
    have h1 := hg₀_eq (f x) hfx
    have hinv : finvExt (f x) = x := by
      rw [← hfExt_eq hx1]; exact hfinvExt_apply hx
    rw [hinv] at h1
    have h2 := congrArg (fun z ↦ lam * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul] at h2
    exact h2.symm
  have hf_iter_k : ∀ n : ℕ, IsClassK (fun x ↦ f^[n] x) := fun n ↦ by
    induction n with
    | zero => exact isClassK_id
    | succ m ih =>
      have hcomp : (fun x ↦ f^[m + 1] x) = f ∘ (fun x ↦ f^[m] x) :=
        funext fun x ↦ Function.iterate_succ_apply' f m x
      rw [hcomp]; exact hf.comp ih
  have hex_enter : ∀ {x : ℝ}, 0 ≤ x → ∃ n : ℕ, f^[n] x ≤ 1 := fun {x} hx ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iterate_zero_of_lt hf hlt hx) 1 zero_lt_one
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hf_iter_k N).nonneg hx)] at h1
    exact ⟨N, h1.le⟩
  have hstep_ind : ∀ {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : f^[n] x ≤ 1) (k : ℕ),
      lam⁻¹ ^ (n + k) * g₀ (f^[n + k] x) = lam⁻¹ ^ n * g₀ (f^[n] x) := fun {x} hx {n} hn k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hle : f^[n + m] x ≤ 1 := by
        have hanti : Antitone (fun j : ℕ ↦ f^[j] x) := antitone_nat_of_succ_le fun j ↦ by
          rw [Function.iterate_succ_apply']
          rcases eq_or_lt_of_le ((hf_iter_k j).nonneg hx) with h0 | hpos
          · rw [← h0, hf.map_zero]
          · exact (hlt _ hpos).le
        exact (hanti (Nat.le_add_right n m)).trans hn
      have hsucc : f^[n + (m + 1)] x = f (f^[n + m] x) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [hsucc, hg₀_f ((hf_iter_k (n + m)).nonneg hx) hle]
      calc lam⁻¹ ^ (n + (m + 1)) * (lam * g₀ (f^[n + m] x))
          = lam⁻¹ ^ (n + m) * (lam⁻¹ * lam) * g₀ (f^[n + m] x) := by
              rw [← Nat.add_assoc, pow_succ]; ring
        _ = lam⁻¹ ^ (n + m) * g₀ (f^[n + m] x) := by rw [inv_mul_cancel₀ hlam0.ne', mul_one]
        _ = lam⁻¹ ^ n * g₀ (f^[n] x) := ih
  have hindep : ∀ {x : ℝ} (hx : 0 ≤ x) {n₁ n₂ : ℕ}, f^[n₁] x ≤ 1 → f^[n₂] x ≤ 1 →
      lam⁻¹ ^ n₁ * g₀ (f^[n₁] x) = lam⁻¹ ^ n₂ * g₀ (f^[n₂] x) := fun {x} hx {n₁ n₂} h1 h2 ↦ by
    rcases le_total n₁ n₂ with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact (hstep_ind hx h1 k).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hstep_ind hx h2 k
  let g : ℝ → ℝ := fun x ↦
    if hx : 0 ≤ x then
      let n := (hex_enter hx).choose
      lam⁻¹ ^ n * g₀ (f^[n] x)
    else 0
  have hg_eq_of_le : ∀ {x : ℝ} (hx : 0 ≤ x) {n : ℕ}, f^[n] x ≤ 1 →
      g x = lam⁻¹ ^ n * g₀ (f^[n] x) := fun {x} hx {n} hn ↦ by
    simp only [g, hx, ↓reduceDIte]
    exact hindep hx (hex_enter hx).choose_spec hn
  have hg0 : g 0 = 0 := by
    rw [hg_eq_of_le le_rfl (n := 0) (by simp), pow_zero, one_mul]
    exact hg₀.map_zero
  have hg_cont : ContinuousOn g (Ici 0) := fun x₀ hx₀ ↦ by
    have hx0 : 0 ≤ x₀ := mem_Ici.mp hx₀
    obtain ⟨n, hn⟩ := hex_enter (show 0 ≤ x₀ + 1 by linarith)
    have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
    have hcongr : ContinuousWithinAt g (Icc 0 (x₀ + 1)) x₀ := by
      have hc : ContinuousOn (fun x ↦ lam⁻¹ ^ n * g₀ (f^[n] x)) (Icc 0 (x₀ + 1)) :=
        continuousOn_const.mul ((hg₀.comp (hf_iter_k n)).continuousOn.mono Icc_subset_Ici_self)
      refine (hc x₀ ⟨hx0, by linarith⟩).congr (fun x hx ↦ ?_) ?_
      · exact hg_eq_of_le hx.1
          (((hf_iter_k n).monotoneOn hx.1 (show (0 : ℝ) ≤ x₀ + 1 by linarith) hx.2).trans hn)
      · exact hg_eq_of_le hx0
          (((hf_iter_k n).monotoneOn hx0 (show (0 : ℝ) ≤ x₀ + 1 by linarith) (by linarith)).trans
            hn)
    exact hcongr.mono_of_mem_nhdsWithin hmem
  have hg_strict : StrictMonoOn g (Ici 0) := fun x hx y hy hxy ↦ by
    obtain ⟨n, hn⟩ := hex_enter hy
    have hnx : f^[n] x ≤ 1 := ((hf_iter_k n).monotoneOn hx hy hxy.le).trans hn
    rw [hg_eq_of_le hx hnx, hg_eq_of_le hy hn]
    exact mul_lt_mul_of_pos_left ((hg₀.comp (hf_iter_k n)).strictMonoOn hx hy hxy)
      (pow_pos (inv_pos.mpr hlam0) n)
  refine ⟨g, ⟨hg_cont, hg0, hg_strict⟩, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hex_enter (hf.nonneg hx)
  have hfn1 : f^[n + 1] x ≤ 1 := by rwa [Function.iterate_succ_apply]
  rw [hg_eq_of_le (hf.nonneg hx) hn, hg_eq_of_le hx hfn1, Function.iterate_succ_apply, pow_succ']
  field_simp [hlam0.ne']

/-- Sharpness witness for Kellett's Schröder linearization: if `f` has a positive fixed point
`x₀ > 0` (`f x₀ = x₀`) and `μ ≠ 1`, then no class-$\mathcal{K}$ function `g` can satisfy
`g (f x) = μ * g x` on `[0, ∞)`. -/
theorem not_exists_schroeder_mul_of_fixed_pos {f : ℝ → ℝ} {x₀ μ : ℝ}
    (hx₀ : 0 < x₀) (hfix : f x₀ = x₀) (hμ : μ ≠ 1) :
    ¬ ∃ g : ℝ → ℝ, IsClassK g ∧ ∀ x ≥ (0 : ℝ), g (f x) = μ * g x := by
  rintro ⟨g, hg, heq⟩
  have h1 : g x₀ = μ * g x₀ := by simpa [hfix] using heq x₀ hx₀.le
  have hpos : 0 < g x₀ := hg.pos hx₀
  have : (μ - 1) * g x₀ = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hμ (sub_eq_zero.mp h)
  · exact hpos.ne' h

end KellettSchroeder

end ODE
