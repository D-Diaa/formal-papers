module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyExpansion

/-!
# Uniform $R$-Copy Self-Reproduction of the Polydisc Wavelet Basis

This module proves that the normalized polydisc wavelet basis `polyWavBasisK` of
`PolydiscHardy p d` (`0 < p ≤ 1`, `1 ≤ d`) admits `R` pairwise disjoint copies uniformly
`(C₁, C₂)`-equivalent to `polyWavBasisK` with constants `C₁, C₂ > 0` independent of `R`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyLower PolydiscHardyUpper
  PolydiscHardyBasis PolydiscHardyExpansion

namespace PolydiscHardyCopy

/-! ### Section 3: Uniform `R`-Copy Self-Reproduction of `polyWavBasisK` -/

section SelfReproduction

private lemma two_mul_le_two_pow_succ (R : ℕ) : 2 * R ≤ 2 ^ (R + 1) := by
  induction R with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]
    omega

/-- 1D dyadic shift sending `R` copies `(r, e)` into pairwise disjoint scaled wavelets at scale
factor `2 ^ (R + 1)`, placing `j = 0` in even slots `2 * r` and `j ≥ 1` in odd slots `2 * r + 1`. -/
def wavCopy1D (R : ℕ) (r : Fin R) (e : WavIdx) : WavIdx :=
  if h0 : e.1.1 = 0 then
    ⟨(R + 2, 2 * r.1 * 4 + e.1.2), by
      have h2R : 2 * R ≤ 2 ^ (R + 1) := two_mul_le_two_pow_succ R
      have he2 : e.1.2 < 4 := by
        have h := e.2
        rwa [h0, scaleLen_zero] at h
      have hpow : scaleLen (R + 2) = 2 ^ (R + 1) * 4 := by
        rw [show R + 2 = (R + 1) + 1 by omega, scaleLen_succ]; ring
      rw [hpow]
      have hr : r.1 + 1 ≤ R := r.2
      have hmul : (2 * r.1 + 1) * 4 ≤ 2 ^ (R + 1) * 4 := Nat.mul_le_mul_right 4 (by omega)
      omega⟩
  else
    ⟨(e.1.1 + R + 1, (2 * r.1 + 1) * scaleLen e.1.1 + e.1.2), by
      have h2R : 2 * R ≤ 2 ^ (R + 1) := two_mul_le_two_pow_succ R
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hlen : scaleLen (e.1.1 + R + 1) = 2 ^ (R + 1) * scaleLen e.1.1 := by
        rw [show e.1.1 + R + 1 = (j + R + 1) + 1 by omega, scaleLen_succ, hj, scaleLen_succ]
        ring
      rw [hlen]
      have hr : 2 * r.1 + 2 ≤ 2 ^ (R + 1) := by have := r.2; omega
      have he2 : e.1.2 < scaleLen e.1.1 := e.2
      have hmul : (2 * r.1 + 2) * scaleLen e.1.1 ≤ 2 ^ (R + 1) * scaleLen e.1.1 :=
        Nat.mul_le_mul_right _ hr
      have hadd : (2 * r.1 + 1) * scaleLen e.1.1 + scaleLen e.1.1 =
          (2 * r.1 + 2) * scaleLen e.1.1 := by ring
      omega⟩

theorem wavCopy1D_scaleLen (R : ℕ) (r : Fin R) (e : WavIdx) :
    scaleLen (wavCopy1D R r e).1.1 = 2 ^ (R + 1) * scaleLen e.1.1 := by
  unfold wavCopy1D
  split_ifs with h0
  · dsimp only
    rw [h0, scaleLen_zero, show R + 2 = (R + 1) + 1 by omega, scaleLen_succ]; ring
  · dsimp only
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [show e.1.1 + R + 1 = (j + R + 1) + 1 by omega, scaleLen_succ, hj, scaleLen_succ]; ring

theorem wavCopy1D_injective (R : ℕ) :
    Function.Injective (fun p : Fin R × WavIdx ↦ wavCopy1D R p.1 p.2) := by
  rintro ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ h
  have h1 : (wavCopy1D R r₁ e₁).1.1 = (wavCopy1D R r₂ e₂).1.1 := congrArg (fun x ↦ x.1.1) h
  have h2 : (wavCopy1D R r₁ e₁).1.2 = (wavCopy1D R r₂ e₂).1.2 := congrArg (fun x ↦ x.1.2) h
  unfold wavCopy1D at h1 h2
  split_ifs at h1 h2 with he₁ he₂ he₂ <;> dsimp only at h1 h2
  · have hk₁ : e₁.1.2 < 4 := by have := e₁.2; rwa [he₁, scaleLen_zero] at this
    have hk₂ : e₂.1.2 < 4 := by have := e₂.2; rwa [he₂, scaleLen_zero] at this
    have hr : r₁.1 = r₂.1 := by omega
    have hk : e₁.1.2 = e₂.1.2 := by omega
    exact Prod.ext (Fin.ext hr) (Subtype.ext (Prod.ext (he₁.trans he₂.symm) hk))
  · have hj₂ : e₂.1.1 = 1 := by omega
    have hk₁ : e₁.1.2 < 4 := by have := e₁.2; rwa [he₁, scaleLen_zero] at this
    have hk₂ : e₂.1.2 < 4 := by have := e₂.2; rw [hj₂, scaleLen_succ] at this; exact this
    rw [hj₂, scaleLen_succ] at h2
    omega
  · have hj₁ : e₁.1.1 = 1 := by omega
    have hk₁ : e₁.1.2 < 4 := by have := e₁.2; rw [hj₁, scaleLen_succ] at this; exact this
    have hk₂ : e₂.1.2 < 4 := by have := e₂.2; rwa [he₂, scaleLen_zero] at this
    rw [hj₁, scaleLen_succ] at h2
    omega
  · have hj : e₁.1.1 = e₂.1.1 := by omega
    have hk₁ : e₁.1.2 < scaleLen e₁.1.1 := e₁.2
    have hk₂ : e₂.1.2 < scaleLen e₁.1.1 := hj ▸ e₂.2
    rw [← hj] at h2
    have hLpos : 0 < scaleLen e₁.1.1 := scaleLen_pos _
    rw [Nat.mul_comm (2 * r₁.1 + 1), Nat.mul_comm (2 * r₂.1 + 1)] at h2
    have hdiv : (scaleLen e₁.1.1 * (2 * r₁.1 + 1) + e₁.1.2) / scaleLen e₁.1.1 =
        (scaleLen e₁.1.1 * (2 * r₂.1 + 1) + e₂.1.2) / scaleLen e₁.1.1 :=
      congrArg (· / scaleLen e₁.1.1) h2
    have hmod : (scaleLen e₁.1.1 * (2 * r₁.1 + 1) + e₁.1.2) % scaleLen e₁.1.1 =
        (scaleLen e₁.1.1 * (2 * r₂.1 + 1) + e₂.1.2) % scaleLen e₁.1.1 :=
      congrArg (· % scaleLen e₁.1.1) h2
    rw [Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
      Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
    have hr : r₁.1 = r₂.1 := by omega
    exact Prod.ext (Fin.ext hr) (Subtype.ext (Prod.ext hj hmod))

theorem mem_wavInterval_wavCopy1D_iff (R : ℕ) (r : Fin R) (e : WavIdx) (s : ℝ) :
    s ∈ wavInterval (wavCopy1D R r e) ↔
      ∃ t ∈ wavInterval e,
        s = (if e.1.1 = 0 then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) / ((2 : ℝ) ^ (R + 1)) +
          ((2 : ℝ) ^ (R + 1))⁻¹ * t := by
  set offset : ℝ := (if e.1.1 = 0 then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) /
    ((2 : ℝ) ^ (R + 1))
  set lam : ℝ := ((2 : ℝ) ^ (R + 1))⁻¹
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (R + 1) := by positivity
  have hLpos : (0 : ℝ) < (scaleLen e.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hLcopy : (scaleLen (wavCopy1D R r e).1.1 : ℝ) =
      (2 : ℝ) ^ (R + 1) * (scaleLen e.1.1 : ℝ) := by
    exact_mod_cast wavCopy1D_scaleLen R r e
  have hkcopy : ((wavCopy1D R r e).1.2 : ℝ) =
      (if e.1.1 = 0 then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) * (scaleLen e.1.1 : ℝ) +
        (e.1.2 : ℝ) := by
    unfold wavCopy1D
    split_ifs with h0
    · dsimp only; rw [h0, scaleLen_zero]; push_cast; ring
    · dsimp only; push_cast; ring
  have hlo : ((wavCopy1D R r e).1.2 : ℝ) / (scaleLen (wavCopy1D R r e).1.1 : ℝ) =
      offset + lam * ((e.1.2 : ℝ) / (scaleLen e.1.1 : ℝ)) := by
    rw [hkcopy, hLcopy]; dsimp only [offset, lam]; field_simp [h2pos.ne', hLpos.ne']
  have hhi : (((wavCopy1D R r e).1.2 : ℝ) + 1) / (scaleLen (wavCopy1D R r e).1.1 : ℝ) =
      offset + lam * (((e.1.2 : ℝ) + 1) / (scaleLen e.1.1 : ℝ)) := by
    rw [hkcopy, hLcopy]; dsimp only [offset, lam]; field_simp [h2pos.ne', hLpos.ne']; ring
  rw [wavInterval_def, wavInterval_def, hlo, hhi]
  constructor
  · intro hs
    refine ⟨(s - offset) * (2 : ℝ) ^ (R + 1), ⟨?_, ?_⟩, ?_⟩
    · have h1 : lam * ((e.1.2 : ℝ) / (scaleLen e.1.1 : ℝ)) ≤ s - offset := by linarith [hs.1]
      have h2 := mul_le_mul_of_nonneg_right h1 h2pos.le
      dsimp only [lam] at h2
      rwa [mul_comm ((2 : ℝ) ^ (R + 1))⁻¹, mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one] at h2
    · have h1 : s - offset < lam * (((e.1.2 : ℝ) + 1) / (scaleLen e.1.1 : ℝ)) := by linarith [hs.2]
      have h2 := mul_lt_mul_of_pos_right h1 h2pos
      dsimp only [lam] at h2
      rwa [mul_comm ((2 : ℝ) ^ (R + 1))⁻¹, mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one] at h2
    · dsimp only [lam]; field_simp [h2pos.ne']; ring
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hlam : 0 < lam := inv_pos.mpr h2pos
    exact ⟨by nlinarith, by nlinarith⟩

/-- Change-of-variables identity on `Set.Ico 0 1` for functions supported inside
`Set.Ico offset (offset + lam) ⊆ Set.Ico 0 1`. -/
private lemma integral_Ico_affine_support {offset lam : ℝ} (hlam : 0 < lam)
    (hoff0 : 0 ≤ offset) (hoff1 : offset + lam ≤ 1) (g : ℝ → ℝ)
    (hsupp : ∀ s, s ∉ Set.Ico offset (offset + lam) → g s = 0) :
    (∫ s in Set.Ico (0 : ℝ) 1, g s) =
      lam * ∫ t in Set.Ico (0 : ℝ) 1, g (offset + lam * t) := by
  have hsub : Set.Ico offset (offset + lam) ⊆ Set.Ico (0 : ℝ) 1 := fun s hs ↦
    ⟨hoff0.trans hs.1, hs.2.trans_le hoff1⟩
  have hL : (∫ s in Set.Ico (0 : ℝ) 1, g s) = ∫ s : ℝ, g s := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1; funext s
    by_cases hs : s ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hsupp s (fun h ↦ hs (hsub h))]
  have hR : (∫ t in Set.Ico (0 : ℝ) 1, g (offset + lam * t)) =
      ∫ t : ℝ, g (offset + lam * t) := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1; funext t
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      symm; refine hsupp _ fun h ↦ ht ⟨?_, ?_⟩
      · nlinarith [h.1]
      · nlinarith [h.2]
  rw [hL, hR]
  have hcomp : ∫ t : ℝ, g (offset + lam * t) = lam⁻¹ * ∫ s : ℝ, g s := by
    calc
      ∫ t : ℝ, g (offset + lam * t)
          = |lam⁻¹| • ∫ s : ℝ, g (offset + s) :=
            Measure.integral_comp_mul_left (fun s ↦ g (offset + s)) lam
      _ = lam⁻¹ * ∫ s : ℝ, g (s + offset) := by
            rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [add_comm])
      _ = lam⁻¹ * ∫ s : ℝ, g s := by rw [integral_add_right_eq_self g offset]
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

/-- $d$-dimensional wavelet shift applying `wavCopy1D R r` in coordinate `0` and identity in all
other coordinates. -/
def polyWavCopy {d : ℕ} (R : ℕ) (r : Fin R) (e : PolyWavIdx d) : PolyWavIdx d :=
  fun i ↦ if i.1 = 0 then wavCopy1D R r (e i) else e i

theorem polyWavCopy_scaleLen {d : ℕ} (hd : 1 ≤ d) (R : ℕ) (r : Fin R) (e : PolyWavIdx d) :
    polyWavScaleLen (polyWavCopy R r e) = 2 ^ (R + 1) * polyWavScaleLen e := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [polyWavScaleLen_def, polyWavScaleLen_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : polyWavCopy R r e 0 = wavCopy1D R r (e 0) := by
    unfold polyWavCopy; simp
  have hsucc : ∀ j : Fin d', polyWavCopy R r e j.succ = e j.succ := fun j ↦ by
    unfold polyWavCopy; simp
  simp_rw [h0, hsucc, wavCopy1D_scaleLen]
  ring

theorem polyWavCopy_injective {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    Function.Injective (fun p : Fin R × PolyWavIdx d ↦ polyWavCopy R p.1 p.2) := by
  rintro ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ h
  let i0 : Fin d := ⟨0, hd⟩
  have h0 : wavCopy1D R r₁ (e₁ i0) = wavCopy1D R r₂ (e₂ i0) := by
    have hi := congrFun h i0
    unfold polyWavCopy at hi
    simpa [i0] using hi
  have hr_e0 := wavCopy1D_injective R (a₁ := (r₁, e₁ i0)) (a₂ := (r₂, e₂ i0)) h0
  have hr : r₁ = r₂ := congrArg Prod.fst hr_e0
  refine Prod.ext hr ?_
  funext i
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = i0 := Fin.ext hi0
    rw [hi_eq]; exact congrArg Prod.snd hr_e0
  · have hi := congrFun h i
    unfold polyWavCopy at hi
    simpa [hi0] using hi

/-- **Uniform $R$-copy self-reproduction of `polyWavBasisComplex`**: equivalence constants are
completely independent of `R`. -/
theorem exists_disjoint_copies_polyWavBasisComplex {p : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p ≤ 1) (hd : 1 ≤ d) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℕ, 1 ≤ R →
      ∃ σ : Fin R × ℕ → ℕ, Function.Injective σ ∧ ∀ r : Fin R,
        (∀ (F : Finset ℕ) (a : ℕ → ℂ),
          ‖∑ n ∈ F, a n • polyWavBasisComplex p d hd (σ (r, n))‖ ≤
            C₁ * ‖∑ n ∈ F, a n • polyWavBasisComplex p d hd n‖) ∧
        (∀ (F : Finset ℕ) (a : ℕ → ℂ),
          ‖∑ n ∈ F, a n • polyWavBasisComplex p d hd n‖ ≤
            C₂ * ‖∑ n ∈ F, a n • polyWavBasisComplex p d hd (σ (r, n))‖) := by
  classical
  have hp0 : 0 < p := Fact.out
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨A, B, hA_pos, hB_pos, hAB⟩ := exists_polyWavSqFun_equiv (p := p) (d' + 1) hp1
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hnorm_eq⟩ := exists_norm_polyWavVec_equiv (p := p) (d' + 1) hp1
  obtain ⟨K_w, hKw1, hKw⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff _ _).mp
      ((NormedSpace.isNormalizedQuasiUnconditionalBasis_iff _ _).mp
        (isNormalizedQuasiUnconditionalBasis_polyWavBasisComplex (p := p) hp1 hd)).1 |>.2.2
  have hQ := polydiscHardy_isQuasiNormedSpace ℂ (d' + 1) hp1
  set KH : ℝ := (2 : ℝ) ^ (1 / p - 1)
  have hKH_pos : 0 < KH := Real.rpow_pos_of_pos zero_lt_two _
  set D_part : ℝ := (B / A) ^ (1 / p) * (c₂ / c₁)
  have hDp_pos : 0 < D_part := mul_pos (Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _)
    (div_pos hc₂_pos hc₁_pos)
  set C_unif : ℝ := 2 * KH * D_part * K_w
  have hCu_pos : 0 < C_unif := by
    have hKw_pos : 0 < K_w := zero_lt_one.trans_le hKw1
    positivity
  refine ⟨C_unif, C_unif, hCu_pos, hCu_pos, fun R hR ↦ ?_⟩
  let eqv := polyWavIdxEquivNat (d' + 1) hd
  let σ : Fin R × ℕ → ℕ := fun ⟨r, n⟩ ↦ eqv (polyWavCopy R r (eqv.symm n))
  have hσ_inj : Function.Injective σ := by
    rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ h
    have h1 := eqv.injective h
    have h2 := polyWavCopy_injective hd R
      (a₁ := (r₁, eqv.symm n₁)) (a₂ := (r₂, eqv.symm n₂)) h1
    rcases Prod.mk.inj h2 with ⟨hr, he⟩
    exact Prod.ext hr (eqv.symm.injective he)
  refine ⟨σ, hσ_inj, fun r ↦ ?_⟩
  -- Core two-sided norm comparison on subsets with fixed parity `(e 0).1.1 = 0`
  have hpart_equiv : ∀ (isZero : Bool) (S : Finset (PolyWavIdx (d' + 1)))
      (a : PolyWavIdx (d' + 1) → ℂ),
      (∀ e ∈ S, decide ((e 0).1.1 = 0) = isZero) →
      ‖∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))‖ ≤
        D_part * ‖∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv e)‖ ∧
      ‖∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv e)‖ ≤
        D_part *
          ‖∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))‖ := by
    intro isZero S a hpar
    set lam : ℝ := ((2 : ℝ) ^ (R + 1))⁻¹
    have hlam_pos : 0 < lam := inv_pos.mpr (by positivity)
    set offset : ℝ := (if isZero then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) / ((2 : ℝ) ^ (R + 1))
    have h2R : 2 * R ≤ 2 ^ (R + 1) := two_mul_le_two_pow_succ R
    have hoff0 : 0 ≤ offset := by
      dsimp only [offset]; split_ifs <;> positivity
    have hoff1 : offset + lam ≤ 1 := by
      dsimp only [offset, lam]
      rw [← one_div, ← add_div, div_le_one (by positivity)]
      have hr : r.1 + 1 ≤ R := r.2
      have hcast : (2 * r.1 + 2 : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by
        exact_mod_cast (by omega : 2 * r.1 + 2 ≤ 2 ^ (R + 1))
      split_ifs <;> linarith
    let S_cp : Finset (PolyWavIdx (d' + 1)) := S.image (polyWavCopy R r)
    let c_orig : PolyWavIdx (d' + 1) → ℂ := fun e ↦ ((‖polyWavVec p (d' + 1) e‖ : ℂ))⁻¹ * a e
    let c_cp : PolyWavIdx (d' + 1) → ℂ := fun e' ↦
      if h : ∃ e ∈ S, polyWavCopy R r e = e' then
        ((‖polyWavVec p (d' + 1) e'‖ : ℂ))⁻¹ * a (Classical.choose h)
      else 0
    have hcopy_inj_r : Function.Injective (polyWavCopy R r) := fun e₁ e₂ h ↦
      congrArg Prod.snd (polyWavCopy_injective hd R (a₁ := (r, e₁)) (a₂ := (r, e₂)) h)
    have hccp_apply : ∀ e ∈ S,
        c_cp (polyWavCopy R r e) =
          ((‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ : ℂ))⁻¹ * a e := by
      intro e he
      have hex : ∃ e₀ ∈ S, polyWavCopy R r e₀ = polyWavCopy R r e := ⟨e, he, rfl⟩
      dsimp only [c_cp]
      rw [dite_eq_left hex]
      have hch : Classical.choose hex = e := hcopy_inj_r (Classical.choose_spec hex).2
      rw [hch]
    have hsum_orig : (∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv e)) =
        ∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [polyWavBasisComplex_apply hd (eqv e), Equiv.symm_apply_apply, smul_smul]
      dsimp only [c_orig]; rw [mul_comm]
    have hsum_cp : (∑ e ∈ S, a e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))) =
        ∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e' := by
      dsimp only [S_cp]
      rw [Finset.sum_image fun x _ y _ h ↦ hcopy_inj_r h]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [polyWavBasisComplex_apply hd (eqv (polyWavCopy R r e)), Equiv.symm_apply_apply,
        smul_smul, hccp_apply e he, mul_comm]
    -- Ratio of single term weights in polyWavSqFunSq
    have hterm_ratio : ∀ e ∈ S,
        (c₁ / c₂) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) *
            ((polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2) ≤
          (polyWavScaleLen (polyWavCopy R r e) : ℝ) * ‖c_cp (polyWavCopy R r e)‖ ^ 2 ∧
        (polyWavScaleLen (polyWavCopy R r e) : ℝ) * ‖c_cp (polyWavCopy R r e)‖ ^ 2 ≤
          (c₂ / c₁) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) *
            ((polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2) := by
      intro e he
      have hLcp : (polyWavScaleLen (polyWavCopy R r e) : ℝ) =
          (2 : ℝ) ^ (R + 1) * (polyWavScaleLen e : ℝ) := by
        exact_mod_cast polyWavCopy_scaleLen hd R r e
      have hne_o : 0 < ‖polyWavVec p (d' + 1) e‖ := norm_polyWavVec_pos hp1 e
      have hne_c : 0 < ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ :=
        norm_polyWavVec_pos hp1 (polyWavCopy R r e)
      have hco : ‖c_orig e‖ = ‖a e‖ / ‖polyWavVec p (d' + 1) e‖ := by
        dsimp only [c_orig]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hne_o.le, div_eq_inv_mul]
      have hcc : ‖c_cp (polyWavCopy R r e)‖ =
          ‖a e‖ / ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ := by
        rw [hccp_apply e he, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hne_c.le,
          div_eq_inv_mul]
      have hn_o := hnorm_eq e
      have hn_c := hnorm_eq (polyWavCopy R r e)
      rw [hLcp, Real.mul_rpow (by positivity) (polyWavScaleLen_cast_pos e).le] at hn_c
      have hpow_id : (2 : ℝ) ^ (R + 1) * (((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p))⁻¹ ^ 2 =
          ((2 : ℝ) ^ (R + 1)) ^ (2 / p) := by
        have hsum_ne : (1 : ℝ) + -(1 / 2 - 1 / p) * (2 : ℕ) ≠ 0 := by
          have : (1 : ℝ) + -(1 / 2 - 1 / p) * (2 : ℕ) = 2 / p := by push_cast; ring
          rw [this]; positivity
        rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_one_add' (by positivity) hsum_ne]
        congr 1; push_cast; ring
      have hratio_lo : (c₁ / c₂) * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) ≤
          ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ / ‖polyWavVec p (d' + 1) e‖ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hc₂_pos hne_o]
        calc
          c₁ * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) * ‖polyWavVec p (d' + 1) e‖
              ≤ c₁ * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) *
                  (c₂ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p)) :=
                mul_le_mul_of_nonneg_left hn_o.2 (by positivity)
          _ = c₂ * (c₁ * (((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) *
                (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p))) := by ring
          _ ≤ c₂ * ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ :=
                mul_le_mul_of_nonneg_left hn_c.1 hc₂_pos.le
          _ = ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ * c₂ := mul_comm _ _
      have hratio_hi : ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ / ‖polyWavVec p (d' + 1) e‖ ≤
          (c₂ / c₁) * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hne_o hc₁_pos]
        calc
          ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ * c₁
              ≤ c₂ * (((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) *
                  (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p)) * c₁ :=
                mul_le_mul_of_nonneg_right hn_c.2 hc₁_pos.le
          _ = c₂ * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) *
                (c₁ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p)) := by ring
          _ ≤ c₂ * ((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p) * ‖polyWavVec p (d' + 1) e‖ :=
                mul_le_mul_of_nonneg_left hn_o.1 (by positivity)
      rw [hLcp, hco, hcc]
      have h_id : (2 : ℝ) ^ (R + 1) * (polyWavScaleLen e : ℝ) *
          (‖a e‖ / ‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖) ^ 2 =
          (2 : ℝ) ^ (R + 1) *
            (‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ / ‖polyWavVec p (d' + 1) e‖)⁻¹ ^ 2 *
            ((polyWavScaleLen e : ℝ) * (‖a e‖ / ‖polyWavVec p (d' + 1) e‖) ^ 2) := by
        field_simp [hne_o.ne', hne_c.ne']
      rw [h_id]
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hinv := inv_anti₀ (div_pos hne_c hne_o) hratio_hi
        conv_lhs at hinv => rw [mul_inv, inv_div]
        have hsq := pow_le_pow_left₀ (by positivity) hinv 2
        rw [mul_pow] at hsq
        calc
          (c₁ / c₂) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p)
              = (2 : ℝ) ^ (R + 1) *
                  ((c₁ / c₂) ^ 2 * (((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p))⁻¹ ^ 2) := by
                rw [← hpow_id]; ring
          _ ≤ (2 : ℝ) ^ (R + 1) *
                (‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ /
                  ‖polyWavVec p (d' + 1) e‖)⁻¹ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hinv := inv_anti₀ (by positivity) hratio_lo
        conv_rhs at hinv => rw [mul_inv, inv_div]
        have hsq := pow_le_pow_left₀ (by positivity) hinv 2
        rw [mul_pow] at hsq
        calc
          (2 : ℝ) ^ (R + 1) *
              (‖polyWavVec p (d' + 1) (polyWavCopy R r e)‖ / ‖polyWavVec p (d' + 1) e‖)⁻¹ ^ 2
              ≤ (2 : ℝ) ^ (R + 1) *
                  ((c₂ / c₁) ^ 2 * (((2 : ℝ) ^ (R + 1)) ^ (1 / 2 - 1 / p))⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (c₂ / c₁) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) := by rw [← hpow_id]; ring
    -- Box membership under affine map s₀ = offset + lam * t₀
    have hbox_iff : ∀ e ∈ S, ∀ (t₀ : ℝ) (t' : Fin d' → ℝ),
        Fin.cons (offset + lam * t₀) t' ∈ polyWavBox (polyWavCopy R r e) ↔
          Fin.cons t₀ t' ∈ polyWavBox e := fun e he t₀ t' ↦ by
      have hpar_e : decide ((e 0).1.1 = 0) = isZero := hpar e he
      have hoff_eq : offset =
          (if (e 0).1.1 = 0 then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) / ((2 : ℝ) ^ (R + 1)) := by
        dsimp only [offset]; rw [← hpar_e]; by_cases h0 : (e 0).1.1 = 0 <;> simp [h0]
      have h0_eq : polyWavCopy R r e 0 = wavCopy1D R r (e 0) := by
        unfold polyWavCopy; simp
      have htail_eq : Fin.tail (polyWavCopy R r e) = Fin.tail e := by
        funext j; simp [polyWavCopy, Fin.tail]
      have hcons_cp : polyWavCopy R r e =
          Fin.cons (α := fun _ ↦ WavIdx) (wavCopy1D R r (e 0)) (Fin.tail e) := by
        funext i; refine Fin.cases h0_eq (fun j ↦ congrFun htail_eq j) i
      have hcons_e : e = Fin.cons (α := fun _ ↦ WavIdx) (e 0) (Fin.tail e) := by
        funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      conv_lhs => rw [hcons_cp, polyWavBox_cons]
      conv_rhs => rw [hcons_e, polyWavBox_cons]
      refine and_congr ?_ Iff.rfl
      rw [mem_wavInterval_wavCopy1D_iff R r (e 0) (offset + lam * t₀), ← hoff_eq]
      constructor
      · rintro ⟨t, ht, heq⟩
        have hteq : t = t₀ := mul_left_cancel₀ hlam_pos.ne' (add_left_cancel heq).symm
        rwa [← hteq]
      · intro ht₀; exact ⟨t₀, ht₀, rfl⟩
    have hsupp : ∀ (s₀ : ℝ) (t' : Fin d' → ℝ), s₀ ∉ Set.Ico offset (offset + lam) →
        polyWavSqFun S_cp c_cp (Fin.cons s₀ t') ^ p = 0 := fun s₀ t' hs₀ ↦ by
      have hsq0 : polyWavSqFunSq S_cp c_cp (Fin.cons s₀ t') = 0 := by
        rw [polyWavSqFunSq_def]
        refine Finset.sum_eq_zero fun e' he' ↦ ?_
        rcases Finset.mem_image.mp he' with ⟨e, heS, rfl⟩
        have hnot : Fin.cons s₀ t' ∉ polyWavBox (polyWavCopy R r e) := by
          intro hmem
          have h0_eq : polyWavCopy R r e 0 = wavCopy1D R r (e 0) := by
            unfold polyWavCopy; simp
          have hmem0 : s₀ ∈ wavInterval (wavCopy1D R r (e 0)) := by
            rw [polyWavBox_def, Set.mem_univ_pi] at hmem
            simpa [h0_eq] using hmem 0
          have hpar_e : decide ((e 0).1.1 = 0) = isZero := hpar e heS
          have hoff_eq : offset =
              (if (e 0).1.1 = 0 then (2 * r.1 : ℝ) else (2 * r.1 + 1 : ℝ)) /
                ((2 : ℝ) ^ (R + 1)) := by
            dsimp only [offset]; rw [← hpar_e]; by_cases h0 : (e 0).1.1 = 0 <;> simp [h0]
          rw [mem_wavInterval_wavCopy1D_iff R r (e 0) s₀, ← hoff_eq] at hmem0
          rcases hmem0 with ⟨t, ht, rfl⟩
          have ht01 := wavInterval_subset_Ico (e 0) ht
          exact hs₀ ⟨by nlinarith [ht01.1], by nlinarith [ht01.2]⟩
        exact Set.indicator_of_notMem hnot _
      rw [polyWavSqFun_def, hsq0, Real.sqrt_zero, Real.zero_rpow hp0.ne']
    -- Pointwise square-function comparison at (offset + lam * t₀, t')
    have hsq_pt : ∀ (t₀ : ℝ) (t' : Fin d' → ℝ),
        (c₁ / c₂) ^ p * (2 : ℝ) ^ (R + 1) * polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p ≤
          polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p ∧
        polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p ≤
          (c₂ / c₁) ^ p * (2 : ℝ) ^ (R + 1) * polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p := by
      intro t₀ t'
      have hsq_sq :
          (c₁ / c₂) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) *
              polyWavSqFunSq S c_orig (Fin.cons t₀ t') ≤
            polyWavSqFunSq S_cp c_cp (Fin.cons (offset + lam * t₀) t') ∧
          polyWavSqFunSq S_cp c_cp (Fin.cons (offset + lam * t₀) t') ≤
            (c₂ / c₁) ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) *
              polyWavSqFunSq S c_orig (Fin.cons t₀ t') := by
        rw [polyWavSqFunSq_def, polyWavSqFunSq_def]
        dsimp only [S_cp]
        rw [Finset.sum_image fun x _ y _ h ↦ hcopy_inj_r h, Finset.mul_sum, Finset.mul_sum]
        constructor
        · refine Finset.sum_le_sum fun e he ↦ ?_
          by_cases ht : Fin.cons t₀ t' ∈ polyWavBox e
          · have htc : Fin.cons (offset + lam * t₀) t' ∈ polyWavBox (polyWavCopy R r e) :=
              (hbox_iff e he t₀ t').mpr ht
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem htc]
            exact (hterm_ratio e he).1
          · have htc : Fin.cons (offset + lam * t₀) t' ∉ polyWavBox (polyWavCopy R r e) :=
              fun h ↦ ht ((hbox_iff e he t₀ t').mp h)
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htc, mul_zero]
        · refine Finset.sum_le_sum fun e he ↦ ?_
          by_cases ht : Fin.cons t₀ t' ∈ polyWavBox e
          · have htc : Fin.cons (offset + lam * t₀) t' ∈ polyWavBox (polyWavCopy R r e) :=
              (hbox_iff e he t₀ t').mpr ht
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem htc]
            exact (hterm_ratio e he).2
          · have htc : Fin.cons (offset + lam * t₀) t' ∉ polyWavBox (polyWavCopy R r e) :=
              fun h ↦ ht ((hbox_iff e he t₀ t').mp h)
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htc, mul_zero]
      have hrpow_id : ∀ x : ℝ, 0 < x →
          (x ^ 2 * ((2 : ℝ) ^ (R + 1)) ^ (2 / p) *
            polyWavSqFunSq S c_orig (Fin.cons t₀ t')) ^ (p / 2) =
          x ^ p * (2 : ℝ) ^ (R + 1) * polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p := fun x hx ↦ by
        rw [Real.mul_rpow (by positivity) (polyWavSqFunSq_nonneg _ _ _),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
          ← Real.rpow_mul (by positivity), polyWavSqFun_def, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (polyWavSqFunSq_nonneg _ _ _)]
        have h1 : ((2 : ℕ) : ℝ) * (p / 2) = p := by push_cast; ring
        have h2 : (2 / p) * (p / 2) = 1 := by field_simp [hp0.ne']
        have h3 : (1 / 2 : ℝ) * p = p / 2 := by ring
        rw [h1, h2, h3, Real.rpow_one]
      have hcp_eq : polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p =
          polyWavSqFunSq S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ (p / 2) := by
        rw [polyWavSqFun_def, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (polyWavSqFunSq_nonneg _ _ _), show (1 / 2 : ℝ) * p = p / 2 by ring]
      rw [hcp_eq]
      constructor
      · rw [← hrpow_id (c₁ / c₂) (div_pos hc₁_pos hc₂_pos)]
        exact Real.rpow_le_rpow (mul_nonneg (by positivity) (polyWavSqFunSq_nonneg _ _ _))
          hsq_sq.1 (by positivity)
      · rw [← hrpow_id (c₂ / c₁) (div_pos hc₂_pos hc₁_pos)]
        exact Real.rpow_le_rpow (polyWavSqFunSq_nonneg _ _ _) hsq_sq.2 (by positivity)
    -- Integrate via Fubini + 1D affine change of variables (lam * 2^(R+1) = 1!)
    have hint_cp_eq : ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1)) =
        lam * ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
          polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p) ∂(cubeMeasure d') := by
      have hfull := integrable_polyWavSqFun_rpow S_cp c_cp hp0
      have hpi : Integrable (fun q : ℝ × (Fin d' → ℝ) ↦
          polyWavSqFun S_cp c_cp (Fin.cons q.1 q.2) ^ p)
          (unitIntervalMeasure.prod (cubeMeasure d')) := by
        have hcomp : Measurable (fun q : ℝ × (Fin d' → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
          measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
        set M : ℝ := (Real.sqrt (∑ e' ∈ S_cp, (polyWavScaleLen e' : ℝ) * ‖c_cp e'‖ ^ 2)) ^ p
        refine Integrable.mono' (integrable_const M)
          (((measurable_polyWavSqFun S_cp c_cp).pow_const p).comp hcomp).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
        exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
          (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S_cp c_cp _)) hp0.le
      rw [integral_cubeMeasure_succ hfull]
      have hswap := integral_integral_swap
        (f := fun s₀ t' ↦ polyWavSqFun S_cp c_cp (Fin.cons s₀ t') ^ p) hpi
      rw [unitIntervalMeasure_def] at hswap
      rw [hswap, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t' ↦ ?_)
      exact integral_Ico_affine_support hlam_pos hoff0 hoff1
        (fun s₀ ↦ polyWavSqFun S_cp c_cp (Fin.cons s₀ t') ^ p) (fun s₀ hs₀ ↦ hsupp s₀ t' hs₀)
    have hint_orig_eq : ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1)) =
        ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
          polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d') := by
      have hfull := integrable_polyWavSqFun_rpow S c_orig hp0
      have hpi : Integrable (fun q : ℝ × (Fin d' → ℝ) ↦
          polyWavSqFun S c_orig (Fin.cons q.1 q.2) ^ p)
          (unitIntervalMeasure.prod (cubeMeasure d')) := by
        have hcomp : Measurable (fun q : ℝ × (Fin d' → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
          measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
        set M : ℝ := (Real.sqrt (∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2)) ^ p
        refine Integrable.mono' (integrable_const M)
          (((measurable_polyWavSqFun S c_orig).pow_const p).comp hcomp).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
        exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
          (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S c_orig _)) hp0.le
      rw [integral_cubeMeasure_succ hfull]
      have hswap := integral_integral_swap
        (f := fun t₀ t' ↦ polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) hpi
      rw [unitIntervalMeasure_def] at hswap
      exact hswap
    have hlam_cancel : lam * (2 : ℝ) ^ (R + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hint_aff_orig : Integrable (fun q : ℝ × (Fin d' → ℝ) ↦
        polyWavSqFun S c_orig (Fin.cons q.1 q.2) ^ p)
        (unitIntervalMeasure.prod (cubeMeasure d')) := by
      have hcomp : Measurable (fun q : ℝ × (Fin d' → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
        measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
          (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
      set M : ℝ := (Real.sqrt (∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2)) ^ p
      refine Integrable.mono' (integrable_const M)
        (((measurable_polyWavSqFun S c_orig).pow_const p).comp hcomp).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
      exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
        (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S c_orig _)) hp0.le
    have hint_aff_cp : Integrable (fun q : ℝ × (Fin d' → ℝ) ↦
        polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * q.1) q.2) ^ p)
        (unitIntervalMeasure.prod (cubeMeasure d')) := by
      have hcomp : Measurable (fun q : ℝ × (Fin d' → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) (offset + lam * q.1) q.2) :=
        measurable_pi_iff.mpr fun i ↦ Fin.cases
          (measurable_const.add (measurable_const.mul measurable_fst))
          (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
      set M : ℝ := (Real.sqrt (∑ e' ∈ S_cp, (polyWavScaleLen e' : ℝ) * ‖c_cp e'‖ ^ 2)) ^ p
      refine Integrable.mono' (integrable_const M)
        (((measurable_polyWavSqFun S_cp c_cp).pow_const p).comp hcomp).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
      exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
        (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S_cp c_cp _)) hp0.le
    have hint_comp_hi : ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1)) ≤
        (c₂ / c₁) ^ p * ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1)) := by
      rw [hint_cp_eq, hint_orig_eq]
      calc
        lam * ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
            polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p) ∂(cubeMeasure d')
            ≤ lam * ∫ t', ((c₂ / c₁) ^ p * (2 : ℝ) ^ (R + 1) *
                ∫ t₀ in Set.Ico (0 : ℝ) 1,
                  polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d') := by
              refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
              refine integral_mono hint_aff_cp.integral_prod_right
                (hint_aff_orig.integral_prod_right.const_mul _) fun t' ↦ ?_
              rw [← integral_const_mul]
              refine integral_mono ?_ ?_ fun t₀ ↦ (hsq_pt t₀ t').2
              · have hm : Measurable (fun t₀ : ℝ ↦
                    Fin.cons (α := fun _ ↦ ℝ) (offset + lam * t₀) t') :=
                  measurable_pi_iff.mpr fun i ↦ Fin.cases
                    (measurable_const.add (measurable_const.mul measurable_id))
                    (fun _ ↦ measurable_const) i
                set M : ℝ := (Real.sqrt (∑ e' ∈ S_cp, (polyWavScaleLen e' : ℝ) * ‖c_cp e'‖ ^ 2)) ^ p
                exact Integrable.mono' (integrable_const M)
                  (((measurable_polyWavSqFun S_cp c_cp).pow_const p).comp hm).aestronglyMeasurable
                  (Eventually.of_forall fun t₀ ↦ by
                    dsimp only [Function.comp_apply]
                    rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
                    exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
                      (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S_cp c_cp _)) hp0.le)
              · have hm : Measurable (fun t₀ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t₀ t') :=
                  measurable_pi_iff.mpr fun i ↦
                    Fin.cases measurable_id (fun _ ↦ measurable_const) i
                set M : ℝ := (Real.sqrt (∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2)) ^ p
                exact (Integrable.mono' (integrable_const M)
                  (((measurable_polyWavSqFun S c_orig).pow_const p).comp hm).aestronglyMeasurable
                  (Eventually.of_forall fun t₀ ↦ by
                    dsimp only [Function.comp_apply]
                    rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
                    exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
                      (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S c_orig _)) hp0.le)).const_mul _
        _ = (c₂ / c₁) ^ p * ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
              polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d') := by
              rw [integral_const_mul, ← mul_assoc,
                show lam * ((c₂ / c₁) ^ p * (2 : ℝ) ^ (R + 1)) =
                  (c₂ / c₁) ^ p * (lam * (2 : ℝ) ^ (R + 1)) by ring,
                hlam_cancel, mul_one]
    have hint_comp_lo : (c₁ / c₂) ^ p * ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1)) ≤
        ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1)) := by
      rw [hint_cp_eq, hint_orig_eq]
      calc
        (c₁ / c₂) ^ p * ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
            polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d')
            = lam * ∫ t', ((c₁ / c₂) ^ p * (2 : ℝ) ^ (R + 1) *
                ∫ t₀ in Set.Ico (0 : ℝ) 1,
                  polyWavSqFun S c_orig (Fin.cons t₀ t') ^ p) ∂(cubeMeasure d') := by
              rw [integral_const_mul, ← mul_assoc,
                show lam * ((c₁ / c₂) ^ p * (2 : ℝ) ^ (R + 1)) =
                  (c₁ / c₂) ^ p * (lam * (2 : ℝ) ^ (R + 1)) by ring,
                hlam_cancel, mul_one]
        _ ≤ lam * ∫ t', (∫ t₀ in Set.Ico (0 : ℝ) 1,
              polyWavSqFun S_cp c_cp (Fin.cons (offset + lam * t₀) t') ^ p) ∂(cubeMeasure d') := by
              refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
              refine integral_mono (hint_aff_orig.integral_prod_right.const_mul _)
                hint_aff_cp.integral_prod_right fun t' ↦ ?_
              rw [← integral_const_mul]
              refine integral_mono ?_ ?_ fun t₀ ↦ (hsq_pt t₀ t').1
              · have hm : Measurable (fun t₀ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t₀ t') :=
                  measurable_pi_iff.mpr fun i ↦
                    Fin.cases measurable_id (fun _ ↦ measurable_const) i
                set M : ℝ := (Real.sqrt (∑ e ∈ S, (polyWavScaleLen e : ℝ) * ‖c_orig e‖ ^ 2)) ^ p
                exact (Integrable.mono' (integrable_const M)
                  (((measurable_polyWavSqFun S c_orig).pow_const p).comp hm).aestronglyMeasurable
                  (Eventually.of_forall fun t₀ ↦ by
                    dsimp only [Function.comp_apply]
                    rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
                    exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
                      (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S c_orig _)) hp0.le)).const_mul _
              · have hm : Measurable (fun t₀ : ℝ ↦
                    Fin.cons (α := fun _ ↦ ℝ) (offset + lam * t₀) t') :=
                  measurable_pi_iff.mpr fun i ↦ Fin.cases
                    (measurable_const.add (measurable_const.mul measurable_id))
                    (fun _ ↦ measurable_const) i
                set M : ℝ := (Real.sqrt (∑ e' ∈ S_cp, (polyWavScaleLen e' : ℝ) * ‖c_cp e'‖ ^ 2)) ^ p
                exact Integrable.mono' (integrable_const M)
                  (((measurable_polyWavSqFun S_cp c_cp).pow_const p).comp hm).aestronglyMeasurable
                  (Eventually.of_forall fun t₀ ↦ by
                    dsimp only [Function.comp_apply]
                    rw [Real.norm_of_nonneg (Real.rpow_nonneg (polyWavSqFun_nonneg _ _ _) p)]
                    exact Real.rpow_le_rpow (polyWavSqFun_nonneg _ _ _)
                      (Real.sqrt_le_sqrt (polyWavSqFunSq_le_sum S_cp c_cp _)) hp0.le)
    rw [hsum_orig, hsum_cp]
    constructor
    · have hp_bd : ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p ≤
          (B / A) * (c₂ / c₁) ^ p * ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p := by
        calc
          ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p
              ≤ B * ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1)) := (hAB S_cp c_cp).2
          _ ≤ B * ((c₂ / c₁) ^ p * ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1))) :=
                mul_le_mul_of_nonneg_left hint_comp_hi hB_pos.le
          _ = (B / A) * (c₂ / c₁) ^ p *
                (A * ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1))) := by
                field_simp [hA_pos.ne']
          _ ≤ (B / A) * (c₂ / c₁) ^ p * ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p :=
                mul_le_mul_of_nonneg_left (hAB S c_orig).1 (by positivity)
      calc
        ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖
            = (‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
                Real.rpow_one]
        _ ≤ ((B / A) * (c₂ / c₁) ^ p *
              ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hp_bd
                (by positivity)
        _ = D_part * ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ := by
              dsimp only [D_part]
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p),
                Real.mul_rpow (div_pos hB_pos hA_pos).le (by positivity),
                ← Real.rpow_mul (div_pos hc₂_pos hc₁_pos).le, mul_one_div_cancel hp0.ne',
                Real.rpow_one, ← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
                mul_one_div_cancel hp0.ne', Real.rpow_one]
    · have hp_bd : ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p ≤
          (B / A) * (c₂ / c₁) ^ p * ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p := by
        have hinv_p : ((c₁ / c₂) ^ p)⁻¹ = (c₂ / c₁) ^ p := by
          rw [← Real.inv_rpow (div_pos hc₁_pos hc₂_pos).le, inv_div]
        have hint_rev : ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1)) ≤
            (c₂ / c₁) ^ p * ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1)) := by
          rw [← hinv_p, le_inv_mul_iff₀ (by positivity)]
          exact hint_comp_lo
        calc
          ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p
              ≤ B * ∫ t, polyWavSqFun S c_orig t ^ p ∂(cubeMeasure (d' + 1)) := (hAB S c_orig).2
          _ ≤ B * ((c₂ / c₁) ^ p * ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1))) :=
                mul_le_mul_of_nonneg_left hint_rev hB_pos.le
          _ = (B / A) * (c₂ / c₁) ^ p *
                (A * ∫ s, polyWavSqFun S_cp c_cp s ^ p ∂(cubeMeasure (d' + 1))) := by
                field_simp [hA_pos.ne']
          _ ≤ (B / A) * (c₂ / c₁) ^ p * ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p :=
                mul_le_mul_of_nonneg_left (hAB S_cp c_cp).1 (by positivity)
      calc
        ‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖
            = (‖∑ e ∈ S, c_orig e • polyWavVec p (d' + 1) e‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
                Real.rpow_one]
        _ ≤ ((B / A) * (c₂ / c₁) ^ p *
              ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hp_bd
                (by positivity)
        _ = D_part * ‖∑ e' ∈ S_cp, c_cp e' • polyWavVec p (d' + 1) e'‖ := by
              dsimp only [D_part]
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p),
                Real.mul_rpow (div_pos hB_pos hA_pos).le (by positivity),
                ← Real.rpow_mul (div_pos hc₂_pos hc₁_pos).le, mul_one_div_cancel hp0.ne',
                Real.rpow_one, ← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
                mul_one_div_cancel hp0.ne', Real.rpow_one]
  -- Combine `isZero = true` and `isZero = false` via unconditionality `K_w`
  have hbasis_ub :=
    ((NormedSpace.isNormalizedQuasiUnconditionalBasis_iff _ _).mp
      (isNormalizedQuasiUnconditionalBasis_polyWavBasisComplex (p := p) hp1 hd)).1
  have hproj_sub : ∀ (τ₁ τ₂ : Finset ℕ) (b : ℕ → ℂ), τ₁ ⊆ τ₂ →
      ‖∑ n ∈ τ₁, b n • polyWavBasisComplex p (d' + 1) hd n‖ ≤
        K_w * ‖∑ n ∈ τ₂, b n • polyWavBasisComplex p (d' + 1) hd n‖ := fun τ₁ τ₂ b hsub ↦ by
    let x := ∑ n ∈ τ₂, b n • polyWavBasisComplex p (d' + 1) hd n
    have hrew : (∑ n ∈ τ₁, b n • polyWavBasisComplex p (d' + 1) hd n) =
        ∑ n ∈ τ₁, ((1 : ℂ) * polyWavDualComplex p (d' + 1) hd n x) •
          polyWavBasisComplex p (d' + 1) hd n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [one_mul, hbasis_ub.eval_sum τ₂ b n, ite_eq_left (hsub hn)]
    rw [hrew]
    exact hKw x τ₁ (fun _ ↦ 1) (fun _ _ ↦ by simp)
  constructor
  · intro F a
    let S := F.image eqv.symm
    let S₀ := S.filter fun e ↦ (e 0).1.1 = 0
    let S₁ := S.filter fun e ↦ (e 0).1.1 ≠ 0
    let a' : PolyWavIdx (d' + 1) → ℂ := fun e ↦ a (eqv e)
    have hsum_cp : (∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))) =
        (∑ e ∈ S₀, a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))) +
        (∑ e ∈ S₁, a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))) := by
      rw [Finset.sum_filter_add_sum_filter_not S (fun e ↦ (e 0).1.1 = 0)]
      dsimp only [S]
      rw [Finset.sum_image fun x _ y _ h ↦ eqv.symm.injective h]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [a', σ]; rw [Equiv.apply_symm_apply]
    have hsum_sub : ∀ U : Finset (PolyWavIdx (d' + 1)), U ⊆ S →
        ‖∑ e ∈ U, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)‖ ≤
          K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n‖ := fun U hU ↦ by
      have hrew : (∑ e ∈ U, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)) =
          ∑ n ∈ U.image eqv, a n • polyWavBasisComplex p (d' + 1) hd n := by
        rw [Finset.sum_image fun x _ y _ h ↦ eqv.injective h]
      rw [hrew]
      refine hproj_sub (U.image eqv) F a fun n hn ↦ ?_
      rcases Finset.mem_image.mp hn with ⟨e, heU, rfl⟩
      rcases Finset.mem_image.mp (hU heU) with ⟨m, hmF, rfl⟩
      simpa only [Equiv.apply_symm_apply] using hmF
    have h0 := (hpart_equiv true S₀ a' fun e he ↦ by
      simp [(Finset.mem_filter.mp he).2]).1
    have h1 := (hpart_equiv false S₁ a' fun e he ↦ by
      simp [(Finset.mem_filter.mp he).2]).1
    calc
      ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))‖
          ≤ KH *
              (‖∑ e ∈ S₀,
                  a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))‖ +
               ‖∑ e ∈ S₁,
                  a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))‖) := by
            rw [hsum_cp]; exact hQ.norm_add_le _ _
      _ ≤ KH * (D_part * (K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n‖) +
            D_part * (K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (h0.trans (mul_le_mul_of_nonneg_left (hsum_sub S₀ (Finset.filter_subset _ S))
                hDp_pos.le))
              (h1.trans (mul_le_mul_of_nonneg_left (hsum_sub S₁ (Finset.filter_subset _ S))
                hDp_pos.le))) hKH_pos.le
      _ = C_unif * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n‖ := by
            dsimp only [C_unif]; ring
  · intro F a
    let S := F.image eqv.symm
    let S₀ := S.filter fun e ↦ (e 0).1.1 = 0
    let S₁ := S.filter fun e ↦ (e 0).1.1 ≠ 0
    let a' : PolyWavIdx (d' + 1) → ℂ := fun e ↦ a (eqv e)
    have hsum_orig : (∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n) =
        (∑ e ∈ S₀, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)) +
        (∑ e ∈ S₁, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)) := by
      rw [Finset.sum_filter_add_sum_filter_not S (fun e ↦ (e 0).1.1 = 0)]
      dsimp only [S]
      rw [Finset.sum_image fun x _ y _ h ↦ eqv.symm.injective h]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [a']; rw [Equiv.apply_symm_apply]
    have hsum_sub_cp : ∀ U : Finset (PolyWavIdx (d' + 1)), U ⊆ S →
        ‖∑ e ∈ U, a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))‖ ≤
          K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))‖ := fun U hU ↦ by
      have hinj_σr : Function.Injective (fun n ↦ σ (r, n)) := fun n₁ n₂ h ↦
        congrArg Prod.snd (hσ_inj (a₁ := (r, n₁)) (a₂ := (r, n₂)) h)
      let b : ℕ → ℂ := fun m ↦
        if h : ∃ n ∈ F, σ (r, n) = m then a (Classical.choose h) else 0
      have hb_app : ∀ n ∈ F, b (σ (r, n)) = a n := fun n hn ↦ by
        have hex : ∃ m ∈ F, σ (r, m) = σ (r, n) := ⟨n, hn, rfl⟩
        dsimp only [b]; rw [dite_eq_left hex]
        rw [hinj_σr (Classical.choose_spec hex).2]
      let τ₂ := F.image (fun n ↦ σ (r, n))
      let τ₁ := U.image (fun e ↦ eqv (polyWavCopy R r e))
      have hτ_sub : τ₁ ⊆ τ₂ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨e, heU, rfl⟩
        rcases Finset.mem_image.mp (hU heU) with ⟨n, hnF, rfl⟩
        exact Finset.mem_image.mpr ⟨n, hnF, rfl⟩
      have hrew1 :
          (∑ e ∈ U, a' e • polyWavBasisComplex p (d' + 1) hd (eqv (polyWavCopy R r e))) =
          ∑ m ∈ τ₁, b m • polyWavBasisComplex p (d' + 1) hd m := by
        dsimp only [τ₁]
        rw [Finset.sum_image fun x _ y _ h ↦
          congrArg Prod.snd
            (polyWavCopy_injective hd R (a₁ := (r, x)) (a₂ := (r, y)) (eqv.injective h))]
        refine Finset.sum_congr rfl fun e heU ↦ ?_
        rcases Finset.mem_image.mp (hU heU) with ⟨n, hnF, rfl⟩
        have hσeq : eqv (polyWavCopy R r (eqv.symm n)) = σ (r, n) := rfl
        dsimp only [a']
        rw [Equiv.apply_symm_apply, hσeq, hb_app n hnF]
      have hrew2 : (∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))) =
          ∑ m ∈ τ₂, b m • polyWavBasisComplex p (d' + 1) hd m := by
        dsimp only [τ₂]
        rw [Finset.sum_image fun x _ y _ h ↦ hinj_σr h]
        refine Finset.sum_congr rfl fun n hnF ↦ by rw [hb_app n hnF]
      rw [hrew1, hrew2]
      exact hproj_sub τ₁ τ₂ b hτ_sub
    have h0 := (hpart_equiv true S₀ a' fun e he ↦ by
      simp [(Finset.mem_filter.mp he).2]).2
    have h1 := (hpart_equiv false S₁ a' fun e he ↦ by
      simp [(Finset.mem_filter.mp he).2]).2
    calc
      ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd n‖
          ≤ KH * (‖∑ e ∈ S₀, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)‖ +
              ‖∑ e ∈ S₁, a' e • polyWavBasisComplex p (d' + 1) hd (eqv e)‖) := by
            rw [hsum_orig]; exact hQ.norm_add_le _ _
      _ ≤ KH * (D_part * (K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))‖) +
            D_part * (K_w * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (h0.trans (mul_le_mul_of_nonneg_left (hsum_sub_cp S₀ (Finset.filter_subset _ S))
                hDp_pos.le))
              (h1.trans (mul_le_mul_of_nonneg_left (hsum_sub_cp S₁ (Finset.filter_subset _ S))
                hDp_pos.le))) hKH_pos.le
      _ = C_unif * ‖∑ n ∈ F, a n • polyWavBasisComplex p (d' + 1) hd (σ (r, n))‖ := by
            dsimp only [C_unif]; ring

/-- **Uniform $R$-copy self-reproduction of `polyWavBasisK`** over every `𝕜 ∈ {ℝ, ℂ}` acting via
`NormedAlgebra 𝕜 ℂ`: equivalence constants `C₁, C₂ > 0` are independent of `R`. -/
theorem exists_disjoint_copies_polyWavBasisK (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p ≤ 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℕ, 1 ≤ R →
      ∃ σ : Fin R × ℕ → ℕ, Function.Injective σ ∧ ∀ r : Fin R,
        (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
          ‖∑ n ∈ F, a n • polyWavBasisK 𝕜 p d hd (σ (r, n))‖ ≤
            C₁ * ‖∑ n ∈ F, a n • polyWavBasisK 𝕜 p d hd n‖) ∧
        (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
          ‖∑ n ∈ F, a n • polyWavBasisK 𝕜 p d hd n‖ ≤
            C₂ * ‖∑ n ∈ F, a n • polyWavBasisK 𝕜 p d hd (σ (r, n))‖) := by
  classical
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hC⟩ :=
    exists_disjoint_copies_polyWavBasisComplex (p := p) d hp1 hd
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun R hR ↦ ?_⟩
  obtain ⟨σC, hσC_inj, hσC⟩ := hC R hR
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let σ : Fin R × ℕ → ℕ := fun ⟨r, m⟩ ↦ 2 * σC (r, m / 2) + m % 2
    have hσ_inj : Function.Injective σ := by
      rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ h
      have hmod : m₁ % 2 = m₂ % 2 := by
        have hm := congrArg (· % 2) h; dsimp only [σ] at hm; omega
      have hdiv : σC (r₁, m₁ / 2) = σC (r₂, m₂ / 2) := by dsimp only [σ] at h; omega
      have hpair := hσC_inj hdiv
      have hr : r₁ = r₂ := congrArg Prod.fst hpair
      have hq : m₁ / 2 = m₂ / 2 := congrArg Prod.snd hpair
      exact Prod.ext hr (by omega)
    have hsmul_K : ∀ (c : 𝕜) (f : PolydiscHardy p d), c • f = ((RCLike.re c : ℝ) : ℂ) • f := by
      intro c f
      have hc : c = (RCLike.re c : 𝕜) := by
        have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; exact h.symm
      calc
        c • f = (RCLike.re c : 𝕜) • f := by conv_lhs => rw [hc]
        _ = (algebraMap 𝕜 ℂ (RCLike.re c : 𝕜)) • f := (algebraMap_smul ℂ _ f).symm
        _ = ((RCLike.re c : ℝ) : ℂ) • f := by rw [algebraMap_rclike_ofReal_eq 𝕜]
    refine ⟨σ, hσ_inj, fun r ↦ ?_⟩
    have hpair_rew : ∀ (F : Finset ℕ) (a : ℕ → 𝕜) (f : ℕ → ℕ),
        (∑ m ∈ F, a m • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd)
            (2 * f (m / 2) + m % 2)) =
          ∑ k ∈ F.image (· / 2),
            (((if 2 * k ∈ F then RCLike.re (a (2 * k)) else 0 : ℝ) : ℂ) +
              ((if 2 * k + 1 ∈ F then RCLike.re (a (2 * k + 1)) else 0 : ℝ) : ℂ) * Complex.I) •
              polyWavBasisComplex p d hd (f k) := fun F a f ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := (· / 2))
        (fun m hm ↦ Finset.mem_image_of_mem (· / 2) hm)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : F.filter (fun m ↦ m / 2 = k) =
          (if 2 * k ∈ F then {2 * k} else ∅) ∪ (if 2 * k + 1 ∈ F then {2 * k + 1} else ∅) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hm, hdiv⟩
          rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
          · have hj : j = k := by omega
            subst hj; left; simp [hm]
          · have hj : j = k := by omega
            subst hj; right; simp [hm]
        · rintro (h | h)
          · by_cases h2k : 2 * k ∈ F
            · rw [ite_eq_left h2k, Finset.mem_singleton] at h; subst h; exact ⟨h2k, by omega⟩
            · rw [ite_eq_right h2k] at h; exact absurd h (Finset.notMem_empty _)
          · by_cases h2k1 : 2 * k + 1 ∈ F
            · rw [ite_eq_left h2k1, Finset.mem_singleton] at h; subst h; exact ⟨h2k1, by omega⟩
            · rw [ite_eq_right h2k1] at h; exact absurd h (Finset.notMem_empty _)
      have hdisj : Disjoint (if 2 * k ∈ F then ({2 * k} : Finset ℕ) else ∅)
          (if 2 * k + 1 ∈ F then {2 * k + 1} else ∅) := by
        split_ifs <;> simp
      rw [hfilt, Finset.sum_union hdisj, add_smul, mul_comm _ Complex.I, ← smul_smul]
      congr 1
      · by_cases h2k : 2 * k ∈ F
        · rw [ite_eq_left h2k, ite_eq_left h2k, Finset.sum_singleton,
            show 2 * f (2 * k / 2) + 2 * k % 2 = 2 * f k by
              rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, add_zero],
            NormedSpace.quasiRealBasis_even, hsmul_K]
        · rw [ite_eq_right h2k, ite_eq_right h2k, Finset.sum_empty, Complex.ofReal_zero, zero_smul]
      · by_cases h2k1 : 2 * k + 1 ∈ F
        · rw [ite_eq_left h2k1, ite_eq_left h2k1, Finset.sum_singleton,
            show 2 * f ((2 * k + 1) / 2) + (2 * k + 1) % 2 = 2 * f k + 1 by
              rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega],
            NormedSpace.quasiRealBasis_odd, hsmul_K, smul_smul, mul_comm, ← smul_smul]
        · rw [ite_eq_right h2k1, ite_eq_right h2k1, Finset.sum_empty, Complex.ofReal_zero,
            zero_smul, smul_zero]
    constructor
    · intro F a
      rw [polyWavBasisK_of_I_eq_zero 𝕜 hd hI]
      have hL := hpair_rew F a (fun k ↦ σC (r, k))
      have hR := hpair_rew F a id
      have hR' : (∑ m ∈ F, a m • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) m) =
          ∑ m ∈ F, a m • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd)
            (2 * id (m / 2) + m % 2) := Finset.sum_congr rfl fun m _ ↦ by
        congr 2; dsimp only [id]; omega
      rw [hR', hR]
      dsimp only [σ]
      rw [hL]
      exact (hσC r).1 (F.image (· / 2)) _
    · intro F a
      rw [polyWavBasisK_of_I_eq_zero 𝕜 hd hI]
      have hL := hpair_rew F a (fun k ↦ σC (r, k))
      have hR := hpair_rew F a id
      have hR' : (∑ m ∈ F, a m • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) m) =
          ∑ m ∈ F, a m • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd)
            (2 * id (m / 2) + m % 2) := Finset.sum_congr rfl fun m _ ↦ by
        congr 2; dsimp only [id]; omega
      rw [hR', hR]
      dsimp only [σ]
      rw [hL]
      exact (hσC r).2 (F.image (· / 2)) _
  · refine ⟨σC, hσC_inj, fun r ↦ ?_⟩
    have hsmul_C : ∀ (c : 𝕜) (f : PolydiscHardy p d), c • f = (algebraMap 𝕜 ℂ c) • f :=
      fun c f ↦ (algebraMap_smul ℂ c f).symm
    constructor
    · intro F a
      rw [polyWavBasisK_of_I_ne_zero 𝕜 hd hI]
      simp_rw [hsmul_C]
      exact (hσC r).1 F (fun n ↦ algebraMap 𝕜 ℂ (a n))
    · intro F a
      rw [polyWavBasisK_of_I_ne_zero 𝕜 hd hI]
      simp_rw [hsmul_C]
      exact (hσC r).2 F (fun n ↦ algebraMap 𝕜 ℂ (a n))

end SelfReproduction

end PolydiscHardyCopy
