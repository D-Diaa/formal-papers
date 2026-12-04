module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliCurves
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellPerturb

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus

/-!
# Exterior Homogeneous Perturbation Outside Conical Neighborhoods

Wraps `NoellPerturb.exists_local_psh_perturbation_bounded` together with the non-existence of
analytic harmonic curves off the harmonic lines (`BharaliCurves.no_harmonic_curve_off_lines`) to
construct a smooth `2 * k`-homogeneous perturbation `G` of `P = hermitianPart Q` on `ℂ²` with:

* two-sided radial gap `A_G * ‖z‖ ^ (2 * k) ≤ P z - G z ≤ (20 / 3) * A_G * ‖z‖ ^ (2 * k)`
  for all `z ∈ ℂ²`;
* strict Levi positivity `c_G * ‖z‖ ^ (2 * k - 2) * ‖v‖ ^ 2 ≤ (leviForm G z v v).re` for all
  `z ≠ 0` outside the open conical neighborhood `avoidCone α ρ` of the harmonic lines
  `{z₀ = α_j * z₁}`.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace Complex

public section

/-- Open conical neighborhood of radius `ρ` around the complex lines `z₀ = α j * z₁`. -/
def avoidCone {r : ℕ} (α : Fin r → ℂ) (ρ : ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  ⋃ j : Fin r, {z | ‖z.ofLp 0 - α j * z.ofLp 1‖ < ρ * ‖z.ofLp 1‖}

theorem mem_avoidCone_iff {r : ℕ} (α : Fin r → ℂ) (ρ : ℝ) {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ avoidCone α ρ ↔ ∃ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ < ρ * ‖z.ofLp 1‖ := by
  simp [avoidCone]

theorem isOpen_avoidCone {r : ℕ} (α : Fin r → ℂ) (ρ : ℝ) : IsOpen (avoidCone α ρ) := by
  refine isOpen_iUnion fun j ↦ isOpen_lt ?_ ?_
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.sub
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous)).norm
  · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.norm

theorem avoidCone_smul_iff {r : ℕ} (α : Fin r → ℂ) (ρ : ℝ) {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℂ (Fin 2)} :
    t • z ∈ avoidCone α ρ ↔ z ∈ avoidCone α ρ := by
  simp only [mem_avoidCone_iff]
  refine exists_congr fun j ↦ ?_
  have h1 : (t • z).ofLp 0 - α j * (t • z).ofLp 1 = (t : ℂ) * (z.ofLp 0 - α j * z.ofLp 1) := by
    simp only [PiLp.smul_apply, Complex.real_smul]; ring
  have h2 : (t • z).ofLp 1 = (t : ℂ) * z.ofLp 1 := by
    simp only [PiLp.smul_apply, Complex.real_smul]
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_of_nonneg ht.le, mul_left_comm]
  exact mul_lt_mul_iff_right₀ ht

theorem notMem_avoidCone_zero {r : ℕ} (α : Fin r → ℂ) (ρ : ℝ) :
    (0 : EuclideanSpace ℂ (Fin 2)) ∉ avoidCone α ρ := by
  simp [mem_avoidCone_iff]

/-- Complement of `{0}` and the complex lines `z₀ = α j * z₁` (`j : Fin r`). -/
def offLines {r : ℕ} (α : Fin r → ℂ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | z ≠ 0 ∧ ∀ j : Fin r, z.ofLp 0 ≠ α j * z.ofLp 1}

@[simp] theorem mem_offLines_iff {r : ℕ} (α : Fin r → ℂ) {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ offLines α ↔ z ≠ 0 ∧ ∀ j : Fin r, z.ofLp 0 ≠ α j * z.ofLp 1 := Iff.rfl

theorem isOpen_offLines {r : ℕ} (α : Fin r → ℂ) : IsOpen (offLines α) := by
  have heq : offLines α = ({(0 : EuclideanSpace ℂ (Fin 2))}ᶜ) ∩
      ⋂ j : Fin r, {z : EuclideanSpace ℂ (Fin 2) | z.ofLp 0 - α j * z.ofLp 1 ≠ 0} := by
    ext z
    simp [offLines, sub_eq_zero]
  rw [heq]
  refine isOpen_compl_singleton.inter (isOpen_iInter_of_finite fun j ↦ ?_)
  exact isOpen_ne_fun
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.sub
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous))
    continuous_const

theorem sphere_diff_avoidCone_subset_offLines {r : ℕ} (α : Fin r → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 \ avoidCone α ρ ⊆ offLines α := by
  intro z ⟨hz_sph, hz_not⟩
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0; simp at hz_sph
  refine ⟨hz_ne, fun j heq ↦ hz_not ?_⟩
  have hz1 : z.ofLp 1 ≠ 0 := by
    intro h1
    apply hz_ne
    ext i; fin_cases i
    · simpa [h1] using heq
    · exact h1
  rw [mem_avoidCone_iff]
  refine ⟨j, ?_⟩
  rw [heq, sub_self, norm_zero]
  exact mul_pos hρ (norm_pos_iff.mpr hz1)

/-- Exact characterization of the harmonic complex lines of `hermitianPart Q` in terms of the
finite slope set `α : Fin r → ℂ` once `u (![1, 0]) > 0`. -/
theorem isHarmonicOnComplexLine_iff_exists_slope {k r : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {α : Fin r → ℂ}
    (hα_mem : ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
      ∃ j : Fin r, w = α j)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ≠ 0) :
    IsHarmonicOnComplexLine 2 (hermitianPart Q) z ↔
      ∃ j : Fin r, z.ofLp 0 = α j * z.ofLp 1 := by
  rw [isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh hz]
  by_cases hz1 : z.ofLp 1 = 0
  · have hz0 : z.ofLp 0 ≠ 0 := by
      intro h0; apply hz; ext i; fin_cases i
      · exact h0
      · exact hz1
    have hzeq : z = z.ofLp 0 • WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [hz1]
    have hu_nz : hermitianPart (circAvgPoly k Q) z ≠ 0 := by
      rw [hzeq, hermitianPart_circAvgPoly_smul]
      exact (mul_pos (pow_pos (norm_pos_iff.mpr hz0) (2 * k)) hu_pos).ne'
    simp only [hu_nz, false_iff, not_exists, hz1, mul_zero]
    intro _; exact hz0
  · have hzeq : z = z.ofLp 1 • WithLp.toLp 2 ![z.ofLp 0 / z.ofLp 1, 1] := by
      ext i; fin_cases i
      · simp [mul_div_cancel₀ _ hz1]
      · simp
    conv_lhs => rw [hzeq]
    rw [hermitianPart_circAvgPoly_smul, mul_eq_zero]
    have hpow_ne : ‖z.ofLp 1‖ ^ (2 * k) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz1)
    simp only [hpow_ne, false_or, hα_mem]
    refine exists_congr fun j ↦ ?_
    exact div_eq_iff hz1

theorem not_isHarmonicOnComplexLine_of_mem_offLines {k r : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {α : Fin r → ℂ}
    (hα_mem : ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
      ∃ j : Fin r, w = α j)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ offLines α) :
    ¬ IsHarmonicOnComplexLine 2 (hermitianPart Q) z := by
  rw [isHarmonicOnComplexLine_iff_exists_slope hk hQ_pf hQ_deg hQ_psh hu_pos hα_mem hz.1]
  push Not
  exact hz.2

theorem offLines_eq_not_harmonic {k r : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {α : Fin r → ℂ}
    (hα_mem : ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
      ∃ j : Fin r, w = α j) :
    {z : EuclideanSpace ℂ (Fin 2) | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine 2 (hermitianPart Q) z} =
      offLines α := by
  ext z
  simp only [Set.mem_ofPred_eq, offLines]
  refine and_congr_right fun hz ↦ ?_
  rw [isHarmonicOnComplexLine_iff_exists_slope hk hQ_pf hQ_deg hQ_psh hu_pos hα_mem hz]
  push Not
  rfl

/-- Exterior smooth `2 * k`-homogeneous perturbation of `hermitianPart Q` strictly
plurisubharmonic outside the conical neighborhood `avoidCone α ρ`, with uniform two-sided radial
gap `A_G * ‖z‖ ^ (2 * k) ≤ P z - G z ≤ (20 / 3) * A_G * ‖z‖ ^ (2 * k)` on all of `ℂ²`. -/
theorem exists_exterior_psh_perturbation {k r : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {α : Fin r → ℂ}
    (hα_mem : ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
      ∃ j : Fin r, w = α j)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (G : EuclideanSpace ℂ (Fin 2) → ℝ) (A_G c_G : ℝ),
      0 < A_G ∧ 0 < c_G ∧ ContDiffOn ℝ ∞ G ({0}ᶜ) ∧
      IsRealHomogeneous 2 (2 * k : ℝ) G ∧
      (∀ z, A_G * ‖z‖ ^ (2 * k) ≤ hermitianPart Q z - G z ∧
        hermitianPart Q z - G z ≤ (20 / 3 : ℝ) * A_G * ‖z‖ ^ (2 * k)) ∧
      (∀ z, z ≠ 0 → z ∉ avoidCone α ρ → ∀ v,
        c_G * ‖z‖ ^ (2 * k - 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re) := by
  have hP_sm : ContDiff ℝ ∞ (hermitianPart Q) := contDiff_hermitianPart Q
  have hP_hom : IsRealHomogeneous 2 (2 * k : ℝ) (hermitianPart Q) :=
    isRealHomogeneous_hermitianPart_even hQ_deg
  obtain ⟨G, A_G, c_G, hAG, hcG, hG_inf, hG_hom, hG_bd, _, hG_sph⟩ :=
    exists_local_psh_perturbation_bounded (m := 1) hk hQ_psh hP_sm hP_hom
      (isOpen_avoidCone α ρ) (isOpen_offLines α)
      (sphere_diff_avoidCone_subset_offLines α hρ)
      (fun f h hf hh hPf hf0 ↦
        no_harmonic_curve_off_lines hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos zero_lt_one hf hh hPf
          hf0.1 (not_isHarmonicOnComplexLine_of_mem_offLines hk hQ_pf hQ_deg hQ_psh hu_pos
            hα_mem hf0))
  have hG_hom_nat : IsRealHomogeneous 2 ((2 * k : ℕ) : ℝ) G := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hG_hom
  have hG_c2 : ContDiffOn ℝ 2 G ({0}ᶜ) := hG_inf.of_le (by simp)
  have htwo : ∀ z, A_G * ‖z‖ ^ (2 * k) ≤ hermitianPart Q z - G z ∧
      hermitianPart Q z - G z ≤ (20 / 3 : ℝ) * A_G * ‖z‖ ^ (2 * k) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hP0 : hermitianPart Q 0 = 0 := hP_hom.map_zero (by positivity)
      have hG0 : G 0 = 0 := hG_hom.map_zero (by positivity)
      rw [hP0, hG0, sub_zero, norm_zero, zero_pow (by omega), mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℂ (Fin 2) := ‖z‖⁻¹ • z
      have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hzeq : z = ‖z‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hsc : ∀ (f : EuclideanSpace ℂ (Fin 2) → ℝ),
          IsRealHomogeneous 2 (2 * k : ℝ) f → f z = ‖z‖ ^ (2 * k) * f u := by
        intro f hf
        conv_lhs => rw [hzeq]
        rw [hf ‖z‖ hpos.le u, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
      rw [hsc (hermitianPart Q) hP_hom, hsc G hG_hom, ← mul_sub]
      have h1 := hG_bd u hu
      have hpow : 0 ≤ ‖z‖ ^ (2 * k) := pow_nonneg hpos.le _
      constructor <;> nlinarith
  have hlevi : ∀ z, z ≠ 0 → z ∉ avoidCone α ρ → ∀ v,
      c_G * ‖z‖ ^ (2 * k - 2) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm G z v v).re := by
    intro z hz hnot v
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : EuclideanSpace ℂ (Fin 2) := ‖z‖⁻¹ • z
    have hu_sph : u ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu_sph; simp at hu_sph
    have hu_not : u ∉ avoidCone α ρ := by
      rwa [avoidCone_smul_iff α ρ (inv_pos.mpr hpos)]
    have hzeq : z = ‖z‖ • u := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    conv_rhs => rw [hzeq]
    rw [re_leviForm_hom_smul (by omega : 2 ≤ 2 * k) hG_c2 hG_hom_nat hpos hu_ne v]
    have h1 := hG_sph u ⟨hu_sph, hu_not⟩ v
    have hpow : 0 ≤ ‖z‖ ^ (2 * k - 2) := pow_nonneg hpos.le _
    nlinarith
  exact ⟨G, A_G, c_G, hAG, hcG, hG_inf, hG_hom, htwo, hlevi⟩

end

end Complex
