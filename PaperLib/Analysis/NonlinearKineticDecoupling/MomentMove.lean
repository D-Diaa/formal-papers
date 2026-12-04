module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentSep

/-!
# Global Convolution Freezing and Ball-Inflation Move (`Move1`)

Formalizes the core Bourgain–Demeter–Guth `Move1(r)` step (`hasBilinearBound_move1`): given
separated-center critical decoupling in dimension `1 ≤ r < k`, a bilinear decoupling bound at scale
pair `(τ, σ₂)` and exponent `q = r(r + 1)` upgrades to scale pair `(σ₁, σ₂)` whenever
`σ₁ ^ (r + 1) ≤ τ ^ r` and `σ₂ ^ (k - r + 1) ≤ τ ^ r`, via unit-determinant parabolic shearing,
`schwartzBoxKernel` convolution freezing, `exists_boxKernel_envelope_decomp`, lower-dimensional
slice decoupling via `exists_momentLastProj_mem_frenet` and `lifted_decoupling_of_slice`, and
Minkowski's integral inequality (`lintegral_sum_rpow_le`).

## Main declarations

- Frenet-ball and affine-pullback helpers: `MeasureTheory.momentFrenetBall_coord_bound`,
  `MeasureTheory.schwartzAffineFreq_symm_comp`, `MeasureTheory.momentFrenetBall_scale_lam`.
- Core ball-inflation move: `MeasureTheory.hasBilinearBound_move1`.
-/

@[expose] public section

namespace MeasureTheory

open Real FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace Convolution

section Helpers

/-- Coordinate bound on a unit Frenet ball centered near the origin: if `0 < h ≤ σ` and `|u| ≤ σ`,
then every `ξ ∈ momentFrenetBall k 1 h u` satisfies `|ξ m| ≤ ((1 + k * k!) * σ) ^ (m + 1)`. -/
lemma momentFrenetBall_coord_bound {k : ℕ} {h σ u : ℝ} (hh : 0 < h) (hσ : h ≤ σ)
    (hu : |u| ≤ σ) {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ∈ momentFrenetBall k 1 h u)
    (m : Fin k) :
    |ξ m| ≤ ((1 + (k : ℝ) * (k.factorial : ℝ)) * σ) ^ (m.1 + 1) := by
  have hσ_pos : 0 < σ := hh.trans_le hσ
  rcases (mem_momentFrenetBall_iff).mp hξ with ⟨c, hc, rfl⟩
  have hcoord : (EuclideanSpace.momentCurve k u +
      ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) u) m =
      u ^ (m.1 + 1) +
        ∑ j : Fin k, c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
          u ^ ((m.1 + 1) - (j.1 + 1))) := by
    simp only [WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      bourgainDemeterIteratedDeriv_momentCurve]
  rw [hcoord]
  have hterm : ∀ j : Fin k,
      |c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) * u ^ ((m.1 + 1) - (j.1 + 1)))| ≤
        (k.factorial : ℝ) * σ ^ (m.1 + 1) := fun j ↦ by
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    by_cases hjm : j.1 + 1 ≤ m.1 + 1
    · have hdesc : ((m.1 + 1).descFactorial (j.1 + 1) : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast (show (m.1 + 1).descFactorial (j.1 + 1) ≤ k.factorial from by
          have h1 : (m.1 + 1).descFactorial (j.1 + 1) ≤ (m.1 + 1).factorial := by
            have := Nat.factorial_mul_descFactorial hjm
            have hpos : 0 < (m.1 + 1 - (j.1 + 1)).factorial := Nat.factorial_pos _
            nlinarith
          exact h1.trans (Nat.factorial_le (by omega)))
      have hcj : |c j| ≤ σ ^ (j.1 + 1) := by
        have h1 := hc j
        rw [one_mul] at h1
        exact h1.trans (pow_le_pow_left₀ hh.le hσ _)
      have hup : |u| ^ ((m.1 + 1) - (j.1 + 1)) ≤ σ ^ ((m.1 + 1) - (j.1 + 1)) :=
        pow_le_pow_left₀ (abs_nonneg _) hu _
      have hmul : |c j| * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
          |u| ^ ((m.1 + 1) - (j.1 + 1))) ≤
          σ ^ (j.1 + 1) * ((k.factorial : ℝ) * σ ^ ((m.1 + 1) - (j.1 + 1))) := by
        gcongr
      refine hmul.trans_eq ?_
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hjm]
    · have h0 : (m.1 + 1).descFactorial (j.1 + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, Nat.cast_zero, zero_mul, mul_zero]
      positivity
  have hsum : |∑ j : Fin k, c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
      u ^ ((m.1 + 1) - (j.1 + 1)))| ≤
      (k : ℝ) * (k.factorial : ℝ) * σ ^ (m.1 + 1) := by
    calc |∑ j : Fin k, c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
            u ^ ((m.1 + 1) - (j.1 + 1)))|
        ≤ ∑ j : Fin k, |c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
            u ^ ((m.1 + 1) - (j.1 + 1)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (k.factorial : ℝ) * σ ^ (m.1 + 1) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (k : ℝ) * (k.factorial : ℝ) * σ ^ (m.1 + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hmain : |u ^ (m.1 + 1)| ≤ σ ^ (m.1 + 1) := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have hbox_ge : (1 : ℝ) ≤ 1 + (k : ℝ) * (k.factorial : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) * (k.factorial : ℝ) := by positivity
    linarith
  have hbox_pow : (1 + (k : ℝ) * (k.factorial : ℝ)) ≤
      (1 + (k : ℝ) * (k.factorial : ℝ)) ^ (m.1 + 1) := by
    calc 1 + (k : ℝ) * (k.factorial : ℝ) = (1 + (k : ℝ) * (k.factorial : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (1 + (k : ℝ) * (k.factorial : ℝ)) ^ (m.1 + 1) :=
          pow_le_pow_right₀ hbox_ge (Nat.succ_pos _)
  calc |u ^ (m.1 + 1) + ∑ j : Fin k, c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
          u ^ ((m.1 + 1) - (j.1 + 1)))|
      ≤ |u ^ (m.1 + 1)| + |∑ j : Fin k, c j * (((m.1 + 1).descFactorial (j.1 + 1) : ℝ) *
          u ^ ((m.1 + 1) - (j.1 + 1)))| := abs_add_le _ _
    _ ≤ (1 + (k : ℝ) * (k.factorial : ℝ)) * σ ^ (m.1 + 1) := by linarith
    _ ≤ (1 + (k : ℝ) * (k.factorial : ℝ)) ^ (m.1 + 1) * σ ^ (m.1 + 1) :=
        mul_le_mul_of_nonneg_right hbox_pow (by positivity)
    _ = ((1 + (k : ℝ) * (k.factorial : ℝ)) * σ) ^ (m.1 + 1) := (mul_pow _ _ _).symm

/-- Inverting `schwartzAffineFreq L b` via `L.symm` and `-L.symm b`. -/
lemma schwartzAffineFreq_symm_comp {k : ℕ}
    (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    schwartzAffineFreq L.symm (-L.symm b) (schwartzAffineFreq L b f) = f := by
  have hF : 𝓕 (schwartzAffineFreq L.symm (-L.symm b) (schwartzAffineFreq L b f)) = 𝓕 f := by
    ext η
    rw [fourier_schwartzAffineFreq, fourier_schwartzAffineFreq]
    congr 1
    simp only [ContinuousLinearEquiv.symm_symm, sub_neg_eq_add, map_add, L.apply_symm_apply,
      add_sub_cancel_right, L.symm_apply_apply]
  rw [← SchwartzMap.instFourierPair.fourierInv_fourier_eq
      (schwartzAffineFreq L.symm (-L.symm b) (schwartzAffineFreq L b f)),
    hF, SchwartzMap.instFourierPair.fourierInv_fourier_eq]

/-- Enlarging the Frenet scale by `c ≥ 1` is absorbed into the dilation parameter `c ^ k`. -/
lemma momentFrenetBall_scale_lam {k : ℕ} {c h : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h) (t₀ : ℝ) :
    momentFrenetBall k 1 (c * h) t₀ ⊆ momentFrenetBall k (c ^ k) h t₀ := by
  intro ξ hξ
  rcases (mem_momentFrenetBall_iff).mp hξ with ⟨a, ha, rfl⟩
  refine (mem_momentFrenetBall_iff).mpr ⟨a, fun j ↦ ?_, rfl⟩
  have h1 := ha j
  rw [one_mul, mul_pow] at h1
  have hcp : c ^ (j.1 + 1) ≤ c ^ k := pow_le_pow_right₀ hc (by omega)
  exact h1.trans (mul_le_mul_of_nonneg_right hcp (pow_nonneg hh _))

/-- Step B of `Move1(r)`: decoupling a sum of frequency-localized Schwartz pairings in `L^q(ℝ^k)`
(`q = r(r + 1)`) using `exists_momentLastProj_mem_frenet`, `lifted_decoupling_of_slice`, and
`r`-dimensional separated-center decoupling. -/
private lemma schwartz_pairing_decoupling_step {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k)
    {C_proj : ℝ}
    (hproj : ∀ {ν t₀ σ₁ σ₂ τ lam u : ℝ},
      0 < ν → ν ≤ |t₀| → |t₀| ≤ 1 → (ht₀ : t₀ ≠ 0) →
      (hτ : 0 < τ) → (hτσ : τ ≤ σ₁) → σ₁ ≤ 1 → 0 < σ₂ → σ₂ ≤ 1 → 0 ≤ lam →
      σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r → u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {y e : EuclideanSpace ℝ (Fin k)},
        y ∈ momentFrenetBall k lam τ (t₀ + σ₁ * u) →
        (∀ m : Fin k, |e m| ≤ σ₂ ^ (m.1 + 1)) →
        (momentDiagEquiv r (hτ.trans_le hτσ).ne').symm
          ((momentBinomEquiv k r ht₀).symm
            (momentLastProj k r hrk.le (y + e - EuclideanSpace.momentCurve k t₀))) ∈
          momentFrenetBall r (C_proj * (lam + 1) * ν ^ (-(k : ℝ))) (τ / σ₁) u)
    {ν t₀ σ₁ σ₂' τ' D_r : ℝ}
    (hν : 0 < ν) (ht₀_ge : ν ≤ |t₀|) (ht₀_le : |t₀| ≤ 1) (ht₀ : t₀ ≠ 0)
    (hτ' : 0 < τ') (hτ'σ₁ : τ' ≤ σ₁) (hσ₁₁ : σ₁ ≤ 1)
    (hσ₂' : 0 < σ₂') (hσ₂'₁ : σ₂' ≤ 1)
    (hrel₁ : σ₁ ^ (r + 1) ≤ τ' ^ r) (hrel₂ : σ₂' ^ (k - r + 1) ≤ τ' ^ r)
    (hdec_r : HasSepDecoupling r (C_proj * ((4 : ℝ) ^ k + 1) * ν ^ (-(k : ℝ)))
      (r * (r + 1) : ℝ) (τ' / σ₁) D_r)
    {L₁ : ℕ} (hL₁ : ∀ l : Fin L₁, ((l.1 : ℝ) * τ') / σ₁ ∈ Set.Icc (0 : ℝ) 1)
    (G : Fin L₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hG : ∀ l : Fin L₁, tsupport (𝓕 (G l : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k ((4 : ℝ) ^ k) τ' (t₀ + (l.1 : ℝ) * τ'))
    (η_a : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hη : tsupport (𝓕 (η_a : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      {e : EuclideanSpace ℝ (Fin k) | ∀ m : Fin k, |e m| ≤ σ₂' ^ (m.1 + 1)}) :
    eLpNorm (∑ l : Fin L₁,
        SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l))
      (ENNReal.ofReal (r * (r + 1) : ℝ)) volume ≤
      ENNReal.ofReal D_r *
        (∑ l : Fin L₁, eLpNorm
          (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l))
          (ENNReal.ofReal (r * (r + 1) : ℝ)) volume ^ 2) ^ (1 / 2 : ℝ) := by
  let q : ℝ := (r * (r + 1) : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [q]; nlinarith
  have hq_pos : 0 < q := by linarith
  have hσ₁_pos : 0 < σ₁ := hτ'.trans_le hτ'σ₁
  let H : Fin L₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
    fun l ↦ SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l)
  let lam_r : ℝ := C_proj * ((4 : ℝ) ^ k + 1) * ν ^ (-(k : ℝ))
  let u : Fin L₁ → ℝ := fun l ↦ ((l.1 : ℝ) * τ') / σ₁
  let T_proj : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (momentBinomEquiv k r ht₀).symm.trans (momentDiagEquiv r hσ₁_pos.ne').symm
  let b_proj : EuclideanSpace ℝ (Fin r) :=
    momentLastProj k r hrk.le (EuclideanSpace.momentCurve k t₀)
  let S : Fin L₁ → Set (EuclideanSpace ℝ (Fin r)) := fun l ↦
    (fun ζ ↦ b_proj + T_proj.symm ζ) '' momentFrenetBall r lam_r (τ' / σ₁) (u l)
  have hS_closed : ∀ l : Fin L₁, IsClosed (S l) := fun l ↦ by
    let φ : EuclideanSpace ℝ (Fin r) ≃ₜ EuclideanSpace ℝ (Fin r) :=
      T_proj.symm.toHomeomorph.trans (Homeomorph.addLeft b_proj)
    have hEq : S l = φ '' momentFrenetBall r lam_r (τ' / σ₁) (u l) := rfl
    rw [hEq]
    exact φ.isClosed_image.mpr (isClosed_momentFrenetBall r lam_r (τ' / σ₁) (u l))
  have hH_supp : ∀ l : Fin L₁,
      tsupport (𝓕 (H l : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        momentLastProj k r hrk.le ⁻¹' S l := fun l ↦ by
    refine tsupport_fourier_pairing_subset η_a (G l)
      ((hS_closed l).preimage (momentLastProj k r hrk.le).continuous) hη (hG l) ?_
    intro e he y hy
    have hsu : t₀ + σ₁ * u l = t₀ + (l.1 : ℝ) * τ' := by
      dsimp [u]; field_simp [hσ₁_pos.ne']
    have hy' : y ∈ momentFrenetBall k ((4 : ℝ) ^ k) τ' (t₀ + σ₁ * u l) := by rwa [hsu]
    have hmem := hproj hν ht₀_ge ht₀_le ht₀ hτ' hτ'σ₁ hσ₁₁ hσ₂' hσ₂'₁ (by positivity)
      hrel₁ hrel₂ (hL₁ l) hy' he
    refine ⟨T_proj (momentLastProj k r hrk.le (y + e - EuclideanSpace.momentCurve k t₀)),
      hmem, ?_⟩
    simp only [T_proj, ContinuousLinearEquiv.symm_apply_apply, b_proj]
    rw [map_sub, add_comm e y, add_sub_cancel]
  refine lifted_decoupling_of_slice hrk.le hq_ge2 Finset.univ H (ENNReal.ofReal D_r) ?_
  intro x'
  let h : Fin L₁ → 𝓢(EuclideanSpace ℝ (Fin r), ℂ) :=
    fun l ↦ schwartzLastSlice k r hrk.le x' (H l)
  let w : Fin L₁ → 𝓢(EuclideanSpace ℝ (Fin r), ℂ) :=
    fun l ↦ schwartzAffineFreq T_proj (-T_proj b_proj) (h l)
  have hu_sep : ∀ l₁ l₂ : Fin L₁, l₁ ≠ l₂ → τ' / σ₁ ≤ |u l₁ - u l₂| := fun l₁ l₂ hne ↦ by
    have hval : l₁.1 ≠ l₂.1 := fun hEq ↦ hne (Fin.ext hEq)
    have hdiff : u l₁ - u l₂ = ((l₁.1 : ℝ) - (l₂.1 : ℝ)) * (τ' / σ₁) := by dsimp [u]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hτ' hσ₁_pos)]
    have h1 : (1 : ℝ) ≤ |(l₁.1 : ℝ) - (l₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : (l₁.1 : ℝ) + 1 ≤ (l₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (l₂.1 : ℝ) + 1 ≤ (l₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith [div_pos hτ' hσ₁_pos]
  have hw_supp : ∀ l : Fin L₁,
      tsupport (𝓕 (w l : EuclideanSpace ℝ (Fin r) → ℂ)) ⊆
        momentFrenetBall r lam_r (τ' / σ₁) (u l) := fun l ξ hξ ↦ by
    rw [tsupport_fourier_schwartzAffineFreq] at hξ
    rcases hξ with ⟨η, hη_sl, rfl⟩
    have hηS : η ∈ S l :=
      tsupport_fourier_schwartzLastSlice_subset hrk.le (H l) x' (hS_closed l) (hH_supp l) hη_sl
    rcases hηS with ⟨ζ, hζ, rfl⟩
    simpa only [map_add, T_proj.apply_symm_apply, neg_add_cancel_left] using hζ
  have hdec_w := hdec_r L₁ u w hL₁ hu_sep hw_supp
  have hsum_w : ∑ l : Fin L₁, w l =
      schwartzAffineFreq T_proj (-T_proj b_proj) (∑ l : Fin L₁, h l) :=
    (map_sum (schwartzAffineFreq T_proj (-T_proj b_proj)) h Finset.univ).symm
  rw [← coe_finset_sum_schwartz, hsum_w,
    eLpNorm_schwartzAffineFreq T_proj (-T_proj b_proj) (∑ l, h l) hq_pos,
    coe_finset_sum_schwartz] at hdec_w
  have hdet_ne : LinearMap.det T_proj.toLinearMap ≠ 0 := by
    intro h0
    have hcomp : T_proj.toLinearMap.comp T_proj.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  set α : ℝ := |LinearMap.det T_proj.toLinearMap| ^ (1 - 1 / q)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrhs : (∑ l : Fin L₁, eLpNorm (w l) (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal α *
        (∑ l : Fin L₁, eLpNorm (h l) (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ) := by
    have hterm : ∀ l, eLpNorm (w l) (ENNReal.ofReal q) volume ^ 2 =
        ENNReal.ofReal α ^ 2 * eLpNorm (h l) (ENNReal.ofReal q) volume ^ 2 := fun l ↦ by
      rw [eLpNorm_schwartzAffineFreq T_proj (-T_proj b_proj) (h l) hq_pos, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_natCast (ENNReal.ofReal α) 2, ← ENNReal.rpow_mul]
    norm_num
  rw [hrhs] at hdec_w
  have hdec_w' : ENNReal.ofReal α * eLpNorm (∑ l : Fin L₁, h l) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal α * (ENNReal.ofReal D_r *
        (∑ l : Fin L₁, eLpNorm (h l) (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ)) := by
    simpa only [mul_left_comm, mul_assoc] using hdec_w
  have hcancel := mul_le_mul_of_nonneg_left hdec_w' (bot_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal α)⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hα_ne0 hα_top, one_mul, one_mul] at hcancel

/-- Step A of `Move1(r)`: freeze `F₂` via `schwartzBoxKernel` convolution and the envelope
`(W, η)`, then swap the `(x, y, v)` integrals by Tonelli's theorem. -/
private lemma move1_convolution_freeze {k : ℕ}
    {R : Fin k → ℝ} (hR : ∀ m : Fin k, 0 < R m)
    {q s C_K1 C_W : ℝ} (hq : 0 < q) (hs : 1 ≤ s)
    (hK1 : eLpNorm (schwartzUnitKernel k) 1 volume ≤ ENNReal.ofReal C_K1)
    (F₁ F₂ η : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (W : EuclideanSpace ℝ (Fin k) → ℝ) (hW_cont : Continuous W)
    (hF₂_conv : SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (schwartzBoxKernel R hR) F₂ = F₂)
    (hφ_env : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖schwartzBoxKernel R hR x‖ₑ ≤ ENNReal.ofReal C_W *
        ∫⁻ v, ENNReal.ofReal (W v) *
          (ENNReal.ofReal (∏ m : Fin k, (R m)⁻¹) * ‖η (x - v)‖ₑ ^ q)) :
    ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s ≤
      ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
        ∫⁻ v, ENNReal.ofReal (W v) *
          ∫⁻ y, (ENNReal.ofReal (∏ m : Fin k, (R m)⁻¹) *
            ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s := by
  have hs_pos : 0 < s := by linarith
  let φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := schwartzBoxKernel R hR
  let ρ_R : ℝ := ∏ m : Fin k, (R m)⁻¹
  let K : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →
      ℝ≥0∞ := fun x y v ↦
    ENNReal.ofReal (W v) *
      (ENNReal.ofReal ρ_R * ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q * ‖F₂ y‖ₑ ^ s)
  have hK_meas : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin k) ↦ K p.1.1 p.1.2 p.2) := by
    have h1 : Continuous (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin k) ↦ W p.2) := hW_cont.comp continuous_snd
    have h2 : Continuous (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin k) ↦ ‖F₁ p.1.1‖ₑ) :=
      F₁.continuous.eNorm.comp (continuous_fst.comp continuous_fst)
    have h3 : Continuous (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin k) ↦ ‖η (p.1.1 - (p.1.2 + p.2))‖ₑ) :=
      η.continuous.eNorm.comp ((continuous_fst.comp continuous_fst).sub
        ((continuous_snd.comp continuous_fst).add continuous_snd))
    have h4 : Continuous (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin k) ↦ ‖F₂ p.1.2‖ₑ) :=
      F₂.continuous.eNorm.comp (continuous_snd.comp continuous_fst)
    exact ((ENNReal.continuous_ofReal.comp h1).measurable).mul
      ((((measurable_const.mul (h2.measurable.pow_const q)).mul
        (h3.measurable.pow_const q)).mul (h4.measurable.pow_const s)))
  have hpt_x : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s ≤
        ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
          ∫⁻ y, ∫⁻ v, K x y v := fun x ↦ by
    have hconv_x : F₂ x = ((φ : EuclideanSpace ℝ (Fin k) → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (F₂ : EuclideanSpace ℝ (Fin k) → ℂ)) x := by
      rw [← SchwartzMap.convolution_apply, hF₂_conv]
    have hrc := rpow_norm_convolution_le φ F₂ hs x
    rw [← hconv_x, eLpNorm_schwartzBoxKernel_one R hR] at hrc
    have hK_pow : eLpNorm (schwartzUnitKernel k) 1 volume ^ (s - 1) ≤
        ENNReal.ofReal C_K1 ^ (s - 1) :=
      ENNReal.rpow_le_rpow hK1 (sub_nonneg.mpr hs)
    have hsub : ∫⁻ z, ‖φ z‖ₑ * ‖F₂ (x - z)‖ₑ ^ s =
        ∫⁻ y, ‖φ (x - y)‖ₑ * ‖F₂ y‖ₑ ^ s := by
      have := lintegral_sub_left_eq_self (μ := volume)
        (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖φ (x - z)‖ₑ * ‖F₂ z‖ₑ ^ s) x
      simpa only [sub_sub_cancel] using this
    have hinner : ∫⁻ y, ‖φ (x - y)‖ₑ * ‖F₂ y‖ₑ ^ s ≤
        ENNReal.ofReal C_W * ∫⁻ y, ∫⁻ v, ENNReal.ofReal (W v) *
          (ENNReal.ofReal ρ_R * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      have henv_y := hφ_env (x - y)
      calc ‖φ (x - y)‖ₑ * ‖F₂ y‖ₑ ^ s
          ≤ (ENNReal.ofReal C_W *
              ∫⁻ v, ENNReal.ofReal (W v) *
                (ENNReal.ofReal ρ_R * ‖η ((x - y) - v)‖ₑ ^ q)) * ‖F₂ y‖ₑ ^ s :=
            mul_le_mul_of_nonneg_right henv_y bot_le
        _ = ENNReal.ofReal C_W * ∫⁻ v, ENNReal.ofReal (W v) *
              (ENNReal.ofReal ρ_R * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s := by
            rw [mul_assoc, ← lintegral_mul_const' _ _
              (ENNReal.rpow_ne_top_of_nonneg hs_pos.le eNorm_ne_top)]
            congr 1; refine lintegral_congr fun v ↦ ?_; rw [sub_sub]
    calc ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s
        ≤ ‖F₁ x‖ₑ ^ q * (ENNReal.ofReal C_K1 ^ (s - 1) *
            (ENNReal.ofReal C_W * ∫⁻ y, ∫⁻ v, ENNReal.ofReal (W v) *
              (ENNReal.ofReal ρ_R * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s)) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          refine hrc.trans ?_
          rw [hsub]
          exact mul_le_mul' hK_pow hinner
      _ = ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
            ∫⁻ y, ∫⁻ v, K x y v := by
          rw [← mul_assoc (ENNReal.ofReal C_K1 ^ (s - 1)), mul_left_comm (‖F₁ x‖ₑ ^ q)]
          congr 1
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)]
          refine lintegral_congr fun y ↦ ?_
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)]
          refine lintegral_congr fun v ↦ ?_
          dsimp only [K]; ring
  have hK_xy : AEMeasurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ∫⁻ v, K p.1 p.2 v) (volume.prod volume) := hK_meas.lintegral_prod_right'.aemeasurable
  have hK_xv : ∀ y : EuclideanSpace ℝ (Fin k),
      AEMeasurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ K p.1 y p.2)
        (volume.prod volume) := fun y ↦
    (hK_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  have hK_yv : AEMeasurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ∫⁻ x, K x p.1 p.2) (volume.prod volume) := by
    have hm : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin k) ↦ K p.2 p.1.1 p.1.2) :=
      hK_meas.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'.aemeasurable
  have hswap : ∫⁻ x, ∫⁻ y, ∫⁻ v, K x y v = ∫⁻ v, ∫⁻ y, ∫⁻ x, K x y v := by
    calc ∫⁻ x, ∫⁻ y, ∫⁻ v, K x y v
        = ∫⁻ y, ∫⁻ x, ∫⁻ v, K x y v := lintegral_lintegral_swap hK_xy
      _ = ∫⁻ y, ∫⁻ v, ∫⁻ x, K x y v :=
          lintegral_congr fun y ↦ lintegral_lintegral_swap (hK_xv y)
      _ = ∫⁻ v, ∫⁻ y, ∫⁻ x, K x y v := lintegral_lintegral_swap hK_yv
  calc ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s
      ≤ ∫⁻ x, ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W * ∫⁻ y, ∫⁻ v, K x y v :=
        lintegral_mono hpt_x
    _ = ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W * ∫⁻ x, ∫⁻ y, ∫⁻ v, K x y v :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hs) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
          ∫⁻ v, ENNReal.ofReal (W v) *
            ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) *
              ‖F₂ y‖ₑ ^ s := by
        rw [hswap]
        congr 1
        refine lintegral_congr fun v ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ ?_
        have hpull : ∀ x, K x y v =
            (ENNReal.ofReal (W v) * ENNReal.ofReal ρ_R * ‖F₂ y‖ₑ ^ s) *
              (‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) := fun x ↦ by dsimp only [K]; ring
        simp_rw [hpull]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg hs_pos.le eNorm_ne_top))]
        ring

/-- Tonelli/translation identity for each frequency block in Step C of `Move1(r)`. -/
private lemma move1_block_swap {k : ℕ}
    (Gl F₂ η : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (v : EuclideanSpace ℝ (Fin k))
    {ρ_R q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∫⁻ y, ((ENNReal.ofReal ρ_R * ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q) *
        ‖F₂ y‖ₑ ^ (2 * s / q)) ^ (q / 2) =
      ∫⁻ z, (ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) *
        ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖(schwartzTranslate (v + z) F₂) x‖ₑ ^ s := by
  have hgp : ∀ y, ((ENNReal.ofReal ρ_R * ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q) *
      ‖F₂ y‖ₑ ^ (2 * s / q)) ^ (q / 2) =
      (ENNReal.ofReal ρ_R * ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 / q) * (q / 2) = 1 by field_simp [hq.ne'],
      show (2 * s / q) * (q / 2) = s by field_simp [hq.ne'], ENNReal.rpow_one]
  simp_rw [hgp]
  have hm1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal ρ_R * ‖Gl p.2‖ₑ ^ q * ‖η (p.2 - (p.1 + v))‖ₑ ^ q * ‖F₂ p.1‖ₑ ^ s)
      (volume.prod volume) :=
    (((measurable_const.mul ((Gl.continuous.eNorm.comp continuous_snd).measurable.pow_const q)).mul
      ((η.continuous.eNorm.comp (continuous_snd.sub
        (continuous_fst.add continuous_const))).measurable.pow_const q)).mul
      ((F₂.continuous.eNorm.comp continuous_fst).measurable.pow_const s)).aemeasurable
  have hm2 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal ρ_R * ‖Gl p.1‖ₑ ^ q * ‖η p.2‖ₑ ^ q *
        ‖F₂ (p.1 - (v + p.2))‖ₑ ^ s) (volume.prod volume) :=
    (((measurable_const.mul ((Gl.continuous.eNorm.comp continuous_fst).measurable.pow_const q)).mul
      ((η.continuous.eNorm.comp continuous_snd).measurable.pow_const q)).mul
      ((F₂.continuous.eNorm.comp (continuous_fst.sub
        (continuous_const.add continuous_snd))).measurable.pow_const s)).aemeasurable
  calc ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s
      = ∫⁻ y, ∫⁻ x, ENNReal.ofReal ρ_R * ‖Gl x‖ₑ ^ q *
          ‖η (x - (y + v))‖ₑ ^ q * ‖F₂ y‖ₑ ^ s := by
        refine lintegral_congr fun y ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hs.le eNorm_ne_top)]
        refine lintegral_congr fun x ↦ ?_; ring
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ρ_R * ‖Gl x‖ₑ ^ q *
          ‖η (x - (y + v))‖ₑ ^ q * ‖F₂ y‖ₑ ^ s := lintegral_lintegral_swap hm1
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal ρ_R * ‖Gl x‖ₑ ^ q *
          ‖η z‖ₑ ^ q * ‖F₂ (x - (v + z))‖ₑ ^ s := by
        refine lintegral_congr fun x ↦ ?_
        have hsub := lintegral_sub_left_eq_self (μ := volume)
          (fun z : EuclideanSpace ℝ (Fin k) ↦
            ENNReal.ofReal ρ_R * ‖Gl x‖ₑ ^ q * ‖η z‖ₑ ^ q * ‖F₂ (x - (v + z))‖ₑ ^ s)
          (x - v)
        rw [← hsub]
        refine lintegral_congr fun y ↦ ?_
        have h1 : x - v - y = x - (y + v) := by abel
        have h2 : x - (v + (x - v - y)) = y := by abel
        rw [h2, h1]
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal ρ_R * ‖Gl x‖ₑ ^ q *
          ‖η z‖ₑ ^ q * ‖F₂ (x - (v + z))‖ₑ ^ s := lintegral_lintegral_swap hm2
    _ = ∫⁻ z, (ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) *
          ∫⁻ x, ‖Gl x‖ₑ ^ q * ‖(schwartzTranslate (v + z) F₂) x‖ₑ ^ s := by
        refine lintegral_congr fun z ↦ ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top))]
        refine lintegral_congr fun x ↦ ?_
        rw [schwartzTranslate_apply]; ring

/-- Applying the bilinear hypothesis `hb'` to a single `τ'`-block after undoing the unit-determinant
parabolic shear and spatial translation `w`. -/
private lemma move1_block_bilin {k : ℕ} {h ν τ' σ₂ q M' a₁ b₁ a₂ b₂ s₂ : ℝ}
    {m₁ m₂ L₁ : ℕ} {t₁ : Fin m₁ → ℝ} {t₂ : Fin m₂ → ℝ}
    {f₁ : Fin m₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)}
    {f₂ : Fin m₂ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)}
    (hq_pos : 0 < q) (hs_pos : 0 < (k * (k + 1) : ℝ) - q) (hτ'_pos : 0 < τ')
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1) (hlen₂ : b₂ - a₂ ≤ σ₂)
    (hsep : b₁ + ν ≤ a₂ ∨ b₂ + ν ≤ a₁)
    (ht₁ : ∀ i, t₁ i ∈ Set.Icc a₁ b₁) (hs₁ : ∀ i₁ i₂, i₁ ≠ i₂ → h ≤ |t₁ i₁ - t₁ i₂|)
    (hf₁ : ∀ i, tsupport (𝓕 (f₁ i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentFrenetBall k 1 h (t₁ i))
    (ht₂ : ∀ j, t₂ j ∈ Set.Icc a₂ b₂) (hs₂ : ∀ j₁ j₂, j₁ ≠ j₂ → h ≤ |t₂ j₁ - t₂ j₂|)
    (hf₂ : ∀ j, tsupport (𝓕 (f₂ j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentFrenetBall k 1 h (t₂ j))
    (hb' : HasBilinearBound k h ν τ' σ₂ q M')
    (blk : Fin m₁ → Fin L₁) (hblk : ∀ i, (blk i).1 = Nat.floor ((t₁ i - a₁) / τ'))
    (l : Fin L₁) (w : EuclideanSpace ℝ (Fin k)) :
    let L_sh := momentAffineEquiv k s₂ one_ne_zero
    let c₂ := EuclideanSpace.momentCurve k s₂
    let g₁ := fun i ↦ schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (f₁ i)
    let g₂ := fun j ↦ schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (f₂ j)
    let B := Finset.univ.filter (fun i : Fin m₁ ↦ blk i = l)
    ∫⁻ x, ‖(∑ i ∈ B, g₁ i) x‖ₑ ^ q *
        ‖(schwartzTranslate w (∑ j : Fin m₂, g₂ j)) x‖ₑ ^ ((k * (k + 1) : ℝ) - q) ≤
      ENNReal.ofReal M' ^ (k * (k + 1) : ℝ) *
        ((∑ i ∈ B, eLpNorm (f₁ i) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^
          (1 / 2 : ℝ)) ^ q *
        ((∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^
          (1 / 2 : ℝ)) ^ ((k * (k + 1) : ℝ) - q) := by
  intro L_sh c₂ g₁ g₂ B
  let p : ℝ := (k * (k + 1) : ℝ)
  let s : ℝ := p - q
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hdet_sh_eq : LinearMap.det L_sh.toLinearMap = 1 := det_momentAffineLin_one k s₂
  have hdet_sh : |LinearMap.det L_sh.toLinearMap| = 1 := by rw [hdet_sh_eq, abs_one]
  have hdet_sh_symm : |LinearMap.det L_sh.symm.toLinearMap| = 1 := by
    have hcomp : L_sh.symm.toLinearMap.comp L_sh.toLinearMap = LinearMap.id := by ext x; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, hdet_sh_eq, mul_one, LinearMap.det_id] at h1
    rw [h1, abs_one]
  by_cases hne : B.Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have hbi₀ : Nat.floor ((t₁ i₀ - a₁) / τ') = l.1 := by
      rw [← hblk i₀]; exact congrArg Fin.val (Finset.mem_filter.mp hi₀).2
    let al : ℝ := a₁ + (l.1 : ℝ) * τ'
    let bl : ℝ := min b₁ (a₁ + ((l.1 : ℝ) + 1) * τ')
    have hal_ge : a₁ ≤ al :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg l.1) hτ'_pos.le)
    have hal_le_ti : al ≤ t₁ i₀ := by
      have hnn : 0 ≤ (t₁ i₀ - a₁) / τ' := div_nonneg (sub_nonneg.mpr (ht₁ i₀).1) hτ'_pos.le
      have hfl := Nat.floor_le hnn
      rw [hbi₀, le_div_iff₀ hτ'_pos] at hfl
      dsimp only [al]; linarith
    have hal_le_bl : al ≤ bl :=
      le_min (hal_le_ti.trans (ht₁ i₀).2) (by dsimp only [al]; linarith)
    have hbl_le : bl ≤ b₁ := min_le_left _ _
    have hlen_l : bl - al ≤ τ' :=
      sub_le_iff_le_add.mpr ((min_le_right b₁ _).trans_eq (by dsimp only [al]; ring))
    have hsep_l : bl + ν ≤ a₂ ∨ b₂ + ν ≤ al :=
      hsep.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
    let eB := B.equivFin
    let tl : Fin B.card → ℝ := fun idx ↦ t₁ (eB.symm idx).1
    let fl : Fin B.card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun idx ↦ f₁ (eB.symm idx).1
    let f₂' : Fin m₂ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun j ↦ schwartzAffineFreq L_sh c₂ (schwartzTranslate w (g₂ j))
    have htl : ∀ idx, tl idx ∈ Set.Icc al bl := fun idx ↦ by
      have hb_idx : Nat.floor ((t₁ (eB.symm idx).1 - a₁) / τ') = l.1 := by
        rw [← hblk (eB.symm idx).1]
        exact congrArg Fin.val (Finset.mem_filter.mp (eB.symm idx).2).2
      have hnn : 0 ≤ (t₁ (eB.symm idx).1 - a₁) / τ' :=
        div_nonneg (sub_nonneg.mpr (ht₁ _).1) hτ'_pos.le
      refine ⟨?_, le_min (ht₁ _).2 ?_⟩
      · have hfl := Nat.floor_le hnn
        rw [hb_idx, le_div_iff₀ hτ'_pos] at hfl
        dsimp only [al, tl]; linarith
      · have hlt := Nat.lt_floor_add_one ((t₁ (eB.symm idx).1 - a₁) / τ')
        rw [hb_idx, div_lt_iff₀ hτ'_pos] at hlt
        dsimp only [tl]; linarith
    have hsepl : ∀ i₁ i₂, i₁ ≠ i₂ → h ≤ |tl i₁ - tl i₂| := fun i₁ i₂ hne' ↦
      hs₁ _ _ fun hEq ↦ hne' (eB.symm.injective (Subtype.ext hEq))
    have hg₂_supp : ∀ j : Fin m₂,
        tsupport (𝓕 (g₂ j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k 1 h (t₂ j - s₂) := fun j ξ hξ ↦ by
      rw [tsupport_fourier_schwartzAffineFreq] at hξ
      rcases hξ with ⟨η, hη, rfl⟩
      have hη_b : η ∈ momentFrenetBall k 1 h (t₂ j) := hf₂ j hη
      have himg := image_momentFrenetBall_momentAffine (k := k) s₂ one_pos 1 h (t₂ j - s₂)
      rw [one_mul, one_mul, add_sub_cancel] at himg
      rw [← himg] at hη_b
      rcases hη_b with ⟨ζ, hζ, rfl⟩
      dsimp only [c₂]
      have hlin : momentAffineLin k s₂ 1 ζ = L_sh ζ := rfl
      rw [hlin, map_add, L_sh.symm_apply_apply]
      simpa only [neg_add_cancel_left] using hζ
    have hf₂'_supp : ∀ j : Fin m₂,
        tsupport (𝓕 (f₂' j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k 1 h (t₂ j) := fun j ξ hξ ↦ by
      rw [tsupport_fourier_schwartzAffineFreq, tsupport_fourier_schwartzTranslate] at hξ
      rcases hξ with ⟨η, hη, rfl⟩
      have himg := image_momentFrenetBall_momentAffine (k := k) s₂ one_pos 1 h (t₂ j - s₂)
      rw [one_mul, one_mul, add_sub_cancel] at himg
      rw [← himg]
      exact ⟨η, hg₂_supp j hη, rfl⟩
    have hres := hb' B.card m₂ al bl a₂ b₂ tl t₂ fl f₂' (ha₁.trans hal_ge) hal_le_bl
      (hbl_le.trans hb₁) hlen_l ha₂ hab₂ hb₂ hlen₂ hsep_l htl hsepl (fun idx ↦ hf₁ _)
      ht₂ hs₂ hf₂'_supp
    have hG_sh : ∑ i ∈ B, g₁ i =
        schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (∑ idx : Fin B.card, fl idx) := by
      have hsum_fl : ∑ idx : Fin B.card, fl idx = ∑ i ∈ B, f₁ i :=
        (Fintype.sum_equiv eB.symm _ (fun x : B ↦ f₁ x.1) (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort B f₁)
      rw [hsum_fl, map_sum]
    have hF₂_sh : schwartzTranslate w (∑ j : Fin m₂, g₂ j) =
        schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (∑ j : Fin m₂, f₂' j) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (schwartzAffineFreq_symm_comp L_sh c₂ (schwartzTranslate w (g₂ j))).symm
    have hLHS_eq : ∫⁻ x, ‖(∑ i ∈ B, g₁ i) x‖ₑ ^ q *
          ‖(schwartzTranslate w (∑ j : Fin m₂, g₂ j)) x‖ₑ ^ s =
        ∫⁻ x, ‖(∑ idx : Fin B.card, fl idx) x‖ₑ ^ q * ‖(∑ j : Fin m₂, f₂' j) x‖ₑ ^ s := by
      rw [hG_sh, hF₂_sh,
        lintegral_mul_schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) _ _ hq_pos.le hs_pos.le,
        hdet_sh_symm, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    have hS₂'_eq : ∀ j : Fin m₂,
        eLpNorm (f₂' j) (ENNReal.ofReal p) volume = eLpNorm (f₂ j) (ENNReal.ofReal p) volume :=
      fun j ↦ by
        dsimp only [f₂']
        rw [eLpNorm_schwartzAffineFreq L_sh c₂ _ hp_pos, hdet_sh, Real.one_rpow,
          ENNReal.ofReal_one, one_mul, eLpNorm_schwartzTranslate,
          eLpNorm_schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) _ hp_pos, hdet_sh_symm,
          Real.one_rpow, ENNReal.ofReal_one, one_mul]
    have hsum_fl_norm : ∑ idx : Fin B.card, eLpNorm (fl idx) (ENNReal.ofReal p) volume ^ 2 =
        ∑ i ∈ B, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 :=
      (Fintype.sum_equiv eB.symm _
        (fun x : B ↦ eLpNorm (f₁ x.1) (ENNReal.ofReal p) volume ^ 2) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort B (fun i ↦ eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2))
    dsimp only [p, s] at hLHS_eq hS₂'_eq hsum_fl_norm
    simp_rw [hS₂'_eq] at hres
    rw [← hLHS_eq, hsum_fl_norm] at hres
    set Sl : ℝ≥0∞ := (∑ i ∈ B, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
    set S₂ : ℝ≥0∞ := (∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
    have hres' : (∫⁻ x, ‖(∑ i ∈ B, g₁ i) x‖ₑ ^ q *
        ‖(schwartzTranslate w (∑ j : Fin m₂, g₂ j)) x‖ₑ ^ s) ^ (1 / p) ≤
        ENNReal.ofReal M' * Sl ^ (q / p) * S₂ ^ (s / p) := hres
    have hpow := ENNReal.rpow_le_rpow hres' hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul Sl, ← ENNReal.rpow_mul S₂,
      div_mul_cancel₀ q hp_pos.ne', div_mul_cancel₀ s hp_pos.ne'] at hpow
    exact hpow
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hB0, ENNReal.zero_rpow_of_pos hq_pos]

end Helpers

/-! ### Main Global Convolution Freezing Move (`Move1(r)`) -/

section MoveOne

/-- **Core Bourgain–Demeter–Guth `Move1(r)` lemma**: assuming critical separated-center decoupling
in dimension `1 ≤ r < k` with exponent `ε₁ > 0`, any critical bilinear bound at `(τ, σ₂, r(r + 1))`
upgrades to `(σ₁, σ₂, r(r + 1))` whenever `σ₁ ^ (r + 1) ≤ τ ^ r` and `σ₂ ^ (k - r + 1) ≤ τ ^ r`,
losing at most `C_mv * ν ^ (-k / 2) * h ^ (-ε₁)`. -/
theorem hasBilinearBound_move1 (k r : ℕ) (hr : 1 ≤ r) (hrk : r < k) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hdec_r : ∃ C_r : ℝ, 0 < C_r ∧ ∀ h' ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling r 1 (r * (r + 1) : ℝ) h' (C_r * h' ^ (-ε₁))) :
    ∃ C_mv : ℝ, 1 ≤ C_mv ∧
      ∀ {h ν σ₁ σ₂ τ M : ℝ},
        0 < h → 0 < ν → ν ≤ 1 →
        h ≤ τ → τ ≤ σ₁ → σ₁ ≤ 1 → h ≤ σ₂ → σ₂ ≤ 1 →
        σ₁ ^ (r + 1) ≤ τ ^ r → σ₂ ^ (k - r + 1) ≤ τ ^ r →
        0 ≤ M →
        HasBilinearBound k h ν τ σ₂ (r * (r + 1) : ℝ) M →
        HasBilinearBound k h ν σ₁ σ₂ (r * (r + 1) : ℝ)
          (C_mv * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M) := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let p : ℝ := (k * (k + 1) : ℝ)
  let q : ℝ := (r * (r + 1) : ℝ)
  let s : ℝ := p - q
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [q]; nlinarith
  have hq_pos : 0 < q := by linarith
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have hkr : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hrk
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [s, p, q]; nlinarith
  have hs_pos : 0 < s := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_le_p : q ≤ p := by dsimp [s] at hs_ge1; linarith
  obtain ⟨C_r, hC_r_pos, hC_r⟩ := hdec_r
  obtain ⟨C_proj, hC_proj_pos, hproj⟩ := exists_momentLastProj_mem_frenet k r hr hrk
  obtain ⟨C_W, C_W1, C_η, hC_W, hC_W1, hC_η, henv⟩ :=
    exists_boxKernel_envelope_decomp k (q := q) (by linarith)
  let C_box : ℝ := 1 + (k : ℝ) * (k.factorial : ℝ)
  have hC_box_ge1 : 1 ≤ C_box := by
    have : (0 : ℝ) ≤ (k : ℝ) * (k.factorial : ℝ) := by positivity
    dsimp [C_box]; linarith
  have hC_box_pos : 0 < C_box := lt_of_lt_of_le zero_lt_one hC_box_ge1
  let A_k : ℝ := C_box ^ k
  have hA_k_ge1 : 1 ≤ A_k := one_le_pow₀ hC_box_ge1
  have hA_k_pos : 0 < A_k := lt_of_lt_of_le zero_lt_one hA_k_ge1
  let L_split : ℕ := Nat.floor A_k + 1
  have hL_split_ge1 : (1 : ℝ) ≤ (L_split : ℝ) := by exact_mod_cast Nat.succ_pos _
  let C_K1 : ℝ := max 1 (eLpNorm (schwartzUnitKernel k) 1 volume).toReal
  have hC_K1_ge1 : 1 ≤ C_K1 := le_max_left _ _
  have hK1_le : eLpNorm (schwartzUnitKernel k) 1 volume ≤ ENNReal.ofReal C_K1 := by
    rw [← ENNReal.ofReal_toReal (eLpNorm_schwartzUnitKernel_one_lt_top k).ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let C_r' : ℝ := max 1 C_r
  have hC_r'_ge1 : 1 ≤ C_r' := le_max_left _ _
  let C_lam : ℝ := max 1 (C_proj * ((4 : ℝ) ^ k + 1))
  have hC_lam_ge1 : 1 ≤ C_lam := le_max_left _ _
  let C_dec : ℝ := Real.sqrt (8 * C_lam + 2) * C_r'
  have hC_dec_ge1 : 1 ≤ C_dec := by
    have hsq : (1 : ℝ) ≤ Real.sqrt (8 * C_lam + 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    exact one_le_mul_of_one_le_of_one_le hsq hC_r'_ge1
  let C_const : ℝ := (C_K1 ^ (s - 1) * C_W * C_W1 * C_η) ^ (1 / p)
  have hC_const_pos : 0 < C_const := by
    have hK1_pos : 0 < C_K1 := lt_of_lt_of_le zero_lt_one hC_K1_ge1
    dsimp [C_const]; positivity
  let C_mv : ℝ := max ((L_split : ℝ) ^ 2) (C_const * C_dec * (L_split : ℝ) ^ 2)
  have hC_mv_ge1 : 1 ≤ C_mv := le_trans (one_le_pow₀ hL_split_ge1) (le_max_left _ _)
  refine ⟨C_mv, hC_mv_ge1, ?_⟩
  intro h ν σ₁ σ₂ τ M hh hν hν₁ hτ hτσ₁ hσ₁₁ hσ₂ hσ₂₁ hrel₁ hrel₂ hM hb
  have hτ_pos : 0 < τ := hh.trans_le hτ
  have hσ₁_pos : 0 < σ₁ := hτ_pos.trans_le hτσ₁
  have hσ₂_pos : 0 < σ₂ := hh.trans_le hσ₂
  have hh₁ : h ≤ 1 := hτ.trans (hτσ₁.trans hσ₁₁)
  have hν_rpow_ge1 : 1 ≤ ν ^ (-(k : ℝ) / 2) := by
    have hneg : -(k : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hν hν₁ hneg
  have hh_rpow_ge1 : 1 ≤ h ^ (-ε₁) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ (by linarith)
  let τ' : ℝ := A_k * τ
  have hτ'_ge : τ ≤ τ' := le_mul_of_one_le_left hτ_pos.le hA_k_ge1
  have hτ'_pos : 0 < τ' := hτ_pos.trans_le hτ'_ge
  -- Degenerate case `σ₁ < τ'`: split `[a₁, b₁]` directly into `≤ L_split` blocks of length `≤ τ`.
  by_cases hcase : τ' ≤ σ₁
  swap
  · push Not at hcase
    have hsp := hasBilinearBound_split_left (σ₁' := σ₁) hk1 hτ_pos hq_pos.le hq_le_p hM hb
    refine hasBilinearBound_mono le_rfl le_rfl le_rfl ?_ hsp
    have hdiv_lt : σ₁ / τ < A_k := (div_lt_iff₀ hτ_pos).mpr hcase
    have hfl_le : Nat.floor (σ₁ / τ) + 1 ≤ L_split :=
      Nat.add_le_add_right (Nat.floor_mono hdiv_lt.le) 1
    have hL_le : ((Nat.floor (σ₁ / τ) + 1 : ℕ) : ℝ) ^ 2 ≤ (L_split : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hfl_le) 2
    have h1 : (L_split : ℝ) ^ 2 ≤ C_mv := le_max_left _ _
    have h2 : C_mv ≤ C_mv * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) := by
      have ha : C_mv ≤ C_mv * ν ^ (-(k : ℝ) / 2) :=
        le_mul_of_one_le_right (le_trans zero_le_one hC_mv_ge1) hν_rpow_ge1
      exact ha.trans (le_mul_of_one_le_right (by positivity) hh_rpow_ge1)
    exact mul_le_mul_of_nonneg_right (hL_le.trans (h1.trans h2)) hM
  -- Main case: `τ' ≤ σ₁ ≤ 1`, which automatically forces `σ₂' := C_box * σ₂ ≤ 1`.
  let σ₂' : ℝ := C_box * σ₂
  have hσ₂'_pos : 0 < σ₂' := mul_pos hC_box_pos hσ₂_pos
  have hσ₂'_le1 : σ₂' ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hinv_lt : C_box⁻¹ < σ₂ := by
      have := (inv_mul_lt_iff₀ hC_box_pos).mpr hgt
      simpa only [mul_one] using this
    have hkr_le : k - r + 1 ≤ k := by omega
    have hpow1 : A_k⁻¹ ≤ (C_box⁻¹) ^ (k - r + 1) := by
      dsimp only [A_k]
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr hC_box_pos.le) (inv_le_one_of_one_le₀ hC_box_ge1)
        hkr_le
    have hpow2 : (C_box⁻¹) ^ (k - r + 1) < σ₂ ^ (k - r + 1) :=
      pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr hC_box_pos.le) (by omega)
    have hτ_le1 : τ ≤ 1 := hτσ₁.trans hσ₁₁
    have hτr_le : τ ^ r ≤ τ := by
      calc τ ^ r ≤ τ ^ 1 := pow_le_pow_of_le_one hτ_pos.le hτ_le1 hr
        _ = τ := pow_one τ
    have hlt_τ : A_k⁻¹ < τ := (hpow1.trans_lt hpow2).trans_le (hrel₂.trans hτr_le)
    have h1_lt : 1 < A_k * τ := by
      have := mul_lt_mul_of_pos_left hlt_τ hA_k_pos
      rwa [mul_inv_cancel₀ hA_k_pos.ne'] at this
    have hτ'_le1 : τ' ≤ 1 := hcase.trans hσ₁₁
    exact not_lt_of_ge hτ'_le1 h1_lt
  have hrel₁' : σ₁ ^ (r + 1) ≤ τ' ^ r :=
    hrel₁.trans (pow_le_pow_left₀ hτ_pos.le hτ'_ge r)
  have hrel₂' : σ₂' ^ (k - r + 1) ≤ τ' ^ r := by
    have hkr_mul : k - r + 1 ≤ k * r := by
      have h1 : k - r + 1 ≤ k := by omega
      exact h1.trans (Nat.le_mul_of_pos_right k hr)
    have hCpow : C_box ^ (k - r + 1) ≤ A_k ^ r := by
      dsimp only [A_k]; rw [← pow_mul]
      exact pow_le_pow_right₀ hC_box_ge1 hkr_mul
    calc σ₂' ^ (k - r + 1) = C_box ^ (k - r + 1) * σ₂ ^ (k - r + 1) := mul_pow C_box σ₂ _
      _ ≤ A_k ^ r * τ ^ r := mul_le_mul hCpow hrel₂ (by positivity) (by positivity)
      _ = τ' ^ r := (mul_pow A_k τ r).symm
  -- Upgrade `hb` from `τ` to `τ' = A_k * τ` via `hasBilinearBound_split_left`.
  let M' : ℝ := (L_split : ℝ) ^ 2 * M
  have hM'_nn : 0 ≤ M' := by positivity
  have hb' : HasBilinearBound k h ν τ' σ₂ q M' := by
    have hsp := hasBilinearBound_split_left (σ₁' := τ') hk1 hτ_pos hq_pos.le hq_le_p hM hb
    have hdiv : τ' / τ = A_k := mul_div_cancel_right₀ A_k hτ_pos.ne'
    rw [hdiv] at hsp
    exact hsp
  -- Establish `r`-dimensional decoupling at dilation `lam_r` and scale `τ' / σ₁`.
  let lam_r : ℝ := C_proj * ((4 : ℝ) ^ k + 1) * ν ^ (-(k : ℝ))
  let lam_r' : ℝ := max 1 lam_r
  let D_r : ℝ := C_dec * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁)
  have hD_r_ge1 : 1 ≤ D_r :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC_dec_ge1 hν_rpow_ge1) hh_rpow_ge1
  have hdec_r_lam : HasSepDecoupling r lam_r q (τ' / σ₁) D_r := by
    have hνk_ge1 : 1 ≤ ν ^ (-(k : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hν hν₁ (by simp)
    have hlam'_le : lam_r' ≤ C_lam * ν ^ (-(k : ℝ)) := by
      refine max_le (one_le_mul_of_one_le_of_one_le hC_lam_ge1 hνk_ge1) ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hC_r'_h_ge1 : 1 ≤ C_r' * h ^ (-ε₁) :=
      one_le_mul_of_one_le_of_one_le hC_r'_ge1 hh_rpow_ge1
    have hunit := hasSepDecoupling_of_unit (k := r) (p := q) (lam := lam_r')
      (h := τ' / σ₁) (D := C_r' * h ^ (-ε₁)) (by linarith) (le_max_left _ _)
      (div_pos hτ'_pos hσ₁_pos) hC_r'_h_ge1 fun hle ↦ by
        have hpos : 0 < 8 * lam_r' * (τ' / σ₁) := by
          have : 0 < lam_r' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have : 0 < τ' / σ₁ := div_pos hτ'_pos hσ₁_pos
          positivity
        have hbase := hC_r (8 * lam_r' * (τ' / σ₁)) ⟨hpos, hle⟩
        refine hasSepDecoupling_mono zero_le_one le_rfl hpos.le ?_ hbase
        have hge_h : h ≤ 8 * lam_r' * (τ' / σ₁) := by
          have h1 : h ≤ τ' / σ₁ := by
            rw [le_div_iff₀ hσ₁_pos]
            calc h * σ₁ ≤ h * 1 := mul_le_mul_of_nonneg_left hσ₁₁ hh.le
              _ = h := mul_one h
              _ ≤ τ' := hτ.trans hτ'_ge
          have h2 : (1 : ℝ) ≤ 8 * lam_r' := by linarith [le_max_left (1 : ℝ) lam_r]
          exact h1.trans (le_mul_of_one_le_left (div_pos hτ'_pos hσ₁_pos).le h2)
        have hrp : (8 * lam_r' * (τ' / σ₁)) ^ (-ε₁) ≤ h ^ (-ε₁) :=
          Real.rpow_le_rpow_of_nonpos hh hge_h (by linarith)
        have hCr_le : C_r ≤ C_r' := le_max_right _ _
        exact mul_le_mul hCr_le hrp (by positivity) (by positivity)
    refine hasSepDecoupling_mono (by positivity) (le_max_right _ _)
      (div_pos hτ'_pos hσ₁_pos).le ?_ hunit
    have hsqrt_le :
        Real.sqrt (8 * lam_r' + 2) ≤ Real.sqrt (8 * C_lam + 2) * ν ^ (-(k : ℝ) / 2) := by
      have h1 : 8 * lam_r' + 2 ≤ (8 * C_lam + 2) * ν ^ (-(k : ℝ)) := by
        have ha : 8 * lam_r' ≤ 8 * C_lam * ν ^ (-(k : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hlam'_le (by norm_num)
        have hb2 : (2 : ℝ) ≤ 2 * ν ^ (-(k : ℝ)) :=
          le_mul_of_one_le_right (by norm_num) hνk_ge1
        linarith
      calc Real.sqrt (8 * lam_r' + 2)
          ≤ Real.sqrt ((8 * C_lam + 2) * ν ^ (-(k : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (8 * C_lam + 2) * Real.sqrt (ν ^ (-(k : ℝ))) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (8 * C_lam + 2) * ν ^ (-(k : ℝ) / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hν.le]
            congr 1; ring
    dsimp only [D_r, C_dec]
    calc Real.sqrt (8 * lam_r' + 2) * (C_r' * h ^ (-ε₁))
        ≤ (Real.sqrt (8 * C_lam + 2) * ν ^ (-(k : ℝ) / 2)) * (C_r' * h ^ (-ε₁)) :=
          mul_le_mul_of_nonneg_right hsqrt_le (zero_le_one.trans hC_r'_h_ge1)
      _ = Real.sqrt (8 * C_lam + 2) * C_r' * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) := by ring
  -- Now prove the bilinear bound for arbitrary separated families `(f₁, f₂)`.
  intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  -- Unified shift `s₂ ∈ [a₂, b₂]` so `t₀ := a₁ - s₂` satisfies `ν ≤ |t₀| ≤ 1`.
  let s₂ : ℝ := if b₂ + ν ≤ a₁ then b₂ else a₂
  let t₀ : ℝ := a₁ - s₂
  have ht₂_shift : ∀ j : Fin m₂, |t₂ j - s₂| ≤ σ₂ := fun j ↦ by
    dsimp only [s₂]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [(ht₂ j).1, (ht₂ j).2, hlen₂]
  have ht₀_ge : ν ≤ |t₀| := by
    dsimp only [t₀, s₂]
    split_ifs with h1
    · rw [abs_of_nonneg (by linarith only [h1, hν])]; linarith only [h1]
    · have h2 : b₁ + ν ≤ a₂ := hsep.resolve_right h1
      rw [abs_of_nonpos (by linarith only [hab₁, h2, hν])]; linarith only [hab₁, h2]
  have ht₀_le : |t₀| ≤ 1 := by
    dsimp only [t₀, s₂]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [ha₁, hab₁, hb₁, ha₂, hab₂, hb₂]
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at ht₀_ge; exact not_lt_of_ge ht₀_ge hν
  -- Apply unit-determinant parabolic shear `L_sh := momentAffineEquiv k s₂ 1`.
  let L_sh : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    momentAffineEquiv k s₂ one_ne_zero
  let c₂ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.momentCurve k s₂
  have hdet_sh_eq : LinearMap.det L_sh.toLinearMap = 1 := det_momentAffineLin_one k s₂
  have hdet_sh_symm : |LinearMap.det L_sh.symm.toLinearMap| = 1 := by
    have hcomp : L_sh.symm.toLinearMap.comp L_sh.toLinearMap = LinearMap.id := by ext x; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, hdet_sh_eq, mul_one, LinearMap.det_id] at h1
    rw [h1, abs_one]
  let g₁ : Fin m₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
    fun i ↦ schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (f₁ i)
  let g₂ : Fin m₂ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
    fun j ↦ schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (f₂ j)
  let F₁ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := ∑ i : Fin m₁, g₁ i
  let F₂ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := ∑ j : Fin m₂, g₂ j
  have hg₁_supp : ∀ i : Fin m₁,
      tsupport (𝓕 (g₁ i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        momentFrenetBall k 1 h (t₁ i - s₂) := fun i ξ hξ ↦ by
    rw [tsupport_fourier_schwartzAffineFreq] at hξ
    rcases hξ with ⟨η, hη, rfl⟩
    have hη_b : η ∈ momentFrenetBall k 1 h (t₁ i) := hf₁ i hη
    have himg := image_momentFrenetBall_momentAffine (k := k) s₂ one_pos 1 h (t₁ i - s₂)
    rw [one_mul, one_mul, add_sub_cancel] at himg
    rw [← himg] at hη_b
    rcases hη_b with ⟨ζ, hζ, rfl⟩
    dsimp only [c₂]
    have hlin : momentAffineLin k s₂ 1 ζ = L_sh ζ := rfl
    rw [hlin, map_add, L_sh.symm_apply_apply]
    simpa only [neg_add_cancel_left] using hζ
  have hg₂_supp : ∀ j : Fin m₂,
      tsupport (𝓕 (g₂ j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        momentFrenetBall k 1 h (t₂ j - s₂) := fun j ξ hξ ↦ by
    rw [tsupport_fourier_schwartzAffineFreq] at hξ
    rcases hξ with ⟨η, hη, rfl⟩
    have hη_b : η ∈ momentFrenetBall k 1 h (t₂ j) := hf₂ j hη
    have himg := image_momentFrenetBall_momentAffine (k := k) s₂ one_pos 1 h (t₂ j - s₂)
    rw [one_mul, one_mul, add_sub_cancel] at himg
    rw [← himg] at hη_b
    rcases hη_b with ⟨ζ, hζ, rfl⟩
    dsimp only [c₂]
    have hlin : momentAffineLin k s₂ 1 ζ = L_sh ζ := rfl
    rw [hlin, map_add, L_sh.symm_apply_apply]
    simpa only [neg_add_cancel_left] using hζ
  have hI_eq : ∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ q * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ s =
      ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s := by
    have h1 : F₁ = schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (∑ i : Fin m₁, f₁ i) :=
      (map_sum (schwartzAffineFreq L_sh.symm (-L_sh.symm c₂)) f₁ Finset.univ).symm
    have h2 : F₂ = schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) (∑ j : Fin m₂, f₂ j) :=
      (map_sum (schwartzAffineFreq L_sh.symm (-L_sh.symm c₂)) f₂ Finset.univ).symm
    rw [h1, h2, lintegral_mul_schwartzAffineFreq L_sh.symm (-L_sh.symm c₂) _ _ hq_pos.le hs_pos.le,
      hdet_sh_symm, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  -- Construct box kernel `φ = schwartzBoxKernel R hR` reproducing `F₂` and its envelope `(W, η)`.
  let R : Fin k → ℝ := fun m ↦ (σ₂' ^ (m.1 + 1))⁻¹
  have hR : ∀ m : Fin k, 0 < R m := fun m ↦ inv_pos.mpr (pow_pos hσ₂'_pos _)
  have hR_inv : ∀ m : Fin k, (R m)⁻¹ = σ₂' ^ (m.1 + 1) := fun m ↦ inv_inv _
  let φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := schwartzBoxKernel R hR
  have hF₂_supp : tsupport (𝓕 (F₂ : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ m : Fin k, |ξ m| ≤ (R m)⁻¹} := by
    have hcl : IsClosed {ξ : EuclideanSpace ℝ (Fin k) | ∀ m : Fin k, |ξ m| ≤ (R m)⁻¹} := by
      have : {ξ : EuclideanSpace ℝ (Fin k) | ∀ m : Fin k, |ξ m| ≤ (R m)⁻¹} =
          ⋂ m : Fin k, {ξ : EuclideanSpace ℝ (Fin k) | |ξ m| ≤ (R m)⁻¹} := by
        ext ξ; simp
      rw [this]
      exact isClosed_iInter fun m ↦
        isClosed_le ((EuclideanSpace.proj m).continuous).abs continuous_const
    refine tsupport_fourier_sum_subset Finset.univ g₂ hcl fun j _ ξ hξ m ↦ ?_
    rw [hR_inv m]
    exact momentFrenetBall_coord_bound hh hσ₂ (ht₂_shift j) (hg₂_supp j hξ) m
  have hF₂_conv : SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) φ F₂ = F₂ :=
    schwartzBoxKernel_convolution_eq_self R hR F₂ hF₂_supp
  obtain ⟨W, η, _hW_nn, hW_cont, hW_int, hη_supp, hφ_env, hη_int⟩ := henv R hR
  let ρ_R : ℝ := ∏ m : Fin k, (R m)⁻¹
  -- Partition `Fin m₁` into `τ'`-blocks `B l` (`l : Fin L₁`).
  let L₁ : ℕ := Nat.floor (σ₁ / τ') + 1
  let blk : Fin m₁ → Fin L₁ := fun i ↦
    ⟨Nat.floor ((t₁ i - a₁) / τ'), Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith only [(ht₁ i).2, hlen₁]) hτ'_pos.le))⟩
  let B : Fin L₁ → Finset (Fin m₁) := fun l ↦ Finset.univ.filter (fun i ↦ blk i = l)
  let G : Fin L₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun l ↦ ∑ i ∈ B l, g₁ i
  have hF₁_sum : F₁ = ∑ l : Fin L₁, G l :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) g₁).symm
  have hL₁_mem : ∀ l : Fin L₁, ((l.1 : ℝ) * τ') / σ₁ ∈ Set.Icc (0 : ℝ) 1 := fun l ↦ by
    refine ⟨by positivity, (div_le_one hσ₁_pos).mpr ?_⟩
    have hlt : l.1 ≤ Nat.floor (σ₁ / τ') := Nat.lt_succ_iff.mp l.2
    have hle : (l.1 : ℝ) ≤ σ₁ / τ' :=
      le_trans (by exact_mod_cast hlt) (Nat.floor_le (div_nonneg hσ₁_pos.le hτ'_pos.le))
    exact (le_div_iff₀ hτ'_pos).mp hle
  have hG_supp : ∀ l : Fin L₁,
      tsupport (𝓕 (G l : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        momentFrenetBall k ((4 : ℝ) ^ k) τ' (t₀ + (l.1 : ℝ) * τ') := fun l ↦ by
    refine tsupport_fourier_sum_subset (B l) g₁
      (isClosed_momentFrenetBall k ((4 : ℝ) ^ k) τ' (t₀ + (l.1 : ℝ) * τ')) fun i hi ↦ ?_
    have hbi : Nat.floor ((t₁ i - a₁) / τ') = l.1 :=
      congrArg Fin.val (Finset.mem_filter.mp hi).2
    have hnn : 0 ≤ (t₁ i - a₁) / τ' := div_nonneg (sub_nonneg.mpr (ht₁ i).1) hτ'_pos.le
    have hlo : (l.1 : ℝ) * τ' ≤ t₁ i - a₁ := by
      have := Nat.floor_le hnn; rw [hbi, le_div_iff₀ hτ'_pos] at this; exact this
    have hhi : t₁ i - a₁ < ((l.1 : ℝ) + 1) * τ' := by
      have := Nat.lt_floor_add_one ((t₁ i - a₁) / τ')
      rw [hbi, div_lt_iff₀ hτ'_pos] at this; exact this
    have hdist : |(t₁ i - s₂) - (t₀ + (l.1 : ℝ) * τ')| ≤ (4 * τ') / 2 := by
      have hsub : (t₁ i - s₂) - (t₀ + (l.1 : ℝ) * τ') = (t₁ i - a₁) - (l.1 : ℝ) * τ' := by
        dsimp only [t₀]; ring
      rw [hsub, abs_le]
      constructor <;> linarith only [hlo, hhi, hτ'_pos]
    have h1 := momentFrenetBall_subset_unit_coarse (k := k) zero_le_one hh
      (by linarith only [hτ, hτ'_ge, hτ'_pos]) hdist (by linarith only [hτ, hτ'_ge, hτ'_pos])
    exact (hg₁_supp i).trans (h1.trans (momentFrenetBall_scale_lam (by norm_num) hτ'_pos.le _))
  -- Step A: Freeze `F₂` via `move1_convolution_freeze`.
  have hstepA : ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖F₂ x‖ₑ ^ s ≤
      ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
        ∫⁻ v, ENNReal.ofReal (W v) *
          ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) *
            ‖F₂ y‖ₑ ^ s :=
    move1_convolution_freeze hR hq_pos hs_ge1 hK1_le F₁ F₂ η W hW_cont hF₂_conv hφ_env
  -- Step B + C: For each fixed `v`, bound the `y`-integral via slice decoupling, Minkowski, `hb'`.
  set S₁ : ℝ≥0∞ := (∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  set S₂ : ℝ≥0∞ := (∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  have hinner_v : ∀ v : EuclideanSpace ℝ (Fin k),
      ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s ≤
        ENNReal.ofReal D_r ^ q * ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p *
          S₁ ^ q * S₂ ^ s := fun v ↦ by
    -- Pointwise-in-`y` lower-dimensional decoupling via `schwartz_pairing_decoupling_step`.
    let g_l : Fin L₁ → EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun l y ↦
      (ENNReal.ofReal ρ_R * ∫⁻ x, ‖G l x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q) *
        ‖F₂ y‖ₑ ^ (2 * s / q)
    have hdec_y : ∀ y : EuclideanSpace ℝ (Fin k),
        (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s ≤
          ENNReal.ofReal D_r ^ q * (∑ l : Fin L₁, g_l l y) ^ (q / 2) := fun y ↦ by
      let η_a : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := schwartzTranslate (y + v) η
      have hη_a_supp : tsupport (𝓕 (η_a : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          {e : EuclideanSpace ℝ (Fin k) | ∀ m : Fin k, |e m| ≤ σ₂' ^ (m.1 + 1)} := by
        rw [tsupport_fourier_schwartzTranslate]
        intro e he m
        simpa only [hR_inv m] using hη_supp he m
      have hstep : eLpNorm (∑ l : Fin L₁,
            SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l))
          (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal D_r *
            (∑ l : Fin L₁, eLpNorm
              (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l))
              (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ) :=
        schwartz_pairing_decoupling_step hr hrk hproj hν ht₀_ge ht₀_le ht₀_ne
          hτ'_pos hcase hσ₁₁ hσ₂'_pos hσ₂'_le1 hrel₁' hrel₂' hdec_r_lam hL₁_mem G hG_supp
          η_a hη_a_supp
      have hsum_pair : ∑ l : Fin L₁,
          SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l) =
          SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a F₁ := by
        rw [hF₁_sum]
        exact (map_sum (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a) G Finset.univ).symm
      rw [← coe_finset_sum_schwartz, hsum_pair] at hstep
      have hpair_int : ∀ f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
          eLpNorm (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a f)
            (ENNReal.ofReal q) volume ^ q =
            ∫⁻ x, ‖f x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q := fun f ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top (SchwartzMap.pairing _ η_a f).continuous.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
          ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
          schwartzTranslate_apply, eNorm_mul, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      have hpow_q := ENNReal.rpow_le_rpow hstep hq_pos.le
      rw [hpair_int F₁, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * q = q / 2 by ring] at hpow_q
      have hterm_l : ∀ l : Fin L₁,
          eLpNorm (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) η_a (G l))
            (ENNReal.ofReal q) volume ^ 2 =
            (∫⁻ x, ‖G l x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q) := fun l ↦ by
        rw [← hpair_int (G l), ← ENNReal.rpow_mul,
          show q * (2 / q) = (2 : ℕ) by field_simp [hq_pos.ne']; norm_num,
          ENNReal.rpow_natCast]
      simp_rw [hterm_l] at hpow_q
      calc (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s
          ≤ (ENNReal.ofReal ρ_R * (ENNReal.ofReal D_r ^ q *
              (∑ l : Fin L₁, (∫⁻ x, ‖G l x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q)) ^
                (q / 2))) * ‖F₂ y‖ₑ ^ s := by gcongr
        _ = ENNReal.ofReal D_r ^ q *
              ((ENNReal.ofReal ρ_R ^ (2 / q)) ^ (q / 2) *
                (∑ l : Fin L₁, (∫⁻ x, ‖G l x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) ^ (2 / q)) ^
                  (q / 2) * (‖F₂ y‖ₑ ^ (2 * s / q)) ^ (q / 2)) := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show (2 / q) * (q / 2) = 1 by field_simp [hq_pos.ne'],
              show (2 * s / q) * (q / 2) = s by field_simp [hq_pos.ne'],
              ENNReal.rpow_one]
            ring
        _ = ENNReal.ofReal D_r ^ q * (∑ l : Fin L₁, g_l l y) ^ (q / 2) := by
            congr 1
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            dsimp only [g_l]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hg_meas : ∀ l ∈ (Finset.univ : Finset (Fin L₁)), AEMeasurable (g_l l) volume :=
      fun l _ ↦ by
        have hm : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            ‖G l p.2‖ₑ ^ q * ‖η (p.2 - (p.1 + v))‖ₑ ^ q) :=
          ((G l).continuous.eNorm.comp continuous_snd).measurable.pow_const q |>.mul
            ((η.continuous.eNorm.comp (continuous_snd.sub
              (continuous_fst.add continuous_const))).measurable.pow_const q)
        exact ((measurable_const.mul hm.lintegral_prod_right').pow_const (2 / q)).mul
          (F₂.continuous.eNorm.measurable.pow_const (2 * s / q)) |>.aemeasurable
    -- Apply Minkowski's integral inequality (`lintegral_sum_rpow_le`) with exponent `q / 2 ≥ 1`.
    have hmink := lintegral_sum_rpow_le Finset.univ hg_meas (p := q / 2) (by linarith only [hq_ge2])
    -- Bound each block `l : Fin L₁` by swapping `y` and `x`, shifting `z = x - (y + v)`, and `hb'`.
    have hblock_l : ∀ l : Fin L₁,
        (∫⁻ y, g_l l y ^ (q / 2)) ^ (1 / (q / 2)) ≤
          (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) ^ (2 / q) *
            ∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 := fun l ↦ by
      have h1div : (1 : ℝ) / (q / 2) = 2 / q := by field_simp [hq_pos.ne']
      rw [h1div]
      have hswap_l : ∫⁻ y, g_l l y ^ (q / 2) =
          ∫⁻ z, (ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) *
            ∫⁻ x, ‖G l x‖ₑ ^ q * ‖(schwartzTranslate (v + z) F₂) x‖ₑ ^ s :=
        move1_block_swap (G l) F₂ η v hq_pos hs_pos
      have hbilin_z : ∀ z : EuclideanSpace ℝ (Fin k),
          ∫⁻ x, ‖G l x‖ₑ ^ q * ‖(schwartzTranslate (v + z) F₂) x‖ₑ ^ s ≤
            ENNReal.ofReal M' ^ p *
              ((∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ q *
              S₂ ^ s := fun z ↦
        move1_block_bilin hq_pos hs_pos hτ'_pos ha₁ hb₁ ha₂ hab₂ hb₂ hlen₂ hsep
          ht₁ hs₁ hf₁ ht₂ hs₂ hf₂ hb' blk (fun _ ↦ rfl) l (v + z)
      have htot_l : ∫⁻ y, g_l l y ^ (q / 2) ≤
          ENNReal.ofReal C_η * (ENNReal.ofReal M' ^ p *
            ((∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ q *
            S₂ ^ s) := by
        rw [hswap_l]
        calc ∫⁻ z, (ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) *
                ∫⁻ x, ‖G l x‖ₑ ^ q * ‖(schwartzTranslate (v + z) F₂) x‖ₑ ^ s
            ≤ ∫⁻ z, (ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) *
                (ENNReal.ofReal M' ^ p *
                  ((∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ q *
                  S₂ ^ s) :=
              lintegral_mono fun z ↦ mul_le_mul_of_nonneg_left (hbilin_z z) bot_le
          _ = ENNReal.ofReal C_η * (ENNReal.ofReal M' ^ p *
                ((∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ q *
                S₂ ^ s) := by
              have hmeas_η : Measurable (fun z ↦ ENNReal.ofReal ρ_R * ‖η z‖ₑ ^ q) :=
                measurable_const.mul (η.continuous.eNorm.measurable.pow_const q)
              rw [lintegral_mul_const _ hmeas_η, hη_int]
      have hrp := ENNReal.rpow_le_rpow htot_l (by positivity : (0 : ℝ) ≤ 2 / q)
      refine hrp.trans_eq ?_
      set Sum_l : ℝ≥0∞ := ∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2
      have hrearr : ENNReal.ofReal C_η * (ENNReal.ofReal M' ^ p * (Sum_l ^ (1 / 2 : ℝ)) ^ q *
          S₂ ^ s) =
          (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) * (Sum_l ^ (1 / 2 : ℝ)) ^ q := by
        ring
      rw [hrearr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul (Sum_l ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul Sum_l,
        show (1 / 2 : ℝ) * (q * (2 / q)) = 1 by field_simp [hq_pos.ne'], ENNReal.rpow_one]
    have hsum_blocks : ∑ l : Fin L₁, (∫⁻ y, g_l l y ^ (q / 2)) ^ (1 / (q / 2)) ≤
        (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) ^ (2 / q) *
          ∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 := by
      calc ∑ l : Fin L₁, (∫⁻ y, g_l l y ^ (q / 2)) ^ (1 / (q / 2))
          ≤ ∑ l : Fin L₁, (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) ^ (2 / q) *
              ∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ hblock_l l
        _ = (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) ^ (2 / q) *
              ∑ l : Fin L₁, ∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s) ^ (2 / q) *
              ∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hmink_pow := ENNReal.rpow_le_rpow (hmink.trans hsum_blocks)
      (by positivity : (0 : ℝ) ≤ q / 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : (q / 2) ≠ 0),
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, show (2 / q) * (q / 2) = 1 by field_simp [hq_pos.ne'],
      ENNReal.rpow_one] at hmink_pow
    have hS₁q : (∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (q / 2) =
        S₁ ^ q := by
      dsimp only [S₁]; rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * q = q / 2 by ring]
    rw [hS₁q] at hmink_pow
    calc ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) * ‖F₂ y‖ₑ ^ s
        ≤ ∫⁻ y, ENNReal.ofReal D_r ^ q * (∑ l : Fin L₁, g_l l y) ^ (q / 2) :=
          lintegral_mono hdec_y
      _ = ENNReal.ofReal D_r ^ q * ∫⁻ y, (∑ l : Fin L₁, g_l l y) ^ (q / 2) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal D_r ^ q *
            (ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p * S₂ ^ s * S₁ ^ q) :=
          mul_le_mul_of_nonneg_left hmink_pow bot_le
      _ = ENNReal.ofReal D_r ^ q * ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p *
            S₁ ^ q * S₂ ^ s := by ring
  -- Combine Step A and `hinner_v`, integrate `W v`, and raise to `1 / p`.
  have hI_le : ∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ q * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ s ≤
      (ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W * ENNReal.ofReal C_W1 *
        ENNReal.ofReal C_η * ENNReal.ofReal D_r ^ q * ENNReal.ofReal M' ^ p) *
        S₁ ^ q * S₂ ^ s := by
    rw [hI_eq]
    refine hstepA.trans ?_
    calc ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
            ∫⁻ v, ENNReal.ofReal (W v) *
              ∫⁻ y, (ENNReal.ofReal ρ_R * ∫⁻ x, ‖F₁ x‖ₑ ^ q * ‖η (x - (y + v))‖ₑ ^ q) *
                ‖F₂ y‖ₑ ^ s
        ≤ ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
            ∫⁻ v, ENNReal.ofReal (W v) *
              (ENNReal.ofReal D_r ^ q * ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p *
                S₁ ^ q * S₂ ^ s) :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono fun v ↦ mul_le_mul_of_nonneg_left (hinner_v v) bot_le) bot_le
      _ = ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W *
            (ENNReal.ofReal C_W1 *
              (ENNReal.ofReal D_r ^ q * ENNReal.ofReal C_η * ENNReal.ofReal M' ^ p *
                S₁ ^ q * S₂ ^ s)) := by
          have hmeas_W : Measurable (fun v ↦ ENNReal.ofReal (W v)) :=
            (ENNReal.continuous_ofReal.comp hW_cont).measurable
          rw [lintegral_mul_const _ hmeas_W, hW_int]
      _ = (ENNReal.ofReal C_K1 ^ (s - 1) * ENNReal.ofReal C_W * ENNReal.ofReal C_W1 *
            ENNReal.ofReal C_η * ENNReal.ofReal D_r ^ q * ENNReal.ofReal M' ^ p) *
            S₁ ^ q * S₂ ^ s := by ring
  have hfinal := ENNReal.rpow_le_rpow hI_le (by positivity : (0 : ℝ) ≤ 1 / p)
  refine hfinal.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul S₁, ← ENNReal.rpow_mul S₂, mul_one_div, mul_one_div]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ bot_le) bot_le
  have hCK1_nn : 0 ≤ C_K1 := zero_le_one.trans hC_K1_ge1
  have hDr_nn : 0 ≤ D_r := zero_le_one.trans hD_r_ge1
  rw [ENNReal.ofReal_rpow_of_nonneg hCK1_nn (sub_nonneg.mpr hs_ge1),
    ENNReal.ofReal_rpow_of_nonneg hDr_nn hq_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hM'_nn hp_pos.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrp_split :
      (C_K1 ^ (s - 1) * C_W * C_W1 * C_η * D_r ^ q * M' ^ p) ^ (1 / p) =
        C_const * D_r ^ (q / p) * M' := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hDr_nn, ← Real.rpow_mul hM'_nn,
      mul_one_div, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hrp_split]
  have hDr_le : D_r ^ (q / p) ≤ D_r := by
    calc D_r ^ (q / p) ≤ D_r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD_r_ge1 ((div_le_one hp_pos).mpr hq_le_p)
      _ = D_r := Real.rpow_one D_r
  have hC_le : C_const * C_dec * (L_split : ℝ) ^ 2 ≤ C_mv := le_max_right _ _
  calc C_const * D_r ^ (q / p) * M'
      ≤ C_const * D_r * M' := by gcongr
    _ = (C_const * C_dec * (L_split : ℝ) ^ 2) * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M := by
        dsimp only [D_r, M']; ring
    _ ≤ C_mv * ν ^ (-(k : ℝ) / 2) * h ^ (-ε₁) * M := by gcongr

end MoveOne

end MeasureTheory
