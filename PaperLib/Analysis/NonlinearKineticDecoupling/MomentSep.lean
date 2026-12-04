module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentKernel

/-!
# Separated-Center Moment-Curve Decoupling and Bilinear Functionals

Defines the separated-center `ℓ^2 L^p` moment-curve decoupling predicate `HasSepDecoupling` and the
critical-exponent bilinear decoupling functional `HasBilinearBound`, together with their basic
structural properties: monotonicity, trivial `√M` bounds, parabolic subinterval rescaling via
`momentAffineEquiv`, dilation upgrade from `lam = 1` to arbitrary `lam ≥ 1`, specialization to
`momentIntervalPartition`, the `k = 1, p = 2` Plancherel base case, (under standard Lean axioms)
non-tautology
witnesses, bilinear symmetry, Hölder convexity in the exponent `c`, and subinterval block splitting.

## Main declarations

- Separated-center linear decoupling: `MeasureTheory.coe_finset_sum_schwartz`,
  `MeasureTheory.HasSepDecoupling`, `MeasureTheory.hasSepDecoupling_iff`,
  `MeasureTheory.hasSepDecoupling_mono`, `MeasureTheory.card_le_of_sep`,
  `MeasureTheory.card_le_of_sep_real`, `MeasureTheory.eLpNorm_sum_le_sqrt_card`,
  `MeasureTheory.hasSepDecoupling_trivial`, `MeasureTheory.hasSepDecoupling_subinterval_rescale`,
  `MeasureTheory.tsupport_fourier_sum_subset`, `MeasureTheory.hasSepDecoupling_of_unit`,
  `MeasureTheory.hasSepDecoupling_to_momentIntervalPartition`,
  `MeasureTheory.hasSepDecoupling_k1_l2`, `MeasureTheory.not_hasSepDecoupling_lt_one`.
- Critical-exponent bilinear decoupling: `MeasureTheory.HasBilinearBound`,
  `MeasureTheory.hasBilinearBound_iff`, `MeasureTheory.hasBilinearBound_mono`,
  `MeasureTheory.hasBilinearBound_symm`, `MeasureTheory.hasBilinearBound_holder`,
  `MeasureTheory.hasBilinearBound_zero`, `MeasureTheory.hasBilinearBound_zero_of_le`,
  `MeasureTheory.hasBilinearBound_of_decoupling`, `MeasureTheory.enorm_sum_rpow_le`,
  `MeasureTheory.hasBilinearBound_split_left`, `MeasureTheory.hasBilinearBound_split_both`,
  `MeasureTheory.not_hasBilinearBound_nonpos`.
-/

@[expose] public section

namespace MeasureTheory

open Real FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Separated-Center Linear Decoupling -/

section SepDecoupling

/-- Coercion of a finite sum of Schwartz functions equals the pointwise sum of coercions. -/
lemma coe_finset_sum_schwartz {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) : EuclideanSpace ℝ (Fin k) → ℂ) =
      ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin k) → ℂ) := by
  ext x
  simp [Finset.sum_apply]

/-- Separated-center `ℓ^2 L^p` decoupling on `[0, 1]` at scale `h`, dilation `lam`, and constant
`D`: for any finite `h`-separated family of centers `t_m ∈ [0, 1]` and Schwartz functions `f_m`
Fourier-supported in `momentFrenetBall k lam h (t_m)`,
`‖∑ f_m‖_{L^p} ≤ D * (∑ ‖f_m‖_{L^p}^2)^{1/2}`. -/
def HasSepDecoupling (k : ℕ) (lam p h D : ℝ) : Prop :=
  ∀ (M : ℕ) (t : Fin M → ℝ) (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)),
    (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
    (∀ m₁ m₂, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂|) →
    (∀ m, tsupport (𝓕 (f m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k lam h (t m)) →
    eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)

/-- Characterization of `HasSepDecoupling k lam p h D` by its defining `ℓ^2 L^p` inequality over
all finite `h`-separated Schwartz families supported in `lam`-dilated Frenet balls. -/
@[grind =]
lemma hasSepDecoupling_iff {k : ℕ} {lam p h D : ℝ} :
    HasSepDecoupling k lam p h D ↔
      ∀ (M : ℕ) (t : Fin M → ℝ) (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)),
        (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
        (∀ m₁ m₂, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂|) →
        (∀ m, tsupport (𝓕 (f m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k lam h (t m)) →
        eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal D *
            (∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) :=
  Iff.rfl

/-- Monotonicity of `HasSepDecoupling` in `lam` and `D`. -/
lemma hasSepDecoupling_mono {k : ℕ} {lam₁ lam₂ p h D₁ D₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂) (hh : 0 ≤ h) (hD : D₁ ≤ D₂)
    (hdec : HasSepDecoupling k lam₂ p h D₁) :
    HasSepDecoupling k lam₁ p h D₂ := by
  intro M t f ht hsep hsupp
  have h1 := hdec M t f ht hsep fun m ↦
    (hsupp m).trans (momentFrenetBall_mono hlam hlam₁ hh le_rfl)
  exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hD) bot_le)

/-- Packing bound: an `h`-separated family in `[a, b]` has cardinality at most
`⌊(b - a) / h⌋ + 1`. -/
lemma card_le_of_sep {M : ℕ} {a b h : ℝ} (hh : 0 < h)
    {t : Fin M → ℝ} (ht : ∀ m, t m ∈ Set.Icc a b)
    (hsep : ∀ m₁ m₂, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂|) :
    M ≤ Nat.floor ((b - a) / h) + 1 := by
  let N : ℕ := Nat.floor ((b - a) / h) + 1
  let idx : Fin M → Fin N := fun m ↦
    ⟨Nat.floor ((t m - a) / h), by
      have h1 : (t m - a) / h ≤ (b - a) / h :=
        div_le_div_of_nonneg_right (sub_le_sub_right (ht m).2 a) hh.le
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)⟩
  have hinj : Function.Injective idx := by
    intro m₁ m₂ heq
    by_contra hne
    have hfl : Nat.floor ((t m₁ - a) / h) = Nat.floor ((t m₂ - a) / h) :=
      congrArg Fin.val heq
    have hnn₁ : 0 ≤ (t m₁ - a) / h := div_nonneg (sub_nonneg.mpr (ht m₁).1) hh.le
    have hnn₂ : 0 ≤ (t m₂ - a) / h := div_nonneg (sub_nonneg.mpr (ht m₂).1) hh.le
    have hlo₁ : (Nat.floor ((t m₁ - a) / h) : ℝ) ≤ (t m₁ - a) / h := Nat.floor_le hnn₁
    have hhi₁ : (t m₁ - a) / h < (Nat.floor ((t m₁ - a) / h) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo₂ : (Nat.floor ((t m₂ - a) / h) : ℝ) ≤ (t m₂ - a) / h := Nat.floor_le hnn₂
    have hhi₂ : (t m₂ - a) / h < (Nat.floor ((t m₂ - a) / h) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfl] at hlo₁ hhi₁
    have habs : |(t m₁ - a) / h - (t m₂ - a) / h| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff : (t m₁ - a) / h - (t m₂ - a) / h = (t m₁ - t m₂) / h := by ring
    rw [hdiff, abs_div, abs_of_pos hh, div_lt_one hh] at habs
    exact absurd (hsep m₁ m₂ hne) (not_le.mpr habs)
  have hcard := Fintype.card_le_of_injective idx hinj
  simpa only [Fintype.card_fin] using hcard

/-- Real version of `card_le_of_sep`. -/
lemma card_le_of_sep_real {M : ℕ} {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    {t : Fin M → ℝ} (ht : ∀ m, t m ∈ Set.Icc a b)
    (hsep : ∀ m₁ m₂, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂|) :
    (M : ℝ) ≤ (b - a) / h + 1 := by
  have hnat : (M : ℝ) ≤ ((Nat.floor ((b - a) / h) + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_le_of_sep hh ht hsep
  push_cast at hnat
  have hfl : (Nat.floor ((b - a) / h) : ℝ) ≤ (b - a) / h :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le)
  linarith

/-- Triangle inequality + Cauchy–Schwarz for a finite sum of Schwartz functions in `L^p`. -/
lemma eLpNorm_sum_le_sqrt_card {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Real.sqrt (s.card : ℝ)) *
        (∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal p) volume ≤
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume :=
    eLpNorm_sum_le hp_ge
  refine htri.trans ?_
  have hfin : ∀ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume ≠ ⊤ := fun i _ ↦
    ((f i).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  let a : ι → ℝ := fun i ↦ (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal
  have ha_nn : ∀ i, 0 ≤ a i := fun _ ↦ ENNReal.toReal_nonneg
  have hsum_eq : ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (∑ i ∈ s, a i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha_nn i)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (ENNReal.ofReal_toReal (hfin i hi)).symm
  have hsq_eq : ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, a i ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sq, sq, ENNReal.ofReal_mul (ha_nn i), ENNReal.ofReal_toReal (hfin i hi)]
  rw [hsum_eq, hsq_eq, ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ ha_nn i),
    Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact hsqrt

/-- Trivial `√(2 / h)` decoupling bound for `h`-separated centers in `[0, 1]`. -/
lemma hasSepDecoupling_trivial {k : ℕ} {lam p h : ℝ} (hp : 1 ≤ p) (hh : 0 < h) (hh₁ : h ≤ 1) :
    HasSepDecoupling k lam p h (Real.sqrt (2 / h)) := by
  intro M t f ht hsep _
  refine (eLpNorm_sum_le_sqrt_card Finset.univ f hp).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) bot_le
  have hM : (M : ℝ) ≤ (1 - 0) / h + 1 := card_le_of_sep_real zero_le_one hh ht hsep
  have h1 : (1 : ℝ) ≤ 1 / h := one_le_one_div hh hh₁
  have h2 : (2 : ℝ) / h = 1 / h + 1 / h := by ring
  rw [sub_zero] at hM
  linarith

/-- Parabolic subinterval rescaling: `HasSepDecoupling` at scale `h / σ` on `[0, 1]` implies the
same decoupling constant for `h`-separated centers in any subinterval `[a, b]` of length `≤ σ`. -/
theorem hasSepDecoupling_subinterval_rescale {k : ℕ} {lam p h σ D : ℝ}
    (hp : 0 < p) (hh : 0 < h) (hσ : h ≤ σ)
    (hdec : HasSepDecoupling k lam p (h / σ) D)
    {M : ℕ} {a b : ℝ} (hlen : b - a ≤ σ)
    {t : Fin M → ℝ} {f : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)}
    (ht : ∀ m, t m ∈ Set.Icc a b)
    (hsep : ∀ m₁ m₂, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂|)
    (hsupp : ∀ m, tsupport (𝓕 (f m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k lam h (t m)) :
    eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hσ_pos : 0 < σ := hh.trans_le hσ
  let L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    momentAffineEquiv k a hσ_pos.ne'
  let c : EuclideanSpace ℝ (Fin k) := EuclideanSpace.momentCurve k a
  let g : Fin M → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
    fun m ↦ schwartzAffineFreq L.symm (-L.symm c) (f m)
  let u : Fin M → ℝ := fun m ↦ (t m - a) / σ
  have hu_mem : ∀ m, u m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    refine ⟨div_nonneg (sub_nonneg.mpr (ht m).1) hσ_pos.le,
      (div_le_one hσ_pos).mpr ?_⟩
    linarith [(ht m).2]
  have hu_sep : ∀ m₁ m₂, m₁ ≠ m₂ → h / σ ≤ |u m₁ - u m₂| := fun m₁ m₂ hne ↦ by
    have hdiff : u m₁ - u m₂ = (t m₁ - t m₂) / σ := by dsimp [u]; ring
    rw [hdiff, abs_div, abs_of_pos hσ_pos]
    exact div_le_div_of_nonneg_right (hsep m₁ m₂ hne) hσ_pos.le
  have hg_supp : ∀ m, tsupport (𝓕 (g m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k lam (h / σ) (u m) := fun m ξ hξ ↦ by
    rw [tsupport_fourier_schwartzAffineFreq] at hξ
    rcases hξ with ⟨η, hη, rfl⟩
    have hη_ball : η ∈ momentFrenetBall k lam h (t m) := hsupp m hη
    have himg := image_momentFrenetBall_momentAffine (k := k) a hσ_pos lam (h / σ) (u m)
    have hsh : σ * (h / σ) = h := mul_div_cancel₀ h hσ_pos.ne'
    have hsu : a + σ * u m = t m := by dsimp [u]; field_simp [hσ_pos.ne']; ring
    rw [hsh, hsu] at himg
    rw [← himg] at hη_ball
    rcases hη_ball with ⟨ζ, hζ, rfl⟩
    dsimp only [c]
    have hlin : momentAffineLin k a σ ζ = L ζ := rfl
    rw [hlin, map_add, L.symm_apply_apply]
    simpa only [neg_add_cancel_left] using hζ
  have hdec_g := hdec M u g hu_mem hu_sep hg_supp
  have hsum_g : ∑ m : Fin M, g m = schwartzAffineFreq L.symm (-L.symm c) (∑ m : Fin M, f m) :=
    (map_sum (schwartzAffineFreq L.symm (-L.symm c)) f Finset.univ).symm
  rw [← coe_finset_sum_schwartz, hsum_g,
    eLpNorm_schwartzAffineFreq L.symm (-L.symm c) (∑ m, f m) hp,
    coe_finset_sum_schwartz] at hdec_g
  have hdet_ne : LinearMap.det L.symm.toLinearMap ≠ 0 := by
    intro h0
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext x; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hdet_pos : 0 < |LinearMap.det L.symm.toLinearMap| := abs_pos.mpr hdet_ne
  set α : ℝ := |LinearMap.det L.symm.toLinearMap| ^ (1 - 1 / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hdet_pos _
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrhs : (∑ m : Fin M, eLpNorm (g m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal α *
        (∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
    have hterm : ∀ m, eLpNorm (g m) (ENNReal.ofReal p) volume ^ 2 =
        ENNReal.ofReal α ^ 2 * eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := fun m ↦ by
      rw [eLpNorm_schwartzAffineFreq L.symm (-L.symm c) (f m) hp, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_natCast (ENNReal.ofReal α) 2, ← ENNReal.rpow_mul]
    norm_num
  rw [hrhs] at hdec_g
  have hdec_g' : ENNReal.ofReal α * eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal α * (ENNReal.ofReal D *
        (∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) := by
    simpa only [mul_left_comm, mul_assoc] using hdec_g
  have hcancel := mul_le_mul_of_nonneg_left hdec_g' (bot_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal α)⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hα_ne0 hα_top, one_mul, one_mul] at hcancel

/-- Helper: `tsupport (𝓕 (∑ i ∈ s, f i))` is contained in any closed set containing every
`tsupport (𝓕 (f i))`. -/
lemma tsupport_fourier_sum_subset {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsClosed S)
    (hf : ∀ i ∈ s, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ S) :
    tsupport (𝓕 ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
      EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ S := by
  refine closure_minimal ?_ hS
  intro ξ hξ
  simp only [Function.mem_support, ne_eq] at hξ
  have hsum : 𝓕 ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
      EuclideanSpace ℝ (Fin k) → ℂ) ξ =
      ∑ i ∈ s, 𝓕 (f i : EuclideanSpace ℝ (Fin k) → ℂ) ξ := by
    rw [← SchwartzMap.fourier_coe]
    change (SchwartzMap.fourierTransformCLM ℂ (∑ i ∈ s, f i)) ξ = _
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ (SchwartzMap.fourier_coe (f i)) ▸ rfl
  rw [hsum] at hξ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  exact hf i hi (subset_tsupport _ hne)

/-- Dilation upgrade: unit-tube (`lam = 1`) separated decoupling implies arbitrary `lam ≥ 1`
separated decoupling with loss `√(8 * lam + 2)`. -/
theorem hasSepDecoupling_of_unit {k : ℕ} {p lam h D : ℝ} (hp : 1 ≤ p) (hlam : 1 ≤ lam)
    (hh : 0 < h) (hD : 1 ≤ D)
    (hdec : 8 * lam * h ≤ 1 → HasSepDecoupling k 1 p (8 * lam * h) D) :
    HasSepDecoupling k lam p h (Real.sqrt (8 * lam + 2) * D) := by
  intro M t f ht hsep hsupp
  by_cases hbig : 8 * lam * h ≤ 1
  · let H : ℝ := 8 * lam * h
    have hH_pos : 0 < H := by positivity
    have hH2_pos : 0 < H / 2 := half_pos hH_pos
    let K : ℕ := Nat.floor (1 / (H / 2)) + 1
    let bin : Fin M → Fin K := fun m ↦
      ⟨Nat.floor (t m / (H / 2)), Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (ht m).2 hH2_pos.le))⟩
    let G : Fin K → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun j ↦ ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j), f m
    let Fpar : Fin 2 → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1), G j
    have hsum_eq : ∑ m : Fin M, f m = ∑ r : Fin 2, Fpar r := by
      have h1 : ∑ m : Fin M, f m = ∑ j : Fin K, G j := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f
      rw [h1]
      symm
      calc ∑ r : Fin 2, Fpar r
          = ∑ r : Fin 2, ∑ j ∈ Finset.univ.filter
              (fun j : Fin K ↦ (⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = r), G j := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp [Fin.ext_iff]
        _ = ∑ j : Fin K, G j := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) G
    have hpar_tri : eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (Real.sqrt 2) *
          (∑ r : Fin 2, eLpNorm (Fpar r) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← coe_finset_sum_schwartz, hsum_eq, coe_finset_sum_schwartz]
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
        eLpNorm_sum_le_sqrt_card Finset.univ Fpar hp
    have hpar_dec : ∀ r : Fin 2,
        eLpNorm (Fpar r) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal D *
            (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
              eLpNorm (G j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := fun r ↦ by
      let S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1)
      let e := S.equivFin
      let tS : Fin S.card → ℝ := fun idx ↦ ((e.symm idx).1.1 : ℝ) * (H / 2)
      let gS : Fin S.card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun idx ↦ G (e.symm idx).1
      have htS : ∀ idx, tS idx ∈ Set.Icc (0 : ℝ) 1 := fun idx ↦ by
        refine ⟨by positivity, ?_⟩
        have hlt : (e.symm idx).1.1 ≤ Nat.floor (1 / (H / 2)) :=
          Nat.lt_succ_iff.mp (e.symm idx).1.2
        have h1 : ((e.symm idx).1.1 : ℝ) ≤ 1 / (H / 2) :=
          le_trans (by exact_mod_cast hlt) (Nat.floor_le (by positivity))
        calc ((e.symm idx).1.1 : ℝ) * (H / 2)
            ≤ (1 / (H / 2)) * (H / 2) := mul_le_mul_of_nonneg_right h1 hH2_pos.le
          _ = 1 := one_div_mul_cancel hH2_pos.ne'
      have hsepS : ∀ i₁ i₂, i₁ ≠ i₂ → H ≤ |tS i₁ - tS i₂| := fun i₁ i₂ hne ↦ by
        have hjne : (e.symm i₁).1 ≠ (e.symm i₂).1 := fun h ↦
          hne (e.symm.injective (Subtype.ext h))
        have hval_ne : (e.symm i₁).1.1 ≠ (e.symm i₂).1.1 := fun h ↦ hjne (Fin.ext h)
        have hm₁ : (e.symm i₁).1.1 % 2 = r.1 := (Finset.mem_filter.mp (e.symm i₁).2).2
        have hm₂ : (e.symm i₂).1.1 % 2 = r.1 := (Finset.mem_filter.mp (e.symm i₂).2).2
        have hdiff : tS i₁ - tS i₂ =
            (((e.symm i₁).1.1 : ℝ) - ((e.symm i₂).1.1 : ℝ)) * (H / 2) := by
          dsimp [tS]; ring
        rw [hdiff, abs_mul, abs_of_pos hH2_pos]
        have h2 : (2 : ℝ) ≤ |((e.symm i₁).1.1 : ℝ) - ((e.symm i₂).1.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have : (e.symm i₁).1.1 + 2 ≤ (e.symm i₂).1.1 := by omega
            have h' : ((e.symm i₁).1.1 : ℝ) + 2 ≤ ((e.symm i₂).1.1 : ℝ) := by exact_mod_cast this
            rw [abs_of_neg (by linarith)]; linarith
          · have : (e.symm i₂).1.1 + 2 ≤ (e.symm i₁).1.1 := by omega
            have h' : ((e.symm i₂).1.1 : ℝ) + 2 ≤ ((e.symm i₁).1.1 : ℝ) := by exact_mod_cast this
            rw [abs_of_pos (by linarith)]; linarith
        nlinarith
      have hsuppS : ∀ idx, tsupport (𝓕 (gS idx : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k 1 H (tS idx) := fun idx ↦ by
        refine tsupport_fourier_sum_subset _ f (isClosed_momentFrenetBall k 1 H (tS idx)) ?_
        intro m hm
        have hbm : bin m = (e.symm idx).1 := (Finset.mem_filter.mp hm).2
        have hfl : Nat.floor (t m / (H / 2)) = (e.symm idx).1.1 := congrArg Fin.val hbm
        have hnn : 0 ≤ t m / (H / 2) := div_nonneg (ht m).1 hH2_pos.le
        have hlo : tS idx ≤ t m := by
          have := Nat.floor_le hnn
          rw [hfl, le_div_iff₀ hH2_pos] at this
          exact this
        have hhi : t m < tS idx + H / 2 := by
          have := Nat.lt_floor_add_one (t m / (H / 2))
          rw [hfl, div_lt_iff₀ hH2_pos] at this
          dsimp [tS]; linarith
        refine (hsupp m).trans (momentFrenetBall_subset_unit_coarse (by linarith) hh
          (by dsimp [H]; nlinarith) ?_ ?_)
        · rw [abs_le]; constructor <;> linarith
        · dsimp [H]; linarith
      have hres := hdec hbig S.card tS gS htS hsepS hsuppS
      have hsumL : ∑ idx : Fin S.card, gS idx = Fpar r := by
        dsimp [Fpar, gS]
        exact (Fintype.sum_equiv e.symm _ (fun x : S ↦ G x.1) (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort S G)
      have hsumR : ∑ idx : Fin S.card, eLpNorm (gS idx) (ENNReal.ofReal p) volume ^ 2 =
          ∑ j ∈ S, eLpNorm (G j) (ENNReal.ofReal p) volume ^ 2 := by
        dsimp [gS]
        exact (Fintype.sum_equiv e.symm _
          (fun x : S ↦ eLpNorm (G x.1) (ENNReal.ofReal p) volume ^ 2) (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort S (fun j ↦ eLpNorm (G j) (ENNReal.ofReal p) volume ^ 2))
      rw [← coe_finset_sum_schwartz, hsumL, hsumR] at hres
      exact hres
    have hbin_bd : ∀ j : Fin K,
        eLpNorm (G j) (ENNReal.ofReal p) volume ^ 2 ≤
          ENNReal.ofReal (4 * lam + 1) *
            ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
              eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := fun j ↦ by
      let B : Finset (Fin M) := Finset.univ.filter (fun m ↦ bin m = j)
      have h1 : eLpNorm (G j) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (Real.sqrt (B.card : ℝ)) *
            (∑ m ∈ B, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
        dsimp [G]; rw [coe_finset_sum_schwartz]
        exact eLpNorm_sum_le_sqrt_card B f hp
      have hsq := pow_le_pow_left' h1 2
      rw [mul_pow,
        ← ENNReal.rpow_natCast ((∑ m ∈ B, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) ^
          (1 / 2 : ℝ)) 2,
        ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_right ?_ bot_le)
      rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      let eB := B.equivFin
      have htB : ∀ idx : Fin B.card, t (eB.symm idx).1 ∈
          Set.Icc ((j.1 : ℝ) * (H / 2)) (((j.1 : ℝ) + 1) * (H / 2)) := fun idx ↦ by
        have hbm : bin (eB.symm idx).1 = j := (Finset.mem_filter.mp (eB.symm idx).2).2
        have hfl : Nat.floor (t (eB.symm idx).1 / (H / 2)) = j.1 := congrArg Fin.val hbm
        have hnn : 0 ≤ t (eB.symm idx).1 / (H / 2) := div_nonneg (ht _).1 hH2_pos.le
        refine ⟨?_, ?_⟩
        · have := Nat.floor_le hnn; rw [hfl, le_div_iff₀ hH2_pos] at this; exact this
        · have := Nat.lt_floor_add_one (t (eB.symm idx).1 / (H / 2))
          rw [hfl, div_lt_iff₀ hH2_pos] at this; exact this.le
      have hsepB : ∀ i₁ i₂ : Fin B.card, i₁ ≠ i₂ → h ≤ |t (eB.symm i₁).1 - t (eB.symm i₂).1| :=
        fun i₁ i₂ hne ↦ hsep _ _ fun hEq ↦ hne (eB.symm.injective (Subtype.ext hEq))
      have hcardB := card_le_of_sep_real (a := (j.1 : ℝ) * (H / 2))
        (b := ((j.1 : ℝ) + 1) * (H / 2)) (by nlinarith) hh htB hsepB
      have hlen : (((j.1 : ℝ) + 1) * (H / 2) - (j.1 : ℝ) * (H / 2)) / h = 4 * lam := by
        dsimp [H]; field_simp [hh.ne']; ring
      linarith
    have hsum_par : ∑ r : Fin 2, eLpNorm (Fpar r) (ENNReal.ofReal p) volume ^ 2 ≤
        ENNReal.ofReal (D ^ 2 * (4 * lam + 1)) *
          ∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := by
      have hstep : ∀ r : Fin 2, eLpNorm (Fpar r) (ENNReal.ofReal p) volume ^ 2 ≤
          ENNReal.ofReal D ^ 2 * (ENNReal.ofReal (4 * lam + 1) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
              ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
                eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) := fun r ↦ by
        have hsq := pow_le_pow_left' (hpar_dec r) 2
        rw [mul_pow,
          ← ENNReal.rpow_natCast ((∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
            eLpNorm (G j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) 2,
          ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at hsq
        refine hsq.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hbin_bd j
      calc ∑ r : Fin 2, eLpNorm (Fpar r) (ENNReal.ofReal p) volume ^ 2
          ≤ ∑ r : Fin 2, ENNReal.ofReal D ^ 2 * (ENNReal.ofReal (4 * lam + 1) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
                ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
                  eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ hstep r
        _ = ENNReal.ofReal D ^ 2 * ENNReal.ofReal (4 * lam + 1) *
              ∑ r : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
                ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
                  eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ = ENNReal.ofReal (D ^ 2 * (4 * lam + 1)) *
              ∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := by
            congr 1
            · rw [sq, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
                sq]
            · calc ∑ r : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1),
                      ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
                        eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2
                  = ∑ j : Fin K, ∑ m ∈ Finset.univ.filter (fun m ↦ bin m = j),
                      eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := by
                    have hmod : ∀ r : Fin 2,
                        Finset.univ.filter (fun j : Fin K ↦ j.1 % 2 = r.1) =
                          Finset.univ.filter (fun j : Fin K ↦
                            (⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = r) := fun r ↦ by
                      ext j; simp [Fin.ext_iff]
                    simp_rw [hmod]
                    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
                _ = ∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 :=
                    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    refine hpar_tri.trans ?_
    have hrpow := ENNReal.rpow_le_rpow hsum_par (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hrpow
    refine (mul_le_mul_of_nonneg_left hrpow bot_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 2
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq (by linarith),
      ← mul_assoc, mul_right_comm (Real.sqrt 2) D, ← Real.sqrt_mul (by norm_num)]
    ring_nf
  · push Not at hbig
    refine (eLpNorm_sum_le_sqrt_card Finset.univ f hp).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hM : (M : ℝ) ≤ (1 - 0) / h + 1 := card_le_of_sep_real zero_le_one hh ht hsep
    have hinv : 1 / h < 8 * lam := (div_lt_iff₀ hh).mpr (by linarith)
    rw [sub_zero] at hM
    have hsqrt : Real.sqrt (M : ℝ) ≤ Real.sqrt (8 * lam + 2) :=
      Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (8 * lam + 2)]

/-- Specialization of `HasSepDecoupling` to the canonical partition `momentIntervalPartition`. -/
theorem hasSepDecoupling_to_momentIntervalPartition {k : ℕ} {lam p δ D : ℝ}
    (hδ : 0 < δ) (hdec : HasSepDecoupling k lam p (δ ^ (1 / (k : ℝ))) D)
    (fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hsupp : ∀ I ∈ momentIntervalPartition k δ,
      tsupport (𝓕 (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k lam δ I) :
    eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ I ∈ momentIntervalPartition k δ,
          eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  let h : ℝ := δ ^ (1 / (k : ℝ))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hδ _
  let K : ℕ := Nat.floor (δ ^ (-(1 / (k : ℝ))))
  have hinj : Function.Injective (momentInterval k δ) := fun m₁ m₂ hEq ↦ by
    have hinf := congrArg sInf hEq
    rw [momentInterval_def, momentInterval_def, csInf_Icc (by nlinarith),
      csInf_Icc (by nlinarith)] at hinf
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hh_pos.ne' hinf))
  have hpart : momentIntervalPartition k δ = Finset.univ.image (momentInterval k δ) := by
    ext I; simp [mem_momentIntervalPartition_iff]
  let t : Fin K → ℝ := fun m ↦ ((m : ℝ) + 1 / 2) * h
  let f : Fin K → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ fTube (momentInterval k δ m)
  have ht : ∀ m : Fin K, t m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    refine ⟨by positivity, ?_⟩
    have hm1 : ((m.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast m.2
    have hK_le : (K : ℝ) ≤ δ ^ (-(1 / (k : ℝ))) := Nat.floor_le (by positivity)
    have hmul : δ ^ (-(1 / (k : ℝ))) * h = 1 := by
      dsimp [h]; rw [Real.rpow_neg hδ.le, inv_mul_cancel₀ hh_pos.ne']
    push_cast at hm1
    calc t m = ((m : ℝ) + 1 / 2) * h := rfl
      _ ≤ ((m : ℝ) + 1) * h := by nlinarith
      _ ≤ δ ^ (-(1 / (k : ℝ))) * h := mul_le_mul_of_nonneg_right (hm1.trans hK_le) hh_pos.le
      _ = 1 := hmul
  have hsep : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → h ≤ |t m₁ - t m₂| := fun m₁ m₂ hne ↦ by
    have hval : m₁.1 ≠ m₂.1 := fun hEq ↦ hne (Fin.ext hEq)
    have hdiff : t m₁ - t m₂ = ((m₁.1 : ℝ) - (m₂.1 : ℝ)) * h := by dsimp [t]; ring
    rw [hdiff, abs_mul, abs_of_pos hh_pos]
    have h1 : (1 : ℝ) ≤ |(m₁.1 : ℝ) - (m₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  have hsupp_f : ∀ m : Fin K, tsupport (𝓕 (f m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k lam h (t m) := fun m ↦ by
    have hm := hsupp (momentInterval k δ m) (mem_momentIntervalPartition_iff.mpr ⟨m, rfl⟩)
    rw [momentTube_eq_momentFrenetBall hδ.le] at hm
    have hmid : (sInf (momentInterval k δ m) + sSup (momentInterval k δ m)) / 2 = t m := by
      rw [momentInterval_def, csInf_Icc (by nlinarith), csSup_Icc (by nlinarith)]
      dsimp [t, h]; ring
    rwa [hmid] at hm
  have hres := hdec K t f ht hsep hsupp_f
  have hsumL : ∑ I ∈ momentIntervalPartition k δ, (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) =
      ∑ m : Fin K, (f m : EuclideanSpace ℝ (Fin k) → ℂ) := by
    rw [hpart, Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]
  have hsumR : ∑ I ∈ momentIntervalPartition k δ, eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2 =
      ∑ m : Fin K, eLpNorm (f m) (ENNReal.ofReal p) volume ^ 2 := by
    rw [hpart, Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]
  rwa [hsumL, hsumR]

/-- Base case `k = 1, p = 2`: Plancherel on `h`-separated unit Frenet balls in `ℝ¹` yields
separated-center decoupling with universal constant `√3`. -/
theorem hasSepDecoupling_k1_l2 {h : ℝ} (hh : 0 < h) :
    HasSepDecoupling 1 1 2 h (Real.sqrt 3) := by
  intro M t f _ hsep hsupp
  have hcoord : ∀ m (ξ : EuclideanSpace ℝ (Fin 1)),
      ξ ∈ momentFrenetBall 1 1 h (t m) → |ξ 0 - t m| ≤ h := fun m ξ hξ ↦ by
    rcases (mem_momentFrenetBall_iff).mp hξ with ⟨c, hc, rfl⟩
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hcurve : EuclideanSpace.momentCurve 1 = fun s : ℝ ↦ s • e0 := by
      ext s i
      fin_cases i
      simp [EuclideanSpace.momentCurve_apply, e0]
    have h1 : iteratedDeriv 1 (EuclideanSpace.momentCurve 1) (t m) = e0 := by
      rw [iteratedDeriv_one, hcurve]
      have hhas : HasDerivAt (fun s : ℝ ↦ s • e0) ((1 : ℝ) • e0) (t m) :=
        (hasDerivAt_id (t m)).smul_const e0
      rw [hhas.deriv, one_smul]
    have hpt : (EuclideanSpace.momentCurve 1 (t m) +
        ∑ j : Fin 1, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve 1) (t m)) 0 =
        t m + c 0 := by
      simp [EuclideanSpace.momentCurve_apply, h1, e0]
    rw [hpt, add_sub_cancel_left]
    have hc0 := hc 0
    simpa only [Fin.val_zero, zero_add, pow_one, one_mul] using hc0
  have hsq_eq : ∀ g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      (eLpNorm g (ENNReal.ofReal 2) volume) ^ 2 = ENNReal.ofReal (∫ ξ, ‖𝓕 g ξ‖ ^ 2) := fun g ↦ by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      g.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    rw [← (SchwartzMap.integral_norm_sq_fourier g).symm]
    have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) volume := ((g.memLp 2 volume).norm).integrable_sq
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
      _ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2 ≤ 3 * ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 := fun ξ ↦ by
    have hsumF : 𝓕 (∑ m : Fin M, f m) ξ = ∑ m : Fin M, 𝓕 (f m) ξ := by
      change (SchwartzMap.fourierTransformCLM ℂ (∑ m : Fin M, f m)) ξ = _
      rw [map_sum, sum_apply]; rfl
    rw [hsumF]
    let S : Finset (Fin M) := Finset.univ.filter (fun m ↦ 𝓕 (f m) ξ ≠ 0)
    have hsumS : ∑ m : Fin M, 𝓕 (f m) ξ = ∑ m ∈ S, 𝓕 (f m) ξ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hm
    rw [hsumS]
    have h1 := norm_sum_le S (fun m ↦ 𝓕 (f m) ξ)
    have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m ↦ ‖𝓕 (f m) ξ‖)
    have hcs : ‖∑ m ∈ S, 𝓕 (f m) ξ‖ ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖𝓕 (f m) ξ‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hcard : S.card ≤ 3 := by
      let eS := S.equivFin
      have htS : ∀ idx : Fin S.card, t (eS.symm idx).1 ∈ Set.Icc (ξ 0 - h) (ξ 0 + h) :=
        fun idx ↦ by
          have hne : 𝓕 (f (eS.symm idx).1) ξ ≠ 0 := (Finset.mem_filter.mp (eS.symm idx).2).2
          have hmem : ξ ∈ momentFrenetBall 1 1 h (t (eS.symm idx).1) :=
            hsupp _ (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe]))
          have habs := hcoord _ ξ hmem
          rw [abs_le] at habs
          exact ⟨by linarith, by linarith⟩
      have hsepS : ∀ i₁ i₂ : Fin S.card, i₁ ≠ i₂ → h ≤ |t (eS.symm i₁).1 - t (eS.symm i₂).1| :=
        fun i₁ i₂ hne ↦ hsep _ _ fun hEq ↦ hne (eS.symm.injective (Subtype.ext hEq))
      have hc := card_le_of_sep (a := ξ 0 - h) (b := ξ 0 + h) hh htS hsepS
      have hdiv : (ξ 0 + h - (ξ 0 - h)) / h = 2 := by field_simp [hh.ne']; ring
      rw [hdiv] at hc
      simpa only [Nat.floor_ofNat] using hc
    have hsub : ∑ m ∈ S, ‖𝓕 (f m) ξ‖ ^ 2 ≤ ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ sq_nonneg _)
    have hcardR : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    nlinarith [Finset.sum_nonneg (s := S) (fun m _ ↦ sq_nonneg ‖𝓕 (f m) ξ‖)]
  have hint_lhs : Integrable (fun ξ ↦ ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2) volume :=
    (((𝓕 (∑ m : Fin M, f m)).memLp 2 volume).norm).integrable_sq
  have hint_each : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ξ ↦ ‖𝓕 (f m) ξ‖ ^ 2) volume :=
    fun m _ ↦ (((𝓕 (f m)).memLp 2 volume).norm).integrable_sq
  have hint_rhs : Integrable (fun ξ ↦ 3 * ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ hint_each).const_mul 3
  have hint_le : ∫ ξ, ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2 ≤
      3 * ∑ m : Fin M, ∫ ξ, ‖𝓕 (f m) ξ‖ ^ 2 := by
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ hint_each]
  have hsq_goal : eLpNorm (∑ m : Fin M, f m) (ENNReal.ofReal 2) volume ^ 2 ≤
      ENNReal.ofReal 3 * ∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal 2) volume ^ 2 := by
    rw [← coe_finset_sum_schwartz, hsq_eq]
    simp_rw [hsq_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hrpow := ENNReal.rpow_le_rpow hsq_goal (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast (eLpNorm _ _ _) 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
    ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

/-- Positivity of `‖momentFrenetKernel k hh t₀ 0‖`, via the strictly positive integral of the
nonnegative smooth product bump `schwartzProdBump k`. -/
private lemma norm_momentFrenetKernel_zero_pos (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    0 < ‖momentFrenetKernel k hh t₀ 0‖ := by
  let L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne')
  have hdet_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0
    have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr hdet_ne
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ ↦ ∏ j : Fin k, momentUnitBump1D (ξ j)
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Finset.prod_nonneg fun _ _ ↦ momentUnitBump1D.nonneg
  have hg_coe : ∀ ξ, schwartzProdBump k ξ = (g ξ : ℂ) := fun ξ ↦ by
    rw [schwartzProdBump_apply, Complex.ofReal_prod]
  have hnorm : (fun ξ ↦ ‖(schwartzProdBump k : EuclideanSpace ℝ (Fin k) → ℂ) ξ‖) = g := by
    ext ξ
    rw [hg_coe, Complex.norm_real, Real.norm_of_nonneg (hg_nn ξ)]
  have hg_cont : Continuous g := hnorm ▸ (schwartzProdBump k).continuous.norm
  have hg_int : Integrable g volume := hnorm ▸ (schwartzProdBump k).integrable.norm
  have hg_pos : 0 < ∫ ξ, g ξ := by
    rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
    refine (isOpen_ne_fun hg_cont continuous_const).measure_pos volume ⟨0, ?_⟩
    simp [g, momentUnitBump1D_eq_one]
  have hunit0 : schwartzUnitKernel k 0 = ((∫ ξ, g ξ : ℝ) : ℂ) := by
    have hunit_eq : schwartzUnitKernel k = 𝓕⁻ (schwartzProdBump k) := by
      rw [← fourier_schwartzUnitKernel k, SchwartzMap.instFourierPair.fourierInv_fourier_eq]
    rw [hunit_eq, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin k),
        Complex.exp ((2 * Real.pi * inner ℝ ξ 0 : ℝ) * Complex.I) • schwartzProdBump k ξ =
          (g ξ : ℂ) := fun ξ ↦ by
      simp [hg_coe]
    simp_rw [hpt]
    exact integral_ofReal
  have hnorm_unit : 0 < ‖schwartzUnitKernel k 0‖ := by
    rw [hunit0, Complex.norm_real, Real.norm_of_nonneg hg_pos.le]
    exact hg_pos
  rw [momentFrenetKernel_def, norm_schwartzAffineFreq_apply, map_zero]
  exact mul_pos hdet_pos hnorm_unit

/-- **Non-tautology witness for `HasSepDecoupling`**: for every dimension `k`, dilation `0 < lam`,
exponent `0 < p`, scale `0 < h`, and sub-unit constant `D < 1`, separated-center decoupling fails
(witnessed by a single `momentFrenetKernel` packet centered at `0`). -/
theorem not_hasSepDecoupling_lt_one {k : ℕ} {lam p h D : ℝ}
    (hlam : 0 < lam) (hp : 0 < p) (hh : 0 < h) (hD : D < 1) :
    ¬ HasSepDecoupling k lam p h D := by
  intro hdec
  let δ : ℝ := min 1 lam * h / 2
  have hδ : 0 < δ := div_pos (mul_pos (lt_min zero_lt_one hlam) hh) two_pos
  let f : Fin 1 → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun _ ↦ momentFrenetKernel k hδ 0
  have hsupp : ∀ m : Fin 1, tsupport (𝓕 (f m : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k lam h 0 := fun _ ↦ by
    refine (tsupport_fourier_momentFrenetKernel_subset k hδ 0).trans fun ξ hξ ↦ ?_
    rcases mem_momentFrenetBall_iff.mp hξ with ⟨c, hc, rfl⟩
    refine mem_momentFrenetBall_iff.mpr ⟨c, fun j ↦ ?_, rfl⟩
    have hmin_nn : 0 ≤ min 1 lam := le_min zero_le_one hlam.le
    have hmin_pow : (min 1 lam) ^ (j.1 + 1) ≤ lam :=
      (pow_le_of_le_one hmin_nn (min_le_left 1 lam) (Nat.succ_ne_zero j.1)).trans
        (min_le_right 1 lam)
    have h2pow : (2 : ℝ) * (h / 2) ^ (j.1 + 1) ≤ h ^ (j.1 + 1) := by
      rw [div_pow, pow_succ' (2 : ℝ), mul_div_assoc',
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_self (pow_nonneg hh.le _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hδ_pow : 2 * δ ^ (j.1 + 1) = (min 1 lam) ^ (j.1 + 1) * (2 * (h / 2) ^ (j.1 + 1)) := by
      dsimp only [δ]; rw [mul_div_assoc, mul_pow]; ring
    calc |c j| ≤ 2 * δ ^ (j.1 + 1) := hc j
      _ = (min 1 lam) ^ (j.1 + 1) * (2 * (h / 2) ^ (j.1 + 1)) := hδ_pow
      _ ≤ lam * h ^ (j.1 + 1) := mul_le_mul hmin_pow h2pow (by positivity) hlam.le
  have hres := hdec 1 (fun _ ↦ 0) f (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun m₁ m₂ hne ↦ absurd (Subsingleton.elim m₁ m₂) hne) hsupp
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ← ENNReal.rpow_natCast (eLpNorm _ _ _) 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hres
  have hf_ne0 : eLpNorm (f 0 : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ≠ 0 := by
    intro h0
    have hzero : (f 0 : EuclideanSpace ℝ (Fin k) → ℂ) = 0 :=
      ((f 0).continuous.ae_eq_iff_eq volume continuous_const).mp
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp h0)
    have hpos := norm_momentFrenetKernel_zero_pos k hδ 0
    have hf0 : momentFrenetKernel k hδ 0 0 = 0 := congrFun hzero 0
    rw [hf0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hf_top : eLpNorm (f 0 : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    ((f 0).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    have hmul := mul_le_mul_of_nonneg_right hres
      (bot_le : (0 : ℝ≥0∞) ≤ (eLpNorm (f 0 : EuclideanSpace ℝ (Fin k) → ℂ)
        (ENNReal.ofReal p) volume)⁻¹)
    rwa [ENNReal.mul_inv_cancel hf_ne0 hf_top, mul_assoc,
      ENNReal.mul_inv_cancel hf_ne0 hf_top, mul_one] at hmul
  have hlt : ENNReal.ofReal D < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hD
  exact hlt.not_ge h1

end SepDecoupling

/-! ### Section 2: Critical-Exponent Bilinear Decoupling Functional -/

section BilinearFunctional

/-- Critical-exponent (`p = k(k + 1)`) bilinear decoupling bound at scale `h`, separation `ν`,
interval lengths `σ₁, σ₂`, exponent split `(c, p - c)`, and constant `M`. -/
def HasBilinearBound (k : ℕ) (h ν σ₁ σ₂ c M : ℝ) : Prop :=
  let p : ℝ := (k * (k + 1) : ℝ)
  ∀ (m₁ m₂ : ℕ) (a₁ b₁ a₂ b₂ : ℝ)
    (t₁ : Fin m₁ → ℝ) (t₂ : Fin m₂ → ℝ)
    (f₁ : Fin m₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (f₂ : Fin m₂ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)),
    0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → b₁ - a₁ ≤ σ₁ →
    0 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 1 → b₂ - a₂ ≤ σ₂ →
    (b₁ + ν ≤ a₂ ∨ b₂ + ν ≤ a₁) →
    (∀ i, t₁ i ∈ Set.Icc a₁ b₁) →
    (∀ i₁ i₂, i₁ ≠ i₂ → h ≤ |t₁ i₁ - t₁ i₂|) →
    (∀ i, tsupport (𝓕 (f₁ i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k 1 h (t₁ i)) →
    (∀ j, t₂ j ∈ Set.Icc a₂ b₂) →
    (∀ j₁ j₂, j₁ ≠ j₂ → h ≤ |t₂ j₁ - t₂ j₂|) →
    (∀ j, tsupport (𝓕 (f₂ j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k 1 h (t₂ j)) →
    (∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ c *
        ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c)) ^ (1 / p) ≤
      ENNReal.ofReal M *
        ((∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^ (c / p) *
        ((∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) ^
          ((p - c) / p)

/-- Characterization of `HasBilinearBound k h ν σ₁ σ₂ c M` by its defining critical-exponent
bilinear inequality over all `ν`-separated pairs of `h`-separated Schwartz families. -/
@[grind =]
lemma hasBilinearBound_iff {k : ℕ} {h ν σ₁ σ₂ c M : ℝ} :
    HasBilinearBound k h ν σ₁ σ₂ c M ↔
      ∀ (m₁ m₂ : ℕ) (a₁ b₁ a₂ b₂ : ℝ)
        (t₁ : Fin m₁ → ℝ) (t₂ : Fin m₂ → ℝ)
        (f₁ : Fin m₁ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
        (f₂ : Fin m₂ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)),
        0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → b₁ - a₁ ≤ σ₁ →
        0 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 1 → b₂ - a₂ ≤ σ₂ →
        (b₁ + ν ≤ a₂ ∨ b₂ + ν ≤ a₁) →
        (∀ i, t₁ i ∈ Set.Icc a₁ b₁) →
        (∀ i₁ i₂, i₁ ≠ i₂ → h ≤ |t₁ i₁ - t₁ i₂|) →
        (∀ i, tsupport (𝓕 (f₁ i : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k 1 h (t₁ i)) →
        (∀ j, t₂ j ∈ Set.Icc a₂ b₂) →
        (∀ j₁ j₂, j₁ ≠ j₂ → h ≤ |t₂ j₁ - t₂ j₂|) →
        (∀ j, tsupport (𝓕 (f₂ j : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
          momentFrenetBall k 1 h (t₂ j)) →
        (∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ c *
            ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ ((k * (k + 1) : ℝ) - c)) ^ (1 / (k * (k + 1) : ℝ)) ≤
          ENNReal.ofReal M *
            ((∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^
              (1 / 2 : ℝ)) ^ (c / (k * (k + 1) : ℝ)) *
            ((∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^
              (1 / 2 : ℝ)) ^ (((k * (k + 1) : ℝ) - c) / (k * (k + 1) : ℝ)) :=
  Iff.rfl

/-- Monotonicity of `HasBilinearBound` in `ν`, `σ₁`, `σ₂`, and `M`. -/
lemma hasBilinearBound_mono {k : ℕ} {h ν₁ ν₂ σ₁ σ₁' σ₂ σ₂' c M₁ M₂ : ℝ}
    (hν : ν₁ ≤ ν₂) (hσ₁ : σ₁' ≤ σ₁) (hσ₂ : σ₂' ≤ σ₂) (hM : M₁ ≤ M₂)
    (hb : HasBilinearBound k h ν₁ σ₁ σ₂ c M₁) :
    HasBilinearBound k h ν₂ σ₁' σ₂' c M₂ := by
  intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  have hsep' : b₁ + ν₁ ≤ a₂ ∨ b₂ + ν₁ ≤ a₁ :=
    hsep.imp (fun h' ↦ by linarith) (fun h' ↦ by linarith)
  have hres := hb m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ (hlen₁.trans hσ₁)
    ha₂ hab₂ hb₂ (hlen₂.trans hσ₂) hsep' ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  refine hres.trans ?_
  gcongr

/-- Symmetry of `HasBilinearBound`: swapping the two families swaps `(σ₁, c)` and `(σ₂, p - c)`. -/
lemma hasBilinearBound_symm {k : ℕ} {h ν σ₁ σ₂ c M : ℝ}
    (hb : HasBilinearBound k h ν σ₁ σ₂ c M) :
    HasBilinearBound k h ν σ₂ σ₁ ((k * (k + 1) : ℝ) - c) M := by
  intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  have hres := hb m₂ m₁ a₂ b₂ a₁ b₁ t₂ t₁ f₂ f₁ ha₂ hab₂ hb₂ hlen₂ ha₁ hab₁ hb₁ hlen₁
    hsep.symm ht₂ hs₂ hf₂ ht₁ hs₁ hf₁
  have hpc : (k * (k + 1) : ℝ) - ((k * (k + 1) : ℝ) - c) = c := by ring
  have hlint : ∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ ((k * (k + 1) : ℝ) - c) *
      ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ ((k * (k + 1) : ℝ) - ((k * (k + 1) : ℝ) - c)) =
      ∫⁻ x, ‖(∑ i : Fin m₂, f₂ i) x‖ₑ ^ c *
        ‖(∑ j : Fin m₁, f₁ j) x‖ₑ ^ ((k * (k + 1) : ℝ) - c) := by
    refine lintegral_congr fun x ↦ ?_
    rw [hpc, mul_comm]
  rw [hlint, hpc]
  refine hres.trans_eq ?_
  ring

private lemma ennreal_rpow_convex_split {a : ℝ≥0∞} (ha : a ≠ ⊤) {c₁ c₂ θ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    a ^ ((1 - θ) * c₁ + θ * c₂) = (a ^ c₁) ^ (1 - θ) * (a ^ c₂) ^ θ := by
  by_cases ha0 : a = 0
  · subst ha0
    rcases hc₁.eq_or_lt with rfl | hc₁_pos <;> rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · simp
    · have hc : 0 < (1 - θ) * 0 + θ * c₂ := by nlinarith
      rw [ENNReal.zero_rpow_of_pos hc, ENNReal.rpow_zero, ENNReal.one_rpow, one_mul,
        ENNReal.zero_rpow_of_pos hc₂_pos, ENNReal.zero_rpow_of_pos hθ₀]
    · have hc : 0 < (1 - θ) * c₁ + θ * 0 := by nlinarith
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
      rw [ENNReal.zero_rpow_of_pos hc, ENNReal.rpow_zero, ENNReal.one_rpow, mul_one,
        ENNReal.zero_rpow_of_pos hc₁_pos, ENNReal.zero_rpow_of_pos h1θ]
    · have hc : 0 < (1 - θ) * c₁ + θ * c₂ := by nlinarith
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
      rw [ENNReal.zero_rpow_of_pos hc, ENNReal.zero_rpow_of_pos hc₁_pos,
        ENNReal.zero_rpow_of_pos hc₂_pos, ENNReal.zero_rpow_of_pos h1θ,
        ENNReal.zero_rpow_of_pos hθ₀, mul_zero]
  · rw [ENNReal.rpow_add _ _ ha0 ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm c₁, mul_comm c₂]

/-- Hölder convexity of `HasBilinearBound` in the exponent `c`. -/
theorem hasBilinearBound_holder {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₂ c₁ c₂ θ M₁ M₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁p : c₁ ≤ (k * (k + 1) : ℝ))
    (hc₂ : 0 ≤ c₂) (hc₂p : c₂ ≤ (k * (k + 1) : ℝ))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : HasBilinearBound k h ν σ₁ σ₂ c₁ M₁)
    (h₂ : HasBilinearBound k h ν σ₁ σ₂ c₂ M₂) :
    HasBilinearBound k h ν σ₁ σ₂ ((1 - θ) * c₁ + θ * c₂) (M₁ ^ (1 - θ) * M₂ ^ θ) := by
  rcases hθ₀.eq_or_lt with rfl | hθ_pos
  · simpa only [sub_zero, one_mul, zero_mul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one]
      using h₁
  rcases hθ₁.eq_or_lt with rfl | hθ_lt
  · simpa only [sub_self, zero_mul, one_mul, zero_add, Real.rpow_zero, Real.rpow_one, one_mul]
      using h₂
  intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp [p]; positivity
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hpc : p - ((1 - θ) * c₁ + θ * c₂) = (1 - θ) * (p - c₁) + θ * (p - c₂) := by ring
  let F₁ : EuclideanSpace ℝ (Fin k) → ℂ := fun x ↦ (∑ i : Fin m₁, f₁ i) x
  let F₂ : EuclideanSpace ℝ (Fin k) → ℂ := fun x ↦ (∑ j : Fin m₂, f₂ j) x
  let A₁ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x ↦ ‖F₁ x‖ₑ ^ c₁ * ‖F₂ x‖ₑ ^ (p - c₁)
  let A₂ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x ↦ ‖F₁ x‖ₑ ^ c₂ * ‖F₂ x‖ₑ ^ (p - c₂)
  have hpt : ∀ x, ‖F₁ x‖ₑ ^ ((1 - θ) * c₁ + θ * c₂) * ‖F₂ x‖ₑ ^ (p - ((1 - θ) * c₁ + θ * c₂)) =
      A₁ x ^ (1 - θ) * A₂ x ^ θ := fun x ↦ by
    rw [hpc, ennreal_rpow_convex_split eNorm_ne_top hc₁ hc₂ hθ_pos hθ_lt,
      ennreal_rpow_convex_split eNorm_ne_top (sub_nonneg.mpr hc₁p) (sub_nonneg.mpr hc₂p)
        hθ_pos hθ_lt,
      ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le]
    ring
  have hA₁_meas : AEMeasurable A₁ volume :=
    ((((∑ i : Fin m₁, f₁ i).continuous.eNorm.aemeasurable).pow_const c₁).mul
      (((∑ j : Fin m₂, f₂ j).continuous.eNorm.aemeasurable).pow_const (p - c₁)))
  have hA₂_meas : AEMeasurable A₂ volume :=
    ((((∑ i : Fin m₁, f₁ i).continuous.eNorm.aemeasurable).pow_const c₂).mul
      (((∑ j : Fin m₂, f₂ j).continuous.eNorm.aemeasurable).pow_const (p - c₂)))
  have hconj : Real.HolderConjugate (1 - θ)⁻¹ θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ h1θ_pos).mpr (by linarith), ?_⟩
    rw [inv_inv, inv_inv]
    ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (hA₁_meas.pow_const (1 - θ)) (hA₂_meas.pow_const θ)
  have hpow₁ : ∀ x, (A₁ x ^ (1 - θ)) ^ (1 - θ)⁻¹ = A₁ x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1θ_pos.ne', ENNReal.rpow_one]
  have hpow₂ : ∀ x, (A₂ x ^ θ) ^ θ⁻¹ = A₂ x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne', ENNReal.rpow_one]
  rw [lintegral_congr hpt]
  simp_rw [hpow₁, hpow₂, one_div, inv_inv] at hhold
  have hrpow := ENNReal.rpow_le_rpow hhold (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm (1 - θ) (1 / p), mul_comm θ (1 / p),
    ENNReal.rpow_mul, ENNReal.rpow_mul] at hrpow
  have hbd₁ := h₁ m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  have hbd₂ := h₂ m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
    ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
  refine hrpow.trans ?_
  have hmul_le := mul_le_mul' (ENNReal.rpow_le_rpow hbd₁ h1θ_pos.le)
    (ENNReal.rpow_le_rpow hbd₂ hθ_pos.le)
  refine hmul_le.trans_eq ?_
  set S₁ : ℝ≥0∞ := (∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  set S₂ : ℝ≥0∞ := (∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
  have hS₁_top : S₁ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    exact (ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.pow_lt_top (((f₁ i).memLp _ volume).eLpNorm_lt_top)).ne
  have hS₂_top : S₂ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    exact (ENNReal.sum_lt_top.mpr fun j _ ↦
      ENNReal.pow_lt_top (((f₂ j).memLp _ volume).eLpNorm_lt_top)).ne
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le]
  rw [ENNReal.ofReal_rpow_of_nonneg hM₁ h1θ_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hM₂ hθ_pos.le]
  have hS₁_eq : S₁ ^ (((1 - θ) * c₁ + θ * c₂) / p) =
      (S₁ ^ (c₁ / p)) ^ (1 - θ) * (S₁ ^ (c₂ / p)) ^ θ := by
    have hdiv : ((1 - θ) * c₁ + θ * c₂) / p = (1 - θ) * (c₁ / p) + θ * (c₂ / p) := by ring
    rw [hdiv]
    exact ennreal_rpow_convex_split hS₁_top (div_nonneg hc₁ hp_pos.le) (div_nonneg hc₂ hp_pos.le)
      hθ_pos hθ_lt
  have hS₂_eq : S₂ ^ ((p - ((1 - θ) * c₁ + θ * c₂)) / p) =
      (S₂ ^ ((p - c₁) / p)) ^ (1 - θ) * (S₂ ^ ((p - c₂) / p)) ^ θ := by
    have hdiv : (p - ((1 - θ) * c₁ + θ * c₂)) / p =
        (1 - θ) * ((p - c₁) / p) + θ * ((p - c₂) / p) := by ring
    rw [hdiv]
    exact ennreal_rpow_convex_split hS₂_top (div_nonneg (sub_nonneg.mpr hc₁p) hp_pos.le)
      (div_nonneg (sub_nonneg.mpr hc₂p) hp_pos.le) hθ_pos hθ_lt
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM₁ _), hS₁_eq, hS₂_eq]
  ring

/-- `c = 0` bilinear bound directly from separated-center decoupling on `[0, 1]` rescaled to
`[a₂, b₂]`. -/
lemma hasBilinearBound_zero {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₂ α A : ℝ} (hh : 0 < h)
    (hdec : ∀ h' ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h' (A * h' ^ (-α))) :
    HasBilinearBound k h ν σ₁ σ₂ 0 (A * (max 1 (σ₂ / h)) ^ α) := by
  intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ _ _ _ _ _ _ _ hlen₂ _ _ _ _ ht₂ hs₂ hf₂
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp [p]; positivity
  let σ : ℝ := max h σ₂
  have hσ_ge : h ≤ σ := le_max_left h σ₂
  have hσ_pos : 0 < σ := hh.trans_le hσ_ge
  have h'mem : h / σ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hh hσ_pos, (div_le_one hσ_pos).mpr hσ_ge⟩
  have hres := hasSepDecoupling_subinterval_rescale hp_pos hh hσ_ge (hdec (h / σ) h'mem)
    (hlen₂.trans (le_max_right h σ₂)) ht₂ hs₂ hf₂
  have hpow_eq : (h / σ) ^ (-α) = (max 1 (σ₂ / h)) ^ α := by
    rw [Real.rpow_neg (div_nonneg hh.le hσ_pos.le), ← Real.inv_rpow (div_nonneg hh.le hσ_pos.le),
      inv_div]
    congr 1
    dsimp [σ]
    rcases le_total h σ₂ with hle | hle
    · rw [max_eq_right hle, max_eq_right ((one_le_div hh).mpr hle)]
    · rw [max_eq_left hle, div_self hh.ne', max_eq_left ((div_le_one hh).mpr hle)]
  rw [hpow_eq, ← coe_finset_sum_schwartz] at hres
  have hlhs : (∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ (0 : ℝ) *
      ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - 0)) ^ (1 / p) =
      eLpNorm (∑ j : Fin m₂, f₂ j : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
        (ENNReal.ofReal p) volume := by
    simp only [ENNReal.rpow_zero, one_mul, sub_zero]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top (∑ j : Fin m₂, f₂ j).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
  have hzero : (0 : ℝ) / p = 0 := zero_div p
  have hone : (p - 0) / p = 1 := by rw [sub_zero, div_self hp_pos.ne']
  dsimp only [p] at hzero hone hlhs ⊢
  rw [hlhs, hzero, hone, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
  exact hres

/-- Specialization of `hasBilinearBound_zero` when `h ≤ σ₂`. -/
lemma hasBilinearBound_zero_of_le {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₂ α A : ℝ}
    (hh : 0 < h) (hσ₂ : h ≤ σ₂)
    (hdec : ∀ h' ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h' (A * h' ^ (-α))) :
    HasBilinearBound k h ν σ₁ σ₂ 0 (A * (σ₂ / h) ^ α) := by
  have h0 := hasBilinearBound_zero (ν := ν) (σ₁ := σ₁) (σ₂ := σ₂) hk hh hdec
  have hmax : max 1 (σ₂ / h) = σ₂ / h := max_eq_right ((one_le_div hh).mpr hσ₂)
  rwa [hmax] at h0

/-- Any separated-center decoupling bound at scale `h` yields the same bilinear bound for every
`c ∈ [0, p]` and `σ₁, σ₂ ≤ 1`. -/
lemma hasBilinearBound_of_decoupling {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₂ c D : ℝ}
    (hD : 0 ≤ D) (hc₀ : 0 ≤ c) (hcp : c ≤ (k * (k + 1) : ℝ))
    (hdec : HasSepDecoupling k 1 (k * (k + 1) : ℝ) h D) :
    HasBilinearBound k h ν σ₁ σ₂ c D := by
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp [p]; positivity
  have hzero_gen : ∀ τ₁ τ₂ : ℝ, HasBilinearBound k h ν τ₁ τ₂ 0 D := fun τ₁ τ₂ ↦ by
    intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ _ _ _ _ ha₂ _ hb₂ _ _ _ _ _ ht₂ hs₂ hf₂
    have ht₂' : ∀ j, t₂ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      ⟨ha₂.trans (ht₂ j).1, (ht₂ j).2.trans hb₂⟩
    have hres := hdec m₂ t₂ f₂ ht₂' hs₂ hf₂
    rw [← coe_finset_sum_schwartz] at hres
    have hlhs : (∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ (0 : ℝ) *
        ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - 0)) ^ (1 / p) =
        eLpNorm (∑ j : Fin m₂, f₂ j : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
          (ENNReal.ofReal p) volume := by
      simp only [ENNReal.rpow_zero, one_mul, sub_zero]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (∑ j : Fin m₂, f₂ j).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
    have hzero : (0 : ℝ) / p = 0 := zero_div p
    have hone : (p - 0) / p = 1 := by rw [sub_zero, div_self hp_pos.ne']
    dsimp only [p] at hzero hone hlhs ⊢
    rw [hlhs, hzero, hone, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
    exact hres
  have h0 : HasBilinearBound k h ν σ₁ σ₂ 0 D := hzero_gen σ₁ σ₂
  have hp_bd : HasBilinearBound k h ν σ₁ σ₂ p D := by
    simpa only [sub_zero] using hasBilinearBound_symm (hzero_gen σ₂ σ₁)
  have hθ₀ : 0 ≤ c / p := div_nonneg hc₀ hp_pos.le
  have hθ₁ : c / p ≤ 1 := (div_le_one hp_pos).mpr hcp
  have hres := hasBilinearBound_holder hk le_rfl hp_pos.le hp_pos.le le_rfl hθ₀ hθ₁ hD hD h0 hp_bd
  have hc_eq : (1 - c / p) * 0 + c / p * p = c := by field_simp [hp_pos.ne']; ring
  have hD_eq : D ^ (1 - c / p) * D ^ (c / p) = D := by
    rcases hD.eq_or_lt with rfl | hD_pos
    · rcases hθ₀.eq_or_lt with h0' | hpos'
      · have hc0 : c = 0 := (div_eq_zero_iff.mp h0'.symm).resolve_right hp_pos.ne'
        simp [hc0]
      · simp [Real.zero_rpow hpos'.ne']
    · rw [← Real.rpow_add hD_pos, sub_add_cancel, Real.rpow_one]
  rwa [hc_eq, hD_eq] at hres

/-- Pointwise `enorm` sum power inequality valid for ALL `q > 0`:
`‖∑ i ∈ s, a i‖ₑ ^ q ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, ‖a i‖ₑ ^ q`. -/
lemma enorm_sum_rpow_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) {q : ℝ} (hq : 0 < q) :
    ‖∑ i ∈ s, a i‖ₑ ^ q ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, ‖a i‖ₑ ^ q := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s (fun i ↦ ‖a i‖ₑ) hs
    have htri : ‖∑ i ∈ s, a i‖ₑ ≤ (s.card : ℝ≥0∞) * ‖a i₀‖ₑ := by
      calc ‖∑ i ∈ s, a i‖ₑ ≤ ∑ i ∈ s, ‖a i‖ₑ := eNorm_sum_le s a
        _ ≤ ∑ _i ∈ s, ‖a i₀‖ₑ := Finset.sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ≥0∞) * ‖a i₀‖ₑ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖∑ i ∈ s, a i‖ₑ ^ q
        ≤ ((s.card : ℝ≥0∞) * ‖a i₀‖ₑ) ^ q := ENNReal.rpow_le_rpow htri hq.le
      _ = (s.card : ℝ≥0∞) ^ q * ‖a i₀‖ₑ ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ (s.card : ℝ≥0∞) ^ q * ∑ i ∈ s, ‖a i‖ₑ ^ q :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i ↦ ‖a i‖ₑ ^ q) (fun _ _ ↦ bot_le) hi₀) bot_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [ENNReal.zero_rpow_of_pos hq]

/-- Block splitting on the first interval: enlarging `σ₁` to `σ₁'` multiplies the bilinear bound
by at most `(⌊σ₁' / σ₁⌋ + 1) ^ 2`. -/
theorem hasBilinearBound_split_left {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₁' σ₂ c M : ℝ}
    (hσ₁ : 0 < σ₁) (hc₀ : 0 ≤ c) (hcp : c ≤ (k * (k + 1) : ℝ)) (hM : 0 ≤ M)
    (hb : HasBilinearBound k h ν σ₁ σ₂ c M) :
    HasBilinearBound k h ν σ₁' σ₂ c (((Nat.floor (σ₁' / σ₁) + 1 : ℕ) : ℝ) ^ 2 * M) := by
  let L : ℕ := Nat.floor (σ₁' / σ₁) + 1
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos _
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [p]; nlinarith
  have hp_pos : 0 < p := by linarith
  rcases hc₀.eq_or_lt with rfl | hc_pos
  · intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ _ ha₂ hab₂ hb₂ hlen₂ hsep
      _ _ _ ht₂ hs₂ hf₂
    let a₁' : ℝ := if b₁ + ν ≤ a₂ then b₁ else a₁
    have ha₁'0 : 0 ≤ a₁' := by dsimp [a₁']; split_ifs <;> linarith
    have ha₁'1 : a₁' ≤ 1 := by dsimp [a₁']; split_ifs <;> linarith
    have hsep' : a₁' + ν ≤ a₂ ∨ b₂ + ν ≤ a₁' := by
      dsimp [a₁']
      split_ifs with h1
      · exact Or.inl h1
      · exact Or.inr (hsep.resolve_left h1)
    have hres := hb 0 m₂ a₁' a₁' a₂ b₂ Fin.elim0 t₂ Fin.elim0 f₂ ha₁'0 le_rfl ha₁'1
      (by linarith) ha₂ hab₂ hb₂ hlen₂ hsep'
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) ht₂ hs₂ hf₂
    simp only [ENNReal.rpow_zero, one_mul, zero_div, mul_one] at hres ⊢
    refine hres.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
    have hL2 : (1 : ℝ) ≤ ((Nat.floor (σ₁' / σ₁) + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  · intro m₁ m₂ a₁ b₁ a₂ b₂ t₁ t₂ f₁ f₂ ha₁ hab₁ hb₁ hlen₁ ha₂ hab₂ hb₂ hlen₂ hsep
      ht₁ hs₁ hf₁ ht₂ hs₂ hf₂
    let bin : Fin m₁ → Fin L := fun i ↦
      ⟨Nat.floor ((t₁ i - a₁) / σ₁), Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(ht₁ i).2]) hσ₁.le))⟩
    let B : Fin L → Finset (Fin m₁) := fun l ↦ Finset.univ.filter (fun i ↦ bin i = l)
    let G : Fin L → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun l ↦ ∑ i ∈ B l, f₁ i
    have hsumG : ∑ i : Fin m₁, f₁ i = ∑ l : Fin L, G l :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f₁).symm
    have hpt : ∀ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) ≤
        (L : ℝ≥0∞) ^ c * ∑ l : Fin L, ‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) :=
      fun x ↦ by
        rw [hsumG, sum_apply, Finset.mul_sum]
        have h1 := enorm_sum_rpow_le Finset.univ (fun l : Fin L ↦ G l x) hc_pos
        rw [Finset.card_univ, Fintype.card_fin] at h1
        calc ‖∑ l : Fin L, G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c)
            ≤ ((L : ℝ≥0∞) ^ c * ∑ l : Fin L, ‖G l x‖ₑ ^ c) *
                ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) :=
              mul_le_mul_of_nonneg_right h1 bot_le
          _ = ∑ l : Fin L, (L : ℝ≥0∞) ^ c *
                (‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c)) := by
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    set S₁ : ℝ≥0∞ := (∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
    set S₂ : ℝ≥0∞ := (∑ j : Fin m₂, eLpNorm (f₂ j) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
    have hblock : ∀ l : Fin L,
        ∫⁻ x, ‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) ≤
          ENNReal.ofReal M ^ p * S₁ ^ c * S₂ ^ (p - c) := fun l ↦ by
      by_cases hne : (B l).Nonempty
      · rcases hne with ⟨i₀, hi₀⟩
        have hbi₀ : Nat.floor ((t₁ i₀ - a₁) / σ₁) = l.1 :=
          congrArg Fin.val (Finset.mem_filter.mp hi₀).2
        let al : ℝ := a₁ + (l.1 : ℝ) * σ₁
        let bl : ℝ := min b₁ (a₁ + ((l.1 : ℝ) + 1) * σ₁)
        have hal_ge : a₁ ≤ al := by dsimp [al]; nlinarith [Nat.cast_nonneg (α := ℝ) l.1]
        have hal_le_ti : al ≤ t₁ i₀ := by
          have hnn : 0 ≤ (t₁ i₀ - a₁) / σ₁ := div_nonneg (sub_nonneg.mpr (ht₁ i₀).1) hσ₁.le
          have := Nat.floor_le hnn
          rw [hbi₀, le_div_iff₀ hσ₁] at this
          dsimp [al]; linarith
        have hal_le_bl : al ≤ bl := le_min (hal_le_ti.trans (ht₁ i₀).2) (by dsimp [al]; linarith)
        have hbl_le : bl ≤ b₁ := min_le_left _ _
        have hlen_l : bl - al ≤ σ₁ := by
          have := min_le_right b₁ (a₁ + ((l.1 : ℝ) + 1) * σ₁)
          dsimp [al, bl]; linarith
        have hsep_l : bl + ν ≤ a₂ ∨ b₂ + ν ≤ al :=
          hsep.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
        let eB := (B l).equivFin
        let tl : Fin (B l).card → ℝ := fun idx ↦ t₁ (eB.symm idx).1
        let fl : Fin (B l).card → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun idx ↦ f₁ (eB.symm idx).1
        have htl : ∀ idx, tl idx ∈ Set.Icc al bl := fun idx ↦ by
          have hb_idx : Nat.floor ((t₁ (eB.symm idx).1 - a₁) / σ₁) = l.1 :=
            congrArg Fin.val (Finset.mem_filter.mp (eB.symm idx).2).2
          have hnn : 0 ≤ (t₁ (eB.symm idx).1 - a₁) / σ₁ :=
            div_nonneg (sub_nonneg.mpr (ht₁ _).1) hσ₁.le
          refine ⟨?_, le_min (ht₁ _).2 ?_⟩
          · have := Nat.floor_le hnn; rw [hb_idx, le_div_iff₀ hσ₁] at this; dsimp [al, tl]; linarith
          · have := Nat.lt_floor_add_one ((t₁ (eB.symm idx).1 - a₁) / σ₁)
            rw [hb_idx, div_lt_iff₀ hσ₁] at this; dsimp [tl]; linarith
        have hsepl : ∀ i₁ i₂, i₁ ≠ i₂ → h ≤ |tl i₁ - tl i₂| := fun i₁ i₂ hne ↦
          hs₁ _ _ fun hEq ↦ hne (eB.symm.injective (Subtype.ext hEq))
        have hres := hb (B l).card m₂ al bl a₂ b₂ tl t₂ fl f₂ (ha₁.trans hal_ge) hal_le_bl
          (hbl_le.trans hb₁) hlen_l ha₂ hab₂ hb₂ hlen₂ hsep_l htl hsepl (fun idx ↦ hf₁ _)
          ht₂ hs₂ hf₂
        have hsum_fl : ∑ idx : Fin (B l).card, fl idx = G l :=
          (Fintype.sum_equiv eB.symm _ (fun x : B l ↦ f₁ x.1) (fun _ ↦ rfl)).trans
            (Finset.sum_coe_sort (B l) f₁)
        have hsum_n : ∑ idx : Fin (B l).card, eLpNorm (fl idx) (ENNReal.ofReal p) volume ^ 2 ≤
            ∑ i : Fin m₁, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 := by
          have hEq : ∑ idx : Fin (B l).card, eLpNorm (fl idx) (ENNReal.ofReal p) volume ^ 2 =
              ∑ i ∈ B l, eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2 :=
            (Fintype.sum_equiv eB.symm _
              (fun x : B l ↦ eLpNorm (f₁ x.1) (ENNReal.ofReal p) volume ^ 2)
              (fun _ ↦ rfl)).trans
              (Finset.sum_coe_sort (B l) (fun i ↦ eLpNorm (f₁ i) (ENNReal.ofReal p) volume ^ 2))
          rw [hEq]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [hsum_fl] at hres
        set Sl : ℝ≥0∞ :=
          (∑ idx : Fin (B l).card, eLpNorm (fl idx) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)
        have hSl_le : Sl ≤ S₁ := ENNReal.rpow_le_rpow hsum_n (by positivity)
        have hres' : (∫⁻ x, ‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c)) ^ (1 / p) ≤
            ENNReal.ofReal M * Sl ^ (c / p) * S₂ ^ ((p - c) / p) := hres
        have hpow := ENNReal.rpow_le_rpow hres' hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ← ENNReal.rpow_mul Sl, ← ENNReal.rpow_mul S₂,
          div_mul_cancel₀ c hp_pos.ne', div_mul_cancel₀ (p - c) hp_pos.ne'] at hpow
        exact hpow.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hSl_le hc_pos.le) bot_le) bot_le)
      · have hB0 : B l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hG0 : G l = 0 := by dsimp [G]; rw [hB0, Finset.sum_empty]
        simp [hG0, ENNReal.zero_rpow_of_pos hc_pos]
    have hint_le : ∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ c *
        ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) ≤
        (L : ℝ≥0∞) ^ (c + 1) * (ENNReal.ofReal M ^ p * S₁ ^ c * S₂ ^ (p - c)) := by
      calc ∫⁻ x, ‖(∑ i : Fin m₁, f₁ i) x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c)
          ≤ ∫⁻ x, (L : ℝ≥0∞) ^ c * ∑ l : Fin L,
              ‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) := lintegral_mono hpt
        _ = (L : ℝ≥0∞) ^ c * ∑ l : Fin L,
              ∫⁻ x, ‖G l x‖ₑ ^ c * ‖(∑ j : Fin m₂, f₂ j) x‖ₑ ^ (p - c) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hc_pos.le
              (ENNReal.natCast_ne_top L))]
            congr 1
            exact lintegral_finsetSum' Finset.univ fun l _ ↦
              (((G l).continuous.eNorm.aemeasurable).pow_const c).mul
                (((∑ j : Fin m₂, f₂ j).continuous.eNorm.aemeasurable).pow_const (p - c))
        _ ≤ (L : ℝ≥0∞) ^ c * ∑ _l : Fin L, (ENNReal.ofReal M ^ p * S₁ ^ c * S₂ ^ (p - c)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hblock l) bot_le
        _ = (L : ℝ≥0∞) ^ (c + 1) * (ENNReal.ofReal M ^ p * S₁ ^ c * S₂ ^ (p - c)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            congr 1
            rw [ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
              (ENNReal.natCast_ne_top L), ENNReal.rpow_one]
    have hrpow := ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / p)
    refine hrpow.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul (L : ℝ≥0∞), ← ENNReal.rpow_mul (ENNReal.ofReal M),
      ← ENNReal.rpow_mul S₁, ← ENNReal.rpow_mul S₂,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      mul_one_div, mul_one_div, mul_one_div, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ bot_le) bot_le
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    have hL_eq : (L : ℝ≥0∞) = ENNReal.ofReal (L : ℝ) := (ENNReal.ofReal_natCast L).symm
    rw [hL_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (c + 1) / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
    calc (L : ℝ) ^ ((c + 1) / p) ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge hexp
      _ = (L : ℝ) ^ 2 := Real.rpow_two (L : ℝ)

/-- Block splitting on both intervals simultaneously. -/
theorem hasBilinearBound_split_both {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₁' σ₂ σ₂' c M : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hc₀ : 0 ≤ c) (hcp : c ≤ (k * (k + 1) : ℝ)) (hM : 0 ≤ M)
    (hb : HasBilinearBound k h ν σ₁ σ₂ c M) :
    HasBilinearBound k h ν σ₁' σ₂' c
      (((Nat.floor (σ₁' / σ₁) + 1 : ℕ) : ℝ) ^ 2 *
        ((Nat.floor (σ₂' / σ₂) + 1 : ℕ) : ℝ) ^ 2 * M) := by
  have h1 := hasBilinearBound_split_left (σ₁' := σ₁') hk hσ₁ hc₀ hcp hM hb
  have h2 := hasBilinearBound_symm h1
  have h3 := hasBilinearBound_split_left (σ₁' := σ₂') hk hσ₂ (sub_nonneg.mpr hcp)
    (by linarith) (by positivity) h2
  have h4 := hasBilinearBound_symm h3
  have hpc : (k * (k + 1) : ℝ) - ((k * (k + 1) : ℝ) - c) = c := by ring
  rw [hpc] at h4
  refine hasBilinearBound_mono le_rfl le_rfl le_rfl (le_of_eq ?_) h4
  ring

/-- **Non-tautology witness for `HasBilinearBound`**: for `1 ≤ k`, `0 < h`, `ν ≤ 1`, `0 ≤ σ₁`,
`0 ≤ σ₂`, `0 ≤ c ≤ k(k + 1)`, and `M ≤ 0`, the critical bilinear bound fails (witnessed by
single-packet `momentFrenetKernel` families at separated centers `0` and `1`). -/
theorem not_hasBilinearBound_nonpos {k : ℕ} (hk : 1 ≤ k) {h ν σ₁ σ₂ c M : ℝ}
    (hh : 0 < h) (hν : ν ≤ 1) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hc₀ : 0 ≤ c) (hcp : c ≤ (k * (k + 1) : ℝ)) (hM : M ≤ 0) :
    ¬ HasBilinearBound k h ν σ₁ σ₂ c M := by
  intro hb
  let p : ℝ := (k * (k + 1) : ℝ)
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp [p]; positivity
  have hh2 : 0 < h / 2 := half_pos hh
  let f₁ : Fin 1 → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun _ ↦ momentFrenetKernel k hh2 0
  let f₂ : Fin 1 → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun _ ↦ momentFrenetKernel k hh2 1
  have hball_sub : ∀ t₀ : ℝ, momentFrenetBall k 2 (h / 2) t₀ ⊆ momentFrenetBall k 1 h t₀ := by
    intro t₀ ξ hξ
    rcases mem_momentFrenetBall_iff.mp hξ with ⟨a, ha, rfl⟩
    refine mem_momentFrenetBall_iff.mpr ⟨a, fun j ↦ ?_, rfl⟩
    have h2pow : (2 : ℝ) * (h / 2) ^ (j.1 + 1) ≤ h ^ (j.1 + 1) := by
      rw [div_pow, pow_succ' (2 : ℝ), mul_div_assoc',
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_self (pow_nonneg hh.le _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact (ha j).trans (by simpa only [one_mul] using h2pow)
  have hres := hb 1 1 0 0 1 1 (fun _ ↦ 0) (fun _ ↦ 1) f₁ f₂
    le_rfl le_rfl zero_le_one (by linarith)
    zero_le_one le_rfl le_rfl (by linarith)
    (Or.inl (by linarith))
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne)
    (fun _ ↦ (tsupport_fourier_momentFrenetKernel_subset k hh2 0).trans (hball_sub 0))
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne)
    (fun _ ↦ (tsupport_fourier_momentFrenetKernel_subset k hh2 1).trans (hball_sub 1))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ENNReal.ofReal_eq_zero.mpr hM, zero_mul, nonpos_iff_eq_zero] at hres
  have hpos₁ : 0 < ‖f₁ 0 0‖ := norm_momentFrenetKernel_zero_pos k hh2 0
  have hpos₂ : 0 < ‖f₂ 0 0‖ := norm_momentFrenetKernel_zero_pos k hh2 1
  let U : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | ‖f₁ 0 0‖ / 2 < ‖f₁ 0 x‖} ∩ {x | ‖f₂ 0 0‖ / 2 < ‖f₂ 0 x‖}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (f₁ 0).continuous.norm).inter
      (isOpen_lt continuous_const (f₂ 0).continuous.norm)
  have hU_ne : U.Nonempty := ⟨0, half_lt_self hpos₁, half_lt_self hpos₂⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  let δ₁ : ℝ≥0∞ := ENNReal.ofReal (‖f₁ 0 0‖ / 2)
  let δ₂ : ℝ≥0∞ := ENNReal.ofReal (‖f₂ 0 0‖ / 2)
  have hδ₁_pos : 0 < δ₁ := ENNReal.ofReal_pos.mpr (half_pos hpos₁)
  have hδ₂_pos : 0 < δ₂ := ENNReal.ofReal_pos.mpr (half_pos hpos₂)
  have hint_pos : 0 < ∫⁻ x, ‖f₁ 0 x‖ₑ ^ c * ‖f₂ 0 x‖ₑ ^ (p - c) := by
    have hconst_pos : 0 < δ₁ ^ c * δ₂ ^ (p - c) :=
      ENNReal.mul_pos (ENNReal.rpow_pos hδ₁_pos ENNReal.ofReal_ne_top).ne'
        (ENNReal.rpow_pos hδ₂_pos ENNReal.ofReal_ne_top).ne'
    have hle : δ₁ ^ c * δ₂ ^ (p - c) * volume U ≤
        ∫⁻ x, ‖f₁ 0 x‖ₑ ^ c * ‖f₂ 0 x‖ₑ ^ (p - c) := by
      calc δ₁ ^ c * δ₂ ^ (p - c) * volume U
          = ∫⁻ _x in U, δ₁ ^ c * δ₂ ^ (p - c) := (setLIntegral_const U _).symm
        _ ≤ ∫⁻ x in U, ‖f₁ 0 x‖ₑ ^ c * ‖f₂ 0 x‖ₑ ^ (p - c) := by
            refine setLIntegral_mono' hU_open.measurableSet fun x hx ↦ ?_
            have h1 : δ₁ ≤ ‖f₁ 0 x‖ₑ := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.1.le
            have h2 : δ₂ ≤ ‖f₂ 0 x‖ₑ := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.2.le
            exact mul_le_mul' (ENNReal.rpow_le_rpow h1 hc₀)
              (ENNReal.rpow_le_rpow h2 (sub_nonneg.mpr hcp))
        _ ≤ ∫⁻ x, ‖f₁ 0 x‖ₑ ^ c * ‖f₂ 0 x‖ₑ ^ (p - c) := setLIntegral_le_lintegral U _
    exact lt_of_lt_of_le (ENNReal.mul_pos hconst_pos.ne' hU_pos.ne') hle
  have hlhs_pos : 0 < (∫⁻ x, ‖f₁ 0 x‖ₑ ^ c * ‖f₂ 0 x‖ₑ ^ (p - c)) ^ (1 / p) :=
    ENNReal.rpow_pos_of_nonneg hint_pos (by positivity)
  exact hlhs_pos.ne' hres

end BilinearFunctional

end MeasureTheory
