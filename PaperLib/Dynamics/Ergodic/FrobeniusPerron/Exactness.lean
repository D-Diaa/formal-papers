module

public import PaperLib.Dynamics.Ergodic.FrobeniusPerron.HellyL1
public import PaperLib.Dynamics.Ergodic.FrobeniusPerron.Operator
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Asymptotic Stability and Exactness Criterion for Frobenius–Perron Operators

This module combines `PaperLib.MeasureTheory.frobeniusPerron` from
`PaperLib.Dynamics.Ergodic.FrobeniusPerron.Operator` with the unit-interval Helly–$L^1$ and
Lipschitz machinery from `PaperLib.Dynamics.Ergodic.FrobeniusPerron.HellyL1` to formalize:

1. **Antitone density lower bound near `0`**: any antitone probability density on `[0, 1]`
   bounded above by `M` on `(0, 1)` satisfies `1 / 2 ≤ f x` on `[0, 1 / (2 * M)]`.
2. **Asymptotic stability and exactness criterion**: under Lipschitz precompactness into
   differences of antitone functions on `[0, 1]` and uniform asymptotic positivity of
   `PaperLib.MeasureTheory.frobeniusPerron` iterates on open subintervals `(a, b) ⊆ (0, 1)` over
   a positive-measure set `E₀`, every $L^1$ probability density converges in $L^1$ to the
   invariant probability density `fStar`, yielding uniqueness of the invariant probability
   density and exactness of `(τ, fStar · lebesgueUnitIcc)`.
3. **Sub-antitone orbit reduction**: Lipschitz precompactness holds automatically whenever every
   bounded non-negative antitone function on `[0, 1]` has uniformly bounded antitone `L¹` iterates.

## Main results

- `PaperLib.AntitoneOn.half_le_on_Icc_zero`
- `PaperLib.AntitoneOn.exists_half_le_on_Icc_zero_of_eLpNorm_top_le`
- `PaperLib.MeasureTheory.tendsto_iterate_frobeniusPerron_of_interval_lower_bound`
- `PaperLib.MeasureTheory.tendsto_iterate_frobeniusPerron_of_interval_lower_bound_of_sub_antitoneOn`
- `PaperLib.MeasureTheory.eq_of_frobeniusPerron_eq_self_of_interval_lower_bound`
- `PaperLib.MeasureTheory.isFrobeniusPerronExact_of_interval_lower_bound`
- `PaperLib.MeasureTheory.exists_subseq_tendsto_sub_antitoneOn_of_antitone_orbit`
- `PaperLib.MeasureTheory.tendsto_iterate_frobeniusPerron_of_sub_antitone_orbit`
- `PaperLib.MeasureTheory.eq_of_frobeniusPerron_eq_self_of_sub_antitone_orbit`
- `PaperLib.MeasureTheory.isFrobeniusPerronExact_of_sub_antitone_orbit`

## References

- A. Lasota and J. A. Yorke, *Exact dynamical systems and the Frobenius-Perron operator*,
  Trans. Amer. Math. Soc. 273 (1982), no. 1, 375–384, DOI `10.1090/s0002-9947-1982-0664049-x`.
- A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical
  Sciences 97, Springer-Verlag, New York, 1994, DOI `10.1007/978-1-4612-4286-4`.
- A. Boyarsky and P. Góra, *Laws of Chaos*, Birkhäuser, Boston, MA, 1997,
  DOI `10.1007/978-1-4612-2024-4`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology
open _root_.MeasureTheory

namespace PaperLib

section AntitoneLowerBound

open PaperLib.MeasureTheory

namespace AntitoneOn

/-- **Antitone density lower bound on `[0, 1 / (2 * M)]`**: if `f : ℝ → ℝ` is antitone on
`Set.Icc (0 : ℝ) 1`, has `∫ x in Set.Icc (0 : ℝ) 1, f x = 1`, and satisfies `f x ≤ M` on
`Set.Ioo (0 : ℝ) 1`, then `0 < 1 / (2 * M) ≤ 1 / 2` and `1 / 2 ≤ f x` for every
`x ∈ Set.Icc (0 : ℝ) (1 / (2 * M))`. -/
theorem half_le_on_Icc_zero {f : ℝ → ℝ} {M : ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hint : ∫ x in Icc (0 : ℝ) 1, f x = 1)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, f x ≤ M) :
    0 < 1 / (2 * M) ∧ 1 / (2 * M) ≤ 1 / 2 ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / (2 * M)), 1 / 2 ≤ f x := by
  have hf_int : IntegrableOn f (Icc (0 : ℝ) 1) := hanti.integrableOn_isCompact isCompact_Icc
  have hIoo_int : ∫ x in Ioo (0 : ℝ) 1, f x = 1 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, hint]
  have h1_le_M : 1 ≤ M := by
    have hle := setIntegral_mono_on (hf_int.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun x hx ↦ hM x hx
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, smul_eq_mul, one_mul, hIoo_int] at hle
    exact hle
  let δ₀ : ℝ := 1 / (2 * M)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    dsimp [δ₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hδ₀_lt : δ₀ < 1 := hδ₀_le.trans_lt (by norm_num)
  have hδ₀_mem : δ₀ ∈ Icc (0 : ℝ) 1 := ⟨hδ₀_pos.le, hδ₀_lt.le⟩
  have hIoc_split : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) δ₀ ∪ Ioc δ₀ 1 :=
    (Ioc_union_Ioc_eq_Ioc hδ₀_pos.le hδ₀_lt.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) δ₀) (Ioc δ₀ 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have h_eq : (1 : ℝ) = (∫ x in Ioc (0 : ℝ) δ₀, f x) + (∫ x in Ioc δ₀ 1, f x) := by
    conv_lhs => rw [← hint, integral_Icc_eq_integral_Ioc, hIoc_split]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hf_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hδ₀_lt.le)))
      (hf_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ₀_pos.le)))
  have h_left : ∫ x in Ioc (0 : ℝ) δ₀, f x ≤ 1 / 2 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hle := setIntegral_mono_on
      (hf_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hδ₀_lt.le)))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
      fun x hx ↦ hM x ⟨hx.1, hx.2.trans hδ₀_lt⟩
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hδ₀_pos.le, smul_eq_mul] at hle
    have hmul : δ₀ * M = 1 / 2 := by
      dsimp [δ₀]
      field_simp [show M ≠ 0 by linarith]
    exact hle.trans_eq hmul
  have h_right : ∫ x in Ioc δ₀ 1, f x ≤ (1 - δ₀) * f δ₀ := by
    have hle := setIntegral_mono_on
      (hf_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ₀_pos.le)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun x hx ↦ hanti hδ₀_mem ⟨hδ₀_pos.le.trans hx.1.le, hx.2⟩ hx.1.le
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₀_lt.le), smul_eq_mul] at hle
    exact hle
  have h_prod : 1 / 2 ≤ (1 - δ₀) * f δ₀ := by linarith
  have hfδ₀_pos : 0 < f δ₀ := by
    by_contra hle
    have hneg : (1 - δ₀) * f δ₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hδ₀_lt.le) (not_lt.mp hle)
    linarith
  have hfδ₀_ge : 1 / 2 ≤ f δ₀ :=
    h_prod.trans (mul_le_of_le_one_left hfδ₀_pos.le (sub_le_self 1 hδ₀_pos.le))
  refine ⟨hδ₀_pos, hδ₀_le, fun x hx ↦ ?_⟩
  exact hfδ₀_ge.trans (hanti ⟨hx.1, hx.2.trans hδ₀_lt.le⟩ hδ₀_mem hx.2)

/-- **Antitone density lower bound near `0` from an $L^\infty$ bound**: if `f : ℝ → ℝ` is
antitone on `Set.Icc (0 : ℝ) 1`, has `∫ x in Set.Icc (0 : ℝ) 1, f x = 1`, and satisfies
`eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M` with `0 ≤ M`, then there exists `δ₀` with
`0 < δ₀ ≤ 1 / 2` such that `1 / 2 ≤ f x` for all `x ∈ Set.Icc (0 : ℝ) δ₀`. -/
theorem exists_half_le_on_Icc_zero_of_eLpNorm_top_le {f : ℝ → ℝ} {M : ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hint : ∫ x in Icc (0 : ℝ) 1, f x = 1)
    (hM : 0 ≤ M) (hnorm : eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ x ∈ Icc (0 : ℝ) δ₀, 1 / 2 ≤ f x := by
  have hpt := abs_le_of_eLpNorm_top_le hanti hM hnorm
  obtain ⟨hpos, hle, hlb⟩ :=
    half_le_on_Icc_zero hanti hint fun x hx ↦ (le_abs_self (f x)).trans (hpt x hx)
  exact ⟨1 / (2 * M), hpos, hle, hlb⟩

end AntitoneOn

end AntitoneLowerBound

namespace MeasureTheory

section ExactnessCriterion

private lemma integral_lebesgueUnitIcc (φ : ℝ → ℝ) :
    ∫ x, φ x ∂lebesgueUnitIcc = ∫ x in Icc (0 : ℝ) 1, φ x := by
  rw [lebesgueUnitIcc_def]

private lemma integrableOn_Icc_of_integrable_lebesgueUnitIcc {φ : ℝ → ℝ}
    (hφ : Integrable φ lebesgueUnitIcc) :
    IntegrableOn φ (Icc (0 : ℝ) 1) := by
  rw [IntegrableOn, ← lebesgueUnitIcc_def]
  exact hφ

private lemma frobeniusPerron_iterate_nonneg {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) :
    ∀ (n : ℕ) {f : Lp ℝ 1 lebesgueUnitIcc}, 0 ≤ f → 0 ≤ (frobeniusPerron τ hτ)^[n] f
  | 0, _, hf => hf
  | n + 1, _, hf => by
    rw [Function.iterate_succ_apply']
    exact frobeniusPerron_nonneg (frobeniusPerron_iterate_nonneg hτ n hf)

private lemma frobeniusPerron_iterate_mono {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc)
    (n : ℕ) {f g : Lp ℝ 1 lebesgueUnitIcc} (hfg : f ≤ g) :
    (frobeniusPerron τ hτ)^[n] f ≤ (frobeniusPerron τ hτ)^[n] g := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact frobeniusPerron_mono ih

private lemma frobeniusPerron_iterate_sub {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc)
    (n : ℕ) (f g : Lp ℝ 1 lebesgueUnitIcc) :
    (frobeniusPerron τ hτ)^[n] (f - g) =
      (frobeniusPerron τ hτ)^[n] f - (frobeniusPerron τ hτ)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

private lemma frobeniusPerron_iterate_smul {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc)
    (n : ℕ) (c : ℝ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    (frobeniusPerron τ hτ)^[n] (c • f) = c • (frobeniusPerron τ hτ)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma norm_frobeniusPerron_iterate_le {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc)
    (n : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ‖(frobeniusPerron τ hτ)^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_frobeniusPerron_le _).trans ih

private lemma integral_frobeniusPerron_iterate {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc)
    (n : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ∫ x, ((frobeniusPerron τ hτ)^[n] f : ℝ → ℝ) x ∂lebesgueUnitIcc =
      ∫ x, (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral_frobeniusPerron, ih]

private lemma frobeniusPerron_iterate_eq_self {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfix : frobeniusPerron τ hτ fStar = fStar) (n : ℕ) :
    (frobeniusPerron τ hτ)^[n] fStar = fStar := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]

private lemma continuous_frobeniusPerron_iterate {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (m : ℕ) :
    Continuous (fun x : Lp ℝ 1 lebesgueUnitIcc ↦ (frobeniusPerron τ hτ)^[m] x) :=
  (frobeniusPerron τ hτ).continuous.iterate m

private lemma norm_l1_eq_integral_abs (u : Lp ℝ 1 lebesgueUnitIcc) :
    ‖u‖ = ∫ x, |(u : ℝ → ℝ) x| ∂lebesgueUnitIcc := by
  rw [L1.norm_eq_integral_norm]
  simp_rw [Real.norm_eq_abs]

private lemma tendsto_integral_of_tendsto_Lp {F : ℕ → Lp ℝ 1 lebesgueUnitIcc}
    {H : Lp ℝ 1 lebesgueUnitIcc} (hF : Tendsto F atTop (𝓝 H)) :
    Tendsto (fun k ↦ ∫ x, (F k : ℝ → ℝ) x ∂lebesgueUnitIcc) atTop
      (𝓝 (∫ x, (H : ℝ → ℝ) x ∂lebesgueUnitIcc)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hF)
  rw [Real.norm_eq_abs, ← integral_sub (L1.integrable_coeFn (F k)) (L1.integrable_coeFn H)]
  calc
    |∫ x, ((F k : ℝ → ℝ) x - (H : ℝ → ℝ) x) ∂lebesgueUnitIcc|
        ≤ ∫ x, |(F k : ℝ → ℝ) x - (H : ℝ → ℝ) x| ∂lebesgueUnitIcc := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := lebesgueUnitIcc)
          (fun x ↦ (F k : ℝ → ℝ) x - (H : ℝ → ℝ) x)
    _ = ‖F k - H‖ := by
      rw [norm_l1_eq_integral_abs]
      refine integral_congr_ae ((Lp.coeFn_sub (F k) H).symm.mono fun x hx ↦ ?_)
      dsimp only
      rw [← hx, Pi.sub_apply]

private lemma smul_indicatorConstLp_Ioo_le {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ : Lp ℝ 1 lebesgueUnitIcc} (hφ0 : 0 ≤ φ)
    (hae_Ioo : ∀ᵐ x ∂(volume.restrict (Ioo a b)), c ≤ (φ : ℝ → ℝ) x) :
    c • indicatorConstLp 1 measurableSet_Ioo
        (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ) ≤ φ := by
  rw [← Lp.coeFn_le]
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.le hb.le)
  have hrest : lebesgueUnitIcc.restrict (Ioo a b) = volume.restrict (Ioo a b) := by
    rw [lebesgueUnitIcc_def, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  have hae_mem : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Ioo a b → c ≤ (φ : ℝ → ℝ) x :=
    (ae_restrict_iff' measurableSet_Ioo).mp (hrest ▸ hae_Ioo)
  filter_upwards [Lp.coeFn_smul c (indicatorConstLp 1 measurableSet_Ioo
      (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 1) (hs := measurableSet_Ioo)
      (hμs := measure_ne_top lebesgueUnitIcc (Ioo a b)) (c := (1 : ℝ)),
    (Lp.coeFn_nonneg φ).mpr hφ0, hae_mem] with x hsmul hind hnn hmem
  rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
  by_cases hx : x ∈ Ioo a b
  · simpa [hx] using hmem hx
  · simpa [hx] using hnn

private lemma norm_frobeniusPerron_iterate_sub_lt_of_interval_lower_bound {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x)
    {hDiff : Lp ℝ 1 lebesgueUnitIcc} {p₁ p₂ : ℝ → ℝ}
    (hp₁ : AntitoneOn p₁ (Icc (0 : ℝ) 1)) (hp₂ : AntitoneOn p₂ (Icc (0 : ℝ) 1))
    (hDiff_ae : (hDiff : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] p₁ - p₂)
    (hDiff_int : ∫ x, (hDiff : ℝ → ℝ) x ∂lebesgueUnitIcc = 0)
    (hDiff_pos : 0 < ‖hDiff‖) :
    ∃ m : ℕ, ‖(frobeniusPerron τ hτ)^[m] hDiff‖ < ‖hDiff‖ := by
  let hPosLp : Lp ℝ 1 lebesgueUnitIcc := hDiff ⊔ 0
  let hNegLp : Lp ℝ 1 lebesgueUnitIcc := (-hDiff) ⊔ 0
  have hhPos_nn : 0 ≤ hPosLp := le_sup_right
  have hhNeg_nn : 0 ≤ hNegLp := le_sup_right
  have h_sub : hDiff = hPosLp - hNegLp := Lp.ext (by
    filter_upwards [Lp.coeFn_sub hPosLp hNegLp, Lp.coeFn_sup hDiff 0, Lp.coeFn_sup (-hDiff) 0,
      Lp.coeFn_zero ℝ 1 lebesgueUnitIcc, Lp.coeFn_neg hDiff] with x hx hsup1 hsup2 h0 hn
    rw [hx, Pi.sub_apply, hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, h0, hn, Pi.zero_apply,
      Pi.neg_apply]
    rcases le_total ((hDiff : ℝ → ℝ) x) 0 with h | h <;> simp [h])
  have h_abs : ∀ᵐ x ∂lebesgueUnitIcc,
      |(hDiff : ℝ → ℝ) x| = (hPosLp : ℝ → ℝ) x + (hNegLp : ℝ → ℝ) x := by
    filter_upwards [Lp.coeFn_sup hDiff 0, Lp.coeFn_sup (-hDiff) 0,
      Lp.coeFn_zero ℝ 1 lebesgueUnitIcc, Lp.coeFn_neg hDiff] with x hsup1 hsup2 h0 hn
    rw [hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, h0, hn, Pi.zero_apply, Pi.neg_apply]
    rcases le_total ((hDiff : ℝ → ℝ) x) 0 with h | h
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]
  have h_norm_eq : ‖hDiff‖ =
      ∫ x, (hPosLp : ℝ → ℝ) x ∂lebesgueUnitIcc + ∫ x, (hNegLp : ℝ → ℝ) x ∂lebesgueUnitIcc := by
    rw [norm_l1_eq_integral_abs, integral_congr_ae h_abs,
      integral_add (L1.integrable_coeFn hPosLp) (L1.integrable_coeFn hNegLp)]
  have h_int_sub :
      ∫ x, (hPosLp : ℝ → ℝ) x ∂lebesgueUnitIcc - ∫ x, (hNegLp : ℝ → ℝ) x ∂lebesgueUnitIcc = 0 := by
    have h_ae_sub : (hDiff : ℝ → ℝ) =ᵐ[lebesgueUnitIcc]
        fun x ↦ (hPosLp : ℝ → ℝ) x - (hNegLp : ℝ → ℝ) x := by
      rw [h_sub]
      exact (Lp.coeFn_sub hPosLp hNegLp).mono fun _ hx ↦ hx
    rw [← integral_sub (L1.integrable_coeFn hPosLp) (L1.integrable_coeFn hNegLp),
      ← integral_congr_ae h_ae_sub, hDiff_int]
  have hPos_int_pos : 0 < ∫ x in Icc (0 : ℝ) 1, (hPosLp : ℝ → ℝ) x := by
    rw [← integral_lebesgueUnitIcc]; linarith
  have hNeg_int_pos : 0 < ∫ x in Icc (0 : ℝ) 1, (hNegLp : ℝ → ℝ) x := by
    rw [← integral_lebesgueUnitIcc]; linarith
  have hPos_ae : (hPosLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] (fun x ↦ max (p₁ x) (p₂ x)) - p₂ := by
    filter_upwards [Lp.coeFn_sup hDiff 0, Lp.coeFn_zero ℝ 1 lebesgueUnitIcc, hDiff_ae]
      with x hsup h0 hdiff
    rw [hsup, Pi.sup_apply, h0, Pi.zero_apply, hdiff, Pi.sub_apply, Pi.sub_apply]
    rcases le_total (p₁ x) (p₂ x) with h | h <;> simp [h]
  have hNeg_ae : (hNegLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] (fun x ↦ max (p₂ x) (p₁ x)) - p₁ := by
    filter_upwards [Lp.coeFn_sup (-hDiff) 0, Lp.coeFn_zero ℝ 1 lebesgueUnitIcc,
      Lp.coeFn_neg hDiff, hDiff_ae] with x hsup h0 hneg hdiff
    rw [hsup, Pi.sup_apply, h0, Pi.zero_apply, hneg, Pi.neg_apply, hdiff, Pi.sub_apply,
      Pi.sub_apply]
    rcases le_total (p₁ x) (p₂ x) with h | h <;> simp [h]
  have hmax12 : AntitoneOn (fun x ↦ max (p₁ x) (p₂ x)) (Icc (0 : ℝ) 1) :=
    fun x hx y hy hxy ↦ max_le_max (hp₁ hx hy hxy) (hp₂ hx hy hxy)
  have hmax21 : AntitoneOn (fun x ↦ max (p₂ x) (p₁ x)) (Icc (0 : ℝ) 1) :=
    fun x hx y hy hxy ↦ max_le_max (hp₂ hx hy hxy) (hp₁ hx hy hxy)
  obtain ⟨a₁, b₁, c₁, ha₁, hab₁, hb₁, hc₁, -, hPos_Ioo⟩ :=
    exists_const_le_ae_Ioo_of_sub_antitoneOn_pos hmax12 hp₂ hPos_ae hPos_int_pos
  obtain ⟨a₂, b₂, c₂, ha₂, hab₂, hb₂, hc₂, -, hNeg_Ioo⟩ :=
    exists_const_le_ae_Ioo_of_sub_antitoneOn_pos hmax21 hp₁ hNeg_ae hNeg_int_pos
  let ind₁ := indicatorConstLp 1 measurableSet_Ioo
    (measure_ne_top lebesgueUnitIcc (Ioo a₁ b₁)) (1 : ℝ)
  let ind₂ := indicatorConstLp 1 measurableSet_Ioo
    (measure_ne_top lebesgueUnitIcc (Ioo a₂ b₂)) (1 : ℝ)
  have h_le₁ : c₁ • ind₁ ≤ hPosLp := smul_indicatorConstLp_Ioo_le ha₁ hb₁ hhPos_nn hPos_Ioo
  have h_le₂ : c₂ • ind₂ ≤ hNegLp := smul_indicatorConstLp_Ioo_le ha₂ hb₂ hhNeg_nn hNeg_Ioo
  obtain ⟨m₁, η₁, hη₁, hm₁⟩ := hlb a₁ b₁ ha₁ hab₁ hb₁
  obtain ⟨m₂, η₂, hη₂, hm₂⟩ := hlb a₂ b₂ ha₂ hab₂ hb₂
  let m : ℕ := max m₁ m₂
  let η : ℝ := min (c₁ * η₁) (c₂ * η₂)
  have hη : 0 < η := lt_min (mul_pos hc₁ hη₁) (mul_pos hc₂ hη₂)
  let uPos : Lp ℝ 1 lebesgueUnitIcc := (frobeniusPerron τ hτ)^[m] hPosLp
  let uNeg : Lp ℝ 1 lebesgueUnitIcc := (frobeniusPerron τ hτ)^[m] hNegLp
  have huPos_lb : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ → c₁ * η₁ ≤ (uPos : ℝ → ℝ) x := by
    have hmono := frobeniusPerron_iterate_mono hτ m h_le₁
    rw [frobeniusPerron_iterate_smul, ← Lp.coeFn_le] at hmono
    filter_upwards [hmono, Lp.coeFn_smul c₁ ((frobeniusPerron τ hτ)^[m] ind₁),
      hm₁ m (le_max_left m₁ m₂)] with x hx hsmul hind hxE₀
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hx
    exact (mul_le_mul_of_nonneg_left (hind hxE₀) hc₁.le).trans hx
  have huNeg_lb : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ → c₂ * η₂ ≤ (uNeg : ℝ → ℝ) x := by
    have hmono := frobeniusPerron_iterate_mono hτ m h_le₂
    rw [frobeniusPerron_iterate_smul, ← Lp.coeFn_le] at hmono
    filter_upwards [hmono, Lp.coeFn_smul c₂ ((frobeniusPerron τ hτ)^[m] ind₂),
      hm₂ m (le_max_right m₁ m₂)] with x hx hsmul hind hxE₀
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hx
    exact (mul_le_mul_of_nonneg_left (hind hxE₀) hc₂.le).trans hx
  have hmin_nn : 0 ≤ᵐ[lebesgueUnitIcc]
      fun x ↦ min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr (frobeniusPerron_iterate_nonneg hτ m hhPos_nn),
      (Lp.coeFn_nonneg _).mpr (frobeniusPerron_iterate_nonneg hτ m hhNeg_nn)] with x hp hn
    exact le_min hp hn
  have hmin_ae : E₀.indicator (fun _ ↦ η) ≤ᵐ[lebesgueUnitIcc]
      fun x ↦ min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) := by
    filter_upwards [huPos_lb, huNeg_lb, hmin_nn] with x hp hn hnn
    by_cases hx : x ∈ E₀
    · rw [Set.indicator_of_mem hx]
      exact le_min ((min_le_left _ _).trans (hp hx)) ((min_le_right _ _).trans (hn hx))
    · rw [Set.indicator_of_notMem hx]
      exact hnn
  have hmin_int : Integrable (fun x ↦ min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x))
      lebesgueUnitIcc :=
    (L1.integrable_coeFn uPos).inf (L1.integrable_coeFn uNeg)
  have hmin_int_ge : η * lebesgueUnitIcc.real E₀ ≤
      ∫ x, min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) ∂lebesgueUnitIcc := by
    have hind_int : Integrable (E₀.indicator fun _ ↦ η) lebesgueUnitIcc :=
      (integrable_const η).indicator hE₀_meas
    have hind_val : ∫ x, E₀.indicator (fun _ ↦ η) x ∂lebesgueUnitIcc =
        η * lebesgueUnitIcc.real E₀ := by
      rw [integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_comm]
    exact hind_val ▸ integral_mono_ae hind_int hmin_int hmin_ae
  have hE₀_real_pos : 0 < lebesgueUnitIcc.real E₀ :=
    ENNReal.toReal_pos hE₀_pos.ne' (measure_ne_top lebesgueUnitIcc E₀)
  have hdiff_m : (frobeniusPerron τ hτ)^[m] hDiff = uPos - uNeg := by
    rw [h_sub, frobeniusPerron_iterate_sub]
  have h_abs_m : ∀ᵐ x ∂lebesgueUnitIcc,
      |((frobeniusPerron τ hτ)^[m] hDiff : ℝ → ℝ) x| =
        (uPos : ℝ → ℝ) x + (uNeg : ℝ → ℝ) x -
          2 * min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) := by
    filter_upwards [hdiff_m ▸ Lp.coeFn_sub uPos uNeg] with x hx
    rw [hx, Pi.sub_apply]
    rcases le_total ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have h_add_int : Integrable (fun x ↦ (uPos : ℝ → ℝ) x + (uNeg : ℝ → ℝ) x) lebesgueUnitIcc :=
    (L1.integrable_coeFn uPos).add (L1.integrable_coeFn uNeg)
  have h_norm_m : ‖(frobeniusPerron τ hτ)^[m] hDiff‖ =
      ‖hDiff‖ - 2 * ∫ x, min ((uPos : ℝ → ℝ) x) ((uNeg : ℝ → ℝ) x) ∂lebesgueUnitIcc := by
    rw [norm_l1_eq_integral_abs, integral_congr_ae h_abs_m,
      integral_sub h_add_int (hmin_int.const_mul 2),
      integral_add (L1.integrable_coeFn uPos) (L1.integrable_coeFn uNeg), integral_const_mul,
      integral_frobeniusPerron_iterate hτ m hPosLp, integral_frobeniusPerron_iterate hτ m hNegLp,
      ← h_norm_eq]
  refine ⟨m, ?_⟩
  linarith [mul_pos hη hE₀_real_pos]

private lemma exists_lipschitzOn_Icc_Lp_dist_lt (g : Lp ℝ 1 lebesgueUnitIcc) (hg0 : 0 ≤ g)
    (hg1 : ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (uLp : Lp ℝ 1 lebesgueUnitIcc) (u : ℝ → ℝ) (K : ℝ≥0),
      (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u ∧
      LipschitzOnWith K u (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) ∧
      ∫ x in Icc (0 : ℝ) 1, u x = 1 ∧
      ‖g - uLp‖ < ε := by
  obtain ⟨u, K, hu_lip, hu_nn, hu_int, hu_err⟩ := exists_lipschitzOn_Icc_integral_abs_sub_lt
    (integrableOn_Icc_of_integrable_lebesgueUnitIcc (L1.integrable_coeFn g))
    ((Lp.coeFn_nonneg g).mpr hg0)
    (by rw [← integral_lebesgueUnitIcc]; exact hg1) hε
  have hu_int_meas : Integrable u lebesgueUnitIcc := by
    rw [lebesgueUnitIcc_def]; exact hu_lip.continuousOn.integrableOn_Icc
  let uLp : Lp ℝ 1 lebesgueUnitIcc := hu_int_meas.toL1 u
  refine ⟨uLp, u, K, hu_int_meas.coeFn_toL1, hu_lip, hu_nn, hu_int, ?_⟩
  have hae : (fun x ↦ |(g - uLp : Lp ℝ 1 lebesgueUnitIcc) x|) =ᵐ[lebesgueUnitIcc]
      fun x ↦ |(g : ℝ → ℝ) x - u x| := by
    filter_upwards [Lp.coeFn_sub g uLp, hu_int_meas.coeFn_toL1] with x hsub hu
    rw [hsub, Pi.sub_apply, hu]
  calc
    ‖g - uLp‖ = ∫ x, |(g - uLp : Lp ℝ 1 lebesgueUnitIcc) x| ∂lebesgueUnitIcc :=
      norm_l1_eq_integral_abs _
    _ = ∫ x, |(g : ℝ → ℝ) x - u x| ∂lebesgueUnitIcc := integral_congr_ae hae
    _ = ∫ x in Icc (0 : ℝ) 1, |(g : ℝ → ℝ) x - u x| := integral_lebesgueUnitIcc _
    _ < ε := hu_err

private lemma tendsto_norm_frobeniusPerron_iterate_sub_zero_of_subseq {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x)
    {a₀ b₀ h₁Lp h₂Lp : Lp ℝ 1 lebesgueUnitIcc} {p₁ p₂ : ℝ → ℝ} {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (ha₀_int : ∫ x, (a₀ : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hb₀_int : ∫ x, (b₀ : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hconv₁ : Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[χ k] a₀) atTop (𝓝 h₁Lp))
    (hconv₂ : Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[χ k] b₀) atTop (𝓝 h₂Lp))
    (hp₁ : AntitoneOn p₁ (Icc (0 : ℝ) 1)) (hp₂ : AntitoneOn p₂ (Icc (0 : ℝ) 1))
    (hdiff_ae : ((h₁Lp - h₂Lp : Lp ℝ 1 lebesgueUnitIcc) : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] p₁ - p₂) :
    Tendsto (fun n ↦
        ‖(frobeniusPerron τ hτ)^[n] a₀ - (frobeniusPerron τ hτ)^[n] b₀‖)
      atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun n ↦ ‖(frobeniusPerron τ hτ)^[n] a₀ - (frobeniusPerron τ hτ)^[n] b₀‖
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    change ‖(frobeniusPerron τ hτ)^[n + 1] a₀ - (frobeniusPerron τ hτ)^[n + 1] b₀‖ ≤
      ‖(frobeniusPerron τ hτ)^[n] a₀ - (frobeniusPerron τ hτ)^[n] b₀‖
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub]
    exact norm_frobeniusPerron_le _
  have hd_bdd : BddBelow (Set.range d) := ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  let dInf : ℝ := ⨅ n, d n
  have hd_tend : Tendsto d atTop (𝓝 dInf) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hdInf_nonneg : 0 ≤ dInf := le_ciInf fun _ ↦ norm_nonneg _
  let hDiff : Lp ℝ 1 lebesgueUnitIcc := h₁Lp - h₂Lp
  have hh₁_int : ∫ x, (h₁Lp : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 := by
    have ht := tendsto_integral_of_tendsto_Lp hconv₁
    have hconst : (fun k ↦
        ∫ x, ((frobeniusPerron τ hτ)^[χ k] a₀ : ℝ → ℝ) x ∂lebesgueUnitIcc) =
        fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      rw [integral_frobeniusPerron_iterate, ha₀_int]
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hh₂_int : ∫ x, (h₂Lp : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 := by
    have ht := tendsto_integral_of_tendsto_Lp hconv₂
    have hconst : (fun k ↦
        ∫ x, ((frobeniusPerron τ hτ)^[χ k] b₀ : ℝ → ℝ) x ∂lebesgueUnitIcc) =
        fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      rw [integral_frobeniusPerron_iterate, hb₀_int]
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hDiff_int : ∫ x, (hDiff : ℝ → ℝ) x ∂lebesgueUnitIcc = 0 := by
    have hae : (hDiff : ℝ → ℝ) =ᵐ[lebesgueUnitIcc]
        fun x ↦ (h₁Lp : ℝ → ℝ) x - (h₂Lp : ℝ → ℝ) x :=
      (Lp.coeFn_sub h₁Lp h₂Lp).mono fun _ hx ↦ hx
    rw [integral_congr_ae hae,
      integral_sub (L1.integrable_coeFn h₁Lp) (L1.integrable_coeFn h₂Lp), hh₁_int, hh₂_int,
      sub_self]
  have h_norm_iter : ∀ m : ℕ, ‖(frobeniusPerron τ hτ)^[m] hDiff‖ = dInf := fun m ↦ by
    have ht_lhs : Tendsto (fun k ↦
        ‖(frobeniusPerron τ hτ)^[m] ((frobeniusPerron τ hτ)^[χ k] a₀ -
          (frobeniusPerron τ hτ)^[χ k] b₀)‖)
        atTop (𝓝 ‖(frobeniusPerron τ hτ)^[m] hDiff‖) := by
      have hcont : Continuous fun x : Lp ℝ 1 lebesgueUnitIcc ↦ ‖(frobeniusPerron τ hτ)^[m] x‖ :=
        continuous_norm.comp (continuous_frobeniusPerron_iterate hτ m)
      exact (hcont.tendsto hDiff).comp (hconv₁.sub hconv₂)
    have h_eq : (fun k ↦ ‖(frobeniusPerron τ hτ)^[m] ((frobeniusPerron τ hτ)^[χ k] a₀ -
        (frobeniusPerron τ hτ)^[χ k] b₀)‖) = fun k ↦ d (m + χ k) := funext fun k ↦ by
      dsimp [d]
      rw [frobeniusPerron_iterate_sub, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    have ht_rhs : Tendsto (fun k ↦ d (m + χ k)) atTop (𝓝 dInf) :=
      hd_tend.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_left (χ k) m) hχ.tendsto_atTop)
    rw [h_eq] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  have hdInf_zero : dInf = 0 := by
    by_contra hne
    have h0 : ‖hDiff‖ = dInf := by
      simpa only [Function.iterate_zero_apply] using h_norm_iter 0
    have hpos : 0 < ‖hDiff‖ := by
      rw [h0]
      exact lt_of_le_of_ne hdInf_nonneg (Ne.symm hne)
    obtain ⟨m, hm⟩ := norm_frobeniusPerron_iterate_sub_lt_of_interval_lower_bound
      hE₀_meas hE₀_pos hlb hp₁ hp₂ hdiff_ae hDiff_int hpos
    rw [h_norm_iter m, h0] at hm
    exact lt_irrefl dInf hm
  rwa [hdInf_zero] at hd_tend

/-- **Asymptotic stability and exactness criterion**:
if `fStar` is a non-negative `frobeniusPerron τ hτ`-invariant probability density on
`lebesgueUnitIcc`, every non-negative Lipschitz probability density on `[0, 1]` has precompact
`frobeniusPerron` orbit in `Lp ℝ 1 lebesgueUnitIcc` with all cluster points expressible as
differences of antitone functions on `[0, 1]`, and every open subinterval `(a, b) ⊆ (0, 1)`
asymptotically dominates a positive multiple of `E₀.indicator 1` under `frobeniusPerron`
iterates for a measurable set `E₀` of positive `lebesgueUnitIcc` measure, then
`(frobeniusPerron τ hτ)^[n] g → fStar` in `Lp ℝ 1 lebesgueUnitIcc` for every probability density
`g`. -/
theorem tendsto_iterate_frobeniusPerron_of_interval_lower_bound {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hcompact : ∀ (uLp : Lp ℝ 1 lebesgueUnitIcc) (u : ℝ → ℝ) (K : ℝ≥0),
      (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u →
      LipschitzOnWith K u (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) →
      ∫ x in Icc (0 : ℝ) 1, u x = 1 →
      ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (hLp : Lp ℝ 1 lebesgueUnitIcc) (g₁ g₂ : ℝ → ℝ),
        StrictMono ψ ∧
        Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ k)] uLp) atTop (𝓝 hLp) ∧
        AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
        (hLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g₁ - g₂)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x) :
    ∀ g : Lp ℝ 1 lebesgueUnitIcc, 0 ≤ g → ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 →
      Tendsto (fun n ↦ (frobeniusPerron τ hτ)^[n] g) atTop (𝓝 fStar) := by
  intro g hg0 hg1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨uLp, u, K₁, huLp, hu_lip, hu_nn, hu_int, hgu_norm⟩ :=
    exists_lipschitzOn_Icc_Lp_dist_lt g hg0 hg1 (by positivity : 0 < ε / 3)
  obtain ⟨vLp, v, K₂, hvLp, hv_lip, hv_nn, hv_int, hfv_norm⟩ :=
    exists_lipschitzOn_Icc_Lp_dist_lt fStar hfStar0 hfStar1 (by positivity : 0 < ε / 3)
  obtain ⟨ψ₁, h₁Lp, g₁₁, g₁₂, hψ₁, hconv₁, hg₁₁, hg₁₂, hh₁_ae⟩ :=
    hcompact uLp u K₁ huLp hu_lip hu_nn hu_int id strictMono_id
  obtain ⟨ψ₂, h₂Lp, g₂₁, g₂₂, hψ₂, hconv₂, hg₂₁, hg₂₂, hh₂_ae⟩ :=
    hcompact vLp v K₂ hvLp hv_lip hv_nn hv_int ψ₁ hψ₁
  have huv_tend : Tendsto (fun n ↦
      ‖(frobeniusPerron τ hτ)^[n] uLp - (frobeniusPerron τ hτ)^[n] vLp‖) atTop (𝓝 0) := by
    refine tendsto_norm_frobeniusPerron_iterate_sub_zero_of_subseq hE₀_meas hE₀_pos hlb
      (hψ₁.comp hψ₂)
      (by rw [integral_congr_ae huLp, integral_lebesgueUnitIcc, hu_int])
      (by rw [integral_congr_ae hvLp, integral_lebesgueUnitIcc, hv_int])
      (hconv₁.comp hψ₂.tendsto_atTop) hconv₂
      (fun x hx y hy hxy ↦ add_le_add (hg₁₁ hx hy hxy) (hg₂₂ hx hy hxy))
      (fun x hx y hy hxy ↦ add_le_add (hg₁₂ hx hy hxy) (hg₂₁ hx hy hxy)) ?_
    filter_upwards [Lp.coeFn_sub h₁Lp h₂Lp, hh₁_ae, hh₂_ae] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    ring
  filter_upwards [(Metric.tendsto_nhds.mp huv_tend) (ε / 3) (by positivity)] with n hn
  rw [dist_zero_right, norm_norm] at hn
  rw [dist_eq_norm]
  calc
    ‖(frobeniusPerron τ hτ)^[n] g - fStar‖
        = ‖((frobeniusPerron τ hτ)^[n] (g - uLp)) +
            ((frobeniusPerron τ hτ)^[n] uLp - (frobeniusPerron τ hτ)^[n] vLp) +
            ((frobeniusPerron τ hτ)^[n] (vLp - fStar))‖ := by
      rw [frobeniusPerron_iterate_sub, frobeniusPerron_iterate_sub,
        frobeniusPerron_iterate_eq_self hfStar_fix n]
      abel_nf
    _ ≤ ‖(frobeniusPerron τ hτ)^[n] (g - uLp)‖ +
          ‖(frobeniusPerron τ hτ)^[n] uLp - (frobeniusPerron τ hτ)^[n] vLp‖ +
          ‖(frobeniusPerron τ hτ)^[n] (vLp - fStar)‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖g - uLp‖ + ‖(frobeniusPerron τ hτ)^[n] uLp - (frobeniusPerron τ hτ)^[n] vLp‖ +
          ‖fStar - vLp‖ := by
      rw [norm_sub_rev fStar vLp]
      exact add_le_add (add_le_add (norm_frobeniusPerron_iterate_le hτ n _) le_rfl)
        (norm_frobeniusPerron_iterate_le hτ n _)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hgu_norm hn) hfv_norm
    _ = ε := by ring

/-- **Asymptotic stability under single-subsequence convergence and sub-antitone `fStar`**:
when `fStar` is already known to be a.e. equal to a difference of antitone functions on
`[0, 1]`, global convergence of `frobeniusPerron` iterates follows from existence of a single
convergent subsequence for each non-negative Lipschitz probability density together with the
open-subinterval lower bound. -/
theorem tendsto_iterate_frobeniusPerron_of_interval_lower_bound_of_sub_antitoneOn {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc}
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    (hfStar_sub : ∃ f₁ f₂ : ℝ → ℝ, AntitoneOn f₁ (Icc (0 : ℝ) 1) ∧
      AntitoneOn f₂ (Icc (0 : ℝ) 1) ∧ (fStar : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] f₁ - f₂)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hcompact : ∀ (uLp : Lp ℝ 1 lebesgueUnitIcc) (u : ℝ → ℝ) (K : ℝ≥0),
      (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u →
      LipschitzOnWith K u (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) →
      ∫ x in Icc (0 : ℝ) 1, u x = 1 →
      ∃ (φ : ℕ → ℕ) (hLp : Lp ℝ 1 lebesgueUnitIcc) (g₁ g₂ : ℝ → ℝ),
        StrictMono φ ∧
        Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ k] uLp) atTop (𝓝 hLp) ∧
        AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
        (hLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g₁ - g₂)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x) :
    ∀ g : Lp ℝ 1 lebesgueUnitIcc, 0 ≤ g → ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 →
      Tendsto (fun n ↦ (frobeniusPerron τ hτ)^[n] g) atTop (𝓝 fStar) := by
  obtain ⟨f₁, f₂, hf₁_anti, hf₂_anti, hfStar_ae⟩ := hfStar_sub
  intro g hg0 hg1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨uLp, u, K, huLp, hu_lip, hu_nn, hu_int, hgu_norm⟩ :=
    exists_lipschitzOn_Icc_Lp_dist_lt g hg0 hg1 (by positivity : 0 < ε / 2)
  obtain ⟨φ, hLp, g₁, g₂, hφ, hconv, hg₁, hg₂, hh_ae⟩ :=
    hcompact uLp u K huLp hu_lip hu_nn hu_int
  have hconv_fStar : Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ k] fStar) atTop (𝓝 fStar) := by
    simp_rw [frobeniusPerron_iterate_eq_self hfStar_fix]
    exact tendsto_const_nhds
  have hutend : Tendsto (fun n ↦
      ‖(frobeniusPerron τ hτ)^[n] uLp - (frobeniusPerron τ hτ)^[n] fStar‖) atTop (𝓝 0) := by
    refine tendsto_norm_frobeniusPerron_iterate_sub_zero_of_subseq hE₀_meas hE₀_pos hlb hφ
      (by rw [integral_congr_ae huLp, integral_lebesgueUnitIcc, hu_int]) hfStar1 hconv
      hconv_fStar
      (fun x hx y hy hxy ↦ add_le_add (hg₁ hx hy hxy) (hf₂_anti hx hy hxy))
      (fun x hx y hy hxy ↦ add_le_add (hg₂ hx hy hxy) (hf₁_anti hx hy hxy)) ?_
    filter_upwards [Lp.coeFn_sub hLp fStar, hh_ae, hfStar_ae] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    ring
  filter_upwards [(Metric.tendsto_nhds.mp hutend) (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right, norm_norm, frobeniusPerron_iterate_eq_self hfStar_fix n] at hn
  rw [dist_eq_norm]
  calc
    ‖(frobeniusPerron τ hτ)^[n] g - fStar‖
        = ‖(frobeniusPerron τ hτ)^[n] (g - uLp) + ((frobeniusPerron τ hτ)^[n] uLp - fStar)‖ := by
      rw [frobeniusPerron_iterate_sub]; abel_nf
    _ ≤ ‖(frobeniusPerron τ hτ)^[n] (g - uLp)‖ + ‖(frobeniusPerron τ hτ)^[n] uLp - fStar‖ :=
      norm_add_le _ _
    _ ≤ ‖g - uLp‖ + ‖(frobeniusPerron τ hτ)^[n] uLp - fStar‖ :=
      add_le_add (norm_frobeniusPerron_iterate_le hτ n _) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hgu_norm hn
    _ = ε := add_halves ε

/-- **Uniqueness of invariant probability density**:
under the hypotheses of `tendsto_iterate_frobeniusPerron_of_interval_lower_bound`, any
non-negative `frobeniusPerron τ hτ`-invariant probability density equals `fStar` in
`Lp ℝ 1 lebesgueUnitIcc`. -/
theorem eq_of_frobeniusPerron_eq_self_of_interval_lower_bound {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hcompact : ∀ (uLp : Lp ℝ 1 lebesgueUnitIcc) (u : ℝ → ℝ) (K : ℝ≥0),
      (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u →
      LipschitzOnWith K u (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) →
      ∫ x in Icc (0 : ℝ) 1, u x = 1 →
      ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (hLp : Lp ℝ 1 lebesgueUnitIcc) (g₁ g₂ : ℝ → ℝ),
        StrictMono ψ ∧
        Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ k)] uLp) atTop (𝓝 hLp) ∧
        AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
        (hLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g₁ - g₂)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x)
    {g : Lp ℝ 1 lebesgueUnitIcc} (hg0 : 0 ≤ g)
    (hg1 : ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfix : frobeniusPerron τ hτ g = g) :
    g = fStar :=
  eq_of_frobeniusPerron_eq_self_of_forall_tendsto
    (tendsto_iterate_frobeniusPerron_of_interval_lower_bound hfStar0 hfStar1 hfStar_fix
      hE₀_meas hE₀_pos hcompact hlb)
    hg0 hg1 hfix

/-- **Exactness from the interval lower-bound criterion**:
under the hypotheses of `tendsto_iterate_frobeniusPerron_of_interval_lower_bound`, the dynamical
system `(τ, fStar · lebesgueUnitIcc)` is exact. -/
theorem isFrobeniusPerronExact_of_interval_lower_bound {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (hcompact : ∀ (uLp : Lp ℝ 1 lebesgueUnitIcc) (u : ℝ → ℝ) (K : ℝ≥0),
      (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u →
      LipschitzOnWith K u (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) →
      ∫ x in Icc (0 : ℝ) 1, u x = 1 →
      ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (hLp : Lp ℝ 1 lebesgueUnitIcc) (g₁ g₂ : ℝ → ℝ),
        StrictMono ψ ∧
        Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ k)] uLp) atTop (𝓝 hLp) ∧
        AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
        (hLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g₁ - g₂)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x) :
    IsFrobeniusPerronExact τ
      (lebesgueUnitIcc.withDensity fun x ↦ ENNReal.ofReal ((fStar : ℝ → ℝ) x)) :=
  isFrobeniusPerronExact_of_forall_tendsto_frobeniusPerron hfStar0 hfStar1
    (tendsto_iterate_frobeniusPerron_of_interval_lower_bound hfStar0 hfStar1 hfStar_fix
      hE₀_meas hE₀_pos hcompact hlb)

end ExactnessCriterion

section SubAntitoneOrbit

private lemma clampEndpoints_antitoneOn_abs_le_Icc {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, |g n x| ≤ M) :
    let g' : ℕ → ℝ → ℝ := fun n x ↦ if x ≤ 0 then M else if 1 ≤ x then -M else g n x
    (∀ n, AntitoneOn (g' n) (Icc (0 : ℝ) 1)) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g' n x| ≤ M) ∧
      (∀ n, g' n =ᵐ[lebesgueUnitIcc] g n) := by
  intro g'
  have hM_nonneg : 0 ≤ M := (abs_nonneg (g 0 (1 / 2))).trans (hM 0 (1 / 2) (by norm_num))
  have hg'M : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g' n x| ≤ M := fun n x _hx ↦ by
    dsimp only [g']
    split_ifs with h0 h1
    · rw [abs_of_nonneg hM_nonneg]
    · rw [abs_neg, abs_of_nonneg hM_nonneg]
    · exact hM n x ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
  refine ⟨fun n x hx y hy hxy ↦ ?_, hg'M, fun n ↦ ?_⟩
  · by_cases hx0 : x ≤ 0
    · have hfx : g' n x = M := by simp [g', hx0]
      rw [hfx]
      exact (abs_le.mp (hg'M n y hy)).2
    · by_cases hy1 : 1 ≤ y
      · have hfy : g' n y = -M := by
          have hy0 : ¬ y ≤ 0 := by linarith [hy.1]
          simp [g', hy0, hy1]
        rw [hfy]
        exact (abs_le.mp (hg'M n x hx)).1
      · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx0, lt_of_le_of_lt hxy (lt_of_not_ge hy1)⟩
        have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hxIoo.1.trans_le hxy, lt_of_not_ge hy1⟩
        have hgx : g' n x = g n x := by
          simp [g', not_le.mpr hxIoo.1, not_le.mpr hxIoo.2]
        have hgy : g' n y = g n y := by
          simp [g', not_le.mpr hyIoo.1, not_le.mpr hyIoo.2]
        rw [hgx, hgy]
        exact hanti n hx hy hxy
  · rw [lebesgueUnitIcc_eq_restrict_Ioo]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    simp [g', not_le.mpr hx.1, not_le.mpr hx.2]

private lemma exists_subseq_antitone_orbit_limit {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {f₀Lp : Lp ℝ 1 lebesgueUnitIcc}
    (horbit_f₀ : ∃ M' : ℝ, ∀ n : ℕ, ∃ h : ℝ → ℝ,
      AntitoneOn h (Icc (0 : ℝ) 1) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ M') ∧
        ((frobeniusPerron τ hτ)^[n] f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] h)
    {φ : ℕ → ℕ} :
    ∃ (ψ : ℕ → ℕ) (gLp : Lp ℝ 1 lebesgueUnitIcc) (g : ℝ → ℝ),
      StrictMono ψ ∧ AntitoneOn g (Icc (0 : ℝ) 1) ∧
      (gLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g ∧
      Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ k)] f₀Lp) atTop (𝓝 gLp) := by
  classical
  obtain ⟨M', hM'⟩ := horbit_f₀
  choose h hh_anti hh_M hh_ae using hM'
  let h' : ℕ → ℝ → ℝ := fun n x ↦ if x ≤ 0 then M' else if 1 ≤ x then -M' else h n x
  obtain ⟨hh'_anti, hh'_M, hh'_ae⟩ := clampEndpoints_antitoneOn_abs_le_Icc hh_anti hh_M
  obtain ⟨ψ, g, hψ, hg_anti, -, -, hL1⟩ := AntitoneOn.exists_subseq_tendsto_ae_and_L1_Icc
    (g := fun k ↦ h' (φ k)) (fun k ↦ hh'_anti (φ k)) (fun k ↦ hh'_M (φ k))
  have hg_int : Integrable g lebesgueUnitIcc := by
    rw [lebesgueUnitIcc_def]; exact hg_anti.integrableOn_isCompact isCompact_Icc
  let gLp : Lp ℝ 1 lebesgueUnitIcc := hg_int.toL1 g
  refine ⟨ψ, gLp, g, hψ, hg_anti, hg_int.coeFn_toL1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hL1.congr fun k ↦ ?_
  have hae_sub : (fun x ↦ |((frobeniusPerron τ hτ)^[φ (ψ k)] f₀Lp - gLp :
      Lp ℝ 1 lebesgueUnitIcc) x|) =ᵐ[lebesgueUnitIcc] fun x ↦ |h' (φ (ψ k)) x - g x| := by
    filter_upwards [Lp.coeFn_sub ((frobeniusPerron τ hτ)^[φ (ψ k)] f₀Lp) gLp,
      hh_ae (φ (ψ k)), hh'_ae (φ (ψ k)), hg_int.coeFn_toL1] with x hsub h1 h2 hg
    rw [hsub, Pi.sub_apply, h1, ← h2, hg]
  calc
    ∫ x in Icc (0 : ℝ) 1, |h' (φ (ψ k)) x - g x|
        = ∫ x, |h' (φ (ψ k)) x - g x| ∂lebesgueUnitIcc := (integral_lebesgueUnitIcc _).symm
    _ = ∫ x, |((frobeniusPerron τ hτ)^[φ (ψ k)] f₀Lp - gLp : Lp ℝ 1 lebesgueUnitIcc) x|
          ∂lebesgueUnitIcc := (integral_congr_ae hae_sub).symm
    _ = ‖(frobeniusPerron τ hτ)^[φ (ψ k)] f₀Lp - gLp‖ := (norm_l1_eq_integral_abs _).symm

/-- **Sub-antitone orbit precompactness**: if every bounded non-negative antitone function on
`[0, 1]` has `frobeniusPerron` iterates admitting uniformly bounded antitone representatives on
`[0, 1]`, then for every non-negative Lipschitz function `u` on `[0, 1]`, every subsequence of
`(frobeniusPerron τ hτ)^[n] uLp` has a further subsequence converging in `Lp ℝ 1 lebesgueUnitIcc`
to a difference of two antitone functions on `[0, 1]`. -/
theorem exists_subseq_tendsto_sub_antitoneOn_of_antitone_orbit {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    (horbit : ∀ (f₀Lp : Lp ℝ 1 lebesgueUnitIcc) (f₀ : ℝ → ℝ),
      (f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] f₀ →
      AntitoneOn f₀ (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ x) →
      (∃ M₀ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f₀ x ≤ M₀) →
      ∃ M' : ℝ, ∀ n : ℕ, ∃ h : ℝ → ℝ,
        AntitoneOn h (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ M') ∧
        ((frobeniusPerron τ hτ)^[n] f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] h)
    {uLp : Lp ℝ 1 lebesgueUnitIcc} {u : ℝ → ℝ} {K : ℝ≥0}
    (huLp : (uLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] u)
    (hu_lip : LipschitzOnWith K u (Icc (0 : ℝ) 1))
    (hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (hLp : Lp ℝ 1 lebesgueUnitIcc) (g₁ g₂ : ℝ → ℝ),
      StrictMono ψ ∧
      Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ k)] uLp) atTop (𝓝 hLp) ∧
      AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
      (hLp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g₁ - g₂ := by
  obtain ⟨a₁, a₂, ha₁_nn, ha₂_nn, ⟨M, ha₁_M, ha₂_M⟩, -, -, ha₁_anti, ha₂_anti, hu_eq⟩ :=
    LipschitzOnWith.exists_eq_sub_antitoneOn_Icc hu_lip hu_nn
  have ha₁_int : Integrable a₁ lebesgueUnitIcc := by
    rw [lebesgueUnitIcc_def]; exact ha₁_anti.integrableOn_isCompact isCompact_Icc
  have ha₂_int : Integrable a₂ lebesgueUnitIcc := by
    rw [lebesgueUnitIcc_def]; exact ha₂_anti.integrableOn_isCompact isCompact_Icc
  let a₁Lp : Lp ℝ 1 lebesgueUnitIcc := ha₁_int.toL1 a₁
  let a₂Lp : Lp ℝ 1 lebesgueUnitIcc := ha₂_int.toL1 a₂
  have hu_sub : uLp = a₁Lp - a₂Lp := Lp.ext (by
    have hIcc_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Icc (0 : ℝ) 1 := by
      rw [lebesgueUnitIcc_def]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [huLp, Lp.coeFn_sub a₁Lp a₂Lp, ha₁_int.coeFn_toL1, ha₂_int.coeFn_toL1,
      hIcc_ae] with x hu hsub h1 h2 hx
    rw [hsub, Pi.sub_apply, h1, h2, hu, hu_eq x hx])
  have ha₁_orbit := horbit a₁Lp a₁ ha₁_int.coeFn_toL1 ha₁_anti (fun x _ ↦ ha₁_nn x)
    ⟨M, fun x _ ↦ (le_abs_self _).trans (ha₁_M x)⟩
  have ha₂_orbit := horbit a₂Lp a₂ ha₂_int.coeFn_toL1 ha₂_anti (fun x _ ↦ ha₂_nn x)
    ⟨M, fun x _ ↦ (le_abs_self _).trans (ha₂_M x)⟩
  obtain ⟨ψ₁, g₁Lp, g₁, hψ₁, hg₁_anti, hg₁_ae, hconv₁⟩ :=
    exists_subseq_antitone_orbit_limit ha₁_orbit (φ := φ)
  obtain ⟨ψ₂, g₂Lp, g₂, hψ₂, hg₂_anti, hg₂_ae, hconv₂⟩ :=
    exists_subseq_antitone_orbit_limit ha₂_orbit (φ := φ ∘ ψ₁)
  refine ⟨ψ₁ ∘ ψ₂, g₁Lp - g₂Lp, g₁, g₂, hψ₁.comp hψ₂, ?_, hg₁_anti, hg₂_anti, ?_⟩
  · have hconv₁' : Tendsto (fun k ↦ (frobeniusPerron τ hτ)^[φ (ψ₁ (ψ₂ k))] a₁Lp)
        atTop (𝓝 g₁Lp) := hconv₁.comp hψ₂.tendsto_atTop
    have hsub := hconv₁'.sub hconv₂
    refine hsub.congr fun k ↦ ?_
    rw [hu_sub, frobeniusPerron_iterate_sub]
    rfl
  · filter_upwards [Lp.coeFn_sub g₁Lp g₂Lp, hg₁_ae, hg₂_ae] with x hsub h1 h2
    change (g₁Lp - g₂Lp : Lp ℝ 1 lebesgueUnitIcc) x = g₁ x - g₂ x
    rw [hsub, Pi.sub_apply, h1, h2]

/-- **Asymptotic stability from sub-antitone orbit bounds and interval lower bounds**:
combines `exists_subseq_tendsto_sub_antitoneOn_of_antitone_orbit` with
`tendsto_iterate_frobeniusPerron_of_interval_lower_bound`. -/
theorem tendsto_iterate_frobeniusPerron_of_sub_antitone_orbit {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (horbit : ∀ (f₀Lp : Lp ℝ 1 lebesgueUnitIcc) (f₀ : ℝ → ℝ),
      (f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] f₀ →
      AntitoneOn f₀ (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ x) →
      (∃ M₀ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f₀ x ≤ M₀) →
      ∃ M' : ℝ, ∀ n : ℕ, ∃ h : ℝ → ℝ,
        AntitoneOn h (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ M') ∧
        ((frobeniusPerron τ hτ)^[n] f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] h)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x) :
    ∀ g : Lp ℝ 1 lebesgueUnitIcc, 0 ≤ g → ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 →
      Tendsto (fun n ↦ (frobeniusPerron τ hτ)^[n] g) atTop (𝓝 fStar) :=
  tendsto_iterate_frobeniusPerron_of_interval_lower_bound hfStar0 hfStar1 hfStar_fix
    hE₀_meas hE₀_pos
    (fun _ _ _ huLp hu_lip hu_nn _ φ _ ↦
      exists_subseq_tendsto_sub_antitoneOn_of_antitone_orbit horbit huLp hu_lip hu_nn φ)
    hlb

/-- **Uniqueness of invariant probability density from sub-antitone orbit bounds and interval
lower bounds**. -/
theorem eq_of_frobeniusPerron_eq_self_of_sub_antitone_orbit {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (horbit : ∀ (f₀Lp : Lp ℝ 1 lebesgueUnitIcc) (f₀ : ℝ → ℝ),
      (f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] f₀ →
      AntitoneOn f₀ (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ x) →
      (∃ M₀ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f₀ x ≤ M₀) →
      ∃ M' : ℝ, ∀ n : ℕ, ∃ h : ℝ → ℝ,
        AntitoneOn h (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ M') ∧
        ((frobeniusPerron τ hτ)^[n] f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] h)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x)
    {g : Lp ℝ 1 lebesgueUnitIcc} (hg0 : 0 ≤ g)
    (hg1 : ∫ x, (g : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfix : frobeniusPerron τ hτ g = g) :
    g = fStar :=
  eq_of_frobeniusPerron_eq_self_of_forall_tendsto
    (tendsto_iterate_frobeniusPerron_of_sub_antitone_orbit hfStar0 hfStar1 hfStar_fix
      hE₀_meas hE₀_pos horbit hlb)
    hg0 hg1 hfix

/-- **Exactness from sub-antitone orbit bounds and interval lower bounds**. -/
theorem isFrobeniusPerronExact_of_sub_antitone_orbit {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc}
    {fStar : Lp ℝ 1 lebesgueUnitIcc} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : ℝ → ℝ) x ∂lebesgueUnitIcc = 1)
    (hfStar_fix : frobeniusPerron τ hτ fStar = fStar)
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀) (hE₀_pos : 0 < lebesgueUnitIcc E₀)
    (horbit : ∀ (f₀Lp : Lp ℝ 1 lebesgueUnitIcc) (f₀ : ℝ → ℝ),
      (f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] f₀ →
      AntitoneOn f₀ (Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f₀ x) →
      (∃ M₀ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f₀ x ≤ M₀) →
      ∃ M' : ℝ, ∀ n : ℕ, ∃ h : ℝ → ℝ,
        AntitoneOn h (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ M') ∧
        ((frobeniusPerron τ hτ)^[n] f₀Lp : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] h)
    (hlb : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (m : ℕ) (η : ℝ), 0 < η ∧ ∀ k ≥ m,
        ∀ᵐ x ∂lebesgueUnitIcc, x ∈ E₀ →
          η ≤ ((frobeniusPerron τ hτ)^[k]
            (indicatorConstLp 1 measurableSet_Ioo
              (measure_ne_top lebesgueUnitIcc (Ioo a b)) (1 : ℝ)) : ℝ → ℝ) x) :
    IsFrobeniusPerronExact τ
      (lebesgueUnitIcc.withDensity fun x ↦ ENNReal.ofReal ((fStar : ℝ → ℝ) x)) :=
  isFrobeniusPerronExact_of_forall_tendsto_frobeniusPerron hfStar0 hfStar1
    (tendsto_iterate_frobeniusPerron_of_sub_antitone_orbit hfStar0 hfStar1 hfStar_fix
      hE₀_meas hE₀_pos horbit hlb)

end SubAntitoneOrbit

end MeasureTheory

end PaperLib
