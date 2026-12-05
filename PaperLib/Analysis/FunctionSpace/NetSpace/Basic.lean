module

public import PaperLib.Analysis.FunctionSpace.SparseRieszMorrey.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Net Spaces: Maximal Net Averages, Extended Quasi-Norms, and Normed Structure

This module introduces Nursultanov's net spaces $N_{p, q}(M)$ on $\mathbb{R}^n$ equipped with
$n$-dimensional Lebesgue measure:

- `PaperLib.MeasureTheory.netMean`: the maximal net average $\bar{f}(t, M)$ over sets $e \in M$ of
  volume $|e| \ge t$.
- `PaperLib.MeasureTheory.eNetNorm`: the extended-real net quasi-norm
  $\|f\|_{N_{p, q}(M)} \in [0, \infty]$ for $0 < p \le \infty$ and $0 < q \le \infty$, using
  `TauCeti.multHaar` ($dt / t$) on $(0, \infty)$.
- `PaperLib.MeasureTheory.dyadicCubeNet` and `PaperLib.MeasureTheory.axisCubeNet`: the dyadic cube
  net and the axis-parallel cube net in $\mathbb{R}^n$, together with local integrability
  equivalences and definiteness via Lebesgue differentiation along dyadic cubes.
- `PaperLib.MeasureTheory.NetAmbient`, `PaperLib.MeasureTheory.NetSpace`, and
  `PaperLib.MeasureTheory.netCouple`: the Hausdorff topological vector space of locally
  $M$-integrable a.e.-equivalence classes, the normed space structure on $N_{p, q}(M)$ for
  $1 \le q \le \infty$, and the `TauCeti.CompatibleCouple` embedding for pairs of net spaces.

## Main definitions

- `PaperLib.MeasureTheory.netMean`, `PaperLib.MeasureTheory.eNetNorm`,
  `PaperLib.MeasureTheory.IsNetIntegrable`, `PaperLib.MeasureTheory.MemNetSpace`
- `PaperLib.MeasureTheory.dyadicCubeNet`, `PaperLib.MeasureTheory.axisCubeNet`
- `PaperLib.MeasureTheory.NetAmbient`, `PaperLib.MeasureTheory.NetSpace`,
  `PaperLib.MeasureTheory.netCouple`

## Main results

- `PaperLib.MeasureTheory.netMean_le_const_mul_eNetNorm`,
  `PaperLib.MeasureTheory.eNetNorm_le_const_mul_eNetNorm_of_le`
- `PaperLib.MeasureTheory.isNetIntegrable_iff_locallyIntegrable`,
  `PaperLib.MeasureTheory.eNetNorm_eq_zero_iff`

## References

- E. D. Nursultanov, *Net spaces and inequalities of Hardy–Littlewood type*, Sb. Math. 189 (1998),
  no. 3, 399–419, DOI: `10.1070/sm1998v189n03abeh000309`.
- E. Nursultanov and S. Tikhonov, *Net spaces and boundedness of integral operators*, J. Geom.
  Anal. 21 (2011), no. 4, 950–981, DOI: `10.1007/s12220-010-9175-7`.
- J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, Berlin, 1976.
- C. Bennett and R. Sharpley, *Interpolation of Operators*, Elsevier, 1988,
  DOI: `10.1016/s0079-8169(08)x6053-2`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

public section

/-! ### 1. Net Maximal Averages and Extended Net Quasi-Norms -/

section NetMeanAndNorm

variable {n : ℕ}

/-- Maximal net average `f̄(t, M) = sup { |∫_e f| / |e| : e ∈ M, |e| ≥ t }`. -/
@[expose] noncomputable def netMean (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ (e ∈ M) (_ : ENNReal.ofReal t ≤ volume e), ENNReal.ofReal ‖∫ x in e, f x‖ / volume e

theorem netMean_def (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (t : ℝ) :
    netMean f M t =
      ⨆ (e ∈ M) (_ : ENNReal.ofReal t ≤ volume e), ENNReal.ofReal ‖∫ x in e, f x‖ / volume e :=
  rfl

/-- Extended-real net quasi-norm `‖f‖_{N_{p, q}(M)} ∈ [0, ∞]` for `0 < p ≤ ∞` and `0 < q ≤ ∞`. -/
@[expose] noncomputable def eNetNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) q TauCeti.multHaar

theorem eNetNorm_def (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetNorm f M p q =
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t)
        q TauCeti.multHaar :=
  rfl

/-- A function `f` is `M`-integrable if it is a.e.-strongly measurable and integrable on each
set `e ∈ M`. -/
@[expose] def IsNetIntegrable (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) : Prop :=
  AEStronglyMeasurable f volume ∧ ∀ e ∈ M, IntegrableOn f e volume

theorem isNetIntegrable_def (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) :
    IsNetIntegrable f M ↔ AEStronglyMeasurable f volume ∧ ∀ e ∈ M, IntegrableOn f e volume :=
  Iff.rfl

/-- Membership `f ∈ N_{p, q}(M)` for functions on `ℝⁿ`. -/
@[expose] def MemNetSpace (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) : Prop :=
  IsNetIntegrable f M ∧ eNetNorm f M p q < ∞

theorem memNetSpace_def (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    MemNetSpace f M p q ↔ IsNetIntegrable f M ∧ eNetNorm f M p q < ∞ :=
  Iff.rfl

@[simp]
theorem netMean_zero (M : Set (Set (Fin n → ℝ))) (t : ℝ) :
    netMean (0 : (Fin n → ℝ) → ℝ) M t = 0 := by
  simp [netMean]

@[simp]
theorem eNetNorm_zero (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetNorm (0 : (Fin n → ℝ) → ℝ) M p q = 0 := by
  simp [eNetNorm]

theorem isNetIntegrable_zero (M : Set (Set (Fin n → ℝ))) :
    IsNetIntegrable (0 : (Fin n → ℝ) → ℝ) M :=
  ⟨aestronglyMeasurable_zero, fun _ _ ↦ integrableOn_zero⟩

theorem memNetSpace_zero (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    MemNetSpace (0 : (Fin n → ℝ) → ℝ) M p q :=
  ⟨isNetIntegrable_zero M, by simp⟩

/-- `t ↦ netMean f M t` is antitone on `ℝ`. -/
theorem netMean_antitone (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) :
    Antitone (netMean f M) := fun _ _ hst ↦
  iSup₂_mono fun _ _ ↦ iSup_le fun ht ↦
    le_iSup_of_le ((ENNReal.ofReal_le_ofReal hst).trans ht) le_rfl

/-- `t ↦ netMean f M t` is Borel measurable for every `f` and every net `M`. -/
@[fun_prop]
theorem measurable_netMean (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) :
    Measurable (netMean f M) :=
  (netMean_antitone f M).measurable

/-- `netMean` respects almost-everywhere equality. -/
theorem netMean_congr_ae {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[volume] g)
    (M : Set (Set (Fin n → ℝ))) (t : ℝ) : netMean f M t = netMean g M t := by
  refine iSup_congr fun e ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [integral_congr_ae (ae_restrict_of_ae hfg)]

/-- `eNetNorm` respects almost-everywhere equality. -/
theorem eNetNorm_congr_ae {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[volume] g)
    (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) : eNetNorm f M p q = eNetNorm g M p q := by
  simp_rw [eNetNorm, netMean_congr_ae hfg]

theorem isNetIntegrable_congr_ae {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[volume] g)
    {M : Set (Set (Fin n → ℝ))} (hf : IsNetIntegrable f M) : IsNetIntegrable g M :=
  ⟨hf.1.congr hfg, fun e he ↦ (hf.2 e he).congr_fun_ae hfg.restrict⟩

theorem memNetSpace_congr_ae {f g : (Fin n → ℝ) → ℝ} (hfg : f =ᵐ[volume] g)
    {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞} (hf : MemNetSpace f M p q) : MemNetSpace g M p q :=
  ⟨isNetIntegrable_congr_ae hfg hf.1, (eNetNorm_congr_ae hfg M p q).symm ▸ hf.2⟩

/-- Pointwise bound on `netMean f M t` from an integral bound on all sets `e ∈ M` with `|e| ≥ t`. -/
theorem netMean_le_of_forall {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {t : ℝ}
    {C : ℝ≥0∞} (h : ∀ e ∈ M, ENNReal.ofReal t ≤ volume e →
      ENNReal.ofReal ‖∫ x in e, f x‖ / volume e ≤ C) :
    netMean f M t ≤ C :=
  iSup₂_le fun e he ↦ iSup_le fun ht ↦ h e he ht

/-- Lower bound on `netMean f M t` from a single set `e ∈ M` with `|e| ≥ t`. -/
theorem le_netMean_of_mem {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {t : ℝ}
    {e : Set (Fin n → ℝ)} (he : e ∈ M) (ht : ENNReal.ofReal t ≤ volume e) :
    ENNReal.ofReal ‖∫ x in e, f x‖ / volume e ≤ netMean f M t :=
  le_iSup_of_le e (le_iSup_of_le he (le_iSup_of_le ht le_rfl))

/-- Monotonicity of `netMean` in the net `M`. -/
theorem netMean_mono_net (f : (Fin n → ℝ) → ℝ) {M₁ M₂ : Set (Set (Fin n → ℝ))} (hM : M₁ ⊆ M₂)
    (t : ℝ) : netMean f M₁ t ≤ netMean f M₂ t :=
  netMean_le_of_forall fun _ he ht ↦ le_netMean_of_mem (hM he) ht

/-- Monotonicity of `eNetNorm` in the net `M`. -/
theorem eNetNorm_mono_net (f : (Fin n → ℝ) → ℝ) {M₁ M₂ : Set (Set (Fin n → ℝ))} (hM : M₁ ⊆ M₂)
    (p q : ℝ≥0∞) : eNetNorm f M₁ p q ≤ eNetNorm f M₂ p q := by
  refine eLpNorm_mono_eNorm
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean f M₁)).aestronglyMeasurable
    fun t ↦ ?_
  simp only [eNorm_eq_self]
  gcongr
  exact netMean_mono_net f hM t

/-- Scalar homogeneity of `netMean`. -/
theorem netMean_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (t : ℝ) :
    netMean (c • f) M t = ‖c‖ₑ * netMean f M t := by
  simp only [netMean, ENNReal.mul_iSup]
  refine iSup_congr fun e ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  have hfn : (fun x ↦ (c • f) x) = fun x ↦ c * f x := funext fun _ ↦ rfl
  rw [hfn, integral_const_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg c), mul_div_assoc,
    Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]

/-- Scalar homogeneity of `eNetNorm`. -/
theorem eNetNorm_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetNorm (c • f) M p q = ‖c‖ₑ * eNetNorm f M p q := by
  set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t
  have hmeas_F : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (measurable_netMean f M)
  have hmeas : AEStronglyMeasurable F TauCeti.multHaar := hmeas_F.aestronglyMeasurable
  have hmeas_mul : AEStronglyMeasurable (fun t : ℝ ↦ ‖c‖ₑ * F t) TauCeti.multHaar :=
    (measurable_const.mul hmeas_F).aestronglyMeasurable
  have heq : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (c • f) M t) =
      fun t : ℝ ↦ ‖c‖ₑ * F t := by
    ext t
    rw [netMean_smul]
    dsimp only [F]
    ring
  rw [eNetNorm, heq, eNetNorm]
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero hmeas_mul, eLpNorm_exponent_zero hmeas, mul_zero]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hmeas_mul, eLpNorm_exponent_top hmeas, eLpNormEssSup, eLpNormEssSup]
    simp only [eNorm_eq_self]
    exact ENNReal.essSup_const_mul
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas_mul,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas]
    simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [lintegral_const_mul'' _ (hmeas.aemeasurable.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

@[simp]
theorem netMean_neg (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (t : ℝ) :
    netMean (-f) M t = netMean f M t := by
  simpa using netMean_smul (-1) f M t

@[simp]
theorem eNetNorm_neg (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) :
    eNetNorm (-f) M p q = eNetNorm f M p q := by
  simpa using eNetNorm_smul (-1) f M p q

/-- Pointwise dominance `|f x| ≤ g x` a.e. implies `netMean f M t ≤ netMean g M t` when `f` is
`M`-integrable. -/
theorem netMean_mono_of_abs_le {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M)
    (hle : ∀ᵐ x ∂volume, |f x| ≤ g x) (t : ℝ) :
    netMean f M t ≤ netMean g M t := by
  refine netMean_le_of_forall fun e he ht ↦ ?_
  have hle_e : ∀ᵐ x ∂(volume.restrict e), ‖f x‖ ≤ g x :=
    ae_restrict_of_ae (hle.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hint : ‖∫ x in e, f x‖ ≤ ‖∫ x in e, g x‖ := by
    calc ‖∫ x in e, f x‖
        ≤ ∫ x in e, ‖f x‖ := norm_integral_le_integral_norm f
      _ ≤ ∫ x in e, g x := integral_mono_ae (hf.2 e he).norm (hg.2 e he) hle_e
      _ ≤ ‖∫ x in e, g x‖ := Real.le_norm_self _
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hint) _).trans
    (le_netMean_of_mem he ht)

/-- Subadditivity of `netMean` for `M`-integrable functions. -/
theorem netMean_add_le {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M) (t : ℝ) :
    netMean (f + g) M t ≤ netMean f M t + netMean g M t := by
  refine netMean_le_of_forall fun e he ht ↦ ?_
  rw [Pi.add_def, integral_add (hf.2 e he) (hg.2 e he)]
  refine (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (norm_add_le _ _)) _).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ENNReal.add_div]
  exact add_le_add (le_netMean_of_mem he ht) (le_netMean_of_mem he ht)

theorem isNetIntegrable_add {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M) : IsNetIntegrable (f + g) M :=
  ⟨hf.1.add hg.1, fun e he ↦ (hf.2 e he).add (hg.2 e he)⟩

theorem isNetIntegrable_neg {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) : IsNetIntegrable (-f) M :=
  ⟨hf.1.neg, fun e he ↦ (hf.2 e he).neg⟩

theorem isNetIntegrable_sub {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M) : IsNetIntegrable (f - g) M :=
  ⟨hf.1.sub hg.1, fun e he ↦ (hf.2 e he).sub (hg.2 e he)⟩

theorem isNetIntegrable_smul (c : ℝ) {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) : IsNetIntegrable (c • f) M :=
  ⟨hf.1.const_smul c, fun e he ↦ (hf.2 e he).smul c⟩

/-- Triangle inequality for `eNetNorm` when `1 ≤ q`. -/
theorem eNetNorm_add_le_of_one_le {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eNetNorm (f + g) M p q ≤ eNetNorm f M p q + eNetNorm g M p q := by
  have hmeas_fg : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (f + g) M t) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean (f + g) M)).aestronglyMeasurable
  have hmono : eNetNorm (f + g) M p q ≤
      eLpNorm ((fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) +
        fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean g M t) q TauCeti.multHaar := by
    refine eLpNorm_mono_eNorm hmeas_fg fun t ↦ ?_
    simp only [eNorm_eq_self, Pi.add_apply, ← mul_add]
    gcongr
    exact netMean_add_le hf hg t
  exact hmono.trans (eLpNorm_add_le hq)

/-- Quasi-triangle inequality for `eNetNorm` for any `0 < q ≤ ∞`. -/
theorem eNetNorm_quasi_add_le {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hf : IsNetIntegrable f M) (hg : IsNetIntegrable g M) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eNetNorm (f + g) M p q ≤
      (if 1 ≤ q then 1 else ENNReal.ofReal ((2 : ℝ) ^ (1 / q.toReal - 1))) *
        (eNetNorm f M p q + eNetNorm g M p q) := by
  rcases le_total 1 q with hq1 | hq1
  · simp only [hq1, ↓reduceIte, one_mul]
    exact eNetNorm_add_le_of_one_le hf hg p hq1
  · have hq_top : q ≠ ∞ := (hq1.trans_lt ENNReal.one_lt_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    have hq_le1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq1
    have hnot : ¬ (1 ≤ q) ∨ q = 1 := by
      rcases eq_or_lt_of_le hq1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl hlt.not_ge
    rcases hnot with hnot | rfl
    · simp only [hnot, ↓reduceIte]
      have hmeas_f : AEStronglyMeasurable
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) TauCeti.multHaar :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
          (measurable_netMean f M)).aestronglyMeasurable
      have hmeas_g : AEStronglyMeasurable
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean g M t) TauCeti.multHaar :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
          (measurable_netMean g M)).aestronglyMeasurable
      have hmeas_fg : AEStronglyMeasurable
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (f + g) M t)
          TauCeti.multHaar :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
          (measurable_netMean (f + g) M)).aestronglyMeasurable
      rw [eNetNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hmeas_fg,
        eNetNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hmeas_f,
        eNetNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hmeas_g]
      simp only [eNorm_eq_self]
      have hint_le : ∫⁻ t, (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (f + g) M t) ^ q.toReal
            ∂TauCeti.multHaar ≤
          ∫⁻ t, (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) ^ q.toReal
            ∂TauCeti.multHaar +
          ∫⁻ t, (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean g M t) ^ q.toReal
            ∂TauCeti.multHaar := by
        rw [← lintegral_add_left (by fun_prop)]
        refine lintegral_mono fun t ↦ ?_
        have hmul : ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (f + g) M t ≤
            ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t +
              ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean g M t := by
          rw [← mul_add]
          gcongr
          exact netMean_add_le hf hg t
        exact (ENNReal.rpow_le_rpow hmul hq_pos.le).trans
          (ENNReal.rpow_add_le_add_rpow _ _ hq_pos.le hq_le1)
      set A := ∫⁻ t, (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) ^ q.toReal
        ∂TauCeti.multHaar
      set B := ∫⁻ t, (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean g M t) ^ q.toReal
        ∂TauCeti.multHaar
      have hAB : (A + B) ^ (1 / q.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (1 / q.toReal - 1)) *
            (A ^ (1 / q.toReal) + B ^ (1 / q.toReal)) := by
        have h1q : 1 ≤ 1 / q.toReal := one_le_one_div hq_pos hq_le1
        have h2 : (A + B) ^ (1 / q.toReal) ≤
            (2 : ℝ≥0∞) ^ (1 / q.toReal - 1) * (A ^ (1 / q.toReal) + B ^ (1 / q.toReal)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow A B h1q
        rwa [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_rpow_of_pos zero_lt_two] at h2
      exact (ENNReal.rpow_le_rpow hint_le (one_div_pos.2 hq_pos).le).trans hAB
    · simp only [le_rfl, ↓reduceIte, one_mul]
      exact eNetNorm_add_le_of_one_le hf hg p le_rfl

theorem memNetSpace_add {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞}
    (hf : MemNetSpace f M p q) (hg : MemNetSpace g M p q) :
    MemNetSpace (f + g) M p q := by
  by_cases hq : q = 0
  · subst hq
    refine ⟨isNetIntegrable_add hf.1 hg.1, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean (f + g) M t)
        TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_netMean (f + g) M)).aestronglyMeasurable
    rw [eNetNorm, eLpNorm_exponent_zero hmeas]
    exact ENNReal.zero_lt_top
  · refine ⟨isNetIntegrable_add hf.1 hg.1, (eNetNorm_quasi_add_le hf.1 hg.1 p hq).trans_lt ?_⟩
    refine ENNReal.mul_lt_top ?_ (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)
    split_ifs <;> simp

theorem memNetSpace_smul (c : ℝ) {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞}
    (hf : MemNetSpace f M p q) : MemNetSpace (c • f) M p q :=
  ⟨isNetIntegrable_smul c hf.1, (eNetNorm_smul c f M p q).symm ▸
    ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem memNetSpace_neg {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞}
    (hf : MemNetSpace f M p q) : MemNetSpace (-f) M p q :=
  ⟨isNetIntegrable_neg hf.1, (eNetNorm_neg f M p q).symm ▸ hf.2⟩

theorem memNetSpace_sub {f g : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞}
    (hf : MemNetSpace f M p q) (hg : MemNetSpace g M p q) :
    MemNetSpace (f - g) M p q := by
  rw [sub_eq_add_neg]
  exact memNetSpace_add hf (memNetSpace_neg hg)

end NetMeanAndNorm

/-! ### 2. Explicit `q = ∞` Supremum Formula, Integral Formula, and Exponent Monotonicity -/

section ExponentAPI

variable {n : ℕ}

/-- Explicit `q = ∞` supremum formula `‖f‖_{N_{p, ∞}(M)} = sup_{t > 0} t ^ (1 / p) f̄(t, M)`. -/
theorem eNetNorm_top (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ))) (p : ℝ≥0∞) :
    eNetNorm f M p ∞ =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t := by
  set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t
  have hmeas : AEStronglyMeasurable F TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean f M)).aestronglyMeasurable
  rw [eNetNorm, eLpNorm_exponent_top hmeas, eLpNormEssSup]
  simp only [eNorm_eq_self]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun t₀ (ht₀ : 0 < t₀) ↦ ?_)
  · filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    exact le_biSup F ht
  · have hp_nonneg : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
    have hsup : F t₀ = ⨆ δ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ (1 / p.toReal)) * F t₀ := by
      have hnb : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
      let _ := hnb
      have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ (1 / p.toReal)))
          (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 1) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ (1 / p.toReal))) 1 :=
          ENNReal.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_rpow_const 1 (1 / p.toReal) (Or.inl one_ne_zero))
        simpa only [Function.comp_def, Real.one_rpow, ENNReal.ofReal_one] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsub : ⨆ δ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ (1 / p.toReal)) = 1 :=
        le_antisymm (iSup₂_le fun δ hδ ↦ ENNReal.ofReal_le_one.2
          (Real.rpow_le_one hδ.1.le hδ.2.le hp_nonneg))
          (le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun δ hδ ↦
            le_biSup (fun x ↦ ENNReal.ofReal (x ^ (1 / p.toReal))) hδ))
      simp_rw [← ENNReal.iSup_mul, hsub, one_mul]
    change F t₀ ≤ essSup F TauCeti.multHaar
    rw [hsup]
    refine iSup₂_le fun δ ⟨hδ0, hδ1⟩ ↦ ?_
    have hδt : 0 < δ * t₀ := mul_pos hδ0 ht₀
    have hlt : δ * t₀ < t₀ := mul_lt_of_lt_one_left ht₀ hδ1
    have hpos : TauCeti.multHaar (Ico (δ * t₀) t₀) ≠ 0 := (TauCeti.multHaar_Ico hδt hlt.le).symm ▸
      (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.log_lt_log hδt hlt))).ne'
    obtain ⟨r, hr, hle⟩ : ∃ r ∈ Ico (δ * t₀) t₀, F r ≤ essSup F TauCeti.multHaar := by
      by_contra! h
      exact hpos (measure_mono_null (fun r hr ↦ (h r hr).not_ge) (ae_iff.1 (ae_le_essSup)))
    refine le_trans ?_ hle
    dsimp only [F]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _),
      ← Real.mul_rpow hδ0.le ht₀.le]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδt.le hr.1 hp_nonneg))
      (netMean_antitone f M hr.2.le) zero_le zero_le

/-- Explicit integral formula for `eNetNorm` when `0 < q < ∞`. -/
theorem eNetNorm_eq_lintegral (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p : ℝ≥0∞) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) :
    eNetNorm f M p q =
      (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) ^ q.toReal *
          ENNReal.ofReal t⁻¹ ∂volume) ^ (1 / q.toReal) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_netMean f M)).aestronglyMeasurable
  rw [eNetNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq hmeas, TauCeti.multHaar_def,
    lintegral_withDensity_eq_lintegral_mul₀ measurable_inv.ennreal_ofReal.aemeasurable
      (by fun_prop)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Pi.mul_apply, eNorm_eq_self, mul_comm]

/-- Pointwise domination constant `C_{p, q} = (q / p) ^ (1 / q)` (`1` for `q = ∞`). -/
@[expose] noncomputable def netPointConst (p : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ∞ then 1 else (q.toReal / p) ^ (1 / q.toReal)

theorem netPointConst_def (p : ℝ) (q : ℝ≥0∞) :
    netPointConst p q = if q = ∞ then 1 else (q.toReal / p) ^ (1 / q.toReal) :=
  rfl

theorem netPointConst_pos {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    0 < netPointConst p q := by
  by_cases hq_top : q = ∞
  · simp [netPointConst, hq_top]
  · simp only [netPointConst, hq_top, ↓reduceIte]
    exact Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hq hq_top) hp) _

/-- Monotonicity of `netMean` bounds `t ^ (1 / p) f̄(t, M) ≤ C_{p, q} ‖f‖_{N_{p, q}(M)}`. -/
theorem netMean_le_const_mul_eNetNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (1 / p)) * netMean f M t ≤
      ENNReal.ofReal (netPointConst p q) * eNetNorm f M (ENNReal.ofReal p) q := by
  have hp_eq : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  by_cases hq_top : q = ∞
  · simp only [netPointConst, hq_top, ↓reduceIte, ENNReal.ofReal_one, one_mul]
    rw [eNetNorm_top, hp_eq]
    exact le_biSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ (1 / p)) * netMean f M s) ht
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    have hq_pow_pos : 0 < q.toReal / p := div_pos hr hp
    rw [eNetNorm_eq_lintegral f M (ENNReal.ofReal p) hq hq_top, hp_eq]
    have hmono : (ENNReal.ofReal (t ^ (1 / p)) * netMean f M t) ^ q.toReal *
          ENNReal.ofReal (p / q.toReal) ≤
        ∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal (s ^ (1 / p)) * netMean f M s) ^ q.toReal *
            ENNReal.ofReal s⁻¹ ∂volume := by
      have hint_s : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (q.toReal / p - 1)) ∂volume =
          ENNReal.ofReal (p / q.toReal * t ^ (q.toReal / p)) := by
        have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt
            (fun u : ℝ ↦ p / q.toReal * u ^ (q.toReal / p)) (s ^ (q.toReal / p - 1)) s := by
          intro s hs
          have h1 := (Real.hasDerivAt_rpow_const (p := q.toReal / p) (Or.inl hs.1.ne')).const_mul
            (p / q.toReal)
          convert h1 using 1
          field_simp
        have hcont : ContinuousOn (fun u : ℝ ↦ p / q.toReal * u ^ (q.toReal / p)) (Icc 0 t) :=
          continuousOn_const.mul (continuousOn_id.rpow_const fun s _ ↦ Or.inr hq_pow_pos.le)
        have ht0 : Tendsto (fun u : ℝ ↦ p / q.toReal * u ^ (q.toReal / p))
            (𝓝[>] 0) (𝓝 (p / q.toReal * (0 : ℝ) ^ (q.toReal / p))) :=
          (hcont 0 (left_mem_Icc.2 ht.le)).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self))
        have htt : Tendsto (fun u : ℝ ↦ p / q.toReal * u ^ (q.toReal / p))
            (𝓝[<] t) (𝓝 (p / q.toReal * t ^ (q.toReal / p))) :=
          (hcont t (right_mem_Icc.2 ht.le)).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self))
        have hint_on : IntervalIntegrable (fun s : ℝ ↦ s ^ (q.toReal / p - 1)) volume 0 t :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hint_val : ∫ s in (0 : ℝ)..t, s ^ (q.toReal / p - 1) =
            p / q.toReal * t ^ (q.toReal / p) - p / q.toReal * (0 : ℝ) ^ (q.toReal / p) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hderiv hint_on ht0 htt
        rw [Real.zero_rpow hq_pow_pos.ne', mul_zero, sub_zero] at hint_val
        have hint_ioo : IntegrableOn (fun s : ℝ ↦ s ^ (q.toReal / p - 1)) (Ioo 0 t) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 hint_on
        rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
            ((ae_restrict_iff' measurableSet_Ioo).2
              (Eventually.of_forall fun s (hs : s ∈ Ioo (0 : ℝ) t) ↦
                Real.rpow_nonneg hs.1.le _)),
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.le, hint_val]
      calc (ENNReal.ofReal (t ^ (1 / p)) * netMean f M t) ^ q.toReal * ENNReal.ofReal (p / q.toReal)
          = netMean f M t ^ q.toReal * ENNReal.ofReal (p / q.toReal * t ^ (q.toReal / p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
              ← Real.rpow_mul ht.le, one_div_mul_eq_div,
              mul_comm (ENNReal.ofReal (t ^ (q.toReal / p))),
              mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
              mul_comm (t ^ (q.toReal / p))]
        _ = ∫⁻ s in Ioo (0 : ℝ) t,
              netMean f M t ^ q.toReal * ENNReal.ofReal (s ^ (q.toReal / p - 1)) ∂volume := by
            rw [← hint_s, lintegral_const_mul _ (by fun_prop)]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t,
              (ENNReal.ofReal (s ^ (1 / p)) * netMean f M s) ^ q.toReal *
                ENNReal.ofReal s⁻¹ ∂volume := by
            refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun s hs ↦ ?_)
            have hs0 : 0 < s := hs.1
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _),
              ← Real.rpow_mul hs0.le, one_div_mul_eq_div,
              mul_comm (ENNReal.ofReal (s ^ (q.toReal / p))),
              mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
              ← Real.rpow_neg_one s, ← Real.rpow_add hs0, sub_eq_add_neg]
            gcongr
            exact netMean_antitone f M hs.2.le
        _ ≤ ∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal (s ^ (1 / p)) * netMean f M s) ^ q.toReal *
                ENNReal.ofReal s⁻¹ ∂volume :=
            lintegral_mono_set Ioo_subset_Ioi_self
    have hrpow := ENNReal.rpow_le_rpow hmono (one_div_pos.2 hr).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (div_pos hp hr)] at hrpow
    have hmul := mul_le_mul_left hrpow (ENNReal.ofReal ((q.toReal / p) ^ (1 / q.toReal)))
    have hdiv1 : (p / q.toReal) * (q.toReal / p) = 1 := by field_simp
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hp.le hr.le) _),
      ← Real.mul_rpow (div_nonneg hp.le hr.le) (div_nonneg hr.le hp.le),
      hdiv1, Real.one_rpow, ENNReal.ofReal_one, mul_one,
      mul_comm _ (ENNReal.ofReal ((q.toReal / p) ^ (1 / q.toReal)))] at hmul
    simpa [netPointConst, hq_top] using hmul

/-- Exponent monotonicity `N_{p, σ}(M) ↪ N_{p, q}(M)` for `0 < p < ∞` and `0 < σ ≤ q ≤ ∞`. -/
theorem eNetNorm_le_const_mul_eNetNorm_of_le (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    {p : ℝ} (hp : 0 < p) {σ q : ℝ≥0∞} (hσ : σ ≠ 0) (hσq : σ ≤ q) :
    eNetNorm f M (ENNReal.ofReal p) q ≤
      ENNReal.ofReal (netPointConst p σ ^ (1 - σ.toReal / q.toReal)) *
        eNetNorm f M (ENNReal.ofReal p) σ := by
  by_cases hq_top : q = ∞
  · subst hq_top
    simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one]
    rw [eNetNorm_top, ENNReal.toReal_ofReal hp.le]
    exact iSup₂_le fun t ht ↦ netMean_le_const_mul_eNetNorm f M hp hσ ht
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hσ) hσq).ne'
    have hσ_top : σ ≠ ∞ := (hσq.trans_lt (lt_top_iff_ne_top.2 hq_top)).ne
    have hσ_pos : 0 < σ.toReal := ENNReal.toReal_pos hσ hσ_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hσq_real : σ.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hσq
    have hdiff : 0 ≤ q.toReal - σ.toReal := sub_nonneg.2 hσq_real
    have hp_eq : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    set F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (1 / p)) * netMean f M t
    set Nσ := eNetNorm f M (ENNReal.ofReal p) σ
    have hpt : ∀ t > 0, F t ≤ ENNReal.ofReal (netPointConst p σ) * Nσ :=
      fun t ht ↦ netMean_le_const_mul_eNetNorm f M hp hσ ht
    rw [eNetNorm_eq_lintegral f M (ENNReal.ofReal p) hq0 hq_top, hp_eq]
    have hint : ∫⁻ t in Ioi (0 : ℝ), F t ^ q.toReal * ENNReal.ofReal t⁻¹ ∂volume ≤
        (ENNReal.ofReal (netPointConst p σ) * Nσ) ^ (q.toReal - σ.toReal) *
          ∫⁻ t in Ioi (0 : ℝ), F t ^ σ.toReal * ENNReal.ofReal t⁻¹ ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun t ht ↦ ?_)
      have hsplit : F t ^ q.toReal = F t ^ (q.toReal - σ.toReal) * F t ^ σ.toReal := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hσ_pos.le, sub_add_cancel]
      rw [hsplit, mul_assoc]
      gcongr
      exact hpt t ht
    have hrpow := ENNReal.rpow_le_rpow hint (one_div_pos.2 hq_pos).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq_pos).le, ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hdiff (one_div_pos.2 hq_pos).le)] at hrpow
    have h_int_σ : (∫⁻ t in Ioi (0 : ℝ), F t ^ σ.toReal * ENNReal.ofReal t⁻¹ ∂volume) ^
          (1 / q.toReal) = Nσ ^ (σ.toReal / q.toReal) := by
      have h1 := eNetNorm_eq_lintegral f M (ENNReal.ofReal p) hσ hσ_top
      rw [hp_eq] at h1
      change Nσ = (∫⁻ t in Ioi (0 : ℝ), F t ^ σ.toReal * ENNReal.ofReal t⁻¹ ∂volume) ^
        (1 / σ.toReal) at h1
      have hexp : (1 / σ.toReal) * (σ.toReal / q.toReal) = 1 / q.toReal := by field_simp
      rw [h1, ← ENNReal.rpow_mul, hexp]
    rw [h_int_σ, mul_assoc (ENNReal.ofReal (netPointConst p σ) ^ _),
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hdiff
        (one_div_pos.2 hq_pos).le) (div_nonneg hσ_pos.le hq_pos.le)] at hrpow
    have hexp1 : (q.toReal - σ.toReal) * (1 / q.toReal) + σ.toReal / q.toReal = 1 := by
      field_simp; ring
    have hexp2 : (q.toReal - σ.toReal) * (1 / q.toReal) = 1 - σ.toReal / q.toReal := by
      field_simp
    rw [hexp1, ENNReal.rpow_one, hexp2, ENNReal.ofReal_rpow_of_pos (netPointConst_pos hp hσ)]
      at hrpow
    exact hrpow

end ExponentAPI

/-! ### 3. Canonical Nets (`dyadicCubeNet`, `axisCubeNet`), Integrability, and Definiteness -/

section CanonicalNets

variable (n : ℕ)

/-- The net of all half-open dyadic cubes in `ℝⁿ`. -/
@[expose] def dyadicCubeNet : Set (Set (Fin n → ℝ)) :=
  { e | ∃ (m : ℤ) (k : Fin n → ℤ), e = TauCeti.dyadicCube m k }

/-- The net of all half-open axis-parallel cubes in `ℝⁿ`. -/
@[expose] def axisCubeNet : Set (Set (Fin n → ℝ)) :=
  { e | ∃ (a : Fin n → ℝ) (L : ℝ), 0 < L ∧ e = axisCube a L }

theorem dyadicCubeNet_def :
    dyadicCubeNet n = { e | ∃ (m : ℤ) (k : Fin n → ℤ), e = TauCeti.dyadicCube m k } :=
  rfl

theorem axisCubeNet_def :
    axisCubeNet n = { e | ∃ (a : Fin n → ℝ) (L : ℝ), 0 < L ∧ e = axisCube a L } :=
  rfl

variable {n}

theorem dyadicCube_mem_dyadicCubeNet (m : ℤ) (k : Fin n → ℤ) :
    TauCeti.dyadicCube m k ∈ dyadicCubeNet n :=
  ⟨m, k, rfl⟩

theorem axisCube_mem_axisCubeNet (a : Fin n → ℝ) {L : ℝ} (hL : 0 < L) :
    axisCube a L ∈ axisCubeNet n :=
  ⟨a, L, hL, rfl⟩

/-- Every dyadic cube is a half-open axis-parallel cube. -/
theorem dyadicCube_eq_axisCube (m : ℤ) (k : Fin n → ℤ) :
    TauCeti.dyadicCube m k = axisCube (fun i ↦ (k i : ℝ) * 2 ^ m) (2 ^ m) := by
  rw [TauCeti.dyadicCube_eq_pi, axisCube_def]
  ext x
  simp only [Set.mem_univ_pi, mem_Ico, add_one_mul]

/-- The dyadic cube net is contained in the axis-parallel cube net. -/
theorem dyadicCubeNet_subset_axisCubeNet : dyadicCubeNet n ⊆ axisCubeNet n := by
  rintro _ ⟨m, k, rfl⟩
  rw [dyadicCube_eq_axisCube]
  exact axisCube_mem_axisCubeNet _ (zpow_pos two_pos m)

/-- Every half-open axis-parallel cube is contained in a closed ball centered at `0`. -/
theorem axisCube_subset_closedBall (a : Fin n → ℝ) (L : ℝ) :
    axisCube a L ⊆ closedBall (0 : Fin n → ℝ) (∑ i : Fin n, max |a i| |a i + L|) := by
  intro x hx
  rw [mem_axisCube] at hx
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hsum : max |a i| |a i + L| ≤ ∑ j : Fin n, max |a j| |a j + L| :=
    Finset.single_le_sum (f := fun j : Fin n ↦ max |a j| |a j + L|)
      (fun j _ ↦ le_max_of_le_left (abs_nonneg _)) (Finset.mem_univ i)
  exact (abs_le_max_abs_abs (hx i).1 (hx i).2.le).trans hsum

/-- Every half-open axis-parallel cube is bounded in `Fin n → ℝ`. -/
theorem isBounded_axisCube (a : Fin n → ℝ) (L : ℝ) : Bornology.IsBounded (axisCube a L) :=
  Metric.isBounded_closedBall.subset (axisCube_subset_closedBall a L)

/-- Any locally integrable function is `M`-integrable whenever `M ⊆ axisCubeNet n`. -/
theorem LocallyIntegrable.isNetIntegrable {f : (Fin n → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume) {M : Set (Set (Fin n → ℝ))} (hM : M ⊆ axisCubeNet n) :
    IsNetIntegrable f M := by
  refine ⟨hf.aestronglyMeasurable, fun e he ↦ ?_⟩
  obtain ⟨a, L, _, rfl⟩ := hM he
  exact (hf.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set
    (axisCube_subset_closedBall a L)

/-- Every bounded set in `Fin n → ℝ` is covered by finitely many level-`0` dyadic cubes. -/
theorem exists_finset_subset_iUnion_dyadicCube {s : Set (Fin n → ℝ)} (hs : Bornology.IsBounded s) :
    ∃ K : Finset (Fin n → ℤ), s ⊆ ⋃ k ∈ K, TauCeti.dyadicCube 0 k := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ) |>.1 hs
  set N : ℤ := ⌈max R 0⌉
  refine ⟨Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-N) N, fun x hx ↦ ?_⟩
  refine Set.mem_iUnion₂.2 ⟨TauCeti.dyadicIndex 0 x, ?_, TauCeti.mem_dyadicCube_dyadicIndex 0 x⟩
  refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
  have hxi : |x i| ≤ R := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 (hR hx))
  have hN : R ≤ N := (le_max_left R 0).trans (Int.le_ceil _)
  rw [TauCeti.dyadicIndex_apply, zpow_zero, div_one]
  exact ⟨Int.le_floor.2 (by rw [Int.cast_neg]; linarith [neg_abs_le (x i)]),
    Int.floor_le_iff.2 (by linarith [le_abs_self (x i)])⟩

/-- For any net `M` with `dyadicCubeNet n ⊆ M ⊆ axisCubeNet n`, `M`-integrability is equivalent
to local integrability. -/
theorem isNetIntegrable_iff_locallyIntegrable {f : (Fin n → ℝ) → ℝ}
    {M : Set (Set (Fin n → ℝ))} (hlo : dyadicCubeNet n ⊆ M) (hhi : M ⊆ axisCubeNet n) :
    IsNetIntegrable f M ↔ LocallyIntegrable f volume := by
  refine ⟨fun hf ↦ locallyIntegrable_iff.2 fun K hK ↦ ?_,
    fun hf ↦ LocallyIntegrable.isNetIntegrable hf hhi⟩
  obtain ⟨C, hC⟩ := exists_finset_subset_iUnion_dyadicCube hK.isBounded
  have hint : IntegrableOn f (⋃ k ∈ C, TauCeti.dyadicCube 0 k) volume :=
    integrableOn_finset_iUnion.2 fun k _ ↦ hf.2 _ (hlo (dyadicCube_mem_dyadicCubeNet 0 k))
  exact hint.mono_set hC

theorem isNetIntegrable_dyadicCubeNet_iff {f : (Fin n → ℝ) → ℝ} :
    IsNetIntegrable f (dyadicCubeNet n) ↔ LocallyIntegrable f volume :=
  isNetIntegrable_iff_locallyIntegrable Subset.rfl dyadicCubeNet_subset_axisCubeNet

theorem isNetIntegrable_axisCubeNet_iff {f : (Fin n → ℝ) → ℝ} :
    IsNetIntegrable f (axisCubeNet n) ↔ LocallyIntegrable f volume :=
  isNetIntegrable_iff_locallyIntegrable dyadicCubeNet_subset_axisCubeNet Subset.rfl

/-- A locally integrable function whose integral vanishes on every dyadic cube is `0` a.e. -/
theorem ae_eq_zero_of_forall_dyadicCube_integral_eq_zero {f : (Fin n → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume)
    (havg : ∀ (m : ℤ) (k : Fin n → ℤ), ∫ x in TauCeti.dyadicCube m k, f x = 0) :
    f =ᵐ[volume] 0 := by
  have hunit : ∀ k₀ : Fin n → ℤ, ∀ᵐ x ∂volume, x ∈ TauCeti.dyadicCube 0 k₀ → f x = 0 := by
    intro k₀
    set Q₀ := TauCeti.dyadicCube 0 k₀
    have hQ₀_meas : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube 0 k₀
    have hfQ₀ : IntegrableOn f Q₀ volume := by
      dsimp only [Q₀]
      rw [dyadicCube_eq_axisCube]
      exact (hf.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set
        (axisCube_subset_closedBall _ _)
    have hfQ₀_fin : ∫⁻ y in Q₀, ENNReal.ofReal |f y| ∂volume < ∞ := by
      have hfin := hfQ₀.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      simpa [Real.eNorm_eq_ofReal_abs] using hfin
    set gp : (Fin n → ℝ) → ℝ≥0∞ := Q₀.indicator fun y ↦ ENNReal.ofReal (max (f y) 0)
    set gm : (Fin n → ℝ) → ℝ≥0∞ := Q₀.indicator fun y ↦ ENNReal.ofReal (max (-f y) 0)
    have hfaem : AEMeasurable f volume := hf.aestronglyMeasurable.aemeasurable
    have hgp_meas : AEMeasurable gp volume :=
      (hfaem.max aemeasurable_const).ennreal_ofReal.indicator hQ₀_meas
    have hgm_meas : AEMeasurable gm volume :=
      (hfaem.neg.max aemeasurable_const).ennreal_ofReal.indicator hQ₀_meas
    have hgp_fin : ∫⁻ x, gp x ∂volume ≠ ∞ := by
      rw [lintegral_indicator hQ₀_meas]
      refine (setLIntegral_mono_ae (g := fun y ↦ ENNReal.ofReal |f y|)
        hfaem.norm.ennreal_ofReal.restrict
        (Eventually.of_forall fun y _ ↦
          ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _)))).trans_lt
        hfQ₀_fin |>.ne
    have hgm_fin : ∫⁻ x, gm x ∂volume ≠ ∞ := by
      rw [lintegral_indicator hQ₀_meas]
      refine (setLIntegral_mono_ae (g := fun y ↦ ENNReal.ofReal |f y|)
        hfaem.norm.ennreal_ofReal.restrict
        (Eventually.of_forall fun y _ ↦
          ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _)))).trans_lt
        hfQ₀_fin |>.ne
    have hgp_loc : LocallyIntegrable gp volume := Integrable.locallyIntegrable
      ⟨hgp_meas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hgp_fin.lt_top⟩
    have hgm_loc : LocallyIntegrable gm volume := Integrable.locallyIntegrable
      ⟨hgm_meas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hgm_fin.lt_top⟩
    filter_upwards [TauCeti.ae_tendsto_setLAverage_dyadicCube hgp_loc,
      TauCeti.ae_tendsto_setLAverage_dyadicCube hgm_loc] with x hxp hxm hxQ₀
    have hev : (fun m : ℤ ↦ ⨍⁻ y in TauCeti.dyadicCube m (TauCeti.dyadicIndex m x), gp y ∂volume)
        =ᶠ[atBot]
        fun m : ℤ ↦ ⨍⁻ y in TauCeti.dyadicCube m (TauCeti.dyadicIndex m x), gm y ∂volume := by
      refine eventually_atBot.2 ⟨0, fun m hm ↦ ?_⟩
      set Q := TauCeti.dyadicCube m (TauCeti.dyadicIndex m x)
      have hQ_sub : Q ⊆ Q₀ := by
        have hxQ : x ∈ Q := TauCeti.mem_dyadicCube_dyadicIndex m x
        have hsub := TauCeti.dyadicCube_subset_dyadicCube hm hxQ
        rwa [TauCeti.mem_dyadicCube.1 hxQ₀] at hsub
      have hQ_meas : MeasurableSet Q := TauCeti.measurableSet_dyadicCube m _
      have hfQ : IntegrableOn f Q volume := hfQ₀.mono_set hQ_sub
      have hint_eq : ∫ y in Q, max (f y) 0 = ∫ y in Q, max (-f y) 0 := by
        have hsub_eq : (∫ y in Q, max (f y) 0) - (∫ y in Q, max (-f y) 0) = ∫ y in Q, f y := by
          rw [← integral_sub hfQ.pos_part hfQ.neg_part]
          refine setIntegral_congr_fun hQ_meas fun y _ ↦ ?_
          exact max_zero_sub_max_neg_zero_eq_self (f y)
        rw [havg m _] at hsub_eq
        exact sub_eq_zero.1 hsub_eq
      have hlint_eq : ∫⁻ y in Q, gp y ∂volume = ∫⁻ y in Q, gm y ∂volume := by
        have hgpQ : ∫⁻ y in Q, gp y ∂volume = ∫⁻ y in Q, ENNReal.ofReal (max (f y) 0) ∂volume :=
          setLIntegral_congr_fun hQ_meas fun y hy ↦ indicator_of_mem (hQ_sub hy) _
        have hgmQ : ∫⁻ y in Q, gm y ∂volume = ∫⁻ y in Q, ENNReal.ofReal (max (-f y) 0) ∂volume :=
          setLIntegral_congr_fun hQ_meas fun y hy ↦ indicator_of_mem (hQ_sub hy) _
        rw [hgpQ, hgmQ, ← ofReal_integral_eq_lintegral_ofReal hfQ.pos_part
          (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)),
          ← ofReal_integral_eq_lintegral_ofReal hfQ.neg_part
          (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)), hint_eq]
      simp only [setLAverage_eq]
      dsimp only [Q] at hlint_eq
      rw [hlint_eq]
    have hval : gp x = gm x := tendsto_nhds_unique (hxp.congr' hev) hxm
    simp only [gp, gm, indicator_of_mem hxQ₀] at hval
    by_contra hfx
    rcases lt_or_gt_of_ne hfx with hlt | hgt
    · have h1 : ENNReal.ofReal (max (f x) 0) = 0 :=
        ENNReal.ofReal_eq_zero.2 (max_le hlt.le le_rfl)
      have h2 : 0 < ENNReal.ofReal (max (-f x) 0) :=
        ENNReal.ofReal_pos.2 (lt_max_of_lt_left (neg_pos.2 hlt))
      exact h2.ne (h1.symm.trans hval)
    · have h1 : 0 < ENNReal.ofReal (max (f x) 0) :=
        ENNReal.ofReal_pos.2 (lt_max_of_lt_left hgt)
      have h2 : ENNReal.ofReal (max (-f x) 0) = 0 :=
        ENNReal.ofReal_eq_zero.2 (max_le (neg_nonpos.2 hgt.le) le_rfl)
      exact h1.ne' (hval.trans h2)
  have hall : ∀ᵐ x ∂volume, ∀ k₀ : Fin n → ℤ, x ∈ TauCeti.dyadicCube 0 k₀ → f x = 0 :=
    ae_all_iff.2 hunit
  filter_upwards [hall] with x hx
  exact hx (TauCeti.dyadicIndex 0 x) (TauCeti.mem_dyadicCube_dyadicIndex 0 x)

/-- If `dyadicCubeNet n ⊆ M`, `0 < p ≤ ∞`, and `0 < q ≤ ∞`, then `‖f‖_{N_{p, q}(M)} = 0` iff
`f = 0` a.e. -/
theorem eNetNorm_eq_zero_iff {f : (Fin n → ℝ) → ℝ} {M : Set (Set (Fin n → ℝ))}
    (hlo : dyadicCubeNet n ⊆ M) (hf : LocallyIntegrable f volume)
    {p q : ℝ≥0∞} (_hp : p ≠ 0) (hq : q ≠ 0) :
    eNetNorm f M p q = 0 ↔ f =ᵐ[volume] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ (eNetNorm_congr_ae hae M p q).trans (eNetNorm_zero M p q)⟩
  have hmean0 : ∀ t > 0, netMean f M t = 0 := by
    intro t ht
    by_cases hq_top : q = ∞
    · rw [hq_top, eNetNorm_top] at h0
      have hti : ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t = 0 :=
        le_antisymm (h0 ▸ le_biSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ (1 / p.toReal)) * netMean f M s)
          ht) zero_le
      rcases mul_eq_zero.1 hti with hpow | hm
      · exfalso
        have hp_pos : 0 < t ^ (1 / p.toReal) := Real.rpow_pos_of_pos ht _
        exact (ENNReal.ofReal_pos.2 hp_pos).ne' hpow
      · exact hm
    · rw [eNetNorm, eLpNorm_eq_zero_iff hq] at h0
      have hpos_meas : TauCeti.multHaar (Ioo (0 : ℝ) t) ≠ 0 := by
        have hsub : Ico (t / 2) t ⊆ Ioo 0 t := fun s hs ↦ ⟨(half_pos ht).trans_le hs.1, hs.2⟩
        intro hnull
        have h0' := measure_mono_null hsub hnull
        rw [TauCeti.multHaar_Ico (half_pos ht) (half_lt_self ht).le] at h0'
        have hlog : 0 < Real.log t - Real.log (t / 2) :=
          sub_pos.2 (Real.log_lt_log (half_pos ht) (half_lt_self ht))
        exact (ENNReal.ofReal_pos.2 hlog).ne' h0'
      obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Ioo (0 : ℝ) t,
          ENNReal.ofReal (s ^ (1 / p.toReal)) * netMean f M s = 0 := by
        by_contra! h
        exact hpos_meas (measure_mono_null (fun s hs ↦ h s hs) h0)
      have hms : netMean f M s = 0 := by
        rcases mul_eq_zero.1 hs0 with hpow | hm
        · exact ((ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs.1 _)).ne' hpow).elim
        · exact hm
      exact le_antisymm ((netMean_antitone f M hs.2.le).trans hms.le) zero_le
  refine ae_eq_zero_of_forall_dyadicCube_integral_eq_zero hf fun m k ↦ ?_
  set Q := TauCeti.dyadicCube m k
  have hvol_pos : (0 : ℝ) < (2 ^ m) ^ n := pow_pos (zpow_pos two_pos m) n
  have hvol : volume Q = ENNReal.ofReal ((2 ^ m) ^ n) := by
    simpa using TauCeti.volume_dyadicCube m k
  have hle := le_netMean_of_mem (f := f) (hlo (dyadicCube_mem_dyadicCubeNet m k)) hvol.symm.le
  rw [hmean0 ((2 ^ m) ^ n) hvol_pos, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hle
  rcases hle with hint0 | htop
  · rwa [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at hint0
  · rw [hvol] at htop
    exact (ENNReal.ofReal_ne_top htop).elim

end CanonicalNets

/-! ### 4. Ambient Space, Normed Space Structure (`1 ≤ q`), and `CompatibleCouple` -/

section BanachAndCouple

variable (n : ℕ) (M : Set (Set (Fin n → ℝ)))

/-- Ambient real vector space of a.e.-equivalence classes of `M`-integrable functions on `ℝⁿ`. -/
@[ext]
structure NetAmbient : Type _ where
  /-- Underlying `AEEqFun` equivalence class. -/
  toAEEqFun : (Fin n → ℝ) →ₘ[volume] ℝ
  /-- Proof that the function is integrable on every set in `M`. -/
  isNetIntegrable' : IsNetIntegrable toAEEqFun M

namespace NetAmbient

variable {n M}

theorem isNetIntegrable (f : NetAmbient n M) : IsNetIntegrable f.toAEEqFun M :=
  f.isNetIntegrable'

noncomputable instance : Zero (NetAmbient n M) where
  zero := ⟨0, isNetIntegrable_congr_ae AEEqFun.coeFn_zero.symm (isNetIntegrable_zero M)⟩

noncomputable instance : Add (NetAmbient n M) where
  add f g := ⟨f.toAEEqFun + g.toAEEqFun,
    isNetIntegrable_congr_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).symm
      (isNetIntegrable_add f.isNetIntegrable g.isNetIntegrable)⟩

noncomputable instance : Neg (NetAmbient n M) where
  neg f := ⟨-f.toAEEqFun,
    isNetIntegrable_congr_ae (AEEqFun.coeFn_neg f.toAEEqFun).symm
      (isNetIntegrable_neg f.isNetIntegrable)⟩

noncomputable instance : Sub (NetAmbient n M) where
  sub f g := ⟨f.toAEEqFun - g.toAEEqFun,
    isNetIntegrable_congr_ae (AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun).symm
      (isNetIntegrable_sub f.isNetIntegrable g.isNetIntegrable)⟩

noncomputable instance : SMul ℝ (NetAmbient n M) where
  smul c f := ⟨c • f.toAEEqFun,
    isNetIntegrable_congr_ae (AEEqFun.coeFn_smul c f.toAEEqFun).symm
      (isNetIntegrable_smul c f.isNetIntegrable)⟩

noncomputable instance : SMul ℕ (NetAmbient n M) := ⟨nsmulRec⟩

noncomputable instance : SMul ℤ (NetAmbient n M) := ⟨zsmulRec⟩

noncomputable instance : AddCommGroup (NetAmbient n M) where
  add_assoc a b c := NetAmbient.ext (add_assoc a.toAEEqFun b.toAEEqFun c.toAEEqFun)
  zero_add a := NetAmbient.ext (zero_add a.toAEEqFun)
  add_zero a := NetAmbient.ext (add_zero a.toAEEqFun)
  neg_add_cancel a := NetAmbient.ext (neg_add_cancel a.toAEEqFun)
  add_comm a b := NetAmbient.ext (add_comm a.toAEEqFun b.toAEEqFun)
  sub_eq_add_neg a b := NetAmbient.ext (sub_eq_add_neg a.toAEEqFun b.toAEEqFun)
  nsmul := (· • ·)
  zsmul := (· • ·)

noncomputable instance : Module ℝ (NetAmbient n M) where
  one_smul a := NetAmbient.ext (one_smul ℝ a.toAEEqFun)
  mul_smul c d a := NetAmbient.ext (mul_smul c d a.toAEEqFun)
  smul_zero c := NetAmbient.ext (smul_zero c)
  smul_add c a b := NetAmbient.ext (smul_add c a.toAEEqFun b.toAEEqFun)
  add_smul c d a := NetAmbient.ext (add_smul c d a.toAEEqFun)
  zero_smul a := NetAmbient.ext (zero_smul ℝ a.toAEEqFun)

theorem toAEEqFun_injective : Function.Injective (toAEEqFun (n := n) (M := M)) :=
  fun _ _ h ↦ NetAmbient.ext h

@[simp] theorem toAEEqFun_zero : (0 : NetAmbient n M).toAEEqFun = 0 := rfl

@[simp] theorem toAEEqFun_add (f g : NetAmbient n M) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := rfl

@[simp] theorem toAEEqFun_neg (f : NetAmbient n M) : (-f).toAEEqFun = -f.toAEEqFun := rfl

@[simp] theorem toAEEqFun_sub (f g : NetAmbient n M) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := rfl

@[simp] theorem toAEEqFun_smul (c : ℝ) (f : NetAmbient n M) :
    (c • f).toAEEqFun = c • f.toAEEqFun := rfl

/-- Construct an element of `NetAmbient n M` from an `M`-integrable function. -/
@[expose] noncomputable def ofFun (f : (Fin n → ℝ) → ℝ) (hf : IsNetIntegrable f M) :
    NetAmbient n M :=
  ⟨AEEqFun.mk f hf.1, isNetIntegrable_congr_ae (AEEqFun.coeFn_mk f hf.1).symm hf⟩

theorem coeFn_ofFun (f : (Fin n → ℝ) → ℝ) (hf : IsNetIntegrable f M) :
    ((ofFun f hf).toAEEqFun : (Fin n → ℝ) → ℝ) =ᵐ[volume] f :=
  AEEqFun.coeFn_mk f hf.1

/-- Weak dyadic-average evaluation map `f ↦ (∫_{Q^m_k} f)_{m, k}` giving `NetAmbient n M` a
Hausdorff topological vector space structure whenever `dyadicCubeNet n ⊆ M`. -/
@[expose] noncomputable def dyadicAvgEval (f : NetAmbient n M) (p : ℤ × (Fin n → ℤ)) : ℝ :=
  ∫ x in TauCeti.dyadicCube p.1 p.2, f.toAEEqFun x

noncomputable instance instTopologicalSpace : TopologicalSpace (NetAmbient n M) :=
  TopologicalSpace.induced (dyadicAvgEval (n := n) (M := M)) Pi.topologicalSpace

theorem dyadicAvgEval_add (hlo : dyadicCubeNet n ⊆ M) (f g : NetAmbient n M) :
    dyadicAvgEval (f + g) = dyadicAvgEval f + dyadicAvgEval g := by
  ext p
  simp only [dyadicAvgEval, Pi.add_apply, toAEEqFun_add]
  have hf := f.isNetIntegrable.2 _ (hlo (dyadicCube_mem_dyadicCubeNet p.1 p.2))
  have hg := g.isNetIntegrable.2 _ (hlo (dyadicCube_mem_dyadicCubeNet p.1 p.2))
  rw [setIntegral_congr_ae (TauCeti.measurableSet_dyadicCube p.1 p.2)
    ((AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).mono fun _ hx _ ↦ hx)]
  exact integral_add hf hg

theorem dyadicAvgEval_smul (c : ℝ) (f : NetAmbient n M) :
    dyadicAvgEval (c • f) = c • dyadicAvgEval f := by
  ext p
  simp only [dyadicAvgEval, Pi.smul_apply, smul_eq_mul, toAEEqFun_smul]
  rw [setIntegral_congr_ae (TauCeti.measurableSet_dyadicCube p.1 p.2)
    ((AEEqFun.coeFn_smul c f.toAEEqFun).mono fun _ hx _ ↦ hx)]
  exact integral_const_mul c _

/-- Weak dyadic-average topology makes `NetAmbient n M` a continuous-addition space when
`dyadicCubeNet n ⊆ M`. -/
theorem continuousAdd (hlo : dyadicCubeNet n ⊆ M) : ContinuousAdd (NetAmbient n M) :=
  ⟨continuous_induced_rng.2 <| by
    have hdom : Continuous (dyadicAvgEval (n := n) (M := M)) := continuous_induced_dom
    exact ((hdom.comp continuous_fst).add (hdom.comp continuous_snd)).congr fun p ↦
      (dyadicAvgEval_add hlo p.1 p.2).symm⟩

/-- Weak dyadic-average topology makes `NetAmbient n M` a continuous-scalar-multiplication space
when `dyadicCubeNet n ⊆ M`. -/
theorem continuousSMul : ContinuousSMul ℝ (NetAmbient n M) :=
  ⟨continuous_induced_rng.2 <| by
    have hdom : Continuous (dyadicAvgEval (n := n) (M := M)) := continuous_induced_dom
    exact (continuous_fst.smul (hdom.comp continuous_snd)).congr fun p ↦
      (dyadicAvgEval_smul p.1 p.2).symm⟩

/-- Any `M`-integrable function is locally integrable whenever `dyadicCubeNet n ⊆ M`. -/
theorem locallyIntegrable_of_isNetIntegrable {f : (Fin n → ℝ) → ℝ}
    (hlo : dyadicCubeNet n ⊆ M) (hf : IsNetIntegrable f M) : LocallyIntegrable f volume :=
  isNetIntegrable_dyadicCubeNet_iff.1 ⟨hf.1, fun e he ↦ hf.2 e (hlo he)⟩

/-- Weak dyadic-average topology on `NetAmbient n M` is Hausdorff when `dyadicCubeNet n ⊆ M`. -/
theorem t2Space (hlo : dyadicCubeNet n ⊆ M) : T2Space (NetAmbient n M) := by
  refine (t2Space_iff (X := NetAmbient n M)).2 fun {f g} hfg ↦ ?_
  have hinj : Function.Injective (dyadicAvgEval (n := n) (M := M)) := by
    intro a b hab
    have hsub : a - b = 0 := by
      have hloc : LocallyIntegrable ((a - b).toAEEqFun : (Fin n → ℝ) → ℝ) volume :=
        locallyIntegrable_of_isNetIntegrable hlo (a - b).isNetIntegrable
      have hae : ((a - b).toAEEqFun : (Fin n → ℝ) → ℝ) =ᵐ[volume] 0 := by
        refine ae_eq_zero_of_forall_dyadicCube_integral_eq_zero hloc fun m k ↦ ?_
        set Q := TauCeti.dyadicCube m k
        have hQ : Q ∈ M := hlo (dyadicCube_mem_dyadicCubeNet m k)
        have hp := congrFun hab (m, k)
        dsimp only [dyadicAvgEval] at hp
        have hcongr : ∫ x in Q, (a - b).toAEEqFun x = ∫ x in Q, (a.toAEEqFun x - b.toAEEqFun x) :=
          setIntegral_congr_ae (TauCeti.measurableSet_dyadicCube m k)
            ((AEEqFun.coeFn_sub a.toAEEqFun b.toAEEqFun).mono fun x hx _ ↦ by
              simpa [toAEEqFun_sub, Pi.sub_apply] using hx)
        rw [hcongr, integral_sub (a.isNetIntegrable.2 Q hQ) (b.isNetIntegrable.2 Q hQ),
          hp, sub_self]
      exact NetAmbient.ext (AEEqFun.ext (hae.trans AEEqFun.coeFn_zero.symm))
    exact sub_eq_zero.1 hsub
  obtain ⟨pk, hpk⟩ : ∃ pk, dyadicAvgEval f pk ≠ dyadicAvgEval g pk :=
    not_forall.1 fun h ↦ hfg (hinj (funext h))
  exact separated_by_continuous ((continuous_apply pk).comp continuous_induced_dom) hpk

end NetAmbient

/-- Real normed space `N_{p, q}(M)` of a.e.-equivalence classes of `M`-integrable functions with
finite `eNetNorm` (`1 ≤ q`). -/
@[ext]
structure NetSpace (n : ℕ) (M : Set (Set (Fin n → ℝ))) (p q : ℝ≥0∞) : Type _ where
  /-- Underlying element of the ambient space `NetAmbient n M`. -/
  toAmbient : NetAmbient n M
  /-- Proof of membership in `N_{p, q}(M)`. -/
  memNetSpace' : MemNetSpace toAmbient.toAEEqFun M p q

namespace NetSpace

variable {n : ℕ} {M : Set (Set (Fin n → ℝ))} {p q : ℝ≥0∞}

theorem memNetSpace (f : NetSpace n M p q) : MemNetSpace f.toAmbient.toAEEqFun M p q :=
  f.memNetSpace'

noncomputable instance : Zero (NetSpace n M p q) where
  zero := ⟨0, memNetSpace_congr_ae AEEqFun.coeFn_zero.symm (memNetSpace_zero M p q)⟩

noncomputable instance : Add (NetSpace n M p q) where
  add f g := ⟨f.toAmbient + g.toAmbient,
    memNetSpace_congr_ae (AEEqFun.coeFn_add f.toAmbient.toAEEqFun g.toAmbient.toAEEqFun).symm
      (memNetSpace_add f.memNetSpace g.memNetSpace)⟩

noncomputable instance : Neg (NetSpace n M p q) where
  neg f := ⟨-f.toAmbient,
    memNetSpace_congr_ae (AEEqFun.coeFn_neg f.toAmbient.toAEEqFun).symm
      (memNetSpace_neg f.memNetSpace)⟩

noncomputable instance : Sub (NetSpace n M p q) where
  sub f g := ⟨f.toAmbient - g.toAmbient,
    memNetSpace_congr_ae (AEEqFun.coeFn_sub f.toAmbient.toAEEqFun g.toAmbient.toAEEqFun).symm
      (memNetSpace_sub f.memNetSpace g.memNetSpace)⟩

noncomputable instance : SMul ℝ (NetSpace n M p q) where
  smul c f := ⟨c • f.toAmbient,
    memNetSpace_congr_ae (AEEqFun.coeFn_smul c f.toAmbient.toAEEqFun).symm
      (memNetSpace_smul c f.memNetSpace)⟩

noncomputable instance : SMul ℕ (NetSpace n M p q) := ⟨nsmulRec⟩

noncomputable instance : SMul ℤ (NetSpace n M p q) := ⟨zsmulRec⟩

noncomputable instance : AddCommGroup (NetSpace n M p q) where
  add_assoc a b c := NetSpace.ext (add_assoc a.toAmbient b.toAmbient c.toAmbient)
  zero_add a := NetSpace.ext (zero_add a.toAmbient)
  add_zero a := NetSpace.ext (add_zero a.toAmbient)
  neg_add_cancel a := NetSpace.ext (neg_add_cancel a.toAmbient)
  add_comm a b := NetSpace.ext (add_comm a.toAmbient b.toAmbient)
  sub_eq_add_neg a b := NetSpace.ext (sub_eq_add_neg a.toAmbient b.toAmbient)
  nsmul := (· • ·)
  zsmul := (· • ·)

noncomputable instance : Module ℝ (NetSpace n M p q) where
  one_smul a := NetSpace.ext (one_smul ℝ a.toAmbient)
  mul_smul c d a := NetSpace.ext (mul_smul c d a.toAmbient)
  smul_zero c := NetSpace.ext (smul_zero c)
  smul_add c a b := NetSpace.ext (smul_add c a.toAmbient b.toAmbient)
  add_smul c d a := NetSpace.ext (add_smul c d a.toAmbient)
  zero_smul a := NetSpace.ext (zero_smul ℝ a.toAmbient)

@[simp] theorem toAmbient_zero : (0 : NetSpace n M p q).toAmbient = 0 := rfl

@[simp] theorem toAmbient_add (f g : NetSpace n M p q) :
    (f + g).toAmbient = f.toAmbient + g.toAmbient := rfl

@[simp] theorem toAmbient_neg (f : NetSpace n M p q) : (-f).toAmbient = -f.toAmbient := rfl

@[simp] theorem toAmbient_sub (f g : NetSpace n M p q) :
    (f - g).toAmbient = f.toAmbient - g.toAmbient := rfl

@[simp] theorem toAmbient_smul (c : ℝ) (f : NetSpace n M p q) :
    (c • f).toAmbient = c • f.toAmbient := rfl

/-- Construct an element of `NetSpace n M p q` from a function with `MemNetSpace f M p q`. -/
@[expose] noncomputable def ofFun (f : (Fin n → ℝ) → ℝ) (hf : MemNetSpace f M p q) :
    NetSpace n M p q :=
  ⟨NetAmbient.ofFun f hf.1, memNetSpace_congr_ae (NetAmbient.coeFn_ofFun f hf.1).symm hf⟩

@[simp] theorem toAmbient_ofFun (f : (Fin n → ℝ) → ℝ) (hf : MemNetSpace f M p q) :
    (ofFun f hf).toAmbient = NetAmbient.ofFun f hf.1 := rfl

/-- Extended-real norm on `NetSpace n M p q`. -/
@[expose] noncomputable def eNorm (f : NetSpace n M p q) : ℝ≥0∞ :=
  eNetNorm f.toAmbient.toAEEqFun M p q

theorem eNorm_def (f : NetSpace n M p q) :
    eNorm f = eNetNorm f.toAmbient.toAEEqFun M p q := rfl

/-- Real-valued norm on `NetSpace n M p q`. -/
@[expose] noncomputable def normVal (f : NetSpace n M p q) : ℝ := (eNorm f).toReal

theorem normVal_def (f : NetSpace n M p q) : normVal f = (eNorm f).toReal := rfl

theorem eNorm_lt_top (f : NetSpace n M p q) : eNorm f < ∞ := f.memNetSpace.2

theorem eNorm_eq_ofReal_normVal (f : NetSpace n M p q) :
    eNorm f = ENNReal.ofReal (normVal f) :=
  (ENNReal.ofReal_toReal (eNorm_lt_top f).ne).symm

/-- `NetSpace n M p q` is a `NormedAddCommGroup` whenever `dyadicCubeNet n ⊆ M`, `0 < p ≤ ∞`,
and `1 ≤ q ≤ ∞`. -/
@[expose, instance_reducible]
noncomputable def normedAddCommGroup (hlo : dyadicCubeNet n ⊆ M) (hp : p ≠ 0) (hq : 1 ≤ q) :
    NormedAddCommGroup (NetSpace n M p q) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  exact
    { toAddCommGroup := inferInstance
      norm := normVal
      dist := fun f g ↦ normVal (-f + g)
      dist_eq := fun _ _ ↦ rfl
      dist_self := fun f ↦ by
        simp only [neg_add_cancel, normVal, eNorm]
        have h0 : ((0 : NetSpace n M p q).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ) =ᵐ[volume] 0 := by
          rw [toAmbient_zero, NetAmbient.toAEEqFun_zero]
          exact AEEqFun.coeFn_zero
        rw [eNetNorm_congr_ae h0, eNetNorm_zero, ENNReal.toReal_zero]
      dist_comm := fun f g ↦ by
        simp only [normVal, eNorm]
        have hneg : (((-f + g).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ)) =ᵐ[volume]
            -(((-g + f).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ)) := by
          have h1 : -f + g = -(-g + f) := by abel
          rw [h1, toAmbient_neg, NetAmbient.toAEEqFun_neg]
          exact AEEqFun.coeFn_neg _
        rw [eNetNorm_congr_ae hneg, eNetNorm_neg]
      dist_triangle := fun f g h ↦ by
        simp only [normVal, eNorm]
        have htri : -f + h = (-f + g) + (-g + h) := by abel
        have hadd : ((((-f + g) + (-g + h)).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ)) =ᵐ[volume]
            ((((-f + g).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ) +
              ((-g + h).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ))) := by
          rw [toAmbient_add, NetAmbient.toAEEqFun_add]
          exact AEEqFun.coeFn_add _ _
        rw [htri, eNetNorm_congr_ae hadd]
        have hle := eNetNorm_add_le_of_one_le (-f + g).toAmbient.isNetIntegrable
          (-g + h).toAmbient.isNetIntegrable p hq
        have hle' := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨(-f + g).memNetSpace.2.ne, (-g + h).memNetSpace.2.ne⟩) hle
        rwa [ENNReal.toReal_add (-f + g).memNetSpace.2.ne (-g + h).memNetSpace.2.ne] at hle'
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {f g} hfg ↦ by
        simp only [normVal, eNorm] at hfg
        have h0 : eNetNorm (-f + g).toAmbient.toAEEqFun M p q = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 hfg |>.resolve_right (-f + g).memNetSpace.2.ne
        have hae : ((-f + g).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ) =ᵐ[volume] 0 :=
          (eNetNorm_eq_zero_iff hlo
            (NetAmbient.locallyIntegrable_of_isNetIntegrable hlo (-f + g).toAmbient.isNetIntegrable)
            hp hq0).1 h0
        have hsub : -f + g = 0 :=
          NetSpace.ext (NetAmbient.ext (AEEqFun.ext (hae.trans AEEqFun.coeFn_zero.symm)))
        exact neg_add_eq_zero.1 hsub }

/-- `NormedSpace ℝ` structure on `NetSpace n M p q`. -/
@[expose, instance_reducible]
noncomputable def normedSpace (hlo : dyadicCubeNet n ⊆ M) (hp : p ≠ 0) (hq : 1 ≤ q) :
    @NormedSpace ℝ (NetSpace n M p q) _
      (normedAddCommGroup hlo hp hq).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ (NetSpace n M p q) _
    (normedAddCommGroup hlo hp hq).toSeminormedAddCommGroup inferInstance fun c f ↦ by
      change normVal (c • f) ≤ ‖c‖ * normVal f
      simp only [normVal, eNorm, toAmbient_smul, NetAmbient.toAEEqFun_smul]
      rw [eNetNorm_congr_ae (AEEqFun.coeFn_smul c f.toAmbient.toAEEqFun), eNetNorm_smul,
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c),
        ← Real.norm_eq_abs]

/-- Uniform pointwise bound on `netMean f M t` in terms of `eNetNorm f M p q` valid for all
`0 < p ≤ ∞` and `0 < q ≤ ∞`. -/
theorem netMean_le_of_eNetNorm (f : (Fin n → ℝ) → ℝ) (M : Set (Set (Fin n → ℝ)))
    (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) :
    netMean f M t ≤
      ENNReal.ofReal ((Real.log 2) ^ (-(1 / q.toReal)) * (t / 2) ^ (-(1 / p.toReal))) *
        eNetNorm f M p q := by
  have hp0 : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have ht2 : 0 < t / 2 := half_pos ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hq_top : q = ∞
  · subst hq_top
    simp only [ENNReal.toReal_top, div_zero, neg_zero, Real.rpow_zero, one_mul]
    have hsup := (le_biSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ (1 / p.toReal)) * netMean f M s)
      ht).trans_eq (eNetNorm_top f M p).symm
    have h1 : 1 ≤ (t / 2) ^ (-(1 / p.toReal)) * t ^ (1 / p.toReal) := by
      rw [Real.rpow_neg ht2.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos ht2 _)]
      exact Real.rpow_le_rpow ht2.le (half_le_self ht.le) hp0
    calc netMean f M t = 1 * netMean f M t := (one_mul _).symm
      _ ≤ ENNReal.ofReal ((t / 2) ^ (-(1 / p.toReal)) * t ^ (1 / p.toReal)) * netMean f M t := by
          gcongr
          exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ((t / 2) ^ (-(1 / p.toReal))) *
            (ENNReal.ofReal (t ^ (1 / p.toReal)) * netMean f M t) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht2.le _), mul_assoc]
      _ ≤ ENNReal.ofReal ((t / 2) ^ (-(1 / p.toReal))) * eNetNorm f M p ∞ := by gcongr
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    set F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (1 / p.toReal)) * netMean f M s
    have hmeas : AEStronglyMeasurable F TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_netMean f M)).aestronglyMeasurable
    have hint : (ENNReal.ofReal ((t / 2) ^ (1 / p.toReal)) * netMean f M t) ^ q.toReal *
          ENNReal.ofReal (Real.log 2) ≤ ∫⁻ s, F s ^ q.toReal ∂TauCeti.multHaar := by
      have hsub : Real.log t - Real.log (t / 2) = Real.log 2 := by
        rw [← Real.log_div ht.ne' ht2.ne', div_div_cancel₀ ht.ne']
      have hmeas_ico : TauCeti.multHaar (Ico (t / 2) t) = ENNReal.ofReal (Real.log 2) := by
        rw [TauCeti.multHaar_Ico ht2 (half_le_self ht.le), hsub]
      rw [← hmeas_ico, ← setLIntegral_const (Ico (t / 2) t)]
      have hmono : ∫⁻ _ in Ico (t / 2) t,
            (ENNReal.ofReal ((t / 2) ^ (1 / p.toReal)) * netMean f M t) ^ q.toReal
              ∂TauCeti.multHaar ≤
          ∫⁻ s in Ico (t / 2) t, F s ^ q.toReal ∂TauCeti.multHaar := by
        refine setLIntegral_mono_ae (hmeas.aemeasurable.pow_const _).restrict
          (Eventually.of_forall fun s hs ↦ ?_)
        refine ENNReal.rpow_le_rpow (mul_le_mul ?_ (netMean_antitone f M hs.2.le) zero_le zero_le)
          hr.le
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht2.le hs.1 hp0)
      exact hmono.trans (setLIntegral_le_lintegral _ _)
    have hnorm : ∫⁻ s, F s ^ q.toReal ∂TauCeti.multHaar = eNetNorm f M p q ^ q.toReal := by
      rw [eNetNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hmeas]
      simp only [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
    rw [hnorm] at hint
    have hrpow := ENNReal.rpow_le_rpow hint (one_div_pos.2 hr).le
    have hlog_pow : ENNReal.ofReal (Real.log 2) ^ (1 / q.toReal) =
        ENNReal.ofReal (Real.log 2 ^ (1 / q.toReal)) := ENNReal.ofReal_rpow_of_pos hlog2
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one, hlog_pow] at hrpow
    set C : ℝ := (Real.log 2) ^ (-(1 / q.toReal)) * (t / 2) ^ (-(1 / p.toReal))
    have hC_nonneg : 0 ≤ C := by positivity
    have hmul : ENNReal.ofReal C * (ENNReal.ofReal ((t / 2) ^ (1 / p.toReal)) * netMean f M t *
        ENNReal.ofReal ((Real.log 2) ^ (1 / q.toReal))) ≤
        ENNReal.ofReal C * eNetNorm f M p q := by gcongr
    have hcancel : ENNReal.ofReal C * (ENNReal.ofReal ((t / 2) ^ (1 / p.toReal)) * netMean f M t *
        ENNReal.ofReal ((Real.log 2) ^ (1 / q.toReal))) = netMean f M t := by
      rw [← mul_assoc (ENNReal.ofReal C), ← mul_assoc (ENNReal.ofReal C),
        mul_right_comm _ (netMean f M t),
        ← ENNReal.ofReal_mul hC_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg hC_nonneg (Real.rpow_nonneg ht2.le _))]
      have hreal : C * (t / 2) ^ (1 / p.toReal) * (Real.log 2) ^ (1 / q.toReal) = 1 := by
        dsimp only [C]
        rw [Real.rpow_neg hlog2.le, Real.rpow_neg ht2.le]
        have h1 : (Real.log 2) ^ (1 / q.toReal) ≠ 0 := (Real.rpow_pos_of_pos hlog2 _).ne'
        have h2 : (t / 2) ^ (1 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos ht2 _).ne'
        field_simp
      rw [hreal, ENNReal.ofReal_one, one_mul]
    rwa [hcancel] at hmul

/-- Linear inclusion `NetSpace n M p q →ₗ[ℝ] NetAmbient n M`. -/
@[expose] noncomputable def toAmbientₗ : NetSpace n M p q →ₗ[ℝ] NetAmbient n M where
  toFun f := f.toAmbient
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toAmbientₗ_apply (f : NetSpace n M p q) : toAmbientₗ f = f.toAmbient := rfl

/-- Canonical continuous injective inclusion `NetSpace n M p q →L[ℝ] NetAmbient n M`. -/
@[expose] noncomputable def toAmbientCLM (hlo : dyadicCubeNet n ⊆ M) (hp : p ≠ 0) (hq : 1 ≤ q) :
    (let _ := normedAddCommGroup hlo hp hq
     let _ := normedSpace hlo hp hq
     NetSpace n M p q →L[ℝ] NetAmbient n M) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  let _ := normedAddCommGroup hlo hp hq
  let _ := normedSpace hlo hp hq
  refine ⟨toAmbientₗ, continuous_induced_rng.2 (continuous_pi fun pk ↦ ?_)⟩
  set Q := TauCeti.dyadicCube pk.1 pk.2
  have hQ : Q ∈ M := hlo (dyadicCube_mem_dyadicCubeNet pk.1 pk.2)
  have hvol_pos : (0 : ℝ) < (2 ^ pk.1) ^ n := pow_pos (zpow_pos two_pos pk.1) n
  have hvol : volume Q = ENNReal.ofReal ((2 ^ pk.1) ^ n) := by
    simpa using TauCeti.volume_dyadicCube pk.1 pk.2
  set K : ℝ := (2 ^ pk.1) ^ n *
    ((Real.log 2) ^ (-(1 / q.toReal)) * (((2 ^ pk.1) ^ n) / 2) ^ (-(1 / p.toReal)))
  have hK_nonneg : 0 ≤ K := by positivity
  refine Metric.continuous_iff.2 fun f ε hε ↦ ⟨ε / (K + 1), div_pos hε (by positivity), ?_⟩
  intro g hgf
  have hdiff : NetAmbient.dyadicAvgEval g.toAmbient pk - NetAmbient.dyadicAvgEval f.toAmbient pk =
      ∫ x in Q, (g - f).toAmbient.toAEEqFun x := by
    dsimp only [NetAmbient.dyadicAvgEval]
    have hcongr : ∫ x in Q, (g - f).toAmbient.toAEEqFun x =
        ∫ x in Q, (g.toAmbient.toAEEqFun x - f.toAmbient.toAEEqFun x) :=
      setIntegral_congr_ae (TauCeti.measurableSet_dyadicCube pk.1 pk.2)
        ((AEEqFun.coeFn_sub g.toAmbient.toAEEqFun f.toAmbient.toAEEqFun).mono fun x hx _ ↦ by
          simpa [toAmbient_sub, NetAmbient.toAEEqFun_sub, Pi.sub_apply] using hx)
    rw [hcongr, integral_sub (g.toAmbient.isNetIntegrable.2 Q hQ)
      (f.toAmbient.isNetIntegrable.2 Q hQ)]
  change dist (NetAmbient.dyadicAvgEval g.toAmbient pk)
    (NetAmbient.dyadicAvgEval f.toAmbient pk) < ε
  rw [Real.dist_eq, hdiff]
  have hmem := (le_netMean_of_mem hQ (f := ((g - f).toAmbient.toAEEqFun : (Fin n → ℝ) → ℝ))
    hvol.symm.le).trans (netMean_le_of_eNetNorm _ M p hq0 hvol_pos)
  rw [hvol, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hvol_pos).ne' ENNReal.ofReal_ne_top] at hmem
  have hnorm_eq : eNetNorm (g - f).toAmbient.toAEEqFun M p q = ENNReal.ofReal ‖g - f‖ :=
    eNorm_eq_ofReal_normVal (g - f)
  rw [hnorm_eq, mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg (g - f)),
    ← ENNReal.ofReal_mul (by positivity)] at hmem
  have hreal : ‖∫ x in Q, (g - f).toAmbient.toAEEqFun x‖ ≤ K * ‖g - f‖ := by
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmem
    simpa [K, mul_comm, mul_left_comm, mul_assoc] using this
  calc ‖∫ x in Q, (g - f).toAmbient.toAEEqFun x‖
      ≤ K * ‖g - f‖ := hreal
    _ < K * (ε / (K + 1)) + 1 * (ε / (K + 1)) := by
        rw [dist_eq_norm] at hgf
        nlinarith [div_pos hε (by positivity : 0 < K + 1)]
    _ = ε := by field_simp

@[simp] theorem toAmbientCLM_apply (hlo : dyadicCubeNet n ⊆ M) (hp : p ≠ 0) (hq : 1 ≤ q)
    (f : NetSpace n M p q) :
    toAmbientCLM hlo hp hq f = f.toAmbient := rfl

theorem toAmbientCLM_injective (hlo : dyadicCubeNet n ⊆ M) (hp : p ≠ 0) (hq : 1 ≤ q) :
    Function.Injective (toAmbientCLM hlo hp hq) :=
  fun _ _ h ↦ NetSpace.ext (by simpa using h)

end NetSpace

/-- Compatible couple `(N_{p₀, q₀}(M), N_{p₁, q₁}(M))` inside `NetAmbient n M` whenever
`dyadicCubeNet n ⊆ M`, `0 < p₀, p₁ ≤ ∞`, and `1 ≤ q₀, q₁ ≤ ∞`. -/
@[expose] noncomputable def netCouple (n : ℕ) (M : Set (Set (Fin n → ℝ)))
    (hlo : dyadicCubeNet n ⊆ M) (p₀ q₀ p₁ q₁ : ℝ≥0∞)
    (hp₀ : p₀ ≠ 0) (hq₀ : 1 ≤ q₀) (hp₁ : p₁ ≠ 0) (hq₁ : 1 ≤ q₁) :
    (let _ := NetSpace.normedAddCommGroup hlo hp₀ hq₀
     let _ := NetSpace.normedSpace hlo hp₀ hq₀
     let _ := NetSpace.normedAddCommGroup hlo hp₁ hq₁
     let _ := NetSpace.normedSpace hlo hp₁ hq₁
     TauCeti.CompatibleCouple ℝ (NetSpace n M p₀ q₀) (NetSpace n M p₁ q₁) (NetAmbient n M)) := by
  let _ := NetSpace.normedAddCommGroup hlo hp₀ hq₀
  let _ := NetSpace.normedSpace hlo hp₀ hq₀
  let _ := NetSpace.normedAddCommGroup hlo hp₁ hq₁
  let _ := NetSpace.normedSpace hlo hp₁ hq₁
  exact
    { embed₀ := NetSpace.toAmbientCLM hlo hp₀ hq₀
      embed₁ := NetSpace.toAmbientCLM hlo hp₁ hq₁
      embed₀_injective := NetSpace.toAmbientCLM_injective hlo hp₀ hq₀
      embed₁_injective := NetSpace.toAmbientCLM_injective hlo hp₁ hq₁ }

end BanachAndCouple

end

end PaperLib.MeasureTheory
