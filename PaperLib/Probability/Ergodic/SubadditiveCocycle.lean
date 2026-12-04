module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import Mathlib.Analysis.Subadditive

/-!
# Dynamical Subadditive Cocycles and Asymptotic Time Constants

This module develops the foundational theory of integrable dynamical subadditive cocycles over
self-maps of measure spaces and their asymptotic time constants, preparing the algebraic
normalization, Fekete expectation asymptotics, and forward-orbit realization machinery underlying
Kingman's subadditive ergodic theorem:

- Definition of integrable subadditive cocycles (`MeasureTheory.IsSubadditiveCocycle`) for horizons
  $n \ge 1$ and the asymptotic time constant (`MeasureTheory.subadditiveConstant`), guarded on
  bounded-below normalized expectations.
- Quasi-measure-preserving almost-everywhere congruence
  (`MeasureTheory.IsSubadditiveCocycle.congr_ae`), additive and negated Birkhoff sum cocycles
  (`MeasureTheory.MeasurePreserving.isSubadditiveCocycle_birkhoffSum`,
  `MeasureTheory.MeasurePreserving.isSubadditiveCocycle_neg_birkhoffSum`), closure under addition,
  nonnegative scalar multiplication, nonnegative linear combinations, pointwise maxima, and $k$-step
  orbit sampling (`MeasureTheory.IsSubadditiveCocycle.iterate`), together with nonpositive additive
  normalization (`MeasureTheory.nonposSubadditiveNormalization`).
- Expectation subadditivity and Fekete convergence of normalized expectations
  (`MeasureTheory.IsSubadditiveCocycle.subadditive_expectationSeq`,
  `MeasureTheory.bddBelow_integral_div_Ici_iff`,
  `MeasureTheory.IsSubadditiveCocycle.tendsto_integral_div_subadditiveConstant`,
  `MeasureTheory.IsSubadditiveCocycle.subadditiveConstant_iterate`).
- Forward-invariant full-measure realization of the cocycle inequality along all forward orbits
  (`MeasureTheory.IsSubadditiveCocycle.exists_forwardInvariant_ae_orbit_subadditive`) and $k$-block
  Birkhoff domination (`MeasureTheory.IsSubadditiveCocycle.apply_mul_ae_le_birkhoffSum`).
- Concrete strict subadditivity witness and nontrivial positive and negative cocycle witnesses on
  `(Bool, uniformBoolMeasure)` (`MeasureTheory.strictSubadditiveWitnessCocycle`,
  `MeasureTheory.subadditiveConstant_strictSubadditiveWitnessCocycle_lt_integral_one`,
  `MeasureTheory.exists_nontrivial_isSubadditiveCocycle`,
  `MeasureTheory.exists_nontrivial_not_isSubadditiveCocycle`).

## Main declarations

- `MeasureTheory.IsSubadditiveCocycle`: integrable $\mu$-a.e. subadditive cocycle over $T$ for
  horizons $n \ge 1$.
- `MeasureTheory.subadditiveConstant`: asymptotic time constant
  $\inf_{n \ge 1} \frac{1}{n} \int F_n \, d\mu$.
- `MeasureTheory.nonposSubadditiveNormalization`: nonpositive normalized cocycle
  $F_n(\omega) - S_n F_1(\omega)$.
- `MeasureTheory.IsSubadditiveCocycle.tendsto_integral_div_subadditiveConstant`: Fekete convergence
  $\lim_{n \to \infty} \frac{1}{n} \int F_n \, d\mu = \gamma(F, \mu)$.
- `MeasureTheory.IsSubadditiveCocycle.exists_forwardInvariant_ae_orbit_subadditive`: existence of a
  forward-invariant full-measure set realizing the subadditive inequality along all forward orbits.
- `MeasureTheory.IsSubadditiveCocycle.apply_mul_ae_le_birkhoffSum`: block Birkhoff domination
  $F_{mk} \le S_m^{(T^k)} F_k$ $\mu$-almost everywhere.
- `MeasureTheory.strictSubadditiveWitnessCocycle`: nonnegative subadditive cocycle over the ergodic
  flip on `Bool` with
  $\gamma(F, \nu_{\mathrm{unif}}) = 0 < \frac{1}{2} = \int F_1 \, d\nu_{\mathrm{unif}}$.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace MeasureTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence `F : ℕ → Ω → ℝ` is an integrable *subadditive cocycle* over a self-map `T : Ω → Ω`
with respect to a measure `μ` if `F n` is `μ`-integrable for every `n ≥ 1` and
`F (m + n) ω ≤ F m ω + F n (T^[m] ω)` holds for `μ`-almost every `ω` and all `m, n ≥ 1`. -/
def IsSubadditiveCocycle (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (F n) μ) ∧
    (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω))

/-- Definitional expansion of `IsSubadditiveCocycle`. -/
lemma isSubadditiveCocycle_def (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    IsSubadditiveCocycle T F μ =
      ((∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (F n) μ) ∧
        (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω))) :=
  rfl

/-- Logical equivalence characterizing `IsSubadditiveCocycle` via positive-horizon `μ`-integrability
and `μ`-almost-everywhere subadditivity. -/
@[simp, grind =]
lemma isSubadditiveCocycle_iff {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω} :
    IsSubadditiveCocycle T F μ ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (F n) μ) ∧
        (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω)) :=
  Iff.rfl

/-- Every positive-horizon member `F n` (`n ≥ 1`) of a subadditive cocycle is `μ`-integrable. -/
theorem IsSubadditiveCocycle.integrable {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hF : IsSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (F n) μ :=
  hF.1 hn

/-- Almost-everywhere subadditive cocycle inequality for positive horizons `m, n ≥ 1`. -/
theorem IsSubadditiveCocycle.apply_add_ae_le {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hF : IsSubadditiveCocycle T F μ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω) :=
  hF.2 hm hn

/-- Pointwise constructor for `IsSubadditiveCocycle` from positive-horizon integrability and
everywhere subadditivity. -/
theorem IsSubadditiveCocycle.of_forall_le {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hint : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (F n) μ)
    (hle : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → ∀ ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω)) :
    IsSubadditiveCocycle T F μ :=
  ⟨hint, fun _ _ hm hn ↦ Eventually.of_forall (hle hm hn)⟩

/-- The *asymptotic time constant* $\gamma(F, \mu) := \inf_{n \ge 1} \frac{1}{n}\int F_n \, d\mu$
of a sequence `F : ℕ → Ω → ℝ` with respect to `μ`. Meaningful when the normalized expectations on
`Set.Ici 1` are bounded below in `ℝ`. -/
noncomputable def subadditiveConstant (F : ℕ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `subadditiveConstant`. -/
lemma subadditiveConstant_def (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    subadditiveConstant F μ = sInf ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

/-- If `n ≥ 1` and the normalized expectations `(∫ ω, F k ω ∂μ) / k` (`k ≥ 1`) are bounded below,
then `subadditiveConstant F μ` is bounded above by `(∫ ω, F n ω ∂μ) / n`. -/
theorem subadditiveConstant_le_integral_div {F : ℕ → Ω → ℝ} {μ : Measure Ω}
    (hbdd : BddBelow ((fun k : ℕ ↦ (∫ ω, F k ω ∂μ) / (k : ℝ)) '' Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    subadditiveConstant F μ ≤ (∫ ω, F n ω ∂μ) / (n : ℝ) :=
  csInf_le hbdd ⟨n, hn, rfl⟩

/-- The normalized expectations `(∫ ω, F n ω ∂μ) / n` (`n ≥ 1`) are bounded below in `ℝ` if and
only if there exists a linear lower bound `c * n ≤ ∫ ω, F n ω ∂μ` for all `n ≥ 1`. -/
theorem bddBelow_integral_div_Ici_iff (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) ↔
      ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ ∫ ω, F n ω ∂μ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun n hn ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (le_div_iff₀ hn_pos).mp (hc ⟨n, hn, rfl⟩)
  · rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (le_div_iff₀ hn_pos).mpr (hc n hn)

end Definitions

section ClosureAndNormalization

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {F F' G : ℕ → Ω → ℝ} {μ : Measure Ω}

private lemma integrable_comp_measurePreserving (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable (fun ω ↦ f (T ω)) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hT)

private lemma integral_comp_measurePreserving (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) : ∫ ω, f (T ω) ∂μ = ∫ ω, f ω ∂μ := by
  rw [← integral_map hT.aemeasurable (hT.map_eq.symm ▸ hf.aestronglyMeasurable), hT.map_eq]

private lemma integrable_birkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) (n : ℕ) : Integrable (birkhoffSum T f n) μ := by
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ k ih =>
    have hsucc : birkhoffSum T f (k + 1) = fun ω ↦ birkhoffSum T f k ω + f (T^[k] ω) := by
      ext ω
      exact birkhoffSum_succ_apply T f k ω
    rw [hsucc]
    exact ih.add (integrable_comp_measurePreserving (hT.iterate k) hf)

private lemma integral_birkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    ∫ ω, birkhoffSum T f n ω ∂μ = (n : ℝ) * ∫ ω, f ω ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [birkhoffSum_succ_apply]
    rw [integral_add (integrable_birkhoffSum hT hf k)
        (integrable_comp_measurePreserving (hT.iterate k) hf),
      ih, integral_comp_measurePreserving (hT.iterate k) hf]
    push_cast
    ring

/-- Under a quasi-measure-preserving self-map `T`, modifying each `F n` (`n ≥ 1`) on a `μ`-null set
preserves `IsSubadditiveCocycle`. -/
theorem IsSubadditiveCocycle.congr_ae (hT : QuasiMeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ) (hFF' : ∀ ⦃n : ℕ⦄, 1 ≤ n → F n =ᵐ[μ] F' n) :
    IsSubadditiveCocycle T F' μ := by
  refine ⟨fun n hn ↦ (hF.integrable hn).congr (hFF' hn), fun m n hm hn ↦ ?_⟩
  have hcomp : (F n ∘ T^[m]) =ᵐ[μ] (F' n ∘ T^[m]) := (hT.iterate m).ae_eq_comp (hFF' hn)
  filter_upwards [hF.apply_add_ae_le hm hn, hFF' (by omega : 1 ≤ m + n), hFF' hm, hcomp]
    with ω hle hmn hm_eq hn_eq
  simp only [Function.comp_apply] at hn_eq
  linarith

/-- Modifying each `F n` (`n ≥ 1`) on a `μ`-null set preserves `subadditiveConstant`. -/
theorem subadditiveConstant_congr_ae (hFF' : ∀ ⦃n : ℕ⦄, 1 ≤ n → F n =ᵐ[μ] F' n) :
    subadditiveConstant F μ = subadditiveConstant F' μ := by
  rw [subadditiveConstant_def, subadditiveConstant_def]
  congr 1
  refine Set.image_congr fun n hn ↦ ?_
  rw [integral_congr_ae (hFF' hn)]

/-- The identically zero sequence `fun _ _ ↦ 0` is a subadditive cocycle over any self-map `T`. -/
theorem IsSubadditiveCocycle.zero (T : Ω → Ω) (μ : Measure Ω) :
    IsSubadditiveCocycle T (fun _ _ ↦ (0 : ℝ)) μ :=
  IsSubadditiveCocycle.of_forall_le (fun _ _ ↦ integrable_zero _ _ _) (fun _ _ _ _ _ ↦ by simp)

/-- The asymptotic time constant of the identically zero sequence `fun _ _ ↦ (0 : ℝ)` with respect
to `μ` is `0`. -/
@[simp, grind =]
theorem subadditiveConstant_zero (μ : Measure Ω) :
    subadditiveConstant (fun _ (_ : Ω) ↦ (0 : ℝ)) μ = 0 := by
  simp [subadditiveConstant_def]

/-- For a `μ`-preserving self-map `T` and `f ∈ L¹(μ)`, the Birkhoff sum sequence `birkhoffSum T f`
is an additive (hence subadditive) cocycle over `T`. -/
theorem MeasurePreserving.isSubadditiveCocycle_birkhoffSum (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    IsSubadditiveCocycle T (fun n ω ↦ birkhoffSum T f n ω) μ :=
  IsSubadditiveCocycle.of_forall_le (fun n _ ↦ integrable_birkhoffSum hT hf n)
    (fun m n _ _ ω ↦ (birkhoffSum_add_right_apply T f m n ω).le)

/-- For a `μ`-preserving self-map `T` and `f ∈ L¹(μ)`, the negated Birkhoff sum sequence
`fun n ω ↦ -birkhoffSum T f n ω` is a subadditive cocycle over `T`. -/
theorem MeasurePreserving.isSubadditiveCocycle_neg_birkhoffSum (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    IsSubadditiveCocycle T (fun n ω ↦ -birkhoffSum T f n ω) μ := by
  simpa only [birkhoffSum_neg_apply] using hT.isSubadditiveCocycle_birkhoffSum hf.neg

/-- For a `μ`-preserving self-map `T` and `f ∈ L¹(μ)`, the asymptotic time constant of the Birkhoff
sum cocycle `birkhoffSum T f` equals `∫ ω, f ω ∂μ`. -/
theorem MeasurePreserving.subadditiveConstant_birkhoffSum (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    subadditiveConstant (fun n ω ↦ birkhoffSum T f n ω) μ = ∫ ω, f ω ∂μ := by
  rw [subadditiveConstant_def]
  have himg :
      ((fun n : ℕ ↦ (∫ ω, birkhoffSum T f n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) =
        {∫ ω, f ω ∂μ} := by
    calc
      ((fun n : ℕ ↦ (∫ ω, birkhoffSum T f n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)
          = (fun _ : ℕ ↦ ∫ ω, f ω ∂μ) '' Set.Ici 1 := by
            refine Set.image_congr fun n hn ↦ ?_
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
            rw [integral_birkhoffSum hT hf n, mul_div_cancel_left₀ _ hn0]
      _ = {∫ ω, f ω ∂μ} := (Set.nonempty_Ici (a := (1 : ℕ))).image_const _
  rw [himg, csInf_singleton]

/-- Pointwise sum of two subadditive cocycles over `T`. -/
theorem IsSubadditiveCocycle.add (hF : IsSubadditiveCocycle T F μ)
    (hG : IsSubadditiveCocycle T G μ) :
    IsSubadditiveCocycle T (fun n ω ↦ F n ω + G n ω) μ := by
  refine ⟨fun n hn ↦ (hF.integrable hn).add (hG.integrable hn), fun m n hm hn ↦ ?_⟩
  filter_upwards [hF.apply_add_ae_le hm hn, hG.apply_add_ae_le hm hn] with ω h1 h2
  linarith

/-- Nonnegative scalar multiple of a subadditive cocycle over `T`. -/
theorem IsSubadditiveCocycle.const_mul (hF : IsSubadditiveCocycle T F μ) {c : ℝ} (hc : 0 ≤ c) :
    IsSubadditiveCocycle T (fun n ω ↦ c * F n ω) μ := by
  refine ⟨fun n hn ↦ (hF.integrable hn).const_mul c, fun m n hm hn ↦ ?_⟩
  filter_upwards [hF.apply_add_ae_le hm hn] with ω hle
  calc
    c * F (m + n) ω ≤ c * (F m ω + F n (T^[m] ω)) := mul_le_mul_of_nonneg_left hle hc
    _ = c * F m ω + c * F n (T^[m] ω) := mul_add c _ _

/-- Nonnegative scalar `SMul` multiple of a subadditive cocycle over `T`. -/
theorem IsSubadditiveCocycle.smul (hF : IsSubadditiveCocycle T F μ) {c : ℝ} (hc : 0 ≤ c) :
    IsSubadditiveCocycle T (fun n ↦ c • F n) μ :=
  hF.const_mul hc

/-- Nonnegative linear combination `a * F n ω + b * G n ω` (`a, b ≥ 0`) of two subadditive cocycles
over `T`. -/
theorem IsSubadditiveCocycle.linear_combination (hF : IsSubadditiveCocycle T F μ)
    (hG : IsSubadditiveCocycle T G μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSubadditiveCocycle T (fun n ω ↦ a * F n ω + b * G n ω) μ :=
  (hF.const_mul ha).add (hG.const_mul hb)

/-- Pointwise maximum `max (F n ω) (G n ω)` of two subadditive cocycles over `T`. -/
theorem IsSubadditiveCocycle.max (hF : IsSubadditiveCocycle T F μ)
    (hG : IsSubadditiveCocycle T G μ) :
    IsSubadditiveCocycle T (fun n ω ↦ max (F n ω) (G n ω)) μ := by
  refine ⟨fun n hn ↦ (hF.integrable hn).sup (hG.integrable hn), fun m n hm hn ↦ ?_⟩
  filter_upwards [hF.apply_add_ae_le hm hn, hG.apply_add_ae_le hm hn] with ω h1 h2
  exact max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- For any positive step size `k ≥ 1`, sampling `F` at multiples `n * k` yields a subadditive
cocycle over the iterate `T^[k]`. -/
theorem IsSubadditiveCocycle.iterate (hF : IsSubadditiveCocycle T F μ) {k : ℕ} (hk : 1 ≤ k) :
    IsSubadditiveCocycle (T^[k]) (fun n ↦ F (n * k)) μ := by
  refine ⟨fun n hn ↦ hF.integrable (Nat.mul_pos hn hk), fun m n hm hn ↦ ?_⟩
  dsimp only
  rw [add_mul]
  filter_upwards [hF.apply_add_ae_le (Nat.mul_pos hm hk) (Nat.mul_pos hn hk)] with ω hle
  simpa only [← Function.iterate_mul, mul_comm k m] using hle

/-- The *nonpositive additive normalization*
$\widetilde{F}_n(\omega) := F_n(\omega) - S_n F_1(\omega)$ subtracting the Birkhoff sum of the
unit-horizon observable `F 1` from `F n`. -/
def nonposSubadditiveNormalization {α : Type*} (T : α → α) (F : ℕ → α → ℝ) : ℕ → α → ℝ :=
  fun n ω ↦ F n ω - birkhoffSum T (F 1) n ω

/-- Definitional expansion of `nonposSubadditiveNormalization`. -/
lemma nonposSubadditiveNormalization_def {α : Type*} (T : α → α) (F : ℕ → α → ℝ) :
    nonposSubadditiveNormalization T F = fun n ω ↦ F n ω - birkhoffSum T (F 1) n ω :=
  rfl

/-- Pointwise evaluation of `nonposSubadditiveNormalization` at horizon `n` and point `ω`. -/
@[simp, grind =]
lemma nonposSubadditiveNormalization_apply {α : Type*} (T : α → α) (F : ℕ → α → ℝ) (n : ℕ)
    (ω : α) :
    nonposSubadditiveNormalization T F n ω = F n ω - birkhoffSum T (F 1) n ω :=
  rfl

/-- Every positive-horizon member `F n` (`n ≥ 1`) of a subadditive cocycle over `T` is dominated
`μ`-almost everywhere by the Birkhoff sum `birkhoffSum T (F 1) n`. -/
theorem IsSubadditiveCocycle.ae_le_birkhoffSum (hF : IsSubadditiveCocycle T F μ)
    {n : ℕ} (hn : 1 ≤ n) :
    F n ≤ᵐ[μ] birkhoffSum T (F 1) n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [zero_add, birkhoffSum_one]
      exact EventuallyLE.rfl
    · filter_upwards [hF.apply_add_ae_le hm le_rfl, ih hm] with ω hstep hih
      rw [birkhoffSum_succ_apply]
      linarith

/-- If `T` preserves `μ` and `F` is a subadditive cocycle over `T`, then
`nonposSubadditiveNormalization T F` is a subadditive cocycle over `T`. -/
theorem IsSubadditiveCocycle.nonposSubadditiveNormalization (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ) :
    IsSubadditiveCocycle T (MeasureTheory.nonposSubadditiveNormalization T F) μ := by
  simpa only [nonposSubadditiveNormalization_def, sub_eq_add_neg] using
    hF.add (hT.isSubadditiveCocycle_neg_birkhoffSum (hF.integrable le_rfl))

/-- For any subadditive cocycle `F` over `T` and every `n ≥ 1`,
`nonposSubadditiveNormalization T F n` is nonpositive `μ`-almost everywhere. -/
theorem IsSubadditiveCocycle.nonposSubadditiveNormalization_ae_nonpos
    (hF : IsSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.nonposSubadditiveNormalization T F n ≤ᵐ[μ] 0 := by
  filter_upwards [hF.ae_le_birkhoffSum hn] with ω hle
  simp [hle]

/-- Normalized expectation identity for `nonposSubadditiveNormalization` at horizon `n ≥ 1`. -/
theorem IsSubadditiveCocycle.integral_nonposSubadditiveNormalization_div
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, MeasureTheory.nonposSubadditiveNormalization T F n ω ∂μ) / (n : ℝ) =
      (∫ ω, F n ω ∂μ) / (n : ℝ) - ∫ ω, F 1 ω ∂μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub :
      ∫ ω, MeasureTheory.nonposSubadditiveNormalization T F n ω ∂μ =
        (∫ ω, F n ω ∂μ) - (n : ℝ) * ∫ ω, F 1 ω ∂μ := by
    simp only [nonposSubadditiveNormalization_apply]
    rw [integral_sub (hF.integrable hn) (integrable_birkhoffSum hT (hF.integrable le_rfl) n),
      integral_birkhoffSum hT (hF.integrable le_rfl) n]
  rw [hsub, sub_div, mul_div_cancel_left₀ _ hn0]

/-- Bounded-belowness of normalized expectations is invariant under
`nonposSubadditiveNormalization`. -/
theorem IsSubadditiveCocycle.bddBelow_nonposSubadditiveNormalization_iff
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ) :
    BddBelow
      ((fun n : ℕ ↦
        (∫ ω, MeasureTheory.nonposSubadditiveNormalization T F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) ↔
      BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c + ∫ ω, F 1 ω ∂μ, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c - ∫ ω, F 1 ω ∂μ, ?_⟩⟩
  · rintro _ ⟨n, hn, rfl⟩
    have h : c ≤ (∫ ω, MeasureTheory.nonposSubadditiveNormalization T F n ω ∂μ) / (n : ℝ) :=
      hc ⟨n, hn, rfl⟩
    dsimp only
    rw [hF.integral_nonposSubadditiveNormalization_div hT hn] at h
    linarith
  · rintro _ ⟨n, hn, rfl⟩
    have h : c ≤ (∫ ω, F n ω ∂μ) / (n : ℝ) := hc ⟨n, hn, rfl⟩
    dsimp only
    rw [hF.integral_nonposSubadditiveNormalization_div hT hn]
    linarith

/-- Under `BddBelow`, `nonposSubadditiveNormalization` shifts `subadditiveConstant` by
`-∫ ω, F 1 ω ∂μ`. -/
theorem IsSubadditiveCocycle.subadditiveConstant_nonposSubadditiveNormalization
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    subadditiveConstant (MeasureTheory.nonposSubadditiveNormalization T F) μ =
      subadditiveConstant F μ - ∫ ω, F 1 ω ∂μ := by
  let g : ℕ → ℝ := fun n ↦
    (∫ ω, MeasureTheory.nonposSubadditiveNormalization T F n ω ∂μ) / (n : ℝ)
  have hbdd_norm : BddBelow (g '' Set.Ici 1) :=
    (hF.bddBelow_nonposSubadditiveNormalization_iff hT).mpr hbdd
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    have hle := subadditiveConstant_le_integral_div hbdd_norm hn
    dsimp only
    rw [hF.integral_nonposSubadditiveNormalization_div hT hn] at hle
    linarith
  · refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    dsimp only
    rw [hF.integral_nonposSubadditiveNormalization_div hT hn]
    exact sub_le_sub_right (subadditiveConstant_le_integral_div hbdd hn) _

end ClosureAndNormalization

section FeketeExpectationAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω}

/-- **Expectation subadditivity.** Extending the expectations `∫ ω, F n ω ∂μ` (`n ≥ 1`) by `0` at
`n = 0` yields a subadditive sequence `ℕ → ℝ`. -/
theorem IsSubadditiveCocycle.subadditive_expectationSeq (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ) :
    Subadditive (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ∫ ω, F n ω ∂μ) := by
  intro m n
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hmn0 : m + n ≠ 0 := by omega
  simp only [hm0, hn0, hmn0, ↓reduceIte]
  have hint_m : Integrable (F m) μ := hF.integrable hm
  have hint_n_comp : Integrable (fun ω ↦ F n (T^[m] ω)) μ :=
    integrable_comp_measurePreserving (hT.iterate m) (hF.integrable hn)
  calc
    ∫ ω, F (m + n) ω ∂μ
        ≤ ∫ ω, (F m ω + F n (T^[m] ω)) ∂μ :=
          integral_mono_ae (hF.integrable (by omega)) (hint_m.add hint_n_comp)
            (hF.apply_add_ae_le hm hn)
    _ = (∫ ω, F m ω ∂μ) + ∫ ω, F n (T^[m] ω) ∂μ := integral_add hint_m hint_n_comp
    _ = (∫ ω, F m ω ∂μ) + ∫ ω, F n ω ∂μ := by
          rw [integral_comp_measurePreserving (hT.iterate m) (hF.integrable hn)]

/-- For every `n ≥ 1`, the normalized expectation `(∫ ω, F n ω ∂μ) / n` is bounded above by the
unit-step expectation `∫ ω, F 1 ω ∂μ`. -/
theorem IsSubadditiveCocycle.integral_div_le_integral_one (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, F n ω ∂μ) / (n : ℝ) ≤ ∫ ω, F 1 ω ∂μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, mul_comm]
  calc
    ∫ ω, F n ω ∂μ ≤ ∫ ω, birkhoffSum T (F 1) n ω ∂μ :=
      integral_mono_ae (hF.integrable hn) (integrable_birkhoffSum hT (hF.integrable le_rfl) n)
        (hF.ae_le_birkhoffSum hn)
    _ = (n : ℝ) * ∫ ω, F 1 ω ∂μ := integral_birkhoffSum hT (hF.integrable le_rfl) n

/-- **Fekete time-constant convergence for subadditive cocycles.** If `T` preserves `μ`, `F` is a
subadditive cocycle over `T`, and the normalized expectations `(∫ ω, F n ω ∂μ) / n` (`n ≥ 1`) are
bounded below, then `(∫ ω, F n ω ∂μ) / n` converges to `subadditiveConstant F μ` as `n → ∞`. -/
theorem IsSubadditiveCocycle.tendsto_integral_div_subadditiveConstant
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) atTop (𝓝 (subadditiveConstant F μ)) := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ∫ ω, F n ω ∂μ
  have hu : Subadditive u := hF.subadditive_expectationSeq hT
  obtain ⟨c, hc⟩ := hbdd
  have hbdd_range : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨min c 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [u]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hcn : c ≤ (∫ ω, F n ω ∂μ) / (n : ℝ) := hc ⟨n, hn, rfl⟩
      simpa [u, hn0] using (min_le_left c 0).trans hcn
  have hlim_tendsto : Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 hu.lim) :=
    hu.tendsto_lim hbdd_range
  have hlim_eq : hu.lim = subadditiveConstant F μ := by
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      simpa [u, hn0] using hu.lim_le_div hbdd_range hn0
    · refine ge_of_tendsto hlim_tendsto ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simpa [u, hn0] using subadditiveConstant_le_integral_div ⟨c, hc⟩ hn
  rw [← hlim_eq]
  refine hlim_tendsto.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn0
  simp [u, hn0]

/-- For every `k ≥ 1`, the normalized expectations of the `k`-step sampled sequence
`fun n ↦ F (n * k)` are bounded below whenever those of `F` are bounded below. -/
theorem bddBelow_integral_div_iterate_of_bddBelow
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1))
    {k : ℕ} (hk : 1 ≤ k) :
    BddBelow ((fun n : ℕ ↦ (∫ ω, F (n * k) ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
  obtain ⟨c, hc⟩ := (bddBelow_integral_div_Ici_iff F μ).mp hbdd
  refine (bddBelow_integral_div_Ici_iff (fun n ↦ F (n * k)) μ).mpr ⟨c * k, fun n hn ↦ ?_⟩
  have hnk := hc (n * k) (Nat.mul_pos hn hk)
  push_cast at hnk
  linarith

/-- **Rescaling of the asymptotic time constant under $k$-step sampling.** For `k ≥ 1`, sampling a
bounded-below subadditive cocycle along `n * k` scales `subadditiveConstant` by `(k : ℝ)`. -/
theorem IsSubadditiveCocycle.subadditiveConstant_iterate (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1))
    {k : ℕ} (hk : 1 ≤ k) :
    subadditiveConstant (fun n ↦ F (n * k)) μ = (k : ℝ) * subadditiveConstant F μ := by
  have hbdd_k : BddBelow ((fun n : ℕ ↦ (∫ ω, F (n * k) ω ∂μ) / (n : ℝ)) '' Set.Ici 1) :=
    bddBelow_integral_div_iterate_of_bddBelow hbdd hk
  have hlim_k := (hF.iterate hk).tendsto_integral_div_subadditiveConstant (hT.iterate k) hbdd_k
  have hmul_top : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hk) tendsto_id
  have hsubseq := (hF.tendsto_integral_div_subadditiveConstant hT hbdd).comp hmul_top
  have hscaled := hsubseq.const_mul (k : ℝ)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscaled' :
      Tendsto (fun n : ℕ ↦ (∫ ω, F (n * k) ω ∂μ) / (n : ℝ)) atTop
        (𝓝 ((k : ℝ) * subadditiveConstant F μ)) := by
    refine hscaled.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_mul]
    rw [← mul_div_assoc, mul_comm (k : ℝ), mul_div_mul_right _ _ hk0]
  exact tendsto_nhds_unique hlim_k hscaled'

end FeketeExpectationAsymptotics

section OrbitRealizationAndBlockDomination

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {F : ℕ → Ω → ℝ} {μ : Measure Ω}

/-- **Forward-invariant full-measure orbit realization.** If `T` preserves `μ` and `F` is a
subadditive cocycle over `T`, there exists a `T`-forward-invariant set `Ω₀` of full `μ`-measure on
which `F (m + n) (T^[j] ω) ≤ F m (T^[j] ω) + F n (T^[j + m] ω)` holds simultaneously for all
`j ∈ ℕ` and all `m, n ≥ 1`. -/
theorem IsSubadditiveCocycle.exists_forwardInvariant_ae_orbit_subadditive
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ) :
    ∃ Ω₀ : Set Ω, μ Ω₀ᶜ = 0 ∧ MapsTo T Ω₀ Ω₀ ∧
      ∀ ω ∈ Ω₀, ∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        F (m + n) (T^[j] ω) ≤ F m (T^[j] ω) + F n (T^[j + m] ω) := by
  have hpair (m n : ℕ) :
      ∀ᵐ ω ∂μ, 1 ≤ m → 1 ≤ n → F (m + n) ω ≤ F m ω + F n (T^[m] ω) := by
    by_cases hm : 1 ≤ m; swap
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    by_cases hn : 1 ≤ n; swap
    · exact Eventually.of_forall fun _ _ h ↦ (hn h).elim
    exact (hF.apply_add_ae_le hm hn).mono fun _ h _ _ ↦ h
  have hall_mn :
      ∀ᵐ ω ∂μ, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → F (m + n) ω ≤ F m ω + F n (T^[m] ω) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hpair m n
  have hall_j :
      ∀ᵐ ω ∂μ, ∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        F (m + n) (T^[j] ω) ≤ F m (T^[j] ω) + F n (T^[j + m] ω) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [(hT.iterate j).quasiMeasurePreserving.ae hall_mn] with ω hω m n hm hn
    simpa only [add_comm j m, Function.iterate_add_apply] using hω m n hm hn
  let Ω₀ : Set Ω :=
    {ω | ∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      F (m + n) (T^[j] ω) ≤ F m (T^[j] ω) + F n (T^[j + m] ω)}
  refine ⟨Ω₀, mem_ae_iff.mp hall_j, ?_, fun ω hω ↦ hω⟩
  intro ω hω j m n hm hn
  simpa only [Function.iterate_succ_apply, Nat.succ_add] using hω (j + 1) hm hn

/-- **Block Birkhoff domination.** For any subadditive cocycle `F` over `T` and all integers
`k ≥ 1` and `m ≥ 1`, `F (m * k)` is dominated `μ`-almost everywhere by the `m`-step Birkhoff sum
`birkhoffSum (T^[k]) (F k) m` along `T^[k]`. -/
theorem IsSubadditiveCocycle.apply_mul_ae_le_birkhoffSum
    (hF : IsSubadditiveCocycle T F μ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    F (m * k) ≤ᵐ[μ] birkhoffSum (T^[k]) (F k) m := by
  simpa only [one_mul] using (hF.iterate hk).ae_le_birkhoffSum hm

end OrbitRealizationAndBlockDomination

section TwoPointWitnesses

/-- Zero-mean ±1 observable on `Bool` sending `true` to `1` and `false` to `-1`. -/
def strictSubadditiveWitnessObs (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional expansion of `strictSubadditiveWitnessObs`. -/
lemma strictSubadditiveWitnessObs_def :
    strictSubadditiveWitnessObs = fun b : Bool ↦ if b then (1 : ℝ) else -1 :=
  rfl

/-- Value of `strictSubadditiveWitnessObs` at `true`. -/
@[simp, grind =]
lemma strictSubadditiveWitnessObs_true : strictSubadditiveWitnessObs true = 1 :=
  rfl

/-- Value of `strictSubadditiveWitnessObs` at `false`. -/
@[simp, grind =]
lemma strictSubadditiveWitnessObs_false : strictSubadditiveWitnessObs false = -1 :=
  rfl

/-- Concrete nonnegative subadditive cocycle `max 0 (S_n f)` over the ergodic flip `not` on
`(Bool, uniformBoolMeasure)` exhibiting strict inequality `γ(F, μ) < ∫ F_1 dμ`. -/
def strictSubadditiveWitnessCocycle (n : ℕ) (b : Bool) : ℝ :=
  max 0 (birkhoffSum not strictSubadditiveWitnessObs n b)

/-- Definitional expansion of `strictSubadditiveWitnessCocycle`. -/
lemma strictSubadditiveWitnessCocycle_def :
    strictSubadditiveWitnessCocycle =
      fun n b ↦ max 0 (birkhoffSum not strictSubadditiveWitnessObs n b) :=
  rfl

/-- Pointwise evaluation of `strictSubadditiveWitnessCocycle`. -/
@[simp, grind =]
lemma strictSubadditiveWitnessCocycle_apply (n : ℕ) (b : Bool) :
    strictSubadditiveWitnessCocycle n b =
      max 0 (birkhoffSum not strictSubadditiveWitnessObs n b) :=
  rfl

/-- `strictSubadditiveWitnessCocycle` is everywhere nonnegative. -/
theorem strictSubadditiveWitnessCocycle_nonneg (n : ℕ) (b : Bool) :
    0 ≤ strictSubadditiveWitnessCocycle n b :=
  le_max_left _ _

/-- `strictSubadditiveWitnessCocycle` is a subadditive cocycle over `not` with respect to
`uniformBoolMeasure`. -/
theorem isSubadditiveCocycle_strictSubadditiveWitnessCocycle :
    IsSubadditiveCocycle not strictSubadditiveWitnessCocycle uniformBoolMeasure :=
  (IsSubadditiveCocycle.zero not uniformBoolMeasure).max
    (measurePreserving_not_uniformBoolMeasure.isSubadditiveCocycle_birkhoffSum
      Integrable.of_finite)

/-- The normalized expectations of `strictSubadditiveWitnessCocycle` on `Set.Ici 1` are bounded
below in `ℝ`. -/
theorem bddBelow_strictSubadditiveWitnessCocycle :
    BddBelow
      ((fun n : ℕ ↦
        (∫ b, strictSubadditiveWitnessCocycle n b ∂uniformBoolMeasure) / (n : ℝ)) ''
        Set.Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (integral_nonneg (strictSubadditiveWitnessCocycle_nonneg n)) (Nat.cast_nonneg n)

/-- At horizon `n = 1`, `∫ b, strictSubadditiveWitnessCocycle 1 b ∂uniformBoolMeasure = 1 / 2`. -/
theorem integral_strictSubadditiveWitnessCocycle_one :
    ∫ b, strictSubadditiveWitnessCocycle 1 b ∂uniformBoolMeasure = 1 / 2 := by
  rw [uniformBoolMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  norm_num [birkhoffSum]

/-- At horizon `n = 2`, consecutive `±1` observations cancel along `not`, so
`strictSubadditiveWitnessCocycle 2` vanishes identically. -/
theorem strictSubadditiveWitnessCocycle_two (b : Bool) :
    strictSubadditiveWitnessCocycle 2 b = 0 := by
  cases b <;> norm_num [birkhoffSum, Finset.sum_range_succ]

/-- The asymptotic time constant of `strictSubadditiveWitnessCocycle` under `uniformBoolMeasure`
vanishes. -/
theorem subadditiveConstant_strictSubadditiveWitnessCocycle :
    subadditiveConstant strictSubadditiveWitnessCocycle uniformBoolMeasure = 0 := by
  refine le_antisymm ?_ ?_
  · have h2 :=
      subadditiveConstant_le_integral_div bddBelow_strictSubadditiveWitnessCocycle
        (by norm_num : 1 ≤ 2)
    simpa only [strictSubadditiveWitnessCocycle_two, integral_zero, zero_div] using h2
  · refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (integral_nonneg (strictSubadditiveWitnessCocycle_nonneg n))
      (Nat.cast_nonneg n)

/-- **Strict subadditivity witness over ergodic dynamics.** Under `(Bool, uniformBoolMeasure)` and
the ergodic flip `not`, `strictSubadditiveWitnessCocycle` satisfies
`subadditiveConstant = 0 < 1 / 2 = ∫ F 1 ∂uniformBoolMeasure`. -/
theorem subadditiveConstant_strictSubadditiveWitnessCocycle_lt_integral_one :
    subadditiveConstant strictSubadditiveWitnessCocycle uniformBoolMeasure <
      ∫ b, strictSubadditiveWitnessCocycle 1 b ∂uniformBoolMeasure := by
  rw [subadditiveConstant_strictSubadditiveWitnessCocycle,
    integral_strictSubadditiveWitnessCocycle_one]
  norm_num

/-- Positive nontrivial witness for `IsSubadditiveCocycle`: on the nontrivial ergodic probability
space `(Bool, uniformBoolMeasure, not)`, there exists a bounded-below subadditive cocycle whose
asymptotic time constant is strictly smaller than its unit-horizon expectation. -/
theorem exists_nontrivial_isSubadditiveCocycle :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (F : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        IsSubadditiveCocycle T F μ ∧
        BddBelow ((fun n : ℕ ↦ (∫ b, F n b ∂μ) / (n : ℝ)) '' Set.Ici 1) ∧
        subadditiveConstant F μ < ∫ b, F 1 b ∂μ :=
  ⟨uniformBoolMeasure, not, strictSubadditiveWitnessCocycle, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, isSubadditiveCocycle_strictSubadditiveWitnessCocycle,
    bddBelow_strictSubadditiveWitnessCocycle,
    subadditiveConstant_strictSubadditiveWitnessCocycle_lt_integral_one⟩

/-- Negative nontrivial witness for `IsSubadditiveCocycle`: on the nontrivial ergodic probability
space `(Bool, uniformBoolMeasure, not)`, the integrable quadratic sequence `G n _ := (n : ℝ) ^ 2`
is *not* a subadditive cocycle. -/
theorem exists_nontrivial_not_isSubadditiveCocycle :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (G : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (G n) μ) ∧ ¬ IsSubadditiveCocycle T G μ := by
  refine ⟨uniformBoolMeasure, not, fun n _ ↦ (n : ℝ) ^ 2, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, fun _ _ ↦ Integrable.of_finite, ?_⟩
  intro hG
  obtain ⟨_, hle⟩ := (hG.apply_add_ae_le (m := 1) (n := 1) le_rfl le_rfl).exists
  norm_num at hle

end TwoPointWitnesses

end MeasureTheory
