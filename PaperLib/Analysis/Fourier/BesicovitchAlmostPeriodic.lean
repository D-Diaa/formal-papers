module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz


/-!
# Besicovitch Almost Periodic Functions and Følner Fourier–Bohr Analysis

Trigonometric polynomials `PontryaginDual.trigPolySubalg G`, Følner Fourier–Bohr averages and
coefficients (`MeasureTheory.fourierBohrAvg`, `HasFourierBohrCoeff`, `fourierBohrCoeff`), character
orthogonality, the Besicovitch $L^2$-seminorm `MeasureTheory.besicovitchSeminorm`, and
`MeasureTheory.IsBesicovitchAlmostPeriodic` with Pythagoras, Bessel, countable spectrum, Parseval,
and `Multiplicative ℤ` witnesses under standard Lean axioms.
-/

public section
noncomputable section
open Filter Set Topology
open scoped ENNReal Pointwise symmDiff
namespace PontryaginDual
variable (G : Type*) [CommGroup G] [TopologicalSpace G]
/-- Linear evaluation of finitely supported combinations of continuous characters. -/
def evalTrigPoly : (PontryaginDual G →₀ ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun c t := c.sum fun χ a ↦ a * (χ t : ℂ)
  map_add' c₁ c₂ := by ext t; simp [Finsupp.sum_add_index', add_mul]
  map_smul' r c := by
    ext t; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]; simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Unapplied unfolding lemma for `PontryaginDual.evalTrigPoly`. -/
theorem evalTrigPoly_def (c : PontryaginDual G →₀ ℂ) :
    evalTrigPoly G c = fun t ↦ c.sum fun χ a ↦ a * (χ t : ℂ) := by ext t; dsimp [evalTrigPoly]
variable {G}
@[simp, grind =] theorem evalTrigPoly_apply (c : PontryaginDual G →₀ ℂ) (t : G) :
    evalTrigPoly G c t = c.sum fun χ a ↦ a * (χ t : ℂ) := by dsimp [evalTrigPoly]
/-- Evaluation of a single weighted character `Finsupp.single χ a`. -/
theorem evalTrigPoly_single (χ : PontryaginDual G) (a : ℂ) (t : G) :
    evalTrigPoly G (Finsupp.single χ a) t = a * (χ t : ℂ) := by
  rw [evalTrigPoly_apply]; simp [Finsupp.sum_single_index]
@[simp] theorem evalTrigPoly_single_eq (χ : PontryaginDual G) (a : ℂ) :
    evalTrigPoly G (Finsupp.single χ a) = fun t ↦ a * (χ t : ℂ) := by
  ext t; exact evalTrigPoly_single χ a t
private lemma evalTrigPoly_mulCoeff (c₁ c₂ : PontryaginDual G →₀ ℂ) :
    evalTrigPoly G (c₁.sum fun χ₁ a₁ ↦ c₂.sum fun χ₂ a₂ ↦ Finsupp.single (χ₁ * χ₂) (a₁ * a₂)) =
      evalTrigPoly G c₁ * evalTrigPoly G c₂ := by
  have h1 : evalTrigPoly G
      (c₁.sum fun χ₁ a₁ ↦ c₂.sum fun χ₂ a₂ ↦ Finsupp.single (χ₁ * χ₂) (a₁ * a₂)) =
      c₁.sum fun χ₁ a₁ ↦ c₂.sum fun χ₂ a₂ ↦
        evalTrigPoly G (Finsupp.single (χ₁ * χ₂) (a₁ * a₂)) := by
    rw [map_finsuppSum]; exact Finsupp.sum_congr fun _ _ ↦ map_finsuppSum _ _ _
  rw [h1]; ext t
  simp only [Pi.mul_apply, Finsupp.sum, Finset.sum_apply, evalTrigPoly_single_eq,
    evalTrigPoly_apply]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ₂ _ ↦ ?_
  change c₁ χ₁ * c₂ χ₂ * ((χ₁ t * χ₂ t : Circle) : ℂ) = _; rw [Circle.coe_mul]; ring
private lemma evalTrigPoly_starCoeff (c : PontryaginDual G →₀ ℂ) :
    evalTrigPoly G (c.sum fun χ a ↦ Finsupp.single χ⁻¹ (star a)) = star (evalTrigPoly G c) := by
  have h1 : evalTrigPoly G (c.sum fun χ a ↦ Finsupp.single χ⁻¹ (star a)) =
      c.sum fun χ a ↦ evalTrigPoly G (Finsupp.single χ⁻¹ (star a)) :=
    map_finsuppSum (evalTrigPoly G).toAddMonoidHom c _
  rw [h1]; ext t
  simp only [Pi.star_apply, Finsupp.sum, Finset.sum_apply, evalTrigPoly_single_eq,
    evalTrigPoly_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  change star (c χ) * (((χ t)⁻¹ : Circle) : ℂ) = star (c χ) * (starRingEnd ℂ) (χ t : ℂ)
  rw [Circle.coe_inv_eq_conj]
variable (G) in
/-- The unital $\mathbb{C}$-$\ast$-subalgebra of trigonometric polynomials in `G → ℂ`. -/
def trigPolySubalg : StarSubalgebra ℂ (G → ℂ) where
  carrier := Set.range (evalTrigPoly G)
  add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, map_add (evalTrigPoly G) c₁ c₂⟩
  zero_mem' := ⟨0, map_zero (evalTrigPoly G)⟩
  mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨_, evalTrigPoly_mulCoeff c₁ c₂⟩
  one_mem' := ⟨Finsupp.single 1 1, by ext t; simp⟩
  algebraMap_mem' r := ⟨Finsupp.single 1 r, by ext t; simp⟩
  star_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨_, evalTrigPoly_starCoeff c⟩
/-- Membership characterization for `PontryaginDual.trigPolySubalg G`. -/
@[simp, grind =] theorem mem_trigPolySubalg_iff {p : G → ℂ} :
    p ∈ trigPolySubalg G ↔ ∃ c : PontryaginDual G →₀ ℂ, evalTrigPoly G c = p := Iff.rfl
/-- Every continuous character belongs to `PontryaginDual.trigPolySubalg G`. -/
theorem char_mem_trigPolySubalg (χ : PontryaginDual G) :
    (fun t : G ↦ (χ t : ℂ)) ∈ trigPolySubalg G := ⟨Finsupp.single χ 1, by ext t; simp⟩
/-- Every `PontryaginDual.evalTrigPoly G c` belongs to `PontryaginDual.trigPolySubalg G`. -/
theorem evalTrigPoly_mem_trigPolySubalg (c : PontryaginDual G →₀ ℂ) :
    evalTrigPoly G c ∈ trigPolySubalg G := ⟨c, rfl⟩
/-- Every trigonometric polynomial on `G` is uniformly bounded. -/
theorem exists_norm_le_of_mem_trigPolySubalg {p : G → ℂ} (hp : p ∈ trigPolySubalg G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : G, ‖p t‖ ≤ M := by
  obtain ⟨c, rfl⟩ := hp
  refine ⟨∑ χ ∈ c.support, ‖c χ‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun t ↦ ?_⟩
  rw [evalTrigPoly_apply, Finsupp.sum]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by simp)
/-- Every trigonometric polynomial on `G` is continuous. -/
theorem continuous_of_mem_trigPolySubalg {p : G → ℂ} (hp : p ∈ trigPolySubalg G) :
    Continuous p := by
  obtain ⟨c, rfl⟩ := hp; rw [evalTrigPoly_def]; simp only [Finsupp.sum]; classical
  induction c.support using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert χ s hχ ih =>
      have h1 := (continuous_const (y := c χ)).mul (continuous_subtype_val.comp (map_continuous χ))
      have hadd : Continuous fun t : G ↦ c χ * (χ t : ℂ) + ∑ η ∈ s, c η * (η t : ℂ) := h1.add ih
      simpa only [Finset.sum_insert hχ] using hadd
end PontryaginDual
namespace MeasureTheory
section FourierBohr
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
/-- The Fourier–Bohr average of `h : G → ℂ` over `F : Set G` at frequency `χ`. -/
def fourierBohrAvg (m : Measure G) (F : Set G) (χ : PontryaginDual G) (h : G → ℂ) : ℂ :=
  (m F).toReal⁻¹ • ∫ t in F, h t * starRingEnd ℂ (χ t : ℂ) ∂m
/-- Unapplied unfolding identity for `MeasureTheory.fourierBohrAvg`. -/
theorem fourierBohrAvg_def (m : Measure G) (F : Set G) (χ : PontryaginDual G) :
    fourierBohrAvg m F χ = fun h ↦ (m F).toReal⁻¹ • ∫ t in F, h t * starRingEnd ℂ (χ t : ℂ) ∂m :=
  by ext h; dsimp [fourierBohrAvg]
@[simp, grind =] theorem fourierBohrAvg_apply (m : Measure G) (F : Set G) (χ : PontryaginDual G)
    (h : G → ℂ) :
    fourierBohrAvg m F χ h = (m F).toReal⁻¹ • ∫ t in F, h t * starRingEnd ℂ (χ t : ℂ) ∂m := by
  dsimp [fourierBohrAvg]
/-- The Fourier–Bohr average of the zero function vanishes. -/
theorem fourierBohrAvg_zero (m : Measure G) (F : Set G) (χ : PontryaginDual G) :
    fourierBohrAvg m F χ 0 = 0 := by simp
/-- Complex scalar linearity of `MeasureTheory.fourierBohrAvg`. -/
theorem fourierBohrAvg_smul (m : Measure G) (F : Set G) (χ : PontryaginDual G) (c : ℂ)
    (h : G → ℂ) : fourierBohrAvg m F χ (c • h) = c * fourierBohrAvg m F χ h := by
  simp only [fourierBohrAvg_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    Complex.real_smul]; ring
private lemma integrableOn_mul_conj_char [OpensMeasurableSpace G] {m : Measure G} {F : Set G}
    (χ : PontryaginDual G) {h : G → ℂ} (hh : IntegrableOn h F m) :
    IntegrableOn (fun t ↦ h t * starRingEnd ℂ (χ t : ℂ)) F m := by
  have hc : Continuous (fun t : G ↦ starRingEnd ℂ (χ t : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (map_continuous χ))
  exact (hh.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
/-- Additivity of `MeasureTheory.fourierBohrAvg` for functions integrable on `F`. -/
theorem fourierBohrAvg_add [OpensMeasurableSpace G] (m : Measure G) (F : Set G)
    (χ : PontryaginDual G) {h₁ h₂ : G → ℂ} (hh₁ : IntegrableOn h₁ F m)
    (hh₂ : IntegrableOn h₂ F m) :
    fourierBohrAvg m F χ (h₁ + h₂) = fourierBohrAvg m F χ h₁ + fourierBohrAvg m F χ h₂ := by
  simp only [fourierBohrAvg_apply, Pi.add_apply, add_mul]
  rw [integral_add (integrableOn_mul_conj_char χ hh₁) (integrableOn_mul_conj_char χ hh₂), smul_add]
/-- Subtractivity of `MeasureTheory.fourierBohrAvg` for functions integrable on `F`. -/
theorem fourierBohrAvg_sub [OpensMeasurableSpace G] (m : Measure G) (F : Set G)
    (χ : PontryaginDual G) {h₁ h₂ : G → ℂ} (hh₁ : IntegrableOn h₁ F m)
    (hh₂ : IntegrableOn h₂ F m) :
    fourierBohrAvg m F χ (h₁ - h₂) = fourierBohrAvg m F χ h₁ - fourierBohrAvg m F χ h₂ := by
  simp only [fourierBohrAvg_apply, Pi.sub_apply, sub_mul]
  rw [integral_sub (integrableOn_mul_conj_char χ hh₁) (integrableOn_mul_conj_char χ hh₂), smul_sub]
/-- Uniform bound on `MeasureTheory.fourierBohrAvg` when `m F ≠ ⊤`. -/
theorem norm_fourierBohrAvg_le_of_norm_le (m : Measure G) {F : Set G} (hF : m F ≠ ⊤)
    (χ : PontryaginDual G) {h : G → ℂ} {M : ℝ} (hh : ∀ t : G, ‖h t‖ ≤ M) :
    ‖fourierBohrAvg m F χ h‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (h 1)).trans (hh 1)
  rw [fourierBohrAvg_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  rcases eq_or_ne (m F) 0 with hm0 | hm0
  · simp [hm0, hM]
  · have hv : 0 < (m F).toReal := ENNReal.toReal_pos hm0 hF
    have hle : ‖∫ t in F, h t * starRingEnd ℂ (χ t : ℂ) ∂m‖ ≤ M * (m F).toReal :=
      norm_setIntegral_le_of_norm_le_const hF.lt_top fun t _ ↦ by simpa using hh t
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hv.le)).trans_eq (by field_simp [hv.ne'])
/-- Cauchy–Schwarz bound for `MeasureTheory.fourierBohrAvg`. -/
theorem norm_fourierBohrAvg_le_sqrt (m : Measure G) {F : Set G} (hF : m F ≠ ⊤)
    (χ : PontryaginDual G) {h : G → ℂ} (hh : IntegrableOn h F m)
    (hh2 : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) F m) :
    ‖fourierBohrAvg m F χ h‖ ≤ Real.sqrt ((m F).toReal⁻¹ * ∫ t in F, ‖h t‖ ^ 2 ∂m) := by
  rcases eq_or_ne (m F) 0 with hm0 | hm0
  · simp [hm0]
  · have hv : 0 < (m F).toReal := ENNReal.toReal_pos hm0 hF
    have instFin : Fact (m F < ⊤) := ⟨hF.lt_top⟩; let a : ℝ := (m F).toReal⁻¹ * ∫ t in F, ‖h t‖ ∂m
    have hbound1 : ‖fourierBohrAvg m F χ h‖ ≤ a := by
      rw [fourierBohrAvg_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv.le)]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (by simp))
        (inv_nonneg.mpr hv.le)
    have hquad : 0 ≤ ∫ t in F, ((‖h t‖ ^ 2 - 2 * a * ‖h t‖) + a ^ 2) ∂m := integral_nonneg
      fun t ↦ by change 0 ≤ (‖h t‖ ^ 2 - 2 * a * ‖h t‖) + a ^ 2; nlinarith [sq_nonneg (‖h t‖ - a)]
    rw [integral_add (f := fun t ↦ ‖h t‖ ^ 2 - 2 * a * ‖h t‖) (g := fun _ ↦ a ^ 2)
        (Integrable.sub hh2 (hh.norm.const_mul (2 * a))) (integrableOn_const (hs := hF)),
      integral_sub (f := fun t ↦ ‖h t‖ ^ 2) (g := fun t ↦ 2 * a * ‖h t‖)
        hh2 (hh.norm.const_mul (2 * a)),
      integral_const_mul, setIntegral_const, Measure.real, smul_eq_mul] at hquad
    have hva : ∫ t in F, ‖h t‖ ∂m = (m F).toReal * a := by dsimp [a]; field_simp [hv.ne']
    have ha_sq : a ^ 2 ≤ (m F).toReal⁻¹ * ∫ t in F, ‖h t‖ ^ 2 ∂m := by
      rw [hva] at hquad; rw [le_inv_mul_iff₀ hv]; nlinarith
    exact hbound1.trans ((Real.le_sqrt
      (mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _ ↦ norm_nonneg _))
      (ha_sq.trans' (sq_nonneg a))).mpr ha_sq)
/-- Predicate stating that `h : G → ℂ` is eventually integrable along `A` and its Fourier–Bohr
averages at frequency `χ` converge to `c : ℂ`. -/
def HasFourierBohrCoeff (m : Measure G) (A : ℕ → Set G) (χ : PontryaginDual G) (h : G → ℂ)
    (c : ℂ) : Prop :=
  (∀ᶠ n in atTop, IntegrableOn h (A n) m) ∧
    Tendsto (fun n ↦ fourierBohrAvg m (A n) χ h) atTop (𝓝 c)
/-- Unfolding lemma for `MeasureTheory.HasFourierBohrCoeff`. -/
theorem hasFourierBohrCoeff_def (m : Measure G) (A : ℕ → Set G) (χ : PontryaginDual G) (h : G → ℂ)
    (c : ℂ) : HasFourierBohrCoeff m A χ h c = ((∀ᶠ n in atTop, IntegrableOn h (A n) m) ∧
      Tendsto (fun n ↦ fourierBohrAvg m (A n) χ h) atTop (𝓝 c)) := by dsimp [HasFourierBohrCoeff]
@[simp, grind =] theorem hasFourierBohrCoeff_iff (m : Measure G) (A : ℕ → Set G)
    (χ : PontryaginDual G) (h : G → ℂ) (c : ℂ) : HasFourierBohrCoeff m A χ h c ↔
      (∀ᶠ n in atTop, IntegrableOn h (A n) m) ∧
        Tendsto (fun n ↦ fourierBohrAvg m (A n) χ h) atTop (𝓝 c) := Iff.rfl
/-- Uniqueness of Fourier–Bohr coefficients along `A`. -/
theorem HasFourierBohrCoeff.unique {m : Measure G} {A : ℕ → Set G} {χ : PontryaginDual G}
    {h : G → ℂ} {c₁ c₂ : ℂ} (h₁ : HasFourierBohrCoeff m A χ h c₁)
    (h₂ : HasFourierBohrCoeff m A χ h c₂) : c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2
/-- The zero function has Fourier–Bohr coefficient `0`. -/
theorem HasFourierBohrCoeff.zero (m : Measure G) (A : ℕ → Set G) (χ : PontryaginDual G) :
    HasFourierBohrCoeff m A χ 0 0 := ⟨Eventually.of_forall fun _ ↦ integrableOn_zero, by simp⟩
/-- Scalar multiplication for `MeasureTheory.HasFourierBohrCoeff`. -/
theorem HasFourierBohrCoeff.smul {m : Measure G} {A : ℕ → Set G} {χ : PontryaginDual G}
    {h : G → ℂ} {c : ℂ} (r : ℂ) (hh : HasFourierBohrCoeff m A χ h c) :
    HasFourierBohrCoeff m A χ (r • h) (r * c) :=
  ⟨hh.1.mono fun _ hn ↦ hn.smul r,
    by simp_rw [fourierBohrAvg_smul]; exact tendsto_const_nhds.mul hh.2⟩
/-- Additivity for `MeasureTheory.HasFourierBohrCoeff`. -/
theorem HasFourierBohrCoeff.add [OpensMeasurableSpace G] {m : Measure G} {A : ℕ → Set G}
    {χ : PontryaginDual G} {h₁ h₂ : G → ℂ} {c₁ c₂ : ℂ}
    (hh₁ : HasFourierBohrCoeff m A χ h₁ c₁) (hh₂ : HasFourierBohrCoeff m A χ h₂ c₂) :
    HasFourierBohrCoeff m A χ (h₁ + h₂) (c₁ + c₂) :=
  ⟨(hh₁.1.and hh₂.1).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2, (hh₁.2.add hh₂.2).congr'
      ((hh₁.1.and hh₂.1).mono fun n ⟨h1, h2⟩ ↦ (fourierBohrAvg_add m (A n) χ h1 h2).symm)⟩
/-- Subtractivity for `MeasureTheory.HasFourierBohrCoeff`. -/
theorem HasFourierBohrCoeff.sub [OpensMeasurableSpace G] {m : Measure G} {A : ℕ → Set G}
    {χ : PontryaginDual G} {h₁ h₂ : G → ℂ} {c₁ c₂ : ℂ}
    (hh₁ : HasFourierBohrCoeff m A χ h₁ c₁) (hh₂ : HasFourierBohrCoeff m A χ h₂ c₂) :
    HasFourierBohrCoeff m A χ (h₁ - h₂) (c₁ - c₂) :=
  ⟨(hh₁.1.and hh₂.1).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2, (hh₁.2.sub hh₂.2).congr'
      ((hh₁.1.and hh₂.1).mono fun n ⟨h1, h2⟩ ↦ (fourierBohrAvg_sub m (A n) χ h1 h2).symm)⟩
/-- Finite-sum linearity for `MeasureTheory.HasFourierBohrCoeff`. -/
theorem HasFourierBohrCoeff.finset_sum [OpensMeasurableSpace G] {ι : Type*} (s : Finset ι)
    {m : Measure G} {A : ℕ → Set G} {χ : PontryaginDual G} {f : ι → G → ℂ} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HasFourierBohrCoeff m A χ (f i) (c i)) :
    HasFourierBohrCoeff m A χ (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasFourierBohrCoeff.zero m A χ
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Uniform-limit stability for `MeasureTheory.HasFourierBohrCoeff` on measurable functions. -/
theorem exists_hasFourierBohrCoeff_of_tendstoUniformly [OpensMeasurableSpace G] {m : Measure G}
    {A : ℕ → Set G} (hA : ∀ᶠ n in atTop, m (A n) < ⊤) (χ : PontryaginDual G)
    {u : ℕ → G → ℂ} {h : G → ℂ} {c : ℕ → ℂ} (hh_meas : AEStronglyMeasurable h m)
    (hu_unif : TendstoUniformly u h atTop) (hu_coeff : ∀ k, HasFourierBohrCoeff m A χ (u k) (c k)) :
    ∃ c₀ : ℂ, Tendsto c atTop (𝓝 c₀) ∧ HasFourierBohrCoeff m A χ h c₀ := by
  rw [Metric.tendstoUniformly_iff] at hu_unif
  have hc_cauchy : CauchySeq c := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hu_unif (ε / 3) (by linarith))
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    have hdiff_bdd : ∀ t : G, ‖(u j - u k) t‖ ≤ 2 * (ε / 3) := fun t ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (dist_triangle_left (u j t) (u k t) (h t)).trans (by linarith [hK j hj t, hK k hk t])
    have hbound_ev : ∀ᶠ n in atTop, dist (fourierBohrAvg m (A n) χ (u j))
        (fourierBohrAvg m (A n) χ (u k)) ≤ 2 * (ε / 3) := by
      filter_upwards [hA, (hu_coeff j).1, (hu_coeff k).1] with n hn h1 h2
      rw [dist_eq_norm, ← fourierBohrAvg_sub m (A n) χ h1 h2]
      exact norm_fourierBohrAvg_le_of_norm_le m hn.ne χ hdiff_bdd
    exact (le_of_tendsto_of_tendsto ((hu_coeff j).2.dist (hu_coeff k).2)
      tendsto_const_nhds hbound_ev).trans_lt (by linarith)
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  have hint_ev : ∀ᶠ n in atTop, IntegrableOn h (A n) m := by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hu_unif 1 zero_lt_one)
    filter_upwards [hA, (hu_coeff K₀).1] with n hn hK0_int
    have instFin : Fact (m (A n) < ⊤) := ⟨hn⟩
    have hdiff_int : IntegrableOn (h - u K₀) (A n) m :=
      Integrable.of_bound (hh_meas.restrict.sub hK0_int.aestronglyMeasurable) 1
        (Eventually.of_forall fun t ↦ by
          rw [Pi.sub_apply, ← dist_eq_norm]; exact (hK₀ K₀ le_rfl t).le)
    simpa [sub_add_cancel] using hdiff_int.add hK0_int
  refine ⟨c₀, hc₀, hint_ev, Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp ?_⟩
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hc₀ (ε / 3) (by linarith)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hu_unif (ε / 3) (by linarith)); let K : ℕ := max K₁ K₂
  have hK_tendsto := eventually_atTop.mpr
    (Metric.tendsto_atTop.mp (hu_coeff K).2 (ε / 3) (by linarith))
  filter_upwards [hA, hint_ev, (hu_coeff K).1, hK_tendsto] with n hn hh_int huK_int havgK
  have hdiff_avg :
      dist (fourierBohrAvg m (A n) χ h) (fourierBohrAvg m (A n) χ (u K)) ≤ ε / 3 := by
    rw [dist_eq_norm, ← fourierBohrAvg_sub m (A n) χ hh_int huK_int]
    exact norm_fourierBohrAvg_le_of_norm_le m hn.ne χ fun t ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]; exact (hK₂ K (le_max_right K₁ K₂) t).le
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith [hK₁ K (le_max_left K₁ K₂)])
/-- The canonical Fourier–Bohr coefficient of `h : G → ℂ` along `A` at frequency `χ`. -/
def fourierBohrCoeff (m : Measure G) (A : ℕ → Set G) (χ : PontryaginDual G) (h : G → ℂ) : ℂ := by
  classical
  exact if ∃ c, HasFourierBohrCoeff m A χ h c then
    limUnder atTop (fun n ↦ fourierBohrAvg m (A n) χ h) else 0
/-- Unfolding lemma for `MeasureTheory.fourierBohrCoeff`. -/
theorem fourierBohrCoeff_def (m : Measure G) (A : ℕ → Set G) (χ : PontryaginDual G) (h : G → ℂ) :
    fourierBohrCoeff m A χ h = (by
      classical exact if ∃ c, HasFourierBohrCoeff m A χ h c then
        limUnder atTop (fun n ↦ fourierBohrAvg m (A n) χ h) else 0) := by dsimp [fourierBohrCoeff]
/-- If `HasFourierBohrCoeff m A χ h c` holds, then `fourierBohrCoeff m A χ h = c`. -/
theorem HasFourierBohrCoeff.fourierBohrCoeff_eq {m : Measure G} {A : ℕ → Set G}
    {χ : PontryaginDual G} {h : G → ℂ} {c : ℂ} (hh : HasFourierBohrCoeff m A χ h c) :
    fourierBohrCoeff m A χ h = c := by
  rw [fourierBohrCoeff_def]; split_ifs with h_ex
  · exact hh.2.limUnder_eq
  · exact absurd ⟨c, hh⟩ h_ex
/-- If `∃ c, HasFourierBohrCoeff m A χ h c`, then `fourierBohrCoeff m A χ h` witnesses it. -/
theorem hasFourierBohrCoeff_fourierBohrCoeff {m : Measure G} {A : ℕ → Set G}
    {χ : PontryaginDual G} {h : G → ℂ} (hex : ∃ c, HasFourierBohrCoeff m A χ h c) :
    HasFourierBohrCoeff m A χ h (fourierBohrCoeff m A χ h) := by
  obtain ⟨c, hc⟩ := hex; rwa [hc.fourierBohrCoeff_eq]
omit [MeasurableSpace G] in
private lemma char_mul_conj_eq (η χ : PontryaginDual G) (t : G) :
    (η t : ℂ) * starRingEnd ℂ (χ t : ℂ) = (((η * χ⁻¹) t : Circle) : ℂ) := by
  change (η t : ℂ) * starRingEnd ℂ (χ t : ℂ) = (((η t) * (χ t)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
section FoelnerOrthogonality
variable [OpensMeasurableSpace G] [MeasurableMul G] {m : Measure G} [m.IsMulLeftInvariant]
  {A : ℕ → Set G}
/-- Character orthogonality along any Følner sequence `A` for a left-invariant measure `m`. -/
theorem hasFourierBohrCoeff_char (hA : IsFoelner G m atTop A) (η χ : PontryaginDual G) :
    HasFourierBohrCoeff m A χ (fun t ↦ (η t : ℂ))
      (by classical exact if η = χ then 1 else 0) := by
  classical
  refine ⟨hA.eventually_meas_ne_top.mono fun _ hn ↦ by
    have instFin : Fact (m _ < ⊤) := ⟨hn.lt_top⟩
    exact Integrable.of_bound
      (continuous_subtype_val.comp (map_continuous η)).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by simp), ?_⟩
  by_cases hηχ : η = χ
  · subst hηχ; simp only [↓reduceIte]; refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hA.eventually_meas_ne_zero, hA.eventually_meas_ne_top] with n hn0 hntop
    have hv : (m (A n)).toReal ≠ 0 := (ENNReal.toReal_pos hn0 hntop).ne'
    simp only [fourierBohrAvg_apply, char_mul_conj_eq, mul_inv_cancel, PontryaginDual.one_apply,
      Circle.coe_one, setIntegral_const, Measure.real, Complex.real_smul]
    norm_cast; rw [mul_one]; exact inv_mul_cancel₀ hv
  · simp only [hηχ, ↓reduceIte]; let ψ : PontryaginDual G := η * χ⁻¹
    obtain ⟨s, hs⟩ : ∃ s : G, (ψ s : ℂ) ≠ 1 := by
      by_contra h_all; push Not at h_all
      have hψ1 : ψ = 1 := PontryaginDual.ext fun s ↦ Circle.coe_inj.mp (h_all s)
      exact hηχ (by simpa [ψ] using congrArg (· * χ) hψ1)
    let w : ℂ := (ψ s : ℂ); let f : G → ℂ := fun t ↦ (ψ t : ℂ)
    have hf_meas := (continuous_subtype_val.comp (map_continuous ψ)).aestronglyMeasurable (μ := m)
    have hfoel_real :
        Tendsto (fun n ↦ (m ((s • A n) ∆ (A n))).toReal / (m (A n)).toReal) atTop (𝓝 0) := by
      have hcont := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (hA.tendsto_meas_smul_symmDiff s)
      simp only [Function.comp_def, ENNReal.toReal_zero] at hcont
      exact hcont.congr' (Eventually.of_forall fun _ ↦ ENNReal.toReal_div _ _)
    have hnorm_tendsto :
        Tendsto (fun n ↦ ‖(1 - w) * fourierBohrAvg m (A n) χ (fun t ↦ (η t : ℂ))‖)
          atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hfoel_real
      filter_upwards [hA.eventually_measurableSet, hA.eventually_meas_ne_zero,
        hA.eventually_meas_ne_top] with n hmeas hn0 hntop
      have hv : 0 < (m (A n)).toReal := ENNReal.toReal_pos hn0 hntop
      have hpre : (fun t : G ↦ s⁻¹ * t) ⁻¹' (A n) = s • A n := by
        ext t; simp [Set.mem_smul_set_iff_inv_smul_mem]
      have hs_meas : MeasurableSet (s • A n) := hpre ▸ measurable_const_mul s⁻¹ hmeas
      have hs_fin : m (s • A n) < ⊤ := by
        rw [← hpre, ← Measure.map_apply (measurable_const_mul s⁻¹) hmeas, map_mul_left_eq_self]
        exact hntop.lt_top
      have hshift_int : ∫ u in (s • A n), f u ∂m = w * ∫ t in A n, f t ∂m := by
        have hpre' : (fun t : G ↦ s * t) ⁻¹' (s • A n) = A n := by
          ext t; simp [Set.mem_smul_set_iff_inv_smul_mem]
        have h1 : ∫ u in (s • A n), f u ∂m = ∫ t in A n, f (s * t) ∂m := by
          calc
            ∫ u in (s • A n), f u ∂m = ∫ u in (s • A n), f u ∂Measure.map (fun t : G ↦ s * t) m :=
              by rw [map_mul_left_eq_self]
            _ = ∫ t in (fun t : G ↦ s * t) ⁻¹' (s • A n), f (s * t) ∂m :=
              (MeasurableEquiv.mulLeft s).measurableEmbedding.setIntegral_map f (s • A n)
            _ = ∫ t in A n, f (s * t) ∂m := by rw [hpre']
        rw [h1]
        have hfm : ∀ t : G, f (s * t) = w * f t := fun t ↦ by
          dsimp [f, w]; rw [map_mul, Circle.coe_mul]
        simp_rw [hfm]; rw [integral_const_mul]
      have instE : Fact (m (A n) < ⊤) := ⟨hntop.lt_top⟩
      have instF : Fact (m (s • A n) < ⊤) := ⟨hs_fin⟩
      have hE_int : IntegrableOn f (A n) m :=
        Integrable.of_bound hf_meas.restrict 1 (Eventually.of_forall fun _ ↦ by simp [f])
      have hF_int : IntegrableOn f (s • A n) m :=
        Integrable.of_bound hf_meas.restrict 1 (Eventually.of_forall fun _ ↦ by simp [f])
      have hsd_meas : MeasurableSet ((A n) ∆ (s • A n)) :=
        (hmeas.diff hs_meas).union (hs_meas.diff hmeas)
      have hsd_fin : m ((A n) ∆ (s • A n)) < ⊤ :=
        (measure_mono symmDiff_subset_union).trans_lt (measure_union_lt_top hntop.lt_top hs_fin)
      have hdiff_le : ‖∫ u in A n, f u ∂m - ∫ u in (s • A n), f u ∂m‖ ≤
          (m ((A n) ∆ (s • A n))).toReal := by
        have hI1 := hE_int.integrable_indicator hmeas
        have hI2 := hF_int.integrable_indicator hs_meas
        have hInd : Integrable (((A n) ∆ (s • A n)).indicator (fun _ : G ↦ (1 : ℝ))) m :=
          (integrableOn_const (hs := hsd_fin.ne)).integrable_indicator hsd_meas
        rw [← integral_indicator hmeas, ← integral_indicator hs_meas, ← integral_sub hI1 hI2]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono (hI1.sub hI2).norm hInd
          fun u ↦ by
            by_cases h1 : u ∈ A n <;> by_cases h2 : u ∈ s • A n <;>
              simp [symmDiff_def, h1, h2, f]).trans_eq ?_)
        rw [integral_indicator hsd_meas, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), fourierBohrAvg_apply,
        show (fun t ↦ (η t : ℂ) * starRingEnd ℂ (χ t : ℂ)) = f from
          funext fun t ↦ char_mul_conj_eq η χ t,
        Complex.real_smul, ← mul_assoc, mul_comm (1 - w), mul_assoc, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv.le),
        show (1 - w) * ∫ t in A n, f t ∂m = ∫ u in A n, f u ∂m - ∫ u in (s • A n), f u ∂m by
          rw [hshift_int]; ring]
      exact (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hv.le)).trans_eq
        (by rw [symmDiff_comm, div_eq_inv_mul])
    have h0 := (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto).const_mul (1 - w)⁻¹
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hs.symm), one_mul]
/-- Fourier–Bohr coefficients of `PontryaginDual.evalTrigPoly G c` recover `c χ`. -/
theorem hasFourierBohrCoeff_evalTrigPoly (hA : IsFoelner G m atTop A)
    (c : PontryaginDual G →₀ ℂ) (χ : PontryaginDual G) :
    HasFourierBohrCoeff m A χ (PontryaginDual.evalTrigPoly G c) (c χ) := by
  classical
  have heq :
      PontryaginDual.evalTrigPoly G c = ∑ η ∈ c.support, c η • (fun t : G ↦ (η t : ℂ)) := by
    ext t; rw [PontryaginDual.evalTrigPoly_apply, Finsupp.sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [heq]
  have hsum := HasFourierBohrCoeff.finset_sum c.support (m := m) (A := A) (χ := χ)
    (fun η _ ↦ (hasFourierBohrCoeff_char hA η χ).smul (c η))
  have hcoeff : ∑ η ∈ c.support, c η * (if η = χ then (1 : ℂ) else 0) = c χ := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h0
    · rfl
    · push Not at h0; exact h0.symm
  rwa [hcoeff] at hsum
/-- Exact formula for `MeasureTheory.fourierBohrCoeff` on trigonometric polynomials. -/
theorem fourierBohrCoeff_evalTrigPoly (hA : IsFoelner G m atTop A)
    (c : PontryaginDual G →₀ ℂ) (χ : PontryaginDual G) :
    fourierBohrCoeff m A χ (PontryaginDual.evalTrigPoly G c) = c χ :=
  (hasFourierBohrCoeff_evalTrigPoly hA c χ).fourierBohrCoeff_eq
end FoelnerOrthogonality
end FourierBohr
private def l2Avg {G : Type*} [MeasurableSpace G] (m : Measure G) (F : Set G) (h : G → ℂ) : ℝ :=
  Real.sqrt ((m F).toReal⁻¹ * ∫ t in F, ‖h t‖ ^ 2 ∂m)
private lemma l2Avg_sq {G : Type*} [MeasurableSpace G] (m : Measure G) (F : Set G) (h : G → ℂ) :
    l2Avg m F h ^ 2 = (m F).toReal⁻¹ * ∫ t in F, ‖h t‖ ^ 2 ∂m :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _))
private lemma l2Avg_le_of_norm_le {G : Type*} [MeasurableSpace G] (m : Measure G) (F : Set G)
    {h : G → ℂ} {M : ℝ} (hM : 0 ≤ M) (hh : ∀ t : G, ‖h t‖ ≤ M) : l2Avg m F h ≤ M := by
  dsimp [l2Avg]; rcases eq_or_ne (m F) 0 with hm0 | hm0
  · simp [hm0, hM]
  · rcases eq_or_ne (m F) ⊤ with hmtop | hmtop; · simp [hmtop, hM]
    · have hv : 0 < (m F).toReal := ENNReal.toReal_pos hm0 hmtop
      have hint : ∫ t in F, ‖h t‖ ^ 2 ∂m ≤ M ^ 2 * m.real F := by
        refine (le_abs_self _).trans ?_
        have hn := norm_setIntegral_le_of_norm_le_const (μ := m) (s := F) hmtop.lt_top
          (f := fun t ↦ ‖h t‖ ^ 2) (C := M ^ 2) fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hh t) 2
        rwa [Real.norm_eq_abs] at hn
      rw [Measure.real] at hint
      exact (Real.sqrt_le_iff).mpr ⟨hM,
        (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hv.le)).trans_eq (by field_simp [hv.ne'])⟩
private lemma l2Avg_smul {G : Type*} [MeasurableSpace G] (m : Measure G) (F : Set G) (c : ℂ)
    (h : G → ℂ) : l2Avg m F (c • h) = ‖c‖ * l2Avg m F h := by
  dsimp [l2Avg, Pi.smul_apply, smul_eq_mul]
  rw [show (fun t : G ↦ ‖c * h t‖ ^ 2) = fun t : G ↦ ‖c‖ ^ 2 * ‖h t‖ ^ 2 by ext t; simp [mul_pow],
    integral_const_mul, ← mul_assoc, mul_comm _ (‖c‖ ^ 2), mul_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
private lemma integrableOn_norm_sq_of_bdd {G : Type*} [MeasurableSpace G] {m : Measure G}
    {F : Set G} (hF : m F < ⊤) {h : G → ℂ} (hm : AEStronglyMeasurable h m) {M : ℝ}
    (hb : ∀ t : G, ‖h t‖ ≤ M) : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) F m := by
  have instFin : Fact (m F < ⊤) := ⟨hF⟩
  exact Integrable.of_bound (hm.norm.pow 2).restrict (M ^ 2) (Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
private lemma l2Avg_add_le {G : Type*} [MeasurableSpace G] (m : Measure G) (F : Set G)
    {h₁ h₂ : G → ℂ} (hm₁ : AEStronglyMeasurable h₁ m) (hm₂ : AEStronglyMeasurable h₂ m)
    {M₁ M₂ : ℝ} (hb₁ : ∀ t : G, ‖h₁ t‖ ≤ M₁) (hb₂ : ∀ t : G, ‖h₂ t‖ ≤ M₂) :
    l2Avg m F (h₁ + h₂) ≤ l2Avg m F h₁ + l2Avg m F h₂ := by
  rcases eq_or_ne (m F) 0 with hm0 | hm0
  · simp [l2Avg, hm0]
  · rcases eq_or_ne (m F) ⊤ with hmtop | hmtop; · simp [l2Avg, hmtop]
    · rcases isEmpty_or_nonempty G with hG | ⟨⟨t₀⟩⟩; · simp [Set.eq_empty_of_isEmpty F] at hm0
      · have hv : 0 < (m F).toReal := ENNReal.toReal_pos hm0 hmtop
        have instFin : Fact (m F < ⊤) := ⟨hmtop.lt_top⟩
        have hu2 := integrableOn_norm_sq_of_bdd hmtop.lt_top hm₁ hb₁
        have hw2 := integrableOn_norm_sq_of_bdd hmtop.lt_top hm₂ hb₂
        have huw : IntegrableOn (fun t ↦ ‖h₁ t‖ * ‖h₂ t‖) F m :=
          Integrable.of_bound (hm₁.norm.mul hm₂.norm).restrict (M₁ * M₂)
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact mul_le_mul (hb₁ t) (hb₂ t) (norm_nonneg _)
                ((norm_nonneg (h₁ t₀)).trans (hb₁ t₀)))
        have hsum2 := integrableOn_norm_sq_of_bdd hmtop.lt_top (hm₁.add hm₂)
          fun t ↦ (norm_add_le (h₁ t) (h₂ t)).trans (add_le_add (hb₁ t) (hb₂ t))
        have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := m.restrict F)
          (MemLp.of_bound (μ := m.restrict F) hm₁.norm.restrict M₁ (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb₁ t))
          (MemLp.of_bound (μ := m.restrict F) hm₂.norm.restrict M₂ (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb₂ t))
        let A := Real.sqrt (∫ t in F, ‖h₁ t‖ ^ 2 ∂m); let B := Real.sqrt (∫ t in F, ‖h₂ t‖ ^ 2 ∂m)
        have hA2 : A ^ 2 = ∫ t in F, ‖h₁ t‖ ^ 2 ∂m :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
        have hB2 : B ^ 2 = ∫ t in F, ‖h₂ t‖ ^ 2 ∂m :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
        have hcs : ∫ t in F, ‖h₁ t‖ * ‖h₂ t‖ ∂m ≤ A * B := by
          rw [← hA2, ← hB2, ← mul_pow] at hcs_sq
          have hAB : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _); nlinarith
        have hmono : ∫ t in F, ‖(h₁ + h₂) t‖ ^ 2 ∂m ≤
            ∫ t in F, ((‖h₁ t‖ ^ 2 + 2 * (‖h₁ t‖ * ‖h₂ t‖)) + ‖h₂ t‖ ^ 2) ∂m :=
          integral_mono hsum2 (Integrable.add (Integrable.add hu2 (huw.const_mul 2)) hw2)
            fun t ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
        rw [integral_add (f := fun t ↦ ‖h₁ t‖ ^ 2 + 2 * (‖h₁ t‖ * ‖h₂ t‖))
            (g := fun t ↦ ‖h₂ t‖ ^ 2) (Integrable.add hu2 (huw.const_mul 2)) hw2,
          integral_add (f := fun t ↦ ‖h₁ t‖ ^ 2) (g := fun t ↦ 2 * (‖h₁ t‖ * ‖h₂ t‖))
            hu2 (huw.const_mul 2), integral_const_mul] at hmono
        have hsq_bound : l2Avg m F (h₁ + h₂) ^ 2 ≤ (l2Avg m F h₁ + l2Avg m F h₂) ^ 2 := by
          rw [l2Avg_sq, show l2Avg m F h₁ = Real.sqrt (m F).toReal⁻¹ * A from
              Real.sqrt_mul (inv_nonneg.mpr hv.le) _,
            show l2Avg m F h₂ = Real.sqrt (m F).toReal⁻¹ * B from
              Real.sqrt_mul (inv_nonneg.mpr hv.le) _]
          calc
            (m F).toReal⁻¹ * ∫ t in F, ‖(h₁ + h₂) t‖ ^ 2 ∂m
                ≤ (m F).toReal⁻¹ * ((A ^ 2 + 2 * (A * B)) + B ^ 2) := by gcongr; linarith
            _ = (Real.sqrt (m F).toReal⁻¹ * A + Real.sqrt (m F).toReal⁻¹ * B) ^ 2 := by
              rw [← mul_add, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hv.le)]; ring
        have hnn : 0 ≤ l2Avg m F (h₁ + h₂) ∧ 0 ≤ l2Avg m F h₁ + l2Avg m F h₂ :=
          ⟨Real.sqrt_nonneg _, add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
        nlinarith
section Seminorm
variable {G : Type*} [MeasurableSpace G] (m : Measure G) (A : ℕ → Set G)
/-- The Besicovitch $L^2$-seminorm of `h : G → ℂ` along `A : ℕ → Set G`. -/
def besicovitchSeminorm (h : G → ℂ) : ℝ := by
  classical exact if ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M then
    Filter.limsup (fun n ↦ Real.sqrt ((m (A n)).toReal⁻¹ * ∫ t in A n, ‖h t‖ ^ 2 ∂m)) atTop
  else 0
/-- Unfolding lemma for `MeasureTheory.besicovitchSeminorm`. -/
theorem besicovitchSeminorm_def (h : G → ℂ) : besicovitchSeminorm m A h =
    (by classical exact if ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M then
      Filter.limsup (fun n ↦ Real.sqrt ((m (A n)).toReal⁻¹ * ∫ t in A n, ‖h t‖ ^ 2 ∂m)) atTop
    else 0) := by dsimp [besicovitchSeminorm]
/-- Evaluation of `MeasureTheory.besicovitchSeminorm` on uniformly bounded functions. -/
theorem besicovitchSeminorm_of_bdd {h : G → ℂ} (hbdd : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) :
    besicovitchSeminorm m A h = Filter.limsup (fun n ↦
      Real.sqrt ((m (A n)).toReal⁻¹ * ∫ t in A n, ‖h t‖ ^ 2 ∂m)) atTop := by
  rw [besicovitchSeminorm_def]; simp only [hbdd, ↓reduceIte]
private lemma isCoboundedUnder_l2Avg (h : G → ℂ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ l2Avg m (A n) h) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
private lemma isBoundedUnder_le_l2Avg {h : G → ℂ} {M : ℝ} (hh : ∀ t : G, ‖h t‖ ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ l2Avg m (A n) h) :=
  isBoundedUnder_of ⟨max M 0, fun n ↦
    l2Avg_le_of_norm_le m (A n) (le_max_right M 0) fun t ↦ (hh t).trans (le_max_left M 0)⟩
/-- Nonnegativity of `MeasureTheory.besicovitchSeminorm`. -/
theorem besicovitchSeminorm_nonneg (h : G → ℂ) : 0 ≤ besicovitchSeminorm m A h := by
  rw [besicovitchSeminorm_def]; split_ifs with hbdd
  · rw [Filter.limsup_eq]
    exact Real.sInf_nonneg fun _ ha ↦ let ⟨_, hn⟩ := ha.exists; (Real.sqrt_nonneg _).trans hn
  · exact le_rfl
/-- The Besicovitch seminorm of the zero function vanishes. -/
@[simp] theorem besicovitchSeminorm_zero : besicovitchSeminorm m A 0 = 0 := by
  rw [besicovitchSeminorm_of_bdd m A ⟨0, fun _ ↦ by simp⟩]; simp
/-- Uniform bound on `MeasureTheory.besicovitchSeminorm` for uniformly bounded functions. -/
theorem besicovitchSeminorm_le_of_norm_le {h : G → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ t : G, ‖h t‖ ≤ M) : besicovitchSeminorm m A h ≤ M := by
  rw [besicovitchSeminorm_of_bdd m A ⟨M, hh⟩]
  exact limsup_le_of_le (isCoboundedUnder_l2Avg m A h)
    (Eventually.of_forall fun n ↦ l2Avg_le_of_norm_le m (A n) hM hh)
/-- Complex scalar homogeneity of `MeasureTheory.besicovitchSeminorm`. -/
theorem besicovitchSeminorm_smul (c : ℂ) (h : G → ℂ) :
    besicovitchSeminorm m A (c • h) = ‖c‖ * besicovitchSeminorm m A h := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hiff : (∃ M : ℝ, ∀ t : G, ‖(c • h) t‖ ≤ M) ↔ (∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) :=
      ⟨fun ⟨M, hM⟩ ↦ ⟨M / ‖c‖, fun t ↦ (le_div_iff₀' (norm_pos_iff.mpr hc)).mpr
          (by simpa [Pi.smul_apply, smul_eq_mul] using hM t)⟩,
        fun ⟨M, hM⟩ ↦ ⟨‖c‖ * M, fun t ↦ by
          simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using
            mul_le_mul_of_nonneg_left (hM t) (norm_nonneg c)⟩⟩
    by_cases hbdd : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M
    · rw [besicovitchSeminorm_of_bdd m A (hiff.mpr hbdd), besicovitchSeminorm_of_bdd m A hbdd]
      change limsup (fun n ↦ l2Avg m (A n) (c • h)) atTop =
        ‖c‖ * limsup (fun n ↦ l2Avg m (A n) h) atTop
      simp_rw [l2Avg_smul]; obtain ⟨M, hM⟩ := hbdd
      exact (Monotone.map_limsup_of_continuousAt (f := fun x : ℝ ↦ ‖c‖ * x) (F := atTop)
        (a := fun n ↦ l2Avg m (A n) h)
        (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (norm_nonneg c))
        (continuous_const.mul continuous_id).continuousAt
        (isBoundedUnder_le_l2Avg m A hM) (isCoboundedUnder_l2Avg m A h)).symm
    · have hbdd' : ¬ ∃ M : ℝ, ∀ t : G, ‖(c • h) t‖ ≤ M := mt hiff.mp hbdd
      simp only [besicovitchSeminorm_def, hbdd', hbdd, ↓reduceIte, mul_zero]
/-- Invariance of `MeasureTheory.besicovitchSeminorm` under pointwise complex conjugation. -/
theorem besicovitchSeminorm_conj (h : G → ℂ) :
    besicovitchSeminorm m A (star h) = besicovitchSeminorm m A h := by
  have hiff : (∃ M : ℝ, ∀ t : G, ‖(star h) t‖ ≤ M) ↔ (∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) := by simp
  by_cases hbdd : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M
  · simp [besicovitchSeminorm_of_bdd m A (hiff.mpr hbdd), besicovitchSeminorm_of_bdd m A hbdd]
  · have hbdd' : ¬ ∃ M : ℝ, ∀ t : G, ‖(star h) t‖ ≤ M := mt hiff.mp hbdd
    simp only [besicovitchSeminorm_def, hbdd', hbdd, ↓reduceIte]
/-- Minkowski triangle inequality for `MeasureTheory.besicovitchSeminorm`. -/
theorem besicovitchSeminorm_add_le {h₁ h₂ : G → ℂ} (hm₁ : AEStronglyMeasurable h₁ m)
    (hm₂ : AEStronglyMeasurable h₂ m) (hb₁ : ∃ M : ℝ, ∀ t : G, ‖h₁ t‖ ≤ M)
    (hb₂ : ∃ M : ℝ, ∀ t : G, ‖h₂ t‖ ≤ M) :
    besicovitchSeminorm m A (h₁ + h₂) ≤
      besicovitchSeminorm m A h₁ + besicovitchSeminorm m A h₂ := by
  obtain ⟨M₁, hM₁⟩ := hb₁; obtain ⟨M₂, hM₂⟩ := hb₂
  have hb₁₂ : ∃ M : ℝ, ∀ t : G, ‖(h₁ + h₂) t‖ ≤ M :=
    ⟨M₁ + M₂, fun t ↦ (norm_add_le (h₁ t) (h₂ t)).trans (add_le_add (hM₁ t) (hM₂ t))⟩
  rw [besicovitchSeminorm_of_bdd m A hb₁₂,
    besicovitchSeminorm_of_bdd m A ⟨M₁, hM₁⟩, besicovitchSeminorm_of_bdd m A ⟨M₂, hM₂⟩]
  exact (limsup_le_limsup (Eventually.of_forall fun n ↦ l2Avg_add_le m (A n) hm₁ hm₂ hM₁ hM₂)
    (isCoboundedUnder_l2Avg m A (h₁ + h₂))
    (isBoundedUnder_le_add (isBoundedUnder_le_l2Avg m A hM₁)
      (isBoundedUnder_le_l2Avg m A hM₂))).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, fun _ ↦ Real.sqrt_nonneg _⟩)
      (isBoundedUnder_le_l2Avg m A hM₁)
      (isCoboundedUnder_l2Avg m A h₂) (isBoundedUnder_le_l2Avg m A hM₂))
/-- Subtractive triangle inequality for `MeasureTheory.besicovitchSeminorm`. -/
theorem besicovitchSeminorm_sub_le {h₁ h₂ : G → ℂ} (hm₁ : AEStronglyMeasurable h₁ m)
    (hm₂ : AEStronglyMeasurable h₂ m) (hb₁ : ∃ M : ℝ, ∀ t : G, ‖h₁ t‖ ≤ M)
    (hb₂ : ∃ M : ℝ, ∀ t : G, ‖h₂ t‖ ≤ M) :
    besicovitchSeminorm m A (h₁ - h₂) ≤
      besicovitchSeminorm m A h₁ + besicovitchSeminorm m A h₂ := by
  obtain ⟨M, hM⟩ := hb₂
  calc
    besicovitchSeminorm m A (h₁ - h₂) = besicovitchSeminorm m A (h₁ + (-h₂)) := by
      rw [sub_eq_add_neg]
    _ ≤ besicovitchSeminorm m A h₁ + besicovitchSeminorm m A (-h₂) :=
      besicovitchSeminorm_add_le m A hm₁ hm₂.neg hb₁ ⟨M, fun t ↦ by simpa using hM t⟩
    _ = besicovitchSeminorm m A h₁ + besicovitchSeminorm m A h₂ := by
      rw [show -h₂ = (-1 : ℂ) • h₂ by ext t; simp, besicovitchSeminorm_smul, norm_neg, norm_one,
        one_mul]
private lemma besicovitchSeminorm_mul_le_of_norm_le {u v : G → ℂ}
    (hu_meas : AEStronglyMeasurable u m) (hv_meas : AEStronglyMeasurable v m)
    {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hu : ∀ t : G, ‖u t‖ ≤ Mu) (hv : ∀ t : G, ‖v t‖ ≤ Mv) :
    besicovitchSeminorm m A (u * v) ≤ Mu * besicovitchSeminorm m A v := by
  rcases isEmpty_or_nonempty G with hG | ⟨⟨t₀⟩⟩
  · simp [besicovitchSeminorm_of_bdd, fun n ↦ Set.eq_empty_of_isEmpty (A n)]
  · have hMv : 0 ≤ Mv := (norm_nonneg (v t₀)).trans (hv t₀)
    have huv : ∀ t : G, ‖(u * v) t‖ ≤ Mu * Mv := fun t ↦ by
      rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hu t) (hv t) (norm_nonneg _) hMu
    rw [besicovitchSeminorm_of_bdd m A ⟨Mu * Mv, huv⟩, besicovitchSeminorm_of_bdd m A ⟨Mv, hv⟩]
    change limsup (fun n ↦ l2Avg m (A n) (u * v)) atTop ≤
      Mu * limsup (fun n ↦ l2Avg m (A n) v) atTop
    rw [Monotone.map_limsup_of_continuousAt (f := fun x : ℝ ↦ Mu * x) (F := atTop)
      (a := fun n ↦ l2Avg m (A n) v) (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hMu)
      (continuous_const.mul continuous_id).continuousAt
      (isBoundedUnder_le_l2Avg m A hv) (isCoboundedUnder_l2Avg m A v)]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) (isCoboundedUnder_l2Avg m A (u * v))
      (isBoundedUnder_of ⟨Mu * Mv, fun n ↦
        mul_le_mul_of_nonneg_left (l2Avg_le_of_norm_le m (A n) hMv hv) hMu⟩)
    change l2Avg m (A n) (u * v) ≤ Mu * l2Avg m (A n) v
    rw [show Mu * l2Avg m (A n) v = l2Avg m (A n) ((Mu : ℂ) • v) by
      rw [l2Avg_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMu]]
    dsimp [l2Avg]; rcases eq_or_ne (m (A n)) 0 with hm0 | hm0
    · simp [hm0]
    · rcases eq_or_ne (m (A n)) ⊤ with hmtop | hmtop; · simp [hmtop]
      · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
          (integrableOn_norm_sq_of_bdd hmtop.lt_top (hu_meas.mul hv_meas) huv)
          (integrableOn_norm_sq_of_bdd hmtop.lt_top (hv_meas.const_smul (Mu : ℂ)) fun t ↦ by
            simpa [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hMu] using mul_le_mul_of_nonneg_left (hv t) hMu)
          fun t ↦ by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMu]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (hu t) (norm_nonneg _)) 2)
          (inv_nonneg.mpr ENNReal.toReal_nonneg))
private lemma besicovitchSeminorm_sub_le_triangle {h g p : G → ℂ}
    (hm_h : AEStronglyMeasurable h m) (hm_g : AEStronglyMeasurable g m)
    (hm_p : AEStronglyMeasurable p m) (hb_h : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M)
    (hb_g : ∃ M : ℝ, ∀ t : G, ‖g t‖ ≤ M) (hb_p : ∃ M : ℝ, ∀ t : G, ‖p t‖ ≤ M) :
    besicovitchSeminorm m A (h - p) ≤
      besicovitchSeminorm m A (h - g) + besicovitchSeminorm m A (g - p) := by
  obtain ⟨Mh, hMh⟩ := hb_h; obtain ⟨Mg, hMg⟩ := hb_g; obtain ⟨Mp, hMp⟩ := hb_p
  rw [show h - p = (h - g) + (g - p) by abel]
  exact besicovitchSeminorm_add_le m A (hm_h.sub hm_g) (hm_g.sub hm_p)
    ⟨Mh + Mg, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hMh t) (hMg t))⟩
    ⟨Mg + Mp, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hMg t) (hMp t))⟩
end Seminorm
section AlmostPeriodic
private lemma complex_norm_sub_sq_eq (a z : ℂ) : ((‖a - z‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) - 2 * ((starRingEnd ℂ z * a).re : ℝ) + ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hre :
      starRingEnd ℂ z * a + z * starRingEnd ℂ a = 2 * ((starRingEnd ℂ z * a).re : ℂ) := by
    rw [show z * starRingEnd ℂ a = starRingEnd ℂ (starRingEnd ℂ z * a) by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply], Complex.add_conj]
    push_cast; rfl
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, ← hre, map_sub]; ring
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
/-- A function `h : G → ℂ` is **Besicovitch almost periodic** with respect to `(m, A)` if it is
`m`-a.e. strongly measurable, uniformly bounded, and approximable in `besicovitchSeminorm m A` by
trigonometric polynomials in `PontryaginDual.trigPolySubalg G`. -/
def IsBesicovitchAlmostPeriodic (m : Measure G) (A : ℕ → Set G) (h : G → ℂ) : Prop :=
  AEStronglyMeasurable h m ∧ (∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p ∈ PontryaginDual.trigPolySubalg G, besicovitchSeminorm m A (h - p) ≤ ε
/-- Unfolding lemma for `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem isBesicovitchAlmostPeriodic_def (m : Measure G) (A : ℕ → Set G) (h : G → ℂ) :
    IsBesicovitchAlmostPeriodic m A h = (AEStronglyMeasurable h m ∧ (∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ PontryaginDual.trigPolySubalg G,
        besicovitchSeminorm m A (h - p) ≤ ε) := by dsimp [IsBesicovitchAlmostPeriodic]
@[simp, grind =] theorem isBesicovitchAlmostPeriodic_iff (m : Measure G) (A : ℕ → Set G)
    (h : G → ℂ) : IsBesicovitchAlmostPeriodic m A h ↔ AEStronglyMeasurable h m ∧
      (∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p ∈ PontryaginDual.trigPolySubalg G, besicovitchSeminorm m A (h - p) ≤ ε := Iff.rfl
private lemma trigPoly_aestronglyMeasurable_and_bdd [OpensMeasurableSpace G] {p : G → ℂ}
    (hp : p ∈ PontryaginDual.trigPolySubalg G) (m : Measure G) :
    AEStronglyMeasurable p m ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t : G, ‖p t‖ ≤ M :=
  ⟨(PontryaginDual.continuous_of_mem_trigPolySubalg hp).aestronglyMeasurable,
    PontryaginDual.exists_norm_le_of_mem_trigPolySubalg hp⟩
/-- Every trigonometric polynomial is Besicovitch almost periodic. -/
theorem isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg [OpensMeasurableSpace G]
    (m : Measure G) (A : ℕ → Set G) {p : G → ℂ}
    (hp : p ∈ PontryaginDual.trigPolySubalg G) : IsBesicovitchAlmostPeriodic m A p := by
  obtain ⟨hm, M, _, hM⟩ := trigPoly_aestronglyMeasurable_and_bdd hp m
  exact ⟨hm, ⟨M, hM⟩, fun ε hε ↦ ⟨p, hp, by simp [hε.le]⟩⟩
/-- The zero function is Besicovitch almost periodic. -/
theorem isBesicovitchAlmostPeriodic_zero [OpensMeasurableSpace G] (m : Measure G)
    (A : ℕ → Set G) : IsBesicovitchAlmostPeriodic m A 0 :=
  isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg m A
    (zero_mem (PontryaginDual.trigPolySubalg G))
/-- The constant function `1` is Besicovitch almost periodic. -/
theorem isBesicovitchAlmostPeriodic_one [OpensMeasurableSpace G] (m : Measure G)
    (A : ℕ → Set G) : IsBesicovitchAlmostPeriodic m A 1 :=
  isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg m A
    (one_mem (PontryaginDual.trigPolySubalg G))
namespace IsBesicovitchAlmostPeriodic
variable {m : Measure G} {A : ℕ → Set G} {h h₁ h₂ : G → ℂ}
/-- `m`-almost-everywhere strong measurability of a Besicovitch almost periodic function. -/
theorem aestronglyMeasurable (hh : IsBesicovitchAlmostPeriodic m A h) :
    AEStronglyMeasurable h m := hh.1
/-- Uniform boundedness of a Besicovitch almost periodic function. -/
theorem exists_norm_le (hh : IsBesicovitchAlmostPeriodic m A h) :
    ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M := hh.2.1
/-- Trigonometric polynomial approximation of a Besicovitch almost periodic function. -/
theorem exists_trigPoly_besicovitchSeminorm_le (hh : IsBesicovitchAlmostPeriodic m A h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ PontryaginDual.trigPolySubalg G, besicovitchSeminorm m A (h - p) ≤ ε :=
  hh.2.2 ε hε
/-- Additivity of `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem add [OpensMeasurableSpace G] (hh₁ : IsBesicovitchAlmostPeriodic m A h₁)
    (hh₂ : IsBesicovitchAlmostPeriodic m A h₂) : IsBesicovitchAlmostPeriodic m A (h₁ + h₂) := by
  obtain ⟨M₁, hM₁⟩ := hh₁.exists_norm_le; obtain ⟨M₂, hM₂⟩ := hh₂.exists_norm_le
  refine ⟨hh₁.aestronglyMeasurable.add hh₂.aestronglyMeasurable,
    ⟨M₁ + M₂, fun t ↦ (norm_add_le _ _).trans (add_le_add (hM₁ t) (hM₂ t))⟩, fun ε hε ↦ ?_⟩
  obtain ⟨p₁, hp₁, h1⟩ := hh₁.exists_trigPoly_besicovitchSeminorm_le (half_pos hε)
  obtain ⟨p₂, hp₂, h2⟩ := hh₂.exists_trigPoly_besicovitchSeminorm_le (half_pos hε)
  obtain ⟨hm_p1, K₁, _, hK₁⟩ := trigPoly_aestronglyMeasurable_and_bdd hp₁ m
  obtain ⟨hm_p2, K₂, _, hK₂⟩ := trigPoly_aestronglyMeasurable_and_bdd hp₂ m
  refine ⟨p₁ + p₂, add_mem hp₁ hp₂, ?_⟩
  rw [show (h₁ + h₂) - (p₁ + p₂) = (h₁ - p₁) + (h₂ - p₂) by abel]
  exact (besicovitchSeminorm_add_le m A (hh₁.aestronglyMeasurable.sub hm_p1)
    (hh₂.aestronglyMeasurable.sub hm_p2)
    ⟨M₁ + K₁, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hM₁ t) (hK₁ t))⟩
    ⟨M₂ + K₂, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hM₂ t) (hK₂ t))⟩).trans (by linarith)
/-- Complex scalar multiplication of `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem smul [OpensMeasurableSpace G] (c : ℂ) (hh : IsBesicovitchAlmostPeriodic m A h) :
    IsBesicovitchAlmostPeriodic m A (c • h) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isBesicovitchAlmostPeriodic_zero m A
  · obtain ⟨M, hM⟩ := hh.exists_norm_le
    refine ⟨hh.aestronglyMeasurable.const_smul c, ⟨‖c‖ * M, fun t ↦ by
      simpa [Pi.smul_apply, smul_eq_mul, norm_mul] using
        mul_le_mul_of_nonneg_left (hM t) (norm_nonneg c)⟩, fun ε hε ↦ ?_⟩
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨p, hp, h1⟩ := hh.exists_trigPoly_besicovitchSeminorm_le (div_pos hε hcpos)
    refine ⟨c • p, Subalgebra.smul_mem (PontryaginDual.trigPolySubalg G).toSubalgebra hp c, ?_⟩
    rw [← smul_sub, besicovitchSeminorm_smul]
    exact (mul_le_mul_of_nonneg_left h1 hcpos.le).trans_eq (mul_div_cancel₀ ε hcpos.ne')
/-- Negation of `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem neg [OpensMeasurableSpace G] (hh : IsBesicovitchAlmostPeriodic m A h) :
    IsBesicovitchAlmostPeriodic m A (-h) := by
  rw [show -h = (-1 : ℂ) • h by ext t; simp]; exact hh.smul (-1)
/-- Subtractivity of `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem sub [OpensMeasurableSpace G] (hh₁ : IsBesicovitchAlmostPeriodic m A h₁)
    (hh₂ : IsBesicovitchAlmostPeriodic m A h₂) : IsBesicovitchAlmostPeriodic m A (h₁ - h₂) := by
  rw [sub_eq_add_neg]; exact hh₁.add hh₂.neg
/-- Pointwise complex conjugation of `MeasureTheory.IsBesicovitchAlmostPeriodic`. -/
theorem conj (hh : IsBesicovitchAlmostPeriodic m A h) :
    IsBesicovitchAlmostPeriodic m A (star h) := by
  obtain ⟨M, hM⟩ := hh.exists_norm_le
  refine ⟨hh.aestronglyMeasurable.star, ⟨M, fun t ↦ by simpa using hM t⟩, fun ε hε ↦ ?_⟩
  obtain ⟨p, hp, h1⟩ := hh.exists_trigPoly_besicovitchSeminorm_le hε
  exact ⟨star p, star_mem hp, by rwa [← star_sub, besicovitchSeminorm_conj]⟩
/-- Pointwise multiplication of two Besicovitch almost periodic functions. -/
theorem mul [OpensMeasurableSpace G] (hh₁ : IsBesicovitchAlmostPeriodic m A h₁)
    (hh₂ : IsBesicovitchAlmostPeriodic m A h₂) : IsBesicovitchAlmostPeriodic m A (h₁ * h₂) := by
  obtain ⟨M₁, hM₁⟩ := hh₁.exists_norm_le; obtain ⟨M₂, hM₂⟩ := hh₂.exists_norm_le
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (h₁ 1)).trans (hM₁ 1)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (h₂ 1)).trans (hM₂ 1)
  refine ⟨hh₁.aestronglyMeasurable.mul hh₂.aestronglyMeasurable, ⟨M₁ * M₂, fun t ↦ by
    rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hM₁ t) (hM₂ t) (norm_nonneg _) hM₁_nn⟩,
    fun ε hε ↦ ?_⟩
  obtain ⟨p₁, hp₁, h1⟩ := hh₁.exists_trigPoly_besicovitchSeminorm_le
    (div_pos (half_pos hε) (show 0 < M₂ + 1 by linarith))
  obtain ⟨hm_p1, K₁, hK₁_nn, hK₁⟩ := trigPoly_aestronglyMeasurable_and_bdd hp₁ m
  obtain ⟨p₂, hp₂, h2⟩ := hh₂.exists_trigPoly_besicovitchSeminorm_le
    (div_pos (half_pos hε) (show 0 < K₁ + 1 by linarith))
  obtain ⟨hm_p2, K₂, _, hK₂⟩ := trigPoly_aestronglyMeasurable_and_bdd hp₂ m
  refine ⟨p₁ * p₂, mul_mem hp₁ hp₂, ?_⟩
  have hbd1 : ∀ t : G, ‖(h₁ - p₁) t‖ ≤ M₁ + K₁ :=
    fun t ↦ (norm_sub_le _ _).trans (add_le_add (hM₁ t) (hK₁ t))
  have hbd2 : ∀ t : G, ‖(h₂ - p₂) t‖ ≤ M₂ + K₂ :=
    fun t ↦ (norm_sub_le _ _).trans (add_le_add (hM₂ t) (hK₂ t))
  rw [show h₁ * h₂ - p₁ * p₂ = h₂ * (h₁ - p₁) + p₁ * (h₂ - p₂) by ring]
  have ha : M₂ * (ε / 2 / (M₂ + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hb : K₁ * (ε / 2 / (K₁ + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  exact (besicovitchSeminorm_add_le m A
      (hh₂.aestronglyMeasurable.mul (hh₁.aestronglyMeasurable.sub hm_p1))
      (hm_p1.mul (hh₂.aestronglyMeasurable.sub hm_p2))
      ⟨M₂ * (M₁ + K₁), fun t ↦ by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hM₂ t) (hbd1 t) (norm_nonneg _) hM₂_nn⟩
      ⟨K₁ * (M₂ + K₂), fun t ↦ by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hK₁ t) (hbd2 t) (norm_nonneg _) hK₁_nn⟩).trans
    ((add_le_add (besicovitchSeminorm_mul_le_of_norm_le m A hh₂.aestronglyMeasurable
        (hh₁.aestronglyMeasurable.sub hm_p1) hM₂_nn hM₂ hbd1)
      (besicovitchSeminorm_mul_le_of_norm_le m A hm_p1
        (hh₂.aestronglyMeasurable.sub hm_p2) hK₁_nn hK₁ hbd2)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h1 hM₂_nn)
        (mul_le_mul_of_nonneg_left h2 hK₁_nn)).trans (by linarith)))
end IsBesicovitchAlmostPeriodic
/-- Closure of `MeasureTheory.IsBesicovitchAlmostPeriodic` under `besicovitchSeminorm`
approximation among bounded measurable functions. -/
theorem isBesicovitchAlmostPeriodic_of_forall_besicovitchSeminorm_sub_le
    [OpensMeasurableSpace G] (m : Measure G) (A : ℕ → Set G) {h : G → ℂ}
    (hm : AEStronglyMeasurable h m) (hb : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ g : G → ℂ, IsBesicovitchAlmostPeriodic m A g ∧ besicovitchSeminorm m A (h - g) ≤ ε) :
    IsBesicovitchAlmostPeriodic m A h := by
  refine ⟨hm, hb, fun ε hε ↦ ?_⟩; obtain ⟨g, hg, hhg⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨p, hp, hgp⟩ := hg.exists_trigPoly_besicovitchSeminorm_le (half_pos hε)
  obtain ⟨hm_p, Mp, _, hMp⟩ := trigPoly_aestronglyMeasurable_and_bdd hp m
  exact ⟨p, hp, (besicovitchSeminorm_sub_le_triangle m A hm hg.aestronglyMeasurable hm_p hb
    hg.exists_norm_le ⟨Mp, hMp⟩).trans (by linarith)⟩
/-- Closure of `MeasureTheory.IsBesicovitchAlmostPeriodic` under uniform limits. -/
theorem isBesicovitchAlmostPeriodic_of_tendstoUniformly [OpensMeasurableSpace G] (m : Measure G)
    (A : ℕ → Set G) {u : ℕ → G → ℂ} {h : G → ℂ} (hm : AEStronglyMeasurable h m)
    (hu_unif : TendstoUniformly u h atTop)
    (hu_bap : ∀ k : ℕ, IsBesicovitchAlmostPeriodic m A (u k)) :
    IsBesicovitchAlmostPeriodic m A h := by
  rw [Metric.tendstoUniformly_iff] at hu_unif
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hu_unif 1 zero_lt_one)
  obtain ⟨M₀, hM₀⟩ := (hu_bap K₀).exists_norm_le
  have hb : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M := ⟨M₀ + 1, fun t ↦ by
    have hd : ‖h t - u K₀ t‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hK₀ K₀ le_rfl t).le
    calc
      ‖h t‖ = ‖u K₀ t + (h t - u K₀ t)‖ := by ring_nf
      _ ≤ ‖u K₀ t‖ + ‖h t - u K₀ t‖ := norm_add_le _ _
      _ ≤ M₀ + 1 := add_le_add (hM₀ t) hd⟩
  refine isBesicovitchAlmostPeriodic_of_forall_besicovitchSeminorm_sub_le m A hm hb fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hu_unif ε hε)
  exact ⟨u K, hu_bap K, besicovitchSeminorm_le_of_norm_le m A hε.le fun t ↦ by
    rw [Pi.sub_apply, ← dist_eq_norm]; exact (hK K le_rfl t).le⟩
/-- The Besicovitch $L^2$-distance from any bounded measurable function `h` to
`IsBesicovitchAlmostPeriodic m A` equals its distance to `PontryaginDual.trigPolySubalg G`. -/
theorem sInf_besicovitchSeminorm_trigPolySubalg_eq [OpensMeasurableSpace G] (m : Measure G)
    (A : ℕ → Set G) {h : G → ℂ} (hm : AEStronglyMeasurable h m)
    (hb : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) :
    sInf ((fun p ↦ besicovitchSeminorm m A (h - p)) ''
        (PontryaginDual.trigPolySubalg G : Set (G → ℂ))) =
      sInf ((fun g ↦ besicovitchSeminorm m A (h - g)) ''
        {g : G → ℂ | IsBesicovitchAlmostPeriodic m A g}) := by
  let S₁ : Set ℝ := (fun p ↦ besicovitchSeminorm m A (h - p)) ''
    (PontryaginDual.trigPolySubalg G : Set (G → ℂ))
  let S₂ : Set ℝ := (fun g ↦ besicovitchSeminorm m A (h - g)) ''
    {g : G → ℂ | IsBesicovitchAlmostPeriodic m A g}
  have hS₂_bdd : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact besicovitchSeminorm_nonneg m A _⟩
  have hsub : S₁ ⊆ S₂ := fun _ ⟨p, hp, hrfl⟩ ↦
    ⟨p, isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg m A hp, hrfl⟩
  refine le_antisymm ?_
    (csInf_le_csInf hS₂_bdd ⟨_, 0, zero_mem (PontryaginDual.trigPolySubalg G), rfl⟩ hsub)
  refine le_csInf ⟨_, 0, isBesicovitchAlmostPeriodic_zero m A, rfl⟩ fun _ ⟨g, hg, hrfl⟩ ↦ ?_
  rw [← hrfl]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨p, hp, hgp⟩ := hg.exists_trigPoly_besicovitchSeminorm_le hε
  obtain ⟨hm_p, Mp, _, hMp⟩ := trigPoly_aestronglyMeasurable_and_bdd hp m
  exact (csInf_le (hS₂_bdd.mono hsub) ⟨p, hp, rfl⟩).trans
    ((besicovitchSeminorm_sub_le_triangle m A hm hg.aestronglyMeasurable hm_p hb
      hg.exists_norm_le ⟨Mp, hMp⟩).trans (add_le_add_right hgp _))
namespace IsBesicovitchAlmostPeriodic
omit [CommGroup G] [TopologicalSpace G] in
private lemma integrableOn_and_sq {m : Measure G} {F : Set G} (hF : m F ≠ ⊤) {h : G → ℂ}
    (hm : AEStronglyMeasurable h m) (hb : ∃ M : ℝ, ∀ t : G, ‖h t‖ ≤ M) :
    IntegrableOn h F m ∧ IntegrableOn (fun t ↦ ‖h t‖ ^ 2) F m := by
  obtain ⟨M, hM⟩ := hb; have instFin : Fact (m F < ⊤) := ⟨hF.lt_top⟩
  exact ⟨Integrable.of_bound hm.restrict M (Eventually.of_forall hM),
    integrableOn_norm_sq_of_bdd hF.lt_top hm hM⟩
section FourierSpectrum
variable [OpensMeasurableSpace G] [MeasurableMul G] {m : Measure G} [m.IsMulLeftInvariant]
  {A : ℕ → Set G} {h : G → ℂ}
/-- Every Besicovitch almost periodic function possesses a Fourier–Bohr coefficient along any
Følner sequence at every continuous character `χ : PontryaginDual G`. -/
theorem exists_hasFourierBohrCoeff (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (χ : PontryaginDual G) :
    ∃ c : ℂ, HasFourierBohrCoeff m A χ h c := by
  have hint_ev : ∀ᶠ n in atTop, IntegrableOn h (A n) m :=
    hA.eventually_meas_ne_top.mono fun _ hn ↦
      (integrableOn_and_sq hn hh.aestronglyMeasurable hh.exists_norm_le).1
  have hcauchy : CauchySeq (fun n ↦ fourierBohrAvg m (A n) χ h) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨p, ⟨c, rfl⟩, hhp⟩ := hh.exists_trigPoly_besicovitchSeminorm_le (div_pos hε four_pos)
    have hcoeff_p := hasFourierBohrCoeff_evalTrigPoly hA c χ
    have hlim_p := eventually_atTop.mpr (Metric.tendsto_atTop.mp hcoeff_p.2 (ε / 6) (by linarith))
    obtain ⟨hm_p, Mp, _, hMp⟩ := trigPoly_aestronglyMeasurable_and_bdd
      (PontryaginDual.evalTrigPoly_mem_trigPolySubalg c) m
    obtain ⟨Mh, hMh⟩ := hh.exists_norm_le
    have hdiff_bdd : ∃ M : ℝ, ∀ t : G, ‖(h - PontryaginDual.evalTrigPoly G c) t‖ ≤ M :=
      ⟨Mh + Mp, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hMh t) (hMp t))⟩
    have hlt : limsup (fun n ↦ l2Avg m (A n) (h - PontryaginDual.evalTrigPoly G c)) atTop <
        ε / 3 := by
      dsimp only [l2Avg]; rw [← besicovitchSeminorm_of_bdd m A hdiff_bdd]
      exact hhp.trans_lt (by linarith)
    have hev_l2 := eventually_lt_of_limsup_lt hlt
      (isBoundedUnder_le_l2Avg m A hdiff_bdd.choose_spec)
    have hev_all : ∀ᶠ n in atTop, dist (fourierBohrAvg m (A n) χ h) (c χ) < ε / 2 := by
      filter_upwards [hA.eventually_meas_ne_top, hint_ev, hcoeff_p.1, hlim_p, hev_l2] with
        n hntop h1 h2 hp_close hl2
      have hsub_int := (integrableOn_and_sq hntop (hh.aestronglyMeasurable.sub hm_p) hdiff_bdd).2
      have hcs : dist (fourierBohrAvg m (A n) χ h)
            (fourierBohrAvg m (A n) χ (PontryaginDual.evalTrigPoly G c)) < ε / 3 := by
        rw [dist_eq_norm, ← fourierBohrAvg_sub m (A n) χ h1 h2]
        exact (norm_fourierBohrAvg_le_sqrt m hntop χ (h1.sub h2) hsub_int).trans_lt hl2
      exact (dist_triangle _ (fourierBohrAvg m (A n) χ (PontryaginDual.evalTrigPoly G c))
        _).trans_lt (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
    exact ⟨N, fun j hj k hk ↦ (dist_triangle _ (c χ) _).trans_lt
      (by linarith [hN j hj, dist_comm (fourierBohrAvg m (A k) χ h) (c χ) ▸ hN k hk])⟩
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy; exact ⟨c, hint_ev, hc⟩
/-- The canonical Fourier–Bohr coefficient witnesses `MeasureTheory.HasFourierBohrCoeff`. -/
theorem hasFourierBohrCoeff_fourierBohrCoeff (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (χ : PontryaginDual G) :
    HasFourierBohrCoeff m A χ h (fourierBohrCoeff m A χ h) :=
  MeasureTheory.hasFourierBohrCoeff_fourierBohrCoeff (hh.exists_hasFourierBohrCoeff hA χ)
/-- Each Fourier–Bohr coefficient is bounded in norm by `besicovitchSeminorm m A h`. -/
theorem norm_fourierBohrCoeff_le (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (χ : PontryaginDual G) :
    ‖fourierBohrCoeff m A χ h‖ ≤ besicovitchSeminorm m A h := by
  have hbound_ev : ∀ᶠ n in atTop, ‖fourierBohrAvg m (A n) χ h‖ ≤ l2Avg m (A n) h := by
    filter_upwards [hA.eventually_meas_ne_top] with n hntop
    obtain ⟨h1, h2⟩ := integrableOn_and_sq hntop hh.aestronglyMeasurable hh.exists_norm_le
    exact norm_fourierBohrAvg_le_sqrt m hntop χ h1 h2
  rw [besicovitchSeminorm_of_bdd m A hh.exists_norm_le,
    ← (hh.hasFourierBohrCoeff_fourierBohrCoeff hA χ).2.norm.limsup_eq]
  exact limsup_le_limsup hbound_ev
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ norm_nonneg _))
    (isBoundedUnder_le_l2Avg m A hh.exists_norm_le.choose_spec)
private lemma tendsto_l2Avg_sq_evalTrigPoly (hA : IsFoelner G m atTop A)
    (c : PontryaginDual G →₀ ℂ) :
    Tendsto (fun n ↦ (m (A n)).toReal⁻¹ * ∫ t in A n, ‖PontryaginDual.evalTrigPoly G c t‖ ^ 2 ∂m)
      atTop (𝓝 (∑ χ ∈ c.support, ‖c χ‖ ^ 2)) := by
  classical
  let g : G → ℂ := ∑ χ₁ ∈ c.support, ∑ χ₂ ∈ c.support,
    (c χ₁ * starRingEnd ℂ (c χ₂)) • (fun t : G ↦ (((χ₁ * χ₂⁻¹) t : Circle) : ℂ))
  have hg_coeff := HasFourierBohrCoeff.finset_sum c.support (m := m) (A := A) (χ := 1) fun χ₁ _ ↦
      HasFourierBohrCoeff.finset_sum c.support fun χ₂ _ ↦
        (hasFourierBohrCoeff_char hA (χ₁ * χ₂⁻¹) 1).smul (c χ₁ * starRingEnd ℂ (c χ₂))
  have hsum_val : (∑ χ₁ ∈ c.support, ∑ χ₂ ∈ c.support,
        (c χ₁ * starRingEnd ℂ (c χ₂)) * (if χ₁ * χ₂⁻¹ = 1 then (1 : ℂ) else 0)) =
        ((∑ χ ∈ c.support, ‖c χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
    have hcond : ∀ χ₂ : PontryaginDual G, (χ₁ * χ₂⁻¹ = 1) ↔ χ₂ = χ₁ :=
      fun χ₂ ↦ by rw [mul_inv_eq_one, eq_comm]
    simp only [hcond, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h0
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · push Not at h0; simp [h0]
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp (hsum_val ▸ hg_coeff.2)
  simp only [Function.comp_def, Complex.ofReal_re] at hre_lim
  obtain ⟨hm_p, Mp, _, hMp⟩ := trigPoly_aestronglyMeasurable_and_bdd
    (PontryaginDual.evalTrigPoly_mem_trigPolySubalg c) m
  refine hre_lim.congr' ?_; filter_upwards [hA.eventually_meas_ne_top] with n hntop
  have hint_sq := (integrableOn_and_sq hntop hm_p ⟨Mp, hMp⟩).2
  have hpt : (fun t : G ↦ g t * starRingEnd ℂ ((1 : PontryaginDual G) t : ℂ)) =
      fun t : G ↦ Complex.ofRealCLM (‖PontryaginDual.evalTrigPoly G c t‖ ^ 2) := by
    ext t
    have hnorm : ((‖PontryaginDual.evalTrigPoly G c t‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ₁ ∈ c.support, ∑ χ₂ ∈ c.support,
          (c χ₁ * starRingEnd ℂ (c χ₂)) * (((χ₁ * χ₂⁻¹) t : Circle) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, PontryaginDual.evalTrigPoly_apply,
        Finsupp.sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ₂ _ ↦ ?_
      rw [map_mul, ← char_mul_conj_eq]; ring
    simpa only [PontryaginDual.one_apply, Circle.coe_one, map_one, mul_one,
      Complex.ofRealCLM_apply, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hnorm.symm
  rw [fourierBohrAvg_apply, Complex.real_smul, hpt,
    Complex.ofRealCLM.integral_comp_comm hint_sq, Complex.ofRealCLM_apply, Complex.re_ofReal_mul,
    Complex.ofReal_re]
/-- Convergence of asymptotic $L^2$-averages to `besicovitchSeminorm m A h ^ 2`. -/
theorem tendsto_norm_sq_avg (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) :
    Tendsto (fun n ↦ (m (A n)).toReal⁻¹ * ∫ t in A n, ‖h t‖ ^ 2 ∂m) atTop
      (𝓝 (besicovitchSeminorm m A h ^ 2)) := by
  have hcauchy_l2 : CauchySeq (fun n ↦ l2Avg m (A n) h) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨p, ⟨c, rfl⟩, hhp⟩ := hh.exists_trigPoly_besicovitchSeminorm_le (div_pos hε four_pos)
    obtain ⟨hm_p, Mp, _, hMp⟩ := trigPoly_aestronglyMeasurable_and_bdd
      (PontryaginDual.evalTrigPoly_mem_trigPolySubalg c) m
    obtain ⟨Mh, hMh⟩ := hh.exists_norm_le
    have hdiff_bdd : ∃ M : ℝ, ∀ t : G, ‖(h - PontryaginDual.evalTrigPoly G c) t‖ ≤ M :=
      ⟨Mh + Mp, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hMh t) (hMp t))⟩
    have hlim_p :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_l2Avg_sq_evalTrigPoly hA c)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hlim_p.cauchySeq (ε / 3) (div_pos hε three_pos)
    have hlt : limsup (fun n ↦ l2Avg m (A n) (h - PontryaginDual.evalTrigPoly G c)) atTop <
        ε / 3 := by
      dsimp only [l2Avg]; rw [← besicovitchSeminorm_of_bdd m A hdiff_bdd]
      exact hhp.trans_lt (by linarith)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt
      (isBoundedUnder_le_l2Avg m A hdiff_bdd.choose_spec))
    have habs : ∀ n, |l2Avg m (A n) h - l2Avg m (A n) (PontryaginDual.evalTrigPoly G c)| ≤
        l2Avg m (A n) (h - PontryaginDual.evalTrigPoly G c) := fun n ↦ by
      rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
      · have hle := l2Avg_add_le m (A n) hm_p (hh.aestronglyMeasurable.sub hm_p) hMp
          hdiff_bdd.choose_spec
        rw [add_sub_cancel] at hle; linarith
      · have hle := l2Avg_add_le m (A n) hh.aestronglyMeasurable (hm_p.sub hh.aestronglyMeasurable)
          hMh fun t ↦ by simpa [norm_sub_rev] using hdiff_bdd.choose_spec t
        have hsymm : l2Avg m (A n) (PontryaginDual.evalTrigPoly G c - h) =
            l2Avg m (A n) (h - PontryaginDual.evalTrigPoly G c) := by simp [l2Avg, norm_sub_rev]
        rw [add_sub_cancel, hsymm] at hle; linarith
    refine ⟨max N₁ N₂, fun j hj k hk ↦ (dist_triangle4 _
      (l2Avg m (A j) (PontryaginDual.evalTrigPoly G c))
      (l2Avg m (A k) (PontryaginDual.evalTrigPoly G c)) _).trans_lt ?_⟩
    have hdj : dist (l2Avg m (A j) h) (l2Avg m (A j) (PontryaginDual.evalTrigPoly G c)) < ε / 3 :=
      (Real.dist_eq _ _ ▸ habs j).trans_lt (hN₂ j ((le_max_right N₁ N₂).trans hj))
    have hdk :
        dist (l2Avg m (A k) (PontryaginDual.evalTrigPoly G c)) (l2Avg m (A k) h) < ε / 3 := by
      rw [dist_comm, Real.dist_eq]; exact (habs k).trans_lt (hN₂ k ((le_max_right N₁ N₂).trans hk))
    have hp_jk : dist (l2Avg m (A j) (PontryaginDual.evalTrigPoly G c))
        (l2Avg m (A k) (PontryaginDual.evalTrigPoly G c)) < ε / 3 := by
      simpa [l2Avg] using hN₁ j ((le_max_left N₁ N₂).trans hj) k ((le_max_left N₁ N₂).trans hk)
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_l2
  have hL_eq : L = besicovitchSeminorm m A h := by
    rw [besicovitchSeminorm_of_bdd m A hh.exists_norm_le]; exact hL.limsup_eq.symm
  have hsq := hL.pow 2; rw [hL_eq] at hsq; simpa [l2Avg_sq] using hsq
omit [MeasurableMul G] [m.IsMulLeftInvariant] in
private lemma integrableOn_re_mul_conj_char {F : Set G} (hint_h : IntegrableOn h F m)
    (z : ℂ) (χ : PontryaginDual G) :
    IntegrableOn (fun t : G ↦ (z * (h t * starRingEnd ℂ (χ t : ℂ))).re) F m :=
  ((integrableOn_mul_conj_char χ hint_h).const_mul z).norm.mono'
    (Complex.continuous_re.comp_aestronglyMeasurable
      ((integrableOn_mul_conj_char χ hint_h).const_mul z).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Complex.abs_re_le_norm _)
private lemma besicovitchSeminorm_sub_trigPoly_sq (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (S : Finset (PontryaginDual G)) (b : PontryaginDual G → ℂ) :
    besicovitchSeminorm m A
        (h - PontryaginDual.evalTrigPoly G (S.sum fun χ ↦ Finsupp.single χ (b χ))) ^ 2 =
      besicovitchSeminorm m A h ^ 2 - ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h‖ ^ 2 +
        ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h - b χ‖ ^ 2 := by
  classical
  let c : PontryaginDual G →₀ ℂ := S.sum fun χ ↦ Finsupp.single χ (b χ)
  let q : G → ℂ := PontryaginDual.evalTrigPoly G c
  have hq_bap := isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg m A
    (PontryaginDual.evalTrigPoly_mem_trigPolySubalg c)
  have hlim_q := tendsto_l2Avg_sq_evalTrigPoly hA c
  have hq_supp : (∑ χ ∈ c.support, ‖c χ‖ ^ 2) = ∑ χ ∈ S, ‖b χ‖ ^ 2 := by
    have hcoeff : ∀ χ : PontryaginDual G, c χ = if χ ∈ S then b χ else 0 := fun χ ↦ by
      dsimp [c]; rw [Finset.sum_apply']; simp [Finsupp.single_apply, eq_comm]
    have hsub : c.support ⊆ S := fun χ hχ ↦ by
      rw [Finsupp.mem_support_iff, hcoeff] at hχ; by_contra hnot; simp [hnot] at hχ
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun χ hχ ↦ by simp [hcoeff χ, hsub hχ]
    · intro χ hχS hnot
      rw [Finsupp.notMem_support_iff] at hnot; simp [hcoeff χ, hχS] at hnot; simp [hnot]
  rw [hq_supp] at hlim_q
  have hsum_lim :
      Tendsto (fun n ↦ 2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * fourierBohrAvg m (A n) χ h).re)
        atTop (𝓝 (2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * fourierBohrCoeff m A χ h).re)) := by
    refine tendsto_const_nhds.mul ?_; clear hq_supp hlim_q hq_bap q c
    induction S using Finset.induction_on with
    | empty => simp
    | insert χ s hχ ih => simp only [Finset.sum_insert hχ]; exact
        (Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hh.hasFourierBohrCoeff_fourierBohrCoeff hA χ).2)).add ih
  have hlim_cross : Tendsto (fun n ↦ (m (A n)).toReal⁻¹ * ∫ t in A n, (2 * ∑ χ ∈ S,
            (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re) ∂m)
        atTop (𝓝 (2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * fourierBohrCoeff m A χ h).re)) := by
    refine hsum_lim.congr' ?_; filter_upwards [hA.eventually_meas_ne_top] with n hntop
    obtain ⟨hint_h, _⟩ := integrableOn_and_sq hntop hh.aestronglyMeasurable hh.exists_norm_le
    rw [integral_const_mul,
      integral_finsetSum S (fun χ _ ↦ integrableOn_re_mul_conj_char hint_h (starRingEnd ℂ (b χ)) χ),
      mul_left_comm]
    refine congrArg (2 * ·) ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hre_int : ∫ t in A n, (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re ∂m =
        (starRingEnd ℂ (b χ) * ∫ t in A n, h t * starRingEnd ℂ (χ t : ℂ) ∂m).re := by
      rw [← integral_const_mul]
      exact Complex.reCLM.integral_comp_comm ((integrableOn_mul_conj_char χ hint_h).const_mul _)
    rw [hre_int, fourierBohrAvg_apply, Complex.real_smul, Complex.ofReal_inv,
      show starRingEnd ℂ (b χ) *
          (((m (A n)).toReal : ℂ)⁻¹ * ∫ t in A n, h t * starRingEnd ℂ (χ t : ℂ) ∂m) =
        (((m (A n)).toReal : ℂ)⁻¹) *
          (starRingEnd ℂ (b χ) * ∫ t in A n, h t * starRingEnd ℂ (χ t : ℂ) ∂m) by ring,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hlim_rhs : Tendsto (fun n ↦ (m (A n)).toReal⁻¹ * ∫ t in A n, ‖(h - q) t‖ ^ 2 ∂m) atTop
        (𝓝 (besicovitchSeminorm m A h ^ 2 -
          2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * fourierBohrCoeff m A χ h).re +
          ∑ χ ∈ S, ‖b χ‖ ^ 2)) := by
    refine (((hh.tendsto_norm_sq_avg hA).sub hlim_cross).add hlim_q).congr' ?_
    filter_upwards [hA.eventually_meas_ne_top] with n hntop
    have ⟨hint_h, hint_h2⟩ := integrableOn_and_sq hntop hh.aestronglyMeasurable hh.exists_norm_le
    have ⟨_, hint_q2⟩ := integrableOn_and_sq hntop hq_bap.aestronglyMeasurable hq_bap.exists_norm_le
    have hint_cross := (integrable_finsetSum S fun χ _ ↦
      integrableOn_re_mul_conj_char hint_h (starRingEnd ℂ (b χ)) χ).const_mul 2
    have hpt : (fun t : G ↦ ‖(h - q) t‖ ^ 2) = fun t : G ↦
        (‖h t‖ ^ 2 - 2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re) +
          ‖q t‖ ^ 2 := funext fun t ↦ by
      have hqt : q t = ∑ χ ∈ S, b χ * (χ t : ℂ) := by dsimp [q, c]; rw [map_sum]; simp
      have hnorm : ‖h t - q t‖ ^ 2 = ‖h t‖ ^ 2 - 2 * (starRingEnd ℂ (q t) * h t).re + ‖q t‖ ^ 2 :=
        by exact_mod_cast complex_norm_sub_sq_eq (h t) (q t)
      have hcross : (starRingEnd ℂ (q t) * h t).re =
          ∑ χ ∈ S, (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re := by
        rw [hqt, map_sum, Finset.sum_mul, Complex.re_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring_nf
      simpa [Pi.sub_apply, hcross] using hnorm
    rw [hpt, integral_add (f := fun t ↦ ‖h t‖ ^ 2 -
          2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re)
        (g := fun t ↦ ‖q t‖ ^ 2) (Integrable.sub hint_h2 hint_cross) hint_q2,
      integral_sub (f := fun t ↦ ‖h t‖ ^ 2)
        (g := fun t ↦ 2 * ∑ χ ∈ S, (starRingEnd ℂ (b χ) * (h t * starRingEnd ℂ (χ t : ℂ))).re)
        hint_h2 hint_cross]
    ring
  refine (tendsto_nhds_unique ((hh.sub hq_bap).tendsto_norm_sq_avg hA) hlim_rhs).trans ?_
  have hterm : ∀ χ ∈ S, ‖fourierBohrCoeff m A χ h - b χ‖ ^ 2 = ‖fourierBohrCoeff m A χ h‖ ^ 2 -
        2 * (starRingEnd ℂ (b χ) * fourierBohrCoeff m A χ h).re + ‖b χ‖ ^ 2 := fun χ _ ↦ by
    exact_mod_cast complex_norm_sub_sq_eq (fourierBohrCoeff m A χ h) (b χ)
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
/-- Pythagorean identity for finite Fourier–Bohr partial sums. -/
theorem besicovitchSeminorm_sub_fourierPartial_sq (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (S : Finset (PontryaginDual G)) :
    besicovitchSeminorm m A (h - PontryaginDual.evalTrigPoly G
          (S.sum fun χ ↦ Finsupp.single χ (fourierBohrCoeff m A χ h))) ^ 2 =
      besicovitchSeminorm m A h ^ 2 - ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h‖ ^ 2 := by
  simpa using besicovitchSeminorm_sub_trigPoly_sq hh hA S (fun χ ↦ fourierBohrCoeff m A χ h)
/-- Bessel's inequality for Besicovitch almost periodic functions. -/
theorem sum_norm_fourierBohrCoeff_sq_le (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) (S : Finset (PontryaginDual G)) :
    ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h‖ ^ 2 ≤ besicovitchSeminorm m A h ^ 2 := by
  have hsq : 0 ≤ besicovitchSeminorm m A h ^ 2 - ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h‖ ^ 2 := by
    rw [← hh.besicovitchSeminorm_sub_fourierPartial_sq hA S]; exact sq_nonneg _
  linarith
/-- Countability of the Fourier–Bohr spectrum `{χ | fourierBohrCoeff m A χ h ≠ 0}`. -/
theorem countable_fourierBohrSpectrum (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) :
    {χ : PontryaginDual G | fourierBohrCoeff m A χ h ≠ 0}.Countable := by
  have hsumm := summable_of_sum_le (fun _ ↦ sq_nonneg _) (hh.sum_norm_fourierBohrCoeff_sq_le hA)
  have hsupp : {χ : PontryaginDual G | fourierBohrCoeff m A χ h ≠ 0} =
      Function.support (fun χ : PontryaginDual G ↦ ‖fourierBohrCoeff m A χ h‖ ^ 2) := by
    ext χ; simp [Function.mem_support]
  rw [hsupp]; exact hsumm.countable_support
/-- Parseval approximation by finite Fourier–Bohr partial sums supported in the spectrum. -/
theorem exists_finset_fourierPartial_le (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (PontryaginDual G), (∀ χ ∈ S, fourierBohrCoeff m A χ h ≠ 0) ∧
      besicovitchSeminorm m A (h - PontryaginDual.evalTrigPoly G
          (S.sum fun χ ↦ Finsupp.single χ (fourierBohrCoeff m A χ h))) ≤ ε := by
  classical
  obtain ⟨q, ⟨c, rfl⟩, hhq⟩ := hh.exists_trigPoly_besicovitchSeminorm_le hε
  let S : Finset (PontryaginDual G) := c.support.filter fun χ ↦ fourierBohrCoeff m A χ h ≠ 0
  have hsum_norm : ∑ χ ∈ S, ‖fourierBohrCoeff m A χ h‖ ^ 2 =
      ∑ χ ∈ c.support, ‖fourierBohrCoeff m A χ h‖ ^ 2 :=
    Finset.sum_subset (Finset.filter_subset _ _) fun χ hχ hnot ↦ by
      simp only [S, Finset.mem_filter, not_and, Classical.not_not] at hnot; simp [hnot hχ]
  have hpyth_c := besicovitchSeminorm_sub_trigPoly_sq hh hA c.support (fun χ ↦ c χ)
  rw [show (c.support.sum fun χ ↦ Finsupp.single χ (c χ)) = c from Finsupp.sum_single c] at hpyth_c
  have hpyth_S := hh.besicovitchSeminorm_sub_fourierPartial_sq hA S; rw [hsum_norm] at hpyth_S
  have hsq_le : besicovitchSeminorm m A (h - PontryaginDual.evalTrigPoly G
        (S.sum fun χ ↦ Finsupp.single χ (fourierBohrCoeff m A χ h))) ^ 2 ≤ ε ^ 2 := by
    have hnonneg : 0 ≤ ∑ χ ∈ c.support, ‖fourierBohrCoeff m A χ h - c χ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (show _ ≤ besicovitchSeminorm m A (h - PontryaginDual.evalTrigPoly G c) ^ 2 by
      linarith).trans (pow_le_pow_left₀ (besicovitchSeminorm_nonneg _ _ _) hhq 2)
  refine ⟨S, fun χ hχ ↦ (Finset.mem_filter.mp hχ).2, ?_⟩
  nlinarith [besicovitchSeminorm_nonneg m A (h - PontryaginDual.evalTrigPoly G
      (S.sum fun χ ↦ Finsupp.single χ (fourierBohrCoeff m A χ h))), hε]
/-- Parseval's identity for Besicovitch almost periodic functions along a Følner sequence. -/
theorem hasSum_norm_fourierBohrCoeff_sq (hh : IsBesicovitchAlmostPeriodic m A h)
    (hA : IsFoelner G m atTop A) :
    HasSum (fun χ : PontryaginDual G ↦ ‖fourierBohrCoeff m A χ h‖ ^ 2)
      (besicovitchSeminorm m A h ^ 2) := by
  have hsumm := summable_of_sum_le (fun _ ↦ sq_nonneg _) (hh.sum_norm_fourierBohrCoeff_sq_le hA)
  have hle := Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (hh.sum_norm_fourierBohrCoeff_sq_le hA)
  have hge : besicovitchSeminorm m A h ^ 2 ≤
      ∑' χ : PontryaginDual G, ‖fourierBohrCoeff m A χ h‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨S, _, hS⟩ := hh.exists_finset_fourierPartial_le hA (Real.sqrt_pos.mpr hε)
    have hpyth := hh.besicovitchSeminorm_sub_fourierPartial_sq hA S
    have hsq : besicovitchSeminorm m A (h - PontryaginDual.evalTrigPoly G
          (S.sum fun χ ↦ Finsupp.single χ (fourierBohrCoeff m A χ h))) ^ 2 ≤ ε :=
      (pow_le_pow_left₀ (besicovitchSeminorm_nonneg _ _ _) hS 2).trans_eq (Real.sq_sqrt hε.le)
    linarith [hsumm.sum_le_tsum S fun _ _ ↦ sq_nonneg _]
  rw [← le_antisymm hle hge]; exact hsumm.hasSum
end FourierSpectrum
end IsBesicovitchAlmostPeriodic
end AlmostPeriodic
section IntWitnesses
/-- Discrete measurable space on `Multiplicative ℤ` for section-local witnesses. -/
local instance instMeasurableSpaceMultiplicativeInt : MeasurableSpace (Multiplicative ℤ) := ⊤
local instance instDiscreteMeasurableSpaceMultiplicativeInt :
    DiscreteMeasurableSpace (Multiplicative ℤ) := ⟨fun _ ↦ trivial⟩
local instance instOpensMeasurableSpaceMultiplicativeInt :
    OpensMeasurableSpace (Multiplicative ℤ) := ⟨fun _ _ ↦ trivial⟩
local instance instMeasurableMulMultiplicativeInt :
    MeasurableMul (Multiplicative ℤ) := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
/-- The symmetric interval sequence `[-n, n]` in `Multiplicative ℤ`. -/
def intSymmIccSeq (n : ℕ) : Set (Multiplicative ℤ) :=
  ↑((Finset.Icc (-(n : ℤ)) n).image Multiplicative.ofAdd)
private lemma count_intSymmIccSeq (n : ℕ) :
    Measure.count (intSymmIccSeq n) = ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
  rw [intSymmIccSeq, Measure.count_apply_finset,
    Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Icc]
  congr 1; omega
private lemma integrableOn_count_finset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (S : Finset (Multiplicative ℤ))
    (f : Multiplicative ℤ → E) : IntegrableOn f (S : Set (Multiplicative ℤ)) Measure.count := by
  classical
  have instFin : Fact (Measure.count (S : Set (Multiplicative ℤ)) < ⊤) := ⟨by simp⟩
  refine Integrable.of_bound (Measurable.aestronglyMeasurable fun _ _ ↦ trivial)
    (∑ y ∈ S, ‖f y‖) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (S : Set (Multiplicative ℤ)) from trivial)]
    with x hx
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hx
private lemma setIntegral_count_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → E) :
    ∫ x in (S : Set (Multiplicative ℤ)), f x ∂Measure.count = ∑ x ∈ S, f x := by
  rw [setIntegral_countable f S.countable_toSet (integrableOn_count_finset S f),
    tsum_fintype, Finset.univ_eq_attach]
  simp [Measure.real, Finset.sum_attach S f]
/-- The symmetric intervals `[-n, n]` form a Følner sequence on `Multiplicative ℤ`. -/
theorem isFoelner_intSymmIccSeq :
    IsFoelner (Multiplicative ℤ) Measure.count atTop intSymmIccSeq where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ trivial
  eventually_meas_ne_zero := Eventually.of_forall fun n ↦ by
    rw [count_intSymmIccSeq]; exact Nat.cast_ne_zero.mpr (by omega)
  eventually_meas_ne_top := Eventually.of_forall fun n ↦ by
    rw [count_intSymmIccSeq]; exact ENNReal.natCast_ne_top _
  tendsto_meas_smul_symmDiff g := by
    let k : ℤ := Multiplicative.toAdd g
    have hbound : ∀ n : ℕ, Measure.count ((g • intSymmIccSeq n) ∆ intSymmIccSeq n) /
          Measure.count (intSymmIccSeq n) ≤
          (((2 * (2 * |k|.natAbs + 1) : ℕ) : ℝ≥0∞) / ((2 * n + 1 : ℕ) : ℝ≥0∞)) := by
      intro n
      let C : Finset (Multiplicative ℤ) := (Finset.Icc (-(n : ℤ) - |k|) (-(n : ℤ) + |k|) ∪
          Finset.Icc ((n : ℤ) - |k|) ((n : ℤ) + |k|)).image Multiplicative.ofAdd
      have hsub : (g • intSymmIccSeq n) ∆ intSymmIccSeq n ⊆ (C : Set (Multiplicative ℤ)) := by
        intro x hx
        simp only [intSymmIccSeq, Finset.coe_image, Finset.coe_Icc, Set.mem_symmDiff,
          Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_image, Set.mem_Icc] at hx
        obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
        simp only [C, Finset.coe_image, Finset.coe_union, Finset.coe_Icc, Set.mem_image,
          Set.mem_union, Set.mem_Icc, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        have hstep : ∀ x y : ℤ, (-(n : ℤ) ≤ y ∧ y ≤ n) → ¬ (-(n : ℤ) ≤ x ∧ x ≤ n) →
            |x - y| ≤ |k| → -(n : ℤ) - |k| ≤ x ∧ x ≤ -(n : ℤ) + |k| ∨
              (n : ℤ) - |k| ≤ x ∧ x ≤ (n : ℤ) + |k| := fun x y hy hx_not hdiff ↦ by
          have := (le_abs_self (x - y)).trans hdiff; have := neg_le_of_abs_le hdiff; omega
        rcases hx with ⟨⟨a, ha, haeq⟩, hnot⟩ | ⟨⟨a, ha, haeq⟩, hnot⟩
        · have h1 := congrArg Multiplicative.toAdd haeq
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h1
          exact hstep m a ha (fun h ↦ hnot ⟨m, h, rfl⟩) (by rw [show m - a = k by omega])
        · obtain rfl := Multiplicative.ofAdd.injective haeq
          have hnot_ka : ¬ (-(n : ℤ) ≤ -k + a ∧ -k + a ≤ n) := fun h ↦
            hnot ⟨-k + a, h, Multiplicative.toAdd.injective (by simp [k, add_comm])⟩
          rcases hstep (-k + a) a ha hnot_ka (by simp) with hL | hR <;>
            rcases le_total 0 k with hk0 | hk0
          · left; rw [abs_of_nonneg hk0] at hL ⊢; omega
          · left; rw [abs_of_nonpos hk0] at hL ⊢; omega
          · right; rw [abs_of_nonneg hk0] at hR ⊢; omega
          · right; rw [abs_of_nonpos hk0] at hR ⊢; omega
      have hcard_C : C.card ≤ 2 * (2 * |k|.natAbs + 1) :=
        Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by
          rw [Int.card_Icc, Int.card_Icc]; omega))
      rw [count_intSymmIccSeq]
      exact ENNReal.div_le_div_right ((measure_mono hsub).trans
        (by rw [Measure.count_apply_finset]; exact Nat.cast_le.mpr hcard_C)) _
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        (((2 * (2 * |k|.natAbs + 1) : ℕ) : ℝ≥0∞) / ((2 * n + 1 : ℕ) : ℝ≥0∞))) atTop (𝓝 0) := by
      have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)) :
          Tendsto (fun n : ℕ ↦
            ((2 * (2 * |k|.natAbs + 1) : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
      simp only [Function.comp_def, ENNReal.ofReal_zero] at henn
      exact henn.congr fun n ↦ by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ bot_le) hbound
/-- The alternating character `k ↦ (-1)^k` on `Multiplicative ℤ`. -/
def intAltChar : PontryaginDual (Multiplicative ℤ) where
  toFun t := (-1 : Circle) ^ (Multiplicative.toAdd t)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add];
  continuous_toFun := continuous_of_discreteTopology
private lemma intAltChar_ne_one : intAltChar ≠ 1 := by
  intro h; have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change (-1 : Circle) ^ (1 : ℤ) = 1 at h1
  rw [zpow_one, Circle.ext_iff, Circle.coe_neg, Circle.coe_one] at h1; norm_num at h1
/-- The trigonometric polynomial `1 + (-1)^k` on `Multiplicative ℤ`. -/
def intAltCharSum : Multiplicative ℤ → ℂ := fun t ↦ 1 + (intAltChar t : ℂ)
/-- `intAltCharSum` is Besicovitch almost periodic along `intSymmIccSeq`. -/
theorem isBesicovitchAlmostPeriodic_intAltCharSum :
    IsBesicovitchAlmostPeriodic Measure.count intSymmIccSeq intAltCharSum :=
  isBesicovitchAlmostPeriodic_of_mem_trigPolySubalg Measure.count intSymmIccSeq
    (add_mem (one_mem _) (PontryaginDual.char_mem_trigPolySubalg intAltChar))
/-- The Besicovitch $L^2$-seminorm of `intAltCharSum` along `intSymmIccSeq` equals `√2 > 0`. -/
theorem besicovitchSeminorm_intAltCharSum :
    besicovitchSeminorm Measure.count intSymmIccSeq intAltCharSum = Real.sqrt 2 := by
  classical
  let c : PontryaginDual (Multiplicative ℤ) →₀ ℂ :=
    Finsupp.single 1 1 + Finsupp.single intAltChar 1
  have hc : intAltCharSum = PontryaginDual.evalTrigPoly (Multiplicative ℤ) c := by
    ext t; dsimp [c]
    rw [map_add (PontryaginDual.evalTrigPoly (Multiplicative ℤ))]; simp [intAltCharSum]
  have hpyth := isBesicovitchAlmostPeriodic_intAltCharSum.besicovitchSeminorm_sub_fourierPartial_sq
    isFoelner_intSymmIccSeq ({1, intAltChar} : Finset (PontryaginDual (Multiplicative ℤ)))
  have hcoeff1 : fourierBohrCoeff Measure.count intSymmIccSeq 1 intAltCharSum = 1 := by
    rw [hc, fourierBohrCoeff_evalTrigPoly isFoelner_intSymmIccSeq]; simp [c, intAltChar_ne_one.symm]
  have hcoeff2 : fourierBohrCoeff Measure.count intSymmIccSeq intAltChar intAltCharSum = 1 := by
    rw [hc, fourierBohrCoeff_evalTrigPoly isFoelner_intSymmIccSeq]; simp [c, intAltChar_ne_one]
  rw [Finset.sum_pair intAltChar_ne_one.symm, Finset.sum_pair intAltChar_ne_one.symm,
    hcoeff1, hcoeff2, ← hc, sub_self, besicovitchSeminorm_zero, zero_pow two_ne_zero] at hpyth
  have hsq : besicovitchSeminorm Measure.count intSymmIccSeq intAltCharSum ^ 2 = 2 := by
    norm_num at hpyth; linarith
  nlinarith [besicovitchSeminorm_nonneg Measure.count intSymmIccSeq intAltCharSum,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
/-- The discrete Heaviside step function `k ↦ 1_{k ≥ 0}` on `Multiplicative ℤ`. -/
def intHeaviside : Multiplicative ℤ → ℂ := fun t ↦ if 0 ≤ Multiplicative.toAdd t then 1 else 0
private lemma tendsto_half_ratio :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine (((by simpa using tendsto_const_nhds.add hinv :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1)).div
    (by simpa using tendsto_const_nhds.add hinv :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 2)) two_ne_zero)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply]; field_simp [hn']
private lemma besicovitchSeminorm_intHeaviside_sq :
    besicovitchSeminorm Measure.count intSymmIccSeq intHeaviside ^ 2 = (1 / 2 : ℝ) := by
  have hint :
      ∀ n : ℕ, ∫ t in intSymmIccSeq n, ‖intHeaviside t‖ ^ 2 ∂Measure.count = (n + 1 : ℝ) :=
    fun n ↦ by
      rw [intSymmIccSeq, setIntegral_count_finset,
        Finset.sum_image (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h),
        Finset.sum_congr rfl fun k _ ↦ (by dsimp [intHeaviside]; split_ifs <;> norm_num :
          ‖intHeaviside (Multiplicative.ofAdd k)‖ ^ 2 = if 0 ≤ k then (1 : ℝ) else 0),
        ← Finset.sum_filter,
        show (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ 0 ≤ k) = Finset.Icc (0 : ℤ) n by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
        Finset.sum_const, nsmul_eq_mul, mul_one]; simp [Int.card_Icc]
  have hlim : Tendsto (fun n ↦ Real.sqrt ((Measure.count (intSymmIccSeq n)).toReal⁻¹ *
        ∫ t in intSymmIccSeq n, ‖intHeaviside t‖ ^ 2 ∂Measure.count)) atTop
      (𝓝 (Real.sqrt (1 / 2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_half_ratio.congr fun n ↦ by
      rw [count_intSymmIccSeq, hint, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, inv_mul_eq_div])
  rw [besicovitchSeminorm_of_bdd Measure.count intSymmIccSeq
      ⟨1, fun t ↦ by dsimp [intHeaviside]; split_ifs <;> norm_num⟩,
    hlim.limsup_eq, Real.sq_sqrt (by norm_num)]
private lemma hasFourierBohrCoeff_intHeaviside (χ : PontryaginDual (Multiplicative ℤ)) :
    HasFourierBohrCoeff Measure.count intSymmIccSeq χ intHeaviside
      (by classical exact if χ = 1 then (1 / 2 : ℂ) else 0) := by
  classical
  refine ⟨Eventually.of_forall fun n ↦
    integrableOn_count_finset ((Finset.Icc (-(n : ℤ)) n).image Multiplicative.ofAdd) _, ?_⟩
  let z : ℂ := starRingEnd ℂ (χ (Multiplicative.ofAdd 1) : ℂ)
  have hsum_formula : ∀ n : ℕ, fourierBohrAvg Measure.count (intSymmIccSeq n) χ intHeaviside =
        (((2 * (n : ℝ) + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range (n + 1), z ^ j := by
    intro n
    rw [fourierBohrAvg_apply, intSymmIccSeq, setIntegral_count_finset,
      Finset.sum_image (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h), ← intSymmIccSeq,
      count_intSymmIccSeq, ENNReal.toReal_natCast, Complex.real_smul]
    have h1 : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, intHeaviside (Multiplicative.ofAdd k) *
          starRingEnd ℂ (χ (Multiplicative.ofAdd k) : ℂ) =
        ∑ k ∈ Finset.Icc (0 : ℤ) n, starRingEnd ℂ (χ (Multiplicative.ofAdd k) : ℂ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ (by dsimp [intHeaviside]; split_ifs <;> simp :
          intHeaviside (Multiplicative.ofAdd k) * starRingEnd ℂ (χ (Multiplicative.ofAdd k) : ℂ) =
            if 0 ≤ k then starRingEnd ℂ (χ (Multiplicative.ofAdd k) : ℂ) else 0),
        ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : ∑ k ∈ Finset.Icc (0 : ℤ) n, starRingEnd ℂ (χ (Multiplicative.ofAdd k) : ℂ) =
        ∑ j ∈ Finset.range (n + 1), z ^ j := by
      have hbij :
          Finset.Icc (0 : ℤ) n = (Finset.range (n + 1)).image (fun j : ℕ ↦ (j : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hk0, hkn⟩ ↦ by lift k to ℕ using hk0; exact ⟨k, by omega, rfl⟩,
          fun ⟨j, hj, hjk⟩ ↦ by omega⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Multiplicative.ofAdd (j : ℤ) = (Multiplicative.ofAdd 1) ^ j from
        Multiplicative.toAdd.injective (by simp), map_pow, Circle.coe_pow, map_pow]
    rw [h1, h2]; push_cast; rfl
  by_cases hχ1 : χ = 1
  · subst hχ1; simp only [↓reduceIte]
    have hz1 : z = 1 := by simp [z]
    have hrat := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_half_ratio
    simp only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      at hrat
    exact hrat.congr fun n ↦ by rw [hsum_formula, hz1]; simp [inv_mul_eq_div]
  · simp only [hχ1, ↓reduceIte]
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ hχ1 (PontryaginDual.ext fun t ↦ by
      obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective t
      have h1 : χ (Multiplicative.ofAdd 1) = 1 := Circle.coe_inj.mp (by
        simpa [z] using congrArg (starRingEnd ℂ) hz1)
      rw [show Multiplicative.ofAdd k = (Multiplicative.ofAdd 1) ^ k from
        Multiplicative.toAdd.injective (by simp), map_zpow, h1, one_zpow,
        PontryaginDual.one_apply])
    have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1.symm)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)) :
        Tendsto (fun n : ℕ ↦ (2 / ‖1 - z‖) / (2 * (n : ℝ) + 1)) atTop (𝓝 0))
    rw [hsum_formula, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hnorm_sum : ‖∑ j ∈ Finset.range (n + 1), z ^ j‖ ≤ 2 / ‖1 - z‖ := by
      rw [le_div_iff₀ h1z, ← norm_mul, geom_sum_mul_neg]; have hz_norm : ‖z‖ = 1 := by simp [z]
      exact (norm_sub_le _ _).trans_eq (by simp [hz_norm]; norm_num)
    exact (mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (by positivity))).trans_eq
      (inv_mul_eq_div _ _)
/-- The discrete Heaviside step function `intHeaviside` is bounded and measurable on
`Multiplicative ℤ`, yet is NOT Besicovitch almost periodic along `intSymmIccSeq`. -/
theorem not_isBesicovitchAlmostPeriodic_intHeaviside :
    ¬ IsBesicovitchAlmostPeriodic Measure.count intSymmIccSeq intHeaviside := by
  intro hbap; classical
  have hparseval := hbap.hasSum_norm_fourierBohrCoeff_sq isFoelner_intSymmIccSeq
  have hcoeff : (fun χ : PontryaginDual (Multiplicative ℤ) ↦
      ‖fourierBohrCoeff Measure.count intSymmIccSeq χ intHeaviside‖ ^ 2) =
      fun χ ↦ if χ = 1 then (1 / 4 : ℝ) else 0 := by
    ext χ; rw [(hasFourierBohrCoeff_intHeaviside χ).fourierBohrCoeff_eq]; split_ifs <;> norm_num
  rw [hcoeff, besicovitchSeminorm_intHeaviside_sq] at hparseval
  have heq := hparseval.unique (hasSum_ite_eq (1 : PontryaginDual (Multiplicative ℤ)) (1 / 4 : ℝ))
  norm_num at heq
end IntWitnesses
end MeasureTheory
