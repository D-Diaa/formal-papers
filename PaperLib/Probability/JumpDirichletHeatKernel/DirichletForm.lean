module

public import PaperLib.Probability.MarkovProcess.CarreDuChamp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Symmetric Jump Dirichlet Forms, Beurling–Deny Contractions, and Stroock–Lévy Inequalities

Symmetric jump measures on measurable spaces, extended and real bilinear jump Dirichlet forms,
reversible Markov kernel bridges to `markovCarreDuChamp`, `markovStepOp`, and `markovDiffGenerator`,
Beurling–Deny normal contractions and lattice submodularity, bounded-observable product bounds and
nonlocal Leibniz identities, and sharp Stroock–Lévy power inequalities.

## Main declarations

* `ProbabilityTheory.IsSymmetricJumpMeasure`, `ProbabilityTheory.jumpExtEnergy`,
  `ProbabilityTheory.HasFiniteJumpEnergy`, `ProbabilityTheory.jumpDirichletForm`,
  `ProbabilityTheory.IsNormalContraction`, `ProbabilityTheory.sq_jumpDirichletForm_le`.
* `ProbabilityTheory.isSymmetricJumpMeasure_compProd_iff_isReversible`,
  `ProbabilityTheory.jumpDirichletForm_compProd_eq_integral_carreDuChamp`,
  `ProbabilityTheory.jumpDirichletForm_compProd_eq_integral_sub_stepOp`,
  `ProbabilityTheory.jumpDirichletForm_compProd_eq_neg_integral_diffGenerator`.
* `ProbabilityTheory.jumpDirichletForm_comp_le`, `ProbabilityTheory.sqrt_jumpDirichletForm_mul_le`,
  `ProbabilityTheory.jumpDirichletForm_leibniz_symm`, `ProbabilityTheory.sq_rpow_half_sub_le`,
  `ProbabilityTheory.jumpDirichletForm_rpow_half_le_of_bounded`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

section SymmetricJumpMeasuresAndForms
section SymmetricJumpMeasure
variable {E : Type*} [MeasurableSpace E]

/-- A measure $J$ on $E \times E$ is a symmetric jump measure if $\mathrm{swap}_\# J = J$. -/
def IsSymmetricJumpMeasure (J : Measure (E × E)) : Prop := J.map Prod.swap = J

/-- Definitional unfolding of `IsSymmetricJumpMeasure`. -/
lemma isSymmetricJumpMeasure_def (J : Measure (E × E)) :
    IsSymmetricJumpMeasure J = (J.map Prod.swap = J) := rfl

/-- Characterization of a symmetric jump measure via coordinate swap pushforward. -/
@[simp, grind =] lemma isSymmetricJumpMeasure_iff (J : Measure (E × E)) :
    IsSymmetricJumpMeasure J ↔ J.map Prod.swap = J := Iff.rfl

/-- A symmetric jump measure is invariant under pushforward by `Prod.swap`. -/
lemma IsSymmetricJumpMeasure.map_swap {J : Measure (E × E)} (hJ : IsSymmetricJumpMeasure J) :
    J.map Prod.swap = J := hJ

/-- Bochner integral invariance under coordinate transposition for a symmetric jump measure. -/
theorem IsSymmetricJumpMeasure.integral_swap {J : Measure (E × E)}
    (hJ : IsSymmetricJumpMeasure J) (F : E × E → ℝ) : ∫ z, F (Prod.swap z) ∂J = ∫ z, F z ∂J := by
  by_cases hF : AEStronglyMeasurable F J
  · have hFm : AEStronglyMeasurable F (J.map Prod.swap) := by rwa [hJ.map_swap]
    exact (integral_map measurable_swap.aemeasurable hFm).symm.trans (by rw [hJ.map_swap])
  · have hF_sw : ¬ AEStronglyMeasurable (fun z ↦ F (Prod.swap z)) J := fun h ↦ hF <| by
      have h1 : AEStronglyMeasurable (fun z ↦ F (Prod.swap z)) (J.map Prod.swap) := by
        rwa [hJ.map_swap]
      exact (show F = (fun z ↦ F (Prod.swap z)) ∘ Prod.swap by ext ⟨x, y⟩; rfl) ▸
        h1.comp_measurable measurable_swap
    rw [integral_undef (fun hi ↦ hF_sw hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ hF hi.aestronglyMeasurable)]

/-- Integrability is preserved under coordinate transposition for a symmetric jump measure. -/
lemma IsSymmetricJumpMeasure.integrable_swap {J : Measure (E × E)}
    (hJ : IsSymmetricJumpMeasure J) {F : E × E → ℝ} (hF : Integrable F J) :
    Integrable (fun z ↦ F (Prod.swap z)) J := by
  have hFm : Integrable F (J.map Prod.swap) := by rwa [hJ.map_swap]
  exact (integrable_map_measure hFm.aestronglyMeasurable measurable_swap.aemeasurable).mp hFm

/-- The zero measure on $E \times E$ is a symmetric jump measure. -/
lemma isSymmetricJumpMeasure_zero : IsSymmetricJumpMeasure (0 : Measure (E × E)) := by
  rw [isSymmetricJumpMeasure_iff, Measure.map_zero]

/-- The sum of two symmetric jump measures is a symmetric jump measure. -/
lemma IsSymmetricJumpMeasure.add {J₁ J₂ : Measure (E × E)}
    (hJ₁ : IsSymmetricJumpMeasure J₁) (hJ₂ : IsSymmetricJumpMeasure J₂) :
    IsSymmetricJumpMeasure (J₁ + J₂) := by
  rw [isSymmetricJumpMeasure_iff, Measure.map_add _ _ measurable_swap, hJ₁.map_swap, hJ₂.map_swap]

/-- A nonnegative scalar multiple of a symmetric jump measure is a symmetric jump measure. -/
lemma IsSymmetricJumpMeasure.smul {J : Measure (E × E)} (hJ : IsSymmetricJumpMeasure J)
    (c : ℝ≥0∞) : IsSymmetricJumpMeasure (c • J) := by
  rw [isSymmetricJumpMeasure_iff]; ext s hs
  rw [Measure.map_apply measurable_swap hs, smul_apply, smul_apply,
    ← Measure.map_apply measurable_swap hs, hJ.map_swap]

private lemma not_isSymmetricJumpMeasure_dirac [MeasurableSingletonClass (E × E)] {a b : E}
    (hab : a ≠ b) : ¬ IsSymmetricJumpMeasure (Measure.dirac (a, b)) := by
  rw [isSymmetricJumpMeasure_iff]; intro h
  have hval := congrArg (fun μ : Measure (E × E) ↦ μ {(a, b)}) h
  rw [Measure.map_dirac' measurable_swap, Prod.swap_prod_mk,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Set.indicator_of_notMem (by simp [hab.symm])] at hval
  exact zero_ne_one hval
end SymmetricJumpMeasure

/-- Positive witness on `Bool`: symmetrized off-diagonal Dirac jump measure. -/
theorem isSymmetricJumpMeasure_bool_witness :
    IsSymmetricJumpMeasure (Measure.dirac (false, true) + Measure.dirac (true, false)) := by
  rw [isSymmetricJumpMeasure_iff, Measure.map_add _ _ measurable_swap,
    Measure.map_dirac' measurable_swap, Measure.map_dirac' measurable_swap]
  exact add_comm _ _

/-- Negative witness on `Bool`: $\delta_{(\mathrm{false}, \mathrm{true})}$ is not symmetric. -/
theorem not_isSymmetricJumpMeasure_dirac_bool :
    ¬ IsSymmetricJumpMeasure (Measure.dirac (false, true)) :=
  not_isSymmetricJumpMeasure_dirac Bool.false_ne_true

/-- Positive witness on `ℝ`: `volume.prod volume` is a symmetric jump measure. -/
theorem isSymmetricJumpMeasure_volume_prod_real :
    IsSymmetricJumpMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)) := Measure.prod_swap

/-- Negative witness on `ℝ`: $\delta_{(0, 1)}$ is not a symmetric jump measure. -/
theorem not_isSymmetricJumpMeasure_dirac_real :
    ¬ IsSymmetricJumpMeasure (Measure.dirac ((0 : ℝ), (1 : ℝ))) :=
  not_isSymmetricJumpMeasure_dirac zero_ne_one

section JumpEnergiesAndForms
variable {E : Type*} [MeasurableSpace E]

/-- Extended quadratic jump Dirichlet energy $\mathcal{E}_J^{\mathrm{ext}}(u) \in [0, \infty]$. -/
noncomputable def jumpExtEnergy (J : Measure (E × E)) (u : E → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂J

/-- Definitional unfolding of `jumpExtEnergy`. -/
lemma jumpExtEnergy_def (J : Measure (E × E)) :
    jumpExtEnergy J = fun u ↦ (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂J := rfl

/-- Evaluation formula for the extended quadratic jump Dirichlet energy. -/
@[simp, grind =] lemma jumpExtEnergy_apply (J : Measure (E × E)) (u : E → ℝ) :
    jumpExtEnergy J u = (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂J := rfl

/-- The zero function has zero extended jump Dirichlet energy. -/
lemma jumpExtEnergy_zero (J : Measure (E × E)) : jumpExtEnergy J 0 = 0 := by
  simp [jumpExtEnergy_apply]

/-- Any constant function has zero extended jump Dirichlet energy. -/
lemma jumpExtEnergy_const (J : Measure (E × E)) (c : ℝ) : jumpExtEnergy J (fun _ ↦ c) = 0 := by
  simp [jumpExtEnergy_apply]

/-- Predicate asserting that $(x, y) \mapsto (u(x) - u(y))^2$ is $J$-integrable. -/
def HasFiniteJumpEnergy (J : Measure (E × E)) (u : E → ℝ) : Prop :=
  Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) J

/-- Definitional unfolding of `HasFiniteJumpEnergy`. -/
lemma hasFiniteJumpEnergy_def (J : Measure (E × E)) (u : E → ℝ) :
    HasFiniteJumpEnergy J u = Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) J := rfl

/-- Characterization of `HasFiniteJumpEnergy` via $J$-integrability of squared increments. -/
@[simp, grind =] lemma hasFiniteJumpEnergy_iff (J : Measure (E × E)) (u : E → ℝ) :
    HasFiniteJumpEnergy J u ↔ Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) J := Iff.rfl

/-- The zero function has finite jump energy. -/
lemma hasFiniteJumpEnergy_zero (J : Measure (E × E)) : HasFiniteJumpEnergy J 0 := by
  simp [hasFiniteJumpEnergy_iff]

/-- Any constant function has finite jump energy. -/
lemma hasFiniteJumpEnergy_const (J : Measure (E × E)) (c : ℝ) :
    HasFiniteJumpEnergy J (fun _ ↦ c) := by simp [hasFiniteJumpEnergy_iff]

/-- Every bounded measurable function has finite jump energy with respect to a finite measure. -/
lemma HasFiniteJumpEnergy.of_isBoundedMeasurable {J : Measure (E × E)} [IsFiniteMeasure J]
    {u : E → ℝ} (hu : IsBoundedMeasurable u) : HasFiniteJumpEnergy J u := by
  obtain ⟨Mu, hMu⟩ := hu.exists_abs_le
  refine IsBoundedMeasurable.integrable_finite ⟨((hu.measurable.comp measurable_fst).sub
    (hu.measurable.comp measurable_snd)).pow_const 2, (2 * max Mu 0) ^ 2, fun z ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  have hdiff : |u z.1 - u z.2| ≤ 2 * max Mu 0 := (abs_sub _ _).trans
    (by linarith [(hMu z.1).trans (le_max_left Mu 0), (hMu z.2).trans (le_max_left Mu 0)])
  nlinarith [sq_abs (u z.1 - u z.2), abs_nonneg (u z.1 - u z.2)]

/-- Real bilinear jump Dirichlet form $\mathcal{E}_J(u, v)$. -/
noncomputable def jumpDirichletForm (J : Measure (E × E)) (u v : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (u z.1 - u z.2) * (v z.1 - v z.2) ∂J

/-- Evaluation formula for the real bilinear jump Dirichlet form. -/
@[simp, grind =] lemma jumpDirichletForm_apply (J : Measure (E × E)) (u v : E → ℝ) :
    jumpDirichletForm J u v = (1 / 2 : ℝ) * ∫ z, (u z.1 - u z.2) * (v z.1 - v z.2) ∂J := rfl

/-- Symmetry of the bilinear jump Dirichlet form: $\mathcal{E}_J(u, v) = \mathcal{E}_J(v, u)$. -/
lemma jumpDirichletForm_comm (J : Measure (E × E)) (u v : E → ℝ) :
    jumpDirichletForm J u v = jumpDirichletForm J v u :=
  congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))

/-- Nonnegativity of the diagonal jump Dirichlet form $\mathcal{E}_J(u, u) \ge 0$. -/
lemma jumpDirichletForm_self_nonneg (J : Measure (E × E)) (u : E → ℝ) :
    0 ≤ jumpDirichletForm J u u :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_self_nonneg _)

/-- Diagonal representation
$\mathcal{E}_J(u, u) = \frac{1}{2} \int (u(x) - u(y))^2\,\mathrm{d}J$. -/
lemma jumpDirichletForm_self_eq_integral_sq (J : Measure (E × E)) (u : E → ℝ) :
    jumpDirichletForm J u u = (1 / 2 : ℝ) * ∫ z, (u z.1 - u z.2) ^ 2 ∂J :=
  congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm))

/-- The jump Dirichlet form vanishes when its left argument is zero. -/
lemma jumpDirichletForm_zero_left (J : Measure (E × E)) (v : E → ℝ) :
    jumpDirichletForm J 0 v = 0 := by simp [jumpDirichletForm_apply]

/-- The jump Dirichlet form vanishes when its right argument is zero. -/
lemma jumpDirichletForm_zero_right (J : Measure (E × E)) (u : E → ℝ) :
    jumpDirichletForm J u 0 = 0 := by simp [jumpDirichletForm_apply]

/-- The jump Dirichlet form vanishes when its left argument is constant. -/
lemma jumpDirichletForm_const_left (J : Measure (E × E)) (c : ℝ) (v : E → ℝ) :
    jumpDirichletForm J (fun _ ↦ c) v = 0 := by simp [jumpDirichletForm_apply]

/-- The jump Dirichlet form vanishes when its right argument is constant. -/
lemma jumpDirichletForm_const_right (J : Measure (E × E)) (u : E → ℝ) (c : ℝ) :
    jumpDirichletForm J u (fun _ ↦ c) = 0 := by simp [jumpDirichletForm_apply]
end JumpEnergiesAndForms

/-- Positive witness: $0$ has finite jump energy on `volume.prod volume`. -/
theorem hasFiniteJumpEnergy_zero_volume_prod_real :
    HasFiniteJumpEnergy ((volume : Measure ℝ).prod (volume : Measure ℝ)) (0 : ℝ → ℝ) :=
  hasFiniteJumpEnergy_zero _

/-- Negative witness: `id` fails `HasFiniteJumpEnergy` on `volume.prod volume`. -/
theorem not_hasFiniteJumpEnergy_id_volume_prod_real :
    ¬ HasFiniteJumpEnergy ((volume : Measure ℝ).prod (volume : Measure ℝ)) (id : ℝ → ℝ) := by
  rw [hasFiniteJumpEnergy_iff]; intro h
  have hlt : ∫⁻ z : ℝ × ℝ, ‖(z.1 - z.2) ^ 2‖ₑ ∂(volume.prod volume) < ⊤ := h.hasFiniteIntegral
  have hle1 : (volume.prod volume) ((Ici (2 : ℝ)) ×ˢ (Icc (0 : ℝ) 1)) ≤
      ∫⁻ z in (Ici (2 : ℝ)) ×ˢ (Icc (0 : ℝ) 1), ‖(z.1 - z.2) ^ 2‖ₑ ∂(volume.prod volume) := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono' (measurableSet_Ici.prod measurableSet_Icc) fun z hz ↦ ?_
    have hz1 : (2 : ℝ) ≤ z.1 := hz.1; have hz2 : z.2 ≤ 1 := hz.2.2
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]; exact ENNReal.one_le_ofReal.mpr (by nlinarith)
  have hle2 := setLIntegral_le_lintegral ((Ici (2 : ℝ)) ×ˢ (Icc (0 : ℝ) 1))
    (fun z : ℝ × ℝ ↦ ‖(z.1 - z.2) ^ 2‖ₑ) (μ := volume.prod volume)
  have hvol : (volume.prod volume) ((Ici (2 : ℝ)) ×ˢ (Icc (0 : ℝ) 1)) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ici, Real.volume_Icc]; norm_num
  rw [hvol, top_le_iff] at hle1; exact hlt.ne (top_le_iff.mp (hle1 ▸ hle2))

/-- Origin-fixing $1$-Lipschitz normal contraction on $\mathbb{R}$. -/
def IsNormalContraction (φ : ℝ → ℝ) : Prop := φ 0 = 0 ∧ LipschitzWith 1 φ

/-- Definitional unfolding of `IsNormalContraction`. -/
lemma isNormalContraction_def (φ : ℝ → ℝ) :
    IsNormalContraction φ = (φ 0 = 0 ∧ LipschitzWith 1 φ) := rfl

/-- Characterization of `IsNormalContraction` via vanishing at $0$ and $1$-Lipschitz continuity. -/
@[simp, grind =] lemma isNormalContraction_iff (φ : ℝ → ℝ) :
    IsNormalContraction φ ↔ φ 0 = 0 ∧ LipschitzWith 1 φ := Iff.rfl

/-- Pointwise absolute-increment characterization of `IsNormalContraction`. -/
theorem isNormalContraction_iff_abs_sub_le (φ : ℝ → ℝ) :
    IsNormalContraction φ ↔ φ 0 = 0 ∧ ∀ a b : ℝ, |φ a - φ b| ≤ |a - b| := by
  rw [isNormalContraction_iff, lipschitzWith_iff_dist_le_mul]; simp [Real.dist_eq]

/-- Normal contractions are closed under composition. -/
theorem IsNormalContraction.comp {ψ φ : ℝ → ℝ}
    (hψ : IsNormalContraction ψ) (hφ : IsNormalContraction φ) : IsNormalContraction (ψ ∘ φ) :=
  ⟨by simp [hφ.1, hψ.1], by simpa using hψ.2.comp hφ.2⟩

/-- The identity map on $\mathbb{R}$ is a normal contraction. -/
theorem isNormalContraction_id : IsNormalContraction (id : ℝ → ℝ) := ⟨rfl, LipschitzWith.id⟩

/-- The absolute value map on $\mathbb{R}$ is a normal contraction. -/
theorem isNormalContraction_abs : IsNormalContraction (abs : ℝ → ℝ) :=
  (isNormalContraction_iff_abs_sub_le _).mpr ⟨abs_zero, abs_abs_sub_abs_le_abs_sub⟩

/-- The positive-part map $r \mapsto \max(r, 0)$ is a normal contraction. -/
theorem isNormalContraction_posPart : IsNormalContraction (fun r : ℝ ↦ max r 0) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨max_self 0, fun a b ↦ ?_⟩
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- The negative-part map $r \mapsto \max(-r, 0)$ is a normal contraction. -/
theorem isNormalContraction_negPart : IsNormalContraction (fun r : ℝ ↦ max (-r) 0) :=
  isNormalContraction_posPart.comp ((isNormalContraction_iff_abs_sub_le _).mpr
    ⟨neg_zero, fun a b ↦ by rw [show -a - -b = -(a - b) by ring, abs_neg]⟩)

/-- The unit-interval clamping map $r \mapsto \min(\max(r, 0), 1)$ is a normal contraction. -/
theorem isNormalContraction_unitClamp : IsNormalContraction (fun r : ℝ ↦ min (max r 0) 1) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨by norm_num, fun a b ↦ ?_⟩
  have hmin : ∀ x y : ℝ, |min x 1 - min y 1| ≤ |x - y| := fun x y ↦ by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact (hmin _ _).trans
    (((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2 a b)

/-- Negative witness: $r \mapsto r + 1$ is not a normal contraction. -/
theorem not_isNormalContraction_add_one : ¬ IsNormalContraction (fun r : ℝ ↦ r + 1) := by
  rintro ⟨h0, _⟩; norm_num at h0

/-- Negative witness: $r \mapsto 2 r$ is not a normal contraction. -/
theorem not_isNormalContraction_two_mul : ¬ IsNormalContraction (fun r : ℝ ↦ 2 * r) := by
  rw [isNormalContraction_iff_abs_sub_le]; rintro ⟨_, hlip⟩; have h1 := hlip 1 0; norm_num at h1
end SymmetricJumpMeasuresAndForms

section AlgebraKernelBeurlingDenyAndStroockLevy
variable {E : Type*} [MeasurableSpace E]

private lemma pairMeasurable {u : E → ℝ} (hu : Measurable u) :
    Measurable (fun z : E × E ↦ u z.1 - u z.2) :=
  (hu.comp measurable_fst).sub (hu.comp measurable_snd)

private lemma hasFiniteJumpEnergy_of_dom {J : Measure (E × E)} {d : E → ℝ} {g : E × E → ℝ}
    (hm : Measurable d) (hg : Integrable g J)
    (hdom : ∀ z : E × E, (d z.1 - d z.2) ^ 2 ≤ g z) : HasFiniteJumpEnergy J d := by
  refine hg.mono' ((pairMeasurable hm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z

/-- Integrability of $(u(x) - u(y))(v(x) - v(y))$ from finite jump energy of $u$ and $v$. -/
theorem HasFiniteJumpEnergy.integrable_mul_sub {J : Measure (E × E)} {u v : E → ℝ}
    (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v)
    (huv : AEStronglyMeasurable (fun z : E × E ↦ (u z.1 - u z.2) * (v z.1 - v z.2)) J) :
    Integrable (fun z : E × E ↦ (u z.1 - u z.2) * (v z.1 - v z.2)) J := by
  refine (Integrable.add hu hv).mono' huv (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  have hsq : (|u z.1 - u z.2| - |v z.1 - v z.2|) ^ 2 =
      (u z.1 - u z.2) ^ 2 - 2 * |u z.1 - u z.2| * |v z.1 - v z.2| + (v z.1 - v z.2) ^ 2 := by
    rw [sub_sq, sq_abs, sq_abs]
  nlinarith [sq_nonneg (|u z.1 - u z.2| - |v z.1 - v z.2|), hsq]

/-- Integrability of $(u(x) - u(y))(v(x) - v(y))$ for measurable observables of finite energy. -/
lemma HasFiniteJumpEnergy.integrable_mul_sub_of_measurable {J : Measure (E × E)} {u v : E → ℝ}
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    Integrable (fun z : E × E ↦ (u z.1 - u z.2) * (v z.1 - v z.2)) J :=
  hu.integrable_mul_sub hv
    ((pairMeasurable hu_meas).mul (pairMeasurable hv_meas)).aestronglyMeasurable

/-- Bridge $\mathrm{ofReal}(\mathcal{E}_J(u, u)) = \mathcal{E}_J^{\mathrm{ext}}(u)$ under
`HasFiniteJumpEnergy J u`. -/
theorem ofReal_jumpDirichletForm_self {J : Measure (E × E)} {u : E → ℝ}
    (hu : HasFiniteJumpEnergy J u) :
    ENNReal.ofReal (jumpDirichletForm J u u) = jumpExtEnergy J u := by
  rw [jumpDirichletForm_self_eq_integral_sq, ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ ↦ sq_nonneg _), jumpExtEnergy_apply,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- For measurable $u : E \to \mathbb{R}$, `HasFiniteJumpEnergy J u` iff `jumpExtEnergy J u < ⊤`. -/
theorem hasFiniteJumpEnergy_iff_jumpExtEnergy_lt_top {J : Measure (E × E)} {u : E → ℝ}
    (hu : Measurable u) : HasFiniteJumpEnergy J u ↔ jumpExtEnergy J u < ⊤ := by
  have hm : Measurable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) := (pairMeasurable hu).pow_const 2
  have hlt_iff : jumpExtEnergy J u < ⊤ ↔ ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) ∂J < ⊤ := by
    rw [jumpExtEnergy_apply, ENNReal.mul_lt_top_iff]
    refine ⟨?_, fun h ↦ Or.inl ⟨by norm_num, h⟩⟩
    rintro (⟨_, h⟩ | h | h)
    · exact h
    · norm_num at h
    · rw [h]; exact ENNReal.zero_lt_top
  rw [hasFiniteJumpEnergy_iff, Integrable, and_iff_right hm.aestronglyMeasurable, HasFiniteIntegral,
    show (fun a : E × E ↦ ‖(u a.1 - u a.2) ^ 2‖ₑ) = fun z ↦ ENNReal.ofReal ((u z.1 - u z.2) ^ 2)
      from funext fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _), hlt_iff]

/-- Finite jump energy is preserved under negation. -/
lemma HasFiniteJumpEnergy.neg {J : Measure (E × E)} {u : E → ℝ} (hu : HasFiniteJumpEnergy J u) :
    HasFiniteJumpEnergy J (-u) := by
  have hpt : (fun z : E × E ↦ ((-u) z.1 - (-u) z.2) ^ 2) = fun z ↦ (u z.1 - u z.2) ^ 2 := by
    ext z; simp; ring
  rwa [hasFiniteJumpEnergy_iff, hpt]

/-- Finite jump energy is preserved under scalar multiplication. -/
lemma HasFiniteJumpEnergy.const_mul {J : Measure (E × E)} {u : E → ℝ}
    (hu : HasFiniteJumpEnergy J u) (c : ℝ) : HasFiniteJumpEnergy J (fun x ↦ c * u x) := by
  have hpt : (fun z : E × E ↦ (c * u z.1 - c * u z.2) ^ 2) = fun z ↦ c ^ 2 * (u z.1 - u z.2) ^ 2 :=
    by ext z; ring
  rw [hasFiniteJumpEnergy_iff, hpt]; exact Integrable.const_mul hu (c ^ 2)

/-- Measurable functions of finite jump energy are closed under pointwise addition. -/
lemma HasFiniteJumpEnergy.add {J : Measure (E × E)} {u v : E → ℝ} (hu_meas : Measurable u)
    (hv_meas : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    HasFiniteJumpEnergy J (u + v) :=
  hasFiniteJumpEnergy_of_dom (hu_meas.add hv_meas)
    (Integrable.add (Integrable.const_mul hu 2) (Integrable.const_mul hv 2)) fun z ↦ by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg ((u z.1 - u z.2) - (v z.1 - v z.2))]

/-- Measurable functions of finite jump energy are closed under pointwise subtraction. -/
lemma HasFiniteJumpEnergy.sub {J : Measure (E × E)} {u v : E → ℝ} (hu_meas : Measurable u)
    (hv_meas : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    HasFiniteJumpEnergy J (u - v) := by rw [sub_eq_add_neg]; exact hu.add hu_meas hv_meas.neg hv.neg

/-- Left scalar homogeneity of the bilinear jump Dirichlet form. -/
lemma jumpDirichletForm_const_mul_left (J : Measure (E × E)) (c : ℝ) (u v : E → ℝ) :
    jumpDirichletForm J (fun x ↦ c * u x) v = c * jumpDirichletForm J u v := by
  have hpt : (fun z : E × E ↦ (c * u z.1 - c * u z.2) * (v z.1 - v z.2)) =
      fun z ↦ c * ((u z.1 - u z.2) * (v z.1 - v z.2)) := by ext z; ring
  rw [jumpDirichletForm_apply, hpt, integral_const_mul, jumpDirichletForm_apply]; ring

/-- Right scalar homogeneity of the bilinear jump Dirichlet form. -/
lemma jumpDirichletForm_const_mul_right (J : Measure (E × E)) (c : ℝ) (u v : E → ℝ) :
    jumpDirichletForm J u (fun x ↦ c * v x) = c * jumpDirichletForm J u v := by
  rw [jumpDirichletForm_comm, jumpDirichletForm_const_mul_left, jumpDirichletForm_comm]

/-- Left negation identity for the bilinear jump Dirichlet form. -/
lemma jumpDirichletForm_neg_left (J : Measure (E × E)) (u v : E → ℝ) :
    jumpDirichletForm J (-u) v = -jumpDirichletForm J u v := by
  simpa using jumpDirichletForm_const_mul_left J (-1) u v

/-- Right negation identity for the bilinear jump Dirichlet form. -/
lemma jumpDirichletForm_neg_right (J : Measure (E × E)) (u v : E → ℝ) :
    jumpDirichletForm J u (-v) = -jumpDirichletForm J u v := by
  simpa using jumpDirichletForm_const_mul_right J (-1) u v

/-- Left additivity of the bilinear jump Dirichlet form on measurable finite-energy functions. -/
lemma jumpDirichletForm_add_left {J : Measure (E × E)} {u₁ u₂ v : E → ℝ}
    (hu₁m : Measurable u₁) (hu₂m : Measurable u₂) (hvm : Measurable v)
    (hu₁ : HasFiniteJumpEnergy J u₁) (hu₂ : HasFiniteJumpEnergy J u₂)
    (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (u₁ + u₂) v = jumpDirichletForm J u₁ v + jumpDirichletForm J u₂ v := by
  have hi1 := hu₁.integrable_mul_sub_of_measurable hu₁m hvm hv
  have hi2 := hu₂.integrable_mul_sub_of_measurable hu₂m hvm hv
  have hpt : (fun z : E × E ↦ ((u₁ + u₂) z.1 - (u₁ + u₂) z.2) * (v z.1 - v z.2)) =
      fun z ↦ (u₁ z.1 - u₁ z.2) * (v z.1 - v z.2) + (u₂ z.1 - u₂ z.2) * (v z.1 - v z.2) := by
    ext z; simp [Pi.add_apply]; ring
  rw [jumpDirichletForm_apply, hpt, integral_add hi1 hi2, jumpDirichletForm_apply,
    jumpDirichletForm_apply]; ring

/-- Right additivity of the bilinear jump Dirichlet form on measurable finite-energy functions. -/
lemma jumpDirichletForm_add_right {J : Measure (E × E)} {u v₁ v₂ : E → ℝ}
    (hum : Measurable u) (hv₁m : Measurable v₁) (hv₂m : Measurable v₂)
    (hu : HasFiniteJumpEnergy J u) (hv₁ : HasFiniteJumpEnergy J v₁)
    (hv₂ : HasFiniteJumpEnergy J v₂) :
    jumpDirichletForm J u (v₁ + v₂) = jumpDirichletForm J u v₁ + jumpDirichletForm J u v₂ := by
  rw [jumpDirichletForm_comm, jumpDirichletForm_add_left hv₁m hv₂m hum hv₁ hv₂ hu,
    jumpDirichletForm_comm J v₁ u, jumpDirichletForm_comm J v₂ u]

/-- Left subtractivity of the bilinear jump Dirichlet form on measurable finite-energy functions. -/
lemma jumpDirichletForm_sub_left {J : Measure (E × E)} {u₁ u₂ v : E → ℝ}
    (hu₁m : Measurable u₁) (hu₂m : Measurable u₂) (hvm : Measurable v)
    (hu₁ : HasFiniteJumpEnergy J u₁) (hu₂ : HasFiniteJumpEnergy J u₂)
    (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (u₁ - u₂) v = jumpDirichletForm J u₁ v - jumpDirichletForm J u₂ v := by
  rw [sub_eq_add_neg, jumpDirichletForm_add_left hu₁m hu₂m.neg hvm hu₁ hu₂.neg hv,
    jumpDirichletForm_neg_left, sub_eq_add_neg]

/-- Right subtractivity of the jump Dirichlet form on measurable finite-energy functions. -/
lemma jumpDirichletForm_sub_right {J : Measure (E × E)} {u v₁ v₂ : E → ℝ}
    (hum : Measurable u) (hv₁m : Measurable v₁) (hv₂m : Measurable v₂)
    (hu : HasFiniteJumpEnergy J u) (hv₁ : HasFiniteJumpEnergy J v₁)
    (hv₂ : HasFiniteJumpEnergy J v₂) :
    jumpDirichletForm J u (v₁ - v₂) = jumpDirichletForm J u v₁ - jumpDirichletForm J u v₂ := by
  rw [sub_eq_add_neg, jumpDirichletForm_add_right hum hv₁m hv₂m.neg hu hv₁ hv₂.neg,
    jumpDirichletForm_neg_right, sub_eq_add_neg]

private lemma jumpDirichletForm_add_self {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (u + v) (u + v) =
      jumpDirichletForm J u u + 2 * jumpDirichletForm J u v + jumpDirichletForm J v v := by
  rw [jumpDirichletForm_add_left hum hvm (hum.add hvm) hu hv (hu.add hum hvm hv),
    jumpDirichletForm_add_right hum hum hvm hu hu hv,
    jumpDirichletForm_add_right hvm hum hvm hv hu hv, jumpDirichletForm_comm J v u]; ring

private lemma jumpDirichletForm_sub_self {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (u - v) (u - v) =
      jumpDirichletForm J u u - 2 * jumpDirichletForm J u v + jumpDirichletForm J v v := by
  rw [jumpDirichletForm_sub_left hum hvm (hum.sub hvm) hu hv (hu.sub hum hvm hv),
    jumpDirichletForm_sub_right hum hum hvm hu hu hv,
    jumpDirichletForm_sub_right hvm hum hvm hv hu hv, jumpDirichletForm_comm J v u]; ring

/-- Polarization identity for measurable observables of finite jump energy. -/
theorem jumpDirichletForm_polarization {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J u v = (1 / 4 : ℝ) *
      (jumpDirichletForm J (u + v) (u + v) - jumpDirichletForm J (u - v) (u - v)) := by
  rw [jumpDirichletForm_add_self hum hvm hu hv, jumpDirichletForm_sub_self hum hvm hu hv]; ring

/-- Parallelogram law for measurable observables of finite jump energy. -/
theorem jumpDirichletForm_parallelogram {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (u + v) (u + v) + jumpDirichletForm J (u - v) (u - v) =
      2 * jumpDirichletForm J u u + 2 * jumpDirichletForm J v v := by
  rw [jumpDirichletForm_add_self hum hvm hu hv, jumpDirichletForm_sub_self hum hvm hu hv]; ring

/-- Cauchy–Schwarz inequality for the jump Dirichlet form. -/
theorem sq_jumpDirichletForm_le {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J u v ^ 2 ≤ jumpDirichletForm J u u * jumpDirichletForm J v v := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq (pairMeasurable hum).aestronglyMeasurable).mpr hu)
    ((memLp_two_iff_integrable_sq (pairMeasurable hvm).aestronglyMeasurable).mpr hv)
  rw [jumpDirichletForm_apply, jumpDirichletForm_self_eq_integral_sq,
    jumpDirichletForm_self_eq_integral_sq]; nlinarith

/-- Reversible Markov kernel characterization: $\mu \otimes_s \kappa$ is symmetric iff $\kappa$ is
$\mu$-reversible. -/
theorem isSymmetricJumpMeasure_compProd_iff_isReversible
    (μ : Measure E) [SigmaFinite μ] (κ : Kernel E E) [IsMarkovKernel κ] :
    IsSymmetricJumpMeasure (μ.compProd κ) ↔ κ.IsReversible μ := by
  rw [isSymmetricJumpMeasure_iff]; refine ⟨fun hswap A B hA hB ↦ ?_, fun hrev ↦ ?_⟩
  · rw [← Measure.compProd_apply_prod hA hB, ← hswap, Measure.map_apply measurable_swap
      (hA.prod hB), preimage_swap_prod, Measure.compProd_apply_prod hB hA]
  · have hF : (μ ⊗ₘ κ).FiniteSpanningSetsIn
        (image2 (· ×ˢ ·) {s : Set E | MeasurableSet s} {t : Set E | MeasurableSet t}) := by
      refine ⟨fun n ↦ spanningSets μ n ×ˢ spanningSets μ n,
        fun n ↦ ⟨spanningSets μ n, measurableSet_spanningSets μ n, spanningSets μ n,
          measurableSet_spanningSets μ n, rfl⟩, fun n ↦ ?_, ?_⟩
      · rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n)
          (measurableSet_spanningSets μ n)]
        exact (lintegral_mono fun _ ↦ prob_le_one).trans_lt
          (by simpa using measure_spanningSets_lt_top μ n)
      · ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_univ, iff_true]
        obtain ⟨i, hi⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : x ∈ _)
        obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : y ∈ _)
        exact ⟨max i j, monotone_spanningSets μ (le_max_left i j) hi,
          monotone_spanningSets μ (le_max_right i j) hj⟩
    refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
      Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA, hrev hA hB]

/-- Every bounded measurable observable has finite jump energy against $\mu \otimes_s \kappa$. -/
theorem hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    {u : E → ℝ} (hu : IsBoundedMeasurable u) : HasFiniteJumpEnergy (μ.compProd κ) u :=
  HasFiniteJumpEnergy.of_isBoundedMeasurable hu

/-- For finite $\mu$ and Markov kernel $\kappa$, $\mathcal{E}_{\mu \otimes_s \kappa}(u, v) =
\int_E \Gamma_\kappa(u, v)(x)\,\mu(\mathrm{d}x)$ on bounded measurable observables. -/
theorem jumpDirichletForm_compProd_eq_integral_carreDuChamp
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    {u v : E → ℝ} (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    jumpDirichletForm (μ.compProd κ) u v = ∫ x, markovCarreDuChamp κ u v x ∂μ := by
  have hint := (hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable μ κ
    hu).integrable_mul_sub_of_measurable hu.measurable hv.measurable
    (hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable μ κ hv)
  rw [jumpDirichletForm_apply, Measure.integral_compProd hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have h2 := two_mul_markovCarreDuChamp_eq_integral κ (x := x)
    hu.integrable_finite hv.integrable_finite (hu.mul hv).integrable_finite
  rw [integral_congr_ae (ae_of_all _ fun y ↦ show (u x - u y) * (v x - v y) =
    (u y - u x) * (v y - v x) by ring), ← h2]; ring

/-- Green's identity with `markovStepOp` for a $\mu$-reversible Markov kernel $\kappa$. -/
theorem jumpDirichletForm_compProd_eq_integral_sub_stepOp
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {u v : E → ℝ}
    (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    jumpDirichletForm (μ.compProd κ) u v = ∫ x, u x * (v x - markovStepOp κ v x) ∂μ := by
  have hsymm := (isSymmetricJumpMeasure_compProd_iff_isReversible μ κ).mpr hrev
  obtain ⟨Mu, hMu⟩ := hu.exists_abs_le; obtain ⟨Mv, hMv⟩ := hv.exists_abs_le
  have hint1 : Integrable (fun z : E × E ↦ u z.1 * (v z.1 - v z.2)) (μ.compProd κ) := by
    refine IsBoundedMeasurable.integrable_finite ⟨(hu.measurable.comp measurable_fst).mul
      (pairMeasurable hv.measurable), max Mu 0 * (2 * max Mv 0), fun z ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hMu z.1).trans (le_max_left _ _)) ((abs_sub _ _).trans
      (by linarith [(hMv z.1).trans (le_max_left Mv 0), (hMv z.2).trans (le_max_left Mv 0)]))
      (abs_nonneg _) (le_max_right _ _)
  have hsw_fn : (fun z : E × E ↦ u (Prod.swap z).1 * (v (Prod.swap z).1 - v (Prod.swap z).2)) =
      fun z ↦ -(u z.2 * (v z.1 - v z.2)) := by ext ⟨x, y⟩; simp [Prod.swap]; ring
  have hint2 : Integrable (fun z : E × E ↦ u z.2 * (v z.1 - v z.2)) (μ.compProd κ) := by
    have hpt2 : (fun z : E × E ↦ u z.2 * (v z.1 - v z.2)) =
        fun z ↦ -(u (Prod.swap z).1 * (v (Prod.swap z).1 - v (Prod.swap z).2)) := by
      ext ⟨x, y⟩; simp [Prod.swap]; ring
    rw [hpt2]; exact (hsymm.integrable_swap hint1).neg
  have hsw := hsymm.integral_swap (fun z ↦ u z.1 * (v z.1 - v z.2))
  rw [hsw_fn, integral_neg] at hsw
  have hpt : (fun z : E × E ↦ (u z.1 - u z.2) * (v z.1 - v z.2)) =
      fun z ↦ u z.1 * (v z.1 - v z.2) - u z.2 * (v z.1 - v z.2) := by ext z; ring
  rw [jumpDirichletForm_apply, hpt, integral_sub hint1 hint2,
    show (1 / 2 : ℝ) * (∫ z, u z.1 * (v z.1 - v z.2) ∂(μ.compProd κ) -
      ∫ z, u z.2 * (v z.1 - v z.2) ∂(μ.compProd κ)) =
      ∫ z, u z.1 * (v z.1 - v z.2) ∂(μ.compProd κ) by linarith,
    Measure.integral_compProd hint1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [integral_const_mul, integral_sub (integrable_const (v x)) hv.integrable_finite,
    integral_const, probReal_univ, one_smul, markovStepOp_apply]

/-- Green's identity with `markovDiffGenerator` for a $\mu$-reversible Markov kernel $\kappa$. -/
theorem jumpDirichletForm_compProd_eq_neg_integral_diffGenerator
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {u v : E → ℝ}
    (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    jumpDirichletForm (μ.compProd κ) u v = - ∫ x, u x * markovDiffGenerator κ v x ∂μ := by
  rw [jumpDirichletForm_compProd_eq_integral_sub_stepOp μ κ hrev hu hv, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [markovDiffGenerator_apply]; ring

private lemma sq_lipschitz_one_sub_le {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (a b : ℝ) :
    (φ a - φ b) ^ 2 ≤ (a - b) ^ 2 := by
  have hdist := hφ.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hdist
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist 2

/-- Extended Beurling–Deny contraction $\mathcal{E}_J^{\mathrm{ext}}(\varphi \circ u) \le
\mathcal{E}_J^{\mathrm{ext}}(u)$ for $1$-Lipschitz $\varphi$. -/
theorem jumpExtEnergy_comp_le (J : Measure (E × E)) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    (u : E → ℝ) : jumpExtEnergy J (φ ∘ u) ≤ jumpExtEnergy J u := by
  rw [jumpExtEnergy_apply, jumpExtEnergy_apply]
  refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
  exact ENNReal.ofReal_le_ofReal (sq_lipschitz_one_sub_le hφ (u z.1) (u z.2))

/-- Composing a measurable observable of finite jump energy with a $K$-Lipschitz map preserves
finite jump energy. -/
theorem HasFiniteJumpEnergy.comp_lipschitz {J : Measure (E × E)} {u : E → ℝ} (hum : Measurable u)
    (hu : HasFiniteJumpEnergy J u) {K : NNReal} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    HasFiniteJumpEnergy J (φ ∘ u) := by
  refine hasFiniteJumpEnergy_of_dom (hφ.continuous.measurable.comp hum)
    (Integrable.const_mul hu ((K : ℝ) ^ 2)) fun z ↦ ?_
  have hdist := hφ.dist_le_mul (u z.1) (u z.2); rw [Real.dist_eq, Real.dist_eq] at hdist
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2
  rwa [sq_abs, mul_pow, sq_abs] at hsq

/-- Real Beurling–Deny contraction $\mathcal{E}_J(\varphi \circ u, \varphi \circ u) \le
\mathcal{E}_J(u, u)$ for $1$-Lipschitz $\varphi$. -/
theorem jumpDirichletForm_comp_le {J : Measure (E × E)} {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    {u : E → ℝ} (hum : Measurable u) (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (φ ∘ u) (φ ∘ u) ≤ jumpDirichletForm J u u := by
  rw [jumpDirichletForm_self_eq_integral_sq, jumpDirichletForm_self_eq_integral_sq]
  exact mul_le_mul_of_nonneg_left (integral_mono (hu.comp_lipschitz hum hφ) hu fun z ↦
    sq_lipschitz_one_sub_le hφ (u z.1) (u z.2)) (by positivity)

/-- Normal contractions reduce the real quadratic jump Dirichlet form. -/
theorem IsNormalContraction.jumpDirichletForm_comp_le {J : Measure (E × E)} {φ : ℝ → ℝ}
    (hφ : IsNormalContraction φ) {u : E → ℝ} (hum : Measurable u) (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (φ ∘ u) (φ ∘ u) ≤ jumpDirichletForm J u u :=
  ProbabilityTheory.jumpDirichletForm_comp_le hφ.2 hum hu

/-- Absolute-value jump energy contraction $\mathcal{E}_J(|u|, |u|) \le \mathcal{E}_J(u, u)$. -/
theorem jumpDirichletForm_abs_le {J : Measure (E × E)} {u : E → ℝ} (hum : Measurable u)
    (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (fun x ↦ |u x|) (fun x ↦ |u x|) ≤ jumpDirichletForm J u u :=
  isNormalContraction_abs.jumpDirichletForm_comp_le hum hu

/-- Positive-part jump energy contraction $\mathcal{E}_J(u^+, u^+) \le \mathcal{E}_J(u, u)$. -/
theorem jumpDirichletForm_posPart_le {J : Measure (E × E)} {u : E → ℝ} (hum : Measurable u)
    (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (fun x ↦ max (u x) 0) (fun x ↦ max (u x) 0) ≤ jumpDirichletForm J u u :=
  isNormalContraction_posPart.jumpDirichletForm_comp_le hum hu

/-- Negative-part jump energy contraction $\mathcal{E}_J(u^-, u^-) \le \mathcal{E}_J(u, u)$. -/
theorem jumpDirichletForm_negPart_le {J : Measure (E × E)} {u : E → ℝ} (hum : Measurable u)
    (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (fun x ↦ max (-u x) 0) (fun x ↦ max (-u x) 0) ≤ jumpDirichletForm J u u :=
  isNormalContraction_negPart.jumpDirichletForm_comp_le hum hu

/-- Unit-clamping jump energy contraction. -/
theorem jumpDirichletForm_unitClamp_le {J : Measure (E × E)} {u : E → ℝ} (hum : Measurable u)
    (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤
      jumpDirichletForm J u u :=
  isNormalContraction_unitClamp.jumpDirichletForm_comp_le hum hu

/-- Nonpositivity $\mathcal{E}_J(u^+, u^-) \le 0$ for any $u : E \to \mathbb{R}$. -/
theorem jumpDirichletForm_posPart_negPart_nonpos (J : Measure (E × E)) (u : E → ℝ) :
    jumpDirichletForm J (fun x ↦ max (u x) 0) (fun x ↦ max (-u x) 0) ≤ 0 := by
  rw [jumpDirichletForm_apply]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have horth : ∀ r : ℝ, max r 0 * max (-r) 0 = 0 := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right (neg_nonpos.mpr hr), mul_zero]
    · rw [max_eq_right hr, zero_mul]
  let g : E × E → ℝ := fun z ↦
    -((max (u z.1) 0 - max (u z.2) 0) * (max (-u z.1) 0 - max (-u z.2) 0))
  have hg : 0 ≤ g := fun z ↦ by
    dsimp [g]; have h1 := horth (u z.1); have h2 := horth (u z.2)
    have h3 : 0 ≤ max (u z.1) 0 * max (-u z.2) 0 + max (u z.2) 0 * max (-u z.1) 0 := by positivity
    linarith [show -((max (u z.1) 0 - max (u z.2) 0) * (max (-u z.1) 0 - max (-u z.2) 0)) =
      (max (u z.1) 0 * max (-u z.2) 0 + max (u z.2) 0 * max (-u z.1) 0) -
        (max (u z.1) 0 * max (-u z.1) 0 + max (u z.2) 0 * max (-u z.2) 0) by ring]
  have hnn : 0 ≤ ∫ z, g z ∂J := integral_nonneg hg
  dsimp [g] at hnn; rw [integral_neg] at hnn; linarith

private lemma sq_max_sub_add_sq_min_sub_le (a₁ a₂ b₁ b₂ : ℝ) :
    (max a₁ b₁ - max a₂ b₂) ^ 2 + (min a₁ b₁ - min a₂ b₂) ^ 2 ≤
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rcases le_total a₁ b₁ with h₁ | h₁ <;> rcases le_total a₂ b₂ with h₂ | h₂ <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h₁, h₂] <;> nlinarith

/-- Measurable functions of finite jump energy are closed under pointwise supremum. -/
lemma HasFiniteJumpEnergy.sup {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    HasFiniteJumpEnergy J (fun x ↦ max (u x) (v x)) :=
  hasFiniteJumpEnergy_of_dom (hum.max hvm) (Integrable.add hu hv) fun z ↦ by
    dsimp; linarith [sq_max_sub_add_sq_min_sub_le (u z.1) (u z.2) (v z.1) (v z.2),
      sq_nonneg (min (u z.1) (v z.1) - min (u z.2) (v z.2))]

/-- Measurable functions of finite jump energy are closed under pointwise infimum. -/
lemma HasFiniteJumpEnergy.inf {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    HasFiniteJumpEnergy J (fun x ↦ min (u x) (v x)) :=
  hasFiniteJumpEnergy_of_dom (hum.min hvm) (Integrable.add hu hv) fun z ↦ by
    dsimp; linarith [sq_max_sub_add_sq_min_sub_le (u z.1) (u z.2) (v z.1) (v z.2),
      sq_nonneg (max (u z.1) (v z.1) - max (u z.2) (v z.2))]

/-- Submodular lattice inequality $\mathcal{E}_J(\max(u, v), \max(u, v)) +
\mathcal{E}_J(\min(u, v), \min(u, v)) \le \mathcal{E}_J(u, u) + \mathcal{E}_J(v, v)$. -/
theorem jumpDirichletForm_max_add_min_le {J : Measure (E × E)} {u v : E → ℝ} (hum : Measurable u)
    (hvm : Measurable v) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    jumpDirichletForm J (fun x ↦ max (u x) (v x)) (fun x ↦ max (u x) (v x)) +
      jumpDirichletForm J (fun x ↦ min (u x) (v x)) (fun x ↦ min (u x) (v x)) ≤
      jumpDirichletForm J u u + jumpDirichletForm J v v := by
  have hmax := hu.sup hum hvm hv; have hmin := hu.inf hum hvm hv
  simp_rw [jumpDirichletForm_self_eq_integral_sq, ← mul_add, ← integral_add hmax hmin,
    ← integral_add hu hv]
  exact mul_le_mul_of_nonneg_left (integral_mono (Integrable.add hmax hmin) (Integrable.add hu hv)
    fun z ↦ sq_max_sub_add_sq_min_sub_le (u z.1) (u z.2) (v z.1) (v z.2)) (by positivity)

private lemma mul_sub_mul_sq_le {a₁ a₂ b₁ b₂ Ma Mb : ℝ} (ha : |a₁| ≤ Ma) (hb : |b₂| ≤ Mb) :
    (a₁ * b₁ - a₂ * b₂) ^ 2 ≤
      Ma ^ 2 * (b₁ - b₂) ^ 2 + 2 * Ma * Mb * (|a₁ - a₂| * |b₁ - b₂|) + Mb ^ 2 * (a₁ - a₂) ^ 2 := by
  have hinc : |a₁ * b₁ - a₂ * b₂| ≤ Ma * |b₁ - b₂| + Mb * |a₁ - a₂| := by
    calc |a₁ * b₁ - a₂ * b₂| = |a₁ * (b₁ - b₂) + b₂ * (a₁ - a₂)| := by ring_nf
      _ ≤ |a₁ * (b₁ - b₂)| + |b₂ * (a₁ - a₂)| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |b₂| * |a₁ - a₂| := by rw [abs_mul, abs_mul]
      _ ≤ Ma * |b₁ - b₂| + Mb * |a₁ - a₂| := add_le_add
          (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hinc 2
  rw [sq_abs, add_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  linarith

/-- Bounded observables of finite jump energy are closed under pointwise multiplication. -/
theorem HasFiniteJumpEnergy.mul_of_bounded {J : Measure (E × E)} {u v : E → ℝ} {Mu Mv : ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hMu : ∀ x, |u x| ≤ Mu) (hMv : ∀ x, |v x| ≤ Mv)
    (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    HasFiniteJumpEnergy J (u * v) :=
  hasFiniteJumpEnergy_of_dom (hum.mul hvm)
    (Integrable.add (Integrable.const_mul hv (2 * max Mu 0 ^ 2))
      (Integrable.const_mul hu (2 * max Mv 0 ^ 2))) fun z ↦ by
    simp only [Pi.mul_apply, Pi.add_apply]
    have hpt := mul_sub_mul_sq_le ((hMu z.1).trans (le_max_left Mu 0))
      ((hMv z.2).trans (le_max_left Mv 0)) (b₁ := v z.1) (a₂ := u z.2)
    have hexp : 0 ≤ (max Mu 0 * |v z.1 - v z.2| - max Mv 0 * |u z.1 - u z.2|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hexp
    linarith

/-- Submultiplicative seminorm bound $\sqrt{\mathcal{E}_J(u v, u v)} \le
M_u \sqrt{\mathcal{E}_J(v, v)} + M_v \sqrt{\mathcal{E}_J(u, u)}$. -/
theorem sqrt_jumpDirichletForm_mul_le {J : Measure (E × E)} {u v : E → ℝ} {Mu Mv : ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hMu : ∀ x, |u x| ≤ Mu) (hMv : ∀ x, |v x| ≤ Mv)
    (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v) :
    Real.sqrt (jumpDirichletForm J (u * v) (u * v)) ≤
      Mu * Real.sqrt (jumpDirichletForm J v v) + Mv * Real.sqrt (jumpDirichletForm J u u) := by
  by_cases hE : Nonempty E
  · obtain ⟨x₀⟩ := hE
    have hMu0 : 0 ≤ Mu := (abs_nonneg (u x₀)).trans (hMu x₀)
    have hMv0 : 0 ≤ Mv := (abs_nonneg (v x₀)).trans (hMv x₀)
    have huv := hu.mul_of_bounded hum hvm hMu hMv hv
    let du : E × E → ℝ := fun z ↦ |u z.1 - u z.2|; let dv : E × E → ℝ := fun z ↦ |v z.1 - v z.2|
    have hdu2 : Integrable (fun z ↦ du z ^ 2) J := by
      simpa only [du, sq_abs, hasFiniteJumpEnergy_iff] using hu
    have hdv2 : Integrable (fun z ↦ dv z ^ 2) J := by
      simpa only [dv, sq_abs, hasFiniteJumpEnergy_iff] using hv
    have habs_int : Integrable (fun z ↦ du z * dv z) J := by
      refine (hdu2.add hdv2).mono' (((continuous_abs.measurable.comp (pairMeasurable hum)).mul
        (continuous_abs.measurable.comp (pairMeasurable hvm))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply]
      nlinarith [sq_nonneg (du z - dv z)]
    let B : ℝ := (1 / 2 : ℝ) * ∫ z, du z * dv z ∂J
    have hB_le : B ≤ Real.sqrt (jumpDirichletForm J u u) * Real.sqrt (jumpDirichletForm J v v) := by
      have hB0 : 0 ≤ B := mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (f := du) (g := dv)
        ((memLp_two_iff_integrable_sq
          (continuous_abs.measurable.comp (pairMeasurable hum)).aestronglyMeasurable).mpr hdu2)
        ((memLp_two_iff_integrable_sq
          (continuous_abs.measurable.comp (pairMeasurable hvm)).aestronglyMeasurable).mpr hdv2)
      simp only [du, dv, sq_abs] at hcs
      have hB2 : B ^ 2 ≤ jumpDirichletForm J u u * jumpDirichletForm J v v := by
        rw [jumpDirichletForm_self_eq_integral_sq J u, jumpDirichletForm_self_eq_integral_sq J v]
        dsimp [B]; nlinarith
      exact (Real.sqrt_sq hB0).symm.trans_le ((Real.sqrt_le_sqrt hB2).trans_eq
        (Real.sqrt_mul (jumpDirichletForm_self_nonneg J u) _))
    have hi_d1 : Integrable
        (fun z ↦ Mu ^ 2 * (v z.1 - v z.2) ^ 2 + 2 * Mu * Mv * (du z * dv z)) J :=
      Integrable.add (Integrable.const_mul hv (Mu ^ 2))
        (Integrable.const_mul habs_int (2 * Mu * Mv))
    have hdom_int : Integrable (fun z ↦
        (Mu ^ 2 * (v z.1 - v z.2) ^ 2 + 2 * Mu * Mv * (du z * dv z)) +
          Mv ^ 2 * (u z.1 - u z.2) ^ 2) J := Integrable.add hi_d1 (Integrable.const_mul hu (Mv ^ 2))
    have hm := mul_le_mul_of_nonneg_left (integral_mono huv hdom_int
      fun z ↦ mul_sub_mul_sq_le (hMu z.1) (hMv z.2)) (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [integral_add hi_d1 (Integrable.const_mul hu (Mv ^ 2)), integral_add
      (Integrable.const_mul hv (Mu ^ 2)) (Integrable.const_mul habs_int (2 * Mu * Mv)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
    have hint_le : jumpDirichletForm J (u * v) (u * v) ≤
        (Mu * Real.sqrt (jumpDirichletForm J v v) +
          Mv * Real.sqrt (jumpDirichletForm J u u)) ^ 2 := by
      have hle1 : jumpDirichletForm J (u * v) (u * v) ≤
          Mu ^ 2 * jumpDirichletForm J v v + 2 * Mu * Mv * B +
            Mv ^ 2 * jumpDirichletForm J u u := by
        rw [jumpDirichletForm_self_eq_integral_sq J (u * v),
          jumpDirichletForm_self_eq_integral_sq J v, jumpDirichletForm_self_eq_integral_sq J u]
        dsimp [B] at hm ⊢; linarith
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (jumpDirichletForm_self_nonneg J v),
        Real.sq_sqrt (jumpDirichletForm_self_nonneg J u)]
      nlinarith [mul_nonneg hMu0 hMv0]
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (by positivity))
  · have hEmpty : IsEmpty (E × E) := ⟨fun z ↦ hE ⟨z.1⟩⟩
    have hz : ∀ f : E → ℝ, jumpDirichletForm J f f = 0 := fun f ↦ by
      rw [jumpDirichletForm_apply, integral_eq_zero_of_ae (ae_of_all _ fun z ↦ hEmpty.elim z),
        mul_zero]
    rw [hz, hz, hz, Real.sqrt_zero, mul_zero, mul_zero, add_zero]

/-- Integrability of $(u(x) + u(y))(v(x) - v(y))(w(x) - w(y))$. -/
theorem integrable_leibniz_sum_mul {J : Measure (E × E)} {u v w : E → ℝ} {Mu : ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hwm : Measurable w) (hMu : ∀ x, |u x| ≤ Mu)
    (hv : HasFiniteJumpEnergy J v) (hw : HasFiniteJumpEnergy J w) :
    Integrable (fun z : E × E ↦ (u z.1 + u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2)) J := by
  have hm : Measurable (fun z : E × E ↦ (u z.1 + u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2)) :=
    (((hum.comp measurable_fst).add (hum.comp measurable_snd)).mul (pairMeasurable hvm)).mul
      (pairMeasurable hwm)
  refine ((hv.integrable_mul_sub_of_measurable hvm hwm hw).norm.const_mul (2 * max Mu 0)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (by linarith [(hMu z.1).trans (le_max_left Mu 0), (hMu z.2).trans (le_max_left Mu 0)]))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- General nonlocal Leibniz product identity. -/
theorem jumpDirichletForm_leibniz {J : Measure (E × E)} {u v w : E → ℝ}
    (hu_bm : IsBoundedMeasurable u) (hv_bm : IsBoundedMeasurable v)
    (hw_bm : IsBoundedMeasurable w) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v)
    (hw : HasFiniteJumpEnergy J w) :
    jumpDirichletForm J (u * v) w + jumpDirichletForm J (u * w) v -
      jumpDirichletForm J u (v * w) =
      (1 / 2 : ℝ) * ∫ z, (u z.1 + u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2) ∂J := by
  obtain ⟨Mu, hMu⟩ := hu_bm.exists_abs_le; obtain ⟨Mv, hMv⟩ := hv_bm.exists_abs_le
  obtain ⟨Mw, hMw⟩ := hw_bm.exists_abs_le
  have hi1 := (hu.mul_of_bounded hu_bm.measurable hv_bm.measurable hMu hMv hv
    ).integrable_mul_sub_of_measurable (hu_bm.measurable.mul hv_bm.measurable) hw_bm.measurable hw
  have hi2 := (hu.mul_of_bounded hu_bm.measurable hw_bm.measurable hMu hMw hw
    ).integrable_mul_sub_of_measurable (hu_bm.measurable.mul hw_bm.measurable) hv_bm.measurable hv
  have hi3 := hu.integrable_mul_sub_of_measurable hu_bm.measurable
    (hv_bm.measurable.mul hw_bm.measurable)
    (hv.mul_of_bounded hv_bm.measurable hw_bm.measurable hMv hMw hw)
  have hpt : (fun z : E × E ↦ (u z.1 + u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2)) =
      fun z ↦ (((u * v) z.1 - (u * v) z.2) * (w z.1 - w z.2) +
        ((u * w) z.1 - (u * w) z.2) * (v z.1 - v z.2)) -
        (u z.1 - u z.2) * ((v * w) z.1 - (v * w) z.2) := by ext z; simp [Pi.mul_apply]; ring
  have hi12 : Integrable (fun z : E × E ↦ ((u * v) z.1 - (u * v) z.2) * (w z.1 - w z.2) +
    ((u * w) z.1 - (u * w) z.2) * (v z.1 - v z.2)) J := Integrable.add hi1 hi2
  rw [hpt, integral_sub hi12 hi3, integral_add hi1 hi2,
    jumpDirichletForm_apply, jumpDirichletForm_apply, jumpDirichletForm_apply]; ring

/-- Integrability of $u(x)(v(x) - v(y))(w(x) - w(y))$. -/
theorem integrable_leibniz_left_mul {J : Measure (E × E)} {u v w : E → ℝ} {Mu : ℝ}
    (hum : Measurable u) (hvm : Measurable v) (hwm : Measurable w) (hMu : ∀ x, |u x| ≤ Mu)
    (hv : HasFiniteJumpEnergy J v) (hw : HasFiniteJumpEnergy J w) :
    Integrable (fun z : E × E ↦ u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2)) J := by
  have hm : Measurable (fun z : E × E ↦ u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2)) :=
    ((hum.comp measurable_fst).mul (pairMeasurable hvm)).mul (pairMeasurable hwm)
  refine ((hv.integrable_mul_sub_of_measurable hvm hwm hw).norm.const_mul (max Mu 0)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hMu z.1).trans (le_max_left _ _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Symmetric-jump nonlocal Leibniz product identity. -/
theorem jumpDirichletForm_leibniz_symm {J : Measure (E × E)} (hJ : IsSymmetricJumpMeasure J)
    {u v w : E → ℝ} (hu_bm : IsBoundedMeasurable u) (hv_bm : IsBoundedMeasurable v)
    (hw_bm : IsBoundedMeasurable w) (hu : HasFiniteJumpEnergy J u) (hv : HasFiniteJumpEnergy J v)
    (hw : HasFiniteJumpEnergy J w) :
    jumpDirichletForm J (u * v) w + jumpDirichletForm J (u * w) v -
      jumpDirichletForm J u (v * w) =
      (∫ z, u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2) ∂J) -
        (1 / 2 : ℝ) * ∫ z, (u z.1 - u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2) ∂J := by
  obtain ⟨Mu, hMu⟩ := hu_bm.exists_abs_le
  have hi_left := integrable_leibniz_left_mul hu_bm.measurable hv_bm.measurable hw_bm.measurable
    hMu hv hw
  have hsw_fn : (fun z : E × E ↦ u (Prod.swap z).1 * (v (Prod.swap z).1 - v (Prod.swap z).2) *
      (w (Prod.swap z).1 - w (Prod.swap z).2)) =
      fun z ↦ u z.2 * (v z.1 - v z.2) * (w z.1 - w z.2) := by ext ⟨x, y⟩; simp [Prod.swap]; ring
  have hi_right : Integrable (fun z : E × E ↦ u z.2 * (v z.1 - v z.2) * (w z.1 - w z.2)) J := by
    rw [← hsw_fn]; exact hJ.integrable_swap hi_left
  have hsw_eq : (∫ z, u z.2 * (v z.1 - v z.2) * (w z.1 - w z.2) ∂J) =
      ∫ z, u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2) ∂J := by
    have hsw := hJ.integral_swap (fun z ↦ u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2))
    rwa [hsw_fn] at hsw
  have hsum : (fun z : E × E ↦ (u z.1 + u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2)) =
      fun z ↦ u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2) +
        u z.2 * (v z.1 - v z.2) * (w z.1 - w z.2) := by ext z; ring
  have hdiff : (fun z : E × E ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * (w z.1 - w z.2)) =
      fun z ↦ u z.1 * (v z.1 - v z.2) * (w z.1 - w z.2) -
        u z.2 * (v z.1 - v z.2) * (w z.1 - w z.2) := by ext z; ring
  rw [jumpDirichletForm_leibniz hu_bm hv_bm hw_bm hu hv hw, hsum, hdiff,
    integral_add hi_left hi_right, integral_sub hi_left hi_right, hsw_eq]; ring

/-- Sharp Stroock–Lévy scalar power inequality for $p \ge 2$ and $a, b \ge 0$. -/
theorem sq_rpow_half_sub_le {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (p / 2) - b ^ (p / 2)) ^ 2 ≤
      p ^ 2 / (4 * (p - 1)) * ((a - b) * (a ^ (p - 1) - b ^ (p - 1))) := by
  have aux : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x →
      (x ^ (p / 2) - y ^ (p / 2)) ^ 2 ≤
        p ^ 2 / (4 * (p - 1)) * ((x - y) * (x ^ (p - 1) - y ^ (p - 1))) := by
    intro x y hy hyx
    rcases eq_or_lt_of_le hyx with rfl | hlt; · simp
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have hx_nn : 0 ≤ x := hlt.le; have hp1 : 0 < p - 1 := by linarith
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero, sub_zero,
        ← Real.rpow_natCast, ← Real.rpow_mul hx_nn, show p / 2 * (2 : ℕ) = p by push_cast; ring,
        ← Real.rpow_one_add' hx_nn (by linarith), show 1 + (p - 1) = p by ring]
      have hcoeff : 1 ≤ p ^ 2 / (4 * (p - 1)) := by
        rw [one_le_div (by positivity)]; nlinarith [sq_nonneg (p - 2)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx_nn p)
    · have hp1 : 0 < p - 1 := by linarith
      have hI1_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (p / 2 - 1)) volume y x :=
        (ContinuousOn.rpow_const (f := fun t : ℝ ↦ t) continuousOn_id fun t ht ↦ by
          rw [uIcc_of_le hlt.le] at ht; exact Or.inl (by linarith [ht.1])).intervalIntegrable
      have hI2_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 2)) volume y x :=
        (ContinuousOn.rpow_const (f := fun t : ℝ ↦ t) continuousOn_id fun t ht ↦ by
          rw [uIcc_of_le hlt.le] at ht; exact Or.inl (by linarith [ht.1])).intervalIntegrable
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ (p / 2))
        (fun t ht ↦ by
          rw [uIcc_of_le hlt.le] at ht
          exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
        (hI1_int.const_mul (p / 2))
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ (p - 1))
        (fun t ht ↦ by
          rw [uIcc_of_le hlt.le] at ht
          have hd0 := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl (by linarith [ht.1]))
          rwa [show p - 1 - 1 = p - 2 by ring] at hd0)
        (hI2_int.const_mul (p - 1))
      let ν : Measure ℝ := volume.restrict (Set.Ioc y x)
      have hI1_sq : (fun t : ℝ ↦ (t ^ (p / 2 - 1)) ^ 2) =ᵐ[ν] fun t ↦ t ^ (p - 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ht.1])]; congr 1; push_cast; ring
      have hcs : (∫ t in y..x, t ^ (p / 2 - 1)) ^ 2 ≤ (x - y) * ∫ t in y..x, t ^ (p - 2) := by
        simp_rw [intervalIntegral.integral_of_le hlt.le]
        have h2 : Integrable (fun t : ℝ ↦ (t ^ (p / 2 - 1)) ^ 2) ν :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp hI2_int).congr hI1_sq.symm
        have hi : Integrable (fun t : ℝ ↦ t ^ (p / 2 - 1)) ν :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp hI1_int
        have hmul := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          ((memLp_two_iff_integrable_sq (aestronglyMeasurable_const (b := (1 : ℝ)))).mpr
            (integrable_const _))
          ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr h2)
        simp only [ν, one_pow, one_mul, integral_const, Measure.real_def,
          Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr
            hlt.le), smul_eq_mul, mul_one, integral_congr_ae hI1_sq] at hmul
        exact hmul
      rw [intervalIntegral.integral_const_mul] at hftc1 hftc2
      rw [← hftc1, ← hftc2, show (p / 2 * ∫ t in y..x, t ^ (p / 2 - 1)) ^ 2 =
        p ^ 2 / 4 * (∫ t in y..x, t ^ (p / 2 - 1)) ^ 2 by ring,
        show p ^ 2 / (4 * (p - 1)) * ((x - y) * ((p - 1) * ∫ t in y..x, t ^ (p - 2))) =
          p ^ 2 / 4 * ((x - y) * ∫ t in y..x, t ^ (p - 2)) by field_simp [hp1.ne']]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
  rcases le_total b a with hba | hab
  · exact aux hb hba
  · calc (a ^ (p / 2) - b ^ (p / 2)) ^ 2 = (b ^ (p / 2) - a ^ (p / 2)) ^ 2 := by ring
      _ ≤ p ^ 2 / (4 * (p - 1)) * ((b - a) * (b ^ (p - 1) - a ^ (p - 1))) := aux ha hab
      _ = p ^ 2 / (4 * (p - 1)) * ((a - b) * (a ^ (p - 1) - b ^ (p - 1))) := by ring

/-- Sharpness of `sq_rpow_half_sub_le` at $p = 2$. -/
theorem sq_rpow_half_sub_eq_at_two (a b : ℝ) :
    (a ^ ((2 : ℝ) / 2) - b ^ ((2 : ℝ) / 2)) ^ 2 =
      (2 : ℝ) ^ 2 / (4 * ((2 : ℝ) - 1)) *
        ((a - b) * (a ^ ((2 : ℝ) - 1) - b ^ ((2 : ℝ) - 1))) := by
  rw [show (2 : ℝ) / 2 = 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_one]; ring

/-- Finite jump energy of $u^{p/2}$ from $J$-integrability of
$(u(x) - u(y))(u(x)^{p - 1} - u(y)^{p - 1})$. -/
theorem hasFiniteJumpEnergy_rpow_half {J : Measure (E × E)} {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hum : Measurable (fun x ↦ u x ^ (p / 2)))
    (hint : Integrable (fun z : E × E ↦ (u z.1 - u z.2) * (u z.1 ^ (p - 1) - u z.2 ^ (p - 1))) J) :
    HasFiniteJumpEnergy J (fun x ↦ u x ^ (p / 2)) :=
  hasFiniteJumpEnergy_of_dom hum (Integrable.const_mul hint (p ^ 2 / (4 * (p - 1)))) fun z ↦
    sq_rpow_half_sub_le hp (hu_nn z.1) (hu_nn z.2)

/-- Stroock–Lévy Dirichlet power inequality for $p \ge 2$ and $u \ge 0$. -/
theorem jumpDirichletForm_rpow_half_le {J : Measure (E × E)} {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hum : Measurable (fun x ↦ u x ^ (p / 2)))
    (hint : Integrable (fun z : E × E ↦ (u z.1 - u z.2) * (u z.1 ^ (p - 1) - u z.2 ^ (p - 1))) J) :
    jumpDirichletForm J (fun x ↦ u x ^ (p / 2)) (fun x ↦ u x ^ (p / 2)) ≤
      p ^ 2 / (4 * (p - 1)) * jumpDirichletForm J u (fun x ↦ u x ^ (p - 1)) := by
  have hfin := hasFiniteJumpEnergy_rpow_half hp hu_nn hum hint
  rw [jumpDirichletForm_self_eq_integral_sq, jumpDirichletForm_apply]
  have hle := integral_mono hfin (Integrable.const_mul hint (p ^ 2 / (4 * (p - 1)))) fun z ↦
    sq_rpow_half_sub_le hp (hu_nn z.1) (hu_nn z.2)
  rw [integral_const_mul] at hle; linarith

private lemma abs_rpow_sub_rpow_le_of_le {p M a b : ℝ} (hp : 2 ≤ p)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ (p - 1) - b ^ (p - 1)| ≤ (p - 1) * M ^ (p - 2) * |a - b| := by
  have hp1 : 1 ≤ p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hd : ∀ x ∈ Icc (0 : ℝ) M,
      HasDerivWithinAt (fun r : ℝ ↦ r ^ (p - 1)) ((p - 1) * x ^ (p - 2)) (Icc 0 M) x := fun x _ ↦ by
    have hd0 := (Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inr hp1)).hasDerivWithinAt
      (s := Icc 0 M)
    rwa [show p - 1 - 1 = p - 2 by ring] at hd0
  have hbound : ∀ x ∈ Icc (0 : ℝ) M, ‖(p - 1) * x ^ (p - 2)‖ ≤ (p - 1) * M ^ (p - 2) :=
    fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hp2) (by linarith)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (convex_Icc 0 M) ⟨hb0, hbM⟩ ⟨ha0, haM⟩

/-- Integrability of $(u(x) - u(y))(u(x)^{p - 1} - u(y)^{p - 1})$ for bounded nonnegative $u$. -/
lemma integrable_sub_mul_rpow_sub_of_bounded {J : Measure (E × E)} {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu_bm : IsBoundedMeasurable u)
    (hu : HasFiniteJumpEnergy J u) :
    Integrable (fun z : E × E ↦ (u z.1 - u z.2) * (u z.1 ^ (p - 1) - u z.2 ^ (p - 1))) J := by
  obtain ⟨M, hM⟩ := hu_bm.exists_abs_le
  have hM_le : ∀ x, u x ≤ max M 0 := fun x ↦ (le_abs_self _).trans ((hM x).trans (le_max_left _ _))
  have hm : Measurable (fun z : E × E ↦ (u z.1 - u z.2) * (u z.1 ^ (p - 1) - u z.2 ^ (p - 1))) :=
    (pairMeasurable hu_bm.measurable).mul (pairMeasurable (hu_bm.measurable.pow_const (p - 1)))
  refine (Integrable.const_mul hu ((p - 1) * max M 0 ^ (p - 2))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hlip := abs_rpow_sub_rpow_le_of_le hp (hu_nn z.1) (hM_le z.1) (hu_nn z.2) (hM_le z.2)
  have hm_le := mul_le_mul_of_nonneg_left hlip (abs_nonneg (u z.1 - u z.2))
  calc |u z.1 - u z.2| * |u z.1 ^ (p - 1) - u z.2 ^ (p - 1)| ≤ _ := hm_le
    _ = (p - 1) * max M 0 ^ (p - 2) * |u z.1 - u z.2| ^ 2 := by ring
    _ = (p - 1) * max M 0 ^ (p - 2) * (u z.1 - u z.2) ^ 2 := by rw [sq_abs]

/-- Finite jump energy of $u^{p/2}$ for bounded nonnegative measurable $u$ with $p \ge 2$. -/
lemma hasFiniteJumpEnergy_rpow_half_of_bounded {J : Measure (E × E)} {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu_bm : IsBoundedMeasurable u)
    (hu : HasFiniteJumpEnergy J u) : HasFiniteJumpEnergy J (fun x ↦ u x ^ (p / 2)) :=
  hasFiniteJumpEnergy_rpow_half hp hu_nn (hu_bm.measurable.pow_const (p / 2))
    (integrable_sub_mul_rpow_sub_of_bounded hp hu_nn hu_bm hu)

/-- Automatic Stroock–Lévy Dirichlet power inequality for nonnegative bounded measurable
observables of finite jump energy ($p \ge 2$). -/
theorem jumpDirichletForm_rpow_half_le_of_bounded {J : Measure (E × E)} {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu_bm : IsBoundedMeasurable u)
    (hu : HasFiniteJumpEnergy J u) :
    jumpDirichletForm J (fun x ↦ u x ^ (p / 2)) (fun x ↦ u x ^ (p / 2)) ≤
      p ^ 2 / (4 * (p - 1)) * jumpDirichletForm J u (fun x ↦ u x ^ (p - 1)) :=
  jumpDirichletForm_rpow_half_le hp hu_nn (hu_bm.measurable.pow_const (p / 2))
    (integrable_sub_mul_rpow_sub_of_bounded hp hu_nn hu_bm hu)

end AlgebraKernelBeurlingDenyAndStroockLevy

end ProbabilityTheory
