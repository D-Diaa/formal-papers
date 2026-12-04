module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Probability.IdentDistribIndep

/-!
# Norm Tail Decoupling for Off-Diagonal Bilinear Sums in Banach Spaces

Formalization of de la Peña and Montgomery-Smith's universal norm tail decoupling inequality for
off-diagonal bilinear chaos sums in real normed spaces, with explicit universal constants derived
from $(2, 1)$ Bonami–Beckner hypercontractivity on the Boolean hypercube:

1. **Zero-mean scalar Paley–Zygmund lower bound**: for any centered $Z \in L^2(\mu)$ with positive
   second moment on a probability space,
   $\mathbb{P}(Z \ge 0) \ge (\mathbb{E}|Z|)^2 / (4\mathbb{E}[Z^2])$. Combined with the
   degree-$\le 2$ hypercontractive norm comparison $\|g\|_2 \le 9\|g\|_1$, every centered
   Walsh–Fourier polynomial $g : \{0, 1\}^n \to \mathbb{R}$ of degree at most $2$ satisfies
   $\mathbb{E}_\beta[\mathbf{1}_{g(\beta) \ge 0}] \ge 1 / 324$.
2. **Inhomogeneous degree-$\le 2$ Rademacher chaos lower tail bounds**: for any real vector space
   (respectively real seminormed space) $E$, shift $b \in E$, linear coefficients $u_i \in E$, and
   off-diagonal quadratic coefficients $v_{ij} \in E$, the inhomogeneous quadratic Rademacher chaos
   satisfies $\mathbb{P}(L(b) \le L(b + Q(\beta))) \ge 1 / 324$ for every linear functional $L$ and
   $\mathbb{P}(\|b\| \le \|b + Q(\beta)\|) \ge 1 / 324$ via Hahn–Banach duality, both on the uniform
   Boolean hypercube and for arbitrary independent symmetric Bernoulli sequences.
3. **Norm i.i.d. sum and four-term polarization inequalities**: for independent identically
   distributed $U, V$ in a separable real seminormed space, constructing the three-fold product law
   yields $\mathbb{P}(\|U\| \ge \theta) \le 3\,\mathbb{P}(\|U + V\| \ge 2\theta / 3)$; for
   independent copies $(X_1, X_2)$, polarizing the four-term symmetrized bilinear sum $S_n$ bounds
   $\mathbb{P}(\|D(X_1) + D(X_2)\| \ge \theta)$ by $\mathbb{P}(\|S_n\| \ge \theta / 3) +
   2\,\mathbb{P}(\|C(X_1, X_2)\| \ge \theta / 3)$.
4. **de la Peña–Montgomery-Smith norm tail decoupling**: conditional Rademacher coordinate swapping
   controls the four-term sum via $\mathbb{P}(\|S_n\| \ge \theta) \le
   324\,\mathbb{P}(4\|C(X_1, X_2)\| \ge \theta)$, yielding the full decoupling bound
   $\mathbb{P}(\|\sum_{i \ne j} \Phi_{ij}(X_i, X_j)\| \ge \theta) \le
   978\,\mathbb{P}(\|\sum_{i \ne j} \Phi_{ij}(X_{1,i}, X_{2,j})\| \ge \theta / 18)$ (and hence also
   at inner scale $\theta / 978$) for all $\theta \ge 0$, both for general independent copies and on
   the product space $\mu \otimes \mu$.
5. **Domain-authentic witnesses and sharpness**: a nontrivial two-coordinate Rademacher witness in
   $\mathbb{R}^2$ and a family of counterexamples with $X_0 = X_1$ uniform on $\mathrm{Fin}\,m$
   showing that no universal decoupling constant can hold without mutual independence.

## Main declarations

- Zero-mean Paley–Zygmund and degree-$\le 2$ hypercube lower tail:
  `ProbabilityTheory.probReal_nonneg_ge_div_four_mul_sq_integral_abs`,
  `ProbabilityTheory.cubeExpect_ind_nonneg_ge_inv_324`.
- Inhomogeneous quadratic Rademacher chaos and symmetric Bernoulli variables:
  `ProbabilityTheory.rademacherQuadChaos`, `ProbabilityTheory.IsSymmetricBernoulli`,
  `ProbabilityTheory.IsSymmetricBernoulli.ae_eq_one_or_neg_one`,
  `ProbabilityTheory.IsSymmetricBernoulli.isUniformFintype_decide_eq_neg_one`,
  `ProbabilityTheory.IsSymmetricBernoulli.isUniformFintype_pi_decide_eq_neg_one`,
  `ProbabilityTheory.IsUniformFintype.isSymmetricBernoulli_boolSign`,
  `ProbabilityTheory.cubeExpect_le_apply_add_rademacherQuadChaos`,
  `ProbabilityTheory.probReal_le_apply_add_rademacherQuadChaos`,
  `ProbabilityTheory.cubeExpect_norm_le_norm_add_rademacherQuadChaos`,
  `ProbabilityTheory.probReal_norm_le_norm_add_rademacherQuadChaos`.
- Norm i.i.d. sum and off-diagonal bilinear polarization:
  `ProbabilityTheory.probReal_norm_ge_le_three_mul_probReal_norm_add_ge`,
  `ProbabilityTheory.offDiagBilinearSum`,
  `ProbabilityTheory.probReal_norm_offDiag_diagCopies_ge_le`.
- de la Peña–Montgomery-Smith norm tail decoupling:
  `ProbabilityTheory.probReal_norm_four_sum_ge_le_324_mul_decoupled`,
  `ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_decoupled`,
  `ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_978_mul_decoupled`,
  `ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_prod`,
  `ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_978_mul_prod`.
- Domain witnesses and independence sharpness:
  `ProbabilityTheory.exists_euclidean_rademacher_offDiagBilinearSum_witness`,
  `ProbabilityTheory.not_norm_offDiag_decoupling_without_indep`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal BooleanFunction

namespace ProbabilityTheory

/-! ### 1. Zero-Mean Scalar Paley–Zygmund Lower Bound -/

section ZeroMeanPaleyZygmund

private lemma sq_le_mul_of_forall_quad_nonneg {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · norm_num
    · exfalso
      have ha : 0 ≤ a := by simpa using h 0
      have hq := h (a / b + 1)
      have hm : 2 * (a / b + 1) * b = 2 * a + 2 * b := by field_simp [hb_pos.ne']
      rw [mul_zero, add_zero, hm] at hq
      linarith
  · have hq := mul_le_mul_of_nonneg_right (h (b / c)) hc_pos.le
    have hm : (a - 2 * (b / c) * b + (b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
      field_simp [hc_pos.ne']; ring
    linarith

/-- **Zero-mean scalar Paley–Zygmund lower bound**: if $Z \in L^2(\mu)$ on a probability space has
zero mean and strictly positive second moment, then
$\mu.\mathrm{real}\{\omega \mid 0 \le Z(\omega)\} \ge (\int |Z|\,\mathrm{d}\mu)^2 /
(4 \int Z^2\,\mathrm{d}\mu)$. -/
theorem probReal_nonneg_ge_div_four_mul_sq_integral_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ)
    (hmean : ∫ ω, Z ω ∂μ = 0) (hpos : 0 < ∫ ω, (Z ω) ^ 2 ∂μ) :
    (∫ ω, |Z ω| ∂μ) ^ 2 / (4 * ∫ ω, (Z ω) ^ 2 ∂μ) ≤ μ.real {ω | 0 ≤ Z ω} := by
  have hZm : AEMeasurable Z μ := hZ.aemeasurable
  let Z' : Ω → ℝ := hZm.mk Z
  have hZ'_meas : Measurable Z' := hZm.measurable_mk
  have hZZ' : Z =ᵐ[μ] Z' := hZm.ae_eq_mk
  have hint_Z' : Integrable Z' μ := hZ.congr hZZ'
  have hint_Z'2 : Integrable (fun ω ↦ (Z' ω) ^ 2) μ :=
    hZ2.congr (hZZ'.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hmean' : ∫ ω, Z' ω ∂μ = 0 := (integral_congr_ae hZZ').symm.trans hmean
  have habs_eq : ∫ ω, |Z ω| ∂μ = ∫ ω, |Z' ω| ∂μ :=
    integral_congr_ae (hZZ'.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hsq_eq : ∫ ω, (Z ω) ^ 2 ∂μ = ∫ ω, (Z' ω) ^ 2 ∂μ :=
    integral_congr_ae (hZZ'.mono fun ω hω ↦ by dsimp only; rw [hω])
  let A : Set Ω := {ω | 0 ≤ Z' ω}
  have hA_meas : MeasurableSet A := measurableSet_Ici.preimage hZ'_meas
  have hprob_eq : μ.real {ω | 0 ≤ Z ω} = μ.real A := by
    rw [Measure.real, Measure.real]
    exact congr_arg ENNReal.toReal (measure_congr (hZZ'.mono fun ω hω ↦ by simp [A, hω]))
  let f : Ω → ℝ := fun ω ↦ max (Z' ω) 0
  let g : Ω → ℝ := A.indicator fun _ ↦ 1
  have hf_eq : ∀ ω, 2 * f ω = |Z' ω| + Z' ω := fun ω ↦ by
    dsimp only [f]
    rcases le_or_gt 0 (Z' ω) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h.le, abs_of_neg h]; ring
  have hint_f : Integrable f μ :=
    ((Integrable.add hint_Z'.abs hint_Z').const_mul (1 / 2 : ℝ)).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; linarith [hf_eq ω])
  have hint_g : Integrable g μ := (integrable_indicator_iff hA_meas).mpr integrableOn_const
  have h2f_int : 2 * ∫ ω, f ω ∂μ = ∫ ω, |Z' ω| ∂μ := by
    rw [← integral_const_mul, show (fun ω ↦ 2 * f ω) = fun ω ↦ |Z' ω| + Z' ω from funext hf_eq,
      integral_add hint_Z'.abs hint_Z', hmean', add_zero]
  have hg_int : ∫ ω, g ω ∂μ = μ.real A := by simpa using integral_indicator_const (1 : ℝ) hA_meas
  have hquad : ∀ t : ℝ, 0 ≤ ∫ ω, (Z' ω) ^ 2 ∂μ - 2 * t * ∫ ω, f ω ∂μ + t ^ 2 * μ.real A := by
    intro t
    have hpt : ∀ ω, 0 ≤ ((Z' ω) ^ 2 - 2 * t * f ω) + t ^ 2 * g ω := fun ω ↦ by
      have hsq : 0 ≤ f ω ^ 2 - 2 * t * (f ω * g ω) + t ^ 2 * g ω ^ 2 := by
        linarith [sq_nonneg (f ω - t * g ω)]
      have hfg : f ω * g ω = f ω := by
        dsimp only [f, g]
        by_cases h : 0 ≤ Z' ω
        · rw [Set.indicator_of_mem (show ω ∈ A from h), mul_one]
        · rw [Set.indicator_of_notMem (show ω ∉ A from h), mul_zero,
            max_eq_right (le_of_not_ge h)]
      have hgg : g ω ^ 2 = g ω := by dsimp only [g]; by_cases h : ω ∈ A <;> simp [h]
      have hfZ : f ω ^ 2 ≤ (Z' ω) ^ 2 := by
        dsimp only [f]
        rcases le_or_gt 0 (Z' ω) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h.le]; simpa using sq_nonneg (Z' ω)
      rw [hfg, hgg] at hsq
      linarith
    have hnn : 0 ≤ ∫ ω, (((Z' ω) ^ 2 - 2 * t * f ω) + t ^ 2 * g ω) ∂μ := integral_nonneg hpt
    have hexp : ∫ ω, (((Z' ω) ^ 2 - 2 * t * f ω) + t ^ 2 * g ω) ∂μ =
        ∫ ω, (Z' ω) ^ 2 ∂μ - 2 * t * ∫ ω, f ω ∂μ + t ^ 2 * μ.real A := by
      rw [integral_add (f := fun ω ↦ (Z' ω) ^ 2 - 2 * t * f ω) (g := fun ω ↦ t ^ 2 * g ω)
          (hint_Z'2.sub (hint_f.const_mul (2 * t))) (hint_g.const_mul (t ^ 2)),
        integral_sub (f := fun ω ↦ (Z' ω) ^ 2) (g := fun ω ↦ 2 * t * f ω)
          hint_Z'2 (hint_f.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, hg_int]
    linarith
  have hcs := sq_le_mul_of_forall_quad_nonneg (integral_nonneg fun ω ↦ le_max_right (Z' ω) 0)
    measureReal_nonneg hquad
  rw [habs_eq, hsq_eq, hprob_eq, div_le_iff₀ (by linarith), ← h2f_int]
  nlinarith

/-- **Hypercube lower tail bound for centered degree-$\le 2$ Walsh–Fourier polynomials**: for any
finite index type $\iota$ and $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ with zero uniform
expectation and Walsh–Fourier degree at most $2$, at least a $1 / 324$ fraction of hypercube inputs
satisfy $0 \le g(\beta)$. -/
theorem cubeExpect_ind_nonneg_ge_inv_324 {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℝ} (hmean : BooleanFunction.cubeExpect g = 0)
    (hdeg : BooleanFunction.HasFourierDegreeLE 2 g) :
    (1 / 324 : ℝ) ≤ BooleanFunction.cubeExpect (fun β ↦ if 0 ≤ g β then 1 else 0) := by
  let s2 : ℝ := BooleanFunction.cubeExpect (fun β ↦ g β ^ 2)
  rcases eq_or_lt_of_le (BooleanFunction.cubeExpect_nonneg fun β ↦ sq_nonneg (g β)) with
    hs2_zero | hs2_pos
  · have hg0 : ∀ β, g β = 0 := fun β ↦ sq_eq_zero_iff.mp <|
      (BooleanFunction.cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x))).mp
        hs2_zero.symm β
    have hind1 : (fun β : ι → Bool ↦ if 0 ≤ g β then (1 : ℝ) else 0) = fun _ ↦ 1 :=
      funext fun β ↦ by simp [hg0 β]
    rw [hind1, BooleanFunction.cubeExpect_const]
    norm_num
  · let f : (ι → Bool) → ℝ := fun β ↦ if 0 ≤ g β then g β else 0
    let ind : (ι → Bool) → ℝ := fun β ↦ if 0 ≤ g β then 1 else 0
    have h2f : 2 * BooleanFunction.cubeExpect f = BooleanFunction.cubeExpect (fun β ↦ |g β|) := by
      have hpt : (fun β ↦ 2 * f β) = fun β ↦ |g β| + g β := funext fun β ↦ by
        dsimp only [f]
        split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]] <;> ring
      rw [← BooleanFunction.cubeExpect_smul, hpt, BooleanFunction.cubeExpect_add, hmean, add_zero]
    have hhyp : s2 ≤ 81 * BooleanFunction.cubeExpect (fun β ↦ |g β|) ^ 2 := by
      have h21 := hdeg.cubeLpNorm_two_le_one
      rw [BooleanFunction.cubeLpNorm_one] at h21
      have hsq := pow_le_pow_left₀ (BooleanFunction.cubeLpNorm_nonneg 2 g) h21 2
      rw [BooleanFunction.cubeLpNorm_two_sq] at hsq
      linarith [show ((3 : ℝ) ^ 2 * BooleanFunction.cubeExpect (fun x ↦ |g x|)) ^ 2 =
        81 * BooleanFunction.cubeExpect (fun x ↦ |g x|) ^ 2 by ring]
    have hquad : ∀ t : ℝ, 0 ≤ s2 - 2 * t * BooleanFunction.cubeExpect f +
        t ^ 2 * BooleanFunction.cubeExpect ind := fun t ↦ by
      have hpt : ∀ β, 0 ≤ g β ^ 2 - 2 * t * f β + t ^ 2 * ind β := fun β ↦ by
        have hsq : 0 ≤ (f β - t * ind β) ^ 2 := sq_nonneg _
        dsimp only [f, ind] at hsq ⊢
        split_ifs at hsq ⊢ with h <;> nlinarith [sq_nonneg (g β)]
      have hnn := BooleanFunction.cubeExpect_nonneg hpt
      rw [BooleanFunction.cubeExpect_add, BooleanFunction.cubeExpect_sub,
        BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_smul] at hnn
      exact hnn
    have hcs := sq_le_mul_of_forall_quad_nonneg
      (BooleanFunction.cubeExpect_nonneg (f := f) fun β ↦ by
        dsimp only [f]; split_ifs with h <;> linarith)
      (BooleanFunction.cubeExpect_nonneg (f := ind) fun β ↦ by
        dsimp only [ind]; split_ifs <;> norm_num) hquad
    rw [← h2f] at hhyp
    nlinarith

end ZeroMeanPaleyZygmund

/-! ### 2. Inhomogeneous Degree-$\le 2$ Rademacher Chaos Lower Tail Bounds -/

section RademacherQuadChaos

/-- Inhomogeneous off-diagonal quadratic chaos
$Q_{u, v}(s) := \sum_i s_i u_i + \sum_i \sum_{j \ne i} (s_i s_j) v_{ij}$ in a real vector space. -/
def rademacherQuadChaos {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (u : Fin n → E) (v : Fin n → Fin n → E) (s : Fin n → ℝ) : E :=
  ∑ i : Fin n, s i • u i + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (s i * s j) • v i j

section ChaosApi

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Definitional unfolding of `ProbabilityTheory.rademacherQuadChaos`. -/
lemma rademacherQuadChaos_def (u : Fin n → E) (v : Fin n → Fin n → E) (s : Fin n → ℝ) :
    rademacherQuadChaos u v s =
      ∑ i : Fin n, s i • u i + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (s i * s j) • v i j := by
  rfl

@[simp, grind =]
lemma rademacherQuadChaos_zero_left (s : Fin n → ℝ) :
    rademacherQuadChaos (0 : Fin n → E) (0 : Fin n → Fin n → E) s = 0 := by
  simp [rademacherQuadChaos_def]

@[simp, grind =]
lemma rademacherQuadChaos_zero_right (u : Fin n → E) (v : Fin n → Fin n → E) :
    rademacherQuadChaos u v (0 : Fin n → ℝ) = 0 := by
  simp [rademacherQuadChaos_def]

@[simp]
lemma rademacherQuadChaos_fin_zero (u : Fin 0 → E) (v : Fin 0 → Fin 0 → E) (s : Fin 0 → ℝ) :
    rademacherQuadChaos u v s = 0 := by
  simp [rademacherQuadChaos_def]

@[simp]
lemma rademacherQuadChaos_add (u₁ u₂ : Fin n → E) (v₁ v₂ : Fin n → Fin n → E) (s : Fin n → ℝ) :
    rademacherQuadChaos (u₁ + u₂) (v₁ + v₂) s =
      rademacherQuadChaos u₁ v₁ s + rademacherQuadChaos u₂ v₂ s := by
  simp only [rademacherQuadChaos_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel

@[simp]
lemma rademacherQuadChaos_neg (u : Fin n → E) (v : Fin n → Fin n → E) (s : Fin n → ℝ) :
    rademacherQuadChaos (-u) (-v) s = -rademacherQuadChaos u v s := by
  simp only [rademacherQuadChaos_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]; abel

@[simp]
lemma rademacherQuadChaos_smul (c : ℝ) (u : Fin n → E) (v : Fin n → Fin n → E) (s : Fin n → ℝ) :
    rademacherQuadChaos (c • u) (c • v) s = c • rademacherQuadChaos u v s := by
  simp only [rademacherQuadChaos_def, Pi.smul_apply, smul_comm _ c, smul_add, Finset.smul_sum]

@[simp]
lemma map_rademacherQuadChaos {F M : Type*} [AddCommGroup F] [Module ℝ F]
    [FunLike M E F] [LinearMapClass M ℝ E F]
    (L : M) (u : Fin n → E) (v : Fin n → Fin n → E) (s : Fin n → ℝ) :
    L (rademacherQuadChaos u v s) =
      rademacherQuadChaos (fun i ↦ L (u i)) (fun i j ↦ L (v i j)) s := by
  simp [rademacherQuadChaos_def, map_sum, map_smul]

end ChaosApi

private lemma hasFourierDegreeLE_sum {ι α : Type*} [Fintype ι] {d : ℕ} (s : Finset α)
    {f : α → (ι → Bool) → ℝ} (hf : ∀ a ∈ s, BooleanFunction.HasFourierDegreeLE d (f a)) :
    BooleanFunction.HasFourierDegreeLE d (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact BooleanFunction.hasFourierDegreeLE_zero (ι := ι) d
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma cubeExpect_scalar_rademacherQuadChaos {n : ℕ}
    (u : Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    BooleanFunction.cubeExpect
      (fun β : Fin n → Bool ↦
        rademacherQuadChaos u v (fun i ↦ CommunicationComplexity.boolSign (β i))) = 0 := by
  simp only [rademacherQuadChaos_def, smul_eq_mul]
  rw [BooleanFunction.cubeExpect_add, BooleanFunction.cubeExpect_sum,
    BooleanFunction.cubeExpect_sum]
  have h1 : ∑ i : Fin n, BooleanFunction.cubeExpect
      (fun x : Fin n → Bool ↦ CommunicationComplexity.boolSign (x i) * u i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hchar : (fun x : Fin n → Bool ↦ CommunicationComplexity.boolSign (x i) * u i) =
        fun x ↦ u i * BooleanFunction.walshChar {i} x := funext fun x ↦ by simp [mul_comm]
    rw [hchar, BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_walshChar]; simp
  have h2 : ∑ i : Fin n, BooleanFunction.cubeExpect
      (fun x : Fin n → Bool ↦ ∑ j ∈ Finset.univ.erase i,
        (CommunicationComplexity.boolSign (x i) *
          CommunicationComplexity.boolSign (x j)) * v i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [BooleanFunction.cubeExpect_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hchar : (fun x : Fin n → Bool ↦
        (CommunicationComplexity.boolSign (x i) *
          CommunicationComplexity.boolSign (x j)) * v i j) =
        fun x ↦ v i j * BooleanFunction.walshChar (insert i {j}) x := funext fun x ↦ by
      rw [BooleanFunction.walshChar_insert (Finset.notMem_singleton.mpr hij),
        BooleanFunction.walshChar_singleton]; ring
    rw [hchar, BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_walshChar]; simp
  rw [h1, h2, add_zero]

private lemma hasFourierDegreeLE_two_scalar_rademacherQuadChaos {n : ℕ}
    (u : Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    BooleanFunction.HasFourierDegreeLE 2
      (fun β : Fin n → Bool ↦
        rademacherQuadChaos u v (fun i ↦ CommunicationComplexity.boolSign (β i))) := by
  simp only [rademacherQuadChaos_def, smul_eq_mul]
  refine (hasFourierDegreeLE_sum Finset.univ fun i _ ↦ ?_).add
    (hasFourierDegreeLE_sum Finset.univ fun i _ ↦
      hasFourierDegreeLE_sum (Finset.univ.erase i) fun j hj ↦ ?_)
  · have hchar : (fun x : Fin n → Bool ↦ CommunicationComplexity.boolSign (x i) * u i) =
        fun x ↦ u i * BooleanFunction.walshChar {i} x := funext fun x ↦ by simp [mul_comm]
    rw [hchar]
    exact (BooleanFunction.hasFourierDegreeLE_walshChar (d := 2) (S := {i}) (by simp)).smul (u i)
  · have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hcard : (insert i ({j} : Finset (Fin n))).card ≤ 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hij)]; simp
    have hchar : (fun x : Fin n → Bool ↦
        (CommunicationComplexity.boolSign (x i) *
          CommunicationComplexity.boolSign (x j)) * v i j) =
        fun x ↦ v i j * BooleanFunction.walshChar (insert i {j}) x := funext fun x ↦ by
      rw [BooleanFunction.walshChar_insert (Finset.notMem_singleton.mpr hij),
        BooleanFunction.walshChar_singleton]; ring
    rw [hchar]
    exact (BooleanFunction.hasFourierDegreeLE_walshChar hcard).smul (v i j)

/-- **Linear-functional Rademacher quadratic chaos lower tail on the Boolean hypercube**: for any
real vector space $E$, linear functional $L : E \to_{\mathbb{R}} \mathbb{R}$, shift $b \in E$, and
coefficients $u_i, v_{ij} \in E$, at least a $1 / 324$ fraction of $\beta \in \mathrm{Bool}^n$
satisfy $L(b) \le L(b + Q_{u, v}(\sigma(\beta)))$. -/
theorem cubeExpect_le_apply_add_rademacherQuadChaos
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (L : E →ₗ[ℝ] ℝ) (b : E) (u : Fin n → E) (v : Fin n → Fin n → E) :
    (1 / 324 : ℝ) ≤ BooleanFunction.cubeExpect fun β : Fin n → Bool ↦
      if L b ≤ L (b + rademacherQuadChaos u v
        (fun i ↦ CommunicationComplexity.boolSign (β i))) then 1 else 0 := by
  let g : (Fin n → Bool) → ℝ := fun β ↦
    rademacherQuadChaos (fun i ↦ L (u i)) (fun i j ↦ L (v i j))
      (fun i ↦ CommunicationComplexity.boolSign (β i))
  have hcond : (fun β : Fin n → Bool ↦
      if L b ≤ L (b + rademacherQuadChaos u v
        (fun i ↦ CommunicationComplexity.boolSign (β i))) then (1 : ℝ) else 0) =
      fun β ↦ if 0 ≤ g β then 1 else 0 := funext fun β ↦ by simp [g, map_add]
  rw [hcond]
  exact cubeExpect_ind_nonneg_ge_inv_324
    (cubeExpect_scalar_rademacherQuadChaos _ _)
    (hasFourierDegreeLE_two_scalar_rademacherQuadChaos _ _)

/-- **Normed-space Rademacher quadratic chaos lower tail on the Boolean hypercube**: for any real
seminormed space $E$, shift $b \in E$, and coefficients $u_i, v_{ij} \in E$, at least a $1 / 324$
fraction of $\beta \in \mathrm{Bool}^n$ satisfy $\|b\| \le \|b + Q_{u, v}(\sigma(\beta))\|$. -/
theorem cubeExpect_norm_le_norm_add_rademacherQuadChaos
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : E) (u : Fin n → E) (v : Fin n → Fin n → E) :
    (1 / 324 : ℝ) ≤ BooleanFunction.cubeExpect fun β : Fin n → Bool ↦
      if ‖b‖ ≤ ‖b + rademacherQuadChaos u v
        (fun i ↦ CommunicationComplexity.boolSign (β i))‖ then 1 else 0 := by
  obtain ⟨g, hg_norm, hg_b⟩ := exists_dual_vector'' ℝ b
  refine (cubeExpect_le_apply_add_rademacherQuadChaos g.toLinearMap b u v).trans
    (BooleanFunction.cubeExpect_mono fun β ↦ ?_)
  let y : E := b + rademacherQuadChaos u v (fun i ↦ CommunicationComplexity.boolSign (β i))
  change (if g.toLinearMap b ≤ g.toLinearMap y then (1 : ℝ) else 0) ≤ if ‖b‖ ≤ ‖y‖ then 1 else 0
  split_ifs with hlin hnorm
  · exact le_rfl
  · exfalso
    have hg_b' : g b = ‖b‖ := hg_b
    have hlin' : g b ≤ g y := hlin
    have hgy : g y ≤ ‖y‖ :=
      (le_abs_self (g y)).trans <| (Real.norm_eq_abs (g y)).symm.trans_le <|
        (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hg_norm)
    exact hnorm (by linarith)
  · norm_num
  · exact le_rfl

end RademacherQuadChaos

section SymmetricBernoulli

/-- A real random variable $\beta : \Omega \to \mathbb{R}$ is **symmetric Bernoulli** (Rademacher)
under $\mu$ if it is measurable and assigns mass $1 / 2$ to $1$ and mass $1 / 2$ to $-1$. -/
def IsSymmetricBernoulli {Ω : Type*} [MeasurableSpace Ω] (β : Ω → ℝ) (μ : Measure Ω) : Prop :=
  Measurable β ∧ μ {ω | β ω = 1} = 1 / 2 ∧ μ {ω | β ω = -1} = 1 / 2

section SymmetricBernoulliBasic

variable {Ω : Type*} [MeasurableSpace Ω] {β : Ω → ℝ} {μ : Measure Ω}

/-- Definitional unfolding of `ProbabilityTheory.IsSymmetricBernoulli`. -/
lemma isSymmetricBernoulli_def (β : Ω → ℝ) (μ : Measure Ω) :
    IsSymmetricBernoulli β μ =
      (Measurable β ∧ μ {ω | β ω = 1} = 1 / 2 ∧ μ {ω | β ω = -1} = 1 / 2) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsSymmetricBernoulli`. -/
@[simp, grind =]
lemma isSymmetricBernoulli_iff :
    IsSymmetricBernoulli β μ ↔
      Measurable β ∧ μ {ω | β ω = 1} = 1 / 2 ∧ μ {ω | β ω = -1} = 1 / 2 :=
  Iff.rfl

lemma IsSymmetricBernoulli.measurable (h : IsSymmetricBernoulli β μ) : Measurable β := h.1

lemma IsSymmetricBernoulli.measure_eq_one (h : IsSymmetricBernoulli β μ) :
    μ {ω | β ω = 1} = 1 / 2 := h.2.1

lemma IsSymmetricBernoulli.measure_eq_neg_one (h : IsSymmetricBernoulli β μ) :
    μ {ω | β ω = -1} = 1 / 2 := h.2.2

/-- Negating a symmetric Bernoulli random variable preserves `IsSymmetricBernoulli`. -/
lemma IsSymmetricBernoulli.neg (h : IsSymmetricBernoulli β μ) :
    IsSymmetricBernoulli (fun ω ↦ -β ω) μ := by
  have h1 : {ω | -β ω = 1} = {ω | β ω = -1} := by ext ω; simp [neg_eq_iff_eq_neg]
  have h2 : {ω | -β ω = -1} = {ω | β ω = 1} := by ext ω; simp [neg_eq_iff_eq_neg]
  exact ⟨h.1.neg, h1 ▸ h.2.2, h2 ▸ h.2.1⟩

/-- Pointwise negation preserves `IsSymmetricBernoulli`. -/
lemma isSymmetricBernoulli_neg_iff :
    IsSymmetricBernoulli (fun ω ↦ -β ω) μ ↔ IsSymmetricBernoulli β μ :=
  ⟨fun h ↦ by simpa using h.neg, IsSymmetricBernoulli.neg⟩

/-- Applying `CommunicationComplexity.boolSign` to a uniform `Bool` variable yields a symmetric
Bernoulli random variable. -/
theorem IsUniformFintype.isSymmetricBernoulli_boolSign {b : Ω → Bool}
    (hb : IsUniformFintype b μ) :
    IsSymmetricBernoulli (fun ω ↦ CommunicationComplexity.boolSign (b ω)) μ := by
  refine ⟨(measurable_of_finite CommunicationComplexity.boolSign).comp hb.measurable_of_discrete,
    ?_, ?_⟩
  · have hpre : {ω | CommunicationComplexity.boolSign (b ω) = 1} = b ⁻¹' {false} := by
      ext ω; cases h : b ω <;> norm_num [h]
    rw [hpre, hb.measure_preimage_singleton, Fintype.card_bool]; norm_num
  · have hpre : {ω | CommunicationComplexity.boolSign (b ω) = -1} = b ⁻¹' {true} := by
      ext ω; cases h : b ω <;> norm_num [h]
    rw [hpre, hb.measure_preimage_singleton, Fintype.card_bool]; norm_num

end SymmetricBernoulliBasic

section SymmetricBernoulliProb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, a symmetric Bernoulli random variable takes values in $\{1, -1\}$
almost everywhere. -/
theorem IsSymmetricBernoulli.ae_eq_one_or_neg_one {β : Ω → ℝ} (h : IsSymmetricBernoulli β μ) :
    ∀ᵐ ω ∂μ, β ω = 1 ∨ β ω = -1 := by
  have hs1 : MeasurableSet {ω | β ω = 1} := h.1 (measurableSet_singleton 1)
  have hs2 : MeasurableSet {ω | β ω = -1} := h.1 (measurableSet_singleton (-1))
  have hdisj : Disjoint {ω | β ω = 1} {ω | β ω = -1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by linarith [Set.mem_ofPred.mp h1, Set.mem_ofPred.mp h2]
  have hunion : μ ({ω | β ω = 1} ∪ {ω | β ω = -1}) = 1 := by
    rw [measure_union hdisj hs2, h.2.1, h.2.2, ENNReal.add_halves]
  rw [ae_iff]
  have hcompl : {ω | ¬(β ω = 1 ∨ β ω = -1)} = ({ω | β ω = 1} ∪ {ω | β ω = -1})ᶜ := by
    ext ω; simp [not_or]
  rw [hcompl, measure_compl (hs1.union hs2) (measure_ne_top μ _), measure_univ, hunion, tsub_self]

/-- Encoding $\omega \mapsto \mathrm{decide}(\beta(\omega) = -1)$ maps a symmetric Bernoulli random
variable on a probability space to a discrete uniform `Bool` variable under `IsUniformFintype`. -/
theorem IsSymmetricBernoulli.isUniformFintype_decide_eq_neg_one {β : Ω → ℝ}
    (h : IsSymmetricBernoulli β μ) :
    IsUniformFintype (fun ω ↦ decide (β ω = -1)) μ := by
  have hs_neg : MeasurableSet {ω | β ω = -1} := h.1 (measurableSet_singleton (-1))
  rw [isUniformFintype_iff]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · cases b
    · convert hs_neg.compl using 1; ext ω; simp
    · convert hs_neg using 1; ext ω; simp
  · cases b
    · have hpre : (fun ω ↦ decide (β ω = -1)) ⁻¹' {false} = {ω | β ω = -1}ᶜ := by ext ω; simp
      rw [hpre, measure_compl hs_neg (measure_ne_top μ _), measure_univ, h.2.2, Fintype.card_bool]
      norm_num
    · have hpre : (fun ω ↦ decide (β ω = -1)) ⁻¹' {true} = {ω | β ω = -1} := by ext ω; simp
      rw [hpre, h.2.2, Fintype.card_bool]; norm_num

/-- Independent symmetric Bernoulli variables encode to a uniform Boolean tuple on $\iota \to
\mathrm{Bool}$. -/
theorem IsSymmetricBernoulli.isUniformFintype_pi_decide_eq_neg_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {β : ι → Ω → ℝ}
    (hind : iIndepFun β μ) (hβ : ∀ i, IsSymmetricBernoulli (β i) μ) :
    IsUniformFintype (fun ω i ↦ decide (β i ω = -1)) μ := by
  classical
  have hm_enc : Measurable (fun x : ℝ ↦ decide (x = -1)) := by
    have heq : (fun x : ℝ ↦ decide (x = -1)) = fun x ↦ if x = -1 then true else false :=
      funext fun x ↦ by by_cases hx : x = -1 <;> simp [hx]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton (-1)) measurable_const measurable_const
  exact IsUniformFintype.pi_of_iIndepFun
    (hind.comp (fun _ x ↦ decide (x = -1)) (fun _ ↦ hm_enc))
    (fun i ↦ (hβ i).isUniformFintype_decide_eq_neg_one)

private lemma measureReal_bernoulli_eq_cubeExpect {n : ℕ} {β : Fin n → Ω → ℝ}
    (hind : iIndepFun β μ) (hβ : ∀ i, IsSymmetricBernoulli (β i) μ)
    (P : (Fin n → ℝ) → Prop) [DecidablePred P] :
    μ.real {ω | P (fun i ↦ β i ω)} =
      BooleanFunction.cubeExpect (fun x : Fin n → Bool ↦
        if P (fun i ↦ CommunicationComplexity.boolSign (x i)) then 1 else 0) := by
  classical
  let B : Ω → (Fin n → Bool) := fun ω i ↦ decide (β i ω = -1)
  have hB : IsUniformFintype B μ :=
    IsSymmetricBernoulli.isUniformFintype_pi_decide_eq_neg_one hind hβ
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, β i ω = 1 ∨ β i ω = -1 :=
    ae_all_iff.mpr fun i ↦ (hβ i).ae_eq_one_or_neg_one
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool ↦
      P (fun i ↦ CommunicationComplexity.boolSign (x i)))
  have hae_set : ({ω | P (fun i ↦ β i ω)} : Set Ω) =ᵐ[μ] B ⁻¹' (S : Set (Fin n → Bool)) := by
    refine hae_all.mono fun ω hω ↦ ?_
    have hfun : (fun i ↦ CommunicationComplexity.boolSign (B ω i)) = fun i ↦ β i ω :=
      funext fun i ↦ by
        rcases hω i with h1 | h2 <;> [ (dsimp only [B]; rw [h1]; norm_num);
          (dsimp only [B]; rw [h2]; norm_num) ]
    simp [S, hfun]
  rw [show μ.real {ω | P (fun i ↦ β i ω)} = μ.real (B ⁻¹' (S : Set (Fin n → Bool))) by
      rw [Measure.real, Measure.real, measure_congr hae_set],
    hB.measureReal_preimage_finset, BooleanFunction.cubeExpect_def]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (Finset.sum_congr (by ext x; simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube])
      fun _ _ ↦ rfl)
  split_ifs <;> norm_num

/-- **Linear-functional Rademacher quadratic chaos lower tail** for independent symmetric Bernoulli
random variables on an arbitrary probability space. -/
theorem probReal_le_apply_add_rademacherQuadChaos
    {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {β : Fin n → Ω → ℝ}
    (hind : iIndepFun β μ) (hβ : ∀ i, IsSymmetricBernoulli (β i) μ)
    (L : E →ₗ[ℝ] ℝ) (b : E) (u : Fin n → E) (v : Fin n → Fin n → E) :
    (1 / 324 : ℝ) ≤ μ.real {ω | L b ≤ L (b + rademacherQuadChaos u v (fun i ↦ β i ω))} := by
  classical
  rw [measureReal_bernoulli_eq_cubeExpect hind hβ
    (fun s ↦ L b ≤ L (b + rademacherQuadChaos u v s))]
  exact cubeExpect_le_apply_add_rademacherQuadChaos L b u v

/-- **Normed-space Rademacher quadratic chaos lower tail** for independent symmetric Bernoulli
random variables on an arbitrary probability space and real seminormed space $E$. -/
theorem probReal_norm_le_norm_add_rademacherQuadChaos
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {β : Fin n → Ω → ℝ}
    (hind : iIndepFun β μ) (hβ : ∀ i, IsSymmetricBernoulli (β i) μ)
    (b : E) (u : Fin n → E) (v : Fin n → Fin n → E) :
    (1 / 324 : ℝ) ≤ μ.real {ω | ‖b‖ ≤ ‖b + rademacherQuadChaos u v (fun i ↦ β i ω)‖} := by
  classical
  rw [measureReal_bernoulli_eq_cubeExpect hind hβ
    (fun s ↦ ‖b‖ ≤ ‖b + rademacherQuadChaos u v s‖)]
  exact cubeExpect_norm_le_norm_add_rademacherQuadChaos b u v

end SymmetricBernoulliProb

end SymmetricBernoulli

/-! ### 3. Norm I.I.D. Sum and Four-Term Polarization Lemmas -/

section NormIidAndPolarization

/-- **Norm i.i.d. sum tail inequality**: if $U, V : \Omega \to E$ are independent and identically
distributed random elements in a second-countable real seminormed Borel space, then for all
$\theta \in \mathbb{R}$,
$\mu.\mathrm{real}\{\omega \mid \theta \le \|U(\omega)\|\} \le
3\,\mu.\mathrm{real}\{\omega \mid 2\theta / 3 \le \|U(\omega) + V(\omega)\|\}$. -/
theorem probReal_norm_ge_le_three_mul_probReal_norm_add_ge
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U V : Ω → E}
    (hind : IndepFun U V μ) (hid : IdentDistrib U V μ μ) (θ : ℝ) :
    μ.real {ω | θ ≤ ‖U ω‖} ≤ 3 * μ.real {ω | 2 * θ / 3 ≤ ‖U ω + V ω‖} := by
  have hU : AEMeasurable U μ := hid.aemeasurable_fst
  have hV : AEMeasurable V μ := hid.aemeasurable_snd
  let ν : Measure E := μ.map U
  let P : Measure (E × E × E) := ν.prod (ν.prod ν)
  have hS1_meas : MeasurableSet {x : E | θ ≤ ‖x‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hS2_meas : MeasurableSet {q : E × E | 2 * θ / 3 ≤ ‖q.1 + q.2‖} :=
    measurableSet_Ici.preimage (continuous_norm.comp continuous_add).measurable
  have hlhs : μ.real {ω | θ ≤ ‖U ω‖} = P.real {p : E × E × E | θ ≤ ‖p.1‖} := by
    have hmap : ν {x : E | θ ≤ ‖x‖} = μ {ω | θ ≤ ‖U ω‖} :=
      Measure.map_apply_of_aemeasurable hU hS1_meas
    have hfst : MeasurePreserving Prod.fst P ν := measurePreserving_fst
    rw [Measure.real, Measure.real, ← hmap, ← hfst.measure_preimage hS1_meas.nullMeasurableSet]; rfl
  have hprod_eq : μ.map (fun ω ↦ (U ω, V ω)) = ν.prod ν := by
    rw [hind.map_prod_eq_prod_map_map hU hV, ← hid.map_eq]
  have hrhs_pair : (ν.prod ν).real {q : E × E | 2 * θ / 3 ≤ ‖q.1 + q.2‖} =
      μ.real {ω | 2 * θ / 3 ≤ ‖U ω + V ω‖} := by
    rw [Measure.real, Measure.real, ← hprod_eq,
      Measure.map_apply_of_aemeasurable (hU.prodMk hV) hS2_meas]; rfl
  have hmp12 : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.1)) P (ν.prod ν) :=
    measurePreserving_fst.comp (measurePreserving_prodAssoc ν ν ν).symm
  have hmp13 : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.2)) P (ν.prod ν) :=
    (MeasurePreserving.id ν).prod measurePreserving_snd
  have hmp23 : MeasurePreserving (fun p : E × E × E ↦ (p.2.1, p.2.2)) P (ν.prod ν) :=
    measurePreserving_snd
  let E12 : Set (E × E × E) := (fun p : E × E × E ↦ (p.1, p.2.1)) ⁻¹'
    {q : E × E | 2 * θ / 3 ≤ ‖q.1 + q.2‖}
  let E13 : Set (E × E × E) := (fun p : E × E × E ↦ (p.1, p.2.2)) ⁻¹'
    {q : E × E | 2 * θ / 3 ≤ ‖q.1 + q.2‖}
  let E23 : Set (E × E × E) := (fun p : E × E × E ↦ (p.2.1, p.2.2)) ⁻¹'
    {q : E × E | 2 * θ / 3 ≤ ‖q.1 + q.2‖}
  have hsub : {p : E × E × E | θ ≤ ‖p.1‖} ⊆ E12 ∪ E13 ∪ E23 := by
    intro p hp
    have h2x : (2 : ℝ) • p.1 = (p.1 + p.2.1) + ((p.1 + p.2.2) - (p.2.1 + p.2.2)) := by
      rw [two_smul]; abel
    have hn : ‖(2 : ℝ) • p.1‖ = 2 * ‖p.1‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have htri : 2 * ‖p.1‖ ≤ ‖p.1 + p.2.1‖ + ‖p.1 + p.2.2‖ + ‖p.2.1 + p.2.2‖ := by
      rw [← hn, h2x]
      linarith [norm_add_le (p.1 + p.2.1) ((p.1 + p.2.2) - (p.2.1 + p.2.2)),
        norm_sub_le (p.1 + p.2.2) (p.2.1 + p.2.2)]
    have hsum_ge : 2 * θ ≤ ‖p.1 + p.2.1‖ + ‖p.1 + p.2.2‖ + ‖p.2.1 + p.2.2‖ :=
      (mul_le_mul_of_nonneg_left hp zero_le_two).trans htri
    simp only [Set.mem_union, E12, E13, E23, Set.mem_preimage, Set.mem_ofPred_eq]
    by_contra! hlt
    linarith [hlt.1.1, hlt.1.2, hlt.2]
  have hm12 : P.real E12 = μ.real {ω | 2 * θ / 3 ≤ ‖U ω + V ω‖} := by
    rw [← hrhs_pair, Measure.real, Measure.real, hmp12.measure_preimage hS2_meas.nullMeasurableSet]
  have hm13 : P.real E13 = μ.real {ω | 2 * θ / 3 ≤ ‖U ω + V ω‖} := by
    rw [← hrhs_pair, Measure.real, Measure.real, hmp13.measure_preimage hS2_meas.nullMeasurableSet]
  have hm23 : P.real E23 = μ.real {ω | 2 * θ / 3 ≤ ‖U ω + V ω‖} := by
    rw [← hrhs_pair, Measure.real, Measure.real, hmp23.measure_preimage hS2_meas.nullMeasurableSet]
  linarith [hlhs, measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) (E12 ∪ E13) E23,
    measureReal_union_le (μ := P) E12 E13, hm12, hm13, hm23]

/-- Off-diagonal bilinear sum $\sum_{i = 0}^{n - 1} \sum_{j \ne i} \Phi_{ij}(x_i, y_j)$ valued in
an additive commutative monoid $E$. -/
def offDiagBilinearSum {α β E : Type*} [AddCommMonoid E] {n : ℕ}
    (Φ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) : E :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Φ i j (x i) (y j)

section OffDiagApi

variable {α β : Type*} {n : ℕ}

/-- Definitional unfolding of `ProbabilityTheory.offDiagBilinearSum`. -/
lemma offDiagBilinearSum_def {E : Type*} [AddCommMonoid E]
    (Φ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum Φ x y = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Φ i j (x i) (y j) := by
  rfl

@[simp, grind =]
lemma offDiagBilinearSum_zero {E : Type*} [AddCommMonoid E] (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum (0 : Fin n → Fin n → α → β → E) x y = 0 := by
  simp [offDiagBilinearSum_def]

@[simp]
lemma offDiagBilinearSum_fin_zero {E : Type*} [AddCommMonoid E]
    (Φ : Fin 0 → Fin 0 → α → β → E) (x : Fin 0 → α) (y : Fin 0 → β) :
    offDiagBilinearSum Φ x y = 0 := by
  simp [offDiagBilinearSum_def]

@[simp]
lemma offDiagBilinearSum_fin_one {E : Type*} [AddCommMonoid E]
    (Φ : Fin 1 → Fin 1 → α → β → E) (x : Fin 1 → α) (y : Fin 1 → β) :
    offDiagBilinearSum Φ x y = 0 := by
  rw [offDiagBilinearSum_def, Fin.sum_univ_one]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext j; simp [Fin.eq_zero j]
  rw [hempty, Finset.sum_empty]

lemma offDiagBilinearSum_eq_zero_of_le_one {E : Type*} [AddCommMonoid E] (hn : n ≤ 1)
    (Φ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum Φ x y = 0 := by
  rw [offDiagBilinearSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  exact False.elim (Finset.ne_of_mem_erase hj (Fin.ext (by omega)))

@[simp]
lemma offDiagBilinearSum_add {E : Type*} [AddCommMonoid E]
    (Φ Ψ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum (Φ + Ψ) x y = offDiagBilinearSum Φ x y + offDiagBilinearSum Ψ x y := by
  simp [offDiagBilinearSum_def, Finset.sum_add_distrib]

@[simp]
lemma offDiagBilinearSum_neg {E : Type*} [AddCommGroup E]
    (Φ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum (-Φ) x y = -offDiagBilinearSum Φ x y := by
  simp [offDiagBilinearSum_def, Finset.sum_neg_distrib]

@[simp]
lemma offDiagBilinearSum_sub {E : Type*} [AddCommGroup E]
    (Φ Ψ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum (Φ - Ψ) x y = offDiagBilinearSum Φ x y - offDiagBilinearSum Ψ x y := by
  simp [offDiagBilinearSum_def, Finset.sum_sub_distrib]

@[simp]
lemma offDiagBilinearSum_smul {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (c : R) (Φ : Fin n → Fin n → α → β → E) (x : Fin n → α) (y : Fin n → β) :
    offDiagBilinearSum (c • Φ) x y = c • offDiagBilinearSum Φ x y := by
  simp [offDiagBilinearSum_def, Finset.smul_sum]

end OffDiagApi

private lemma measurable_offDiagBilinearSum_uncurry
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    {Φ : Fin n → Fin n → α → β → E} (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) :
    Measurable (fun p : (Fin n → α) × (Fin n → β) ↦ offDiagBilinearSum Φ p.1 p.2) := by
  simp only [offDiagBilinearSum_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ ?_
  change Measurable (Function.uncurry (Φ i j) ∘ fun p : (Fin n → α) × (Fin n → β) ↦ (p.1 i, p.2 j))
  exact (hΦ i j).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

private lemma identDistrib_swap_sumElim
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {n : ℕ} {X₁ X₂ : Fin n → Ω → α}
    (hind : iIndepFun (Sum.elim X₁ X₂) μ) (hid : ∀ i, IdentDistrib (X₁ i) (X₂ i) μ μ)
    (β : Fin n → Bool) :
    IdentDistrib
      (fun ω (k : Fin n ⊕ Fin n) ↦
        Sum.elim
          (fun i ↦ if β i then X₂ i ω else X₁ i ω)
          (fun i ↦ if β i then X₁ i ω else X₂ i ω) k)
      (fun ω (k : Fin n ⊕ Fin n) ↦ Sum.elim X₁ X₂ k ω) μ μ := by
  let σ : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
    Sum.elim (fun i ↦ if β i then Sum.inr i else Sum.inl i)
      (fun i ↦ if β i then Sum.inl i else Sum.inr i)
  have hσ_inv : Function.Involutive σ := by rintro (i | i) <;> cases h : β i <;> simp [σ, h]
  have hmarg : ∀ k : Fin n ⊕ Fin n,
      IdentDistrib (Sum.elim X₁ X₂ (σ k)) (Sum.elim X₁ X₂ k) μ μ := by
    rintro (i | i) <;> cases h : β i
    · simpa [σ, h] using IdentDistrib.refl (hid i).aemeasurable_fst
    · simpa [σ, h] using (hid i).symm
    · simpa [σ, h] using IdentDistrib.refl (hid i).aemeasurable_snd
    · simpa [σ, h] using hid i
  have hpi := IdentDistrib.pi hmarg (hind.precomp hσ_inv.injective) hind
  have heq : (fun ω (k : Fin n ⊕ Fin n) ↦
      Sum.elim
        (fun i ↦ if β i then X₂ i ω else X₁ i ω)
        (fun i ↦ if β i then X₁ i ω else X₂ i ω) k) =
      fun ω k ↦ Sum.elim X₁ X₂ (σ k) ω := by
    ext ω k; rcases k with i | i <;> cases h : β i <;> simp [σ, h]
  rwa [heq]

/-- **Four-term off-diagonal polarization tail inequality**: for mutually independent copies
$(X_1, X_2)$ with $X_{1, i} \stackrel{d}{=} X_{2, i}$ and measurable kernels $\Phi_{ij}$ into a
second-countable real seminormed Borel space $E$, writing $S_n$ for the four-fold sum
$D(X_1, X_1) + D(X_1, X_2) + D(X_2, X_1) + D(X_2, X_2)$, every $\theta \in \mathbb{R}$ satisfies
$\mathbb{P}(\|D(X_1, X_1) + D(X_2, X_2)\| \ge \theta) \le
\mathbb{P}(\|S_n\| \ge \theta / 3) + 2\,\mathbb{P}(\|D(X_1, X_2)\| \ge \theta / 3)$. -/
theorem probReal_norm_offDiag_diagCopies_ge_le
    {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {n : ℕ} {X₁ X₂ : Fin n → Ω → α}
    {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun (Sum.elim X₁ X₂) μ) (hid : ∀ i, IdentDistrib (X₁ i) (X₂ i) μ μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) (θ : ℝ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₁ i ω) +
        offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₂ i ω)‖} ≤
      μ.real {ω | θ / 3 ≤ ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₁ i ω) +
          offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₂ i ω) +
          offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₁ i ω) +
          offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₂ i ω)‖} +
        2 * μ.real {ω | θ / 3 ≤ ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₂ i ω)‖} := by
  let D1 : Ω → E := fun ω ↦ offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₁ i ω)
  let C12 : Ω → E := fun ω ↦ offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₂ i ω)
  let C21 : Ω → E := fun ω ↦ offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₁ i ω)
  let D2 : Ω → E := fun ω ↦ offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₂ i ω)
  let Sn : Ω → E := fun ω ↦ D1 ω + C12 ω + C21 ω + D2 ω
  have hsub : {ω | θ ≤ ‖D1 ω + D2 ω‖} ⊆
      {ω | θ / 3 ≤ ‖Sn ω‖} ∪ {ω | θ / 3 ≤ ‖C12 ω‖} ∪ {ω | θ / 3 ≤ ‖C21 ω‖} := by
    intro ω hω
    have heq : D1 ω + D2 ω = (Sn ω - C12 ω) - C21 ω := by dsimp only [Sn]; abel
    have htri : ‖D1 ω + D2 ω‖ ≤ ‖Sn ω‖ + ‖C12 ω‖ + ‖C21 ω‖ := by
      rw [heq]
      linarith [norm_sub_le (Sn ω - C12 ω) (C21 ω), norm_sub_le (Sn ω) (C12 ω)]
    have hge : θ ≤ ‖Sn ω‖ + ‖C12 ω‖ + ‖C21 ω‖ := hω.trans htri
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hlt
    linarith [hlt.1.1, hlt.1.2, hlt.2]
  have hswap := identDistrib_swap_sumElim hind hid (fun _ ↦ true)
  let G : (Fin n ⊕ Fin n → α) → E :=
    (fun p : (Fin n → α) × (Fin n → α) ↦ offDiagBilinearSum Φ p.1 p.2) ∘
      fun z ↦ (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
  have hG : Measurable G :=
    (measurable_offDiagBilinearSum_uncurry hΦ).comp
      ((Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
        (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)))
  have hid_cross : IdentDistrib C21 C12 μ μ := by
    simpa [G, C21, C12, Function.comp_def] using hswap.comp hG
  have hmeas_ball : MeasurableSet {x : E | θ / 3 ≤ ‖x‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hcross_eq : μ.real {ω | θ / 3 ≤ ‖C21 ω‖} = μ.real {ω | θ / 3 ≤ ‖C12 ω‖} := by
    rw [Measure.real, Measure.real]
    exact congr_arg ENNReal.toReal (hid_cross.measure_mem_eq hmeas_ball)
  linarith [measureReal_mono (μ := μ) hsub,
    measureReal_union_le (μ := μ) ({ω | θ / 3 ≤ ‖Sn ω‖} ∪ {ω | θ / 3 ≤ ‖C12 ω‖})
      {ω | θ / 3 ≤ ‖C21 ω‖},
    measureReal_union_le (μ := μ) {ω | θ / 3 ≤ ‖Sn ω‖} {ω | θ / 3 ≤ ‖C12 ω‖}, hcross_eq]

end NormIidAndPolarization

/-! ### 4. de la Peña–Montgomery-Smith Norm Tail Decoupling Theorem -/

section BanachDecoupling

private lemma four_smul_swapped_offDiag_eq_add_chaos
    {α E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (Φ : Fin n → Fin n → α → α → E) (x y : Fin n → α) (β : Fin n → Bool) :
    (4 : ℝ) • offDiagBilinearSum Φ
        (fun i ↦ if β i then y i else x i)
        (fun j ↦ if β j then x j else y j) =
      (offDiagBilinearSum Φ x x + offDiagBilinearSum Φ x y +
        offDiagBilinearSum Φ y x + offDiagBilinearSum Φ y y) +
      rademacherQuadChaos
        (fun i ↦ ∑ j ∈ Finset.univ.erase i,
          ((Φ i j (x i) (x j) + Φ i j (x i) (y j) - Φ i j (y i) (x j) - Φ i j (y i) (y j)) +
            (-Φ j i (x j) (x i) + Φ j i (x j) (y i) - Φ j i (y j) (x i) + Φ j i (y j) (y i))))
        (fun i j ↦ -Φ i j (x i) (x j) + Φ i j (x i) (y j) + Φ i j (y i) (x j) - Φ i j (y i) (y j))
        (fun i ↦ CommunicationComplexity.boolSign (β i)) := by
  let s : Fin n → ℝ := fun i ↦ CommunicationComplexity.boolSign (β i)
  have hcell : ∀ i j : Fin n,
      (4 : ℝ) • Φ i j (if β i then y i else x i) (if β j then x j else y j) =
        (Φ i j (x i) (x j) + Φ i j (x i) (y j) + Φ i j (y i) (x j) + Φ i j (y i) (y j)) +
        s i • (Φ i j (x i) (x j) + Φ i j (x i) (y j) - Φ i j (y i) (x j) - Φ i j (y i) (y j)) +
        s j • (-Φ i j (x i) (x j) + Φ i j (x i) (y j) - Φ i j (y i) (x j) + Φ i j (y i) (y j)) +
        (s i * s j) •
          (-Φ i j (x i) (x j) + Φ i j (x i) (y j) + Φ i j (y i) (x j) - Φ i j (y i) (y j)) := by
    intro i j
    cases hbi : β i <;> cases hbj : β j <;>
      simp only [s, hbi, hbj, Bool.false_eq_true, ↓reduceIte,
        CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
        one_mul, mul_one, neg_mul_neg, one_smul, neg_one_smul] <;>
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num] <;>
      simp only [add_smul, one_smul] <;> abel
  have hswap_lin : ∀ ψ : Fin n → Fin n → E,
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s j • ψ i j) =
        ∑ i : Fin n, s i • ∑ j ∈ Finset.univ.erase i, ψ j i := fun ψ ↦ by
    calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s j • ψ i j
        = ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then s j • ψ i j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      _ = ∑ j : Fin n, ∑ i : Fin n, if j ≠ i then s j • ψ i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, s j • ∑ i ∈ Finset.univ.erase j, ψ i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext i; simp [ne_comm]) fun _ _ ↦ rfl
  rw [offDiagBilinearSum_def, Finset.smul_sum]
  simp_rw [Finset.smul_sum, hcell, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hswap_lin]
  simp only [offDiagBilinearSum_def, rademacherQuadChaos_def, s, Finset.sum_add_distrib, smul_add]
  abel

section DecouplingMain

variable {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}

/-- **Four-term symmetrized off-diagonal norm bound**: for mutually independent copies $(X_1, X_2)$
with $X_{1, i} \stackrel{d}{=} X_{2, i}$ and measurable kernels $\Phi_{ij}$ into a second-countable
real seminormed Borel space $E$, every $\theta \in \mathbb{R}$ satisfies
$\mathbb{P}(\|S_n\| \ge \theta) \le 324\,\mathbb{P}(4\|D(X_1, X_2)\| \ge \theta)$. -/
theorem probReal_norm_four_sum_ge_le_324_mul_decoupled
    {X₁ X₂ : Fin n → Ω → α} {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun (Sum.elim X₁ X₂) μ) (hid : ∀ i, IdentDistrib (X₁ i) (X₂ i) μ μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) (θ : ℝ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₁ i ω) +
        offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₂ i ω) +
        offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₁ i ω) +
        offDiagBilinearSum Φ (fun i ↦ X₂ i ω) (fun i ↦ X₂ i ω)‖} ≤
      324 * μ.real {ω | θ ≤ 4 * ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω) (fun i ↦ X₂ i ω)‖} := by
  let Z : Ω → (Fin n ⊕ Fin n → α) := fun ω k ↦ Sum.elim X₁ X₂ k ω
  have hZ_ae : AEMeasurable Z μ :=
    AEMeasurable.of_eval fun k ↦ by
      rcases k with i | i <;> [exact (hid i).aemeasurable_fst; exact (hid i).aemeasurable_snd]
  let ν : Measure (Fin n ⊕ Fin n → α) := μ.map Z
  let xOf : (Fin n ⊕ Fin n → α) → Fin n → α := fun z i ↦ z (Sum.inl i)
  let yOf : (Fin n ⊕ Fin n → α) → Fin n → α := fun z i ↦ z (Sum.inr i)
  have hx_meas : Measurable xOf := Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)
  have hy_meas : Measurable yOf := Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i)
  let mOff := measurable_offDiagBilinearSum_uncurry hΦ
  let FS : (Fin n ⊕ Fin n → α) → E := fun z ↦
    offDiagBilinearSum Φ (xOf z) (xOf z) + offDiagBilinearSum Φ (xOf z) (yOf z) +
      offDiagBilinearSum Φ (yOf z) (xOf z) + offDiagBilinearSum Φ (yOf z) (yOf z)
  have hFS_meas : Measurable FS :=
    (((mOff.comp (hx_meas.prodMk hx_meas)).add (mOff.comp (hx_meas.prodMk hy_meas))).add
      (mOff.comp (hy_meas.prodMk hx_meas))).add (mOff.comp (hy_meas.prodMk hy_meas))
  let Fβ : (Fin n → Bool) → (Fin n ⊕ Fin n → α) → E := fun β z ↦
    offDiagBilinearSum Φ
      (fun i ↦ if β i then yOf z i else xOf z i)
      (fun j ↦ if β j then xOf z j else yOf z j)
  have hFβ_meas : ∀ β, Measurable (Fβ β) := fun β ↦ by
    have hm1 : Measurable (fun z : Fin n ⊕ Fin n → α ↦ fun i ↦
        if β i then yOf z i else xOf z i) :=
      Measurable.of_eval fun i ↦ by
        cases h : β i
        · simpa only [h, Bool.false_eq_true, ↓reduceIte] using measurable_pi_apply (Sum.inl i)
        · simpa only [h, ↓reduceIte] using measurable_pi_apply (Sum.inr i)
    have hm2 : Measurable (fun z : Fin n ⊕ Fin n → α ↦ fun j ↦
        if β j then xOf z j else yOf z j) :=
      Measurable.of_eval fun j ↦ by
        cases h : β j
        · simpa only [h, Bool.false_eq_true, ↓reduceIte] using measurable_pi_apply (Sum.inr j)
        · simpa only [h, ↓reduceIte] using measurable_pi_apply (Sum.inl j)
    exact mOff.comp (hm1.prodMk hm2)
  let AS : Set (Fin n ⊕ Fin n → α) := {z | θ ≤ ‖FS z‖}
  have hAS_meas : MeasurableSet AS :=
    measurableSet_Ici.preimage (continuous_norm.measurable.comp hFS_meas)
  let Aβ : (Fin n → Bool) → Set (Fin n ⊕ Fin n → α) := fun β ↦ {z | θ ≤ 4 * ‖Fβ β z‖}
  have hAβ_meas : ∀ β, MeasurableSet (Aβ β) := fun β ↦
    measurableSet_Ici.preimage
      ((continuous_const.mul continuous_norm).measurable.comp (hFβ_meas β))
  have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg zero_le_two n)
  have hpt : ∀ z : Fin n ⊕ Fin n → α,
      (1 / 324 : ℝ) * (AS.indicator (fun _ ↦ (1 : ℝ)) z) ≤
        ((2 : ℝ) ^ n)⁻¹ * ∑ β : Fin n → Bool, (Aβ β).indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ AS
    · simp only [AS, Set.mem_ofPred_eq] at hz
      rw [Set.indicator_of_mem hz, mul_one]
      let u_z : Fin n → E := fun i ↦ ∑ j ∈ Finset.univ.erase i,
        ((Φ i j (xOf z i) (xOf z j) + Φ i j (xOf z i) (yOf z j) -
            Φ i j (yOf z i) (xOf z j) - Φ i j (yOf z i) (yOf z j)) +
          (-Φ j i (xOf z j) (xOf z i) + Φ j i (xOf z j) (yOf z i) -
            Φ j i (yOf z j) (xOf z i) + Φ j i (yOf z j) (yOf z i)))
      let v_z : Fin n → Fin n → E := fun i j ↦
        -Φ i j (xOf z i) (xOf z j) + Φ i j (xOf z i) (yOf z j) +
          Φ i j (yOf z i) (xOf z j) - Φ i j (yOf z i) (yOf z j)
      have hchaos := cubeExpect_norm_le_norm_add_rademacherQuadChaos (FS z) u_z v_z
      rw [BooleanFunction.cubeExpect_def, Fintype.card_fin,
        show (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
          (@Finset.univ (Fin n → Bool) Pi.instFintype) by
          ext β; simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube]] at hchaos
      have hsum : (∑ β : Fin n → Bool,
          if ‖FS z‖ ≤ ‖FS z + rademacherQuadChaos u_z v_z
            (fun i ↦ CommunicationComplexity.boolSign (β i))‖ then (1 : ℝ) else 0) ≤
          ∑ β : Fin n → Bool, (Aβ β).indicator (fun _ ↦ (1 : ℝ)) z := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        have h4 := four_smul_swapped_offDiag_eq_add_chaos Φ (xOf z) (yOf z) β
        have hn4 : 4 * ‖Fβ β z‖ = ‖(4 : ℝ) • Fβ β z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        dsimp only [FS, Fβ, u_z, v_z] at hn4 h4 ⊢
        rw [← h4, ← hn4]
        split_ifs with hle
        · rw [Set.indicator_of_mem (show z ∈ Aβ β from hz.trans hle)]
        · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      exact hchaos.trans (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum hinv_nn)
    · rw [Set.indicator_of_notMem hz, mul_zero]
      exact mul_nonneg hinv_nn
        (Finset.sum_nonneg fun β _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hint_lhs : Integrable (fun z ↦ (1 / 324 : ℝ) * AS.indicator (fun _ ↦ (1 : ℝ)) z) ν :=
    ((integrable_indicator_iff hAS_meas).mpr integrableOn_const).const_mul _
  have hint_β : ∀ β, Integrable ((Aβ β).indicator (fun _ ↦ (1 : ℝ))) ν := fun β ↦
    (integrable_indicator_iff (hAβ_meas β)).mpr integrableOn_const
  have hint_rhs : Integrable
      (fun z ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ β : Fin n → Bool, (Aβ β).indicator (fun _ ↦ (1 : ℝ)) z) ν :=
    (integrable_finsetSum Finset.univ fun β _ ↦ hint_β β).const_mul _
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) hAS_meas, smul_eq_mul, mul_one,
    integral_const_mul, integral_finsetSum Finset.univ fun β _ ↦ hint_β β] at hint_le
  simp_rw [integral_indicator_const (1 : ℝ) (hAβ_meas _), smul_eq_mul, mul_one] at hint_le
  have hAS_pull : ν.real AS = μ.real {ω | θ ≤ ‖FS (Z ω)‖} := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hZ_ae hAS_meas]; rfl
  have hAβ_pull : ∀ β : Fin n → Bool,
      ν.real (Aβ β) = μ.real {ω | θ ≤ 4 * ‖Fβ (fun _ ↦ false) (Z ω)‖} := fun β ↦ by
    have hpull : ν.real (Aβ β) = μ.real {ω | θ ≤ 4 * ‖Fβ β (Z ω)‖} := by
      rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hZ_ae (hAβ_meas β)]; rfl
    have hswap := identDistrib_swap_sumElim hind hid β
    have hid_F : IdentDistrib (fun ω ↦ Fβ β (Z ω)) (fun ω ↦ Fβ (fun _ ↦ false) (Z ω)) μ μ := by
      simpa [Fβ, xOf, yOf, Z, Function.comp_def] using hswap.comp (hFβ_meas (fun _ ↦ false))
    have hball : MeasurableSet {e : E | θ ≤ 4 * ‖e‖} :=
      measurableSet_Ici.preimage (continuous_const.mul continuous_norm).measurable
    rw [hpull, Measure.real, Measure.real]
    exact congr_arg ENNReal.toReal (hid_F.measure_mem_eq hball)
  simp_rw [hAS_pull, hAβ_pull, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hint_le
  rw [inv_mul_cancel_left₀ (pow_ne_zero n two_ne_zero)] at hint_le
  dsimp only [FS, Fβ, xOf, yOf, Z] at hint_le
  simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hint_le
  linarith

end DecouplingMain

section DecouplingCopies

variable {Ω Ω' α E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}

/-- **de la Peña–Montgomery-Smith Norm Tail Decoupling Inequality** ($\theta / 18$ inner scale):
for mutually independent random variables $X_0, \dots, X_{n - 1} : \Omega \to \alpha$ on a
measure space $(\Omega, \mu)$, mutually independent copies $(X_1, X_2)$ on a probability space
$(\Omega', \mu')$ with $X_{1, i} \stackrel{d}{=} X_i$ and $X_{2, i} \stackrel{d}{=} X_i$,
measurable kernels $\Phi_{ij} : \alpha \times \alpha \to E$ into a second-countable real seminormed
Borel space $E$, and every $\theta \ge 0$,
$\mu.\mathrm{real}\{\omega \mid \theta \le \|\sum_{i \ne j} \Phi_{ij}(X_i(\omega), X_j(\omega))\|\}
\le 978\,\mu'.\mathrm{real}\{\omega' \mid \theta / 18 \le
\|\sum_{i \ne j} \Phi_{ij}(X_{1, i}(\omega'), X_{2, j}(\omega'))\|\}$. -/
theorem probReal_norm_offDiagBilinearSum_ge_le_decoupled
    {X : Fin n → Ω → α} {X₁ X₂ : Fin n → Ω' → α} {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun X μ) (hind' : iIndepFun (Sum.elim X₁ X₂) μ')
    (hid₁ : ∀ i, IdentDistrib (X₁ i) (X i) μ' μ)
    (hid₂ : ∀ i, IdentDistrib (X₂ i) (X i) μ' μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} ≤
      978 * μ'.real {ω' | θ / 18 ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω') (fun i ↦ X₂ i ω')‖} := by
  have hid12 : ∀ i, IdentDistrib (X₁ i) (X₂ i) μ' μ' := fun i ↦ (hid₁ i).trans (hid₂ i).symm
  have hind1 : iIndepFun X₁ μ' := by simpa using hind'.precomp (g := Sum.inl) Sum.inl_injective
  have hind2 : iIndepFun X₂ μ' := by simpa using hind'.precomp (g := Sum.inr) Sum.inr_injective
  let Gdiag : (Fin n → α) → E :=
    (fun p : (Fin n → α) × (Fin n → α) ↦ offDiagBilinearSum Φ p.1 p.2) ∘ fun x ↦ (x, x)
  have hGdiag : Measurable Gdiag :=
    (measurable_offDiagBilinearSum_uncurry hΦ).comp (measurable_id.prodMk measurable_id)
  have hid_D1_X : IdentDistrib (fun ω' ↦ Gdiag (fun i ↦ X₁ i ω'))
      (fun ω ↦ Gdiag (fun i ↦ X i ω)) μ' μ := (IdentDistrib.pi hid₁ hind1 hind).comp hGdiag
  have hid_D1_D2 : IdentDistrib (fun ω' ↦ Gdiag (fun i ↦ X₁ i ω'))
      (fun ω' ↦ Gdiag (fun i ↦ X₂ i ω')) μ' μ' := (IdentDistrib.pi hid12 hind1 hind2).comp hGdiag
  have hind_D12 : IndepFun (fun ω' ↦ Gdiag (fun i ↦ X₁ i ω'))
      (fun ω' ↦ Gdiag (fun i ↦ X₂ i ω')) μ' := by
    classical
    let S₁ : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_map.mp hk1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hk2 with ⟨j, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hae_sum : ∀ k : Fin n ⊕ Fin n, AEMeasurable (Sum.elim X₁ X₂ k) μ' := by
      rintro (i | i) <;> [exact (hid₁ i).aemeasurable_fst; exact (hid₂ i).aemeasurable_fst]
    have hfin := hind'.indepFun_finset₀ S₁ S₂ hdisj hae_sum
    let φ₁ : (∀ k : S₁, α) → E := Gdiag ∘ fun z i ↦
      z ⟨Sum.inl i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (∀ k : S₂, α) → E := Gdiag ∘ fun z i ↦
      z ⟨Sum.inr i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
    have hφ₁ : Measurable φ₁ := hGdiag.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hφ₂ : Measurable φ₂ := hGdiag.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    simpa [φ₁, φ₂, Function.comp_def] using hfin.comp hφ₁ hφ₂
  have hball : MeasurableSet {e : E | θ ≤ ‖e‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have heq_D : μ.real {ω | θ ≤ ‖Gdiag (fun i ↦ X i ω)‖} =
      μ'.real {ω' | θ ≤ ‖Gdiag (fun i ↦ X₁ i ω')‖} := by
    rw [Measure.real, Measure.real]
    exact congr_arg ENNReal.toReal (hid_D1_X.symm.measure_mem_eq hball)
  have hstep1 := probReal_norm_ge_le_three_mul_probReal_norm_add_ge hind_D12 hid_D1_D2 θ
  have hstep2 := probReal_norm_offDiag_diagCopies_ge_le hind' hid12 hΦ (2 * θ / 3)
  have hstep3 := probReal_norm_four_sum_ge_le_324_mul_decoupled hind' hid12 hΦ ((2 * θ / 3) / 3)
  let C : Ω' → E := fun ω' ↦ offDiagBilinearSum Φ (fun i ↦ X₁ i ω') (fun i ↦ X₂ i ω')
  have hm4 : μ'.real {ω' | (2 * θ / 3) / 3 ≤ 4 * ‖C ω'‖} ≤ μ'.real {ω' | θ / 18 ≤ ‖C ω'‖} :=
    measureReal_mono fun ω' hω' ↦ by simp only [Set.mem_ofPred_eq] at hω' ⊢; linarith
  have hm2 : μ'.real {ω' | (2 * θ / 3) / 3 ≤ ‖C ω'‖} ≤ μ'.real {ω' | θ / 18 ≤ ‖C ω'‖} :=
    measureReal_mono fun ω' hω' ↦ by simp only [Set.mem_ofPred_eq] at hω' ⊢; linarith
  dsimp only [Gdiag, Function.comp_def] at heq_D hstep1
  dsimp only [C] at hm4 hm2
  linarith

/-- Single-constant ($C = 978$) specialization of
`ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_decoupled` at inner threshold
$\theta / 978$ for $\theta \ge 0$. -/
theorem probReal_norm_offDiagBilinearSum_ge_le_978_mul_decoupled
    {X : Fin n → Ω → α} {X₁ X₂ : Fin n → Ω' → α} {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun X μ) (hind' : iIndepFun (Sum.elim X₁ X₂) μ')
    (hid₁ : ∀ i, IdentDistrib (X₁ i) (X i) μ' μ)
    (hid₂ : ∀ i, IdentDistrib (X₂ i) (X i) μ' μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} ≤
      978 * μ'.real {ω' | θ / 978 ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X₁ i ω') (fun i ↦ X₂ i ω')‖} := by
  refine (probReal_norm_offDiagBilinearSum_ge_le_decoupled hind hind' hid₁ hid₂ hΦ hθ).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono fun ω' hω' ↦ ?_) (by norm_num))
  simp only [Set.mem_ofPred_eq] at hω' ⊢; linarith

end DecouplingCopies

section DecouplingProd

variable {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace α] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}

private lemma iIndepFun_sumElim_prod {X : Fin n → Ω → α}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) :
    iIndepFun (Sum.elim (fun i (p : Ω × Ω) ↦ X i p.1) (fun i (p : Ω × Ω) ↦ X i p.2))
      (μ.prod μ) := by
  let X' : Fin n → Ω → α := fun i ↦ (hX i).mk (X i)
  have hXX' : ∀ i, X i =ᵐ[μ] X' i := fun i ↦ (hX i).ae_eq_mk
  have hind' : iIndepFun X' μ := hind.congr hXX'
  let Z' : Fin n ⊕ Fin n → Ω × Ω → α := Sum.elim (fun i p ↦ X' i p.1) (fun i p ↦ X' i p.2)
  have hindZ' : iIndepFun Z' (μ.prod μ) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    classical
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ Sum.inl i ∈ S)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun j ↦ Sum.inr j ∈ S)
    have hprod_set : (⋂ k ∈ S, Z' k ⁻¹' sets k) =
        (⋂ i ∈ S₁, X' i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, X' j ⁻¹' sets (Sum.inr j)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_filter,
        Finset.mem_univ, true_and, Z']
      exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
        fun ⟨h1, h2⟩ k hk ↦ by rcases k with i | j; exacts [h1 i hk, h2 j hk]⟩
    have hm1 : μ (⋂ i ∈ S₁, X' i ⁻¹' sets (Sum.inl i)) =
        ∏ i ∈ S₁, μ (X' i ⁻¹' sets (Sum.inl i)) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind') S₁ (sets := fun i ↦ sets (Sum.inl i))
        (fun i hi ↦ hsets (Sum.inl i) (Finset.mem_filter.mp hi).2)
    have hm2 : μ (⋂ j ∈ S₂, X' j ⁻¹' sets (Sum.inr j)) =
        ∏ j ∈ S₂, μ (X' j ⁻¹' sets (Sum.inr j)) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind') S₂ (sets := fun j ↦ sets (Sum.inr j))
        (fun j hj ↦ hsets (Sum.inr j) (Finset.mem_filter.mp hj).2)
    have hsplit : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext k; rcases k with i | j <;> simp [S₁, S₂]
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_map.mp hk1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hk2 with ⟨j, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [hprod_set, Measure.prod_prod, hm1, hm2, hsplit, Finset.prod_union hdisj]
    simp only [Finset.prod_map, Function.Embedding.coeFn_mk]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpre : Z' (Sum.inl i) ⁻¹' sets (Sum.inl i) =
          (X' i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by ext ⟨_, _⟩; simp [Z']
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpre : Z' (Sum.inr j) ⁻¹' sets (Sum.inr j) =
          Set.univ ×ˢ (X' j ⁻¹' sets (Sum.inr j)) := by ext ⟨_, _⟩; simp [Z']
      rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  refine hindZ'.congr ?_
  rintro (i | j)
  · exact (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (hXX' i).symm
  · exact (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (hXX' j).symm

/-- **de la Peña–Montgomery-Smith Norm Tail Decoupling on $\mu \otimes \mu$** ($\theta / 18$ inner
scale): for mutually independent a.e. measurable $X_0, \dots, X_{n - 1} : \Omega \to \alpha$ on a
probability space $(\Omega, \mu)$, measurable kernels $\Phi_{ij} : \alpha \times \alpha \to E$ into
a second-countable real seminormed Borel space $E$, and $\theta \ge 0$, the diagonal bilinear sum
tail is bounded by $978$ times the decoupled product-measure tail at $\theta / 18$. -/
theorem probReal_norm_offDiagBilinearSum_ge_le_prod
    {X : Fin n → Ω → α} {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} ≤
      978 * (μ.prod μ).real {p : Ω × Ω | θ / 18 ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖} := by
  have hid1 : ∀ i, IdentDistrib (fun p : Ω × Ω ↦ X i p.1) (X i) (μ.prod μ) μ := fun i ↦
    ⟨(hX i).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving, hX i, by
      have hm1 : AEMeasurable (X i) ((μ.prod μ).map Prod.fst) := by
        rw [measurePreserving_fst.map_eq]; exact hX i
      rw [show (fun p : Ω × Ω ↦ X i p.1) = X i ∘ Prod.fst from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm1 measurable_fst.aemeasurable,
        measurePreserving_fst.map_eq]⟩
  have hid2 : ∀ i, IdentDistrib (fun p : Ω × Ω ↦ X i p.2) (X i) (μ.prod μ) μ := fun i ↦
    ⟨(hX i).comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving, hX i, by
      have hm2 : AEMeasurable (X i) ((μ.prod μ).map Prod.snd) := by
        rw [measurePreserving_snd.map_eq]; exact hX i
      rw [show (fun p : Ω × Ω ↦ X i p.2) = X i ∘ Prod.snd from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm2 measurable_snd.aemeasurable,
        measurePreserving_snd.map_eq]⟩
  exact probReal_norm_offDiagBilinearSum_ge_le_decoupled hind
    (iIndepFun_sumElim_prod hind hX) hid1 hid2 hΦ hθ

/-- Single-constant ($C = 978$) specialization of
`ProbabilityTheory.probReal_norm_offDiagBilinearSum_ge_le_prod` at inner threshold $\theta / 978$
for $\theta \ge 0$. -/
theorem probReal_norm_offDiagBilinearSum_ge_le_978_mul_prod
    {X : Fin n → Ω → α} {Φ : Fin n → Fin n → α → α → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hΦ : ∀ i j, Measurable (Function.uncurry (Φ i j))) {θ : ℝ} (hθ : 0 ≤ θ) :
    μ.real {ω | θ ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} ≤
      978 * (μ.prod μ).real {p : Ω × Ω | θ / 978 ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖} := by
  refine (probReal_norm_offDiagBilinearSum_ge_le_prod hind hX hΦ hθ).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp ↦ ?_) (by norm_num))
  simp only [Set.mem_ofPred_eq] at hp ⊢; linarith

end DecouplingProd

end BanachDecoupling

/-! ### 5. Domain-Authentic Witnesses and Sharpness of Independence -/

section DecouplingWitnesses

/-- **Nontrivial Euclidean Rademacher decoupling witness**: on $\Omega = \mathrm{Fin}\,2 \to
\mathrm{Bool}$ equipped with the uniform product probability measure, two independent Rademacher
variables and off-diagonal kernels $\Phi_{ij}(x, y) = (x y) e_i$ in $\mathbb{R}^2$ satisfy all
hypotheses of the Banach decoupling theorem with strictly positive diagonal tail probability $1$ at
$\theta = 1$. -/
theorem exists_euclidean_rademacher_offDiagBilinearSum_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → (Fin 2 → Bool) → ℝ)
      (Φ : Fin 2 → Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      iIndepFun X μ ∧ (∀ i, IsSymmetricBernoulli (X i) μ) ∧
      (∀ i j, Measurable (Function.uncurry (Φ i j))) ∧
      μ.real {ω | (1 : ℝ) ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = 1 ∧
      μ.real {ω | (1 : ℝ) ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} ≤
        978 * (μ.prod μ).real {p | (1 : ℝ) / 18 ≤
          ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖} := by
  obtain ⟨μ₀, hprob₀, hunif₀⟩ := exists_isUniformFintype Bool
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ CommunicationComplexity.boolSign (ω i)
  let Φ : Fin 2 → Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ x y ↦
    (x * y) • EuclideanSpace.single i (1 : ℝ)
  have hindX : iIndepFun X μ :=
    iIndepFun_pi (X := fun (_ : Fin 2) b ↦ CommunicationComplexity.boolSign b)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hbern : ∀ i : Fin 2, IsSymmetricBernoulli (X i) μ := fun i ↦ by
    have hb_unif : IsUniformFintype (fun ω : Fin 2 → Bool ↦ ω i) μ := by
      rw [isUniformFintype_iff]
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i
      refine ⟨fun b ↦ hmp.measurable (measurableSet_singleton b), fun b ↦ ?_⟩
      rw [hmp.measure_preimage (measurableSet_singleton b).nullMeasurableSet]
      exact hunif₀.measure_preimage_singleton b
    exact hb_unif.isSymmetricBernoulli_boolSign
  have hΦ_meas : ∀ i j, Measurable (Function.uncurry (Φ i j)) := fun i _ ↦
    ((continuous_fst.mul continuous_snd).smul continuous_const).measurable
  have hnorm_ge : ∀ ω : Fin 2 → Bool,
      (1 : ℝ) ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖ := fun ω ↦ by
    have hval : offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω) =
        (X 0 ω * X 1 ω) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (X 1 ω * X 0 ω) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [offDiagBilinearSum_def, Fin.sum_univ_two]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    have hsq : ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hval]
      simp [X]; norm_num
    nlinarith [norm_nonneg (offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω))]
  have hlhs_one : μ.real {ω | (1 : ℝ) ≤
      ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = 1 := by
    have huniv : {ω : Fin 2 → Bool | (1 : ℝ) ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = Set.univ :=
      Set.eq_univ_of_forall hnorm_ge
    rw [huniv, probReal_univ]
  refine ⟨μ, inferInstance, X, Φ, hindX, hbern, hΦ_meas, hlhs_one, ?_⟩
  exact probReal_norm_offDiagBilinearSum_ge_le_prod hindX
    (fun i ↦ (hbern i).measurable.aemeasurable) hΦ_meas zero_le_one

/-- **Sharpness of mutual independence in Banach decoupling**: for any outer constant $C \in
\mathbb{R}$ and any positive inner divisor $c > 0$, choosing $m$ large and $X_0 = X_1 =
\mathrm{id}$ uniform on $\mathrm{Fin}\,m$ with off-diagonal equality indicator
$\Phi_{0, 1}(x, y) = \mathbf{1}_{x = y}$ ($\Phi_{1, 0} = 0$) makes the diagonal tail probability at
$\theta = 1$ equal to $1$ while $C$ times the decoupled product tail at $1 / c$ is at most
$C / m < 1$. Thus `iIndepFun X μ` cannot be omitted. -/
theorem not_norm_offDiag_decoupling_without_indep (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (m : ℕ) (μ : Measure (Fin (m + 2))) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → Fin (m + 2) → Fin (m + 2))
      (Φ : Fin 2 → Fin 2 → Fin (m + 2) → Fin (m + 2) → ℝ),
      (∀ i, IsUniformFintype (X i) μ) ∧
      (∀ i j, Measurable (Function.uncurry (Φ i j))) ∧
      μ.real {ω | (1 : ℝ) ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = 1 ∧
      C * (μ.prod μ).real {p | (1 : ℝ) / c ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖} <
        μ.real {ω | (1 : ℝ) ≤ ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} := by
  let m : ℕ := Nat.floor |C|
  obtain ⟨μ, hprob, hunif⟩ := exists_isUniformFintype (Fin (m + 2))
  let X : Fin 2 → Fin (m + 2) → Fin (m + 2) := fun _ ω ↦ ω
  let Φ : Fin 2 → Fin 2 → Fin (m + 2) → Fin (m + 2) → ℝ := fun i j x y ↦
    if i = 0 ∧ j = 1 ∧ x = y then 1 else 0
  have hΦ_meas : ∀ i j, Measurable (Function.uncurry (Φ i j)) := fun _ _ ↦ measurable_of_finite _
  have heval : ∀ a b : Fin (m + 2),
      offDiagBilinearSum Φ (fun _ ↦ a) (fun _ ↦ b) = if a = b then 1 else 0 := fun a b ↦ by
    rw [offDiagBilinearSum_def, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]; simp [Φ]
  have hlhs : μ.real {ω | (1 : ℝ) ≤
      ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = 1 := by
    have huniv : {ω : Fin (m + 2) | (1 : ℝ) ≤
        ‖offDiagBilinearSum Φ (fun i ↦ X i ω) (fun i ↦ X i ω)‖} = Set.univ := by
      ext ω; simp [X, heval]
    rw [huniv, probReal_univ]
  have hdiag_sub : {p : Fin (m + 2) × Fin (m + 2) | (1 : ℝ) / c ≤
      ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖} ⊆
      {p : Fin (m + 2) × Fin (m + 2) | p.1 = p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, X, heval] at hp ⊢
    by_contra hne
    simp only [hne, ↓reduceIte, norm_zero] at hp
    linarith [div_pos zero_lt_one hc]
  have hdiag_meas : (μ.prod μ).real {p : Fin (m + 2) × Fin (m + 2) | p.1 = p.2} =
      ((m + 2 : ℕ) : ℝ)⁻¹ := by
    have hunion : {p : Fin (m + 2) × Fin (m + 2) | p.1 = p.2} =
        ⋃ a : Fin (m + 2), ({a} : Set (Fin (m + 2))) ×ˢ ({a} : Set (Fin (m + 2))) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hdisj : Pairwise fun a b : Fin (m + 2) ↦
        Disjoint (({a} : Set (Fin (m + 2))) ×ˢ ({a} : Set (Fin (m + 2))))
          (({b} : Set (Fin (m + 2))) ×ˢ ({b} : Set (Fin (m + 2)))) :=
      fun a b hab ↦ Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.1.symm.trans hb.1)
    have hm_single : ∀ a : Fin (m + 2),
        (μ.prod μ) (({a} : Set (Fin (m + 2))) ×ˢ ({a} : Set (Fin (m + 2)))) =
          (((m + 2 : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := fun a ↦ by
      rw [Measure.prod_prod]
      have ha : μ ({a} : Set (Fin (m + 2))) = ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
        simpa [Fintype.card_fin] using hunif.measure_preimage_singleton a
      rw [ha, sq]
    have hm_tot : (μ.prod μ) {p : Fin (m + 2) × Fin (m + 2) | p.1 = p.2} =
        ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [hunion, measure_iUnion hdisj
        (fun a ↦ (measurableSet_singleton a).prod (measurableSet_singleton a)), tsum_fintype]
      simp_rw [hm_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq,
        ← mul_assoc]
      have hne0 : ((m + 2 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
    rw [Measure.real, hm_tot, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  let pDec : ℝ := (μ.prod μ).real {p | (1 : ℝ) / c ≤
    ‖offDiagBilinearSum Φ (fun i ↦ X i p.1) (fun i ↦ X i p.2)‖}
  have hrhs_le : pDec ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
    (measureReal_mono hdiag_sub).trans_eq hdiag_meas
  have hpDec_nn : 0 ≤ pDec := measureReal_nonneg
  refine ⟨m, μ, hprob, X, Φ, fun _ ↦ hunif, hΦ_meas, hlhs, ?_⟩
  rw [hlhs]
  rcases le_or_gt C 0 with hC0 | hC_pos
  · nlinarith
  · have hC_lt : C < ((m + 2 : ℕ) : ℝ) := by
      have hfl : |C| < (m : ℝ) + 1 := Nat.lt_floor_add_one |C|
      rw [abs_of_pos hC_pos] at hfl
      push_cast; linarith
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    calc C * pDec ≤ C * ((m + 2 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrhs_le hC_pos.le
      _ < ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_right hC_lt (inv_pos.mpr hm_pos)
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'

end DecouplingWitnesses

end ProbabilityTheory
