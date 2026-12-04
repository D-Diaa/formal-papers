module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Greedy Ground-State and Free-Energy Lower Bounds for the Sherrington–Kirkpatrick Model

This module formalizes the sequential greedy spin construction and the resulting finite-volume
lower bounds on the expected ground-state energy and quenched free energy of the
Sherrington–Kirkpatrick (SK) spin glass on `Fin N → Bool` (Dominguez and Mourrat, *Statistical
Mechanics of Mean-Field Disordered Systems: A Hamilton–Jacobi Approach*, EMS, 2024, Exercises 6.1
and 6.3).

Given a coupling array `g : Fin N × Fin N → ℝ`, `PaperLib.ProbabilityTheory.skGreedyConfig`
assigns spins recursively by aligning each added coordinate `Fin.last n` with the sign of its
cross-field interaction against the preceding `n` spins. Splitting `skCouplingMeasure (n + 1)` into
the product of `skCouplingMeasure n` and an independent border Gaussian law yields the exact
finite-volume identities
$\int \sum_{i, j} g_{ij}\,\sigma^{\mathrm{greedy}}_i(g)\,\sigma^{\mathrm{greedy}}_j(g)
\,\mathrm{d}\gamma^{\otimes N^2}(g) = \frac{2}{\sqrt{\pi}} \sum_{k=1}^{N-1} \sqrt{k}$ and
$\int H_N\bigl(g, \sigma^{\mathrm{greedy}}(g)\bigr)\,\mathrm{d}\gamma^{\otimes N^2}(g) =
\sqrt{\frac{2}{\pi N}} \sum_{k=1}^{N-1} \sqrt{k}$.
Combined with the elementary lower bound $\frac{2}{3} M^{3/2} \le \sum_{k=1}^M \sqrt{k}$ and the
zero-temperature sandwich relating `skGroundStateEnergy` and `skQuenchedFreeEnergy`, this yields
explicit non-asymptotic lower bounds valid for every finite system size $N \ge 1$, inverse
temperature $\beta \ge 0$, and arbitrary external field $h \in \mathbb{R}$, together with rescaled
specializations at $\beta / \sqrt{2}$.

## Main declarations

- `PaperLib.ProbabilityTheory.skGreedyConfig`: sequential greedy spin assignment
  `(Fin N × Fin N → ℝ) → Fin N → Bool`, with `skGreedyConfig_zero`, `skGreedyConfig_def`,
  `skGreedyConfig_castSucc`, `skGreedyConfig_last`, and `measurable_skGreedyConfig`.
- `PaperLib.ProbabilityTheory.sum_isingSpin_lastCases`,
  `PaperLib.ProbabilityTheory.sum_isingSpin_skGreedyConfig_succ`: exact border quadratic
  decompositions on `Fin (n + 1) × Fin (n + 1)`.
- `PaperLib.ProbabilityTheory.integral_sum_skGreedyConfig`,
  `PaperLib.ProbabilityTheory.skHamiltonian_skGreedyConfig_integral`: exact Gaussian expectations of
  the unnormalized greedy quadratic form and `skHamiltonian g (skGreedyConfig N g)`.
- `PaperLib.ProbabilityTheory.two_div_three_mul_rpow_le_sum_sqrt`: elementary inequality
  $(2/3)\,M^{3/2} \le \sum_{k=1}^M \sqrt{k}$ for every $M \in \mathbb{N}$.
- `PaperLib.ProbabilityTheory.skRandomGroundStateEnergy`,
  `PaperLib.ProbabilityTheory.skGroundStateEnergy`: per-spin random and expected SK ground-state
  energies, with exact evaluations at $N = 0, 1, 2$ (`skGroundStateEnergy_zero_size`,
  `skGroundStateEnergy_one`, `skGroundStateEnergy_two`), strict suboptimality of `skGreedyConfig`
  at $N = 3$ (`exists_skHamiltonian_skGreedyConfig_lt_three`), and the greedy lower bounds
  `skGroundStateEnergy_ge_sum_sqrt` and `skGroundStateEnergy_ge_greedy`.
- `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_neg_beta`,
  `PaperLib.ProbabilityTheory.skPartition_zero_field_le`,
  `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_zero_field_le`,
  `PaperLib.ProbabilityTheory.abs_mul_skGroundStateEnergy_le_skQuenchedFreeEnergy`,
  `PaperLib.ProbabilityTheory.mul_skGroundStateEnergy_le_skQuenchedFreeEnergy`,
  `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_le_mul_skGroundStateEnergy_add_log_two`,
  `PaperLib.ProbabilityTheory.exists_neg_beta_not_skQuenchedFreeEnergy_le`: disorder sign
  symmetry, external-field monotonicity, zero-temperature free-energy sandwich, and sharpness of
  $0 \le \beta$ in the upper sandwich bound.
- `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_ge_greedy`,
  `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_field_ge_greedy`,
  `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_div_sqrt_two_ge`,
  `PaperLib.ProbabilityTheory.skQuenchedFreeEnergy_div_sqrt_two_field_ge`: explicit finite-volume
  greedy lower bounds on `skQuenchedFreeEnergy`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sequential greedy spin configuration and quadratic border decomposition -/

section GreedyConfig

/-- Sequential greedy Ising spin assignment on `Fin N → Bool` associated with a coupling array
`g : Fin N × Fin N → ℝ`: defined recursively on `N` by aligning each added coordinate `Fin.last n`
with the nonnegativity of its cross-field interaction against the greedy assignment on the first
`n` coordinates. -/
noncomputable def skGreedyConfig : (N : ℕ) → (Fin N × Fin N → ℝ) → Fin N → Bool
  | 0, _ => Fin.elim0
  | n + 1, g =>
    let σ' := skGreedyConfig n (fun p : Fin n × Fin n ↦ g (p.1.castSucc, p.2.castSucc))
    let L := ∑ i : Fin n,
      (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) * isingSpin (σ' i)
    Fin.lastCases (decide (0 ≤ L)) σ'

/-- At system size `N = 0`, `skGreedyConfig 0 g` is the unique empty configuration `Fin.elim0`. -/
@[simp, grind =] theorem skGreedyConfig_zero (g : Fin 0 × Fin 0 → ℝ) :
    skGreedyConfig 0 g = Fin.elim0 := by rfl

/-- Recursive unfolding of `skGreedyConfig (n + 1) g` via `Fin.lastCases`. -/
theorem skGreedyConfig_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    skGreedyConfig (n + 1) g =
      Fin.lastCases
        (decide (0 ≤ ∑ i : Fin n,
          (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) *
            isingSpin (skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc)) i)))
        (skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc))) := by rfl

/-- On `Fin.castSucc i`, `skGreedyConfig (n + 1) g` restricts to `skGreedyConfig n` on the top-left
`n × n` principal subarray of `g`. -/
@[simp, grind =] theorem skGreedyConfig_castSucc (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ)
    (i : Fin n) :
    skGreedyConfig (n + 1) g i.castSucc =
      skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc)) i := by
  rw [skGreedyConfig_def]
  exact Fin.lastCases_castSucc i

/-- On `Fin.last n`, `skGreedyConfig (n + 1) g` chooses `decide (0 ≤ L)` where `L` is the
cross-field exerted by the first `n` greedy spins. -/
@[simp, grind =] theorem skGreedyConfig_last (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    skGreedyConfig (n + 1) g (Fin.last n) =
      decide (0 ≤ ∑ i : Fin n,
        (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) *
          isingSpin (skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc)) i)) := by
  rw [skGreedyConfig_def]
  exact Fin.lastCases_last

/-- At system size `N = 1`, the single greedy spin at index `0` is `true` (`+1`). -/
@[simp, grind =] theorem skGreedyConfig_one_zero (g : Fin 1 × Fin 1 → ℝ) :
    skGreedyConfig 1 g 0 = true := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, skGreedyConfig_last 0 g]
  simp

/-- Aligning an Ising spin `decide (0 ≤ x)` with a real field `x` produces `|x|`. -/
theorem isingSpin_decide_nonneg_mul (x : ℝ) : isingSpin (decide (0 ≤ x)) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_neg (not_le.mp hx)]

/-- **Quadratic border decomposition on `Fin (n + 1) × Fin (n + 1)`**: for any coupling array
`g : Fin (n + 1) × Fin (n + 1) → ℝ`, last spin `b : Bool`, and prefix configuration
`σ' : Fin n → Bool`, the quadratic form $\sum_{p} g_p s(\sigma_{p_1}) s(\sigma_{p_2})$ of
`σ = Fin.lastCases b σ'` splits into the `n × n` inner sum, the linear cross-field paired with
`isingSpin b`, and the diagonal entry `g (Fin.last n, Fin.last n)`. -/
theorem sum_isingSpin_lastCases (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ)
    (b : Bool) (σ' : Fin n → Bool) :
    (∑ p : Fin (n + 1) × Fin (n + 1),
        g p * isingSpin (Fin.lastCases b σ' p.1) * isingSpin (Fin.lastCases b σ' p.2)) =
      (∑ p : Fin n × Fin n,
          g (p.1.castSucc, p.2.castSucc) * isingSpin (σ' p.1) * isingSpin (σ' p.2)) +
        isingSpin b *
          (∑ i : Fin n,
            (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) * isingSpin (σ' i)) +
        g (Fin.last n, Fin.last n) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦
    g (p.1.castSucc, p.2.castSucc) * isingSpin (σ' p.1) * isingSpin (σ' p.2)), Finset.mul_sum]
  have hdiag : g (Fin.last n, Fin.last n) * isingSpin b * isingSpin b =
      g (Fin.last n, Fin.last n) := by
    linear_combination g (Fin.last n, Fin.last n) * isingSpin_sq b
  have hcross : (∑ i : Fin n, g (i.castSucc, Fin.last n) * isingSpin (σ' i) * isingSpin b) +
      (∑ i : Fin n, g (Fin.last n, i.castSucc) * isingSpin b * isingSpin (σ' i)) =
      ∑ i : Fin n, isingSpin b *
        ((g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) * isingSpin (σ' i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag]; linarith [hcross]

/-- **Greedy step identity**: under `skGreedyConfig (n + 1) g`, the quadratic form increments the
`n`-spin greedy quadratic form by the absolute cross-field plus `g (Fin.last n, Fin.last n)`. -/
theorem sum_isingSpin_skGreedyConfig_succ (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    (∑ p : Fin (n + 1) × Fin (n + 1),
        g p * isingSpin (skGreedyConfig (n + 1) g p.1) *
          isingSpin (skGreedyConfig (n + 1) g p.2)) =
      (∑ p : Fin n × Fin n,
          g (p.1.castSucc, p.2.castSucc) *
            isingSpin (skGreedyConfig n (fun q ↦ g (q.1.castSucc, q.2.castSucc)) p.1) *
            isingSpin (skGreedyConfig n (fun q ↦ g (q.1.castSucc, q.2.castSucc)) p.2)) +
        |∑ i : Fin n, (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) *
            isingSpin (skGreedyConfig n (fun q ↦ g (q.1.castSucc, q.2.castSucc)) i)| +
        g (Fin.last n, Fin.last n) := by
  rw [skGreedyConfig_def, sum_isingSpin_lastCases, isingSpin_decide_nonneg_mul]

/-- Measurability of the sequential greedy spin map `skGreedyConfig N`. -/
theorem measurable_skGreedyConfig (N : ℕ) : Measurable (skGreedyConfig N) := by
  induction N with
  | zero => exact measurable_pi_iff.mpr fun i ↦ i.elim0
  | succ n ih =>
    have hproj : Measurable (fun (g : Fin (n + 1) × Fin (n + 1) → ℝ) (p : Fin n × Fin n) ↦
        g (p.1.castSucc, p.2.castSucc)) :=
      measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1.castSucc, p.2.castSucc)
    have hσ' := ih.comp hproj
    have hspin (i : Fin n) : Measurable (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
        isingSpin (skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc)) i)) :=
      (Measurable.of_discrete (f := isingSpin)).comp ((measurable_pi_apply i).comp hσ')
    have hL : Measurable (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
        ∑ i : Fin n, (g (i.castSucc, Fin.last n) + g (Fin.last n, i.castSucc)) *
          isingSpin (skGreedyConfig n (fun p ↦ g (p.1.castSucc, p.2.castSucc)) i)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply (i.castSucc, Fin.last n)).add
          (measurable_pi_apply (Fin.last n, i.castSucc))).mul (hspin i)
    have hdec : Measurable (fun x : ℝ ↦ decide (0 ≤ x)) := by
      have heq : (fun x : ℝ ↦ decide (0 ≤ x)) = fun x : ℝ ↦ if 0 ≤ x then true else false := by
        ext x; by_cases hx : 0 ≤ x <;> simp [hx]
      exact heq ▸ Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ fun i ↦ ?_)
    · simpa only [skGreedyConfig_last, Function.comp_def] using hdec.comp hL
    · simpa only [skGreedyConfig_castSucc, Function.comp_def] using (measurable_pi_apply i).comp hσ'

end GreedyConfig

/-! ### 2. Exact Gaussian expectation of the greedy spin configuration -/

section GreedyExpectation

private abbrev BorderIdx (n : ℕ) : Type := (Fin n ⊕ Fin n) ⊕ Unit

private def borderSplitEquiv (n : ℕ) :
    (Fin n × Fin n) ⊕ BorderIdx n ≃ Fin (n + 1) × Fin (n + 1) where
  toFun
    | .inl (i, j) => (i.castSucc, j.castSucc)
    | .inr (.inl (.inl i)) => (i.castSucc, Fin.last n)
    | .inr (.inl (.inr j)) => (Fin.last n, j.castSucc)
    | .inr (.inr ()) => (Fin.last n, Fin.last n)
  invFun p :=
    Fin.lastCases
      (Fin.lastCases (.inr (.inr ())) (fun j ↦ .inr (.inl (.inr j))) p.2)
      (fun i ↦ Fin.lastCases (.inr (.inl (.inl i))) (fun j ↦ .inl (i, j)) p.2)
      p.1
  left_inv x := by
    rcases x with ⟨i, j⟩ | ((i | j) | ⟨⟩) <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> simp

private noncomputable def borderMeasure (n : ℕ) : Measure (BorderIdx n → ℝ) :=
  Measure.pi fun _ : BorderIdx n ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureBorderMeasure (n : ℕ) :
    IsProbabilityMeasure (borderMeasure n) := by
  unfold borderMeasure; infer_instance

private abbrev SplitDom (n : ℕ) : Type := (Fin n × Fin n) ⊕ BorderIdx n

private noncomputable def skCouplingSplitEquiv (n : ℕ) :
    ((Fin n × Fin n → ℝ) × (BorderIdx n → ℝ)) ≃ᵐ (Fin (n + 1) × Fin (n + 1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SplitDom n ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) × Fin (n + 1) ↦ ℝ) (borderSplitEquiv n))

private lemma measurePreserving_skCouplingSplitEquiv (n : ℕ) :
    MeasurePreserving (skCouplingSplitEquiv n)
      ((skCouplingMeasure n).prod (borderMeasure n)) (skCouplingMeasure (n + 1)) := by
  unfold skCouplingSplitEquiv borderMeasure
  rw [skCouplingMeasure_def n, skCouplingMeasure_def (n + 1), MeasurableEquiv.coe_trans]
  exact (measurePreserving_piCongrLeft
    (fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1) (borderSplitEquiv n)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : SplitDom n ↦ gaussianReal 0 1))

private lemma skCouplingSplitEquiv_apply (n : ℕ) (g₀ : Fin n × Fin n → ℝ) (b : BorderIdx n → ℝ)
    (x : SplitDom n) :
    skCouplingSplitEquiv n (g₀, b) (borderSplitEquiv n x) =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : SplitDom n ↦ ℝ)).symm (g₀, b) x := by
  unfold skCouplingSplitEquiv
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]

private lemma skCouplingSplitEquiv_castSucc_castSucc (n : ℕ)
    (g₀ : Fin n × Fin n → ℝ) (b : BorderIdx n → ℝ) (i j : Fin n) :
    skCouplingSplitEquiv n (g₀, b) (i.castSucc, j.castSucc) = g₀ (i, j) :=
  skCouplingSplitEquiv_apply n g₀ b (.inl (i, j))

private lemma skCouplingSplitEquiv_castSucc_last (n : ℕ)
    (g₀ : Fin n × Fin n → ℝ) (b : BorderIdx n → ℝ) (i : Fin n) :
    skCouplingSplitEquiv n (g₀, b) (i.castSucc, Fin.last n) = b (.inl (.inl i)) :=
  skCouplingSplitEquiv_apply n g₀ b (.inr (.inl (.inl i)))

private lemma skCouplingSplitEquiv_last_castSucc (n : ℕ)
    (g₀ : Fin n × Fin n → ℝ) (b : BorderIdx n → ℝ) (j : Fin n) :
    skCouplingSplitEquiv n (g₀, b) (Fin.last n, j.castSucc) = b (.inl (.inr j)) :=
  skCouplingSplitEquiv_apply n g₀ b (.inr (.inl (.inr j)))

private lemma skCouplingSplitEquiv_last_last (n : ℕ)
    (g₀ : Fin n × Fin n → ℝ) (b : BorderIdx n → ℝ) :
    skCouplingSplitEquiv n (g₀, b) (Fin.last n, Fin.last n) = b (.inr ()) :=
  skCouplingSplitEquiv_apply n g₀ b (.inr (.inr ()))

private lemma hasLaw_sum_mul_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] {emb : ι → κ} (hemb : Function.Injective emb)
    {g : κ → Ω → ℝ} (hind : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 1) P)
    (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i : ι, c i * g (emb i) ω)
      (gaussianReal 0 ((∑ i : ι, (c i) ^ 2).toNNReal)) P := by
  have hm : ∀ i : ι, AEMeasurable (fun ω ↦ c i * g (emb i) ω) P :=
    fun i ↦ (hlaw (emb i)).aemeasurable.const_mul (c i)
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm i,
    Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hind' : iIndepFun (fun i ω ↦ c i * g (emb i) ω) P :=
    (hind.precomp hemb).comp (fun i x ↦ c i * x) fun _ ↦ measurable_const_mul _
  rw [congr_fun (hind'.charFun_map_fun_sum_eq_prod hm) t, Finset.prod_apply, charFun_gaussianReal]
  have hterm : ∀ i : ι, charFun (P.map (fun ω ↦ c i * g (emb i) ω)) t =
      Complex.exp (-(((c i) ^ 2 : ℝ) * (t : ℂ) ^ 2 / 2)) := fun i ↦ by
    have hmap : P.map (fun ω ↦ c i * g (emb i) ω) = (gaussianReal 0 1).map (fun x ↦ c i * x) := by
      change P.map ((fun x ↦ c i * x) ∘ g (emb i)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        (hlaw (emb i)).aemeasurable, (hlaw (emb i)).map_eq]
    rw [hmap, gaussianReal_map_const_mul, charFun_gaussianReal]
    simp [mul_zero, sq]
  simp_rw [hterm, ← Complex.exp_sum, Finset.sum_neg_distrib]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, neg_inj,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  push_cast
  rfl

private lemma integral_abs_border_crossField (n : ℕ) (s : Fin n → Bool) :
    (∫ b, |∑ i : Fin n, (b (.inl (.inl i)) + b (.inl (.inr i))) * isingSpin (s i)|
        ∂borderMeasure n) =
      (2 / Real.sqrt Real.pi) * Real.sqrt (n : ℝ) := by
  let c : Fin n ⊕ Fin n → ℝ := fun k ↦ isingSpin (s (Sum.elim id id k))
  have hind : iIndepFun (fun (idx : BorderIdx n) (b : BorderIdx n → ℝ) ↦ b idx)
      (borderMeasure n) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (idx : BorderIdx n) :
      HasLaw (fun b : BorderIdx n → ℝ ↦ b idx) (gaussianReal 0 1) (borderMeasure n) := by
    refine ⟨(measurable_pi_apply idx).aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun _ : BorderIdx n ↦ gaussianReal 0 1) idx).map_eq
  have hlaw := hasLaw_sum_mul_stdGaussian (emb := (Sum.inl : Fin n ⊕ Fin n → BorderIdx n))
    Sum.inl_injective hind hcoord c
  have hsum_eq (b : BorderIdx n → ℝ) :
      (∑ i : Fin n, (b (.inl (.inl i)) + b (.inl (.inr i))) * isingSpin (s i)) =
        ∑ k : Fin n ⊕ Fin n, c k * b (.inl k) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c, Sum.elim_inl, Sum.elim_inr, id_eq]; ring
  have hvar : (∑ k : Fin n ⊕ Fin n, (c k) ^ 2) = 2 * (n : ℝ) := by
    have hsq : ∀ k : Fin n ⊕ Fin n, (c k) ^ 2 = 1 := fun _ ↦ isingSpin_sq _
    simp_rw [hsq]; rw [Fintype.sum_sum_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  rw [hvar] at hlaw; simp_rw [hsum_eq]
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable
  simp only [Function.comp_apply] at hint
  rw [hint, TauCeti.Probability.integral_abs_gaussianReal,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (n : ℝ)),
    show (2 : ℝ) * (2 * (n : ℝ)) / Real.pi = (4 * (n : ℝ)) / Real.pi by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  ring

private lemma integrable_eval_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ g p) (skCouplingMeasure N) := by
  rw [skCouplingMeasure_def]
  exact ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p)).integrable le_rfl

private lemma integrable_eval_borderMeasure (n : ℕ) (idx : BorderIdx n) :
    Integrable (fun b : BorderIdx n → ℝ ↦ b idx) (borderMeasure n) :=
  ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : BorderIdx n ↦ gaussianReal 0 1) idx)).integrable le_rfl

private lemma integral_diag_borderMeasure (n : ℕ) :
    (∫ b, b (.inr ()) ∂borderMeasure n) = 0 := by
  unfold borderMeasure
  have hmp := measurePreserving_eval (fun _ : BorderIdx n ↦ gaussianReal 0 1) (.inr ())
  simpa [hmp.map_eq, integral_id_gaussianReal] using
    (integral_map (μ := Measure.pi fun _ : BorderIdx n ↦ gaussianReal 0 1)
      hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm

/-- Integrability of the unnormalized greedy quadratic form under `skCouplingMeasure N`. -/
theorem integrable_sum_skGreedyConfig (N : ℕ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦
      ∑ p : Fin N × Fin N,
        g p * isingSpin (skGreedyConfig N g p.1) * isingSpin (skGreedyConfig N g p.2))
      (skCouplingMeasure N) := by
  have hmeas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      ∑ p : Fin N × Fin N,
        g p * isingSpin (skGreedyConfig N g p.1) * isingSpin (skGreedyConfig N g p.2)) := by
    refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
    have h1 := (Measurable.of_discrete (f := isingSpin)).comp
      ((measurable_pi_apply p.1).comp (measurable_skGreedyConfig N))
    have h2 := (Measurable.of_discrete (f := isingSpin)).comp
      ((measurable_pi_apply p.2).comp (measurable_skGreedyConfig N))
    exact ((measurable_pi_apply p).mul h1).mul h2
  have hdom : Integrable (fun g : Fin N × Fin N → ℝ ↦ ∑ p : Fin N × Fin N, |g p|)
      (skCouplingMeasure N) :=
    integrable_finsetSum Finset.univ fun p _ ↦ (integrable_eval_skCoupling N p).norm
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
    Finset.sum_congr rfl fun p _ ↦ by simp [abs_mul, abs_isingSpin]

/-- Integrability of `g ↦ skHamiltonian g (skGreedyConfig N g)` under `skCouplingMeasure N`. -/
theorem integrable_skHamiltonian_skGreedyConfig (N : ℕ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ skHamiltonian g (skGreedyConfig N g))
      (skCouplingMeasure N) := by
  simp_rw [skHamiltonian_def]
  exact (integrable_sum_skGreedyConfig N).const_mul _

private lemma sum_Ico_one_sqrt_succ (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 (n + 1), Real.sqrt (k : ℝ)) =
      (∑ k ∈ Finset.Ico 1 n, Real.sqrt (k : ℝ)) + Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Finset.sum_Ico_succ_top hn (fun k ↦ Real.sqrt (k : ℝ))

/-- **Exact expectation of the unnormalized SK greedy quadratic form** (Dominguez–Mourrat,
Exercise 6.1): for every $N \in \mathbb{N}$,
$$
\int \sum_{p \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N}
  g_p\,s\bigl(\sigma^{\mathrm{greedy}}_N(g)_{p_1}\bigr)\,
  s\bigl(\sigma^{\mathrm{greedy}}_N(g)_{p_2}\bigr)\,\mathrm{d}\gamma^{\otimes N^2}(g)
  = \frac{2}{\sqrt{\pi}} \sum_{k=1}^{N-1} \sqrt{k}.
$$ -/
theorem integral_sum_skGreedyConfig (N : ℕ) :
    (∫ g, (∑ p : Fin N × Fin N,
        g p * isingSpin (skGreedyConfig N g p.1) * isingSpin (skGreedyConfig N g p.2))
      ∂skCouplingMeasure N) =
      (2 / Real.sqrt Real.pi) * ∑ k ∈ Finset.Ico 1 N, Real.sqrt (k : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let F_n (g₀ : Fin n × Fin n → ℝ) : ℝ :=
      ∑ p : Fin n × Fin n,
        g₀ p * isingSpin (skGreedyConfig n g₀ p.1) * isingSpin (skGreedyConfig n g₀ p.2)
    let L (s : Fin n → Bool) (b : BorderIdx n → ℝ) : ℝ :=
      ∑ i : Fin n, (b (.inl (.inl i)) + b (.inl (.inr i))) * isingSpin (s i)
    rw [← (measurePreserving_skCouplingSplitEquiv n).integral_comp']
    have hdecomp (q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ)) :
        (∑ p : Fin (n + 1) × Fin (n + 1),
            skCouplingSplitEquiv n q p *
              isingSpin (skGreedyConfig (n + 1) (skCouplingSplitEquiv n q) p.1) *
              isingSpin (skGreedyConfig (n + 1) (skCouplingSplitEquiv n q) p.2)) =
          (F_n q.1 + |L (skGreedyConfig n q.1) q.2|) + q.2 (.inr ()) := by
      rcases q with ⟨g₀, b⟩
      rw [sum_isingSpin_skGreedyConfig_succ]
      have hrestr : (fun r : Fin n × Fin n ↦
          skCouplingSplitEquiv n (g₀, b) (r.1.castSucc, r.2.castSucc)) = g₀ := by
        ext ⟨i, j⟩
        exact skCouplingSplitEquiv_castSucc_castSucc n g₀ b i j
      simp_rw [hrestr, skCouplingSplitEquiv_castSucc_castSucc, skCouplingSplitEquiv_castSucc_last,
        skCouplingSplitEquiv_last_castSucc, skCouplingSplitEquiv_last_last]
      rfl
    simp_rw [hdecomp]
    have hint1 : Integrable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦ F_n q.1)
        ((skCouplingMeasure n).prod (borderMeasure n)) := by
      have hf := integrable_sum_skGreedyConfig n
      exact ((measurePreserving_fst
        (μ := skCouplingMeasure n) (ν := borderMeasure n)).integrable_comp
          hf.aestronglyMeasurable).mpr hf
    have hint2 : Integrable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
        |L (skGreedyConfig n q.1) q.2|)
        ((skCouplingMeasure n).prod (borderMeasure n)) := by
      have hmeas : Measurable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
          |L (skGreedyConfig n q.1) q.2|) := by
        refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
        have hb1 : Measurable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
            q.2 (.inl (.inl i))) :=
          (measurable_pi_apply (Sum.inl (Sum.inl i)) :
            Measurable fun b : BorderIdx n → ℝ ↦ b (.inl (.inl i))).comp measurable_snd
        have hb2 : Measurable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
            q.2 (.inl (.inr i))) :=
          (measurable_pi_apply (Sum.inl (Sum.inr i)) :
            Measurable fun b : BorderIdx n → ℝ ↦ b (.inl (.inr i))).comp measurable_snd
        have hs : Measurable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
            isingSpin (skGreedyConfig n q.1 i)) :=
          (Measurable.of_discrete (f := isingSpin)).comp
            ((measurable_pi_apply i).comp ((measurable_skGreedyConfig n).comp measurable_fst))
        exact (hb1.add hb2).mul hs
      have hdom_b : Integrable (fun b : BorderIdx n → ℝ ↦
          ∑ i : Fin n, (|b (.inl (.inl i))| + |b (.inl (.inr i))|)) (borderMeasure n) :=
        integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_eval_borderMeasure n (.inl (.inl i))).norm.add
            (integrable_eval_borderMeasure n (.inl (.inr i))).norm
      have hdom : Integrable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦
          ∑ i : Fin n, (|q.2 (.inl (.inl i))| + |q.2 (.inl (.inr i))|))
          ((skCouplingMeasure n).prod (borderMeasure n)) :=
        ((measurePreserving_snd (μ := skCouplingMeasure n) (ν := borderMeasure n)).integrable_comp
          hdom_b.aestronglyMeasurable).mpr hdom_b
      refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_isingSpin, mul_one]
      exact abs_add_le _ _
    have hint3 : Integrable (fun q : (Fin n × Fin n → ℝ) × (BorderIdx n → ℝ) ↦ q.2 (.inr ()))
        ((skCouplingMeasure n).prod (borderMeasure n)) := by
      have hb := integrable_eval_borderMeasure n (.inr ())
      exact ((measurePreserving_snd
        (μ := skCouplingMeasure n) (ν := borderMeasure n)).integrable_comp
          hb.aestronglyMeasurable).mpr hb
    rw [integral_add (hint1.fun_add hint2) hint3, integral_add hint1 hint2]
    have hi1 : (∫ q, F_n q.1 ∂(skCouplingMeasure n).prod (borderMeasure n)) =
        ∫ g₀, F_n g₀ ∂skCouplingMeasure n := by rw [integral_prod _ hint1]; simp
    have hi2 : (∫ q, |L (skGreedyConfig n q.1) q.2|
        ∂(skCouplingMeasure n).prod (borderMeasure n)) =
        (2 / Real.sqrt Real.pi) * Real.sqrt (n : ℝ) := by
      rw [integral_prod _ hint2]; dsimp only [L]; simp_rw [integral_abs_border_crossField]; simp
    have hi3 : (∫ q, q.2 (.inr ()) ∂(skCouplingMeasure n).prod (borderMeasure n)) = 0 := by
      rw [integral_prod _ hint3]; dsimp only; simp_rw [integral_diag_borderMeasure]; simp
    rw [hi1, ih, hi2, hi3, add_zero, sum_Ico_one_sqrt_succ, mul_add]

/-- **Exact expectation of the SK Hamiltonian at the sequential greedy configuration**: for every
$N \in \mathbb{N}$,
$$
\int H_N\bigl(g, \sigma^{\mathrm{greedy}}_N(g)\bigr)\,\mathrm{d}\gamma^{\otimes N^2}(g)
  = \sqrt{\frac{2}{\pi N}} \sum_{k=1}^{N-1} \sqrt{k}.
$$ -/
theorem skHamiltonian_skGreedyConfig_integral (N : ℕ) :
    (∫ g, skHamiltonian g (skGreedyConfig N g) ∂skCouplingMeasure N) =
      Real.sqrt (2 / (Real.pi * (N : ℝ))) * ∑ k ∈ Finset.Ico 1 N, Real.sqrt (k : ℝ) := by
  simp_rw [skHamiltonian_def]; rw [integral_const_mul, integral_sum_skGreedyConfig]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [← mul_assoc]; congr 1
    rw [Real.sqrt_div two_pos.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul two_pos.le, mul_inv]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hNs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
    field_simp [h2, hpi, hNs]; rw [Real.sq_sqrt two_pos.le]

end GreedyExpectation

/-! ### 3. Elementary lower bound for sums of square roots -/

section SumSqrtBound

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

/-- **Elementary sum-of-square-roots lower bound**: $(2/3)\,M^{3/2} \le \sum_{k=1}^M \sqrt{k}$ for
every $M \in \mathbb{N}$. -/
theorem two_div_three_mul_rpow_le_sum_sqrt (M : ℕ) :
    (2 / 3 : ℝ) * (M : ℝ) ^ ((3 : ℝ) / 2) ≤ ∑ k ∈ Finset.Ico 1 (M + 1), Real.sqrt (k : ℝ) := by
  rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg M)]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 m) (fun k ↦ Real.sqrt (k : ℝ)), Nat.cast_add,
      Nat.cast_one]
    suffices (2 * (m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) by
      linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hB : 0 ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
      have hsq : ((2 * (m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤
          (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
      by_contra hlt; nlinarith

end SumSqrtBound

/-! ### 4. SK ground-state energy, base cases, and greedy ground-state lower bounds -/

section GroundStateEnergy

/-- Per-spin random ground-state energy
$M_N(g) = N^{-1} \max_{\sigma \in \{-1, 1\}^N} H_N(g, \sigma)$ of the SK Hamiltonian. -/
noncomputable def skRandomGroundStateEnergy {N : ℕ} (g : Fin N × Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun σ : Fin N → Bool ↦ skHamiltonian g σ)

/-- Definitional expansion of `skRandomGroundStateEnergy`. -/
theorem skRandomGroundStateEnergy_def {N : ℕ} (g : Fin N × Fin N → ℝ) :
    skRandomGroundStateEnergy g =
      (N : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty (skHamiltonian g) := by rfl

/-- At system size `N = 0`, `skRandomGroundStateEnergy` vanishes. -/
@[simp, grind =] theorem skRandomGroundStateEnergy_zero_size (g : Fin 0 × Fin 0 → ℝ) :
    skRandomGroundStateEnergy g = 0 := by simp [skRandomGroundStateEnergy_def]

/-- Under zero disorder `g = 0`, `skRandomGroundStateEnergy` vanishes. -/
@[simp, grind =] theorem skRandomGroundStateEnergy_zero_coupling (N : ℕ) :
    skRandomGroundStateEnergy (0 : Fin N × Fin N → ℝ) = 0 := by simp [skRandomGroundStateEnergy_def]

/-- Representation of `skRandomGroundStateEnergy` in terms of `sSup` over all spin configurations
`Fin N → Bool`. -/
theorem skRandomGroundStateEnergy_eq_csSup {N : ℕ} (g : Fin N × Fin N → ℝ) :
    skRandomGroundStateEnergy g =
      (N : ℝ)⁻¹ * sSup ((fun σ : Fin N → Bool ↦ skHamiltonian g σ) '' Set.univ) := by
  rw [skRandomGroundStateEnergy_def, ← Finset.coe_univ,
    ← Finset.sup'_eq_csSup_image (H := Finset.univ_nonempty)]

/-- Pointwise domination $H_N(g, \sigma) \le N \cdot M_N(g)$ for every spin configuration
$\sigma : \mathrm{Fin}\,N \to \mathrm{Bool}$ and system size $N \in \mathbb{N}$. -/
theorem skHamiltonian_le_mul_skRandomGroundStateEnergy {N : ℕ} (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) :
    skHamiltonian g σ ≤ (N : ℝ) * skRandomGroundStateEnergy g := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [skRandomGroundStateEnergy_def, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    exact Finset.le_sup' (f := fun τ : Fin N → Bool ↦ skHamiltonian g τ) (Finset.mem_univ σ)

private lemma integrable_skHamiltonian_fixed (N : ℕ) (σ : Fin N → Bool) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ skHamiltonian g σ) (skCouplingMeasure N) := by
  simp_rw [skHamiltonian_def]
  exact (integrable_finsetSum Finset.univ fun p _ ↦
    ((integrable_eval_skCoupling N p).mul_const _).mul_const _).const_mul _

/-- Integrability of `skRandomGroundStateEnergy` under `skCouplingMeasure N`. -/
theorem integrable_skRandomGroundStateEnergy (N : ℕ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ skRandomGroundStateEnergy g) (skCouplingMeasure N) := by
  have hsup : ∀ (s : Finset (Fin N → Bool)) (hs : s.Nonempty),
      Integrable (fun g : Fin N × Fin N → ℝ ↦ s.sup' hs (fun σ ↦ skHamiltonian g σ))
        (skCouplingMeasure N) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using integrable_skHamiltonian_fixed N a
    | cons a t hat hne ih =>
      have heq : (fun g : Fin N × Fin N → ℝ ↦
          (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun σ ↦ skHamiltonian g σ)) =
          fun g ↦ skHamiltonian g a ⊔ t.sup' hne (fun σ ↦ skHamiltonian g σ) :=
        funext fun _ ↦ Finset.sup'_cons hne _
      exact heq ▸ (integrable_skHamiltonian_fixed N a).sup ih
  exact (hsup Finset.univ Finset.univ_nonempty).const_mul _

/-- Expected per-spin ground-state energy
$\mathbb{E}[M_N] = \int M_N(g)\,\mathrm{d}\gamma^{\otimes N^2}(g)$ of the finite-volume
Sherrington–Kirkpatrick model. -/
noncomputable def skGroundStateEnergy (N : ℕ) : ℝ :=
  ∫ g, skRandomGroundStateEnergy g ∂skCouplingMeasure N

/-- Definitional expansion of `skGroundStateEnergy`. -/
theorem skGroundStateEnergy_def (N : ℕ) :
    skGroundStateEnergy N = ∫ g, skRandomGroundStateEnergy g ∂skCouplingMeasure N := by rfl

/-- At system size `N = 0`, `skGroundStateEnergy 0 = 0`. -/
@[simp, grind =] theorem skGroundStateEnergy_zero_size : skGroundStateEnergy 0 = 0 := by
  simp [skGroundStateEnergy_def]

/-- Nonnegativity $0 \le \mathbb{E}[M_N]$ of the expected SK ground-state energy for every
$N \in \mathbb{N}$. -/
theorem skGroundStateEnergy_nonneg (N : ℕ) : 0 ≤ skGroundStateEnergy N := by
  let σ₀ : Fin N → Bool := fun _ ↦ true
  have hle (g : Fin N × Fin N → ℝ) :
      (N : ℝ)⁻¹ * skHamiltonian g σ₀ ≤ skRandomGroundStateEnergy g :=
    mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun τ : Fin N → Bool ↦ skHamiltonian g τ) (Finset.mem_univ σ₀))
      (by positivity)
  have hmono := integral_mono ((integrable_skHamiltonian_fixed N σ₀).const_mul _)
    (integrable_skRandomGroundStateEnergy N) hle
  rwa [integral_const_mul, integral_skHamiltonian, mul_zero, ← skGroundStateEnergy_def] at hmono

/-- At system size `N = 1`, the expected SK ground-state energy vanishes (`skGroundStateEnergy 1 =
0`), since $H_1(g, \sigma) = 2^{-1/2} g_{0,0}$ is independent of $\sigma$ and centered. -/
@[simp, grind =] theorem skGroundStateEnergy_one : skGroundStateEnergy 1 = 0 := by
  rw [skGroundStateEnergy_def]
  have hconst (g : Fin 1 × Fin 1 → ℝ) :
      skRandomGroundStateEnergy g = skHamiltonian g (fun _ ↦ true) := by
    rw [skRandomGroundStateEnergy_def]; simp only [Nat.cast_one, inv_one, one_mul]
    have hsame (σ : Fin 1 → Bool) : skHamiltonian g σ = skHamiltonian g (fun _ ↦ true) := by
      rw [skHamiltonian_def, skHamiltonian_def]; congr 1
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
      calc g (0, 0) * isingSpin (σ 0) * isingSpin (σ 0)
          = g (0, 0) * isingSpin (σ 0) ^ 2 := by ring
        _ = g (0, 0) * isingSpin true * isingSpin true := by simp
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun σ _ ↦ (hsame σ).le)
      (Finset.le_sup' (f := fun σ : Fin 1 → Bool ↦ skHamiltonian g σ) (Finset.mem_univ _))
  simp_rw [hconst]; exact integral_skHamiltonian 1 (fun _ ↦ true)

/-- **Pointwise optimality of `skGreedyConfig` at `N = 2`**: for every $2 \times 2$ coupling array
`g` and every spin configuration $\sigma : \mathrm{Fin}\,2 \to \mathrm{Bool}$,
$H_2(g, \sigma) \le H_2(g, \sigma^{\mathrm{greedy}}_2(g))$. -/
theorem skHamiltonian_le_skGreedyConfig_two (g : Fin 2 × Fin 2 → ℝ) (σ : Fin 2 → Bool) :
    skHamiltonian g σ ≤ skHamiltonian g (skGreedyConfig 2 g) := by
  rw [skHamiltonian_def, skHamiltonian_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hσ : (∑ p : Fin 2 × Fin 2, g p * isingSpin (σ p.1) * isingSpin (σ p.2)) =
      g (0, 0) + g (1, 1) + (g (0, 1) + g (1, 0)) * (isingSpin (σ 0) * isingSpin (σ 1)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : isingSpin (σ 0) * isingSpin (σ 0) = 1 := by simpa [sq] using isingSpin_sq (σ 0)
    have h1 : isingSpin (σ 1) * isingSpin (σ 1) = 1 := by simpa [sq] using isingSpin_sq (σ 1)
    linear_combination g (0, 0) * h0 + g (1, 1) * h1
  have hgr : (∑ p : Fin 2 × Fin 2,
      g p * isingSpin (skGreedyConfig 2 g p.1) * isingSpin (skGreedyConfig 2 g p.2)) =
      g (0, 0) + g (1, 1) + |g (0, 1) + g (1, 0)| := by
    rw [sum_isingSpin_skGreedyConfig_succ 1 g, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl,
      skGreedyConfig_one_zero, isingSpin_true, mul_one]; ring
  have habs : (g (0, 1) + g (1, 0)) * (isingSpin (σ 0) * isingSpin (σ 1)) ≤
      |g (0, 1) + g (1, 0)| :=
    (le_abs_self _).trans_eq (by simp [abs_mul, abs_isingSpin])
  linarith

/-- **Exact two-spin ground-state energy**: `skGroundStateEnergy 2 = 1 / (2 * Real.sqrt Real.pi)`.
-/
theorem skGroundStateEnergy_two : skGroundStateEnergy 2 = 1 / (2 * Real.sqrt Real.pi) := by
  rw [skGroundStateEnergy_def]
  have hmax (g : Fin 2 × Fin 2 → ℝ) :
      skRandomGroundStateEnergy g = (2 : ℝ)⁻¹ * skHamiltonian g (skGreedyConfig 2 g) := by
    rw [skRandomGroundStateEnergy_def]; congr 1
    exact le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun σ _ ↦ skHamiltonian_le_skGreedyConfig_two g σ)
      (Finset.le_sup' (f := fun σ : Fin 2 → Bool ↦ skHamiltonian g σ) (Finset.mem_univ _))
  simp_rw [hmax]; rw [integral_const_mul, skHamiltonian_skGreedyConfig_integral]
  rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, Nat.cast_one,
    Real.sqrt_one, mul_one, Nat.cast_ofNat,
    show (2 : ℝ) / (Real.pi * 2) = 1 / Real.pi by field_simp,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

/-- **Strict suboptimality of `skGreedyConfig` at `N = 3`**: unlike $N \le 2$, there exist
$3 \times 3$ coupling arrays `g` and spin configurations `σ` for which
$H_3(g, \sigma^{\mathrm{greedy}}_3(g)) < H_3(g, \sigma)$. -/
theorem exists_skHamiltonian_skGreedyConfig_lt_three :
    ∃ (g : Fin 3 × Fin 3 → ℝ) (σ : Fin 3 → Bool),
      skHamiltonian g (skGreedyConfig 3 g) < skHamiltonian g σ := by
  let g : Fin 3 × Fin 3 → ℝ := fun p ↦
    if p = (0, 1) ∨ p = (1, 0) then 1 else if p = (0, 2) ∨ p = (2, 0) then -10
    else if p = (1, 2) ∨ p = (2, 1) then 10 else 0
  let σ : Fin 3 → Bool := fun i ↦ if i = 0 then true else false
  refine ⟨g, σ, ?_⟩
  rw [skHamiltonian_def, skHamiltonian_def]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  have hg0 : skGreedyConfig 3 g 0 = true := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, skGreedyConfig_castSucc,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, skGreedyConfig_castSucc]
    exact skGreedyConfig_one_zero _
  have hg1 : skGreedyConfig 3 g 1 = true := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, skGreedyConfig_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, skGreedyConfig_last, Fin.sum_univ_one]
    simp [Fin.last, g]
  have hg2 : skGreedyConfig 3 g 2 = true := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, skGreedyConfig_last, Fin.sum_univ_two]
    have h0' := hg0; rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      skGreedyConfig_castSucc] at h0'
    have h1' := hg1; rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      skGreedyConfig_castSucc] at h1'
    rw [h0', h1']; simp [Fin.castSucc_zero, Fin.castSucc_one, Fin.last, g]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, hg0, hg1, hg2]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, σ, g]; norm_num

/-- **Discrete sum-of-roots greedy lower bound on `skGroundStateEnergy`**: for every
$N \in \mathbb{N}$,
$$
\frac{1}{N}\sqrt{\frac{2}{\pi N}} \sum_{k=1}^{N-1} \sqrt{k} \le \mathbb{E}[M_N].
$$ -/
theorem skGroundStateEnergy_ge_sum_sqrt (N : ℕ) :
    (N : ℝ)⁻¹ * (Real.sqrt (2 / (Real.pi * (N : ℝ))) * ∑ k ∈ Finset.Ico 1 N, Real.sqrt (k : ℝ)) ≤
      skGroundStateEnergy N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [← skHamiltonian_skGreedyConfig_integral, ← integral_const_mul, skGroundStateEnergy_def]
    refine integral_mono ((integrable_skHamiltonian_skGreedyConfig N).const_mul _)
      (integrable_skRandomGroundStateEnergy N) fun g ↦ ?_
    have hle := skHamiltonian_le_mul_skRandomGroundStateEnergy g (skGreedyConfig N g)
    calc (N : ℝ)⁻¹ * skHamiltonian g (skGreedyConfig N g)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * skRandomGroundStateEnergy g) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNpos.le)
      _ = skRandomGroundStateEnergy g := inv_mul_cancel_left₀ hNpos.ne' _

/-- **Finite-volume greedy lower bound on the expected SK ground-state energy**
(Dominguez–Mourrat, Exercise 6.1): for every $N \ge 1$,
$$
\left(\frac{N - 1}{N}\right)^{3/2} \frac{2\sqrt{2}}{3\sqrt{\pi}} \le \mathbb{E}[M_N].
$$ -/
theorem skGroundStateEnergy_ge_greedy {N : ℕ} (hN : 1 ≤ N) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ ((3 : ℝ) / 2) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) ≤
      skGroundStateEnergy N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN1 : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    linarith
  refine le_trans ?_ (skGroundStateEnergy_ge_sum_sqrt N)
  have hsum := two_div_three_mul_rpow_le_sum_sqrt (N - 1)
  rw [Nat.sub_add_cancel hN, Nat.cast_sub hN, Nat.cast_one] at hsum
  have hmult := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (inv_nonneg.mpr hNpos.le) (Real.sqrt_nonneg (2 / (Real.pi * (N : ℝ)))))
  refine le_trans (le_of_eq ?_) (by simpa only [mul_assoc] using hmult)
  rw [Real.div_rpow hN1 hNpos.le, rpow_three_halves_eq_mul_sqrt hN1,
    rpow_three_halves_eq_mul_sqrt hNpos.le, Real.sqrt_div two_pos.le,
    Real.sqrt_mul Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hNs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
  field_simp [hNpos.ne', hpi, hNs]

end GroundStateEnergy

/-! ### 5. Symmetry, zero-temperature sandwich, and greedy lower bounds for `skQuenchedFreeEnergy`
-/

section FreeEnergyBounds

/-- Disorder sign symmetry of the SK quenched free energy: for every $N \in \mathbb{N}$ and
$\beta, h \in \mathbb{R}$, $F_N(-\beta, h) = F_N(\beta, h)$. -/
theorem skQuenchedFreeEnergy_neg_beta (N : ℕ) (β h : ℝ) :
    skQuenchedFreeEnergy N (-β) h = skQuenchedFreeEnergy N β h := by
  let negEquiv : (Fin N × Fin N → ℝ) ≃ᵐ (Fin N × Fin N → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (Homeomorph.neg ℝ).toMeasurableEquiv
  have hmp : MeasurePreserving negEquiv (skCouplingMeasure N) (skCouplingMeasure N) := by
    refine ⟨negEquiv.measurable, ?_⟩
    rw [skCouplingMeasure_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : negEquiv ⁻¹' Set.univ.pi s = Set.univ.pi (fun p ↦ Neg.neg ⁻¹' s p) := by
      ext g; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [negEquiv.map_apply, hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hneg_law : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [← Measure.map_apply measurable_neg (hs p), hneg_law]
  rw [skQuenchedFreeEnergy_def, skQuenchedFreeEnergy_def, ← hmp.integral_comp']
  congr 1; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only; congr 1
  rw [skPartition_def, skPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  have hH : skHamiltonian (negEquiv g) σ = -skHamiltonian g σ := by
    rw [skHamiltonian_def, skHamiltonian_def]
    have hsum : (∑ p : Fin N × Fin N, negEquiv g p * isingSpin (σ p.1) * isingSpin (σ p.2)) =
        -(∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        change (-g p) * isingSpin (σ p.1) * isingSpin (σ p.2) = _; ring
    rw [hsum]; ring
  rw [hH]; ring

/-- Pointwise zero-field lower bound on `skPartition`: pairing each configuration $\sigma$ with its
global spin flip $-\sigma$ shows $Z_N(\beta, 0; g) \le Z_N(\beta, h; g)$ for all $N, \beta, h, g$.
-/
theorem skPartition_zero_field_le (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) :
    skPartition N β 0 g ≤ skPartition N β h g := by
  let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun σ i ↦ !σ i, invFun := fun σ i ↦ !σ i
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun σ ↦ by ext i; simp }
  have hflip (σ : Fin N → Bool) (i : Fin N) : flip σ i = !σ i := rfl
  have hdouble : 2 * skPartition N β h g =
      ∑ σ : Fin N → Bool,
        (Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) +
          Real.exp (β * skHamiltonian g (flip σ) + h * ∑ i : Fin N, isingSpin (flip σ i))) := by
    rw [skPartition_def, two_mul, Finset.sum_add_distrib]; congr 1
    exact (Equiv.sum_comp flip fun σ ↦
      Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i))).symm
  have hdouble0 : 2 * skPartition N β 0 g =
      ∑ σ : Fin N → Bool, 2 * Real.exp (β * skHamiltonian g σ) := by
    rw [skPartition_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  suffices h2 : 2 * skPartition N β 0 g ≤ 2 * skPartition N β h g by linarith
  rw [hdouble0, hdouble]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hH : skHamiltonian g (flip σ) = skHamiltonian g σ := by
    rw [skHamiltonian_def, skHamiltonian_def]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hflip, hflip, isingSpin_not, isingSpin_not]; ring
  have hM : (∑ i : Fin N, isingSpin (flip σ i)) = -(∑ i : Fin N, isingSpin (σ i)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hflip, isingSpin_not]
  rw [hH, hM, mul_neg, Real.exp_add, Real.exp_add]
  set E := Real.exp (β * skHamiltonian g σ)
  set u := Real.exp (h * ∑ i : Fin N, isingSpin (σ i))
  set v := Real.exp (-(h * ∑ i : Fin N, isingSpin (σ i)))
  have hu : 2 ≤ u + v := by
    have hprod : u * v = 1 := by
      dsimp only [u, v]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnn : 0 ≤ u * (u + v - 2) :=
      (by linear_combination hprod : u * (u + v - 2) = (u - 1) ^ 2) ▸ sq_nonneg (u - 1)
    by_contra hlt
    linarith [mul_neg_of_pos_of_neg (Real.exp_pos _ : 0 < u) (by linarith : u + v - 2 < 0)]
  linarith [mul_le_mul_of_nonneg_right hu (Real.exp_pos _ : 0 < E).le]

/-- External-field lower bound on the SK quenched free energy: for all $N \in \mathbb{N}$ and
$\beta, h \in \mathbb{R}$, $F_N(\beta, 0) \le F_N(\beta, h)$. -/
theorem skQuenchedFreeEnergy_zero_field_le (N : ℕ) (β h : ℝ) :
    skQuenchedFreeEnergy N β 0 ≤ skQuenchedFreeEnergy N β h := by
  rw [skQuenchedFreeEnergy_def, skQuenchedFreeEnergy_def]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_log_skPartition N β 0) (integrable_log_skPartition N β h)
      fun g ↦ Real.log_le_log (skPartition_pos N β 0 g) (skPartition_zero_field_le N β h g))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- **Zero-temperature lower bound on `skQuenchedFreeEnergy`** (Dominguez–Mourrat, Exercise 6.3):
for every $N \in \mathbb{N}$ and $\beta \in \mathbb{R}$,
$\beta\,\mathbb{E}[M_N] \le F_N(\beta, 0)$. -/
theorem mul_skGroundStateEnergy_le_skQuenchedFreeEnergy (N : ℕ) (β : ℝ) :
    β * skGroundStateEnergy N ≤ skQuenchedFreeEnergy N β 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [skGroundStateEnergy_def, skQuenchedFreeEnergy_def, ← integral_const_mul]
    have hpw (g : Fin N × Fin N → ℝ) :
        β * ((N : ℝ) * skRandomGroundStateEnergy g) ≤ Real.log (skPartition N β 0 g) := by
      obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (skHamiltonian g)
      have hsup : (N : ℝ) * skRandomGroundStateEnergy g = skHamiltonian g σ₀ := by
        rw [skRandomGroundStateEnergy_def, hσ₀, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [hsup, ← Real.log_exp (β * skHamiltonian g σ₀)]
      refine Real.log_le_log (Real.exp_pos _) ?_; rw [skPartition_def]
      simpa using Finset.single_le_sum (f := fun σ : Fin N → Bool ↦
        Real.exp (β * skHamiltonian g σ + 0 * ∑ i : Fin N, isingSpin (σ i)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
    have hintL := ((integrable_skRandomGroundStateEnergy N).const_mul (N : ℝ)).const_mul β
    have hm := mul_le_mul_of_nonneg_left
      (integral_mono hintL (integrable_log_skPartition N β 0) hpw) (inv_nonneg.mpr hNpos.le)
    refine le_trans (le_of_eq ?_) hm
    rw [integral_const_mul, integral_const_mul, integral_const_mul]; field_simp [hNpos.ne']

/-- Symmetric zero-temperature lower bound $|\beta|\,\mathbb{E}[M_N] \le F_N(\beta, 0)$ for all
$N \in \mathbb{N}$ and $\beta \in \mathbb{R}$. -/
theorem abs_mul_skGroundStateEnergy_le_skQuenchedFreeEnergy (N : ℕ) (β : ℝ) :
    |β| * skGroundStateEnergy N ≤ skQuenchedFreeEnergy N β 0 := by
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]; exact mul_skGroundStateEnergy_le_skQuenchedFreeEnergy N β
  · rw [abs_of_neg (not_le.mp hβ), ← skQuenchedFreeEnergy_neg_beta]
    exact mul_skGroundStateEnergy_le_skQuenchedFreeEnergy N (-β)

/-- **Zero-temperature upper bound on `skQuenchedFreeEnergy`** (Dominguez–Mourrat, Exercise 6.3):
for every $N \ge 1$ and $\beta \ge 0$, $F_N(\beta, 0) \le \beta\,\mathbb{E}[M_N] + \log 2$. -/
theorem skQuenchedFreeEnergy_le_mul_skGroundStateEnergy_add_log_two {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    skQuenchedFreeEnergy N β 0 ≤ β * skGroundStateEnergy N + Real.log 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpw (g : Fin N × Fin N → ℝ) :
      Real.log (skPartition N β 0 g) ≤
        β * ((N : ℝ) * skRandomGroundStateEnergy g) + (N : ℝ) * Real.log 2 := by
    have hup : skPartition N β 0 g ≤
        (2 : ℝ) ^ N * Real.exp (β * ((N : ℝ) * skRandomGroundStateEnergy g)) := by
      rw [skPartition_def]
      refine (Finset.sum_le_sum
        (g := fun _ ↦ Real.exp (β * ((N : ℝ) * skRandomGroundStateEnergy g)))
        fun σ _ ↦ ?_).trans_eq (by simp)
      simp only [zero_mul, add_zero]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (skHamiltonian_le_mul_skRandomGroundStateEnergy g σ) hβ)
    have hlog := Real.log_le_log (skPartition_pos N β 0 g) hup
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at hlog
    linarith
  have hintL := ((integrable_skRandomGroundStateEnergy N).const_mul (N : ℝ)).const_mul β
  have hmono := integral_mono (integrable_log_skPartition N β 0)
    (hintL.fun_add (integrable_const _)) hpw
  rw [skQuenchedFreeEnergy_def, skGroundStateEnergy_def]
  refine (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hNpos.le)).trans_eq ?_
  rw [integral_add hintL (integrable_const _), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]; field_simp [hNpos.ne']

/-- **Sharpness of `0 ≤ β` in `skQuenchedFreeEnergy_le_mul_skGroundStateEnergy_add_log_two`**:
there exists $\beta < 0$ at $N = 2$ for which
$F_2(\beta, 0) > \beta\,\mathbb{E}[M_2] + \log 2$. -/
theorem exists_neg_beta_not_skQuenchedFreeEnergy_le :
    ∃ β < 0, ¬ (skQuenchedFreeEnergy 2 β 0 ≤ β * skGroundStateEnergy 2 + Real.log 2) := by
  refine ⟨-10, by norm_num, ?_⟩; rw [not_le]
  have hlo := abs_mul_skGroundStateEnergy_le_skQuenchedFreeEnergy 2 (-10)
  rw [skGroundStateEnergy_two] at hlo ⊢
  have hsqrt_lt_two : Real.sqrt Real.pi < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq two_pos.le]]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
  have hdiv : (5 : ℝ) / 2 < 5 / Real.sqrt Real.pi :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) hsqrt_lt_two
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have habs : |(-10 : ℝ)| * (1 / (2 * Real.sqrt Real.pi)) = 5 / Real.sqrt Real.pi := by
    rw [abs_of_neg (by norm_num : (-10 : ℝ) < 0)]; ring
  linarith

/-- **Finite-volume greedy lower bound on `skQuenchedFreeEnergy`** (Dominguez–Mourrat,
Exercises 6.1 and 6.3): for every $N \ge 1$ and $\beta \ge 0$,
$((N - 1)/N)^{3/2} \frac{2\sqrt{2}\,\beta}{3\sqrt{\pi}} \le F_N(\beta, 0)$. -/
theorem skQuenchedFreeEnergy_ge_greedy {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ ((3 : ℝ) / 2) * (2 * Real.sqrt 2 * β / (3 * Real.sqrt Real.pi)) ≤
      skQuenchedFreeEnergy N β 0 :=
  (le_of_eq (by ring)).trans <| (mul_le_mul_of_nonneg_left (skGroundStateEnergy_ge_greedy hN)
    hβ).trans (mul_skGroundStateEnergy_le_skQuenchedFreeEnergy N β)

/-- **External-field finite-volume greedy lower bound on `skQuenchedFreeEnergy`**: for every
$N \ge 1$, $\beta \ge 0$, and external field $h \in \mathbb{R}$,
$((N - 1)/N)^{3/2} \frac{2\sqrt{2}\,\beta}{3\sqrt{\pi}} \le F_N(\beta, h)$. -/
theorem skQuenchedFreeEnergy_field_ge_greedy {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ ((3 : ℝ) / 2) * (2 * Real.sqrt 2 * β / (3 * Real.sqrt Real.pi)) ≤
      skQuenchedFreeEnergy N β h :=
  (skQuenchedFreeEnergy_ge_greedy hN hβ).trans (skQuenchedFreeEnergy_zero_field_le N β h)

/-- **Rescaled finite-volume greedy lower bound on `skQuenchedFreeEnergy`** at inverse temperature
$\beta / \sqrt{2}$ (matching the $(2\sqrt{N})^{-1}$ spin-glass normalization): for every $N \ge 1$
and $\beta \ge 0$, $((N - 1)/N)^{3/2} \frac{2\beta}{3\sqrt{\pi}} \le F_N(\beta / \sqrt{2}, 0)$. -/
theorem skQuenchedFreeEnergy_div_sqrt_two_ge {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ ((3 : ℝ) / 2) * (2 * β / (3 * Real.sqrt Real.pi)) ≤
      skQuenchedFreeEnergy N (β / Real.sqrt 2) 0 := by
  have h := skQuenchedFreeEnergy_ge_greedy hN (div_nonneg hβ (Real.sqrt_nonneg 2))
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  exact (le_of_eq (by field_simp [h2, hpi])).trans h

/-- Extension of `skQuenchedFreeEnergy_div_sqrt_two_ge` to arbitrary external field $h \in
\mathbb{R}$. -/
theorem skQuenchedFreeEnergy_div_sqrt_two_field_ge {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (h : ℝ) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ ((3 : ℝ) / 2) * (2 * β / (3 * Real.sqrt Real.pi)) ≤
      skQuenchedFreeEnergy N (β / Real.sqrt 2) h :=
  (skQuenchedFreeEnergy_div_sqrt_two_ge hN hβ).trans
    (skQuenchedFreeEnergy_zero_field_le N (β / Real.sqrt 2) h)

end FreeEnergyBounds

end PaperLib.ProbabilityTheory
