module

public import PaperLib.Probability.SingularSPDE.PamEquation

import PaperLib.Probability.SingularSPDE.PamWellPosed
import PaperLib.Probability.SingularSPDE.TorusCommutatorEstimate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gubinelli–Imkeller–Perkowski Paracontrolled Calculus and the 2D Parabolic Anderson Model

Formalizes the Gubinelli–Imkeller–Perkowski (2015, *Forum Math. Pi* 3, e6) paracontrolled calculus
on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ and global well-posedness and mollifier-independent
Wick renormalization of the 2D parabolic Anderson model (PAM)
$\partial_t u = \Delta u + u \diamond \widehat{\xi}$ on $[0, T] \times \mathbb{T}^2$, built on
`PaperLib.Probability.SingularSPDE.TorusBesov`.

## Main declarations

* Under standard Lean axioms, definitions: `torusParacontrolledRem`, `IsParacontrolled`,
  `pamRenormalizedProduct`,
  `pamRenormResonant`, `IsPamEnhancedNoise`, `HasPamEnhancedNoise`, `pamEnhancedDist`,
  `torusDuhamelIntegral`, `HasTorusDuhamelIntegral`, `IsPamMildSolution`, `IsPamClassicalSolution`.
* Base cases (under standard Lean axioms) & sharpness/erratum witnesses: `gip_commutator_base_zero`,
  `gip_commutator_base_ofRealConst`, `torusLacunaryMode`, `torusLacunaryDist`,
  `memTorusBesovHolder_torusLacunaryDist`, `not_memLittleTorusBesovHolder_torusLacunaryDist`,
  `not_hasTorusResonantProduct_torusLacunaryDist_of_nonpos`, `isPamMildSolution_zero`,
  `isPamClassicalSolution_zero`, `isPamMildSolution_ofRealConst_zeroNoise`,
  `isPamMildSolution_singleMode_zeroNoise`, `isPamClassicalSolution_singleMode_zeroNoise`,
  `not_isContOnTorusBesov_heatSemigroup_torusLacunaryDist`,
  `not_exists_contOn_Icc_pamMildSolution_torusLacunaryDist`.
* Proved megatheorems & `@[megatheorem_corollary]` consequences: `gip_paracontrolled_commutator`,
  `pam_paracontrolled_wellPosedness`, `young_bony_besov_product`, `young_bony_besov_product_smooth`,
  `paracontrolled_product_closure`, `pamRenormalizedProduct_eq_smooth`, `pam_mollifier_invariance`,
  `pam_continuous_dependence_on_enhanced_noise`.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 2: Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section StandardAxiomsBaseCasesAndSharpness
variable {d : ℕ}
/-- **Base Case (under standard Lean axioms) 1 for `gip_paracontrolled_commutator`**: on zero input,
the GIP commutator
converges modewise to $0 \in \mathcal{C}^{\alpha + \beta + \gamma}(\mathbb{T}^d)$ with zero norm. -/
theorem gip_commutator_base_zero (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α β γ : ℝ)
    (g h : TorusDistribution d) :
    HasTorusCommutator χ ϱ 0 g h (torusCommutator χ ϱ 0 g h) ∧
      torusCommutator χ ϱ 0 g h = 0 ∧
      MemTorusBesovHolder χ ϱ (α + β + γ) (torusCommutator χ ϱ 0 g h) ∧
      torusBesovNorm χ ϱ (α + β + γ) (torusCommutator χ ϱ 0 g h) = 0 := by
  refine ⟨fun k ↦ ?_, torusCommutator_zero_left χ ϱ g h,
    by rw [torusCommutator_zero_left]; exact MemTorusBesovHolder.zero _ _ _,
    by rw [torusCommutator_zero_left, torusBesovNorm_zero]⟩
  have hs : ∀ j : ℕ, torusCommutatorShell χ ϱ j 0 g h = 0 := fun j ↦ by
    simp [torusCommutatorShell_def]
  simp only [hs, torusCommutator_zero_left, Submodule.coe_zero, Pi.zero_apply]; exact hasSum_zero

/-- **Base Case (under standard Lean axioms) 2 for `gip_paracontrolled_commutator`**: on constant
real distributions
$(c, a, b)$, the GIP commutator converges modewise to $-cab = (c \prec a) \circ b - c \cdot
(a \circ b) \in \mathcal{C}^{\alpha + \beta + \gamma}(\mathbb{T}^d)$. -/
theorem gip_commutator_base_ofRealConst {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (α β γ c a b : ℝ) :
    HasTorusCommutator χ ϱ (TorusDistribution.ofRealConst (d := d) c)
        (TorusDistribution.ofRealConst a) (TorusDistribution.ofRealConst b)
        (TorusDistribution.ofRealConst (-(c * a * b))) ∧
      torusCommutator χ ϱ (TorusDistribution.ofRealConst (d := d) c)
        (TorusDistribution.ofRealConst a) (TorusDistribution.ofRealConst b) =
        TorusDistribution.ofRealConst (-(c * a * b)) ∧
      torusCommutator χ ϱ (TorusDistribution.ofRealConst (d := d) c)
        (TorusDistribution.ofRealConst a) (TorusDistribution.ofRealConst b) =
        torusResonant χ ϱ (torusParaproduct χ ϱ (TorusDistribution.ofRealConst c)
          (TorusDistribution.ofRealConst a)) (TorusDistribution.ofRealConst b) -
        torusProduct χ ϱ (TorusDistribution.ofRealConst c)
          (torusResonant χ ϱ (TorusDistribution.ofRealConst a)
            (TorusDistribution.ofRealConst b)) ∧
      MemTorusBesovHolder χ ϱ (α + β + γ)
        (torusCommutator χ ϱ (TorusDistribution.ofRealConst (d := d) c)
          (TorusDistribution.ofRealConst a) (TorusDistribution.ofRealConst b)) := by
  have hblk : ∀ i j : ℤ, torusBlockMulDist χ ϱ i j
      (TorusDistribution.ofRealConst (d := d) a) (TorusDistribution.ofRealConst b) =
      if i = -1 ∧ j = -1 then TorusDistribution.ofRealConst (a * b) else 0 := fun i j ↦ by
    ext k; rw [torusBlockMulDist_val hLP, torusBlockMulHat_def]
    have h0mem : (0 : Fin d → ℤ) ∈ torusFreqCube d i :=
      (mem_torusFreqCube_iff i 0).mpr fun _ ↦ by
        have hpos : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ i.toNat := by positivity
        simp only [Pi.zero_apply]; constructor <;> linarith
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd h0mem h)]
    by_cases hk : k = 0
    · subst hk; simp only [torusFreqVec_zero, lpSymbol_zero hLP, TorusDistribution.ofRealConst_val,
        sub_zero, ↓reduceIte]
      by_cases hi : i = -1 <;> by_cases hj : j = -1 <;> simp [hi, hj]
    · by_cases hij : i = -1 ∧ j = -1 <;> simp [hk, hij]
  have hshell : ∀ j : ℕ, torusCommutatorShell χ ϱ j
      (TorusDistribution.ofRealConst (d := d) c) (TorusDistribution.ofRealConst a)
      (TorusDistribution.ofRealConst b) =
      if j = 0 then TorusDistribution.ofRealConst (-(c * a * b)) else 0 := fun j ↦ by
    rw [torusCommutatorShell_def, torusParaproduct_ofRealConst hLP]
    simp_rw [torusBlockMulDist_zero_left, zero_sub, hblk]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [Nat.cast_zero, zero_sub, max_eq_left (by omega : (-2 : ℤ) ≤ -1), and_true,
        ↓reduceIte]
      rw [Finset.sum_eq_single (-1 : ℤ) (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_Icc.mpr (by omega)) h)]
      simp only [↓reduceIte, torusProduct_ofRealConst hLP]
      ext k; by_cases hk : k = 0 <;> simp [hk]; ring
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show (j : ℤ) - 1 ≠ -1 by omega]
  have hhas : HasTorusCommutator χ ϱ (TorusDistribution.ofRealConst (d := d) c)
      (TorusDistribution.ofRealConst a) (TorusDistribution.ofRealConst b)
      (TorusDistribution.ofRealConst (-(c * a * b))) := fun k ↦ by
    simp_rw [hshell]
    rw [show (fun j : ℕ ↦ (if j = 0 then TorusDistribution.ofRealConst (d := d) (-(c * a * b))
        else 0).val k) = fun j ↦ if j = 0 then
          (TorusDistribution.ofRealConst (d := d) (-(c * a * b))).val k else 0 from
      funext fun j ↦ by split_ifs <;> simp]
    exact hasSum_ite_eq 0 _
  have heq := hhas.eq_torusCommutator.symm
  refine ⟨hhas, heq, ?_, heq ▸ memTorusBesovHolder_ofRealConst hLP (α + β + γ) _⟩
  rw [heq, torusParaproduct_ofRealConst hLP, torusResonant_zero_left, zero_sub,
    torusResonant_ofRealConst hLP, torusProduct_ofRealConst hLP]
  ext k; by_cases hk : k = 0 <;> simp [hk]; ring

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample for
`gip_paracontrolled_commutator`**:
whenever $\beta + \gamma \le 0$, $u_\beta \in \mathcal{C}^\beta(\mathbb{T}^1)$ and
$u_\gamma \in \mathcal{C}^\gamma(\mathbb{T}^1)$ have a diverging Bony resonant series at mode
$k = 0$ (witnessing sharpness of Young's $\beta + \gamma > 0$ threshold). -/
theorem not_hasTorusResonantProduct_torusLacunaryDist_of_nonpos {β γ : ℝ} (hβγ : β + γ ≤ 0) :
    MemTorusBesovHolder (canonicalLPChi 1) (canonicalLPRho 1) β (torusLacunaryDist 1 β) ∧
      MemTorusBesovHolder (canonicalLPChi 1) (canonicalLPRho 1) γ (torusLacunaryDist 1 γ) ∧
      ¬ ∃ w : TorusDistribution 1,
        HasTorusResonantProduct (canonicalLPChi 1) (canonicalLPRho 1)
          (torusLacunaryDist 1 β) (torusLacunaryDist 1 γ) w := by
  refine ⟨memTorusBesovHolder_torusLacunaryDist le_rfl β,
    memTorusBesovHolder_torusLacunaryDist le_rfl γ, ?_⟩
  rintro ⟨w, hw⟩; have hterm0 := (hw 0).summable.tendsto_atTop_zero
  have hblk : ∀ (i : ℤ) (m : ℕ), torusBlockMulHat (canonicalLPChi 1) (canonicalLPRho 1) i
      ((m : ℤ) + 1) (torusLacunaryDist 1 β) (torusLacunaryDist 1 γ) 0 =
      if i = (m : ℤ) + 1 then ((2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (β + γ)) : ℝ) : ℂ) else 0 := by
    classical intro i m; rw [torusBlockMulHat_def]
    have hzero : ∀ k,
        (i = (m : ℤ) + 1 → k ≠ torusLacunaryMode 1 m ∧ k ≠ -torusLacunaryMode 1 m) →
        (lpSymbol (canonicalLPChi 1) (canonicalLPRho 1) i (torusFreqVec k) : ℂ) *
          (torusLacunaryDist 1 β).val k * (lpSymbol (canonicalLPChi 1) (canonicalLPRho 1)
            ((m : ℤ) + 1) (torusFreqVec (0 - k)) : ℂ) *
          (torusLacunaryDist 1 γ).val (0 - k) = 0 := fun k hk ↦ by
      by_cases hex : ∃ n : ℕ, k = torusLacunaryMode 1 n ∨ k = -torusLacunaryMode 1 n
      · rcases hex with ⟨n, rfl | rfl⟩
        · by_cases hnm : n = m
          · subst hnm; have hi : i ≠ (n : ℤ) + 1 := fun h ↦ (hk h).1 rfl
            simp [lpSymbol_canonical_lacunaryMode (hd := le_rfl), hi]
          · have hne : (m : ℤ) + 1 ≠ (n : ℤ) + 1 := by omega
            simp [torusFreqVec_neg, lpSymbol_canonical_neg_vec,
              lpSymbol_canonical_lacunaryMode (hd := le_rfl), hne]
        · by_cases hnm : n = m
          · subst hnm; have hi : i ≠ (n : ℤ) + 1 := fun h ↦ (hk h).2 rfl
            simp [torusFreqVec_neg, lpSymbol_canonical_neg_vec,
              lpSymbol_canonical_lacunaryMode (hd := le_rfl), hi]
          · have hne : (m : ℤ) + 1 ≠ (n : ℤ) + 1 := by omega
            simp [lpSymbol_canonical_lacunaryMode (hd := le_rfl), hne]
      · change _ * torusLacunarySeq 1 β k * _ * _ = 0; rw [torusLacunarySeq_of_not β hex]; simp
    by_cases hi : i = (m : ℤ) + 1
    · subst hi; simp only [↓reduceIte]
      let S : Finset (Fin 1 → ℤ) := {torusLacunaryMode 1 m, -torusLacunaryMode 1 m}
      have hsub : S ⊆ torusFreqCube 1 ((m : ℤ) + 1) := fun k hk ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact torusLacunaryMode_mem_cube m
        · exact neg_torusLacunaryMode_mem_cube m
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (torusLacunaryMode_ne_neg (hd := le_rfl) m m)]
        simp only [zero_sub, neg_neg, torusFreqVec_neg, lpSymbol_canonical_neg_vec,
          lpSymbol_canonical_lacunaryMode (hd := le_rfl), ↓reduceIte, Complex.ofReal_one, one_mul,
          mul_one]
        change torusLacunarySeq 1 β _ * torusLacunarySeq 1 γ _ +
          torusLacunarySeq 1 β _ * torusLacunarySeq 1 γ _ = _
        rw [torusLacunarySeq_mode (hd := le_rfl), torusLacunarySeq_neg_mode (hd := le_rfl),
          torusLacunarySeq_neg_mode (hd := le_rfl), torusLacunarySeq_mode (hd := le_rfl),
          show -((m + 1 : ℕ) : ℝ) * (β + γ) =
            -((m + 1 : ℕ) : ℝ) * β + -((m + 1 : ℕ) : ℝ) * γ by ring,
          Real.rpow_add two_pos, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      · intro k _ hkS; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hkS
        exact hzero k fun _ ↦ hkS
    · simp only [hi, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ ↦ hzero k fun h ↦ absurd h hi
  have hval : ∀ m : ℕ, (∑ i ∈ Finset.Icc (max (-1 : ℤ) (((m + 2 : ℕ) : ℤ) - 2)) ((m + 2 : ℕ) : ℤ),
      torusBlockMulHat (canonicalLPChi 1) (canonicalLPRho 1) i (((m + 2 : ℕ) : ℤ) - 1)
        (torusLacunaryDist 1 β) (torusLacunaryDist 1 γ) 0) =
      ((2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (β + γ)) : ℝ) : ℂ) := fun m ↦ by
    rw [show (((m + 2 : ℕ) : ℤ) - 1) = (m : ℤ) + 1 by omega]; simp_rw [hblk]
    rw [Finset.sum_eq_single ((m : ℤ) + 1) (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_Icc.mpr (by omega)) h)]; simp
  obtain ⟨m, hm⟩ := ((hterm0.comp (Filter.tendsto_add_atTop_nat 2)).eventually
    (Metric.ball_mem_nhds 0 one_pos)).exists
  simp only [Function.comp_def, hval m, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (β + γ)))]
    at hm
  have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (β + γ)) :=
    Real.one_le_rpow one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
  linarith

/-- **Base Case (under standard Lean axioms) 1 for `pam_paracontrolled_wellPosedness`**: zero
  initial
datum $u_0 = 0$
is solved identically by $(u, u^\sharp) = (0, 0)$ for every enhanced noise $(\xi, \Xi)$. -/
theorem isPamMildSolution_zero (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α T : ℝ)
    (ξ Ξ : TorusDistribution d) : IsPamMildSolution χ ϱ α T 0 ξ Ξ (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨⟨0, le_rfl, fun _ _ ↦ ⟨MemTorusBesovHolder.zero χ ϱ α, by simp⟩⟩,
    isContOnTorusBesov_zero χ ϱ α _, fun α' _ ↦ isContOnTorusBesov_zero χ ϱ α' _,
    fun _ _ ↦ isContOnTorusBesov_zero χ ϱ α _, isContOnTorusBesov_zero χ ϱ (2 * α) _,
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, fun _ _ ↦ by simp, fun t _ ↦
      ⟨by simp_rw [pamRenormalizedProduct_zero]; exact hasTorusDuhamelIntegral_zero t,
        by simp_rw [pamRenormalizedProduct_zero]; simp⟩⟩

/-- The zero trajectory solves the mollified classical PAM equation for zero initial datum. -/
theorem isPamClassicalSolution_zero (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (α T : ℝ)
    (ξEps : TorusDistribution d) (cEps : ℝ) :
    IsPamClassicalSolution χ ϱ α T 0 ξEps cEps (fun _ ↦ 0) :=
  ⟨⟨0, le_rfl, fun _ _ ↦ ⟨MemTorusBesovHolder.zero χ ϱ α, by simp⟩⟩,
    isContOnTorusBesov_zero χ ϱ α _, fun α' _ ↦ isContOnTorusBesov_zero χ ϱ α' _,
    fun _ ↦ isContOnTorusBesov_zero χ ϱ α _, rfl,
    fun t _ _ ↦ by simpa using hasDerivWithinAt_const t (Set.Ioc 0 T) (0 : ℂ)⟩

/-- **Base Case (under standard Lean axioms) 2 for `pam_paracontrolled_wellPosedness`**: for zero
noise
$(\xi, \Xi) = (0, 0)$ and constant initial datum $u_0 = c$, $u(t) \equiv c$ solves 2D PAM. -/
theorem isPamMildSolution_ofRealConst_zeroNoise {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} (hα : 0 ≤ α) (T c : ℝ) :
    IsPamMildSolution χ ϱ α T (TorusDistribution.ofRealConst c) 0 0
      (fun _ ↦ TorusDistribution.ofRealConst c) (fun _ ↦ TorusDistribution.ofRealConst c) := by
  have hmα := memTorusBesovHolder_ofRealConst hLP α c
  refine ⟨⟨torusBesovNorm χ ϱ α (TorusDistribution.ofRealConst c),
      torusBesovNorm_nonneg _ _ _ _, fun _ _ ↦ ⟨hmα, le_rfl⟩⟩, isContOnTorusBesov_const _ hmα,
    fun α' _ ↦ isContOnTorusBesov_const _ (memTorusBesovHolder_ofRealConst hLP α' c),
    fun _ _ ↦ isContOnTorusBesov_const _ hmα,
    isContOnTorusBesov_const _ (memTorusBesovHolder_ofRealConst hLP (2 * α) c),
    ⟨max T 0 ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (TorusDistribution.ofRealConst c), by
      rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le (htT.trans (le_max_left T 0))
        (by positivity)) (torusBesovNorm_nonneg _ _ _ _)⟩, fun _ _ ↦ by simp, fun t _ ↦ ⟨by
      simp_rw [torusBesselInv_zero, pamRenormalizedProduct_zero_noise]
      exact hasTorusDuhamelIntegral_zero t, by
      simp_rw [torusBesselInv_zero, pamRenormalizedProduct_zero_noise]
      rw [torusHeatSemigroup_ofRealConst, torusDuhamelIntegral_zero_dist, add_zero]⟩⟩

private lemma torusHeatSemigroup_singleMode (t : ℝ) (k₀ : Fin d → ℤ) :
    torusHeatSemigroup t (TorusDistribution.singleMode k₀) =
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k₀‖ ^ 2 * max t 0) : ℂ) •
        TorusDistribution.singleMode k₀ := by ext k; by_cases hk : k = k₀ <;> simp [hk]

private lemma torusBesovNorm_heatSemigroup_singleMode_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (β t : ℝ) (k₀ : Fin d → ℤ) :
    torusBesovNorm χ ϱ β (torusHeatSemigroup t (TorusDistribution.singleMode k₀)) ≤
      torusBesovNorm χ ϱ β (TorusDistribution.singleMode k₀) := by
  have hm := (isSmoothTorusDist_singleMode k₀).memTorusBesovHolder hLP β
  rw [torusHeatSemigroup_singleMode]
  refine (torusBesovNorm_smul_le β _ hm).trans
    ((mul_le_mul_of_nonneg_right ?_ (torusBesovNorm_nonneg _ _ _ _)).trans_eq (one_mul _))
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith [Real.pi_pos, sq_nonneg ‖torusFreqVec k₀‖]) (le_max_right t 0))

private lemma isContOnTorusBesov_heatSemigroup_singleMode {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (β : ℝ) (s : Set ℝ) (k₀ : Fin d → ℤ) :
    IsContOnTorusBesov χ ϱ β s
      (fun t ↦ torusHeatSemigroup t (TorusDistribution.singleMode k₀)) := by
  have hm := (isSmoothTorusDist_singleMode k₀).memTorusBesovHolder hLP β
  refine ⟨fun t _ ↦ by dsimp only; rw [torusHeatSemigroup_singleMode]; exact hm.smul _,
    fun t₀ _ ↦ ?_⟩
  let g : ℝ → ℂ := fun t ↦ Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k₀‖ ^ 2 * max t 0)
  have hcg : Continuous g := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)))
  have h0 : Tendsto (fun t : ℝ ↦ ‖g t - g t₀‖ *
      torusBesovNorm χ ϱ β (TorusDistribution.singleMode k₀)) (𝓝[s] t₀) (𝓝 0) := by
    simpa using (((hcg.tendsto t₀).mono_left nhdsWithin_le_nhds).sub_const (g t₀)).norm.mul_const _
  refine squeeze_zero (fun _ ↦ torusBesovNorm_nonneg _ _ _ _) (fun t ↦ ?_) h0
  have hsub : torusHeatSemigroup t (TorusDistribution.singleMode k₀) -
      torusHeatSemigroup t₀ (TorusDistribution.singleMode k₀) =
      (g t - g t₀) • TorusDistribution.singleMode k₀ := by
    rw [torusHeatSemigroup_singleMode t, torusHeatSemigroup_singleMode t₀]
    ext k; by_cases hk : k = k₀ <;> simp [g, hk]
  rw [hsub]
  exact torusBesovNorm_smul_le β (g t - g t₀) hm

/-- **Base Case (under standard Lean axioms) 3 for `pam_paracontrolled_wellPosedness`**: for zero
noise
$(\xi, \Xi) = (0, 0)$ and single Fourier mode $u_0 = e^{2\pi i k_0 \cdot x}$, the time-evolving
heat flow $u(t) = e^{t\Delta} u_0$ solves PAM in both mild and classical senses. -/
theorem isPamMildSolution_singleMode_zeroNoise {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} (hα : 0 ≤ α) (T : ℝ) (k₀ : Fin d → ℤ) :
    IsPamMildSolution χ ϱ α T (TorusDistribution.singleMode k₀) 0 0
      (fun t ↦ torusHeatSemigroup t (TorusDistribution.singleMode k₀))
      (fun t ↦ torusHeatSemigroup t (TorusDistribution.singleMode k₀)) := by
  have hcont := isContOnTorusBesov_heatSemigroup_singleMode hLP α (Set.Icc 0 T) k₀
  have hmα := (isSmoothTorusDist_singleMode k₀).memTorusBesovHolder hLP α
  refine ⟨⟨torusBesovNorm χ ϱ α (TorusDistribution.singleMode k₀), torusBesovNorm_nonneg _ _ _ _,
      fun t _ ↦ ⟨by dsimp only; rw [torusHeatSemigroup_singleMode]; exact hmα.smul _,
        torusBesovNorm_heatSemigroup_singleMode_le hLP α t k₀⟩⟩,
    hcont.mono_set Set.Ioc_subset_Icc_self, fun α' hα' ↦ hcont.mono_exponent hα'.le,
    fun _ _ ↦ hcont, isContOnTorusBesov_heatSemigroup_singleMode hLP (2 * α) (Set.Ioc 0 T) k₀,
    ⟨max T 0 ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (TorusDistribution.singleMode k₀), by
      rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
      exact mul_le_mul (Real.rpow_le_rpow ht0.le (htT.trans (le_max_left T 0)) (by positivity))
        (torusBesovNorm_heatSemigroup_singleMode_le hLP (2 * α) t k₀)
        (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg (le_max_right T 0) _)⟩,
    fun _ _ ↦ by simp, fun t _ ↦ ⟨by
      simp_rw [torusBesselInv_zero, pamRenormalizedProduct_zero_noise]
      exact hasTorusDuhamelIntegral_zero t, by
      simp_rw [torusBesselInv_zero, pamRenormalizedProduct_zero_noise]
      rw [torusDuhamelIntegral_zero_dist, add_zero]⟩⟩

/-- Classical PAM solution for a single Fourier mode under zero noise and zero counterterm. -/
theorem isPamClassicalSolution_singleMode_zeroNoise {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (α T : ℝ) (k₀ : Fin d → ℤ) :
    IsPamClassicalSolution χ ϱ α T (TorusDistribution.singleMode k₀) 0 0
      (fun t ↦ torusHeatSemigroup t (TorusDistribution.singleMode k₀)) := by
  have hcont := isContOnTorusBesov_heatSemigroup_singleMode hLP α (Set.Icc 0 T) k₀
  have hmα := (isSmoothTorusDist_singleMode k₀).memTorusBesovHolder hLP α
  refine ⟨⟨torusBesovNorm χ ϱ α (TorusDistribution.singleMode k₀), torusBesovNorm_nonneg _ _ _ _,
      fun t _ ↦ ⟨by dsimp only; rw [torusHeatSemigroup_singleMode]; exact hmα.smul _,
        torusBesovNorm_heatSemigroup_singleMode_le hLP α t k₀⟩⟩,
    hcont.mono_set Set.Ioc_subset_Icc_self, fun α' hα' ↦ hcont.mono_exponent hα'.le,
    fun _ ↦ hcont, torusHeatSemigroup_zero _, fun t ht k ↦ ?_⟩
  rw [TorusDistribution.ofRealConst_zero, sub_self, torusProduct_zero_right, add_zero]
  let a : ℝ := -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
  have hexp_cpx : HasDerivAt (fun s : ℝ ↦ (Real.exp (a * s) : ℂ))
      ((Real.exp (a * t) * a : ℝ) : ℂ) t := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((Real.hasDerivAt_exp (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a))
  have heq_val : ((Real.exp (a * t) * a : ℝ) : ℂ) * (TorusDistribution.singleMode k₀).val k =
      (torusLaplacian (torusHeatSemigroup t (TorusDistribution.singleMode k₀))).val k := by
    simp only [a, torusLaplacian_val, torusHeatSemigroup_val, max_eq_left ht.1.le,
      Complex.ofReal_mul]; ring
  rw [← heq_val]
  exact ((hexp_cpx.mul_const _).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by
      simp only [a, torusHeatSemigroup_val, max_eq_left hs.le])).hasDerivWithinAt

private lemma false_of_isContOn_Icc_lower {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β T : ℝ}
    (hT : 0 < T) {u : ℝ → TorusDistribution d} (hcont : IsContOnTorusBesov χ ϱ β (Set.Icc 0 T) u)
    (hlower : ∀ t ∈ Set.Ioc 0 T, 1 ≤ torusBesovNorm χ ϱ β (u t - u 0)) : False := by
  have htend : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 T] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
      (Filter.Eventually.of_forall fun n ↦ ⟨(div_pos hT (by positivity)).le,
        div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
  obtain ⟨n, hn⟩ := (((hcont.2 0 ⟨le_rfl, hT.le⟩).comp htend).eventually
    (Metric.ball_mem_nhds 0 one_pos)).exists
  simp only [Function.comp_def, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hn
  linarith [hlower (T / ((n : ℝ) + 2)) ⟨div_pos hT (by positivity),
    div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩]

/-- **standard Lean axioms Erratum / Sharpness Counterexample 1
(`\label{rem:w2m013-pam-initial-erratum}`)**:
for every $d \ge 1$, $\beta \in \mathbb{R}$, and $T > 0$, `torusLacunaryDist d β` fails strong
$\mathcal{C}^\beta$-continuity at $t = 0$ along the free heat semigroup $t \mapsto e^{t\Delta} u_0$.
-/
theorem not_isContOnTorusBesov_heatSemigroup_torusLacunaryDist {hd : 1 ≤ d} (β : ℝ) {T : ℝ}
    (hT : 0 < T) :
    ¬ IsContOnTorusBesov (canonicalLPChi d) (canonicalLPRho d) β (Set.Icc 0 T)
        (fun t ↦ torusHeatSemigroup t (torusLacunaryDist d β)) := fun hcont ↦
  false_of_isContOn_Icc_lower hT hcont fun t ⟨ht0, htT⟩ ↦ by
    let u₀ := torusLacunaryDist d β
    rw [torusHeatSemigroup_zero]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
    have h1 : 1 ≤ (2 : ℝ) ^ m * t :=
      (div_le_iff₀ ht0).mp (hm.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
    have harg : (1 : ℝ) ≤ 4 * Real.pi ^ 2 * (3 * (2 : ℝ) ^ m) ^ 2 * t := by
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hsq : (2 : ℝ) ^ m * t ≤ ((2 : ℝ) ^ m) ^ 2 * t :=
        mul_le_mul_of_nonneg_right (by nlinarith) ht0.le
      nlinarith [mul_pos (by positivity : 0 < ((2 : ℝ) ^ m) ^ 2) ht0]
    have hexp : Real.exp (-4 * Real.pi ^ 2 * (3 * (2 : ℝ) ^ m) ^ 2 * t) ≤ 1 / 2 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      refine (Real.exp_le_exp.mpr (by linarith :
        -4 * Real.pi ^ 2 * (3 * (2 : ℝ) ^ m) ^ 2 * t ≤ -1)).trans ?_
      rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he2
    have hblk : torusLPBlock (canonicalLPChi d) (canonicalLPRho d) ((m : ℤ) + 1)
        (torusHeatSemigroup t u₀) 0 =
        ((Real.exp (-4 * Real.pi ^ 2 * (3 * (2 : ℝ) ^ m) ^ 2 * t) : ℝ) : ℂ) *
          torusLPBlock (canonicalLPChi d) (canonicalLPRho d) ((m : ℤ) + 1) u₀ 0 := by
      rw [torusLPBlock_lacunary_aux (hd := hd) (torusHeatSemigroup t u₀) (fun k hk ↦ by
        rw [torusHeatSemigroup_val]; change _ * torusLacunarySeq d β k = 0
        rw [torusLacunarySeq_of_not β hk, mul_zero]), torusLPBlock_torusLacunaryDist (hd := hd)]
      simp only [show (1 : ℤ) ≤ (m : ℤ) + 1 by omega, ↓reduceIte,
        show ((m : ℤ) + 1 - 1).toNat = m by omega, torusHeatSemigroup_val, max_eq_left ht0.le,
        torusFreqVec_neg, norm_neg, norm_torusFreqVec_lacunaryMode (hd := hd)]
      change _ * torusLacunarySeq d β _ * _ + _ * torusLacunarySeq d β _ * _ = _
      rw [torusLacunarySeq_mode (hd := hd), torusLacunarySeq_neg_mode (hd := hd)]; ring
    have hle := rpow_mul_norm_torusLPBlock_le_torusBesovNorm
      ((hcont.1 t ⟨ht0.le, htT⟩).sub (memTorusBesovHolder_torusLacunaryDist hd β))
      (j := (m : ℤ) + 1) (by omega) 0
    rw [torusLPBlock_sub, Pi.sub_apply, hblk, ← sub_one_mul, norm_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith),
      neg_sub, mul_left_comm, show (((m : ℤ) + 1 : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega,
      rpow_mul_norm_torusLPBlock_lacunary_zero (hd := hd) β m] at hle
    linarith

/-- **standard Lean axioms Erratum / Sharpness Counterexample 2
(`\label{rem:w2m013-pam-initial-erratum}`)**:
for every $\alpha > 0$ and $T > 0$, no paracontrolled mild PAM solution on $[0, T]$ with zero noise
and $u_0 = \text{torusLacunaryDist}\,2\,\alpha \in \mathcal{C}^\alpha \setminus c^\alpha$ can belong
to $C([0, T]; \mathcal{C}^\alpha(\mathbb{T}^2))$. -/
theorem not_exists_contOn_Icc_pamMildSolution_torusLacunaryDist {α T : ℝ} (hα : 0 < α)
    (hT : 0 < T) :
    ¬ ∃ u uSharp : ℝ → TorusDistribution 2,
      IsPamMildSolution (canonicalLPChi 2) (canonicalLPRho 2) α T
        (torusLacunaryDist 2 α) 0 0 u uSharp ∧
      IsContOnTorusBesov (canonicalLPChi 2) (canonicalLPRho 2) α (Set.Icc 0 T) u := by
  rintro ⟨u, uSharp, hmild, hcont⟩
  refine false_of_isContOn_Icc_lower hT hcont fun t ht ↦ ?_
  rw [hmild.initial_eq hT.le]
  have hdec := hmild.2.2.2.2.2.2.1 t ht
  rw [torusBesselInv_zero, torusParaproduct_zero_right, zero_add] at hdec
  have hlit : MemLittleTorusBesovHolder (canonicalLPChi 2) (canonicalLPRho 2) α (u t) := by
    rw [hdec]; exact (hmild.2.2.2.2.1.1 t ht).memLittleTorusBesovHolder_of_lt (by linarith)
  obtain ⟨J, hJ⟩ := hlit.2 1 zero_lt_one; have h1 := hJ (J + 1) (Nat.le_succ J) 0
  have hle := rpow_mul_norm_torusLPBlock_le_torusBesovNorm
    (hlit.1.sub (memTorusBesovHolder_torusLacunaryDist (by omega) α))
    (j := ((J + 1 : ℕ) : ℤ)) (by omega) 0
  have hrev : ‖torusLPBlock (canonicalLPChi 2) (canonicalLPRho 2) ((J + 1 : ℕ) : ℤ)
        (torusLacunaryDist 2 α) 0‖ -
      ‖torusLPBlock (canonicalLPChi 2) (canonicalLPRho 2) ((J + 1 : ℕ) : ℤ) (u t) 0‖ ≤
      ‖torusLPBlock (canonicalLPChi 2) (canonicalLPRho 2) ((J + 1 : ℕ) : ℤ)
        (u t - torusLacunaryDist 2 α) 0‖ := by
    rw [torusLPBlock_sub, Pi.sub_apply, norm_sub_rev]; exact norm_sub_norm_le _ _
  have hmul := mul_le_mul_of_nonneg_left hrev
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((J + 1 : ℕ) : ℝ) * α))
  rw [mul_sub, rpow_mul_norm_torusLPBlock_lacunary_zero (hd := by omega) α J] at hmul
  rw [show (((J + 1 : ℕ) : ℤ) : ℝ) = ((J + 1 : ℕ) : ℝ) by push_cast; rfl] at hle; linarith

end StandardAxiomsBaseCasesAndSharpness

/-! ### Section 3: Canonical Proved Megatheorems -/

section Megatheorems

/-- **Bony Paraproduct Continuity and Gubinelli–Imkeller–Perkowski Paracontrolled Commutator
Theorem** (Bony 1981, *Ann. Sci. ÉNS* 14, 209–246; Gubinelli–Imkeller–Perkowski 2015, *Forum
Math. Pi* 3, e6, Lemmas 2.1 & 2.4; `\label{thm:w2m013-gip-commutator}`). -/
theorem gip_paracontrolled_commutator {d : ℕ} (hd : 1 ≤ d)
    {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ) :
    (∀ α β : ℝ, 0 < α →
      ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
        MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
          MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) ∧
          torusBesovNorm χ ϱ β (torusParaproduct χ ϱ u v) ≤
            C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) ∧
    (∀ α β : ℝ, α < 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
        MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
          MemTorusBesovHolder χ ϱ (α + β) (torusParaproduct χ ϱ u v) ∧
          torusBesovNorm χ ϱ (α + β) (torusParaproduct χ ϱ u v) ≤
            C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) ∧
    (∀ α β : ℝ, 0 < α + β →
      ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
        MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
          HasTorusResonantProduct χ ϱ u v (torusResonant χ ϱ u v) ∧
          MemTorusBesovHolder χ ϱ (α + β) (torusResonant χ ϱ u v) ∧
          torusBesovNorm χ ϱ (α + β) (torusResonant χ ϱ u v) ≤
            C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) ∧
    (∀ α β γ : ℝ, 0 < α → α < 1 → β + γ < 0 → 0 < α + β + γ →
      ∃ C : ℝ, 0 < C ∧ ∀ f g h : TorusDistribution d,
        MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ β g → MemTorusBesovHolder χ ϱ γ h →
          HasTorusCommutator χ ϱ f g h (torusCommutator χ ϱ f g h) ∧
          MemTorusBesovHolder χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ∧
          torusBesovNorm χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ≤
            C * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h) ∧
    (∀ u v : TorusDistribution d, IsSmoothTorusDist u → IsSmoothTorusDist v →
      torusProduct χ ϱ u v =
        TorusDistribution.ofFun (torusContinuousRep χ ϱ u * torusContinuousRep χ ϱ v)) ∧
    (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → ∀ f g h : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ β g → IsSmoothTorusDist h →
        torusCommutator χ ϱ f g h =
          torusResonant χ ϱ (torusParaproduct χ ϱ f g) h -
            torusProduct χ ϱ f (torusResonant χ ϱ g h)) := by
  have _ := hd
  exact
    ⟨fun _ _ hα ↦ torusParaproduct_bound_pos hLP hα,
     fun _ _ hα ↦ torusParaproduct_bound_neg hLP hα,
     fun _ _ hαβ ↦ torusResonant_bound hLP hαβ,
     fun _ _ _ hα0 hα1 hβγ hαβγ ↦ torusCommutator_bound hLP hα0 hα1 hβγ hαβγ,
     fun _ _ hu hv ↦ torusProduct_eq_ofFun_of_pos hLP zero_lt_one zero_lt_one
       (hu.memTorusBesovHolder hLP 1) (hv.memTorusBesovHolder hLP 1),
     fun _ _ hα0 hα1 hβ0 _ _ _ hf hg hh ↦ torusCommutator_eq_smooth hLP hα0 hα1 hβ0 hf hg hh⟩

/-- **2D Parabolic Anderson Model Paracontrolled Well-Posedness and Renormalization Theorem**
(Gubinelli–Imkeller–Perkowski 2015, *Forum Math. Pi* 3, e6, Theorem 5.4;
`\label{thm:w2m013-pam-wellposed}`). -/
theorem pam_paracontrolled_wellPosedness {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) :
    ∃ S SSharp : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 →
        ℝ → TorusDistribution 2,
      (∀ u₀ ξ Ξ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ (S u₀ ξ Ξ) (SSharp u₀ ξ Ξ) ∧
          ∀ v vSharp : ℝ → TorusDistribution 2,
            IsPamMildSolution χ ϱ α T u₀ ξ Ξ v vSharp →
              Set.EqOn v (S u₀ ξ Ξ) (Set.Icc 0 T) ∧ Set.EqOn vSharp (SSharp u₀ ξ Ξ) (Set.Ioc 0 T)) ∧
      (∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧ ∀ u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₁ → IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ →
        MemTorusBesovHolder χ ϱ α u₂ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ α u₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u₂ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ t ∈ Set.Icc 0 T,
          MemTorusBesovHolder χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ∧
          torusBesovNorm χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ≤
            L * pamEnhancedDist χ ϱ α u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u₀ ξ Ξ : TorusDistribution 2),
        IsRadialSmoothMollifier 2 φ → MemTorusBesovHolder χ ϱ α u₀ →
        HasPamEnhancedNoise χ ϱ φ α ξ Ξ →
          (∃ uEps : ℝ → ℝ → TorusDistribution 2, ∀ ε : ℝ, 0 < ε →
            IsPamClassicalSolution χ ϱ α T u₀ (torusMollify φ ε ξ)
              (pamWickConstant φ ε) (uEps ε)) ∧
          ∀ vEps : ℝ → ℝ → TorusDistribution 2,
            (∀ᶠ ε in 𝓝[Set.Ioi 0] 0, IsPamClassicalSolution χ ϱ α T u₀
              (torusMollify φ ε ξ) (pamWickConstant φ ε) (vEps ε)) →
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, ∀ t ∈ Set.Icc 0 T,
              torusBesovNorm χ ϱ α (vEps ε t - S u₀ ξ Ξ t) < δ :=
  pam_paracontrolled_wellPosedness_proof hLP hα_lo hα_hi hT

end Megatheorems

/-! ### Section 4: Standard Corollaries (`@[megatheorem_corollary]`) -/

section MegatheoremCorollaries
private lemma torusBesovNorm_mono_mul_le {d : ℕ} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β₁ β₂ M : ℝ} (hβ : β₁ ≤ β₂) {w : TorusDistribution d}
    (hw : MemTorusBesovHolder χ ϱ β₂ w) (hb : torusBesovNorm χ ϱ β₂ w ≤ M) :
    torusBesovNorm χ ϱ β₁ w ≤ (2 : ℝ) ^ (β₂ - β₁) * M :=
  (torusBesovNorm_le_of_le hβ hw).trans (mul_le_mul_of_nonneg_left hb (by positivity))

private lemma torusBesovNorm_add3_le {d : ℕ} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {u v w : TorusDistribution d} (hu : MemTorusBesovHolder χ ϱ β u)
    (hv : MemTorusBesovHolder χ ϱ β v) (hw : MemTorusBesovHolder χ ϱ β w) :
    torusBesovNorm χ ϱ β (u + v + w) ≤
      torusBesovNorm χ ϱ β u + torusBesovNorm χ ϱ β v + torusBesovNorm χ ϱ β w := by
  linarith [torusBesovNorm_add_le β (hu.add hv) hw, torusBesovNorm_add_le β hu hv]

/-- **Young–Bony Distributional Multiplication Theorem**
(`\label{cor:w2m013-young-besov-product}`). -/
theorem young_bony_besov_product {d : ℕ} (hd : 1 ≤ d)
    {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ)
    {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (min α β) (torusProduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ (min α β) (torusProduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  obtain ⟨hpos, hneg, hres, _, _, _⟩ := gip_paracontrolled_commutator hd hLP
  obtain ⟨C₃, hC₃, hb₃⟩ := hres α β hαβ
  by_cases hαle : α ≤ 0
  · have hβgt : 0 < β := by linarith
    let α' : ℝ := if α < 0 then α else -(β / 2)
    have hα'lt : α' < 0 := by dsimp [α']; split_ifs <;> linarith
    have hα'le : α' ≤ α := by dsimp [α']; split_ifs <;> linarith
    have hα_le_sum : α ≤ α' + β := by dsimp [α']; split_ifs <;> linarith
    obtain ⟨C₁, hC₁, hb₁⟩ := hneg α' β hα'lt; obtain ⟨C₂, hC₂, hb₂⟩ := hpos β α hβgt
    refine ⟨(2 : ℝ) ^ β * C₁ + C₂ + (2 : ℝ) ^ β * C₃, by positivity, fun u v hu hv ↦ ?_⟩
    rw [min_eq_left (hαle.trans hβgt.le)]
    obtain ⟨m1_hi, b1_hi⟩ := hb₁ u v (hu.mono hα'le) hv; obtain ⟨m2, b2⟩ := hb₂ v u hv hu
    obtain ⟨_, m3_hi, b3_hi⟩ := hb₃ u v hu hv
    have hu' := torusBesovNorm_le_of_le hα'le hu
    have hb1' : torusBesovNorm χ ϱ (α' + β) (torusParaproduct χ ϱ u v) ≤
        ((2 : ℝ) ^ (α - α') * C₁) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v :=
      b1_hi.trans (by
        have := mul_le_mul_of_nonneg_left hu' hC₁.le
        have := mul_le_mul_of_nonneg_right this (torusBesovNorm_nonneg χ ϱ β v)
        linarith)
    have h1 := torusBesovNorm_mono_mul_le hα_le_sum m1_hi hb1'
    have h1' : torusBesovNorm χ ϱ α (torusParaproduct χ ϱ u v) ≤
        (2 : ℝ) ^ β * C₁ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
      refine h1.trans_eq ?_
      calc (2 : ℝ) ^ (α' + β - α) * ((2 : ℝ) ^ (α - α') * C₁ *
              torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v)
          = ((2 : ℝ) ^ (α' + β - α) * (2 : ℝ) ^ (α - α')) * C₁ *
              torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by ring
        _ = (2 : ℝ) ^ β * C₁ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
            rw [← Real.rpow_add two_pos, show α' + β - α + (α - α') = β by ring]
    have h3 := torusBesovNorm_mono_mul_le (by linarith : α ≤ α + β) m3_hi b3_hi
    rw [show α + β - α = β by ring] at h3
    refine ⟨((m1_hi.mono hα_le_sum).add m2).add (m3_hi.mono (by linarith)), ?_⟩
    rw [torusProduct_def]
    linarith [torusBesovNorm_add3_le α (m1_hi.mono hα_le_sum) m2 (m3_hi.mono (by linarith))]
  · have hαgt : 0 < α := lt_of_not_ge hαle
    by_cases hβle : β ≤ 0
    · let β' : ℝ := if β < 0 then β else -(α / 2)
      have hβ'lt : β' < 0 := by dsimp [β']; split_ifs <;> linarith
      have hβ'le : β' ≤ β := by dsimp [β']; split_ifs <;> linarith
      have hβ_le_sum : β ≤ β' + α := by dsimp [β']; split_ifs <;> linarith
      obtain ⟨C₁, hC₁, hb₁⟩ := hpos α β hαgt; obtain ⟨C₂, hC₂, hb₂⟩ := hneg β' α hβ'lt
      refine ⟨C₁ + (2 : ℝ) ^ α * C₂ + (2 : ℝ) ^ α * C₃, by positivity, fun u v hu hv ↦ ?_⟩
      rw [min_eq_right (hβle.trans hαgt.le)]
      obtain ⟨m1, b1⟩ := hb₁ u v hu hv; obtain ⟨m2_hi, b2_hi⟩ := hb₂ v u (hv.mono hβ'le) hu
      obtain ⟨_, m3_hi, b3_hi⟩ := hb₃ u v hu hv
      have hv' := torusBesovNorm_le_of_le hβ'le hv
      have hb2' : torusBesovNorm χ ϱ (β' + α) (torusParaproduct χ ϱ v u) ≤
          ((2 : ℝ) ^ (β - β') * C₂) * torusBesovNorm χ ϱ β v * torusBesovNorm χ ϱ α u :=
        b2_hi.trans (by
          have := mul_le_mul_of_nonneg_left hv' hC₂.le
          have := mul_le_mul_of_nonneg_right this (torusBesovNorm_nonneg χ ϱ α u)
          linarith)
      have h2 := torusBesovNorm_mono_mul_le hβ_le_sum m2_hi hb2'
      have h2' : torusBesovNorm χ ϱ β (torusParaproduct χ ϱ v u) ≤
          (2 : ℝ) ^ α * C₂ * torusBesovNorm χ ϱ β v * torusBesovNorm χ ϱ α u := by
        refine h2.trans_eq ?_
        calc (2 : ℝ) ^ (β' + α - β) * ((2 : ℝ) ^ (β - β') * C₂ *
                torusBesovNorm χ ϱ β v * torusBesovNorm χ ϱ α u)
            = ((2 : ℝ) ^ (β' + α - β) * (2 : ℝ) ^ (β - β')) * C₂ *
                torusBesovNorm χ ϱ β v * torusBesovNorm χ ϱ α u := by ring
          _ = (2 : ℝ) ^ α * C₂ * torusBesovNorm χ ϱ β v * torusBesovNorm χ ϱ α u := by
              rw [← Real.rpow_add two_pos, show β' + α - β + (β - β') = α by ring]
      have h3 := torusBesovNorm_mono_mul_le (by linarith : β ≤ α + β) m3_hi b3_hi
      rw [show α + β - β = α by ring] at h3
      refine ⟨(m1.add (m2_hi.mono hβ_le_sum)).add (m3_hi.mono (by linarith)), ?_⟩
      rw [torusProduct_def]
      linarith [torusBesovNorm_add3_le β m1 (m2_hi.mono hβ_le_sum) (m3_hi.mono (by linarith))]
    · have hβgt : 0 < β := lt_of_not_ge hβle
      obtain ⟨C₁, hC₁, hb₁⟩ := hpos α β hαgt; obtain ⟨C₂, hC₂, hb₂⟩ := hpos β α hβgt
      let e1 := (2 : ℝ) ^ (β - min α β); let e2 := (2 : ℝ) ^ (α - min α β)
      let e3 := (2 : ℝ) ^ (α + β - min α β)
      refine ⟨e1 * C₁ + e2 * C₂ + e3 * C₃, by positivity, fun u v hu hv ↦ ?_⟩
      obtain ⟨m1_hi, b1_hi⟩ := hb₁ u v hu hv; obtain ⟨m2_hi, b2_hi⟩ := hb₂ v u hv hu
      obtain ⟨_, m3_hi, b3_hi⟩ := hb₃ u v hu hv
      have h1 := torusBesovNorm_mono_mul_le (min_le_right α β) m1_hi b1_hi
      have h2 := torusBesovNorm_mono_mul_le (min_le_left α β) m2_hi b2_hi
      have h3 := torusBesovNorm_mono_mul_le ((min_le_left α β).trans (by linarith)) m3_hi b3_hi
      refine ⟨((m1_hi.mono (min_le_right α β)).add (m2_hi.mono (min_le_left α β))).add
        (m3_hi.mono ((min_le_left α β).trans (by linarith))), ?_⟩
      rw [torusProduct_def]; dsimp only [e1, e2, e3]
      linarith [torusBesovNorm_add3_le (min α β) (m1_hi.mono (min_le_right α β))
        (m2_hi.mono (min_le_left α β)) (m3_hi.mono ((min_le_left α β).trans (by linarith)))]

/-- Smooth classical consistency of the Bony–Young product
(`\label{cor:w2m013-young-besov-product}`). -/
theorem young_bony_besov_product_smooth {d : ℕ} (hd : 1 ≤ d)
    {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ)
    {u v : TorusDistribution d} (hu : IsSmoothTorusDist u) (hv : IsSmoothTorusDist v) :
    torusProduct χ ϱ u v =
      TorusDistribution.ofFun (torusContinuousRep χ ϱ u * torusContinuousRep χ ϱ v) :=
  (gip_paracontrolled_commutator hd hLP).2.2.2.2.1 u v hu hv

/-- **Paracontrolled Renormalized Product Closure and Local Lipschitz Continuity**
(`\label{cor:w2m013-paracontrolled-product-closure}`). -/
theorem paracontrolled_product_closure {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ X ξ Ξ u u' : TorusDistribution 2,
      MemTorusBesovHolder χ ϱ (α - 2) ξ → MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ →
      IsParacontrolled χ ϱ α α u u' X →
        MemTorusBesovHolder χ ϱ (α - 2)
          (pamRenormalizedProduct χ ϱ X ξ Ξ u u' (torusParacontrolledRem χ ϱ u u' X)) ∧
        torusBesovNorm χ ϱ (α - 2)
          (pamRenormalizedProduct χ ϱ X ξ Ξ u u' (torusParacontrolledRem χ ϱ u u' X)) ≤
          C * (torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ (α - 2) ξ +
            torusBesovNorm χ ϱ α u' *
              (torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ +
                torusBesovNorm χ ϱ (2 * α - 2) Ξ) +
            torusBesovNorm χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u u' X) *
              torusBesovNorm χ ϱ (α - 2) ξ)) ∧
    (∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧ ∀ X₁ ξ₁ Ξ₁ u₁ u'₁ X₂ ξ₂ Ξ₂ u₂ u'₂ : TorusDistribution 2,
      MemTorusBesovHolder χ ϱ (α - 2) ξ₁ → MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ₁ →
      IsParacontrolled χ ϱ α α u₁ u'₁ X₁ →
      MemTorusBesovHolder χ ϱ (α - 2) ξ₂ → MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ₂ →
      IsParacontrolled χ ϱ α α u₂ u'₂ X₂ →
      torusBesovNorm χ ϱ α X₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
      torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u'₁ ≤ R →
      torusBesovNorm χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u₁ u'₁ X₁) ≤ R →
      torusBesovNorm χ ϱ α X₂ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R →
      torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R → torusBesovNorm χ ϱ α u'₂ ≤ R →
      torusBesovNorm χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u₂ u'₂ X₂) ≤ R →
        torusBesovNorm χ ϱ (α - 2)
          (pamRenormalizedProduct χ ϱ X₁ ξ₁ Ξ₁ u₁ u'₁ (torusParacontrolledRem χ ϱ u₁ u'₁ X₁) -
            pamRenormalizedProduct χ ϱ X₂ ξ₂ Ξ₂ u₂ u'₂ (torusParacontrolledRem χ ϱ u₂ u'₂ X₂)) ≤
          L * (torusBesovNorm χ ϱ α (u'₁ - u'₂) +
            torusBesovNorm χ ϱ (2 * α)
              (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂) +
            torusBesovNorm χ ϱ α (X₁ - X₂) +
            torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
            torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂))) := by
  obtain ⟨hpos, hneg, hres, hcomm, _, _⟩ := gip_paracontrolled_commutator (d := 2) (by omega) hLP
  obtain ⟨C₀, hC₀, hb₀⟩ := hpos α α (by linarith)
  obtain ⟨C₁, hC₁, hb₁⟩ := hpos α (α - 2) (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := hneg (α - 2) α (by linarith)
  obtain ⟨C₃, hC₃, hb₃⟩ := hres (2 * α) (α - 2) (by linarith)
  obtain ⟨C₄, hC₄, hb₄⟩ := hcomm α α (α - 2) (by linarith) hα_hi (by linarith) (by linarith)
  obtain ⟨C₅, hC₅, hb₅⟩ := young_bony_besov_product (d := 2) (by omega) hLP
    (α := α) (β := 2 * α - 2) (by linarith)
  let K1 := C₁ + (2 : ℝ) ^ α * C₂; let K2 := (2 : ℝ) ^ (2 * α) * C₄
  let K3 := (2 : ℝ) ^ α * C₅; let K4 := (2 : ℝ) ^ (2 * α) * C₃
  let C := K1 + K2 + K3 + K4
  have hC : 0 < C := by positivity
  have hsingle : ∀ X ξ Ξ u u' uSharp : TorusDistribution 2,
      MemTorusBesovHolder χ ϱ α X → MemTorusBesovHolder χ ϱ (α - 2) ξ →
      MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ → MemTorusBesovHolder χ ϱ α u →
      MemTorusBesovHolder χ ϱ α u' → MemTorusBesovHolder χ ϱ (2 * α) uSharp →
        MemTorusBesovHolder χ ϱ (α - 2) (pamRenormalizedProduct χ ϱ X ξ Ξ u u' uSharp) ∧
        torusBesovNorm χ ϱ (α - 2) (pamRenormalizedProduct χ ϱ X ξ Ξ u u' uSharp) ≤
          C * (torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ (α - 2) ξ +
            torusBesovNorm χ ϱ α u' *
              (torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ +
                torusBesovNorm χ ϱ (2 * α - 2) Ξ) +
            torusBesovNorm χ ϱ (2 * α) uSharp * torusBesovNorm χ ϱ (α - 2) ξ) := by
    intro X ξ Ξ u u' uSharp hX hξ hΞ hu hu' huSharp
    obtain ⟨m1, b1⟩ := hb₁ u ξ hu hξ; obtain ⟨m2_hi, b2_hi⟩ := hb₂ ξ u hξ hu
    obtain ⟨_, m3_hi, b3_hi⟩ := hb₃ uSharp ξ huSharp hξ
    obtain ⟨_, m4_hi, b4_hi⟩ := hb₄ u' X ξ hu' hX hξ; obtain ⟨m5_min, b5_min⟩ := hb₅ u' Ξ hu' hΞ
    rw [min_eq_right (by linarith : 2 * α - 2 ≤ α)] at m5_min b5_min
    have m2 := m2_hi.mono (by linarith : α - 2 ≤ (α - 2) + α)
    have m3 := m3_hi.mono (by linarith : α - 2 ≤ 2 * α + (α - 2))
    have m4 := m4_hi.mono (by linarith : α - 2 ≤ α + α + (α - 2))
    have m5 := m5_min.mono (by linarith : α - 2 ≤ 2 * α - 2)
    refine ⟨(((m1.add m2).add m3).add m4).add m5, ?_⟩; rw [pamRenormalizedProduct_apply]
    have t5 := torusBesovNorm_add3_le (α - 2) ((m1.add m2).add m3) m4 m5
    have t3 := torusBesovNorm_add3_le (α - 2) m1 m2 m3
    have b2 := torusBesovNorm_mono_mul_le (by linarith : α - 2 ≤ (α - 2) + α) m2_hi b2_hi
    have b3 := torusBesovNorm_mono_mul_le (by linarith : α - 2 ≤ 2 * α + (α - 2)) m3_hi b3_hi
    have b4 := torusBesovNorm_mono_mul_le (by linarith : α - 2 ≤ α + α + (α - 2)) m4_hi b4_hi
    have b5 := torusBesovNorm_mono_mul_le (by linarith : α - 2 ≤ 2 * α - 2) m5_min b5_min
    rw [show (α - 2) + α - (α - 2) = α by ring] at b2
    rw [show 2 * α + (α - 2) - (α - 2) = 2 * α by ring] at b3
    rw [show α + α + (α - 2) - (α - 2) = 2 * α by ring] at b4
    rw [show 2 * α - 2 - (α - 2) = α by ring] at b5
    have hK1 : 0 < K1 := by positivity
    have hK2 : 0 < K2 := by positivity
    have hK3 : 0 < K3 := by positivity
    have hK4 : 0 < K4 := by positivity
    have hn := torusBesovNorm_nonneg χ ϱ
    have p1 := mul_nonneg (hn α u) (hn (α - 2) ξ)
    have p2 := mul_nonneg (mul_nonneg (hn α u') (hn α X)) (hn (α - 2) ξ)
    have p3 := mul_nonneg (hn α u') (hn (2 * α - 2) Ξ)
    have p4 := mul_nonneg (hn (2 * α) uSharp) (hn (α - 2) ξ)
    dsimp only [C, K1, K2, K3, K4] at hK1 hK2 hK3 hK4 ⊢; nlinarith
  refine ⟨⟨C, hC, fun X ξ Ξ u u' hξ hΞ hpara ↦ hsingle X ξ Ξ u u' _ hpara.2.2.1 hξ hΞ hpara.1
    hpara.2.1 (by simpa [show α + α = 2 * α by ring] using hpara.2.2.2)⟩, fun R hR ↦ ?_⟩
  have hres_subL : ∀ {β₁ β₂ : ℝ} {a₁ a₂ b : TorusDistribution 2}, 0 < β₁ + β₂ →
      MemTorusBesovHolder χ ϱ β₁ a₁ → MemTorusBesovHolder χ ϱ β₁ a₂ →
      MemTorusBesovHolder χ ϱ β₂ b →
      torusResonant χ ϱ (a₁ - a₂) b = torusResonant χ ϱ a₁ b - torusResonant χ ϱ a₂ b := by
    intro β₁ β₂ a₁ a₂ b hβ ha₁ ha₂ hb; obtain ⟨_, _, hr⟩ := hres β₁ β₂ hβ
    exact (HasTorusResonantProduct.eq_torusResonant (fun k ↦ by
      simpa only [Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib,
        torusBlockMulHat_sub_left] using ((hr a₁ b ha₁ hb).1 k).sub ((hr a₂ b ha₂ hb).1 k))).symm
  have hres_subR : ∀ {β₁ β₂ : ℝ} {a b₁ b₂ : TorusDistribution 2}, 0 < β₁ + β₂ →
      MemTorusBesovHolder χ ϱ β₁ a → MemTorusBesovHolder χ ϱ β₂ b₁ →
      MemTorusBesovHolder χ ϱ β₂ b₂ →
      torusResonant χ ϱ a (b₁ - b₂) = torusResonant χ ϱ a b₁ - torusResonant χ ϱ a b₂ := by
    intro β₁ β₂ a b₁ b₂ hβ ha hb₁ hb₂; obtain ⟨_, _, hr⟩ := hres β₁ β₂ hβ
    exact (HasTorusResonantProduct.eq_torusResonant (fun k ↦ by
      simpa only [Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib,
        torusBlockMulHat_sub_right] using ((hr a b₁ ha hb₁).1 k).sub ((hr a b₂ ha hb₂).1 k))).symm
  have hprod_subL : ∀ {β₁ β₂ : ℝ} {a₁ a₂ b : TorusDistribution 2}, 0 < β₁ + β₂ →
      MemTorusBesovHolder χ ϱ β₁ a₁ → MemTorusBesovHolder χ ϱ β₁ a₂ →
      MemTorusBesovHolder χ ϱ β₂ b →
      torusProduct χ ϱ (a₁ - a₂) b = torusProduct χ ϱ a₁ b - torusProduct χ ϱ a₂ b := by
    intro β₁ β₂ a₁ a₂ b hβ ha₁ ha₂ hb
    simp only [torusProduct_def, torusParaproduct_sub_left hLP ha₁ ha₂ hb,
      torusParaproduct_sub_right hLP hb ha₁ ha₂, hres_subL hβ ha₁ ha₂ hb]; abel
  have hprod_subR : ∀ {β₁ β₂ : ℝ} {a b₁ b₂ : TorusDistribution 2}, 0 < β₁ + β₂ →
      MemTorusBesovHolder χ ϱ β₁ a → MemTorusBesovHolder χ ϱ β₂ b₁ →
      MemTorusBesovHolder χ ϱ β₂ b₂ →
      torusProduct χ ϱ a (b₁ - b₂) = torusProduct χ ϱ a b₁ - torusProduct χ ϱ a b₂ := by
    intro β₁ β₂ a b₁ b₂ hβ ha hb₁ hb₂
    simp only [torusProduct_def, torusParaproduct_sub_right hLP ha hb₁ hb₂,
      torusParaproduct_sub_left hLP hb₁ hb₂ ha, hres_subR hβ ha hb₁ hb₂]; abel
  have hcomm_subL : ∀ {f₁ f₂ g h : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α f₁ → MemTorusBesovHolder χ ϱ α f₂ →
      MemTorusBesovHolder χ ϱ α g → MemTorusBesovHolder χ ϱ (α - 2) h →
      torusCommutator χ ϱ (f₁ - f₂) g h =
        torusCommutator χ ϱ f₁ g h - torusCommutator χ ϱ f₂ g h := by
    intro f₁ f₂ g h hf₁ hf₂ hg hh
    refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
    have hsh : ∀ j : ℕ, torusCommutatorShell χ ϱ j (f₁ - f₂) g h =
        torusCommutatorShell χ ϱ j f₁ g h - torusCommutatorShell χ ϱ j f₂ g h := fun j ↦ by
      rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
        ← Finset.sum_sub_distrib, torusParaproduct_sub_left hLP hf₁ hf₂ hg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [torusBlockMulDist_sub_left hLP, hprod_subL (by linarith : 0 < α + 1) hf₁ hf₂
        ((isSmoothTorusDist_torusBlockMulDist hLP i _ g h).memTorusBesovHolder hLP 1)]; abel
    simpa only [hsh, Submodule.coe_sub, Pi.sub_apply] using
      ((hb₄ f₁ g h hf₁ hg hh).1 k).sub ((hb₄ f₂ g h hf₂ hg hh).1 k)
  have hcomm_subM : ∀ {f g₁ g₂ h : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ α g₁ →
      MemTorusBesovHolder χ ϱ α g₂ → MemTorusBesovHolder χ ϱ (α - 2) h →
      torusCommutator χ ϱ f (g₁ - g₂) h =
        torusCommutator χ ϱ f g₁ h - torusCommutator χ ϱ f g₂ h := by
    intro f g₁ g₂ h hf hg₁ hg₂ hh
    refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
    have hsh : ∀ j : ℕ, torusCommutatorShell χ ϱ j f (g₁ - g₂) h =
        torusCommutatorShell χ ϱ j f g₁ h - torusCommutatorShell χ ϱ j f g₂ h := fun j ↦ by
      rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
        ← Finset.sum_sub_distrib, torusParaproduct_sub_right hLP hf hg₁ hg₂]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [torusBlockMulDist_sub_left hLP, torusBlockMulDist_sub_left hLP,
        hprod_subR (by linarith : 0 < α + 1) hf
          ((isSmoothTorusDist_torusBlockMulDist hLP i _ g₁ h).memTorusBesovHolder hLP 1)
          ((isSmoothTorusDist_torusBlockMulDist hLP i _ g₂ h).memTorusBesovHolder hLP 1)]; abel
    simpa only [hsh, Submodule.coe_sub, Pi.sub_apply] using
      ((hb₄ f g₁ h hf hg₁ hh).1 k).sub ((hb₄ f g₂ h hf hg₂ hh).1 k)
  have hcomm_subR : ∀ {f g h₁ h₂ : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ α g →
      MemTorusBesovHolder χ ϱ (α - 2) h₁ → MemTorusBesovHolder χ ϱ (α - 2) h₂ →
      torusCommutator χ ϱ f g (h₁ - h₂) =
        torusCommutator χ ϱ f g h₁ - torusCommutator χ ϱ f g h₂ := by
    intro f g h₁ h₂ hf hg hh₁ hh₂
    refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
    have hsh : ∀ j : ℕ, torusCommutatorShell χ ϱ j f g (h₁ - h₂) =
        torusCommutatorShell χ ϱ j f g h₁ - torusCommutatorShell χ ϱ j f g h₂ := fun j ↦ by
      rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [torusBlockMulDist_sub_right hLP, torusBlockMulDist_sub_right hLP,
        hprod_subR (by linarith : 0 < α + 1) hf
          ((isSmoothTorusDist_torusBlockMulDist hLP i _ g h₁).memTorusBesovHolder hLP 1)
          ((isSmoothTorusDist_torusBlockMulDist hLP i _ g h₂).memTorusBesovHolder hLP 1)]; abel
    simpa only [hsh, Submodule.coe_sub, Pi.sub_apply] using
      ((hb₄ f g h₁ hf hg hh₁).1 k).sub ((hb₄ f g h₂ hf hg hh₂).1 k)
  let L := C * (2 * C₀ * R ^ 2 + 2 * (2 : ℝ) ^ α * R + 2 * R ^ 2 + 2 * R) +
    (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2
  refine ⟨L, by positivity, fun X₁ ξ₁ Ξ₁ u₁ u'₁ X₂ ξ₂ Ξ₂ u₂ u'₂
    hξ₁ hΞ₁ hpara₁ hξ₂ hΞ₂ hpara₂ bX₁ bξ₁ bΞ₁ bu'₁ bs₁ bX₂ bξ₂ bΞ₂ bu'₂ bs₂ ↦ ?_⟩
  have hu₁ := hpara₁.1; have hu'₁ := hpara₁.2.1; have hX₁ := hpara₁.2.2.1
  have hs₁ : MemTorusBesovHolder χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u₁ u'₁ X₁) := by
    simpa [show α + α = 2 * α by ring] using hpara₁.2.2.2
  have hu₂ := hpara₂.1; have hu'₂ := hpara₂.2.1; have hX₂ := hpara₂.2.2.1
  have hs₂ : MemTorusBesovHolder χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u₂ u'₂ X₂) := by
    simpa [show α + α = 2 * α by ring] using hpara₂.2.2.2
  have hdec : pamRenormalizedProduct χ ϱ X₁ ξ₁ Ξ₁ u₁ u'₁ (torusParacontrolledRem χ ϱ u₁ u'₁ X₁) -
      pamRenormalizedProduct χ ϱ X₂ ξ₂ Ξ₂ u₂ u'₂ (torusParacontrolledRem χ ϱ u₂ u'₂ X₂) =
      pamRenormalizedProduct χ ϱ X₁ ξ₁ Ξ₁ (u₁ - u₂) (u'₁ - u'₂)
        (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂) +
      torusCommutator χ ϱ u'₂ (X₁ - X₂) ξ₁ +
      pamRenormalizedProduct χ ϱ X₂ (ξ₁ - ξ₂) (Ξ₁ - Ξ₂) u₂ u'₂
        (torusParacontrolledRem χ ϱ u₂ u'₂ X₂) := by
    simp only [pamRenormalizedProduct_apply,
      torusParaproduct_sub_left hLP hu₁ hu₂ hξ₁, torusParaproduct_sub_right hLP hu₂ hξ₁ hξ₂,
      torusParaproduct_sub_right hLP hξ₁ hu₁ hu₂, torusParaproduct_sub_left hLP hξ₁ hξ₂ hu₂,
      hres_subL (by linarith : 0 < 2 * α + (α - 2)) hs₁ hs₂ hξ₁,
      hres_subR (by linarith : 0 < 2 * α + (α - 2)) hs₂ hξ₁ hξ₂,
      hcomm_subL hu'₁ hu'₂ hX₁ hξ₁, hcomm_subM hu'₂ hX₁ hX₂ hξ₁, hcomm_subR hu'₂ hX₂ hξ₁ hξ₂,
      hprod_subL (by linarith : 0 < α + (2 * α - 2)) hu'₁ hu'₂ hΞ₁,
      hprod_subR (by linarith : 0 < α + (2 * α - 2)) hu'₂ hΞ₁ hΞ₂]; abel
  obtain ⟨mA, bA⟩ := hsingle X₁ ξ₁ Ξ₁ (u₁ - u₂) (u'₁ - u'₂)
    (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂)
    hX₁ hξ₁ hΞ₁ (hu₁.sub hu₂) (hu'₁.sub hu'₂) (hs₁.sub hs₂)
  obtain ⟨_, mB_hi, bB_hi⟩ := hb₄ u'₂ (X₁ - X₂) ξ₁ hu'₂ (hX₁.sub hX₂) hξ₁
  have mB := mB_hi.mono (by linarith : α - 2 ≤ α + α + (α - 2))
  have bB := torusBesovNorm_mono_mul_le (by linarith : α - 2 ≤ α + α + (α - 2)) mB_hi bB_hi
  rw [show α + α + (α - 2) - (α - 2) = 2 * α by ring] at bB
  obtain ⟨mC, bC⟩ := hsingle X₂ (ξ₁ - ξ₂) (Ξ₁ - Ξ₂) u₂ u'₂ (torusParacontrolledRem χ ϱ u₂ u'₂ X₂)
    hX₂ (hξ₁.sub hξ₂) (hΞ₁.sub hΞ₂) hu₂ hu'₂ hs₂
  have hu2_eq : u₂ = torusParaproduct χ ϱ u'₂ X₂ + torusParacontrolledRem χ ϱ u₂ u'₂ X₂ := by
    rw [torusParacontrolledRem_apply]; abel
  obtain ⟨mp2, bp2⟩ := hb₀ u'₂ X₂ hu'₂ hX₂
  have bu2 : torusBesovNorm χ ϱ α u₂ ≤ C₀ * R ^ 2 + (2 : ℝ) ^ α * R := by
    rw [hu2_eq]
    have htri := torusBesovNorm_add_le α mp2 (hs₂.mono (by linarith : α ≤ 2 * α))
    have hsm := torusBesovNorm_mono_mul_le (by linarith : α ≤ 2 * α) hs₂ bs₂
    rw [show 2 * α - α = α by ring] at hsm
    have hn := torusBesovNorm_nonneg χ ϱ
    have hmul : torusBesovNorm χ ϱ α u'₂ * torusBesovNorm χ ϱ α X₂ ≤ R ^ 2 :=
      (mul_le_mul bu'₂ bX₂ (hn α X₂) hR.le).trans_eq (sq R).symm
    have hbp : C₀ * torusBesovNorm χ ϱ α u'₂ * torusBesovNorm χ ϱ α X₂ ≤ C₀ * R ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul hC₀.le
    linarith
  have hu_diff_eq : u₁ - u₂ = torusParaproduct χ ϱ (u'₁ - u'₂) X₁ +
      torusParaproduct χ ϱ u'₂ (X₁ - X₂) +
      (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂) := by
    rw [torusParaproduct_sub_left hLP hu'₁ hu'₂ hX₁, torusParaproduct_sub_right hLP hu'₂ hX₁ hX₂,
      torusParacontrolledRem_apply, torusParacontrolledRem_apply]; abel
  obtain ⟨mpd1, bpd1⟩ := hb₀ (u'₁ - u'₂) X₁ (hu'₁.sub hu'₂) hX₁
  obtain ⟨mpd2, bpd2⟩ := hb₀ u'₂ (X₁ - X₂) hu'₂ (hX₁.sub hX₂)
  have bu_diff : torusBesovNorm χ ϱ α (u₁ - u₂) ≤
      C₀ * R * torusBesovNorm χ ϱ α (u'₁ - u'₂) + C₀ * R * torusBesovNorm χ ϱ α (X₁ - X₂) +
        (2 : ℝ) ^ α * torusBesovNorm χ ϱ (2 * α)
          (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂) := by
    rw [hu_diff_eq]
    have htri := torusBesovNorm_add3_le α mpd1 mpd2
      ((hs₁.sub hs₂).mono (by linarith : α ≤ 2 * α))
    have hsm := torusBesovNorm_le_of_le (by linarith : α ≤ 2 * α) (hs₁.sub hs₂)
    rw [show 2 * α - α = α by ring] at hsm
    have hn := torusBesovNorm_nonneg χ ϱ
    have h1 : C₀ * torusBesovNorm χ ϱ α (u'₁ - u'₂) * torusBesovNorm χ ϱ α X₁ ≤
        C₀ * R * torusBesovNorm χ ϱ α (u'₁ - u'₂) := by
      have := mul_le_mul_of_nonneg_left bX₁ (mul_nonneg hC₀.le (hn α (u'₁ - u'₂)))
      linarith
    have h2 : C₀ * torusBesovNorm χ ϱ α u'₂ * torusBesovNorm χ ϱ α (X₁ - X₂) ≤
        C₀ * R * torusBesovNorm χ ϱ α (X₁ - X₂) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bu'₂ hC₀.le) (hn α (X₁ - X₂))
    linarith
  rw [hdec]
  have htri := torusBesovNorm_add3_le (α - 2) mA mB mC
  have hn := torusBesovNorm_nonneg χ ϱ
  set du' := torusBesovNorm χ ϱ α (u'₁ - u'₂)
  set dX := torusBesovNorm χ ϱ α (X₁ - X₂)
  set dξ := torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂)
  set dΞ := torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  set ds := torusBesovNorm χ ϱ (2 * α)
    (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂)
  have hdu' : 0 ≤ du' := hn α _
  have hdX : 0 ≤ dX := hn α _
  have hdξ : 0 ≤ dξ := hn (α - 2) _
  have hdΞ : 0 ≤ dΞ := hn (2 * α - 2) _
  have hds : 0 ≤ ds := hn (2 * α) _
  have hA1 : torusBesovNorm χ ϱ α (u₁ - u₂) * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤
      (C₀ * R * du' + C₀ * R * dX + (2 : ℝ) ^ α * ds) * R :=
    mul_le_mul bu_diff bξ₁ (hn (α - 2) ξ₁) (by positivity)
  have hA2 : du' * (torusBesovNorm χ ϱ α X₁ * torusBesovNorm χ ϱ (α - 2) ξ₁ +
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁) ≤ du' * (R ^ 2 + R) :=
    mul_le_mul_of_nonneg_left
      (add_le_add ((mul_le_mul bX₁ bξ₁ (hn (α - 2) ξ₁) hR.le).trans_eq (sq R).symm) bΞ₁) hdu'
  have hA3 : ds * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ ds * R := mul_le_mul_of_nonneg_left bξ₁ hds
  have hA : torusBesovNorm χ ϱ (α - 2) (pamRenormalizedProduct χ ϱ X₁ ξ₁ Ξ₁ (u₁ - u₂) (u'₁ - u'₂)
      (torusParacontrolledRem χ ϱ u₁ u'₁ X₁ - torusParacontrolledRem χ ϱ u₂ u'₂ X₂)) ≤
      C * (C₀ * R ^ 2 + R ^ 2 + R) * du' + C * ((2 : ℝ) ^ α * R + R) * ds +
        C * (C₀ * R ^ 2) * dX :=
    (bA.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA1 hA2) hA3) hC.le)).trans_eq
      (by ring)
  have hB' : torusBesovNorm χ ϱ (α - 2) (torusCommutator χ ϱ u'₂ (X₁ - X₂) ξ₁) ≤
      (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 * dX := by
    have h1 : torusBesovNorm χ ϱ α u'₂ * dX * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R ^ 2 * dX := by
      have h1a := mul_le_mul_of_nonneg_right bu'₂ hdX
      have h1b := mul_le_mul h1a bξ₁ (hn (α - 2) ξ₁) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * α) * C₄)
    exact bB.trans (by linarith)
  have hC1 : torusBesovNorm χ ϱ α u₂ * dξ ≤ (C₀ * R ^ 2 + (2 : ℝ) ^ α * R) * dξ :=
    mul_le_mul_of_nonneg_right bu2 hdξ
  have hC2 : torusBesovNorm χ ϱ α u'₂ * (torusBesovNorm χ ϱ α X₂ * dξ + dΞ) ≤
      R * (R * dξ + dΞ) :=
    mul_le_mul bu'₂ (add_le_add (mul_le_mul_of_nonneg_right bX₂ hdξ) le_rfl)
      (add_nonneg (mul_nonneg (hn α X₂) hdξ) hdΞ) hR.le
  have hC3 : torusBesovNorm χ ϱ (2 * α) (torusParacontrolledRem χ ϱ u₂ u'₂ X₂) * dξ ≤ R * dξ :=
    mul_le_mul_of_nonneg_right bs₂ hdξ
  have hC' : torusBesovNorm χ ϱ (α - 2) (pamRenormalizedProduct χ ϱ X₂ (ξ₁ - ξ₂) (Ξ₁ - Ξ₂)
      u₂ u'₂ (torusParacontrolledRem χ ϱ u₂ u'₂ X₂)) ≤
      C * (C₀ * R ^ 2 + (2 : ℝ) ^ α * R + R ^ 2 + R) * dξ + C * R * dΞ :=
    (bC.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hC1 hC2) hC3) hC.le)).trans_eq
      (by ring)
  have hL1 : C * (C₀ * R ^ 2 + R ^ 2 + R) ≤ L := by
    dsimp [L]; have : 0 ≤ C * (C₀ * R ^ 2 + 2 * (2 : ℝ) ^ α * R + R ^ 2 + R) +
      (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 := by positivity
    linarith
  have hL2 : C * ((2 : ℝ) ^ α * R + R) ≤ L := by
    dsimp [L]; have : 0 ≤ C * (2 * C₀ * R ^ 2 + (2 : ℝ) ^ α * R + 2 * R ^ 2 + R) +
      (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 := by positivity
    linarith
  have hL3 : C * (C₀ * R ^ 2) + (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 ≤ L := by
    dsimp [L]; have : 0 ≤ C * (C₀ * R ^ 2 + 2 * (2 : ℝ) ^ α * R + 2 * R ^ 2 + 2 * R) := by
      positivity
    linarith
  have hL4 : C * (C₀ * R ^ 2 + (2 : ℝ) ^ α * R + R ^ 2 + R) ≤ L := by
    dsimp [L]; have : 0 ≤ C * (C₀ * R ^ 2 + (2 : ℝ) ^ α * R + R ^ 2 + R) +
      (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 := by positivity
    linarith
  have hL5 : C * R ≤ L := by
    dsimp [L]; have : 0 ≤ C * (2 * C₀ * R ^ 2 + 2 * (2 : ℝ) ^ α * R + 2 * R ^ 2 + R) +
      (2 : ℝ) ^ (2 * α) * C₄ * R ^ 2 := by positivity
    linarith
  have hm1 := mul_le_mul_of_nonneg_right hL1 hdu'
  have hm2 := mul_le_mul_of_nonneg_right hL2 hds
  have hm3 := mul_le_mul_of_nonneg_right hL3 hdX
  have hm4 := mul_le_mul_of_nonneg_right hL4 hdξ
  have hm5 := mul_le_mul_of_nonneg_right hL5 hdΞ
  linarith

/-- **Smooth Consistency of the Renormalized Paracontrolled Product**
(`\label{cor:w2m013-paracontrolled-product-closure}`). -/
theorem pamRenormalizedProduct_eq_smooth {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1)
    {X ξ u u' : TorusDistribution 2} (c : ℝ) (hX : MemTorusBesovHolder χ ϱ α X)
    (hu : MemTorusBesovHolder χ ϱ α u) (hu' : MemTorusBesovHolder χ ϱ α u')
    (hξ : IsSmoothTorusDist ξ) :
    pamRenormalizedProduct χ ϱ X ξ
        (torusResonant χ ϱ X ξ - TorusDistribution.ofRealConst c) u u'
        (torusParacontrolledRem χ ϱ u u' X) =
      torusProduct χ ϱ u ξ - (c : ℂ) • u' := by
  obtain ⟨hpos, _, hres, _, _, hsmooth⟩ := gip_paracontrolled_commutator (d := 2) (by omega) hLP
  have hξ1 := hξ.memTorusBesovHolder hLP 1
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨_, _, hpara_bd⟩ := hpos α α hα0; have hpara := (hpara_bd u' X hu' hX).1
  obtain ⟨_, _, hres_bd⟩ := hres α 1 hα1; have hR := (hres_bd X ξ hX hξ1).2.1
  have hres_rem : torusResonant χ ϱ (torusParacontrolledRem χ ϱ u u' X) ξ =
      torusResonant χ ϱ u ξ - torusResonant χ ϱ (torusParaproduct χ ϱ u' X) ξ := by
    rw [torusParacontrolledRem_apply]
    exact (HasTorusResonantProduct.eq_torusResonant (fun k ↦ by
      simpa only [Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib,
        torusBlockMulHat_sub_left] using
          ((hres_bd u ξ hu hξ1).1 k).sub ((hres_bd _ ξ hpara hξ1).1 k))).symm
  have huc := memTorusBesovHolder_ofRealConst hLP (α + 1) c
  obtain ⟨_, _, hrb⟩ := hres α (α + 1) (by linarith)
  have hres_c : torusResonant χ ϱ u' (torusResonant χ ϱ X ξ - TorusDistribution.ofRealConst c) =
      torusResonant χ ϱ u' (torusResonant χ ϱ X ξ) -
        torusResonant χ ϱ u' (TorusDistribution.ofRealConst c) :=
    (HasTorusResonantProduct.eq_torusResonant (fun k ↦ by
      simpa only [Submodule.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib,
        torusBlockMulHat_sub_right] using
          ((hrb u' _ hu' hR).1 k).sub ((hrb u' _ hu' huc).1 k))).symm
  have hprod_sub_c :
      torusProduct χ ϱ u' (torusResonant χ ϱ X ξ - TorusDistribution.ofRealConst c) =
        torusProduct χ ϱ u' (torusResonant χ ϱ X ξ) - (c : ℂ) • u' := by
    rw [← torusProduct_ofRealConst_right hLP hu' c]
    simp only [torusProduct_def, torusParaproduct_sub_ofRealConst_right hLP,
      torusParaproduct_ofRealConst_right hLP, torusParaproduct_sub_left hLP hR huc hu', hres_c]
    abel
  rw [pamRenormalizedProduct_apply, hres_rem, hsmooth α α hα0 hα_hi hα0 u' X ξ hu' hX hξ,
    hprod_sub_c, torusProduct_def χ ϱ u ξ]; abel

/-- **Mollifier Independence of the 2D Parabolic Anderson Model**
(`\label{thm:w2m013-pam-wellposed}`). -/
theorem pam_mollifier_invariance {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T)
    {u₀ ξ Ξ : TorusDistribution 2} (hu₀ : MemTorusBesovHolder χ ϱ α u₀)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : IsRadialSmoothMollifier 2 φ₁)
    (hφ₂ : IsRadialSmoothMollifier 2 φ₂) (hE₁ : HasPamEnhancedNoise χ ϱ φ₁ α ξ Ξ)
    (hE₂ : HasPamEnhancedNoise χ ϱ φ₂ α ξ Ξ) {v₁ v₂ : ℝ → ℝ → TorusDistribution 2}
    (hv₁ : ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, IsPamClassicalSolution χ ϱ α T u₀
      (torusMollify φ₁ ε ξ) (pamWickConstant φ₁ ε) (v₁ ε))
    (hv₂ : ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, IsPamClassicalSolution χ ϱ α T u₀
      (torusMollify φ₂ ε ξ) (pamWickConstant φ₂ ε) (v₂ ε)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, ∀ t ∈ Set.Icc 0 T,
      torusBesovNorm χ ϱ α (v₁ ε t - v₂ ε t) < δ := by
  obtain ⟨S, SSharp, huniq, _, happrox⟩ := pam_paracontrolled_wellPosedness hLP hα_lo hα_hi hT
  have hS_mild := (huniq u₀ ξ Ξ hu₀ hE₁.1).1
  have hc₁ := (happrox φ₁ u₀ ξ Ξ hφ₁ hu₀ hE₁).2 v₁ hv₁
  have hc₂ := (happrox φ₂ u₀ ξ Ξ hφ₂ hu₀ hE₂).2 v₂ hv₂
  intro δ hδ
  filter_upwards [hv₁, hv₂, hc₁ (δ / 2) (half_pos hδ), hc₂ (δ / 2) (half_pos hδ)] with
    ε hsol₁ hsol₂ hε₁ hε₂ t ht
  have hm₁ := (hsol₁.1.choose_spec.2 t ht).1.sub (hS_mild.1.choose_spec.2 t ht).1
  have hm₂ := (hsol₂.1.choose_spec.2 t ht).1.sub (hS_mild.1.choose_spec.2 t ht).1
  have htri := torusBesovNorm_sub_le α hm₁ hm₂
  rw [sub_sub_sub_cancel_right] at htri; linarith [hε₁ t ht, hε₂ t ht]

/-- **Continuous Dependence of 2D PAM Solutions on $(u_0, \xi, \Xi)$**
(`\label{thm:w2m013-pam-wellposed}`). -/
theorem pam_continuous_dependence_on_enhanced_noise {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T)
    {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ (u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2)
      (v₁ v₁Sharp v₂ v₂Sharp : ℝ → TorusDistribution 2),
      MemTorusBesovHolder χ ϱ α u₁ → IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ →
      MemTorusBesovHolder χ ϱ α u₂ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
      torusBesovNorm χ ϱ α u₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
      torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u₂ ≤ R →
      torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
      IsPamMildSolution χ ϱ α T u₁ ξ₁ Ξ₁ v₁ v₁Sharp →
      IsPamMildSolution χ ϱ α T u₂ ξ₂ Ξ₂ v₂ v₂Sharp →
      ∀ t ∈ Set.Icc 0 T,
        torusBesovNorm χ ϱ α (v₁ t - v₂ t) ≤ L * pamEnhancedDist χ ϱ α u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ := by
  obtain ⟨S, SSharp, huniq, hlip, _⟩ := pam_paracontrolled_wellPosedness hLP hα_lo hα_hi hT
  obtain ⟨L, hL, hbd⟩ := hlip R hR
  refine ⟨L, hL, fun u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ v₁ v₁Sharp v₂ v₂Sharp hu₁ hE₁ hu₂ hE₂
    b1 b2 b3 b4 b5 b6 hsol₁ hsol₂ t ht ↦ ?_⟩
  rw [((huniq u₁ ξ₁ Ξ₁ hu₁ hE₁).2 v₁ v₁Sharp hsol₁).1 ht,
    ((huniq u₂ ξ₂ Ξ₂ hu₂ hE₂).2 v₂ v₂Sharp hsol₂).1 ht]
  exact (hbd u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ hu₁ hE₁ hu₂ hE₂ b1 b2 b3 b4 b5 b6 t ht).2

end MegatheoremCorollaries

end ProbabilityTheory
