module

public import PaperLib.Probability.SpinGlassConformalKPZ.TruncWeights

import PaperLib.Probability.SpinGlassConformalKPZ.GaussianPoincare
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.Concentration

/-!
# Canonical Pushforward, Gaussian Concentration, and Truncation Reduction

Pushes any `Type u` standard Gaussian disorder forward to the finite-dimensional canonical
product space `IdxK N K → ℝ`, derives subgaussian Gaussian concentration and Poincaré $L^2$
bounds for `βTrunc K β`, and proves a complete reduction of Parts 3 and 4 of
`mixed_pSpin_parisi_formula` to convergence of the canonical truncated free energy.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

private lemma integrable_log_pSpinPartition' {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Integrable (fun ω ↦ Real.log (pSpinPartition β g h ω)) P := by
  have := hdis.1
  have haeZ : AEMeasurable (pSpinPartition β g h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.add_const _)
  have hintτ : ∀ τ : Fin N → Bool, Integrable (pSpinHamiltonian β g τ) P := fun τ ↦ by
    have hl := hasLaw_pSpinHamiltonian hβ hdis τ
    have hm := memLp_id_gaussianReal 2 (μ := 0) (v := ((N : ℝ) * pSpinCovSeries β 1).toNNReal)
    rw [← hl.map_eq] at hm
    exact (hm.comp_of_map hl.aemeasurable).integrable one_le_two
  have hdom : Integrable (fun ω ↦ (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|) P :=
    (integrable_const _).add <| integrable_finsetSum Finset.univ fun τ _ ↦ (hintτ τ).norm
  refine hdom.mono' (Real.measurable_log.comp_aemeasurable haeZ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hmag : ∀ σ : Fin N → Bool,
      |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
  have hHle : ∀ σ : Fin N → Bool,
      |pSpinHamiltonian β g σ ω| ≤
        ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω| := fun σ ↦
    Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian β g τ ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  refine ⟨?_, ?_⟩
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : pSpinHamiltonian β g σ₀ ω + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
        Real.log (pSpinPartition β g h ω) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦ Real.exp (pSpinHamiltonian β g σ ω +
          h * ∑ i : Fin N, isingSpin (σ i)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)))
    have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
    linarith [neg_abs_le (pSpinHamiltonian β g σ₀ ω),
      neg_abs_le (h * ∑ i : Fin N, isingSpin (σ₀ i)), hmag σ₀, hHle σ₀]
  · have hupZ : pSpinPartition β g h ω ≤
        (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|)) fun σ _ ↦
        Real.exp_le_exp.mpr ?_).trans_eq ?_
      · linarith [le_abs_self (pSpinHamiltonian β g σ ω),
          le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
      · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    have hup := (Real.log_le_log (pSpinPartition_pos β g h ω) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    linarith

section CanonicalSpaceK

/-- Finite coupling index type for the first `K` degrees `2, ..., K + 1`. -/
abbrev IdxK (N K : ℕ) : Type := Σ k : Fin K, (Fin (k.1 + 2) → Fin N)

/-- Canonical product Gaussian measure on `IdxK N K → ℝ`. -/
noncomputable def canonMeasureK (N K : ℕ) : Measure (IdxK N K → ℝ) :=
  Measure.pi fun _ : IdxK N K ↦ gaussianReal 0 1

lemma canonMeasureK_def (N K : ℕ) :
    canonMeasureK N K = Measure.pi fun _ : IdxK N K ↦ gaussianReal 0 1 := rfl

instance (N K : ℕ) : IsProbabilityMeasure (canonMeasureK N K) := by
  unfold canonMeasureK; infer_instance

lemma canonMeasureK_univ (N K : ℕ) :
    (canonMeasureK N K) Set.univ = 1 := measure_univ

/-- Projection of arbitrary infinite disorder `g` onto the finite coordinate space `IdxK N K`. -/
def projDisorderK {N : ℕ} (K : ℕ) {Ω : Type*} (g : PSpinCouplingIndex N → Ω → ℝ)
    (ω : Ω) (p : IdxK N K) : ℝ :=
  g ⟨p.1.1, p.2⟩ ω

lemma hasLaw_projDisorderK {N : ℕ} (K : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    HasLaw (projDisorderK K g) (canonMeasureK N K) P := by
  have hemb :
      Function.Injective (fun p : IdxK N K ↦ (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)) := by
    intro a b hab
    rcases a with ⟨k₁, idx₁⟩
    rcases b with ⟨k₂, idx₂⟩
    simp only [Sigma.mk.inj_iff] at hab
    rcases hab with ⟨hk, hidx⟩
    have hk' : k₁ = k₂ := Fin.ext hk
    subst hk'
    have hidx' : idx₁ = idx₂ := eq_of_heq hidx
    subst hidx'
    rfl
  exact (hdis.2.2.precomp hemb).hasLaw_pi fun p ↦ hdis.2.1 ⟨p.1.1, p.2⟩

/-- Linear coupling coefficient of `p : IdxK N K` at spin configuration `σ`. -/
noncomputable def coeffK (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool)
    (p : IdxK N K) : ℝ :=
  (β (p.1.1 + 2) / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
    ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))

lemma coeffK_def (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) (p : IdxK N K) :
    coeffK N K β σ p =
      (β (p.1.1 + 2) / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
        ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r)) := rfl

/-- Canonical truncated $p$-spin Hamiltonian on `IdxK N K → ℝ`. -/
noncomputable def canonHamiltonianK {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool)
    (x : IdxK N K → ℝ) : ℝ :=
  ∑ p : IdxK N K, coeffK N K β σ p * x p

lemma canonHamiltonianK_def {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool)
    (x : IdxK N K → ℝ) :
    canonHamiltonianK β σ x = ∑ p : IdxK N K, coeffK N K β σ p * x p := rfl

@[simp] lemma canonHamiltonianK_zero {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool) :
    canonHamiltonianK (N := N) (K := K) β σ 0 = 0 := by
  simp [canonHamiltonianK]

/-- Canonical truncated partition function on `IdxK N K → ℝ`. -/
noncomputable def canonPartitionK {N K : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (x : IdxK N K → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool,
    Real.exp (canonHamiltonianK β σ x + h * ∑ i : Fin N, isingSpin (σ i))

lemma canonPartitionK_def {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) (x : IdxK N K → ℝ) :
    canonPartitionK β h x =
      ∑ σ : Fin N → Bool,
        Real.exp (canonHamiltonianK β σ x + h * ∑ i : Fin N, isingSpin (σ i)) := rfl

lemma canonPartitionK_pos {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) (x : IdxK N K → ℝ) :
    0 < canonPartitionK β h x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Canonical truncated random free energy on `IdxK N K → ℝ`. -/
noncomputable def canonRandomFreeEnergyK {N K : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (x : IdxK N K → ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (canonPartitionK β h x)

lemma canonRandomFreeEnergyK_def {N K : ℕ} (β : ℕ → ℝ) (h : ℝ)
    (x : IdxK N K → ℝ) :
    canonRandomFreeEnergyK β h x = (1 / (N : ℝ)) * Real.log (canonPartitionK β h x) := rfl

/-- Canonical truncated quenched free energy. -/
noncomputable def canonFreeEnergyK (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∫ x, canonRandomFreeEnergyK β h x ∂canonMeasureK N K

lemma canonFreeEnergyK_def (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    canonFreeEnergyK N K β h =
      ∫ x, canonRandomFreeEnergyK β h x ∂canonMeasureK N K := rfl

lemma continuous_canonRandomFreeEnergyK {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) :
    Continuous (fun x : IdxK N K → ℝ ↦ canonRandomFreeEnergyK β h x) := by
  unfold canonRandomFreeEnergyK canonPartitionK canonHamiltonianK
  refine continuous_const.mul (Continuous.log ?_ fun x ↦ (canonPartitionK_pos β h x).ne')
  refine continuous_finsetSum _ fun σ _ ↦ Real.continuous_exp.comp ?_
  refine (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_apply p)).add
    continuous_const

lemma pSpinHamiltonian_βTrunc_eq_canon {N K : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian (βTrunc K β) g σ ω = canonHamiltonianK β σ (projDisorderK K g ω) := by
  rw [pSpinHamiltonian_def]
  have hzero : ∀ k ∉ Finset.range K, pSpinTerm (βTrunc K β) g k σ ω = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [pSpinTerm_def, βTrunc_def, hk']
  rw [tsum_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]
  simp only [canonHamiltonianK, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk' : k.1 + 2 < K + 2 := by omega
  simp only [pSpinTerm_def, βTrunc_def, hk', ↓reduceIte, coeffK, projDisorderK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

lemma pSpinPartition_βTrunc_eq_canon {N K : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    pSpinPartition (βTrunc K β) g h ω = canonPartitionK β h (projDisorderK K g ω) := by
  simp only [pSpinPartition_def, canonPartitionK, pSpinHamiltonian_βTrunc_eq_canon]

lemma pSpinRandomFreeEnergy_βTrunc_eq_canon {N K : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    pSpinRandomFreeEnergy (βTrunc K β) g h ω =
      canonRandomFreeEnergyK β h (projDisorderK K g ω) := by
  simp only [pSpinRandomFreeEnergy_def, canonRandomFreeEnergyK, pSpinPartition_βTrunc_eq_canon]

lemma pSpinRandomFreeEnergy_βTrunc_hasLaw {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β : ℕ → ℝ) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    HasLaw (pSpinRandomFreeEnergy (βTrunc K β) g h)
      ((canonMeasureK N K).map (canonRandomFreeEnergyK β h)) P := by
  have hcomp : pSpinRandomFreeEnergy (βTrunc K β) g h =
      canonRandomFreeEnergyK β h ∘ projDisorderK K g :=
    funext (pSpinRandomFreeEnergy_βTrunc_eq_canon β g h)
  rw [hcomp]
  exact HasLaw.comp ⟨(continuous_canonRandomFreeEnergyK β h).aemeasurable, rfl⟩
    (hasLaw_projDisorderK K hdis)

theorem pSpinFreeEnergy_βTrunc_eq_canon {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β : ℕ → ℝ) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    pSpinFreeEnergy P (βTrunc K β) g h = canonFreeEnergyK N K β h := by
  rw [← integral_pSpinRandomFreeEnergy]
  simp_rw [pSpinRandomFreeEnergy_βTrunc_eq_canon]
  exact (hasLaw_projDisorderK K hdis).integral_comp
    (continuous_canonRandomFreeEnergyK β h).aestronglyMeasurable

end CanonicalSpaceK

section ConcentrationAndPoincareK

private lemma abs_logSumExp_sub_le {S : Type*} [Fintype S] [Nonempty S] (a b : S → ℝ)
    {M : ℝ} (hM : ∀ s : S, |a s - b s| ≤ M) :
    |Real.log (∑ s : S, Real.exp (a s)) - Real.log (∑ s : S, Real.exp (b s))| ≤ M := by
  have hbound : ∀ u v : S → ℝ, (∀ s : S, u s - v s ≤ M) →
      Real.log (∑ s : S, Real.exp (u s)) - Real.log (∑ s : S, Real.exp (v s)) ≤ M := by
    intro u v huv
    have hZu : 0 < ∑ s : S, Real.exp (u s) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hZv : 0 < ∑ s : S, Real.exp (v s) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hsum : (∑ s : S, Real.exp (u s)) ≤ Real.exp M * ∑ s : S, Real.exp (v s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [huv s])
    have hlog := Real.log_le_log hZu hsum
    rw [Real.log_mul (Real.exp_pos _).ne' hZv.ne', Real.log_exp] at hlog
    linarith
  rw [abs_le]
  constructor
  · have h1 := hbound b a fun s ↦ by linarith [(abs_le.mp (hM s)).1]
    linarith
  · exact hbound a b fun s ↦ (abs_le.mp (hM s)).2

private lemma sum_sq_coeffK_eq (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) :
    (∑ p : IdxK N K, (coeffK N K β σ p) ^ 2) = (N : ℝ) * pSpinCovSeries (βTrunc K β) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [IdxK, coeffK, pSpinCovSeries_def]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsq : ∀ p : IdxK N K, (coeffK N K β σ p) ^ 2 =
        (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1) := fun p ↦ by
      have hprod_sq : (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; simp
      have hrpow : ((N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (p.1.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [coeffK, mul_pow, div_pow, hrpow, hprod_sq, mul_one]
    simp_rw [Fintype.sum_sigma, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hterm : ∀ k : Fin K,
        (N : ℝ) ^ (k.1 + 2) * ((β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) =
          (N : ℝ) * (β (k.1 + 2)) ^ 2 := fun k ↦ by
      rw [pow_succ']
      field_simp [pow_ne_zero _ hN0]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (β (k + 2)) ^ 2) K]
    congr 1
    rw [pSpinCovSeries_one]
    have hzero : ∀ k ∉ Finset.range K, (βTrunc K β (k + 2)) ^ 2 = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (tsum_eq_sum hzero).symm
    have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']

private lemma canonHamiltonianK_sub_eq_inner {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool)
    (u v : EuclideanSpace ℝ (IdxK N K)) :
    canonHamiltonianK β σ u - canonHamiltonianK β σ v =
      ⟪(WithLp.toLp 2 (coeffK N K β σ) : EuclideanSpace ℝ (IdxK N K)), u - v⟫ := by
  rw [PiLp.inner_apply]
  simp only [canonHamiltonianK, ← Finset.sum_sub_distrib, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_toLp_coeffK {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool) :
    ‖(WithLp.toLp 2 (coeffK N K β σ) : EuclideanSpace ℝ (IdxK N K))‖ =
      Real.sqrt ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact congrArg Real.sqrt (sum_sq_coeffK_eq N K β σ)

private lemma lipschitzWith_canonRandomFreeEnergyK_euc {N K : ℕ} (hN : 1 ≤ N)
    (β : ℕ → ℝ) (h : ℝ) :
    LipschitzWith (Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ))).toNNReal
      (fun u : EuclideanSpace ℝ (IdxK N K) ↦ canonRandomFreeEnergyK β h u) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ))
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq, dist_eq_norm]
  have hM : ∀ σ : Fin N → Bool,
      |(canonHamiltonianK β σ u + h * ∑ i : Fin N, isingSpin (σ i)) -
        (canonHamiltonianK β σ v + h * ∑ i : Fin N, isingSpin (σ i))| ≤
        Real.sqrt ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) * ‖u - v‖ := fun σ ↦ by
    have hdiff : (canonHamiltonianK β σ u + h * ∑ i : Fin N, isingSpin (σ i)) -
        (canonHamiltonianK β σ v + h * ∑ i : Fin N, isingSpin (σ i)) =
        canonHamiltonianK β σ u - canonHamiltonianK β σ v := by ring
    rw [hdiff, canonHamiltonianK_sub_eq_inner]
    let x : EuclideanSpace ℝ (IdxK N K) := WithLp.toLp 2 (coeffK N K β σ)
    have hcs :
        ‖@inner ℝ (EuclideanSpace ℝ (IdxK N K)) _ x (u - v)‖ ≤ ‖x‖ * ‖u - v‖ :=
      norm_inner_le_norm x (u - v)
    rw [Real.norm_eq_abs] at hcs
    exact hcs.trans (by rw [norm_toLp_coeffK])
  have hlog := abs_logSumExp_sub_le _ _ hM
  have hsqrt : (1 / (N : ℝ)) * Real.sqrt ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) = L := by
    have h1 : (1 / (N : ℝ)) * Real.sqrt N = 1 / Real.sqrt N := by
      rw [one_div, one_div, inv_mul_eq_iff_eq_mul₀ hN0.ne', eq_comm,
        mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hN0).ne', Real.mul_self_sqrt hN0.le]
    calc (1 / (N : ℝ)) * Real.sqrt ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1)
        = (1 / (N : ℝ) * Real.sqrt N) * Real.sqrt (pSpinCovSeries (βTrunc K β) 1) := by
          rw [Real.sqrt_mul hN0.le, mul_assoc]
      _ = Real.sqrt (pSpinCovSeries (βTrunc K β) 1) / Real.sqrt N := by rw [h1]; ring
      _ = L := by dsimp only [L]; rw [Real.sqrt_div (pSpinCovSeries_one_nonneg _)]
  calc |canonRandomFreeEnergyK β h u - canonRandomFreeEnergyK β h v|
      = |(1 / (N : ℝ)) * (Real.log (canonPartitionK β h u) -
          Real.log (canonPartitionK β h v))| := by
        simp only [canonRandomFreeEnergyK, ← mul_sub]
    _ = (1 / (N : ℝ)) * |Real.log (canonPartitionK β h u) -
          Real.log (canonPartitionK β h v)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (N : ℝ)) *
          (Real.sqrt ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = L * ‖u - v‖ := by rw [← mul_assoc, hsqrt]

private lemma contDiff_canonRandomFreeEnergyK_euc {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (IdxK N K) ↦ canonRandomFreeEnergyK β h u) := by
  have hpart :
      ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (IdxK N K) ↦ canonPartitionK β h u) := by
    refine ContDiff.sum fun σ _ ↦ ContDiff.exp (ContDiff.add ?_ contDiff_const)
    have heq : (fun u : EuclideanSpace ℝ (IdxK N K) ↦ canonHamiltonianK β σ u) =
        fun u ↦ ⟪(WithLp.toLp 2 (coeffK N K β σ) : EuclideanSpace ℝ (IdxK N K)), u⟫ := by
      ext u
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [heq]
    exact (innerSL ℝ (WithLp.toLp 2 (coeffK N K β σ) : EuclideanSpace ℝ (IdxK N K))).contDiff
  exact contDiff_const.mul (hpart.log fun u ↦ (canonPartitionK_pos β h u).ne')

theorem measure_abs_sub_canonFreeEnergyK_le {N K : ℕ} (hN : 1 ≤ N)
    (β : ℕ → ℝ) (hpos : 0 < pSpinCovSeries (βTrunc K β) 1) (h : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    canonMeasureK N K {x | ε ≤ |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-2 * ε ^ 2 * (N : ℝ) / (Real.pi ^ 2 * pSpinCovSeries (βTrunc K β) 1))) := by
  set fEuc : EuclideanSpace ℝ (IdxK N K) → ℝ := fun u ↦ canonRandomFreeEnergyK β h u
  set L : ℝ≥0 := (Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ))).toNNReal
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcont_toLp :
      Continuous (WithLp.toLp 2 : (IdxK N K → ℝ) → EuclideanSpace ℝ (IdxK N K)) :=
    PiLp.continuous_toLp 2 _
  have hmean :
      ∫ u, fEuc u ∂stdGaussian (EuclideanSpace ℝ (IdxK N K)) = canonFreeEnergyK N K β h := by
    rw [← map_pi_eq_stdGaussian]
    exact (integral_map hcont_toLp.aemeasurable
      (contDiff_canonRandomFreeEnergyK_euc β h).continuous.aestronglyMeasurable)
  have hconc := TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le
    (contDiff_canonRandomFreeEnergyK_euc (N := N) (K := K) β h)
    (fun u ↦ norm_fderiv_le_of_lipschitz ℝ
      (lipschitzWith_canonRandomFreeEnergyK_euc hN β h)) hε
  rw [hmean] at hconc
  have hm_set : MeasurableSet {u : EuclideanSpace ℝ (IdxK N K) |
      ε ≤ |fEuc u - canonFreeEnergyK N K β h|} :=
    measurableSet_le measurable_const
      ((contDiff_canonRandomFreeEnergyK_euc β h).continuous.sub continuous_const).abs.measurable
  have hmeas_eq :
      (canonMeasureK N K) {x | ε ≤ |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h|} =
      (stdGaussian (EuclideanSpace ℝ (IdxK N K)))
        {u | ε ≤ |fEuc u - canonFreeEnergyK N K β h|} := by
    rw [← map_pi_eq_stdGaussian, canonMeasureK, Measure.map_apply hcont_toLp.measurable hm_set]
    rfl
  have hfin : (canonMeasureK N K)
      {x | ε ≤ |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h|} ≠ ⊤ :=
    measure_ne_top _ _
  have hLsq : (L : ℝ) ^ 2 = pSpinCovSeries (βTrunc K β) 1 / (N : ℝ) := by
    dsimp only [L]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hexp_eq : -2 * ε ^ 2 / (Real.pi ^ 2 * (L : ℝ) ^ 2) =
      -2 * ε ^ 2 * (N : ℝ) / (Real.pi ^ 2 * pSpinCovSeries (βTrunc K β) 1) := by
    rw [hLsq]; field_simp [hN0.ne', hpos.ne']
  rw [← ENNReal.ofReal_toReal hfin, hmeas_eq, ← measureReal_def]
  rw [hexp_eq] at hconc
  exact ENNReal.ofReal_le_ofReal hconc

theorem variance_canonRandomFreeEnergyK_le {N K : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (h : ℝ) :
    Var[canonRandomFreeEnergyK β h; canonMeasureK N K] ≤
      pSpinCovSeries (βTrunc K β) 1 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let b : (Fin N → Bool) → ℝ := fun σ ↦ h * ∑ i : Fin N, isingSpin (σ i)
  let c : IdxK N K → (Fin N → Bool) → ℝ := fun p σ ↦ coeffK N K β σ p
  have hvar := variance_logSumExp_linear_le b c
  have hsum : (∑ p : IdxK N K, ‖c p‖ ^ 2) = (N : ℝ) * pSpinCovSeries (βTrunc K β) 1 := by
    have hnorm : ∀ p : IdxK N K, ‖c p‖ ^ 2 =
        (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1) := fun p ↦ by
      have habs : ∀ σ : Fin N → Bool, |c p σ| = |β (p.1.1 + 2)| /
          (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2) := fun σ ↦ by
        have hp : |∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))| = 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun r _ ↦ abs_isingSpin _
        rw [show c p σ = coeffK N K β σ p from rfl, coeffK, abs_mul, hp, mul_one, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      have hconst_c :
          ‖c p‖ = |β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [Pi.norm_def]
        have heq_nn : ∀ σ : Fin N → Bool, ‖c p σ‖₊ =
            (|β (p.1.1 + 2)| /
              (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)).toNNReal := fun σ ↦ by
          apply NNReal.coe_injective
          simp only [coe_nnNorm, Real.norm_eq_abs, habs σ]
          exact (Real.coe_toNNReal _ (by positivity)).symm
        simp_rw [heq_nn, Finset.sup_const Finset.univ_nonempty]
        exact Real.coe_toNNReal _ (by positivity)
      rw [hconst_c, div_pow, sq_abs]
      have hrpow : ((N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (p.1.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [hrpow]
    have hsq_sum := sum_sq_coeffK_eq N K β (fun _ ↦ true)
    have heq_p :
        ∀ p : IdxK N K, ‖c p‖ ^ 2 = (coeffK N K β (fun _ ↦ true) p) ^ 2 := fun p ↦ by
      rw [hnorm p, coeffK, mul_pow, div_pow]
      have hp1 : (∏ r : Fin (p.1.1 + 2), isingSpin true) ^ 2 = 1 := by simp
      have hrpow : ((N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (p.1.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [hp1, hrpow, mul_one]
    simp_rw [heq_p]
    exact hsq_sum
  have hlog : (canonRandomFreeEnergyK (N := N) (K := K) β h) =
      fun x ↦ (1 / (N : ℝ)) *
        Real.log (∑ σ : Fin N → Bool, Real.exp (b σ + ∑ p : IdxK N K, x p * c p σ)) := by
    ext x
    simp only [canonRandomFreeEnergyK, canonPartitionK, canonHamiltonianK, b, c]
    congr 2; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
    rw [add_comm]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hlog, variance_const_mul]
  calc (1 / (N : ℝ)) ^ 2 *
        Var[fun x ↦ Real.log (∑ σ : Fin N → Bool,
          Real.exp (b σ + ∑ p : IdxK N K, x p * c p σ)); canonMeasureK N K]
      ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← hsum]; exact hvar
    _ = pSpinCovSeries (βTrunc K β) 1 / (N : ℝ) := by field_simp [hN0.ne']

private lemma memLp_canonRandomFreeEnergyK {N K : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (h : ℝ) :
    MemLp (canonRandomFreeEnergyK β h) 2 (canonMeasureK N K) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoord : ∀ p : IdxK N K, MemLp (fun x : IdxK N K → ℝ ↦ x p) 2 (canonMeasureK N K) :=
    fun p ↦ by
      have hmp := measurePreserving_eval (fun _ : IdxK N K ↦ gaussianReal 0 1) p
      exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
  have hH_mem : ∀ σ : Fin N → Bool, MemLp (canonHamiltonianK β σ) 2 (canonMeasureK N K) :=
    fun σ ↦ by
      unfold canonHamiltonianK
      exact memLp_finsetSum Finset.univ fun p _ ↦ (hcoord p).const_mul (coeffK N K β σ p)
  have hdom : MemLp (fun x : IdxK N K → ℝ ↦
      Real.log 2 + |h| + (1 / (N : ℝ)) * ∑ τ : Fin N → Bool, |canonHamiltonianK β τ x|)
      2 (canonMeasureK N K) := by
    refine (memLp_const _).add ?_
    exact (memLp_finsetSum Finset.univ fun τ _ ↦ (hH_mem τ).norm).const_mul _
  refine hdom.mono' (continuous_canonRandomFreeEnergyK β h).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hmag : ∀ σ : Fin N → Bool,
      |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
  have hHle : ∀ σ : Fin N → Bool,
      |canonHamiltonianK β σ x| ≤
        ∑ τ : Fin N → Bool, |canonHamiltonianK β τ x| := fun σ ↦
    Finset.single_le_sum (f := fun τ ↦ |canonHamiltonianK β τ x|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  constructor
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : canonHamiltonianK β σ₀ x + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
        Real.log (canonPartitionK β h x) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦ Real.exp (canonHamiltonianK β σ x +
          h * ∑ i : Fin N, isingSpin (σ i)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)))
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1 / (N : ℝ))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hdiv :
        -(Real.log 2 + |h| + (1 / (N : ℝ)) * ∑ τ, |canonHamiltonianK β τ x|) ≤
          (1 / (N : ℝ)) * (canonHamiltonianK β σ₀ x +
            h * ∑ i : Fin N, isingSpin (σ₀ i)) := by
      have h1 : -((1 / (N : ℝ)) * ∑ τ, |canonHamiltonianK β τ x|) ≤
          (1 / (N : ℝ)) * canonHamiltonianK β σ₀ x := by
        have hle := neg_le_of_abs_le (hHle σ₀)
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (N : ℝ))
        linarith
      have h2 : -|h| ≤ (1 / (N : ℝ)) * (h * ∑ i : Fin N, isingSpin (σ₀ i)) := by
        have hle := neg_le_of_abs_le (hmag σ₀)
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (N : ℝ))
        have hN_mul : (1 / (N : ℝ)) * (|h| * (N : ℝ)) = |h| := by field_simp [hN0.ne']
        linarith
      linarith
    have hrf : canonRandomFreeEnergyK β h x =
        (1 / (N : ℝ)) * Real.log (canonPartitionK β h x) := rfl
    linarith
  · have hupZ : canonPartitionK β h x ≤
        (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |canonHamiltonianK β τ x|) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (|h| * (N : ℝ) + ∑ τ, |canonHamiltonianK β τ x|)) fun σ _ ↦
        Real.exp_le_exp.mpr ?_).trans_eq ?_
      · linarith [le_abs_self (canonHamiltonianK β σ x),
          le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
      · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    have hup := (Real.log_le_log (canonPartitionK_pos β h x) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    have hm := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 1 / (N : ℝ))
    have hrf : canonRandomFreeEnergyK β h x =
        (1 / (N : ℝ)) * Real.log (canonPartitionK β h x) := rfl
    have heqR : (1 / (N : ℝ)) * ((N : ℝ) * Real.log 2 + (|h| * (N : ℝ) +
        ∑ τ, |canonHamiltonianK β τ x|)) =
        Real.log 2 + |h| + (1 / (N : ℝ)) * ∑ τ, |canonHamiltonianK β τ x| := by
      field_simp [hN0.ne']; ring
    linarith

lemma integral_abs_sub_canonFreeEnergyK_le {N K : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (h : ℝ) :
    ∫ x, |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h| ∂canonMeasureK N K ≤
      Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ)) := by
  let μ := canonMeasureK N K
  let f := canonRandomFreeEnergyK (N := N) (K := K) β h
  let m := canonFreeEnergyK N K β h
  have hm2 : MemLp (fun x ↦ f x - m) 2 μ :=
    (memLp_canonRandomFreeEnergyK hN β h).sub (memLp_const m)
  have hm_ae : AEStronglyMeasurable (fun x ↦ f x - m) μ :=
    ((continuous_canonRandomFreeEnergyK β h).sub continuous_const).aestronglyMeasurable
  have hcomp :=
    eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := fun x ↦ f x - m) one_le_two
  have h1 : (eLpNorm (fun x ↦ f x - m) 1 μ).toReal = ∫ x, |f x - m| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm_ae]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal (hm2.integrable one_le_two).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h2 : (eLpNorm (fun x ↦ f x - m) 2 μ).toReal = Real.sqrt (Var[f; μ]) := by
    have heq := hm2.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at heq
    have hm_f : AEStronglyMeasurable f μ :=
      (continuous_canonRandomFreeEnergyK β h).aestronglyMeasurable
    have hm_fm : AEStronglyMeasurable (fun x ↦ f x - m) μ := hm_ae
    rw [heq, ENNReal.toReal_ofReal (by positivity), ← one_div, ← Real.sqrt_eq_rpow]
    have hvar_eq : Var[f; μ] = ∫ x, (f x - m) ^ 2 ∂μ := by
      rw [variance_eq_integral hm_f.aemeasurable]
      rfl
    rw [hvar_eq]
  have hle_real : ∫ x, |f x - m| ∂μ ≤ Real.sqrt (Var[f; μ]) := by
    rw [← h1, ← h2]
    exact ENNReal.toReal_mono hm2.eLpNorm_ne_top hcomp
  exact hle_real.trans (Real.sqrt_le_sqrt (variance_canonRandomFreeEnergyK_le hN β h))

end ConcentrationAndPoincareK

section TailApproximationAndReduction

lemma ae_summable_pSpinTerm_all {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) :
    ∀ᵐ ω ∂P, ∀ σ : Fin N → Bool, Summable fun k : ℕ ↦ pSpinTerm β g k σ ω := by
  rw [ae_all_iff]
  intro σ
  have := hdis.1
  have hnorm : ∑' k : ℕ, eLpNorm (pSpinTerm β g k σ) 2 P ≠ ∞ := by
    have hs : ∀ k : ℕ, eLpNorm (pSpinTerm β g k σ) 2 P =
        ENNReal.ofReal (Real.sqrt N * |β (k + 2)|) := fun k ↦ by
      have hk_term : pSpinTerm β g k σ =
          pSpinHamiltonian (fun p ↦ if p = k + 2 then β p else 0) g σ := by
        ext ω
        rw [pSpinHamiltonian_def]
        symm
        refine (tsum_eq_single k fun j hj ↦ ?_).trans (by simp [pSpinTerm_def])
        simp [pSpinTerm_def, hj]
      have hlaw : HasLaw (pSpinTerm β g k σ)
          (gaussianReal 0 (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal)) P := by
        have hadm : IsAdmissiblePSpinWeights (fun p ↦ if p = k + 2 then β p else 0) := by
          rw [isAdmissiblePSpinWeights_iff]
          refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
          have hne : j ≠ k := by simp only [Finset.mem_singleton] at hj; exact hj
          simp [hne]
        have hl := hasLaw_pSpinHamiltonian hadm hdis σ
        have hcov : pSpinCovSeries (fun p ↦ if p = k + 2 then β p else 0) 1 =
            (β (k + 2)) ^ 2 := by
          rw [pSpinCovSeries_one]
          refine (tsum_eq_single k fun j hj ↦ ?_).trans (by simp)
          simp [hj]
        rwa [← hk_term, hcov] at hl
      have hm2 : MemLp (pSpinTerm β g k σ) 2 P := by
        have hm := memLp_id_gaussianReal 2 (μ := 0)
          (v := ((N : ℝ) * (β (k + 2)) ^ 2).toNNReal)
        rw [← hlaw.map_eq] at hm
        simpa using hm.comp_of_map hlaw.aemeasurable
      have heq := hm2.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have hint_sq : ∫ ω, (pSpinTerm β g k σ ω) ^ 2 ∂P = (N : ℝ) * (β (k + 2)) ^ 2 := by
        have hi : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ pSpinTerm β g k σ) ω ∂P =
            ∫ x, x ^ 2 ∂gaussianReal 0 (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal) :=
          hlaw.integral_comp (continuous_pow 2).aestronglyMeasurable
        have hv := variance_id_gaussianReal (μ := 0)
          (v := ((N : ℝ) * (β (k + 2)) ^ 2).toNNReal)
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        simp only [id_eq, integral_id_gaussianReal, sub_zero,
          Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))] at hv
        exact hi.trans hv
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs,
        hint_sq] at heq
      rw [heq, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg N),
        Real.sqrt_sq_eq_abs]
    simp_rw [hs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (hβ.summable_abs.mul_left (Real.sqrt N))]
    exact ENNReal.ofReal_ne_top
  filter_upwards
    [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hnorm]
    with ω hω using hω.of_norm

private lemma pSpinHamiltonian_split_βTrunc_of_summable {N K : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {g : PSpinCouplingIndex N → Ω → ℝ} {ω : Ω}
    (hsum : ∀ σ : Fin N → Bool, Summable fun k : ℕ ↦ pSpinTerm β g k σ ω)
    (σ : Fin N → Bool) :
    pSpinHamiltonian β g σ ω =
      pSpinHamiltonian (βTrunc K β) g σ ω + pSpinHamiltonian (βTail K β) g σ ω := by
  have hterm : ∀ k : ℕ, pSpinTerm β g k σ ω =
      pSpinTerm (βTrunc K β) g k σ ω + pSpinTerm (βTail K β) g k σ ω := fun k ↦ by
    simp only [pSpinTerm_def, ← add_mul, ← add_div, βTrunc_add_βTail]
  have h1 : Summable fun k : ℕ ↦ pSpinTerm (βTrunc K β) g k σ ω := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [pSpinTerm_def, βTrunc_def, hk']
  have h2 : Summable fun k : ℕ ↦ pSpinTerm (βTail K β) g k σ ω := by
    refine ((hsum σ).sub h1).congr fun k ↦ ?_
    linarith [hterm k]
  rw [pSpinHamiltonian_def, pSpinHamiltonian_def, pSpinHamiltonian_def, ← h1.tsum_add h2]
  exact tsum_congr hterm

private lemma abs_pSpinRandomFreeEnergy_sub_βTrunc_le {N K : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {β : ℕ → ℝ} {g : PSpinCouplingIndex N → Ω → ℝ} (h : ℝ) {ω : Ω}
    (hsum : ∀ σ : Fin N → Bool, Summable fun k : ℕ ↦ pSpinTerm β g k σ ω)
    {t : ℝ} (ht : 0 < t) :
    |pSpinRandomFreeEnergy β g h ω - pSpinRandomFreeEnergy (βTrunc K β) g h ω| ≤
      (1 / ((N : ℝ) * t)) * Real.log (∑ σ : Fin N → Bool,
        (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
          Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω))) := by
  set Y : ℝ := ∑ σ : Fin N → Bool,
    (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
      Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω))
  have hY_pos : 0 < Y := Finset.sum_pos
    (fun _ _ ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hM : ∀ σ : Fin N → Bool,
      |(pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) -
        (pSpinHamiltonian (βTrunc K β) g σ ω + h * ∑ i : Fin N, isingSpin (σ i))| ≤
        (1 / t) * Real.log Y := fun σ ↦ by
    have heq : (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) -
        (pSpinHamiltonian (βTrunc K β) g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) =
        pSpinHamiltonian (βTail K β) g σ ω := by
      rw [pSpinHamiltonian_split_βTrunc_of_summable hsum σ]; ring
    rw [heq]
    have hexp_le : Real.exp (t * |pSpinHamiltonian (βTail K β) g σ ω|) ≤ Y := by
      have hterm : Real.exp (t * |pSpinHamiltonian (βTail K β) g σ ω|) ≤
          Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
            Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω) := by
        rcases le_total 0 (pSpinHamiltonian (βTail K β) g σ ω) with h0 | h0
        · rw [abs_of_nonneg h0]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      exact hterm.trans (Finset.single_le_sum (f := fun τ : Fin N → Bool ↦
        Real.exp (t * pSpinHamiltonian (βTail K β) g τ ω) +
          Real.exp (-t * pSpinHamiltonian (βTail K β) g τ ω))
        (fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ σ))
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
    linarith
  have hlog := abs_logSumExp_sub_le _ _ hM
  rw [pSpinRandomFreeEnergy_def, pSpinRandomFreeEnergy_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  calc (1 / (N : ℝ)) * |Real.log (pSpinPartition β g h ω) -
        Real.log (pSpinPartition (βTrunc K β) g h ω)|
      ≤ (1 / (N : ℝ)) * ((1 / t) * Real.log Y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (1 / ((N : ℝ) * t)) * Real.log Y := by
        rw [← mul_assoc]; congr 1; field_simp [(Nat.cast_pos.mpr hN).ne', ht.ne']

lemma measure_abs_pSpinRandomFreeEnergy_sub_βTrunc_ge_le {N K : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < pSpinCovSeries (βTail K β) 1) :
    P {ω | ε ≤ |pSpinRandomFreeEnergy β g h ω -
        pSpinRandomFreeEnergy (βTrunc K β) g h ω|} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ N *
        Real.exp (-((N : ℝ) * ε ^ 2 / (2 * pSpinCovSeries (βTail K β) 1)))) := by
  have := hdis.1
  set v : ℝ := pSpinCovSeries (βTail K β) 1
  set t : ℝ := ε / v
  have ht : 0 < t := div_pos hε hpos
  let Y : Ω → ℝ := fun ω ↦ ∑ σ : Fin N → Bool,
    (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
      Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω))
  have hY_int : Integrable Y P := by
    refine integrable_finsetSum Finset.univ fun σ _ ↦ ?_
    exact (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ).add
      (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ)
  have hY_val :
      ∫ ω, Y ω ∂P = 2 * (2 : ℝ) ^ N * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * v)) := by
    dsimp only [Y]
    rw [integral_finsetSum Finset.univ (f := fun σ ω ↦
      Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
        Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω)) fun σ _ ↦
      (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ).add
        (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ)]
    have hterm : ∀ σ : Fin N → Bool,
        ∫ ω, (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
          Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω)) ∂P =
          2 * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * v)) := fun σ ↦ by
      have hi1 := integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ
      have hi2 := integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ
      have hadd := integral_add hi1 hi2
      rw [hadd, integral_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ,
        integral_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ, neg_sq]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fintype.card_fin]
    ring
  have hsub_ae : P {ω | ε ≤ |pSpinRandomFreeEnergy β g h ω -
        pSpinRandomFreeEnergy (βTrunc K β) g h ω|} ≤
      P {ω | Real.exp ((N : ℝ) * t * ε) ≤ Y ω} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_summable_pSpinTerm_all hβ hdis] with ω hsum hω
    have hbd := abs_pSpinRandomFreeEnergy_sub_βTrunc_le hN h hsum ht (K := K)
    have hlog_ge : (N : ℝ) * t * ε ≤ Real.log (Y ω) := by
      have hmul := mul_le_mul_of_nonneg_left (hω.trans hbd) (by positivity : 0 ≤ (N : ℝ) * t)
      have hNt0 : ((N : ℝ) * t) ≠ 0 := mul_ne_zero (Nat.cast_pos.mpr hN).ne' ht.ne'
      rwa [← mul_assoc, mul_one_div_cancel hNt0, one_mul] at hmul
    exact Real.exp_le_exp.mpr hlog_ge |>.trans_eq (Real.exp_log (Finset.sum_pos
      (fun _ _ ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hY_int
    (Real.exp ((N : ℝ) * t * ε))
  have hfin : P {ω | Real.exp ((N : ℝ) * t * ε) ≤ Y ω} ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ) * t * ε)) * ∫ ω, Y ω ∂P) := by
    have hle_real : (P.real {ω | Real.exp ((N : ℝ) * t * ε) ≤ Y ω}) ≤
        Real.exp (-((N : ℝ) * t * ε)) * ∫ ω, Y ω ∂P := by
      have hm := hmarkov
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hm
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hle_real
  refine hsub_ae.trans (hfin.trans ?_)
  rw [hY_val]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hexp : Real.exp (-((N : ℝ) * t * ε)) *
      (2 * (2 : ℝ) ^ N * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * v))) =
      2 * (2 : ℝ) ^ N * Real.exp (-((N : ℝ) * ε ^ 2 / (2 * v))) := by
    rw [mul_comm (2 * (2 : ℝ) ^ N), ← mul_assoc, ← Real.exp_add,
      mul_comm _ (2 * (2 : ℝ) ^ N)]
    congr 2
    dsimp only [t]
    field_simp [hpos.ne']
    ring
  exact hexp

lemma integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le {N K : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ)
    (hpos : 0 < pSpinCovSeries (βTail K β) 1) :
    ∫ ω, |pSpinRandomFreeEnergy β g h ω - pSpinRandomFreeEnergy (βTrunc K β) g h ω| ∂P ≤
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) := by
  have := hdis.1
  set v : ℝ := pSpinCovSeries (βTail K β) 1
  set t : ℝ := Real.sqrt (4 * Real.log 2 / v)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let Y : Ω → ℝ := fun ω ↦ ∑ σ : Fin N → Bool,
    (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
      Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω))
  have hY_pos : ∀ ω, 0 < Y ω := fun ω ↦
    Finset.sum_pos (fun _ _ ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hY_int : Integrable Y P := by
    refine integrable_finsetSum Finset.univ fun σ _ ↦ ?_
    exact (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ).add
      (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ)
  set A : ℝ := ∫ ω, Y ω ∂P
  have hA_eq : A = 2 * (2 : ℝ) ^ N * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * v)) := by
    dsimp only [A, Y]
    rw [integral_finsetSum Finset.univ (f := fun σ ω ↦
      Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
        Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω)) fun σ _ ↦
      (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ).add
        (integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ)]
    have hterm : ∀ σ : Fin N → Bool,
        ∫ ω, (Real.exp (t * pSpinHamiltonian (βTail K β) g σ ω) +
          Real.exp (-t * pSpinHamiltonian (βTail K β) g σ ω)) ∂P =
          2 * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * v)) := fun σ ↦ by
      have hi1 := integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ
      have hi2 := integrable_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ
      have hadd := integral_add hi1 hi2
      rw [hadd, integral_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis t σ,
        integral_exp_mul_pSpinHamiltonian (hβ.βTail K) hdis (-t) σ, neg_sq]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fintype.card_fin]
    ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hint_diff : Integrable (fun ω ↦
      |pSpinRandomFreeEnergy β g h ω - pSpinRandomFreeEnergy (βTrunc K β) g h ω|) P :=
    ((integrable_log_pSpinPartition' hβ hdis h).const_mul _).sub
      ((integrable_log_pSpinPartition' (hβ.βTrunc K) hdis h).const_mul _) |>.abs
  have hlogY_le : ∀ ω, Real.log (Y ω) ≤ Real.log A + (Y ω / A - 1) := fun ω ↦ by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hY_pos ω) hA_pos)
    rw [Real.log_div (hY_pos ω).ne' hA_pos.ne'] at h1
    linarith
  have hdom : ∀ᵐ ω ∂P,
      |pSpinRandomFreeEnergy β g h ω - pSpinRandomFreeEnergy (βTrunc K β) g h ω| ≤
        (1 / ((N : ℝ) * t)) * (Real.log A + (Y ω / A - 1)) := by
    filter_upwards [ae_summable_pSpinTerm_all hβ hdis] with ω hsum
    exact (abs_pSpinRandomFreeEnergy_sub_βTrunc_le hN h hsum ht).trans
      (mul_le_mul_of_nonneg_left (hlogY_le ω) (by positivity))
  have hR_int : Integrable (fun ω ↦ (1 / ((N : ℝ) * t)) * (Real.log A + (Y ω / A - 1))) P :=
    ((integrable_const _).add ((hY_int.div_const A).sub (integrable_const 1))).const_mul _
  have hmono := integral_mono_ae hint_diff hR_int hdom
  have hR_val : ∫ ω, (1 / ((N : ℝ) * t)) * (Real.log A + (Y ω / A - 1)) ∂P =
      (1 / ((N : ℝ) * t)) * Real.log A := by
    rw [integral_const_mul]
    have hYA : ∫ ω, (Y ω / A - 1) ∂P = 0 := by
      have hi : Integrable (fun ω ↦ Y ω / A) P := hY_int.div_const A
      have hsub := integral_sub (f := fun ω ↦ Y ω / A) (g := fun _ ↦ (1 : ℝ))
        hi (integrable_const (1 : ℝ))
      rw [hsub, integral_div, show ∫ ω, Y ω ∂P = A from rfl, div_self hA_pos.ne',
        integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
    have hadd := integral_add (f := fun _ ↦ Real.log A) (g := fun ω ↦ Y ω / A - 1)
      (integrable_const (Real.log A)) ((hY_int.div_const A).sub (integrable_const 1))
    rw [hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, hYA, add_zero]
  rw [hR_val] at hmono
  refine hmono.trans ?_
  have hlogA :
      Real.log A = Real.log 2 + (N : ℝ) * Real.log 2 + (t ^ 2 / 2) * ((N : ℝ) * v) := by
    rw [hA_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle_bd : (1 / ((N : ℝ) * t)) * Real.log A ≤
      (2 * Real.log 2) / t + (t / 2) * v := by
    rw [hlogA]
    have hinv_le : Real.log 2 / (N : ℝ) ≤ Real.log 2 :=
      div_le_self hlog2.le hN1
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hexpand : (1 / ((N : ℝ) * t)) *
        (Real.log 2 + (N : ℝ) * Real.log 2 + (t ^ 2 / 2) * ((N : ℝ) * v)) =
        (Real.log 2 / (N : ℝ) + Real.log 2) / t + (t / 2) * v := by
      field_simp [hN0, ht.ne']
    rw [hexpand]
    gcongr
    linarith
  refine hle_bd.trans_eq ?_
  have htsq : t ^ 2 = 4 * Real.log 2 / v := Real.sq_sqrt (by positivity)
  have hident : (2 * Real.log 2) / t + (t / 2) * v = 2 * Real.sqrt (v * Real.log 2) := by
    have hmul : ((2 * Real.log 2) / t + (t / 2) * v) * t =
        (2 * Real.sqrt (v * Real.log 2)) * t := by
      have h1 : ((2 * Real.log 2) / t + (t / 2) * v) * t =
          2 * Real.log 2 + t ^ 2 * v / 2 := by
        field_simp [ht.ne']
      rw [h1, htsq]
      have hnum : 2 * Real.log 2 + (4 * Real.log 2 / v) * v / 2 = 4 * Real.log 2 := by
        field_simp [hpos.ne']; ring
      rw [hnum]
      have hsq : Real.sqrt (4 * Real.log 2 / v) * Real.sqrt (v * Real.log 2) =
          2 * Real.log 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hval : 4 * Real.log 2 / v * (v * Real.log 2) = (2 * Real.log 2) ^ 2 := by
          field_simp [hpos.ne']; ring
        rw [hval, Real.sqrt_sq (by positivity)]
      calc 4 * Real.log 2
          = 2 * (Real.sqrt (4 * Real.log 2 / v) * Real.sqrt (v * Real.log 2)) := by linarith
        _ = (2 * Real.sqrt (v * Real.log 2)) * t := by dsimp only [t]; ring
    exact mul_right_cancel₀ ht.ne' hmul
  exact hident

lemma integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le' {N K : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    ∫ ω, |pSpinRandomFreeEnergy β g h ω - pSpinRandomFreeEnergy (βTrunc K β) g h ω| ∂P ≤
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) := by
  rcases eq_or_lt_of_le (pSpinCovSeries_one_nonneg (βTail K β)) with h0 | hpos
  · have hzero : ∀ k : ℕ, βTail K β (k + 2) = 0 := fun k ↦ by
      have hs := (hβ.βTail K).summable_sq
      have hle : (βTail K β (k + 2)) ^ 2 ≤ ∑' j : ℕ, (βTail K β (j + 2)) ^ 2 :=
        hs.le_tsum k fun _ _ ↦ sq_nonneg _
      rw [← pSpinCovSeries_one, ← h0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hae : ∀ᵐ ω ∂P,
        pSpinRandomFreeEnergy β g h ω = pSpinRandomFreeEnergy (βTrunc K β) g h ω := by
      filter_upwards [ae_summable_pSpinTerm_all hβ hdis] with ω hsum
      have hHeq : ∀ σ : Fin N → Bool,
          pSpinHamiltonian β g σ ω = pSpinHamiltonian (βTrunc K β) g σ ω := fun σ ↦ by
        have hsplit := pSpinHamiltonian_split_βTrunc_of_summable (K := K) hsum σ
        have htail0 : pSpinHamiltonian (βTail K β) g σ ω = 0 := by
          rw [pSpinHamiltonian_def]
          simp [pSpinTerm_def, hzero]
        linarith
      simp only [pSpinRandomFreeEnergy_def, pSpinPartition_def, hHeq]
    have hi0 : ∫ ω, |pSpinRandomFreeEnergy β g h ω -
        pSpinRandomFreeEnergy (βTrunc K β) g h ω| ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [hi0, ← h0, zero_mul, Real.sqrt_zero, mul_zero]
  · exact integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le hN hβ hdis h hpos

theorem tendsto_pSpinFreeEnergy_of_canon {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) (hcanon : ∀ K : ℕ, Tendsto (fun N : ℕ ↦ canonFreeEnergyK N K β h)
      atTop (𝓝 (parisiVariationalInf (βTrunc K β) h)))
    (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    Tendsto (fun N : ℕ ↦ pSpinFreeEnergy (P N) β (g N) h)
      atTop (𝓝 (parisiVariationalInf β h)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_bd : Tendsto (fun K : ℕ ↦
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pSpinCovSeries_βTail_one hβ).mul_const (Real.log 2)).sqrt.const_mul 2
    simpa [Real.sqrt_zero, mul_zero] using h0
  have hev_tail : ∀ᶠ K in atTop,
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) < ε / 3 :=
    htail_bd.eventually (gt_mem_nhds (by positivity))
  have hev_inf : ∀ᶠ K in atTop,
      |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h| < ε / 3 := by
    have ht := tendsto_parisiVariationalInf_βTrunc hβ h
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨K₀, hK₀⟩ := ht (ε / 3) (by positivity)
    exact eventually_atTop.mpr ⟨K₀, fun K hK ↦ by simpa [Real.dist_eq] using hK₀ K hK⟩
  obtain ⟨K, hK_tail, hK_inf⟩ := (hev_tail.and hev_inf).exists
  have hcan := Metric.tendsto_atTop.mp (hcanon K) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hcan
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hdisN := hdis N hN1
  have := hdisN.1
  have hdiff_F :
      |pSpinFreeEnergy (P N) β (g N) h - pSpinFreeEnergy (P N) (βTrunc K β) (g N) h| ≤
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) := by
    rw [← integral_pSpinRandomFreeEnergy, ← integral_pSpinRandomFreeEnergy]
    have hi1 : Integrable (pSpinRandomFreeEnergy β (g N) h) (P N) :=
      (integrable_log_pSpinPartition' hβ hdisN h).const_mul _
    have hi2 : Integrable (pSpinRandomFreeEnergy (βTrunc K β) (g N) h) (P N) :=
      (integrable_log_pSpinPartition' (hβ.βTrunc K) hdisN h).const_mul _
    rw [← integral_sub hi1 hi2]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le' hN1 hβ hdisN h
  rw [pSpinFreeEnergy_βTrunc_eq_canon β hdisN h] at hdiff_F
  have hcanN := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq] at hcanN ⊢
  have htri : |pSpinFreeEnergy (P N) β (g N) h - parisiVariationalInf β h| ≤
      |pSpinFreeEnergy (P N) β (g N) h - canonFreeEnergyK N K β h| +
        |canonFreeEnergyK N K β h - parisiVariationalInf (βTrunc K β) h| +
        |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h| := by
    have h1 := abs_sub_le (pSpinFreeEnergy (P N) β (g N) h) (canonFreeEnergyK N K β h)
      (parisiVariationalInf β h)
    have h2 := abs_sub_le (canonFreeEnergyK N K β h) (parisiVariationalInf (βTrunc K β) h)
      (parisiVariationalInf β h)
    linarith
  linarith

private lemma ae_pSpinRandomFreeEnergy_const_of_cov_zero {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h0 : pSpinCovSeries β 1 = 0)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    ∀ᵐ ω ∂P, pSpinRandomFreeEnergy β g h ω = Real.log (2 * Real.cosh h) := by
  have hzero : ∀ k : ℕ, β (k + 2) = 0 := fun k ↦ by
    have hs := hβ.summable_sq
    have hle : (β (k + 2)) ^ 2 ≤ ∑' j : ℕ, (β (j + 2)) ^ 2 :=
      hs.le_tsum k fun _ _ ↦ sq_nonneg _
    rw [← pSpinCovSeries_one, h0] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  filter_upwards [ae_summable_pSpinTerm_all hβ hdis] with ω _
  have hH0 : ∀ σ : Fin N → Bool, pSpinHamiltonian β g σ ω = 0 := fun σ ↦ by
    rw [pSpinHamiltonian_def]
    simp [pSpinTerm_def, hzero]
  have heq : pSpinRandomFreeEnergy β g h ω = pSpinRandomFreeEnergy 0 g h ω := by
    simp only [pSpinRandomFreeEnergy_def, pSpinPartition_def, hH0, pSpinHamiltonian_zero_left]
  rw [heq, pSpinRandomFreeEnergy_zero_weights hN g h ω]

theorem ae_tendsto_and_l1_of_canon {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ)
    (hcanon : ∀ K : ℕ, Tendsto (fun N : ℕ ↦ canonFreeEnergyK N K β h)
      atTop (𝓝 (parisiVariationalInf (βTrunc K β) h)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : ∀ N, PSpinCouplingIndex N → Ω → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder P (g N)) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pSpinRandomFreeEnergy β (g N) h ω)
      atTop (𝓝 (parisiVariationalInf β h))) ∧
    Tendsto (fun N : ℕ ↦
        ∫ ω, |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ∂P)
      atTop (𝓝 0) := by
  have := (hdis 1 le_rfl).1
  rcases eq_or_lt_of_le (pSpinCovSeries_one_nonneg β) with h0 | hpos
  · have hinf_eq : parisiVariationalInf β h = Real.log (2 * Real.cosh h) :=
      parisiVariationalInf_const_of_cov_zero hβ h0.symm h
    have hae_all : ∀ᵐ ω ∂P, ∀ N : ℕ, 1 ≤ N →
        pSpinRandomFreeEnergy β (g N) h ω = Real.log (2 * Real.cosh h) := by
      rw [ae_all_iff]
      intro N
      by_cases hN : 1 ≤ N
      · filter_upwards [ae_pSpinRandomFreeEnergy_const_of_cov_zero hN hβ h0.symm (hdis N hN) h]
          with ω hω _ using hω
      · exact Eventually.of_forall fun _ hle ↦ absurd hle hN
    constructor
    · filter_upwards [hae_all] with ω hω
      rw [hinf_eq]
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hω N hN).symm⟩)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨1, fun N hN ↦ ?_⟩
      have hi0 : ∫ ω, |pSpinRandomFreeEnergy β (g N) h ω -
          parisiVariationalInf β h| ∂P = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_pSpinRandomFreeEnergy_const_of_cov_zero hN hβ h0.symm
          (hdis N hN) h] with ω hω
        rw [Pi.zero_apply, hω, hinf_eq, sub_self, abs_zero]
      simpa [Real.dist_eq, hi0] using hε
  · have hev_posK : ∀ᶠ K in atTop, 0 < pSpinCovSeries (βTrunc K β) 1 := by
      have ht : Tendsto (fun K : ℕ ↦ pSpinCovSeries (βTrunc K β) 1) atTop
          (𝓝 (pSpinCovSeries β 1)) := by
        have heq : (fun K : ℕ ↦ pSpinCovSeries (βTrunc K β) 1) =
            fun K ↦ pSpinCovSeries β 1 - pSpinCovSeries (βTail K β) 1 := by
          ext K
          have hadd := pSpinCovSeries_βTrunc_add_βTail hβ K (by norm_num : |(1 : ℝ)| ≤ 1)
          linarith
        rw [heq]
        simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_pSpinCovSeries_βTail_one hβ)
      exact ht.eventually (lt_mem_nhds hpos)
    have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pSpinRandomFreeEnergy β (g N) h ω)
        atTop (𝓝 (parisiVariationalInf β h)) := by
      have hae_m : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| <
            1 / ((m + 1 : ℕ) : ℝ) := by
        rw [ae_all_iff]
        intro m
        set δ : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) / 4
        have hδ : 0 < δ := by positivity
        have hev_tail : ∀ᶠ K in atTop,
            pSpinCovSeries (βTail K β) 1 < δ ^ 2 / (4 * Real.log 2) :=
          (tendsto_pSpinCovSeries_βTail_one hβ).eventually (gt_mem_nhds (by positivity))
        have hev_inf : ∀ᶠ K in atTop,
            |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h| < δ := by
          have ht := tendsto_parisiVariationalInf_βTrunc hβ h
          rw [Metric.tendsto_atTop] at ht
          obtain ⟨K₀, hK₀⟩ := ht δ hδ
          exact eventually_atTop.mpr
            ⟨K₀, fun K hK ↦ by simpa [Real.dist_eq] using hK₀ K hK⟩
        obtain ⟨K, hK_pos, hK_tail, hK_inf⟩ := (hev_posK.and (hev_tail.and hev_inf)).exists
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hcanon K) δ hδ
        let A : ℕ → Set Ω := fun N ↦ {ω | δ ≤
          |pSpinRandomFreeEnergy β (g N) h ω - pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω|}
        let B : ℕ → Set Ω := fun N ↦ {ω | δ ≤
          |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h|}
        let E : ℕ → Set Ω := fun N ↦ if 1 ≤ N then A N ∪ B N else ∅
        have hsumA : ∑' N : ℕ, P (if 1 ≤ N then A N else ∅) ≠ ∞ := by
          have hleA : ∀ N : ℕ, P (if 1 ≤ N then A N else ∅) ≤
              ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ N)) := fun N ↦ by
            by_cases hN : 1 ≤ N
            · simp only [hN, ↓reduceIte]
              rcases eq_or_lt_of_le (pSpinCovSeries_one_nonneg (βTail K β)) with hv0 | hv_pos
              · have hzero : ∀ k : ℕ, βTail K β (k + 2) = 0 := fun k ↦ by
                  have hs := (hβ.βTail K).summable_sq
                  have hle : (βTail K β (k + 2)) ^ 2 ≤
                      ∑' j : ℕ, (βTail K β (j + 2)) ^ 2 :=
                    hs.le_tsum k fun _ _ ↦ sq_nonneg _
                  rw [← pSpinCovSeries_one, ← hv0] at hle
                  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
                have hnull : P (A N) = 0 := by
                  refine measure_mono_null (s := A N) (t := {ω | ¬ ∀ σ,
                      Summable fun k ↦ pSpinTerm β (g N) k σ ω}) (fun ω hω hsum ↦ ?_) ?_
                  · have hHeq : ∀ σ : Fin N → Bool, pSpinHamiltonian β (g N) σ ω =
                        pSpinHamiltonian (βTrunc K β) (g N) σ ω := fun σ ↦ by
                      rw [pSpinHamiltonian_split_βTrunc_of_summable (K := K) hsum σ]
                      have htail0 : pSpinHamiltonian (βTail K β) (g N) σ ω = 0 := by
                        rw [pSpinHamiltonian_def]
                        simp [pSpinTerm_def, hzero]
                      linarith
                    have hfe : pSpinRandomFreeEnergy β (g N) h ω =
                        pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω := by
                      simp only [pSpinRandomFreeEnergy_def, pSpinPartition_def, hHeq]
                    change δ ≤ |pSpinRandomFreeEnergy β (g N) h ω -
                      pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω| at hω
                    rw [hfe, sub_self, abs_zero] at hω
                    linarith
                  · exact ae_iff.mp (ae_summable_pSpinTerm_all hβ (hdis N hN))
                rw [hnull]; exact bot_le
              · refine (measure_abs_pSpinRandomFreeEnergy_sub_βTrunc_ge_le hN hβ (hdis N hN) h
                  hδ hv_pos).trans ?_
                refine ENNReal.ofReal_le_ofReal ?_
                have hexp_le : Real.exp (-((N : ℝ) * δ ^ 2 /
                    (2 * pSpinCovSeries (βTail K β) 1))) ≤ ((1 / 4 : ℝ) ^ N) := by
                  have hbd : -((N : ℝ) * δ ^ 2 / (2 * pSpinCovSeries (βTail K β) 1)) ≤
                      (N : ℝ) * Real.log (1 / 4) := by
                    have h1 : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
                      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
                      push_cast; ring
                    rw [h1]
                    have hrat :
                        2 * Real.log 2 ≤ δ ^ 2 / (2 * pSpinCovSeries (βTail K β) 1) := by
                      rw [le_div_iff₀ (by positivity)]
                      have hmul := mul_lt_mul_of_pos_left hK_tail
                        (by positivity : 0 < 4 * Real.log 2)
                      have hdiv : 4 * Real.log 2 * (δ ^ 2 / (4 * Real.log 2)) = δ ^ 2 := by
                        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
                        field_simp [hl]
                      linarith
                    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                    have hmul := mul_le_mul_of_nonneg_left hrat hN_nn
                    linarith [show (N : ℝ) * (δ ^ 2 / (2 * pSpinCovSeries (βTail K β) 1)) =
                      (N : ℝ) * δ ^ 2 / (2 * pSpinCovSeries (βTail K β) 1) by ring]
                  refine (Real.exp_le_exp.mpr hbd).trans_eq ?_
                  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
                calc 2 * (2 : ℝ) ^ N * Real.exp (-((N : ℝ) * δ ^ 2 /
                        (2 * pSpinCovSeries (βTail K β) 1)))
                    ≤ 2 * (2 : ℝ) ^ N * ((1 / 4 : ℝ) ^ N) :=
                      mul_le_mul_of_nonneg_left hexp_le (by positivity)
                  _ = 2 * ((1 / 2 : ℝ) ^ N) := by
                      rw [mul_assoc, ← mul_pow]; norm_num
            · simp only [hN, ↓reduceIte, measure_empty]; exact bot_le
          have hs_real : Summable fun N : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ N) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
          refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hleA)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_real]
          exact ENNReal.ofReal_ne_top
        have hsumB : ∑' N : ℕ, P (if 1 ≤ N then B N else ∅) ≠ ∞ := by
          let r : ℝ := Real.exp (-2 * δ ^ 2 / (Real.pi ^ 2 * pSpinCovSeries (βTrunc K β) 1))
          have hr_pos : 0 < r := Real.exp_pos _
          have hr_lt : r < 1 := by
            rw [Real.exp_lt_one_iff]
            exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hδ])
              (mul_pos (sq_pos_of_pos Real.pi_pos) hK_pos)
          have hleB : ∀ N : ℕ, P (if 1 ≤ N then B N else ∅) ≤
              ENNReal.ofReal (2 * r ^ N) := fun N ↦ by
            by_cases hN : 1 ≤ N
            · simp only [hN, ↓reduceIte]
              have hlaw := pSpinRandomFreeEnergy_βTrunc_hasLaw (K := K) β (hdis N hN) h
              have hm_set : MeasurableSet {y : ℝ | δ ≤ |y - canonFreeEnergyK N K β h|} :=
                measurableSet_le measurable_const
                  (continuous_id.sub continuous_const).abs.measurable
              have hP_eq : P (B N) = canonMeasureK N K
                  {x | δ ≤ |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h|} := by
                have hB_eq : B N = (pSpinRandomFreeEnergy (βTrunc K β) (g N) h) ⁻¹'
                    {y : ℝ | δ ≤ |y - canonFreeEnergyK N K β h|} := rfl
                rw [hB_eq, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm_set,
                  hlaw.map_eq, Measure.map_apply (continuous_canonRandomFreeEnergyK β h).measurable
                  hm_set]
                rfl
              rw [hP_eq]
              refine (measure_abs_sub_canonFreeEnergyK_le hN β hK_pos h hδ.le).trans ?_
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              dsimp only [r]
              rw [← Real.exp_nat_mul]
              congr 2; ring
            · simp only [hN, ↓reduceIte, measure_empty]; exact bot_le
          have hs_real : Summable fun N : ℕ ↦ 2 * r ^ N :=
            (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 2
          refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hleB)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_real]
          exact ENNReal.ofReal_ne_top
        have hsumE : ∑' N : ℕ, P (E N) ≠ ∞ := by
          have hleE : ∀ N : ℕ, P (E N) ≤
              P (if 1 ≤ N then A N else ∅) + P (if 1 ≤ N then B N else ∅) := fun N ↦ by
            by_cases hN : 1 ≤ N
            · simp only [E, hN, ↓reduceIte]; exact measure_union_le _ _
            · simp only [E, hN, ↓reduceIte, measure_empty, add_zero, le_rfl]
          have hfin_sum : ∑' N : ℕ,
              (P (if 1 ≤ N then A N else ∅) + P (if 1 ≤ N then B N else ∅)) ≠ ∞ := by
            rw [tsum_add]
            exact ENNReal.add_ne_top.mpr ⟨hsumA, hsumB⟩
          exact ne_top_of_le_ne_top hfin_sum (tsum_le_tsum hleE)
        have hev_notE : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ E N := ae_eventually_notMem hsumE
        filter_upwards [hev_notE] with ω hω
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω
        refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
        have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        have hN_geN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
        have hN_geN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
        have hnotE := hN₁ N hN_geN1
        simp only [E, hN_ge1, ↓reduceIte, Set.mem_union, not_or] at hnotE
        have hnotA : |pSpinRandomFreeEnergy β (g N) h ω -
            pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω| < δ := lt_of_not_ge hnotE.1
        have hnotB : |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω -
            canonFreeEnergyK N K β h| < δ := lt_of_not_ge hnotE.2
        have hcanN := hN₀ N hN_geN0
        rw [Real.dist_eq] at hcanN
        have h1 := abs_sub_le (pSpinRandomFreeEnergy β (g N) h ω)
          (pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω) (parisiVariationalInf β h)
        have h2 := abs_sub_le (pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω)
          (canonFreeEnergyK N K β h) (parisiVariationalInf β h)
        have h3 := abs_sub_le (canonFreeEnergyK N K β h)
          (parisiVariationalInf (βTrunc K β) h) (parisiVariationalInf β h)
        have h4 : (1 / ((m + 1 : ℕ) : ℝ)) = 4 * δ := by dsimp only [δ]; ring
        linarith
      filter_upwards [hae_m] with ω hω
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N₀, hN₀⟩ := hω m
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN₀ N hN).trans (by push_cast; exact hm)
    have hl1 : Tendsto (fun N : ℕ ↦
        ∫ ω, |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ∂P)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail_bd : Tendsto (fun K : ℕ ↦
          2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2)) atTop (𝓝 0) := by
        have h0 := ((tendsto_pSpinCovSeries_βTail_one hβ).mul_const (Real.log 2)).sqrt.const_mul 2
        simpa [Real.sqrt_zero, mul_zero] using h0
      have hev_tail : ∀ᶠ K in atTop,
          2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) < ε / 4 :=
        htail_bd.eventually (gt_mem_nhds (by positivity))
      have hev_inf : ∀ᶠ K in atTop,
          |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h| < ε / 4 := by
        have ht := tendsto_parisiVariationalInf_βTrunc hβ h
        rw [Metric.tendsto_atTop] at ht
        obtain ⟨K₀, hK₀⟩ := ht (ε / 4) (by positivity)
        exact eventually_atTop.mpr ⟨K₀, fun K hK ↦ by simpa [Real.dist_eq] using hK₀ K hK⟩
      obtain ⟨K, hK_tail, hK_inf⟩ := (hev_tail.and hev_inf).exists
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hcanon K) (ε / 4) (by positivity)
      have hvar_bd : Tendsto (fun N : ℕ ↦
          Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ))) atTop (𝓝 0) := by
        have ht := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun N : ℕ ↦ pSpinCovSeries (βTrunc K β) 1 / (N : ℝ)) atTop (𝓝 0))
        simpa [Real.sqrt_zero] using ht.sqrt
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hvar_bd) (ε / 4) (by positivity)
      refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
      have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hN_geN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      have hN_geN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      have hdisN := hdis N hN_ge1
      have hi_full : Integrable (fun ω ↦
          |pSpinRandomFreeEnergy β (g N) h ω -
            pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω|) P :=
        (((integrable_log_pSpinPartition' hβ hdisN h).const_mul _).sub
          ((integrable_log_pSpinPartition' (hβ.βTrunc K) hdisN h).const_mul _)).abs
      have hi_trunc : Integrable (fun ω ↦
          |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h|) P :=
        (((integrable_log_pSpinPartition' (hβ.βTrunc K) hdisN h).const_mul _).sub
          (integrable_const _)).abs
      have htri_pt : ∀ ω : Ω,
          |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ≤
            |pSpinRandomFreeEnergy β (g N) h ω -
              pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω| +
            |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h| +
            (|canonFreeEnergyK N K β h - parisiVariationalInf (βTrunc K β) h| +
              |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h|) := fun ω ↦ by
        have h1 := abs_sub_le (pSpinRandomFreeEnergy β (g N) h ω)
          (pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω) (parisiVariationalInf β h)
        have h2 := abs_sub_le (pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω)
          (canonFreeEnergyK N K β h) (parisiVariationalInf β h)
        have h3 := abs_sub_le (canonFreeEnergyK N K β h)
          (parisiVariationalInf (βTrunc K β) h) (parisiVariationalInf β h)
        linarith
      have hi_lhs : Integrable (fun ω ↦
          |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h|) P :=
        (((integrable_log_pSpinPartition' hβ hdisN h).const_mul _).sub
          (integrable_const _)).abs
      have hi_rhs : Integrable (fun ω ↦
          |pSpinRandomFreeEnergy β (g N) h ω -
            pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω| +
          |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h| +
          (|canonFreeEnergyK N K β h - parisiVariationalInf (βTrunc K β) h| +
            |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h|)) P :=
        (hi_full.add hi_trunc).add (integrable_const _)
      have hint_mono := integral_mono hi_lhs hi_rhs htri_pt
      have hadd1 := integral_add (f := fun ω ↦
          |pSpinRandomFreeEnergy β (g N) h ω -
            pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω| +
          |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h|)
        (g := fun _ ↦
          |canonFreeEnergyK N K β h - parisiVariationalInf (βTrunc K β) h| +
          |parisiVariationalInf (βTrunc K β) h - parisiVariationalInf β h|)
        (hi_full.add hi_trunc) (integrable_const _)
      have hadd2 := integral_add (f := fun ω ↦
          |pSpinRandomFreeEnergy β (g N) h ω -
            pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω|)
        (g := fun ω ↦
          |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω - canonFreeEnergyK N K β h|)
        hi_full hi_trunc
      rw [hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_mono
      have htail_i :=
        integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le' (K := K) hN_ge1 hβ hdisN h
      have htrunc_i : ∫ ω, |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω -
            canonFreeEnergyK N K β h| ∂P ≤
          Real.sqrt (pSpinCovSeries (βTrunc K β) 1 / (N : ℝ)) := by
        have heq_law : ∫ ω, |pSpinRandomFreeEnergy (βTrunc K β) (g N) h ω -
              canonFreeEnergyK N K β h| ∂P =
            ∫ x, |canonRandomFreeEnergyK β h x - canonFreeEnergyK N K β h|
              ∂canonMeasureK N K := by
          simp_rw [pSpinRandomFreeEnergy_βTrunc_eq_canon]
          exact (hasLaw_projDisorderK K hdisN).integral_comp
            ((continuous_canonRandomFreeEnergyK β h).sub
              continuous_const).abs.aestronglyMeasurable
        rw [heq_law]
        exact integral_abs_sub_canonFreeEnergyK_le hN_ge1 β h
      have hvar_lt := hN₁ N hN_geN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hvar_lt
      have hcanN := hN₀ N hN_geN0
      rw [Real.dist_eq] at hcanN
      have hint_nn : 0 ≤ ∫ ω,
          |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ∂P :=
        integral_nonneg fun _ ↦ abs_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
      linarith
    exact ⟨hae_conv, hl1⟩

end TailApproximationAndReduction

end ProbabilityTheory
