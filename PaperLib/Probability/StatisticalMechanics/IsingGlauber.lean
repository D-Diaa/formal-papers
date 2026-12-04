module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.InformationTheory.Hamming

/-!
# Continuous-Time Heat-Bath Glauber Dynamics for Finite Ising Models

Continuous-time single-site heat-bath Glauber dynamics on finite Boolean spin configurations
`V → Bool`, built directly on `PaperLib.Probability.StatisticalMechanics.IsingModel`
(`isingSpin`, `isingHamiltonian`, `isingBoltzmannWeight`, `isingPartition`, `isingGibbsMeasure`),
`PaperLib.Probability.MarkovProcess.MatrixUniformization` (`Matrix.IsMarkovGenerator`,
`Matrix.departureRate`, `Matrix.maxDepartureRate`, `Matrix.uniformizedChain`), and
`PaperLib.Probability.MarkovChain.FiniteMixing` (`IsProbDist`, `IsStochasticMatrix`,
`IsStationaryMeasure`, `IsReversibleMeasure`, `Matrix.IsPrimitive`, `Matrix.absSpectralGap`).

## Main declarations

- `ProbabilityTheory.isingGibbsVec`, `ProbabilityTheory.isingGibbsVec_pos`,
  `ProbabilityTheory.sum_isingGibbsVec_eq_one`, `ProbabilityTheory.isProbDist_isingGibbsVec`,
  `ProbabilityTheory.isingGibbsMeasure_real_singleton_eq_isingGibbsVec`.
- `ProbabilityTheory.isingFlipSite`, `ProbabilityTheory.isingFlipSite_isingFlipSite`,
  `ProbabilityTheory.isingFlipSite_ne_self`, `ProbabilityTheory.isingFlipSite_injective_site`,
  `ProbabilityTheory.hammingDist_eq_one_iff`, `ProbabilityTheory.exists_isingFlipSite_path`.
- `ProbabilityTheory.isingGlauberFlipRate`, `ProbabilityTheory.isingGlauberFlipRate_pos`,
  `ProbabilityTheory.isingGlauberFlipRate_lt_one`,
  `ProbabilityTheory.isingGlauberFlipRate_add_flip`,
  `ProbabilityTheory.isingBoltzmannWeight_mul_isingGlauberFlipRate`.
- `ProbabilityTheory.isingSingleSiteGenerator`, `ProbabilityTheory.isingGlauberGenerator`,
  `ProbabilityTheory.isMarkovGenerator_isingSingleSiteGenerator`,
  `ProbabilityTheory.isMarkovGenerator_isingGlauberGenerator`,
  `ProbabilityTheory.isReversibleMeasure_isingSingleSiteGenerator`,
  `ProbabilityTheory.isReversibleMeasure_isingGlauberGenerator`,
  `ProbabilityTheory.vecMul_isingGlauberGenerator_eq_zero`.
- `ProbabilityTheory.departureRate_isingSingleSiteGenerator_lt_one`,
  `ProbabilityTheory.departureRate_isingGlauberGenerator_le_card`,
  `ProbabilityTheory.departureRate_isingGlauberGenerator_lt_card`,
  `ProbabilityTheory.maxDepartureRate_isingGlauberGenerator_le_card`.
- `ProbabilityTheory.uniformizedChain_isingGlauberGenerator_diag_pos`,
  `ProbabilityTheory.uniformizedChain_isingGlauberGenerator_flip_pos`,
  `ProbabilityTheory.pow_uniformizedChain_isingGlauberGenerator_pos_iff`,
  `ProbabilityTheory.forall_pow_uniformizedChain_isingGlauberGenerator_pos_iff`,
  `ProbabilityTheory.isPrimitive_uniformizedChain_isingGlauberGenerator`,
  `ProbabilityTheory.absSpectralGap_uniformizedChain_isingGlauberGenerator_pos`.
- Zero-coupling concrete non-vacuity and sharpness witnesses on `Fin 1` and `Fin 2`.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Matrix
open scoped BigOperators Matrix

/-! ### 1. Boltzmann–Gibbs density vector and single-site spin-flip operation -/

section GibbsVector
variable {V : Type*} [Fintype V]

/-- Boltzmann–Gibbs density vector $\pi_{\beta, J, h}(\omega) = w_{\beta, J, h}(\omega) /
Z_V(\beta, J, h)$ on Boolean spin configurations `V → Bool`. -/
noncomputable def isingGibbsVec (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) : ℝ :=
  isingBoltzmannWeight β J h ω / isingPartition β J h

/-- Definitional unfolding of `isingGibbsVec`. -/
theorem isingGibbsVec_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    isingGibbsVec β J h ω = isingBoltzmannWeight β J h ω / isingPartition β J h := rfl

/-- Every coordinate of `isingGibbsVec` is strictly positive. -/
theorem isingGibbsVec_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    0 < isingGibbsVec β J h ω :=
  div_pos (isingBoltzmannWeight_pos β J h ω) (isingPartition_pos β J h)

/-- Every coordinate of `isingGibbsVec` is nonnegative. -/
theorem isingGibbsVec_nonneg (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    0 ≤ isingGibbsVec β J h ω := (isingGibbsVec_pos β J h ω).le

/-- Real singleton mass of `isingGibbsMeasure` agrees with `isingGibbsVec`. -/
theorem isingGibbsMeasure_real_singleton_eq_isingGibbsVec (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : (isingGibbsMeasure β J h).real {ω} = isingGibbsVec β J h ω := by
  rw [isingGibbsMeasure_real_singleton, isingGibbsVec_def]

/-- Bridge between any `Fintype (V → Bool)` sum of `isingBoltzmannWeight` and `isingPartition`. -/
theorem sum_isingBoltzmannWeight_eq_isingPartition [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ∑ ω : V → Bool, isingBoltzmannWeight β J h ω = isingPartition β J h := by
  rw [isingPartition_eq_tsum, tsum_fintype]

/-- The entries of `isingGibbsVec` sum to $1$ over `V → Bool`. -/
theorem sum_isingGibbsVec_eq_one [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    ∑ ω : V → Bool, isingGibbsVec β J h ω = 1 := by
  simp only [isingGibbsVec_def, ← Finset.sum_div, sum_isingBoltzmannWeight_eq_isingPartition]
  exact div_self (isingPartition_pos β J h).ne'

/-- `isingGibbsVec β J h` is a probability distribution on `V → Bool`. -/
theorem isProbDist_isingGibbsVec [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsProbDist (isingGibbsVec β J h) :=
  isProbDist_iff.mpr ⟨isingGibbsVec_nonneg β J h, sum_isingGibbsVec_eq_one β J h⟩

end GibbsVector

section FlipSite
variable {V : Type*}

/-- Single-site spin-flip $\omega^v$ flipping coordinate $v \in V$ of $\omega : V \to \mathrm{Bool}$
while leaving all other coordinates unchanged. -/
def isingFlipSite [DecidableEq V] (ω : V → Bool) (v : V) : V → Bool :=
  Function.update ω v (!ω v)

/-- Definitional unfolding of `isingFlipSite`. -/
theorem isingFlipSite_def [DecidableEq V] (ω : V → Bool) (v : V) :
    isingFlipSite ω v = Function.update ω v (!ω v) := rfl

/-- Evaluating `isingFlipSite ω v` at the flipped site $v$ yields `!ω v`. -/
@[simp, grind =] theorem isingFlipSite_same [DecidableEq V] (ω : V → Bool) (v : V) :
    isingFlipSite ω v v = !ω v := by
  rw [isingFlipSite_def]; exact Function.update_self v (!ω v) ω

/-- Evaluating `isingFlipSite ω v` at any site $u \ne v$ leaves $\omega(u)$ unchanged. -/
@[simp, grind =] theorem isingFlipSite_ne [DecidableEq V] (ω : V → Bool) {u v : V} (h : u ≠ v) :
    isingFlipSite ω v u = ω u := by
  rw [isingFlipSite_def]; exact Function.update_of_ne h (!ω v) ω

/-- Flipping the same site twice restores the original configuration. -/
@[simp, grind =] theorem isingFlipSite_isingFlipSite [DecidableEq V] (ω : V → Bool) (v : V) :
    isingFlipSite (isingFlipSite ω v) v = ω := by
  ext u; by_cases huv : u = v <;> [subst huv; skip] <;> simp_all

/-- Flipping a site always produces a strictly distinct configuration. -/
theorem isingFlipSite_ne_self [DecidableEq V] (ω : V → Bool) (v : V) :
    isingFlipSite ω v ≠ ω := fun h ↦ by
  have hv := congr_fun h v; rw [isingFlipSite_same] at hv
  cases hω : ω v <;> simp [hω] at hv

/-- Single-site spin flips commute: $(\omega^u)^v = (\omega^v)^u$. -/
theorem isingFlipSite_comm [DecidableEq V] (ω : V → Bool) (u v : V) :
    isingFlipSite (isingFlipSite ω u) v = isingFlipSite (isingFlipSite ω v) u := by
  ext w; by_cases hwu : w = u <;> by_cases hwv : w = v
  · subst hwu; subst hwv; simp
  · subst hwu; simp [hwv]
  · subst hwv; simp [hwu]
  · simp [hwu, hwv]

/-- Injectivity of `isingFlipSite` in the site argument: $\omega^u = \omega^v \implies u = v$. -/
theorem isingFlipSite_injective_site [DecidableEq V] {ω : V → Bool} {u v : V}
    (h : isingFlipSite ω u = isingFlipSite ω v) : u = v := by
  by_contra huv
  have hu := congr_fun h u; rw [isingFlipSite_same, isingFlipSite_ne ω huv] at hu
  cases hω : ω u <;> simp [hω] at hu

/-- For each fixed site $v \in V$, the spin-flip map $\omega \mapsto \omega^v$ is injective. -/
theorem isingFlipSite_injective_config [DecidableEq V] (v : V) :
    Function.Injective (fun ω : V → Bool ↦ isingFlipSite ω v) :=
  Function.Involutive.injective fun ω ↦ isingFlipSite_isingFlipSite ω v

/-- The Hamming distance between $\omega$ and its single-site flip $\omega^v$ equals $1$. -/
@[simp, grind =] theorem hammingDist_isingFlipSite_self [Fintype V] [DecidableEq V]
    (ω : V → Bool) (v : V) : hammingDist ω (isingFlipSite ω v) = 1 := by
  have hfilt : Finset.univ.filter (fun u : V ↦ ω u ≠ isingFlipSite ω v u) = {v} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases huv : u = v <;> [subst huv; skip] <;> simp_all
  dsimp only [hammingDist]; rw [hfilt, Finset.card_singleton]

/-- Two Boolean configurations lie at Hamming distance $1$ iff they differ by a single-site flip. -/
theorem hammingDist_eq_one_iff [Fintype V] [DecidableEq V] {σ τ : V → Bool} :
    hammingDist σ τ = 1 ↔ ∃ v : V, τ = isingFlipSite σ v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ hammingDist_isingFlipSite_self σ v⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  refine ⟨v, funext fun u ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    have hmem : u ∈ Finset.univ.filter (fun w : V ↦ σ w ≠ τ w) :=
      hv ▸ Finset.mem_singleton_self u
    have hne : σ u ≠ τ u := (Finset.mem_filter.mp hmem).2
    rw [isingFlipSite_same]; cases h1 : σ u <;> cases h2 : τ u <;> simp_all
  · have hnot : u ∉ Finset.univ.filter (fun w : V ↦ σ w ≠ τ w) := by rw [hv]; simp [huv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [isingFlipSite_ne σ huv, hnot]

/-- Flipping a disagreeing site decreases Hamming distance by exactly $1$. -/
theorem hammingDist_isingFlipSite_add_one [Fintype V] [DecidableEq V] {σ τ : V → Bool} {v : V}
    (hv : σ v ≠ τ v) : hammingDist (isingFlipSite σ v) τ + 1 = hammingDist σ τ := by
  have hmem : v ∈ Finset.univ.filter (fun u : V ↦ σ u ≠ τ u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have herase : Finset.univ.filter (fun u : V ↦ isingFlipSite σ v u ≠ τ u) =
      (Finset.univ.filter (fun u : V ↦ σ u ≠ τ u)).erase v := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases huv : u = v
    · subst huv; simp only [isingFlipSite_same, ne_eq, not_true_eq_false, false_and, iff_false,
        not_not]; cases h1 : σ u <;> cases h2 : τ u <;> simp_all
    · simp [huv]
  dsimp only [hammingDist]; rw [herase, Finset.card_erase_add_one hmem]

/-- The Hamming distance between $\sigma$ and its global spin-flip `flipConfig σ` equals $|V|$. -/
@[simp, grind =] theorem hammingDist_flipConfig [Fintype V] (σ : V → Bool) :
    hammingDist σ (flipConfig σ) = Fintype.card V := by
  dsimp only [hammingDist]
  have hfilt : Finset.univ.filter (fun u : V ↦ σ u ≠ flipConfig σ u) = Finset.univ := by
    ext u; simp
  rw [hfilt, Finset.card_univ]

/-- Any two configurations $\sigma, \tau : V \to \mathrm{Bool}$ are connected by a sequence of
exactly `hammingDist σ τ` single-site spin flips. -/
theorem exists_isingFlipSite_path [Fintype V] [DecidableEq V] (σ τ : V → Bool) :
    ∃ p : Fin (hammingDist σ τ) → V, (List.ofFn p).foldl isingFlipSite σ = τ := by
  have aux : ∀ d : ℕ, ∀ σ : V → Bool, hammingDist σ τ = d →
      ∃ p : Fin d → V, (List.ofFn p).foldl isingFlipSite σ = τ := by
    intro d; induction d with
    | zero => intro σ h0; exact ⟨Fin.elim0, by simp [eq_of_hammingDist_eq_zero h0]⟩
    | succ d ih =>
      intro σ hd
      have hne : σ ≠ τ := fun h ↦ by subst h; simp at hd
      obtain ⟨v, hv⟩ : ∃ v : V, σ v ≠ τ v := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨q, hq⟩ := ih (isingFlipSite σ v)
        (by have := hammingDist_isingFlipSite_add_one hv; omega)
      exact ⟨Fin.cons v q, by simpa [List.ofFn_succ, List.foldl_cons] using hq⟩
  exact aux (hammingDist σ τ) σ rfl

end FlipSite

/-! ### 2. Heat-bath Glauber flip rates and continuous-time generators -/

section GlauberGenerator
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-site heat-bath Glauber flip rate
$c_{\beta, J, h}(\omega, v) = w(\omega^v) / (w(\omega) + w(\omega^v))$. -/
noncomputable def isingGlauberFlipRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool)
    (v : V) : ℝ :=
  isingBoltzmannWeight β J h (isingFlipSite ω v) /
    (isingBoltzmannWeight β J h ω + isingBoltzmannWeight β J h (isingFlipSite ω v))

/-- Definitional unfolding of `isingGlauberFlipRate`. -/
theorem isingGlauberFlipRate_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) (v : V) :
    isingGlauberFlipRate β J h ω v =
      isingBoltzmannWeight β J h (isingFlipSite ω v) /
        (isingBoltzmannWeight β J h ω + isingBoltzmannWeight β J h (isingFlipSite ω v)) := rfl

/-- Every heat-bath Glauber flip rate is strictly positive. -/
theorem isingGlauberFlipRate_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) (v : V) :
    0 < isingGlauberFlipRate β J h ω v :=
  div_pos (isingBoltzmannWeight_pos β J h _)
    (add_pos (isingBoltzmannWeight_pos β J h _) (isingBoltzmannWeight_pos β J h _))

/-- Every heat-bath Glauber flip rate is nonnegative. -/
theorem isingGlauberFlipRate_nonneg (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool)
    (v : V) : 0 ≤ isingGlauberFlipRate β J h ω v := (isingGlauberFlipRate_pos β J h ω v).le

/-- Every heat-bath Glauber flip rate is strictly less than $1$. -/
theorem isingGlauberFlipRate_lt_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool)
    (v : V) : isingGlauberFlipRate β J h ω v < 1 := by
  rw [isingGlauberFlipRate_def,
    div_lt_one (add_pos (isingBoltzmannWeight_pos β J h _) (isingBoltzmannWeight_pos β J h _))]
  exact lt_add_of_pos_left _ (isingBoltzmannWeight_pos β J h ω)

/-- Every heat-bath Glauber flip rate is at most $1$. -/
theorem isingGlauberFlipRate_le_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool)
    (v : V) : isingGlauberFlipRate β J h ω v ≤ 1 := (isingGlauberFlipRate_lt_one β J h ω v).le

/-- Complementary heat-bath flip rates at $\omega$ and $\omega^v$ sum to $1$. -/
theorem isingGlauberFlipRate_add_flip (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool)
    (v : V) :
    isingGlauberFlipRate β J h ω v + isingGlauberFlipRate β J h (isingFlipSite ω v) v = 1 := by
  simp only [isingGlauberFlipRate_def, isingFlipSite_isingFlipSite]
  have hden : isingBoltzmannWeight β J h ω +
      isingBoltzmannWeight β J h (isingFlipSite ω v) ≠ 0 :=
    (add_pos (isingBoltzmannWeight_pos β J h _) (isingBoltzmannWeight_pos β J h _)).ne'
  rw [add_comm (isingBoltzmannWeight β J h (isingFlipSite ω v)) (isingBoltzmannWeight β J h ω),
    ← add_div, add_comm, div_self hden]

/-- Local detailed-balance identity for the unnormalized Boltzmann weight. -/
theorem isingBoltzmannWeight_mul_isingGlauberFlipRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingBoltzmannWeight β J h ω * isingGlauberFlipRate β J h ω v =
      isingBoltzmannWeight β J h (isingFlipSite ω v) *
        isingGlauberFlipRate β J h (isingFlipSite ω v) v := by
  simp only [isingGlauberFlipRate_def, isingFlipSite_isingFlipSite]
  rw [add_comm (isingBoltzmannWeight β J h (isingFlipSite ω v)) (isingBoltzmannWeight β J h ω)]
  ring

/-- Local detailed-balance identity for the normalized Gibbs density vector `isingGibbsVec`. -/
theorem isingGibbsVec_mul_isingGlauberFlipRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingGibbsVec β J h ω * isingGlauberFlipRate β J h ω v =
      isingGibbsVec β J h (isingFlipSite ω v) *
        isingGlauberFlipRate β J h (isingFlipSite ω v) v := by
  rw [isingGibbsVec_def, isingGibbsVec_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    isingBoltzmannWeight_mul_isingGlauberFlipRate]

/-- Single-site continuous-time heat-bath Glauber generator $Q_v$ acting at vertex $v \in V$. -/
noncomputable def isingSingleSiteGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  fun σ τ ↦
    if τ = isingFlipSite σ v then isingGlauberFlipRate β J h σ v
    else if τ = σ then -isingGlauberFlipRate β J h σ v
    else 0

/-- Definitional unfolding of `isingSingleSiteGenerator`. -/
theorem isingSingleSiteGenerator_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V) :
    isingSingleSiteGenerator β J h v = fun σ τ ↦
      if τ = isingFlipSite σ v then isingGlauberFlipRate β J h σ v
      else if τ = σ then -isingGlauberFlipRate β J h σ v
      else 0 := rfl

/-- Entrywise evaluation of `isingSingleSiteGenerator`. -/
theorem isingSingleSiteGenerator_apply (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V)
    (σ τ : V → Bool) :
    isingSingleSiteGenerator β J h v σ τ =
      if τ = isingFlipSite σ v then isingGlauberFlipRate β J h σ v
      else if τ = σ then -isingGlauberFlipRate β J h σ v
      else 0 := rfl

/-- Diagonal entry of `isingSingleSiteGenerator β J h v`. -/
@[simp, grind =] theorem isingSingleSiteGenerator_diag (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (v : V) (σ : V → Bool) :
    isingSingleSiteGenerator β J h v σ σ = -isingGlauberFlipRate β J h σ v := by
  simp [isingSingleSiteGenerator_apply, (isingFlipSite_ne_self σ v).symm]

/-- Single-site flip entry of `isingSingleSiteGenerator β J h v`. -/
@[simp, grind =] theorem isingSingleSiteGenerator_flip (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (v : V) (σ : V → Bool) :
    isingSingleSiteGenerator β J h v σ (isingFlipSite σ v) = isingGlauberFlipRate β J h σ v := by
  simp [isingSingleSiteGenerator_apply]

/-- Every entry of `isingSingleSiteGenerator β J h v` outside `{σ, σ^v}` is zero. -/
theorem isingSingleSiteGenerator_eq_zero_of_ne (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V)
    {σ τ : V → Bool} (h1 : τ ≠ isingFlipSite σ v) (h2 : τ ≠ σ) :
    isingSingleSiteGenerator β J h v σ τ = 0 := by
  simp [isingSingleSiteGenerator_apply, h1, h2]

/-- Every row of `isingSingleSiteGenerator β J h v` sums to $0$. -/
theorem sum_isingSingleSiteGenerator_row (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V)
    (σ : V → Bool) : ∑ τ : V → Bool, isingSingleSiteGenerator β J h v σ τ = 0 := by
  have hsplit : ∀ τ : V → Bool, isingSingleSiteGenerator β J h v σ τ =
      (if τ = isingFlipSite σ v then isingGlauberFlipRate β J h σ v else 0) +
        (if τ = σ then -isingGlauberFlipRate β J h σ v else 0) := fun τ ↦ by
    by_cases h1 : τ = isingFlipSite σ v
    · subst h1; simp [isingFlipSite_ne_self σ v]
    · by_cases h2 : τ = σ
      · subst h2; simp [h1]
      · simp [isingSingleSiteGenerator_eq_zero_of_ne β J h v h1 h2, h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Full continuous-time heat-bath Glauber dynamics generator
$Q_{\beta, J, h} = \sum_{v \in V} Q_v$ on `V → Bool`. -/
noncomputable def isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  ∑ v : V, isingSingleSiteGenerator β J h v

/-- Definitional unfolding of `isingGlauberGenerator`. -/
theorem isingGlauberGenerator_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGlauberGenerator β J h = ∑ v : V, isingSingleSiteGenerator β J h v := rfl

/-- Entrywise expansion of `isingGlauberGenerator` as a sum over vertices $v \in V$. -/
theorem isingGlauberGenerator_apply (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ τ : V → Bool) :
    isingGlauberGenerator β J h σ τ = ∑ v : V, isingSingleSiteGenerator β J h v σ τ := by
  rw [isingGlauberGenerator_def, Matrix.sum_apply]

/-- Diagonal entry of `isingGlauberGenerator β J h`: negative sum of single-site flip rates. -/
@[simp, grind =] theorem isingGlauberGenerator_diag (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) :
    isingGlauberGenerator β J h σ σ = -∑ v : V, isingGlauberFlipRate β J h σ v := by
  rw [isingGlauberGenerator_apply]
  simp only [isingSingleSiteGenerator_diag, Finset.sum_neg_distrib]

/-- Single-site flip entry of `isingGlauberGenerator β J h` equals `isingGlauberFlipRate`. -/
@[simp, grind =] theorem isingGlauberGenerator_flip (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (v : V) :
    isingGlauberGenerator β J h σ (isingFlipSite σ v) = isingGlauberFlipRate β J h σ v := by
  rw [isingGlauberGenerator_apply, Finset.sum_eq_single v]
  · exact isingSingleSiteGenerator_flip β J h v σ
  · intro u _ huv
    exact isingSingleSiteGenerator_eq_zero_of_ne β J h u
      (fun heq ↦ huv (isingFlipSite_injective_site heq).symm) (isingFlipSite_ne_self σ v)
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- Every single-site flip entry of `isingGlauberGenerator β J h` is strictly positive. -/
theorem isingGlauberGenerator_flip_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool)
    (v : V) : 0 < isingGlauberGenerator β J h σ (isingFlipSite σ v) := by
  rw [isingGlauberGenerator_flip]; exact isingGlauberFlipRate_pos β J h σ v

/-- Off-diagonal entries of `isingGlauberGenerator` vanish outside single-site flips. -/
theorem isingGlauberGenerator_eq_zero_of_ne_flip (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {σ τ : V → Bool} (hneq : τ ≠ σ) (hflip : ∀ v : V, τ ≠ isingFlipSite σ v) :
    isingGlauberGenerator β J h σ τ = 0 := by
  rw [isingGlauberGenerator_apply]
  exact Finset.sum_eq_zero fun v _ ↦ isingSingleSiteGenerator_eq_zero_of_ne β J h v (hflip v) hneq

/-- Off-diagonal entries of `isingGlauberGenerator` vanish whenever $\mathrm{d}_H(\sigma, \tau)
\ge 2$. -/
theorem isingGlauberGenerator_eq_zero_of_two_le_hammingDist (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {σ τ : V → Bool} (hd : 2 ≤ hammingDist σ τ) :
    isingGlauberGenerator β J h σ τ = 0 :=
  isingGlauberGenerator_eq_zero_of_ne_flip β J h
    (fun hst ↦ by subst hst; simp at hd) (fun v heq ↦ by subst heq; simp at hd)

end GlauberGenerator

/-! ### 3. Markov generator, reversibility, stationarity, and departure-rate theorems -/

section GeneratorProperties

private lemma isMarkovGenerator_sum {S ι : Type*} [Fintype S] (s : Finset ι)
    (Q : ι → Matrix S S ℝ) (hQ : ∀ i ∈ s, (Q i).IsMarkovGenerator) :
    (∑ i ∈ s, Q i).IsMarkovGenerator := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hQ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each single-site Glauber generator `isingSingleSiteGenerator β J h v` is a Markov generator. -/
theorem isMarkovGenerator_isingSingleSiteGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V) :
    (isingSingleSiteGenerator β J h v).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun σ τ hst ↦ ?_, sum_isingSingleSiteGenerator_row β J h v⟩
  rw [isingSingleSiteGenerator_apply]
  split_ifs with h1 h2
  · exact isingGlauberFlipRate_nonneg β J h σ v
  · exact (hst h2.symm).elim
  · exact le_rfl

/-- The full Glauber generator `isingGlauberGenerator β J h` is a Markov generator for arbitrary
parameters $\beta, J, h$. -/
theorem isMarkovGenerator_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    (isingGlauberGenerator β J h).IsMarkovGenerator := by
  rw [isingGlauberGenerator_def]
  exact isMarkovGenerator_sum Finset.univ (isingSingleSiteGenerator β J h) fun v _ ↦
    isMarkovGenerator_isingSingleSiteGenerator β J h v

/-- Each single-site generator satisfies detailed balance with respect to `isingGibbsVec β J h`. -/
theorem isReversibleMeasure_isingSingleSiteGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (v : V) : IsReversibleMeasure (isingSingleSiteGenerator β J h v) (isingGibbsVec β J h) := by
  intro σ τ
  by_cases hst : τ = σ
  · subst hst; rfl
  · by_cases hflip : τ = isingFlipSite σ v
    · subst hflip
      have hback : isingSingleSiteGenerator β J h v (isingFlipSite σ v) σ =
          isingGlauberFlipRate β J h (isingFlipSite σ v) v := by
        simpa [isingFlipSite_isingFlipSite] using
          isingSingleSiteGenerator_flip β J h v (isingFlipSite σ v)
      rw [isingSingleSiteGenerator_flip, hback]
      exact isingGibbsVec_mul_isingGlauberFlipRate β J h σ v
    · have hflip' : σ ≠ isingFlipSite τ v := fun heq ↦
        hflip (by rw [heq, isingFlipSite_isingFlipSite])
      rw [isingSingleSiteGenerator_eq_zero_of_ne β J h v hflip hst,
        isingSingleSiteGenerator_eq_zero_of_ne β J h v hflip' (Ne.symm hst), mul_zero, mul_zero]

/-- The full Glauber generator satisfies detailed balance with respect to `isingGibbsVec β J h`
for arbitrary parameters $\beta, J, h$. -/
theorem isReversibleMeasure_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsReversibleMeasure (isingGlauberGenerator β J h) (isingGibbsVec β J h) := by
  intro σ τ
  simp only [isingGlauberGenerator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ isReversibleMeasure_isingSingleSiteGenerator β J h v σ τ

/-- Stationarity of the Boltzmann–Gibbs distribution:
`isingGibbsVec β J h ᵥ* isingGlauberGenerator β J h = 0`. -/
theorem vecMul_isingGlauberGenerator_eq_zero (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsVec β J h ᵥ* isingGlauberGenerator β J h = 0 := by
  ext τ; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hrev := isReversibleMeasure_isingGlauberGenerator β J h
  have hrow := (isMarkovGenerator_isingGlauberGenerator β J h).row_sum τ
  calc ∑ σ : V → Bool, isingGibbsVec β J h σ * isingGlauberGenerator β J h σ τ
      = ∑ σ : V → Bool, isingGibbsVec β J h τ * isingGlauberGenerator β J h τ σ :=
        Finset.sum_congr rfl fun σ _ ↦ hrev σ τ
    _ = isingGibbsVec β J h τ * ∑ σ : V → Bool, isingGlauberGenerator β J h τ σ :=
        (Finset.mul_sum ..).symm
    _ = 0 := by rw [hrow, mul_zero]

/-- Invariance of `isingGibbsVec β J h` under $\exp(t Q_{\beta, J, h})$ for any $t \in \mathbb{R}$.
-/
theorem vecMul_exp_smul_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (t : ℝ) :
    isingGibbsVec β J h ᵥ* NormedSpace.exp (t • isingGlauberGenerator β J h) =
      isingGibbsVec β J h :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero (vecMul_isingGlauberGenerator_eq_zero β J h) t

/-- Departure rate of `isingSingleSiteGenerator β J h v` at $\sigma$ equals the flip rate. -/
@[simp, grind =] theorem departureRate_isingSingleSiteGenerator (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (v : V) (σ : V → Bool) :
    Matrix.departureRate (isingSingleSiteGenerator β J h v) σ =
      isingGlauberFlipRate β J h σ v := by
  rw [(isMarkovGenerator_isingSingleSiteGenerator β J h v).departureRate_eq_neg_diag σ,
    isingSingleSiteGenerator_diag, neg_neg]

/-- Every single-site Glauber departure rate is strictly positive. -/
theorem departureRate_isingSingleSiteGenerator_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (v : V)
    (σ : V → Bool) : 0 < Matrix.departureRate (isingSingleSiteGenerator β J h v) σ := by
  rw [departureRate_isingSingleSiteGenerator]; exact isingGlauberFlipRate_pos β J h σ v

/-- Every single-site Glauber departure rate is strictly less than $1$. -/
theorem departureRate_isingSingleSiteGenerator_lt_one (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (v : V) (σ : V → Bool) : Matrix.departureRate (isingSingleSiteGenerator β J h v) σ < 1 := by
  rw [departureRate_isingSingleSiteGenerator]; exact isingGlauberFlipRate_lt_one β J h σ v

/-- Total departure rate of `isingGlauberGenerator β J h` at $\sigma$ is the sum of flip rates. -/
theorem departureRate_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) :
    Matrix.departureRate (isingGlauberGenerator β J h) σ =
      ∑ v : V, isingGlauberFlipRate β J h σ v := by
  rw [(isMarkovGenerator_isingGlauberGenerator β J h).departureRate_eq_neg_diag σ,
    isingGlauberGenerator_diag, neg_neg]

/-- Total departure rate of `isingGlauberGenerator β J h` is bounded above by $|V|$. -/
theorem departureRate_isingGlauberGenerator_le_card (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) :
    Matrix.departureRate (isingGlauberGenerator β J h) σ ≤ (Fintype.card V : ℝ) := by
  rw [departureRate_isingGlauberGenerator]
  exact (Finset.sum_le_sum fun v _ ↦ isingGlauberFlipRate_le_one β J h σ v).trans_eq (by simp)

/-- On any nonempty vertex set $V$, the total departure rate is strictly less than $|V|$. -/
theorem departureRate_isingGlauberGenerator_lt_card [Nonempty V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (σ : V → Bool) :
    Matrix.departureRate (isingGlauberGenerator β J h) σ < (Fintype.card V : ℝ) := by
  rw [departureRate_isingGlauberGenerator]
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦
    isingGlauberFlipRate_lt_one β J h σ v).trans_eq (by simp)

/-- For every $\Lambda > 0$ with $|V| \le \Lambda$, the departure rate is strictly less than
$\Lambda$ (including when $V$ is empty). -/
theorem departureRate_isingGlauberGenerator_lt (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) {Λ : ℝ}
    (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (σ : V → Bool) :
    Matrix.departureRate (isingGlauberGenerator β J h) σ < Λ := by
  by_cases hV : Nonempty V
  · exact (departureRate_isingGlauberGenerator_lt_card β J h σ).trans_le hcard
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    rw [departureRate_isingGlauberGenerator, Finset.univ_eq_empty, Finset.sum_empty]
    exact hΛ

/-- Maximum departure rate of `isingGlauberGenerator β J h` is at most $|V|$. -/
theorem maxDepartureRate_isingGlauberGenerator_le_card (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    Matrix.maxDepartureRate (isingGlauberGenerator β J h) ≤ (Fintype.card V : ℝ) :=
  (Matrix.maxDepartureRate_le_iff _ _).mpr (departureRate_isingGlauberGenerator_le_card β J h)

/-- On any nonempty vertex set $V$, `maxDepartureRate (isingGlauberGenerator β J h) < |V|`. -/
theorem maxDepartureRate_isingGlauberGenerator_lt_card [Nonempty V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) :
    Matrix.maxDepartureRate (isingGlauberGenerator β J h) < (Fintype.card V : ℝ) := by
  obtain ⟨σ, hσ⟩ := Matrix.exists_departureRate_eq_maxDepartureRate (isingGlauberGenerator β J h)
  rw [← hσ]; exact departureRate_isingGlauberGenerator_lt_card β J h σ

end GeneratorProperties

/-! ### 4. Uniformized chain, Hamming-distance positivity, and primitivity -/

section UniformizedPrimitivity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every $\Lambda > 0$ with $|V| \le \Lambda$, the uniformized Glauber chain
$P_\Lambda = I + \Lambda^{-1} Q_{\beta, J, h}$ is row-stochastic. -/
theorem isStochasticMatrix_uniformizedChain_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) :
    IsStochasticMatrix (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_isingGlauberGenerator β J h) hΛ
    fun σ ↦ (departureRate_isingGlauberGenerator_le_card β J h σ).trans hcard

/-- For every $\Lambda \ne 0$, the uniformized Glauber chain is reversible with respect to
`isingGibbsVec β J h`. -/
theorem isReversibleMeasure_uniformizedChain_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    IsReversibleMeasure (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ)
      (isingGibbsVec β J h) :=
  (Matrix.detailedBalance_uniformizedChain_iff (isingGlauberGenerator β J h) hΛ
    (isingGibbsVec β J h)).mpr (isReversibleMeasure_isingGlauberGenerator β J h)

/-- For every $\Lambda \ne 0$, `isingGibbsVec β J h` is stationary for the uniformized chain. -/
theorem isStationaryMeasure_uniformizedChain_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    IsStationaryMeasure (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ)
      (isingGibbsVec β J h) :=
  (Matrix.isStationaryMeasure_uniformizedChain_iff (isingGlauberGenerator β J h) hΛ
    (isingGibbsVec β J h)).mpr (vecMul_isingGlauberGenerator_eq_zero β J h)

/-- Every diagonal entry of `uniformizedChain (isingGlauberGenerator β J h) Λ` is strictly positive
whenever $\Lambda > 0$ and $|V| \le \Lambda$ (for both empty and nonempty $V$). -/
theorem uniformizedChain_isingGlauberGenerator_diag_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (σ : V → Bool) :
    0 < Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ σ σ := by
  rw [Matrix.uniformizedChain_diag,
    (isMarkovGenerator_isingGlauberGenerator β J h).diag_eq_neg_departureRate σ]
  have hlt : Matrix.departureRate (isingGlauberGenerator β J h) σ / Λ < 1 :=
    (div_lt_one hΛ).mpr (departureRate_isingGlauberGenerator_lt β J h hΛ hcard σ)
  linarith [show Λ⁻¹ * -Matrix.departureRate (isingGlauberGenerator β J h) σ =
    -(Matrix.departureRate (isingGlauberGenerator β J h) σ / Λ) by ring]

/-- Every single-site flip entry of `uniformizedChain (isingGlauberGenerator β J h) Λ` is strictly
positive for $\Lambda > 0$. -/
theorem uniformizedChain_isingGlauberGenerator_flip_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (σ : V → Bool) (v : V) :
    0 < Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ σ (isingFlipSite σ v) := by
  rw [Matrix.uniformizedChain_of_ne _ _ (isingFlipSite_ne_self σ v).symm,
    isingGlauberGenerator_flip]
  exact mul_pos (inv_pos.mpr hΛ) (isingGlauberFlipRate_pos β J h σ v)

/-- Entries of `uniformizedChain (isingGlauberGenerator β J h) Λ` vanish at Hamming distance
$\ge 2$. -/
theorem uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (Λ : ℝ) {σ τ : V → Bool} (hd : 2 ≤ hammingDist σ τ) :
    Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ σ τ = 0 := by
  have hne : σ ≠ τ := fun hst ↦ by subst hst; simp at hd
  rw [Matrix.uniformizedChain_of_ne _ _ hne,
    isingGlauberGenerator_eq_zero_of_two_le_hammingDist β J h hd, mul_zero]

/-- **Lower sharpness**: in fewer than `hammingDist σ τ` uniformized steps, the transition entry
from $\sigma$ to $\tau$ is identically zero. -/
theorem pow_uniformizedChain_isingGlauberGenerator_eq_zero_of_lt_hammingDist (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (Λ : ℝ) :
    ∀ n : ℕ, ∀ {σ τ : V → Bool}, n < hammingDist σ τ →
      (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ n) σ τ = 0 := by
  intro n; induction n with
  | zero =>
    intro σ τ hd; rw [pow_zero, Matrix.one_apply_ne (fun hst ↦ by subst hst; simp at hd)]
  | succ n ih =>
    intro σ τ hd; rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    by_cases hstep : 2 ≤ hammingDist σ η
    · rw [uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist β J h Λ hstep,
        zero_mul]
    · have htri := hammingDist_triangle σ η τ
      rw [ih (by omega), mul_zero]

/-- **Upper reachability**: for $\Lambda > 0$ with $|V| \le \Lambda$, every pair $(\sigma, \tau)$
with `hammingDist σ τ ≤ n` has strictly positive $n$-step transition probability. -/
theorem pow_uniformizedChain_isingGlauberGenerator_pos_of_hammingDist_le (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) :
    ∀ n : ℕ, ∀ {σ τ : V → Bool}, hammingDist σ τ ≤ n →
      0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ n) σ τ := by
  set P := Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ
  have hQ := isMarkovGenerator_isingGlauberGenerator β J h
  have hbound : ∀ σ, Matrix.departureRate (isingGlauberGenerator β J h) σ ≤ Λ := fun σ ↦
    (departureRate_isingGlauberGenerator_le_card β J h σ).trans hcard
  intro n; induction n with
  | zero => intro σ τ hd; rw [eq_of_hammingDist_eq_zero (Nat.le_zero.mp hd)]; simp
  | succ n ih =>
    intro σ τ hd; rw [pow_succ', Matrix.mul_apply]
    have hnnP := (isStochasticMatrix_uniformizedChain_isingGlauberGenerator β J h hΛ hcard).nonneg
    have hnnPn := (Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).nonneg
    refine (Finset.sum_pos_iff_of_nonneg fun η _ ↦ mul_nonneg (hnnP σ η) (hnnPn η τ)).mpr ?_
    by_cases hst : σ = τ
    · subst hst
      exact ⟨σ, Finset.mem_univ σ,
        mul_pos (uniformizedChain_isingGlauberGenerator_diag_pos β J h hΛ hcard σ) (ih (by simp))⟩
    · obtain ⟨v, hv⟩ : ∃ v : V, σ v ≠ τ v := by
        by_contra hall; push Not at hall; exact hst (funext hall)
      have hdec : hammingDist (isingFlipSite σ v) τ ≤ n := by
        have := hammingDist_isingFlipSite_add_one hv; omega
      exact ⟨isingFlipSite σ v, Finset.mem_univ _,
        mul_pos (uniformizedChain_isingGlauberGenerator_flip_pos β J h hΛ σ v) (ih hdec)⟩

/-- **Exact positivity characterization**: for $\Lambda > 0$ with $|V| \le \Lambda$,
$(P_\Lambda^n)_{\sigma, \tau} > 0 \iff \mathrm{d}_H(\sigma, \tau) \le n$. -/
theorem pow_uniformizedChain_isingGlauberGenerator_pos_iff (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (n : ℕ) (σ τ : V → Bool) :
    0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ n) σ τ ↔
      hammingDist σ τ ≤ n := by
  refine ⟨fun hpos ↦ ?_, pow_uniformizedChain_isingGlauberGenerator_pos_of_hammingDist_le β J h
    hΛ hcard n⟩
  by_contra hlt; push Not at hlt
  linarith [pow_uniformizedChain_isingGlauberGenerator_eq_zero_of_lt_hammingDist β J h Λ n hlt]

/-- **Sharp primitivity exponent**: $(P_\Lambda^n)_{\sigma, \tau} > 0$ for all $\sigma, \tau$
if and only if $|V| \le n$. -/
theorem forall_pow_uniformizedChain_isingGlauberGenerator_pos_iff (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (n : ℕ) :
    (∀ σ τ : V → Bool, 0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ n) σ τ) ↔
      Fintype.card V ≤ n := by
  simp_rw [pow_uniformizedChain_isingGlauberGenerator_pos_iff β J h hΛ hcard n]
  exact ⟨fun hall ↦ by simpa using hall (fun _ ↦ false) (flipConfig (fun _ ↦ false)),
    fun hn σ τ ↦ hammingDist_le_card_fintype.trans hn⟩

/-- Every entry of $(P_\Lambda)^{|V|}$ is strictly positive for $\Lambda > 0$, $|V| \le \Lambda$. -/
theorem pow_card_uniformizedChain_isingGlauberGenerator_pos (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (σ τ : V → Bool) :
    0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ Fintype.card V) σ τ :=
  pow_uniformizedChain_isingGlauberGenerator_pos_of_hammingDist_le β J h hΛ hcard
    (Fintype.card V) hammingDist_le_card_fintype

/-- Every entry of $(P_\Lambda)^{|V| + 1}$ is strictly positive for $\Lambda > 0$,
$|V| \le \Lambda$ (strictly positive exponent even when $V$ is empty). -/
theorem pow_card_add_one_uniformizedChain_isingGlauberGenerator_pos (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) (σ τ : V → Bool) :
    0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ ^ (Fintype.card V + 1)) σ τ :=
  pow_uniformizedChain_isingGlauberGenerator_pos_of_hammingDist_le β J h hΛ hcard
    (Fintype.card V + 1) (hammingDist_le_card_fintype.trans (Nat.le_succ _))

/-- **Unconditional primitivity of the uniformized Glauber chain**: for ALL $\beta \in \mathbb{R}$,
arbitrary couplings $J : V \times V \to \mathbb{R}$ (no symmetry or ferromagnetism needed),
arbitrary external field $h : V \to \mathbb{R}$, and every clock rate $\Lambda > 0$ with
$|V| \le \Lambda$, the uniformized discrete-time Glauber chain is primitive. -/
theorem isPrimitive_uniformizedChain_isingGlauberGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) :
    (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ).IsPrimitive :=
  ⟨(isStochasticMatrix_uniformizedChain_isingGlauberGenerator β J h hΛ hcard).nonneg,
    Fintype.card V + 1, Nat.succ_pos _,
    pow_card_add_one_uniformizedChain_isingGlauberGenerator_pos β J h hΛ hcard⟩

/-- The uniformized heat-bath Glauber chain has a strictly positive absolute spectral gap whenever
$\Lambda > 0$ and $|V| \le \Lambda$. -/
theorem absSpectralGap_uniformizedChain_isingGlauberGenerator_pos (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hcard : (Fintype.card V : ℝ) ≤ Λ) :
    0 < (Matrix.uniformizedChain (isingGlauberGenerator β J h) Λ).absSpectralGap :=
  Matrix.absSpectralGap_pos_of_isPrimitive
    (isStochasticMatrix_uniformizedChain_isingGlauberGenerator β J h hΛ hcard)
    (isPrimitive_uniformizedChain_isingGlauberGenerator β J h hΛ hcard)

end UniformizedPrimitivity

/-! ### 5. Zero-coupling evaluation and concrete non-vacuity / sharpness witnesses -/

section ConcreteWitnesses

/-- At zero coupling $J = 0$ and zero field $h = 0$, the Ising Hamiltonian vanishes identically. -/
@[simp, grind =] theorem isingHamiltonian_zero {V : Type*} [Fintype V] (ω : V → Bool) :
    isingHamiltonian (0 : Matrix V V ℝ) 0 ω = 0 := by simp [isingHamiltonian_def]

/-- At $J = 0$ and $h = 0$, every Boltzmann weight equals $1$. -/
@[simp, grind =] theorem isingBoltzmannWeight_zero {V : Type*} [Fintype V] (β : ℝ)
    (ω : V → Bool) : isingBoltzmannWeight β (0 : Matrix V V ℝ) 0 ω = 1 := by
  simp [isingBoltzmannWeight_def]

/-- At $J = 0$ and $h = 0$, the partition function equals $2^{|V|}$. -/
@[simp, grind =] theorem isingPartition_zero {V : Type*} [Fintype V] (β : ℝ) :
    isingPartition β (0 : Matrix V V ℝ) 0 = (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [← sum_isingBoltzmannWeight_eq_isingPartition]; simp

/-- At $J = 0$ and $h = 0$, the Gibbs vector is uniform: $\pi(\omega) = 1 / 2^{|V|}$. -/
theorem isingGibbsVec_zero {V : Type*} [Fintype V] (β : ℝ) (ω : V → Bool) :
    isingGibbsVec β (0 : Matrix V V ℝ) 0 ω = 1 / (2 : ℝ) ^ Fintype.card V := by
  rw [isingGibbsVec_def, isingBoltzmannWeight_zero, isingPartition_zero]

/-- At $J = 0$ and $h = 0$, every heat-bath single-site flip rate equals $1 / 2$. -/
theorem isingGlauberFlipRate_zero {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ) (ω : V → Bool)
    (v : V) : isingGlauberFlipRate β (0 : Matrix V V ℝ) 0 ω v = 1 / 2 := by
  rw [isingGlauberFlipRate_def, isingBoltzmannWeight_zero, isingBoltzmannWeight_zero]; norm_num

/-- At $J = 0$ and $h = 0$, the total departure rate at every configuration equals $|V| / 2$. -/
theorem departureRate_isingGlauberGenerator_zero {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ)
    (σ : V → Bool) :
    Matrix.departureRate (isingGlauberGenerator β (0 : Matrix V V ℝ) 0) σ =
      (Fintype.card V : ℝ) / 2 := by
  rw [departureRate_isingGlauberGenerator]; simp_rw [isingGlauberFlipRate_zero]
  simp [div_eq_mul_inv]

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`): `isingGibbsVec` equals $1/2$. -/
theorem isingGibbsVec_zero_fin_one (β : ℝ) (ω : Fin 1 → Bool) :
    isingGibbsVec β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ω = 1 / 2 := by
  rw [isingGibbsVec_zero]; norm_num

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`): flip rate equals $1/2$. -/
theorem isingGlauberFlipRate_zero_fin_one (β : ℝ) (ω : Fin 1 → Bool) (v : Fin 1) :
    isingGlauberFlipRate β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ω v = 1 / 2 :=
  isingGlauberFlipRate_zero β ω v

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`): generator diagonal entry equals $-1/2$. -/
theorem isingGlauberGenerator_zero_fin_one_diag (β : ℝ) (σ : Fin 1 → Bool) :
    isingGlauberGenerator β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 σ σ = -(1 / 2) := by
  rw [isingGlauberGenerator_diag]; simp [isingGlauberFlipRate_zero]

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`): generator flip entry equals $1/2$. -/
theorem isingGlauberGenerator_zero_fin_one_flip (β : ℝ) (σ : Fin 1 → Bool) :
    isingGlauberGenerator β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 σ (isingFlipSite σ 0) = 1 / 2 := by
  rw [isingGlauberGenerator_flip, isingGlauberFlipRate_zero]

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`): departure rate equals $1/2 < 1$. -/
theorem departureRate_isingGlauberGenerator_zero_fin_one (β : ℝ) (σ : Fin 1 → Bool) :
    Matrix.departureRate (isingGlauberGenerator β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) σ = 1 / 2 := by
  rw [departureRate_isingGlauberGenerator_zero]; norm_num

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`, `Λ = 1`): every entry of the uniformized
chain equals $1 / 2$. -/
theorem uniformizedChain_isingGlauberGenerator_zero_fin_one_eq_half (β : ℝ) (σ τ : Fin 1 → Bool) :
    Matrix.uniformizedChain (isingGlauberGenerator β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) 1 σ τ =
      1 / 2 := by
  by_cases hst : σ = τ
  · subst hst
    rw [Matrix.uniformizedChain_diag, isingGlauberGenerator_zero_fin_one_diag]; norm_num
  · have hflip : τ = isingFlipSite σ 0 := by
      ext i; fin_cases i
      have hne : σ 0 ≠ τ 0 := fun h0 ↦ hst (funext fun j ↦ by fin_cases j; exact h0)
      have h0 : τ 0 = !σ 0 := by cases h1 : σ 0 <;> cases h2 : τ 0 <;> simp_all
      simpa using h0.trans (isingFlipSite_same σ 0).symm
    subst hflip
    rw [Matrix.uniformizedChain_of_ne _ _ hst, isingGlauberGenerator_zero_fin_one_flip]; norm_num

/-- Concrete witness on `V = Fin 1` (`J = 0, h = 0`, `Λ = 1`): the uniformized chain is already
strictly positive after $1$ step. -/
theorem uniformizedChain_isingGlauberGenerator_zero_fin_one_pos (β : ℝ) (σ τ : Fin 1 → Bool) :
    0 < Matrix.uniformizedChain
      (isingGlauberGenerator β (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) 1 σ τ := by
  rw [uniformizedChain_isingGlauberGenerator_zero_fin_one_eq_half]; norm_num

/-- Concrete witness on `V = Fin 2` (`J = 0, h = 0`): `isingGibbsVec` equals $1 / 4$. -/
theorem isingGibbsVec_zero_fin_two (β : ℝ) (ω : Fin 2 → Bool) :
    isingGibbsVec β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 ω = 1 / 4 := by
  rw [isingGibbsVec_zero]; norm_num

/-- Concrete witness on `V = Fin 2` (`J = 0, h = 0`): total departure rate equals $1 < 2$. -/
theorem departureRate_isingGlauberGenerator_zero_fin_two (β : ℝ) (σ : Fin 2 → Bool) :
    Matrix.departureRate (isingGlauberGenerator β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0) σ = 1 := by
  rw [departureRate_isingGlauberGenerator_zero]; norm_num

/-- Concrete sharpness witness on `V = Fin 2` (`J = 0, h = 0`, `Λ = 2`): the single-step
uniformized transition from $\sigma$ to its opposite configuration `flipConfig σ` is $0$. -/
theorem uniformizedChain_isingGlauberGenerator_zero_fin_two_flipConfig_eq_zero (β : ℝ)
    (σ : Fin 2 → Bool) :
    Matrix.uniformizedChain (isingGlauberGenerator β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0) 2
      σ (flipConfig σ) = 0 :=
  uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist β 0 0 2 (by simp)

/-- On `V = Fin 2` with `J = 0, h = 0, Λ = 2`, the $1$-step power of the uniformized chain is NOT
strictly positive (exponent $\ge 2$ is genuinely needed). -/
theorem not_pos_step_one_uniformizedChain_isingGlauberGenerator_fin_two (β : ℝ)
    (σ : Fin 2 → Bool) :
    ¬ 0 < (Matrix.uniformizedChain (isingGlauberGenerator β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      2 ^ 1) σ (flipConfig σ) := by
  rw [pow_one, uniformizedChain_isingGlauberGenerator_zero_fin_two_flipConfig_eq_zero]
  exact lt_irrefl 0

/-- On `V = Fin 2` with `J = 0, h = 0, Λ = 2`, the $2$-step power of the uniformized chain IS
strictly positive everywhere. -/
theorem pow_two_uniformizedChain_isingGlauberGenerator_zero_fin_two_pos (β : ℝ)
    (σ τ : Fin 2 → Bool) :
    0 < (Matrix.uniformizedChain (isingGlauberGenerator β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      2 ^ 2) σ τ :=
  pow_card_uniformizedChain_isingGlauberGenerator_pos β 0 0 (by norm_num) (by norm_num) σ τ

/-- Non-vacuity witness on the nontrivial vertex type `V = Fin 2`: the uniformized Glauber chain
at `Λ = 2` is primitive. -/
theorem isPrimitive_uniformizedChain_isingGlauberGenerator_fin_two (β : ℝ) :
    (Matrix.uniformizedChain
      (isingGlauberGenerator β (0 : Matrix (Fin 2) (Fin 2) ℝ) 0) 2).IsPrimitive :=
  isPrimitive_uniformizedChain_isingGlauberGenerator β 0 0 (by norm_num) (by norm_num)

end ConcreteWitnesses

end ProbabilityTheory
