module

public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Soft Covering and Entropy-Continuity Leakage Bounds

This module develops finite-alphabet state-dependent conditional soft covering (channel
resolvability) in total-variation distance (`InformationTheory.pmfTVDist`), Chebyshev upper-tail
control for the conditional information-density threshold event, and unconditional
Fannes–Audenaert entropy-continuity leakage bounds for bin-averaged wiretap channel ensembles, all
proved under standard Lean axioms.

Given a state law $p_S$ on $S$, a conditional input kernel $p_{U \mid S} : S \to \mathrm{PMF}\,U$,
and a state-dependent discrete channel $V : U \times S \to \mathrm{PMF}\,Z$, conditioning on a
state sequence $s^n \in S^n$ yields a product target output distribution
$Q_{Z^n \mid S^n}(\cdot \mid s^n)$ and an empirical codebook output distribution induced by $L$
independent random codewords drawn from $p_{U \mid S}^n(\cdot \mid s^n)$. Splitting the channel
likelihood along a threshold $\exp(n\gamma)$ and applying a finite-sum second-moment bound yields
an explicit total-variation covering bound whose tail probability vanishes whenever $\gamma$
exceeds the conditional mutual information $I(U; Z \mid S)$ (in nats). Combining the
Fannes–Audenaert continuity inequality with convexity of total-variation distance yields a
per-letter leakage bound for bin-averaged codebook outputs.

## Main definitions

- `PaperLib.InformationTheory.condChannelOutputPMF`: single-letter state-dependent output law
  $z \mapsto \sum_u p_{U \mid S}(u \mid s) V(z \mid u, s)$.
- `PaperLib.InformationTheory.condTargetOutputPMF`: $n$-letter conditional product target output
  law $Q_{Z^n \mid S^n}(\cdot \mid s^n)$.
- `PaperLib.InformationTheory.condSoftCoveringOutputPMF`: uniform-codebook induced output law on
  $Z^n$ given state sequence $s^n$ and codebook $c : \mathrm{Fin}\,L \to \mathrm{Fin}\,n \to U$.
- `PaperLib.InformationTheory.condJointSinglePMF`, `PaperLib.InformationTheory.condJointBlockPMF`:
  single-letter and $n$-letter joint distributions on $S \times U \times Z$ and
  $S^n \times U^n \times Z^n$.
- `PaperLib.InformationTheory.condSoftCoveringThresholdSet`: upper likelihood-ratio threshold
  event $\{w \mid e^{n\gamma} Q_{Z^n \mid S^n}(z^n \mid s^n) < V^n(z^n \mid u^n, s^n)\}$.
- `PaperLib.InformationTheory.condChannelInfoDensity`,
  `PaperLib.InformationTheory.condChannelInfoMean`,
  `PaperLib.InformationTheory.condChannelInfoVariance`: single-letter conditional information
  density $\log(V(z \mid u, s) / Q(z \mid s))$, its expectation $I(U; Z \mid S)$ in nats, and its
  variance.

## Main results

- `PaperLib.InformationTheory.expected_condSoftCovering_tvDist_le`: finite-blocklength expected
  total-variation soft-covering bound conditioned on the state sequence.
- `PaperLib.InformationTheory.chebyshev_condSoftCoveringThresholdSet_le`: Chebyshev upper-tail
  bound on the threshold event for $\gamma > I(U; Z \mid S)$.
- `PaperLib.InformationTheory.abs_pmfShannonEntropyReal_sub_div_le`: unconditional per-letter
  entropy-continuity bound in total-variation distance via Fannes–Audenaert.
- `PaperLib.InformationTheory.pmfTVDist_uniformBind_le`: convexity of total-variation distance
  under uniform mixtures of distributions.
- `PaperLib.InformationTheory.condSoftCovering_mutualInfo_div_le`: per-letter bin-averaged leakage
  bound from total-variation resolvability.

## References

- P. Cuff, *"Distributed Channel Synthesis"*, *IEEE Trans. Inf. Theory* 59(11), 7071–7096, 2013,
  DOI: 10.1109/TIT.2013.2276775.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  ISBN: 978-0-471-24195-9.
- Y. Liang and H. V. Poor, *"Multiple-Access Channels With Confidential Messages"*,
  *IEEE Trans. Inf. Theory* 54(3), 976–1002, 2008, DOI: 10.1109/TIT.2007.915706.
-/

public section

noncomputable section

namespace PaperLib.InformationTheory

open scoped BigOperators ENNReal NNReal
open _root_.InformationTheory

/-! ### Conditional soft-covering distributions and threshold event -/

section Definitions

variable {S U Z : Type*}

/-- Single-letter output distribution $Q_{Z \mid S}(\cdot \mid s)$ obtained by pushing the
conditional input distribution `pU s` through the state-dependent channel `u ↦ V (u, s)`. -/
def condChannelOutputPMF (pU : S → PMF U) (V : U × S → PMF Z) (s : S) : PMF Z :=
  (pU s).bind fun u ↦ V (u, s)

/-- Under a Dirac conditional input `fun _ ↦ PMF.pure u`, `condChannelOutputPMF` reduces to
`V (u, s)`. -/
@[simp]
theorem condChannelOutputPMF_pure (u : U) (V : U × S → PMF Z) (s : S) :
    condChannelOutputPMF (fun _ ↦ PMF.pure u) V s = V (u, s) := by
  rw [condChannelOutputPMF, PMF.pure_bind]

/-- Real-valued finite-sum evaluation of `condChannelOutputPMF`. -/
theorem toReal_condChannelOutputPMF [Fintype U] (pU : S → PMF U) (V : U × S → PMF Z) (s : S)
    (z : Z) :
    (condChannelOutputPMF pU V s z).toReal = ∑ u : U, (pU s u).toReal * (V (u, s) z).toReal := by
  rw [condChannelOutputPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦
      ENNReal.mul_ne_top ((pU s).apply_ne_top u) ((V (u, s)).apply_ne_top z)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Pushforward of `condChannelOutputPMF` under a map `f : Z → W`. -/
theorem map_condChannelOutputPMF {W : Type*} (pU : S → PMF U) (V : U × S → PMF Z) (s : S)
    (f : Z → W) :
    (condChannelOutputPMF pU V s).map f = (pU s).bind fun u ↦ (V (u, s)).map f :=
  PMF.map_bind _ _ _

/-- $n$-letter conditional product target output distribution
$Q_{Z^n \mid S^n}(\cdot \mid s^n) = \bigotimes_{i=1}^n Q_{Z \mid S}(\cdot \mid s_i)$. -/
def condTargetOutputPMF (n : ℕ) (pU : S → PMF U) (V : U × S → PMF Z) (s : Fin n → S) :
    PMF (Fin n → Z) :=
  PMF.pi fun i ↦ condChannelOutputPMF pU V (s i)

/-- Product evaluation of `condTargetOutputPMF` in `ℝ≥0∞`. -/
@[simp]
theorem condTargetOutputPMF_apply (n : ℕ) (pU : S → PMF U) (V : U × S → PMF Z)
    (s : Fin n → S) (z : Fin n → Z) :
    condTargetOutputPMF n pU V s z = ∏ i : Fin n, condChannelOutputPMF pU V (s i) (z i) := by
  rw [condTargetOutputPMF, PMF.pi_apply]

/-- Product formula for the real-valued mass of `condTargetOutputPMF`. -/
theorem toReal_condTargetOutputPMF (n : ℕ) (pU : S → PMF U) (V : U × S → PMF Z)
    (s : Fin n → S) (z : Fin n → Z) :
    (condTargetOutputPMF n pU V s z).toReal =
      ∏ i : Fin n, (condChannelOutputPMF pU V (s i) (z i)).toReal := by
  rw [condTargetOutputPMF_apply, ENNReal.toReal_prod]

/-- Marginal-sum expansion of `condTargetOutputPMF` over $n$-letter input sequences `Fin n → U`. -/
theorem toReal_condTargetOutputPMF_eq_sum [Fintype U] (n : ℕ) (pU : S → PMF U)
    (V : U × S → PMF Z) (s : Fin n → S) (z : Fin n → Z) :
    (condTargetOutputPMF n pU V s z).toReal =
      ∑ u : Fin n → U,
        (PMF.pi (fun i ↦ pU (s i)) u).toReal * (PMF.pi (fun i ↦ V (u i, s i)) z).toReal := by
  rw [toReal_condTargetOutputPMF]
  simp_rw [toReal_condChannelOutputPMF]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]

/-- Empirical output distribution on `Fin n → Z` induced by selecting a codeword uniformly at
random from `c : Fin L → Fin n → U` and transmitting it through the state-dependent memoryless
channel `V` under state sequence `s : Fin n → S`. -/
def condSoftCoveringOutputPMF (n L : ℕ) (hL : 0 < L) (V : U × S → PMF Z) (s : Fin n → S)
    (c : Fin L → Fin n → U) : PMF (Fin n → Z) :=
  let _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  (PMF.uniformFintype (Fin L)).bind fun l ↦ PMF.pi fun i ↦ V (c l i, s i)

/-- Pointwise evaluation of `condSoftCoveringOutputPMF` in `ℝ≥0∞`. -/
@[simp]
theorem condSoftCoveringOutputPMF_apply (n L : ℕ) (hL : 0 < L) (V : U × S → PMF Z)
    (s : Fin n → S) (c : Fin L → Fin n → U) (z : Fin n → Z) :
    condSoftCoveringOutputPMF n L hL V s c z =
      (∑ l : Fin L, PMF.pi (fun i ↦ V (c l i, s i)) z) / (L : ℝ≥0∞) := by
  let _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [condSoftCoveringOutputPMF, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]

/-- Real-valued average-over-codewords evaluation of `condSoftCoveringOutputPMF`. -/
theorem toReal_condSoftCoveringOutputPMF (n L : ℕ) (hL : 0 < L) (V : U × S → PMF Z)
    (s : Fin n → S) (c : Fin L → Fin n → U) (z : Fin n → Z) :
    (condSoftCoveringOutputPMF n L hL V s c z).toReal =
      (∑ l : Fin L, (PMF.pi (fun i ↦ V (c l i, s i)) z).toReal) / (L : ℝ) := by
  rw [condSoftCoveringOutputPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun l _ ↦ (PMF.pi (fun i ↦ V (c l i, s i))).apply_ne_top z]

/-- Single-letter joint distribution $p_S(s) p_{U \mid S}(u \mid s) V(z \mid u, s)$ on
`S × U × Z`. -/
def condJointSinglePMF (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z) : PMF (S × U × Z) :=
  pS.bind fun s ↦ (pU s).bind fun u ↦ (V (u, s)).map fun z ↦ (s, u, z)

/-- Pointwise mass formula for `condJointSinglePMF` in `ℝ≥0∞`. -/
@[simp]
theorem condJointSinglePMF_apply (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z)
    (w : S × U × Z) :
    condJointSinglePMF pS pU V w = pS w.1 * pU w.1 w.2.1 * V (w.2.1, w.1) w.2.2 := by
  classical
  rcases w with ⟨s, u, z⟩
  rw [condJointSinglePMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [hz'.symm]
    · intro u' hu'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hu'.symm], mul_zero]
  · intro s' hs'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hs'.symm], mul_zero], mul_zero]

/-- Real-valued pointwise mass formula for `condJointSinglePMF`. -/
theorem toReal_condJointSinglePMF (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z)
    (w : S × U × Z) :
    (condJointSinglePMF pS pU V w).toReal =
      (pS w.1).toReal * (pU w.1 w.2.1).toReal * (V (w.2.1, w.1) w.2.2).toReal := by
  rw [condJointSinglePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- $n$-letter joint distribution on `(Fin n → S) × (Fin n → U) × (Fin n → Z)` generated by an
i.i.d. state sequence `pS`, conditional input kernel `pU`, and memoryless channel `V`. -/
def condJointBlockPMF (n : ℕ) (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z) :
    PMF ((Fin n → S) × (Fin n → U) × (Fin n → Z)) :=
  (PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
    (PMF.pi fun i ↦ pU (s i)).bind fun u ↦
      (PMF.pi fun i ↦ V (u i, s i)).map fun z ↦ (s, u, z)

/-- Pointwise mass formula for `condJointBlockPMF` in `ℝ≥0∞`. -/
@[simp]
theorem condJointBlockPMF_apply (n : ℕ) (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z)
    (w : (Fin n → S) × (Fin n → U) × (Fin n → Z)) :
    condJointBlockPMF n pS pU V w =
      PMF.pi (fun _ : Fin n ↦ pS) w.1 * PMF.pi (fun i ↦ pU (w.1 i)) w.2.1 *
        PMF.pi (fun i ↦ V (w.2.1 i, w.1 i)) w.2.2 := by
  classical
  rcases w with ⟨s, u, z⟩
  rw [condJointBlockPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [hz'.symm]
    · intro u' hu'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hu'.symm], mul_zero]
  · intro s' hs'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hs'.symm], mul_zero], mul_zero]

/-- Real-valued pointwise mass formula for `condJointBlockPMF`. -/
theorem toReal_condJointBlockPMF (n : ℕ) (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z)
    (w : (Fin n → S) × (Fin n → U) × (Fin n → Z)) :
    (condJointBlockPMF n pS pU V w).toReal =
      (PMF.pi (fun _ : Fin n ↦ pS) w.1).toReal * (PMF.pi (fun i ↦ pU (w.1 i)) w.2.1).toReal *
        (PMF.pi (fun i ↦ V (w.2.1 i, w.1 i)) w.2.2).toReal := by
  rw [condJointBlockPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Upper likelihood-ratio threshold event at rate `γ` (in nats per channel use) for conditional
soft covering. -/
def condSoftCoveringThresholdSet (n : ℕ) (pU : S → PMF U) (V : U × S → PMF Z) (γ : ℝ) :
    Set ((Fin n → S) × (Fin n → U) × (Fin n → Z)) :=
  {w | Real.exp ((n : ℝ) * γ) * (condTargetOutputPMF n pU V w.1 w.2.2).toReal <
    (PMF.pi (fun i ↦ V (w.2.1 i, w.1 i)) w.2.2).toReal}

/-- Membership characterization for `condSoftCoveringThresholdSet`. -/
theorem mem_condSoftCoveringThresholdSet_iff (n : ℕ) (pU : S → PMF U) (V : U × S → PMF Z)
    (γ : ℝ) (w : (Fin n → S) × (Fin n → U) × (Fin n → Z)) :
    w ∈ condSoftCoveringThresholdSet n pU V γ ↔
      Real.exp ((n : ℝ) * γ) * (condTargetOutputPMF n pU V w.1 w.2.2).toReal <
        (PMF.pi (fun i ↦ V (w.2.1 i, w.1 i)) w.2.2).toReal := Iff.rfl

end Definitions

/-! ### Second-moment conditional soft-covering bound -/

section SecondMomentBound

private lemma piSplit_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ k, PMF (α k)) (i : ι) (a : α i) (rest : ∀ k : {k : ι // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, rest) i = a by simp [eqv]]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal
  simp [eqv, k.2]

private lemma sum_pi_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (μ : ∀ k, PMF (α k)) (i : ι) (g : α i → ℝ) :
    (∑ w : ∀ k, α k, (PMF.pi μ w).toReal * g (w i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a r ↦ by rw [show eqv (a, r) i = a by simp [eqv], piSplit_toReal μ i a r]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (μ : ∀ k, PMF (α k)) {i j : ι} (hne : j ≠ i) (G : α i → α j → ℝ) :
    (∑ w : ∀ k, α k, (PMF.pi μ w).toReal * G (w i) (w j)) =
      ∑ a : α i, ∑ b : α j, (μ i a).toReal * (μ j b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i α).symm
  let j₀ : {k : ι // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ i a).toReal *
          ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) :=
    fun a r ↦ by
      rw [show eqv1 (a, r) i = a by simp [eqv1],
        show eqv1 (a, r) j = r j₀ by simp [eqv1, j₀, hne], piSplit_toReal μ i a r]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul (fun k : {k // k ≠ i} ↦ μ k.1) j₀ (fun b ↦ G a b), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_iid_centered_sq {α : Type*} [Fintype α] (μ : PMF α) (k : ℕ) (f : α → ℝ) :
    let m := ∑ a : α, (μ a).toReal * f a
    (∑ c : Fin k → α, (PMF.pi (fun _ : Fin k ↦ μ) c).toReal *
        (∑ l : Fin k, (f (c l) - m)) ^ 2) =
      (k : ℝ) * ∑ a : α, (μ a).toReal * (f a - m) ^ 2 := by
  intro m
  have hmean : ∑ a : α, (μ a).toReal * (f a - m) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul, m,
      sub_self]
  have hexp : ∀ c : Fin k → α,
      (PMF.pi (fun _ : Fin k ↦ μ) c).toReal * (∑ l : Fin k, (f (c l) - m)) ^ 2 =
        ∑ l₁ : Fin k, ∑ l₂ : Fin k,
          (PMF.pi (fun _ : Fin k ↦ μ) c).toReal * ((f (c l₁) - m) * (f (c l₂) - m)) := fun c ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ l₁ : Fin k,
      (∑ c : Fin k → α, ∑ l₂ : Fin k,
        (PMF.pi (fun _ : Fin k ↦ μ) c).toReal * ((f (c l₁) - m) * (f (c l₂) - m))) =
      ∑ a : α, (μ a).toReal * (f a - m) ^ 2 := fun l₁ ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ l₂ : Fin k,
        (∑ c : Fin k → α,
          (PMF.pi (fun _ : Fin k ↦ μ) c).toReal * ((f (c l₁) - m) * (f (c l₂) - m))) =
        if l₂ = l₁ then ∑ a : α, (μ a).toReal * (f a - m) ^ 2 else 0 := fun l₂ ↦ by
      by_cases h : l₂ = l₁
      · subst h
        simpa [← sq] using sum_pi_eval_mul (fun _ : Fin k ↦ μ) l₂ (fun a ↦ (f a - m) ^ 2)
      · simp only [h, ↓reduceIte]
        rw [sum_pi_pair_mul (fun _ : Fin k ↦ μ) h (fun a b ↦ (f a - m) * (f b - m))]
        have hrow : ∀ a : α,
            (∑ b : α, (μ a).toReal * (μ b).toReal * ((f a - m) * (f b - m))) =
              ((μ a).toReal * (f a - m)) * ∑ b : α, (μ b).toReal * (f b - m) := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hrow, hmean, mul_zero, Finset.sum_const_zero]
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pi_sampleMean_var {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) {L : ℕ}
    (hL : 0 < L) :
    let m := ∑ a : α, (μ a).toReal * f a
    (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
        ((∑ l : Fin L, f (c l)) / (L : ℝ) - m) ^ 2) =
      (1 / (L : ℝ)) * ∑ a : α, (μ a).toReal * (f a - m) ^ 2 := by
  intro m
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hrew : ∀ c : Fin L → α,
      ((∑ l : Fin L, f (c l)) / (L : ℝ) - m) ^ 2 =
        (1 / (L : ℝ) ^ 2) * (∑ l : Fin L, (f (c l) - m)) ^ 2 := fun c ↦ by
    have hlin : (∑ l : Fin L, f (c l)) / (L : ℝ) - m =
        (∑ l : Fin L, (f (c l) - m)) / (L : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ m hLne]
    rw [hlin]
    ring
  simp_rw [hrew, mul_left_comm _ (1 / (L : ℝ) ^ 2), ← Finset.mul_sum]
  rw [sum_pi_iid_centered_sq μ L f]
  dsimp only [m]
  field_simp [hLne]

private lemma sum_pi_sampleMean_abs_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} {B : ℝ}
    {L : ℕ} (hL : 0 < L) (hf0 : ∀ a, 0 ≤ f a) (hfB : ∀ a, f a ≤ B) :
    let m := ∑ a : α, (μ a).toReal * f a
    (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
        |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|) ≤
      Real.sqrt (B * m / (L : ℝ)) := by
  intro m
  have hvar_le : ∑ a : α, (μ a).toReal * (f a - m) ^ 2 ≤ B * m := by
    have hsub : ∑ a : α, (μ a).toReal * (f a - m) ^ 2 =
        (∑ a : α, (μ a).toReal * (f a) ^ 2) - m ^ 2 := by
      have hexp : ∀ a : α, (μ a).toReal * (f a - m) ^ 2 =
          (μ a).toReal * (f a) ^ 2 - 2 * m * ((μ a).toReal * f a) + (μ a).toReal * m ^ 2 :=
        fun a ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
      change (∑ a : α, (μ a).toReal * (f a) ^ 2) - 2 * m * m + m ^ 2 =
        (∑ a : α, (μ a).toReal * (f a) ^ 2) - m ^ 2
      ring
    have hsq_le : ∑ a : α, (μ a).toReal * (f a) ^ 2 ≤ B * m := by
      calc ∑ a : α, (μ a).toReal * (f a) ^ 2
          ≤ ∑ a : α, (μ a).toReal * (B * f a) := by
            refine Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hfB a) (hf0 a)
        _ = B * m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith [sq_nonneg m]
  have hcs :
      (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|) ^ 2 ≤
        (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal) *
          (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            ((∑ l : Fin L, f (c l)) / (L : ℝ) - m) ^ 2) := by
    let p : (Fin L → α) → ℝ := fun c ↦ (PMF.pi (fun _ : Fin L ↦ μ) c).toReal
    have hp : ∀ c, 0 ≤ p c := fun _ ↦ ENNReal.toReal_nonneg
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun c : Fin L → α ↦ Real.sqrt (p c))
      (g := fun c : Fin L → α ↦ Real.sqrt (p c) * |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|)
    have h1 : (∑ c : Fin L → α, Real.sqrt (p c) *
        (Real.sqrt (p c) * |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|)) =
        ∑ c : Fin L → α, p c * |(∑ l : Fin L, f (c l)) / (L : ℝ) - m| :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hp c)]
    have h2 : (∑ c : Fin L → α, Real.sqrt (p c) ^ 2) = ∑ c : Fin L → α, p c :=
      Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (hp c)
    have h3 : (∑ c : Fin L → α,
        (Real.sqrt (p c) * |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|) ^ 2) =
        ∑ c : Fin L → α, p c * ((∑ l : Fin L, f (c l)) / (L : ℝ) - m) ^ 2 :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hp c), sq_abs]
    rwa [h1, h2, h3] at hcs'
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          |(∑ l : Fin L, f (c l)) / (L : ℝ) - m|) ^ 2
      ≤ (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal) *
          (∑ c : Fin L → α, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            ((∑ l : Fin L, f (c l)) / (L : ℝ) - m) ^ 2) := hcs
    _ = (1 / (L : ℝ)) * ∑ a : α, (μ a).toReal * (f a - m) ^ 2 := by
        rw [(PMF.pi (fun _ : Fin L ↦ μ)).sum_toReal_eq_one, one_mul,
          sum_pi_sampleMean_var μ f hL]
    _ ≤ (1 / (L : ℝ)) * (B * m) :=
        mul_le_mul_of_nonneg_left hvar_le (by positivity)
    _ = B * m / (L : ℝ) := by ring

private lemma expected_condSoftCovering_pointwise_le {S U Z : Type*} [Fintype U]
    (pU : S → PMF U) (V : U × S → PMF Z) (n L : ℕ) (hL : 0 < L) (γ : ℝ)
    (s : Fin n → S) (z : Fin n → Z) :
    (∑ c : Fin L → Fin n → U,
        (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
          |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
            (condTargetOutputPMF n pU V s z).toReal|) ≤
      Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * (condTargetOutputPMF n pU V s z).toReal +
        2 * ∑ u : Fin n → U,
          (condSoftCoveringThresholdSet n pU V γ).indicator
            (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
              (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := by
  classical
  let μ : PMF (Fin n → U) := PMF.pi fun i ↦ pU (s i)
  let Q : ℝ := (condTargetOutputPMF n pU V s z).toReal
  let B : ℝ := Real.exp ((n : ℝ) * γ) * Q
  let v : (Fin n → U) → ℝ := fun u ↦ (PMF.pi (fun i ↦ V (u i, s i)) z).toReal
  let f₁ : (Fin n → U) → ℝ := fun u ↦
    if (s, u, z) ∈ condSoftCoveringThresholdSet n pU V γ then 0 else v u
  let f₂ : (Fin n → U) → ℝ := fun u ↦
    if (s, u, z) ∈ condSoftCoveringThresholdSet n pU V γ then v u else 0
  let m₁ : ℝ := ∑ u : Fin n → U, (μ u).toReal * f₁ u
  let m₂ : ℝ := ∑ u : Fin n → U, (μ u).toReal * f₂ u
  have hQ_nn : 0 ≤ Q := ENNReal.toReal_nonneg
  have hf₁_nn : ∀ u, 0 ≤ f₁ u := fun u ↦ by
    dsimp [f₁, v]; split_ifs <;> [exact le_refl 0; exact ENNReal.toReal_nonneg]
  have hf₂_nn : ∀ u, 0 ≤ f₂ u := fun u ↦ by
    dsimp [f₂, v]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_refl 0]
  have hf₁_le : ∀ u, f₁ u ≤ B := fun u ↦ by
    dsimp [f₁, v, B, Q]
    split_ifs with h
    · positivity
    · rw [mem_condSoftCoveringThresholdSet_iff] at h
      exact not_lt.mp h
  have hv_split : ∀ u, v u = f₁ u + f₂ u := fun u ↦ by
    dsimp [f₁, f₂]; split_ifs <;> ring
  have hm_sum : m₁ + m₂ = Q := by
    dsimp [m₁, m₂, Q]
    rw [← Finset.sum_add_distrib, toReal_condTargetOutputPMF_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← mul_add, ← hv_split u]
  have hm₂_nn : 0 ≤ m₂ :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf₂_nn u)
  have hm₁_le : m₁ ≤ Q := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hpt : ∀ c : Fin L → Fin n → U,
      |(condSoftCoveringOutputPMF n L hL V s c z).toReal - Q| ≤
        |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁| +
          (∑ l : Fin L, f₂ (c l)) / (L : ℝ) + m₂ := fun c ↦ by
    have hsplit : (condSoftCoveringOutputPMF n L hL V s c z).toReal - Q =
        ((∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁) +
          ((∑ l : Fin L, f₂ (c l)) / (L : ℝ) - m₂) := by
      rw [toReal_condSoftCoveringOutputPMF, ← hm_sum]
      have hsum : (∑ l : Fin L, v (c l)) =
          (∑ l : Fin L, f₁ (c l)) + ∑ l : Fin L, f₂ (c l) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ hv_split (c l)
      change (∑ l : Fin L, v (c l)) / (L : ℝ) - (m₁ + m₂) = _
      rw [hsum, add_div]
      ring
    rw [hsplit]
    have havg₂_nn : 0 ≤ (∑ l : Fin L, f₂ (c l)) / (L : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun l _ ↦ hf₂_nn (c l)) (le_of_lt hLpos)
    calc |((∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁) + ((∑ l : Fin L, f₂ (c l)) / (L : ℝ) - m₂)|
        ≤ |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁| +
            |(∑ l : Fin L, f₂ (c l)) / (L : ℝ) - m₂| := abs_add_le _ _
      _ ≤ |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁| +
            ((∑ l : Fin L, f₂ (c l)) / (L : ℝ) + m₂) := by
          gcongr
          calc |(∑ l : Fin L, f₂ (c l)) / (L : ℝ) - m₂|
              ≤ |(∑ l : Fin L, f₂ (c l)) / (L : ℝ)| + |m₂| := abs_sub _ _
            _ = (∑ l : Fin L, f₂ (c l)) / (L : ℝ) + m₂ := by
                rw [abs_of_nonneg havg₂_nn, abs_of_nonneg hm₂_nn]
      _ = |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁| +
            (∑ l : Fin L, f₂ (c l)) / (L : ℝ) + m₂ := by ring
  have hterm1 :
      (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁|) ≤
        Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q := by
    calc (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁|)
        ≤ Real.sqrt (B * m₁ / (L : ℝ)) :=
          sum_pi_sampleMean_abs_le μ hL hf₁_nn hf₁_le
      _ ≤ Real.sqrt ((Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hB_nn : 0 ≤ B := mul_nonneg (le_of_lt (Real.exp_pos _)) hQ_nn
          have hmul : B * m₁ ≤ B * Q := mul_le_mul_of_nonneg_left hm₁_le hB_nn
          have heq : B * Q / (L : ℝ) = (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q ^ 2 := by
            dsimp [B]; ring
          rw [← heq]
          exact div_le_div_of_nonneg_right hmul (le_of_lt hLpos)
      _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQ_nn]
  have hterm2 :
      (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          ((∑ l : Fin L, f₂ (c l)) / (L : ℝ))) = m₂ := by
    have hmul : ∀ c : Fin L → Fin n → U,
        (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * ((∑ l : Fin L, f₂ (c l)) / (L : ℝ)) =
          (∑ l : Fin L, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * f₂ (c l)) / (L : ℝ) := fun c ↦ by
      rw [mul_div_assoc', Finset.mul_sum]
    simp_rw [hmul, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [sum_pi_eval_mul (fun _ : Fin L ↦ μ) _ f₂]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hLne]
  have hterm3 :
      (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * m₂) = m₂ := by
    rw [← Finset.sum_mul, (PMF.pi (fun _ : Fin L ↦ μ)).sum_toReal_eq_one, one_mul]
  have hm₂_ind :
      m₂ = ∑ u : Fin n → U,
        (condSoftCoveringThresholdSet n pU V γ).indicator
          (fun w ↦ (μ w.2.1).toReal *
            (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [f₂, v]
    by_cases h : (s, u, z) ∈ condSoftCoveringThresholdSet n pU V γ
    · simp [h]
    · simp [h]
  calc (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          |(condSoftCoveringOutputPMF n L hL V s c z).toReal - Q|)
      ≤ ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
          (|(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁| +
            (∑ l : Fin L, f₂ (c l)) / (L : ℝ) + m₂) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg
    _ = (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            |(∑ l : Fin L, f₁ (c l)) / (L : ℝ) - m₁|) +
          (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal *
            ((∑ l : Fin L, f₂ (c l)) / (L : ℝ))) +
          (∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ μ) c).toReal * m₂) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q + 2 * m₂ := by
        rw [hterm2, hterm3]; linarith
    _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) * Q +
          2 * ∑ u : Fin n → U,
            (condSoftCoveringThresholdSet n pU V γ).indicator
              (fun w ↦ (μ w.2.1).toReal *
                (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := by
        rw [hm₂_ind]

/-- **Second-moment conditional soft-covering bound**: the expected total-variation distance
between the random-codebook output distribution `condSoftCoveringOutputPMF` and the conditional
target output distribution `condTargetOutputPMF`, averaged over the i.i.d. state sequence and
independent conditional codebooks, is bounded by $\frac{1}{2}\sqrt{e^{n\gamma} / L}$ plus the
joint probability of the threshold event `condSoftCoveringThresholdSet n pU V γ`. -/
theorem expected_condSoftCovering_tvDist_le {S U Z : Type*} [Fintype S] [Fintype U] [Fintype Z]
    (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z) (n L : ℕ) (hL : 0 < L) (γ : ℝ) :
    (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
      ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
        pmfTVDist (condSoftCoveringOutputPMF n L hL V s c) (condTargetOutputPMF n pU V s)) ≤
    Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) / 2 +
      ∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
        (condSoftCoveringThresholdSet n pU V γ).indicator
          (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w := by
  have hl1 :
      (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
        ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
          ∑ z : Fin n → Z, |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
            (condTargetOutputPMF n pU V s z).toReal|) ≤
      Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) +
        2 * ∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
          (condSoftCoveringThresholdSet n pU V γ).indicator
            (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w := by
    have hfixed : ∀ s : Fin n → S,
        (∑ c : Fin L → Fin n → U,
          (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
            ∑ z : Fin n → Z, |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
              (condTargetOutputPMF n pU V s z).toReal|) ≤
        Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) +
          2 * ∑ u : Fin n → U, ∑ z : Fin n → Z,
            (condSoftCoveringThresholdSet n pU V γ).indicator
              (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
                (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := fun s ↦ by
      calc (∑ c : Fin L → Fin n → U,
              (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
                ∑ z : Fin n → Z, |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
                  (condTargetOutputPMF n pU V s z).toReal|)
          = ∑ z : Fin n → Z, ∑ c : Fin L → Fin n → U,
              (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
                |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
                  (condTargetOutputPMF n pU V s z).toReal| := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ ∑ z : Fin n → Z,
              (Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) *
                  (condTargetOutputPMF n pU V s z).toReal +
                2 * ∑ u : Fin n → U,
                  (condSoftCoveringThresholdSet n pU V γ).indicator
                    (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
                      (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z)) :=
            Finset.sum_le_sum fun z _ ↦ expected_condSoftCovering_pointwise_le pU V n L hL γ s z
        _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) *
              (∑ z : Fin n → Z, (condTargetOutputPMF n pU V s z).toReal) +
            2 * ∑ z : Fin n → Z, ∑ u : Fin n → U,
              (condSoftCoveringThresholdSet n pU V γ).indicator
                (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
                  (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) +
            2 * ∑ u : Fin n → U, ∑ z : Fin n → Z,
              (condSoftCoveringThresholdSet n pU V γ).indicator
                (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
                  (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z) := by
            rw [(condTargetOutputPMF n pU V s).sum_toReal_eq_one, mul_one, Finset.sum_comm]
    calc (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
            ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
              ∑ z : Fin n → Z, |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
                (condTargetOutputPMF n pU V s z).toReal|)
        ≤ ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
            (Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) +
              2 * ∑ u : Fin n → U, ∑ z : Fin n → Z,
                (condSoftCoveringThresholdSet n pU V γ).indicator
                  (fun w ↦ (PMF.pi (fun i ↦ pU (s i)) w.2.1).toReal *
                    (PMF.pi (fun i ↦ V (w.2.1 i, s i)) w.2.2).toReal) (s, u, z)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hfixed s) ENNReal.toReal_nonneg
      _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) *
            (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal) +
          2 * ∑ s : Fin n → S, ∑ u : Fin n → U, ∑ z : Fin n → Z,
            (condSoftCoveringThresholdSet n pU V γ).indicator
              (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) (s, u, z) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (Real.sqrt _)]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases h : (s, u, z) ∈ condSoftCoveringThresholdSet n pU V γ
          · simp [Set.indicator_of_mem h, mul_assoc]
          · simp [Set.indicator_of_notMem h]
      _ = Real.sqrt (Real.exp ((n : ℝ) * γ) / (L : ℝ)) +
          2 * ∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
            (condSoftCoveringThresholdSet n pU V γ).indicator
              (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w := by
          rw [(PMF.pi (fun _ : Fin n ↦ pS)).sum_toReal_eq_one, mul_one,
            Fintype.sum_prod_type]
          congr 2
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Fintype.sum_prod_type]
  have htv_eq :
      (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
        ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
          pmfTVDist (condSoftCoveringOutputPMF n L hL V s c) (condTargetOutputPMF n pU V s)) =
      (1 / 2 : ℝ) *
        (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pS) s).toReal *
          ∑ c : Fin L → Fin n → U, (PMF.pi (fun _ : Fin L ↦ PMF.pi fun i ↦ pU (s i)) c).toReal *
            ∑ z : Fin n → Z, |(condSoftCoveringOutputPMF n L hL V s c z).toReal -
              (condTargetOutputPMF n pU V s z).toReal|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pmfTVDist_def]
    ring
  rw [htv_eq]
  linarith

end SecondMomentBound

/-! ### Chebyshev upper-tail bound for the conditional threshold event -/

section ChebyshevTail

variable {S U Z : Type*}

/-- Single-letter conditional information density
$\iota(s, u, z) = \log (V(z \mid u, s) / Q_{Z \mid S}(z \mid s))$ (in nats). -/
def condChannelInfoDensity (pU : S → PMF U) (V : U × S → PMF Z) (w : S × U × Z) : ℝ :=
  Real.log ((V (w.2.1, w.1) w.2.2).toReal / (condChannelOutputPMF pU V w.1 w.2.2).toReal)

/-- Expected single-letter conditional information density, equal to the conditional mutual
information $I(U; Z \mid S)$ in nats. -/
def condChannelInfoMean [Fintype S] [Fintype U] [Fintype Z] (pS : PMF S) (pU : S → PMF U)
    (V : U × S → PMF Z) : ℝ :=
  ∑ w : S × U × Z, (condJointSinglePMF pS pU V w).toReal * condChannelInfoDensity pU V w

/-- Variance of the single-letter conditional information density under `condJointSinglePMF`. -/
def condChannelInfoVariance [Fintype S] [Fintype U] [Fintype Z] (pS : PMF S) (pU : S → PMF U)
    (V : U × S → PMF Z) : ℝ :=
  ∑ w : S × U × Z,
    (condJointSinglePMF pS pU V w).toReal *
      (condChannelInfoDensity pU V w - condChannelInfoMean pS pU V) ^ 2

/-- Nonnegativity of `condChannelInfoVariance`. -/
theorem condChannelInfoVariance_nonneg [Fintype S] [Fintype U] [Fintype Z] (pS : PMF S)
    (pU : S → PMF U) (V : U × S → PMF Z) :
    0 ≤ condChannelInfoVariance pS pU V :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Entropy-difference identity expressing `condChannelInfoMean` (in nats) as the state-averaged
output minus conditional Shannon entropy. -/
theorem condChannelInfoMean_eq_sum_entropy_sub [Fintype S] [Fintype U]
    [Fintype Z] (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z) :
    condChannelInfoMean pS pU V =
      ∑ s : S, (pS s).toReal *
        (pmfShannonEntropyReal (condChannelOutputPMF pU V s) -
          ∑ u : U, (pU s u).toReal * pmfShannonEntropyReal (V (u, s))) := by
  rw [condChannelInfoMean, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner :
      (∑ u : U, ∑ z : Z, (condJointSinglePMF pS pU V (s, u, z)).toReal *
        condChannelInfoDensity pU V (s, u, z)) =
      (pS s).toReal *
        ((∑ u : U, ∑ z : Z, (pU s u).toReal * (V (u, s) z).toReal *
            (-Real.log (condChannelOutputPMF pU V s z).toReal)) -
          ∑ u : U, ∑ z : Z, (pU s u).toReal * Real.negMulLog (V (u, s) z).toReal) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [toReal_condJointSinglePMF, condChannelInfoDensity]
    by_cases hp : (pU s u).toReal = 0
    · simp [hp]
    · by_cases hv : (V (u, s) z).toReal = 0
      · simp [hv, Real.negMulLog]
      · have hp_pos : 0 < (pU s u).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
        have hv_pos : 0 < (V (u, s) z).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
        have hq_pos : 0 < (condChannelOutputPMF pU V s z).toReal := by
          rw [toReal_condChannelOutputPMF]
          exact (mul_pos hp_pos hv_pos).trans_le
            (Finset.single_le_sum
              (f := fun u' ↦ (pU s u').toReal * (V (u', s) z).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ u))
        rw [Real.log_div hv_pos.ne' hq_pos.ne', Real.negMulLog_def]
        ring
  rw [hinner]
  congr 1
  have hout :
      (∑ u : U, ∑ z : Z, (pU s u).toReal * (V (u, s) z).toReal *
          (-Real.log (condChannelOutputPMF pU V s z).toReal)) =
        pmfShannonEntropyReal (condChannelOutputPMF pU V s) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, ← toReal_condChannelOutputPMF, Real.negMulLog_def]
    ring
  have hcond :
      (∑ u : U, ∑ z : Z, (pU s u).toReal * Real.negMulLog (V (u, s) z).toReal) =
        ∑ u : U, (pU s u).toReal * pmfShannonEntropyReal (V (u, s)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, pmfShannonEntropyReal_def]
  rw [hout, hcond]

/-- Nonnegativity of `condChannelInfoMean`. -/
theorem condChannelInfoMean_nonneg [Fintype S] [Fintype U] [Fintype Z] (pS : PMF S)
    (pU : S → PMF U) (V : U × S → PMF Z) :
    0 ≤ condChannelInfoMean pS pU V := by
  rw [condChannelInfoMean, Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hgibbs :
      (∑ u : U, ∑ z : Z, (pS s).toReal * (pU s u).toReal *
          ((V (u, s) z).toReal - (condChannelOutputPMF pU V s z).toReal)) ≤
      ∑ u : U, ∑ z : Z, (condJointSinglePMF pS pU V (s, u, z)).toReal *
          condChannelInfoDensity pU V (s, u, z) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
    rw [toReal_condJointSinglePMF, condChannelInfoDensity]
    by_cases hp : (pU s u).toReal = 0
    · simp [hp]
    · by_cases hv : (V (u, s) z).toReal = 0
      · rw [hv]
        have hnn : 0 ≤ (pS s).toReal * (pU s u).toReal * (condChannelOutputPMF pU V s z).toReal :=
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
        simp only [zero_sub, mul_neg, mul_zero, zero_mul]
        linarith
      · have hp_pos : 0 < (pU s u).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
        have hv_pos : 0 < (V (u, s) z).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
        have hq_pos : 0 < (condChannelOutputPMF pU V s z).toReal := by
          rw [toReal_condChannelOutputPMF]
          exact (mul_pos hp_pos hv_pos).trans_le
            (Finset.single_le_sum
              (f := fun u' ↦ (pU s u').toReal * (V (u', s) z).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ u))
        have hlog : Real.log ((condChannelOutputPMF pU V s z).toReal / (V (u, s) z).toReal) ≤
            (condChannelOutputPMF pU V s z).toReal / (V (u, s) z).toReal - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hq_pos hv_pos)
        have hinv : Real.log ((V (u, s) z).toReal / (condChannelOutputPMF pU V s z).toReal) =
            -Real.log ((condChannelOutputPMF pU V s z).toReal / (V (u, s) z).toReal) := by
          rw [← Real.log_inv, inv_div]
        have h1 : (V (u, s) z).toReal - (condChannelOutputPMF pU V s z).toReal ≤
            (V (u, s) z).toReal *
              Real.log ((V (u, s) z).toReal / (condChannelOutputPMF pU V s z).toReal) := by
          rw [hinv]
          have hmul := mul_le_mul_of_nonneg_left hlog hv_pos.le
          have hcancel : (V (u, s) z).toReal *
              ((condChannelOutputPMF pU V s z).toReal / (V (u, s) z).toReal - 1) =
              (condChannelOutputPMF pU V s z).toReal - (V (u, s) z).toReal := by
            field_simp [hv_pos.ne']
          linarith
        have hpref : 0 ≤ (pS s).toReal * (pU s u).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        calc (pS s).toReal * (pU s u).toReal *
              ((V (u, s) z).toReal - (condChannelOutputPMF pU V s z).toReal)
            ≤ (pS s).toReal * (pU s u).toReal *
                ((V (u, s) z).toReal *
                  Real.log ((V (u, s) z).toReal / (condChannelOutputPMF pU V s z).toReal)) :=
              mul_le_mul_of_nonneg_left h1 hpref
          _ = (pS s).toReal * (pU s u).toReal * (V (u, s) z).toReal *
                Real.log ((V (u, s) z).toReal / (condChannelOutputPMF pU V s z).toReal) := by ring
  have hzero :
      (∑ u : U, ∑ z : Z, (pS s).toReal * (pU s u).toReal *
          ((V (u, s) z).toReal - (condChannelOutputPMF pU V s z).toReal)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
      PMF.sum_toReal_eq_one, sub_self, mul_zero]
  linarith

private def blockTripleEquiv (n : ℕ) (S U Z : Type*) :
    ((Fin n → S) × (Fin n → U) × (Fin n → Z)) ≃ (Fin n → S × U × Z) where
  toFun w i := (w.1 i, w.2.1 i, w.2.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2.1, fun i ↦ (x i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toReal_condJointBlockPMF_eq_pi (n : ℕ) (pS : PMF S) (pU : S → PMF U)
    (V : U × S → PMF Z) (w : (Fin n → S) × (Fin n → U) × (Fin n → Z)) :
    (condJointBlockPMF n pS pU V w).toReal =
      (PMF.pi (fun _ : Fin n ↦ condJointSinglePMF pS pU V)
        (blockTripleEquiv n S U Z w)).toReal := by
  rw [toReal_condJointBlockPMF, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_condJointSinglePMF]
  rfl

/-- **Chebyshev upper-tail bound for the conditional threshold event**: whenever `γ` strictly
exceeds the conditional mutual information `condChannelInfoMean pS pU V`, the probability of
`condSoftCoveringThresholdSet n pU V γ` decays at rate $O(1 / n)$ controlled by
`condChannelInfoVariance pS pU V`. -/
theorem chebyshev_condSoftCoveringThresholdSet_le [Fintype S] [Fintype U] [Fintype Z]
    (pS : PMF S) (pU : S → PMF U) (V : U × S → PMF Z) {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ : condChannelInfoMean pS pU V < γ) :
    (∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
      (condSoftCoveringThresholdSet n pU V γ).indicator
        (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w) ≤
    condChannelInfoVariance pS pU V / ((n : ℝ) * (γ - condChannelInfoMean pS pU V) ^ 2) := by
  let μ : ℝ := condChannelInfoMean pS pU V
  let δ : ℝ := γ - μ
  have hδ_pos : 0 < δ := sub_pos.mpr hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnd_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ_pos
  let q : PMF (S × U × Z) := condJointSinglePMF pS pU V
  let e := blockTripleEquiv n S U Z
  have hpoint : ∀ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
      (condSoftCoveringThresholdSet n pU V γ).indicator
        (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w ≤
      (PMF.pi (fun _ : Fin n ↦ q) (e w)).toReal *
        ((∑ i : Fin n, (condChannelInfoDensity pU V (e w i) - μ)) ^ 2 /
          ((n : ℝ) * δ) ^ 2) := fun w ↦ by
    by_cases hw : w ∈ condSoftCoveringThresholdSet n pU V γ
    · rw [Set.indicator_of_mem hw, toReal_condJointBlockPMF_eq_pi]
      by_cases hp0 : (PMF.pi (fun _ : Fin n ↦ q) (e w)).toReal = 0
      · rw [hp0, zero_mul]
      · have hp_pos : 0 < (PMF.pi (fun _ : Fin n ↦ q) (e w)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
        have hcoord_pos : ∀ i : Fin n, 0 < (q (e w i)).toReal := fun i ↦ by
          by_contra hle
          have hzero : (q (e w i)).toReal = 0 :=
            le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
          have hprod0 : (PMF.pi (fun _ : Fin n ↦ q) (e w)).toReal = 0 := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
          exact hp0 hprod0
        have hV_pos : ∀ i : Fin n, 0 < (V (w.2.1 i, w.1 i) (w.2.2 i)).toReal := fun i ↦ by
          have hi := hcoord_pos i
          rw [show q (e w i) = condJointSinglePMF pS pU V (w.1 i, w.2.1 i, w.2.2 i) from rfl,
            toReal_condJointSinglePMF] at hi
          by_contra hle
          have hz : (V (w.2.1 i, w.1 i) (w.2.2 i)).toReal = 0 :=
            le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
          simp [hz] at hi
        have hQ_pos : ∀ i : Fin n, 0 < (condChannelOutputPMF pU V (w.1 i) (w.2.2 i)).toReal :=
          fun i ↦ by
            have hi := hcoord_pos i
            rw [show q (e w i) = condJointSinglePMF pS pU V (w.1 i, w.2.1 i, w.2.2 i) from rfl,
              toReal_condJointSinglePMF] at hi
            have hpU_pos : 0 < (pU (w.1 i) (w.2.1 i)).toReal := by
              by_contra hle
              have hz : (pU (w.1 i) (w.2.1 i)).toReal = 0 :=
                le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
              simp [hz] at hi
            rw [toReal_condChannelOutputPMF]
            exact (mul_pos hpU_pos (hV_pos i)).trans_le
              (Finset.single_le_sum
                (f := fun u ↦ (pU (w.1 i) u).toReal * (V (u, w.1 i) (w.2.2 i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (w.2.1 i)))
        have hQprod_pos : 0 < (condTargetOutputPMF n pU V w.1 w.2.2).toReal := by
          rw [toReal_condTargetOutputPMF]
          exact Finset.prod_pos fun i _ ↦ hQ_pos i
        have hthr : Real.exp ((n : ℝ) * γ) <
            ∏ i : Fin n,
              ((V (w.2.1 i, w.1 i) (w.2.2 i)).toReal /
                (condChannelOutputPMF pU V (w.1 i) (w.2.2 i)).toReal) := by
          rw [mem_condSoftCoveringThresholdSet_iff] at hw
          have hdiv := (lt_div_iff₀ hQprod_pos).mpr hw
          rw [toReal_condTargetOutputPMF, PMF.pi_apply, ENNReal.toReal_prod,
            ← Finset.prod_div_distrib] at hdiv
          exact hdiv
        have hlog : (n : ℝ) * γ < ∑ i : Fin n, condChannelInfoDensity pU V (e w i) := by
          have hlt := Real.log_lt_log (Real.exp_pos _) hthr
          rw [Real.log_exp, Real.log_prod fun i _ ↦
            ne_of_gt (div_pos (hV_pos i) (hQ_pos i))] at hlt
          exact hlt
        have hdiff : (n : ℝ) * δ < ∑ i : Fin n, (condChannelInfoDensity pU V (e w i) - μ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp [δ]
          linarith
        have hsq : ((n : ℝ) * δ) ^ 2 ≤
            (∑ i : Fin n, (condChannelInfoDensity pU V (e w i) - μ)) ^ 2 := by
          nlinarith
        have hge1 : 1 ≤
            (∑ i : Fin n, (condChannelInfoDensity pU V (e w i) - μ)) ^ 2 /
              ((n : ℝ) * δ) ^ 2 :=
          (one_le_div (sq_pos_of_pos hnd_pos)).mpr hsq
        exact le_mul_of_one_le_right (le_of_lt hp_pos) hge1
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
          (condSoftCoveringThresholdSet n pU V γ).indicator
            (fun w ↦ (condJointBlockPMF n pS pU V w).toReal) w)
      ≤ ∑ w : (Fin n → S) × (Fin n → U) × (Fin n → Z),
          (PMF.pi (fun _ : Fin n ↦ q) (e w)).toReal *
            ((∑ i : Fin n, (condChannelInfoDensity pU V (e w i) - μ)) ^ 2 /
              ((n : ℝ) * δ) ^ 2) := Finset.sum_le_sum fun w _ ↦ hpoint w
    _ = (∑ x : Fin n → S × U × Z,
          (PMF.pi (fun _ : Fin n ↦ q) x).toReal *
            (∑ i : Fin n, (condChannelInfoDensity pU V (x i) - μ)) ^ 2) /
          ((n : ℝ) * δ) ^ 2 := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        exact e.sum_comp fun x ↦
          (PMF.pi (fun _ : Fin n ↦ q) x).toReal *
            (∑ i : Fin n, (condChannelInfoDensity pU V (x i) - μ)) ^ 2
    _ = ((n : ℝ) * condChannelInfoVariance pS pU V) / ((n : ℝ) * δ) ^ 2 := by
        have hvar := sum_pi_iid_centered_sq q n (condChannelInfoDensity pU V)
        dsimp only at hvar
        change (∑ x : Fin n → S × U × Z,
            (PMF.pi (fun _ : Fin n ↦ q) x).toReal *
              (∑ i : Fin n, (condChannelInfoDensity pU V (x i) -
                ∑ a : S × U × Z, (q a).toReal * condChannelInfoDensity pU V a)) ^ 2) /
            ((n : ℝ) * δ) ^ 2 = _
        rw [hvar]
        rfl
    _ = condChannelInfoVariance pS pU V / ((n : ℝ) * (γ - condChannelInfoMean pS pU V) ^ 2) := by
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        dsimp [δ, μ]
        field_simp [hn_ne]

end ChebyshevTail

/-! ### Unconditional entropy continuity and bin-averaged leakage bound -/

section EntropyContinuityAndLeakage

variable {Z : Type*}

/-- **Unconditional per-letter entropy continuity**: for any two distributions `p, q` on
`Fin n → Z` (`n ≥ 1`), the normalized entropy difference `|H(p) - H(q)| / n` is bounded by
`log |Z| * pmfTVDist p q + log 2 / n` via the Fannes–Audenaert inequality. -/
theorem abs_pmfShannonEntropyReal_sub_div_le [Fintype Z] {n : ℕ} (hn : 1 ≤ n)
    (p q : PMF (Fin n → Z)) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| / (n : ℝ) ≤
      Real.log (Fintype.card Z) * pmfTVDist p q + Real.log 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hZ_ne : Nonempty Z := by
    obtain ⟨f, _⟩ := p.support_nonempty
    exact ⟨f ⟨0, hn⟩⟩
  have hcardZ_pos : 0 < Fintype.card Z := Fintype.card_pos
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd_nn : 0 ≤ pmfTVDist p q := pmfTVDist_nonneg p q
  by_cases hcard : Fintype.card Z ≤ 1
  · have hsubZ : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hsub : Subsingleton (Fin n → Z) := inferInstance
    obtain ⟨f₀, _⟩ := p.support_nonempty
    have hpq : p = q := PMF.ext fun f ↦ by
      rw [Subsingleton.elim f f₀]
      have hp1 : ∑ g : Fin n → Z, (p g).toReal = 1 := PMF.sum_toReal_eq_one p
      have hq1 : ∑ g : Fin n → Z, (q g).toReal = 1 := PMF.sum_toReal_eq_one q
      rw [Fintype.sum_subsingleton _ f₀] at hp1 hq1
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top f₀) (q.apply_ne_top f₀)).mp
        (hp1.trans hq1.symm)
    subst hpq
    simp only [sub_self, abs_zero, zero_div, pmfTVDist_self, mul_zero, zero_add]
    exact div_nonneg hlog2_nn hn_pos.le
  · push Not at hcard
    have hcard_fn_nat : 2 ≤ Fintype.card (Fin n → Z) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc 2 ≤ Fintype.card Z := hcard
        _ = (Fintype.card Z) ^ 1 := (pow_one _).symm
        _ ≤ (Fintype.card Z) ^ n := Nat.pow_le_pow_right hcardZ_pos hn
    have hcard_fn : (Fintype.card (Fin n → Z) : ℝ) = (Fintype.card Z : ℝ) ^ n := by
      simp
    have hcard_fn_sub_pos : (0 : ℝ) < (Fintype.card (Fin n → Z) : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (Fintype.card (Fin n → Z) : ℝ) := by exact_mod_cast hcard_fn_nat
      linarith
    have hlog_sub_le :
        Real.log ((Fintype.card (Fin n → Z) : ℝ) - 1) ≤ (n : ℝ) * Real.log (Fintype.card Z) := by
      calc Real.log ((Fintype.card (Fin n → Z) : ℝ) - 1)
          ≤ Real.log (Fintype.card (Fin n → Z) : ℝ) :=
            Real.log_le_log hcard_fn_sub_pos (by linarith)
        _ = (n : ℝ) * Real.log (Fintype.card Z) := by rw [hcard_fn, Real.log_pow]
    have hstep : |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
        pmfTVDist p q * ((n : ℝ) * Real.log (Fintype.card Z)) + Real.log 2 := by
      calc |pmfShannonEntropyReal p - pmfShannonEntropyReal q|
          ≤ pmfTVDist p q * Real.log ((Fintype.card (Fin n → Z) : ℝ) - 1) +
              Real.binEntropy (pmfTVDist p q) :=
            abs_pmfShannonEntropyReal_sub_le_fannesAudenaert p q
        _ ≤ pmfTVDist p q * ((n : ℝ) * Real.log (Fintype.card Z)) + Real.log 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hlog_sub_le hd_nn) Real.binEntropy_le_log_two
    calc |pmfShannonEntropyReal p - pmfShannonEntropyReal q| / (n : ℝ)
        ≤ (pmfTVDist p q * ((n : ℝ) * Real.log (Fintype.card Z)) + Real.log 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hstep hn_pos.le
      _ = Real.log (Fintype.card Z) * pmfTVDist p q + Real.log 2 / (n : ℝ) := by
          field_simp [hn_pos.ne']

/-- **Convexity of total-variation distance under uniform mixtures**: the total-variation distance
from a uniform mixture of `M` distributions `P m` to `Q` is at most the average of the individual
total-variation distances `pmfTVDist (P m) Q`. -/
theorem pmfTVDist_uniformBind_le [Fintype Z] {M : ℕ} (hM : 0 < M)
    (P : Fin M → PMF Z) (Q : PMF Z) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    pmfTVDist ((PMF.uniformFintype (Fin M)).bind P) Q ≤
      (∑ m : Fin M, pmfTVDist (P m) Q) / (M : ℝ) := by
  dsimp only
  let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hbind : ∀ z : Z, ((PMF.uniformFintype (Fin M)).bind P z).toReal =
      (∑ m : Fin M, (P m z).toReal) / (M : ℝ) := fun z ↦ by
    have h1 : (PMF.uniformFintype (Fin M)).bind P z = (∑ m : Fin M, P m z) / (M : ℝ≥0∞) := by
      rw [PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformFintype_apply, Fintype.card_fin]
      rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
    rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun m _ ↦ (P m).apply_ne_top z]
  rw [pmfTVDist_def]
  calc 1 / 2 * ∑ z : Z, |((PMF.uniformFintype (Fin M)).bind P z).toReal - (Q z).toReal|
      ≤ 1 / 2 * ∑ z : Z, (∑ m : Fin M, |(P m z).toReal - (Q z).toReal|) / (M : ℝ) := by
        gcongr with z _
        rw [hbind z]
        have hsub : (∑ m : Fin M, (P m z).toReal) / (M : ℝ) - (Q z).toReal =
            (∑ m : Fin M, ((P m z).toReal - (Q z).toReal)) / (M : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hMne]
        rw [hsub, abs_div, abs_of_pos hMpos]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hMpos)
    _ = (∑ m : Fin M, pmfTVDist (P m) Q) / (M : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, Finset.mul_sum]
        simp_rw [pmfTVDist_def]

/-- **Per-letter bin-averaged leakage bound from total-variation resolvability**: for an ensemble
of output distributions `P w₀ w₁` indexed by common/public bin `w₀ : Fin M₀` and confidential
message `w₁ : Fin M₁` approximating reference distributions `Q w₀`, the normalized conditional
mutual information `(1 / n) I(W₁; Z^n | W₀)` is controlled by `2 * log |Z|` times the average
total-variation distance plus `2 * log 2 / n`. -/
theorem condSoftCovering_mutualInfo_div_le [Fintype Z] {n M₀ M₁ : ℕ} (hn : 1 ≤ n)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (P : Fin M₀ → Fin M₁ → PMF (Fin n → Z)) (Q : Fin M₀ → PMF (Fin n → Z)) :
    let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
    ((∑ w₀ : Fin M₀,
        (pmfShannonEntropyReal ((PMF.uniformFintype (Fin M₁)).bind (P w₀)) -
          (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ))) / (M₀ : ℝ)) /
        (n : ℝ) ≤
      (2 * Real.log (Fintype.card Z)) *
        ((∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) /
          ((M₀ : ℝ) * (M₁ : ℝ))) + 2 * Real.log 2 / (n : ℝ) := by
  dsimp only
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := ne_of_gt hM₀_pos
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := ne_of_gt hM₁_pos
  have : Nonempty Z := by
    obtain ⟨f, _⟩ := (Q ⟨0, hM₀⟩).support_nonempty
    exact ⟨f ⟨0, hn⟩⟩
  have hbin : ∀ w₀ : Fin M₀,
      (pmfShannonEntropyReal ((PMF.uniformFintype (Fin M₁)).bind (P w₀)) -
          (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ)) / (n : ℝ) ≤
        (2 * Real.log (Fintype.card Z)) *
          ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + 2 * Real.log 2 / (n : ℝ) :=
    fun w₀ ↦ by
    let Pbar : PMF (Fin n → Z) := (PMF.uniformFintype (Fin M₁)).bind (P w₀)
    have htri : pmfShannonEntropyReal Pbar -
        (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ) ≤
        |pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)| +
          (∑ w₁ : Fin M₁, |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)|) /
            (M₁ : ℝ) := by
      have hsplit : pmfShannonEntropyReal Pbar -
          (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ) =
          (pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)) +
            (∑ w₁ : Fin M₁,
              (pmfShannonEntropyReal (Q w₀) - pmfShannonEntropyReal (P w₀ w₁))) / (M₁ : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hM₁_ne]
        ring
      rw [hsplit]
      refine add_le_add (le_abs_self _) (div_le_div_of_nonneg_right ?_ (le_of_lt hM₁_pos))
      refine Finset.sum_le_sum fun w₁ _ ↦ ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    have h1 : |pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)| / (n : ℝ) ≤
        Real.log (Fintype.card Z) *
          ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ) := by
      calc |pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)| / (n : ℝ)
          ≤ Real.log (Fintype.card Z) * pmfTVDist Pbar (Q w₀) + Real.log 2 / (n : ℝ) :=
            abs_pmfShannonEntropyReal_sub_div_le hn Pbar (Q w₀)
        _ ≤ Real.log (Fintype.card Z) *
              ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ) := by
            gcongr
            exact pmfTVDist_uniformBind_le hM₁ (P w₀) (Q w₀)
    have h2 : ((∑ w₁ : Fin M₁,
          |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)|) / (M₁ : ℝ)) /
          (n : ℝ) ≤
        Real.log (Fintype.card Z) *
          ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ) := by
      calc ((∑ w₁ : Fin M₁,
              |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)|) / (M₁ : ℝ)) /
              (n : ℝ)
          = (∑ w₁ : Fin M₁,
              |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)| / (n : ℝ)) /
              (M₁ : ℝ) := by
            rw [div_right_comm, Finset.sum_div]
        _ ≤ (∑ w₁ : Fin M₁,
              (Real.log (Fintype.card Z) * pmfTVDist (P w₀ w₁) (Q w₀) + Real.log 2 / (n : ℝ))) /
              (M₁ : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₁ _ ↦ ?_) (le_of_lt hM₁_pos)
            exact abs_pmfShannonEntropyReal_sub_div_le hn (P w₀ w₁) (Q w₀)
        _ = Real.log (Fintype.card Z) *
              ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc,
              mul_div_cancel_left₀ _ hM₁_ne]
    calc (pmfShannonEntropyReal Pbar -
            (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ)) / (n : ℝ)
        ≤ (|pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)| +
            (∑ w₁ : Fin M₁, |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)|) /
              (M₁ : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right htri (le_of_lt hn_pos)
      _ = |pmfShannonEntropyReal Pbar - pmfShannonEntropyReal (Q w₀)| / (n : ℝ) +
            ((∑ w₁ : Fin M₁, |pmfShannonEntropyReal (P w₀ w₁) - pmfShannonEntropyReal (Q w₀)|) /
              (M₁ : ℝ)) / (n : ℝ) := add_div _ _ _
      _ ≤ (Real.log (Fintype.card Z) *
            ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ)) +
          (Real.log (Fintype.card Z) *
            ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + Real.log 2 / (n : ℝ)) :=
          add_le_add h1 h2
      _ = (2 * Real.log (Fintype.card Z)) *
            ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + 2 * Real.log 2 / (n : ℝ) :=
        by ring
  calc ((∑ w₀ : Fin M₀,
          (pmfShannonEntropyReal ((PMF.uniformFintype (Fin M₁)).bind (P w₀)) -
            (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ))) / (M₀ : ℝ)) /
          (n : ℝ)
      = (∑ w₀ : Fin M₀,
          (pmfShannonEntropyReal ((PMF.uniformFintype (Fin M₁)).bind (P w₀)) -
            (∑ w₁ : Fin M₁, pmfShannonEntropyReal (P w₀ w₁)) / (M₁ : ℝ)) / (n : ℝ)) /
          (M₀ : ℝ) := by
        rw [div_right_comm, Finset.sum_div]
    _ ≤ (∑ w₀ : Fin M₀,
          ((2 * Real.log (Fintype.card Z)) *
            ((∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) / (M₁ : ℝ)) + 2 * Real.log 2 / (n : ℝ))) /
          (M₀ : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₀ _ ↦ hbin w₀) (le_of_lt hM₀_pos)
    _ = (2 * Real.log (Fintype.card Z)) *
          ((∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, pmfTVDist (P w₀ w₁) (Q w₀)) /
            ((M₀ : ℝ) * (M₁ : ℝ))) + 2 * Real.log 2 / (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc,
          div_div, mul_comm (M₁ : ℝ) (M₀ : ℝ), mul_div_cancel_left₀ _ hM₀_ne]

end EntropyContinuityAndLeakage

end PaperLib.InformationTheory
