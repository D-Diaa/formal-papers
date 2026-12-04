module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import PaperLib.NumberTheory.Padics.DigitPeriodicity

import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Normalized Haar Measure on $\mathbb{Z}_p$, Borel--Cantelli Normality, and Unit Multiples

For a prime number $p$, this module constructs the canonical probability-normalized additive Haar
measure on the compact profinite group $\mathbb{Z}_p$ (`ℤ_[p]`), proves exact clopen cylinder
volumes and the measure $1 - p^{-1}$ of $\mathbb{Z}_p^\times$, establishes square-subsequence
Cesàro interpolation for bounded complex sequences, and proves the Ferrero--Washington
Borel--Cantelli theorem that for every $\mathbb{Z}$-linearly independent tuple
$\beta = (\beta_0, \dots, \beta_{r-1}) \in \mathbb{Z}_p^r$ there exists a $p$-adic unit
$\eta \in \mathbb{Z}_p^\times$ whose one-dimensional $p$-adic Weyl Cesàro averages decay to zero
along every nonzero integral linear combination $\sum_{j=0}^{r-1} m_j (\eta \beta_j)$.

Following `PaperLib.NumberTheory.Padics.HaarVolume`, measure-theoretic declarations take
`[MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]` as explicit typeclass binders rather than registering
a global `MeasurableSpace ℤ_[p]` instance, while the arithmetic unit-multiple existence theorem
`exists_unit_multiple_padicWeylCesaro1D_tendsto_zero` instantiates `borel ℤ_[p]` locally so callers
require no measure-theoretic typeclasses.

## Main declarations

* `Iwasawa.WeylTorusEquidistribution.padicIntTopCompact`,
  `Iwasawa.WeylTorusEquidistribution.padicIntHaar`: the ambient compact reference set
  $K_p^\top = \mathbb{Z}_p$ and normalized additive Haar probability measure $\mu_p$ on
  $\mathbb{Z}_p$.
* `Iwasawa.WeylTorusEquidistribution.padicIntHaar_univ`,
  `Iwasawa.WeylTorusEquidistribution.isProbabilityMeasure_padicIntHaar`,
  `Iwasawa.WeylTorusEquidistribution.padicIntHaar_toZModPow_fiber`,
  `Iwasawa.WeylTorusEquidistribution.lintegral_padicIntHaar_comp_toZModPow`: probability
  normalization $\mu_p(\mathbb{Z}_p) = 1$, exact cylinder volume
  $\mu_p(\pi_L^{-1}(\{a\})) = p^{-L}$, and finite-quotient Lebesgue integration.
* `Iwasawa.WeylTorusEquidistribution.padicIntHaar_isUnit`,
  `Iwasawa.WeylTorusEquidistribution.padicIntHaar_isUnit_pos`: exact Haar volume
  $\mu_p(\mathbb{Z}_p^\times) = 1 - p^{-1} > 0$.
* `Iwasawa.WeylTorusEquidistribution.tendsto_cesaro_of_tendsto`,
  `Iwasawa.WeylTorusEquidistribution.tendsto_cesaro_of_sq_subseq`: Cesàro permanence and
  interpolation from square indices $(k + 1)^2$ to all $N \in \mathbb{N}$ for bounded sequences.
* `Iwasawa.WeylTorusEquidistribution.padicWeylCesaro1D`,
  `Iwasawa.WeylTorusEquidistribution.lintegral_norm_sq_padicWeylCesaro1D_mul_le`,
  `Iwasawa.WeylTorusEquidistribution.ae_tendsto_padicWeylCesaro1D_mul`: the one-dimensional
  $p$-adic Weyl Cesàro average $W_{p, N}(\gamma)$, its $O(M^{-1})$ mean-square bound via
  geometric-series orthogonality on $\mathbb{Z}/p^M\mathbb{Z}$, and Borel--Cantelli
  $\mu_p$-almost-everywhere convergence to $0$.
* `Iwasawa.WeylTorusEquidistribution.exists_unit_multiple_padicWeylCesaro1D_tendsto_zero`,
  `Iwasawa.WeylTorusEquidistribution.exists_unit_multiple_padicWeylCesaro1D_iff`: existence and
  exact $\mathbb{Z}$-linear-independence characterization of jointly normal unit multiples
  $\eta \in \mathbb{Z}_p^\times$.
* `Iwasawa.WeylTorusEquidistribution.exists_unit_multiple_one_lacunaryTriangular`,
  `Iwasawa.WeylTorusEquidistribution.not_tendsto_padicWeylCesaro1D_one_zero`,
  `Iwasawa.WeylTorusEquidistribution.not_exists_unit_multiple_one_two`: rank-$1$ and rank-$2$
  lacunary irrational witnesses and sharpness counterexamples at $\eta = 1$ and $\beta = (1, 2)$.

*
  (`\label{sec:iw-haar-normality}`), grounded in B. Ferrero and L. C. Washington, *Ann. of Math.*
  **109** (1979), 377--395, §2, and L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed.,
  GTM 83, Springer, 1997, §7.5:
  * `\label{def:iw-padic-int-haar}` — `padicIntTopCompact`, `coe_padicIntTopCompact`,
    `padicIntHaar`, `padicIntHaar_def`.
  * `\label{prop:iw-padic-haar-cylinder-volume}` — `padicIntHaar_univ`,
    `isAddHaarMeasure_padicIntHaar`, `isProbabilityMeasure_padicIntHaar`,
    `padicIntHaar_preimage_add`, `isOpen_toZModPow_fiber`, `isClosed_toZModPow_fiber`,
    `isClopen_toZModPow_fiber`, `measurableSet_toZModPow_fiber`, `padicIntHaar_toZModPow_fiber`,
    `padicIntHaar_appr_fiber`, `lintegral_padicIntHaar_comp_toZModPow`.
  * `\label{cor:iw-padic-haar-units}` — `padicIntHaar_isUnit`, `padicIntHaar_isUnit_pos`.
  * `\label{lem:iw-cesaro-sq-subseq}` — `tendsto_cesaro_of_tendsto`, `tendsto_cesaro_of_sq_subseq`.
  * `\label{def:iw-padic-weyl-cesaro-1d}` — `padicWeylCesaro1D`, `padicWeylCesaro1D_def`.
  * `\label{lem:iw-padic-weyl-l2-bound}` — `padicWeylCesaro1D_zero`,
    `norm_padicWeylCesaro1D_le_one`, `padicWeylCesaro1D_congr_toZModPow`,
    `continuous_padicWeylCesaro1D`, `lintegral_norm_sq_padicWeylCesaro1D_mul_le`.
  * `\label{thm:iw-ae-padic-weyl-decay}` — `ae_tendsto_padicWeylCesaro1D_mul`,
    `ae_tendsto_padicWeylCesaro1D_linearCombination`.
  * `\label{thm:iw-exists-unit-multiple-weyl}` —
    `exists_unit_multiple_padicWeylCesaro1D_tendsto_zero`,
    `linearIndependent_int_of_unit_multiple_weyl_tendsto`,
    `exists_unit_multiple_padicWeylCesaro1D_iff`.
  * `\label{ex:iw-lacunary-witnesses}` — `linearIndependent_int_singleton_one`,
    `exists_unit_padicWeylCesaro1D_tendsto_zero`, `linearIndependent_int_pair_one_of_irrational`,
    `linearIndependent_int_one_lacunaryTriangular`,
    `exists_unit_multiple_one_lacunaryTriangular`.
  * `\label{prop:iw-weyl-sharpness-counterexamples}` — `tendsto_padicWeylCesaro1D_natCast`,
    `not_tendsto_padicWeylCesaro1D_natCast_zero`, `tendsto_padicWeylCesaro1D_one`,
    `not_tendsto_padicWeylCesaro1D_one_zero`, `not_tendsto_padicWeylCesaro1D_zero`,
    `not_linearIndependent_int_one_two`, `not_exists_unit_multiple_one_two`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Iwasawa.WeylTorusEquidistribution

/-! ### 1. Normalized Additive Haar Probability Measure on Compact `ℤ_[p]` -/

section NormalizedHaarMeasure

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ambient space $\mathbb{Z}_p$ packaged as a compact subset with nonempty interior
(`TopologicalSpace.PositiveCompacts ℤ_[p]`), serving as the normalization reference for additive
Haar probability measure on $\mathbb{Z}_p$. -/
noncomputable def padicIntTopCompact : PositiveCompacts ℤ_[p] where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by
    rw [interior_univ]
    exact ⟨0, Set.mem_univ 0⟩

/-- Underlying set of `padicIntTopCompact p` is `Set.univ`. -/
@[scoped simp]
theorem coe_padicIntTopCompact : (padicIntTopCompact p : Set ℤ_[p]) = Set.univ := rfl

/-- The canonical probability-normalized additive Haar measure $\mu_p$ on $\mathbb{Z}_p$, defined
on any Borel measurable space structure on $\mathbb{Z}_p$ by normalizing `padicIntTopCompact p` to
have measure $1$. -/
noncomputable def padicIntHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (padicIntTopCompact p)

/-- Definitional unfolding of `padicIntHaar`. -/
theorem padicIntHaar_def [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicIntHaar p = Measure.addHaarMeasure (padicIntTopCompact p) := rfl

/-- `padicIntHaar p` is an additive Haar measure on the compact additive group $\mathbb{Z}_p$. -/
theorem isAddHaarMeasure_padicIntHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicIntHaar p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure (padicIntTopCompact p)

local instance instIsAddHaarMeasurePadicIntHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicIntHaar p).IsAddHaarMeasure := isAddHaarMeasure_padicIntHaar p

/-- Normalized total volume $\mu_p(\mathbb{Z}_p) = 1$. -/
@[scoped simp]
theorem padicIntHaar_univ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicIntHaar p Set.univ = 1 := by
  simpa only [padicIntHaar_def, coe_padicIntTopCompact] using
    Measure.addHaarMeasure_self (G := ℤ_[p]) (K₀ := padicIntTopCompact p)

/-- `padicIntHaar p` is a probability measure on $\mathbb{Z}_p$. -/
theorem isProbabilityMeasure_padicIntHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    IsProbabilityMeasure (padicIntHaar p) := ⟨padicIntHaar_univ p⟩

local instance instIsProbabilityMeasurePadicIntHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    IsProbabilityMeasure (padicIntHaar p) := isProbabilityMeasure_padicIntHaar p

/-- Left-translation invariance of `padicIntHaar p` on arbitrary subsets of $\mathbb{Z}_p$. -/
theorem padicIntHaar_preimage_add [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (c : ℤ_[p]) (S : Set ℤ_[p]) :
    padicIntHaar p ((fun x : ℤ_[p] ↦ c + x) ⁻¹' S) = padicIntHaar p S :=
  measure_preimage_add (padicIntHaar p) c S

private lemma toZModPow_fiber_eq_appr_preimage (L : ℕ) (a : ZMod (p ^ L)) :
    PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L))) =
      (fun x : ℤ_[p] ↦ x.appr L) ⁻¹' ({a.val} : Set ℕ) := by
  let _ : NeZero (p ^ L) := ⟨pow_ne_zero L hp.out.ne_zero⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← (ZMod.val_injective (p ^ L)).eq_iff, PadicInt.val_toZModPow_eq_appr]

/-- Every modulo-$p^L$ residue cylinder $\pi_L^{-1}(\{a\}) \subseteq \mathbb{Z}_p$ is open. -/
theorem isOpen_toZModPow_fiber (L : ℕ) (a : ZMod (p ^ L)) :
    IsOpen (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
  rw [toZModPow_fiber_eq_appr_preimage p L a]
  exact (isOpen_discrete ({a.val} : Set ℕ)).preimage (PadicInt.continuous_appr L)

/-- Every modulo-$p^L$ residue cylinder $\pi_L^{-1}(\{a\}) \subseteq \mathbb{Z}_p$ is closed. -/
theorem isClosed_toZModPow_fiber (L : ℕ) (a : ZMod (p ^ L)) :
    IsClosed (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
  rw [toZModPow_fiber_eq_appr_preimage p L a]
  exact (isClosed_discrete ({a.val} : Set ℕ)).preimage (PadicInt.continuous_appr L)

/-- Every modulo-$p^L$ residue cylinder $\pi_L^{-1}(\{a\}) \subseteq \mathbb{Z}_p$ is clopen. -/
theorem isClopen_toZModPow_fiber (L : ℕ) (a : ZMod (p ^ L)) :
    IsClopen (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) :=
  ⟨isClosed_toZModPow_fiber p L a, isOpen_toZModPow_fiber p L a⟩

/-- Every modulo-$p^L$ residue cylinder $\pi_L^{-1}(\{a\}) \subseteq \mathbb{Z}_p$ is Borel
measurable. -/
theorem measurableSet_toZModPow_fiber [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (L : ℕ) (a : ZMod (p ^ L)) :
    MeasurableSet (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) :=
  (isOpen_toZModPow_fiber p L a).measurableSet

private lemma padicIntHaar_toZModPow_fiber_eq [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (L : ℕ) (a b : ZMod (p ^ L)) :
    padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L)))) =
      padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
  let _ : NeZero (p ^ L) := ⟨pow_ne_zero L hp.out.ne_zero⟩
  let c : ℤ_[p] := ((a - b).val : ℤ_[p])
  have hc : PadicInt.toZModPow L c = a - b := by
    dsimp only [c]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hpre : PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L))) =
      (fun x : ℤ_[p] ↦ c + x) ⁻¹' (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, hc]
    refine ⟨fun hxb ↦ by rw [hxb, sub_add_cancel], fun hax ↦ by linear_combination hax⟩
  rw [hpre, padicIntHaar_preimage_add]

private lemma univ_eq_biUnion_toZModPow_fiber (L : ℕ) :
    (Set.univ : Set ℤ_[p]) = ⋃ b ∈ (Finset.univ : Finset (ZMod (p ^ L))),
      PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L))) := by
  ext x
  simp

private lemma pairwiseDisjoint_toZModPow_fiber (L : ℕ) :
    (↑(Finset.univ : Finset (ZMod (p ^ L))) : Set (ZMod (p ^ L))).PairwiseDisjoint
      (fun b ↦ PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L)))) := by
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Exact Haar volume of every modulo-$p^L$ residue cylinder fiber:
$\mu_p(\pi_L^{-1}(\{a\})) = p^{-L}$. -/
@[scoped simp]
theorem padicIntHaar_toZModPow_fiber [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (L : ℕ) (a : ZMod (p ^ L)) :
    padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) =
      ((p : ℝ≥0∞) ^ L)⁻¹ := by
  let _ : NeZero (p ^ L) := ⟨pow_ne_zero L hp.out.ne_zero⟩
  have hsum : (1 : ℝ≥0∞) =
      ((p : ℝ≥0∞) ^ L) * padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
    calc (1 : ℝ≥0∞) = padicIntHaar p Set.univ := (padicIntHaar_univ p).symm
      _ = padicIntHaar p (⋃ b ∈ (Finset.univ : Finset (ZMod (p ^ L))),
            PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L)))) := by
          rw [← univ_eq_biUnion_toZModPow_fiber p L]
      _ = ∑ b ∈ (Finset.univ : Finset (ZMod (p ^ L))),
            padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({b} : Set (ZMod (p ^ L)))) :=
          measure_biUnion_finset (pairwiseDisjoint_toZModPow_fiber p L)
            (fun b _ ↦ measurableSet_toZModPow_fiber p L b)
      _ = ∑ _b ∈ (Finset.univ : Finset (ZMod (p ^ L))),
            padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) :=
          Finset.sum_congr rfl fun b _ ↦ padicIntHaar_toZModPow_fiber_eq p L a b
      _ = ((p : ℝ≥0∞) ^ L) *
            padicIntHaar p (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) := by
          simp [ZMod.card]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm, ← hsum]

/-- Exact Haar volume of the canonical truncation cylinder $\{x \in \mathbb{Z}_p : s_L(x) = m\}$
for $m < p^L$. -/
theorem padicIntHaar_appr_fiber [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {L m : ℕ} (hm : m < p ^ L) :
    padicIntHaar p {x : ℤ_[p] | x.appr L = m} = ((p : ℝ≥0∞) ^ L)⁻¹ := by
  have hset : {x : ℤ_[p] | x.appr L = m} =
      PadicInt.toZModPow L ⁻¹' ({(m : ZMod (p ^ L))} : Set (ZMod (p ^ L))) := by
    rw [toZModPow_fiber_eq_appr_preimage p L (m : ZMod (p ^ L)), ZMod.val_natCast_of_lt hm]
    rfl
  rw [hset, padicIntHaar_toZModPow_fiber]

/-- Lebesgue integration formula for functions factoring through $\pi_L \colon \mathbb{Z}_p \to
\mathbb{Z}/p^L\mathbb{Z}$: the integral against `padicIntHaar p` equals the uniform average over
`ZMod (p ^ L)`. -/
theorem lintegral_padicIntHaar_comp_toZModPow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (L : ℕ) (g : ZMod (p ^ L) → ℝ≥0∞) :
    ∫⁻ η, g (PadicInt.toZModPow L η) ∂(padicIntHaar p) =
      ((p : ℝ≥0∞) ^ L)⁻¹ * ∑ a : ZMod (p ^ L), g a := by
  let _ : NeZero (p ^ L) := ⟨pow_ne_zero L hp.out.ne_zero⟩
  have hfiber : ∀ a : ZMod (p ^ L), ∫⁻ η in PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L))),
      g (PadicInt.toZModPow L η) ∂(padicIntHaar p) = ((p : ℝ≥0∞) ^ L)⁻¹ * g a := fun a ↦ by
    have hcongr : EqOn (fun η : ℤ_[p] ↦ g (PadicInt.toZModPow L η)) (fun _ : ℤ_[p] ↦ g a)
        (PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))) :=
      fun _ hη ↦ congrArg g (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hη)
    rw [setLIntegral_congr_fun (measurableSet_toZModPow_fiber p L a) hcongr,
      setLIntegral_const, padicIntHaar_toZModPow_fiber, mul_comm]
  calc ∫⁻ η, g (PadicInt.toZModPow L η) ∂(padicIntHaar p)
      = ∫⁻ η in Set.univ, g (PadicInt.toZModPow L η) ∂(padicIntHaar p) :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ η in (⋃ a ∈ (Finset.univ : Finset (ZMod (p ^ L))),
          PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L)))),
          g (PadicInt.toZModPow L η) ∂(padicIntHaar p) := by
        rw [← univ_eq_biUnion_toZModPow_fiber p L]
    _ = ∑ a ∈ (Finset.univ : Finset (ZMod (p ^ L))),
          ∫⁻ η in PadicInt.toZModPow L ⁻¹' ({a} : Set (ZMod (p ^ L))),
            g (PadicInt.toZModPow L η) ∂(padicIntHaar p) :=
        lintegral_biUnion_finset (pairwiseDisjoint_toZModPow_fiber p L)
          (fun a _ ↦ measurableSet_toZModPow_fiber p L a) _
    _ = ∑ a ∈ (Finset.univ : Finset (ZMod (p ^ L))), ((p : ℝ≥0∞) ^ L)⁻¹ * g a :=
        Finset.sum_congr rfl fun a _ ↦ hfiber a
    _ = ((p : ℝ≥0∞) ^ L)⁻¹ * ∑ a : ZMod (p ^ L), g a := (Finset.mul_sum _ _ _).symm

private lemma isUnit_set_eq_univ_diff_toZModPow_one_zero :
    {u : ℤ_[p] | IsUnit u} =
      Set.univ \ (PadicInt.toZModPow 1 ⁻¹' ({0} : Set (ZMod (p ^ 1)))) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_preimage,
    Set.mem_singleton_iff, true_and]
  rw [← not_iff_not, PadicInt.not_isUnit_iff_dvd, not_not]
  have hzero : (0 : ZMod (p ^ 1)) = PadicInt.toZModPow 1 (0 : ℤ_[p]) := by simp
  rw [hzero, PadicInt.toZModPow_eq_iff_dvd_sub 1, pow_one, zero_sub, dvd_neg]

/-- The group of $p$-adic units $\mathbb{Z}_p^\times \subseteq \mathbb{Z}_p$ has normalized Haar
measure $1 - p^{-1}$. -/
@[scoped simp]
theorem padicIntHaar_isUnit [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicIntHaar p {u : ℤ_[p] | IsUnit u} = 1 - (p : ℝ≥0∞)⁻¹ := by
  have hmeas : MeasurableSet (PadicInt.toZModPow 1 ⁻¹' ({0} : Set (ZMod (p ^ 1)))) :=
    measurableSet_toZModPow_fiber p 1 0
  have hfin : padicIntHaar p (PadicInt.toZModPow 1 ⁻¹' ({0} : Set (ZMod (p ^ 1)))) ≠ ∞ :=
    measure_ne_top (padicIntHaar p) _
  rw [isUnit_set_eq_univ_diff_toZModPow_one_zero p,
    measure_sdiff (Set.subset_univ _) hmeas.nullMeasurableSet hfin,
    padicIntHaar_univ, padicIntHaar_toZModPow_fiber, pow_one]

/-- The $p$-adic unit group $\mathbb{Z}_p^\times \subseteq \mathbb{Z}_p$ has strictly positive
Haar measure. -/
theorem padicIntHaar_isUnit_pos [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    0 < padicIntHaar p {u : ℤ_[p] | IsUnit u} := by
  rw [padicIntHaar_isUnit]
  have hp_gt_one : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp.out.one_lt
  have hinv_lt_one : (p : ℝ≥0∞)⁻¹ < 1 := by
    rw [← inv_one]
    exact ENNReal.inv_lt_inv.mpr hp_gt_one
  exact tsub_pos_of_lt hinv_lt_one

end NormalizedHaarMeasure

/-! ### 2. Cesàro Permanence and Square-Subsequence Interpolation -/

section CesaroInterpolation

private lemma one_le_sqrt_succ (N : ℕ) : 1 ≤ Nat.sqrt (N + 1) := by
  rw [Nat.le_sqrt]
  omega

private lemma sub_sq_sqrt_succ_le (N : ℕ) :
    (N + 1) - (Nat.sqrt (N + 1)) ^ 2 ≤ 2 * Nat.sqrt (N + 1) := by
  have hlt : N + 1 < (Nat.sqrt (N + 1) + 1) * (Nat.sqrt (N + 1) + 1) := Nat.lt_succ_sqrt (N + 1)
  have hexp : (Nat.sqrt (N + 1) + 1) * (Nat.sqrt (N + 1) + 1) =
      (Nat.sqrt (N + 1)) ^ 2 + 2 * Nat.sqrt (N + 1) + 1 := by ring
  omega

private lemma tendsto_sqrt_succ_sub_one_atTop :
    Tendsto (fun N : ℕ ↦ Nat.sqrt (N + 1) - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨(K + 1) * (K + 1), fun N hN ↦ ?_⟩
  have hle : K + 1 ≤ Nat.sqrt (N + 1) := Nat.le_sqrt.mpr (by omega)
  omega

private lemma tendsto_two_div_sqrt_succ_zero :
    Tendsto (fun N : ℕ ↦ (2 : ℝ) / (Nat.sqrt (N + 1) : ℝ)) atTop (nhds 0) := by
  have htop : Tendsto (fun N : ℕ ↦ (Nat.sqrt (N + 1) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨K * K, fun N hN ↦ ?_⟩
    rw [Nat.le_sqrt]
    omega
  exact tendsto_const_nhds.div_atTop htop

private lemma norm_nat_add_one_complex (N : ℕ) : ‖(N + 1 : ℂ)‖ = (N + 1 : ℝ) := by
  have hcast : (N + 1 : ℂ) = ((N + 1 : ℕ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_natCast]
  push_cast
  rfl

/-- Cesàro permanence for complex sequences: if $z_n \to L$ as $n \to \infty$, then the Cesàro
averages $((N + 1))^{-1} \sum_{n=0}^{N} z_n$ also converge to $L$. -/
theorem tendsto_cesaro_of_tendsto {z : ℕ → ℂ} {L : ℂ} (hz : Tendsto z atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), z n) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hz) (ε / 2) (half_pos hε)
  let C : ℝ := ∑ n ∈ Finset.range K, ‖z n - L‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max K M, fun N hN ↦ ?_⟩
  have hNK : K ≤ N := (le_max_left K M).trans hN
  have hNM : M ≤ N := (le_max_right K M).trans hN
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hN_ne : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hdiff : ((N + 1 : ℂ))⁻¹ * (∑ n ∈ Finset.range (N + 1), z n) - L =
      ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), (z n - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    push_cast
    rw [inv_mul_cancel_left₀ hN_ne]
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, norm_nat_add_one_complex,
    ← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ N + 1)]
  have hpre : ‖∑ n ∈ Finset.range K, (z n - L)‖ ≤ C := norm_sum_le _ _
  have htail : ‖∑ n ∈ Finset.Ico K (N + 1), (z n - L)‖ ≤ ((N + 1 - K : ℕ) : ℝ) * (ε / 2) := by
    calc ‖∑ n ∈ Finset.Ico K (N + 1), (z n - L)‖
        ≤ ∑ n ∈ Finset.Ico K (N + 1), ‖z n - L‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico K (N + 1), (ε / 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [← dist_eq_norm]
          exact (hK n (Finset.mem_Ico.mp hn).1).le
      _ = ((N + 1 - K : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
  have htail_div : (N + 1 : ℝ)⁻¹ * (((N + 1 - K : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hle_N : ((N + 1 - K : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.sub_le (N + 1) K
    calc (N + 1 : ℝ)⁻¹ * (((N + 1 - K : ℕ) : ℝ) * (ε / 2))
        ≤ (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * (ε / 2)) := by gcongr
      _ = ε / 2 := inv_mul_cancel_left₀ hN_pos.ne' (ε / 2)
  have hC_div : (N + 1 : ℝ)⁻¹ * C < ε / 2 := by
    have hgt : 2 * C / ε < (N + 1 : ℝ) := by
      calc 2 * C / ε < (M : ℝ) := hM
        _ ≤ (N : ℝ) := by exact_mod_cast hNM
        _ < (N + 1 : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at hgt
    rw [inv_mul_lt_iff₀ hN_pos]
    linarith
  calc (N + 1 : ℝ)⁻¹ * ‖(∑ n ∈ Finset.range K, (z n - L)) +
          ∑ n ∈ Finset.Ico K (N + 1), (z n - L)‖
      ≤ (N + 1 : ℝ)⁻¹ * (C + ((N + 1 - K : ℕ) : ℝ) * (ε / 2)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hpre htail)
    _ = (N + 1 : ℝ)⁻¹ * C + (N + 1 : ℝ)⁻¹ * (((N + 1 - K : ℕ) : ℝ) * (ε / 2)) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hC_div htail_div
    _ = ε := add_halves ε

/-- Square-subsequence Cesàro interpolation: for any bounded sequence $z \colon \mathbb{N} \to
\mathbb{C}$ satisfying $\|z_n\| \le 1$, convergence of the square-indexed Cesàro averages
$((k + 1)^2)^{-1} \sum_{n < (k + 1)^2} z_n \to 0$ implies convergence of the full Cesàro averages
$((N + 1))^{-1} \sum_{n < N + 1} z_n \to 0$. -/
theorem tendsto_cesaro_of_sq_subseq {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    (hsq : Tendsto
      (fun k : ℕ ↦ (((k + 1) ^ 2 : ℂ))⁻¹ * ∑ n ∈ Finset.range ((k + 1) ^ 2), z n)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), z n) atTop (nhds 0) := by
  let A : ℕ → ℂ := fun k ↦ (((k + 1) ^ 2 : ℂ))⁻¹ * ∑ n ∈ Finset.range ((k + 1) ^ 2), z n
  have hupper : Tendsto
      (fun N : ℕ ↦ ‖A (Nat.sqrt (N + 1) - 1)‖ + (2 : ℝ) / (Nat.sqrt (N + 1) : ℝ))
      atTop (nhds 0) := by
    simpa [A] using
      (hsq.norm.comp tendsto_sqrt_succ_sub_one_atTop).add tendsto_two_div_sqrt_succ_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hupper
  let m : ℕ := Nat.sqrt (N + 1)
  have hm_ge : 1 ≤ m := one_le_sqrt_succ N
  have hm_sq_le : m ^ 2 ≤ N + 1 := by simpa only [sq] using Nat.sqrt_le (N + 1)
  have hm_sub_add : m - 1 + 1 = m := Nat.sub_add_cancel hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hm_sq_ne : (((m - 1 : ℕ) + 1 : ℂ) ^ 2) ≠ 0 := by
    have h1 : ((m - 1 : ℕ) + 1 : ℂ) = (m : ℂ) := by exact_mod_cast hm_sub_add
    rw [h1]
    exact pow_ne_zero 2 (by exact_mod_cast hm_pos.ne')
  have hmain_eq : ∑ n ∈ Finset.range (m ^ 2), z n = ((m : ℂ) ^ 2) * A (m - 1) := by
    dsimp only [A]
    have hrange : (m - 1 + 1) ^ 2 = m ^ 2 := by rw [hm_sub_add]
    have hcast : ((m : ℂ) ^ 2) = (((m - 1 : ℕ) + 1 : ℂ) ^ 2) := by exact_mod_cast hrange.symm
    rw [hrange, hcast, mul_inv_cancel_left₀ hm_sq_ne]
  have hsplit : ∑ n ∈ Finset.range (N + 1), z n =
      ((m : ℂ) ^ 2) * A (m - 1) + ∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n := by
    rw [← Finset.sum_range_add_sum_Ico _ hm_sq_le, hmain_eq]
  have hnorm_m : ‖(m : ℂ) ^ 2‖ = (m : ℝ) ^ 2 := by rw [norm_pow, Complex.norm_natCast]
  have htail_norm : ‖∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n‖ ≤ 2 * (m : ℝ) := by
    calc ‖∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n‖
        ≤ ∑ n ∈ Finset.Ico (m ^ 2) (N + 1), ‖z n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (m ^ 2) (N + 1), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hz n
      _ = ((N + 1 - m ^ 2 : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ 2 * (m : ℝ) := by exact_mod_cast sub_sq_sqrt_succ_le N
  have hcoeff_le : (N + 1 : ℝ)⁻¹ * (m : ℝ) ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hN_pos, mul_one]
    exact_mod_cast hm_sq_le
  have hrem_le : (N + 1 : ℝ)⁻¹ * (2 * (m : ℝ)) ≤ (2 : ℝ) / (m : ℝ) := by
    have hm_sq_real : (m : ℝ) ^ 2 ≤ (N + 1 : ℝ) := by exact_mod_cast hm_sq_le
    calc (N + 1 : ℝ)⁻¹ * (2 * (m : ℝ)) = (2 * (m : ℝ)) / (N + 1 : ℝ) := by ring
      _ ≤ (2 * (m : ℝ)) / ((m : ℝ) ^ 2) := by gcongr
      _ = (2 : ℝ) / (m : ℝ) := by rw [sq, mul_div_mul_right _ _ hm_pos.ne']
  rw [hsplit, norm_mul, norm_inv, norm_nat_add_one_complex]
  calc (N + 1 : ℝ)⁻¹ * ‖(m : ℂ) ^ 2 * A (m - 1) + ∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n‖
      ≤ (N + 1 : ℝ)⁻¹ * (‖(m : ℂ) ^ 2 * A (m - 1)‖ +
          ‖∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n‖) := by
        gcongr
        exact norm_add_le _ _
    _ = ((N + 1 : ℝ)⁻¹ * (m : ℝ) ^ 2) * ‖A (m - 1)‖ +
          (N + 1 : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ico (m ^ 2) (N + 1), z n‖ := by
        rw [norm_mul, hnorm_m]
        ring
    _ ≤ 1 * ‖A (m - 1)‖ + (N + 1 : ℝ)⁻¹ * (2 * (m : ℝ)) := by gcongr
    _ ≤ ‖A (m - 1)‖ + (2 : ℝ) / (m : ℝ) := by
        rw [one_mul]
        gcongr

end CesaroInterpolation

/-! ### 3. 1D $p$-Adic Weyl Averages, $L^2$ Orthogonality, and Borel--Cantelli Normality -/

section PadicWeylBorelCantelli

/-- The one-dimensional $p$-adic Weyl Cesàro average
$W_{p, N}(\gamma) = (N + 1)^{-1} \sum_{n=0}^{N} \exp(2\pi i \, s_{n+1}(\gamma) / p^{n+1})$ of
$\gamma \in \mathbb{Z}_p$ of order $N \in \mathbb{N}$, expressed via the fundamental Fourier
character `fourier 1` on `AddCircle (1 : ℝ)`. -/
noncomputable def padicWeylCesaro1D (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]) (N : ℕ) : ℂ :=
  ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
    fourier 1 ((((γ.appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ))

/-- Definitional unfolding of `padicWeylCesaro1D`. -/
theorem padicWeylCesaro1D_def (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]) (N : ℕ) :
    padicWeylCesaro1D p γ N =
      ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
        fourier 1 ((((γ.appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

private lemma fourier_one_norm (x : AddCircle (1 : ℝ)) : ‖fourier 1 x‖ = 1 := by
  rw [fourier_one]
  exact Circle.norm_coe _

/-- At $\gamma = 0 \in \mathbb{Z}_p$, every one-dimensional $p$-adic Weyl Cesàro average equals
$1$. -/
@[scoped simp]
theorem padicWeylCesaro1D_zero (p : ℕ) [Fact p.Prime] (N : ℕ) :
    padicWeylCesaro1D p 0 N = 1 := by
  have happr : ∀ m : ℕ, (0 : ℤ_[p]).appr m = 0 := fun m ↦ by
    simpa using PadicInt.appr_natCast (p := p) 0 m
  have hN_ne : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [padicWeylCesaro1D_def]
  simp_rw [happr, Nat.cast_zero, zero_div, QuotientAddGroup.mk_zero, fourier_eval_zero]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact inv_mul_cancel₀ hN_ne

/-- Every one-dimensional $p$-adic Weyl Cesàro average has complex norm at most $1$. -/
theorem norm_padicWeylCesaro1D_le_one (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]) (N : ℕ) :
    ‖padicWeylCesaro1D p γ N‖ ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let term : ℕ → ℂ := fun n ↦
    fourier 1 ((((γ.appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ))
  rw [padicWeylCesaro1D_def, norm_mul, norm_inv, norm_nat_add_one_complex]
  calc (N + 1 : ℝ)⁻¹ * ‖∑ n ∈ Finset.range (N + 1), term n‖
      ≤ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ‖term n‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = (N + 1 : ℝ)⁻¹ * (N + 1 : ℝ) := by
        dsimp only [term]
        simp_rw [fourier_one_norm]
        simp
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

private lemma addCircle_mk_eq_of_sub_eq_int {x y : ℝ} {q : ℤ} (hq : x - y = (q : ℝ)) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-q, ?_⟩
  rw [zsmul_eq_mul, mul_one, Int.cast_neg]
  linarith

private lemma appr_div_pow_coe_addCircle_eq_of_toZModPow {p : ℕ} [hp : Fact p.Prime]
    {x : ℤ_[p]} {M m K : ℕ} (hm : m ≤ M)
    (hx : PadicInt.toZModPow M x = (K : ZMod (p ^ M))) :
    ((((x.appr m : ℝ) / ((p : ℝ) ^ m)) : ℝ) : AddCircle (1 : ℝ)) =
      ((((K : ℝ) / ((p : ℝ) ^ m)) : ℝ) : AddCircle (1 : ℝ)) := by
  have hxK : PadicInt.toZModPow M x = PadicInt.toZModPow M (K : ℤ_[p]) := by rw [hx, map_natCast]
  have hdvdm : (p : ℤ_[p]) ^ m ∣ (K : ℤ_[p]) - x :=
    (pow_dvd_pow (p : ℤ_[p]) hm).trans ((PadicInt.toZModPow_eq_iff_dvd_sub M).mp hxK)
  have hdvd_diff : (p : ℤ_[p]) ^ m ∣ (K : ℤ_[p]) - (x.appr m : ℤ_[p]) := by
    simpa only [sub_add_sub_cancel] using dvd_add hdvdm (PadicInt.dvd_sub_appr x m)
  have hint_dvd : ((p ^ m : ℕ) : ℤ) ∣ (x.appr m : ℤ) - (K : ℤ) := by
    rcases le_total (x.appr m) K with hle | hle
    · rw [← Nat.cast_sub hle] at hdvd_diff
      obtain ⟨c, hc⟩ := (PadicInt.pow_p_dvd_natCast_iff m (K - x.appr m)).mp hdvd_diff
      refine ⟨-(c : ℤ), ?_⟩
      have hsub : (K : ℤ) - (x.appr m : ℤ) = ((K - x.appr m : ℕ) : ℤ) := by omega
      have hc_int : ((K - x.appr m : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * (c : ℤ) := by
        exact_mod_cast hc
      linear_combination -hsub - hc_int
    · have hdvd_neg : (p : ℤ_[p]) ^ m ∣ ((x.appr m - K : ℕ) : ℤ_[p]) := by
        rw [Nat.cast_sub hle]
        simpa only [neg_sub] using hdvd_diff.neg_right
      obtain ⟨c, hc⟩ := (PadicInt.pow_p_dvd_natCast_iff m (x.appr m - K)).mp hdvd_neg
      refine ⟨(c : ℤ), ?_⟩
      have hsub : (x.appr m : ℤ) - (K : ℤ) = ((x.appr m - K : ℕ) : ℤ) := by omega
      have hc_int : ((x.appr m - K : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * (c : ℤ) := by
        exact_mod_cast hc
      linear_combination hsub + hc_int
  obtain ⟨q, hq⟩ := hint_dvd
  have hp_ne : ((p : ℝ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine addCircle_mk_eq_of_sub_eq_int (q := q) ?_
  rw [← sub_div, div_eq_iff hp_ne]
  have h1 := congrArg (Int.cast (R := ℝ)) hq
  push_cast at h1
  linarith

/-- Mod-$p^{N+1}$ congruence invariance: `padicWeylCesaro1D p γ N` depends on $\gamma \in
\mathbb{Z}_p$ solely through its image $\pi_{N+1}(\gamma) \in \mathbb{Z}/p^{N+1}\mathbb{Z}$. -/
theorem padicWeylCesaro1D_congr_toZModPow (p : ℕ) [hp : Fact p.Prime]
    {γ₁ γ₂ : ℤ_[p]} {N : ℕ}
    (h : PadicInt.toZModPow (N + 1) γ₁ = PadicInt.toZModPow (N + 1) γ₂) :
    padicWeylCesaro1D p γ₁ N = padicWeylCesaro1D p γ₂ N := by
  let _ : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero (N + 1) hp.out.ne_zero⟩
  let K : ℕ := (PadicInt.toZModPow (N + 1) γ₁).val
  have h₁ : PadicInt.toZModPow (N + 1) γ₁ = (K : ZMod (p ^ (N + 1))) :=
    (ZMod.natCast_zmod_val _).symm
  have h₂ : PadicInt.toZModPow (N + 1) γ₂ = (K : ZMod (p ^ (N + 1))) := h.symm.trans h₁
  rw [padicWeylCesaro1D_def, padicWeylCesaro1D_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n + 1 ≤ N + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  rw [appr_div_pow_coe_addCircle_eq_of_toZModPow hn_le h₁,
    appr_div_pow_coe_addCircle_eq_of_toZModPow hn_le h₂]

/-- For each fixed $N \in \mathbb{N}$, the map $\gamma \mapsto W_{p, N}(\gamma)$ is continuous on
$\mathbb{Z}_p$. -/
theorem continuous_padicWeylCesaro1D (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    Continuous (fun γ : ℤ_[p] ↦ padicWeylCesaro1D p γ N) := by
  let f : ℕ → ℂ := fun m ↦ padicWeylCesaro1D p (m : ℤ_[p]) N
  have hf_eq : (fun γ : ℤ_[p] ↦ padicWeylCesaro1D p γ N) = fun γ ↦ f (γ.appr (N + 1)) := by
    let _ : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero (N + 1) hp.out.ne_zero⟩
    ext γ
    refine padicWeylCesaro1D_congr_toZModPow p ?_
    rw [map_natCast, ← PadicInt.val_toZModPow_eq_appr, ZMod.natCast_zmod_val]
  rw [hf_eq]
  exact (continuous_of_discreteTopology (f := f)).comp (PadicInt.continuous_appr (N + 1))

private noncomputable def weylModTerm (p v j n : ℕ) : ℂ :=
  fourier 1 ((((j * p ^ v : ℕ) : ℝ) / ((p : ℝ) ^ (n + 1))) : AddCircle (1 : ℝ))

private noncomputable def weylModAvg (p v M : ℕ) (b : ZMod (p ^ M)) : ℂ :=
  ((M : ℂ))⁻¹ * ∑ n ∈ Finset.range M, weylModTerm p v b.val n

private lemma padicWeylCesaro1D_mul_eq_weylModAvg {p : ℕ} [hp : Fact p.Prime]
    {γ : ℤ_[p]} (hγ : γ ≠ 0) {M : ℕ} (hM : 1 ≤ M) (η : ℤ_[p]) :
    padicWeylCesaro1D p (η * γ) (M - 1) =
      weylModAvg p γ.valuation M
        (PadicInt.toZModPow M η * PadicInt.toZModPow M (PadicInt.unitCoeff hγ : ℤ_[p])) := by
  let _ : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hγ
  let v : ℕ := γ.valuation
  let b : ZMod (p ^ M) := PadicInt.toZModPow M η * PadicInt.toZModPow M (u : ℤ_[p])
  have hM_sub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hγ_eq : η * γ = η * (u : ℤ_[p]) * (p : ℤ_[p]) ^ v := by
    calc η * γ = η * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ v) := by rw [← PadicInt.unitCoeff_spec hγ]
      _ = η * (u : ℤ_[p]) * (p : ℤ_[p]) ^ v := (mul_assoc _ _ _).symm
  have hmod : PadicInt.toZModPow M (η * γ) = ((b.val * p ^ v : ℕ) : ZMod (p ^ M)) := by
    rw [hγ_eq, map_mul, map_mul, map_pow, map_natCast]
    change b * (p : ZMod (p ^ M)) ^ v = ((b.val * p ^ v : ℕ) : ZMod (p ^ M))
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [padicWeylCesaro1D_def, hM_sub]
  dsimp only [weylModAvg, weylModTerm]
  have hcast_M : ((M - 1 : ℕ) + 1 : ℂ) = (M : ℂ) := by exact_mod_cast hM_sub
  rw [hcast_M]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact congrArg (fourier 1) (appr_div_pow_coe_addCircle_eq_of_toZModPow
    (Nat.succ_le_of_lt (Finset.mem_range.mp hn)) hmod)

private lemma fourier_one_mul_conj_real (x y : ℝ) :
    fourier 1 (x : AddCircle (1 : ℝ)) *
      (starRingEnd ℂ) (fourier 1 (y : AddCircle (1 : ℝ))) =
      fourier 1 ((x - y : ℝ) : AddCircle (1 : ℝ)) := by
  have hmk : (x : AddCircle (1 : ℝ)) + -(y : AddCircle (1 : ℝ)) =
      ((x - y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add, sub_eq_add_neg]
  rw [fourier_one, fourier_one, fourier_one, ← Circle.coe_inv_eq_conj,
    ← AddCircle.toCircle_neg, ← Circle.coe_mul, ← AddCircle.toCircle_add, hmk]

private lemma fourier_one_nat_mul_real (j : ℕ) (t : ℝ) :
    fourier 1 (((j : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) =
      (fourier 1 (t : AddCircle (1 : ℝ))) ^ j := by
  have hsmul : (((j : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) = j • (t : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hsmul, fourier_one, fourier_one, AddCircle.toCircle_nsmul, Circle.coe_pow]

private lemma fourier_one_ne_one_of_pos_of_lt {C Q : ℕ} (hC_pos : 0 < C) (hCQ : C < Q) :
    fourier 1 (((C : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) ≠ 1 := by
  intro heq
  rw [fourier_one] at heq
  have hcirc : AddCircle.toCircle (((C : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 1 :=
    Subtype.ext heq
  rw [← AddCircle.toCircle_zero (T := (1 : ℝ))] at hcirc
  have hzero : (((C : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    AddCircle.injective_toCircle one_ne_zero hcirc
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  rw [zsmul_eq_mul, mul_one] at hm
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hC_pos.trans hCQ)
  have hgt0 : (0 : ℝ) < (C : ℝ) / (Q : ℝ) := div_pos (by exact_mod_cast hC_pos) hQ_pos
  have hlt1 : (C : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQ_pos).mpr (by exact_mod_cast hCQ)
  rw [← hm] at hgt0 hlt1
  have hm_gt : (0 : ℤ) < m := Int.cast_pos.mp hgt0
  have hm_lt : m < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_weylModTerm_mul_conj_of_lt {p : ℕ} [hp : Fact p.Prime]
    {v M n₁ n₂ : ℕ} (hv₁ : v ≤ n₁) (hlt : n₁ < n₂) (hn₂ : n₂ < M) :
    ∑ j ∈ Finset.range (p ^ M),
      weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) = 0 := by
  let r₁ : ℕ := n₁ + 1 - v
  let r₂ : ℕ := n₂ + 1 - v
  have hr₁_add : r₁ + v = n₁ + 1 := Nat.sub_add_cancel (by omega)
  have hr₂_add : r₂ + v = n₂ + 1 := Nat.sub_add_cancel (by omega)
  have hr_lt : r₁ < r₂ := by omega
  have hr₂_le_M : r₂ ≤ M := by omega
  have hp_gt1 : 1 < p ^ (r₂ - r₁) := Nat.one_lt_pow (by omega) hp.out.one_lt
  let C : ℕ := p ^ (r₂ - r₁) - 1
  have hC_pos : 0 < C := Nat.sub_pos_of_lt hp_gt1
  have hC_lt : C < p ^ r₂ :=
    (Nat.sub_lt (pow_pos hp.out.pos _) zero_lt_one).trans_le
      (Nat.pow_le_pow_right hp.out.pos (by omega))
  let t : ℝ := (C : ℝ) / ((p : ℝ) ^ r₂)
  let ζ : ℂ := fourier 1 (t : AddCircle (1 : ℝ))
  have hp_real_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hterm : ∀ j : ℕ,
      weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) = ζ ^ j := by
    intro j
    dsimp only [weylModTerm, ζ]
    rw [fourier_one_mul_conj_real, ← fourier_one_nat_mul_real]
    congr 2
    have hcast_C : (C : ℝ) = (p : ℝ) ^ (r₂ - r₁) - 1 := by
      dsimp only [C]
      rw [Nat.cast_sub hp_gt1.le, Nat.cast_pow, Nat.cast_one]
    have hpow₁ : (p : ℝ) ^ (n₁ + 1) = (p : ℝ) ^ r₁ * (p : ℝ) ^ v := by rw [← hr₁_add, pow_add]
    have hpow₂ : (p : ℝ) ^ (n₂ + 1) = (p : ℝ) ^ r₂ * (p : ℝ) ^ v := by rw [← hr₂_add, pow_add]
    have hpow_diff : (p : ℝ) ^ (r₂ - r₁) * (p : ℝ) ^ r₁ = (p : ℝ) ^ r₂ := by
      rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
    have hpv_ne : (p : ℝ) ^ v ≠ 0 := pow_ne_zero v hp_real_ne
    have hpr₁_ne : (p : ℝ) ^ r₁ ≠ 0 := pow_ne_zero r₁ hp_real_ne
    have hpr₂_ne : (p : ℝ) ^ r₂ ≠ 0 := pow_ne_zero r₂ hp_real_ne
    dsimp only [t]
    rw [Nat.cast_mul, Nat.cast_pow, hpow₁, hpow₂, hcast_C,
      mul_div_mul_right _ _ hpv_ne, mul_div_mul_right _ _ hpv_ne]
    calc (j : ℝ) / (p : ℝ) ^ r₁ - (j : ℝ) / (p : ℝ) ^ r₂
        = (j : ℝ) * (((p : ℝ) ^ r₂) / ((p : ℝ) ^ r₁ * (p : ℝ) ^ r₂) -
            ((p : ℝ) ^ r₁) / ((p : ℝ) ^ r₁ * (p : ℝ) ^ r₂)) := by
          rw [div_mul_cancel_right₀ hpr₂_ne, div_mul_cancel_left₀ hpr₁_ne]
          ring
      _ = (j : ℝ) * (((p : ℝ) ^ (r₂ - r₁) * (p : ℝ) ^ r₁ - (p : ℝ) ^ r₁) /
            ((p : ℝ) ^ r₁ * (p : ℝ) ^ r₂)) := by rw [hpow_diff, sub_div]
      _ = (j : ℝ) * ((((p : ℝ) ^ (r₂ - r₁) - 1) * (p : ℝ) ^ r₁) /
            ((p : ℝ) ^ r₂ * (p : ℝ) ^ r₁)) := by ring
      _ = (j : ℝ) * (((p : ℝ) ^ (r₂ - r₁) - 1) / (p : ℝ) ^ r₂) := by
          rw [mul_div_mul_right _ _ hpr₁_ne]
  have hζ_ne : ζ ≠ 1 := by
    dsimp only [ζ, t]
    rw [← Nat.cast_pow]
    exact fourier_one_ne_one_of_pos_of_lt hC_pos hC_lt
  have hζ_pow : ζ ^ (p ^ M) = 1 := by
    dsimp only [ζ]
    rw [← fourier_one_nat_mul_real]
    have hzero : (((p ^ M : ℕ) : ℝ) * t : AddCircle (1 : ℝ)) = (0 : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zero]
      refine addCircle_mk_eq_of_sub_eq_int (q := ((p ^ (M - r₂) * C : ℕ) : ℤ)) ?_
      dsimp only [t]
      have hpow_M : (p : ℝ) ^ M = (p : ℝ) ^ (M - r₂) * (p : ℝ) ^ r₂ := by
        rw [← pow_add, Nat.sub_add_cancel hr₂_le_M]
      have hpr₂_ne : (p : ℝ) ^ r₂ ≠ 0 := pow_ne_zero r₂ hp_real_ne
      rw [sub_zero, Nat.cast_pow, hpow_M, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
        mul_div_assoc', mul_right_comm ((p : ℝ) ^ (M - r₂)) ((p : ℝ) ^ r₂) (C : ℝ),
        mul_div_cancel_right₀ _ hpr₂_ne]
    rw [hzero, fourier_eval_zero]
  simp_rw [hterm]
  have hgeom := geom_sum_mul ζ (p ^ M)
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma sum_weylModTerm_mul_conj_of_ne {p : ℕ} [hp : Fact p.Prime]
    {v M n₁ n₂ : ℕ} (hv₁ : v ≤ n₁) (hv₂ : v ≤ n₂) (hn₁ : n₁ < M) (hn₂ : n₂ < M)
    (hne : n₁ ≠ n₂) :
    ∑ j ∈ Finset.range (p ^ M),
      weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact sum_weylModTerm_mul_conj_of_lt hv₁ hlt hn₂
  · have hswap := congrArg (starRingEnd ℂ) (sum_weylModTerm_mul_conj_of_lt (p := p) hv₂ hgt hn₁)
    rw [map_zero, map_sum] at hswap
    refine Eq.trans ?_ hswap
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma sum_zmod_eq_sum_range {K : ℕ} [NeZero K] {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) :
    ∑ b : ZMod K, f b.val = ∑ j ∈ Finset.range K, f j := by
  refine Finset.sum_bij (fun b _ ↦ b.val) (fun b _ ↦ Finset.mem_range.mpr (ZMod.val_lt b))
    (fun _ _ _ _ hval ↦ ZMod.val_injective K hval) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(j : ZMod K), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma sum_zmod_norm_sq_weylModTail_le {p : ℕ} [hp : Fact p.Prime] (v M : ℕ) :
    ∑ b : ZMod (p ^ M), ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2 ≤
      (M : ℝ) * ((p : ℝ) ^ M) := by
  let _ : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  have hre_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum_range : ∑ b : ZMod (p ^ M), ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2 =
      (∑ n₁ ∈ Finset.Ico v M, ∑ n₂ ∈ Finset.Ico v M, ∑ j ∈ Finset.range (p ^ M),
        weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂)).re := by
    rw [sum_zmod_eq_sum_range (fun j ↦ ‖∑ n ∈ Finset.Ico v M, weylModTerm p v j n‖ ^ 2)]
    simp_rw [hre_sq, map_sum, Finset.sum_mul_sum, ← complex_re_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hinner : ∀ n₁ ∈ Finset.Ico v M, ∀ n₂ ∈ Finset.Ico v M,
      ∑ j ∈ Finset.range (p ^ M),
        weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) =
        if n₁ = n₂ then ((p ^ M : ℕ) : ℂ) else 0 := by
    intro n₁ hn₁ n₂ hn₂
    by_cases hne : n₁ = n₂
    · subst hne
      simp only [↓reduceIte]
      have hdiag : ∀ j : ℕ,
          weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₁) = 1 := fun j ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [weylModTerm]
        rw [fourier_one_norm, one_pow, Complex.ofReal_one]
      simp_rw [hdiag]
      simp
    · simp only [hne, ↓reduceIte]
      exact sum_weylModTerm_mul_conj_of_ne (Finset.mem_Ico.mp hn₁).1 (Finset.mem_Ico.mp hn₂).1
        (Finset.mem_Ico.mp hn₁).2 (Finset.mem_Ico.mp hn₂).2 hne
  have hcomplex_eval : ∑ n₁ ∈ Finset.Ico v M, ∑ n₂ ∈ Finset.Ico v M, ∑ j ∈ Finset.range (p ^ M),
      weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) =
      (((Finset.Ico v M).card * p ^ M : ℕ) : ℂ) := by
    have hstep : ∀ n₁ ∈ Finset.Ico v M, ∑ n₂ ∈ Finset.Ico v M, ∑ j ∈ Finset.range (p ^ M),
        weylModTerm p v j n₁ * (starRingEnd ℂ) (weylModTerm p v j n₂) = ((p ^ M : ℕ) : ℂ) :=
      fun n₁ hn₁ ↦ by
        rw [Finset.sum_congr rfl (hinner n₁ hn₁)]
        simp [hn₁]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  rw [hsum_range, hcomplex_eval, Complex.natCast_re, Nat.cast_mul, Nat.cast_pow]
  have hcard : ((Finset.Ico v M).card : ℝ) ≤ (M : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le M v
  gcongr

private lemma sum_zmod_norm_sq_weylModAvg_le {p : ℕ} [hp : Fact p.Prime]
    (v : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ b : ZMod (p ^ M), ‖weylModAvg p v M b‖ ^ 2 ≤
      ((p : ℝ) ^ M) * ((2 * (v : ℝ) ^ 2 + 2 * (M : ℝ)) / ((M : ℝ) ^ 2)) := by
  let _ : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  have hpointwise : ∀ b : ZMod (p ^ M), ‖weylModAvg p v M b‖ ^ 2 ≤
      ((M : ℝ) ^ 2)⁻¹ *
        (2 * (v : ℝ) ^ 2 + 2 * ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2) := by
    intro b
    dsimp only [weylModAvg]
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    gcongr
    have hsplit : ∑ n ∈ Finset.range M, weylModTerm p v b.val n =
        (∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n) +
          ∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n := by
      rcases le_total v M with hvM | hMv
      · rw [min_eq_left hvM, Finset.sum_range_add_sum_Ico _ hvM]
      · rw [min_eq_right hMv, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    rw [hsplit]
    have hpre_le : ‖∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n‖ ≤ (v : ℝ) := by
      calc ‖∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n‖
          ≤ ∑ n ∈ Finset.range (min v M), ‖weylModTerm p v b.val n‖ := norm_sum_le _ _
        _ = (min v M : ℝ) := by
            dsimp only [weylModTerm]
            simp_rw [fourier_one_norm]
            simp
        _ ≤ (v : ℝ) := by exact_mod_cast min_le_left v M
    set X : ℝ := ‖∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n‖
    set Y : ℝ := ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖
    have hX0 : 0 ≤ X := norm_nonneg _
    have htri : ‖(∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n) +
        ∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ≤ X + Y := norm_add_le _ _
    have hX_sq : X ^ 2 ≤ (v : ℝ) ^ 2 := sq_le_sq' (by linarith) hpre_le
    calc ‖(∑ n ∈ Finset.range (min v M), weylModTerm p v b.val n) +
            ∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2
        ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
      _ ≤ 2 * (v : ℝ) ^ 2 + 2 * Y ^ 2 := by linarith
  calc ∑ b : ZMod (p ^ M), ‖weylModAvg p v M b‖ ^ 2
      ≤ ∑ b : ZMod (p ^ M), ((M : ℝ) ^ 2)⁻¹ *
          (2 * (v : ℝ) ^ 2 + 2 * ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2) :=
        Finset.sum_le_sum fun b _ ↦ hpointwise b
    _ = ((M : ℝ) ^ 2)⁻¹ * ((∑ _b : ZMod (p ^ M), 2 * (v : ℝ) ^ 2) +
          2 * ∑ b : ZMod (p ^ M), ‖∑ n ∈ Finset.Ico v M, weylModTerm p v b.val n‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum (a := (2 : ℝ))]
    _ ≤ ((M : ℝ) ^ 2)⁻¹ *
          (((p : ℝ) ^ M) * (2 * (v : ℝ) ^ 2) + 2 * ((M : ℝ) * ((p : ℝ) ^ M))) := by
        have hconst : (∑ _b : ZMod (p ^ M), 2 * (v : ℝ) ^ 2) =
            ((p : ℝ) ^ M) * (2 * (v : ℝ) ^ 2) := by simp [ZMod.card]
        rw [hconst]
        gcongr
        exact sum_zmod_norm_sq_weylModTail_le v M
    _ = ((p : ℝ) ^ M) * ((2 * (v : ℝ) ^ 2 + 2 * (M : ℝ)) / ((M : ℝ) ^ 2)) := by ring

/-- Mean-square $L^2(\mu_p)$ bound for one-dimensional $p$-adic Weyl Cesàro averages: for any
nonzero $\gamma \in \mathbb{Z}_p$ of valuation $v = v_p(\gamma)$ and any $M \ge 1$, the Haar
integral of $\|W_{p, M - 1}(\eta \gamma)\|^2$ is at most $(2v^2 + 2M)/M^2$. -/
theorem lintegral_norm_sq_padicWeylCesaro1D_mul_le (p : ℕ) [hp : Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {γ : ℤ_[p]} (hγ : γ ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    ∫⁻ η, ENNReal.ofReal (‖padicWeylCesaro1D p (η * γ) (M - 1)‖ ^ 2) ∂(padicIntHaar p) ≤
      ENNReal.ofReal ((2 * (γ.valuation : ℝ) ^ 2 + 2 * (M : ℝ)) / ((M : ℝ) ^ 2)) := by
  let _ : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  let uMod : (ZMod (p ^ M))ˣ := Units.map (PadicInt.toZModPow M).toMonoidHom (PadicInt.unitCoeff hγ)
  let mulEquiv : ZMod (p ^ M) ≃ ZMod (p ^ M) :=
    { toFun := fun a ↦ a * (uMod : ZMod (p ^ M))
      invFun := fun b ↦ b * ((uMod⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
      left_inv := fun a ↦ by simp [mul_assoc]
      right_inv := fun b ↦ by simp [mul_assoc] }
  let g : ZMod (p ^ M) → ℝ≥0∞ :=
    fun a ↦ ENNReal.ofReal (‖weylModAvg p γ.valuation M (mulEquiv a)‖ ^ 2)
  have hfun : (fun η : ℤ_[p] ↦ ENNReal.ofReal (‖padicWeylCesaro1D p (η * γ) (M - 1)‖ ^ 2)) =
      fun η : ℤ_[p] ↦ g (PadicInt.toZModPow M η) := by
    ext η
    dsimp only [g, mulEquiv, uMod]
    rw [padicWeylCesaro1D_mul_eq_weylModAvg hγ hM η]
    rfl
  have hreindex : ∑ a : ZMod (p ^ M), g a =
      ∑ b : ZMod (p ^ M), ENNReal.ofReal (‖weylModAvg p γ.valuation M b‖ ^ 2) :=
    Equiv.sum_comp mulEquiv (fun b ↦ ENNReal.ofReal (‖weylModAvg p γ.valuation M b‖ ^ 2))
  have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (Nat.cast_pos.mpr hp.out.pos) M
  have hpM_inv : ((p : ℝ≥0∞) ^ M)⁻¹ = ENNReal.ofReal (((p : ℝ) ^ M)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hpM_pos]
    congr 1
    norm_cast
  rw [hfun, lintegral_padicIntHaar_comp_toZModPow, hreindex,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hpM_inv,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpM_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((p : ℝ) ^ M)⁻¹ * ∑ b : ZMod (p ^ M), ‖weylModAvg p γ.valuation M b‖ ^ 2
      ≤ ((p : ℝ) ^ M)⁻¹ * (((p : ℝ) ^ M) *
          ((2 * (γ.valuation : ℝ) ^ 2 + 2 * (M : ℝ)) / ((M : ℝ) ^ 2))) := by
        gcongr
        exact sum_zmod_norm_sq_weylModAvg_le γ.valuation hM
    _ = (2 * (γ.valuation : ℝ) ^ 2 + 2 * (M : ℝ)) / ((M : ℝ) ^ 2) :=
        inv_mul_cancel_left₀ hpM_pos.ne' _

/-- Borel--Cantelli almost-everywhere $1$-dimensional $p$-adic Weyl decay: for any nonzero
$\gamma \in \mathbb{Z}_p$, $\lim_{N \to \infty} W_{p, N}(\eta \gamma) = 0$ holds for
`padicIntHaar p`-almost every $\eta \in \mathbb{Z}_p$. -/
theorem ae_tendsto_padicWeylCesaro1D_mul (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {γ : ℤ_[p]} (hγ : γ ≠ 0) :
    ∀ᵐ η ∂(padicIntHaar p), Tendsto (padicWeylCesaro1D p (η * γ)) atTop (nhds 0) := by
  let v : ℕ := γ.valuation
  let M : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
  let f : ℕ → ℤ_[p] → ℝ≥0∞ :=
    fun k η ↦ ENNReal.ofReal (‖padicWeylCesaro1D p (η * γ) (M k - 1)‖ ^ 2)
  let E : ℕ → ℕ → Set ℤ_[p] :=
    fun m k ↦ {η : ℤ_[p] | (m + 1 : ℝ)⁻¹ ≤ ‖padicWeylCesaro1D p (η * γ) (M k - 1)‖}
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦ by
    have hcont : Continuous (fun η : ℤ_[p] ↦ padicWeylCesaro1D p (η * γ) (M k - 1)) :=
      (continuous_padicWeylCesaro1D p (M k - 1)).comp (continuous_id.mul continuous_const)
    exact ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).comp hcont).measurable
  have hae_each : ∀ m : ℕ, ∀ᵐ η ∂(padicIntHaar p), ∀ᶠ k in atTop, η ∉ E m k := by
    intro m
    refine ae_eventually_notMem ?_
    let C : ℝ := ((m + 1 : ℝ) ^ 2) * (2 * (v : ℝ) ^ 2 + 2)
    have hbound : ∀ k : ℕ,
        padicIntHaar p (E m k) ≤ ENNReal.ofReal (C * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
      intro k
      have hMk : 1 ≤ M k := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      let ε_sq : ℝ := ((m + 1 : ℝ) ^ 2)⁻¹
      have hsub : E m k ⊆ {η : ℤ_[p] | ENNReal.ofReal ε_sq ≤ f k η} := by
        intro η hη
        simp only [E, Set.mem_ofPred_eq] at hη
        simp only [f, Set.mem_ofPred_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [ε_sq]
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hη 2
      have hmarkov : ENNReal.ofReal ε_sq * padicIntHaar p (E m k) ≤
          ENNReal.ofReal ((2 * (v : ℝ) ^ 2 + 2) * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
        calc ENNReal.ofReal ε_sq * padicIntHaar p (E m k)
            ≤ ENNReal.ofReal ε_sq * padicIntHaar p {η | ENNReal.ofReal ε_sq ≤ f k η} := by gcongr
          _ ≤ ∫⁻ η, f k η ∂(padicIntHaar p) :=
              mul_meas_ge_le_lintegral₀ (hf_meas k).aemeasurable (ENNReal.ofReal ε_sq)
          _ ≤ ENNReal.ofReal ((2 * (v : ℝ) ^ 2 + 2 * (M k : ℝ)) / ((M k : ℝ) ^ 2)) :=
              lintegral_norm_sq_padicWeylCesaro1D_mul_le p hγ hMk
          _ ≤ ENNReal.ofReal ((2 * (v : ℝ) ^ 2 + 2) * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hMk_cast : (M k : ℝ) = (k + 1 : ℝ) ^ 2 := by
                dsimp only [M]
                push_cast
                rfl
              have hsq_pos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
              rw [hMk_cast]
              calc (2 * (v : ℝ) ^ 2 + 2 * ((k + 1 : ℝ) ^ 2)) / (((k + 1 : ℝ) ^ 2) ^ 2)
                  ≤ ((2 * (v : ℝ) ^ 2 + 2) * ((k + 1 : ℝ) ^ 2)) /
                      (((k + 1 : ℝ) ^ 2) * ((k + 1 : ℝ) ^ 2)) := by
                    rw [sq ((k + 1 : ℝ) ^ 2)]
                    gcongr
                    have hsq_ge1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
                      nlinarith [show (1 : ℝ) ≤ (k + 1 : ℝ) by linarith]
                    nlinarith [sq_nonneg (v : ℝ)]
                _ = (2 * (v : ℝ) ^ 2 + 2) / ((k + 1 : ℝ) ^ 2) :=
                    mul_div_mul_right _ _ hsq_pos.ne'
                _ = (2 * (v : ℝ) ^ 2 + 2) * (((k + 1 : ℝ) ^ 2)⁻¹) := div_eq_mul_inv _ _
      have hcancel : ENNReal.ofReal ((m + 1 : ℝ) ^ 2) * ENNReal.ofReal ε_sq = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        dsimp only [ε_sq]
        rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      calc padicIntHaar p (E m k)
          = (ENNReal.ofReal ((m + 1 : ℝ) ^ 2) * ENNReal.ofReal ε_sq) *
              padicIntHaar p (E m k) := by rw [hcancel, one_mul]
        _ = ENNReal.ofReal ((m + 1 : ℝ) ^ 2) *
              (ENNReal.ofReal ε_sq * padicIntHaar p (E m k)) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal ((m + 1 : ℝ) ^ 2) *
              ENNReal.ofReal ((2 * (v : ℝ) ^ 2 + 2) * (((k + 1 : ℝ) ^ 2)⁻¹)) := by gcongr
        _ = ENNReal.ofReal (C * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            dsimp only [C]
            ring_nf
    have hsum_real : Summable (fun k : ℕ ↦ C * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
      have hp2_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
      have hp2_cast :
          (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) = fun k : ℕ ↦ (((k + 1 : ℝ) ^ 2)⁻¹) := by
        ext k
        push_cast
        rfl
      rw [hp2_cast] at hp2_shift
      exact hp2_shift.mul_left C
    have htsum_lt_top : ∑' k : ℕ, padicIntHaar p (E m k) ≤
        ENNReal.ofReal (∑' k : ℕ, C * (((k + 1 : ℝ) ^ 2)⁻¹)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact tsum_le_tsum hbound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_lt_top
  filter_upwards [ae_all_iff.mpr hae_each] with η hη
  have hsq : Tendsto (fun k : ℕ ↦ (((k + 1) ^ 2 : ℂ))⁻¹ * ∑ n ∈ Finset.range ((k + 1) ^ 2),
      fourier 1 (((((η * γ).appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ)))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    rw [one_div] at hm
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hη m)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hnot : η ∉ E m k := hK k hk
    simp only [E, Set.mem_ofPred_eq, not_le] at hnot
    have hMk_sub : M k - 1 + 1 = (k + 1) ^ 2 :=
      Nat.sub_add_cancel (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k))
    have heq_avg : padicWeylCesaro1D p (η * γ) (M k - 1) =
        (((k + 1) ^ 2 : ℂ))⁻¹ * ∑ n ∈ Finset.range ((k + 1) ^ 2),
          fourier 1
            (((((η * γ).appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [padicWeylCesaro1D_def, hMk_sub]
      congr 2
      exact_mod_cast hMk_sub
    rw [dist_zero_right, ← heq_avg]
    exact hnot.trans hm
  exact tendsto_cesaro_of_sq_subseq (fun _ ↦ (fourier_one_norm _).le) hsq

/-- Simultaneous $\mu_p$-almost-everywhere $1$-dimensional $p$-adic Weyl decay along all nonzero
integral linear combinations of a $\mathbb{Z}$-linearly independent tuple $\beta \in
\mathbb{Z}_p^r$. -/
theorem ae_tendsto_padicWeylCesaro1D_linearCombination (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {r : ℕ} (β : Fin r → ℤ_[p])
    (hβ : LinearIndependent ℤ β) :
    ∀ᵐ η ∂(padicIntHaar p), ∀ m : Fin r → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p (∑ j, m j • (η * β j))) atTop (nhds 0) := by
  have hcomb_ne : ∀ m : {m : Fin r → ℤ // m ≠ 0}, (∑ j : Fin r, m.1 j • β j) ≠ 0 :=
    fun m hzero ↦ m.2 (funext (Fintype.linearIndependent_iff.mp hβ m.1 hzero))
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_tendsto_padicWeylCesaro1D_mul p (hcomb_ne m)] with
    η hη m hm
  have hfactor : (∑ j : Fin r, m j • (η * β j)) = η * ∑ j : Fin r, m j • β j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
  rw [hfactor]
  exact hη ⟨m, hm⟩

private lemma exists_unit_multiple_of_borel (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {r : ℕ} (β : Fin r → ℤ_[p])
    (hβ : LinearIndependent ℤ β) :
    ∃ η : ℤ_[p]ˣ, ∀ m : Fin r → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p (∑ j, m j • ((η : ℤ_[p]) * β j))) atTop (nhds 0) := by
  let P : ℤ_[p] → Prop := fun u ↦ ∀ m : Fin r → ℤ, m ≠ 0 →
    Tendsto (padicWeylCesaro1D p (∑ j, m j • (u * β j))) atTop (nhds 0)
  have hnull : padicIntHaar p {u : ℤ_[p] | ¬ P u} = 0 :=
    mem_ae_iff.mp (ae_tendsto_padicWeylCesaro1D_linearCombination p β hβ)
  have hpos : 0 < padicIntHaar p {u : ℤ_[p] | IsUnit u} := padicIntHaar_isUnit_pos p
  have hnonempty : ({u : ℤ_[p] | IsUnit u ∧ P u}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : {u : ℤ_[p] | IsUnit u} ⊆ {u : ℤ_[p] | ¬ P u} := by
      intro u hu hPu
      have hmem : u ∈ ({w : ℤ_[p] | IsUnit w ∧ P w}) := ⟨hu, hPu⟩
      rw [hempty] at hmem
      exact Set.notMem_empty u hmem
    exact lt_irrefl (0 : ℝ≥0∞) (hpos.trans_le ((measure_mono hsub).trans (le_of_eq hnull)))
  obtain ⟨u₀, hu₀_unit, hu₀_P⟩ := hnonempty
  exact ⟨hu₀_unit.unit, by simpa only [IsUnit.unit_spec] using hu₀_P⟩

/-- **Ferrero--Washington Unit-Multiple Normality Theorem**: for every prime $p$ and every
$\mathbb{Z}$-linearly independent tuple $\beta = (\beta_0, \dots, \beta_{r-1}) \in \mathbb{Z}_p^r$,
there exists a $p$-adic unit $\eta \in \mathbb{Z}_p^\times$ such that every nonzero integral linear
combination $\sum_{j=0}^{r-1} m_j (\eta \beta_j)$ ($m \in \mathbb{Z}^r \setminus \{0\}$) has
vanishing one-dimensional $p$-adic Weyl Cesàro limit as $N \to \infty$. -/
theorem exists_unit_multiple_padicWeylCesaro1D_tendsto_zero (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β) :
    ∃ η : ℤ_[p]ˣ, ∀ m : Fin r → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p (∑ j, m j • ((η : ℤ_[p]) * β j))) atTop (nhds 0) :=
  @exists_unit_multiple_of_borel p _ (borel ℤ_[p]) (@BorelSpace.mk ℤ_[p] _ (borel ℤ_[p]) rfl)
    r β hβ

/-- Converse to `exists_unit_multiple_padicWeylCesaro1D_tendsto_zero`: if some unit $\eta \in
\mathbb{Z}_p^\times$ has vanishing one-dimensional $p$-adic Weyl Cesàro limits along all nonzero
integral combinations $m \in \mathbb{Z}^r \setminus \{0\}$, then $\beta$ is $\mathbb{Z}$-linearly
independent. -/
theorem linearIndependent_int_of_unit_multiple_weyl_tendsto (p : ℕ) [Fact p.Prime]
    {r : ℕ} {β : Fin r → ℤ_[p]}
    (h : ∃ η : ℤ_[p]ˣ, ∀ m : Fin r → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p (∑ j, m j • ((η : ℤ_[p]) * β j))) atTop (nhds 0)) :
    LinearIndependent ℤ β := by
  obtain ⟨η, hη⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro m hm_zero
  by_contra hnot
  have hcomb_zero : (∑ j : Fin r, m j • ((η : ℤ_[p]) * β j)) = 0 := by
    calc (∑ j : Fin r, m j • ((η : ℤ_[p]) * β j))
        = (η : ℤ_[p]) * ∑ j : Fin r, m j • β j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
      _ = 0 := by rw [hm_zero, mul_zero]
  have htend0 := hη m (fun h0 ↦ hnot fun i ↦ congrFun h0 i)
  rw [hcomb_zero] at htend0
  have htend1 : Tendsto (padicWeylCesaro1D p 0) atTop (nhds (1 : ℂ)) := by
    rw [show padicWeylCesaro1D p 0 = fun _ ↦ (1 : ℂ) from funext (padicWeylCesaro1D_zero p)]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

/-- Exact characterization: a finite tuple $\beta \in \mathbb{Z}_p^r$ admits a jointly normal unit
multiplier $\eta \in \mathbb{Z}_p^\times$ if and only if $\beta$ is linearly independent over
$\mathbb{Z}$. -/
theorem exists_unit_multiple_padicWeylCesaro1D_iff (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) :
    (∃ η : ℤ_[p]ˣ, ∀ m : Fin r → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p (∑ j, m j • ((η : ℤ_[p]) * β j))) atTop (nhds 0)) ↔
      LinearIndependent ℤ β :=
  ⟨linearIndependent_int_of_unit_multiple_weyl_tendsto p,
    exists_unit_multiple_padicWeylCesaro1D_tendsto_zero p β⟩

end PadicWeylBorelCantelli

/-! ### 4. Concrete $\mathbb{Z}$-Independent Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Rank-$1$ non-vacuity witness: the singleton tuple $![1] \colon \mathrm{Fin}\,1 \to \mathbb{Z}_p$
is linearly independent over $\mathbb{Z}$. -/
theorem linearIndependent_int_singleton_one (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℤ (![(1 : ℤ_[p])] : Fin 1 → ℤ_[p]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, zsmul_one, Int.cast_eq_zero] at hg
  exact Subsingleton.elim i 0 ▸ hg

/-- Rank-$1$ unit normality witness: for every prime $p$, there exists a $p$-adic unit
$\eta \in \mathbb{Z}_p^\times$ such that $\lim_{N \to \infty} W_{p, N}(\eta) = 0$. -/
theorem exists_unit_padicWeylCesaro1D_tendsto_zero (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ, Tendsto (padicWeylCesaro1D p (η : ℤ_[p])) atTop (nhds 0) := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_padicWeylCesaro1D_tendsto_zero p
    (![(1 : ℤ_[p])] : Fin 1 → ℤ_[p]) (linearIndependent_int_singleton_one p)
  have hm_ne : (![(1 : ℤ)] : Fin 1 → ℤ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  exact ⟨η, by
    simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, mul_one] using
      hη (![(1 : ℤ)] : Fin 1 → ℤ) hm_ne⟩

/-- Any $p$-adic integer $\alpha \in \mathbb{Z}_p$ whose coercion into $\mathbb{Q}_p$ is irrational
(outside the image of $\mathbb{Q} \hookrightarrow \mathbb{Q}_p$) forms a $\mathbb{Z}$-linearly
independent pair $![1, \alpha] \in \mathbb{Z}_p^2$ together with $1$. -/
theorem linearIndependent_int_pair_one_of_irrational (p : ℕ) [Fact p.Prime]
    {α : ℤ_[p]} (hα : ((α : ℤ_[p]) : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p])) :
    LinearIndependent ℤ (![(1 : ℤ_[p]), α] : Fin 2 → ℤ_[p]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    zsmul_one, zsmul_eq_mul] at hg
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    have hcoe := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hg
    simp only [PadicInt.coe_add, PadicInt.coe_intCast, PadicInt.coe_mul, PadicInt.coe_zero] at hcoe
    have hg1_qp_ne : ((g 1 : ℤ) : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hg1_ne
    have hrat_eq : ((α : ℤ_[p]) : ℚ_[p]) = ((-(g 0 : ℚ) / (g 1 : ℚ) : ℚ) : ℚ_[p]) := by
      apply mul_left_cancel₀ hg1_qp_ne
      have hmul : ((g 1 : ℤ) : ℚ_[p]) * ((α : ℤ_[p]) : ℚ_[p]) = -((g 0 : ℤ) : ℚ_[p]) := by
        linear_combination hcoe
      rw [hmul, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
        mul_div_cancel₀ _ hg1_qp_ne]
    exact hα ⟨-(g 0 : ℚ) / (g 1 : ℚ), hrat_eq.symm⟩
  have hg0 : g 0 = 0 := by
    rw [hg1, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hg
    exact hg
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Concrete rank-$2$ witness in $\mathbb{Z}_p$: the pair $![1, \lambda_p]$ formed by $1$ and the
lacunary triangular series $\lambda_p = \sum_{k=0}^{\infty} p^{k(k+1)/2} \in \mathbb{Z}_p$ is
linearly independent over $\mathbb{Z}$. -/
theorem linearIndependent_int_one_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℤ (![(1 : ℤ_[p]), PadicInt.lacunaryTriangular p] : Fin 2 → ℤ_[p]) :=
  linearIndependent_int_pair_one_of_irrational p
    (PadicInt.coe_lacunaryTriangular_notMem_range_ratCast (p := p))

/-- Concrete rank-$2$ joint normality witness: for every prime $p$, there exists a $p$-adic unit
$\eta \in \mathbb{Z}_p^\times$ such that $W_{p, N}(m_0 \eta + m_1 \eta \lambda_p) \to 0$ for every
nonzero pair $(m_0, m_1) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$, where $\lambda_p$ is the lacunary
triangular series `PadicInt.lacunaryTriangular p`. -/
theorem exists_unit_multiple_one_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ, ∀ m : Fin 2 → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p
        (m 0 • (η : ℤ_[p]) + m 1 • ((η : ℤ_[p]) * PadicInt.lacunaryTriangular p)))
        atTop (nhds 0) := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_padicWeylCesaro1D_tendsto_zero p
    (![(1 : ℤ_[p]), PadicInt.lacunaryTriangular p] : Fin 2 → ℤ_[p])
    (linearIndependent_int_one_lacunaryTriangular p)
  exact ⟨η, fun m hm ↦ by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] using hη m hm⟩

/-- For every natural number $d \in \mathbb{N} \subseteq \mathbb{Z}_p$, the one-dimensional $p$-adic
Weyl Cesàro average converges to $1$ as $N \to \infty$. -/
theorem tendsto_padicWeylCesaro1D_natCast (p : ℕ) [hp : Fact p.Prime] (d : ℕ) :
    Tendsto (padicWeylCesaro1D p (d : ℤ_[p])) atTop (nhds 1) := by
  let z : ℕ → ℂ := fun n ↦
    fourier 1 (((((d : ℤ_[p]).appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ))
  have hz_lim : Tendsto z atTop (nhds 1) := by
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hdiv : Tendsto (fun n : ℕ ↦ (d : ℝ) / ((p : ℝ) ^ (n + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt hp_gt1).comp (tendsto_add_atTop_nat 1))
    have hcont : Continuous (fun t : ℝ ↦ fourier 1 (t : AddCircle (1 : ℝ))) :=
      (fourier 1).continuous.comp continuous_quotient_mk'
    have hlim0 : Tendsto
        (fun n : ℕ ↦ fourier 1 (((d : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ)))
        atTop (nhds 1) := by
      have h0 : fourier 1 ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
        rw [QuotientAddGroup.mk_zero, fourier_eval_zero]
      rw [← h0]
      exact (hcont.tendsto 0).comp hdiv
    refine hlim0.congr' (eventually_atTop.mpr ⟨d, fun n hn ↦ ?_⟩)
    have hd_lt : d < p ^ (n + 1) := (Nat.lt_succ_of_le hn).trans (Nat.lt_pow_self hp.out.one_lt)
    have happr : (d : ℤ_[p]).appr (n + 1) = d := by
      rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hd_lt]
    dsimp only [z]
    rw [happr]
  exact tendsto_cesaro_of_tendsto hz_lim

/-- No natural number $d \in \mathbb{N} \subseteq \mathbb{Z}_p$ has vanishing one-dimensional
$p$-adic Weyl Cesàro limit. -/
theorem not_tendsto_padicWeylCesaro1D_natCast_zero (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ¬ Tendsto (padicWeylCesaro1D p (d : ℤ_[p])) atTop (nhds 0) := fun h0 ↦
  one_ne_zero (tendsto_nhds_unique (tendsto_padicWeylCesaro1D_natCast p d) h0)

/-- At $\gamma = 1 \in \mathbb{Z}_p$, $\lim_{N \to \infty} W_{p, N}(1) = 1$. -/
theorem tendsto_padicWeylCesaro1D_one (p : ℕ) [Fact p.Prime] :
    Tendsto (padicWeylCesaro1D p 1) atTop (nhds 1) := by
  simpa using tendsto_padicWeylCesaro1D_natCast p 1

/-- **Sharpness Counterexample 1** (necessity of passing to a generic unit $\eta \in
\mathbb{Z}_p^\times$): although $\beta = ![1]$ is $\mathbb{Z}$-linearly independent and $\eta = 1$
is a unit in $\mathbb{Z}_p^\times$, the Weyl Cesàro averages $W_{p, N}(1)$ do not converge to $0$.
-/
theorem not_tendsto_padicWeylCesaro1D_one_zero (p : ℕ) [Fact p.Prime] :
    ¬ Tendsto (padicWeylCesaro1D p 1) atTop (nhds 0) :=
  fun h0 ↦ one_ne_zero (tendsto_nhds_unique (tendsto_padicWeylCesaro1D_one p) h0)

/-- At $\gamma = 0 \in \mathbb{Z}_p$, the Weyl Cesàro averages $W_{p, N}(0) = 1$ do not converge
to $0$. -/
theorem not_tendsto_padicWeylCesaro1D_zero (p : ℕ) [Fact p.Prime] :
    ¬ Tendsto (padicWeylCesaro1D p 0) atTop (nhds 0) := by
  simpa using not_tendsto_padicWeylCesaro1D_natCast_zero p 0

/-- The pair $![1, 2] \in \mathbb{Z}_p^2$ is not linearly independent over $\mathbb{Z}$. -/
theorem not_linearIndependent_int_one_two (p : ℕ) [Fact p.Prime] :
    ¬ LinearIndependent ℤ (![(1 : ℤ_[p]), (2 : ℤ_[p])] : Fin 2 → ℤ_[p]) := by
  intro hlin
  have hrel : ∑ j : Fin 2, (![(2 : ℤ), (-1 : ℤ)] j) • (![(1 : ℤ_[p]), (2 : ℤ_[p])] j) = 0 := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have h0 := Fintype.linearIndependent_iff.mp hlin (![(2 : ℤ), (-1 : ℤ)] : Fin 2 → ℤ) hrel 0
  simp at h0

/-- **Sharpness Counterexample 2** (necessity of $\mathbb{Z}$-linear independence): for the
$\mathbb{Z}$-dependent pair $\beta = ![1, 2] \in \mathbb{Z}_p^2$, *no* $p$-adic unit $\eta \in
\mathbb{Z}_p^\times$ satisfies $W_{p, N}(\sum_j m_j (\eta \beta_j)) \to 0$ for all nonzero
$m \in \mathbb{Z}^2 \setminus \{0\}$. -/
theorem not_exists_unit_multiple_one_two (p : ℕ) [Fact p.Prime] :
    ¬ ∃ η : ℤ_[p]ˣ, ∀ m : Fin 2 → ℤ, m ≠ 0 →
      Tendsto (padicWeylCesaro1D p
        (∑ j : Fin 2, m j • ((η : ℤ_[p]) * ![(1 : ℤ_[p]), (2 : ℤ_[p])] j))) atTop (nhds 0) :=
  fun hex ↦ not_linearIndependent_int_one_two p
    (linearIndependent_int_of_unit_multiple_weyl_tendsto p hex)

end WitnessesAndSharpness

end Iwasawa.WeylTorusEquidistribution
