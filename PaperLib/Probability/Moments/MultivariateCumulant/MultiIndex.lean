module

public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.Probability.Moments.MultivariateCumulant.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Index Joint Cumulants, Head-Augmented Cumulants, and Self-Product Cumulants

Develops the multi-index interface for combinatorial multivariate cumulants on `MultiIndex n`,
connecting `PaperLib.Data.Finset.MultiIndex` with
`PaperLib.Probability.Moments.MultivariateCumulant.Basic` and
`PaperLib.Probability.CentralLimitTheorem.JointCumulant`:

1. **Multi-index joint cumulants (`PaperLib.ProbabilityTheory.multiJointCumulant`)**: defined as
   `0` when `α = 0` and
   `jointCumulant Finset.univ (fun p : (i : Fin n) × Fin (α i) ↦ X p.1) μ` otherwise, together with
   single-coordinate reduction to `diagCumulant`, almost-everywhere congruence, pushforward and
   identical-distribution invariance, coordinatewise and uniform scaling, shift vanishing for
   constants, higher-order vanishing (`3 ≤ α.degree`) for `HasGaussianLaw` and
   `IsGaussianProcess` families, and vanishing under disjoint independent coordinate splits via
   `setCumulant_eq_zero_of_mul_disjoint`.
2. **Head-augmented multi-index cumulants
   (`PaperLib.ProbabilityTheory.withHeadMultiCumulant`)**: joint cumulants with one distinguished
   head variable `Y` paired with a multi-index family `(X, α)`, satisfying
   `withHeadMultiCumulant_zero`, multilinearity in both the head variable and `X`, identification
   `withHeadMultiCumulant α (X i₀) X μ = multiJointCumulant (α + Pi.single i₀ 1)`, and
   independence vanishing.
3. **Self-product multi-index cumulants
   (`PaperLib.ProbabilityTheory.selfProdMultiCumulant`)**: multi-index joint cumulants of
   `(i, ω) ↦ X i ω.1 * X i ω.2` under `μ.prod μ`, with degree-`2|α|` scaling, single-coordinate
   reduction, and congruence invariance.
4. **Rademacher fourth-order cumulant**: records
   `multiJointCumulant_four_id_rademacherMeasure` (`-2`).

## Main declarations

* `PaperLib.ProbabilityTheory.multiJointCumulant`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_def`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_zero`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_of_ne_zero`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_single`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_single_one`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_congr_ae`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_map`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_congr_identDistrib`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_const_mul`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_smul`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_neg`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_eq_zero_of_const`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_eq_zero_of_ae_const`.
* `PaperLib.ProbabilityTheory.IsGaussianProcess.multiJointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.multiJointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_eq_zero_of_indep`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_eq_zero_of_indepFun_pair`,
  `PaperLib.ProbabilityTheory.multiJointCumulant_eq_zero_of_iIndepFun`.
* `PaperLib.ProbabilityTheory.withHeadMultiCumulant`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_def`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_zero`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_congr_ae`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_const_mul`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_smul_left`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_smul_right`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_add_left`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_eq_multiJointCumulant_add`,
  `PaperLib.ProbabilityTheory.withHeadMultiCumulant_eq_zero_of_indep`.
* `PaperLib.ProbabilityTheory.selfProdMultiCumulant`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_def`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_zero`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_single_one`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_single`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_const_mul`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_smul`,
  `PaperLib.ProbabilityTheory.selfProdMultiCumulant_congr_ae`.
* `PaperLib.ProbabilityTheory.multiJointCumulant_four_id_rademacherMeasure`.

## References

* P. McCullagh, *Tensor Methods in Statistics*, Chapman and Hall/CRC, 2018,
  `doi:10.1201/9781351077118`.
* G. Peccati and M. S. Taqqu, *Wiener Chaos: Moments, Cumulants and Diagrams*, Springer, 2011,
  `doi:10.1007/978-88-470-1679-8`.
* T. P. Speed, *Cumulants and Partition Lattices*, Austral. J. Statist. **25** (1983), 378--388,
  `doi:10.1111/j.1467-842x.1983.tb00391.x`.
* V. P. Leonov and A. N. Shiryaev, *On a Method of Calculation of Semi-Invariants*, Theory
  Probab. Appl. **4** (1959), 319--329, `doi:10.1137/1104031`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multi-Index Joint Cumulants -/

section MultiJointCumulant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Multi-index joint cumulant $\kappa_\alpha(X_0, \dots, X_{n-1})$ of a finite family of real
random variables `X : Fin n → Ω → ℝ` under `μ`, defined to be `0` when `α = 0` and the joint
cumulant over the expanded index type `(i : Fin n) × Fin (α i)` otherwise. -/
noncomputable def multiJointCumulant (α : MultiIndex n) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  if α = 0 then 0
  else jointCumulant Finset.univ (fun p : (i : Fin n) × Fin (α i) ↦ X p.1) μ

/-- Unfolding formula for `multiJointCumulant`. -/
theorem multiJointCumulant_def (α : MultiIndex n) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    multiJointCumulant α X μ =
      if α = 0 then 0
      else jointCumulant Finset.univ (fun p : (i : Fin n) × Fin (α i) ↦ X p.1) μ := by
  rfl

/-- The zero-order multi-index joint cumulant vanishes identically. -/
@[simp]
theorem multiJointCumulant_zero (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    multiJointCumulant (0 : MultiIndex n) X μ = 0 := by
  rw [multiJointCumulant_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Unfolding formula for `multiJointCumulant` at any nonzero multi-index `α ≠ 0`. -/
theorem multiJointCumulant_of_ne_zero {α : MultiIndex n} (hα : α ≠ 0) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    multiJointCumulant α X μ =
      jointCumulant Finset.univ (fun p : (i : Fin n) × Fin (α i) ↦ X p.1) μ := by
  rw [multiJointCumulant_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]

private def singleSigmaEquiv (i : Fin n) (k : ℕ) :
    ((j : Fin n) × Fin ((Pi.single i k : MultiIndex n) j)) ≃ Fin k where
  toFun p :=
    if hj : p.1 = i then p.2.cast (by rw [hj]; simp)
    else absurd p.2.isLt (by simp [Pi.single_eq_of_ne hj])
  invFun m := ⟨i, m.cast (by simp)⟩
  left_inv p := by
    rcases p with ⟨j, m⟩
    by_cases hj : j = i
    · subst hj; simp
    · exact absurd m.isLt (by simp [Pi.single_eq_of_ne hj])
  right_inv m := by simp

/-- For `1 ≤ k`, the single-coordinate multi-index joint cumulant reduces to the order-`k`
diagonal cumulant `diagCumulant k (X i) μ`. -/
theorem multiJointCumulant_single {i : Fin n} {k : ℕ} (hk : 1 ≤ k) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    multiJointCumulant (Pi.single i k) X μ = diagCumulant k (X i) μ := by
  have hne : (Pi.single i k : MultiIndex n) ≠ 0 := fun h ↦ by
    have hi := congrFun h i
    simp at hi
    omega
  rw [multiJointCumulant_of_ne_zero hne, diagCumulant_def]
  exact (jointCumulant_univ_comp_equiv (singleSigmaEquiv i k).symm
    (fun p : (j : Fin n) × Fin ((Pi.single i k : MultiIndex n) j) ↦ X p.1) μ).symm

/-- The first-order single-coordinate multi-index cumulant equals the expectation
`∫ ω, X i ω ∂μ`. -/
@[simp]
theorem multiJointCumulant_single_one (i : Fin n) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    multiJointCumulant (Pi.single i 1) X μ = ∫ ω, X i ω ∂μ := by
  rw [multiJointCumulant_single (le_refl 1), diagCumulant_one]

/-- Almost-everywhere congruence for `multiJointCumulant` on coordinates in the support of `α`. -/
theorem multiJointCumulant_congr_ae {α : MultiIndex n} {X Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : ∀ i : Fin n, α i ≠ 0 → X i =ᵐ[μ] Y i) :
    multiJointCumulant α X μ = multiJointCumulant α Y μ := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [multiJointCumulant_of_ne_zero hα, multiJointCumulant_of_ne_zero hα]
    exact jointCumulant_congr_ae fun p _ ↦ h p.1 p.2.pos.ne'

/-- Pushforward invariance of `multiJointCumulant` under `Measure.map`. -/
theorem multiJointCumulant_map {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω → Ω'} {μ : Measure Ω}
    (hg : AEMeasurable g μ) (α : MultiIndex n) {X : Fin n → Ω' → ℝ}
    (hX : ∀ i : Fin n, α i ≠ 0 → AEStronglyMeasurable (X i) (μ.map g)) :
    multiJointCumulant α X (μ.map g) = multiJointCumulant α (fun i ω ↦ X i (g ω)) μ := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [multiJointCumulant_of_ne_zero hα, multiJointCumulant_of_ne_zero hα]
    exact jointCumulant_map hg fun p _ ↦ hX p.1 p.2.pos.ne'

/-- Identically distributed random vectors have equal multi-index joint cumulants of all
orders. -/
theorem multiJointCumulant_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') μ ν) (α : MultiIndex n) :
    multiJointCumulant α X μ = multiJointCumulant α Y ν := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [multiJointCumulant_of_ne_zero hα, multiJointCumulant_of_ne_zero hα]
    have hm :
        Measurable (fun (v : Fin n → ℝ) (p : (i : Fin n) × Fin (α i)) ↦ v p.1) :=
      Measurable.of_eval fun p ↦ measurable_pi_apply p.1
    have hcomp : IdentDistrib (fun ω (p : (i : Fin n) × Fin (α i)) ↦ X p.1 ω)
        (fun ω' (p : (i : Fin n) × Fin (α i)) ↦ Y p.1 ω') μ ν :=
      hXY.comp hm
    exact jointCumulant_congr_identDistrib hcomp Finset.univ

/-- Coordinatewise scaling homogeneity of `multiJointCumulant`. -/
theorem multiJointCumulant_const_mul (α : MultiIndex n) (c : Fin n → ℝ) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    multiJointCumulant α (fun i ω ↦ c i * X i ω) μ =
      (∏ i : Fin n, c i ^ α i) * multiJointCumulant α X μ := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [multiJointCumulant_of_ne_zero hα, multiJointCumulant_of_ne_zero hα,
      jointCumulant_const_mul_left Finset.univ (fun p : (i : Fin n) × Fin (α i) ↦ c p.1)
        (fun p ↦ X p.1) μ]
    change (∏ p : (i : Fin n) × Fin (α i), c p.1) * _ = _
    rw [Fintype.prod_sigma (f := fun p : (i : Fin n) × Fin (α i) ↦ c p.1)]
    simp

/-- Uniform scalar homogeneity of `multiJointCumulant` with degree `α.degree`. -/
theorem multiJointCumulant_smul (α : MultiIndex n) (a : ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    multiJointCumulant α (fun i ω ↦ a * X i ω) μ =
      a ^ α.degree * multiJointCumulant α X μ := by
  rw [multiJointCumulant_const_mul, Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]

/-- Sign-flip parity of `multiJointCumulant`: negating `X` multiplies by `(-1) ^ α.degree`. -/
theorem multiJointCumulant_neg (α : MultiIndex n) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    multiJointCumulant α (fun i ω ↦ -X i ω) μ =
      (-1 : ℝ) ^ α.degree * multiJointCumulant α X μ := by
  have hneg : (fun i ω ↦ -X i ω) = fun i ω ↦ (-1 : ℝ) * X i ω := by
    ext i ω; ring
  rw [hneg, multiJointCumulant_smul]

/-- On a probability space, if `2 ≤ α.degree` and some coordinate in the support of `α` is
everywhere constant, then `multiJointCumulant α X μ = 0`. -/
theorem multiJointCumulant_eq_zero_of_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : MultiIndex n} (hα : 2 ≤ α.degree) {X : Fin n → Ω → ℝ} {c : ℝ}
    (hconst : ∃ i₀ : Fin n, α i₀ ≠ 0 ∧ ∀ ω, X i₀ ω = c) :
    multiJointCumulant α X μ = 0 := by
  obtain ⟨i₀, hi₀, hc⟩ := hconst
  have hne : α ≠ 0 := fun h ↦ by simp [h] at hi₀
  rw [multiJointCumulant_of_ne_zero hne]
  have hcard : 2 ≤ (Finset.univ : Finset ((i : Fin n) × Fin (α i))).card := by
    simpa [MultiIndex.degree_def] using hα
  exact jointCumulant_eq_zero_of_const hcard
    ⟨⟨i₀, ⟨0, Nat.pos_of_ne_zero hi₀⟩⟩, Finset.mem_univ _, hc⟩

/-- On a probability space, if `2 ≤ α.degree` and some coordinate in the support of `α` is almost
surely constant, then `multiJointCumulant α X μ = 0`. -/
theorem multiJointCumulant_eq_zero_of_ae_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : MultiIndex n} (hα : 2 ≤ α.degree) {X : Fin n → Ω → ℝ} {c : ℝ}
    (hconst : ∃ i₀ : Fin n, α i₀ ≠ 0 ∧ X i₀ =ᵐ[μ] fun _ ↦ c) :
    multiJointCumulant α X μ = 0 := by
  obtain ⟨i₀, hi₀, hc⟩ := hconst
  have hne : α ≠ 0 := fun h ↦ by simp [h] at hi₀
  rw [multiJointCumulant_of_ne_zero hne]
  have hcard : 2 ≤ (Finset.univ : Finset ((i : Fin n) × Fin (α i))).card := by
    simpa [MultiIndex.degree_def] using hα
  exact jointCumulant_eq_zero_of_ae_const hcard
    ⟨⟨i₀, ⟨0, Nat.pos_of_ne_zero hi₀⟩⟩, Finset.mem_univ _, hc⟩

end MultiJointCumulant

/-! ### 2. Gaussian Vanishing and Independence Splitting -/

section GaussianAndIndep

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- **Vanishing of higher-order multi-index cumulants for Gaussian processes**: if `X` is a
Gaussian process under `P` and `3 ≤ α.degree`, then `multiJointCumulant α X P = 0`. -/
theorem IsGaussianProcess.multiJointCumulant_eq_zero {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX : IsGaussianProcess X P) {α : MultiIndex n} (hα : 3 ≤ α.degree) :
    multiJointCumulant α X P = 0 := by
  have hne : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [multiJointCumulant_of_ne_zero hne]
  let e : Fin (Fintype.card ((i : Fin n) × Fin (α i))) ≃ (i : Fin n) × Fin (α i) :=
    (Fintype.equivFin _).symm
  have hcard : 3 ≤ Fintype.card ((i : Fin n) × Fin (α i)) := by
    simpa [MultiIndex.degree_def] using hα
  rw [← jointCumulant_univ_comp_equiv e (fun p ↦ X p.1) P]
  exact IsGaussianProcess.jointCumulant_eq_zero hX hcard (fun k ↦ (e k).1)

/-- **Vanishing of higher-order multi-index cumulants for jointly Gaussian vectors**: if
`HasGaussianLaw (fun ω i ↦ X i ω) P` and `3 ≤ α.degree`, then `multiJointCumulant α X P = 0`. -/
theorem HasGaussianLaw.multiJointCumulant_eq_zero {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) {α : MultiIndex n} (hα : 3 ≤ α.degree) :
    multiJointCumulant α X P = 0 :=
  IsGaussianProcess.multiJointCumulant_eq_zero (HasGaussianLaw.isGaussianProcess hX) hα

/-- **Independence vanishing of multi-index joint cumulants**: if the support of `α` is covered by
two disjoint sets `A, B : Finset (Fin n)`, each intersecting the support of `α`, such that the
subfamilies `(X_i)_{i ∈ A}` and `(X_j)_{j ∈ B}` are independent under `μ` and each active
coordinate is a.e.-strongly measurable, then `multiJointCumulant α X μ = 0`. -/
theorem multiJointCumulant_eq_zero_of_indep {α : MultiIndex n} {X : Fin n → Ω → ℝ}
    {μ : Measure Ω} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hA : ∃ i ∈ A, α i ≠ 0) (hB : ∃ j ∈ B, α j ≠ 0)
    (hcover : ∀ i : Fin n, α i ≠ 0 → i ∈ A ∪ B)
    (hindep : IndepFun (fun ω (i : A) ↦ X i.1 ω) (fun ω (j : B) ↦ X j.1 ω) μ)
    (hmeas : ∀ i : Fin n, α i ≠ 0 → AEStronglyMeasurable (X i) μ) :
    multiJointCumulant α X μ = 0 := by
  classical
  obtain ⟨iA, hiA_mem, hiA_nz⟩ := hA
  obtain ⟨iB, hiB_mem, hiB_nz⟩ := hB
  have hα : α ≠ 0 := fun h ↦ by simp [h] at hiA_nz
  rw [multiJointCumulant_of_ne_zero hα, jointCumulant_def]
  let ι := (i : Fin n) × Fin (α i)
  let M : Finset ι := Finset.univ.filter fun p ↦ p.1 ∈ A
  let N : Finset ι := Finset.univ.filter fun p ↦ p.1 ∈ B
  have hdisjMN : Disjoint M N := Finset.disjoint_left.mpr fun p hpM hpN ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hpM).2 (Finset.mem_filter.mp hpN).2
  have hM : M.Nonempty := ⟨⟨iA, ⟨0, Nat.pos_of_ne_zero hiA_nz⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA_mem⟩⟩
  have hN : N.Nonempty := ⟨⟨iB, ⟨0, Nat.pos_of_ne_zero hiB_nz⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB_mem⟩⟩
  have hU : M ∪ N = Finset.univ := by
    ext p
    simp only [M, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Finset.mem_union.mp (hcover p.1 p.2.pos.ne'))
  let ψ : Finset ι → ℝ := fun I ↦
    if I = ∅ then 1 else jointMomentSetFun (fun p : ι ↦ X p.1) μ I
  rw [setCumulant_congr (ψ₂ := ψ) fun I _ hIne ↦ by
    dsimp only [ψ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIne.ne_empty]]
  refine setCumulant_eq_zero_of_mul_disjoint hdisjMN hM hN hU fun I hI J hJ ↦ ?_
  by_cases hIe : I = ∅
  · subst hIe; simp [ψ]
  · by_cases hJe : J = ∅
    · subst hJe; simp [ψ]
    · have hIJe : I ∪ J ≠ ∅ := by simp [hIe]
      have hdisjIJ : Disjoint I J := hdisjMN.mono hI hJ
      simp only [ψ, hIe, hJe, hIJe, ↓reduceIte, jointMomentSetFun_def]
      have hprod : (fun ω ↦ ∏ p ∈ I ∪ J, X p.1 ω) =
          fun ω ↦ (∏ p ∈ I, X p.1 ω) * ∏ q ∈ J, X q.1 ω := by
        ext ω; exact Finset.prod_union hdisjIJ
      rw [hprod]
      let φI : (A → ℝ) → ℝ := fun v ↦
        ∏ p ∈ I, if h : p.1 ∈ A then v ⟨p.1, h⟩ else 1
      let ψJ : (B → ℝ) → ℝ := fun w ↦
        ∏ q ∈ J, if h : q.1 ∈ B then w ⟨q.1, h⟩ else 1
      have hφI_meas : Measurable φI := by
        refine Finset.measurable_prod I fun p _ ↦ ?_
        split_ifs with hp
        · exact measurable_pi_apply (⟨p.1, hp⟩ : A)
        · exact measurable_const
      have hψJ_meas : Measurable ψJ := by
        refine Finset.measurable_prod J fun q _ ↦ ?_
        split_ifs with hq
        · exact measurable_pi_apply (⟨q.1, hq⟩ : B)
        · exact measurable_const
      have hIeq : (fun ω ↦ ∏ p ∈ I, X p.1 ω) = φI ∘ fun ω (i : A) ↦ X i.1 ω := by
        ext ω
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hpA : p.1 ∈ A := (Finset.mem_filter.mp (hI hp)).2
        simp [hpA]
      have hJeq : (fun ω ↦ ∏ q ∈ J, X q.1 ω) = ψJ ∘ fun ω (j : B) ↦ X j.1 ω := by
        ext ω
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hqB : q.1 ∈ B := (Finset.mem_filter.mp (hJ hq)).2
        simp [hqB]
      have hindIJ : (fun ω ↦ ∏ p ∈ I, X p.1 ω) ⟂ᵢ[μ] fun ω ↦ ∏ q ∈ J, X q.1 ω := by
        rw [hIeq, hJeq]
        exact hindep.comp hφI_meas hψJ_meas
      have hI_meas : AEStronglyMeasurable (fun ω ↦ ∏ p ∈ I, X p.1 ω) μ :=
        Finset.aestronglyMeasurable_fun_prod I fun p _ ↦ hmeas p.1 p.2.pos.ne'
      have hJ_meas : AEStronglyMeasurable (fun ω ↦ ∏ q ∈ J, X q.1 ω) μ :=
        Finset.aestronglyMeasurable_fun_prod J fun q _ ↦ hmeas q.1 q.2.pos.ne'
      exact hindIJ.integral_fun_mul_eq_mul_integral hI_meas hJ_meas

/-- Two-coordinate independence vanishing: if `X i₀ ⟂ᵢ[μ] X j₀` (`i₀ ≠ j₀`) and `α` is supported
in `{i₀, j₀}` with both `α i₀ ≠ 0` and `α j₀ ≠ 0`, then `multiJointCumulant α X μ = 0`. -/
theorem multiJointCumulant_eq_zero_of_indepFun_pair {α : MultiIndex n} {X : Fin n → Ω → ℝ}
    {μ : Measure Ω} {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) (hi₀ : α i₀ ≠ 0) (hj₀ : α j₀ ≠ 0)
    (hcover : ∀ k : Fin n, α k ≠ 0 → k = i₀ ∨ k = j₀)
    (hindep : X i₀ ⟂ᵢ[μ] X j₀)
    (hmi : AEStronglyMeasurable (X i₀) μ) (hmj : AEStronglyMeasurable (X j₀) μ) :
    multiJointCumulant α X μ = 0 := by
  have hind' : IndepFun (fun ω (i : ({i₀} : Finset (Fin n))) ↦ X i.1 ω)
      (fun ω (j : ({j₀} : Finset (Fin n))) ↦ X j.1 ω) μ := by
    have h1 : (fun ω (i : ({i₀} : Finset (Fin n))) ↦ X i.1 ω) =
        (fun x _ ↦ x) ∘ X i₀ := by
      ext ω i
      rw [Finset.mem_singleton.mp i.2]
      rfl
    have h2 : (fun ω (j : ({j₀} : Finset (Fin n))) ↦ X j.1 ω) =
        (fun x _ ↦ x) ∘ X j₀ := by
      ext ω j
      rw [Finset.mem_singleton.mp j.2]
      rfl
    have hm1 : Measurable (fun (x : ℝ) (_ : ({i₀} : Finset (Fin n))) ↦ x) :=
      Measurable.of_eval fun _ ↦ measurable_id
    have hm2 : Measurable (fun (x : ℝ) (_ : ({j₀} : Finset (Fin n))) ↦ x) :=
      Measurable.of_eval fun _ ↦ measurable_id
    rw [h1, h2]
    exact hindep.comp hm1 hm2
  refine multiJointCumulant_eq_zero_of_indep (Finset.disjoint_singleton.mpr hij)
    ⟨i₀, Finset.mem_singleton_self i₀, hi₀⟩ ⟨j₀, Finset.mem_singleton_self j₀, hj₀⟩
    (fun k hk ↦ by
      rcases hcover k hk with rfl | rfl <;> simp)
    hind' fun k hk ↦ ?_
  rcases hcover k hk with rfl | rfl
  · exact hmi
  · exact hmj

/-- Mutually independent variables (`iIndepFun X μ`) have zero mixed multi-index joint cumulants
whenever `α` is supported on at least two distinct coordinates. -/
theorem multiJointCumulant_eq_zero_of_iIndepFun {α : MultiIndex n} {X : Fin n → Ω → ℝ}
    {μ : Measure Ω} (hindep : iIndepFun X μ) (hmeas : ∀ i : Fin n, AEMeasurable (X i) μ)
    {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) (hi₀ : α i₀ ≠ 0) (hj₀ : α j₀ ≠ 0) :
    multiJointCumulant α X μ = 0 := by
  refine multiJointCumulant_eq_zero_of_indep
    (A := {i₀}) (B := Finset.univ.erase i₀)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ Finset.univ))
    ⟨i₀, Finset.mem_singleton_self i₀, hi₀⟩
    ⟨j₀, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩, hj₀⟩
    (fun k _ ↦ by simp)
    (hindep.indepFun_finset₀ {i₀} (Finset.univ.erase i₀)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ Finset.univ)) hmeas)
    fun i _ ↦ (hmeas i).aestronglyMeasurable

end GaussianAndIndep

/-! ### 3. Head-Augmented Multi-Index Cumulants -/

section WithHeadMultiCumulant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Multi-index joint cumulant augmented with one distinguished head variable `Y : Ω → ℝ`,
defined as the joint cumulant of `(none ↦ Y, some p ↦ X p.1)` over
`Option ((i : Fin n) × Fin (α i))`. -/
noncomputable def withHeadMultiCumulant (α : MultiIndex n) (Y : Ω → ℝ) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  jointCumulant Finset.univ
    (fun s : Option ((i : Fin n) × Fin (α i)) ↦ Option.elim s Y (fun p ↦ X p.1)) μ

/-- Unfolding formula for `withHeadMultiCumulant`. -/
theorem withHeadMultiCumulant_def (α : MultiIndex n) (Y : Ω → ℝ) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    withHeadMultiCumulant α Y X μ =
      jointCumulant Finset.univ
        (fun s : Option ((i : Fin n) × Fin (α i)) ↦ Option.elim s Y (fun p ↦ X p.1)) μ := by
  rfl

/-- At `α = 0`, `withHeadMultiCumulant 0 Y X μ` reduces to the expectation `∫ ω, Y ω ∂μ`. -/
@[simp]
theorem withHeadMultiCumulant_zero (Y : Ω → ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    withHeadMultiCumulant (0 : MultiIndex n) Y X μ = ∫ ω, Y ω ∂μ := by
  rw [withHeadMultiCumulant_def]
  have huniv :
      (Finset.univ : Finset (Option ((i : Fin n) × Fin ((0 : MultiIndex n) i)))) = {none} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases s with _ | ⟨_, k⟩
    · rfl
    · exact Fin.elim0 k
  rw [huniv, jointCumulant_singleton]
  rfl

/-- Almost-everywhere congruence for `withHeadMultiCumulant`. -/
theorem withHeadMultiCumulant_congr_ae {α : MultiIndex n} {Y Y' : Ω → ℝ}
    {X X' : Fin n → Ω → ℝ} {μ : Measure Ω} (hY : Y =ᵐ[μ] Y')
    (hX : ∀ i : Fin n, α i ≠ 0 → X i =ᵐ[μ] X' i) :
    withHeadMultiCumulant α Y X μ = withHeadMultiCumulant α Y' X' μ := by
  rw [withHeadMultiCumulant_def, withHeadMultiCumulant_def]
  refine jointCumulant_congr_ae fun s _ ↦ ?_
  rcases s with _ | p
  · exact hY
  · exact hX p.1 p.2.pos.ne'

/-- Joint coordinatewise scaling of the head variable `Y` and multi-index family `X` in
`withHeadMultiCumulant`. -/
theorem withHeadMultiCumulant_const_mul (α : MultiIndex n) (c₀ : ℝ) (Y : Ω → ℝ)
    (c : Fin n → ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    withHeadMultiCumulant α (fun ω ↦ c₀ * Y ω) (fun i ω ↦ c i * X i ω) μ =
      c₀ * (∏ i : Fin n, c i ^ α i) * withHeadMultiCumulant α Y X μ := by
  rw [withHeadMultiCumulant_def, withHeadMultiCumulant_def]
  let cs : Option ((i : Fin n) × Fin (α i)) → ℝ :=
    fun s ↦ Option.elim s c₀ (fun p ↦ c p.1)
  let f : Option ((i : Fin n) × Fin (α i)) → Ω → ℝ :=
    fun s ↦ Option.elim s Y (fun p ↦ X p.1)
  have hfun :
      (fun s : Option ((i : Fin n) × Fin (α i)) ↦
          Option.elim s (fun ω ↦ c₀ * Y ω) (fun p ω ↦ c p.1 * X p.1 ω)) =
        fun s ω ↦ cs s * f s ω := by
    ext s ω
    rcases s with _ | p <;> rfl
  rw [hfun, jointCumulant_const_mul_left Finset.univ cs f μ]
  congr 1
  rw [Fintype.prod_option]
  simp only [cs, Option.elim_none, Option.elim_some]
  rw [Fintype.prod_sigma (f := fun p : (i : Fin n) × Fin (α i) ↦ c p.1)]
  simp

/-- Scalar homogeneity in the head variable `Y` of `withHeadMultiCumulant`. -/
theorem withHeadMultiCumulant_smul_left (α : MultiIndex n) (c₀ : ℝ) (Y : Ω → ℝ)
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    withHeadMultiCumulant α (fun ω ↦ c₀ * Y ω) X μ =
      c₀ * withHeadMultiCumulant α Y X μ := by
  simpa using withHeadMultiCumulant_const_mul α c₀ Y (fun _ ↦ 1) X μ

/-- Uniform scalar homogeneity in the multi-index family `X` of `withHeadMultiCumulant`. -/
theorem withHeadMultiCumulant_smul_right (α : MultiIndex n) (Y : Ω → ℝ) (a : ℝ)
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    withHeadMultiCumulant α Y (fun i ω ↦ a * X i ω) μ =
      a ^ α.degree * withHeadMultiCumulant α Y X μ := by
  have h := withHeadMultiCumulant_const_mul α 1 Y (fun _ ↦ a) X μ
  simpa [Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def] using h

/-- Additivity in the head variable `Y` under `L^{|α|+1}` moment bounds on a finite measure
space. -/
theorem withHeadMultiCumulant_add_left {μ : Measure Ω} [IsFiniteMeasure μ] (α : MultiIndex n)
    (Y₁ Y₂ : Ω → ℝ) (X : Fin n → Ω → ℝ)
    (hY₁ : MemLp Y₁ (α.degree + 1) μ) (hY₂ : MemLp Y₂ (α.degree + 1) μ)
    (hX : ∀ i : Fin n, α i ≠ 0 → MemLp (X i) (α.degree + 1) μ) :
    withHeadMultiCumulant α (fun ω ↦ Y₁ ω + Y₂ ω) X μ =
      withHeadMultiCumulant α Y₁ X μ + withHeadMultiCumulant α Y₂ X μ := by
  rw [withHeadMultiCumulant_def, withHeadMultiCumulant_def, withHeadMultiCumulant_def]
  let f : Option ((i : Fin n) × Fin (α i)) → Ω → ℝ :=
    fun s ↦ Option.elim s 0 (fun p ↦ X p.1)
  have hcard :
      ((Finset.univ : Finset (Option ((i : Fin n) × Fin (α i)))).card : ℝ≥0∞) =
        (α.degree : ℝ≥0∞) + 1 := by
    simp [MultiIndex.degree_def]
  rw [← hcard] at hY₁ hY₂
  have hupd (Z : Ω → ℝ) :
      (fun s : Option ((i : Fin n) × Fin (α i)) ↦ Option.elim s Z (fun p ↦ X p.1)) =
        Function.update f none Z := by
    ext s ω
    rcases s with _ | p <;> simp [f]
  rw [hupd (fun ω ↦ Y₁ ω + Y₂ ω), hupd Y₁, hupd Y₂]
  refine jointCumulant_update_add (Finset.mem_univ none) f Y₁ Y₂ hY₁ hY₂ fun s hs ↦ ?_
  rcases s with _ | p
  · exact absurd rfl (Finset.mem_erase.mp hs).1
  · have hp := hX p.1 p.2.pos.ne'
    rwa [← hcard] at hp

private def optionSigmaAddEquiv (α : MultiIndex n) (i₀ : Fin n) :
    Option ((i : Fin n) × Fin (α i)) ≃
      (i : Fin n) × Fin ((α + (Pi.single i₀ 1 : MultiIndex n)) i) where
  toFun s := match s with
    | none => ⟨i₀, ⟨α i₀, by simp⟩⟩
    | some p => ⟨p.1, ⟨p.2.1, by
        have hp := p.2.isLt
        simp only [Pi.add_apply]
        omega⟩⟩
  invFun q :=
    if hq : q.2.1 < α q.1 then some ⟨q.1, ⟨q.2.1, hq⟩⟩ else none
  left_inv s := by
    rcases s with _ | ⟨i, k⟩
    · simp
    · simp [k.isLt]
  right_inv q := by
    rcases q with ⟨i, k⟩
    by_cases hq : k.1 < α i
    · simp [hq]
    · have hk := k.isLt
      simp only [Pi.add_apply] at hk
      have hsingle : (Pi.single i₀ 1 : MultiIndex n) i ≠ 0 := by omega
      have hi : i = i₀ := by
        by_contra hne
        exact hsingle (by simp [hne])
      subst hi
      simp only [Pi.single_eq_same] at hk
      have heq : k.1 = α i := by omega
      simp [Fin.ext_iff, heq]

/-- Placing `X i₀` at the head of `withHeadMultiCumulant α` increments coordinate `i₀` of `α` by
`1`: `withHeadMultiCumulant α (X i₀) X μ = multiJointCumulant (α + Pi.single i₀ 1) X μ`. -/
theorem withHeadMultiCumulant_eq_multiJointCumulant_add (α : MultiIndex n) (i₀ : Fin n)
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    withHeadMultiCumulant α (X i₀) X μ =
      multiJointCumulant (α + Pi.single i₀ 1) X μ := by
  have hne : (α + (Pi.single i₀ 1 : MultiIndex n)) ≠ 0 := fun h ↦ by
    have hi := congrFun h i₀
    simp at hi
  rw [withHeadMultiCumulant_def, multiJointCumulant_of_ne_zero hne]
  refine (congrArg (jointCumulant Finset.univ · μ) (funext fun s ↦ ?_)).trans
    (jointCumulant_univ_comp_equiv (optionSigmaAddEquiv α i₀)
      (fun p : (i : Fin n) × Fin ((α + (Pi.single i₀ 1 : MultiIndex n)) i) ↦ X p.1) μ)
  rcases s with _ | p <;> rfl

/-- If `α ≠ 0` and the head variable `Y` is independent of the active variables `(X i)_{i ∈ A}`
(covering the support of `α`), then `withHeadMultiCumulant α Y X μ = 0`. -/
theorem withHeadMultiCumulant_eq_zero_of_indep {α : MultiIndex n} (hα : α ≠ 0) {Y : Ω → ℝ}
    {X : Fin n → Ω → ℝ} {μ : Measure Ω} {A : Finset (Fin n)}
    (hcover : ∀ i : Fin n, α i ≠ 0 → i ∈ A)
    (hindep : IndepFun Y (fun ω (i : A) ↦ X i.1 ω) μ)
    (hY : AEStronglyMeasurable Y μ)
    (hX : ∀ i : Fin n, α i ≠ 0 → AEStronglyMeasurable (X i) μ) :
    withHeadMultiCumulant α Y X μ = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hα (funext hnone)
  rw [withHeadMultiCumulant_def, jointCumulant_def]
  let ι := Option ((i : Fin n) × Fin (α i))
  let f : ι → Ω → ℝ := fun s ↦ Option.elim s Y (fun p ↦ X p.1)
  let M : Finset ι := {none}
  let N : Finset ι := Finset.univ.erase none
  have hdisj : Disjoint M N :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase none Finset.univ)
  have hM : M.Nonempty := Finset.singleton_nonempty none
  have hN : N.Nonempty := ⟨some ⟨i₀, ⟨0, Nat.pos_of_ne_zero hi₀⟩⟩,
    Finset.mem_erase.mpr ⟨Option.some_ne_none _, Finset.mem_univ _⟩⟩
  have hU : M ∪ N = Finset.univ := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ none)]
  let ψ : Finset ι → ℝ := fun I ↦ if I = ∅ then 1 else jointMomentSetFun f μ I
  rw [setCumulant_congr (ψ₂ := ψ) fun I _ hIne ↦ by
    dsimp only [ψ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIne.ne_empty]]
  refine setCumulant_eq_zero_of_mul_disjoint hdisj hM hN hU fun I hI J hJ ↦ ?_
  by_cases hJe : J = ∅
  · subst hJe; simp [ψ]
  rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
  · simp [ψ]
  have hnoneJ : none ∉ J := fun h ↦ Finset.notMem_erase none Finset.univ (hJ h)
  simp only [ψ, Finset.singleton_ne_empty, hJe, ↓reduceIte, jointMomentSetFun_def,
    Finset.singleton_union, Finset.insert_ne_empty]
  have hprod : (fun ω ↦ ∏ s ∈ insert none J, f s ω) =
      fun ω ↦ Y ω * ∏ s ∈ J, f s ω := by
    ext ω
    rw [Finset.prod_insert hnoneJ]
    rfl
  rw [hprod]
  let φJ : (A → ℝ) → ℝ := fun v ↦
    ∏ s ∈ J, Option.elim s 1 (fun p ↦ if h : p.1 ∈ A then v ⟨p.1, h⟩ else 1)
  have hφJ_meas : Measurable φJ := by
    refine Finset.measurable_prod J fun s _ ↦ ?_
    rcases s with _ | p
    · exact measurable_const
    · dsimp only [Option.elim_some]
      split_ifs with hp
      · exact measurable_pi_apply (⟨p.1, hp⟩ : A)
      · exact measurable_const
  have hJeq : (fun ω ↦ ∏ s ∈ J, f s ω) = φJ ∘ fun ω (i : A) ↦ X i.1 ω := by
    ext ω
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rcases s with _ | p
    · exact absurd hs hnoneJ
    · have hpA : p.1 ∈ A := hcover p.1 p.2.pos.ne'
      simp [f, hpA]
  have hindYJ : Y ⟂ᵢ[μ] fun ω ↦ ∏ s ∈ J, f s ω := by
    rw [hJeq]
    exact hindep.comp measurable_id hφJ_meas
  have hJ_meas : AEStronglyMeasurable (fun ω ↦ ∏ s ∈ J, f s ω) μ := by
    refine Finset.aestronglyMeasurable_fun_prod J fun s hs ↦ ?_
    rcases s with _ | p
    · exact absurd hs hnoneJ
    · exact hX p.1 p.2.pos.ne'
  simpa [f, Finset.prod_singleton] using hindYJ.integral_fun_mul_eq_mul_integral hY hJ_meas

end WithHeadMultiCumulant

/-! ### 4. Self-Product Multi-Index Cumulants -/

section SelfProdMultiCumulant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Multi-index joint cumulant of the self-product family `(i, ω) ↦ X i ω.1 * X i ω.2` under the
product measure `μ.prod μ`. -/
noncomputable def selfProdMultiCumulant (α : MultiIndex n) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  multiJointCumulant α (fun i ω ↦ X i ω.1 * X i ω.2) (μ.prod μ)

/-- Unfolding formula for `selfProdMultiCumulant`. -/
theorem selfProdMultiCumulant_def (α : MultiIndex n) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    selfProdMultiCumulant α X μ =
      multiJointCumulant α (fun i ω ↦ X i ω.1 * X i ω.2) (μ.prod μ) := by
  rfl

/-- The zero-order self-product multi-index cumulant vanishes identically. -/
@[simp]
theorem selfProdMultiCumulant_zero (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    selfProdMultiCumulant (0 : MultiIndex n) X μ = 0 := by
  simp [selfProdMultiCumulant_def]

/-- First-order single-coordinate self-product cumulant equals `(∫ ω, X i ω ∂μ) ^ 2` on any
`s`-finite measure space. -/
@[simp]
theorem selfProdMultiCumulant_single_one (i : Fin n) (X : Fin n → Ω → ℝ) (μ : Measure Ω)
    [SFinite μ] :
    selfProdMultiCumulant (Pi.single i 1) X μ = (∫ ω, X i ω ∂μ) ^ 2 := by
  rw [selfProdMultiCumulant_def, multiJointCumulant_single_one,
    integral_prod_mul (μ := μ) (ν := μ) (X i) (X i), sq]

/-- For `1 ≤ k`, the single-coordinate self-product cumulant equals the order-`k` diagonal
cumulant of `(ω₁, ω₂) ↦ X i ω₁ * X i ω₂` under `μ.prod μ`. -/
theorem selfProdMultiCumulant_single {i : Fin n} {k : ℕ} (hk : 1 ≤ k) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    selfProdMultiCumulant (Pi.single i k) X μ =
      diagCumulant k (fun ω : Ω × Ω ↦ X i ω.1 * X i ω.2) (μ.prod μ) := by
  rw [selfProdMultiCumulant_def, multiJointCumulant_single hk]

/-- Coordinatewise scaling homogeneity of `selfProdMultiCumulant` with exponent `2 * α i`. -/
theorem selfProdMultiCumulant_const_mul (α : MultiIndex n) (c : Fin n → ℝ) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    selfProdMultiCumulant α (fun i ω ↦ c i * X i ω) μ =
      (∏ i : Fin n, c i ^ (2 * α i)) * selfProdMultiCumulant α X μ := by
  rw [selfProdMultiCumulant_def, selfProdMultiCumulant_def]
  have hpt : (fun i (ω : Ω × Ω) ↦ (c i * X i ω.1) * (c i * X i ω.2)) =
      fun i ω ↦ c i ^ 2 * (X i ω.1 * X i ω.2) := by
    ext i ω; ring
  rw [hpt, multiJointCumulant_const_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul]

/-- Uniform scalar homogeneity of `selfProdMultiCumulant` with degree `2 * α.degree`. -/
theorem selfProdMultiCumulant_smul (α : MultiIndex n) (a : ℝ) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) :
    selfProdMultiCumulant α (fun i ω ↦ a * X i ω) μ =
      a ^ (2 * α.degree) * selfProdMultiCumulant α X μ := by
  rw [selfProdMultiCumulant_const_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    MultiIndex.degree_def]

/-- Almost-everywhere congruence for `selfProdMultiCumulant`. -/
theorem selfProdMultiCumulant_congr_ae {α : MultiIndex n} {X Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : ∀ i : Fin n, α i ≠ 0 → X i =ᵐ[μ] Y i) :
    selfProdMultiCumulant α X μ = selfProdMultiCumulant α Y μ := by
  rw [selfProdMultiCumulant_def, selfProdMultiCumulant_def]
  refine multiJointCumulant_congr_ae fun i hi ↦ ?_
  have h1 : (fun ω : Ω × Ω ↦ X i ω.1) =ᵐ[μ.prod μ] fun ω ↦ Y i ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (h i hi)
  have h2 : (fun ω : Ω × Ω ↦ X i ω.2) =ᵐ[μ.prod μ] fun ω ↦ Y i ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (h i hi)
  exact h1.mul h2

end SelfProdMultiCumulant

/-! ### 5. Rademacher Fourth-Order Cumulant -/

section Rademacher

/-- Fourth-order single-coordinate multi-index cumulant of the symmetric Rademacher law equals
`-2`. -/
theorem multiJointCumulant_four_id_rademacherMeasure :
    multiJointCumulant (Pi.single 0 4 : MultiIndex 1) (fun _ ↦ id)
      TauCeti.Probability.rademacherMeasure = -2 := by
  rw [multiJointCumulant_single (by decide : 1 ≤ 4)]
  exact diagCumulant_four_id_rademacherMeasure

end Rademacher

end PaperLib.ProbabilityTheory
