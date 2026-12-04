module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Basic
public import PaperLib.Analysis.Fourier.QuantumHarmonic.Moyal
public import PaperLib.Analysis.Fourier.QuantumHarmonic.FourierTransform
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift
public import PaperLib.NumberTheory.GeometryOfNumbers.SymplecticLattice
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.Topology.Algebra.ContinuousMulEquiv

import PaperLib.Analysis.Metaplectic.Irreducibility
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Continuous-Variable Euclidean Weyl Representation and Ordered Products

This file instantiates the abstract quantum harmonic analysis framework
(`QuantumHarmonic.IsContUnitaryProjectiveRep`, `IsHeisenbergMultiplier`, `IsTopIrreducible`,
`IsIntegrableProjRep`, `IsSquareIntegrableProjRep`, and `formalDim`) on the canonical continuous-
variable Schrödinger-Weyl projective representation over Euclidean phase space
$\mathbb{R}^{2n} \cong \mathrm{EuclideanSpace}\;\mathbb{R}\;(\iota \oplus \iota)$, and establishes
two foundational tools for continuous-variable coding theory:

1. **Strong continuity of $L^p$ time-frequency shifts (`Metaplectic.continuous_tfShiftLp`)** and the
   **ordered Weyl product identity (`Metaplectic.orderedTFShiftLp`,
   `Metaplectic.orderedTFShiftLp_apply`)**: finite products of Weyl operators indexed by phase-space
   vectors $\xi_1, \dots, \xi_m$ with integer exponents $a_1, \dots, a_m$ reduce to a single Weyl
   operator up to the strictly lower-triangular symplectic phase
   $\exp\bigl(i\pi \sum_{j < i} a_i a_j [\xi_i, \xi_j]\bigr)$, which lies in $\{\pm 1\}$ on
   symplectically integral families and equals $1$ on even symplectic families.
2. **Euclidean Pontryagin self-duality (`QuantumHarmonic.realPontryaginDualEquiv`,
   `QuantumHarmonic.euclideanPontryaginDualEquiv`)**: explicit continuous multiplicative
   isomorphisms $\mathbb{R} \simeq \widehat{\mathbb{R}}$ and $E \simeq \widehat{E}$ for
   finite-dimensional Euclidean spaces $E = \mathrm{EuclideanSpace}\;\mathbb{R}\;\kappa$, realized
   via `Real.fourierChar ⟪x, y⟫`.
3. **Schrödinger-Weyl projective representation (`QuantumHarmonic.schrodingerWeylOp`,
   `QuantumHarmonic.schrodingerWeylMultiplier`)**: for any nonzero scale
   $s \in \mathbb{R}$, $U_s(z) = \pi_{\mathrm{TF}}\bigl((s / \sqrt{2\pi}) z\bigr)$ on
   $L^2(\mathbb{R}^\iota)$ is a strongly continuous, topologically irreducible, integrable, and
   square-integrable unitary projective representation with inversion-even Heisenberg multiplier
   $m_s(z_1, z_2) = \exp\bigl(-i \tfrac{s^2}{2} [z_1, z_2]\bigr)$ and formal dimension
   $d_{U_s} = \bigl(\tfrac{s^2}{2\pi}\bigr)^{|\iota|}$. At $s = \sqrt{2\pi}$, $U_{\sqrt{2\pi}}$
   coincides with `Metaplectic.tfShiftLp 2`, yields formal dimension $d_{U_{\sqrt{2\pi}}} = 1$,
   and recovers the normalized vacuum overlap, coherent-state overlap, and quantum Fourier
   transform formulas.

## Main declarations

* `Metaplectic.continuous_tfShiftLp`: strong continuity of $z \mapsto \pi_{\mathrm{TF}}(z) f$ on
  $L^p(\mathbb{R}^\iota)$ for $1 \le p < \infty$.
* `Metaplectic.orderedTFShiftLp`, `Metaplectic.orderedTFShiftLp_apply`,
  `Metaplectic.orderedTFShiftLp_apply_of_int`, `Metaplectic.orderedTFShiftLp_apply_of_even`:
  ordered finite products of time-frequency shifts and their strictly lower-triangular phases.
* `QuantumHarmonic.realPontryaginDualEquiv`, `QuantumHarmonic.euclideanPontryaginDualEquiv`:
  explicit Fourier-character Pontryagin self-duality for $\mathbb{R}$ and Euclidean spaces.
* `QuantumHarmonic.EuclideanWeylHilbert`, `QuantumHarmonic.EuclideanWeylPhase`,
  `QuantumHarmonic.schrodingerWeylOp`, `QuantumHarmonic.schrodingerWeylMultiplier`,
  `QuantumHarmonic.isContUnitaryProjectiveRep_schrodingerWeyl`,
  `QuantumHarmonic.isEvenMultiplier_schrodingerWeylMultiplier`,
  `QuantumHarmonic.schrodingerWeylSymplecticEquiv`,
  `QuantumHarmonic.isHeisenbergMultiplier_schrodingerWeyl`,
  `QuantumHarmonic.isTopIrreducible_schrodingerWeyl`: continuous unitary projective representation,
  Heisenberg multiplier, and topological irreducibility of Schrödinger-Weyl operators.
* `QuantumHarmonic.euclideanVacuumSchwartz`, `QuantumHarmonic.euclideanVacuumState`,
  `QuantumHarmonic.inner_euclideanVacuumState_tfShiftLp`,
  `QuantumHarmonic.norm_euclideanVacuumState`, `QuantumHarmonic.euclideanCoherentState`,
  `QuantumHarmonic.inner_euclideanCoherentState`,
  `QuantumHarmonic.quantumFourierOfTraceClass_schrodingerWeyl_rankOne_coherent`,
  `QuantumHarmonic.isIntegrableProjRep_schrodingerWeyl`,
  `QuantumHarmonic.isSquareIntegrableProjRep_schrodingerWeyl`,
  `QuantumHarmonic.formalDim_schrodingerWeyl`,
  `QuantumHarmonic.formalDim_schrodingerWeyl_sqrt_two_pi`: vacuum Gaussian overlap, coherent-state
  inner product, integrability, and exact Moyal formal dimension.
-/

public section
noncomputable section

open scoped BigOperators ENNReal InnerProductSpace QuantumHarmonic SchwartzMap

open Complex InnerProductSpace MeasureTheory TauCeti

/-! ### 1. Strong Continuity and Ordered Products of Euclidean Time-Frequency Shifts -/

namespace Metaplectic

section OrderedShift

variable {ι : Type*} [Fintype ι]

/-- For `1 ≤ p < ⊤`, the time-frequency shift map `z ↦ tfShiftLp p z f` is continuous on
`EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem continuous_tfShiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ tfShiftLp p z f) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdense :
      DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :=
    SchwartzMap.denseRange_toLpCLM hp
  obtain ⟨g, hg⟩ := hdense.exists_dist_lt f (by positivity : 0 < ε / 3)
  have hcont_g :
      Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦
        (tfShiftSchwartz z g).toLp p (volume : Measure (EuclideanSpace ℝ ι))) :=
    (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ ι))).continuous.comp
      (continuous_tfShiftSchwartz g)
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := z₀)) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  have hmid :
      dist (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
          (tfShiftLp p z₀ (g.toLp p (volume : Measure (EuclideanSpace ℝ ι)))) < ε / 3 := by
    simpa only [← toLp_tfShiftSchwartz p _ g] using hδ_ball hz
  have h1 :
      dist (tfShiftLp p z f)
          (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι)))) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (tfShiftLp p z).norm_map]
    simpa [dist_eq_norm] using hg
  have h3 :
      dist (tfShiftLp p z₀ (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
          (tfShiftLp p z₀ f) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (tfShiftLp p z₀).norm_map]
    simpa [dist_eq_norm, norm_sub_rev] using hg
  calc dist (tfShiftLp p z f) (tfShiftLp p z₀ f)
      ≤ dist (tfShiftLp p z f)
            (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι)))) +
          dist (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
            (tfShiftLp p z₀ (g.toLp p (volume : Measure (EuclideanSpace ℝ ι)))) +
          dist (tfShiftLp p z₀ (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
            (tfShiftLp p z₀ f) := by
        grw [dist_triangle (tfShiftLp p z f)
          (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
          (tfShiftLp p z₀ f),
          dist_triangle (tfShiftLp p z (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
          (tfShiftLp p z₀ (g.toLp p (volume : Measure (EuclideanSpace ℝ ι))))
          (tfShiftLp p z₀ f)]
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

/-- Ordered finite product of integer-exponent time-frequency shifts
`∏_{i=0}^{m-1} tfShiftLp p (a i • ξ i)`, composed from right to left so that index `0` acts
outermost and index `m - 1` acts first on the input state. -/
def orderedTFShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (ι ⊕ ι)) (a : Fin m → ℤ) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι)) :=
  Fin.foldl m (fun acc i ↦ (tfShiftLp p (a i • ξ i)).trans acc)
    (LinearIsometryEquiv.refl ℂ _)

theorem orderedTFShiftLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (ι ⊕ ι)) (a : Fin m → ℤ) :
    orderedTFShiftLp p ξ a =
      Fin.foldl m (fun acc i ↦ (tfShiftLp p (a i • ξ i)).trans acc)
        (LinearIsometryEquiv.refl ℂ _) := by rfl

@[simp]
theorem orderedTFShiftLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ξ : Fin 0 → EuclideanSpace ℝ (ι ⊕ ι)) (a : Fin 0 → ℤ)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    orderedTFShiftLp p ξ a f = f := by
  simp [orderedTFShiftLp]

theorem orderedTFShiftLp_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (ξ : Fin (m + 1) → EuclideanSpace ℝ (ι ⊕ ι)) (a : Fin (m + 1) → ℤ)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    orderedTFShiftLp p ξ a f =
      orderedTFShiftLp p (fun i : Fin m ↦ ξ i.castSucc) (fun i : Fin m ↦ a i.castSucc)
        (tfShiftLp p (a (Fin.last m) • ξ (Fin.last m)) f) := by
  rw [orderedTFShiftLp_def, Fin.foldl_succ_last, orderedTFShiftLp_def]
  rfl

/-- Composition of two `tfShiftLp` operators with the Weyl phase factor
`exp(-i π [z₁, z₂])`. -/
theorem tfShiftLp_comp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ ι))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    tfShiftLp p z₁ (tfShiftLp p z₂ f) =
      Complex.exp (-Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ)) •
        tfShiftLp p (z₁ + z₂) f := by
  rw [tfShiftLp_add, smul_smul, ← Complex.exp_add]
  have h0 :
      -Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ) +
          Real.pi * Complex.I * (symplecticForm z₁ z₂ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Every ordered product of `m` time-frequency shifts collapses to a single time-frequency shift at
`∑ i, a i • ξ i` multiplied by the strictly lower-triangular symplectic phase
`exp(i π ∑_{j < i} a_i a_j [ξ_i, ξ_j])`. -/
theorem orderedTFShiftLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ {m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (ι ⊕ ι)) (a : Fin m → ℤ)
      (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))),
      orderedTFShiftLp p ξ a f =
        Complex.exp (Real.pi * Complex.I *
          ((∑ i : Fin m, ∑ j : Fin m,
            if j < i then (a i : ℝ) * (a j : ℝ) * symplecticForm (ξ i) (ξ j) else 0 : ℝ) : ℂ)) •
          tfShiftLp p (∑ i : Fin m, a i • ξ i) f
  | 0, ξ, a, f => by simp
  | m + 1, ξ, a, f => by
    let ξ' : Fin m → EuclideanSpace ℝ (ι ⊕ ι) := fun i ↦ ξ i.castSucc
    let a' : Fin m → ℤ := fun i ↦ a i.castSucc
    have ih := orderedTFShiftLp_apply p ξ' a'
      (tfShiftLp p (a (Fin.last m) • ξ (Fin.last m)) f)
    rw [orderedTFShiftLp_succ, ih, tfShiftLp_comp_apply, smul_smul, ← Complex.exp_add]
    have hsum_vec :
        (∑ i : Fin m, a' i • ξ' i) + a (Fin.last m) • ξ (Fin.last m) =
          ∑ i : Fin (m + 1), a i • ξ i := by
      rw [Fin.sum_univ_castSucc]
    rw [hsum_vec]
    congr 1
    congr 1
    have hsymp :
        -(symplecticForm (∑ i : Fin m, a' i • ξ' i)
            (a (Fin.last m) • ξ (Fin.last m))) =
          ∑ j : Fin m,
            (a (Fin.last m) : ℝ) * (a' j : ℝ) *
              symplecticForm (ξ (Fin.last m)) (ξ' j) := by
      have hL : ∀ s : Finset (Fin m), ∀ y,
          symplecticForm (∑ i ∈ s, a' i • ξ' i) y =
            ∑ i ∈ s, (a' i : ℝ) * symplecticForm (ξ' i) y := by
        intro s y
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk hih =>
          rw [Finset.sum_insert hk, symplecticForm_add_left, Finset.sum_insert hk,
            ← Int.cast_smul_eq_zsmul ℝ, symplecticForm_smul_left, hih]
      rw [← Int.cast_smul_eq_zsmul ℝ, symplecticForm_smul_right, hL Finset.univ,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [symplecticForm_skew (ξ' j) (ξ (Fin.last m))]
      ring
    have hphase_eq :
        ((∑ i : Fin m, ∑ j : Fin m,
            if j < i then (a' i : ℝ) * (a' j : ℝ) * symplecticForm (ξ' i) (ξ' j) else 0 : ℝ) -
          symplecticForm (∑ i : Fin m, a' i • ξ' i)
            (a (Fin.last m) • ξ (Fin.last m))) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if j < i then (a i : ℝ) * (a j : ℝ) * symplecticForm (ξ i) (ξ j) else 0 := by
      rw [sub_eq_add_neg, hsymp, Fin.sum_univ_castSucc (n := m)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc (n := m)]
        have hfalse : ¬ Fin.last m < i.castSucc := not_lt.mpr (Fin.le_last i.castSucc)
        simp [hfalse, ξ', a', Fin.castSucc_lt_castSucc_iff]
      · rw [Fin.sum_univ_castSucc (n := m)]
        have hlt_all : ∀ j : Fin m, j.castSucc < Fin.last m := fun j ↦ j.isLt
        simp [hlt_all, ξ', a']
    push_cast [← hphase_eq]
    ring

/-- On a family `{ξ_i}` with integer symplectic pairings `symplecticForm (ξ i) (ξ j) = A i j`,
the ordered product phase is `(± 1 : ℂ)`, explicitly `(-1 : ℂ) ^ N` for the integer strictly lower
triangular quadratic sum. -/
theorem orderedTFShiftLp_apply_of_int (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (ι ⊕ ι)) (A : Fin m → Fin m → ℤ)
    (hA : ∀ i j, symplecticForm (ξ i) (ξ j) = (A i j : ℝ)) (a : Fin m → ℤ)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    let N : ℤ := ∑ i : Fin m, ∑ j : Fin m, if j < i then a i * a j * A i j else 0
    orderedTFShiftLp p ξ a f = ((-1 : ℂ) ^ N) • tfShiftLp p (∑ i : Fin m, a i • ξ i) f := by
  intro N
  rw [orderedTFShiftLp_apply]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m,
        if j < i then (a i : ℝ) * (a j : ℝ) * symplecticForm (ξ i) (ξ j) else 0) = (N : ℝ) := by
    simp only [N, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hA]
  rw [hsum]
  have hexp :
      Complex.exp (Real.pi * Complex.I * (N : ℂ)) = (-1 : ℂ) ^ N := by
    rw [mul_comm (Real.pi * Complex.I) (N : ℂ), Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
  rw [Complex.ofReal_intCast, hexp]

/-- On a family `{ξ_i}` with even integer symplectic pairings
`symplecticForm (ξ i) (ξ j) = 2 * B i j`, the ordered product phase vanishes identically and
`orderedTFShiftLp p ξ a = tfShiftLp p (∑ i, a i • ξ i)`. -/
theorem orderedTFShiftLp_apply_of_even (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (ι ⊕ ι))
    (h_even : ∀ i j, ∃ k : ℤ, symplecticForm (ξ i) (ξ j) = 2 * (k : ℝ))
    (a : Fin m → ℤ) (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ ι))) :
    orderedTFShiftLp p ξ a f = tfShiftLp p (∑ i : Fin m, a i • ξ i) f := by
  choose B hB using h_even
  have hA := orderedTFShiftLp_apply_of_int p ξ (fun i j ↦ 2 * B i j)
    (fun i j ↦ by push_cast; exact hB i j) a f
  dsimp only at hA
  let N : ℤ := ∑ i : Fin m, ∑ j : Fin m, if j < i then a i * a j * (2 * B i j) else 0
  have hNeven : Even N := by
    have hterm : ∀ i j : Fin m,
        Even (if j < i then a i * a j * (2 * B i j) else 0) := fun i j ↦ by
      split_ifs
      · exact ⟨a i * a j * B i j, by ring⟩
      · exact Even.zero
    exact Finset.even_sum _ fun i _ ↦ Finset.even_sum _ fun j _ ↦ hterm i j
  rw [hA, hNeven.neg_one_zpow, one_smul]

end OrderedShift

end Metaplectic

/-! ### 2. Euclidean Pontryagin Self-Duality -/

namespace QuantumHarmonic

/-- Explicit Pontryagin self-duality `Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ)`
evaluating at `(x, y)` via `Real.fourierChar (x.toAdd * y.toAdd)`. -/
def realPontryaginDualEquiv :
    Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
  PontryaginDual.realMulEquiv

theorem realPontryaginDualEquiv_def :
    realPontryaginDualEquiv = PontryaginDual.realMulEquiv := by rfl

@[simp]
theorem realPontryaginDualEquiv_apply (x y : Multiplicative ℝ) :
    realPontryaginDualEquiv x y = Real.fourierChar (x.toAdd * y.toAdd) := by
  rw [realPontryaginDualEquiv_def, PontryaginDual.realMulEquiv_apply,
    AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
  simp

/-- Explicit Pontryagin self-duality
`Multiplicative (EuclideanSpace ℝ κ) ≃ₜ* PontryaginDual (Multiplicative (EuclideanSpace ℝ κ))`
realized by `Real.fourierChar ⟪x.toAdd, y.toAdd⟫`. -/
def euclideanPontryaginDualEquiv (κ : Type*) [Fintype κ] :
    Multiplicative (EuclideanSpace ℝ κ) ≃ₜ*
      PontryaginDual (Multiplicative (EuclideanSpace ℝ κ)) :=
  let iso : Multiplicative (EuclideanSpace ℝ κ) ≃ₜ* Multiplicative (Fin (Fintype.card κ) → ℝ) :=
    ((EuclideanSpace.equiv κ ℝ).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
        (Fintype.equivFin κ))).toContinuousAddEquiv.toMultiplicative
  iso.trans ((PontryaginDual.piRealMulEquiv (Fintype.card κ)).trans
    (PontryaginDual.congr iso.symm))

theorem euclideanPontryaginDualEquiv_def (κ : Type*) [Fintype κ] :
    euclideanPontryaginDualEquiv κ =
      let iso :
          Multiplicative (EuclideanSpace ℝ κ) ≃ₜ* Multiplicative (Fin (Fintype.card κ) → ℝ) :=
        ((EuclideanSpace.equiv κ ℝ).trans
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
            (Fintype.equivFin κ))).toContinuousAddEquiv.toMultiplicative
      iso.trans ((PontryaginDual.piRealMulEquiv (Fintype.card κ)).trans
        (PontryaginDual.congr iso.symm)) := by rfl

@[simp]
theorem euclideanPontryaginDualEquiv_apply (κ : Type*) [Fintype κ]
    (x y : Multiplicative (EuclideanSpace ℝ κ)) :
    euclideanPontryaginDualEquiv κ x y = Real.fourierChar ⟪x.toAdd, y.toAdd⟫_ℝ := by
  rw [euclideanPontryaginDualEquiv_def]
  let iso : Multiplicative (EuclideanSpace ℝ κ) ≃ₜ* Multiplicative (Fin (Fintype.card κ) → ℝ) :=
    ((EuclideanSpace.equiv κ ℝ).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
        (Fintype.equivFin κ))).toContinuousAddEquiv.toMultiplicative
  change (PontryaginDual.congr iso.symm
      (PontryaginDual.piRealMulEquiv (Fintype.card κ) (iso x))) y =
    Real.fourierChar ⟪x.toAdd, y.toAdd⟫_ℝ
  have hiso_apply : ∀ (z : Multiplicative (EuclideanSpace ℝ κ)) (i : Fin (Fintype.card κ)),
      (iso z).toAdd i = z.toAdd ((Fintype.equivFin κ).symm i) := fun z i ↦ by
    simp [iso, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcongr :
      ∀ (e : Multiplicative (Fin (Fintype.card κ) → ℝ) ≃ₜ*
          Multiplicative (EuclideanSpace ℝ κ))
        (χ : PontryaginDual (Multiplicative (Fin (Fintype.card κ) → ℝ))),
        PontryaginDual.congr e χ y = χ (e.symm y) := fun _ _ ↦ rfl
  rw [hcongr, ContinuousMulEquiv.symm_symm]
  change (PontryaginDual.piRealMulEquiv (Fintype.card κ) (iso x)) (iso y) = _
  rw [PontryaginDual.piRealMulEquiv_apply, AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
  simp only [hiso_apply, div_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  congr 1
  rw [Fintype.sum_equiv (Fintype.equivFin κ).symm _
    (fun k ↦ x.toAdd k * y.toAdd k) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end QuantumHarmonic

/-! ### 3. Schrödinger-Weyl Representation on Euclidean Phase Space -/

namespace QuantumHarmonic

/-- Continuous-variable state Hilbert space $L^2(\mathbb{R}^\iota, \mathbb{C})$ for $|\iota|$
bosonic modes. -/
abbrev EuclideanWeylHilbert (ι : Type*) [Fintype ι] :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))

/-- Multiplicative phase space group $\mathbb{R}^{\iota \oplus \iota}$ for the
Schrödinger-Weyl projective representation. -/
abbrev EuclideanWeylPhase (ι : Type*) :=
  Multiplicative (EuclideanSpace ℝ (ι ⊕ ι))

section SchrodingerWeyl

variable {ι : Type*} [Fintype ι]

/-- Normalized Schrödinger-Weyl displacement operator with scale parameter `s`:
`schrodingerWeylOp s (ofAdd z) = tfShiftLp 2 ((s / √(2π)) • z)`.
Setting `s = √(2π)` recovers `Metaplectic.tfShiftLp 2 z` directly, while setting `s = 1`
gives the standard `ℏ = 1` Schrödinger Weyl operators `exp(-i [z, ·])`. -/
noncomputable def schrodingerWeylOp (s : ℝ) (g : EuclideanWeylPhase ι) :
    EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι :=
  (Metaplectic.tfShiftLp 2
    ((s / Real.sqrt (2 * Real.pi)) • g.toAdd)).toLinearIsometry.toContinuousLinearMap

theorem schrodingerWeylOp_def (s : ℝ) (g : EuclideanWeylPhase ι) :
    schrodingerWeylOp s g =
      (Metaplectic.tfShiftLp 2
        ((s / Real.sqrt (2 * Real.pi)) • g.toAdd)).toLinearIsometry.toContinuousLinearMap := by
  rfl

@[simp]
theorem schrodingerWeylOp_apply (s : ℝ) (g : EuclideanWeylPhase ι)
    (f : EuclideanWeylHilbert ι) :
    schrodingerWeylOp s g f =
      Metaplectic.tfShiftLp 2 ((s / Real.sqrt (2 * Real.pi)) • g.toAdd) f := by
  rfl

theorem schrodingerWeylOp_sqrt_two_pi (z : EuclideanSpace ℝ (ι ⊕ ι))
    (f : EuclideanWeylHilbert ι) :
    schrodingerWeylOp (Real.sqrt (2 * Real.pi)) (Multiplicative.ofAdd z) f =
      Metaplectic.tfShiftLp 2 z f := by
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [schrodingerWeylOp_apply, toAdd_ofAdd, div_self hpos, one_smul]

/-- Heisenberg-Weyl projective multiplier for scale `s`:
`m_s(z₁, z₂) = Circle.exp (-s^2 / 2 * [z₁, z₂])`. -/
noncomputable def schrodingerWeylMultiplier (s : ℝ) (g₁ g₂ : EuclideanWeylPhase ι) : Circle :=
  Circle.exp (-(s ^ 2 / 2) * Metaplectic.symplecticForm g₁.toAdd g₂.toAdd)

theorem schrodingerWeylMultiplier_def (s : ℝ) (g₁ g₂ : EuclideanWeylPhase ι) :
    schrodingerWeylMultiplier s g₁ g₂ =
      Circle.exp (-(s ^ 2 / 2) * Metaplectic.symplecticForm g₁.toAdd g₂.toAdd) := by rfl

@[simp]
theorem schrodingerWeylMultiplier_apply (s : ℝ) (g₁ g₂ : EuclideanWeylPhase ι) :
    schrodingerWeylMultiplier s g₁ g₂ =
      Circle.exp (-(s ^ 2 / 2) * Metaplectic.symplecticForm g₁.toAdd g₂.toAdd) := by rfl

private lemma coe_schrodingerWeylMultiplier (s : ℝ) (g₁ g₂ : EuclideanWeylPhase ι) :
    (schrodingerWeylMultiplier s g₁ g₂ : ℂ) =
      Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * Complex.I *
        (Metaplectic.symplecticForm g₁.toAdd g₂.toAdd : ℂ)) := by
  rw [schrodingerWeylMultiplier_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma linearIsometryEquiv_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (e : E ≃ₗᵢ[ℂ] E) :
    e.toLinearIsometry.toContinuousLinearMap ∈ unitary (E →L[ℂ] E) := by
  rw [Unitary.mem_iff]
  have hadj : star e.toLinearIsometry.toContinuousLinearMap =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext v
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, e w⟫_ℂ = ⟪e.symm v, w⟫_ℂ
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (e.inner_map_map (e.symm v) w)
  rw [hadj]
  constructor
  · ext v; simp
  · ext v; simp

/-- `schrodingerWeylOp s` is a unitary projective representation with multiplier
`schrodingerWeylMultiplier s`. -/
theorem isUnitaryProjectiveRep_schrodingerWeyl (s : ℝ) :
    IsUnitaryProjectiveRep (schrodingerWeylOp (ι := ι) s) (schrodingerWeylMultiplier s) where
  unitary_mem x := linearIsometryEquiv_mem_unitary _
  map_one := ContinuousLinearMap.ext fun f ↦ by
    simp [schrodingerWeylOp_apply]
  map_mul_eq x y := ContinuousLinearMap.ext fun f ↦ by
    change schrodingerWeylOp s x (schrodingerWeylOp s y f) =
      (schrodingerWeylMultiplier s x y : ℂ) • schrodingerWeylOp s (x * y) f
    simp only [schrodingerWeylOp_apply, coe_schrodingerWeylMultiplier, toAdd_mul, smul_add]
    rw [Metaplectic.tfShiftLp_comp_apply]
    congr 1
    · congr 1
      rw [Metaplectic.symplecticForm_smul_left, Metaplectic.symplecticForm_smul_right]
      have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      have hsqC : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by positivity)
      push_cast
      field_simp
      rw [hsqC]
      ring

/-- `schrodingerWeylOp s` is strongly continuous for all `s : ℝ`. -/
theorem isContUnitaryProjectiveRep_schrodingerWeyl (s : ℝ) :
    IsContUnitaryProjectiveRep (schrodingerWeylOp (ι := ι) s) (schrodingerWeylMultiplier s) where
  toIsUnitaryProjectiveRep := isUnitaryProjectiveRep_schrodingerWeyl s
  continuous_apply ψ := by
    have h1 :
        Continuous (fun g : EuclideanWeylPhase ι ↦
          (s / Real.sqrt (2 * Real.pi)) • g.toAdd) :=
      (continuous_const :
          Continuous (fun _ : EuclideanWeylPhase ι ↦ s / Real.sqrt (2 * Real.pi))).smul
        (continuous_toAdd : Continuous (fun g : EuclideanWeylPhase ι ↦ g.toAdd))
    exact (Metaplectic.continuous_tfShiftLp (p := 2) ENNReal.ofNat_ne_top ψ).comp h1

/-- The Schrödinger-Weyl multiplier is inversion-even: `m(-x, -y) = m(x, y)`. -/
theorem isEvenMultiplier_schrodingerWeylMultiplier (s : ℝ) :
    IsEvenMultiplier (schrodingerWeylMultiplier (ι := ι) s) := by
  rw [isEvenMultiplier_iff]
  intro x y
  simp [schrodingerWeylMultiplier_apply, toAdd_inv]

/-- Explicit formula for the symplectic bicharacter of `schrodingerWeylMultiplier s`. -/
theorem symplecticBicharacter_schrodingerWeylMultiplier (s : ℝ)
    (g₁ g₂ : EuclideanWeylPhase ι) :
    symplecticBicharacter (schrodingerWeylMultiplier s) g₁ g₂ =
      Circle.exp (-s ^ 2 * Metaplectic.symplecticForm g₁.toAdd g₂.toAdd) := by
  rw [symplecticBicharacter_apply, schrodingerWeylMultiplier_apply,
    schrodingerWeylMultiplier_apply, div_eq_mul_inv, ← Circle.exp_neg, ← Circle.exp_add,
    Metaplectic.symplecticForm_skew g₂.toAdd g₁.toAdd]
  congr 1
  ring

/-- Explicit continuous multiplicative equivalence
`EuclideanWeylPhase ι ≃ₜ* PontryaginDual (EuclideanWeylPhase ι)` witnessing the symplectic
bicharacter of `schrodingerWeylMultiplier s` for `s ≠ 0`. -/
noncomputable def schrodingerWeylSymplecticEquiv {s : ℝ} (hs : s ≠ 0) :
    EuclideanWeylPhase ι ≃ₜ* PontryaginDual (EuclideanWeylPhase ι) :=
  let c : ℝ := s ^ 2 / (2 * Real.pi)
  have hc : c ≠ 0 := by positivity
  let Jiso : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    (@Metaplectic.stdSymplecticIsometry ι _ (Classical.decEq ι)).toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    Jiso.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
  let Tmul : EuclideanWeylPhase ι ≃ₜ* EuclideanWeylPhase ι :=
    T.toContinuousAddEquiv.toMultiplicative
  Tmul.trans (euclideanPontryaginDualEquiv (ι ⊕ ι))

theorem schrodingerWeylSymplecticEquiv_def {s : ℝ} (hs : s ≠ 0) :
    schrodingerWeylSymplecticEquiv (ι := ι) hs =
      let c : ℝ := s ^ 2 / (2 * Real.pi)
      have hc : c ≠ 0 := by positivity
      let Jiso : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
        (@Metaplectic.stdSymplecticIsometry ι _ (Classical.decEq ι)).toContinuousLinearEquiv
      let T : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
        Jiso.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
      let Tmul : EuclideanWeylPhase ι ≃ₜ* EuclideanWeylPhase ι :=
        T.toContinuousAddEquiv.toMultiplicative
      Tmul.trans (euclideanPontryaginDualEquiv (ι ⊕ ι)) := by rfl

theorem schrodingerWeylSymplecticEquiv_apply_apply {s : ℝ} (hs : s ≠ 0)
    (g₁ g₂ : EuclideanWeylPhase ι) :
    schrodingerWeylSymplecticEquiv hs g₁ g₂ =
      symplecticBicharacter (schrodingerWeylMultiplier s) g₁ g₂ := by
  rw [schrodingerWeylSymplecticEquiv, ContinuousMulEquiv.trans_apply,
    euclideanPontryaginDualEquiv_apply, symplecticBicharacter_schrodingerWeylMultiplier,
    Real.fourierChar_apply']
  have hT :
      (((let c : ℝ := s ^ 2 / (2 * Real.pi)
          have hc : c ≠ 0 := by positivity
          let Jiso : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
            (@Metaplectic.stdSymplecticIsometry ι _ (Classical.decEq ι)).toContinuousLinearEquiv
          let T : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
            Jiso.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
          T.toContinuousAddEquiv.toMultiplicative) g₁).toAdd) =
        (s ^ 2 / (2 * Real.pi)) •
          (@Metaplectic.stdSymplecticIsometry ι _ (Classical.decEq ι)) g₁.toAdd := by
    rw [ContinuousAddEquiv.toMultiplicative_apply, toAdd_ofAdd]
    rfl
  rw [hT, real_inner_smul_left,
    @Metaplectic.inner_stdSymplecticIsometry_left ι _ (Classical.decEq ι)]
  congr 1
  field_simp

end SchrodingerWeyl

/-- The normalized vacuum Gaussian Schwartz function
`x ↦ 2^{n/4} exp(-π ‖x‖^2)` on `EuclideanSpace ℝ ι`. -/
noncomputable def euclideanVacuumSchwartz (ι : Type*) [Fintype ι] :
    𝓢(EuclideanSpace ℝ ι, ℂ) :=
  Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) •
    SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (Real.pi : ℂ)) Real.pi_pos

theorem euclideanVacuumSchwartz_def (ι : Type*) [Fintype ι] :
    euclideanVacuumSchwartz ι =
      Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) •
        SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (Real.pi : ℂ)) Real.pi_pos := by rfl

@[simp]
theorem euclideanVacuumSchwartz_apply {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) :
    euclideanVacuumSchwartz ι t =
      Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) *
        Complex.exp (-(Real.pi : ℂ) * (‖t‖ ^ 2 : ℂ)) := by
  simp [euclideanVacuumSchwartz_def, SchwartzMap.gaussian_apply]

/-- The unit-norm vacuum Gaussian state in `L^2(ℝ^ι)`. -/
noncomputable def euclideanVacuumState (ι : Type*) [Fintype ι] : EuclideanWeylHilbert ι :=
  (euclideanVacuumSchwartz ι).toLp 2 (volume : Measure (EuclideanSpace ℝ ι))

theorem euclideanVacuumState_def (ι : Type*) [Fintype ι] :
    euclideanVacuumState ι =
      (euclideanVacuumSchwartz ι).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)) := by rfl

section VacuumProps

variable {ι : Type*} [Fintype ι]

/-- Exact vacuum Gaussian expectation value of `tfShiftLp 2 z`:
`⟪|0⟩, D(z) |0⟩⟫ = exp(-(π/2) ‖z‖^2)`. -/
theorem inner_euclideanVacuumState_tfShiftLp (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    ⟪euclideanVacuumState ι,
        Metaplectic.tfShiftLp 2 z (euclideanVacuumState ι)⟫_ℂ =
      Complex.exp (-(Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) := by
  let x := Metaplectic.phaseSpacePos z
  let ω := Metaplectic.phaseSpaceFreq z
  have hshift :
      Metaplectic.tfShiftLp 2 z (euclideanVacuumState ι) =
        (Metaplectic.tfShiftSchwartz z (euclideanVacuumSchwartz ι)).toLp 2
          (volume : Measure (EuclideanSpace ℝ ι)) :=
    (Metaplectic.toLp_tfShiftSchwartz 2 z (euclideanVacuumSchwartz ι)).symm
  rw [hshift, euclideanVacuumState_def]
  have hinner :
      ⟪(euclideanVacuumSchwartz ι).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)),
          (Metaplectic.tfShiftSchwartz z (euclideanVacuumSchwartz ι)).toLp 2
            (volume : Measure (EuclideanSpace ℝ ι))⟫_ℂ =
        ∫ t : EuclideanSpace ℝ ι,
          star (euclideanVacuumSchwartz ι t) *
            Metaplectic.tfShiftSchwartz z (euclideanVacuumSchwartz ι) t := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(euclideanVacuumSchwartz ι).coeFn_toLp 2 volume,
      (Metaplectic.tfShiftSchwartz z (euclideanVacuumSchwartz ι)).coeFn_toLp 2 volume]
      with t ht1 ht2
    simp only [RCLike.inner_apply, ht1, ht2, starRingEnd_apply, mul_comm]
  rw [hinner]
  have h_integrand :
      (fun t : EuclideanSpace ℝ ι ↦
        star (euclideanVacuumSchwartz ι t) *
          Metaplectic.tfShiftSchwartz z (euclideanVacuumSchwartz ι) t) =
      fun t : EuclideanSpace ℝ ι ↦
        Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
          Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ) -
            (Real.pi : ℂ) * (‖t‖ ^ 2 + ‖t - x‖ ^ 2 : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by
    ext t
    rw [Metaplectic.tfShiftSchwartz_apply, Metaplectic.modulateChar_def]
    simp only [euclideanVacuumSchwartz_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal]
    have hpow :
        Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) *
            Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) =
          Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num)]
      congr 2
      ring
    rw [← hpow]
    trans (Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)) *
        Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4))) *
      (Complex.exp (-(Real.pi : ℂ) * (‖t‖ : ℂ) ^ 2) *
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (‖t - x‖ : ℂ) ^ 2))
    · ring
    · congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
  rw [h_integrand, integral_const_mul]
  have htrans :
      (∫ t : EuclideanSpace ℝ ι,
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ) -
          (Real.pi : ℂ) * (‖t‖ ^ 2 + ‖t - x‖ ^ 2 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) =
      ∫ u : EuclideanSpace ℝ ι,
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ) -
          (Real.pi : ℂ) * (‖u + (2 : ℝ)⁻¹ • x‖ ^ 2 + ‖u + (2 : ℝ)⁻¹ • x - x‖ ^ 2 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (⟪ω, u + (2 : ℝ)⁻¹ • x⟫_ℝ : ℂ)) :=
    (integral_add_right_eq_self _ ((2 : ℝ)⁻¹ • x)).symm
  rw [htrans]
  have hpara : ∀ u : EuclideanSpace ℝ ι,
      ‖u + (2 : ℝ)⁻¹ • x‖ ^ 2 + ‖u + (2 : ℝ)⁻¹ • x - x‖ ^ 2 =
        2 * ‖u‖ ^ 2 + 2⁻¹ * ‖x‖ ^ 2 := fun u ↦ by
    have hsub : u + (2 : ℝ)⁻¹ • x - x = u - (2 : ℝ)⁻¹ • x := by
      module
    rw [hsub, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    ring
  have h_u_eq :
      (fun u : EuclideanSpace ℝ ι ↦
        Complex.exp (-Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ) -
          (Real.pi : ℂ) * (‖u + (2 : ℝ)⁻¹ • x‖ ^ 2 + ‖u + (2 : ℝ)⁻¹ • x - x‖ ^ 2 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (⟪ω, u + (2 : ℝ)⁻¹ • x⟫_ℝ : ℂ))) =
      fun u : EuclideanSpace ℝ ι ↦
        Complex.exp (-(Real.pi / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) *
          Complex.exp (-(2 * Real.pi : ℂ) * ‖u‖ ^ 2 +
            (2 * Real.pi * Complex.I : ℂ) * ⟪ω, u⟫_ℝ) := by
    ext u
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hpara u,
      inner_add_right, real_inner_smul_right, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h_u_eq, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (2 * Real.pi : ℂ)) (by simpa using Real.two_pi_pos) (2 * Real.pi * Complex.I) ω]
  have hpow2 :
      Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
          ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ ((Fintype.card ι : ℂ) / 2) = 1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : (Fintype.card ι : ℂ) / 2 = (((Fintype.card ι : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [show (Real.pi : ℂ) / (2 * Real.pi : ℂ) = Complex.ofReal (2⁻¹ : ℝ) by
          push_cast; field_simp,
        hexp, ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_mul,
        ← Real.mul_rpow (by positivity) (by positivity),
        show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Real.one_rpow, Complex.ofReal_one]
  have hz_norm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖ω‖ ^ 2 := by
    change ‖z‖ ^ 2 = ‖Metaplectic.phaseSpacePos z‖ ^ 2 + ‖Metaplectic.phaseSpaceFreq z‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [Metaplectic.phaseSpacePos_apply, Metaplectic.phaseSpaceFreq_apply]
  have hexp_omega :
      ((2 * Real.pi * Complex.I : ℂ) ^ 2 * (‖ω‖ ^ 2 : ℂ) / (4 * (2 * Real.pi : ℂ))) =
        -(Real.pi / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc ((2 * Real.pi * Complex.I : ℂ) ^ 2 * (‖ω‖ ^ 2 : ℂ) / (4 * (2 * Real.pi : ℂ)))
        = (4 * (Real.pi : ℂ) ^ 2 * (Complex.I ^ 2) * (‖ω‖ ^ 2 : ℂ)) / (8 * (Real.pi : ℂ)) := by
          ring
      _ = -(Real.pi / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) := by
          rw [Complex.I_sq]
          field_simp
          ring
  rw [hexp_omega]
  calc Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
        (Complex.exp (-(Real.pi / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) *
          (((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ ((Fintype.card ι : ℂ) / 2) *
            Complex.exp (-(Real.pi / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ))))
      = (Complex.ofReal ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
          ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ ((Fintype.card ι : ℂ) / 2)) *
          (Complex.exp (-(Real.pi / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) *
            Complex.exp (-(Real.pi / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ))) := by ring
    _ = Complex.exp (-(Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) := by
        rw [hpow2, one_mul, ← Complex.exp_add]
        congr 1
        have hzC : (‖z‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) + (‖ω‖ ^ 2 : ℂ) := by
          exact_mod_cast hz_norm
        rw [hzC]
        ring

@[simp]
theorem norm_euclideanVacuumState : ‖euclideanVacuumState ι‖ = 1 := by
  have h1 : (‖euclideanVacuumState ι‖ ^ 2 : ℂ) = 1 := by
    have h0 := inner_euclideanVacuumState_tfShiftLp (ι := ι) 0
    simpa [inner_self_eq_norm_sq_to_K] using h0
  have h2 : ‖euclideanVacuumState ι‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (euclideanVacuumState ι)]

theorem euclideanVacuumState_ne_zero : euclideanVacuumState ι ≠ 0 := by
  intro h0
  have hn := norm_euclideanVacuumState (ι := ι)
  rw [h0, norm_zero] at hn
  norm_num at hn

end VacuumProps

/-- `EuclideanWeylHilbert ι` is nontrivial, witnessed by the unit-norm vacuum Gaussian state. -/
scoped instance nontrivial_euclideanWeylHilbert (ι : Type*) [Fintype ι] :
    Nontrivial (EuclideanWeylHilbert ι) :=
  ⟨⟨euclideanVacuumState ι, 0, euclideanVacuumState_ne_zero⟩⟩

section SchrodingerWeyl

variable {ι : Type*} [Fintype ι]

/-- For every nonzero `s : ℝ`, `schrodingerWeylMultiplier s` is a Heisenberg multiplier. -/
theorem isHeisenbergMultiplier_schrodingerWeyl {s : ℝ} (hs : s ≠ 0) :
    (isContUnitaryProjectiveRep_schrodingerWeyl (ι := ι) s).IsHeisenbergMultiplier :=
  IsContUnitaryProjectiveRep.isHeisenbergMultiplier_of_continuousMulEquiv _
    (schrodingerWeylSymplecticEquiv hs)
    (schrodingerWeylSymplecticEquiv_apply_apply hs)

/-- `schrodingerWeylOp s` is topologically irreducible for every nonzero `s : ℝ`. -/
theorem isTopIrreducible_schrodingerWeyl {s : ℝ} (hs : s ≠ 0) :
    IsTopIrreducible (schrodingerWeylOp (ι := ι) s) := by
  rw [isTopIrreducible_iff]
  refine ⟨inferInstance, ?_⟩
  intro K hK hinv
  have : CompleteSpace (EuclideanWeylHilbert ι) := inferInstance
  have : CompleteSpace K := hK.completeSpace_coe
  have hP_comm : ∀ z : EuclideanSpace ℝ (ι ⊕ ι),
      ∀ f : EuclideanWeylHilbert ι,
        K.starProjection (Metaplectic.tfShiftLp 2 z f) =
          Metaplectic.tfShiftLp 2 z (K.starProjection f) := by
    intro z f
    let α : ℝ := s / Real.sqrt (2 * Real.pi)
    have hα : α ≠ 0 := by positivity
    let z₀ : EuclideanSpace ℝ (ι ⊕ ι) := α⁻¹ • z
    have hinv_z : ∀ w ∈ K, Metaplectic.tfShiftLp 2 z w ∈ K := fun w hw ↦ by
      have hz := hinv (Multiplicative.ofAdd z₀) w hw
      simpa only [schrodingerWeylOp_apply, toAdd_ofAdd, z₀, α, smul_smul,
        mul_inv_cancel₀ hα, one_smul] using hz
    have hinv_neg : ∀ w ∈ K, Metaplectic.tfShiftLp 2 (-z) w ∈ K := fun w hw ↦ by
      have hz := hinv (Multiplicative.ofAdd (-z₀)) w hw
      simpa only [schrodingerWeylOp_apply, toAdd_ofAdd, z₀, α, smul_neg, neg_smul,
        smul_smul, mul_inv_cancel₀ hα, one_smul] using hz
    have hinv_orth : ∀ w ∈ Kᗮ, Metaplectic.tfShiftLp 2 z w ∈ Kᗮ := fun w hw u hu ↦ by
      have hadj :=
        (Metaplectic.tfShiftLp 2 z).inner_map_map (Metaplectic.tfShiftLp 2 (-z) u) w
      conv at hadj =>
        lhs
        rw [← Metaplectic.tfShiftLp_symm, LinearIsometryEquiv.apply_symm_apply]
      rw [hadj]
      exact hw (Metaplectic.tfShiftLp 2 (-z) u) (hinv_neg u hu)
    have hdec := K.starProjection_add_starProjection_orthogonal f
    have hmap : Metaplectic.tfShiftLp 2 z (K.starProjection f) +
        Metaplectic.tfShiftLp 2 z (Kᗮ.starProjection f) = Metaplectic.tfShiftLp 2 z f := by
      rw [← map_add, hdec]
    have hsub : K.starProjection (Metaplectic.tfShiftLp 2 z f) -
        Metaplectic.tfShiftLp 2 z (K.starProjection f) =
        Metaplectic.tfShiftLp 2 z (Kᗮ.starProjection f) -
          Kᗮ.starProjection (Metaplectic.tfShiftLp 2 z f) := by
      have hdec2 := K.starProjection_add_starProjection_orthogonal (Metaplectic.tfShiftLp 2 z f)
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hdec2, add_comm, hmap])
    have hinK :
        K.starProjection (Metaplectic.tfShiftLp 2 z f) -
          Metaplectic.tfShiftLp 2 z (K.starProjection f) ∈ K :=
      K.sub_mem (K.starProjection_apply_mem _)
        (hinv_z _ (K.starProjection_apply_mem _))
    have hinKorth :
        K.starProjection (Metaplectic.tfShiftLp 2 z f) -
          Metaplectic.tfShiftLp 2 z (K.starProjection f) ∈ Kᗮ := by
      rw [hsub]
      exact Kᗮ.sub_mem (hinv_orth _ (Kᗮ.starProjection_apply_mem _))
        (Kᗮ.starProjection_apply_mem _)
    have hzero :
        K.starProjection (Metaplectic.tfShiftLp 2 z f) -
          Metaplectic.tfShiftLp 2 z (K.starProjection f) = 0 :=
      Submodule.disjoint_def.mp K.orthogonal_disjoint _ hinK hinKorth
    exact sub_eq_zero.mp hzero
  let V_clm : EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι :=
    ContinuousLinearMap.id ℂ _ - (2 : ℂ) • K.starProjection
  have hidem : ∀ v, K.starProjection (K.starProjection v) = K.starProjection v := fun v ↦
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
  have hV_sq : V_clm.comp V_clm = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hstep : ∀ v, V_clm v = v - (2 : ℂ) • K.starProjection v := fun _ ↦ rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hstep, hstep,
      map_sub, map_smul, hidem]
    module
  have hV_iso : ∀ f, ‖V_clm f‖ = ‖f‖ := fun f ↦ by
    have hsym : (V_clm : EuclideanWeylHilbert ι →ₗ[ℂ] EuclideanWeylHilbert ι).IsSymmetric := by
      intro x y
      change ⟪x - (2 : ℂ) • K.starProjection x, y⟫_ℂ =
        ⟪x, y - (2 : ℂ) • K.starProjection y⟫_ℂ
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_ofNat]
      have hP : ⟪K.starProjection x, y⟫_ℂ = ⟪x, K.starProjection y⟫_ℂ :=
        K.starProjection_isSymmetric x y
      rw [hP]
    have hnorm2 : ‖V_clm f‖ ^ 2 = ‖f‖ ^ 2 := by
      have hre : ⟪V_clm f, V_clm f⟫_ℂ = ⟪f, f⟫_ℂ := by
        calc ⟪V_clm f, V_clm f⟫_ℂ
            = ⟪f, V_clm (V_clm f)⟫_ℂ := hsym f (V_clm f)
          _ = ⟪f, f⟫_ℂ := by
              rw [← ContinuousLinearMap.comp_apply, hV_sq, ContinuousLinearMap.id_apply]
      have h1 : (‖V_clm f‖ ^ 2 : ℂ) = (‖f‖ ^ 2 : ℂ) := by
        simpa [inner_self_eq_norm_sq_to_K] using hre
      exact_mod_cast h1
    nlinarith [norm_nonneg (V_clm f), norm_nonneg f]
  let V : EuclideanWeylHilbert ι ≃ₗᵢ[ℂ] EuclideanWeylHilbert ι :=
    { V_clm.toLinearMap with
      invFun := V_clm
      left_inv := fun f ↦ by
        have h := congrArg
          (fun T : EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι ↦ T f) hV_sq
        simpa using h
      right_inv := fun f ↦ by
        have h := congrArg
          (fun T : EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι ↦ T f) hV_sq
        simpa using h
      norm_map' := hV_iso }
  have hV_comm : ∀ z f, V (Metaplectic.tfShiftLp 2 z f) = Metaplectic.tfShiftLp 2 z (V f) := by
    intro z f
    change V_clm (Metaplectic.tfShiftLp 2 z f) = Metaplectic.tfShiftLp 2 z (V_clm f)
    simp only [V_clm, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul,
      hP_comm]
  obtain ⟨c, ⟨_, hVc_eq⟩, -⟩ :=
    Metaplectic.existsUnique_eq_smul_id_of_commute_tfShiftLp V hV_comm
  have hVc : ∀ f, V_clm f = c • f := fun f ↦ hVc_eq f
  have hc2 : c ^ 2 = 1 := by
    have hV_mul : V_clm (V_clm (euclideanVacuumState ι)) = euclideanVacuumState ι := by
      have h := congrArg
        (fun T : EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι ↦
          T (euclideanVacuumState ι)) hV_sq
      simpa using h
    rw [hVc, hVc, smul_smul] at hV_mul
    have hdiff : (c ^ 2 - 1) • euclideanVacuumState ι = 0 := by
      rw [sub_smul, one_smul, pow_two, hV_mul, sub_self]
    rcases smul_eq_zero.mp hdiff with hzero | hvac
    · exact sub_eq_zero.mp hzero
    · exact absurd hvac (euclideanVacuumState_ne_zero)
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · left
    rw [eq_bot_iff]
    intro x hx
    have hxV := hVc x
    simp only [V_clm, sub_apply, ContinuousLinearMap.id_apply, smul_apply, one_smul] at hxV
    have hPx : K.starProjection x = x := K.starProjection_eq_self_iff.mpr hx
    rw [hPx] at hxV
    have : (2 : ℂ) • x = 0 := sub_eq_self.mp hxV
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  · right
    rw [eq_top_iff]
    intro x _
    have hxV := hVc x
    simp only [V_clm, sub_apply, ContinuousLinearMap.id_apply, smul_apply] at hxV
    have hPx : K.starProjection x = x := by
      have h2 : (2 : ℂ) • K.starProjection x = (2 : ℂ) • x := by
        calc (2 : ℂ) • K.starProjection x
            = x - (x - (2 : ℂ) • K.starProjection x) := by module
          _ = x - (-1 : ℂ) • x := by rw [hxV]
          _ = (2 : ℂ) • x := by module
      exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
    exact K.starProjection_eq_self_iff.mp hPx

/-- Continuous-variable coherent state `|z⟩ = D(z) |0⟩ = tfShiftLp 2 z (euclideanVacuumState ι)`. -/
noncomputable def euclideanCoherentState (z : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanWeylHilbert ι :=
  Metaplectic.tfShiftLp 2 z (euclideanVacuumState ι)

theorem euclideanCoherentState_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    euclideanCoherentState z = Metaplectic.tfShiftLp 2 z (euclideanVacuumState ι) := by rfl

@[simp]
theorem norm_euclideanCoherentState (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖euclideanCoherentState z‖ = 1 := by
  rw [euclideanCoherentState_def, (Metaplectic.tfShiftLp 2 z).norm_map,
    norm_euclideanVacuumState]

/-- Coherent-state overlap formula:
`⟨β | α⟩ = exp(-π/2 (‖α - β‖^2 + 2i [α, β]))`. -/
theorem inner_euclideanCoherentState (β α : EuclideanSpace ℝ (ι ⊕ ι)) :
    ⟪euclideanCoherentState β, euclideanCoherentState α⟫_ℂ =
      Complex.exp (-(Real.pi / 2 : ℂ) *
        ((‖α - β‖ ^ 2 : ℂ) +
          2 * Complex.I * (Metaplectic.symplecticForm α β : ℂ))) := by
  rw [euclideanCoherentState_def, euclideanCoherentState_def]
  have h1 :
      ⟪Metaplectic.tfShiftLp 2 β (euclideanVacuumState ι),
          Metaplectic.tfShiftLp 2 α (euclideanVacuumState ι)⟫_ℂ =
        ⟪euclideanVacuumState ι,
          Metaplectic.tfShiftLp 2 (-β)
            (Metaplectic.tfShiftLp 2 α (euclideanVacuumState ι))⟫_ℂ := by
    have hadj :=
      (Metaplectic.tfShiftLp 2 β).inner_map_map (euclideanVacuumState ι)
        (Metaplectic.tfShiftLp 2 (-β)
          (Metaplectic.tfShiftLp 2 α (euclideanVacuumState ι)))
    conv at hadj =>
      lhs
      rw [← Metaplectic.tfShiftLp_symm, LinearIsometryEquiv.apply_symm_apply]
    exact hadj
  rw [h1, Metaplectic.tfShiftLp_comp_apply, inner_smul_right,
    inner_euclideanVacuumState_tfShiftLp, ← Complex.exp_add]
  congr 1
  rw [Metaplectic.symplecticForm_neg_left, Metaplectic.symplecticForm_skew β α]
  have hnorm : ‖-β + α‖ = ‖α - β‖ := by rw [neg_add_eq_sub]
  rw [hnorm]
  push_cast
  ring

/-- Characteristic / quantum Fourier transform of the rank-one coherent state projector
`|α⟩⟨α|` under `schrodingerWeylOp (√(2π))`:
`Tr[D†(β) |α⟩⟨α|] = exp(-(π/2) ‖β‖^2 - 2π i [α, β])`. -/
theorem quantumFourierOfTraceClass_schrodingerWeyl_rankOne_coherent
    (α β : EuclideanSpace ℝ (ι ⊕ ι)) :
    quantumFourierOfTraceClass
        (isHeisenbergMultiplier_schrodingerWeyl
          (ι := ι) (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))))
        (SchattenSpace.rankOne 1 le_rfl
          (euclideanCoherentState α) (euclideanCoherentState α))
        ((isHeisenbergMultiplier_schrodingerWeyl
            (ι := ι) (ne_of_gt
              (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)))).symplecticEquiv
          (Multiplicative.ofAdd β)) =
      Complex.exp (-(Real.pi / 2 : ℂ) * (‖β‖ ^ 2 : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (Metaplectic.symplecticForm α β : ℂ)) := by
  let hs := ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))
  let hm := isHeisenbergMultiplier_schrodingerWeyl (ι := ι) hs
  rw [quantumFourierOfTraceClass_rankOne, hm.dualOp_symplecticEquiv, schrodingerWeylOp_sqrt_two_pi,
    euclideanCoherentState_def]
  have hcomm := Metaplectic.tfShiftLp_comm 2 β α (euclideanVacuumState ι)
  rw [hcomm, inner_smul_left, ← Complex.exp_conj]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hinner :
      ⟪Metaplectic.tfShiftLp 2 α (Metaplectic.tfShiftLp 2 β (euclideanVacuumState ι)),
          Metaplectic.tfShiftLp 2 α (euclideanVacuumState ι)⟫_ℂ =
        ⟪Metaplectic.tfShiftLp 2 β (euclideanVacuumState ι),
          euclideanVacuumState ι⟫_ℂ :=
    (Metaplectic.tfShiftLp 2 α).inner_map_map _ _
  rw [hinner, ← inner_conj_symm, inner_euclideanVacuumState_tfShiftLp,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, map_div₀, Complex.conj_ofNat]
  rw [← Complex.exp_add, Metaplectic.symplecticForm_skew β α]
  congr 1
  push_cast
  ring

private lemma integrability_vacuum_inner (s : ℝ) (_hs : s ≠ 0) :
    let α : ℝ := s / Real.sqrt (2 * Real.pi)
    Integrable (fun g : EuclideanWeylPhase ι ↦
      Complex.exp (-((Real.pi / 2 * α ^ 2 : ℝ) : ℂ) * (‖g.toAdd‖ ^ 2 : ℂ)))
      ((volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) : Measure (EuclideanWeylPhase ι)) := by
  intro α
  have hpos1 : 0 < ((Real.pi / 2 * α ^ 2 : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hint1 :
      Integrable (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦
        Complex.exp (-((Real.pi / 2 * α ^ 2 : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ)))
        (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) := by
    convert (SchwartzMap.gaussian (V := EuclideanSpace ℝ (ι ⊕ ι))
      (b := ((Real.pi / 2 * α ^ 2 : ℝ) : ℂ)) hpos1).integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι)))) using 1
    ext v
    simp [SchwartzMap.gaussian_apply]
  exact hint1

/-- `schrodingerWeylOp s` is an integrable projective representation for every nonzero `s : ℝ`. -/
theorem isIntegrableProjRep_schrodingerWeyl {s : ℝ} (hs : s ≠ 0) :
    IsIntegrableProjRep (schrodingerWeylOp (ι := ι) s)
      ((volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) : Measure (EuclideanWeylPhase ι)) := by
  refine isIntegrableProjRep_iff.mpr ⟨euclideanVacuumState ι, euclideanVacuumState_ne_zero, ?_⟩
  let α : ℝ := s / Real.sqrt (2 * Real.pi)
  have hEq :
      (fun g : EuclideanWeylPhase ι ↦
        ⟪schrodingerWeylOp s g (euclideanVacuumState ι), euclideanVacuumState ι⟫_ℂ) =
      fun g : EuclideanWeylPhase ι ↦
        Complex.exp (-((Real.pi / 2 * α ^ 2 : ℝ) : ℂ) * (‖g.toAdd‖ ^ 2 : ℂ)) := by
    ext g
    rw [schrodingerWeylOp_apply, ← inner_conj_symm, inner_euclideanVacuumState_tfShiftLp,
      ← Complex.exp_conj]
    simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, map_div₀, Complex.conj_ofNat]
    rw [← Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1
    dsimp only [α]
    push_cast
    ring
  rw [hEq]
  exact integrability_vacuum_inner (ι := ι) s hs

/-- `schrodingerWeylOp s` is a square-integrable projective representation for every `s ≠ 0`. -/
theorem isSquareIntegrableProjRep_schrodingerWeyl {s : ℝ} (hs : s ≠ 0) :
    IsSquareIntegrableProjRep (schrodingerWeylOp (ι := ι) s)
      ((volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) : Measure (EuclideanWeylPhase ι)) :=
  (isIntegrableProjRep_schrodingerWeyl hs).isSquareIntegrableProjRep
    (isContUnitaryProjectiveRep_schrodingerWeyl s)

/-- Exact formal dimension of `schrodingerWeylOp s` relative to Lebesgue Haar measure on
`EuclideanWeylPhase ι`: `formalDim = (s^2 / (2π)) ^ |ι|`. -/
theorem formalDim_schrodingerWeyl {s : ℝ} (hs : s ≠ 0) :
    (isContUnitaryProjectiveRep_schrodingerWeyl (ι := ι) s).formalDim
        (isTopIrreducible_schrodingerWeyl hs)
        (isSquareIntegrableProjRep_schrodingerWeyl hs) =
      (s ^ 2 / (2 * Real.pi)) ^ Fintype.card ι := by
  let α : ℝ := s / Real.sqrt (2 * Real.pi)
  have hα : α ≠ 0 := by positivity
  have hfd :=
    (isContUnitaryProjectiveRep_schrodingerWeyl (ι := ι) s).formalDim_eq_inv_integral_norm_sq
      (isTopIrreducible_schrodingerWeyl hs)
      (isSquareIntegrableProjRep_schrodingerWeyl hs)
      (norm_euclideanVacuumState (ι := ι))
  rw [hfd]
  have hfn :
      (fun g : EuclideanWeylPhase ι ↦
        ‖⟪schrodingerWeylOp s g (euclideanVacuumState ι), euclideanVacuumState ι⟫_ℂ‖ ^ 2) =
      fun g : EuclideanWeylPhase ι ↦
        (Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖g.toAdd‖ ^ 2 : ℂ))).re := by
    ext g
    rw [schrodingerWeylOp_apply, ← inner_conj_symm, inner_euclideanVacuumState_tfShiftLp,
      norm_conj, Complex.norm_exp]
    have hcast :
        -(Real.pi / 2 : ℂ) * (‖α • g.toAdd‖ ^ 2 : ℂ) =
          Complex.ofReal (-(Real.pi / 2) * (α ^ 2 * ‖g.toAdd‖ ^ 2)) := by
      rw [← Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re, ← Real.exp_nat_mul]
    have hre :
        (Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖g.toAdd‖ ^ 2 : ℂ))).re =
          Real.exp (-(Real.pi * α ^ 2) * ‖g.toAdd‖ ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.exp_ofReal_re]
    rw [hre]
    congr 1
    push_cast
    ring
  rw [hfn]
  have hpos : 0 < ((Real.pi * α ^ 2 : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hint_C :
      Integrable (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦
        Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ)))
        (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) := by
    convert (SchwartzMap.gaussian (V := EuclideanSpace ℝ (ι ⊕ ι))
      (b := ((Real.pi * α ^ 2 : ℝ) : ℂ)) hpos).integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι)))) using 1
    ext v
    simp [SchwartzMap.gaussian_apply]
  have hint_re :
      (∫ v : EuclideanSpace ℝ (ι ⊕ ι),
        (Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ))).re) =
      (∫ v : EuclideanSpace ℝ (ι ⊕ ι),
        Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ))).re :=
    integral_re hint_C
  change (∫ v : EuclideanSpace ℝ (ι ⊕ ι),
      (Complex.exp (-((Real.pi * α ^ 2 : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ))).re)⁻¹ =
    (s ^ 2 / (2 * Real.pi)) ^ Fintype.card ι
  rw [hint_re, GaussianFourier.integral_cexp_neg_mul_sq_norm hpos]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (ι ⊕ ι)) = 2 * Fintype.card ι := by
    rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  rw [hdim]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase :
      (Real.pi : ℂ) / ((Real.pi * α ^ 2 : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hbase, show ((2 * Fintype.card ι : ℕ) : ℂ) / 2 = (Fintype.card ι : ℂ) by
    push_cast; ring]
  rw [Complex.cpow_natCast, ← Complex.ofReal_pow, Complex.ofReal_re, inv_pow, inv_inv]
  have hα2 : α ^ 2 = s ^ 2 / (2 * Real.pi) := by
    dsimp [α]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  rw [hα2]

/-- At the GKP scale `s = √(2π)`, the Schrödinger-Weyl formal dimension equals `1` (so the
Plancherel measure equals the pushforward of Lebesgue measure). -/
theorem formalDim_schrodingerWeyl_sqrt_two_pi :
    (isContUnitaryProjectiveRep_schrodingerWeyl (ι := ι) (Real.sqrt (2 * Real.pi))).formalDim
        (isTopIrreducible_schrodingerWeyl (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
        (isSquareIntegrableProjRep_schrodingerWeyl
          (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))) = 1 := by
  rw [formalDim_schrodingerWeyl (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
    Real.sq_sqrt (by positivity), div_self (by positivity), one_pow]

end SchrodingerWeyl

end QuantumHarmonic

end
