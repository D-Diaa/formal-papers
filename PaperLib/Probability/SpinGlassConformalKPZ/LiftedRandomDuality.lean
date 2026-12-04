module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianParisiCascade
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Tilted

/-!
# Stationarized Fully Lifted Random Duality Theory (sfl RDT) Foundations

Under standard Lean axioms, this module formalizes the mathematical framework of stationarized
fully lifted random duality theory (sfl RDT) for bilinearly indexed Gaussian processes on Euclidean
spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`:

1. **Admissible overlap/exponent parameters and level measures**:
   `IsSflRdtParams d p q c` (`r = d + 1` lifting levels, with `d` non-trivial inner Parisi
   cascade levels), `IsSflRdtCParams d c`, increments `sflRdtB`, `sflRdtC`, Gaussian product level
   measure `sflRdtLevelMeasure`, nested cascade functional `sflRdtPhi`, lifted log-partition limit
   `sflRdtPsiSInf`, random primal `sflRdtPrimal`, random dual `sflRdtDual`, shell aggregator
   `sflRdtShellAgg`, and `(p, q)` / full stationarity predicates `IsSflRdtStationaryPQ`,
   `IsSflRdtStationary`.
2. **Unconditional finite-`n` saddle-point bounds and `r = 1` base cases**:
   product-cascade projection lemmas, measurability/dominated-integrability preservation for
   `parisiCascadeSeq`, the quadratic upper/lower spherical variational functionals `sflRdtSphPhi`
   and `sflRdtSphQuad`, unconditional finite-`n` one-sided variational bounds
   `sflRdtSphPhi_le_sflRdtSphQuad` (`s = 1`) and `sflRdtSphQuad_le_sflRdtSphPhi` (`s = -1`),
   the exact `r = 1` (`d = 0`) chi-moment limit `tendsto_sflRdtSphPhi_d_zero`, stationary
   evaluator `sflRdtSphQuad_d_zero_stationary`, singleton exactness witnesses
   `sflRdtCompleteHypothesis_singleton` and `sflRdtModuloCHypothesis_singleton`, and
   threshold-sharpness witnesses.
3. **Named canonical external preprint hypotheses**:
   `IsSflRdtDualLimit`, `IsSflRdtPQDualLimit`, `SflRdtCompleteHypothesis`, and
   `SflRdtModuloCHypothesis` representing the full-lifting complete-frame and modulo-`m` principles
   of Stojnic (*Fully lifted random duality theory*, 2023; *Bilinearly indexed random processes --
   stationarization of fully lifted interpolation*, 2023).

## Main declarations

All public declarations below live in namespace `ProbabilityTheory`:

* `IsSflRdtParams`, `IsSflRdtCParams`, `sflRdtB`, `sflRdtC`, `sflRdtInnerB`, `sflRdtInnerExp`.
* `sflRdtLevelMeasure`, `sflRdtPhi`, `sflRdtHVec`, `sflRdtUVec`, `sflRdtD0`,
  `sflRdtPsiSInf`, `sflRdtPrimal`, `sflRdtDual`, `sflRdtShellAgg`, `IsSflRdtStationaryPQ`,
  `IsSflRdtStationary`.
* `sflRdtSphPhi`, `sflRdtSphQuad`, `sflRdtSphPhi_le_sflRdtSphQuad`,
  `sflRdtSphQuad_le_sflRdtSphPhi`, `tendsto_sflRdtSphPhi_d_zero`,
  `sflRdtSphQuad_d_zero_stationary`, `sflRdtCompleteHypothesis_singleton`,
  `sflRdtModuloCHypothesis_singleton`, `sflRdtSphQuad_strict_gt_opt_witness`,
  `not_parisiThetaAdmissible_boundary_witness`.
* `SflRdtShells`, `SflRdtShellBdd`, `IsSflRdtDualLimit`, `IsSflRdtPQDualLimit`,
  `SflRdtCompleteHypothesis`, `SflRdtModuloCHypothesis`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Parameters, level measures, and sfl RDT functionals -/

section SflRdtDefs

/-- Admissible `r = d + 1` lifting parameters `(p, q, c : Fin (d + 2) → ℝ)`:
`p` and `q` are antitone overlap vectors starting at `1` (`k = 1`) and ending at `0` (`k = r + 1`),
and `c` satisfies `c 0 = 1`, `c (r + 1) = 0`, and `0 < c k` at all inner levels `1 ≤ k ≤ d`. -/
@[expose] def IsSflRdtParams (d : ℕ) (p q c : Fin (d + 2) → ℝ) : Prop :=
  p 0 = 1 ∧ p (Fin.last (d + 1)) = 0 ∧ Antitone p ∧
  q 0 = 1 ∧ q (Fin.last (d + 1)) = 0 ∧ Antitone q ∧
  c 0 = 1 ∧ c (Fin.last (d + 1)) = 0 ∧ ∀ k : Fin d, 0 < c k.castSucc.succ

@[simp] lemma isSflRdtParams_def (d : ℕ) (p q c : Fin (d + 2) → ℝ) :
    IsSflRdtParams d p q c ↔
      p 0 = 1 ∧ p (Fin.last (d + 1)) = 0 ∧ Antitone p ∧
      q 0 = 1 ∧ q (Fin.last (d + 1)) = 0 ∧ Antitone q ∧
      c 0 = 1 ∧ c (Fin.last (d + 1)) = 0 ∧ ∀ k : Fin d, 0 < c k.castSucc.succ := Iff.rfl

/-- Admissible `r = d + 1` inner cascade exponent vector `c : Fin (d + 2) → ℝ`. -/
@[expose] def IsSflRdtCParams (d : ℕ) (c : Fin (d + 2) → ℝ) : Prop :=
  c 0 = 1 ∧ c (Fin.last (d + 1)) = 0 ∧ ∀ k : Fin d, 0 < c k.castSucc.succ

@[simp] lemma isSflRdtCParams_def (d : ℕ) (c : Fin (d + 2) → ℝ) :
    IsSflRdtCParams d c ↔
      c 0 = 1 ∧ c (Fin.last (d + 1)) = 0 ∧ ∀ k : Fin d, 0 < c k.castSucc.succ := Iff.rfl

lemma IsSflRdtParams.cParams {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) : IsSflRdtCParams d c :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Canonical `r = 1` (`d = 0`) sfl RDT parameters `(![1, 0], ![1, 0], ![1, 0])`. -/
theorem isSflRdtParams_zero : IsSflRdtParams 0 ![1, 0] ![1, 0] ![1, 0] := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, fun k ↦ Fin.elim0 k⟩ <;>
    exact fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

lemma IsSflRdtParams.p_nonneg {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin (d + 2)) : 0 ≤ p i :=
  h.2.1 ▸ h.2.2.1 (Fin.le_last i)

lemma IsSflRdtParams.p_le_one {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin (d + 2)) : p i ≤ 1 :=
  h.1 ▸ h.2.2.1 (Fin.zero_le i)

lemma IsSflRdtParams.q_nonneg {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin (d + 2)) : 0 ≤ q i :=
  h.2.2.2.2.1 ▸ h.2.2.2.2.2.1 (Fin.le_last i)

lemma IsSflRdtParams.q_le_one {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin (d + 2)) : q i ≤ 1 :=
  h.2.2.2.1 ▸ h.2.2.2.2.2.1 (Fin.zero_le i)

lemma IsSflRdtParams.p_succ_le {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (k : Fin (d + 1)) : p k.succ ≤ p k.castSucc :=
  h.2.2.1 (Fin.castSucc_le_succ k)

lemma IsSflRdtParams.q_succ_le {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (k : Fin (d + 1)) : q k.succ ≤ q k.castSucc :=
  h.2.2.2.2.2.1 (Fin.castSucc_le_succ k)

lemma IsSflRdtParams.c_inner_pos {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (k : Fin d) : 0 < c k.castSucc.succ :=
  h.2.2.2.2.2.2.2.2 k

/-- Overlap square-root increment `b_k = √(p_{k-1} - p_k)` for `k ∈ {0, ..., d}`. -/
@[expose] def sflRdtB {d : ℕ} (p : Fin (d + 2) → ℝ) (k : Fin (d + 1)) : ℝ :=
  √(p k.castSucc - p k.succ)

/-- Overlap square-root increment `c_k = √(q_{k-1} - q_k)` for `k ∈ {0, ..., d}`. -/
@[expose] def sflRdtC {d : ℕ} (q : Fin (d + 2) → ℝ) (k : Fin (d + 1)) : ℝ :=
  √(q k.castSucc - q k.succ)

lemma sflRdtB_def {d : ℕ} (p : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    sflRdtB p k = √(p k.castSucc - p k.succ) := rfl

lemma sflRdtC_def {d : ℕ} (q : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    sflRdtC q k = √(q k.castSucc - q k.succ) := rfl

lemma sflRdtB_sq {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (k : Fin (d + 1)) : sflRdtB p k ^ 2 = p k.castSucc - p k.succ :=
  Real.sq_sqrt (sub_nonneg.mpr (h.p_succ_le k))

lemma sflRdtC_sq {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (k : Fin (d + 1)) : sflRdtC q k ^ 2 = q k.castSucc - q k.succ :=
  Real.sq_sqrt (sub_nonneg.mpr (h.q_succ_le k))

private lemma sum_sub_fin_succ : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
    ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f (Fin.last n)
  | 0, _ => by simp
  | _ + 1, f => by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
      rw [sum_sub_fin_succ (fun i ↦ f i.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- Normalization of `b` increments: `∑ k, (sflRdtB p k)^2 = 1`. -/
theorem sum_sflRdtB_sq {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) : ∑ k : Fin (d + 1), sflRdtB p k ^ 2 = 1 := by
  simp_rw [sflRdtB_sq h, sum_sub_fin_succ p, h.1, h.2.1, sub_zero]

/-- Normalization of `c` increments: `∑ k, (sflRdtC q k)^2 = 1`. -/
theorem sum_sflRdtC_sq {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) : ∑ k : Fin (d + 1), sflRdtC q k ^ 2 = 1 := by
  simp_rw [sflRdtC_sq h, sum_sub_fin_succ q, h.2.2.2.1, h.2.2.2.2.1, sub_zero]

/-- Inner Parisi cascade exponents ordered from outermost (`k = r`) to innermost (`k = 2`). -/
@[expose] def sflRdtInnerExp {d : ℕ} (c : Fin (d + 2) → ℝ) (i : Fin d) : ℝ :=
  c (Fin.rev i).castSucc.succ

/-- Inner `b` coefficients aligned with `sflRdtInnerExp` for `parisiThetaSeq`. -/
@[expose] def sflRdtInnerB {d : ℕ} (p : Fin (d + 2) → ℝ) (i : Fin d) : ℝ :=
  sflRdtB p (Fin.rev i).castSucc

lemma sflRdtInnerExp_pos {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin d) : 0 < sflRdtInnerExp c i :=
  h.c_inner_pos (Fin.rev i)

lemma sflRdtInnerExp_ne_zero {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (i : Fin d) : sflRdtInnerExp c i ≠ 0 :=
  (sflRdtInnerExp_pos h i).ne'

/-- Single-level Gaussian measure for `(u^{(2,k)}, h^{(k)}) ∈ ℝ^m × ℝ^n`. -/
@[expose] def sflRdtLevelMeasure (m n : ℕ) : Measure ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)

lemma sflRdtLevelMeasure_def (m n : ℕ) :
    sflRdtLevelMeasure m n = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := rfl

lemma isProbabilityMeasure_sflRdtLevelMeasure (m n : ℕ) :
    IsProbabilityMeasure (sflRdtLevelMeasure m n) := by
  rw [sflRdtLevelMeasure_def]; infer_instance

/-- Nested `r = d + 1` Parisi log-moment functional `φ(F, c)` with outer Gaussian expectation over
`u_{r+1}` and inner `parisiCascadeSeq` over `u_r, ..., u_2`. -/
@[expose] def sflRdtPhi (d m n : ℕ) (c : Fin (d + 2) → ℝ)
    (F : (Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) → ℝ) : ℝ :=
  ∫ u_out : (Fin m → ℝ) × (Fin n → ℝ),
    parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
      (fun v ↦ F (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
        (fun j ↦ v (Fin.rev j)) u_out))
    ∂(sflRdtLevelMeasure m n)

/-- Gaussian linear combination `∑_{k=2}^{r+1} c_k h^{(k)}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def sflRdtHVec {d n : ℕ} (q : Fin (d + 2) → ℝ)
    (u : Fin (d + 1) → Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ∑ k : Fin (d + 1), sflRdtC q k * u k i

/-- Gaussian linear combination `∑_{k=2}^{r+1} b_k u^{(2,k)}` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def sflRdtUVec {d m : ℕ} (p : Fin (d + 2) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ∑ k : Fin (d + 1), sflRdtB p k * u k i

/-- Core bilinearly indexed extremum observable `D_{0,S,∞}` on norm shells `{x ∈ X | ‖x‖ = x₀}`
and `{y ∈ Y | ‖y‖ = y₀}`. -/
@[expose] def sflRdtD0 (d m n : ℕ) (fS : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (p q : Fin (d + 2) → ℝ) (x₀ y₀ s : ℝ)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  let hVec := sflRdtHVec q (fun k ↦ (u k).2)
  let uVec := sflRdtUVec p (fun k ↦ (u k).1)
  sSup ((fun x ↦ s * sSup ((fun y ↦
    fS x + √(n : ℝ) * y₀ * ⟪hVec, x⟫ + √(n : ℝ) * x₀ * ⟪y, uVec⟫) ''
    {y ∈ Y | ‖y‖ = y₀})) '' {x ∈ X | ‖x‖ = x₀})

/-- Scaled sfl RDT log-partition limit `ψ_{S,∞} = n⁻¹ φ(D_{0,S,∞}, c)`. -/
@[expose] def sflRdtPsiSInf (d m n : ℕ) (fS : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (p q c : Fin (d + 2) → ℝ) (x₀ y₀ s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sflRdtPhi d m n c (sflRdtD0 d m n fS X Y p q x₀ y₀ s)

/-- Random primal functional `ψ_{rp} = - sup_{x ∈ X} (s * sup_{y ∈ Y} (f(x) + ⟨y, G x⟩))`. -/
@[expose] def sflRdtPrimal (m n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (s : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  -(sSup ((fun x ↦ s * sSup ((fun y ↦ f x + ⟪y, G.toEuclideanLin x⟫) '' Y)) '' X))

/-- Fully lifted random dual functional `ψ_{rd}` at shell radii `(x₀, y₀)` and sign `s`. -/
@[expose] def sflRdtDual (d m n : ℕ) (fS : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (p q c : Fin (d + 2) → ℝ) (x₀ y₀ s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x₀ ^ 2 * y₀ ^ 2 *
      (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
    sflRdtPsiSInf d m n fS X Y p q c x₀ y₀ s

/-- Shell-radius aggregation over norm strata `(x₀ ∈ X₀, y₀ ∈ Y₀)`:
for `s = 1`, `sInf_{x₀ ∈ X₀} sInf_{y₀ ∈ Y₀} L x₀ y₀`;
for `s = -1`, `sInf_{x₀ ∈ X₀} sSup_{y₀ ∈ Y₀} L x₀ y₀`. -/
@[expose] def sflRdtShellAgg (X₀ Y₀ : Set ℝ) (s : ℝ) (L : ℝ → ℝ → ℝ) : ℝ :=
  sInf ((fun x₀ ↦ if s = 1 then sInf ((L x₀) '' Y₀) else sSup ((L x₀) '' Y₀)) '' X₀)

@[simp] lemma sflRdtShellAgg_def (X₀ Y₀ : Set ℝ) (s : ℝ) (L : ℝ → ℝ → ℝ) :
    sflRdtShellAgg X₀ Y₀ s L =
      sInf ((fun x₀ ↦ if s = 1 then sInf ((L x₀) '' Y₀) else sSup ((L x₀) '' Y₀)) '' X₀) := rfl

lemma sflRdtDual_d_zero (m n : ℕ) (fS : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (p q c : Fin 2 → ℝ) (hc : c (Fin.last 1) = 0) (x₀ y₀ s : ℝ) :
    sflRdtDual 0 m n fS X Y p q c x₀ y₀ s = -sflRdtPsiSInf 0 m n fS X Y p q c x₀ y₀ s := by
  rw [sflRdtDual, Fin.sum_univ_one]
  have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [h1, hc]; ring

/-- Modulo-`m` (`(p, q)`-only) stationarity at all inner lifting indices `k ∈ {2, ..., r}`
(`Fin.castSucc.succ` for `k : Fin d`), formulated as `HasDerivWithinAt` on each admissible
monotone coordinate interval `[p_{k+1}, p_{k-1}]` and `[q_{k+1}, q_{k-1}]`. -/
@[expose] def IsSflRdtStationaryPQ {d : ℕ}
    (Φ : (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ)
    (p q c : Fin (d + 2) → ℝ) : Prop :=
  ∀ k : Fin d,
    let idx := k.castSucc.succ
    HasDerivWithinAt (fun t ↦ Φ (Function.update p idx t) q c) 0
        (Icc (p k.succ.succ) (p k.castSucc.castSucc)) (p idx) ∧
      HasDerivWithinAt (fun t ↦ Φ p (Function.update q idx t) c) 0
        (Icc (q k.succ.succ) (q k.castSucc.castSucc)) (q idx)

/-- Full sfl RDT stationarity in `(p, q, c)` at all inner lifting indices `k ∈ {2, ..., r}`. -/
@[expose] def IsSflRdtStationary {d : ℕ}
    (Φ : (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ)
    (p q c : Fin (d + 2) → ℝ) : Prop :=
  IsSflRdtStationaryPQ Φ p q c ∧
    ∀ k : Fin d, HasDerivAt (fun t ↦ Φ p q (Function.update c k.castSucc.succ t)) 0
      (c k.castSucc.succ)

/-- Shell-decomposition, continuity, and compactness conditions for multi-radii `(X₀, Y₀)`. -/
@[expose] def SflRdtShells (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) : Prop :=
  ∀ᶠ n in atTop, (∀ x ∈ X n, ‖x‖ ∈ X₀) ∧ (∀ y ∈ Y n, ‖y‖ ∈ Y₀) ∧ ContinuousOn (f n) (X n) ∧
    (∀ x₀ ∈ X₀, {x ∈ X n | ‖x‖ = x₀}.Nonempty ∧ IsCompact {x ∈ X n | ‖x‖ = x₀}) ∧
    (∀ y₀ ∈ Y₀, {y ∈ Y n | ‖y‖ = y₀}.Nonempty ∧ IsCompact {y ∈ Y n | ‖y‖ = y₀})

lemma sflRdtShells_def (m : ℕ → ℕ) (X : ∀ n, Set (EuclideanSpace ℝ (Fin n)))
    (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) :
    SflRdtShells m X Y f X₀ Y₀ ↔
      ∀ᶠ n in atTop, (∀ x ∈ X n, ‖x‖ ∈ X₀) ∧ (∀ y ∈ Y n, ‖y‖ ∈ Y₀) ∧ ContinuousOn (f n) (X n) ∧
        (∀ x₀ ∈ X₀, {x ∈ X n | ‖x‖ = x₀}.Nonempty ∧ IsCompact {x ∈ X n | ‖x‖ = x₀}) ∧
        (∀ y₀ ∈ Y₀, {y ∈ Y n | ‖y‖ = y₀}.Nonempty ∧ IsCompact {y ∈ Y n | ‖y‖ = y₀}) := Iff.rfl

/-- Boundedness guards ensuring `sInf`/`sSup` over `(X₀, Y₀)` in `sflRdtShellAgg` are defined. -/
@[expose] def SflRdtShellBdd (X₀ Y₀ : Set ℝ) (s : ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  (∀ x₀ ∈ X₀, if s = 1 then BddBelow ((L x₀) '' Y₀) else BddAbove ((L x₀) '' Y₀)) ∧
    BddBelow ((fun x₀ ↦ if s = 1 then sInf ((L x₀) '' Y₀) else sSup ((L x₀) '' Y₀)) '' X₀)

lemma sflRdtShellBdd_def (X₀ Y₀ : Set ℝ) (s : ℝ) (L : ℝ → ℝ → ℝ) :
    SflRdtShellBdd X₀ Y₀ s L ↔
      (∀ x₀ ∈ X₀, if s = 1 then BddBelow ((L x₀) '' Y₀) else BddAbove ((L x₀) '' Y₀)) ∧
        BddBelow ((fun x₀ ↦
          if s = 1 then sInf ((L x₀) '' Y₀) else sSup ((L x₀) '' Y₀)) '' X₀) := Iff.rfl

end SflRdtDefs

/-! ### 2. Product-space cascade projections, measurability, and spherical saddle bounds -/

section CascadeProps

private lemma measurable_fin_cons {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)] :
    Measurable (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons (α := Ω) p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

/-- Measurability of `a ↦ parisiCascadeSeq μ m (fun v ↦ F (a, v))` from joint measurability. -/
lemma measurable_parisiCascadeSeq.{u} :
    ∀ {k : ℕ} {α : Type u} [MeasurableSpace α] {Ω : Fin k → Type u}
      [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
      [∀ i, IsProbabilityMeasure (μ i)] (m : Fin k → ℝ)
      {F : α × (∀ i, Ω i) → ℝ}, Measurable F →
      Measurable (fun a : α ↦ parisiCascadeSeq μ m fun v ↦ F (a, v))
  | 0, _, _, _, _, _, _, _, _, hF => by
      simp only [parisiCascadeSeq_zero]; exact hF.comp (measurable_id.prodMk measurable_const)
  | k + 1, α, _, Ω, _, μ, _, m, F, hF => by
      let F' : (α × Ω 0) × (∀ i : Fin k, Ω i.succ) → ℝ :=
        fun q ↦ F (q.1.1, Fin.cons (α := Ω) q.1.2 q.2)
      have hsub := measurable_parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (F := F') (hF.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fin_cons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      have hexp : StronglyMeasurable (fun q : α × Ω 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            fun v ↦ F (q.1, Fin.cons (α := Ω) q.2 v))) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul hsub)).stronglyMeasurable
      simpa only [parisiCascadeSeq_succ, parisiLogMoment_def, Function.comp_apply] using
        (Real.measurable_log.comp hexp.integral_prod_right.measurable).const_mul _

private lemma parisiCascadeIntegrable_of_le_aux :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i) {F G : (∀ i, Ω i) → ℝ},
      Measurable F → (∀ x, F x ≤ G x) → ParisiCascadeIntegrable μ m G →
      ParisiCascadeIntegrable μ m F ∧ parisiCascadeSeq μ m F ≤ parisiCascadeSeq μ m G
  | 0, _, _, _, _, _, _, F, G, _, hFG, _ => ⟨trivial, hFG _⟩
  | _ + 1, _, _, μ, _, m, hm, F, G, hFm, hFG, hG => by
      have hslice (u₀) := parisiCascadeIntegrable_of_le_aux (fun i ↦ μ i.succ)
        (fun i ↦ m i.succ) (fun i ↦ hm i.succ)
        (hFm.comp (measurable_fin_cons.comp (measurable_const.prodMk measurable_id)))
        (fun v ↦ hFG (Fin.cons u₀ v)) (hG.1 u₀)
      have hm_seq : Measurable (fun u₀ ↦ parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          fun v ↦ F (Fin.cons u₀ v)) :=
        measurable_parisiCascadeSeq _ _ (hFm.comp measurable_fin_cons)
      have hint_F : Integrable (fun u₀ ↦ Real.exp (m 0 * parisiCascadeSeq (fun i ↦ μ i.succ)
          (fun i ↦ m i.succ) fun v ↦ F (Fin.cons u₀ v))) (μ 0) := by
        refine hG.2.mono' ((Real.continuous_exp.measurable.comp
          (measurable_const.mul hm_seq)).aestronglyMeasurable) (ae_of_all _ fun u₀ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hslice u₀).2 (hm 0).le)
      have hF_int : ParisiCascadeIntegrable μ m F := ⟨fun u₀ ↦ (hslice u₀).1, hint_F⟩
      exact ⟨hF_int, parisiCascadeSeq_mono μ m hm hFG hF_int hG⟩

/-- If `F` is measurable, bounded above pointwise by `G`, and `ParisiCascadeIntegrable μ m G`
with `∀ i, 0 < m i`, then `ParisiCascadeIntegrable μ m F`. -/
lemma parisiCascadeIntegrable_of_le {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) {F G : (∀ i, Ω i) → ℝ}
    (hFm : Measurable F) (hFG : ∀ x, F x ≤ G x) (hG : ParisiCascadeIntegrable μ m G) :
    ParisiCascadeIntegrable μ m F :=
  (parisiCascadeIntegrable_of_le_aux μ m hm hFm hFG hG).1

/-- Integrability preservation for product-space additive decoupling of `parisiCascadeSeq`. -/
lemma parisiCascadeIntegrable_pi_sum {ι : Type*} [Fintype ι] :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
      (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
      (m : Fin k → ℝ) (_ : ∀ j, m j ≠ 0) (f : ι → (∀ j, Ω j) → ℝ)
      (_ : ∀ a, ParisiCascadeIntegrable μ m (f a)),
      ParisiCascadeIntegrable (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
        (fun u ↦ ∑ a : ι, f a fun j ↦ u j a)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | k + 1, Ω, _, μ, _, m, hm, f, hf => by
      let μ' := fun i : Fin k ↦ μ i.succ; let m' := fun i : Fin k ↦ m i.succ
      let μPi (j : Fin (k + 1)) := Measure.pi fun _ : ι ↦ μ j
      let g : ι → Ω 0 → ℝ := fun a x ↦ parisiCascadeSeq μ' m' fun w ↦ f a (Fin.cons x w)
      have harg (u₀ : ι → Ω 0) : (fun v : ∀ i : Fin k, ι → Ω i.succ ↦
          ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
          fun v ↦ ∑ a : ι, f a (Fin.cons (α := Ω) (u₀ a) fun i ↦ v i a) := by
        ext v; exact Finset.sum_congr rfl fun a _ ↦ congrArg (f a) (funext fun j ↦
          Fin.cases rfl (fun _ ↦ rfl) j)
      have hslice_eq (u₀ : ι → Ω 0) :
          parisiCascadeSeq (fun i ↦ μPi i.succ) m'
              (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            ∑ a : ι, g a (u₀ a) := by
        rw [harg u₀]; exact parisiCascadeSeq_pi_sum μ' m' (fun i ↦ hm i.succ)
          (fun a w ↦ f a (Fin.cons (u₀ a) w)) (fun a ↦ (hf a).1 (u₀ a))
      refine ⟨fun u₀ ↦ harg u₀ ▸ parisiCascadeIntegrable_pi_sum μ' m' (fun i ↦ hm i.succ)
          (fun a w ↦ f a (Fin.cons (u₀ a) w)) (fun a ↦ (hf a).1 (u₀ a)), ?_⟩
      rw [show (fun u₀ : ι → Ω 0 ↦ Real.exp (m 0 * parisiCascadeSeq (fun i ↦ μPi i.succ) m'
            (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a))) =
            fun u₀ ↦ ∏ a : ι, Real.exp (m 0 * g a (u₀ a)) by
          ext u₀; rw [hslice_eq u₀, Finset.mul_sum, Real.exp_sum]]
      exact Integrable.fintype_prod fun a ↦ (hf a).2

/-- Collapse of `parisiCascadeSeq` on a product family when the observable depends only on the
first coordinate. -/
theorem parisiCascadeSeq_prod_fst :
    ∀ {k : ℕ} {Ω₁ Ω₂ : Fin k → Type*} [∀ i, MeasurableSpace (Ω₁ i)]
      [∀ i, MeasurableSpace (Ω₂ i)]
      (μ₁ : ∀ i, Measure (Ω₁ i)) [∀ i, IsProbabilityMeasure (μ₁ i)]
      (μ₂ : ∀ i, Measure (Ω₂ i)) [∀ i, IsProbabilityMeasure (μ₂ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0) (G : (∀ i, Ω₁ i) → ℝ),
      parisiCascadeSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m (fun w ↦ G (fun i ↦ (w i).1)) =
        parisiCascadeSeq μ₁ m G
  | 0, _, _, _, _, _, _, _, _, _, _, G => by
      simpa only [parisiCascadeSeq_zero] using congrArg G (funext fun i ↦ Fin.elim0 i)
  | _ + 1, Ω₁, Ω₂, _, _, μ₁, _, μ₂, _, m, hm, G => by
      have ih (u₁) := parisiCascadeSeq_prod_fst (fun i ↦ μ₁ i.succ) (fun i ↦ μ₂ i.succ)
        (fun i ↦ m i.succ) (fun i ↦ hm i.succ) (fun v ↦ G (Fin.cons (α := Ω₁) u₁ v))
      have hcongr : (fun u₀ : Ω₁ 0 × Ω₂ 0 ↦ parisiCascadeSeq
          (fun i ↦ (μ₁ i.succ).prod (μ₂ i.succ)) (fun i ↦ m i.succ)
          (fun v ↦ G (fun i ↦ (Fin.cons (α := fun j ↦ Ω₁ j × Ω₂ j) u₀ v i).1))) =
          fun u₀ ↦ parisiCascadeSeq (fun i ↦ μ₁ i.succ) (fun i ↦ m i.succ)
            fun v ↦ G (Fin.cons (α := Ω₁) u₀.1 v) := by
        ext u₀; rw [show (fun v : ∀ i, Ω₁ i.succ × Ω₂ i.succ ↦
            G (fun i ↦ (Fin.cons (α := fun j ↦ Ω₁ j × Ω₂ j) u₀ v i).1)) =
          fun v ↦ G (Fin.cons (α := Ω₁) u₀.1 fun i ↦ (v i).1) by
          ext v; exact congrArg G (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i), ih u₀.1]
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ, hcongr, parisiLogMoment_def,
        parisiLogMoment_def, integral_fun_fst (fun u₁ : Ω₁ 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ μ₁ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (Fin.cons (α := Ω₁) u₁ v)))), probReal_univ, one_smul]

/-- Collapse of `parisiCascadeSeq` on a product family when the observable depends only on the
second coordinate. -/
theorem parisiCascadeSeq_prod_snd :
    ∀ {k : ℕ} {Ω₁ Ω₂ : Fin k → Type*} [∀ i, MeasurableSpace (Ω₁ i)]
      [∀ i, MeasurableSpace (Ω₂ i)]
      (μ₁ : ∀ i, Measure (Ω₁ i)) [∀ i, IsProbabilityMeasure (μ₁ i)]
      (μ₂ : ∀ i, Measure (Ω₂ i)) [∀ i, IsProbabilityMeasure (μ₂ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0) (G : (∀ i, Ω₂ i) → ℝ),
      parisiCascadeSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m (fun w ↦ G (fun i ↦ (w i).2)) =
        parisiCascadeSeq μ₂ m G
  | 0, _, _, _, _, _, _, _, _, _, _, G => by
      simpa only [parisiCascadeSeq_zero] using congrArg G (funext fun i ↦ Fin.elim0 i)
  | _ + 1, Ω₁, Ω₂, _, _, μ₁, _, μ₂, _, m, hm, G => by
      have ih (u₂) := parisiCascadeSeq_prod_snd (fun i ↦ μ₁ i.succ) (fun i ↦ μ₂ i.succ)
        (fun i ↦ m i.succ) (fun i ↦ hm i.succ) (fun v ↦ G (Fin.cons (α := Ω₂) u₂ v))
      have hcongr : (fun u₀ : Ω₁ 0 × Ω₂ 0 ↦ parisiCascadeSeq
          (fun i ↦ (μ₁ i.succ).prod (μ₂ i.succ)) (fun i ↦ m i.succ)
          (fun v ↦ G (fun i ↦ (Fin.cons (α := fun j ↦ Ω₁ j × Ω₂ j) u₀ v i).2))) =
          fun u₀ ↦ parisiCascadeSeq (fun i ↦ μ₂ i.succ) (fun i ↦ m i.succ)
            fun v ↦ G (Fin.cons (α := Ω₂) u₀.2 v) := by
        ext u₀; rw [show (fun v : ∀ i, Ω₁ i.succ × Ω₂ i.succ ↦
            G (fun i ↦ (Fin.cons (α := fun j ↦ Ω₁ j × Ω₂ j) u₀ v i).2)) =
          fun v ↦ G (Fin.cons (α := Ω₂) u₀.2 fun i ↦ (v i).2) by
          ext v; exact congrArg G (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i), ih u₀.2]
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ, hcongr, parisiLogMoment_def,
        parisiLogMoment_def, integral_fun_snd (fun u₂ : Ω₂ 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ μ₂ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (Fin.cons (α := Ω₂) u₂ v)))), probReal_univ, one_smul]

/-- Collapse of `sflRdtPhi` onto the first (`u`) Gaussian factor. -/
theorem sflRdtPhi_fst_eq {d m n : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (G : (Fin (d + 1) → Fin m → ℝ) → ℝ) :
    sflRdtPhi d m n c (fun u ↦ G (fun k ↦ (u k).1)) =
      ∫ u_out : Fin m → ℝ,
        parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out))
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := inferInstance
  have hinner (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
        (fun v ↦ G (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
          (fun j ↦ v (Fin.rev j)) u_out k).1)) =
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out.1)) := by
    rw [show (fun v : Fin d → (Fin m → ℝ) × (Fin n → ℝ) ↦ G (fun k ↦ (Fin.snoc
        (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (fun j ↦ v (Fin.rev j)) u_out k).1)) =
      fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ (v (Fin.rev j)).1) u_out.1) by
        ext v; exact congrArg G (funext fun k ↦
          Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) k),
      sflRdtLevelMeasure_def]
    exact parisiCascadeSeq_prod_fst (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (sflRdtInnerExp_ne_zero h)
      (fun w ↦ G (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ w (Fin.rev j)) u_out.1))
  simp only [sflRdtPhi]; simp_rw [hinner]
  rw [sflRdtLevelMeasure_def, integral_fun_fst (fun u_out : Fin m → ℝ ↦
    parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out))), probReal_univ, one_smul]

/-- Collapse of `sflRdtPhi` onto the second (`h`) Gaussian factor. -/
theorem sflRdtPhi_snd_eq {d m n : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : IsSflRdtParams d p q c) (G : (Fin (d + 1) → Fin n → ℝ) → ℝ) :
    sflRdtPhi d m n c (fun u ↦ G (fun k ↦ (u k).2)) =
      ∫ u_out : Fin n → ℝ,
        parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) u_out))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := inferInstance
  have hinner (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
        (fun v ↦ G (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
          (fun j ↦ v (Fin.rev j)) u_out k).2)) =
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) u_out.2)) := by
    rw [show (fun v : Fin d → (Fin m → ℝ) × (Fin n → ℝ) ↦ G (fun k ↦ (Fin.snoc
        (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (fun j ↦ v (Fin.rev j)) u_out k).2)) =
      fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ (v (Fin.rev j)).2) u_out.2) by
        ext v; exact congrArg G (funext fun k ↦
          Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) k),
      sflRdtLevelMeasure_def]
    exact parisiCascadeSeq_prod_snd (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (sflRdtInnerExp_ne_zero h)
      (fun w ↦ G (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ w (Fin.rev j)) u_out.2))
  simp only [sflRdtPhi]; simp_rw [hinner]
  rw [sflRdtLevelMeasure_def, integral_fun_snd (fun u_out : Fin n → ℝ ↦
    parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (fun v ↦ G (Fin.snoc (α := fun _ ↦ Fin n → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out))), probReal_univ, one_smul]

/-- Spherical norm Parisi cascade functional `n⁻¹ φ(s √n ‖uVec‖₂, c)`. -/
@[expose] def sflRdtSphPhi (d m n : ℕ) (p c : Fin (d + 2) → ℝ) (s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sflRdtPhi d m n c (fun u ↦
    s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖)

/-- Asymptotic closed-form spherical quadratic evaluation at parameter `γSq` and sign `s`. -/
@[expose] def sflRdtSphQuad (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq s : ℝ) : ℝ :=
  s * γSq + α * (parisiThetaLogSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
    p (Fin.castSucc (Fin.last d)) /
      (2 * parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)))

lemma sflRdtSphQuad_d_zero (α : ℝ) (p c : Fin 2 → ℝ) (hp0 : p 0 = 1) (γSq : ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sflRdtSphQuad α 0 p c γSq s = s * (γSq + α / (4 * γSq)) := by
  simp only [sflRdtSphQuad, Fin.last_zero, Fin.castSucc_zero, hp0, parisiThetaLogSum_zero,
    parisiThetaSeq_zero, zero_add]
  rcases hs with rfl | rfl <;> ring

lemma sflRdtSphQuad_sign_reflection (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) :
    sflRdtSphQuad α d p c γSq (-1) = sflRdtSphQuad α d p c (-γSq) 1 := by
  simp only [sflRdtSphQuad, neg_one_mul, one_mul, mul_neg]

/-- Coordinate expansion of `sflRdtUVec` under `Fin.snoc` and `Fin.rev` ordering. -/
lemma sflRdtUVec_coord_eq {d m : ℕ} (p : Fin (d + 2) → ℝ)
    (v : Fin d → Fin m → ℝ) (u_out : Fin m → ℝ) (i : Fin m) :
    (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out)) i =
      sflRdtB p (Fin.last d) * u_out i + ∑ l : Fin d, sflRdtInnerB p l * v l i := by
  simp only [sflRdtUVec]
  rw [Fin.sum_univ_castSucc, add_comm, Fin.snoc_last]
  congr 1; rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [sflRdtInnerB, Fin.revPerm_apply, Fin.snoc_castSucc, Fin.rev_rev]

private lemma sflRdtUVec_quad_split {d m n : ℕ} (p : Fin (d + 2) → ℝ)
    {γSq s θ₀ : ℝ} (hθ₀ : s / (4 * γSq) = 1 / (2 * θ₀)) (u_out : Fin m → ℝ) :
    (fun v : Fin d → Fin m → ℝ ↦ s * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) =
      fun v ↦ (∑ i : Fin m, (sflRdtB p (Fin.last d) * u_out i +
        ∑ l : Fin d, sflRdtInnerB p l * v l i) ^ 2 / (2 * θ₀)) + s * γSq * (n : ℝ) := by
  ext v
  have hnorm : ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 = ∑ i : Fin m, (sflRdtB p (Fin.last d) * u_out i +
        ∑ l : Fin d, sflRdtInnerB p l * v l i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sflRdtUVec_coord_eq]
  rw [mul_add, hnorm, Finset.sum_div, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show s * ((sflRdtB p (Fin.last d) * u_out i +
        ∑ l : Fin d, sflRdtInnerB p l * v l i) ^ 2 / (4 * γSq)) =
      (s / (4 * γSq)) * (sflRdtB p (Fin.last d) * u_out i +
        ∑ l : Fin d, sflRdtInnerB p l * v l i) ^ 2 by ring, hθ₀]
    ring
  · ring

private lemma integrable_quad_out_term {d m : ℕ} (θ₀ a_out : ℝ) (a mexp : Fin d → ℝ)
    (i : Fin m) :
    Integrable (fun u_out : Fin m → ℝ ↦
      parisiThetaLogSum θ₀ a mexp + (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  have hsq : Integrable (fun u_out : Fin m → ℝ ↦ u_out i ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
  rw [show (fun u_out : Fin m → ℝ ↦ parisiThetaLogSum θ₀ a mexp +
      (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) = fun u_out ↦
    parisiThetaLogSum θ₀ a mexp + (a_out ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) * u_out i ^ 2 from
      funext fun _ ↦ by ring]
  exact (integrable_const _).add (hsq.const_mul _)

/-- Exact evaluation and integrability of the inner Gaussian quadratic cascade for `uVec`. -/
lemma sflRdtQuad_cascade_eval {d m n : ℕ}
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {γSq s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : γSq ≠ 0)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))
    (u_out : Fin m → ℝ) :
    let θ₀ := s * (2 * γSq)
    ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ s * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
          (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) ∧
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ s * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
            (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) =
        s * γSq * (n : ℝ) + ∑ i : Fin m,
          (parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
            (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
              (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) := by
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let a := sflRdtInnerB p; let mexp := sflRdtInnerExp c
  let a_out := sflRdtB p (Fin.last d); let θ₀ := s * (2 * γSq)
  have hθ₀_sq : s / (4 * γSq) = 1 / (2 * θ₀) := by
    rcases hs with rfl | rfl <;> dsimp only [θ₀] <;> field_simp [hγ] <;> ring
  let term : Fin m → (Fin d → ℝ) → ℝ :=
    fun i w ↦ (a_out * u_out i + ∑ l : Fin d, a l * w l) ^ 2 / (2 * θ₀)
  have hpi_int (i : Fin m) :=
    parisiCascadeIntegrable_sq_div_two θ₀ (a_out * u_out i) a mexp (sflRdtInnerExp_ne_zero h) hadm
  have hsum_int : ParisiCascadeIntegrable (fun _ : Fin d ↦ μm) mexp
      (fun v ↦ ∑ i : Fin m, term i (fun l ↦ v l i)) :=
    parisiCascadeIntegrable_pi_sum _ mexp (sflRdtInnerExp_ne_zero h) term hpi_int
  have hsplit := sflRdtUVec_quad_split (n := n) p hθ₀_sq u_out
  refine ⟨hsplit ▸ parisiCascadeIntegrable_add_const _ mexp (sflRdtInnerExp_ne_zero h) hsum_int _,
    ?_⟩
  rw [hsplit, parisiCascadeSeq_add_const _ mexp (sflRdtInnerExp_ne_zero h) hsum_int _,
    parisiCascadeSeq_pi_sum _ mexp (sflRdtInnerExp_ne_zero h) term hpi_int, add_comm]
  exact congrArg (s * γSq * n + ·) (Finset.sum_congr rfl fun i _ ↦
    parisiCascadeSeq_sq_div_two_eq θ₀ (a_out * u_out i) a mexp (sflRdtInnerExp_ne_zero h) hadm)

private lemma sflRdtSphQuad_eq_phi_sq {d m n : ℕ} (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {γSq s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : γSq ≠ 0)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    sflRdtSphQuad ((m : ℝ) / n) d p c γSq s =
      (n : ℝ)⁻¹ * sflRdtPhi d m n c (fun u ↦
        s * (‖sflRdtUVec p (fun k ↦ (u k).1)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let a := sflRdtInnerB p; let mexp := sflRdtInnerExp c
  let a_out := sflRdtB p (Fin.last d); let θ₀ := s * (2 * γSq)
  rw [sflRdtPhi_fst_eq h (fun w ↦ s * (‖sflRdtUVec p w‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)))]
  simp_rw [fun u_out ↦ (sflRdtQuad_cascade_eval (n := n) h hs hγ hadm u_out).2]
  have hint (i : Fin m) := integrable_quad_out_term θ₀ a_out a mexp i
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hint i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ hint i]
  have hterm_int (i : Fin m) : ∫ u_out : Fin m → ℝ,
      (parisiThetaLogSum θ₀ a mexp + (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) ∂μm =
      parisiThetaLogSum θ₀ a mexp + a_out ^ 2 / (2 * parisiThetaSeq θ₀ a mexp) := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    have hsq_g : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
    calc ∫ u_out : Fin m → ℝ, (parisiThetaLogSum θ₀ a mexp +
            (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) ∂μm
        = ∫ z : ℝ, (parisiThetaLogSum θ₀ a mexp +
            (a_out * z) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) ∂gaussianReal 0 1 := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      _ = ∫ z : ℝ, (parisiThetaLogSum θ₀ a mexp +
            (a_out ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) * z ^ 2) ∂gaussianReal 0 1 := by
          congr 1; ext z; ring
      _ = parisiThetaLogSum θ₀ a mexp + a_out ^ 2 / (2 * parisiThetaSeq θ₀ a mexp) := by
          rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, probReal_univ,
            one_smul, integral_const_mul, hsq_g, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm_int i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have ha_sq : a_out ^ 2 = p (Fin.castSucc (Fin.last d)) := by
    dsimp only [a_out]; rw [sflRdtB_sq h (Fin.last d), Fin.succ_last, h.2.1, sub_zero]
  rw [sflRdtSphQuad, ha_sq]; dsimp only [θ₀, a, mexp]; field_simp [hn_pos.ne']

private lemma sflRdtUVec_norm_le_quad {d m n : ℕ} (hn : 0 < n) (p : Fin (d + 2) → ℝ)
    {γSq : ℝ} (hγ : 0 < γSq) (u_out : Fin m → ℝ) (v : Fin d → Fin m → ℝ) :
    √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ≤
      ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4 : 0 < 4 * γSq := by positivity
  rw [← sub_nonneg, show ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ) -
      √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ =
    (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ - 2 * γSq * √(n : ℝ)) ^ 2 / (4 * γSq) by
    have hsn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [h4.ne']; nlinarith [hsn]]
  positivity

private lemma measurable_sflRdtUVec_norm_slice {d m : ℕ} (p : Fin (d + 2) → ℝ)
    (a : ℝ) (u_out : Fin m → ℝ) :
    Measurable (fun v : Fin d → Fin m → ℝ ↦ a * ‖sflRdtUVec p (Fin.snoc
      (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) := by
  refine (continuous_const.mul (continuous_norm.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)))).measurable
  rw [show (fun v : Fin d → Fin m → ℝ ↦ ∑ k, sflRdtB p k *
      Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) =
    fun v ↦ sflRdtB p (Fin.last d) * u_out i + ∑ l : Fin d, sflRdtInnerB p l * v l i from
      funext fun v ↦ sflRdtUVec_coord_eq p v u_out i]
  exact continuous_const.add (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply l)))

private lemma measurable_parisiCascadeSeq_uVec_norm {d m : ℕ} (p c : Fin (d + 2) → ℝ) (a : ℝ) :
    Measurable (fun u_out : Fin m → ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (fun v ↦ a * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
          (fun j ↦ v (Fin.rev j)) u_out)‖)) := by
  let F : (Fin m → ℝ) × (Fin d → Fin m → ℝ) → ℝ := fun q ↦ a * ‖sflRdtUVec p
    (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ q.2 (Fin.rev j)) q.1)‖
  have hF : Measurable F := by
    refine (continuous_const.mul (continuous_norm.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)))).measurable
    rw [show (fun q : (Fin m → ℝ) × (Fin d → Fin m → ℝ) ↦ ∑ k, sflRdtB p k *
        Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ q.2 (Fin.rev j)) q.1 k i) =
      fun q ↦ sflRdtB p (Fin.last d) * q.1 i + ∑ l : Fin d, sflRdtInnerB p l * q.2 l i from
        funext fun q ↦ sflRdtUVec_coord_eq p q.2 q.1 i]
    exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_finsetSum _ fun l _ ↦ continuous_const.mul
        ((continuous_apply i).comp ((continuous_apply l).comp continuous_snd)))
  exact measurable_parisiCascadeSeq _ _ (F := F) hF

private lemma integrable_parisiCascadeSeq_quad_out {d m n : ℕ}
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {γSq s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : γSq ≠ 0)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    Integrable (fun u_out : Fin m → ℝ ↦ parisiCascadeSeq
      (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (fun v ↦ s * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  simp_rw [fun u_out ↦ (sflRdtQuad_cascade_eval (n := n) h hs hγ hadm u_out).2]
  exact (integrable_const _).add
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_quad_out_term _ _ _ _ i)

/-- **Unconditional finite-`n` positive spherical saddle upper bound (`s = 1`)**. -/
theorem sflRdtSphPhi_le_sflRdtSphQuad {d m n : ℕ} (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c) {γSq : ℝ} (hγ : 0 < γSq)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    sflRdtSphPhi d m n p c 1 ≤ sflRdtSphQuad ((m : ℝ) / n) d p c γSq 1 := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := inferInstance
  have hadm1 : ParisiThetaAdmissible ((1 : ℝ) * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) :=
    by simpa only [one_mul] using hadm
  rw [sflRdtSphQuad_eq_phi_sq (m := m) hn h (Or.inl rfl) hγ.ne' hadm1, sflRdtSphPhi,
    sflRdtPhi_fst_eq h (fun w ↦ (1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec p w‖),
    sflRdtPhi_fst_eq h (fun w ↦ (1 : ℝ) * (‖sflRdtUVec p w‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  let μm := fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let F : (Fin m → ℝ) → (Fin d → Fin m → ℝ) → ℝ := fun u_out v ↦
    (1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖
  have hFG (u : Fin m → ℝ) (v : Fin d → Fin m → ℝ) :
      F u v ≤ (1 : ℝ) * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)) := by
    simpa only [F, one_mul] using sflRdtUVec_norm_le_quad hn p hγ u v
  have hG_int u := (sflRdtQuad_cascade_eval (m := m) (n := n) h (Or.inl rfl) hγ.ne' hadm1 u).1
  have hF_int u := parisiCascadeIntegrable_of_le μm (sflRdtInnerExp c) (sflRdtInnerExp_pos h)
    (measurable_sflRdtUVec_norm_slice p _ u) (hFG u) (hG_int u)
  have hle u := parisiCascadeSeq_mono μm _ (sflRdtInnerExp_pos h) (hFG u) (hF_int u) (hG_int u)
  have hG_out := integrable_parisiCascadeSeq_quad_out (m := m) (n := n) h (Or.inl rfl) hγ.ne' hadm1
  have hF_nn u : 0 ≤ parisiCascadeSeq μm (sflRdtInnerExp c) (F u) :=
    (parisiCascadeSeq_const _ _ (sflRdtInnerExp_ne_zero h) 0).symm.le.trans
      (parisiCascadeSeq_mono _ _ (sflRdtInnerExp_pos h) (fun v ↦ by dsimp [F]; positivity)
        (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero h) 0) (hF_int u))
  exact integral_mono (hG_out.mono'
    (measurable_parisiCascadeSeq_uVec_norm (m := m) p c _).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn u)]; exact hle u))
    hG_out hle

/-- **Unconditional finite-`n` negative spherical saddle lower bound (`s = -1`)**. -/
theorem sflRdtSphQuad_le_sflRdtSphPhi {d m n : ℕ} (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c) {γSq : ℝ} (hγ : 0 < γSq) :
    sflRdtSphQuad ((m : ℝ) / n) d p c γSq (-1) ≤ sflRdtSphPhi d m n p c (-1) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := inferInstance
  have hadm := (parisiThetaSeq_neg_of_neg (sflRdtInnerB p) (sflRdtInnerExp c)
    (show (-1 : ℝ) * (2 * γSq) < 0 by linarith) fun i ↦ (sflRdtInnerExp_pos h i).le).1
  rw [sflRdtSphQuad_eq_phi_sq (m := m) hn h (Or.inr rfl) hγ.ne' hadm, sflRdtSphPhi,
    sflRdtPhi_fst_eq h (fun w ↦ (-1 : ℝ) * (‖sflRdtUVec p w‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))),
    sflRdtPhi_fst_eq h (fun w ↦ (-1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec p w‖)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  let μm := fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let G : (Fin m → ℝ) → (Fin d → Fin m → ℝ) → ℝ := fun u_out v ↦
    (-1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖
  have hFG (u : Fin m → ℝ) (v : Fin d → Fin m → ℝ) :
      (-1 : ℝ) * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)) ≤ G u v := by
    linarith [sflRdtUVec_norm_le_quad hn p hγ u v]
  have hG_np_pt (u : Fin m → ℝ) (v : Fin d → Fin m → ℝ) : G u v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hG_int u := parisiCascadeIntegrable_of_le μm (sflRdtInnerExp c) (sflRdtInnerExp_pos h)
    (measurable_sflRdtUVec_norm_slice p _ u) (hG_np_pt u)
    (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero h) 0)
  have hF_int u := (sflRdtQuad_cascade_eval (m := m) (n := n) h (Or.inr rfl) hγ.ne' hadm u).1
  have hle u := parisiCascadeSeq_mono μm _ (sflRdtInnerExp_pos h) (hFG u) (hF_int u) (hG_int u)
  have hF_out := integrable_parisiCascadeSeq_quad_out (m := m) (n := n) h (Or.inr rfl) hγ.ne' hadm
  have hG_np u : parisiCascadeSeq μm (sflRdtInnerExp c) (G u) ≤ 0 :=
    (parisiCascadeSeq_mono _ _ (sflRdtInnerExp_pos h) (hG_np_pt u) (hG_int u)
      (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero h) 0)).trans
      (parisiCascadeSeq_const _ _ (sflRdtInnerExp_ne_zero h) 0).le
  exact integral_mono hF_out (hF_out.mono
    (measurable_parisiCascadeSeq_uVec_norm (m := m) p c _).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hG_np u),
        abs_of_nonpos ((hle u).trans (hG_np u))]
      exact neg_le_neg (hle u))) hle

/-- Exact finite-`n` formula for `sflRdtSphPhi` at `r = 1` (`d = 0`) in terms of `chiMeasure`. -/
theorem sflRdtSphPhi_d_zero_eq_chi {m n : ℕ} (hn : 0 < n) {p q c : Fin 2 → ℝ}
    (h : IsSflRdtParams 0 p q c) (s : ℝ) :
    sflRdtSphPhi 0 m n p c s =
      s * ((∫ x, x ∂(TauCeti.Probability.chiMeasure m 1)) / √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1 : p 1 = 0 := h.2.1
  have hb0 : sflRdtB p 0 = 1 := by simp [sflRdtB, h.1, hp1]
  rw [sflRdtSphPhi, sflRdtPhi_fst_eq h (fun w ↦ s * √(n : ℝ) * ‖sflRdtUVec p w‖)]
  simp only [parisiCascadeSeq_zero]
  have hvec (v₀ : Fin 0 → Fin m → ℝ) (u_out : Fin m → ℝ) :
      sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ) v₀ u_out) = WithLp.toLp 2 u_out := by
    ext i; dsimp only [sflRdtUVec]; rw [Fin.sum_univ_one]
    change sflRdtB p (Fin.last 0) * Fin.snoc (α := fun _ ↦ Fin m → ℝ) v₀ u_out (Fin.last 0) i = _
    rw [Fin.snoc_last]; change sflRdtB p 0 * u_out i = u_out i; rw [hb0, one_mul]
  rw [show (fun u_out : Fin m → ℝ ↦ s * √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc
      (α := fun _ ↦ Fin m → ℝ) (fun j : Fin 0 ↦ Fin.elim0 (Fin.rev j)) u_out)‖) =
    fun u_out ↦ (s * √(n : ℝ)) * ‖WithLp.toLp 2 u_out‖ from funext fun u_out ↦ by rw [hvec],
    integral_const_mul]
  have hchi : ∫ u_out : Fin m → ℝ, ‖WithLp.toLp 2 u_out‖
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∫ x, x ∂(TauCeti.Probability.chiMeasure m 1) := by
    have hmap := TauCeti.Probability.map_norm_pi_gaussianReal (ι := Fin m) (v := 1) one_ne_zero
    simp only [Fintype.card_fin, NNReal.coe_one, Real.sqrt_one] at hmap
    rw [← hmap]
    exact (integral_map (continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))).aemeasurable
      aestronglyMeasurable_id).symm
  rw [hchi]; have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hsn]; rw [Real.sq_sqrt hn_pos.le]; ring

/-- Exact `r = 1` (`d = 0`) asymptotic limit `sflRdtSphPhi 0 (m n) n p c s → s * √α`. -/
theorem tendsto_sflRdtSphPhi_d_zero {m : ℕ → ℕ} {α s : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {p q c : Fin 2 → ℝ} (h : IsSflRdtParams 0 p q c) :
    Tendsto (fun n ↦ sflRdtSphPhi 0 (m n) n p c s) atTop (𝓝 (s * √α)) := by
  have hlo_lim : Tendsto (fun n ↦ ((m n : ℝ) / n) / √((m n : ℝ) / n + 1 / (n : ℝ)))
      atTop (𝓝 (√α)) := by
    have hden : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / n + 1 / (n : ℝ))) atTop (𝓝 (√(α + 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (hm.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [add_zero] at hden
    have hlo_sq : α / √α = √α := by
      have hsn := (Real.sqrt_pos.mpr hα).ne'; field_simp [hsn]; rw [Real.sq_sqrt hα.le]
    have hres := hm.div hden (Real.sqrt_pos.mpr hα).ne'; rwa [hlo_sq] at hres
  have hratio : Tendsto (fun n ↦
      (∫ x, x ∂(TauCeti.Probability.chiMeasure (m n) 1)) / √(n : ℝ)) atTop (𝓝 (√α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim
      (Real.continuous_sqrt.continuousAt.tendsto.comp hm) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := TauCeti.Probability.mul_div_sqrt_add_one_le_integral_id_chiMeasure
        (k := (m n : ℝ)) (s := 1) (Nat.cast_nonneg _) zero_le_one
      rw [one_mul] at h1
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg n))
      rw [show (m n : ℝ) / n + 1 / (n : ℝ) = ((m n : ℝ) + 1) / (n : ℝ) by ring,
        Real.sqrt_div (by positivity)]
      have hsq1 : √((m n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hn_pos.ne', hsq1, hsq2]; rw [Real.sq_sqrt hn_pos.le]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := TauCeti.Probability.integral_id_chiMeasure_le (k := (m n : ℝ)) (s := 1) zero_le_one
      rw [one_mul] at h1
      have hle := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg n)
      rwa [← Real.sqrt_div (Nat.cast_nonneg _)] at hle
  exact (hratio.const_mul s).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (sflRdtSphPhi_d_zero_eq_chi hn h s).symm)

/-- Stationarity of `sflRdtSphQuad` at `d = 0` (`r = 1`): `γSq = √α / 2` gives zero derivative
and optimal value `s * √α`. -/
theorem sflRdtSphQuad_d_zero_stationary {α : ℝ} (hα : 0 < α) {p c : Fin 2 → ℝ} (hp0 : p 0 = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    HasDerivAt (fun γ ↦ sflRdtSphQuad α 0 p c γ s) 0 (√α / 2) ∧
      sflRdtSphQuad α 0 p c (√α / 2) s = s * √α := by
  have hγ : √α / 2 ≠ 0 := (div_pos (Real.sqrt_pos.mpr hα) two_pos).ne'
  have hsq : √α ^ 2 = α := Real.sq_sqrt hα.le
  have h4 : HasDerivAt (fun γ : ℝ ↦ 4 * γ) 4 (√α / 2) := by
    simpa using (hasDerivAt_id (√α / 2)).const_mul (4 : ℝ)
  have hd : HasDerivAt (fun γ ↦ γ + α / (4 * γ))
      (1 + (0 * (4 * (√α / 2)) - α * 4) / (4 * (√α / 2)) ^ 2) (√α / 2) :=
    (hasDerivAt_id (√α / 2)).add
      ((hasDerivAt_const (√α / 2) α).div h4 (mul_ne_zero four_ne_zero hγ))
  rw [show 1 + (0 * (4 * (√α / 2)) - α * 4) / (4 * (√α / 2)) ^ 2 = 0 by
    field_simp [hγ]; nlinarith [hsq]] at hd
  refine ⟨?_, ?_⟩
  · rw [show (fun γ ↦ sflRdtSphQuad α 0 p c γ s) = fun γ ↦ s * (γ + α / (4 * γ)) from
      funext fun γ ↦ sflRdtSphQuad_d_zero α p c hp0 γ hs]
    simpa only [mul_zero] using hd.const_mul s
  · rw [sflRdtSphQuad_d_zero α p c hp0 _ hs]
    rcases hs with rfl | rfl <;> field_simp [hγ] <;> nlinarith [hsq]

private lemma integral_exp_eval_pi_gaussianReal {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    ∫ u : Fin m → ℝ, Real.exp (t * u i₀) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      Real.exp (t ^ 2 / 2) := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i₀
  have h1d : ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    have hs := TauCeti.Probability.setIntegral_exp_mul_gaussianReal 0 1 t Set.univ
    rw [setIntegral_univ, Measure.real_def, measure_univ] at hs
    simpa [one_mul, zero_mul, zero_add] using hs
  calc ∫ u : Fin m → ℝ, Real.exp (t * u i₀) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      = ∫ z : ℝ, Real.exp (t * z) ∂Measure.map (Function.eval i₀)
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
        (integral_map hmp.measurable.aemeasurable
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
    _ = ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 := by rw [hmp.map_eq]
    _ = Real.exp (t ^ 2 / 2) := h1d

private lemma parisiLogMoment_sflRdtLevelMeasure_linear {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n)
    {cexp : ℝ} (hc : cexp ≠ 0) (const a b : ℝ) :
    parisiLogMoment (sflRdtLevelMeasure m n) cexp
        (fun u ↦ const + a * u.1 i₀ + b * u.2 j₀) =
      const + (1 / 2 : ℝ) * cexp * (a ^ 2 + b ^ 2) := by
  rw [parisiLogMoment_def, show (fun u : (Fin m → ℝ) × (Fin n → ℝ) ↦
      Real.exp (cexp * (const + a * u.1 i₀ + b * u.2 j₀))) = fun u ↦ Real.exp (cexp * const) *
        (Real.exp (cexp * a * u.1 i₀) * Real.exp (cexp * b * u.2 j₀)) from funext fun u ↦ by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf,
    integral_const_mul, sflRdtLevelMeasure_def,
    MeasureTheory.integral_prod_mul (f := fun u₁ : Fin m → ℝ ↦ Real.exp (cexp * a * u₁ i₀))
      (g := fun u₂ : Fin n → ℝ ↦ Real.exp (cexp * b * u₂ j₀)),
    integral_exp_eval_pi_gaussianReal i₀, integral_exp_eval_pi_gaussianReal j₀,
    ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  field_simp [hc]

/-- Exact linear-Gaussian evaluation of `parisiCascadeSeq` over product Gaussian measures
`sflRdtLevelMeasure m n`. -/
theorem parisiCascadeSeq_linear_sflRdtLevelMeasure :
    ∀ {k m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (cexp : Fin k → ℝ) (_ : ∀ i, cexp i ≠ 0)
      (const : ℝ) (a b : Fin k → ℝ),
      parisiCascadeSeq (fun _ : Fin k ↦ sflRdtLevelMeasure m n) cexp
          (fun v ↦ const + ∑ i : Fin k, (a i * (v i).1 i₀ + b i * (v i).2 j₀)) =
        const + (1 / 2 : ℝ) * ∑ i : Fin k, cexp i * (a i ^ 2 + b i ^ 2)
  | 0, _, _, _, _, _, _, const, _, _ => by simp [parisiCascadeSeq_zero]
  | k + 1, m, n, i₀, j₀, cexp, hc, const, a, b => by
      have ih (u₀ : (Fin m → ℝ) × (Fin n → ℝ)) :
          parisiCascadeSeq (fun _ : Fin k ↦ sflRdtLevelMeasure m n) (fun i ↦ cexp i.succ)
              (fun v ↦ const + ∑ i : Fin (k + 1), (a i *
                (Fin.cons (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) u₀ v i).1 i₀ +
                b i * (Fin.cons (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) u₀ v i).2 j₀)) =
            (const + (1 / 2 : ℝ) * ∑ i : Fin k, cexp i.succ * (a i.succ ^ 2 + b i.succ ^ 2)) +
              a 0 * u₀.1 i₀ + b 0 * u₀.2 j₀ := by
        rw [show (fun v : Fin k → (Fin m → ℝ) × (Fin n → ℝ) ↦ const + ∑ i : Fin (k + 1),
            (a i * (Fin.cons (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) u₀ v i).1 i₀ +
              b i * (Fin.cons (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) u₀ v i).2 j₀)) =
          fun v ↦ (const + a 0 * u₀.1 i₀ + b 0 * u₀.2 j₀) +
            ∑ i : Fin k, (a i.succ * (v i).1 i₀ + b i.succ * (v i).2 j₀) from funext fun v ↦ by
            rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring,
          parisiCascadeSeq_linear_sflRdtLevelMeasure i₀ j₀ (fun i ↦ cexp i.succ)
            (fun i ↦ hc i.succ) (const + a 0 * u₀.1 i₀ + b 0 * u₀.2 j₀)
            (fun i ↦ a i.succ) (fun i ↦ b i.succ)]
        ring
      rw [parisiCascadeSeq_succ]; simp_rw [ih]
      rw [parisiLogMoment_sflRdtLevelMeasure_linear i₀ j₀ (hc 0), Fin.sum_univ_succ]; ring

end CascadeProps

/-! ### 3. Named canonical preprint hypotheses and sharpness witnesses -/

section HypothesesAndWitnesses

private lemma integral_sflRdtLevelMeasure_linear {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (a b : ℝ) :
    Integrable (fun u : (Fin m → ℝ) × (Fin n → ℝ) ↦ a * u.1 i₀ + b * u.2 j₀)
        (sflRdtLevelMeasure m n) ∧
      ∫ u : (Fin m → ℝ) × (Fin n → ℝ), a * u.1 i₀ + b * u.2 j₀ ∂(sflRdtLevelMeasure m n) = 0 := by
  have : IsProbabilityMeasure (sflRdtLevelMeasure m n) :=
    isProbabilityMeasure_sflRdtLevelMeasure m n
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μn := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmp1 := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i₀).comp
    (MeasureTheory.measurePreserving_fst (μ := μm) (ν := μn))
  have hmp2 := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j₀).comp
    (MeasureTheory.measurePreserving_snd (μ := μm) (ν := μn))
  have hg : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl
  have hzero {f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ}
      (hf : MeasurePreserving f (μm.prod μn) (gaussianReal 0 1)) (c : ℝ) :
      Integrable (fun u ↦ c * f u) (sflRdtLevelMeasure m n) ∧
        ∫ u, f u ∂(sflRdtLevelMeasure m n) = 0 := by
    rw [sflRdtLevelMeasure_def]
    refine ⟨((hf.integrable_comp hg.aestronglyMeasurable).mpr hg).const_mul c, ?_⟩
    exact (integral_map hf.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm.trans
      (by dsimp only [μm, μn] at hf; simp only [id_eq]
          rw [hf.map_eq, integral_id_gaussianReal (μ := 0) (v := 1)])
  have hz1 := hzero (f := fun u ↦ u.1 i₀) hmp1 a
  have hz2 := hzero (f := fun u ↦ u.2 j₀) hmp2 b
  refine ⟨hz1.1.add hz2.1, ?_⟩
  rw [integral_add hz1.1 hz2.1, integral_const_mul, integral_const_mul, hz1.2, hz2.2]; ring

/-- Exact evaluation of `sflRdtDual` at arbitrary depth `d : ℕ` on unit singleton shells
`X = {e_{j₀}}`, `Y = {e_{i₀}}` with `f = 0`, `x₀ = 1`, `y₀ = 1`, and `s = ±1`. -/
theorem sflRdtDual_singleton_eq {d m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (i₀ : Fin m) (j₀ : Fin n) {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let eX : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ (1 : ℝ)
    let eY : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
    sflRdtDual d m n (fun _ ↦ 0) {eX} {eY} p q c 1 1 s =
      -(1 / 2 : ℝ) * ∑ k : Fin d,
        ((1 - p k.castSucc.succ) * (1 - q k.castSucc.succ) -
          (1 - p k.castSucc.castSucc) * (1 - q k.castSucc.castSucc)) * c k.castSucc.succ := by
  intro eX eY
  have : IsProbabilityMeasure (sflRdtLevelMeasure m n) :=
    isProbabilityMeasure_sflRdtLevelMeasure m n
  have heX : {x ∈ ({eX} : Set (EuclideanSpace ℝ (Fin n))) | ‖x‖ = 1} = {eX} := by
    ext x; simp only [Set.mem_singleton_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h, eX]⟩⟩
  have heY : {y ∈ ({eY} : Set (EuclideanSpace ℝ (Fin m))) | ‖y‖ = 1} = {eY} := by
    ext y; simp only [Set.mem_singleton_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h, eY]⟩⟩
  have hd0 (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
      sflRdtD0 d m n (fun _ ↦ 0) {eX} {eY} p q 1 1 s u = s * √(n : ℝ) *
        ((∑ k : Fin (d + 1), sflRdtC q k * (u k).2 j₀) +
          ∑ k : Fin (d + 1), sflRdtB p k * (u k).1 i₀) := by
    simp only [sflRdtD0, heX, heY, Set.image_singleton, csSup_singleton, zero_add]
    rw [show ⟪sflRdtHVec q (fun k ↦ (u k).2), eX⟫ = ∑ k, sflRdtC q k * (u k).2 j₀ by
        simp [eX, real_inner_comm, EuclideanSpace.inner_single_left, sflRdtHVec],
      show ⟪eY, sflRdtUVec p (fun k ↦ (u k).1)⟫ = ∑ k, sflRdtB p k * (u k).1 i₀ by
        simp [eY, EuclideanSpace.inner_single_left, sflRdtUVec]]; ring
  have hinner (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
        (fun v ↦ sflRdtD0 d m n (fun _ ↦ 0) {eX} {eY} p q 1 1 s (Fin.snoc
          (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (fun j ↦ v (Fin.rev j)) u_out)) =
        s * √(n : ℝ) * sflRdtB p (Fin.last d) * u_out.1 i₀ +
        s * √(n : ℝ) * sflRdtC q (Fin.last d) * u_out.2 j₀ +
        (1 / 2 : ℝ) * ∑ l : Fin d, sflRdtInnerExp c l *
          ((s * √(n : ℝ) * sflRdtB p (Fin.rev l).castSucc) ^ 2 +
            (s * √(n : ℝ) * sflRdtC q (Fin.rev l).castSucc) ^ 2) := by
    rw [show (fun v : Fin d → (Fin m → ℝ) × (Fin n → ℝ) ↦ sflRdtD0 d m n (fun _ ↦ 0) {eX} {eY} p
        q 1 1 s (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (fun j ↦ v (Fin.rev j)) u_out)) =
      fun v ↦ (s * √(n : ℝ) * sflRdtB p (Fin.last d) * u_out.1 i₀ +
          s * √(n : ℝ) * sflRdtC q (Fin.last d) * u_out.2 j₀) +
        ∑ l : Fin d, ((s * √(n : ℝ) * sflRdtB p (Fin.rev l).castSucc) * (v l).1 i₀ +
          (s * √(n : ℝ) * sflRdtC q (Fin.rev l).castSucc) * (v l).2 j₀) from funext fun v ↦ by
      rw [hd0, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin d ↦ sflRdtC q k.castSucc * (v k.rev).2 j₀),
        ← Equiv.sum_comp Fin.revPerm (fun k : Fin d ↦ sflRdtB p k.castSucc * (v k.rev).1 i₀)]
      simp only [Fin.revPerm_apply, Fin.rev_rev, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
        mul_assoc]; ring]
    exact parisiCascadeSeq_linear_sflRdtLevelMeasure i₀ j₀ (sflRdtInnerExp c)
      (sflRdtInnerExp_ne_zero h) _ _ _
  have hlin := integral_sflRdtLevelMeasure_linear (m := m) (n := n) i₀ j₀
    (s * √(n : ℝ) * sflRdtB p (Fin.last d)) (s * √(n : ℝ) * sflRdtC q (Fin.last d))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrev : ∑ l : Fin d, sflRdtInnerExp c l *
        ((s * √(n : ℝ) * sflRdtB p (Fin.rev l).castSucc) ^ 2 +
          (s * √(n : ℝ) * sflRdtC q (Fin.rev l).castSucc) ^ 2) =
      (n : ℝ) * ∑ k : Fin d, ((p k.castSucc.castSucc - p k.castSucc.succ) +
        (q k.castSucc.castSucc - q k.castSucc.succ)) * c k.castSucc.succ := by
    dsimp only [sflRdtInnerExp]; simp_rw [← Fin.revPerm_apply]
    rw [Equiv.sum_comp Fin.revPerm (fun k : Fin d ↦ c k.castSucc.succ *
        ((s * √(n : ℝ) * sflRdtB p k.castSucc) ^ 2 + (s * √(n : ℝ) * sflRdtC q k.castSucc) ^ 2)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_pow, hs_sq, one_mul, Real.sq_sqrt hn_pos.le, sflRdtB_sq h, sflRdtC_sq h]
    change c k.castSucc.succ * ((n : ℝ) * (p k.castSucc.castSucc - p k.castSucc.succ) +
      (n : ℝ) * (q k.castSucc.castSucc - q k.castSucc.succ)) = _
    ring
  have hpsi : sflRdtPsiSInf d m n (fun _ ↦ 0) {eX} {eY} p q c 1 1 s =
      (1 / 2 : ℝ) * ∑ k : Fin d, ((p k.castSucc.castSucc - p k.castSucc.succ) +
        (q k.castSucc.castSucc - q k.castSucc.succ)) * c k.castSucc.succ := by
    rw [sflRdtPsiSInf, sflRdtPhi]; simp_rw [hinner]
    rw [integral_add hlin.1 (integrable_const _), hlin.2, zero_add,
      MeasureTheory.integral_const (μ := sflRdtLevelMeasure m n), probReal_univ, one_smul, hrev]
    field_simp [hn_pos.ne']
  rw [sflRdtDual, hpsi, one_pow, mul_one, mul_one, Fin.sum_univ_castSucc, Fin.succ_last,
    h.2.2.2.2.2.2.2.1, mul_zero, add_zero, show ∑ k : Fin d,
      (p k.castSucc.castSucc * q k.castSucc.castSucc - p k.castSucc.succ * q k.castSucc.succ) *
        c k.castSucc.succ = ∑ k : Fin d, ((p k.castSucc.castSucc - p k.castSucc.succ) +
        (q k.castSucc.castSucc - q k.castSucc.succ)) * c k.castSucc.succ -
      ∑ k : Fin d, ((1 - p k.castSucc.succ) * (1 - q k.castSucc.succ) -
        (1 - p k.castSucc.castSucc) * (1 - q k.castSucc.castSucc)) * c k.castSucc.succ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  ring

/-- Non-positivity of `sflRdtDual` on unit singleton shells at arbitrary depth `d : ℕ`. -/
theorem sflRdtDual_singleton_le_zero {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i₀ : Fin m) (j₀ : Fin n) {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let eX : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ (1 : ℝ)
    let eY : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
    sflRdtDual d m n (fun _ ↦ 0) {eX} {eY} p q c 1 1 s ≤ 0 := by
  intro eX eY
  rw [sflRdtDual_singleton_eq hm hn i₀ j₀ h hs]
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (sub_nonneg.mpr (mul_le_mul (sub_le_sub_left (h.p_succ_le k.castSucc) 1)
    (sub_le_sub_left (h.q_succ_le k.castSucc) 1) (sub_nonneg.mpr (h.q_le_one _))
    (sub_nonneg.mpr (h.p_le_one _)))) (h.c_inner_pos k).le

/-- Stationary full-lifting dual limit predicate at depth `d` and shell radii `(x₀, y₀)`. -/
@[expose] def IsSflRdtDualLimit (d : ℕ) (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (x₀ y₀ s Lrd : ℝ) : Prop :=
  ∃ pHat qHat cHat : ℕ → Fin (d + 2) → ℝ,
    (∀ᶠ n in atTop, IsSflRdtParams d (pHat n) (qHat n) (cHat n) ∧
      IsSflRdtStationary
        (fun p q c ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x) (X n) (Y n) p q c x₀ y₀ s)
        (pHat n) (qHat n) (cHat n)) ∧
    Tendsto (fun n ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
        (X n) (Y n) (pHat n) (qHat n) (cHat n) x₀ y₀ s) atTop (𝓝 Lrd)

@[simp] lemma isSflRdtDualLimit_def (d : ℕ) (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (x₀ y₀ s Lrd : ℝ) :
    IsSflRdtDualLimit d m X Y f x₀ y₀ s Lrd ↔
      ∃ pHat qHat cHat : ℕ → Fin (d + 2) → ℝ,
        (∀ᶠ n in atTop, IsSflRdtParams d (pHat n) (qHat n) (cHat n) ∧
          IsSflRdtStationary (fun p q c ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
            (X n) (Y n) p q c x₀ y₀ s) (pHat n) (qHat n) (cHat n)) ∧
        Tendsto (fun n ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
            (X n) (Y n) (pHat n) (qHat n) (cHat n) x₀ y₀ s) atTop (𝓝 Lrd) := Iff.rfl

/-- Stationary `(p, q)`-only dual limit predicate at fixed `(d, c)` and shell radii `(x₀, y₀)`. -/
@[expose] def IsSflRdtPQDualLimit (d : ℕ) (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (x₀ y₀ s : ℝ) (c : Fin (d + 2) → ℝ) (Lrd : ℝ) : Prop :=
  ∃ pHat qHat : ℕ → Fin (d + 2) → ℝ,
    (∀ᶠ n in atTop, IsSflRdtParams d (pHat n) (qHat n) c ∧
      IsSflRdtStationaryPQ
        (fun p q c' ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x) (X n) (Y n) p q c' x₀ y₀ s)
        (pHat n) (qHat n) c) ∧
    Tendsto (fun n ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
        (X n) (Y n) (pHat n) (qHat n) c x₀ y₀ s) atTop (𝓝 Lrd)

@[simp] lemma isSflRdtPQDualLimit_def (d : ℕ) (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (x₀ y₀ s : ℝ) (c : Fin (d + 2) → ℝ) (Lrd : ℝ) :
    IsSflRdtPQDualLimit d m X Y f x₀ y₀ s c Lrd ↔
      ∃ pHat qHat : ℕ → Fin (d + 2) → ℝ,
        (∀ᶠ n in atTop, IsSflRdtParams d (pHat n) (qHat n) c ∧
          IsSflRdtStationaryPQ (fun p q c' ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
            (X n) (Y n) p q c' x₀ y₀ s) (pHat n) (qHat n) c) ∧
        Tendsto (fun n ↦ sflRdtDual d (m n) n (fun x ↦ √(n : ℝ) * f n x)
            (X n) (Y n) (pHat n) (qHat n) c x₀ y₀ s) atTop (𝓝 Lrd) := Iff.rfl

/-- Canonical named hypothesis for the **complete sfl RDT frame** of Stojnic
(*Fully lifted random duality theory*, 2023; *Bilinearly indexed random processes --
stationarization of fully lifted interpolation*, 2023): quantifying over all lifting depths
`d : ℕ` and positive multi-radius shell loci `X₀, Y₀ ⊆ (0, ∞)` with `m n / n → α > 0`,
(1) the full-lifting supremum over `d : ℕ` of stationary dual limits aggregates over `(X₀, Y₀)`
to the asymptotic normalized random primal limit, and (2) every finite depth `d` gives a one-sided
lower bound `sflRdtShellAgg X₀ Y₀ s Lrd_d ≤ L_primal`. -/
@[expose] def SflRdtCompleteHypothesis (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) (s α : ℝ) : Prop :=
  X₀.Nonempty → Y₀.Nonempty → X₀ ⊆ Set.Ioi 0 → Y₀ ⊆ Set.Ioi 0 →
  (s = 1 ∨ s = -1) → 0 < α → Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α) →
  SflRdtShells m X Y f X₀ Y₀ →
  (∀ (Lrd : ℕ → ℝ → ℝ → ℝ),
    (∀ d x₀ y₀, x₀ ∈ X₀ → y₀ ∈ Y₀ → IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd d x₀ y₀)) →
    (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, BddAbove (Set.range fun d ↦ Lrd d x₀ y₀)) →
    SflRdtShellBdd X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀)) →
    Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 (sflRdtShellAgg X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀))))) ∧
  (∀ (d : ℕ) (L_primal : ℝ) (Lrd_d : ℝ → ℝ → ℝ),
    Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal) →
    (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd_d x₀ y₀)) →
    SflRdtShellBdd X₀ Y₀ s Lrd_d →
    sflRdtShellAgg X₀ Y₀ s Lrd_d ≤ L_primal)

@[simp] lemma sflRdtCompleteHypothesis_def (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) (s α : ℝ) :
    SflRdtCompleteHypothesis m X Y f X₀ Y₀ s α ↔
      (X₀.Nonempty → Y₀.Nonempty → X₀ ⊆ Set.Ioi 0 → Y₀ ⊆ Set.Ioi 0 → (s = 1 ∨ s = -1) →
      0 < α → Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α) → SflRdtShells m X Y f X₀ Y₀ →
      (∀ (Lrd : ℕ → ℝ → ℝ → ℝ),
        (∀ d x₀ y₀, x₀ ∈ X₀ → y₀ ∈ Y₀ → IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd d x₀ y₀)) →
        (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, BddAbove (Set.range fun d ↦ Lrd d x₀ y₀)) →
        SflRdtShellBdd X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀)) →
        Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop
          (𝓝 (sflRdtShellAgg X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀))))) ∧
      (∀ (d : ℕ) (L_primal : ℝ) (Lrd_d : ℝ → ℝ → ℝ),
        Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal) →
        (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd_d x₀ y₀)) →
        SflRdtShellBdd X₀ Y₀ s Lrd_d → sflRdtShellAgg X₀ Y₀ s Lrd_d ≤ L_primal)) := Iff.rfl

/-- Canonical named hypothesis for the **modulo-`m` sfl RDT frame** of Stojnic
(*Bilinearly indexed random processes -- stationarization of fully lifted interpolation*, 2023):
over all lifting depths `d : ℕ`, all admissible exponent vectors `c` (`IsSflRdtCParams d c`), and
positive multi-radius shell loci `X₀, Y₀ ⊆ (0, ∞)`, any normalized primal limit `L_primal` is
upper-bounded by the shell aggregate of the `(d, c)`-supremum of `(p, q)`-stationary dual limits. -/
@[expose] def SflRdtModuloCHypothesis (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) (s α : ℝ) : Prop :=
  X₀.Nonempty → Y₀.Nonempty → X₀ ⊆ Set.Ioi 0 → Y₀ ⊆ Set.Ioi 0 →
  (s = 1 ∨ s = -1) → 0 < α → Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α) →
  SflRdtShells m X Y f X₀ Y₀ →
  ∀ (L_primal : ℝ),
    Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal) →
    ∀ (Lrd : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ → ℝ → ℝ),
      (∀ d c, IsSflRdtCParams d c → ∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀,
        IsSflRdtPQDualLimit d m X Y f x₀ y₀ s c (Lrd d c x₀ y₀)) →
      (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, BddAbove {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
        IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀}) →
      SflRdtShellBdd X₀ Y₀ s (fun x₀ y₀ ↦ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
        IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀}) →
      L_primal ≤ sflRdtShellAgg X₀ Y₀ s
        (fun x₀ y₀ ↦ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
          IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀})

@[simp] lemma sflRdtModuloCHypothesis_def (m : ℕ → ℕ)
    (X : ∀ n, Set (EuclideanSpace ℝ (Fin n))) (Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))))
    (f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ) (X₀ Y₀ : Set ℝ) (s α : ℝ) :
    SflRdtModuloCHypothesis m X Y f X₀ Y₀ s α ↔
      (X₀.Nonempty → Y₀.Nonempty → X₀ ⊆ Set.Ioi 0 → Y₀ ⊆ Set.Ioi 0 → (s = 1 ∨ s = -1) →
      0 < α → Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α) → SflRdtShells m X Y f X₀ Y₀ →
      ∀ (L_primal : ℝ),
        Tendsto (fun n ↦ (∫ G, sflRdtPrimal (m n) n (f n) (X n) (Y n) s G
            ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal) →
        ∀ (Lrd : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ → ℝ → ℝ),
          (∀ d c, IsSflRdtCParams d c → ∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀,
            IsSflRdtPQDualLimit d m X Y f x₀ y₀ s c (Lrd d c x₀ y₀)) →
          (∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, BddAbove {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
            IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀}) →
          SflRdtShellBdd X₀ Y₀ s (fun x₀ y₀ ↦ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
            IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀}) →
          L_primal ≤ sflRdtShellAgg X₀ Y₀ s (fun x₀ y₀ ↦ sSup {v : ℝ | ∃ (d : ℕ)
            (c : Fin (d + 2) → ℝ), IsSflRdtCParams d c ∧ v = Lrd d c x₀ y₀})) := Iff.rfl

private def singletonUnitSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0}

private lemma singletonUnitSet_eq {n : ℕ} (hn : 0 < n) :
    singletonUnitSet n = {EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)} := by
  simp only [singletonUnitSet, dite_eq_left hn]

private lemma singleton_primal_tendsto_zero (s : ℝ) :
    Tendsto (fun n ↦ (∫ G : Matrix (Fin n) (Fin n) ℝ, sflRdtPrimal n n (fun _ ↦ 0)
        (singletonUnitSet n) (singletonUnitSet n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix n n)) / √(n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have heval (G : Matrix (Fin n) (Fin n) ℝ) :
      sflRdtPrimal n n (fun _ ↦ 0) (singletonUnitSet n) (singletonUnitSet n) s G =
        -(s * G ⟨0, hn⟩ ⟨0, hn⟩) := by
    simp only [sflRdtPrimal, singletonUnitSet_eq hn, Set.image_singleton, csSup_singleton, zero_add]
    rw [show ⟪e0, G.toEuclideanLin e0⟫ = G ⟨0, hn⟩ ⟨0, hn⟩ by
      simp [e0, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]]
  have hmp := (measurePreserving_eval (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
    ((⟨0, hn⟩ : Fin n), (⟨0, hn⟩ : Fin n))).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n n)
  have hmean : ∫ G : Matrix (Fin n) (Fin n) ℝ, G ⟨0, hn⟩ ⟨0, hn⟩
      ∂(TauCeti.Probability.stdGaussianMatrix n n) = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm
  simp_rw [heval, integral_neg, integral_const_mul, hmean, mul_zero, neg_zero, zero_div]

private lemma sflRdtShellAgg_singleton (s : ℝ) (F : ℝ → ℝ → ℝ) :
    sflRdtShellAgg {1} {1} s F = F 1 1 := by
  rw [sflRdtShellAgg_def, Set.image_singleton, Set.image_singleton]; split_ifs <;> simp

private lemma antitone_update_mid {d : ℕ} {f : Fin (d + 2) → ℝ} (hf : Antitone f)
    (k : Fin d) {t : ℝ} (ht : t ∈ Icc (f k.succ.succ) (f k.castSucc.castSucc)) :
    Antitone (Function.update f k.castSucc.succ t) := by
  intro a b hab
  by_cases ha : a = k.castSucc.succ <;> by_cases hb : b = k.castSucc.succ
  · subst ha hb; exact le_rfl
  · subst ha; rw [Function.update_self, Function.update_of_ne hb]
    exact (hf (Fin.le_def.mpr (by
      have := Nat.lt_of_le_of_ne (Fin.val_le_of_le hab) (Fin.val_ne_of_ne hb).symm
      simp at this ⊢; omega))).trans ht.1
  · subst hb; rw [Function.update_of_ne ha, Function.update_self]
    exact ht.2.trans (hf (Fin.le_def.mpr (by
      have := Nat.lt_of_le_of_ne (Fin.val_le_of_le hab) (Fin.val_ne_of_ne ha)
      simp at this ⊢; omega)))
  · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hf hab

private lemma singleton_isSflRdtDualLimit (d : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsSflRdtDualLimit d (fun n ↦ n) singletonUnitSet singletonUnitSet (fun _ _ ↦ 0) 1 1 s 0 := by
  let ones : Fin (d + 2) → ℝ := fun i ↦ if i = Fin.last (d + 1) then 0 else 1
  have hanti : Antitone ones := fun i j hij ↦ by
    by_cases hi : i = Fin.last (d + 1) <;> by_cases hj : j = Fin.last (d + 1)
    · simp [ones, hi, hj]
    · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj
    · simp [ones, hi, hj]
    · simp [ones, hi, hj]
  have hones0 : ones 0 = 1 := by
    simp [ones, show (0 : Fin (d + 2)) ≠ Fin.last (d + 1) from Fin.ext_iff.ne.mpr (by simp)]
  have hones_last : ones (Fin.last (d + 1)) = 0 := by simp [ones]
  have hp_one (k : Fin d) : ones k.castSucc.succ = 1 ∧ ones k.castSucc.castSucc = 1 :=
    ⟨by simp [ones, show k.castSucc.succ ≠ Fin.last (d + 1) from
       Fin.ext_iff.ne.mpr (by simp; omega)],
     by simp [ones, show k.castSucc.castSucc ≠ Fin.last (d + 1) from
       Fin.ext_iff.ne.mpr (by simp; omega)]⟩
  have hidx_ne (k : Fin d) : k.castSucc.succ ≠ 0 ∧ k.castSucc.succ ≠ Fin.last (d + 1) :=
    ⟨Fin.ext_iff.ne.mpr (by simp), Fin.ext_iff.ne.mpr (by simp; omega)⟩
  have hdual_zero (n : ℕ) (hn : 0 < n) {p q c : Fin (d + 2) → ℝ} (hpq : IsSflRdtParams d p q c)
      (hconst : (∀ l : Fin d, p l.castSucc.succ = 1 ∧ p l.castSucc.castSucc = 1) ∨
        (∀ l : Fin d, q l.castSucc.succ = 1 ∧ q l.castSucc.castSucc = 1)) :
      sflRdtDual d n n (fun _ ↦ √(n : ℝ) * (0 : ℝ))
        (singletonUnitSet n) (singletonUnitSet n) p q c 1 1 s = 0 := by
    simp only [mul_zero]
    rw [singletonUnitSet_eq hn, sflRdtDual_singleton_eq hn hn ⟨0, hn⟩ ⟨0, hn⟩ hpq hs,
      Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
    rcases hconst with hp1 | hq1
    · rw [(hp1 l).1, (hp1 l).2]; ring
    · rw [(hq1 l).1, (hq1 l).2]; ring
  have hc_ones : IsSflRdtCParams d ones :=
    ⟨hones0, hones_last, fun k ↦ by rw [(hp_one k).1]; exact zero_lt_one⟩
  have hparams : IsSflRdtParams d ones ones ones :=
    ⟨hones0, hones_last, hanti, hones0, hones_last, hanti, hc_ones.1, hc_ones.2.1, hc_ones.2.2⟩
  refine ⟨fun _ ↦ ones, fun _ ↦ ones, fun _ ↦ ones, ?_, tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hdual_zero n hn hparams (Or.inl hp_one)).symm)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨hparams, ⟨fun k ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩⟩
  · refine (hasDerivWithinAt_const (ones k.castSucc.succ) _ (0 : ℝ)).congr
      (fun t ht ↦ hdual_zero n hn ⟨by rw [Function.update_of_ne (hidx_ne k).1.symm, hones0],
        by rw [Function.update_of_ne (hidx_ne k).2.symm, hones_last],
        antitone_update_mid hanti k ht, hones0, hones_last, hanti, hc_ones.1, hc_ones.2.1,
        hc_ones.2.2⟩ (Or.inr hp_one))
      (by rw [Function.update_eq_self]; exact hdual_zero n hn hparams (Or.inl hp_one))
  · refine (hasDerivWithinAt_const (ones k.castSucc.succ) _ (0 : ℝ)).congr
      (fun t ht ↦ hdual_zero n hn ⟨hones0, hones_last, hanti,
        by rw [Function.update_of_ne (hidx_ne k).1.symm, hones0],
        by rw [Function.update_of_ne (hidx_ne k).2.symm, hones_last],
        antitone_update_mid hanti k ht, hc_ones.1, hc_ones.2.1, hc_ones.2.2⟩ (Or.inl hp_one))
      (by rw [Function.update_eq_self]; exact hdual_zero n hn hparams (Or.inl hp_one))
  · refine (hasDerivAt_const (ones k.castSucc.succ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by rw [(hp_one k).1]; exact zero_lt_one)] with t ht
    refine hdual_zero n hn ⟨hones0, hones_last, hanti, hones0, hones_last, hanti,
      by rw [Function.update_of_ne (hidx_ne k).1.symm, hc_ones.1],
      by rw [Function.update_of_ne (hidx_ne k).2.symm, hc_ones.2.1], fun l ↦ ?_⟩ (Or.inl hp_one)
    by_cases hl : l = k
    · subst hl; rw [Function.update_self]; exact ht
    · rw [Function.update_of_ne (fun h ↦ hl (Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)))]; exact hc_ones.2.2 l

private lemma singleton_dual_d0_tendsto_eq_zero {p q : ℕ → Fin 2 → ℝ} {c : ℕ → Fin 2 → ℝ}
    {s L : ℝ} (hs : s = 1 ∨ s = -1)
    (hpq : ∀ᶠ n in atTop, IsSflRdtParams 0 (p n) (q n) (c n))
    (htend : Tendsto (fun n ↦ sflRdtDual 0 n n (fun _ ↦ 0)
      (singletonUnitSet n) (singletonUnitSet n) (p n) (q n) (c n) 1 1 s) atTop (𝓝 L)) : L = 0 := by
  refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1, hpq] with n hn hst
  rw [singletonUnitSet_eq hn, sflRdtDual_singleton_eq hn hn ⟨0, hn⟩ ⟨0, hn⟩ hst hs,
    Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

private lemma singleton_dual_tendsto_le_zero (d : ℕ) {p q c : ℕ → Fin (d + 2) → ℝ}
    {s L : ℝ} (hs : s = 1 ∨ s = -1)
    (hpq : ∀ᶠ n in atTop, IsSflRdtParams d (p n) (q n) (c n))
    (htend : Tendsto (fun n ↦ sflRdtDual d n n (fun _ ↦ 0)
      (singletonUnitSet n) (singletonUnitSet n) (p n) (q n) (c n) 1 1 s) atTop (𝓝 L)) : L ≤ 0 := by
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1, hpq] with n hn hst
  rw [singletonUnitSet_eq hn]
  exact sflRdtDual_singleton_le_zero hn hn ⟨0, hn⟩ ⟨0, hn⟩ hst hs

/-- **Non-vacuity witness for `SflRdtCompleteHypothesis`**: on unit-vector singletons
`X n = {e₀}`, `Y n = {e₀}` with `f = 0`, `X₀ = {1}`, `Y₀ = {1}`, `SflRdtCompleteHypothesis` holds
unconditionally across all lifting depths `d : ℕ` under standard Lean axioms (`L_primal = 0`,
witnessed non-vacuously at every `d : ℕ` with limit `0`). -/
theorem sflRdtCompleteHypothesis_singleton {s : ℝ} (hs : s = 1 ∨ s = -1) :
    SflRdtCompleteHypothesis (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} s 1 ∧
    ∀ d : ℕ, IsSflRdtDualLimit d (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) 1 1 s 0 := by
  refine ⟨?_, fun d ↦ singleton_isSflRdtDualLimit d s hs⟩
  intro _ _ _ _ _ _ _ _
  have hprimal := singleton_primal_tendsto_zero s
  refine ⟨?_, ?_⟩
  · intro Lrd hLrd _ _
    have hd_le (d : ℕ) : Lrd d 1 1 ≤ 0 := by
      obtain ⟨_, _, _, hstat, htend⟩ := hLrd d 1 1 rfl rfl
      simp only [mul_zero] at hstat htend
      exact singleton_dual_tendsto_le_zero d hs (hstat.mono fun _ h ↦ h.1) htend
    have h0_eq : Lrd 0 1 1 = 0 := by
      obtain ⟨_, _, _, hstat, htend⟩ := hLrd 0 1 1 rfl rfl
      simp only [mul_zero] at hstat htend
      exact singleton_dual_d0_tendsto_eq_zero hs (hstat.mono fun _ h ↦ h.1) htend
    have hbdd : BddAbove (Set.range fun d ↦ Lrd d 1 1) := ⟨0, by rintro _ ⟨d, rfl⟩; exact hd_le d⟩
    rw [sflRdtShellAgg_singleton, le_antisymm (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨d, rfl⟩; exact hd_le d)) (le_trans h0_eq.ge (le_csSup hbdd ⟨0, rfl⟩))]
    exact hprimal
  · intro d L_primal Lrd_d hL_pr hL_d _
    obtain ⟨_, _, _, hstat, htend⟩ := hL_d 1 rfl 1 rfl
    simp only [mul_zero] at hstat htend
    rw [sflRdtShellAgg_singleton, tendsto_nhds_unique hL_pr hprimal]
    exact singleton_dual_tendsto_le_zero d hs (hstat.mono fun _ h ↦ h.1) htend

/-- **Non-vacuity witness for `SflRdtModuloCHypothesis`**: on unit-vector singletons
`X n = {e₀}`, `Y n = {e₀}` with `f = 0`, `X₀ = {1}`, `Y₀ = {1}`, `SflRdtModuloCHypothesis` holds
unconditionally across all `(d, c)` (`IsSflRdtCParams d c`) under standard Lean axioms. -/
theorem sflRdtModuloCHypothesis_singleton {s : ℝ} (hs : s = 1 ∨ s = -1) :
    SflRdtModuloCHypothesis (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} s 1 := by
  intro _ _ _ _ _ _ _ _ L_primal hL_pr Lrd hLrd hBdd _
  have hc0 : IsSflRdtCParams 0 ![1, 0] := ⟨rfl, rfl, fun k ↦ Fin.elim0 k⟩
  obtain ⟨_, _, hstat, htend⟩ := hLrd 0 ![1, 0] hc0 1 rfl 1 rfl
  simp only [mul_zero] at hstat htend
  have h0_eq := singleton_dual_d0_tendsto_eq_zero hs (hstat.mono fun _ h ↦ h.1) htend
  rw [sflRdtShellAgg_singleton, tendsto_nhds_unique hL_pr (singleton_primal_tendsto_zero s)]
  exact le_trans h0_eq.ge (le_csSup (hBdd 1 rfl 1 rfl) ⟨0, ![1, 0], hc0, rfl⟩)

/-- **Sharpness witness 1**: off-stationary `γSq ≠ √α / 2` yields a strictly larger positive
`d = 0` (`r = 1`) quadratic saddle value (`1 + 1/(4γSq) > 2` for `α = 1`, `γSq = 1`). -/
theorem sflRdtSphQuad_strict_gt_opt_witness :
    sflRdtSphQuad 1 0 ![1, 0] ![1, 0] (1 / 2 : ℝ) 1 <
      sflRdtSphQuad 1 0 ![1, 0] ![1, 0] (1 : ℝ) 1 := by
  rw [sflRdtSphQuad_d_zero 1 _ _ rfl _ (Or.inl rfl),
    sflRdtSphQuad_d_zero 1 _ _ rfl _ (Or.inl rfl)]
  norm_num

/-- **Sharpness witness 2**: at the boundary `2 * γSq = ∑ c_k b_k^2` (`d = 1, p = ![1,0,0],
c = ![1,1,0], γSq = 1/2`), `ParisiThetaAdmissible` fails and the Gaussian exponential fails to be
integrable (`not_integrable_exp_sq_gaussianReal_threshold`). -/
theorem not_parisiThetaAdmissible_boundary_witness :
    ¬ ParisiThetaAdmissible (2 * (1 / 2 : ℝ))
        (sflRdtInnerB ![1, 0, 0]) (sflRdtInnerExp ![1, 1, 0]) ∧
      ¬ Integrable (fun z : ℝ ↦ Real.exp (z ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ⟨?_, not_integrable_exp_sq_gaussianReal_threshold⟩
  intro hadm
  have hzero : parisiThetaSeq (2 * (1 / 2 : ℝ))
      (sflRdtInnerB ![1, 0, 0]) (sflRdtInnerExp ![1, 1, 0]) = 0 := by
    simp [sflRdtInnerB, sflRdtB, sflRdtInnerExp]
  exact parisiThetaSeq_ne_zero_of_admissible hadm hzero

end HypothesesAndWitnesses

end ProbabilityTheory
