module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Graded Arithmetic Volume Limits, Fubini–Study Hyperplane Classes, and Positivity Sharpness

On a regular projective arithmetic variety $\mathcal{X}$ of relative dimension $d$ over
$\mathrm{Spec}\,\mathbb{Z}$ (arithmetic dimension $d + 1$), Gillet–Soulé's arithmetic
Hilbert–Samuel theorem and Zhang's inductive hyperplane-restriction method link the top
self-intersection degree $\widehat{\mathrm{vol}}(\overline{L}) =
\widehat{\deg}(\widehat{c}_1(\overline{L})^{d+1})$ of an ample Hermitian line bundle $\overline{L}$
to the asymptotic growth of the logarithmic count of small global sections in $H^0(\mathcal{X}, kL)$
as $k \to \infty$.

Building atop `AlgebraicGeometry.Arakelov.IsArithmeticChowRing` and
`AlgebraicGeometry.Arakelov.ProjectiveArithChowRing`, this module formalizes:
1. **Fubini–Study and Toric Hyperplane Classes**: `fsHeightSlope`, Stoll's single-harmonic
   identity, `fsArithHyperplane`, `toricArithHyperplane`, constant-metric shift laws, unit complex
   volume, cumulative-harmonic self-intersection formulas, homogeneity, and rational evaluations on
   $\mathbb{P}^1_{\mathbb{Z}}, \mathbb{P}^2_{\mathbb{Z}}, \mathbb{P}^3_{\mathbb{Z}}$.
2. **Fekete–Zhang Superadditive Limits**: `hilbertSamuelRatio`, `IsAlmostSuperadditive`, Fekete
   convergence to `feketeSupSlope`, and monotone convergence of homogeneous multiplicative towers.
3. **Tensor-Power Homogeneity and Constant-Metric Shift Laws**: rescaling of `hilbertSamuelRatio`
   along $k \mapsto m k$ ($m \ge 1$) matching $\widehat{\mathrm{vol}}(m \cdot L)$, and shift
   compatibility with `IsArithmeticChowRing` matching $\widehat{\mathrm{vol}}(L + (0, c))$.
4. **Hyperplane Restriction Telescoping**: polynomial power-sum squeeze bounds, weighted little-$o$
   summation, and Zhang's inductive step from $o(k^d)$-sandwiched first differences to
   $\lim_{k \to \infty} \rho_d(s_{\mathrm{tot}}, k) = V_D$.
5. **Non-Isomorphic Projective Realizations and Positivity Sharpness**: nilpotency separation
   `IsEmpty (ProjectiveArithChowRing n ≃+* ProjectiveArithChowRing m)` for $1 \le n < m$, the
   lattice-box sequence `projectiveBoxLogSeq` converging to $\max(0, (d + 1)h)$, realizations of
   $1/2, 5/4, 13/6$ on $R_2, R_3, R_4$, and strict impossibility of nonnegative convergence to
   $\widehat{\mathrm{vol}}(\widehat{H}_{\mathrm{FS}}(d, \lambda)) < 0$ when
   $\lambda < -\sigma_{\mathrm{FS}}(d)$.

## Main declarations

- `AlgebraicGeometry.Arakelov.AmpleAsymptotics.fsHeightSlope`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.fsArithHyperplane`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.toricArithHyperplane`:
  Fubini–Study slope and twisted / toric hyperplane classes in `ProjectiveArithChowRing (d + 1)`.
- `AlgebraicGeometry.Arakelov.AmpleAsymptotics.fsArithHyperplane_add`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.complexVol_fsArithHyperplane`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.arithVol_fsArithHyperplane`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.arithVol_toricArithHyperplane`:
  constant-metric shift law, unit complex volume, and exact self-intersection degree formulas.
- `AlgebraicGeometry.Arakelov.AmpleAsymptotics.hilbertSamuelRatio`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.IsAlmostSuperadditive`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.feketeSupSlope`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_div_feketeSupSlope`:
  normalized Hilbert–Samuel ratio and Fekete convergence for almost-superadditive sequences.
- `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_hilbertSamuelRatio_mul`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_hilbertSamuelRatio_add_constMetric`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_hilbertSamuelRatio_of_telescoping`:
  tensor-power homogeneity, constant-metric shift compatibility, and Stolz–Cesàro telescoping.
- `AlgebraicGeometry.Arakelov.AmpleAsymptotics.isEmpty_ringEquiv_projectiveArithChowRing`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.projectiveBoxLogSeq`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_hilbertSamuelRatio_projectiveBoxLogSeq`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.not_tendsto_hilbertSamuelRatio_fs_of_lt`:
  pairwise ring non-isomorphism, truncated lattice-box limit, and positivity sharpness.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics

open Filter Finset
open scoped Topology

/-! ### Part 1: Fubini–Study and Toric Arithmetic Hyperplane Classes -/

section FubiniStudyAndToricClasses

/-- The Fubini–Study background height slope
$\sigma_{\mathrm{FS}}(d) := \frac{1}{2(d + 1)} \sum_{m=0}^{d-1} \sum_{j=0}^{m} \frac{1}{j + 1}$
on projective space $\mathbb{P}^d_{\mathbb{Z}}$ of relative dimension `d` (arithmetic dimension
`d + 1`). -/
noncomputable def fsHeightSlope (d : ℕ) : ℝ :=
  (1 / (2 * (d + 1 : ℝ))) *
    ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `fsHeightSlope`. -/
theorem fsHeightSlope_def (d : ℕ) :
    fsHeightSlope d =
      (1 / (2 * (d + 1 : ℝ))) *
        ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := rfl

/-- The twisted Fubini–Study arithmetic hyperplane class
$\widehat{H}_{\mathrm{FS}}(d, \lambda) := \widehat{L}_{d+1}(\sigma_{\mathrm{FS}}(d) + \lambda)$ in
`ProjectiveArithChowRing (d + 1)`. -/
noncomputable def fsArithHyperplane (d : ℕ) (lam : ℝ) : ProjectiveArithChowRing (d + 1) :=
  projectiveHyperplaneClass (d + 1) (fsHeightSlope d + lam)

/-- Definitional unfolding of `fsArithHyperplane`. -/
theorem fsArithHyperplane_def (d : ℕ) (lam : ℝ) :
    fsArithHyperplane d lam = projectiveHyperplaneClass (d + 1) (fsHeightSlope d + lam) := rfl

/-- The diagonal toric arithmetic hyperplane class
$\widehat{H}_{\mathrm{tor}}(d, \mu) := \widehat{L}_{d+1}\bigl((\sum_i \mu_i) / (d + 1)\bigr)$ in
`ProjectiveArithChowRing (d + 1)` associated with coordinate weights `μ : Fin (d + 1) → ℝ`. -/
noncomputable def toricArithHyperplane (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    ProjectiveArithChowRing (d + 1) :=
  projectiveHyperplaneClass (d + 1) ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ))

/-- Definitional unfolding of `toricArithHyperplane`. -/
theorem toricArithHyperplane_def (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    toricArithHyperplane d μ =
      projectiveHyperplaneClass (d + 1) ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ)) := rfl

/-- Multiplying `fsHeightSlope d` by `d + 1` recovers half the cumulative harmonic double sum. -/
theorem mul_fsHeightSlope (d : ℕ) :
    (d + 1 : ℝ) * fsHeightSlope d =
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [fsHeightSlope_def, ← mul_assoc]
  congr 1
  field_simp [hd]

/-- At relative dimension `d = 0` ($\mathrm{Spec}\,\mathbb{Z}$), the Fubini–Study background slope
vanishes. -/
@[scoped simp]
theorem fsHeightSlope_zero : fsHeightSlope 0 = 0 := by
  simp [fsHeightSlope_def]

/-- The Fubini–Study background height slope is nonnegative in every relative dimension `d`. -/
theorem fsHeightSlope_nonneg (d : ℕ) : 0 ≤ fsHeightSlope d := by
  rw [fsHeightSlope_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- For `d ≥ 1`, the Fubini–Study background height slope is strictly positive. -/
theorem fsHeightSlope_pos {d : ℕ} (hd : 1 ≤ d) : 0 < fsHeightSlope d := by
  rw [fsHeightSlope_def]
  refine mul_pos (by positivity) ?_
  have hmem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have hterm : (0 : ℝ) < ∑ j ∈ Finset.range (0 + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by norm_num
  have hle : (∑ j ∈ Finset.range (0 + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
    Finset.single_le_sum
      (f := fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
      (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) hmem
  exact lt_of_lt_of_le hterm hle

/-- Stoll's single-sum harmonic identity: the cumulative harmonic sum
$\sum_{m=0}^{d-1} \sum_{j=0}^{m} \frac{1}{j + 1}$ equals $(d + 1) H_d - d$. -/
theorem doubleHarmonicSum_eq (d : ℕ) :
    (∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      (d + 1 : ℝ) * (∑ j ∈ Finset.range d, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) - (d : ℝ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := mul_one_div_cancel hn1
    push_cast at hmul ⊢
    linear_combination -hmul

/-- Dimension-step recurrence for `(d + 1) * fsHeightSlope d`: advancing from `d` to `d + 1` adds
half the `(d + 1)`-st harmonic number. -/
theorem mul_fsHeightSlope_succ_sub (d : ℕ) :
    ((d + 1 : ℕ) + 1 : ℝ) * fsHeightSlope (d + 1) - (d + 1 : ℝ) * fsHeightSlope d =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  rw [mul_fsHeightSlope (d + 1), mul_fsHeightSlope d, Finset.sum_range_succ]
  ring

/-- Explicit rational evaluations of `fsHeightSlope` in relative dimensions `1`, `2`, and `3`
($1/4$, $5/12$, and $13/24$). -/
theorem fsHeightSlope_evals :
    fsHeightSlope 1 = 1 / 4 ∧ fsHeightSlope 2 = 5 / 12 ∧ fsHeightSlope 3 = 13 / 24 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [fsHeightSlope_def, Finset.sum_range_succ]
  · norm_num [fsHeightSlope_def, Finset.sum_range_succ]
  · norm_num [fsHeightSlope_def, Finset.sum_range_succ]

private theorem projectiveHyperplaneClass_add_eq (n : ℕ) (h₁ h₂ : ℝ) :
    projectiveHyperplaneClass n (h₁ + h₂) =
      projectiveHyperplaneClass n h₁ + constMetric (projectivePureArchClosed n) h₂ := by
  rw [projectiveHyperplaneClass_def, projectiveHyperplaneClass_def,
    constMetric_def, add_smul, map_add, add_assoc]

/-- Constant-metric shift identity for `fsArithHyperplane`: adding `lam₂` to the twist parameter
adds the purely archimedean class `constMetric (projectivePureArchClosed (d + 1)) lam₂`. -/
theorem fsArithHyperplane_add (d : ℕ) (lam₁ lam₂ : ℝ) :
    fsArithHyperplane d (lam₁ + lam₂) =
      fsArithHyperplane d lam₁ + constMetric (projectivePureArchClosed (d + 1)) lam₂ := by
  rw [fsArithHyperplane_def, fsArithHyperplane_def, ← add_assoc, projectiveHyperplaneClass_add_eq]

/-- The Chern form of `fsArithHyperplane d lam` is the hyperplane generator
`truncatedHyperplane (d + 1)`. -/
theorem projectiveChern_fsArithHyperplane (d : ℕ) (lam : ℝ) :
    projectiveChern (d + 1) (fsArithHyperplane d lam) = truncatedHyperplane (d + 1) := by
  rw [fsArithHyperplane_def, projectiveChern_hyperplaneClass]

/-- Every twisted Fubini–Study arithmetic hyperplane class on $\mathbb{P}^d_{\mathbb{Z}}$ has unit
complex volume. -/
theorem complexVol_fsArithHyperplane (d : ℕ) (lam : ℝ) :
    complexVol (projectiveChern (d + 1)) (truncatedComplexInt (d + 1)) (d + 1)
        (fsArithHyperplane d lam) = 1 := by
  rw [fsArithHyperplane_def]
  exact complexVol_projectiveHyperplaneClass
    (Nat.succ_le_succ (Nat.zero_le d)) (fsHeightSlope d + lam)

/-- Exact Gillet–Soulé top self-intersection degree of the twisted Fubini–Study arithmetic
hyperplane class `fsArithHyperplane d lam`. -/
theorem arithVol_fsArithHyperplane (d : ℕ) (lam : ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) =
      (1 / 2 : ℝ) *
        (∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
        (d + 1 : ℝ) * lam := by
  rw [fsArithHyperplane_def,
    arithVol_projectiveHyperplaneClass (Nat.succ_le_succ (Nat.zero_le d)) 0 (fsHeightSlope d + lam),
    Nat.cast_add_one, mul_add, mul_fsHeightSlope]

/-- Untwisted (`lam = 0`) Fubini–Study self-intersection degree on $\mathbb{P}^d_{\mathbb{Z}}$. -/
theorem arithVol_fsArithHyperplane_zero (d : ℕ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d 0) =
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  rw [arithVol_fsArithHyperplane, mul_zero, add_zero]

/-- Degree-`n` homogeneity of `arithVol` under `ℕ`-scalar multiplication `m • L` in any commutative
`ℝ`-algebra. -/
theorem arithVol_nsmul {R : Type*} [CommRing R] [Algebra ℝ R]
    (arithDeg : R →ₗ[ℝ] ℝ) (n m : ℕ) (L : R) :
    arithVol arithDeg n (m • L) = (m : ℝ) ^ n * arithVol arithDeg n L := by
  rw [← Nat.cast_smul_eq_nsmul ℝ m L, arithVol_smul]

/-- Tensor-power homogeneity of the arithmetic volume of `fsArithHyperplane d lam` under `m • ·`. -/
theorem arithVol_nsmul_fsArithHyperplane (d m : ℕ) (lam : ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (m • fsArithHyperplane d lam) =
      (m : ℝ) ^ (d + 1) *
        arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) :=
  arithVol_nsmul _ (d + 1) m (fsArithHyperplane d lam)

/-- Hyperplane-restriction step formula for untwisted Fubini–Study self-intersections: passing from
$\mathbb{P}^d_{\mathbb{Z}}$ to $\mathbb{P}^{d+1}_{\mathbb{Z}}$ adds $\frac{1}{2} H_{d+1}$. -/
theorem arithVol_fsArithHyperplane_succ_sub (d : ℕ) :
    arithVol (projectiveArithDeg (d + 2) 0) (d + 2) (fsArithHyperplane (d + 1) 0) -
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d 0) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  rw [arithVol_fsArithHyperplane_zero (d + 1), arithVol_fsArithHyperplane_zero d,
    Finset.sum_range_succ]
  ring

/-- Self-intersection degree of `fsArithHyperplane 1 lam` on $\mathbb{P}^1_{\mathbb{Z}}$:
$\frac{1}{2} + 2\lambda$. -/
theorem arithVol_fsArithHyperplane_dimOne (lam : ℝ) :
    arithVol (projectiveArithDeg 2 0) 2 (fsArithHyperplane 1 lam) = 1 / 2 + 2 * lam := by
  have hs : (∑ m ∈ Finset.range 1, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) = 1 :=
    by norm_num [Finset.sum_range_succ]
  rw [arithVol_fsArithHyperplane 1 lam, hs]
  ring

/-- Self-intersection degree of `fsArithHyperplane 2 lam` on $\mathbb{P}^2_{\mathbb{Z}}$:
$\frac{5}{4} + 3\lambda$. -/
theorem arithVol_fsArithHyperplane_dimTwo (lam : ℝ) :
    arithVol (projectiveArithDeg 3 0) 3 (fsArithHyperplane 2 lam) = 5 / 4 + 3 * lam := by
  have hs : (∑ m ∈ Finset.range 2, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      5 / 2 := by norm_num [Finset.sum_range_succ]
  rw [arithVol_fsArithHyperplane 2 lam, hs]
  ring

/-- Self-intersection degree of `fsArithHyperplane 3 lam` on $\mathbb{P}^3_{\mathbb{Z}}$:
$\frac{13}{6} + 4\lambda$. -/
theorem arithVol_fsArithHyperplane_dimThree (lam : ℝ) :
    arithVol (projectiveArithDeg 4 0) 4 (fsArithHyperplane 3 lam) = 13 / 6 + 4 * lam := by
  have hs : (∑ m ∈ Finset.range 3, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      13 / 3 := by norm_num [Finset.sum_range_succ]
  rw [arithVol_fsArithHyperplane 3 lam, hs]
  ring

/-- Untwisted (`lam = 0`) Fubini–Study self-intersection numbers on $\mathbb{P}^1_{\mathbb{Z}}$,
$\mathbb{P}^2_{\mathbb{Z}}$, and $\mathbb{P}^3_{\mathbb{Z}}$ ($1/2$, $5/4$, and $13/6$). -/
theorem arithVol_fsArithHyperplane_zero_evals :
    arithVol (projectiveArithDeg 2 0) 2 (fsArithHyperplane 1 0) = 1 / 2 ∧
      arithVol (projectiveArithDeg 3 0) 3 (fsArithHyperplane 2 0) = 5 / 4 ∧
      arithVol (projectiveArithDeg 4 0) 4 (fsArithHyperplane 3 0) = 13 / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arithVol_fsArithHyperplane_dimOne]
    norm_num
  · rw [arithVol_fsArithHyperplane_dimTwo]
    norm_num
  · rw [arithVol_fsArithHyperplane_dimThree]
    norm_num

/-- At zero weight `μ = 0`, `toricArithHyperplane d 0` coincides with the untwisted canonical
hyperplane class `projectiveHyperplaneClass (d + 1) 0`. -/
@[scoped simp]
theorem toricArithHyperplane_zero (d : ℕ) :
    toricArithHyperplane d 0 = projectiveHyperplaneClass (d + 1) 0 := by
  simp [toricArithHyperplane_def]

/-- Weight-sum additivity of `toricArithHyperplane`: adding `ν` shifts the class by the average
constant-metric class `(∑ i, ν i) / (d + 1)`. -/
theorem toricArithHyperplane_add (d : ℕ) (μ ν : Fin (d + 1) → ℝ) :
    toricArithHyperplane d (μ + ν) =
      toricArithHyperplane d μ +
        constMetric (projectivePureArchClosed (d + 1))
          ((∑ i : Fin (d + 1), ν i) / (d + 1 : ℝ)) := by
  rw [toricArithHyperplane_def, toricArithHyperplane_def]
  have hsum : (∑ i : Fin (d + 1), (μ + ν) i) / (d + 1 : ℝ) =
      (∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ) + (∑ i : Fin (d + 1), ν i) / (d + 1 : ℝ) := by
    simp [Pi.add_apply, Finset.sum_add_distrib, add_div]
  rw [hsum, projectiveHyperplaneClass_add_eq]

/-- Permutation invariance of `toricArithHyperplane d μ` under `Equiv.Perm (Fin (d + 1))`. -/
theorem toricArithHyperplane_comp_perm (d : ℕ) (μ : Fin (d + 1) → ℝ)
    (σ : Equiv.Perm (Fin (d + 1))) :
    toricArithHyperplane d (μ ∘ σ) = toricArithHyperplane d μ := by
  rw [toricArithHyperplane_def, toricArithHyperplane_def]
  have hperm : (∑ i : Fin (d + 1), μ (σ i)) = ∑ i : Fin (d + 1), μ i := Equiv.sum_comp σ μ
  simp only [Function.comp_apply, hperm]

/-- Every diagonal toric arithmetic hyperplane class on $\mathbb{P}^d_{\mathbb{Z}}$ has unit
complex volume. -/
theorem complexVol_toricArithHyperplane (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    complexVol (projectiveChern (d + 1)) (truncatedComplexInt (d + 1)) (d + 1)
        (toricArithHyperplane d μ) = 1 := by
  rw [toricArithHyperplane_def]
  exact complexVol_projectiveHyperplaneClass (Nat.succ_le_succ (Nat.zero_le d)) _

/-- Maillot self-intersection formula for diagonal toric hyperplane classes:
`arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (toricArithHyperplane d μ) = ∑ i, μ i`. -/
theorem arithVol_toricArithHyperplane (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (toricArithHyperplane d μ) =
      ∑ i : Fin (d + 1), μ i := by
  rw [toricArithHyperplane_def,
    arithVol_projectiveHyperplaneClass (Nat.succ_le_succ (Nat.zero_le d)) 0, Nat.cast_add_one]
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hd]

/-- Tensor-power homogeneity of `toricArithHyperplane` under `m • ·`. -/
theorem arithVol_nsmul_toricArithHyperplane (d m : ℕ) (μ : Fin (d + 1) → ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (m • toricArithHyperplane d μ) =
      (m : ℝ) ^ (d + 1) * ∑ i : Fin (d + 1), μ i := by
  rw [arithVol_nsmul, arithVol_toricArithHyperplane]

/-- Comparison between the twisted Fubini–Study class `fsArithHyperplane d lam` and the uniformly
weighted toric class `toricArithHyperplane d (fun _ ↦ lam)`: they differ by the constant-metric
shift `fsHeightSlope d`. -/
theorem fsArithHyperplane_eq_toric_add_constMetric (d : ℕ) (lam : ℝ) :
    fsArithHyperplane d lam =
      toricArithHyperplane d (fun _ ↦ lam) +
        constMetric (projectivePureArchClosed (d + 1)) (fsHeightSlope d) := by
  rw [fsArithHyperplane_def, toricArithHyperplane_def]
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  have hunif : (∑ _i : Fin (d + 1), lam) / (d + 1 : ℝ) = lam := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add_one, mul_div_cancel_left₀ lam hd]
  rw [hunif, add_comm (fsHeightSlope d) lam, projectiveHyperplaneClass_add_eq]

end FubiniStudyAndToricClasses

/-! ### Part 2: Normalized Hilbert–Samuel Ratios and Fekete–Zhang Superadditive Limits -/

section FeketeSuperadditiveLimits

/-- The normalized arithmetic Hilbert–Samuel ratio
$\rho_d(s, k) := \frac{(d + 1)!\,s(k)}{k^{d+1}}$ associated with a section-counting sequence
`h0Seq : ℕ → ℝ` in relative dimension `d` (arithmetic dimension `d + 1`). -/
noncomputable def hilbertSamuelRatio (d : ℕ) (h0Seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((d + 1).factorial : ℝ) * h0Seq k / (k : ℝ) ^ (d + 1)

/-- Definitional unfolding of `hilbertSamuelRatio`. -/
theorem hilbertSamuelRatio_def (d : ℕ) (h0Seq : ℕ → ℝ) (k : ℕ) :
    hilbertSamuelRatio d h0Seq k = ((d + 1).factorial : ℝ) * h0Seq k / (k : ℝ) ^ (d + 1) := rfl

/-- At level `k = 0`, `hilbertSamuelRatio d h0Seq 0 = 0` since `0 ^ (d + 1) = 0`. -/
@[scoped simp]
theorem hilbertSamuelRatio_zero_right (d : ℕ) (h0Seq : ℕ → ℝ) :
    hilbertSamuelRatio d h0Seq 0 = 0 := by
  simp [hilbertSamuelRatio_def, zero_pow (Nat.succ_ne_zero d)]

/-- For the identically zero sequence `0 : ℕ → ℝ`, `hilbertSamuelRatio d 0 k = 0`. -/
theorem hilbertSamuelRatio_zero_seq (d k : ℕ) :
    hilbertSamuelRatio d 0 k = 0 := by
  simp [hilbertSamuelRatio_def]

/-- Pointwise nonnegativity of `hilbertSamuelRatio d h0Seq k` when `0 ≤ h0Seq k`. -/
theorem hilbertSamuelRatio_nonneg (d : ℕ) {h0Seq : ℕ → ℝ} {k : ℕ} (hk : 0 ≤ h0Seq k) :
    0 ≤ hilbertSamuelRatio d h0Seq k := by
  rw [hilbertSamuelRatio_def]
  exact div_nonneg (mul_nonneg (by positivity) hk) (by positivity)

/-- A sequence `a : ℕ → ℝ` is `C`-almost superadditive if `a m + a n - C ≤ a (m + n)` for all
`m, n : ℕ`, modeling logarithmic section counts under an archimedean norm-submultiplicativity
defect `C`. -/
def IsAlmostSuperadditive (C : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, a m + a n - C ≤ a (m + n)

/-- Definitional characterization of `IsAlmostSuperadditive`. -/
theorem isAlmostSuperadditive_iff (C : ℝ) (a : ℕ → ℝ) :
    IsAlmostSuperadditive C a ↔ ∀ m n : ℕ, a m + a n - C ≤ a (m + n) := Iff.rfl

/-- Additive closure of `IsAlmostSuperadditive`: summing sequences adds their defects. -/
theorem IsAlmostSuperadditive.add {C₁ C₂ : ℝ} {a₁ a₂ : ℕ → ℝ}
    (h₁ : IsAlmostSuperadditive C₁ a₁) (h₂ : IsAlmostSuperadditive C₂ a₂) :
    IsAlmostSuperadditive (C₁ + C₂) (a₁ + a₂) := fun m n ↦ by
  have hm₁ := h₁ m n
  have hm₂ := h₂ m n
  simp only [Pi.add_apply]
  linarith

/-- The Fekete supremum slope $\Lambda_C(a) := \sup_{k \ge 1} \frac{a(k) - C}{k}$ of a `C`-almost
superadditive sequence `a : ℕ → ℝ`. -/
noncomputable def feketeSupSlope (C : ℝ) (a : ℕ → ℝ) : ℝ :=
  sSup ((fun k : ℕ ↦ (a k - C) / (k : ℝ)) '' Set.Ici 1)

/-- Definitional unfolding of `feketeSupSlope`. -/
theorem feketeSupSlope_def (C : ℝ) (a : ℕ → ℝ) :
    feketeSupSlope C a = sSup ((fun k : ℕ ↦ (a k - C) / (k : ℝ)) '' Set.Ici 1) := rfl

/-- Finite-level lower bound: whenever `{(a k - C) / k : k ≥ 1}` is bounded above, every level
`k ≥ 1` satisfies `(a k - C) / k ≤ feketeSupSlope C a`. -/
theorem div_sub_le_feketeSupSlope {C : ℝ} {a : ℕ → ℝ}
    (hBdd : BddAbove ((fun k : ℕ ↦ (a k - C) / (k : ℝ)) '' Set.Ici 1))
    {k : ℕ} (hk : 1 ≤ k) :
    (a k - C) / (k : ℝ) ≤ feketeSupSlope C a := by
  rw [feketeSupSlope_def]
  exact le_csSup hBdd ⟨k, hk, rfl⟩

/-- Fekete convergence theorem for `C`-almost superadditive sequences: if
`IsAlmostSuperadditive C a` and `{(a k - C) / k : k ≥ 1}` is bounded above, then `a k / k`
converges as `k → ∞` to `feketeSupSlope C a`. -/
theorem tendsto_div_feketeSupSlope {C : ℝ} {a : ℕ → ℝ}
    (hSuper : IsAlmostSuperadditive C a)
    (hBdd : BddAbove ((fun k : ℕ ↦ (a k - C) / (k : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun k : ℕ ↦ a k / (k : ℝ)) atTop (𝓝 (feketeSupSlope C a)) := by
  let u : ℕ → ℝ := fun k ↦ C - a k
  have hSub : Subadditive u := fun m n ↦ by
    have hmn := hSuper m n
    dsimp [u]
    linarith
  have ⟨M, hM⟩ := hBdd
  have hBddU : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨min 0 (-M), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    by_cases hn : n = 0
    · subst hn
      simp
    · have hle : (a n - C) / (n : ℝ) ≤ M := hM ⟨n, Nat.one_le_iff_ne_zero.mpr hn, rfl⟩
      have heq : u n / (n : ℝ) = -((a n - C) / (n : ℝ)) := by
        dsimp [u]
        ring
      rw [heq]
      exact le_trans (min_le_right 0 (-M)) (neg_le_neg hle)
  have hTendU : Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 hSub.lim) := hSub.tendsto_lim hBddU
  have hTendShift : Tendsto (fun n : ℕ ↦ (a n - C) / (n : ℝ)) atTop (𝓝 (-hSub.lim)) := by
    refine hTendU.neg.congr fun n ↦ ?_
    dsimp [u]
    ring
  have hLimEq : -hSub.lim = feketeSupSlope C a := by
    apply le_antisymm
    · refine le_of_tendsto hTendShift ?_
      filter_upwards [Ici_mem_atTop 1] with k hk using div_sub_le_feketeSupSlope hBdd hk
    · rw [feketeSupSlope_def]
      refine csSup_le (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := hk
      have hlimk := hSub.lim_le_div hBddU (by omega : k ≠ 0)
      have heq : u k / (k : ℝ) = -((a k - C) / (k : ℝ)) := by
        dsimp [u]
        ring
      linarith
  rw [← hLimEq]
  have hC0 : Tendsto (fun k : ℕ ↦ C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hSum := hTendShift.add hC0
  rw [add_zero] at hSum
  exact hSum.congr fun k ↦ by rw [← add_div, sub_add_cancel]

/-- Exact superadditive (`C = 0`) specialization in relative dimension `d = 0`: if
`a m + a n ≤ a (m + n)` for all `m, n` and `{a k / k : k ≥ 1}` is bounded above, then
`hilbertSamuelRatio 0 a` converges to `feketeSupSlope 0 a` and dominates `a k / k` for `k ≥ 1`. -/
theorem tendsto_hilbertSamuelRatio_zero_of_superadditive {a : ℕ → ℝ}
    (hSuper : ∀ m n : ℕ, a m + a n ≤ a (m + n))
    (hBdd : BddAbove ((fun k : ℕ ↦ a k / (k : ℝ)) '' Set.Ici 1)) :
    Tendsto (hilbertSamuelRatio 0 a) atTop (𝓝 (feketeSupSlope 0 a)) ∧
      ∀ k : ℕ, 1 ≤ k → a k / (k : ℝ) ≤ feketeSupSlope 0 a := by
  have hAlmost : IsAlmostSuperadditive 0 a := fun m n ↦ by linarith [hSuper m n]
  have hBdd0 : BddAbove ((fun k : ℕ ↦ (a k - 0) / (k : ℝ)) '' Set.Ici 1) := by
    simpa [sub_zero] using hBdd
  refine ⟨?_, fun k hk ↦ by simpa [sub_zero] using div_sub_le_feketeSupSlope hBdd0 hk⟩
  exact (tendsto_div_feketeSupSlope hAlmost hBdd0).congr fun k ↦ by simp [hilbertSamuelRatio_def]

/-- Monotonicity of `hilbertSamuelRatio d h0Seq` along geometric powers `r ↦ m ^ r` (`m ≥ 1`)
whenever `h0Seq` satisfies homogeneous supermultiplicative scaling
`(m : ℝ) ^ (d + 1) * h0Seq k ≤ h0Seq (m * k)` for all `k ≥ 1`. -/
theorem monotone_hilbertSamuelRatio_pow {d : ℕ} {h0Seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hScale : ∀ k : ℕ, 1 ≤ k → (m : ℝ) ^ (d + 1) * h0Seq k ≤ h0Seq (m * k)) :
    Monotone (fun r : ℕ ↦ hilbertSamuelRatio d h0Seq (m ^ r)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  have hstep := hScale (m ^ r) (Nat.one_le_pow r m hm)
  rw [pow_succ', hilbertSamuelRatio_def, hilbertSamuelRatio_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := by positivity
  have hmr_pos : (0 : ℝ) < ((m ^ r : ℕ) : ℝ) ^ (d + 1) := by positivity
  have hcast : ((m * m ^ r : ℕ) : ℝ) ^ (d + 1) =
      (m : ℝ) ^ (d + 1) * ((m ^ r : ℕ) : ℝ) ^ (d + 1) := by
    push_cast
    ring
  rw [hcast, le_div_iff₀ (mul_pos hm_pos hmr_pos)]
  have hcancel :
      ((d + 1).factorial : ℝ) * h0Seq (m ^ r) / ((m ^ r : ℕ) : ℝ) ^ (d + 1) *
        ((m : ℝ) ^ (d + 1) * ((m ^ r : ℕ) : ℝ) ^ (d + 1)) =
      ((d + 1).factorial : ℝ) * ((m : ℝ) ^ (d + 1) * h0Seq (m ^ r)) := by
    field_simp [ne_of_gt hmr_pos]
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Monotone tower convergence: under homogeneous supermultiplicative scaling along base `m ≥ 1`
and upper boundedness of `r ↦ hilbertSamuelRatio d h0Seq (m ^ r)`, the geometric subsequence
converges to its supremum `⨆ r : ℕ, hilbertSamuelRatio d h0Seq (m ^ r)`, which is at least
`((d + 1).factorial : ℝ) * h0Seq 1`. -/
theorem tendsto_hilbertSamuelRatio_pow_of_homogeneous {d : ℕ} {h0Seq : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hScale : ∀ k : ℕ, 1 ≤ k → (m : ℝ) ^ (d + 1) * h0Seq k ≤ h0Seq (m * k))
    (hBdd : BddAbove (Set.range fun r : ℕ ↦ hilbertSamuelRatio d h0Seq (m ^ r))) :
    Tendsto (fun r : ℕ ↦ hilbertSamuelRatio d h0Seq (m ^ r)) atTop
        (𝓝 (⨆ r : ℕ, hilbertSamuelRatio d h0Seq (m ^ r))) ∧
      ((d + 1).factorial : ℝ) * h0Seq 1 ≤ ⨆ r : ℕ, hilbertSamuelRatio d h0Seq (m ^ r) := by
  refine ⟨tendsto_atTop_ciSup (monotone_hilbertSamuelRatio_pow hm hScale) hBdd, ?_⟩
  simpa [hilbertSamuelRatio_def] using le_ciSup hBdd 0

end FeketeSuperadditiveLimits

/-! ### Part 3: Tensor-Power Homogeneity and Constant-Metric Shift Laws -/

section HomogeneityAndShift

/-- Exact pointwise rescaling identity for `hilbertSamuelRatio` under `k ↦ m * k` (`m ≥ 1`). -/
theorem hilbertSamuelRatio_comp_mul (d : ℕ) (h0Seq : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    hilbertSamuelRatio d (fun j ↦ h0Seq (m * j)) k =
      (m : ℝ) ^ (d + 1) * hilbertSamuelRatio d h0Seq (m * k) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hm0 : (m : ℝ) ^ (d + 1) ≠ 0 := by positivity
    rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def]
    have hcast : ((m * k : ℕ) : ℝ) ^ (d + 1) = (m : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1) := by
      push_cast
      ring
    rw [hcast]
    field_simp [hm0]

/-- Tensor-power homogeneity of normalized Hilbert–Samuel limits: if `hilbertSamuelRatio d h0Seq`
converges to `V`, then for every integer `m ≥ 1`, the `m`-th tensor-power sequence
`fun k ↦ h0Seq (m * k)` has limit `(m : ℝ) ^ (d + 1) * V`. -/
theorem tendsto_hilbertSamuelRatio_mul {d : ℕ} {h0Seq : ℕ → ℝ} {V : ℝ}
    (hLim : Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 V))
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ h0Seq (m * k)))
      atTop (𝓝 ((m : ℝ) ^ (d + 1) * V)) := by
  have hMulAtTop : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hm) tendsto_id
  exact ((hLim.comp hMulAtTop).const_mul ((m : ℝ) ^ (d + 1))).congr
    fun k ↦ (hilbertSamuelRatio_comp_mul d h0Seq hm k).symm

/-- Arithmetic Chow tensor-power compatibility: if `hilbertSamuelRatio d h0Seq` converges to
`arithVol arithDeg (d + 1) L`, then for every `m ≥ 1` the `m`-th tensor-power sequence converges to
`arithVol arithDeg (d + 1) (m • L)`. -/
theorem tendsto_hilbertSamuelRatio_mul_arithVol
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (arithDeg : R →ₗ[ℝ] ℝ) {d : ℕ} {L : R} {h0Seq : ℕ → ℝ}
    (hLim : Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 (arithVol arithDeg (d + 1) L)))
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ h0Seq (m * k))) atTop
      (𝓝 (arithVol arithDeg (d + 1) (m • L))) := by
  rw [arithVol_nsmul]
  exact tendsto_hilbertSamuelRatio_mul hLim hm

/-- Constant-metric shift compatibility in expanded form: if `hilbertSamuelRatio d h0Seq` tends to
`arithVol arithDeg (d + 1) L`, the normalized rank `(d.factorial : ℝ) * rankSeq k / (k : ℝ) ^ d`
tends to `complexVol chern complexInt (d + 1) L`, and the `c`-shifted error vanishes at scale
`k ^ (d + 1)`, then `hilbertSamuelRatio d h0Shift` tends to
`arithVol arithDeg (d + 1) L + (d + 1 : ℝ) * c * complexVol chern complexInt (d + 1) L`. -/
theorem tendsto_hilbertSamuelRatio_add_constMetric_expanded
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {L : R} {c : ℝ}
    {h0Seq h0Shift rankSeq : ℕ → ℝ}
    (hVol : Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 (arithVol arithDeg (d + 1) L)))
    (hRank : Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * rankSeq k / (k : ℝ) ^ d) atTop
      (𝓝 (complexVol chern complexInt (d + 1) L)))
    (hShiftErr : Tendsto
      (fun k : ℕ ↦
        (h0Shift k - (h0Seq k + c * (k : ℝ) * rankSeq k)) *
          ((d + 1).factorial : ℝ) / (k : ℝ) ^ (d + 1))
      atTop (𝓝 0)) :
    Tendsto (hilbertSamuelRatio d h0Shift) atTop
      (𝓝 (arithVol arithDeg (d + 1) L +
        (d + 1 : ℝ) * c * complexVol chern complexInt (d + 1) L)) := by
  have hMid := hRank.const_mul ((d + 1 : ℝ) * c)
  have hSum := (hVol.add hMid).add hShiftErr
  rw [add_zero] at hSum
  refine hSum.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with k hk
  have hk1 : 1 ≤ k := hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def, hfac, pow_succ',
    ← mul_div_mul_left ((d.factorial : ℝ) * rankSeq k) ((k : ℝ) ^ d) hk0]
  ring

/-- Constant-metric shift compatibility with `IsArithmeticChowRing`: under the hypotheses of
`tendsto_hilbertSamuelRatio_add_constMetric_expanded` in an arithmetic Chow ring of dimension
`d + 1`, `hilbertSamuelRatio d h0Shift` converges to
`arithVol arithDeg (d + 1) (L + constMetric pureArchClosed c)`. -/
theorem tendsto_hilbertSamuelRatio_add_constMetric
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    (hA : IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed)
    {L : R} {c : ℝ} {h0Seq h0Shift rankSeq : ℕ → ℝ}
    (hVol : Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 (arithVol arithDeg (d + 1) L)))
    (hRank : Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * rankSeq k / (k : ℝ) ^ d) atTop
      (𝓝 (complexVol chern complexInt (d + 1) L)))
    (hShiftErr : Tendsto
      (fun k : ℕ ↦ (h0Shift k - (h0Seq k + c * (k : ℝ) * rankSeq k)) *
        ((d + 1).factorial : ℝ) / (k : ℝ) ^ (d + 1)) atTop (𝓝 0)) :
    Tendsto (hilbertSamuelRatio d h0Shift) atTop
      (𝓝 (arithVol arithDeg (d + 1) (L + constMetric pureArchClosed c))) := by
  have hChow := @arithVol_add_constMetric R Ω _ _ _ _ (d + 1) arithDeg chern complexInt
    pureArchClosed hA (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) L c
  rw [hChow, Nat.cast_add_one]
  exact tendsto_hilbertSamuelRatio_add_constMetric_expanded hVol hRank hShiftErr

end HomogeneityAndShift

/-! ### Part 4: Hyperplane Restriction Telescoping via Stolz–Cesàro Power Sums -/

section HyperplaneTelescoping

private theorem pow_succ_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    (m + 1 : ℝ) * x ^ m * (y - x) ≤ y ^ (m + 1) - x ^ (m + 1) ∧
      y ^ (m + 1) - x ^ (m + 1) ≤ (m + 1 : ℝ) * y ^ m * (y - x) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨ihL, ihU⟩ := ih
    have hy : 0 ≤ y := le_trans hx hxy
    have hdiff_nn : 0 ≤ y ^ (n + 1) - x ^ (n + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx hxy (n + 1))
    refine ⟨?_, ?_⟩
    · have hdecomp : y ^ (n + 2) - x ^ (n + 2) =
          y * (y ^ (n + 1) - x ^ (n + 1)) + (y - x) * x ^ (n + 1) := by ring
      have h1 : x * ((n + 1 : ℝ) * x ^ n * (y - x)) ≤ y * (y ^ (n + 1) - x ^ (n + 1)) :=
        le_trans (mul_le_mul_of_nonneg_left ihL hx) (mul_le_mul_of_nonneg_right hxy hdiff_nn)
      rw [hdecomp]
      push_cast
      have htarget : (n + 1 + 1 : ℝ) * x ^ (n + 1) * (y - x) =
          x * ((n + 1 : ℝ) * x ^ n * (y - x)) + (y - x) * x ^ (n + 1) := by ring
      linarith
    · have hdecomp : y ^ (n + 2) - x ^ (n + 2) =
          x * (y ^ (n + 1) - x ^ (n + 1)) + (y - x) * y ^ (n + 1) := by ring
      have h1 : x * (y ^ (n + 1) - x ^ (n + 1)) ≤ y * ((n + 1 : ℝ) * y ^ n * (y - x)) :=
        le_trans (mul_le_mul_of_nonneg_right hxy hdiff_nn) (mul_le_mul_of_nonneg_left ihU hy)
      rw [hdecomp]
      push_cast
      have htarget : (n + 1 + 1 : ℝ) * y ^ (n + 1) * (y - x) =
          y * ((n + 1 : ℝ) * y ^ n * (y - x)) + (y - x) * y ^ (n + 1) := by ring
      linarith

/-- Lower power-sum bound: for all `m, k : ℕ`,
`(k : ℝ) ^ (m + 1) ≤ (m + 1 : ℝ) * ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) ^ m`. -/
theorem pow_succ_le_mul_sum_range_pow (m k : ℕ) :
    (k : ℝ) ^ (m + 1) ≤ (m + 1 : ℝ) * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m := by
  have htel : (∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1))) =
      (k : ℝ) ^ (m + 1) := by
    rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (m + 1)) k]
    simp [zero_pow (Nat.succ_ne_zero m)]
  rw [← htel, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hb := (pow_succ_sub_bounds (Nat.cast_nonneg j)
    (by exact_mod_cast Nat.le_succ j : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) m).2
  have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by rw [Nat.cast_add_one, add_sub_cancel_left]
  rwa [hdiff, mul_one] at hb

/-- Upper power-sum bound: for all `m, k : ℕ`,
`(m + 1 : ℝ) * ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) ^ (m + 1)`. -/
theorem mul_sum_range_pow_le_succ_pow (m k : ℕ) :
    (m + 1 : ℝ) * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) ^ (m + 1) := by
  have htel : (∑ j ∈ Finset.range (k + 1), (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1))) =
      ((k + 1 : ℕ) : ℝ) ^ (m + 1) := by
    rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (m + 1)) (k + 1)]
    simp [zero_pow (Nat.succ_ne_zero m)]
  have hsum_le : (m + 1 : ℝ) * (∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ m) ≤
      ∑ j ∈ Finset.range (k + 1), (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb := (pow_succ_sub_bounds (Nat.cast_nonneg j)
      (by exact_mod_cast Nat.le_succ j : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) m).1
    have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by rw [Nat.cast_add_one, add_sub_cancel_left]
    rwa [hdiff, mul_one] at hb
  rw [← htel]
  refine le_trans ?_ hsum_le
  rw [Finset.sum_range_succ' (fun j : ℕ ↦ (j : ℝ) ^ m) k]
  have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ m := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Direct coarse upper bound `∑ j ∈ range k, (j + 1)^m ≤ k^(m + 1)` for all `m, k : ℕ`. -/
theorem sum_range_succ_pow_le_pow_succ (m k : ℕ) :
    (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m) ≤ (k : ℝ) ^ (m + 1) := by
  have hle : (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m) ≤
      ∑ _j ∈ Finset.range k, (k : ℝ) ^ m :=
    Finset.sum_le_sum fun j hj ↦
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Finset.mem_range.mp hj) m
  refine le_trans hle ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']

/-- Asymptotic power-sum limit:
`lim_{k → ∞} (∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) ^ m) / (k : ℝ) ^ (m + 1) = 1 / (m + 1 : ℝ)`. -/
theorem tendsto_sum_range_succ_pow_div (m : ℕ) :
    Tendsto
      (fun k : ℕ ↦ (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m) / (k : ℝ) ^ (m + 1))
      atTop (𝓝 (1 / (m + 1 : ℝ))) := by
  have hInv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / (k : ℝ)) ^ (m + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hInv).pow (m + 1)
  have hUpperLim := hPow.div_const (m + 1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim ?_ ?_
  · filter_upwards [Ici_mem_atTop 1] with k hk
    have hk1 : 1 ≤ k := hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ (m + 1) := pow_pos (by exact_mod_cast hk1) (m + 1)
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    rw [div_le_div_iff₀ hm_pos hk_pos, one_mul, mul_comm]
    exact pow_succ_le_mul_sum_range_pow m k
  · filter_upwards [Ici_mem_atTop 1] with k hk
    have hk1 : 1 ≤ k := hk
    have hk_base : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_base
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ (m + 1) := pow_pos hk_base (m + 1)
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hub := mul_sum_range_pow_le_succ_pow m k
    have hratio : ((k + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1 : ℝ) * (k : ℝ) ^ (m + 1)) =
        (1 + (1 : ℝ) / (k : ℝ)) ^ (m + 1) / (m + 1 : ℝ) := by
      have hbase : 1 + (1 : ℝ) / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_add_one, add_div, div_self hk0]
      rw [hbase, div_pow, div_div, mul_comm ((k : ℝ) ^ (m + 1)) (m + 1 : ℝ)]
    rw [← hratio, div_le_div_iff₀ hk_pos (mul_pos hm_pos hk_pos)]
    have hmul : (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m) *
          ((m + 1 : ℝ) * (k : ℝ) ^ (m + 1)) =
        ((m + 1 : ℝ) * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ m) * (k : ℝ) ^ (m + 1) := by
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hub (le_of_lt hk_pos)

/-- Stolz–Cesàro weighted vanishing lemma: if `e j → 0`, then
`(∑ j ∈ range k, e j * (j + 1)^m) / k^(m + 1) → 0` as `k → ∞`. -/
theorem tendsto_sum_range_mul_succ_pow_div_zero (m : ℕ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun k : ℕ ↦
        (∑ j ∈ Finset.range k, e j * ((j + 1 : ℕ) : ℝ) ^ m) / (k : ℝ) ^ (m + 1))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ m
  have he_o : e =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr he
  have hfg : (fun j : ℕ ↦ e j * g j) =o[atTop] g := by
    simpa [one_mul] using he_o.mul_isBigO (Asymptotics.isBigO_refl g atTop)
  have hg_nonneg : 0 ≤ g := fun j ↦ by
    dsimp [g]
    positivity
  have hg_atTop : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, g j) atTop atTop := by
    have hp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero m)).comp tendsto_natCast_atTop_atTop
    have hp_div : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (m + 1) / (m + 1 : ℝ)) atTop atTop :=
      hp.atTop_div_const (by positivity)
    refine tendsto_atTop_mono (fun k ↦ ?_) hp_div
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact pow_succ_le_mul_sum_range_pow m k
  have hsum_o := hfg.sum_range hg_nonneg hg_atTop
  have hsum_O : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, g j) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (m + 1)) := by
    refine Asymptotics.isBigO_of_le' atTop (c := 1) fun k ↦ ?_
    have hnn : 0 ≤ ∑ j ∈ Finset.range k, g j := Finset.sum_nonneg fun j _ ↦ hg_nonneg j
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (m + 1) := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hk_nn, one_mul]
    exact sum_range_succ_pow_le_pow_succ m k
  exact (hsum_o.trans_isBigO hsum_O).tendsto_div_nhds_zero

/-- Hyperplane restriction telescoping compatibility (Zhang §1.4 inductive step): for `d ≥ 1`, if
`hilbertSamuelRatio (d - 1) h0Divisor → V_D` and `(h0Total k - h0Total (k - 1) - h0Divisor k) / k^d`
tends to `0`, then `hilbertSamuelRatio d h0Total → V_D`. -/
theorem tendsto_hilbertSamuelRatio_of_telescoping {d : ℕ} (hd : 1 ≤ d)
    {h0Total h0Divisor : ℕ → ℝ} {V_D : ℝ}
    (hDiv : Tendsto (hilbertSamuelRatio (d - 1) h0Divisor) atTop (𝓝 V_D))
    (hStep : Tendsto
      (fun k : ℕ ↦ ((h0Total k - h0Total (k - 1)) - h0Divisor k) / (k : ℝ) ^ d)
      atTop (𝓝 0)) :
    Tendsto (hilbertSamuelRatio d h0Total) atTop (𝓝 V_D) := by
  have hd_sub : d - 1 + 1 = d := by omega
  have hDivNorm : Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * h0Divisor k / (k : ℝ) ^ d)
      atTop (𝓝 V_D) :=
    hDiv.congr fun k ↦ by simp [hilbertSamuelRatio_def, hd_sub]
  have hStepScaled : Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * ((h0Total k - h0Total (k - 1)) - h0Divisor k) / (k : ℝ) ^ d)
      atTop (𝓝 0) := by
    have hmul := hStep.const_mul (d.factorial : ℝ)
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ by ring
  have hDelta : Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * (h0Total k - h0Total (k - 1)) / (k : ℝ) ^ d)
      atTop (𝓝 V_D) := by
    have hsum := hDivNorm.add hStepScaled
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by ring
  have hSuccAtTop : Tendsto (fun j : ℕ ↦ j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ ↦ Nat.le_succ j) tendsto_id
  have hDeltaSucc : Tendsto
      (fun j : ℕ ↦ (d.factorial : ℝ) * (h0Total (j + 1) - h0Total j) / ((j + 1 : ℕ) : ℝ) ^ d)
      atTop (𝓝 V_D) := hDelta.comp hSuccAtTop
  let e : ℕ → ℝ := fun j ↦
    (d.factorial : ℝ) * (h0Total (j + 1) - h0Total j) / ((j + 1 : ℕ) : ℝ) ^ d - V_D
  have he : Tendsto e atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hDeltaSucc
  have hTerm0 : Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) * h0Total 0 / (k : ℝ) ^ (d + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop)
  have hTermMain : Tendsto (fun k : ℕ ↦ (V_D * (d + 1 : ℝ)) *
      ((∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ d) / (k : ℝ) ^ (d + 1))) atTop (𝓝 V_D) := by
    have hm := (tendsto_sum_range_succ_pow_div d).const_mul (V_D * (d + 1 : ℝ))
    have hd0 : (d + 1 : ℝ) ≠ 0 := by positivity
    have hval : (V_D * (d + 1 : ℝ)) * (1 / (d + 1 : ℝ)) = V_D := by field_simp [hd0]
    rwa [hval] at hm
  have hTermErr : Tendsto (fun k : ℕ ↦ (d + 1 : ℝ) *
      ((∑ j ∈ Finset.range k, e j * ((j + 1 : ℕ) : ℝ) ^ d) / (k : ℝ) ^ (d + 1)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_sum_range_mul_succ_pow_div_zero d he).const_mul (d + 1 : ℝ)
  have hCombined := (hTerm0.add hTermMain).add hTermErr
  rw [zero_add, add_zero] at hCombined
  refine hCombined.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with k _hk
  have htel : h0Total k = h0Total 0 + ∑ j ∈ Finset.range k, (h0Total (j + 1) - h0Total j) := by
    rw [Finset.sum_range_sub h0Total k]
    ring
  have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsum_eq : (d.factorial : ℝ) * (∑ j ∈ Finset.range k, (h0Total (j + 1) - h0Total j)) =
      (∑ j ∈ Finset.range k, V_D * ((j + 1 : ℕ) : ℝ) ^ d) +
        ∑ j ∈ Finset.range k, e j * ((j + 1 : ℕ) : ℝ) ^ d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : ((j + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
    dsimp [e]
    rw [sub_mul, div_mul_cancel₀ _ hj0]
    ring
  rw [hilbertSamuelRatio_def, htel]
  have hrewrite :
      ((d + 1).factorial : ℝ) *
          (∑ j ∈ Finset.range k, (h0Total (j + 1) - h0Total j)) / (k : ℝ) ^ (d + 1) =
        (V_D * (d + 1 : ℝ)) *
          ((∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ d) / (k : ℝ) ^ (d + 1)) +
        (d + 1 : ℝ) *
          ((∑ j ∈ Finset.range k, e j * ((j + 1 : ℕ) : ℝ) ^ d) / (k : ℝ) ^ (d + 1)) := by
    rw [hfac, mul_assoc (d + 1 : ℝ), hsum_eq, ← Finset.mul_sum]
    ring
  rw [mul_add ((d + 1).factorial : ℝ), add_div, hrewrite, ← add_assoc]

/-- Two-sided sandwich form of hyperplane restriction telescoping: if `h0Total k - h0Total (k - 1)`
is eventually bracketed between `h0Divisor k + errLow k` and `h0Divisor k + errHigh k` with both
errors `o(k^d)`, then `hilbertSamuelRatio d h0Total → V_D`. -/
theorem tendsto_hilbertSamuelRatio_of_telescoping_sandwich {d : ℕ} (hd : 1 ≤ d)
    {h0Total h0Divisor errLow errHigh : ℕ → ℝ} {V_D : ℝ}
    (hDiv : Tendsto (hilbertSamuelRatio (d - 1) h0Divisor) atTop (𝓝 V_D))
    (hLow : Tendsto (fun k : ℕ ↦ errLow k / (k : ℝ) ^ d) atTop (𝓝 0))
    (hHigh : Tendsto (fun k : ℕ ↦ errHigh k / (k : ℝ) ^ d) atTop (𝓝 0))
    (hSandwich : ∀ᶠ k in atTop,
      h0Divisor k + errLow k ≤ h0Total k - h0Total (k - 1) ∧
        h0Total k - h0Total (k - 1) ≤ h0Divisor k + errHigh k) :
    Tendsto (hilbertSamuelRatio d h0Total) atTop (𝓝 V_D) := by
  refine tendsto_hilbertSamuelRatio_of_telescoping hd hDiv ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh ?_ ?_
  · filter_upwards [hSandwich] with k hk
    exact div_le_div_of_nonneg_right (by linarith [hk.1]) (by positivity)
  · filter_upwards [hSandwich] with k hk
    exact div_le_div_of_nonneg_right (by linarith [hk.2]) (by positivity)

end HyperplaneTelescoping

/-! ### Part 5: Concrete Projective Producers, Ring Separation, and Positivity Sharpness -/

section ProducersAndSharpness

private noncomputable def truncatedAugmentation {n : ℕ} (hn : 1 ≤ n) :
    TruncatedFormRing n →+* ℝ :=
  AdjoinRoot.lift (RingHom.id ℝ) (0 : ℝ) (by simp [zero_pow (by omega : n ≠ 0)])

private theorem pow_eq_zero_of_truncatedAugmentation_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ω : TruncatedFormRing n} (haug : truncatedAugmentation hn ω = 0) :
    ω ^ n = 0 := by
  induction ω using AdjoinRoot.induction_on with | ih p =>
  have hp0 : p.eval 0 = 0 := by simpa [truncatedAugmentation, Polynomial.eval] using haug
  have hcoeff0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
  have hmk : AdjoinRoot.mk ((Polynomial.X : Polynomial ℝ) ^ n) p =
      truncatedHyperplane n * AdjoinRoot.mk ((Polynomial.X : Polynomial ℝ) ^ n) q := by
    rw [hq, map_mul, AdjoinRoot.mk_X, truncatedHyperplane_def]
  rw [hmk, mul_pow, truncatedHyperplane_pow_self, zero_mul]

/-- Nilpotency bound in `ProjectiveArithChowRing n` (`n ≥ 1`): every nilpotent element `x` satisfies
`x ^ (n + 1) = 0`. -/
theorem pow_succ_eq_zero_of_isNilpotent_projective {n : ℕ} (hn : 1 ≤ n)
    {x : ProjectiveArithChowRing n} (hx : IsNilpotent x) :
    x ^ (n + 1) = 0 := by
  obtain ⟨r, hr⟩ := hx
  have haug_nil : IsNilpotent (truncatedAugmentation hn (projectiveChern n x)) := by
    refine ⟨r, ?_⟩
    rw [← map_pow, ← map_pow, hr, map_zero, map_zero]
  have hfst_pow : (TrivSqZeroExt.fst x) ^ n = 0 := by
    have hch := pow_eq_zero_of_truncatedAugmentation_eq_zero hn haug_nil.eq_zero
    rwa [projectiveChern_apply] at hch
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_pow, pow_succ, hfst_pow, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_pow, Nat.pred_succ, hfst_pow, zero_smul, smul_zero,
      TrivSqZeroExt.snd_zero]

private theorem hyperplaneClass_isNilpotent_and_pow_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    IsNilpotent (projectiveHyperplaneClass m 1) ∧
      projectiveHyperplaneClass m 1 ^ (n + 1) ≠ 0 := by
  let y := projectiveHyperplaneClass m 1
  have hm1 : 1 ≤ m := by omega
  have hy_fst : TrivSqZeroExt.fst y = truncatedHyperplane m := by
    rw [← projectiveChern_apply, projectiveChern_hyperplaneClass]
  have hy_pow_m1 : y ^ (m + 1) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_pow, hy_fst, pow_succ, truncatedHyperplane_pow_self, zero_mul,
        TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_pow, Nat.pred_succ, hy_fst, truncatedHyperplane_pow_self, zero_smul,
        smul_zero, TrivSqZeroExt.snd_zero]
  refine ⟨⟨m + 1, hy_pow_m1⟩, ?_⟩
  by_cases hlt : n + 1 < m
  · intro hzero
    have hch0 : projectiveChern m (y ^ (n + 1)) = 0 := by rw [hzero, map_zero]
    rw [map_pow, projectiveChern_hyperplaneClass] at hch0
    have hcoeff := congrArg (truncatedCoeff m (n + 1)) hch0
    rw [truncatedCoeff_hyperplane_pow hlt (n + 1), ite_eq_left rfl, map_zero] at hcoeff
    norm_num at hcoeff
  · have heq : n + 1 = m := by omega
    rw [heq]
    intro hzero
    have hdeg := arithVol_projectiveHyperplaneClass hm1 0 1
    rw [arithVol_def, hzero, map_zero, mul_one] at hdeg
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    linarith

/-- Ring non-isomorphism of projective arithmetic Chow models across distinct dimensions: for every
`1 ≤ n < m`, `ProjectiveArithChowRing n ≃+* ProjectiveArithChowRing m` is empty. -/
theorem isEmpty_ringEquiv_projectiveArithChowRing {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    IsEmpty (ProjectiveArithChowRing n ≃+* ProjectiveArithChowRing m) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨⟨r, hr⟩, hNe⟩ := hyperplaneClass_isNilpotent_and_pow_ne_zero hn hnm
  have hNilImg : IsNilpotent (e.symm (projectiveHyperplaneClass m 1)) :=
    ⟨r, by rw [← map_pow, hr, map_zero]⟩
  have hZeroImg := pow_succ_eq_zero_of_isNilpotent_projective hn hNilImg
  rw [← map_pow] at hZeroImg
  exact hNe ((RingEquiv.map_eq_zero_iff e.symm).mp hZeroImg)

/-- Pairwise ring non-isomorphism of the concrete arithmetic Chow ring models
`ProjectiveArithChowRing 2` ($\mathbb{P}^1_{\mathbb{Z}}$), `ProjectiveArithChowRing 3`
($\mathbb{P}^2_{\mathbb{Z}}$), and `ProjectiveArithChowRing 4` ($\mathbb{P}^3_{\mathbb{Z}}$). -/
theorem nonisomorphic_projectiveArithChowRing_two_three_four :
    IsEmpty (ProjectiveArithChowRing 2 ≃+* ProjectiveArithChowRing 3) ∧
      IsEmpty (ProjectiveArithChowRing 2 ≃+* ProjectiveArithChowRing 4) ∧
      IsEmpty (ProjectiveArithChowRing 3 ≃+* ProjectiveArithChowRing 4) :=
  ⟨isEmpty_ringEquiv_projectiveArithChowRing (by omega) (by omega),
    isEmpty_ringEquiv_projectiveArithChowRing (by omega) (by omega),
    isEmpty_ringEquiv_projectiveArithChowRing (by omega) (by omega)⟩

/-- Real-valued global section rank $\binom{k + d}{d}$ of $\mathcal{O}_{\mathbb{P}^d}(k)$. -/
def projectiveRankSeq (d : ℕ) (k : ℕ) : ℝ :=
  (Nat.choose (k + d) d : ℝ)

/-- Definitional unfolding of `projectiveRankSeq`. -/
theorem projectiveRankSeq_def (d k : ℕ) :
    projectiveRankSeq d k = (Nat.choose (k + d) d : ℝ) := rfl

/-- At degree `k = 0`, `projectiveRankSeq d 0 = 1`. -/
@[scoped simp]
theorem projectiveRankSeq_zero (d : ℕ) : projectiveRankSeq d 0 = 1 := by
  simp [projectiveRankSeq_def]

/-- Exact integer-polynomial lattice-box cardinality
$N_{d, h}(k) := (2 \lfloor e^{k h} \rfloor + 1)^{\binom{k + d}{d}}$ on
$H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def projectiveBoxCard (d : ℕ) (h : ℝ) (k : ℕ) : ℕ :=
  (2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1) ^ Nat.choose (k + d) d

/-- Definitional unfolding of `projectiveBoxCard`. -/
theorem projectiveBoxCard_def (d : ℕ) (h : ℝ) (k : ℕ) :
    projectiveBoxCard d h k =
      (2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1) ^ Nat.choose (k + d) d := rfl

/-- Logarithmic section-box sequence $\ell_{d, h}(k) := \log N_{d, h}(k)$. -/
noncomputable def projectiveBoxLogSeq (d : ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  Real.log (projectiveBoxCard d h k : ℝ)

/-- Definitional unfolding of `projectiveBoxLogSeq`. -/
theorem projectiveBoxLogSeq_def (d : ℕ) (h : ℝ) (k : ℕ) :
    projectiveBoxLogSeq d h k = Real.log (projectiveBoxCard d h k : ℝ) := rfl

/-- Twisted Fubini–Study section-box sequence
$\ell^{\mathrm{FS}}_{d, \lambda} := \ell_{d, \sigma_{\mathrm{FS}}(d) + \lambda}$. -/
noncomputable def fsBoxLogSeq (d : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  projectiveBoxLogSeq d (fsHeightSlope d + lam) k

/-- Evaluation of `fsBoxLogSeq` in terms of `projectiveBoxLogSeq`. -/
@[scoped simp]
theorem fsBoxLogSeq_apply (d : ℕ) (lam : ℝ) (k : ℕ) :
    fsBoxLogSeq d lam k = projectiveBoxLogSeq d (fsHeightSlope d + lam) k := rfl

/-- Every lattice-box cardinality `projectiveBoxCard d h k` contains at least the zero section
(`1 ≤ projectiveBoxCard d h k`). -/
theorem projectiveBoxCard_pos (d : ℕ) (h : ℝ) (k : ℕ) :
    1 ≤ projectiveBoxCard d h k := by
  rw [projectiveBoxCard_def]
  exact Nat.one_le_pow _ _ (by omega)

/-- The logarithmic section-box sequence `projectiveBoxLogSeq d h k` is nonnegative for all
`d`, `h`, and `k`. -/
theorem projectiveBoxLogSeq_nonneg (d : ℕ) (h : ℝ) (k : ℕ) :
    0 ≤ projectiveBoxLogSeq d h k := by
  rw [projectiveBoxLogSeq_def]
  exact Real.log_nonneg (by exact_mod_cast projectiveBoxCard_pos d h k)

/-- Classical Hilbert–Samuel rank asymptotics on $\mathbb{P}^d$:
`(d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d → 1` as `k → ∞`. -/
theorem tendsto_projectiveRankSeq (d : ℕ) :
    Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d)
      atTop (𝓝 1) := by
  induction d with
  | zero =>
    have hconst : (fun k : ℕ ↦ (Nat.factorial 0 : ℝ) * projectiveRankSeq 0 k / (k : ℝ) ^ 0) =
        fun _ ↦ (1 : ℝ) := by
      funext k
      simp [projectiveRankSeq_def]
    rw [hconst]
    exact tendsto_const_nhds
  | succ n ih =>
    have hFactor : Tendsto (fun k : ℕ ↦ 1 + (n + 1 : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (n + 1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h0
    have hProd := hFactor.mul ih
    rw [mul_one] at hProd
    refine hProd.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with k hk
    have hk1 : 1 ≤ k := hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hkn0 : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n hk0
    have hchoose_nat :
        (n + 1) * Nat.choose (k + (n + 1)) (n + 1) = (k + n + 1) * Nat.choose (k + n) n := by
      rw [← Nat.add_assoc, Nat.mul_comm (n + 1), ← Nat.add_one_mul_choose_eq (k + n) n]
    have hchoose_real :
        ((n + 1 : ℝ) * (Nat.choose (k + (n + 1)) (n + 1) : ℝ)) =
          ((k : ℝ) + (n + 1 : ℝ)) * (Nat.choose (k + n) n : ℝ) := by
      have hc : (((n + 1) * Nat.choose (k + (n + 1)) (n + 1) : ℕ) : ℝ) =
          (((k + n + 1) * Nat.choose (k + n) n : ℕ) : ℝ) :=
        congrArg Nat.cast hchoose_nat
      push_cast at hc
      linarith
    have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hEq : ((n + 1).factorial : ℝ) * projectiveRankSeq (n + 1) k / (k : ℝ) ^ (n + 1) =
        (1 + (n + 1 : ℝ) / (k : ℝ)) *
          ((n.factorial : ℝ) * projectiveRankSeq n k / (k : ℝ) ^ n) := by
      rw [projectiveRankSeq_def, projectiveRankSeq_def, hfac,
        mul_right_comm (n + 1 : ℝ) (n.factorial : ℝ), hchoose_real, pow_succ']
      field_simp [hk0, hkn0]
    exact hEq.symm

private theorem projectiveBoxLogSeq_bounds_of_nonneg (d : ℕ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (k : ℝ) * h * projectiveRankSeq d k ≤ projectiveBoxLogSeq d h k ∧
      projectiveBoxLogSeq d h k ≤ ((k : ℝ) * h + Real.log 3) * projectiveRankSeq d k := by
  have hexp1 : 1 ≤ Real.exp ((k : ℝ) * h) := Real.one_le_exp (mul_nonneg (by positivity) hh)
  have hfloor_low : Real.exp ((k : ℝ) * h) ≤
      ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp ((k : ℝ) * h))
    push_cast
    linarith
  have hfloor_high : ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) ≤
      3 * Real.exp ((k : ℝ) * h) := by
    have hfl := Nat.floor_le (le_of_lt (Real.exp_pos ((k : ℝ) * h)))
    push_cast
    linarith
  have hlog_low : (k : ℝ) * h ≤
      Real.log ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) := by
    have hle := Real.log_le_log (Real.exp_pos ((k : ℝ) * h)) hfloor_low
    rwa [Real.log_exp] at hle
  have hlog_high :
      Real.log ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) ≤
        (k : ℝ) * h + Real.log 3 := by
    have hpos : (0 : ℝ) < ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) := by positivity
    have hle := Real.log_le_log hpos hfloor_high
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hle
    linarith
  have hrk_nn : 0 ≤ projectiveRankSeq d k := by
    rw [projectiveRankSeq_def]
    positivity
  have heq : projectiveBoxLogSeq d h k =
      Real.log ((2 * Nat.floor (Real.exp ((k : ℝ) * h)) + 1 : ℕ) : ℝ) * projectiveRankSeq d k := by
    rw [projectiveBoxLogSeq_def, projectiveBoxCard_def, Nat.cast_pow, Real.log_pow,
      projectiveRankSeq_def, mul_comm]
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hlog_low hrk_nn,
    mul_le_mul_of_nonneg_right hlog_high hrk_nn⟩

/-- Exact truncated volume limit of projective integer-polynomial boxes across all real height
parameters `h : ℝ`: `hilbertSamuelRatio d (projectiveBoxLogSeq d h)` converges to
`max 0 ((d + 1 : ℝ) * h)`. -/
theorem tendsto_hilbertSamuelRatio_projectiveBoxLogSeq (d : ℕ) (h : ℝ) :
    Tendsto (hilbertSamuelRatio d (projectiveBoxLogSeq d h))
      atTop (𝓝 (max 0 ((d + 1 : ℝ) * h))) := by
  by_cases hh : h < 0
  · have hmax : max 0 ((d + 1 : ℝ) * h) = 0 :=
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hh))
    rw [hmax]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hfloor : Nat.floor (Real.exp ((k : ℝ) * h)) = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk_pos hh))
    simp [hilbertSamuelRatio_def, projectiveBoxLogSeq_def, projectiveBoxCard_def, hfloor]
  · push Not at hh
    rw [max_eq_right (mul_nonneg (by positivity) hh)]
    have hLowLim : Tendsto (fun k : ℕ ↦ ((d + 1 : ℝ) * h) *
        ((d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d))
        atTop (𝓝 ((d + 1 : ℝ) * h)) := by
      simpa using (tendsto_projectiveRankSeq d).const_mul ((d + 1 : ℝ) * h)
    have hInvLog : Tendsto (fun k : ℕ ↦ ((d + 1 : ℝ) * Real.log 3 / (k : ℝ)) *
        ((d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d)) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun k : ℕ ↦ ((d + 1 : ℝ) * Real.log 3) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hdiv0.mul (tendsto_projectiveRankSeq d)
    have hHighLim := hLowLim.add hInvLog
    rw [add_zero] at hHighLim
    have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hHighLim ?_ ?_
    · filter_upwards [Ici_mem_atTop 1] with k hk
      have hk1 : 1 ≤ k := hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hkd0 : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d hk0
      have hId : ((d + 1 : ℝ) * h) * ((d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d) =
          ((d + 1).factorial : ℝ) * ((k : ℝ) * h * projectiveRankSeq d k) / (k : ℝ) ^ (d + 1) := by
        rw [hfac, pow_succ']
        field_simp [hk0, hkd0]
      rw [hId, hilbertSamuelRatio_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (projectiveBoxLogSeq_bounds_of_nonneg d hh k).1 (by positivity))
        (by positivity)
    · filter_upwards [Ici_mem_atTop 1] with k hk
      have hk1 : 1 ≤ k := hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hkd0 : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d hk0
      have hId : ((d + 1 : ℝ) * h) * ((d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d) +
          ((d + 1 : ℝ) * Real.log 3 / (k : ℝ)) *
            ((d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d) =
          ((d + 1).factorial : ℝ) *
            (((k : ℝ) * h + Real.log 3) * projectiveRankSeq d k) / (k : ℝ) ^ (d + 1) := by
        rw [hfac, pow_succ']
        field_simp [hk0, hkd0]
      rw [hId, hilbertSamuelRatio_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (projectiveBoxLogSeq_bounds_of_nonneg d hh k).2 (by positivity))
        (by positivity)

/-- Concrete `IsAlmostSuperadditive` producer: in relative dimension `0`, the lattice-box sequence
`projectiveBoxLogSeq 0 h` is `(2 * Real.log 3)`-almost superadditive for every `h : ℝ`. -/
theorem isAlmostSuperadditive_projectiveBoxLogSeq_zero (h : ℝ) :
    IsAlmostSuperadditive (2 * Real.log 3) (projectiveBoxLogSeq 0 h) := fun m n ↦ by
  by_cases hh : h < 0
  · have hle3 : ∀ k : ℕ, projectiveBoxLogSeq 0 h k ≤ Real.log 3 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        simp [projectiveBoxLogSeq_def, projectiveBoxCard_def]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        have hfloor : Nat.floor (Real.exp ((k : ℝ) * h)) = 0 :=
          Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk_pos hh))
        have h0 : projectiveBoxLogSeq 0 h k = 0 := by
          simp [projectiveBoxLogSeq_def, projectiveBoxCard_def, hfloor]
        rw [h0]
        exact Real.log_nonneg (by norm_num)
    have hm := hle3 m
    have hn := hle3 n
    have hmn := projectiveBoxLogSeq_nonneg 0 h (m + n)
    linarith
  · push Not at hh
    have hm := (projectiveBoxLogSeq_bounds_of_nonneg 0 hh m).2
    have hn := (projectiveBoxLogSeq_bounds_of_nonneg 0 hh n).2
    have hmn := (projectiveBoxLogSeq_bounds_of_nonneg 0 hh (m + n)).1
    have hrk : ∀ k : ℕ, projectiveRankSeq 0 k = 1 := fun k ↦ by simp [projectiveRankSeq_def]
    rw [hrk m, mul_one] at hm
    rw [hrk n, mul_one] at hn
    rw [hrk (m + n), mul_one, Nat.cast_add] at hmn
    linarith

/-- Exact evaluation of `feketeSupSlope` on `projectiveBoxLogSeq 0 h` for every `h : ℝ`. -/
theorem feketeSupSlope_projectiveBoxLogSeq_zero (h : ℝ) :
    feketeSupSlope (2 * Real.log 3) (projectiveBoxLogSeq 0 h) = max 0 h := by
  have hBdd : BddAbove
      ((fun k : ℕ ↦ (projectiveBoxLogSeq 0 h k - 2 * Real.log 3) / (k : ℝ)) '' Set.Ici 1) := by
    refine ⟨max 0 h, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    dsimp only
    have hk1 : 1 ≤ k := hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    by_cases hh : h < 0
    · have hfloor : Nat.floor (Real.exp ((k : ℝ) * h)) = 0 :=
        Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk_pos hh))
      have h0 : projectiveBoxLogSeq 0 h k = 0 := by
        simp [projectiveBoxLogSeq_def, projectiveBoxCard_def, hfloor]
      rw [h0, zero_sub]
      exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hk_pos))
        (le_max_left 0 h)
    · push Not at hh
      have hub := (projectiveBoxLogSeq_bounds_of_nonneg 0 hh k).2
      have hrk : projectiveRankSeq 0 k = 1 := by simp [projectiveRankSeq_def]
      rw [hrk, mul_one] at hub
      have hle_h : (projectiveBoxLogSeq 0 h k - 2 * Real.log 3) / (k : ℝ) ≤ h := by
        rw [div_le_iff₀ hk_pos]
        linarith
      exact le_trans hle_h (le_max_right 0 h)
  have hFekete :=
    tendsto_div_feketeSupSlope (isAlmostSuperadditive_projectiveBoxLogSeq_zero h) hBdd
  have hBox0 := tendsto_hilbertSamuelRatio_projectiveBoxLogSeq 0 h
  simp only [Nat.cast_zero, zero_add, one_mul] at hBox0
  have hBox : Tendsto (fun k : ℕ ↦ projectiveBoxLogSeq 0 h k / (k : ℝ)) atTop (𝓝 (max 0 h)) :=
    hBox0.congr fun k ↦ by simp [hilbertSamuelRatio_def]
  exact tendsto_nhds_unique hFekete hBox

/-- In the positive regime `lam ≥ -fsHeightSlope d`, `hilbertSamuelRatio d (fsBoxLogSeq d lam)`
converges to `arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam)`. -/
theorem tendsto_hilbertSamuelRatio_fsBoxLogSeq_of_ge (d : ℕ) {lam : ℝ}
    (hlam : -fsHeightSlope d ≤ lam) :
    Tendsto (hilbertSamuelRatio d (fsBoxLogSeq d lam)) atTop
      (𝓝 (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hh : 0 ≤ fsHeightSlope d + lam := by linarith
  have hvol : arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) =
      max 0 ((d + 1 : ℝ) * (fsHeightSlope d + lam)) := by
    rw [fsArithHyperplane_def,
      arithVol_projectiveHyperplaneClass (Nat.succ_le_succ (Nat.zero_le d)) 0,
      max_eq_right (mul_nonneg (by positivity) hh)]
    push_cast
    ring
  rw [hvol]
  exact tendsto_hilbertSamuelRatio_projectiveBoxLogSeq d (fsHeightSlope d + lam)

/-- Concrete unconditional producer on `ProjectiveArithChowRing 2` ($\mathbb{P}^1_{\mathbb{Z}}$):
`fsBoxLogSeq 1 0` is nonnegative and its normalized Hilbert–Samuel ratio converges to `1 / 2`. -/
theorem fsProducer_dimOne :
    (∀ k : ℕ, 0 ≤ fsBoxLogSeq 1 0 k) ∧
      arithVol (projectiveArithDeg 2 0) 2 (fsArithHyperplane 1 0) = 1 / 2 ∧
      Tendsto (hilbertSamuelRatio 1 (fsBoxLogSeq 1 0)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdeg := arithVol_fsArithHyperplane_zero_evals.1
  refine ⟨fun k ↦ projectiveBoxLogSeq_nonneg 1 _ k, hdeg, ?_⟩
  rw [← hdeg]
  exact tendsto_hilbertSamuelRatio_fsBoxLogSeq_of_ge 1 (by linarith [fsHeightSlope_nonneg 1])

/-- Concrete unconditional producer on `ProjectiveArithChowRing 3` ($\mathbb{P}^2_{\mathbb{Z}}$):
`fsBoxLogSeq 2 0` is nonnegative and its normalized Hilbert–Samuel ratio converges to `5 / 4`. -/
theorem fsProducer_dimTwo :
    (∀ k : ℕ, 0 ≤ fsBoxLogSeq 2 0 k) ∧
      arithVol (projectiveArithDeg 3 0) 3 (fsArithHyperplane 2 0) = 5 / 4 ∧
      Tendsto (hilbertSamuelRatio 2 (fsBoxLogSeq 2 0)) atTop (𝓝 (5 / 4 : ℝ)) := by
  have hdeg := arithVol_fsArithHyperplane_zero_evals.2.1
  refine ⟨fun k ↦ projectiveBoxLogSeq_nonneg 2 _ k, hdeg, ?_⟩
  rw [← hdeg]
  exact tendsto_hilbertSamuelRatio_fsBoxLogSeq_of_ge 2 (by linarith [fsHeightSlope_nonneg 2])

/-- Concrete unconditional producer on `ProjectiveArithChowRing 4` ($\mathbb{P}^3_{\mathbb{Z}}$):
`fsBoxLogSeq 3 0` is nonnegative and its normalized Hilbert–Samuel ratio converges to `13 / 6`. -/
theorem fsProducer_dimThree :
    (∀ k : ℕ, 0 ≤ fsBoxLogSeq 3 0 k) ∧
      arithVol (projectiveArithDeg 4 0) 4 (fsArithHyperplane 3 0) = 13 / 6 ∧
      Tendsto (hilbertSamuelRatio 3 (fsBoxLogSeq 3 0)) atTop (𝓝 (13 / 6 : ℝ)) := by
  have hdeg := arithVol_fsArithHyperplane_zero_evals.2.2
  refine ⟨fun k ↦ projectiveBoxLogSeq_nonneg 3 _ k, hdeg, ?_⟩
  rw [← hdeg]
  exact tendsto_hilbertSamuelRatio_fsBoxLogSeq_of_ge 3 (by linarith [fsHeightSlope_nonneg 3])

/-- Universal nonnegativity of section-counting volume limits: any sequence `h0Seq : ℕ → ℝ` that is
eventually nonnegative has nonnegative Hilbert–Samuel limit `0 ≤ V`. -/
theorem nonneg_of_tendsto_hilbertSamuelRatio {d : ℕ} {h0Seq : ℕ → ℝ} {V : ℝ}
    (hNonneg : ∀ᶠ k in atTop, 0 ≤ h0Seq k)
    (hLim : Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 V)) :
    0 ≤ V := by
  refine ge_of_tendsto hLim ?_
  filter_upwards [hNonneg] with k hk
  exact hilbertSamuelRatio_nonneg d hk

/-- Whenever `lam < -fsHeightSlope d`, the twisted Fubini–Study self-intersection degree
`arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam)` is strictly negative. -/
theorem arithVol_fsArithHyperplane_neg_of_lt (d : ℕ) {lam : ℝ}
    (hlam : lam < -fsHeightSlope d) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) < 0 := by
  rw [fsArithHyperplane_def,
    arithVol_projectiveHyperplaneClass (Nat.succ_le_succ (Nat.zero_le d)) 0]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  exact mul_neg_of_pos_of_neg hd_pos (by linarith)

/-- Explicit negative self-intersection evaluations at `lam = -2` across dimensions `d = 1, 2, 3`
($-7/2$, $-19/4$, and $-35/6$). -/
theorem arithVol_fsArithHyperplane_neg_two_evals :
    arithVol (projectiveArithDeg 2 0) 2 (fsArithHyperplane 1 (-2)) = -7 / 2 ∧
      arithVol (projectiveArithDeg 3 0) 3 (fsArithHyperplane 2 (-2)) = -19 / 4 ∧
      arithVol (projectiveArithDeg 4 0) 4 (fsArithHyperplane 3 (-2)) = -35 / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arithVol_fsArithHyperplane_dimOne]
    norm_num
  · rw [arithVol_fsArithHyperplane_dimTwo]
    norm_num
  · rw [arithVol_fsArithHyperplane_dimThree]
    norm_num

/-- Sharpness theorem (indispensability of Arakelov ampleness/positivity): for every `d : ℕ` and
every `lam < -fsHeightSlope d`, no nonnegative sequence `h0Seq : ℕ → ℝ` can satisfy
`Tendsto (hilbertSamuelRatio d h0Seq) atTop (𝓝 (arithVol ... (fsArithHyperplane d lam)))`. -/
theorem not_tendsto_hilbertSamuelRatio_fs_of_lt (d : ℕ) {lam : ℝ}
    (hlam : lam < -fsHeightSlope d) {h0Seq : ℕ → ℝ} (hNonneg : ∀ k : ℕ, 0 ≤ h0Seq k) :
    ¬ Tendsto (hilbertSamuelRatio d h0Seq) atTop
      (𝓝 (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  intro hLim
  have hge := nonneg_of_tendsto_hilbertSamuelRatio (Eventually.of_forall hNonneg) hLim
  have hlt := arithVol_fsArithHyperplane_neg_of_lt d hlam
  linarith

/-- Explicit `max 0` truncation gap in the sub-Fubini–Study regime `lam < -fsHeightSlope d`:
`fsBoxLogSeq d lam k = 0` for all `k ≥ 1` and its normalized Hilbert–Samuel limit equals `0`,
strictly exceeding `arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam)`. -/
theorem fsBoxLogSeq_truncation_gap_of_lt (d : ℕ) {lam : ℝ}
    (hlam : lam < -fsHeightSlope d) :
    (∀ k : ℕ, 1 ≤ k → fsBoxLogSeq d lam k = 0) ∧
      Tendsto (hilbertSamuelRatio d (fsBoxLogSeq d lam)) atTop (𝓝 0) ∧
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) < 0 := by
  have hh : fsHeightSlope d + lam < 0 := by linarith
  refine ⟨fun k hk ↦ ?_, ?_, arithVol_fsArithHyperplane_neg_of_lt d hlam⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hfloor : Nat.floor (Real.exp ((k : ℝ) * (fsHeightSlope d + lam))) = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk_pos hh))
    simp [fsBoxLogSeq_apply, projectiveBoxLogSeq_def, projectiveBoxCard_def, hfloor]
  · have hTend := tendsto_hilbertSamuelRatio_projectiveBoxLogSeq d (fsHeightSlope d + lam)
    have hmax : max 0 ((d + 1 : ℝ) * (fsHeightSlope d + lam)) = 0 :=
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hh))
    rwa [hmax] at hTend

end ProducersAndSharpness

end AlgebraicGeometry.Arakelov.AmpleAsymptotics
