module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Complex.Laurent.Series

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Sqrt

/-!
# Briot–Bouquet Regular-Singular ODE Systems and Convergent Half-Integer Puiseux Series

Foundational predicates and analytic calculus for regular-singular Briot–Bouquet differential
systems and half-integer Puiseux expansions in `ℂ`:

1. **Diagonal Briot–Bouquet systems (`PaperLib.ODE.IsDiagonalBriotBouquetSolOn`)**: solution
   predicate for `z * w'(z) + diag(μ) * w(z) = b + z * F(z, w(z))` on `S ⊆ ℂ`, open-set
   `HasDerivAt` characterization, subset restriction, congruence, and non-resonant value
   determination `w 0 i = b i / μ i` at `z = 0`.
2. **Matrix Briot–Bouquet systems (`PaperLib.ODE.IsMatrixBriotBouquetSolOn`)**: coupled
   regular-singular systems `z * w'(z) + M₀ *ᵥ w(z) = b + z * F(z, w(z))` and similarity
   diagonalization (`PaperLib.ODE.isMatrixBriotBouquetSolOn_diagonalize`).
3. **Convergent half-integer Puiseux series (`PaperLib.ODE.HasHalfPuiseuxOn`)**: series
   `∑_{n ∈ ℤ} u(τ)^n * c_n` with `u(τ)^2 = τ - τ₀`, bridge from
   `TauCeti.HasLaurentSeriesOnAnnulus`, closure under `+`, `-`, scalar multiplication, and
   left-bounded Cauchy products (`PaperLib.ODE.HasHalfPuiseuxOn.mul_of_bddBelow`), power-series
   shifts (`PaperLib.ODE.hasLaurentSeriesOnAnnulus_zpow_mul_of_hasFPowerSeriesOnBall`),
   term-by-term differentiation
   (`PaperLib.ODE.hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus`), and concrete square-root
   branch derivative helpers on real right/left intervals and complex slit disks.

## Main definitions

- `PaperLib.ODE.IsDiagonalBriotBouquetSolOn`: solution predicate for diagonal regular-singular
  Briot–Bouquet differential systems on `S ⊆ ℂ`.
- `PaperLib.ODE.IsMatrixBriotBouquetSolOn`: solution predicate for matrix regular-singular
  Briot–Bouquet differential systems on `S ⊆ ℂ`.
- `PaperLib.ODE.HasHalfPuiseuxOn`: convergent half-integer Puiseux expansion along a square-root
  branch `u(τ)^2 = τ - τ₀` on `S ⊆ ℂ`.

## Main results

- Diagonal: `PaperLib.ODE.isDiagonalBriotBouquetSolOn_def`,
  `PaperLib.ODE.isDiagonalBriotBouquetSolOn_iff`,
  `PaperLib.ODE.isDiagonalBriotBouquetSolOn_of_isOpen_iff`,
  `PaperLib.ODE.IsDiagonalBriotBouquetSolOn.mono`, `PaperLib.ODE.IsDiagonalBriotBouquetSolOn.congr`,
  `PaperLib.ODE.IsDiagonalBriotBouquetSolOn.eval_zero`,
  `PaperLib.ODE.isDiagonalBriotBouquetSolOn_const_div`.
- Matrix: `PaperLib.ODE.isMatrixBriotBouquetSolOn_def`,
  `PaperLib.ODE.isMatrixBriotBouquetSolOn_iff`,
  `PaperLib.ODE.isMatrixBriotBouquetSolOn_of_isOpen_iff`,
  `PaperLib.ODE.IsMatrixBriotBouquetSolOn.mono`, `PaperLib.ODE.IsMatrixBriotBouquetSolOn.congr`,
  `PaperLib.ODE.IsMatrixBriotBouquetSolOn.eval_zero`, `PaperLib.ODE.isMatrixBriotBouquetSolOn_conj`,
  `PaperLib.ODE.isMatrixBriotBouquetSolOn_diagonal_iff`,
  `PaperLib.ODE.isMatrixBriotBouquetSolOn_diagonalize`.
- Puiseux: `PaperLib.ODE.hasHalfPuiseuxOn_def`, `PaperLib.ODE.hasHalfPuiseuxOn_iff`,
  `PaperLib.ODE.HasHalfPuiseuxOn.mono`, `PaperLib.ODE.HasHalfPuiseuxOn.congr`,
  `PaperLib.ODE.HasHalfPuiseuxOn.zero`,
  `PaperLib.ODE.hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus`, `PaperLib.ODE.HasHalfPuiseuxOn.add`,
  `PaperLib.ODE.HasHalfPuiseuxOn.neg`, `PaperLib.ODE.HasHalfPuiseuxOn.sub`,
  `PaperLib.ODE.HasHalfPuiseuxOn.smul`, `PaperLib.ODE.HasHalfPuiseuxOn.mul_of_bddBelow`,
  `PaperLib.ODE.hasLaurentSeriesOnAnnulus_zpow_mul_of_hasFPowerSeriesOnBall`,
  `PaperLib.ODE.hasHalfPuiseuxOn_zpow_mul_of_hasFPowerSeriesOnBall`,
  `PaperLib.ODE.hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus`,
  `PaperLib.ODE.hasHalfPuiseuxOn_sub_mul_deriv_of_hasLaurentSeriesOnAnnulus`.
- Branches: `PaperLib.ODE.hasDerivWithinAt_ofReal_sqrt_sub`, `PaperLib.ODE.ofReal_sqrt_sub_spec`,
  `PaperLib.ODE.hasHalfPuiseuxOn_ofReal_right`, `PaperLib.ODE.hasHalfPuiseuxOn_deriv_ofReal_right`,
  `PaperLib.ODE.hasDerivWithinAt_I_mul_ofReal_sqrt_sub`, `PaperLib.ODE.I_mul_ofReal_sqrt_sub_spec`,
  `PaperLib.ODE.hasHalfPuiseuxOn_ofReal_left`, `PaperLib.ODE.hasHalfPuiseuxOn_deriv_ofReal_left`,
  `PaperLib.ODE.hasDerivAt_sqrt_sub`, `PaperLib.ODE.hasDerivWithinAt_sqrt_sub`,
  `PaperLib.ODE.sqrt_sub_spec_of_mem_eball`, `PaperLib.ODE.sqrt_sub_spec_of_mem_ball`,
  `PaperLib.ODE.hasHalfPuiseuxOn_slitDisk`, `PaperLib.ODE.hasHalfPuiseuxOn_deriv_slitDisk`,
  `PaperLib.ODE.hasDerivAt_I_mul_sqrt_sub`, `PaperLib.ODE.hasDerivWithinAt_I_mul_sqrt_sub`,
  `PaperLib.ODE.I_mul_sqrt_sub_spec_of_mem_eball`, `PaperLib.ODE.I_mul_sqrt_sub_spec_of_mem_ball`,
  `PaperLib.ODE.hasHalfPuiseuxOn_negSlitDisk`, `PaperLib.ODE.hasHalfPuiseuxOn_deriv_negSlitDisk`.

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- V. I. Arnol'd, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Grundlehren
  der mathematischen Wissenschaften, Springer, New York, 1988.
  DOI: `10.1007/978-1-4612-1037-5`.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics, American Mathematical Society, 2012. DOI: `10.1090/gsm/140`.
- S. S. Miller and P. T. Mocanu, *Univalent solutions of Briot-Bouquet differential equations*,
  Journal of Differential Equations, 1985. DOI: `10.1016/0022-0396(85)90082-8`.
- R. Gérard and H. Tahara, *Holomorphic and Singular Solutions of Nonlinear Singular First Order
  Partial Differential Equations*, Publications of the Research Institute for Mathematical
  Sciences, 1990. DOI: `10.2977/prims/1195170572`.
- H. B. Fine, *On the Functions Defined by Differential Equations, with an Extension of the
  Puiseux Polygon Construction to these Equations*, American Journal of Mathematics, 1889.
  DOI: `10.2307/2369347`.
- J. S. Howland, *Puiseux series for resonances at an embedded eigenvalue*, Pacific Journal of
  Mathematics, 1974. DOI: `10.2140/pjm.1974.55.157`.
-/

public section

namespace PaperLib.ODE

open Filter Metric Set
open scoped Matrix Topology NNReal ENNReal

/-! ### 1. Diagonal Briot–Bouquet Regular-Singular ODE Systems -/

section DiagonalBriotBouquet

/-- `w : ℂ → Fin d → ℂ` solves the diagonal Briot–Bouquet regular-singular differential system
`z * w'(z) + diag(μ) * w(z) = b + z * F(z, w(z))` on `S ⊆ ℂ` when each coordinate `w · i` admits a
complex derivative `dw` within `S` at every `z ∈ S` satisfying
`z * dw + (μ i : ℂ) * w z i = b i + z * F z (w z) i`. -/
def IsDiagonalBriotBouquetSolOn (d : ℕ) (μ : Fin d → ℝ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ)) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ i : Fin d, ∃ dw : ℂ,
    HasDerivWithinAt (fun u ↦ w u i) dw S z ∧ z * dw + (μ i : ℂ) * w z i = b i + z * F z (w z) i

/-- Definitional unfolding of `PaperLib.ODE.IsDiagonalBriotBouquetSolOn`. -/
theorem isDiagonalBriotBouquetSolOn_def (d : ℕ) (μ : Fin d → ℝ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ)) (S : Set ℂ) :
    IsDiagonalBriotBouquetSolOn d μ b F w S = (∀ z ∈ S, ∀ i : Fin d, ∃ dw : ℂ,
      HasDerivWithinAt (fun u ↦ w u i) dw S z ∧
        z * dw + (μ i : ℂ) * w z i = b i + z * F z (w z) i) := by rfl

/-- Characterization of `PaperLib.ODE.IsDiagonalBriotBouquetSolOn` as an equivalence. -/
@[grind =]
theorem isDiagonalBriotBouquetSolOn_iff {d : ℕ} {μ : Fin d → ℝ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ} :
    IsDiagonalBriotBouquetSolOn d μ b F w S ↔ ∀ z ∈ S, ∀ i : Fin d, ∃ dw : ℂ,
      HasDerivWithinAt (fun u ↦ w u i) dw S z ∧
        z * dw + (μ i : ℂ) * w z i = b i + z * F z (w z) i := Iff.rfl

/-- On an open set `U ⊆ ℂ`, solving a diagonal Briot–Bouquet system within `U` is equivalent to
solving it with two-sided complex derivatives `HasDerivAt` at every `z ∈ U`. -/
theorem isDiagonalBriotBouquetSolOn_of_isOpen_iff {d : ℕ} {μ : Fin d → ℝ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {U : Set ℂ} (hU : IsOpen U) :
    IsDiagonalBriotBouquetSolOn d μ b F w U ↔ ∀ z ∈ U, ∀ i : Fin d, ∃ dw : ℂ,
      HasDerivAt (fun u ↦ w u i) dw z ∧ z * dw + (μ i : ℂ) * w z i = b i + z * F z (w z) i :=
  forall₂_congr fun _ hz ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦
    and_congr_left' ⟨fun h ↦ h.hasDerivAt (hU.mem_nhds hz), fun h ↦ h.hasDerivWithinAt⟩

/-- Subset restriction for solutions of a diagonal Briot–Bouquet system. -/
theorem IsDiagonalBriotBouquetSolOn.mono {d : ℕ} {μ : Fin d → ℝ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S T : Set ℂ}
    (hw : IsDiagonalBriotBouquetSolOn d μ b F w S) (hTS : T ⊆ S) :
    IsDiagonalBriotBouquetSolOn d μ b F w T := fun z hz i ↦
  let ⟨dw, hdw, heq⟩ := hw z (hTS hz) i; ⟨dw, hdw.mono hTS, heq⟩

/-- Pointwise congruence on `S` for solutions of a diagonal Briot–Bouquet system. -/
theorem IsDiagonalBriotBouquetSolOn.congr {d : ℕ} {μ : Fin d → ℝ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w₁ w₂ : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    (hw : IsDiagonalBriotBouquetSolOn d μ b F w₁ S) (hww : Set.EqOn w₁ w₂ S) :
    IsDiagonalBriotBouquetSolOn d μ b F w₂ S := by
  intro z hz i; obtain ⟨dw, hdw, heq⟩ := hw z hz i
  have hcoord : Set.EqOn (fun u ↦ w₁ u i) (fun u ↦ w₂ u i) S := fun u hu ↦ congrFun (hww hu) i
  refine ⟨dw, hdw.congr hcoord.symm (hcoord hz).symm, ?_⟩; rwa [← hww hz]

/-- At the regular singular point `z = 0 ∈ S`, any non-resonant coordinate (`μ i ≠ 0`) of a
diagonal Briot–Bouquet solution satisfies `w 0 i = b i / (μ i : ℂ)`. -/
theorem IsDiagonalBriotBouquetSolOn.eval_zero {d : ℕ} {μ : Fin d → ℝ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    (hw : IsDiagonalBriotBouquetSolOn d μ b F w S) (h0 : (0 : ℂ) ∈ S) {i : Fin d}
    (hμ : μ i ≠ 0) : w 0 i = b i / (μ i : ℂ) := by
  obtain ⟨_, _, heq⟩ := hw 0 h0 i
  simp only [zero_mul, zero_add] at heq
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hμ)).mpr (by simpa [mul_comm] using heq)

/-- Benchmark witness: for non-resonant `μ`, the constant vector `z ↦ fun i ↦ b i / (μ i : ℂ)`
solves the homogeneous-perturbation diagonal Briot–Bouquet system `F = 0` on every `S ⊆ ℂ`. -/
theorem isDiagonalBriotBouquetSolOn_const_div {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i : Fin d, μ i ≠ 0)
    (b : Fin d → ℂ) (S : Set ℂ) :
    IsDiagonalBriotBouquetSolOn d μ b (fun _ _ _ ↦ 0) (fun _ i ↦ b i / (μ i : ℂ)) S :=
  fun z _ i ↦ ⟨0, hasDerivWithinAt_const z S (b i / (μ i : ℂ)),
    by simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hμ i))]⟩

end DiagonalBriotBouquet

/-! ### 2. Matrix Briot–Bouquet Regular-Singular ODE Systems and Diagonalization -/

section MatrixBriotBouquet

/-- `w : ℂ → Fin d → ℂ` solves the matrix Briot–Bouquet regular-singular differential system
`z * w'(z) + M₀ *ᵥ w(z) = b + z * F(z, w(z))` on `S ⊆ ℂ` when at each `z ∈ S` there exists a
velocity vector `dw : Fin d → ℂ` such that each coordinate `w · i` has derivative `dw i` within
`S` at `z` and `z * dw i + (M₀ *ᵥ w z) i = b i + z * F z (w z) i`. -/
def IsMatrixBriotBouquetSolOn (d : ℕ) (M₀ : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ)) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ dw : Fin d → ℂ, (∀ i : Fin d, HasDerivWithinAt (fun u ↦ w u i) (dw i) S z) ∧
    (∀ i : Fin d, z * dw i + (M₀ *ᵥ w z) i = b i + z * F z (w z) i)

/-- Definitional unfolding of `PaperLib.ODE.IsMatrixBriotBouquetSolOn`. -/
theorem isMatrixBriotBouquetSolOn_def (d : ℕ) (M₀ : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ)) (S : Set ℂ) :
    IsMatrixBriotBouquetSolOn d M₀ b F w S = (∀ z ∈ S, ∃ dw : Fin d → ℂ,
      (∀ i : Fin d, HasDerivWithinAt (fun u ↦ w u i) (dw i) S z) ∧
        (∀ i : Fin d, z * dw i + (M₀ *ᵥ w z) i = b i + z * F z (w z) i)) := by rfl

/-- Characterization of `PaperLib.ODE.IsMatrixBriotBouquetSolOn` as an equivalence. -/
@[grind =]
theorem isMatrixBriotBouquetSolOn_iff {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ} :
    IsMatrixBriotBouquetSolOn d M₀ b F w S ↔ ∀ z ∈ S, ∃ dw : Fin d → ℂ,
      (∀ i : Fin d, HasDerivWithinAt (fun u ↦ w u i) (dw i) S z) ∧
        (∀ i : Fin d, z * dw i + (M₀ *ᵥ w z) i = b i + z * F z (w z) i) := Iff.rfl

/-- On an open set `U ⊆ ℂ`, solving a matrix Briot–Bouquet system within `U` is equivalent to
solving it with two-sided complex derivatives `HasDerivAt` at every `z ∈ U`. -/
theorem isMatrixBriotBouquetSolOn_of_isOpen_iff {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ}
    {b : Fin d → ℂ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {U : Set ℂ}
    (hU : IsOpen U) :
    IsMatrixBriotBouquetSolOn d M₀ b F w U ↔ ∀ z ∈ U, ∃ dw : Fin d → ℂ,
      (∀ i : Fin d, HasDerivAt (fun u ↦ w u i) (dw i) z) ∧
        (∀ i : Fin d, z * dw i + (M₀ *ᵥ w z) i = b i + z * F z (w z) i) :=
  forall₂_congr fun _ hz ↦ exists_congr fun _ ↦ and_congr_left'
    (forall_congr' fun _ ↦ ⟨fun h ↦ h.hasDerivAt (hU.mem_nhds hz), fun h ↦ h.hasDerivWithinAt⟩)

/-- Subset restriction for solutions of a matrix Briot–Bouquet system. -/
theorem IsMatrixBriotBouquetSolOn.mono {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S T : Set ℂ}
    (hw : IsMatrixBriotBouquetSolOn d M₀ b F w S) (hTS : T ⊆ S) :
    IsMatrixBriotBouquetSolOn d M₀ b F w T := fun z hz ↦
  let ⟨dw, hdw, heq⟩ := hw z (hTS hz); ⟨dw, fun i ↦ (hdw i).mono hTS, heq⟩

/-- Pointwise congruence on `S` for solutions of a matrix Briot–Bouquet system. -/
theorem IsMatrixBriotBouquetSolOn.congr {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ} {b : Fin d → ℂ}
    {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w₁ w₂ : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    (hw : IsMatrixBriotBouquetSolOn d M₀ b F w₁ S) (hww : Set.EqOn w₁ w₂ S) :
    IsMatrixBriotBouquetSolOn d M₀ b F w₂ S := by
  intro z hz; obtain ⟨dw, hdw, heq⟩ := hw z hz
  refine ⟨dw, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcoord : Set.EqOn (fun u ↦ w₁ u i) (fun u ↦ w₂ u i) S := fun u hu ↦ congrFun (hww hu) i
    exact (hdw i).congr hcoord.symm (hcoord hz).symm
  · rw [← hww hz]; exact heq i

/-- At `z = 0 ∈ S`, any solution of a matrix Briot–Bouquet system satisfies `M₀ *ᵥ w 0 = b`. -/
theorem IsMatrixBriotBouquetSolOn.eval_zero {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ}
    {b : Fin d → ℂ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    (hw : IsMatrixBriotBouquetSolOn d M₀ b F w S) (h0 : (0 : ℂ) ∈ S) : M₀ *ᵥ w 0 = b := by
  obtain ⟨_, _, heq⟩ := hw 0 h0; ext i
  simpa only [zero_mul, zero_add, add_zero] using heq i

/-- Forward similarity transformation of a matrix Briot–Bouquet solution under `P * Q = 1`. -/
private lemma isMatrixBriotBouquetSolOn_conj_mp {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ}
    {b : Fin d → ℂ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hPQ : P * Q = 1)
    (hw : IsMatrixBriotBouquetSolOn d M₀ b F w S) :
    IsMatrixBriotBouquetSolOn d (Q * M₀ * P) (Q *ᵥ b)
      (fun z v ↦ Q *ᵥ F z (P *ᵥ v)) (fun z ↦ Q *ᵥ w z) S := by
  intro z hz; obtain ⟨dw, hdw, heq⟩ := hw z hz
  refine ⟨Q *ᵥ dw, fun i ↦ ?_, fun i ↦ ?_⟩
  · convert HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hdw j).const_mul (Q i j) using 1
    · ext u; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  · have hPw : P *ᵥ (Q *ᵥ w z) = w z := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hQM : ((Q * M₀ * P) *ᵥ (Q *ᵥ w z)) i = (Q *ᵥ (M₀ *ᵥ w z)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * M₀) P Q, hPQ, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    dsimp only; rw [hQM, hPw]; simp only [Matrix.mulVec, dotProduct]
    calc z * (∑ j : Fin d, Q i j * dw j) + ∑ j : Fin d, Q i j * (M₀ *ᵥ w z) j
        = ∑ j : Fin d, Q i j * (z * dw j + (M₀ *ᵥ w z) j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, Q i j * (b j + z * F z (w z) j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [heq j]
      _ = (∑ j : Fin d, Q i j * b j) + z * ∑ j : Fin d, Q i j * F z (w z) j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Invertible linear change of variables `v(z) = Q *ᵥ w(z)` (with `P * Q = 1` and `Q * P = 1`)
conjugates a matrix Briot–Bouquet system with leading matrix `M₀` to one with leading matrix
`Q * M₀ * P`. -/
theorem isMatrixBriotBouquetSolOn_conj {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ}
    {b : Fin d → ℂ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    IsMatrixBriotBouquetSolOn d M₀ b F w S ↔
      IsMatrixBriotBouquetSolOn d (Q * M₀ * P) (Q *ᵥ b)
        (fun z v ↦ Q *ᵥ F z (P *ᵥ v)) (fun z ↦ Q *ᵥ w z) S := by
  refine ⟨isMatrixBriotBouquetSolOn_conj_mp hPQ, fun hv ↦ ?_⟩
  have hM : P * (Q * M₀ * P) * Q = M₀ := by
    calc P * (Q * M₀ * P) * Q = P * ((Q * M₀) * (P * Q)) := by simp only [Matrix.mul_assoc]
      _ = P * (Q * M₀) := by rw [hPQ, Matrix.mul_one]
      _ = (P * Q) * M₀ := (Matrix.mul_assoc P Q M₀).symm
      _ = M₀ := by rw [hPQ, Matrix.one_mul]
  have hb : P *ᵥ (Q *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hF : (fun z v ↦ P *ᵥ (Q *ᵥ F z (P *ᵥ (Q *ᵥ v)))) = F := by
    ext z v i
    rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hw : (fun z ↦ P *ᵥ (Q *ᵥ w z)) = w := by
    ext z i; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  simpa only [hM, hb, hF, hw] using isMatrixBriotBouquetSolOn_conj_mp hQP hv

/-- A matrix Briot–Bouquet system whose leading matrix is `Matrix.diagonal (fun i ↦ (μ i : ℂ))`
is equivalent to the diagonal Briot–Bouquet system with eigenvalues `μ`. -/
theorem isMatrixBriotBouquetSolOn_diagonal_iff {d : ℕ} (μ : Fin d → ℝ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ)) (S : Set ℂ) :
    IsMatrixBriotBouquetSolOn d (Matrix.diagonal (fun i ↦ (μ i : ℂ))) b F w S ↔
      IsDiagonalBriotBouquetSolOn d μ b F w S := by
  simp only [isMatrixBriotBouquetSolOn_iff, isDiagonalBriotBouquetSolOn_iff,
    Matrix.mulVec_diagonal]
  exact forall₂_congr fun z _ ↦
    ⟨fun ⟨dw, hd, he⟩ i ↦ ⟨dw i, hd i, he i⟩,
      fun h ↦ let ⟨dw, hdw⟩ := Classical.skolem.mp h; ⟨dw, fun i ↦ (hdw i).1, fun i ↦ (hdw i).2⟩⟩

/-- Diagonalization reduction for matrix Briot–Bouquet systems: if `P * Q = 1`, `Q * P = 1`, and
`Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ))`, then `w` solves the matrix Briot–Bouquet
system `(M₀, b, F)` on `S` if and only if `z ↦ Q *ᵥ w z` solves the diagonal Briot–Bouquet
system `(μ, Q *ᵥ b, fun z v ↦ Q *ᵥ F z (P *ᵥ v))` on `S`. -/
theorem isMatrixBriotBouquetSolOn_diagonalize {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℂ}
    {b : Fin d → ℂ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)} {w : ℂ → (Fin d → ℂ)} {S : Set ℂ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {μ : Fin d → ℝ}
    (hdiag : Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ))) :
    IsMatrixBriotBouquetSolOn d M₀ b F w S ↔
      IsDiagonalBriotBouquetSolOn d μ (Q *ᵥ b) (fun z v ↦ Q *ᵥ F z (P *ᵥ v))
        (fun z ↦ Q *ᵥ w z) S := by
  rw [isMatrixBriotBouquetSolOn_conj hPQ hQP, hdiag, isMatrixBriotBouquetSolOn_diagonal_iff]

end MatrixBriotBouquet

/-! ### 3. Convergent Half-Integer Puiseux Series via `TauCeti.HasLaurentSeriesOnAnnulus` -/

section HalfPuiseux

/-- `f : ℂ → ℂ` admits a convergent half-integer Puiseux expansion with integer-indexed
coefficients `c : ℤ → ℂ` centered at `τ₀ : ℂ` along the square-root branch `u : ℂ → ℂ` on
`S ⊆ ℂ` when at every `τ ∈ S`, `u τ ≠ 0`, `u τ ^ 2 = τ - τ₀`, and the series
`∑_{n ∈ ℤ} u τ ^ n * c n` has sum `f τ`. -/
def HasHalfPuiseuxOn (f : ℂ → ℂ) (c : ℤ → ℂ) (τ₀ : ℂ) (u : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ τ ∈ S, u τ ≠ 0 ∧ u τ ^ 2 = τ - τ₀ ∧ HasSum (fun n : ℤ ↦ u τ ^ n * c n) (f τ)

/-- Definitional unfolding of `PaperLib.ODE.HasHalfPuiseuxOn`. -/
theorem hasHalfPuiseuxOn_def (f : ℂ → ℂ) (c : ℤ → ℂ) (τ₀ : ℂ) (u : ℂ → ℂ) (S : Set ℂ) :
    HasHalfPuiseuxOn f c τ₀ u S =
      (∀ τ ∈ S, u τ ≠ 0 ∧ u τ ^ 2 = τ - τ₀ ∧ HasSum (fun n : ℤ ↦ u τ ^ n * c n) (f τ)) := by rfl

/-- Characterization of `PaperLib.ODE.HasHalfPuiseuxOn` as an equivalence. -/
@[grind =]
theorem hasHalfPuiseuxOn_iff {f : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ} :
    HasHalfPuiseuxOn f c τ₀ u S ↔
      ∀ τ ∈ S, u τ ≠ 0 ∧ u τ ^ 2 = τ - τ₀ ∧ HasSum (fun n : ℤ ↦ u τ ^ n * c n) (f τ) := Iff.rfl

/-- Subset restriction for convergent half-integer Puiseux expansions. -/
theorem HasHalfPuiseuxOn.mono {f : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S T : Set ℂ}
    (hf : HasHalfPuiseuxOn f c τ₀ u S) (hTS : T ⊆ S) : HasHalfPuiseuxOn f c τ₀ u T :=
  fun τ hτ ↦ hf τ (hTS hτ)

/-- Functions agreeing on `S` share the same half-integer Puiseux expansions on `S`. -/
theorem HasHalfPuiseuxOn.congr {f g : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hf : HasHalfPuiseuxOn f c τ₀ u S) (hfg : Set.EqOn f g S) : HasHalfPuiseuxOn g c τ₀ u S :=
  fun τ hτ ↦ ⟨(hf τ hτ).1, (hf τ hτ).2.1, hfg hτ ▸ (hf τ hτ).2.2⟩

/-- The zero function admits the zero half-integer Puiseux expansion along any valid branch `u`
on `S`. -/
theorem HasHalfPuiseuxOn.zero {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hu : ∀ τ ∈ S, u τ ≠ 0 ∧ u τ ^ 2 = τ - τ₀) :
    HasHalfPuiseuxOn (fun _ ↦ 0) (fun _ ↦ 0) τ₀ u S := fun τ hτ ↦
  ⟨(hu τ hτ).1, (hu τ hτ).2, by simpa only [mul_zero] using hasSum_zero⟩

/-- Pulling back a convergent Laurent series `g(u)` on the punctured disk `Metric.eball 0 R \ {0}`
along a square-root branch `u` satisfying `u τ ∈ Metric.eball 0 R \ {0}` and `u τ ^ 2 = τ - τ₀`
on `S` yields a convergent half-integer Puiseux expansion for `τ ↦ g (u τ)` on `S`. -/
theorem hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus {g : ℂ → ℂ} {c : ℤ → ℂ} {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hu : ∀ τ ∈ S, u τ ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧ u τ ^ 2 = τ - τ₀) :
    HasHalfPuiseuxOn (fun τ ↦ g (u τ)) c τ₀ u S := by
  intro τ hτ; obtain ⟨hu_mem, hu_sq⟩ := hu τ hτ
  refine ⟨hu_mem.2, hu_sq, ?_⟩
  have hu_ann : u τ ∈ Metric.eball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) 0 := by
    simpa only [Metric.closedBall_zero] using hu_mem
  simpa only [sub_zero, smul_eq_mul] using hg.hasSum hu_ann

/-- Termwise addition of convergent half-integer Puiseux series on `S`. -/
theorem HasHalfPuiseuxOn.add {f₁ f₂ : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hf₁ : HasHalfPuiseuxOn f₁ c₁ τ₀ u S) (hf₂ : HasHalfPuiseuxOn f₂ c₂ τ₀ u S) :
    HasHalfPuiseuxOn (fun τ ↦ f₁ τ + f₂ τ) (fun n ↦ c₁ n + c₂ n) τ₀ u S := fun τ hτ ↦
  ⟨(hf₁ τ hτ).1, (hf₁ τ hτ).2.1,
    ((hf₁ τ hτ).2.2.add (hf₂ τ hτ).2.2).congr_fun fun n ↦ by dsimp only; ring⟩

/-- Termwise negation of a convergent half-integer Puiseux series on `S`. -/
theorem HasHalfPuiseuxOn.neg {f : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hf : HasHalfPuiseuxOn f c τ₀ u S) :
    HasHalfPuiseuxOn (fun τ ↦ -f τ) (fun n ↦ -c n) τ₀ u S := fun τ hτ ↦
  ⟨(hf τ hτ).1, (hf τ hτ).2.1, (hf τ hτ).2.2.neg.congr_fun fun n ↦ by dsimp only; ring⟩

/-- Termwise subtraction of convergent half-integer Puiseux series on `S`. -/
theorem HasHalfPuiseuxOn.sub {f₁ f₂ : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hf₁ : HasHalfPuiseuxOn f₁ c₁ τ₀ u S) (hf₂ : HasHalfPuiseuxOn f₂ c₂ τ₀ u S) :
    HasHalfPuiseuxOn (fun τ ↦ f₁ τ - f₂ τ) (fun n ↦ c₁ n - c₂ n) τ₀ u S := fun τ hτ ↦
  ⟨(hf₁ τ hτ).1, (hf₁ τ hτ).2.1,
    ((hf₁ τ hτ).2.2.sub (hf₂ τ hτ).2.2).congr_fun fun n ↦ by dsimp only; ring⟩

/-- Constant complex scalar multiplication of a convergent half-integer Puiseux series on `S`. -/
theorem HasHalfPuiseuxOn.smul {f : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (a : ℂ) (hf : HasHalfPuiseuxOn f c τ₀ u S) :
    HasHalfPuiseuxOn (fun τ ↦ a * f τ) (fun n ↦ a * c n) τ₀ u S := fun τ hτ ↦
  ⟨(hf τ hτ).1, (hf τ hτ).2.1,
    ((hf τ hτ).2.2.mul_left a).congr_fun fun n ↦ by dsimp only; ring⟩

/-- Cauchy product of two left-bounded convergent half-integer Puiseux series (`∀ n < N₁, c₁ n = 0`
and `∀ n < N₂, c₂ n = 0`), with finite convolution coefficients
`n ↦ ∑ k ∈ Finset.Icc N₁ (n - N₂), c₁ k * c₂ (n - k)`. -/
theorem HasHalfPuiseuxOn.mul_of_bddBelow {f₁ f₂ : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hf₁ : HasHalfPuiseuxOn f₁ c₁ τ₀ u S) (hf₂ : HasHalfPuiseuxOn f₂ c₂ τ₀ u S)
    {N₁ N₂ : ℤ} (hc₁ : ∀ n < N₁, c₁ n = 0) (hc₂ : ∀ n < N₂, c₂ n = 0) :
    HasHalfPuiseuxOn (fun τ ↦ f₁ τ * f₂ τ)
      (fun n ↦ ∑ k ∈ Finset.Icc N₁ (n - N₂), c₁ k * c₂ (n - k)) τ₀ u S := by
  intro τ hτ; obtain ⟨hu_ne, hu_sq, h₁⟩ := hf₁ τ hτ; obtain ⟨_, _, h₂⟩ := hf₂ τ hτ
  refine ⟨hu_ne, hu_sq, ?_⟩
  have hprod : HasSum (fun p : ℤ × ℤ ↦ (u τ ^ p.1 * c₁ p.1) * (u τ ^ p.2 * c₂ p.2))
      (f₁ τ * f₂ τ) := h₁.mul h₂ (summable_mul_of_summable_norm
    (summable_norm_iff.mpr h₁.summable) (summable_norm_iff.mpr h₂.summable))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun p ↦ (p.2 + p.1, p.1),
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun p ↦ by ext <;> simp }
  have hreind : HasSum (fun p : ℤ × ℤ ↦ u τ ^ p.1 * (c₁ p.2 * c₂ (p.1 - p.2)))
      (f₁ τ * f₂ τ) := by
    refine (e.hasSum_iff.mpr hprod).congr_fun fun p ↦ ?_
    dsimp [e]
    calc u τ ^ p.1 * (c₁ p.2 * c₂ (p.1 - p.2))
        = u τ ^ (p.2 + (p.1 - p.2)) * (c₁ p.2 * c₂ (p.1 - p.2)) := by rw [add_sub_cancel]
      _ = (u τ ^ p.2 * c₁ p.2) * (u τ ^ (p.1 - p.2) * c₂ (p.1 - p.2)) := by
            rw [zpow_add₀ hu_ne]; ring
  refine HasSum.prod_fiberwise hreind fun n ↦ ?_
  rw [Finset.mul_sum]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk1 | hk2
  · rw [hc₁ k hk1, zero_mul, mul_zero]
  · rw [hc₂ (n - k) (by omega), mul_zero, mul_zero]

/-- Multiplying a formal power series `w` on `Metric.eball 0 R` by `u ^ k` (`k : ℤ`) produces a
convergent Laurent series on `Metric.eball 0 R \ {0}` with shifted coefficients
`n ↦ if k ≤ n then p.coeff (n - k).toNat else 0`. -/
theorem hasLaurentSeriesOnAnnulus_zpow_mul_of_hasFPowerSeriesOnBall
    {w : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w p 0 R) (k : ℤ) :
    TauCeti.HasLaurentSeriesOnAnnulus (fun u ↦ u ^ k * w u)
      (fun n ↦ if k ≤ n then p.coeff (n - k).toNat else 0) 0 0 R := by
  have hlaurent := hw.hasLaurentSeriesOnAnnulus
  refine ⟨le_rfl, hlaurent.r_lt, fun {u} hu ↦ ?_⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ hu.2 (by simp [h0])
  have hmul : HasSum
      (fun m : ℤ ↦ u ^ k * ((u - 0) ^ m • if 0 ≤ m then p.coeff m.toNat else 0)) (u ^ k * w u) :=
    (hlaurent.hasSum hu).mul_left (u ^ k)
  refine ((Equiv.addRight (-k)).hasSum_iff.mpr hmul).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def, Equiv.coe_addRight]
  simp only [sub_zero, smul_eq_mul, ← sub_eq_add_neg, sub_nonneg]
  rw [← mul_assoc, ← zpow_add₀ hu_ne, add_sub_cancel]

/-- Multiplying a power-series-analytic function `w` on `Metric.eball 0 R` by `u τ ^ k` (`k : ℤ`)
produces a convergent half-integer Puiseux series on `S`. -/
theorem hasHalfPuiseuxOn_zpow_mul_of_hasFPowerSeriesOnBall
    {w : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w p 0 R) (k : ℤ) {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hu : ∀ τ ∈ S, u τ ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧ u τ ^ 2 = τ - τ₀) :
    HasHalfPuiseuxOn (fun τ ↦ u τ ^ k * w (u τ))
      (fun n ↦ if k ≤ n then p.coeff (n - k).toNat else 0) τ₀ u S :=
  hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus
    (hasLaurentSeriesOnAnnulus_zpow_mul_of_hasFPowerSeriesOnBall hw k) hu

/-- Term-by-term differentiation of a convergent half-integer Puiseux series induced by a Laurent
series `g` on `Metric.eball 0 R \ {0}` along a square-root branch `u` on `S`:
1. `τ ↦ g (u τ)` has complex derivative `(2 * u τ)⁻¹ * deriv g (u τ)` within `S` at every `τ ∈ S`;
2. `τ ↦ (2 * u τ)⁻¹ * deriv g (u τ)` admits the shifted half-integer Puiseux expansion with
   coefficients `n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)`. -/
theorem hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus {g : ℂ → ℂ} {c : ℤ → ℂ} {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hu : ∀ τ ∈ S, u τ ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      u τ ^ 2 = τ - τ₀ ∧ HasDerivWithinAt u (2 * u τ)⁻¹ S τ) :
    (∀ τ ∈ S, HasDerivWithinAt (fun τ ↦ g (u τ)) ((2 * u τ)⁻¹ * _root_.deriv g (u τ)) S τ) ∧
      HasHalfPuiseuxOn (fun τ ↦ (2 * u τ)⁻¹ * _root_.deriv g (u τ))
        (fun n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) τ₀ u S := by
  have hopen : IsOpen (Metric.eball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) 0) :=
    Metric.isOpen_eball.sdiff Metric.isClosed_closedBall
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨hu_mem, _, hu_deriv⟩ := hu τ hτ
    have hu_ann : u τ ∈ Metric.eball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) 0 := by
      simpa only [Metric.closedBall_zero] using hu_mem
    have hg_at : HasDerivAt g (_root_.deriv g (u τ)) (u τ) :=
      ((hg.differentiableOn (u τ) hu_ann).differentiableAt (hopen.mem_nhds hu_ann)).hasDerivAt
    exact (hg_at.comp_hasDerivWithinAt τ hu_deriv).congr_deriv (mul_comm _ _)
  · obtain ⟨hu_mem, hu_sq, _⟩ := hu τ hτ; have hu_ne : u τ ≠ 0 := hu_mem.2
    have hu_ann : u τ ∈ Metric.eball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) 0 := by
      simpa only [Metric.closedBall_zero] using hu_mem
    refine ⟨hu_ne, hu_sq, ?_⟩
    have hderiv_sum : HasSum
        (fun m : ℤ ↦ (2 * u τ)⁻¹ * (((m : ℂ) * (u τ - 0) ^ (m - 1)) • c m))
        ((2 * u τ)⁻¹ * _root_.deriv g (u τ)) := (hg.hasSum_deriv hu_ann).mul_left (2 * u τ)⁻¹
    refine ((Equiv.addRight (2 : ℤ)).hasSum_iff.mpr hderiv_sum).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def, Equiv.coe_addRight]
    simp only [sub_zero, smul_eq_mul, show n + 2 - 1 = n + 1 by ring]
    calc u τ ^ n * (((n + 2 : ℤ) : ℂ) / 2 * c (n + 2))
        = (u τ ^ (-1 : ℤ) * u τ ^ (n + 1)) * (((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) := by
            rw [← zpow_add₀ hu_ne, show (-1 : ℤ) + (n + 1) = n by ring]
      _ = (2 * u τ)⁻¹ * (((n + 2 : ℤ) : ℂ) * u τ ^ (n + 1) * c (n + 2)) := by
            rw [zpow_neg_one, mul_inv]; ring

/-- Euler operator `(τ - τ₀) * d/dτ` on a convergent half-integer Puiseux series:
`τ ↦ (τ - τ₀) * ((2 * u τ)⁻¹ * deriv g (u τ))` admits the unshifted half-integer Puiseux
expansion with coefficients `n ↦ (n : ℂ) / 2 * c n`. -/
theorem hasHalfPuiseuxOn_sub_mul_deriv_of_hasLaurentSeriesOnAnnulus
    {g : ℂ → ℂ} {c : ℤ → ℂ} {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) {τ₀ : ℂ} {u : ℂ → ℂ} {S : Set ℂ}
    (hu : ∀ τ ∈ S, u τ ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      u τ ^ 2 = τ - τ₀ ∧ HasDerivWithinAt u (2 * u τ)⁻¹ S τ) :
    HasHalfPuiseuxOn (fun τ ↦ (τ - τ₀) * ((2 * u τ)⁻¹ * _root_.deriv g (u τ)))
      (fun n ↦ (n : ℂ) / 2 * c n) τ₀ u S := by
  have hderiv := (hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus hg hu).2
  intro τ hτ; obtain ⟨hu_ne, hu_sq, hsum⟩ := hderiv τ hτ
  refine ⟨hu_ne, hu_sq, ?_⟩
  refine ((Equiv.addRight (-2 : ℤ)).hasSum_iff.mpr (hsum.mul_left (τ - τ₀))).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def, Equiv.coe_addRight]; rw [show n + -2 + 2 = n by ring]
  calc u τ ^ n * ((n : ℂ) / 2 * c n)
      = (u τ ^ (2 : ℤ) * u τ ^ (n + -2)) * ((n : ℂ) / 2 * c n) := by
          rw [← zpow_add₀ hu_ne, show (2 : ℤ) + (n + -2) = n by ring]
    _ = (τ - τ₀) * (u τ ^ (n + -2) * ((n : ℂ) / 2 * c n)) := by rw [← hu_sq, zpow_two]; ring

/-! #### Concrete Square-Root Branch Derivative Helpers -/

/-- Transfers a real-variable `HasDerivWithinAt` along `Complex.ofReal : ℝ → ℂ` to a
complex-variable `HasDerivWithinAt` on the embedded set `Complex.ofReal '' I`. -/
private lemma hasDerivWithinAt_ofReal_image {g : ℝ → ℂ} {g' : ℂ} {I : Set ℝ} {x : ℝ}
    (hx : x ∈ I) (hg : HasDerivWithinAt g g' I x) {u : ℂ → ℂ} (hu : ∀ y ∈ I, u y = g y) :
    HasDerivWithinAt u g' (Complex.ofReal '' I) x := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hg) ε hε
  refine ⟨δ, hδ, fun z hz_mem hz_dist ↦ ?_⟩
  obtain ⟨y, hyI, rfl⟩ := hz_mem
  rw [show ‖(y : ℂ) - (x : ℂ)‖ = ‖y - x‖ by rw [← Complex.ofReal_sub, Complex.norm_real],
    show u (y : ℂ) - u (x : ℂ) - ((y : ℂ) - (x : ℂ)) • g' = g y - g x - (y - x) • g' by
      rw [hu y hyI, hu x hx, ← Complex.ofReal_sub, smul_eq_mul, Complex.real_smul]]
  exact hball hyI (Complex.isometry_ofReal.dist_eq y x ▸ hz_dist)

private lemma ofReal_sqrt_mem_eball {d r : ℝ} {R : ℝ≥0∞} (hd : 0 < d) (hdr : d < r ^ 2)
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R) :
    (Real.sqrt d : ℂ) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsqrt_lt : Real.sqrt d < r := (Real.sqrt_lt_sqrt hd.le hdr).trans_eq (Real.sqrt_sq hr)
  refine ⟨⟨Metric.eball_subset_eball hrR ?_, by simp [hsqrt_pos.ne']⟩,
    by rw [← Complex.ofReal_pow, Real.sq_sqrt hd.le]⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (hsqrt_pos.trans hsqrt_lt)).mpr hsqrt_lt

private lemma rotatedSlit_deriv {ζ : ℂ} (hζ : ζ ≠ 0) (τ₀ : ℂ) {τ : ℂ}
    (hτ : (τ - τ₀) / ζ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ ζ * Complex.sqrt ((z - τ₀) / ζ ^ 2))
      (2 * (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)))⁻¹ τ := by
  have hd := (((hasDerivAt_id' τ).sub_const τ₀).div_const (ζ ^ 2))
  refine ((Complex.hasDerivAt_sqrt hτ).comp τ hd).const_mul ζ |>.congr_deriv ?_
  rw [Complex.sqrt, show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]; field_simp [hζ]

private lemma rotatedSlit_spec {ζ : ℂ} (hζ : ‖ζ‖ = 1) (τ₀ : ℂ) (R : ℝ≥0∞) {τ : ℂ}
    (hτ : τ ∈ Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane}) :
    ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ ζ * Complex.sqrt ((z - τ₀) / ζ ^ 2))
        (2 * (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)))⁻¹
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane}) τ := by
  have hζ_ne : ζ ≠ 0 := by intro h0; simp [h0] at hζ
  have hsq : (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)) ^ 2 = τ - τ₀ := by
    rw [mul_pow, Complex.sq_sqrt, mul_div_cancel₀ _ (pow_ne_zero 2 hζ_ne)]
  have hsq_lt : ‖ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)‖ₑ ^ 2 < R ^ 2 := by
    rw [← eNorm_pow, hsq, ← eDist_eq_eNorm_sub]; exact Metric.mem_eball.mp hτ.1
  have heball : ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right]
    by_contra! hle; exact not_lt_of_ge (pow_le_pow_left' hle 2) hsq_lt
  have hne : ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2) ≠ 0 := by
    have hre : 0 < (Complex.sqrt ((τ - τ₀) / ζ ^ 2)).re := (Complex.sqrt_re_pos_iff _).mpr hτ.2
    intro h0; rcases mul_eq_zero.mp h0 with rfl | h0
    · exact hζ_ne rfl
    · simp [h0] at hre
  exact ⟨⟨heball, hne⟩, hsq, (rotatedSlit_deriv hζ_ne τ₀ hτ.2).hasDerivWithinAt⟩

private lemma rotatedSlit_spec_ball {ζ : ℂ} (hζ : ‖ζ‖ = 1) (τ₀ : ℂ) {r : ℝ} (hr : 0 ≤ r)
    {R : ℝ≥0∞} (hrR : ENNReal.ofReal r ≤ R) {τ : ℂ}
    (hτ : τ ∈ Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane}) :
    ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ ζ * Complex.sqrt ((z - τ₀) / ζ ^ 2))
        (2 * (ζ * Complex.sqrt ((τ - τ₀) / ζ ^ 2)))⁻¹
        (Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane}) τ := by
  have hsub : Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane} ⊆
      Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | (z - τ₀) / ζ ^ 2 ∈ Complex.slitPlane} := by
    refine Set.inter_subset_inter_left _ fun z hz ↦
      Metric.eball_subset_eball (pow_le_pow_left' hrR 2) ?_
    rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_pow hr]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt (Metric.mem_ball.mp hz))).mpr
      (Metric.mem_ball.mp hz)
  have hspec := rotatedSlit_spec hζ τ₀ R (hsub hτ)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.mono hsub⟩

/-- Complex derivative within the real right interval `Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)`
of the principal real square-root branch `τ ↦ (Real.sqrt (τ.re - τ₀) : ℂ)`. -/
theorem hasDerivWithinAt_ofReal_sqrt_sub (τ₀ r : ℝ)
    {τ : ℂ} (hτ : τ ∈ Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) :
    HasDerivWithinAt (fun z : ℂ ↦ (Real.sqrt (z.re - τ₀) : ℂ))
      (2 * (Real.sqrt (τ.re - τ₀) : ℂ))⁻¹ (Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  have hreal : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y - τ₀)) (2 * Real.sqrt (t - τ₀))⁻¹ t :=
    (((hasDerivAt_id' t).sub_const τ₀).sqrt (sub_pos.mpr ht.1).ne').congr_deriv (by simp)
  have hcplx : HasDerivWithinAt (fun y : ℝ ↦ (Real.sqrt (y - τ₀) : ℂ))
      (2 * (Real.sqrt ((t : ℂ).re - τ₀) : ℂ))⁻¹ (Set.Ioo τ₀ (τ₀ + r ^ 2)) t := by
    convert hreal.ofReal_comp.hasDerivWithinAt using 1
    simp only [Complex.ofReal_re, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact hasDerivWithinAt_ofReal_image ht hcplx fun y _ ↦ by simp only [Complex.ofReal_re]

/-- Full branch specification for `τ ↦ (Real.sqrt (τ.re - τ₀) : ℂ)` on the embedded real right
interval `Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)` when `0 ≤ r` and `ENNReal.ofReal r ≤ R`. -/
theorem ofReal_sqrt_sub_spec {τ₀ r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R)
    {τ : ℂ} (hτ : τ ∈ Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) :
    (Real.sqrt (τ.re - τ₀) : ℂ) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (Real.sqrt (τ.re - τ₀) : ℂ) ^ 2 = τ - (τ₀ : ℂ) ∧
      HasDerivWithinAt (fun z : ℂ ↦ (Real.sqrt (z.re - τ₀) : ℂ))
        (2 * (Real.sqrt (τ.re - τ₀) : ℂ))⁻¹ (Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  have hbase := ofReal_sqrt_mem_eball (sub_pos.mpr ht.1) (sub_lt_iff_lt_add'.mpr ht.2) hr hrR
  exact ⟨by simpa using hbase.1, by simpa [Complex.ofReal_sub] using hbase.2,
    hasDerivWithinAt_ofReal_sqrt_sub τ₀ r ⟨t, ht, rfl⟩⟩

/-- Convergent half-integer Puiseux series on a real right interval `(τ₀, τ₀ + r ^ 2)` along
`u τ = (Real.sqrt (τ.re - τ₀) : ℂ)` induced by a Laurent series on `Metric.eball 0 R \ {0}`. -/
theorem hasHalfPuiseuxOn_ofReal_right {g : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ r : ℝ} {R : ℝ≥0∞}
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R) (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    HasHalfPuiseuxOn (fun τ ↦ g (Real.sqrt (τ.re - τ₀) : ℂ)) c (τ₀ : ℂ)
      (fun τ ↦ (Real.sqrt (τ.re - τ₀) : ℂ)) (Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) :=
  hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    ⟨(ofReal_sqrt_sub_spec hr hrR hτ).1, (ofReal_sqrt_sub_spec hr hrR hτ).2.1⟩

/-- Term-by-term differentiation of a half-integer Puiseux series on a real right interval
`(τ₀, τ₀ + r ^ 2)` along `u τ = (Real.sqrt (τ.re - τ₀) : ℂ)`. -/
theorem hasHalfPuiseuxOn_deriv_ofReal_right {g : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ r : ℝ} {R : ℝ≥0∞}
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R) (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    (∀ τ ∈ Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2),
      HasDerivWithinAt (fun z : ℂ ↦ g (Real.sqrt (z.re - τ₀) : ℂ))
        ((2 * (Real.sqrt (τ.re - τ₀) : ℂ))⁻¹ * _root_.deriv g (Real.sqrt (τ.re - τ₀) : ℂ))
        (Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) τ) ∧
      HasHalfPuiseuxOn
        (fun τ ↦ (2 * (Real.sqrt (τ.re - τ₀) : ℂ))⁻¹ * _root_.deriv g (Real.sqrt (τ.re - τ₀) : ℂ))
        (fun n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) (τ₀ : ℂ)
        (fun τ ↦ (Real.sqrt (τ.re - τ₀) : ℂ)) (Complex.ofReal '' Set.Ioo τ₀ (τ₀ + r ^ 2)) :=
  hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    ofReal_sqrt_sub_spec hr hrR hτ

/-- Complex derivative within the real left interval `Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀`
of the imaginary square-root branch `τ ↦ Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)`. -/
theorem hasDerivWithinAt_I_mul_ofReal_sqrt_sub (τ₀ r : ℝ)
    {τ : ℂ} (hτ : τ ∈ Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) :
    HasDerivWithinAt (fun z : ℂ ↦ Complex.I * (Real.sqrt (τ₀ - z.re) : ℂ))
      (2 * (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))⁻¹
      (Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  have hreal : HasDerivAt (fun y : ℝ ↦ Real.sqrt (τ₀ - y))
      ((2 * Real.sqrt (τ₀ - t))⁻¹ * (-1)) t :=
    (((hasDerivAt_id' t).const_sub τ₀).sqrt (sub_pos.mpr ht.2).ne').congr_deriv (by simp [neg_div])
  have hcplx : HasDerivWithinAt (fun y : ℝ ↦ Complex.I * (Real.sqrt (τ₀ - y) : ℂ))
      (2 * (Complex.I * (Real.sqrt (τ₀ - (t : ℂ).re) : ℂ)))⁻¹ (Set.Ioo (τ₀ - r ^ 2) τ₀) t := by
    convert (hreal.ofReal_comp.const_mul Complex.I).hasDerivWithinAt using 1
    simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.ofReal_one, mul_inv, Complex.inv_I]; ring
  exact hasDerivWithinAt_ofReal_image ht hcplx fun y _ ↦ by simp only [Complex.ofReal_re]

/-- Full branch specification for `τ ↦ Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)` on the embedded
real left interval `Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀` when `0 ≤ r` and
`ENNReal.ofReal r ≤ R`. -/
theorem I_mul_ofReal_sqrt_sub_spec {τ₀ r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R)
    {τ : ℂ} (hτ : τ ∈ Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) :
    Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)) ^ 2 = τ - (τ₀ : ℂ) ∧
      HasDerivWithinAt (fun z : ℂ ↦ Complex.I * (Real.sqrt (τ₀ - z.re) : ℂ))
        (2 * (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))⁻¹
        (Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  obtain ⟨⟨hmem, hne⟩, hsq⟩ :=
    ofReal_sqrt_mem_eball (sub_pos.mpr ht.2) (sub_lt_comm.mp ht.1) hr hrR
  refine ⟨⟨?_, by simpa [Complex.I_ne_zero] using hne⟩, ?_,
    hasDerivWithinAt_I_mul_ofReal_sqrt_sub τ₀ r ⟨t, ht, rfl⟩⟩
  · rw [Metric.mem_eball, edist_zero_right, eNorm_mul, ← ofReal_norm, Complex.norm_I,
      ENNReal.ofReal_one, one_mul, Complex.ofReal_re, ← edist_zero_right, ← Metric.mem_eball]
    exact hmem
  · simp only [Complex.ofReal_re, mul_pow, Complex.I_sq, hsq, neg_one_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_sub, neg_sub]

/-- Convergent half-integer Puiseux series on a real left interval `(τ₀ - r ^ 2, τ₀)` along
`u τ = Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)` induced by a Laurent series on
`Metric.eball 0 R \ {0}`. -/
theorem hasHalfPuiseuxOn_ofReal_left {g : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ r : ℝ} {R : ℝ≥0∞}
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R) (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    HasHalfPuiseuxOn (fun τ ↦ g (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ))) c (τ₀ : ℂ)
      (fun τ ↦ Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ))
      (Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) :=
  hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    ⟨(I_mul_ofReal_sqrt_sub_spec hr hrR hτ).1, (I_mul_ofReal_sqrt_sub_spec hr hrR hτ).2.1⟩

/-- Term-by-term differentiation of a half-integer Puiseux series on a real left interval
`(τ₀ - r ^ 2, τ₀)` along `u τ = Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)`. -/
theorem hasHalfPuiseuxOn_deriv_ofReal_left {g : ℂ → ℂ} {c : ℤ → ℂ} {τ₀ r : ℝ} {R : ℝ≥0∞}
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r ≤ R) (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    (∀ τ ∈ Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀,
      HasDerivWithinAt (fun z : ℂ ↦ g (Complex.I * (Real.sqrt (τ₀ - z.re) : ℂ)))
        ((2 * (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))⁻¹ *
          _root_.deriv g (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))
        (Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) τ) ∧
      HasHalfPuiseuxOn
        (fun τ ↦ (2 * (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))⁻¹ *
          _root_.deriv g (Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ)))
        (fun n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) (τ₀ : ℂ)
        (fun τ ↦ Complex.I * (Real.sqrt (τ₀ - τ.re) : ℂ))
        (Complex.ofReal '' Set.Ioo (τ₀ - r ^ 2) τ₀) :=
  hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    I_mul_ofReal_sqrt_sub_spec hr hrR hτ

/-- Complex derivative of `z ↦ Complex.sqrt (z - τ₀)` at any `τ` with
`τ - τ₀ ∈ Complex.slitPlane`. -/
theorem hasDerivAt_sqrt_sub (τ₀ : ℂ) {τ : ℂ} (hτ : τ - τ₀ ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ Complex.sqrt (z - τ₀)) (2 * Complex.sqrt (τ - τ₀))⁻¹ τ := by
  simpa using rotatedSlit_deriv (ζ := 1) one_ne_zero τ₀ (by simpa using hτ)

/-- Complex derivative within `S` of `z ↦ Complex.sqrt (z - τ₀)` at any `τ` with
`τ - τ₀ ∈ Complex.slitPlane`. -/
theorem hasDerivWithinAt_sqrt_sub (τ₀ : ℂ) (S : Set ℂ) {τ : ℂ} (hτ : τ - τ₀ ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun z : ℂ ↦ Complex.sqrt (z - τ₀)) (2 * Complex.sqrt (τ - τ₀))⁻¹ S τ :=
  (hasDerivAt_sqrt_sub τ₀ hτ).hasDerivWithinAt

/-- Full branch specification for `z ↦ Complex.sqrt (z - τ₀)` on the principal complex slit disk
`Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}`. -/
theorem sqrt_sub_spec_of_mem_eball (τ₀ : ℂ) (R : ℝ≥0∞) {τ : ℂ}
    (hτ : τ ∈ Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) :
    Complex.sqrt (τ - τ₀) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      Complex.sqrt (τ - τ₀) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ Complex.sqrt (z - τ₀)) (2 * Complex.sqrt (τ - τ₀))⁻¹
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) τ := by
  simpa using rotatedSlit_spec (ζ := 1) norm_one τ₀ R (by simpa using hτ)

/-- Full branch specification for `z ↦ Complex.sqrt (z - τ₀)` on the principal complex slit disk
`Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}` when `0 ≤ r` and
`ENNReal.ofReal r ≤ R`. -/
theorem sqrt_sub_spec_of_mem_ball (τ₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) {R : ℝ≥0∞}
    (hrR : ENNReal.ofReal r ≤ R) {τ : ℂ}
    (hτ : τ ∈ Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) :
    Complex.sqrt (τ - τ₀) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      Complex.sqrt (τ - τ₀) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ Complex.sqrt (z - τ₀)) (2 * Complex.sqrt (τ - τ₀))⁻¹
        (Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) τ := by
  simpa using rotatedSlit_spec_ball (ζ := 1) norm_one τ₀ hr hrR (by simpa using hτ)

/-- Convergent half-integer Puiseux series on the principal complex slit disk
`Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}` along
`u τ = Complex.sqrt (τ - τ₀)`. -/
theorem hasHalfPuiseuxOn_slitDisk {g : ℂ → ℂ} {c : ℤ → ℂ} (τ₀ : ℂ) {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    HasHalfPuiseuxOn (fun τ ↦ g (Complex.sqrt (τ - τ₀))) c τ₀ (fun τ ↦ Complex.sqrt (τ - τ₀))
      (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) :=
  hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    ⟨(sqrt_sub_spec_of_mem_eball τ₀ R hτ).1, (sqrt_sub_spec_of_mem_eball τ₀ R hτ).2.1⟩

/-- Term-by-term differentiation of a half-integer Puiseux series on the principal complex slit
disk `Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}`. -/
theorem hasHalfPuiseuxOn_deriv_slitDisk {g : ℂ → ℂ} {c : ℤ → ℂ} (τ₀ : ℂ) {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    (∀ τ ∈ Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane},
      HasDerivWithinAt (fun z : ℂ ↦ g (Complex.sqrt (z - τ₀)))
        ((2 * Complex.sqrt (τ - τ₀))⁻¹ * _root_.deriv g (Complex.sqrt (τ - τ₀)))
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) τ) ∧
      HasHalfPuiseuxOn
        (fun τ ↦ (2 * Complex.sqrt (τ - τ₀))⁻¹ * _root_.deriv g (Complex.sqrt (τ - τ₀)))
        (fun n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) τ₀ (fun τ ↦ Complex.sqrt (τ - τ₀))
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | z - τ₀ ∈ Complex.slitPlane}) :=
  hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    sqrt_sub_spec_of_mem_eball τ₀ R hτ

/-- Complex derivative of `z ↦ Complex.I * Complex.sqrt (τ₀ - z)` at any `τ` with
`τ₀ - τ ∈ Complex.slitPlane`. -/
theorem hasDerivAt_I_mul_sqrt_sub (τ₀ : ℂ) {τ : ℂ} (hτ : τ₀ - τ ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ Complex.I * Complex.sqrt (τ₀ - z))
      (2 * (Complex.I * Complex.sqrt (τ₀ - τ)))⁻¹ τ := by
  simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using
    rotatedSlit_deriv (τ := τ) Complex.I_ne_zero τ₀
      (by simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using hτ)

/-- Complex derivative within `S` of `z ↦ Complex.I * Complex.sqrt (τ₀ - z)` at any `τ` with
`τ₀ - τ ∈ Complex.slitPlane`. -/
theorem hasDerivWithinAt_I_mul_sqrt_sub (τ₀ : ℂ) (S : Set ℂ) {τ : ℂ}
    (hτ : τ₀ - τ ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun z : ℂ ↦ Complex.I * Complex.sqrt (τ₀ - z))
      (2 * (Complex.I * Complex.sqrt (τ₀ - τ)))⁻¹ S τ :=
  (hasDerivAt_I_mul_sqrt_sub τ₀ hτ).hasDerivWithinAt

/-- Full branch specification for `z ↦ Complex.I * Complex.sqrt (τ₀ - z)` on the opposite
complex slit disk `Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}` slit along
`[τ₀, +∞)`. -/
theorem I_mul_sqrt_sub_spec_of_mem_eball (τ₀ : ℂ) (R : ℝ≥0∞) {τ : ℂ}
    (hτ : τ ∈ Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) :
    Complex.I * Complex.sqrt (τ₀ - τ) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (Complex.I * Complex.sqrt (τ₀ - τ)) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ Complex.I * Complex.sqrt (τ₀ - z))
        (2 * (Complex.I * Complex.sqrt (τ₀ - τ)))⁻¹
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) τ := by
  simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using
    rotatedSlit_spec (τ := τ) Complex.norm_I τ₀ R
      (by simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using hτ)

/-- Full branch specification for `z ↦ Complex.I * Complex.sqrt (τ₀ - z)` on the opposite
complex slit disk `Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}` when `0 ≤ r`
and `ENNReal.ofReal r ≤ R`. -/
theorem I_mul_sqrt_sub_spec_of_mem_ball (τ₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) {R : ℝ≥0∞}
    (hrR : ENNReal.ofReal r ≤ R) {τ : ℂ}
    (hτ : τ ∈ Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) :
    Complex.I * Complex.sqrt (τ₀ - τ) ∈ Metric.eball (0 : ℂ) R \ ({0} : Set ℂ) ∧
      (Complex.I * Complex.sqrt (τ₀ - τ)) ^ 2 = τ - τ₀ ∧
      HasDerivWithinAt (fun z : ℂ ↦ Complex.I * Complex.sqrt (τ₀ - z))
        (2 * (Complex.I * Complex.sqrt (τ₀ - τ)))⁻¹
        (Metric.ball τ₀ (r ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) τ := by
  simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using
    rotatedSlit_spec_ball (τ := τ) Complex.norm_I τ₀ hr hrR
      (by simpa only [Complex.I_sq, div_neg, div_one, neg_sub] using hτ)

/-- Convergent half-integer Puiseux series on the opposite complex slit disk
`Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}` along
`u τ = Complex.I * Complex.sqrt (τ₀ - τ)`. -/
theorem hasHalfPuiseuxOn_negSlitDisk {g : ℂ → ℂ} {c : ℤ → ℂ} (τ₀ : ℂ) {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    HasHalfPuiseuxOn (fun τ ↦ g (Complex.I * Complex.sqrt (τ₀ - τ))) c τ₀
      (fun τ ↦ Complex.I * Complex.sqrt (τ₀ - τ))
      (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) :=
  hasHalfPuiseuxOn_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    ⟨(I_mul_sqrt_sub_spec_of_mem_eball τ₀ R hτ).1,
      (I_mul_sqrt_sub_spec_of_mem_eball τ₀ R hτ).2.1⟩

/-- Term-by-term differentiation of a half-integer Puiseux series on the opposite complex slit disk
`Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}`. -/
theorem hasHalfPuiseuxOn_deriv_negSlitDisk {g : ℂ → ℂ} {c : ℤ → ℂ} (τ₀ : ℂ) {R : ℝ≥0∞}
    (hg : TauCeti.HasLaurentSeriesOnAnnulus g c 0 0 R) :
    (∀ τ ∈ Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane},
      HasDerivWithinAt (fun z : ℂ ↦ g (Complex.I * Complex.sqrt (τ₀ - z)))
        ((2 * (Complex.I * Complex.sqrt (τ₀ - τ)))⁻¹ *
          _root_.deriv g (Complex.I * Complex.sqrt (τ₀ - τ)))
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) τ) ∧
      HasHalfPuiseuxOn
        (fun τ ↦ (2 * (Complex.I * (Complex.sqrt (τ₀ - τ))))⁻¹ *
          _root_.deriv g (Complex.I * Complex.sqrt (τ₀ - τ)))
        (fun n ↦ ((n + 2 : ℤ) : ℂ) / 2 * c (n + 2)) τ₀
        (fun τ ↦ Complex.I * Complex.sqrt (τ₀ - τ))
        (Metric.eball τ₀ (R ^ 2) ∩ {z : ℂ | τ₀ - z ∈ Complex.slitPlane}) :=
  hasHalfPuiseuxOn_deriv_of_hasLaurentSeriesOnAnnulus hg fun _ hτ ↦
    I_mul_sqrt_sub_spec_of_mem_eball τ₀ R hτ

end HalfPuiseux

end PaperLib.ODE
