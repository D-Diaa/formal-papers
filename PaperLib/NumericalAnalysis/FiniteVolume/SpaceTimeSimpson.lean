module

public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Data.ZMod.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unsplit 2D Periodic Cartesian Conservation and Space-Time Simpson Flux Quadrature

Unsplit two-dimensional periodic Cartesian finite-volume cell-average updates and nine-point
tensor-product space-time Simpson interface flux quadrature on real modules and scalar functions
(cf. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002; Toro,
*Riemann Solvers and Numerical Methods for Fluid Dynamics*, 3rd ed., Springer, 2009; Davis and
Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984):

1. **Vector-valued 1D and 9-point space-time Simpson flux averages**:
   `simpsonEdgeFlux1D`, `spaceTimeSimpsonFlux`, and `spaceTimeSimpsonAvg` over an arbitrary real
   module `E`, with constant-value preservation, symmetry, and linearity.
2. **Unsplit 2D periodic Cartesian cell-average update on `ZMod Nx → ZMod Ny → E`**:
   `conservativeCellAvgStep`, zero-time-step and constant / shift-invariant flux preservation
   (`conservativeCellAvgStep_const`, `conservativeCellAvgStep_of_shift_eq`), exact discrete global
   periodic conservation (`sum_conservativeCellAvgStep`), and a non-trivial 2D periodic flux
   redistribution witness (`conservativeCellAvgStep_nontrivial_witness`).
3. **Bridge to `Quadrature.simpsonAvg` and sharp fourth-order space-time accuracy**:
   tensor-product factorization and space-time symmetry (`simpsonEdgeFlux1D_eq_simpsonAvg`,
   `spaceTimeSimpsonFlux_eq_simpsonAvg`, `spaceTimeSimpsonAvg_eq_simpsonAvg`,
   `spaceTimeSimpsonAvg_comm_simpsonAvg`), the fourth-order error bound
   $(dt^4 / 2880) M_t + (h^4 / 2880) M_s$ (`abs_spaceTimeSimpson_sub_doubleIntegral_le`), bi-cubic
   polynomial exactness (`spaceTimeSimpsonAvg_bicubic_eq_doubleIntegral`), and the quartic
   sharpness witness $t^4 + s^4$ (`abs_spaceTimeSimpson_sub_doubleIntegral_pow_four_eq`).

## Main declarations

- **Simpson flux operators**: `NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonAvg`.
- **2D periodic conservative cell-average update**:
  `NumericalAnalysis.FiniteVolume.conservativeCellAvgStep`,
  `NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_zero_dt`,
  `NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_const`,
  `NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_of_shift_eq`,
  `NumericalAnalysis.FiniteVolume.sum_conservativeCellAvgStep`,
  `NumericalAnalysis.FiniteVolume.conservativeCellAvgStep_nontrivial_witness`.
- **Quadrature bridge, $O(dt^4 + h^4)$ error bound, exactness & sharpness**:
  `NumericalAnalysis.FiniteVolume.simpsonEdgeFlux1D_eq_simpsonAvg`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonFlux_eq_simpsonAvg`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonAvg_eq_simpsonAvg`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonAvg_comm_simpsonAvg`,
  `NumericalAnalysis.FiniteVolume.abs_spaceTimeSimpson_sub_doubleIntegral_le`,
  `NumericalAnalysis.FiniteVolume.spaceTimeSimpsonAvg_bicubic_eq_doubleIntegral`,
  `NumericalAnalysis.FiniteVolume.abs_spaceTimeSimpson_sub_doubleIntegral_pow_four_eq`.
-/

public section
noncomputable section

namespace NumericalAnalysis.FiniteVolume

open MeasureTheory Set

/-! ### 1. Vector-Valued 1D and 9-Point Space-Time Simpson Flux Averages -/

section SimpsonFluxDefs

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- 1D spatial Simpson edge flux $\frac{1}{6} v_0 + \frac{4}{6} v_{\mathrm{mid}} + \frac{1}{6} v_1$
on an arbitrary real module `E`. -/
def simpsonEdgeFlux1D (v₀ vMid v₁ : E) : E :=
  (1 / 6 : ℝ) • v₀ + (4 / 6 : ℝ) • vMid + (1 / 6 : ℝ) • v₁

/-- Definitional equation for `simpsonEdgeFlux1D`. -/
theorem simpsonEdgeFlux1D_def (v₀ vMid v₁ : E) :
    simpsonEdgeFlux1D v₀ vMid v₁ =
      (1 / 6 : ℝ) • v₀ + (4 / 6 : ℝ) • vMid + (1 / 6 : ℝ) • v₁ := by rfl

@[simp, grind =]
theorem simpsonEdgeFlux1D_self (v : E) : simpsonEdgeFlux1D v v v = v := by
  rw [simpsonEdgeFlux1D_def, ← add_smul, ← add_smul]; norm_num

/-- Endpoint symmetry of `simpsonEdgeFlux1D`. -/
theorem simpsonEdgeFlux1D_comm (v₀ vMid v₁ : E) :
    simpsonEdgeFlux1D v₁ vMid v₀ = simpsonEdgeFlux1D v₀ vMid v₁ := by
  simp only [simpsonEdgeFlux1D_def]; abel

/-- Additivity of `simpsonEdgeFlux1D`. -/
theorem simpsonEdgeFlux1D_add (u₀ uMid u₁ v₀ vMid v₁ : E) :
    simpsonEdgeFlux1D (u₀ + v₀) (uMid + vMid) (u₁ + v₁) =
      simpsonEdgeFlux1D u₀ uMid u₁ + simpsonEdgeFlux1D v₀ vMid v₁ := by
  simp only [simpsonEdgeFlux1D_def, smul_add]; abel

/-- Scalar homogeneity of `simpsonEdgeFlux1D`. -/
theorem simpsonEdgeFlux1D_smul (c : ℝ) (v₀ vMid v₁ : E) :
    simpsonEdgeFlux1D (c • v₀) (c • vMid) (c • v₁) = c • simpsonEdgeFlux1D v₀ vMid v₁ := by
  simp only [simpsonEdgeFlux1D_def, smul_add, smul_smul, mul_comm c]

/-- Temporal Simpson flux rule $\frac{1}{6} f^0 + \frac{4}{6} f^{1/2} + \frac{1}{6} f^1$
combining interface fluxes at $t_0$, $t_0 + \Delta t / 2$, and $t_0 + \Delta t$. -/
def spaceTimeSimpsonFlux (f0 fHalf f1 : E) : E :=
  (1 / 6 : ℝ) • f0 + (4 / 6 : ℝ) • fHalf + (1 / 6 : ℝ) • f1

/-- Definitional equation for `spaceTimeSimpsonFlux`. -/
theorem spaceTimeSimpsonFlux_def (f0 fHalf f1 : E) :
    spaceTimeSimpsonFlux f0 fHalf f1 =
      (1 / 6 : ℝ) • f0 + (4 / 6 : ℝ) • fHalf + (1 / 6 : ℝ) • f1 := by rfl

/-- `spaceTimeSimpsonFlux` has the same algebraic weights as `simpsonEdgeFlux1D`. -/
theorem spaceTimeSimpsonFlux_eq_simpsonEdgeFlux1D (f0 fHalf f1 : E) :
    spaceTimeSimpsonFlux f0 fHalf f1 = simpsonEdgeFlux1D f0 fHalf f1 := by rfl

@[simp, grind =]
theorem spaceTimeSimpsonFlux_self (v : E) : spaceTimeSimpsonFlux v v v = v :=
  simpsonEdgeFlux1D_self v

/-- Additivity of `spaceTimeSimpsonFlux`. -/
theorem spaceTimeSimpsonFlux_add (a0 aHalf a1 b0 bHalf b1 : E) :
    spaceTimeSimpsonFlux (a0 + b0) (aHalf + bHalf) (a1 + b1) =
      spaceTimeSimpsonFlux a0 aHalf a1 + spaceTimeSimpsonFlux b0 bHalf b1 :=
  simpsonEdgeFlux1D_add a0 aHalf a1 b0 bHalf b1

/-- Scalar homogeneity of `spaceTimeSimpsonFlux`. -/
theorem spaceTimeSimpsonFlux_smul (c : ℝ) (f0 fHalf f1 : E) :
    spaceTimeSimpsonFlux (c • f0) (c • fHalf) (c • f1) = c • spaceTimeSimpsonFlux f0 fHalf f1 :=
  simpsonEdgeFlux1D_smul c f0 fHalf f1

/-- Full 9-point 2D space-time Simpson face average of `f : ℝ → ℝ → E` over
$[t_0, t_0 + dt] \times [s_0, s_0 + h]$. -/
def spaceTimeSimpsonAvg (f : ℝ → ℝ → E) (t₀ dt s₀ h : ℝ) : E :=
  spaceTimeSimpsonFlux
    (simpsonEdgeFlux1D (f t₀ s₀) (f t₀ (s₀ + h / 2)) (f t₀ (s₀ + h)))
    (simpsonEdgeFlux1D (f (t₀ + dt / 2) s₀) (f (t₀ + dt / 2) (s₀ + h / 2))
      (f (t₀ + dt / 2) (s₀ + h)))
    (simpsonEdgeFlux1D (f (t₀ + dt) s₀) (f (t₀ + dt) (s₀ + h / 2)) (f (t₀ + dt) (s₀ + h)))

/-- Definitional equation for `spaceTimeSimpsonAvg`. -/
theorem spaceTimeSimpsonAvg_def (f : ℝ → ℝ → E) (t₀ dt s₀ h : ℝ) :
    spaceTimeSimpsonAvg f t₀ dt s₀ h =
      spaceTimeSimpsonFlux
        (simpsonEdgeFlux1D (f t₀ s₀) (f t₀ (s₀ + h / 2)) (f t₀ (s₀ + h)))
        (simpsonEdgeFlux1D (f (t₀ + dt / 2) s₀) (f (t₀ + dt / 2) (s₀ + h / 2))
          (f (t₀ + dt / 2) (s₀ + h)))
        (simpsonEdgeFlux1D (f (t₀ + dt) s₀) (f (t₀ + dt) (s₀ + h / 2))
          (f (t₀ + dt) (s₀ + h))) := by rfl

@[simp]
theorem spaceTimeSimpsonAvg_const (c : E) (t₀ dt s₀ h : ℝ) :
    spaceTimeSimpsonAvg (fun _ _ ↦ c) t₀ dt s₀ h = c := by
  rw [spaceTimeSimpsonAvg_def]
  simp only [simpsonEdgeFlux1D_self, spaceTimeSimpsonFlux_self]

end SimpsonFluxDefs

/-! ### 2. Unsplit 2D Periodic Cartesian Cell-Average Conservation -/

section ConservativeUpdate

private lemma sum_zmod_add_one_sub {G : Type*} [AddCommGroup G] {N : ℕ} [NeZero N]
    (g : ZMod N → G) : ∑ i : ZMod N, (g (i + 1) - g i) = 0 := by
  have hshift : ∑ i : ZMod N, g (i + 1) = ∑ i : ZMod N, g i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) g
  rw [Finset.sum_sub_distrib, hshift, sub_self]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unsplit conservative 2D Cartesian periodic cell-average update on `ZMod Nx → ZMod Ny → E`:
$\overline{U}^{n+1}_{i,j} = \overline{U}^n_{i,j} - \frac{\Delta t}{h_x}(F_{i+1,j} - F_{i,j})
- \frac{\Delta t}{h_y}(G_{i,j+1} - G_{i,j})$. -/
def conservativeCellAvgStep (Nx Ny : ℕ) (dt hx hy : ℝ)
    (avgU fluxX fluxY : ZMod Nx → ZMod Ny → E) (i : ZMod Nx) (j : ZMod Ny) : E :=
  avgU i j - (dt / hx) • (fluxX (i + 1) j - fluxX i j) -
    (dt / hy) • (fluxY i (j + 1) - fluxY i j)

/-- Definitional equation for `conservativeCellAvgStep`. -/
theorem conservativeCellAvgStep_def (Nx Ny : ℕ) (dt hx hy : ℝ)
    (avgU fluxX fluxY : ZMod Nx → ZMod Ny → E) (i : ZMod Nx) (j : ZMod Ny) :
    conservativeCellAvgStep Nx Ny dt hx hy avgU fluxX fluxY i j =
      avgU i j - (dt / hx) • (fluxX (i + 1) j - fluxX i j) -
        (dt / hy) • (fluxY i (j + 1) - fluxY i j) := by rfl

@[simp, grind =]
theorem conservativeCellAvgStep_zero_dt (Nx Ny : ℕ) (hx hy : ℝ)
    (avgU fluxX fluxY : ZMod Nx → ZMod Ny → E) :
    conservativeCellAvgStep Nx Ny 0 hx hy avgU fluxX fluxY = avgU := by
  ext i j; simp [conservativeCellAvgStep_def]

/-- Spatially constant fluxes leave `avgU` unchanged under `conservativeCellAvgStep`. -/
@[simp]
theorem conservativeCellAvgStep_const (Nx Ny : ℕ) (dt hx hy : ℝ)
    (avgU : ZMod Nx → ZMod Ny → E) (cX cY : E) :
    conservativeCellAvgStep Nx Ny dt hx hy avgU (fun _ _ ↦ cX) (fun _ _ ↦ cY) = avgU := by
  ext i j; simp [conservativeCellAvgStep_def]

/-- Any $x$-shift-invariant `fluxX` and $y$-shift-invariant `fluxY` leave `avgU` unchanged. -/
theorem conservativeCellAvgStep_of_shift_eq {Nx Ny : ℕ} {dt hx hy : ℝ}
    {avgU fluxX fluxY : ZMod Nx → ZMod Ny → E}
    (hX : ∀ i j, fluxX (i + 1) j = fluxX i j) (hY : ∀ i j, fluxY i (j + 1) = fluxY i j) :
    conservativeCellAvgStep Nx Ny dt hx hy avgU fluxX fluxY = avgU := by
  ext i j; rw [conservativeCellAvgStep_def, hX i j, hY i j]; simp

/-- **Exact 2D periodic conservation**: summing `conservativeCellAvgStep` over all cells
$(i, j) \in \mathrm{ZMod}\, N_x \times \mathrm{ZMod}\, N_y$ preserves the global vector sum
$\sum_i \sum_j \overline{U}_{i, j}$ for arbitrary vector-valued fluxes `fluxX`, `fluxY`. -/
theorem sum_conservativeCellAvgStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dt hx hy : ℝ)
    (avgU fluxX fluxY : ZMod Nx → ZMod Ny → E) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny,
      conservativeCellAvgStep Nx Ny dt hx hy avgU fluxX fluxY i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, avgU i j := by
  simp_rw [conservativeCellAvgStep_def, Finset.sum_sub_distrib]
  have hX : ∑ i : ZMod Nx, ∑ j : ZMod Ny, (dt / hx) • (fluxX (i + 1) j - fluxX i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.smul_sum, sum_zmod_add_one_sub (fun i ↦ fluxX i j), smul_zero]
  have hY : ∑ i : ZMod Nx, ∑ j : ZMod Ny, (dt / hy) • (fluxY i (j + 1) - fluxY i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum, sum_zmod_add_one_sub (fun j ↦ fluxY i j), smul_zero]
  rw [hX, sub_zero, hY, sub_zero]

/-- Non-trivial 2D periodic conservation witness on `ZMod 2 × ZMod 2`: a spatially varying flux
changes individual cell averages while preserving the global cell sum. -/
theorem conservativeCellAvgStep_nontrivial_witness :
    let avgU : ZMod 2 → ZMod 2 → ℝ := fun _ _ ↦ 1
    let fluxX : ZMod 2 → ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
    let fluxY : ZMod 2 → ZMod 2 → ℝ := fun _ j ↦ if j = 0 then 0 else 2
    conservativeCellAvgStep 2 2 1 1 1 avgU fluxX fluxY 0 0 ≠ avgU 0 0 ∧
      ∑ i : ZMod 2, ∑ j : ZMod 2, conservativeCellAvgStep 2 2 1 1 1 avgU fluxX fluxY i j =
        ∑ i : ZMod 2, ∑ j : ZMod 2, avgU i j := by
  refine ⟨?_, sum_conservativeCellAvgStep 2 2 1 1 1 _ _ _⟩
  rw [conservativeCellAvgStep_def]
  have hne : (0 + 1 : ZMod 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte, smul_eq_mul]; norm_num

end ConservativeUpdate

/-! ### 3. Fourth-Order Space-Time Simpson Quadrature Error Bound and Exactness -/

section SpaceTimeSimpsonQuadrature

/-- Bridge between scalar `simpsonEdgeFlux1D` and `Quadrature.simpsonAvg` on $[s_0, s_0 + h]$. -/
theorem simpsonEdgeFlux1D_eq_simpsonAvg (g : ℝ → ℝ) (s₀ h : ℝ) :
    simpsonEdgeFlux1D (g s₀) (g (s₀ + h / 2)) (g (s₀ + h)) =
      Quadrature.simpsonAvg g s₀ (s₀ + h) := by
  rw [simpsonEdgeFlux1D_def, Quadrature.simpsonAvg_def,
    show (s₀ + (s₀ + h)) / 2 = s₀ + h / 2 by ring]
  simp only [smul_eq_mul]; ring

/-- Bridge between scalar `spaceTimeSimpsonFlux` and `Quadrature.simpsonAvg` on
$[t_0, t_0 + dt]$. -/
theorem spaceTimeSimpsonFlux_eq_simpsonAvg (g : ℝ → ℝ) (t₀ dt : ℝ) :
    spaceTimeSimpsonFlux (g t₀) (g (t₀ + dt / 2)) (g (t₀ + dt)) =
      Quadrature.simpsonAvg g t₀ (t₀ + dt) :=
  simpsonEdgeFlux1D_eq_simpsonAvg g t₀ dt

/-- Tensor-product factorization of scalar `spaceTimeSimpsonAvg` as nested
`Quadrature.simpsonAvg` in time and space. -/
theorem spaceTimeSimpsonAvg_eq_simpsonAvg (f : ℝ → ℝ → ℝ) (t₀ dt s₀ h : ℝ) :
    spaceTimeSimpsonAvg f t₀ dt s₀ h =
      Quadrature.simpsonAvg (fun t ↦ Quadrature.simpsonAvg (f t) s₀ (s₀ + h))
        t₀ (t₀ + dt) := by
  rw [spaceTimeSimpsonAvg_def, simpsonEdgeFlux1D_eq_simpsonAvg, simpsonEdgeFlux1D_eq_simpsonAvg,
    simpsonEdgeFlux1D_eq_simpsonAvg]
  exact spaceTimeSimpsonFlux_eq_simpsonAvg
    (fun t ↦ Quadrature.simpsonAvg (f t) s₀ (s₀ + h)) t₀ dt

/-- Symmetry (commutativity of time and space Simpson averages) for `spaceTimeSimpsonAvg`. -/
theorem spaceTimeSimpsonAvg_comm_simpsonAvg (f : ℝ → ℝ → ℝ) (t₀ dt s₀ h : ℝ) :
    spaceTimeSimpsonAvg f t₀ dt s₀ h =
      Quadrature.simpsonAvg (fun s ↦ Quadrature.simpsonAvg (fun t ↦ f t s) t₀ (t₀ + dt))
        s₀ (s₀ + h) := by
  rw [spaceTimeSimpsonAvg_eq_simpsonAvg]; simp only [Quadrature.simpsonAvg_def]; ring

private lemma spaceTimeSimpson_error_decomp {f : ℝ → ℝ → ℝ} {t₀ dt s₀ h : ℝ}
    (hdt : 0 < dt) (hh : 0 < h)
    (hcont : ContinuousOn (Function.uncurry f) (Icc t₀ (t₀ + dt) ×ˢ Icc s₀ (s₀ + h))) :
    spaceTimeSimpsonAvg f t₀ dt s₀ h -
        (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), f t s =
      ((1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t s₀) t₀ (t₀ + dt) +
        (4 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h / 2)) t₀ (t₀ + dt) +
        (1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h)) t₀ (t₀ + dt)) +
      dt⁻¹ * ∫ t in t₀..(t₀ + dt), Quadrature.simpsonError (f t) s₀ (s₀ + h) := by
  have ht_le : t₀ ≤ t₀ + dt := by linarith
  have hs_le : s₀ ≤ s₀ + h := by linarith
  have hmid_s : (s₀ + (s₀ + h)) / 2 = s₀ + h / 2 := by ring
  have ht_int : ∀ {s : ℝ}, s ∈ Icc s₀ (s₀ + h) →
      IntervalIntegrable (fun t ↦ f t s) volume t₀ (t₀ + dt) := fun {s} hs ↦
    (uIcc_of_le ht_le ▸ hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ ht ↦ ⟨ht, hs⟩).intervalIntegrable
  have hs0 : s₀ ∈ Icc s₀ (s₀ + h) := ⟨le_rfl, hs_le⟩
  have hsh2 : s₀ + h / 2 ∈ Icc s₀ (s₀ + h) := ⟨by linarith, by linarith⟩
  have hsh : s₀ + h ∈ Icc s₀ (s₀ + h) := ⟨hs_le, le_rfl⟩
  have hS_int : IntervalIntegrable (fun t ↦ Quadrature.simpsonAvg (f t) s₀ (s₀ + h))
      volume t₀ (t₀ + dt) := by
    simp_rw [Quadrature.simpsonAvg_def, hmid_s]
    exact (((ht_int hs0).add ((ht_int hsh2).const_mul 4)).add (ht_int hsh)).const_mul (1 / 6)
  have hrect_int : IntegrableOn (Function.uncurry f)
      (uIoc t₀ (t₀ + dt) ×ˢ uIoc s₀ (s₀ + h)) := by
    refine (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le ht_le, uIoc_of_le hs_le]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have houter_int :
      IntervalIntegrable (fun t ↦ ∫ s in s₀..(s₀ + h), f t s) volume t₀ (t₀ + dt) := by
    rw [intervalIntegrable_iff, IntegrableOn]
    have h_uIoc : ∀ t : ℝ, (∫ s in s₀..(s₀ + h), f t s) = ∫ s in uIoc s₀ (s₀ + h), f t s :=
      fun t ↦ by rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hs_le hnot, one_smul]
    simp_rw [h_uIoc]
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hrect_int
    exact hrect_int.integral_prod_left
  let J : ℝ := dt⁻¹ * ∫ t in t₀..(t₀ + dt), Quadrature.simpsonAvg (f t) s₀ (s₀ + h)
  have hJ_split : J =
      (1 / 6 : ℝ) * (dt⁻¹ * ∫ t in t₀..(t₀ + dt), f t s₀) +
        (4 / 6 : ℝ) * (dt⁻¹ * ∫ t in t₀..(t₀ + dt), f t (s₀ + h / 2)) +
        (1 / 6 : ℝ) * (dt⁻¹ * ∫ t in t₀..(t₀ + dt), f t (s₀ + h)) := by
    dsimp [J]
    simp_rw [Quadrature.simpsonAvg_def, hmid_s, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add ((ht_int hs0).add ((ht_int hsh2).const_mul 4)) (ht_int hsh),
      intervalIntegral.integral_add (ht_int hs0) ((ht_int hsh2).const_mul 4),
      intervalIntegral.integral_const_mul]
    ring
  have hdiff1 : spaceTimeSimpsonAvg f t₀ dt s₀ h - J =
      (1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t s₀) t₀ (t₀ + dt) +
        (4 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h / 2)) t₀ (t₀ + dt) +
        (1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h)) t₀ (t₀ + dt) := by
    rw [spaceTimeSimpsonAvg_comm_simpsonAvg, Quadrature.simpsonAvg_def, hmid_s, hJ_split,
      Quadrature.simpsonError_def, Quadrature.simpsonError_def, Quadrature.simpsonError_def,
      show t₀ + dt - t₀ = dt by ring]
    ring
  have hdiff2 : J - (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), f t s =
      dt⁻¹ * ∫ t in t₀..(t₀ + dt), Quadrature.simpsonError (f t) s₀ (s₀ + h) := by
    dsimp [J]
    simp_rw [Quadrature.simpsonError_def, show s₀ + h - s₀ = h by ring]
    rw [intervalIntegral.integral_sub hS_int (houter_int.const_mul h⁻¹),
      intervalIntegral.integral_const_mul, mul_inv_rev]
    ring
  linarith

/-- **Fourth-order 2D space-time Simpson flux quadrature bound**:
for a continuous scalar flux $f$ on $[t_0, t_0 + dt] \times [s_0, s_0 + h]$ ($dt > 0$, $h > 0$)
whose 1D temporal cross-sections are $C^4$ on $(t_0, t_0 + dt)$ with $|\partial_t^4 f| \le M_t$
and whose 1D spatial cross-sections are $C^4$ on $(s_0, s_0 + h)$ with $|\partial_s^4 f| \le M_s$,
the 9-point space-time Simpson average approximates the exact face-time integral average within
$\frac{dt^4}{2880} M_t + \frac{h^4}{2880} M_s$. -/
theorem abs_spaceTimeSimpson_sub_doubleIntegral_le {f : ℝ → ℝ → ℝ} {t₀ dt s₀ h Mt Ms : ℝ}
    (hdt : 0 < dt) (hh : 0 < h)
    (hcont : ContinuousOn (Function.uncurry f) (Icc t₀ (t₀ + dt) ×ˢ Icc s₀ (s₀ + h)))
    (hdiff_t : ∀ s ∈ Icc s₀ (s₀ + h), ContDiffOn ℝ 4 (fun t ↦ f t s) (Ioo t₀ (t₀ + dt)))
    (hMt : ∀ s ∈ Icc s₀ (s₀ + h), ∀ t ∈ Ioo t₀ (t₀ + dt),
      |iteratedDeriv 4 (fun τ ↦ f τ s) t| ≤ Mt)
    (hdiff_s : ∀ t ∈ Icc t₀ (t₀ + dt), ContDiffOn ℝ 4 (f t) (Ioo s₀ (s₀ + h)))
    (hMs : ∀ t ∈ Icc t₀ (t₀ + dt), ∀ s ∈ Ioo s₀ (s₀ + h),
      |iteratedDeriv 4 (f t) s| ≤ Ms) :
    |spaceTimeSimpsonAvg f t₀ dt s₀ h -
      (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), f t s| ≤
      (dt ^ 4 / 2880) * Mt + (h ^ 4 / 2880) * Ms := by
  rw [spaceTimeSimpson_error_decomp hdt hh hcont]
  have ht_err : ∀ {s : ℝ}, s ∈ Icc s₀ (s₀ + h) →
      |Quadrature.simpsonError (fun t ↦ f t s) t₀ (t₀ + dt)| ≤ (dt ^ 4 / 2880) * Mt :=
    fun {s} hs ↦ by
      have hc : ContinuousOn (fun t ↦ f t s) (Icc t₀ (t₀ + dt)) :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hs⟩
      simpa [add_sub_cancel_left] using Quadrature.abs_simpsonError_le_of_iteratedDeriv_four
        (lt_add_of_pos_right t₀ hdt) hc (hdiff_t s hs) (hMt s hs)
  have hs_err : ∀ t ∈ Icc t₀ (t₀ + dt),
      |Quadrature.simpsonError (f t) s₀ (s₀ + h)| ≤ (h ^ 4 / 2880) * Ms := fun t ht ↦ by
    have hc : ContinuousOn (f t) (Icc s₀ (s₀ + h)) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
    simpa [add_sub_cancel_left] using Quadrature.abs_simpsonError_le_of_iteratedDeriv_four
      (lt_add_of_pos_right s₀ hh) hc (hdiff_s t ht) (hMs t ht)
  have hterm1 : |(1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t s₀) t₀ (t₀ + dt) +
      (4 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h / 2)) t₀ (t₀ + dt) +
      (1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h)) t₀ (t₀ + dt)| ≤
      (dt ^ 4 / 2880) * Mt := by
    calc
      _ ≤ |(1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t s₀) t₀ (t₀ + dt) +
            (4 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h / 2)) t₀ (t₀ + dt)| +
          |(1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h)) t₀ (t₀ + dt)| :=
        abs_add_le _ _
      _ ≤ |(1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t s₀) t₀ (t₀ + dt)| +
          |(4 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h / 2)) t₀ (t₀ + dt)| +
          |(1 / 6 : ℝ) * Quadrature.simpsonError (fun t ↦ f t (s₀ + h)) t₀ (t₀ + dt)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 / 6 : ℝ) * ((dt ^ 4 / 2880) * Mt) + (4 / 6 : ℝ) * ((dt ^ 4 / 2880) * Mt) +
          (1 / 6 : ℝ) * ((dt ^ 4 / 2880) * Mt) := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 4 / 6)]
        gcongr
        · exact ht_err ⟨le_rfl, by linarith⟩
        · exact ht_err ⟨by linarith, by linarith⟩
        · exact ht_err ⟨by linarith, le_rfl⟩
      _ = (dt ^ 4 / 2880) * Mt := by ring
  have hterm2 : |dt⁻¹ * ∫ t in t₀..(t₀ + dt), Quadrature.simpsonError (f t) s₀ (s₀ + h)| ≤
      (h ^ 4 / 2880) * Ms := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdt), ← Real.norm_eq_abs]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ Quadrature.simpsonError (f t) s₀ (s₀ + h))
      (a := t₀) (b := t₀ + dt) (C := (h ^ 4 / 2880) * Ms) fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht; rw [Real.norm_eq_abs]
        exact hs_err t (Ioc_subset_Icc_self ht)
    rw [show |t₀ + dt - t₀| = dt by rw [add_sub_cancel_left, abs_of_pos hdt]] at hint_le
    calc
      dt⁻¹ * ‖∫ t in t₀..(t₀ + dt), Quadrature.simpsonError (f t) s₀ (s₀ + h)‖
          ≤ dt⁻¹ * (((h ^ 4 / 2880) * Ms) * dt) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdt.le)
      _ = (h ^ 4 / 2880) * Ms := by field_simp [hdt.ne']
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Bi-cubic exactness of `spaceTimeSimpsonAvg`**: the 9-point space-time Simpson rule integrates
every bi-cubic polynomial $\sum_{a=0}^3 \sum_{b=0}^3 c_{a,b} t^a s^b$ on
$[t_0, t_0 + dt] \times [s_0, s_0 + h]$ ($dt > 0$, $h > 0$) with zero error. -/
theorem spaceTimeSimpsonAvg_bicubic_eq_doubleIntegral (c : Fin 4 → Fin 4 → ℝ)
    {t₀ dt s₀ h : ℝ} (hdt : 0 < dt) (hh : 0 < h) :
    let p : ℝ → ℝ → ℝ := fun t s ↦ ∑ a : Fin 4, ∑ b : Fin 4, c a b * t ^ (a : ℕ) * s ^ (b : ℕ)
    spaceTimeSimpsonAvg p t₀ dt s₀ h =
      (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), p t s := by
  intro p
  have hcont : Continuous (Function.uncurry p) := by
    unfold Function.uncurry; dsimp [p]; fun_prop
  have herr := spaceTimeSimpson_error_decomp (f := p) (t₀ := t₀) (s₀ := s₀) hdt hh
    hcont.continuousOn
  have ht0 : ∀ s : ℝ, Quadrature.simpsonError (fun t ↦ p t s) t₀ (t₀ + dt) = 0 := fun s ↦ by
    have heq : (fun t : ℝ ↦ p t s) = fun t ↦
        (∑ b : Fin 4, c 0 b * s ^ (b : ℕ)) + (∑ b : Fin 4, c 1 b * s ^ (b : ℕ)) * t +
          (∑ b : Fin 4, c 2 b * s ^ (b : ℕ)) * t ^ 2 +
          (∑ b : Fin 4, c 3 b * s ^ (b : ℕ)) * t ^ 3 := by
      ext t; simp only [p, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one]; ring
    rw [heq]; exact Quadrature.simpsonError_cubic_poly (lt_add_of_pos_right t₀ hdt).ne _ _ _ _
  have hs0 : ∀ t : ℝ, Quadrature.simpsonError (p t) s₀ (s₀ + h) = 0 := fun t ↦ by
    have heq : p t = fun s ↦
        (∑ a : Fin 4, c a 0 * t ^ (a : ℕ)) + (∑ a : Fin 4, c a 1 * t ^ (a : ℕ)) * s +
          (∑ a : Fin 4, c a 2 * t ^ (a : ℕ)) * s ^ 2 +
          (∑ a : Fin 4, c a 3 * t ^ (a : ℕ)) * s ^ 3 := by
      ext s; simp only [p, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one]; ring
    rw [heq]; exact Quadrature.simpsonError_cubic_poly (lt_add_of_pos_right s₀ hh).ne _ _ _ _
  simp only [ht0, hs0, mul_zero, add_zero, intervalIntegral.integral_zero] at herr
  exact sub_eq_zero.mp herr

/-- **Quartic sharpness witness for `abs_spaceTimeSimpson_sub_doubleIntegral_le`**:
for $f(t, s) = t^4 + s^4$ ($\partial_t^4 f \equiv 24$, $\partial_s^4 f \equiv 24$), the 2D
space-time Simpson error attains exact equality $(dt^4 / 2880) \cdot 24 + (h^4 / 2880) \cdot 24$
for every $t_0, s_0 \in \mathbb{R}$ and $dt, h > 0$. -/
theorem abs_spaceTimeSimpson_sub_doubleIntegral_pow_four_eq {t₀ dt s₀ h : ℝ}
    (hdt : 0 < dt) (hh : 0 < h) :
    |spaceTimeSimpsonAvg (fun t s : ℝ ↦ t ^ 4 + s ^ 4) t₀ dt s₀ h -
      (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), (t ^ 4 + s ^ 4)| =
      (dt ^ 4 / 2880) * 24 + (h ^ 4 / 2880) * 24 := by
  let f : ℝ → ℝ → ℝ := fun t s ↦ t ^ 4 + s ^ 4
  have hcont : Continuous (Function.uncurry f) := by
    unfold Function.uncurry; dsimp [f]; fun_prop
  have herr := spaceTimeSimpson_error_decomp (f := f) (t₀ := t₀) (s₀ := s₀) hdt hh
    hcont.continuousOn
  have ht_val : ∀ s : ℝ, Quadrature.simpsonError (fun t ↦ f t s) t₀ (t₀ + dt) = dt ^ 4 / 120 :=
    fun s ↦ by
      rw [show (fun t ↦ f t s) = fun t ↦ t ^ 4 + s ^ 4 from rfl,
        Quadrature.simpsonError_add
          ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4).intervalIntegrable _ _)
          intervalIntegrable_const,
        Quadrature.simpsonError_const (lt_add_of_pos_right t₀ hdt).ne, add_zero,
        Quadrature.simpsonError_pow_four (lt_add_of_pos_right t₀ hdt).ne, add_sub_cancel_left]
  have hs_val : ∀ t : ℝ, Quadrature.simpsonError (f t) s₀ (s₀ + h) = h ^ 4 / 120 := fun t ↦ by
    rw [show f t = fun s ↦ t ^ 4 + s ^ 4 from rfl,
      Quadrature.simpsonError_add intervalIntegrable_const
        ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 4).intervalIntegrable _ _),
      Quadrature.simpsonError_const (lt_add_of_pos_right s₀ hh).ne, zero_add,
      Quadrature.simpsonError_pow_four (lt_add_of_pos_right s₀ hh).ne, add_sub_cancel_left]
  simp only [ht_val, hs_val, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul] at herr
  have hsimp : spaceTimeSimpsonAvg f t₀ dt s₀ h -
      (dt * h)⁻¹ * ∫ t in t₀..(t₀ + dt), ∫ s in s₀..(s₀ + h), f t s =
      (dt ^ 4 / 2880) * 24 + (h ^ 4 / 2880) * 24 := by
    rw [herr]; field_simp [hdt.ne']; ring
  rw [hsimp, abs_of_pos (by positivity)]

end SpaceTimeSimpsonQuadrature

end NumericalAnalysis.FiniteVolume
