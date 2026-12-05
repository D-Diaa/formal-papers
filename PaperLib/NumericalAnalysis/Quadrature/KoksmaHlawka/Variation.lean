module

public import PaperLib.Analysis.Complex.ParametricHolomorphy.Basic
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate Vitali and Hardy–Krause Variation on Cubes

Foundational theory of strict one-dimensional grid partitions, tensor-product cube grids,
alternating hyperrectangle differences, Vitali variation, $\mathbf{1}$-anchored face restrictions,
and Hardy–Krause variation on the unit cube $[0, 1]^d$ and on the symmetric cube $[-1, 1]^d$
(`Analysis.truncParamCube d`), together with iterated Fundamental Theorem of Calculus
representations and smooth mixed-partial $L^1$ bounds under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.mem_unitCube`, `NumericalAnalysis.unitToSymmCube`,
  `NumericalAnalysis.symmToUnitCube`:
  unit cube membership and mutually inverse coordinatewise affine bijections between $[0, 1]^d$
  and `Analysis.truncParamCube d` ($[-1, 1]^d$).
* `NumericalAnalysis.Grid1D`, `NumericalAnalysis.uniformGrid1D`, `NumericalAnalysis.CubeGrid`,
  `NumericalAnalysis.cellLower`, `NumericalAnalysis.cellUpper`:
  strict 1D grid partitions of $[0, 1]$ and $d$-dimensional tensor-product cube grids.
* `NumericalAnalysis.boxAltDiff`, `NumericalAnalysis.boxAltDiff_fin_one`,
  `NumericalAnalysis.boxAltDiff_prod`, `NumericalAnalysis.sum_boxAltDiff_grid`:
  $d$-dimensional alternating hyperrectangle difference, linearity, coordinate peeling,
  separable product factorization, and multidimensional grid telescoping.
* `NumericalAnalysis.eVitaliVariationCube`, `NumericalAnalysis.vitaliVariationCube`,
  `NumericalAnalysis.HasBoundedVitaliVariationCube`:
  extended and real-valued Vitali variation on $[0, 1]^d$, seminorm laws, and exact evaluation
  $V_{\mathrm{Vitali}}(\prod_i x_i) = 1$.
* `NumericalAnalysis.facePoint`, `NumericalAnalysis.faceRestriction`,
  `NumericalAnalysis.eHardyKrauseVariationCube`, `NumericalAnalysis.hardyKrauseVariationCube`,
  `NumericalAnalysis.HasBoundedHardyKrauseVariationCube`:
  $\mathbf{1}$-anchored face restrictions and Hardy–Krause variation on $[0, 1]^d$.
* `NumericalAnalysis.eHardyKrauseVariationSymmCube`,
  `NumericalAnalysis.hardyKrauseVariationSymmCube`,
  `NumericalAnalysis.HasBoundedHardyKrauseVariationSymmCube`:
  Hardy–Krause variation on $[-1, 1]^d$.
* `NumericalAnalysis.isMixedSmooth_one_of_contDiff`, `NumericalAnalysis.boxAltDiff_eq_setIntegral`,
  `NumericalAnalysis.vitaliVariationCube_le_of_isMixedSmooth`,
  `NumericalAnalysis.hasBoundedHardyKrauseVariationCube_of_contDiff`,
  `NumericalAnalysis.hardyKrauseVariationCube_le_of_contDiff`,
  `NumericalAnalysis.hasBoundedHardyKrauseVariationSymmCube_of_contDiff`:
  mixed $C^1$ smoothness of $C^d$ maps, iterated FTC for `boxAltDiff`, and mixed-partial integral
  bounds for Vitali and Hardy–Krause variation.
-/

public section

open Set
open MeasureTheory (Measure volume Integrable IntegrableOn)
open scoped BigOperators ENNReal ContDiff

namespace NumericalAnalysis

/-! ### 1. Cubes and Affine Cube Bijections -/

theorem mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ QMC.unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [QMC.unitCube_def, Pi.le_def, forall_and]

theorem volume_real_unitCube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).real (QMC.unitCube d) = 1 := by
  rw [MeasureTheory.measureReal_def, QMC.volume_unitCube, ENNReal.toReal_one]

theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ QMC.unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem one_mem_unitCube (d : ℕ) : (1 : Fin d → ℝ) ∈ QMC.unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩

theorem unitCube_nonempty (d : ℕ) : (QMC.unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- Coordinatewise affine bijection $[0, 1]^d \to [-1, 1]^d$ given by $x_i \mapsto 2 x_i - 1$. -/
@[expose] def unitToSymmCube {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ 2 * x i - 1

theorem unitToSymmCube_def {d : ℕ} (x : Fin d → ℝ) :
    unitToSymmCube x = fun i ↦ 2 * x i - 1 := rfl

@[simp, grind =] theorem unitToSymmCube_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    unitToSymmCube x i = 2 * x i - 1 := rfl

/-- Coordinatewise affine bijection $[-1, 1]^d \to [0, 1]^d$ given by
$y_i \mapsto (y_i + 1) / 2$. -/
@[expose] noncomputable def symmToUnitCube {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (y i + 1) / 2

theorem symmToUnitCube_def {d : ℕ} (y : Fin d → ℝ) :
    symmToUnitCube y = fun i ↦ (y i + 1) / 2 := rfl

@[simp, grind =] theorem symmToUnitCube_apply {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    symmToUnitCube y i = (y i + 1) / 2 := rfl

/-- `symmToUnitCube` is a left inverse to `unitToSymmCube`. -/
@[simp, grind =] theorem symmToUnitCube_unitToSymmCube {d : ℕ} (x : Fin d → ℝ) :
    symmToUnitCube (unitToSymmCube x) = x := by ext i; dsimp; ring

/-- `unitToSymmCube` is a right inverse to `symmToUnitCube`. -/
@[simp, grind =] theorem unitToSymmCube_symmToUnitCube {d : ℕ} (y : Fin d → ℝ) :
    unitToSymmCube (symmToUnitCube y) = y := by ext i; dsimp; ring

@[grind =] theorem unitToSymmCube_mem_truncParamCube_iff {d : ℕ} {x : Fin d → ℝ} :
    unitToSymmCube x ∈ Analysis.truncParamCube d ↔ x ∈ QMC.unitCube d := by
  simp only [Analysis.mem_truncParamCube, mem_unitCube, Set.mem_Icc, unitToSymmCube_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[grind =] theorem symmToUnitCube_mem_unitCube_iff {d : ℕ} {y : Fin d → ℝ} :
    symmToUnitCube y ∈ QMC.unitCube d ↔ y ∈ Analysis.truncParamCube d := by
  simp only [mem_unitCube, Analysis.mem_truncParamCube, Set.mem_Icc, symmToUnitCube_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `unitToSymmCube` maps `QMC.unitCube d` surjectively onto `Analysis.truncParamCube d`. -/
theorem image_unitToSymmCube_unitCube (d : ℕ) :
    unitToSymmCube '' QMC.unitCube d = Analysis.truncParamCube d := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ unitToSymmCube_mem_truncParamCube_iff.mpr hx, fun hy ↦ ?_⟩
  exact ⟨symmToUnitCube y, symmToUnitCube_mem_unitCube_iff.mpr hy, unitToSymmCube_symmToUnitCube y⟩

theorem continuous_unitToSymmCube {d : ℕ} :
    Continuous (unitToSymmCube : (Fin d → ℝ) → Fin d → ℝ) :=
  continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).sub continuous_const

theorem continuous_symmToUnitCube {d : ℕ} :
    Continuous (symmToUnitCube : (Fin d → ℝ) → Fin d → ℝ) :=
  continuous_pi fun i ↦ ((continuous_apply i).add continuous_const).div_const 2

theorem contDiff_unitToSymmCube {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (unitToSymmCube : (Fin d → ℝ) → Fin d → ℝ) :=
  contDiff_pi.mpr fun i ↦
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)).sub contDiff_const

/-! ### 2. Strict 1D Grid Partitions and Tensor-Product Cube Grids -/

/-- A strict one-dimensional grid partition $0 = t_0 < t_1 < \dots < t_{\mathrm{len}+1} = 1$ of the
unit interval $[0, 1]$ with `len` interior partition points (`len + 1` subintervals). -/
structure Grid1D where
  /-- Number of interior partition nodes (`len + 1` subintervals). -/
  len : ℕ
  /-- Strictly increasing sequence of partition nodes in $[0, 1]$. -/
  pts : Fin (len + 2) → ℝ
  /-- Left endpoint condition $t_0 = 0$. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition $t_{\mathrm{len}+1} = 1$. -/
  pts_last : pts (Fin.last (len + 1)) = 1
  /-- Strict monotonicity of the partition nodes. -/
  strictMono_pts : StrictMono pts

/-- The uniform 1D grid partition of $[0, 1]$ into `K + 1` equal subintervals of width
$1 / (K + 1)$, with nodes $t_m = m / (K + 1)$ for $0 \le m \le K + 1$. -/
@[expose] noncomputable def uniformGrid1D (K : ℕ) : Grid1D where
  len := K
  pts m := (m.val : ℝ) / ((K + 1 : ℕ) : ℝ)
  pts_zero := by simp
  pts_last := by dsimp [Fin.last]; exact div_self (by positivity)
  strictMono_pts _ _ hab := div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

theorem uniformGrid1D_len (K : ℕ) : (uniformGrid1D K).len = K := rfl

@[simp, grind =] theorem uniformGrid1D_pts (K : ℕ) (m : Fin (K + 2)) :
    (uniformGrid1D K).pts m = (m.val : ℝ) / ((K + 1 : ℕ) : ℝ) := rfl

noncomputable instance instInhabitedGrid1D : Inhabited Grid1D := ⟨uniformGrid1D 0⟩

theorem Grid1D.pts_nonneg (g : Grid1D) (m : Fin (g.len + 2)) : 0 ≤ g.pts m :=
  g.pts_zero ▸ g.strictMono_pts.monotone (Fin.zero_le m)

theorem Grid1D.pts_le_one (g : Grid1D) (m : Fin (g.len + 2)) : g.pts m ≤ 1 :=
  g.pts_last ▸ g.strictMono_pts.monotone (Fin.le_last m)

theorem Grid1D.pts_mem_Icc (g : Grid1D) (m : Fin (g.len + 2)) :
    g.pts m ∈ Set.Icc (0 : ℝ) 1 := ⟨g.pts_nonneg m, g.pts_le_one m⟩

theorem Grid1D.pts_castSucc_lt_succ (g : Grid1D) (m : Fin (g.len + 1)) :
    g.pts m.castSucc < g.pts m.succ := g.strictMono_pts Fin.castSucc_lt_succ

theorem Grid1D.pts_castSucc_le_succ (g : Grid1D) (m : Fin (g.len + 1)) :
    g.pts m.castSucc ≤ g.pts m.succ := (g.pts_castSucc_lt_succ m).le

/-- A $d$-dimensional tensor-product cube grid on $[0, 1]^d$, assigning a 1D strict grid partition
to each coordinate $i \in \mathrm{Fin}\,d$. -/
abbrev CubeGrid (d : ℕ) : Type := Fin d → Grid1D

/-- Lower corner $\mathbf{a}_{\mathcal{G}}(\mathrm{idx})$ of cell `idx` in a cube grid `G`. -/
@[expose] def cellLower {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) : Fin d → ℝ :=
  fun i ↦ (G i).pts (idx i).castSucc

theorem cellLower_def {d : ℕ} (G : CubeGrid d) (idx : ∀ i : Fin d, Fin ((G i).len + 1)) :
    cellLower G idx = fun i ↦ (G i).pts (idx i).castSucc := rfl

@[simp, grind =] theorem cellLower_apply {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) (i : Fin d) :
    cellLower G idx i = (G i).pts (idx i).castSucc := rfl

/-- Upper corner $\mathbf{b}_{\mathcal{G}}(\mathrm{idx})$ of cell `idx` in a cube grid `G`. -/
@[expose] def cellUpper {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) : Fin d → ℝ :=
  fun i ↦ (G i).pts (idx i).succ

theorem cellUpper_def {d : ℕ} (G : CubeGrid d) (idx : ∀ i : Fin d, Fin ((G i).len + 1)) :
    cellUpper G idx = fun i ↦ (G i).pts (idx i).succ := rfl

@[simp, grind =] theorem cellUpper_apply {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) (i : Fin d) :
    cellUpper G idx i = (G i).pts (idx i).succ := rfl

theorem cellLower_mem_unitCube {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) : cellLower G idx ∈ QMC.unitCube d :=
  mem_unitCube.mpr fun i ↦ (G i).pts_mem_Icc (idx i).castSucc

theorem cellUpper_mem_unitCube {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) : cellUpper G idx ∈ QMC.unitCube d :=
  mem_unitCube.mpr fun i ↦ (G i).pts_mem_Icc (idx i).succ

theorem cellLower_lt_cellUpper {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) (i : Fin d) :
    cellLower G idx i < cellUpper G idx i := (G i).pts_castSucc_lt_succ (idx i)

theorem cellLower_le_cellUpper {d : ℕ} (G : CubeGrid d)
    (idx : ∀ i : Fin d, Fin ((G i).len + 1)) (i : Fin d) :
    cellLower G idx i ≤ cellUpper G idx i := (cellLower_lt_cellUpper G idx i).le

/-! ### 3. Alternating Hyperrectangle Differences and Grid Telescoping -/

/-- The $d$-dimensional alternating hyperrectangle difference $\Delta(f; \mathbf{a}, \mathbf{b})$
of $f : \mathbb{R}^d \to \mathbb{R}$ across the formal box $[\mathbf{a}, \mathbf{b}]$. -/
@[expose] noncomputable def boxAltDiff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) : ℝ :=
  ∑ η : Fin d → Bool,
    (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
      f (fun i ↦ if η i then b i else a i)

theorem boxAltDiff_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff f a b =
      ∑ η : Fin d → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
          f (fun i ↦ if η i then b i else a i) := rfl

/-- Zero-dimensional reduction of `boxAltDiff`. -/
@[simp, grind =] theorem boxAltDiff_zero_dim (f : (Fin 0 → ℝ) → ℝ) (a b : Fin 0 → ℝ) :
    boxAltDiff f a b = f Fin.elim0 := by
  rw [boxAltDiff_def, Fintype.sum_subsingleton _ (fun _ : Fin 0 ↦ true)]
  have hempty : (Finset.univ.filter fun _ : Fin 0 ↦ !true) = ∅ := by ext i; exact i.elim0
  rw [hempty, Finset.card_empty, pow_zero, one_mul]
  congr 1; exact Subsingleton.elim _ _

/-- One-dimensional reduction: $\Delta(f; a, b) = f(b) - f(a)$ on $\mathbb{R}^1$. -/
theorem boxAltDiff_fin_one (f : (Fin 1 → ℝ) → ℝ) (a b : Fin 1 → ℝ) :
    boxAltDiff f a b = f b - f a := by
  rw [boxAltDiff_def]
  have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
    ext η; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (η 0) with h | h
    · exact Or.inr (funext fun i ↦ by rwa [Subsingleton.elim i 0])
    · exact Or.inl (funext fun i ↦ by rwa [Subsingleton.elim i 0])
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
    have := congr_fun h 0; simp at this
  rw [heq, Finset.sum_pair hne]
  have hf1 : (Finset.univ.filter fun _ : Fin 1 ↦ !true) = ∅ := by simp
  have hf2 : (Finset.univ.filter fun _ : Fin 1 ↦ !false) = {0} := by
    ext i; simp [Subsingleton.elim i 0]
  simp only [↓reduceIte, Bool.false_eq_true, hf1, Finset.card_empty, pow_zero, one_mul,
    hf2, Finset.card_singleton, pow_one, neg_one_mul]
  change f b + -f a = f b - f a; ring

@[simp, grind =] theorem boxAltDiff_zero_fun {d : ℕ} (a b : Fin d → ℝ) :
    boxAltDiff (0 : (Fin d → ℝ) → ℝ) a b = 0 := by simp [boxAltDiff_def]

/-- Additivity of `boxAltDiff` in the integrand. -/
theorem boxAltDiff_add {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (f + g) a b = boxAltDiff f a b + boxAltDiff g a b := by
  simp only [boxAltDiff_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem boxAltDiff_fun_add {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (fun x ↦ f x + g x) a b = boxAltDiff f a b + boxAltDiff g a b :=
  boxAltDiff_add f g a b

theorem boxAltDiff_neg {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (-f) a b = -boxAltDiff f a b := by
  simp only [boxAltDiff_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem boxAltDiff_sub {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (f - g) a b = boxAltDiff f a b - boxAltDiff g a b := by
  rw [sub_eq_add_neg, boxAltDiff_add, boxAltDiff_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `boxAltDiff`. -/
theorem boxAltDiff_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (fun x ↦ c * f x) a b = c * boxAltDiff f a b := by
  simp only [boxAltDiff_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem boxAltDiff_smul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (c • f) a b = c * boxAltDiff f a b := boxAltDiff_const_mul c f a b

/-- Coordinate-peeling recursion for `boxAltDiff` on $\mathbb{R}^{d+1}$. -/
theorem boxAltDiff_succ {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) (a b : Fin (d + 1) → ℝ) :
    boxAltDiff f a b =
      boxAltDiff (fun y ↦ f (Fin.cons (b 0) y)) (Fin.tail a) (Fin.tail b) -
        boxAltDiff (fun y ↦ f (Fin.cons (a 0) y)) (Fin.tail a) (Fin.tail b) := by
  rw [boxAltDiff_def]
  let e : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun η ↦ (η 0, Fin.tail η)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun η ↦ Fin.cons_self_tail η }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg]
  congr 1
  · rw [boxAltDiff_def]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    have hcard :
        (Finset.univ.filter fun i : Fin (d + 1) ↦
          !(Fin.cons (α := fun _ ↦ Bool) true η' i)).card =
        (Finset.univ.filter fun j : Fin d ↦ !(η' j)).card := by
      refine Finset.card_bij (fun (i : Fin (d + 1)) hi ↦ i.pred (by rintro rfl; simp at hi))
        (fun i hi ↦ by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩
          · simp at hi
          · simpa using hi)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨_, rfl⟩
          · simp at hi₁
          · rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨_, rfl⟩
            · simp at hi₂
            · simpa using congrArg Fin.succ h)
        (fun j hj ↦ ⟨j.succ, by simpa using hj, Fin.pred_succ j⟩)
    have hpt : (fun i : Fin (d + 1) ↦
          if Fin.cons (α := fun _ ↦ Bool) true η' i then b i else a i) =
        Fin.cons (b 0) (fun j : Fin d ↦ if η' j then Fin.tail b j else Fin.tail a j) := by
      ext i; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.tail]) i
    simp only [e, Equiv.coe_fn_mk]; rw [hcard, hpt]
  · rw [boxAltDiff_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    have hcard :
        (Finset.univ.filter fun i : Fin (d + 1) ↦
          !(Fin.cons (α := fun _ ↦ Bool) false η' i)).card =
        (Finset.univ.filter fun j : Fin d ↦ !(η' j)).card + 1 := by
      have hins : (Finset.univ.filter fun i : Fin (d + 1) ↦
            !(Fin.cons (α := fun _ ↦ Bool) false η' i)) =
          insert 0 ((Finset.univ.filter fun j : Fin d ↦ !(η' j)).map
            (Fin.succEmb d)) := by
        ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [hins, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
    have hpt : (fun i : Fin (d + 1) ↦
          if Fin.cons (α := fun _ ↦ Bool) false η' i then b i else a i) =
        Fin.cons (a 0) (fun j : Fin d ↦ if η' j then Fin.tail b j else Fin.tail a j) := by
      ext i; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.tail]) i
    simp only [e, Equiv.coe_fn_mk]; rw [hcard, pow_succ, hpt]; ring

/-- If $a_{i_0} = b_{i_0}$ for some coordinate $i_0$, then
$\Delta(f; \mathbf{a}, \mathbf{b}) = 0$. -/
theorem boxAltDiff_eq_zero_of_eq {d : ℕ} (f : (Fin d → ℝ) → ℝ) {a b : Fin d → ℝ}
    {i₀ : Fin d} (hi₀ : a i₀ = b i₀) : boxAltDiff f a b = 0 := by
  classical
  rw [boxAltDiff_def]
  let flip (η : Fin d → Bool) : Fin d → Bool := Function.update η i₀ (!(η i₀))
  have hflip_invol : ∀ η, flip (flip η) = η := fun η ↦ by
    ext i; by_cases h : i = i₀ <;> [subst h; skip] <;> simp [flip, *]
  have hpt : ∀ η, (fun i ↦ if flip η i then b i else a i) =
      (fun i ↦ if η i then b i else a i) := fun η ↦ by
    ext i; by_cases h : i = i₀ <;> [subst h; skip] <;> simp [flip, *]
  have hsign : ∀ η, (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(flip η i))).card =
      -((-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card) := fun η ↦ by
    rcases Bool.dichotomy (η i₀) with h0 | h1
    · have hrem : (Finset.univ.filter fun i ↦ !(η i)) =
          insert i₀ (Finset.univ.filter fun i ↦ !(flip η i)) := by
        ext i; by_cases h : i = i₀ <;> [subst h; skip] <;> simp [flip, *]
      rw [hrem, Finset.card_insert_of_notMem (by simp [flip, h0]), pow_succ]; ring
    · have hins : (Finset.univ.filter fun i ↦ !(flip η i)) =
          insert i₀ (Finset.univ.filter fun i ↦ !(η i)) := by
        ext i; by_cases h : i = i₀ <;> [subst h; skip] <;> simp [flip, *]
      rw [hins, Finset.card_insert_of_notMem (by simp [h1]), pow_succ]; ring
  have hsum : ∑ η : Fin d → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
          f (fun i ↦ if η i then b i else a i) =
      -(∑ η : Fin d → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
          f (fun i ↦ if η i then b i else a i)) := by
    let eqv := Equiv.ofBijective flip
      (Function.bijective_iff_has_inverse.mpr ⟨flip, hflip_invol, hflip_invol⟩)
    conv_lhs => rw [← eqv.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    change (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(flip η i))).card *
        f (fun i ↦ if flip η i then b i else a i) = _
    rw [hsign, hpt, neg_mul]
  linarith

/-- Separable product factorization:
$\Delta(\prod_i g_i(x_i); \mathbf{a}, \mathbf{b}) = \prod_i (g_i(b_i) - g_i(a_i))$. -/
theorem boxAltDiff_prod {d : ℕ} (g : Fin d → ℝ → ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (fun x ↦ ∏ i : Fin d, g i (x i)) a b = ∏ i : Fin d, (g i (b i) - g i (a i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [boxAltDiff_succ, Fin.prod_univ_succ]
    have hslice : ∀ t : ℝ,
        (fun y : Fin d → ℝ ↦ ∏ i : Fin (d + 1), g i ((Fin.cons t y : Fin (d + 1) → ℝ) i)) =
          fun y ↦ g 0 t * ∏ j : Fin d, g j.succ (y j) := by
      intro t; ext y; rw [Fin.prod_univ_succ]; simp
    rw [hslice (b 0), hslice (a 0), boxAltDiff_const_mul, boxAltDiff_const_mul,
      ih (fun j ↦ g j.succ)]
    simp only [Fin.tail]; ring

/-- For $d \ge 1$, the alternating difference of any constant function is zero. -/
theorem boxAltDiff_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (a b : Fin d → ℝ) :
    boxAltDiff (fun _ ↦ c) a b = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hfun : (fun _ : Fin (k + 1) → ℝ ↦ c) = fun _ ↦ c * ∏ _ : Fin (k + 1), (1 : ℝ) := by simp
  rw [hfun, boxAltDiff_const_mul, boxAltDiff_prod (fun _ _ ↦ (1 : ℝ)) a b,
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (sub_self 1), mul_zero]

private lemma sum_fin_sub {L : ℕ} (h : Fin (L + 2) → ℝ) :
    ∑ m : Fin (L + 1), (h m.succ - h m.castSucc) = h (Fin.last (L + 1)) - h 0 := by
  induction L with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin (L + 1), (h i.castSucc.succ - h i.castSucc.castSucc) =
        ∑ i : Fin (L + 1), (h i.succ.castSucc - h i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h1 : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        rw [h1]
    rw [hcongr, ih (fun k ↦ h k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- Multidimensional telescoping of `boxAltDiff` across any tensor-product grid of nodes. -/
theorem sum_boxAltDiff_grid :
    ∀ {d : ℕ} (f : (Fin d → ℝ) → ℝ) (L : Fin d → ℕ) (t : ∀ i : Fin d, Fin (L i + 2) → ℝ),
      (∑ idx : (∀ i : Fin d, Fin (L i + 1)),
        boxAltDiff f (fun i ↦ t i (idx i).castSucc) (fun i ↦ t i (idx i).succ)) =
      boxAltDiff f (fun i ↦ t i 0) (fun i ↦ t i (Fin.last (L i + 1)))
  | 0, f, L, t => by
    have huniv : (Finset.univ : Finset (∀ i : Fin 0, Fin (L i + 1))) = {default} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ i.elim0
    rw [huniv, Finset.sum_singleton]; simp
  | d + 1, f, L, t => by
    let e : Fin (L 0 + 1) × (∀ j : Fin d, Fin (L j.succ + 1)) ≃
        (∀ i : Fin (d + 1), Fin (L i + 1)) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun idx ↦ (idx 0, fun j ↦ idx j.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun idx ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ idx' : (∀ j : Fin d, Fin (L j.succ + 1)),
        (∑ m₀ : Fin (L 0 + 1),
          boxAltDiff f (fun i ↦ t i (e (m₀, idx') i).castSucc)
            (fun i ↦ t i (e (m₀, idx') i).succ)) =
        boxAltDiff (fun y ↦ f (Fin.cons (t 0 (Fin.last (L 0 + 1))) y))
          (fun j ↦ t j.succ (idx' j).castSucc) (fun j ↦ t j.succ (idx' j).succ) -
        boxAltDiff (fun y ↦ f (Fin.cons (t 0 0) y))
          (fun j ↦ t j.succ (idx' j).castSucc) (fun j ↦ t j.succ (idx' j).succ) := by
      intro idx'
      have hstep : ∀ m₀ : Fin (L 0 + 1),
          boxAltDiff f (fun i ↦ t i (e (m₀, idx') i).castSucc)
            (fun i ↦ t i (e (m₀, idx') i).succ) =
          boxAltDiff (fun y ↦ f (Fin.cons (t 0 m₀.succ) y))
            (fun j ↦ t j.succ (idx' j).castSucc) (fun j ↦ t j.succ (idx' j).succ) -
          boxAltDiff (fun y ↦ f (Fin.cons (t 0 m₀.castSucc) y))
            (fun j ↦ t j.succ (idx' j).castSucc) (fun j ↦ t j.succ (idx' j).succ) := by
        intro _; rw [boxAltDiff_succ]; rfl
      simp_rw [hstep]
      exact sum_fin_sub fun m ↦
        boxAltDiff (fun y ↦ f (Fin.cons (t 0 m) y))
          (fun j ↦ t j.succ (idx' j).castSucc) (fun j ↦ t j.succ (idx' j).succ)
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib,
      sum_boxAltDiff_grid (fun y ↦ f (Fin.cons (t 0 (Fin.last (L 0 + 1))) y)),
      sum_boxAltDiff_grid (fun y ↦ f (Fin.cons (t 0 0) y)), boxAltDiff_succ]
    rfl

/-! ### 4. Vitali Variation on $[0, 1]^d$ -/

/-- Real-valued Vitali variation sum of `f` over a single cube grid `G : CubeGrid d`. -/
@[expose] noncomputable def gridVitaliSum {d : ℕ} (f : (Fin d → ℝ) → ℝ) (G : CubeGrid d) : ℝ :=
  ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)), |boxAltDiff f (cellLower G idx) (cellUpper G idx)|

theorem gridVitaliSum_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (G : CubeGrid d) :
    gridVitaliSum f G =
      ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
        |boxAltDiff f (cellLower G idx) (cellUpper G idx)| := rfl

theorem gridVitaliSum_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) (G : CubeGrid d) :
    0 ≤ gridVitaliSum f G := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Extended Vitali variation $\widetilde{V}_{\mathrm{Vitali}}(f) \in [0, \infty]$ of
$f : \mathbb{R}^d \to \mathbb{R}$ on $[0, 1]^d$, defined as the supremum over all `CubeGrid d`
partitions. -/
@[expose] noncomputable def eVitaliVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ G : CubeGrid d,
    ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
      ENNReal.ofReal |boxAltDiff f (cellLower G idx) (cellUpper G idx)|

theorem eVitaliVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube f =
      ⨆ G : CubeGrid d,
        ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
          ENNReal.ofReal |boxAltDiff f (cellLower G idx) (cellUpper G idx)| := rfl

theorem eVitaliVariationCube_eq_iSup_gridVitaliSum {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube f = ⨆ G : CubeGrid d, ENNReal.ofReal (gridVitaliSum f G) := by
  rw [eVitaliVariationCube_def]
  exact iSup_congr fun _ ↦ by
    rw [gridVitaliSum_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]

/-- Real-valued Vitali variation $V_{\mathrm{Vitali}}(f) \in [0, \infty)$ on $[0, 1]^d$. -/
@[expose] noncomputable def vitaliVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (eVitaliVariationCube f).toReal

theorem vitaliVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    vitaliVariationCube f = (eVitaliVariationCube f).toReal := rfl

/-- Finiteness predicate $\widetilde{V}_{\mathrm{Vitali}}(f) < \infty$ on $[0, 1]^d$. -/
@[expose] def HasBoundedVitaliVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  eVitaliVariationCube f ≠ ⊤

theorem hasBoundedVitaliVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    HasBoundedVitaliVariationCube f = (eVitaliVariationCube f ≠ ⊤) := rfl

@[simp, grind =] theorem hasBoundedVitaliVariationCube_iff {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    HasBoundedVitaliVariationCube f ↔ eVitaliVariationCube f ≠ ⊤ := Iff.rfl

theorem vitaliVariationCube_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ vitaliVariationCube f := ENNReal.toReal_nonneg

theorem ofReal_gridVitaliSum_le_eVitaliVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (G : CubeGrid d) : ENNReal.ofReal (gridVitaliSum f G) ≤ eVitaliVariationCube f := by
  rw [eVitaliVariationCube_eq_iSup_gridVitaliSum]
  exact le_iSup (fun H : CubeGrid d ↦ ENNReal.ofReal (gridVitaliSum f H)) G

/-- For a function of bounded Vitali variation, every grid Vitali sum is bounded by
`vitaliVariationCube f`. -/
theorem gridVitaliSum_le_vitaliVariationCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedVitaliVariationCube f) (G : CubeGrid d) :
    gridVitaliSum f G ≤ vitaliVariationCube f := by
  rw [vitaliVariationCube_def, ← ENNReal.ofReal_le_iff_le_toReal hf]
  exact ofReal_gridVitaliSum_le_eVitaliVariationCube f G

theorem eVitaliVariationCube_le_of_forall_gridVitaliSum_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ G : CubeGrid d, gridVitaliSum f G ≤ B) :
    eVitaliVariationCube f ≤ ENNReal.ofReal B := by
  rw [eVitaliVariationCube_eq_iSup_gridVitaliSum]
  exact iSup_le fun G ↦ ENNReal.ofReal_le_ofReal (hB G)

@[simp] theorem eVitaliVariationCube_zero_fun (d : ℕ) :
    eVitaliVariationCube (0 : (Fin d → ℝ) → ℝ) = 0 := by simp [eVitaliVariationCube_def]

@[simp] theorem vitaliVariationCube_zero_fun (d : ℕ) :
    vitaliVariationCube (0 : (Fin d → ℝ) → ℝ) = 0 := by simp [vitaliVariationCube_def]

/-- For $d \ge 1$, every constant function has zero extended Vitali variation on $[0, 1]^d$. -/
theorem eVitaliVariationCube_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    eVitaliVariationCube (fun _ : Fin d → ℝ ↦ c) = 0 := by
  simp [eVitaliVariationCube_def, boxAltDiff_const hd]

theorem vitaliVariationCube_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    vitaliVariationCube (fun _ : Fin d → ℝ ↦ c) = 0 := by
  rw [vitaliVariationCube_def, eVitaliVariationCube_const hd, ENNReal.toReal_zero]

/-- Scalar homogeneity of extended Vitali variation. -/
theorem eVitaliVariationCube_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube (fun x ↦ c * f x) = ENNReal.ofReal |c| * eVitaliVariationCube f := by
  simp only [eVitaliVariationCube_eq_iSup_gridVitaliSum, ENNReal.mul_iSup]
  refine iSup_congr fun G ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c), gridVitaliSum_def, gridVitaliSum_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [boxAltDiff_const_mul, abs_mul]

theorem eVitaliVariationCube_neg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube (-f) = eVitaliVariationCube f := by
  have h : (-f) = fun x ↦ (-1 : ℝ) * f x := by ext x; simp
  rw [h, eVitaliVariationCube_const_mul]; simp

theorem vitaliVariationCube_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    vitaliVariationCube (fun x ↦ c * f x) = |c| * vitaliVariationCube f := by
  rw [vitaliVariationCube_def, eVitaliVariationCube_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), vitaliVariationCube_def]

theorem HasBoundedVitaliVariationCube.const_mul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedVitaliVariationCube f) :
    HasBoundedVitaliVariationCube (fun x ↦ c * f x) := by
  rw [hasBoundedVitaliVariationCube_iff, eVitaliVariationCube_const_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

/-- Subadditivity (triangle inequality) of extended Vitali variation on $[0, 1]^d$. -/
theorem eVitaliVariationCube_add_le {d : ℕ} (f g : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube (f + g) ≤ eVitaliVariationCube f + eVitaliVariationCube g := by
  rw [eVitaliVariationCube_eq_iSup_gridVitaliSum]
  refine iSup_le fun G ↦ ?_
  have hle : gridVitaliSum (f + g) G ≤ gridVitaliSum f G + gridVitaliSum g G := by
    simp only [gridVitaliSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ by rw [boxAltDiff_add]; exact abs_add_le _ _
  calc ENNReal.ofReal (gridVitaliSum (f + g) G)
      ≤ ENNReal.ofReal (gridVitaliSum f G + gridVitaliSum g G) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (gridVitaliSum f G) + ENNReal.ofReal (gridVitaliSum g G) :=
        ENNReal.ofReal_add (gridVitaliSum_nonneg f G) (gridVitaliSum_nonneg g G)
    _ ≤ eVitaliVariationCube f + eVitaliVariationCube g :=
        add_le_add (ofReal_gridVitaliSum_le_eVitaliVariationCube f G)
          (ofReal_gridVitaliSum_le_eVitaliVariationCube g G)

theorem HasBoundedVitaliVariationCube.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedVitaliVariationCube f) (hg : HasBoundedVitaliVariationCube g) :
    HasBoundedVitaliVariationCube (f + g) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eVitaliVariationCube_add_le f g)

theorem HasBoundedVitaliVariationCube.sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedVitaliVariationCube f) (hg : HasBoundedVitaliVariationCube g) :
    HasBoundedVitaliVariationCube (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add (by rwa [hasBoundedVitaliVariationCube_iff, eVitaliVariationCube_neg])

theorem vitaliVariationCube_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedVitaliVariationCube f) (hg : HasBoundedVitaliVariationCube g) :
    vitaliVariationCube (f + g) ≤ vitaliVariationCube f + vitaliVariationCube g := by
  rw [vitaliVariationCube_def, vitaliVariationCube_def, vitaliVariationCube_def,
    ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eVitaliVariationCube_add_le f g)

/-- Exact evaluation $\widetilde{V}_{\mathrm{Vitali}}(\prod_{i=0}^{d-1} x_i) = 1$ on $[0, 1]^d$
for every dimension $d \in \mathbb{N}$. -/
theorem eVitaliVariationCube_prod_id (d : ℕ) :
    eVitaliVariationCube (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) = 1 := by
  rw [eVitaliVariationCube_eq_iSup_gridVitaliSum]
  have hgrid : ∀ G : CubeGrid d, gridVitaliSum (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) G = 1 := by
    intro G; rw [gridVitaliSum_def]
    have hcell : ∀ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
        |boxAltDiff (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i)
          (cellLower G idx) (cellUpper G idx)| =
        ∏ i : Fin d, ((G i).pts (idx i).succ - (G i).pts (idx i).castSucc) := by
      intro idx
      rw [boxAltDiff_prod (fun _ t ↦ t), abs_of_nonneg]
      · rfl
      · exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (cellLower_le_cellUpper G idx i)
    simp_rw [hcell]
    rw [← Fintype.prod_sum (fun (i : Fin d) (m : Fin ((G i).len + 1)) ↦
      (G i).pts m.succ - (G i).pts m.castSucc)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [sum_fin_sub (G i).pts, (G i).pts_last, (G i).pts_zero, sub_zero]
  simp_rw [hgrid, ENNReal.ofReal_one, ciSup_const]

/-- Exact evaluation $V_{\mathrm{Vitali}}(\prod_{i=0}^{d-1} x_i) = 1$ on $[0, 1]^d$. -/
@[simp] theorem vitaliVariationCube_prod_id (d : ℕ) :
    vitaliVariationCube (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) = 1 := by
  rw [vitaliVariationCube_def, eVitaliVariationCube_prod_id, ENNReal.toReal_one]

theorem hasBoundedVitaliVariationCube_prod_id (d : ℕ) :
    HasBoundedVitaliVariationCube (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) := by
  rw [hasBoundedVitaliVariationCube_iff, eVitaliVariationCube_prod_id]; exact ENNReal.one_ne_top

/-! ### 5. Anchored Face Restrictions and Hardy–Krause Variation on $[0, 1]^d$ and $[-1, 1]^d$ -/

/-- $\mathbf{1}$-anchored face embedding $\iota_u : \mathbb{R}^{|u|} \to \mathbb{R}^d$, placing
the coordinates of `y : Fin u.card → ℝ` along `u` in increasing order via `u.orderIsoOfFin rfl`
and setting coordinates outside `u` to `1`. -/
@[expose] noncomputable def facePoint {d : ℕ} (u : Finset (Fin d))
    (y : Fin u.card → ℝ) : Fin d → ℝ :=
  fun i ↦ if hi : i ∈ u then y ((u.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 1

theorem facePoint_def {d : ℕ} (u : Finset (Fin d)) (y : Fin u.card → ℝ) :
    facePoint u y = fun i ↦ if hi : i ∈ u then y ((u.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 1 :=
  rfl

@[simp, grind =] theorem facePoint_orderEmbOfFin {d : ℕ} (u : Finset (Fin d)) (y : Fin u.card → ℝ)
    (q : Fin u.card) : facePoint u y (u.orderEmbOfFin rfl q) = y q := by
  have hmem : u.orderEmbOfFin rfl q ∈ u := u.orderEmbOfFin_mem rfl q
  simp only [facePoint, hmem, ↓reduceDIte]
  congr 1; exact (u.orderIsoOfFin rfl).symm_apply_apply q

@[simp, grind =] theorem facePoint_of_notMem {d : ℕ} {u : Finset (Fin d)} {i : Fin d} (hi : i ∉ u)
    (y : Fin u.card → ℝ) : facePoint u y i = 1 := by simp [facePoint, hi]

theorem facePoint_mem_unitCube {d : ℕ} (u : Finset (Fin d)) {y : Fin u.card → ℝ}
    (hy : y ∈ QMC.unitCube u.card) : facePoint u y ∈ QMC.unitCube d := by
  rw [mem_unitCube] at hy ⊢; intro i
  by_cases hi : i ∈ u
  · simp only [facePoint, hi, ↓reduceDIte]; exact hy _
  · simp [facePoint, hi, zero_le_one]

theorem contDiff_facePoint {d : ℕ} (u : Finset (Fin d)) {n : ℕ∞ω} :
    ContDiff ℝ n (facePoint u : (Fin u.card → ℝ) → Fin d → ℝ) := by
  rw [contDiff_pi]; intro i
  by_cases hi : i ∈ u
  · simp only [facePoint, hi, ↓reduceDIte]
    exact contDiff_apply ℝ (fun _ : Fin u.card ↦ ℝ) _
  · simp only [facePoint, hi, ↓reduceDIte]; exact contDiff_const

theorem continuous_facePoint {d : ℕ} (u : Finset (Fin d)) :
    Continuous (facePoint u : (Fin u.card → ℝ) → Fin d → ℝ) :=
  (contDiff_facePoint u (n := 0)).continuous

/-- Anchored face restriction $f_u : \mathbb{R}^{|u|} \to \mathbb{R}$ of $f : \mathbb{R}^d \to
\mathbb{R}$ onto coordinate subset `u` (anchoring coordinates outside `u` at `1`). -/
@[expose] noncomputable def faceRestriction {d : ℕ} (u : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) : (Fin u.card → ℝ) → ℝ := fun y ↦ f (facePoint u y)

theorem faceRestriction_def {d : ℕ} (u : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    faceRestriction u f = fun y ↦ f (facePoint u y) := rfl

@[simp, grind =] theorem faceRestriction_apply {d : ℕ} (u : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (y : Fin u.card → ℝ) : faceRestriction u f y = f (facePoint u y) := rfl

/-- If $f$ is $C^d$ on $\mathbb{R}^d$, then `faceRestriction u f` is $C^{|u|}$ on
$\mathbb{R}^{|u|}$. -/
theorem contDiff_faceRestriction {d : ℕ} (u : Finset (Fin d)) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ d f) : ContDiff ℝ u.card (faceRestriction u f) := by
  have hcard : u.card ≤ d := by simpa using u.card_le_univ
  exact (hf.comp (contDiff_facePoint u)).of_le (by exact_mod_cast hcard)

private lemma eVitaliVariationCube_comp_finCongr {m n : ℕ} (h : m = n) (f : (Fin n → ℝ) → ℝ) :
    eVitaliVariationCube (fun y : Fin m → ℝ ↦ f (y ∘ (finCongr h).symm)) =
      eVitaliVariationCube f := by subst h; rfl

theorem eVitaliVariationCube_faceRestriction_univ {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eVitaliVariationCube (faceRestriction (Finset.univ : Finset (Fin d)) f) =
      eVitaliVariationCube f := by
  have hcard : (Finset.univ : Finset (Fin d)).card = d := by simp
  have hord := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin d))) rfl
    (fun q ↦ Finset.mem_univ (finCongr hcard q)) (fun _ _ hab ↦ hab)
  have hfp : ∀ y : Fin (Finset.univ : Finset (Fin d)).card → ℝ,
      facePoint (Finset.univ : Finset (Fin d)) y = y ∘ (finCongr hcard).symm := by
    intro y; ext i
    simp only [facePoint, Finset.mem_univ, ↓reduceDIte, Function.comp_apply]
    congr 1
    apply ((Finset.univ : Finset (Fin d)).orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [OrderIso.apply_symm_apply]
    have hq := congrFun hord ((finCongr hcard).symm i)
    rw [Equiv.apply_symm_apply] at hq
    exact hq
  have hfr : faceRestriction (Finset.univ : Finset (Fin d)) f =
      fun y ↦ f (y ∘ (finCongr hcard).symm) := funext fun y ↦ congrArg f (hfp y)
  rw [hfr]; exact eVitaliVariationCube_comp_finCongr hcard f

/-- Extended Hardy–Krause variation $\widetilde{V}_{\mathrm{HK}}(f) \in [0, \infty]$ on $[0, 1]^d$
(anchored at $\mathbf{1}$), summing the Vitali variations of `faceRestriction u f` over all
nonempty subsets $u \subseteq \mathrm{Fin}\,d$. -/
@[expose] noncomputable def eHardyKrauseVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
    eVitaliVariationCube (faceRestriction u f)

theorem eHardyKrauseVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eHardyKrauseVariationCube f =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
        eVitaliVariationCube (faceRestriction u f) := rfl

/-- Real-valued Hardy–Krause variation $V_{\mathrm{HK}}(f) \in [0, \infty)$ on $[0, 1]^d$. -/
@[expose] noncomputable def hardyKrauseVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (eHardyKrauseVariationCube f).toReal

theorem hardyKrauseVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationCube f = (eHardyKrauseVariationCube f).toReal := rfl

/-- Finiteness predicate $\widetilde{V}_{\mathrm{HK}}(f) < \infty$ on $[0, 1]^d$. -/
@[expose] def HasBoundedHardyKrauseVariationCube {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  eHardyKrauseVariationCube f ≠ ⊤

theorem hasBoundedHardyKrauseVariationCube_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    HasBoundedHardyKrauseVariationCube f = (eHardyKrauseVariationCube f ≠ ⊤) := rfl

@[simp, grind =] theorem hasBoundedHardyKrauseVariationCube_iff {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    HasBoundedHardyKrauseVariationCube f ↔
      ∀ u : Finset (Fin d), u.Nonempty → HasBoundedVitaliVariationCube (faceRestriction u f) := by
  rw [HasBoundedHardyKrauseVariationCube, eHardyKrauseVariationCube_def, Ne, ENNReal.sum_eq_top]
  simp [HasBoundedVitaliVariationCube]

theorem hardyKrauseVariationCube_eq_sum {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationCube f) :
    hardyKrauseVariationCube f =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
        vitaliVariationCube (faceRestriction u f) := by
  rw [hardyKrauseVariationCube_def, eHardyKrauseVariationCube_def, ENNReal.toReal_sum]
  · rfl
  · exact fun u hu ↦ (hasBoundedHardyKrauseVariationCube_iff f).mp hf u (Finset.mem_filter.mp hu).2

theorem hardyKrauseVariationCube_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ hardyKrauseVariationCube f := ENNReal.toReal_nonneg

/-- Extended Hardy–Krause variation on $[-1, 1]^d$ via affine pullback along `unitToSymmCube`. -/
@[expose] noncomputable def eHardyKrauseVariationSymmCube {d : ℕ} (g : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  eHardyKrauseVariationCube (g ∘ unitToSymmCube)

theorem eHardyKrauseVariationSymmCube_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    eHardyKrauseVariationSymmCube g = eHardyKrauseVariationCube (g ∘ unitToSymmCube) := rfl

/-- Real-valued Hardy–Krause variation on $[-1, 1]^d$. -/
@[expose] noncomputable def hardyKrauseVariationSymmCube {d : ℕ} (g : (Fin d → ℝ) → ℝ) : ℝ :=
  (eHardyKrauseVariationSymmCube g).toReal

theorem hardyKrauseVariationSymmCube_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationSymmCube g = (eHardyKrauseVariationSymmCube g).toReal := rfl

theorem hardyKrauseVariationSymmCube_eq_cube {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationSymmCube g = hardyKrauseVariationCube (g ∘ unitToSymmCube) := rfl

/-- Finiteness predicate for Hardy–Krause variation on $[-1, 1]^d$. -/
@[expose] def HasBoundedHardyKrauseVariationSymmCube {d : ℕ} (g : (Fin d → ℝ) → ℝ) : Prop :=
  eHardyKrauseVariationSymmCube g ≠ ⊤

theorem hasBoundedHardyKrauseVariationSymmCube_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    HasBoundedHardyKrauseVariationSymmCube g = (eHardyKrauseVariationSymmCube g ≠ ⊤) := rfl

@[simp, grind =] theorem hasBoundedHardyKrauseVariationSymmCube_iff {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) :
    HasBoundedHardyKrauseVariationSymmCube g ↔
      HasBoundedHardyKrauseVariationCube (g ∘ unitToSymmCube) := Iff.rfl

theorem hardyKrauseVariationSymmCube_nonneg {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    0 ≤ hardyKrauseVariationSymmCube g := ENNReal.toReal_nonneg

/-! ### 6. Seminorm Laws and Canonical Variation Evaluations -/

/-- Every constant function has zero extended Hardy–Krause variation on $[0, 1]^d$ in all
dimensions $d \in \mathbb{N}$ (including $d = 0$). -/
@[simp] theorem eHardyKrauseVariationCube_const {d : ℕ} (c : ℝ) :
    eHardyKrauseVariationCube (fun _ : Fin d → ℝ ↦ c) = 0 := by
  rw [eHardyKrauseVariationCube_def]
  exact Finset.sum_eq_zero fun u hu ↦
    eVitaliVariationCube_const (Finset.one_le_card.mpr (Finset.mem_filter.mp hu).2) c

@[simp] theorem hardyKrauseVariationCube_const {d : ℕ} (c : ℝ) :
    hardyKrauseVariationCube (fun _ : Fin d → ℝ ↦ c) = 0 := by
  rw [hardyKrauseVariationCube_def, eHardyKrauseVariationCube_const, ENNReal.toReal_zero]

theorem hasBoundedHardyKrauseVariationCube_const {d : ℕ} (c : ℝ) :
    HasBoundedHardyKrauseVariationCube (fun _ : Fin d → ℝ ↦ c) := by
  rw [HasBoundedHardyKrauseVariationCube, eHardyKrauseVariationCube_const]
  exact ENNReal.zero_ne_top

@[simp] theorem eHardyKrauseVariationSymmCube_const {d : ℕ} (c : ℝ) :
    eHardyKrauseVariationSymmCube (fun _ : Fin d → ℝ ↦ c) = 0 :=
  eHardyKrauseVariationCube_const c

@[simp] theorem hardyKrauseVariationSymmCube_const {d : ℕ} (c : ℝ) :
    hardyKrauseVariationSymmCube (fun _ : Fin d → ℝ ↦ c) = 0 :=
  hardyKrauseVariationCube_const c

theorem hasBoundedHardyKrauseVariationSymmCube_const {d : ℕ} (c : ℝ) :
    HasBoundedHardyKrauseVariationSymmCube (fun _ : Fin d → ℝ ↦ c) :=
  hasBoundedHardyKrauseVariationCube_const c

/-- Scalar homogeneity of extended Hardy–Krause variation on $[0, 1]^d$. -/
theorem eHardyKrauseVariationCube_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    eHardyKrauseVariationCube (fun x ↦ c * f x) =
      ENNReal.ofReal |c| * eHardyKrauseVariationCube f := by
  rw [eHardyKrauseVariationCube_def, eHardyKrauseVariationCube_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ eVitaliVariationCube_const_mul c (faceRestriction u f)

theorem hardyKrauseVariationCube_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationCube (fun x ↦ c * f x) = |c| * hardyKrauseVariationCube f := by
  rw [hardyKrauseVariationCube_def, eHardyKrauseVariationCube_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), hardyKrauseVariationCube_def]

theorem eHardyKrauseVariationCube_neg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    eHardyKrauseVariationCube (-f) = eHardyKrauseVariationCube f := by
  have h : (-f) = fun x ↦ (-1 : ℝ) * f x := by ext x; simp
  rw [h, eHardyKrauseVariationCube_const_mul]; simp

theorem HasBoundedHardyKrauseVariationCube.const_mul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationCube f) :
    HasBoundedHardyKrauseVariationCube (fun x ↦ c * f x) := by
  rw [HasBoundedHardyKrauseVariationCube, eHardyKrauseVariationCube_const_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

/-- Subadditivity of extended Hardy–Krause variation on $[0, 1]^d$. -/
theorem eHardyKrauseVariationCube_add_le {d : ℕ} (f g : (Fin d → ℝ) → ℝ) :
    eHardyKrauseVariationCube (f + g) ≤
      eHardyKrauseVariationCube f + eHardyKrauseVariationCube g := by
  rw [eHardyKrauseVariationCube_def, eHardyKrauseVariationCube_def, eHardyKrauseVariationCube_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦
    eVitaliVariationCube_add_le (faceRestriction u f) (faceRestriction u g)

theorem HasBoundedHardyKrauseVariationCube.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationCube f) (hg : HasBoundedHardyKrauseVariationCube g) :
    HasBoundedHardyKrauseVariationCube (f + g) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eHardyKrauseVariationCube_add_le f g)

theorem HasBoundedHardyKrauseVariationCube.sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationCube f) (hg : HasBoundedHardyKrauseVariationCube g) :
    HasBoundedHardyKrauseVariationCube (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add (by rwa [HasBoundedHardyKrauseVariationCube, eHardyKrauseVariationCube_neg])

theorem hardyKrauseVariationCube_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationCube f) (hg : HasBoundedHardyKrauseVariationCube g) :
    hardyKrauseVariationCube (f + g) ≤
      hardyKrauseVariationCube f + hardyKrauseVariationCube g := by
  rw [hardyKrauseVariationCube_def, hardyKrauseVariationCube_def, hardyKrauseVariationCube_def,
    ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
    (eHardyKrauseVariationCube_add_le f g)

theorem hardyKrauseVariationSymmCube_const_mul {d : ℕ} (c : ℝ) (g : (Fin d → ℝ) → ℝ) :
    hardyKrauseVariationSymmCube (fun y ↦ c * g y) = |c| * hardyKrauseVariationSymmCube g :=
  hardyKrauseVariationCube_const_mul c (g ∘ unitToSymmCube)

theorem HasBoundedHardyKrauseVariationSymmCube.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationSymmCube f)
    (hg : HasBoundedHardyKrauseVariationSymmCube g) :
    HasBoundedHardyKrauseVariationSymmCube (f + g) := HasBoundedHardyKrauseVariationCube.add hf hg

theorem hardyKrauseVariationSymmCube_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : HasBoundedHardyKrauseVariationSymmCube f)
    (hg : HasBoundedHardyKrauseVariationSymmCube g) :
    hardyKrauseVariationSymmCube (f + g) ≤
      hardyKrauseVariationSymmCube f + hardyKrauseVariationSymmCube g :=
  hardyKrauseVariationCube_add_le hf hg

/-- In dimension $d = 1$, `eHardyKrauseVariationCube f` coincides with `eVitaliVariationCube f`. -/
theorem eHardyKrauseVariationCube_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    eHardyKrauseVariationCube f = eVitaliVariationCube f := by
  rw [eHardyKrauseVariationCube_def]
  have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter (fun s ↦ s.Nonempty) =
      {Finset.univ} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ Finset.eq_univ_of_forall fun j ↦ Subsingleton.elim j i ▸ hi,
      fun h ↦ h ▸ ⟨0, Finset.mem_univ 0⟩⟩
  rw [hfilt, Finset.sum_singleton, eVitaliVariationCube_faceRestriction_univ]

theorem hardyKrauseVariationCube_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    hardyKrauseVariationCube f = vitaliVariationCube f := by
  rw [hardyKrauseVariationCube_def, eHardyKrauseVariationCube_fin_one, vitaliVariationCube_def]

/-- Exact 1D Hardy–Krause variation $V_{\mathrm{HK}}(x \mapsto x_0) = 1$ on $[0, 1]$. -/
@[simp] theorem hardyKrauseVariationCube_fin_one_id :
    hardyKrauseVariationCube (fun x : Fin 1 → ℝ ↦ x 0) = 1 := by
  rw [hardyKrauseVariationCube_fin_one]; simpa using vitaliVariationCube_prod_id 1

theorem hasBoundedHardyKrauseVariationCube_fin_one_id :
    HasBoundedHardyKrauseVariationCube (fun x : Fin 1 → ℝ ↦ x 0) := by
  rw [HasBoundedHardyKrauseVariationCube, eHardyKrauseVariationCube_fin_one]
  simpa using hasBoundedVitaliVariationCube_prod_id 1

/-! ### 7. Smooth Mixed-Partial Regularity and Iterated FTC Variation Bounds -/

private lemma contDiff_iteratedDeriv_snd :
    ∀ (j m : ℕ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {Φ : W × ℝ → ℝ}, j ≤ m → ContDiff ℝ m Φ →
      ContDiff ℝ ((m - j : ℕ) : ℕ∞ω) (fun p : W × ℝ ↦ iteratedDeriv j (fun u ↦ Φ (p.1, u)) p.2)
  | 0, _, _, _, _, _, _, hΦ => by simpa using hΦ
  | j + 1, m, W, _, _, Φ, hj, hΦ => by
    let Ψ : W × ℝ → ℝ := fun p ↦ fderiv ℝ Φ p (0, 1)
    have hΨ_smooth : ContDiff ℝ ((m - 1 : ℕ) : ℕ∞ω) Ψ := by
      have hfderiv : ContDiff ℝ ((m - 1 : ℕ) : ℕ∞ω) (fderiv ℝ Φ) :=
        hΦ.fderiv_right (by norm_cast; omega)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : W × ℝ)).contDiff.comp hfderiv
    have hderiv_eq : ∀ w : W, deriv (fun u : ℝ ↦ Φ (w, u)) = fun u ↦ Ψ (w, u) := by
      intro w; ext u
      have hdΦ : DifferentiableAt ℝ Φ (w, u) :=
        (hΦ.differentiable (by norm_cast; omega)).differentiableAt
      exact (hdΦ.hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u w).prodMk (hasDerivAt_id u))).deriv
    have hih := contDiff_iteratedDeriv_snd j (m - 1) (by omega) hΨ_smooth
    have hsub : m - 1 - j = m - (j + 1) := by omega
    rw [hsub] at hih
    have hfun : (fun p : W × ℝ ↦ iteratedDeriv (j + 1) (fun u ↦ Φ (p.1, u)) p.2) =
        fun p : W × ℝ ↦ iteratedDeriv j (fun u ↦ Ψ (p.1, u)) p.2 := by
      ext p; rw [iteratedDeriv_succ', hderiv_eq p.1]
    rwa [hfun]

/-- Parametric smoothness of `QMC.mixedPartialDeriv`: if $F \in C^k(E \times \mathbb{R}^d)$ and
$\sum_i \nu_i \le k$, then $(p, x) \mapsto \partial_x^\nu F(p, x)$ is $C^{k - \sum_i \nu_i}$. -/
theorem contDiff_mixedPartialDeriv_param :
    ∀ {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {k : ℕ} (ν : Fin d → ℕ) {F : E × (Fin d → ℝ) → ℝ},
      (∑ i : Fin d, ν i) ≤ k → ContDiff ℝ k F →
      ContDiff ℝ ((k - ∑ i : Fin d, ν i : ℕ) : ℕ∞ω)
        (fun p : E × (Fin d → ℝ) ↦ QMC.mixedPartialDeriv ν (fun x ↦ F (p.1, x)) p.2)
  | 0, _, _, _, _, _, _, _, hF => by simpa [QMC.mixedPartialDeriv_zero_dim] using hF
  | d + 1, E, _, _, k, ν, F, hν, hF => by
    rw [Fin.sum_univ_succ] at hν
    let F' : (E × ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ F (q.1.1, Fin.cons q.1.2 q.2)
    have hF'_smooth : ContDiff ℝ k F' := by
      have hmap : ContDiff ℝ (k : ℕ∞ω)
          (fun q : (E × ℝ) × (Fin d → ℝ) ↦ (q.1.1, (Fin.cons q.1.2 q.2 : Fin (d + 1) → ℝ))) := by
        refine (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun i ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact contDiff_snd.comp contDiff_fst
        · exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp contDiff_snd
      exact hF.comp hmap
    have htail_le : (∑ j : Fin d, Fin.tail ν j) ≤ k := by
      simpa [Fin.tail] using le_trans (Nat.le_add_left _ _) hν
    have hH := contDiff_mixedPartialDeriv_param (Fin.tail ν) htail_le hF'_smooth
    set m : ℕ := k - ∑ j : Fin d, Fin.tail ν j
    let Φ : (E × (Fin d → ℝ)) × ℝ → ℝ :=
      fun r ↦ QMC.mixedPartialDeriv (Fin.tail ν) (fun y ↦ F (r.1.1, Fin.cons r.2 y)) r.1.2
    have hΦ : ContDiff ℝ m Φ :=
      hH.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst))
    have hν0 : ν 0 ≤ m := by dsimp [m]; simp only [Fin.tail]; omega
    have hiter := contDiff_iteratedDeriv_snd (ν 0) m hν0 hΦ
    have hproj : ContDiff ℝ ((m - ν 0 : ℕ) : ℕ∞ω)
        (fun p : E × (Fin (d + 1) → ℝ) ↦ ((p.1, Fin.tail p.2), p.2 0)) :=
      (contDiff_fst.prodMk (contDiff_pi.mpr fun j : Fin d ↦
        (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) j.succ).comp contDiff_snd)).prodMk
        ((contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) 0).comp contDiff_snd)
    have hsub : m - ν 0 = k - (ν 0 + ∑ j : Fin d, ν j.succ) := by
      dsimp [m]; simp only [Fin.tail]; omega
    rw [Fin.sum_univ_succ, ← hsub]
    exact hiter.comp hproj

/-- Every $C^d$ function $f : \mathbb{R}^d \to \mathbb{R}$ satisfies `QMC.IsMixedSmooth 1 f` on
$[0, 1]^d$. -/
theorem isMixedSmooth_one_of_contDiff :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ d f → QMC.IsMixedSmooth 1 f
  | 0, _, _ => trivial
  | s + 1, f, hf => by
    have hF : ContDiff ℝ (s + 1) (fun p : Unit × (Fin (s + 1) → ℝ) ↦ f p.2) :=
      hf.comp contDiff_snd
    have hunit : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : Fin (s + 1) → ℝ ↦ ((), x)) :=
      (contDiff_const (c := ())).prodMk contDiff_id
    refine ⟨fun ν hν ↦ ?_, fun j ν' hj hν' y _ t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hsum : (∑ i : Fin (s + 1), ν i) ≤ s + 1 :=
        (Finset.sum_le_sum fun i _ ↦ hν i).trans (by simp)
      exact ((contDiff_mixedPartialDeriv_param ν hsum hF).comp
        (hunit.of_le le_top)).continuous.continuousOn
    · obtain rfl : j = 0 := by omega
      have hsum : (∑ i : Fin (s + 1), Fin.cons 0 ν' i) ≤ s := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
        exact (Finset.sum_le_sum fun i _ ↦ hν' i).trans (by simp)
      have hc1 : ContDiff ℝ ((s + 1 - ∑ i : Fin (s + 1), Fin.cons 0 ν' i : ℕ) : ℕ∞ω)
          (fun x : Fin (s + 1) → ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 ν') f x) :=
        (contDiff_mixedPartialDeriv_param (Fin.cons 0 ν') (hsum.trans (Nat.le_succ s)) hF).comp
          (hunit.of_le le_top)
      have hline : ContDiff ℝ 1
          (fun u : ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 ν') f (Fin.cons u y)) := by
        have h1 : (1 : ℕ∞ω) ≤ ((s + 1 - ∑ i : Fin (s + 1), Fin.cons 0 ν' i : ℕ) : ℕ∞ω) := by
          norm_cast; omega
        have hcons : ContDiff ℝ 1 (fun u : ℝ ↦ (Fin.cons u y : Fin (s + 1) → ℝ)) :=
          contDiff_pi.mpr fun i ↦ Fin.cases contDiff_id (fun _ ↦ contDiff_const) i
        exact (hc1.of_le h1).comp hcons
      have hd : HasDerivAt
          (fun u : ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 ν') f (Fin.cons u y))
          (deriv (fun u : ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 ν') f (Fin.cons u y)) t) t :=
        (hline.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have heq : deriv (fun u : ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 ν') f (Fin.cons u y)) t =
          QMC.mixedPartialDeriv (Fin.cons 1 ν') f (Fin.cons t y) := by
        simp [QMC.mixedPartialDeriv_cons, iteratedDeriv_one]
      rwa [heq] at hd
    · have hcons : ContDiff ℝ (s + 1) (fun y : Fin s → ℝ ↦ (Fin.cons t y : Fin (s + 1) → ℝ)) := by
        refine contDiff_pi.mpr fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact contDiff_const
        · exact contDiff_apply ℝ (fun _ : Fin s ↦ ℝ) j
      exact isMixedSmooth_one_of_contDiff ((hf.comp hcons).of_le (by norm_cast; omega))

private lemma setIntegral_closedBox_succ_swap {s : ℕ} (a b : Fin (s + 1) → ℝ)
    (hab : ∀ i, a i ≤ b i) {G : (Fin (s + 1) → ℝ) → ℝ}
    (hG : ContinuousOn G (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i))) :
    ∫ x in (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)), G x =
      ∫ y in (Set.pi Set.univ fun j : Fin s ↦ Set.Icc (a j.succ) (b j.succ)),
        ∫ t in a 0..b 0, G (Fin.cons t y) := by
  let B := Set.pi Set.univ fun i : Fin (s + 1) ↦ Set.Icc (a i) (b i)
  let B' := Set.pi Set.univ fun j : Fin s ↦ Set.Icc (a j.succ) (b j.succ)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB'_comp : IsCompact B' := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hG_int : IntegrableOn G B volume := hG.integrableOn_compact hB_comp
  have hmp : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0) volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0) ⁻¹'
      (Set.Icc (a 0) (b 0) ×ˢ B') = B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, B, B', Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
  have heq : ∫ x in B, G x =
      ∫ p in Set.Icc (a 0) (b 0) ×ˢ B', G (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding
      (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2)) (Set.Icc (a 0) (b 0) ×ˢ B')
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun (by rw [hpre]; exact hB_comp.measurableSet)
      fun x _ ↦ ?_
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))
      (Set.Icc (a 0) (b 0) ×ˢ B') (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding, hpre]
    refine hG_int.congr_fun (fun x _ ↦ ?_) hB_comp.measurableSet
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  have hint_swap : IntegrableOn (fun p : (Fin s → ℝ) × ℝ ↦ G (Fin.cons p.2 p.1))
      (B' ×ˢ Set.Icc (a 0) (b 0)) (volume.prod volume) := by
    have hsw : MeasureTheory.MeasurePreserving (Prod.swap : (Fin s → ℝ) × ℝ → ℝ × (Fin s → ℝ))
        (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.Measure.measurePreserving_swap
    have h1 := (hsw.integrableOn_comp_preimage
      (MeasurableEquiv.prodComm (α := Fin s → ℝ) (β := ℝ)).measurableEmbedding
      (s := Set.Icc (a 0) (b 0) ×ˢ B')
      (f := fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))).2 hint_prod
    simpa [Set.preimage_swap_prod, Function.comp_def] using h1
  rw [heq, ← MeasureTheory.setIntegral_prod_swap (s := Set.Icc (a 0) (b 0)) (t := B')
    (f := fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))]
  simpa only [Prod.fst_swap, Prod.snd_swap] using
    (MeasureTheory.setIntegral_prod _ hint_swap).trans <|
      MeasureTheory.setIntegral_congr_fun hB'_comp.measurableSet fun _ _ ↦ by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab 0)]

/-- **Iterated Fundamental Theorem of Calculus for `boxAltDiff`**: if $f$ is mixed $C^1$ smooth on
$[0, 1]^d$, then for any $[\mathbf{a}, \mathbf{b}] \subseteq [0, 1]^d$ ($a_i \le b_i$),
$\Delta(f; \mathbf{a}, \mathbf{b}) =
\int_{[\mathbf{a}, \mathbf{b}]} \partial^{\mathbf{1}} f(x)\,dx$. -/
theorem boxAltDiff_eq_setIntegral :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ}, QMC.IsMixedSmooth 1 f →
      ∀ {a b : Fin d → ℝ}, a ∈ QMC.unitCube d → b ∈ QMC.unitCube d → (∀ i, a i ≤ b i) →
        boxAltDiff f a b =
          ∫ x in (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)),
            QMC.mixedPartialDeriv (fun _ ↦ 1) f x
  | 0, f, _, a, b, _, _, _ => by
    have huniv : (Set.pi Set.univ fun i : Fin 0 ↦ Set.Icc (a i) (b i)) = QMC.unitCube 0 := by
      ext x; simp [QMC.unitCube_def]
    rw [boxAltDiff_zero_dim, huniv, QMC.setIntegral_unitCube_zero, QMC.mixedPartialDeriv_zero_dim]
  | s + 1, f, hf, a, b, ha, hb, hab => by
    let B := Set.pi Set.univ fun i : Fin (s + 1) ↦ Set.Icc (a i) (b i)
    let B' := Set.pi Set.univ fun j : Fin s ↦ Set.Icc (a j.succ) (b j.succ)
    have hB_sub : B ⊆ QMC.unitCube (s + 1) := fun x hx i _ ↦
      ⟨(mem_unitCube.mp ha i).1.trans (hx i (Set.mem_univ i)).1,
        (hx i (Set.mem_univ i)).2.trans (mem_unitCube.mp hb i).2⟩
    have hB'_sub : B' ⊆ QMC.unitCube s := fun y hy ↦ mem_unitCube.mpr fun j ↦
      ⟨(mem_unitCube.mp ha j.succ).1.trans (hy j (Set.mem_univ j)).1,
        (hy j (Set.mem_univ j)).2.trans (mem_unitCube.mp hb j.succ).2⟩
    have ha0 : a 0 ∈ Set.Icc (0 : ℝ) 1 := mem_unitCube.mp ha 0
    have hb0 : b 0 ∈ Set.Icc (0 : ℝ) 1 := mem_unitCube.mp hb 0
    have hatail : Fin.tail a ∈ QMC.unitCube s := mem_unitCube.mpr fun j ↦ mem_unitCube.mp ha j.succ
    have hbtail : Fin.tail b ∈ QMC.unitCube s := mem_unitCube.mpr fun j ↦ mem_unitCube.mp hb j.succ
    rw [boxAltDiff_succ,
      boxAltDiff_eq_setIntegral (hf.2.2 (b 0) hb0) hatail hbtail (fun j ↦ hab j.succ),
      boxAltDiff_eq_setIntegral (hf.2.2 (a 0) ha0) hatail hbtail (fun j ↦ hab j.succ)]
    have hB'_comp : IsCompact B' := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hG_cont : ContinuousOn (QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f)
        (QMC.unitCube (s + 1)) :=
      hf.1 _ (fun i ↦ Fin.cases (Nat.zero_le 1) (fun _ ↦ le_rfl) i)
    have hD_cont : ContinuousOn (QMC.mixedPartialDeriv (fun _ ↦ 1) f) (QMC.unitCube (s + 1)) :=
      hf.1 _ (fun _ ↦ le_rfl)
    have hslice_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IntegrableOn (fun y : Fin s → ℝ ↦
          QMC.mixedPartialDeriv (fun _ ↦ 1) (fun z ↦ f (Fin.cons t z)) y) B' volume := by
      intro t ht
      have hc : ContinuousOn
          (fun y : Fin s → ℝ ↦ QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f (Fin.cons t y))
          B' :=
        hG_cont.comp (QMC.continuous_finCons continuous_const continuous_id).continuousOn
          fun y hy ↦ QMC.cons_mem_unitCube ht (hB'_sub hy)
      refine (hc.integrableOn_compact hB'_comp).congr_fun (fun _ _ ↦ ?_) hB'_comp.measurableSet
      simp [QMC.mixedPartialDeriv_cons]
    change (∫ y in B', QMC.mixedPartialDeriv (fun _ ↦ 1) (fun z ↦ f (Fin.cons (b 0) z)) y) -
        (∫ y in B', QMC.mixedPartialDeriv (fun _ ↦ 1) (fun z ↦ f (Fin.cons (a 0) z)) y) =
      ∫ x in B, QMC.mixedPartialDeriv (fun _ ↦ 1) f x
    rw [← MeasureTheory.integral_sub (hslice_int (b 0) hb0) (hslice_int (a 0) ha0),
      setIntegral_closedBox_succ_swap a b hab (hD_cont.mono hB_sub)]
    refine MeasureTheory.setIntegral_congr_fun hB'_comp.measurableSet fun y hy ↦ ?_
    have hy_cube : y ∈ QMC.unitCube s := hB'_sub hy
    have hftc : ∫ t in a 0..b 0, QMC.mixedPartialDeriv (fun _ ↦ 1) f (Fin.cons t y) =
        QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f (Fin.cons (b 0) y) -
          QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f (Fin.cons (a 0) y) := by
      have h1 : ContinuousOn
          (fun u ↦ QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f (Fin.cons u y))
          (Set.Icc (a 0) (b 0)) :=
        hG_cont.comp (QMC.continuous_finCons continuous_id continuous_const).continuousOn
          fun _ hu ↦ QMC.cons_mem_unitCube ⟨ha0.1.trans hu.1, hu.2.trans hb0.2⟩ hy_cube
      have h2 : ∀ t ∈ Set.Ioo (a 0) (b 0),
          HasDerivAt (fun u ↦ QMC.mixedPartialDeriv (Fin.cons 0 (fun _ ↦ 1)) f (Fin.cons u y))
            (QMC.mixedPartialDeriv (fun _ ↦ 1) f (Fin.cons t y)) t := by
        intro t ht
        have hcons1 : Fin.cons 1 (fun _ : Fin s ↦ (1 : ℕ)) = (fun _ : Fin (s + 1) ↦ 1) := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        simpa [hcons1] using hf.2.1 0 (fun _ ↦ 1) zero_lt_one (fun _ ↦ le_rfl) y hy_cube t
          ⟨ha0.1.trans_lt ht.1, ht.2.trans_le hb0.2⟩
      have h3 : IntervalIntegrable
          (fun t ↦ QMC.mixedPartialDeriv (fun _ ↦ 1) f (Fin.cons t y)) volume (a 0) (b 0) := by
        have hc : ContinuousOn (fun t ↦ QMC.mixedPartialDeriv (fun _ ↦ 1) f (Fin.cons t y))
            (Set.uIcc (a 0) (b 0)) := by
          rw [Set.uIcc_of_le (hab 0)]
          exact hD_cont.comp (QMC.continuous_finCons continuous_id continuous_const).continuousOn
            fun _ hu ↦ QMC.cons_mem_unitCube ⟨ha0.1.trans hu.1, hu.2.trans hb0.2⟩ hy_cube
        exact hc.intervalIntegrable
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab 0) h1 h2 h3
    rw [hftc]; simp [QMC.mixedPartialDeriv_cons]

private lemma ae_eq_pi_Ico_Icc {d : ℕ} (a b : Fin d → ℝ) :
    (Set.pi Set.univ (fun i ↦ Set.Ico (a i) (b i)) : Set (Fin d → ℝ)) =ᵐ[volume]
      Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) := by
  let S₀ := Set.pi Set.univ fun i : Fin d ↦ Set.Ico (a i) (b i)
  let S₁ := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)
  have hsub : S₀ ⊆ S₁ := fun x hx i _ ↦ Set.Ico_subset_Icc_self (hx i (Set.mem_univ i))
  have hvol₀ : volume S₀ = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
    rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Ico
  have hvol₁ : volume S₁ = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
    rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc
  have hfin : volume S₁ ≠ ⊤ := by
    rw [hvol₁]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  exact MeasureTheory.ae_eq_of_subset_of_measure_ge hsub (by rw [hvol₀, hvol₁])
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet hfin

/-- Mixed $C^1$ smoothness on $[0, 1]^d$ implies bounded Vitali variation and the mixed-derivative
$L^1$ bound $V_{\mathrm{Vitali}}(f) \le \int_{[0, 1]^d} |\partial^{\mathbf{1}} f(x)|\,dx$. -/
theorem eVitaliVariationCube_le_of_isMixedSmooth {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth 1 f) :
    eVitaliVariationCube f ≤
      ENNReal.ofReal (∫ x in QMC.unitCube d, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x|) := by
  have hcont : ContinuousOn (fun x ↦ |QMC.mixedPartialDeriv (fun _ ↦ 1) f x|)
      (QMC.unitCube d) := by
    cases d with
    | zero => exact continuous_of_discreteTopology.continuousOn
    | succ _ => exact continuous_abs.comp_continuousOn (hf.1 _ (fun _ ↦ le_rfl))
  have hint : IntegrableOn (fun x ↦ |QMC.mixedPartialDeriv (fun _ ↦ 1) f x|)
      (QMC.unitCube d) volume :=
    hcont.integrableOn_compact (QMC.isCompact_unitCube d)
  refine eVitaliVariationCube_le_of_forall_gridVitaliSum_le fun G ↦ ?_
  rw [gridVitaliSum_def]
  let halfCell (idx : ∀ i : Fin d, Fin ((G i).len + 1)) : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Ico (cellLower G idx i) (cellUpper G idx i)
  have hcell_sub : ∀ idx, halfCell idx ⊆ QMC.unitCube d := fun idx x hx ↦
    mem_unitCube.mpr fun i ↦
      ⟨((G i).pts_nonneg _).trans (hx i (Set.mem_univ i)).1,
        (hx i (Set.mem_univ i)).2.le.trans ((G i).pts_le_one _)⟩
  have hcell_le : ∀ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
      |boxAltDiff f (cellLower G idx) (cellUpper G idx)| ≤
        ∫ x in halfCell idx, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| := by
    intro idx
    rw [boxAltDiff_eq_setIntegral hf (cellLower_mem_unitCube G idx)
      (cellUpper_mem_unitCube G idx) (cellLower_le_cellUpper G idx)]
    calc |∫ x in (Set.pi Set.univ fun i ↦ Set.Icc (cellLower G idx i) (cellUpper G idx i)),
            QMC.mixedPartialDeriv (fun _ ↦ 1) f x|
        ≤ ∫ x in (Set.pi Set.univ fun i ↦ Set.Icc (cellLower G idx i) (cellUpper G idx i)),
            |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (QMC.mixedPartialDeriv (fun _ ↦ 1) f)
      _ = ∫ x in halfCell idx, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| :=
          (MeasureTheory.setIntegral_congr_set
            (ae_eq_pi_Ico_Icc (cellLower G idx) (cellUpper G idx))).symm
  have hdisj : Pairwise (Function.onFun Disjoint halfCell) := by
    intro idx₁ idx₂ hne
    obtain ⟨i, hi⟩ : ∃ i, idx₁ i ≠ idx₂ i := by
      by_contra h; push Not at h; exact hne (funext h)
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 := hx₁ i (Set.mem_univ i); have h2 := hx₂ i (Set.mem_univ i)
    simp only [cellLower_apply, cellUpper_apply, Set.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (G i).pts (idx₁ i).succ ≤ (G i).pts (idx₂ i).castSucc :=
        (G i).strictMono_pts.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith
    · have hle : (G i).pts (idx₂ i).succ ≤ (G i).pts (idx₁ i).castSucc :=
        (G i).strictMono_pts.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith
  have hunion_sub : (⋃ idx, halfCell idx) ⊆ QMC.unitCube d :=
    Set.iUnion_subset hcell_sub
  calc ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
          |boxAltDiff f (cellLower G idx) (cellUpper G idx)|
      ≤ ∑ idx : (∀ i : Fin d, Fin ((G i).len + 1)),
          ∫ x in halfCell idx, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| :=
        Finset.sum_le_sum fun idx _ ↦ hcell_le idx
    _ = ∫ x in (⋃ idx, halfCell idx), |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| :=
        (MeasureTheory.integral_iUnion_fintype
          (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hdisj
          (fun idx ↦ hint.mono_set (hcell_sub idx))).symm
    _ ≤ ∫ x in QMC.unitCube d, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| :=
        MeasureTheory.setIntegral_mono_set hint
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hunion_sub)

theorem hasBoundedVitaliVariationCube_of_isMixedSmooth {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth 1 f) : HasBoundedVitaliVariationCube f :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVitaliVariationCube_le_of_isMixedSmooth hf)

theorem vitaliVariationCube_le_of_isMixedSmooth {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth 1 f) :
    vitaliVariationCube f ≤ ∫ x in QMC.unitCube d, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| := by
  have hnn : 0 ≤ ∫ x in QMC.unitCube d, |QMC.mixedPartialDeriv (fun _ ↦ 1) f x| :=
    MeasureTheory.setIntegral_nonneg (QMC.measurableSet_unitCube d) fun _ _ ↦ abs_nonneg _
  rw [vitaliVariationCube_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eVitaliVariationCube_le_of_isMixedSmooth hf)

/-- Mixed $C^1$ smoothness of every nonempty face restriction implies bounded Hardy–Krause
variation on $[0, 1]^d$. -/
theorem hasBoundedHardyKrauseVariationCube_of_isMixedSmooth_face {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ u : Finset (Fin d), u.Nonempty → QMC.IsMixedSmooth 1 (faceRestriction u f)) :
    HasBoundedHardyKrauseVariationCube f := by
  rw [hasBoundedHardyKrauseVariationCube_iff]
  exact fun u hu ↦ hasBoundedVitaliVariationCube_of_isMixedSmooth (hf u hu)

/-- Smooth mixed-partial $L^1$ bound for `hardyKrauseVariationCube` under facewise mixed $C^1$
smoothness. -/
theorem hardyKrauseVariationCube_le_of_isMixedSmooth_face {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ u : Finset (Fin d), u.Nonempty → QMC.IsMixedSmooth 1 (faceRestriction u f)) :
    hardyKrauseVariationCube f ≤
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
        ∫ x in QMC.unitCube u.card,
          |QMC.mixedPartialDeriv (fun _ ↦ 1) (faceRestriction u f) x| := by
  rw [hardyKrauseVariationCube_eq_sum
    (hasBoundedHardyKrauseVariationCube_of_isMixedSmooth_face hf)]
  exact Finset.sum_le_sum fun u hu ↦
    vitaliVariationCube_le_of_isMixedSmooth (hf u (Finset.mem_filter.mp hu).2)

/-- Every $C^d$ function $f : \mathbb{R}^d \to \mathbb{R}$ has bounded Hardy–Krause variation on
$[0, 1]^d$. -/
theorem hasBoundedHardyKrauseVariationCube_of_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ d f) : HasBoundedHardyKrauseVariationCube f :=
  hasBoundedHardyKrauseVariationCube_of_isMixedSmooth_face fun u _ ↦
    isMixedSmooth_one_of_contDiff (contDiff_faceRestriction u hf)

/-- Smooth mixed-partial $L^1$ bound for `hardyKrauseVariationCube` of any $C^d$ function
$f : \mathbb{R}^d \to \mathbb{R}$. -/
theorem hardyKrauseVariationCube_le_of_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ d f) :
    hardyKrauseVariationCube f ≤
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
        ∫ x in QMC.unitCube u.card,
          |QMC.mixedPartialDeriv (fun _ ↦ 1) (faceRestriction u f) x| :=
  hardyKrauseVariationCube_le_of_isMixedSmooth_face fun u _ ↦
    isMixedSmooth_one_of_contDiff (contDiff_faceRestriction u hf)

/-- Every $C^d$ function $g : \mathbb{R}^d \to \mathbb{R}$ has bounded Hardy–Krause variation on
the symmetric cube $[-1, 1]^d$. -/
theorem hasBoundedHardyKrauseVariationSymmCube_of_contDiff {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ d g) : HasBoundedHardyKrauseVariationSymmCube g :=
  hasBoundedHardyKrauseVariationCube_of_contDiff (hg.comp contDiff_unitToSymmCube)

/-- Smooth mixed-partial $L^1$ bound for `hardyKrauseVariationSymmCube` of any $C^d$ function
$g : \mathbb{R}^d \to \mathbb{R}$. -/
theorem hardyKrauseVariationSymmCube_le_of_contDiff {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ d g) :
    hardyKrauseVariationSymmCube g ≤
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
        ∫ x in QMC.unitCube u.card,
          |QMC.mixedPartialDeriv (fun _ ↦ 1) (faceRestriction u (g ∘ unitToSymmCube)) x| :=
  hardyKrauseVariationCube_le_of_contDiff (hg.comp contDiff_unitToSymmCube)

end NumericalAnalysis
