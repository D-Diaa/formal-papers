module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatioCore1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Simplex Discretization and Explicit Variational Lower Bounds

Continuous-to-discrete approximation bridge for the Maynard-Tao variational supremum
`M_k = maynardSup k` on `Δ_k = {t ∈ [0, ∞)^k : ∑ i, t i ≤ 1}`, plus explicit unconditional
lower bounds on `M_50`, `M_1000`, and `M_k` for `k ≥ ⌈10^5 m^2 exp(4m)⌉` (standard Lean axioms).

## Main definitions & results

- `discreteSimplex`, `discreteIntegralI`, `discreteIntegralJ`, `gridStepFn`, `IsSymmetricGridTable`.
- `simplexIntegralI_gridStepFn`, `simplexIntegralJ_gridStepFn`: exact step-function integration.
- `exists_symmetric_grid_table_of_lt_maynardSup`: symmetric grid table achieving ratio `> λ`.
- `maynardSup_fifty_gt_three` (`3 < M_50`), `maynardSup_thousand_gt_four` (`4 < M_1000`), and
  `maynardSup_gt_four_mul_of_ge` (`4 m < M_k` for `m ≥ 1`, `k ≥ ⌈10^5 m^2 exp(4m)⌉`).

## References

- J. Maynard, *Small gaps between primes*, Ann. of Math. **181** (2015), 383–413,
  DOI `10.4007/annals.2015.181.1.7`.
- D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*,
  Res. Math. Sci. **1** (2014), Article 12, DOI `10.1186/s40687-014-0012-7`.
-/

public section

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.SimplexDiscretization

open MeasureTheory PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio

/-! ### Discrete Simplex, Grid Functionals, and Symmetric Grid Tables -/

/-- The discrete `k`-simplex `{a ∈ {0, ..., A - 1}^k : ∑ i, (a i + 1) ≤ A}`. -/
def discreteSimplex (k A : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range A)).filter (fun a => ∑ i : Fin k, (a i + 1) ≤ A)

/-- Definitional unfolding lemma for `discreteSimplex`. -/
theorem discreteSimplex_def (k A : ℕ) : discreteSimplex k A =
    (Fintype.piFinset (fun _ : Fin k => Finset.range A)).filter
      (fun a => ∑ i : Fin k, (a i + 1) ≤ A) := by rfl

/-- Membership characterization for `discreteSimplex`. -/
theorem mem_discreteSimplex_iff {k A : ℕ} {a : Fin k → ℕ} :
    a ∈ discreteSimplex k A ↔ (∀ i : Fin k, a i < A) ∧ ∑ i : Fin k, (a i + 1) ≤ A := by
  simp only [discreteSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]

/-- For `k ≥ 1`, the resolution-`0` discrete simplex is empty. -/
@[simp, grind =] theorem discreteSimplex_zero_right (k : ℕ) : discreteSimplex (k + 1) 0 = ∅ := by
  ext a; simp only [mem_discreteSimplex_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun h => absurd (h 0) (Nat.not_lt_zero _)

/-- The discrete `L^2` simplex quadratic form `A^(-k) ∑_{a ∈ discreteSimplex k A} c(a)^2`. -/
noncomputable def discreteIntegralI (k A : ℕ) (c : (Fin k → ℕ) → ℝ) : ℝ :=
  ((A : ℝ) ^ k)⁻¹ * ∑ a ∈ discreteSimplex k A, (c a) ^ 2

/-- Definitional unfolding lemma for `discreteIntegralI`. -/
theorem discreteIntegralI_def (k A : ℕ) (c : (Fin k → ℕ) → ℝ) :
    discreteIntegralI k A c = ((A : ℝ) ^ k)⁻¹ * ∑ a ∈ discreteSimplex k A, (c a) ^ 2 := by rfl

/-- The discrete `L^2` quadratic form vanishes on the zero table. -/
@[simp, grind =] theorem discreteIntegralI_zero (k A : ℕ) : discreteIntegralI k A 0 = 0 := by
  simp [discreteIntegralI_def]

/-- Nonnegativity of `discreteIntegralI`. -/
theorem discreteIntegralI_nonneg (k A : ℕ) (c : (Fin k → ℕ) → ℝ) :
    0 ≤ discreteIntegralI k A c := by
  rw [discreteIntegralI_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg A) k))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Discrete marginal `L^2` form `A^(-(d+2)) ∑_{a'} (∑_{r₀ < A} c(Fin.snoc a' r₀))^2`. -/
noncomputable def discreteIntegralJ (d A : ℕ) (c : (Fin (d + 1) → ℕ) → ℝ) : ℝ :=
  ((A : ℝ) ^ (d + 2))⁻¹ * ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
    (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2

/-- Definitional unfolding lemma for `discreteIntegralJ`. -/
theorem discreteIntegralJ_def (d A : ℕ) (c : (Fin (d + 1) → ℕ) → ℝ) : discreteIntegralJ d A c =
    ((A : ℝ) ^ (d + 2))⁻¹ * ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
      (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2 := by rfl

/-- The discrete marginal quadratic form vanishes on the zero table. -/
@[simp, grind =] theorem discreteIntegralJ_zero (d A : ℕ) : discreteIntegralJ d A 0 = 0 := by
  simp [discreteIntegralJ_def]

/-- Nonnegativity of `discreteIntegralJ`. -/
theorem discreteIntegralJ_nonneg (d A : ℕ) (c : (Fin (d + 1) → ℕ) → ℝ) :
    0 ≤ discreteIntegralJ d A c := by
  rw [discreteIntegralJ_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg A) (d + 2)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Piecewise-constant step function on `ℝ^k` induced by a grid table `c` at resolution `A`. -/
noncomputable def gridStepFn (k A : ℕ) (c : (Fin k → ℕ) → ℝ) (t : Fin k → ℝ) : ℝ :=
  if ∀ i : Fin k, 0 ≤ t i then c (fun i => ⌊(A : ℝ) * t i⌋₊) else 0

/-- Definitional unfolding lemma for `gridStepFn`. -/
theorem gridStepFn_def (k A : ℕ) (c : (Fin k → ℕ) → ℝ) (t : Fin k → ℝ) : gridStepFn k A c t =
    if ∀ i : Fin k, 0 ≤ t i then c (fun i => ⌊(A : ℝ) * t i⌋₊) else 0 := by rfl

/-- The step function associated with the zero table vanishes identically. -/
@[simp, grind =] theorem gridStepFn_zero (k A : ℕ) (t : Fin k → ℝ) : gridStepFn k A 0 t = 0 := by
  simp [gridStepFn_def]

/-- A symmetric `[0, 1]`-valued grid table supported on `discreteSimplex k A`. -/
def IsSymmetricGridTable (k A : ℕ) (c : (Fin k → ℕ) → ℝ) : Prop :=
  (∀ a, 0 ≤ c a ∧ c a ≤ 1) ∧ (∀ a, a ∉ discreteSimplex k A → c a = 0) ∧
    (∀ σ : Equiv.Perm (Fin k), ∀ a, c (a ∘ σ) = c a)

/-- Definitional unfolding lemma for `IsSymmetricGridTable`. -/
theorem isSymmetricGridTable_def (k A : ℕ) (c : (Fin k → ℕ) → ℝ) : IsSymmetricGridTable k A c ↔
    (∀ a, 0 ≤ c a ∧ c a ≤ 1) ∧ (∀ a, a ∉ discreteSimplex k A → c a = 0) ∧
      (∀ σ : Equiv.Perm (Fin k), ∀ a, c (a ∘ σ) = c a) := Iff.rfl

/-- The zero table is a symmetric grid table for every `k` and `A`. -/
@[simp] theorem isSymmetricGridTable_zero (k A : ℕ) : IsSymmetricGridTable k A 0 :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Private Helpers for Simplex Geometry and Upstream Functional APIs -/

private lemma mem_std_iff {k : ℕ} {t : Fin k → ℝ} :
    t ∈ standardSimplex k ↔ (∀ i : Fin k, 0 ≤ t i) ∧ ∑ i : Fin k, t i ≤ 1 := Iff.rfl

private lemma mem_slc_iff {k : ℕ} {m : Fin k} {x : {i : Fin k // i ≠ m} → ℝ} :
    x ∈ sliceSimplex k m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

private lemma ins_self {k : ℕ} (m : Fin k) (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ) :
    insertCoord m x u m = u := by
  change (if h : m = m then u else x ⟨m, h⟩) = u; rw [dite_eq_left_iff]; exact fun h => absurd rfl h

private lemma ins_ne {k : ℕ} {m i : Fin k} (h : i ≠ m) (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ) :
    insertCoord m x u i = x ⟨i, h⟩ := by
  change (if h' : i = m then u else x ⟨i, h'⟩) = x ⟨i, h⟩; split_ifs with h'
  · exact absurd h' h
  · rfl

private lemma simplexI_eq (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    simplexIntegralI k F = ∫ t in standardSimplex k, (F t) ^ 2 := rfl

private lemma simplexMar_eq (k : ℕ) (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (x : {i : Fin k // i ≠ m} → ℝ) :
    simplexMarginal k m F x = ∫ u in (0 : ℝ)..(1 - ∑ i, x i), F (insertCoord m x u) := rfl

private lemma simplexJ_eq (k : ℕ) (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    simplexIntegralJ k m F = ∫ x in sliceSimplex k m, (simplexMarginal k m F x) ^ 2 := rfl

private lemma simplexR_eq (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    simplexRatio k F = (∑ m : Fin k, simplexIntegralJ k m F) / simplexIntegralI k F := rfl

private lemma factorNS_eq (T : ℝ) (g : ℝ → ℝ) :
    factorNormSq T g = ∫ t in (0 : ℝ)..T, (g t) ^ 2 := rfl

private lemma factorMn_eq (T : ℝ) (g : ℝ → ℝ) :
    factorMean T g = (∫ t in (0 : ℝ)..T, t * (g t) ^ 2) / factorNormSq T g := rfl

private lemma factorVr_eq (T : ℝ) (g : ℝ → ℝ) :
    factorVar T g = (∫ t in (0 : ℝ)..T, (t - factorMean T g) ^ 2 * (g t) ^ 2) / factorNormSq T g :=
  rfl

private lemma maynardG_inv {A T t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) :
    maynardG A T t = (1 + A * t)⁻¹ := ite_eq_left_iff.mpr fun h => absurd ⟨h0, hT⟩ h

private lemma abs_le_nn {a b : ℝ} (h0 : 0 ≤ a) (hb : a ≤ b) : |a| ≤ b :=
  (abs_of_nonneg h0).trans_le hb

private lemma meas_abs_sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => |f x - g x|) :=
  continuous_abs.measurable.comp (hf.sub hg)

private lemma ins_sum {k : ℕ} (m : Fin k) (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ) :
    ∑ i : Fin k, insertCoord m x u i = u + ∑ i, x i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (insertCoord m x u) m, ins_self]
  exact congrArg (u + ·) (Finset.sum_congr rfl fun i _ => ins_ne i.2 x u)

private lemma ins_mem_std {k : ℕ} {m : Fin k} {x : {i : Fin k // i ≠ m} → ℝ}
    (hx : x ∈ sliceSimplex k m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - ∑ i, x i) :
    insertCoord m x u ∈ standardSimplex k := by
  refine ⟨fun i => ?_, by rw [ins_sum]; linarith⟩
  by_cases h : i = m
  · subst h; rw [ins_self]; exact hu0
  · rw [ins_ne h]; exact (mem_slc_iff.mp hx).1 ⟨i, h⟩

private lemma perm_std_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : Fin k → ℝ) :
    t ∘ σ ∈ standardSimplex k ↔ t ∈ standardSimplex k := by
  simp only [mem_std_iff, Function.comp_apply]
  rw [Fintype.sum_equiv σ (fun i => t (σ i)) t fun _ => rfl]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => by simpa using h1 (σ.symm i), h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => h1 (σ i), h2⟩⟩

private lemma perm_disc_iff {k A : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k → ℕ) :
    a ∘ σ ∈ discreteSimplex k A ↔ a ∈ discreteSimplex k A := by
  simp only [mem_discreteSimplex_iff, Function.comp_apply]
  rw [Fintype.sum_equiv σ (fun i => a (σ i) + 1) (fun i => a i + 1) fun _ => rfl]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => by simpa using h1 (σ.symm i), h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => h1 (σ i), h2⟩⟩

private def genSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private lemma isClosed_genSimplex (ι : Type*) [Fintype ι] : IsClosed (genSimplex ι) := by
  have h1 : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : ι → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} by ext _; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h1.inter (isClosed_le (by fun_prop : Continuous fun x : ι → ℝ => ∑ i, x i) continuous_const)

private lemma isCompact_genSimplex (ι : Type*) [Fintype ι] : IsCompact (genSimplex ι) :=
  isCompact_Icc.of_isClosed_subset (isClosed_genSimplex ι) fun _x hx =>
    ⟨fun i => hx.1 i, fun i =>
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

private lemma vol_genSimplex_le_one (ι : Type*) [Fintype ι] : volume (genSimplex ι) ≤ 1 :=
  (measure_mono (show genSimplex ι ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) from
    fun _x hx i _ => ⟨hx.1 i,
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩)).trans_eq
    (by rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc])

private lemma vol_real_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : μ s ≤ 1) : μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top hs

private lemma meas_std (k : ℕ) : MeasurableSet (standardSimplex k) :=
  (isClosed_genSimplex (Fin k)).measurableSet

private lemma meas_slc (k : ℕ) (m : Fin k) : MeasurableSet (sliceSimplex k m) :=
  (isClosed_genSimplex {i : Fin k // i ≠ m}).measurableSet

private def sliceEquiv {d : ℕ} (m : Fin (d + 1)) : Fin d ≃ {i : Fin (d + 1) // i ≠ m} :=
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap m (Fin.last d)
  { toFun := fun j => ⟨σ j.castSucc, fun h => Fin.castSucc_ne_last j
      (σ.injective (h.trans (Equiv.swap_apply_right m (Fin.last d)).symm))⟩
    invFun := fun i => (σ.symm i.1).castPred fun h =>
      i.2 (by simpa [σ, Equiv.swap_apply_right] using congrArg σ h)
    left_inv := fun j => by ext; simp [σ]
    right_inv := fun i => by ext; simp [σ] }

private lemma int_slc_eq_std {k : ℕ} (m : Fin (k + 1))
    (e : Fin k ≃ {i : Fin (k + 1) // i ≠ m}) (f : ({i : Fin (k + 1) // i ≠ m} → ℝ) → ℝ) :
    ∫ x in sliceSimplex (k + 1) m, f x =
      ∫ y in standardSimplex k, f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e y) := by
  let φ : (Fin k → ℝ) ≃ᵐ ({i : Fin (k + 1) // i ≠ m} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hφa : ∀ (y : Fin k → ℝ) (j : Fin k), φ y (e j) = y j := fun y j => by
    change Equiv.piCongrLeft (fun _ => ℝ) e y (e j) = y j; simp
  have hφs : ∀ y : Fin k → ℝ, ∑ i, φ y i = ∑ j : Fin k, y j := fun y =>
    (Fintype.sum_equiv e _ _ fun j => (hφa y j).symm).symm
  have hpre : φ ⁻¹' sliceSimplex (k + 1) m = standardSimplex k := by
    ext y; simp only [Set.mem_preimage, mem_slc_iff, mem_std_iff, hφs]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j => by rw [← hφa y j]; exact h1 (e j), h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun i => by rw [← e.apply_symm_apply i, hφa]; exact h1 (e.symm i), h2⟩⟩
  rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).setIntegral_preimage_emb
    φ.measurableEmbedding f (sliceSimplex (k + 1) m), hpre]

private lemma intervalInt_finset_sum {β : Type*} (s : Finset β) {a b : ℝ} {f : β → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
      rw [show (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, f i by ext u; simp]
      exact IntervalIntegrable.sum s hfs
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum, ih hfs]

private lemma sum_ind_unique {α β : Type*} (s : Finset β) (b₀ : β) (P : β → Set α) (v : β → ℝ)
    (x : α) (hx : ∀ b, x ∈ P b ↔ b = b₀) (hv0 : b₀ ∉ s → v b₀ = 0) :
    ∑ b ∈ s, (P b).indicator (fun _ => v b) x = v b₀ := by
  classical
  by_cases hb₀ : b₀ ∈ s
  · rw [Finset.sum_eq_single b₀]
    · simp [Set.indicator_of_mem ((hx b₀).mpr rfl)]
    · intro b _ hne; simp [Set.indicator_of_notMem (mt (hx b).mp hne)]
    · intro hnot; exact absurd hb₀ hnot
  · rw [hv0 hb₀]
    exact Finset.sum_eq_zero fun b hb =>
      Set.indicator_of_notMem (mt (hx b).mp fun h => hb₀ (h ▸ hb)) _

private lemma isSymGrid_of_fn {k A : ℕ} {g : (Fin k → ℝ) → ℝ}
    (hg_r : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hg_s : ∀ (σ : Equiv.Perm (Fin k)) (t : Fin k → ℝ), g (t ∘ σ) = g t) :
    IsSymmetricGridTable k A
      (fun a => if a ∈ discreteSimplex k A then g (fun i => (a i : ℝ) / (A : ℝ)) else 0) := by
  refine ⟨fun a => ?_, fun a ha => ite_eq_right_iff.mpr fun h => absurd h ha, fun σ a => ?_⟩
  · dsimp only; split_ifs
    · exact hg_r _
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only; by_cases ha : a ∈ discreteSimplex k A
    · rw [ite_eq_left_iff.mpr fun h => absurd ((perm_disc_iff σ a).mpr ha) h,
        ite_eq_left_iff.mpr fun h => absurd ha h]; exact hg_s σ (fun i => (a i : ℝ) / (A : ℝ))
    · rw [ite_eq_right_iff.mpr fun h => absurd ((perm_disc_iff σ a).mp h) ha,
        ite_eq_right_iff.mpr fun h => absurd h ha]

/-! ### Exact Integration of Grid Step Functions -/

private noncomputable def gridBox (k A : ℕ) (a : Fin k → ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun i : Fin k => Set.Ico ((a i : ℝ) / (A : ℝ)) (((a i : ℝ) + 1) / (A : ℝ)))

private lemma meas_gridBox (k A : ℕ) (a : Fin k → ℕ) : MeasurableSet (gridBox k A a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma mem_gridBox_iff {k A : ℕ} (hA : 1 ≤ A) {a : Fin k → ℕ} {t : Fin k → ℝ} :
    t ∈ gridBox k A a ↔ (∀ i : Fin k, 0 ≤ t i) ∧ (fun i => ⌊(A : ℝ) * t i⌋₊) = a := by
  have hAp : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hA)
  refine ⟨fun ht => ⟨fun i => le_trans (div_nonneg (Nat.cast_nonneg _) hAp.le)
      (ht i (Set.mem_univ i)).1, funext fun i => ?_⟩, fun ⟨ht0, hfl⟩ i _ => ?_⟩
  · have hi := ht i (Set.mem_univ i)
    rw [Nat.floor_eq_iff (mul_nonneg hAp.le
      (le_trans (div_nonneg (Nat.cast_nonneg _) hAp.le) hi.1))]
    exact ⟨(div_le_iff₀' hAp).mp hi.1, (lt_div_iff₀' hAp).mp hi.2⟩
  · have hb := (Nat.floor_eq_iff (mul_nonneg hAp.le (ht0 i))).mp (congrFun hfl i)
    exact ⟨(div_le_iff₀' hAp).mpr hb.1, (lt_div_iff₀' hAp).mpr hb.2⟩

private lemma gridBox_sub_std {k A : ℕ} (hA : 1 ≤ A) {a : Fin k → ℕ}
    (ha : a ∈ discreteSimplex k A) : gridBox k A a ⊆ standardSimplex k := fun t ht => by
  have hAp : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hA)
  have hc : (∑ i : Fin k, ((a i : ℝ) + 1)) ≤ (A : ℝ) := by
    exact_mod_cast (mem_discreteSimplex_iff.mp ha).2
  exact ⟨((mem_gridBox_iff hA).mp ht).1, ((Finset.sum_le_sum fun i _ =>
    (ht i (Set.mem_univ i)).2.le).trans_eq (Finset.sum_div ..).symm).trans
    ((div_le_div_of_nonneg_right hc hAp.le).trans_eq (div_self hAp.ne'))⟩

private lemma vol_real_gridBox {k A : ℕ} (hA : 1 ≤ A) (a : Fin k → ℕ) :
    volume.real (gridBox k A a) = ((A : ℝ) ^ k)⁻¹ := by
  have hAp : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hA)
  have hv : volume (gridBox k A a) = ENNReal.ofReal (((A : ℝ) ^ k)⁻¹) := by
    rw [gridBox, MeasureTheory.volume_pi_pi]
    simp_rw [show ∀ i : Fin k,
        volume (Set.Ico ((a i : ℝ) / (A : ℝ)) (((a i : ℝ) + 1) / (A : ℝ))) =
          ENNReal.ofReal ((A : ℝ)⁻¹) from
      fun i => by rw [Real.volume_Ico]; congr 1; field_simp [hAp.ne']; ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hAp.le), inv_pow]
  rw [Measure.real, hv, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hAp.le k))]

private lemma gridStep_comp_ind {k A : ℕ} (hA : 1 ≤ A) {c : (Fin k → ℕ) → ℝ}
    (hc : IsSymmetricGridTable k A c) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (t : Fin k → ℝ) :
    φ (gridStepFn k A c t) =
      ∑ a ∈ discreteSimplex k A, (gridBox k A a).indicator (fun _ => φ (c a)) t := by
  rw [gridStepFn_def]; by_cases ht0 : ∀ i : Fin k, 0 ≤ t i
  · rw [ite_eq_left_iff.mpr fun h => absurd ht0 h]
    exact (sum_ind_unique (discreteSimplex k A) (fun i => ⌊(A : ℝ) * t i⌋₊) (gridBox k A)
      (fun a => φ (c a)) t
      (fun a => by rw [mem_gridBox_iff hA]; exact ⟨fun h => h.2.symm, fun h => ⟨ht0, h.symm⟩⟩)
      (fun ha => by rw [hc.2.1 _ ha, hφ0])).symm
  · rw [ite_eq_right_iff.mpr fun h => absurd h ht0, hφ0]
    exact (Finset.sum_eq_zero fun a _ =>
      Set.indicator_of_notMem (fun h => ht0 ((mem_gridBox_iff hA).mp h).1) _).symm

private lemma meas_gridStep {k A : ℕ} (hA : 1 ≤ A) {c : (Fin k → ℕ) → ℝ}
    (hc : IsSymmetricGridTable k A c) : Measurable (gridStepFn k A c) := by
  rw [show gridStepFn k A c =
      fun t => ∑ a ∈ discreteSimplex k A, (gridBox k A a).indicator (fun _ => c a) t from
    funext (gridStep_comp_ind hA hc (φ := id) rfl)]
  exact Finset.measurable_sum _ fun a _ => measurable_const.indicator (meas_gridBox k A a)

private lemma gridStep_Icc {k A : ℕ} {c : (Fin k → ℕ) → ℝ} (hc : IsSymmetricGridTable k A c)
    (t : Fin k → ℝ) : 0 ≤ gridStepFn k A c t ∧ gridStepFn k A c t ≤ 1 := by
  rw [gridStepFn_def]; split_ifs
  · exact hc.1 _
  · exact ⟨le_rfl, zero_le_one⟩

private lemma int_gridBox_ind {k A : ℕ} (a : Fin k → ℕ) (v : ℝ) :
    Integrable ((gridBox k A a).indicator (fun _ => v)) (volume.restrict (standardSimplex k)) :=
  (integrableOn_const (by
    rw [Measure.restrict_apply (meas_gridBox k A a)]
    exact ne_of_lt (lt_of_le_of_lt
      ((measure_mono Set.inter_subset_right).trans (vol_genSimplex_le_one (Fin k)))
      ENNReal.one_lt_top))).integrable_indicator (meas_gridBox k A a)

/-- Exact integration identity for `simplexIntegralI` on a symmetric grid step function. -/
theorem simplexIntegralI_gridStepFn {k A : ℕ} (hA : 1 ≤ A)
    {c : (Fin k → ℕ) → ℝ} (hc : IsSymmetricGridTable k A c) :
    simplexIntegralI k (gridStepFn k A c) = discreteIntegralI k A c := by
  rw [simplexI_eq, discreteIntegralI_def,
    show (fun t => (gridStepFn k A c t) ^ 2) =
      fun t => ∑ a ∈ discreteSimplex k A, (gridBox k A a).indicator (fun _ => (c a) ^ 2) t from
      funext (gridStep_comp_ind hA hc (φ := fun x => x ^ 2) (zero_pow two_ne_zero)),
    integral_finset_sum_real _ fun a _ => int_gridBox_ind a _,
    Finset.sum_congr rfl fun a ha => by
      rw [MeasureTheory.setIntegral_indicator (meas_gridBox k A a),
        Set.inter_eq_right.mpr (gridBox_sub_std hA ha),
        MeasureTheory.setIntegral_const, smul_eq_mul, vol_real_gridBox hA a], ← Finset.mul_sum]

private lemma gridStep_perm {k A : ℕ} {c : (Fin k → ℕ) → ℝ} (hc : IsSymmetricGridTable k A c)
    (σ : Equiv.Perm (Fin k)) (t : Fin k → ℝ) : gridStepFn k A c (t ∘ σ) = gridStepFn k A c t := by
  simp only [gridStepFn_def, Function.comp_apply]
  have hiff : (∀ i : Fin k, 0 ≤ t (σ i)) ↔ (∀ i : Fin k, 0 ≤ t i) :=
    ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  by_cases ht : ∀ i : Fin k, 0 ≤ t i
  · rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr ht) h,
      ite_eq_left_iff.mpr fun h => absurd ht h]; exact hc.2.2 σ (fun i => ⌊(A : ℝ) * t i⌋₊)
  · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) ht,
      ite_eq_right_iff.mpr fun h => absurd h ht]

private lemma disc_of_snoc {d A : ℕ} {a' : Fin d → ℕ} {r₀ : ℕ}
    (h : Fin.snoc a' r₀ ∈ discreteSimplex (d + 1) A) : a' ∈ discreteSimplex d A := by
  rw [mem_discreteSimplex_iff] at h ⊢
  have hs : ∑ i : Fin (d + 1), (Fin.snoc a' r₀ i + 1) = (∑ j : Fin d, (a' j + 1)) + (r₀ + 1) := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun j => by simpa [Fin.snoc_castSucc] using h.1 j.castSucc, by omega⟩

/-- Exact integration identity for `simplexIntegralJ` on a symmetric grid step function. -/
theorem simplexIntegralJ_gridStepFn {d A : ℕ} (hA : 1 ≤ A) (m : Fin (d + 1))
    {c : (Fin (d + 1) → ℕ) → ℝ} (hc : IsSymmetricGridTable (d + 1) A c) :
    simplexIntegralJ (d + 1) m (gridStepFn (d + 1) A c) = discreteIntegralJ d A c := by
  have hAp : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hA)
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap m (Fin.last d)
  let e : Fin d ≃ {i : Fin (d + 1) // i ≠ m} := sliceEquiv m
  let φ : (Fin d → ℝ) ≃ᵐ ({i : Fin (d + 1) // i ≠ m} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hφa : ∀ (y : Fin d → ℝ) (j : Fin d), φ y (e j) = y j := fun y j => by
    change Equiv.piCongrLeft (fun _ => ℝ) e y (e j) = y j; simp
  have hφs : ∀ y : Fin d → ℝ, ∑ i, φ y i = ∑ j : Fin d, y j := fun y =>
    (Fintype.sum_equiv e _ _ fun j => (hφa y j).symm).symm
  have hins : ∀ (y : Fin d → ℝ) (u : ℝ),
      insertCoord m (φ y) u ∘ σ = Fin.snoc (α := fun _ => ℝ) y u := fun y u => funext fun i =>
    Fin.lastCases (by simp [Function.comp_apply, σ, Equiv.swap_apply_right, ins_self])
      (fun j => by
        have hej : (e j).1 = σ j.castSucc := rfl
        rw [Function.comp_apply, ← hej, ins_ne (e j).2, Fin.snoc_castSucc]; exact hφa y j) i
  rw [simplexJ_eq, int_slc_eq_std m e, setIntegral_congr_fun (meas_std d) fun y _ => by
      change (simplexMarginal (d + 1) m (gridStepFn (d + 1) A c) (φ y)) ^ 2 =
        (∫ u in (0 : ℝ)..(1 - ∑ j : Fin d, y j),
          gridStepFn (d + 1) A c (Fin.snoc (α := fun _ => ℝ) y u)) ^ 2
      simp only [simplexMar_eq, hφs]
      exact congrArg (· ^ 2) (intervalIntegral.integral_congr fun u _ => by
        rw [← gridStep_perm hc σ, hins])]
  have hinner : ∀ y ∈ standardSimplex d,
      (∫ u in (0 : ℝ)..(1 - ∑ j : Fin d, y j),
          gridStepFn (d + 1) A c (Fin.snoc (α := fun _ => ℝ) y u)) =
        (A : ℝ)⁻¹ * ∑ r₀ ∈ Finset.range A, c (Fin.snoc (fun j => ⌊(A : ℝ) * y j⌋₊) r₀) := by
    intro y hy; set a' : Fin d → ℕ := fun j => ⌊(A : ℝ) * y j⌋₊; set s : ℝ := 1 - ∑ j : Fin d, y j
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) s,
        gridStepFn (d + 1) A c (Fin.snoc (α := fun _ => ℝ) y u) = ∑ r₀ ∈ Finset.range A,
          (Set.Ico ((r₀ : ℝ) / (A : ℝ)) (((r₀ : ℝ) + 1) / (A : ℝ))).indicator
            (fun _ => c (Fin.snoc a' r₀)) u := fun u hu => by
      have hu0 : 0 ≤ u := hu.1.le
      have hsn0 : ∀ i : Fin (d + 1), 0 ≤ Fin.snoc (α := fun _ => ℝ) y u i := fun i =>
        Fin.lastCases (by simpa [Fin.snoc_last] using hu0)
          (fun j => by simpa [Fin.snoc_castSucc] using (mem_std_iff.mp hy).1 j) i
      have hfl : (fun i : Fin (d + 1) => ⌊(A : ℝ) * Fin.snoc (α := fun _ => ℝ) y u i⌋₊) =
          Fin.snoc a' ⌊(A : ℝ) * u⌋₊ := funext fun i =>
        Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc, a']) i
      rw [gridStepFn_def, ite_eq_left_iff.mpr (fun h => absurd hsn0 h), hfl]
      exact (sum_ind_unique (Finset.range A) ⌊(A : ℝ) * u⌋₊
        (fun r₀ => Set.Ico ((r₀ : ℝ) / (A : ℝ)) (((r₀ : ℝ) + 1) / (A : ℝ)))
        (fun r₀ => c (Fin.snoc a' r₀)) u
        (fun r₀ => ⟨fun ⟨hlo, hhi⟩ => ((Nat.floor_eq_iff (mul_nonneg hAp.le hu0)).mpr
            ⟨(div_le_iff₀' hAp).mp hlo, (lt_div_iff₀' hAp).mp hhi⟩).symm,
          fun h => by
            subst h; have hb := (Nat.floor_eq_iff (mul_nonneg hAp.le hu0)).mp rfl
            exact ⟨(div_le_iff₀' hAp).mpr hb.1, (lt_div_iff₀' hAp).mpr hb.2⟩⟩)
        (fun hr => hc.2.1 _ fun hm => hr (Finset.mem_range.mpr (by
          simpa [Fin.snoc_last] using (mem_discreteSimplex_iff.mp hm).1 (Fin.last d))))).symm
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr (mem_std_iff.mp hy).2),
      setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_finset_sum_real _ fun r₀ _ => (integrableOn_const (by
        rw [Measure.restrict_apply measurableSet_Ico]
        exact ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)))).integrable_indicator
        measurableSet_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    by_cases hm : Fin.snoc a' r₀ ∈ discreteSimplex (d + 1) A
    · rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      congr 1
      have hup : ((r₀ : ℝ) + 1) / (A : ℝ) ≤ s := by
        have hnat := (mem_discreteSimplex_iff.mp hm).2; rw [Fin.sum_univ_castSucc] at hnat
        have hsy : ∑ j : Fin d, y j ≤ (∑ j : Fin d, ((a' j : ℝ) + 1)) / (A : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun j _ =>
            ((lt_div_iff₀' hAp).mpr (Nat.lt_floor_add_one ((A : ℝ) * y j))).le
        have hdv : (∑ j : Fin d, ((a' j : ℝ) + 1)) / (A : ℝ) + ((r₀ : ℝ) + 1) / (A : ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hAp]; exact_mod_cast (by
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using hnat :
              (∑ j : Fin d, (a' j + 1)) + (r₀ + 1) ≤ A)
        linarith
      have hv : volume (Set.Ioc 0 s ∩ Set.Ico ((r₀ : ℝ) / (A : ℝ))
          (((r₀ : ℝ) + 1) / (A : ℝ))) = ENNReal.ofReal ((A : ℝ)⁻¹) :=
        le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (by
            rw [Real.volume_Ico]; congr 1; field_simp [hAp.ne']; ring))
          ((by rw [Real.volume_Ioo]; congr 1; field_simp [hAp.ne']; ring :
            ENNReal.ofReal ((A : ℝ)⁻¹) = volume (Set.Ioo ((r₀ : ℝ) / (A : ℝ))
              (((r₀ : ℝ) + 1) / (A : ℝ)))).trans_le (measure_mono fun u hu =>
                ⟨⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hAp.le) hu.1,
                  hu.2.le.trans hup⟩, ⟨hu.1.le, hu.2⟩⟩))
      rw [Measure.real, hv, ENNReal.toReal_ofReal (inv_nonneg.mpr hAp.le)]
    · rw [hc.2.1 _ hm]; simp
  have hsq : ∀ y ∈ standardSimplex d,
      (∫ u in (0 : ℝ)..(1 - ∑ j : Fin d, y j),
          gridStepFn (d + 1) A c (Fin.snoc (α := fun _ => ℝ) y u)) ^ 2 =
        ∑ a' ∈ discreteSimplex d A, (gridBox d A a').indicator
          (fun _ => ((A : ℝ)⁻¹ * ∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2) y := fun y hy => by
    rw [hinner y hy]
    exact (sum_ind_unique (discreteSimplex d A) (fun j => ⌊(A : ℝ) * y j⌋₊) (gridBox d A)
      (fun a' => ((A : ℝ)⁻¹ * ∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2) y
      (fun a' => by
        rw [mem_gridBox_iff hA]
        exact ⟨fun h => h.2.symm, fun h => ⟨(mem_std_iff.mp hy).1, h.symm⟩⟩)
      (fun ha₀ => by
        rw [Finset.sum_eq_zero fun r₀ _ => hc.2.1 _ fun hm => ha₀ (disc_of_snoc hm),
          mul_zero, zero_pow two_ne_zero])).symm
  rw [setIntegral_congr_fun (meas_std d) hsq,
    integral_finset_sum_real _ fun a' _ => int_gridBox_ind a' _,
    Finset.sum_congr rfl fun a' ha' => by
      rw [MeasureTheory.setIntegral_indicator (meas_gridBox d A a'),
        Set.inter_eq_right.mpr (gridBox_sub_std hA ha'), MeasureTheory.setIntegral_const,
        smul_eq_mul, vol_real_gridBox hA a', mul_pow, ← mul_assoc, inv_pow, ← mul_inv, ← pow_add],
    ← Finset.mul_sum, discreteIntegralJ_def]
  exact congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun a' _ ha' => by
    rw [Finset.sum_eq_zero fun r₀ _ => hc.2.1 _ fun hm => ha' (disc_of_snoc hm),
      zero_pow two_ne_zero])

/-! ### `L^1` Stability, Symmetrization, Smooth Approximation, and Discretization -/

private lemma intOn_std_bdd {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ t ∈ standardSimplex k, |f t| ≤ C) : IntegrableOn f (standardSimplex k) volume :=
  IntegrableOn.of_bound (lt_of_le_of_lt (vol_genSimplex_le_one (Fin k)) ENNReal.one_lt_top)
    hf.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem (meas_std k)] with t ht
        simpa [Real.norm_eq_abs] using hb t ht)

private lemma intOn_std_abs_sub {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {C₁ C₂ : ℝ} (hb1 : ∀ t ∈ standardSimplex k, |f t| ≤ C₁)
    (hb2 : ∀ t ∈ standardSimplex k, |g t| ≤ C₂) :
    IntegrableOn (fun t => |f t - g t|) (standardSimplex k) volume :=
  intOn_std_bdd (meas_abs_sub hf hg) (C := C₁ + C₂) fun t ht => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hb1 t ht) (hb2 t ht))

private lemma intervalInt_ins_bdd {k : ℕ} (m : Fin k) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ t ∈ standardSimplex k, |f t| ≤ C) {x : {i : Fin k // i ≠ m} → ℝ}
    (hx : x ∈ sliceSimplex k m) :
    IntervalIntegrable (fun u => f (insertCoord m x u)) volume 0 (1 - ∑ i, x i) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr (mem_slc_iff.mp hx).2)]
  have hi : Measurable (fun u : ℝ => insertCoord m x u) := Measurable.of_eval fun i => by
    by_cases h : i = m
    · subst h; simp only [ins_self]; exact measurable_id
    · simp only [ins_ne h]; exact measurable_const
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (hf.comp hi).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simpa [Real.norm_eq_abs] using hb _ (ins_mem_std hx hu.1.le hu.2)

private lemma abs_mar_le {k : ℕ} (m : Fin k) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ t ∈ standardSimplex k, |f t| ≤ C) {x : {i : Fin k // i ≠ m} → ℝ}
    (hx : x ∈ sliceSimplex k m) : |simplexMarginal k m f x| ≤ C := by
  rw [simplexMar_eq]
  have hs0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr (mem_slc_iff.mp hx).2
  have hs1 : 1 - ∑ i, x i ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => (mem_slc_iff.mp hx).1 i]
  have ha := intervalInt_ins_bdd m (f := fun t => |f t|) (continuous_abs.measurable.comp hf)
    (fun t ht => by simpa [abs_abs] using hb t ht) hx
  calc |∫ u in (0 : ℝ)..(1 - ∑ i, x i), f (insertCoord m x u)|
      ≤ ∫ u in (0 : ℝ)..(1 - ∑ i, x i), |f (insertCoord m x u)| :=
        intervalIntegral.abs_integral_le_integral_abs hs0
    _ ≤ ∫ _u in (0 : ℝ)..(1 - ∑ i, x i), C := intervalIntegral.integral_mono_on hs0 ha
        intervalIntegrable_const fun u hu => hb _ (ins_mem_std hx hu.1 hu.2)
    _ = (1 - ∑ i, x i) * C := by simp [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ C := (mul_le_mul_of_nonneg_right hs1 hC).trans_eq (one_mul C)

private lemma aesm_mar_slc {k : ℕ} (m : Fin k) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (simplexMarginal k m f) (volume.restrict (sliceSimplex k m)) := by
  have hins : Measurable (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ => insertCoord m p.1 p.2) :=
    Measurable.of_eval fun i => by
      by_cases h : i = m
      · subst h; simp only [ins_self]; exact measurable_snd
      · simp only [ins_ne h]
        exact (@continuous_apply {j : Fin k // j ≠ m} (fun _ => ℝ) _ ⟨i, h⟩).measurable.comp
          measurable_fst
  let F : ({i : Fin k // i ≠ m} → ℝ) → ℝ → ℝ :=
    fun x u => (Set.Ioc (0 : ℝ) (1 - ∑ i, x i)).indicator (fun u => f (insertCoord m x u)) u
  have hset : MeasurableSet {p : ({i : Fin k // i ≠ m} → ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ 1 - ∑ i, p.1 i} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      (measurable_const.sub (Finset.measurable_sum _ fun i _ =>
        (continuous_apply i).measurable.comp measurable_fst)))
  have hunc : Measurable (Function.uncurry F) := by
    rw [show Function.uncurry F =
        {p : ({i : Fin k // i ≠ m} → ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ 1 - ∑ i, p.1 i}.indicator
          (fun p => f (insertCoord m p.1 p.2)) by
      ext ⟨x, u⟩; by_cases h : 0 < u ∧ u ≤ 1 - ∑ i, x i <;> simp [F, Set.indicator, Set.mem_Ioc, h]]
    exact (hf.comp hins).indicator hset
  refine (hunc.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (meas_slc k m)] with x hx
  rw [simplexMar_eq, intervalIntegral.integral_of_le (sub_nonneg.mpr (mem_slc_iff.mp hx).2),
    MeasureTheory.integral_indicator measurableSet_Ioc]

private lemma intOn_slc_mar_sq {k : ℕ} (m : Fin k) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ standardSimplex k, |f t| ≤ C) :
    IntegrableOn (fun x => (simplexMarginal k m f x) ^ 2) (sliceSimplex k m) volume :=
  IntegrableOn.of_bound
    (lt_of_le_of_lt (vol_genSimplex_le_one {i : Fin k // i ≠ m}) ENNReal.one_lt_top)
    ((aesm_mar_slc m hf).pow 2) (C ^ 2)
    (by filter_upwards [ae_restrict_mem (meas_slc k m)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_mar_le m hf hC hb hx) 2)

private lemma abs_setInt_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {u v w : α → ℝ} (hu : IntegrableOn (fun x => (u x) ^ 2) s μ)
    (hv : IntegrableOn (fun x => (v x) ^ 2) s μ) (hw : IntegrableOn w s μ)
    (hpt : ∀ x ∈ s, |u x| ≤ 1 ∧ |v x| ≤ 1 ∧ |u x - v x| ≤ w x) :
    |(∫ x in s, (u x) ^ 2 ∂μ) - ∫ x in s, (v x) ^ 2 ∂μ| ≤ 2 * ∫ x in s, w x ∂μ := by
  rw [← MeasureTheory.integral_sub hu hv]
  have hab : IntegrableOn (fun x => |(u x) ^ 2 - (v x) ^ 2|) s μ := by
    change Integrable _ _; simpa only [Pi.sub_apply] using (hu.sub hv).abs
  have h1 : |∫ x in s, ((u x) ^ 2 - (v x) ^ 2) ∂μ| ≤ ∫ x in s, |(u x) ^ 2 - (v x) ^ 2| ∂μ := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (μ := μ.restrict s) (f := fun x => (u x) ^ 2 - (v x) ^ 2)
  exact (h1.trans (MeasureTheory.setIntegral_mono_on hab (hw.const_mul 2) hs fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hpt x hx
    rw [show (u x) ^ 2 - (v x) ^ 2 = (u x + v x) * (u x - v x) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h3 (abs_nonneg _)
      (by norm_num))).trans_eq (MeasureTheory.integral_const_mul _ _)

private lemma abs_I_sub_le {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ t ∈ standardSimplex k, |f t| ≤ 1) (hbg : ∀ t ∈ standardSimplex k, |g t| ≤ 1) :
    |simplexIntegralI k f - simplexIntegralI k g| ≤ 2 * ∫ t in standardSimplex k, |f t - g t| :=
  abs_setInt_sq_sub_le (meas_std k)
    (intOn_std_bdd (hf.pow_const 2) (C := 1) fun t ht => by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbf t ht) 2)
    (intOn_std_bdd (hg.pow_const 2) (C := 1) fun t ht => by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbg t ht) 2)
    (intOn_std_abs_sub hf hg hbf hbg) fun t ht => ⟨hbf t ht, hbg t ht, le_rfl⟩

private lemma abs_J_sub_le {k : ℕ} (m : Fin k) {f g : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hbf : ∀ t ∈ standardSimplex k, |f t| ≤ 1)
    (hbg : ∀ t ∈ standardSimplex k, |g t| ≤ 1) :
    |simplexIntegralJ k m f - simplexIntegralJ k m g| ≤
      2 * ∫ t in standardSimplex k, |f t - g t| := by
  have hsl : IntegrableOn (simplexMarginal k m (fun t => |f t - g t|)) (sliceSimplex k m) volume :=
    IntegrableOn.of_bound
      (lt_of_le_of_lt (vol_genSimplex_le_one {i : Fin k // i ≠ m}) ENNReal.one_lt_top)
      (aesm_mar_slc m (meas_abs_sub hf hg)) 2
      (by filter_upwards [ae_restrict_mem (meas_slc k m)] with x hx
          simpa [Real.norm_eq_abs] using abs_mar_le m (meas_abs_sub hf hg) (by norm_num)
            (fun t ht => by
              rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hbf t ht, hbg t ht])) hx)
  refine (abs_setInt_sq_sub_le (meas_slc k m) (intOn_slc_mar_sq m hf zero_le_one hbf)
    (intOn_slc_mar_sq m hg zero_le_one hbg) hsl fun x hx =>
      ⟨abs_mar_le m hf zero_le_one hbf hx, abs_mar_le m hg zero_le_one hbg hx, by
        rw [simplexMar_eq, simplexMar_eq, simplexMar_eq, ← intervalIntegral.integral_sub
          (intervalInt_ins_bdd m hf hbf hx) (intervalInt_ins_bdd m hg hbg hx)]
        exact intervalIntegral.abs_integral_le_integral_abs
          (sub_nonneg.mpr (mem_slc_iff.mp hx).2)⟩).trans_eq ?_
  simp_rw [simplexMar_eq]
  rw [← integral_standardSimplex_eq_slice m _ (intOn_std_abs_sub hf hg hbf hbg)]

private lemma preserve_gap_L1 {k : ℕ} {lam : ℝ} {f g : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hbf : ∀ t ∈ standardSimplex k, |f t| ≤ 1)
    (hbg : ∀ t ∈ standardSimplex k, |g t| ≤ 1) (hIf : 0 < simplexIntegralI k f)
    (hgap : lam * simplexIntegralI k f < ∑ m : Fin k, simplexIntegralJ k m f)
    (hL1 : ∫ t in standardSimplex k, |f t - g t| ≤ min (simplexIntegralI k f / 4)
      (((∑ m : Fin k, simplexIntegralJ k m f) - lam * simplexIntegralI k f) /
        (4 * (|lam| + (k : ℝ) + 1)))) :
    0 < simplexIntegralI k g ∧
      lam * simplexIntegralI k g < ∑ m : Fin k, simplexIntegralJ k m g := by
  set gap : ℝ := (∑ m : Fin k, simplexIntegralJ k m f) - lam * simplexIntegralI k f
  have hgp : 0 < gap := sub_pos.mpr hgap
  set ε : ℝ := min (simplexIntegralI k f / 4) (gap / (4 * (|lam| + (k : ℝ) + 1)))
  have hId : |simplexIntegralI k f - simplexIntegralI k g| ≤ 2 * ε :=
    (abs_I_sub_le hf hg hbf hbg).trans (by linarith)
  have hJd : ∀ m : Fin k, |simplexIntegralJ k m f - simplexIntegralJ k m g| ≤ 2 * ε :=
    fun m => (abs_J_sub_le m hf hg hbf hbg).trans (by linarith)
  have h2I : 2 * ε ≤ simplexIntegralI k f / 2 := by
    have := min_le_left (simplexIntegralI k f / 4) (gap / (4 * (|lam| + (k : ℝ) + 1))); linarith
  have h2g : (|lam| + (k : ℝ)) * (2 * ε) < gap := by
    have hd : 0 < |lam| + (k : ℝ) + 1 := by positivity
    have h1 : 2 * ε ≤ gap / (2 * (|lam| + (k : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
        (by field_simp [hd.ne']; ring)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans
        ((by field_simp [hd.ne'] :
          (|lam| + (k : ℝ) + 1) * (gap / (2 * (|lam| + (k : ℝ) + 1))) = gap / 2).trans_lt
          (by linarith)))
  refine ⟨by linarith [(abs_sub_le_iff.mp hId).1], ?_⟩
  have hsJ : ∑ m : Fin k, simplexIntegralJ k m f - ∑ m : Fin k, simplexIntegralJ k m g ≤
      (k : ℝ) * (2 * ε) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun m _ => (abs_sub_le_iff.mp (hJd m)).1).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hlI : lam * simplexIntegralI k g - lam * simplexIntegralI k f ≤ |lam| * (2 * ε) := by
    rw [show lam * simplexIntegralI k g - lam * simplexIntegralI k f =
        lam * (simplexIntegralI k g - simplexIntegralI k f) by ring]
    exact (le_abs_self _).trans ((by rw [abs_mul, abs_sub_comm] :
        |lam * (simplexIntegralI k g - simplexIntegralI k f)| =
          |lam| * |simplexIntegralI k f - simplexIntegralI k g|).trans_le
      (mul_le_mul_of_nonneg_left hId (abs_nonneg _)))
  linarith

private lemma setInt_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : (Fin k → ℝ) → ℝ) :
    ∫ t in standardSimplex k, f (t ∘ σ) = ∫ t in standardSimplex k, f t := by
  let φ : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have hφ : ∀ t : Fin k → ℝ, φ t = t ∘ σ := fun t => funext fun i => by
    change Equiv.piCongrLeft (fun _ => ℝ) σ.symm t i = t (σ i)
    simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) σ.symm t (σ i)
  have hpre : φ ⁻¹' standardSimplex k = standardSimplex k := by
    ext t; rw [Set.mem_preimage, hφ, perm_std_iff]
  rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    σ.symm).setIntegral_preimage_emb φ.measurableEmbedding f (standardSimplex k), hpre]
  change ∫ t in standardSimplex k, f (t ∘ σ) = ∫ t in standardSimplex k, f (φ t); simp_rw [hφ]

private lemma simplexJ_comp_perm {k : ℕ} (m : Fin k) (σ : Equiv.Perm (Fin k))
    (f : (Fin k → ℝ) → ℝ) :
    simplexIntegralJ k m (fun t => f (t ∘ σ)) = simplexIntegralJ k (σ.symm m) f := by
  let e : {j : Fin k // j ≠ σ.symm m} ≃ {i : Fin k // i ≠ m} :=
    { toFun := fun j => ⟨σ j.1, fun h => j.2 (by simpa using congrArg σ.symm h)⟩
      invFun := fun i => ⟨σ.symm i.1, fun h => i.2 (by simpa using congrArg σ h)⟩
      left_inv := fun j => by ext; simp
      right_inv := fun i => by ext; simp }
  let ψ : ({i : Fin k // i ≠ m} → ℝ) ≃ᵐ ({j : Fin k // j ≠ σ.symm m} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hψa : ∀ (x : {i : Fin k // i ≠ m} → ℝ) (j : {j : Fin k // j ≠ σ.symm m}), ψ x j = x (e j) :=
    fun x j => by
      change Equiv.piCongrLeft (fun _ => ℝ) e.symm x j = x (e j)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm x (e j)
  have hψs : ∀ x : {i : Fin k // i ≠ m} → ℝ, ∑ j, ψ x j = ∑ i, x i := fun x =>
    Fintype.sum_equiv e _ _ fun j => hψa x j
  have hpre : ψ ⁻¹' sliceSimplex k (σ.symm m) = sliceSimplex k m := by
    ext x; simp only [Set.mem_preimage, mem_slc_iff, hψs]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => by
        have := h1 (e.symm i); rwa [hψa, e.apply_symm_apply] at this, h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun j => by rw [hψa]; exact h1 (e j), h2⟩⟩
  have hins : ∀ (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ),
      insertCoord m x u ∘ σ = insertCoord (σ.symm m) (ψ x) u := fun x u => funext fun j => by
    by_cases hj : j = σ.symm m
    · subst hj; simp [Function.comp_apply, ins_self]
    · rw [Function.comp_apply, ins_ne (fun h => hj (by simpa using congrArg σ.symm h)), ins_ne hj]
      exact (hψa x ⟨j, hj⟩).symm
  rw [simplexJ_eq, simplexJ_eq,
    ← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ)
      e.symm).setIntegral_preimage_emb ψ.measurableEmbedding _ (sliceSimplex k (σ.symm m)), hpre]
  refine setIntegral_congr_fun (meas_slc k m) fun x _ => ?_
  change (simplexMarginal k m (fun t => f (t ∘ σ)) x) ^ 2 =
    (simplexMarginal k (σ.symm m) f (ψ x)) ^ 2
  simp only [simplexMar_eq, hψs]
  exact congrArg (· ^ 2) (intervalIntegral.integral_congr fun u _ => by rw [hins])

private lemma minkowski_rms_int {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 ≤ a)
    {h : ι → ℝ → ℝ} (hnn : ∀ i u, 0 ≤ h i u) (hi : ∀ i, IntervalIntegrable (h i) volume 0 a)
    (hH : IntervalIntegrable
      (fun u => Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (h i u) ^ 2)) volume 0 a) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∫ u in (0 : ℝ)..a, h i u) ^ 2 ≤
      (∫ u in (0 : ℝ)..a, Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (h i u) ^ 2)) ^ 2 := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ); have hNp : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set I : ι → ℝ := fun i => ∫ u in (0 : ℝ)..a, h i u
  have hIn : ∀ i, 0 ≤ I i := fun i => intervalIntegral.integral_nonneg ha fun u _ => hnn i u
  set S : ℝ := ∑ i, (I i) ^ 2; have hSn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0, mul_zero]; exact sq_nonneg _
  have hSp : 0 < S := lt_of_le_of_ne hSn (Ne.symm hS0)
  have hlhs : IntervalIntegrable (fun u => ∑ i, I i * h i u) volume 0 a := by
    rw [show (fun u => ∑ i, I i * h i u) = ∑ i, fun u => I i * h i u by ext u; simp]
    exact IntervalIntegrable.sum Finset.univ fun i _ => (hi i).const_mul (I i)
  have hm := intervalIntegral.integral_mono_on ha hlhs (hH.const_mul (Real.sqrt S * Real.sqrt N))
    fun u _ => by
      have hsq : ∑ i, I i * h i u ≤ Real.sqrt (S * ∑ i, (h i u) ^ 2) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (hIn i) (hnn i u))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ I (fun i => h i u))
      rw [Real.sqrt_mul hSn, show Real.sqrt (∑ i, (h i u) ^ 2) =
          Real.sqrt N * Real.sqrt (N⁻¹ * ∑ i, (h i u) ^ 2) by
        rw [← Real.sqrt_mul hNp.le, ← mul_assoc, mul_inv_cancel₀ hNp.ne', one_mul], ← mul_assoc]
        at hsq
      exact hsq
  rw [intervalInt_finset_sum Finset.univ fun i _ => (hi i).const_mul (I i),
    intervalIntegral.integral_const_mul,
    show ∑ i : ι, ∫ u in (0 : ℝ)..a, I i * h i u = S from
      Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, sq]] at hm
  have hsq := pow_le_pow_left₀ hSn hm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hSn, Real.sq_sqrt hNp.le] at hsq
  exact (mul_le_mul_of_nonneg_left
    (by nlinarith : S ≤ N * (∫ u in (0 : ℝ)..a, Real.sqrt (N⁻¹ * ∑ i, (h i u) ^ 2)) ^ 2)
    (inv_nonneg.mpr hNp.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hNp.ne', one_mul])

private lemma int_std_one_sub_sum_pow (k r : ℕ) :
    ∫ t in standardSimplex k, (1 - ∑ i : Fin k, t i) ^ r =
      ((r.factorial : ℕ) : ℝ) / (((k + r).factorial : ℕ) : ℝ) := by
  induction k generalizing r with
  | zero =>
    rw [show standardSimplex 0 = Set.univ by ext _; simp [mem_std_iff], setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_pow, integral_const,
      smul_eq_mul, mul_one, zero_add, ne_eq, Nat.cast_eq_zero, Nat.factorial_ne_zero,
      not_false_eq_true, div_self]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))).real Set.univ = 1
    simp [Measure.real]
  | succ k ih =>
    rw [integral_standardSimplex_eq_slice (0 : Fin (k + 1)) _
      ((by fun_prop : Continuous fun t : Fin (k + 1) → ℝ =>
        (1 - ∑ i, t i) ^ r).continuousOn.integrableOn_compact
          (isCompact_genSimplex (Fin (k + 1))))]
    simp_rw [show ∀ x : {i : Fin (k + 1) // i ≠ 0} → ℝ,
        ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (1 - ∑ i : Fin (k + 1), insertCoord 0 x u i) ^ r =
          (1 - ∑ i, x i) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) from fun x => by
      simp_rw [show ∀ u : ℝ, 1 - ∑ i : Fin (k + 1), insertCoord 0 x u i = (1 - ∑ i, x i) - u from
        fun u => by rw [ins_sum]; ring]
      rw [intervalIntegral.integral_comp_sub_left (fun v => v ^ r) (1 - ∑ i, x i)]
      simp [integral_pow]]
    rw [integral_div, int_slc_eq_std 0 (sliceEquiv 0)]
    simp_rw [show ∀ y : Fin k → ℝ,
        ∑ i, MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sliceEquiv 0) y i = ∑ j : Fin k, y j from
      fun y => (Fintype.sum_equiv (sliceEquiv 0) _ _ fun j => by
        change y j = Equiv.piCongrLeft (fun _ => ℝ) (sliceEquiv 0) y (sliceEquiv 0 j); simp).symm]
    rw [ih (r + 1), show k + (r + 1) = (k + 1) + r by omega,
      show ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) by
        exact_mod_cast Nat.factorial_succ r]
    have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

private lemma inv_card_sum_const {ι : Type*} [Fintype ι] [Nonempty ι] (x : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, x = x := by
  have h : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

private lemma exists_sym_testFn {k : ℕ} {lam : ℝ} (hlam : lam < maynardSup k) :
    ∃ F : (Fin k → ℝ) → ℝ, Measurable F ∧ (∀ t, 0 ≤ F t) ∧ (∀ t ∈ standardSimplex k, F t ≤ 1) ∧
      (∀ σ : Equiv.Perm (Fin k), ∀ t, F (t ∘ σ) = F t) ∧ 0 < simplexIntegralI k F ∧
      lam * simplexIntegralI k F < ∑ m : Fin k, simplexIntegralJ k m F := by
  have hSne : {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ,
      IsSimplexTestFn k F ∧ r = simplexRatio k F}.Nonempty :=
    ⟨simplexRatio k (fun _ => 1), fun _ => 1, ⟨measurable_const, ⟨1, fun _ _ => by simp⟩, by
      rw [simplexI_eq]; have h0 := int_std_one_sub_sum_pow k 0
      simp only [pow_zero, one_pow] at h0 ⊢; rw [h0]; positivity⟩, rfl⟩
  obtain ⟨_, ⟨F₀, ⟨hF₀m, ⟨C₀, hF₀b⟩, hI₀p⟩, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlam
  set M : ℝ := max C₀ 1; have hMp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  set F₁ : (Fin k → ℝ) → ℝ := fun t => M⁻¹ * |F₀ t|
  have hF₁m : Measurable F₁ := (continuous_abs.measurable.comp hF₀m).const_mul M⁻¹
  have hF₁n : ∀ t, 0 ≤ F₁ t := fun _ => mul_nonneg (inv_nonneg.mpr hMp.le) (abs_nonneg _)
  have hF₁b : ∀ t ∈ standardSimplex k, |F₁ t| ≤ 1 := fun t ht =>
    abs_le_nn (hF₁n t) ((mul_le_mul_of_nonneg_left ((hF₀b t ht).trans (le_max_left C₀ 1))
      (inv_nonneg.mpr hMp.le)).trans_eq (inv_mul_cancel₀ hMp.ne'))
  have hI₁ : simplexIntegralI k F₁ = (M⁻¹) ^ 2 * simplexIntegralI k F₀ := by
    simp only [simplexI_eq, F₁, mul_pow, sq_abs, MeasureTheory.integral_const_mul]
  have hJ₁ : ∀ m : Fin k, (M⁻¹) ^ 2 * simplexIntegralJ k m F₀ ≤ simplexIntegralJ k m F₁ := by
    intro m
    rw [show (M⁻¹) ^ 2 * simplexIntegralJ k m F₀ = simplexIntegralJ k m (fun t => M⁻¹ * F₀ t) by
        simp only [simplexJ_eq, simplexMar_eq, intervalIntegral.integral_const_mul, mul_pow,
          MeasureTheory.integral_const_mul], simplexJ_eq, simplexJ_eq]
    refine MeasureTheory.setIntegral_mono_on
      (intOn_slc_mar_sq m (hF₀m.const_mul M⁻¹) zero_le_one fun t ht => by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hMp.le)]
        exact (mul_le_mul_of_nonneg_left ((hF₀b t ht).trans (le_max_left C₀ 1))
          (inv_nonneg.mpr hMp.le)).trans_eq (inv_mul_cancel₀ hMp.ne'))
      (intOn_slc_mar_sq m hF₁m zero_le_one hF₁b) (meas_slc k m) fun x hx => ?_
    rw [simplexMar_eq, simplexMar_eq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simp_rw [show ∀ u, F₁ (insertCoord m x u) = |M⁻¹ * F₀ (insertCoord m x u)| from fun u => by
        simp only [F₁, abs_mul, abs_of_nonneg (inv_nonneg.mpr hMp.le)]]
      exact intervalIntegral.abs_integral_le_integral_abs (sub_nonneg.mpr (mem_slc_iff.mp hx).2)) 2
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hNp : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set F : (Fin k → ℝ) → ℝ := fun t => Real.sqrt (N⁻¹ * ∑ σ : Equiv.Perm (Fin k), (F₁ (t ∘ σ)) ^ 2)
  have hcm : ∀ σ : Equiv.Perm (Fin k), Measurable (fun t : Fin k → ℝ => t ∘ σ) := fun σ =>
    Measurable.of_eval fun i => (continuous_apply (σ i)).measurable
  have hFm : Measurable F := ((Finset.measurable_sum _ fun σ _ =>
    (hF₁m.comp (hcm σ)).pow_const 2).const_mul N⁻¹).sqrt
  have hFn : ∀ t, 0 ≤ F t := fun _ => Real.sqrt_nonneg _
  have hsq1 : ∀ (σ : Equiv.Perm (Fin k)) {t : Fin k → ℝ}, t ∈ standardSimplex k →
      (F₁ (t ∘ σ)) ^ 2 ≤ 1 := fun σ t ht => by
    have hl := hF₁b (t ∘ σ) ((perm_std_iff σ t).mpr ht)
    rw [abs_of_nonneg (hF₁n _)] at hl; simpa using pow_le_pow_left₀ (hF₁n _) hl 2
  have hFb : ∀ t ∈ standardSimplex k, F t ≤ 1 := fun t ht => Real.sqrt_le_iff.mpr ⟨zero_le_one,
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hsq1 σ ht)
      (inv_nonneg.mpr hNp.le)).trans_eq (by rw [one_pow, inv_card_sum_const])⟩
  have hIF : simplexIntegralI k F = simplexIntegralI k F₁ := by
    rw [simplexI_eq, show (fun t => (F t) ^ 2) =
        fun t => N⁻¹ * ∑ σ : Equiv.Perm (Fin k), (F₁ (t ∘ σ)) ^ 2 from funext fun t =>
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hNp.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      MeasureTheory.integral_const_mul, integral_finset_sum_real _ fun (σ : Equiv.Perm (Fin k)) _ =>
        intOn_std_bdd (f := fun t => (F₁ (t ∘ σ)) ^ 2) ((hF₁m.comp (hcm σ)).pow_const 2) (C := 1)
          fun t ht => abs_le_nn (sq_nonneg _) (hsq1 σ ht)]
    simp_rw [setInt_comp_perm _ (fun t => (F₁ t) ^ 2)]; exact inv_card_sum_const _
  have hJF : ∑ m : Fin k, simplexIntegralJ k m F₁ ≤ ∑ m : Fin k, simplexIntegralJ k m F := by
    have hm : ∀ m : Fin k, N⁻¹ * ∑ σ : Equiv.Perm (Fin k), simplexIntegralJ k (σ.symm m) F₁ ≤
        simplexIntegralJ k m F := fun m => by
      have hσ : ∀ σ : Equiv.Perm (Fin k),
          Integrable (fun x => (simplexMarginal k m (fun t => F₁ (t ∘ σ)) x) ^ 2)
            (volume.restrict (sliceSimplex k m)) := fun σ =>
        intOn_slc_mar_sq m (hF₁m.comp (hcm σ)) zero_le_one
          fun t ht => hF₁b (t ∘ σ) ((perm_std_iff σ t).mpr ht)
      rw [show N⁻¹ * ∑ σ : Equiv.Perm (Fin k), simplexIntegralJ k (σ.symm m) F₁ =
            ∫ x in sliceSimplex k m, N⁻¹ * ∑ σ : Equiv.Perm (Fin k),
              (simplexMarginal k m (fun t => F₁ (t ∘ σ)) x) ^ 2 by
          rw [MeasureTheory.integral_const_mul, integral_finset_sum_real _ fun σ _ => hσ σ]
          exact congrArg (N⁻¹ * ·) (Finset.sum_congr rfl fun σ _ =>
            (simplexJ_comp_perm m σ F₁).symm), simplexJ_eq]
      refine MeasureTheory.setIntegral_mono_on
        ((integrable_finset_sum_real _ fun σ _ => hσ σ).const_mul N⁻¹)
        (intOn_slc_mar_sq m hFm zero_le_one fun t ht => abs_le_nn (hFn t) (hFb t ht))
        (meas_slc k m) fun x hx =>
        minkowski_rms_int (ι := Equiv.Perm (Fin k)) (sub_nonneg.mpr (mem_slc_iff.mp hx).2)
          (h := fun σ u => F₁ (insertCoord m x u ∘ σ)) (fun _ _ => hF₁n _)
          (fun σ => intervalInt_ins_bdd m (hF₁m.comp (hcm σ))
            (fun t ht => hF₁b (t ∘ σ) ((perm_std_iff σ t).mpr ht)) hx)
          (intervalInt_ins_bdd m hFm (fun t ht => abs_le_nn (hFn t) (hFb t ht)) hx)
    calc ∑ m : Fin k, simplexIntegralJ k m F₁
        = N⁻¹ * ∑ σ : Equiv.Perm (Fin k), ∑ m : Fin k, simplexIntegralJ k (σ.symm m) F₁ := by
          simp_rw [show ∀ σ : Equiv.Perm (Fin k), ∑ m : Fin k, simplexIntegralJ k (σ.symm m) F₁ =
              ∑ m : Fin k, simplexIntegralJ k m F₁ from
            fun σ => Fintype.sum_equiv σ.symm _ _ fun _ => rfl]; exact (inv_card_sum_const _).symm
      _ = ∑ m : Fin k, (N⁻¹ * ∑ σ : Equiv.Perm (Fin k), simplexIntegralJ k (σ.symm m) F₁) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ m : Fin k, simplexIntegralJ k m F := Finset.sum_le_sum fun m _ => hm m
  have hrat : lam * simplexIntegralI k F₀ < ∑ m : Fin k, simplexIntegralJ k m F₀ := by
    rwa [simplexR_eq, lt_div_iff₀ hI₀p] at hr
  refine ⟨F, hFm, hFn, hFb, fun τ t => by
      simp only [F]; congr 2; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl,
    by rw [hIF, hI₁]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr hMp)) hI₀p, ?_⟩
  rw [hIF, hI₁]
  exact ((by ring : lam * ((M⁻¹) ^ 2 * simplexIntegralI k F₀) =
      (M⁻¹) ^ 2 * (lam * simplexIntegralI k F₀)).trans_lt
    (mul_lt_mul_of_pos_left hrat (sq_pos_of_pos (inv_pos.mpr hMp)))).trans_le
    ((Finset.mul_sum ..).trans_le ((Finset.sum_le_sum fun m _ => hJ₁ m).trans hJF))

private lemma abs_sub_clamp_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |a - max 0 (min 1 b)| ≤ |a - b| := by
  by_cases h1 : b ≤ 0
  · rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1, sub_zero, abs_of_nonneg ha0,
      abs_of_nonneg (by linarith)]; linarith
  · push Not at h1; by_cases h2 : b ≤ 1
    · rw [min_eq_right h2, max_eq_right h1.le]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right zero_le_one,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma exists_cont_sym_testFn {k : ℕ} {lam : ℝ} (hlam : lam < maynardSup k) :
    ∃ g : (Fin k → ℝ) → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ σ : Equiv.Perm (Fin k), ∀ t, g (t ∘ σ) = g t) ∧ 0 < simplexIntegralI k g ∧
      lam * simplexIntegralI k g < ∑ m : Fin k, simplexIntegralJ k m g := by
  obtain ⟨F, hFm, hFn, hFb, hFs, hIF, hgap⟩ := exists_sym_testFn hlam
  set ε : ℝ := min (simplexIntegralI k F / 4)
    (((∑ m : Fin k, simplexIntegralJ k m F) - lam * simplexIntegralI k F) /
      (4 * (|lam| + (k : ℝ) + 1)))
  have hεp : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hgap) (by positivity))
  have hf₀i : Integrable ((standardSimplex k).indicator F) volume :=
    (intOn_std_bdd hFm fun t ht => abs_le_nn (hFn t) (hFb t ht)).integrable_indicator (meas_std k)
  obtain ⟨g₀, _, hεg₀, hg₀c, hg₀i⟩ := hf₀i.exists_hasCompactSupport_integral_sub_le hεp
  set g₁ : (Fin k → ℝ) → ℝ := fun t => max 0 (min 1 (g₀ t))
  have hg₁c : Continuous g₁ := continuous_const.max (continuous_const.min hg₀c)
  have hg₁r : ∀ t, 0 ≤ g₁ t ∧ g₁ t ≤ 1 := fun _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg₁L : ∫ t in standardSimplex k, |F t - g₁ t| ≤ ε := by
    obtain ⟨C, hC⟩ := (isCompact_genSimplex (Fin k)).exists_bound_of_continuousOn hg₀c.continuousOn
    exact (MeasureTheory.setIntegral_mono_on
      (intOn_std_abs_sub hFm hg₁c.measurable (fun t ht => abs_le_nn (hFn t) (hFb t ht))
        (fun t _ => abs_le_nn (hg₁r t).1 (hg₁r t).2))
      (intOn_std_abs_sub hFm hg₀c.measurable (fun t ht => abs_le_nn (hFn t) (hFb t ht))
        (fun t ht => by simpa [Real.norm_eq_abs] using hC t ht))
      (meas_std k) fun t ht => abs_sub_clamp_le (hFn t) (hFb t ht)).trans
      ((setIntegral_congr_fun (meas_std k) fun t ht => by
        simp [Set.indicator_of_mem ht, Real.norm_eq_abs]).trans_le
        ((MeasureTheory.setIntegral_le_integral (hf₀i.sub hg₀i).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hεg₀))
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hNp : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set g : (Fin k → ℝ) → ℝ := fun t => N⁻¹ * ∑ σ : Equiv.Perm (Fin k), g₁ (t ∘ σ)
  have hcc : ∀ σ : Equiv.Perm (Fin k), Continuous (fun t : Fin k → ℝ => t ∘ σ) := fun σ =>
    continuous_pi fun i => continuous_apply (σ i)
  have hgc : Continuous g := continuous_const.mul (by fun_prop)
  have hgr : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t =>
    ⟨mul_nonneg (inv_nonneg.mpr hNp.le) (Finset.sum_nonneg fun σ _ => (hg₁r (t ∘ σ)).1),
     (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
       (g := fun _ : Equiv.Perm (Fin k) => (1 : ℝ)) fun σ _ => (hg₁r (t ∘ σ)).2)
       (inv_nonneg.mpr hNp.le)).trans_eq (inv_card_sum_const 1)⟩
  have hgL : ∫ t in standardSimplex k, |F t - g t| ≤ ε := by
    have hσ : ∀ σ : Equiv.Perm (Fin k),
        IntegrableOn (fun t => |F (t ∘ σ) - g₁ (t ∘ σ)|) (standardSimplex k) volume := fun σ =>
      intOn_std_abs_sub (hFm.comp (hcc σ).measurable) (hg₁c.comp (hcc σ)).measurable
        (fun t ht => abs_le_nn (hFn _) (hFb _ ((perm_std_iff σ t).mpr ht)))
        (fun t _ => abs_le_nn (hg₁r _).1 (hg₁r _).2)
    exact (MeasureTheory.setIntegral_mono_on
      (intOn_std_abs_sub hFm hgc.measurable (fun t ht => abs_le_nn (hFn t) (hFb t ht))
        (fun t _ => abs_le_nn (hgr t).1 (hgr t).2))
      ((integrable_finset_sum_real _ fun σ _ => hσ σ).const_mul N⁻¹) (meas_std k) fun t _ => by
        rw [show F t - g t = N⁻¹ * ∑ σ : Equiv.Perm (Fin k), (F (t ∘ σ) - g₁ (t ∘ σ)) by
            simp only [g, Finset.sum_sub_distrib, hFs, mul_sub]; rw [inv_card_sum_const],
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hNp.le)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hNp.le)).trans
      ((by rw [MeasureTheory.integral_const_mul, integral_finset_sum_real _ fun σ _ => hσ σ]
           simp_rw [setInt_comp_perm _ (fun t => |F t - g₁ t|)]; exact inv_card_sum_const _ :
        ∫ t in standardSimplex k, N⁻¹ * ∑ σ : Equiv.Perm (Fin k), |F (t ∘ σ) - g₁ (t ∘ σ)| =
          ∫ t in standardSimplex k, |F t - g₁ t|).trans_le hg₁L)
  obtain ⟨hIg, hgg⟩ := preserve_gap_L1 hFm hgc.measurable
    (fun t ht => abs_le_nn (hFn t) (hFb t ht))
    (fun t _ => abs_le_nn (hgr t).1 (hgr t).2) hIF hgap hgL
  exact ⟨g, hgc, hgr, fun τ t => by
    simp only [g]; congr 1; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl, hIg, hgg⟩

private lemma boundary_shell_le {d A : ℕ} :
    ∫ t in standardSimplex (d + 1),
      {t : Fin (d + 1) → ℝ | 1 - ((d + 1 : ℕ) : ℝ) / (A : ℝ) < ∑ i, t i}.indicator
        (fun _ => (1 : ℝ)) t ≤ ((d + 1 : ℕ) : ℝ) / (A : ℝ) := by
  set k := d + 1; set α : ℝ := (k : ℝ) / (A : ℝ); have hα : 0 ≤ α := by positivity
  set B : Set (Fin k → ℝ) := {t | 1 - α < ∑ i, t i}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable)
  have hBi : IntegrableOn (B.indicator (fun _ => (1 : ℝ))) (standardSimplex k) volume :=
    intOn_std_bdd (measurable_const.indicator hBm) (C := 1) fun t _ => by
      by_cases h : t ∈ B <;> simp [Set.indicator, h]
  rw [integral_standardSimplex_eq_slice (0 : Fin k) _ hBi]
  have hle : ∀ x ∈ sliceSimplex k 0,
      ∫ u in (0 : ℝ)..(1 - ∑ i, x i), B.indicator (fun _ => (1 : ℝ)) (insertCoord 0 x u) ≤ α := by
    intro x hx; set s : ℝ := 1 - ∑ i, x i
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr (mem_slc_iff.mp hx).2),
      show (fun u => B.indicator (fun _ => (1 : ℝ)) (insertCoord 0 x u)) =
          (Set.Ioi (s - α)).indicator (fun _ => (1 : ℝ)) from funext fun u => by
        have hs : insertCoord 0 x u ∈ B ↔ s - α < u := by
          simp only [B, Set.mem_ofPred_eq, ins_sum, s]; constructor <;> intro h <;> linarith
        by_cases h : s - α < u <;> simp [Set.indicator, Set.mem_Ioi, hs, h],
      MeasureTheory.setIntegral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real]
    have hsub : Set.Ioc 0 s ∩ Set.Ioi (s - α) ⊆ Set.Ioc (s - α) s := fun _ hu => ⟨hu.2, hu.1.2⟩
    exact (ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)).trans_eq
      (by rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hα])
  have hint_l : IntegrableOn (fun x : {i : Fin k // i ≠ 0} → ℝ =>
      ∫ u in (0 : ℝ)..(1 - ∑ i, x i), B.indicator (fun _ => (1 : ℝ)) (insertCoord 0 x u))
      (sliceSimplex k 0) volume :=
    IntegrableOn.of_bound
      (lt_of_le_of_lt (vol_genSimplex_le_one {i : Fin k // i ≠ 0}) ENNReal.one_lt_top)
      (aesm_mar_slc (0 : Fin k) (measurable_const.indicator hBm)) α (by
        filter_upwards [ae_restrict_mem (meas_slc k 0)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg
          (sub_nonneg.mpr (mem_slc_iff.mp hx).2) fun u _ => by
            by_cases h : insertCoord 0 x u ∈ B <;> simp [Set.indicator, h])]; exact hle x hx)
  exact (MeasureTheory.setIntegral_mono_on hint_l (integrableOn_const (ne_of_lt (lt_of_le_of_lt
    (vol_genSimplex_le_one {i : Fin k // i ≠ 0}) ENNReal.one_lt_top))) (meas_slc k 0) hle).trans
    ((by simp [smul_eq_mul] : ∫ _x in sliceSimplex k 0, α =
        volume.real (sliceSimplex k 0) * α).trans_le ((mul_le_mul_of_nonneg_right
      (vol_real_le_one (vol_genSimplex_le_one _)) hα).trans_eq (one_mul α)))

/-- For every `d ≥ 1` and every `λ < M_{d+1}`, there exist a grid resolution `A ≥ 1` and a
symmetric grid table `c` on `discreteSimplex (d + 1) A` with `0 < discreteIntegralI (d + 1) A c`
and `λ * discreteIntegralI (d + 1) A c < (d + 1) * discreteIntegralJ d A c`. -/
theorem exists_symmetric_grid_table_of_lt_maynardSup {d : ℕ} (_hd : 1 ≤ d) {lam : ℝ}
    (hlam : lam < maynardSup (d + 1)) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ c : (Fin (d + 1) → ℕ) → ℝ,
      IsSymmetricGridTable (d + 1) A c ∧ 0 < discreteIntegralI (d + 1) A c ∧
      lam * discreteIntegralI (d + 1) A c < ((d + 1 : ℕ) : ℝ) * discreteIntegralJ d A c := by
  set k := d + 1
  obtain ⟨g, hgc, hgr, hgs, hIg, hgap⟩ := exists_cont_sym_testFn hlam
  set ε : ℝ := min (simplexIntegralI k g / 4)
    (((∑ m : Fin k, simplexIntegralJ k m g) - lam * simplexIntegralI k g) /
      (4 * (|lam| + (k : ℝ) + 1)))
  have hεp : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hgap) (by positivity))
  obtain ⟨δ, hδp, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_genSimplex (Fin k)).uniformContinuousOn_of_continuous hgc.continuousOn)
    (ε / 2) (half_pos hεp)
  set A : ℕ := max 1 (max (⌊δ⁻¹⌋₊ + 1) (⌈(2 * (k : ℝ)) / ε⌉₊))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAp : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hA1)
  have hAinv : (A : ℝ)⁻¹ < δ := (inv_strictAnti₀ (inv_pos.mpr hδp) (lt_of_lt_of_le
    (by push_cast; exact Nat.lt_floor_add_one _)
    (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))))).trans_eq (inv_inv δ)
  have hkA : (k : ℝ) / (A : ℝ) ≤ ε / 2 := by
    have h2 : (2 * (k : ℝ)) / ε ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_div_iff₀ hAp (by norm_num : (0 : ℝ) < 2)]; linarith [(div_le_iff₀ hεp).mp h2]
  let c : (Fin k → ℕ) → ℝ :=
    fun a => if a ∈ discreteSimplex k A then g (fun i => (a i : ℝ) / (A : ℝ)) else 0
  have hc : IsSymmetricGridTable k A c := isSymGrid_of_fn hgr hgs
  set H : (Fin k → ℝ) → ℝ := gridStepFn k A c
  have hHm : Measurable H := meas_gridStep hA1 hc
  have hHr : ∀ t, 0 ≤ H t ∧ H t ≤ 1 := gridStep_Icc hc
  set B : Set (Fin k → ℝ) := {t | 1 - (k : ℝ) / (A : ℝ) < ∑ i, t i}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable)
  have hL1 : ∫ t in standardSimplex k, |g t - H t| ≤ ε := by
    have hic : IntegrableOn (fun _ : Fin k → ℝ => ε / 2) (standardSimplex k) volume :=
      integrableOn_const (ne_of_lt (lt_of_le_of_lt (vol_genSimplex_le_one (Fin k))
        ENNReal.one_lt_top))
    have hiB : IntegrableOn (B.indicator (fun _ => (1 : ℝ))) (standardSimplex k) volume :=
      intOn_std_bdd (measurable_const.indicator hBm) (C := 1) fun t _ => by
        by_cases h : t ∈ B <;> simp [Set.indicator, h]
    have hpt : ∀ t ∈ standardSimplex k, |g t - H t| ≤ ε / 2 + B.indicator (fun _ => (1 : ℝ)) t := by
      intro t ht; by_cases hB : t ∈ B
      · rw [Set.indicator_of_mem hB]
        have : |g t - H t| ≤ 1 := abs_le.mpr
          ⟨by linarith [(hgr t).1, (hHr t).2], by linarith [(hgr t).2, (hHr t).1]⟩
        linarith
      · rw [Set.indicator_of_notMem hB, add_zero]
        have hsl : ∑ i : Fin k, t i ≤ 1 - (k : ℝ) / (A : ℝ) := not_lt.mp hB
        set a : Fin k → ℕ := fun i => ⌊(A : ℝ) * t i⌋₊
        set s : Fin k → ℝ := fun i => (a i : ℝ) / (A : ℝ)
        have ham : a ∈ discreteSimplex k A := by
          rw [mem_discreteSimplex_iff]
          have hsr : ∑ i : Fin k, ((a i : ℝ) + 1) ≤ (A : ℝ) := by
            calc ∑ i : Fin k, ((a i : ℝ) + 1)
                ≤ ∑ i : Fin k, ((A : ℝ) * t i + 1) := Finset.sum_le_sum fun i _ => by
                  linarith [Nat.floor_le (mul_nonneg hAp.le ((mem_std_iff.mp ht).1 i))]
              _ = (A : ℝ) * (∑ i : Fin k, t i) + (k : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [k]
              _ ≤ (A : ℝ) * (1 - (k : ℝ) / (A : ℝ)) + (k : ℝ) := by
                  linarith [mul_le_mul_of_nonneg_left hsl hAp.le]
              _ = (A : ℝ) := by field_simp [hAp.ne']; ring
          have hsn : ∑ i : Fin k, (a i + 1) ≤ A := by exact_mod_cast hsr
          exact ⟨fun i => by
            have := Finset.single_le_sum (f := fun j => a j + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i); omega, hsn⟩
        have hsm : s ∈ standardSimplex k := ⟨fun i => div_nonneg (Nat.cast_nonneg _) hAp.le,
          (Finset.sum_le_sum fun i _ => (div_le_iff₀' hAp).mpr
            (Nat.floor_le (mul_nonneg hAp.le ((mem_std_iff.mp ht).1 i)))).trans
              (mem_std_iff.mp ht).2⟩
        have hdt : dist t s < δ := by
          rw [dist_pi_lt_iff hδp]; intro i; rw [Real.dist_eq]
          have hlo := Nat.floor_le (mul_nonneg hAp.le ((mem_std_iff.mp ht).1 i))
          have hhi := Nat.lt_floor_add_one ((A : ℝ) * t i)
          have hts : t i - s i < (A : ℝ)⁻¹ := by
            have : (A : ℝ) * (t i - s i) < 1 := by
              have : (A : ℝ) * s i = (a i : ℝ) := mul_div_cancel₀ _ hAp.ne'; linarith
            rwa [← lt_div_iff₀' hAp, one_div] at this
          rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' hAp).mpr hlo))]; exact hts.trans hAinv
        rw [show H t = g s by
          simp only [H, gridStepFn_def, ite_eq_left_iff.mpr fun h => absurd (mem_std_iff.mp ht).1 h,
            c, ite_eq_left_iff.mpr fun h => absurd ham h, a, s]]
        exact le_of_lt (by simpa [Real.dist_eq] using hδ t ht s hsm hdt)
    exact (MeasureTheory.setIntegral_mono_on (intOn_std_abs_sub hgc.measurable hHm
      (fun t _ => abs_le_nn (hgr t).1 (hgr t).2) (fun t _ => abs_le_nn (hHr t).1 (hHr t).2))
      (hic.add hiB) (meas_std k) hpt).trans ((MeasureTheory.integral_add hic hiB).trans_le
        ((add_le_add (show (∫ _t in standardSimplex k, ε / 2) ≤ 1 * (ε / 2) by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (vol_real_le_one (vol_genSimplex_le_one (Fin k))) (half_pos hεp).le)
          boundary_shell_le).trans (by linarith)))
  obtain ⟨hIH, hgapH⟩ := preserve_gap_L1 hgc.measurable hHm
    (fun t _ => abs_le_nn (hgr t).1 (hgr t).2)
    (fun t _ => abs_le_nn (hHr t).1 (hHr t).2) hIg hgap hL1
  refine ⟨A, hA1, c, hc, by rwa [← simplexIntegralI_gridStepFn hA1 hc], ?_⟩
  rw [← simplexIntegralI_gridStepFn hA1 hc]
  rwa [show ∑ m : Fin (d + 1), simplexIntegralJ (d + 1) m H =
      ((d + 1 : ℕ) : ℝ) * discreteIntegralJ d A c by
    simp_rw [show ∀ m : Fin (d + 1), simplexIntegralJ (d + 1) m H = discreteIntegralJ d A c from
      fun m => simplexIntegralJ_gridStepFn hA1 m hc,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]] at hgapH

/-! ### Explicit Variational Lower Bounds -/

private lemma int_poly5_std (k s : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ t in standardSimplex k,
        (c₀ * (1 - ∑ i : Fin k, t i) ^ s + c₁ * (1 - ∑ i : Fin k, t i) ^ (s + 1) +
          c₂ * (1 - ∑ i : Fin k, t i) ^ (s + 2) + c₃ * (1 - ∑ i : Fin k, t i) ^ (s + 3) +
          c₄ * (1 - ∑ i : Fin k, t i) ^ (s + 4)) =
      (c₀ * (s.factorial : ℝ) * ((k + s + 1 : ℕ) : ℝ) * ((k + s + 2 : ℕ) : ℝ) *
          ((k + s + 3 : ℕ) : ℝ) * ((k + s + 4 : ℕ) : ℝ) +
        c₁ * ((s + 1).factorial : ℝ) * ((k + s + 2 : ℕ) : ℝ) *
          ((k + s + 3 : ℕ) : ℝ) * ((k + s + 4 : ℕ) : ℝ) +
        c₂ * ((s + 2).factorial : ℝ) * ((k + s + 3 : ℕ) : ℝ) * ((k + s + 4 : ℕ) : ℝ) +
        c₃ * ((s + 3).factorial : ℝ) * ((k + s + 4 : ℕ) : ℝ) +
        c₄ * ((s + 4).factorial : ℝ)) / (((k + s + 4).factorial : ℕ) : ℝ) := by
  let cf : Fin 5 → ℝ := fun j => match j with
    | ⟨0, _⟩ => c₀ | ⟨1, _⟩ => c₁ | ⟨2, _⟩ => c₂ | ⟨3, _⟩ => c₃ | ⟨4, _⟩ => c₄
  have hcmp : IsCompact (standardSimplex k) := isCompact_genSimplex (Fin k)
  rw [show (fun t : Fin k → ℝ => c₀ * (1 - ∑ i, t i) ^ s + c₁ * (1 - ∑ i, t i) ^ (s + 1) +
        c₂ * (1 - ∑ i, t i) ^ (s + 2) + c₃ * (1 - ∑ i, t i) ^ (s + 3) +
        c₄ * (1 - ∑ i, t i) ^ (s + 4)) =
      fun t => ∑ j : Fin 5, cf j * (1 - ∑ i, t i) ^ (s + (j : ℕ)) from funext fun _ => by
        simp only [Fin.sum_univ_five, cf, Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, add_zero],
    integral_finset_sum_real _ fun j _ => ((by fun_prop : Continuous fun t : Fin k → ℝ =>
      cf j * (1 - ∑ i, t i) ^ (s + (j : ℕ))).continuousOn.integrableOn_compact hcmp)]
  simp_rw [MeasureTheory.integral_const_mul, int_std_one_sub_sum_pow]
  simp only [Fin.sum_univ_five, cf, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, add_zero]
  set n := k + s
  have hne : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show k + (s + 1) = n + 1 by omega, show k + (s + 2) = n + 2 by omega,
    show k + (s + 3) = n + 3 by omega, show k + (s + 4) = n + 4 by omega,
    Nat.factorial_succ (n + 3), Nat.factorial_succ (n + 2),
    Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast; field_simp [hne]; ring

/-- Explicit lower bound `3 < M_50` on the Maynard-Tao variational supremum, witnessed by the
quadratic polynomial `F(t) = 1 - 32(1 - ∑ t_i) + 2000(1 - ∑ t_i)^2` on `Δ_50`. -/
theorem maynardSup_fifty_gt_three : (3 : ℝ) < maynardSup 50 := by
  set F : (Fin 50 → ℝ) → ℝ :=
    fun t => 1 - 32 * (1 - ∑ i : Fin 50, t i) + 2000 * (1 - ∑ i : Fin 50, t i) ^ 2
  have hFc : Continuous F := by fun_prop
  have hI : simplexIntegralI 50 F = (81350664 : ℝ) / ((Nat.factorial 54 : ℕ) : ℝ) := by
    rw [simplexI_eq, show (fun t : Fin 50 → ℝ => (F t) ^ 2) = fun t =>
        (1 : ℝ) * (1 - ∑ i, t i) ^ 0 + (-64) * (1 - ∑ i, t i) ^ 1 + 5024 * (1 - ∑ i, t i) ^ 2 +
          (-128000) * (1 - ∑ i, t i) ^ 3 + 4000000 * (1 - ∑ i, t i) ^ 4 from
        funext fun t => by simp only [F]; ring,
      int_poly5_std 50 0 1 (-64) 5024 (-128000) 4000000]
    congr 1; norm_num [Nat.factorial]
  have hJ : ∀ m : Fin 50, simplexIntegralJ 50 m F =
      (278635600 : ℝ) / ((Nat.factorial 55 : ℕ) : ℝ) := fun m => by
    have hmar : ∀ x : {i : Fin 50 // i ≠ m} → ℝ, simplexMarginal 50 m F x =
        (1 - ∑ i, x i) - 16 * (1 - ∑ i, x i) ^ 2 + (2000 / 3 : ℝ) * (1 - ∑ i, x i) ^ 3 := by
      intro x; set y : ℝ := 1 - ∑ i, x i
      rw [simplexMar_eq, show (fun u => F (insertCoord m x u)) =
          fun u => 1 - 32 * (y - u) + 2000 * (y - u) ^ 2 from funext fun u => by
            simp only [F, ins_sum, y]; ring,
        intervalIntegral.integral_comp_sub_left (fun v => 1 - 32 * v + 2000 * v ^ 2) y,
        sub_self, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun v => v - 16 * v ^ 2 + (2000 / 3 : ℝ) * v ^ 3)
          (fun v _ => by
            convert (((hasDerivAt_id v).sub ((hasDerivAt_pow 2 v).const_mul 16)).add
              ((hasDerivAt_pow 3 v).const_mul (2000 / 3 : ℝ))) using 1
            · ext w; simp
            · norm_num; ring)
          ((by fun_prop : Continuous fun v : ℝ =>
            1 - 32 * v + 2000 * v ^ 2).intervalIntegrable _ _)]
      ring
    rw [simplexJ_eq, int_slc_eq_std m (sliceEquiv m)]
    simp_rw [hmar, show ∀ y : Fin 49 → ℝ,
        ∑ i, MeasurableEquiv.piCongrLeft (fun _ => ℝ) (sliceEquiv m) y i = ∑ j : Fin 49, y j from
      fun y => (Fintype.sum_equiv (sliceEquiv m) _ _ fun j => by
        change y j = Equiv.piCongrLeft (fun _ => ℝ) (sliceEquiv m) y (sliceEquiv m j); simp).symm]
    rw [show (fun y : Fin 49 → ℝ => ((1 - ∑ j, y j) - 16 * (1 - ∑ j, y j) ^ 2 +
          (2000 / 3 : ℝ) * (1 - ∑ j, y j) ^ 3) ^ 2) = fun y =>
        (1 : ℝ) * (1 - ∑ j, y j) ^ 2 + (-32) * (1 - ∑ j, y j) ^ 3 +
          (4768 / 3) * (1 - ∑ j, y j) ^ 4 + (-64000 / 3) * (1 - ∑ j, y j) ^ 5 +
          (4000000 / 9) * (1 - ∑ j, y j) ^ 6 from funext fun _ => by ring,
      int_poly5_std 49 2 1 (-32) (4768 / 3) (-64000 / 3) (4000000 / 9)]
    congr 1; norm_num [Nat.factorial]
  have hIp : 0 < simplexIntegralI 50 F := by rw [hI]; positivity
  obtain ⟨C, hC⟩ := (isCompact_genSimplex (Fin 50)).exists_bound_of_continuousOn hFc.continuousOn
  refine (lt_of_lt_of_le (b := simplexRatio 50 F) ?_ (simplexRatio_le_maynardSup
    ⟨hFc.measurable, ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩, hIp⟩))
  rw [simplexR_eq, lt_div_iff₀ hIp]
  simp_rw [hJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hI]
  rw [Nat.factorial_succ 54]; push_cast
  have h54p : (0 : ℝ) < ((Nat.factorial 54 : ℕ) : ℝ) := by positivity
  simpa [mul_div_assoc] using (show (3 : ℝ) * 81350664 / ((Nat.factorial 54 : ℕ) : ℝ) <
      50 * 278635600 / (55 * ((Nat.factorial 54 : ℕ) : ℝ)) by
    rw [div_lt_div_iff₀ h54p (by positivity)]; nlinarith)

private lemma maynardG_int_aux {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, maynardG A T t = Real.log (1 + A * T) / A) ∧
    (factorNormSq T (maynardG A T) = T / (1 + A * T)) ∧
    (∫ t in (0 : ℝ)..T, t * (maynardG A T t) ^ 2 =
      (Real.log (1 + A * T) - A * T / (1 + A * T)) / A ^ 2) ∧
    (factorVar T (maynardG A T) ≤ (1 + A * T) / A ^ 2) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < 1 + A * t := fun t ht => by
    rw [Set.uIcc_of_le hT.le] at ht; nlinarith [ht.1]
  have hEq : ∀ t ∈ Set.uIcc (0 : ℝ) T, maynardG A T t = (1 + A * t)⁻¹ := fun t ht => by
    rw [Set.uIcc_of_le hT.le] at ht; exact maynardG_inv ht.1 ht.2
  have hci : ContinuousOn (fun t => (1 + A * t)⁻¹) (Set.uIcc (0 : ℝ) T) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).inv₀
      fun t ht => (hpos t ht).ne'
  have hcsq : ContinuousOn (fun t => ((1 + A * t)⁻¹) ^ 2) (Set.uIcc (0 : ℝ) T) := hci.pow 2
  have hdl : ∀ t : ℝ, HasDerivAt (fun x => 1 + A * x) A t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul A).const_add 1
  have h1AT : 0 < 1 + A * T := by positivity
  have h1 : ∫ t in (0 : ℝ)..T, maynardG A T t = Real.log (1 + A * T) / A := by
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by convert ((hdl t).log (hpos t ht).ne').div_const A using 1
                      field_simp [hA.ne', (hpos t ht).ne']) hci.intervalIntegrable]; simp
  have h2 : factorNormSq T (maynardG A T) = T / (1 + A * T) := by
    rw [factorNS_eq, intervalIntegral.integral_congr fun t ht => by rw [hEq t ht]]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x => -(A * (1 + A * x))⁻¹) (((1 + A * t)⁻¹) ^ 2) t := fun t ht => by
      convert (((hdl t).const_mul A).inv (mul_ne_zero hA.ne' (hpos t ht).ne')).neg using 1
      field_simp [hA.ne', (hpos t ht).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcsq.intervalIntegrable]
    simp only [mul_zero, add_zero, mul_one]; field_simp [hA.ne', h1AT.ne']; ring
  have h3 : ∫ t in (0 : ℝ)..T, t * (maynardG A T t) ^ 2 =
      (Real.log (1 + A * T) - A * T / (1 + A * T)) / A ^ 2 := by
    rw [intervalIntegral.integral_congr fun t ht => by rw [hEq t ht]]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x => (Real.log (1 + A * x) + (1 + A * x)⁻¹) / A ^ 2)
          (t * ((1 + A * t)⁻¹) ^ 2) t := fun t ht => by
      have hne : 1 + A * t ≠ 0 := (hpos t ht).ne'
      convert ((((hdl t).log hne).add ((hdl t).inv hne)).div_const (A ^ 2)) using 1
      field_simp [hA.ne', hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (continuousOn_id.mul hcsq).intervalIntegrable]
    simp only [mul_zero, add_zero, Real.log_one, inv_one, zero_add]
    field_simp [hA.ne', h1AT.ne']; ring
  refine ⟨h1, h2, h3, ?_⟩
  set g := maynardG A T; set μ := factorMean T g
  have hg2p : 0 < factorNormSq T g := by rw [h2]; positivity
  have hsq : ∫ t in (0 : ℝ)..T, t ^ 2 * (g t) ^ 2 ≤ T / A ^ 2 := by
    rw [intervalIntegral.integral_congr fun t ht => by rw [hEq t ht]]
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using
      (intervalIntegral.integral_mono_on hT.le
        ((continuousOn_id.pow 2).mul hcsq).intervalIntegrable intervalIntegrable_const
        fun t ht => by
          have htp : 0 < 1 + A * t := by nlinarith [ht.1]
          rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos htp) (sq_pos_of_pos hA)]
          nlinarith [ht.1] :
        ∫ t in (0 : ℝ)..T, t ^ 2 * ((1 + A * t)⁻¹) ^ 2 ≤ ∫ _t in (0 : ℝ)..T, (1 / A ^ 2))
  have hgc : ContinuousOn (fun t => (g t) ^ 2) (Set.uIcc 0 T) := (hci.congr hEq).pow 2
  have heq : ∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2 =
      (∫ t in (0 : ℝ)..T, t ^ 2 * (g t) ^ 2) - μ ^ 2 * factorNormSq T g := by
    have hi1 : IntervalIntegrable (fun t => t * (g t) ^ 2) volume 0 T :=
      (continuousOn_id.mul hgc).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => t ^ 2 * (g t) ^ 2) volume 0 T :=
      ((continuousOn_id.pow 2).mul hgc).intervalIntegrable
    rw [show (fun t => (t - μ) ^ 2 * (g t) ^ 2) = fun t =>
          (t ^ 2 * (g t) ^ 2 - (2 * μ) * (t * (g t) ^ 2)) + μ ^ 2 * (g t) ^ 2 by ext t; ring,
      intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μ)))
        (hgc.intervalIntegrable.const_mul (μ ^ 2)),
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ∫ t in (0 : ℝ)..T, t * (g t) ^ 2 = μ * factorNormSq T g from
        (div_mul_cancel₀ _ hg2p.ne').symm, ← factorNS_eq]; ring
  rw [factorVr_eq]
  exact (div_le_div_of_nonneg_right (by rw [heq]; linarith [mul_nonneg (sq_nonneg μ) hg2p.le] :
    ∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2 ≤ T / A ^ 2) hg2p.le).trans_eq
    (by rw [h2]; field_simp [hA.ne', hT.ne', h1AT.ne'])

private lemma exp_nat_gt_lt {n : ℕ} (hn : n ≠ 0) :
    (2.7182818283 : ℝ) ^ n < Real.exp (n : ℝ) ∧ Real.exp (n : ℝ) < (2.7182818286 : ℝ) ^ n := by
  rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]
  exact ⟨pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hn,
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hn⟩

/-- Explicit lower bound `4 < M_1000` on the Maynard-Tao variational supremum, witnessed by the
product test function with factor `maynardG 7560 (3 / 50)`. -/
theorem maynardSup_thousand_gt_four : (4 : ℝ) < maynardSup 1000 := by
  set A : ℝ := 7560; set T : ℝ := 3 / 50
  have hA : 0 < A := by norm_num [A]
  have hT : 0 < T := by norm_num [T]
  have h1AT : 1 + A * T = 2273 / 5 := by norm_num [A, T]
  set L : ℝ := Real.log (1 + A * T)
  have h6 := exp_nat_gt_lt (n := 6) (by norm_num)
  have hLgt : (61 / 10 : ℝ) < L := by
    rw [show L = Real.log (2273 / 5) by simp only [L, h1AT], Real.lt_log_iff_exp_lt (by norm_num),
      show Real.exp (61 / 10 : ℝ) = Real.exp (6 : ℕ) * Real.exp (1 / 10 : ℝ) by
        rw [← Real.exp_add]; norm_num]
    have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
      (inv_inv _).symm.trans_le ((inv_anti₀ (by norm_num) h1).trans_eq (by norm_num))
    nlinarith [Real.exp_pos (6 : ℕ), show (2.7182818286 : ℝ) ^ 6 * (10 / 9) < 2273 / 5 by norm_num]
  have hLlt : L < (62 / 10 : ℝ) := by
    rw [show L = Real.log (2273 / 5) by simp only [L, h1AT], Real.log_lt_iff_lt_exp (by norm_num),
      show Real.exp (62 / 10 : ℝ) = Real.exp (6 : ℕ) * Real.exp (1 / 5 : ℝ) by
        rw [← Real.exp_add]; norm_num]
    have h2 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    nlinarith [Real.exp_pos (6 : ℕ),
      show (2273 / 5 : ℝ) < (2.7182818283 : ℝ) ^ 6 * (6 / 5) by norm_num]
  obtain ⟨hg1, hg2, hg3, hvar⟩ := maynardG_int_aux hA hT
  have h1ATp : 0 < 1 + A * T := by rw [h1AT]; norm_num
  have hμle : ((1000 - 1 : ℕ) : ℝ) * factorMean T (maynardG A T) < 69 / 100 := by
    rw [show factorMean T (maynardG A T) = ((1 + A * T) * L - A * T) / (A ^ 2 * T) by
        rw [factorMn_eq, hg3, hg2]; field_simp [hA.ne', hT.ne', h1ATp.ne']; ring,
      show ((1000 - 1 : ℕ) : ℝ) = 999 by norm_num, h1AT,
      show A * T = 2268 / 5 by norm_num [A, T], show A ^ 2 * T = 3429216 by norm_num [A, T]]
    linarith
  have hbd := maynardSup_ge_prod_bound (k := 1000) (isProductFactor_maynardG hA hT)
    (by rw [show 1 - T = 94 / 100 by norm_num [T]]; linarith)
  have hmain : (49 / 10 : ℝ) <
      (1000 : ℝ) * ((∫ t in (0 : ℝ)..T, maynardG A T t) ^ 2 / factorNormSq T (maynardG A T)) := by
    rw [hg1, hg2, show (1000 : ℝ) * ((L / A) ^ 2 / (T / (1 + A * T))) =
        1000 * (1 + A * T) / (A ^ 2 * T) * L ^ 2 by field_simp [hA.ne', hT.ne', h1ATp.ne'],
      h1AT, show A ^ 2 * T = 3429216 by norm_num [A, T]]; nlinarith
  have hrem : ((1000 - 1 : ℕ) : ℝ) * factorVar T (maynardG A T) /
      (1 - T - ((1000 - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 < 15 / 100 := by
    have hdg : (1 / 4 : ℝ) < 1 - T - ((1000 - 1 : ℕ) : ℝ) * factorMean T (maynardG A T) := by
      rw [show 1 - T = 94 / 100 by norm_num [T]]; linarith
    have hdsq : (1 / 16 : ℝ) <
        (1 - T - ((1000 - 1 : ℕ) : ℝ) * factorMean T (maynardG A T)) ^ 2 := by nlinarith
    have hnl : ((1000 - 1 : ℕ) : ℝ) * factorVar T (maynardG A T) ≤
        999 * ((2273 / 5 : ℝ) / 7560 ^ 2) := by
      rw [show ((1000 - 1 : ℕ) : ℝ) = 999 by norm_num]
      exact mul_le_mul_of_nonneg_left (by simpa [A, h1AT] using hvar) (by norm_num)
    rw [div_lt_iff₀ (lt_trans (by norm_num) hdsq)]; linarith
  exact (by nlinarith : (4 : ℝ) < _).trans_le hbd

/-- Explicit quantitative threshold `4 m < M_k` whenever `m ≥ 1` and
`k ≥ ⌈10^5 m^2 exp(4 m)⌉`. -/
theorem maynardSup_gt_four_mul_of_ge {m k : ℕ} (hm : 1 ≤ m)
    (hk : ⌈(100000 : ℝ) * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ))⌉₊ ≤ k) :
    4 * (m : ℝ) < maynardSup k := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmp : (0 : ℝ) < (m : ℝ) := by linarith
  have hkr : (100000 : ℝ) * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hge := maynardSup_ge_log_sub (k := k) (by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 4 * (m : ℝ))
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact_mod_cast (by nlinarith : (2 : ℝ) ≤ (k : ℝ)))
  set x₀ : ℝ := Real.log ((100000 : ℝ) * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ)))
  have hx₀x : x₀ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hkr
  have hx₀eq : x₀ = Real.log 100000 + 2 * Real.log (m : ℝ) + 4 * (m : ℝ) := by
    simp only [x₀]; rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 hmp.ne'), Real.log_pow, Real.log_exp]
    push_cast; ring
  have hl10 : (10 : ℝ) < Real.log 100000 := by
    have h := (exp_nat_gt_lt (n := 10) (by norm_num)).2; norm_num at h
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (h.trans (by norm_num))
  have hl12 : Real.log 100000 < (12 : ℝ) := by
    have h := (exp_nat_gt_lt (n := 12) (by norm_num)).1; norm_num at h
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr ((by norm_num : (100000 : ℝ) < _).trans h)
  have hl16 : Real.log 16 < (4 : ℝ) := by
    have h := (exp_nat_gt_lt (n := 4) (by norm_num)).1; norm_num at h
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr ((by norm_num : (16 : ℝ) < _).trans h)
  have hx2 : (2 : ℝ) ≤ x₀ := by linarith [Real.log_nonneg hm1]
  have hd : ∀ t : ℝ, 2 < t → HasDerivAt (fun s : ℝ => s - 2 * Real.log s - 2) (1 - 2 * t⁻¹) t :=
    fun t ht => by
      simpa using ((hasDerivAt_id t).sub
        ((Real.hasDerivAt_log (ne_of_gt (by linarith))).const_mul 2)).sub_const 2
  have hf_le := (monotoneOn_of_deriv_nonneg (f := fun t : ℝ => t - 2 * Real.log t - 2)
    (convex_Ici 2) ((continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono
      fun t ht => Set.mem_compl_singleton_iff.mpr
        (ne_of_gt (by linarith [Set.mem_Ici.mp ht]))))).sub continuousOn_const)
    (fun t ht => (hd t (by simpa [interior_Ici] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht_gt : (2 : ℝ) < t := by simpa [interior_Ici] using ht
      rw [(hd t ht_gt).deriv]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) ht_gt.le]))
    hx2 (hx2.trans hx₀x) hx₀x
  have hlogx₀ : Real.log x₀ < 4 + Real.log (m : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith [Real.log_le_sub_one_of_pos hmp] :
      x₀ ≤ 16 * (m : ℝ))).trans_lt (by rw [Real.log_mul (by norm_num) hmp.ne']; linarith)
  exact ((by linarith : 4 * (m : ℝ) < x₀ - 2 * Real.log x₀ - 2).trans_le hf_le).trans_le hge

/-! ### Non-Degenerate Witness Examples -/

private example : ∃ c : (Fin 2 → ℕ) → ℝ,
    IsSymmetricGridTable 2 3 c ∧ 0 < discreteIntegralI 2 3 c ∧ 0 < discreteIntegralJ 1 3 c := by
  let c : (Fin 2 → ℕ) → ℝ := fun a => if a ∈ discreteSimplex 2 3 then 1 / 2 else 0
  have h00 : (fun _ : Fin 2 => (0 : ℕ)) ∈ discreteSimplex 2 3 :=
    mem_discreteSimplex_iff.mpr ⟨fun _ => by decide, by decide⟩
  have h1 : 0 < discreteIntegralI 2 3 c := by
    rw [discreteIntegralI_def]
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by simp [c, h00] : (0 : ℝ) < (c (fun _ => 0)) ^ 2)
      (Finset.single_le_sum (f := fun a => (c a) ^ 2) (fun _ _ => sq_nonneg _) h00))
  have h2 : 0 < discreteIntegralJ 1 3 c := by
    rw [discreteIntegralJ_def]
    have hsp : 0 < ∑ r₀ ∈ Finset.range 3, c (Fin.snoc (fun _ : Fin 1 => 0) r₀) :=
      lt_of_lt_of_le (by
          rw [show Fin.snoc (fun _ : Fin 1 => (0 : ℕ)) 0 = fun _ : Fin 2 => (0 : ℕ) from
            funext fun i => by fin_cases i <;> rfl]; simp [c, h00] :
          (0 : ℝ) < c (Fin.snoc (fun _ : Fin 1 => 0) 0))
        (Finset.single_le_sum (f := fun r₀ => c (Fin.snoc (fun _ : Fin 1 => 0) r₀))
          (fun r₀ _ => by dsimp only [c]; split_ifs <;> norm_num) (by decide : 0 ∈ Finset.range 3))
    exact mul_pos (by norm_num) (lt_of_lt_of_le (sq_pos_of_pos hsp)
      (Finset.single_le_sum (f := fun a' => (∑ r₀ ∈ Finset.range 3, c (Fin.snoc a' r₀)) ^ 2)
        (fun _ _ => sq_nonneg _) (by simp [Fintype.mem_piFinset])))
  exact ⟨c, isSymGrid_of_fn (g := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ _ => rfl), h1, h2⟩

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.SimplexDiscretization
