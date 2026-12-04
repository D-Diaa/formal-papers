module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# Zero-Shrinkage Additive Splitting and Multiplicative Cartan Lemma

This module provides the analytic core for solving holomorphic matrix difference equations:

1. **Matrix normed-algebra and holomorphy helpers** under `Matrix.Norms.Operator`: entrywise
   characterization of `DifferentiableAt`/`DifferentiableOn`/`Differentiable`, holomorphy of
   matrix inversion, Neumann-series bounds on `(1 + X)⁻¹ - 1`, and uniform holomorphic limits of
   geometrically Cauchy matrix sequences.
2. **Zero-shrinkage additive splitting (`exists_additive_splitting_of_cutoff`)**: given open
   $U_1, U_2 \subseteq \mathbb{C}$ and a smooth cutoff $\chi$ transitioning inside a bounded part
   of $U_1 \cap U_2$, every bounded holomorphic $G$ on $U_1 \cap U_2$ splits as $G = T_1 - T_2$
   with $T_i$ holomorphic on all of $U_i$ (zero shrinkage) and operator norm bounded by
   `additiveSplitConst R Md * B`, plus decay $T_2 \to 0$ along `cobounded ℂ` when $U_1 \cap U_2$
   is bounded.
3. **Multiplicative Cartan lemma (`exists_cartan_splitting_of_cutoff`)**: Newton–Cartan iteration
   splitting any holomorphic $F$ on $U_1 \cap U_2$ sufficiently close to $1$ into
   $F = H_1 H_2^{-1}$ with $H_i$ holomorphic and invertible on all of $U_i$ (and $H_2 \to 1$ along
   `cobounded ℂ` when $U_1 \cap U_2$ is bounded and $U_2 \in \mathrm{cobounded}\,\mathbb{C}$).
-/

public noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Matrix operator-norm and holomorphy helpers -/

section MatrixNormHolomorphy

/-- Operator-norm bound from a uniform entrywise bound on an $m \times m$ matrix. -/
theorem matrix_norm_le_of_entry_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ (m : ℝ) * c := by
  rw [Matrix.linfty_opNorm_def]
  let cnn : NNReal := ⟨c, hc⟩
  have hnn : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin m, ‖A i j‖₊) ≤
      (m : NNReal) * cnn := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin m, ‖A i j‖₊ ≤ ∑ _j : Fin m, cnn :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hA i j
      _ = (m : NNReal) * cnn := by simp
  exact_mod_cast hnn

/-- The operator norm of the identity matrix is at most $1$ (including $m = 0$). -/
theorem norm_one_matrix_le (m : ℕ) :
    ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hnn : ((Finset.univ : Finset (Fin m)).sup fun i ↦
      ∑ j : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact_mod_cast hnn

private def entryEvalCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

private lemma matrix_eq_sum_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    A = ∑ i : Fin m, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [hjc]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro i _ hir
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hir]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- A matrix-valued map is `DifferentiableWithinAt` iff every entry is. -/
theorem differentiableWithinAt_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} :
    DifferentiableWithinAt ℂ F s w ↔ ∀ i j, DifferentiableWithinAt ℂ (fun z ↦ F z i j) s w := by
  constructor
  · intro hF i j
    exact (entryEvalCLM i j).differentiableAt.comp_differentiableWithinAt w hF
  · intro hF
    have heq : F = fun z ↦ ∑ i : Fin m, ∑ j : Fin m, F z i j • Matrix.single i j (1 : ℂ) :=
      funext fun z ↦ matrix_eq_sum_single (F z)
    rw [heq]
    refine DifferentiableWithinAt.fun_sum fun i _ ↦ DifferentiableWithinAt.fun_sum fun j _ ↦ ?_
    exact (hF i j).smul_const (Matrix.single i j (1 : ℂ))

private lemma differentiableAt_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {w : ℂ} :
    DifferentiableAt ℂ F w ↔ ∀ i j, DifferentiableAt ℂ (fun z ↦ F z i j) w := by
  simp only [← differentiableWithinAt_univ, differentiableWithinAt_matrix_iff]

/-- A matrix-valued map is `DifferentiableOn` iff every entry is. -/
theorem differentiableOn_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ F s ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) s := by
  constructor
  · intro hF i j z hz
    exact (differentiableWithinAt_matrix_iff.mp (hF z hz)) i j
  · intro hF z hz
    exact differentiableWithinAt_matrix_iff.mpr fun i j ↦ hF i j z hz

/-- A matrix-valued map is entire iff every entry is entire. -/
theorem differentiable_matrix_iff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} :
    Differentiable ℂ F ↔ ∀ i j, Differentiable ℂ (fun z ↦ F z i j) := by
  constructor
  · intro hF i j z; exact (differentiableAt_matrix_iff.mp (hF z)) i j
  · intro hF z; exact differentiableAt_matrix_iff.mpr fun i j ↦ hF i j z

private lemma differentiableWithinAt_finset_prod {ι : Type*}
    {t : Finset ι} {f : ι → ℂ → ℂ} {s : Set ℂ} {w : ℂ}
    (hf : ∀ i ∈ t, DifferentiableWithinAt ℂ (f i) s w) :
    DifferentiableWithinAt ℂ (fun z ↦ ∏ i ∈ t, f i z) s w := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using differentiableWithinAt_const (1 : ℂ)
  | insert a t ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_aux {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {t : Finset ι} {f : ι → X → E} {s : Set X} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod_aux {ι X : Type*} [TopologicalSpace X]
    {t : Finset ι} {f : ι → X → ℂ} {s : Set X} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a holomorphic matrix family is holomorphic. -/
theorem differentiableWithinAt_matrix_det {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} (hF : DifferentiableWithinAt ℂ F s w) :
    DifferentiableWithinAt ℂ (fun z ↦ (F z).det) s w := by
  have he := differentiableWithinAt_matrix_iff.mp hF
  have hdet : (fun z ↦ (F z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F z (σ i) i := by
    funext z; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine DifferentiableWithinAt.fun_sum fun σ _ ↦
    (differentiableWithinAt_const _).mul (differentiableWithinAt_finset_prod fun i _ ↦ ?_)
  exact he (σ i) i

/-- The adjugate of a holomorphic matrix family is holomorphic. -/
theorem differentiableWithinAt_matrix_adjugate {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {s : Set ℂ} {w : ℂ} (hF : DifferentiableWithinAt ℂ F s w) :
    DifferentiableWithinAt ℂ (fun z ↦ (F z).adjugate) s w := by
  have he := differentiableWithinAt_matrix_iff.mp hF
  refine differentiableWithinAt_matrix_iff.mpr fun i j ↦ ?_
  have hadj : (fun z ↦ (F z).adjugate i j) =
      fun z ↦ ((F z).updateRow j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (F z) i j
  rw [hadj]
  refine differentiableWithinAt_matrix_det (differentiableWithinAt_matrix_iff.mpr fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    have hconst : (fun z : ℂ ↦ ((F z).updateRow r (Pi.single i 1)) r c) =
        fun _ : ℂ ↦ Pi.single (M := fun _ : Fin m ↦ ℂ) i (1 : ℂ) c :=
      funext fun z ↦ by rw [Matrix.updateRow_self]
    rw [hconst]
    exact differentiableWithinAt_const _
  · have hsame : (fun z : ℂ ↦ ((F z).updateRow j (Pi.single i 1)) r c) = fun z ↦ F z r c :=
      funext fun z ↦ by rw [Matrix.updateRow_ne hr]
    rw [hsame]
    exact he r c

/-- Pointwise matrix inversion preserves holomorphy wherever the matrix is invertible. -/
theorem differentiableOn_matrix_inv {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {s : Set ℂ}
    (hF : DifferentiableOn ℂ F s) (hu : ∀ z ∈ s, IsUnit (F z)) :
    DifferentiableOn ℂ (fun z ↦ (F z)⁻¹) s := by
  intro z hz
  have hdet_ne : (F z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (F z)).mp (hu z hz)).ne_zero
  have heq : (fun w ↦ (F w)⁻¹) = fun w ↦ (F w).det⁻¹ • (F w).adjugate := by
    funext w; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((differentiableWithinAt_matrix_det (hF z hz)).inv hdet_ne).smul
    (differentiableWithinAt_matrix_adjugate (hF z hz))

/-- Pointwise matrix inversion is continuous wherever the matrix is continuous and invertible. -/
theorem continuousOn_matrix_inv {m : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Fin m) (Fin m) ℂ} {s : Set X}
    (hF : ContinuousOn F s) (hu : ∀ x ∈ s, IsUnit (F x)) :
    ContinuousOn (fun x ↦ (F x)⁻¹) s := by
  have heq : (fun x ↦ (F x)⁻¹) = fun x ↦ (F x).det⁻¹ • (F x).adjugate :=
    funext fun x ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hcont_entry : ∀ i j, ContinuousOn (fun x ↦ F x i j) s := fun i j ↦
    (entryEvalCLM i j).continuous.comp_continuousOn hF
  have hdet : ContinuousOn (fun x ↦ (F x).det) s := by
    have : (fun x ↦ (F x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F x (σ i) i :=
      funext fun x ↦ by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact continuousOn_finset_sum_aux (E := ℂ) fun σ _ ↦
      continuousOn_const.mul (continuousOn_finset_prod_aux fun i _ ↦ hcont_entry (σ i) i)
  have hadj : ContinuousOn (fun x ↦ (F x).adjugate) s := by
    have : (fun x ↦ (F x).adjugate) = fun x ↦
        ∑ i : Fin m, ∑ j : Fin m, (F x).adjugate i j • Matrix.single i j (1 : ℂ) :=
      funext fun x ↦ matrix_eq_sum_single (F x).adjugate
    rw [this]
    refine continuousOn_finset_sum_aux (E := Matrix (Fin m) (Fin m) ℂ) fun i _ ↦
      continuousOn_finset_sum_aux (E := Matrix (Fin m) (Fin m) ℂ) fun j _ ↦ ?_
    refine ContinuousOn.smul
      (?_ : ContinuousOn (fun x ↦ (F x).adjugate i j) s) continuousOn_const
    have hdet' : (fun x ↦ (F x).adjugate i j) = fun x ↦
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin m, ((F x).updateRow j (Pi.single i 1)) (σ r) r :=
      funext fun x ↦ by rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def]
    rw [hdet']
    refine continuousOn_finset_sum_aux (E := ℂ) fun σ _ ↦
      continuousOn_const.mul (continuousOn_finset_prod_aux fun r _ ↦ ?_)
    by_cases hr : σ r = j
    · simp only [hr, Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hcont_entry (σ r) r
  refine (hdet.inv₀ fun x hx ↦ ?_).smul hadj
  exact ((Matrix.isUnit_iff_isUnit_det (F x)).mp (hu x hx)).ne_zero

/-- Elementary Neumann-series invertibility and norm bounds for `1 + X` when `‖X‖ < 1`. -/
theorem isUnit_one_add_of_norm_lt_one {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    IsUnit (1 + X) ∧
      ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ / (1 - ‖X‖) ∧
      ‖(1 + X)⁻¹‖ ≤ 1 / (1 - ‖X‖) := by
  have hunit : IsUnit (1 + X) := by
    have hu : IsUnit (1 - (-X)) := (Units.oneSub (-X) (by simpa using hX)).isUnit
    rwa [sub_neg_eq_add] at hu
  have hdet : IsUnit (1 + X).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + X) hdet
  have hdiff : (1 + X)⁻¹ - 1 = -X * (1 + X)⁻¹ := by
    calc (1 + X)⁻¹ - 1 = (1 + X)⁻¹ - (1 + X) * (1 + X)⁻¹ := by rw [hmul]
      _ = (1 - (1 + X)) * (1 + X)⁻¹ := by rw [sub_mul, one_mul]
      _ = -X * (1 + X)⁻¹ := by congr 1; abel
  have h1X : 0 < 1 - ‖X‖ := sub_pos.mpr hX
  have hnorm_inv : ‖(1 + X)⁻¹‖ ≤ 1 + ‖(1 + X)⁻¹ - 1‖ := by
    calc ‖(1 + X)⁻¹‖ = ‖(1 : Matrix (Fin m) (Fin m) ℂ) + ((1 + X)⁻¹ - 1)‖ := by abel_nf
      _ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖(1 + X)⁻¹ - 1‖ := norm_add_le _ _
      _ ≤ 1 + ‖(1 + X)⁻¹ - 1‖ := by linarith [norm_one_matrix_le m]
  have hstep : ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ * (1 + ‖(1 + X)⁻¹ - 1‖) := by
    calc ‖(1 + X)⁻¹ - 1‖ = ‖-X * (1 + X)⁻¹‖ := by rw [hdiff]
      _ = ‖-(X * (1 + X)⁻¹)‖ := by rw [neg_mul]
      _ = ‖X * (1 + X)⁻¹‖ := norm_neg _
      _ ≤ ‖X‖ * ‖(1 + X)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖X‖ * (1 + ‖(1 + X)⁻¹ - 1‖) :=
          mul_le_mul_of_nonneg_left hnorm_inv (norm_nonneg X)
  have hbound1 : ‖(1 + X)⁻¹ - 1‖ ≤ ‖X‖ / (1 - ‖X‖) := by
    rw [le_div_iff₀ h1X]
    nlinarith
  have hbound2 : ‖(1 + X)⁻¹‖ ≤ 1 / (1 - ‖X‖) := by
    calc ‖(1 + X)⁻¹‖ ≤ 1 + ‖X‖ / (1 - ‖X‖) := hnorm_inv.trans (by linarith)
      _ = 1 / (1 - ‖X‖) := by field_simp [ne_of_gt h1X]; ring
  exact ⟨hunit, hbound1, hbound2⟩

/-- A sequence of holomorphic matrix families on an open set `U` whose consecutive steps decay like
`(1 / 2) ^ (n + 1)` converges uniformly on `U` to a holomorphic matrix family `L`. -/
theorem exists_differentiableOn_of_norm_step_le {m : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {X : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ} (hX : ∀ n, DifferentiableOn ℂ (X n) U)
    (hstep : ∀ n, ∀ z ∈ U, ‖X (n + 1) z - X n z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ L : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ L U ∧
      (∀ n, ∀ z ∈ U, ‖L z - X n z‖ ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ U, Tendsto (fun n ↦ X n z) atTop (𝓝 (L z))) := by
  have hentry_cauchy : ∀ z ∈ U, ∀ i j : Fin m, CauchySeq (fun n ↦ X n z i j) := fun z hz i j ↦
    cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖X (n + 1) z i j - X n z i j‖ = ‖(X (n + 1) z - X n z) i j‖ := rfl
        _ ≤ ‖X (n + 1) z - X n z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := hstep n z hz
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']
  have hex : ∀ z : ℂ, ∀ i j : Fin m, ∃ l : ℂ,
      z ∈ U → Tendsto (fun n ↦ X n z i j) atTop (𝓝 l) := fun z i j ↦ by
    by_cases hz : z ∈ U
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hentry_cauchy z hz i j)
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose L0 hL using hex
  let L : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Matrix.of (L0 z)
  have hnorm_bound : ∀ n, ∀ z ∈ U, ‖L z - X n z‖ ≤ (1 / 2 : ℝ) ^ n := fun n z hz ↦ by
    have hfin : ∀ k : ℕ, ‖X (n + k) z - X n z‖ ≤ (1 / 2 : ℝ) ^ n := fun k ↦ by
      have htri : ‖X (n + k) z - X n z‖ ≤
          ∑ j ∈ Finset.range k, ‖X (n + j + 1) z - X (n + j) z‖ := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc]
          have hsplit : X (n + k + 1) z - X n z =
              (X (n + k) z - X n z) + (X (n + k + 1) z - X (n + k) z) := by abel
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add ih le_rfl)
      refine htri.trans ?_
      have hterm : ∑ j ∈ Finset.range k, ‖X (n + j + 1) z - X (n + j) z‖ ≤
          ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun j _ ↦ (hstep (n + j) z hz).trans_eq ?_
        rw [pow_add, pow_succ]; ring
      refine hterm.trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have hrew : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
        rw [hrew]
        have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hrow : ∀ i : Fin m, ∑ j : Fin m, ‖(L z - X n z) i j‖ ≤ (1 / 2 : ℝ) ^ n := fun i ↦ by
      have hfin_row : ∀ k : ℕ, ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖ ≤ (1 / 2 : ℝ) ^ n := by
        intro k
        have hle_sup : (∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖₊ : NNReal) ≤
            (Finset.univ : Finset (Fin m)).sup
              fun r ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) r j‖₊ :=
          Finset.le_sup
            (f := fun r ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) r j‖₊) (Finset.mem_univ i)
        calc ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖
            = ((∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖₊ : NNReal) : ℝ) := by push_cast; rfl
          _ ≤ ‖X (n + k) z - X n z‖ := by rw [Matrix.linfty_opNorm_def]; exact_mod_cast hle_sup
          _ ≤ (1 / 2 : ℝ) ^ n := hfin k
      have hlim_row : Tendsto (fun k ↦ ∑ j : Fin m, ‖(X (n + k) z - X n z) i j‖) atTop
          (𝓝 (∑ j : Fin m, ‖(L z - X n z) i j‖)) := by
        have hsum : ∀ s : Finset (Fin m),
            Tendsto (fun k ↦ ∑ j ∈ s, ‖(X (n + k) z - X n z) i j‖) atTop
              (𝓝 (∑ j ∈ s, ‖(L z - X n z) i j‖)) := fun s ↦ by
          classical
          refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
          simp only [Finset.sum_insert ha]
          have hterm : Tendsto (fun k ↦ ‖(X (n + k) z - X n z) i a‖) atTop
              (𝓝 ‖(L z - X n z) i a‖) := by
            have h1 : Tendsto (fun k ↦ X (n + k) z i a) atTop (𝓝 (L z i a)) :=
              ((hL z i a hz).comp (tendsto_add_atTop_nat n)).congr fun k ↦ by dsimp; rw [add_comm]
            exact (h1.sub (tendsto_const_nhds (x := X n z i a))).norm
          exact hterm.add ih
        exact hsum Finset.univ
      exact le_of_tendsto hlim_row (Filter.Eventually.of_forall hfin_row)
    rw [Matrix.linfty_opNorm_def]
    have hnn : ((Finset.univ : Finset (Fin m)).sup
        fun i ↦ ∑ j : Fin m, ‖(L z - X n z) i j‖₊) ≤ Real.toNNReal ((1 / 2 : ℝ) ^ n) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      simpa using hrow i
    simpa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)] using
      NNReal.coe_le_coe.mpr hnn
  have hL_tendsto : ∀ z ∈ U, Tendsto (fun n ↦ X n z) atTop (𝓝 (L z)) := fun z hz ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [norm_sub_rev]
    exact hnorm_bound n z hz
  have hL_diff : DifferentiableOn ℂ L U := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have hunif : TendstoUniformlyOn (fun n z ↦ X n z i j) (fun z ↦ L z i j) atTop U := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖L z i j - X n z i j‖ = ‖(L z - X n z) i j‖ := rfl
        _ ≤ ‖L z - X n z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ (1 / 2 : ℝ) ^ n := hnorm_bound n z hz
        _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ < δ := hN
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n ↦ (differentiableOn_matrix_iff.mp (hX n)) i j) hU
  exact ⟨L, hL_diff, hnorm_bound, hL_tendsto⟩

end MatrixNormHolomorphy

/-! ### Local holomorphy of Cauchy transforms and zero-shrinkage additive splitting -/

section AdditiveSplitting

/-- If an integrable map `f : ℂ → E` vanishes on `closedBall w₀ r` ($r > 0$), then its Cauchy
transform is complex differentiable at `w₀`. -/
theorem differentiableAt_cauchyTransform_of_eq_zero_on_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf_int : Integrable f volume) {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ z ∈ closedBall w₀ r, f z = 0) :
    DifferentiableAt ℂ (TauCeti.cauchyTransform f) w₀ := by
  let F : ℂ → ℂ → E := fun w z ↦ (w - z)⁻¹ • f z
  let F' : ℂ → ℂ → E := fun w z ↦ -((w - z) ^ 2)⁻¹ • f z
  let bound : ℂ → ℝ := fun z ↦ (4 / r ^ 2) * ‖f z‖
  have hsep : ∀ w ∈ ball w₀ (r / 2), ∀ z, f z ≠ 0 → r / 2 < ‖w - z‖ := by
    intro w hw z hfz
    have hzr : r < ‖z - w₀‖ := by
      by_contra hle
      push Not at hle
      exact hfz (hzero z (mem_closedBall_iff_norm.mpr hle))
    have hwr : ‖w - w₀‖ < r / 2 := mem_ball_iff_norm.mp hw
    have htri : ‖z - w₀‖ ≤ ‖z - w‖ + ‖w - w₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - w₀)
    rw [norm_sub_rev z w] at htri
    linarith
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable.smul
      hf_int.aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul r⁻¹)
      ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable.smul
        hf_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases hfz : f z = 0
    · simp [F, hfz]
    · have hzr : r < ‖w₀ - z‖ := by
        by_contra hle
        push Not at hle
        rw [norm_sub_rev] at hle
        exact hfz (hzero z (mem_closedBall_iff_norm.mpr hle))
      rw [norm_smul, norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hzr.le) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
    have h1 : Measurable (fun z : ℂ ↦ -((w₀ - z) ^ 2)⁻¹) :=
      (((continuous_const.sub continuous_id).pow 2).measurable.inv).neg
    exact h1.aestronglyMeasurable.smul hf_int.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ w ∈ ball w₀ (r / 2), ‖F' w z‖ ≤ bound z :=
    ae_of_all _ fun z w hw ↦ by
      by_cases hfz : f z = 0
      · simp [F', bound, hfz]
      · have hgt : r / 2 < ‖w - z‖ := hsep w hw z hfz
        have hpos : 0 < r / 2 := half_pos hr
        rw [norm_smul, norm_neg, norm_inv, norm_pow]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsq : (r / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by nlinarith
        calc (‖w - z‖ ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
          _ = 4 / r ^ 2 := by field_simp [ne_of_gt hr]; ring
  have h_diff : ∀ᵐ z ∂volume, ∀ w ∈ ball w₀ (r / 2), HasDerivAt (F · z) (F' w z) w :=
    ae_of_all _ fun z w hw ↦ by
      by_cases hfz : f z = 0
      · have hconst : (fun x ↦ F x z) = fun _ ↦ (0 : E) := funext fun x ↦ by simp [F, hfz]
        rw [hconst]
        simpa [F', hfz] using hasDerivAt_const w (0 : E)
      · have hne : w - z ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans (hsep w hw z hfz))
        have hd1 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-((w - z) ^ 2)⁻¹) w := by
          have hd0 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-(1 : ℂ) / (w - z) ^ 2) w :=
            ((hasDerivAt_id w).sub_const z).inv hne
          simpa [div_eq_mul_inv] using hd0
        simpa [F, F'] using hd1.smul_const (f z)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds w₀ (half_pos hr)) hF_meas hF_int hF'_meas h_bound
    (hf_int.norm.const_mul (4 / r ^ 2)) h_diff).2
  have hct : TauCeti.cauchyTransform f = fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, F w z :=
    funext fun w ↦ TauCeti.cauchyTransform_apply f w
  rw [hct]
  exact (hderiv.const_smul (Real.pi : ℂ)⁻¹).differentiableAt

/-- Explicit additive-splitting operator-norm constant depending only on the support radius $R$ and
cutoff derivative bound $M_d$. -/
def additiveSplitConst (R Md : ℝ) : ℝ :=
  1 + max
    (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
    (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * Md

theorem one_le_additiveSplitConst {R Md : ℝ} (hR : 0 < R) (hMd : 0 ≤ Md) :
    1 ≤ additiveSplitConst R Md := by
  dsimp only [additiveSplitConst]
  have h1 : (0 : ℝ) ≤ Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R) := by
    have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    have hvol : 0 ≤ volume.real (closedBall (0 : ℂ) R) := ENNReal.toReal_nonneg
    positivity
  have hmax : (0 : ℝ) ≤ max
      (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
      (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) :=
    le_trans h1 (le_max_right _ _)
  linarith [mul_nonneg hmax hMd]

/-- **Zero-shrinkage additive splitting** via the Cauchy transform: given open $U_1, U_2 \subseteq
\mathbb{C}$ and a smooth cutoff $\chi$ transitioning inside $(U_1 \cap U_2) \cap \overline{B}(0,R)$,
any bounded holomorphic $G : U_1 \cap U_2 \to E$ splits as $G = T_1 - T_2$ with $T_i$ holomorphic
on all of $U_i$ and uniformly bounded by `additiveSplitConst R Md * B`. -/
theorem exists_additive_splitting_of_cutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {χ : ℂ → ℝ} (hχ_diff : ContDiff ℝ 2 χ) (hχ_bound : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) (hχ_zero : ∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0)
    {Md R : ℝ} (hMd : 0 ≤ Md) (hR : 0 < R)
    (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    {G : ℂ → E} (hG_diff : DifferentiableOn ℂ G (U₁ ∩ U₂))
    {B : ℝ} (hB : 0 ≤ B) (hG_bound : ∀ z ∈ U₁ ∩ U₂, ‖G z‖ ≤ B) :
    ∃ (T₁ T₂ : ℂ → E),
      DifferentiableOn ℂ T₁ U₁ ∧
      DifferentiableOn ℂ T₂ U₂ ∧
      (∀ z ∈ U₁ ∩ U₂, T₁ z - T₂ z = G z) ∧
      (∀ z ∈ U₁, ‖T₁ z‖ ≤ additiveSplitConst R Md * B) ∧
      (∀ z ∈ U₂, ‖T₂ z‖ ≤ additiveSplitConst R Md * B) ∧
      ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → Tendsto T₂ (cobounded ℂ) (𝓝 0)) := by
  classical
  let χc : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hχc_diff2 : ContDiff ℝ 2 χc := Complex.ofRealCLM.contDiff.comp hχ_diff
  have hχc_diff1 : ContDiff ℝ 1 χc := hχc_diff2.of_le (by norm_num)
  have hχc_fderiv : ∀ z, fderiv ℝ χc z = Complex.ofRealCLM.comp (fderiv ℝ χ z) := fun z ↦
    (Complex.ofRealCLM.hasFDerivAt.comp z
      (hχ_diff.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hconj_bound : ∀ z, ‖TauCeti.conjWirtingerDeriv χc z 1‖ ≤ Md := fun z ↦ by
    calc ‖TauCeti.conjWirtingerDeriv χc z 1‖ ≤ ‖fderiv ℝ χc z‖ * ‖(1 : ℂ)‖ :=
          TauCeti.norm_conjWirtingerDeriv_apply_le χc z 1
      _ = ‖Complex.ofRealCLM.comp (fderiv ℝ χ z)‖ := by rw [norm_one, mul_one, hχc_fderiv]
      _ ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ χ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * Md := by
          have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
          exact mul_le_mul h1 (hχ_deriv z) (norm_nonneg _) zero_le_one
      _ = Md := one_mul Md
  have hconj_zero : ∀ z, fderiv ℝ χ z = 0 → TauCeti.conjWirtingerDeriv χc z 1 = 0 := fun z hz ↦ by
    rw [TauCeti.conjWirtingerDeriv_apply, hχc_fderiv, hz]
    simp
  let ψ : ℂ → E := fun z ↦
    if z ∈ U₁ ∩ U₂ then -(TauCeti.conjWirtingerDeriv χc z 1) • G z else 0
  have hψ_supp : support ψ ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [Function.mem_support] at hz
    dsimp only [ψ] at hz
    split_ifs at hz with hmem
    · have hfd : fderiv ℝ χ z ≠ 0 := by
        intro h0
        exact hz (by rw [hconj_zero z h0, neg_zero, zero_smul])
      exact hχ_supp z hmem hfd
    · exact False.elim (hz rfl)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hψ_supp
  have hψ_bound : ∀ z, ‖ψ z‖ ≤ Md * B := fun z ↦ by
    dsimp only [ψ]
    split_ifs with hmem
    · rw [norm_smul, norm_neg]
      exact mul_le_mul (hconj_bound z) (hG_bound z hmem) (norm_nonneg _) hMd
    · rw [norm_zero]; exact mul_nonneg hMd hB
  have hconj_cont1 : ContDiff ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv χc z 1) := by
    have heq : (fun z ↦ TauCeti.conjWirtingerDeriv χc z 1) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ χc z 1 + Complex.I * fderiv ℝ χc z Complex.I) := by
      funext z; simp [TauCeti.conjWirtingerDeriv_apply]
    rw [heq]
    have hfd1 : ContDiff ℝ 1 (fderiv ℝ χc) := hχc_diff2.fderiv_right (by norm_num)
    have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ χc z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd1
    have h2 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ χc z Complex.I) :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp hfd1
    exact contDiff_const.mul (h1.add (contDiff_const.mul h2))
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hind : ψ = (U₁ ∩ U₂).indicator (fun z ↦ -(TauCeti.conjWirtingerDeriv χc z 1) • G z) := by
      funext z; simp [ψ, Set.indicator]
    rw [hind]
    refine (aestronglyMeasurable_indicator_iff (hU₁.inter hU₂).measurableSet).mpr ?_
    exact ((hconj_cont1.continuous.neg.continuousOn).smul hG_diff.continuousOn).aestronglyMeasurable
      (hU₁.inter hU₂).measurableSet
  have hψ_memLp : MemLp ψ ⊤ volume := memLp_top_of_bound hψ_meas (Md * B) (ae_of_all _ hψ_bound)
  have hψ_int : Integrable ψ volume := by
    have hind : ψ = (closedBall (0 : ℂ) R).indicator ψ := by
      funext z
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · simp [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        by_contra hne
        exact hz (hψ_supp hne)
    rw [hind]
    refine (IntegrableOn.integrable_indicator ?_ isClosed_closedBall.measurableSet)
    refine IntegrableOn.of_bound measure_closedBall_lt_top hψ_meas.restrict (Md * B)
      (ae_of_all _ hψ_bound)
  let u : ℂ → E := TauCeti.cauchyTransform ψ
  let C₀ : ℝ := max
    (Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal)
    (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R))
  have hu_bound : ∀ w : ℂ, ‖u w‖ ≤ C₀ * Md * B := fun w ↦ by
    by_cases hw : w ∈ closedBall (0 : ℂ) (2 * R)
    · have hle := TauCeti.norm_cauchyTransform_le (p := ⊤) (q := 1) (by norm_num)
        hψ_memLp hψ_supp hw
      have h3 : R + 2 * R = 3 * R := by ring
      rw [h3] at hle
      have hlp : (eLpNorm ψ ⊤ volume).toReal ≤ Md * B := by
        have h1 : eLpNorm ψ ⊤ volume ≤ ENNReal.ofReal (Md * B) := by
          rw [eLpNorm_exponent_top hψ_meas]
          exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hψ_bound)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans
          (by rw [ENNReal.toReal_ofReal (mul_nonneg hMd hB)])
      have hfac_nonneg : 0 ≤ Real.pi⁻¹ *
          (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ENNReal.toReal_nonneg
      calc ‖u w‖ ≤ Real.pi⁻¹ *
              (eLpNorm (TauCeti.truncatedCauchyKernel (3 * R)) 1 volume).toReal * (Md * B) :=
            hle.trans (mul_le_mul_of_nonneg_left hlp hfac_nonneg)
        _ ≤ C₀ * (Md * B) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hMd hB)
        _ = C₀ * Md * B := by ring
    · have hwgt : 2 * R ≤ ‖w‖ := le_of_lt (not_le.mp (by simpa [mem_closedBall_zero_iff] using hw))
      have hmul := TauCeti.norm_mul_norm_cauchyTransform_le hψ_supp hψ_int hwgt
      have hint_le : ∫ z, ‖ψ z‖ ≤ Md * B * volume.real (closedBall (0 : ℂ) R) := by
        have heq : (∫ z, ‖ψ z‖) = ∫ z in closedBall (0 : ℂ) R, ‖ψ z‖ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro z hz
          have : ψ z = 0 := by
            by_contra hne; exact hz (hψ_supp hne)
          simp [this]
        rw [heq]
        calc ∫ z in closedBall (0 : ℂ) R, ‖ψ z‖
            ≤ ∫ _z in closedBall (0 : ℂ) R, (Md * B) :=
              setIntegral_mono_on hψ_int.norm.integrableOn
                (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
                isClosed_closedBall.measurableSet (fun z _ ↦ hψ_bound z)
          _ = Md * B * volume.real (closedBall (0 : ℂ) R) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hdiv : ‖u w‖ ≤ (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := by
        have hstep : 2 * R * ‖u w‖ ≤
            2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R)) :=
          calc 2 * R * ‖u w‖ ≤ ‖w‖ * ‖u w‖ := mul_le_mul_of_nonneg_right hwgt (norm_nonneg _)
            _ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖ψ z‖ := hmul
            _ ≤ 2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R)) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
        have h2R : 0 < 2 * R := by linarith
        calc ‖u w‖ ≤
              (2 * Real.pi⁻¹ * (Md * B * volume.real (closedBall (0 : ℂ) R))) / (2 * R) :=
              (le_div_iff₀' h2R).mpr hstep
          _ = (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := by
              field_simp [ne_of_gt hR]
      calc ‖u w‖ ≤ (Real.pi⁻¹ * R⁻¹ * volume.real (closedBall (0 : ℂ) R)) * (Md * B) := hdiv
        _ ≤ C₀ * (Md * B) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hMd hB)
        _ = C₀ * Md * B := by ring
  have hψ_cd1 : ∀ w₀ ∈ U₁ ∪ U₂, ContDiffAt ℝ 1 ψ w₀ := by
    intro w₀ hw₀
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : ψ =ᶠ[𝓝 w₀] fun z ↦ -(TauCeti.conjWirtingerDeriv χc z 1) • G z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [ψ, hz, ↓reduceIte]
      have hG_an : AnalyticAt ℂ G w₀ := hG_diff.analyticAt ((hU₁.inter hU₂).mem_nhds h12)
      have hG_cd : ContDiffAt ℝ 1 G w₀ := (hG_an.contDiffAt (n := 1)).restrict_scalars ℝ
      exact ((hconj_cont1.contDiffAt.neg).smul hG_cd).congr_of_eventuallyEq hev
    · have hχ_const : ∀ᶠ z in 𝓝 w₀, fderiv ℝ χ z = 0 := by
        rcases hw₀ with h1 | h2
        · have hmem : w₀ ∈ U₁ \ U₂ := ⟨h1, fun h2 ↦ h12 ⟨h1, h2⟩⟩
          filter_upwards [(hχ_one w₀ hmem).eventuallyEq_nhds] with z hz
          rw [hz.fderiv_eq]; simp
        · have hmem : w₀ ∈ U₂ \ U₁ := ⟨h2, fun h1 ↦ h12 ⟨h1, h2⟩⟩
          filter_upwards [(hχ_zero w₀ hmem).eventuallyEq_nhds] with z hz
          rw [hz.fderiv_eq]; simp
      have hev : ψ =ᶠ[𝓝 w₀] fun _ ↦ (0 : E) := by
        filter_upwards [hχ_const] with z hz
        dsimp only [ψ]
        split_ifs
        · rw [hconj_zero z hz, neg_zero, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu_dbar : ∀ w₀ ∈ U₁ ∪ U₂,
      DifferentiableAt ℝ u w₀ ∧ TauCeti.conjWirtingerDeriv u w₀ 1 = ψ w₀ := by
    intro w₀ hw₀
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hU₁.union hU₂) w₀ hw₀
    set r : ℝ := ρ / 3
    have hr : 0 < r := by positivity
    have hr2 : 2 * r < ρ := by dsimp only [r]; linarith
    have hcb : closedBall w₀ (2 * r) ⊆ U₁ ∪ U₂ := fun z hz ↦
      hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr2))
    let θ : ContDiffBump w₀ := ⟨r, 2 * r, hr, by linarith⟩
    let ψ₁ : ℂ → E := fun z ↦ (θ z : ℂ) • ψ z
    let ψ₂ : ℂ → E := fun z ↦ ((1 - θ z : ℝ) : ℂ) • ψ z
    have hψ₁_cpt : HasCompactSupport ψ₁ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (2 * r)) ?_
      intro z hz
      by_contra hnot
      have hgt : 2 * r ≤ dist z w₀ := le_of_not_ge (by simpa [mem_closedBall] using hnot)
      exact hz (by simp [ψ₁, θ.zero_of_le_dist hgt])
    have hψ₁_cd : ContDiff ℝ 1 ψ₁ := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ closedBall w₀ (2 * r)
      · exact (Complex.ofRealCLM.contDiff.comp θ.contDiff).contDiffAt.smul (hψ_cd1 z (hcb hz))
      · have hev : ψ₁ =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
          have hgt : 2 * r ≤ dist y w₀ := le_of_not_ge (by simpa [mem_closedBall] using hy)
          simp [ψ₁, θ.zero_of_le_dist hgt]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hψ₁_memLp : MemLp ψ₁ ⊤ volume := by
      refine memLp_top_of_bound
        ((Complex.ofRealCLM.continuous.comp θ.continuous).aestronglyMeasurable.smul hψ_meas)
        (Md * B) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg θ.nonneg]
      exact (mul_le_mul_of_nonneg_right θ.le_one (norm_nonneg _)).trans (by simpa using hψ_bound z)
    have hψ₂_memLp : MemLp ψ₂ ⊤ volume := by
      refine memLp_top_of_bound
        ((Complex.ofRealCLM.continuous.comp
          (continuous_const.sub θ.continuous)).aestronglyMeasurable.smul hψ_meas)
        (Md * B) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr θ.le_one)]
      have hle1 : 1 - θ z ≤ 1 := by linarith [θ.nonneg (x := z)]
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans (by simpa using hψ_bound z)
    have hψ₁_supp : support ψ₁ ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      hψ_supp fun h0 ↦ hz (by simp [ψ₁, h0])
    have hψ₂_supp : support ψ₂ ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      hψ_supp fun h0 ↦ hz (by simp [ψ₂, h0])
    have hψ₂_int : Integrable ψ₂ volume := by
      refine Integrable.mono' hψ_int.norm
        ((Complex.ofRealCLM.continuous.comp
          (continuous_const.sub θ.continuous)).aestronglyMeasurable.smul hψ_meas)
        (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr θ.le_one)]
      have hle1 : 1 - θ z ≤ 1 := by linarith [θ.nonneg (x := z)]
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans (by simp)
    have hsplit : u = TauCeti.cauchyTransform ψ₁ + TauCeti.cauchyTransform ψ₂ := by
      funext w
      simp only [u, Pi.add_apply, TauCeti.cauchyTransform_apply, ← smul_add]
      congr 1
      have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp (p := ⊤) (q := 1) (by norm_num)
        hψ₁_memLp hψ₁_supp w
      have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp (p := ⊤) (q := 1) (by norm_num)
        hψ₂_memLp hψ₂_supp w
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [← smul_add]
      congr 1
      dsimp only [ψ₁, ψ₂]
      rw [← add_smul]
      push_cast
      ring_nf
      simp
    have hu₁_fd := hψ₁_cpt.hasFDerivAt_cauchyTransform hψ₁_cd w₀
    have hu₁_db := hψ₁_cpt.conjWirtingerDeriv_cauchyTransform hψ₁_cd w₀
    have hu₂_c : DifferentiableAt ℂ (TauCeti.cauchyTransform ψ₂) w₀ :=
      differentiableAt_cauchyTransform_of_eq_zero_on_ball hψ₂_int hr fun z hz ↦ by
        simp [ψ₂, θ.one_of_mem_closedBall hz]
    have hu₂_r : DifferentiableAt ℝ (TauCeti.cauchyTransform ψ₂) w₀ := hu₂_c.restrictScalars ℝ
    have hu₂_db : TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₂) w₀ 1 = 0 := by
      rw [hu₂_c.conjWirtingerDeriv_eq_zero]; rfl
    rw [hsplit]
    refine ⟨hu₁_fd.differentiableAt.add hu₂_r, ?_⟩
    rw [TauCeti.conjWirtingerDeriv_add hu₁_fd.differentiableAt hu₂_r]
    change TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₁) w₀ 1 +
        TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform ψ₂) w₀ 1 = ψ w₀
    rw [hu₁_db, hu₂_db, add_zero]
    simp [ψ₁, θ.one_of_mem_closedBall (mem_closedBall_self hr.le)]
  let T₁ : ℂ → E := fun z ↦ (if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0) - u z
  let T₂ : ℂ → E := fun z ↦ (if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0) - u z
  have hT₁_diff : DifferentiableOn ℂ T₁ U₁ := fun w₀ hw₀ ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hud := hu_dbar w₀ (Or.inl hw₀)
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : T₁ =ᶠ[𝓝 w₀] fun z ↦ (1 - χc z) • G z - u z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [T₁, hz, ↓reduceIte]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hG_c : DifferentiableAt ℂ G w₀ :=
        hG_diff.differentiableAt ((hU₁.inter hU₂).mem_nhds h12)
      have h1χ_r : DifferentiableAt ℝ (fun z ↦ 1 - χc z) w₀ :=
        (differentiableAt_const _).sub (hχc_diff1.differentiable one_ne_zero w₀)
      have hprod_r : DifferentiableAt ℝ (fun z ↦ (1 - χc z) • G z) w₀ :=
        h1χ_r.smul (hG_c.restrictScalars ℝ)
      change DifferentiableAt ℂ ((fun z ↦ (1 - χc z) • G z) - u) w₀
      rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hprod_r.sub hud.1)]
      rw [TauCeti.conjWirtingerDeriv_sub hprod_r hud.1]
      change TauCeti.conjWirtingerDeriv (fun z ↦ (1 - χc z) • G z) w₀ 1 -
          TauCeti.conjWirtingerDeriv u w₀ 1 = 0
      rw [TauCeti.conjWirtingerDeriv_smul_apply h1χ_r (hG_c.restrictScalars ℝ) 1,
        hG_c.conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, smul_zero, zero_add, hud.2]
      have hsub1 : TauCeti.conjWirtingerDeriv (fun z ↦ 1 - χc z) w₀ 1 =
          -TauCeti.conjWirtingerDeriv χc w₀ 1 := by
        change TauCeti.conjWirtingerDeriv ((fun _ ↦ (1 : ℂ)) - χc) w₀ 1 = _
        rw [TauCeti.conjWirtingerDeriv_sub (differentiableAt_const _)
          (hχc_diff1.differentiable one_ne_zero w₀)]
        have hc0 : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w₀ = 0 :=
          (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero
        change TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w₀ 1 -
            TauCeti.conjWirtingerDeriv χc w₀ 1 = _
        rw [hc0, zero_apply, zero_sub]
      rw [hsub1]
      simp only [ψ, h12, ↓reduceIte, sub_self]
    · have hmem : w₀ ∈ U₁ \ U₂ := ⟨hw₀, fun h2 ↦ h12 ⟨hw₀, h2⟩⟩
      have hev : T₁ =ᶠ[𝓝 w₀] fun z ↦ -u z := by
        filter_upwards [hχ_one w₀ hmem] with z hz
        dsimp only [T₁]
        split_ifs
        · simp [χc, hz]
        · simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hψ0 : ψ w₀ = 0 := by simp only [ψ, h12, ↓reduceIte]
      have hu_c : DifferentiableAt ℂ u w₀ :=
        (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hud.1).mpr
          (hud.2.trans hψ0)
      exact hu_c.neg
  have hT₂_diff : DifferentiableOn ℂ T₂ U₂ := fun w₀ hw₀ ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hud := hu_dbar w₀ (Or.inr hw₀)
    by_cases h12 : w₀ ∈ U₁ ∩ U₂
    · have hev : T₂ =ᶠ[𝓝 w₀] fun z ↦ (-χc z) • G z - u z := by
        filter_upwards [(hU₁.inter hU₂).mem_nhds h12] with z hz
        simp only [T₂, hz, ↓reduceIte]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hG_c : DifferentiableAt ℂ G w₀ :=
        hG_diff.differentiableAt ((hU₁.inter hU₂).mem_nhds h12)
      have hnχ_r : DifferentiableAt ℝ (fun z ↦ -χc z) w₀ :=
        (hχc_diff1.differentiable one_ne_zero w₀).neg
      have hprod_r : DifferentiableAt ℝ (fun z ↦ (-χc z) • G z) w₀ :=
        hnχ_r.smul (hG_c.restrictScalars ℝ)
      change DifferentiableAt ℂ ((fun z ↦ (-χc z) • G z) - u) w₀
      rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hprod_r.sub hud.1)]
      rw [TauCeti.conjWirtingerDeriv_sub hprod_r hud.1]
      change TauCeti.conjWirtingerDeriv (fun z ↦ (-χc z) • G z) w₀ 1 -
          TauCeti.conjWirtingerDeriv u w₀ 1 = 0
      rw [TauCeti.conjWirtingerDeriv_smul_apply hnχ_r (hG_c.restrictScalars ℝ) 1,
        hG_c.conjWirtingerDeriv_eq_zero]
      simp only [zero_apply, smul_zero, zero_add, hud.2]
      have hneg1 : TauCeti.conjWirtingerDeriv (fun z ↦ -χc z) w₀ 1 =
          -TauCeti.conjWirtingerDeriv χc w₀ 1 := by
        rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
        have hfneg : fderiv ℝ (fun z ↦ -χc z) w₀ = -fderiv ℝ χc w₀ := fderiv_neg
        rw [hfneg]
        simp only [neg_apply, smul_eq_mul]
        ring
      rw [hneg1]
      simp only [ψ, h12, ↓reduceIte, sub_self]
    · have hmem : w₀ ∈ U₂ \ U₁ := ⟨hw₀, fun h1 ↦ h12 ⟨h1, hw₀⟩⟩
      have hev : T₂ =ᶠ[𝓝 w₀] fun z ↦ -u z := by
        filter_upwards [hχ_zero w₀ hmem] with z hz
        dsimp only [T₂]
        split_ifs
        · simp [χc, hz]
        · simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hψ0 : ψ w₀ = 0 := by simp only [ψ, h12, ↓reduceIte]
      have hu_c : DifferentiableAt ℂ u w₀ :=
        (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hud.1).mpr
          (hud.2.trans hψ0)
      exact hu_c.neg
  refine ⟨T₁, T₂, hT₁_diff, hT₂_diff, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [T₁, T₂, hz, ↓reduceIte, sub_sub_sub_cancel_right, ← sub_smul]
    ring_nf
    simp
  · intro z _
    dsimp only [T₁]
    have hfirst : ‖if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0‖ ≤ B := by
      split_ifs with h12
      · rw [norm_smul]
        have h1 : ‖1 - χc z‖ ≤ 1 := by
          have : (1 - χc z) = ((1 - χ z : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ_bound z).2)]
          linarith [(hχ_bound z).1]
        exact (mul_le_mul h1 (hG_bound z h12) (norm_nonneg _) zero_le_one).trans (by simp)
      · simpa using hB
    calc ‖(if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0) - u z‖
        ≤ ‖if z ∈ U₁ ∩ U₂ then (1 - χc z) • G z else 0‖ + ‖u z‖ := norm_sub_le _ _
      _ ≤ B + C₀ * Md * B := add_le_add hfirst (hu_bound z)
      _ = additiveSplitConst R Md * B := by dsimp only [additiveSplitConst, C₀]; ring
  · intro z _
    dsimp only [T₂]
    have hfirst : ‖if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0‖ ≤ B := by
      split_ifs with h12
      · rw [norm_smul, norm_neg]
        have h1 : ‖χc z‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hχ_bound z).1]
          exact (hχ_bound z).2
        exact (mul_le_mul h1 (hG_bound z h12) (norm_nonneg _) zero_le_one).trans (by simp)
      · simpa using hB
    calc ‖(if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0) - u z‖
        ≤ ‖if z ∈ U₁ ∩ U₂ then (-χc z) • G z else 0‖ + ‖u z‖ := norm_sub_le _ _
      _ ≤ B + C₀ * Md * B := add_le_add hfirst (hu_bound z)
      _ = additiveSplitConst R Md * B := by dsimp only [additiveSplitConst, C₀]; ring
  · intro hbdd
    have hev : T₂ =ᶠ[cobounded ℂ] fun z ↦ -u z := by
      filter_upwards [hbdd] with z hz
      simp only [T₂, hz, ↓reduceIte, zero_sub]
    have hlim : Tendsto (fun z ↦ -u z) (cobounded ℂ) (𝓝 0) := by
      simpa using (hψ_cpt.tendsto_cauchyTransform_cobounded hψ_int).neg
    exact hlim.congr' hev.symm

end AdditiveSplitting

/-! ### Multiplicative Cartan splitting -/

section CartanLemma

/-- **Multiplicative Cartan splitting lemma**: given open $U_1, U_2 \subseteq \mathbb{C}$ and a
smooth cutoff $\chi$ transitioning inside $(U_1 \cap U_2) \cap \overline{B}(0, R)$, any
holomorphic matrix $F$ on $U_1 \cap U_2$ within `(8 * additiveSplitConst R Md)⁻¹` of $1$ factors
as $F = H_1 H_2^{-1}$ with $H_i$ holomorphic and pointwise invertible on all of $U_i$. Moreover,
if $U_1 \cap U_2$ is bounded and $U_2$ is cobounded, then $H_2(w) \to 1$ as $w \to \infty$. -/
theorem exists_cartan_splitting_of_cutoff {m : ℕ}
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {χ : ℂ → ℝ} (hχ_diff : ContDiff ℝ 2 χ) (hχ_bound : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) (hχ_zero : ∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0)
    {Md R : ℝ} (hMd : 0 ≤ Md) (hR : 0 < R)
    (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : DifferentiableOn ℂ F (U₁ ∩ U₂))
    (hF_close : ∀ z ∈ U₁ ∩ U₂, ‖F z - 1‖ ≤ (8 * additiveSplitConst R Md)⁻¹) :
    ∃ (H₁ H₂ : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ H₁ U₁ ∧
      DifferentiableOn ℂ H₂ U₂ ∧
      (∀ z ∈ U₁, IsUnit (H₁ z)) ∧
      (∀ z ∈ U₂, IsUnit (H₂ z)) ∧
      (∀ z ∈ U₁ ∩ U₂, F z = H₁ z * (H₂ z)⁻¹) ∧
      ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → U₂ ∈ cobounded ℂ →
        Tendsto H₂ (cobounded ℂ) (𝓝 1)) := by
  let C : ℝ := additiveSplitConst R Md
  have hC1 : 1 ≤ C := one_le_additiveSplitConst hR hMd
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let ε : ℝ := (8 * C)⁻¹
  have hεpos : 0 < ε := inv_pos.mpr (by linarith)
  let InvPred (n : ℕ) (S : (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ)) : Prop :=
    let (Fn, Pn, Pin, Qn, Qin) := S
    DifferentiableOn ℂ Fn (U₁ ∩ U₂) ∧
    DifferentiableOn ℂ Pn U₁ ∧ DifferentiableOn ℂ Pin U₁ ∧
    DifferentiableOn ℂ Qn U₂ ∧ DifferentiableOn ℂ Qin U₂ ∧
    (∀ z ∈ U₁, Pn z * Pin z = 1 ∧ Pin z * Pn z = 1) ∧
    (∀ z ∈ U₂, Qn z * Qin z = 1 ∧ Qin z * Qn z = 1) ∧
    (∀ z ∈ U₁ ∩ U₂, F z = Pn z * Fn z * Qin z) ∧
    (∀ z ∈ U₁ ∩ U₂, ‖Fn z - 1‖ ≤ ε / 2 ^ n) ∧
    (∀ z ∈ U₁, ‖Pn z‖ ≤ 2 - (1 / 2 : ℝ) ^ n ∧ ‖Pin z‖ ≤ 2 - (1 / 2 : ℝ) ^ n) ∧
    (∀ z ∈ U₂, ‖Qn z‖ ≤ 2 - (1 / 2 : ℝ) ^ n ∧ ‖Qin z‖ ≤ 2 - (1 / 2 : ℝ) ^ n) ∧
    ((∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂) → U₂ ∈ cobounded ℂ →
      Tendsto Qn (cobounded ℂ) (𝓝 1) ∧ Tendsto Qin (cobounded ℂ) (𝓝 1))
  have hstep : ∀ n S, InvPred n S → ∃ S', InvPred (n + 1) S' ∧
      (∀ z ∈ U₁, ‖S'.2.1 z - S.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖S'.2.2.1 z - S.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ z ∈ U₂, ‖S'.2.2.2.1 z - S.2.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖S'.2.2.2.2 z - S.2.2.2.2 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    rintro n ⟨Fn, Pn, Pin, Qn, Qin⟩
      ⟨hFn_d, hPn_d, hPin_d, hQn_d, hQin_d, hPinv, hQinv, hfac, hFn_cl, hPn_bd, hQn_bd, hQ_cob⟩
    have hB : 0 ≤ ε / 2 ^ n := div_nonneg hεpos.le (by positivity)
    obtain ⟨An, Bn, hAn_d, hBn_d, hAB, hAn_bd, hBn_bd, hBn_cob⟩ :=
      exists_additive_splitting_of_cutoff hU₁ hU₂ hχ_diff hχ_bound hχ_one hχ_zero
        hMd hR hχ_deriv hχ_supp (hFn_d.sub (differentiableOn_const 1)) hB hFn_cl
    have hCε : C * (ε / 2 ^ n) = (1 / 8 : ℝ) / 2 ^ n := by
      dsimp only [ε]; field_simp [ne_of_gt hCpos]
    have hAn_le : ∀ z ∈ U₁, ‖An z‖ ≤ (1 / 8 : ℝ) / 2 ^ n := fun z hz ↦ by
      rw [← hCε]; exact hAn_bd z hz
    have hBn_le : ∀ z ∈ U₂, ‖Bn z‖ ≤ (1 / 8 : ℝ) / 2 ^ n := fun z hz ↦ by
      rw [← hCε]; exact hBn_bd z hz
    have hpow_ge : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2p : (0 : ℝ) < 2 ^ n := by positivity
    have hAn_lt : ∀ z ∈ U₁, ‖An z‖ < 1 := fun z hz ↦
      lt_of_le_of_lt (hAn_le z hz) (by rw [div_lt_one h2p]; linarith)
    have hBn_lt : ∀ z ∈ U₂, ‖Bn z‖ < 1 := fun z hz ↦
      lt_of_le_of_lt (hBn_le z hz) (by rw [div_lt_one h2p]; linarith)
    let Un : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 + An z
    let Vn : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 + Bn z
    have hUn_u : ∀ z ∈ U₁, IsUnit (Un z) := fun z hz ↦
      (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).1
    have hVn_u : ∀ z ∈ U₂, IsUnit (Vn z) := fun z hz ↦
      (isUnit_one_add_of_norm_lt_one (hBn_lt z hz)).1
    have hUn_inv_sub : ∀ z ∈ U₁, ‖(Un z)⁻¹ - 1‖ ≤ (1 / 4 : ℝ) / 2 ^ n := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).2.1
      have h2 := hAn_le z hz
      have h3 : (7 / 8 : ℝ) ≤ 1 - ‖An z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith
      calc ‖(Un z)⁻¹ - 1‖ ≤ ‖An z‖ / (1 - ‖An z‖) := h1
        _ ≤ ((1 / 8 : ℝ) / 2 ^ n) / (7 / 8) :=
            div_le_div₀ (by positivity) h2 (by norm_num) h3
        _ ≤ (1 / 4 : ℝ) / 2 ^ n := by
            rw [div_div, div_le_div_iff₀ (by positivity) h2p]
            nlinarith [hpow_ge]
    have hVn_inv_sub : ∀ z ∈ U₂, ‖(Vn z)⁻¹ - 1‖ ≤ (1 / 4 : ℝ) / 2 ^ n := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hBn_lt z hz)).2.1
      have h2 := hBn_le z hz
      have h3 : (7 / 8 : ℝ) ≤ 1 - ‖Bn z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith
      calc ‖(Vn z)⁻¹ - 1‖ ≤ ‖Bn z‖ / (1 - ‖Bn z‖) := h1
        _ ≤ ((1 / 8 : ℝ) / 2 ^ n) / (7 / 8) :=
            div_le_div₀ (by positivity) h2 (by norm_num) h3
        _ ≤ (1 / 4 : ℝ) / 2 ^ n := by
            rw [div_div, div_le_div_iff₀ (by positivity) h2p]
            nlinarith [hpow_ge]
    have hUn_inv_le : ∀ z ∈ U₁, ‖(Un z)⁻¹‖ ≤ 2 := fun z hz ↦ by
      have h1 := (isUnit_one_add_of_norm_lt_one (hAn_lt z hz)).2.2
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖An z‖ := by
        have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
        linarith [hAn_le z hz]
      calc ‖(Un z)⁻¹‖ ≤ 1 / (1 - ‖An z‖) := h1
        _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) h2
        _ = 2 := by norm_num
    let Fn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Un z)⁻¹ * Fn z * Vn z
    let Pn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Pn z * Un z
    let Pin' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Un z)⁻¹ * Pin z
    let Qn' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Qn z * Vn z
    let Qin' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Vn z)⁻¹ * Qin z
    have hUn_d : DifferentiableOn ℂ Un U₁ := (differentiableOn_const 1).add hAn_d
    have hVn_d : DifferentiableOn ℂ Vn U₂ := (differentiableOn_const 1).add hBn_d
    have hUni_d : DifferentiableOn ℂ (fun z ↦ (Un z)⁻¹) U₁ :=
      differentiableOn_matrix_inv hUn_d hUn_u
    have hVni_d : DifferentiableOn ℂ (fun z ↦ (Vn z)⁻¹) U₂ :=
      differentiableOn_matrix_inv hVn_d hVn_u
    have h2_eighth : 2 * ((1 / 8 : ℝ) / 2 ^ n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div_pow, pow_succ]
      have : (2 : ℝ) * (1 / 8 / 2 ^ n) = 1 / (4 * 2 ^ n) := by field_simp [ne_of_gt h2p]; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpow_ge]
    have h4_two : ((1 / 4 : ℝ) / 2 ^ n) * 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div_pow, pow_succ]
      field_simp [ne_of_gt h2p]
      ring
    have hPn_step : ∀ z ∈ U₁, ‖Pn' z - Pn z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Pn' z - Pn z = Pn z * An z := by
        dsimp only [Pn', Un]; rw [mul_add, mul_one, add_sub_cancel_left]
      rw [hdiff]
      have h2 : ‖Pn z‖ ≤ 2 :=
        (hPn_bd z hz).1.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖Pn z * An z‖ ≤ ‖Pn z‖ * ‖An z‖ := norm_mul_le _ _
        _ ≤ 2 * ((1 / 8 : ℝ) / 2 ^ n) := mul_le_mul h2 (hAn_le z hz) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := h2_eighth
    have hPin_step : ∀ z ∈ U₁, ‖Pin' z - Pin z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Pin' z - Pin z = ((Un z)⁻¹ - 1) * Pin z := by
        dsimp only [Pin']; rw [sub_mul, one_mul]
      rw [hdiff]
      have h2 : ‖Pin z‖ ≤ 2 :=
        (hPn_bd z hz).2.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖((Un z)⁻¹ - 1) * Pin z‖ ≤ ‖(Un z)⁻¹ - 1‖ * ‖Pin z‖ := norm_mul_le _ _
        _ ≤ ((1 / 4 : ℝ) / 2 ^ n) * 2 :=
            mul_le_mul (hUn_inv_sub z hz) h2 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) := h4_two
    have hQn_step : ∀ z ∈ U₂, ‖Qn' z - Qn z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Qn' z - Qn z = Qn z * Bn z := by
        dsimp only [Qn', Vn]; rw [mul_add, mul_one, add_sub_cancel_left]
      rw [hdiff]
      have h2 : ‖Qn z‖ ≤ 2 :=
        (hQn_bd z hz).1.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖Qn z * Bn z‖ ≤ ‖Qn z‖ * ‖Bn z‖ := norm_mul_le _ _
        _ ≤ 2 * ((1 / 8 : ℝ) / 2 ^ n) := mul_le_mul h2 (hBn_le z hz) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := h2_eighth
    have hQin_step : ∀ z ∈ U₂, ‖Qin' z - Qin z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun z hz ↦ by
      have hdiff : Qin' z - Qin z = ((Vn z)⁻¹ - 1) * Qin z := by
        dsimp only [Qin']; rw [sub_mul, one_mul]
      rw [hdiff]
      have h2 : ‖Qin z‖ ≤ 2 :=
        (hQn_bd z hz).2.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      calc ‖((Vn z)⁻¹ - 1) * Qin z‖ ≤ ‖(Vn z)⁻¹ - 1‖ * ‖Qin z‖ := norm_mul_le _ _
        _ ≤ ((1 / 4 : ℝ) / 2 ^ n) * 2 :=
            mul_le_mul (hVn_inv_sub z hz) h2 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) := h4_two
    have hhalf_eq : (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) = 2 - (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    refine ⟨(Fn', Pn', Pin', Qn', Qin'), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun z hz ↦ ⟨hPn_step z hz, hPin_step z hz⟩,
      fun z hz ↦ ⟨hQn_step z hz, hQin_step z hz⟩⟩
    · exact ((hUni_d.mono inter_subset_left).mul hFn_d).mul (hVn_d.mono inter_subset_right)
    · exact hPn_d.mul hUn_d
    · exact hUni_d.mul hPin_d
    · exact hQn_d.mul hVn_d
    · exact hVni_d.mul hQin_d
    · intro z hz
      have hUlr := Matrix.mul_nonsing_inv (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz))
      have hUrl := Matrix.nonsing_inv_mul (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz))
      refine ⟨?_, ?_⟩
      · calc Pn z * Un z * ((Un z)⁻¹ * Pin z) = Pn z * (Un z * (Un z)⁻¹) * Pin z := by
              simp only [Matrix.mul_assoc]
          _ = Pn z * Pin z := by rw [hUlr, Matrix.mul_one]
          _ = 1 := (hPinv z hz).1
      · calc (Un z)⁻¹ * Pin z * (Pn z * Un z) = (Un z)⁻¹ * (Pin z * Pn z) * Un z := by
              simp only [Matrix.mul_assoc]
          _ = (Un z)⁻¹ * Un z := by rw [(hPinv z hz).2, Matrix.mul_one]
          _ = 1 := hUrl
    · intro z hz
      have hVlr := Matrix.mul_nonsing_inv (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz))
      have hVrl := Matrix.nonsing_inv_mul (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz))
      refine ⟨?_, ?_⟩
      · calc Qn z * Vn z * ((Vn z)⁻¹ * Qin z) = Qn z * (Vn z * (Vn z)⁻¹) * Qin z := by
              simp only [Matrix.mul_assoc]
          _ = Qn z * Qin z := by rw [hVlr, Matrix.mul_one]
          _ = 1 := (hQinv z hz).1
      · calc (Vn z)⁻¹ * Qin z * (Qn z * Vn z) = (Vn z)⁻¹ * (Qin z * Qn z) * Vn z := by
              simp only [Matrix.mul_assoc]
          _ = (Vn z)⁻¹ * Vn z := by rw [(hQinv z hz).2, Matrix.mul_one]
          _ = 1 := hVrl
    · intro z hz
      have hUlr :=
        Matrix.mul_nonsing_inv (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz.1))
      have hVlr :=
        Matrix.mul_nonsing_inv (Vn z) ((Matrix.isUnit_iff_isUnit_det _).mp (hVn_u z hz.2))
      calc F z = Pn z * Fn z * Qin z := hfac z hz
        _ = Pn z * (Un z * (Un z)⁻¹) * Fn z * (Vn z * (Vn z)⁻¹) * Qin z := by
            rw [hUlr, hVlr, Matrix.mul_one, Matrix.mul_one]
        _ = Pn' z * Fn' z * Qin' z := by dsimp only [Pn', Fn', Qin']; simp only [Matrix.mul_assoc]
    · intro z hz
      have hUrl :=
        Matrix.nonsing_inv_mul (Un z) ((Matrix.isUnit_iff_isUnit_det _).mp (hUn_u z hz.1))
      have hkey : Fn' z - 1 = (Un z)⁻¹ * ((Fn z - 1) * Bn z) := by
        have hmid : Fn z * Vn z - Un z = (Fn z - 1) * Bn z := by
          have hab : An z - Bn z = Fn z - 1 := hAB z hz
          dsimp only [Un, Vn]
          calc Fn z * (1 + Bn z) - (1 + An z)
              = (Fn z - 1 - (An z - Bn z)) + (Fn z - 1) * Bn z := by noncomm_ring
            _ = (Fn z - 1) * Bn z := by rw [hab, sub_self, zero_add]
        calc Fn' z - 1 = (Un z)⁻¹ * (Fn z * Vn z) - (Un z)⁻¹ * Un z := by
              dsimp only [Fn']; rw [hUrl, Matrix.mul_assoc]
          _ = (Un z)⁻¹ * (Fn z * Vn z - Un z) := (mul_sub _ _ _).symm
          _ = (Un z)⁻¹ * ((Fn z - 1) * Bn z) := by rw [hmid]
      rw [hkey]
      calc ‖(Un z)⁻¹ * ((Fn z - 1) * Bn z)‖
          ≤ ‖(Un z)⁻¹‖ * (‖Fn z - 1‖ * ‖Bn z‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 2 * ((ε / 2 ^ n) * ((1 / 8 : ℝ) / 2 ^ n)) := by
            refine mul_le_mul (hUn_inv_le z hz.1)
              (mul_le_mul (hFn_cl z hz) (hBn_le z hz.2) (norm_nonneg _) hB)
              (by positivity) (by norm_num)
        _ ≤ ε / 2 ^ (n + 1) := by
            have hlhs : 2 * ((ε / 2 ^ n) * ((1 / 8 : ℝ) / 2 ^ n)) = ε / (4 * (2 ^ n) ^ 2) := by
              field_simp [ne_of_gt h2p]; ring
            rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : (2 : ℝ) ^ (n + 1) ≤ 4 * ((2 : ℝ) ^ n) ^ 2 := by
              rw [pow_succ, sq]; nlinarith [hpow_ge]
            exact mul_le_mul_of_nonneg_left hsq hεpos.le
    · intro z hz
      refine ⟨?_, ?_⟩
      · calc ‖Pn' z‖ = ‖Pn z + (Pn' z - Pn z)‖ := by abel_nf
          _ ≤ ‖Pn z‖ + ‖Pn' z - Pn z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hPn_bd z hz).1 (hPn_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
      · calc ‖Pin' z‖ = ‖Pin z + (Pin' z - Pin z)‖ := by abel_nf
          _ ≤ ‖Pin z‖ + ‖Pin' z - Pin z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hPn_bd z hz).2 (hPin_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
    · intro z hz
      refine ⟨?_, ?_⟩
      · calc ‖Qn' z‖ = ‖Qn z + (Qn' z - Qn z)‖ := by abel_nf
          _ ≤ ‖Qn z‖ + ‖Qn' z - Qn z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hQn_bd z hz).1 (hQn_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
      · calc ‖Qin' z‖ = ‖Qin z + (Qin' z - Qin z)‖ := by abel_nf
          _ ≤ ‖Qin z‖ + ‖Qin' z - Qin z‖ := norm_add_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
              add_le_add (hQn_bd z hz).2 (hQin_step z hz)
          _ = 2 - (1 / 2 : ℝ) ^ (n + 1) := hhalf_eq
    · intro hbdd hU₂_cob
      have hBn0 : Tendsto Bn (cobounded ℂ) (𝓝 0) := hBn_cob hbdd
      have hVn1 : Tendsto Vn (cobounded ℂ) (𝓝 1) := by
        simpa [Vn] using tendsto_const_nhds.add hBn0
      have hVni1 : Tendsto (fun w ↦ (Vn w)⁻¹) (cobounded ℂ) (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using hBn0.norm.const_mul (2 : ℝ))
        filter_upwards [hU₂_cob] with w hw
        have h1 := (isUnit_one_add_of_norm_lt_one (hBn_lt w hw)).2.1
        have h2 : (1 / 2 : ℝ) ≤ 1 - ‖Bn w‖ := by
          have : (1 / 8 : ℝ) / 2 ^ n ≤ 1 / 8 := div_le_self (by norm_num) hpow_ge
          linarith [hBn_le w hw]
        calc ‖(Vn w)⁻¹ - 1‖ ≤ ‖Bn w‖ / (1 - ‖Bn w‖) := h1
          _ ≤ ‖Bn w‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h2
          _ = 2 * ‖Bn w‖ := by ring
      exact ⟨by simpa using (hQ_cob hbdd hU₂_cob).1.mul hVn1,
        by simpa using hVni1.mul (hQ_cob hbdd hU₂_cob).2⟩
  let S0 : (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) × (ℂ → Matrix (Fin m) (Fin m) ℂ) ×
      (ℂ → Matrix (Fin m) (Fin m) ℂ) :=
    (F, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  have hS0 : InvPred 0 S0 := by
    refine ⟨hF_diff, differentiableOn_const 1, differentiableOn_const 1,
      differentiableOn_const 1, differentiableOn_const 1,
      fun _ _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩,
      fun _ _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩,
      fun z _ ↦ by simp,
      fun z hz ↦ by simpa [ε, C] using hF_close z hz,
      fun _ _ ↦ ⟨by linarith [norm_one_matrix_le m], by linarith [norm_one_matrix_le m]⟩,
      fun _ _ ↦ ⟨by linarith [norm_one_matrix_le m], by linarith [norm_one_matrix_le m]⟩,
      fun _ _ ↦ ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩
  let seq : ∀ n : ℕ, { S // InvPred n S } :=
    Nat.rec ⟨S0, hS0⟩ fun n prev ↦
      ⟨Classical.choose (hstep n prev.1 prev.2),
        (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hseq_diff : ∀ n,
      (∀ z ∈ U₁, ‖(seq (n + 1)).1.2.1 z - (seq n).1.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖(seq (n + 1)).1.2.2.1 z - (seq n).1.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ z ∈ U₂, ‖(seq (n + 1)).1.2.2.2.1 z - (seq n).1.2.2.2.1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
        ‖(seq (n + 1)).1.2.2.2.2 z - (seq n).1.2.2.2.2 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := fun n ↦
    ⟨(Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1,
      (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2⟩
  obtain ⟨H₁, hH₁_d, _, hH₁_t⟩ := exists_differentiableOn_of_norm_step_le hU₁
    (fun n ↦ (seq n).2.2.1) (fun n z hz ↦ (hseq_diff n).1 z hz |>.1)
  obtain ⟨H₁i, _, _, hH₁i_t⟩ := exists_differentiableOn_of_norm_step_le hU₁
    (fun n ↦ (seq n).2.2.2.1) (fun n z hz ↦ (hseq_diff n).1 z hz |>.2)
  obtain ⟨H₂, hH₂_d, hH₂_bd, hH₂_t⟩ := exists_differentiableOn_of_norm_step_le hU₂
    (fun n ↦ (seq n).2.2.2.2.1) (fun n z hz ↦ (hseq_diff n).2 z hz |>.1)
  obtain ⟨H₂i, _, _, hH₂i_t⟩ := exists_differentiableOn_of_norm_step_le hU₂
    (fun n ↦ (seq n).2.2.2.2.2.1) (fun n z hz ↦ (hseq_diff n).2 z hz |>.2)
  have hH₁_inv : ∀ z ∈ U₁, H₁ z * H₁i z = 1 ∧ H₁i z * H₁ z = 1 := fun z hz ↦ by
    have hp1 := hH₁_t z hz
    have hp2 := hH₁i_t z hz
    have hmul1 : (fun n ↦ (seq n).1.2.1 z * (seq n).1.2.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.1 z hz).1
    have hmul2 : (fun n ↦ (seq n).1.2.2.1 z * (seq n).1.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.1 z hz).2
    exact ⟨tendsto_nhds_unique (hp1.mul hp2) (by rw [hmul1]; exact tendsto_const_nhds),
      tendsto_nhds_unique (hp2.mul hp1) (by rw [hmul2]; exact tendsto_const_nhds)⟩
  have hH₂_inv : ∀ z ∈ U₂, H₂ z * H₂i z = 1 ∧ H₂i z * H₂ z = 1 := fun z hz ↦ by
    have hp1 := hH₂_t z hz
    have hp2 := hH₂i_t z hz
    have hmul1 : (fun n ↦ (seq n).1.2.2.2.1 z * (seq n).1.2.2.2.2 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.1 z hz).1
    have hmul2 : (fun n ↦ (seq n).1.2.2.2.2 z * (seq n).1.2.2.2.1 z) = fun _ ↦ 1 :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.1 z hz).2
    exact ⟨tendsto_nhds_unique (hp1.mul hp2) (by rw [hmul1]; exact tendsto_const_nhds),
      tendsto_nhds_unique (hp2.mul hp1) (by rw [hmul2]; exact tendsto_const_nhds)⟩
  refine ⟨H₁, H₂, hH₁_d, hH₂_d,
    fun z hz ↦ Units.isUnit ⟨H₁ z, H₁i z, (hH₁_inv z hz).1, (hH₁_inv z hz).2⟩,
    fun z hz ↦ Units.isUnit ⟨H₂ z, H₂i z, (hH₂_inv z hz).1, (hH₂_inv z hz).2⟩, ?_, ?_⟩
  · intro z hz
    have hFn1 : Tendsto (fun n ↦ (seq n).1.1 z) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hgeom : Tendsto (fun n : ℕ ↦ ε / 2 ^ n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, one_div] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ε
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (seq n).2.2.2.2.2.2.2.2.2.1 z hz) hgeom
    have hprod := ((hH₁_t z hz.1).mul hFn1).mul (hH₂i_t z hz.2)
    have hconst : (fun n ↦ (seq n).1.2.1 z * (seq n).1.1 z * (seq n).1.2.2.2.2 z) = fun _ ↦ F z :=
      funext fun n ↦ ((seq n).2.2.2.2.2.2.2.2.1 z hz).symm
    rw [hconst] at hprod
    have heq : F z = H₁ z * 1 * H₂i z := tendsto_nhds_unique tendsto_const_nhds hprod
    have hinv_eq : H₂i z = (H₂ z)⁻¹ := by
      have hdet := (Matrix.isUnit_iff_isUnit_det (H₂ z)).mp
        (Units.isUnit ⟨H₂ z, H₂i z, (hH₂_inv z hz.2).1, (hH₂_inv z hz.2).2⟩)
      calc H₂i z = H₂i z * (H₂ z * (H₂ z)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (H₂i z * H₂ z) * (H₂ z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (H₂ z)⁻¹ := by rw [(hH₂_inv z hz.2).2, Matrix.one_mul]
    rw [heq, Matrix.mul_one, hinv_eq]
  · intro hbdd hU₂_cob
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
    have hQN : Tendsto (fun w ↦ (seq N).1.2.2.2.1 w) (cobounded ℂ) (𝓝 1) :=
      ((seq N).2.2.2.2.2.2.2.2.2.2.2.2 hbdd hU₂_cob).1
    filter_upwards [hU₂_cob, Metric.tendsto_nhds.mp hQN (δ / 2) (half_pos hδ)] with w hw hQw
    calc dist (H₂ w) 1 ≤ dist (H₂ w) ((seq N).1.2.2.2.1 w) + dist ((seq N).1.2.2.2.1 w) 1 :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by
          rw [dist_eq_norm]
          exact (hH₂_bd N w hw).trans_lt hN) hQw
      _ = δ := add_halves δ

end CartanLemma

end TauCeti.RiemannSurface.MeromorphicFunction
