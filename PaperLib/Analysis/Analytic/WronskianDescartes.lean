module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.SignVariations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Real-Analytic Wronskians, Frobenius–Pólya Identity, and Descartes' Rule of Signs

This module develops the real-analytic Wronskian calculus on `ℝ`, proves the Frobenius–Pólya
derivative identity for quotient Wronskians (Pólya–Szegő, *Problems and Theorems in Analysis II*,
Part V, p. 108), defines the multiplicity-weighted analytic root count `analyticRootCount`, and
establishes the Pólya–Szegő characterization of analytic function sequences satisfying Descartes'
rule of signs on an open connected interval (Vol. II, Part V, Nos. 87 and 90).

## Main declarations

* `Analytic.wronskian`, `Analytic.wronskian_def`, `Analytic.wronskian_zero`,
  `Analytic.wronskian_one`: Wronskian determinant of a finite family of real functions via
  `iteratedDeriv`.
* `Analytic.wronskian_smul_const`, `Analytic.wronskian_reindex`,
  `Analytic.wronskian_update_sum`, `Analytic.wronskian_linear_comb_last`,
  `Analytic.wronskian_smul_fun`, `Analytic.wronskian_comp`, `Analytic.wronskian_cons_one`:
  algebraic and analytic transformation rules for Wronskians.
* `Analytic.wronskian_hasDerivAt`, `Analytic.wronskian_div_hasDerivAt`,
  `Analytic.wronskian_frobenius_polya`: bordered-row derivative formula and Frobenius–Pólya
  quotient differentiation identity.
* `Analytic.analyticRootCount`, `Analytic.analyticRootCount_def`,
  `Analytic.analyticRootCount_eq_sum`, `Analytic.analyticRootCount_le_iff`:
  multiplicity-weighted analytic root count on a set `I`.
* `Analytic.SatisfiesDescartesRule`, `Analytic.satisfiesDescartesRule_def`,
  `Analytic.polya_szego_descartes_iff`: Pólya–Szegő characterization of real-analytic sequences
  satisfying Descartes' rule of signs on an open preconnected subset of `ℝ`.
-/

public section

open Filter Set
open scoped Topology

namespace Analytic

/-! ### Real-analytic Wronskians and algebraic transformations -/

/-- The Wronskian matrix of a finite family `h : Fin k → ℝ → ℝ` at `x : ℝ`, whose `(i, j)` entry
is `iteratedDeriv i.1 (h j) x`. -/
private noncomputable def wronskianMatrix {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦ iteratedDeriv i.1 (h j) x

/-- The Wronskian determinant of a finite family `h : Fin k → ℝ → ℝ` at `x : ℝ`. -/
noncomputable def wronskian {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin k ↦ iteratedDeriv i.1 (h j) x)

/-- Definitional expansion of `Analytic.wronskian`. -/
theorem wronskian_def {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    wronskian h x = Matrix.det (Matrix.of fun i j : Fin k ↦ iteratedDeriv i.1 (h j) x) := by
  rfl

private theorem wronskian_eq_det_wronskianMatrix {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    wronskian h x = (wronskianMatrix h x).det := rfl

/-- The Wronskian of an empty family is `1`. -/
@[simp] theorem wronskian_zero (h : Fin 0 → ℝ → ℝ) (x : ℝ) : wronskian h x = 1 := by
  rw [wronskian_def]; exact Matrix.det_fin_zero

/-- The Wronskian of a singleton family `h : Fin 1 → ℝ → ℝ` at `x` is `h 0 x`. -/
@[simp] theorem wronskian_one (h : Fin 1 → ℝ → ℝ) (x : ℝ) : wronskian h x = h 0 x := by
  rw [wronskian_def, Matrix.det_fin_one]; simp

/-- The Wronskian of a pair `h : Fin 2 → ℝ → ℝ` at `x` is
`h 0 x * deriv (h 1) x - h 1 x * deriv (h 0) x`. -/
theorem wronskian_two (h : Fin 2 → ℝ → ℝ) (x : ℝ) :
    wronskian h x = h 0 x * deriv (h 1) x - h 1 x * deriv (h 0) x := by
  rw [wronskian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]

/-- Local agreement of functions in a neighborhood of `x` preserves their Wronskian at `x`. -/
theorem wronskian_congr_nhds {k : ℕ} {h₁ h₂ : Fin k → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, h₁ j =ᶠ[𝓝 x] h₂ j) : wronskian h₁ x = wronskian h₂ x := by
  rw [wronskian_def, wronskian_def]; congr 1; ext i j; exact (h j).iteratedDeriv_eq i.1

/-- If two entries of `h` coincide, the Wronskian vanishes. -/
theorem wronskian_eq_zero_of_eq {k : ℕ} {h : Fin k → ℝ → ℝ} {x : ℝ} {i j : Fin k}
    (hij : i ≠ j) (heq : h i = h j) : wronskian h x = 0 := by
  rw [wronskian_def]; exact Matrix.det_zero_of_column_eq hij fun r ↦ by simp [heq]

/-- Scaling every member of `h : Fin k → ℝ → ℝ` by a constant `e : ℝ` scales the Wronskian by
`e ^ k`. -/
theorem wronskian_smul_const {k : ℕ} (e : ℝ) (h : Fin k → ℝ → ℝ) (x : ℝ) :
    wronskian (fun j t ↦ e * h j t) x = e ^ k * wronskian h x := by
  rw [wronskian_def, wronskian_def, show (Matrix.of fun i j : Fin k ↦
      iteratedDeriv i.1 (fun t ↦ e * h j t) x) = e • Matrix.of fun i j : Fin k ↦
        iteratedDeriv i.1 (h j) x by ext i j; simp [iteratedDeriv_const_mul_field],
    Matrix.det_smul, Fintype.card_fin]

/-- Permuting the columns of `h : Fin k → ℝ → ℝ` by `σ : Equiv.Perm (Fin k)` multiplies the
Wronskian by `((σ.sign : ℤ) : ℝ)`. -/
theorem wronskian_reindex {k : ℕ} (h : Fin k → ℝ → ℝ) (σ : Equiv.Perm (Fin k)) (x : ℝ) :
    wronskian (h ∘ σ) x = ((σ.sign : ℤ) : ℝ) * wronskian h x := by
  rw [wronskian_eq_det_wronskianMatrix, wronskian_eq_det_wronskianMatrix,
    show wronskianMatrix (h ∘ σ) x = (wronskianMatrix h x).submatrix id σ from rfl,
    Matrix.det_permute']

private lemma det_updateCol_finset_sum {k : ℕ} {ι : Type*} (M : Matrix (Fin k) (Fin k) ℝ)
    (j : Fin k) (s : Finset ι) (c : ι → ℝ) (v : ι → Fin k → ℝ) :
    (M.updateCol j (∑ i ∈ s, c i • v i)).det = ∑ i ∈ s, c i * (M.updateCol j (v i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j fun r ↦ by simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih,
      Finset.sum_insert ha]

/-- Linearity of the Wronskian in any single column `j : Fin k` for a finite linear combination of
`(k - 1)`-times continuously differentiable functions at `x`. -/
theorem wronskian_update_sum {k : ℕ} (h : Fin k → ℝ → ℝ) (j : Fin k) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ (k - 1 : ℕ) (f i) x) :
    wronskian (Function.update h j (fun t ↦ ∑ i ∈ s, c i * f i t)) x =
      ∑ i ∈ s, c i * wronskian (Function.update h j (f i)) x := by
  classical
  have hcol : (fun r : Fin k ↦
      iteratedDeriv r.1 (Function.update h j (fun t ↦ ∑ i ∈ s, c i * f i t) j) x) =
        ∑ i ∈ s, c i • fun r : Fin k ↦ iteratedDeriv r.1 (f i) x := by
    ext r; simp only [Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_fun_sum fun i hi ↦ contDiffAt_const.mul ((hf i hi).of_le
      (Nat.cast_le.mpr (by have := r.isLt; omega)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [iteratedDeriv_const_mul_field]
  have hmat : wronskianMatrix (Function.update h j (fun t ↦ ∑ i ∈ s, c i * f i t)) x =
      (wronskianMatrix h x).updateCol j
        (∑ i ∈ s, c i • fun r : Fin k ↦ iteratedDeriv r.1 (f i) x) := by
    ext r col; by_cases hcol_eq : col = j
    · subst hcol_eq; simp only [wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self]
      exact congrFun hcol r
    · simp [wronskianMatrix, Matrix.updateCol_ne hcol_eq, Function.update_of_ne hcol_eq]
  rw [wronskian_eq_det_wronskianMatrix, hmat, det_updateCol_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wronskian_eq_det_wronskianMatrix]; congr 2; ext r col; by_cases hcol_eq : col = j
  · subst hcol_eq; simp [wronskianMatrix]
  · simp [wronskianMatrix, Matrix.updateCol_ne hcol_eq, Function.update_of_ne hcol_eq]

/-- Linearity of the Wronskian in its last entry `Fin.snoc h _`. -/
theorem wronskian_linear_comb_last {m : ℕ} (h : Fin m → ℝ → ℝ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) x) :
    wronskian (Fin.snoc h (fun t ↦ ∑ i ∈ s, c i * f i t)) x =
      ∑ i ∈ s, c i * wronskian (Fin.snoc h (f i)) x := by
  let h0 : Fin (m + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ) h (fun _ ↦ 0)
  have hsnoc (g : ℝ → ℝ) :
      Fin.snoc (α := fun _ ↦ ℝ → ℝ) h g = Function.update h0 (Fin.last m) g := by
    ext col; refine Fin.lastCases (by simp [h0]) (fun i ↦ by simp [h0]) col
  simp_rw [hsnoc]; exact wronskian_update_sum h0 (Fin.last m) s c f x hf

/-! ### Multiplication by a common factor, composition, and constant-1 augmentation -/

/-- Multiplying every function in `h : Fin k → ℝ → ℝ` by a `C^k` scalar factor `w : ℝ → ℝ`
multiplies the Wronskian at `x` by `w x ^ k`. -/
theorem wronskian_smul_fun {k : ℕ} (w : ℝ → ℝ) (h : Fin k → ℝ → ℝ) (x : ℝ)
    (hw : ContDiffAt ℝ k w x) (hh : ∀ j, ContDiffAt ℝ k (h j) x) :
    wronskian (fun j t ↦ w t * h j t) x = w x ^ k * wronskian h x := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i p : Fin k ↦
    if p ≤ i then (i.1.choose p.1 : ℝ) * iteratedDeriv (i.1 - p.1) w x else 0
  have htri : L.IsLowerTriangular := fun i p hip ↦ by
    simp [L, show ¬ p ≤ i from fun h ↦ not_lt_of_ge h hip]
  have hmat : wronskianMatrix (fun j t ↦ w t * h j t) x = L * wronskianMatrix h x := by
    ext i j; simp only [wronskianMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [iteratedDeriv_fun_mul (hw.of_le (by norm_cast; omega)) ((hh j).of_le (by norm_cast; omega)),
      ← Finset.sum_range_reflect (fun m ↦
        (i.1.choose m : ℝ) * iteratedDeriv m w x * iteratedDeriv (i.1 - m) (h j) x) (i.1 + 1)]
    have hreflect : (∑ p ∈ Finset.range (i.1 + 1), (i.1.choose (i.1 + 1 - 1 - p) : ℝ) *
          iteratedDeriv (i.1 + 1 - 1 - p) w x * iteratedDeriv (i.1 - (i.1 + 1 - 1 - p)) (h j) x) =
        ∑ p ∈ Finset.range (i.1 + 1),
          (i.1.choose p : ℝ) * iteratedDeriv (i.1 - p) w x * iteratedDeriv p (h j) x :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hp_le : p ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        simp only [Nat.add_sub_cancel, Nat.sub_sub_self hp_le, Nat.choose_symm hp_le]
    have hsum_eq : (∑ p : Fin k, L i p * iteratedDeriv p.1 (h j) x) =
        ∑ p ∈ Finset.range k, (if p ≤ i.1 then
          (i.1.choose p : ℝ) * iteratedDeriv (i.1 - p) w x else 0) * iteratedDeriv p (h j) x := by
      rw [← Fin.sum_univ_eq_sum_range (fun p ↦ (if p ≤ i.1 then
        (i.1.choose p : ℝ) * iteratedDeriv (i.1 - p) w x else 0) * iteratedDeriv p (h j) x) k]; rfl
    rw [hreflect, hsum_eq, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    · exact Finset.sum_congr rfl fun p hp ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)]
    · intro p _ hp_not; simp only [Finset.mem_range] at hp_not; simp [show ¬ p ≤ i.1 by omega]
  rw [wronskian_eq_det_wronskianMatrix, wronskian_eq_det_wronskianMatrix, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L htri, show (∏ i : Fin k, L i i) = w x ^ k by simp [L]]

private lemma fin_strictMono_eq_id {len : ℕ} {f : Fin len → Fin len} (hf : StrictMono f)
    (m : Fin len) : f m = m := by
  have hle : ∀ a : ℕ, ∀ ha : a < len, a ≤ (f ⟨a, ha⟩).1 := fun a ↦ by
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha; have h1 := ih (by omega)
      have h2 := hf (show (⟨a, by omega⟩ : Fin len) < ⟨a + 1, ha⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)); omega
  have hge : ∀ (k : ℕ) (hk : k < len), (f ⟨len - 1 - k, by omega⟩).1 ≤ len - 1 - k := fun k ↦ by
    induction k with
    | zero => intro hk; have := (f ⟨len - 1 - 0, by omega⟩).isLt; omega
    | succ k ih =>
      intro hk; have h1 := ih (by omega)
      have h2 := hf (show (⟨len - 1 - (k + 1), by omega⟩ : Fin len) < ⟨len - 1 - k, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega)); omega
  have hm_lt := m.isLt; have hk := hge (len - 1 - m.1) (by omega)
  have hm_eq : (⟨len - 1 - (len - 1 - m.1), by omega⟩ : Fin len) = m :=
    Fin.ext (by change len - 1 - (len - 1 - m.1) = m.1; omega)
  rw [hm_eq, show len - 1 - (len - 1 - m.1) = m.1 by omega] at hk
  exact Fin.ext (le_antisymm hk (hle m.1 hm_lt))

private lemma orderedFinpartition_eq_atomic_of_length_eq {n : ℕ} (c : OrderedFinpartition n)
    (hc : c.length = n) : c = OrderedFinpartition.atomic n := by
  have hsum : ∑ r : Fin c.length, c.partSize r = n := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  rcases c with ⟨len, partSize, partSize_pos, emb, _, parts_strictMono, _, _⟩
  dsimp only at hc hsum; subst hc
  have hpart : ∀ r : Fin len, partSize r = 1 := fun r ↦ by
    by_contra hr; have hr2 : 2 ≤ partSize r := by have := partSize_pos r; omega
    have h2 : ∑ m : Fin len, (if m = r then 2 else 1) ≤ ∑ m : Fin len, partSize m :=
      Finset.sum_le_sum fun m _ ↦ by
        split_ifs with hm
        · subst hm; exact hr2
        · exact partSize_pos m
    have hrest : ∑ m ∈ Finset.univ.erase r, (if m = r then 2 else 1) =
        ∑ _m ∈ Finset.univ.erase r, 1 :=
      Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
    have h3 : (∑ m : Fin len, if m = r then 2 else 1) = len + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      have := r.isLt; omega
    rw [h3, hsum] at h2; omega
  have hemb_id : ∀ (m : Fin len) (j : Fin (partSize m)), (emb m j : ℕ) = m.1 := fun m j ↦ by
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp (hpart m ▸ j.isLt)
    have hpm : partSize m - 1 = 0 := by rw [hpart m]
    have hj : j = ⟨partSize m - 1, Nat.sub_one_lt_of_lt (partSize_pos m)⟩ :=
      Fin.ext (hj0.trans hpm.symm)
    rw [hj, fin_strictMono_eq_id parts_strictMono m]
  ext
  · rfl
  · refine Function.hfunext rfl fun m₁ m₂ hm ↦ ?_; cases hm
    simp [OrderedFinpartition.atomic, hpart m₁]
  · refine Function.hfunext rfl fun m₁ m₂ hm ↦ ?_; cases hm
    refine Function.hfunext (by simp [OrderedFinpartition.atomic, hpart m₁]) fun j₁ j₂ hj ↦ ?_
    exact heq_of_eq (Fin.ext (by rw [hemb_id]; simp [OrderedFinpartition.atomic]))

/-- Composition rule for Wronskians: for `φ : ℝ → ℝ` and `h : Fin k → ℝ → ℝ` that are `C^k` at `t`
and `φ t` respectively,
`wronskian (fun j s ↦ h j (φ s)) t = deriv φ t ^ (k * (k - 1) / 2) * wronskian h (φ t)`. -/
theorem wronskian_comp {k : ℕ} (h : Fin k → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ)
    (hφ : ContDiffAt ℝ k φ t) (hh : ∀ j, ContDiffAt ℝ k (h j) (φ t)) :
    wronskian (fun j s ↦ h j (φ s)) t =
      deriv φ t ^ (k * (k - 1) / 2) * wronskian h (φ t) := by
  classical
  let T : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i ℓ : Fin k ↦
    ∑ c : OrderedFinpartition i.1 with c.length = ℓ.1,
      ∏ r : Fin c.length, iteratedDeriv (c.partSize r) φ t
  have htri : T.IsLowerTriangular := fun i ℓ hiℓ ↦ by
    simp only [T, Matrix.of_apply]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hlen : c.length = ℓ.1 := by simpa [Fin.ext_iff] using (Finset.mem_filter.mp hc).2
    have hlt : i.1 < ℓ.1 := hiℓ; have hle := c.length_le; omega
  have hmat : wronskianMatrix (fun j s ↦ h j (φ s)) t = T * wronskianMatrix h (φ t) := by
    ext i j; simp only [wronskianMatrix, Matrix.of_apply, Matrix.mul_apply]
    change iteratedDeriv i.1 (h j ∘ φ) t = ∑ ℓ : Fin k, T i ℓ * iteratedDeriv ℓ.1 (h j) (φ t)
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (hh j) hφ (by norm_cast; exact i.isLt.le),
      ← Finset.sum_fiberwise_of_maps_to (g := fun c : OrderedFinpartition i.1 ↦
        (⟨c.length, Nat.lt_of_le_of_lt c.length_le i.isLt⟩ : Fin k))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [T, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hlen : c.length = ℓ.1 := by simpa [Fin.ext_iff] using (Finset.mem_filter.mp hc).2
    rw [mul_comm (iteratedDeriv c.length _ _), congrArg (fun n ↦ iteratedDeriv n (h j) (φ t)) hlen]
  rw [wronskian_eq_det_wronskianMatrix, wronskian_eq_det_wronskianMatrix, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular T htri]
  have hdiag : ∀ i : Fin k, T i i = deriv φ t ^ i.1 := fun i ↦ by
    simp only [T, Matrix.of_apply]
    have hfilt : (Finset.univ.filter fun c : OrderedFinpartition i.1 ↦ c.length = i.1) =
        {OrderedFinpartition.atomic i.1} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨orderedFinpartition_eq_atomic_of_length_eq c, fun hc ↦ by subst hc; rfl⟩
    rw [hfilt, Finset.sum_singleton]
    simp [OrderedFinpartition.atomic_length, OrderedFinpartition.atomic_partSize, iteratedDeriv_one]
  rw [Finset.prod_congr rfl fun i _ ↦ hdiag i, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n), Finset.sum_range_id]

/-- Prepending the constant function `1` to `f : Fin m → ℝ → ℝ` reduces the order-`(m + 1)`
Wronskian to the order-`m` Wronskian of `(deriv (f 0), ..., deriv (f (m - 1)))`. -/
theorem wronskian_cons_one {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ) :
    wronskian (Fin.cons (fun _ ↦ 1) f) x = wronskian (fun j ↦ deriv (f j)) x := by
  rw [wronskian_eq_det_wronskianMatrix, wronskian_eq_det_wronskianMatrix,
    Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h00 : wronskianMatrix (Fin.cons (fun _ ↦ 1) f) x 0 0 = 1 := by simp [wronskianMatrix]
  have hzero : ∀ r : Fin m, wronskianMatrix (Fin.cons (fun _ ↦ 1) f) x r.succ 0 = 0 := fun r ↦ by
    simp [wronskianMatrix, iteratedDeriv_const]
  have hsub : (wronskianMatrix (Fin.cons (fun _ ↦ 1) f) x).submatrix Fin.succ Fin.succ =
      wronskianMatrix (fun j ↦ deriv (f j)) x := by
    ext i j; simp [wronskianMatrix, iteratedDeriv_succ']
  simp [h00, hzero, hsub]

/-! ### Bordered-row derivative and Frobenius–Pólya identity -/

private lemma contDiffAt_iteratedDeriv {n k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) : ContDiffAt ℝ (n - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing f n with
  | zero => simpa using hf
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [iteratedDeriv_succ']
    simpa [Nat.add_sub_cancel] using ih (hf.derivWithin (by norm_cast)) (Nat.le_add_left k m)

private lemma hasDerivAt_iteratedDeriv {n k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv hf hk.le).differentiableAt (by norm_cast; omega)).hasDerivAt

private lemma hasDerivAt_matrix_det {k : ℕ} (A : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A' : Matrix (Fin k) (Fin k) ℝ) (x : ℝ)
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) x) :
    HasDerivAt (fun t ↦ (A t).det) (∑ i : Fin k, ((A x).updateRow i (A' i)).det) x := by
  have hdet_eq (t : ℝ) : (A t).det =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, A t i (σ i) := by
    rw [← Matrix.det_transpose (A t), Matrix.det_apply']; simp [Matrix.transpose_apply]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      HasDerivAt (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, A t i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin k, A' i (σ i) * ∏ r ∈ Finset.univ.erase i, A x r (σ r)) x := fun σ _ ↦
    ((HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hA i (σ i)).const_mul _).congr_deriv
      (by congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm])
  have hsum := HasDerivAt.sum hterm
  rw [show (∑ σ : Equiv.Perm (Fin k), fun t ↦
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, A t i (σ i)) = fun t ↦ (A t).det by
    ext t; simp [hdet_eq]] at hsum
  have hval : (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin k, A' i (σ i) * ∏ r ∈ Finset.univ.erase i, A x r (σ r)) =
      ∑ i : Fin k, ((A x).updateRow i (A' i)).det := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.det_transpose ((A x).updateRow i (A' i)), Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ by
      congr 1
      have hprod : (∏ r : Fin k, ((A x).updateRow i (A' i)) r (σ r)) =
          A' i (σ i) * ∏ r ∈ Finset.univ.erase i, A x r (σ r) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ((A x).updateRow i (A' i)) r (σ r))
          (Finset.mem_univ i), Matrix.updateRow_self]
        exact congrArg (A' i (σ i) * ·)
          (Finset.prod_congr rfl fun r hr ↦ congrFun (Matrix.updateRow_ne
            (Finset.ne_of_mem_erase hr)) _)
      simpa [Matrix.transpose_apply] using hprod.symm
  rwa [hval] at hsum

/-- Differentiating the Wronskian of `h : Fin (m + 1) → ℝ → ℝ` at `x` replaces the last row
`Fin.last m` of the Wronskian matrix by `(iteratedDeriv (m + 1) (h j) x)`. -/
theorem wronskian_hasDerivAt {m : ℕ} (h : Fin (m + 1) → ℝ → ℝ) (x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (m + 1) (h j) x) :
    HasDerivAt (wronskian h)
      ((Matrix.updateRow (Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (h j) x)
        (Fin.last m) (fun j ↦ iteratedDeriv (m + 1) (h j) x)).det) x := by
  let A : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t ↦ wronskianMatrix h t
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv (i.1 + 1) (h j) x
  have hdet := hasDerivAt_matrix_det A A' x fun i j ↦ hasDerivAt_iteratedDeriv (hh j) i.isLt
  have hsum :
      (∑ i : Fin (m + 1), ((A x).updateRow i (A' i)).det) =
        ((Matrix.updateRow (Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (h j) x)
          (Fin.last m) (fun j ↦ iteratedDeriv (m + 1) (h j) x)).det) := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin m, ((A x).updateRow i.castSucc (A' i.castSucc)).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Matrix.det_zero_of_row_eq (i := i.castSucc) (j := i.succ)
        (by simp [Fin.ext_iff]) <| funext fun j ↦ by
          rw [Matrix.updateRow_self,
            Matrix.updateRow_ne (by simp [Fin.ext_iff] : i.succ ≠ i.castSucc)]
          simp [A, A', wronskianMatrix]
    rw [hinit, zero_add]; rfl
  have hfun : (fun t ↦ (A t).det) = wronskian h :=
    funext fun t ↦ (wronskian_eq_det_wronskianMatrix h t).symm
  rwa [hsum, hfun] at hdet

/-- **Desnanot–Jacobi minor identity** for the last two rows and columns of an `(n + 2) × (n + 2)`
matrix over a commutative ring. -/
private theorem desnanot_jacobi_last_two {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    let i₁ : Fin (n + 2) := (Fin.last n).castSucc
    let i₂ : Fin (n + 2) := Fin.last (n + 1)
    (M.submatrix i₁.succAbove i₁.succAbove).det *
        (M.submatrix i₂.succAbove i₂.succAbove).det -
      (M.submatrix i₂.succAbove i₁.succAbove).det *
        (M.submatrix i₁.succAbove i₂.succAbove).det =
      (M.submatrix (Fin.castLE (by omega : n ≤ n + 2))
        (Fin.castLE (by omega : n ≤ n + 2))).det * M.det := by
  classical
  let A' := Matrix.mvPolynomialX (Fin (n + 2)) (Fin (n + 2)) ℤ
  suffices hgen : let i₁ : Fin (n + 2) := (Fin.last n).castSucc
      let i₂ : Fin (n + 2) := Fin.last (n + 1)
      (A'.submatrix i₁.succAbove i₁.succAbove).det * (A'.submatrix i₂.succAbove i₂.succAbove).det -
        (A'.submatrix i₂.succAbove i₁.succAbove).det *
          (A'.submatrix i₁.succAbove i₂.succAbove).det =
        (A'.submatrix (Fin.castLE (by omega : n ≤ n + 2))
          (Fin.castLE (by omega : n ≤ n + 2))).det * A'.det by
    let φ : MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℤ →+* R :=
      (MvPolynomial.aeval fun p : Fin (n + 2) × Fin (n + 2) ↦ M p.1 p.2).toRingHom
    have hM : φ.mapMatrix A' = M := by ext i j; simp [A', φ]
    have hsub {k : ℕ} (r c : Fin k → Fin (n + 2)) :
        φ (A'.submatrix r c).det = (M.submatrix r c).det := by
      rw [RingHom.map_det]; congr 1; ext i j; simp [A', φ]
    simpa only [map_sub, map_mul, hsub, show φ A'.det = M.det by rw [RingHom.map_det, hM]]
      using congrArg φ hgen
  dsimp only
  let i₁ : Fin (n + 2) := (Fin.last n).castSucc
  let i₂ : Fin (n + 2) := Fin.last (n + 1)
  let Rpoly := MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℤ
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) Rpoly :=
    Matrix.of fun r c ↦ if c.1 < n then (if r = c then 1 else 0) else A'.adjugate r c
  let e : Fin (n + 2) ≃ Fin n ⊕ Fin 2 := finSumFinEquiv.symm
  let Q : Matrix (Fin 2) (Fin 2) Rpoly :=
    Matrix.of fun r c : Fin 2 ↦ A'.adjugate (Fin.natAdd n r) (Fin.natAdd n c)
  have hP_det : P.det = (A'.submatrix i₁.succAbove i₁.succAbove).det *
        (A'.submatrix i₂.succAbove i₂.succAbove).det -
      (A'.submatrix i₂.succAbove i₁.succAbove).det *
        (A'.submatrix i₁.succAbove i₂.succAbove).det := by
    let Btr : Matrix (Fin n) (Fin 2) Rpoly :=
      Matrix.of fun r c ↦ A'.adjugate (Fin.castAdd 2 r) (Fin.natAdd n c)
    have hPe : Matrix.reindex e e P =
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) Rpoly) Btr 0 Q := by
      ext r c; rcases r with r | r <;> rcases c with c | c
      · simp [e, P, Btr, Q, Matrix.one_apply]
      · simp [e, P, Btr, Q]
      · simp [e, P, Btr, Q, show Fin.natAdd n r ≠ Fin.castAdd 2 c from fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega]
      · simp [e, P, Btr, Q]
    have hdetP : P.det = Q.det := by
      rw [← Matrix.det_reindex_self e P, hPe, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have hnat0 : Fin.natAdd n 0 = i₁ := by ext; simp [i₁]
    have hnat1 : Fin.natAdd n 1 = i₂ := by ext; simp [i₂]
    have hpow_odd : (-1 : Rpoly) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hQ00 : Q 0 0 = (A'.submatrix i₁.succAbove i₁.succAbove).det := by
      simp only [Q, Matrix.of_apply, hnat0, Matrix.adjugate_fin_succ_eq_det_submatrix]
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hQ11 : Q 1 1 = (A'.submatrix i₂.succAbove i₂.succAbove).det := by
      simp only [Q, Matrix.of_apply, hnat1, Matrix.adjugate_fin_succ_eq_det_submatrix]
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hQ01 : Q 0 1 = -(A'.submatrix i₂.succAbove i₁.succAbove).det := by
      simp only [Q, Matrix.of_apply, hnat0, hnat1, Matrix.adjugate_fin_succ_eq_det_submatrix]
      rw [show i₂.1 + i₁.1 = 2 * n + 1 by simp [i₁, i₂]; omega, hpow_odd, neg_one_mul]
    have hQ10 : Q 1 0 = -(A'.submatrix i₁.succAbove i₂.succAbove).det := by
      simp only [Q, Matrix.of_apply, hnat0, hnat1, Matrix.adjugate_fin_succ_eq_det_submatrix]
      rw [show i₁.1 + i₂.1 = 2 * n + 1 by simp [i₁, i₂]; omega, hpow_odd, neg_one_mul]
    rw [hdetP, Matrix.det_fin_two, hQ00, hQ11, hQ01, hQ10]; ring
  have hAP_entry (r c : Fin (n + 2)) :
      (A' * P) r c = if c.1 < n then A' r c else if r = c then A'.det else 0 := by
    rw [Matrix.mul_apply]; by_cases hc : c.1 < n; · simp [P, hc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        show ∑ k : Fin (n + 2), A' r k * P k c = ∑ k : Fin (n + 2), A' r k * A'.adjugate k c from
          Finset.sum_congr rfl fun k _ ↦ by simp [P, hc]]
      change (A' * A'.adjugate) r c = if r = c then A'.det else 0
      rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply,
        smul_ite, smul_eq_mul, mul_one, smul_zero]
  let A_tl : Matrix (Fin n) (Fin n) Rpoly :=
    A'.submatrix (Fin.castLE (by omega : n ≤ n + 2)) (Fin.castLE (by omega : n ≤ n + 2))
  have hAPe : Matrix.reindex e e (A' * P) = Matrix.fromBlocks A_tl 0
      (Matrix.of fun r c ↦ A' (Fin.natAdd n r) (Fin.castAdd 2 c))
      (A'.det • (1 : Matrix (Fin 2) (Fin 2) Rpoly)) := by
    ext r c; rcases r with r | r <;> rcases c with c | c
    · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_left, hAP_entry, Fin.val_castAdd, c.isLt, ↓reduceIte,
        Matrix.fromBlocks_apply₁₁, A_tl]
      have hca (k : Fin n) : Fin.castAdd 2 k = Fin.castLE (by omega : n ≤ n + 2) k :=
        Fin.ext (by simp)
      rw [hca r, hca c]
    · simp [e, hAP_entry, show Fin.castAdd 2 r ≠ Fin.natAdd n c from fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega]
    · simp [e, hAP_entry]
    · simp [e, hAP_entry, Matrix.one_apply]
  have hAP_det : (A' * P).det = A_tl.det * A'.det ^ 2 := by
    rw [← Matrix.det_reindex_self e (A' * P), hAPe, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rw [← hP_det, mul_left_cancel₀ (Matrix.det_mvPolynomialX_ne_zero (Fin (n + 2)) ℤ)
    (show A'.det * P.det = A'.det * (A_tl.det * A'.det) by rw [← Matrix.det_mul, hAP_det]; ring)]

/-- Base case (`m = 1`) of the Frobenius–Pólya differentiation formula:
`(ψ₁ / ψ₀)' = W(ψ₀, ψ₁) / ψ₀²`. -/
theorem wronskian_div_hasDerivAt (ψ₀ ψ₁ : ℝ → ℝ) (x : ℝ)
    (h₀ : ContDiffAt ℝ 1 ψ₀ x) (h₁ : ContDiffAt ℝ 1 ψ₁ x) (hne : ψ₀ x ≠ 0) :
    HasDerivAt (fun t ↦ ψ₁ t / ψ₀ t) (wronskian ![ψ₀, ψ₁] x / ψ₀ x ^ 2) x := by
  have hdiv := (h₁.differentiableAt (by simp)).hasDerivAt.div
    (h₀.differentiableAt (by simp)).hasDerivAt hne
  have hw : wronskian ![ψ₀, ψ₁] x = deriv ψ₁ x * ψ₀ x - ψ₁ x * deriv ψ₀ x := by
    rw [wronskian_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rwa [← hw] at hdiv

/-- **Frobenius–Pólya derivative identity** (Pólya–Szegő, Part V, p. 108): for `m ≥ 1` and
`ψ : Fin (m + 1) → ℝ → ℝ` `C^m` at `x` with `W(ψ₀, ..., ψ_{m-1})(x) ≠ 0`, differentiating
`W(ψ₀, ..., ψ_{m-2}, ψₘ) / W(ψ₀, ..., ψ_{m-2}, ψ_{m-1})` at `x` yields
`W(ψ₀, ..., ψ_{m-2}) * W(ψ₀, ..., ψₘ) / W(ψ₀, ..., ψ_{m-1})²`. -/
theorem wronskian_frobenius_polya {m : ℕ} (hm : 1 ≤ m) (ψ : Fin (m + 1) → ℝ → ℝ) (x : ℝ)
    (hψ : ∀ j, ContDiffAt ℝ m (ψ j) x)
    (hne : wronskian (ψ ∘ Fin.castSucc) x ≠ 0) :
    HasDerivAt
      (fun t ↦
        wronskian (ψ ∘ (⟨m - 1, by omega⟩ : Fin (m + 1)).succAbove) t /
          wronskian (ψ ∘ Fin.castSucc) t)
      (wronskian (ψ ∘ Fin.castLE (by omega : m - 1 ≤ m + 1)) x * wronskian ψ x /
        wronskian (ψ ∘ Fin.castSucc) x ^ 2)
      x := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hdiv := wronskian_div_hasDerivAt (ψ 0) (ψ 1) x (hψ 0) (hψ 1)
      (by simpa [Function.comp_def] using hne)
    have hfun : (fun t ↦ ψ 1 t / ψ 0 t) =
        fun t ↦ wronskian (ψ ∘ (⟨0, by omega⟩ : Fin 2).succAbove) t /
          wronskian (ψ ∘ Fin.castSucc) t := by ext t; simp [wronskian_one, Function.comp_def]
    have hval : wronskian ![ψ 0, ψ 1] x / ψ 0 x ^ 2 =
        wronskian (ψ ∘ Fin.castLE (by omega : 0 ≤ 2)) x * wronskian ψ x /
          wronskian (ψ ∘ Fin.castSucc) x ^ 2 := by
      have hpair : ![ψ 0, ψ 1] = ψ := by ext j; fin_cases j <;> rfl
      rw [wronskian_zero, one_mul, hpair]; simp [wronskian_one, Function.comp_def]
    rwa [hfun, hval] at hdiv
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    let i₁ : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    let i₂ : Fin (n + 3) := Fin.last (n + 2)
    have hi₁ : (⟨n + 2 - 1, by omega⟩ : Fin (n + 3)) = i₁ := by ext; simp [i₁]
    have hi₂_cast : i₂.succAbove = (Fin.castSucc : Fin (n + 2) → Fin (n + 3)) := by
      ext k; simp [i₂, Fin.succAbove_last]
    have hquot := (wronskian_hasDerivAt (ψ ∘ i₁.succAbove) x (fun _ ↦ hψ _)).div
      (wronskian_hasDerivAt (ψ ∘ i₂.succAbove) x (fun _ ↦ hψ _)) (by simpa [hi₂_cast] using hne)
    let M : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := wronskianMatrix ψ x
    have hM_i1 (p : Fin (n + 3)) : (M.submatrix i₁.succAbove p.succAbove).det =
        (Matrix.updateRow
          (Matrix.of fun i j : Fin (n + 2) ↦ iteratedDeriv i.1 ((ψ ∘ p.succAbove) j) x)
          (Fin.last (n + 1)) (fun j ↦ iteratedDeriv (n + 2) ((ψ ∘ p.succAbove) j) x)).det := by
      congr 1; ext i j
      exact Fin.lastCases (by simp [M, wronskianMatrix, i₁])
        (fun r ↦ by simp [M, wronskianMatrix, i₁]) i
    have hM_i2 (p : Fin (n + 3)) :
        (M.submatrix i₂.succAbove p.succAbove).det = wronskian (ψ ∘ p.succAbove) x := by
      rw [wronskian_eq_det_wronskianMatrix]; congr 1; ext i j; simp [M, wronskianMatrix, hi₂_cast]
    have hdj := desnanot_jacobi_last_two M; dsimp only at hdj
    have hM_tl : (M.submatrix (Fin.castLE (by omega : n + 1 ≤ n + 3))
          (Fin.castLE (by omega : n + 1 ≤ n + 3))).det =
        wronskian (ψ ∘ Fin.castLE (by omega : n + 2 - 1 ≤ n + 3)) x := by
      rw [wronskian_eq_det_wronskianMatrix]; rfl
    have hM_full : M.det = wronskian ψ x := (wronskian_eq_det_wronskianMatrix ψ x).symm
    have hnum :
        ((Matrix.updateRow
            (Matrix.of fun i j : Fin (n + 2) ↦ iteratedDeriv i.1 ((ψ ∘ i₁.succAbove) j) x)
            (Fin.last (n + 1)) (fun j ↦ iteratedDeriv (n + 2) ((ψ ∘ i₁.succAbove) j) x)).det *
            wronskian (ψ ∘ i₂.succAbove) x -
          wronskian (ψ ∘ i₁.succAbove) x * (Matrix.updateRow
            (Matrix.of fun i j : Fin (n + 2) ↦ iteratedDeriv i.1 ((ψ ∘ i₂.succAbove) j) x)
            (Fin.last (n + 1)) (fun j ↦ iteratedDeriv (n + 2) ((ψ ∘ i₂.succAbove) j) x)).det) =
          wronskian (ψ ∘ Fin.castLE (by omega : n + 2 - 1 ≤ n + 3)) x * wronskian ψ x := by
      rw [← hM_i1 i₁, ← hM_i1 i₂, ← hM_i2 i₁, ← hM_i2 i₂, ← hM_tl, ← hM_full]; exact hdj
    rw [hnum] at hquot
    convert hquot using 1
    · ext t; simp only [hi₁, hi₂_cast]; rfl
    · rw [hi₂_cast]

/-! ### Multiplicity-weighted analytic root count and Descartes' rule of signs -/

/-- Multiplicity-weighted count of real zeros of `g : ℝ → ℝ` on a set `I : Set ℝ`. Returns
`∑ x ∈ F, analyticOrderNatAt g x` when `{x ∈ I | g x = 0}` is a finite set `F` at every point
of which `g` has finite analytic order, and `⊤` otherwise. -/
noncomputable def analyticRootCount (g : ℝ → ℝ) (I : Set ℝ) : ℕ∞ :=
  @dite ℕ∞
    (∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | g x = 0} ∧ ∀ x ∈ F, analyticOrderAt g x ≠ ⊤)
    (Classical.propDecidable _)
    (fun h ↦ (↑(∑ x ∈ h.choose, analyticOrderNatAt g x) : ℕ∞)) (fun _ ↦ ⊤)

/-- Definitional expansion of `Analytic.analyticRootCount`. -/
theorem analyticRootCount_def (g : ℝ → ℝ) (I : Set ℝ) :
    analyticRootCount g I =
      @dite ℕ∞
        (∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | g x = 0} ∧ ∀ x ∈ F, analyticOrderAt g x ≠ ⊤)
        (Classical.propDecidable _)
        (fun h ↦ (↑(∑ x ∈ h.choose, analyticOrderNatAt g x) : ℕ∞)) (fun _ ↦ ⊤) := by rfl

/-- Evaluation of `Analytic.analyticRootCount` on a finite zero locus with finite analytic
orders. -/
theorem analyticRootCount_eq_sum {g : ℝ → ℝ} {I : Set ℝ} {F : Finset ℝ}
    (hF : (↑F : Set ℝ) = {x ∈ I | g x = 0}) (hord : ∀ x ∈ F, analyticOrderAt g x ≠ ⊤) :
    analyticRootCount g I = ↑(∑ x ∈ F, analyticOrderNatAt g x) := by
  classical
  rw [analyticRootCount_def]; split_ifs with h
  · rw [Finset.coe_injective (h.choose_spec.1.trans hF.symm)]
  · exact absurd ⟨F, hF, hord⟩ h

/-- Any finite subset of `{x ∈ I | g x = 0}` gives a lower bound on
`Analytic.analyticRootCount`. -/
theorem sum_le_analyticRootCount {g : ℝ → ℝ} {I : Set ℝ} {F : Finset ℝ}
    (hF : (↑F : Set ℝ) ⊆ {x ∈ I | g x = 0}) :
    ↑(∑ x ∈ F, analyticOrderNatAt g x) ≤ analyticRootCount g I := by
  classical
  rw [analyticRootCount_def]; split_ifs with hex
  · norm_cast; exact Finset.sum_le_sum_of_subset
      (by rw [← Finset.coe_subset, hex.choose_spec.1]; exact hF)
  · exact le_top

/-- If `g` has no zeros in `I`, then `analyticRootCount g I = 0`. -/
theorem analyticRootCount_eq_zero_of_ne_zero {g : ℝ → ℝ} {I : Set ℝ} (hg : ∀ x ∈ I, g x ≠ 0) :
    analyticRootCount g I = 0 := by
  have hF : (↑(∅ : Finset ℝ) : Set ℝ) = {x ∈ I | g x = 0} := by
    ext x; simp only [Finset.coe_empty, mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    exact hg x
  simpa using analyticRootCount_eq_sum hF (fun _ h ↦ by simp at h)

/-- If `g` vanishes identically on a nonempty open set `I`, then `analyticRootCount g I = ⊤`. -/
theorem analyticRootCount_eq_top_of_eqOn_zero {g : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIne : I.Nonempty) (hg : Set.EqOn g 0 I) :
    analyticRootCount g I = ⊤ := by
  classical
  rw [analyticRootCount_def]
  refine dite_eq_right_iff.mpr fun ⟨F, hF, hord⟩ ↦ False.elim ?_
  obtain ⟨x, hx⟩ := hIne
  exact hord x (by rw [← Finset.mem_coe, hF]; exact ⟨hx, hg hx⟩) (analyticOrderAt_eq_top.mpr (by
    filter_upwards [hIopen.mem_nhds hx] with z hz; exact hg hz))

private lemma analyticOrderAt_ne_top_on_of_ne_zero {g : ℝ → ℝ} {I : Set ℝ}
    (hg : AnalyticOnNhd ℝ g I) (hIconn : IsPreconnected I) (hne : ∃ x ∈ I, g x ≠ 0) :
    ∀ x ∈ I, analyticOrderAt g x ≠ ⊤ := fun x hx htop ↦ by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  exact hx₀_ne (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hIconn hx
    (analyticOrderAt_eq_top.mp htop) hx₀)

private lemma one_le_analyticOrderNatAt_of_zero {g : ℝ → ℝ} {x : ℝ}
    (hg : AnalyticAt ℝ g x) (hntop : analyticOrderAt g x ≠ ⊤) (hg0 : g x = 0) :
    1 ≤ analyticOrderNatAt g x := by
  have hnz := hg.analyticOrderAt_ne_zero.mpr hg0
  have hcast := Nat.cast_analyticOrderNatAt hntop
  by_contra hlt; have h0 : analyticOrderNatAt g x = 0 := by omega
  rw [h0, Nat.cast_zero] at hcast; exact hnz hcast.symm

/-- Characterization of `analyticRootCount g I ≤ n` via finite subsets of `{x ∈ I | g x = 0}` for
an analytic function not identically zero on a preconnected set `I`. -/
theorem analyticRootCount_le_iff {g : ℝ → ℝ} {I : Set ℝ} (hg : AnalyticOnNhd ℝ g I)
    (hIconn : IsPreconnected I) (hne : ∃ x ∈ I, g x ≠ 0) (n : ℕ) :
    analyticRootCount g I ≤ (n : ℕ∞) ↔
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ {x ∈ I | g x = 0} →
        ∑ x ∈ F, analyticOrderNatAt g x ≤ n := by
  have hord_all := analyticOrderAt_ne_top_on_of_ne_zero hg hIconn hne
  constructor
  · exact fun hle F hF ↦ Nat.cast_le.mp ((sum_le_analyticRootCount hF).trans hle)
  · intro hbound
    let Z : Set ℝ := {x ∈ I | g x = 0}
    have hZ_fin : Z.Finite := by
      by_contra hinf
      obtain ⟨F, hFZ, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      have hge1 : ∀ x ∈ F, 1 ≤ analyticOrderNatAt g x := fun x hx ↦
        let hxZ := hFZ (Finset.mem_coe.mpr hx)
        one_le_analyticOrderNatAt_of_zero (hg x hxZ.1) (hord_all x hxZ.1) hxZ.2
      have hsum_ge : F.card ≤ ∑ x ∈ F, analyticOrderNatAt g x := by
        simpa using Finset.sum_le_sum hge1
      have := hbound F hFZ; omega
    have hF_eq : (↑hZ_fin.toFinset : Set ℝ) = Z := hZ_fin.coe_toFinset
    rw [analyticRootCount_eq_sum hF_eq fun x hx ↦
      hord_all x (hF_eq ▸ Finset.mem_coe.mp hx : x ∈ Z).1]
    exact Nat.cast_le.mpr (hbound hZ_fin.toFinset (by rw [hF_eq]))

private lemma analyticRootCount_congr_of_order_eq {f g : ℝ → ℝ} {I : Set ℝ}
    (hzeros : {x ∈ I | f x = 0} = {x ∈ I | g x = 0})
    (hord : ∀ x ∈ I, analyticOrderAt f x = analyticOrderAt g x) :
    analyticRootCount f I = analyticRootCount g I := by
  classical
  rw [analyticRootCount_def, analyticRootCount_def]
  have heq : (∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | f x = 0} ∧ ∀ x ∈ F, analyticOrderAt f x ≠ ⊤) ↔
      (∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | g x = 0} ∧ ∀ x ∈ F, analyticOrderAt g x ≠ ⊤) := by
    constructor <;> rintro ⟨F, hF, hordF⟩
    · exact ⟨F, hzeros ▸ hF, fun x hx ↦ by
        simpa [hord x (hF ▸ Finset.mem_coe.mpr hx : x ∈ {x ∈ I | f x = 0}).1] using hordF x hx⟩
    · exact ⟨F, hzeros.symm ▸ hF, fun x hx ↦ by
        simpa [hord x (hF ▸ Finset.mem_coe.mpr hx : x ∈ {x ∈ I | g x = 0}).1] using hordF x hx⟩
  by_cases h1 :
      ∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | f x = 0} ∧ ∀ x ∈ F, analyticOrderAt f x ≠ ⊤
  · have h2 := heq.mp h1; simp only [h1, h2, ↓reduceDIte]
    rw [Finset.coe_injective (h1.choose_spec.1.trans (hzeros.trans h2.choose_spec.1.symm))]; congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp [analyticOrderNatAt, hord x (h2.choose_spec.1 ▸ Finset.mem_coe.mpr hx).1]
  · simp only [h1, show ¬ ∃ F : Finset ℝ, (↑F : Set ℝ) = {x ∈ I | g x = 0} ∧
        ∀ x ∈ F, analyticOrderAt g x ≠ ⊤ from fun h ↦ h1 (heq.mpr h), ↓reduceDIte]

private lemma analyticRootCount_div_eq {g h₀ : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hg : AnalyticOnNhd ℝ g I) (hh₀ : AnalyticOnNhd ℝ h₀ I)
    (hne : ∀ x ∈ I, h₀ x ≠ 0) :
    analyticRootCount (fun x ↦ g x / h₀ x) I = analyticRootCount g I := by
  refine analyticRootCount_congr_of_order_eq ?_ fun x hx ↦ ?_
  · ext x; simp only [Set.mem_ofPred_eq, div_eq_zero_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.resolve_right (hne x hx)⟩, fun ⟨hx, h⟩ ↦ ⟨hx, Or.inl h⟩⟩
  · have hdiv_an : AnalyticAt ℝ (fun y ↦ g y / h₀ y) x := (hg x hx).div (hh₀ x hx) (hne x hx)
    have hmul_ev : ((fun y ↦ g y / h₀ y) * h₀) =ᶠ[𝓝 x] g := by
      filter_upwards [hIopen.mem_nhds hx] with y hy; exact div_mul_cancel₀ (g y) (hne y hy)
    rw [← analyticOrderAt_congr hmul_ev, analyticOrderAt_mul hdiv_an (hh₀ x hx),
      (hh₀ x hx).analyticOrderAt_eq_zero.mpr (hne x hx), add_zero]

private lemma analyticRootCount_le_deriv_add_one {f : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconn : IsPreconnected I) (hf : AnalyticOnNhd ℝ f I) :
    analyticRootCount f I ≤ analyticRootCount (deriv f) I + 1 := by
  rcases eq_or_ne (analyticRootCount (deriv f) I) ⊤ with htop | hntop
  · simp [htop]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticRootCount (deriv f) I = n :=
    ⟨(analyticRootCount (deriv f) I).toNat, (ENat.natCast_toNat hntop).symm⟩
  rw [hn]
  rcases Set.eq_empty_or_nonempty I with rfl | hIne
  · simp [analyticRootCount_eq_zero_of_ne_zero (I := (∅ : Set ℝ))]
  have hderiv_ne : ∃ x₀ ∈ I, deriv f x₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact ENat.top_ne_natCast n
      ((analyticRootCount_eq_top_of_eqOn_zero hIopen hIne hzero).symm.trans hn)
  have hf_ne : ∃ x₁ ∈ I, f x₁ ≠ 0 := by
    obtain ⟨x₀, hx₀, hdx₀⟩ := hderiv_ne; by_contra hfzero; push Not at hfzero
    have heq : f =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hIopen.mem_nhds hx₀] with y hy; exact hfzero y hy
    exact hdx₀ (by simp [heq.deriv_eq])
  rw [← Nat.cast_one, ← Nat.cast_add, analyticRootCount_le_iff hf hIconn hf_ne (n + 1)]
  intro F hF; rcases F.eq_empty_or_nonempty with rfl | hFne; · simp
  have hderiv_an : AnalyticOnNhd ℝ (deriv f) I := fun x hx ↦ (hf x hx).deriv
  have hord_f := analyticOrderAt_ne_top_on_of_ne_zero hf hIconn hf_ne
  have hord_df := analyticOrderAt_ne_top_on_of_ne_zero hderiv_an hIconn hderiv_ne
  let xs : List ℝ := F.sort (· ≤ ·)
  have hxs_sorted : xs.SortedLT := F.sortedLT_sort
  have hxs_len : xs.length = F.card := F.length_sort (· ≤ ·)
  have hxs_lt {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
      xs[a] < xs[b] := (List.pairwise_iff_getElem.mp hxs_sorted.pairwise) _ _ ha hb hab
  have hxs_le {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length) (hab : a ≤ b) : xs[a] ≤ xs[b] :=
    hab.eq_or_lt.elim (fun h ↦ by subst h; rfl) (fun h ↦ (hxs_lt ha hb h).le)
  have hxs_mem (i : Fin xs.length) : xs[i] ∈ F := (F.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hrolle : ∀ i : Fin (F.card - 1),
      ∃ y ∈ Ioo (xs[i.1]'(by omega)) (xs[i.1 + 1]'(by omega)), deriv f y = 0 := fun i ↦ by
    have haZ := hF (Finset.mem_coe.mpr (hxs_mem ⟨i.1, by omega⟩))
    have hbZ := hF (Finset.mem_coe.mpr (hxs_mem ⟨i.1 + 1, by omega⟩))
    exact exists_deriv_eq_zero (hxs_lt (by omega) (by omega) (Nat.lt_succ_self i.1))
      (fun z hz ↦ (hf z (hIconn.ordConnected.out haZ.1 hbZ.1 hz)).continuousAt.continuousWithinAt)
      (haZ.2.trans hbZ.2.symm)
  choose y hy_mem hy_eq using hrolle
  let Y : Finset ℝ := Finset.univ.image y
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (hy_mem i).2; have := hxs_le (by omega) (by omega) (Nat.succ_le_of_lt hlt)
      have := (hy_mem j).1; linarith
    · rfl
    · have := (hy_mem j).2; have := hxs_le (by omega) (by omega) (Nat.succ_le_of_lt hgt)
      have := (hy_mem i).1; linarith
  have hY_card : Y.card = F.card - 1 := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
  have hY_sub : (↑Y : Set ℝ) ⊆ {x ∈ I | deriv f x = 0} := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨hIconn.ordConnected.out (hF (Finset.mem_coe.mpr (hxs_mem ⟨i.1, by omega⟩))).1
      (hF (Finset.mem_coe.mpr (hxs_mem ⟨i.1 + 1, by omega⟩))).1
      (Ioo_subset_Icc_self (hy_mem i)), hy_eq i⟩
  have hY_disj : Disjoint F Y := Finset.disjoint_left.mpr fun x hxF hxY ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxY
    obtain ⟨k, hk_lt, hxk⟩ := List.getElem_of_mem ((F.mem_sort (· ≤ ·)).mpr hxF)
    rcases le_or_gt k i.1 with hki | hik
    · have := hxs_le hk_lt (by omega) hki; have := (hy_mem i).1; linarith
    · have := hxs_le (by omega) hk_lt hik; have := (hy_mem i).2; linarith
  have hF_ord_ge1 : ∀ x ∈ F, 1 ≤ analyticOrderNatAt f x := fun x hx ↦
    let hxZ := hF (Finset.mem_coe.mpr hx)
    one_le_analyticOrderNatAt_of_zero (hf x hxZ.1) (hord_f x hxZ.1) hxZ.2
  have hF_deriv_ord : ∀ x ∈ F, analyticOrderNatAt (deriv f) x = analyticOrderNatAt f x - 1 :=
    fun x hx ↦ by
      have hxZ := hF (Finset.mem_coe.mpr hx); have hge1 := hF_ord_ge1 x hx
      have hf_eq : analyticOrderAt f x = ↑(analyticOrderNatAt f x - 1) + 1 := by
        rw [← Nat.cast_analyticOrderNatAt (hord_f x hxZ.1)]; norm_cast; omega
      rw [analyticOrderNatAt, (analyticOrderAt_deriv_eq_iff (hf x hxZ.1) hxZ.2).mp hf_eq,
        ENat.toNat_natCast]
  let F₂ : Finset ℝ := F.filter fun x ↦ 2 ≤ analyticOrderNatAt f x
  have hF₂_sub : (↑F₂ : Set ℝ) ⊆ {x ∈ I | deriv f x = 0} := fun x hx ↦ by
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    refine ⟨(hF (Finset.mem_coe.mpr hx'.1)).1, apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
    rw [hF_deriv_ord x hx'.1]; have := hx'.2; omega
  have hbound_df : ∑ x ∈ F₂ ∪ Y, analyticOrderNatAt (deriv f) x ≤ n :=
    (analyticRootCount_le_iff hderiv_an hIconn hderiv_ne n).mp hn.le (F₂ ∪ Y)
      (by rw [Finset.coe_union]; exact Set.union_subset hF₂_sub hY_sub)
  have hY_ord_ge1 : ∀ z ∈ Y, 1 ≤ analyticOrderNatAt (deriv f) z := fun z hz ↦
    let hzZ := hY_sub (Finset.mem_coe.mpr hz)
    one_le_analyticOrderNatAt_of_zero (hderiv_an z hzZ.1) (hord_df z hzZ.1) hzZ.2
  have hsum_F_sub :
      ∑ x ∈ F, (analyticOrderNatAt f x - 1) = ∑ x ∈ F₂, analyticOrderNatAt (deriv f) x := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x ↦ 2 ≤ analyticOrderNatAt f x)
      (fun x ↦ analyticOrderNatAt f x - 1)]
    have h0 : ∑ x ∈ F.filter (fun x ↦ ¬ 2 ≤ analyticOrderNatAt f x),
        (analyticOrderNatAt f x - 1) = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have := hF_ord_ge1 x (Finset.filter_subset _ _ hx)
      have := (Finset.mem_filter.mp hx).2; omega
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ (hF_deriv_ord x (Finset.filter_subset _ _ hx)).symm
  have hsum_F :
      ∑ x ∈ F, analyticOrderNatAt f x = ∑ x ∈ F, (analyticOrderNatAt f x - 1) + F.card := by
    have h1 : ∀ x ∈ F, analyticOrderNatAt f x = (analyticOrderNatAt f x - 1) + 1 := fun x hx ↦ by
      have := hF_ord_ge1 x hx; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_Y : F.card - 1 ≤ ∑ z ∈ Y, analyticOrderNatAt (deriv f) z := by
    simpa [hY_card] using Finset.sum_le_sum hY_ord_ge1
  rw [Finset.sum_union (hY_disj.mono_left (Finset.filter_subset _ _))] at hbound_df
  dsimp only [F₂] at hbound_df hsum_F_sub; have := hFne.card_pos; omega

/-- A finite sequence `h : Fin s → ℝ → ℝ` satisfies **Descartes' rule of signs** on `I : Set ℝ`
if every `h j` is real-analytic on `I` and every nontrivial real linear combination `∑ j, c j * h j`
has multiplicity-weighted root count on `I` bounded by `(List.ofFn c).signVariations`. -/
def SatisfiesDescartesRule {s : ℕ} (h : Fin s → ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ j, AnalyticOnNhd ℝ (h j) I) ∧
    ∀ c : Fin s → ℝ, c ≠ 0 →
      analyticRootCount (fun x ↦ ∑ j, c j * h j x) I ≤ ((List.ofFn c).signVariations : ℕ∞)

/-- Definitional expansion of `Analytic.SatisfiesDescartesRule`. -/
theorem satisfiesDescartesRule_def {s : ℕ} (h : Fin s → ℝ → ℝ) (I : Set ℝ) :
    SatisfiesDescartesRule h I ↔ (∀ j, AnalyticOnNhd ℝ (h j) I) ∧ ∀ c : Fin s → ℝ, c ≠ 0 →
      analyticRootCount (fun x ↦ ∑ j, c j * h j x) I ≤ ((List.ofFn c).signVariations : ℕ∞) := by
  rfl

/-! ### List.signVariations and OrderEmbedding auxiliary lemmas -/

private lemma signVariations_le_length_sub_one (l : List ℝ) : l.signVariations ≤ l.length - 1 := by
  rw [List.signVariations]
  have := (List.destutter_sublist (· ≠ ·) ((l.map SignType.sign).filter (· ≠ 0))).length_le
  have := List.length_filter_le (· ≠ (0 : SignType)) (l.map SignType.sign)
  have : (l.map SignType.sign).length = l.length := List.length_map _
  omega

private def predEmb {k s : ℕ} (f : Fin k ↪o Fin (s + 1)) (hf : ∀ r, 0 < (f r).1) :
    Fin k ↪o Fin s :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨(f r).1 - 1, by have := hf r; have := (f r).isLt; omega⟩)
    fun a b hab ↦ by
      have := hf a; have := hf b; have := f.strictMono hab
      change (f a).1 - 1 < (f b).1 - 1; exact Nat.sub_lt_sub_right (hf a) (f.strictMono hab)

private lemma predEmb_succ {k s : ℕ} (f : Fin k ↪o Fin (s + 1)) (hf : ∀ r, 0 < (f r).1)
    (r : Fin k) : (predEmb f hf r).succ = f r := by
  have := hf r; ext; change (f r).1 - 1 + 1 = (f r).1; omega

private lemma signVariations_ofFn_comp_orderEmb {ℓ s : ℕ} (e : Fin ℓ ↪o Fin s) (c : Fin s → ℝ)
    (hc : ∀ j, j ∉ Set.range e → c j = 0) :
    (List.ofFn c).signVariations = (List.ofFn (c ∘ e)).signVariations := by
  suffices hfilt : (List.ofFn c).filter (fun x : ℝ ↦ !decide (x = 0)) =
      (List.ofFn (c ∘ e)).filter (fun x : ℝ ↦ !decide (x = 0)) by
    rw [← List.signVariations_filter_ne_zero (List.ofFn c), hfilt,
      List.signVariations_filter_ne_zero]
  induction s generalizing ℓ with
  | zero =>
    obtain rfl : ℓ = 0 := by by_contra hne; exact Fin.elim0 (e ⟨0, Nat.pos_of_ne_zero hne⟩)
    simp
  | succ s ih =>
    by_cases h0 : (0 : Fin (s + 1)) ∈ Set.range e
    · obtain ⟨i₀, hi₀⟩ := h0
      cases ℓ with
      | zero => exact Fin.elim0 i₀
      | succ ℓ' =>
        have hi₀_eq : i₀ = 0 := by
          by_contra hne
          have hlt := e.strictMono (Fin.pos_of_ne_zero hne)
          rw [hi₀] at hlt; exact Fin.not_lt_zero _ hlt
        subst hi₀_eq
        let f : Fin ℓ' ↪o Fin (s + 1) := OrderEmbedding.ofStrictMono (fun r ↦ e r.succ)
          (fun a b hab ↦ e.strictMono (Fin.succ_lt_succ_iff.mpr hab))
        have hf_pos : ∀ r, 0 < (f r).1 := fun r ↦ by
          have hlt := e.strictMono (Fin.succ_pos r); rw [hi₀] at hlt; exact hlt
        let e' := predEmb f hf_pos
        have hc' : ∀ j : Fin s, j ∉ Set.range e' → (c ∘ Fin.succ) j = 0 := fun j hj ↦ by
          apply hc j.succ; rintro ⟨r, hr⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · rw [hi₀] at hr; exact Fin.succ_ne_zero j hr.symm
          · exact hj ⟨r', Fin.succ_injective _ (by rw [predEmb_succ]; exact hr)⟩
        have hih := ih e' (c ∘ Fin.succ) hc'
        have hcomp_eq : (c ∘ Fin.succ) ∘ e' = (c ∘ e) ∘ Fin.succ := by
          ext r; simp only [Function.comp_apply, e', predEmb_succ]; rfl
        rw [hcomp_eq] at hih
        rw [List.ofFn_succ, List.ofFn_succ, List.filter_cons, List.filter_cons,
          show (c ∘ e) 0 = c 0 by simp [hi₀]]
        change (if !decide (c 0 = 0) then c 0 :: _ else _) =
          if !decide (c 0 = 0) then c 0 :: _ else _
        split_ifs
        · exact congrArg (c 0 :: ·) hih
        · exact hih
    · have hc0 : c 0 = 0 := hc 0 h0
      have he_pos : ∀ r : Fin ℓ, 0 < (e r).1 := fun r ↦ by
        by_contra hle; exact h0 ⟨r, Fin.ext (Nat.eq_zero_of_le_zero (not_lt.mp hle))⟩
      let e' := predEmb e he_pos
      have hc' : ∀ j : Fin s, j ∉ Set.range e' → (c ∘ Fin.succ) j = 0 := fun j hj ↦ by
        apply hc j.succ; rintro ⟨r, hr⟩
        exact hj ⟨r, Fin.succ_injective _ (by rw [predEmb_succ]; exact hr)⟩
      have hih := ih e' (c ∘ Fin.succ) hc'
      rw [show (c ∘ Fin.succ) ∘ e' = c ∘ e by ext r; simp [e', predEmb_succ]] at hih
      rw [List.ofFn_succ, List.filter_cons, hc0]
      change (if (!decide ((0 : ℝ) = 0)) = true then _ else _) = _
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hih

private lemma signVariations_cons_same_sign {a b d : ℝ} (l : List ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : SignType.sign a = SignType.sign b) (hda : SignType.sign d = SignType.sign a) :
    (a :: b :: l).signVariations = (d :: l).signVariations := by
  rw [List.signVariations_cons_cons_of_ne_zero l ha hb,
    ite_eq_left_iff.mpr (fun h ↦ absurd hab h), add_zero]
  exact List.signVariations_congr (by simp [hab, hda])

private lemma signVariations_eq_length_sub_one_imp_alternating :
    ∀ {ℓ : ℕ} (d : Fin (ℓ + 1) → ℝ), (∀ j, d j ≠ 0) →
      ℓ ≤ (List.ofFn d).signVariations → ∀ j : Fin ℓ, d j.castSucc * d j.succ < 0
  | 0, _, _, _, j => Fin.elim0 j
  | ℓ + 1, d, hne, hvar, j => by
    rw [List.ofFn_succ] at hvar
    have hsucc : List.ofFn (fun i : Fin (ℓ + 1) ↦ d i.succ) =
        d 1 :: List.ofFn (fun i : Fin ℓ ↦ d i.succ.succ) := by simp only [List.ofFn_succ]; rfl
    rw [hsucc] at hvar
    have h0 : d 0 ≠ 0 := hne 0; have h1 : d 1 ≠ 0 := hne 1
    have hsign_ne : SignType.sign (d 0) ≠ SignType.sign (d 1) := fun hsame ↦ by
      rw [List.signVariations_cons_cons_of_ne_zero _ h0 h1,
        ite_eq_left_iff.mpr (fun h ↦ absurd hsame h), add_zero] at hvar
      have hle := signVariations_le_length_sub_one
        (d 1 :: List.ofFn (fun i : Fin ℓ ↦ d i.succ.succ))
      simp only [List.length_cons, List.length_ofFn] at hle; omega
    rw [List.signVariations_cons_cons_of_ne_zero _ h0 h1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsign_ne)] at hvar
    have hvar' : ℓ ≤ (List.ofFn (d ∘ Fin.succ)).signVariations := by
      rw [List.ofFn_succ]
      change ℓ ≤ (d 1 :: List.ofFn (fun i : Fin ℓ ↦ d i.succ.succ)).signVariations; omega
    have ih := signVariations_eq_length_sub_one_imp_alternating (d ∘ Fin.succ)
      (fun r ↦ hne r.succ) hvar'
    refine Fin.cases ?_ (fun r ↦ ih r) j
    rcases lt_trichotomy (d 0) 0 with h0n | h0z | h0p <;>
      rcases lt_trichotomy (d 1) 0 with h1n | h1z | h1p
    · exfalso; apply hsign_ne; rw [sign_eq_neg_one_iff.mpr h0n, sign_eq_neg_one_iff.mpr h1n]
    · exact absurd h1z h1
    · exact mul_neg_of_neg_of_pos h0n h1p
    · exact absurd h0z h0
    · exact absurd h0z h0
    · exact absurd h0z h0
    · exact mul_neg_of_pos_of_neg h0p h1n
    · exact absurd h1z h1
    · exfalso; apply hsign_ne; rw [sign_eq_one_iff.mpr h0p, sign_eq_one_iff.mpr h1p]

private lemma orderEmb_eq_of_range_eq {ℓ s : ℕ} {e₁ e₂ : Fin ℓ ↪o Fin s}
    (hr : Set.range e₁ = Set.range e₂) : e₁ = e₂ :=
  RelEmbedding.ext <| funext_iff.mp <|
    (e₁.strictMono.range_inj_of_wellFoundedLT e₂.strictMono).mp hr

private def consEmb {ℓ m : ℕ} (x₀ : Fin (m + 2)) (f : Fin ℓ ↪o Fin (m + 1))
    (hx₀ : ∀ r, x₀ < (f r).succ) : Fin (ℓ + 1) ↪o Fin (m + 2) :=
  OrderEmbedding.ofStrictMono (fun r ↦ Fin.cases x₀ (fun r' ↦ (f r').succ) r) fun a b hab ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact absurd hab (lt_irrefl _)
    · exact hx₀ b'
    · exact absurd hab (Fin.not_lt_zero _)
    · exact Fin.succ_lt_succ_iff.mpr (f.strictMono (Fin.succ_lt_succ_iff.mp hab))

private lemma consEmb_zero {ℓ m : ℕ} (x₀ : Fin (m + 2)) (f : Fin ℓ ↪o Fin (m + 1))
    (hx₀ : ∀ r, x₀ < (f r).succ) : consEmb x₀ f hx₀ 0 = x₀ := rfl

private lemma consEmb_succ {ℓ m : ℕ} (x₀ : Fin (m + 2)) (f : Fin ℓ ↪o Fin (m + 1))
    (hx₀ : ∀ r, x₀ < (f r).succ) (r : Fin ℓ) : consEmb x₀ f hx₀ r.succ = (f r).succ := rfl

/-! ### Pólya–Szegő characterization of Descartes' rule of signs -/

private lemma polya_szego_backward_all_nonzero :
    ∀ {s : ℕ} (h : Fin s → ℝ → ℝ) (I : Set ℝ),
      IsOpen I → I.Nonempty → IsPreconnected I →
      (∀ j, AnalyticOnNhd ℝ (h j) I) →
      (∀ (ℓ : ℕ) (e : Fin ℓ ↪o Fin s), ∀ x ∈ I, wronskian (h ∘ e) x ≠ 0) →
      (∀ (ℓ : ℕ) (e₁ e₂ : Fin ℓ ↪o Fin s), ∀ x ∈ I,
        0 < wronskian (h ∘ e₁) x * wronskian (h ∘ e₂) x) →
      ∀ c : Fin s → ℝ, c ≠ 0 → (∀ j, c j ≠ 0) →
        analyticRootCount (fun x ↦ ∑ j, c j * h j x) I ≤ ((List.ofFn c).signVariations : ℕ∞)
  | 0, _, _, _, _, _, _, _, _, c, hc_ne, _ => absurd (Subsingleton.elim c 0) hc_ne
  | 1, h, I, _, _, _, _, hw_ne, _, c, _, hc => by
    have h0 : ∀ x ∈ I, c 0 * h 0 x ≠ 0 := fun x hx ↦ by
      let e0 : Fin 1 ↪o Fin 1 := OrderEmbedding.ofStrictMono id fun _ _ hab ↦ hab
      have hw0 := hw_ne 1 e0 x hx; rw [wronskian_one] at hw0; exact mul_ne_zero (hc 0) hw0
    have hsum : (fun x ↦ ∑ j : Fin 1, c j * h j x) = fun x ↦ c 0 * h 0 x := by ext x; simp
    rw [hsum, analyticRootCount_eq_zero_of_ne_zero h0]; exact bot_le
  | m + 2, h, I, hIopen, hIne, hIconn, hh, hw_ne, hw_pos, c, _, hc => by
    by_cases hsame : SignType.sign (c 0) = SignType.sign (c 1)
    · let h' : Fin (m + 1) → ℝ → ℝ :=
        Fin.cons (fun x ↦ |c 0| * h 0 x + |c 1| * h 1 x) (fun j ↦ h j.succ.succ)
      have hh' : ∀ j, AnalyticOnNhd ℝ (h' j) I := fun j ↦
        Fin.cases ((analyticOnNhd_const.mul (hh 0)).add (analyticOnNhd_const.mul (hh 1)))
          (fun r ↦ hh r.succ.succ) j
      have hc0_pos : 0 < |c 0| := abs_pos.mpr (hc 0)
      have hc1_pos : 0 < |c 1| := abs_pos.mpr (hc 1)
      have h_lin (ℓ : ℕ) (e : Fin ℓ ↪o Fin (m + 1)) (x : ℝ) (hx : x ∈ I) :
          (∃ e' : Fin ℓ ↪o Fin (m + 2), wronskian (h' ∘ e) x = wronskian (h ∘ e') x) ∨
          (∃ e₀ e₁ : Fin ℓ ↪o Fin (m + 2), wronskian (h' ∘ e) x =
            |c 0| * wronskian (h ∘ e₀) x + |c 1| * wronskian (h ∘ e₁) x) := by
        cases ℓ with
        | zero =>
          exact Or.inl ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun a ↦ Fin.elim0 a, by simp⟩
        | succ ℓ' =>
          by_cases he0 : e 0 = 0
          · right
            have he_ge1 : ∀ r : Fin ℓ', 1 ≤ (e r.succ).1 := fun r ↦ by
              have hlt := e.strictMono (Fin.succ_pos r); rw [he0] at hlt; exact hlt
            let f : Fin ℓ' ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono (fun r ↦ e r.succ)
              (fun a b hab ↦ e.strictMono (Fin.succ_lt_succ_iff.mpr hab))
            let e₀ := consEmb 0 f fun _ ↦ Fin.succ_pos _
            let e₁ := consEmb 1 f fun r ↦ by
              have := he_ge1 r; change (1 : ℕ) < (e r.succ).1 + 1; omega
            refine ⟨e₀, e₁, ?_⟩
            have hcomp_eq : h' ∘ e = Function.update (h ∘ e₀) 0
                (fun t ↦ ∑ i : Fin 2, (![|c 0|, |c 1|] i) * (![h 0, h 1] i t)) := by
              ext r t; refine Fin.cases (by simp [he0, h', Fin.sum_univ_two]) (fun r' ↦ ?_) r
              have hr_pos := he_ge1 r'; have hr_lt := (e r'.succ).isLt
              let q : Fin m := ⟨(e r'.succ).1 - 1, by omega⟩
              have hq : e r'.succ = q.succ :=
                Fin.ext (by change (e r'.succ).1 = (e r'.succ).1 - 1 + 1; omega)
              rw [Function.comp_apply, Function.update_of_ne (Fin.succ_ne_zero r')]
              change h' (e r'.succ) t = h (e r'.succ).succ t; rw [hq]; rfl
            have hcd2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
                ContDiffAt ℝ ((ℓ' + 1 : ℕ) - 1) (![h 0, h 1] i) x := fun i _ ↦ by
              fin_cases i <;> exact (hh _ x hx).contDiffAt
            rw [hcomp_eq, wronskian_update_sum (h ∘ e₀) 0 Finset.univ ![|c 0|, |c 1|]
              ![h 0, h 1] x hcd2, Fin.sum_univ_two]
            have hu0 : Function.update (h ∘ e₀) 0 (![h 0, h 1] 0) = h ∘ e₀ := by
              ext r; refine Fin.cases (by simp [e₀, consEmb_zero]) (fun r' ↦ by simp) r
            have hu1 : Function.update (h ∘ e₀) 0 (![h 0, h 1] 1) = h ∘ e₁ := by
              ext r; refine Fin.cases (by simp [e₁, consEmb_zero])
                (fun r' ↦ by simp [e₀, e₁, consEmb_succ]) r
            rw [hu0, hu1]; rfl
          · left
            have he_pos : ∀ r : Fin (ℓ' + 1), 1 ≤ (e r).1 := fun r ↦
              lt_of_lt_of_le (Nat.pos_of_ne_zero fun hz ↦ he0 (Fin.ext hz))
                (Fin.le_def.mp (e.monotone (Fin.zero_le r)))
            let e' : Fin (ℓ' + 1) ↪o Fin (m + 2) := OrderEmbedding.ofStrictMono
              (fun r ↦ (e r).succ) fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (e.strictMono hab)
            refine ⟨e', ?_⟩; congr 1; ext r t
            have hge := he_pos r; have hr_lt := (e r).isLt
            have hq : e r = (⟨(e r).1 - 1, by omega⟩ : Fin m).succ :=
              Fin.ext (by change (e r).1 = (e r).1 - 1 + 1; omega)
            change h' (e r) t = h (e r).succ t; rw [hq]; rfl
      have hw'_pos : ∀ (ℓ : ℕ) (e₁ e₂ : Fin ℓ ↪o Fin (m + 1)), ∀ x ∈ I,
          0 < wronskian (h' ∘ e₁) x * wronskian (h' ∘ e₂) x := fun ℓ e₁ e₂ x hx ↦ by
        rcases h_lin ℓ e₁ x hx with ⟨e₁', he₁'⟩ | ⟨e₁₀, e₁₁, he₁'⟩ <;>
          rcases h_lin ℓ e₂ x hx with ⟨e₂', he₂'⟩ | ⟨e₂₀, e₂₁, he₂'⟩
        · rw [he₁', he₂']; exact hw_pos ℓ e₁' e₂' x hx
        · rw [he₁', he₂', mul_add, mul_left_comm _ |c 0|, mul_left_comm _ |c 1|]
          exact add_pos (mul_pos hc0_pos (hw_pos ℓ e₁' e₂₀ x hx))
            (mul_pos hc1_pos (hw_pos ℓ e₁' e₂₁ x hx))
        · rw [he₁', he₂', add_mul, mul_assoc, mul_assoc]
          exact add_pos (mul_pos hc0_pos (hw_pos ℓ e₁₀ e₂' x hx))
            (mul_pos hc1_pos (hw_pos ℓ e₁₁ e₂' x hx))
        · rw [he₁', he₂', show (|c 0| * wronskian (h ∘ e₁₀) x + |c 1| * wronskian (h ∘ e₁₁) x) *
              (|c 0| * wronskian (h ∘ e₂₀) x + |c 1| * wronskian (h ∘ e₂₁) x) =
              (|c 0| * |c 0|) * (wronskian (h ∘ e₁₀) x * wronskian (h ∘ e₂₀) x) +
                (|c 0| * |c 1|) * (wronskian (h ∘ e₁₀) x * wronskian (h ∘ e₂₁) x) +
                (|c 1| * |c 0|) * (wronskian (h ∘ e₁₁) x * wronskian (h ∘ e₂₀) x) +
                (|c 1| * |c 1|) * (wronskian (h ∘ e₁₁) x * wronskian (h ∘ e₂₁) x) by ring]
          exact add_pos (add_pos (add_pos
            (mul_pos (mul_pos hc0_pos hc0_pos) (hw_pos ℓ e₁₀ e₂₀ x hx))
            (mul_pos (mul_pos hc0_pos hc1_pos) (hw_pos ℓ e₁₀ e₂₁ x hx)))
            (mul_pos (mul_pos hc1_pos hc0_pos) (hw_pos ℓ e₁₁ e₂₀ x hx)))
            (mul_pos (mul_pos hc1_pos hc1_pos) (hw_pos ℓ e₁₁ e₂₁ x hx))
      have hw'_ne : ∀ (ℓ : ℕ) (e : Fin ℓ ↪o Fin (m + 1)), ∀ x ∈ I,
          wronskian (h' ∘ e) x ≠ 0 := fun ℓ e x hx h0 ↦ by
        have hp := hw'_pos ℓ e e x hx; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
      let sgn0 : ℝ := if 0 < c 0 then 1 else -1
      have hsgn0_ne : sgn0 ≠ 0 := by dsimp only [sgn0]; split_ifs <;> norm_num
      have hsgn0_sign : SignType.sign sgn0 = SignType.sign (c 0) := by
        dsimp only [sgn0]; rcases lt_trichotomy (c 0) 0 with hcn | hcz | hcp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hcn)),
            sign_eq_neg_one_iff.mpr (by norm_num), sign_eq_neg_one_iff.mpr hcn]
        · exact absurd hcz (hc 0)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcp h),
            sign_eq_one_iff.mpr (by norm_num), sign_eq_one_iff.mpr hcp]
      have hsgn0_0 : sgn0 * |c 0| = c 0 := by
        dsimp only [sgn0]; rcases lt_trichotomy (c 0) 0 with h0n | h0z | h0p
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt h0n)), abs_of_neg h0n]; ring
        · exact absurd h0z (hc 0)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0p h), abs_of_pos h0p, one_mul]
      have hsgn0_1 : sgn0 * |c 1| = c 1 := by
        dsimp only [sgn0]; rcases lt_trichotomy (c 0) 0 with h0n | h0z | h0p
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt h0n)), abs_of_neg
            (sign_eq_neg_one_iff.mp (by rw [← hsame, sign_eq_neg_one_iff.mpr h0n]))]; ring
        · exact absurd h0z (hc 0)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0p h), abs_of_pos
            (sign_eq_one_iff.mp (by rw [← hsame, sign_eq_one_iff.mpr h0p])), one_mul]
      let c' : Fin (m + 1) → ℝ := Fin.cons sgn0 (fun j ↦ c j.succ.succ)
      have hc' : ∀ j, c' j ≠ 0 := fun j ↦ Fin.cases hsgn0_ne (fun r ↦ hc r.succ.succ) j
      have ih := polya_szego_backward_all_nonzero h' I hIopen hIne hIconn hh' hw'_ne hw'_pos
        c' (fun h0 ↦ hc' 0 (congrFun h0 0)) hc'
      have hfun_eq : (fun x ↦ ∑ j : Fin (m + 2), c j * h j x) =
          fun x ↦ ∑ j : Fin (m + 1), c' j * h' j x := by
        ext x; rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [c', h', Fin.cons_zero, Fin.cons_succ]
        rw [show c (Fin.succ 0) * h (Fin.succ 0) x = c 1 * h 1 x from rfl,
          show sgn0 * (|c 0| * h 0 x + |c 1| * h 1 x) = c 0 * h 0 x + c 1 * h 1 x by
            calc sgn0 * (|c 0| * h 0 x + |c 1| * h 1 x)
                = (sgn0 * |c 0|) * h 0 x + (sgn0 * |c 1|) * h 1 x := by ring
              _ = c 0 * h 0 x + c 1 * h 1 x := by rw [hsgn0_0, hsgn0_1]]
        exact (add_assoc _ _ _).symm
      have hvar_eq : (List.ofFn c).signVariations = (List.ofFn c').signVariations := by
        rw [List.ofFn_succ]
        have hc1 : List.ofFn (fun i : Fin (m + 1) ↦ c i.succ) =
            c 1 :: List.ofFn (fun i : Fin m ↦ c i.succ.succ) := by simp only [List.ofFn_succ]; rfl
        rw [hc1, List.ofFn_succ]
        exact signVariations_cons_same_sign _ (hc 0) (hc 1) hsame hsgn0_sign
      rwa [hfun_eq, hvar_eq]
    · have hh0_ne : ∀ x ∈ I, h 0 x ≠ 0 := fun x hx ↦ by
        have hw0 := hw_ne 1 (OrderEmbedding.ofStrictMono (fun _ ↦ 0)
          fun _ _ hab ↦ absurd hab (by simp)) x hx
        rw [wronskian_one] at hw0; exact hw0
      let k : Fin (m + 1) → ℝ → ℝ := fun j ↦ deriv (fun t ↦ h j.succ t / h 0 t)
      have hk_an : ∀ j, AnalyticOnNhd ℝ (k j) I := fun j x hx ↦
        ((hh j.succ x hx).div (hh 0 x hx) (hh0_ne x hx)).deriv
      have hk_wronskian (ℓ : ℕ) (e : Fin ℓ ↪o Fin (m + 1)) (x : ℝ) (hx : x ∈ I) :
          wronskian (k ∘ e) x =
            wronskian (h ∘ consEmb 0 e fun _ ↦ Fin.succ_pos _) x / h 0 x ^ (ℓ + 1) := by
        let e' := consEmb 0 e fun _ ↦ Fin.succ_pos _
        have hk_eq : k ∘ e = fun r ↦ deriv (fun t ↦ h (e r).succ t / h 0 t) := rfl
        rw [hk_eq, (wronskian_cons_one (fun r t ↦ h (e r).succ t / h 0 t) x).symm]
        have hfam_nhds :
            ∀ r : Fin (ℓ + 1),
              Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (fun r t ↦ h (e r).succ t / h 0 t) r
                =ᶠ[𝓝 x] fun t ↦ (h 0 t)⁻¹ * (h ∘ e') r t := fun r ↦ by
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · filter_upwards [hIopen.mem_nhds hx] with t ht
            simp [e', consEmb_zero, inv_mul_cancel₀ (hh0_ne t ht)]
          · exact Eventually.of_forall fun t ↦ by simp [e', consEmb_succ, div_eq_inv_mul]
        rw [wronskian_congr_nhds hfam_nhds,
          wronskian_smul_fun (fun t ↦ (h 0 t)⁻¹) (h ∘ e') x
            ((hh 0 x hx).inv (hh0_ne x hx)).contDiffAt fun r ↦ (hh (e' r) x hx).contDiffAt,
          inv_pow, inv_mul_eq_div]
      have hwk_pos : ∀ (ℓ : ℕ) (e₁ e₂ : Fin ℓ ↪o Fin (m + 1)), ∀ x ∈ I,
          0 < wronskian (k ∘ e₁) x * wronskian (k ∘ e₂) x := fun ℓ e₁ e₂ x hx ↦ by
        rw [hk_wronskian ℓ e₁ x hx, hk_wronskian ℓ e₂ x hx, div_mul_div_comm]
        exact div_pos (hw_pos (ℓ + 1) _ _ x hx)
          (by rw [← sq]; exact sq_pos_of_ne_zero (pow_ne_zero _ (hh0_ne x hx)))
      have hwk_ne : ∀ (ℓ : ℕ) (e : Fin ℓ ↪o Fin (m + 1)), ∀ x ∈ I,
          wronskian (k ∘ e) x ≠ 0 := fun ℓ e x hx h0 ↦ by
        have hp := hwk_pos ℓ e e x hx; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
      let c' : Fin (m + 1) → ℝ := c ∘ Fin.succ
      have hc' : ∀ j, c' j ≠ 0 := fun j ↦ hc j.succ
      have ih := polya_szego_backward_all_nonzero k I hIopen hIne hIconn hk_an hwk_ne hwk_pos
        c' (fun h0 ↦ hc' 0 (congrFun h0 0)) hc'
      let g : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 2), c j * h j x
      let g_div : ℝ → ℝ := fun x ↦ g x / h 0 x
      have hg_an : AnalyticOnNhd ℝ g I :=
        Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul (hh j)
      have hderiv_eq : Set.EqOn (deriv g_div) (fun x ↦ ∑ j : Fin (m + 1), c' j * k j x) I := by
        intro x hx
        have hg_div_eq :
            g_div =ᶠ[𝓝 x] fun t ↦ c 0 + ∑ j : Fin (m + 1), c' j * (h j.succ t / h 0 t) := by
          filter_upwards [hIopen.mem_nhds hx] with t ht
          simp only [g_div, g, c', Function.comp_apply, div_eq_inv_mul]
          conv_lhs => rw [Fin.sum_univ_succ]
          rw [mul_add, mul_left_comm (h 0 t)⁻¹ (c 0) (h 0 t), inv_mul_cancel₀ (hh0_ne t ht),
            mul_one, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hg_div_eq.deriv_eq]
        have hd_term : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
            HasDerivAt (fun t ↦ c' j * (h j.succ t / h 0 t)) (c' j * k j x) x := fun j _ ↦
          ((hh j.succ x hx).div (hh 0 x hx) (hh0_ne x hx)).differentiableAt.hasDerivAt.const_mul
            (c' j)
        have hsum_d : HasDerivAt (fun t ↦ c 0 + ∑ j : Fin (m + 1), c' j * (h j.succ t / h 0 t))
            (∑ j : Fin (m + 1), c' j * k j x) x := by
          have hadd := (hasDerivAt_const x (c 0)).add (HasDerivAt.sum hd_term)
          rw [show ((fun _ ↦ c 0) + ∑ j : Fin (m + 1), fun t ↦ c' j * (h j.succ t / h 0 t)) =
              fun t ↦ c 0 + ∑ j : Fin (m + 1), c' j * (h j.succ t / h 0 t) by ext t; simp,
            zero_add] at hadd
          exact hadd
        exact hsum_d.deriv
      have hrc_deriv : analyticRootCount (deriv g_div) I =
          analyticRootCount (fun x ↦ ∑ j : Fin (m + 1), c' j * k j x) I := by
        refine analyticRootCount_congr_of_order_eq ?_ fun x hx ↦ analyticOrderAt_congr ?_
        · ext x; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨hx, h'⟩
          · exact ⟨hx, by have hdx := hderiv_eq hx; dsimp only at hdx; rw [← hdx]; exact h'⟩
          · exact ⟨hx, by have hdx := hderiv_eq hx; dsimp only at hdx; rw [hdx]; exact h'⟩
        · filter_upwards [hIopen.mem_nhds hx] with t ht; exact hderiv_eq ht
      have hrolle_bound : analyticRootCount g I ≤ ((List.ofFn c').signVariations : ℕ∞) + 1 :=
        calc analyticRootCount g I
            = analyticRootCount g_div I :=
              (analyticRootCount_div_eq hIopen hg_an (hh 0) hh0_ne).symm
          _ ≤ analyticRootCount (deriv g_div) I + 1 :=
              analyticRootCount_le_deriv_add_one hIopen hIconn
                (fun x hx ↦ (hg_an x hx).div (hh 0 x hx) (hh0_ne x hx))
          _ = analyticRootCount (fun x ↦ ∑ j : Fin (m + 1), c' j * k j x) I + 1 := by
              rw [hrc_deriv]
          _ ≤ ((List.ofFn c').signVariations : ℕ∞) + 1 := add_le_add ih le_rfl
      have hvar_succ : (List.ofFn c).signVariations = (List.ofFn c').signVariations + 1 := by
        rw [List.ofFn_succ]
        have hc1 : List.ofFn (fun i : Fin (m + 1) ↦ c i.succ) =
            c 1 :: List.ofFn (fun i : Fin m ↦ c i.succ.succ) := by simp only [List.ofFn_succ]; rfl
        rw [hc1, List.signVariations_cons_cons_of_ne_zero _ (hc 0) (hc 1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsame), ← hc1]; rfl
      simpa only [hvar_succ, Nat.cast_add, Nat.cast_one] using hrolle_bound

private lemma rootCount_ge_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIne : I.Nonempty) (hIconn : IsPreconnected I)
    (hg_an : AnalyticOnNhd ℝ g I) {x : ℝ} (hx : x ∈ I) {n : ℕ}
    (hderiv0 : ∀ i : ℕ, i < n + 1 → iteratedDeriv i g x = 0) :
    ((n + 1 : ℕ) : ℕ∞) ≤ analyticRootCount g I := by
  have hord_ge := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg_an x hx)).mpr hderiv0
  by_cases htop : analyticOrderAt g x = ⊤
  · rw [analyticRootCount_eq_top_of_eqOn_zero hIopen hIne
      (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hIconn hx
        (analyticOrderAt_eq_top.mp htop))]
    exact le_top
  · have hg0 : g x = 0 := by simpa using hderiv0 0 (Nat.zero_lt_succ n)
    have hsum := sum_le_analyticRootCount
      (show (↑({x} : Finset ℝ) : Set ℝ) ⊆ {t ∈ I | g t = 0} by simp [hx, hg0])
    simp only [Finset.sum_singleton, Nat.cast_analyticOrderNatAt htop] at hsum
    exact hord_ge.trans hsum

private noncomputable def extendByZero {k s : ℕ} (e : Fin k ↪o Fin s) (d : Fin k → ℝ) :
    Fin s → ℝ :=
  fun j ↦ if hj : j ∈ Set.range e then d (Classical.choose hj) else 0

private lemma extendByZero_apply {k s : ℕ} (e : Fin k ↪o Fin s) (d : Fin k → ℝ) (r : Fin k) :
    extendByZero e d (e r) = d r := by
  dsimp only [extendByZero]; split_ifs with h
  · exact congrArg d (e.injective (Classical.choose_spec h))
  · exact absurd ⟨r, rfl⟩ h

private lemma extendByZero_eq_zero_of_notMem {k s : ℕ} (e : Fin k ↪o Fin s) (d : Fin k → ℝ)
    {j : Fin s} (hj : j ∉ Set.range e) : extendByZero e d j = 0 := by simp [extendByZero, hj]

private lemma sum_extendByZero_mul {k s : ℕ} (e : Fin k ↪o Fin s) (d : Fin k → ℝ)
    (h : Fin s → ℝ → ℝ) (t : ℝ) :
    ∑ j : Fin s, extendByZero e d j * h j t = ∑ r : Fin k, d r * h (e r) t := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [extendByZero_apply]
  · intro j _ hj
    have hj_range : j ∉ Set.range e := fun ⟨r, hr⟩ ↦
      hj (hr ▸ Finset.mem_image_of_mem e (Finset.mem_univ r))
    simp [extendByZero_eq_zero_of_notMem e d hj_range]

/-- **Pólya–Szegő theorem** (Pólya–Szegő, *Problems and Theorems in Analysis II*, Part V,
Nos. 87 and 90): on a nonempty open connected subset `I ⊆ ℝ`, a finite family
`h : Fin s → ℝ → ℝ` of real-analytic functions satisfies Descartes' rule of signs on `I` if and
only if all principal-order Wronskians `wronskian (h ∘ e)` are nowhere vanishing on `I` and,
for each order `ℓ`, have the same strict sign everywhere on `I`. -/
theorem polya_szego_descartes_iff {s : ℕ} (h : Fin s → ℝ → ℝ) {I : Set ℝ}
    (hIopen : IsOpen I) (hIne : I.Nonempty) (hIconn : IsPreconnected I)
    (hh : ∀ j, AnalyticOnNhd ℝ (h j) I) :
    SatisfiesDescartesRule h I ↔
      (∀ (ℓ : ℕ) (e : Fin ℓ ↪o Fin s), ∀ x ∈ I, wronskian (h ∘ e) x ≠ 0) ∧
      (∀ (ℓ : ℕ) (e₁ e₂ : Fin ℓ ↪o Fin s), ∀ x ∈ I,
        0 < wronskian (h ∘ e₁) x * wronskian (h ∘ e₂) x) := by
  have hmem_emb (T : Finset (Fin s)) {k : ℕ} (hk : T.card = k) {y : Fin s} (hy : y ∈ T) :
      ∃ i : Fin k, T.orderEmbOfFin hk i = y := by
    change y ∈ Set.range (T.orderEmbOfFin hk); rw [Finset.range_orderEmbOfFin]; exact hy
  constructor
  · rintro ⟨-, hrule⟩
    have hw_ne : ∀ (ℓ : ℕ) (e : Fin ℓ ↪o Fin s), ∀ x ∈ I, wronskian (h ∘ e) x ≠ 0 := by
      intro ℓ e x hx hw0; cases ℓ with
      | zero => simp at hw0
      | succ m =>
        rw [wronskian_eq_det_wronskianMatrix] at hw0
        obtain ⟨d, hd_ne, hd_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hw0
        let c := extendByZero e d
        have hc_ne : c ≠ 0 := fun hcz ↦ hd_ne (funext fun r ↦ by
          have := congrFun hcz (e r); dsimp only [c] at this
          rwa [Pi.zero_apply, extendByZero_apply] at this)
        let g : ℝ → ℝ := fun t ↦ ∑ j, c j * h j t
        have hderiv0 : ∀ i : ℕ, i < m + 1 → iteratedDeriv i g x = 0 := fun i hi ↦ by
          rw [show g = fun t ↦ ∑ r : Fin (m + 1), d r * h (e r) t from
              funext fun t ↦ sum_extendByZero_mul e d h t,
            iteratedDeriv_fun_sum fun r _ ↦ contDiffAt_const.mul (hh (e r) x hx).contDiffAt]
          have hrow := congrFun hd_mul ⟨i, hi⟩
          simp only [Matrix.mulVec, dotProduct, wronskianMatrix, Matrix.of_apply,
            Pi.zero_apply] at hrow
          calc ∑ r : Fin (m + 1), iteratedDeriv i (fun t ↦ d r * h (e r) t) x
              = ∑ r : Fin (m + 1), iteratedDeriv i (h (e r)) x * d r :=
                Finset.sum_congr rfl fun r _ ↦ by rw [iteratedDeriv_const_mul_field, mul_comm]
            _ = 0 := hrow
        have hrc_ge := rootCount_ge_of_iteratedDeriv_eq_zero hIopen hIne hIconn
          (Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul (hh j)) hx hderiv0
        have hvar_le : (List.ofFn c).signVariations ≤ m := by
          rw [signVariations_ofFn_comp_orderEmb e c fun j hj ↦
            extendByZero_eq_zero_of_notMem e d hj]
          simpa using signVariations_le_length_sub_one (List.ofFn (c ∘ e))
        have hcontra := hrc_ge.trans ((hrule c hc_ne).trans (Nat.cast_le.mpr hvar_le))
        norm_cast at hcontra; omega
    refine ⟨hw_ne, ?_⟩
    have hadj : ∀ (ℓ : ℕ) (e : Fin (ℓ + 1) ↪o Fin s), ∀ x ∈ I, ∀ p q : Fin (ℓ + 1),
        0 < wronskian ((h ∘ e) ∘ p.succAbove) x * wronskian ((h ∘ e) ∘ q.succAbove) x := by
      intro ℓ e x hx; let f := h ∘ e
      have hf_ne : ∀ p : Fin (ℓ + 1), wronskian (f ∘ p.succAbove) x ≠ 0 := fun p ↦
        hw_ne ℓ ((Fin.succAboveOrderEmb p).trans e) x hx
      have hstep : ∀ j : Fin ℓ,
          0 < wronskian (f ∘ j.castSucc.succAbove) x * wronskian (f ∘ j.succ.succAbove) x := by
        cases ℓ with
        | zero => intro j; exact Fin.elim0 j
        | succ m =>
          let d : Fin (m + 2) → ℝ := fun j ↦ (-1 : ℝ) ^ j.1 * wronskian (f ∘ j.succAbove) x
          have hd_ne : ∀ j, d j ≠ 0 := fun j ↦
            mul_ne_zero (pow_ne_zero _ (by norm_num)) (hf_ne j)
          let c := extendByZero e d
          have hc_ne : c ≠ 0 := fun hcz ↦ hd_ne 0 (by
            have := congrFun hcz (e 0); dsimp only [c] at this
            rwa [Pi.zero_apply, extendByZero_apply] at this)
          let g : ℝ → ℝ := fun t ↦ ∑ j, c j * h j t
          have hderiv0 : ∀ i : ℕ, i < m + 1 → iteratedDeriv i g x = 0 := fun i hi ↦ by
            rw [show g = fun t ↦ ∑ r : Fin (m + 2), d r * h (e r) t from
                funext fun t ↦ sum_extendByZero_mul e d h t,
              iteratedDeriv_fun_sum fun r _ ↦ contDiffAt_const.mul (hh (e r) x hx).contDiffAt]
            let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
              Matrix.of fun r col : Fin (m + 2) ↦
                Fin.cases (iteratedDeriv i (f col) x) (fun r' ↦ iteratedDeriv r'.1 (f col) x) r
            have hB_det : B.det = 0 := Matrix.det_zero_of_row_eq (i := (0 : Fin (m + 2)))
              (j := (⟨i, hi⟩ : Fin (m + 1)).succ) (Fin.succ_ne_zero _).symm
              (funext fun col ↦ by simp [B])
            rw [Matrix.det_succ_row_zero] at hB_det
            have hterm : ∀ r : Fin (m + 2),
                (-1 : ℝ) ^ r.1 * B 0 r * (B.submatrix Fin.succ r.succAbove).det =
                  iteratedDeriv i (fun t ↦ d r * f r t) x := fun r ↦ by
              have hsub : (B.submatrix Fin.succ r.succAbove).det =
                  wronskian (f ∘ r.succAbove) x := by
                rw [wronskian_eq_det_wronskianMatrix]; rfl
              rw [hsub, iteratedDeriv_const_mul_field]
              simp only [B, Matrix.of_apply, Fin.cases_zero, d]; ring
            calc ∑ r : Fin (m + 2), iteratedDeriv i (fun t ↦ d r * f r t) x
                = ∑ r : Fin (m + 2), (-1 : ℝ) ^ r.1 * B 0 r *
                    (B.submatrix Fin.succ r.succAbove).det :=
                  Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
              _ = 0 := hB_det
          have hrc_ge := rootCount_ge_of_iteratedDeriv_eq_zero hIopen hIne hIconn
            (Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul (hh j)) hx hderiv0
          have hvar_ge : m + 1 ≤ (List.ofFn d).signVariations := by
            have hcomp_d : c ∘ e = d := funext fun r ↦ extendByZero_apply e d r
            rw [← hcomp_d, ← signVariations_ofFn_comp_orderEmb e c fun j hj ↦
              extendByZero_eq_zero_of_notMem e d hj]
            exact Nat.cast_le.mp (hrc_ge.trans (hrule c hc_ne))
          have halt := signVariations_eq_length_sub_one_imp_alternating d hd_ne hvar_ge
          intro j; have hj := halt j
          have hpow : (-1 : ℝ) ^ (j.castSucc : Fin (m + 2)).1 * (-1 : ℝ) ^ j.succ.1 = -1 := by
            simp only [Fin.val_castSucc, Fin.val_succ, ← pow_add]
            rw [show j.1 + (j.1 + 1) = 2 * j.1 + 1 by omega,
              pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          have hmul_eq : d j.castSucc * d j.succ =
              -(wronskian (f ∘ j.castSucc.succAbove) x *
                wronskian (f ∘ j.succ.succAbove) x) := by
            dsimp only [d]
            calc ((-1 : ℝ) ^ (j.castSucc : Fin (m + 2)).1 *
                    wronskian (f ∘ j.castSucc.succAbove) x) *
                  ((-1 : ℝ) ^ j.succ.1 * wronskian (f ∘ j.succ.succAbove) x)
                = ((-1 : ℝ) ^ (j.castSucc : Fin (m + 2)).1 * (-1 : ℝ) ^ j.succ.1) *
                    (wronskian (f ∘ j.castSucc.succAbove) x *
                      wronskian (f ∘ j.succ.succAbove) x) := by ring
              _ = -(wronskian (f ∘ j.castSucc.succAbove) x *
                    wronskian (f ∘ j.succ.succAbove) x) := by rw [hpow, neg_one_mul]
          linarith
      have hfrom0 : ∀ p : Fin (ℓ + 1),
          0 < wronskian (f ∘ (0 : Fin (ℓ + 1)).succAbove) x * wronskian (f ∘ p.succAbove) x := by
        intro p; induction p using Fin.induction with
        | zero => exact mul_self_pos.mpr (hf_ne 0)
        | succ j ih =>
          have h2 := hstep j; have hsq : 0 < wronskian (f ∘ j.castSucc.succAbove) x ^ 2 :=
            sq_pos_of_ne_zero (hf_ne j.castSucc); nlinarith
      intro p q; have hp := hfrom0 p; have hq := hfrom0 q
      nlinarith [sq_pos_of_ne_zero (hf_ne 0)]
    intro ℓ e₁ e₂ x hx
    suffices hmain : ∀ (k : ℕ) (e₁ e₂ : Fin ℓ ↪o Fin s),
        (Finset.univ.image e₁ \ Finset.univ.image e₂).card = k →
        0 < wronskian (h ∘ e₁) x * wronskian (h ∘ e₂) x from hmain _ e₁ e₂ rfl
    intro k; induction k with
    | zero =>
      intro e₁ e₂ hk
      have hsub : Finset.univ.image e₁ ⊆ Finset.univ.image e₂ := by
        rwa [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
      have hcard1 : (Finset.univ.image e₁).card = ℓ := by
        rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_fin]
      have hcard2 : (Finset.univ.image e₂).card = ℓ := by
        rw [Finset.card_image_of_injective _ e₂.injective, Finset.card_fin]
      have he_eq : e₁ = e₂ := orderEmb_eq_of_range_eq (by
        ext y; simpa using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub (by omega)) y)
      subst he_eq; exact mul_self_pos.mpr (hw_ne ℓ e₁ x hx)
    | succ k ih =>
      intro e₁ e₂ hk
      obtain ⟨a, ha⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.image e₁ \ Finset.univ.image e₂).card)
      have ha1 : a ∈ Finset.univ.image e₁ := (Finset.mem_sdiff.mp ha).1
      have ha2 : a ∉ Finset.univ.image e₂ := (Finset.mem_sdiff.mp ha).2
      have hcard1 : (Finset.univ.image e₁).card = ℓ := by
        rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_fin]
      have hcard2 : (Finset.univ.image e₂).card = ℓ := by
        rw [Finset.card_image_of_injective _ e₂.injective, Finset.card_fin]
      have hne_diff2 : (Finset.univ.image e₂ \ Finset.univ.image e₁).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        rw [← Finset.eq_of_subset_of_card_le hemp (by omega)] at ha1; exact ha2 ha1
      obtain ⟨b, hb⟩ := hne_diff2
      have hb2 : b ∈ Finset.univ.image e₂ := (Finset.mem_sdiff.mp hb).1
      have hb1 : b ∉ Finset.univ.image e₁ := (Finset.mem_sdiff.mp hb).2
      let U : Finset (Fin s) := insert b (Finset.univ.image e₁)
      have hU_card : U.card = ℓ + 1 := by rw [Finset.card_insert_of_notMem hb1, hcard1]
      let eU : Fin (ℓ + 1) ↪o Fin s := U.orderEmbOfFin hU_card
      obtain ⟨p, hp⟩ := hmem_emb U hU_card (Finset.mem_insert_self b _)
      obtain ⟨q, hq⟩ := hmem_emb U hU_card (Finset.mem_insert_of_mem ha1)
      let e₁' : Fin ℓ ↪o Fin s := (Fin.succAboveOrderEmb p).trans eU
      let e₃ : Fin ℓ ↪o Fin s := (Fin.succAboveOrderEmb q).trans eU
      have he₁'_eq : e₁' = e₁ := by
        apply orderEmb_eq_of_range_eq; ext y
        simp only [Set.mem_range, e₁', RelEmbedding.coe_trans, Function.comp_apply,
          Fin.coe_succAboveOrderEmb]
        constructor
        · rintro ⟨r, rfl⟩
          have hyU := Finset.orderEmbOfFin_mem U hU_card (p.succAbove r)
          simpa using (Finset.mem_insert.mp hyU).resolve_left
            (hp ▸ eU.injective.ne (Fin.succAbove_ne p r))
        · rintro ⟨r₁, rfl⟩
          obtain ⟨t, ht⟩ := hmem_emb U hU_card
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e₁ (Finset.mem_univ r₁)))
          have htp : t ≠ p := fun h ↦ by
            subst h; rw [hp] at ht
            exact hb1 (ht ▸ Finset.mem_image_of_mem e₁ (Finset.mem_univ r₁))
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq htp; exact ⟨r, ht⟩
      have he₃_img : Finset.univ.image e₃ = insert b (Finset.univ.image e₁ \ {a}) := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_sdiff, Finset.mem_singleton, e₃, RelEmbedding.coe_trans, Function.comp_apply,
          Fin.coe_succAboveOrderEmb]
        constructor
        · rintro ⟨r, rfl⟩
          rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem U hU_card (q.succAbove r))
            with h | h
          · exact Or.inl h
          · exact Or.inr ⟨by simpa using h, hq ▸ eU.injective.ne (Fin.succAbove_ne q r)⟩
        · rintro (rfl | ⟨hy1, hy_ne⟩)
          · have hqp : p ≠ q := fun h ↦ by subst h; rw [hp] at hq; exact hb1 (hq ▸ ha1)
            obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqp; exact ⟨r, by rw [hr, hp]⟩
          · obtain ⟨t, ht⟩ := hmem_emb U hU_card
              (Finset.mem_insert_of_mem (by simpa using hy1 : y ∈ Finset.univ.image e₁))
            have htq : t ≠ q := fun h ↦ by subst h; rw [hq] at ht; exact hy_ne ht.symm
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq htq; exact ⟨r, ht⟩
      have hk3 : (Finset.univ.image e₃ \ Finset.univ.image e₂).card = k := by
        rw [he₃_img, show insert b (Finset.univ.image e₁ \ {a}) \ Finset.univ.image e₂ =
            (Finset.univ.image e₁ \ Finset.univ.image e₂).erase a by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase]
          by_cases hyb : y = b
          · subst hyb; exact ⟨fun ⟨_, hy2⟩ ↦ absurd hb2 hy2, fun ⟨_, _, hy2⟩ ↦ absurd hb2 hy2⟩
          · tauto, Finset.card_erase_of_mem ha, hk, Nat.add_sub_cancel]
      have h13 : 0 < wronskian (h ∘ e₁) x * wronskian (h ∘ e₃) x := by
        have hadj_eU := hadj ℓ eU x hx p q
        rwa [show (h ∘ eU) ∘ p.succAbove = h ∘ e₁ by rw [← he₁'_eq]; rfl] at hadj_eU
      have h32 := ih e₃ e₂ hk3; nlinarith [sq_pos_of_ne_zero (hw_ne ℓ e₃ x hx)]
  · rintro ⟨hw_ne, hw_pos⟩; refine ⟨hh, fun c hc ↦ ?_⟩
    let S : Finset (Fin s) := Finset.univ.filter fun j ↦ c j ≠ 0
    let e : Fin S.card ↪o Fin s := S.orderEmbOfFin rfl
    have he_mem (r : Fin S.card) : e r ∈ S := Finset.orderEmbOfFin_mem S rfl r
    have hce_ne (r : Fin S.card) : c (e r) ≠ 0 := (Finset.mem_filter.mp (he_mem r)).2
    have hc_supp : ∀ j, j ∉ Set.range e → c j = 0 := fun j hj ↦ by
      by_contra hcj
      obtain ⟨r, hr⟩ := hmem_emb S rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      exact hj ⟨r, hr⟩
    have hfun_eq : (fun x ↦ ∑ j : Fin s, c j * h j x) =
        fun x ↦ ∑ r : Fin S.card, (c ∘ e) r * (h ∘ e) r x := by
      ext x; rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact (Finset.sum_bij (fun (r : Fin S.card) _ ↦ e r) (fun r _ ↦ he_mem r)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun j hj ↦ let ⟨r, hr⟩ := hmem_emb S rfl hj; ⟨r, Finset.mem_univ r, hr⟩)
          (fun _ _ ↦ rfl)).symm
      · intro j _ hjS; simp [show c j = 0 by
          by_contra hne0; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)]
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hc; ext j
      by_contra hcj; have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      rw [hemp] at hjS; exact Finset.notMem_empty j hjS
    have hback := polya_szego_backward_all_nonzero (h ∘ e) I hIopen hIne hIconn
      (fun r ↦ hh (e r)) (fun ℓ e' x hx ↦ hw_ne ℓ (e'.trans e) x hx)
      (fun ℓ e₁ e₂ x hx ↦ hw_pos ℓ (e₁.trans e) (e₂.trans e) x hx) (c ∘ e)
      (fun h0 ↦ hce_ne ⟨0, hSne.card_pos⟩ (congrFun h0 ⟨0, hSne.card_pos⟩)) hce_ne
    rwa [hfun_eq, signVariations_ofFn_comp_orderEmb e c hc_supp]

end Analytic
