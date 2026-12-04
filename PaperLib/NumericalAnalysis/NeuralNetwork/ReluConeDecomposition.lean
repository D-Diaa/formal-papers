module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.LinearProgramming.ExactRegularization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Geometry.HyperplaneArrangement.Face
import PaperLib.Geometry.HyperplaneArrangement.Regions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polyhedral Cone Decomposition and Region Bounds for Bias-Free ReLU Networks

This module establishes the hyperplane-arrangement polyhedral cone decomposition for bias-free
feedforward ReLU neural networks (`NeuralNetwork.ANNChain` with activation `NeuralNetwork.relu`):

1. **Bias-free networks (`NeuralNetwork.ANNChain.IsBiasFree`)**: predicate asserting that every
   affine layer has zero bias vector, together with `isBiasFree_def`, `isBiasFree_single`,
   `isBiasFree_cons`, `isBiasFree_cast`, and positive homogeneity `realize_smul_of_isBiasFree`.
2. **Polyhedral piecewise linearity (`NeuralNetwork.IsPiecewiseLinearOn`,
   `NeuralNetwork.IsEuclidPiecewiseLinearOn`)**: coverings by finitely many
   `LinearProgramming.polyhedralCone` pieces on which a map agrees with linear maps, with
   monotone set restriction and an exact equivalence `isEuclidPiecewiseLinearOn_iff` between
   coordinate space `Fin k → ℝ` and `EuclideanSpace ℝ (Fin k)`.
3. **Combinatorial binomial bound (`NeuralNetwork.sum_choose_le_exp_div_pow`)**: elementary
   inequality `∑ j ≤ k, choose m j ≤ (e * m / k)^k` for `1 ≤ k ≤ m`.
4. **Single-layer hyperplane arrangement decomposition
   (`NeuralNetwork.exists_polyhedralCone_decomp_relu_linear`)**: using Buck's region bound
   (`HyperplaneArrangement.card_faceOfDim_top_le`), any linear map `B : ℝ^k → ℝ^m` followed by
   coordinatewise `relu` partitions `ℝ^k` into `1 ≤ N ≤ ∑ j ≤ k, choose m j` polyhedral cones
   on each of which `x ↦ multidimAct relu (B x)` is linear.
5. **Inductive multi-layer decomposition and logarithmic region bounds**:
   - `NeuralNetwork.exists_polyhedralCone_decomp_of_isBiasFree`: front-peeled induction on
     `ANNChain` showing that every bias-free ReLU chain `c : ANNChain k n` partitions `ℝ^k` into
     `1 ≤ N ≤ ∏_{ℓ=1}^{L-1} ∑_{j=0}^k binom(d_ℓ, j)` polyhedral cones on each of which
     `c.realize relu` is linear.
   - `NeuralNetwork.relu_annChain_piecewiseLinear_log_bound` and
     `NeuralNetwork.relu_annChain_euclidPiecewiseLinear_log_bound`: whenever `2 ≤ c.length` and
     `k ≤ c.dimAt ℓ` for all hidden layers `1 ≤ ℓ ≤ c.length - 1`, `c.realize relu` is
     `(N, k)`-piecewise linear with `log N ≤ k (L - 1) log (2 e kbar / k)`, where `kbar` is the
     geometric mean hidden width.
6. **Concrete witnesses**: `NeuralNetwork.exists_nontrivial_biasFree_reluChain` and
   `NeuralNetwork.exists_not_isBiasFree_chain`.

## Main declarations

- `NeuralNetwork.ANNChain.IsBiasFree`, `NeuralNetwork.ANNChain.isBiasFree_def`,
  `NeuralNetwork.ANNChain.isBiasFree_single`, `NeuralNetwork.ANNChain.isBiasFree_cons`,
  `NeuralNetwork.ANNChain.isBiasFree_cast`, `NeuralNetwork.ANNChain.realize_smul_of_isBiasFree`.
- `NeuralNetwork.IsPiecewiseLinearOn`, `NeuralNetwork.isPiecewiseLinearOn_def`,
  `NeuralNetwork.isPiecewiseLinearOn_mono_set`, `NeuralNetwork.IsEuclidPiecewiseLinearOn`,
  `NeuralNetwork.isEuclidPiecewiseLinearOn_def`,
  `NeuralNetwork.isEuclidPiecewiseLinearOn_mono_set`,
  `NeuralNetwork.isEuclidPiecewiseLinearOn_iff`.
- `NeuralNetwork.sum_choose_le_exp_div_pow`,
  `NeuralNetwork.exists_polyhedralCone_decomp_relu_linear`,
  `NeuralNetwork.exists_polyhedralCone_decomp_of_isBiasFree`,
  `NeuralNetwork.relu_annChain_piecewiseLinear_log_bound`,
  `NeuralNetwork.relu_annChain_euclidPiecewiseLinear_log_bound`.
- `NeuralNetwork.exists_nontrivial_biasFree_reluChain`,
  `NeuralNetwork.exists_not_isBiasFree_chain`.
-/

public section

open scoped BigOperators Matrix

namespace NeuralNetwork

/-! ### Bias-Free Network Chains and Positive Homogeneity -/

namespace ANNChain

/-- Predicate asserting that every affine layer in an `ANNChain` has zero bias vector. -/
def IsBiasFree {m n : ℕ} (c : ANNChain m n) : Prop :=
  ∀ j < c.length, (c.layerAt j).bias = 0

lemma isBiasFree_def {m n : ℕ} (c : ANNChain m n) :
    c.IsBiasFree ↔ ∀ j < c.length, (c.layerAt j).bias = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBiasFree_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).IsBiasFree ↔ L.bias = 0 := by
  rw [isBiasFree_def]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h j hj
    simp only [length_single] at hj
    obtain rfl : j = 0 := by omega
    exact h

@[simp, grind =]
theorem isBiasFree_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).IsBiasFree ↔ head.bias = 0 ∧ tail.IsBiasFree := by
  rw [isBiasFree_def, isBiasFree_def]
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun j hj ↦ h (j + 1) (by simp [hj])⟩
  · rintro ⟨hhead, htail⟩ j hj
    cases j with
    | zero => exact hhead
    | succ j' =>
      simp only [length_cons] at hj
      exact htail j' (by omega)

@[simp, grind =]
theorem isBiasFree_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).IsBiasFree ↔ c.IsBiasFree := by
  subst hm; subst hn; rfl

/-- Realization of a bias-free `ANNChain` under `relu` is positively homogeneous: for `0 ≤ a`,
`c.realize relu (a • x) = a • c.realize relu x`. -/
theorem realize_smul_of_isBiasFree {m n : ℕ} (c : ANNChain m n) (hc : c.IsBiasFree)
    {a : ℝ} (ha : 0 ≤ a) (x : Fin m → ℝ) :
    c.realize relu (a • x) = a • c.realize relu x := by
  induction c with
  | single L =>
    have hbias : L.bias = 0 := (isBiasFree_single L).mp hc
    simp only [realize_single, AffineLayer.eval_def, hbias, add_zero, Matrix.mulVec_smul]
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := (isBiasFree_cons head tail).mp hc
    have heval : head.eval (a • x) = a • head.eval x := by
      simp only [AffineLayer.eval_def, hhead, add_zero, Matrix.mulVec_smul]
    have hact : multidimAct relu (head.eval (a • x)) = a • multidimAct relu (head.eval x) := by
      rw [heval]
      ext i
      simp only [multidimAct_apply, Pi.smul_apply, smul_eq_mul]
      exact relu_mul_of_nonneg ha _
    simp only [realize_cons, hact]
    exact ih htail _

end ANNChain

/-! ### Polyhedral Piecewise Linearity Predicates -/

/-- A function `f : (Fin k → ℝ) → (Fin n → ℝ)` is `(N, k)`-piecewise linear on `S` if `S` is
covered by `N` polyhedral cones `Q j = LinearProgramming.polyhedralCone M_j` on each of which
`f` agrees with a linear map `A j`. -/
def IsPiecewiseLinearOn {k n : ℕ} (N : ℕ)
    (f : (Fin k → ℝ) → (Fin n → ℝ)) (S : Set (Fin k → ℝ)) : Prop :=
  ∃ (Q : Fin N → Set (Fin k → ℝ)) (A : Fin N → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin k) ℝ),
      Q j = LinearProgramming.polyhedralCone M) ∧
    S ⊆ ⋃ j, Q j ∧
    ∀ j, ∀ x ∈ S ∩ Q j, f x = A j x

lemma isPiecewiseLinearOn_def {k n : ℕ} (N : ℕ)
    (f : (Fin k → ℝ) → (Fin n → ℝ)) (S : Set (Fin k → ℝ)) :
    IsPiecewiseLinearOn N f S ↔
      ∃ (Q : Fin N → Set (Fin k → ℝ)) (A : Fin N → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin k) ℝ),
          Q j = LinearProgramming.polyhedralCone M) ∧
        S ⊆ ⋃ j, Q j ∧
        ∀ j, ∀ x ∈ S ∩ Q j, f x = A j x :=
  Iff.rfl

/-- Restriction of `(N, k)`-piecewise linearity to any subset `S₁ ⊆ S₂`. -/
theorem isPiecewiseLinearOn_mono_set {k n : ℕ} {N : ℕ}
    {f : (Fin k → ℝ) → (Fin n → ℝ)} {S₁ S₂ : Set (Fin k → ℝ)}
    (hS : S₁ ⊆ S₂) (hf : IsPiecewiseLinearOn N f S₂) :
    IsPiecewiseLinearOn N f S₁ := by
  rcases hf with ⟨Q, A, hcone, hcov, hlin⟩
  exact ⟨Q, A, hcone, hS.trans hcov, fun j x hx ↦ hlin j x ⟨hS hx.1, hx.2⟩⟩

/-- Euclidean `(N, k)`-piecewise linearity on `S : Set (EuclideanSpace ℝ (Fin k))`, using
preimages of `LinearProgramming.polyhedralCone` under `WithLp.linearEquiv 2 ℝ (Fin k → ℝ)` and
linear maps between Euclidean spaces. -/
def IsEuclidPiecewiseLinearOn {k n : ℕ} (N : ℕ)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ (Q : Fin N → Set (EuclideanSpace ℝ (Fin k)))
    (A : Fin N → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
    (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin k) ℝ),
      Q j = (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)) ⁻¹'
        LinearProgramming.polyhedralCone M) ∧
    S ⊆ ⋃ j, Q j ∧
    ∀ j, ∀ x ∈ S ∩ Q j, f x = A j x

lemma isEuclidPiecewiseLinearOn_def {k n : ℕ} (N : ℕ)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin k))) :
    IsEuclidPiecewiseLinearOn N f S ↔
      ∃ (Q : Fin N → Set (EuclideanSpace ℝ (Fin k)))
        (A : Fin N → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
        (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin k) ℝ),
          Q j = (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)) ⁻¹'
            LinearProgramming.polyhedralCone M) ∧
        S ⊆ ⋃ j, Q j ∧
        ∀ j, ∀ x ∈ S ∩ Q j, f x = A j x :=
  Iff.rfl

/-- Restriction of Euclidean `(N, k)`-piecewise linearity to any subset `S₁ ⊆ S₂`. -/
theorem isEuclidPiecewiseLinearOn_mono_set {k n : ℕ} {N : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin k))}
    (hS : S₁ ⊆ S₂) (hf : IsEuclidPiecewiseLinearOn N f S₂) :
    IsEuclidPiecewiseLinearOn N f S₁ := by
  rcases hf with ⟨Q, A, hcone, hcov, hlin⟩
  exact ⟨Q, A, hcone, hS.trans hcov, fun j x hx ↦ hlin j x ⟨hS hx.1, hx.2⟩⟩

/-- Exact equivalence between Euclidean `(N, k)`-piecewise linearity and coordinate-space
`(N, k)`-piecewise linearity via `WithLp.linearEquiv`. -/
theorem isEuclidPiecewiseLinearOn_iff {k n : ℕ} (N : ℕ)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin k))) :
    IsEuclidPiecewiseLinearOn N f S ↔
      IsPiecewiseLinearOn N (fun x ↦ (f (WithLp.toLp 2 x)).ofLp)
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ) '' S) := by
  let ek := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  let en := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  constructor
  · rintro ⟨Q, A, hcone, hcov, hlin⟩
    choose q M hQM using hcone
    refine ⟨fun j ↦ LinearProgramming.polyhedralCone (M j),
      fun j ↦ en.toLinearMap.comp ((A j).comp ek.symm.toLinearMap),
      fun j ↦ ⟨q j, M j, rfl⟩, ?_, ?_⟩
    · rintro y ⟨x, hxS, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxS)
      rw [hQM j] at hj
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · rintro j y ⟨⟨x, hxS, rfl⟩, hyQ⟩
      have hxQ : x ∈ Q j := by rw [hQM j]; exact hyQ
      have hfx : f x = A j x := hlin j x ⟨hxS, hxQ⟩
      change (f (ek.symm (ek x))).ofLp = en (A j (ek.symm (ek x)))
      rw [ek.symm_apply_apply, hfx]
      rfl
  · rintro ⟨Q, A, hcone, hcov, hlin⟩
    refine ⟨fun j ↦ ek ⁻¹' Q j,
      fun j ↦ en.symm.toLinearMap.comp ((A j).comp ek.toLinearMap),
      fun j ↦ ?_, ?_, ?_⟩
    · obtain ⟨q, M, hQM⟩ := hcone j
      exact ⟨q, M, by dsimp only; rw [hQM]⟩
    · intro x hxS
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (Set.mem_image_of_mem ek hxS))
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · rintro j x ⟨hxS, hxQ⟩
      have hfx : (f (WithLp.toLp 2 (ek x))).ofLp = A j (ek x) :=
        hlin j (ek x) ⟨Set.mem_image_of_mem ek hxS, hxQ⟩
      have hfx' : en (f x) = A j (ek x) := by
        simpa [ek, en] using hfx
      have hres := congrArg en.symm hfx'
      simpa [en] using hres

/-! ### Combinatorial Binomial Sum Bound -/

/-- For `1 ≤ k ≤ m`, the binomial sum `∑ j ≤ k, choose m j` is bounded above by
`(exp 1 * m / k) ^ k`. -/
theorem sum_choose_le_exp_div_pow {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hk_pos (Nat.cast_le.mpr hkm)
  set r : ℝ := (k : ℝ) / (m : ℝ)
  have hr_pos : 0 < r := div_pos hk_pos hm_pos
  have hr_le : r ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hkm)
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  have hstep : (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * r ^ k ≤
      (Real.exp 1) ^ k := by
    calc (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * r ^ k
        = ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * r ^ k := by
          rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * r ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr_pos.le hr_le (by omega)) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun j _ _ ↦ by positivity)
      _ = (r + 1) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_comm]
      _ ≤ (Real.exp r) ^ m :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) m
      _ = (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          simp only [r]
          field_simp [hm_pos.ne']
  have hdiv : ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) ≤ (Real.exp 1) ^ k / r ^ k :=
    (le_div_iff₀ hrk_pos).mpr hstep
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  simp only [r]
  field_simp [hk_pos.ne', hm_pos.ne']

/-! ### Single-Layer Hyperplane Arrangement Polyhedral Cone Decomposition -/

private lemma exists_notMem_submodules {ι : Type*} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (s : Finset ι) (H : ι → Submodule ℝ V)
    (hH : ∀ i ∈ s, H i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ by simp at hi⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    by_cases hva : v ∈ H a
    · have ha_ne : H a ≠ ⊤ := hH a (Finset.mem_insert_self a s)
      have hw : ∃ w : V, w ∉ H a := by
        by_contra h
        push Not at h
        exact ha_ne (eq_top_iff.mpr fun x _ ↦ h x)
      obtain ⟨w, hw⟩ := hw
      let bad : ι → ℝ := fun i ↦
        if h : ∃ t : ℝ, v + t • w ∈ H i then h.choose else 0
      let T : Finset ℝ := insert 0 (s.image bad)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset T
      refine ⟨v + t • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have ht_ne : t ≠ 0 := fun h0 ↦ ht (h0 ▸ Finset.mem_insert_self 0 _)
        have hsmul : t • w ∈ H i := by
          have := (H i).sub_mem hmem hva
          simpa using this
        have hw_mem : w ∈ H i := by
          have := (H i).smul_mem t⁻¹ hsmul
          rwa [smul_smul, inv_mul_cancel₀ ht_ne, one_smul] at this
        exact hw hw_mem
      · intro hmem
        have hex : ∃ t' : ℝ, v + t' • w ∈ H i := ⟨t, hmem⟩
        have hbad_mem : v + bad i • w ∈ H i := by
          simpa [bad, hex] using hex.choose_spec
        have hdiff : (t - bad i) • w ∈ H i := by
          have := (H i).sub_mem hmem hbad_mem
          simpa [sub_smul] using this
        have ht_ne : t - bad i ≠ 0 := by
          intro h0
          apply ht
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, his, (sub_eq_zero.mp h0).symm⟩)
        have hw_mem : w ∈ H i := by
          have := (H i).smul_mem (t - bad i)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ ht_ne, one_smul] at this
        have hv_mem : v ∈ H i := by
          have := (H i).sub_mem hmem ((H i).smul_mem t hw_mem)
          simpa using this
        exact hv i his hv_mem
    · exact ⟨v, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hva
        · exact hv i his⟩

private lemma linMap_eq_mulVec_of_fin {k m : ℕ} (B : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x : Fin k → ℝ) :
    (Matrix.of fun i j ↦ B (Pi.single j 1) i) *ᵥ x = B x := by
  ext i
  have hx : x = ∑ j : Fin k, x j • Pi.single j 1 := by
    ext r
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Single-layer hyperplane-arrangement decomposition: for any linear map
`B : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)`, the space `Fin k → ℝ` is covered by `N` polyhedral cones
`LinearProgramming.polyhedralCone (W a)` with `1 ≤ N ≤ ∑ j ∈ Finset.range (k + 1), m.choose j`,
on each of which `x ↦ multidimAct relu (B x)` agrees with a linear map `L a`. -/
theorem exists_polyhedralCone_decomp_relu_linear {k m : ℕ}
    (B : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ (N : ℕ) (W : Fin N → Matrix (Fin m) (Fin k) ℝ)
      (L : Fin N → (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      1 ≤ N ∧
      N ≤ ∑ j ∈ Finset.range (k + 1), m.choose j ∧
      Set.univ ⊆ (⋃ a, LinearProgramming.polyhedralCone (W a)) ∧
      ∀ a, ∀ x ∈ LinearProgramming.polyhedralCone (W a),
        multidimAct relu (B x) = L a x := by
  classical
  let projB : Fin m → ((Fin k → ℝ) →ₗ[ℝ] ℝ) := fun i ↦
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp B
  let ιPos := {i : Fin m // projB i ≠ 0}
  let A : ιPos → ((Fin k → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun i ↦ (projB i.1, 0)
  let M : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ B (Pi.single j 1) i
  have hM : ∀ x : Fin k → ℝ, M *ᵥ x = B x := linMap_eq_mulVec_of_fin B
  have hprojB : ∀ i x, projB i x = B x i := fun _ _ ↦ rfl
  have heval : ∀ i x, HyperplaneArrangement.eval (A i) x = B x i.1 := by
    intro i x
    simp [HyperplaneArrangement.eval_mk, A, hprojB]
  let D : ℕ := Module.finrank ℝ (Fin k → ℝ)
  have hD : D = k := Module.finrank_fin_fun ℝ
  have hsign_ne : ∀ (F : HyperplaneArrangement.FaceOfDim A D) (i : ιPos),
      HyperplaneArrangement.signOfFace A F.1 i ≠ 0 := by
    intro F i h0
    have htop : vectorSpan ℝ F.1.1 = ⊤ :=
      Submodule.eq_top_of_finrank_eq F.2
    have hmem : ∀ v : Fin k → ℝ, v ∈ vectorSpan ℝ
        (HyperplaneArrangement.faceOfSign A (HyperplaneArrangement.signOfFace A F.1)) := by
      intro v
      rw [HyperplaneArrangement.faceOfSign_signOfFace, htop]
      trivial
    have hzero : projB i.1 = 0 := by
      exact LinearMap.ext fun v ↦
        HyperplaneArrangement.map_eq_zero_of_mem_vectorSpan_faceOfSign A
          (HyperplaneArrangement.signOfFace A F.1) h0 (hmem v)
    exact i.2 hzero
  let W_face : HyperplaneArrangement.FaceOfDim A D → Matrix (Fin m) (Fin k) ℝ := fun F ↦
    Matrix.of fun i j ↦
      if hi : projB i ≠ 0 then
        if HyperplaneArrangement.signOfFace A F.1 ⟨i, hi⟩ = 1 then -M i j else M i j
      else 0
  let diag_face : HyperplaneArrangement.FaceOfDim A D → Fin m → ℝ := fun F i ↦
    if hi : projB i ≠ 0 then
      if HyperplaneArrangement.signOfFace A F.1 ⟨i, hi⟩ = 1 then 1 else 0
    else 0
  let L_face : HyperplaneArrangement.FaceOfDim A D → (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun F ↦
    LinearMap.pi fun i ↦ diag_face F i • projB i
  have hlin_face : ∀ F x, x ∈ LinearProgramming.polyhedralCone (W_face F) →
      multidimAct relu (B x) = L_face F x := by
    intro F x hx
    ext i
    rw [multidimAct_apply]
    change relu (B x i) = diag_face F i * B x i
    by_cases hi : projB i ≠ 0
    · have hrow : (W_face F *ᵥ x) i ≤ 0 := hx i
      by_cases hs : HyperplaneArrangement.signOfFace A F.1 ⟨i, hi⟩ = 1
      · have hnonneg : 0 ≤ B x i := by
          have hneg : -(M *ᵥ x) i ≤ 0 := by
            simpa [Matrix.mulVec, dotProduct, W_face, hi, hs] using hrow
          rw [hM] at hneg
          linarith
        simp [diag_face, hi, hs, relu_eq_self_of_nonneg hnonneg]
      · have hnonpos : B x i ≤ 0 := by
          have hpos : (M *ᵥ x) i ≤ 0 := by
            simpa [Matrix.mulVec, dotProduct, W_face, hi, hs] using hrow
          rwa [hM] at hpos
        simp [diag_face, hi, hs, relu_eq_zero_of_nonpos hnonpos]
    · have hzero : B x i = 0 := by
        have := congrArg (fun f : (Fin k → ℝ) →ₗ[ℝ] ℝ ↦ f x) (not_not.mp hi)
        simpa [hprojB] using this
      simp [diag_face, hzero]
  have hcov_face : ∀ x : Fin k → ℝ, ∃ F : HyperplaneArrangement.FaceOfDim A D,
      x ∈ LinearProgramming.polyhedralCone (W_face F) := by
    intro x
    have hker : ∀ i ∈ (Finset.univ : Finset ιPos), LinearMap.ker (A i).1 ≠ ⊤ := by
      intro i _ htop
      apply i.2
      exact LinearMap.ext fun w ↦ by
        have hw : w ∈ LinearMap.ker (A i).1 := htop ▸ Submodule.mem_top
        exact hw
    obtain ⟨v, hv⟩ := exists_notMem_submodules (Finset.univ : Finset ιPos)
      (fun i ↦ LinearMap.ker (A i).1) hker
    have hv_ne : ∀ i : ιPos, B v i.1 ≠ 0 := by
      intro i h0
      apply hv i (Finset.mem_univ i)
      change projB i.1 v = 0
      exact h0
    let rad : ιPos → ℝ := fun i ↦
      if B x i.1 = 0 then 1 else |B x i.1| / |B v i.1|
    let S : Finset ℝ := insert 1 (Finset.univ.image rad)
    set ε : ℝ := S.min' (Finset.insert_nonempty 1 _)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
        by_cases hxi : B x i.1 = 0
        · simp [rad, hxi]
        · simp only [rad, hxi, ↓reduceIte]
          exact div_pos (abs_pos.mpr hxi) (abs_pos.mpr (hv_ne i))
    set t : ℝ := ε / 2
    have ht_eq : t = ε / 2 := rfl
    have ht_pos : 0 < t := half_pos hε_pos
    have ht_lt : ∀ i : ιPos, t < rad i := by
      intro i
      have hle : ε ≤ rad i := Finset.min'_le S (rad i)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
      linarith [hε_pos, hle, ht_eq]
    set y : Fin k → ℝ := x + t • v
    have hy_eval : ∀ i : ιPos, HyperplaneArrangement.eval (A i) y ≠ 0 := by
      intro i
      rw [heval, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxi : B x i.1 = 0
      · simp [hxi, ht_pos.ne', hv_ne i]
      · have hrad : rad i = |B x i.1| / |B v i.1| := by simp [rad, hxi]
        have hti : t < |B x i.1| / |B v i.1| := hrad ▸ ht_lt i
        have habs : |t * B v i.1| < |B x i.1| := by
          rw [abs_mul, abs_of_pos ht_pos]
          exact (lt_div_iff₀ (abs_pos.mpr (hv_ne i))).mp hti
        intro hsum
        have heq : B x i.1 = -(t * B v i.1) := eq_neg_of_add_eq_zero_left hsum
        have := congrArg abs heq
        rw [abs_neg] at this
        linarith
    have hdim : HyperplaneArrangement.faceDim (HyperplaneArrangement.faceAt A y).1 = D := by
      refine le_antisymm (HyperplaneArrangement.faceDim_le_finrank _) ?_
      rw [hD]
      refine HyperplaneArrangement.le_faceDim_of_basis_dirs
        (L := (LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] _))
        Function.injective_id (HyperplaneArrangement.self_mem_faceOfPoint A y) fun j ↦ ?_
      let radj : ιPos → ℝ := fun i ↦
        |HyperplaneArrangement.eval (A i) y| / (|(A i).1 (Pi.single j 1)| + 1)
      let Sj : Finset ℝ := insert 1 (Finset.univ.image radj)
      set δ : ℝ := Sj.min' (Finset.insert_nonempty 1 _) / 2
      have hmin_pos : 0 < Sj.min' (Finset.insert_nonempty 1 _) := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact zero_lt_one
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
          exact div_pos (abs_pos.mpr (hy_eval i)) (by positivity)
      refine ⟨δ, half_pos hmin_pos, ?_⟩
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff]
      funext i
      rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
        HyperplaneArrangement.eval_add_smul, LinearMap.id_apply]
      have hδ_eq : δ = Sj.min' (Finset.insert_nonempty 1 _) / 2 := rfl
      have hδ_lt : δ < radj i := by
        have hle : Sj.min' (Finset.insert_nonempty 1 _) ≤ radj i :=
          Finset.min'_le Sj (radj i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem radj (Finset.mem_univ i)))
        linarith [hmin_pos, hle, hδ_eq]
      have hden : 0 < |(A i).1 (Pi.single j 1)| + 1 := by positivity
      have hbd : |δ * (A i).1 (Pi.single j 1)| < |HyperplaneArrangement.eval (A i) y| := by
        calc |δ * (A i).1 (Pi.single j 1)|
            = δ * |(A i).1 (Pi.single j 1)| := by rw [abs_mul, abs_of_pos (half_pos hmin_pos)]
          _ ≤ δ * (|(A i).1 (Pi.single j 1)| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (half_pos hmin_pos).le
          _ < |HyperplaneArrangement.eval (A i) y| := (lt_div_iff₀ hden).mp hδ_lt
      rcases lt_or_gt_of_ne (hy_eval i) with hy_neg | hy_pos
      · have hneg' : HyperplaneArrangement.eval (A i) y + δ * (A i).1 (Pi.single j 1) < 0 := by
          rw [abs_of_neg hy_neg] at hbd
          linarith [(abs_lt.mp hbd).2]
        rw [sign_neg hy_neg, sign_neg hneg']
      · have hpos' : 0 < HyperplaneArrangement.eval (A i) y + δ * (A i).1 (Pi.single j 1) := by
          rw [abs_of_pos hy_pos] at hbd
          linarith [(abs_lt.mp hbd).1]
        rw [sign_pos hy_pos, sign_pos hpos']
    let Fy : HyperplaneArrangement.FaceOfDim A D := ⟨HyperplaneArrangement.faceAt A y, hdim⟩
    refine ⟨Fy, fun i ↦ ?_⟩
    simp only [Pi.zero_apply]
    by_cases hi : projB i ≠ 0
    · let i' : ιPos := ⟨i, hi⟩
      have hsign_y : HyperplaneArrangement.signOfFace A Fy.1 i' =
          SignType.sign (B y i) := by
        change HyperplaneArrangement.signOfFace A (HyperplaneArrangement.faceAt A y) i' =
          SignType.sign (B y i)
        rw [HyperplaneArrangement.signOfFace_faceAt, HyperplaneArrangement.signVector_apply,
          heval]
      have hy_i : B y i = B x i + t * B v i := by
        simp [y, map_add, map_smul]
      by_cases hs : HyperplaneArrangement.signOfFace A Fy.1 i' = 1
      · have hy_pos : 0 < B y i := sign_eq_one_iff.mp (hsign_y.symm.trans hs)
        have hx_nonneg : 0 ≤ B x i := by
          by_contra hx_neg
          push Not at hx_neg
          have hrad : rad i' = |B x i| / |B v i| := by simp [rad, i', hx_neg.ne]
          have hti : t < |B x i| / |B v i| := hrad ▸ ht_lt i'
          have habs : |t * B v i| < |B x i| := by
            rw [abs_mul, abs_of_pos ht_pos]
            exact (lt_div_iff₀ (abs_pos.mpr (hv_ne i'))).mp hti
          rw [abs_of_neg hx_neg] at habs
          have : B y i < 0 := by linarith [(abs_lt.mp habs).2, hy_i]
          linarith
        have hrow : (W_face Fy *ᵥ x) i = -B x i := by
          rw [← hM x]
          have hs' : HyperplaneArrangement.signOfFace A Fy.1 ⟨i, hi⟩ = 1 := hs
          simp [Matrix.mulVec, dotProduct, W_face, hi, hs']
        rw [hrow]
        linarith
      · have hy_ne : B y i ≠ 0 := by simpa [heval] using hy_eval i'
        have hy_neg : B y i < 0 := by
          rcases lt_or_gt_of_ne hy_ne with h | h
          · exact h
          · exfalso; apply hs
            rw [hsign_y, sign_pos h]
        have hx_nonpos : B x i ≤ 0 := by
          by_contra hx_pos
          push Not at hx_pos
          have hrad : rad i' = |B x i| / |B v i| := by simp [rad, i', hx_pos.ne']
          have hti : t < |B x i| / |B v i| := hrad ▸ ht_lt i'
          have habs : |t * B v i| < |B x i| := by
            rw [abs_mul, abs_of_pos ht_pos]
            exact (lt_div_iff₀ (abs_pos.mpr (hv_ne i'))).mp hti
          rw [abs_of_pos hx_pos] at habs
          have : 0 < B y i := by linarith [(abs_lt.mp habs).1, hy_i]
          linarith
        have hrow : (W_face Fy *ᵥ x) i = B x i := by
          rw [← hM x]
          have hs' : HyperplaneArrangement.signOfFace A Fy.1 ⟨i, hi⟩ ≠ 1 := hs
          simp [Matrix.mulVec, dotProduct, W_face, hi, hs']
        rw [hrow]
        exact hx_nonpos
    · have hi' : projB i = 0 := not_not.mp hi
      simp [Matrix.mulVec, dotProduct, W_face, hi']
  let e := Fintype.equivFin (HyperplaneArrangement.FaceOfDim A D)
  let N := Fintype.card (HyperplaneArrangement.FaceOfDim A D)
  have hN_pos : 1 ≤ N := by
    obtain ⟨F₀, -⟩ := hcov_face 0
    exact Fintype.card_pos_iff.mpr ⟨F₀⟩
  have hN_le : N ≤ ∑ j ∈ Finset.range (k + 1), m.choose j := by
    calc N ≤ ∑ j ∈ Finset.range (D + 1), (Fintype.card ιPos).choose j := by
          convert HyperplaneArrangement.card_faceOfDim_top_le A
      _ = ∑ j ∈ Finset.range (k + 1), (Fintype.card ιPos).choose j := by rw [hD]
      _ ≤ ∑ j ∈ Finset.range (k + 1), m.choose j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact Nat.choose_le_choose j
            ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m))
  refine ⟨N, fun a ↦ W_face (e.symm a), fun a ↦ L_face (e.symm a), hN_pos, hN_le, ?_, ?_⟩
  · intro x _
    obtain ⟨F, hxF⟩ := hcov_face x
    exact Set.mem_iUnion.mpr ⟨e F, by simpa using hxF⟩
  · intro a x hx
    exact hlin_face (e.symm a) x hx

/-! ### Multi-Layer ReLU Cone Decomposition and Logarithmic Bounds -/

private def stackRows {q₁ q₂ k : ℕ} (V₁ : Matrix (Fin q₁) (Fin k) ℝ)
    (V₂ : Matrix (Fin q₂) (Fin k) ℝ) : Matrix (Fin (q₁ + q₂)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < q₁ then V₁ ⟨i.1, h⟩ j else V₂ ⟨i.1 - q₁, by omega⟩ j

private lemma polyhedralCone_stackRows {q₁ q₂ k : ℕ} (V₁ : Matrix (Fin q₁) (Fin k) ℝ)
    (V₂ : Matrix (Fin q₂) (Fin k) ℝ) :
    LinearProgramming.polyhedralCone (stackRows V₁ V₂) =
      LinearProgramming.polyhedralCone V₁ ∩ LinearProgramming.polyhedralCone V₂ := by
  ext x
  simp only [LinearProgramming.mem_polyhedralCone_iff, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hrow : (stackRows V₁ V₂ *ᵥ x) (Fin.castAdd q₂ i) = (V₁ *ᵥ x) i := by
        simp [Matrix.mulVec, dotProduct, stackRows, i.isLt]
      rw [← hrow]
      exact h (Fin.castAdd q₂ i)
    · have hrow : (stackRows V₁ V₂ *ᵥ x) (Fin.natAdd q₁ i) = (V₂ *ᵥ x) i := by
        have hnot : ¬ (q₁ + i.1 < q₁) := by omega
        simp [Matrix.mulVec, dotProduct, stackRows, hnot]
      rw [← hrow]
      exact h (Fin.natAdd q₁ i)
  · rintro ⟨h₁, h₂⟩ i
    by_cases hi : i.1 < q₁
    · have hrow : (stackRows V₁ V₂ *ᵥ x) i = (V₁ *ᵥ x) ⟨i.1, hi⟩ := by
        simp [Matrix.mulVec, dotProduct, stackRows, hi]
      rw [hrow]
      exact h₁ ⟨i.1, hi⟩
    · have hrow : (stackRows V₁ V₂ *ᵥ x) i = (V₂ *ᵥ x) ⟨i.1 - q₁, by omega⟩ := by
        simp [Matrix.mulVec, dotProduct, stackRows, hi]
      rw [hrow]
      exact h₂ ⟨i.1 - q₁, by omega⟩

private lemma prod_Icc_succ_dimAt {k k₁ k₂ n : ℕ} (head : AffineLayer k₁ k₂)
    (tail : ANNChain k₂ n) :
    (∏ ℓ ∈ Finset.Icc 1 ((ANNChain.cons head tail).length - 1),
        ∑ j ∈ Finset.range (k + 1), ((ANNChain.cons head tail).dimAt ℓ).choose j) =
      (∑ j ∈ Finset.range (k + 1), k₂.choose j) *
        ∏ ℓ ∈ Finset.Icc 1 (tail.length - 1),
          ∑ j ∈ Finset.range (k + 1), (tail.dimAt ℓ).choose j := by
  have hlen : (ANNChain.cons head tail).length - 1 = tail.length := by simp
  rw [hlen]
  have hset : Finset.Icc 1 tail.length =
      insert 1 ((Finset.Icc 1 (tail.length - 1)).image (· + 1)) := by
    ext ℓ
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    have ht : 1 ≤ tail.length := tail.one_le_length
    constructor
    · intro hℓ
      by_cases h1 : ℓ = 1
      · exact Or.inl h1
      · refine Or.inr ⟨ℓ - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨le_rfl, ht⟩
      · omega
  rw [hset, Finset.prod_insert (by simp),
    Finset.prod_image (fun a _ b _ h ↦ Nat.succ_injective h)]
  congr 1

private lemma exists_polyhedralCone_decomp_on_cone {k k₁ n : ℕ} (c : ANNChain k₁ n)
    (hc : c.IsBiasFree) {q₀ : ℕ} (V₀ : Matrix (Fin q₀) (Fin k) ℝ)
    (B : (Fin k → ℝ) →ₗ[ℝ] (Fin k₁ → ℝ)) :
    ∃ (N : ℕ) (q : Fin N → ℕ) (M : (j : Fin N) → Matrix (Fin (q j)) (Fin k) ℝ)
      (A : Fin N → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      1 ≤ N ∧
      (∀ j, LinearProgramming.polyhedralCone (M j) ⊆ LinearProgramming.polyhedralCone V₀) ∧
      LinearProgramming.polyhedralCone V₀ ⊆
        (⋃ j, LinearProgramming.polyhedralCone (M j)) ∧
      (∀ j, ∀ x ∈ LinearProgramming.polyhedralCone (M j),
        c.realize relu (B x) = A j x) ∧
      N ≤ ∏ ℓ ∈ Finset.Icc 1 (c.length - 1),
        (∑ j ∈ Finset.range (k + 1), (c.dimAt ℓ).choose j) := by
  classical
  induction c generalizing q₀ with
  | single L =>
    have hbias : L.bias = 0 := (ANNChain.isBiasFree_single L).mp hc
    refine ⟨1, fun _ ↦ q₀, fun _ ↦ V₀,
      fun _ ↦ (Matrix.mulVecLin L.weight).comp B,
      le_rfl, fun _ ↦ Set.Subset.rfl,
      Set.subset_iUnion (fun _ : Fin 1 ↦ LinearProgramming.polyhedralCone V₀) 0, ?_, by simp⟩
    intro _ x _
    simp [ANNChain.realize_single, AffineLayer.eval_def, hbias]
  | @cons k₁ k₂ n head tail ih =>
    obtain ⟨hhead, htail⟩ := (ANNChain.isBiasFree_cons head tail).mp hc
    let H : (Fin k → ℝ) →ₗ[ℝ] (Fin k₂ → ℝ) := (Matrix.mulVecLin head.weight).comp B
    obtain ⟨N_s, W_s, L_s, hNs_pos, hNs_le, hcov_s, hlin_s⟩ :=
      exists_polyhedralCone_decomp_relu_linear H
    have hih : ∀ a : Fin N_s,
        ∃ (N_t : ℕ) (q_t : Fin N_t → ℕ) (M_t : (b : Fin N_t) → Matrix (Fin (q_t b)) (Fin k) ℝ)
          (A_t : Fin N_t → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
          1 ≤ N_t ∧
          (∀ b, LinearProgramming.polyhedralCone (M_t b) ⊆
            LinearProgramming.polyhedralCone (stackRows V₀ (W_s a))) ∧
          LinearProgramming.polyhedralCone (stackRows V₀ (W_s a)) ⊆
            (⋃ b, LinearProgramming.polyhedralCone (M_t b)) ∧
          (∀ b, ∀ x ∈ LinearProgramming.polyhedralCone (M_t b),
            tail.realize relu (L_s a x) = A_t b x) ∧
          N_t ≤ ∏ ℓ ∈ Finset.Icc 1 (tail.length - 1),
            (∑ j ∈ Finset.range (k + 1), (tail.dimAt ℓ).choose j) :=
      fun a ↦ ih htail (stackRows V₀ (W_s a)) (L_s a)
    choose N_t q_t M_t A_t hNt_pos hNt_sub hNt_cov hNt_lin hNt_le using hih
    let e := Fintype.equivFin (Σ a : Fin N_s, Fin (N_t a))
    let N := Fintype.card (Σ a : Fin N_s, Fin (N_t a))
    refine ⟨N, fun j ↦ q_t (e.symm j).1 (e.symm j).2,
      fun j ↦ M_t (e.symm j).1 (e.symm j).2, fun j ↦ A_t (e.symm j).1 (e.symm j).2,
      ?_, ?_, ?_, ?_, ?_⟩
    · have ha0 : Fin N_s := ⟨0, hNs_pos⟩
      have hb0 : Fin (N_t ha0) := ⟨0, hNt_pos ha0⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨ha0, hb0⟩⟩
    · intro j
      exact (hNt_sub (e.symm j).1 (e.symm j).2).trans
        (by rw [polyhedralCone_stackRows]; exact Set.inter_subset_left)
    · intro x hxV₀
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcov_s (Set.mem_univ x))
      have hx_stack : x ∈ LinearProgramming.polyhedralCone (stackRows V₀ (W_s a)) := by
        rw [polyhedralCone_stackRows]; exact ⟨hxV₀, ha⟩
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hNt_cov a hx_stack)
      refine Set.mem_iUnion.mpr ⟨e ⟨a, b⟩, ?_⟩
      dsimp only
      rw [e.symm_apply_apply ⟨a, b⟩]
      exact hb
    · intro j x hx
      have hx' : x ∈ LinearProgramming.polyhedralCone (M_t (e.symm j).1 (e.symm j).2) := hx
      have hx_stack : x ∈ LinearProgramming.polyhedralCone (stackRows V₀ (W_s (e.symm j).1)) :=
        hNt_sub _ _ hx'
      rw [polyhedralCone_stackRows] at hx_stack
      have hhead_eq : multidimAct relu (head.eval (B x)) = L_s (e.symm j).1 x := by
        have hstep : head.eval (B x) = H x := by
          simp [H, AffineLayer.eval_def, hhead]
        rw [hstep]
        exact hlin_s _ x hx_stack.2
      rw [ANNChain.realize_cons, hhead_eq]
      exact hNt_lin _ _ x hx'
    · let P_tail := ∏ ℓ ∈ Finset.Icc 1 (tail.length - 1),
        (∑ j ∈ Finset.range (k + 1), (tail.dimAt ℓ).choose j)
      calc N = ∑ a : Fin N_s, N_t a := by
              simp [N, Fintype.card_sigma]
        _ ≤ ∑ _a : Fin N_s, P_tail := Finset.sum_le_sum fun a _ ↦ hNt_le a
        _ = N_s * P_tail := by simp
        _ ≤ (∑ j ∈ Finset.range (k + 1), k₂.choose j) * P_tail :=
            Nat.mul_le_mul_right _ hNs_le
        _ = ∏ ℓ ∈ Finset.Icc 1 ((ANNChain.cons head tail).length - 1),
              (∑ j ∈ Finset.range (k + 1), ((ANNChain.cons head tail).dimAt ℓ).choose j) :=
            (prod_Icc_succ_dimAt head tail).symm

/-- **Multi-Layer ReLU Cone Decomposition**: any bias-free `c : ANNChain k n` partitions
`Fin k → ℝ` into `1 ≤ N` polyhedral cones covering `Set.univ` on each of which `c.realize relu`
agrees with a linear map, with `N ≤ ∏_{ℓ=1}^{L-1} ∑_{j=0}^k binom(c.dimAt ℓ, j)`. -/
theorem exists_polyhedralCone_decomp_of_isBiasFree {k n : ℕ} (c : ANNChain k n)
    (hc : c.IsBiasFree) :
    ∃ (N : ℕ) (Q : Fin N → Set (Fin k → ℝ)) (A : Fin N → (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      1 ≤ N ∧
      (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin k) ℝ),
        Q j = LinearProgramming.polyhedralCone M) ∧
      Set.univ = (⋃ j, Q j) ∧
      (∀ j, ∀ x ∈ Q j, c.realize relu x = A j x) ∧
      (N : ℝ) ≤ ∏ ℓ ∈ Finset.Icc 1 (c.length - 1),
        (∑ j ∈ Finset.range (k + 1), ((c.dimAt ℓ).choose j : ℝ)) := by
  let V₀ : Matrix (Fin 0) (Fin k) ℝ := 0
  have hV₀ : LinearProgramming.polyhedralCone V₀ = Set.univ := by
    ext x
    simp [LinearProgramming.mem_polyhedralCone_iff]
  obtain ⟨N, q, M, A, hN_pos, _, hcov, hlin, hN_le⟩ :=
    exists_polyhedralCone_decomp_on_cone c hc V₀ LinearMap.id
  refine ⟨N, fun j ↦ LinearProgramming.polyhedralCone (M j), A, hN_pos,
    fun j ↦ ⟨q j, M j, rfl⟩, ?_, hlin, ?_⟩
  · exact (Set.univ_subset_iff.mp (hV₀ ▸ hcov)).symm
  · exact_mod_cast hN_le

/-- **Logarithmic Piece-Count Bound for Bias-Free ReLU Networks**: for any bias-free
`c : ANNChain k n` of depth `L ≥ 2` whose hidden widths satisfy `c.dimAt ℓ ≥ k`, the realization
`c.realize relu` is `(N, k)`-piecewise linear on `Set.univ` with
`log N ≤ k * (L - 1) * log (2 * exp 1 * kbar / k)`. -/
theorem relu_annChain_piecewiseLinear_log_bound {k n : ℕ} (c : ANNChain k n)
    (hc : c.IsBiasFree) (hlen : 2 ≤ c.length)
    (hdim : ∀ ℓ ∈ Finset.Icc 1 (c.length - 1), k ≤ c.dimAt ℓ) :
    let kbar : ℝ :=
      (∏ ℓ ∈ Finset.Icc 1 (c.length - 1), (c.dimAt ℓ : ℝ)) ^ (((c.length - 1 : ℕ) : ℝ)⁻¹)
    ∃ N : ℕ, 1 ≤ N ∧
      IsPiecewiseLinearOn N (c.realize relu) Set.univ ∧
      Real.log (N : ℝ) ≤
        (k : ℝ) * ((c.length - 1 : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * kbar / (k : ℝ)) := by
  dsimp only
  set L' : ℕ := c.length - 1
  set P : ℝ := ∏ ℓ ∈ Finset.Icc 1 L', (c.dimAt ℓ : ℝ)
  set kbar : ℝ := P ^ ((L' : ℝ)⁻¹)
  obtain ⟨N, Q, A, hN_pos, hcone, hcov, hlin, hN_le⟩ :=
    exists_polyhedralCone_decomp_of_isBiasFree c hc
  refine ⟨N, hN_pos, ⟨Q, A, hcone, hcov.subset, fun j x hx ↦ hlin j x hx.2⟩, ?_⟩
  by_cases hk : k = 0
  · subst hk
    have hprod1 : ∏ ℓ ∈ Finset.Icc 1 L',
        (∑ j ∈ Finset.range (0 + 1), ((c.dimAt ℓ).choose j : ℝ)) = 1 := by
      simp
    have hN_le1 : (N : ℝ) ≤ 1 := hN_le.trans_eq hprod1
    have hlog_le : Real.log (N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg N) hN_le1
    simpa using hlog_le
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hL'_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr (by omega)
    have hP_pos : 0 < P := by
      refine Finset.prod_pos fun ℓ hℓ ↦ ?_
      exact Nat.cast_pos.mpr (lt_of_lt_of_le hk1 (hdim ℓ hℓ))
    have hkbar_pos : 0 < kbar := Real.rpow_pos_of_pos hP_pos _
    have hkbar_pow : kbar ^ L' = P := by
      rw [← Real.rpow_natCast kbar L', ← Real.rpow_mul hP_pos.le,
        inv_mul_cancel₀ hL'_pos.ne', Real.rpow_one]
    have hcard : (Finset.Icc 1 L').card = L' := by
      rw [Nat.card_Icc]
      omega
    have hN_pow : (N : ℝ) ≤ (Real.exp 1 * kbar / (k : ℝ)) ^ (k * L') := by
      calc (N : ℝ)
          ≤ ∏ ℓ ∈ Finset.Icc 1 L',
              (∑ j ∈ Finset.range (k + 1), ((c.dimAt ℓ).choose j : ℝ)) := hN_le
        _ ≤ ∏ ℓ ∈ Finset.Icc 1 L', (Real.exp 1 * (c.dimAt ℓ : ℝ) / (k : ℝ)) ^ k := by
            refine Finset.prod_le_prod₀ (fun ℓ _ ↦ ?_) (fun ℓ hℓ ↦ ?_)
            · exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
            · exact sum_choose_le_exp_div_pow hk1 (hdim ℓ hℓ)
        _ = ∏ ℓ ∈ Finset.Icc 1 L',
              ((Real.exp 1 / (k : ℝ)) ^ k * ((c.dimAt ℓ : ℝ) ^ k)) := by
            refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
            rw [mul_div_right_comm, mul_pow]
        _ = (∏ _ℓ ∈ Finset.Icc 1 L', (Real.exp 1 / (k : ℝ)) ^ k) *
              (∏ ℓ ∈ Finset.Icc 1 L', (c.dimAt ℓ : ℝ) ^ k) := Finset.prod_mul_distrib
        _ = ((Real.exp 1 / (k : ℝ)) ^ k) ^ L' * P ^ k := by
            rw [Finset.prod_const, hcard, Finset.prod_pow]
        _ = (Real.exp 1 / (k : ℝ)) ^ (k * L') * (kbar ^ L') ^ k := by
            rw [← pow_mul, hkbar_pow]
        _ = (Real.exp 1 * kbar / (k : ℝ)) ^ (k * L') := by
            rw [← pow_mul, Nat.mul_comm L' k, ← mul_pow, div_mul_eq_mul_div]
    have hbase_pos : 0 < Real.exp 1 * kbar / (k : ℝ) := by positivity
    have hbase_le : Real.exp 1 * kbar / (k : ℝ) ≤ 2 * Real.exp 1 * kbar / (k : ℝ) := by
      have hnonneg : 0 ≤ Real.exp 1 * kbar := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    calc Real.log (N : ℝ)
        ≤ Real.log ((Real.exp 1 * kbar / (k : ℝ)) ^ (k * L')) :=
          Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_pow
      _ = ((k * L' : ℕ) : ℝ) * Real.log (Real.exp 1 * kbar / (k : ℝ)) := Real.log_pow _ _
      _ = (k : ℝ) * (L' : ℝ) * Real.log (Real.exp 1 * kbar / (k : ℝ)) := by
          push_cast; rfl
      _ ≤ (k : ℝ) * (L' : ℝ) * Real.log (2 * Real.exp 1 * kbar / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hbase_pos hbase_le) (by positivity)

/-- Euclidean counterpart of `NeuralNetwork.relu_annChain_piecewiseLinear_log_bound` for any
subset `S : Set (EuclideanSpace ℝ (Fin k))`. -/
theorem relu_annChain_euclidPiecewiseLinear_log_bound {k n : ℕ} (c : ANNChain k n)
    (hc : c.IsBiasFree) (hlen : 2 ≤ c.length)
    (hdim : ∀ ℓ ∈ Finset.Icc 1 (c.length - 1), k ≤ c.dimAt ℓ)
    (S : Set (EuclideanSpace ℝ (Fin k))) :
    let kbar : ℝ :=
      (∏ ℓ ∈ Finset.Icc 1 (c.length - 1), (c.dimAt ℓ : ℝ)) ^ (((c.length - 1 : ℕ) : ℝ)⁻¹)
    ∃ N : ℕ, 1 ≤ N ∧
      IsEuclidPiecewiseLinearOn N (fun x ↦ WithLp.toLp 2 (c.realize relu x.ofLp)) S ∧
      Real.log (N : ℝ) ≤
        (k : ℝ) * ((c.length - 1 : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * kbar / (k : ℝ)) := by
  dsimp only
  obtain ⟨N, hN_pos, hpwl, hlog⟩ :=
    relu_annChain_piecewiseLinear_log_bound c hc hlen hdim
  refine ⟨N, hN_pos, ?_, hlog⟩
  rw [isEuclidPiecewiseLinearOn_iff]
  exact isPiecewiseLinearOn_mono_set (Set.subset_univ _) hpwl

/-! ### Concrete Positive and Negative Witnesses -/

/-- Positive non-vacuity witness: there exists a nontrivial depth-2 bias-free ReLU chain of
dimensions `[2, 2, 1]` satisfying `IsBiasFree`, which decomposes `ℝ²` into at most `4` polyhedral
cones on each of which it acts linearly. -/
theorem exists_nontrivial_biasFree_reluChain :
    ∃ c : ANNChain 2 1,
      c.length = 2 ∧ c.dims = [2, 2, 1] ∧ c.IsBiasFree ∧
      ∃ (N : ℕ) (Q : Fin N → Set (Fin 2 → ℝ)) (A : Fin N → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)),
        1 ≤ N ∧ N ≤ 4 ∧
        (∀ j, ∃ (q : ℕ) (M : Matrix (Fin q) (Fin 2) ℝ),
          Q j = LinearProgramming.polyhedralCone M) ∧
        Set.univ = (⋃ j, Q j) ∧
        ∀ j, ∀ x ∈ Q j, c.realize relu x = A j x := by
  let L₁ : AffineLayer 2 2 := ⟨1, 0⟩
  let L₂ : AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩
  let c : ANNChain 2 1 := ANNChain.cons L₁ (ANNChain.single L₂)
  have hc : c.IsBiasFree := by simp [c, L₁, L₂]
  obtain ⟨N, Q, A, hN_pos, hcone, hcov, hlin, hN_le⟩ :=
    exists_polyhedralCone_decomp_of_isBiasFree c hc
  have hbound : (N : ℝ) ≤ 4 := by
    have hprod : ∏ ℓ ∈ Finset.Icc 1 (c.length - 1),
        (∑ j ∈ Finset.range (2 + 1), ((c.dimAt ℓ).choose j : ℝ)) = 4 := by
      simp only [c, ANNChain.length_cons, ANNChain.length_single, Nat.add_sub_cancel,
        Finset.Icc_self, Finset.prod_singleton, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
      norm_num [Finset.sum_range_succ, Nat.choose]
    exact hN_le.trans_eq hprod
  refine ⟨c, rfl, rfl, hc, N, Q, A, hN_pos, by exact_mod_cast hbound, hcone, hcov, hlin⟩

/-- Negative witness: there exists a depth-2 chain of dimensions `[2, 2, 1]` with nonzero bias
failing `ANNChain.IsBiasFree`. -/
theorem exists_not_isBiasFree_chain :
    ∃ c : ANNChain 2 1, c.length = 2 ∧ c.dims = [2, 2, 1] ∧ ¬ c.IsBiasFree := by
  let L₁ : AffineLayer 2 2 := ⟨1, fun _ ↦ 1⟩
  let L₂ : AffineLayer 2 1 := ⟨0, 0⟩
  refine ⟨ANNChain.cons L₁ (ANNChain.single L₂), rfl, rfl, ?_⟩
  intro h
  have h0 : L₁.bias = 0 := ((ANNChain.isBiasFree_cons L₁ _).mp h).1
  have := congrFun h0 0
  norm_num [L₁] at this

end NeuralNetwork
