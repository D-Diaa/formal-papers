module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Biorthogonal Sequences in Infinite-Dimensional Normed Spaces

This module constructs unit-norm biorthogonal sequences in arbitrary infinite-dimensional normed
spaces over `ℝ` or `ℂ` (uniformly via `RCLike 𝕜`).

## Main results

- `NormedSpace.exists_unit_biorthogonal_seq`: every infinite-dimensional normed space `E` over `𝕜`
  admits sequences `x : ℕ → E` and `xStar : ℕ → StrongDual 𝕜 E` such that `‖x n‖ = 1` for all
  `n`, `xStar m (x n) = 0` for `m ≠ n`, `xStar n (x n) = 1` for all `n`, and `x` is linearly
  independent over `𝕜`.
- `NormedSpace.exists_norm_one_biorthogonal_seq`: corollary yielding sequences with `‖x n‖ = 1`,
  `xStar m (x n) = 0` for `m ≠ n`, and `xStar n (x n) ≠ 0` for all `n`.
-/

namespace NormedSpace

open Module

structure BiorthogonalPrefix (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) where
  vec : ℕ → E
  dual : ℕ → StrongDual 𝕜 E
  norm_eq : ∀ i < n, ‖vec i‖ = 1
  biorth_off : ∀ i < n, ∀ j < n, i ≠ j → dual i (vec j) = 0
  biorth_diag : ∀ i < n, dual i (vec i) = 1

lemma exists_unit_mem_iInf_ker {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    (n : ℕ) (dual : ℕ → StrongDual 𝕜 E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i < n, dual i x = 0 := by
  let L : E →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun v i ↦ dual i.1 v
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }
  have hker : ∃ v : E, (∀ i < n, dual i v = 0) ∧ v ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact h v fun i hi ↦ congr_fun hv ⟨i, hi⟩
    exact hinf (FiniteDimensional.of_injective L hinj)
  rcases hker with ⟨v, hv_ker, hv_ne⟩
  have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  refine ⟨((‖v‖ : 𝕜)⁻¹) • v, ?_, fun i hi ↦ ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hnorm_ne]
  · rw [map_smul, hv_ker i hi, smul_zero]

lemma exists_separating_functional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (n : ℕ) (q : BiorthogonalPrefix 𝕜 E n) (x_new : E)
    (hx_norm : ‖x_new‖ = 1) (hx_ker : ∀ i < n, q.dual i x_new = 0) :
    ∃ φ : StrongDual 𝕜 E, (∀ i < n, φ (q.vec i) = 0) ∧ φ x_new ≠ 0 := by
  let W : Subspace 𝕜 E := Submodule.span 𝕜 (Set.range fun i : Fin n ↦ q.vec i.1)
  have hx_not_mem : x_new ∉ W := by
    intro hx_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx_mem
    have hc_zero : ∀ j : Fin n, c j = 0 := by
      intro j
      have h0 : q.dual j.1 x_new = 0 := hx_ker j.1 j.isLt
      rw [← hc, map_sum] at h0
      have hsum : (∑ i : Fin n, q.dual j.1 (c i • q.vec i.1)) = c j := by
        refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
        · rw [map_smul, q.biorth_off j.1 j.isLt i.1 i.isLt (Fin.val_ne_iff.mpr hij.symm),
            smul_zero]
        · rw [map_smul, q.biorth_diag j.1 j.isLt, smul_eq_mul, mul_one]
      exact hsum.symm.trans h0
    have hx_zero : x_new = 0 := by
      rw [← hc]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hc_zero j, zero_smul]
    rw [hx_zero, norm_zero] at hx_norm
    exact zero_ne_one hx_norm
  let p : Subspace 𝕜 E := Submodule.span 𝕜 (insert x_new (Set.range fun i : Fin n ↦ q.vec i.1))
  have hp_fin : FiniteDimensional 𝕜 p :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range _).insert x_new)
  let W' : Subspace 𝕜 p := W.comap p.subtype
  have hx₀_mem : x_new ∈ p := Submodule.subset_span (Set.mem_insert x_new _)
  let x₀ : p := ⟨x_new, hx₀_mem⟩
  have hx₀_not_mem : x₀ ∉ W' := by
    rw [Submodule.mem_comap]
    exact hx_not_mem
  obtain ⟨f, hf_ne, hf_bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx₀_not_mem inferInstance
  let fL : StrongDual 𝕜 p := ⟨f, f.continuous_of_finiteDimensional⟩
  obtain ⟨φ, hφ_ext, _⟩ := exists_extension_norm_eq p fL
  refine ⟨φ, fun i hi ↦ ?_, ?_⟩
  · have hi_mem_W : q.vec i ∈ W := Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : Fin n))
    have hi_mem_p : q.vec i ∈ p :=
      Submodule.subset_span (Set.mem_insert_of_mem x_new (Set.mem_range_self (⟨i, hi⟩ : Fin n)))
    let z : p := ⟨q.vec i, hi_mem_p⟩
    have hz_mem_W' : z ∈ W' := hi_mem_W
    have hfz_mem : f z ∈ W'.map f := Submodule.mem_map_of_mem hz_mem_W'
    rw [hf_bot, Submodule.mem_bot] at hfz_mem
    change φ z = 0
    rw [hφ_ext]
    exact hfz_mem
  · change φ x₀ ≠ 0
    rw [hφ_ext]
    exact hf_ne

noncomputable def stepPrefix {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    (n : ℕ) (q : BiorthogonalPrefix 𝕜 E n) : BiorthogonalPrefix 𝕜 E (n + 1) :=
  let hx := exists_unit_mem_iInf_ker hinf n q.dual
  let x_new := Classical.choose hx
  have hx_norm : ‖x_new‖ = 1 := (Classical.choose_spec hx).1
  have hx_ker : ∀ i < n, q.dual i x_new = 0 := (Classical.choose_spec hx).2
  let hφ := exists_separating_functional n q x_new hx_norm hx_ker
  let φ := Classical.choose hφ
  have hφ_ker : ∀ i < n, φ (q.vec i) = 0 := (Classical.choose_spec hφ).1
  have hφ_ne : φ x_new ≠ 0 := (Classical.choose_spec hφ).2
  let xStar_new : StrongDual 𝕜 E := (φ x_new)⁻¹ • φ
  { vec := fun k ↦ if k = n then x_new else q.vec k
    dual := fun k ↦ if k = n then xStar_new else q.dual k
    norm_eq := fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · simp [Nat.ne_of_lt hi', q.norm_eq i hi']
      · simp [hx_norm]
    biorth_off := fun i hi j hj hij ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp [Nat.ne_of_lt hi', Nat.ne_of_lt hj', q.biorth_off i hi' j hj' hij]
      · simp [Nat.ne_of_lt hi', hx_ker i hi']
      · simp [Nat.ne_of_lt hj', xStar_new, hφ_ker j hj']
      · exact absurd rfl hij
    biorth_diag := fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · simp [Nat.ne_of_lt hi', q.biorth_diag i hi']
      · simp [xStar_new, inv_mul_cancel₀ hφ_ne] }

noncomputable def biorthogonalPrefixRec {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∀ n : ℕ, BiorthogonalPrefix 𝕜 E n
  | 0 =>
    { vec := fun _ ↦ 0
      dual := fun _ ↦ 0
      norm_eq := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      biorth_off := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      biorth_diag := fun i hi ↦ absurd hi (Nat.not_lt_zero i) }
  | n + 1 => stepPrefix hinf n (biorthogonalPrefixRec hinf n)

lemma biorthogonalPrefixRec_vec_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∀ {k m : ℕ}, k < m →
      (biorthogonalPrefixRec hinf m).vec k = (biorthogonalPrefixRec hinf (k + 1)).vec k
  | k, 0, hk => absurd hk (Nat.not_lt_zero k)
  | k, m + 1, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have hne : k ≠ m := Nat.ne_of_lt hk'
      rw [biorthogonalPrefixRec, stepPrefix]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact biorthogonalPrefixRec_vec_eq hinf hk'
    · rfl

lemma biorthogonalPrefixRec_dual_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∀ {k m : ℕ}, k < m →
      (biorthogonalPrefixRec hinf m).dual k = (biorthogonalPrefixRec hinf (k + 1)).dual k
  | k, 0, hk => absurd hk (Nat.not_lt_zero k)
  | k, m + 1, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have hne : k ≠ m := Nat.ne_of_lt hk'
      rw [biorthogonalPrefixRec, stepPrefix]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact biorthogonalPrefixRec_dual_eq hinf hk'
    · rfl

/-- Every infinite-dimensional normed space over `ℝ` or `ℂ` admits a unit-norm biorthogonal
sequence `(x, xStar)` whose vector sequence `x` is linearly independent. -/
public theorem exists_unit_biorthogonal_seq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (xStar : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖x n‖ = 1) ∧
      (∀ m n, m ≠ n → xStar m (x n) = 0) ∧
      (∀ n, xStar n (x n) = 1) ∧
      LinearIndependent 𝕜 x := by
  let x : ℕ → E := fun n ↦ (biorthogonalPrefixRec hinf (n + 1)).vec n
  let xStar : ℕ → StrongDual 𝕜 E := fun n ↦ (biorthogonalPrefixRec hinf (n + 1)).dual n
  have hnorm : ∀ n, ‖x n‖ = 1 :=
    fun n ↦ (biorthogonalPrefixRec hinf (n + 1)).norm_eq n (Nat.lt_succ_self n)
  have hoff : ∀ m n, m ≠ n → xStar m (x n) = 0 := by
    intro m n hmn
    let N := max m n + 1
    have hm : m < N := Nat.lt_succ_of_le (le_max_left m n)
    have hn : n < N := Nat.lt_succ_of_le (le_max_right m n)
    dsimp only [x, xStar]
    rw [← biorthogonalPrefixRec_dual_eq hinf hm, ← biorthogonalPrefixRec_vec_eq hinf hn]
    exact (biorthogonalPrefixRec hinf N).biorth_off m hm n hn hmn
  have hdiag : ∀ n, xStar n (x n) = 1 :=
    fun n ↦ (biorthogonalPrefixRec hinf (n + 1)).biorth_diag n (Nat.lt_succ_self n)
  have hli : LinearIndependent 𝕜 x := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : xStar j (∑ i ∈ s, g i • x i) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h0
    have hsum : (∑ i ∈ s, xStar j (g i • x i)) = xStar j (g j • x j) := by
      refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj' ↦ absurd hj hj')
      rw [map_smul, hoff j i hij.symm, smul_zero]
    rw [map_smul, hdiag j, smul_eq_mul, mul_one] at hsum
    exact hsum.symm.trans h0
  exact ⟨x, xStar, hnorm, hoff, hdiag, hli⟩

/-- Every infinite-dimensional normed space over `ℝ` or `ℂ` admits sequences `x : ℕ → E` and
`xStar : ℕ → StrongDual 𝕜 E` with `‖x n‖ = 1`, `xStar m (x n) = 0` for `m ≠ n`, and
`xStar n (x n) ≠ 0` for all `n`. -/
public theorem exists_norm_one_biorthogonal_seq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (x : ℕ → E) (xStar : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖x n‖ = 1) ∧
      (∀ m n, m ≠ n → xStar m (x n) = 0) ∧
      (∀ n, xStar n (x n) ≠ 0) := by
  obtain ⟨x, xStar, hnorm, hoff, hdiag, _⟩ := exists_unit_biorthogonal_seq hinf
  exact ⟨x, xStar, hnorm, hoff, fun n ↦ by rw [hdiag n]; exact one_ne_zero⟩

end NormedSpace
