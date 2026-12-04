/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Quaternion.Interlacing

import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.LinearAlgebra.Quaternion.SchurHorn
import PaperLib.Topology.Connected.Continuum
import TauCeti.Analysis.Quaternion.Basic
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Eigensteps and Connectedness of Schur–Horn Fibers

Building on `PaperLib.LinearAlgebra.Quaternion.Interlacing` and
`PaperLib.LinearAlgebra.Quaternion.SchurHorn`, this module defines the quaternionic Schur–Horn
fiber `Matrix.quatHermitianFiber` and the eigenstep polytope `Matrix.quatEigenstepPolytope`,
establishes Hermiticity, compactness, permutation invariance, convexity of the eigenstep polytope,
and block-sphere connectedness of the extension fibers, and proves by induction on matrix size
under standard Lean axioms that every nonempty quaternionic Schur–Horn fiber is connected
(`Matrix.isConnected_quatHermitianFiber`). A nontrivial `2 × 2` non-diagonal quaternionic witness
is also included (`Matrix.exists_isConnected_quatHermitianFiber_fin_two`).

## Main definitions

* `Matrix.quatHermitianFiber`: quaternionic Schur–Horn fiber of Hermitian matrices with prescribed
  spectrum and real diagonal.
* `Matrix.quatEigenstepPolytope`: convex eigenstep polytope of interlacing submatrix spectra.

## Main results

* `Matrix.isHermitian_of_mem_quatHermitianFiber`, `Matrix.isCompact_quatHermitianFiber`,
  `Matrix.quatHermitianFiber_comp_perm`: Hermiticity, compactness, and eigenvalue-permutation
  invariance of quaternionic Schur–Horn fibers.
* `Matrix.convex_quatEigenstepPolytope`: convexity of the eigenstep polytope.
* `Matrix.isConnected_quatHermitianFiber`: connectedness of every nonempty quaternionic
  Schur–Horn fiber.
* `Matrix.exists_isConnected_quatHermitianFiber_fin_two`: concrete non-vacuity witness on a
  nontrivial `2 × 2` non-diagonal quaternionic Hermitian fiber.

## References

* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, 2014,
  `doi:10.23943/princeton/9780691161853.001.0001`.
* M. C. Fickus, D. G. Mixon, M. J. Poteet, and N. Strawn, *Constructing all self-adjoint matrices
  with prescribed spectrum and diagonal*, Adv. Comput. Math. **39** (2013), 585–609,
  `doi:10.1007/s10444-013-9298-z`.
* A. Horn, *Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix*, Amer. J. Math.
  **76** (1954), 620–630, `doi:10.2307/2372705`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### 1. Quaternionic Schur–Horn fibers and eigenstep polytope -/

section FibersAndPolytope

/-- The quaternionic Schur–Horn fiber of Hermitian matrices `H` in the unitary orbit of
`diagonal μ` whose diagonal entries have real part `d`. -/
@[expose]
def quatHermitianFiber {n : ℕ} (μ d : Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  {H | (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) ∧ ∀ i, (H i i).re = d i}

/-- Defining formula for `Matrix.quatHermitianFiber`. -/
theorem quatHermitianFiber_def {n : ℕ} (μ d : Fin n → ℝ) :
    quatHermitianFiber μ d =
      {H | (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
          H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) ∧ ∀ i, (H i i).re = d i} :=
  rfl

/-- Membership characterization for `Matrix.quatHermitianFiber`. -/
@[simp, grind =]
theorem mem_quatHermitianFiber_iff {n : ℕ} (μ d : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H ∈ quatHermitianFiber μ d ↔
      (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
        H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) ∧ ∀ i, (H i i).re = d i :=
  Iff.rfl

/-- Every matrix in `Matrix.quatHermitianFiber μ d` is Hermitian. -/
theorem isHermitian_of_mem_quatHermitianFiber {n : ℕ} {μ d : Fin n → ℝ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H ∈ quatHermitianFiber μ d) : H.IsHermitian :=
  isHermitian_of_mem_quatHermitianOrbit hH.1

/-- Every quaternionic Schur–Horn fiber is compact. -/
theorem isCompact_quatHermitianFiber {n : ℕ} (μ d : Fin n → ℝ) :
    IsCompact (quatHermitianFiber μ d) := by
  have hdiag : IsClosed {H : Matrix (Fin n) (Fin n) ℍ[ℝ] | ∀ i, (H i i).re = d i} := by
    rw [show {H : Matrix (Fin n) (Fin n) ℍ[ℝ] | ∀ i, (H i i).re = d i} =
        ⋂ i : Fin n, {H : Matrix (Fin n) (Fin n) ℍ[ℝ] | (H i i).re = d i} by ext H; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (Quaternion.continuous_re.comp (continuous_id.matrix_elem i i)) continuous_const
  change IsCompact
    (quatHermitianOrbit μ ∩ {H : Matrix (Fin n) (Fin n) ℍ[ℝ] | ∀ i, (H i i).re = d i})
  exact (isCompact_quatHermitianOrbit μ).inter_right hdiag

/-- Permuting the prescribed eigenvalues leaves `Matrix.quatHermitianFiber` unchanged. -/
theorem quatHermitianFiber_comp_perm {n : ℕ} (μ d : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    quatHermitianFiber (μ ∘ σ) d = quatHermitianFiber μ d := by
  ext H
  simp only [mem_quatHermitianFiber_iff]
  refine and_congr_left fun _ ↦ ?_
  change H ∈ quatHermitianOrbit (μ ∘ σ) ↔ H ∈ quatHermitianOrbit μ
  rw [quatHermitianOrbit_comp_perm]

/-- The eigenstep polytope `E(μ, d)` of valid antitone interlacing submatrix spectra `α`
for `μ : Fin (n + 1) → ℝ` and diagonal `d : Fin (n + 1) → ℝ`. -/
@[expose]
def quatEigenstepPolytope {n : ℕ} (μ d : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {α | Antitone α ∧ (∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc) ∧
    ∑ i : Fin n, α i + d (Fin.last n) = ∑ j : Fin (n + 1), μ j ∧
    (fun i : Fin n ↦ d i.castSucc) ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ α ∘ σ)}

/-- Defining formula for `Matrix.quatEigenstepPolytope`. -/
theorem quatEigenstepPolytope_def {n : ℕ} (μ d : Fin (n + 1) → ℝ) :
    quatEigenstepPolytope μ d =
      {α | Antitone α ∧ (∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc) ∧
        ∑ i : Fin n, α i + d (Fin.last n) = ∑ j : Fin (n + 1), μ j ∧
        (fun i : Fin n ↦ d i.castSucc) ∈
          convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ α ∘ σ)} :=
  rfl

/-- Membership characterization for `Matrix.quatEigenstepPolytope`. -/
@[simp, grind =]
theorem mem_quatEigenstepPolytope_iff {n : ℕ} (μ d : Fin (n + 1) → ℝ) {α : Fin n → ℝ} :
    α ∈ quatEigenstepPolytope μ d ↔
      Antitone α ∧ (∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc) ∧
        ∑ i : Fin n, α i + d (Fin.last n) = ∑ j : Fin (n + 1), μ j ∧
        (fun i : Fin n ↦ d i.castSucc) ∈
          convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ α ∘ σ) :=
  Iff.rfl

/-- The eigenstep polytope `Matrix.quatEigenstepPolytope μ d` is convex. -/
theorem convex_quatEigenstepPolytope {n : ℕ} (μ d : Fin (n + 1) → ℝ) :
    Convex ℝ (quatEigenstepPolytope μ d) := by
  intro α₁ ⟨h₁_anti, h₁_int, h₁_tr, h₁_hull⟩ α₂ ⟨h₂_anti, h₂_int, h₂_tr, h₂_hull⟩ a b ha hb hab
  let α : Fin n → ℝ := a • α₁ + b • α₂
  have hα_anti : Antitone α := fun i j hij ↦ by
    simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h₁_anti hij; have := h₂_anti hij; gcongr
  have hα_int : ∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc := fun i ↦ by
    simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := (h₁_int i).1; have h2 := (h₂_int i).1
    have h3 := (h₁_int i).2; have h4 := (h₂_int i).2
    refine ⟨?_, ?_⟩
    · calc μ i.succ = a * μ i.succ + b * μ i.succ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * α₁ i + b * α₂ i := by gcongr
    · calc a * α₁ i + b * α₂ i ≤ a * μ i.castSucc + b * μ i.castSucc := by gcongr
        _ = μ i.castSucc := by rw [← add_mul, hab, one_mul]
  have hα_tr : ∑ i : Fin n, α i + d (Fin.last n) = ∑ j : Fin (n + 1), μ j := by
    simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i, α₁ i + b * ∑ i, α₂ i + d (Fin.last n)
        = a * (∑ i, α₁ i + d (Fin.last n)) + b * (∑ i, α₂ i + d (Fin.last n)) +
            (1 - (a + b)) * d (Fin.last n) := by ring
      _ = (a + b) * ∑ j, μ j + (1 - (a + b)) * d (Fin.last n) := by rw [h₁_tr, h₂_tr]; ring
      _ = ∑ j, μ j := by rw [hab, one_mul, sub_self, zero_mul, add_zero]
  have hα_hull : (fun i : Fin n ↦ d i.castSucc) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ α ∘ σ) := by
    let d' : Fin n → ℝ := fun i ↦ d i.castSucc
    rw [TauCeti.mem_convexHull_range_comp_perm_iff h₁_anti] at h₁_hull
    rw [TauCeti.mem_convexHull_range_comp_perm_iff h₂_anti] at h₂_hull
    rw [TauCeti.mem_convexHull_range_comp_perm_iff hα_anti]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk1 := h₁_hull.1 k; have hk2 := h₂_hull.1 k
      rw [TauCeti.prefixSum_add, TauCeti.prefixSum_smul, TauCeti.prefixSum_smul, smul_eq_mul,
        smul_eq_mul]
      calc TauCeti.prefixSum k (d' ∘ Tuple.sortDesc d')
          = a * TauCeti.prefixSum k (d' ∘ Tuple.sortDesc d') +
              b * TauCeti.prefixSum k (d' ∘ Tuple.sortDesc d') := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * TauCeti.prefixSum k α₁ + b * TauCeti.prefixSum k α₂ := by gcongr
    · rw [show ∑ i, α i = a * ∑ i, α₁ i + b * ∑ i, α₂ i by
        simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]]
      calc ∑ i, d' i = a * ∑ i, d' i + b * ∑ i, d' i := by rw [← add_mul, hab, one_mul]
        _ = a * ∑ i, α₁ i + b * ∑ i, α₂ i := by
          rw [congrArg (a * ·) (show ∑ i, d' i = ∑ i, α₁ i from h₁_hull.2),
            congrArg (b * ·) (show ∑ i, d' i = ∑ i, α₂ i from h₂_hull.2)]
  exact ⟨hα_anti, hα_int, hα_tr, hα_hull⟩

end FibersAndPolytope

/-! ### 2. Inductive proof of connectedness -/

section Connectedness

private lemma isConnected_blockSphereSet {n : ℕ} (α : Fin n → ℝ)
    (c : {a : ℝ // a ∈ Finset.univ.image α} → ℝ) (hc : ∀ a, 0 ≤ c a) :
    IsConnected
      {w : Fin n → ℍ[ℝ] |
        ∀ a : {a : ℝ // a ∈ Finset.univ.image α},
          ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.1), ‖w i‖ ^ 2 = c a} := by
  let V := Finset.univ.image α
  let P := Π a : V, Metric.sphere (0 : PiLp 2 fun _ : {i : Fin n // α i = a.1} ↦ ℍ[ℝ])
    (Real.sqrt (c a))
  -- Step 1: Each cluster sphere in `ℍ[ℝ]^m` (`m ≥ 1`) has real dimension `4m ≥ 4 > 1`.
  have : ∀ a : V,
      ConnectedSpace (Metric.sphere (0 : PiLp 2 fun _ : {i : Fin n // α i = a.1} ↦ ℍ[ℝ])
        (Real.sqrt (c a))) := fun a ↦ by
    apply Subtype.connectedSpace
    refine isConnected_sphere ?_ 0 (Real.sqrt_nonneg (c a))
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp a.2
    have hcard : 1 ≤ Fintype.card {i : Fin n // α i = a.1} :=
      Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
    rw [← Module.finrank_eq_rank, TauCeti.finrank_piLp_quaternion]
    exact_mod_cast (by omega : 1 < 4 * Fintype.card {i : Fin n // α i = a.1})
  have : ConnectedSpace P := inferInstance
  -- Step 2: Reassemble the product of cluster spheres into the block-norm set via `toW`.
  let toW : P → (Fin n → ℍ[ℝ]) := fun g i ↦
    (g ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩).1 ⟨i, rfl⟩
  have htoW_cont : Continuous toW :=
    continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : {j : Fin n // α j = α i} ↦ ℍ[ℝ]) ⟨i, rfl⟩).comp
        (continuous_subtype_val.comp
          (continuous_apply (⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩ : V)))
  have hsum_eq : ∀ (a : V) (f : Fin n → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.1), f i =
        ∑ i : {i : Fin n // α i = a.1}, f i.1 := fun a f ↦ by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have himg : toW '' Set.univ =
      {w : Fin n → ℍ[ℝ] |
        ∀ a : V, ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.1), ‖w i‖ ^ 2 = c a} := by
    ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩ a
      have hsq : ‖((g a : PiLp 2 fun _ : {i : Fin n // α i = a.1} ↦ ℍ[ℝ]))‖ ^ 2 = c a := by
        rw [mem_sphere_zero_iff_norm.mp (g a).2, Real.sq_sqrt (hc a)]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      rw [hsum_eq, ← hsq]
      refine Fintype.sum_congr _ _ fun ⟨idx, hidx⟩ ↦ ?_
      have hg : ∀ (a₁ a₂ : V) (h₁ : α idx = a₁.1) (h₂ : α idx = a₂.1), a₁ = a₂ →
          (g a₁).1 ⟨idx, h₁⟩ = (g a₂).1 ⟨idx, h₂⟩ := by
        rintro _ _ _ _ rfl; rfl
      dsimp [toW]
      rw [hg _ a rfl hidx (Subtype.ext hidx)]
    · intro hw
      refine ⟨fun a ↦ ⟨WithLp.toLp 2 (fun i : {i : Fin n // α i = a.1} ↦ w i.1), ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 (fun i : {i : Fin n // α i = a.1} ↦ w i.1)‖ ^ 2 = c a := by
          rw [PiLp.norm_sq_eq_of_L2]
          simpa [hsum_eq] using hw a
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      · funext i; rfl
  rw [← himg]
  exact isConnected_univ.image toW htoW_cont.continuousOn

private lemma isConnected_submatrixFiber {n : ℕ} {μ d : Fin (n + 1) → ℝ} (hμ : Antitone μ)
    {α : Fin n → ℝ} (hα_anti : Antitone α)
    (hα_int : ∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc)
    (hα_tr : ∑ i : Fin n, α i + d (Fin.last n) = ∑ j : Fin (n + 1), μ j)
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA_mem : A ∈ quatHermitianFiber α (fun i ↦ d i.castSucc)) :
    IsConnected
      {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] |
        H ∈ quatHermitianFiber μ d ∧ H.submatrix Fin.castSucc Fin.castSucc = A} := by
  let dn := d (Fin.last n)
  -- Step 1: Obtain the nonnegative cluster residue weights `c` for the arrow charpoly.
  obtain ⟨c, hc_nn, hc_iff⟩ :=
    exists_nonneg_weights_charpoly_quatArrow_eq_iff hμ hα_anti hα_int hα_tr
  obtain ⟨⟨U, hU, hEq_A⟩, hdiag_A⟩ := (mem_quatHermitianFiber_iff α _).mp hA_mem
  have hA_herm : A.IsHermitian := isHermitian_of_mem_quatHermitianFiber hA_mem
  let W := {w : Fin n → ℍ[ℝ] |
    ∀ a : {a : ℝ // a ∈ Finset.univ.image α},
      ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.1), ‖w i‖ ^ 2 = c a}
  have hW_conn : IsConnected W := isConnected_blockSphereSet α c hc_nn
  -- Step 2: Parameterize extensions of `A` continuously by `ψ : ↥W → M_{n+1}(ℍ)`.
  let ψ : ↥W → Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := fun w ↦
    quatHermitianExtend A (U *ᵥ w.1) dn
  have hψ_cont : Continuous ψ := by
    refine continuous_matrix fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [ψ, quatHermitianExtend_last_last]; exact continuous_const
    · simp only [ψ, quatHermitianExtend_last_castSucc]
      exact continuous_star.comp ((continuous_apply j').comp
        (continuous_const.matrix_mulVec continuous_subtype_val))
    · simp only [ψ, quatHermitianExtend_castSucc_last]
      exact (continuous_apply i').comp (continuous_const.matrix_mulVec continuous_subtype_val)
    · simp only [ψ, quatHermitianExtend_castSucc_castSucc]; exact continuous_const
  -- Step 3: Show `Set.range ψ` coincides with the extension fiber over `A`.
  have himg : Set.range ψ =
      {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] |
        H ∈ quatHermitianFiber μ d ∧ H.submatrix Fin.castSucc Fin.castSucc = A} := by
    ext H
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      refine ⟨⟨?_, fun k ↦ ?_⟩, quatHermitianExtend_submatrix_castSucc A (U *ᵥ w.1) dn⟩
      · refine (mem_quatOrbit_iff_charpoly_quatToComplex
          (isHermitian_quatHermitianExtend hA_herm (U *ᵥ w.1) dn) μ).mpr ?_
        have hch := charpoly_quatToComplex_extend_eq_arrow hU α w.1 dn
        rw [← hEq_A] at hch
        rw [hch]
        exact (hc_iff w.1).mpr w.2
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [ψ, dn]
        · simp [ψ, hdiag_A i]
    · rintro ⟨hH_mem, hsub⟩
      have hH_herm := isHermitian_of_mem_quatHermitianFiber hH_mem
      obtain ⟨_, hH_diag⟩ := (mem_quatHermitianFiber_iff μ d).mp hH_mem
      let v : Fin n → ℍ[ℝ] := fun i ↦ H i.castSucc (Fin.last n)
      let w : Fin n → ℍ[ℝ] := Uᴴ *ᵥ v
      have hUU : U * Uᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
      have hUv : U *ᵥ w = v := by
        rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have hH_eq : H = quatHermitianExtend A (U *ᵥ w) dn := by
        rw [← quatHermitianExtend_eq_self hH_herm, hsub, hH_diag (Fin.last n), hUv]
      have hw_mem : w ∈ W := by
        rw [show (w ∈ W) = ∀ a : {a : ℝ // a ∈ Finset.univ.image α},
          ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.1), ‖w i‖ ^ 2 = c a from rfl, ← hc_iff w]
        have hch := charpoly_quatToComplex_extend_eq_arrow hU α w dn
        rw [← hEq_A, ← hH_eq] at hch
        rw [← hch]
        exact (mem_quatOrbit_iff_charpoly_quatToComplex hH_herm μ).mp hH_mem.1
      exact ⟨⟨w, hw_mem⟩, hH_eq.symm⟩
  have : ConnectedSpace ↥W := Subtype.connectedSpace hW_conn
  rw [← himg, ← Set.image_univ]
  exact isConnected_univ.image ψ hψ_cont.continuousOn

private lemma submatrix_quatHermitianEigenvalues_mem_quatEigenstepPolytope {n : ℕ}
    {μ d : Fin (n + 1) → ℝ} (hμ : Antitone μ) {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (hH_mem : H ∈ quatHermitianFiber μ d) :
    quatHermitianEigenvalues (H.submatrix Fin.castSucc Fin.castSucc)
        ((isHermitian_of_mem_quatHermitianFiber hH_mem).submatrix Fin.castSucc) ∈
      quatEigenstepPolytope μ d := by
  have hH := isHermitian_of_mem_quatHermitianFiber hH_mem
  have hA := hH.submatrix Fin.castSucc
  obtain ⟨⟨U, hU, hEq⟩, hdiag⟩ := (mem_quatHermitianFiber_iff μ d).mp hH_mem
  have hμ_ev := quatHermitianEigenvalues_eq_of_eq_unitary_mul_diagonal hH hU hμ hEq
  refine ⟨quatHermitianEigenvalues_antitone _ hA, fun i ↦ ?_, ?_, ?_⟩
  · have hinter := quatHermitianEigenvalues_interlace_submatrix H hH i
    rwa [hμ_ev] at hinter
  · have htr := sum_quatHermitianEigenvalues_submatrix_add_re_last H hH
    rwa [hμ_ev, hdiag (Fin.last n)] at htr
  · obtain ⟨U_A, hU_A, hEq_A⟩ := exists_unitary_mul_diagonal_quatHermitianEigenvalues
      (H.submatrix Fin.castSucc Fin.castSucc) hA
    have hschur := reDiag_mem_convexHull_of_mem_quatHermitianOrbit
      (⟨U_A, hU_A, hEq_A⟩ : H.submatrix Fin.castSucc Fin.castSucc ∈
        quatHermitianOrbit (quatHermitianEigenvalues _ hA))
    convert hschur using 1
    ext k
    exact (hdiag k.castSucc).symm

private lemma isConnected_eigenstepProjFiber {n : ℕ} {μ d : Fin (n + 1) → ℝ} (hμ : Antitone μ)
    (ih : ∀ {α d' : Fin n → ℝ}, Antitone α → (quatHermitianFiber α d').Nonempty →
      IsConnected (quatHermitianFiber α d'))
    (π : ↥(quatHermitianFiber μ d) → ↥(quatEigenstepPolytope μ d))
    (hπ_val : ∀ H, (π H).1 = quatHermitianEigenvalues (H.1.submatrix Fin.castSucc Fin.castSucc)
      ((isHermitian_of_mem_quatHermitianFiber H.2).submatrix Fin.castSucc))
    (hπ_cont : Continuous π)
    (α : ↥(quatEigenstepPolytope μ d)) :
    IsConnected (π ⁻¹' {α}) := by
  obtain ⟨hα_anti, hα_int, hα_tr, hα_hull⟩ := (mem_quatEigenstepPolytope_iff μ d).mp α.2
  let d' : Fin n → ℝ := fun i ↦ d i.castSucc
  let F_α : Set ↥(quatHermitianFiber μ d) := π ⁻¹' {α}
  have : CompactSpace ↥(quatHermitianFiber μ d) :=
    isCompact_iff_compactSpace.mp (isCompact_quatHermitianFiber μ d)
  have : CompactSpace ↥F_α :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπ_cont).isCompact
  let Z_α := ↥(quatHermitianFiber α.1 d')
  obtain ⟨H_Z, hH_Z_orb, hH_Z_diag⟩ :=
    exists_mem_quatHermitianOrbit_reDiag_eq_of_mem_convexHull hα_hull
  have hZ_ne : (quatHermitianFiber α.1 d').Nonempty :=
    ⟨H_Z, hH_Z_orb, fun i ↦ congrFun hH_Z_diag i⟩
  have : ConnectedSpace Z_α := Subtype.connectedSpace (ih hα_anti hZ_ne)
  let p_α : ↥F_α → Z_α := fun H ↦
    ⟨H.1.1.submatrix Fin.castSucc Fin.castSucc, by
      have hA := (isHermitian_of_mem_quatHermitianFiber H.1.2).submatrix Fin.castSucc
      obtain ⟨U_A, hU_A, hEq_A⟩ := exists_unitary_mul_diagonal_quatHermitianEigenvalues _ hA
      have hval : quatHermitianEigenvalues (H.1.1.submatrix Fin.castSucc Fin.castSucc) hA = α.1 :=
        (hπ_val H.1).symm.trans (congrArg Subtype.val H.2)
      rw [hval] at hEq_A
      exact ⟨⟨U_A, hU_A, hEq_A⟩, fun k ↦ H.1.2.2 k.castSucc⟩⟩
  have hp_cont : Continuous p_α :=
    Continuous.subtype_mk (continuous_matrix fun (i j : Fin n) ↦
      (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i.castSucc j.castSucc) _
  have hp_fib : ∀ A : Z_α, IsConnected (p_α ⁻¹' {A}) := fun A ↦ by
    have hsub := isConnected_submatrixFiber hμ hα_anti hα_int hα_tr A.2
    let emb : ↥F_α → Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := fun H ↦ H.1.1
    have hemb_img : emb '' (p_α ⁻¹' {A}) =
        {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] |
          H ∈ quatHermitianFiber μ d ∧ H.submatrix Fin.castSucc Fin.castSucc = A.1} := by
      ext H
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, emb]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨H', hH'⟩, _⟩, hA', rfl⟩
        exact ⟨hH', congrArg Subtype.val hA'⟩
      · rintro ⟨hH, hsubA⟩
        obtain ⟨⟨U_A, hU_A, hEq_A⟩, _⟩ := (mem_quatHermitianFiber_iff α.1 d').mp A.2
        have hpi : π ⟨H, hH⟩ = α := Subtype.ext (by
          rw [hπ_val]
          have hsub_herm := (isHermitian_of_mem_quatHermitianFiber hH).submatrix Fin.castSucc
          exact quatHermitianEigenvalues_eq_of_eq_unitary_mul_diagonal hsub_herm hU_A
            hα_anti (hsubA.trans hEq_A))
        exact ⟨⟨⟨H, hH⟩, hpi⟩, Subtype.ext hsubA, rfl⟩
    have hcont_emb : Topology.IsInducing emb :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [← hemb_img] at hsub
    exact ⟨Set.Nonempty.of_image hsub.nonempty,
      hcont_emb.isPreconnected_image.mp hsub.isPreconnected⟩
  have hp_mono : TopologicalSpace.IsMonotoneSurjection p_α :=
    ⟨hp_cont, fun A ↦ (hp_fib A).nonempty, hp_fib⟩
  have hF_conn : IsConnected (Set.univ : Set ↥F_α) := by
    rw [← Set.preimage_univ (f := p_α)]
    exact TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection hp_mono
      hp_cont.isClosedMap isConnected_univ
  convert hF_conn.image Subtype.val continuous_subtype_val.continuousOn
  ext H; simp [F_α]

private lemma isConnected_quatHermitianFiber_of_antitone :
    ∀ {n : ℕ} {μ d : Fin n → ℝ}, Antitone μ → (quatHermitianFiber μ d).Nonempty →
      IsConnected (quatHermitianFiber μ d)
  | 0, μ, d, _, ⟨H₀, hH₀⟩ => by
    have heq : quatHermitianFiber μ d = {H₀} := by
      ext H; simp only [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim H H₀, fun h ↦ h ▸ hH₀⟩
    rw [heq]
    exact isConnected_singleton
  | n + 1, μ, d, hμ, hne => by
    let X := ↥(quatHermitianFiber μ d)
    let Y := ↥(quatEigenstepPolytope μ d)
    have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_quatHermitianFiber μ d)
    -- Step 1: Project `H ∈ F(μ, d)` continuously to its leading `n × n` eigenvalues in `P(μ, d)`.
    let π : X → Y := fun H ↦
      ⟨quatHermitianEigenvalues (H.1.submatrix Fin.castSucc Fin.castSucc)
          ((isHermitian_of_mem_quatHermitianFiber H.2).submatrix Fin.castSucc),
        submatrix_quatHermitianEigenvalues_mem_quatEigenstepPolytope hμ H.2⟩
    have hπ_cont : Continuous π := by
      let toHerm : X → {A : Matrix (Fin n) (Fin n) ℍ[ℝ] // A.IsHermitian} := fun H ↦
        ⟨H.1.submatrix Fin.castSucc Fin.castSucc,
          (isHermitian_of_mem_quatHermitianFiber H.2).submatrix Fin.castSucc⟩
      have htoHerm : Continuous toHerm := Continuous.subtype_mk
        (continuous_matrix fun (i j : Fin n) ↦
          continuous_subtype_val.matrix_elem i.castSucc j.castSucc) _
      exact Continuous.subtype_mk ((continuous_quatHermitianEigenvalues n).comp htoHerm) _
    -- Step 2: `Y = P(μ, d)` is convex and nonempty, hence connected.
    have hY_ne : (quatEigenstepPolytope μ d).Nonempty := by
      obtain ⟨H₀, hH₀⟩ := hne; exact ⟨(π ⟨H₀, hH₀⟩).1, (π ⟨H₀, hH₀⟩).2⟩
    have : ConnectedSpace Y :=
      Subtype.connectedSpace ((convex_quatEigenstepPolytope μ d).isConnected hY_ne)
    -- Step 3: Pull connectedness back along the closed monotone surjection `π : X → Y`.
    have hπ_fib : ∀ α : Y, IsConnected (π ⁻¹' {α}) :=
      isConnected_eigenstepProjFiber hμ
        (fun hα hne' ↦ isConnected_quatHermitianFiber_of_antitone hα hne')
        π (fun _ ↦ rfl) hπ_cont
    have hπ_mono : TopologicalSpace.IsMonotoneSurjection π :=
      ⟨hπ_cont, fun α ↦ (hπ_fib α).nonempty, hπ_fib⟩
    have hX_conn : IsConnected (Set.univ : Set X) := by
      rw [← Set.preimage_univ (f := π)]
      exact TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection hπ_mono
        hπ_cont.isClosedMap isConnected_univ
    convert hX_conn.image Subtype.val continuous_subtype_val.continuousOn
    ext H; simp [X]

/-- **Connectedness of quaternionic Schur–Horn fibers**: for every `n : ℕ` and every pair
`μ d : Fin n → ℝ`, if the quaternionic Schur–Horn fiber `Matrix.quatHermitianFiber μ d` is
nonempty, then it is connected. -/
theorem isConnected_quatHermitianFiber {n : ℕ} {μ d : Fin n → ℝ}
    (hne : (quatHermitianFiber μ d).Nonempty) :
    IsConnected (quatHermitianFiber μ d) := by
  rw [← quatHermitianFiber_comp_perm μ d (Tuple.sortDesc μ)] at hne ⊢
  exact isConnected_quatHermitianFiber_of_antitone (Tuple.antitone_sortDesc μ) hne

end Connectedness

/-! ### 3. Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2`: for `μ = ![2, 0]` and `d = ![1, 1]`, the
quaternionic Schur–Horn fiber contains an explicit non-diagonal, genuinely quaternionic Hermitian
matrix and is connected. -/
theorem exists_isConnected_quatHermitianFiber_fin_two :
    ∃ H₀ ∈ quatHermitianFiber ![2, 0] ![1, 1],
      H₀ 0 1 ≠ 0 ∧ (H₀ 0 1).imJ ≠ 0 ∧
        IsConnected (quatHermitianFiber ![2, 0] ![1, 1]) := by
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let H₀ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i k ↦ if i = k then (1 : ℍ[ℝ]) else if i = 0 then j else -j
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 2⁻¹ := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]
  have hs2' : s * s = 2⁻¹ := by rw [← sq, hs2]
  let U : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i k ↦
      if i = 0 then (s : ℍ[ℝ]) else if k = 0 then (-s : ℍ[ℝ]) * j else (s : ℍ[ℝ]) * j
  have hU_unit : ∀ i k : Fin 2,
      (Uᴴ * U) i k = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i k ∧
        (U * Uᴴ) i k = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i k := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      · simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.one_apply]
        constructor <;> apply Quaternion.ext <;>
          simp only [j, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
            Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
            Quaternion.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
            QuaternionAlgebra.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
            Quaternion.imJ_coe, Quaternion.imK_coe, QuaternionAlgebra.re_one,
            QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
            ↓reduceIte, Fin.isValue] <;>
          ring_nf <;> norm_num [hs2, hs2']
  have hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    exact ⟨Matrix.ext fun i k ↦ (hU_unit i k).1, Matrix.ext fun i k ↦ (hU_unit i k).2⟩
  have hEq : H₀ = U * diagonal (fun i : Fin 2 ↦ ((![2, 0] i : ℝ) : ℍ[ℝ])) * Uᴴ := by
    apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;>
      · simp only [H₀, U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, diagonal_apply_eq,
          diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        apply Quaternion.ext <;>
          simp only [j, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
            Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
            Quaternion.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
            QuaternionAlgebra.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
            Quaternion.imJ_coe, Quaternion.imK_coe, QuaternionAlgebra.re_one,
            QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
            QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
            QuaternionAlgebra.imK_zero, ↓reduceIte, Fin.isValue] <;>
          ring_nf <;> norm_num [hs2, hs2']
  have hmem : H₀ ∈ quatHermitianFiber ![2, 0] ![1, 1] := by
    refine ⟨⟨U, hU, hEq⟩, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨by simp [H₀], by simp [H₀]⟩
  refine ⟨H₀, hmem, ?_, ?_, isConnected_quatHermitianFiber ⟨H₀, hmem⟩⟩
  · intro h0
    have := congrArg QuaternionAlgebra.imJ h0
    simp [H₀, j] at this
  · simp [H₀, j]

end Witness

end Matrix
