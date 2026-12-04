module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.GoldsheidMargulis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Instances.Matrix

/-!
# Goldsheid–Margulis Rank-One Idempotent and Strict Proximality

This module completes the Goldsheid–Margulis / Guivarc'h–Raugi proximality theorem for any
Zariski-dense subsemigroup `S ⊆ Sp(2g, ℝ)` acting on a fundamental representation
`wedgeFund g k` (`1 ≤ k ≤ g`):

- **Rank-one idempotent in the cone closure** (`exists_rankOne_idempotent_mem_closure_wedgeFund`):
  the minimal nonzero rank of an operator in `wedgeFundCone` is `r = 1`, proved by forming the
  compact unit-determinant operator group `Kops` on the minimal-rank range `V₀`, averaging a
  positive-definite form `Q` via Haar measure, extending the algebraic invariance identity from
  `S` to `Sp(2g, ℝ)` by Zariski density, and testing against the diagonal rank-one limit.
- **Strict proximality** (`exists_strictlyProximal_wedgeFund`): perturbing a rank-one
  idempotent via a contraction-mapping fixed-point argument produces `A ∈ S` with a strictly
  dominant simple positive eigenvalue `μ > 0`, unit eigenvector `u`, dual eigenvector `w`
  (`⟪w, u⟫_ℝ = 1`), and contraction factor `1 / 2` on the `A`-invariant complement
  `{x | ⟪w, x⟫_ℝ = 0}`. -/

@[expose] public section

open scoped Matrix InnerProductSpace BigOperators
open Matrix Module Filter Topology

namespace Dynamics

/-! ### 1. Rank-One Idempotent in `wedgeFundCone` -/

section RankOneIdempotent

/-- Given a minimal-rank nonzero idempotent `P0 ∈ wedgeFundCone` of rank `r ≥ 1` with range
coordinate isomorphism `eV : range P0 ≃ₗ[ℝ] (Fin r → ℝ)`, construct a symmetric
positive-definite `r × r` matrix `Q` preserved by the compressed operators of determinant `±1`,
so that every `A ∈ S` satisfies the polynomial degree-`2r` identity
`((opToMat A * Q * (opToMat A)ᵀ) i j) ^ r = ((opToMat A).det) ^ 2 * (Q i j) ^ r`. -/
private lemma exists_compressed_posDef_of_minimal_idempotent {g k r : ℕ}
    (hkg : k ≤ g) {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS : IsZariskiDenseInSp g S)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (P0 : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg)
    (hr_pos : 1 ≤ r)
    (hP0_mem : P0 ∈ wedgeFundCone hkg S hS.1)
    (hP0_sq : P0 * P0 = P0)
    (eV : LinearMap.range P0.toLinearMap ≃ₗ[ℝ] (Fin r → ℝ))
    (hr_min : ∀ M ∈ wedgeFundCone hkg S hS.1,
      Module.finrank ℝ (LinearMap.range M.toLinearMap) < r → M = 0) :
    let W := wedgeFund g k hkg
    let bV : Fin r → W := fun j ↦ (eV.symm (Pi.single j 1)).1
    let opToMat : (W →L[ℝ] W) → Matrix (Fin r) (Fin r) ℝ :=
      fun M ↦ Matrix.of fun i j ↦ eV ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ i
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Qᵀ = Q ∧
      (∀ v : Fin r → ℝ, v ≠ 0 → 0 < dotProduct v (Q *ᵥ v)) ∧
      (∀ A (hAS : A ∈ S), ∀ i j : Fin r,
        ((opToMat (wedgeFundCLM hkg A (hS.1 A hAS)) * Q *
          (opToMat (wedgeFundCLM hkg A (hS.1 A hAS)))ᵀ) i j) ^ r =
        ((opToMat (wedgeFundCLM hkg A (hS.1 A hAS))).det) ^ 2 * (Q i j) ^ r) := by
  classical
  intro W bV opToMat
  let ℳ := wedgeFundCone hkg S hS.1
  let V0 : Submodule ℝ W := LinearMap.range P0.toLinearMap
  have hV0_dim : Module.finrank ℝ V0 = r := by
    have h := eV.finrank_eq
    rwa [Module.finrank_fin_fun] at h
  have hP0_id : ∀ v ∈ V0, P0 v = v := by
    rintro _ ⟨x, rfl⟩
    change (P0 * P0) x = P0 x
    rw [hP0_sq]
  have hopToMat_cont : Continuous opToMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heV_cont : Continuous (fun u : V0 ↦ eV u i) :=
      (continuous_apply i).comp eV.toLinearMap.continuous_of_finiteDimensional
    have hmap_cont :
        Continuous (fun M : W →L[ℝ] W ↦ (⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ : V0)) :=
      Continuous.subtype_mk
        (P0.continuous.comp (ContinuousLinearMap.apply ℝ W (bV j)).continuous) _
    exact heV_cont.comp hmap_cont
  have hopToMat_smul : ∀ (c : ℝ) (M : W →L[ℝ] W),
      opToMat (c • M) = c • opToMat M := fun c M ↦ by
    ext i j
    change eV ⟨P0 (c • M (bV j)), _⟩ i = c * eV ⟨P0 (M (bV j)), _⟩ i
    have hsub : (⟨P0 (c • M (bV j)), ⟨c • M (bV j), rfl⟩⟩ : V0) =
        c • ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ := Subtype.ext (map_smul P0 c (M (bV j)))
    rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul]
  have hopToMat_P0 : opToMat P0 = 1 := by
    ext i j
    change eV ⟨P0 (P0 (bV j)), _⟩ i = (1 : Matrix (Fin r) (Fin r) ℝ) i j
    have hsub : (⟨P0 (P0 (bV j)), ⟨P0 (bV j), rfl⟩⟩ : V0) = eV.symm (Pi.single j 1) := by
      apply Subtype.ext
      change P0 (P0 (bV j)) = bV j
      rw [hP0_id (bV j) (eV.symm (Pi.single j 1)).2, hP0_id (bV j) (eV.symm (Pi.single j 1)).2]
    rw [hsub, LinearEquiv.apply_symm_apply, Pi.single_apply, Matrix.one_apply]
  have hopToMat_mulVec : ∀ (M : W →L[ℝ] W) (u : V0),
      eV ⟨P0 (M u.1), ⟨M u.1, rfl⟩⟩ = opToMat M *ᵥ eV u := by
    intro M u
    have hu : u = ∑ j : Fin r, (eV u j) • eV.symm (Pi.single j 1) := by
      apply eV.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hu1 : u.1 = ∑ j : Fin r, (eV u j) • bV j := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hu
    have hMu : (⟨P0 (M u.1), ⟨M u.1, rfl⟩⟩ : V0) =
        ∑ j : Fin r, (eV u j) • ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ := by
      apply Subtype.ext
      change P0 (M u.1) =
        ↑(∑ j : Fin r, (eV u j) • (⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ : V0))
      rw [hu1, map_sum, map_sum]
      simp only [Submodule.coe_sum, SetLike.val_smul, map_smul]
    rw [hMu, map_sum]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, opToMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hopToMat_sandwich : ∀ M : W →L[ℝ] W, opToMat (P0 * M * P0) = opToMat M := fun M ↦ by
    ext i j
    change eV ⟨P0 ((P0 * M * P0) (bV j)), _⟩ i = eV ⟨P0 (M (bV j)), _⟩ i
    have hsub : (⟨P0 ((P0 * M * P0) (bV j)), ⟨(P0 * M * P0) (bV j), rfl⟩⟩ : V0) =
        ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ := by
      apply Subtype.ext
      change P0 (P0 (M (P0 (bV j)))) = P0 (M (bV j))
      rw [hP0_id (bV j) (eV.symm (Pi.single j 1)).2]
      exact hP0_id _ ⟨M (bV j), rfl⟩
    rw [hsub]
  have hopToMat_mul : ∀ M N : W →L[ℝ] W, opToMat (M * P0 * N) = opToMat M * opToMat N := by
    intro M N
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    let u : V0 := eV.symm v
    have h1 := hopToMat_mulVec (M * P0 * N) u
    have h2 := hopToMat_mulVec M ⟨P0 (N u.1), ⟨N u.1, rfl⟩⟩
    have h3 := hopToMat_mulVec N u
    rw [LinearEquiv.apply_symm_apply] at h1 h3
    rw [← h1, ← Matrix.mulVec_mulVec, ← h3, ← h2]
    rfl
  have hopToMat_inj : ∀ M N : W →L[ℝ] W,
      P0 * M * P0 = M → P0 * N * P0 = N → opToMat M = opToMat N → M = N := by
    intro M N hM hN heq
    apply ContinuousLinearMap.ext; intro x
    let u : V0 := ⟨P0 x, ⟨x, rfl⟩⟩
    have h1 := hopToMat_mulVec M u
    have h2 := hopToMat_mulVec N u
    rw [heq] at h1
    have hsub : (⟨P0 (M u.1), ⟨M u.1, rfl⟩⟩ : V0) = ⟨P0 (N u.1), ⟨N u.1, rfl⟩⟩ :=
      eV.injective (h1.trans h2.symm)
    have hval : (P0 * M * P0) x = (P0 * N * P0) x := congrArg Subtype.val hsub
    rwa [hM, hN] at hval
  have hP0_left : ∀ T : W →L[ℝ] W, P0 * T * P0 = T → P0 * T = T := fun T hT ↦ by
    calc P0 * T = P0 * (P0 * T * P0) := by rw [hT]
      _ = (P0 * P0) * T * P0 := by simp only [mul_assoc]
      _ = P0 * T * P0 := by rw [hP0_sq]
      _ = T := hT
  have hP0_right : ∀ T : W →L[ℝ] W, P0 * T * P0 = T → T * P0 = T := fun T hT ↦ by
    calc T * P0 = (P0 * T * P0) * P0 := by rw [hT]
      _ = P0 * T * (P0 * P0) := by simp only [mul_assoc]
      _ = P0 * T * P0 := by rw [hP0_sq]
      _ = T := hT
  have hdet_ne_of_ne_zero : ∀ M ∈ ℳ, P0 * M * P0 ≠ 0 → (opToMat M).det ≠ 0 := by
    intro M hM hne hdet0
    let T : W →L[ℝ] W := P0 * M * P0
    have hT_mem : T ∈ ℳ :=
      wedgeFundCone_mul hkg hS.1 hS_mul (wedgeFundCone_mul hkg hS.1 hS_mul hP0_mem hM) hP0_mem
    have hT_maps : ∀ x : W, T x ∈ V0 := fun x ↦ ⟨M (P0 x), rfl⟩
    have hT_range : LinearMap.range T.toLinearMap = V0 := by
      have hle : LinearMap.range T.toLinearMap ≤ V0 := by
        rintro _ ⟨x, rfl⟩; exact hT_maps x
      have hge : r ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) :=
        not_lt.mp fun hlt ↦ hne (hr_min T hT_mem hlt)
      exact Submodule.eq_of_le_of_finrank_le hle (hV0_dim.symm ▸ hge)
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let u : V0 := eV.symm v
    have hu_ne : u ≠ 0 := fun hz ↦ hv_ne (by simpa [u] using congrArg eV hz)
    have hTu0 : T u.1 = 0 := by
      have h1 := hopToMat_mulVec M u
      rw [LinearEquiv.apply_symm_apply, hv_mul] at h1
      have h2 : (⟨P0 (M u.1), ⟨M u.1, rfl⟩⟩ : V0) = 0 := eV.injective (by rw [h1, map_zero])
      have h3 : P0 (M u.1) = 0 := congrArg Subtype.val h2
      change P0 (M (P0 u.1)) = 0
      rwa [hP0_id u.1 u.2]
    let f : V0 →ₗ[ℝ] V0 := T.toLinearMap.restrict (fun x _ ↦ hT_maps x)
    have hf_surj : Function.Surjective f := by
      intro y
      have hy : y.1 ∈ LinearMap.range T.toLinearMap := hT_range.symm ▸ y.2
      obtain ⟨x, hx⟩ := hy
      refine ⟨⟨P0 x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      change (T * P0) x = y.1
      rw [hP0_right T (by
        dsimp only [T]
        calc P0 * (P0 * M * P0) * P0 = (P0 * P0) * M * (P0 * P0) := by simp only [mul_assoc]
          _ = P0 * M * P0 := by rw [hP0_sq])]
      exact hx
    have hf_inj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hf_surj
    exact hu_ne (hf_inj (by rw [map_zero]; exact Subtype.ext hTu0))
  let Kops : Set (W →L[ℝ] W) :=
    {T | T ∈ ℳ ∧ P0 * T * P0 = T ∧ |(opToMat T).det| = 1}
  have hP0_Kops : P0 ∈ Kops := by
    refine ⟨hP0_mem, ?_, ?_⟩
    · rw [hP0_sq, hP0_sq]
    · rw [hopToMat_P0, Matrix.det_one, abs_one]
  have hKops_mul : ∀ {T1 T2 : W →L[ℝ] W},
      T1 ∈ Kops → T2 ∈ Kops → T1 * T2 ∈ Kops := by
    intro T1 T2 ⟨h1m, h1s, h1d⟩ ⟨h2m, h2s, h2d⟩
    refine ⟨wedgeFundCone_mul hkg hS.1 hS_mul h1m h2m, ?_, ?_⟩
    · calc P0 * (T1 * T2) * P0 = (P0 * T1) * (T2 * P0) := by simp only [mul_assoc]
        _ = T1 * T2 := by rw [hP0_left T1 h1s, hP0_right T2 h2s]
    · have hmat : opToMat (T1 * T2) = opToMat T1 * opToMat T2 := by
        rw [← hopToMat_mul, hP0_right T1 h1s]
      rw [hmat, Matrix.det_mul, abs_mul, h1d, h2d, mul_one]
  have hKops_closed : IsClosed Kops := by
    have hc1 : IsClosed ℳ := wedgeFundCone_isClosed hkg S hS.1
    have hc2 : IsClosed {T : W →L[ℝ] W | P0 * T * P0 = T} :=
      isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_id
    have hc3 : IsClosed {T : W →L[ℝ] W | |(opToMat T).det| = 1} :=
      isClosed_eq (continuous_abs.comp (hopToMat_cont.matrix_det)) continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hKops_bdd : ∃ C : ℝ, ∀ T ∈ Kops, ‖T‖ ≤ C := by
    by_contra hunbdd
    push Not at hunbdd
    have hex : ∀ n : ℕ, ∃ T ∈ Kops, (n : ℝ) + 1 < ‖T‖ :=
      fun n ↦ hunbdd ((n : ℝ) + 1)
    choose T hT_mem hT_gt using hex
    have hT_pos : ∀ n, 0 < ‖T n‖ := fun n ↦ lt_trans (by positivity) (hT_gt n)
    let U : ℕ → W →L[ℝ] W := fun n ↦ (‖T n‖)⁻¹ • T n
    have hU_norm : ∀ n, ‖U n‖ = 1 := fun n ↦ by
      dsimp only [U]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hT_pos n)),
        inv_mul_cancel₀ (hT_pos n).ne']
    have hU_ball : ∀ n, U n ∈ Metric.closedBall (0 : W →L[ℝ] W) 1 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hU_norm n]
    obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : W →L[ℝ] W) 1).tendsto_subseq hU_ball
    have hL_mem : L ∈ ℳ := (wedgeFundCone_isClosed hkg S hS.1).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun m ↦
        wedgeFundCone_smul hkg hS.1 (inv_nonneg.mpr (norm_nonneg _)) (hT_mem (φ m)).1)
    have hL_sand : P0 * L * P0 = L := by
      have hclosed : IsClosed {M : W →L[ℝ] W | P0 * M * P0 = M} :=
        isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_id
      exact hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun m ↦ by
        change P0 * U (φ m) * P0 = U (φ m)
        dsimp only [U]
        rw [mul_smul_comm, smul_mul_assoc, (hT_mem (φ m)).2.1])
    have hL_norm : ‖L‖ = 1 := by
      have hlim : Tendsto (fun m ↦ ‖U (φ m)‖) atTop (𝓝 ‖L‖) := hφ_lim.norm
      simp_rw [hU_norm] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hL_norm; norm_num at hL_norm
    have hL_det_ne : (opToMat L).det ≠ 0 := hdet_ne_of_ne_zero L hL_mem (hL_sand.symm ▸ hL_ne)
    have hdet_lim : Tendsto (fun m ↦ |(opToMat (U (φ m))).det|) atTop (𝓝 |(opToMat L).det|) :=
      (continuous_abs.comp hopToMat_cont.matrix_det).tendsto L |>.comp hφ_lim
    have hdet_val : ∀ m, |(opToMat (U (φ m))).det| = (‖T (φ m)‖)⁻¹ ^ r := fun m ↦ by
      dsimp only [U]
      rw [hopToMat_smul, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), (hT_mem (φ m)).2.2, mul_one]
    have hdet_zero : Tendsto (fun m ↦ |(opToMat (U (φ m))).det|) atTop (𝓝 0) := by
      simp_rw [hdet_val]
      have hle : ∀ m, (‖T (φ m)‖)⁻¹ ^ r ≤ ((m : ℝ) + 1)⁻¹ := fun m ↦ by
        have hm1 : (m : ℝ) + 1 ≤ ‖T (φ m)‖ :=
          le_trans (by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le m))
            (hT_gt (φ m)).le
        have hinv1 : (‖T (φ m)‖)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) hm1
        have hinv_le1 : (‖T (φ m)‖)⁻¹ ≤ 1 :=
          le_trans hinv1 (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        exact le_trans (pow_le_of_le_one (inv_nonneg.mpr (norm_nonneg _)) hinv_le1
          (by omega : r ≠ 0)) hinv1
      exact squeeze_zero (fun m ↦ by positivity) hle
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hdet_eq0 : |(opToMat L).det| = 0 := tendsto_nhds_unique hdet_lim hdet_zero
    exact hL_det_ne (abs_eq_zero.mp hdet_eq0)
  obtain ⟨C, hC⟩ := hKops_bdd
  have hKops_compact : IsCompact Kops :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : W →L[ℝ] W) C) hKops_closed
      fun T hT ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC T hT
  have hKops_inv : ∀ T ∈ Kops, ∃ S_inv ∈ Kops, T * S_inv = P0 ∧ S_inv * T = P0 := by
    intro T hT
    have hpow : ∀ n : ℕ, T ^ (n + 1) ∈ Kops := fun n ↦ by
      induction n with
      | zero => simpa using hT
      | succ n ih => rw [pow_succ']; exact hKops_mul hT ih
    obtain ⟨Z, hZ_mem, φ, hφ_mono, hφ_lim⟩ := hKops_compact.tendsto_subseq hpow
    let e : ℕ → ℕ := fun n ↦ φ (n + 2) - φ n - 2
    have he_eq : ∀ n, (e n + 1) + 1 + (φ n + 1) = φ (n + 2) + 1 := fun n ↦ by
      have h1 : φ n < φ (n + 1) := hφ_mono (Nat.lt_succ_self n)
      have h2 : φ (n + 1) < φ (n + 2) := hφ_mono (Nat.lt_succ_self (n + 1))
      dsimp only [e]; omega
    obtain ⟨S_inv, hS_inv_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hKops_compact.tendsto_subseq (fun n ↦ hpow (e n))
    have hSZ : S_inv * T * Z = Z := by
      have hlim1 : Tendsto (fun n ↦ T ^ (e (ψ n) + 1) * T * T ^ (φ (ψ n) + 1))
          atTop (𝓝 (S_inv * T * Z)) :=
        (hψ_lim.mul tendsto_const_nhds).mul (hφ_lim.comp hψ_mono.tendsto_atTop)
      have hlim2 : Tendsto (fun n ↦ T ^ (φ (ψ n + 2) + 1)) atTop (𝓝 Z) :=
        hφ_lim.comp (StrictMono.tendsto_atTop fun a b hab ↦ by
          have := hψ_mono hab; omega)
      have heq : ∀ n, T ^ (e (ψ n) + 1) * T * T ^ (φ (ψ n) + 1) = T ^ (φ (ψ n + 2) + 1) :=
        fun n ↦ by
          rw [← pow_succ, ← pow_add, he_eq (ψ n)]
      simp_rw [heq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    have hTSZ : T * S_inv * Z = Z := by
      have hlim1 : Tendsto (fun n ↦ T * T ^ (e (ψ n) + 1) * T ^ (φ (ψ n) + 1))
          atTop (𝓝 (T * S_inv * Z)) :=
        (tendsto_const_nhds.mul hψ_lim).mul (hφ_lim.comp hψ_mono.tendsto_atTop)
      have hlim2 : Tendsto (fun n ↦ T ^ (φ (ψ n + 2) + 1)) atTop (𝓝 Z) :=
        hφ_lim.comp (StrictMono.tendsto_atTop fun a b hab ↦ by
          have := hψ_mono hab; omega)
      have heq : ∀ n, T * T ^ (e (ψ n) + 1) * T ^ (φ (ψ n) + 1) = T ^ (φ (ψ n + 2) + 1) :=
        fun n ↦ by
          rw [← pow_succ', ← pow_add]
          congr 1
          have h1 := he_eq (ψ n)
          omega
      simp_rw [heq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    have hZ_unit : IsUnit (opToMat Z).det := isUnit_iff_ne_zero.mpr (by
      intro h0; have := hZ_mem.2.2; rw [h0, abs_zero] at this; norm_num at this)
    have hcancel : ∀ M ∈ Kops, M * Z = Z → M = P0 := fun M hM hMZ ↦ by
      have hmat : opToMat M * opToMat Z = opToMat Z := by
        rw [← hopToMat_mul, hP0_right M hM.2.1, hMZ]
      have hmat1 : opToMat M = 1 := by
        calc opToMat M = opToMat M * (opToMat Z * (opToMat Z)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hZ_unit, Matrix.mul_one]
          _ = (opToMat M * opToMat Z) * (opToMat Z)⁻¹ := by rw [Matrix.mul_assoc]
          _ = opToMat Z * (opToMat Z)⁻¹ := by rw [hmat]
          _ = 1 := Matrix.mul_nonsing_inv _ hZ_unit
      exact hopToMat_inj M P0 hM.2.1 hP0_Kops.2.1 (hmat1.trans hopToMat_P0.symm)
    exact ⟨S_inv, hS_inv_mem,
      hcancel (T * S_inv) (hKops_mul hT hS_inv_mem) hTSZ,
      hcancel (S_inv * T) (hKops_mul hS_inv_mem hT) hSZ⟩
  let Ksub := {T : W →L[ℝ] W // T ∈ Kops}
  let invK : Ksub → Ksub := fun a ↦
    ⟨Classical.choose (hKops_inv a.1 a.2), (Classical.choose_spec (hKops_inv a.1 a.2)).1⟩
  let instGrp : Group Ksub := {
    mul := fun a b ↦ ⟨a.1 * b.1, hKops_mul a.2 b.2⟩
    one := ⟨P0, hP0_Kops⟩
    inv := invK
    mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
    one_mul := fun a ↦ Subtype.ext (hP0_left a.1 a.2.2.1)
    mul_one := fun a ↦ Subtype.ext (hP0_right a.1 a.2.2.1)
    inv_mul_cancel := fun a ↦ Subtype.ext (Classical.choose_spec (hKops_inv a.1 a.2)).2.2
  }
  have instCompact : CompactSpace Ksub := isCompact_iff_compactSpace.mp hKops_compact
  have hmul_cont : Continuous (fun p : Ksub × Ksub ↦ instGrp.mul p.1 p.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _
  have hinv_cont : Continuous invK := by
    rw [continuous_iff_seqContinuous]
    intro u a hu
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε_pos, hfar⟩ := hnot
    have hex_step : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (invK (u n)) (invK a) := hfar
    let φ : ℕ → ℕ := Nat.rec
      (Classical.choose (hex_step 0))
      (fun _ prev ↦ Classical.choose (hex_step (prev + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex_step (φ n + 1))).1
    have hφ_far : ∀ n, ε ≤ dist (invK (u (φ n))) (invK a) := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hex_step 0)).2
      | succ m => exact (Classical.choose_spec (hex_step (φ m + 1))).2
    obtain ⟨b, _, ψ, hψ_mono, hψ_lim⟩ :=
      (@isCompact_univ Ksub _ instCompact).tendsto_subseq (fun n ↦ Set.mem_univ (invK (u (φ n))))
    have hprod_lim : Tendsto (fun n ↦ instGrp.mul (u (φ (ψ n))) (invK (u (φ (ψ n)))))
        atTop (𝓝 (instGrp.mul a b)) :=
      hmul_cont.tendsto (a, b) |>.comp
        ((hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop).prodMk_nhds hψ_lim)
    have hprod_one : ∀ n,
        instGrp.mul (u (φ (ψ n))) (invK (u (φ (ψ n)))) = instGrp.one := fun n ↦
      Subtype.ext (Classical.choose_spec (hKops_inv (u (φ (ψ n))).1 (u (φ (ψ n))).2)).2.1
    simp_rw [hprod_one] at hprod_lim
    have hab : instGrp.mul a b = instGrp.one :=
      tendsto_nhds_unique hprod_lim tendsto_const_nhds
    have hinv_a : instGrp.mul (invK a) a = instGrp.one :=
      Subtype.ext (Classical.choose_spec (hKops_inv a.1 a.2)).2.2
    have hb_eq : b = invK a := by
      calc b = instGrp.mul instGrp.one b := (instGrp.one_mul b).symm
        _ = instGrp.mul (instGrp.mul (invK a) a) b := by rw [hinv_a]
        _ = instGrp.mul (invK a) (instGrp.mul a b) := instGrp.mul_assoc _ _ _
        _ = instGrp.mul (invK a) instGrp.one := by rw [hab]
        _ = invK a := instGrp.mul_one _
    have hdist_lim : Tendsto (fun n ↦ dist (invK (u (φ (ψ n)))) (invK a)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ dist (invK (u (φ (ψ n)))) (invK a))
          atTop (𝓝 (dist b (invK a))) :=
        (continuous_id.dist continuous_const).tendsto b |>.comp hψ_lim
      rwa [hb_eq, dist_self] at h1
    have hle : ε ≤ 0 := ge_of_tendsto' hdist_lim (fun n ↦ hφ_far (ψ n))
    linarith
  let instTopGrp : @IsTopologicalGroup Ksub _ instGrp :=
    @IsTopologicalGroup.mk Ksub _ instGrp
      (@ContinuousMul.mk Ksub _ instGrp.toMul hmul_cont)
      (@ContinuousInv.mk Ksub _ instGrp.toInv hinv_cont)
  let emb : Ksub → Matrix (Fin r) (Fin r) ℝ := fun a ↦ opToMat a.1
  have hemb_one : emb instGrp.one = 1 := hopToMat_P0
  have hemb_mul : ∀ x y : Ksub, emb (instGrp.mul x y) = emb x * emb y := fun x y ↦ by
    change opToMat (x.1 * y.1) = opToMat x.1 * opToMat y.1
    rw [← hopToMat_mul, hP0_right x.1 x.2.2.1]
  have hemb_cont : Continuous emb := hopToMat_cont.comp continuous_subtype_val
  obtain ⟨Q, hQ_sym, hQ_pos, hQ_inv⟩ :=
    @exists_invariant_posDef_of_compact_group r Ksub instGrp inferInstance instTopGrp
      instCompact inferInstance inferInstance emb hemb_one hemb_mul hemb_cont
  refine ⟨Q, hQ_sym, hQ_pos, fun A hAS i j ↦ ?_⟩
  let Aop := wedgeFundCLM hkg A (hS.1 A hAS)
  by_cases hzero : P0 * Aop * P0 = 0
  · have hmat0 : opToMat Aop = 0 := by
      rw [← hopToMat_sandwich Aop, hzero]
      ext a b
      change eV ⟨P0 0, _⟩ a = 0
      have hsub : (⟨P0 0, ⟨0, rfl⟩⟩ : V0) = 0 := Subtype.ext (map_zero P0)
      rw [hsub, map_zero, Pi.zero_apply]
    have hr_ne : r ≠ 0 := by omega
    have hdet0 : (opToMat Aop).det = 0 := by
      have _ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
      rw [hmat0]
      exact Matrix.det_zero
    rw [hdet0, hmat0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply, zero_pow hr_ne,
      zero_pow two_ne_zero, zero_mul]
  · have hdet_ne : (opToMat Aop).det ≠ 0 :=
      hdet_ne_of_ne_zero Aop (wedgeFundCone_mem hkg hS.1 hAS) hzero
    let d : ℝ := |(opToMat Aop).det|
    have hd_pos : 0 < d := abs_pos.mpr hdet_ne
    let t : ℝ := d ^ ((1 : ℝ) / r)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hd_pos _
    have ht_pow : t ^ r = d := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : (1 : ℝ) / r * (r : ℝ) = 1 := by field_simp [hr_ne]
      rw [hexp, Real.rpow_one]
    let T : W →L[ℝ] W := t⁻¹ • (P0 * Aop * P0)
    have hT_Kops : T ∈ Kops := by
      refine ⟨wedgeFundCone_smul hkg hS.1 (inv_nonneg.mpr ht_pos.le)
        (wedgeFundCone_mul hkg hS.1 hS_mul
          (wedgeFundCone_mul hkg hS.1 hS_mul hP0_mem (wedgeFundCone_mem hkg hS.1 hAS)) hP0_mem),
        ?_, ?_⟩
      · dsimp only [T]
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        calc P0 * (P0 * Aop * P0) * P0 = (P0 * P0) * Aop * (P0 * P0) := by simp only [mul_assoc]
          _ = P0 * Aop * P0 := by rw [hP0_sq]
      · dsimp only [T]
        rw [hopToMat_smul, hopToMat_sandwich, Matrix.det_smul, Fintype.card_fin, abs_mul,
          abs_pow, abs_of_pos (inv_pos.mpr ht_pos), inv_pow, ht_pow]
        exact inv_mul_cancel₀ hd_pos.ne'
    have hA_eq : opToMat Aop = t • opToMat T := by
      dsimp only [T]
      rw [hopToMat_smul, hopToMat_sandwich, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    have hT_inv : opToMat T * Q * (opToMat T)ᵀ = Q := hQ_inv ⟨T, hT_Kops⟩
    have hA_conj : opToMat Aop * Q * (opToMat Aop)ᵀ = (t ^ 2) • Q := by
      rw [hA_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hT_inv, sq]
    rw [hA_conj, Matrix.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul,
      ht_pow]
    dsimp only [d]
    rw [sq_abs]

/-- **Rank-One Idempotent in `wedgeFundCone`**: for any `1 ≤ k ≤ g` and any Zariski-dense
subsemigroup `S ⊆ Sp(2g, ℝ)`, the closed cone `wedgeFundCone` contains a rank-one idempotent
`P0 = P0 * P0`. -/
theorem exists_rankOne_idempotent_mem_closure_wedgeFund {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS : IsZariskiDenseInSp g S)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    ∃ P0 : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg,
      P0 ∈ wedgeFundCone hkg S hS.1 ∧
      P0 * P0 = P0 ∧
      Module.finrank ℝ (LinearMap.range P0.toLinearMap) = 1 := by
  classical
  obtain ⟨r, P0, hr_pos, hP0_mem, hP0_sq, hP0_rk, hr_min⟩ :=
    exists_minimal_rank_idempotent_wedgeFund hk1 hkg hS hS_mul
  let W := wedgeFund g k hkg
  let V0 : Submodule ℝ W := LinearMap.range P0.toLinearMap
  let eV : V0 ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.ofFinrankEq V0 (Fin r → ℝ) (by rw [hP0_rk, Module.finrank_fin_fun])
  let bV : Fin r → W := fun j ↦ (eV.symm (Pi.single j 1)).1
  let opToMat : (W →L[ℝ] W) → Matrix (Fin r) (Fin r) ℝ :=
    fun M ↦ Matrix.of fun i j ↦ eV ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ i
  obtain ⟨Q, _, hQ_pos, hQ_S⟩ := exists_compressed_posDef_of_minimal_idempotent hkg hS hS_mul P0
    hr_pos hP0_mem hP0_sq eV hr_min
  have hr_eq : r = 1 := by
    by_contra hr_ne
    have hr_ge2 : 2 ≤ r := by omega
    let coordFun : Fin r → (W →L[ℝ] ℝ) := fun i ↦
      ((LinearMap.proj i).comp (eV.toLinearMap.comp
        (P0.toLinearMap.codRestrict V0 fun w ↦ ⟨w, rfl⟩))).toContinuousLinearMap
    let uVec : Fin r → W := fun i ↦ (InnerProductSpace.toDual ℝ W).symm (coordFun i)
    have hop_inner : ∀ (M : W →L[ℝ] W) (i j : Fin r),
        opToMat M i j = ⟪uVec i, M (bV j)⟫_ℝ := fun M i j ↦ by
      have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (y := coordFun i)
        (x := M (bV j))
      exact hdual.symm
    let Mpoly : Matrix (Fin r) (Fin r) (SympPoly g) :=
      Matrix.of fun i j ↦ wedgeInnerPoly hkg (uVec i) (bV j)
    have heval_Mpoly : ∀ (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hA : IsSympMat g A)
        (i j : Fin r), evalMat (Mpoly i j) A = opToMat (wedgeFundCLM hkg A hA) i j :=
      fun A hA i j ↦ by
        rw [hop_inner]
        exact evalMat_wedgeInnerPoly hkg (uVec i) (bV j) hA
    have hQ_Sp : ∀ (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hA : IsSympMat g A)
        (i j : Fin r),
        ((opToMat (wedgeFundCLM hkg A hA) * Q *
          (opToMat (wedgeFundCLM hkg A hA))ᵀ) i j) ^ r =
        ((opToMat (wedgeFundCLM hkg A hA)).det) ^ 2 * (Q i j) ^ r := by
      intro A hA i j
      let Qpoly : Matrix (Fin r) (Fin r) (SympPoly g) := Q.map MvPolynomial.C
      let Ppoly : SympPoly g :=
        ((Mpoly * Qpoly * Mpolyᵀ) i j) ^ r - (Mpoly.det) ^ 2 * MvPolynomial.C ((Q i j) ^ r)
      have heval_P : ∀ (B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hB : IsSympMat g B),
          evalMat Ppoly B =
            ((opToMat (wedgeFundCLM hkg B hB) * Q *
              (opToMat (wedgeFundCLM hkg B hB))ᵀ) i j) ^ r -
            ((opToMat (wedgeFundCLM hkg B hB)).det) ^ 2 * (Q i j) ^ r := fun B hB ↦ by
        let φ : SympPoly g →+* ℝ := MvPolynomial.eval (fun p ↦ B p.1 p.2)
        have hMmap : Mpoly.map φ = opToMat (wedgeFundCLM hkg B hB) := by
          ext a b; exact heval_Mpoly B hB a b
        have hQmap : Qpoly.map φ = Q := by
          ext a b; simp [Qpoly, φ]
        have hdet : φ Mpoly.det = (opToMat (wedgeFundCLM hkg B hB)).det :=
          (RingHom.map_det φ Mpoly).trans (congrArg Matrix.det hMmap)
        have hconj : φ ((Mpoly * Qpoly * Mpolyᵀ) i j) =
            (opToMat (wedgeFundCLM hkg B hB) * Q *
              (opToMat (wedgeFundCLM hkg B hB))ᵀ) i j := by
          have hMt : Mpolyᵀ.map φ = (opToMat (wedgeFundCLM hkg B hB))ᵀ := by
            ext a b; exact heval_Mpoly B hB b a
          have hm : (Mpoly * Qpoly * Mpolyᵀ).map φ =
              opToMat (wedgeFundCLM hkg B hB) * Q * (opToMat (wedgeFundCLM hkg B hB))ᵀ := by
            rw [Matrix.map_mul, Matrix.map_mul, hMmap, hQmap, hMt]
          exact congrFun (congrFun hm i) j
        change φ Ppoly = _
        dsimp only [Ppoly]
        rw [map_sub, map_pow, map_mul, map_pow, hconj, hdet]
        simp [φ]
      have hvan_S : ∀ B ∈ S, evalMat Ppoly B = 0 := fun B hBS ↦ by
        rw [heval_P B (hS.1 B hBS), hQ_S B hBS i j, sub_self]
      have hvan := hS.2 Ppoly hvan_S A hA
      rw [heval_P A hA] at hvan
      exact sub_eq_zero.mp hvan
    let e0 : W := ⟨wedgeBasis g k (topWedgeIdx g k hkg), topWedgeBasis_mem_wedgeFund hkg⟩
    let projTop : W →L[ℝ] W :=
      ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W e0) e0
    obtain ⟨D, hD, s, hs_pos, hD_lim⟩ := exists_diag_rankOne_limit hkg
    have he0_ne : e0 ≠ 0 := by
      intro hz
      have h1 : ‖e0.1‖ = 1 := (wedgeBasis g k).orthonormal.1 (topWedgeIdx g k hkg)
      have h2 : e0.1 = 0 := congrArg Subtype.val hz
      rw [h2, norm_zero] at h1; norm_num at h1
    let j0 : Fin r := ⟨0, by omega⟩
    have hbV0_ne : bV j0 ≠ 0 := by
      intro hz
      have hsub : eV.symm (Pi.single j0 1) = 0 := Subtype.ext hz
      have h1 : (Pi.single j0 (1 : ℝ) : Fin r → ℝ) = 0 := by
        simpa using congrArg eV hsub
      have h2 := congrFun h1 j0
      simp at h2
    obtain ⟨C, hCS, hC_inner⟩ := exists_mem_inner_ne_zero hk1 hkg hS hbV0_ne he0_ne
    have hP0_adj_ne : P0.adjoint (bV j0) ≠ 0 := by
      intro hz
      have h1 : ⟪P0.adjoint (bV j0), bV j0⟫_ℝ = 0 := by rw [hz, inner_zero_left]
      rw [ContinuousLinearMap.adjoint_inner_left] at h1
      have hP0b : P0 (bV j0) = bV j0 := by
        have hmem : bV j0 ∈ V0 := (eV.symm (Pi.single j0 1)).2
        obtain ⟨x, hx⟩ := hmem
        have hxp : P0 x = bV j0 := hx
        rw [← hxp]
        change (P0 * P0) x = P0 x
        rw [hP0_sq]
      rw [hP0b] at h1
      exact hbV0_ne (inner_self_eq_zero.mp h1)
    obtain ⟨B, hBS, hB_inner⟩ := exists_mem_inner_ne_zero hk1 hkg hS he0_ne hP0_adj_ne
    let Bop := wedgeFundCLM hkg B (hS.1 B hBS)
    let Cop := wedgeFundCLM hkg C (hS.1 C hCS)
    let L : W →L[ℝ] W := Bop * projTop * Cop
    have hL_lim : Tendsto
        (fun n ↦ s n • wedgeFundCLM hkg (B * D n * C)
          (isSympMat_mul (isSympMat_mul (hS.1 B hBS) (hD n)) (hS.1 C hCS)))
        atTop (𝓝 L) := by
      have heq : ∀ n,
          s n • wedgeFundCLM hkg (B * D n * C)
            (isSympMat_mul (isSympMat_mul (hS.1 B hBS) (hD n)) (hS.1 C hCS)) =
          Bop * (s n • wedgeFundCLM hkg (D n) (hD n)) * Cop := fun n ↦ by
        rw [wedgeFundCLM_mul hkg (isSympMat_mul (hS.1 B hBS) (hD n)) (hS.1 C hCS),
          wedgeFundCLM_mul hkg (hS.1 B hBS) (hD n), mul_smul_comm, smul_mul_assoc]
      simp_rw [heq]
      exact (tendsto_const_nhds.mul hD_lim).mul tendsto_const_nhds
    have hopToMat_cont : Continuous opToMat := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have heV_cont : Continuous (fun u : V0 ↦ eV u i) :=
        (continuous_apply i).comp eV.toLinearMap.continuous_of_finiteDimensional
      have hmap_cont :
          Continuous (fun M : W →L[ℝ] W ↦ (⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ : V0)) :=
        Continuous.subtype_mk
          (P0.continuous.comp (ContinuousLinearMap.apply ℝ W (bV j)).continuous) _
      exact heV_cont.comp hmap_cont
    have hopToMat_smul : ∀ (c : ℝ) (M : W →L[ℝ] W),
        opToMat (c • M) = c • opToMat M := fun c M ↦ by
      ext i j
      change eV ⟨P0 (c • M (bV j)), _⟩ i = c * eV ⟨P0 (M (bV j)), _⟩ i
      have hsub : (⟨P0 (c • M (bV j)), ⟨c • M (bV j), rfl⟩⟩ : V0) =
          c • ⟨P0 (M (bV j)), ⟨M (bV j), rfl⟩⟩ := Subtype.ext (map_smul P0 c (M (bV j)))
      rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul]
    have hL_id : ∀ i j : Fin r,
        ((opToMat L * Q * (opToMat L)ᵀ) i j) ^ r = ((opToMat L).det) ^ 2 * (Q i j) ^ r := by
      intro i j
      let seq : ℕ → W →L[ℝ] W := fun n ↦
        s n • wedgeFundCLM hkg (B * D n * C)
          (isSympMat_mul (isSympMat_mul (hS.1 B hBS) (hD n)) (hS.1 C hCS))
      have hseq_eq : ∀ n,
          ((opToMat (seq n) * Q * (opToMat (seq n))ᵀ) i j) ^ r =
          ((opToMat (seq n)).det) ^ 2 * (Q i j) ^ r := fun n ↦ by
        dsimp only [seq]
        have hBDC : IsSympMat g (B * D n * C) :=
          isSympMat_mul (isSympMat_mul (hS.1 B hBS) (hD n)) (hS.1 C hCS)
        rw [hopToMat_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul, mul_pow,
          Matrix.det_smul, Fintype.card_fin, mul_pow, mul_assoc, hQ_Sp (B * D n * C) hBDC i j]
        ring
      have hmat_lim : Tendsto (fun n ↦ opToMat (seq n)) atTop (𝓝 (opToMat L)) :=
        hopToMat_cont.tendsto L |>.comp hL_lim
      have hlhs : Tendsto (fun n ↦ ((opToMat (seq n) * Q * (opToMat (seq n))ᵀ) i j) ^ r)
          atTop (𝓝 (((opToMat L * Q * (opToMat L)ᵀ) i j) ^ r)) := by
        have hc : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦
            ((M * Q * Mᵀ) i j) ^ r) :=
          (((continuous_apply j).comp ((continuous_apply i).comp
            ((continuous_id.matrix_mul continuous_const).matrix_mul
              continuous_id.matrix_transpose))).pow r)
        exact hc.tendsto _ |>.comp hmat_lim
      have hrhs : Tendsto (fun n ↦ ((opToMat (seq n)).det) ^ 2 * (Q i j) ^ r)
          atTop (𝓝 (((opToMat L).det) ^ 2 * (Q i j) ^ r)) := by
        have hc : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ (M.det) ^ 2 * (Q i j) ^ r) :=
          (continuous_id.matrix_det.pow 2).mul continuous_const
        exact hc.tendsto _ |>.comp hmat_lim
      simp_rw [hseq_eq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    let a : Fin r → ℝ := eV ⟨P0 (Bop e0), ⟨Bop e0, rfl⟩⟩
    let b : Fin r → ℝ := fun j ↦ ⟪e0, Cop (bV j)⟫_ℝ
    have hL_outer : ∀ i j : Fin r, opToMat L i j = a i * b j := fun i j ↦ by
      change eV ⟨P0 (Bop (projTop (Cop (bV j)))), _⟩ i = a i * b j
      have hproj : projTop (Cop (bV j)) = b j • e0 := rfl
      have hsub : (⟨P0 (Bop (projTop (Cop (bV j)))),
          ⟨Bop (projTop (Cop (bV j))), rfl⟩⟩ : V0) =
          b j • ⟨P0 (Bop e0), ⟨Bop e0, rfl⟩⟩ := by
        apply Subtype.ext
        change P0 (Bop (projTop (Cop (bV j)))) = b j • P0 (Bop e0)
        rw [hproj, map_smul, map_smul]
      rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hL_det0 : (opToMat L).det = 0 := by
      let i0 : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h ↦ by
        have := congrArg Fin.val h; norm_num [i0, i1] at this
      by_cases hb0 : b i0 = 0
      · refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Pi.single i0 1, ?_, ?_⟩
        · intro hz; have := congrFun hz i0; simp at this
        · ext i
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
          rw [hL_outer i i0, hb0, mul_zero]
      · let v : Fin r → ℝ := b i1 • Pi.single i0 1 - b i0 • Pi.single i1 1
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩
        · intro hz
          have hv1 := congrFun hz i1
          simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            Pi.zero_apply, hi01.symm, ↓reduceIte, mul_zero, mul_one, zero_sub, neg_eq_zero] at hv1
          exact hb0 hv1
        · ext i
          simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply]
          have hsum : ∑ k : Fin r, opToMat L i k *
              (b i1 * Pi.single (M := fun _ ↦ ℝ) i0 1 k -
                b i0 * Pi.single (M := fun _ ↦ ℝ) i1 1 k) =
              opToMat L i i0 * b i1 - opToMat L i i1 * b i0 := by
            simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum, hL_outer i i0, hL_outer i i1]; ring
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h0 : (⟨P0 (Bop e0), ⟨Bop e0, rfl⟩⟩ : V0) = 0 :=
        eV.injective (by rw [map_zero]; exact ha0)
      have hval : P0 (Bop e0) = 0 := congrArg Subtype.val h0
      have h1 : ⟪P0.adjoint (bV j0), Bop e0⟫_ℝ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hval, inner_zero_right]
      exact hB_inner h1
    have hex_i0 : ∃ i0 : Fin r, a i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    obtain ⟨i0, hi0⟩ := hex_i0
    let row : Fin r → ℝ := fun j ↦ opToMat L i0 j
    have hrow_ne : row ≠ 0 := by
      intro h0
      have h1 : opToMat L i0 j0 = 0 := congrFun h0 j0
      rw [hL_outer i0 j0] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact hi0 h
      · exact hC_inner h
    have hpos : 0 < dotProduct row (Q *ᵥ row) := hQ_pos row hrow_ne
    have hdot_eq : dotProduct row (Q *ᵥ row) = (opToMat L * Q * (opToMat L)ᵀ) i0 i0 := by
      simp only [row, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hzero_pow : ((opToMat L * Q * (opToMat L)ᵀ) i0 i0) ^ r = 0 := by
      rw [hL_id i0 i0, hL_det0, zero_pow two_ne_zero, zero_mul]
    have hzero_val : (opToMat L * Q * (opToMat L)ᵀ) i0 i0 = 0 :=
      eq_zero_of_pow_eq_zero hzero_pow
    linarith
  exact ⟨P0, hP0_mem, hP0_sq, hP0_rk.trans hr_eq⟩

end RankOneIdempotent

/-! ### 2. Perturbation of Rank-One Idempotents and Strict Proximality -/

section StrictProximality

/-- Perturbation of a rank-one idempotent `P x = ⟪b, x⟫_ℝ • a` (`⟪b, a⟫_ℝ = 1`): any
operator `T` with `‖T - P‖ ≤ 1 / (16 * K ^ 2)` (`K = (‖a‖ + 1) * (‖b‖ + 1)`) admits an
eigenvector `v` near `a` with `⟪b, v⟫_ℝ = 1` and real eigenvalue `μ` near `1`. -/
private lemma exists_eigenvector_near_rankOne_idempotent
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {a b : W} (hba : ⟪b, a⟫_ℝ = 1)
    {T : W →L[ℝ] W}
    (hclose : ‖T - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b) a‖ ≤
      1 / (16 * ((‖a‖ + 1) * (‖b‖ + 1)) ^ 2)) :
    ∃ (v : W) (μ : ℝ),
      T v = μ • v ∧ ⟪b, v⟫_ℝ = 1 ∧
      ‖v - a‖ ≤ 4 * ((‖a‖ + 1) * (‖b‖ + 1)) ^ 2 *
        ‖T - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b) a‖ ∧
      |μ - 1| ≤ 2 * ((‖a‖ + 1) * (‖b‖ + 1)) *
        ‖T - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b) a‖ := by
  let P : W →L[ℝ] W := ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b) a
  let E : W →L[ℝ] W := T - P
  let ε : ℝ := ‖E‖
  let K : ℝ := (‖a‖ + 1) * (‖b‖ + 1)
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have ha1_le_K : ‖a‖ + 1 ≤ K := by
    dsimp only [K]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hb1_le_K : ‖b‖ + 1 ≤ K := by
    dsimp only [K]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have ha_le_K : ‖a‖ ≤ K := by linarith
  have hb_le_K : ‖b‖ ≤ K := by linarith
  have hε_nonneg : 0 ≤ ε := norm_nonneg E
  have hε_le : ε ≤ 1 / (16 * K ^ 2) := hclose
  have hK2_ε_le : K ^ 2 * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le (sq_nonneg K)
    have h2 : K ^ 2 * (1 / (16 * K ^ 2)) = 1 / 16 := by field_simp [hK_pos.ne']
    linarith
  have hK_ε_le : K * ε ≤ 1 / 16 := by
    have h1 : K * ε ≤ K ^ 2 * ε := by
      have : K ≤ K ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hε_nonneg
    linarith
  let r0 : ℝ := 4 * K ^ 2 * ε
  have hr0_nonneg : 0 ≤ r0 := by positivity
  have hr0_le : r0 ≤ 1 / 4 := by dsimp only [r0]; linarith
  let B : Set W := {v : W | ⟪b, v⟫_ℝ = 1 ∧ ‖v - a‖ ≤ r0}
  have hB_closed : IsClosed B := by
    have hc1 : IsClosed {v : W | ⟪b, v⟫_ℝ = 1} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hc2 : IsClosed {v : W | ‖v - a‖ ≤ r0} :=
      isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    exact hc1.inter hc2
  have ha_mem : a ∈ B := ⟨hba, by rw [sub_self, norm_zero]; exact hr0_nonneg⟩
  have hP_eq : ∀ v ∈ B, P v = a := fun v hv ↦ by
    change ⟪b, v⟫_ℝ • a = a
    rw [hv.1, one_smul]
  have hT_eq : ∀ v ∈ B, T v = a + E v := fun v hv ↦ by
    have h1 : E v = T v - P v := rfl
    rw [hP_eq v hv] at h1
    exact eq_add_of_sub_eq' h1.symm
  have hnorm_v : ∀ v ∈ B, ‖v‖ ≤ ‖a‖ + 1 := fun v hv ↦ by
    have h1 : ‖v‖ ≤ ‖v - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (v - a) a
    linarith [hv.2]
  have hinner_E : ∀ v ∈ B, |⟪b, E v⟫_ℝ| ≤ K * ε := fun v hv ↦ by
    have h1 : |⟪b, E v⟫_ℝ| ≤ ‖b‖ * ‖E v‖ := abs_real_inner_le_norm b (E v)
    have h2 : ‖E v‖ ≤ ε * ‖v‖ := E.le_opNorm v
    have h3 : ‖E v‖ ≤ ε * (‖a‖ + 1) :=
      le_trans h2 (mul_le_mul_of_nonneg_left (hnorm_v v hv) hε_nonneg)
    have h4 : ‖b‖ * ‖E v‖ ≤ ‖b‖ * (ε * (‖a‖ + 1)) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg b)
    have h5 : ‖b‖ * (‖a‖ + 1) ≤ K := by
      dsimp only [K]; nlinarith [norm_nonneg a, norm_nonneg b]
    have h6 : ‖b‖ * (ε * (‖a‖ + 1)) = (‖b‖ * (‖a‖ + 1)) * ε := by ring
    exact le_trans h1
      (le_trans h4 (by rw [h6]; exact mul_le_mul_of_nonneg_right h5 hε_nonneg))
  have hinner_T : ∀ v ∈ B, ⟪b, T v⟫_ℝ = 1 + ⟪b, E v⟫_ℝ := fun v hv ↦ by
    rw [hT_eq v hv, inner_add_right, hba]
  have hinner_ge : ∀ v ∈ B, (1 / 2 : ℝ) ≤ ⟪b, T v⟫_ℝ := fun v hv ↦ by
    have h1 := (abs_le.mp (hinner_E v hv)).1
    rw [hinner_T v hv]
    linarith
  have hinner_pos : ∀ v ∈ B, 0 < ⟪b, T v⟫_ℝ := fun v hv ↦ by linarith [hinner_ge v hv]
  let f : W → W := fun v ↦ (⟪b, T v⟫_ℝ)⁻¹ • T v
  have hmaps : Set.MapsTo f B B := by
    intro v hv
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      rw [real_inner_smul_right, inv_mul_cancel₀ (hinner_pos v hv).ne']
    · have hdiff : f v - a = (⟪b, T v⟫_ℝ)⁻¹ • (E v - ⟪b, E v⟫_ℝ • a) := by
        have h1 : a = (⟪b, T v⟫_ℝ)⁻¹ • (⟪b, T v⟫_ℝ • a) := by
          rw [smul_smul, inv_mul_cancel₀ (hinner_pos v hv).ne', one_smul]
        have h2 : f v - a = (⟪b, T v⟫_ℝ)⁻¹ • (T v - ⟪b, T v⟫_ℝ • a) := by
          dsimp only [f]
          conv_lhs => rw [h1]
          rw [← smul_sub]
        rw [h2]
        congr 1
        rw [hinner_T v hv, hT_eq v hv, add_smul, one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hinner_pos v hv))]
      have hinv_le : (⟪b, T v⟫_ℝ)⁻¹ ≤ 2 := by
        have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hinner_ge v hv)
        norm_num at h1; exact h1
      have hEv_le : ‖E v‖ ≤ K * ε := by
        have h1 : ‖E v‖ ≤ ε * ‖v‖ := E.le_opNorm v
        have h2 : ε * ‖v‖ ≤ ε * K :=
          mul_le_mul_of_nonneg_left (le_trans (hnorm_v v hv) ha1_le_K) hε_nonneg
        linarith
      have hnum_le : ‖E v - ⟪b, E v⟫_ℝ • a‖ ≤ 2 * K ^ 2 * ε := by
        have htri : ‖E v - ⟪b, E v⟫_ℝ • a‖ ≤
            ‖E v‖ + ‖⟪b, E v⟫_ℝ • a‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at htri
        have hterm1 : K * ε ≤ K ^ 2 * ε :=
          mul_le_mul_of_nonneg_right (by nlinarith) hε_nonneg
        have hterm2 : |⟪b, E v⟫_ℝ| * ‖a‖ ≤ (K * ε) * K :=
          mul_le_mul (hinner_E v hv) ha_le_K (norm_nonneg a) (by positivity)
        have hterm2' : (K * ε) * K = K ^ 2 * ε := by ring
        linarith
      have hprod := mul_le_mul hinv_le hnum_le (norm_nonneg _) (by norm_num)
      dsimp only [r0]; linarith
  have hcontract : ContractingWith (1 / 2 : NNReal) (hmaps.restrict f B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (f x.1) (f y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    let α := ⟪b, T x.1⟫_ℝ
    let β := ⟪b, T y.1⟫_ℝ
    have hα_ge : (1 / 2 : ℝ) ≤ α := hinner_ge x.1 x.2
    have hβ_ge : (1 / 2 : ℝ) ≤ β := hinner_ge y.1 y.2
    have hα_pos : 0 < α := hinner_pos x.1 x.2
    have hβ_pos : 0 < β := hinner_pos y.1 y.2
    have hTdiff : T x.1 - T y.1 = E (x.1 - y.1) := by
      rw [hT_eq x.1 x.2, hT_eq y.1 y.2, map_sub]; abel
    have hαβ_diff : β - α = -⟪b, E (x.1 - y.1)⟫_ℝ := by
      dsimp only [α, β]
      rw [← inner_sub_right, ← neg_sub (T x.1), inner_neg_right, hTdiff]
    have hαβ_abs : |β - α| ≤ K * ε * ‖x.1 - y.1‖ := by
      rw [hαβ_diff, abs_neg]
      have h1 : |⟪b, E (x.1 - y.1)⟫_ℝ| ≤ ‖b‖ * ‖E (x.1 - y.1)‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖E (x.1 - y.1)‖ ≤ ε * ‖x.1 - y.1‖ := E.le_opNorm _
      have h3 : ‖b‖ * ‖E (x.1 - y.1)‖ ≤ K * (ε * ‖x.1 - y.1‖) :=
        mul_le_mul hb_le_K h2 (norm_nonneg _) hK_pos.le
      linarith
    have hsplit : f x.1 - f y.1 =
        α⁻¹ • E (x.1 - y.1) + ((β - α) / (α * β)) • T y.1 := by
      dsimp only [f, α, β]
      have hcoef : α⁻¹ - β⁻¹ = (β - α) / (α * β) := by
        field_simp [hα_pos.ne', hβ_pos.ne']
      rw [← hcoef, sub_smul, ← hTdiff, smul_sub]
      abel
    rw [hsplit]
    have htri := norm_add_le (α⁻¹ • E (x.1 - y.1)) (((β - α) / (α * β)) • T y.1)
    have hinvα : α⁻¹ ≤ 2 := by
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hα_ge; norm_num at h1; exact h1
    have hterm1 : ‖α⁻¹ • E (x.1 - y.1)‖ ≤ 2 * ε * ‖x.1 - y.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
      have h1 := mul_le_mul hinvα (E.le_opNorm (x.1 - y.1)) (norm_nonneg _) (by norm_num)
      linarith
    have hTy_norm : ‖T y.1‖ ≤ K := by
      rw [hT_eq y.1 y.2]
      have h1 := norm_add_le a (E y.1)
      have h2 : ‖E y.1‖ ≤ ε * K :=
        le_trans (E.le_opNorm y.1)
          (mul_le_mul_of_nonneg_left (le_trans (hnorm_v y.1 y.2) ha1_le_K) hε_nonneg)
      have h3 : ε * K ≤ 1 := by linarith
      linarith [ha1_le_K]
    have hcoef_le : |(β - α) / (α * β)| ≤ 4 * K * ε * ‖x.1 - y.1‖ := by
      rw [abs_div, abs_of_pos (mul_pos hα_pos hβ_pos)]
      have hαβ_ge : (1 / 4 : ℝ) ≤ α * β := by nlinarith
      have hinv : (α * β)⁻¹ ≤ 4 :=
        le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hαβ_ge) (by norm_num)
      rw [div_eq_mul_inv]
      have h1 := mul_le_mul hαβ_abs hinv (inv_nonneg.mpr (mul_pos hα_pos hβ_pos).le)
        (by positivity)
      linarith
    have hterm2 : ‖((β - α) / (α * β)) • T y.1‖ ≤ 4 * K ^ 2 * ε * ‖x.1 - y.1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := mul_le_mul hcoef_le hTy_norm (norm_nonneg _) (by positivity)
      have h2 : 4 * K * ε * ‖x.1 - y.1‖ * K = 4 * K ^ 2 * ε * ‖x.1 - y.1‖ := by ring
      linarith
    have hsum : 2 * ε + 4 * K ^ 2 * ε ≤ 1 / 2 := by
      have h1 : ε ≤ K ^ 2 * ε := by
        have : (1 : ℝ) ≤ K ^ 2 := by nlinarith
        exact le_mul_of_one_le_left hε_nonneg this
      linarith
    have hfinal : (2 * ε + 4 * K ^ 2 * ε) * ‖x.1 - y.1‖ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖ :=
      mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    linarith
  obtain ⟨v, hv_mem, hv_fix, _, _⟩ :=
    hcontract.exists_fixedPoint' hB_closed.isComplete hmaps ha_mem (edist_ne_top a (f a))
  let μ : ℝ := ⟪b, T v⟫_ℝ
  have hμ_pos : 0 < μ := hinner_pos v hv_mem
  have hTv : T v = μ • v := by
    have h1 : μ⁻¹ • T v = v := hv_fix
    calc T v = μ • (μ⁻¹ • T v) := by
          rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
      _ = μ • v := by rw [h1]
  have hμ_bound : |μ - 1| ≤ 2 * K * ε := by
    have h1 : μ - 1 = ⟪b, E v⟫_ℝ := by
      dsimp only [μ]; rw [hinner_T v hv_mem]; ring
    rw [h1]
    have h2 := hinner_E v hv_mem
    have h3 : 0 ≤ K * ε := by positivity
    linarith
  exact ⟨v, μ, hTv, hv_mem.1, hv_mem.2, hμ_bound⟩

/-- Two-sided perturbation of a rank-one idempotent `P0 x = ⟪b0, x⟫_ℝ • a0` (`‖a0‖ = 1`,
`⟪b0, a0⟫_ℝ = 1`): any operator `T` within `1 / (32 * K ^ 2)` of `P0` has a dominant simple
positive eigenvalue `μ1 ≥ 15 / 16`, unit eigenvector `u`, dual eigenvector `w`
(`⟪w, u⟫_ℝ = 1`), and contraction factor `1 / 2` on `{x | ⟪w, x⟫_ℝ = 0}`. -/
private lemma exists_proximal_near_rankOne_idempotent
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {a0 b0 : W} (ha0_norm : ‖a0‖ = 1) (hba : ⟪b0, a0⟫_ℝ = 1)
    {T : W →L[ℝ] W}
    (hclose : ‖T - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b0) a0‖ <
      1 / (32 * ((‖a0‖ + 1) * (‖b0‖ + 1)) ^ 2)) :
    ∃ (μ1 : ℝ) (u w : W),
      0 < μ1 ∧
      ‖u‖ = 1 ∧
      ⟪w, u⟫_ℝ = 1 ∧
      T u = μ1 • u ∧
      T.adjoint w = μ1 • w ∧
      (∀ x : W, ⟪w, x⟫_ℝ = 0 → ‖T x‖ ≤ (1 / 2) * μ1 * ‖x‖) := by
  let P0 : W →L[ℝ] W := ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b0) a0
  let K : ℝ := (‖a0‖ + 1) * (‖b0‖ + 1)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith [norm_nonneg a0, norm_nonneg b0]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let δ : ℝ := 1 / (32 * K ^ 2)
  have hhab : ⟪a0, b0⟫_ℝ = 1 := by rw [real_inner_comm, hba]
  have hP0_adj :
      P0.adjoint = ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W a0) b0 := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, ⟪b0, y⟫_ℝ • a0⟫_ℝ = ⟪⟪a0, x⟫_ℝ • b0, y⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm a0 x]
    ring
  have hclose_le : ‖T - P0‖ ≤ 1 / (16 * K ^ 2) := by
    have h1 : δ ≤ 1 / (16 * K ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact le_trans hclose.le h1
  obtain ⟨v1, μ1, hTv1, hbv1, hv1_dist, hμ1_dist⟩ :=
    exists_eigenvector_near_rankOne_idempotent hba hclose_le
  have hclose_adj :
      ‖T.adjoint - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W a0) b0‖ ≤
        1 / (16 * ((‖b0‖ + 1) * (‖a0‖ + 1)) ^ 2) := by
    rw [← hP0_adj, ← map_sub, LinearIsometryEquiv.norm_map]
    have hKcomm : (‖b0‖ + 1) * (‖a0‖ + 1) = K := mul_comm _ _
    rw [hKcomm]; exact hclose_le
  obtain ⟨w1, μ2, hTw1, haw1, hw1_dist, _⟩ :=
    exists_eigenvector_near_rankOne_idempotent hhab hclose_adj
  have hv1_le : ‖v1 - a0‖ ≤ 4 * K ^ 2 * δ :=
    le_trans hv1_dist (mul_le_mul_of_nonneg_left hclose.le (by positivity : 0 ≤ 4 * K ^ 2))
  have hw1_le : ‖w1 - b0‖ ≤ 4 * K ^ 2 * δ := by
    rw [← hP0_adj, ← map_sub, LinearIsometryEquiv.norm_map] at hw1_dist
    have hKcomm : (‖b0‖ + 1) * (‖a0‖ + 1) = K := mul_comm _ _
    rw [hKcomm] at hw1_dist
    exact le_trans hw1_dist (mul_le_mul_of_nonneg_left hclose.le (by positivity : 0 ≤ 4 * K ^ 2))
  have h4K2δ : 4 * K ^ 2 * δ = 1 / 8 := by
    dsimp only [δ]; field_simp [hK_pos.ne']; ring
  have hinner_diff : ⟪w1, v1⟫_ℝ - 1 = ⟪w1 - b0, v1 - a0⟫_ℝ := by
    have hwa : ⟪w1, a0⟫_ℝ = 1 := by rw [real_inner_comm, haw1]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hba, hbv1, hwa]
    ring
  have hwv_pos : 0 < ⟪w1, v1⟫_ℝ := by
    have h1 : |⟪w1, v1⟫_ℝ - 1| ≤ ‖w1 - b0‖ * ‖v1 - a0‖ := by
      rw [hinner_diff]; exact abs_real_inner_le_norm _ _
    have h2 : ‖w1 - b0‖ * ‖v1 - a0‖ ≤ (1 / 8) * (1 / 8) :=
      mul_le_mul (h4K2δ ▸ hw1_le) (h4K2δ ▸ hv1_le) (norm_nonneg _) (by norm_num)
    have h3 := (abs_le.mp (le_trans h1 h2)).1
    linarith
  have hμ_eq : μ1 = μ2 := by
    have h1 : μ1 * ⟪w1, v1⟫_ℝ = μ2 * ⟪w1, v1⟫_ℝ := by
      calc μ1 * ⟪w1, v1⟫_ℝ = ⟪w1, μ1 • v1⟫_ℝ := by rw [real_inner_smul_right]
        _ = ⟪w1, T v1⟫_ℝ := by rw [hTv1]
        _ = ⟪T.adjoint w1, v1⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left T v1 w1).symm
        _ = ⟪μ2 • w1, v1⟫_ℝ := by rw [hTw1]
        _ = μ2 * ⟪w1, v1⟫_ℝ := by rw [real_inner_smul_left]
    exact mul_right_cancel₀ hwv_pos.ne' h1
  have hμ1_ge : (15 / 16 : ℝ) ≤ μ1 := by
    have h1 : 2 * K * ‖T - P0‖ ≤ 2 * K * δ :=
      mul_le_mul_of_nonneg_left hclose.le (by positivity)
    have h2 : 2 * K * δ = 1 / (16 * K) := by
      dsimp only [δ]; field_simp [hK_pos.ne']; ring
    have h3 : 1 / (16 * K) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h4 := (abs_le.mp (le_trans hμ1_dist (le_trans h1 (h2.symm ▸ h3)))).1
    linarith
  have hμ1_pos : 0 < μ1 := by linarith
  have hv1_ne : v1 ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hbv1; norm_num at hbv1
  have hv1_norm_pos : 0 < ‖v1‖ := norm_pos_iff.mpr hv1_ne
  let u : W := (‖v1‖)⁻¹ • v1
  let w : W := (‖v1‖ * (⟪w1, v1⟫_ℝ)⁻¹) • w1
  refine ⟨μ1, u, w, hμ1_pos, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv1_norm_pos),
      inv_mul_cancel₀ hv1_norm_pos.ne']
  · dsimp only [u, w]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hv1_norm_pos.ne', hwv_pos.ne']
  · dsimp only [u]; rw [map_smul, hTv1, smul_comm]
  · dsimp only [w]; rw [map_smul, hTw1, ← hμ_eq, smul_comm]
  · intro x hwx
    have hscale_pos : 0 < ‖v1‖ * (⟪w1, v1⟫_ℝ)⁻¹ :=
      mul_pos hv1_norm_pos (inv_pos.mpr hwv_pos)
    have hw1x : ⟪w1, x⟫_ℝ = 0 := by
      dsimp only [w] at hwx
      rw [real_inner_smul_left] at hwx
      exact (mul_eq_zero.mp hwx).resolve_left hscale_pos.ne'
    have hP0x : ‖P0 x‖ ≤ (1 / 8) * ‖x‖ := by
      change ‖⟪b0, x⟫_ℝ • a0‖ ≤ (1 / 8) * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, ha0_norm, mul_one]
      have hsub : ⟪w1 - b0, x⟫_ℝ = ⟪w1, x⟫_ℝ - ⟪b0, x⟫_ℝ := inner_sub_left w1 b0 x
      have hinner_eq : ⟪b0, x⟫_ℝ = -⟪w1 - b0, x⟫_ℝ := by linarith
      rw [hinner_eq, abs_neg]
      have h1 : |⟪w1 - b0, x⟫_ℝ| ≤ ‖w1 - b0‖ * ‖x‖ := abs_real_inner_le_norm _ _
      exact le_trans h1 (mul_le_mul_of_nonneg_right (h4K2δ ▸ hw1_le) (norm_nonneg x))
    have htri : ‖T x‖ ≤ ‖(T - P0) x‖ + ‖P0 x‖ := by
      simpa [sub_add_cancel] using norm_add_le ((T - P0) x) (P0 x)
    have h1 : ‖(T - P0) x‖ ≤ δ * ‖x‖ :=
      le_trans ((T - P0).le_opNorm x) (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg x))
    have hδ_le : δ ≤ 1 / 32 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : δ * ‖x‖ ≤ (1 / 32) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hδ_le (norm_nonneg x)
    have h3 : (1 / 32 + 1 / 8 : ℝ) ≤ (1 / 2) * μ1 := by linarith
    have h4 : (1 / 32 + 1 / 8 : ℝ) * ‖x‖ ≤ (1 / 2) * μ1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
    linarith

/-- **Goldsheid–Margulis Strict Proximality Theorem**: for any `1 ≤ k ≤ g` and any
Zariski-dense subsemigroup `S ⊆ Sp(2g, ℝ)`, there exists `A ∈ S` acting on
`wedgeFund g k hkg` with a strictly dominant simple positive eigenvalue `μ > 0`, unit
eigenvector `u`, dual eigenvector `w` (`⟪w, u⟫_ℝ = 1`, `Aᵀ w = μ • w`), and uniform
contraction factor `1 / 2` on the `A`-invariant hyperplane `{x | ⟪w, x⟫_ℝ = 0}`. -/
theorem exists_strictlyProximal_wedgeFund {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS : IsZariskiDenseInSp g S)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    ∃ (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hAS : A ∈ S)
      (μ : ℝ) (u w : wedgeFund g k hkg),
      0 < μ ∧
      ‖u‖ = 1 ∧
      ⟪w, u⟫_ℝ = 1 ∧
      wedgeFundCLM hkg A (hS.1 A hAS) u = μ • u ∧
      (wedgeFundCLM hkg A (hS.1 A hAS)).adjoint w = μ • w ∧
      (∀ x : wedgeFund g k hkg, ⟪w, x⟫_ℝ = 0 →
        ‖wedgeFundCLM hkg A (hS.1 A hAS) x‖ ≤ (1 / 2) * μ * ‖x‖) := by
  let W := wedgeFund g k hkg
  obtain ⟨P0, hP0_mem, hP0_sq, hP0_rk⟩ :=
    exists_rankOne_idempotent_mem_closure_wedgeFund hk1 hkg hS hS_mul
  have hrange_ne : LinearMap.range P0.toLinearMap ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hP0_rk; omega
  have hex_y : ∃ y ∈ LinearMap.range P0.toLinearMap, y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrange_ne (eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot ℝ).mpr (hall y hy))
  obtain ⟨y0, hy0_mem, hy0_ne⟩ := hex_y
  let a0 : W := (‖y0‖)⁻¹ • y0
  have ha0_norm : ‖a0‖ = 1 := by
    dsimp only [a0]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy0_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0_ne)]
  have ha0_mem : a0 ∈ LinearMap.range P0.toLinearMap :=
    (LinearMap.range P0.toLinearMap).smul_mem _ hy0_mem
  have hP0_a0 : P0 a0 = a0 := by
    obtain ⟨x, hx⟩ := ha0_mem
    have hxp : P0 x = a0 := hx
    rw [← hxp]
    change (P0 * P0) x = P0 x
    rw [hP0_sq]
  have hrange_eq : LinearMap.range P0.toLinearMap = Submodule.span ℝ {a0} := by
    have hle : Submodule.span ℝ {a0} ≤ LinearMap.range P0.toLinearMap :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha0_mem)
    have ha0_ne : a0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha0_norm; norm_num at ha0_norm
    have hdim : Module.finrank ℝ (Submodule.span ℝ {a0}) = 1 := finrank_span_singleton ha0_ne
    exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hP0_rk, hdim])).symm
  let b0 : W := P0.adjoint a0
  have hba : ⟪b0, a0⟫_ℝ = 1 := by
    dsimp only [b0]
    rw [ContinuousLinearMap.adjoint_inner_left, hP0_a0, real_inner_self_eq_norm_sq,
      ha0_norm, one_pow]
  have hP0_eq : P0 = ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b0) a0 := by
    apply ContinuousLinearMap.ext; intro x
    have hx_mem : P0 x ∈ Submodule.span ℝ {a0} := hrange_eq ▸ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_mem
    have hc_eq : c = ⟪b0, x⟫_ℝ := by
      dsimp only [b0]
      rw [ContinuousLinearMap.adjoint_inner_left, ← hc, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha0_norm, one_pow, mul_one]
    change P0 x = ⟪b0, x⟫_ℝ • a0
    rw [← hc, hc_eq]
  let K : ℝ := (‖a0‖ + 1) * (‖b0‖ + 1)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith [norm_nonneg a0, norm_nonneg b0]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let δ : ℝ := 1 / (32 * K ^ 2)
  have hδ_pos : 0 < δ := by positivity
  rw [wedgeFundCone_def, Metric.mem_closure_iff] at hP0_mem
  obtain ⟨T, ⟨c, A, hAS, hc_nonneg, hT_eq⟩, hdist⟩ := hP0_mem δ hδ_pos
  have hclose : ‖T - P0‖ < δ := by rwa [dist_comm, dist_eq_norm] at hdist
  have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le hc_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hT0 : T = 0 := by rw [hT_eq, ← hzero, zero_smul]
      have hP0_norm : 1 ≤ ‖P0‖ := by
        have h1 : ‖P0 a0‖ ≤ ‖P0‖ * ‖a0‖ := P0.le_opNorm a0
        rw [hP0_a0, ha0_norm, mul_one] at h1
        exact h1
      have hnorm_lt : ‖P0‖ < 1 / 32 := by
        have h1 : ‖P0‖ = ‖T - P0‖ := by rw [hT0, zero_sub, norm_neg]
        have h2 : δ ≤ 1 / 32 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      linarith
  have hclose' :
      ‖T - ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℝ W b0) a0‖ <
        1 / (32 * ((‖a0‖ + 1) * (‖b0‖ + 1)) ^ 2) := by
    rw [← hP0_eq]; exact hclose
  obtain ⟨μ1, u, w, hμ1_pos, hu_norm, hwu, hTu, hTw, hTcontract⟩ :=
    exists_proximal_near_rankOne_idempotent ha0_norm hba hclose'
  let Aop : W →L[ℝ] W := wedgeFundCLM hkg A (hS.1 A hAS)
  have hAop_eq : Aop = c⁻¹ • T := by
    rw [hT_eq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  refine ⟨A, hAS, μ1 / c, u, w, div_pos hμ1_pos hc_pos, hu_norm, hwu, ?_, ?_, ?_⟩
  · change Aop u = (μ1 / c) • u
    rw [hAop_eq, smul_apply, hTu, smul_smul, div_eq_inv_mul]
  · change Aop.adjoint w = (μ1 / c) • w
    rw [hAop_eq, map_smul, smul_apply, hTw, smul_smul, div_eq_inv_mul]
  · intro x hwx
    change ‖Aop x‖ ≤ (1 / 2) * (μ1 / c) * ‖x‖
    rw [hAop_eq, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    have h1 := mul_le_mul_of_nonneg_left (hTcontract x hwx) (inv_nonneg.mpr hc_pos.le)
    have hrhs : c⁻¹ * ((1 / 2) * μ1 * ‖x‖) = (1 / 2) * (μ1 / c) * ‖x‖ := by
      field_simp [hc_pos.ne']
    linarith

end StrictProximality

end Dynamics
