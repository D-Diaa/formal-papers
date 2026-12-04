/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.DaviePartition
public import PaperLib.Analysis.BanachUniversality.FactorAvg
public import PaperLib.Analysis.BanachUniversality.QuotientC0
public import Mathlib.Analysis.Real.Cardinality

/-!
# Davie's Space `Z_α` and Test System `(u_{α,k}, φ_{α,k})`

Constructs Davie's subspace `davieZ α ≤ lp (davieG α) 1` as the annihilator of a closed
subspace `davieW α ≤ c0Sum (fun m ↦ StrongDual ℝ (davieG α m))` for `α ∈ Set.Ioo (3 : ℝ) 4`,
along with the canonical test vectors `davieU α k` and dual functionals `daviePhi α k`.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Parameter space `(3, 4) ⊂ ℝ` for the uncountable family of Davie subspaces. -/
abbrev DavieParam : Type := Set.Ioo (3 : ℝ) 4

theorem davieParam_uncountable : Uncountable DavieParam := by
  have hnc : ¬ (Set.Ioo (3 : ℝ) 4).Countable := by
    intro hc
    have hcard : Cardinal.mk (Set.Ioo (3 : ℝ) 4) = Cardinal.continuum :=
      Cardinal.mk_Ioo_real (by norm_num)
    have hle : Cardinal.mk (Set.Ioo (3 : ℝ) 4) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hcard] at hle
    exact Cardinal.aleph0_lt_continuum.not_ge hle
  exact (uncountable_iff_not_countable DavieParam).mpr hnc

instance instFactDavieParam (α : DavieParam) : Fact (1 ≤ ENNReal.ofReal α.1) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal (by linarith [α.2.1] : (1 : ℝ) ≤ α.1)⟩

/-- Coordinate block `ℓ_p^{d m}` for `p = α.1 ∈ (3, 4)`. -/
abbrev davieG (α : DavieParam) (m : ℕ) : Type :=
  PiLp (ENNReal.ofReal α.1) (fun _ : Fin (d m) ↦ ℝ)

/-- Single-coordinate inclusion `F m →L[ℝ] lp F 1`. -/
noncomputable def singleLp (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) : F m →L[ℝ] lp F 1 :=
  let lm : F m →ₗ[ℝ] lp F 1 :=
    { toFun := fun v ↦ ⟨Pi.single m v, by
        change Memℓp (Pi.single m v) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
        have hne : k ≠ m := by simpa using hk
        simp [Pi.single, Function.update, hne]⟩
      map_add' := fun u v ↦ by
        ext k
        by_cases hk : k = m
        · subst hk
          rw [lp.coeFn_add, Pi.add_apply]
          simp [Pi.single]
        · rw [lp.coeFn_add, Pi.add_apply]
          simp [Pi.single, Function.update, hk]
      map_smul' := fun c v ↦ by
        ext k
        by_cases hk : k = m
        · subst hk
          rw [lp.coeFn_smul, Pi.smul_apply]
          simp [Pi.single]
        · rw [lp.coeFn_smul, Pi.smul_apply]
          simp [Pi.single, Function.update, hk] }
  lm.mkContinuous 1 fun v ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    change (∑' k : ℕ, ‖Pi.single m v k‖) ≤ ‖v‖
    rw [tsum_eq_single m (fun k hk ↦ by simp [Pi.single, Function.update, hk])]
    simp

@[simp]
theorem singleLp_apply_same (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) (v : F m) :
    (singleLp F m v) m = v := by
  simp [singleLp]

@[simp]
theorem singleLp_apply_ne (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] {m k : ℕ} (h : k ≠ m) (v : F m) :
    (singleLp F m v) k = 0 := by
  simp [singleLp, Pi.single, Function.update, h]

theorem norm_singleLp (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) (v : F m) :
    ‖singleLp F m v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rw [tsum_eq_single m (fun k hk ↦ by rw [singleLp_apply_ne F hk, norm_zero])]
  rw [singleLp_apply_same]

theorem lpOnePairing_singleC0 (F : ℕ → Type) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (z : lp F 1) (k : ℕ) (f : StrongDual ℝ (F k)) :
    lpOnePairing F z (singleC0 (fun n ↦ StrongDual ℝ (F n)) k f) = f (z k) := by
  rw [lpOnePairing_apply]
  rw [tsum_eq_single k (fun n hn ↦ by
    rw [singleC0_apply_ne (fun r ↦ StrongDual ℝ (F r)) hn]
    simp)]
  rw [singleC0_apply_same]

/-- Row `γ` of `hadamardMat m` as a vector in `davieG α m`. -/
def hadamardVec (α : DavieParam) (m : ℕ) (γ : Fin (d m)) : davieG α m :=
  (WithLp.equiv (ENNReal.ofReal α.1) (Fin (d m) → ℝ)).symm (fun x ↦ hadamardMat m γ x)

@[simp]
theorem hadamardVec_apply (α : DavieParam) (m : ℕ) (γ x : Fin (d m)) :
    hadamardVec α m γ x = hadamardMat m γ x := rfl

theorem norm_hadamardVec (α : DavieParam) (m : ℕ) (γ : Fin (d m)) :
    ‖hadamardVec α m γ‖ = (d m : ℝ) ^ (1 / α.1) := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have htoReal : (ENNReal.ofReal α.1).toReal = α.1 := ENNReal.toReal_ofReal hα.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hα)]
  simp only [htoReal, Real.norm_eq_abs, one_div, hadamardVec_apply, abs_hadamardMat, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Normalized row functional `(d m)⁻¹ * ∑ x, hadamardMat m γ x * z x` on `davieG α m`. -/
noncomputable def rowFun (α : DavieParam) (m : ℕ) (γ : Fin (d m)) :
    StrongDual ℝ (davieG α m) :=
  let lm : davieG α m →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (d m : ℝ)⁻¹ * ∑ x : Fin (d m), hadamardMat m γ x * z x
      map_add' := fun z w ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c z ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∀ x : Fin (d m), hadamardMat m γ x * (c * z x) =
            c * (hadamardMat m γ x * z x) := fun x ↦ by ring
        rw [Finset.sum_congr rfl fun x _ ↦ h x, ← Finset.mul_sum]
        ring }
  lm.mkContinuous ((d m : ℝ) ^ (-(1 / α.1))) fun z ↦ by
    have hα : 1 ≤ α.1 := by linarith [α.2.1]
    have hdpos : (0 : ℝ) < d m := Nat.cast_pos.mpr (d_pos m)
    have hsum : |∑ x : Fin (d m), hadamardMat m γ x * z x| ≤
        (d m : ℝ) ^ (1 - 1 / α.1) * ‖z‖ := by
      calc |∑ x : Fin (d m), hadamardMat m γ x * z x|
          ≤ ∑ x : Fin (d m), |hadamardMat m γ x * z x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin (d m), |z x| := Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_hadamardMat, one_mul]
        _ ≤ (d m : ℝ) ^ (1 - 1 / α.1) * (∑ x : Fin (d m), |z x| ^ α.1) ^ (1 / α.1) :=
            sum_le_card_rpow (d_pos m) hα (fun x ↦ |z x|) (fun _ ↦ abs_nonneg _)
        _ = (d m : ℝ) ^ (1 - 1 / α.1) * ‖z‖ := by
            congr 1
            have hαpos : 0 < α.1 := by linarith
            have htoReal : (ENNReal.ofReal α.1).toReal = α.1 := ENNReal.toReal_ofReal hαpos.le
            rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hαpos)]
            simp [htoReal, Real.norm_eq_abs, one_div]
    change |(d m : ℝ)⁻¹ * ∑ x : Fin (d m), hadamardMat m γ x * z x| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hdpos.le)]
    calc (d m : ℝ)⁻¹ * |∑ x : Fin (d m), hadamardMat m γ x * z x|
        ≤ (d m : ℝ)⁻¹ * ((d m : ℝ) ^ (1 - 1 / α.1) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hdpos.le)
      _ = (d m : ℝ) ^ (-(1 / α.1)) * ‖z‖ := by
          rw [← mul_assoc]
          congr 1
          rw [← Real.rpow_neg_one, ← Real.rpow_add hdpos]
          congr 1
          ring

@[simp]
theorem rowFun_apply (α : DavieParam) (m : ℕ) (γ : Fin (d m)) (z : davieG α m) :
    rowFun α m γ z = (d m : ℝ)⁻¹ * ∑ x : Fin (d m), hadamardMat m γ x * z x := rfl

theorem rowFun_hadamardVec (α : DavieParam) (m : ℕ) (γ γ' : Fin (d m)) :
    rowFun α m γ (hadamardVec α m γ') = if γ = γ' then 1 else 0 := by
  rw [rowFun_apply]
  simp only [hadamardVec_apply, hadamardMat_row_ortho m γ γ']
  have hdpos : (0 : ℝ) < d m := Nat.cast_pos.mpr (d_pos m)
  by_cases h : γ = γ'
  · simp only [h, ↓reduceIte]
    simpa [d_def] using inv_mul_cancel₀ hdpos.ne'
  · simp [h]

/-- Generating relation in `c0Sum` coupling `τ_m` on block `m` with `σ_{m+1}` on block `m + 1`. -/
noncomputable def genW (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) :
    c0Sum (fun k ↦ StrongDual ℝ (davieG α k)) :=
  singleC0 _ m (rowFun α m (τIdx m j)) -
    boolSign (θSign m j) •
      singleC0 _ (m + 1) (rowFun α (m + 1) (σIdx (m + 1) (πIdx m j)))

/-- Closed constraint subspace `W_α ≤ c0Sum`. -/
noncomputable def davieW (α : DavieParam) :
    Submodule ℝ (c0Sum (fun k ↦ StrongDual ℝ (davieG α k))) :=
  Submodule.topologicalClosure
    (Submodule.span ℝ (Set.range fun p : (m : ℕ) × Fin (2 * M m) ↦ genW α p.1 p.2))

instance instIsClosedDavieW (α : DavieParam) :
    IsClosed (davieW α : Set (c0Sum (fun k ↦ StrongDual ℝ (davieG α k)))) :=
  Submodule.isClosed_topologicalClosure _

/-- Davie's Banach space `Z_α = (W_α)ᗮ ≤ lp (davieG α) 1`. -/
noncomputable def davieZ (α : DavieParam) : Submodule ℝ (lp (davieG α) 1) :=
  annihilatorSubmodule (davieG α) (davieW α)

theorem mem_davieZ_iff (α : DavieParam) (z : lp (davieG α) 1) :
    z ∈ davieZ α ↔ ∀ (m : ℕ) (j : Fin (2 * M m)), lpOnePairing (davieG α) z (genW α m j) = 0 := by
  constructor
  · intro hz m j
    have hmem : genW α m j ∈ davieW α :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨m, j⟩, rfl⟩)
    exact (mem_annihilatorSubmodule (davieG α)).mp hz _ hmem
  · intro hgen
    dsimp [davieZ]
    rw [mem_annihilatorSubmodule]
    let kerZ : Submodule ℝ (c0Sum (fun k ↦ StrongDual ℝ (davieG α k))) :=
      LinearMap.ker (lpOnePairing (davieG α) z).toLinearMap
    have hker_closed : IsClosed (kerZ : Set (c0Sum (fun k ↦ StrongDual ℝ (davieG α k)))) :=
      isClosed_eq (lpOnePairing (davieG α) z).continuous continuous_const
    have hspan_le : Submodule.span ℝ
        (Set.range fun p : (m : ℕ) × Fin (2 * M m) ↦ genW α p.1 p.2) ≤ kerZ := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨m, j⟩, rfl⟩
      exact hgen m j
    have hW_le : davieW α ≤ kerZ :=
      Submodule.topologicalClosure_minimal _ hspan_le hker_closed
    intro x hx
    exact hW_le hx

theorem lpOnePairing_genW (α : DavieParam) (z : lp (davieG α) 1) (m : ℕ) (j : Fin (2 * M m)) :
    lpOnePairing (davieG α) z (genW α m j) =
      rowFun α m (τIdx m j) (z m) -
        boolSign (θSign m j) * rowFun α (m + 1) (σIdx (m + 1) (πIdx m j)) (z (m + 1)) := by
  rw [genW, map_sub, map_smul, smul_eq_mul, lpOnePairing_singleC0, lpOnePairing_singleC0]

/-- Basis elements on block `0` supported on `σ_0`. -/
noncomputable def davieG0Val (α : DavieParam) (a : Fin (M 0)) : lp (davieG α) 1 :=
  singleLp (davieG α) 0 (hadamardVec α 0 (σIdx 0 a))

theorem davieG0Val_mem (α : DavieParam) (a : Fin (M 0)) :
    davieG0Val α a ∈ davieZ α := by
  rw [mem_davieZ_iff]
  intro m j
  rw [lpOnePairing_genW, davieG0Val]
  have h1 : singleLp (davieG α) 0 (hadamardVec α 0 (σIdx 0 a)) (m + 1) = 0 :=
    singleLp_apply_ne _ (Nat.succ_ne_zero m) _
  rw [h1, map_zero, mul_zero, sub_zero]
  by_cases hm : m = 0
  · subst hm
    rw [singleLp_apply_same, rowFun_hadamardVec,
      ite_eq_right_iff.mpr fun h ↦ ((σIdx_ne_τIdx 0 a j).symm h).elim]
  · rw [singleLp_apply_ne _ hm, map_zero]

/-- Block-0 basis elements in `davieZ α` indexed by `σ_0`. -/
noncomputable def davieG0 (α : DavieParam) (a : Fin (M 0)) : davieZ α :=
  ⟨davieG0Val α a, davieG0Val_mem α a⟩

/-- Coupled basis elements supported on `τ_m` (block `m`) and `σ_{m+1}` (block `m + 1`). -/
noncomputable def davieGVal (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) : lp (davieG α) 1 :=
  singleLp (davieG α) m (hadamardVec α m (τIdx m j)) +
    boolSign (θSign m j) •
      singleLp (davieG α) (m + 1) (hadamardVec α (m + 1) (σIdx (m + 1) (πIdx m j)))

private theorem davieGVal_apply (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) (r : ℕ) :
    davieGVal α m j r =
      singleLp (davieG α) m (hadamardVec α m (τIdx m j)) r +
        boolSign (θSign m j) •
          singleLp (davieG α) (m + 1) (hadamardVec α (m + 1) (σIdx (m + 1) (πIdx m j))) r := by
  rw [davieGVal, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]

theorem davieGVal_mem (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) :
    davieGVal α m j ∈ davieZ α := by
  rw [mem_davieZ_iff]
  intro m' j'
  rw [lpOnePairing_genW, davieGVal_apply, davieGVal_apply, map_add, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  by_cases hm : m' = m
  · subst hm
    have h1 : singleLp (davieG α) (m' + 1)
        (hadamardVec α (m' + 1) (σIdx (m' + 1) (πIdx m' j))) m' = 0 :=
      singleLp_apply_ne _ (by omega) _
    have h2 : singleLp (davieG α) m' (hadamardVec α m' (τIdx m' j)) (m' + 1) = 0 :=
      singleLp_apply_ne _ (by omega) _
    rw [singleLp_apply_same, h1, map_zero, mul_zero, add_zero, h2, map_zero, zero_add,
      singleLp_apply_same]
    by_cases hj : j' = j
    · subst hj
      simp only [rowFun_hadamardVec, ↓reduceIte]
      have hsq : boolSign (θSign m' j') * boolSign (θSign m' j') = 1 := by
        simpa [sq] using boolSign_sq (θSign m' j')
      nlinarith
    · have hτ : τIdx m' j' ≠ τIdx m' j := fun h ↦ hj (τIdx_inj m' h)
      have hσ : σIdx (m' + 1) (πIdx m' j') ≠ σIdx (m' + 1) (πIdx m' j) := fun h ↦
        hj ((πIdx m').injective (σIdx_inj (m' + 1) h))
      simp only [rowFun_hadamardVec, ite_eq_right_iff.mpr (fun h ↦ (hτ h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim), mul_zero, sub_self]
  · by_cases hm1 : m' = m + 1
    · subst hm1
      have h1 : singleLp (davieG α) m (hadamardVec α m (τIdx m j)) (m + 1) = 0 :=
        singleLp_apply_ne _ (by omega) _
      have h2 : singleLp (davieG α) m (hadamardVec α m (τIdx m j)) (m + 1 + 1) = 0 :=
        singleLp_apply_ne _ (by omega) _
      have h3 : singleLp (davieG α) (m + 1)
          (hadamardVec α (m + 1) (σIdx (m + 1) (πIdx m j))) (m + 1 + 1) = 0 :=
        singleLp_apply_ne _ (by omega) _
      have hne : τIdx (m + 1) j' ≠ σIdx (m + 1) (πIdx m j) :=
        (σIdx_ne_τIdx (m + 1) (πIdx m j) j').symm
      simp only [h1, h2, h3, singleLp_apply_same, map_zero, add_zero, mul_zero,
        sub_zero, rowFun_hadamardVec, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    · by_cases hm2 : m' + 1 = m
      · revert j
        rw [← hm2]
        intro j
        have h1 : singleLp (davieG α) (m' + 1) (hadamardVec α (m' + 1) (τIdx (m' + 1) j)) m' = 0 :=
          singleLp_apply_ne _ (by omega) _
        have h2 : singleLp (davieG α) (m' + 1 + 1)
            (hadamardVec α (m' + 1 + 1) (σIdx (m' + 1 + 1) (πIdx (m' + 1) j))) m' = 0 :=
          singleLp_apply_ne _ (by omega) _
        have h3 : singleLp (davieG α) (m' + 1 + 1)
            (hadamardVec α (m' + 1 + 1) (σIdx (m' + 1 + 1) (πIdx (m' + 1) j))) (m' + 1) = 0 :=
          singleLp_apply_ne _ (by omega) _
        have hne : σIdx (m' + 1) (πIdx m' j') ≠ τIdx (m' + 1) j :=
          σIdx_ne_τIdx (m' + 1) (πIdx m' j') j
        simp only [h1, h2, h3, singleLp_apply_same, map_zero, add_zero, mul_zero, zero_sub,
          neg_eq_zero, rowFun_hadamardVec, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      · have h1 : singleLp (davieG α) m (hadamardVec α m (τIdx m j)) m' = 0 :=
          singleLp_apply_ne _ hm _
        have h2 : singleLp (davieG α) (m + 1)
            (hadamardVec α (m + 1) (σIdx (m + 1) (πIdx m j))) m' = 0 :=
          singleLp_apply_ne _ hm1 _
        have h3 : singleLp (davieG α) m (hadamardVec α m (τIdx m j)) (m' + 1) = 0 :=
          singleLp_apply_ne _ hm2 _
        have h4 : singleLp (davieG α) (m + 1)
            (hadamardVec α (m + 1) (σIdx (m + 1) (πIdx m j))) (m' + 1) = 0 :=
          singleLp_apply_ne _ (by omega : m' + 1 ≠ m + 1) _
        simp [h1, h2, h3, h4]

/-- Coupled basis elements in `davieZ α` supported on `τ_m` (block `m`) and `σ_{m+1}`
(block `m + 1`). -/
noncomputable def davieGVec (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) : davieZ α :=
  ⟨davieGVal α m j, davieGVal_mem α m j⟩

/-- Test vectors `u_{α,k,x} ∈ davieZ α` whose `k`-th block is the standard basis vector `e_x`. -/
noncomputable def davieU (α : DavieParam) : ∀ k : ℕ, Fin (d k) → davieZ α
  | 0, x =>
      (d 0 : ℝ)⁻¹ •
        ((∑ a : Fin (M 0), hadamardMat 0 (σIdx 0 a) x • davieG0 α a) +
          (∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x • davieGVec α 0 j))
  | m + 1, x =>
      (d (m + 1) : ℝ)⁻¹ •
        ((∑ a : Fin (M (m + 1)),
            (hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a))) •
              davieGVec α m ((πIdx m).symm a)) +
          (∑ j : Fin (2 * M (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x • davieGVec α (m + 1) j))

/-- Equational lemma for `davieU` at block `0`. -/
theorem davieU_zero (α : DavieParam) (x : Fin (d 0)) :
    davieU α 0 x = (d 0 : ℝ)⁻¹ •
      ((∑ a : Fin (M 0), hadamardMat 0 (σIdx 0 a) x • davieG0 α a) +
        (∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x • davieGVec α 0 j)) := rfl

/-- Equational lemma for `davieU` at block `m + 1`. -/
theorem davieU_succ (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1))) :
    davieU α (m + 1) x = (d (m + 1) : ℝ)⁻¹ •
      ((∑ a : Fin (M (m + 1)),
          (hadamardMat (m + 1) (σIdx (m + 1) a) x *
            boolSign (θSign m ((πIdx m).symm a))) •
            davieGVec α m ((πIdx m).symm a)) +
        (∑ j : Fin (2 * M (m + 1)),
          hadamardMat (m + 1) (τIdx (m + 1) j) x • davieGVec α (m + 1) j)) := rfl

@[simp]
theorem davieG0_coord_zero (α : DavieParam) (a : Fin (M 0)) (y : Fin (d 0)) :
    ((davieG0 α a).1 0) y = hadamardMat 0 (σIdx 0 a) y := by
  simp [davieG0, davieG0Val]

theorem davieG0_coord_ne (α : DavieParam) (a : Fin (M 0)) {r : ℕ} (hr : r ≠ 0) :
    (davieG0 α a).1 r = 0 := by
  simp [davieG0, davieG0Val, hr]

@[simp]
theorem davieGVec_coord_self (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) (y : Fin (d m)) :
    ((davieGVec α m j).1 m) y = hadamardMat m (τIdx m j) y := by
  have hne : m ≠ m + 1 := by omega
  change (davieGVal α m j m) y = hadamardMat m (τIdx m j) y
  rw [davieGVal, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    singleLp_apply_same, singleLp_apply_ne _ hne, smul_zero, add_zero, hadamardVec_apply]

@[simp]
theorem davieGVec_coord_succ (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) (z : Fin (d (m + 1))) :
    ((davieGVec α m j).1 (m + 1)) z =
      boolSign (θSign m j) * hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) z := by
  have hne : m + 1 ≠ m := by omega
  change (davieGVal α m j (m + 1)) z =
    boolSign (θSign m j) * hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) z
  rw [davieGVal, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    singleLp_apply_ne _ hne, singleLp_apply_same, zero_add, PiLp.smul_apply, smul_eq_mul,
    hadamardVec_apply]

theorem davieGVec_coord_ne (α : DavieParam) (m : ℕ) (j : Fin (2 * M m)) {r : ℕ}
    (hr1 : r ≠ m) (hr2 : r ≠ m + 1) : (davieGVec α m j).1 r = 0 := by
  change davieGVal α m j r = 0
  rw [davieGVal, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    singleLp_apply_ne _ hr1, singleLp_apply_ne _ hr2, smul_zero, add_zero]

theorem lp_finset_sum_apply {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)]
    {ι : Type*} (s : Finset ι) (f : ι → lp F 1) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

theorem piLp_finset_sum_apply {L : ℕ} {p : ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → PiLp (ENNReal.ofReal p) (fun _ : Fin L ↦ ℝ)) (y : Fin L) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

theorem davieU_coord_self (α : DavieParam) (k : ℕ) (x y : Fin (d k)) :
    ((davieU α k x).1 k) y = if x = y then 1 else 0 := by
  cases k with
  | zero =>
      simp only [davieU, SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
        lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        davieG0_coord_zero, davieGVec_coord_self]
      rw [← sum_split_σ_τ 0 (fun γ ↦ hadamardMat 0 γ x * hadamardMat 0 γ y),
        hadamardMat_col_ortho 0 x y]
      by_cases hxy : x = y
      · simp [hxy, d_def]
      · simp [hxy]
  | succ m =>
      simp only [davieU, SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
        lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        davieGVec_coord_succ, davieGVec_coord_self, Equiv.apply_symm_apply]
      have h1 : ∀ a : Fin (M (m + 1)),
          hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a)) *
            (boolSign (θSign m ((πIdx m).symm a)) * hadamardMat (m + 1) (σIdx (m + 1) a) y) =
          hadamardMat (m + 1) (σIdx (m + 1) a) x * hadamardMat (m + 1) (σIdx (m + 1) a) y :=
        fun a ↦ by
          calc hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a)) *
                (boolSign (θSign m ((πIdx m).symm a)) *
                  hadamardMat (m + 1) (σIdx (m + 1) a) y)
              = hadamardMat (m + 1) (σIdx (m + 1) a) x *
                  (boolSign (θSign m ((πIdx m).symm a)) ^ 2) *
                  hadamardMat (m + 1) (σIdx (m + 1) a) y := by ring
            _ = hadamardMat (m + 1) (σIdx (m + 1) a) x *
                  hadamardMat (m + 1) (σIdx (m + 1) a) y := by rw [boolSign_sq, mul_one]
      rw [Finset.sum_congr rfl fun a _ ↦ h1 a,
        ← sum_split_σ_τ (m + 1) (fun γ ↦ hadamardMat (m + 1) γ x * hadamardMat (m + 1) γ y),
        hadamardMat_col_ortho (m + 1) x y]
      have hdm : (0 : ℝ) < d (m + 1) := Nat.cast_pos.mpr (d_pos (m + 1))
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        simpa [d_def] using inv_mul_cancel₀ hdm.ne'
      · simp [hxy]

/-- Coordinate evaluation functional `φ_{α,k,x} ∈ StrongDual ℝ (davieZ α)`. -/
noncomputable def daviePhi (α : DavieParam) (k : ℕ) (x : Fin (d k)) :
    StrongDual ℝ (davieZ α) :=
  let lm : davieZ α →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (z.1 k) x
      map_add' := fun z w ↦ by simp
      map_smul' := fun c z ↦ by simp }
  lm.mkContinuous 1 fun z ↦ by
    rw [one_mul]
    have h1 : |(z.1 k) x| ≤ ‖z.1 k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.1 k) x
    have h2 : ‖z.1 k‖ ≤ ‖z.1‖ := lp.norm_apply_le_norm one_ne_zero z.1 k
    exact le_trans (by simpa [lm, Real.norm_eq_abs] using h1) h2

@[simp]
theorem daviePhi_apply (α : DavieParam) (k : ℕ) (x : Fin (d k)) (z : davieZ α) :
    daviePhi α k x z = (z.1 k) x := rfl

theorem norm_daviePhi_le (α : DavieParam) (k : ℕ) (x : Fin (d k)) :
    ‖daviePhi α k x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, daviePhi_apply, Real.norm_eq_abs]
  have h1 : |(z.1 k) x| ≤ ‖z.1 k‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.1 k) x
  have h2 : ‖z.1 k‖ ≤ ‖z.1‖ := lp.norm_apply_le_norm one_ne_zero z.1 k
  exact le_trans h1 h2

theorem daviePhi_davieU_self (α : DavieParam) (k : ℕ) (x : Fin (d k)) :
    daviePhi α k x (davieU α k x) = 1 := by
  rw [daviePhi_apply, davieU_coord_self]
  simp

theorem davie_beta_id (α : DavieParam) (k : ℕ) :
    (∑ x : Fin (d k), daviePhi α k x (davieU α k x)) / (d k : ℝ) = 1 := by
  simp only [daviePhi_davieU_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (d_pos k).ne')

end JohnsonSzankowski

end NormedSpace
