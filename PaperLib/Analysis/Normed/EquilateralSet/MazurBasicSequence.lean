module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Mazur Basic Sequences and Bounded Biorthogonal Systems

In any infinite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}` (`RCLike 𝕜`), Mazur's finite-net
and Hahn--Banach hyperplane construction produces a sequence of unit vectors `(e_n)_{n ∈ ℕ}` with
uniformly bounded partial-sum projections of basis constant at most `2`
(`PaperLib.NormedSpace.exists_mazurBasicSeq`). Extending the coordinate functionals from
`span 𝕜 (range e)` by Hahn--Banach yields a bounded biorthogonal system `(e_n, f_n)_{n ∈ ℕ}`
satisfying `‖e_n‖ = 1`, `‖f_n‖ ≤ 4`, and `f_n(e_m) = δ_{nm}`
(`PaperLib.NormedSpace.exists_bounded_biorthogonal_nat`), without requiring completeness or
separability of `E`.

## Main results

- `PaperLib.NormedSpace.exists_unit_norm_le_norm_add_smul`: Mazur's single-step quasi-orthogonality
  selection relative to any finite-dimensional subspace `F ≤ E`.
- `PaperLib.NormedSpace.exists_mazurBasicSeq`: existence of a unit-norm basic sequence with basis
  constant at most `2` in any infinite-dimensional normed space over `ℝ` or `ℂ`.
- `PaperLib.NormedSpace.exists_bounded_biorthogonal_nat`: existence of an infinite bounded
  biorthogonal sequence `(e_n, f_n)` with `‖e_n‖ = 1` and `‖f_n‖ ≤ 4`.
- `PaperLib.NormedSpace.not_exists_bounded_biorthogonal_nat_of_finiteDimensional`:
  finite-dimensional obstruction showing infinite-dimensionality is necessary.

## References

- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  DOI `10.1007/978-3-642-66557-8`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  DOI `10.1007/978-3-319-31557-7`.
- J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI `10.1007/978-1-4757-3828-5`.
-/

public section

open Finset Function Metric Set
open scoped ENNReal

namespace PaperLib.NormedSpace

section MazurSelection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_mem_ker_ne_zero {ι : Type*} [Finite ι] (hinf : ¬ FiniteDimensional 𝕜 E)
    (g : ι → StrongDual 𝕜 E) : ∃ v : E, v ≠ 0 ∧ ∀ i : ι, g i v = 0 := by
  let T : E →ₗ[𝕜] (ι → 𝕜) :=
    { toFun := fun v i ↦ g i v
      map_add' := fun u v ↦ by ext i; exact (g i).map_add u v
      map_smul' := fun c v ↦ by ext i; exact (g i).map_smul c v }
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    exact hinf (Module.Finite.of_injective T (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, hv_ne, fun i ↦ congrFun (LinearMap.mem_ker.mp hv_mem) i⟩

/-- **Mazur's basic-sequence step**: in an infinite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}`,
for every finite-dimensional subspace `F ≤ E` and every `ε > 0`, there exists a unit vector `e : E`
such that `(1 - ε) * ‖x‖ ≤ ‖x + t • e‖` for all `x ∈ F` and `t : 𝕜`. -/
theorem exists_unit_norm_le_norm_add_smul (hinf : ¬ FiniteDimensional 𝕜 E)
    (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F] {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ x ∈ F, ∀ t : 𝕜, (1 - ε) * ‖x‖ ≤ ‖x + t • e‖ := by
  classical
  let _ : NormedSpace ℝ F := RestrictScalars.normedSpace ℝ 𝕜 F
  have _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ 𝕜 F
  let η : NNReal := ⟨ε / 2, (half_pos hε₀).le⟩
  have hη : η ≠ 0 := by
    intro h
    have hcoe : (η : ℝ) = 0 := congrArg Subtype.val h
    change ε / 2 = 0 at hcoe
    linarith
  obtain ⟨N, hN_sph, hN_cov, -⟩ := TauCeti.exists_finset_isCover_sphere (E := F) hη
  have hN_norm : ∀ z : N, ‖(z.1 : E)‖ = 1 := fun z ↦ by
    have hz : z.1 ∈ sphere (0 : F) 1 := hN_sph z.2
    simpa [mem_sphere_zero_iff_norm] using hz
  choose g hg_norm hg_val using fun z : N ↦ exists_dual_vector 𝕜 (z.1 : E) (by simp [hN_norm z])
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_mem_ker_ne_zero hinf g
  let e : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  refine ⟨e, he_norm, fun x hxF t ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : F := ((‖x‖⁻¹ : ℝ) : 𝕜) • ⟨x, hxF⟩
  have hu_norm : ‖u‖ = 1 := by
    change ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ hx_pos.ne']
  have hu_sph : u ∈ sphere (0 : F) 1 := by simpa [mem_sphere_zero_iff_norm] using hu_norm
  obtain ⟨z0, hz0N, huz0⟩ := hN_cov hu_sph
  let z : N := ⟨z0, hz0N⟩
  have hz_dist : ‖(u : E) - (z.1 : E)‖ ≤ ε / 2 := by
    change edist u z0 ≤ (η : ℝ≥0∞) at huz0
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at huz0
    have hdist : dist u z0 ≤ (η : ℝ) := (ENNReal.ofReal_le_ofReal_iff (half_pos hε₀).le).mp huz0
    simpa [dist_eq_norm, Submodule.coe_sub] using hdist.trans_eq (show (η : ℝ) = ε / 2 from rfl)
  let s : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜) * t
  have hge_z : ‖(z.1 : E) + s • e‖ ≥ 1 := by
    have hgz : g z ((z.1 : E) + s • e) = 1 := by
      have hge0 : g z e = 0 := by simp [e, hv_ker z]
      rw [map_add, map_smul, hge0, smul_zero, add_zero, hg_val z, hN_norm z]
      norm_num
    have hle := (g z).le_opNorm ((z.1 : E) + s • e)
    rw [hgz, hg_norm z, norm_one, one_mul] at hle
    exact hle
  have hge_u : 1 - ε ≤ ‖(u : E) + s • e‖ := by
    have htri : ‖(z.1 : E) + s • e‖ ≤ ‖(u : E) + s • e‖ + ‖(u : E) - (z.1 : E)‖ := by
      have heq : (z.1 : E) + s • e = ((u : E) + s • e) - ((u : E) - (z.1 : E)) := by abel
      rw [heq]
      exact norm_sub_le _ _
    linarith
  have hscale : ((‖x‖⁻¹ : ℝ) : 𝕜) • (x + t • e) = (u : E) + s • e := by
    rw [smul_add, smul_smul]
    rfl
  have hnorm_scale : ‖(u : E) + s • e‖ = ‖x‖⁻¹ * ‖x + t • e‖ := by
    rw [← hscale, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
  rw [hnorm_scale, le_inv_mul_iff₀ hx_pos, mul_comm] at hge_u
  exact hge_u

end MazurSelection

section MazurSequence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private noncomputable def mazurStep (hinf : ¬ FiniteDimensional 𝕜 E) (k : ℕ) (prev : Fin k → E) :
    { e : E // ‖e‖ = 1 ∧
      ∀ x ∈ Submodule.span 𝕜 (range prev), ∀ t : 𝕜,
        (1 - (1 / 2 : ℝ) ^ (k + 2)) * ‖x‖ ≤ ‖x + t • e‖ } := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (range prev)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range prev)
  have hε₀ : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  let hex := exists_unit_norm_le_norm_add_smul hinf (Submodule.span 𝕜 (range prev)) hε₀
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def mazurPrefix (hinf : ¬ FiniteDimensional 𝕜 E) : (k : ℕ) → (Fin k → E)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (α := fun _ ↦ E) (mazurPrefix hinf k)
      (mazurStep hinf k (mazurPrefix hinf k)).1

private lemma mazurPrefix_castSucc (hinf : ¬ FiniteDimensional 𝕜 E) (k : ℕ) (i : Fin k) :
    mazurPrefix hinf (k + 1) i.castSucc = mazurPrefix hinf k i := by
  simp [mazurPrefix, Fin.snoc_castSucc]

private lemma mazurPrefix_le (hinf : ¬ FiniteDimensional 𝕜 E) {a : ℕ} (i : ℕ) (hia : i < a) :
    ∀ {m : ℕ}, a ≤ m → ∀ (him : i < m),
      mazurPrefix hinf m ⟨i, him⟩ = mazurPrefix hinf a ⟨i, hia⟩ := by
  intro m ham
  induction m, ham using Nat.le_induction with
  | base => intro _; rfl
  | succ m ham ih =>
    intro him
    have hcast : (⟨i, him⟩ : Fin (m + 1)) = (⟨i, Nat.lt_of_lt_of_le hia ham⟩ : Fin m).castSucc :=
      rfl
    rw [hcast, mazurPrefix_castSucc, ih (Nat.lt_of_lt_of_le hia ham)]

private lemma mazurPrefix_eq_of_lt (hinf : ¬ FiniteDimensional 𝕜 E) {m n : ℕ} (i : ℕ)
    (him : i < m) (hin : i < n) :
    mazurPrefix hinf m ⟨i, him⟩ = mazurPrefix hinf n ⟨i, hin⟩ := by
  rcases le_total m n with hmn | hnm
  · exact (mazurPrefix_le hinf i him hmn hin).symm
  · exact mazurPrefix_le hinf i hin hnm him

private noncomputable def mazurSeq (hinf : ¬ FiniteDimensional 𝕜 E) (k : ℕ) : E :=
  (mazurStep hinf k (mazurPrefix hinf k)).1

private lemma mazurPrefix_apply (hinf : ¬ FiniteDimensional 𝕜 E) (k : ℕ) (i : Fin k) :
    mazurPrefix hinf k i = mazurSeq hinf i.1 := by
  have h1 : mazurPrefix hinf k i = mazurPrefix hinf (i.1 + 1) ⟨i.1, Nat.lt_succ_self i.1⟩ :=
    mazurPrefix_eq_of_lt hinf i.1 i.2 (Nat.lt_succ_self i.1)
  have h2 : mazurPrefix hinf (i.1 + 1) ⟨i.1, Nat.lt_succ_self i.1⟩ = mazurSeq hinf i.1 := by
    change Fin.snoc (α := fun _ ↦ E) (mazurPrefix hinf i.1)
      (mazurStep hinf i.1 (mazurPrefix hinf i.1)).1 (Fin.last i.1) = _
    simp [mazurSeq]
  exact h1.trans h2

private lemma sum_pow_half_shift_lt (a N : ℕ) :
    ∑ j ∈ Finset.Ico a N, (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (a + 1) := by
  rcases le_or_gt N a with hNa | haN
  · rw [Finset.Ico_eq_empty_of_le hNa, Finset.sum_empty]
    positivity
  · have hsum : ∀ {m : ℕ}, a ≤ m →
        ∑ j ∈ Finset.Ico a m, (1 / 2 : ℝ) ^ (j + 2) =
          (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (m + 1) := by
      intro m ham
      induction m, ham using Nat.le_induction with
      | base => simp
      | succ m ham ih =>
        rw [Finset.sum_Ico_succ_top ham, ih]
        ring
    rw [hsum haN.le]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, 0 ≤ ε i ∧ ε i ≤ 1) :
    1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, (1 - ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ ε a := (hε a (Finset.mem_insert_self a s)).1
    have ha1 : 0 ≤ 1 - ε a := sub_nonneg.mpr (hε a (Finset.mem_insert_self a s)).2
    have ih' := ih fun i hi ↦ hε i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - ε a) * (1 - ∑ i ∈ s, ε i) ≤ (1 - ε a) * ∏ i ∈ s, (1 - ε i) :=
      mul_le_mul_of_nonneg_left ih' ha1
    have hsum_nn : 0 ≤ ∑ i ∈ s, ε i :=
      Finset.sum_nonneg fun i hi ↦ (hε i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

private lemma half_le_prod_mazur (k N : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico (k + 1) (N + 1), (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
  have h1 : ∑ j ∈ Finset.Ico (k + 1) (N + 1), (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    sum_pow_half_shift_lt (k + 1) (N + 1)
  have h2 : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa using this
  have h3 := one_sub_sum_le_prod (Finset.Ico (k + 1) (N + 1)) (fun j ↦ (1 / 2 : ℝ) ^ (j + 2))
    fun j _ ↦ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  linarith

/-- **Mazur's basic sequence theorem**: every infinite-dimensional normed space `E` over
`𝕜 ∈ {ℝ, ℂ}` contains a linearly independent sequence of unit vectors `(e_n)_{n ∈ ℕ}` whose
initial partial-sum projections satisfy `‖∑_{i ≤ k} c_i e_i‖ ≤ 2 ‖∑_{i ≤ N} c_i e_i‖` for all
`k ≤ N`. -/
theorem exists_mazurBasicSeq (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ e : ℕ → E, (∀ n, ‖e n‖ = 1) ∧ LinearIndependent 𝕜 e ∧
      ∀ (k N : ℕ), k ≤ N → ∀ c : ℕ → 𝕜,
        ‖∑ i ∈ Finset.range (k + 1), c i • e i‖ ≤ 2 * ‖∑ i ∈ Finset.range (N + 1), c i • e i‖ := by
  let e : ℕ → E := mazurSeq hinf
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ (mazurStep hinf n (mazurPrefix hinf n)).2.1
  have he_step : ∀ (m : ℕ) (c : ℕ → 𝕜),
      (1 - (1 / 2 : ℝ) ^ (m + 2)) * ‖∑ i ∈ Finset.range m, c i • e i‖ ≤
        ‖∑ i ∈ Finset.range (m + 1), c i • e i‖ := fun m c ↦ by
    have hmem : (∑ i ∈ Finset.range m, c i • e i) ∈
        Submodule.span 𝕜 (range (mazurPrefix hinf m)) := by
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩
      exact mazurPrefix_apply hinf m ⟨i, Finset.mem_range.mp hi⟩
    rw [Finset.sum_range_succ]
    exact (mazurStep hinf m (mazurPrefix hinf m)).2.2 _ hmem (c m)
  have he_prod : ∀ (k N : ℕ), k ≤ N → ∀ c : ℕ → 𝕜,
      (∏ j ∈ Finset.Ico (k + 1) (N + 1), (1 - (1 / 2 : ℝ) ^ (j + 2))) *
        ‖∑ i ∈ Finset.range (k + 1), c i • e i‖ ≤
        ‖∑ i ∈ Finset.range (N + 1), c i • e i‖ := by
    intro k N hkN c
    induction N, hkN using Nat.le_induction with
    | base => simp
    | succ N hkN ih =>
      rw [Finset.prod_Ico_succ_top (by omega)]
      have hfactor_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (N + 1 + 2) :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left ih hfactor_nn
      calc (∏ j ∈ Finset.Ico (k + 1) (N + 1), (1 - (1 / 2 : ℝ) ^ (j + 2))) *
            (1 - (1 / 2 : ℝ) ^ (N + 1 + 2)) * ‖∑ i ∈ Finset.range (k + 1), c i • e i‖
          = (1 - (1 / 2 : ℝ) ^ (N + 1 + 2)) *
              ((∏ j ∈ Finset.Ico (k + 1) (N + 1), (1 - (1 / 2 : ℝ) ^ (j + 2))) *
                ‖∑ i ∈ Finset.range (k + 1), c i • e i‖) := by ring
        _ ≤ (1 - (1 / 2 : ℝ) ^ (N + 1 + 2)) *
              ‖∑ i ∈ Finset.range (N + 1), c i • e i‖ := h1
        _ ≤ ‖∑ i ∈ Finset.range (N + 1 + 1), c i • e i‖ := he_step (N + 1) c
  have he_proj : ∀ (k N : ℕ), k ≤ N → ∀ c : ℕ → 𝕜,
      ‖∑ i ∈ Finset.range (k + 1), c i • e i‖ ≤ 2 * ‖∑ i ∈ Finset.range (N + 1), c i • e i‖ := by
    intro k N hkN c
    have hmul : (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range (k + 1), c i • e i‖ ≤
        ‖∑ i ∈ Finset.range (N + 1), c i • e i‖ :=
      (mul_le_mul_of_nonneg_right (half_le_prod_mazur k N) (norm_nonneg _)).trans
        (he_prod k N hkN c)
    linarith
  have he_li : LinearIndependent 𝕜 e := by
    refine linearIndependent_iff'.mpr fun s c hsum i hi ↦ ?_
    let N : ℕ := s.sup id
    have hs_sub : s ⊆ Finset.range (N + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    let c' : ℕ → 𝕜 := fun j ↦ if j ∈ s then c j else 0
    have hsumN : ∑ j ∈ Finset.range (N + 1), c' j • e j = 0 := by
      have : ∑ j ∈ Finset.range (N + 1), c' j • e j = ∑ j ∈ s, c j • e j := by
        rw [← Finset.sum_subset hs_sub]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [c', hj]
        · intro j _ hjs; simp [c', hjs]
      rw [this, hsum]
    have hi_le : i ≤ N := Finset.le_sup (f := id) hi
    have hci_norm : ‖c' i • e i‖ = 0 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · have h0 := he_proj 0 N hi_le c'
        rw [hsumN, norm_zero, mul_zero, Finset.range_one, Finset.sum_singleton] at h0
        exact le_antisymm h0 (norm_nonneg _)
      · have h1 := he_proj i N hi_le c'
        have h2 := he_proj (i - 1) N (Nat.le_trans (Nat.pred_le i) hi_le) c'
        rw [hsumN, norm_zero, mul_zero] at h1 h2
        have h1' : ∑ j ∈ Finset.range (i + 1), c' j • e j = 0 :=
          norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
        have h2' : ∑ j ∈ Finset.range i, c' j • e j = 0 := by
          rw [show i = (i - 1) + 1 by omega]
          exact norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))
        rw [Finset.sum_range_succ, h2', zero_add] at h1'
        simp [h1']
    rw [norm_smul, he_norm i, mul_one, norm_eq_zero] at hci_norm
    simpa [c', hi] using hci_norm
  exact ⟨e, he_norm, he_li, he_proj⟩

/-- **Existence of infinite bounded biorthogonal systems**: every infinite-dimensional normed space
`E` over `𝕜 ∈ {ℝ, ℂ}` admits sequences `e : ℕ → E` and `f : ℕ → StrongDual 𝕜 E` with
`‖e n‖ = 1`, `‖f n‖ ≤ 4`, and `f n (e m) = δ_{nm}`. -/
theorem exists_bounded_biorthogonal_nat (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖e n‖ = 1) ∧ (∀ n, ‖f n‖ ≤ 4) ∧
      ∀ n m, f n (e m) = if n = m then 1 else 0 := by
  classical
  obtain ⟨e, he_norm, he_li, he_proj⟩ := exists_mazurBasicSeq (𝕜 := 𝕜) hinf
  let Y : Submodule 𝕜 E := Submodule.span 𝕜 (range e)
  let b := Module.Basis.span he_li
  have hb_eq : ∀ n, (b n : E) = e n := fun n ↦
    congrArg Subtype.val (Module.Basis.span_apply he_li n)
  have hcoord : ∀ n (y : Y), ‖b.repr y n‖ ≤ 4 * ‖y‖ := fun n y ↦ by
    let s : Finset ℕ := (b.repr y).support
    let N : ℕ := max n (s.sup id)
    let c : ℕ → 𝕜 := fun i ↦ b.repr y i
    have hy_sum : (y : E) = ∑ i ∈ Finset.range (N + 1), c i • e i := by
      have hs_sub : s ⊆ Finset.range (N + 1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans
          (le_max_right _ _)))
      have hy_b : y = ∑ i ∈ s, c i • b i := by
        simpa [s, c, Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr y).symm
      calc (y : E) = ∑ i ∈ s, c i • (b i : E) := by
            conv_lhs => rw [hy_b]
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        _ = ∑ i ∈ s, c i • e i := Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq]
        _ = ∑ i ∈ Finset.range (N + 1), c i • e i := by
            refine Finset.sum_subset hs_sub fun i _ his ↦ ?_
            have hci0 : c i = 0 := Finsupp.notMem_support_iff.mp his
            simp [hci0]
    have hnorm_cn : ‖c n‖ = ‖c n • e n‖ := by rw [norm_smul, he_norm n, mul_one]
    rw [hnorm_cn]
    change ‖c n • e n‖ ≤ 4 * ‖(y : E)‖
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 := he_proj 0 N (le_max_left 0 _) c
      rw [← hy_sum, Finset.range_one, Finset.sum_singleton] at h0
      exact h0.trans (by linarith [norm_nonneg (y : E)])
    · have h1 := he_proj n N (le_max_left n _) c
      have h2 := he_proj (n - 1) N (Nat.le_trans (Nat.pred_le n) (le_max_left n _)) c
      rw [← hy_sum] at h1 h2
      have h2' : ‖∑ i ∈ Finset.range n, c i • e i‖ ≤ 2 * ‖(y : E)‖ := by
        simpa [show n - 1 + 1 = n by omega] using h2
      have hcn : c n • e n =
          (∑ i ∈ Finset.range (n + 1), c i • e i) - ∑ i ∈ Finset.range n, c i • e i := by
        rw [Finset.sum_range_succ]; abel
      rw [hcn]
      exact (norm_sub_le _ _).trans (by linarith)
  let φ : ℕ → StrongDual 𝕜 Y := fun n ↦
    ((Finsupp.lapply n).comp b.repr.toLinearMap).mkContinuous 4 (hcoord n)
  have hφ_ext : ∀ n, ∃ g : StrongDual 𝕜 E, (∀ y : Y, g y = φ n y) ∧ ‖g‖ = ‖φ n‖ :=
    fun n ↦ exists_extension_norm_eq Y (φ n)
  choose f hf_eq hf_norm using hφ_ext
  refine ⟨e, f, he_norm, fun n ↦ ?_, fun n m ↦ ?_⟩
  · rw [hf_norm n]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (hcoord n)
  · have hmem : e m ∈ Y := Submodule.subset_span (mem_range_self m)
    change f n (⟨e m, hmem⟩ : Y) = if n = m then 1 else 0
    rw [hf_eq n ⟨e m, hmem⟩]
    change b.repr ⟨e m, hmem⟩ n = if n = m then 1 else 0
    have heq : (⟨e m, hmem⟩ : Y) = b m := Subtype.ext (hb_eq m).symm
    rw [heq, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hnm : n = m
    · subst hnm; simp
    · have hmn : m ≠ n := Ne.symm hnm
      simp [hnm, hmn]

/-- Finite-dimensional spaces admit no infinite biorthogonal sequence `e : ℕ → E`, `f : ℕ → E^*`. -/
theorem not_exists_bounded_biorthogonal_nat_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    ¬ ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E), ∀ n m, f n (e m) = if n = m then 1 else 0 := by
  rintro ⟨e, f, h⟩
  have hli : LinearIndependent 𝕜 e := by
    refine linearIndependent_iff'.mpr fun s c hsum i hi ↦ ?_
    have hfi := congrArg (f i) hsum
    simp only [map_sum, map_smul, map_zero] at hfi
    have hsum' : ∑ j ∈ s, c j • f i (e j) = ∑ j ∈ s, if j = i then c j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [h i j, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          simp [hji, hij]
    rw [hsum', Finset.sum_ite_eq'] at hfi
    simpa [hi] using hfi
  have hcard : ∀ N : ℕ, N ≤ Module.finrank 𝕜 E := fun N ↦ by
    have hli_fin : LinearIndependent 𝕜 (fun i : Fin N ↦ e i.1) :=
      hli.comp Fin.val Fin.val_injective
    simpa using hli_fin.fintype_card_le_finrank
  exact absurd (hcard (Module.finrank 𝕜 E + 1)) (by omega)

end MazurSequence

end PaperLib.NormedSpace
