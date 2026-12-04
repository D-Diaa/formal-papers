/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Lineability.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Analysis.Normed.Lineability.SequenceDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mackey–Lacey Banach Dimension and Disjoint-Support `ℓ¹` Block Synthesis

This module proves under standard Lean axioms that every infinite-dimensional Banach space over
an `RCLike` scalar field (`ℝ` or `ℂ`) has algebraic dimension at least the continuum `𝔠`
(the Mackey–Lacey theorem), develops the isometric `ℓ¹` block-synthesis operator for unit vectors
supported on pairwise disjoint coordinate blocks, and exhibits the incomplete normed space of
finitely supported sequences in `ℓᵖ(ℕ; 𝕜)` of algebraic dimension `ℵ₀ < 𝔠` to establish the
necessity of completeness.

## Main definitions

* `PaperLib.lp.disjointBlockLI`: the linear isometry
  `lp (fun _ : κ ↦ 𝕜) 1 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 1` synthesizing disjointly supported unit
  vectors `(x k)_{k ∈ κ}`.
* `PaperLib.lp.finSuppSubmodule`: the `𝕜`-submodule of finitely supported sequences in
  `lp (fun _ : ι ↦ 𝕜) p`.

## Main results

* `PaperLib.NormedSpace.continuum_le_rank_of_infinite`,
  `PaperLib.NormedSpace.continuum_le_rank_of_not_finite`: every infinite-dimensional complete
  normed space over an `RCLike` field has algebraic dimension at least `𝔠`.
* `PaperLib.NormedSpace.rank_eq_continuum_of_le_continuum`,
  `PaperLib.NormedSpace.rank_eq_continuum_of_separable`: every infinite-dimensional Banach space of
  cardinality at most `𝔠` (in particular, every infinite-dimensional separable Banach space) has
  algebraic dimension equal to `𝔠`.
* `PaperLib.Set.IsSpaceable.isLineable_continuum`,
  `PaperLib.Set.isSpaceable_iff_isCardinalSpaceable_continuum`: every spaceable subset of a Banach
  space is `𝔠`-lineable, and when `#E ≤ 𝔠` spaceability coincides with `𝔠`-spaceability.
* `PaperLib.lp.disjointBlockLI_apply_of_mem`,
  `PaperLib.lp.disjointBlockLI_apply_of_forall_notMem`, `PaperLib.lp.hasSum_disjointBlockLI_apply`,
  `PaperLib.lp.disjointBlockLI_def`, `PaperLib.lp.disjointBlockLI_single`,
  `PaperLib.lp.isClosed_range_disjointBlockLI`,
  `PaperLib.lp.rank_range_disjointBlockLI_eq_continuum`: coordinate, closed-range, and
  continuum-dimension API for `PaperLib.lp.disjointBlockLI`.
* `PaperLib.Set.isSpaceable_of_disjointBlockLI`,
  `PaperLib.Set.isCardinalSpaceable_continuum_of_disjointBlockLI`: spaceability and
  `𝔠`-spaceability criteria in `ℓ¹` from disjoint-support block synthesis.
* `PaperLib.lp.rank_finSuppSubmodule_nat`, `PaperLib.lp.rank_finSuppSubmodule_nat_lt_continuum`,
  `PaperLib.lp.not_completeSpace_finSuppSubmodule_nat`: the incomplete normed subspace of finitely
  supported sequences in `ℓᵖ(ℕ; 𝕜)` has algebraic dimension `ℵ₀ < 𝔠`, showing that completeness is
  essential in the Mackey–Lacey theorem.

## References

* R. Aron, V. I. Gurariy, and J. B. Seoane, *Lineability and spaceability of sets of functions on
  R*, Proceedings of the American Mathematical Society 133 (2004), no. 3, 795–803,
  DOI: 10.1090/s0002-9939-04-07533-1.
* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* H. E. Lacey, *The Hamel Dimension of any Infinite Dimensional Separable Banach Space is c*, The
  American Mathematical Monthly 80 (1973), no. 3, 298, DOI: 10.2307/2318458.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

open scoped Cardinal ENNReal Topology
open Function

/-! ### Mackey–Lacey theorem on algebraic dimension of infinite-dimensional Banach spaces -/

namespace PaperLib.NormedSpace

section MackeyLacey

private noncomputable def biorthogonalStep {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] (h : ℵ₀ ≤ Module.rank 𝕜 E) (n : ℕ)
    (e₀ : Fin n → E) (f₀ : Fin n → E →L[𝕜] 𝕜)
    (hbi₀ : ∀ i j : Fin n, f₀ i (e₀ j) = if i = j then 1 else 0) :
    { p : E × (E →L[𝕜] 𝕜) //
      ‖p.1‖ ≤ (1 / 2 : ℝ) ^ n ∧
      (∀ i : Fin n, f₀ i p.1 = 0) ∧
      (∀ j : Fin n, p.2 (e₀ j) = 0) ∧
      p.2 p.1 = 1 } := by
  let ψ : E →ₗ[𝕜] (Fin n → 𝕜) := LinearMap.pi fun i ↦ (f₀ i).toLinearMap
  have hnot_inj : ¬ Function.Injective ψ := by
    intro hinj
    have hfin : FiniteDimensional 𝕜 E := FiniteDimensional.of_injective ψ hinj
    exact (Module.rank_lt_aleph0 𝕜 E).not_ge h
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  let x₀ : E := (Submodule.exists_mem_ne_zero_of_ne_bot hker_ne).choose
  have hx₀_mem : x₀ ∈ LinearMap.ker ψ :=
    (Submodule.exists_mem_ne_zero_of_ne_bot hker_ne).choose_spec.1
  have hx₀_ne : x₀ ≠ 0 :=
    (Submodule.exists_mem_ne_zero_of_ne_bot hker_ne).choose_spec.2
  have hmax_pos : (0 : ℝ) < max 1 ‖x₀‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x₀‖)
  let c : ℝ := ((2 : ℝ) ^ n * max 1 ‖x₀‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (pow_pos two_pos n) hmax_pos)
  let en : E := (c : 𝕜) • x₀
  have hen_ne : en ≠ 0 :=
    smul_ne_zero (_root_.RCLike.ofReal_ne_zero.mpr hc_pos.ne') hx₀_ne
  have hen_norm : ‖en‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [norm_smul, _root_.RCLike.norm_ofReal, abs_of_pos hc_pos]
    calc ((2 : ℝ) ^ n * max 1 ‖x₀‖)⁻¹ * ‖x₀‖
        ≤ ((2 : ℝ) ^ n * max 1 ‖x₀‖)⁻¹ * max 1 ‖x₀‖ := by
          gcongr
          exact le_max_right 1 ‖x₀‖
      _ = ((2 : ℝ) ^ n)⁻¹ := by
          rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hmax_pos.ne', one_mul]
      _ = (1 / 2 : ℝ) ^ n := by
          rw [one_div, inv_pow]
  have hf₀_en : ∀ i : Fin n, f₀ i en = 0 := by
    intro i
    have hx₀_i : f₀ i x₀ = 0 := congrFun (LinearMap.mem_ker.mp hx₀_mem) i
    simp [en, hx₀_i]
  let e' : Fin (n + 1) → E := Fin.snoc e₀ en
  have he'_li : _root_.LinearIndependent 𝕜 e' := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    rw [Fin.sum_univ_castSucc] at ha
    simp only [e', Fin.snoc_castSucc, Fin.snoc_last] at ha
    have ha_cast : ∀ j : Fin n, a j.castSucc = 0 := by
      intro j
      have hj := congrArg (f₀ j) ha
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, hf₀_en j, mul_zero,
        add_zero] at hj
      have hsum : (∑ i : Fin n, a i.castSucc * f₀ j (e₀ i)) = a j.castSucc := by
        rw [Finset.sum_eq_single j]
        · simp [hbi₀ j j]
        · intro i _ hij
          simp [hbi₀ j i, hij.symm]
        · intro hj_not
          exact False.elim (hj_not (Finset.mem_univ j))
      exact hsum ▸ hj
    have hsum_zero : (∑ i : Fin n, a i.castSucc • e₀ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [ha_cast i]
    rw [hsum_zero, zero_add] at ha
    have ha_last : a (Fin.last n) = 0 := (smul_eq_zero.mp ha).resolve_right hen_ne
    intro i
    exact Fin.lastCases ha_last ha_cast i
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (_root_.Set.range e')
  let B : Module.Basis (Fin (n + 1)) 𝕜 S := Module.Basis.span he'_li
  have : FiniteDimensional 𝕜 S := Module.Finite.of_basis B
  let φ₀ : StrongDual 𝕜 S := (B.coord (Fin.last n)).toContinuousLinearMap
  let fn : E →L[𝕜] 𝕜 := (exists_extension_norm_eq S φ₀).choose
  have hfn_ext : ∀ x : S, fn x = φ₀ x := (exists_extension_norm_eq S φ₀).choose_spec.1
  have hfn_e' : ∀ j : Fin (n + 1), fn (e' j) = if j = Fin.last n then 1 else 0 := by
    intro j
    have hBj : (B j : E) = e' j := congrArg Subtype.val (Module.Basis.span_apply he'_li j)
    rw [← hBj, hfn_ext (B j)]
    simp [φ₀, Module.Basis.coord_apply, Finsupp.single_apply]
  refine ⟨(en, fn), hen_norm, hf₀_en, ?_, ?_⟩
  · intro j
    have hj := hfn_e' j.castSucc
    simpa [e', Fin.snoc_castSucc, Fin.castSucc_ne_last j] using hj
  · have hlast := hfn_e' (Fin.last n)
    simpa [e', Fin.snoc_last] using hlast

private noncomputable def biorthogonalPrefix {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] (h : ℵ₀ ≤ Module.rank 𝕜 E) :
    (n : ℕ) → { ef : (Fin n → E) × (Fin n → E →L[𝕜] 𝕜) //
      (∀ i : Fin n, ‖ef.1 i‖ ≤ (1 / 2 : ℝ) ^ (i : ℕ)) ∧
      (∀ i j : Fin n, ef.2 i (ef.1 j) = if i = j then 1 else 0) }
  | 0 => ⟨(Fin.elim0, Fin.elim0), ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | n + 1 =>
    let prev := biorthogonalPrefix h n
    let step := biorthogonalStep h n prev.1.1 prev.1.2 prev.2.2
    ⟨(Fin.snoc prev.1.1 step.1.1, Fin.snoc prev.1.2 step.1.2),
      ⟨fun i ↦ Fin.lastCases (by simpa using step.2.1)
        (fun k ↦ by simpa [Fin.val_castSucc] using prev.2.1 k) i,
       fun i j ↦ Fin.lastCases
        (Fin.lastCases (by simpa using step.2.2.2.2)
          (fun m ↦ by simpa [(Fin.castSucc_ne_last m).symm] using step.2.2.2.1 m) j)
        (fun k ↦ Fin.lastCases
          (by simpa [Fin.castSucc_ne_last k] using step.2.2.1 k)
          (fun m ↦ by simpa [Fin.castSucc_inj] using prev.2.2 k m) j) i⟩⟩

private theorem biorthogonalPrefix_fst_eq {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] (h : ℵ₀ ≤ Module.rank 𝕜 E) {k m : ℕ} (hkm : k < m) :
    (biorthogonalPrefix h m).val.1 ⟨k, hkm⟩ =
      (biorthogonalPrefix h (k + 1)).val.1 (Fin.last k) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero k hkm)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have hcast : (⟨k, hkm⟩ : Fin (m + 1)) = (⟨k, hlt⟩ : Fin m).castSucc := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ ↦ E) (biorthogonalPrefix h m).val.1 _
        (Fin.castSucc ⟨k, hlt⟩) = _
      rw [Fin.snoc_castSucc]
      exact ih hlt
    · rfl

private theorem biorthogonalPrefix_snd_eq {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] (h : ℵ₀ ≤ Module.rank 𝕜 E) {k m : ℕ} (hkm : k < m) :
    (biorthogonalPrefix h m).val.2 ⟨k, hkm⟩ =
      (biorthogonalPrefix h (k + 1)).val.2 (Fin.last k) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero k hkm)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have hcast : (⟨k, hkm⟩ : Fin (m + 1)) = (⟨k, hlt⟩ : Fin m).castSucc := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ ↦ E →L[𝕜] 𝕜) (biorthogonalPrefix h m).val.2 _
        (Fin.castSucc ⟨k, hlt⟩) = _
      rw [Fin.snoc_castSucc]
      exact ih hlt
    · rfl

/-- **Mackey–Lacey theorem**: every infinite-dimensional complete normed space over an `RCLike`
scalar field (`ℝ` or `ℂ`) has algebraic dimension at least the continuum `𝔠`. -/
theorem continuum_le_rank_of_infinite {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] [CompleteSpace E] (h : ℵ₀ ≤ Module.rank 𝕜 E) :
    𝔠 ≤ Module.rank 𝕜 E := by
  let e (n : ℕ) : E := (biorthogonalPrefix h (n + 1)).val.1 (Fin.last n)
  let f (n : ℕ) : E →L[𝕜] 𝕜 := (biorthogonalPrefix h (n + 1)).val.2 (Fin.last n)
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ 1 := by
    intro n
    have hn : ‖e n‖ ≤ (1 / 2 : ℝ) ^ n := by
      simpa using (biorthogonalPrefix h (n + 1)).property.1 (Fin.last n)
    exact hn.trans (pow_le_one₀ (by positivity) (by norm_num))
  have hbi : ∀ k m : ℕ, f k (e m) = if k = m then 1 else 0 := by
    intro k m
    let N := max k m + 1
    have hk : k < N := Nat.lt_succ_of_le (le_max_left k m)
    have hm : m < N := Nat.lt_succ_of_le (le_max_right k m)
    have hfk : f k = (biorthogonalPrefix h N).val.2 ⟨k, hk⟩ :=
      (biorthogonalPrefix_snd_eq h hk).symm
    have hem : e m = (biorthogonalPrefix h N).val.1 ⟨m, hm⟩ :=
      (biorthogonalPrefix_fst_eq h hm).symm
    rw [hfk, hem, (biorthogonalPrefix h N).property.2 ⟨k, hk⟩ ⟨m, hm⟩]
    simp [Fin.ext_iff]
  let u (r : _root_.Set.Ioo (0 : ℝ) 1) (n : ℕ) : E := ((r.1 ^ n : ℝ) : 𝕜) • e n
  have hu_sum : ∀ r : _root_.Set.Ioo (0 : ℝ) 1, Summable (u r) := by
    intro r
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one r.2.1.le r.2.2) fun n ↦ ?_
    rw [norm_smul, _root_.RCLike.norm_ofReal, abs_of_nonneg (pow_nonneg r.2.1.le n)]
    exact mul_le_of_le_one_right (pow_nonneg r.2.1.le n) (he_norm n)
  let v (r : _root_.Set.Ioo (0 : ℝ) 1) : E := ∑' n : ℕ, u r n
  have hfv : ∀ (r : _root_.Set.Ioo (0 : ℝ) 1) (k : ℕ), f k (v r) = PaperLib.lp.geomSeq 𝕜 r.1 k := by
    intro r k
    have hmap : HasSum (fun n : ℕ ↦ f k (u r n)) (f k (v r)) := (hu_sum r).hasSum.mapL (f k)
    have hterm : (fun n : ℕ ↦ f k (u r n)) =
        fun n : ℕ ↦ if n = k then ((r.1 ^ k : ℝ) : 𝕜) else 0 := by
      ext n
      simp only [u, map_smul, smul_eq_mul, hbi k n]
      by_cases hnk : n = k
      · subst hnk
        simp
      · have hkn : k ≠ n := Ne.symm hnk
        simp [hnk, hkn]
    rw [hterm] at hmap
    rw [hmap.unique (hasSum_ite_eq k ((r.1 ^ k : ℝ) : 𝕜)), PaperLib.lp.geomSeq_apply]
  let Φ : E →ₗ[𝕜] (ℕ → 𝕜) := LinearMap.pi fun k : ℕ ↦ (f k).toLinearMap
  have hΦv : Φ ∘ v = (_root_.lpSubmodule 𝕜 (fun _ : ℕ ↦ 𝕜) 1).subtype ∘
      (fun r : _root_.Set.Ioo (0 : ℝ) 1 ↦
        PaperLib.lp.geomLp 𝕜 (p := 1) one_ne_zero r.2.1.le r.2.2) := by
    funext r
    ext k
    change f k (v r) = PaperLib.lp.geomLp 𝕜 (p := 1) one_ne_zero r.2.1.le r.2.2 k
    rw [hfv r k, PaperLib.lp.geomSeq_apply, PaperLib.lp.geomLp_apply]
  have hli_seq : _root_.LinearIndependent 𝕜
      ((_root_.lpSubmodule 𝕜 (fun _ : ℕ ↦ 𝕜) 1).subtype ∘
        fun r : _root_.Set.Ioo (0 : ℝ) 1 ↦
          PaperLib.lp.geomLp 𝕜 (p := 1) one_ne_zero r.2.1.le r.2.2) :=
    (PaperLib.lp.linearIndependent_geomLp 𝕜 (p := 1) one_ne_zero).map'
      (_root_.lpSubmodule 𝕜 (fun _ : ℕ ↦ 𝕜) 1).subtype (Submodule.ker_subtype _)
  have hli_v : _root_.LinearIndependent 𝕜 v := by
    refine _root_.LinearIndependent.of_comp Φ ?_
    rwa [hΦv]
  have hle := hli_v.cardinal_lift_le_rank
  simpa [_root_.Cardinal.mk_Ioo_real zero_lt_one] using hle

/-- Every complete normed space over an `RCLike` scalar field that is not finite-dimensional has
algebraic dimension at least `𝔠`. -/
theorem continuum_le_rank_of_not_finite {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] [CompleteSpace E] (h : ¬ Module.Finite 𝕜 E) :
    𝔠 ≤ Module.rank 𝕜 E :=
  continuum_le_rank_of_infinite (not_lt.mp (mt Module.rank_lt_aleph0_iff.mp h))

/-- Every infinite-dimensional complete normed space over an `RCLike` scalar field of cardinality
at most `𝔠` has algebraic dimension equal to `𝔠`. -/
theorem rank_eq_continuum_of_le_continuum {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] [CompleteSpace E] (hcard : #E ≤ 𝔠) (h : ℵ₀ ≤ Module.rank 𝕜 E) :
    Module.rank 𝕜 E = 𝔠 :=
  le_antisymm ((rank_le_card 𝕜 E).trans hcard) (continuum_le_rank_of_infinite h)

/-- Every infinite-dimensional separable complete normed space over an `RCLike` scalar field has
algebraic dimension equal to `𝔠`. -/
theorem rank_eq_continuum_of_separable {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] [CompleteSpace E] [_root_.TopologicalSpace.SeparableSpace E]
    (h : ℵ₀ ≤ Module.rank 𝕜 E) :
    Module.rank 𝕜 E = 𝔠 := by
  rcases _root_.TopologicalSpace.exists_countable_dense E with ⟨S, hS_cnt, hS_dense⟩
  have hS_card : #S ≤ 𝔠 := (_root_.Cardinal.le_aleph0_iff_set_countable.mpr hS_cnt).trans
    _root_.Cardinal.aleph0_le_continuum
  have hE_card : #E ≤ 𝔠 := by
    have hcl : #(closure S) ≤ 𝔠 := PaperLib.Cardinal.mk_closure_le_continuum hS_card
    rwa [hS_dense.closure_eq, _root_.Cardinal.mk_univ] at hcl
  exact rank_eq_continuum_of_le_continuum hE_card h

end MackeyLacey

end PaperLib.NormedSpace

namespace PaperLib.Set

section BanachSpaceability

/-- Every spaceable subset of a complete normed space over an `RCLike` scalar field is
`𝔠`-lineable. -/
theorem IsSpaceable.isLineable_continuum {𝕜 E : Type*} [_root_.RCLike 𝕜] [NormedAddCommGroup E]
    [_root_.NormedSpace 𝕜 E] [CompleteSpace E] {A : _root_.Set E} (hA : IsSpaceable 𝕜 A) :
    IsLineable 𝕜 A 𝔠 := by
  rcases isSpaceable_iff.mp hA with ⟨W, hW_closed, hW_inf, hWA⟩
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_cont : 𝔠 ≤ Module.rank 𝕜 W := PaperLib.NormedSpace.continuum_le_rank_of_infinite hW_inf
  have huniv : IsLineable 𝕜 (_root_.Set.univ : _root_.Set W) 𝔠 :=
    (isPairLineable_univ zero_le hW_cont).isLineable_right
  rcases isLineable_iff.mp huniv with ⟨U, hU_rank, _⟩
  refine isLineable_iff.mpr ⟨U.map W.subtype, ?_, ?_⟩
  · exact (U.equivMapOfInjective W.subtype Subtype.val_injective).rank_eq.symm.trans hU_rank
  · rintro _ ⟨u, _, rfl⟩
    exact hWA u.2

/-- In a complete normed space of cardinality at most `𝔠` over an `RCLike` scalar field, a subset
is spaceable if and only if it is `𝔠`-spaceable. -/
theorem isSpaceable_iff_isCardinalSpaceable_continuum {𝕜 E : Type*} [_root_.RCLike 𝕜]
    [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] [CompleteSpace E] {A : _root_.Set E}
    (hcard : #E ≤ 𝔠) :
    IsSpaceable 𝕜 A ↔ IsCardinalSpaceable 𝕜 A 𝔠 := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA.isSpaceable _root_.Cardinal.aleph0_le_continuum⟩
  rcases isSpaceable_iff.mp hA with ⟨W, hW_closed, hW_inf, hWA⟩
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_card : #W ≤ 𝔠 := (_root_.Cardinal.mk_le_of_injective Subtype.val_injective).trans hcard
  exact isCardinalSpaceable_iff.mpr
    ⟨W, hW_closed, PaperLib.NormedSpace.rank_eq_continuum_of_le_continuum hW_card hW_inf, hWA⟩

end BanachSpaceability

end PaperLib.Set

/-! ### Disjoint-support `ℓ¹` isometric block synthesis -/

namespace PaperLib.lp

section DisjointBlock

private noncomputable def disjointBlockCoord {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    (D : κ → _root_.Set ι) (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1)
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) (i : ι) : 𝕜 := by
  classical
  exact if h : ∃ k, i ∈ D k then t h.choose * x h.choose i else 0

private theorem disjointBlockCoord_of_mem {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} (hD : Pairwise (Disjoint on D))
    {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1}
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) {k : κ} {i : ι} (hi : i ∈ D k) :
    disjointBlockCoord D x t i = t k * x k i := by
  classical
  dsimp only [disjointBlockCoord]
  split_ifs with hex
  · have heq : hex.choose = k := by
      by_contra hne
      exact _root_.Set.disjoint_left.mp (hD hne) hex.choose_spec hi
    rw [heq]
  · exact False.elim (hex ⟨k, hi⟩)

private theorem disjointBlockCoord_of_forall_notMem {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1}
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) {i : ι} (hi : ∀ k, i ∉ D k) :
    disjointBlockCoord D x t i = 0 := by
  classical
  dsimp only [disjointBlockCoord]
  split_ifs with hex
  · rcases hex with ⟨k, hk⟩
    exact False.elim (hi k hk)
  · rfl

private theorem hasSum_norm_disjointBlockCoord {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} (hD : Pairwise (Disjoint on D))
    {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1} (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) :
    HasSum (fun i : ι ↦ ‖disjointBlockCoord D x t i‖) ‖t‖ := by
  let σ : (Σ k : κ, D k) → ι := fun p ↦ p.2.1
  have hσ_inj : Function.Injective σ := by
    rintro ⟨k₁, i₁, hi₁⟩ ⟨k₂, i₂, hi₂⟩ heq
    dsimp [σ] at heq
    have hk : k₁ = k₂ := by
      by_contra hne
      exact _root_.Set.disjoint_left.mp (hD hne) hi₁ (heq ▸ hi₂)
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext heq))
  have hσ_zero : ∀ i ∉ _root_.Set.range σ, ‖disjointBlockCoord D x t i‖ = 0 := by
    intro i hi
    have hnot : ∀ k, i ∉ D k := fun k hk ↦ hi ⟨⟨k, ⟨i, hk⟩⟩, rfl⟩
    simp [disjointBlockCoord_of_forall_notMem t hnot]
  rw [← hσ_inj.hasSum_iff hσ_zero]
  have hfiber : ∀ k : κ,
      HasSum (fun j : D k ↦ ‖disjointBlockCoord D x t (σ ⟨k, j⟩)‖) ‖t k‖ := by
    intro k
    have hx_one : HasSum (fun i : ι ↦ ‖x k i‖) 1 := by
      simpa [hx_norm k] using _root_.lp.hasSum_norm_one (x k)
    have hx_sub : HasSum (fun j : D k ↦ ‖x k j.1‖) 1 := by
      refine (Subtype.val_injective.hasSum_iff ?_).mpr hx_one
      intro i hi
      have hnot : i ∉ D k := fun hk ↦ hi ⟨⟨i, hk⟩, rfl⟩
      simp [hx_supp k i hnot]
    have hmul : HasSum (fun j : D k ↦ ‖t k‖ * ‖x k j.1‖) (‖t k‖ * 1) :=
      hx_sub.mul_left ‖t k‖
    rw [mul_one] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    simp [σ, disjointBlockCoord_of_mem hD t j.2, norm_mul]
  have hsum_sigma : Summable (fun p : Σ k : κ, D k ↦ ‖disjointBlockCoord D x t (σ p)‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hfiber k).summable, ?_⟩
    have htsum_eq : (fun k : κ ↦ ∑' j : D k, ‖disjointBlockCoord D x t (σ ⟨k, j⟩)‖) =
        fun k : κ ↦ ‖t k‖ := funext fun k ↦ (hfiber k).tsum_eq
    rw [htsum_eq]
    exact (_root_.lp.hasSum_norm_one t).summable
  exact HasSum.sigma_of_hasSum (_root_.lp.hasSum_norm_one t) hfiber hsum_sigma

private theorem memℓp_disjointBlockCoord {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} (hD : Pairwise (Disjoint on D))
    {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1} (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) :
    Memℓp (disjointBlockCoord D x t) 1 := by
  refine memℓp_gen ?_
  simpa using (hasSum_norm_disjointBlockCoord hD hx_norm hx_supp t).summable

/-- Given pairwise disjoint index blocks `(D k)_{k ∈ κ}` in `ι` and unit vectors
`x k : lp (fun _ : ι ↦ 𝕜) 1` supported in `D k`, `PaperLib.lp.disjointBlockLI` is the `𝕜`-linear
isometry `lp (fun _ : κ ↦ 𝕜) 1 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 1` sending `t` to
`i ↦ ∑' k, t k * x k i`. -/
noncomputable def disjointBlockLI {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) :
    _root_.lp (fun _ : κ ↦ 𝕜) 1 →ₗᵢ[𝕜] _root_.lp (fun _ : ι ↦ 𝕜) 1 where
  toLinearMap :=
    { toFun := fun t ↦ ⟨disjointBlockCoord D x t,
        memℓp_disjointBlockCoord hD hx_norm hx_supp t⟩
      map_add' := fun t₁ t₂ ↦ by
        ext i
        change disjointBlockCoord D x (t₁ + t₂) i =
          disjointBlockCoord D x t₁ i + disjointBlockCoord D x t₂ i
        by_cases hex : ∃ k, i ∈ D k
        · rcases hex with ⟨k, hk⟩
          simp [disjointBlockCoord_of_mem hD _ hk, add_mul]
        · push Not at hex
          simp [disjointBlockCoord_of_forall_notMem _ hex]
      map_smul' := fun c t ↦ by
        ext i
        change disjointBlockCoord D x (c • t) i = c * disjointBlockCoord D x t i
        by_cases hex : ∃ k, i ∈ D k
        · rcases hex with ⟨k, hk⟩
          simp [disjointBlockCoord_of_mem hD _ hk, mul_assoc]
        · push Not at hex
          simp [disjointBlockCoord_of_forall_notMem _ hex] }
  norm_map' := fun t ↦ by
    let y : _root_.lp (fun _ : ι ↦ 𝕜) 1 :=
      ⟨disjointBlockCoord D x t, memℓp_disjointBlockCoord hD hx_norm hx_supp t⟩
    exact (_root_.lp.hasSum_norm_one y).unique
      (hasSum_norm_disjointBlockCoord hD hx_norm hx_supp t)

/-- On any coordinate `i ∈ D k`, `PaperLib.lp.disjointBlockLI` evaluates to `t k * x k i`. -/
@[simp]
theorem disjointBlockLI_apply_of_mem {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} {hD : Pairwise (Disjoint on D)}
    {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1} {hx_norm : ∀ k, ‖x k‖ = 1}
    {hx_supp : ∀ k i, i ∉ D k → x k i = 0}
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) {k : κ} {i : ι} (hi : i ∈ D k) :
    disjointBlockLI D hD x hx_norm hx_supp t i = t k * x k i :=
  disjointBlockCoord_of_mem hD t hi

/-- Outside all blocks `D k`, `PaperLib.lp.disjointBlockLI` evaluates to `0`. -/
@[simp, grind =]
theorem disjointBlockLI_apply_of_forall_notMem {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    {D : κ → _root_.Set ι} {hD : Pairwise (Disjoint on D)}
    {x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1} {hx_norm : ∀ k, ‖x k‖ = 1}
    {hx_supp : ∀ k i, i ∉ D k → x k i = 0}
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) {i : ι} (hi : ∀ k, i ∉ D k) :
    disjointBlockLI D hD x hx_norm hx_supp t i = 0 :=
  disjointBlockCoord_of_forall_notMem t hi

/-- For every `t` and every coordinate `i : ι`, the series `k ↦ t k * x k i` has at most one
nonzero term and sums to `PaperLib.lp.disjointBlockLI D hD x hx_norm hx_supp t i`. -/
theorem hasSum_disjointBlockLI_apply {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0)
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) (i : ι) :
    HasSum (fun k : κ ↦ t k * x k i) (disjointBlockLI D hD x hx_norm hx_supp t i) := by
  by_cases hex : ∃ k, i ∈ D k
  · rcases hex with ⟨k₀, hk₀⟩
    rw [disjointBlockLI_apply_of_mem t hk₀]
    refine hasSum_single k₀ fun k hk_ne ↦ ?_
    have hnot : i ∉ D k := _root_.Set.disjoint_left.mp (hD hk_ne.symm) hk₀
    simp [hx_supp k i hnot]
  · push Not at hex
    rw [disjointBlockLI_apply_of_forall_notMem t hex]
    have hzero : (fun k : κ ↦ t k * x k i) = 0 := by
      ext k
      simp [hx_supp k i (hex k)]
    rw [hzero]
    exact hasSum_zero

/-- Coordinate expansion of `PaperLib.lp.disjointBlockLI` as the pointwise series
`∑' k, t k * x k i`. -/
theorem disjointBlockLI_def {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0)
    (t : _root_.lp (fun _ : κ ↦ 𝕜) 1) (i : ι) :
    disjointBlockLI D hD x hx_norm hx_supp t i = ∑' k : κ, t k * x k i :=
  (hasSum_disjointBlockLI_apply D hD x hx_norm hx_supp t i).tsum_eq.symm

/-- On a single-coordinate vector `lp.single 1 k c`, `PaperLib.lp.disjointBlockLI` evaluates to
`c • x k`. -/
@[simp, grind =]
theorem disjointBlockLI_single {𝕜 κ ι : Type*} [_root_.RCLike 𝕜] [DecidableEq κ]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) (k : κ) (c : 𝕜) :
    disjointBlockLI D hD x hx_norm hx_supp (_root_.lp.single 1 k c) = c • x k := by
  ext i
  by_cases hex : ∃ k', i ∈ D k'
  · rcases hex with ⟨k', hk'⟩
    rw [disjointBlockLI_apply_of_mem _ hk', _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hkk' : k' = k
    · subst hkk'
      simp
    · have hnot : i ∉ D k := _root_.Set.disjoint_left.mp (hD hkk') hk'
      rw [_root_.lp.coeFn_single, Pi.single_eq_of_ne hkk', zero_mul, hx_supp k i hnot, mul_zero]
  · push Not at hex
    rw [disjointBlockLI_apply_of_forall_notMem _ hex, _root_.lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hx_supp k i (hex k), mul_zero]

/-- The range of `PaperLib.lp.disjointBlockLI` is closed in `lp (fun _ : ι ↦ 𝕜) 1`. -/
theorem isClosed_range_disjointBlockLI {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) :
    IsClosed (_root_.Set.range (disjointBlockLI D hD x hx_norm hx_supp)) :=
  (disjointBlockLI D hD x hx_norm hx_supp).isometry.isClosedEmbedding.isClosed_range

/-- For any countably infinite index type `κ`, the range of `PaperLib.lp.disjointBlockLI` has
algebraic dimension equal to the continuum `𝔠`. -/
theorem rank_range_disjointBlockLI_eq_continuum {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    [Countable κ] [Infinite κ]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0) :
    Module.rank 𝕜
      (LinearMap.range (disjointBlockLI D hD x hx_norm hx_supp).toLinearMap) = 𝔠 := by
  rcases nonempty_embedding_nat κ with ⟨f_in⟩
  let e : ℕ ≃ κ := (Function.Embedding.antisymm (Infinite.natEmbedding κ) f_in).some
  let reindex : _root_.lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] _root_.lp (fun _ : κ ↦ 𝕜) 1 :=
    { toFun := fun u ↦ ⟨fun k ↦ u (e.symm k), by
        refine memℓp_gen ?_
        have hsum : Summable (fun n : ℕ ↦ ‖u n‖ ^ (1 : ℝ≥0∞).toReal) := by
          simpa using (_root_.lp.hasSum_norm_one u).summable
        exact (e.symm.summable_iff (f := fun n : ℕ ↦ ‖u n‖ ^ (1 : ℝ≥0∞).toReal)).mpr hsum⟩
      map_add' := fun u₁ u₂ ↦ by
        ext k
        change (u₁ + u₂) (e.symm k) = u₁ (e.symm k) + u₂ (e.symm k)
        simp
      map_smul' := fun c u ↦ by
        ext k
        change (c • u) (e.symm k) = c * u (e.symm k)
        simp }
  have hreindex_surj : Function.Surjective reindex := by
    intro t
    refine ⟨⟨fun n ↦ t (e n), by
      refine memℓp_gen ?_
      have hsum : Summable (fun k : κ ↦ ‖t k‖ ^ (1 : ℝ≥0∞).toReal) := by
        simpa using (_root_.lp.hasSum_norm_one t).summable
      exact (e.summable_iff (f := fun k : κ ↦ ‖t k‖ ^ (1 : ℝ≥0∞).toReal)).mpr hsum⟩, ?_⟩
    ext k
    simp [reindex]
  have hreindex_inj : Function.Injective reindex := by
    intro u₁ u₂ h
    ext n
    have hn := congrArg (fun t : _root_.lp (fun _ : κ ↦ 𝕜) 1 ↦ t (e n)) h
    simpa [reindex] using hn
  let T := (disjointBlockLI D hD x hx_norm hx_supp).toLinearMap.comp reindex
  have hT_inj : Function.Injective T :=
    (disjointBlockLI D hD x hx_norm hx_supp).injective.comp hreindex_inj
  have hrange : LinearMap.range T =
      LinearMap.range (disjointBlockLI D hD x hx_norm hx_supp).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, T, LinearMap.comp_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨reindex u, hu⟩,
      fun ⟨t, ht⟩ ↦ let ⟨u, hu⟩ := hreindex_surj t; ⟨u, hu ▸ ht⟩⟩
  rw [← hrange]
  exact rank_range_eq_continuum one_ne_zero T hT_inj

end DisjointBlock

end PaperLib.lp

namespace PaperLib.Set

section DisjointBlockSpaceability

/-- **Disjoint-support `ℓ¹` spaceability criterion**: if `κ` is infinite and every nonzero vector
in `lp (fun _ : κ ↦ 𝕜) 1` maps into `A` under `PaperLib.lp.disjointBlockLI`, then `A` is
spaceable. -/
theorem isSpaceable_of_disjointBlockLI {𝕜 κ ι : Type*} [_root_.RCLike 𝕜] [Infinite κ]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0)
    {A : _root_.Set (_root_.lp (fun _ : ι ↦ 𝕜) 1)}
    (hA : ∀ t : _root_.lp (fun _ : κ ↦ 𝕜) 1, t ≠ 0 →
      PaperLib.lp.disjointBlockLI D hD x hx_norm hx_supp t ∈ A) :
    IsSpaceable 𝕜 A := by
  classical
  let L := PaperLib.lp.disjointBlockLI D hD x hx_norm hx_supp
  let W : Submodule 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 1) := LinearMap.range L.toLinearMap
  have hW_closed : IsClosed (W : _root_.Set (_root_.lp (fun _ : ι ↦ 𝕜) 1)) := by
    change IsClosed (_root_.Set.range L)
    exact PaperLib.lp.isClosed_range_disjointBlockLI D hD x hx_norm hx_supp
  have hli : _root_.LinearIndependent 𝕜
      (fun k : κ ↦ (L.equivRange (_root_.lp.single 1 k (1 : 𝕜)) : W)) :=
    (_root_.lp.linearIndependent_single_one (𝕜 := 𝕜) (ι := κ) (p := 1)).map'
      L.equivRange.toLinearEquiv.toLinearMap L.equivRange.toLinearEquiv.ker
  refine isSpaceable_iff.mpr ⟨W, hW_closed, hli.aleph0_le_rank, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t = 0
  · subst ht
    exact Or.inr (map_zero L)
  · exact Or.inl (hA t ht)

/-- When `κ` is countably infinite, mapping every nonzero vector of `lp (fun _ : κ ↦ 𝕜) 1` into
`A` under `PaperLib.lp.disjointBlockLI` yields `𝔠`-spaceability of `A`. -/
theorem isCardinalSpaceable_continuum_of_disjointBlockLI {𝕜 κ ι : Type*} [_root_.RCLike 𝕜]
    [Countable κ] [Infinite κ]
    (D : κ → _root_.Set ι) (hD : Pairwise (Disjoint on D))
    (x : κ → _root_.lp (fun _ : ι ↦ 𝕜) 1) (hx_norm : ∀ k, ‖x k‖ = 1)
    (hx_supp : ∀ k i, i ∉ D k → x k i = 0)
    {A : _root_.Set (_root_.lp (fun _ : ι ↦ 𝕜) 1)}
    (hA : ∀ t : _root_.lp (fun _ : κ ↦ 𝕜) 1, t ≠ 0 →
      PaperLib.lp.disjointBlockLI D hD x hx_norm hx_supp t ∈ A) :
    IsCardinalSpaceable 𝕜 A 𝔠 := by
  let L := PaperLib.lp.disjointBlockLI D hD x hx_norm hx_supp
  let W : Submodule 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 1) := LinearMap.range L.toLinearMap
  have hW_closed : IsClosed (W : _root_.Set (_root_.lp (fun _ : ι ↦ 𝕜) 1)) :=
    PaperLib.lp.isClosed_range_disjointBlockLI D hD x hx_norm hx_supp
  have hW_rank : Module.rank 𝕜 W = 𝔠 :=
    PaperLib.lp.rank_range_disjointBlockLI_eq_continuum D hD x hx_norm hx_supp
  refine isCardinalSpaceable_iff.mpr ⟨W, hW_closed, hW_rank, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t = 0
  · subst ht
    exact Or.inr (map_zero L)
  · exact Or.inl (hA t ht)

end DisjointBlockSpaceability

end PaperLib.Set

/-! ### Sharpness of completeness in the Mackey–Lacey theorem -/

namespace PaperLib.lp

section MackeySharpness

/-- The `𝕜`-submodule of finitely supported sequences in `lp (fun _ : ι ↦ 𝕜) p`, defined as the
linear span of the unit coordinate vectors `lp.single p i 1`. -/
noncomputable def finSuppSubmodule (𝕜 ι : Type*) [NormedField 𝕜] (p : ℝ≥0∞) :
    Submodule 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) p) := by
  classical
  exact Submodule.span 𝕜 (_root_.Set.range fun i : ι ↦ _root_.lp.single p i (1 : 𝕜))

/-- Explicit span characterization of `PaperLib.lp.finSuppSubmodule`. -/
theorem finSuppSubmodule_def (𝕜 ι : Type*) [NormedField 𝕜] [DecidableEq ι] (p : ℝ≥0∞) :
    finSuppSubmodule 𝕜 ι p =
      Submodule.span 𝕜 (_root_.Set.range fun i : ι ↦ _root_.lp.single p i (1 : 𝕜)) := by
  dsimp [finSuppSubmodule]
  congr!

/-- Every unit coordinate vector `lp.single p i 1` belongs to
`PaperLib.lp.finSuppSubmodule 𝕜 ι p`. -/
@[simp]
theorem single_one_mem_finSuppSubmodule {𝕜 ι : Type*} [NormedField 𝕜] [DecidableEq ι]
    (p : ℝ≥0∞) (i : ι) :
    _root_.lp.single p i (1 : 𝕜) ∈ finSuppSubmodule 𝕜 ι p := by
  rw [finSuppSubmodule_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Over `ℕ`, the submodule `PaperLib.lp.finSuppSubmodule 𝕜 ℕ p` of finitely supported sequences
has countably infinite algebraic dimension `ℵ₀`. -/
theorem rank_finSuppSubmodule_nat (𝕜 : Type*) [NormedField 𝕜] (p : ℝ≥0∞) :
    Module.rank 𝕜 (finSuppSubmodule 𝕜 ℕ p) = ℵ₀ := by
  rw [finSuppSubmodule_def]
  have hli : _root_.LinearIndependent 𝕜 (fun n : ℕ ↦ _root_.lp.single p n (1 : 𝕜)) :=
    _root_.lp.linearIndependent_single_one
  rw [rank_span hli]
  have hlift := _root_.Cardinal.lift_mk_eq'.mpr ⟨(Equiv.ofInjective _ hli.injective).symm⟩
  simpa using hlift

/-- The algebraic dimension of `PaperLib.lp.finSuppSubmodule 𝕜 ℕ p` is strictly less than `𝔠`. -/
theorem rank_finSuppSubmodule_nat_lt_continuum (𝕜 : Type*) [NormedField 𝕜] (p : ℝ≥0∞) :
    Module.rank 𝕜 (finSuppSubmodule 𝕜 ℕ p) < 𝔠 := by
  rw [rank_finSuppSubmodule_nat]
  exact _root_.Cardinal.aleph0_lt_continuum

/-- For `1 ≤ p`, the normed subspace `PaperLib.lp.finSuppSubmodule 𝕜 ℕ p` over an `RCLike` field
is not complete, since completeness would force its algebraic dimension to be at least `𝔠` by the
Mackey–Lacey theorem. -/
theorem not_completeSpace_finSuppSubmodule_nat {𝕜 : Type*} [_root_.RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    ¬ CompleteSpace (finSuppSubmodule 𝕜 ℕ p) := by
  intro hcomp
  have hinf : ℵ₀ ≤ Module.rank 𝕜 (finSuppSubmodule 𝕜 ℕ p) :=
    (rank_finSuppSubmodule_nat 𝕜 p).symm.le
  have hcont : 𝔠 ≤ Module.rank 𝕜 (finSuppSubmodule 𝕜 ℕ p) :=
    PaperLib.NormedSpace.continuum_le_rank_of_infinite hinf
  exact (rank_finSuppSubmodule_nat_lt_continuum 𝕜 p).not_ge hcont

end MackeySharpness

end PaperLib.lp
