/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticUniform
public import PaperLib.Analysis.AnalyticOMinimality.RexpCutting
public import PaperLib.Analysis.AnalyticOMinimality.RexpSlice

import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import Mathlib.Analysis.Analytic.Basic

/-!
# Uniform `F`-Residual Order and Puiseux Frontier Curve Selection for `ℝ_{rexp}`

Establishes the two uniform o-minimal asymptotic inputs for 1D slice-frontier capture of smooth
curve pieces `Real.SmoothCurvePiece`:

1. `PaperLib.exists_uniform_F_residual_lower_bound`: uniform minimal nonzero `F`-residual
   vanishing orders `EF : Fin Y.q → ℕ` giving a pointwise lower bound `ε ^ EF a ≤ |Y.F a|`
   whenever `Y.F a` is nonzero on the open-cube nonsingular fiber of `Y.H = 0` above
   `(x, s₀ + σ ε)` (`σ ∈ {1, -1}`), together with its jet-truncation corollary
   `Real.exists_uniform_F_residual_order`.
2. `PaperLib.exists_uniform_puiseux_frontier_curve`: uniform Puiseux denominator `N ≥ 1` and
   vanishing order `E` such that every `s₀ ∈ frontier (Y.projSlice x)` with `s₀ ∉ Y.projSlice x`
   is approached by a real-analytic curve `t ↦ (s₀ + σ t^N, h t)` (`σ ∈ {1, -1}`) in `Y.locus`
   with `h 0 ∈ [-1, 1]^m`, `(x, s₀, h 0) ∉ Y.locus`, and order-`≤ E` lower bounds on
   `|fiberJacDet Y.H|`, `|Y.G b|`, and `|1 - (h t l)^2|`, together with its open-slice
   compatibility corollary `Real.exists_uniform_puiseux_frontier_curve`.
-/

open Filter Set Topology

namespace PaperLib

open Real

/-! ### Section 1: Uniform Minimal Nonzero `F`-Residual Lower Bound -/

/-- **Uniform Minimal Nonzero `F`-Residual Lower Bound**: for every `SmoothCurvePiece n m`, there
exist uniform exponents `EF : Fin Y.q → ℕ` such that for every `a : Fin Y.q`, direction
`σ ∈ {1, -1}`, base point `x : Fin n → ℝ`, and `s₀ : ℝ`, eventually as `ε → 0⁺`, every open-cube
nonsingular solution `y` of `Y.H = 0` above `(x, s₀ + σ * ε)` either satisfies `Y.F a = 0` or
satisfies `ε ^ EF a ≤ |Y.F a|`. -/
public theorem exists_uniform_F_residual_lower_bound {n m : ℕ} (Y : SmoothCurvePiece n m) :
    ∃ EF : Fin Y.q → ℕ, ∀ (a : Fin Y.q) (σ : ℝ), σ = 1 ∨ σ = -1 →
      ∀ (x : Fin n → ℝ) (s₀ : ℝ),
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : Fin m → ℝ,
          Fin.append (Fin.snoc x (s₀ + σ * ε)) y ∈ wOpenCube ((n + 1) + m) →
          (∀ i : Fin m, evalExpPoly le_rfl (Y.H i)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y) = 0) →
          evalExpPoly le_rfl (fiberJacDet Y.H)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y) ≠ 0 →
          evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y) = 0 ∨
          ε ^ EF a ≤ |evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y)| := by
  classical
  let D_str := Real.anDivOMinimalStructure
  obtain ⟨K_ns, hK_ns⟩ := exists_uniform_finite_nsFiber Y
  let NS : Set (Fin ((n + 1) + m) → ℝ) :=
    {w | w ∈ wOpenCube ((n + 1) + m) ∧
      (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) w = 0) ∧
      evalExpPoly le_rfl (fiberJacDet Y.H) w ≠ 0}
  have hNS_def : D_str.IsDefinable NS := isDefinable_nsFiberOpen_anDiv Y
  have hNS_fin : ∀ z : Fin (n + 1) → ℝ, ({y : Fin m → ℝ | Fin.append z y ∈ NS}).Finite := fun z ↦
    (hK_ns z).1.subset fun y (hy : Fin.append z y ∈ NS) ↦ ⟨hy.2.1, hy.2.2⟩
  have hex_one : ∀ a : Fin Y.q, ∃ Ea : ℕ, ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      ∀ (x : Fin n → ℝ) (s₀ : ℝ),
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : Fin m → ℝ,
          Fin.append (Fin.snoc x (s₀ + σ * ε)) y ∈ NS →
          evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y) = 0 ∨
          ε ^ Ea ≤ |evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * ε)) y)| := by
    intro a
    let Rvals (z : Fin (n + 1) → ℝ) : Set ℝ :=
      (fun y : Fin m → ℝ ↦ |evalExpPoly le_rfl (Y.F a) (Fin.append z y)|) ''
        {y : Fin m → ℝ | Fin.append z y ∈ NS ∧
          evalExpPoly le_rfl (Y.F a) (Fin.append z y) ≠ 0}
    have hRvals_fin : ∀ z, (Rvals z).Finite := fun z ↦
      ((hNS_fin z).subset (show {y : Fin m → ℝ | Fin.append z y ∈ NS ∧
        evalExpPoly le_rfl (Y.F a) (Fin.append z y) ≠ 0} ⊆
        {y : Fin m → ℝ | Fin.append z y ∈ NS} from fun _ hy ↦ hy.1)).image _
    let μ : (Fin (n + 1) → ℝ) → ℝ := fun z ↦
      if h : (Rvals z).Nonempty then
        (hRvals_fin z).toFinset.min' (by
          obtain ⟨v, hv⟩ := h; exact ⟨v, (hRvals_fin z).mem_toFinset.mpr hv⟩)
      else 0
    have hμ_iff : ∀ (z : Fin (n + 1) → ℝ) (v : ℝ),
        μ z = v ↔
          ((∃ y : Fin m → ℝ, Fin.append z y ∈ NS ∧
              |evalExpPoly le_rfl (Y.F a) (Fin.append z y)| = v ∧ 0 < v) ∧
            (∀ y : Fin m → ℝ, Fin.append z y ∈ NS →
              evalExpPoly le_rfl (Y.F a) (Fin.append z y) ≠ 0 →
              v ≤ |evalExpPoly le_rfl (Y.F a) (Fin.append z y)|)) ∨
          ((∀ y : Fin m → ℝ, Fin.append z y ∈ NS →
              evalExpPoly le_rfl (Y.F a) (Fin.append z y) = 0) ∧ v = 0) := by
      intro z v
      by_cases hne : (Rvals z).Nonempty
      · have hne' : (hRvals_fin z).toFinset.Nonempty := by
          obtain ⟨u, hu⟩ := hne; exact ⟨u, (hRvals_fin z).mem_toFinset.mpr hu⟩
        have hμ_eq : μ z = (hRvals_fin z).toFinset.min' hne' := by
          dsimp only [μ]; rw [dite_eq_left hne]
        have hμ_mem : μ z ∈ Rvals z := by
          rw [hμ_eq]; exact (hRvals_fin z).mem_toFinset.mp (Finset.min'_mem _ hne')
        have hμ_le : ∀ u ∈ Rvals z, μ z ≤ u := fun u hu ↦ by
          rw [hμ_eq]; exact Finset.min'_le _ u ((hRvals_fin z).mem_toFinset.mpr hu)
        constructor
        · rintro rfl
          left
          obtain ⟨y, ⟨hyNS, hynz⟩, hyval⟩ := hμ_mem
          refine ⟨⟨y, hyNS, hyval, hyval ▸ abs_pos.mpr hynz⟩, fun y' hy'NS hy'nz ↦ ?_⟩
          exact hμ_le _ ⟨y', ⟨hy'NS, hy'nz⟩, rfl⟩
        · rintro (⟨⟨y, hyNS, hyval, hvpos⟩, hmin⟩ | ⟨hall, _⟩)
          · have h1 : μ z ≤ v :=
              hμ_le v ⟨y, ⟨hyNS, fun h0 ↦ by simp [h0] at hyval; linarith⟩, hyval⟩
            obtain ⟨y', ⟨hy'NS, hy'nz⟩, hy'val⟩ := hμ_mem
            have h2 : v ≤ μ z := hy'val ▸ hmin y' hy'NS hy'nz
            exact le_antisymm h1 h2
          · obtain ⟨_, ⟨y, ⟨hyNS, hynz⟩, _⟩⟩ := hne
            exact (hynz (hall y hyNS)).elim
      · have hμ0 : μ z = 0 := by dsimp only [μ]; rw [dite_eq_right hne]
        have hall0 : ∀ y : Fin m → ℝ, Fin.append z y ∈ NS →
            evalExpPoly le_rfl (Y.F a) (Fin.append z y) = 0 := fun y hyNS ↦ by
          by_contra hnz
          exact hne ⟨|evalExpPoly le_rfl (Y.F a) (Fin.append z y)|, y, ⟨hyNS, hnz⟩, rfl⟩
        constructor
        · intro h; right; exact ⟨hall0, hμ0 ▸ h.symm⟩
        · rintro (⟨⟨y, hyNS, hyval, hvpos⟩, _⟩ | ⟨_, rfl⟩)
          · rw [hall0 y hyNS, abs_zero] at hyval; linarith
          · exact hμ0
    have hμ_def : D_str.IsDefinableFun Set.univ μ := by
      rw [Real.OMinimalStructure.isDefinableFun_iff]
      let permW : Fin ((n + 1) + m) → Fin (((n + 1) + 1) + m) :=
        Fin.addCases (fun i ↦ Fin.castAdd m i.castSucc) (fun j ↦ Fin.natAdd ((n + 1) + 1) j)
      have hNS' : D_str.IsDefinable {u : Fin (((n + 1) + 1) + m) → ℝ | u ∘ permW ∈ NS} :=
        hNS_def.preimage_coord permW
      have hf_fun : D_str.IsDefinableFun Set.univ
          (fun u : Fin (((n + 1) + 1) + m) → ℝ ↦ evalRexpPoly le_rfl (Y.F a) (u ∘ permW)) :=
        (isDefinableFun_evalRexpPoly_anDiv le_rfl (Y.F a)).comp_map
          ⟨Real.OMinimalStructure.IsDefinable.univ D_str _,
            fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj
              (Real.OMinimalStructure.IsDefinable.univ D_str _) (permW i)⟩
          (fun _ _ ↦ trivial)
      have habs_fun : D_str.IsDefinableFun Set.univ
          (fun u : Fin (((n + 1) + 1) + m) → ℝ ↦ |evalRexpPoly le_rfl (Y.F a) (u ∘ permW)|) :=
        hf_fun.abs
      have hv_fun : D_str.IsDefinableFun Set.univ
          (fun u : Fin (((n + 1) + 1) + m) → ℝ ↦ u (Fin.castAdd m (Fin.last (n + 1)))) :=
        Real.OMinimalStructure.IsDefinableFun.proj
          (Real.OMinimalStructure.IsDefinable.univ D_str _) _
      have heq_abs : D_str.IsDefinable {u : Fin (((n + 1) + 1) + m) → ℝ |
          |evalRexpPoly le_rfl (Y.F a) (u ∘ permW)| = u (Fin.castAdd m (Fin.last (n + 1)))} := by
        have hsub := (habs_fun.sub hv_fun).inter
          (Real.OMinimalStructure.IsDefinable.poly_zero D_str
            (MvPolynomial.X (Fin.last (((n + 1) + 1) + m))))
        refine hsub.exists_snoc.of_eq (Set.ext fun u ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
          MvPolynomial.eval_X]
        exact ⟨fun ⟨_, ⟨_, ht⟩, ht0⟩ ↦ by linarith, fun h ↦ ⟨0, ⟨trivial, by linarith⟩, rfl⟩⟩
      have hle_abs : D_str.IsDefinable {u : Fin (((n + 1) + 1) + m) → ℝ |
          u (Fin.castAdd m (Fin.last (n + 1))) ≤ |evalRexpPoly le_rfl (Y.F a) (u ∘ permW)|} := by
        have hsub := (habs_fun.sub hv_fun).inter
          (Real.OMinimalStructure.IsDefinable.const_le_coord D_str 0
            (Fin.last (((n + 1) + 1) + m)))
        refine hsub.exists_snoc.of_eq (Set.ext fun u ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last]
        exact ⟨fun ⟨_, ⟨_, ht⟩, ht0⟩ ↦ by linarith,
          fun h ↦ ⟨|evalRexpPoly le_rfl (Y.F a) (u ∘ permW)| -
            u (Fin.castAdd m (Fin.last (n + 1))), ⟨trivial, rfl⟩, sub_nonneg.mpr h⟩⟩
      have hf0 : D_str.IsDefinable {u : Fin (((n + 1) + 1) + m) → ℝ |
          evalRexpPoly le_rfl (Y.F a) (u ∘ permW) = 0} := by
        have hsub := hf_fun.inter
          (Real.OMinimalStructure.IsDefinable.poly_zero D_str
            (MvPolynomial.X (Fin.last (((n + 1) + 1) + m))))
        refine hsub.exists_snoc.of_eq (Set.ext fun u ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
          MvPolynomial.eval_X]
        exact ⟨fun ⟨_, ⟨_, ht⟩, ht0⟩ ↦ ht.symm.trans ht0, fun h ↦ ⟨0, ⟨trivial, h.symm⟩, rfl⟩⟩
      have hv_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D_str 0
        (Fin.castAdd m (Fin.last (n + 1)))
      have hpart1a := ((hNS'.inter heq_abs).inter hv_pos).exists_append
      have hpart1b := isDefinable_forall_append_anDiv ((hNS'.compl.union hf0).union hle_abs)
      have hpart2a := isDefinable_forall_append_anDiv (hNS'.compl.union hf0)
      have hpart2b := Real.OMinimalStructure.IsDefinable.poly_zero D_str
        (MvPolynomial.X (Fin.last (n + 1)))
      refine ((hpart1a.inter hpart1b).union (hpart2a.inter hpart2b)).of_eq (Set.ext fun w ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        MvPolynomial.eval_X]
      have hperm_app : ∀ y : Fin m → ℝ,
          Fin.append w y ∘ permW = Fin.append (Fin.init w) y := fun y ↦ by
        ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp [permW, Fin.init]
      have heval_eq : ∀ y : Fin m → ℝ, Fin.append (Fin.init w) y ∈ NS →
          evalRexpPoly le_rfl (Y.F a) (Fin.append (Fin.init w) y) =
            evalExpPoly le_rfl (Y.F a) (Fin.append (Fin.init w) y) := fun y hy ↦
        evalRexpPoly_eq_evalExpPoly le_rfl (Y.F a) fun j ↦
          mem_unitCube_iff.mp (wOpenCube_subset_unitCube _ hy.1) j
      simp only [hperm_app, Fin.append_left, Set.mem_univ, true_and]
      conv_rhs => rw [eq_comm, hμ_iff (Fin.init w) (w (Fin.last (n + 1)))]
      constructor
      · rintro (⟨⟨y, ⟨hyNS, hyabs⟩, hvpos⟩, hmin⟩ | ⟨hall, hv0⟩)
        · left
          refine ⟨⟨y, hyNS, by rwa [← heval_eq y hyNS], hvpos⟩, fun y' hy'NS hy'nz ↦ ?_⟩
          rcases hmin y' with (hnot | hf0') | hle
          · exact (hnot hy'NS).elim
          · exact (hy'nz (by rwa [← heval_eq y' hy'NS])).elim
          · rwa [← heval_eq y' hy'NS]
        · right
          refine ⟨fun y hyNS ↦ ?_, hv0⟩
          rcases hall y with hnot | hf0'
          · exact (hnot hyNS).elim
          · rwa [← heval_eq y hyNS]
      · rintro (⟨⟨y, hyNS, hyabs, hvpos⟩, hmin⟩ | ⟨hall, hv0⟩)
        · left
          refine ⟨⟨y, ⟨hyNS, by rwa [heval_eq y hyNS]⟩, hvpos⟩, fun y' ↦ ?_⟩
          by_cases hy'NS : Fin.append (Fin.init w) y' ∈ NS
          · by_cases hy'0 : evalExpPoly le_rfl (Y.F a) (Fin.append (Fin.init w) y') = 0
            · exact Or.inl (Or.inr (by rwa [heval_eq y' hy'NS]))
            · exact Or.inr (by rw [heval_eq y' hy'NS]; exact hmin y' hy'NS hy'0)
          · exact Or.inl (Or.inl hy'NS)
        · right
          refine ⟨fun y ↦ ?_, hv0⟩
          by_cases hyNS : Fin.append (Fin.init w) y ∈ NS
          · exact Or.inr (by rw [heval_eq y hyNS]; exact hall y hyNS)
          · exact Or.inl hyNS
    let shiftMap (σ : ℝ) : (Fin ((n + 1) + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦
      Fin.snoc (fun i : Fin n ↦ u i.castSucc.castSucc)
        (u (Fin.last n).castSucc + σ * u (Fin.last (n + 1)))
    have hshift_def : ∀ σ : ℝ, D_str.IsDefinableMap Set.univ (shiftMap σ) := fun σ ↦ by
      refine ⟨Real.OMinimalStructure.IsDefinable.univ D_str _, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [shiftMap, Fin.snoc_last]
        exact (Real.OMinimalStructure.IsDefinableFun.proj
            (Real.OMinimalStructure.IsDefinable.univ D_str _) _).add
          ((Real.OMinimalStructure.IsDefinableFun.const
              (Real.OMinimalStructure.IsDefinable.univ D_str _) σ).mul
            (Real.OMinimalStructure.IsDefinableFun.proj
              (Real.OMinimalStructure.IsDefinable.univ D_str _) _))
      · simp only [shiftMap, Fin.snoc_castSucc]
        exact Real.OMinimalStructure.IsDefinableFun.proj
          (Real.OMinimalStructure.IsDefinable.univ D_str _) _
    obtain ⟨E1, hE1⟩ := exists_uniform_vanishing_order_anDiv
      (hμ_def.comp_map (hshift_def 1) fun _ _ ↦ trivial)
    obtain ⟨E2, hE2⟩ := exists_uniform_vanishing_order_anDiv
      (hμ_def.comp_map (hshift_def (-1)) fun _ _ ↦ trivial)
    refine ⟨max E1 E2, fun σ hσ x s₀ ↦ ?_⟩
    have hshift_eq : ∀ ε : ℝ, shiftMap σ (Fin.snoc (Fin.snoc x s₀) ε) =
        Fin.snoc x (s₀ + σ * ε) := fun ε ↦ by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [shiftMap]
    have hord : (∀ᶠ ε in 𝓝[>] (0 : ℝ), μ (Fin.snoc x (s₀ + σ * ε)) = 0) ∨
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ max E1 E2 ≤ |μ (Fin.snoc x (s₀ + σ * ε))|) := by
      rcases hσ with rfl | rfl
      · rcases hE1 (Fin.snoc x s₀) (Filter.Eventually.of_forall fun _ ↦ trivial) with h0 | hbd
        · exact Or.inl (h0.mono fun ε h ↦ by simpa [hshift_eq] using h)
        · right
          filter_upwards [hbd, self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε hεpos hε1
          have hε' : ε ^ E1 ≤ |μ (Fin.snoc x (s₀ + 1 * ε))| := by simpa [hshift_eq] using hε
          exact le_trans (pow_le_pow_of_le_one hεpos.le hε1.le (le_max_left E1 E2)) hε'
      · rcases hE2 (Fin.snoc x s₀) (Filter.Eventually.of_forall fun _ ↦ trivial) with h0 | hbd
        · exact Or.inl (h0.mono fun ε h ↦ by simpa [hshift_eq] using h)
        · right
          filter_upwards [hbd, self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε hεpos hε1
          have hε' : ε ^ E2 ≤ |μ (Fin.snoc x (s₀ + -1 * ε))| := by simpa [hshift_eq] using hε
          exact le_trans (pow_le_pow_of_le_one hεpos.le hε1.le (le_max_right E1 E2)) hε'
    have hμ_nonneg : ∀ z, 0 ≤ μ z := fun z ↦ by
      by_cases hne : (Rvals z).Nonempty
      · rcases (hμ_iff z (μ z)).mp rfl with ⟨⟨_, _, _, hpos⟩, _⟩ | ⟨_, h0⟩
        · exact hpos.le
        · exact h0.ge
      · dsimp only [μ]; rw [dite_eq_right hne]
    rcases hord with h0 | hbd
    · refine h0.mono fun ε hε0 y hyNS ↦ Or.inl ?_
      rcases (hμ_iff (Fin.snoc x (s₀ + σ * ε)) 0).mp hε0 with ⟨⟨_, _, _, hpos⟩, _⟩ | ⟨hall, _⟩
      · exact (lt_irrefl (0 : ℝ) hpos).elim
      · exact hall y hyNS
    · refine hbd.mono fun ε hεbd y hyNS ↦ ?_
      rw [abs_of_nonneg (hμ_nonneg _)] at hεbd
      by_cases h0 : evalExpPoly le_rfl (Y.F a) (Fin.append (Fin.snoc x (s₀ + σ * ε)) y) = 0
      · exact Or.inl h0
      · right
        rcases (hμ_iff (Fin.snoc x (s₀ + σ * ε))
            (μ (Fin.snoc x (s₀ + σ * ε)))).mp rfl with ⟨_, hmin⟩ | ⟨hall, _⟩
        · exact le_trans hεbd (hmin y hyNS h0)
        · exact (h0 (hall y hyNS)).elim
  choose EF hEF using hex_one
  exact ⟨EF, fun a σ hσ x s₀ ↦
    (hEF a σ hσ x s₀).mono fun ε hε y hcube hH hΔ ↦ hε y ⟨hcube, hH, hΔ⟩⟩

/-! ### Section 2: Uniform Puiseux Frontier Curve Selection -/

private lemma exists_sign_eventually_mem_of_frontier_fupi {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) {s₀ : ℝ}
    (hfr : s₀ ∈ frontier A) (hnot : s₀ ∉ A) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), s₀ + σ * ε ∈ A := by
  rcases hA with ⟨P, ℐ, hP, hℐ, hI_or, rfl⟩
  have hcl : s₀ ∈ closure P ∪ closure (⋃₀ ℐ) := by
    rw [← closure_union]; exact hfr.1
  rcases hcl with hclP | hclI
  · rw [hP.isClosed.closure_eq] at hclP
    exact (hnot (Or.inl hclP)).elim
  · have hI_ex : ∃ I ∈ ℐ, s₀ ∈ closure I := by
      by_contra hall
      push Not at hall
      let U : Set ℝ := ⋂ I ∈ ℐ, (closure I)ᶜ
      have hU_open : IsOpen U := hℐ.isOpen_biInter fun I _ ↦ isClosed_closure.isOpen_compl
      have hs₀_U : s₀ ∈ U := Set.mem_iInter₂.mpr hall
      obtain ⟨t, htU, htS⟩ := mem_closure_iff.mp hclI U hU_open hs₀_U
      obtain ⟨I, hI_mem, htI⟩ := Set.mem_sUnion.mp htS
      exact (Set.mem_iInter₂.mp htU I hI_mem) (subset_closure htI)
    obtain ⟨I, hI_mem, hs₀_cl⟩ := hI_ex
    have hI_sub : I ⊆ P ∪ ⋃₀ ℐ := fun x hx ↦ Or.inr (Set.mem_sUnion.mpr ⟨I, hI_mem, hx⟩)
    have hs₀_notI : s₀ ∉ I := fun h ↦ hnot (hI_sub h)
    rcases hI_or I hI_mem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · simp at hs₀_cl
    · exact (hs₀_notI (Set.mem_univ _)).elim
    · rw [closure_Iio] at hs₀_cl
      have heq : s₀ = b := le_antisymm hs₀_cl (not_lt.mp hs₀_notI)
      refine ⟨-1, Or.inr rfl, eventually_nhdsWithin_of_forall fun ε hε ↦ hI_sub ?_⟩
      have hε0 : (0 : ℝ) < ε := hε
      change s₀ + (-1) * ε < b; linarith
    · rw [closure_Ioi] at hs₀_cl
      have heq : s₀ = a := le_antisymm (not_lt.mp hs₀_notI) hs₀_cl
      refine ⟨1, Or.inl rfl, eventually_nhdsWithin_of_forall fun ε hε ↦ hI_sub ?_⟩
      have hε0 : (0 : ℝ) < ε := hε
      change a < s₀ + 1 * ε; linarith
    · by_cases hab : a < b
      · rw [closure_Ioo hab.ne] at hs₀_cl
        rcases eq_or_lt_of_le hs₀_cl.1 with rfl | ha_lt
        · refine ⟨1, Or.inl rfl, ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hab))] with ε hε0 hεb
          have h1 : (0 : ℝ) < ε := hε0
          have h2 : ε < b - a := hεb
          exact hI_sub ⟨by linarith, by linarith⟩
        · have heq : s₀ = b := le_antisymm hs₀_cl.2 (not_lt.mp fun hb ↦ hs₀_notI ⟨ha_lt, hb⟩)
          refine ⟨-1, Or.inr rfl, ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hab))] with ε hε0 hεb
          have h1 : (0 : ℝ) < ε := hε0
          have h2 : ε < b - a := hεb
          exact hI_sub ⟨by linarith, by linarith⟩
      · rw [Set.Ioo_eq_empty hab, closure_empty] at hs₀_cl
        exact hs₀_cl.elim

/-- **Uniform Puiseux Frontier Curve Selection**: for every `SmoothCurvePiece n m`, there exist a
uniform Puiseux denominator `N ≥ 1` and uniform vanishing order `E` such that for every `x` and
every `s₀ ∈ frontier (Y.projSlice x)` with `s₀ ∉ Y.projSlice x` (in particular, every
`s₀ ∈ frontier (Y.projSlice x)` whenever `IsOpen (Y.projSlice x)`), `s₀` is approached by a
real-analytic curve `t ↦ (s₀ + σ t^N, h t)` (`σ ∈ {1, -1}`) in `Y.locus` with `h 0 ∈ [-1, 1]^m`,
`(x, s₀, h 0) ∉ Y.locus`, and order-`≤ E` lower bounds on `|fiberJacDet Y.H|`, `|Y.G b|`, and
`|1 - (h t l)^2|`. -/
public theorem exists_uniform_puiseux_frontier_curve {n m : ℕ} (Y : SmoothCurvePiece n m) :
    ∃ (N E : ℕ), 1 ≤ N ∧
      ∀ (x : Fin n → ℝ) (s₀ : ℝ),
        s₀ ∈ frontier (Y.projSlice x) → s₀ ∉ Y.projSlice x →
        x ∈ wOpenCube n ∧
        ∃ (σ : ℝ) (h : ℝ → Fin m → ℝ), (σ = 1 ∨ σ = -1) ∧
          AnalyticAt ℝ h 0 ∧
          h 0 ∈ unitCube m ∧
          Fin.append (Fin.snoc x s₀) (h 0) ∉ Y.locus ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ),
            Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t) ∈ Y.locus) ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |evalExpPoly le_rfl (fiberJacDet Y.H)
              (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))|) ∧
          (∀ b : Fin Y.r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |evalExpPoly le_rfl (Y.G b)
              (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))|) ∧
          (∀ l : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |1 - (h t l) ^ 2|) := by
  classical
  let D := Real.anDivOMinimalStructure
  obtain ⟨K_ns, hK_ns⟩ := exists_uniform_finite_nsFiber Y
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let shiftPt (b : Bool) (w : Fin (((n + 1) + 1) + m) → ℝ) : Fin ((n + 1) + m) → ℝ :=
    Fin.append
      (Fin.snoc (fun i : Fin n ↦ w (Fin.castAdd m i.castSucc.castSucc))
        (w (Fin.castAdd m (Fin.last n).castSucc) +
          signVal b * w (Fin.castAdd m (Fin.last (n + 1)))))
      (fun j : Fin m ↦ w (Fin.natAdd ((n + 1) + 1) j))
  let Sb (b : Bool) : Set (Fin (((n + 1) + 1) + m) → ℝ) := {w | shiftPt b w ∈ Y.locus}
  have hSb_def : ∀ b : Bool, D.IsDefinable (Sb b) := fun b ↦ by
    refine isDefinable_preimage_map_anDiv (isDefinable_smoothCurvePiece_locus_anDiv Y) ?_
    refine ⟨Real.OMinimalStructure.IsDefinable.univ D _, fun idx ↦ ?_⟩
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp only [shiftPt, Fin.append_left, Fin.snoc_last]
        exact (Real.OMinimalStructure.IsDefinableFun.proj
            (Real.OMinimalStructure.IsDefinable.univ D _) _).add
          ((Real.OMinimalStructure.IsDefinableFun.const
              (Real.OMinimalStructure.IsDefinable.univ D _) (signVal b)).mul
            (Real.OMinimalStructure.IsDefinableFun.proj
              (Real.OMinimalStructure.IsDefinable.univ D _) _))
      · simp only [shiftPt, Fin.append_left, Fin.snoc_castSucc]
        exact Real.OMinimalStructure.IsDefinableFun.proj
          (Real.OMinimalStructure.IsDefinable.univ D _) _
    · simp only [shiftPt, Fin.append_right]
      exact Real.OMinimalStructure.IsDefinableFun.proj
        (Real.OMinimalStructure.IsDefinable.univ D _) _
  have hSb_fin : ∀ (b : Bool) (u : Fin ((n + 1) + 1) → ℝ),
      ({y : Fin m → ℝ | Fin.append u y ∈ Sb b}).Finite := fun b u ↦ by
    let z : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ u i.castSucc.castSucc)
      (u (Fin.last n).castSucc + signVal b * u (Fin.last (n + 1)))
    refine (hK_ns z).1.subset fun y hy ↦ ?_
    have hpt : shiftPt b (Fin.append u y) = Fin.append z y := by
      ext idx; refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [shiftPt, z]
      · simp [shiftPt]
    change shiftPt b (Fin.append u y) ∈ Y.locus at hy
    rw [hpt] at hy
    exact ⟨hy.2.1, hy.2.2.1⟩
  let Ub (b : Bool) : Set (Fin ((n + 1) + 1) → ℝ) :=
    {u | ∃ y : Fin m → ℝ, Fin.append u y ∈ Sb b}
  let γb (b : Bool) : (Fin ((n + 1) + 1) → ℝ) → Fin m → ℝ := lexMin (Sb b)
  have hγb_map : ∀ b : Bool, D.IsDefinableMap (Ub b) (γb b) := fun b ↦
    isDefinableMap_lexMin_anDiv (hSb_def b) (hSb_fin b)
  choose Nbj hNbj_pos hNbj_puiseux using fun (p : Bool × Fin m) ↦
    exists_uniform_puiseux_analytic_anDiv ((hγb_map p.1).2 p.2)
  let N : ℕ := ∏ p : Bool × Fin m, Nbj p
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Finset.prod_pos fun p _ ↦ hNbj_pos p)
  let curvePt (b : Bool) (u : Fin ((n + 1) + 1) → ℝ) : Fin ((n + 1) + m) → ℝ :=
    shiftPt b (Fin.append u (γb b u))
  have hcurvePt_map : ∀ b : Bool, D.IsDefinableMap (Ub b) (curvePt b) := fun b ↦ by
    refine ⟨(hγb_map b).1, fun idx ↦ ?_⟩
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp only [curvePt, shiftPt, Fin.append_left, Fin.snoc_last]
        exact (Real.OMinimalStructure.IsDefinableFun.proj (hγb_map b).1 _).add
          ((Real.OMinimalStructure.IsDefinableFun.const (hγb_map b).1 (signVal b)).mul
            (Real.OMinimalStructure.IsDefinableFun.proj (hγb_map b).1 _))
      · simp only [curvePt, shiftPt, Fin.append_left, Fin.snoc_castSucc]
        exact Real.OMinimalStructure.IsDefinableFun.proj (hγb_map b).1 _
    · simpa only [curvePt, shiftPt, Fin.append_right] using (hγb_map b).2 j
  have hord_poly : ∀ (b : Bool) (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ),
      ∃ Ep : ℕ, ∀ w : Fin (n + 1) → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Fin.snoc w ε ∈ Ub b) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), evalRexpPoly le_rfl P (curvePt b (Fin.snoc w ε)) = 0) ∨
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ Ep ≤ |evalRexpPoly le_rfl P (curvePt b (Fin.snoc w ε))|) :=
    fun b P ↦ exists_uniform_vanishing_order_anDiv
      ((isDefinableFun_evalRexpPoly_anDiv le_rfl P).comp_map (hcurvePt_map b) fun _ _ ↦ trivial)
  choose EΔ hEΔ using fun b : Bool ↦ hord_poly b (fiberJacDet Y.H)
  choose EG hEG using fun (p : Bool × Fin Y.r) ↦ hord_poly p.1 (Y.G p.2)
  choose EB hEB using fun (p : Bool × Fin m) ↦
    exists_uniform_vanishing_order_anDiv
      ((Real.OMinimalStructure.IsDefinableFun.const (hγb_map p.1).1 (1 : ℝ)).sub
        (((hγb_map p.1).2 p.2).mul ((hγb_map p.1).2 p.2)))
  let E0 : ℕ := max (max (EΔ true) (EΔ false))
    (max (Finset.univ.sup EG) (Finset.univ.sup EB))
  let E : ℕ := N * E0
  refine ⟨N, E, hN_pos, fun x s₀ hs₀_fr hs₀_not ↦ ?_⟩
  have hx_cube : x ∈ wOpenCube n := by
    have hne : (Y.projSlice x).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hcl := hs₀_fr.1
      rw [hemp, closure_empty] at hcl
      exact hcl
    obtain ⟨s, y, hy⟩ := hne
    rw [mem_wUnitCube_iff]
    intro i
    simpa using mem_wUnitCube_iff.mp hy.1 (Fin.castAdd m i.castSucc)
  have hproj_fupi : (Y.projSlice x).IsFiniteUnionOfPointsAndIntervals := by
    let eAssoc : Fin ((n + 1) + m) → Fin (n + (1 + m)) :=
      Fin.addCases
        (Fin.lastCases (Fin.natAdd n (0 : Fin (1 + m))) (fun i ↦ Fin.castAdd (1 + m) i))
        (fun j ↦ Fin.natAdd n (Fin.natAdd 1 j))
    have hSx : D.IsDefinable {v : Fin (1 + m) → ℝ |
        Fin.append (Fin.snoc x (v 0)) (fun j ↦ v (Fin.natAdd 1 j)) ∈ Y.locus} := by
      refine (isDefinable_fixLeft_anDiv
        ((isDefinable_smoothCurvePiece_locus_anDiv Y).preimage_coord eAssoc) x).of_eq
        (Set.ext fun v ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ Y.locus) (funext fun idx ↦ ?_))
      refine Fin.addCases (fun a' ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) a' <;> simp [eAssoc]
      · simp [eAssoc]
    have h1 := hSx.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
    convert h1 using 1
    ext s
    simp only [SmoothCurvePiece.mem_projSlice_iff, Set.mem_ofPred_eq]
    refine exists_congr fun y ↦ ?_
    have h0 : Fin.append ![s] y (0 : Fin (1 + m)) = s := Fin.append_left ![s] y 0
    have hr : (fun j : Fin m ↦ Fin.append ![s] y (Fin.natAdd 1 j)) = y :=
      funext (Fin.append_right ![s] y)
    rw [h0, hr]
  obtain ⟨σ, hσ, hσ_ev⟩ := exists_sign_eventually_mem_of_frontier_fupi hproj_fupi hs₀_fr hs₀_not
  obtain ⟨b, hb_eq⟩ : ∃ b : Bool, signVal b = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  let w0 : Fin (n + 1) → ℝ := Fin.snoc x s₀
  have hshift_pt : ∀ (ε : ℝ) (y : Fin m → ℝ),
      shiftPt b (Fin.append (Fin.snoc w0 ε) y) =
        Fin.append (Fin.snoc x (s₀ + σ * ε)) y := fun ε y ↦ by
    ext idx
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) idx
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [shiftPt, w0, hb_eq]
    · simp [shiftPt]
  have hw0_Ub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Fin.snoc w0 ε ∈ Ub b :=
    hσ_ev.mono fun ε ⟨y, hy⟩ ↦ ⟨y, by
      change shiftPt b (Fin.append (Fin.snoc w0 ε) y) ∈ Y.locus
      rwa [hshift_pt]⟩
  have hγb_locus : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Fin.append (Fin.snoc x (s₀ + σ * ε)) (γb b (Fin.snoc w0 ε)) ∈ Y.locus :=
    hw0_Ub.mono fun ε hε ↦ by
      have h := (lexMin_spec_of_finite (hSb_fin b (Fin.snoc w0 ε)) hε).1
      change shiftPt b (Fin.append (Fin.snoc w0 ε) (γb b (Fin.snoc w0 ε))) ∈ Y.locus at h
      rwa [hshift_pt] at h
  have hγb_bdd : ∀ j : Fin m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |γb b (Fin.snoc w0 ε) j| ≤ 1 := fun j ↦
    hγb_locus.mono fun ε hε ↦ by
      have hj := mem_wUnitCube_iff.mp hε.1 (Fin.natAdd (n + 1) j)
      simp only [Fin.append_right] at hj
      exact abs_le.mpr ⟨hj.1.le, hj.2.le⟩
  choose hj hj_an hj_eq using fun j : Fin m ↦
    hNbj_puiseux (b, j) w0 hw0_Ub ⟨1, hγb_bdd j⟩
  have hdvd : ∀ j : Fin m, ∃ q : ℕ, 1 ≤ q ∧ N = q * Nbj (b, j) := fun j ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Nbj (Finset.mem_univ (b, j))
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq
      have hN1 : 1 ≤ ∏ p : Bool × Fin m, Nbj p := hN_pos
      omega
    exact ⟨q, hq_pos, by dsimp only [N]; rw [hq, Nat.mul_comm]⟩
  choose qj hqj_pos hqj_eq using hdvd
  let h : ℝ → Fin m → ℝ := fun t j ↦ hj j (t ^ qj j)
  have hh_an : AnalyticAt ℝ h 0 := by
    rw [analyticAt_pi_iff]
    intro j
    have hpow0 : (0 : ℝ) ^ qj j = 0 := zero_pow (Nat.ne_of_gt (hqj_pos j))
    have hpow_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ qj j) 0 :=
      (analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))).pow (qj j)
    have hj0 : AnalyticAt ℝ (hj j) ((fun t : ℝ ↦ t ^ qj j) 0) := by
      dsimp only; rw [hpow0]; exact hj_an j
    exact AnalyticAt.comp (f := fun t : ℝ ↦ t ^ qj j) hj0 hpow_an
  have hpow_tend : ∀ k : ℕ, 1 ≤ k → Tendsto (fun t : ℝ ↦ t ^ k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    fun k hk ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [zero_pow (by omega : k ≠ 0)] using
        ((continuous_pow k).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ pow_pos ht k)
  have hh_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), γb b (Fin.snoc w0 (t ^ N)) = h t := by
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : Fin m, γb b (Fin.snoc w0 (t ^ N)) j = h t j := by
      rw [Filter.eventually_all]
      intro j
      have hev := (hpow_tend (qj j) (hqj_pos j)).eventually (hj_eq j)
      exact hev.mono fun t ht ↦ by
        have hp : (t ^ qj j) ^ Nbj (b, j) = t ^ N := by rw [← pow_mul, ← hqj_eq j]
        simpa only [h, hp] using ht
    exact hall.mono fun _ ht ↦ funext ht
  have hh_locus : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t) ∈ Y.locus := by
    filter_upwards [(hpow_tend N hN_pos).eventually hγb_locus, hh_eq] with t ht heq
    rwa [← heq]
  have hh0_cube : h 0 ∈ unitCube m := by
    have hclosed : IsClosed (unitCube m) :=
      isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have htend : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
      hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hclosed.mem_of_tendsto htend (hh_locus.mono fun t ht ↦
      wOpenCube_subset_unitCube m (openUnitCube_append_iff.mp ht.1).2)
  have hh0_not : Fin.append (Fin.snoc x s₀) (h 0) ∉ Y.locus :=
    fun hmem ↦ hs₀_not ⟨h 0, hmem⟩
  have hcurve_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      curvePt b (Fin.snoc w0 (t ^ N)) = Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t) :=
    hh_eq.mono fun t ht ↦ by simp only [curvePt, hshift_pt, ht]
  have heval_rexp : ∀ (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        evalRexpPoly le_rfl P (curvePt b (Fin.snoc w0 (t ^ N))) =
          evalExpPoly le_rfl P (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t)) := fun P ↦ by
    filter_upwards [hcurve_eq, hh_locus] with t hceq hloc
    rw [hceq, evalRexpPoly_eq_evalExpPoly le_rfl P fun j ↦
      mem_unitCube_iff.mp (wOpenCube_subset_unitCube _ hloc.1) j]
  have hΔ_bd : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ E ≤ |evalExpPoly le_rfl (fiberJacDet Y.H)
        (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))| := by
    rcases hEΔ b w0 hw0_Ub with h0 | hbd
    · exfalso
      obtain ⟨t, ht0, hloc, hreq⟩ :=
        (((hpow_tend N hN_pos).eventually h0).and
          (hh_locus.and (heval_rexp (fiberJacDet Y.H)))).exists
      rw [hreq] at ht0
      exact hloc.2.2.1 ht0
    · filter_upwards [(hpow_tend N hN_pos).eventually hbd, heval_rexp (fiberJacDet Y.H),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        t htbd hreq htpos ht1
      rw [hreq, ← pow_mul] at htbd
      have hleE : N * EΔ b ≤ E := Nat.mul_le_mul_left N (by
        cases b
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_left _ _))
      exact le_trans (pow_le_pow_of_le_one (show (0 : ℝ) ≤ t from htpos.le) ht1.le hleE) htbd
  have hG_bd : ∀ r : Fin Y.r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ E ≤ |evalExpPoly le_rfl (Y.G r)
        (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))| := fun r ↦ by
    rcases hEG (b, r) w0 hw0_Ub with h0 | hbd
    · exfalso
      obtain ⟨t, ht0, hloc, hreq⟩ :=
        (((hpow_tend N hN_pos).eventually h0).and (hh_locus.and (heval_rexp (Y.G r)))).exists
      rw [hreq] at ht0
      exact (hloc.2.2.2.2 r).ne' ht0
    · filter_upwards [(hpow_tend N hN_pos).eventually hbd, heval_rexp (Y.G r),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        t htbd hreq htpos ht1
      rw [hreq, ← pow_mul] at htbd
      have hleE : N * EG (b, r) ≤ E := Nat.mul_le_mul_left N
        (((Finset.le_sup (f := EG) (Finset.mem_univ (b, r))).trans (le_max_left _ _)).trans
          (le_max_right _ _))
      exact le_trans (pow_le_pow_of_le_one (show (0 : ℝ) ≤ t from htpos.le) ht1.le hleE) htbd
  have hB_bd : ∀ l : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ E ≤ |1 - (h t l) ^ 2| := fun l ↦ by
    rcases hEB (b, l) w0 hw0_Ub with h0 | hbd
    · exfalso
      obtain ⟨t, ht0, hloc, hheq⟩ :=
        (((hpow_tend N hN_pos).eventually h0).and (hh_locus.and hh_eq)).exists
      have hhl := mem_wUnitCube_iff.mp (openUnitCube_append_iff.mp hloc.1).2 l
      have hsub0 : 1 - (h t l) ^ 2 = 0 := by
        have := congrFun hheq l
        dsimp only at ht0
        rw [this] at ht0
        nlinarith [ht0]
      nlinarith [hhl.1, hhl.2]
    · filter_upwards [(hpow_tend N hN_pos).eventually hbd, hh_eq,
        self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        t htbd hheq htpos ht1
      have hsq : γb b (Fin.snoc w0 (t ^ N)) l * γb b (Fin.snoc w0 (t ^ N)) l = (h t l) ^ 2 := by
        rw [congrFun hheq l, sq]
      rw [hsq, ← pow_mul] at htbd
      have hleE : N * EB (b, l) ≤ E := Nat.mul_le_mul_left N
        (((Finset.le_sup (f := EB) (Finset.mem_univ (b, l))).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      exact le_trans (pow_le_pow_of_le_one (show (0 : ℝ) ≤ t from htpos.le) ht1.le hleE) htbd
  exact ⟨hx_cube, σ, h, hσ, hh_an, hh0_cube, hh0_not, hh_locus, hΔ_bd, hG_bd, hB_bd⟩

end PaperLib

namespace Real

/-! ### Section 3: Compatibility Corollaries in `namespace Real` -/

/-- **Uniform Minimal Nonzero `F`-Residual Order**: specialized jet-truncation corollary of
`PaperLib.exists_uniform_F_residual_lower_bound`. For every `SmoothCurvePiece n m`, there exist
exponents `EF : Fin Y.q → ℕ` such that along any open-cube nonsingular solution curve of `Y.H = 0`
above `s₀ + σ t^N` (`σ ∈ {1, -1}`, `1 ≤ N`), a residual bound `|Y.F a| ≤ C' * t^(D + 1 - E)` with
`E + N * EF a ≤ D` forces exact vanishing `Y.F a = 0` near `0+`. -/
public theorem exists_uniform_F_residual_order {n m : ℕ} (Y : SmoothCurvePiece n m) :
    ∃ EF : Fin Y.q → ℕ, ∀ (a : Fin Y.q) (N D E : ℕ), 1 ≤ N → E + N * EF a ≤ D →
      ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      ∀ (x : Fin n → ℝ) (s₀ : ℝ) (yStar : ℝ → Fin m → ℝ) (C' : ℝ),
        (∀ᶠ t in 𝓝[>] (0 : ℝ),
          Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t) ∈ wOpenCube ((n + 1) + m) ∧
          (∀ i : Fin m, evalExpPoly le_rfl (Y.H i)
            (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) = 0) ∧
          evalExpPoly le_rfl (fiberJacDet Y.H)
            (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) ≠ 0 ∧
          |evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t))| ≤
            C' * t ^ (D + 1 - E)) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t)) = 0 := by
  obtain ⟨EF, hEF⟩ := PaperLib.exists_uniform_F_residual_lower_bound Y
  refine ⟨EF, fun a N D E hN hED σ hσ x s₀ yStar C' hev ↦ ?_⟩
  have hpow_tend : Tendsto (fun t : ℝ ↦ t ^ N) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ ht ↦ pow_pos ht N)
    simpa [zero_pow (by omega : N ≠ 0)] using
      ((continuous_pow N).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), max C' 0 * t ^ (D + 1 - E - N * EF a) < 1 := by
    have hc : ContinuousAt (fun t : ℝ ↦ max C' 0 * t ^ (D + 1 - E - N * EF a)) 0 :=
      (continuous_const.mul (continuous_pow _)).continuousAt
    have h0' : max C' 0 * (0 : ℝ) ^ (D + 1 - E - N * EF a) < 1 := by
      rw [zero_pow (by omega), mul_zero]; exact zero_lt_one
    exact nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds h0'))
  filter_upwards [hpow_tend.eventually (hEF a σ hσ x s₀), hev, hsmall, self_mem_nhdsWithin] with
    t htbd ⟨htc, htH, htΔ, htres⟩ htsm htpos
  rcases htbd (yStar t) htc htH htΔ with h0 | hlb
  · exact h0
  · exfalso
    have ht0 : (0 : ℝ) < t := htpos
    rw [← pow_mul] at hlb
    have hpow_split : t ^ (D + 1 - E) = t ^ (D + 1 - E - N * EF a) * t ^ (N * EF a) := by
      rw [← pow_add]; congr 1; omega
    have hlt : |evalExpPoly le_rfl (Y.F a)
        (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t))| < t ^ (N * EF a) := by
      calc |evalExpPoly le_rfl (Y.F a)
            (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (yStar t))|
          ≤ max C' 0 * t ^ (D + 1 - E) :=
            le_trans htres (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _))
        _ = (max C' 0 * t ^ (D + 1 - E - N * EF a)) * t ^ (N * EF a) := by
            rw [hpow_split]; ring
        _ < 1 * t ^ (N * EF a) := mul_lt_mul_of_pos_right htsm (pow_pos ht0 _)
        _ = t ^ (N * EF a) := one_mul _
    linarith

/-- **Uniform Puiseux Frontier Curve Selection**: specialized open-slice corollary of
`PaperLib.exists_uniform_puiseux_frontier_curve`. For every `SmoothCurvePiece n m` satisfying local
real-analytic propagation along `s` (which implies `IsOpen (Y.projSlice x)`), there exist a uniform
Puiseux denominator `N ≥ 1` and uniform vanishing order `E` such that every
`s₀ ∈ frontier (Y.projSlice x) ∩ (-1, 1)` is approached by a real-analytic curve
`t ↦ (s₀ + σ t^N, h t)` (`σ ∈ {1, -1}`) in `Y.locus` with `h 0 ∈ [-1, 1]^m`,
`(x, s₀, h 0) ∉ Y.locus`, and order-`≤ E` lower bounds on `|fiberJacDet Y.H|`, `|Y.G b|`, and
`|1 - (h t l)^2|`. -/
public theorem exists_uniform_puiseux_frontier_curve {n m : ℕ} (Y : SmoothCurvePiece n m)
    (hprop : ∀ (x : Fin n → ℝ) (s₀ : ℝ) (y₀ : Fin m → ℝ),
      Fin.append (Fin.snoc x s₀) y₀ ∈ Y.locus →
      ∃ γ : ℝ → Fin m → ℝ, AnalyticAt ℝ γ s₀ ∧ γ s₀ = y₀ ∧
        ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ Y.locus) :
    ∃ (N E : ℕ), 1 ≤ N ∧
      ∀ (x : Fin n → ℝ) (s₀ : ℝ),
        s₀ ∈ frontier (Y.projSlice x) ∩ Set.Ioo (-1 : ℝ) 1 →
        x ∈ wOpenCube n ∧
        ∃ (σ : ℝ) (h : ℝ → Fin m → ℝ), (σ = 1 ∨ σ = -1) ∧
          AnalyticAt ℝ h 0 ∧
          h 0 ∈ unitCube m ∧
          Fin.append (Fin.snoc x s₀) (h 0) ∉ Y.locus ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ),
            Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t) ∈ Y.locus) ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |evalExpPoly le_rfl (fiberJacDet Y.H)
              (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))|) ∧
          (∀ b : Fin Y.r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |evalExpPoly le_rfl (Y.G b)
              (Fin.append (Fin.snoc x (s₀ + σ * t ^ N)) (h t))|) ∧
          (∀ l : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t ^ E ≤ |1 - (h t l) ^ 2|) := by
  obtain ⟨N, E, hN, hcurve⟩ := PaperLib.exists_uniform_puiseux_frontier_curve Y
  refine ⟨N, E, hN, fun x s₀ ⟨hs₀_fr, _⟩ ↦ hcurve x s₀ hs₀_fr ?_⟩
  have hopen : IsOpen (Y.projSlice x) := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨y, hy⟩
    obtain ⟨γ, _, _, hγ⟩ := hprop x s y hy
    exact hγ.mono fun s' hs' ↦ ⟨γ s', hs'⟩
  have h := hs₀_fr.2
  rwa [hopen.interior_eq] at h

end Real
