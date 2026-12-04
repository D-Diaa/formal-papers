/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.BorelMoorePair
public import PaperLib.ModelTheory.OMinimality.EulerCharacteristic

import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.ModelTheory.OMinimality.CellDecomposition.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Borel–Moore Comparison with the O-Minimal Semialgebraic Euler Characteristic

This module proves that the homological Borel–Moore Euler characteristic
`RealAlgebraic.borelMooreEulerChar k A` agrees with the canonical CAD/o-minimal Euler
characteristic `TauCeti.realSemialgebraicEulerChar A` on every locally closed (equivalently,
locally compact) semialgebraic subset $A \subseteq \mathbb{R}^n$, and hence that
`TauCeti.eulerChar S` agrees with `TauCeti.realSemialgebraicEulerChar S` on every compact
semialgebraic subset $S \subseteq \mathbb{R}^n$.

1. **Cell-to-Euclidean homeomorphisms**: every `(true, …, true)`-cell in $\mathbb{R}^d$ is
   homeomorphic to $\mathbb{R}^d$ (`RealAlgebraic.isTypedOMinimalCell_all_true_homeomorph_fin`) via
   logarithmic/exponential and logistic coordinate transformations; combining with the open-cell
   projection homeomorphism `FirstOrder.Language.IsTypedOMinimalCell.exists_openCell_homeomorph`
   shows every `ι`-cell in $\mathbb{R}^n$ is homeomorphic to $\mathbb{R}^{\mathrm{dim}(\iota)}$
   (`RealAlgebraic.isTypedOMinimalCell_exists_homeomorph_fin`), and hence every CAD cell
   of dimension $d$ is homeomorphic to $\mathbb{R}^d$
   (`RealAlgebraic.isCAD_exists_homeomorph_fin`).
2. **Borel–Moore Euler characteristic of Euclidean spaces and CAD cells**: hyperplane splitting at
   $x_0 = 0$ and closed–open additivity yield `RealAlgebraic.borelMooreEulerChar_fin_univ`
   ($\chi_{\mathrm{BM}}(\mathbb{R}^d; k) = (-1)^d$), whence
   `RealAlgebraic.isCAD_borelMooreEulerChar_cell` identifies
   $\chi_{\mathrm{BM}}(E; k) = \chi(E) = (-1)^{\dim E}$ on every CAD cell $E$.
3. **Main comparison theorem and concrete witnesses**: strong induction on $\dim A$ using boundary
   dimension drop $\dim(\overline{C} \setminus C) < \dim C$ yields the comparison theorems
   `RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed`,
   `RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_locallyCompact`, and
   `RealAlgebraic.eulerChar_eq_realSemialgebraicEulerChar_of_isCompact`, together with concrete
   computations on spheres $\mathbb{S}^1$, $\mathbb{S}^2$ and the punctured open unit disk in
   $\mathbb{R}^2$.

## Main declarations

- `RealAlgebraic.isTypedOMinimalCell_all_true_homeomorph_fin`,
  `RealAlgebraic.isTypedOMinimalCell_exists_homeomorph_fin`,
  `RealAlgebraic.isCAD_exists_homeomorph_fin`.
- `RealAlgebraic.borelMooreEulerChar_fin_univ`,
  `RealAlgebraic.isCAD_borelMooreEulerChar_cell`,
  `RealAlgebraic.isCAD_borelMooreEulerChar_cell_eq_pow`.
- `RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed`,
  `RealAlgebraic.borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_locallyCompact`,
  `RealAlgebraic.eulerChar_eq_realSemialgebraicEulerChar_of_isCompact`.
- `RealAlgebraic.borelMooreEulerChar_unitSphereLocus`,
  `RealAlgebraic.realSemialgebraicEulerChar_unitSphereLocus`,
  `RealAlgebraic.borelMooreEulerChar_unitSphereLocus_one`,
  `RealAlgebraic.realSemialgebraicEulerChar_unitSphereLocus_one`,
  `RealAlgebraic.borelMooreEulerChar_unitSphereLocus_two`,
  `RealAlgebraic.realSemialgebraicEulerChar_unitSphereLocus_two`,
  `RealAlgebraic.isLocallyClosed_puncturedOpenDisk`,
  `RealAlgebraic.isSemialgebraic_puncturedOpenDisk`,
  `RealAlgebraic.borelMooreEulerChar_puncturedOpenDisk`,
  `RealAlgebraic.realSemialgebraicEulerChar_puncturedOpenDisk`.
-/

public section

noncomputable section

open FirstOrder FirstOrder.Language Set TauCeti Topology

universe u

namespace RealAlgebraic

/-! ## 1. Cell-to-Euclidean Homeomorphisms -/

section CellHomeomorph

private def sectorHomeomorphFin {n : ℕ} {B : Set (Fin n → ℝ)} (eB : B ≃ₜ (Fin n → ℝ))
    (P : (Fin n → ℝ) → ℝ → Prop) (φ ψ : B → ℝ → ℝ)
    (hP_ψ : ∀ (b : B) (s : ℝ), P b.1 (ψ b s))
    (hψφ : ∀ (b : B) (t : ℝ), P b.1 t → ψ b (φ b t) = t)
    (hφψ : ∀ (b : B) (s : ℝ), φ b (ψ b s) = s)
    (hφ_cont : Continuous fun y : {y : Fin (n + 1) → ℝ | Fin.tail y ∈ B ∧ P (Fin.tail y) (y 0)} ↦
      φ ⟨Fin.tail y.1, y.2.1⟩ (y.1 0))
    (hψ_cont : Continuous fun p : B × ℝ ↦ ψ p.1 p.2) :
    {y : Fin (n + 1) → ℝ | Fin.tail y ∈ B ∧ P (Fin.tail y) (y 0)} ≃ₜ (Fin (n + 1) → ℝ) where
  toFun y := Fin.cons (φ ⟨Fin.tail y.1, y.2.1⟩ (y.1 0)) (eB ⟨Fin.tail y.1, y.2.1⟩)
  invFun z :=
    let b := eB.symm (Fin.tail z)
    ⟨Fin.cons (ψ b (z 0)) b.1, ⟨by simp, by simp [hP_ψ]⟩⟩
  left_inv y := by
    apply Subtype.ext
    dsimp only
    simp only [Fin.tail_cons, Fin.cons_zero, eB.symm_apply_apply,
      hψφ ⟨Fin.tail y.1, y.2.1⟩ (y.1 0) y.2.2, Fin.cons_self_tail]
  right_inv z := by
    dsimp only
    simp only [Fin.tail_cons, Fin.cons_zero, Subtype.coe_eta, eB.apply_symm_apply, hφψ,
      Fin.cons_self_tail]
  continuous_toFun := by
    refine continuous_pi fun i ↦ Fin.cases hφ_cont (fun j ↦ ?_) i
    exact (continuous_apply j).comp (eB.continuous.comp
      ((continuous_pi fun k ↦ (continuous_apply k.succ).comp continuous_subtype_val).subtype_mk _))
  continuous_invFun := by
    have hb : Continuous fun z : Fin (n + 1) → ℝ ↦ eB.symm (Fin.tail z) :=
      eB.symm.continuous.comp (continuous_pi fun k ↦ continuous_apply k.succ)
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact Fin.cases (hψ_cont.comp (hb.prodMk (continuous_apply 0)))
      (fun j ↦ (continuous_apply j).comp (continuous_subtype_val.comp hb)) i

private lemma continuous_base_tail {n : ℕ} {B : Set (Fin n → ℝ)} {P : (Fin n → ℝ) → ℝ → Prop} :
    Continuous (fun y : {y : Fin (n + 1) → ℝ | Fin.tail y ∈ B ∧ P (Fin.tail y) (y 0)} ↦
      (⟨Fin.tail y.1, y.2.1⟩ : B)) :=
  (continuous_pi fun k ↦ (continuous_apply k.succ).comp continuous_subtype_val).subtype_mk _

private lemma continuous_on_base {n : ℕ} {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f B) : Continuous fun b : B ↦ f b.1 :=
  hf.comp_continuous continuous_subtype_val fun b ↦ b.2

/-- Every `(true, …, true)`-cell in `Fin d → ℝ` is homeomorphic to `Fin d → ℝ`. -/
theorem isTypedOMinimalCell_all_true_homeomorph_fin {L : Language} [L.Structure ℝ]
    {d : ℕ} {κ : Fin d → Bool} {U : Set (Fin d → ℝ)}
    (hU : L.IsTypedOMinimalCell κ U) (hκ : ∀ i, κ i = true) :
    Nonempty (U ≃ₜ (Fin d → ℝ)) := by
  induction hU with
  | zero => exact ⟨Homeomorph.Set.univ (Fin 0 → ℝ)⟩
  | sectionCell => exact False.elim (Bool.false_ne_true (hκ 0))
  | @sectorUniv m ι B _ _ ih =>
    obtain ⟨eB⟩ := ih fun j ↦ hκ j.succ
    have hset : ({y : Fin (m + 1) → ℝ | Fin.tail y ∈ B} : Set (Fin (m + 1) → ℝ)) =
        {y : Fin (m + 1) → ℝ | Fin.tail y ∈ B ∧ True} := by ext y; simp
    refine ⟨(Homeomorph.setCongr hset).trans (sectorHomeomorphFin eB (fun _ _ ↦ True)
      (fun _ t ↦ t) (fun _ s ↦ s) (fun _ _ ↦ trivial) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      ((continuous_apply 0).comp continuous_subtype_val) continuous_snd)⟩
  | @sectorIio m ι B g _ _ hg_cont _ ih =>
    obtain ⟨eB⟩ := ih fun j ↦ hκ j.succ
    have hgB := continuous_on_base hg_cont
    refine ⟨sectorHomeomorphFin eB (fun x t ↦ t < g x)
      (fun b t ↦ Real.log (g b.1 - t)) (fun b s ↦ g b.1 - Real.exp s)
      (fun b s ↦ sub_lt_self (g b.1) (Real.exp_pos s))
      (fun b t ht ↦ by rw [Real.exp_log (sub_pos.mpr ht)]; ring)
      (fun b s ↦ by rw [sub_sub_cancel, Real.log_exp]) ?_ ?_⟩
    · refine ((hgB.comp (continuous_base_tail (P := fun x t ↦ t < g x))).sub
        ((continuous_apply 0).comp continuous_subtype_val)).log fun y ↦ ?_
      exact (sub_pos.mpr y.2.2).ne'
    · exact (hgB.comp continuous_fst).sub (Real.continuous_exp.comp continuous_snd)
  | @sectorIoi m ι B f _ _ hf_cont _ ih =>
    obtain ⟨eB⟩ := ih fun j ↦ hκ j.succ
    have hfB := continuous_on_base hf_cont
    refine ⟨sectorHomeomorphFin eB (fun x t ↦ f x < t)
      (fun b t ↦ Real.log (t - f b.1)) (fun b s ↦ f b.1 + Real.exp s)
      (fun b s ↦ lt_add_of_pos_right (f b.1) (Real.exp_pos s))
      (fun b t ht ↦ by rw [Real.exp_log (sub_pos.mpr ht)]; ring)
      (fun b s ↦ by rw [add_sub_cancel_left, Real.log_exp]) ?_ ?_⟩
    · refine (((continuous_apply 0).comp continuous_subtype_val).sub
        (hfB.comp (continuous_base_tail (P := fun x t ↦ f x < t)))).log fun y ↦ ?_
      exact (sub_pos.mpr y.2.2).ne'
    · exact (hfB.comp continuous_fst).add (Real.continuous_exp.comp continuous_snd)
  | @sectorIoo m ι B f g _ _ _ hcf hcg hfib ih =>
    obtain ⟨eB⟩ := ih fun j ↦ hκ j.succ
    have hfB := continuous_on_base hcf
    have hgB := continuous_on_base hcg
    have hfg : ∀ b : B, f b.1 < g b.1 := fun b ↦
      let ⟨t, ht⟩ := hfib b.1 b.2
      ht.1.trans ht.2
    refine ⟨sectorHomeomorphFin eB (fun x t ↦ f x < t ∧ t < g x)
      (fun b t ↦ Real.log ((t - f b.1) / (g b.1 - t)))
      (fun b s ↦ (f b.1 + g b.1 * Real.exp s) / (1 + Real.exp s)) ?_ ?_ ?_ ?_ ?_⟩
    · intro b s
      have hden : 0 < 1 + Real.exp s := by positivity
      have hlt : f b.1 < g b.1 := hfg b
      have he : 0 < Real.exp s := Real.exp_pos s
      refine ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_iff₀ hden).mpr (by nlinarith)⟩
    · intro b t ⟨hft, htg⟩
      have hu : 0 < t - f b.1 := sub_pos.mpr hft
      have hv : 0 < g b.1 - t := sub_pos.mpr htg
      have huv : 0 < g b.1 - f b.1 := sub_pos.mpr (hft.trans htg)
      have hden : 1 + (t - f b.1) / (g b.1 - t) ≠ 0 := by positivity
      rw [Real.exp_log (div_pos hu hv)]
      field_simp [hv.ne', hden]
      ring
    · intro b s
      have hden : 0 < 1 + Real.exp s := by positivity
      have hfg' : f b.1 < g b.1 := hfg b
      have hdiff : g b.1 - f b.1 ≠ 0 := (sub_pos.mpr hfg').ne'
      have hnum : (f b.1 + g b.1 * Real.exp s) / (1 + Real.exp s) - f b.1 =
          (g b.1 - f b.1) * Real.exp s / (1 + Real.exp s) := by
        field_simp [hden.ne']; ring
      have hbot : g b.1 - (f b.1 + g b.1 * Real.exp s) / (1 + Real.exp s) =
          (g b.1 - f b.1) / (1 + Real.exp s) := by
        field_simp [hden.ne']; ring
      have hq : ((f b.1 + g b.1 * Real.exp s) / (1 + Real.exp s) - f b.1) /
          (g b.1 - (f b.1 + g b.1 * Real.exp s) / (1 + Real.exp s)) = Real.exp s := by
        rw [hnum, hbot]
        field_simp [hden.ne', hdiff]
      rw [hq, Real.log_exp]
    · have hc0 : Continuous fun y : {y : Fin (m + 1) → ℝ |
          Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0 ∧ y 0 < g (Fin.tail y)} ↦ y.1 0 :=
        (continuous_apply 0).comp continuous_subtype_val
      have hcfy := hfB.comp (continuous_base_tail (P := fun x t ↦ f x < t ∧ t < g x))
      have hcgy := hgB.comp (continuous_base_tail (P := fun x t ↦ f x < t ∧ t < g x))
      refine ((hc0.sub hcfy).div (hcgy.sub hc0) fun y ↦ (sub_pos.mpr y.2.2.2).ne').log fun y ↦ ?_
      exact (div_pos (sub_pos.mpr y.2.2.1) (sub_pos.mpr y.2.2.2)).ne'
    · refine ((hfB.comp continuous_fst).add
        ((hgB.comp continuous_fst).mul (Real.continuous_exp.comp continuous_snd))).div
        (continuous_const.add (Real.continuous_exp.comp continuous_snd)) fun p ↦ ?_
      exact (add_pos one_pos (Real.exp_pos p.2)).ne'

/-- Every `ι`-cell in `Fin n → ℝ` is homeomorphic to `Fin (cellTypeDim ι) → ℝ`. -/
theorem isTypedOMinimalCell_exists_homeomorph_fin
    {L : Language} [L.Structure ℝ] {n : ℕ} {ι : Fin n → Bool} {E : Set (Fin n → ℝ)}
    (hE : L.IsTypedOMinimalCell ι E) :
    Nonempty (E ≃ₜ (Fin (FirstOrder.Language.cellTypeDim ι) → ℝ)) := by
  obtain ⟨hopen, _, e, _, _, _, _, _⟩ := hE.exists_openCell_homeomorph
  obtain ⟨e'⟩ := isTypedOMinimalCell_all_true_homeomorph_fin hopen fun _ ↦ rfl
  exact ⟨e.trans e'⟩

/-- Every cell `E` of a cylindrical algebraic decomposition `𝒞` of `ℝⁿ` has natural-number
dimension `d` and is homeomorphic to `Fin d → ℝ`. -/
theorem isCAD_exists_homeomorph_fin {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}
    (h𝒞 : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    ∃ d : ℕ, semialgebraicDim E = (d : WithBot ℕ∞) ∧ Nonempty (E ≃ₜ (Fin d → ℝ)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  obtain ⟨ι, hE_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell hE
  obtain ⟨e⟩ := isTypedOMinimalCell_exists_homeomorph_fin hE_typed
  exact ⟨FirstOrder.Language.cellTypeDim ι,
    semialgebraicDim_eq_of_isOpenEmbedding (h𝒞.isConnected hE).nonempty e.isOpenEmbedding, ⟨e⟩⟩

end CellHomeomorph

/-! ## 2. Borel–Moore Euler Characteristic of Euclidean Spaces and CAD Cells -/

section EuclideanAndCellBM

/-- The Borel–Moore Euler characteristic of `Fin d → ℝ` over any division ring `k`
equals `(-1) ^ d`. -/
theorem borelMooreEulerChar_fin_univ (k : Type u) [DivisionRing k] (d : ℕ) :
    borelMooreEulerChar k (Set.univ : Set (Fin d → ℝ)) = (-1 : ℤ) ^ d := by
  induction d with
  | zero => simp [borelMooreEulerChar_fin_zero_univ]
  | succ d ih =>
    let U : Set (Fin (d + 1) → ℝ) := Set.univ
    let Z : Set (Fin (d + 1) → ℝ) := {x | x 0 = 0}
    let Hneg : Set (Fin (d + 1) → ℝ) := {x | x 0 < 0}
    let Hpos : Set (Fin (d + 1) → ℝ) := {x | 0 < x 0}
    have hZ_closed : IsClosed Z := isClosed_eq (continuous_apply 0) continuous_const
    have hZ_sa : IsSemialgebraic Z := by
      have heq : Z = {x : Fin (d + 1) → ℝ | MvPolynomial.eval x (MvPolynomial.X 0) = 0} := by
        ext x; simp [Z]
      rw [heq]; exact isSemialgebraic_eval_eq_zero (MvPolynomial.X 0)
    have hUZ_lc : IsLocallyClosed (U \ Z) :=
      isLocallyClosed_sdiff_of_isClosed_preimage_val isClosed_univ.isLocallyClosed
        (hZ_closed.preimage continuous_subtype_val)
    have hUZ_sa : IsSemialgebraic (U \ Z) := isSemialgebraic_univ.sdiff hZ_sa
    have hHneg_sa : IsSemialgebraic Hneg := by
      have heq : Hneg = {x : Fin (d + 1) → ℝ | MvPolynomial.eval x (MvPolynomial.X 0) < 0} := by
        ext x; simp [Hneg]
      rw [heq]; exact isSemialgebraic_eval_neg (MvPolynomial.X 0)
    have hHneg_closed : IsClosed ((Subtype.val : ↥(U \ Z) → Fin (d + 1) → ℝ) ⁻¹' Hneg) := by
      have hpre : (Subtype.val : ↥(U \ Z) → Fin (d + 1) → ℝ) ⁻¹' Hneg =
          (Subtype.val : ↥(U \ Z) → Fin (d + 1) → ℝ) ⁻¹' {x | x 0 ≤ 0} := by
        ext ⟨x, _, hxZ⟩
        have hx0 : x 0 ≠ 0 := hxZ
        simp only [mem_preimage, mem_ofPred_eq, Hneg]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hx0⟩
      rw [hpre]
      exact (isClosed_le (continuous_apply 0) continuous_const).preimage continuous_subtype_val
    have hsplit1 := borelMooreEulerChar_eq_add_sdiff k isClosed_univ.isLocallyClosed
      isSemialgebraic_univ (Set.subset_univ Z) hZ_sa
      (hZ_closed.preimage continuous_subtype_val)
    have hsplit2 := borelMooreEulerChar_eq_add_sdiff k hUZ_lc hUZ_sa (Z := Hneg)
      (fun x (hx : x ∈ Hneg) ↦ ⟨trivial, ne_of_lt hx⟩) hHneg_sa hHneg_closed
    have hdiff_eq : (U \ Z) \ Hneg = Hpos := by
      ext x
      simp only [U, Z, Hneg, Hpos, mem_sdiff, mem_univ, true_and, mem_ofPred_eq, not_lt]
      exact ⟨fun ⟨hne, hge⟩ ↦ lt_of_le_of_ne hge (Ne.symm hne), fun hgt ↦ ⟨hgt.ne', hgt.le⟩⟩
    let eZ : Z ≃ₜ (Set.univ : Set (Fin d → ℝ)) :=
      { toFun := fun x ↦ ⟨Fin.tail x.1, trivial⟩
        invFun := fun y ↦ ⟨Fin.cons 0 y.1, rfl⟩
        left_inv := fun x ↦ Subtype.ext (by
          conv_rhs => rw [← Fin.cons_self_tail x.1]
          have hx0 : x.1 0 = 0 := x.2
          rw [hx0])
        right_inv := fun y ↦ Subtype.ext (by simp)
        continuous_toFun :=
          (continuous_pi fun j ↦ (continuous_apply j.succ).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_pi fun i ↦ Fin.cases continuous_const
          (fun j ↦ (continuous_apply j).comp continuous_subtype_val) i).subtype_mk _ }
    let ePos : Hpos ≃ₜ U :=
      { toFun := fun x ↦ ⟨Fin.cons (Real.log (x.1 0)) (Fin.tail x.1), trivial⟩
        invFun := fun y ↦ ⟨Fin.cons (Real.exp (y.1 0)) (Fin.tail y.1), Real.exp_pos (y.1 0)⟩
        left_inv := fun x ↦ Subtype.ext (by simp [Real.exp_log x.2])
        right_inv := fun y ↦ Subtype.ext (by simp [Real.log_exp])
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            exact ((continuous_apply 0).comp continuous_subtype_val).log fun x ↦ x.2.ne'
          | succ j =>
            simp only [Fin.cons_succ, Fin.tail_def]
            exact (continuous_apply j.succ).comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            exact Real.continuous_exp.comp ((continuous_apply 0).comp continuous_subtype_val)
          | succ j =>
            simp only [Fin.cons_succ, Fin.tail_def]
            exact (continuous_apply j.succ).comp continuous_subtype_val }
    let eNegPos : Hneg ≃ₜ Hpos :=
      { toFun := fun x ↦ ⟨-x.1, neg_pos.mpr x.2⟩
        invFun := fun y ↦ ⟨-y.1, neg_lt_zero.mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
        right_inv := fun y ↦ Subtype.ext (neg_neg y.1)
        continuous_toFun := continuous_subtype_val.neg.subtype_mk _
        continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
    have hZ_bm : borelMooreEulerChar k Z = (-1 : ℤ) ^ d :=
      (borelMooreEulerChar_eq_of_homeomorph k eZ).trans ih
    have hPos_bm : borelMooreEulerChar k Hpos = borelMooreEulerChar k U :=
      borelMooreEulerChar_eq_of_homeomorph k ePos
    have hNeg_bm : borelMooreEulerChar k Hneg = borelMooreEulerChar k U :=
      (borelMooreEulerChar_eq_of_homeomorph k eNegPos).trans hPos_bm
    have hCompl_bm : borelMooreEulerChar k ↥((U \ Z) \ Hneg) = borelMooreEulerChar k U :=
      (borelMooreEulerChar_eq_of_homeomorph k (Homeomorph.setCongr hdiff_eq)).trans hPos_bm
    have hsum : borelMooreEulerChar k U =
        (-1 : ℤ) ^ d + (borelMooreEulerChar k U + borelMooreEulerChar k U) := by
      conv_lhs => rw [hsplit1, hsplit2, hZ_bm, hNeg_bm, hCompl_bm]
    change borelMooreEulerChar k U = (-1 : ℤ) ^ (d + 1)
    rw [pow_succ]
    linarith

/-- On every cell `E` of a cylindrical algebraic decomposition `𝒞` of `ℝⁿ`, the Borel–Moore
Euler characteristic agrees with `TauCeti.realSemialgebraicEulerChar E`. -/
theorem isCAD_borelMooreEulerChar_cell (k : Type u) [DivisionRing k]
    {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    borelMooreEulerChar k E = realSemialgebraicEulerChar E := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  obtain ⟨ι, hE_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell hE
  obtain ⟨e⟩ := isTypedOMinimalCell_exists_homeomorph_fin hE_typed
  have he_univ : E ≃ₜ (Set.univ : Set (Fin (FirstOrder.Language.cellTypeDim ι) → ℝ)) :=
    e.trans (Homeomorph.Set.univ _).symm
  rw [borelMooreEulerChar_eq_of_homeomorph k he_univ, borelMooreEulerChar_fin_univ,
    realSemialgebraicEulerChar_eq_oMinimalCellEuler ⟨ι, hE_typed⟩]
  dsimp only
  rw [hE_typed.oMinimalCellEuler_eq, FirstOrder.Language.cellTypeEuler_def]

/-- On every cell `E` of a cylindrical algebraic decomposition `𝒞` of `ℝⁿ` of semialgebraic
dimension `d`, `borelMooreEulerChar k E = (-1) ^ d`. -/
theorem isCAD_borelMooreEulerChar_cell_eq_pow (k : Type u) [DivisionRing k]
    {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) {d : ℕ}
    (hd : semialgebraicDim E = (d : WithBot ℕ∞)) :
    borelMooreEulerChar k E = (-1 : ℤ) ^ d := by
  obtain ⟨d', hd', ⟨e⟩⟩ := isCAD_exists_homeomorph_fin h𝒞 hE
  have hdd' : d' = d := by exact_mod_cast hd'.symm.trans hd
  subst hdd'
  have he_univ : E ≃ₜ (Set.univ : Set (Fin d' → ℝ)) := e.trans (Homeomorph.Set.univ _).symm
  rw [borelMooreEulerChar_eq_of_homeomorph k he_univ, borelMooreEulerChar_fin_univ]

end EuclideanAndCellBM

/-! ## 3. Main Comparison Theorem and Concrete Witnesses -/

section ComparisonTheorem

private lemma isClosed_closure_sdiff_of_isLocallyClosed {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsLocallyClosed s) : IsClosed (closure s \ s) :=
  (compl_compl (closure s \ s)).symm ▸ hs.isOpen_coborder.isClosed_compl

private lemma borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_dim_le
    (k : Type u) [DivisionRing k] :
    ∀ (m : ℕ) (n : ℕ) (A : Set (Fin n → ℝ)),
      IsLocallyClosed A → IsSemialgebraic A → semialgebraicDim A ≤ (m : WithBot ℕ∞) →
      borelMooreEulerChar k A = realSemialgebraicEulerChar A := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n A hAlc hAsa hAdim
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · rw [borelMooreEulerChar_eq_zero_of_isEmpty, realSemialgebraicEulerChar_empty]
    obtain ⟨𝒞, h𝒞, hadap⟩ := hAsa.exists_isCAD_subset_or_disjoint
    let 𝒜 : Finset (Set (Fin n → ℝ)) := h𝒞.finite.toFinset.filter (· ⊆ A)
    have h𝒜_mem : ∀ C ∈ 𝒜, C ∈ 𝒞 ∧ C ⊆ A := fun C hC ↦ by
      have hm := Finset.mem_filter.mp hC
      exact ⟨h𝒞.finite.mem_toFinset.mp hm.1, hm.2⟩
    have h𝒜_mem' : ∀ {C : Set (Fin n → ℝ)}, C ∈ 𝒞 ∧ C ⊆ A → C ∈ 𝒜 := fun ⟨hC, hCA⟩ ↦
      Finset.mem_filter.mpr ⟨h𝒞.finite.mem_toFinset.mpr hC, hCA⟩
    have hA_eq : A = ⋃ C ∈ 𝒜, C := by
      rw [← h𝒞.sUnion_sep_subset hadap]
      ext x
      simp only [mem_sUnion, mem_ofPred_eq, mem_iUnion]
      exact exists_congr fun C ↦
        ⟨fun ⟨hC, hx⟩ ↦ ⟨h𝒜_mem' hC, hx⟩, fun ⟨hC, hx⟩ ↦ ⟨h𝒜_mem C hC, hx⟩⟩
    let W_amb : Set (Fin n → ℝ) := ⋃ C ∈ 𝒜, (closure C \ C)
    let W : Set (Fin n → ℝ) := A ∩ W_amb
    have hWamb_closed : IsClosed W_amb := isClosed_biUnion_finset fun C hC ↦
      isClosed_closure_sdiff_of_isLocallyClosed (h𝒞.isLocallyClosed (h𝒜_mem C hC).1)
    have hWamb_sa : IsSemialgebraic W_amb :=
      IsSemialgebraic.biUnion 𝒜.finite_toSet fun C hC ↦
        (h𝒞.isSemialgebraic (h𝒜_mem C hC).1).closure.sdiff (h𝒞.isSemialgebraic (h𝒜_mem C hC).1)
    have hW_relClosed : IsClosed ((Subtype.val : A → Fin n → ℝ) ⁻¹' W) := by
      have hpre : (Subtype.val : A → Fin n → ℝ) ⁻¹' W =
          (Subtype.val : A → Fin n → ℝ) ⁻¹' W_amb := by
        ext ⟨x, hxA⟩
        simp [W]
      rw [hpre]
      exact hWamb_closed.preimage continuous_subtype_val
    have hW_lc : IsLocallyClosed W :=
      isLocallyClosed_of_isClosed_preimage_val hAlc Set.inter_subset_left hW_relClosed
    have hAW_lc : IsLocallyClosed (A \ W) :=
      isLocallyClosed_sdiff_of_isClosed_preimage_val hAlc hW_relClosed
    have hW_sa : IsSemialgebraic W := hAsa.inter hWamb_sa
    have hAW_sa : IsSemialgebraic (A \ W) := hAsa.sdiff hW_sa
    have hWamb_dim : semialgebraicDim W_amb < (m : WithBot ℕ∞) := by
      have _ : Finite 𝒜 := 𝒜.finite_toSet
      have h_un : W_amb = ⋃ C : 𝒜, (closure C.1 \ C.1) := by
        ext x; simp [W_amb]
      rw [h_un, semialgebraicDim_iUnion_of_isLocallyClosed
        (u := fun C : 𝒜 ↦ closure (C : Set (Fin n → ℝ)) \ C) fun C ↦
          (isClosed_closure_sdiff_of_isLocallyClosed
            (h𝒞.isLocallyClosed (h𝒜_mem C.1 C.2).1)).isLocallyClosed]
      rcases isEmpty_or_nonempty 𝒜 with h_emp | h_ne
      · simp only [iSup_of_empty', sSup_empty]
        exact WithBot.bot_lt_coe _
      · obtain ⟨C₀, hC₀_eq⟩ := Finite.ciSup_mem
          (fun C : 𝒜 ↦ semialgebraicDim (closure C.1 \ C.1))
        rw [← hC₀_eq]
        have hC₀_mem := h𝒜_mem C₀.1 C₀.2
        have hlt := (h𝒞.isSemialgebraic hC₀_mem.1).semialgebraicDim_closure_sdiff_lt
          (h𝒞.isConnected hC₀_mem.1).nonempty
        exact hlt.trans_le ((semialgebraicDim_mono hC₀_mem.2).trans hAdim)
    have h_sub_W : ∀ S : Set (Fin n → ℝ), S ⊆ W → IsLocallyClosed S → IsSemialgebraic S →
        borelMooreEulerChar k S = realSemialgebraicEulerChar S := by
      intro S hSW hSlc hSsa
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · rw [borelMooreEulerChar_eq_zero_of_isEmpty, realSemialgebraicEulerChar_empty]
      · obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hSne
        have hdm : d < m := by
          have hlt : (d : WithBot ℕ∞) < (m : WithBot ℕ∞) :=
            hd ▸ (semialgebraicDim_mono (hSW.trans Set.inter_subset_right)).trans_lt hWamb_dim
          exact_mod_cast hlt
        exact ih d hdm n S hSlc hSsa hd.le
    have h_cell_diff : ∀ C ∈ 𝒜,
        borelMooreEulerChar k ↥(C \ W) = realSemialgebraicEulerChar (C \ W) := by
      intro C hC
      have hCm := h𝒜_mem C hC
      have hC_lc := h𝒞.isLocallyClosed hCm.1
      have hC_sa := h𝒞.isSemialgebraic hCm.1
      have hCW_sa : IsSemialgebraic (C ∩ W) := hC_sa.inter hW_sa
      have hCW_lc : IsLocallyClosed (C ∩ W) := hC_lc.inter hW_lc
      have hCW_closed : IsClosed ((Subtype.val : C → Fin n → ℝ) ⁻¹' (C ∩ W)) := by
        have hpre : (Subtype.val : C → Fin n → ℝ) ⁻¹' (C ∩ W) =
            (Subtype.val : C → Fin n → ℝ) ⁻¹' W_amb := by
          ext ⟨x, hxC⟩; simp [W, hCm.2 hxC]
        rw [hpre]
        exact hWamb_closed.preimage continuous_subtype_val
      have hbm_C := borelMooreEulerChar_eq_add_sdiff k hC_lc hC_sa Set.inter_subset_left
        hCW_sa hCW_closed
      have hbm_CW := h_sub_W (C ∩ W) Set.inter_subset_right hCW_lc hCW_sa
      have hbm_eq := isCAD_borelMooreEulerChar_cell k h𝒞 hCm.1
      have hrs_C : realSemialgebraicEulerChar C =
          realSemialgebraicEulerChar (C ∩ W) + realSemialgebraicEulerChar (C \ W) := by
        have hun : (C ∩ W) ∪ (C \ W) = C := Set.inter_union_sdiff C W
        have hdisj : Disjoint (C ∩ W) (C \ W) :=
          disjoint_sdiff_self_right.mono_left Set.inter_subset_right
        conv_lhs => rw [← hun]
        exact hCW_sa.realSemialgebraicEulerChar_union_of_disjoint (hC_sa.sdiff hW_sa) hdisj
      have h_diff_eq : C \ (C ∩ W) = C \ W := by ext x; simp
      have hbm_diff_eq : borelMooreEulerChar k ↥(C \ (C ∩ W)) = borelMooreEulerChar k ↥(C \ W) :=
        borelMooreEulerChar_eq_of_homeomorph k (Homeomorph.setCongr h_diff_eq)
      linarith
    have h_rel_closed_diff : ∀ {S : Set (Fin n → ℝ)}, S ⊆ A \ W →
        ∀ C ∈ 𝒜, IsClosed ((Subtype.val : S → Fin n → ℝ) ⁻¹' (C \ W)) := by
      intro S hS C hC
      have hpre : (Subtype.val : S → Fin n → ℝ) ⁻¹' (C \ W) =
          (Subtype.val : S → Fin n → ℝ) ⁻¹' closure C := by
        ext ⟨x, hxS⟩
        have hxAW := hS hxS
        simp only [Set.mem_preimage, Set.mem_sdiff]
        refine ⟨fun hxCW ↦ subset_closure hxCW.1, fun hxcl ↦ ⟨?_, hxAW.2⟩⟩
        by_contra hxC
        have hxWamb : x ∈ W_amb := by
          refine mem_iUnion₂.mpr ⟨C, hC, hxcl, hxC⟩
        exact hxAW.2 ⟨hxAW.1, hxWamb⟩
      rw [hpre]
      exact isClosed_closure.preimage continuous_subtype_val
    have h_lc_union : ∀ ℱ : Finset (Set (Fin n → ℝ)), (∀ C ∈ ℱ, C ∈ 𝒜) →
        IsLocallyClosed (⋃ C ∈ ℱ, (C \ W)) := by
      intro ℱ hℱ
      refine isLocallyClosed_of_isClosed_preimage_val hAW_lc ?_ ?_
      · exact Set.iUnion₂_subset fun C hC ↦ Set.sdiff_subset_sdiff_left (h𝒜_mem C (hℱ C hC)).2
      · have hpre : (Subtype.val : ↥(A \ W) → Fin n → ℝ) ⁻¹' (⋃ C ∈ ℱ, (C \ W)) =
            ⋃ C ∈ ℱ, ((Subtype.val : ↥(A \ W) → Fin n → ℝ) ⁻¹' (C \ W)) := by
          ext x; simp
        rw [hpre]
        exact isClosed_biUnion_finset fun C hC ↦ h_rel_closed_diff Subset.rfl C (hℱ C hC)
    have h_sa_union : ∀ ℱ : Finset (Set (Fin n → ℝ)), (∀ C ∈ ℱ, C ∈ 𝒜) →
        IsSemialgebraic (⋃ C ∈ ℱ, (C \ W)) := fun ℱ hℱ ↦
      IsSemialgebraic.biUnion ℱ.finite_toSet fun C hC ↦
        (h𝒞.isSemialgebraic (h𝒜_mem C (hℱ C hC)).1).sdiff hW_sa
    have h_sum_union : ∀ ℱ : Finset (Set (Fin n → ℝ)), (∀ C ∈ ℱ, C ∈ 𝒜) →
        borelMooreEulerChar k ↥(⋃ C ∈ ℱ, (C \ W)) = ∑ C ∈ ℱ, borelMooreEulerChar k ↥(C \ W) ∧
        realSemialgebraicEulerChar (⋃ C ∈ ℱ, (C \ W)) =
          ∑ C ∈ ℱ, realSemialgebraicEulerChar (C \ W) := by
      intro ℱ
      induction ℱ using Finset.induction with
      | empty =>
        intro _
        have hemp : (⋃ C ∈ (∅ : Finset (Set (Fin n → ℝ))), (C \ W)) = ∅ := by simp
        rw [hemp, Finset.sum_empty, borelMooreEulerChar_eq_zero_of_isEmpty,
          realSemialgebraicEulerChar_empty]
        exact ⟨rfl, rfl⟩
      | @insert C₀ ℱ' hC₀_notMem ihℱ =>
        intro hℱ
        have hC₀A : C₀ ∈ 𝒜 := hℱ C₀ (Finset.mem_insert_self C₀ ℱ')
        have hℱ'A : ∀ C ∈ ℱ', C ∈ 𝒜 := fun C hC ↦ hℱ C (Finset.mem_insert_of_mem hC)
        rcases ihℱ hℱ'A with ⟨ih_bm, ih_rs⟩
        let U_ℱ := ⋃ C ∈ insert C₀ ℱ', (C \ W)
        let U_rest := ⋃ C ∈ ℱ', (C \ W)
        have hU_eq : U_ℱ = (C₀ \ W) ∪ U_rest := by
          ext x; simp [U_ℱ, U_rest]
        have hU_sub : U_ℱ ⊆ A \ W := Set.iUnion₂_subset fun C hC ↦
          Set.sdiff_subset_sdiff_left (h𝒜_mem C (hℱ C hC)).2
        have hC₀_sub : C₀ \ W ⊆ U_ℱ := fun _ hx ↦
          mem_iUnion₂.mpr ⟨C₀, Finset.mem_insert_self C₀ ℱ', hx⟩
        have hdisj : Disjoint (C₀ \ W) U_rest := by
          refine Set.disjoint_iUnion₂_right.mpr fun C hC ↦ ?_
          have hne : C₀ ≠ C := fun heq ↦ hC₀_notMem (heq ▸ hC)
          exact (h𝒞.isPartition.pairwiseDisjoint (h𝒜_mem C₀ hC₀A).1
            (h𝒜_mem C (hℱ'A C hC)).1 hne).mono Set.sdiff_subset Set.sdiff_subset
        have h_diff_rest : U_ℱ \ (C₀ \ W) = U_rest := by
          rw [hU_eq, Set.union_sdiff_left, hdisj.symm.sdiff_eq_left]
        have hC₀W_sa : IsSemialgebraic (C₀ \ W) :=
          (h𝒞.isSemialgebraic (h𝒜_mem C₀ hC₀A).1).sdiff hW_sa
        have hbm_step := borelMooreEulerChar_eq_add_sdiff k (h_lc_union _ hℱ) (h_sa_union _ hℱ)
          hC₀_sub hC₀W_sa (h_rel_closed_diff hU_sub C₀ hC₀A)
        have hbm_rest : borelMooreEulerChar k ↥(U_ℱ \ (C₀ \ W)) =
            borelMooreEulerChar k ↥U_rest :=
          borelMooreEulerChar_eq_of_homeomorph k (Homeomorph.setCongr h_diff_rest)
        rw [hbm_rest, ih_bm] at hbm_step
        have hrs_step : realSemialgebraicEulerChar U_ℱ =
            realSemialgebraicEulerChar (C₀ \ W) + realSemialgebraicEulerChar U_rest := by
          rw [hU_eq]
          exact hC₀W_sa.realSemialgebraicEulerChar_union_of_disjoint (h_sa_union _ hℱ'A) hdisj
        rw [ih_rs] at hrs_step
        rw [Finset.sum_insert hC₀_notMem, Finset.sum_insert hC₀_notMem]
        exact ⟨hbm_step, hrs_step⟩
    have hAW_union_eq : (⋃ C ∈ 𝒜, (C \ W)) = A \ W := by
      ext x
      simp only [mem_iUnion, mem_sdiff]
      constructor
      · rintro ⟨C, hC, hxC, hxW⟩
        exact ⟨(h𝒜_mem C hC).2 hxC, hxW⟩
      · rintro ⟨hxA, hxW⟩
        have hxU : x ∈ ⋃ C ∈ 𝒜, C := hA_eq ▸ hxA
        obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxU
        exact ⟨C, hC, hxC, hxW⟩
    rcases h_sum_union 𝒜 (fun _ h ↦ h) with ⟨hbm_AW_sum, hrs_AW_sum⟩
    have hbm_AW : borelMooreEulerChar k ↥(A \ W) = realSemialgebraicEulerChar (A \ W) := by
      have hbm_congr : borelMooreEulerChar k ↥(A \ W) =
          borelMooreEulerChar k ↥(⋃ C ∈ 𝒜, (C \ W)) :=
        borelMooreEulerChar_eq_of_homeomorph k (Homeomorph.setCongr hAW_union_eq.symm)
      rw [hbm_congr, hbm_AW_sum, ← hAW_union_eq, hrs_AW_sum]
      exact Finset.sum_congr rfl h_cell_diff
    have hbm_W := h_sub_W W Subset.rfl hW_lc hW_sa
    have hbm_A := borelMooreEulerChar_eq_add_sdiff k hAlc hAsa Set.inter_subset_left
      hW_sa hW_relClosed
    have hrs_A : realSemialgebraicEulerChar A =
        realSemialgebraicEulerChar W + realSemialgebraicEulerChar (A \ W) := by
      have hun : W ∪ (A \ W) = A := Set.union_sdiff_cancel Set.inter_subset_left
      conv_lhs => rw [← hun]
      exact hW_sa.realSemialgebraicEulerChar_union_of_disjoint hAW_sa disjoint_sdiff_self_right
    linarith

/-- **Main comparison theorem (locally closed sets)**: for every locally closed semialgebraic
subset `A ⊆ Fin n → ℝ` and division ring `k`, the Borel–Moore Euler characteristic
`borelMooreEulerChar k A` agrees with `TauCeti.realSemialgebraicEulerChar A`. -/
theorem borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed
    (k : Type u) [DivisionRing k] {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAlc : IsLocallyClosed A) (hAsa : IsSemialgebraic A) :
    borelMooreEulerChar k A = realSemialgebraicEulerChar A :=
  borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_dim_le k n n A hAlc hAsa
    (semialgebraicDim_le A)

/-- **Main comparison theorem (locally compact subspaces)**: for every semialgebraic subset
`A ⊆ Fin n → ℝ` whose subspace topology is locally compact and any division ring `k`,
`borelMooreEulerChar k A = TauCeti.realSemialgebraicEulerChar A`. -/
theorem borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_locallyCompact
    (k : Type u) [DivisionRing k] {n : ℕ} {A : Set (Fin n → ℝ)}
    [LocallyCompactSpace A] (hAsa : IsSemialgebraic A) :
    borelMooreEulerChar k A = realSemialgebraicEulerChar A :=
  borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed k
    (isLocallyClosed_iff_locallyCompactSpace.mpr inferInstance) hAsa

/-- **Compact comparison theorem**: for every compact semialgebraic subset `S ⊆ Fin n → ℝ`, the
CW Euler characteristic `TauCeti.eulerChar S` agrees with `TauCeti.realSemialgebraicEulerChar S`. -/
theorem eulerChar_eq_realSemialgebraicEulerChar_of_isCompact
    {n : ℕ} {S : Set (Fin n → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S) :
    let _ : FiniteCWType S := finiteCWType_of_isCompact_isSemialgebraic hScomp hSsa
    eulerChar S = realSemialgebraicEulerChar S := by
  intro _
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  exact (borelMooreEulerChar_eq_eulerChar ℚ S).symm.trans
    (borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed ℚ
      hScomp.isClosed.isLocallyClosed hSsa)

/-! ### Concrete Benchmark Witnesses -/

private def unitSphereSdiffNorthPoleHomeomorph (n : ℕ) :
    (Set.univ : Set (Fin n → ℝ)) ≃ₜ ↥(unitSphereLocus n \ {northPoleVec n}) where
  toFun w := ⟨stereoNorthInv n w.1, stereoNorthInv_mem_unitSphereLocus n w.1,
    stereoNorthInv_ne_northPoleVec n w.1⟩
  invFun u := ⟨stereoNorthFwd n u.1, trivial⟩
  left_inv w := Subtype.ext (stereoNorthFwd_stereoNorthInv n w.1)
  right_inv u := Subtype.ext (stereoNorthInv_stereoNorthFwd u.2.1 u.2.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp
      ((isOpenEmbedding_stereoNorthInv_unitSphereLocus n).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have hfwd : (fun u : ↥(unitSphereLocus n \ {northPoleVec n}) ↦ stereoNorthFwd n u.1 j) =
        fun u ↦ 2 * u.1 j.succ / (1 - u.1 0) :=
      funext fun u ↦ stereoNorthFwd_apply n u.1 j
    rw [hfwd]
    have h0 : Continuous fun u : ↥(unitSphereLocus n \ {northPoleVec n}) ↦ 1 - u.1 0 :=
      continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)
    have hne : ∀ u : ↥(unitSphereLocus n \ {northPoleVec n}), 1 - u.1 0 ≠ 0 := fun u ↦ by
      intro hsub
      have hu0 : u.1 0 = 1 := (sub_eq_zero.mp hsub).symm
      exact u.2.2 ((eq_northPoleVec_iff_of_mem_unitSphereLocus u.2.1).mpr hu0)
    exact (continuous_const.mul ((continuous_apply j.succ).comp continuous_subtype_val)).div
      h0 hne

/-- The Borel–Moore Euler characteristic of the unit `n`-sphere `unitSphereLocus n` is
`1 + (-1) ^ n`. -/
theorem borelMooreEulerChar_unitSphereLocus (k : Type u) [DivisionRing k] (n : ℕ) :
    borelMooreEulerChar k (unitSphereLocus n) = 1 + (-1 : ℤ) ^ n := by
  let Z : Set (Fin (n + 1) → ℝ) := {northPoleVec n}
  have hZ_sub : Z ⊆ unitSphereLocus n :=
    Set.singleton_subset_iff.mpr (northPoleVec_mem_unitSphereLocus n)
  have hZ_closed : IsClosed ((Subtype.val : unitSphereLocus n → Fin (n + 1) → ℝ) ⁻¹' Z) :=
    isClosed_singleton.preimage continuous_subtype_val
  have hadd := borelMooreEulerChar_eq_add_sdiff k (isClosed_unitSphereLocus n).isLocallyClosed
    (isSemialgebraic_unitSphereLocus n) hZ_sub (isSemialgebraic_singleton (northPoleVec n))
    hZ_closed
  have hZ_bm : borelMooreEulerChar k Z = 1 :=
    (borelMooreEulerChar_eq_of_homeomorph k ((Homeomorph.homeomorphOfUnique Z (Fin 0 → ℝ)).trans
      (Homeomorph.Set.univ (Fin 0 → ℝ)).symm)).trans
      (borelMooreEulerChar_fin_zero_univ k)
  have hcomp_bm : borelMooreEulerChar k ↥(unitSphereLocus n \ Z) = (-1 : ℤ) ^ n :=
    (borelMooreEulerChar_eq_of_homeomorph k (unitSphereSdiffNorthPoleHomeomorph n).symm).trans
      (borelMooreEulerChar_fin_univ k n)
  rw [hadd, hZ_bm, hcomp_bm]

/-- The real semialgebraic Euler characteristic of the unit `n`-sphere `unitSphereLocus n` is
`1 + (-1) ^ n`. -/
theorem realSemialgebraicEulerChar_unitSphereLocus (n : ℕ) :
    realSemialgebraicEulerChar (unitSphereLocus n) = 1 + (-1 : ℤ) ^ n := by
  have hlc := (isClosed_unitSphereLocus n).isLocallyClosed
  rw [← borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed ℚ hlc
    (isSemialgebraic_unitSphereLocus n)]
  exact borelMooreEulerChar_unitSphereLocus ℚ n

/-- Concrete witness: the Borel–Moore Euler characteristic of the unit circle `S¹` is `0`. -/
theorem borelMooreEulerChar_unitSphereLocus_one (k : Type u) [DivisionRing k] :
    borelMooreEulerChar k (unitSphereLocus 1) = 0 := by
  rw [borelMooreEulerChar_unitSphereLocus]
  norm_num

/-- Concrete witness: the real semialgebraic Euler characteristic of the unit circle `S¹` is `0`. -/
theorem realSemialgebraicEulerChar_unitSphereLocus_one :
    realSemialgebraicEulerChar (unitSphereLocus 1) = 0 := by
  rw [realSemialgebraicEulerChar_unitSphereLocus]
  norm_num

/-- Concrete witness: the Borel–Moore Euler characteristic of the unit `2`-sphere `S²` is `2`. -/
theorem borelMooreEulerChar_unitSphereLocus_two (k : Type u) [DivisionRing k] :
    borelMooreEulerChar k (unitSphereLocus 2) = 2 := by
  rw [borelMooreEulerChar_unitSphereLocus]
  norm_num

/-- Concrete witness: the real semialgebraic Euler characteristic of the unit `2`-sphere `S²` is
`2`. -/
theorem realSemialgebraicEulerChar_unitSphereLocus_two :
    realSemialgebraicEulerChar (unitSphereLocus 2) = 2 := by
  rw [realSemialgebraicEulerChar_unitSphereLocus]
  norm_num

/-- The punctured open unit disk `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0}` is locally
closed (in fact open) in `ℝ²`. -/
theorem isLocallyClosed_puncturedOpenDisk :
    IsLocallyClosed {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} := by
  have hopen1 : IsOpen {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hopen2 : IsOpen {x : Fin 2 → ℝ | x ≠ (0 : Fin 2 → ℝ)} := isClosed_singleton.isOpen_compl
  exact (hopen1.inter hopen2).isLocallyClosed

/-- The punctured open unit disk `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0}` is
semialgebraic in `ℝ²`. -/
theorem isSemialgebraic_puncturedOpenDisk :
    IsSemialgebraic {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} := by
  have heq : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} =
      {x : Fin 2 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) <
        MvPolynomial.eval x 1} ∩ ({(0 : Fin 2 → ℝ)})ᶜ := by
    ext x; simp
  rw [heq]
  exact (isSemialgebraic_eval_lt (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1).inter
    (isSemialgebraic_singleton 0).compl

private def openDiskHomeomorphUniv :
    ↥{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} ≃ₜ (Set.univ : Set (Fin 2 → ℝ)) where
  toFun x := ⟨(1 / Real.sqrt (1 - (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1, trivial⟩
  invFun y := ⟨(1 / Real.sqrt (1 + (y.1 0 ^ 2 + y.1 1 ^ 2))) • y.1, by
    have hden : 0 < 1 + (y.1 0 ^ 2 + y.1 1 ^ 2) := by positivity
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, one_div, mul_pow, inv_pow,
      Real.sq_sqrt hden.le]
    have hnonneg : 0 ≤ y.1 0 ^ 2 + y.1 1 ^ 2 := by positivity
    nlinarith [mul_inv_cancel₀ hden.ne']⟩
  left_inv x := by
    apply Subtype.ext
    have hlt : x.1 0 ^ 2 + x.1 1 ^ 2 < 1 := x.2
    have h1 : 0 < 1 - (x.1 0 ^ 2 + x.1 1 ^ 2) := sub_pos.mpr hlt
    have hs1 : 0 < Real.sqrt (1 - (x.1 0 ^ 2 + x.1 1 ^ 2)) := Real.sqrt_pos.mpr h1
    have hsum : 1 + (((1 / Real.sqrt (1 - (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1) 0 ^ 2 +
        ((1 / Real.sqrt (1 - (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1) 1 ^ 2) =
        (1 - (x.1 0 ^ 2 + x.1 1 ^ 2))⁻¹ := by
      simp only [Pi.smul_apply, smul_eq_mul, one_div, mul_pow, inv_pow, Real.sq_sqrt h1.le]
      field_simp [h1.ne']
      ring
    dsimp only
    rw [hsum, Real.sqrt_inv]
    simp only [one_div, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ hs1.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    have h1 : 0 < 1 + (y.1 0 ^ 2 + y.1 1 ^ 2) := by positivity
    have hs1 : 0 < Real.sqrt (1 + (y.1 0 ^ 2 + y.1 1 ^ 2)) := Real.sqrt_pos.mpr h1
    have hsum : 1 - (((1 / Real.sqrt (1 + (y.1 0 ^ 2 + y.1 1 ^ 2))) • y.1) 0 ^ 2 +
        ((1 / Real.sqrt (1 + (y.1 0 ^ 2 + y.1 1 ^ 2))) • y.1) 1 ^ 2) =
        (1 + (y.1 0 ^ 2 + y.1 1 ^ 2))⁻¹ := by
      simp only [Pi.smul_apply, smul_eq_mul, one_div, mul_pow, inv_pow, Real.sq_sqrt h1.le]
      field_simp [h1.ne']
      ring
    dsimp only
    rw [hsum, Real.sqrt_inv]
    simp only [one_div, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ hs1.ne', one_smul]
  continuous_toFun := by
    have hc : Continuous fun x : ↥{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} ↦
        1 / Real.sqrt (1 - (x.1 0 ^ 2 + x.1 1 ^ 2)) := by
      refine continuous_const.div (Continuous.sqrt ?_) fun x ↦
        (Real.sqrt_pos.mpr (sub_pos.mpr x.2)).ne'
      exact continuous_const.sub ((((continuous_apply 0).comp continuous_subtype_val).pow 2).add
        (((continuous_apply 1).comp continuous_subtype_val).pow 2))
    exact (hc.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun y : ↥(Set.univ : Set (Fin 2 → ℝ)) ↦
        1 / Real.sqrt (1 + (y.1 0 ^ 2 + y.1 1 ^ 2)) := by
      refine continuous_const.div (Continuous.sqrt ?_) fun y ↦ ?_
      · exact continuous_const.add ((((continuous_apply 0).comp continuous_subtype_val).pow 2).add
          (((continuous_apply 1).comp continuous_subtype_val).pow 2))
      · have hpos : 0 < 1 + (y.1 0 ^ 2 + y.1 1 ^ 2) := by positivity
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact (hc.smul continuous_subtype_val).subtype_mk _

/-- Concrete witness: the Borel–Moore Euler characteristic of the punctured open unit disk in `ℝ²`
is `0`. -/
theorem borelMooreEulerChar_puncturedOpenDisk (k : Type u) [DivisionRing k] :
    borelMooreEulerChar k ↥{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} = 0 := by
  let D : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
  let Z : Set (Fin 2 → ℝ) := {0}
  have hD_open : IsOpen D :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hD_sa : IsSemialgebraic D := by
    have heq : D = {x : Fin 2 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 +
        MvPolynomial.X 1 ^ 2) < MvPolynomial.eval x 1} := by
      ext x; simp [D]
    rw [heq]
    exact isSemialgebraic_eval_lt (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) 1
  have hZ_sub : Z ⊆ D := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    norm_num [D]
  have hadd := borelMooreEulerChar_eq_add_sdiff k hD_open.isLocallyClosed hD_sa hZ_sub
    (isSemialgebraic_singleton 0) (isClosed_singleton.preimage continuous_subtype_val)
  have hD_bm : borelMooreEulerChar k D = 1 := by
    rw [borelMooreEulerChar_eq_of_homeomorph k openDiskHomeomorphUniv, borelMooreEulerChar_fin_univ]
    norm_num
  have hZ_bm : borelMooreEulerChar k Z = 1 :=
    (borelMooreEulerChar_eq_of_homeomorph k ((Homeomorph.homeomorphOfUnique Z (Fin 0 → ℝ)).trans
      (Homeomorph.Set.univ (Fin 0 → ℝ)).symm)).trans
      (borelMooreEulerChar_fin_zero_univ k)
  have hdiff_eq : D \ Z = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} := by
    ext x; simp [D, Z]
  rw [borelMooreEulerChar_eq_of_homeomorph k (Homeomorph.setCongr hdiff_eq.symm)]
  linarith

/-- Concrete witness: the real semialgebraic Euler characteristic of the punctured open unit disk
in `ℝ²` is `0`. -/
theorem realSemialgebraicEulerChar_puncturedOpenDisk :
    realSemialgebraicEulerChar {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x ≠ 0} = 0 := by
  rw [← borelMooreEulerChar_eq_realSemialgebraicEulerChar_of_isLocallyClosed
    ℚ isLocallyClosed_puncturedOpenDisk isSemialgebraic_puncturedOpenDisk]
  exact borelMooreEulerChar_puncturedOpenDisk ℚ

end ComparisonTheorem

end RealAlgebraic

end
