/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Class
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Coordinate Changes, Reciprocals, and Hadamard Division in Denjoy–Carleman Classes

This module proves stability of Denjoy–Carleman classes `C^M(U)` under affine coordinate changes,
reciprocals of nonvanishing functions, and Hadamard coordinate and radial division at the origin.

## Main declarations

* `Ultradifferentiable.IsDenjoyCarlemanOn.comp_affine`: stability of `C^M` under affine maps
  `y ↦ L y + b`.
* `Ultradifferentiable.IsDenjoyCarlemanOn.inv`: reciprocal stability `f⁻¹ ∈ C^M(U)` when `f ≠ 0` on
  `U`.
* `Ultradifferentiable.hadamardCoordQuot`, `Ultradifferentiable.hadamardRadialQuot`:
  Hadamard coordinate and radial integral quotients, their fundamental-theorem-of-calculus
  identities (`mul_hadamardCoordQuot_eq`, `sum_mul_hadamardRadialQuot_eq`), and `C^M` stability
  on balls and at the origin (`isDenjoyCarlemanOn_hadamardCoordQuot`,
  `isDenjoyCarlemanOn_hadamardRadialQuot`, `isDenjoyCarlemanAt_hadamardCoordQuot`,
  `isDenjoyCarlemanAt_hadamardRadialQuot`).

## Source correspondence

* `rem:QDCbasic-properties`: stability under affine coordinate changes, reciprocals (inverse
  function base case), and division by a coordinate (`eq:algebra-jets` prerequisite).
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Nat unitInterval

namespace Ultradifferentiable

@[expose] public section

section AffineAndInv

variable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}

private lemma iteratedFDeriv_comp_clm_of_contDiffAt {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ} {h : E → F} (L : G →L[ℝ] E) {y : G}
    (hh : ContDiffAt ℝ m h (L y)) :
    iteratedFDeriv ℝ m (h ∘ L) y =
      (iteratedFDeriv ℝ m h (L y)).compContinuousLinearMap (fun _ ↦ L) := by
  have hne : ((m : ℕ) : WithTop ℕ∞) ≠ ∞ :=
    fun hc ↦ ENat.natCast_ne_top _ (WithTop.coe_injective hc)
  obtain ⟨U₀, hU₀_nhds, hU₀_cd⟩ := hh.contDiffOn (m := m) le_rfl (fun hc ↦ (hne hc).elim)
  obtain ⟨V₀, hVU₀, hV₀_open, hyV₀⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
  have hW₀_open : IsOpen (L ⁻¹' V₀) := hV₀_open.preimage L.continuous
  have hyW₀ : y ∈ L ⁻¹' V₀ := hyV₀
  have hcomp_cd : ContDiffAt ℝ m (h ∘ L) y := hh.comp y L.contDiff.contDiffAt
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW₀_open.uniqueDiffOn hcomp_cd hyW₀,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hV₀_open.uniqueDiffOn hh hyV₀]
  exact L.iteratedFDerivWithin_comp_right (hU₀_cd.mono hVU₀) hV₀_open.uniqueDiffOn
    hW₀_open.uniqueDiffOn hyW₀ le_rfl

private lemma exists_partialDerivVec_eq_iteratedFDeriv_basis {f : (Fin d → ℝ) → ℝ} :
    ∀ {m : ℕ} (a : Fin m → Fin d),
      ∃ α : MultiIndex d, α.degree = m ∧
        ∀ {x : Fin d → ℝ}, ContDiffAt ℝ m f x →
          iteratedFDeriv ℝ m f x (fun k ↦ Pi.single (a k) 1) = partialDerivVec ℝ α f x
  | 0, _ => ⟨0, MultiIndex.degree_zero, fun {_} _ ↦ by
      rw [iteratedFDeriv_zero_apply, partialDerivVec_zero]⟩
  | m + 1, a => by
    obtain ⟨α', hdeg', hα'⟩ :=
      exists_partialDerivVec_eq_iteratedFDeriv_basis (f := f) (a ∘ Fin.succ)
    refine ⟨Pi.single (a 0) 1 + α',
      by rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg', add_comm], fun {x} hf ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hne_infty : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ :=
      fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h)
    let v : Fin (m + 1) → Fin d → ℝ := fun k ↦ Pi.single (a k) (1 : ℝ)
    have hev : (fun y ↦ iteratedFDeriv ℝ m f y (Fin.tail v)) =ᶠ[𝓝 x]
        partialDerivVec ℝ α' f := by
      filter_upwards [hf.eventually hne_infty] with y hy
      exact hα' (hy.of_le (by norm_cast; omega))
    change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m f y (Fin.tail v)) x (v 0) = _
    rw [hev.fderiv_eq, ← partialDerivVec_single_add (a 0) α' (by rwa [hdeg'])]

/-- Affine coordinate change stability: if `f ∈ C^M(U)` and `y ↦ L y + b` maps `V` into open `U`,
then `y ↦ f (L y + b)` belongs to `C^M(V)`. -/
theorem IsDenjoyCarlemanOn.comp_affine {m : ℕ} (hM : IsWeightSeq M)
    {V : Set (Fin m → ℝ)} (hU : IsOpen U) (L : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ)) (b : Fin d → ℝ)
    (hmaps : MapsTo (fun y ↦ L y + b) V U) (hf : IsDenjoyCarlemanOn M U f) :
    IsDenjoyCarlemanOn M V (fun y ↦ f (L y + b)) := by
  let ψ : (Fin m → ℝ) → (Fin d → ℝ) := fun y ↦ L y + b
  have hψ_cd : ContDiff ℝ ∞ ψ := (L.contDiff.add contDiff_const).of_le le_top
  refine ⟨hf.1.comp hψ_cd.contDiffOn hmaps, fun K hKV hKc ↦ ?_⟩
  have hsub_img : ψ '' K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩; exact hmaps (hKV hy)
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.2 (ψ '' K) hsub_img (hKc.image hψ_cd.continuous)
  let C : ℝ := max ((d : ℝ) * ‖L‖) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, C * B, hA, mul_pos hC hB, fun α y hy ↦ ?_⟩
  have hfy : ContDiffAt ℝ ∞ f (ψ y) := hf.1.contDiffAt (hU.mem_nhds (hmaps (hKV hy)))
  have hcomp : iteratedFDeriv ℝ α.degree (fun z ↦ f (L z + b)) y =
      (iteratedFDeriv ℝ α.degree f (ψ y)).compContinuousLinearMap (fun _ ↦ L) := by
    have hshift : (fun z ↦ f (L z + b)) = (fun w ↦ f (w + b)) ∘ L := rfl
    have hwb : ContDiffAt ℝ α.degree (fun w ↦ f (w + b)) (L y) :=
      (hfy.comp (L y) (contDiffAt_id.add contDiffAt_const)).of_le (by norm_cast; exact le_top)
    rw [hshift, iteratedFDeriv_comp_clm_of_contDiffAt L hwb,
      iteratedFDeriv_comp_add_right α.degree b]
  rw [partialDerivVec_def, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let c : Fin α.degree → Fin d → ℝ := fun k j ↦ L (Pi.single (α.coordFun k) 1) j
  have hdecomp : (fun k : Fin α.degree ↦ L (Pi.single (α.coordFun k) 1)) =
      fun k ↦ ∑ j : Fin d, c k j • Pi.single j (1 : ℝ) := by
    funext k; ext j; simp [c, Finset.sum_apply, Pi.single_apply]
  rw [hdecomp, ContinuousMultilinearMap.map_sum_finset]
  have hterm : ∀ a : Fin α.degree → Fin d,
      |iteratedFDeriv ℝ α.degree f (ψ y) (fun k ↦ c k (a k) • Pi.single (a k) 1)| ≤
        ‖L‖ ^ α.degree * (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) := by
    intro a
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul]
    obtain ⟨β, hβdeg, hβeq⟩ := exists_partialDerivVec_eq_iteratedFDeriv_basis (f := f) a
    rw [hβeq (hfy.of_le (by norm_cast; exact le_top))]
    have hc_prod : |∏ k : Fin α.degree, c k (a k)| ≤ ‖L‖ ^ α.degree := by
      rw [Finset.abs_prod]
      calc ∏ k : Fin α.degree, |c k (a k)|
          ≤ ∏ _k : Fin α.degree, ‖L‖ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
            have h1 : |c k (a k)| ≤ ‖L (Pi.single (α.coordFun k) (1 : ℝ))‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (L (Pi.single (α.coordFun k) 1)) (a k)
            have h2 : ‖L (Pi.single (α.coordFun k) (1 : ℝ))‖ ≤ ‖L‖ := by
              have hunit : ‖(Pi.single (α.coordFun k) (1 : ℝ) : Fin m → ℝ)‖ = 1 := by
                rw [Pi.norm_single, norm_one]
              simpa [hunit] using L.le_opNorm (Pi.single (α.coordFun k) (1 : ℝ))
            exact h1.trans h2
        _ = ‖L‖ ^ α.degree := by simp
    have hfb : |_root_.partialDerivVec ℝ β f (ψ y)| ≤
        A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
      simpa [hβdeg] using hbd β (ψ y) ⟨y, hy, rfl⟩
    exact mul_le_mul hc_prod hfb (abs_nonneg _) (pow_nonneg (norm_nonneg L) _)
  calc |∑ a : Fin α.degree → Fin d,
          iteratedFDeriv ℝ α.degree f (ψ y) (fun k ↦ c k (a k) • Pi.single (a k) 1)|
      ≤ ∑ a : Fin α.degree → Fin d,
          |iteratedFDeriv ℝ α.degree f (ψ y) (fun k ↦ c k (a k) • Pi.single (a k) 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin α.degree → Fin d,
          (‖L‖ ^ α.degree * (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree)) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = ((d : ℝ) * ‖L‖) ^ α.degree *
          (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) := by
        simp [Finset.sum_const, Fintype.card_fin, mul_pow, mul_assoc]
    _ ≤ C ^ α.degree * (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) := by
        have hMk := (hM.pos α.degree).le
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (by positivity)
    _ = A * (C * B) ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by rw [mul_pow]; ring

/-- Reciprocal stability: if `f ∈ C^M(U)` never vanishes on open `U`, then `f⁻¹ ∈ C^M(U)`. -/
theorem IsDenjoyCarlemanOn.inv (hM : IsWeightSeq M) (hU : IsOpen U)
    (hf : IsDenjoyCarlemanOn M U f) (hne : ∀ x ∈ U, f x ≠ 0) :
    IsDenjoyCarlemanOn M U (fun x ↦ (f x)⁻¹) := by
  let g : (Fin d → ℝ) → ℝ := fun x ↦ (f x)⁻¹
  have hg_cd : ContDiffOn ℝ ∞ g U := hf.1.inv hne
  refine ⟨hg_cd, fun K hKU hKc ↦ ?_⟩
  by_cases hK : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hK (hf.1.continuousOn.mono hKU).abs
    let δ : ℝ := |f x₀|
    have hδ : 0 < δ := abs_pos.mpr (hne x₀ (hKU hx₀))
    have hδ_le : ∀ x ∈ K, δ ≤ |f x| := fun x hx ↦ hmin hx
    obtain ⟨A, B, hA, hB, hbd⟩ := hf.2 K hKU hKc
    let q : ℝ := A * δ⁻¹
    have hq : 0 < q := mul_pos hA (inv_pos.mpr hδ)
    let C : ℝ := B * (1 + q)
    have hC : 0 < C := mul_pos hB (by linarith)
    have hbound : ∀ n : ℕ, ∀ α : MultiIndex d, α.degree = n → ∀ x ∈ K,
        |_root_.partialDerivVec ℝ α g x| ≤ δ⁻¹ * C ^ n * (n.factorial : ℝ) * M n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro α hα x hx
        rcases eq_or_ne n 0 with rfl | hn0
        · have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hα
          subst hα0
          simp only [partialDerivVec_zero, g, abs_inv, pow_zero, mul_one, Nat.factorial_zero,
            Nat.cast_one, hM.zero_eq]
          exact inv_anti₀ hδ (hδ_le x hx)
        · have hgf_ev : (g * f) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
            eventually_of_mem (hU.mem_nhds (hKU hx)) fun y hy ↦ inv_mul_cancel₀ (hne y hy)
          have hα_ne : α ≠ 0 := fun h ↦ hn0 (by rw [← hα, h, MultiIndex.degree_zero])
          have h0 : _root_.partialDerivVec ℝ α (g * f) x = 0 := by
            rw [partialDerivVec_congr_of_eventuallyEq hgf_ev α]
            simpa [hα_ne] using partialDerivVec_const (1 : ℝ) α x
          rw [partialDerivVec_mul α
              ((hg_cd.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))
              ((hf.1.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top))] at h0
          have hα_mem : α ∈ MultiIndex.iicFinset α := MultiIndex.mem_iicFinset_iff.mpr le_rfl
          rw [← Finset.add_sum_erase _ _ hα_mem] at h0
          have h0sub : α - α = 0 := funext fun j ↦ Nat.sub_self (α j)
          have hself : (α.choose α : ℝ) * _root_.partialDerivVec ℝ α g x *
              _root_.partialDerivVec ℝ (α - α) f x = f x * _root_.partialDerivVec ℝ α g x := by
            rw [h0sub]; simp [MultiIndex.choose_self, partialDerivVec_zero, mul_comm]
          rw [hself] at h0
          have hsolve : |_root_.partialDerivVec ℝ α g x| ≤
              δ⁻¹ * ∑ β ∈ (MultiIndex.iicFinset α).erase α,
                (α.choose β : ℝ) * |_root_.partialDerivVec ℝ β g x| *
                  |_root_.partialDerivVec ℝ (α - β) f x| := by
            have heq : _root_.partialDerivVec ℝ α g x = -(f x)⁻¹ *
                ∑ β ∈ (MultiIndex.iicFinset α).erase α,
                  (α.choose β : ℝ) * _root_.partialDerivVec ℝ β g x *
                    _root_.partialDerivVec ℝ (α - β) f x := by
              have hfx := hne x (hKU hx)
              have : f x * _root_.partialDerivVec ℝ α g x =
                  -∑ β ∈ (MultiIndex.iicFinset α).erase α,
                    (α.choose β : ℝ) * _root_.partialDerivVec ℝ β g x *
                      _root_.partialDerivVec ℝ (α - β) f x := by linarith
              calc _root_.partialDerivVec ℝ α g x
                  = (f x)⁻¹ * (f x * _root_.partialDerivVec ℝ α g x) := by field_simp [hfx]
                _ = _ := by rw [this]; ring
            rw [heq, abs_mul, abs_neg, abs_inv]
            refine (mul_le_mul (inv_anti₀ hδ (hδ_le x hx)) (Finset.abs_sum_le_sum_abs _ _)
              (abs_nonneg _) (inv_pos.mpr hδ).le).trans_eq ?_
            congr 1
            exact Finset.sum_congr rfl fun β _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hfiber :
              ∑ β ∈ (MultiIndex.iicFinset α).erase α,
                (α.choose β : ℝ) * |_root_.partialDerivVec ℝ β g x| *
                  |_root_.partialDerivVec ℝ (α - β) f x| ≤
              ∑ j ∈ Finset.range n,
                (δ⁻¹ * A * C ^ j * B ^ (n - j) * (n.factorial : ℝ) * M n) := by
            have hpart : (MultiIndex.iicFinset α).erase α =
                (Finset.range n).biUnion fun j ↦
                  (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j) := by
              ext β
              simp only [Finset.mem_erase, MultiIndex.mem_iicFinset_iff, Finset.mem_biUnion,
                Finset.mem_range, Finset.mem_filter]
              constructor
              · rintro ⟨hneβ, hle⟩
                refine ⟨β.degree, ?_, hle, rfl⟩
                have hle_deg : β.degree ≤ n := hα ▸ Finset.sum_le_sum fun i _ ↦ hle i
                by_contra hge
                apply hneβ; ext i
                by_contra hne_i
                have hlt_i : β i < α i := lt_of_le_of_ne (hle i) hne_i
                have : β.degree < α.degree :=
                  Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hlt_i⟩
                omega
              · rintro ⟨j, hj, hle, hdegβ⟩
                exact ⟨fun heq ↦ by subst heq; omega, hle⟩
            rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr
              fun β h1 h2 ↦
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j < n := Finset.mem_range.mp hj
            calc ∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j),
                    (α.choose β : ℝ) * |_root_.partialDerivVec ℝ β g x| *
                      |_root_.partialDerivVec ℝ (α - β) f x|
                ≤ ∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j),
                    (α.choose β : ℝ) * (δ⁻¹ * C ^ j * (j.factorial : ℝ) * M j) *
                      (A * B ^ (n - j) * ((n - j).factorial : ℝ) * M (n - j)) := by
                  refine Finset.sum_le_sum fun β hβ ↦ ?_
                  obtain ⟨hβmem, hβdeg⟩ := Finset.mem_filter.mp hβ
                  have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβmem
                  have hsubdeg : (α - β).degree = n - j := by
                    rw [MultiIndex.degree_sub hβle, hα, hβdeg]
                  have hgβ := ih j hjn β hβdeg x hx
                  have hfβ : |_root_.partialDerivVec ℝ (α - β) f x| ≤
                      A * B ^ (n - j) * ((n - j).factorial : ℝ) * M (n - j) := by
                    simpa [hsubdeg] using hbd (α - β) x hx
                  have hnn : 0 ≤ (α.choose β : ℝ) * (δ⁻¹ * C ^ j * (j.factorial : ℝ) * M j) := by
                    have := (hM.pos j).le; positivity
                  gcongr
              _ = (∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j),
                      (α.choose β : ℝ)) *
                    (δ⁻¹ * A * C ^ j * B ^ (n - j) *
                      ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) * (M j * M (n - j))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ by ring
              _ ≤ (n.choose j : ℝ) * (δ⁻¹ * A * C ^ j * B ^ (n - j) *
                    ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) * M n) := by
                  have hsum_eq : ∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j),
                      (α.choose β : ℝ) = (n.choose j : ℝ) := by
                    rw [← hα]; exact_mod_cast sum_multiIndex_choose_of_degree_eq α j
                  rw [hsum_eq]
                  have hMmul : M j * M (n - j) ≤ M n := by
                    have := hM.mul_le_add j (n - j); rwa [Nat.add_sub_of_le hjn.le] at this
                  gcongr
              _ = δ⁻¹ * A * C ^ j * B ^ (n - j) * (n.factorial : ℝ) * M n := by
                  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
                      (n.factorial : ℝ) := by
                    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn.le
                  calc (n.choose j : ℝ) * (δ⁻¹ * A * C ^ j * B ^ (n - j) *
                          ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) * M n)
                      = δ⁻¹ * A * C ^ j * B ^ (n - j) *
                          ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) *
                            M n := by ring
                    _ = _ := by rw [hch]
          have hgeom : ∑ j ∈ Finset.range n, q * (B / C) ^ (n - j) ≤ 1 := by
            let r : ℝ := B / C
            have hr_eq : r = (1 + q)⁻¹ := by
              dsimp only [r, C]; field_simp [hB.ne', (by linarith : 1 + q ≠ 0)]
            have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
            have hr1 : r < 1 := by rw [hr_eq]; exact inv_lt_one_of_one_lt₀ (by linarith)
            have hsum_r : ∑ j ∈ Finset.range n, r ^ (n - j) = r * ∑ k ∈ Finset.range n, r ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
              · intro k hk; simp only [Finset.mem_range] at hk
                exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j hj; simp only [Finset.mem_range] at hj
                rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']
            rw [← Finset.mul_sum, hsum_r, geom_sum_eq hr1.ne]
            have h1mr : 1 - r = q * (1 + q)⁻¹ := by
              rw [hr_eq]; field_simp [(by linarith : 1 + q ≠ 0)]; ring
            have hnum : 1 - r ^ n ≤ 1 := by linarith [pow_nonneg hr0 n]
            have hdiv : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
              field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne.symm]; ring
            rw [hdiv]
            calc q * (r * ((1 - r ^ n) / (1 - r)))
                ≤ q * (r * (1 / (1 - r))) := by
                  have : 0 < 1 - r := sub_pos.mpr hr1; gcongr
              _ = 1 := by rw [h1mr, hr_eq]; field_simp [hq.ne', (by linarith : 1 + q ≠ 0)]
          calc |_root_.partialDerivVec ℝ α g x|
              ≤ δ⁻¹ * ∑ j ∈ Finset.range n,
                  (δ⁻¹ * A * C ^ j * B ^ (n - j) * (n.factorial : ℝ) * M n) :=
                hsolve.trans (mul_le_mul_of_nonneg_left hfiber (inv_pos.mpr hδ).le)
            _ = (∑ j ∈ Finset.range n, q * (B / C) ^ (n - j)) *
                  (δ⁻¹ * C ^ n * (n.factorial : ℝ) * M n) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjn : j ≤ n := (Finset.mem_range.mp hj).le
                have hCn : C ^ n = C ^ j * C ^ (n - j) := by
                  rw [← pow_add, Nat.add_sub_of_le hjn]
                dsimp only [q]; rw [hCn, div_pow]; field_simp [hC.ne']
            _ ≤ 1 * (δ⁻¹ * C ^ n * (n.factorial : ℝ) * M n) := by
                have hMk := (hM.pos n).le
                exact mul_le_mul_of_nonneg_right hgeom (by positivity)
            _ = δ⁻¹ * C ^ n * (n.factorial : ℝ) * M n := one_mul _
    exact ⟨δ⁻¹, C, inv_pos.mpr hδ, hC, fun α x hx ↦ hbound α.degree α rfl x hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ hx ↦ hx.elim⟩

end AffineAndInv

/-! ### Hadamard coordinate and radial division -/

section HadamardDivision

/-- Hadamard coordinate quotient `∫_0^1 (∂_i f)(x_1, …, t x_i, …, x_d) dt`. -/
noncomputable def hadamardCoordQuot {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, partialDerivVec ℝ (Pi.single i 1) f (Function.update x i (t * x i))

theorem hadamardCoordQuot_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hadamardCoordQuot i f x =
      ∫ t in (0 : ℝ)..1, partialDerivVec ℝ (Pi.single i 1) f (Function.update x i (t * x i)) :=
  rfl

/-- Hadamard radial quotient `∫_0^1 (∂_i f)(t • x) dt`. -/
noncomputable def hadamardRadialQuot {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, partialDerivVec ℝ (Pi.single i 1) f (t • x)

theorem hadamardRadialQuot_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hadamardRadialQuot i f x = ∫ t in (0 : ℝ)..1, partialDerivVec ℝ (Pi.single i 1) f (t • x) :=
  rfl

private lemma continuousOn_partialDerivVec_single {d : ℕ} {r : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (i : Fin d) :
    ContinuousOn (partialDerivVec ℝ (Pi.single i 1) f) (ball 0 r) := by
  let ei : MultiIndex d := Pi.single i 1
  intro y hy
  have hfAt : ContDiffAt ℝ (ei.degree : ℕ) f y := by
    simpa [ei, MultiIndex.degree_single] using hf.contDiffAt (isOpen_ball.mem_nhds hy)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin ei.degree ↦ Fin d → ℝ) ℝ
    (fun k ↦ Pi.single (ei.coordFun k) 1)).contDiff.contDiffAt.comp y
    (hfAt.iteratedFDeriv_right (m := 0) (by norm_cast; omega))).continuousAt.continuousWithinAt

/-- Hadamard coordinate identity: on `ball 0 r`, for `f ∈ C¹(ball 0 r)`,
`x i * hadamardCoordQuot i f x = f x - f (update x i 0)`. -/
theorem mul_hadamardCoordQuot_eq {d : ℕ} {r : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (i : Fin d) {x : Fin d → ℝ} (hx : x ∈ ball 0 r) :
    x i * hadamardCoordQuot i f x = f x - f (Function.update x i 0) := by
  let γ : ℝ → Fin d → ℝ := fun t ↦ Function.update x i (t * x i)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.mp hx)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ball 0 r := by
    intro t ht; rw [mem_ball_zero_iff] at hx ⊢
    refine (pi_norm_lt_iff hr_pos).mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [γ, Function.update_self, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
      have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hxj.trans_lt hx)
    · simp only [γ, Function.update_of_ne hji]
      exact (norm_le_pi_norm x j).trans_lt hx
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (x i * partialDerivVec ℝ (Pi.single i 1) f (γ t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hfAt : ContDiffAt ℝ 1 f (γ t) := hf.contDiffAt (isOpen_ball.mem_nhds (hγ_mem t ht))
    have hγd : HasDerivAt γ (Pi.single i (x i)) t := by
      rw [hasDerivAt_pi]
      intro j; by_cases hji : j = i
      · subst hji; simpa [γ, one_mul] using (hasDerivAt_id t).mul_const (x j)
      · simpa [γ, Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const t (x j)
    have hcomp := (hfAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hγd
    convert hcomp using 1
    have hpd := partialDerivVec_single_add (𝕜 := ℝ) (f := f) (x := γ t) i 0
      (by simpa using hfAt)
    simp only [add_zero] at hpd
    rw [hpd, show partialDerivVec ℝ (0 : MultiIndex d) f = f from funext (partialDerivVec_zero f),
      show Pi.single i (x i) = x i • (Pi.single i 1 : Fin d → ℝ) by
        ext j; by_cases hji : j = i <;> simp [hji],
      map_smul, smul_eq_mul]
  have hcont : ContinuousOn (fun t ↦ x i * partialDerivVec ℝ (Pi.single i 1) f (γ t))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hγc : Continuous γ := continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [γ, Function.update_self]; exact continuous_id.mul continuous_const
      · simp only [γ, Function.update_of_ne hji]; exact continuous_const
    exact continuousOn_const.mul ((continuousOn_partialDerivVec_single hf i).comp hγc.continuousOn
      fun t ht ↦ hγ_mem t ht)
  rw [hadamardCoordQuot_def, ← intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa [γ, Function.update_eq_self] using hftc

/-- Hadamard radial identity: on `ball 0 r`, for `f ∈ C¹(ball 0 r)`,
`∑ i, x i * hadamardRadialQuot i f x = f x - f 0`. -/
theorem sum_mul_hadamardRadialQuot_eq {d : ℕ} {r : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) {x : Fin d → ℝ} (hx : x ∈ ball 0 r) :
    ∑ i : Fin d, x i * hadamardRadialQuot i f x = f x - f 0 := by
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ ball 0 r := by
    intro t ht; rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (f ∘ fun s : ℝ ↦ s • x)
        (∑ i : Fin d, x i * partialDerivVec ℝ (Pi.single i 1) f (t • x)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hfAt : ContDiffAt ℝ 1 f (t • x) := hf.contDiffAt (isOpen_ball.mem_nhds (hγ_mem t ht))
    have hcomp := (hfAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    have hval : (fderiv ℝ f (t • x)) ((1 : ℝ) • x) =
        ∑ i : Fin d, x i * partialDerivVec ℝ (Pi.single i 1) f (t • x) := by
      have hx_sum : (1 : ℝ) • x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd := partialDerivVec_single_add (𝕜 := ℝ) (f := f) (x := t • x) i 0
        (by simpa using hfAt)
      simp only [add_zero] at hpd
      rw [hpd, show partialDerivVec ℝ (0 : MultiIndex d) f = f from funext (partialDerivVec_zero f),
        map_smul, smul_eq_mul]
    rw [← hval]
    exact hcomp
  have hcont_i : ∀ i : Fin d, ContinuousOn
      (fun t : ℝ ↦ x i * partialDerivVec ℝ (Pi.single i 1) f (t • x)) (Set.uIcc 0 1) := by
    intro i; rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((continuousOn_partialDerivVec_single hf i).comp
      (continuous_id.smul continuous_const).continuousOn fun t ht ↦ hγ_mem t ht)
  have hcont_sum : ContinuousOn
      (fun t : ℝ ↦ ∑ i : Fin d, x i * partialDerivVec ℝ (Pi.single i 1) f (t • x))
      (Set.uIcc 0 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_i i
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_sum.intervalIntegrable
  rw [intervalIntegral.integral_finsetSum
    (fun i _ ↦ (hcont_i i).intervalIntegrable)] at hftc
  have h1 : (f ∘ fun s : ℝ ↦ s • x) 1 - (f ∘ fun s : ℝ ↦ s • x) 0 = f x - f 0 := by simp
  rw [← h1, ← hftc]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hadamardRadialQuot_def, intervalIntegral.integral_const_mul]

private noncomputable def diagScaleCLM {d : ℕ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (t : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (if j ∈ S then t else (1 : ℝ)) • ContinuousLinearMap.proj j

private lemma diagScaleCLM_apply {d : ℕ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    diagScaleCLM S t x j = (if j ∈ S then t else 1) * x j := by
  dsimp [diagScaleCLM]
  split_ifs <;> simp

private lemma partialDerivVec_diagScale_integral {d : ℕ} {r : ℝ}
    {g : (Fin d → ℝ) → ℝ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (hg : ContDiffOn ℝ ∞ g (ball 0 r)) (α : MultiIndex d) {x : Fin d → ℝ}
    (hx : x ∈ ball (0 : Fin d → ℝ) r) :
    partialDerivVec ℝ α (fun y ↦ ∫ t in (0 : ℝ)..1, g (diagScaleCLM S t y)) x =
      ∫ t : I, (∏ k : Fin α.degree, if α.coordFun k ∈ S then (t : ℝ) else 1) *
        partialDerivVec ℝ α g (diagScaleCLM S t.1 x) := by
  let ψ : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun p j ↦ (if j ∈ S then p.2 else 1) * p.1 j
  have hψ_eq : ∀ (y : Fin d → ℝ) (t : ℝ), diagScaleCLM S t y = ψ (y, t) := fun y t ↦
    funext fun j ↦ diagScaleCLM_apply S t y j
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_pi.mpr fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [ψ, hj, ↓reduceIte]
        exact contDiff_snd.mul ((contDiff_apply ℝ _ j).comp contDiff_fst)
      · simp only [ψ, hj, ↓reduceIte, one_mul]
        exact (contDiff_apply ℝ _ j).comp contDiff_fst).of_le le_top
  let W : Set ((Fin d → ℝ) × ℝ) := ψ ⁻¹' ball 0 r
  have hW_open : IsOpen W := isOpen_ball.preimage hψ_cd.continuous
  have hmem_W : ∀ y ∈ ball (0 : Fin d → ℝ) r, ∀ t : I, (y, (t : ℝ)) ∈ W := by
    intro y hy t
    change ψ (y, t.1) ∈ ball 0 r
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg y) (mem_ball_zero_iff.mp hy)
    rw [mem_ball_zero_iff] at hy ⊢
    refine (pi_norm_lt_iff hr_pos).mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp only [ψ, hj, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
      have hyj : |y j| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j
      exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (hyj.trans_lt hy)
    · simp only [ψ, hj, ↓reduceIte, one_mul]
      exact (norm_le_pi_norm y j).trans_lt hy
  have hG_eq : (fun y ↦ ∫ t in (0 : ℝ)..1, g (diagScaleCLM S t y)) =
      fun y ↦ ∫ t : I, (1 : ℝ) • g (ψ (y, t.1)) := by
    funext y
    simp only [one_smul, hψ_eq]
    exact TauCeti.intervalIntegral_eq_integral_unitInterval _
  have hF_cd : ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ g (ψ p)) W :=
    hg.comp hψ_cd.contDiffOn (mapsTo_preimage _ _)
  have hgen : ∀ (n : ℕ) (β : MultiIndex d), β.degree = n →
      ∀ (F : (Fin d → ℝ) × ℝ → ℝ), ContDiffOn ℝ ∞ F W →
      ∀ y ∈ ball (0 : Fin d → ℝ) r,
        partialDerivVec ℝ β (fun z ↦ ∫ t : I, (1 : ℝ) • F (z, t.1)) y =
          ∫ t : I, (1 : ℝ) • partialDerivVec ℝ β (fun z ↦ F (z, t.1)) y := by
    intro n
    induction n with
    | zero =>
      intro β hβ F _ y _
      have hβ0 : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ
      subst hβ0; simp [partialDerivVec_zero]
    | succ m ih =>
      intro β hβ F hF y hy
      have hβ_ne : β ≠ 0 := fun h ↦ by subst h; simp at hβ
      have ⟨i, hi⟩ : ∃ i : Fin d, 0 < β i := by
        by_contra! h; exact hβ_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
      let β' : MultiIndex d := β - Pi.single i 1
      have hβ_eq : β = Pi.single i 1 + β' := by
        ext j; by_cases hji : j = i
        · subst hji; simp [β']; omega
        · simp [β', hji]
      have hβ'_deg : β'.degree = m := by
        have h := congr_arg MultiIndex.degree hβ_eq
        rw [MultiIndex.degree_add, MultiIndex.degree_single, hβ] at h; omega
      have hcd_int : ContDiffOn ℝ ∞ (fun z ↦ ∫ t : I, (1 : ℝ) • F (z, t.1)) (ball 0 r) :=
        TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
          continuous_subtype_val hW_open hF hmem_W
      rw [hβ_eq, partialDerivVec_single_add i β'
        ((hcd_int.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_cast; exact le_top))]
      have hev : partialDerivVec ℝ β' (fun z ↦ ∫ t : I, (1 : ℝ) • F (z, t.1)) =ᶠ[𝓝 y]
          fun z ↦ ∫ t : I, (1 : ℝ) • partialDerivVec ℝ β' (fun w ↦ F (w, t.1)) z :=
        eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ ih β' hβ'_deg F hF z hz
      rw [hev.fderiv_eq]
      have hFβ'_cd : ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
          partialDerivVec ℝ β' (fun z ↦ F (z, p.2)) p.1) W := by
        have hiter : ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
            iteratedFDeriv ℝ β'.degree F p) W := fun p hp ↦
          ((hF.contDiffAt (hW_open.mem_nhds hp)).iteratedFDeriv_right (m := (⊤ : ℕ∞))
            (by norm_cast)).contDiffWithinAt
        have hclm : ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
            iteratedFDeriv ℝ β'.degree F p
              (fun k ↦ (Pi.single (β'.coordFun k) (1 : ℝ), (0 : ℝ)))) W :=
          ((ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin β'.degree ↦ (Fin d → ℝ) × ℝ) ℝ
            (fun k ↦ (Pi.single (β'.coordFun k) 1, 0))).contDiff.of_le
            le_top).comp_contDiffOn hiter
        refine hclm.congr fun p hp ↦ ?_
        let ι : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × ℝ := ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ
        have hcomp_eq : (fun z ↦ F (z, p.2)) = (fun q ↦ F (q + (0, p.2))) ∘ ι := by
          funext z; simp [ι]
        have hFp : ContDiffAt ℝ β'.degree (fun q : (Fin d → ℝ) × ℝ ↦ F (q + (0, p.2)))
            (ι p.1) := by
          have hp_eq : ι p.1 + ((0 : Fin d → ℝ), p.2) = p := by ext <;> simp [ι]
          have hadd : ContDiffAt ℝ β'.degree
              (fun q : (Fin d → ℝ) × ℝ ↦ q + ((0 : Fin d → ℝ), p.2)) (ι p.1) :=
            contDiffAt_id.add contDiffAt_const
          exact ((hF.contDiffAt (hW_open.mem_nhds (hp_eq.symm ▸ hp))).of_le
            (by norm_cast; exact le_top)).comp (ι p.1) hadd
        rw [partialDerivVec_def, hcomp_eq, iteratedFDeriv_comp_clm_of_contDiffAt ι hFp,
          iteratedFDeriv_comp_add_right]
        have hp_eq : ι p.1 + ((0 : Fin d → ℝ), p.2) = p := by ext <;> simp [ι]
        rw [hp_eq]
        simp [ι, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
        (integrable_const (μ := (volume : Measure I)) (1 : ℝ))
        continuous_subtype_val hW_open (hFβ'_cd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞))
        (hmem_W y hy)
      rw [hfd.fderiv]
      have heval := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)))
        (TauCeti.integrable_smul_of_continuousOn
          (integrable_const (μ := (volume : Measure I)) (1 : ℝ))
          continuous_subtype_val (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
            (by simpa using hFβ'_cd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞))
            hW_open).continuousOn
          (hmem_W y hy))
      refine heval.symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      have hFt_cd : ContDiffAt ℝ (β'.degree + 1 : ℕ) (fun z ↦ F (z, t.1)) y :=
        ((hF.contDiffAt (hW_open.mem_nhds (hmem_W y hy t))).of_le
          (by norm_cast; exact le_top)).comp y (contDiffAt_id.prodMk contDiffAt_const)
      dsimp only
      change ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)))
        ((1 : ℝ) • fderiv ℝ (fun x_2 ↦ partialDerivVec ℝ β' (fun z ↦ F (z, t.1)) x_2) y)) =
        (1 : ℝ) • partialDerivVec ℝ (Pi.single i 1 + β') (fun z ↦ F (z, t.1)) y
      rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, one_mul, one_smul,
        ← partialDerivVec_single_add i β' hFt_cd]
  rw [hG_eq, hgen α.degree α rfl (fun p ↦ g (ψ p)) hF_cd x hx]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [one_smul]
  have hgt : (fun y ↦ g (ψ (y, t.1))) = g ∘ diagScaleCLM S t.1 :=
    funext fun y ↦ by rw [← hψ_eq]; rfl
  have hmem_ball : diagScaleCLM S t.1 x ∈ ball 0 r := by
    rw [hψ_eq]; exact hmem_W x hx t
  have hgt_cd : ContDiffAt ℝ α.degree g (diagScaleCLM S t.1 x) :=
    (hg.contDiffAt (isOpen_ball.mem_nhds hmem_ball)).of_le (by norm_cast; exact le_top)
  rw [hgt, partialDerivVec_def, iteratedFDeriv_comp_clm_of_contDiffAt (diagScaleCLM S t.1) hgt_cd,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hdiag : (fun k : Fin α.degree ↦ diagScaleCLM S t.1 (Pi.single (α.coordFun k) 1)) =
      fun k ↦ (if α.coordFun k ∈ S then (t : ℝ) else 1) • Pi.single (α.coordFun k) 1 := by
    funext k; ext j
    rw [diagScaleCLM_apply]
    by_cases hkj : j = α.coordFun k
    · subst hkj; simp [smul_eq_mul]
    · simp [Pi.single_eq_of_ne hkj]
  rw [hdiag, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, partialDerivVec_def]

private lemma isDenjoyCarlemanOn_diagScale_integral {d : ℕ} {M : ℕ → ℝ} {r : ℝ}
    {g : (Fin d → ℝ) → ℝ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (hg : IsDenjoyCarlemanOn M (ball 0 r) g) :
    IsDenjoyCarlemanOn M (ball 0 r) (fun x ↦ ∫ t in (0 : ℝ)..1, g (diagScaleCLM S t x)) := by
  let ψ : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun p j ↦ (if j ∈ S then p.2 else 1) * p.1 j
  have hψ_eq : ∀ (x : Fin d → ℝ) (t : ℝ), diagScaleCLM S t x = ψ (x, t) := fun x t ↦
    funext fun j ↦ diagScaleCLM_apply S t x j
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_pi.mpr fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [ψ, hj, ↓reduceIte]
        exact contDiff_snd.mul ((contDiff_apply ℝ _ j).comp contDiff_fst)
      · simp only [ψ, hj, ↓reduceIte, one_mul]
        exact (contDiff_apply ℝ _ j).comp contDiff_fst).of_le le_top
  let W : Set ((Fin d → ℝ) × ℝ) := ψ ⁻¹' ball 0 r
  have hW_open : IsOpen W := isOpen_ball.preimage hψ_cd.continuous
  have hmem_W : ∀ x ∈ ball (0 : Fin d → ℝ) r, ∀ t : I, (x, (t : ℝ)) ∈ W := by
    intro x hx t
    change ψ (x, t.1) ∈ ball 0 r
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.mp hx)
    rw [mem_ball_zero_iff] at hx ⊢
    refine (pi_norm_lt_iff hr_pos).mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp only [ψ, hj, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
      have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (hxj.trans_lt hx)
    · simp only [ψ, hj, ↓reduceIte, one_mul]
      exact (norm_le_pi_norm x j).trans_lt hx
  have hG_eq : (fun x ↦ ∫ t in (0 : ℝ)..1, g (diagScaleCLM S t x)) =
      fun x ↦ ∫ t : I, (1 : ℝ) • g (ψ (x, t.1)) := by
    funext x
    simp only [one_smul, hψ_eq]
    exact TauCeti.intervalIntegral_eq_integral_unitInterval _
  have hG_cd : ContDiffOn ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, g (diagScaleCLM S t x)) (ball 0 r) := by
    rw [hG_eq]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
      continuous_subtype_val hW_open (hg.1.comp hψ_cd.contDiffOn (mapsTo_preimage _ _)) hmem_W
  refine ⟨hG_cd, fun K hKU hKc ↦ ?_⟩
  let K' : Set (Fin d → ℝ) := (fun p : (Fin d → ℝ) × I ↦ ψ (p.1, p.2.1)) '' (K ×ˢ Set.univ)
  have hK'_sub : K' ⊆ ball 0 r := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩; exact hmem_W x (hKU hx) t
  have hK'_comp : IsCompact K' :=
    (hKc.prod isCompact_univ).image
      (hψ_cd.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨A, B, hA, hB, hbd⟩ := hg.2 K' hK'_sub hK'_comp
  refine ⟨A, B, hA, hB, fun α x hx ↦ ?_⟩
  rw [partialDerivVec_diagScale_integral S hg.1 α (hKU hx)]
  have hnorm_le : ∀ t : I,
      ‖(∏ k : Fin α.degree, if α.coordFun k ∈ S then (t : ℝ) else 1) *
        partialDerivVec ℝ α g (diagScaleCLM S t.1 x)‖ ≤
        A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hprod_le : ∏ k : Fin α.degree, |if α.coordFun k ∈ S then (t : ℝ) else 1| ≤ 1 := by
      calc ∏ k : Fin α.degree, |if α.coordFun k ∈ S then (t : ℝ) else 1|
          ≤ ∏ _k : Fin α.degree, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
              split_ifs
              · rw [abs_of_nonneg t.2.1]; exact t.2.2
              · simp
        _ = 1 := by simp
    exact (mul_le_of_le_one_left (abs_nonneg _) hprod_le).trans
      (by rw [hψ_eq]; exact hbd α (ψ (x, t.1)) ⟨(x, t), ⟨hx, trivial⟩, rfl⟩)
  calc |∫ t : I, (∏ k : Fin α.degree, if α.coordFun k ∈ S then (t : ℝ) else 1) *
          partialDerivVec ℝ α g (diagScaleCLM S t.1 x)|
      = ‖∫ t : I, (∏ k : Fin α.degree, if α.coordFun k ∈ S then (t : ℝ) else 1) *
          partialDerivVec ℝ α g (diagScaleCLM S t.1 x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree) *
          volume.real (Set.univ : Set I) :=
        norm_integral_le_of_norm_le_const (ae_of_all _ hnorm_le)
    _ = A * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by
        simp [Measure.real]

/-- Exact derivative formula at the origin for the Hadamard radial quotient: if `f` is smooth on an
open neighborhood `U` of `0`, then
`∂^α (hadamardRadialQuot i f) 0 = (|α| + 1)⁻¹ * ∂^{α + e_i} f 0`. -/
theorem partialDerivVec_hadamardRadialQuot_zero {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (h0U : (0 : Fin d → ℝ) ∈ U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin d) (α : MultiIndex d) :
    partialDerivVec ℝ α (hadamardRadialQuot i f) 0 =
      ((α.degree : ℝ) + 1)⁻¹ * partialDerivVec ℝ (α + Pi.single i 1) f 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hf_ball : ContDiffOn ℝ ∞ f (ball 0 r) := hf.mono hball
  let e : MultiIndex d := Pi.single i 1
  have hg_ball : ContDiffOn ℝ ∞ (partialDerivVec ℝ e f) (ball 0 r) := fun x hx ↦
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (MultiIndex.degree e) ↦ Fin d → ℝ) ℝ
      (fun k ↦ Pi.single (MultiIndex.coordFun e k) 1)).contDiff.of_le le_top).contDiffAt.comp x
      ((hf_ball.contDiffAt (isOpen_ball.mem_nhds hx)).iteratedFDeriv_right (m := (⊤ : ℕ∞))
        (by norm_cast))).contDiffWithinAt
  have heq : hadamardRadialQuot i f =
      fun x ↦ ∫ t in (0 : ℝ)..1,
        partialDerivVec ℝ (Pi.single i 1) f (diagScaleCLM Set.univ t x) := by
    funext x; rw [hadamardRadialQuot_def]
    have harg : ∀ t : ℝ, t • x = diagScaleCLM Set.univ t x := fun t ↦ by
      ext j; rw [diagScaleCLM_apply]; simp
    simp only [harg]
  rw [heq, partialDerivVec_diagScale_integral Set.univ hg_ball α (mem_ball_self hr)]
  have hint_eq : (∫ t : I,
      (∏ k : Fin α.degree, if α.coordFun k ∈ (Set.univ : Set (Fin d)) then (t : ℝ) else 1) *
        partialDerivVec ℝ α (partialDerivVec ℝ (Pi.single i 1) f)
          (diagScaleCLM Set.univ t.1 0)) =
      (∫ t in (0 : ℝ)..1, t ^ α.degree) *
        partialDerivVec ℝ α (partialDerivVec ℝ (Pi.single i 1) f) 0 := by
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have h0 : diagScaleCLM (Set.univ : Set (Fin d)) t.1 0 = 0 := map_zero _
    simp [h0]
  have hint_pow : ∫ t in (0 : ℝ)..1, t ^ α.degree = ((α.degree : ℝ) + 1)⁻¹ := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ (α.degree + 1) / ((α.degree : ℝ) + 1)) (t ^ α.degree) t := by
      intro t _
      have hd := (hasDerivAt_pow (α.degree + 1) t).div_const ((α.degree : ℝ) + 1)
      have hval : ((α.degree + 1 : ℕ) : ℝ) * t ^ (α.degree + 1 - 1) / ((α.degree : ℝ) + 1) =
          t ^ α.degree := by
        have hpos : ((α.degree : ℝ) + 1) ≠ 0 := by positivity
        push_cast; simp [hpos]
      exact hval ▸ hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_pow α.degree).continuousOn.intervalIntegrable]
    simp [div_eq_mul_inv]
  rw [hint_eq, hint_pow, ← partialDerivVec_add_index α (Pi.single i 1)
    ((hf.contDiffAt (hU.mem_nhds h0U)).of_le (by norm_cast; exact le_top))]

/-- Hadamard coordinate division preserves `C^M` on open balls centered at `0` under
`IsDiffStable M`. -/
theorem isDenjoyCarlemanOn_hadamardCoordQuot {d : ℕ} {M : ℕ → ℝ} {r : ℝ}
    (hM : IsWeightSeq M) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ}
    (hf : IsDenjoyCarlemanOn M (ball 0 r) f) (i : Fin d) :
    IsDenjoyCarlemanOn M (ball 0 r) (hadamardCoordQuot i f) := by
  classical
  have heq : hadamardCoordQuot i f =
      fun x ↦ ∫ t in (0 : ℝ)..1, partialDerivVec ℝ (Pi.single i 1) f (diagScaleCLM {i} t x) := by
    funext x; rw [hadamardCoordQuot_def]
    congr 1; funext t; congr 1; ext j
    rw [diagScaleCLM_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [heq]
  exact isDenjoyCarlemanOn_diagScale_integral {i}
    (hf.partialDerivVec hM hD isOpen_ball (Pi.single i 1))

/-- Hadamard radial division preserves `C^M` on open balls centered at `0` under
`IsDiffStable M`. -/
theorem isDenjoyCarlemanOn_hadamardRadialQuot {d : ℕ} {M : ℕ → ℝ} {r : ℝ}
    (hM : IsWeightSeq M) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ}
    (hf : IsDenjoyCarlemanOn M (ball 0 r) f) (i : Fin d) :
    IsDenjoyCarlemanOn M (ball 0 r) (hadamardRadialQuot i f) := by
  classical
  have heq : hadamardRadialQuot i f =
      fun x ↦ ∫ t in (0 : ℝ)..1,
        partialDerivVec ℝ (Pi.single i 1) f (diagScaleCLM Set.univ t x) := by
    funext x; rw [hadamardRadialQuot_def]
    have harg : ∀ t : ℝ, t • x = diagScaleCLM Set.univ t x := fun t ↦ by
      ext j; rw [diagScaleCLM_apply]; simp
    simp only [harg]
  rw [heq]
  exact isDenjoyCarlemanOn_diagScale_integral Set.univ
    (hf.partialDerivVec hM hD isOpen_ball (Pi.single i 1))

/-- Local Hadamard coordinate division at `0`: if `f ∈ C^M_0` and `IsDiffStable M`, then
`hadamardCoordQuot i f ∈ C^M_0`. -/
theorem isDenjoyCarlemanAt_hadamardCoordQuot {d : ℕ} {M : ℕ → ℝ}
    (hM : IsWeightSeq M) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ}
    (hf : IsDenjoyCarlemanAt M 0 f) (i : Fin d) :
    IsDenjoyCarlemanAt M 0 (hadamardCoordQuot i f) := by
  rcases hf with ⟨U, hU_nhds, _, hU_dc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact ⟨ball 0 r, ball_mem_nhds 0 hr, isOpen_ball,
    isDenjoyCarlemanOn_hadamardCoordQuot hM hD (hU_dc.mono hball) i⟩

/-- Local Hadamard radial division at `0`: if `f ∈ C^M_0` and `IsDiffStable M`, then
`hadamardRadialQuot i f ∈ C^M_0`. -/
theorem isDenjoyCarlemanAt_hadamardRadialQuot {d : ℕ} {M : ℕ → ℝ}
    (hM : IsWeightSeq M) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ}
    (hf : IsDenjoyCarlemanAt M 0 f) (i : Fin d) :
    IsDenjoyCarlemanAt M 0 (hadamardRadialQuot i f) := by
  rcases hf with ⟨U, hU_nhds, _, hU_dc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact ⟨ball 0 r, ball_mem_nhds 0 hr, isOpen_ball,
    isDenjoyCarlemanOn_hadamardRadialQuot hM hD (hU_dc.mono hball) i⟩

end HadamardDivision

end

end Ultradifferentiable
