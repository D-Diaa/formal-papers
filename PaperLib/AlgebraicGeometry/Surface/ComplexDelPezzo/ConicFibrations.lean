module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.StandardConicBundle
public import PaperLib.Analysis.Complex.HolomorphicForm

import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Conic Bundle Fibrations and Reducible Fibers on Complex Del Pezzo Surfaces

Building on the standard conic bundle morphism `AlgebraicGeometry.stdConicBundleMap` from
`PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.StandardConicBundle`,
this module identifies all
$r - 1$ reducible fibers of $\phi_{H - E_0}$ ($3 \le r \le 8$) as exact unions of pairs of
geometric $(-1)$-curves and transports the fibration via Weyl-group biholomorphisms to every conic
class $C \in \mathcal{C}(r)$, constructing the holomorphic surjective morphism
`AlgebraicGeometry.delPezzoConicMap` ($X_r \to \mathbb{P}^1(\mathbb{C})$), its $r - 2$ distinct
finite critical values `AlgebraicGeometry.delPezzoConicPunctures`, its $r - 1$ distinct reducible
fiber pairs `AlgebraicGeometry.delPezzoConicFibers`, and its holomorphic restriction
`AlgebraicGeometry.delPezzoConicMapOnComplement`
($Y_r \to \mathbb{C} \setminus \Sigma_C$).

## Main declarations

* `AlgebraicGeometry.preimage_stdConicBundleMap_coe`,
  `AlgebraicGeometry.preimage_stdConicBundleMap_infty`:
  exact reducible fiber decompositions of the standard conic bundle $\phi_{H - E_0}$.
* `AlgebraicGeometry.delPezzoConicWeylWord`, `AlgebraicGeometry.delPezzoConicWeylWord_eval`,
  `AlgebraicGeometry.delPezzoConicMap`, `AlgebraicGeometry.delPezzoConicPunctures`,
  `AlgebraicGeometry.delPezzoConicFibers`:
  Weyl-transported conic bundle fibrations $\phi_C : X_r \to \mathbb{P}^1(\mathbb{C})$ for every
  $C \in \mathcal{C}(r)$ ($3 \le r \le 8$).
* `AlgebraicGeometry.contMDiff_delPezzoConicMap`, `AlgebraicGeometry.surjective_delPezzoConicMap`,
  `AlgebraicGeometry.injective_delPezzoConicPunctures`,
  `AlgebraicGeometry.delPezzoConicFibers_mem_minusOne`,
  `AlgebraicGeometry.delPezzoConicFibers_sum_eq`,
  `AlgebraicGeometry.delPezzoConicFibers_injective`,
  `AlgebraicGeometry.preimage_delPezzoConicMap_coe`,
  `AlgebraicGeometry.preimage_delPezzoConicMap_infty`:
  holomorphicity, surjectivity, distinctness of punctures and reducible fibers, and exact preimage
  decompositions of $\phi_C$.
* `AlgebraicGeometry.delPezzoConicMap_ne_infty_of_mem_complement`,
  `AlgebraicGeometry.delPezzoConicMapOnComplement`,
  `AlgebraicGeometry.coe_delPezzoConicMapOnComplement`,
  `AlgebraicGeometry.contMDiff_delPezzoConicMapOnComplement`:
  holomorphic restriction $\phi_C|_{Y_r} : Y_r \to \mathbb{C} \setminus \Sigma_C$.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Reducible Fiber Decompositions of the Standard Conic Bundle -/

section StandardConicFibers

private lemma isDelPezzoMinusOne_hyperplane_sub_zero_sub {r : ℕ} (hr3 : 3 ≤ r) {j : Fin r}
    (hj0 : j.1 ≠ 0) :
    IsDelPezzoMinusOne r
      (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ - delPezzoExceptional r j) :=
  isDelPezzoMinusOne_of_mem_standardConicDecomp hj0 (by simp [standardConicDecomp_def])

private lemma delPezzoForm_exceptional_hyperplane_sub_two {r : ℕ} {i a b : Fin r} (hab : a ≠ b) :
    delPezzoForm r (delPezzoExceptional r i)
        (delPezzoHyperplane r - delPezzoExceptional r a - delPezzoExceptional r b) =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  simp only [map_sub, delPezzoForm_exceptional_hyperplane, delPezzoForm_exceptional_exceptional]
  by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib, hab, hab.symm]

private lemma projOrthogonal_joiningLine_zero_node_iff {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) (q : ℙ²) :
    projOrthogonal q
        (projJoiningLine (pts ⟨0, by omega⟩) (pts ⟨k.1 + 1, by omega⟩)
          (pts.injective.ne (by simp [Fin.ext_iff]))) ↔
      (stdConicFrame hr3 hgp).symm q.rep 2 =
        stdConicPunctures hr3 hgp k * (stdConicFrame hr3 hgp).symm q.rep 1 := by
  let g := stdConicFrame hr3 hgp
  let σ := stdConicPunctures hr3 hgp k
  let b := stdConicNodeScale hr3 hgp k
  have hb : b ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k
  let L₀ : ℙ² := Projectivization.mk ℂ ![0, -σ, 1] (by simp)
  let L : ℙ² := Projectivization.map (projContragredient g).toLinearMap
    (projContragredient g).injective L₀
  have hL_eq : L = projJoiningLine (pts ⟨0, by omega⟩) (pts ⟨k.1 + 1, by omega⟩)
      (pts.injective.ne (by simp [Fin.ext_iff])) := by
    refine eq_projJoiningLine_of_projOrthogonal _ ?_ ?_
    · have hp0 : pts ⟨0, by omega⟩ =
          Projectivization.map g.toLinearMap g.injective
            (Projectivization.mk ℂ ![1, 0, 0] (by simp)) := by
        rw [Projectivization.map_mk]
        exact ((isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp)).symm
      rw [hp0, show L = Projectivization.map (projContragredient g).toLinearMap
          (projContragredient g).injective L₀ from rfl,
        projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
      simp [projDot_def]
    · let w := g.symm (pts ⟨k.1 + 1, by omega⟩).rep
      have hw : w ≠ 0 := g.symm.map_ne_zero_iff.mpr (pts ⟨k.1 + 1, by omega⟩).rep_ne_zero
      have hp : pts ⟨k.1 + 1, by omega⟩ =
          Projectivization.map g.toLinearMap g.injective (Projectivization.mk ℂ w hw) := by
        rw [Projectivization.map_mk]; simp [w]
      rw [hp, show L = Projectivization.map (projContragredient g).toLinearMap
          (projContragredient g).injective L₀ from rfl,
        projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
      change w 0 * 0 + w 1 * (-σ) + w 2 * 1 = 0
      have hσ : w 1 * σ = w 2 := by
        rw [show σ = w 2 / w 1 by rw [show σ = stdConicPunctures hr3 hgp k from rfl,
          stdConicPunctures_def, stdConicNodeScale_def]]
        exact mul_div_cancel₀ _ (by
          change (stdConicFrame hr3 hgp).symm (pts ⟨k.1 + 1, by omega⟩).rep 1 ≠ 0
          rw [← stdConicNodeScale_def hr3 hgp k]; exact hb)
      linear_combination -hσ
  let v := g.symm q.rep
  have hv : v ≠ 0 := g.symm.map_ne_zero_iff.mpr q.rep_ne_zero
  have hq : q = Projectivization.map g.toLinearMap g.injective (Projectivization.mk ℂ v hv) := by
    rw [Projectivization.map_mk]; simp [v]
  conv_lhs =>
    rw [← hL_eq, hq, show L = Projectivization.map (projContragredient g).toLinearMap
      (projContragredient g).injective L₀ from rfl,
      projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
  change v 0 * 0 + v 1 * (-σ) + v 2 * 1 = 0 ↔ v 2 = σ * v 1
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma projOrthogonal_joiningLine_zero_infty_iff {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (q : ℙ²) :
    projOrthogonal q
        (projJoiningLine (pts ⟨0, by omega⟩) (pts ⟨r - 1, by omega⟩)
          (pts.injective.ne (by simp [Fin.ext_iff]; omega))) ↔
      (stdConicFrame hr3 hgp).symm q.rep 1 = 0 := by
  let g := stdConicFrame hr3 hgp
  let L₀ : ℙ² := Projectivization.mk ℂ ![0, 1, 0] (by simp)
  let L : ℙ² := Projectivization.map (projContragredient g).toLinearMap
    (projContragredient g).injective L₀
  have hL_eq : L = projJoiningLine (pts ⟨0, by omega⟩) (pts ⟨r - 1, by omega⟩)
      (pts.injective.ne (by simp [Fin.ext_iff]; omega)) := by
    refine eq_projJoiningLine_of_projOrthogonal _ ?_ ?_
    · have hp0 : pts ⟨0, by omega⟩ =
          Projectivization.map g.toLinearMap g.injective
            (Projectivization.mk ℂ ![1, 0, 0] (by simp)) := by
        rw [Projectivization.map_mk]
        exact ((isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp)).symm
      rw [hp0, show L = Projectivization.map (projContragredient g).toLinearMap
          (projContragredient g).injective L₀ from rfl,
        projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
      simp [projDot_def]
    · have hp : pts ⟨r - 1, by omega⟩ =
          Projectivization.map g.toLinearMap g.injective
            (Projectivization.mk ℂ ![0, 0, 1] (by simp)) := by
        rw [Projectivization.map_mk]
        have he2 : g.toLinearMap ![0, 0, 1] = (pts ⟨r - 1, by omega⟩).rep :=
          stdConicFrame_e2 hr3 hgp
        simp [he2]
      rw [hp, show L = Projectivization.map (projContragredient g).toLinearMap
          (projContragredient g).injective L₀ from rfl,
        projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
      simp [projDot_def]
  let v := g.symm q.rep
  have hv : v ≠ 0 := g.symm.map_ne_zero_iff.mpr q.rep_ne_zero
  have hq : q = Projectivization.map g.toLinearMap g.injective (Projectivization.mk ℂ v hv) := by
    rw [Projectivization.map_mk]; simp [v]
  conv_lhs =>
    rw [← hL_eq, hq, show L = Projectivization.map (projContragredient g).toLinearMap
      (projContragredient g).injective L₀ from rfl,
      projOrthogonal_map_projContragredient_iff, projOrthogonal_mk_iff]
  simp [projDot_def, v, g]

/-- Each finite critical fiber $\phi_{H - E_0}^{-1}(\{\sigma_k\})$ ($0 \le k < r - 2$,
$3 \le r \le 8$) is the union of the two $(-1)$-curves $E_{k+1}$ and $L(H - E_0 - E_{k+1})$. -/
theorem preimage_stdConicBundleMap_coe {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) :
    stdConicBundleMap hr3 hgp ⁻¹' {(stdConicPunctures hr3 hgp k : OnePoint ℂ)} =
      delPezzoLine hr8 hgp (delPezzoExceptional r ⟨k.1 + 1, by omega⟩) ∪
        delPezzoLine hr8 hgp
          (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
            delPezzoExceptional r ⟨k.1 + 1, by omega⟩) := by
  let g := stdConicFrame hr3 hgp
  let hg := isCenteredFrameAt_stdConicFrame hr3 hgp
  let j : Fin r := ⟨k.1 + 1, by omega⟩
  let ℓ := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ - delPezzoExceptional r j
  have h0j : (⟨0, by omega⟩ : Fin r) ≠ j := by simp [j, Fin.ext_iff]
  have hℓ : IsDelPezzoMinusOne r ℓ := isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (by simp [j])
  have hx₀_mem :
      exceptionalCurveMap pts ⟨0, by omega⟩ g hg (stdConicPunctures hr3 hgp k : OnePoint ℂ) ∈
        delPezzoLine hr8 hgp ℓ := by
    rw [← (isClosed_delPezzoLine hr8 hgp ℓ).closure_eq, mem_closure_iff_nhds]
    intro U hU
    let φ := framedBlowupChartMap pts ⟨0, by omega⟩ g hg false
    have hφ_cont := (contMDiff_framedBlowupChartMap pts ⟨0, by omega⟩ g hg false).continuous
    let w₀ : framedChartDomain pts ⟨0, by omega⟩ g false :=
      ⟨![0, stdConicPunctures hr3 hgp k],
        mem_framedChartDomain_of_coord_eq_zero pts ⟨0, by omega⟩ g hg false rfl⟩
    have hpre_open : IsOpen (Subtype.val '' (φ ⁻¹' interior U)) :=
      (framedChartDomain pts ⟨0, by omega⟩ g false).2.isOpenEmbedding_subtypeVal.isOpenMap _
        (isOpen_interior.preimage hφ_cont)
    have h0_mem : (![0, stdConicPunctures hr3 hgp k] : ℂ²) ∈ Subtype.val '' (φ ⁻¹' interior U) :=
      ⟨w₀, mem_interior_iff_mem_nhds.mpr (by simpa [exceptionalCurveMap_coe, φ, w₀] using hU), rfl⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open _ h0_mem
    let t : ℂ := ((ε / 2 : ℝ) : ℂ)
    have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne'
    have hdist :
        dist (![t, stdConicPunctures hr3 hgp k] : ℂ²) ![0, stdConicPunctures hr3 hgp k] < ε := by
      rw [dist_pi_lt_iff hε_pos]; intro m; fin_cases m
      · change dist t 0 < ε
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
        linarith
      · simpa using hε_pos
    obtain ⟨w, hwU, hw_eq⟩ := hball hdist
    have hnot : (φ w).blowdown ∉ Set.range pts := by
      rintro ⟨i, hi⟩
      have hbd := blowdown_framedBlowupChartMap pts ⟨0, by omega⟩ g hg false w
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        simp only [Bool.false_eq_true, ↓reduceIte] at hbd
        rw [hbd, ← (isCenteredFrameAt_def _ _).mp hg, Projectivization.mk_eq_mk_iff] at hi
        obtain ⟨c, hc⟩ := hi
        have hc' : (c : ℂ) • ![1, w.1 0, w.1 0 * w.1 1] = ![1, 0, 0] :=
          g.injective (by rw [map_smul]; exact hc)
        have hc1 : (c : ℂ) * w.1 0 = 0 := by simpa using congrFun hc' 1
        have hw0_eq : w.1 0 = t := by simpa using congrFun hw_eq 0
        exact ht0 (hw0_eq ▸ (mul_eq_zero.mp hc1).resolve_left c.ne_zero)
      · exact (mem_framedChartDomain_iff.mp w.2) ⟨i, hi0, hi.trans hbd⟩
    refine ⟨φ w, interior_subset hwU, ?_⟩
    rw [mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range hr8 hgp h0j hnot,
      projOrthogonal_joiningLine_zero_node_iff hr3 hgp k]
    have hbd := blowdown_framedBlowupChartMap pts ⟨0, by omega⟩ g hg false w
    simp only [Bool.false_eq_true, ↓reduceIte] at hbd
    have hmk : Projectivization.mk ℂ (φ w).blowdown.rep (φ w).blowdown.rep_ne_zero =
        Projectivization.mk ℂ (g ![1, w.1 0, w.1 0 * w.1 1]) _ :=
      (φ w).blowdown.mk_rep.trans hbd
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hsymm : g.symm (φ w).blowdown.rep = (c : ℂ) • ![1, w.1 0, w.1 0 * w.1 1] := by
      rw [← hc, Units.smul_def, map_smul, g.symm_apply_apply]
    have hw1 : w.1 1 = stdConicPunctures hr3 hgp k := by simpa using congrFun hw_eq 1
    change (g.symm (φ w).blowdown.rep) 2 =
      stdConicPunctures hr3 hgp k * (g.symm (φ w).blowdown.rep) 1
    rw [hsymm]
    change (c : ℂ) * (w.1 0 * w.1 1) = stdConicPunctures hr3 hgp k * ((c : ℂ) * w.1 0)
    rw [hw1]; ring
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
  by_cases hx_range : x.blowdown ∈ Set.range pts
  · obtain ⟨i, hi⟩ := hx_range
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      have hxE : x ∈ exceptionalCurve pts ⟨0, by omega⟩ := hi.symm
      rw [← range_exceptionalCurveMap pts ⟨0, by omega⟩ g hg] at hxE
      obtain ⟨t, rfl⟩ := hxE
      rw [stdConicBundleMap_exceptionalCurveMap_zero hr3 hgp t]
      constructor
      · intro ht; exact Or.inr (ht ▸ hx₀_mem)
      · rintro (hEj | hL)
        · rw [delPezzoLine_exceptional] at hEj
          exact (Set.disjoint_left.mp (disjoint_exceptionalCurve h0j)
            (blowdown_exceptionalCurveMap pts ⟨0, by omega⟩ g hg t) hEj).elim
        · have hform : delPezzoForm r (delPezzoExceptional r ⟨0, by omega⟩) ℓ = 1 := by
            rw [delPezzoForm_exceptional_hyperplane_sub_two h0j]; simp [h0j]
          obtain ⟨y, hy, hy_uniq⟩ := existsUnique_mem_inter_delPezzoLine_of_form_eq_one hr3 hr8 hgp
            (isDelPezzoMinusOne_exceptional r ⟨0, by omega⟩) hℓ hform
          have h1 := hy_uniq (exceptionalCurveMap pts ⟨0, by omega⟩ g hg t)
            ⟨by rw [delPezzoLine_exceptional]; exact blowdown_exceptionalCurveMap pts _ g hg t, hL⟩
          have h2 := hy_uniq (exceptionalCurveMap pts ⟨0, by omega⟩ g hg
              (stdConicPunctures hr3 hgp k : OnePoint ℂ))
            ⟨by rw [delPezzoLine_exceptional]; exact blowdown_exceptionalCurveMap pts _ g hg _,
              hx₀_mem⟩
          exact (isClosedEmbedding_exceptionalCurveMap pts ⟨0, by omega⟩ g hg).injective
            (h1.trans h2.symm)
    · by_cases hij : i = j
      · subst hij
        have hv1 : g.symm x.blowdown.rep 1 ≠ 0 := by
          rw [← hi, ← stdConicNodeScale_def hr3 hgp k]; exact stdConicNodeScale_ne_zero hr3 hgp k
        have hval : stdConicBundleMap hr3 hgp x = (stdConicPunctures hr3 hgp k : OnePoint ℂ) := by
          rw [stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1, ← hi,
            stdConicPunctures_def, stdConicNodeScale_def]
        have hxEj : x ∈ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
          rw [delPezzoLine_exceptional]; exact hi.symm
        exact ⟨fun _ ↦ Or.inl hxEj, fun _ ↦ hval⟩
      · have hnot_Ej : x ∉ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
          rw [delPezzoLine_exceptional]
          exact Set.disjoint_left.mp (disjoint_exceptionalCurve hij) hi.symm
        have hnot_L : x ∉ delPezzoLine hr8 hgp ℓ := by
          have hform : delPezzoForm r (delPezzoExceptional r i) ℓ = 0 := by
            rw [delPezzoForm_exceptional_hyperplane_sub_two h0j]; simp [hi0, hij]
          have hdisj := disjoint_delPezzoLine_of_form_eq_zero hr3 hr8 hgp
            (isDelPezzoMinusOne_exceptional r i) hℓ hform
          rw [delPezzoLine_exceptional] at hdisj
          exact Set.disjoint_left.mp hdisj hi.symm
        have hval_ne :
            stdConicBundleMap hr3 hgp x ≠ (stdConicPunctures hr3 hgp k : OnePoint ℂ) := by
          by_cases hir : i = ⟨r - 1, by omega⟩
          · subst hir
            have hv1 : g.symm x.blowdown.rep 1 = 0 := by
              rw [← hi, ← stdConicFrame_e2 hr3 hgp, LinearEquiv.symm_apply_apply]; simp
            rw [stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero hr3 hgp
              (fun h ↦ hi0 (pts.injective (hi.trans h))) hv1]
            exact OnePoint.infty_ne_coe _
          · have hi_lt : i.1 < r - 1 := by
              have hne : i.1 ≠ r - 1 := fun h ↦ hir (Fin.ext h)
              omega
            have hi_pos : 1 ≤ i.1 := by
              have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              omega
            let k' : Fin (r - 2) := ⟨i.1 - 1, by omega⟩
            have hi_eq : i = ⟨k'.1 + 1, by omega⟩ := Fin.ext (by dsimp [k']; omega)
            have hv1 : g.symm x.blowdown.rep 1 ≠ 0 := by
              rw [← hi, hi_eq, ← stdConicNodeScale_def hr3 hgp k']
              exact stdConicNodeScale_ne_zero hr3 hgp k'
            rw [stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1]
            intro heq
            have hσ := OnePoint.coe_injective heq
            have hk_eq : k' = k := injective_stdConicPunctures hr3 hgp (by
              rw [stdConicPunctures_def, stdConicNodeScale_def, ← hi_eq, hi]; exact hσ)
            exact hij (hi_eq.trans (by simp [j, hk_eq]))
        exact ⟨fun h ↦ (hval_ne h).elim, fun h ↦ h.elim (fun h1 ↦ (hnot_Ej h1).elim)
          (fun h2 ↦ (hnot_L h2).elim)⟩
  · have hnot_Ej : x ∉ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
      rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff]
      exact fun h ↦ hx_range ⟨j, h.symm⟩
    have hx0 : x.blowdown ≠ pts ⟨0, by omega⟩ := fun h ↦ hx_range ⟨⟨0, by omega⟩, h.symm⟩
    rw [or_iff_right hnot_Ej,
      mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range hr8 hgp h0j hx_range,
      projOrthogonal_joiningLine_zero_node_iff hr3 hgp k]
    by_cases hv1 : g.symm x.blowdown.rep 1 = 0
    · rw [stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero hr3 hgp hx0 hv1, hv1, mul_zero]
      have hv2 : g.symm x.blowdown.rep 2 ≠ 0 := by
        intro h2; apply hx0
        have hv0 : g.symm x.blowdown.rep 0 ≠ 0 := fun h0 ↦
          g.symm.map_ne_zero_iff.mpr x.blowdown.rep_ne_zero
            (funext fun m ↦ by fin_cases m <;> assumption)
        rw [← x.blowdown.mk_rep, ← (isCenteredFrameAt_def _ _).mp hg, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (g.symm x.blowdown.rep 0) hv0, ?_⟩
        rw [Units.smul_def, Units.val_mk0, ← map_smul]
        have hveq : g.symm x.blowdown.rep 0 • (![1, 0, 0] : ℂ³) = g.symm x.blowdown.rep := by
          ext m; fin_cases m <;> simp [hv1, h2]
        rw [hveq]; exact g.apply_symm_apply _
      exact ⟨fun h ↦ (OnePoint.infty_ne_coe _ h).elim, fun h ↦ (hv2 h).elim⟩
    · rw [stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1, OnePoint.coe_eq_coe,
        div_eq_iff hv1]

/-- The critical fiber at $\infty$, $\phi_{H - E_0}^{-1}(\{\infty\})$ ($3 \le r \le 8$), is the
union of the two $(-1)$-curves $E_{r-1}$ and $L(H - E_0 - E_{r-1})$. -/
theorem preimage_stdConicBundleMap_infty {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    stdConicBundleMap hr3 hgp ⁻¹' {(∞ : OnePoint ℂ)} =
      delPezzoLine hr8 hgp (delPezzoExceptional r ⟨r - 1, by omega⟩) ∪
        delPezzoLine hr8 hgp
          (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
            delPezzoExceptional r ⟨r - 1, by omega⟩) := by
  let g := stdConicFrame hr3 hgp
  let hg := isCenteredFrameAt_stdConicFrame hr3 hgp
  let j : Fin r := ⟨r - 1, by omega⟩
  let ℓ := delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ - delPezzoExceptional r j
  have h0j : (⟨0, by omega⟩ : Fin r) ≠ j := by simp [j, Fin.ext_iff]; omega
  have hℓ : IsDelPezzoMinusOne r ℓ :=
    isDelPezzoMinusOne_hyperplane_sub_zero_sub hr3 (by dsimp [j]; omega)
  have hx₀_mem :
      exceptionalCurveMap pts ⟨0, by omega⟩ g hg (∞ : OnePoint ℂ) ∈ delPezzoLine hr8 hgp ℓ := by
    rw [← (isClosed_delPezzoLine hr8 hgp ℓ).closure_eq, mem_closure_iff_nhds]
    intro U hU
    let φ := framedBlowupChartMap pts ⟨0, by omega⟩ g hg true
    have hφ_cont := (contMDiff_framedBlowupChartMap pts ⟨0, by omega⟩ g hg true).continuous
    let w₀ : framedChartDomain pts ⟨0, by omega⟩ g true :=
      ⟨![0, 0], mem_framedChartDomain_of_coord_eq_zero pts ⟨0, by omega⟩ g hg true rfl⟩
    have hpre_open : IsOpen (Subtype.val '' (φ ⁻¹' interior U)) :=
      (framedChartDomain pts ⟨0, by omega⟩ g true).2.isOpenEmbedding_subtypeVal.isOpenMap _
        (isOpen_interior.preimage hφ_cont)
    have h0_mem : (![0, 0] : ℂ²) ∈ Subtype.val '' (φ ⁻¹' interior U) :=
      ⟨w₀, mem_interior_iff_mem_nhds.mpr
        (by simpa [exceptionalCurveMap_infty, φ, w₀] using hU), rfl⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open _ h0_mem
    let t : ℂ := ((ε / 2 : ℝ) : ℂ)
    have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne'
    have hdist : dist (![0, t] : ℂ²) ![0, 0] < ε := by
      rw [dist_pi_lt_iff hε_pos]; intro m; fin_cases m
      · simpa using hε_pos
      · change dist t 0 < ε
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
        linarith
    obtain ⟨w, hwU, hw_eq⟩ := hball hdist
    have hnot : (φ w).blowdown ∉ Set.range pts := by
      rintro ⟨i, hi⟩
      have hbd := blowdown_framedBlowupChartMap pts ⟨0, by omega⟩ g hg true w
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        simp only [↓reduceIte] at hbd
        rw [hbd, ← (isCenteredFrameAt_def _ _).mp hg, Projectivization.mk_eq_mk_iff] at hi
        obtain ⟨c, hc⟩ := hi
        have hc' : (c : ℂ) • ![1, w.1 0 * w.1 1, w.1 1] = ![1, 0, 0] :=
          g.injective (by rw [map_smul]; exact hc)
        have hc2 : (c : ℂ) * w.1 1 = 0 := by simpa using congrFun hc' 2
        have hw1_eq : w.1 1 = t := by simpa using congrFun hw_eq 1
        exact ht0 (hw1_eq ▸ (mul_eq_zero.mp hc2).resolve_left c.ne_zero)
      · exact (mem_framedChartDomain_iff.mp w.2) ⟨i, hi0, hi.trans hbd⟩
    refine ⟨φ w, interior_subset hwU, ?_⟩
    rw [mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range hr8 hgp h0j hnot,
      projOrthogonal_joiningLine_zero_infty_iff hr3 hgp]
    have hbd := blowdown_framedBlowupChartMap pts ⟨0, by omega⟩ g hg true w
    simp only [↓reduceIte] at hbd
    have hmk : Projectivization.mk ℂ (φ w).blowdown.rep (φ w).blowdown.rep_ne_zero =
        Projectivization.mk ℂ (g ![1, w.1 0 * w.1 1, w.1 1]) _ :=
      (φ w).blowdown.mk_rep.trans hbd
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hsymm : g.symm (φ w).blowdown.rep = (c : ℂ) • ![1, w.1 0 * w.1 1, w.1 1] := by
      rw [← hc, Units.smul_def, map_smul, g.symm_apply_apply]
    have hw0 : w.1 0 = 0 := by simpa using congrFun hw_eq 0
    change (g.symm (φ w).blowdown.rep) 1 = 0
    rw [hsymm]; simp [hw0]
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
  by_cases hx_range : x.blowdown ∈ Set.range pts
  · obtain ⟨i, hi⟩ := hx_range
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      have hxE : x ∈ exceptionalCurve pts ⟨0, by omega⟩ := hi.symm
      rw [← range_exceptionalCurveMap pts ⟨0, by omega⟩ g hg] at hxE
      obtain ⟨t, rfl⟩ := hxE
      rw [stdConicBundleMap_exceptionalCurveMap_zero hr3 hgp t]
      constructor
      · intro ht; exact Or.inr (ht ▸ hx₀_mem)
      · rintro (hEj | hL)
        · rw [delPezzoLine_exceptional] at hEj
          exact (Set.disjoint_left.mp (disjoint_exceptionalCurve h0j)
            (blowdown_exceptionalCurveMap pts ⟨0, by omega⟩ g hg t) hEj).elim
        · have hform : delPezzoForm r (delPezzoExceptional r ⟨0, by omega⟩) ℓ = 1 := by
            rw [delPezzoForm_exceptional_hyperplane_sub_two h0j]; simp [h0j]
          obtain ⟨y, hy, hy_uniq⟩ := existsUnique_mem_inter_delPezzoLine_of_form_eq_one hr3 hr8 hgp
            (isDelPezzoMinusOne_exceptional r ⟨0, by omega⟩) hℓ hform
          have h1 := hy_uniq (exceptionalCurveMap pts ⟨0, by omega⟩ g hg t)
            ⟨by rw [delPezzoLine_exceptional]; exact blowdown_exceptionalCurveMap pts _ g hg t, hL⟩
          have h2 := hy_uniq (exceptionalCurveMap pts ⟨0, by omega⟩ g hg (∞ : OnePoint ℂ))
            ⟨by rw [delPezzoLine_exceptional]; exact blowdown_exceptionalCurveMap pts _ g hg _,
              hx₀_mem⟩
          exact (isClosedEmbedding_exceptionalCurveMap pts ⟨0, by omega⟩ g hg).injective
            (h1.trans h2.symm)
    · by_cases hij : i = j
      · subst hij
        have hv1 : g.symm x.blowdown.rep 1 = 0 := by
          rw [← hi, ← stdConicFrame_e2 hr3 hgp, LinearEquiv.symm_apply_apply]; simp
        have hval : stdConicBundleMap hr3 hgp x = (∞ : OnePoint ℂ) :=
          stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero hr3 hgp
            (fun h ↦ hi0 (pts.injective (hi.trans h))) hv1
        have hxEj : x ∈ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
          rw [delPezzoLine_exceptional]; exact hi.symm
        exact ⟨fun _ ↦ Or.inl hxEj, fun _ ↦ hval⟩
      · have hnot_Ej : x ∉ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
          rw [delPezzoLine_exceptional]
          exact Set.disjoint_left.mp (disjoint_exceptionalCurve hij) hi.symm
        have hnot_L : x ∉ delPezzoLine hr8 hgp ℓ := by
          have hform : delPezzoForm r (delPezzoExceptional r i) ℓ = 0 := by
            rw [delPezzoForm_exceptional_hyperplane_sub_two h0j]; simp [hi0, hij]
          have hdisj := disjoint_delPezzoLine_of_form_eq_zero hr3 hr8 hgp
            (isDelPezzoMinusOne_exceptional r i) hℓ hform
          rw [delPezzoLine_exceptional] at hdisj
          exact Set.disjoint_left.mp hdisj hi.symm
        have hi_lt : i.1 < r - 1 := by
          have hne : i.1 ≠ r - 1 := fun h ↦ hij (Fin.ext h)
          omega
        have hi_pos : 1 ≤ i.1 := by
          have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          omega
        let k' : Fin (r - 2) := ⟨i.1 - 1, by omega⟩
        have hi_eq : i = ⟨k'.1 + 1, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        have hv1 : g.symm x.blowdown.rep 1 ≠ 0 := by
          rw [← hi, hi_eq, ← stdConicNodeScale_def hr3 hgp k']
          exact stdConicNodeScale_ne_zero hr3 hgp k'
        have hval_ne : stdConicBundleMap hr3 hgp x ≠ (∞ : OnePoint ℂ) := by
          rw [stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1]
          exact OnePoint.coe_ne_infty _
        exact ⟨fun h ↦ (hval_ne h).elim, fun h ↦ h.elim (fun h1 ↦ (hnot_Ej h1).elim)
          (fun h2 ↦ (hnot_L h2).elim)⟩
  · have hnot_Ej : x ∉ delPezzoLine hr8 hgp (delPezzoExceptional r j) := by
      rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff]
      exact fun h ↦ hx_range ⟨j, h.symm⟩
    have hx0 : x.blowdown ≠ pts ⟨0, by omega⟩ := fun h ↦ hx_range ⟨⟨0, by omega⟩, h.symm⟩
    rw [or_iff_right hnot_Ej,
      mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range hr8 hgp h0j hx_range,
      projOrthogonal_joiningLine_zero_infty_iff hr3 hgp]
    by_cases hv1 : g.symm x.blowdown.rep 1 = 0
    · rw [stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero hr3 hgp hx0 hv1]
      exact ⟨fun _ ↦ hv1, fun _ ↦ rfl⟩
    · rw [stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero hr3 hgp hv1]
      exact ⟨fun h ↦ (OnePoint.coe_ne_infty _ h).elim, fun h ↦ (hv1 h).elim⟩

end StandardConicFibers

/-! ### 2. General Conic Bundle Fibrations and Restriction to $Y_r$ -/

section GeneralConicFibrations

private lemma exists_weylWord_map_conic_eq_std {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) :
    ∃ w : DelPezzoWeylWord r,
      w.eval.1 C.1 = delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ := by
  have hC : IsDelPezzoConicClass r C.1 := (mem_delPezzoConicFinset_iff hr8).mp C.2
  obtain ⟨gW, hgW_mem, hgW_eq⟩ :=
    exists_mem_delPezzoWeylGroup_map_conic_of_isDelPezzoConicClass (by omega) hr8 hC
  obtain ⟨w₀, hw₀⟩ := DelPezzoWeylWord.exists_eval_eq_of_mem hgW_mem
  refine ⟨w₀.inv, ?_⟩
  rw [DelPezzoWeylWord.eval_inv]
  have hw0 : w₀.eval.1 (delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩) = C.1 := by
    rw [hw₀]; exact hgW_eq
  rw [← hw0]
  exact w₀.eval.1.symm_apply_apply _

/-- Chosen Weyl-group word sending a conic class $C \in \mathcal{C}(r)$ ($3 \le r \le 8$) to the
standard conic class $H_r - E_{r, 0}$. -/
noncomputable def delPezzoConicWeylWord {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) : DelPezzoWeylWord r :=
  Classical.choose (exists_weylWord_map_conic_eq_std hr3 hr8 C)

/-- `delPezzoConicWeylWord hr3 hr8 C` sends `C.1` to $H_r - E_{r, 0}$. -/
@[simp, grind =] theorem delPezzoConicWeylWord_eval {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) :
    (delPezzoConicWeylWord hr3 hr8 C).eval.1 C.1 =
      delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ :=
  Classical.choose_spec (exists_weylWord_map_conic_eq_std hr3 hr8 C)

/-- The holomorphic conic bundle morphism $\phi_C : \mathrm{Bl}_{\mathrm{pts}}(\mathbb{P}^2) \to
\mathbb{P}^1(\mathbb{C})$ associated to $C \in \mathcal{C}(r)$ ($3 \le r \le 8$). -/
noncomputable def delPezzoConicMap {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    ComplexPlaneBlowup pts → OnePoint ℂ :=
  stdConicBundleMap hr3
    (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (delPezzoConicWeylWord hr3 hr8 C)) ∘
    weylWordBlowupEquiv hr8 hgp (delPezzoConicWeylWord hr3 hr8 C)

/-- The $r - 2$ distinct finite critical values $\sigma_{C, 0}, \dots, \sigma_{C, r-3} \in
\mathbb{C}$ of `delPezzoConicMap hr3 hr8 hgp C`. -/
noncomputable def delPezzoConicPunctures {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) : Fin (r - 2) → ℂ :=
  stdConicPunctures hr3
    (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (delPezzoConicWeylWord hr3 hr8 C))

/-- The $r - 1$ distinct reducible fiber decompositions of $C \in \mathcal{C}(r)$ ($3 \le r \le 8$)
into unordered pairs of Castelnuovo $(-1)$-classes, with indices $0, \dots, r - 3$ lying over
`delPezzoConicPunctures` and index $r - 2$ lying over $\infty$. -/
noncomputable def delPezzoConicFibers {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) : Fin (r - 1) → Sym2 (ℤ × (Fin r → ℤ)) := fun j ↦
  (standardConicDecomp r ⟨j.1 + 1, by omega⟩).map (delPezzoConicWeylWord hr3 hr8 C).eval.1.symm

/-- Every conic bundle morphism `delPezzoConicMap hr3 hr8 hgp C` is holomorphic
(`ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ω`). -/
theorem contMDiff_delPezzoConicMap {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    ContMDiff 𝓘₂ 𝓘(ℂ) ω (delPezzoConicMap hr3 hr8 hgp C) :=
  (contMDiff_stdConicBundleMap hr3 _).comp
    (weylWordBlowupEquiv hr8 hgp (delPezzoConicWeylWord hr3 hr8 C)).contMDiff

/-- Every conic bundle morphism `delPezzoConicMap hr3 hr8 hgp C` is surjective onto
$\mathbb{P}^1(\mathbb{C})$. -/
theorem surjective_delPezzoConicMap {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    Function.Surjective (delPezzoConicMap hr3 hr8 hgp C) :=
  (surjective_stdConicBundleMap hr3 _).comp
    (weylWordBlowupEquiv hr8 hgp (delPezzoConicWeylWord hr3 hr8 C)).surjective

/-- The $r - 2$ finite critical values `delPezzoConicPunctures hr3 hr8 hgp C` are pairwise
distinct. -/
theorem injective_delPezzoConicPunctures {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    Function.Injective (delPezzoConicPunctures hr3 hr8 hgp C) :=
  injective_stdConicPunctures hr3 _

/-- Every component of `delPezzoConicFibers hr3 hr8 C j` is a Castelnuovo $(-1)$-class. -/
theorem delPezzoConicFibers_mem_minusOne {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) (j : Fin (r - 1)) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : ℓ ∈ delPezzoConicFibers hr3 hr8 C j) : IsDelPezzoMinusOne r ℓ := by
  rw [delPezzoConicFibers, Sym2.mem_map] at hℓ
  obtain ⟨ℓ', hℓ', rfl⟩ := hℓ
  have h1 : IsDelPezzoMinusOne r ℓ' :=
    isDelPezzoMinusOne_of_mem_standardConicDecomp (by simp) hℓ'
  exact (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
    (delPezzoConicWeylWord hr3 hr8 C).eval.2 _).mp (by simpa using h1)

/-- The two components of `delPezzoConicFibers hr3 hr8 C j` sum to $C$. -/
@[simp, grind =] theorem delPezzoConicFibers_sum_eq {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) (j : Fin (r - 1)) :
    (delPezzoConicFibers hr3 hr8 C j).lift ⟨(· + ·), fun _ _ ↦ add_comm _ _⟩ = C.1 := by
  let w := delPezzoConicWeylWord hr3 hr8 C
  rw [delPezzoConicFibers, standardConicDecomp_def, Sym2.map_mk, Sym2.lift_mk]
  dsimp only
  rw [← map_add, add_sub_cancel, ← delPezzoConicWeylWord_eval hr3 hr8 C]
  exact w.eval.1.symm_apply_apply C.1

/-- The $r - 1$ reducible fiber decompositions `delPezzoConicFibers hr3 hr8 C` are pairwise
distinct. -/
theorem delPezzoConicFibers_injective {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (C : delPezzoConicFinset r) : Function.Injective (delPezzoConicFibers hr3 hr8 C) := by
  intro j₁ j₂ h
  dsimp only [delPezzoConicFibers] at h
  have h1 := Sym2.map.injective (delPezzoConicWeylWord hr3 hr8 C).eval.1.symm.injective h
  have h2 := injective_standardConicDecomp r h1
  exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)

private lemma preimage_delPezzoLine_weylWordBlowupEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) (ℓ' : ℤ × (Fin r → ℤ)) :
    weylWordBlowupEquiv hr8 hgp w ⁻¹'
        delPezzoLine hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) ℓ' =
      delPezzoLine hr8 hgp (w.eval.1.symm ℓ') := by
  let e := weylWordBlowupEquiv hr8 hgp w
  have he_inj : Function.Injective (e : ComplexPlaneBlowup pts → _) := e.injective
  have himg : e '' delPezzoLine hr8 hgp (w.eval.1.symm ℓ') =
      delPezzoLine hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) ℓ' := by
    simpa using image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w (w.eval.1.symm ℓ')
  rw [← himg, Set.preimage_image_eq _ he_inj]

/-- Each finite critical fiber $\phi_C^{-1}(\{\sigma_{C, k}\})$ ($0 \le k < r - 2$) equals the
union of the two $(-1)$-curves in `delPezzoConicFibers hr3 hr8 C ⟨k, _⟩`. -/
theorem preimage_delPezzoConicMap_coe {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) (k : Fin (r - 2)) :
    delPezzoConicMap hr3 hr8 hgp C ⁻¹' {(delPezzoConicPunctures hr3 hr8 hgp C k : OnePoint ℂ)} =
      ⋃ ℓ ∈ delPezzoConicFibers hr3 hr8 C ⟨k.1, by omega⟩, delPezzoLine hr8 hgp ℓ := by
  let w := delPezzoConicWeylWord hr3 hr8 C
  let hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  change (stdConicBundleMap hr3 hgp' ∘ weylWordBlowupEquiv hr8 hgp w) ⁻¹'
      {(stdConicPunctures hr3 hgp' k : OnePoint ℂ)} = _
  rw [Set.preimage_comp, preimage_stdConicBundleMap_coe hr3 hr8 hgp' k, Set.preimage_union,
    preimage_delPezzoLine_weylWordBlowupEquiv, preimage_delPezzoLine_weylWordBlowupEquiv]
  ext x
  simp only [delPezzoConicFibers, standardConicDecomp_def, Sym2.map_mk, Set.mem_union,
    Set.mem_iUnion, Sym2.mem_iff, exists_prop, exists_eq_or_imp, exists_eq_left]
  rfl

/-- The critical fiber at $\infty$, $\phi_C^{-1}(\{\infty\})$, equals the union of the two
$(-1)$-curves in `delPezzoConicFibers hr3 hr8 C ⟨r - 2, _⟩`. -/
theorem preimage_delPezzoConicMap_infty {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    delPezzoConicMap hr3 hr8 hgp C ⁻¹' {(∞ : OnePoint ℂ)} =
      ⋃ ℓ ∈ delPezzoConicFibers hr3 hr8 C ⟨r - 2, by omega⟩, delPezzoLine hr8 hgp ℓ := by
  let w := delPezzoConicWeylWord hr3 hr8 C
  let hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  change (stdConicBundleMap hr3 hgp' ∘ weylWordBlowupEquiv hr8 hgp w) ⁻¹' {(∞ : OnePoint ℂ)} = _
  rw [Set.preimage_comp, preimage_stdConicBundleMap_infty hr3 hr8 hgp', Set.preimage_union,
    preimage_delPezzoLine_weylWordBlowupEquiv, preimage_delPezzoLine_weylWordBlowupEquiv]
  have hr_eq : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  ext x
  simp only [delPezzoConicFibers, standardConicDecomp_def, hr_eq, Sym2.map_mk, Set.mem_union,
    Set.mem_iUnion, Sym2.mem_iff, exists_prop, exists_eq_or_imp, exists_eq_left]
  rfl

/-- Every point of the line-complement surface $Y_r$ avoids the fiber at $\infty$ under
`delPezzoConicMap`. -/
theorem delPezzoConicMap_ne_infty_of_mem_complement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineComplement hr8 hgp) :
    delPezzoConicMap hr3 hr8 hgp C x ≠ (∞ : OnePoint ℂ) := by
  intro hinf
  have hmem : x ∈ delPezzoConicMap hr3 hr8 hgp C ⁻¹' {(∞ : OnePoint ℂ)} := hinf
  rw [preimage_delPezzoConicMap_infty hr3 hr8 hgp C] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨ℓ, hℓf, hxℓ⟩ := hmem
  exact (mem_delPezzoLineComplement_iff hr8 hgp).mp hx ℓ
    (delPezzoConicFibers_mem_minusOne hr3 hr8 C ⟨r - 2, by omega⟩ hℓf) hxℓ

/-- Restricted holomorphic morphism
$\phi_C|_{Y_r} : Y_r \to \mathbb{C} \setminus \Sigma_C$ on the open line-complement complex
surface $Y_r$. -/
noncomputable def delPezzoConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r)
    (y : delPezzoLineComplement hr8 hgp) :
    Complex.puncturedPlaneOpens (delPezzoConicPunctures hr3 hr8 hgp C) := by
  refine ⟨OnePoint.affineChart (delPezzoConicMap hr3 hr8 hgp C y.1), ?_⟩
  rw [Complex.mem_puncturedPlaneOpens_iff]
  intro k heq
  have hne_inf := delPezzoConicMap_ne_infty_of_mem_complement hr3 hr8 hgp C y.2
  have hcoe : delPezzoConicMap hr3 hr8 hgp C y.1 =
      (delPezzoConicPunctures hr3 hr8 hgp C k : OnePoint ℂ) := by
    have h1 := OnePoint.affineChart.left_inv (x := delPezzoConicMap hr3 hr8 hgp C y.1)
      (by simpa [OnePoint.affineChart_source] using hne_inf)
    rw [← h1, heq, OnePoint.affineChart_symm_apply]
  have hmem : y.1 ∈ delPezzoConicMap hr3 hr8 hgp C ⁻¹'
      {(delPezzoConicPunctures hr3 hr8 hgp C k : OnePoint ℂ)} := hcoe
  rw [preimage_delPezzoConicMap_coe hr3 hr8 hgp C k] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨ℓ, hℓf, hyℓ⟩ := hmem
  exact (mem_delPezzoLineComplement_iff hr8 hgp).mp y.2 ℓ
    (delPezzoConicFibers_mem_minusOne hr3 hr8 C ⟨k.1, by omega⟩ hℓf) hyℓ

@[simp, grind =] theorem coe_delPezzoConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r)
    (y : delPezzoLineComplement hr8 hgp) :
    ((delPezzoConicMapOnComplement hr3 hr8 hgp C y).1 : OnePoint ℂ) =
      delPezzoConicMap hr3 hr8 hgp C y.1 := by
  have hne_inf := delPezzoConicMap_ne_infty_of_mem_complement hr3 hr8 hgp C y.2
  exact (OnePoint.affineChart_symm_apply
      (OnePoint.affineChart (delPezzoConicMap hr3 hr8 hgp C y.1))).symm.trans
    (OnePoint.affineChart.left_inv (x := delPezzoConicMap hr3 hr8 hgp C y.1)
      (by simpa [OnePoint.affineChart_source] using hne_inf))

/-- The restricted conic bundle morphism
`delPezzoConicMapOnComplement hr3 hr8 hgp C : Y_r → ℂ \ Σ_C` is holomorphic
(`ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ω`). -/
theorem contMDiff_delPezzoConicMapOnComplement {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (C : delPezzoConicFinset r) :
    ContMDiff 𝓘₂ 𝓘(ℂ) ω (delPezzoConicMapOnComplement hr3 hr8 hgp C) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  intro y
  obtain ⟨z, hz⟩ : ∃ z : ℂ, delPezzoConicMap hr3 hr8 hgp C y.1 = (z : OnePoint ℂ) :=
    ⟨(delPezzoConicMapOnComplement hr3 hr8 hgp C y).1,
      (coe_delPezzoConicMapOnComplement hr3 hr8 hgp C y).symm⟩
  have hval : ContMDiff 𝓘₂ 𝓘₂ ω (Subtype.val : delPezzoLineComplement hr8 hgp → _) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (delPezzoLineComplement hr8 hgp) id).mpr contMDiff_id
  have hφ_at : ContMDiffAt 𝓘₂ 𝓘(ℂ) ω (fun u : delPezzoLineComplement hr8 hgp ↦
      delPezzoConicMap hr3 hr8 hgp C u.1) y :=
    ((contMDiff_delPezzoConicMap hr3 hr8 hgp C).comp hval) y
  have hchart_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (OnePoint.affineChart : OnePoint ℂ → ℂ) (delPezzoConicMap hr3 hr8 hgp C y.1) := by
    rw [hz, ← OnePoint.chartAt_coe z]
    exact (contMDiffOn_chart (I := 𝓘(ℂ)) (x := (z : OnePoint ℂ))).contMDiffAt
      ((chartAt ℂ (z : OnePoint ℂ)).open_source.mem_nhds (mem_chart_source ℂ (z : OnePoint ℂ)))
  change ContMDiffAt 𝓘₂ 𝓘(ℂ) ω (OnePoint.affineChart ∘
      fun u : delPezzoLineComplement hr8 hgp ↦ delPezzoConicMap hr3 hr8 hgp C u.1) y
  exact hchart_at.comp y hφ_at

end GeneralConicFibrations

end AlgebraicGeometry
