module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.SecantSmooth
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Global Secant 1-Form Index Sum and Finiteness of Non-Split Bitangents

This module combines the local index analysis of the continuous secant 1-form `s₂` on
`C.Normalization` from `SecantSpecial` (nodes and reference line `L₀`) and `SecantSmooth`
(smooth real inflections and smooth non-real bitangent contacts) to establish:

* finiteness of `nonSplitBitangentSet C.F`;
* exact 4-way partition of `{y | s₂.toSection y = 0}` into `L₀` (`d` points of index `-1`),
  isolated real node branches (`2 n₀` points of index `-1`), real inflection points (`i` points of
  index `+1`), and conjugate non-split bitangent contacts (`2 t₀` points of index `+1`);
* the global secant 1-form index sum
  `∑ y, s₂.localIndex y = -d - 2 n₀ + i + 2 t₀`.
-/

public section

open scoped Topology ComplexConjugate Matrix LinearAlgebra.Projectivization Manifold
open Filter Metric Set MvPolynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

private theorem eval_map_conj_real (p : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    conj (eval v (MvPolynomial.map (algebraMap ℝ ℂ) p)) =
      eval (fun k ↦ conj (v k)) (MvPolynomial.map (algebraMap ℝ ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, eval_X, map_X, hp]

/-- Existence of the continuous secant 1-form `s₂` on `C.Normalization` with finitely many zeros,
finiteness of `nonSplitBitangentSet C.F`, and the exact global local index sum
`∑ y, s₂.localIndex y = -d - 2 n₀ + i + 2 t₀`. -/
theorem NodalPlaneCurve.exists_secantOneForm (C : NodalPlaneCurve)
    (hno_line : ∀ u w : Fin 3 → ℂ, LinearIndependent ℂ ![u, w] →
      ∃ z : ℂ, eval (u + z • w) (MvPolynomial.map (algebraMap ℝ ℂ) C.F) ≠ 0)
    (hflex_simple : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      eval v C.F = 0 → ¬ IsSingularPoint C.F v →
        eval v (firstPolar w C.F) = 0 → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (hnode_uninflected : ∀ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] →
      IsSingularPoint C.F v → hessianQuad C.F v w = 0 → cubicDirDeriv C.F v w ≠ 0)
    (hnonreal_secant : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F →
        Projectivization.mk ℂ v hv ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) →
          hessianQuad C.FC v (Projectivization.complexCoordConj v) ≠ 0)
    (hbit_gen : _root_.AlgebraicGeometry.HasGenericNonSplitBitangents C.F) :
    (_root_.AlgebraicGeometry.nonSplitBitangentSet C.F).Finite ∧
    ∃ (s₂ : ContinuousOneForm C.Normalization)
      (hZ₂ : {y : C.Normalization | s₂.toSection y = 0}.Finite),
      ∑ y ∈ hZ₂.toFinset, s₂.localIndex y =
        -(C.d : ℤ) - 2 * (_root_.AlgebraicGeometry.isolatedRealNodeCount C.F : ℤ) +
          (_root_.AlgebraicGeometry.realFlexCount C.F : ℤ) +
          2 * (_root_.AlgebraicGeometry.nonSplitBitangentCount C.F : ℤ) := by
  classical
  have hfin_flex := C.finite_realFlexSet hflex_simple hnode_uninflected
  have hfin_avoid := secantAvoidSet_finite C hflex_simple hnode_uninflected
  obtain ⟨Q⟩ := C.exists_genericSecantFrame hfin_avoid
  obtain ⟨s₂, hs₂_val, hs₂_shift⟩ := C.exists_secantOneForm_raw Q
  have hF₂C_map : Q.F₂C = MvPolynomial.map (algebraMap ℝ ℂ) Q.F₂ := by
    rw [Q.F₂C_eq, Q.hF₂_eq, NodalPlaneCurve.FC_eq, map_transformPoly, Q.QC_val]
  have hL0_indep : ∀ (q : C.SmoothLocus)
      (L₁ L₂ : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q)),
      secantLift Q L₁.γ 0 1 = 0 ↔ secantLift Q L₂.γ 0 1 = 0 := fun q L₁ L₂ ↦ by
    obtain ⟨lam, _, _, _, hlam_ne, hw_rel, _, _⟩ := immersion_jet_change Q L₁ L₂
    rw [hw_rel]; simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hlam_ne]
  -- Step 1: Every zero of `s₂` is isolated; by compactness of `C.Normalization`, `{s₂ = 0}` is
  -- finite.
  have hisol_all : ∀ y : C.Normalization, s₂.toSection y = 0 →
      ∀ᶠ x in 𝓝 y, s₂.toSection x = 0 → x = y := fun y hy ↦ by
    induction y using TauCeti.PunctureFilling.induction with
    | center i =>
      by_cases hnr : i.1.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
      · exact absurd hy (secantOneForm_at_nonreal_node hnonreal_secant Q hs₂_val i hnr)
      · push Not at hnr; obtain ⟨pR, hpR⟩ := hnr
        by_cases hiso : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F
        · exact (secantOneForm_at_acnode Q hs₂_val hs₂_shift i hpR.symm hiso).2.2
        · exact absurd hy (secantOneForm_at_crunode hnode_uninflected Q hs₂_val i hpR.symm hiso)
    | incl q =>
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      by_cases hw1 : secantLift Q L.γ 0 1 = 0
      · exact (secantOneForm_at_L0 Q hs₂_shift q L hw1).2.2
      · by_cases hnr : q.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
        · exact (secantOneForm_at_smooth_nonreal_off_L0 hno_line hbit_gen Q hs₂_val hs₂_shift
            q hnr L hw1 hy).2.2
        · push Not at hnr; obtain ⟨pR, hpR⟩ := hnr
          have h := secantOneForm_at_smooth_real_off_L0 hflex_simple Q hs₂_shift q hpR.symm L hw1
          exact (h.2 (h.1.mp hy)).2
  have hZ₂ : {y : C.Normalization | s₂.toSection y = 0}.Finite := by
    have hclosed : IsClosed {y : C.Normalization | s₂.toSection y = 0} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨L⟩ := C.exists_localImmersion y
      have hr_ne : s₂.repr L.φ y ≠ 0 := mt (s₂.toSection_eq_zero_iff L.φ L.hy).mpr hy
      have hcont : ContinuousAt (s₂.repr L.φ) y :=
        (s₂.continuousOn_repr L.φ).continuousAt (L.φ.1.open_source.mem_nhds L.hy)
      filter_upwards [L.φ.1.open_source.mem_nhds L.hy, hcont.eventually_ne hr_ne] with x hx hrx hx0
      exact hrx ((s₂.toSection_eq_zero_iff L.φ hx).mp hx0)
    have hcomp : IsCompact {y : C.Normalization | s₂.toSection y = 0} := hclosed.isCompact
    choose U hU_mem hU_sub using fun y : {y : C.Normalization | s₂.toSection y = 0} ↦
      (mem_nhds_iff.mp (hisol_all y.1 y.2))
    have hcov : {y : C.Normalization | s₂.toSection y = 0} ⊆ ⋃ y, U y := fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hU_sub ⟨x, hx⟩).2⟩
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U (fun y ↦ (hU_sub y).1) hcov
    refine (t.finite_toSet.image Subtype.val).subset fun x hx ↦ ?_
    obtain ⟨y, hy_t, hx_Uy⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hxy : x = y.1 := hU_mem y hx_Uy hx
    exact ⟨y, hy_t, hxy.symm⟩
  -- Step 2: Partition `hZ₂.toFinset` into 4 pairwise disjoint pieces: `Z_L0`, `Z_iso`, `Z_flex`,
  -- `Z_bit`.
  let onL0 : C.Normalization → Prop := fun y ↦
    ∃ q : C.SmoothLocus, y = TauCeti.PunctureFilling.incl C.branchMap q ∧
      ∀ L : C.LocalImmersion y, secantLift Q L.γ 0 1 = 0
  let isIso : C.Normalization → Prop := fun y ↦
    ∃ i : C.BranchIdx, y = TauCeti.PunctureFilling.center C.branchMap i ∧
      ∃ pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F,
        i.1.1 = Projectivization.embedReal pR
  let isFlex : C.Normalization → Prop := fun y ↦
    ∃ q : C.SmoothLocus, y = TauCeti.PunctureFilling.incl C.branchMap q ∧
      ∃ pR ∈ _root_.AlgebraicGeometry.realFlexSet C.F, q.1 = Projectivization.embedReal pR
  let isBit : C.Normalization → Prop := fun y ↦
    ∃ q : C.SmoothLocus, y = TauCeti.PunctureFilling.incl C.branchMap q ∧
      q.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) ∧
      ∃ L : C.LocalImmersion y, secantLift Q L.γ 0 1 ≠ 0
  let Z_L0 : Finset C.Normalization := hZ₂.toFinset.filter onL0
  let Z_iso : Finset C.Normalization := hZ₂.toFinset.filter isIso
  let Z_flex : Finset C.Normalization := hZ₂.toFinset.filter isFlex
  let Z_bit : Finset C.Normalization := hZ₂.toFinset.filter isBit
  have hZ_union : hZ₂.toFinset = Z_L0 ∪ Z_iso ∪ Z_flex ∪ Z_bit := by
    ext y
    simp only [Finset.mem_union, Z_L0, Z_iso, Z_flex, Z_bit, Finset.mem_filter]
    constructor
    · intro hy
      have hy0 : s₂.toSection y = 0 := hZ₂.mem_toFinset.mp hy
      induction y using TauCeti.PunctureFilling.induction with
      | center i =>
        by_cases hnr : i.1.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
        · exact absurd hy0 (secantOneForm_at_nonreal_node hnonreal_secant Q hs₂_val i hnr)
        · push Not at hnr; obtain ⟨pR, hpR⟩ := hnr
          by_cases hiso : pR ∈ _root_.AlgebraicGeometry.isolatedRealNodeSet C.F
          · exact Or.inl (Or.inl (Or.inr ⟨hy, i, rfl, pR, hiso, hpR.symm⟩))
          · exact absurd hy0
              (secantOneForm_at_crunode hnode_uninflected Q hs₂_val i hpR.symm hiso)
      | incl q =>
        obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
        by_cases hw1 : secantLift Q L.γ 0 1 = 0
        · refine Or.inl (Or.inl (Or.inl ⟨hy, q, rfl, fun L' ↦ (hL0_indep q L L').mp hw1⟩))
        · by_cases hnr : q.1 ∉ Set.range (Projectivization.embedReal (σ := Fin 3))
          · exact Or.inr ⟨hy, q, rfl, hnr, L, hw1⟩
          · push Not at hnr; obtain ⟨pR, hpR⟩ := hnr
            have hfl := (secantOneForm_at_smooth_real_off_L0 hflex_simple Q hs₂_shift q hpR.symm
              L hw1).1.mp hy0
            exact Or.inl (Or.inr ⟨hy, q, rfl, pR, hfl, hpR.symm⟩)
    · rintro (((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  have hdisj_L0_iso : Disjoint Z_L0 Z_iso := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, q, hq, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, i, hi, _⟩ := Finset.mem_filter.mp h2
    exact TauCeti.PunctureFilling.incl_ne_center q i (hq.symm.trans hi)
  have hdisj_L0_flex : Disjoint Z_L0 Z_flex := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, q, hq, hL0⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, q', hq', pR, hfl, hreal⟩ := Finset.mem_filter.mp h2
    have hqq : q = q' := TauCeti.PunctureFilling.incl_injective (hq.symm.trans hq')
    subst hqq; subst hq
    obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
    have hQw : Q.QC.1.mulVec (secantLift Q L.γ 0) ≠ 0 := by
      rw [secantLift_mulVec_QC]; exact L.hγ0_ne
    have hmem : Projectivization.mk ℂ (Q.QC.1.mulVec (secantLift Q L.γ 0)) hQw ∈
        secantAvoidSet C := by
      rw [mem_secantAvoidSet]; right; refine ⟨pR, hfl, ?_⟩
      rw [← hreal, ← C.resolve_incl q, ← L.hγ0_eq]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [secantLift_mulVec_QC]⟩
    exact Q.havoids_QC (secantLift_props Q L).2.1 (hv' := hQw) hmem (hL0 L)
  have hdisj_iso_flex : Disjoint Z_iso Z_flex := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, i, hi, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, q, hq, _⟩ := Finset.mem_filter.mp h2
    exact TauCeti.PunctureFilling.incl_ne_center q i (hq.symm.trans hi)
  have hdisj_L0_bit : Disjoint Z_L0 Z_bit := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, _, _, hL0⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, _, _, L, hne⟩ := Finset.mem_filter.mp h2
    exact hne (hL0 L)
  have hdisj_iso_bit : Disjoint Z_iso Z_bit := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, i, hi, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, q, hq, _⟩ := Finset.mem_filter.mp h2
    exact TauCeti.PunctureFilling.incl_ne_center q i (hq.symm.trans hi)
  have hdisj_flex_bit : Disjoint Z_flex Z_bit := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    obtain ⟨_, q, hq, pR, _, hreal⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, q', hq', hnr, _⟩ := Finset.mem_filter.mp h2
    have hqq : q = q' := TauCeti.PunctureFilling.incl_injective (hq.symm.trans hq')
    subst hqq
    exact hnr ⟨pR, hreal.symm⟩
  -- Step 3: Exact cardinalities and local indices of each piece.
  -- Piece 1: `Z_L0` has cardinality `C.d` and constant index `-1`.
  have hZ_L0_sum : ∑ y ∈ Z_L0, s₂.localIndex y = -(C.d : ℤ) := by
    have hidx : ∀ y ∈ Z_L0, s₂.localIndex y = -1 := fun y hy ↦ by
      obtain ⟨_, q, rfl, hL0⟩ := Finset.mem_filter.mp hy
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      exact (secantOneForm_at_L0 Q hs₂_shift q L (hL0 L)).2.1
    rw [Finset.sum_congr rfl hidx, Finset.sum_const, nsmul_eq_mul]
    suffices hcard : Z_L0.card = C.d by rw [hcard]; ring
    let f_L0 : Polynomial ℂ := restrictProjLine Q.F₂C ![1, 0, 0] ![0, 0, 1]
    have h001_C : eval ![0, 0, 1] Q.F₂C ≠ 0 := by
      have hvec : (![0, 0, 1] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 0, 1] := by
        ext k; fin_cases k <;> simp
      rw [hF₂C_map, hvec, eval_map_ofReal_comp]
      exact Complex.ofReal_ne_zero.mpr Q.h001
    obtain ⟨hf_deg, hf_ne⟩ := natDegree_restrictProjLine_eq Q.F₂C_isHomogeneous (u := ![1, 0, 0])
      h001_C
    have hf_eval : ∀ r : ℂ, f_L0.eval r = eval ![1, 0, r] Q.F₂C := fun r ↦ by
      simp [f_L0, eval_restrictProjLine]
    have hf_der : ∀ r : ℂ, f_L0.derivative.eval r = eval ![1, 0, r] (pderiv 2 Q.F₂C) := fun r ↦ by
      simp [f_L0, eval_derivative_restrictProjLine, eval_firstPolar, Fin.sum_univ_three]
    have hf_nodup : f_L0.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro r
      rw [Polynomial.count_roots]
      by_contra hgt
      have hge2 : 2 ≤ f_L0.rootMultiplicity r := by omega
      have ⟨h0, h1⟩ := eval_and_deriv_of_two_le_rootMultiplicity hge2
      rw [hf_eval, hF₂C_map] at h0
      rw [hf_der, hF₂C_map] at h1
      exact Q.hL0_simple r h0 h1
    have hf_card : f_L0.roots.toFinset.card = C.d := by
      rw [Multiset.toFinset_card_of_nodup hf_nodup,
        ← (IsAlgClosed.splits f_L0).natDegree_eq_card_roots, hf_deg]
    rw [← hf_card]
    have hmk_QC : ∀ (v : Fin 3 → ℂ), v ≠ 0 → Q.QC.1.mulVec v ≠ 0 := fun v hv h0 ↦ hv (by
      have h1 := congrArg Q.QC⁻¹.1.mulVec h0
      rwa [Matrix.mulVec_mulVec, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1)
    have hpt : ∀ r ∈ f_L0.roots.toFinset,
        ∃ q : C.SmoothLocus,
          q.1 = Projectivization.mk ℂ (Q.QC.1.mulVec ![1, 0, r])
            (hmk_QC _ fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)) := by
      intro r hr
      have hr0 : eval ![1, 0, r] Q.F₂C = 0 := by
        have h := (Polynomial.mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hr)
        rwa [Polynomial.IsRoot.def, hf_eval] at h
      have hv_ne : (![1, 0, r] : Fin 3 → ℂ) ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)
      have hmem : Projectivization.mk ℂ (Q.QC.1.mulVec ![1, 0, r]) (hmk_QC _ hv_ne) ∈
          C.complexCurveSet := by
        rw [C.mem_complexCurveSet_mk]; simpa [Q.F₂C_eq, eval_transformPoly] using hr0
      have hnsing : Projectivization.mk ℂ (Q.QC.1.mulVec ![1, 0, r]) (hmk_QC _ hv_ne) ∉
          _root_.AlgebraicGeometry.projComplexSingularSet C.F := fun hs ↦
        Q.havoids_QC hv_ne (hv' := hmk_QC _ hv_ne) (mem_secantAvoidSet.mpr (Or.inl hs)) rfl
      exact ⟨⟨Projectivization.mk ℂ (Q.QC.1.mulVec ![1, 0, r]) (hmk_QC _ hv_ne),
        hmem, hnsing⟩, rfl⟩
    refine (Finset.card_bij
      (fun r hr ↦ TauCeti.PunctureFilling.incl C.branchMap (Classical.choose (hpt r hr)))
      ?_ ?_ ?_).symm
    · intro r hr
      let q := Classical.choose (hpt r hr)
      have hq := Classical.choose_spec (hpt r hr)
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      have hw1 : secantLift Q L.γ 0 1 = 0 := by
        have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
            Projectivization.mk ℂ (Q.QC.1.mulVec ![1, 0, r])
              (hmk_QC _ fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)) := by
          rw [L.hγ0_eq, C.resolve_incl q, hq]
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
        rw [secantLift_apply, ← hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.one_mulVec]; simp
      exact Finset.mem_filter.mpr ⟨hZ₂.mem_toFinset.mpr
        (secantOneForm_at_L0 Q hs₂_shift q L hw1).1, q, rfl, fun L' ↦ (hL0_indep q L L').mp hw1⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have hq := congrArg C.resolve h
      rw [C.resolve_incl, C.resolve_incl, Classical.choose_spec (hpt r₁ hr₁),
        Classical.choose_spec (hpt r₂ hr₂)] at hq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hq
      have h1 := congrArg Q.QC⁻¹.1.mulVec hc
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
      rw [show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.one_mulVec] at h1
      have hc1 : c = 1 := by simpa using congr_fun h1 0
      simpa [hc1] using (congr_fun h1 2).symm
    · intro y hy
      obtain ⟨_, q, rfl, hL0⟩ := Finset.mem_filter.mp hy
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      have hw1 : secantLift Q L.γ 0 1 = 0 := hL0 L
      obtain ⟨_, hw0_ne, hF₂_ev, _⟩ := secantLift_props Q L
      have hw0_0_ne : secantLift Q L.γ 0 0 ≠ 0 := fun hw0_0 ↦ by
        have hw0_2_ne : secantLift Q L.γ 0 2 ≠ 0 := fun hw0_2 ↦ hw0_ne (funext fun k ↦ by
          fin_cases k <;> assumption)
        have hsc : secantLift Q L.γ 0 = secantLift Q L.γ 0 2 • ![0, 0, 1] := by
          ext k; fin_cases k <;> simp [hw0_0, hw1]
        have hF0 := hF₂_ev.self_of_nhds
        rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous] at hF0
        exact h001_C ((mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hw0_2_ne))
      let r : ℂ := secantLift Q L.γ 0 2 / secantLift Q L.γ 0 0
      have hsc : (![1, 0, r] : Fin 3 → ℂ) = (secantLift Q L.γ 0 0)⁻¹ • secantLift Q L.γ 0 := by
        ext k; fin_cases k <;> simp [r, hw1, hw0_0_ne, div_eq_inv_mul]
      have hr_mem : r ∈ f_L0.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def, hf_eval,
          hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous, hF₂_ev.self_of_nhds, mul_zero]
      refine ⟨r, hr_mem, congrArg (TauCeti.PunctureFilling.incl C.branchMap) (Subtype.ext ?_)⟩
      rw [Classical.choose_spec (hpt r hr_mem), ← C.resolve_incl q, ← L.hγ0_eq]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(secantLift Q L.γ 0 0)⁻¹, ?_⟩
      rw [hsc, Matrix.mulVec_smul, secantLift_mulVec_QC]
  -- Piece 2: `Z_iso` has cardinality `2 * isolatedRealNodeCount C.F` and constant index `-1`.
  have hZ_iso_sum : ∑ y ∈ Z_iso, s₂.localIndex y =
      -2 * (_root_.AlgebraicGeometry.isolatedRealNodeCount C.F : ℤ) := by
    have hidx : ∀ y ∈ Z_iso, s₂.localIndex y = -1 := fun y hy ↦ by
      obtain ⟨_, i, rfl, pR, hiso, hreal⟩ := Finset.mem_filter.mp hy
      exact (secantOneForm_at_acnode Q hs₂_val hs₂_shift i hreal hiso).2.1
    rw [Finset.sum_congr rfl hidx, Finset.sum_const, nsmul_eq_mul]
    suffices hcard : Z_iso.card = 2 * _root_.AlgebraicGeometry.isolatedRealNodeCount C.F by
      rw [hcard]; push_cast; ring
    have hfin_iso := isolatedRealNodeSet_finite C
    rw [_root_.AlgebraicGeometry.isolatedRealNodeCount_def,
      Set.ncard_eq_toFinset_card _ hfin_iso]
    have hcard_prod : (hfin_iso.toFinset ×ˢ (Finset.univ : Finset Bool)).card =
        2 * hfin_iso.toFinset.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    rw [← hcard_prod]
    have hmem_sing : ∀ pR ∈ hfin_iso.toFinset,
        Projectivization.embedReal pR ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      intro pR hpR
      rw [hfin_iso.mem_toFinset] at hpR
      induction pR using Projectivization.ind with | h v hv =>
      exact _root_.AlgebraicGeometry.embedReal_mem_projComplexSingularSet_of_isSingularPoint
        C.hF hv ((_root_.AlgebraicGeometry.mem_isolatedRealNodeSet_mk C.hF v hv).mp hpR).1
    refine (Finset.card_bij
      (fun (pb : ℙ ℝ (Fin 3 → ℝ) × Bool) hpb ↦
        TauCeti.PunctureFilling.center C.branchMap
          ⟨⟨Projectivization.embedReal pb.1, hmem_sing pb.1 (Finset.mem_product.mp hpb).1⟩, pb.2⟩)
      ?_ ?_ ?_).symm
    · intro pb hpb
      have hpR := hfin_iso.mem_toFinset.mp (Finset.mem_product.mp hpb).1
      let i : C.BranchIdx :=
        ⟨⟨Projectivization.embedReal pb.1, hmem_sing pb.1 (Finset.mem_product.mp hpb).1⟩, pb.2⟩
      exact Finset.mem_filter.mpr ⟨hZ₂.mem_toFinset.mpr
        (secantOneForm_at_acnode Q hs₂_val hs₂_shift i rfl hpR).1, i, rfl, pb.1, hpR, rfl⟩
    · intro pb₁ _ pb₂ _ h
      have hi := TauCeti.PunctureFilling.center_injective h
      have h1 : Projectivization.embedReal pb₁.1 = Projectivization.embedReal pb₂.1 :=
        congrArg (fun j : C.BranchIdx ↦ j.1.1) hi
      have h2 : pb₁.2 = pb₂.2 := congrArg (fun j : C.BranchIdx ↦ j.2) hi
      exact Prod.ext (Projectivization.embedReal_injective h1) h2
    · intro y hy
      obtain ⟨_, i, rfl, pR, hiso, hreal⟩ := Finset.mem_filter.mp hy
      refine ⟨(pR, i.2), Finset.mem_product.mpr ⟨hfin_iso.mem_toFinset.mpr hiso,
        Finset.mem_univ _⟩, ?_⟩
      congr 1; apply Prod.ext
      · exact Subtype.ext hreal.symm
      · rfl
  -- Piece 3: `Z_flex` has cardinality `realFlexCount C.F` and constant index `+1`.
  have hZ_flex_sum : ∑ y ∈ Z_flex, s₂.localIndex y =
      (_root_.AlgebraicGeometry.realFlexCount C.F : ℤ) := by
    have hidx : ∀ y ∈ Z_flex, s₂.localIndex y = 1 := fun y hy ↦ by
      obtain ⟨_, q, rfl, pR, hfl, hreal⟩ := Finset.mem_filter.mp hy
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      have hw1_ne : secantLift Q L.γ 0 1 ≠ 0 := by
        have hQw : Q.QC.1.mulVec (secantLift Q L.γ 0) ≠ 0 := by
          rw [secantLift_mulVec_QC]; exact L.hγ0_ne
        refine Q.havoids_QC (secantLift_props Q L).2.1 (hv' := hQw)
          (mem_secantAvoidSet.mpr (Or.inr ⟨pR, hfl, ?_⟩))
        rw [← hreal, ← C.resolve_incl q, ← L.hγ0_eq]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [secantLift_mulVec_QC]⟩
      exact ((secantOneForm_at_smooth_real_off_L0 hflex_simple Q hs₂_shift q hreal L hw1_ne).2
        hfl).1
    rw [Finset.sum_congr rfl hidx, Finset.sum_const, nsmul_eq_mul, mul_one]
    suffices hcard : Z_flex.card = _root_.AlgebraicGeometry.realFlexCount C.F by
      exact_mod_cast hcard
    rw [_root_.AlgebraicGeometry.realFlexCount_def, Set.ncard_eq_toFinset_card _ hfin_flex]
    have hsmooth_flex : ∀ pR ∈ hfin_flex.toFinset,
        Projectivization.embedReal pR ∈ C.complexCurveSet ∧
        Projectivization.embedReal pR ∉ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      intro pR hpR
      rw [hfin_flex.mem_toFinset] at hpR
      induction pR using Projectivization.ind with | h v hv =>
      obtain ⟨hv0, hns, _⟩ := (_root_.AlgebraicGeometry.mem_realFlexSet_mk C.hF v hv).mp hpR
      constructor
      · rw [Projectivization.embedReal_mk, C.mem_complexCurveSet_mk, NodalPlaneCurve.FC_eq,
          eval_map_ofReal_comp, hv0, Complex.ofReal_zero]
      · intro hs
        rw [Projectivization.embedReal_mk,
          _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF] at hs
        exact hns ⟨hv0, fun k ↦ by
          have hk := hs.2 k
          rw [pderiv_map, eval_map_ofReal_comp] at hk
          exact Complex.ofReal_eq_zero.mp hk⟩
    refine (Finset.card_bij
      (fun pR hpR ↦ TauCeti.PunctureFilling.incl C.branchMap
        ⟨Projectivization.embedReal pR, (hsmooth_flex pR hpR).1, (hsmooth_flex pR hpR).2⟩)
      ?_ ?_ ?_).symm
    · intro pR hpR
      let q : C.SmoothLocus :=
        ⟨Projectivization.embedReal pR, (hsmooth_flex pR hpR).1, (hsmooth_flex pR hpR).2⟩
      obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
      have hfl := hfin_flex.mem_toFinset.mp hpR
      have hw1_ne : secantLift Q L.γ 0 1 ≠ 0 := by
        have hQw : Q.QC.1.mulVec (secantLift Q L.γ 0) ≠ 0 := by
          rw [secantLift_mulVec_QC]; exact L.hγ0_ne
        refine Q.havoids_QC (secantLift_props Q L).2.1 (hv' := hQw)
          (mem_secantAvoidSet.mpr (Or.inr ⟨pR, hfl, ?_⟩))
        have hq_val : Projectivization.embedReal pR = q.1 := rfl
        rw [hq_val, ← C.resolve_incl q, ← L.hγ0_eq]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [secantLift_mulVec_QC]⟩
      have hzero :=
        (secantOneForm_at_smooth_real_off_L0 hflex_simple Q hs₂_shift q rfl L hw1_ne).1.mpr hfl
      exact Finset.mem_filter.mpr ⟨hZ₂.mem_toFinset.mpr hzero, q, rfl, pR, hfl, rfl⟩
    · intro p₁ _ p₂ _ h
      have hq := TauCeti.PunctureFilling.incl_injective h
      exact Projectivization.embedReal_injective (congrArg Subtype.val hq)
    · intro y hy
      obtain ⟨_, q, rfl, pR, hfl, hreal⟩ := Finset.mem_filter.mp hy
      refine ⟨pR, hfin_flex.mem_toFinset.mpr hfl,
        congrArg (TauCeti.PunctureFilling.incl C.branchMap) (Subtype.ext hreal.symm)⟩
  -- Piece 4: `Z_bit` maps surjectively and 2-to-1 onto `nonSplitBitangentSet C.F`, with index `+1`.
  have hbit_res_nr : ∀ y ∈ Z_bit,
      C.resolve y ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) := fun y hy ↦ by
    obtain ⟨_, q, rfl, hnr, _⟩ := Finset.mem_filter.mp hy
    rwa [C.resolve_incl]
  let bitMap : {y // y ∈ Z_bit} → ℙ ℝ (Fin 3 → ℝ) := fun y ↦
    realSecantLine (C.resolve y.1) (hbit_res_nr y.1 y.2)
  have hbitMap_mem : ∀ y : {y // y ∈ Z_bit},
      bitMap y ∈ _root_.AlgebraicGeometry.nonSplitBitangentSet C.F := by
    rintro ⟨y, hy⟩
    obtain ⟨hyZ, q, hq, hnr, L, hw1_ne⟩ := Finset.mem_filter.mp hy
    subst hq
    have h0 : s₂.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 :=
      hZ₂.mem_toFinset.mp hyZ
    have h := (secantOneForm_at_smooth_nonreal_off_L0 hno_line hbit_gen Q hs₂_val hs₂_shift q hnr
      L hw1_ne h0).1
    convert h
    exact C.resolve_incl q
  have hbit_fiber : ∀ ℓ ∈ _root_.AlgebraicGeometry.nonSplitBitangentSet C.F,
      ∃ y₁ y₂ : {y // y ∈ Z_bit}, y₁ ≠ y₂ ∧ bitMap y₁ = ℓ ∧ bitMap y₂ = ℓ ∧
        ∀ y : {y // y ∈ Z_bit}, bitMap y = ℓ → y = y₁ ∨ y = y₂ := by
    intro ℓ hℓ
    rw [_root_.AlgebraicGeometry.mem_nonSplitBitangentSet_iff,
      _root_.AlgebraicGeometry.hasNonSplitBitangentOnLine_iff] at hℓ
    obtain ⟨u, w, hu, hw, hu_mem, hw_mem, hli, hFw, z_raw, hz_raw_im, hz_raw_m, hz_raw_ns⟩ := hℓ
    let P_line : Polynomial ℂ := (restrictProjLine C.F u w).map (algebraMap ℝ ℂ)
    have hP_ne : P_line ≠ 0 :=
      Polynomial.map_ne_zero (natDegree_restrictProjLine_eq C.hF (u := u) hFw).2
    have hconj_nsing : ∀ z' : ℂ,
        ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
            (fun i ↦ (u i : ℂ) + z' * (w i : ℂ)) →
        ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
            (fun i ↦ (u i : ℂ) + conj z' * (w i : ℂ)) := fun z' hns hs ↦ hns ⟨by
      have h0 := congrArg conj hs.1
      rw [map_zero, eval_map_conj_real] at h0
      simpa using h0, fun k ↦ by
      have hk := congrArg conj (hs.2 k)
      rw [map_zero, pderiv_map, eval_map_conj_real] at hk
      rw [pderiv_map]
      simpa using hk⟩
    obtain ⟨z, hz_pos, hz_m, hz_ns⟩ : ∃ z : ℂ, 0 < z.im ∧ 2 ≤ P_line.rootMultiplicity z ∧
        ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
          (fun i ↦ (u i : ℂ) + z * (w i : ℂ)) := by
      rcases lt_or_gt_of_ne hz_raw_im with hlt | hgt
      · refine ⟨conj z_raw, by simp; linarith, ?_, hconj_nsing z_raw hz_raw_ns⟩
        rwa [rootMultiplicity_conj_map_real]
      · exact ⟨z_raw, hgt, hz_raw_m, hz_raw_ns⟩
    have hℓ_eq : ℓ = Projectivization.mk ℝ (realCross u w)
        (realCross_ne_zero_iff_linearIndependent.mpr hli) :=
      projDualLine_eq_mk_realCross hu hw hli hu_mem hw_mem
    have mk_pt : ∀ ζ : ℂ, ζ.im ≠ 0 → 2 ≤ P_line.rootMultiplicity ζ →
        ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
          (fun i ↦ (u i : ℂ) + ζ * (w i : ℂ)) →
        ∃ (y : {y // y ∈ Z_bit}) (hv : Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w) ≠ 0),
          C.resolve y.1 = Projectivization.mk ℂ
            (Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w)) hv ∧
          bitMap y = ℓ := fun ζ hζ_im hζ_m hζ_ns ↦ by
      obtain ⟨hv, hnr, hsec⟩ := realSecantLine_of_comb hli hζ_im
      let v : Fin 3 → ℂ := Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w)
      have hv_alg : (algebraMap ℝ ℂ ∘ u) + ζ • (algebraMap ℝ ℂ ∘ w) = v := by ext k; rfl
      have hw_alg : (algebraMap ℝ ℂ ∘ w) = Complex.ofRealHom ∘ w := by ext k; rfl
      have ⟨hP0, hP1⟩ := eval_and_deriv_of_two_le_rootMultiplicity hζ_m
      have hv_eval0 : eval v C.FC = 0 := by
        dsimp only [P_line] at hP0
        rw [map_restrictProjLine, eval_restrictProjLine, hv_alg, ← NodalPlaneCurve.FC_eq] at hP0
        exact hP0
      have hv_pol_w : eval v (firstPolar (Complex.ofRealHom ∘ w) C.FC) = 0 := by
        dsimp only [P_line] at hP1
        rw [map_restrictProjLine, eval_derivative_restrictProjLine, hv_alg, hw_alg,
          ← NodalPlaneCurve.FC_eq] at hP1
        exact hP1
      have hv_curve : Projectivization.mk ℂ v hv ∈ C.complexCurveSet := by
        rw [C.mem_complexCurveSet_mk]; exact hv_eval0
      have hv_nsing : Projectivization.mk ℂ v hv ∉
          _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
        rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF]; exact hζ_ns
      let q : C.SmoothLocus := ⟨Projectivization.mk ℂ v hv, hv_curve, hv_nsing⟩
      let y₀ : C.Normalization := TauCeti.PunctureFilling.incl C.branchMap q
      obtain ⟨L⟩ := C.exists_localImmersion y₀
      have hdet_γ0 : det3C (L.γ 0) (fun k ↦ conj (L.γ 0 k)) (deriv L.γ 0) = 0 := by
        have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne = Projectivization.mk ℂ v hv := by
          rw [L.hγ0_eq, C.resolve_incl]
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
        have hc_ne : c ≠ 0 := fun h0 ↦ L.hγ0_ne (by rw [← hc, h0, zero_smul])
        have hzero_ev : ∀ᶠ t in 𝓝 (0 : ℂ), eval (L.γ t) C.FC = 0 := by
          filter_upwards [L.hγ_ev] with t ⟨_, hne, hres⟩
          exact (C.mem_complexCurveSet_mk (L.γ t) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
        have ⟨h1, _, _⟩ := curve_deriv_identities L.hγ_anal hzero_ev
        let g : Fin 3 → ℂ := fun k ↦ eval (L.γ 0) (pderiv k C.FC)
        have hg_ne : g ≠ 0 := fun hg0 ↦ hv_nsing (by
          rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF, ← NodalPlaneCurve.FC_eq,
            ← isSingularPoint_smul_of_isHomogeneous C.hFC hc_ne, hc]
          exact ⟨hzero_ev.self_of_nhds, fun k ↦ congr_fun hg0 k⟩)
        have hdot_v : ∑ k : Fin 3, L.γ 0 k * g k = 0 := by
          have heul := eval_firstPolar_self C.hFC (L.γ 0)
          rw [hzero_ev.self_of_nhds, smul_zero, eval_firstPolar] at heul; exact heul
        have hdot_d1 : ∑ k : Fin 3, deriv L.γ 0 k * g k = 0 := by
          simpa [eval_firstPolar, g] using h1
        have hpol_w : eval (L.γ 0) (firstPolar (Complex.ofRealHom ∘ w) C.FC) = 0 := by
          rw [← hc, isHomogeneous_eval_smul (isHomogeneous_firstPolar C.hFC _), hv_pol_w, mul_zero]
        have hdot_cv : ∑ k : Fin 3, conj (L.γ 0 k) * g k = 0 := by
          have hconj_eq : (fun k ↦ conj (L.γ 0 k)) =
              (conj c / c) • L.γ 0 + (conj c * (conj ζ - ζ)) • (Complex.ofRealHom ∘ w) := by
            ext k
            have hk : L.γ 0 k = c * ((u k : ℂ) + ζ * (w k : ℂ)) := by rw [← hc]; simp [v]
            have hck : conj (L.γ 0 k) = conj c * ((u k : ℂ) + conj ζ * (w k : ℂ)) := by
              rw [hk]; simp
            rw [hck, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hk]
            simp only [smul_eq_mul, Function.comp_apply, Complex.ofRealHom_eq_coe]
            field_simp [hc_ne]; ring
          have hdot_w : ∑ k : Fin 3, (Complex.ofRealHom ∘ w) k * g k = 0 := by
            simpa [eval_firstPolar, g] using hpol_w
          calc ∑ k : Fin 3, conj (L.γ 0 k) * g k
              = ∑ k : Fin 3, ((conj c / c) * L.γ 0 k +
                  (conj c * (conj ζ - ζ)) * (Complex.ofRealHom ∘ w) k) * g k :=
                Finset.sum_congr rfl fun k _ ↦ by
                  have := congr_fun hconj_eq k
                  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
                    congrArg (· * g k) this
            _ = (conj c / c) * (∑ k : Fin 3, L.γ 0 k * g k) +
                  (conj c * (conj ζ - ζ)) *
                    (∑ k : Fin 3, (Complex.ofRealHom ∘ w) k * g k) := by
                simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 0 := by rw [hdot_v, hdot_w, mul_zero, mul_zero, add_zero]
        exact det3C_eq_zero_of_orthogonal hg_ne hdot_v hdot_cv hdot_d1
      have hdet_w0 : det3C (secantLift Q L.γ 0) (fun k ↦ conj (secantLift Q L.γ 0 k))
          (deriv (secantLift Q L.γ) 0) = 0 := by
        have hcw0 : (fun k ↦ conj (secantLift Q L.γ 0 k)) =
            Q.QC⁻¹.1.mulVec (fun k ↦ conj (L.γ 0 k)) := by
          rw [secantLift_conj Q L.γ 0, secantLift_apply]
        rw [hcw0, secantLift_deriv_eq Q L.hγ_anal,
          show secantLift Q L.γ 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0,
          det3C_mulVec_eq, hdet_γ0, mul_zero]
      have hw1_ne : secantLift Q L.γ 0 1 ≠ 0 := by
        intro hw1
        have hres_nr : C.resolve y₀ ∉ Set.range (Projectivization.embedReal (σ := Fin 3)) := by
          rwa [C.resolve_incl]
        have hwedge_ne :
            wedge3 (secantLift Q L.γ 0) (fun k ↦ conj (secantLift Q L.γ 0 k)) ≠ 0 := by
          intro h0; apply hres_nr
          rw [← L.hγ0_eq, mem_range_embedReal_secantLift_iff Q L.hγ0_ne,
            ← secantLift_apply Q L.γ 0]
          exact h0
        have hdw1_ne : deriv (secantLift Q L.γ) 0 1 ≠ 0 := by
          intro hdw1
          obtain ⟨_, hw0_ne, hF₂_ev, hw_li⟩ := secantLift_props Q L
          have hw0_0_ne : secantLift Q L.γ 0 0 ≠ 0 := fun hw0_0 ↦ by
            have hw0_2_ne : secantLift Q L.γ 0 2 ≠ 0 := fun hw0_2 ↦ hw0_ne (funext fun k ↦ by
              fin_cases k <;> assumption)
            have hsc : secantLift Q L.γ 0 = secantLift Q L.γ 0 2 • ![0, 0, 1] := by
              ext k; fin_cases k <;> simp [hw0_0, hw1]
            have hF0 := hF₂_ev.self_of_nhds
            rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous] at hF0
            have hev := (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hw0_2_ne)
            have hvec : (![0, 0, 1] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 0, 1] := by
              ext k; fin_cases k <;> simp
            rw [hvec, hF₂C_map, eval_map_ofReal_comp] at hev
            exact Q.h001 (Complex.ofReal_eq_zero.mp hev)
          let y_c : ℂ := secantLift Q L.γ 0 2 / secantLift Q L.γ 0 0
          have hsc : secantLift Q L.γ 0 = secantLift Q L.γ 0 0 • ![1, 0, y_c] := by
            ext k; fin_cases k <;> simp [y_c, hw1, mul_div_cancel₀ _ hw0_0_ne]
          have hF0 : eval ![1, 0, y_c] (MvPolynomial.map (algebraMap ℝ ℂ) Q.F₂) = 0 := by
            have h := hF₂_ev.self_of_nhds
            rw [hsc, isHomogeneous_eval_smul Q.F₂C_isHomogeneous, hF₂C_map] at h
            exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hw0_0_ne)
          have hpd_w := (curve_deriv_identities (secantLift_props Q L).1 hF₂_ev).1
          have heul := eval_firstPolar_self Q.F₂C_isHomogeneous (secantLift Q L.γ 0)
          rw [hF₂_ev.self_of_nhds, smul_zero] at heul
          have h10y : ∀ u' : Fin 3 → ℂ, u' 1 = 0 →
              eval (secantLift Q L.γ 0) (firstPolar u' Q.F₂C) =
                (secantLift Q L.γ 0 0) ^ (C.d - 1) *
                  (u' 0 * eval ![1, 0, y_c] (pderiv 0 Q.F₂C) +
                    u' 2 * eval ![1, 0, y_c] (pderiv 2 Q.F₂C)) := fun u' hu1 ↦ by
            rw [eval_firstPolar, Fin.sum_univ_three, hu1, zero_mul, add_zero]
            conv_lhs => rw [hsc]
            rw [isHomogeneous_eval_smul Q.F₂C_isHomogeneous.pderiv,
              isHomogeneous_eval_smul Q.F₂C_isHomogeneous.pderiv]
            ring
          have heq1 : secantLift Q L.γ 0 0 * eval ![1, 0, y_c] (pderiv 0 Q.F₂C) +
              secantLift Q L.γ 0 2 * eval ![1, 0, y_c] (pderiv 2 Q.F₂C) = 0 := by
            rw [h10y _ hw1] at heul
            exact (mul_eq_zero.mp heul).resolve_left (pow_ne_zero _ hw0_0_ne)
          have heq2 : deriv (secantLift Q L.γ) 0 0 * eval ![1, 0, y_c] (pderiv 0 Q.F₂C) +
              deriv (secantLift Q L.γ) 0 2 * eval ![1, 0, y_c] (pderiv 2 Q.F₂C) = 0 := by
            rw [h10y _ hdw1] at hpd_w
            exact (mul_eq_zero.mp hpd_w).resolve_left (pow_ne_zero _ hw0_0_ne)
          have hdet_ne : secantLift Q L.γ 0 0 * deriv (secantLift Q L.γ) 0 2 -
              secantLift Q L.γ 0 2 * deriv (secantLift Q L.γ) 0 0 ≠ 0 := by
            intro hd0
            have hsum : ∑ i : Fin 2,
                (![deriv (secantLift Q L.γ) 0 0, -secantLift Q L.γ 0 0] i) •
                  (![secantLift Q L.γ 0, deriv (secantLift Q L.γ) 0] i) = 0 := by
              ext k
              match k with
              | 0 =>
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
              | 1 =>
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw1, hdw1]; ring
              | 2 =>
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
                linear_combination -hd0
            exact neg_ne_zero.mpr hw0_0_ne
              (by simpa using Fintype.linearIndependent_iff.mp hw_li _ hsum 1)
          have hpd2 : eval ![1, 0, y_c] (pderiv 2 Q.F₂C) = 0 := by
            have hmul : (secantLift Q L.γ 0 0 * deriv (secantLift Q L.γ) 0 2 -
                secantLift Q L.γ 0 2 * deriv (secantLift Q L.γ) 0 0) *
                  eval ![1, 0, y_c] (pderiv 2 Q.F₂C) = 0 := by
              linear_combination secantLift Q L.γ 0 0 * heq2 -
                deriv (secantLift Q L.γ) 0 0 * heq1
            exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
          rw [hF₂C_map] at hpd2
          exact Q.hL0_simple y_c hF0 hpd2
        have hdet_fac : det3C (secantLift Q L.γ 0) (fun k ↦ conj (secantLift Q L.γ 0 k))
            (deriv (secantLift Q L.γ) 0) =
            deriv (secantLift Q L.γ) 0 1 *
              (secantLift Q L.γ 0 2 * conj (secantLift Q L.γ 0 0) -
                secantLift Q L.γ 0 0 * conj (secantLift Q L.γ 0 2)) := by
          simp only [det3C_eq, hw1, map_zero]; ring
        have hminor_ne : secantLift Q L.γ 0 2 * conj (secantLift Q L.γ 0 0) -
            secantLift Q L.γ 0 0 * conj (secantLift Q L.γ 0 2) ≠ 0 := by
          intro h0; apply hwedge_ne; ext k; fin_cases k
          · simp [wedge3_eq, hw1]
          · simpa [wedge3_eq] using h0
          · simp [wedge3_eq, hw1]
        exact mul_ne_zero hdw1_ne hminor_ne (hdet_fac.symm.trans hdet_w0)
      have hy0_zero : s₂.toSection y₀ = 0 := by
        rw [s₂.toSection_eq_zero_iff L.φ L.hy, hs₂_val y₀ L,
          secantVal_of_not_real C Q L (by rwa [C.resolve_incl]), secantRaw_eq,
          secantRatio_eq, hdet_w0]
        simp
      have hy0_bit : y₀ ∈ Z_bit :=
        Finset.mem_filter.mpr ⟨hZ₂.mem_toFinset.mpr hy0_zero, q, rfl, hnr, L, hw1_ne⟩
      refine ⟨⟨y₀, hy0_bit⟩, hv, C.resolve_incl q, ?_⟩
      change realSecantLine (C.resolve y₀) _ = ℓ
      rw [hℓ_eq]
      convert hsec
      exact C.resolve_incl q
    obtain ⟨y₁, hv₁, hy₁_res, hy₁_map⟩ := mk_pt z hz_pos.ne' hz_m hz_ns
    obtain ⟨y₂, hv₂, hy₂_res, hy₂_map⟩ := mk_pt (conj z) (by simp; linarith)
      (by rwa [rootMultiplicity_conj_map_real]) (hconj_nsing z hz_ns)
    have hliC_uw : LinearIndependent ℂ ![Complex.ofRealHom ∘ u, Complex.ofRealHom ∘ w] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      have hre : ∑ j : Fin 2, (g j).re • (![u, w] j) = 0 := by
        ext k; simpa [Fin.sum_univ_two] using congrArg Complex.re (congr_fun hg k)
      have him : ∑ j : Fin 2, (g j).im • (![u, w] j) = 0 := by
        ext k; simpa [Fin.sum_univ_two] using congrArg Complex.im (congr_fun hg k)
      exact Complex.ext (Fintype.linearIndependent_iff.mp hli _ hre i)
        (Fintype.linearIndependent_iff.mp hli _ him i)
    have hy12_ne : y₁ ≠ y₂ := fun heq ↦ by
      have hres := congrArg (fun y : {y // y ∈ Z_bit} ↦ C.resolve y.1) heq
      rw [hy₁_res, hy₂_res] at hres
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hres
      have hsum : ∑ j : Fin 2, (![c - 1, c * conj z - z] j) •
          (![Complex.ofRealHom ∘ u, Complex.ofRealHom ∘ w] j) = 0 := by
        ext k; have hk := congr_fun hc k
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
          Complex.ofRealHom_eq_coe] at hk ⊢
        linear_combination hk
      have h0 := Fintype.linearIndependent_iff.mp hliC_uw ![c - 1, c * conj z - z] hsum
      have hc1 : c = 1 := sub_eq_zero.mp (by simpa using h0 0)
      have hzz : conj z = z := sub_eq_zero.mp (by simpa [hc1] using h0 1)
      have him := congrArg Complex.im hzz
      simp only [Complex.conj_im] at him
      linarith
    refine ⟨y₁, y₂, hy12_ne, hy₁_map, hy₂_map, fun y hy_map ↦ ?_⟩
    obtain ⟨hyZ, q, hq_eq, hnr, L, hw1_ne⟩ := Finset.mem_filter.mp y.2
    have h0_s₂ : s₂.toSection y.1 = 0 := hZ₂.mem_toFinset.mp hyZ
    have hdet_γ0 : det3C (L.γ 0) (fun k ↦ conj (L.γ 0 k)) (deriv L.γ 0) = 0 := by
      have h0 := (s₂.toSection_eq_zero_iff L.φ L.hy).mp h0_s₂
      rw [hs₂_val y.1 L, secantVal_of_not_real C Q L (hbit_res_nr y.1 y.2),
        secantRaw_eq, secantRatio_eq] at h0
      simp only [LinearMap.proj_apply] at h0
      have hdamp_pos : 0 < acnodeDamping (acnodePts C Q) (secantLift Q L.γ 0) :=
        lt_of_le_of_ne (acnodeDamping_nonneg _ _)
          (Ne.symm (mt (acnodeDamping_eq_zero_iff_isolated Q L).mp
            fun ⟨pR, _, hres⟩ ↦ hbit_res_nr y.1 y.2 ⟨pR, hres.symm⟩))
      have hwedge_ne :
          wedge3 (secantLift Q L.γ 0) (fun k ↦ conj (secantLift Q L.γ 0 k)) ≠ 0 := by
        intro h0'; apply hbit_res_nr y.1 y.2
        rw [← L.hγ0_eq, mem_range_embedReal_secantLift_iff Q L.hγ0_ne,
          ← secantLift_apply Q L.γ 0]
        exact h0'
      have hden_ne :
          ((normSq3 (wedge3 (secantLift Q L.γ 0)
            (fun k ↦ conj (secantLift Q L.γ 0 k))) / 4 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos (normSq3_pos hwedge_ne) (by norm_num)).ne'
      have hw0_prod := (mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr hdamp_pos.ne')
      have hw0_div := (mul_eq_zero.mp hw0_prod).resolve_left ((map_ne_zero _).mpr hw1_ne)
      have hw0_num := (div_eq_zero_iff.mp hw0_div).resolve_right hden_ne
      have hw0 := (mul_eq_zero.mp hw0_num).resolve_left
        (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      have hcw0 : (fun k ↦ conj (secantLift Q L.γ 0 k)) =
          Q.QC⁻¹.1.mulVec (fun k ↦ conj (L.γ 0 k)) := by
        rw [secantLift_conj Q L.γ 0, secantLift_apply]
      have hdet_inv : Q.QC⁻¹.1.det ≠ 0 := by
        have h1 : Q.QC⁻¹.1.det * Q.QC.1.det = 1 := by
          rw [← Matrix.det_mul, show Q.QC⁻¹.1 * Q.QC.1 = 1 from Q.QC.inv_mul, Matrix.det_one]
        exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
      rw [hcw0, secantLift_deriv_eq Q L.hγ_anal,
        show secantLift Q L.γ 0 = Q.QC⁻¹.1.mulVec (L.γ 0) from secantLift_apply Q L.γ 0,
        det3C_mulVec_eq] at hw0
      exact (mul_eq_zero.mp hw0).resolve_left hdet_inv
    have hcr_eq : Projectivization.mk ℝ
        (realCross (fun k ↦ (L.γ 0 k).re) (fun k ↦ (L.γ 0 k).im))
        (realCross_ne_zero_of_not_real L.hγ0_ne (L.hγ0_eq ▸ hbit_res_nr y.1 y.2)) =
        Projectivization.mk ℝ (realCross u w)
          (realCross_ne_zero_iff_linearIndependent.mpr hli) := by
      rw [← hℓ_eq, ← hy_map]
      symm
      convert realSecantLine_mk L.hγ0_ne (L.hγ0_eq ▸ hbit_res_nr y.1 y.2)
      exact L.hγ0_eq.symm
    obtain ⟨sc, hsc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hcr_eq
    have hsc_ne : sc ≠ 0 := fun h0 ↦
      realCross_ne_zero_of_not_real L.hγ0_ne (L.hγ0_eq ▸ hbit_res_nr y.1 y.2)
        (by rw [← hsc, h0, zero_smul])
    have hcr_rw : realCross u w =
        sc⁻¹ • realCross (fun k ↦ (L.γ 0 k).re) (fun k ↦ (L.γ 0 k).im) := by
      rw [← hsc, inv_smul_smul₀ hsc_ne]
    have horth_re : ∑ k : Fin 3, (realCross u w k : ℂ) * ((L.γ 0 k).re : ℂ) = 0 := by
      have hR : ∑ k : Fin 3, realCross u w k * (L.γ 0 k).re = 0 := by
        rw [hcr_rw]; simp [realCross_eq, Fin.sum_univ_three]; ring
      exact_mod_cast hR
    have horth_im : ∑ k : Fin 3, (realCross u w k : ℂ) * ((L.γ 0 k).im : ℂ) = 0 := by
      have hR : ∑ k : Fin 3, realCross u w k * (L.γ 0 k).im = 0 := by
        rw [hcr_rw]; simp [realCross_eq, Fin.sum_univ_three]; ring
      exact_mod_cast hR
    have hdet_uwy : det3C (Complex.ofRealHom ∘ u) (Complex.ofRealHom ∘ w) (L.γ 0) = 0 := by
      have h1 : det3C (Complex.ofRealHom ∘ u) (Complex.ofRealHom ∘ w) (L.γ 0) =
          ∑ k : Fin 3, (realCross u w k : ℂ) * L.γ 0 k := by
        simp [det3C_eq, realCross_eq, Fin.sum_univ_three]; ring
      rw [h1]
      have h2 : ∑ k : Fin 3, (realCross u w k : ℂ) * L.γ 0 k =
          (∑ k : Fin 3, (realCross u w k : ℂ) * ((L.γ 0 k).re : ℂ)) +
            Complex.I * (∑ k : Fin 3, (realCross u w k : ℂ) * ((L.γ 0 k).im : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have := (Complex.re_add_im (L.γ 0 k)).symm
        linear_combination (realCross u w k : ℂ) * this
      rw [h2, horth_re, horth_im, mul_zero, add_zero]
    obtain ⟨α, β, hγ_comb⟩ := (det3C_eq_zero_iff_mem_span hliC_uw).mp hdet_uwy
    have hzero_ev : ∀ᶠ t in 𝓝 (0 : ℂ), eval (L.γ t) C.FC = 0 := by
      filter_upwards [L.hγ_ev] with t ⟨_, hne, hres⟩
      exact (C.mem_complexCurveSet_mk (L.γ t) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
    have hF0 : eval (L.γ 0) C.FC = 0 := hzero_ev.self_of_nhds
    have hα_ne : α ≠ 0 := fun hα0 ↦ by
      rw [hα0, zero_smul, zero_add] at hγ_comb
      have hβ_ne : β ≠ 0 := fun hβ0 ↦ L.hγ0_ne (by rw [hγ_comb, hβ0, zero_smul])
      rw [hγ_comb, isHomogeneous_eval_smul C.hFC, NodalPlaneCurve.FC_eq,
        eval_map_ofReal_comp] at hF0
      exact hFw (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hβ_ne)))
    let ζ : ℂ := β / α
    have hγ_ζ : L.γ 0 = α • (Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w)) := by
      rw [hγ_comb]; ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ζ]
      field_simp [hα_ne]
    have hζ_im : ζ.im ≠ 0 := fun him0 ↦ hbit_res_nr y.1 y.2 (by
      have hre : (Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w)) =
          Complex.ofRealHom ∘ (u + ζ.re • w) := by
        ext k; simp [Complex.ext_iff, him0]
      have hvR_ne : u + ζ.re • w ≠ 0 := fun h0 ↦ L.hγ0_ne (by
        rw [hγ_ζ, hre, h0]; ext k; simp)
      refine ⟨Projectivization.mk ℝ (u + ζ.re • w) hvR_ne, ?_⟩
      rw [Projectivization.embedReal_mk, ← L.hγ0_eq]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨α⁻¹, by rw [hγ_ζ, inv_smul_smul₀ hα_ne, hre]⟩)
    have ⟨h1, _, _⟩ := curve_deriv_identities L.hγ_anal hzero_ev
    have hp0 : eval (L.γ 0) (firstPolar (L.γ 0) C.FC) = 0 := by
      rw [eval_firstPolar_self C.hFC, hF0, smul_zero]
    have hli_vconj : LinearIndependent ℂ ![L.γ 0, fun k ↦ conj (L.γ 0 k)] := by
      rw [← wedge3_ne_zero_iff_linearIndependent]
      intro h0; apply hbit_res_nr y.1 y.2
      rw [← L.hγ0_eq, mem_range_embedReal_iff_wedge3_eq_zero L.hγ0_ne]; exact h0
    have hconj_eq_span :
        (fun k ↦ conj (L.γ 0 k)) =
          (conj α / α) • L.γ 0 + (conj α * (conj ζ - ζ)) • (Complex.ofRealHom ∘ w) := by
      ext k
      have hk : L.γ 0 k = α * ((u k : ℂ) + ζ * (w k : ℂ)) := by rw [hγ_ζ]; simp
      have hck : conj (L.γ 0 k) = conj α * ((u k : ℂ) + conj ζ * (w k : ℂ)) := by
        rw [hγ_ζ]; simp
      rw [hck, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hk]
      simp only [smul_eq_mul, Function.comp_apply, Complex.ofRealHom_eq_coe]
      field_simp [hα_ne]; ring
    obtain ⟨α₁, β₁, hdv_raw⟩ := (det3C_eq_zero_iff_mem_span hli_vconj).mp hdet_γ0
    let a₁ : ℂ := α₁ + β₁ * (conj α / α)
    let b₁ : ℂ := β₁ * (conj α * (conj ζ - ζ))
    have hdv : deriv L.γ 0 = a₁ • L.γ 0 + b₁ • (Complex.ofRealHom ∘ w) := by
      rw [hdv_raw, hconj_eq_span]; ext k; simp [a₁, b₁]; ring
    have hb1_ne : b₁ ≠ 0 := fun hb10 ↦ by
      rw [hb10, zero_smul, add_zero] at hdv
      have hsum : ∑ j : Fin 2, (![a₁, -1] j) • (![L.γ 0, deriv L.γ 0] j) = 0 := by
        simp [Fin.sum_univ_two, hdv]
      exact neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using Fintype.linearIndependent_iff.mp L.hγ_li ![a₁, -1] hsum 1)
    have hpol_w : eval (L.γ 0) (firstPolar (Complex.ofRealHom ∘ w) C.FC) = 0 := by
      have hlin :
          eval (L.γ 0) (firstPolar (a₁ • L.γ 0 + b₁ • (Complex.ofRealHom ∘ w)) C.FC) =
            a₁ * eval (L.γ 0) (firstPolar (L.γ 0) C.FC) +
              b₁ * eval (L.γ 0) (firstPolar (Complex.ofRealHom ∘ w) C.FC) := by
        simp only [eval_firstPolar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdv, hlin, hp0, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb1_ne
    have hvζ_alg : (algebraMap ℝ ℂ ∘ u) + ζ • (algebraMap ℝ ℂ ∘ w) =
        Complex.ofRealHom ∘ u + ζ • (Complex.ofRealHom ∘ w) := by ext k; rfl
    have hw_alg : (algebraMap ℝ ℂ ∘ w) = Complex.ofRealHom ∘ w := by ext k; rfl
    have hP0_ζ : P_line.eval ζ = 0 := by
      dsimp only [P_line]
      rw [map_restrictProjLine, eval_restrictProjLine, hvζ_alg, ← NodalPlaneCurve.FC_eq]
      rw [hγ_ζ, isHomogeneous_eval_smul C.hFC] at hF0
      exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ hα_ne)
    have hP1_ζ : P_line.derivative.eval ζ = 0 := by
      dsimp only [P_line]
      rw [map_restrictProjLine, eval_derivative_restrictProjLine, hvζ_alg, hw_alg,
        ← NodalPlaneCurve.FC_eq]
      rw [hγ_ζ, isHomogeneous_eval_smul (isHomogeneous_firstPolar C.hFC _)] at hpol_w
      exact (mul_eq_zero.mp hpol_w).resolve_left (pow_ne_zero _ hα_ne)
    have hζ_m : 2 ≤ P_line.rootMultiplicity ζ :=
      two_le_rootMultiplicity_of_eval_deriv hP_ne hP0_ζ hP1_ζ
    have hζ_ns : ¬ IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) C.F)
        (fun i ↦ (u i : ℂ) + ζ * (w i : ℂ)) := fun hs ↦ by
      have hs_γ : IsSingularPoint C.FC (L.γ 0) := by
        rw [hγ_ζ, isSingularPoint_smul_of_isHomogeneous C.hFC hα_ne, NodalPlaneCurve.FC_eq]
        exact hs
      exact q.2.2 (by
        rw [← C.resolve_incl q, ← hq_eq, ← L.hγ0_eq,
          _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ L.hγ0_ne,
          ← NodalPlaneCurve.FC_eq]
        exact hs_γ)
    have hres_inj : ∀ y' : {y // y ∈ Z_bit}, C.resolve y.1 = C.resolve y'.1 → y = y' := by
      intro y' hres
      obtain ⟨_, q', hq', _⟩ := Finset.mem_filter.mp y'.2
      apply Subtype.ext
      rw [hq_eq, hq'] at hres ⊢
      rw [C.resolve_incl, C.resolve_incl] at hres
      exact congrArg (TauCeti.PunctureFilling.incl C.branchMap) (Subtype.ext hres)
    rcases lt_or_gt_of_ne hζ_im with hlt | hgt
    · right
      have hcz_eq : conj ζ = z := (hbit_gen u w hli hFw).2 (conj ζ) z (by simp; linarith) hz_pos
        (hconj_nsing ζ hζ_ns) hz_ns (by rwa [rootMultiplicity_conj_map_real]) hz_m
      have hζ_eq : ζ = conj z := by rw [← hcz_eq]; simp
      refine hres_inj y₂ ?_
      rw [← L.hγ0_eq, hy₂_res]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨α, by rw [← hζ_eq, ← hγ_ζ]⟩
    · left
      have hζ_eq : ζ = z := (hbit_gen u w hli hFw).2 ζ z hgt hz_pos hζ_ns hz_ns hζ_m hz_m
      refine hres_inj y₁ ?_
      rw [← L.hγ0_eq, hy₁_res]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨α, by rw [← hζ_eq, ← hγ_ζ]⟩
  have hfin_bit : (_root_.AlgebraicGeometry.nonSplitBitangentSet C.F).Finite := by
    have hsub : _root_.AlgebraicGeometry.nonSplitBitangentSet C.F ⊆ Set.range bitMap := by
      intro ℓ hℓ
      obtain ⟨y₁, _, _, hy₁_map, _, _⟩ := hbit_fiber ℓ hℓ
      exact ⟨y₁, hy₁_map⟩
    exact (Set.finite_range bitMap).subset hsub
  have hZ_bit_card : Z_bit.card = 2 * _root_.AlgebraicGeometry.nonSplitBitangentCount C.F := by
    rw [_root_.AlgebraicGeometry.nonSplitBitangentCount_def,
      Set.ncard_eq_toFinset_card _ hfin_bit]
    have hsum : Z_bit.attach.card =
        ∑ ℓ ∈ hfin_bit.toFinset, (Z_bit.attach.filter (fun y ↦ bitMap y = ℓ)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp only [Finset.mem_attach, Finset.mem_biUnion, Finset.mem_filter,
          true_and, true_iff, hfin_bit.mem_toFinset]
        exact ⟨bitMap y, hbitMap_mem y, rfl⟩
      · intro ℓ₁ _ ℓ₂ _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib2 : ∀ ℓ ∈ hfin_bit.toFinset,
        (Z_bit.attach.filter (fun y ↦ bitMap y = ℓ)).card = 2 := fun ℓ hℓ ↦ by
      obtain ⟨y₁, y₂, h12, hm1, hm2, huniv⟩ :=
        hbit_fiber ℓ (hfin_bit.mem_toFinset.mp hℓ)
      have heq : Z_bit.attach.filter (fun y ↦ bitMap y = ℓ) = {y₁, y₂} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨huniv y, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      rw [heq, Finset.card_pair h12]
    rw [← Finset.card_attach, hsum, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hZ_bit_sum : ∑ y ∈ Z_bit, s₂.localIndex y =
      2 * (_root_.AlgebraicGeometry.nonSplitBitangentCount C.F : ℤ) := by
    have hidx : ∀ y ∈ Z_bit, s₂.localIndex y = 1 := fun y hy ↦ by
      obtain ⟨hyZ, q, rfl, hnr, L, hw1_ne⟩ := Finset.mem_filter.mp hy
      exact (secantOneForm_at_smooth_nonreal_off_L0 hno_line hbit_gen Q hs₂_val hs₂_shift q hnr L
        hw1_ne (hZ₂.mem_toFinset.mp hyZ)).2.1
    rw [Finset.sum_congr rfl hidx, Finset.sum_const, nsmul_eq_mul, mul_one, hZ_bit_card]
    push_cast; ring
  -- Step 4: Assemble the 4 disjoint sums.
  refine ⟨hfin_bit, s₂, hZ₂, ?_⟩
  rw [hZ_union,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj_L0_bit, hdisj_iso_bit⟩, hdisj_flex_bit⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_L0_flex, hdisj_iso_flex⟩),
    Finset.sum_union hdisj_L0_iso,
    hZ_L0_sum, hZ_iso_sum, hZ_flex_sum, hZ_bit_sum]
  ring

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
