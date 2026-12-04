module

public import PaperLib.AlgebraicTopology.SphereLinking.GenericImmersion
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed

import PaperLib.AlgebraicTopology.SphereLinking.JoinDeletedSphere
import PaperLib.AlgebraicTopology.SphereLinking.OddZeroParity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Lattice
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# The Van Kampen--Flores Theorem for `[3]^{*(n+1)}`

This module proves the van Kampen--Flores double-point parity theorem and topological
non-embeddability for the `(n + 1)`-fold join `TauCeti.indexedJoin (fun _ : Fin (n + 1) ↦ Fin 3)`
(`n ≥ 1`) in `EuclideanSpace ℝ (Fin (2 * n))`, building on the deleted-join sphere and odd test map
from `PaperLib.AlgebraicTopology.SphereLinking.JoinDeletedSphere`.

## Main declarations

- `AlgebraicTopology.vanKampenDoublePointSum_indexedJoinThree_zmod2`: for `1 ≤ n` and every
  generic PL immersion `φ : |[3]^{*(n+1)}| → ℝ^{2n}`,
  `(vanKampenDoublePointSum n _ φ : ZMod 2) = 1`.
- `AlgebraicTopology.odd_vanKampenDoublePointSum_indexedJoinThree`: `Odd` refinement of
  `vanKampenDoublePointSum_indexedJoinThree_zmod2`.
- `AlgebraicTopology.not_exists_isEmbedding_indexedJoinThree`: for `1 ≤ n`, `[3]^{*(n+1)}` admits
  no topological embedding into `EuclideanSpace ℝ (Fin (2 * n))`.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

private abbrev joinThree (n : ℕ) : AbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin 3) :=
  TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3

/-! ### 3. Local affine simplex charts and linear homotopy at each double point -/

section LocalCharts

private lemma openSimplexHomeomorph {V : Type*} (C : AbstractSimplicialComplex V) {m : ℕ}
    {τ : Finset V} (hτ : τ ∈ C) (eτ : Fin (m + 1) ≃ τ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (χ : U ≃ₜ {z : C.Realization | z.1.support = τ}),
      IsOpen U ∧
      (∀ (w : U) (i : Fin m), (χ w).1.1 (eτ i.castSucc).1 = w.1 i) ∧
      (∀ (w : U), (χ w).1.1 (eτ (Fin.last m)).1 = 1 - ∑ i : Fin m, w.1 i) := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    (⋂ i : Fin m, {w | 0 < w.ofLp i}) ∩ {w | ∑ i : Fin m, w.ofLp i < 1}
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i : Fin m ↦
      isOpen_lt continuous_const ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).inter
      (isOpen_lt (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)) continuous_const)
  let wt (w : U) (k : Fin (m + 1)) : ℝ :=
    Fin.lastCases (1 - ∑ i : Fin m, w.1.ofLp i) (fun i ↦ w.1.ofLp i) k
  have hwt_pos : ∀ (w : U) (k : Fin (m + 1)), 0 < wt w k := fun w k ↦
    Fin.lastCases (by simp only [wt, Fin.lastCases_last]; exact sub_pos.mpr w.2.2)
      (fun i ↦ by simp only [wt, Fin.lastCases_castSucc]; exact Set.mem_iInter.mp w.2.1 i) k
  have hwt_sum : ∀ w : U, ∑ k : Fin (m + 1), wt w k = 1 := fun w ↦ by
    rw [Fin.sum_univ_castSucc]; simp [wt]
  let toFinsupp (w : U) : V →₀ ℝ :=
    Finsupp.onFinset τ (fun a ↦ if ha : a ∈ τ then wt w (eτ.symm ⟨a, ha⟩) else 0)
      (fun a ha ↦ by by_contra hna; simp [hna] at ha)
  have hsupp : ∀ w : U, (toFinsupp w).support = τ := fun w ↦ by
    ext a; simp only [toFinsupp, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
    by_cases ha : a ∈ τ
    · simp [ha, (hwt_pos w _).ne']
    · simp [ha]
  have hstd : ∀ w : U, toFinsupp w ∈
      convexHull ℝ (Finset.image (fun v : V ↦ Finsupp.single v (1 : ℝ)) τ : Set (V →₀ ℝ)) :=
    fun w ↦ by
      rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ (hsupp w) ▸ ha⟩
      · simp only [toFinsupp, Finsupp.onFinset_apply]
        split_ifs with ha
        · exact (hwt_pos w _).le
        · exact le_rfl
      · change ∑ a ∈ (toFinsupp w).support, toFinsupp w a = 1
        rw [hsupp w, ← Finset.sum_coe_sort τ, ← eτ.sum_comp]
        have hterm : ∀ k : Fin (m + 1), toFinsupp w (eτ k).1 = wt w k := fun k ↦ by
          simp [toFinsupp, (eτ k).2]
        simp_rw [hterm]; exact hwt_sum w
  let fromCoord : U → {z : C.Realization | z.1.support = τ} := fun w ↦
    ⟨faceInclusion C ⟨τ, hτ⟩ ⟨toFinsupp w, hstd w⟩, by simpa [faceInclusion_val] using hsupp w⟩
  let toCoord : {z : C.Realization | z.1.support = τ} → U := fun z ↦
    ⟨WithLp.toLp 2 fun i : Fin m ↦ z.1.1 (eτ i.castSucc).1,
      ⟨Set.mem_iInter.mpr fun i ↦
          Realization.pos_of_mem_support C z.1 (z.2.symm ▸ (eτ i.castSucc).2),
        by
          have hsum := Realization.sum_eq_one C z.1
          rw [Finsupp.sum, z.2, ← Finset.sum_coe_sort τ, ← eτ.sum_comp,
            Fin.sum_univ_castSucc] at hsum
          have hlast := Realization.pos_of_mem_support C z.1
            (by rw [z.2]; exact (eτ (Fin.last m)).2)
          change ∑ i : Fin m, z.1.1 (eτ i.castSucc).1 < 1
          linarith⟩⟩
  have hcont_from : Continuous fromCoord := by
    refine Continuous.subtype_mk ((continuous_faceInclusion C ⟨τ, hτ⟩).comp
      (continuous_induced_rng.mpr (continuous_pi fun a ↦ ?_))) _
    change Continuous (fun w : U ↦ toFinsupp w a)
    simp only [toFinsupp, Finsupp.onFinset_apply]
    by_cases ha : a ∈ τ
    · simp only [ha, ↓reduceDIte]
      have hc : Continuous (fun w : U ↦ (w.1 : Fin m → ℝ)) :=
        (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
      refine Fin.lastCases (motive := fun k ↦ Continuous (fun w : U ↦ wt w k)) ?_
        (fun i ↦ ?_) (eτ.symm ⟨a, ha⟩)
      · simp only [wt, Fin.lastCases_last]
        exact continuous_const.sub (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).comp hc)
      · simp only [wt, Fin.lastCases_castSucc]
        exact (continuous_apply i).comp hc
    · simp only [ha, ↓reduceDIte]; exact continuous_const
  let χ : U ≃ₜ {z : C.Realization | z.1.support = τ} :=
    { toFun := fromCoord
      invFun := toCoord
      left_inv := fun w ↦ by
        apply Subtype.ext; ext i
        change (faceInclusion C ⟨τ, hτ⟩ ⟨toFinsupp w, hstd w⟩).1 (eτ i.castSucc).1 = w.1.ofLp i
        rw [faceInclusion_val]; simp [toFinsupp, (eτ i.castSucc).2, wt]
      right_inv := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a
        change (faceInclusion C ⟨τ, hτ⟩ ⟨toFinsupp (toCoord z), _⟩).1 a = z.1.1 a
        rw [faceInclusion_val]; simp only [toFinsupp, Finsupp.onFinset_apply]
        by_cases ha : a ∈ τ
        · rw [dite_eq_left ha]
          refine Fin.lastCases (motive := fun k ↦ eτ.symm ⟨a, ha⟩ = k → _) ?_ (fun i ↦ ?_)
            (eτ.symm ⟨a, ha⟩) rfl
          · intro hk
            have ha_eq : a = (eτ (Fin.last m)).1 := by simpa using congrArg (fun x ↦ (eτ x).1) hk
            have hz_sum := Realization.sum_eq_one C z.1
            rw [Finsupp.sum, z.2, ← Finset.sum_coe_sort τ, ← eτ.sum_comp,
              Fin.sum_univ_castSucc] at hz_sum
            rw [hk]; simp only [wt, Fin.lastCases_last, toCoord, ha_eq]; linarith
          · intro hk
            have ha_eq : a = (eτ i.castSucc).1 := by simpa using congrArg (fun x ↦ (eτ x).1) hk
            rw [hk]; simp [wt, toCoord, ha_eq]
        · rw [dite_eq_right ha]
          exact (Finsupp.notMem_support_iff.mp (fun h ↦ ha (z.2 ▸ h))).symm
      continuous_toFun := hcont_from
      continuous_invFun := Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin m ↦
          (continuous_apply (eτ i.castSucc).1).comp
            ((continuous_realization_coe C).comp continuous_subtype_val))) _ }
  exact ⟨U, χ, hU_open,
    fun w i ↦ by
      change (faceInclusion C ⟨τ, hτ⟩ ⟨toFinsupp w, hstd w⟩).1 (eτ i.castSucc).1 = w.1.ofLp i
      rw [faceInclusion_val]; simp [toFinsupp, (eτ i.castSucc).2, wt],
    fun w ↦ by
      change (faceInclusion C ⟨τ, hτ⟩ ⟨toFinsupp w, hstd w⟩).1 (eτ (Fin.last m)).1 =
        1 - ∑ i : Fin m, w.1.ofLp i
      rw [faceInclusion_val]; simp [toFinsupp, (eτ (Fin.last m)).2, wt]⟩

private lemma affine_sum_in_chart {V E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {τ : Finset V} (eτ : Fin (m + 1) ≃ τ) {f : V →₀ ℝ} (hf : f.support = τ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, f (eτ i.castSucc).1 = w i)
    (hlast : f (eτ (Fin.last m)).1 = 1 - ∑ i : Fin m, w i) (q : V → E) :
    ∑ a ∈ f.support, f a • q a =
      q (eτ (Fin.last m)).1 +
        ∑ i : Fin m, w i • (q (eτ i.castSucc).1 - q (eτ (Fin.last m)).1) := by
  rw [hf, ← Finset.sum_coe_sort τ, ← eτ.sum_comp, Fin.sum_univ_castSucc]
  simp_rw [hw, hlast, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

private lemma range_directionLinear_eq_vectorSpan {m d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {τ_pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hv₀ : τ_pts (Fin.last m) = v₀) (hv : ∀ i : Fin m, τ_pts i.castSucc = v i) :
    LinearMap.range (LinearMap.lsum ℝ (fun _ : Fin m ↦ ℝ) ℝ
      (fun i : Fin m ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (v i - v₀)) ∘ₗ
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap) =
      vectorSpan ℝ (Set.range τ_pts) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.lsum ℝ (fun _ : Fin m ↦ ℝ) ℝ
      (fun i : Fin m ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (v i - v₀)) ∘ₗ
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap
  change LinearMap.range L = vectorSpan ℝ (Set.range τ_pts)
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin m), L w = ∑ i : Fin m, w i • (v i - v₀) := fun w ↦ by
    simp [L, LinearMap.lsum_apply]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [hL_apply]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [← hv i, ← hv₀]; exact vsub_mem_vectorSpan ℝ ⟨i.castSucc, rfl⟩ ⟨Fin.last m, rfl⟩
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨Fin.last m, hv₀⟩ : v₀ ∈ Set.range τ_pts),
      Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change τ_pts (Fin.last m) -ᵥ v₀ ∈ LinearMap.range L
      rw [hv₀, vsub_self]; exact Submodule.zero_mem _
    · refine ⟨EuclideanSpace.single i 1, ?_⟩
      rw [hL_apply, Finset.sum_eq_single i]
      · simp [hv i]
      · intro j _ hji; simp [EuclideanSpace.single, hji]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private def splitTripleEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ :=
  { toFun := fun v ↦
      ((WithLp.toLp 2 fun i : Fin n ↦ v.ofLp (⟨i.1, by omega⟩ : Fin (2 * n + 1)),
        WithLp.toLp 2 fun i : Fin n ↦ v.ofLp (⟨n + i.1, by omega⟩ : Fin (2 * n + 1))),
        v.ofLp (Fin.last (2 * n)))
    invFun := fun p ↦ WithLp.toLp 2 fun k : Fin (2 * n + 1) ↦
      if h1 : k.1 < n then p.1.1.ofLp ⟨k.1, h1⟩
      else if h2 : k.1 < 2 * n then p.1.2.ofLp ⟨k.1 - n, by omega⟩
      else p.2
    map_add' := fun _ _ ↦ by refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ext i <;> rfl
    map_smul' := fun _ _ ↦ by refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ext i <;> rfl
    left_inv := fun v ↦ by
      ext k
      by_cases h1 : k.1 < n
      · simp [h1]
      · by_cases h2 : k.1 < 2 * n
        · simp [h1, h2, Nat.add_sub_cancel' (not_lt.mp h1)]
        · have hk : k = Fin.last (2 * n) := Fin.ext (by
            have hk_lt : k.1 < 2 * n + 1 := k.2; simp only [Fin.val_last]; omega)
          change (if h1' : k.1 < n then _ else if h2' : k.1 < 2 * n then _ else
            v.ofLp (Fin.last (2 * n))) = v.ofLp k
          rw [dite_eq_right h1, dite_eq_right h2, hk]
    right_inv := fun ⟨⟨v₁, v₂⟩, u⟩ ↦ by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext i; simp [i.2]
      · ext i
        have h1 : ¬ n + i.1 < n := by omega
        have h2 : n + i.1 < 2 * n := by omega
        simp [h1, h2]
      · have h1 : ¬ (Fin.last (2 * n)).1 < n := by simp only [Fin.val_last]; omega
        have h2 : ¬ (Fin.last (2 * n)).1 < 2 * n := by simp only [Fin.val_last]; omega
        simp only [h1, h2, ↓reduceDIte]
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
      · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n ↦
          (continuous_apply (⟨i.1, by omega⟩ : Fin (2 * n + 1))).comp (PiLp.continuous_ofLp 2 _))
      · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n ↦
          (continuous_apply (⟨n + i.1, by omega⟩ : Fin (2 * n + 1))).comp
            (PiLp.continuous_ofLp 2 _))
      · exact (continuous_apply (Fin.last (2 * n))).comp (PiLp.continuous_ofLp 2 _)
    continuous_invFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k : Fin (2 * n + 1) ↦ ?_)
      by_cases h1 : k.1 < n
      · simp only [h1, ↓reduceDIte]
        exact (continuous_apply (⟨k.1, h1⟩ : Fin n)).comp
          ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp continuous_fst))
      · by_cases h2 : k.1 < 2 * n
        · simp only [h1, h2, ↓reduceDIte]
          exact (continuous_apply (⟨k.1 - n, by omega⟩ : Fin n)).comp
            ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_fst))
        · simp only [h1, h2, ↓reduceDIte]; exact continuous_snd }

/-- Open star neighborhood of an `n`-simplex `τ` of a subdivision `S` of `joinThree n`. -/
private def subdivOpenStar {n : ℕ} (S : SimplicialSubdivision (joinThree n))
    (τ : Finset S.Vertex) : Set (joinThree n).Realization :=
  ⋂ a ∈ τ, {x : (joinThree n).Realization | 0 < (S.homeomorph.symm x).1 a}

private lemma isOpen_subdivOpenStar {n : ℕ} (S : SimplicialSubdivision (joinThree n))
    (τ : Finset S.Vertex) : IsOpen (subdivOpenStar S τ) :=
  isOpen_biInter_finset fun a _ ↦
    isOpen_lt continuous_const
      (((continuous_apply a).comp S.complex.continuous_realization_coe).comp
        S.homeomorph.symm.continuous)

private lemma support_symm_eq_of_mem_subdivOpenStar {n : ℕ}
    (S : SimplicialSubdivision (joinThree n)) {τ : Finset S.Vertex} (hc : τ.card = n + 1)
    {x : (joinThree n).Realization} (hx : x ∈ subdivOpenStar S τ) :
    (S.homeomorph.symm x).1.support = τ := by
  have hsub : τ ⊆ (S.homeomorph.symm x).1.support := fun a ha ↦
    Finsupp.mem_support_iff.mpr (ne_of_gt (mem_iInter₂.mp hx a ha))
  have hcard : (S.homeomorph.symm x).1.support.card ≤ n + 1 :=
    (S.card_support_symm_le x).trans (card_face_le_joinThree (support_mem _ x))
  exact (Finset.eq_of_subset_of_card_le hsub (hcard.trans_eq hc.symm)).symm

private lemma mem_subdivOpenStar_of_support_eq {n : ℕ} (S : SimplicialSubdivision (joinThree n))
    {τ : Finset S.Vertex} {a : S.complex.Realization} (ha : a.1.support = τ) :
    S.homeomorph a ∈ subdivOpenStar S τ :=
  mem_iInter₂.mpr fun v hv ↦ by
    change 0 < (S.homeomorph.symm (S.homeomorph a)).1 v
    rw [S.homeomorph.symm_apply_apply]
    exact Realization.pos_of_mem_support S.complex a (ha.symm ▸ hv)

/-- Open chart homeomorphism between `U₁ × U₂ × (-1/2, 1/2)` and the product open star inside
`deletedJoinThreeSphere n`. -/
private lemma deletedJoin_starChart {n : ℕ} (S : SimplicialSubdivision (joinThree n))
    {a₁₀ a₂₀ : S.complex.Realization}
    (hc₁ : a₁₀.1.support.card = n + 1) (hc₂ : a₂₀.1.support.card = n + 1)
    (hdisj : Disjoint (S.homeomorph a₁₀).1.support (S.homeomorph a₂₀).1.support)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (χ₁ : U₁ ≃ₜ {a : S.complex.Realization | a.1.support = a₁₀.1.support})
    (χ₂ : U₂ ≃ₜ {a : S.complex.Realization | a.1.support = a₂₀.1.support}) :
    let w₁₀ := χ₁.symm ⟨a₁₀, rfl⟩
    let w₂₀ := χ₂.symm ⟨a₂₀, rfl⟩
    ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin (2 * n + 1)) → deletedJoinThreeSphere n),
      0 < δ ∧
      Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
      χ 0 = mixToDeletedJoin (S.homeomorph a₁₀) (S.homeomorph a₂₀) hdisj
        (1 / 2) (by norm_num) (by norm_num) ∧
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ,
        ∃ (hv₁ : (splitTripleEquiv n v).1.1 + w₁₀.1 ∈ U₁)
          (hv₂ : (splitTripleEquiv n v).1.2 + w₂₀.1 ∈ U₂)
          (ht0 : 0 < 1 / 2 + (splitTripleEquiv n v).2)
          (ht1 : 1 / 2 + (splitTripleEquiv n v).2 < 1)
          (hd : Disjoint (S.homeomorph (χ₁ ⟨_, hv₁⟩).1).1.support
            (S.homeomorph (χ₂ ⟨_, hv₂⟩).1).1.support),
          χ v = mixToDeletedJoin (S.homeomorph (χ₁ ⟨_, hv₁⟩).1)
            (S.homeomorph (χ₂ ⟨_, hv₂⟩).1) hd (1 / 2 + (splitTripleEquiv n v).2) ht0 ht1 := by
  classical
  intro w₁₀ w₂₀
  let τ₁ := a₁₀.1.support; let τ₂ := a₂₀.1.support
  have hsupp_τ₁ : ∀ a : {a : S.complex.Realization | a.1.support = τ₁},
      (S.homeomorph a.1).1.support = (S.homeomorph a₁₀).1.support := fun a ↦ by
    rw [S.support_homeomorph a.1, a.2, ← S.support_homeomorph a₁₀]
  have hsupp_τ₂ : ∀ a : {a : S.complex.Realization | a.1.support = τ₂},
      (S.homeomorph a.1).1.support = (S.homeomorph a₂₀).1.support := fun a ↦ by
    rw [S.support_homeomorph a.1, a.2, ← S.support_homeomorph a₂₀]
  have hneg_eq : ∀ w : Fin (n + 1) → Fin 3 → ℝ, negWeight w = posWeight (-w) := fun w ↦ by
    simpa using (negWeight_neg (n := n) (-w))
  have hcont_negWeight : Continuous (negWeight (n := n)) :=
    ((continuous_posWeight n).comp continuous_neg).congr fun w ↦ (hneg_eq w).symm
  let W_pos : Set (deletedJoinThreeSphere n) := {z | 0 < posWeight z.1 ∧ 0 < negWeight z.1}
  have hW_pos_open : IsOpen W_pos :=
    (isOpen_lt continuous_const ((continuous_posWeight n).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (hcont_negWeight.comp continuous_subtype_val))
  have hcontP : Continuous (fun z : W_pos ↦ posRealization z.1 z.2.1) :=
    (continuousOn_posRealization n).comp
      (Continuous.subtype_mk continuous_subtype_val fun z ↦ z.2.1)
  have hcontN : Continuous (fun z : W_pos ↦ negRealization z.1 z.2.2) := by
    have hcontA : Continuous (fun z : W_pos ↦ deletedJoinAntipode z.1) :=
      Continuous.subtype_mk
        ((continuous_neg.comp (continuous_subtype_val.comp continuous_subtype_val)).congr
          fun z : W_pos ↦ (deletedJoinAntipode_val z.1).symm)
        (fun z ↦ (deletedJoinAntipode z.1).2)
    have hposA : ∀ z : W_pos, 0 < posWeight (deletedJoinAntipode z.1).1 := fun z ↦ by
      rw [deletedJoinAntipode_val, ← hneg_eq]; exact z.2.2
    have hcontP' : Continuous
        (fun z : W_pos ↦ posRealization (deletedJoinAntipode z.1) (hposA z)) :=
      (continuousOn_posRealization n).comp (Continuous.subtype_mk hcontA hposA)
    refine hcontP'.congr fun z ↦ ?_
    apply Subtype.ext; ext v
    rw [posRealization_apply, negRealization_apply, deletedJoinAntipode_val, hneg_eq]
    rfl
  let W_Z : Set (deletedJoinThreeSphere n) :=
    {z | ∃ h : z ∈ W_pos,
      posRealization z h.1 ∈ subdivOpenStar S τ₁ ∧ negRealization z h.2 ∈ subdivOpenStar S τ₂}
  have hW_Z_open : IsOpen W_Z := by
    have hsub : IsOpen {z : W_pos | posRealization z.1 z.2.1 ∈ subdivOpenStar S τ₁ ∧
        negRealization z.1 z.2.2 ∈ subdivOpenStar S τ₂} :=
      ((isOpen_subdivOpenStar S τ₁).preimage hcontP).inter
        ((isOpen_subdivOpenStar S τ₂).preimage hcontN)
    have hImg : W_Z = Subtype.val '' {z : W_pos | posRealization z.1 z.2.1 ∈ subdivOpenStar S τ₁ ∧
        negRealization z.1 z.2.2 ∈ subdivOpenStar S τ₂} := by
      ext z
      exact ⟨fun ⟨h, hx, hy⟩ ↦ ⟨⟨z, h⟩, ⟨hx, hy⟩, rfl⟩,
        fun ⟨⟨_, h⟩, ⟨hx, hy⟩, hzz⟩ ↦ hzz ▸ ⟨h, hx, hy⟩⟩
    rw [hImg]; exact hW_pos_open.isOpenMap_subtype_val _ hsub
  let Ω : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) :=
    {p | p.1.1 + w₁₀.1 ∈ U₁ ∧ p.1.2 + w₂₀.1 ∈ U₂ ∧ |p.2| < 1 / 2}
  have hΩ_open : IsOpen Ω :=
    (hU₁_open.preimage ((continuous_fst.comp continuous_fst).add continuous_const)).inter
      ((hU₂_open.preimage ((continuous_snd.comp continuous_fst).add continuous_const)).inter
        (isOpen_lt continuous_snd.abs continuous_const))
  have h0_Ω : ((0, 0), (0 : ℝ)) ∈ Ω :=
    ⟨by simp [w₁₀.2], by simp [w₂₀.2], by norm_num⟩
  let mkZ (p : Ω) : deletedJoinThreeSphere n :=
    mixToDeletedJoin (S.homeomorph (χ₁ ⟨p.1.1.1 + w₁₀.1, p.2.1⟩).1)
      (S.homeomorph (χ₂ ⟨p.1.1.2 + w₂₀.1, p.2.2.1⟩).1)
      (by rw [hsupp_τ₁, hsupp_τ₂]; exact hdisj) (1 / 2 + p.1.2)
      (by have := abs_lt.mp p.2.2.2; linarith) (by have := abs_lt.mp p.2.2.2; linarith)
  have hmkZ_mem : ∀ p : Ω, mkZ p ∈ W_Z := fun p ↦ by
    have hpos : 0 < posWeight (mkZ p).1 := by
      rw [posWeight_mixToDeletedJoin]; have := abs_lt.mp p.2.2.2; linarith
    have hneg : 0 < negWeight (mkZ p).1 := by
      rw [negWeight_mixToDeletedJoin]; have := abs_lt.mp p.2.2.2; linarith
    refine ⟨⟨hpos, hneg⟩, ?_, ?_⟩
    · rw [posRealization_mixToDeletedJoin]; exact mem_subdivOpenStar_of_support_eq S (χ₁ _).2
    · rw [negRealization_mixToDeletedJoin]; exact mem_subdivOpenStar_of_support_eq S (χ₂ _).2
  let invZ : W_Z → Ω := fun z ↦
    let h := z.2.choose
    let u₁ := χ₁.symm ⟨S.homeomorph.symm (posRealization z.1 h.1),
      support_symm_eq_of_mem_subdivOpenStar S hc₁ z.2.choose_spec.1⟩
    let u₂ := χ₂.symm ⟨S.homeomorph.symm (negRealization z.1 h.2),
      support_symm_eq_of_mem_subdivOpenStar S hc₂ z.2.choose_spec.2⟩
    ⟨((u₁.1 - w₁₀.1, u₂.1 - w₂₀.1), posWeight z.1.1 - 1 / 2),
      ⟨by simp [u₁.2], by simp [u₂.2], by
        have := posWeight_add_negWeight_eq_one z.1
        have := h.1; have := h.2; rw [abs_lt]; constructor <;> linarith⟩⟩
  have hcont_mkZ : Continuous (fun p : Ω ↦ (⟨mkZ p, hmkZ_mem p⟩ : W_Z)) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_pi fun q ↦ continuous_pi fun j ↦ ?_) _) _
    have hx_c : Continuous (fun p : Ω ↦
        (S.homeomorph (χ₁ ⟨p.1.1.1 + w₁₀.1, p.2.1⟩).1).1 ⟨q, j⟩) :=
      (continuous_apply ⟨q, j⟩).comp ((continuous_realization_coe (joinThree n)).comp
        (S.homeomorph.continuous.comp (continuous_subtype_val.comp (χ₁.continuous.comp
          (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).add
              continuous_const)
            fun p ↦ p.2.1)))))
    have hy_c : Continuous (fun p : Ω ↦
        (S.homeomorph (χ₂ ⟨p.1.1.2 + w₂₀.1, p.2.2.1⟩).1).1 ⟨q, j⟩) :=
      (continuous_apply ⟨q, j⟩).comp ((continuous_realization_coe (joinThree n)).comp
        (S.homeomorph.continuous.comp (continuous_subtype_val.comp (χ₂.continuous.comp
          (Continuous.subtype_mk
            ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).add
              continuous_const)
            fun p ↦ p.2.2.1)))))
    have ht_c : Continuous (fun p : Ω ↦ (1 / 2 : ℝ) + p.1.2) :=
      continuous_const.add (continuous_snd.comp continuous_subtype_val)
    exact ((ht_c.mul hx_c).sub (((continuous_const (y := (1 : ℝ))).sub ht_c).mul hy_c)).congr
      fun a ↦ (mixToDeletedJoin_apply _ _ _ _ _ _ q j).symm
  have hcont_invZ : Continuous invZ := by
    have hP : Continuous (fun z : W_Z ↦ posRealization z.1 z.2.choose.1) :=
      hcontP.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ z.2.choose)
    have hN : Continuous (fun z : W_Z ↦ negRealization z.1 z.2.choose.2) :=
      hcontN.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ z.2.choose)
    have hu₁ : Continuous (fun z : W_Z ↦
        (χ₁.symm ⟨S.homeomorph.symm (posRealization z.1 z.2.choose.1),
          support_symm_eq_of_mem_subdivOpenStar S hc₁ z.2.choose_spec.1⟩).1 - w₁₀.1) :=
      (continuous_subtype_val.comp (χ₁.symm.continuous.comp
        (Continuous.subtype_mk (S.homeomorph.symm.continuous.comp hP) _))).sub continuous_const
    have hu₂ : Continuous (fun z : W_Z ↦
        (χ₂.symm ⟨S.homeomorph.symm (negRealization z.1 z.2.choose.2),
          support_symm_eq_of_mem_subdivOpenStar S hc₂ z.2.choose_spec.2⟩).1 - w₂₀.1) :=
      (continuous_subtype_val.comp (χ₂.symm.continuous.comp
        (Continuous.subtype_mk (S.homeomorph.symm.continuous.comp hN) _))).sub continuous_const
    have ht : Continuous (fun z : W_Z ↦ posWeight z.1.1 - 1 / 2) :=
      ((continuous_posWeight n).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        continuous_const
    exact Continuous.subtype_mk ((hu₁.prodMk hu₂).prodMk ht) _
  let eChart : Ω ≃ₜ W_Z :=
    { toFun := fun p ↦ ⟨mkZ p, hmkZ_mem p⟩
      invFun := invZ
      left_inv := fun p ↦ by
        apply Subtype.ext; refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change (χ₁.symm ⟨S.homeomorph.symm (posRealization (mkZ p) _), _⟩).1 - w₁₀.1 = p.1.1.1
          have h1 : (⟨S.homeomorph.symm (posRealization (mkZ p) (hmkZ_mem p).choose.1),
              support_symm_eq_of_mem_subdivOpenStar S hc₁ (hmkZ_mem p).choose_spec.1⟩ :
              {a : S.complex.Realization | a.1.support = τ₁}) = χ₁ ⟨p.1.1.1 + w₁₀.1, p.2.1⟩ := by
            apply Subtype.ext
            change S.homeomorph.symm (posRealization (mkZ p) _) = (χ₁ ⟨p.1.1.1 + w₁₀.1, p.2.1⟩).1
            rw [posRealization_mixToDeletedJoin]
            exact S.homeomorph.symm_apply_apply _
          rw [h1, χ₁.symm_apply_apply]; exact add_sub_cancel_right _ _
        · change (χ₂.symm ⟨S.homeomorph.symm (negRealization (mkZ p) _), _⟩).1 - w₂₀.1 = p.1.1.2
          have h2 : (⟨S.homeomorph.symm (negRealization (mkZ p) (hmkZ_mem p).choose.2),
              support_symm_eq_of_mem_subdivOpenStar S hc₂ (hmkZ_mem p).choose_spec.2⟩ :
              {a : S.complex.Realization | a.1.support = τ₂}) = χ₂ ⟨p.1.1.2 + w₂₀.1, p.2.2.1⟩ := by
            apply Subtype.ext
            change S.homeomorph.symm (negRealization (mkZ p) _) = (χ₂ ⟨p.1.1.2 + w₂₀.1, p.2.2.1⟩).1
            rw [negRealization_mixToDeletedJoin]
            exact S.homeomorph.symm_apply_apply _
          rw [h2, χ₂.symm_apply_apply]; exact add_sub_cancel_right _ _
        · change posWeight (mkZ p).1 - 1 / 2 = p.1.2; rw [posWeight_mixToDeletedJoin]; ring
      right_inv := fun z ↦ by
        apply Subtype.ext; set h := z.2.choose
        have hx_eq : S.homeomorph (χ₁ ⟨(invZ z).1.1.1 + w₁₀.1, (invZ z).2.1⟩).1 =
            posRealization z.1 h.1 := by
          have h1 : (⟨(invZ z).1.1.1 + w₁₀.1, (invZ z).2.1⟩ : U₁) =
              χ₁.symm ⟨S.homeomorph.symm (posRealization z.1 h.1),
                support_symm_eq_of_mem_subdivOpenStar S hc₁ z.2.choose_spec.1⟩ :=
            Subtype.ext (sub_add_cancel _ _)
          rw [h1, congrArg Subtype.val (χ₁.apply_symm_apply _), S.homeomorph.apply_symm_apply]
        have hy_eq : S.homeomorph (χ₂ ⟨(invZ z).1.1.2 + w₂₀.1, (invZ z).2.2.1⟩).1 =
            negRealization z.1 h.2 := by
          have h2 : (⟨(invZ z).1.1.2 + w₂₀.1, (invZ z).2.2.1⟩ : U₂) =
              χ₂.symm ⟨S.homeomorph.symm (negRealization z.1 h.2),
                support_symm_eq_of_mem_subdivOpenStar S hc₂ z.2.choose_spec.2⟩ :=
            Subtype.ext (sub_add_cancel _ _)
          rw [h2, congrArg Subtype.val (χ₂.apply_symm_apply _), S.homeomorph.apply_symm_apply]
        have ht_eq : 1 / 2 + (invZ z).1.2 = posWeight z.1.1 := by dsimp [invZ]; ring
        have hback := mixToDeletedJoin_pos_neg z.1 h.1 h.2
        apply Subtype.ext; ext q j
        have hqj := congrArg (fun f : deletedJoinThreeSphere n ↦ f.1 q j) hback
        change (mkZ (invZ z)).1 q j = z.1.1 q j
        dsimp only [mkZ]
        rw [mixToDeletedJoin_apply, ht_eq, hx_eq, hy_eq]
        rw [mixToDeletedJoin_apply] at hqj
        exact hqj
      continuous_toFun := hcont_mkZ
      continuous_invFun := hcont_invZ }
  let Ω_E : Set (EuclideanSpace ℝ (Fin (2 * n + 1))) := (splitTripleEquiv n) ⁻¹' Ω
  have h0_Ω_E : (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) ∈ Ω_E := by
    change splitTripleEquiv n 0 ∈ Ω; rw [map_zero]; exact h0_Ω
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (hΩ_open.preimage (splitTripleEquiv n).continuous) 0 h0_Ω_E
  let χ : EuclideanSpace ℝ (Fin (2 * n + 1)) → deletedJoinThreeSphere n := fun v ↦
    if hv : v ∈ Ω_E then mkZ ⟨splitTripleEquiv n v, hv⟩
    else mixToDeletedJoin (S.homeomorph a₁₀) (S.homeomorph a₂₀) hdisj
      (1 / 2) (by norm_num) (by norm_num)
  have hχ_emb : Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) := by
    let incl : Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) δ → Ω := fun v ↦
      ⟨splitTripleEquiv n v.1, hδ_sub v.2⟩
    have hincl_emb : Topology.IsOpenEmbedding incl :=
      Topology.IsOpenEmbedding.of_comp (f := incl) (g := Subtype.val)
        hΩ_open.isOpenEmbedding_subtypeVal
        ((splitTripleEquiv n).toHomeomorph.isOpenEmbedding.comp
          Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
    have hdom : (Metric.ball 0 δ).domRestrict χ = Subtype.val ∘ eChart ∘ incl := by
      funext v; simp only [Set.domRestrict_apply, Function.comp_apply, χ, incl]
      rw [dite_eq_left (hδ_sub v.2)]; rfl
    rw [hdom]
    exact hW_Z_open.isOpenEmbedding_subtypeVal.comp (eChart.isOpenEmbedding.comp hincl_emb)
  refine ⟨δ, χ, hδ_pos, hχ_emb, ?_, ?_⟩
  · simp only [χ, h0_Ω_E, ↓reduceDIte]
    have h1 : (⟨(splitTripleEquiv n 0).1.1 + w₁₀.1, (h0_Ω_E).1⟩ : U₁) = w₁₀ :=
      Subtype.ext (by simp [map_zero])
    have h2 : (⟨(splitTripleEquiv n 0).1.2 + w₂₀.1, (h0_Ω_E).2.1⟩ : U₂) = w₂₀ :=
      Subtype.ext (by simp [map_zero])
    apply Subtype.ext; ext q j
    dsimp only [mkZ]
    rw [mixToDeletedJoin_apply, mixToDeletedJoin_apply, h1, h2,
      show (χ₁ w₁₀).1 = a₁₀ from congrArg Subtype.val (χ₁.apply_symm_apply _),
      show (χ₂ w₂₀).1 = a₂₀ from congrArg Subtype.val (χ₂.apply_symm_apply _)]
    simp [map_zero]
  · intro v hv; have hvΩ : v ∈ Ω_E := hδ_sub hv
    refine ⟨hvΩ.1, hvΩ.2.1, by have := abs_lt.mp hvΩ.2.2; linarith,
      by have := abs_lt.mp hvΩ.2.2; linarith,
      by rw [hsupp_τ₁, hsupp_τ₂]; exact hdisj, ?_⟩
    simp only [χ, hvΩ, ↓reduceDIte, mkZ]

private lemma local_linearHomotopy_at_zero {n : ℕ}
    {φ : (joinThree n).Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n (joinThree n) φ)
    {z₀ : deletedJoinThreeSphere n} (hz₀ : joinTestMap φ z₀ = 0) :
    ∃ (δ : ℝ) (χ : EuclideanSpace ℝ (Fin (2 * n + 1)) → deletedJoinThreeSphere n)
      (M : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)))
      (H : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) →
        EuclideanSpace ℝ (Fin (2 * n + 1))),
      0 < δ ∧
      Topology.IsOpenEmbedding ((Metric.ball 0 δ).domRestrict χ) ∧
      χ 0 = z₀ ∧
      ContinuousOn H (Set.univ ×ˢ Metric.ball 0 δ) ∧
      (∀ v ∈ Metric.ball 0 δ, H (0, v) = joinTestMap φ (χ v)) ∧
      (∀ v ∈ Metric.ball 0 δ, H (1, v) = M v) ∧
      (∀ t : unitInterval, ∀ v ∈ Metric.ball 0 δ, v ≠ 0 → H (t, v) ≠ 0) := by
  classical
  obtain ⟨hpos₀, hneg₀, hp₀, _, hφeq₀⟩ := (joinTestMap_eq_zero_iff φ z₀).mp hz₀
  set x₀ := posRealization z₀ hpos₀; set y₀ := negRealization z₀ hneg₀
  have hdisj₀ := disjoint_support_posRealization_negRealization z₀ hpos₀ hneg₀
  have hne₀ : x₀ ≠ y₀ := fun heq ↦ by
    obtain ⟨v, hv⟩ : x₀.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have hsum := Realization.sum_eq_one (joinThree n) x₀; rw [h0] at hsum; simp at hsum
    have hv' : v ∈ y₀.1.support := heq ▸ hv
    exact Finset.disjoint_left.mp hdisj₀ hv hv'
  obtain ⟨_, S, haff, _, _, hdouble⟩ := isGenericPLImmersion_iff.mp hφ
  obtain ⟨hcτ₁, hcτ₂, _, _, _, htrans⟩ := hdouble x₀ y₀ hne₀ hφeq₀
  set a₁₀ := S.homeomorph.symm x₀; set a₂₀ := S.homeomorph.symm y₀
  set τ₁ := a₁₀.1.support; set τ₂ := a₂₀.1.support
  let eτ₁ : Fin (n + 1) ≃ τ₁ := (Finset.equivFinOfCardEq hcτ₁).symm
  let eτ₂ : Fin (n + 1) ≃ τ₂ := (Finset.equivFinOfCardEq hcτ₂).symm
  obtain ⟨U₁, χ₁, hU₁_open, hχ₁_w, hχ₁_last⟩ :=
    openSimplexHomeomorph S.complex (support_mem S.complex a₁₀) eτ₁
  obtain ⟨U₂, χ₂, hU₂_open, hχ₂_w, hχ₂_last⟩ :=
    openSimplexHomeomorph S.complex (support_mem S.complex a₂₀) eτ₂
  have hdisj_a : Disjoint (S.homeomorph a₁₀).1.support (S.homeomorph a₂₀).1.support := by
    rwa [S.homeomorph.apply_symm_apply, S.homeomorph.apply_symm_apply]
  obtain ⟨δ, χ, hδ_pos, hχ_emb, hχ0_mix, hχ_ball⟩ :=
    deletedJoin_starChart S hcτ₁ hcτ₂ hdisj_a hU₁_open hU₂_open χ₁ χ₂
  let w₁₀ : U₁ := χ₁.symm ⟨a₁₀, rfl⟩; let w₂₀ : U₂ := χ₂.symm ⟨a₂₀, rfl⟩
  have hχ_zero : χ 0 = z₀ := by
    rw [hχ0_mix]; have hback := mixToDeletedJoin_pos_neg z₀ hpos₀ hneg₀
    apply Subtype.ext; ext q j
    have hqj := congrArg (fun f : deletedJoinThreeSphere n ↦ f.1 q j) hback
    rw [mixToDeletedJoin_apply, S.homeomorph.apply_symm_apply, S.homeomorph.apply_symm_apply]
    rw [mixToDeletedJoin_apply, hp₀] at hqj
    exact hqj
  let p₀ := φ x₀
  let L₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
      (fun i : Fin n ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ)
        (φ (S.vertexPos (eτ₁ i.castSucc).1) - φ (S.vertexPos (eτ₁ (Fin.last n)).1))) ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
      (fun i : Fin n ↦ LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ)
        (φ (S.vertexPos (eτ₂ i.castSucc).1) - φ (S.vertexPos (eτ₂ (Fin.last n)).1))) ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hL₁_ev : ∀ v : EuclideanSpace ℝ (Fin n), L₁ v = ∑ i : Fin n, v i •
      (φ (S.vertexPos (eτ₁ i.castSucc).1) - φ (S.vertexPos (eτ₁ (Fin.last n)).1)) := fun v ↦ by
    simp [L₁, LinearMap.lsum_apply]
  have hL₂_ev : ∀ v : EuclideanSpace ℝ (Fin n), L₂ v = ∑ i : Fin n, v i •
      (φ (S.vertexPos (eτ₂ i.castSucc).1) - φ (S.vertexPos (eτ₂ (Fin.last n)).1)) := fun v ↦ by
    simp [L₂, LinearMap.lsum_apply]
  have hφ₁ : ∀ (v₁ : EuclideanSpace ℝ (Fin n)) (hv₁ : v₁ + w₁₀.1 ∈ U₁),
      φ (S.homeomorph (χ₁ ⟨v₁ + w₁₀.1, hv₁⟩).1) = p₀ + L₁ v₁ := fun v₁ hv₁ ↦ by
    have h0 : φ x₀ = φ (S.vertexPos (eτ₁ (Fin.last n)).1) + L₁ w₁₀.1 := by
      have ha : x₀ = S.homeomorph (χ₁ w₁₀).1 := by
        rw [show (χ₁ w₁₀).1 = a₁₀ from congrArg Subtype.val (χ₁.apply_symm_apply _),
          S.homeomorph.apply_symm_apply]
      rw [ha, haff, affine_sum_in_chart eτ₁ (χ₁ w₁₀).2 (hχ₁_w w₁₀) (hχ₁_last w₁₀), hL₁_ev]
    rw [haff, affine_sum_in_chart eτ₁ (χ₁ ⟨v₁ + w₁₀.1, hv₁⟩).2 (hχ₁_w _) (hχ₁_last _),
      ← hL₁_ev, map_add, show p₀ = φ x₀ from rfl, h0]; abel
  have hφ₂ : ∀ (v₂ : EuclideanSpace ℝ (Fin n)) (hv₂ : v₂ + w₂₀.1 ∈ U₂),
      φ (S.homeomorph (χ₂ ⟨v₂ + w₂₀.1, hv₂⟩).1) = p₀ + L₂ v₂ := fun v₂ hv₂ ↦ by
    have h0 : φ y₀ = φ (S.vertexPos (eτ₂ (Fin.last n)).1) + L₂ w₂₀.1 := by
      have ha : y₀ = S.homeomorph (χ₂ w₂₀).1 := by
        rw [show (χ₂ w₂₀).1 = a₂₀ from congrArg Subtype.val (χ₂.apply_symm_apply _),
          S.homeomorph.apply_symm_apply]
      rw [ha, haff, affine_sum_in_chart eτ₂ (χ₂ w₂₀).2 (hχ₂_w w₂₀) (hχ₂_last w₂₀), hL₂_ev]
    rw [haff, affine_sum_in_chart eτ₂ (χ₂ ⟨v₂ + w₂₀.1, hv₂⟩).2 (hχ₂_w _) (hχ₂_last _),
      ← hL₂_ev, map_add, show p₀ = φ y₀ from hφeq₀, h0]; abel
  have hL_inj : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n), L₁ v₁ - L₂ v₂ = 0 → v₁ = 0 ∧ v₂ = 0 := by
    intro v₁ v₂ hdiff
    have hR₁ : LinearMap.range L₁ =
        vectorSpan ℝ (Set.range fun a : τ₁ ↦ φ (S.vertexPos a.1)) := by
      rw [← eτ₁.surjective.range_comp (fun a : τ₁ ↦ φ (S.vertexPos a.1))]
      exact range_directionLinear_eq_vectorSpan rfl (fun _ ↦ rfl)
    have hR₂ : LinearMap.range L₂ =
        vectorSpan ℝ (Set.range fun b : τ₂ ↦ φ (S.vertexPos b.1)) := by
      rw [← eτ₂.surjective.range_comp (fun b : τ₂ ↦ φ (S.vertexPos b.1))]
      exact range_directionLinear_eq_vectorSpan rfl (fun _ ↦ rfl)
    have hdim₁ : Module.finrank ℝ (LinearMap.range L₁) ≤ n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L₁
      rw [finrank_euclideanSpace_fin] at hrn; omega
    have hdim₂ : Module.finrank ℝ (LinearMap.range L₂) ≤ n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L₂
      rw [finrank_euclideanSpace_fin] at hrn; omega
    have hsup : LinearMap.range L₁ ⊔ LinearMap.range L₂ = ⊤ := by rw [hR₁, hR₂]; exact htrans
    have htop_dim : Module.finrank ℝ ↥(LinearMap.range L₁ ⊔ LinearMap.range L₂) = 2 * n := by
      rw [hsup, finrank_top, finrank_euclideanSpace_fin]
    have hsum_dim :=
      Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L₁) (LinearMap.range L₂)
    have hinf_bot : LinearMap.range L₁ ⊓ LinearMap.range L₂ = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hker₁ : LinearMap.ker L₁ = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L₁
      rw [finrank_euclideanSpace_fin] at hrn; exact Submodule.finrank_eq_zero.mp (by omega)
    have hker₂ : LinearMap.ker L₂ = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L₂
      rw [finrank_euclideanSpace_fin] at hrn; exact Submodule.finrank_eq_zero.mp (by omega)
    have heq : L₁ v₁ = L₂ v₂ := sub_eq_zero.mp hdiff
    have hmem : L₁ v₁ ∈ LinearMap.range L₁ ⊓ LinearMap.range L₂ := ⟨⟨v₁, rfl⟩, ⟨v₂, heq.symm⟩⟩
    rw [hinf_bot, Submodule.mem_bot] at hmem
    have h1 : v₁ ∈ LinearMap.ker L₁ := hmem; have h2 : v₂ ∈ LinearMap.ker L₂ := heq.symm.trans hmem
    rw [hker₁, Submodule.mem_bot] at h1; rw [hker₂, Submodule.mem_bot] at h2; exact ⟨h1, h2⟩
  let snocLin : EuclideanSpace ℝ (Fin (2 * n)) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    { toFun := fun q ↦ WithLp.toLp 2 (Fin.snoc q.1.ofLp q.2)
      map_add' := fun a b ↦ by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
      map_smul' := fun r a ↦ by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }
  let Mlin : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    { toFun := fun v ↦
        snocLin ((1 / 2 : ℝ) • (L₁ (splitTripleEquiv n v).1.1 - L₂ (splitTripleEquiv n v).1.2),
          2 * (splitTripleEquiv n v).2)
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1
        refine Prod.ext ?_ (by simp [mul_add])
        simp only [map_add, Prod.fst_add, Prod.snd_add, smul_sub, smul_add]; abel
      map_smul' := fun r x ↦ by
        rw [← map_smul]; congr 1
        refine Prod.ext ?_ (by
          simp only [map_smul, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_sub, RingHom.id_apply]; module }
  have hMlin_inj : Function.Injective Mlin := by
    rw [injective_iff_map_eq_zero]; intro v hv; set p := splitTripleEquiv n v
    have hu0 : p.2 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp (Fin.last (2 * n))) hv
      simp only [Mlin, snocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_last,
        PiLp.zero_apply] at this; linarith
    have hvec : (1 / 2 : ℝ) • (L₁ p.1.1 - L₂ p.1.2) = 0 := by
      ext i
      have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp i.castSucc) hv
      simpa [Mlin, snocLin] using this
    obtain ⟨hv₁, hv₂⟩ := hL_inj p.1.1 p.1.2 ((smul_eq_zero.mp hvec).resolve_left (by norm_num))
    exact (splitTripleEquiv n).injective (by rw [map_zero]; exact Prod.ext (Prod.ext hv₁ hv₂) hu0)
  let M : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (LinearEquiv.ofInjectiveEndo Mlin hMlin_inj).toContinuousLinearEquiv
  let H : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) := fun q ↦
    let s : ℝ := 1 - (q.1 : ℝ); let p := splitTripleEquiv n q.2
    snocLin ((1 / 2 + s * p.2) • (p₀ + L₁ p.1.1) - (1 / 2 - s * p.2) • (p₀ + L₂ p.1.2), 2 * p.2)
  have hH_cont : Continuous H := by
    have hs : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        1 - (q.1 : ℝ)) := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hp : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        splitTripleEquiv n q.2) := (splitTripleEquiv n).continuous.comp continuous_snd
    have hfst : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        (1 / 2 + (1 - (q.1 : ℝ)) * (splitTripleEquiv n q.2).2) •
          (p₀ + L₁ (splitTripleEquiv n q.2).1.1) -
        (1 / 2 - (1 - (q.1 : ℝ)) * (splitTripleEquiv n q.2).2) •
          (p₀ + L₂ (splitTripleEquiv n q.2).1.2)) :=
      ((continuous_const.add (hs.mul (continuous_snd.comp hp))).smul
        (continuous_const.add (L₁.continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_fst.comp hp))))).sub
      ((continuous_const.sub (hs.mul (continuous_snd.comp hp))).smul
        (continuous_const.add (L₂.continuous_of_finiteDimensional.comp
          (continuous_snd.comp (continuous_fst.comp hp)))))
    exact snocLin.continuous_of_finiteDimensional.comp
      (hfst.prodMk (continuous_const.mul (continuous_snd.comp hp)))
  refine ⟨δ, χ, M, H, hδ_pos, hχ_emb, hχ_zero, hH_cont.continuousOn, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hv₁, hv₂, ht0, ht1, hd, hχv⟩ := hχ_ball v hv
    set p := splitTripleEquiv n v
    set z := mixToDeletedJoin (S.homeomorph (χ₁ ⟨p.1.1 + w₁₀.1, hv₁⟩).1)
      (S.homeomorph (χ₂ ⟨p.1.2 + w₂₀.1, hv₂⟩).1) hd (1 / 2 + p.2) ht0 ht1
    rw [hχv]
    have hpos : 0 < posWeight z.1 := by rw [posWeight_mixToDeletedJoin]; exact ht0
    have hneg : 0 < negWeight z.1 := by rw [negWeight_mixToDeletedJoin]; linarith
    rw [joinTestMap_of_pos φ z hpos hneg, posWeight_mixToDeletedJoin, negWeight_mixToDeletedJoin,
      posRealization_mixToDeletedJoin, negRealization_mixToDeletedJoin,
      hφ₁ p.1.1 hv₁, hφ₂ p.1.2 hv₂]
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [H, snocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_last]
      ring
    · simp only [H, snocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Fin.snoc_castSucc, Set.Icc.coe_zero, sub_zero, one_mul]
      have h12 : (1 : ℝ) - (1 / 2 + p.2) = 1 / 2 - p.2 := by ring
      rw [h12]
  · intro v _
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [H, M, Mlin, snocLin, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.coe_ofInjectiveEndo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Fin.snoc_last]
    · simp only [H, M, Mlin, snocLin, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.coe_ofInjectiveEndo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Fin.snoc_castSucc, Set.Icc.coe_one, sub_self, zero_mul, add_zero, sub_zero]
      have hvec : (1 / 2 : ℝ) • (p₀ + L₁ (splitTripleEquiv n v).1.1) -
          (1 / 2 : ℝ) • (p₀ + L₂ (splitTripleEquiv n v).1.2) =
          (1 / 2 : ℝ) • (L₁ (splitTripleEquiv n v).1.1 - L₂ (splitTripleEquiv n v).1.2) := by
        simp only [smul_add, smul_sub]; abel
      rw [hvec]
  · intro t v _ hv0 hH0
    set p := splitTripleEquiv n v
    have hu0 : p.2 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp (Fin.last (2 * n))) hH0
      simp only [H, snocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_last,
        PiLp.zero_apply] at this; linarith
    have hvec : (1 / 2 : ℝ) • (L₁ p.1.1 - L₂ p.1.2) = 0 := by
      ext i
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp i.castSucc) hH0
      simp only [H, snocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_castSucc,
        PiLp.zero_apply] at hi
      change ((1 / 2 + (1 - (t : ℝ)) * p.2) • (p₀ + L₁ p.1.1) -
          (1 / 2 - (1 - (t : ℝ)) * p.2) • (p₀ + L₂ p.1.2)).ofLp i = 0 at hi
      have hsimp : (1 / 2 + (1 - (t : ℝ)) * p.2) • (p₀ + L₁ p.1.1) -
            (1 / 2 - (1 - (t : ℝ)) * p.2) • (p₀ + L₂ p.1.2) =
          (1 / 2 : ℝ) • (L₁ p.1.1 - L₂ p.1.2) := by
        rw [hu0, mul_zero, add_zero, sub_zero, smul_add, smul_add, smul_sub]; abel
      rwa [hsimp] at hi
    obtain ⟨hv₁, hv₂⟩ := hL_inj p.1.1 p.1.2 ((smul_eq_zero.mp hvec).resolve_left (by norm_num))
    exact hv0 ((splitTripleEquiv n).injective
      (by rw [map_zero]; exact Prod.ext (Prod.ext hv₁ hv₂) hu0))

end LocalCharts

/-! ### 4. Van Kampen--Flores double-point parity and non-embeddability for `[3]^{*(n+1)}` -/

section MainTheorems

/-- **Van Kampen--Flores double-point parity (`ZMod 2` form)** for `[3]^{*(n+1)}`: for every
`n ≥ 1` and every generic PL immersion
`φ : |[3]^{*(n+1)}| → EuclideanSpace ℝ (Fin (2 * n))`,
the van Kampen double-point sum over unordered pairs of disjoint `n`-simplices is `1` modulo `2`. -/
theorem vanKampenDoublePointSum_indexedJoinThree_zmod2 {n : ℕ} (hn : 1 ≤ n)
    {φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) φ) :
    (vanKampenDoublePointSum n (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) φ : ZMod 2) =
      1 := by
  classical
  let K := joinThree n
  let P := disjointNSimplexPairs n K
  have hP_rep : ∀ p : P, ∃ s₁ s₂ : Finset (Σ _ : Fin (n + 1), Fin 3),
      s(s₁, s₂) = p.1 ∧ s₁ ∈ K ∧ s₂ ∈ K ∧ s₁.card = n + 1 ∧ s₂.card = n + 1 ∧ Disjoint s₁ s₂ := by
    intro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ s₁ s₂ =>
      obtain ⟨hs₁, hs₂, hc₁, hc₂, hd⟩ := mem_disjointNSimplexPairs_mk.mp hp
      exact ⟨s₁, s₂, rfl, hs₁, hs₂, hc₁, hc₂, hd⟩
  let rep₁ (p : P) : Finset (Σ _ : Fin (n + 1), Fin 3) := (hP_rep p).choose
  let rep₂ (p : P) : Finset (Σ _ : Fin (n + 1), Fin 3) := (hP_rep p).choose_spec.choose
  have hrep_spec (p : P) : s(rep₁ p, rep₂ p) = p.1 ∧ rep₁ p ∈ K ∧ rep₂ p ∈ K ∧
      (rep₁ p).card = n + 1 ∧ (rep₂ p).card = n + 1 ∧ Disjoint (rep₁ p) (rep₂ p) :=
    (hP_rep p).choose_spec.choose_spec
  have hfin_dp : ∀ p : P, (doublePointSet φ (rep₁ p) (rep₂ p)).Finite := fun p ↦ by
    obtain ⟨_, hs₁, hs₂, hc₁, hc₂, hd⟩ := hrep_spec p
    exact finite_doublePointSet_of_isGenericPLImmersion hφ hs₁ hs₂ hc₁ hc₂ hd
  let halfPair (p : P) (xy : {q // q ∈ (hfin_dp p).toFinset}) : deletedJoinThreeSphere n :=
    have hmem := mem_doublePointSet.mp ((hfin_dp p).mem_toFinset.mp xy.2)
    mixToDeletedJoin xy.1.1 xy.1.2 ((hrep_spec p).2.2.2.2.2.mono hmem.1 hmem.2.1)
      (1 / 2) (by norm_num) (by norm_num)
  let zBlock (p : P) : Finset (deletedJoinThreeSphere n) :=
    (hfin_dp p).toFinset.attach.image (halfPair p)
  let Z₀ : Finset (deletedJoinThreeSphere n) := Finset.univ.biUnion zBlock
  have hzBlock_prop : ∀ (p : P) (z : deletedJoinThreeSphere n), z ∈ zBlock p →
      joinTestMap φ z = 0 ∧
      ∃ (hpos : 0 < posWeight z.1) (hneg : 0 < negWeight z.1),
        (posRealization z hpos).1.support = rep₁ p ∧
        (negRealization z hneg).1.support = rep₂ p := by
    intro p z hz
    obtain ⟨⟨⟨x, y⟩, hxy_fin⟩, _, rfl⟩ := Finset.mem_image.mp hz
    have hxy : (x, y) ∈ doublePointSet φ (rep₁ p) (rep₂ p) := (hfin_dp p).mem_toFinset.mp hxy_fin
    obtain ⟨_, _, _, hc₁, hc₂, hd⟩ := hrep_spec p
    obtain ⟨hsx, hsy⟩ :=
      support_eq_of_mem_doublePointSet_of_isGenericPLImmersion hφ hc₁ hc₂ hd hxy
    have hp : posWeight (halfPair p ⟨(x, y), hxy_fin⟩).1 = 1 / 2 := posWeight_mixToDeletedJoin ..
    have hnw : negWeight (halfPair p ⟨(x, y), hxy_fin⟩).1 = 1 / 2 := by
      rw [negWeight_mixToDeletedJoin]; norm_num
    have hpos : 0 < posWeight (halfPair p ⟨(x, y), hxy_fin⟩).1 := by linarith
    have hneg : 0 < negWeight (halfPair p ⟨(x, y), hxy_fin⟩).1 := by linarith
    refine ⟨(joinTestMap_eq_zero_iff φ _).mpr ⟨hpos, hneg, hp, hnw, ?_⟩, hpos, hneg, ?_, ?_⟩
    · rw [posRealization_mixToDeletedJoin, negRealization_mixToDeletedJoin]
      exact (mem_doublePointSet.mp hxy).2.2
    · rw [posRealization_mixToDeletedJoin]; exact hsx
    · rw [negRealization_mixToDeletedJoin]; exact hsy
  have hzBlock_card : ∀ p : P, (zBlock p).card = doublePointCount φ (rep₁ p) (rep₂ p) := fun p ↦ by
    have hinj : Set.InjOn (halfPair p) ((hfin_dp p).toFinset.attach : Set _) := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ _ ⟨⟨x₂, y₂⟩, h₂⟩ _ heq
      set z₁ := halfPair p ⟨(x₁, y₁), h₁⟩; set z₂ := halfPair p ⟨(x₂, y₂), h₂⟩
      have hp₁ : 0 < posWeight z₁.1 := by rw [posWeight_mixToDeletedJoin]; norm_num
      have hp₂ : 0 < posWeight z₂.1 := by rw [posWeight_mixToDeletedJoin]; norm_num
      have hn₁ : 0 < negWeight z₁.1 := by rw [negWeight_mixToDeletedJoin]; norm_num
      have hn₂ : 0 < negWeight z₂.1 := by rw [negWeight_mixToDeletedJoin]; norm_num
      have hx : x₁ = x₂ := by
        have hx1 : posRealization z₁ hp₁ = x₁ := posRealization_mixToDeletedJoin ..
        have hx2 : posRealization z₂ hp₂ = x₂ := posRealization_mixToDeletedJoin ..
        rw [← hx1, ← hx2]; apply Subtype.ext; ext v
        rw [posRealization_apply, posRealization_apply, heq]
      have hy : y₁ = y₂ := by
        have hy1 : negRealization z₁ hn₁ = y₁ := negRealization_mixToDeletedJoin ..
        have hy2 : negRealization z₂ hn₂ = y₂ := negRealization_mixToDeletedJoin ..
        rw [← hy1, ← hy2]; apply Subtype.ext; ext v
        rw [negRealization_apply, negRealization_apply, heq]
      exact Subtype.ext (Prod.ext hx hy)
    rw [show (zBlock p).card = ((hfin_dp p).toFinset.attach).card from
        Finset.card_image_of_injOn hinj,
      Finset.card_attach, doublePointCount_def, Set.ncard_eq_toFinset_card _ (hfin_dp p)]
  have hzBlock_disj : Set.PairwiseDisjoint (Finset.univ : Finset P) zBlock := by
    intro p _ q _ hpq; refine Finset.disjoint_left.mpr fun z hzp hzq ↦ hpq ?_
    obtain ⟨_, _, _, hs₁, hs₂⟩ := hzBlock_prop p z hzp
    obtain ⟨_, _, _, ht₁, ht₂⟩ := hzBlock_prop q z hzq
    exact Subtype.ext ((hrep_spec p).1.symm.trans
      (by rw [hs₁.symm.trans ht₁, hs₂.symm.trans ht₂]; exact (hrep_spec q).1))
  have hZ₀_card : Z₀.card = vanKampenDoublePointSum n K φ := by
    rw [Finset.card_biUnion hzBlock_disj, vanKampenDoublePointSum_def]
    calc ∑ p : P, (zBlock p).card
        = ∑ p : P, doublePointCount φ (rep₁ p) (rep₂ p) :=
          Finset.sum_congr rfl fun p _ ↦ hzBlock_card p
      _ = ∑ p : P, Sym2.lift ⟨doublePointCount φ, fun s s' ↦ doublePointCount_comm φ s' s⟩ p.1 :=
          Finset.sum_congr rfl fun p _ ↦ by rw [← (hrep_spec p).1, Sym2.lift_mk]
      _ = ∑ p ∈ P, Sym2.lift ⟨doublePointCount φ, fun s s' ↦ doublePointCount_comm φ s' s⟩ p :=
          Finset.sum_coe_sort P _
  have hZ₀_zero : ∀ z ∈ Z₀, joinTestMap φ z = 0 := fun z hz ↦ by
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz; exact (hzBlock_prop p z hzp).1
  have hZ₀_asym : ∀ z ∈ Z₀, deletedJoinAntipode z ∉ Z₀ := fun z hz hneg_z ↦ by
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨q, _, hzq⟩ := Finset.mem_biUnion.mp hneg_z
    obtain ⟨_, hpos₁, hneg₁, hs₁, hs₂⟩ := hzBlock_prop p z hzp
    obtain ⟨_, hpos₂, hneg₂, ht₁, ht₂⟩ := hzBlock_prop q (deletedJoinAntipode z) hzq
    have hneg_eq : ∀ w : Fin (n + 1) → Fin 3 → ℝ, negWeight w = posWeight (-w) := fun w ↦ by
      simpa using (negWeight_neg (n := n) (-w))
    have hswap1 : rep₁ q = rep₂ p := by
      have heq : posRealization (deletedJoinAntipode z) hpos₂ = negRealization z hneg₁ := by
        apply Subtype.ext; ext v
        rw [posRealization_apply, negRealization_apply, deletedJoinAntipode_val, hneg_eq]
        rfl
      rw [← ht₁, heq, hs₂]
    have hswap2 : rep₂ q = rep₁ p := by
      have heq : negRealization (deletedJoinAntipode z) hneg₂ = posRealization z hpos₁ := by
        apply Subtype.ext; ext v
        rw [negRealization_apply, posRealization_apply, deletedJoinAntipode_val, negWeight_neg]
        simp
      rw [← ht₂, heq, hs₁]
    have hpq : p = q := Subtype.ext <| by
      rw [← (hrep_spec p).1, ← (hrep_spec q).1, hswap1, hswap2, Sym2.eq_swap]
    subst hpq
    have hpos_card : 0 < (rep₁ p).card := by rw [(hrep_spec p).2.2.2.1]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_card
    exact Finset.disjoint_left.mp (hrep_spec p).2.2.2.2.2 hv (hswap1 ▸ hv)
  have hZ₀_cover : ∀ z, joinTestMap φ z = 0 → z ∈ Z₀ ∨ deletedJoinAntipode z ∈ Z₀ := fun z hz ↦ by
    obtain ⟨hpos, hneg, hp, _, hφeq⟩ := (joinTestMap_eq_zero_iff φ z).mp hz
    set x := posRealization z hpos; set y := negRealization z hneg
    have hdisj := disjoint_support_posRealization_negRealization z hpos hneg
    have hne : x ≠ y := fun heq ↦ by
      obtain ⟨v, hv⟩ : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
        have hsum := Realization.sum_eq_one K x; rw [h0] at hsum; simp at hsum
      have hv' : v ∈ y.1.support := heq ▸ hv
      exact Finset.disjoint_left.mp hdisj hv hv'
    obtain ⟨_, _, _, _, _, hdouble⟩ := isGenericPLImmersion_iff.mp hφ
    obtain ⟨_, _, hc₁, hc₂, _, _⟩ := hdouble x y hne hφeq
    let p : P := ⟨s(x.1.support, y.1.support),
      mem_disjointNSimplexPairs_mk.mpr ⟨support_mem K x, support_mem K y, hc₁, hc₂, hdisj⟩⟩
    have hback_half : mixToDeletedJoin x y hdisj (1 / 2) (by norm_num) (by norm_num) = z := by
      have h := mixToDeletedJoin_pos_neg z hpos hneg
      apply Subtype.ext; ext q j
      have hqj := congrArg (fun f : deletedJoinThreeSphere n ↦ f.1 q j) h
      rw [mixToDeletedJoin_apply]
      rw [mixToDeletedJoin_apply, hp] at hqj
      exact hqj
    rcases Sym2.eq_iff.mp (hrep_spec p).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      refine ⟨⟨(x, y), (hfin_dp p).mem_toFinset.mpr
          (mem_doublePointSet.mpr ⟨h1.symm.subset, h2.symm.subset, hφeq⟩)⟩,
        Finset.mem_attach _ _, hback_half⟩
    · right
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      refine ⟨⟨(y, x), (hfin_dp p).mem_toFinset.mpr
          (mem_doublePointSet.mpr ⟨h1.symm.subset, h2.symm.subset, hφeq.symm⟩)⟩,
        Finset.mem_attach _ _, ?_⟩
      change mixToDeletedJoin y x _ (1 / 2) _ _ = _
      rw [mixToDeletedJoin_half_swap x y hdisj, hback_half]
  rw [← hZ₀_card]
  exact card_antipodalZeroPairs_zmod2_eq_one_of_localLinearHomotopy
    (ι := deletedJoinAntipode) (deletedJoinThreeHomeomorphSphereModel n)
    (fun z ↦ by
      have hneg_mem : -z.1 ∈ deletedJoinThreeSphere n := by
        rw [← deletedJoinAntipode_val]; exact (deletedJoinAntipode z).2
      have heq : deletedJoinAntipode z = ⟨-z.1, hneg_mem⟩ := Subtype.ext (deletedJoinAntipode_val z)
      rw [heq]; exact deletedJoinThreeHomeomorphSphereModel_neg n z hneg_mem)
    (continuous_joinTestMap hφ.continuous) (joinTestMap_antipode φ)
    Z₀ hZ₀_zero hZ₀_asym hZ₀_cover
    (fun z₀ hz₀ ↦ local_linearHomotopy_at_zero hφ (hZ₀_zero z₀ hz₀))

/-- **Van Kampen--Flores double-point parity (`Odd` form)** for `[3]^{*(n+1)}`: for every `n ≥ 1`
and every generic PL immersion `φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
EuclideanSpace ℝ (Fin (2 * n))`, `vanKampenDoublePointSum n _ φ` is odd. -/
theorem odd_vanKampenDoublePointSum_indexedJoinThree {n : ℕ} (hn : 1 ≤ n)
    {φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n))}
    (hφ : IsGenericPLImmersion n (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) φ) :
    Odd (vanKampenDoublePointSum n (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) φ) := by
  have hz := vanKampenDoublePointSum_indexedJoinThree_zmod2 hn hφ
  rw [Nat.odd_iff]
  simpa [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz

private lemma exists_pos_sep_pair {ι : Type*} [Finite ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [NormedAddCommGroup E]
    {f : K.Realization → E} (hf : Topology.IsEmbedding f)
    {s s' : Finset ι} (hdisj : Disjoint s s') :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : K.Realization, x.1.support ⊆ s → y.1.support ⊆ s' → δ ≤ ‖f x - f y‖ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hcomp : ∀ t : Finset ι, IsCompact {x : K.Realization | x.1.support ⊆ t} := fun t ↦ by
    have hcl : IsClosed {x : K.Realization | x.1.support ⊆ t} := by
      have heq : {x : K.Realization | x.1.support ⊆ t} =
          ⋂ i ∈ tᶜ, {x : K.Realization | x.1 i = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_compl, Finset.subset_iff,
          Finsupp.mem_support_iff]
        exact ⟨fun h i hi ↦ by_contra fun hx ↦ hi (h hx),
          fun h i hi ↦ by_contra fun ht ↦ hi (h i ht)⟩
      rw [heq]
      exact isClosed_biInter fun i _ ↦ isClosed_eq
        ((continuous_apply i).comp K.continuous_realization_coe) continuous_const
    exact hcl.isCompact
  have hK1 : IsCompact (f '' {x : K.Realization | x.1.support ⊆ s}) :=
    (hcomp s).image hf.continuous
  have hK2 : IsCompact (f '' {y : K.Realization | y.1.support ⊆ s'}) :=
    (hcomp s').image hf.continuous
  have hdisj_img : Disjoint (f '' {x : K.Realization | x.1.support ⊆ s})
      (f '' {y : K.Realization | y.1.support ⊆ s'}) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hxs, rfl⟩ ⟨y, hys', hfy⟩
    have hxy : x = y := hf.injective hfy.symm
    obtain ⟨v, hv⟩ : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have hsum := Realization.sum_eq_one K x; rw [h0] at hsum; simp at hsum
    exact Finset.disjoint_left.mp hdisj (hxs hv) (hys' (hxy ▸ hv))
  by_cases h1 : (f '' {x : K.Realization | x.1.support ⊆ s}).Nonempty
  · by_cases h2 : (f '' {y : K.Realization | y.1.support ⊆ s'}).Nonempty
    · obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmin⟩ :=
        (hK1.prod hK2).exists_isMinOn (h1.prod h2) continuous_dist.continuousOn
      have hpq : p ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj_img hp (heq ▸ hq)
      exact ⟨dist p q, dist_pos.mpr hpq, fun x y hxs hys' ↦ by
        have hm := hmin (a := (f x, f y)) ⟨⟨x, hxs, rfl⟩, ⟨y, hys', rfl⟩⟩
        simpa [dist_eq_norm] using hm⟩
    · exact ⟨1, zero_lt_one, fun _ y _ hys' ↦ (h2 ⟨f y, y, hys', rfl⟩).elim⟩
  · exact ⟨1, zero_lt_one, fun x _ hxs _ ↦ (h1 ⟨f x, x, hxs, rfl⟩).elim⟩

/-- **Van Kampen--Flores non-embeddability theorem** for `[3]^{*(n+1)}`: for every `n ≥ 1`, there
exists no topological embedding
`f : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →`
`EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem not_exists_isEmbedding_indexedJoinThree {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ f : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)), Topology.IsEmbedding f := by
  classical
  rintro ⟨f, hf⟩
  let K := joinThree n
  let pairs := disjointNSimplexPairs n K
  have hsep : ∀ p : pairs, ∃ δ : ℝ, 0 < δ ∧
      ∀ s s' : Finset (Σ _ : Fin (n + 1), Fin 3), s(s, s') = p.1 →
        ∀ x y : K.Realization, x.1.support ⊆ s → y.1.support ⊆ s' → δ ≤ ‖f x - f y‖ := by
    intro p
    induction h : p.1 using Sym2.ind with
    | _ s₀ s₀' =>
      have hp' := mem_disjointNSimplexPairs_mk.mp (h ▸ p.2)
      obtain ⟨δ, hδ, hdist⟩ := exists_pos_sep_pair hf hp'.2.2.2.2
      refine ⟨δ, hδ, fun s s' hss x y hxs hys' ↦ ?_⟩
      rcases Sym2.eq_iff.mp hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdist x y hxs hys'
      · rw [norm_sub_rev]; exact hdist y x hys' hxs
  choose δp hδp_pos hδp_sep using hsep
  let δ : ℝ := Finset.inf' (Finset.univ.image δp ∪ {1}) (by simp) id
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr; exact hδp_pos p
    · rw [Finset.mem_singleton.mp hr]; exact zero_lt_one
  let eOrd : (Σ _ : Fin (n + 1), Fin 3) ≃ Fin ((n + 1) * 3) :=
    (Equiv.sigmaEquivProd (Fin (n + 1)) (Fin 3)).trans finProdFinEquiv
  let _linOrd : LinearOrder (Σ _ : Fin (n + 1), Fin 3) := LinearOrder.lift' eOrd eOrd.injective
  obtain ⟨φ, hφ, hnear⟩ := exists_isGenericPLImmersion_near hn
    (fun s hs ↦ card_face_le_joinThree hs) hf.continuous (half_pos hδ_pos)
  have hsum_zero : vanKampenDoublePointSum n K φ = 0 := by
    rw [vanKampenDoublePointSum_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    induction p using Sym2.ind with
    | _ s s' =>
      rw [Sym2.lift_mk]; change doublePointCount φ s s' = 0; rw [doublePointCount_def]
      have hδ_le : δ ≤ δp ⟨s(s, s'), hp⟩ :=
        Finset.inf'_le id (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hempty : doublePointSet φ s s' = ∅ := by
        ext ⟨x, y⟩; simp only [mem_doublePointSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hy, hφeq⟩
        have htri : ‖f x - f y‖ ≤ ‖φ x - f x‖ + ‖φ y - f y‖ := by
          rw [show f x - f y = -(φ x - f x) + (φ y - f y) by rw [hφeq]; abel]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith [hδ_le.trans (hδp_sep ⟨s(s, s'), hp⟩ s s' rfl x y hx hy), hnear x, hnear y]
      rw [hempty, Set.ncard_empty]
  have hodd := odd_vanKampenDoublePointSum_indexedJoinThree hn hφ
  rw [hsum_zero] at hodd
  exact Nat.not_odd_zero hodd

end MainTheorems

end AlgebraicTopology

end
