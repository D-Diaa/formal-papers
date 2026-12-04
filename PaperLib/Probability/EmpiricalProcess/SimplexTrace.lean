module

public import PaperLib.Probability.EmpiricalProcess.Halfspace
public import PaperLib.Probability.EmpiricalProcess.SimplexHitting

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# LP Vertex Pivot and Polynomial Tuple-Trace Bounds for Simplex Boxes

Combinatorial complexity theory for simplex box-hitting classes on `EuclideanSpace ℝ (Fin d)`:

1. **Elementary LP Vertex Pivot Lemma (`exists_vertex_maximizing_linear`)**: every linear
   functional $g \in V^*$ on a nonempty bounded polytope $P = \{u \in V : \forall i \in I,\,
   f_i(u) \le b_i\}$ in a finite-dimensional real vector space $V$ attains its maximum at a unique
   vertex cut out by a spanning active basis $B \subseteq I$ of cardinality
   $|B| = \dim_{\mathbb{R}} V$.
2. **Hahn–Banach dualization of simplex-box hitting**: applying the Hahn–Banach separation
   theorem to the closed convex feasibility set $\{(c, r) \in \mathbb{R}^d \times [0, \infty) :
   y \in \mathrm{simplexHittingSet}\, d\, (\mathrm{linftyCoordBox}\, c\, r)\}$ and maximizing over
   the signed $\ell_1$-simplex polytope isolates a finite list of at most
   $M_d = 2^d (d + 1) \binom{2d + 3}{d}$ dual affine inequalities characterizing
   $y \in \mathrm{simplexHittingSet}\, d\, (\mathrm{linftyCoordBox}\, c\, r)$.
3. **Polynomial tuple-trace bounds**: intersecting halfspace traces in the $(d + 2)$-dimensional
   dual space yields $|(\mathrm{simplexAllBoxHits}\, d)|_Z| \le (k M_d + 1)^{d + 3}$ and
   $|(\mathrm{rationalSimplexBoxHits}\, d)|_Z| \le (k M_d + 1)^{d + 3}$ for every $k$-tuple
   $Z : \mathrm{Fin}\, k \to (\mathrm{Fin}(d + 1) \to \mathbb{R}^d)$.

## Main declarations

- `ProbabilityTheory.exists_vertex_maximizing_linear`: finite-dimensional polytope LP vertex pivot
  theorem.
- `ProbabilityTheory.card_tupleTrace_simplexAllBoxHits_le`,
  `ProbabilityTheory.card_tupleTrace_rationalSimplexBoxHits_le`: polynomial tuple-trace bounds for
  simplex box-hitting classes.
-/

@[expose] public section
noncomputable section

open Real Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Elementary LP Vertex Pivot Lemma -/

section LPVertexPivot

private lemma exists_minimal_spanning_finset {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : ι → M) (S : Finset ι)
    (hspan : Submodule.span ℝ (f '' (S : Set ι)) = ⊤) :
    ∃ B ⊆ S, B.card = Module.finrank ℝ M ∧ LinearIndependent ℝ (fun j : B ↦ f j) := by
  classical
  let ℬ : Finset (Finset ι) :=
    S.powerset.filter fun B ↦ LinearIndepOn ℝ f (B : Set ι)
  have h_empty : (∅ : Finset ι) ∈ ℬ := by
    simp only [ℬ, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      Finset.coe_empty, true_and]
    exact linearIndepOn_empty ℝ f
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image ℬ Finset.card ⟨∅, h_empty⟩
  obtain ⟨hBS, hB_li⟩ := by
    simpa only [ℬ, Finset.mem_filter, Finset.mem_powerset] using hB_mem
  have hS_sub_span : ∀ i ∈ S, f i ∈ Submodule.span ℝ (Set.range fun j : B ↦ f j) := fun i hiS ↦ by
    by_contra hnot
    have hiB : i ∉ B := fun hiB ↦
      hnot (Submodule.subset_span ⟨⟨i, hiB⟩, rfl⟩)
    have hli_ins : LinearIndepOn ℝ f ((insert i B : Finset ι) : Set ι) := by
      rw [Finset.coe_insert]
      refine LinearIndepOn.insert' hB_li fun r hr ↦ ?_
      by_contra hr0
      have hspan_range : Submodule.span ℝ (f '' (B : Set ι)) =
          Submodule.span ℝ (Set.range fun j : B ↦ f j) := by
        congr 1; exact Set.image_eq_range f (B : Set ι)
      have hfi_mem : f i ∈ Submodule.span ℝ (Set.range fun j : B ↦ f j) := by
        rw [← hspan_range]
        simpa [hr0] using Submodule.smul_mem _ r⁻¹ hr
      exact hnot hfi_mem
    have hins_mem : insert i B ∈ ℬ := by
      simp only [ℬ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hiS, hBS⟩, hli_ins⟩
    have hle := hB_max (insert i B) hins_mem
    rw [Finset.card_insert_of_notMem hiB] at hle
    omega
  have hB_span : Submodule.span ℝ (Set.range fun j : B ↦ f j) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hiS, rfl⟩
    exact hS_sub_span i hiS
  have hli_type : LinearIndependent ℝ (fun j : B ↦ f j) := hB_li
  have hcard : B.card = Module.finrank ℝ M := by
    calc B.card = Fintype.card B := (Fintype.card_coe B).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : B ↦ f j)) :=
          (finrank_span_eq_card hli_type).symm
      _ = Module.finrank ℝ (⊤ : Submodule ℝ M) := by rw [hB_span]
      _ = Module.finrank ℝ M := finrank_top ℝ M
  exact ⟨B, hBS, hcard, hli_type⟩

private lemma exists_dualCoannihilator_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Φ : Submodule ℝ (Module.Dual ℝ V)} (hΦ : Φ < ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ φ ∈ Φ, φ v = 0 := by
  have hlt : Module.finrank ℝ Φ < Module.finrank ℝ (Module.Dual ℝ V) :=
    Submodule.finrank_lt hΦ.ne
  rw [Subspace.dual_finrank_eq] at hlt
  have hadd := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  have hpos : 0 < Module.finrank ℝ Φ.dualCoannihilator := by omega
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  exact ⟨v, hv0, (Submodule.mem_dualCoannihilator v).mp hv_mem⟩

private lemma eq_of_spanning_dual_eq {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : ι → (V →ₗ[ℝ] ℝ)}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u₁ u₂ : V}
    (heq : ∀ i : ι, f i u₁ = f i u₂) : u₁ = u₂ := by
  by_contra hne
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmem : u₁ - u₂ ∈ (⊤ : Submodule ℝ (Module.Dual ℝ V)).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ _
    have hφ : φ ∈ Submodule.span ℝ (Set.range f) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ by
      subst hi; simp [heq i]) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun a _ _ hx ↦ by simp [hx]) hφ
  have hadd := Subspace.finrank_add_finrank_dualCoannihilator_eq (⊤ : Submodule ℝ (Module.Dual ℝ V))
  rw [finrank_top ℝ (Module.Dual ℝ V), Subspace.dual_finrank_eq] at hadd
  have hfin0 :
      Module.finrank ℝ (⊤ : Submodule ℝ (Module.Dual ℝ V)).dualCoannihilator = 0 := by
    omega
  have hbot : (⊤ : Submodule ℝ (Module.Dual ℝ V)).dualCoannihilator = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  rw [hbot] at hmem
  exact hsub hmem

/-- **Elementary LP Vertex Pivot Lemma**: if $P = \{u \in V : \forall i \in I,\, f_i(u) \le b_i\}$
is a nonempty bounded polytope in a finite-dimensional real vector space $V$ and $g \in V^*$, then
some subset $B \subseteq I$ of cardinality $|B| = \dim V$ cuts out a unique maximizing vertex
$u^* \in P$ ($f_i(u^*) = b_i$ for $i \in B$) satisfying $\forall u \in P,\, g(u) \le g(u^*)$. -/
theorem exists_vertex_maximizing_linear {I V : Type*} [Finite I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : I → (V →ₗ[ℝ] ℝ)) (b : I → ℝ) {P : Set V}
    (hP_def : P = {u : V | ∀ i : I, f i u ≤ b i})
    (hP_ne : P.Nonempty) (hP_bdd : Bornology.IsBounded P) (g : V →ₗ[ℝ] ℝ) :
    ∃ (B : Finset I) (u : V),
      B.card = Module.finrank ℝ V ∧ u ∈ P ∧ (∀ i ∈ B, f i u = b i) ∧
      (∀ u' ∈ P, (∀ i ∈ B, f i u' = b i) → u' = u) ∧
      (∀ u' ∈ P, g u' ≤ g u) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hP_cl : IsClosed P := by
    rw [hP_def]
    have heq : {u : V | ∀ i : I, f i u ≤ b i} = ⋂ i : I, {u : V | f i u ≤ b i} := by
      ext u; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (LinearMap.continuous_of_finiteDimensional (f i)) continuous_const
  have hP_comp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hP_cl hP_bdd
  have hg_cont : Continuous g := LinearMap.continuous_of_finiteDimensional g
  obtain ⟨uMax, huMax_mem, huMax_is⟩ := hP_comp.exists_isMaxOn hP_ne hg_cont.continuousOn
  let M_max : ℝ := g uMax
  let K_face : Set V := {u ∈ P | g u = M_max}
  have hK_ne : K_face.Nonempty := ⟨uMax, huMax_mem, rfl⟩
  let active : V → Finset I := fun u ↦ Finset.univ.filter fun i ↦ f i u = b i
  let 𝒜 : Finset (Finset I) := Finset.univ.filter fun A : Finset I ↦ ∃ u ∈ K_face, active u = A
  have h𝒜_ne : 𝒜.Nonempty := by
    obtain ⟨u0, hu0⟩ := hK_ne
    exact ⟨active u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0, hu0, rfl⟩⟩
  obtain ⟨A_best, hA_best_mem, hA_best_max⟩ := Finset.exists_max_image 𝒜 Finset.card h𝒜_ne
  obtain ⟨u, ⟨huP, hug⟩, hu_act⟩ := (Finset.mem_filter.mp hA_best_mem).2
  have hP_le : ∀ w ∈ P, ∀ i : I, f i w ≤ b i := fun w hw ↦ by
    rw [hP_def] at hw; exact hw
  have hspan_top : Submodule.span ℝ (f '' (A_best : Set I)) = ⊤ := by
    by_contra hnot_top
    have hlt : Submodule.span ℝ (f '' (A_best : Set I)) < ⊤ :=
      lt_top_iff_ne_top.mpr hnot_top
    obtain ⟨v₀, hv₀_ne, hv₀_ann⟩ := exists_dualCoannihilator_ne_zero hlt
    let v : V := if g v₀ < 0 then -v₀ else v₀
    have hv_ne : v ≠ 0 := by
      by_cases hg0 : g v₀ < 0 <;> simp [v, hg0, hv₀_ne]
    have hgv_nn : 0 ≤ g v := by
      by_cases hg0 : g v₀ < 0
      · simp only [v, hg0, ↓reduceIte, map_neg]; linarith
      · simp only [v, hg0, ↓reduceIte]; exact not_lt.mp hg0
    have hv_act : ∀ i ∈ active u, f i v = 0 := fun i hi ↦ by
      have hiA : i ∈ A_best := hu_act ▸ hi
      have hmem : f i ∈ Submodule.span ℝ (f '' (A_best : Set I)) :=
        Submodule.subset_span ⟨i, hiA, rfl⟩
      by_cases hg0 : g v₀ < 0
      · simp [v, hg0, hv₀_ann (f i) hmem]
      · simp [v, hg0, hv₀_ann (f i) hmem]
    have hJ_ne : ((active u)ᶜ.filter fun i : I ↦ 0 < f i v).Nonempty := by
      by_contra hJ_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
      have hray : ∀ t : ℝ, 0 ≤ t → u + t • v ∈ P := fun t ht ↦ by
        rw [hP_def]
        intro i
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hi : i ∈ active u
        · have hfi_eq : f i u = b i := (Finset.mem_filter.mp hi).2
          rw [hfi_eq, hv_act i hi, mul_zero, add_zero]
        · have hfi_npos : f i v ≤ 0 := by
            by_contra hpos
            have him : i ∈ (active u)ᶜ.filter fun j : I ↦ 0 < f j v :=
              Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi, not_le.mp hpos⟩
            rw [hJ_empty] at him
            simp at him
          have hfu_le : f i u ≤ b i := hP_le u huP i
          nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hfi_npos]
      obtain ⟨R, hR_pos, hR_sub⟩ := hP_bdd.subset_closedBall_lt (0 : ℝ) u
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let t₀ : ℝ := (R + 1) / ‖v‖
      have ht₀_pos : 0 ≤ t₀ := by positivity
      have hmem_cb := hR_sub (hray t₀ ht₀_pos)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht₀_pos] at hmem_cb
      have htv : t₀ * ‖v‖ = R + 1 := div_mul_cancel₀ _ hnorm_pos.ne'
      linarith
    let J : Finset I := (active u)ᶜ.filter fun i : I ↦ 0 < f i v
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image J (fun i ↦ (b i - f i u) / f i v) hJ_ne
    have hi₀_not_act : i₀ ∉ active u := Finset.mem_compl.mp (Finset.mem_filter.mp hi₀_mem).1
    have hfi₀_pos : 0 < f i₀ v := (Finset.mem_filter.mp hi₀_mem).2
    have hfi₀_lt : f i₀ u < b i₀ := by
      refine lt_of_le_of_ne (hP_le u huP i₀) fun heq ↦ ?_
      exact hi₀_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, heq⟩)
    let tStar : ℝ := (b i₀ - f i₀ u) / f i₀ v
    have htStar_pos : 0 < tStar := div_pos (sub_pos.mpr hfi₀_lt) hfi₀_pos
    let u' : V := u + tStar • v
    have hu'P : u' ∈ P := by
      rw [hP_def]
      intro i
      rw [show f i u' = f i u + tStar * f i v by simp [u', map_add, map_smul, smul_eq_mul]]
      by_cases hi_act : i ∈ active u
      · rw [(Finset.mem_filter.mp hi_act).2, hv_act i hi_act, mul_zero, add_zero]
      · by_cases hpos : 0 < f i v
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi_act, hpos⟩
          have hle_i := hi₀_min i hiJ
          have hmul : tStar * f i v ≤ b i - f i u := (le_div_iff₀ hpos).mp hle_i
          linarith
        · have hle0 : f i v ≤ 0 := not_lt.mp hpos
          have hfu : f i u ≤ b i := hP_le u huP i
          nlinarith [mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hle0]
    rcases eq_or_lt_of_le hgv_nn with hgv0 | hgv_pos
    · have hu'_face : u' ∈ K_face := ⟨hu'P, by simp [u', hug, ← hgv0]⟩
      have hact_sub : active u ⊆ active u' := fun i hi ↦ by
        have hfi_v : f i v = 0 := hv_act i hi
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [show f i u' = f i u + tStar * f i v by simp [u'], hi, hfi_v, mul_zero, add_zero]
      have hi₀_act' : i₀ ∈ active u' := by
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show f i₀ u' = f i₀ u + tStar * f i₀ v by simp [u']]
        dsimp only [tStar]
        rw [div_mul_cancel₀ _ hfi₀_pos.ne']
        ring
      have hstrict : active u ⊂ active u' :=
        Finset.ssubset_iff_of_subset hact_sub |>.mpr ⟨i₀, hi₀_act', hi₀_not_act⟩
      have hu'_mem : active u' ∈ 𝒜 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'_face, rfl⟩
      have hle_card := hA_best_max (active u') hu'_mem
      rw [← hu_act] at hle_card
      exact not_lt_of_ge hle_card (Finset.card_lt_card hstrict)
    · have hgu' : M_max < g u' := by
        calc M_max = g u := hug.symm
          _ < g u + tStar * g v := by linarith [mul_pos htStar_pos hgv_pos]
          _ = g u' := by simp [u']
      have hmax_le : g u' ≤ M_max := huMax_is hu'P
      linarith
  obtain ⟨B, hBA, hB_card, hB_li⟩ :=
    exists_minimal_spanning_finset f A_best hspan_top
  rw [Subspace.dual_finrank_eq] at hB_card
  have hB_span : Submodule.span ℝ (Set.range fun j : B ↦ f j) = ⊤ := by
    refine top_le_iff.mp ?_
    have hfin_B : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : B ↦ f j)) =
        Module.finrank ℝ (Module.Dual ℝ V) := by
      rw [finrank_span_eq_card hB_li, Fintype.card_coe, hB_card, Subspace.dual_finrank_eq]
    exact (Submodule.eq_top_of_finrank_eq hfin_B).symm.le
  refine ⟨B, u, hB_card, huP, fun i hiB ↦ ?_, fun u' hu'P hu'B ↦ ?_, fun u' hu'P ↦ ?_⟩
  · have hiA : i ∈ active u := hu_act.symm ▸ hBA hiB
    exact (Finset.mem_filter.mp hiA).2
  · refine eq_of_spanning_dual_eq hB_span fun ⟨i, hiB⟩ ↦ ?_
    have hiA : i ∈ active u := hu_act.symm ▸ hBA hiB
    rw [hu'B i hiB, (Finset.mem_filter.mp hiA).2]
  · exact (huMax_is hu'P).trans_eq hug.symm

end LPVertexPivot

/-! ### 2. Hahn–Banach Dualization and Polynomial Trace Bound for Simplex Boxes -/

section TraceBound

private lemma mem_convexHull_range_iff_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} {y : Fin (d + 1) → E} {w : E} :
    w ∈ convexHull ℝ (Set.range y) ↔
      ∃ lam : Fin (d + 1) → ℝ,
        (∀ a, 0 ≤ lam a) ∧ (∑ a : Fin (d + 1), lam a = 1) ∧ ∑ a : Fin (d + 1), lam a • y a = w := by
  classical
  let Kset : Set E :=
    {u | ∃ lam : Fin (d + 1) → ℝ, (∀ a, 0 ≤ lam a) ∧ (∑ a, lam a = 1) ∧ ∑ a, lam a • y a = u}
  refine ⟨fun hw ↦ convexHull_min (t := Kset) ?_ ?_ hw, fun ⟨lam, h0, h1, hw⟩ ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, fun j ↦ ?_, by simp, by simp⟩
    obtain rfl | hja := eq_or_ne j a <;> simp [*]
  · intro u ⟨lam₁, h0₁, h1₁, hu⟩ v ⟨lam₂, h0₂, h1₂, hv⟩ a b ha hb hab
    refine ⟨fun j ↦ a * lam₁ j + b * lam₂ j, fun j ↦ add_nonneg (mul_nonneg ha (h0₁ j))
      (mul_nonneg hb (h0₂ j)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hu, hv]
  · have hcm : Finset.univ.centerMass lam y = w := by
      rw [Finset.centerMass_eq_of_sum_1 _ y h1, hw]
    exact hcm ▸ Finset.univ.centerMass_mem_convexHull (fun a _ ↦ h0 a) (h1 ▸ zero_lt_one)
      fun a _ ↦ Set.mem_range_self a

private def sgnBool (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_sgnBool (b : Bool) : |sgnBool b| = 1 := by
  cases b <;> simp [sgnBool]

private lemma sgnBool_decide_mul_abs (t : ℝ) : sgnBool (decide (0 ≤ t)) * |t| = t := by
  by_cases ht : 0 ≤ t
  · simp [sgnBool, ht, abs_of_nonneg ht]
  · simp [sgnBool, ht, abs_of_neg (not_le.mp ht)]

private def simplexFeas {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Set ((Fin d → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ y ∈ simplexHittingSet d (linftyCoordBox p.1 p.2)}

private lemma convex_simplexFeas {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (simplexFeas y) := by
  rintro ⟨c₁, r₁⟩ ⟨hr₁, w₁, hw₁C, hw₁B⟩ ⟨c₂, r₂⟩ ⟨hr₂, w₂, hw₂C, hw₂B⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂),
    a • w₁ + b • w₂, (convex_convexHull ℝ (Set.range y)) hw₁C hw₂C ha hb hab, fun m ↦ ?_⟩
  have hdiff : ((a • w₁ + b • w₂).ofLp m - (a * c₁ m + b * c₂ m)) =
      a * (w₁.ofLp m - c₁ m) + b * (w₂.ofLp m - c₂ m) := by
    change a * w₁.ofLp m + b * w₂.ofLp m - (a * c₁ m + b * c₂ m) = _
    ring
  change |(a • w₁ + b • w₂).ofLp m - (a * c₁ m + b * c₂ m)| ≤ a * r₁ + b * r₂
  rw [hdiff]
  calc |a * (w₁.ofLp m - c₁ m) + b * (w₂.ofLp m - c₂ m)|
      ≤ |a * (w₁.ofLp m - c₁ m)| + |b * (w₂.ofLp m - c₂ m)| := abs_add_le _ _
    _ = a * |w₁.ofLp m - c₁ m| + b * |w₂.ofLp m - c₂ m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left (hw₁B m) ha)
        (mul_le_mul_of_nonneg_left (hw₂B m) hb)

private lemma isClosed_simplexFeas {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsClosed (simplexFeas y) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range y)
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp ((Set.finite_range y).isCompact_convexHull ℝ)
  let G : Set (((Fin d → ℝ) × ℝ) × K) :=
    {q | 0 ≤ q.1.2 ∧ ∀ m : Fin d, |(q.2.1).ofLp m - q.1.1 m| ≤ q.1.2}
  have hG_eq : G = {q | 0 ≤ q.1.2} ∩ ⋂ m : Fin d, {q | |(q.2.1).ofLp m - q.1.1 m| ≤ q.1.2} := by
    ext q; simp [G]
  have hG : IsClosed G := by
    rw [hG_eq]
    refine (isClosed_le
      (continuous_const : Continuous (fun _ : ((Fin d → ℝ) × ℝ) × K ↦ (0 : ℝ)))
      (continuous_snd.comp continuous_fst)).inter
      (isClosed_iInter fun m ↦ isClosed_le ?_ (continuous_snd.comp continuous_fst))
    exact (((continuous_apply m).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_subtype_val.comp continuous_snd))).sub
      ((continuous_apply m).comp (continuous_fst.comp continuous_fst))).abs
  have himg : Prod.fst '' G = simplexFeas y := by
    ext ⟨c, r⟩
    exact ⟨fun ⟨⟨_, w⟩, ⟨hr, hw⟩, h⟩ ↦ by cases h; exact ⟨hr, w.1, w.2, hw⟩,
      fun ⟨hr, w, hwC, hwB⟩ ↦ ⟨((c, r), ⟨w, hwC⟩), ⟨hr, hwB⟩, rfl⟩⟩
  exact himg ▸ isClosedMap_fst_of_compactSpace G hG

private def polyF {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → Bool) (a₀ : Fin (d + 1)) :
    Fin d ⊕ Bool ⊕ Fin (d + 1) → ((Fin d → ℝ) →ₗ[ℝ] ℝ)
  | Sum.inl m => -LinearMap.proj m
  | Sum.inr (Sum.inl true) =>
    { toFun := fun u ↦ ∑ m : Fin d, u m
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  | Sum.inr (Sum.inl false) =>
    -{ toFun := fun u ↦ ∑ m : Fin d, u m
       map_add' := fun u v ↦ Finset.sum_add_distrib
       map_smul' := fun r u ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  | Sum.inr (Sum.inr a) =>
    { toFun := fun u ↦ ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - (y a).ofLp m) * u m
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp; ring
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp; ring }

private def polyB {d : ℕ} : Fin d ⊕ Bool ⊕ Fin (d + 1) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl true) => 1
  | Sum.inr (Sum.inl false) => -1
  | Sum.inr (Sum.inr _) => 0

private def polyP {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → Bool) (a₀ : Fin (d + 1)) : Set (Fin d → ℝ) :=
  {u | ∀ i, polyF y σ a₀ i u ≤ polyB i}

private lemma mem_polyP_iff {d : ℕ} {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin d → Bool} {a₀ : Fin (d + 1)} {u : Fin d → ℝ} :
    u ∈ polyP y σ a₀ ↔
      (∀ m : Fin d, 0 ≤ u m) ∧ (∑ m : Fin d, u m = 1) ∧
      (∀ a : Fin (d + 1),
        ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - (y a).ofLp m) * u m ≤ 0) := by
  constructor
  · intro hu
    refine ⟨fun m ↦ by
        have h := hu (Sum.inl m)
        simpa only [polyF, polyB, LinearMap.neg_apply, LinearMap.proj_apply, neg_nonpos] using h,
      le_antisymm
        (by
          have h := hu (Sum.inr (Sum.inl true))
          simpa only [polyF, polyB, LinearMap.coe_mk, AddHom.coe_mk] using h)
        (by
          have h := hu (Sum.inr (Sum.inl false))
          simp only [polyF, polyB, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at h
          linarith),
      fun a ↦ hu (Sum.inr (Sum.inr a))⟩
  · rintro ⟨hu0, hu1, hua⟩ i
    rcases i with m | ⟨b | a⟩
    · simp [polyF, polyB, hu0 m]
    · cases b <;> simp [polyF, polyB, hu1]
    · exact hua a

private lemma isBounded_polyP {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → Bool) (a₀ : Fin (d + 1)) : Bornology.IsBounded (polyP y σ a₀) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
  refine ⟨1, fun u hu ↦ ?_⟩
  obtain ⟨hu0, hu1, _⟩ := mem_polyP_iff.mp hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro m
  rw [Real.norm_of_nonneg (hu0 m), ← hu1]
  exact Finset.single_le_sum (fun j _ ↦ hu0 j) (Finset.mem_univ m)

private def dualBoxPair {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Fin d → Bool) (a₀ : Fin (d + 1)) (u : Fin d → ℝ) :
    (((Fin d → ℝ) × ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  ({ toFun := fun p ↦ -((∑ m : Fin d, sgnBool (σ m) * u m * p.1 m) + p.2)
     map_add' := fun p q ↦ by
       simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
       have hsum : (∑ m : Fin d, sgnBool (σ m) * u m * (p.1 m + q.1 m)) =
           (∑ m : Fin d, sgnBool (σ m) * u m * p.1 m) +
             ∑ m : Fin d, sgnBool (σ m) * u m * q.1 m := by
         rw [← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun m _ ↦ by ring
       rw [hsum]; ring
     map_smul' := fun r p ↦ by
       simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
       have hsum : (∑ m : Fin d, sgnBool (σ m) * u m * (r * p.1 m)) =
           r * ∑ m : Fin d, sgnBool (σ m) * u m * p.1 m := by
         rw [Finset.mul_sum]
         exact Finset.sum_congr rfl fun m _ ↦ by ring
       rw [hsum]; ring },
   -(∑ m : Fin d, sgnBool (σ m) * u m * (y a₀).ofLp m))

private def validPairs {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Finset ((((Fin d → ℝ) × ℝ) →ₗ[ℝ] ℝ) × ℝ) := by
  classical
  let univB : Finset (Finset (Fin d ⊕ Bool ⊕ Fin (d + 1))) := Finset.univ.powersetCard d
  let triples := (Finset.univ : Finset (Fin d → Bool)) ×ˢ
    ((Finset.univ : Finset (Fin (d + 1))) ×ˢ univB)
  let ok : (Fin d → Bool) × (Fin (d + 1) × Finset (Fin d ⊕ Bool ⊕ Fin (d + 1))) → Prop :=
    fun t ↦ ∃ u ∈ polyP y t.1 t.2.1,
      (∀ i ∈ t.2.2, polyF y t.1 t.2.1 i u = polyB i) ∧
      (∀ u' ∈ polyP y t.1 t.2.1, (∀ i ∈ t.2.2, polyF y t.1 t.2.1 i u' = polyB i) → u' = u)
  exact (triples.filter ok).attach.image fun t ↦
    dualBoxPair y t.1.1 t.1.2.1 (Finset.mem_filter.mp t.2).2.choose

private lemma card_validPairs_le (d : ℕ) (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (validPairs y).card ≤ 2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d := by
  classical
  dsimp only [validPairs]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Finset.card_univ, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
    show d + (2 + (d + 1)) = 2 * d + 3 by omega, mul_assoc]

private lemma strongDual_prod_apply {d : ℕ} (f : StrongDual ℝ ((Fin d → ℝ) × ℝ))
    (c : Fin d → ℝ) (r : ℝ) :
    f (c, r) = (∑ m : Fin d, f (Pi.single m 1, 0) * c m) + f (0, 1) * r := by
  have hdecomp : (c, r) =
      (∑ m : Fin d, c m • (Pi.single m (1 : ℝ), (0 : ℝ))) + r • ((0 : Fin d → ℝ), (1 : ℝ)) := by
    ext m
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, smul_zero, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp
    · simp [Prod.snd_add, Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm r]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm]

private lemma mem_simplexHittingSet_linftyCoordBox_iff_forall_validPairs {d : ℕ}
    (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    y ∈ simplexHittingSet d (linftyCoordBox c r) ↔ ∀ p ∈ validPairs y, p.1 (c, r) ≤ p.2 := by
  classical
  constructor
  · intro hy p hp
    simp only [validPairs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
    rcases hp with ⟨⟨σ, a₀, B⟩, hmem, rfl⟩
    have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
    set u : Fin d → ℝ := (Finset.mem_filter.mp hmem).2.choose
    obtain ⟨hu0, hu1, hua⟩ := mem_polyP_iff.mp hspec.1
    obtain ⟨w, hw_conv, hw_box⟩ := hy
    obtain ⟨lam, hlam0, hlam1, rfl⟩ := mem_convexHull_range_iff_weights.mp hw_conv
    have hsum_w : (∑ a : Fin (d + 1), lam a • y a).ofLp =
        fun m ↦ ∑ a : Fin (d + 1), lam a * (y a).ofLp m := by
      ext m
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply, WithLp.ofLp_smul]
    have ha0_le : ∑ m : Fin d, sgnBool (σ m) * u m * ((y a₀).ofLp m - c m) ≤
        ∑ m : Fin d, sgnBool (σ m) * u m * ((∑ a : Fin (d + 1), lam a • y a).ofLp m - c m) := by
      have hLHS : ∑ m : Fin d, sgnBool (σ m) * u m * ((y a₀).ofLp m - c m) =
          ∑ a : Fin (d + 1), lam a * ∑ m : Fin d, sgnBool (σ m) * u m * ((y a₀).ofLp m - c m) := by
        rw [← Finset.sum_mul, hlam1, one_mul]
      have hRHS : ∑ m : Fin d, sgnBool (σ m) * u m *
            ((∑ a : Fin (d + 1), lam a • y a).ofLp m - c m) =
          ∑ a : Fin (d + 1), lam a * ∑ m : Fin d, sgnBool (σ m) * u m * ((y a).ofLp m - c m) := by
        rw [hsum_w]
        calc ∑ m : Fin d, sgnBool (σ m) * u m * ((∑ a, lam a * (y a).ofLp m) - c m)
            = ∑ m : Fin d, ∑ a : Fin (d + 1),
                lam a * (sgnBool (σ m) * u m * ((y a).ofLp m - c m)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              calc sgnBool (σ m) * u m * ((∑ a, lam a * (y a).ofLp m) - c m)
                  = sgnBool (σ m) * u m * ∑ a, lam a * ((y a).ofLp m - c m) := by
                    congr 1; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1,
                      one_mul]
                _ = ∑ a, lam a * (sgnBool (σ m) * u m * ((y a).ofLp m - c m)) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : Fin (d + 1), lam a *
                ∑ m : Fin d, sgnBool (σ m) * u m * ((y a).ofLp m - c m) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hLHS, hRHS]
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam0 a)
      have hua_a := hua a
      have hdiff : (∑ m : Fin d, sgnBool (σ m) * u m * ((y a₀).ofLp m - c m)) -
          ∑ m : Fin d, sgnBool (σ m) * u m * ((y a).ofLp m - c m) =
          ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - (y a).ofLp m) * u m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      linarith
    have hr_up : ∑ m : Fin d, sgnBool (σ m) * u m *
          ((∑ a : Fin (d + 1), lam a • y a).ofLp m - c m) ≤ r := by
      calc ∑ m : Fin d, sgnBool (σ m) * u m * ((∑ a, lam a • y a).ofLp m - c m)
          ≤ ∑ m : Fin d, |sgnBool (σ m) * u m * ((∑ a, lam a • y a).ofLp m - c m)| :=
              Finset.sum_le_sum fun m _ ↦ le_abs_self _
        _ = ∑ m : Fin d, u m * |(∑ a, lam a • y a).ofLp m - c m| := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_mul, abs_sgnBool, one_mul, abs_of_nonneg (hu0 m)]
        _ ≤ ∑ m : Fin d, u m * r :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hw_box m) (hu0 m)
        _ = r := by rw [← Finset.sum_mul, hu1, one_mul]
    have hfin := ha0_le.trans hr_up
    dsimp only [dualBoxPair]
    change -((∑ m : Fin d, sgnBool (σ m) * u m * c m) + r) ≤
      -(∑ m : Fin d, sgnBool (σ m) * u m * (y a₀).ofLp m)
    have hsplit : ∑ m : Fin d, sgnBool (σ m) * u m * ((y a₀).ofLp m - c m) =
        (∑ m : Fin d, sgnBool (σ m) * u m * (y a₀).ofLp m) -
          ∑ m : Fin d, sgnBool (σ m) * u m * c m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  · intro hall
    by_contra hnot
    have hnot_feas : (c, r) ∉ simplexFeas y := fun h ↦ hnot h.2
    obtain ⟨f, u₀, hf_lt, hf_gt⟩ :=
      geometric_hahn_banach_point_closed (convex_simplexFeas y) (isClosed_simplexFeas y) hnot_feas
    let w : Fin d → ℝ := fun m ↦ f (Pi.single m 1, 0)
    let α : ℝ := f (0, 1)
    let W : ℝ := ∑ m : Fin d, |w m|
    let sgnw : Fin d → ℝ := fun m ↦ sgnBool (decide (0 ≤ w m))
    have hW_le_α : W ≤ α := by
      by_contra hlt
      have hdiff_neg : α - W < 0 := sub_neg.mpr (not_le.mp hlt)
      let base : ℝ := ∑ m : Fin d, w m * (y 0).ofLp m
      let ρ : ℝ := max 0 ((u₀ - base) / (α - W) + 1)
      have hρ_nn : 0 ≤ ρ := le_max_left _ _
      let c_ρ : Fin d → ℝ := fun m ↦ (y 0).ofLp m - ρ * sgnw m
      have hfeas_ρ : (c_ρ, ρ) ∈ simplexFeas y :=
        ⟨hρ_nn, y 0, subset_convexHull ℝ (Set.range y) (Set.mem_range_self 0), fun m ↦ by
          have : (y 0).ofLp m - c_ρ m = ρ * sgnw m := by simp [c_ρ]
          rw [this, abs_mul, abs_of_nonneg hρ_nn, abs_sgnBool, mul_one]⟩
      have hlt_ρ := hf_gt (c_ρ, ρ) hfeas_ρ
      have hf_ρ : f (c_ρ, ρ) = base + ρ * (α - W) := by
        rw [strongDual_prod_apply]
        dsimp only [w, α, c_ρ, base, W]
        calc (∑ m : Fin d, w m * ((y 0).ofLp m - ρ * sgnw m)) + α * ρ
            = (∑ m : Fin d, w m * (y 0).ofLp m) -
                ρ * (∑ m : Fin d, w m * sgnw m) + α * ρ := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact congrArg (· + α * ρ) (Finset.sum_congr rfl fun m _ ↦ by ring)
          _ = base + ρ * (α - W) := by
              have hsw : ∑ m : Fin d, w m * sgnw m = W := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                by_cases hm : 0 ≤ w m
                · simp [sgnw, sgnBool, hm, abs_of_nonneg hm]
                · simp [sgnw, sgnBool, hm, abs_of_neg (not_le.mp hm)]
              rw [hsw]; ring
      have hρ_big : (u₀ - base) / (α - W) < ρ := by
        have := le_max_right (0 : ℝ) ((u₀ - base) / (α - W) + 1)
        linarith
      have hmul_lt : ρ * (α - W) < u₀ - base := by
        nlinarith [(div_lt_iff_of_neg hdiff_neg).mp hρ_big]
      linarith [hf_ρ, hlt_ρ, hmul_lt]
    have hW_pos : 0 < W := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun hW0 ↦ ?_
      have hw0 : ∀ m : Fin d, w m = 0 := fun m ↦
        abs_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (w j)) |>.mp
          hW0.symm m (Finset.mem_univ m))
      have h0_mem : ((y 0).ofLp, (0 : ℝ)) ∈ simplexFeas y :=
        ⟨le_rfl, y 0, subset_convexHull ℝ (Set.range y) (Set.mem_range_self 0), fun m ↦ by simp⟩
      have hgt0 := hf_gt _ h0_mem
      have hf0 : f ((y 0).ofLp, 0) = 0 := by
        rw [strongDual_prod_apply f]; simp [w, hw0]
      have hfc : f (c, r) = α * r := by
        rw [strongDual_prod_apply f]; simp [w, hw0, α]
      have hα_nn : 0 ≤ α := by linarith
      have hfc_nn : 0 ≤ f (c, r) := hfc ▸ mul_nonneg hα_nn hr
      linarith
    let σ : Fin d → Bool := fun m ↦ decide (0 ≤ w m)
    let u₀_vec : Fin d → ℝ := fun m ↦ |w m| / W
    have hu₀_nn : ∀ m, 0 ≤ u₀_vec m := fun m ↦ div_nonneg (abs_nonneg _) hW_pos.le
    have hu₀_sum : ∑ m : Fin d, u₀_vec m = 1 := by
      rw [← Finset.sum_div]; exact div_self hW_pos.ne'
    obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin (d + 1) ↦ ∑ m : Fin d, sgnBool (σ m) * (y a).ofLp m * u₀_vec m)
      Finset.univ_nonempty
    have hu₀_poly : u₀_vec ∈ polyP y σ a₀ := by
      refine mem_polyP_iff.mpr ⟨hu₀_nn, hu₀_sum, fun a ↦ ?_⟩
      have ha_le := ha₀_min a (Finset.mem_univ a)
      have hsplit : ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - (y a).ofLp m) * u₀_vec m =
          (∑ m : Fin d, sgnBool (σ m) * (y a₀).ofLp m * u₀_vec m) -
            ∑ m : Fin d, sgnBool (σ m) * (y a).ofLp m * u₀_vec m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      linarith
    have ha₀_mem : ((y a₀).ofLp, (0 : ℝ)) ∈ simplexFeas y :=
      ⟨le_rfl, y a₀, subset_convexHull ℝ (Set.range y) (Set.mem_range_self a₀), fun m ↦ by simp⟩
    have hsep_a₀ : f (c, r) < f ((y a₀).ofLp, 0) := lt_trans hf_lt (hf_gt _ ha₀_mem)
    rw [strongDual_prod_apply f c r, strongDual_prod_apply f (y a₀).ofLp 0] at hsep_a₀
    have hWr_le : W * r ≤ α * r := mul_le_mul_of_nonneg_right hW_le_α hr
    have hzero : f (0, 1) * 0 = 0 := mul_zero _
    rw [hzero, add_zero] at hsep_a₀
    have hwm_eq : ∀ m : Fin d, f (Pi.single m 1, 0) = W * (sgnBool (σ m) * u₀_vec m) := fun m ↦ by
      change w m = W * (sgnBool (decide (0 ≤ w m)) * (|w m| / W))
      rw [← mul_assoc, mul_comm W (sgnBool _), mul_assoc, mul_div_cancel₀ _ hW_pos.ne',
        sgnBool_decide_mul_abs]
    have hdiv_lt : r < ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - c m) * u₀_vec m := by
      have h1 : (∑ m : Fin d, f (Pi.single m 1, 0) * c m) + W * r <
          ∑ m : Fin d, f (Pi.single m 1, 0) * (y a₀).ofLp m := by linarith
      have h2 : W * r < W * ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - c m) * u₀_vec m := by
        have hlhs : ∑ m : Fin d, f (Pi.single m 1, 0) * (y a₀).ofLp m =
            W * ∑ m : Fin d, sgnBool (σ m) * u₀_vec m * (y a₀).ofLp m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [hwm_eq m]; ring
        have hrhs : ∑ m : Fin d, f (Pi.single m 1, 0) * c m =
            W * ∑ m : Fin d, sgnBool (σ m) * u₀_vec m * c m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [hwm_eq m]; ring
        rw [hlhs, hrhs] at h1
        have hsum_eq : ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - c m) * u₀_vec m =
            (∑ m : Fin d, sgnBool (σ m) * u₀_vec m * (y a₀).ofLp m) -
              ∑ m : Fin d, sgnBool (σ m) * u₀_vec m * c m := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum_eq]; linarith
      exact lt_of_mul_lt_mul_left h2 hW_pos.le
    let g_c : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - c m) * u m
        map_add' := fun u v ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by dsimp; ring
        map_smul' := fun t u ↦ by
          rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by dsimp; ring }
    obtain ⟨B, uStar, hB_card, huStar_P, huStar_act, huStar_uniq, huStar_max⟩ :=
      exists_vertex_maximizing_linear (polyF y σ a₀) polyB rfl ⟨u₀_vec, hu₀_poly⟩
        (isBounded_polyP y σ a₀) g_c
    have hB_pc : B ∈ (Finset.univ : Finset (Fin d ⊕ Bool ⊕ Fin (d + 1))).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B,
        by simpa only [Module.finrank_fin_fun] using hB_card⟩
    have hok : ∃ u ∈ polyP y σ a₀,
        (∀ i ∈ B, polyF y σ a₀ i u = polyB i) ∧
        (∀ u' ∈ polyP y σ a₀, (∀ i ∈ B, polyF y σ a₀ i u' = polyB i) → u' = u) :=
      ⟨uStar, huStar_P, huStar_act, huStar_uniq⟩
    have htri_mem : (σ, (a₀, B)) ∈ ((Finset.univ : Finset (Fin d → Bool)) ×ˢ
        ((Finset.univ : Finset (Fin (d + 1))) ×ˢ
          (Finset.univ : Finset (Fin d ⊕ Bool ⊕ Fin (d + 1))).powersetCard d)).filter
          (fun t ↦ ∃ u ∈ polyP y t.1 t.2.1,
            (∀ i ∈ t.2.2, polyF y t.1 t.2.1 i u = polyB i) ∧
            (∀ u' ∈ polyP y t.1 t.2.1,
              (∀ i ∈ t.2.2, polyF y t.1 t.2.1 i u' = polyB i) → u' = u)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hB_pc⟩⟩, hok⟩
    let uChosen := (Finset.mem_filter.mp htri_mem).2.choose
    have huChosen_eq : uChosen = uStar :=
      (Finset.mem_filter.mp htri_mem).2.choose_spec.2.2 uStar huStar_P huStar_act |>.symm
    have hpair_mem : dualBoxPair y σ a₀ uChosen ∈ validPairs y :=
      Finset.mem_image.mpr ⟨⟨(σ, (a₀, B)), htri_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hpair_le := hall (dualBoxPair y σ a₀ uChosen) hpair_mem
    have hg_uStar : r < g_c uStar := hdiv_lt.trans_le (huStar_max u₀_vec hu₀_poly)
    rw [← huChosen_eq] at hg_uStar
    dsimp only [g_c, LinearMap.coe_mk, AddHom.coe_mk, dualBoxPair] at hg_uStar hpair_le
    change -((∑ m : Fin d, sgnBool (σ m) * uChosen m * c m) + r) ≤
      -(∑ m : Fin d, sgnBool (σ m) * uChosen m * (y a₀).ofLp m) at hpair_le
    have hsplit : ∑ m : Fin d, sgnBool (σ m) * ((y a₀).ofLp m - c m) * uChosen m =
        (∑ m : Fin d, sgnBool (σ m) * uChosen m * (y a₀).ofLp m) -
          ∑ m : Fin d, sgnBool (σ m) * uChosen m * c m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith

/-- **Polynomial tuple-trace bound for all coordinate-box simplex hitting sets**:
for every $d, k \in \mathbb{N}$ and $Z : \mathrm{Fin}\,k \to (\mathrm{Fin}(d+1) \to \mathbb{R}^d)$,
$|\mathrm{simplexAllBoxHits}(d)|_Z| \le
\bigl(k \cdot 2^d (d + 1) \binom{2d + 3}{d} + 1\bigr)^{d + 3}$. -/
theorem card_tupleTrace_simplexAllBoxHits_le (d : ℕ) {k : ℕ}
    (Z : Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (tupleTrace (simplexAllBoxHits d) Z).card ≤
      (k * (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) + 1) ^ (d + 3) := by
  classical
  let W := (((Fin d → ℝ) × ℝ) →ₗ[ℝ] ℝ) × ℝ
  let U : Finset W := Finset.univ.biUnion fun i : Fin k ↦ validPairs (Z i)
  let e : U ≃ Fin U.card := U.equivFin
  let uVec : Fin U.card → W := fun j ↦ (e.symm j).1
  let decodeTrace : Finset (Fin U.card) → Finset (Fin k) := fun T ↦
    Finset.univ.filter fun i : Fin k ↦ ∀ j : Fin U.card, uVec j ∈ validPairs (Z i) → j ∈ T
  have hsub : tupleTrace (simplexAllBoxHits d) Z ⊆
      (tupleTrace (linearClosedHalfspaces W) uVec).image decodeTrace := by
    intro s hs
    obtain ⟨H, ⟨c, r, hr, rfl⟩, hsH⟩ := mem_tupleTrace_iff.mp hs
    let φ : W →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ p.1 (c, r) - p.2
        map_add' := fun p q ↦ by
          change (p.1 + q.1) (c, r) - (p.2 + q.2) = (p.1 (c, r) - p.2) + (q.1 (c, r) - q.2)
          rw [LinearMap.add_apply]; ring
        map_smul' := fun a p ↦ by
          change (a • p.1) (c, r) - a * p.2 = a * (p.1 (c, r) - p.2)
          rw [LinearMap.smul_apply, smul_eq_mul]; ring }
    let H_dual : Set W := {p : W | φ p ≤ 0}
    let T : Finset (Fin U.card) := Finset.univ.filter fun j : Fin U.card ↦ uVec j ∈ H_dual
    have hT_mem : T ∈ tupleTrace (linearClosedHalfspaces W) uVec :=
      mem_tupleTrace_iff.mpr ⟨H_dual, ⟨φ, 0, rfl⟩, fun j ↦ by simp [T]⟩
    refine Finset.mem_image.mpr ⟨T, hT_mem, ?_⟩
    ext i
    rw [hsH i, mem_simplexHittingSet_linftyCoordBox_iff_forall_validPairs (Z i) c hr]
    simp only [decodeTrace, Finset.mem_filter, Finset.mem_univ, true_and, T, H_dual,
      mem_ofPred_eq, φ, LinearMap.coe_mk, AddHom.coe_mk, sub_nonpos]
    constructor
    · intro hi p hp
      have hpU : p ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
      let j : Fin U.card := e ⟨p, hpU⟩
      have huVec_j : uVec j = p := by simp [uVec, j]
      exact huVec_j ▸ hi j (huVec_j ▸ hp)
    · intro hi j hj_mem
      exact hi (uVec j) hj_mem
  have hU_card : U.card ≤ k * (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) := by
    calc U.card ≤ ∑ i : Fin k, (validPairs (Z i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) :=
          Finset.sum_le_sum fun i _ ↦ card_validPairs_le d (Z i)
      _ = k * (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) := by simp
  have hfin_W : Module.finrank ℝ W = d + 2 := by
    dsimp only [W]
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self]
  have hhalf := card_tupleTrace_linearClosedHalfspaces_le uVec
  rw [Fintype.card_fin, hfin_W] at hhalf
  calc (tupleTrace (simplexAllBoxHits d) Z).card
      ≤ ((tupleTrace (linearClosedHalfspaces W) uVec).image decodeTrace).card :=
          Finset.card_le_card hsub
    _ ≤ (tupleTrace (linearClosedHalfspaces W) uVec).card := Finset.card_image_le
    _ ≤ (U.card + 1) ^ (d + 2 + 1) := hhalf
    _ ≤ (k * (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) + 1) ^ (d + 3) :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hU_card 1) (d + 3)

/-- Polynomial tuple-trace bound for `rationalSimplexBoxHits d`. -/
theorem card_tupleTrace_rationalSimplexBoxHits_le (d : ℕ) {k : ℕ}
    (Z : Fin k → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (tupleTrace (rationalSimplexBoxHits d) Z).card ≤
      (k * (2 ^ d * (d + 1) * Nat.choose (2 * d + 3) d) + 1) ^ (d + 3) :=
  (Finset.card_le_card
    (tupleTrace_mono (rationalSimplexBoxHits_subset_simplexAllBoxHits d) Z)).trans
    (card_tupleTrace_simplexAllBoxHits_le d Z)

end TraceBound

end ProbabilityTheory
