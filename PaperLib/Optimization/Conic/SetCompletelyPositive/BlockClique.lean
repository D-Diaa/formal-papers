module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.BlockClique
public import PaperLib.Optimization.Conic.SetCompletelyPositive.PartialMatrix

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Completely Positive Matrix Completion on Block-Clique Graphs

This module proves the coordinate-restriction identity for nonnegative orthants, establishes the
Drew–Johnson–Loewy (1998) completely positive matrix completion theorem characterizing finite
block-clique simple graphs, and constructs an explicit separation witness on the chordal four-vertex
diamond graph under standard Lean axioms:

1. **Coordinate restriction of the nonnegative orthant
   (`PaperLib.ProperCone.map_subtypeRestrictCLM_nonnegOrthant`)**:
   the continuous coordinate restriction `PaperLib.Matrix.PartialSymm.subtypeRestrictCLM S` maps
   `ProperCone.nonnegOrthant V` onto `ProperCone.nonnegOrthant S` for any subset `S : Set V`.
2. **Drew–Johnson–Loewy completely positive completion theorem**:
   on a finite block-clique graph `G`, clique complete positivity
   (`PaperLib.Matrix.PartialSymm.IsCliqueSetCP (ProperCone.nonnegOrthant V)`) is equivalent to
   global completability in
   `PaperLib.ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V)`, proved in
   `PaperLib.Matrix.PartialSymm.isCliqueSetCP_nonnegOrthant_iff_exists_agreesWith_of_isBlockClique`,
   and across all finite simple graphs `G`, `G.IsBlockClique` is equivalent to completely positive
   completability of every clique completely positive `G`-partial symmetric matrix
   (`PaperLib.SimpleGraph.isBlockClique_iff_forall_isCliqueSetCP_nonnegOrthant_completable`).
3. **Separation between positive semidefinite and completely positive completion
   (`PaperLib.SimpleGraph.exists_isCliqueSetCP_not_completable_diamondGraph`)**:
   on the chordal non-block-clique graph `SimpleGraph.diamondGraph`, there exists an explicit
   clique completely positive partial symmetric matrix admitting a positive semidefinite completion
   in `ProperCone.psdCone (Fin 4)` yet no completely positive completion in
   `PaperLib.ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant (Fin 4))`.

## Main results

- `PaperLib.ProperCone.map_subtypeRestrictCLM_nonnegOrthant`.
- `PaperLib.Matrix.PartialSymm.isCliqueSetCP_nonnegOrthant_iff_exists_agreesWith_of_isBlockClique`.
- `PaperLib.SimpleGraph.isBlockClique_iff_forall_isCliqueSetCP_nonnegOrthant_completable`.
- `PaperLib.SimpleGraph.exists_isCliqueSetCP_not_completable_diamondGraph`.

## References

- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003.
  DOI: `10.1142/9789812795212`.
- R. Diestel, *Graph Theory*, 6th ed., Springer, 2025. DOI: `10.1007/978-3-662-70107-2`.
- J. H. Drew and C. R. Johnson, *The completely positive and doubly nonnegative completion
  problems*, Linear Multilinear Algebra 44 (1998), 85–92. DOI: `10.1080/03081089808818550`.
- N. Kogan and A. Berman, *Characterization of completely positive graphs*, Discrete Math. 114
  (1993), 297–304. DOI: `10.1016/0012-365x(93)90374-3`.
-/

public section

open scoped Matrix

/-! ### Coordinate projection of the nonnegative orthant and Drew–Johnson–Loewy completion -/

namespace PaperLib.ProperCone

open _root_.ProperCone

/-- Coordinate restriction `PaperLib.Matrix.PartialSymm.subtypeRestrictCLM S` maps the nonnegative
orthant on `V` onto the nonnegative orthant on `S`. -/
theorem map_subtypeRestrictCLM_nonnegOrthant {V : Type*} (S : Set V)
    [ContinuousAdd (EuclideanSpace ℝ S)] [ContinuousConstSMul ℝ (EuclideanSpace ℝ S)] :
    (nonnegOrthant V).map (Matrix.PartialSymm.subtypeRestrictCLM S) = nonnegOrthant S := by
  classical
  ext w
  rw [ProperCone.mem_map]
  constructor
  · exact fun hw ↦ closure_minimal (by
      rintro _ ⟨v, hv, rfl⟩ u
      simpa [Matrix.PartialSymm.subtypeRestrictCLM_apply] using hv u.1)
      (nonnegOrthant S).isClosed hw
  · intro hw
    refine subset_closure ⟨WithLp.toLp 2 fun x : V ↦ if hx : x ∈ S then w.ofLp ⟨x, hx⟩ else 0,
      fun x ↦ ?_, ?_⟩
    · dsimp
      split_ifs with hx
      · exact hw ⟨x, hx⟩
      · exact le_rfl
    · ext u
      simp [Matrix.PartialSymm.subtypeRestrictCLM_apply, u.2]

end PaperLib.ProperCone

namespace PaperLib.Matrix.PartialSymm

private lemma connected_induce_componentCompl {V : Type*} {G : SimpleGraph V}
    {K : Set V} (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  classical
  obtain ⟨u, hu, rfl⟩ := C.exists_eq_mk
  have : Nonempty ↥(G.componentComplMk hu : Set V) := ⟨⟨u, G.componentComplMk_mem hu⟩⟩
  refine SimpleGraph.Connected.mk (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_)
  obtain ⟨_, hx_eq⟩ := hx
  obtain ⟨_, hy_eq⟩ := hy
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hx_eq.trans hy_eq.symm)
  let q : G.Walk x y := p.map (SimpleGraph.Embedding.induce Kᶜ).toHom
  have hq : ∀ w ∈ q.support, w ∈ (G.componentComplMk hu : Set V) := by
    intro w hw
    rcases List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ hw) with ⟨z, hz, rfl⟩
    have hmk : (G.induce Kᶜ).connectedComponentMk z =
        (G.induce Kᶜ).connectedComponentMk ⟨u, hu⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr ((p.takeUntil z hz).reachable.symm.trans
        (SimpleGraph.ConnectedComponent.exact hx_eq))
    exact ⟨z.2, hmk⟩
  exact ⟨q.induce (G.componentComplMk hu : Set V) hq⟩

private lemma exists_lift_setCompletelyPositive_nonnegOrthant {V : Type*} [Fintype V]
    (S : Set V) [DecidablePred (· ∈ S)] [Fintype S]
    {A : Matrix.SymmFrobenius S}
    (hA : A ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant S)) :
    ∃ Y ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V),
      ∀ u v : V, Y.toMatrix u v =
        if hu : u ∈ S then if hv : v ∈ S then A.toMatrix ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
  obtain ⟨r, a, ha, rfl⟩ := ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mp hA
  let z : Fin r → EuclideanSpace ℝ V := fun i ↦
    WithLp.toLp 2 fun x : V ↦ if hx : x ∈ S then (a i).ofLp ⟨x, hx⟩ else 0
  have hz : ∀ i, z i ∈ ProperCone.nonnegOrthant V := fun i x ↦ by
    dsimp [z]
    split_ifs with hx
    · exact ha i ⟨x, hx⟩
    · exact le_rfl
  refine ⟨∑ i, Matrix.SymmFrobenius.outerSelf (z i),
    ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mpr ⟨r, z, hz, rfl⟩, fun u v ↦ ?_⟩
  simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, z]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

private lemma sum_prod_div_sq {r₁ r₂ : ℕ} (f f' : Fin r₁ → ℝ) (g g' : Fin r₂ → ℝ) (s : ℝ) :
    (∑ x : Fin r₁, ∑ y : Fin r₂, (f x * g y / s) * (f' x * g' y / s)) =
      ((∑ x : Fin r₁, f x * f' x) * (∑ y : Fin r₂, g y * g' y)) / (s * s) := by
  calc ∑ x : Fin r₁, ∑ y : Fin r₂, (f x * g y / s) * (f' x * g' y / s)
    _ = ∑ x : Fin r₁, ∑ y : Fin r₂, (f x * f' x) * (g y * g' y) / (s * s) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ x : Fin r₁, ∑ y : Fin r₂, (f x * f' x) * (g y * g' y)) / (s * s) := by
        simp_rw [← Finset.sum_div]
    _ = ((∑ x : Fin r₁, f x * f' x) * (∑ y : Fin r₂, g y * g' y)) / (s * s) := by
        rw [Finset.sum_mul]
        exact congrArg (· / (s * s))
          (Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm)

private lemma exists_setCP_nonnegOrthant_agreesWith_of_isBlockClique_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsBlockClique →
      ∀ M : PartialSymm G, M.IsCliqueSetCP (ProperCone.nonnegOrthant V) →
        ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V), M.AgreesWith X := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hn hG M hM
    classical
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · exact ⟨0, (ProperCone.setCompletelyPositive _).zero_mem,
        (agreesWith_iff _ _).mpr fun u ↦ isEmptyElim u⟩
    · have := hNonempty
      rcases hG.exists_leaf_clique with hcl | hnotconn | ⟨v, C, hv_cut, _⟩
      · obtain ⟨X, hX, hagree⟩ := (isCliqueSetCP_iff _ _).mp hM Finset.univ (by simpa using hcl)
        exact ⟨X, hX,
          (agreesWith_iff _ _).mpr fun u v _ ↦ hagree u (Finset.mem_univ u) v (Finset.mem_univ v)⟩
      · obtain ⟨u₀⟩ := hNonempty
        let S : Set V := {w | G.Reachable u₀ w}
        have hu₀S : u₀ ∈ S := SimpleGraph.Reachable.refl u₀
        have hex_notS : ∃ z₀ : V, z₀ ∉ S := by
          by_contra! hall
          exact hnotconn (SimpleGraph.Connected.mk fun x y ↦ (hall x).symm.trans (hall y))
        obtain ⟨z₀, hz₀⟩ := hex_notS
        have hcard₁ : Fintype.card S < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → V)
            Subtype.coe_injective (by rwa [Subtype.range_coe])
        have hcard₂ : Fintype.card ↥Sᶜ < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Sᶜ → V)
            Subtype.coe_injective (by rw [Subtype.range_coe]; exact Set.notMem_compl_iff.mpr hu₀S)
        have hM₁ : (M.induce S).IsCliqueSetCP (ProperCone.nonnegOrthant S) :=
          ProperCone.map_subtypeRestrictCLM_nonnegOrthant S ▸ hM.induce S
        have hM₂ : (M.induce Sᶜ).IsCliqueSetCP (ProperCone.nonnegOrthant ↥Sᶜ) :=
          ProperCone.map_subtypeRestrictCLM_nonnegOrthant Sᶜ ▸ hM.induce Sᶜ
        obtain ⟨A, hA, hA_ag⟩ := ih (Fintype.card S) hcard₁ (G.induce S) rfl (hG.induce S)
          (M.induce S) hM₁
        obtain ⟨B, hB, hB_ag⟩ := ih (Fintype.card ↥Sᶜ) hcard₂ (G.induce Sᶜ) rfl (hG.induce Sᶜ)
          (M.induce Sᶜ) hM₂
        rw [agreesWith_iff] at hA_ag hB_ag
        obtain ⟨Y₁, hY₁, hY₁_eq⟩ := exists_lift_setCompletelyPositive_nonnegOrthant S hA
        obtain ⟨Y₂, hY₂, hY₂_eq⟩ := exists_lift_setCompletelyPositive_nonnegOrthant Sᶜ hB
        refine ⟨Y₁ + Y₂, (ProperCone.setCompletelyPositive _).add_mem hY₁ hY₂,
          (agreesWith_iff _ _).mpr fun u w huw ↦ ?_⟩
        rw [map_add, Matrix.add_apply, hY₁_eq u w, hY₂_eq u w]
        by_cases huS : u ∈ S
        · have hwS : w ∈ S := huw.elim (fun h ↦ h ▸ huS) fun hadj ↦ huS.trans hadj.reachable
          have huSc : u ∉ Sᶜ := Set.notMem_compl_iff.mpr huS
          simp only [huS, hwS, huSc, ↓reduceDIte, add_zero]
          simpa only [induce_entry] using
            hA_ag ⟨u, huS⟩ ⟨w, hwS⟩ (huw.imp (fun h ↦ Subtype.ext h) id)
        · have hwSc : w ∈ Sᶜ := huw.elim (fun h ↦ h ▸ huS) fun hadj hwS ↦
            huS (hwS.trans hadj.symm.reachable)
          have huSc : u ∈ Sᶜ := huS
          simp only [huS, huSc, hwSc, ↓reduceDIte, zero_add]
          simpa only [induce_entry] using
            hB_ag ⟨u, huSc⟩ ⟨w, hwSc⟩ (huw.imp (fun h ↦ Subtype.ext h) id)
      · let K₁ : Set V := insert v (C : Set V)
        let K₂ : Set V := insert v (K₁ᶜ : Set V)
        have hv₁ : v ∈ K₁ := Set.mem_insert v _
        have hv₂ : v ∈ K₂ := Set.mem_insert v _
        obtain ⟨x₀, hx₀C⟩ := C.nonempty
        have hx₀_ne_v : x₀ ≠ v := fun h ↦ C.notMem_of_mem hx₀C (h ▸ Set.mem_singleton v)
        have hx₀_not_K₂ : x₀ ∉ K₂ := fun h ↦
          h.elim hx₀_ne_v fun hx₀K₁c ↦ hx₀K₁c (Set.mem_insert_of_mem v hx₀C)
        have hex_not_K₁ : ∃ y₀ : V, y₀ ∉ K₁ := by
          obtain ⟨u, w, huv, hwv, _, hall⟩ :=
            SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv_cut
          by_cases huC : u ∈ C
          · by_cases hwC : w ∈ C
            · exfalso
              obtain ⟨p₀⟩ := (connected_induce_componentCompl C) ⟨u, huC⟩ ⟨w, hwC⟩
              let p : G.Walk u w := p₀.map (SimpleGraph.Embedding.induce (C : Set V)).toHom
              rcases List.mem_map.mp (SimpleGraph.Walk.support_map _ p₀ ▸ hall p) with ⟨z, _, hzv⟩
              exact C.notMem_of_mem z.2 (Set.mem_singleton_iff.mpr hzv)
            · exact ⟨w, fun h ↦ h.elim hwv hwC⟩
          · exact ⟨u, fun h ↦ h.elim huv huC⟩
        obtain ⟨y₀, hy₀_not_K₁⟩ := hex_not_K₁
        have hcard₁ : Fintype.card K₁ < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : K₁ → V)
            Subtype.coe_injective (by rwa [Subtype.range_coe])
        have hcard₂ : Fintype.card K₂ < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : K₂ → V)
            Subtype.coe_injective (by rwa [Subtype.range_coe])
        have hno_cross : ∀ x ∈ C, ∀ y : V, y ∉ K₁ → ¬ G.Adj x y := fun x hxC y hyK₁ hadj ↦
          hyK₁ (Set.mem_insert_of_mem v
            (C.mem_of_adj x y hxC (Set.mem_singleton_iff.not.mpr fun h ↦ hyK₁ (h ▸ hv₁)) hadj))
        have hcov : ∀ u w : V, (u = w ∨ G.Adj u w) →
            (u ∈ K₁ ∧ w ∈ K₁) ∨ (u ∈ K₂ ∧ w ∈ K₂) := by
          intro u w huw
          by_cases hu₁ : u ∈ K₁
          · by_cases hw₁ : w ∈ K₁
            · exact .inl ⟨hu₁, hw₁⟩
            · have huv_eq : u = v := hu₁.elim id fun huC ↦ huw.elim
                (fun h ↦ False.elim (hw₁ (h ▸ Set.mem_insert_of_mem v huC)))
                (fun hadj ↦ False.elim (hno_cross u huC w hw₁ hadj))
              exact .inr ⟨huv_eq ▸ hv₂, Set.mem_insert_of_mem v hw₁⟩
          · refine .inr ⟨Set.mem_insert_of_mem v hu₁, ?_⟩
            by_cases hw₁ : w ∈ K₁
            · exact hw₁.elim (fun h ↦ h ▸ hv₂) fun hwC ↦ huw.elim
                (fun h ↦ False.elim (hu₁ (h.symm ▸ Set.mem_insert_of_mem v hwC)))
                (fun hadj ↦ False.elim (hno_cross w hwC u hu₁ hadj.symm))
            · exact Set.mem_insert_of_mem v hw₁
        have hM₁ : (M.induce K₁).IsCliqueSetCP (ProperCone.nonnegOrthant K₁) :=
          ProperCone.map_subtypeRestrictCLM_nonnegOrthant K₁ ▸ hM.induce K₁
        have hM₂ : (M.induce K₂).IsCliqueSetCP (ProperCone.nonnegOrthant K₂) :=
          ProperCone.map_subtypeRestrictCLM_nonnegOrthant K₂ ▸ hM.induce K₂
        obtain ⟨A, hA, hA_ag⟩ := ih (Fintype.card K₁) hcard₁ (G.induce K₁) rfl (hG.induce K₁)
          (M.induce K₁) hM₁
        obtain ⟨B, hB, hB_ag⟩ := ih (Fintype.card K₂) hcard₂ (G.induce K₂) rfl (hG.induce K₂)
          (M.induce K₂) hM₂
        rw [agreesWith_iff] at hA_ag hB_ag
        let d : ℝ := M.entry v v
        have hAvv : A.toMatrix ⟨v, hv₁⟩ ⟨v, hv₁⟩ = d :=
          (hA_ag ⟨v, hv₁⟩ ⟨v, hv₁⟩ (.inl rfl)).trans (induce_entry M K₁ _ _)
        have hBvv : B.toMatrix ⟨v, hv₂⟩ ⟨v, hv₂⟩ = d :=
          (hB_ag ⟨v, hv₂⟩ ⟨v, hv₂⟩ (.inl rfl)).trans (induce_entry M K₂ _ _)
        have hd_nonneg : 0 ≤ d :=
          hAvv ▸ ProperCone.nonneg_of_mem_setCompletelyPositive_nonnegOrthant hA ⟨v, hv₁⟩ ⟨v, hv₁⟩
        rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
        · obtain ⟨Y₁, hY₁, hY₁_eq⟩ := exists_lift_setCompletelyPositive_nonnegOrthant K₁ hA
          obtain ⟨Y₂, hY₂, hY₂_eq⟩ := exists_lift_setCompletelyPositive_nonnegOrthant K₂ hB
          have hinter : ∀ x : V, x ∈ K₁ → x ∈ K₂ → x = v := fun x hx₁ hx₂ ↦
            hx₂.elim id fun hx_not ↦ False.elim (hx_not hx₁)
          refine ⟨Y₁ + Y₂, (ProperCone.setCompletelyPositive _).add_mem hY₁ hY₂,
            (agreesWith_iff _ _).mpr fun u w huw ↦ ?_⟩
          rw [map_add, Matrix.add_apply, hY₁_eq u w, hY₂_eq u w]
          rcases hcov u w huw with ⟨hu₁, hw₁⟩ | ⟨hu₂, hw₂⟩
          · by_cases hboth : u ∈ K₂ ∧ w ∈ K₂
            · obtain rfl := hinter u hu₁ hboth.1
              obtain rfl := hinter w hw₁ hboth.2
              simp only [hv₁, hv₂, ↓reduceDIte, hAvv, hBvv, ← hd0, add_zero]
              exact hd0
            · have hA_uw := hA_ag ⟨u, hu₁⟩ ⟨w, hw₁⟩ (huw.imp (fun h ↦ Subtype.ext h) id)
              by_cases hu₂ : u ∈ K₂ <;> by_cases hw₂ : w ∈ K₂
              · exact False.elim (hboth ⟨hu₂, hw₂⟩)
              · simpa [hu₁, hw₁, hu₂, hw₂] using hA_uw
              · simpa [hu₁, hw₁, hu₂] using hA_uw
              · simpa [hu₁, hw₁, hu₂] using hA_uw
          · by_cases hboth : u ∈ K₁ ∧ w ∈ K₁
            · obtain rfl := hinter u hboth.1 hu₂
              obtain rfl := hinter w hboth.2 hw₂
              simp only [hv₁, hv₂, ↓reduceDIte, hAvv, hBvv, ← hd0, add_zero]
              exact hd0
            · have hB_uw := hB_ag ⟨u, hu₂⟩ ⟨w, hw₂⟩ (huw.imp (fun h ↦ Subtype.ext h) id)
              by_cases hu₁ : u ∈ K₁ <;> by_cases hw₁ : w ∈ K₁
              · exact False.elim (hboth ⟨hu₁, hw₁⟩)
              · simpa [hu₂, hw₂, hu₁, hw₁] using hB_uw
              · simpa [hu₂, hw₂, hu₁] using hB_uw
              · simpa [hu₂, hw₂, hu₁] using hB_uw
        · obtain ⟨r₁, a, ha, hA_sum⟩ :=
            ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mp hA
          obtain ⟨r₂, b, hb, hB_sum⟩ :=
            ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mp hB
          let s : ℝ := Real.sqrt d
          have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
          have hs_mul : s * s = d := Real.mul_self_sqrt hd_pos.le
          let z : Fin r₁ × Fin r₂ → EuclideanSpace ℝ V := fun p ↦
            WithLp.toLp 2 fun w : V ↦
              if hw : w ∈ K₁ then
                (a p.1).ofLp ⟨w, hw⟩ * (b p.2).ofLp ⟨v, hv₂⟩ / s
              else
                (a p.1).ofLp ⟨v, hv₁⟩ * (b p.2).ofLp ⟨w, Set.mem_insert_of_mem v hw⟩ / s
          have hz_nonneg : ∀ p, z p ∈ ProperCone.nonnegOrthant V := fun p w ↦ by
            dsimp [z]
            split_ifs
            · exact div_nonneg (mul_nonneg (ha p.1 _) (hb p.2 _)) hs_pos.le
            · exact div_nonneg (mul_nonneg (ha p.1 _) (hb p.2 _)) hs_pos.le
          have hz_K₁ : ∀ (p : Fin r₁ × Fin r₂) {w : V} (hw₁ : w ∈ K₁),
              (z p).ofLp w = (a p.1).ofLp ⟨w, hw₁⟩ * (b p.2).ofLp ⟨v, hv₂⟩ / s := by
            intro p w hw₁; dsimp [z]; simp [hw₁]
          have hz_K₂ : ∀ (p : Fin r₁ × Fin r₂) {w : V} (hw₂ : w ∈ K₂),
              (z p).ofLp w = (a p.1).ofLp ⟨v, hv₁⟩ * (b p.2).ofLp ⟨w, hw₂⟩ / s := by
            intro p w hw₂
            dsimp [z]
            rcases hw₂ with rfl | hw_not₁
            · simp [hv₁]
            · simp [show w ∉ K₁ from hw_not₁]
          have hA_eval : ∀ x y : K₁,
              A.toMatrix x y = ∑ i : Fin r₁, (a i).ofLp x * (a i).ofLp y := fun x y ↦ by
            rw [hA_sum]
            simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
          have hB_eval : ∀ x y : K₂,
              B.toMatrix x y = ∑ j : Fin r₂, (b j).ofLp x * (b j).ofLp y := fun x y ↦ by
            rw [hB_sum]
            simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
          have hsum_a : ∑ i : Fin r₁, (a i).ofLp ⟨v, hv₁⟩ * (a i).ofLp ⟨v, hv₁⟩ = d :=
            (hA_eval ⟨v, hv₁⟩ ⟨v, hv₁⟩).symm.trans hAvv
          have hsum_b : ∑ j : Fin r₂, (b j).ofLp ⟨v, hv₂⟩ * (b j).ofLp ⟨v, hv₂⟩ = d :=
            (hB_eval ⟨v, hv₂⟩ ⟨v, hv₂⟩).symm.trans hBvv
          let X : Matrix.SymmFrobenius V :=
            ∑ p : Fin r₁ × Fin r₂, Matrix.SymmFrobenius.outerSelf (z p)
          have hX_mem : X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V) :=
            Submodule.sum_mem _ fun p _ ↦
              ProperCone.outerSelf_mem_setCompletelyPositive (hz_nonneg p)
          refine ⟨X, hX_mem, (agreesWith_iff _ _).mpr fun u w huw ↦ ?_⟩
          simp only [X, map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
            Fintype.sum_prod_type]
          rcases hcov u w huw with ⟨hu₁, hw₁⟩ | ⟨hu₂, hw₂⟩
          · simp_rw [hz_K₁ (_, _) hu₁, hz_K₁ (_, _) hw₁]
            rw [sum_prod_div_sq (fun x ↦ (a x).ofLp ⟨u, hu₁⟩) (fun x ↦ (a x).ofLp ⟨w, hw₁⟩)
              (fun y ↦ (b y).ofLp ⟨v, hv₂⟩) (fun y ↦ (b y).ofLp ⟨v, hv₂⟩) s,
              hsum_b, hs_mul, mul_div_cancel_right₀ _ hd_pos.ne', ← hA_eval]
            simpa only [induce_entry] using
              hA_ag ⟨u, hu₁⟩ ⟨w, hw₁⟩ (huw.imp (fun h ↦ Subtype.ext h) id)
          · simp_rw [hz_K₂ (_, _) hu₂, hz_K₂ (_, _) hw₂]
            rw [sum_prod_div_sq (fun x ↦ (a x).ofLp ⟨v, hv₁⟩) (fun x ↦ (a x).ofLp ⟨v, hv₁⟩)
              (fun y ↦ (b y).ofLp ⟨u, hu₂⟩) (fun y ↦ (b y).ofLp ⟨w, hw₂⟩) s,
              hsum_a, hs_mul, mul_div_cancel_left₀ _ hd_pos.ne', ← hB_eval]
            simpa only [induce_entry] using
              hB_ag ⟨u, hu₂⟩ ⟨w, hw₂⟩ (huw.imp (fun h ↦ Subtype.ext h) id)

/-- **Drew–Johnson–Loewy Theorem (block-clique sufficiency)**: on a finite block-clique graph `G`,
a `G`-partial symmetric matrix is clique completely positive (`IsCliqueSetCP (nonnegOrthant V)`) if
and only if it admits a completely positive completion in
`PaperLib.ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V)`. -/
theorem isCliqueSetCP_nonnegOrthant_iff_exists_agreesWith_of_isBlockClique
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsBlockClique) (M : PartialSymm G) :
    M.IsCliqueSetCP (ProperCone.nonnegOrthant V) ↔
      ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V), M.AgreesWith X :=
  ⟨exists_setCP_nonnegOrthant_agreesWith_of_isBlockClique_aux (Fintype.card V) G rfl hG M,
    isCliqueSetCP_of_exists_setCompletelyPositive_agreesWith⟩

end PaperLib.Matrix.PartialSymm

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Induced-cycle and induced-diamond counterexamples and full Drew–Johnson–Loewy theorem -/

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) (hx : x.val + 1 < m) :
    (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private noncomputable def cyclePartialSymm {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) : Matrix.PartialSymm G := by
  classical
  let P : V → V → Prop := fun u v ↦
    ∃ i : Fin m, i.val + 1 < m ∧ ((u = f i ∧ v = f (i + 1)) ∨ (u = f (i + 1) ∧ v = f i))
  have hP_symm : ∀ u v, P u v ↔ P v u := fun u v ↦
    exists_congr fun i ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩),
       fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)⟩
  refine
    { entry := fun u v ↦ if u = v ∨ P u v then 1 else 0
      symm := fun u v ↦ ite_congr
        (propext (by rw [eq_comm, hP_symm u v])) (fun _ ↦ rfl) (fun _ ↦ rfl)
      zero_of_not_adj := fun u v huv hadj ↦ by
        split_ifs with h
        · rcases h with rfl | ⟨i, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · exact False.elim (huv rfl)
          · exact False.elim
              (hadj (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)))
          · exact False.elim
              (hadj (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)).symm)
        · rfl }

private lemma cyclePartialSymm_diag {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) (u : V) :
    (cyclePartialSymm hm f).entry u u = 1 := by
  classical
  change (if u = u ∨ _ then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (.inl rfl))

private lemma cyclePartialSymm_path_edge {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) {i : Fin m} (hi : i.val + 1 < m) :
    (cyclePartialSymm hm f).entry (f i) (f (i + 1)) = 1 := by
  classical
  change (if f i = f (i + 1) ∨ _ then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (.inr ⟨i, hi, .inl ⟨rfl, rfl⟩⟩))

private lemma cyclePartialSymm_closing_edge {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    (cyclePartialSymm hm f).entry (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) = 0 := by
  classical
  change (if f ⟨0, by omega⟩ = f ⟨m - 1, by omega⟩ ∨ _ then (1 : ℝ) else 0) = 0
  refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
  rcases h with heq | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hval := congrArg Fin.val (f.injective heq); dsimp at hval; omega
  · have hi0 : i = ⟨0, by omega⟩ := (f.injective h1).symm
    have hval := congrArg Fin.val (f.injective h2)
    rw [hi0, fin_add_one_val (by omega) ⟨0, by omega⟩ (by dsimp; omega)] at hval
    dsimp at hval; omega
  · have him : i = ⟨m - 1, by omega⟩ := (f.injective h2).symm
    rw [him] at hi; dsimp at hi; omega

private lemma isCliqueSetCP_cyclePartialSymm {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} [NeZero m] (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    (cyclePartialSymm hm f).IsCliqueSetCP (ProperCone.nonnegOrthant V) := by
  classical
  rw [Matrix.PartialSymm.isCliqueSetCP_iff]
  intro K hK
  let IK : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ i.val + 1 < m ∧ f i ∈ K ∧ f (i + 1) ∈ K
  have hIK_sub : ∀ i ∈ IK, ∀ j ∈ IK, i = j := by
    intro i hi j hj
    simp only [IK, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    wlog hij_lt : i.val < j.val generalizing i j
    · exact this j i hj hi (Ne.symm hij) (by omega)
    have hj1_val : (j + 1).val = j.val + 1 := fin_add_one_val (by omega) j hj.1
    have hij1_ne : i ≠ j + 1 := fun h ↦ by have := congrArg Fin.val h; omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (f.map_adj_iff.mp (hK hi.2.1 hj.2.2 (f.injective.ne hij1_ne))) with h1 | h2
    · exact hij (add_right_cancel h1).symm
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
          (f.map_adj_iff.mp (hK hi.2.1 hj.2.1 (f.injective.ne hij))) with h3 | h4
      · have hval1 := congrArg Fin.val h2
        have hval2 := congrArg Fin.val h3
        rw [fin_add_one_val (by omega) i hi.1] at hval2
        by_cases hj2 : (j + 1).val + 1 < m
        · rw [fin_add_one_val (by omega) (j + 1) hj2] at hval1; omega
        · have hj1_last : j + 1 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj1_add : (j + 1) + 1 = ⟨0, by omega⟩ := by
            ext
            have h1' : (1 : Fin m).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            rw [hj1_last, Fin.val_add, h1', show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [hj1_add] at hval1; dsimp at hval1; omega
      · have hval := congrArg Fin.val h4; rw [hj1_val] at hval; omega
  let eVec : V → EuclideanSpace ℝ V := fun w ↦ WithLp.toLp 2 fun x ↦ if x = w then 1 else 0
  have heVec_nonneg : ∀ w : V, eVec w ∈ ProperCone.nonnegOrthant V := fun w x ↦ by
    dsimp [eVec]; split_ifs <;> norm_num
  by_cases hIK_empty : IK = ∅
  · refine ⟨∑ w : V, Matrix.SymmFrobenius.outerSelf (eVec w),
      Submodule.sum_mem _ fun w _ ↦
        ProperCone.outerSelf_mem_setCompletelyPositive (heVec_nonneg w),
      fun u hu v hv ↦ ?_⟩
    simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, eVec]
    by_cases huv : u = v
    · subst huv
      rw [cyclePartialSymm_diag, Finset.sum_eq_single u (fun w _ hwu ↦ by simp [hwu.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ u)))]
      simp
    · rw [Finset.sum_eq_zero fun w _ ↦ by
        by_cases hwu : u = w <;> [simp [hwu, show v ≠ w from hwu ▸ Ne.symm huv]; simp [hwu]]]
      change 0 = if u = v ∨ _ then (1 : ℝ) else 0
      symm
      refine ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim huv fun ⟨i, hi_lt, hi_eq⟩ ↦ ?_)
      have hiK : i ∈ IK := by
        rw [Finset.mem_filter]
        rcases hi_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_univ i, hi_lt, hu, hv⟩
        · exact ⟨Finset.mem_univ i, hi_lt, hv, hu⟩
      rw [hIK_empty] at hiK
      exact Finset.notMem_empty i hiK
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIK_empty
    have hi₀_f := Finset.mem_filter.mp hi₀
    let a : V := f i₀
    let b : V := f (i₀ + 1)
    let v₀ : EuclideanSpace ℝ V := WithLp.toLp 2 fun x ↦ if x = a ∨ x = b then 1 else 0
    have hv₀_mem : v₀ ∈ ProperCone.nonnegOrthant V := fun x ↦ by
      dsimp [v₀]; split_ifs <;> norm_num
    let S_rem : Finset V := (Finset.univ.erase a).erase b
    let X : Matrix.SymmFrobenius V :=
      Matrix.SymmFrobenius.outerSelf v₀ +
        ∑ w ∈ S_rem, Matrix.SymmFrobenius.outerSelf (eVec w)
    have hX_mem : X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V) :=
      (ProperCone.setCompletelyPositive _).add_mem
        (ProperCone.outerSelf_mem_setCompletelyPositive hv₀_mem)
        (Submodule.sum_mem _ fun w _ ↦
          ProperCone.outerSelf_mem_setCompletelyPositive (heVec_nonneg w))
    refine ⟨X, hX_mem, fun u hu v hv ↦ ?_⟩
    simp only [X, map_add, map_sum, Matrix.add_apply, Matrix.sum_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, v₀, eVec]
    by_cases huv : u = v
    · subst huv
      rw [cyclePartialSymm_diag]
      by_cases hub : u = a ∨ u = b
      · have hu_not : u ∉ S_rem := by
          simp only [S_rem, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or,
            Classical.not_not]
          exact hub.symm
        simp only [hub, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_zero fun w hw ↦ by
          have hwu : u ≠ w := fun h ↦ hu_not (h ▸ hw)
          simp [hwu], add_zero]
      · have hu_mem : u ∈ S_rem := by
          simp only [S_rem, Finset.mem_erase, Finset.mem_univ, and_true]
          push Not at hub
          exact ⟨hub.2, hub.1⟩
        simp only [hub, ↓reduceIte, zero_mul, zero_add]
        rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [hwu.symm])
          (fun h ↦ False.elim (h hu_mem))]
        simp
    · have hrem0 : (∑ w ∈ S_rem, (if u = w then (1 : ℝ) else 0) *
          (if v = w then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          by_cases hwu : u = w <;> [simp [hwu, show v ≠ w from hwu ▸ Ne.symm huv]; simp [hwu]]
      rw [hrem0, add_zero]
      by_cases hpab : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [a, b, cyclePartialSymm_path_edge hm f hi₀_f.2.1]
        · rw [(cyclePartialSymm hm f).symm b a]
          simp [a, b, cyclePartialSymm_path_edge hm f hi₀_f.2.1]
      · have hprod0 : (if u = a ∨ u = b then (1 : ℝ) else 0) *
            (if v = a ∨ v = b then (1 : ℝ) else 0) = 0 := by
          by_cases hu_ab : u = a ∨ u = b <;> by_cases hv_ab : v = a ∨ v = b
          · rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
            · exact False.elim (huv rfl)
            · exact False.elim (hpab (.inl ⟨rfl, rfl⟩))
            · exact False.elim (hpab (.inr ⟨rfl, rfl⟩))
            · exact False.elim (huv rfl)
          · simp [hu_ab, hv_ab]
          · simp [hu_ab, hv_ab]
          · simp [hu_ab, hv_ab]
        rw [hprod0]
        change 0 = if u = v ∨ _ then (1 : ℝ) else 0
        symm
        refine ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim huv fun ⟨j, hj_lt, hj_eq⟩ ↦ ?_)
        have hjK : j ∈ IK := by
          rw [Finset.mem_filter]
          rcases hj_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Finset.mem_univ j, hj_lt, hu, hv⟩
          · exact ⟨Finset.mem_univ j, hj_lt, hv, hu⟩
        have hji₀ : j = i₀ := hIK_sub j hjK i₀ hi₀
        subst hji₀
        exact hpab hj_eq

private lemma quad_sub_single {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (u v : V) :
    star (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) ⬝ᵥ
        X *ᵥ (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) =
      X u u - X u v - X v u + X v v := by
  simp only [star_trivial, sub_dotProduct, single_dotProduct, one_mul, Matrix.mulVec_sub,
    Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply]
  ring

private lemma not_exists_psd_agreesWith_cyclePartialSymm {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    ¬ ∃ X ∈ ProperCone.psdCone V, (cyclePartialSymm hm f).AgreesWith X := by
  classical
  rintro ⟨X, hX, hagree⟩
  rw [Matrix.PartialSymm.agreesWith_iff] at hagree
  have hpsd : X.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hX
  have hdiag : ∀ i : Fin m, X.toMatrix (f i) (f i) = 1 := fun i ↦
    (hagree (f i) (f i) (.inl rfl)).trans (cyclePartialSymm_diag hm f (f i))
  have hadj_val : ∀ k : ℕ, (hk : k + 1 < m) →
      X.toMatrix (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) = 1 := by
    intro k hk
    have heq : (⟨k, by omega⟩ : Fin m) + 1 = ⟨k + 1, hk⟩ :=
      Fin.ext (fin_add_one_val (by omega) ⟨k, by omega⟩ hk)
    have hadj : G.Adj (f ⟨k, by omega⟩) (f (⟨k, by omega⟩ + 1)) :=
      f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) ⟨k, by omega⟩)
    rw [← heq]
    exact (hagree (f ⟨k, by omega⟩) (f (⟨k, by omega⟩ + 1)) (.inr hadj)).trans
      (cyclePartialSymm_path_edge hm f hk)
  have hstep : ∀ k : ℕ, (hk : k + 1 < m) →
      X.toMatrix *ᵥ (Pi.single (f ⟨k, by omega⟩) (1 : ℝ) -
        Pi.single (f ⟨k + 1, hk⟩) (1 : ℝ)) = 0 := by
    intro k hk
    rw [← hpsd.dotProduct_mulVec_zero_iff, quad_sub_single, hdiag ⟨k, by omega⟩,
      hdiag ⟨k + 1, hk⟩, hadj_val k hk,
      X.toMatrix_apply_comm (f ⟨k + 1, hk⟩) (f ⟨k, by omega⟩), hadj_val k hk]
    ring
  have htel :
      X.toMatrix *ᵥ (Pi.single (f ⟨0, by omega⟩) (1 : ℝ) -
        Pi.single (f ⟨m - 1, by omega⟩) (1 : ℝ)) = 0 := by
    let g : ℕ → V → ℝ := fun k ↦
      if hk : k < m then Pi.single (f ⟨k, hk⟩) (1 : ℝ) else 0
    have hsum :
        (∑ k ∈ Finset.range (m - 1), X.toMatrix *ᵥ (g k - g (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : k < m := by omega
      have hk2 : k + 1 < m := by omega
      simp only [g, hk1, hk2, ↓reduceDIte]
      exact hstep k hk2
    rw [← Matrix.mulVec_sum, Finset.sum_range_sub' g (m - 1)] at hsum
    have h0m : 0 < m := by omega
    have hm1 : m - 1 < m := by omega
    simpa only [g, h0m, hm1, ↓reduceDIte] using hsum
  have heq0 : (⟨m - 1, by omega⟩ : Fin m) + 1 = ⟨0, by omega⟩ := by
    ext
    have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1, show (⟨m - 1, by omega⟩ : Fin m).val = m - 1 from rfl,
      show m - 1 + 1 = m by omega, Nat.mod_self]
  have hadj_close : G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) :=
    f.map_adj_iff.mpr (heq0 ▸ (TauCeti.cycleGraph_adj_add_one (m := m) (by omega)
      ⟨m - 1, by omega⟩).symm)
  have hclose : X.toMatrix (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) = 0 :=
    (hagree (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) (.inr hadj_close)).trans
      (cyclePartialSymm_closing_edge hm f)
  have hzero :
      star (Pi.single (f ⟨0, by omega⟩) (1 : ℝ) - Pi.single (f ⟨m - 1, by omega⟩) (1 : ℝ)) ⬝ᵥ
        X.toMatrix *ᵥ
          (Pi.single (f ⟨0, by omega⟩) (1 : ℝ) - Pi.single (f ⟨m - 1, by omega⟩) (1 : ℝ)) = 0 := by
    rw [htel, dotProduct_zero]
  rw [quad_sub_single, hdiag ⟨0, by omega⟩, hdiag ⟨m - 1, by omega⟩, hclose,
    X.toMatrix_apply_comm (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩), hclose] at hzero
  linarith

private noncomputable def diamondPartialSymm {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (eab : G.Adj a b) (ebc : G.Adj b c) (ead : G.Adj a d) :
    Matrix.PartialSymm G := by
  classical
  let P : V → V → Prop := fun u v ↦
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨
    (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
    (u = a ∧ v = d) ∨ (u = d ∧ v = a)
  have hP_symm : ∀ u v, P u v ↔ P v u := fun u v ↦ by dsimp [P]; tauto
  refine
    { entry := fun u v ↦
        if u = v then
          if u = a ∨ u = b then 6 else if u = c ∨ u = d then 2 else 0
        else if P u v then 3 else 0
      symm := fun u v ↦ by
        by_cases huv : u = v
        · subst huv; rfl
        · have hvu : v ≠ u := Ne.symm huv
          simp only [huv, hvu, ↓reduceIte]
          exact ite_congr (propext (hP_symm u v)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      zero_of_not_adj := fun u v huv hadj ↦ by
        simp only [huv, ↓reduceIte]
        refine ite_eq_right_iff.mpr fun hp ↦ False.elim ?_
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj eab
        · exact hadj eab.symm
        · exact hadj ebc
        · exact hadj ebc.symm
        · exact hadj ead
        · exact hadj ead.symm }

private lemma exists_three_vertex_cp_block {V : Type*} [Fintype V] [DecidableEq V]
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V),
      ∀ u v : V, X.toMatrix u v =
        if u = v then
          if u = p ∨ u = q then 6 else if u = r then 2 else 0
        else if (u = p ∧ v = q) ∨ (u = q ∧ v = p) ∨
                (u = q ∧ v = r) ∨ (u = r ∧ v = q) then 3 else 0 := by
  let u₁ : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun x ↦ if x = p then 2 else if x = q then 1 else 0
  let u₂ : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun x ↦ if x = q then 3 else if x = r then 2 else 0
  have hu₁_mem : u₁ ∈ ProperCone.nonnegOrthant V := fun x ↦ by
    dsimp [u₁]; split_ifs <;> norm_num
  have hu₂_mem : u₂ ∈ ProperCone.nonnegOrthant V := fun x ↦ by
    dsimp [u₂]; split_ifs <;> norm_num
  let X : Matrix.SymmFrobenius V :=
    (3 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf u₁ +
      (1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf u₂
  have hX_mem : X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V) :=
    (ProperCone.setCompletelyPositive _).add_mem
      ((ProperCone.setCompletelyPositive _).smul_mem
        (ProperCone.outerSelf_mem_setCompletelyPositive hu₁_mem) (by norm_num))
      ((ProperCone.setCompletelyPositive _).smul_mem
        (ProperCone.outerSelf_mem_setCompletelyPositive hu₂_mem) (by norm_num))
  refine ⟨X, hX_mem, fun u v ↦ ?_⟩
  simp only [X, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, u₁, u₂]
  split_ifs <;> norm_num <;> grind

private lemma isCliqueSetCP_diamondPartialSymm {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (eab : G.Adj a b) (ebc : G.Adj b c) (ead : G.Adj a d) (ecd : ¬ G.Adj c d) :
    (diamondPartialSymm eab ebc ead).IsCliqueSetCP (ProperCone.nonnegOrthant V) := by
  classical
  rw [Matrix.PartialSymm.isCliqueSetCP_iff]
  intro K hK
  have hnot_both : ¬ (c ∈ K ∧ d ∈ K) := fun ⟨hcK, hdK⟩ ↦ ecd (hK hcK hdK hcd)
  by_cases hdK : d ∈ K
  · have hcK : c ∉ K := fun hcK ↦ hnot_both ⟨hcK, hdK⟩
    obtain ⟨X, hX, hX_eq⟩ := exists_three_vertex_cp_block hab.symm hbd had
    refine ⟨X, hX, fun u hu v hv ↦ ?_⟩
    have huc : u ≠ c := fun h ↦ hcK (h ▸ hu)
    have hvc : v ≠ c := fun h ↦ hcK (h ▸ hv)
    rw [hX_eq u v]
    change _ = (if u = v then if u = a ∨ u = b then 6 else if u = c ∨ u = d then 2 else 0
      else if (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
        (u = a ∧ v = d) ∨ (u = d ∧ v = a) then 3 else 0)
    by_cases huv : u = v
    · subst huv; simp [or_comm (a := u = b), huc]
    · simp only [huv, ↓reduceIte]
      exact ite_congr (propext (by tauto)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · obtain ⟨X, hX, hX_eq⟩ := exists_three_vertex_cp_block hab hac hbc
    refine ⟨X, hX, fun u hu v hv ↦ ?_⟩
    have hud : u ≠ d := fun h ↦ hdK (h ▸ hu)
    have hvd : v ≠ d := fun h ↦ hdK (h ▸ hv)
    rw [hX_eq u v]
    change _ = (if u = v then if u = a ∨ u = b then 6 else if u = c ∨ u = d then 2 else 0
      else if (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
        (u = a ∧ v = d) ∨ (u = d ∧ v = a) then 3 else 0)
    by_cases huv : u = v
    · subst huv; simp [hud]
    · simp only [huv, ↓reduceIte]
      exact ite_congr (propext (by tauto)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma not_exists_setCP_agreesWith_diamondPartialSymm {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (eab : G.Adj a b) (eac : G.Adj a c)
    (ead : G.Adj a d) (ebc : G.Adj b c) (ebd : G.Adj b d) :
    ¬ ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V),
        (diamondPartialSymm eab ebc ead).AgreesWith X := by
  classical
  rintro ⟨X, hX, hagree⟩
  rw [Matrix.PartialSymm.agreesWith_iff] at hagree
  have hpsd : X.toMatrix.PosSemidef :=
    ProperCone.mem_psdCone_iff.mp (ProperCone.setCompletelyPositive_le_psdCone _ hX)
  have hdc_nonneg : 0 ≤ X.toMatrix d c :=
    ProperCone.nonneg_of_mem_setCompletelyPositive_nonnegOrthant hX d c
  have hXaa : X.toMatrix a a = 6 := (hagree a a (.inl rfl)).trans (by simp [diamondPartialSymm])
  have hXbb : X.toMatrix b b = 6 := (hagree b b (.inl rfl)).trans (by simp [diamondPartialSymm])
  have hXcc : X.toMatrix c c = 2 :=
    (hagree c c (.inl rfl)).trans (by simp [diamondPartialSymm, hac.symm, hbc.symm])
  have hXab : X.toMatrix a b = 3 :=
    (hagree a b (.inr eab)).trans (by simp [diamondPartialSymm, hab])
  have hXba : X.toMatrix b a = 3 := X.toMatrix_apply_comm b a ▸ hXab
  have hXac : X.toMatrix a c = 0 :=
    (hagree a c (.inr eac)).trans
      (by simp [diamondPartialSymm, hac, hab, hbc.symm, hcd, had])
  have hXca : X.toMatrix c a = 0 := X.toMatrix_apply_comm c a ▸ hXac
  have hXbc : X.toMatrix b c = 3 :=
    (hagree b c (.inr ebc)).trans (by simp [diamondPartialSymm, hbc])
  have hXcb : X.toMatrix c b = 3 := X.toMatrix_apply_comm c b ▸ hXbc
  have hXda : X.toMatrix d a = 3 :=
    (hagree d a (.inr ead.symm)).trans (by simp [diamondPartialSymm, had.symm])
  have hXdb : X.toMatrix d b = 0 :=
    (hagree d b (.inr ebd.symm)).trans
      (by simp [diamondPartialSymm, hbd.symm, hab.symm, had.symm, hcd.symm])
  let w : V → ℝ :=
    Pi.single a (1 : ℝ) - (2 : ℝ) • Pi.single b (1 : ℝ) + (3 : ℝ) • Pi.single c (1 : ℝ)
  have hmulVec_w : ∀ u : V,
      (X.toMatrix *ᵥ w) u = X.toMatrix u a - 2 * X.toMatrix u b + 3 * X.toMatrix u c := fun u ↦ by
    simp [w, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hquad0 : star w ⬝ᵥ X.toMatrix *ᵥ w = 0 := by
    simp only [w, star_trivial, add_dotProduct, sub_dotProduct, smul_dotProduct,
      single_dotProduct, smul_eq_mul, one_mul, hmulVec_w,
      hXaa, hXbb, hXcc, hXab, hXba, hXac, hXca, hXbc, hXcb]
    norm_num
  have hw0 : X.toMatrix *ᵥ w = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hquad0
  have hrow_d : (X.toMatrix *ᵥ w) d = 0 := congrFun hw0 d
  rw [hmulVec_w d, hXda, hXdb] at hrow_d
  linarith

/-- **Drew–Johnson–Loewy (1998) Theorem**: a finite simple graph `G` is block-clique if and only
if every clique completely positive `G`-partial symmetric matrix admits a completely positive
completion in `PaperLib.ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V)`. -/
theorem isBlockClique_iff_forall_isCliqueSetCP_nonnegOrthant_completable
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsBlockClique ↔
      ∀ M : Matrix.PartialSymm G, M.IsCliqueSetCP (ProperCone.nonnegOrthant V) →
        ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant V), M.AgreesWith X := by
  refine ⟨fun hG M ↦
    (M.isCliqueSetCP_nonnegOrthant_iff_exists_agreesWith_of_isBlockClique hG).mp, fun h ↦ ?_⟩
  by_contra hnot
  rcases (not_isBlockClique_iff G).mp hnot with ⟨m, hm, ⟨f⟩⟩ | hdiam
  · have : NeZero m := ⟨by omega⟩
    obtain ⟨X, hX, hagree⟩ := h (cyclePartialSymm hm f) (isCliqueSetCP_cyclePartialSymm hm f)
    exact not_exists_psd_agreesWith_cyclePartialSymm hm f
      ⟨X, ProperCone.setCompletelyPositive_le_psdCone _ hX, hagree⟩
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, eac, ead, ebc, ebd, ecd⟩ :=
      (nonempty_diamondGraph_embedding_iff G).mp hdiam
    exact not_exists_setCP_agreesWith_diamondPartialSymm hab hac had hbc hbd hcd eab eac ead ebc ebd
      (h (diamondPartialSymm eab ebc ead)
        (isCliqueSetCP_diamondPartialSymm hab hac had hbc hbd hcd eab ebc ead ecd))

/-! ### Separation between positive semidefinite and completely positive completion -/

/-- On `diamondGraph`, there exists a clique completely positive partial symmetric matrix admitting
a positive semidefinite completion in `ProperCone.psdCone (Fin 4)` yet no completely positive
completion in `PaperLib.ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant (Fin 4))`. -/
theorem exists_isCliqueSetCP_not_completable_diamondGraph :
    ∃ M : Matrix.PartialSymm diamondGraph,
      M.IsCliqueSetCP (ProperCone.nonnegOrthant (Fin 4)) ∧
      (∃ X ∈ ProperCone.psdCone (Fin 4), M.AgreesWith X) ∧
      ¬ ∃ X ∈ ProperCone.setCompletelyPositive (ProperCone.nonnegOrthant (Fin 4)),
          M.AgreesWith X := by
  have eab : diamondGraph.Adj 1 2 := by decide
  have ebc : diamondGraph.Adj 2 0 := by decide
  have ead : diamondGraph.Adj 1 3 := by decide
  let M : Matrix.PartialSymm diamondGraph := diamondPartialSymm eab ebc ead
  let p₁ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
  let p₂ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun i ↦ if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 3 else -1
  let X₀ : Matrix.SymmFrobenius (Fin 4) :=
    (3 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf p₁ +
      (1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf p₂
  have hX₀ : X₀ ∈ ProperCone.psdCone (Fin 4) :=
    (ProperCone.psdCone (Fin 4)).add_mem
      ((ProperCone.psdCone (Fin 4)).smul_mem (ProperCone.outerSelf_mem_psdCone p₁) (by norm_num))
      ((ProperCone.psdCone (Fin 4)).smul_mem (ProperCone.outerSelf_mem_psdCone p₂) (by norm_num))
  have hagree : M.AgreesWith X₀ := by
    rw [Matrix.PartialSymm.agreesWith_iff]
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals
      first
      | (exfalso; simp [diamondGraph_adj] at huv; done)
      | (dsimp only [M];
          simp [X₀, p₁, p₂, diamondPartialSymm, Matrix.SymmFrobenius.toMatrix_outerSelf_apply];
          done)
      | (dsimp only [M];
          simp [X₀, p₁, p₂, diamondPartialSymm, Matrix.SymmFrobenius.toMatrix_outerSelf_apply];
          norm_num)
  exact ⟨M,
    isCliqueSetCP_diamondPartialSymm (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) eab ebc ead not_adj_diamondGraph_zero_three,
    ⟨X₀, hX₀, hagree⟩,
    not_exists_setCP_agreesWith_diamondPartialSymm (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) eab (by decide) ead ebc (by decide)⟩

end PaperLib.SimpleGraph
