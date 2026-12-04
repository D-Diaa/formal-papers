module

public import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.PathBasis

/-!
# Condition-(L) Degree Reduction and Vertex Extraction in Leavitt Path Algebras

For any quiver `V` satisfying Condition (L) (`PaperLib.Quiver.EveryCycleHasExit V`), this module
establishes the degree-reduction and vertex-extraction theorems on the pure-path submodules
`ghostPathSpan k V` and `realPathSpan k V` of `PaperLib.Quiver.NonUnitalLeavittPathAlgebra k V`:

1. **Degree reduction over arbitrary commutative rings (`Section 1`)**:
   if `EveryCycleHasExit V` and `x : ghostPathSpan k V` has `0 < ghostPathSubdeg k V x`, there exist
   multipliers `a, b : NonUnitalLeavittPathAlgebra k V` with `a * x.1 * b ∈ ghostPathSpan k V`,
   `a * x.1 * b ≠ 0`, and `ghostPathSubdeg < ghostPathSubdeg k V x`
   (`exists_mul_mem_ghostPathSpan_subdeg_lt`), together with the dual reduction on `realPathSpan`
   via `invol` (`exists_mul_mem_realPathSpan_subdeg_lt`).
2. **Degree-zero characterization and vertex extraction over fields (`Section 2`)**:
   nonzero elements of `ghostPathSubdeg = 0` corner onto nonzero scalar multiples of vertex
   idempotents (`exists_vertex_corner_eq_smul_of_subdeg_eq_zero`), so over a field `K`, iterated
   degree reduction on any nonzero element of `ghostPathSpan K V` or `realPathSpan K V` extracts a
   canonical vertex idempotent `a * α * b = vertex K v`
   (`exists_mul_eq_vertex_of_mem_ghostPathSpan`, `exists_mul_eq_vertex_of_mem_realPathSpan`),
   forcing every two-sided ideal containing a nonzero pure-path polynomial to intersect
   `Set.range (vertex K)` nontrivially (`exists_vertex_mem_of_mem_ghostPathSpan`,
   `exists_vertex_mem_of_mem_realPathSpan`). All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_mul_mem_ghostPathSpan_subdeg_lt`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_mul_mem_realPathSpan_subdeg_lt`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_vertex_corner_eq_smul_of_subdeg_eq_zero`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_mul_eq_vertex_of_mem_ghostPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_vertex_mem_of_mem_ghostPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_mul_eq_vertex_of_mem_realPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.exists_vertex_mem_of_mem_realPathSpan`.

## References

* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
-/

public section

open scoped BigOperators

universe u v w

namespace PaperLib.Quiver.NonUnitalLeavittPathAlgebra

open _root_.Quiver

/-! ### 1. Degree reduction under Condition (L) over arbitrary commutative rings -/

section DegreeReduction

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

private theorem list_eq_replicate_or_split {α : Type*} (c₀ : α) :
    ∀ L : List α, (∃ m : ℕ, L = List.replicate m c₀) ∨
      ∃ (r : ℕ) (μ : α) (L' : List α), L = List.replicate r c₀ ++ (μ :: L') ∧ μ ≠ c₀
  | [] => Or.inl ⟨0, rfl⟩
  | x :: L => by
    classical
    by_cases hx : c₀ = x
    · subst hx
      rcases list_eq_replicate_or_split c₀ L with ⟨m, rfl⟩ | ⟨r, μ, L', rfl, hne⟩
      · exact Or.inl ⟨m + 1, rfl⟩
      · exact Or.inr ⟨r + 1, μ, L', rfl, hne⟩
    · exact Or.inr ⟨0, x, L, rfl, Ne.symm hx⟩

private theorem loopPow_sandwich_of_returnDegree_lt {v₀ : V} {c₀ p : Path v₀ v₀}
    (hc₀ : c₀.IsReturnPath) {N : ℕ} (hpN : Path.returnDegree p < N)
    [Decidable (p = c₀.loopPow (Path.returnDegree p))] :
    realPath k (c₀.loopPow N) * ghostPath k p * ghostPath k (c₀.loopPow N) =
      if p = c₀.loopPow (Path.returnDegree p) then ghostPath k p else 0 := by
  classical
  rcases list_eq_replicate_or_split c₀ (Path.returnFactors p) with
      ⟨m, hm⟩ | ⟨r, μ, L', hsplit, hne⟩
  · have hm_eq : m = Path.returnDegree p := by
      have := congrArg List.length hm
      simpa [Path.returnDegree_def] using this.symm
    subst hm_eq
    have hp_eq : p = c₀.loopPow (Path.returnDegree p) := by
      calc p = Path.concatList (Path.returnFactors p) := (Path.concatList_returnFactors p).symm
        _ = Path.concatList (List.replicate (Path.returnDegree p) c₀) := by rw [hm]
        _ = c₀.loopPow (Path.returnDegree p) := Path.concatList_replicate (Path.returnDegree p) c₀
    rw [ite_eq_left hp_eq, hp_eq]
    have hN1 : c₀.loopPow N =
        (c₀.loopPow (Path.returnDegree p)).comp (c₀.loopPow (N - Path.returnDegree p)) := by
      rw [← _root_.Quiver.Path.loopPow_add, Nat.add_sub_of_le (Nat.le_of_lt hpN)]
    have hN2 : c₀.loopPow N =
        (c₀.loopPow (N - Path.returnDegree p)).comp (c₀.loopPow (Path.returnDegree p)) := by
      rw [← _root_.Quiver.Path.loopPow_add, Nat.sub_add_cancel (Nat.le_of_lt hpN)]
    calc realPath k (c₀.loopPow N) * ghostPath k (c₀.loopPow (Path.returnDegree p)) *
            ghostPath k (c₀.loopPow N)
      _ = (realPath k ((c₀.loopPow (Path.returnDegree p)).comp
              (c₀.loopPow (N - Path.returnDegree p))) *
            ghostPath k (c₀.loopPow (Path.returnDegree p))) *
            ghostPath k ((c₀.loopPow (N - Path.returnDegree p)).comp
              (c₀.loopPow (Path.returnDegree p))) := by
          rw [← hN1, ← hN2]
      _ = realPath k (c₀.loopPow (N - Path.returnDegree p)) *
            ghostPath k ((c₀.loopPow (N - Path.returnDegree p)).comp
              (c₀.loopPow (Path.returnDegree p))) := by
          rw [realPath_comp_mul_ghostPath]
      _ = ghostPath k (c₀.loopPow (Path.returnDegree p)) := realPath_mul_ghostPath_comp k _ _
  · have hnot_pow : p ≠ c₀.loopPow (Path.returnDegree p) := by
      intro hpow
      have hrep : List.replicate (Path.returnDegree p) c₀ = Path.returnFactors p :=
        Path.eq_returnFactors_of_concatList (fun _ h ↦ (List.eq_of_mem_replicate h) ▸ hc₀)
          ((Path.concatList_replicate (Path.returnDegree p) c₀).trans hpow.symm)
      have hmem : μ ∈ List.replicate (Path.returnDegree p) c₀ := by rw [hrep, hsplit]; simp
      exact hne (List.eq_of_mem_replicate hmem)
    rw [ite_eq_right hnot_pow]
    have hμ_ret : μ.IsReturnPath :=
      Path.isReturnPath_of_mem_returnFactors p (by rw [hsplit]; simp)
    have hr_lt : r + 1 ≤ N := by
      have hlen := congrArg List.length hsplit
      simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
      have : (Path.returnFactors p).length < N := hpN
      omega
    have hp_decomp : p = (c₀.loopPow r).comp (μ.comp (Path.concatList L')) := by
      calc p = Path.concatList (Path.returnFactors p) := (Path.concatList_returnFactors p).symm
        _ = Path.concatList (List.replicate r c₀ ++ (μ :: L')) := by rw [hsplit]
        _ = (c₀.loopPow r).comp (μ.comp (Path.concatList L')) := by
            rw [Path.concatList_append, Path.concatList_replicate, Path.concatList_cons]
    have hN_decomp :
        c₀.loopPow N = (c₀.loopPow r).comp (c₀.comp (c₀.loopPow (N - (r + 1)))) := by
      have h1 : c₀ = c₀.loopPow 1 := by simp
      calc c₀.loopPow N = c₀.loopPow (r + (1 + (N - (r + 1)))) := by congr 1; omega
        _ = (c₀.loopPow r).comp ((c₀.loopPow 1).comp (c₀.loopPow (N - (r + 1)))) := by
            rw [_root_.Quiver.Path.loopPow_add, _root_.Quiver.Path.loopPow_add]
        _ = (c₀.loopPow r).comp (c₀.comp (c₀.loopPow (N - (r + 1)))) := by rw [← h1]
    suffices realPath k (c₀.loopPow N) * ghostPath k p = 0 by rw [this, zero_mul]
    rw [hN_decomp, hp_decomp, ghostPath_comp, ← mul_assoc, realPath_comp_mul_ghostPath,
      realPath_comp, ghostPath_comp]
    calc (realPath k (c₀.loopPow (N - (r + 1))) * realPath k c₀) *
          (ghostPath k μ * ghostPath k (Path.concatList L'))
      _ = realPath k (c₀.loopPow (N - (r + 1))) * (realPath k c₀ * ghostPath k μ) *
            ghostPath k (Path.concatList L') := by simp only [mul_assoc]
      _ = 0 := by
          rw [realPath_mul_ghostPath_of_isReturnPath k hc₀ hμ_ret, ite_eq_right hne.symm, mul_zero,
            zero_mul]

private theorem degree_reduction_no_vertices (x : ghostPathSpan k V)
    (hpos : 0 < ghostPathSubdeg k V x)
    (hno_vert : ∀ v : V, (ghostPathBasis k V).repr x ⟨v, v, .nil⟩ = 0) :
    ∃ (a b : NonUnitalLeavittPathAlgebra k V) (hx' : a * x.1 * b ∈ ghostPathSpan k V),
      a * x.1 * b ≠ 0 ∧ ghostPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < ghostPathSubdeg k V x := by
  classical
  set f := (ghostPathBasis k V).repr x
  set deg := ghostPathSubdeg k V x
  have hex_pos : ∃ p₀ ∈ f.support, 0 < p₀.2.2.length := by
    by_contra hall; push Not at hall
    have : deg ≤ 0 := Finset.sup_le hall
    omega
  obtain ⟨⟨u₀, w₀, p₀⟩, hp₀_mem, hp₀_pos⟩ := hex_pos
  have hfp₀ : f ⟨u₀, w₀, p₀⟩ ≠ 0 := Finsupp.mem_support_iff.mp hp₀_mem
  cases hp₀_eq : TauCeti.pathFirstArrowEquiv u₀ w₀ p₀ with
  | inl h =>
    obtain ⟨rfl⟩ := h
    have hnil : p₀ = .nil := by
      simpa [hp₀_eq] using ((TauCeti.pathFirstArrowEquiv u₀ u₀).symm_apply_apply p₀).symm
    subst hnil; simp at hp₀_pos
  | inr y₀ =>
    obtain ⟨v₁, e₀, p₀'⟩ := y₀
    have hp₀_decomp : p₀ = e₀.toPath.comp p₀' := by
      simpa [hp₀_eq] using ((TauCeti.pathFirstArrowEquiv u₀ w₀).symm_apply_apply p₀).symm
    obtain ⟨F, hF⟩ := exists_finset_sum_vertex_mul_eq_self k ({x.1} : Finset _)
    let b := ∑ v ∈ F, vertex k v
    have hxb : x.1 * b = x.1 := (hF x.1 (Finset.mem_singleton_self x.1)).2
    let a := arrow k e₀
    have hab_eq : a * x.1 * b = a * x.1 := by rw [mul_assoc, hxb]
    have hx'_mem : a * x.1 * b ∈ Submodule.span k
        {z | ∃ (u w : V) (p : Path u w), p.length ≤ deg - 1 ∧ z = ghostPath k p} := by
      rw [hab_eq, coe_eq_sum_ghostPathBasis_repr k V x, Finset.mul_sum]
      refine Submodule.sum_mem _ fun q hq ↦ ?_
      rw [mul_smul_comm]
      have hq_le : q.2.2.length ≤ deg := Finset.le_sup (f := fun t ↦ t.2.2.length) hq
      rcases q with ⟨u, w, p⟩
      cases hp_sp : TauCeti.pathFirstArrowEquiv u w p with
      | inl h =>
        obtain ⟨rfl⟩ := h
        have hnil : p = .nil := by
          simpa [hp_sp] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply p).symm
        subst hnil
        exact absurd (hno_vert u) (Finsupp.mem_support_iff.mp hq)
      | inr yp =>
        obtain ⟨v', e, p'⟩ := yp
        have hp_d : p = e.toPath.comp p' := by
          simpa [hp_sp] using ((TauCeti.pathFirstArrowEquiv u w).symm_apply_apply p).symm
        by_cases hu : u₀ = u
        · subst hu
          by_cases hstar : (⟨v₁, e₀⟩ : Star u₀) = ⟨v', e⟩
          · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar
            obtain rfl := eq_of_heq he
            dsimp only [a]
            rw [hp_d, ghostPath_comp, ghostPath_toPath, ← mul_assoc,
              arrow_mul_ghostArrow_self, vertex_mul_ghostPath]
            have hp'_le : p'.length ≤ deg - 1 := by
              dsimp only at hq_le
              rw [hp_d, _root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath] at hq_le
              omega
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v₁, w, p', hp'_le, rfl⟩)
          · dsimp only [a]
            rw [hp_d, ghostPath_comp, ghostPath_toPath, ← mul_assoc,
              arrow_mul_ghostArrow_of_star_ne k e₀ e hstar, zero_mul, smul_zero]
            exact Submodule.zero_mem _
        · dsimp only [a]
          rw [hp_d, ghostPath_comp, ghostPath_toPath, ← mul_assoc,
            arrow_mul_ghostArrow_of_source_ne k e₀ e hu, zero_mul, smul_zero]
          exact Submodule.zero_mem _
    have hx'_span : a * x.1 * b ∈ ghostPathSpan k V := by
      refine Submodule.span_mono ?_ hx'_mem
      rintro _ ⟨u, w, p, -, rfl⟩; exact ⟨⟨u, w, p⟩, rfl⟩
    have hx'_deg : ghostPathSubdeg k V ⟨a * x.1 * b, hx'_span⟩ < deg := by
      have hle := (ghostPathSubdeg_le_iff k V ⟨a * x.1 * b, hx'_span⟩ (deg - 1)).mpr hx'_mem
      omega
    refine ⟨a, b, hx'_span, ?_, hx'_deg⟩
    intro hzero
    have hax0 : a * x.1 = 0 := hab_eq ▸ hzero
    have hprod : realPath k p₀ * x.1 = realPath k p₀' * (a * x.1) := by
      rw [hp₀_decomp, realPath_comp, realPath_toPath, mul_assoc]
    have hproj := gradeProj_zero_realPath_mul_eq_repr_smul_vertex k V x ⟨u₀, w₀, p₀⟩
    dsimp only at hproj
    rw [hprod, hax0, mul_zero, map_zero] at hproj
    exact hfp₀ ((smul_vertex_eq_zero_iff k _ w₀).mp hproj.symm)

private theorem realPath_loopPow_mul_exit_path_eq_zero {v₀ x₁ y₁ z₁ : V}
    {c₀ : Path v₀ v₀} {q₁ : Path v₀ x₁} {e₁ : x₁ ⟶ y₁} {q₂ : Path y₁ v₀} {f₁ : x₁ ⟶ z₁}
    (hc₀_eq : c₀ = (q₁.cons e₁).comp q₂) (hstar_ne : (⟨z₁, f₁⟩ : Star x₁) ≠ ⟨y₁, e₁⟩)
    {r : ℕ} (hr : 0 < r) :
    realPath k (c₀.loopPow r) * ghostPath k (q₁.cons f₁) = 0 := by
  have hbase : realPath k c₀ * ghostPath k (q₁.cons f₁) = 0 := by
    have hc_d : c₀ = q₁.comp (e₁.toPath.comp q₂) := by
      rw [hc₀_eq, ← _root_.Quiver.Path.comp_toPath_eq_cons, _root_.Quiver.Path.comp_assoc]
    have hz_d : q₁.cons f₁ = q₁.comp f₁.toPath :=
      (_root_.Quiver.Path.comp_toPath_eq_cons q₁ f₁).symm
    rw [hc_d, hz_d, realPath_comp, realPath_comp, realPath_toPath, ghostPath_comp, ghostPath_toPath]
    calc (realPath k q₂ * arrow k e₁ * realPath k q₁) * (ghostPath k q₁ * ghostArrow k f₁)
      _ = realPath k q₂ * arrow k e₁ * (realPath k q₁ * ghostPath k q₁) * ghostArrow k f₁ := by
          simp only [mul_assoc]
      _ = realPath k q₂ * (arrow k e₁ * ghostArrow k f₁) := by
          rw [realPath_mul_ghostPath_self, mul_assoc (realPath k q₂), arrow_mul_vertex, mul_assoc]
      _ = 0 := by rw [arrow_mul_ghostArrow_of_star_ne k e₁ f₁ hstar_ne.symm, mul_zero]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hpow : c₀.loopPow (r' + 1) = c₀.comp (c₀.loopPow r') := by
    have h1 : c₀ = c₀.loopPow 1 := by simp
    rw [Nat.add_comm, _root_.Quiver.Path.loopPow_add, ← h1]
  rw [hpow, realPath_comp, mul_assoc, hbase, mul_zero]

private theorem corner_ghostPath_decomp (x : ghostPathSpan k V) (v₀ : V)
    (hk₀ : (ghostPathBasis k V).repr x ⟨v₀, v₀, .nil⟩ ≠ 0) :
    ∃ c : Path v₀ v₀ →₀ k,
      c .nil ≠ 0 ∧
      vertex k v₀ * x.1 * vertex k v₀ = ∑ p ∈ c.support, c p • ghostPath k p ∧
      vertex k v₀ * x.1 * vertex k v₀ ∈ ghostPathSpan k V ∧
      vertex k v₀ * x.1 * vertex k v₀ ≠ 0 := by
  classical
  set f := (ghostPathBasis k V).repr x
  let emb : Path v₀ v₀ → TauCeti.Quiver.TotalPath V := fun p ↦ ⟨v₀, v₀, p⟩
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ by
    obtain ⟨-, h1⟩ := Sigma.mk.inj h
    obtain ⟨-, h2⟩ := Sigma.mk.inj (eq_of_heq h1)
    exact eq_of_heq h2
  let c : Path v₀ v₀ →₀ k := f.comapDomain emb hemb_inj.injOn
  have hc_apply : ∀ p : Path v₀ v₀, c p = f ⟨v₀, v₀, p⟩ :=
    fun p ↦ Finsupp.comapDomain_apply _ _ _ p
  have hc_nil : c .nil ≠ 0 := by rw [hc_apply]; exact hk₀
  let y_val := vertex k v₀ * x.1 * vertex k v₀
  have hy_sum : y_val = ∑ p ∈ c.support, c p • ghostPath k p := by
    dsimp only [y_val]
    rw [coe_eq_sum_ghostPathBasis_repr k V x, Finset.mul_sum, Finset.sum_mul]
    have hsub : c.support.image emb ⊆ f.support := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [Finsupp.mem_support_iff] at hp ⊢
      rwa [hc_apply] at hp
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [emb]
      rw [← hc_apply p, mul_smul_comm, smul_mul_assoc, vertex_mul_ghostPath, ghostPath_mul_vertex]
    · rintro ⟨u, w, p⟩ hqf hnot
      rw [mul_smul_comm, smul_mul_assoc]
      suffices vertex k v₀ * ghostPath k p * vertex k v₀ = 0 by rw [this, smul_zero]
      by_cases huv : v₀ = u
      · subst huv
        have hwv : w ≠ v₀ := by
          rintro rfl
          apply hnot
          refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, hc_apply]
          exact Finsupp.mem_support_iff.mp hqf
        rw [vertex_mul_ghostPath, ← ghostPath_mul_vertex k p, mul_assoc,
          vertex_mul_of_ne k hwv, mul_zero]
      · rw [← vertex_mul_ghostPath k p, ← mul_assoc (vertex k v₀),
          vertex_mul_of_ne k huv, zero_mul, zero_mul]
  have hy_span : y_val ∈ ghostPathSpan k V := by
    rw [hy_sum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (ghostPath_mem_ghostPathSpan k p)
  have hy_ne : y_val ≠ 0 := by
    intro hy0
    have hproj : gradeProj k V 0 (realPath k (.nil : Path v₀ v₀) * y_val) = 0 := by
      rw [hy0, mul_zero, map_zero]
    rw [hy_sum, Finset.mul_sum, map_sum, Finset.sum_eq_single (.nil : Path v₀ v₀)] at hproj
    · rw [mul_smul_comm, map_smul] at hproj
      have h0 := gradeProj_zero_realPath_mul_ghostPath k ⟨v₀, v₀, .nil⟩ ⟨v₀, v₀, .nil⟩
      dsimp only at h0; rw [ite_eq_left rfl] at h0; rw [h0] at hproj
      exact hc_nil ((smul_vertex_eq_zero_iff k _ v₀).mp hproj)
    · intro p _ hp_ne
      rw [mul_smul_comm, map_smul]
      have hne_tot : (⟨v₀, v₀, p⟩ : TauCeti.Quiver.TotalPath V) ≠ ⟨v₀, v₀, .nil⟩ :=
        fun h ↦ hp_ne (hemb_inj h)
      have h0 := gradeProj_zero_realPath_mul_ghostPath k ⟨v₀, v₀, .nil⟩ ⟨v₀, v₀, p⟩
      dsimp only at h0; rw [ite_eq_right hne_tot] at h0; rw [h0, smul_zero]
    · intro habs; exact absurd (Finsupp.mem_support_iff.mpr hc_nil) habs
  exact ⟨c, hc_nil, hy_sum, hy_span, hy_ne⟩

private theorem degree_reduction_with_vertex (hL : EveryCycleHasExit V)
    (x : ghostPathSpan k V) (hpos : 0 < ghostPathSubdeg k V x) (v₀ : V)
    (hk₀ : (ghostPathBasis k V).repr x ⟨v₀, v₀, .nil⟩ ≠ 0) :
    ∃ (a b : NonUnitalLeavittPathAlgebra k V) (hx' : a * x.1 * b ∈ ghostPathSpan k V),
      a * x.1 * b ≠ 0 ∧ ghostPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < ghostPathSubdeg k V x := by
  classical
  set deg := ghostPathSubdeg k V x
  let y_val := vertex k v₀ * x.1 * vertex k v₀
  obtain ⟨c, hc_nil, hy_sum, hy_span, hy_ne⟩ := corner_ghostPath_decomp k x v₀ hk₀
  change y_val = _ at hy_sum
  by_cases hlt : ghostPathSubdeg k V ⟨y_val, hy_span⟩ < deg
  · exact ⟨vertex k v₀, vertex k v₀, hy_span, hy_ne, hlt⟩
  · -- Case B.2: `ghostPathSubdeg ⟨y_val, hy_span⟩ = deg > 0`.
    have hex_p1 : ∃ p₁ ∈ c.support, 0 < p₁.length := by
      by_contra hall; push Not at hall
      have h0_mem : y_val ∈ Submodule.span k
          {z | ∃ (u w : V) (p : Path u w), p.length ≤ 0 ∧ z = ghostPath k p} := by
        rw [hy_sum]
        exact Submodule.sum_mem _ fun p hp ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨v₀, v₀, p, hall p hp, rfl⟩)
      have hle0 := (ghostPathSubdeg_le_iff k V ⟨y_val, hy_span⟩ 0).mpr h0_mem
      omega
    obtain ⟨p₁, _, hp₁_pos⟩ := hex_p1
    obtain ⟨μ, -, -, hμ_ret⟩ := _root_.Quiver.Path.exists_isReturnPath_of_length_pos hp₁_pos
    obtain ⟨c₀, hc₀_ret, hc₀_exit⟩ :=
      everyCycleHasExit_iff_forall_nonempty_isReturnPath_exists_hasExit.mp hL v₀ ⟨μ, hμ_ret⟩
    obtain ⟨x₁, y₁, z₁, q₁, e₁, q₂, f₁, hc₀_eq, hstar_ne⟩ := hc₀_exit
    let z : Path v₀ z₁ := q₁.cons f₁
    let N : ℕ := c.support.sup Path.returnDegree + 1
    let suppD := (Finset.range N).filter fun m ↦ c (c₀.loopPow m) ≠ 0
    have h0_suppD : 0 ∈ suppD :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa using hc_nil⟩
    let R := suppD.max' ⟨0, h0_suppD⟩
    have hR_mem : R ∈ suppD := Finset.max'_mem suppD ⟨0, h0_suppD⟩
    obtain ⟨hR_range, hcR_ne⟩ := Finset.mem_filter.mp hR_mem
    have hR_lt_N : R < N := Finset.mem_range.mp hR_range
    have hcR_supp : c₀.loopPow R ∈ c.support := Finsupp.mem_support_iff.mpr hcR_ne
    let a := realPath k z * realPath k (c₀.loopPow R) * realPath k (c₀.loopPow N) * vertex k v₀
    let b := vertex k v₀ * ghostPath k (c₀.loopPow N) * ghostPath k z
    have hab_collapse : a * x.1 * b = c (c₀.loopPow R) • vertex k z₁ := by
      have hassoc_y : a * x.1 * b =
          realPath k z * (realPath k (c₀.loopPow R) *
            (realPath k (c₀.loopPow N) * y_val * ghostPath k (c₀.loopPow N))) * ghostPath k z := by
        dsimp only [a, b, y_val]; simp only [mul_assoc]
      rw [hassoc_y, hy_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single (c₀.loopPow R)]
      · have hrd_cR : Path.returnDegree (c₀.loopPow R) = R := by
          rw [← Path.concatList_replicate R c₀]
          have hrep := Path.eq_returnFactors_of_concatList (L := List.replicate R c₀)
            (fun _ h ↦ by rw [List.eq_of_mem_replicate h]; exact hc₀_ret) rfl
          rw [Path.returnDegree_def, ← hrep, List.length_replicate]
        have hpN : Path.returnDegree (c₀.loopPow R) < N := by rw [hrd_cR]; exact hR_lt_N
        rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
        congr 1
        rw [loopPow_sandwich_of_returnDegree_lt k hc₀_ret hpN,
          ite_eq_left (by rw [hrd_cR]), realPath_mul_ghostPath_self,
          realPath_mul_vertex, realPath_mul_ghostPath_self]
      · intro p hp hp_ne
        have hpN : Path.returnDegree p < N :=
          Nat.lt_succ_of_le (Finset.le_sup (f := Path.returnDegree) hp)
        rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          loopPow_sandwich_of_returnDegree_lt k hc₀_ret hpN]
        by_cases hpow : p = c₀.loopPow (Path.returnDegree p)
        · rw [ite_eq_left hpow]
          set m := Path.returnDegree p
          have hm_mem : m ∈ suppD := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, by
            rw [← hpow]; exact Finsupp.mem_support_iff.mp hp⟩
          have hm_le_R : m ≤ R := Finset.le_max' suppD m hm_mem
          have hm_ne_R : m ≠ R := fun h ↦ hp_ne (h ▸ hpow)
          have hm_lt_R : m < R := Nat.lt_of_le_of_ne hm_le_R hm_ne_R
          have hR_split : c₀.loopPow R = (c₀.loopPow m).comp (c₀.loopPow (R - m)) := by
            rw [← _root_.Quiver.Path.loopPow_add, Nat.add_sub_of_le hm_le_R]
          rw [hpow, hR_split, realPath_comp_mul_ghostPath]
          calc c (c₀.loopPow m) • (realPath k z * realPath k (c₀.loopPow (R - m)) * ghostPath k z)
            _ = c (c₀.loopPow m) • (realPath k z *
                  (realPath k (c₀.loopPow (R - m)) * ghostPath k z)) := by simp only [mul_assoc]
            _ = 0 := by
                rw [realPath_loopPow_mul_exit_path_eq_zero k hc₀_eq hstar_ne (by omega),
                  mul_zero, smul_zero]
        · rw [ite_eq_right hpow, mul_zero, mul_zero, zero_mul, smul_zero]
      · intro habs; exact absurd hcR_supp habs
    have hx'_mem0 : a * x.1 * b ∈ Submodule.span k
        {w | ∃ (u v : V) (p : Path u v), p.length ≤ 0 ∧ w = ghostPath k p} := by
      rw [hab_collapse]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z₁, z₁, .nil, le_rfl, rfl⟩)
    have hx'_span : a * x.1 * b ∈ ghostPathSpan k V := by
      rw [hab_collapse]
      exact Submodule.smul_mem _ _ (vertex_mem_ghostPathSpan k z₁)
    have hx'_deg : ghostPathSubdeg k V ⟨a * x.1 * b, hx'_span⟩ < deg := by
      have hle0 := (ghostPathSubdeg_le_iff k V ⟨a * x.1 * b, hx'_span⟩ 0).mpr hx'_mem0
      omega
    refine ⟨a, b, hx'_span, ?_, hx'_deg⟩
    rw [hab_collapse]
    exact fun h0 ↦ hcR_ne ((smul_vertex_eq_zero_iff k _ z₁).mp h0)

/-- **Degree reduction in `ghostPathSpan k V` under Condition (L)**: over any commutative ring `k`,
if `EveryCycleHasExit V` and `x : ghostPathSpan k V` has `0 < ghostPathSubdeg k V x`, then there
exist `a b : NonUnitalLeavittPathAlgebra k V` and `hx' : a * x.1 * b ∈ ghostPathSpan k V` such that
`a * x.1 * b ≠ 0` and `ghostPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < ghostPathSubdeg k V x`. -/
theorem exists_mul_mem_ghostPathSpan_subdeg_lt (hL : EveryCycleHasExit V)
    (x : ghostPathSpan k V) (hpos : 0 < ghostPathSubdeg k V x) :
    ∃ (a b : NonUnitalLeavittPathAlgebra k V) (hx' : a * x.1 * b ∈ ghostPathSpan k V),
      a * x.1 * b ≠ 0 ∧ ghostPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < ghostPathSubdeg k V x := by
  by_cases hno_vert : ∀ v : V, (ghostPathBasis k V).repr x ⟨v, v, .nil⟩ = 0
  · exact degree_reduction_no_vertices k x hpos hno_vert
  · push Not at hno_vert
    obtain ⟨v₀, hv₀⟩ := hno_vert
    exact degree_reduction_with_vertex k hL x hpos v₀ hv₀

/-- **Dual degree reduction in `realPathSpan k V` under Condition (L)**: over any commutative ring
`k`, if `EveryCycleHasExit V` and `x : realPathSpan k V` has `0 < realPathSubdeg k V x`, then there
exist `a b : NonUnitalLeavittPathAlgebra k V` and `hx' : a * x.1 * b ∈ realPathSpan k V` such that
`a * x.1 * b ≠ 0` and `realPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < realPathSubdeg k V x`. -/
theorem exists_mul_mem_realPathSpan_subdeg_lt (hL : EveryCycleHasExit V)
    (x : realPathSpan k V) (hpos : 0 < realPathSubdeg k V x) :
    ∃ (a b : NonUnitalLeavittPathAlgebra k V) (hx' : a * x.1 * b ∈ realPathSpan k V),
      a * x.1 * b ≠ 0 ∧ realPathSubdeg k V ⟨a * x.1 * b, hx'⟩ < realPathSubdeg k V x := by
  let y : ghostPathSpan k V := ⟨invol k V x.1, invol_mem_ghostPathSpan k x.2⟩
  have hy_pos : 0 < ghostPathSubdeg k V y := by rwa [ghostPathSubdeg_invol]
  obtain ⟨a', b', hy', hne', hlt'⟩ := exists_mul_mem_ghostPathSpan_subdeg_lt k hL y hy_pos
  let a := invol k V b'
  let b := invol k V a'
  have heq : a * x.1 * b = invol k V (a' * y.1 * b') := by
    dsimp only [a, b, y]
    rw [invol_mul, invol_mul, invol_invol, mul_assoc]
  have hx' : a * x.1 * b ∈ realPathSpan k V := heq ▸ invol_mem_realPathSpan k hy'
  refine ⟨a, b, hx', ?_, ?_⟩
  · rw [heq]; exact fun h0 ↦ hne' ((invol k V).injective (h0.trans (map_zero _).symm))
  · have hsub : (⟨a * x.1 * b, hx'⟩ : realPathSpan k V) =
        ⟨invol k V (a' * y.1 * b'), invol_mem_realPathSpan k hy'⟩ := Subtype.ext heq
    rw [hsub, realPathSubdeg_invol k V ⟨a' * y.1 * b', hy'⟩]
    exact hlt'.trans_eq (ghostPathSubdeg_invol k V x)

end DegreeReduction

/-! ### 2. Degree-zero cornering and vertex extraction over fields -/

section VertexExtraction

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V]

/-- Every nonzero element `x : ghostPathSpan k V` with `ghostPathSubdeg k V x = 0` corners onto a
nonzero scalar multiple `r • vertex k v` (`r ≠ 0`). -/
theorem exists_vertex_corner_eq_smul_of_subdeg_eq_zero (x : ghostPathSpan k V)
    (hdeg0 : ghostPathSubdeg k V x = 0) (hne : x.1 ≠ 0) :
    ∃ (v : V) (r : k), r ≠ 0 ∧ vertex k v * x.1 * vertex k v = r • vertex k v := by
  classical
  set f := (ghostPathBasis k V).repr x
  have hf_ne : f ≠ 0 := fun h0 ↦ hne (by
    have hx0 : x = 0 := (ghostPathBasis k V).repr.injective (h0.trans (map_zero _).symm)
    exact congrArg Subtype.val hx0)
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hf_ne
  have hlen_le : ∀ q ∈ f.support, q.2.2.length ≤ 0 := fun q hq ↦
    (length_le_ghostPathSubdeg_of_mem_support k V hq).trans hdeg0.le
  have hq₀_nil : ∃ v : V, q₀ = ⟨v, v, .nil⟩ := by
    rcases q₀ with ⟨u, w, p⟩
    have hp0 : p.length ≤ 0 := hlen_le ⟨u, w, p⟩ hq₀
    cases p with
    | nil => exact ⟨u, rfl⟩
    | cons p' e => simp at hp0
  obtain ⟨v, rfl⟩ := hq₀_nil
  refine ⟨v, f ⟨v, v, .nil⟩, Finsupp.mem_support_iff.mp hq₀, ?_⟩
  rw [coe_eq_sum_ghostPathBasis_repr k V x, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_eq_single (⟨v, v, .nil⟩ : TauCeti.Quiver.TotalPath V)]
  · rw [mul_smul_comm, smul_mul_assoc, ghostPath_nil, vertex_mul_self, vertex_mul_self]
  · intro q hq hqv
    have hq0 : q.2.2.length ≤ 0 := hlen_le q hq
    rcases q with ⟨u, w, p⟩
    cases p with
    | nil =>
      have huv : u ≠ v := fun h ↦ hqv (by subst h; rfl)
      rw [mul_smul_comm, smul_mul_assoc, ghostPath_nil, vertex_mul_of_ne k huv.symm, zero_mul,
        smul_zero]
    | cons p' e => simp at hq0
  · intro habs; exact absurd hq₀ habs

end VertexExtraction

section FieldCorollaries

variable (K : Type w) [Field K] {V : Type u} [Quiver.{v} V]

/-- **Vertex extraction on `ghostPathSpan K V`** under Condition (L): over a field `K`, for any
nonzero `α ∈ ghostPathSpan K V`, there exist `a, b : NonUnitalLeavittPathAlgebra K V` and `v : V`
such that `a * α * b = vertex K v`. -/
theorem exists_mul_eq_vertex_of_mem_ghostPathSpan (hL : EveryCycleHasExit V)
    {α : NonUnitalLeavittPathAlgebra K V} (hα : α ∈ ghostPathSpan K V) (hne : α ≠ 0) :
    ∃ (a b : NonUnitalLeavittPathAlgebra K V) (v : V), a * α * b = vertex K v := by
  suffices ∀ (n : ℕ) (x : ghostPathSpan K V), ghostPathSubdeg K V x = n → x.1 ≠ 0 →
      ∃ (a b : NonUnitalLeavittPathAlgebra K V) (v : V), a * x.1 * b = vertex K v from
    this (ghostPathSubdeg K V ⟨α, hα⟩) ⟨α, hα⟩ rfl hne
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro x hdeg hx_ne
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨v, r, hr_ne, hcorner⟩ := exists_vertex_corner_eq_smul_of_subdeg_eq_zero K x hdeg hx_ne
    refine ⟨r⁻¹ • vertex K v, vertex K v, v, ?_⟩
    rw [smul_mul_assoc, smul_mul_assoc, hcorner, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  · have hpos : 0 < ghostPathSubdeg K V x := by omega
    obtain ⟨a₁, b₁, hx', hne', hlt'⟩ := exists_mul_mem_ghostPathSpan_subdeg_lt K hL x hpos
    obtain ⟨a₂, b₂, v, hv⟩ :=
      ih (ghostPathSubdeg K V ⟨a₁ * x.1 * b₁, hx'⟩) (hdeg ▸ hlt') ⟨a₁ * x.1 * b₁, hx'⟩ rfl hne'
    refine ⟨a₂ * a₁, b₁ * b₂, v, ?_⟩
    calc (a₂ * a₁) * x.1 * (b₁ * b₂)
      _ = a₂ * (a₁ * x.1 * b₁) * b₂ := by simp only [mul_assoc]
      _ = vertex K v := hv

/-- **Ideal vertex intersection for `ghostPathSpan K V`**: under Condition (L), any two-sided ideal
`J` of `NonUnitalLeavittPathAlgebra K V` containing a nonzero element of `ghostPathSpan K V`
contains some `vertex K v`. -/
theorem exists_vertex_mem_of_mem_ghostPathSpan (hL : EveryCycleHasExit V)
    {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra K V)}
    {α : NonUnitalLeavittPathAlgebra K V} (hαJ : α ∈ J)
    (hα : α ∈ ghostPathSpan K V) (hne : α ≠ 0) :
    ∃ v : V, vertex K v ∈ J := by
  obtain ⟨a, b, v, hv⟩ := exists_mul_eq_vertex_of_mem_ghostPathSpan K hL hα hne
  exact ⟨v, hv ▸ J.mul_mem_right _ b (J.mul_mem_left a _ hαJ)⟩

/-- **Dual vertex extraction on `realPathSpan K V`** under Condition (L): over a field `K`, for any
nonzero `α ∈ realPathSpan K V`, there exist `a, b : NonUnitalLeavittPathAlgebra K V` and `v : V`
such that `a * α * b = vertex K v`. -/
theorem exists_mul_eq_vertex_of_mem_realPathSpan (hL : EveryCycleHasExit V)
    {α : NonUnitalLeavittPathAlgebra K V} (hα : α ∈ realPathSpan K V) (hne : α ≠ 0) :
    ∃ (a b : NonUnitalLeavittPathAlgebra K V) (v : V), a * α * b = vertex K v := by
  have hinv_mem : invol K V α ∈ ghostPathSpan K V := invol_mem_ghostPathSpan K hα
  have hinv_ne : invol K V α ≠ 0 :=
    fun h0 ↦ hne ((invol K V).injective (h0.trans (map_zero _).symm))
  obtain ⟨a', b', v, hv⟩ := exists_mul_eq_vertex_of_mem_ghostPathSpan K hL hinv_mem hinv_ne
  refine ⟨invol K V b', invol K V a', v, ?_⟩
  have h1 := congrArg (invol K V) hv
  rw [invol_mul, invol_mul, invol_invol, invol_vertex, ← mul_assoc] at h1
  exact h1

/-- **Dual ideal vertex intersection for `realPathSpan K V`**: under Condition (L), any two-sided
ideal `J` of `NonUnitalLeavittPathAlgebra K V` containing a nonzero element of `realPathSpan K V`
contains some `vertex K v`. -/
theorem exists_vertex_mem_of_mem_realPathSpan (hL : EveryCycleHasExit V)
    {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra K V)}
    {α : NonUnitalLeavittPathAlgebra K V} (hαJ : α ∈ J)
    (hα : α ∈ realPathSpan K V) (hne : α ≠ 0) :
    ∃ v : V, vertex K v ∈ J := by
  obtain ⟨a, b, v, hv⟩ := exists_mul_eq_vertex_of_mem_realPathSpan K hL hα hne
  exact ⟨v, hv ▸ J.mul_mem_right _ b (J.mul_mem_left a _ hαJ)⟩

end FieldCorollaries

end PaperLib.Quiver.NonUnitalLeavittPathAlgebra
