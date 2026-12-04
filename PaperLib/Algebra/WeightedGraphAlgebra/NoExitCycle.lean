module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic
public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Reduction
public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.MatrixDecomp

/-!
# No-Exit Cycle Ideals, Reduction Theorem, Matrix–Laurent Decomposition, and Idempotent-Free Ideals

Umbrella module assembling the structure theory of the no-exit cycle ideal `noExitCycleIdeal k V`
($I(P_c(V))$) in a row-finite unweighted Leavitt path algebra `Quiver.RowFiniteLeavittPathAlgebra`:

* `PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic`: no-exit cycles, cycle classes
  `NoExitCycleClass V`, target paths `NoExitTargetPath γ`, real/ghost path evaluation, real-ghost
  monomial spanning, vertex nonvanishing, and `noExitCycleIdeal`.
* `PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Reduction`: Abrams–Ara–Siles Molina
  Theorem 2.2.11 (`reduction_theorem`), hereditary-saturated closure, complement subquiver
  `HereditaryCompl`, and quotient homomorphism `hereditaryQuotientHom` with exact kernel.
* `PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.MatrixDecomp`: Abrams–Ara–Siles Molina
  Theorem 2.7.3 (`noExitCycleMatrixHom`, `noExitCycleRep`, `noExitCycleMatrixHom_injective`,
  `range_noExitCycleMatrixHom`, `noExitCycleSubalgebra`, `noExitCycleMatrixEquiv`).
* **This module**: Abrams–Ara–Siles Molina Proposition 2.7.9
  (`le_noExitCycleIdeal_of_no_nonzero_idempotent`) and concrete non-vacuity / separation witnesses
  on `WeightedRoseQuiver 1`, `DisjointTwoLoopsQuiver`, `CompleteTwoQuiver`, and `AcyclicTwoQuiver`.

## Main declarations

* `Quiver.RowFiniteLeavittPathAlgebra.exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal`
* `Quiver.RowFiniteLeavittPathAlgebra.le_noExitCycleIdeal_of_no_nonzero_idempotent`
* `Quiver.AcyclicTwoQuiver`, `Quiver.isNoExitCycle_weightedRoseOne_loop`,
  `Quiver.noExitCycleVertices_weightedRoseOne`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleIdeal_weightedRoseOne`,
  `Quiver.nontrivial_noExitCycleClass_disjointTwoLoops`,
  `Quiver.noExitCycleVertices_completeTwo`, `Quiver.noExitCycleVertices_acyclicTwo`,
  `Quiver.RowFiniteLeavittPathAlgebra.eq_bot_of_no_nonzero_idempotent_acyclicTwo`.
-/

@[expose] public section

namespace Quiver

universe u v w

namespace RowFiniteLeavittPathAlgebra

/-! ### 1. Idempotent-free ideals are contained in `noExitCycleIdeal` (Proposition 2.7.9) -/

section IdempotentFreeIdeals

/-- Every element `z ∈ noExitCycleIdeal k V` admits a length threshold `N : ℕ` such that
`ghostPath α * z = 0` for every path `α : Path u w` staying outside `noExitCycleVertices V` that
either has length `≥ N` or terminates at a sink. -/
theorem exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal
    {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]
    {z : RowFiniteLeavittPathAlgebra k V} (hz : z ∈ noExitCycleIdeal k V) :
    ∃ N : ℕ, ∀ {u w : V} (α : Path u w),
      (∀ x ∈ α.vertices, x ∉ noExitCycleVertices V) →
      (N ≤ α.length ∨ TauCeti.Quiver.IsSink w) →
      ghostPath (k := k) α * z = 0 := by
  classical
  have hz' : z ∈ Set.range (noExitCycleMatrixHom k V) :=
    (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) z).mpr hz
  obtain ⟨M, rfl⟩ := hz'
  refine ⟨1 + M.support.sup (fun γ ↦ (M.component γ).rowSupport.sup (fun p ↦ p.path.length)),
    fun {u w} α hnot hcond ↦ ?_⟩
  rw [noExitCycleMatrixHom_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [← Matrix.FinSuppMatrix.sum_single_eq (M.component γ), evalMatrixComponent_sum,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [evalMatrixComponent_single, ← mul_assoc, ← mul_assoc]
  have hzero : ghostPath (k := k) α * realPath pq.1.path = 0 := by
    by_cases hsrc : u = pq.1.source
    · subst hsrc
      rcases ghostPath_mul_realPath_trichotomy (k := k) α pq.1.path with ⟨r, hr⟩ | ⟨r, hr⟩ | h0
      · exfalso
        rcases hcond with hlen | hsink
        · have hmem_row : pq.1 ∈ (M.component γ).rowSupport :=
            Matrix.FinSuppMatrix.mem_rowSupport_iff.mpr ⟨pq.2, Finsupp.mem_support_iff.mp hpq⟩
          have hle1 : pq.1.path.length ≤
              (M.component γ).rowSupport.sup (fun p ↦ p.path.length) :=
            Finset.le_sup (f := fun p : NoExitTargetPath γ ↦ p.path.length) hmem_row
          have hle2 : (M.component γ).rowSupport.sup (fun p ↦ p.path.length) ≤
              M.support.sup (fun γ ↦ (M.component γ).rowSupport.sup (fun p ↦ p.path.length)) :=
            Finset.le_sup (f := fun γ ↦ (M.component γ).rowSupport.sup (fun p ↦ p.path.length)) hγ
          have hlen_p := congrArg Path.length hr
          rw [Path.length_comp] at hlen_p
          omega
        · have hw_ne : w ≠ γ.baseVertex := fun heq ↦
            hnot w (Path.end_mem_vertices α) (heq ▸ γ.baseVertex_mem)
          exact hw_ne (hsink.eq_of_path r)
      · exfalso
        apply hnot γ.baseVertex _ γ.baseVertex_mem
        rw [hr, Path.vertices_comp]
        exact List.mem_append_right _ (Path.start_mem_vertices r)
      · exact h0
    · exact ghostPath_mul_realPath_of_source_ne hsrc α pq.1.path
  rw [hzero, zero_mul, zero_mul]

/-- From any vertex `v` in a quiver `W` and any target length `n`, there exists a directed path
starting at `v` that either has length `n` or ends at a sink. -/
private theorem exists_path_length_or_sink {W : Type*} [Quiver W] (v : W) :
    ∀ n : ℕ, ∃ (w : W) (p : Path v w), p.length = n ∨ TauCeti.Quiver.IsSink w
  | 0 => ⟨v, Path.nil, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨w, p, hlen | hsink⟩ := exists_path_length_or_sink v n
    · by_cases hs : TauCeti.Quiver.IsSink w
      · exact ⟨w, p, Or.inr hs⟩
      · obtain ⟨⟨w', e⟩⟩ := not_isSink_iff_nonempty_star.mp hs
        exact ⟨w', p.cons e, Or.inl (by rw [Path.length_cons, hlen])⟩
    · exact ⟨w, p, Or.inr hsink⟩

private theorem mapPath_cyclePowNat {V : Type u} [Quiver.{v} V] {H : Set V}
    {v : HereditaryCompl H} (c : Path v v) (m : ℕ) :
    (HereditaryCompl.incl H).mapPath (c.cyclePowNat m) =
      ((HereditaryCompl.incl H).mapPath c).cyclePowNat m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Path.cyclePowNat_succ, Path.cyclePowNat_succ, Prefunctor.mapPath_comp, ih]

/-- In the Leavitt path algebra of a row-finite quiver `V` over a field `K`, every two-sided ideal
containing no nonzero idempotents is contained in `noExitCycleIdeal K V`. -/
theorem le_noExitCycleIdeal_of_no_nonzero_idempotent
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)}
    (hidem : ∀ e ∈ I, IsIdempotentElem e → e = 0) :
    I ≤ noExitCycleIdeal K V := by
  let H : HereditarySaturatedSet V := hereditarySaturatedClosure (noExitCycleVertices V)
  have hIeq : vertexIdeal K (H : Set V) = noExitCycleIdeal K V := by
    rw [vertexIdeal_hereditarySaturatedClosure_eq K isHereditarySet_noExitCycleVertices]
    rfl
  intro x hxI
  by_contra hxnot
  have hπx : hereditaryQuotientHom K H x ≠ 0 := fun h0 ↦
    hxnot (hIeq ▸ (hereditaryQuotientHom_eq_zero_iff K hrow H).mp h0)
  obtain ⟨a', b', hred⟩ := reduction_theorem (hrow.hereditaryCompl (H : Set V)) hπx
  obtain ⟨a, rfl⟩ := hereditaryQuotientHom_surjective K H a'
  obtain ⟨b, rfl⟩ := hereditaryQuotientHom_surjective K H b'
  let y : RowFiniteLeavittPathAlgebra K V := a * x * b
  have hyI : y ∈ I := I.mul_mem_right _ b (I.mul_mem_left a _ hxI)
  have hπy : hereditaryQuotientHom K H a * hereditaryQuotientHom K H x *
      hereditaryQuotientHom K H b = hereditaryQuotientHom K H y := by
    simp only [y, map_mul]
  rw [hπy] at hred
  rcases hred with ⟨v', hv'⟩ | ⟨v', c', s, coeff, hc', h0s, hcoeff0, hsum⟩
  · let z : RowFiniteLeavittPathAlgebra K V := y - vertex v'.val
    have hz : z ∈ noExitCycleIdeal K V := by
      rw [← hIeq, ← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hv',
        hereditaryQuotientHom_vertex_of_notMem K H v'.notMem, sub_self]
    obtain ⟨N, hN⟩ := exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal hz
    obtain ⟨w', α', hα'⟩ := exists_path_length_or_sink v' N
    let α : Path v'.val w'.val := (HereditaryCompl.incl (H : Set V)).mapPath α'
    have hα_not : ∀ u ∈ α.vertices, u ∉ noExitCycleVertices V := fun u hu hmem ↦
      HereditaryCompl.mapPath_vertex_notMem α' hu (subset_hereditarySaturatedClosure _ hmem)
    have hα_cond : N ≤ α.length ∨ TauCeti.Quiver.IsSink w'.val := by
      rcases hα' with hlen | hsink
      · left
        have hlen' : α.length = α'.length := HereditaryCompl.length_mapPath α'
        omega
      · right
        exact (isSink_hereditaryCompl_iff hrow H.isSaturatedSet w').mp hsink
    have hkill : ghostPath (k := K) α * z = 0 := hN α hα_not hα_cond
    have hw_eq : ghostPath (k := K) α * y * realPath α = vertex w'.val := by
      have hyz : y = z + vertex v'.val := (sub_add_cancel y _).symm
      rw [hyz, mul_add, hkill, zero_add, ghostPath_mul_vertex, ghostPath_mul_realPath_self]
    have hwI : vertex (k := K) w'.val ∈ I :=
      hw_eq ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)
    exact vertex_ne_zero (k := K) w'.val (hidem _ hwI (vertex_mul_self w'.val))
  · let c : Path v'.val v'.val := (HereditaryCompl.incl (H : Set V)).mapPath c'
    have hc_cyc : c.IsCycle := HereditaryCompl.isCycle_mapPath hc'.isCycle
    let p_sum : RowFiniteLeavittPathAlgebra K V :=
      ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)
    have hπp : hereditaryQuotientHom K H p_sum =
        ∑ m ∈ s, coeff m • realPath (c'.cyclePowNat m) := by
      simp only [p_sum, map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      have hmp : (HereditaryCompl.incl (H : Set V)).mapPath (c'.cyclePowNat m) =
          c.cyclePowNat m := mapPath_cyclePowNat c' m
      rw [← hmp]
      exact hereditaryQuotientHom_realPath_mapPath K H (c'.cyclePowNat m)
    let z : RowFiniteLeavittPathAlgebra K V := y - p_sum
    have hz : z ∈ noExitCycleIdeal K V := by
      rw [← hIeq, ← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hsum, hπp, sub_self]
    obtain ⟨N, hN⟩ := exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal hz
    have hc_exit : c.HasExit := by
      by_contra hno
      have hv_mem : v'.val ∈ noExitCycleVertices V :=
        mem_noExitCycleVertices_iff_exists_based.mpr ⟨c, ⟨hc_cyc, hno⟩⟩
      exact v'.notMem (subset_hereditarySaturatedClosure _ hv_mem)
    obtain ⟨a₀, b₀, w₂, c₁, e, c₂, f, hc_eq, hfe⟩ := Path.hasExit_iff.mp hc_exit
    let γ_path : Path v'.val a₀ := (c.cyclePowNat N).comp c₁
    let δ : Path v'.val w₂ := γ_path.cons f
    have hc_not : ∀ u ∈ c.vertices, u ∉ noExitCycleVertices V := fun u hu hmem ↦
      HereditaryCompl.mapPath_vertex_notMem c' hu (subset_hereditarySaturatedClosure _ hmem)
    have hpow_not : ∀ n, ∀ u ∈ (c.cyclePowNat n).vertices, u ∉ noExitCycleVertices V := by
      intro n
      induction n with
      | zero =>
        intro u hu
        simp only [Path.cyclePowNat_zero, Path.vertices_nil, List.mem_singleton] at hu
        exact hu ▸ hc_not v'.val (Path.start_mem_vertices c)
      | succ n ih =>
        intro u hu
        rw [Path.cyclePowNat_succ, Path.vertices_comp, List.mem_append] at hu
        rcases hu with h1 | h2
        · exact ih u (List.mem_of_mem_dropLast h1)
        · exact hc_not u h2
    have hγ_not : ∀ u ∈ γ_path.vertices, u ∉ noExitCycleVertices V := by
      intro u hu
      rw [Path.vertices_comp, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpow_not N u (List.mem_of_mem_dropLast h1)
      · apply hc_not u
        rw [hc_eq, Path.vertices_comp, List.mem_append]
        left
        have hdrop : (c₁.cons e).vertices.dropLast = c₁.vertices := by
          rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        rw [hdrop]; exact h2
    have hγ_len : N ≤ γ_path.length := by
      have hclen : 1 ≤ c.length := hc_cyc.1
      have hpow_len : ∀ n, (c.cyclePowNat n).length = n * c.length := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Path.cyclePowNat_succ, Path.length_comp, ih, Nat.succ_mul]
      rw [Path.length_comp, hpow_len]
      nlinarith
    have hkill_z : ghostPath (k := K) δ * z = 0 := by
      rw [ghostPath_cons, mul_assoc, hN γ_path hγ_not (Or.inl hγ_len), mul_zero]
    have hkill_pos : ∀ m : ℕ, 0 < m →
        ghostPath (k := K) δ * realPath (c.cyclePowNat m) * realPath δ = 0 := by
      intro m hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have hcomm : (c.cyclePowNat (m' + 1)).comp (c.cyclePowNat N) =
          (c.cyclePowNat N).comp (c.cyclePowNat (m' + 1)) := by
        rw [← Path.cyclePowNat_add, ← Path.cyclePowNat_add, Nat.add_comm]
      have hpow1 : c.cyclePowNat (m' + 1) = c.comp (c.cyclePowNat m') := by
        rw [Nat.add_comm m' 1, Path.cyclePowNat_add,
          show c.cyclePowNat 1 = c by rw [Path.cyclePowNat_succ, Path.cyclePowNat_zero,
            Path.nil_comp]]
      have hcomp : (c.cyclePowNat (m' + 1)).comp δ =
          ((c.cyclePowNat N).comp (((c₁.cons e).comp c₂).comp
            ((c.cyclePowNat m').comp c₁))).cons f := by
        calc (c.cyclePowNat (m' + 1)).comp δ
            = (((c.cyclePowNat (m' + 1)).comp (c.cyclePowNat N)).comp c₁).cons f := by
              simp only [δ, γ_path, Path.comp_cons, Path.comp_assoc]
          _ = (((c.cyclePowNat N).comp (c.cyclePowNat (m' + 1))).comp c₁).cons f := by rw [hcomm]
          _ = ((c.cyclePowNat N).comp (c.comp ((c.cyclePowNat m').comp c₁))).cons f := by
              rw [hpow1]; simp only [Path.comp_assoc]
          _ = ((c.cyclePowNat N).comp (((c₁.cons e).comp c₂).comp
                ((c.cyclePowNat m').comp c₁))).cons f := by
              exact congrArg (fun p ↦ ((c.cyclePowNat N).comp
                (p.comp ((c.cyclePowNat m').comp c₁))).cons f) hc_eq
      have hstep : ghostPath (k := K) δ * (realPath (c.cyclePowNat (m' + 1)) * realPath δ) = 0 := by
        rw [← realPath_comp, hcomp, ghostPath_cons, realPath_cons, ghostPath_comp, realPath_comp,
          realPath_comp, realPath_comp, realPath_cons]
        simp only [mul_assoc]
        rw [← mul_assoc (ghostPath (c.cyclePowNat N)), ghostPath_mul_realPath_self,
          ← mul_assoc (vertex v'.val), vertex_mul_realPath,
          ← mul_assoc (ghostPath c₁), ghostPath_mul_realPath_self,
          ← mul_assoc (vertex a₀), vertex_mul_arrow,
          ← mul_assoc (ghost f), ghost_mul_arrow_of_ne (x := ⟨w₂, f⟩) (y := ⟨b₀, e⟩) hfe, zero_mul]
      rw [mul_assoc, hstep]
    have hconj : ghostPath (k := K) δ * y * realPath δ = coeff 0 • vertex w₂ := by
      have hyz : y = z + p_sum := (sub_add_cancel y _).symm
      rw [hyz, mul_add, hkill_z, zero_add]
      change ghostPath (k := K) δ * (∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) * realPath δ = _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0]
      · rw [mul_smul_comm, smul_mul_assoc, Path.cyclePowNat_zero, realPath_nil,
          ghostPath_mul_vertex, ghostPath_mul_realPath_self]
      · intro m _ hm0
        rw [mul_smul_comm, smul_mul_assoc, hkill_pos m (Nat.pos_of_ne_zero hm0), smul_zero]
      · intro hnot; exact False.elim (hnot h0s)
    have hwI : vertex (k := K) w₂ ∈ I := by
      have hmem : coeff 0 • vertex (k := K) w₂ ∈ I :=
        hconj ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)
      have h1 := smul_mem_twoSidedIdeal I (coeff 0)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcoeff0, one_smul] at h1
    exact vertex_ne_zero (k := K) w₂ (hidem _ hwI (vertex_mul_self w₂))

end IdempotentFreeIdeals

end RowFiniteLeavittPathAlgebra

/-! ### 2. Non-vacuity and separation witnesses -/

section Witnesses

/-- The single loop on `WeightedRoseQuiver 1` is a cycle without exit. -/
theorem isNoExitCycle_weightedRoseOne_loop :
    (@Quiver.Hom.toPath (WeightedRoseQuiver 1) _ .base .base
      (0 : Fin 1)).IsNoExitCycle := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  intro h; obtain ⟨a, b, c, _, e, _, f, _, hfe⟩ := Path.hasExit_iff.mp h
  cases a; cases b; cases c
  exact hfe (Sigma.ext rfl (heq_of_eq (Fin.eq_of_val_eq (by omega))))

/-- Every vertex of `WeightedRoseQuiver 1` lies on a cycle without exit. -/
theorem noExitCycleVertices_weightedRoseOne :
    noExitCycleVertices (WeightedRoseQuiver 1) = Set.univ := by
  ext u; cases u
  exact ⟨fun _ ↦ trivial, fun _ ↦
    ⟨.base, @Quiver.Hom.toPath (WeightedRoseQuiver 1) _ .base .base (0 : Fin 1),
      isNoExitCycle_weightedRoseOne_loop, by simp⟩⟩

/-- On `WeightedRoseQuiver 1`, `noExitCycleIdeal k (WeightedRoseQuiver 1)` is the entire algebra. -/
theorem RowFiniteLeavittPathAlgebra.noExitCycleIdeal_weightedRoseOne
    (k : Type w) [CommRing k] :
    RowFiniteLeavittPathAlgebra.noExitCycleIdeal k (WeightedRoseQuiver 1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨F, hL, -⟩ :=
    RowFiniteLeavittPathAlgebra.exists_finsetVertexSum_mul_eq k (WeightedRoseQuiver 1) x
  rw [← hL, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul]
  clear hL
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu]
    exact (RowFiniteLeavittPathAlgebra.noExitCycleIdeal k _).add_mem
      (TwoSidedIdeal.mul_mem_right _ _ _
        (RowFiniteLeavittPathAlgebra.vertex_mem_noExitCycleIdeal k _
          (by rw [noExitCycleVertices_weightedRoseOne]; trivial)))
      ih

/-- `noExitCycleSubalgebra k (WeightedRoseQuiver 1)` is nontrivial whenever `k` is nontrivial. -/
instance RowFiniteLeavittPathAlgebra.instNontrivial_noExitCycleSubalgebra_weightedRoseOne
    (k : Type w) [CommRing k] [Nontrivial k] :
    Nontrivial (RowFiniteLeavittPathAlgebra.noExitCycleSubalgebra k (WeightedRoseQuiver 1)) := by
  refine ⟨⟨⟨RowFiniteLeavittPathAlgebra.vertex .base,
      by rw [RowFiniteLeavittPathAlgebra.mem_noExitCycleSubalgebra_iff,
        RowFiniteLeavittPathAlgebra.noExitCycleIdeal_weightedRoseOne]; trivial⟩,
    0, fun h ↦ RowFiniteLeavittPathAlgebra.vertex_ne_zero (k := k)
      (WeightedRoseQuiver.base : WeightedRoseQuiver 1) (congrArg Subtype.val h)⟩⟩

/-- Both vertices of `DisjointTwoLoopsQuiver` lie in `noExitCycleVertices` and represent distinct
no-exit cycle classes. -/
theorem nontrivial_noExitCycleClass_disjointTwoLoops :
    Nontrivial (NoExitCycleClass DisjointTwoLoopsQuiver) := by
  have hmem : ∀ b : DisjointTwoLoopsQuiver, b ∈ noExitCycleVertices DisjointTwoLoopsQuiver := by
    intro b
    have hcyc : (@Quiver.Hom.toPath DisjointTwoLoopsQuiver _ b b (PLift.up rfl)).IsNoExitCycle := by
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      intro h; obtain ⟨_, _, _, _, e, _, f, _, hfe⟩ := Path.hasExit_iff.mp h
      rcases e with ⟨rfl⟩; rcases f with ⟨rfl⟩; exact hfe rfl
    exact ⟨b, @Quiver.Hom.toPath DisjointTwoLoopsQuiver _ b b (PLift.up rfl), hcyc, by simp⟩
  let u₀ : DisjointTwoLoopsQuiver := false
  let u₁ : DisjointTwoLoopsQuiver := true
  refine ⟨⟨NoExitCycleClass.mk (hmem u₀), NoExitCycleClass.mk (hmem u₁), fun h ↦ ?_⟩⟩
  have hreach : Reachable u₀ u₁ :=
    (NoExitCycleClass.mk_eq_mk_iff (hmem u₀) (hmem u₁)).mp h
  obtain ⟨p⟩ := hreach
  have hconst : ∀ {a b : DisjointTwoLoopsQuiver} (_ : Path a b), a = b := by
    intro a b p; induction p with
    | nil => rfl
    | cons _ e ih => rcases e with ⟨rfl⟩; exact ih
  exact Bool.false_ne_true (hconst p)

/-- `CompleteTwoQuiver` has no cycles without exits: every vertex emits two distinct arrows. -/
theorem noExitCycleVertices_completeTwo :
    noExitCycleVertices CompleteTwoQuiver = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  have hsub := subsingleton_star_of_mem_noExitCycleVertices hu
  have heq : (⟨false, PUnit.unit⟩ : Star u) = ⟨true, PUnit.unit⟩ := hsub.elim _ _
  exact Bool.false_ne_true (congrArg Sigma.fst heq)

/-- A concrete two-vertex acyclic quiver `false ⟶ true` with a single arrow and a sink `true`. -/
def AcyclicTwoQuiver : Type := Bool

/-- Quiver instance on `AcyclicTwoQuiver`: a unique arrow `false ⟶ true`. -/
instance instQuiverAcyclicTwoQuiver : Quiver.{0} AcyclicTwoQuiver where
  Hom a b := PLift ((a : Bool) = false ∧ (b : Bool) = true)

/-- `AcyclicTwoQuiver` is nontrivial since its underlying vertex type is `Bool`. -/
instance instNontrivialAcyclicTwoQuiver : Nontrivial AcyclicTwoQuiver :=
  inferInstanceAs (Nontrivial Bool)

/-- `Fintype` instance on `AcyclicTwoQuiver` inherited from `Bool`. -/
instance instFintypeAcyclicTwoQuiver : Fintype AcyclicTwoQuiver :=
  inferInstanceAs (Fintype Bool)

/-- `AcyclicTwoQuiver` is row-finite. -/
theorem isRowFinite_acyclicTwo : IsRowFinite AcyclicTwoQuiver := fun a ↦
  have _ : ∀ b : AcyclicTwoQuiver, Finite (a ⟶ b) := fun b ↦
    Finite.of_subsingleton (α := PLift ((a : Bool) = false ∧ (b : Bool) = true))
  inferInstance

/-- `AcyclicTwoQuiver` has no cycles without exits (`P_c = ∅`). -/
theorem noExitCycleVertices_acyclicTwo :
    noExitCycleVertices AcyclicTwoQuiver = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, c, hc, -⟩
  obtain ⟨z, e, r, hcomp⟩ := Path.exists_toPath_comp_of_length_pos hc.length_pos
  rcases e with ⟨hv, hz⟩
  have hlen : 0 < r.length := by
    by_contra h0
    have heq := Path.eq_of_length_zero r (Nat.eq_zero_of_not_pos h0)
    exact Bool.false_ne_true (hv.symm.trans ((congrArg (fun x : AcyclicTwoQuiver ↦ (x : Bool))
      heq).symm.trans hz))
  obtain ⟨_, f, _, _⟩ := Path.exists_toPath_comp_of_length_pos hlen
  exact Bool.false_ne_true (f.down.1.symm.trans hz)

/-- On `AcyclicTwoQuiver`, `noExitCycleIdeal k AcyclicTwoQuiver = ⊥`. -/
theorem RowFiniteLeavittPathAlgebra.noExitCycleIdeal_acyclicTwo
    (k : Type w) [CommRing k] :
    RowFiniteLeavittPathAlgebra.noExitCycleIdeal k AcyclicTwoQuiver = ⊥ := by
  rw [eq_bot_iff, RowFiniteLeavittPathAlgebra.noExitCycleIdeal_def, noExitCycleVertices_acyclicTwo,
    Set.image_empty, TwoSidedIdeal.span_le]
  exact Set.empty_subset _

/-- On `AcyclicTwoQuiver` over any field `K`, every idempotent-free two-sided ideal is `⊥`. -/
theorem RowFiniteLeavittPathAlgebra.eq_bot_of_no_nonzero_idempotent_acyclicTwo
    {K : Type w} [Field K]
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K AcyclicTwoQuiver)}
    (hidem : ∀ e ∈ I, IsIdempotentElem e → e = 0) : I = ⊥ :=
  le_antisymm
    ((le_noExitCycleIdeal_of_no_nonzero_idempotent isRowFinite_acyclicTwo hidem).trans_eq
      (noExitCycleIdeal_acyclicTwo K))
    bot_le

end Witnesses

end Quiver
